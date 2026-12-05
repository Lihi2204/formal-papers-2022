module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razin A. Shaikh, Quanlong Wang, Richie
   Yeung, "How to Sum and Exponentiate Hamiltonians in ZXW Calculus", arXiv:2212.04462,
   https://arxiv.org/abs/2212.04462, DOI: https://doi.org/10.4204/EPTCS.394.14. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04462.Rules

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ZXW Calculus: Appendix A.1 Useful Lemmas

This module formalizes the first 12 lemmas of Appendix A.1 of `arXiv:2212.04462`:
pink spider fusion (`S1r`), Hadamard involution (`H2`), pink-`π` triangle transposition,
green-`π` triangle inversion, `△ᵀ|1⟩ = |1⟩`, Hopf rule, `π` copy rules, `π` commutation,
two-form controlled phase
(`2formcphasegen`), general controlled-phase triangle form (`generalpsgte`), phase detriangulation
(`phasedetriangle`), and parallel `W`-spider fusion.

(Appendix A.1 Lemmas `psinormalformdifflm` and `paulianticommuteeq` are proved alongside the
normal form in `Schrodinger.lean` and Pauli gadgets in `Hamiltonians.lean`, respectively.)

## Main definitions

- `ZXWDiag.statePow`, `ZXWDiag.cphaseDiag`, `ZXWDiag.cphaseTriangleDiag`,
  `ZXWDiag.phaseGadget2Diag`, `ZXWDiag.zBoxRow0`, `ZXWDiag.zBoxBranchRow`,
  `ZXWDiag.pinkMergeRow`, `ZXWDiag.gridTransposeEquiv`, `ZXWDiag.wFuseParallelDiag`.

## Main results

- `lemma_S1r_pinkSpider_fuse`, `lemma_H2_hadamard_involutive`, `lemma_zx2elm_pinkPi_triangle`,
  `lemma_triangleInverse_greenPi`, `lemma_triangleT_ket1`, `lemma_hopf_rule`,
  `lemma_pi_copy_green`, `lemma_pi_copy_pink`, `lemma_pi_commutation_zBox`,
  `lemma_pi_commutation_green`, `lemma_twoForm_cphase_gen`, `lemma_general_phase_gate`,
  `lemma_phase_detriangle`, `lemma_wfuse1_scalar`, `lemma_wfuse1_parallel`.
-/

public section

namespace Papers.arxiv_2212_04462

open Matrix

namespace ZXWDiag

/-- Appendix A.1 Lemma 1 (`S1r`): Pink spiders fuse along a shared wire (`τ, σ ∈ {0, π}`). -/
theorem lemma_S1r_pinkSpider_fuse (n m : ℕ) (p₁ p₂ : Bool) :
    ((pinkSpider 1 m p₂).comp (pinkSpider n 1 p₁)).interp =
      (pinkSpider n m (p₁ ^^ p₂)).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_pinkSpider, interp_pinkSpider,
    interp_pinkSpider, interp_pinkSpider, interp_pinkSpider, xorBits_one, xorBits_one]
  cases p₁ <;> cases p₂ <;> cases xorBits y <;> cases xorBits x <;> simp

/-- Appendix A.1 Lemma 2 (`H2`): Hadamard is involutive (`H ∘ H = I`). -/
theorem lemma_H2_hadamard_involutive :
    (ZXWDiag.hadamard.comp ZXWDiag.hadamard).interp = ZXWDiag.id.interp := by
  rw [interp_comp, interp_hadamard_eq_cslib, interp_id]
  have h := congrArg (fun g : Cslib.Quantum.Gate 1 ↦ (g : QMatrix 1 1))
    Cslib.Quantum.Gate.hadamard_mul_self
  exact h

/-- Appendix A.1 Lemma 3: Pink `π` transposes the triangle (`X △ X = △ᵀ`). -/
theorem lemma_zx2elm_pinkPi_triangle :
    (pauliXDiag.comp (triangle.comp pauliXDiag)).interp = triangleT.interp := by
  ext y x
  rw [interp_comp, interp_comp, Matrix.mul_apply, sum_fin1_bool]
  simp only [Matrix.mul_apply, sum_fin1_bool, interp_pauliXDiag, interp_triangle, interp_triangleT]
  cases y 0 <;> cases x 0 <;> simp

/-- Appendix A.1 Lemma 4: Green `π` inverts the triangle
(`Z(π) △ Z(π) = △⁻¹`). -/
theorem lemma_triangleInverse_greenPi :
    ((greenSpider 1 1 Real.pi).comp (triangle.comp (greenSpider 1 1 Real.pi))).interp =
      triangleInv.interp := by
  ext y x
  have hz : ∀ u v, (greenSpider 1 1 Real.pi).interp u v = pauliZDiag.interp u v := fun u v ↦ by
    rw [interp_greenSpider, interp_pauliZDiag]
    have hexp : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hexp]
    cases hu : u 0 <;> cases hv : v 0 <;> simp [Fin.forall_fin_one, hu, hv]
  rw [interp_comp, interp_comp, Matrix.mul_apply, sum_fin1_bool]
  simp only [Matrix.mul_apply, sum_fin1_bool, hz, interp_pauliZDiag, interp_triangle,
    interp_triangleInv]
  cases y 0 <;> cases x 0 <;> simp

/-- Appendix A.1 Lemma 5: `△ᵀ` stabilizes `|1⟩`. -/
theorem lemma_triangleT_ket1 : (triangleT.comp ket1).interp = ket1.interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_triangleT, interp_triangleT,
    interp_ket1, interp_ket1, interp_ket1]
  cases y 0 <;> simp

/-- Appendix A.1 Lemma 6 (, Hopf rule):
`P(2, 1, 0) ∘ Z(1, 2, 0) = |0⟩ ∘ (⟨0| + ⟨1|)`. -/
theorem lemma_hopf_rule :
    ((pinkSpider 2 1 false).comp (ZXWDiag.zBox 1 2 1)).interp =
      (ket0.comp (ZXWDiag.zBox 1 0 1)).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin2_bool, interp_comp, Matrix.mul_apply]
  have hrhs : (∑ z : Fin 0 → Bool, ket0.interp y z * (ZXWDiag.zBox 1 0 1).interp z x) =
      ket0.interp y ![] * (ZXWDiag.zBox 1 0 1).interp ![] x := by
    rw [Fintype.sum_unique]; rfl
  rw [hrhs]
  simp only [interp_pinkSpider, interp_zBox, zBoxMatrix_apply, interp_ket0, xorBits_one,
    xorBits_two, Fin.forall_fin_one, Fin.forall_fin_two, IsEmpty.forall_iff, true_and]
  cases y 0 <;> cases x 0 <;> simp

/-- `m`-fold tensor power of a `0`-to-`1` state diagram. -/
def statePow (d : ZXWDiag 0 1) : (m : ℕ) → ZXWDiag 0 m
  | 0 => .empty
  | m + 1 => (statePow d m).tens d

theorem interp_statePow (d : ZXWDiag 0 1) (m : ℕ) (y : Fin m → Bool) (x : Fin 0 → Bool) :
    (statePow d m).interp y x = ∏ i : Fin m, d.interp (fun _ ↦ y i) ![] := by
  induction m generalizing x with
  | zero =>
    have hx : x = y := funext fun i ↦ Fin.elim0 i
    subst hx
    simp only [statePow, interp_empty, Matrix.one_apply_eq, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    simp only [statePow, interp_tens, qKron_apply]
    rw [ih, Fin.prod_univ_castSucc]
    congr 1
    congr 1
    · funext j; fin_cases j; rfl
    · funext j; exact Fin.elim0 j

/-- Appendix A.1 Lemma 7 (, `π` copy rule `Pic`): for all `m ≥ 0`,
a pink `m`-legged spider copies the green `π` state `|0⟩ - |1⟩`. -/
theorem lemma_pi_copy_green (m : ℕ) :
    ((pinkSpider 1 m false).comp (greenSpider 0 1 Real.pi)).interp =
      (statePow (greenSpider 0 1 Real.pi) m).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_pinkSpider, interp_pinkSpider,
    interp_greenSpider, interp_greenSpider, interp_statePow, xorBits_one, xorBits_one]
  have hexp : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  rw [hexp]
  have hprod : (∏ i : Fin m, (greenSpider 0 1 Real.pi).interp (fun _ ↦ y i) ![]) =
      if xorBits y then (-1 : ℂ) else 1 := by
    have heach : ∀ i : Fin m,
        (greenSpider 0 1 Real.pi).interp (fun _ ↦ y i) ![] = if y i then (-1 : ℂ) else 1 := by
      intro i
      rw [interp_greenSpider, hexp]
      cases y i <;> simp [IsEmpty.forall_iff]
    simp_rw [heach]
    exact prod_sign_eq_xorBits y
  rw [hprod]
  cases xorBits y <;> simp [IsEmpty.forall_iff]

/-- Appendix A.1 Lemma 7 (pink-`π` copy): for all `m ≥ 0`, `Z(1, m, 0) ∘ |1⟩ = |1⟩^{⊗m}`. -/
theorem lemma_pi_copy_pink (m : ℕ) :
    ((ZXWDiag.zBox 1 m 1).comp ket1).interp = (ket1N m).interp := by
  rw [rule_B3_zBox_copy_ket1, one_smul]

/-- Appendix A.1 Lemma 8 (, `π` commutation rule):
`X^{⊗m} ∘ Z_box(n, m, a) = a · Z_box(n, m, a⁻¹) ∘ X^{⊗n}` for `a ≠ 0`. -/
theorem lemma_pi_commutation_zBox (n m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    ((tensPow pauliXDiag m).comp (ZXWDiag.zBox n m a)).interp =
      (scaleDiag a ((ZXWDiag.zBox n m a⁻¹).comp (tensPow pauliXDiag n))).interp := by
  ext y x
  rw [interp_comp, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_comp,
    Matrix.mul_apply, Matrix.mul_apply, interp_tensPow, interp_tensPow]
  have hX : ∀ {k : ℕ} (u v : Fin k → Bool),
      qTensorPi (fun _ : Fin k ↦ pauliXDiag.interp) u v =
      if v = (fun i ↦ !u i) then 1 else 0 := by
    intro k u v
    rw [qTensorPi_apply]
    by_cases hv : v = fun i ↦ !u i
    · subst hv
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [interp_pauliXDiag]
      simp only [Bool.not_not, ↓reduceIte]
    · simp only [hv, ↓reduceIte]
      have hex : ∃ i, v i ≠ !u i := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [interp_pauliXDiag]
      have hne : u i ≠ !v i := fun h ↦ hi (by rw [h, Bool.not_not])
      simp only [hne, ↓reduceIte]
  have hL : (∑ z : Fin m → Bool, qTensorPi (fun _ : Fin m ↦ pauliXDiag.interp) y z *
      (ZXWDiag.zBox n m a).interp z x) =
      (ZXWDiag.zBox n m a).interp (fun i ↦ !y i) x := by
    have : ∀ z : Fin m → Bool,
        qTensorPi (fun _ : Fin m ↦ pauliXDiag.interp) y z * (ZXWDiag.zBox n m a).interp z x =
        if z = fun i ↦ !y i then (ZXWDiag.zBox n m a).interp (fun i ↦ !y i) x else 0 := by
      intro z; rw [hX]; by_cases hz : z = fun i ↦ !y i <;> simp [hz]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ (fun i ↦ !y i)]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hR : (∑ z : Fin n → Bool, (ZXWDiag.zBox n m a⁻¹).interp y z *
      qTensorPi (fun _ : Fin n ↦ pauliXDiag.interp) z x) =
      (ZXWDiag.zBox n m a⁻¹).interp y (fun j ↦ !x j) := by
    have : ∀ z : Fin n → Bool,
        (ZXWDiag.zBox n m a⁻¹).interp y z * qTensorPi (fun _ : Fin n ↦ pauliXDiag.interp) z x =
        if z = fun j ↦ !x j then (ZXWDiag.zBox n m a⁻¹).interp y (fun j ↦ !x j) else 0 := by
      intro z; rw [hX]
      have hiff : (x = fun j ↦ !z j) ↔ z = fun j ↦ !x j := by
        constructor
        · intro h; funext j; rw [h, Bool.not_not]
        · intro h; funext j; rw [h, Bool.not_not]
      by_cases hz : z = fun j ↦ !x j <;> simp [hiff, hz]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ (fun j ↦ !x j)]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hL, hR, interp_zBox, interp_zBox, zBoxMatrix_apply, zBoxMatrix_apply]
  simp only [Bool.not_eq_false', Bool.not_eq_true']
  by_cases hy0 : ∀ i, y i = false <;> by_cases hy1 : ∀ i, y i = true <;>
    by_cases hx0 : ∀ j, x j = false <;> by_cases hx1 : ∀ j, x j = true <;>
    simp [hy0, hy1, hx0, hx1, mul_add, mul_inv_cancel₀ ha, add_comm]

/-- Appendix A.1 Lemma 8 (phase form): `X^{⊗m} ∘ Z(n, m, α) = e^{iα} Z(n, m, -α) ∘ X^{⊗n}`. -/
theorem lemma_pi_commutation_green (n m : ℕ) (α : ℝ) :
    ((tensPow pauliXDiag m).comp (greenSpider n m α)).interp =
      (scaleDiag (Complex.exp (Complex.I * α))
        ((greenSpider n m (-α)).comp (tensPow pauliXDiag n))).interp := by
  have hg1 :
      (greenSpider n m α).interp = (ZXWDiag.zBox n m (Complex.exp (Complex.I * α))).interp := by
    ext y x; rw [interp_greenSpider, interp_zBox, zBoxMatrix_apply]
  have hg2 : (greenSpider n m (-α)).interp =
      (ZXWDiag.zBox n m (Complex.exp (Complex.I * α))⁻¹).interp := by
    ext y x
    rw [interp_greenSpider, interp_zBox, zBoxMatrix_apply]
    have hinv : (Complex.exp (Complex.I * ↑α))⁻¹ = Complex.exp (Complex.I * ↑(-α)) := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hinv]
  rw [interp_comp, interp_scaleDiag, interp_comp, hg1, hg2]
  simpa only [interp_comp, interp_scaleDiag] using
    lemma_pi_commutation_zBox n m (Complex.exp_ne_zero (Complex.I * α))

/-- Two-qubit controlled-phase gate `|x₀, x₁⟩ ↦ c^{x₀ ∧ x₁} |x₀, x₁⟩` built using `andGate 2`. -/
def cphaseDiag (c : ℂ) : ZXWDiag 2 2 :=
  (((ZXWDiag.id.tens ZXWDiag.id).tens
    ((ZXWDiag.zBox 1 0 c).comp (andGate 2))).cast rfl (by omega)).comp copyInterleave2

theorem interp_cphaseDiag (c : ℂ) (y x : Fin 2 → Bool) :
    (cphaseDiag c).interp y x = if y = x then (if x 0 && x 1 then c else 1) else 0 := by
  rw [cphaseDiag, interp_comp, Matrix.mul_apply]
  simp_rw [interp_copyInterleave2]
  have hsum :
      (∑ u : Fin 4 → Bool,
        (((ZXWDiag.id.tens ZXWDiag.id).tens
            ((ZXWDiag.zBox 1 0 c).comp (andGate 2))).cast rfl (by omega)).interp y u *
          (if u = ![x 0, x 1, x 0, x 1] then 1 else 0)) =
      (((ZXWDiag.id.tens ZXWDiag.id).tens
          ((ZXWDiag.zBox 1 0 c).comp (andGate 2))).cast rfl (by omega)).interp y
        ![x 0, x 1, x 0, x 1] := by
    have : ∀ u : Fin 4 → Bool,
        (((ZXWDiag.id.tens ZXWDiag.id).tens
            ((ZXWDiag.zBox 1 0 c).comp (andGate 2))).cast rfl (by omega)).interp y u *
          (if u = ![x 0, x 1, x 0, x 1] then 1 else 0) =
        if u = ![x 0, x 1, x 0, x 1] then
          (((ZXWDiag.id.tens ZXWDiag.id).tens
              ((ZXWDiag.zBox 1 0 c).comp (andGate 2))).cast rfl (by omega)).interp y
            ![x 0, x 1, x 0, x 1] else 0 := fun u ↦ by
      by_cases hu : u = ![x 0, x 1, x 0, x 1] <;> simp [hu]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ ![x 0, x 1, x 0, x 1]]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hsum, interp_cast, qCast_apply, interp_tens, qKron_apply, interp_tens, interp_id,
    qKron_one_one, Matrix.one_apply, interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_zBox,
    zBoxMatrix_apply, zBoxMatrix_apply, interp_andGate, interp_andGate]
  have hyx :
      ((fun i : Fin (1 + 1) ↦ y (Fin.cast (by omega) (Fin.castAdd 0 i))) =
        fun i : Fin (1 + 1) ↦
          (![x 0, x 1, x 0, x 1] : Fin 4 → Bool) (Fin.cast (by omega) (Fin.castAdd 2 i))) ↔
      y = x := by
    constructor
    · intro h; funext i; fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
    · intro h; subst h; funext i; fin_cases i <;> rfl
  have hand :
      (∀ i : Fin 2,
        (![x 0, x 1, x 0, x 1] : Fin 4 → Bool) (Fin.cast (by omega) (Fin.natAdd (1 + 1) i)) =
          true) ↔
      (x 0 && x 1) = true := by
    simp [Fin.forall_fin_two]
  simp only [hyx, hand, Fin.forall_fin_one, IsEmpty.forall_iff, true_and]
  by_cases h : y = x <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [h]

/-- Two-qubit controlled-phase in triangle form: uses `Z_box(2, 0, c - 1) ∘ (△ ⊗ △)` on the
copied wires. -/
def cphaseTriangleDiag (c : ℂ) : ZXWDiag 2 2 :=
  (((ZXWDiag.id.tens ZXWDiag.id).tens
    ((ZXWDiag.zBox 2 0 (c - 1)).comp (triangle.tens triangle))).cast rfl (by omega)).comp
    copyInterleave2

/-- Two-qubit algebraic phase gadget `|x₀, x₁⟩ ↦ c^{x₀ ⊕ x₁} |x₀, x₁⟩` built using a pink XOR
spider and green box `⟨0| + c ⟨1|`. -/
noncomputable def phaseGadget2Diag (c : ℂ) : ZXWDiag 2 2 :=
  (((ZXWDiag.id.tens ZXWDiag.id).tens
    ((ZXWDiag.zBox 1 0 c).comp (pinkSpider 2 1 false))).cast rfl (by omega)).comp copyInterleave2

theorem interp_phaseGadget2Diag (c : ℂ) (y x : Fin 2 → Bool) :
    (phaseGadget2Diag c).interp y x = if y = x then (if x 0 ^^ x 1 then c else 1) else 0 := by
  rw [phaseGadget2Diag, interp_comp, Matrix.mul_apply]
  simp_rw [interp_copyInterleave2]
  have hsum :
      (∑ u : Fin 4 → Bool,
        (((ZXWDiag.id.tens ZXWDiag.id).tens
            ((ZXWDiag.zBox 1 0 c).comp (pinkSpider 2 1 false))).cast rfl (by omega)).interp y u *
          (if u = ![x 0, x 1, x 0, x 1] then 1 else 0)) =
      (((ZXWDiag.id.tens ZXWDiag.id).tens
          ((ZXWDiag.zBox 1 0 c).comp (pinkSpider 2 1 false))).cast rfl (by omega)).interp y
        ![x 0, x 1, x 0, x 1] := by
    have : ∀ u : Fin 4 → Bool,
        (((ZXWDiag.id.tens ZXWDiag.id).tens
            ((ZXWDiag.zBox 1 0 c).comp (pinkSpider 2 1 false))).cast rfl (by omega)).interp y u *
          (if u = ![x 0, x 1, x 0, x 1] then 1 else 0) =
        if u = ![x 0, x 1, x 0, x 1] then
          (((ZXWDiag.id.tens ZXWDiag.id).tens
              ((ZXWDiag.zBox 1 0 c).comp (pinkSpider 2 1 false))).cast rfl (by omega)).interp y
            ![x 0, x 1, x 0, x 1] else 0 := fun u ↦ by
      by_cases hu : u = ![x 0, x 1, x 0, x 1] <;> simp [hu]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ ![x 0, x 1, x 0, x 1]]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hsum, interp_cast, qCast_apply, interp_tens, qKron_apply, interp_tens, interp_id,
    qKron_one_one, Matrix.one_apply, interp_comp, Matrix.mul_apply, sum_fin1_bool, interp_zBox,
    zBoxMatrix_apply, zBoxMatrix_apply, interp_pinkSpider, interp_pinkSpider, xorBits_one,
    xorBits_one, xorBits_two]
  have hyx :
      ((fun i : Fin (1 + 1) ↦ y (Fin.cast (by omega) (Fin.castAdd 0 i))) =
        fun i : Fin (1 + 1) ↦
          (![x 0, x 1, x 0, x 1] : Fin 4 → Bool) (Fin.cast (by omega) (Fin.castAdd 2 i))) ↔
      y = x := by
    constructor
    · intro h; funext i; fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
    · intro h; subst h; funext i; fin_cases i <;> rfl
  have hx0a :
      (![x 0, x 1, x 0, x 1] : Fin 4 → Bool)
        (Fin.cast (by omega) (Fin.natAdd (1 + 1) (0 : Fin 2))) = x 0 := rfl
  have hx1a :
      (![x 0, x 1, x 0, x 1] : Fin 4 → Bool)
        (Fin.cast (by omega) (Fin.natAdd (1 + 1) (1 : Fin 2))) = x 1 := rfl
  rw [hx0a, hx1a]
  simp only [hyx, Fin.forall_fin_one, IsEmpty.forall_iff, true_and]
  by_cases h : y = x <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [h]

/-- Appendix A.1 Lemma 9 (`zxw/2formcphasegen`): for `a ≠ 0`, the two-qubit controlled-phase
`CPhase(a²)` equals `(D(a) ⊗ D(a)) ∘ PhaseGadget₂(a⁻¹)`. -/
theorem lemma_twoForm_cphase_gen {a : ℂ} (ha : a ≠ 0) :
    (cphaseDiag (a ^ 2)).interp =
      (((ZXWDiag.zBox 1 1 a).tens (ZXWDiag.zBox 1 1 a)).comp (phaseGadget2Diag a⁻¹)).interp := by
  ext y x
  rw [interp_cphaseDiag, interp_comp, Matrix.mul_apply]
  have hterm : ∀ z : Fin 2 → Bool,
      ((ZXWDiag.zBox 1 1 a).tens (ZXWDiag.zBox 1 1 a)).interp y z *
        (phaseGadget2Diag a⁻¹).interp z x =
      if z = x then
        ((ZXWDiag.zBox 1 1 a).tens (ZXWDiag.zBox 1 1 a)).interp y x *
          (if x 0 ^^ x 1 then a⁻¹ else 1)
      else 0 := by
    intro z
    rw [interp_phaseGadget2Diag]
    by_cases hz : z = x <;> simp [hz]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte, interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply]
  by_cases hyx : y = x
  · subst hyx
    cases hx0 : y 0 <;> cases hx1 : y 1 <;>
      simp [Fin.forall_fin_one, hx0, hx1, mul_inv_cancel₀ ha, sq]
  · simp only [hyx, ↓reduceIte]
    have hne : y 0 ≠ x 0 ∨ y 1 ≠ x 1 := by
      by_contra hall; push Not at hall
      exact hyx (funext fun i ↦ by fin_cases i <;> [exact hall.1; exact hall.2])
    rcases hne with h0 | h1
    · cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp_all [Fin.forall_fin_one]
    · cases hy1 : y 1 <;> cases hx1 : x 1 <;> simp_all [Fin.forall_fin_one]

/-- Appendix A.1 Lemma 10 (`zxw/generalpsgte`): The triangle controlled-phase diagram equals
the AND-gate controlled-phase diagram for all `c ∈ ℂ`. -/
theorem lemma_general_phase_gate (c : ℂ) :
    (cphaseTriangleDiag c).interp = (cphaseDiag c).interp := by
  have hinner : ((ZXWDiag.zBox 2 0 (c - 1)).comp (triangle.tens triangle)).interp =
      ((ZXWDiag.zBox 1 0 c).comp (andGate 2)).interp := by
    ext y x
    rw [interp_comp, Matrix.mul_apply, sum_fin2_bool, interp_comp, Matrix.mul_apply, sum_fin1_bool]
    simp only [interp_zBox, zBoxMatrix_apply, interp_tens, qKron_apply, interp_triangle,
      interp_andGate, IsEmpty.forall_iff, true_and, Fin.forall_fin_one, Fin.forall_fin_two]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1]
  rw [cphaseTriangleDiag, cphaseDiag, interp_comp, interp_comp]
  congr 1
  simp only [interp_cast, interp_tens, hinner]

/-- Appendix A.1 Lemma 11 (`zxw/phasedetriangle`): As a consequence of Lemmas A.9 and A.10,
the triangle controlled-phase diagram `cphaseTriangleDiag (a²)` decomposes without triangles
for all `a ≠ 0`. -/
theorem lemma_phase_detriangle {a : ℂ} (ha : a ≠ 0) :
    (cphaseTriangleDiag (a ^ 2)).interp =
      (((ZXWDiag.zBox 1 1 a).tens (ZXWDiag.zBox 1 1 a)).comp (phaseGadget2Diag a⁻¹)).interp := by
  rw [lemma_general_phase_gate, lemma_twoForm_cphase_gen ha]

/-- Helper: tensor product of `s` scalar-legged green boxes `Z_box(1, 0, a_i)`. -/
def zBoxRow0 : {s : ℕ} → (Fin s → ℂ) → ZXWDiag s 0
  | 0, _ => .empty
  | _ + 1, a => (zBoxRow0 (fun i ↦ a i.castSucc)).tens (ZXWDiag.zBox 1 0 (a (Fin.last _)))

theorem interp_zBoxRow0 {s : ℕ} (a : Fin s → ℂ) (y : Fin 0 → Bool) (x : Fin s → Bool) :
    (zBoxRow0 a).interp y x = ∏ i : Fin s, (if x i = true then a i else 1) := by
  induction s generalizing y with
  | zero =>
    have hy : y = x := funext fun i ↦ Fin.elim0 i
    subst hy
    simp only [zBoxRow0, interp_empty, Matrix.one_apply_eq, Finset.univ_eq_empty, Finset.prod_empty]
  | succ s ih =>
    simp only [zBoxRow0, interp_tens, qKron_apply, interp_zBox, zBoxMatrix_apply]
    rw [ih, Fin.prod_univ_castSucc]
    congr 1
    have hlast : Fin.natAdd s (0 : Fin 1) = Fin.last s := Fin.ext (by simp)
    cases hxl : x (Fin.last s)
    · have h0 : x (Fin.natAdd s 0) = false := by rw [hlast]; exact hxl
      simp [Fin.forall_fin_one, IsEmpty.forall_iff, h0]
    · have h1 : x (Fin.natAdd s 0) = true := by rw [hlast]; exact hxl
      simp [Fin.forall_fin_one, IsEmpty.forall_iff, h1]

/-- Appendix A.1 Lemma 12 (, `r = 0` scalar-leg form):
`s` parallel `W`-connected `Z_box(1, 0, a_i)` effects fuse into `Z_box(1, 0, ∑ i, a i)`. -/
theorem lemma_wfuse1_scalar {s : ℕ} (a : Fin s → ℂ) :
    ((zBoxRow0 a).comp (wSpider s)).interp = (ZXWDiag.zBox 1 0 (∑ i, a i)).interp := by
  ext y x
  rw [interp_comp, Matrix.mul_apply, interp_zBox, zBoxMatrix_apply]
  simp_rw [interp_zBoxRow0, interp_wSpider]
  cases hx : x 0
  · simp only [↓reduceIte, IsEmpty.forall_iff, true_and, Fin.forall_fin_one, hx,
      Bool.false_eq_true, add_zero]
    have hterm : ∀ z : Fin s → Bool,
        (∏ i : Fin s, if z i = true then a i else 1) * (if bitWeight z = 0 then (1 : ℂ) else 0) =
        if z = fun _ ↦ false then 1 else 0 := by
      intro z
      by_cases hz : z = fun _ ↦ false
      · subst hz
        have hbw : bitWeight (fun _ : Fin s ↦ false) = 0 :=
          (bitWeight_eq_zero_iff _).mpr (fun _ ↦ rfl)
        simp only [hbw, ↓reduceIte, Bool.false_eq_true, Finset.prod_const_one, mul_one]
      · have hne : bitWeight z ≠ 0 := fun h0 ↦ hz (funext ((bitWeight_eq_zero_iff z).mp h0))
        simp only [hz, hne, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin s ↦ false)]
    simp only [Finset.mem_univ, ↓reduceIte]
  · simp only [Bool.true_eq_false, ↓reduceIte, IsEmpty.forall_iff, true_and, Fin.forall_fin_one,
      hx, zero_add]
    let eBit : Fin s → (Fin s → Bool) := fun i j ↦ decide (j = i)
    have heBit_inj : Function.Injective eBit := by
      intro i₁ i₂ h
      have h1 := congrFun h i₁
      simp only [eBit, decide_true] at h1
      exact decide_eq_true_iff.mp h1.symm
    have hprod_eBit : ∀ i : Fin s,
        (∏ j : Fin s, if eBit i j = true then a j else 1) = a i := by
      intro i
      rw [Finset.prod_eq_single i]
      · simp [eBit]
      · intro j _ hji; simp [eBit, hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hfilt : Finset.univ.filter (fun z : Fin s → Bool ↦ bitWeight z = 1) =
        Finset.univ.image eBit := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        bitWeight_eq_one_iff, eBit]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩; exact ⟨i, hi.symm⟩
    have hzero :
        (∑ z : Fin s → Bool,
          (∏ i : Fin s, if z i = true then a i else 1) * (if bitWeight z = 1 then (1 : ℂ) else 0)) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin s → Bool ↦ bitWeight z = 1),
          (∏ i : Fin s, if z i = true then a i else 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases h1 : bitWeight z = 1 <;> simp [h1]
    rw [hzero, hfilt, Finset.sum_image (fun i _ j _ h ↦ heBit_inj h)]
    exact Finset.sum_congr rfl fun i _ ↦ hprod_eBit i

/-- Tensor product of `s` branches `Z_box(1, r, a_i)` (`s → s * r`). -/
def zBoxBranchRow (r : ℕ) : {s : ℕ} → (Fin s → ℂ) → ZXWDiag s (s * r)
  | 0, _ => (ZXWDiag.empty).cast rfl (Nat.zero_mul r).symm
  | s + 1, a =>
    ((zBoxBranchRow r (fun i ↦ a i.castSucc)).tens (ZXWDiag.zBox 1 r (a (Fin.last s)))).cast
      rfl (Nat.succ_mul s r).symm

/-- Tensor product of `r` copies of `pinkSpider s 1 false` (`r * s → r`). -/
noncomputable def pinkMergeRow (s : ℕ) : (r : ℕ) → ZXWDiag (r * s) r
  | 0 => (ZXWDiag.empty).cast (Nat.zero_mul s).symm rfl
  | r + 1 => ((pinkMergeRow s r).tens (pinkSpider s 1 false)).cast (Nat.succ_mul r s).symm rfl

/-- Wire permutation transposing an `s × r` grid into an `r × s` grid:
input wire `i * r + j` goes to output wire `j * s + i`. -/
private def gridTransposeEquivAux (s r : ℕ) : Equiv.Perm (Fin (s * r)) where
  toFun k :=
    if hr : r = 0 then
      False.elim (by have h : k.val < s * 0 := lt_of_lt_of_eq k.isLt (by rw [hr]); omega)
    else ⟨(k.val % r) * s + k.val / r, by
      have h1 : k.val % r < r := Nat.mod_lt _ (Nat.pos_of_ne_zero hr)
      have h2 : k.val / r < s :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm s r))
      nlinarith⟩
  invFun k :=
    if hs : s = 0 then
      False.elim (by have h : k.val < 0 * r := lt_of_lt_of_eq k.isLt (by rw [hs]); omega)
    else ⟨(k.val % s) * r + k.val / s, by
      have h1 : k.val % s < s := Nat.mod_lt _ (Nat.pos_of_ne_zero hs)
      have h2 : k.val / s < r := Nat.div_lt_of_lt_mul k.isLt
      nlinarith⟩
  left_inv k := by
    by_cases hr : r = 0
    · exfalso; have h : k.val < s * 0 := lt_of_lt_of_eq k.isLt (by rw [hr]); omega
    · by_cases hs : s = 0
      · exfalso; have h : k.val < 0 * r := lt_of_lt_of_eq k.isLt (by rw [hs]); omega
      · simp only [hr, hs, ↓reduceDIte]
        have h1 : k.val % r < r := Nat.mod_lt _ (Nat.pos_of_ne_zero hr)
        have h2 : k.val / r < s :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm s r))
        ext
        dsimp only
        have hmod : ((k.val % r) * s + k.val / r) % s = k.val / r := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
        have hdiv : ((k.val % r) * s + k.val / r) / s = k.val % r := by
          rw [mul_comm (k.val % r) s, Nat.mul_add_div (Nat.pos_of_ne_zero hs),
            Nat.div_eq_of_lt h2, Nat.add_zero]
        rw [hmod, hdiv]
        have := Nat.div_add_mod k.val r
        linarith
  right_inv k := by
    by_cases hs : s = 0
    · exfalso; have h : k.val < 0 * r := lt_of_lt_of_eq k.isLt (by rw [hs]); omega
    · by_cases hr : r = 0
      · exfalso; have h : k.val < s * 0 := lt_of_lt_of_eq k.isLt (by rw [hr]); omega
      · simp only [hr, hs, ↓reduceDIte]
        have h1 : k.val % s < s := Nat.mod_lt _ (Nat.pos_of_ne_zero hs)
        have h2 : k.val / s < r := Nat.div_lt_of_lt_mul k.isLt
        ext
        dsimp only
        have hmod : ((k.val % s) * r + k.val / s) % r = k.val / s := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
        have hdiv : ((k.val % s) * r + k.val / s) / r = k.val % s := by
          rw [mul_comm (k.val % s) r, Nat.mul_add_div (Nat.pos_of_ne_zero hr),
            Nat.div_eq_of_lt h2, Nat.add_zero]
        rw [hmod, hdiv]
        have := Nat.div_add_mod k.val s
        linarith

/-- Parallel `W`-connected green boxes `a : Fin s → ℂ` feeding `r` shared pink XOR spiders
(LHS of Appendix A.1 Lemma 12, ). -/
noncomputable def wFuseParallelDiag (r : ℕ) {s : ℕ} (a : Fin s → ℂ) : ZXWDiag 1 r :=
  ((pinkMergeRow s r).cast (Nat.mul_comm r s) rfl).comp
    ((permDiag (gridTransposeEquivAux s r)).comp ((zBoxBranchRow r a).comp (wSpider s)))

private theorem interp_zBoxBranchRow (r : ℕ) {s : ℕ} (a : Fin s → ℂ)
    (y : Fin (s * r) → Bool) (x : Fin s → Bool) :
    (zBoxBranchRow r a).interp y x =
      ∏ i : Fin s,
        (if ∀ j : Fin r, y ⟨i.val * r + j.val, by nlinarith [i.isLt, j.isLt]⟩ = x i then
          (if x i = true then a i else 1)
         else 0) := by
  induction s with
  | zero =>
    rw [zBoxBranchRow, interp_cast, qCast_apply, interp_empty, Finset.univ_eq_empty,
      Finset.prod_empty]
    have hEq : (fun i : Fin 0 ↦ y (Fin.cast (Nat.zero_mul r).symm i)) =
        (fun j : Fin 0 ↦ x (Fin.cast rfl j)) := funext fun i ↦ Fin.elim0 i
    rw [hEq, Matrix.one_apply_eq]
  | succ s ih =>
    rw [zBoxBranchRow, interp_cast, qCast_apply, interp_tens, qKron_apply,
      ih (fun i ↦ a i.castSucc), interp_zBox, zBoxMatrix_apply, Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcast : ∀ j : Fin r,
          (Fin.castAdd r (⟨i.val * r + j.val, by nlinarith [i.isLt, j.isLt]⟩ : Fin (s * r))).cast
            (Nat.succ_mul s r).symm =
          ⟨i.val * r + j.val, by nlinarith [i.isLt, j.isLt]⟩ := fun j ↦
        Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])
      have hxi : x (Fin.cast rfl (Fin.castAdd 1 i)) = x i.castSucc := by
        congr 1
      simp_rw [hcast, hxi]
      rfl
    · have hcast : ∀ j : Fin r,
          (Fin.natAdd (s * r) j).cast (Nat.succ_mul s r).symm =
          ⟨s * r + j.val, by nlinarith [j.isLt]⟩ := fun j ↦
        Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd])
      have hlast : Fin.natAdd s (0 : Fin 1) = Fin.last s :=
        Fin.ext (by simp only [Fin.val_natAdd, Fin.val_zero, Nat.add_zero, Fin.val_last])
      simp_rw [hcast]
      simp only [Fin.cast_refl, id_eq]
      cases hxl : x (Fin.last s)
      · have h0 : x (Fin.natAdd s (0 : Fin 1)) = false := by rw [hlast]; exact hxl
        by_cases hall : ∀ j : Fin r, y ⟨s * r + j.val, by nlinarith [j.isLt]⟩ = false <;>
          simp [Fin.forall_fin_one, h0, hall]
      · have h1 : x (Fin.natAdd s (0 : Fin 1)) = true := by rw [hlast]; exact hxl
        by_cases hall : ∀ j : Fin r, y ⟨s * r + j.val, by nlinarith [j.isLt]⟩ = true <;>
          simp [Fin.forall_fin_one, h1, hall]

private theorem interp_pinkMergeRow (s r : ℕ) (y : Fin r → Bool) (x : Fin (r * s) → Bool) :
    (pinkMergeRow s r).interp y x =
      if ∀ j : Fin r,
        y j = xorBits (fun i : Fin s ↦ x ⟨j.val * s + i.val, by nlinarith [j.isLt, i.isLt]⟩)
      then 1 else 0 := by
  induction r with
  | zero =>
    rw [pinkMergeRow, interp_cast, qCast_apply, interp_empty]
    have hEq : (fun i : Fin 0 ↦ y (Fin.cast rfl i)) =
        (fun j : Fin 0 ↦ x (Fin.cast (Nat.zero_mul s).symm j)) := funext fun i ↦ Fin.elim0 i
    rw [hEq, Matrix.one_apply_eq]
    simp only [IsEmpty.forall_iff, ↓reduceIte]
  | succ r ih =>
    simp only [pinkMergeRow, interp_cast, qCast_apply, interp_tens, qKron_apply, ih,
      interp_pinkSpider, xorBits_one, Fin.cast_refl, id_eq]
    have hcastL : ∀ (j : Fin r) (i : Fin s),
        (Fin.castAdd s (⟨j.val * s + i.val, by nlinarith [j.isLt, i.isLt]⟩ : Fin (r * s))).cast
          (Nat.succ_mul r s).symm =
        ⟨j.val * s + i.val, by nlinarith [j.isLt, i.isLt]⟩ := fun j i ↦
      Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])
    have hcastR : ∀ i : Fin s,
        (Fin.natAdd (r * s) i).cast (Nat.succ_mul r s).symm =
        ⟨r * s + i.val, by nlinarith [i.isLt]⟩ := fun i ↦
      Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd])
    simp_rw [hcastL, hcastR]
    have hl : Fin.natAdd r (0 : Fin 1) = Fin.last r := Fin.ext (by simp)
    have hlast_xor :
        ((y (Fin.natAdd r 0) ^^
          xorBits (fun i : Fin s ↦ x ⟨r * s + i.val, by nlinarith [i.isLt]⟩)) = false) ↔
        y (Fin.last r) = xorBits (fun i : Fin s ↦ x ⟨r * s + i.val, by nlinarith [i.isLt]⟩) := by
      rw [hl]
      cases y (Fin.last r) <;>
        cases xorBits (fun i : Fin s ↦ x ⟨r * s + i.val, by nlinarith [i.isLt]⟩) <;> simp
    simp only [hlast_xor]
    have hsplit :
        ((∀ j : Fin r,
            y (Fin.castAdd 1 j) =
              xorBits (fun i : Fin s ↦ x ⟨j.val * s + i.val, by nlinarith [j.isLt, i.isLt]⟩)) ∧
          y (Fin.last r) =
            xorBits (fun i : Fin s ↦ x ⟨r * s + i.val, by nlinarith [i.isLt]⟩)) ↔
        (∀ j : Fin (r + 1),
          y j =
            xorBits (fun i : Fin s ↦ x ⟨j.val * s + i.val, by nlinarith [j.isLt, i.isLt]⟩)) := by
      constructor
      · rintro ⟨h1, h2⟩ j
        refine Fin.lastCases ?_ (fun j' ↦ h1 j') j
        exact h2
      · intro hall
        exact ⟨fun j ↦ hall (Fin.castAdd 1 j), hall (Fin.last r)⟩
    by_cases h : ∀ j : Fin (r + 1),
        y j = xorBits (fun i : Fin s ↦ x ⟨j.val * s + i.val, by nlinarith [j.isLt, i.isLt]⟩)
    · rcases hsplit.mpr h with ⟨h1, h2⟩
      simp only [h1, h2, h, implies_true, ↓reduceIte, mul_one]
    · by_cases h1 : ∀ j : Fin r,
          y (Fin.castAdd 1 j) =
            xorBits (fun i : Fin s ↦ x ⟨j.val * s + i.val, by nlinarith [j.isLt, i.isLt]⟩)
      · have h2 : y (Fin.last r) ≠
            xorBits (fun i : Fin s ↦ x ⟨r * s + i.val, by nlinarith [i.isLt]⟩) :=
          fun h2 ↦ h (hsplit.mp ⟨h1, h2⟩)
        simp only [h2, h, ↓reduceIte, mul_zero]
      · simp only [h1, h, ↓reduceIte, zero_mul]

/-- Appendix A.1 Lemma 12: For any `r, s ≥ 0` and arbitrary complex
coefficients `a : Fin s → ℂ`, `s` parallel `W`-connected green boxes feeding `r` shared pink
spiders fuse into a single green box `Z_box(1, r, ∑ i, a i)`. -/
theorem lemma_wfuse1_parallel (r : ℕ) {s : ℕ} (a : Fin s → ℂ) :
    (wFuseParallelDiag r a).interp = (ZXWDiag.zBox 1 r (∑ i, a i)).interp := by
  ext y x
  rw [wFuseParallelDiag, interp_comp, interp_comp, interp_comp]
  have hmerge : ∀ u : Fin (s * r) → Bool,
      (((pinkMergeRow s r).cast (Nat.mul_comm r s) rfl).interp *
        (permDiag (gridTransposeEquivAux s r)).interp) y u =
      if ∀ j : Fin r,
        y j = xorBits (fun i : Fin s ↦ u ⟨i.val * r + j.val, by nlinarith [i.isLt, j.isLt]⟩)
      then 1 else 0 := by
    intro u
    rw [← interp_comp, interp_comp_permDiag, interp_cast, qCast_apply, interp_pinkMergeRow]
    congr 1
    refine propext (forall_congr' fun j ↦ ?_)
    simp only [Fin.cast_refl, id_eq]
    have hfn :
        (fun i : Fin s ↦
          (u ∘ ⇑(gridTransposeEquivAux s r).symm)
            (Fin.cast (Nat.mul_comm r s) ⟨j.val * s + i.val, by nlinarith [j.isLt, i.isLt]⟩)) =
        (fun i : Fin s ↦ u ⟨i.val * r + j.val, by nlinarith [i.isLt, j.isLt]⟩) := by
      funext i
      simp only [Function.comp_apply]
      congr 1
      have hs : s ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      change (if hs' : s = 0 then _ else _) = _
      simp only [hs, ↓reduceDIte]
      ext
      dsimp only
      simp only [Fin.val_cast]
      have hmod : (j.val * s + i.val) % s = i.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      have hdiv : (j.val * s + i.val) / s = j.val := by
        rw [mul_comm j.val s, Nat.mul_add_div (Nat.pos_of_ne_zero hs),
          Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      rw [hmod, hdiv]
    rw [hfn]
  have hmul_assoc :
      (((pinkMergeRow s r).cast (Nat.mul_comm r s) rfl).interp *
        ((permDiag (gridTransposeEquivAux s r)).interp *
          ((zBoxBranchRow r a).interp * (wSpider s).interp))) =
      ((((pinkMergeRow s r).cast (Nat.mul_comm r s) rfl).interp *
        (permDiag (gridTransposeEquivAux s r)).interp) *
          (zBoxBranchRow r a).interp) * (wSpider s).interp := by
    simp only [Matrix.mul_assoc]
  rw [hmul_assoc, Matrix.mul_apply]
  have hmid : ∀ z : Fin s → Bool,
      ((((pinkMergeRow s r).cast (Nat.mul_comm r s) rfl).interp *
        (permDiag (gridTransposeEquivAux s r)).interp) * (zBoxBranchRow r a).interp) y z =
      (if ∀ j : Fin r, y j = xorBits z then 1 else 0) *
      (∏ i : Fin s, if z i = true then a i else 1) := by
    intro z
    rw [Matrix.mul_apply]
    let u0 : Fin (s * r) → Bool := fun k ↦
      if hr : r = 0 then false
      else z ⟨k.val / r, Nat.div_lt_of_lt_mul (mul_comm s r ▸ k.isLt)⟩
    have hu0 : ∀ (i : Fin s) (j : Fin r),
        u0 ⟨i.val * r + j.val, by nlinarith [i.isLt, j.isLt]⟩ = z i := by
      intro i j
      have hr : r ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
      simp only [u0, hr, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      rw [mul_comm i.val r, Nat.mul_add_div (Nat.pos_of_ne_zero hr),
        Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hbranch : ∀ u : Fin (s * r) → Bool,
        (zBoxBranchRow r a).interp u z =
        if u = u0 then ∏ i : Fin s, (if z i = true then a i else 1) else 0 := by
      intro u
      rw [interp_zBoxBranchRow]
      by_cases hu : u = u0
      · subst hu
        simp only [hu0, implies_true, ↓reduceIte]
      · simp only [hu, ↓reduceIte]
        have hex : ∃ k : Fin (s * r), u k ≠ u0 k := by
          by_contra hall; push Not at hall; exact hu (funext hall)
        rcases hex with ⟨k, hk⟩
        have hr : r ≠ 0 := by
          intro hr0; have h : k.val < s * 0 := lt_of_lt_of_eq k.isLt (by rw [hr0]); omega
        let i : Fin s := ⟨k.val / r, Nat.div_lt_of_lt_mul (mul_comm s r ▸ k.isLt)⟩
        let j : Fin r := ⟨k.val % r, Nat.mod_lt _ (Nat.pos_of_ne_zero hr)⟩
        have hk_eq : (⟨i.val * r + j.val, by nlinarith [i.isLt, j.isLt]⟩ : Fin (s * r)) = k := by
          ext; dsimp only [i, j]; have := Nat.div_add_mod k.val r; linarith
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hnot :
            ¬∀ j' : Fin r, u ⟨i.val * r + j'.val, by nlinarith [i.isLt, j'.isLt]⟩ = z i := by
          intro hall
          have h1 := hall j
          rw [hk_eq] at h1
          have h2 : u0 k = z i := by rw [← hk_eq]; exact hu0 i j
          exact hk (h1.trans h2.symm)
        simp only [hnot, ↓reduceIte]
    simp_rw [hbranch, hmerge]
    have hterm : ∀ u : Fin (s * r) → Bool,
        (if ∀ j : Fin r,
          y j = xorBits (fun i : Fin s ↦ u ⟨i.val * r + j.val, by nlinarith [i.isLt, j.isLt]⟩)
         then (1 : ℂ) else 0) *
        (if u = u0 then ∏ i : Fin s, (if z i = true then a i else 1) else 0) =
        if u = u0 then
          (if ∀ j : Fin r, y j = xorBits z then (1 : ℂ) else 0) *
          (∏ i : Fin s, if z i = true then a i else 1)
        else 0 := by
      intro u
      by_cases hu : u = u0
      · subst hu; simp only [hu0, ↓reduceIte]
      · simp only [hu, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ u0]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hmid]
  have hsc := congrFun (congrFun (lemma_wfuse1_scalar a) ![]) x
  rw [interp_comp, Matrix.mul_apply, interp_zBox, zBoxMatrix_apply] at hsc
  simp_rw [interp_zBoxRow0] at hsc
  rw [interp_zBox, zBoxMatrix_apply]
  cases hx : x 0
  · have hsum_eq :
        (∑ z : Fin s → Bool,
          (if ∀ j : Fin r, y j = xorBits z then (1 : ℂ) else 0) *
          (∏ i : Fin s, if z i = true then a i else 1) * (wSpider s).interp z x) =
        (if ∀ j : Fin r, y j = false then (1 : ℂ) else 0) *
        (∑ z : Fin s → Bool,
          (∏ i : Fin s, if z i = true then a i else 1) * (wSpider s).interp z x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [interp_wSpider, hx]
      by_cases h0 : bitWeight z = 0
      · rw [xorBits_of_bitWeight_eq_zero h0]; simp [h0]
      · simp [h0]
    rw [hsum_eq, hsc]
    simp [Fin.forall_fin_one, IsEmpty.forall_iff, hx]
  · have hsum_eq :
        (∑ z : Fin s → Bool,
          (if ∀ j : Fin r, y j = xorBits z then (1 : ℂ) else 0) *
          (∏ i : Fin s, if z i = true then a i else 1) * (wSpider s).interp z x) =
        (if ∀ j : Fin r, y j = true then (1 : ℂ) else 0) *
        (∑ z : Fin s → Bool,
          (∏ i : Fin s, if z i = true then a i else 1) * (wSpider s).interp z x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [interp_wSpider, hx]
      by_cases h1 : bitWeight z = 1
      · rw [xorBits_of_bitWeight_eq_one h1]; simp [h1]
      · simp [h1]
    rw [hsum_eq, hsc]
    simp [Fin.forall_fin_one, IsEmpty.forall_iff, hx]

end ZXWDiag

end Papers.arxiv_2212_04462
