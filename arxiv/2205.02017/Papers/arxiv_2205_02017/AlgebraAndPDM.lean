module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, Christiane
   Quesne, "So (2, 1) algebra, local Fermi velocity, and position-dependent mass Dirac
   equation", arXiv:2205.02017 (v2), https://arxiv.org/abs/2205.02017, DOI:
   https://doi.org/10.1088/1751-8121/ac8588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2205_02017.Defs

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-! # $\mathrm{so}(2, 1)$ Algebra and Position-Dependent Mass Operators

Formalization of the $\mathrm{so}(2, 1)$ Lie algebra, Casimir operator and ladder shifts,
von Roos PDM kinetic energy operator and ambiguity reduction, differential $\mathrm{so}(2, 1)$
realization, separation-of-variables Casimir reduction, and Liouville equivalence under standard
Lean axioms (`main-bis.tex:95-170`, `arXiv:2205.02017v2`).
-/

public section

namespace Papers.arxiv_2205_02017

noncomputable section

open scoped ContDiff Matrix

/-! ### Abstract $\mathrm{so}(2, 1)$ Lie algebra, Casimir operator, and ladder action -/

/-- An $\mathrm{so}(2, 1)$ triple with `2 • J0 ≠ 0` yields an $\mathfrak{sl}_2$ triple. -/
theorem IsSo21Triple.toIsSl2Triple {L : Type*} [LieRing L] {J0 Jp Jm : L}
    (t : IsSo21Triple J0 Jp Jm) (h : 2 • J0 ≠ 0) : IsSl2Triple (2 • J0) Jp (-Jm) where
  h_ne_zero := h
  lie_e_f := by rw [lie_neg, t.lie_jp_jm, neg_neg]
  lie_h_e_nsmul := by rw [nsmul_lie, t.lie_j0_jp]
  lie_h_f_nsmul := by rw [nsmul_lie, lie_neg, t.lie_j0_jm, neg_neg, smul_neg, neg_neg]

/-- An $\mathfrak{sl}_2$ triple `(2 • J0, Jp, -Jm)` gives an $\mathrm{so}(2, 1)$ triple. -/
theorem IsSo21Triple.of_isSl2Triple {L : Type*} [LieRing L] [IsAddTorsionFree L]
    {J0 Jp Jm : L} (t : IsSl2Triple (2 • J0) Jp (-Jm)) : IsSo21Triple J0 Jp Jm where
  lie_jp_jm := by have h := t.lie_e_f; rw [lie_neg, neg_eq_iff_eq_neg] at h; exact h
  lie_j0_jp := by
    have h := t.lie_h_e_nsmul; rw [nsmul_lie] at h
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (by norm_num) (AddCommute.all _ _) h
  lie_j0_jm := by
    have h := t.lie_h_f_nsmul
    rw [nsmul_lie, lie_neg, smul_neg, smul_neg, neg_neg] at h
    have h' : 2 • ⁅J0, Jm⁆ = 2 • (-Jm) := by rw [smul_neg, ← h, neg_neg]
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (by norm_num)
      (AddCommute.all _ _) h'

/-- Equivalence between `IsSo21Triple J0 Jp Jm` and `IsSl2Triple (2 • J0) Jp (-Jm)`. -/
theorem isSo21Triple_iff_isSl2Triple {L : Type*} [LieRing L] [IsAddTorsionFree L]
    {J0 Jp Jm : L} (h : 2 • J0 ≠ 0) :
    IsSo21Triple J0 Jp Jm ↔ IsSl2Triple (2 • J0) Jp (-Jm) :=
  ⟨fun t ↦ t.toIsSl2Triple h, IsSo21Triple.of_isSl2Triple⟩

/-- Both orderings of the $\mathrm{so}(2, 1)$ Casimir agree. -/
theorem casimirPlus_eq_casimirMinus {A : Type*} [Ring A] {J0 Jp Jm : A}
    (h_jp_jm : Jp * Jm - Jm * Jp = -(2 • J0)) :
    casimirPlus J0 Jp Jm = casimirMinus J0 Jp Jm := by
  have hcomm : Jm * Jp = Jp * Jm + 2 • J0 :=
    eq_add_of_sub_eq' (by rw [← neg_sub, h_jp_jm, neg_neg])
  rw [casimirPlus_apply, casimirMinus_apply, hcomm, two_nsmul]; abel

/-- The Casimir element commutes with `J0`. -/
theorem casimirPlus_comm_J0 {A : Type*} [Ring A] {J0 Jp Jm : A}
    (h_j0_jp : J0 * Jp - Jp * J0 = Jp) (h_j0_jm : J0 * Jm - Jm * J0 = -Jm) :
    J0 * casimirPlus J0 Jp Jm = casimirPlus J0 Jp Jm * J0 := by
  have hp : J0 * Jp = Jp * J0 + Jp := eq_add_of_sub_eq' h_j0_jp
  have hm : J0 * Jm = Jm * J0 - Jm :=
    (eq_add_of_sub_eq' h_j0_jm).trans (sub_eq_add_neg _ _).symm
  calc
    J0 * casimirPlus J0 Jp Jm
      = J0 * (J0 ^ 2 - J0) - (J0 * Jp) * Jm := by
        simp only [casimirPlus_apply, mul_sub, mul_assoc]
    _ = (J0 ^ 2 - J0) * J0 - Jp * (J0 * Jm) - Jp * Jm := by
        rw [hp, mul_sub, sub_mul, sq, mul_assoc, add_mul, mul_assoc]; abel
    _ = (J0 ^ 2 - J0) * J0 - Jp * (Jm * J0 - Jm) - Jp * Jm := by rw [hm]
    _ = casimirPlus J0 Jp Jm * J0 := by
        simp only [casimirPlus_apply, mul_sub, sub_mul, mul_assoc]; abel

/-- The Casimir element commutes with `Jp`. -/
theorem casimirPlus_comm_Jp {A : Type*} [Ring A] {J0 Jp Jm : A}
    (h_jp_jm : Jp * Jm - Jm * Jp = -(2 • J0)) (h_j0_jp : J0 * Jp - Jp * J0 = Jp) :
    Jp * casimirPlus J0 Jp Jm = casimirPlus J0 Jp Jm * Jp := by
  have hp : J0 * Jp = Jp * J0 + Jp := eq_add_of_sub_eq' h_j0_jp
  have hcomm : Jp * Jm = Jm * Jp - 2 • J0 :=
    (eq_add_of_sub_eq' h_jp_jm).trans (sub_eq_add_neg _ _).symm
  have hsq : J0 ^ 2 * Jp = Jp * J0 ^ 2 + 2 • (Jp * J0) + Jp := by
    calc J0 ^ 2 * Jp = J0 * (J0 * Jp) := by rw [sq, mul_assoc]
      _ = (Jp * J0 + Jp) * J0 + (Jp * J0 + Jp) := by rw [hp, mul_add, ← mul_assoc, hp]
      _ = Jp * J0 ^ 2 + 2 • (Jp * J0) + Jp := by rw [add_mul, mul_assoc, ← sq, two_nsmul]; abel
  calc
    Jp * casimirPlus J0 Jp Jm
      = Jp * J0 ^ 2 - Jp * J0 - Jp * (Jm * Jp - 2 • J0) := by
        rw [casimirPlus_apply, mul_sub, mul_sub, hcomm]
    _ = (Jp * J0 ^ 2 + 2 • (Jp * J0) + Jp - (Jp * J0 + Jp)) - Jp * Jm * Jp := by
        rw [mul_sub Jp (Jm * Jp) (2 • J0), ← mul_assoc Jp Jm Jp, two_nsmul, mul_add]; abel
    _ = casimirPlus J0 Jp Jm * Jp := by rw [← hp, ← hsq, casimirPlus_apply, sub_mul, sub_mul]

/-- The Casimir element commutes with `Jm`. -/
theorem casimirPlus_comm_Jm {A : Type*} [Ring A] {J0 Jp Jm : A}
    (h_jp_jm : Jp * Jm - Jm * Jp = -(2 • J0)) (h_j0_jm : J0 * Jm - Jm * J0 = -Jm) :
    Jm * casimirPlus J0 Jp Jm = casimirPlus J0 Jp Jm * Jm := by
  have hcomm' : Jm * Jp - Jp * Jm = -(2 • (-J0)) := by
    rw [smul_neg, ← neg_sub, h_jp_jm, neg_neg]
  have h0' : (-J0) * Jm - Jm * (-J0) = Jm := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub, h_j0_jm, neg_neg]
  have hcas : casimirPlus (-J0) Jm Jp = casimirPlus J0 Jp Jm := by
    rw [casimirPlus_eq_casimirMinus h_jp_jm, casimirPlus_apply, casimirMinus_apply, neg_sq,
      sub_neg_eq_add]
  simpa only [hcas] using casimirPlus_comm_Jp hcomm' h0'

/-- Raising ladder action on `J0` and Casimir eigenstates. -/
theorem ladder_raise_eigenvalue {R A V : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    {J0 Jp Jm : A} (h_jp_jm : Jp * Jm - Jm * Jp = -(2 • J0))
    (h_j0_jp : J0 * Jp - Jp * J0 = Jp) {v : V} {s k : R}
    (hv0 : J0 • v = s • v) (hvC : casimirPlus J0 Jp Jm • v = (k * (k - 1)) • v) :
    J0 • (Jp • v) = (s + 1) • (Jp • v) ∧
      casimirPlus J0 Jp Jm • (Jp • v) = (k * (k - 1)) • (Jp • v) := by
  refine ⟨?_, ?_⟩
  · have hp : J0 * Jp = Jp * J0 + Jp := eq_add_of_sub_eq' h_j0_jp
    calc J0 • (Jp • v) = (Jp * J0 + Jp) • v := by rw [← mul_smul, hp]
      _ = s • (Jp • v) + (1 : R) • (Jp • v) := by
        rw [add_smul, mul_smul, hv0, ← smul_comm s Jp v, one_smul]
      _ = (s + 1) • (Jp • v) := (add_smul s 1 (Jp • v)).symm
  · rw [← mul_smul, ← casimirPlus_comm_Jp h_jp_jm h_j0_jp, mul_smul, hvC, ← smul_comm]

/-- Lowering ladder action on `J0` and Casimir eigenstates. -/
theorem ladder_lower_eigenvalue {R A V : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    {J0 Jp Jm : A} (h_jp_jm : Jp * Jm - Jm * Jp = -(2 • J0))
    (h_j0_jm : J0 * Jm - Jm * J0 = -Jm) {v : V} {s k : R}
    (hv0 : J0 • v = s • v) (hvC : casimirPlus J0 Jp Jm • v = (k * (k - 1)) • v) :
    J0 • (Jm • v) = (s - 1) • (Jm • v) ∧
      casimirPlus J0 Jp Jm • (Jm • v) = (k * (k - 1)) • (Jm • v) := by
  have hcomm' : Jm * Jp - Jp * Jm = -(2 • (-J0)) := by
    rw [smul_neg, ← neg_sub, h_jp_jm, neg_neg]
  have h0' : (-J0) * Jm - Jm * (-J0) = Jm := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub, h_j0_jm, neg_neg]
  have hcas : casimirPlus (-J0) Jm Jp = casimirPlus J0 Jp Jm := by
    rw [casimirPlus_eq_casimirMinus h_jp_jm, casimirPlus_apply, casimirMinus_apply, neg_sq,
      sub_neg_eq_add]
  have h := ladder_raise_eigenvalue hcomm' h0' (by rw [neg_smul, hv0, neg_smul]) (hcas.symm ▸ hvC)
  exact ⟨neg_injective (by rw [← neg_smul, h.1, ← neg_smul]; congr 1; ring), hcas ▸ h.2⟩

/-- Iterated raising ladder action on `J0` and Casimir eigenstates (`s = k, k + 1, ...`). -/
theorem ladder_raise_pow_eigenvalue {R A V : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    {J0 Jp Jm : A} (h_jp_jm : Jp * Jm - Jm * Jp = -(2 • J0))
    (h_j0_jp : J0 * Jp - Jp * J0 = Jp) {v : V} {s k : R}
    (hv0 : J0 • v = s • v) (hvC : casimirPlus J0 Jp Jm • v = (k * (k - 1)) • v) (n : ℕ) :
    J0 • ((Jp ^ n) • v) = (s + (n : R)) • ((Jp ^ n) • v) ∧
      casimirPlus J0 Jp Jm • ((Jp ^ n) • v) = (k * (k - 1)) • ((Jp ^ n) • v) := by
  induction n with
  | zero => simpa only [pow_zero, one_smul, Nat.cast_zero, add_zero] using ⟨hv0, hvC⟩
  | succ n ih =>
    have hstep := ladder_raise_eigenvalue h_jp_jm h_j0_jp ih.1 ih.2
    rw [pow_succ', mul_smul, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact hstep

/-- Pointwise operator form of the raising ladder shift. -/
theorem ladder_raise_apply {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {J0 Jp C : V → V} {v : V} {s k : R}
    (hcomm0 : J0 (Jp v) - Jp (J0 v) = Jp v) (hcommC : C (Jp v) = Jp (C v))
    (hlin : ∀ c : R, Jp (c • v) = c • Jp v)
    (hv0 : J0 v = s • v) (hvC : C v = (k * (k - 1)) • v) :
    J0 (Jp v) = (s + 1) • Jp v ∧ C (Jp v) = (k * (k - 1)) • Jp v :=
  ⟨by rw [eq_add_of_sub_eq' hcomm0, hv0, hlin s, add_smul, one_smul], by rw [hcommC, hvC, hlin]⟩

/-- Pointwise operator form of the lowering ladder shift. -/
theorem ladder_lower_apply {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {J0 Jm C : V → V} {v : V} {s k : R}
    (hcomm0 : J0 (Jm v) - Jm (J0 v) = -Jm v) (hcommC : C (Jm v) = Jm (C v))
    (hlin : ∀ c : R, Jm (c • v) = c • Jm v)
    (hv0 : J0 v = s • v) (hvC : C v = (k * (k - 1)) • v) :
    J0 (Jm v) = (s - 1) • Jm v ∧ C (Jm v) = (k * (k - 1)) • Jm v :=
  ⟨by rw [eq_add_of_sub_eq' hcomm0, hv0, hlin s, sub_smul, one_smul]; abel,
    by rw [hcommC, hvC, hlin]⟩

/-- Non-vacuity witness: `2 × 2` real matrices form a non-trivial $\mathrm{so}(2, 1)$ triple. -/
theorem exists_isSo21Triple_matrix :
    ∃ (J0 Jp Jm : Matrix (Fin 2) (Fin 2) ℝ),
      @IsSo21Triple (Matrix (Fin 2) (Fin 2) ℝ) LieRing.ofAssociativeRing J0 Jp Jm ∧
        2 • J0 ≠ 0 ∧ casimirPlus J0 Jp Jm = (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let _ : LieRing (Matrix (Fin 2) (Fin 2) ℝ) := LieRing.ofAssociativeRing
  let J0 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, -(1 / 2)]
  let Jp : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let Jm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; -1, 0]
  refine ⟨J0, Jp, Jm, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [J0, Jp, Jm, LieRing.of_associative_ring_bracket]
  · ext i j; (fin_cases i <;> fin_cases j <;>
      simp [J0, Jp, LieRing.of_associative_ring_bracket]); norm_num
  · ext i j; (fin_cases i <;> fin_cases j <;>
      simp [J0, Jm, LieRing.of_associative_ring_bracket]); norm_num
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; simp [J0] at h00
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J0, Jp, Jm, casimirPlus_apply, sq] <;> norm_num

/-! ### Von Roos PDM kinetic operator and ambiguity reduction -/

private theorem hasDerivAt_ofReal_rpow {U : Set ℝ} (hU : IsOpen U) {M : ℝ → ℝ}
    (hM_pos : ∀ y ∈ U, 0 < M y) (hM : ContDiffOn ℝ 1 M U) {x : ℝ} (hx : x ∈ U) (p : ℝ) :
    HasDerivAt (fun t ↦ ((M t ^ p : ℝ) : ℂ)) ((p * M x ^ (p - 1) * deriv M x : ℝ) : ℂ) x := by
  have hdM := ((hM.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  exact ((Real.hasDerivAt_rpow_const (Or.inl (hM_pos x hx).ne')).comp x hdM).ofReal_comp

private theorem ofReal_rpow_mul {m : ℝ} (hm : 0 < m) (p q : ℝ) :
    ((m ^ p : ℝ) : ℂ) * ((m ^ q : ℝ) : ℂ) = ((m ^ (p + q) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add hm]

private theorem rpow_second_deriv_op {U : Set ℝ} (hU : IsOpen U) {M : ℝ → ℝ}
    (hM_pos : ∀ y ∈ U, 0 < M y) (hM : ContDiffOn ℝ 2 M U) {ψ : ℝ → ℂ} (hψ : ContDiffOn ℝ 2 ψ U)
    {x : ℝ} (hx : x ∈ U) (a b c : ℝ) (hsum : a + b + c = -1) :
    ((M x ^ a : ℝ) : ℂ) *
      deriv (fun t ↦ ((M t ^ b : ℝ) : ℂ) * deriv (fun u ↦ ((M u ^ c : ℝ) : ℂ) * ψ u) t) x =
      (M x : ℂ)⁻¹ * deriv (deriv ψ) x +
        ((b + 2 * c : ℝ) : ℂ) * Complex.ofReal (deriv M x) * (M x : ℂ)⁻¹ ^ 2 * deriv ψ x +
        (c : ℂ) * Complex.ofReal (deriv (deriv M) x) * (M x : ℂ)⁻¹ ^ 2 * ψ x +
        ((c * (b + c - 1) : ℝ) : ℂ) * Complex.ofReal (deriv M x) ^ 2 * (M x : ℂ)⁻¹ ^ 3 *
          ψ x := by
  have hM1 : ContDiffOn ℝ 1 M U := hM.of_le (by norm_num)
  have hM_at := hM.contDiffAt (hU.mem_nhds hx); have hψ_at := hψ.contDiffAt (hU.mem_nhds hx)
  have hdψ : HasDerivAt ψ (deriv ψ x) x := (hψ_at.differentiableAt (by norm_num)).hasDerivAt
  have hddψ : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x :=
    hψ_at.differentiableAt_deriv_two.hasDerivAt
  have hev : (fun t ↦ ((M t ^ b : ℝ) : ℂ) * deriv (fun u ↦ ((M u ^ c : ℝ) : ℂ) * ψ u) t) =ᶠ[nhds x]
      fun t ↦ (c : ℂ) * ((M t ^ (b + c - 1) : ℝ) : ℂ) * Complex.ofReal (deriv M t) * ψ t +
        ((M t ^ (b + c) : ℝ) : ℂ) * deriv ψ t := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hdψy := ((hψ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    rw [((hasDerivAt_ofReal_rpow hU hM_pos hM1 hy c).fun_mul hdψy).deriv, mul_add]
    have h1 : ((M y ^ b : ℝ) : ℂ) * ((M y ^ (c - 1) : ℝ) : ℂ) =
        ((M y ^ (b + c - 1) : ℝ) : ℂ) := by rw [ofReal_rpow_mul (hM_pos y hy)]; congr 2; ring
    congr 1
    · calc ((M y ^ b : ℝ) : ℂ) * (((c * M y ^ (c - 1) * deriv M y : ℝ) : ℂ) * ψ y) =
            (c : ℂ) * (((M y ^ b : ℝ) : ℂ) * ((M y ^ (c - 1) : ℝ) : ℂ)) *
              Complex.ofReal (deriv M y) * ψ y := by push_cast; ring
        _ = _ := by rw [h1]
    · rw [← mul_assoc, ofReal_rpow_mul (hM_pos y hy)]
  have ht1 := (((hasDerivAt_ofReal_rpow hU hM_pos hM1 hx (b + c - 1)).const_mul
    (c : ℂ)).fun_mul hM_at.differentiableAt_deriv_two.hasDerivAt.ofReal_comp).fun_mul hdψ
  have ht2 := (hasDerivAt_ofReal_rpow hU hM_pos hM1 hx (b + c)).fun_mul hddψ
  have hx0 := hM_pos x hx
  have hp : ∀ n : ℕ, ((M x ^ a : ℝ) : ℂ) * ((M x ^ (b + c - n) : ℝ) : ℂ) =
      (M x : ℂ)⁻¹ ^ (n + 1) := fun n ↦ by
    rw [ofReal_rpow_mul hx0, show a + (b + c - n) = -((n + 1 : ℕ) : ℝ) by push_cast; linarith,
      Real.rpow_neg hx0.le, Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
  set p1 := ((M x ^ a : ℝ) : ℂ) * ((M x ^ (b + c) : ℝ) : ℂ)
  set p2 := ((M x ^ a : ℝ) : ℂ) * ((M x ^ (b + c - 1) : ℝ) : ℂ)
  set p3 := ((M x ^ a : ℝ) : ℂ) * ((M x ^ (b + c - 1 - 1) : ℝ) : ℂ)
  have h1c : p1 = (M x : ℂ)⁻¹ := by dsimp only [p1]; simpa using hp 0
  have h2c : p2 = (M x : ℂ)⁻¹ ^ 2 := by dsimp only [p2]; simpa using hp 1
  have h3c : p3 = (M x : ℂ)⁻¹ ^ 3 := by
    dsimp only [p3]; rw [show b + c - 1 - 1 = b + c - ((2 : ℕ) : ℝ) by ring]; exact hp 2
  rw [hev.deriv_eq, (ht1.fun_add ht2).deriv]
  calc ((M x ^ a : ℝ) : ℂ) * _ =
      (c : ℂ) * (((((b + c - 1 : ℝ) : ℂ) * Complex.ofReal (deriv M x) ^ 2 * p3 +
          Complex.ofReal (deriv (deriv M) x) * p2) * ψ x) +
        Complex.ofReal (deriv M x) * p2 * deriv ψ x) +
      (((b + c : ℝ) : ℂ) * Complex.ofReal (deriv M x) * p2 * deriv ψ x +
        p1 * deriv (deriv ψ) x) := by simp only [p1, p2, p3]; push_cast; ring
    _ = _ := by rw [h1c, h2c, h3c]; push_cast; ring

private theorem vonRoos_branch_deriv {U : Set ℝ} (hU : IsOpen U) {M : ℝ → ℝ}
    (hM_pos : ∀ y ∈ U, 0 < M y) (hM : ContDiffOn ℝ 2 M U) {ψ : ℝ → ℂ} (hψ : ContDiffOn ℝ 2 ψ U)
    {x : ℝ} (hx : x ∈ U) (a b c : ℝ) (hsum : a + b + c = -1) :
    (((1 / 2 * M x) ^ a : ℝ) : ℂ) *
      deriv (fun t ↦ (((1 / 2 * M t) ^ b : ℝ) : ℂ) *
        deriv (fun u ↦ (((1 / 2 * M u) ^ c : ℝ) : ℂ) * ψ u) t) x =
      2 * ((M x : ℂ)⁻¹ * deriv (deriv ψ) x +
        ((b + 2 * c : ℝ) : ℂ) * Complex.ofReal (deriv M x) * (M x : ℂ)⁻¹ ^ 2 * deriv ψ x +
        (c : ℂ) * Complex.ofReal (deriv (deriv M) x) * (M x : ℂ)⁻¹ ^ 2 * ψ x +
        ((c * (b + c - 1) : ℝ) : ℂ) * Complex.ofReal (deriv M x) ^ 2 * (M x : ℂ)⁻¹ ^ 3 *
          ψ x) := by
  have hp' : ∀ (p t : ℝ), t ∈ U → (((1 / 2 * M t) ^ p : ℝ) : ℂ) =
      (((1 / 2 : ℝ) ^ p : ℝ) : ℂ) * ((M t ^ p : ℝ) : ℂ) := fun p t ht ↦ by
    rw [Real.mul_rpow (by norm_num) (hM_pos t ht).le, Complex.ofReal_mul]
  have hev2 : (fun t ↦ (((1 / 2 * M t) ^ b : ℝ) : ℂ) *
      deriv (fun u ↦ (((1 / 2 * M u) ^ c : ℝ) : ℂ) * ψ u) t) =ᶠ[nhds x]
      fun t ↦ (((1 / 2 : ℝ) ^ b : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ c : ℝ) : ℂ) *
        (((M t ^ b : ℝ) : ℂ) * deriv (fun u ↦ ((M u ^ c : ℝ) : ℂ) * ψ u) t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hevy : (fun u ↦ (((1 / 2 * M u) ^ c : ℝ) : ℂ) * ψ u) =ᶠ[nhds y]
        fun u ↦ (((1 / 2 : ℝ) ^ c : ℝ) : ℂ) * (((M u ^ c : ℝ) : ℂ) * ψ u) := by
      filter_upwards [hU.mem_nhds hy] with z hz; rw [hp' c z hz, mul_assoc]
    rw [hp' b y hy, hevy.deriv_eq, deriv_const_mul_field]; ring
  have h2 : (((1 / 2 : ℝ) ^ a : ℝ) : ℂ) *
      ((((1 / 2 : ℝ) ^ b : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ c : ℝ) : ℂ)) = 2 := by
    rw [ofReal_rpow_mul (by norm_num), ofReal_rpow_mul (by norm_num),
      show a + (b + c) = -1 by linarith, Real.rpow_neg_one]; norm_num
  rw [hp' a x hx, hev2.deriv_eq, deriv_const_mul_field,
    show (((1 / 2 : ℝ) ^ a : ℝ) : ℂ) * ((M x ^ a : ℝ) : ℂ) *
      ((((1 / 2 : ℝ) ^ b : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ c : ℝ) : ℂ) *
        deriv (fun t ↦ ((M t ^ b : ℝ) : ℂ) * deriv (fun u ↦ ((M u ^ c : ℝ) : ℂ) * ψ u) t) x) =
      ((((1 / 2 : ℝ) ^ a : ℝ) : ℂ) *
        ((((1 / 2 : ℝ) ^ b : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ c : ℝ) : ℂ))) *
      (((M x ^ a : ℝ) : ℂ) *
        deriv (fun t ↦ ((M t ^ b : ℝ) : ℂ) * deriv (fun u ↦ ((M u ^ c : ℝ) : ℂ) * ψ u) t) x)
      by ring, h2, rpow_second_deriv_op hU hM_pos hM hψ hx a b c hsum]

/-- Adding a potential `V` to the von Roos kinetic operator equals `pdmSchrodingerOp` with
effective potential `vonRoosVeff η β M V`. -/
theorem vonRoosKinetic_add_eq {U : Set ℝ} (hU : IsOpen U) {η β γ : ℝ} (hsum : η + β + γ = -1)
    {M V : ℝ → ℝ} (hM_pos : ∀ y ∈ U, 0 < M y) (hM : ContDiffOn ℝ 2 M U)
    {ψ : ℝ → ℂ} (hψ : ContDiffOn ℝ 2 ψ U) {x : ℝ} (hx : x ∈ U) :
    vonRoosKinetic η β γ M ψ x + (V x : ℂ) * ψ x =
      pdmSchrodingerOp M (vonRoosVeff η β M V) ψ x := by
  have hdM := ((hM.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hddψ := (hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt_deriv_two.hasDerivAt
  have hMinv := hdM.ofReal_comp.fun_inv (Complex.ofReal_ne_zero.mpr (hM_pos x hx).ne')
  have hpdm_deriv : deriv (fun t ↦ ((M t)⁻¹ : ℂ) * deriv ψ t) x =
      -(Complex.ofReal (deriv M x) * (M x : ℂ)⁻¹ ^ 2 * deriv ψ x) +
        (M x : ℂ)⁻¹ * deriv (deriv ψ) x := by rw [(hMinv.fun_mul hddψ).deriv]; ring
  have hb1 := vonRoos_branch_deriv hU hM_pos hM hψ hx η β γ hsum
  have hb2 := vonRoos_branch_deriv hU hM_pos hM hψ hx γ β η (by linarith)
  have hγ : γ = -1 - η - β := by linarith
  rw [vonRoosKinetic_apply, pdmSchrodingerOp_apply, vonRoosVeff_apply, hpdm_deriv, hb1, hb2]
  have hMx_ne : (M x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hM_pos x hx).ne'
  subst hγ; push_cast; field_simp; ring

/-- The BenDaniel–Duke ambiguity parameters satisfy `η + β + γ = -1`. -/
theorem benDanielDuke_param_sum : (0 : ℝ) + (-1) + 0 = -1 := by norm_num

/-- Effective potential for the BenDaniel–Duke ordering `(0, -1, 0)`. -/
theorem vonRoosVeff_benDanielDuke (M V : ℝ → ℝ) (x : ℝ) :
    vonRoosVeff 0 (-1) M V x = V x := by simp only [vonRoosVeff_apply]; ring

/-- The Zhu–Kroemer ambiguity parameters satisfy `η + β + γ = -1`. -/
theorem zhuKroemer_param_sum : (-1 / 2 : ℝ) + 0 + (-1 / 2) = -1 := by norm_num

/-- Effective potential for the Zhu–Kroemer ordering `(-1/2, 0, -1/2)`. -/
theorem vonRoosVeff_zhuKroemer (M V : ℝ → ℝ) (x : ℝ) :
    vonRoosVeff (-1 / 2) 0 M V x =
      V x + (1 / 2) * deriv (deriv M) x / M x ^ 2 - (3 / 4) * deriv M x ^ 2 / M x ^ 3 := by
  simp only [vonRoosVeff_apply]; ring

/-- The Mustafa–Mazharimousavi ambiguity parameters satisfy `η + β + γ = -1`. -/
theorem mustafaMazharimousavi_param_sum : (-1 / 4 : ℝ) + (-1 / 2) + (-1 / 4) = -1 := by norm_num

/-- Effective potential for the Mustafa–Mazharimousavi ordering `(-1/4, -1/2, -1/4)`. -/
theorem vonRoosVeff_mustafaMazharimousavi (M V : ℝ → ℝ) (x : ℝ) :
    vonRoosVeff (-1 / 4) (-1 / 2) M V x =
      V x + (1 / 4) * deriv (deriv M) x / M x ^ 2 - (7 / 16) * deriv M x ^ 2 / M x ^ 3 := by
  simp only [vonRoosVeff_apply]; ring

/-! ### PDM $\mathrm{so}(2, 1)$ differential operators, Casimir, and Liouville equivalence -/

private noncomputable def soGenPM (σ : ℂ) (M F G : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) : ℂ :=
  Complex.exp (σ * Complex.I * (φ : ℂ)) *
    (σ * (√(M x) : ℂ)⁻¹ * deriv (fun u ↦ Ψ u φ) x +
      (F x : ℂ) * (Complex.I * deriv (fun θ ↦ Ψ x θ) φ - σ * (1 / 2 : ℂ) * Ψ x φ) +
      (G x : ℂ) * Ψ x φ)

private theorem soGenPM_one : soGenPM 1 = soGenJPlus := by
  ext M F G Ψ x φ; simp [soGenPM, soGenJPlus_apply]

private theorem soGenPM_neg_one : soGenPM (-1) = soGenJMinus := by
  ext M F G Ψ x φ; simp only [soGenPM, soGenJMinus_apply]; congr 1 <;> ring

private theorem contDiffAt_uncurry {U : Set ℝ} (hU : IsOpen U) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ)) {x φ : ℝ} (hx : x ∈ U) :
    ContDiffAt ℝ 2 (Function.uncurry Ψ) (x, φ) :=
  hΨ.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, Set.mem_univ φ⟩)

private theorem diffAt_deriv_x_in_phi {U : Set ℝ} (hU : IsOpen U) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ)) (x φ : ℝ) (hx : x ∈ U) :
    DifferentiableAt ℝ (fun θ ↦ deriv (fun u ↦ Ψ u θ) x) φ :=
  ((contDiffAt_uncurry hU hΨ hx).comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1)) (φ, x)
    (contDiff_snd.prodMk contDiff_fst).contDiffAt).differentiableAt_deriv_snd

private theorem mixed_deriv_comm {U : Set ℝ} (hU : IsOpen U) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ)) {x φ : ℝ} (hx : x ∈ U) :
    deriv (fun u ↦ deriv (fun θ ↦ Ψ u θ) φ) x = deriv (fun θ ↦ deriv (fun u ↦ Ψ u θ) x) φ := by
  have hc : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry Ψ) (x, φ) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact contDiffAt_uncurry hU hΨ hx
  exact deriv_deriv_comm hc

private theorem hasDerivAt_cexp_i_mul (c : ℂ) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ Complex.exp (c * (θ : ℂ))) (Complex.exp (c * (φ : ℂ)) * c) φ :=
  (by simpa using (hasDerivAt_id φ).ofReal_comp.const_mul c :
    HasDerivAt (fun θ : ℝ ↦ c * (θ : ℂ)) c φ).cexp

private theorem hasDerivAt_inv_sqrt_ofReal {U : Set ℝ} (hU : IsOpen U) {M : ℝ → ℝ}
    (hM_pos : ∀ y ∈ U, 0 < M y) (hM : ContDiffOn ℝ 1 M U) {x : ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun u ↦ (√(M u) : ℂ)⁻¹) x := by
  have hdM := ((hM.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  exact ((hdM.sqrt (hM_pos x hx).ne').ofReal_comp.fun_inv
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hM_pos x hx)))).differentiableAt

private theorem deriv_phi_soGenPM (σ : ℂ) {U : Set ℝ} (hU : IsOpen U) (M F G : ℝ → ℝ)
    {Ψ : ℝ → ℝ → ℂ} (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ))
    {x φ : ℝ} (hx : x ∈ U) :
    deriv (fun θ ↦ soGenPM σ M F G Ψ x θ) φ =
      (Complex.exp (σ * Complex.I * (φ : ℂ)) * (σ * Complex.I)) *
        (σ * (√(M x) : ℂ)⁻¹ * deriv (fun u ↦ Ψ u φ) x +
          (F x : ℂ) * (Complex.I * deriv (fun θ ↦ Ψ x θ) φ - σ * (1 / 2 : ℂ) * Ψ x φ) +
          (G x : ℂ) * Ψ x φ) +
      Complex.exp (σ * Complex.I * (φ : ℂ)) *
        (σ * (√(M x) : ℂ)⁻¹ * deriv (fun θ ↦ deriv (fun u ↦ Ψ u θ) x) φ +
          (F x : ℂ) * (Complex.I * deriv (fun θ ↦ deriv (fun η ↦ Ψ x η) θ) φ -
            σ * (1 / 2 : ℂ) * deriv (fun θ ↦ Ψ x θ) φ) +
          (G x : ℂ) * deriv (fun θ ↦ Ψ x θ) φ) := by
  have hcφ : ContDiffAt ℝ 2 (fun θ ↦ Ψ x θ) φ :=
    (contDiffAt_uncurry hU hΨ hx).comp (f := fun θ : ℝ ↦ (x, θ)) φ
      (contDiffAt_const.prodMk contDiffAt_id)
  have hφ := (hcφ.differentiableAt (by norm_num)).hasDerivAt
  have hbody := (((diffAt_deriv_x_in_phi hU hΨ x φ hx).hasDerivAt.const_mul
    (σ * (√(M x) : ℂ)⁻¹)).fun_add
    (((hcφ.differentiableAt_deriv_two.hasDerivAt.const_mul Complex.I).fun_sub
      (hφ.const_mul (σ * (1 / 2 : ℂ)))).const_mul (F x : ℂ))).fun_add
    (hφ.const_mul (G x : ℂ))
  exact ((hasDerivAt_cexp_i_mul (σ * Complex.I) φ).fun_mul hbody).deriv

private theorem diffAt_deriv_phi_in_x {U : Set ℝ} (hU : IsOpen U) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ)) (x φ : ℝ) (hx : x ∈ U) :
    DifferentiableAt ℝ (fun u ↦ deriv (fun θ ↦ Ψ u θ) φ) x :=
  (contDiffAt_uncurry hU hΨ hx).differentiableAt_deriv_snd

private theorem deriv_x_soGenPM (σ : ℂ) {U : Set ℝ} (hU : IsOpen U) {M F G : ℝ → ℝ}
    (hM : ContDiffOn ℝ 1 M U) (hODE : IsSo21CoupledODE M F G U) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ)) {x φ : ℝ} (hx : x ∈ U) :
    deriv (fun u ↦ soGenPM σ M F G Ψ u φ) x =
      Complex.exp (σ * Complex.I * (φ : ℂ)) *
        (σ * (deriv (fun u ↦ (√(M u) : ℂ)⁻¹) x * deriv (fun s ↦ Ψ s φ) x +
            (√(M x) : ℂ)⁻¹ * deriv (fun u ↦ deriv (fun s ↦ Ψ s φ) u) x) +
          (((√(M x) * (1 - F x ^ 2) : ℝ) : ℂ) *
              (Complex.I * deriv (fun θ ↦ Ψ x θ) φ - σ * (1 / 2 : ℂ) * Ψ x φ) +
            (F x : ℂ) * (Complex.I * deriv (fun u ↦ deriv (fun θ ↦ Ψ u θ) φ) x -
              σ * (1 / 2 : ℂ) * deriv (fun u ↦ Ψ u φ) x)) +
          (((-√(M x) * F x * G x : ℝ) : ℂ) * Ψ x φ +
            (G x : ℂ) * deriv (fun u ↦ Ψ u φ) x)) := by
  have hcx : ContDiffAt ℝ 2 (fun u ↦ Ψ u φ) x :=
    (contDiffAt_uncurry hU hΨ hx).comp (f := fun u : ℝ ↦ (u, φ)) x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hx_d := (hcx.differentiableAt (by norm_num)).hasDerivAt
  have ht1 := ((hasDerivAt_inv_sqrt_ofReal hU hODE.pos hM hx).hasDerivAt.fun_mul
    hcx.differentiableAt_deriv_two.hasDerivAt).const_mul σ
  have ht2 := (hODE.hasDerivAt_F x hx).ofReal_comp.fun_mul
    (((diffAt_deriv_phi_in_x hU hΨ x φ hx).hasDerivAt.const_mul Complex.I).fun_sub
      (hx_d.const_mul (σ * (1 / 2 : ℂ))))
  have hfun : (fun u ↦ soGenPM σ M F G Ψ u φ) = fun u ↦
      Complex.exp (σ * Complex.I * (φ : ℂ)) *
        (σ * ((√(M u) : ℂ)⁻¹ * deriv (fun s ↦ Ψ s φ) u) +
          (F u : ℂ) * (Complex.I * deriv (fun θ ↦ Ψ u θ) φ - σ * (1 / 2 : ℂ) * Ψ u φ) +
          (G u : ℂ) * Ψ u φ) := by ext u; dsimp [soGenPM]; ring
  rw [hfun, (((ht1.fun_add ht2).fun_add
    ((hODE.hasDerivAt_G x hx).ofReal_comp.fun_mul hx_d)).const_mul
    (Complex.exp (σ * Complex.I * (φ : ℂ)))).deriv]

private theorem soGen_comm_J0_PM (σ : ℂ) {U : Set ℝ} (hU : IsOpen U)
    (M F G : ℝ → ℝ) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ)) {x φ : ℝ} (hx : x ∈ U) :
    soGenJ0 (soGenPM σ M F G Ψ) x φ - soGenPM σ M F G (soGenJ0 Ψ) x φ =
      σ * soGenPM σ M F G Ψ x φ := by
  have hcφ : ContDiffAt ℝ 2 (fun θ ↦ Ψ x θ) φ :=
    (contDiffAt_uncurry hU hΨ hx).comp (f := fun θ : ℝ ↦ (x, θ)) φ
      (contDiffAt_const.prodMk contDiffAt_id)
  have hux : deriv (fun u ↦ soGenJ0 Ψ u φ) x =
      -Complex.I * deriv (fun u ↦ deriv (fun θ ↦ Ψ u θ) φ) x := by
    simpa only [soGenJ0_def] using
      ((diffAt_deriv_phi_in_x hU hΨ x φ hx).hasDerivAt.const_mul (-Complex.I)).deriv
  have huφ : deriv (fun θ ↦ soGenJ0 Ψ x θ) φ =
      -Complex.I * deriv (fun θ ↦ deriv (fun η ↦ Ψ x η) θ) φ := by
    simpa only [soGenJ0_def] using
      (hcφ.differentiableAt_deriv_two.hasDerivAt.const_mul (-Complex.I)).deriv
  rw [soGenJ0_apply, deriv_phi_soGenPM σ hU M F G hΨ hx, soGenPM, hux, huφ,
    soGenJ0_apply, soGenPM, mixed_deriv_comm hU hΨ hx]
  linear_combination -(σ * Complex.exp (σ * Complex.I * (φ : ℂ)) *
    (σ * (√(M x) : ℂ)⁻¹ * deriv (fun u ↦ Ψ u φ) x +
      (F x : ℂ) * (Complex.I * deriv (fun θ ↦ Ψ x θ) φ - σ * (1 / 2 : ℂ) * Ψ x φ) +
      (G x : ℂ) * Ψ x φ)) * Complex.I_sq

/-- Commutation relation `[J0, J_+] = J_+`. -/
theorem soGen_comm_J0_JPlus {U : Set ℝ} (hU : IsOpen U) (M F G : ℝ → ℝ) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ)) {x φ : ℝ} (hx : x ∈ U) :
    soGenJ0 (soGenJPlus M F G Ψ) x φ - soGenJPlus M F G (soGenJ0 Ψ) x φ =
      soGenJPlus M F G Ψ x φ := by
  simpa only [soGenPM_one, one_mul] using soGen_comm_J0_PM 1 hU M F G hΨ hx

/-- Commutation relation `[J0, J_-] = -J_-`. -/
theorem soGen_comm_J0_JMinus {U : Set ℝ} (hU : IsOpen U) (M F G : ℝ → ℝ) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ)) {x φ : ℝ} (hx : x ∈ U) :
    soGenJ0 (soGenJMinus M F G Ψ) x φ - soGenJMinus M F G (soGenJ0 Ψ) x φ =
      -soGenJMinus M F G Ψ x φ := by
  simpa only [soGenPM_neg_one, neg_one_mul] using soGen_comm_J0_PM (-1) hU M F G hΨ hx

/-- Commutation relation `[J_+, J_-] = -2 J0` under `IsSo21CoupledODE`. -/
theorem soGen_comm_JPlus_JMinus {U : Set ℝ} (hU : IsOpen U) {M F G : ℝ → ℝ}
    (hM : ContDiffOn ℝ 1 M U) (hODE : IsSo21CoupledODE M F G U) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ)) {x φ : ℝ} (hx : x ∈ U) :
    soGenJPlus M F G (soGenJMinus M F G Ψ) x φ -
      soGenJMinus M F G (soGenJPlus M F G Ψ) x φ = -2 * soGenJ0 Ψ x φ := by
  rw [← soGenPM_one, ← soGenPM_neg_one]
  conv_lhs => rw [soGenPM]; arg 2; rw [soGenPM]
  rw [deriv_x_soGenPM (-1) hU hM hODE hΨ hx, deriv_phi_soGenPM (-1) hU M F G hΨ hx,
    deriv_x_soGenPM 1 hU hM hODE hΨ hx, deriv_phi_soGenPM 1 hU M F G hΨ hx,
    soGenJ0_apply, mixed_deriv_comm hU hΨ hx]
  have hsq_ne : (√(M x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hODE.pos x hx))
  have hep_ne : Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hem : Complex.exp (-(Complex.I * (φ : ℂ))) = (Complex.exp (Complex.I * (φ : ℂ)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [soGenPM, one_mul, neg_mul]
  rw [hem]; push_cast; field_simp; ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]; ring

/-- Alternative `J0^2 + J0 - J_- J_+` ordering of `soCasimirOp`. -/
theorem soCasimirOp_eq_minus {U : Set ℝ} (hU : IsOpen U) {M F G : ℝ → ℝ}
    (hM : ContDiffOn ℝ 1 M U) (hODE : IsSo21CoupledODE M F G U) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiffOn ℝ 2 (Function.uncurry Ψ) (U ×ˢ Set.univ)) {x φ : ℝ} (hx : x ∈ U) :
    soCasimirOp M F G Ψ x φ =
      soGenJ0 (soGenJ0 Ψ) x φ + soGenJ0 Ψ x φ -
        soGenJMinus M F G (soGenJPlus M F G Ψ) x φ := by
  have hcomm := soGen_comm_JPlus_JMinus hU hM hODE hΨ hx (φ := φ)
  rw [soCasimirOp_apply]; linear_combination -hcomm

/-- Algebraic simplification of `soPotential` under `IsSo21CoupledODE`. -/
theorem soPotential_eq_of_isSo21CoupledODE {M F G : ℝ → ℝ} {U : Set ℝ}
    (hODE : IsSo21CoupledODE M F G U) (s : ℝ) {x : ℝ} (hx : x ∈ U) :
    soPotential M F G s x = (1 / 4 - s ^ 2) * (1 - F x ^ 2) - 2 * s * F x * G x + G x ^ 2 := by
  have hsq : √(M x) ≠ 0 := Real.sqrt_ne_zero'.mpr (hODE.pos x hx)
  rw [soPotential_apply, hODE.deriv_F hx, hODE.deriv_G hx]; field_simp; ring

private theorem deriv_sep (f : ℝ → ℂ) (r x θ : ℝ) :
    deriv (fun u : ℝ ↦ f u * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))) x =
      deriv f x * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) ∧
    deriv (fun η : ℝ ↦ f x * Complex.exp (Complex.I * (r : ℂ) * (η : ℂ))) θ =
      f x * (Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) * (Complex.I * (r : ℂ))) :=
  ⟨by rw [deriv_mul_const_field],
   ((hasDerivAt_cexp_i_mul (Complex.I * (r : ℂ)) θ).const_mul (f x)).deriv⟩

/-- `sepBasisState χ s` is an eigenstate of `soGenJ0` with eigenvalue `s`. -/
theorem soGenJ0_sepBasisState (χ : ℝ → ℂ) (s x φ : ℝ) :
    soGenJ0 (sepBasisState χ s) x φ = (s : ℂ) * sepBasisState χ s x φ := by
  rw [soGenJ0_apply, show deriv (fun θ ↦ sepBasisState χ s x θ) φ =
      χ x * (Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) * (Complex.I * (s : ℂ))) by
    simpa only [sepBasisState_def] using (deriv_sep χ s x φ).2, sepBasisState_apply]
  linear_combination -((s : ℂ) * χ x * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ))) * Complex.I_sq

/-- Raising generator action on `sepBasisState χ s`, exhibiting the `exp(i (s + 1) φ)` shift. -/
theorem soGenJPlus_sepBasisState (M F G : ℝ → ℝ) (χ : ℝ → ℂ) (s x φ : ℝ) :
    soGenJPlus M F G (sepBasisState χ s) x φ =
      ((√(M x) : ℂ)⁻¹ * deriv χ x +
          ((((-s - 1 / 2 : ℝ) : ℂ) * (F x : ℂ) + (G x : ℂ)) * χ x)) *
        Complex.exp (Complex.I * ((s + 1 : ℝ) : ℂ) * (φ : ℂ)) := by
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) =
      Complex.exp (Complex.I * ((s + 1 : ℝ) : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hdx : deriv (fun r ↦ sepBasisState χ s r φ) x =
      deriv χ x * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) := by
    simpa only [sepBasisState_def] using (deriv_sep χ s x φ).1
  have hdθ : deriv (fun η ↦ sepBasisState χ s x η) φ =
      χ x * (Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) * (Complex.I * (s : ℂ))) := by
    simpa only [sepBasisState_def] using (deriv_sep χ s x φ).2
  rw [soGenJPlus_apply, hdx, hdθ, sepBasisState_apply, ← hexp]
  push_cast
  linear_combination ((s : ℂ) * (F x : ℂ) * χ x * Complex.exp (Complex.I * (φ : ℂ)) *
    Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ))) * Complex.I_sq

/-- Lowering generator action on `sepBasisState χ s`, exhibiting the `exp(i (s - 1) φ)` shift. -/
theorem soGenJMinus_sepBasisState (M F G : ℝ → ℝ) (χ : ℝ → ℂ) (s x φ : ℝ) :
    soGenJMinus M F G (sepBasisState χ s) x φ =
      (-(√(M x) : ℂ)⁻¹ * deriv χ x +
          ((((1 / 2 - s : ℝ) : ℂ) * (F x : ℂ) + (G x : ℂ)) * χ x)) *
        Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (φ : ℂ)) := by
  have hexp : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) =
      Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hdx : deriv (fun r ↦ sepBasisState χ s r φ) x =
      deriv χ x * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) := by
    simpa only [sepBasisState_def] using (deriv_sep χ s x φ).1
  have hdθ : deriv (fun η ↦ sepBasisState χ s x η) φ =
      χ x * (Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) * (Complex.I * (s : ℂ))) := by
    simpa only [sepBasisState_def] using (deriv_sep χ s x φ).2
  rw [soGenJMinus_apply, hdx, hdθ, sepBasisState_apply, ← hexp]
  push_cast
  linear_combination ((s : ℂ) * (F x : ℂ) * χ x * Complex.exp (-Complex.I * (φ : ℂ)) *
    Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ))) * Complex.I_sq

/-- Explicit Casimir action on `sepBasisState χ s`. -/
theorem soCasimirOp_sepBasisState_eq {U : Set ℝ} (hU : IsOpen U) {M F G : ℝ → ℝ}
    (hM : ContDiffOn ℝ 1 M U) (hODE : IsSo21CoupledODE M F G U) {χ : ℝ → ℂ}
    (hχ : ContDiffOn ℝ 2 χ U) (s : ℝ) {x : ℝ} (hx : x ∈ U) (φ : ℝ) :
    soCasimirOp M F G (sepBasisState χ s) x φ =
      Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) *
        (-soInvSqrtSchrodingerOp M (soPotential M F G s) χ x - (1 / 4 : ℂ) * χ x) := by
  have hχ_at := hχ.contDiffAt (hU.mem_nhds hx)
  have hJ00 : soGenJ0 (soGenJ0 (sepBasisState χ s)) x φ =
      (s : ℂ) ^ 2 * sepBasisState χ s x φ := by
    rw [soGenJ0_apply, show (fun θ : ℝ ↦ soGenJ0 (sepBasisState χ s) x θ) =
        fun θ : ℝ ↦ (s : ℂ) * sepBasisState χ s x θ from funext (soGenJ0_sepBasisState χ s x),
      show deriv (fun θ : ℝ ↦ (s : ℂ) * sepBasisState χ s x θ) φ =
          (s : ℂ) * (χ x * (Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) *
            (Complex.I * (s : ℂ)))) by
        simpa only [sepBasisState_def] using
          (((hasDerivAt_cexp_i_mul (Complex.I * (s : ℂ)) φ).const_mul (χ x)).const_mul
            (s : ℂ)).deriv, sepBasisState_apply]
    linear_combination -((s : ℂ) ^ 2 * χ x * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ))) *
      Complex.I_sq
  let A : ℝ → ℂ := fun u ↦ ((1 / 2 - s : ℝ) : ℂ) * (F u : ℂ) + (G u : ℂ)
  let ξ : ℝ → ℂ := fun u ↦ -(√(M u) : ℂ)⁻¹ * deriv χ u + A u * χ u
  have hJm_eq : ∀ u θ, soGenJMinus M F G (sepBasisState χ s) u θ =
      ξ u * Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (θ : ℂ)) := fun u θ ↦ by
    have hexp : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hdx : deriv (fun r ↦ sepBasisState χ s r θ) u =
        deriv χ u * Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) := by
      simpa only [sepBasisState_def] using (deriv_sep χ s u θ).1
    have hdθ : deriv (fun η ↦ sepBasisState χ s u η) θ =
        χ u * (Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) * (Complex.I * (s : ℂ))) := by
      simpa only [sepBasisState_def] using (deriv_sep χ s u θ).2
    rw [soGenJMinus_apply, hdx, hdθ, sepBasisState_apply, ← hexp]
    simp only [ξ, A]; push_cast
    linear_combination ((s : ℂ) * (F u : ℂ) * χ u * Complex.exp (-Complex.I * (θ : ℂ)) *
      Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ))) * Complex.I_sq
  have hξ_x : deriv ξ x =
      -deriv (fun u ↦ (√(M u) : ℂ)⁻¹ * deriv χ u) x +
        ((((1 / 2 - s : ℝ) : ℂ) * ((√(M x) * (1 - F x ^ 2) : ℝ) : ℂ) +
            ((-√(M x) * F x * G x : ℝ) : ℂ)) * χ x + A x * deriv χ x) := by
    have hprod := (hasDerivAt_inv_sqrt_ofReal hU hODE.pos hM hx).hasDerivAt.fun_mul
      hχ_at.differentiableAt_deriv_two.hasDerivAt
    have hneg : HasDerivAt (fun u ↦ -(√(M u) : ℂ)⁻¹ * deriv χ u)
        (-deriv (fun u ↦ (√(M u) : ℂ)⁻¹ * deriv χ u) x) x := by
      simpa only [neg_mul, hprod.deriv] using hprod.fun_neg
    exact (hneg.fun_add ((((hODE.hasDerivAt_F x hx).ofReal_comp.const_mul
      ((1 / 2 - s : ℝ) : ℂ)).fun_add (hODE.hasDerivAt_G x hx).ofReal_comp).fun_mul
      (hχ_at.differentiableAt (by norm_num)).hasDerivAt)).deriv
  have hJpJm : soGenJPlus M F G (soGenJMinus M F G (sepBasisState χ s)) x φ =
      Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) *
        ((√(M x) : ℂ)⁻¹ * deriv ξ x + A x * ξ x) := by
    have hexp2 : Complex.exp (Complex.I * (φ : ℂ)) *
        Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (φ : ℂ)) =
        Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hdx' : deriv (fun u ↦ soGenJMinus M F G (sepBasisState χ s) u φ) x =
        deriv ξ x * Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (φ : ℂ)) := by
      rw [show (fun u ↦ soGenJMinus M F G (sepBasisState χ s) u φ) =
          fun u ↦ ξ u * Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (φ : ℂ)) from
        funext (fun u ↦ hJm_eq u φ), (deriv_sep ξ (s - 1) x φ).1]
    have hdθ' : deriv (fun θ ↦ soGenJMinus M F G (sepBasisState χ s) x θ) φ =
        ξ x * (Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (φ : ℂ)) *
          (Complex.I * ((s - 1 : ℝ) : ℂ))) := by
      rw [show (fun θ ↦ soGenJMinus M F G (sepBasisState χ s) x θ) =
          fun θ : ℝ ↦ ξ x * Complex.exp (Complex.I * ((s - 1 : ℝ) : ℂ) * (θ : ℂ)) from
        funext (hJm_eq x), (deriv_sep ξ (s - 1) x φ).2]
    rw [soGenJPlus_apply, hdx', hdθ', hJm_eq x φ, ← hexp2]
    simp only [A]; push_cast
    linear_combination (((s : ℂ) - 1) * (F x : ℂ) * ξ x * Complex.exp (Complex.I * (φ : ℂ)) *
      Complex.exp (Complex.I * ((s : ℂ) - 1) * (φ : ℂ))) * Complex.I_sq
  have hcancel : (√(M x) : ℂ)⁻¹ * (√(M x) : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hODE.pos x hx)))
  have hVs_eq : (soPotential M F G s x : ℂ) =
      ((1 / 4 - s ^ 2 : ℝ) : ℂ) * (1 - (F x : ℂ) ^ 2) -
        2 * (s : ℂ) * (F x : ℂ) * (G x : ℂ) + (G x : ℂ) ^ 2 := by
    rw [soPotential_eq_of_isSo21CoupledODE hODE s hx]; push_cast; ring
  rw [soCasimirOp_apply, hJ00, soGenJ0_sepBasisState, hJpJm, hξ_x, soInvSqrtSchrodingerOp_apply,
    hVs_eq, sepBasisState_apply]
  simp only [ξ, A]; push_cast
  linear_combination -(Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) *
    ((1 / 2 - (s : ℂ)) * (1 - (F x : ℂ) ^ 2) - (F x : ℂ) * (G x : ℂ)) * χ x) * hcancel

/-- Separation-of-variables equivalence for `sepBasisState χ s`. -/
theorem soCasimirOp_sepBasisState_iff {U : Set ℝ} (hU : IsOpen U) {M F G : ℝ → ℝ}
    (hM : ContDiffOn ℝ 1 M U) (hODE : IsSo21CoupledODE M F G U) {χ : ℝ → ℂ}
    (hχ : ContDiffOn ℝ 2 χ U) (s k : ℝ) {x : ℝ} (hx : x ∈ U) (φ : ℝ) :
    soCasimirOp M F G (sepBasisState χ s) x φ = (k * (k - 1) : ℂ) * sepBasisState χ s x φ ↔
      soInvSqrtSchrodingerOp M (soPotential M F G s) χ x = (soEnergy k : ℂ) * χ x := by
  rw [soCasimirOp_sepBasisState_eq hU hM hODE hχ s hx φ, sepBasisState_apply, soEnergy_apply]
  have hexp_ne : Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [show ((k : ℂ) * ((k : ℂ) - 1)) * (χ x * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ))) =
    Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) * (((k : ℂ) * ((k : ℂ) - 1)) * χ x) by ring,
    mul_right_inj' hexp_ne]
  push_cast; constructor <;> intro h <;> linear_combination -h

/-- Operator identity for the Liouville transformation `χ = M⁻¹/⁴ ψ`. -/
theorem soLiouville_op_eq {U : Set ℝ} (hU : IsOpen U) {M Vs : ℝ → ℝ}
    (hM_pos : ∀ y ∈ U, 0 < M y) (hM : ContDiffOn ℝ 2 M U) {ψ : ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) {x : ℝ} (hx : x ∈ U) :
    ((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        soInvSqrtSchrodingerOp M Vs (fun t ↦ ((M t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ t) x =
      pdmSchrodingerOp M (fun t ↦ deriv (deriv M) t / (4 * M t ^ 2) -
        7 * deriv M t ^ 2 / (16 * M t ^ 3) + Vs t) ψ x := by
  have hsqrt_rpow : ∀ {y}, y ∈ U → (√(M y) : ℂ)⁻¹ = ((M y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
    fun hy ↦ by rw [← Complex.ofReal_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (hM_pos _ hy).le]
  have hev : (fun t ↦ (√(M t) : ℂ)⁻¹ *
      deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ s) t) =ᶠ[nhds x]
      fun t ↦ ((M t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ s) t := by
    filter_upwards [hU.mem_nhds hx] with y hy; rw [hsqrt_rpow hy]
  have hpre : ((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (-(√(M x) : ℂ)⁻¹) =
      -((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
    rw [hsqrt_rpow hx, mul_neg, ofReal_rpow_mul (hM_pos x hx)]; congr 3; norm_num
  have h0c : ((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [ofReal_rpow_mul (hM_pos x hx), add_neg_cancel, Real.rpow_zero]; push_cast; rfl
  have hdM := ((hM.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hddψ := (hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt_deriv_two.hasDerivAt
  have hpdm_deriv : deriv (fun t ↦ ((M t)⁻¹ : ℂ) * deriv ψ t) x =
      -(Complex.ofReal (deriv M x) * (M x : ℂ)⁻¹ ^ 2 * deriv ψ x) +
        (M x : ℂ)⁻¹ * deriv (deriv ψ) x := by
    rw [((hdM.ofReal_comp.fun_inv
      (Complex.ofReal_ne_zero.mpr (hM_pos x hx).ne')).fun_mul hddψ).deriv]; ring
  rw [soInvSqrtSchrodingerOp_apply, pdmSchrodingerOp_apply, hpdm_deriv, hev.deriv_eq, mul_add,
    ← mul_assoc, hpre, neg_mul,
    rpow_second_deriv_op hU hM_pos hM hψ hx (-(1 / 4)) (-(1 / 2)) (-(1 / 4)) (by norm_num)]
  have hMx_ne : (M x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hM_pos x hx).ne'
  rw [show ((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((Vs x : ℂ) * (((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ x)) =
    (Vs x : ℂ) * (((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) * ψ x by ring, h0c, mul_one]
  push_cast; field_simp; ring

/-- Liouville equivalence between `soInvSqrtSchrodingerOp` and `pdmSchrodingerOp`. -/
theorem soLiouville_equiv {U : Set ℝ} (hU : IsOpen U) {M Vs : ℝ → ℝ}
    (hM_pos : ∀ y ∈ U, 0 < M y) (hM : ContDiffOn ℝ 2 M U) {ψ : ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) (E : ℝ) {x : ℝ} (hx : x ∈ U) :
    soInvSqrtSchrodingerOp M Vs (fun t ↦ ((M t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ t) x =
        (E : ℂ) * (((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ x) ↔
      pdmSchrodingerOp M (fun t ↦ deriv (deriv M) t / (4 * M t ^ 2) -
        7 * deriv M t ^ 2 / (16 * M t ^ 3) + Vs t) ψ x = (E : ℂ) * ψ x := by
  have hx_pos : 0 < M x := hM_pos x hx
  have hne : ((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx_pos _).ne'
  have h0c : ((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [ofReal_rpow_mul hx_pos, add_neg_cancel, Real.rpow_zero]; norm_num
  rw [← soLiouville_op_eq hU hM_pos hM hψ hx,
    ← mul_right_inj' hne (a := ((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ))]
  rw [show ((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((E : ℂ) * (((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ x)) =
    (E : ℂ) * (((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) * ψ x by ring,
    h0c, mul_one]

/-- Liouville equivalence connecting `soInvSqrtSchrodingerOp` (Eq. (2.11)/(2.14)) with the
Mustafa–Mazharimousavi von Roos ordering `(-1/4, -1/2, -1/4)` (Eq. (2.1)/(2.4)). -/
theorem soLiouville_equiv_mustafaMazharimousavi {U : Set ℝ} (hU : IsOpen U) {M Vs : ℝ → ℝ}
    (hM_pos : ∀ y ∈ U, 0 < M y) (hM : ContDiffOn ℝ 2 M U) {ψ : ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) (E : ℝ) {x : ℝ} (hx : x ∈ U) :
    soInvSqrtSchrodingerOp M Vs (fun t ↦ ((M t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ t) x =
        (E : ℂ) * (((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ x) ↔
      vonRoosKinetic (-1 / 4) (-1 / 2) (-1 / 4) M ψ x + (Vs x : ℂ) * ψ x = (E : ℂ) * ψ x := by
  have hV : (fun t ↦ deriv (deriv M) t / (4 * M t ^ 2) -
      7 * deriv M t ^ 2 / (16 * M t ^ 3) + Vs t) =
      vonRoosVeff (-1 / 4) (-1 / 2) M Vs := by
    ext t; rw [vonRoosVeff_mustafaMazharimousavi]; ring
  rw [soLiouville_equiv hU hM_pos hM hψ E hx, hV,
    ← vonRoosKinetic_add_eq hU mustafaMazharimousavi_param_sum hM_pos hM hψ hx]

/-- Non-vacuity witness: a non-constant rational PDM triple `(M, F, G)` on `(0, ∞)`. -/
theorem exists_isSo21CoupledODE_nonconst :
    ∃ (M F G : ℝ → ℝ),
      ContDiffOn ℝ 2 M (Set.Ioi 0) ∧ IsSo21CoupledODE M F G (Set.Ioi 0) := by
  let M : ℝ → ℝ := fun x ↦ (x ^ 2)⁻¹
  let F : ℝ → ℝ := fun x ↦ (x ^ 2 - 1) / (x ^ 2 + 1)
  let G : ℝ → ℝ := fun x ↦ 2 * x / (x ^ 2 + 1)
  refine ⟨M, F, G, ?_, ⟨?_, ?_, ?_⟩⟩
  · exact fun x hx ↦
      ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 (Set.mem_Ioi.mp hx).ne')).contDiffWithinAt
  · exact fun x hx ↦ inv_pos.mpr (sq_pos_of_pos (Set.mem_Ioi.mp hx))
  · intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).add_const 1
    have hdiv := h1.div h2 (by positivity)
    have hsqrt : √(M x) = x⁻¹ := by simp only [M, Real.sqrt_inv, Real.sqrt_sq hx_pos.le]
    convert hdiv using 1; dsimp only [F]; rw [hsqrt]; field_simp [hx_pos.ne']; ring
  · intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).add_const 1
    have hdiv := h1.div h2 (by positivity)
    have hsqrt : √(M x) = x⁻¹ := by simp only [M, Real.sqrt_inv, Real.sqrt_sq hx_pos.le]
    convert hdiv using 1; dsimp only [F, G]; rw [hsqrt]; field_simp [hx_pos.ne']; ring

/-- Non-vacuity witness on `(0, ∞)` with `M x = (x ^ 2)⁻¹`, `V x = 1`, `ψ x = x`, and
Mustafa–Mazharimousavi ordering `(-1/4, -1/2, -1/4)` satisfying all hypotheses of
`vonRoosKinetic_add_eq` and `soLiouville_equiv`, with explicit operator evaluations. -/
theorem exists_vonRoosKinetic_nonconst_witness :
    ∃ (U : Set ℝ) (M V : ℝ → ℝ) (ψ : ℝ → ℂ) (η β γ : ℝ),
      IsOpen U ∧ (1 : ℝ) ∈ U ∧ M 1 ≠ M 2 ∧ η + β + γ = -1 ∧ (∀ y ∈ U, 0 < M y) ∧
        ContDiffOn ℝ 2 M U ∧ ContDiffOn ℝ 2 ψ U ∧
        (∀ x ∈ U,
          vonRoosKinetic η β γ M ψ x = -(9 / 4 : ℂ) * ψ x ∧
            vonRoosKinetic η β γ M ψ x + (V x : ℂ) * ψ x = -(5 / 4 : ℂ) * ψ x ∧
            soInvSqrtSchrodingerOp M V (fun t ↦ ((M t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ t) x =
              -(5 / 4 : ℂ) * (((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ x)) := by
  let U : Set ℝ := Set.Ioi 0
  let M : ℝ → ℝ := fun x ↦ (x ^ 2)⁻¹
  let V : ℝ → ℝ := fun _ ↦ 1
  let ψ : ℝ → ℂ := fun x ↦ (x : ℂ)
  have hU : IsOpen U := isOpen_Ioi
  have hM_pos : ∀ y ∈ U, 0 < M y := fun y hy ↦ inv_pos.mpr (sq_pos_of_pos (Set.mem_Ioi.mp hy))
  have hM : ContDiffOn ℝ 2 M U := fun x hx ↦
    ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 (Set.mem_Ioi.mp hx).ne')).contDiffWithinAt
  have hψ : ContDiffOn ℝ 2 ψ U := (Complex.ofRealCLM.contDiff.comp contDiff_id).contDiffOn
  refine ⟨U, M, V, ψ, -1 / 4, -1 / 2, -1 / 4, hU, by norm_num [U], by norm_num [M],
    mustafaMazharimousavi_param_sum, hM_pos, hM, hψ, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  have hdM_at : ∀ {t : ℝ}, t ≠ 0 → deriv M t = -2 / t ^ 3 := fun {t} ht ↦ by
    have hd : HasDerivAt M (-(2 * t) / (t ^ 2) ^ 2) t :=
      (((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 ht)).congr_deriv (by simp)
    rw [hd.deriv]; field_simp [ht]
  have hddM : deriv (deriv M) x = 6 / x ^ 4 := by
    have hev : deriv M =ᶠ[nhds x] fun t : ℝ ↦ -2 * (t ^ 3)⁻¹ := by
      filter_upwards [hU.mem_nhds hx] with t ht
      rw [hdM_at (Set.mem_Ioi.mp ht).ne']; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ -2 * (t ^ 3)⁻¹)
        (-2 * (-(3 * x ^ 2) / (x ^ 3) ^ 2)) x := by
      simpa using (((hasDerivAt_pow 3 x).inv (pow_ne_zero 3 hx_pos.ne')).const_mul (-2 : ℝ))
    rw [hev.deriv_eq, hd2.deriv]; field_simp [hx_pos.ne']; ring
  have hdψ : ∀ t : ℝ, deriv ψ t = 1 := fun t ↦ by
    simpa [ψ] using (hasDerivAt_id t).ofReal_comp.deriv
  have hpdm_kin : deriv (fun t ↦ ((M t)⁻¹ : ℂ) * deriv ψ t) x = 2 * (x : ℂ) := by
    have hfun : (fun t ↦ ((M t)⁻¹ : ℂ) * deriv ψ t) = fun t : ℝ ↦ (t : ℂ) ^ 2 := by
      ext t; simp [M, hdψ t]
    have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      simpa [Pi.pow_def] using ((hasDerivAt_id x).ofReal_comp.pow 2)
    rw [hfun, hd.deriv]
  have hVeff : vonRoosVeff (-1 / 4) (-1 / 2) M V x = 3 / 4 := by
    rw [vonRoosVeff_mustafaMazharimousavi, hdM_at hx_pos.ne', hddM]
    dsimp only [M, V]; field_simp [hx_pos.ne']; ring
  have hadd : vonRoosKinetic (-1 / 4) (-1 / 2) (-1 / 4) M ψ x + (V x : ℂ) * ψ x =
      -(5 / 4 : ℂ) * ψ x := by
    rw [vonRoosKinetic_add_eq hU mustafaMazharimousavi_param_sum hM_pos hM hψ hx,
      pdmSchrodingerOp_apply, hpdm_kin, hVeff]
    dsimp only [ψ]; push_cast; ring
  have hkin : vonRoosKinetic (-1 / 4) (-1 / 2) (-1 / 4) M ψ x = -(9 / 4 : ℂ) * ψ x := by
    have hVψ : (V x : ℂ) * ψ x = ψ x := by simp [V]
    linear_combination hadd - hVψ
  have hso : soInvSqrtSchrodingerOp M V (fun t ↦ ((M t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ t) x =
      -(5 / 4 : ℂ) * (((M x ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψ x) := by
    have h := (soLiouville_equiv_mustafaMazharimousavi hU hM_pos hM hψ (-5 / 4) hx).mpr
      (by rw [hadd]; push_cast; ring)
    simpa [Complex.ofReal_neg, Complex.ofReal_div, neg_div] using h
  exact ⟨hkin, hadd, hso⟩

end

end Papers.arxiv_2205_02017
