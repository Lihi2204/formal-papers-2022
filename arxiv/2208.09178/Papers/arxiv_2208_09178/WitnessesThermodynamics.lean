/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.Defs
public import Papers.arxiv_2208_09178.QuantumTools
public import Papers.arxiv_2208_09178.Thermodynamics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Thermodynamic and Continuous-POVM Non-Vacuity Witnesses

This module provides non-degenerate intended-domain joint-hypothesis witnesses for:

* `Papers.arxiv_2208_09178.nonvacuity_thermodynamics`: jointly inhabits all hypotheses of
  Appendix G's `sampling_bound_freeEnergy`, `freeEnergy_decay_of_entropyProductionRate`, and
  `sampling_bound_freeEnergy_exp` (`Thermodynamics.lean`).
* `Papers.arxiv_2208_09178.nonvacuity_continuous_trailingProcess`: constructs a genuinely atomless
  continuous-outcome Borel `TrailingProcess` using restricted Lebesgue measure, proving zero
  measure on singletons, `AchievesAccuracy`, and `HasBoundedBiasStdDev`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Cslib.Quantum

private def wtQ0 : Fin 1 → Bool := ![false]
private def wtQ1 : Fin 1 → Bool := ![true]

private theorem wtQ0_zero : wtQ0 0 = false := rfl
private theorem wtQ1_zero : wtQ1 0 = true := rfl

private theorem wtQ0_ne_wtQ1 : wtQ0 ≠ wtQ1 := fun h => by
  have := congrFun h 0; simp [wtQ0, wtQ1] at this

private theorem wt_univ_oneBool : Finset.univ = ({wtQ0, wtQ1} : Finset (Fin 1 → Bool)) := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases hx : x 0
  · left; funext i; fin_cases i; exact hx
  · right; funext i; fin_cases i; exact hx

private def wtZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  diagonal fun x => if x 0 then (-1 : ℂ) else 1

private def wtKet0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  diagonal fun x => if x 0 then 0 else 1

private def wtKet1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  diagonal fun x => if x 0 then 1 else 0

private theorem wt_isDensityMatrix_ket0 : IsDensityMatrix wtKet0 := by
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun x => by cases x 0 <;> norm_num, ?_⟩
  simp only [wtKet0, trace_diagonal]
  rw [wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]; simp [wtQ0, wtQ1]

private theorem wt_isDensityMatrix_ket1 : IsDensityMatrix wtKet1 := by
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun x => by cases x 0 <;> norm_num, ?_⟩
  simp only [wtKet1, trace_diagonal]
  rw [wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]; simp [wtQ0, wtQ1]

private theorem wt_expVal_Z_ket0 : expVal wtZ wtKet0 = 1 := by
  simp only [expVal_eq_trace_re, wtZ, wtKet0, diagonal_mul_diagonal, trace_diagonal]
  rw [wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]; simp [wtQ0, wtQ1]

private theorem wt_expVal_Z_ket1 : expVal wtZ wtKet1 = -1 := by
  simp only [expVal_eq_trace_re, wtZ, wtKet1, diagonal_mul_diagonal, trace_diagonal]
  rw [wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]; simp [wtQ0, wtQ1]

private theorem wt_obsDist_Z_ket0_ket1 : obsDistinguishability {wtZ} wtKet0 wtKet1 = 2 := by
  rw [obsDistinguishability_eq_sSup]
  have hset : { r : ℝ | ∃ A ∈ ({wtZ} : Set _), r = |expVal A wtKet0 - expVal A wtKet1| } =
      {2} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, rfl, rfl⟩; rw [wt_expVal_Z_ket0, wt_expVal_Z_ket1]; norm_num
    · rintro rfl; refine ⟨wtZ, rfl, ?_⟩; rw [wt_expVal_Z_ket0, wt_expVal_Z_ket1]; norm_num
  rw [hset, csSup_singleton]

private def wtZPOVM : POVM (Fin 2) (Fin 1 → Fin 1 → Bool) where
  effect k := diagonal fun f =>
    if (k.1 = 0 ∧ f 0 0 = false) ∨ (k.1 = 1 ∧ f 0 0 = true) then 1 else 0
  posSemidef k := Matrix.posSemidef_diagonal_iff.mpr fun f => by split_ifs <;> norm_num
  sum_effect := by
    rw [Fin.sum_univ_two]
    ext f g
    by_cases hfg : f = g
    · subst hfg; cases h : f 0 0 <;> simp [h]
    · simp [Matrix.diagonal_apply_ne _ hfg, Matrix.one_apply_ne hfg]

private def wtZReadout (k : Fin 2) : ℝ := if k.1 = 0 then 1 else -1

private def wtZMeasProcess : TrailingProcess (Fin 1 → Bool) 1 :=
  TrailingProcess.ofFinitePOVM wtZPOVM wtZReadout

private def wtZIdx0 : Fin 2 := 0
private def wtZIdx1 : Fin 2 := 1

private theorem wtZPOVM_prob0 (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    wtZPOVM.densityProb (tensorProdMatrix fun _ : Fin 1 => M) wtZIdx0 = (M wtQ0 wtQ0).re := by
  unfold POVM.densityProb
  simp only [wtZPOVM, wtZIdx0, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
    tensorProdMatrix_apply, Fin.prod_univ_one]
  let e1 : (Fin 1 → Fin 1 → Bool) ≃ (Fin 1 → Bool) := Equiv.funUnique (Fin 1) (Fin 1 → Bool)
  rw [← e1.symm.sum_comp, Complex.re_sum, wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]
  simp [e1, wtQ0, wtQ1]

private theorem wtZPOVM_prob1 (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    wtZPOVM.densityProb (tensorProdMatrix fun _ : Fin 1 => M) wtZIdx1 = (M wtQ1 wtQ1).re := by
  unfold POVM.densityProb
  simp only [wtZPOVM, wtZIdx1, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
    tensorProdMatrix_apply, Fin.prod_univ_one]
  let e1 : (Fin 1 → Fin 1 → Bool) ≃ (Fin 1 → Bool) := Equiv.funUnique (Fin 1) (Fin 1 → Bool)
  rw [← e1.symm.sum_comp, Complex.re_sum, wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]
  simp [e1, wtQ0, wtQ1]

private theorem wtZMeas_probWithin_ge_zero {Φτ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ}
    (hdm : IsDensityMatrix Φτ) {x δ c : ℝ} (hδ : |x - 1| ≤ δ)
    (hval : c ≤ (Φτ wtQ0 wtQ0).re) :
    c ≤ wtZMeasProcess.probWithin (tensorProdMatrix fun _ : Fin 1 => Φτ) x δ := by
  rw [show wtZMeasProcess = TrailingProcess.ofFinitePOVM wtZPOVM wtZReadout from rfl,
    TrailingProcess.probWithin_ofFinitePOVM]
  have hmem : wtZIdx0 ∈ Finset.univ.filter (fun k : Fin 2 => |x - wtZReadout k| ≤ δ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [wtZReadout, wtZIdx0] using hδ⟩
  have hge := Finset.single_le_sum (fun k _ => wtZPOVM.densityProb_nonneg
    (isDensityMatrix_tensorProdMatrix fun _ => hdm).posSemidef k) hmem
  rw [wtZPOVM_prob0] at hge
  linarith

private theorem wtZMeas_probWithin_ge_one {Φτ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ}
    (hdm : IsDensityMatrix Φτ) {x δ c : ℝ} (hδ : |x - (-1)| ≤ δ)
    (hval : c ≤ (Φτ wtQ1 wtQ1).re) :
    c ≤ wtZMeasProcess.probWithin (tensorProdMatrix fun _ : Fin 1 => Φτ) x δ := by
  rw [show wtZMeasProcess = TrailingProcess.ofFinitePOVM wtZPOVM wtZReadout from rfl,
    TrailingProcess.probWithin_ofFinitePOVM]
  have hmem : wtZIdx1 ∈ Finset.univ.filter (fun k : Fin 2 => |x - wtZReadout k| ≤ δ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [wtZReadout, wtZIdx1] using hδ⟩
  have hge := Finset.single_le_sum (fun k _ => wtZPOVM.densityProb_nonneg
    (isDensityMatrix_tensorProdMatrix fun _ => hdm).posSemidef k) hmem
  rw [wtZPOVM_prob1] at hge
  linarith

private theorem wt_cfc_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (f : ℝ → ℝ) (d : α → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  have hD : (diagonal fun i => (d i : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  ext i j
  have heig : Matrix.toEuclideanLin (diagonal fun k => (d k : ℂ))
      (EuclideanSpace.single j (1 : ℂ)) =
      (d j : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
    ext k
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single]
    by_cases hkj : k = j <;> simp [hkj]
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
  have hentry := congrArg (fun v : EuclideanSpace ℂ α => v.ofLp i) hcfc
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hentry
  rw [hentry, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

private theorem wt_apply_uniformLocalDepolarizing_one_diag {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (uniformLocalDepolarizing 1 γ hγ0 hγ1).apply
      (diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) =
    diagonal fun x : Fin 1 → Bool =>
      if x 0 then (((1 - γ) * (1 - p) + γ / 2 : ℝ) : ℂ)
      else (((1 - γ) * p + γ / 2 : ℝ) : ℂ) := by
  have heq : (uniformLocalDepolarizing 1 γ hγ0 hγ1).apply
      (diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) =
      (singleQubitDepolarizing 1 0 γ hγ0 hγ1).apply
      (diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) := by
    rw [uniformLocalDepolarizing_eq_localDepolarizing, localDepolarizing_eq_compChain,
      QuantumChannel.apply_compChain_succ, QuantumChannel.compChain_zero, QuantumChannel.apply_id]
    rfl
  rw [heq, apply_singleQubitDepolarizing]
  have hcomp : (singleQubitCompleteDepolarizing 1 0).apply
      (diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) =
      ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    have hdot : ∀ (b : Bool) (z : Fin 1 → Bool),
        (Pi.single (0 : Fin 1) b : Fin 1 → Bool) ⬝ᵥ z = (b && z 0) := fun b z => by
      simp only [dotProduct, Fin.sum_univ_one, Pi.single_eq_same]
      cases b <;> cases z 0 <;> rfl
    have hadd : ∀ (a : Bool) (u v : Fin 1 → Bool),
        v = u + Pi.single (0 : Fin 1) a ↔ v 0 = (u 0 != a) := fun a u v => by
      constructor
      · intro h; subst h; simp only [Pi.add_apply, Pi.single_eq_same]
        cases u 0 <;> cases a <;> rfl
      · intro h; funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp only [Pi.add_apply, Pi.single_eq_same, h]
        cases u 0 <;> cases a <;> rfl
    rw [apply_singleQubitCompleteDepolarizing_eq_sum, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    ext a b
    have ha : a = wtQ0 ∨ a = wtQ1 := by
      cases h : a 0 <;> [left; right] <;> (funext i; fin_cases i; exact h)
    have hb : b = wtQ0 ∨ b = wtQ1 := by
      cases h : b 0 <;> [left; right] <;> (funext i; fin_cases i; exact h)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, pauliString_apply, hdot, hadd, wt_univ_oneBool,
        Finset.sum_pair wtQ0_ne_wtQ1, wtQ0_zero, wtQ1_zero, wtQ0_ne_wtQ1, wtQ0_ne_wtQ1.symm,
        Cslib.BitString.signVal] <;> ring
  rw [hcomp]
  ext a b
  by_cases hab : a = b
  · subst hab
    cases h : a 0 <;> simp [h, Matrix.diagonal_apply_eq, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_div] <;> ring
  · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

/-- Single-qubit thermal relaxation channel at `t = ln 2` (`e^{-t} = 1/2`) toward
`diag(2/3, 1/3)`: `Φ(τ) = (1/2) τ + (1/2) diag(2/3, 1/3)`. -/
private def wThermalHalf : QuantumChannel (Fin 1 → Bool) (Fin 1 → Bool) :=
  { numKraus := 5
    kraus := fun j =>
      match j with
      | ⟨0, _⟩ => (Real.sqrt (1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      | ⟨1, _⟩ => (Real.sqrt (1 / 6 : ℝ) : ℂ) • Matrix.single wtQ0 wtQ0 1
      | ⟨2, _⟩ => (Real.sqrt (1 / 6 : ℝ) : ℂ) • Matrix.single wtQ0 wtQ1 1
      | ⟨3, _⟩ => (Real.sqrt (1 / 3 : ℝ) : ℂ) • Matrix.single wtQ1 wtQ0 1
      | ⟨4, _⟩ => (Real.sqrt (1 / 3 : ℝ) : ℂ) • Matrix.single wtQ1 wtQ1 1
    trace_preserving := by
      have hs2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 : ℂ) / 2 := by
        rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hs6 : (Real.sqrt 6 : ℂ)⁻¹ * (Real.sqrt 6 : ℂ)⁻¹ = (1 : ℂ) / 6 := by
        rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hs3 : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = (1 : ℂ) / 3 := by
        rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hsum : (2 : ℂ)⁻¹ + 6⁻¹ + 3⁻¹ = 1 := by norm_num
      rw [Fin.sum_univ_five]
      ext a b
      have ha : a = wtQ0 ∨ a = wtQ1 := by
        cases h : a 0 <;> [left; right] <;> (funext i; fin_cases i; exact h)
      have hb : b = wtQ0 ∨ b = wtQ1 := by
        cases h : b 0 <;> [left; right] <;> (funext i; fin_cases i; exact h)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [Matrix.add_apply, Matrix.smul_apply, wtQ0_ne_wtQ1, wtQ0_ne_wtQ1.symm,
          Complex.conj_ofReal, hs2, hs6, hs3, hsum] }

private theorem wThermalHalf_apply_diag {p : ℝ} :
    wThermalHalf.apply
        (diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) =
      diagonal fun x : Fin 1 → Bool =>
        if x 0 then (((1 - p) / 2 + 1 / 3 : ℝ) : ℂ) else ((p / 2 + 1 / 6 : ℝ) : ℂ) := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 : ℂ) / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs6 : ((Real.sqrt 6 : ℂ)⁻¹) ^ 2 = (1 : ℂ) / 6 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs3 : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = (1 : ℂ) / 3 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [QuantumChannel.apply_eq_sum]
  unfold wThermalHalf
  rw [Fin.sum_univ_five]
  ext a b
  have ha : a = wtQ0 ∨ a = wtQ1 := by
    cases h : a 0 <;> [left; right] <;> (funext i; fin_cases i; exact h)
  have hb : b = wtQ0 ∨ b = wtQ1 := by
    cases h : b 0 <;> [left; right] <;> (funext i; fin_cases i; exact h)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · suffices h : (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (p : ℂ)) +
        (Real.sqrt 6 : ℂ)⁻¹ * (p : ℂ) * (Real.sqrt 6 : ℂ)⁻¹ +
        (Real.sqrt 6 : ℂ)⁻¹ * (1 - (p : ℂ)) * (Real.sqrt 6 : ℂ)⁻¹ = (p : ℂ) / 2 + 6⁻¹ by
      simpa [Matrix.add_apply, Matrix.smul_apply, wtQ0_zero, wtQ1_zero,
        wtQ0_ne_wtQ1, wtQ0_ne_wtQ1.symm, Complex.conj_ofReal] using h
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (p : ℂ)) +
          (Real.sqrt 6 : ℂ)⁻¹ * (p : ℂ) * (Real.sqrt 6 : ℂ)⁻¹ +
          (Real.sqrt 6 : ℂ)⁻¹ * (1 - (p : ℂ)) * (Real.sqrt 6 : ℂ)⁻¹ =
        (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * (p : ℂ) + (Real.sqrt 6 : ℂ)⁻¹ ^ 2 := by ring
      _ = (1 / 2 : ℂ) * (p : ℂ) + 1 / 6 := by rw [hs2, hs6]
      _ = (p : ℂ) / 2 + 6⁻¹ := by ring
  · simp [Matrix.add_apply, Matrix.smul_apply, wtQ0_zero, wtQ1_zero,
      wtQ0_ne_wtQ1, wtQ0_ne_wtQ1.symm, Complex.conj_ofReal]
  · simp [Matrix.add_apply, Matrix.smul_apply, wtQ0_zero, wtQ1_zero,
      wtQ0_ne_wtQ1, wtQ0_ne_wtQ1.symm, Complex.conj_ofReal]
  · suffices h : (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (1 - (p : ℂ))) +
        (Real.sqrt 3 : ℂ)⁻¹ * (p : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ +
        (Real.sqrt 3 : ℂ)⁻¹ * (1 - (p : ℂ)) * (Real.sqrt 3 : ℂ)⁻¹ = (1 - (p : ℂ)) / 2 + 3⁻¹ by
      simpa [Matrix.add_apply, Matrix.smul_apply, wtQ0_zero, wtQ1_zero,
        wtQ0_ne_wtQ1, wtQ0_ne_wtQ1.symm, Complex.conj_ofReal] using h
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (1 - (p : ℂ))) +
          (Real.sqrt 3 : ℂ)⁻¹ * (p : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ +
          (Real.sqrt 3 : ℂ)⁻¹ * (1 - (p : ℂ)) * (Real.sqrt 3 : ℂ)⁻¹ =
        (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * (1 - (p : ℂ)) + (Real.sqrt 3 : ℂ)⁻¹ ^ 2 := by ring
      _ = (1 / 2 : ℂ) * (1 - (p : ℂ)) + 1 / 3 := by rw [hs2, hs3]
      _ = (1 - (p : ℂ)) / 2 + 3⁻¹ := by ring

private theorem wt_relativeEntropyReal_diag_le_one
    (p0 p1 q0 q1 : ℝ) (hval : p0 * (Real.log p0 - Real.log q0) +
      p1 * (Real.log p1 - Real.log q1) ≤ 1) :
    relativeEntropyReal
      (diagonal fun x : Fin 1 → Bool => if x 0 then (p1 : ℂ) else (p0 : ℂ))
      (diagonal fun x : Fin 1 → Bool => if x 0 then (q1 : ℂ) else (q0 : ℂ)) ≤ 1 := by
  unfold relativeEntropyReal
  have hp_eq : (fun x : Fin 1 → Bool => if x 0 then (p1 : ℂ) else (p0 : ℂ)) =
      fun x => (((if x 0 then p1 else p0 : ℝ)) : ℂ) :=
    funext fun x => by cases x 0 <;> rfl
  have hq_eq : (fun x : Fin 1 → Bool => if x 0 then (q1 : ℂ) else (q0 : ℂ)) =
      fun x => (((if x 0 then q1 else q0 : ℝ)) : ℂ) :=
    funext fun x => by cases x 0 <;> rfl
  rw [hp_eq, hq_eq, wt_cfc_diagonal, wt_cfc_diagonal, Matrix.mul_sub, diagonal_mul_diagonal,
    diagonal_mul_diagonal, trace_sub, trace_diagonal, trace_diagonal]
  simp only [wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1, wtQ0_zero, wtQ1_zero,
    Bool.false_eq_true, ↓reduceIte, Complex.sub_re, Complex.add_re, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  linarith

/-- **Joint non-vacuity witness for Appendix G (`Thermodynamics.lean`)**:
certifies that all hypotheses of `sampling_bound_freeEnergy`,
`freeEnergy_decay_of_entropyProductionRate`, and `sampling_bound_freeEnergy_exp` are jointly
inhabited on a non-trivial 1-qubit thermal system (`β = 1`, `H = diag(ln 2, 0)`, Gibbs state
`σ_{β, H} = diag(1/3, 2/3)`, `α_ent = 1`, `T = ln 2`, `ΔF = 1`, `ΔF₀ = 2`, `δ = 1/4`, `ε = 1/3`,
and relaxation trajectory `ρ(t) = e^{-t} τ₀ + (1 - e^{-t}) σ_{β, H}`). -/
theorem nonvacuity_thermodynamics :
    ∃ (S : QEMStrategy (Fin 1 → Bool) 1) (β α_ent T ΔF ΔF₀ δ ε : ℝ)
      (H : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (states observables : Set (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
      (ρ σ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (ρt Lρ : ℝ → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
      0 < β ∧ 0 < α_ent ∧ 0 < T ∧ 0 < ΔF ∧ 0 < ΔF₀ ∧
      H.IsHermitian ∧
      ρ ∈ states ∧ σ ∈ states ∧ IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      observables.Nonempty ∧
      S.AchievesAccuracy states observables δ ε ∧
      2 * δ < obsDistinguishability observables ρ σ ∧
      0 < ε ∧ ε ≤ 1 / 2 ∧
      (∀ n : Fin 1,
        freeEnergy β H ((S.noise n).apply ρ) - freeEnergy β H (gibbsState β H) ≤ ΔF) ∧
      (∀ n : Fin 1,
        freeEnergy β H ((S.noise n).apply σ) - freeEnergy β H (gibbsState β H) ≤ ΔF) ∧
      (∀ n : Fin 1,
        freeEnergy β H ((S.noise n).apply ρ) - freeEnergy β H (gibbsState β H) ≤
          Real.exp (-α_ent * T) * ΔF₀) ∧
      (∀ n : Fin 1,
        freeEnergy β H ((S.noise n).apply σ) - freeEnergy β H (gibbsState β H) ≤
          Real.exp (-α_ent * T) * ΔF₀) ∧
      ContinuousOn (fun t => freeEnergy β H (ρt t)) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Ioo 0 T, (ρt t).PosDef) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i j, HasDerivAt (fun s => ρt s i j) (Lρ t i j) t) ∧
      (∀ t ∈ Set.Ioo 0 T, (Lρ t).trace.re = 0) ∧
      (∀ t ∈ Set.Ioo 0 T,
        α_ent * (β * (freeEnergy β H (ρt t) - freeEnergy β H (gibbsState β H))) ≤
          -(Lρ t * cfc Real.log (ρt t)).trace.re - β * (H * Lρ t).trace.re) := by
  let H : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    diagonal fun x => if x 0 then (0 : ℂ) else (Real.log 2 : ℂ)
  have hH : H.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by
    funext x
    cases hx : x 0 <;>
      simp only [hx, Bool.false_eq_true, ↓reduceIte, Pi.star_apply, Complex.star_def, map_zero,
        Complex.conj_ofReal])
  let σeq : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    diagonal fun x => if x 0 then ((2 / 3 : ℝ) : ℂ) else ((1 / 3 : ℝ) : ℂ)
  have hgibbs : gibbsState 1 H = σeq := by
    rw [gibbsState_eq_smul_exp]
    have hsm : (-(1 : ℝ) : ℂ) = -(1 : ℂ) := by simp
    rw [hsm]
    have hexp : open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp ((-(1 : ℂ)) • H) =
          diagonal fun x : Fin 1 → Bool => if x 0 then (1 : ℂ) else ((1 / 2 : ℝ) : ℂ) := by
      have hdiag : ((-(1 : ℂ)) • H) =
          diagonal fun x : Fin 1 → Bool => if x 0 then (0 : ℂ) else (-(Real.log 2 : ℂ)) := by
        ext x y; by_cases hxy : x = y
        · subst hxy; cases hx : x 0 <;> simp [H, hx]
        · simp [H, hxy]
      rw [hdiag, Matrix.exp_diagonal]
      congr 1; funext x; cases hx : x 0
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ,
          Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      · simp [hx, Pi.coe_exp]
    rw [hexp]
    have htr : (diagonal fun x : Fin 1 → Bool =>
        if x 0 then (1 : ℂ) else ((1 / 2 : ℝ) : ℂ)).trace = ((3 / 2 : ℝ) : ℂ) := by
      rw [trace_diagonal, wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]
      simp [wtQ0_zero, wtQ1_zero]; norm_num
    rw [htr]
    ext x y
    by_cases hxy : x = y
    · subst hxy; cases hx : x 0 <;> simp [σeq, hx]; norm_num
    · simp [σeq, hxy]
  have hσeq_dm : IsDensityMatrix σeq := by
    rw [← hgibbs]; exact isDensityMatrix_gibbsState 1 hH
  let S : QEMStrategy (Fin 1 → Bool) 1 :=
    { noise := fun _ => wThermalHalf, process := fun _ => wtZMeasProcess }
  have hΦ0 : wThermalHalf.apply wtKet0 =
      diagonal fun x : Fin 1 → Bool => if x 0 then ((1 / 3 : ℝ) : ℂ) else ((2 / 3 : ℝ) : ℂ) := by
    have hq : wtKet0 = diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - (1 : ℝ) : ℝ) : ℂ)
        else ((1 : ℝ) : ℂ) := by unfold wtKet0; congr 1; funext x; cases x 0 <;> simp
    rw [hq, wThermalHalf_apply_diag]
    congr 1; funext x; cases x 0 <;> norm_num
  have hΦ1 : wThermalHalf.apply wtKet1 =
      diagonal fun x : Fin 1 → Bool => if x 0 then ((5 / 6 : ℝ) : ℂ) else ((1 / 6 : ℝ) : ℂ) := by
    have hq : wtKet1 = diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - (0 : ℝ) : ℝ) : ℂ)
        else ((0 : ℝ) : ℂ) := by unfold wtKet1; congr 1; funext x; cases x 0 <;> simp
    rw [hq, wThermalHalf_apply_diag]
    congr 1; funext x; cases x 0 <;> norm_num
  have hF0_le :
      freeEnergy 1 H (wThermalHalf.apply wtKet0) - freeEnergy 1 H (gibbsState 1 H) ≤ 1 := by
    have hrel := relativeEntropyReal_gibbsState (β := 1) one_ne_zero hH
      (wThermalHalf.apply_isDensityMatrix wt_isDensityMatrix_ket0)
    rw [one_mul, hgibbs] at hrel
    rw [hgibbs, ← hrel, hΦ0]
    refine wt_relativeEntropyReal_diag_le_one (2 / 3) (1 / 3) (1 / 3) (2 / 3) ?_
    have hl : (2 / 3 : ℝ) * (Real.log (2 / 3) - Real.log (1 / 3)) +
        1 / 3 * (Real.log (1 / 3) - Real.log (2 / 3)) = (1 / 3 : ℝ) * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_one]; ring
    rw [hl]
    linarith [log_two_lt_one]
  have hF1_le :
      freeEnergy 1 H (wThermalHalf.apply wtKet1) - freeEnergy 1 H (gibbsState 1 H) ≤ 1 := by
    have hrel := relativeEntropyReal_gibbsState (β := 1) one_ne_zero hH
      (wThermalHalf.apply_isDensityMatrix wt_isDensityMatrix_ket1)
    rw [one_mul, hgibbs] at hrel
    rw [hgibbs, ← hrel, hΦ1]
    refine wt_relativeEntropyReal_diag_le_one (1 / 6) (5 / 6) (1 / 3) (2 / 3) ?_
    have hlog1 : Real.log (1 / 6 : ℝ) - Real.log (1 / 3 : ℝ) ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log (by norm_num) (by norm_num))
    have hlog2 : Real.log (5 / 6 : ℝ) - Real.log (2 / 3 : ℝ) ≤ 1 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have : (5 / 6 : ℝ) / (2 / 3) = 5 / 4 := by norm_num
      rw [this]
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    nlinarith
  have hexp_half : Real.exp (-(1 : ℝ) * Real.log 2) * 2 = 1 := by
    rw [neg_mul, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  let pFun : ℝ → ℝ := fun t => 1 / 3 + Real.exp (-t) * (5 / 12)
  let ρt : ℝ → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := fun t =>
    diagonal fun x => if x 0 then ((1 - pFun t : ℝ) : ℂ) else ((pFun t : ℝ) : ℂ)
  let Lρ' : ℝ → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := fun t => σeq - ρt t
  have hpFun_range : ∀ t ≥ (0 : ℝ), 0 < pFun t ∧ pFun t < 1 := fun t ht => by
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h0 : 0 < Real.exp (-t) := Real.exp_pos _
    dsimp only [pFun]
    constructor <;> linarith
  have hρt_dm : ∀ t ≥ (0 : ℝ), IsDensityMatrix (ρt t) := fun t ht => by
    obtain ⟨hp0, hp1⟩ := hpFun_range t ht
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun x => Complex.nonneg_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · cases x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_re] <;>
        linarith
    · split_ifs <;> rfl
    · rw [trace_diagonal, wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]
      simp [wtQ0_zero, wtQ1_zero]
  refine ⟨S, 1, 1, Real.log 2, 1, 2, 1 / 4, 1 / 3, H, {wtKet0, wtKet1}, {wtZ}, wtKet0, wtKet1,
    ρt, Lρ',
    by norm_num, by norm_num, log_two_pos, by norm_num, by norm_num, hH,
    Or.inl rfl, Or.inr rfl, wt_isDensityMatrix_ket0, wt_isDensityMatrix_ket1, ⟨wtZ, rfl⟩,
    ?_, by rw [wt_obsDist_Z_ket0_ket1]; norm_num, by norm_num, by norm_num,
    fun _ => hF0_le, fun _ => hF1_le,
    fun _ => by rw [hexp_half]; exact hF0_le,
    fun _ => by rw [hexp_half]; exact hF1_le,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- AchievesAccuracy
    intro τ hτ A hA
    have hAZ : A = wtZ := hA; subst hAZ
    rcases hτ with rfl | rfl
    · rw [wt_expVal_Z_ket0]
      refine wtZMeas_probWithin_ge_zero (wThermalHalf.apply_isDensityMatrix wt_isDensityMatrix_ket0)
        (by norm_num) ?_
      rw [hΦ0]; simp [wtQ0]; norm_num
    · rw [wt_expVal_Z_ket1]
      refine wtZMeas_probWithin_ge_one (wThermalHalf.apply_isDensityMatrix wt_isDensityMatrix_ket1)
        (by norm_num) ?_
      rw [hΦ1]; simp [wtQ1]; norm_num
  · -- ContinuousOn (fun t => freeEnergy 1 H (ρt t)) [0, ln 2]
    have hrew : ∀ t ∈ Set.Icc (0 : ℝ) (Real.log 2),
        freeEnergy 1 H (ρt t) =
          relativeEntropyReal (ρt t) σeq + freeEnergy 1 H σeq := fun t ht => by
      have hrel := relativeEntropyReal_gibbsState (β := 1) one_ne_zero hH (hρt_dm t ht.1)
      rw [one_mul, hgibbs] at hrel; linarith
    refine ContinuousOn.congr ?_ hrew
    have hcont_p : Continuous pFun := by
      dsimp only [pFun]
      exact continuous_const.add ((Real.continuous_exp.comp continuous_neg).mul continuous_const)
    have hrew2 : ∀ t ∈ Set.Icc (0 : ℝ) (Real.log 2),
        relativeEntropyReal (ρt t) σeq + freeEnergy 1 H σeq =
          (pFun t * Real.log (pFun t) + (1 - pFun t) * Real.log (1 - pFun t) -
            (pFun t * Real.log (1 / 3) + (1 - pFun t) * Real.log (2 / 3))) +
          freeEnergy 1 H σeq := fun t _ => by
      unfold relativeEntropyReal
      have hρt' : ρt t = diagonal fun x : Fin 1 → Bool =>
          (((if x 0 then 1 - pFun t else pFun t : ℝ)) : ℂ) := by
        dsimp only [ρt]; congr 1; funext x; cases x 0 <;> rfl
      have hσ_eq : σeq = diagonal fun x : Fin 1 → Bool =>
          (((if x 0 then (2 / 3 : ℝ) else 1 / 3 : ℝ)) : ℂ) := by
        dsimp only [σeq]; congr 1; funext x; cases x 0 <;> rfl
      rw [hρt', hσ_eq, wt_cfc_diagonal, wt_cfc_diagonal, Matrix.mul_sub, diagonal_mul_diagonal,
        diagonal_mul_diagonal, trace_sub, trace_diagonal, trace_diagonal]
      simp only [wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1, wtQ0_zero, wtQ1_zero,
        Bool.false_eq_true, ↓reduceIte, Complex.sub_re, Complex.add_re, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    refine ContinuousOn.congr ?_ hrew2
    have hcont_1mp : Continuous (fun t => 1 - pFun t) := continuous_const.sub hcont_p
    have hc1 := Real.continuous_mul_log.comp hcont_p
    have hc2 := Real.continuous_mul_log.comp hcont_1mp
    exact ((((hc1.add hc2).sub ((hcont_p.mul continuous_const).add
      (hcont_1mp.mul continuous_const))).add continuous_const)).continuousOn
  · -- PosDef on (0, ln 2)
    intro t ht
    obtain ⟨hp0, hp1⟩ := hpFun_range t (le_of_lt ht.1)
    refine Matrix.posDef_diagonal_iff.mpr fun x => ?_
    cases hx : x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact_mod_cast hp0
    · exact_mod_cast (sub_pos.mpr hp1)
  · -- HasDerivAt on (0, ln 2)
    intro t _ i j
    have hp_deriv : HasDerivAt pFun (1 / 3 - pFun t) t := by
      have hexp : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id t).neg).exp
      have hmul := hexp.mul_const (5 / 12 : ℝ)
      have hadd := (hasDerivAt_const t (1 / 3 : ℝ)).add hmul
      convert hadd using 1
      dsimp only [pFun]; ring
    by_cases hij : i = j
    · subst hij
      cases hi : i 0
      · have hfn : (fun s => ρt s i i) = fun s => (pFun s : ℂ) := by
          ext s; simp [ρt, hi]
        have hval : Lρ' t i i = ((1 / 3 - pFun t : ℝ) : ℂ) := by
          simp [Lρ', σeq, ρt, hi, Complex.ofReal_sub]
        rw [hfn, hval]
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hp_deriv
      · have hfn : (fun s => ρt s i i) = fun s => ((1 - pFun s : ℝ) : ℂ) := by
          ext s; simp [ρt, hi]
        have hval : Lρ' t i i = ((pFun t - 1 / 3 : ℝ) : ℂ) := by
          simp [Lρ', σeq, ρt, hi, Complex.ofReal_sub]; ring
        rw [hfn, hval]
        have hsub := (hasDerivAt_const t (1 : ℝ)).sub hp_deriv
        have hsub' : HasDerivAt (fun s => 1 - pFun s) (pFun t - 1 / 3) t := by
          convert hsub using 1; ring
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsub'
    · have hfn : (fun s => ρt s i j) = fun _ => 0 := by ext s; simp [ρt, hij]
      have hval : Lρ' t i j = 0 := by simp [Lρ', σeq, ρt, hij]
      rw [hfn, hval]
      exact hasDerivAt_const t (0 : ℂ)
  · -- Trace zero
    intro t _
    simp only [Lρ', σeq, ρt, trace_sub, trace_diagonal, wt_univ_oneBool,
      Finset.sum_pair wtQ0_ne_wtQ1, wtQ0_zero, wtQ1_zero, Bool.false_eq_true, ↓reduceIte]
    simp; ring
  · -- Entropy production rate bound: LHS = S(ρt ‖ σeq) ≤ S(ρt ‖ σeq) + S(σeq ‖ ρt) = RHS
    intro t ht
    obtain ⟨hp0, hp1⟩ := hpFun_range t (le_of_lt ht.1)
    have hrel := relativeEntropyReal_gibbsState (β := 1) one_ne_zero hH (hρt_dm t (le_of_lt ht.1))
    rw [one_mul, hgibbs] at hrel
    rw [one_mul, one_mul, hgibbs, ← hrel]
    have hρt_pos : (ρt t).PosDef := Matrix.posDef_diagonal_iff.mpr fun x => by
      cases hx : x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact_mod_cast hp0
      · exact_mod_cast (sub_pos.mpr hp1)
    have hnonneg : 0 ≤ relativeEntropyReal σeq (ρt t) :=
      relativeEntropyReal_nonneg hσeq_dm (hρt_dm t (le_of_lt ht.1)) (supportLE_of_posDef hρt_pos)
    have hid : relativeEntropyReal (ρt t) σeq + relativeEntropyReal σeq (ρt t) =
        -(Lρ' t * cfc Real.log (ρt t)).trace.re - 1 * (H * Lρ' t).trace.re := by
      have hρt' : ρt t = diagonal fun x : Fin 1 → Bool =>
          (((if x 0 then 1 - pFun t else pFun t : ℝ)) : ℂ) := by
        dsimp only [ρt]; congr 1; funext x; cases x 0 <;> rfl
      have hσ_eq : σeq = diagonal fun x : Fin 1 → Bool =>
          (((if x 0 then (2 / 3 : ℝ) else 1 / 3 : ℝ)) : ℂ) := by
        dsimp only [σeq]; congr 1; funext x; cases x 0 <;> rfl
      have hL' : Lρ' t = diagonal fun x : Fin 1 → Bool =>
          (((if x 0 then 2 / 3 - (1 - pFun t) else 1 / 3 - pFun t : ℝ)) : ℂ) := by
        ext a b; by_cases hab : a = b
        · subst hab; cases ha : a 0 <;> simp [Lρ', σeq, ρt, ha, Complex.ofReal_sub]
        · simp [Lρ', σeq, ρt, hab]
      have hH' : H = diagonal fun x : Fin 1 → Bool =>
          (((if x 0 then (0 : ℝ) else Real.log 2 : ℝ)) : ℂ) := by
        dsimp only [H]; congr 1; funext x; cases x 0 <;> rfl
      have hdiff_log : Real.log (1 / 3 : ℝ) - Real.log (2 / 3 : ℝ) = -Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_one]
        ring
      unfold relativeEntropyReal
      rw [hρt', hσ_eq, wt_cfc_diagonal, wt_cfc_diagonal, hL', hH']
      simp only [Matrix.mul_sub, diagonal_mul_diagonal, trace_sub, trace_diagonal,
        wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1, wtQ0_zero, wtQ1_zero, Bool.false_eq_true,
        ↓reduceIte, ← Complex.ofReal_mul, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        one_mul]
      have hlog_eq : Real.log (1 / 3 : ℝ) = Real.log (2 / 3 : ℝ) - Real.log 2 := by linarith
      rw [hlog_eq]
      ring_nf
    linarith

/-- **Non-vacuity witness for a genuinely atomless continuous-outcome Borel `TrailingProcess`**:
on 1 qubit under `γ = 1/4` local depolarizing noise, assigns uniform normalized Lebesgue
measure on `[3/4, 5/4]` (for `|0⟩`) and `[-5/4, -3/4]` (for `|1⟩`) as Borel POVM effects,
proving probability-measure atomlessness `(∀ a, P.probMeasure (S.distortedState ρ) {a} = 0)`,
`S.AchievesAccuracy {wtKet0, wtKet1} {wtZ} (1/2) (1/8)`, and
`S.HasBoundedBiasStdDev ... (1/2) (3/2)`. -/
theorem nonvacuity_continuous_trailingProcess :
    ∃ (S : QEMStrategy (Fin 1 → Bool) 1)
      (states observables : Set (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
      (ρ σ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
      ρ ∈ states ∧ σ ∈ states ∧ IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      observables.Nonempty ∧
      (∀ A ∈ observables, ∀ a : ℝ, (S.process A).probMeasure (S.distortedState ρ) {a} = 0) ∧
      S.AchievesAccuracy states observables (1 / 2) (1 / 8) ∧
      2 * (1 / 2 : ℝ) < obsDistinguishability observables ρ σ ∧
      S.HasBoundedBiasStdDev states observables (1 / 2) (3 / 2) := by
  let μ₀ : MeasureTheory.Measure ℝ :=
    (2 : ENNReal) • MeasureTheory.volume.restrict (Set.Icc (3 / 4 : ℝ) (5 / 4))
  let μ₁ : MeasureTheory.Measure ℝ :=
    (2 : ENNReal) • MeasureTheory.volume.restrict (Set.Icc (-5 / 4 : ℝ) (-3 / 4))
  have hμ₀_fin : MeasureTheory.IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  have hμ₁_fin : MeasureTheory.IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    simp only [μ₁, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  have hμ₀_univ : μ₀.real Set.univ = 1 := by
    simp only [μ₀, MeasureTheory.Measure.real, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hμ₁_univ : μ₁.real Set.univ = 1 := by
    simp only [μ₁, MeasureTheory.Measure.real, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hhasSum_real : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ]
      (f : ℕ → Set ℝ), (∀ n, MeasurableSet (f n)) → Pairwise (Function.onFun Disjoint f) →
      HasSum (fun n => μ.real (f n)) (μ.real (⋃ n, f n)) := by
    intro μ _ f hf hdisj
    have htsum : μ (⋃ n, f n) = ∑' n, μ (f n) := MeasureTheory.measure_iUnion hdisj hf
    have hsum_enn : HasSum (fun n => μ (f n)) (μ (⋃ n, f n)) := by
      rw [htsum]; exact CompleteLattice.summable.hasSum
    have hne_top : μ (⋃ n, f n) ≠ ⊤ := MeasureTheory.measure_ne_top μ _
    have htend := hsum_enn.tendsto_sum_nat
    have hcont : ContinuousAt ENNReal.toReal (μ (⋃ n, f n)) :=
      ENNReal.continuousAt_toReal hne_top
    have hlim : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, μ.real (f i)) Filter.atTop
        (nhds (μ.real (⋃ n, f n))) := by
      have h1 := (hcont.tendsto.comp htend)
      refine h1.congr fun N => ?_
      simp [MeasureTheory.measureReal_def,
        ENNReal.toReal_sum (fun i _ => MeasureTheory.measure_ne_top μ (f i))]
    exact (hasSum_iff_tendsto_nat_of_nonneg
      (fun _ => MeasureTheory.measureReal_nonneg) _).mpr hlim
  let D₀ : Matrix (Fin 1 → Fin 1 → Bool) (Fin 1 → Fin 1 → Bool) ℂ :=
    diagonal fun f => if f 0 0 then (0 : ℂ) else 1
  let D₁ : Matrix (Fin 1 → Fin 1 → Bool) (Fin 1 → Fin 1 → Bool) ℂ :=
    diagonal fun f => if f 0 0 then (1 : ℂ) else 0
  have hdiag_split : ∀ s : Set ℝ,
      (diagonal fun f : Fin 1 → Fin 1 → Bool =>
        if f 0 0 then (μ₁.real s : ℂ) else (μ₀.real s : ℂ)) =
      (μ₀.real s) • D₀ + (μ₁.real s) • D₁ := by
    intro s
    ext a b
    by_cases hab : a = b
    · subst hab; cases ha : a 0 0 <;> simp [D₀, D₁, ha, Complex.real_smul]
    · simp [D₀, D₁, hab]
  let Pcont : TrailingProcess (Fin 1 → Bool) 1 :=
    { effect := fun s => diagonal fun f : Fin 1 → Fin 1 → Bool =>
        if f 0 0 then (μ₁.real s : ℂ) else (μ₀.real s : ℂ)
      posSemidef := fun s _ => Matrix.posSemidef_diagonal_iff.mpr fun f =>
        Complex.nonneg_iff.mpr
          ⟨by split_ifs <;> exact MeasureTheory.measureReal_nonneg, by split_ifs <;> rfl⟩
      effect_univ := by
        ext f g
        by_cases hfg : f = g
        · subst hfg; cases f 0 0 <;> simp [hμ₀_univ, hμ₁_univ]
        · simp [Matrix.diagonal_apply_ne _ hfg, Matrix.one_apply_ne hfg]
      effect_iUnion := fun f hf hdisj => by
        simp_rw [hdiag_split]
        exact ((hhasSum_real μ₀ f hf hdisj).smul_const D₀).add
          ((hhasSum_real μ₁ f hf hdisj).smul_const D₁) }
  let Φ := uniformLocalDepolarizing 1 (1 / 4) (by norm_num) (by norm_num)
  let S : QEMStrategy (Fin 1 → Bool) 1 := { noise := fun _ => Φ, process := fun _ => Pcont }
  have hΦ0 : Φ.apply wtKet0 =
      diagonal fun x : Fin 1 → Bool => if x 0 then ((1 / 8 : ℝ) : ℂ) else ((7 / 8 : ℝ) : ℂ) := by
    have hq : wtKet0 = diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - (1 : ℝ) : ℝ) : ℂ)
        else ((1 : ℝ) : ℂ) := by unfold wtKet0; congr 1; funext x; cases x 0 <;> simp
    rw [hq]
    have h := wt_apply_uniformLocalDepolarizing_one_diag
      (γ := 1 / 4) (p := 1) (by norm_num) (by norm_num)
    convert h using 2; funext x; cases x 0 <;> norm_num
  have hΦ1 : Φ.apply wtKet1 =
      diagonal fun x : Fin 1 → Bool => if x 0 then ((7 / 8 : ℝ) : ℂ) else ((1 / 8 : ℝ) : ℂ) := by
    have hq : wtKet1 = diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - (0 : ℝ) : ℝ) : ℂ)
        else ((0 : ℝ) : ℂ) := by unfold wtKet1; congr 1; funext x; cases x 0 <;> simp
    rw [hq]
    have h := wt_apply_uniformLocalDepolarizing_one_diag
      (γ := 1 / 4) (p := 0) (by norm_num) (by norm_num)
    convert h using 2; funext x; cases x 0 <;> norm_num
  have hPcont_probMeasure_eval : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Set ℝ),
      MeasurableSet s →
      (Pcont.effect s * tensorProdMatrix (fun _ : Fin 1 =>
        diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ))).trace.re =
        p * μ₀.real s + (1 - p) * μ₁.real s := by
    intro p _ _ s _
    simp only [Pcont, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, tensorProdMatrix_apply,
      Fin.prod_univ_one]
    let e1 : (Fin 1 → Fin 1 → Bool) ≃ (Fin 1 → Bool) := Equiv.funUnique (Fin 1) (Fin 1 → Bool)
    rw [← e1.symm.sum_comp, Complex.re_sum, wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]
    simp [e1, wtQ0_zero, wtQ1_zero, Complex.mul_re]; ring
  have hPcont_meas_eq : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      (Pcont.probMeasure (tensorProdMatrix fun _ : Fin 1 =>
        diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ))) =
        ENNReal.ofReal p • μ₀ + ENNReal.ofReal (1 - p) • μ₁ := by
    intro p hp0 hp1
    have hdm : IsDensityMatrix (tensorProdMatrix fun _ : Fin 1 =>
        diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) := by
      refine isDensityMatrix_tensorProdMatrix fun _ =>
        ⟨Matrix.posSemidef_diagonal_iff.mpr fun x =>
          Complex.nonneg_iff.mpr ⟨by
            cases x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_re] <;>
              linarith,
            by split_ifs <;> rfl⟩, ?_⟩
      rw [trace_diagonal, wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]
      simp [wtQ0_zero, wtQ1_zero]
    ext s hs
    rw [Pcont.probMeasure_apply hdm.posSemidef hs, hPcont_probMeasure_eval p hp0 hp1 s hs]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_add (mul_nonneg hp0 MeasureTheory.measureReal_nonneg)
      (mul_nonneg (sub_nonneg.mpr hp1) MeasureTheory.measureReal_nonneg),
      ENNReal.ofReal_mul hp0, ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
      MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ₀ s),
      ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ₁ s)]
  have hΦ0_diag : Φ.apply wtKet0 = diagonal fun x : Fin 1 → Bool =>
      if x 0 then ((1 - (7 / 8 : ℝ) : ℝ) : ℂ) else ((7 / 8 : ℝ) : ℂ) := by
    rw [hΦ0]; congr 1; funext x; cases x 0 <;> norm_num
  have hΦ1_diag : Φ.apply wtKet1 = diagonal fun x : Fin 1 → Bool =>
      if x 0 then ((1 - (1 / 8 : ℝ) : ℝ) : ℂ) else ((1 / 8 : ℝ) : ℂ) := by
    rw [hΦ1]; congr 1; funext x; cases x 0 <;> norm_num
  refine ⟨S, {wtKet0, wtKet1}, {wtZ}, wtKet0, wtKet1,
    Or.inl rfl, Or.inr rfl, wt_isDensityMatrix_ket0, wt_isDensityMatrix_ket1, ⟨wtZ, rfl⟩,
    ?_, ?_, by rw [wt_obsDist_Z_ket0_ket1]; norm_num, ?_⟩
  · -- Atomless: zero measure on every singleton `{a}`
    intro A hA a
    have hAZ : A = wtZ := hA; subst hAZ
    simp only [S, QEMStrategy.distortedState_eq_tensorProd, hΦ0_diag]
    have hzero : ∀ s : Set ℝ, (MeasureTheory.volume.restrict s) {a} = 0 := fun s => by
      rw [MeasureTheory.Measure.restrict_apply (MeasurableSet.singleton a)]
      exact MeasureTheory.measure_mono_null Set.inter_subset_left Real.volume_singleton
    have h0 : μ₀ {a} = 0 := by simp [μ₀, hzero]
    have h1 : μ₁ {a} = 0 := by simp [μ₁, hzero]
    rw [hPcont_meas_eq (7 / 8) (by norm_num) (by norm_num), add_apply]
    simp [h0, h1]
  · -- AchievesAccuracy (δ = 1/2, ε = 1/8)
    intro τ hτ A hA
    have hAZ : A = wtZ := hA; subst hAZ
    rcases hτ with rfl | rfl
    · rw [wt_expVal_Z_ket0]
      change 1 - 1 / 8 ≤ Pcont.probWithin (tensorProdMatrix fun _ : Fin 1 => Φ.apply wtKet0)
        1 (1 / 2)
      have hset0 : {a : ℝ | |1 - a| ≤ 1 / 2} = Set.Icc (1 / 2 : ℝ) (3 / 2) := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [TrailingProcess.probWithin_eq_trace_re, hset0, hΦ0_diag,
        hPcont_probMeasure_eval (7 / 8) (by norm_num) (by norm_num) _ measurableSet_Icc]
      have hm0 : μ₀.real (Set.Icc (1 / 2 : ℝ) (3 / 2)) = 1 := by
        have hle : μ₀.real (Set.Icc (1 / 2 : ℝ) (3 / 2)) ≤ 1 := by
          simpa [hμ₀_univ] using MeasureTheory.measureReal_mono (Set.subset_univ _) (μ := μ₀)
        have hge : 1 ≤ μ₀.real (Set.Icc (1 / 2 : ℝ) (3 / 2)) := by
          have hsub1 : μ₀.real (Set.Icc (3 / 4 : ℝ) (5 / 4)) = 1 := by
            simp only [μ₀, MeasureTheory.Measure.real, FunLike.coe_smul, Pi.smul_apply,
              smul_eq_mul, MeasureTheory.Measure.restrict_apply measurableSet_Icc, Set.inter_self,
              Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
            rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
          have hsub0 : Set.Icc (3 / 4 : ℝ) (5 / 4) ⊆ Set.Icc (1 / 2) (3 / 2) :=
            Set.Icc_subset_Icc (by norm_num) (by norm_num)
          linarith [MeasureTheory.measureReal_mono hsub0 (μ := μ₀)]
        linarith
      have hm1_nn : 0 ≤ μ₁.real (Set.Icc (1 / 2 : ℝ) (3 / 2)) := MeasureTheory.measureReal_nonneg
      nlinarith
    · rw [wt_expVal_Z_ket1]
      change 1 - 1 / 8 ≤ Pcont.probWithin (tensorProdMatrix fun _ : Fin 1 => Φ.apply wtKet1)
        (-1) (1 / 2)
      have hset1 : {a : ℝ | |-1 - a| ≤ 1 / 2} = Set.Icc (-3 / 2 : ℝ) (-1 / 2) := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [TrailingProcess.probWithin_eq_trace_re, hset1, hΦ1_diag,
        hPcont_probMeasure_eval (1 / 8) (by norm_num) (by norm_num) _ measurableSet_Icc]
      have hm1 : μ₁.real (Set.Icc (-3 / 2 : ℝ) (-1 / 2)) = 1 := by
        have hle : μ₁.real (Set.Icc (-3 / 2 : ℝ) (-1 / 2)) ≤ 1 := by
          simpa [hμ₁_univ] using MeasureTheory.measureReal_mono (Set.subset_univ _) (μ := μ₁)
        have hge : 1 ≤ μ₁.real (Set.Icc (-3 / 2 : ℝ) (-1 / 2)) := by
          have hsub1 : μ₁.real (Set.Icc (-5 / 4 : ℝ) (-3 / 4)) = 1 := by
            simp only [μ₁, MeasureTheory.Measure.real, FunLike.coe_smul, Pi.smul_apply,
              smul_eq_mul, MeasureTheory.Measure.restrict_apply measurableSet_Icc, Set.inter_self,
              Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
            rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
          have hsub0 : Set.Icc (-5 / 4 : ℝ) (-3 / 4) ⊆ Set.Icc (-3 / 2) (-1 / 2) :=
            Set.Icc_subset_Icc (by norm_num) (by norm_num)
          linarith [MeasureTheory.measureReal_mono hsub0 (μ := μ₁)]
        linarith
      have hm0_nn : 0 ≤ μ₀.real (Set.Icc (-3 / 2 : ℝ) (-1 / 2)) := MeasureTheory.measureReal_nonneg
      nlinarith
  · -- HasBoundedBiasStdDev (bMax = 1/2, σMax = 3/2)
    have hae0_icc : ∀ᵐ a ∂μ₀, a ∈ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
      rw [MeasureTheory.ae_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        MeasureTheory.Measure.restrict_apply' measurableSet_Icc]
      have hemp : {a : ℝ | a ∉ Set.Icc (3 / 4 : ℝ) (5 / 4)} ∩ Set.Icc (3 / 4) (5 / 4) = ∅ := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, h2⟩; exact h1 h2
      rw [hemp, MeasureTheory.measure_empty, mul_zero]
    have hae1_icc : ∀ᵐ a ∂μ₁, a ∈ Set.Icc (-5 / 4 : ℝ) (-3 / 4) := by
      rw [MeasureTheory.ae_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        MeasureTheory.Measure.restrict_apply' measurableSet_Icc]
      have hemp : {a : ℝ | a ∉ Set.Icc (-5 / 4 : ℝ) (-3 / 4)} ∩ Set.Icc (-5 / 4) (-3 / 4) = ∅ := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, h2⟩; exact h1 h2
      rw [hemp, MeasureTheory.measure_empty, mul_zero]
    have hmeasure_ae_le : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        let m := Pcont.probMeasure (tensorProdMatrix fun _ : Fin 1 =>
          diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ))
        MeasureTheory.IsProbabilityMeasure m ∧ (∀ᵐ a ∂m, |a| ≤ 3 / 2) := by
      intro p hp0 hp1
      have hdm : IsDensityMatrix (tensorProdMatrix fun _ : Fin 1 =>
          diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) := by
        refine isDensityMatrix_tensorProdMatrix fun _ =>
          ⟨Matrix.posSemidef_diagonal_iff.mpr fun x =>
            Complex.nonneg_iff.mpr ⟨by
              cases x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_re] <;>
                linarith,
              by split_ifs <;> rfl⟩, ?_⟩
        rw [trace_diagonal, wt_univ_oneBool, Finset.sum_pair wtQ0_ne_wtQ1]
        simp [wtQ0_zero, wtQ1_zero]
      refine ⟨Pcont.isProbabilityMeasure_probMeasure hdm, ?_⟩
      have hae0_abs : ∀ᵐ a ∂μ₀, |a| ≤ 3 / 2 :=
        hae0_icc.mono fun a ha => abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have hae1_abs : ∀ᵐ a ∂μ₁, |a| ≤ 3 / 2 :=
        hae1_icc.mono fun a ha => abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have hzero_smul : ∀ (c : ENNReal) (ν : MeasureTheory.Measure ℝ) (s : Set ℝ),
          ν s = 0 → (c • ν) s = 0 := fun c ν s hs => by simp [hs]
      rw [hPcont_meas_eq p hp0 hp1, MeasureTheory.ae_iff, add_apply,
        hzero_smul _ μ₀ _ (MeasureTheory.ae_iff.mp hae0_abs),
        hzero_smul _ μ₁ _ (MeasureTheory.ae_iff.mp hae1_abs), zero_add]
    have hmean_bound : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
        let m := Pcont.probMeasure (tensorProdMatrix fun _ : Fin 1 =>
          diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ))
        MeasureTheory.Integrable (fun a : ℝ => a ^ 2) m ∧
        |∫ a : ℝ, a ∂m - (2 * p - 1)| ≤ 1 / 4 ∧
        Real.sqrt (∫ a : ℝ, (a - ∫ b : ℝ, b ∂m) ^ 2 ∂m) ≤ 3 / 2 := by
      intro p hp0 hp1
      obtain ⟨hprob, hae⟩ := hmeasure_ae_le p hp0 hp1
      set m := Pcont.probMeasure (tensorProdMatrix fun _ : Fin 1 =>
        diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ))
      have hint1 : MeasureTheory.Integrable (fun a : ℝ => a) m :=
        MeasureTheory.Integrable.of_mem_Icc (-3 / 2) (3 / 2) measurable_id.aemeasurable
          (hae.mono fun a ha =>
            Set.mem_Icc.mpr ⟨by linarith [abs_le.mp ha], by linarith [abs_le.mp ha]⟩)
      have hint2 : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) m :=
        MeasureTheory.Integrable.of_mem_Icc 0 (9 / 4)
          (measurable_id.pow_const 2).aemeasurable
          (hae.mono fun a ha => Set.mem_Icc.mpr ⟨sq_nonneg _, by nlinarith [abs_le.mp ha]⟩)
      have hstd_le : Real.sqrt (∫ a : ℝ, (a - ∫ b : ℝ, b ∂m) ^ 2 ∂m) ≤ 3 / 2 := by
        have hmean_abs : |∫ a : ℝ, a ∂m| ≤ 3 / 2 := by
          calc
            |∫ a : ℝ, a ∂m| ≤ ∫ a : ℝ, |a| ∂m := MeasureTheory.abs_integral_le_integral_abs
            _ ≤ ∫ _ : ℝ, (3 / 2 : ℝ) ∂m := MeasureTheory.integral_mono_ae
                hint1.abs (MeasureTheory.integrable_const _) hae
            _ = 3 / 2 := by simp
        have hvar_le : ∫ a : ℝ, (a - ∫ b : ℝ, b ∂m) ^ 2 ∂m ≤ (3 / 2 : ℝ) ^ 2 := by
          have heq_var : ∫ a : ℝ, (a - ∫ b : ℝ, b ∂m) ^ 2 ∂m =
              ∫ a : ℝ, a ^ 2 ∂m - (∫ a : ℝ, a ∂m) ^ 2 := by
            have he : ∫ a : ℝ, (a - ∫ b : ℝ, b ∂m) ^ 2 ∂m =
                ∫ a : ℝ, ((a ^ 2 - (2 * ∫ b : ℝ, b ∂m) * a) + (∫ b : ℝ, b ∂m) ^ 2) ∂m := by
              congr 1; funext a; ring
            have hsub_int : MeasureTheory.Integrable
                (fun a : ℝ => a ^ 2 - (2 * ∫ b : ℝ, b ∂m) * a) m :=
              hint2.sub (hint1.const_mul _)
            rw [he, MeasureTheory.integral_add (f := fun a : ℝ => a ^ 2 - (2 * ∫ b : ℝ, b ∂m) * a)
              (g := fun _ : ℝ => (∫ b : ℝ, b ∂m) ^ 2) hsub_int (MeasureTheory.integrable_const _),
              MeasureTheory.integral_sub (f := fun a : ℝ => a ^ 2)
                (g := fun a : ℝ => (2 * ∫ b : ℝ, b ∂m) * a) hint2 (hint1.const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
              MeasureTheory.probReal_univ, one_smul]
            ring
          rw [heq_var]
          have hle2 : ∫ a : ℝ, a ^ 2 ∂m ≤ (3 / 2 : ℝ) ^ 2 := by
            calc
              ∫ a : ℝ, a ^ 2 ∂m ≤ ∫ _ : ℝ, (3 / 2 : ℝ) ^ 2 ∂m :=
                MeasureTheory.integral_mono_ae hint2 (MeasureTheory.integrable_const _)
                  (hae.mono fun a ha => by nlinarith [abs_le.mp ha])
              _ = (3 / 2 : ℝ) ^ 2 := by simp
          linarith [sq_nonneg (∫ a : ℝ, a ∂m)]
        calc
          Real.sqrt (∫ a : ℝ, (a - ∫ b : ℝ, b ∂m) ^ 2 ∂m) ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt hvar_le
          _ = 3 / 2 := Real.sqrt_sq (by norm_num)
      -- Split `μ₀` (supported on `[3/4, 5/4]`) and `μ₁` (`[-5/4, -3/4]`)
      have hbias : |∫ a : ℝ, a ∂m - (2 * p - 1)| ≤ 1 / 4 := by
        have hm_eq : m = ENNReal.ofReal p • μ₀ + ENNReal.ofReal (1 - p) • μ₁ :=
          hPcont_meas_eq p hp0 hp1
        have hhint₀ : MeasureTheory.Integrable (fun a : ℝ => a) (ENNReal.ofReal p • μ₀) :=
          (MeasureTheory.Integrable.of_mem_Icc (3 / 4) (5 / 4)
            measurable_id.aemeasurable hae0_icc).smul_measure ENNReal.ofReal_lt_top.ne
        have hhint₁ : MeasureTheory.Integrable (fun a : ℝ => a) (ENNReal.ofReal (1 - p) • μ₁) :=
          (MeasureTheory.Integrable.of_mem_Icc (-5 / 4) (-3 / 4)
            measurable_id.aemeasurable hae1_icc).smul_measure ENNReal.ofReal_lt_top.ne
        rw [hm_eq, MeasureTheory.integral_add_measure hhint₀ hhint₁,
          MeasureTheory.integral_smul_measure (f := fun a : ℝ => a) (μ := μ₀)
            (c := ENNReal.ofReal p),
          MeasureTheory.integral_smul_measure (f := fun a : ℝ => a) (μ := μ₁)
            (c := ENNReal.ofReal (1 - p)),
          ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
        have hi0_int : MeasureTheory.Integrable (fun a : ℝ => a) μ₀ :=
          MeasureTheory.Integrable.of_mem_Icc (3 / 4) (5 / 4) measurable_id.aemeasurable hae0_icc
        have hi1_int : MeasureTheory.Integrable (fun a : ℝ => a) μ₁ :=
          MeasureTheory.Integrable.of_mem_Icc (-5 / 4) (-3 / 4) measurable_id.aemeasurable hae1_icc
        have hi0_lo : (3 / 4 : ℝ) ≤ ∫ a : ℝ, a ∂μ₀ := by
          have : (3 / 4 : ℝ) = ∫ _ : ℝ, (3 / 4 : ℝ) ∂μ₀ := by
            rw [MeasureTheory.integral_const, smul_eq_mul, hμ₀_univ, one_mul]
          rw [this]
          exact MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _) hi0_int
            (hae0_icc.mono fun a ha => ha.1)
        have hi0_hi : ∫ a : ℝ, a ∂μ₀ ≤ 5 / 4 := by
          have : (5 / 4 : ℝ) = ∫ _ : ℝ, (5 / 4 : ℝ) ∂μ₀ := by
            rw [MeasureTheory.integral_const, smul_eq_mul, hμ₀_univ, one_mul]
          rw [this]
          exact MeasureTheory.integral_mono_ae hi0_int (MeasureTheory.integrable_const _)
            (hae0_icc.mono fun a ha => ha.2)
        have hi1_lo : (-5 / 4 : ℝ) ≤ ∫ a : ℝ, a ∂μ₁ := by
          have : (-5 / 4 : ℝ) = ∫ _ : ℝ, (-5 / 4 : ℝ) ∂μ₁ := by
            rw [MeasureTheory.integral_const, smul_eq_mul, hμ₁_univ, one_mul]
          rw [this]
          exact MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _) hi1_int
            (hae1_icc.mono fun a ha => ha.1)
        have hi1_hi : ∫ a : ℝ, a ∂μ₁ ≤ -3 / 4 := by
          have : (-3 / 4 : ℝ) = ∫ _ : ℝ, (-3 / 4 : ℝ) ∂μ₁ := by
            rw [MeasureTheory.integral_const, smul_eq_mul, hμ₁_univ, one_mul]
          rw [this]
          exact MeasureTheory.integral_mono_ae hi1_int (MeasureTheory.integrable_const _)
            (hae1_icc.mono fun a ha => ha.2)
        rw [smul_eq_mul, smul_eq_mul, abs_le]
        constructor <;> nlinarith
      exact ⟨hint2, hbias, hstd_le⟩
    refine ⟨?_, ?_, ?_⟩
    · intro τ hτ _ _ _
      rcases hτ with rfl | rfl
      · simp only [S, QEMStrategy.distortedState_eq_tensorProd, hΦ0_diag]
        exact (hmean_bound (7 / 8) (by norm_num) (by norm_num)).1
      · simp only [S, QEMStrategy.distortedState_eq_tensorProd, hΦ1_diag]
        exact (hmean_bound (1 / 8) (by norm_num) (by norm_num)).1
    · intro τ hτ A hA
      have hAZ : A = wtZ := hA; subst hAZ
      rcases hτ with rfl | rfl
      · simp only [QEMStrategy.bias_eq_mean_sub, S, QEMStrategy.distortedState_eq_tensorProd,
          hΦ0_diag, wt_expVal_Z_ket0, TrailingProcess.mean_eq_integral]
        have hb := (hmean_bound (7 / 8) (by norm_num) (by norm_num)).2.1
        have h1 : (2 * (7 / 8 : ℝ) - 1) = 3 / 4 := by norm_num
        rw [h1] at hb; rw [abs_le] at hb ⊢; constructor <;> linarith
      · simp only [QEMStrategy.bias_eq_mean_sub, S, QEMStrategy.distortedState_eq_tensorProd,
          hΦ1_diag, wt_expVal_Z_ket1, TrailingProcess.mean_eq_integral]
        have hb := (hmean_bound (1 / 8) (by norm_num) (by norm_num)).2.1
        have h1 : (2 * (1 / 8 : ℝ) - 1) = -3 / 4 := by norm_num
        rw [h1] at hb; rw [abs_le] at hb ⊢; constructor <;> linarith
    · intro τ hτ A hA
      have hAZ : A = wtZ := hA; subst hAZ
      rcases hτ with rfl | rfl
      · simp only [QEMStrategy.stdDev_eq_process_stdDev, S,
          QEMStrategy.distortedState_eq_tensorProd, hΦ0_diag,
          TrailingProcess.stdDev_eq_sqrt_variance, TrailingProcess.variance_eq_integral,
          TrailingProcess.mean_eq_integral]
        exact (hmean_bound (7 / 8) (by norm_num) (by norm_num)).2.2
      · simp only [QEMStrategy.stdDev_eq_process_stdDev, S,
          QEMStrategy.distortedState_eq_tensorProd, hΦ1_diag,
          TrailingProcess.stdDev_eq_sqrt_variance, TrailingProcess.variance_eq_integral,
          TrailingProcess.mean_eq_integral]
        exact (hmean_bound (1 / 8) (by norm_num) (by norm_num)).2.2

end Papers.arxiv_2208_09178

end
