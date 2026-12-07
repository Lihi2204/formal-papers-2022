/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fábio Natali, Giovana Alves, "Monotonicity
   of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$", arXiv:2212.07561,
   https://arxiv.org/abs/2212.07561, DOI: https://doi.org/10.1007/s00605-024-01969-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07561.PlanarBase
public import PaperLib.Analysis.Sobolev.PeriodicReal.Embedding
public import PaperLib.Analysis.ODE.Hill.FloquetMonodromy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Constrained Variational Minimization for Positive Periodic Waves

Formalization of the constrained variational minimization problem Eq. (3.9), energy
functional Eq. (3.10), and Lemma 3.6 (`lemamin`: forward existence/smoothness, second
variation, and non-constancy for `L > 2π / √(k - 1)`) in Section 3 of Giovana Alves and Fábio
Natali, *Monotonicity of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$*
(`arXiv:2212.07561`), built under standard Lean axioms.

## Main declarations

* **Functional, constraint, and infimum** (Eqs. (3.9)–(3.10)):
  `energyFunctionalD`, `powerConstraintInt`, `minEnergyValue` and their `_def` / `_apply` APIs.
* **Forward variational theorem** (Lemma 3.6): `minEnergyValue_pos`, `minEnergyValue_le`,
  `minEnergyValue_mul_powerConstraintInt_le`, `exists_minEnergyValue_minimizer`,
  `contDiff_infty_of_isPowerWaveSol_of_pos`, `minimizer_abs_smooth_sol`, `lemamin_forward`.

## Source correspondence

* `monot-per-map3-ip.tex`, Section 3 (lines 431–465):
  Lemma 3.6 (`lemamin`), Eq. (3.9), and Eq. (3.10).
-/

public section
namespace Papers.arxiv_2212_07561
open _root_.ODE AddCircle HillOperator Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Real Topology

/-! ### 1. Variational Functional, Constraint, and Infimum -/

section VariationalSetup
variable (L : ℝ) [hL : Fact (0 < L)]
/-- Constrained variational energy functional `D(u) = (1 / 2) * (‖u'‖_{L²}² + ‖u‖_{L²}²)` on
`H¹_per([0, L])`. -/
noncomputable def energyFunctionalD (u : PeriodicH L 1) : ℝ :=
  (1 / 2 : ℝ) * (‖u.deriv 1‖ ^ 2 + ‖u.val‖ ^ 2)
/-- Functional-level definition of `energyFunctionalD`. -/
theorem energyFunctionalD_def :
    energyFunctionalD L = fun u ↦ (1 / 2 : ℝ) * (‖u.deriv 1‖ ^ 2 + ‖u.val‖ ^ 2) := by rfl
/-- Pointwise evaluation of `energyFunctionalD`. -/
@[simp, grind =]
theorem energyFunctionalD_apply (u : PeriodicH L 1) :
    energyFunctionalD L u = (1 / 2 : ℝ) * (‖u.deriv 1‖ ^ 2 + ‖u.val‖ ^ 2) := by rfl
/-- The variational functional `energyFunctionalD L u` equals `(1 / 2) * ‖u‖ ^ 2`. -/
theorem energyFunctionalD_eq_norm_sq (u : PeriodicH L 1) :
    energyFunctionalD L u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  have hsq := PeriodicH.norm_sq_eq u
  rw [Finset.Icc_self, Finset.sum_singleton] at hsq
  rw [energyFunctionalD_apply, hsq]; ring
/-- Nonnegativity of `energyFunctionalD`. -/
theorem energyFunctionalD_nonneg (u : PeriodicH L 1) : 0 ≤ energyFunctionalD L u := by
  rw [energyFunctionalD_eq_norm_sq]; positivity
/-- Homogeneous scaling `energyFunctionalD L (c • u) = c ^ 2 * energyFunctionalD L u`. -/
theorem energyFunctionalD_smul (c : ℝ) (u : PeriodicH L 1) :
    energyFunctionalD L (c • u) = c ^ 2 * energyFunctionalD L u := by
  rw [energyFunctionalD_eq_norm_sq, energyFunctionalD_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring
/-- Integral representation of `energyFunctionalD L u` from continuous `L`-periodic lifts of `u` and
its first derivative. -/
theorem energyFunctionalD_eq_integral_of_lifts (u : PeriodicH L 1) {f f' : ℝ → ℝ}
    (hf : Continuous f) (hperf : Function.Periodic f L)
    (hf' : Continuous f') (hperf' : Function.Periodic f' L)
    (hval : u.val = liftRealL2 L hf hperf) (hderiv : u.deriv 1 = liftRealL2 L hf' hperf') :
    energyFunctionalD L u = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (f' x ^ 2 + f x ^ 2) := by
  rw [energyFunctionalD_apply, hval, hderiv, norm_sq_liftRealL2, norm_sq_liftRealL2]
  congr 1
  exact (intervalIntegral.integral_add ((hf'.pow 2).intervalIntegrable 0 L)
    ((hf.pow 2).intervalIntegrable 0 L)).symm
/-- `L^{k+1}` constraint integral `∫ |u(x)| ^ (k + 1) dx` over `AddCircle L`. -/
noncomputable def powerConstraintInt (k : ℝ) (u : PeriodicH L 1) : ℝ :=
  ∫ x : AddCircle L, |u.toContinuousMap L le_rfl x| ^ (k + 1)
/-- Functional-level definition of `powerConstraintInt`. -/
theorem powerConstraintInt_def (k : ℝ) :
    powerConstraintInt L k = fun u ↦ ∫ x : AddCircle L, |u.toContinuousMap L le_rfl x| ^ (k + 1) :=
  by rfl

/-- Pointwise evaluation of `powerConstraintInt`. -/
@[simp, grind =]
theorem powerConstraintInt_apply (k : ℝ) (u : PeriodicH L 1) :
    powerConstraintInt L k u = ∫ x : AddCircle L, |u.toContinuousMap L le_rfl x| ^ (k + 1) := by
  rfl

/-- Interval-integral formula for `powerConstraintInt` over `[0, L]`. -/
theorem powerConstraintInt_eq_intervalIntegral (k : ℝ) (u : PeriodicH L 1) :
    powerConstraintInt L k u =
      ∫ x in (0 : ℝ)..L, |u.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1) := by
  rw [powerConstraintInt_apply, ← AddCircle.intervalIntegral_preimage L 0, zero_add]

/-- Nonnegativity of `powerConstraintInt`. -/
theorem powerConstraintInt_nonneg (k : ℝ) (u : PeriodicH L 1) :
    0 ≤ powerConstraintInt L k u := by
  rw [powerConstraintInt_apply]
  exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Homogeneous scaling of `powerConstraintInt` under scalar multiplication. -/
theorem powerConstraintInt_smul (k c : ℝ) (u : PeriodicH L 1) :
    powerConstraintInt L k (c • u) = |c| ^ (k + 1) * powerConstraintInt L k u := by
  rw [powerConstraintInt_apply, powerConstraintInt_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, abs_mul,
    Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]

/-- Modulus invariance of `powerConstraintInt`. -/
theorem powerConstraintInt_abs (k : ℝ) (u : PeriodicH L 1) :
    powerConstraintInt L k (u.abs L) = powerConstraintInt L k u := by
  rw [powerConstraintInt_apply, powerConstraintInt_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PeriodicH.toContinuousMap_abs, abs_abs]

/-- Strict positivity of `powerConstraintInt L k u` for `1 < k` and `u ≠ 0`. -/
theorem powerConstraintInt_pos_of_ne_zero {k : ℝ} (hk : 1 < k) {u : PeriodicH L 1}
    (hu : u ≠ 0) : 0 < powerConstraintInt L k u := by
  refine lt_of_le_of_ne (powerConstraintInt_nonneg L k u) (fun heq ↦ hu ?_)
  rw [powerConstraintInt_eq_intervalIntegral] at heq
  let f : ℝ → ℝ := fun x ↦ |u.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1)
  have hf_cont : Continuous f := by
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by linarith)
    exact continuous_abs.comp ((u.toContinuousMap L le_rfl).continuous.comp
      (AddCircle.continuous_mk' L))
  have hf_per : Function.Periodic f L := fun x ↦ by
    change |u.toContinuousMap L le_rfl ((x + L : ℝ) : AddCircle L)| ^ (k + 1) =
      |u.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1)
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hf_nn : ∀ x ∈ Set.Icc 0 (0 + L), 0 ≤ f x := fun x _ ↦
    Real.rpow_nonneg (abs_nonneg _) _
  have hzero := hf_per.eqOn_zero_of_intervalIntegral_eq_zero hf_cont hf_nn heq.symm
  have hall : ∀ x : ℝ, u.toContinuousMap L le_rfl (x : AddCircle L) = 0 := by
    have hcl : EqOn f 0 (Set.Icc 0 L) := by
      have hsub : Set.Icc 0 L ⊆ closure (Set.Ioo 0 L) := by
        rw [closure_Ioo hL.out.ne]
      refine (hzero.closure hf_cont continuous_const).mono ?_
      simpa [zero_add] using hsub
    intro x
    let m : ℤ := ⌊x / L⌋
    let y : ℝ := x - m * L
    have hy : y ∈ Set.Icc 0 L := ⟨by
      have := (le_div_iff₀ hL.out).1 (Int.floor_le (x / L)); linarith, by
      have := (div_lt_iff₀ hL.out).1 (Int.lt_floor_add_one (x / L)); linarith⟩
    have hfy : f y = 0 := hcl hy
    have hpow : |u.toContinuousMap L le_rfl (y : AddCircle L)| = 0 := by
      by_contra hne
      have hpos : 0 < f y := Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _
      linarith
    have hmk : (x : AddCircle L) = (y : AddCircle L) := by
      have hper : Function.Periodic (fun t : ℝ ↦ (t : AddCircle L)) L := fun t ↦ by simp
      rw [show x = y + (m : ℤ) • L by dsimp [y]; rw [zsmul_eq_mul]; ring]
      exact hper.zsmul m y
    rw [hmk]; exact abs_eq_zero.1 hpow
  apply PeriodicH.toContinuousMap_injective L le_rfl
  ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  simpa using hall x

/-- Constrained variational infimum `ν = inf { D(u) | u ∈ H¹_per([0, L]), ∫ |u|^{k+1} = 1 }`. -/
noncomputable def minEnergyValue (k : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ u : PeriodicH L 1, powerConstraintInt L k u = 1 ∧ energyFunctionalD L u = d}

/-- Explicit definition of `minEnergyValue`. -/
theorem minEnergyValue_def (k : ℝ) :
    minEnergyValue L k =
      sInf {d : ℝ | ∃ u : PeriodicH L 1,
        powerConstraintInt L k u = 1 ∧ energyFunctionalD L u = d} := by rfl

private lemma deriv_toLower {m₁ m₂ j : ℕ} (h : m₁ ≤ m₂) (hj : j ≤ m₁)
    (u : PeriodicH L m₂) :
    (PeriodicH.toLower L h u).deriv j = u.deriv j := by
  apply realL2ToCircleSobolev0_injective L; ext n
  rw [PeriodicH.deriv_of_le hj, PeriodicH.deriv_of_le (hj.trans h),
    coeff_realL2ToCircleSobolev0_periodicIterDeriv,
    coeff_realL2ToCircleSobolev0_periodicIterDeriv, PeriodicH.val_toLower]

private lemma deriv_toLower_ofContDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hper : Function.Periodic v L) :
    (PeriodicH.toLower L (by decide : 1 ≤ 2) (PeriodicH.ofContDiffTwo L hv hper)).deriv 1 =
      liftRealL2 L (by
        simpa [iteratedDeriv_one] using hv.continuous_iteratedDeriv 1 (by norm_num))
        (fun x ↦ by
          simpa [deriv_comp_add_const] using congrFun (congrArg _root_.deriv (funext hper)) x) := by
  rw [deriv_toLower L (by decide : 1 ≤ 2) le_rfl, PeriodicH.deriv_one_ofContDiffTwo]

private lemma toContinuousMap_ofContDiffTwo_toLower {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hper : Function.Periodic v L) (x : ℝ) :
    (PeriodicH.toLower L (by decide : 1 ≤ 2)
      (PeriodicH.ofContDiffTwo L hv hper)).toContinuousMap L le_rfl (x : AddCircle L) = v x := by
  rw [PeriodicH.toContinuousMap_toLower, PeriodicH.toContinuousMap_ofContDiffTwo]

private lemma energyFunctionalD_ofContDiffTwo {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hper : Function.Periodic v L) :
    energyFunctionalD L
      (PeriodicH.toLower L (by decide : 1 ≤ 2) (PeriodicH.ofContDiffTwo L hv hper)) =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (_root_.deriv v x ^ 2 + v x ^ 2) := by
  have hv' : Continuous (_root_.deriv v) := by
    simpa [iteratedDeriv_one] using hv.continuous_iteratedDeriv 1 (by norm_num)
  have hper' : Function.Periodic (_root_.deriv v) L := fun x ↦ by
    simpa [deriv_comp_add_const] using congrFun (congrArg _root_.deriv (funext hper)) x
  refine energyFunctionalD_eq_integral_of_lifts L _ hv.continuous hper hv' hper' ?_
    (deriv_toLower_ofContDiffTwo L hv hper)
  rw [PeriodicH.val_toLower, PeriodicH.val_ofContDiffTwo]

private lemma inner_liftRealL2_val {f : ℝ → ℝ} (hf : Continuous f)
    (hperf : Function.Periodic f L) (v : PeriodicH L 1) :
    ⟪liftRealL2 L hf hperf, v.val⟫_ℝ =
      ∫ x in (0 : ℝ)..L, f x * v.toContinuousMap L le_rfl (x : AddCircle L) := by
  rw [← PeriodicH.liftRealL2_toContinuousMap L le_rfl v]
  exact inner_liftRealL2 L hf hperf
    ((v.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L))
    (PeriodicH.periodic_toContinuousMap_coe L v le_rfl)

private lemma inner_val_val (u v : PeriodicH L 1) :
    ⟪u.val, v.val⟫_ℝ =
      ∫ x in (0 : ℝ)..L,
        u.toContinuousMap L le_rfl (x : AddCircle L) *
          v.toContinuousMap L le_rfl (x : AddCircle L) := by
  rw [← PeriodicH.liftRealL2_toContinuousMap L le_rfl u]
  exact inner_liftRealL2_val L
    ((u.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L))
    (PeriodicH.periodic_toContinuousMap_coe L u le_rfl) v

private lemma mulContL2_liftContinuous_val {Q : ℝ → ℝ} (hQ : Continuous Q)
    (hperQ : Function.Periodic Q L) (u : PeriodicH L 1) :
    mulContL2 L (liftContinuous L hQ hperQ) u.val =
      liftRealL2 L (hQ.mul ((u.toContinuousMap L le_rfl).continuous.comp
        (AddCircle.continuous_mk' L)))
        (fun x ↦ by
          change Q (x + L) * u.toContinuousMap L le_rfl ((x + L : ℝ) : AddCircle L) =
            Q x * u.toContinuousMap L le_rfl (x : AddCircle L)
          rw [hperQ x, AddCircle.coe_add, AddCircle.coe_period, add_zero]) := by
  rw [← PeriodicH.liftRealL2_toContinuousMap L le_rfl u, mulContL2_liftRealL2]
  congr 1
  ext x
  simp [liftContinuous_coe]

omit hL in
private lemma periodic_const_one : Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) L := fun _ ↦ rfl

private lemma inner_mulContL2_one (u v : PeriodicH L 1) :
    ⟪mulContL2 L (liftContinuous L continuous_const (periodic_const_one L)) u.val,
      v.val⟫_ℝ = ⟪u.val, v.val⟫_ℝ := by
  calc _ = ∫ x in (0 : ℝ)..L,
          ((1 : ℝ) * u.toContinuousMap L le_rfl (x : AddCircle L)) *
            v.toContinuousMap L le_rfl (x : AddCircle L) := by
        rw [mulContL2_liftContinuous_val L continuous_const (periodic_const_one L) u]
        exact inner_liftRealL2_val L _ _ v
    _ = ∫ x in (0 : ℝ)..L,
          u.toContinuousMap L le_rfl (x : AddCircle L) *
            v.toContinuousMap L le_rfl (x : AddCircle L) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
    _ = ⟪u.val, v.val⟫_ℝ := (inner_val_val L u v).symm

private noncomputable def constPeriodicH1 (c : ℝ) : PeriodicH L 1 :=
  c • PeriodicH.toLower L (by decide : 1 ≤ 2)
    (PeriodicH.ofContDiffTwo L (contDiff_const (c := (1 : ℝ))) (periodic_const_one L))

private lemma constPeriodicH1_toContinuousMap (c : ℝ) (x : AddCircle L) :
    (constPeriodicH1 L c).toContinuousMap L le_rfl x = c := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  dsimp only [constPeriodicH1]
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, toContinuousMap_ofContDiffTwo_toLower,
    mul_one]

private lemma constPeriodicH1_energy (c : ℝ) :
    energyFunctionalD L (constPeriodicH1 L c) = (1 / 2 : ℝ) * L * c ^ 2 := by
  dsimp only [constPeriodicH1]
  rw [energyFunctionalD_smul, energyFunctionalD_ofContDiffTwo L (contDiff_const (c := (1 : ℝ)))
    (periodic_const_one L)]
  simp only [deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
    zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  ring

private lemma constPeriodicH1_constraint (k c : ℝ) :
    powerConstraintInt L k (constPeriodicH1 L c) = L * |c| ^ (k + 1) := by
  rw [powerConstraintInt_eq_intervalIntegral]
  simp only [constPeriodicH1_toContinuousMap, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]

end VariationalSetup
/-! ### 2. Forward Variational Theorem (Lemma 3.6) -/

section ForwardVariational
variable (L : ℝ) [hL : Fact (0 < L)]
private lemma minEnergySet_nonempty {k : ℝ} (hk : k ≠ -1) :
    {d : ℝ | ∃ u : PeriodicH L 1,
      powerConstraintInt L k u = 1 ∧ energyFunctionalD L u = d}.Nonempty := by
  let c : ℝ := L ^ (-(1 / (k + 1)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hL.out _
  refine ⟨energyFunctionalD L (constPeriodicH1 L c), constPeriodicH1 L c, ?_, rfl⟩
  have hk1 : k + 1 ≠ 0 := fun h ↦ hk (by linarith)
  rw [constPeriodicH1_constraint, abs_of_pos hc_pos, ← Real.rpow_mul hL.out.le,
    show -(1 / (k + 1)) * (k + 1) = -1 by field_simp, Real.rpow_neg_one,
    mul_inv_cancel₀ hL.out.ne']

private lemma minEnergySet_bddBelow (k : ℝ) :
    BddBelow {d : ℝ | ∃ u : PeriodicH L 1,
      powerConstraintInt L k u = 1 ∧ energyFunctionalD L u = d} :=
  ⟨0, by rintro d ⟨u, _, rfl⟩; exact energyFunctionalD_nonneg L u⟩

/-- Uniform positive lower bound on `energyFunctionalD L u` when `powerConstraintInt L k u = 1`
(`1 < k`). -/
private lemma energyFunctionalD_lower_bound {k : ℝ} (hk : 1 < k) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ u : PeriodicH L 1, powerConstraintInt L k u = 1 →
      c₀ ≤ energyFunctionalD L u := by
  let M : ℝ := ‖PeriodicH.toContinuousMap L (le_rfl : 1 ≤ 1)‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hM_pos : 0 < M := by
    by_contra hle
    have hM0 : M = 0 := le_antisymm (not_lt.1 hle) hM_nonneg
    have h1 : |(constPeriodicH1 L 1).toContinuousMap L le_rfl (0 : AddCircle L)| ≤
        M * ‖constPeriodicH1 L 1‖ :=
      ((constPeriodicH1 L 1).toContinuousMap L le_rfl).norm_coe_le_norm 0 |>.trans
        (ContinuousLinearMap.le_opNorm _ _)
    rw [constPeriodicH1_toContinuousMap, hM0, zero_mul] at h1
    linarith [abs_pos.2 (one_ne_zero : (1 : ℝ) ≠ 0)]
  let r : ℝ := (1 / L) ^ (1 / (k + 1)) / M
  have hr_pos : 0 < r := div_pos (Real.rpow_pos_of_pos (one_div_pos.2 hL.out) _) hM_pos
  refine ⟨(1 / 2 : ℝ) * r ^ 2, by positivity, fun u hu ↦ ?_⟩
  have hle : 1 ≤ L * (M * ‖u‖) ^ (k + 1) := by
    calc (1 : ℝ) = powerConstraintInt L k u := hu.symm
      _ = ∫ x in (0 : ℝ)..L, |u.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1) :=
            powerConstraintInt_eq_intervalIntegral L k u
      _ ≤ ∫ _x in (0 : ℝ)..L, (M * ‖u‖) ^ (k + 1) := by
            refine intervalIntegral.integral_mono_on hL.out.le ?_
              intervalIntegrable_const fun x _ ↦ ?_
            · refine (Continuous.rpow_const ?_ fun _ ↦ Or.inr (by linarith)).intervalIntegrable
                0 L
              exact continuous_abs.comp ((u.toContinuousMap L le_rfl).continuous.comp
                (AddCircle.continuous_mk' L))
            · have hpt : |u.toContinuousMap L le_rfl (x : AddCircle L)| ≤ M * ‖u‖ :=
                (u.toContinuousMap L le_rfl).norm_coe_le_norm (x : AddCircle L) |>.trans
                  (ContinuousLinearMap.le_opNorm _ _)
              exact Real.rpow_le_rpow (abs_nonneg _) hpt (by linarith)
      _ = L * (M * ‖u‖) ^ (k + 1) := by simp
  have hpow : 1 / L ≤ (M * ‖u‖) ^ (k + 1) := (div_le_iff₀' hL.out).2 hle
  have hr_le : r ≤ ‖u‖ := by
    have hk1 : 0 < k + 1 := by linarith
    have hbase := Real.rpow_le_rpow (one_div_nonneg.2 hL.out.le) hpow (one_div_nonneg.2 hk1.le)
    rw [← Real.rpow_mul (mul_nonneg hM_nonneg (norm_nonneg u)),
      mul_one_div_cancel hk1.ne', Real.rpow_one] at hbase
    exact (div_le_iff₀' hM_pos).2 hbase
  rw [energyFunctionalD_eq_norm_sq]
  nlinarith [pow_le_pow_left₀ hr_pos.le hr_le 2]

/-- The constrained minimum energy `minEnergyValue L k` is strictly positive for `1 < k`. -/
theorem minEnergyValue_pos {k : ℝ} (hk : 1 < k) : 0 < minEnergyValue L k := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := energyFunctionalD_lower_bound L hk
  have hle : c₀ ≤ minEnergyValue L k := by
    rw [minEnergyValue_def]
    refine le_csInf (minEnergySet_nonempty L (by linarith)) ?_
    rintro d ⟨u, hu, rfl⟩
    exact hc₀_le u hu
  exact hc₀_pos.trans_le hle

/-- Every normalized `u : PeriodicH L 1` satisfies `minEnergyValue L k ≤ energyFunctionalD L u`. -/
theorem minEnergyValue_le {k : ℝ} {u : PeriodicH L 1} (hu : powerConstraintInt L k u = 1) :
    minEnergyValue L k ≤ energyFunctionalD L u := by
  rw [minEnergyValue_def]
  exact csInf_le (minEnergySet_bddBelow L k) ⟨u, hu, rfl⟩

/-- Scale-invariant variational inequality for arbitrary nonzero `u : PeriodicH L 1`:
`minEnergyValue L k * (powerConstraintInt L k u) ^ (2 / (k + 1)) ≤ energyFunctionalD L u`. -/
theorem minEnergyValue_mul_powerConstraintInt_le {k : ℝ} (hk : 1 < k) {u : PeriodicH L 1}
    (hu : u ≠ 0) :
    minEnergyValue L k * (powerConstraintInt L k u) ^ (2 / (k + 1)) ≤ energyFunctionalD L u := by
  set I := powerConstraintInt L k u
  have hI_pos : 0 < I := powerConstraintInt_pos_of_ne_zero L hk hu
  have hk1 : k + 1 ≠ 0 := by linarith
  let c : ℝ := I ^ (-(1 / (k + 1)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hI_pos _
  have hnorm : powerConstraintInt L k (c • u) = 1 := by
    rw [powerConstraintInt_smul, abs_of_pos hc_pos]
    dsimp only [c]
    rw [← Real.rpow_mul hI_pos.le, show -(1 / (k + 1)) * (k + 1) = -1 by field_simp,
      Real.rpow_neg_one, inv_mul_cancel₀ hI_pos.ne']
  have hle := minEnergyValue_le L hnorm
  rw [energyFunctionalD_smul] at hle
  have hcsq : c ^ 2 = (I ^ (2 / (k + 1)))⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_natCast (I ^ (-(1 / (k + 1)))) 2, ← Real.rpow_mul hI_pos.le,
      show -(1 / (k + 1)) * ((2 : ℕ) : ℝ) = -(2 / (k + 1)) by push_cast; ring,
      Real.rpow_neg hI_pos.le]
  rw [hcsq, mul_comm] at hle
  have hIp_pos : 0 < I ^ (2 / (k + 1)) := Real.rpow_pos_of_pos hI_pos _
  exact (le_mul_inv_iff₀ hIp_pos).1 hle

/-- **Existence of constrained minimizer**: for `L > 0` and `k > 1`, there exists
`u₀ : PeriodicH L 1` attaining `powerConstraintInt L k u₀ = 1` and
`energyFunctionalD L u₀ = minEnergyValue L k`. -/
theorem exists_minEnergyValue_minimizer {k : ℝ} (hk : 1 < k) :
    ∃ u₀ : PeriodicH L 1,
      powerConstraintInt L k u₀ = 1 ∧ energyFunctionalD L u₀ = minEnergyValue L k := by
  obtain ⟨d, _, hd_lim, hd_mem⟩ := exists_seq_tendsto_sInf (minEnergySet_nonempty L (by linarith))
    (minEnergySet_bddBelow L k)
  change ∀ n : ℕ, ∃ u : PeriodicH L 1,
    powerConstraintInt L k u = 1 ∧ energyFunctionalD L u = d n at hd_mem
  choose u hu_int hu_en using hd_mem
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖u n‖ ≤ C := by
    obtain ⟨C₀, hC₀⟩ := (hd_lim.cauchySeq.isBounded_range).exists_norm_le
    refine ⟨Real.sqrt (2 * C₀), fun n ↦ ?_⟩
    have hd_le : d n ≤ C₀ := by
      have h0 : 0 ≤ d n := hu_en n ▸ energyFunctionalD_nonneg L (u n)
      simpa [Real.norm_of_nonneg h0] using hC₀ (d n) ⟨n, rfl⟩
    rw [← hu_en n, energyFunctionalD_eq_norm_sq] at hd_le
    exact Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨φ, u₀, hφ, _, hunif, _, hliminf⟩ :=
    PeriodicH.exists_subseq_weak_and_uniform_tendsto L u hbdd
  have hpow_lim : Tendsto (fun n ↦ powerConstraintInt L k (u (φ n))) atTop
      (𝓝 (powerConstraintInt L k u₀)) := by
    have heval : ∀ x : AddCircle L,
        Tendsto (fun n ↦ |(u (φ n)).toContinuousMap L le_rfl x| ^ (k + 1)) atTop
          (𝓝 (|u₀.toContinuousMap L le_rfl x| ^ (k + 1))) := fun x ↦ by
      have hx := (ContinuousMap.evalCLM ℝ x).continuous.continuousAt.tendsto.comp hunif
      exact (Continuous.rpow_const continuous_abs fun _ ↦
        Or.inr (by linarith)).continuousAt.tendsto.comp hx
    obtain ⟨B, hB⟩ := (hunif.norm.cauchySeq.isBounded_range).exists_norm_le
    simp_rw [powerConstraintInt_apply]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ (k + 1))
      (fun n ↦ ((Continuous.rpow_const (continuous_abs.comp
        ((u (φ n)).toContinuousMap L le_rfl).continuous) fun _ ↦
          Or.inr (by linarith)).aestronglyMeasurable))
      (integrable_const _) (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall heval)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hxB : |(u (φ n)).toContinuousMap L le_rfl x| ≤ B := by
      have hn : ‖(u (φ n)).toContinuousMap L le_rfl‖ ≤ B := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using
          hB ‖(u (φ n)).toContinuousMap L le_rfl‖ ⟨n, rfl⟩
      exact ((u (φ n)).toContinuousMap L le_rfl).norm_coe_le_norm x |>.trans hn
    exact Real.rpow_le_rpow (abs_nonneg _) hxB (by linarith)
  have hu₀_int : powerConstraintInt L k u₀ = 1 :=
    tendsto_nhds_unique hpow_lim (by simp only [hu_int]; exact tendsto_const_nhds)
  have hnorm_lim :
      Tendsto (fun n ↦ ‖u (φ n)‖) atTop (𝓝 (Real.sqrt (2 * minEnergyValue L k))) := by
    have hsq : Tendsto (fun n ↦ ‖u (φ n)‖ ^ 2) atTop (𝓝 (2 * minEnergyValue L k)) := by
      have hsub := (hd_lim.comp hφ.tendsto_atTop).const_mul 2
      refine hsub.congr fun n ↦ ?_
      simp only [Function.comp_apply, ← hu_en (φ n), energyFunctionalD_eq_norm_sq]; ring
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have hle_norm : ‖u₀‖ ≤ Real.sqrt (2 * minEnergyValue L k) :=
    hliminf.trans_eq hnorm_lim.liminf_eq
  refine ⟨u₀, hu₀_int, le_antisymm ?_ (minEnergyValue_le L hu₀_int)⟩
  have hsq_le : ‖u₀‖ ^ 2 ≤ 2 * minEnergyValue L k := by
    calc ‖u₀‖ ^ 2 ≤ (Real.sqrt (2 * minEnergyValue L k)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
      _ = 2 * minEnergyValue L k := Real.sq_sqrt (by linarith [minEnergyValue_pos L hk])
  rw [energyFunctionalD_eq_norm_sq]; linarith

private noncomputable def fourierModeSingle (n : ℤ) (z : ℂ) : TauCeti.CircleSobolev 0 ℂ :=
  TauCeti.CircleSobolev.single n z + TauCeti.CircleSobolev.single (-n) (starRingEnd ℂ z)

private lemma fourierModeSingle_conj (n : ℤ) (z : ℂ) (m : ℤ) :
    (fourierModeSingle n z).coeff (-m) = starRingEnd ℂ ((fourierModeSingle n z).coeff m) := by
  simp only [fourierModeSingle, TauCeti.CircleSobolev.coeff_add, Pi.add_apply,
    TauCeti.CircleSobolev.coeff_single, Pi.single_apply,
    show (-m = n) ↔ (m = -n) from neg_eq_iff_eq_neg, neg_inj,
    map_add, apply_ite (starRingEnd ℂ), map_zero, starRingEnd_self_apply]
  rw [add_comm]

private noncomputable def fourierModeTest (n : ℤ) (z : ℂ) : PeriodicH L 1 :=
  ⟨circleSobolev0ToRealL2 L (fourierModeSingle n z), by
    rw [memPeriodicH_iff, realL2ToCircleSobolev0_circleSobolev0ToRealL2 L
      (fourierModeSingle_conj n z)]
    refine summable_of_ne_finset_zero (s := {n, -n}) fun m hm ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [fourierModeSingle, hm.1, hm.2]⟩

private lemma fourierModeTest_coeff (n : ℤ) (z : ℂ) (m : ℤ) :
    (realL2ToCircleSobolev0 L (fourierModeTest L n z).val).coeff m =
      (fourierModeSingle n z).coeff m := by
  dsimp only [fourierModeTest]
  rw [realL2ToCircleSobolev0_circleSobolev0ToRealL2 L (fourierModeSingle_conj n z)]

private lemma hill_weak_deriv_eq_imp_contDiff_two (u : PeriodicH L 1) {Q f : ℝ → ℝ}
    (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hf : Continuous f) (hperf : Function.Periodic f L)
    (hweak : ∀ w : PeriodicH L 1,
      ⟪u.deriv 1, w.deriv 1⟫_ℝ +
        ⟪mulContL2 L (liftContinuous L hQ hperQ) u.val, w.val⟫_ℝ =
        ⟪liftRealL2 L hf hperf, w.val⟫_ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ u.toContinuousMap L le_rfl (x : AddCircle L)) ∧
      Function.Periodic (fun x : ℝ ↦ u.toContinuousMap L le_rfl (x : AddCircle L)) L ∧
      ∀ x : ℝ, -iteratedDeriv 2
        (fun y : ℝ ↦ u.toContinuousMap L le_rfl (y : AddCircle L)) x +
        Q x * u.toContinuousMap L le_rfl (x : AddCircle L) = f x := by
  let g : Lp ℝ 2 (volume : Measure (AddCircle L)) :=
    liftRealL2 L hf hperf - mulContL2 L (liftContinuous L hQ hperQ) u.val
  have hweak_g : ∀ w : PeriodicH L 1, ⟪u.deriv 1, w.deriv 1⟫_ℝ = ⟪g, w.val⟫_ℝ := fun w ↦ by
    dsimp only [g]; rw [inner_sub_left]; linarith [hweak w]
  let a := realL2ToCircleSobolev0 L u.val
  let b := realL2ToCircleSobolev0 L g
  have hcoeff_eq : ∀ n : ℤ,
      (((2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) * a.coeff n = b.coeff n := by
    have htest : ∀ n : ℤ, ∀ z : ℂ,
        L * (∑ m ∈ ({n, -n} : Finset ℤ),
          (((2 * Real.pi * (m : ℝ) / L) ^ 2 : ℝ) : ℂ) *
            ⟪a.coeff m, (realL2ToCircleSobolev0 L (fourierModeTest L n z).val).coeff m⟫_ℂ).re =
        L * (∑ m ∈ ({n, -n} : Finset ℤ),
          ⟪b.coeff m, (realL2ToCircleSobolev0 L (fourierModeTest L n z).val).coeff m⟫_ℂ).re := by
      intro n z
      let w := fourierModeTest L n z
      have hw := hweak_g w
      rw [inner_eq_mul_re_inner_realL2ToCircleSobolev0 L,
        inner_eq_mul_re_inner_realL2ToCircleSobolev0 L,
        TauCeti.CircleSobolev.inner_eq_tsum, TauCeti.CircleSobolev.inner_eq_tsum] at hw
      have hsupp1 : ∀ m : ℤ, m ∉ ({n, -n} : Finset ℤ) →
          (TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) m : ℂ) *
            ⟪(realL2ToCircleSobolev0 L (u.deriv 1)).coeff m,
              (realL2ToCircleSobolev0 L (w.deriv 1)).coeff m⟫_ℂ = 0 := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [PeriodicH.deriv_of_le le_rfl, PeriodicH.deriv_of_le le_rfl,
          coeff_realL2ToCircleSobolev0_periodicIterDeriv,
          coeff_realL2ToCircleSobolev0_periodicIterDeriv, fourierModeTest_coeff]
        simp [fourierModeSingle, hm.1, hm.2]
      have hsupp2 : ∀ m : ℤ, m ∉ ({n, -n} : Finset ℤ) →
          (TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) m : ℂ) *
            ⟪b.coeff m, (realL2ToCircleSobolev0 L w.val).coeff m⟫_ℂ = 0 := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [fourierModeTest_coeff]
        simp [fourierModeSingle, hm.1, hm.2]
      rw [tsum_eq_sum hsupp1, tsum_eq_sum hsupp2] at hw
      have hterm1 : ∀ m ∈ ({n, -n} : Finset ℤ),
          (TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) m : ℂ) *
            ⟪(realL2ToCircleSobolev0 L (u.deriv 1)).coeff m,
              (realL2ToCircleSobolev0 L (w.deriv 1)).coeff m⟫_ℂ =
          (((2 * Real.pi * (m : ℝ) / L) ^ 2 : ℝ) : ℂ) *
            ⟪a.coeff m, (realL2ToCircleSobolev0 L w.val).coeff m⟫_ℂ := fun m _ ↦ by
        rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
          PeriodicH.deriv_of_le le_rfl, PeriodicH.deriv_of_le le_rfl,
          coeff_realL2ToCircleSobolev0_periodicIterDeriv,
          coeff_realL2ToCircleSobolev0_periodicIterDeriv, pow_one, RCLike.inner_apply,
          RCLike.inner_apply]
        have h2 : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := map_ofNat _ 2
        have hpi : starRingEnd ℂ (Real.pi : ℂ) = (Real.pi : ℂ) := Complex.conj_ofReal _
        have hL' : starRingEnd ℂ (L : ℂ) = (L : ℂ) := Complex.conj_ofReal _
        have hm' : starRingEnd ℂ (m : ℂ) = (m : ℂ) := map_intCast _ m
        simp only [map_div₀, map_mul, h2, hpi, hL', hm', Complex.conj_I]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc (2 * ↑Real.pi * Complex.I * ↑m / ↑L * (realL2ToCircleSobolev0 L w.val).coeff m) *
              (2 * ↑Real.pi * -Complex.I * ↑m / ↑L * starRingEnd ℂ (a.coeff m))
            = -(4 * ↑Real.pi ^ 2 * (Complex.I * Complex.I) * (m : ℂ) ^ 2 / ↑L ^ 2) *
                ((realL2ToCircleSobolev0 L w.val).coeff m * starRingEnd ℂ (a.coeff m)) := by ring
          _ = ((2 * ↑Real.pi * (m : ℂ) / ↑L) ^ 2) *
                ((realL2ToCircleSobolev0 L w.val).coeff m * starRingEnd ℂ (a.coeff m)) := by
              rw [hI2]; ring
          _ = (((2 * Real.pi * (m : ℝ) / L) ^ 2 : ℝ) : ℂ) *
                ((realL2ToCircleSobolev0 L w.val).coeff m * starRingEnd ℂ (a.coeff m)) := by
              push_cast; rfl
      have hterm2 : ∀ m ∈ ({n, -n} : Finset ℤ),
          (TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) m : ℂ) *
            ⟪b.coeff m, (realL2ToCircleSobolev0 L w.val).coeff m⟫_ℂ =
          ⟪b.coeff m, (realL2ToCircleSobolev0 L w.val).coeff m⟫_ℂ := fun m _ ↦ by
        rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul]
      rw [Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2] at hw
      exact hw
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 := htest 0 1
      simp only [Int.cast_zero, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Complex.ofReal_zero, neg_zero, Finset.pair_eq_singleton,
        Finset.sum_singleton] at h0
      have hw0 : (realL2ToCircleSobolev0 L (fourierModeTest L 0 1).val).coeff 0 = 2 := by
        rw [fourierModeTest_coeff]
        simp only [fourierModeSingle, TauCeti.CircleSobolev.coeff_add, Pi.add_apply,
          TauCeti.CircleSobolev.coeff_single, neg_zero, map_one, Pi.single_eq_same]
        norm_num
      rw [hw0, RCLike.inner_apply] at h0
      have hre : (b.coeff 0).re = 0 := by
        have h0' : L * (2 * (b.coeff 0).re) = 0 := by
          simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im] using h0.symm
        nlinarith [hL.out]
      have hconj : b.coeff (-0) = starRingEnd ℂ (b.coeff 0) :=
        coeff_realL2ToCircleSobolev0_neg L g 0
      rw [neg_zero] at hconj
      have him : (b.coeff 0).im = 0 := by
        have h := congrArg Complex.im hconj
        simp only [Complex.conj_im] at h; linarith
      rw [Complex.ext_iff]; simp [hre, him]
    · have hne : n ≠ -n := by omega
      have hpair_re := htest n 1
      have hpair_im := htest n Complex.I
      have hre_eq : ((2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) * (a.coeff n).re = (b.coeff n).re := by
        rw [Finset.sum_pair hne, Finset.sum_pair hne] at hpair_re
        have hwn : (realL2ToCircleSobolev0 L (fourierModeTest L n 1).val).coeff n = 1 := by
          rw [fourierModeTest_coeff]; simp [fourierModeSingle, hne]
        have hwn' : (realL2ToCircleSobolev0 L (fourierModeTest L n 1).val).coeff (-n) = 1 := by
          rw [fourierModeTest_coeff]; simp [fourierModeSingle, hne.symm]
        rw [hwn, hwn'] at hpair_re
        have ha_neg : a.coeff (-n) = starRingEnd ℂ (a.coeff n) :=
          coeff_realL2ToCircleSobolev0_neg L u.val n
        have hb_neg : b.coeff (-n) = starRingEnd ℂ (b.coeff n) :=
          coeff_realL2ToCircleSobolev0_neg L g n
        rw [ha_neg, hb_neg] at hpair_re
        simp only [Int.cast_neg, mul_neg, RCLike.inner_apply, one_mul, starRingEnd_self_apply,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im, zero_mul, sub_zero, neg_div, neg_sq] at hpair_re
        nlinarith [hL.out]
      have him_eq : ((2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) * (a.coeff n).im = (b.coeff n).im := by
        rw [Finset.sum_pair hne, Finset.sum_pair hne] at hpair_im
        have hwn : (realL2ToCircleSobolev0 L (fourierModeTest L n Complex.I).val).coeff n =
            Complex.I := by
          rw [fourierModeTest_coeff]; simp [fourierModeSingle, hne]
        have hwn' : (realL2ToCircleSobolev0 L (fourierModeTest L n Complex.I).val).coeff (-n) =
            -Complex.I := by
          rw [fourierModeTest_coeff]; simp [fourierModeSingle, hne.symm]
        rw [hwn, hwn'] at hpair_im
        have ha_neg : a.coeff (-n) = starRingEnd ℂ (a.coeff n) :=
          coeff_realL2ToCircleSobolev0_neg L u.val n
        have hb_neg : b.coeff (-n) = starRingEnd ℂ (b.coeff n) :=
          coeff_realL2ToCircleSobolev0_neg L g n
        rw [ha_neg, hb_neg] at hpair_im
        simp only [Int.cast_neg, mul_neg, RCLike.inner_apply, starRingEnd_self_apply,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
          mul_neg, zero_mul, sub_zero, neg_neg, zero_sub, neg_div, neg_sq] at hpair_im
        nlinarith [hL.out]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact hre_eq
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact him_eq
  have hu₂_mem : MemPeriodicH L 2 u.val := by
    rw [memPeriodicH_iff]
    convert (TauCeti.CircleSobolev.hasSum_norm_sq b).summable using 1
    ext n
    rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul, ← hcoeff_eq n, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  let u₂ : PeriodicH L 2 := ⟨u.val, hu₂_mem⟩
  have heq₂ : -(u₂.deriv 2) + mulContL2 L (liftContinuous L hQ hperQ) u₂.val =
      liftRealL2 L hf hperf := by
    have hsub : -(u₂.deriv 2) = g := by
      apply realL2ToCircleSobolev0_injective L; ext n
      rw [map_neg, TauCeti.CircleSobolev.coeff_neg, Pi.neg_apply, PeriodicH.deriv_of_le le_rfl,
        coeff_realL2ToCircleSobolev0_periodicIterDeriv]
      change -((2 * Real.pi * Complex.I * n / L) ^ 2 * a.coeff n) = b.coeff n
      rw [← hcoeff_eq n]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc -((2 * ↑Real.pi * Complex.I * ↑n / ↑L) ^ 2 * a.coeff n)
          = -(4 * ↑Real.pi ^ 2 * (Complex.I ^ 2) * (n : ℂ) ^ 2 / ↑L ^ 2) * a.coeff n := by ring
        _ = (((2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) * a.coeff n := by
            rw [hI2]; push_cast; ring
    rw [hsub]; dsimp only [g, u₂]; abel
  have hreg := PeriodicH.contDiff_two_of_hill_eq L hQ hperQ hf hperf u₂ heq₂
  have hlow : PeriodicH.toLower L (by decide : 1 ≤ 2) u₂ = u :=
    PeriodicH.val_injective (PeriodicH.val_toLower L (by decide : 1 ≤ 2) u₂)
  have hpt : ∀ x : ℝ, u₂.toContinuousMap L (by decide) (x : AddCircle L) =
      u.toContinuousMap L le_rfl (x : AddCircle L) := fun x ↦ by
    rw [← PeriodicH.toContinuousMap_toLower L (by decide : 1 ≤ 2) le_rfl u₂, hlow]
  simpa only [hpt] using hreg

omit hL in
private lemma exists_lt_of_second_deriv_neg {δ : ℝ} (hδ : 0 < δ) {f f' : ℝ → ℝ} {d : ℝ}
    (hf : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt f (f' t) t) (hf'0 : f' 0 = 0)
    (hf' : HasDerivAt f' d 0) (hd : d < 0) :
    ∃ t ∈ Set.Ioo 0 δ, f t < f 0 := by
  have hlim : Tendsto (fun t ↦ t⁻¹ • (f' t - f' 0)) (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add] using (hasDerivAt_iff_tendsto_slope_zero.1 hf').mono_left
      (nhdsWithin_mono 0 fun _ (h : _ ∈ Set.Ioi 0) ↦ ne_of_gt h)
  have hev : ∀ᶠ t in 𝓝[>] 0, t⁻¹ • (f' t - f' 0) < 0 :=
    hlim.eventually (Iio_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let t₀ := min (δ / 2) (ε / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ) (half_pos hε_pos)
  have ht₀_lt_δ : t₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht₀_lt_ε : t₀ < ε := (min_le_right _ _).trans_lt (half_lt_self hε_pos)
  have hcont : ContinuousOn f (Set.Icc 0 t₀) := fun t ht ↦
    (hf t ⟨by linarith [ht.1], ht.2.trans_lt ht₀_lt_δ⟩).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt f (f' t) t := fun t ht ↦
    hf t ⟨by linarith [ht.1], ht.2.trans ht₀_lt_δ⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht₀_pos hcont hderiv
  have hneg : ξ⁻¹ • (f' ξ - f' 0) < 0 :=
    hε (by rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; exact hξ.2.trans ht₀_lt_ε) hξ.1
  rw [hf'0, sub_zero, smul_eq_mul] at hneg
  have hf'ξ : f' ξ < 0 := by
    by_contra hge; exact not_lt.2 (mul_nonneg (inv_nonneg.2 hξ.1.le) (not_lt.1 hge)) hneg
  rw [hslope] at hf'ξ
  refine ⟨t₀, ⟨ht₀_pos, ht₀_lt_δ⟩, ?_⟩
  have hsub : f t₀ - f 0 < 0 := by
    rcases div_neg_iff.1 hf'ξ with h | h
    · linarith [h.2, sub_pos.2 ht₀_pos]
    · exact h.1
  linarith

omit hL in
private lemma second_deriv_nonneg_of_localMin {δ : ℝ} (hδ : 0 < δ) {f f' : ℝ → ℝ} {d : ℝ}
    (hmin : ∀ t ∈ Set.Ioo (-δ) δ, f 0 ≤ f t)
    (hf : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' d 0) : 0 ≤ d := by
  have hf'0 : f' 0 = 0 :=
    (IsLocalMin.hasDerivAt_eq_zero (Eventually.mono (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
      fun _ ht ↦ hmin _ ht) (hf 0 ⟨neg_lt_zero.2 hδ, hδ⟩))
  by_contra hd
  obtain ⟨t, ht, hft⟩ := exists_lt_of_second_deriv_neg hδ hf hf'0 hf' (not_le.1 hd)
  exact not_lt.2 (hmin t ⟨by linarith [ht.1], ht.2⟩) hft

omit hL in
private lemma hasDerivAt_intervalIntegral_of_continuous {a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀)
    {δ : ℝ} (_hδ : 0 < δ) {F F' : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a₀ b₀))
    (hF' : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a₀ b₀))
    (hderiv : ∀ t ∈ Set.Ioo (-δ) δ, ∀ x ∈ Set.Icc a₀ b₀, HasDerivAt (fun s ↦ F s x) (F' t x) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (-δ) δ) :
    HasDerivAt (fun s ↦ ∫ x in a₀..b₀, F s x) (∫ x in a₀..b₀, F' t₀ x) t₀ := by
  let r : ℝ := min (t₀ + δ) (δ - t₀) / 2
  have hr_pos : 0 < r := half_pos (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
  have hr1 : r ≤ (t₀ + δ) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hr2 : r ≤ (δ - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let a := t₀ - r
  let b := t₀ + r
  have hsub : Set.Icc a b ⊆ Set.Ioo (-δ) δ := fun t ht ↦
    ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
  have hK : IsCompact (Set.Icc a b ×ˢ Set.Icc a₀ b₀) := isCompact_Icc.prod isCompact_Icc
  have hF'_norm : ContinuousOn (fun p : ℝ × ℝ ↦ ‖F' p.1 p.2‖)
      (Set.Icc a b ×ˢ Set.Icc a₀ b₀) :=
    continuous_norm.comp_continuousOn (hF'.mono (Set.prod_mono hsub Subset.rfl))
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hF'_norm).bddAbove
  have hmeas :
      ∀ t ∈ Set.Ioo (-δ) δ, AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc a₀ b₀)) :=
    fun t ht ↦ by
      have hct : ContinuousOn (F t) (Set.Icc a₀ b₀) :=
        hF.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
          (fun x hx ↦ ⟨ht, hx⟩)
      rw [uIoc_of_le hab₀]
      exact (hct.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Set.uIoc a₀ b₀)) := by
    have hct : ContinuousOn (F' t₀) (Set.Icc a₀ b₀) :=
      hF'.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        (fun x hx ↦ ⟨ht₀, hx⟩)
    rw [uIoc_of_le hab₀]
    exact (hct.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F t₀) volume a₀ b₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab₀).2
      ((hF.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        (fun x hx ↦ ⟨ht₀, hx⟩)).integrableOn_Icc)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo a b)
    (Ioo_mem_nhds (by linarith) (by linarith)) ?_ hF_int hF'_meas ?_
    (intervalIntegrable_const (c := B)) ?_).2
  · exact Eventually.mono (Ioo_mem_nhds ht₀.1 ht₀.2) hmeas
  · refine Filter.Eventually.of_forall fun x hx t ht ↦ ?_
    rw [uIoc_of_le hab₀] at hx
    exact hB ⟨(t, x), ⟨Ioo_subset_Icc_self ht, Ioc_subset_Icc_self hx⟩, rfl⟩
  · refine Filter.Eventually.of_forall fun x hx t ht ↦ ?_
    rw [uIoc_of_le hab₀] at hx
    exact hderiv t (hsub (Ioo_subset_Icc_self ht)) x (Ioc_subset_Icc_self hx)

private lemma innerSL_periodicH_eq (u v : PeriodicH L 1) :
    innerSL ℝ u v = ⟪u.val, v.val⟫_ℝ + ⟪u.deriv 1, v.deriv 1⟫_ℝ := by
  rw [innerSL_apply_apply]
  have h1 := norm_add_sq_real u v
  have h2 : ‖u + v‖ ^ 2 = (‖u.val‖ ^ 2 + 2 * ⟪u.val, v.val⟫_ℝ + ‖v.val‖ ^ 2) +
      (‖u.deriv 1‖ ^ 2 + 2 * ⟪u.deriv 1, v.deriv 1⟫_ℝ + ‖v.deriv 1‖ ^ 2) := by
    rw [PeriodicH.norm_sq_eq (u + v)]
    simp only [Finset.Icc_self, Finset.sum_singleton, PeriodicH.val_add, PeriodicH.deriv_add,
      norm_add_sq_real]
  rw [PeriodicH.norm_sq_eq u, PeriodicH.norm_sq_eq v] at h1
  simp only [Finset.Icc_self, Finset.sum_singleton] at h1
  linarith

private lemma hasStrictFDerivAt_energyFunctionalD (u₀ : PeriodicH L 1) :
    HasStrictFDerivAt (energyFunctionalD L) (innerSL ℝ u₀) u₀ := by
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun p hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hp1 : ‖p.1 - u₀‖ < ε := by rw [← dist_eq_norm]; exact hp.1
  have hp2 : ‖p.2 - u₀‖ < ε := by rw [← dist_eq_norm]; exact hp.2
  rw [energyFunctionalD_eq_norm_sq, energyFunctionalD_eq_norm_sq]
  have hid : (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - (1 / 2 : ℝ) * ‖p.2‖ ^ 2 - innerSL ℝ u₀ (p.1 - p.2) =
      (1 / 2 : ℝ) * innerSL ℝ ((p.1 - u₀) + (p.2 - u₀)) (p.1 - p.2) := by
    rw [innerSL_periodicH_eq, innerSL_periodicH_eq,
      PeriodicH.norm_sq_eq p.1, PeriodicH.norm_sq_eq p.2]
    simp only [Finset.Icc_self, Finset.sum_singleton, ← real_inner_self_eq_norm_sq,
      PeriodicH.val_add, PeriodicH.val_sub, PeriodicH.deriv_add, PeriodicH.deriv_sub,
      inner_add_left, inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  rw [hid, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    innerSL_apply_apply]
  calc (1 / 2 : ℝ) * |@inner ℝ (PeriodicH L 1) InnerProductSpace.toInner
          ((p.1 - u₀) + (p.2 - u₀)) (p.1 - p.2)|
      ≤ (1 / 2 : ℝ) * (‖(p.1 - u₀) + (p.2 - u₀)‖ * ‖p.1 - p.2‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ (1 / 2 : ℝ) * ((‖p.1 - u₀‖ + ‖p.2 - u₀‖) * ‖p.1 - p.2‖) := by
          gcongr; exact norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ((ε + ε) * ‖p.1 - p.2‖) := by gcongr
    _ = ε * ‖p.1 - p.2‖ := by ring

private noncomputable def powerConstraintFDeriv {k : ℝ} (hk : 1 < k) (u₀ : PeriodicH L 1) :
    StrongDual ℝ (PeriodicH L 1) :=
  let g₀ : AddCircle L → ℝ := fun x ↦ u₀.toContinuousMap L le_rfl x
  let M : ℝ := ‖PeriodicH.toContinuousMap L (le_rfl : 1 ≤ 1)‖
  let C : ℝ := L * ((k + 1) * ‖u₀.toContinuousMap L le_rfl‖ ^ k * M)
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x : AddCircle L, (k + 1) * signedPow k (g₀ x) *
        v.toContinuousMap L le_rfl x
      map_add' := fun v₁ v₂ ↦ by
        simp only [map_add, ContinuousMap.add_apply, mul_add]
        refine integral_add ?_ ?_
        · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
          exact ((continuous_const.mul ((continuous_signedPow_of_pos (zero_lt_one.trans hk)).comp
            (u₀.toContinuousMap L le_rfl).continuous)).mul
            (v₁.toContinuousMap L le_rfl).continuous)
        · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
          exact ((continuous_const.mul ((continuous_signedPow_of_pos (zero_lt_one.trans hk)).comp
            (u₀.toContinuousMap L le_rfl).continuous)).mul
            (v₂.toContinuousMap L le_rfl).continuous)
      map_smul' := fun c v ↦ by
        simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only; ring }
    C fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, ← AddCircle.intervalIntegral_preimage L 0, zero_add]
      calc |∫ x in (0 : ℝ)..L, (k + 1) * signedPow k (g₀ (x : AddCircle L)) *
              v.toContinuousMap L le_rfl (x : AddCircle L)|
          ≤ ∫ x in (0 : ℝ)..L, |(k + 1) * signedPow k (g₀ (x : AddCircle L)) *
              v.toContinuousMap L le_rfl (x : AddCircle L)| :=
            intervalIntegral.abs_integral_le_integral_abs hL.out.le
        _ ≤ ∫ _x in (0 : ℝ)..L, (k + 1) * ‖u₀.toContinuousMap L le_rfl‖ ^ k * (M * ‖v‖) := by
            refine intervalIntegral.integral_mono_on hL.out.le ?_ intervalIntegrable_const
              fun x _ ↦ ?_
            · refine Continuous.intervalIntegrable ?_ 0 L
              exact continuous_abs.comp ((continuous_const.mul
                ((continuous_signedPow_of_pos (zero_lt_one.trans hk)).comp
                  ((u₀.toContinuousMap L le_rfl).continuous.comp
                    (AddCircle.continuous_mk' L)))).mul
                ((v.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L)))
            · rw [abs_mul, abs_mul, abs_of_pos (by linarith),
                abs_signedPow (zero_lt_one.trans hk).ne']
              have hg_le : |g₀ (x : AddCircle L)| ≤ ‖u₀.toContinuousMap L le_rfl‖ :=
                (u₀.toContinuousMap L le_rfl).norm_coe_le_norm _
              have hv_le : |v.toContinuousMap L le_rfl (x : AddCircle L)| ≤ M * ‖v‖ :=
                (v.toContinuousMap L le_rfl).norm_coe_le_norm _ |>.trans
                  (ContinuousLinearMap.le_opNorm _ _)
              have hpow_le : |g₀ (x : AddCircle L)| ^ k ≤ ‖u₀.toContinuousMap L le_rfl‖ ^ k :=
                Real.rpow_le_rpow (abs_nonneg _) hg_le (by linarith)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by linarith)) hv_le
                (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
        _ = C * ‖v‖ := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, C]; ring

private lemma hasStrictFDerivAt_powerConstraintInt {k : ℝ} (hk : 1 < k) (u₀ : PeriodicH L 1) :
    HasStrictFDerivAt (powerConstraintInt L k) (powerConstraintFDeriv L hk u₀) u₀ := by
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  let M : ℝ := ‖PeriodicH.toContinuousMap L (le_rfl : 1 ≤ 1)‖
  let R : ℝ := ‖u₀.toContinuousMap L le_rfl‖ + 1
  let φ' : ℝ → ℝ := fun t ↦ (k + 1) * signedPow k t
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul (continuous_signedPow_of_pos (zero_lt_one.trans hk))
  have huc := (isCompact_Icc : IsCompact (Set.Icc (-R) R)).uniformContinuousOn_of_continuous
    hφ'_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hε' : 0 < ε / (L * (M + 1)) := div_pos hε (mul_pos hL.out (by positivity))
  obtain ⟨η, hη_pos, hη⟩ := huc (ε / (L * (M + 1))) hε'
  let δ : ℝ := min (1 / (M + 1)) (η / (M + 1))
  have hδ_pos : 0 < δ := lt_min (div_pos one_pos (by positivity)) (div_pos hη_pos (by positivity))
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hp1 : ‖p.1 - u₀‖ < δ := by rw [← dist_eq_norm]; exact hp.1
  have hp2 : ‖p.2 - u₀‖ < δ := by rw [← dist_eq_norm]; exact hp.2
  let u₁ := p.1; let u₂ := p.2
  have hdiff_pt : ∀ x : AddCircle L,
      |(u₁.toContinuousMap L le_rfl x - u₀.toContinuousMap L le_rfl x)| < min 1 η ∧
      |(u₂.toContinuousMap L le_rfl x - u₀.toContinuousMap L le_rfl x)| < min 1 η := fun x ↦ by
    have hM : 0 ≤ M := norm_nonneg _
    have hb₁ : |u₁.toContinuousMap L le_rfl x - u₀.toContinuousMap L le_rfl x| ≤ M * ‖u₁ - u₀‖ := by
      simpa [map_sub, ContinuousMap.sub_apply] using
        ((u₁ - u₀).toContinuousMap L le_rfl).norm_coe_le_norm x |>.trans
          (ContinuousLinearMap.le_opNorm _ _)
    have hb₂ : |u₂.toContinuousMap L le_rfl x - u₀.toContinuousMap L le_rfl x| ≤ M * ‖u₂ - u₀‖ := by
      simpa [map_sub, ContinuousMap.sub_apply] using
        ((u₂ - u₀).toContinuousMap L le_rfl).norm_coe_le_norm x |>.trans
          (ContinuousLinearMap.le_opNorm _ _)
    have hM1 : M * δ ≤ min 1 η := by
      have hM_div : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      refine le_min ?_ ?_
      · calc M * δ ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM
          _ = M / (M + 1) := by ring
          _ ≤ 1 := hM_div
      · calc M * δ ≤ M * (η / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM
          _ = η * (M / (M + 1)) := by ring
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left hM_div hη_pos.le
          _ = η := mul_one η
    rcases eq_or_ne M 0 with hM0 | hMne
    · rw [hM0, zero_mul] at hb₁ hb₂
      exact ⟨hb₁.trans_lt (lt_min one_pos hη_pos), hb₂.trans_lt (lt_min one_pos hη_pos)⟩
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hMne)
      exact ⟨(hb₁.trans_lt (mul_lt_mul_of_pos_left hp1 hMpos)).trans_le hM1,
        (hb₂.trans_lt (mul_lt_mul_of_pos_left hp2 hMpos)).trans_le hM1⟩
  have hmvt : ∀ x : AddCircle L,
      |(|u₁.toContinuousMap L le_rfl x| ^ (k + 1) - |u₂.toContinuousMap L le_rfl x| ^ (k + 1)) -
        φ' (u₀.toContinuousMap L le_rfl x) *
          (u₁.toContinuousMap L le_rfl x - u₂.toContinuousMap L le_rfl x)| ≤
      (ε / (L * (M + 1))) * (M * ‖u₁ - u₂‖) := fun x ↦ by
    set a := u₁.toContinuousMap L le_rfl x
    set b := u₂.toContinuousMap L le_rfl x
    set g := u₀.toContinuousMap L le_rfl x
    have hga : |a - g| < min 1 η := (hdiff_pt x).1
    have hgb : |b - g| < min 1 η := (hdiff_pt x).2
    have hg_mem : g ∈ Set.Icc (-R) R := by
      have hg_norm : |g| ≤ ‖u₀.toContinuousMap L le_rfl‖ :=
        (u₀.toContinuousMap L le_rfl).norm_coe_le_norm x
      exact abs_le.1 (hg_norm.trans (le_add_of_nonneg_right zero_le_one))
    have hξ_exists : ∃ ξ : ℝ,
        |a| ^ (k + 1) - |b| ^ (k + 1) = φ' ξ * (a - b) ∧
          (ξ ∈ Set.Icc (min a b) (max a b)) := by
      rcases lt_trichotomy b a with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ |t| ^ (k + 1)) φ' hlt
          (Continuous.continuousOn (Continuous.rpow_const continuous_abs fun _ ↦
            Or.inr (by linarith)))
          fun t _ ↦ hasDerivAt_abs_rpow_add_one (zero_lt_one.trans hk) t
        refine ⟨ξ, ?_, ?_⟩
        · rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope; exact hslope.symm
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact Ioo_subset_Icc_self hξ
      · exact ⟨a, by simp [heq], by simp [heq]⟩
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ |t| ^ (k + 1)) φ' hgt
          (Continuous.continuousOn (Continuous.rpow_const continuous_abs fun _ ↦
            Or.inr (by linarith)))
          fun t _ ↦ hasDerivAt_abs_rpow_add_one (zero_lt_one.trans hk) t
        refine ⟨ξ, ?_, ?_⟩
        · rw [eq_div_iff (sub_ne_zero.2 hgt.ne')] at hslope
          calc |a| ^ (k + 1) - |b| ^ (k + 1) = -(|b| ^ (k + 1) - |a| ^ (k + 1)) := by ring
            _ = -(φ' ξ * (b - a)) := by rw [hslope]
            _ = φ' ξ * (a - b) := by ring
        · rw [min_eq_left hgt.le, max_eq_right hgt.le]; exact Ioo_subset_Icc_self hξ
    obtain ⟨ξ, hξ_eq, hξ_mem⟩ := hξ_exists
    have hξg : |ξ - g| < min 1 η := by
      have h1 : |ξ - g| ≤ max |a - g| |b - g| := by
        have hma := abs_le.1 (le_max_left |a - g| |b - g|)
        have hmb := abs_le.1 (le_max_right |a - g| |b - g|)
        rw [abs_le]
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab, max_eq_right hab] at hξ_mem
          exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
        · rw [min_eq_right hba, max_eq_left hba] at hξ_mem
          exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
      exact h1.trans_lt (max_lt hga hgb)
    have hξ_Icc : ξ ∈ Set.Icc (-R) R := by
      have hg_norm : |g| ≤ ‖u₀.toContinuousMap L le_rfl‖ :=
        (u₀.toContinuousMap L le_rfl).norm_coe_le_norm x
      have htri : |ξ| ≤ |ξ - g| + |g| := by simpa using abs_sub_le ξ g 0
      have hξg1 : |ξ - g| ≤ 1 := (hξg.trans_le (min_le_left _ _)).le
      exact abs_le.1 (by linarith)
    have hφ'_diff : |φ' ξ - φ' g| < ε / (L * (M + 1)) :=
      hη ξ hξ_Icc g hg_mem (by
        rw [Real.dist_eq]; exact hξg.trans_le (min_le_right _ _))
    have hab_le : |a - b| ≤ M * ‖u₁ - u₂‖ := by
      simpa [a, b, map_sub, ContinuousMap.sub_apply] using
        ((u₁ - u₂).toContinuousMap L le_rfl).norm_coe_le_norm x |>.trans
          (ContinuousLinearMap.le_opNorm _ _)
    rw [hξ_eq, ← sub_mul, abs_mul]
    exact mul_le_mul hφ'_diff.le hab_le (abs_nonneg _) hε'.le
  rw [Real.norm_eq_abs, powerConstraintInt_eq_intervalIntegral,
    powerConstraintInt_eq_intervalIntegral]
  have hfderiv_eq : powerConstraintFDeriv L hk u₀ (u₁ - u₂) =
      ∫ x in (0 : ℝ)..L, φ' (u₀.toContinuousMap L le_rfl (x : AddCircle L)) *
        (u₁.toContinuousMap L le_rfl (x : AddCircle L) -
          u₂.toContinuousMap L le_rfl (x : AddCircle L)) := by
    change ∫ x : AddCircle L, _ = _
    rw [← AddCircle.intervalIntegral_preimage L 0, zero_add]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [φ', map_sub, ContinuousMap.sub_apply]
  rw [hfderiv_eq]
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ |u₁.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1)) volume 0 L :=
    (Continuous.rpow_const (continuous_abs.comp ((u₁.toContinuousMap L le_rfl).continuous.comp
      (AddCircle.continuous_mk' L))) fun _ ↦ Or.inr (by linarith)).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ |u₂.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1)) volume 0 L :=
    (Continuous.rpow_const (continuous_abs.comp ((u₂.toContinuousMap L le_rfl).continuous.comp
      (AddCircle.continuous_mk' L))) fun _ ↦ Or.inr (by linarith)).intervalIntegrable 0 L
  have hint3 : IntervalIntegrable
      (fun x : ℝ ↦ φ' (u₀.toContinuousMap L le_rfl (x : AddCircle L)) *
        (u₁.toContinuousMap L le_rfl (x : AddCircle L) -
          u₂.toContinuousMap L le_rfl (x : AddCircle L))) volume 0 L :=
    ((hφ'_cont.comp ((u₀.toContinuousMap L le_rfl).continuous.comp
      (AddCircle.continuous_mk' L))).mul
      (((u₁.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L)).sub
        ((u₂.toContinuousMap L le_rfl).continuous.comp
          (AddCircle.continuous_mk' L)))).intervalIntegrable 0 L
  rw [← intervalIntegral.integral_sub hint1 hint2,
    ← intervalIntegral.integral_sub (hint1.sub hint2) hint3]
  calc |∫ x in (0 : ℝ)..L,
          (|u₁.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1) -
            |u₂.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1)) -
          φ' (u₀.toContinuousMap L le_rfl (x : AddCircle L)) *
            (u₁.toContinuousMap L le_rfl (x : AddCircle L) -
              u₂.toContinuousMap L le_rfl (x : AddCircle L))|
      ≤ ∫ x in (0 : ℝ)..L,
          |(|u₁.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1) -
            |u₂.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1)) -
          φ' (u₀.toContinuousMap L le_rfl (x : AddCircle L)) *
            (u₁.toContinuousMap L le_rfl (x : AddCircle L) -
              u₂.toContinuousMap L le_rfl (x : AddCircle L))| :=
        intervalIntegral.abs_integral_le_integral_abs hL.out.le
    _ ≤ ∫ _x in (0 : ℝ)..L, (ε / (L * (M + 1))) * (M * ‖u₁ - u₂‖) := by
        refine intervalIntegral.integral_mono_on hL.out.le ?_ intervalIntegrable_const
          fun x _ ↦ hmvt (x : AddCircle L)
        exact (continuous_abs.comp (((Continuous.rpow_const (continuous_abs.comp
          ((u₁.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L)))
          fun _ ↦ Or.inr (by linarith)).sub
          (Continuous.rpow_const (continuous_abs.comp
          ((u₂.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L)))
          fun _ ↦ Or.inr (by linarith))).sub
          ((hφ'_cont.comp ((u₀.toContinuousMap L le_rfl).continuous.comp
            (AddCircle.continuous_mk' L))).mul
            (((u₁.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L)).sub
              ((u₂.toContinuousMap L le_rfl).continuous.comp
                (AddCircle.continuous_mk' L)))))).intervalIntegrable 0 L
    _ = ε * (M / (M + 1)) * ‖u₁ - u₂‖ := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hLne : L ≠ 0 := hL.out.ne'
        field_simp [hLne]
    _ ≤ ε * 1 * ‖u₁ - u₂‖ := by
        have hM1 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [norm_nonneg M])
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 hε.le) (norm_nonneg _)
    _ = ε * ‖p.1 - p.2‖ := by ring

/-- Bootstrap regularity: any strictly positive `C²` solution `φ` of `-φ'' + φ - φ ^ k = 0`
is smooth (`ContDiff ℝ ∞ φ`). -/
theorem contDiff_infty_of_isPowerWaveSol_of_pos {k : ℝ} {φ : ℝ → ℝ}
    (hsol : IsPowerWaveSol k φ) (hpos : ∀ x : ℝ, 0 < φ x) : ContDiff ℝ ∞ φ := by
  have hdd_eq : _root_.deriv (_root_.deriv φ) = fun x ↦ φ x - φ x ^ k := funext fun x ↦ by
    have h2 := hsol.ode x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2; linarith
  have hd_diff : Differentiable ℝ (_root_.deriv φ) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := φ)).mp hsol.contDiff).2.2.differentiable
      one_ne_zero
  have hφ_diff : Differentiable ℝ φ := hsol.contDiff.differentiable (by norm_num)
  refine contDiff_infty.mpr fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact hsol.contDiff.of_le (by norm_num)
    · exact hsol.contDiff.of_le (by norm_num)
    · have hm := ih m (by omega)
      have hpow : ContDiff ℝ m (fun x ↦ φ x ^ k) :=
        contDiff_iff_contDiffAt.2 fun x ↦ hm.contDiffAt.rpow_const_of_ne (hpos x).ne'
      have hd_m1 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) (_root_.deriv φ) := by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        exact ⟨hd_diff, by simp, hdd_eq ▸ hm.sub hpow⟩
      rw [show ((m + 2 : ℕ) : ℕ∞ω) = (m + 1 : ℕ) + 1 by push_cast; ring, contDiff_succ_iff_deriv]
      exact ⟨hφ_diff, by simp, hd_m1⟩

/-- Any constrained minimizer `u₀` of `minEnergyValue L k` (`1 < k`) has modulus `u₀.abs L`
attaining the same minimum energy; letting `u_fn x := (u₀.abs L).toContinuousMap L le_rfl x`
and `ν := minEnergyValue L k`, `u_fn` is strictly positive and `C^∞`,
`ψ x := (2 * ν) ^ (1 / (k - 1)) * u_fn x` is a strictly positive `C^∞` `L`-periodic solution of
`-ψ'' + ψ - ψ ^ k = 0`, and the second variation at `ψ` is nonnegative on `H¹_per([0, L])`
perturbations orthogonal to `ψ ^ k`. -/
theorem minimizer_abs_smooth_sol {k : ℝ} (hk : 1 < k) {u₀ : PeriodicH L 1}
    (hu₀_int : powerConstraintInt L k u₀ = 1)
    (hu₀_en : energyFunctionalD L u₀ = minEnergyValue L k) :
    let u_abs := u₀.abs L
    let u_fn : ℝ → ℝ := fun x ↦ u_abs.toContinuousMap L le_rfl (x : AddCircle L)
    let ν : ℝ := minEnergyValue L k
    let ψ : ℝ → ℝ := fun x ↦ (2 * ν) ^ (1 / (k - 1)) * u_fn x
    powerConstraintInt L k u_abs = 1 ∧
    energyFunctionalD L u_abs = ν ∧
    (∀ x : ℝ, 0 < u_fn x) ∧
    ContDiff ℝ ∞ u_fn ∧
    IsPowerWaveSol k ψ ∧
    ContDiff ℝ ∞ ψ ∧
    Function.Periodic ψ L ∧
    (∀ x : ℝ, 0 < ψ x) ∧
    (∀ v : PeriodicH L 1,
      (∫ x in (0 : ℝ)..L, ψ x ^ k * v.toContinuousMap L le_rfl (x : AddCircle L) = 0) →
      0 ≤ ‖v.deriv 1‖ ^ 2 + ‖v.val‖ ^ 2 -
        k * ∫ x in (0 : ℝ)..L,
          ψ x ^ (k - 1) * (v.toContinuousMap L le_rfl (x : AddCircle L)) ^ 2) := by
  dsimp only
  set u_abs := u₀.abs L
  set u_fn : ℝ → ℝ := fun x ↦ u_abs.toContinuousMap L le_rfl (x : AddCircle L)
  set ν : ℝ := minEnergyValue L k
  have hν_pos : 0 < ν := minEnergyValue_pos L hk
  have hu_int : powerConstraintInt L k u_abs = 1 := by
    rw [powerConstraintInt_abs]; exact hu₀_int
  have hu_en : energyFunctionalD L u_abs = ν := by
    refine le_antisymm ?_ (minEnergyValue_le L hu_int)
    rw [← hu₀_en, energyFunctionalD_apply, energyFunctionalD_apply, PeriodicH.norm_val_abs]
    gcongr
    exact PeriodicH.norm_deriv_abs_le L u₀
  have hu_nn : ∀ x : ℝ, 0 ≤ u_fn x := fun x ↦ by
    dsimp [u_fn, u_abs]; rw [PeriodicH.toContinuousMap_abs]; exact abs_nonneg _
  have hu_cont : Continuous u_fn :=
    (u_abs.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L)
  have hu_per : Function.Periodic u_fn L := PeriodicH.periodic_toContinuousMap_coe L u_abs le_rfl
  have hfderiv_eq : ∀ w : PeriodicH L 1,
      powerConstraintFDeriv L hk u_abs w =
        ∫ x in (0 : ℝ)..L, (k + 1) * u_fn x ^ k * w.toContinuousMap L le_rfl (x : AddCircle L) := by
    intro w
    change ∫ x : AddCircle L, _ = _
    rw [← AddCircle.intervalIntegral_preimage L 0, zero_add]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [u_fn]
    rw [signedPow_of_nonneg (by linarith) (hu_nn x)]
  have hmin_on :
      IsMinOn (energyFunctionalD L) {u | powerConstraintInt L k u = powerConstraintInt L k u_abs}
        u_abs := by
    intro u hu
    rw [hu_int] at hu
    rw [hu_en]
    exact minEnergyValue_le L hu
  obtain ⟨a, b, hab, hmult⟩ :=
    IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (Or.inl hmin_on.isLocalMinOn)
      (hasStrictFDerivAt_powerConstraintInt L hk u_abs)
      (hasStrictFDerivAt_energyFunctionalD L u_abs)
  have hmult_w : ∀ w : PeriodicH L 1,
      a * powerConstraintFDeriv L hk u_abs w + b * innerSL ℝ u_abs w = 0 := fun w ↦ by
    simpa using congrArg (fun f : StrongDual ℝ (PeriodicH L 1) ↦ f w) hmult
  have htest_u : powerConstraintFDeriv L hk u_abs u_abs = k + 1 := by
    rw [hfderiv_eq]
    calc ∫ x in (0 : ℝ)..L, (k + 1) * u_fn x ^ k * u_fn x
        = (k + 1) * ∫ x in (0 : ℝ)..L, |u_fn x| ^ (k + 1) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [abs_of_nonneg (hu_nn x), Real.rpow_add_one' (hu_nn x) (by linarith)]
          ring
      _ = (k + 1) * powerConstraintInt L k u_abs := by
          rw [powerConstraintInt_eq_intervalIntegral]
      _ = k + 1 := by rw [hu_int, mul_one]
  have hinner_u : innerSL ℝ u_abs u_abs = 2 * ν := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, ← hu_en, energyFunctionalD_eq_norm_sq]
    ring
  have hab_rel : a * (k + 1) + b * (2 * ν) = 0 := by
    have h0 := hmult_w u_abs
    rw [htest_u, hinner_u] at h0
    exact h0
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_mul, add_zero] at hab_rel
    have ha0 : a = 0 := (mul_eq_zero.1 hab_rel).resolve_right (by linarith)
    exact hab (Prod.ext ha0 hb0)
  let f : ℝ → ℝ := fun x ↦ (2 * ν) * u_fn x ^ k
  have hf_cont : Continuous f :=
    continuous_const.mul (hu_cont.rpow_const fun _ ↦ Or.inr (by linarith))
  have hf_per : Function.Periodic f L := fun x ↦ by dsimp [f]; rw [hu_per x]
  have hweak : ∀ w : PeriodicH L 1,
      ⟪u_abs.deriv 1, w.deriv 1⟫_ℝ +
        ⟪mulContL2 L (liftContinuous L continuous_const (periodic_const_one L)) u_abs.val,
          w.val⟫_ℝ = ⟪liftRealL2 L hf_cont hf_per, w.val⟫_ℝ := by
    intro w
    let int_uw := ∫ x in (0 : ℝ)..L, u_fn x ^ k * w.toContinuousMap L le_rfl (x : AddCircle L)
    have hw := hmult_w w
    rw [innerSL_periodicH_eq, hfderiv_eq] at hw
    have hint_mul :
        ∫ x in (0 : ℝ)..L, (k + 1) * u_fn x ^ k * w.toContinuousMap L le_rfl (x : AddCircle L) =
          (k + 1) * int_uw := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hf_mul :
        ∫ x in (0 : ℝ)..L, f x * w.toContinuousMap L le_rfl (x : AddCircle L) =
          (2 * ν) * int_uw := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [f]; ring
    rw [hint_mul] at hw
    have hscale :
        b * (⟪u_abs.deriv 1, w.deriv 1⟫_ℝ + ⟪u_abs.val, w.val⟫_ℝ - (2 * ν) * int_uw) = 0 := by
      have ha_eq : a * (k + 1) = -b * (2 * ν) := by linarith
      calc b * (⟪u_abs.deriv 1, w.deriv 1⟫_ℝ + ⟪u_abs.val, w.val⟫_ℝ - (2 * ν) * int_uw)
          = a * ((k + 1) * int_uw) +
              b * (⟪u_abs.val, w.val⟫_ℝ + ⟪u_abs.deriv 1, w.deriv 1⟫_ℝ) := by
            rw [← mul_assoc, ha_eq]; ring
        _ = 0 := hw
    have hzero := (mul_eq_zero.1 hscale).resolve_left hb_ne
    rw [inner_mulContL2_one L u_abs w, inner_liftRealL2_val L hf_cont hf_per w, hf_mul]; linarith
  obtain ⟨hu_c2, _, hu_ode⟩ :=
    hill_weak_deriv_eq_imp_contDiff_two L u_abs continuous_const (periodic_const_one L)
      hf_cont hf_per hweak
  have hu_pos : ∀ x : ℝ, 0 < u_fn x := by
    intro x
    by_contra hle
    have hx0 : u_fn x = 0 := le_antisymm (not_lt.1 hle) (hu_nn x)
    have hmin_x : IsLocalMin u_fn x :=
      Filter.Eventually.of_forall fun y ↦ hx0 ▸ hu_nn y
    have hdx0 : _root_.deriv u_fn x = 0 :=
      hmin_x.hasDerivAt_eq_zero ((hu_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    let Q : ℝ → ℝ := fun y ↦ 1 - (2 * ν) * u_fn y ^ (k - 1)
    have hQ_cont : Continuous Q :=
      continuous_const.sub (continuous_const.mul (hu_cont.rpow_const fun _ ↦ Or.inr (by linarith)))
    have hhill : IsHillSol Q u_fn := by
      rw [isHillSol_iff]
      refine ⟨hu_c2, fun y ↦ ?_⟩
      dsimp only [Q]
      have hpow : u_fn y ^ (k - 1) * u_fn y = u_fn y ^ k := by
        rcases eq_or_lt_of_le (hu_nn y) with hy0 | hypos
        · rw [← hy0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_add_one hypos.ne', sub_add_cancel]
      have hode : -iteratedDeriv 2 u_fn y + u_fn y = 2 * ν * u_fn y ^ k := by
        simpa [u_fn, f] using hu_ode y
      calc -iteratedDeriv 2 u_fn y + (1 - (2 * ν) * u_fn y ^ (k - 1)) * u_fn y
          = -iteratedDeriv 2 u_fn y + u_fn y - (2 * ν) * (u_fn y ^ (k - 1) * u_fn y) := by ring
        _ = -iteratedDeriv 2 u_fn y + u_fn y - (2 * ν) * u_fn y ^ k := by rw [hpow]
        _ = 0 := sub_eq_zero.2 hode
    have hall0 : ∀ y : ℝ, u_fn y = 0 :=
      IsHillSol.eq_zero_of_init_zero hQ_cont hhill hx0 hdx0
    have hint0 : powerConstraintInt L k u_abs = 0 := by
      rw [powerConstraintInt_eq_intervalIntegral]
      simp [u_fn, hall0, Real.zero_rpow (by linarith : k + 1 ≠ 0)]
    linarith [hu_int, hint0]
  set α : ℝ := (2 * ν) ^ (1 / (k - 1))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  have hα_pow : α ^ k = (2 * ν) * α := by
    dsimp only [α]
    rw [← Real.rpow_mul (by positivity),
      show (1 / (k - 1)) * k = 1 + 1 / (k - 1) by field_simp [show k - 1 ≠ 0 by linarith]; ring,
      Real.rpow_add (by positivity), Real.rpow_one]
  set ψ : ℝ → ℝ := fun x ↦ α * u_fn x
  have hψ_sol : IsPowerWaveSol k ψ := by
    rw [isPowerWaveSol_iff]
    refine ⟨hu_c2.const_smul α, fun x ↦ ?_⟩
    have h2 : iteratedDeriv 2 ψ x = α * iteratedDeriv 2 u_fn x := by
      have heq : ψ = α • u_fn := funext fun _ ↦ rfl
      rw [heq, iteratedDeriv_const_smul_field]; rfl
    have hode : -iteratedDeriv 2 u_fn x + u_fn x = 2 * ν * u_fn x ^ k := by
      simpa [u_fn, f] using hu_ode x
    dsimp only [ψ]
    rw [h2, Real.mul_rpow hα_pos.le (hu_nn x), hα_pow]
    have h3 : α * (-iteratedDeriv 2 u_fn x + u_fn x - 2 * ν * u_fn x ^ k) = 0 := by
      rw [sub_eq_zero.2 hode, mul_zero]
    linarith
  have hψ_per : Function.Periodic ψ L := fun x ↦ by dsimp [ψ]; rw [hu_per x]
  have hψ_pos : ∀ x : ℝ, 0 < ψ x := fun x ↦ mul_pos hα_pos (hu_pos x)
  have hψ_smooth : ContDiff ℝ ∞ ψ := contDiff_infty_of_isPowerWaveSol_of_pos hψ_sol hψ_pos
  have hu_smooth : ContDiff ℝ ∞ u_fn := by
    have heq : u_fn = fun x ↦ α⁻¹ * ψ x := funext fun x ↦ by
      dsimp [ψ]; rw [inv_mul_cancel_left₀ hα_pos.ne']
    rw [heq]
    exact contDiff_const.mul hψ_smooth
  refine ⟨hu_int, hu_en, hu_pos, hu_smooth, hψ_sol, hψ_smooth, hψ_per, hψ_pos,
    fun v hv_orth ↦ ?_⟩
  let v_fn : ℝ → ℝ := fun x ↦ v.toContinuousMap L le_rfl (x : AddCircle L)
  have hv_cont : Continuous v_fn :=
    (v.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L)
  have horth_u : ∫ x in (0 : ℝ)..L, u_fn x ^ k * v_fn x = 0 := by
    have hsc : α ^ k * ∫ x in (0 : ℝ)..L, u_fn x ^ k * v_fn x = 0 := by
      rw [← intervalIntegral.integral_const_mul]
      convert hv_orth using 2
      ext x
      dsimp only [ψ, v_fn]
      rw [Real.mul_rpow hα_pos.le (hu_nn x)]
      ring
    exact (mul_eq_zero.1 hsc).resolve_left (Real.rpow_pos_of_pos hα_pos _).ne'
  obtain ⟨x_min, _, hm_le⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hL.out.le) hu_cont.continuousOn
  let m_min : ℝ := u_fn x_min
  have hm_pos : 0 < m_min := hu_pos x_min
  obtain ⟨x_max, _, hM_ge⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hL.out.le)
      (continuous_abs.comp hv_cont).continuousOn
  let M_max : ℝ := |v_fn x_max|
  have hM_nn : 0 ≤ M_max := abs_nonneg _
  let δ : ℝ := m_min / (M_max + 1)
  have hδ_pos : 0 < δ := div_pos hm_pos (by positivity)
  have hpos_pert : ∀ t ∈ Set.Ioo (-δ) δ, ∀ x ∈ Set.Icc (0 : ℝ) L,
      0 < u_fn x + t * v_fn x := fun t ht x hx ↦ by
    have h1 : m_min ≤ u_fn x := hm_le hx
    have h2 : |v_fn x| ≤ M_max := hM_ge hx
    have h3 : |t| < δ := abs_lt.2 ht
    have h4 : |t * v_fn x| < m_min := by
      rw [abs_mul]
      calc |t| * |v_fn x| ≤ |t| * M_max := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ ≤ δ * M_max := mul_le_mul_of_nonneg_right h3.le hM_nn
        _ = m_min * (M_max / (M_max + 1)) := by dsimp [δ]; ring
        _ < m_min * 1 :=
          mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hm_pos
        _ = m_min := mul_one m_min
    linarith [(abs_lt.1 h4).1]
  let I : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, (u_fn x + t * v_fn x) ^ (k + 1)
  let I' : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, (k + 1) * (u_fn x + t * v_fn x) ^ k * v_fn x
  let d2I : ℝ := ∫ x in (0 : ℝ)..L, (k + 1) * k * u_fn x ^ (k - 1) * v_fn x ^ 2
  have hI_eq : ∀ t ∈ Set.Ioo (-δ) δ, powerConstraintInt L k (u_abs + t • v) = I t := fun t ht ↦ by
    rw [powerConstraintInt_eq_intervalIntegral]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hL.out.le] at hx
    have hval : (u_abs + t • v).toContinuousMap L le_rfl (x : AddCircle L) =
        u_fn x + t * v_fn x := by
      simp [u_fn, v_fn, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply]
    rw [hval, abs_of_pos (hpos_pert t ht x hx)]
  have hI0 : I 0 = 1 := by
    rw [← hI_eq 0 ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩, zero_smul, add_zero, hu_int]
  have hI_pos : ∀ t ∈ Set.Ioo (-δ) δ, 0 < I t := fun t ht ↦ by
    rw [← hI_eq t ht]
    refine powerConstraintInt_pos_of_ne_zero L hk fun h0 ↦ ?_
    have hpt : (u_abs + t • v).toContinuousMap L le_rfl (0 : AddCircle L) = 0 := by simp [h0]
    simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul] at hpt
    change u_fn 0 + t * v_fn 0 = 0 at hpt
    linarith [hpos_pert t ht 0 ⟨le_rfl, hL.out.le⟩]
  have hI_deriv : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt I (I' t) t := fun t ht ↦ by
    refine hasDerivAt_intervalIntegral_of_continuous hL.out.le hδ_pos
      (F := fun s x ↦ (u_fn x + s * v_fn x) ^ (k + 1))
      (F' := fun s x ↦ (k + 1) * (u_fn x + s * v_fn x) ^ k * v_fn x) ?_ ?_ ?_ ht
    · refine ContinuousOn.rpow_const ?_ fun p hp ↦ Or.inl (hpos_pert p.1 hp.1 p.2 hp.2).ne'
      exact ((hu_cont.comp continuous_snd).add
        (continuous_fst.mul (hv_cont.comp continuous_snd))).continuousOn
    · refine ContinuousOn.mul (continuousOn_const.mul ?_)
        (hv_cont.comp continuous_snd).continuousOn
      refine ContinuousOn.rpow_const ?_ fun p hp ↦ Or.inl (hpos_pert p.1 hp.1 p.2 hp.2).ne'
      exact ((hu_cont.comp continuous_snd).add
        (continuous_fst.mul (hv_cont.comp continuous_snd))).continuousOn
    · intro s hs x hx
      have hlin : HasDerivAt (fun r : ℝ ↦ u_fn x + r * v_fn x) (v_fn x) s := by
        simpa using ((hasDerivAt_id s).mul_const (v_fn x)).const_add (u_fn x)
      have hd := hlin.rpow_const (p := k + 1) (Or.inl (hpos_pert s hs x hx).ne')
      have heq : v_fn x * (k + 1) * (u_fn x + s * v_fn x) ^ (k + 1 - 1) =
          (k + 1) * (u_fn x + s * v_fn x) ^ k * v_fn x := by
        rw [add_sub_cancel_right]; ring
      exact heq ▸ hd
  have hI'_0 : I' 0 = 0 := by
    dsimp only [I']
    simp only [zero_mul, add_zero]
    have hmul : ∫ x in (0 : ℝ)..L, (k + 1) * u_fn x ^ k * v_fn x =
        (k + 1) * ∫ x in (0 : ℝ)..L, u_fn x ^ k * v_fn x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hmul, horth_u, mul_zero]
  have hI'_deriv : HasDerivAt I' d2I 0 := by
    convert hasDerivAt_intervalIntegral_of_continuous hL.out.le hδ_pos
      (F := fun s x ↦ (k + 1) * (u_fn x + s * v_fn x) ^ k * v_fn x)
      (F' := fun s x ↦ (k + 1) * k * (u_fn x + s * v_fn x) ^ (k - 1) * v_fn x ^ 2) ?_ ?_ ?_
      ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩ using 2
    · ext x; simp
    · refine ContinuousOn.mul (continuousOn_const.mul ?_)
        (hv_cont.comp continuous_snd).continuousOn
      refine ContinuousOn.rpow_const ?_ fun p hp ↦ Or.inl (hpos_pert p.1 hp.1 p.2 hp.2).ne'
      exact ((hu_cont.comp continuous_snd).add
        (continuous_fst.mul (hv_cont.comp continuous_snd))).continuousOn
    · refine ContinuousOn.mul (continuousOn_const.mul ?_)
        ((hv_cont.comp continuous_snd).pow 2).continuousOn
      refine ContinuousOn.rpow_const ?_ fun p hp ↦ Or.inl (hpos_pert p.1 hp.1 p.2 hp.2).ne'
      exact ((hu_cont.comp continuous_snd).add
        (continuous_fst.mul (hv_cont.comp continuous_snd))).continuousOn
    · intro s hs x hx
      have hlin : HasDerivAt (fun r : ℝ ↦ u_fn x + r * v_fn x) (v_fn x) s := by
        simpa using ((hasDerivAt_id s).mul_const (v_fn x)).const_add (u_fn x)
      have hp := (hlin.rpow_const (p := k) (Or.inl (hpos_pert s hs x hx).ne')).const_mul (k + 1)
      convert hp.mul_const (v_fn x) using 1
      ring
  have hinner_uv : innerSL ℝ u_abs v = 0 := by
    rw [innerSL_periodicH_eq]
    have hw := hweak v
    have h2 : ⟪liftRealL2 L hf_cont hf_per, v.val⟫_ℝ = 0 := by
      rw [inner_liftRealL2_val L hf_cont hf_per v]
      have hmul : ∫ x in (0 : ℝ)..L, f x * v_fn x =
          (2 * ν) * ∫ x in (0 : ℝ)..L, u_fn x ^ k * v_fn x := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [f]; ring
      change ∫ x in (0 : ℝ)..L, f x * v_fn x = 0; rw [hmul, horth_u, mul_zero]
    rw [inner_mulContL2_one L u_abs v, h2] at hw; linarith
  have hD_quad : ∀ t : ℝ,
      energyFunctionalD L (u_abs + t • v) = ν + t ^ 2 * energyFunctionalD L v := fun t ↦ by
    rw [energyFunctionalD_eq_norm_sq, energyFunctionalD_eq_norm_sq, norm_add_sq_real,
      norm_smul, Real.norm_eq_abs, real_inner_smul_right]
    have h1 : @inner ℝ (PeriodicH L 1) InnerProductSpace.toInner u_abs v = 0 := by
      simpa [innerSL_apply_apply] using hinner_uv
    have hnu : (1 / 2 : ℝ) * ‖u_abs‖ ^ 2 = ν := by
      linarith [energyFunctionalD_eq_norm_sq L u_abs, hu_en]
    rw [h1, mul_pow, sq_abs]; linarith
  let g : ℝ → ℝ := fun t ↦ energyFunctionalD L (u_abs + t • v) - ν * I t ^ (2 / (k + 1))
  let g' : ℝ → ℝ := fun t ↦
    2 * t * energyFunctionalD L v - ν * ((2 / (k + 1)) * I t ^ (2 / (k + 1) - 1) * I' t)
  let d2g : ℝ := 2 * energyFunctionalD L v - ν * ((2 / (k + 1)) * d2I)
  have hg_min : ∀ t ∈ Set.Ioo (-δ) δ, g 0 ≤ g t := fun t ht ↦ by
    have hg0 : g 0 = 0 := by dsimp [g]; rw [hD_quad 0, hI0, Real.one_rpow]; ring
    rw [hg0]
    have hne : u_abs + t • v ≠ 0 := by
      intro h0
      have h0' := hI_pos t ht
      rw [← hI_eq t ht, h0, powerConstraintInt_apply] at h0'
      simp [Real.zero_rpow (by linarith : k + 1 ≠ 0)] at h0'
    have hle := minEnergyValue_mul_powerConstraintInt_le L hk hne
    rw [hI_eq t ht] at hle; dsimp [g, ν]; linarith
  have hg_deriv : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ energyFunctionalD L (u_abs + s • v))
        (2 * t * energyFunctionalD L v) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
        · ext s; simp [sq]
        · simp [two_mul]
      have hq : HasDerivAt (fun s : ℝ ↦ ν + s ^ 2 * energyFunctionalD L v)
          (2 * t * energyFunctionalD L v) t := by
        simpa using ((hsq.mul_const (energyFunctionalD L v)).const_add ν)
      exact hq.congr_of_eventuallyEq (Filter.Eventually.of_forall hD_quad)
    have h2 : HasDerivAt (fun s : ℝ ↦ ν * I s ^ (2 / (k + 1)))
        (ν * ((2 / (k + 1)) * I t ^ (2 / (k + 1) - 1) * I' t)) t := by
      convert ((hI_deriv t ht).rpow_const (Or.inl (hI_pos t ht).ne')).const_mul ν using 1; ring
    exact h1.sub h2
  have hg'_deriv : HasDerivAt g' d2g 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * energyFunctionalD L v)
        (2 * energyFunctionalD L v) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (energyFunctionalD L v))
    have hleft_d : HasDerivAt (fun s : ℝ ↦ (2 / (k + 1)) * I s ^ (2 / (k + 1) - 1))
        ((2 / (k + 1)) * (I' 0 * (2 / (k + 1) - 1) * I 0 ^ (2 / (k + 1) - 1 - 1))) 0 :=
      ((hI_deriv 0 ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩).rpow_const
        (Or.inl (by rw [hI0]; exact one_ne_zero))).const_mul (2 / (k + 1))
    have hprod : HasDerivAt (fun s : ℝ ↦ ((2 / (k + 1)) * I s ^ (2 / (k + 1) - 1)) * I' s)
        ((2 / (k + 1)) * d2I) 0 := by
      convert hleft_d.mul hI'_deriv using 1
      simp [hI0, hI'_0, Real.one_rpow]
    exact h1.sub (hprod.const_mul ν)
  have hd2g_nn : 0 ≤ d2g := second_deriv_nonneg_of_localMin hδ_pos hg_min hg_deriv hg'_deriv
  have hα_km1 : α ^ (k - 1) = 2 * ν := by
    dsimp only [α]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  have hψ_km1 : ∫ x in (0 : ℝ)..L, ψ x ^ (k - 1) * v_fn x ^ 2 =
      (2 * ν) * ∫ x in (0 : ℝ)..L, u_fn x ^ (k - 1) * v_fn x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [ψ]
    rw [Real.mul_rpow hα_pos.le (hu_nn x), hα_km1]
    ring
  have hd2I_eq : d2I = (k + 1) * k * ∫ x in (0 : ℝ)..L, u_fn x ^ (k - 1) * v_fn x ^ 2 := by
    dsimp only [d2I]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  dsimp only [d2g] at hd2g_nn
  rw [hd2I_eq, energyFunctionalD_apply] at hd2g_nn
  have hk1_ne : k + 1 ≠ 0 := by linarith
  have hcancel : ν * ((2 / (k + 1)) * ((k + 1) * k *
      ∫ x in (0 : ℝ)..L, u_fn x ^ (k - 1) * v_fn x ^ 2)) =
      k * ∫ x in (0 : ℝ)..L, ψ x ^ (k - 1) * v_fn x ^ 2 := by
    rw [hψ_km1]; field_simp [hk1_ne]
  dsimp only [v_fn] at hcancel
  linarith

/-- **Forward variational theorem**: for `L > 0` and `k > 1`, the constrained infimum
`minEnergyValue L k` is strictly positive and attained at some `u₀ : PeriodicH L 1`, whose modulus
`u₀.abs L` rescales to a strictly positive `C^∞` `L`-periodic solution `ψ` of `-ψ'' + ψ - ψ ^ k = 0`
(with `C^∞` normalized minimizer `u_fn`) and nonnegative second variation on perturbations
orthogonal to `ψ ^ k`. -/
theorem lemamin_forward {k : ℝ} (hk : 1 < k) :
    0 < minEnergyValue L k ∧
    ∃ u₀ : PeriodicH L 1,
      powerConstraintInt L k u₀ = 1 ∧
      energyFunctionalD L u₀ = minEnergyValue L k ∧
      let u_abs := u₀.abs L
      let u_fn : ℝ → ℝ := fun x ↦ u_abs.toContinuousMap L le_rfl (x : AddCircle L)
      let ν : ℝ := minEnergyValue L k
      let ψ : ℝ → ℝ := fun x ↦ (2 * ν) ^ (1 / (k - 1)) * u_fn x
      (∀ x : ℝ, 0 < u_fn x) ∧
      ContDiff ℝ ∞ u_fn ∧
      IsPowerWaveSol k ψ ∧
      ContDiff ℝ ∞ ψ ∧
      Function.Periodic ψ L ∧
      (∀ x : ℝ, 0 < ψ x) ∧
      (∀ v : PeriodicH L 1,
        (∫ x in (0 : ℝ)..L, ψ x ^ k * v.toContinuousMap L le_rfl (x : AddCircle L) = 0) →
        0 ≤ ‖v.deriv 1‖ ^ 2 + ‖v.val‖ ^ 2 -
          k * ∫ x in (0 : ℝ)..L,
            ψ x ^ (k - 1) * (v.toContinuousMap L le_rfl (x : AddCircle L)) ^ 2) := by
  obtain ⟨u₀, hu₀_int, hu₀_en⟩ := exists_minEnergyValue_minimizer L hk
  obtain ⟨_, _, hu_pos, hu_smooth, hψ_sol, hψ_smooth, hψ_per, hψ_pos, h2nd⟩ :=
    minimizer_abs_smooth_sol L hk hu₀_int hu₀_en
  exact ⟨minEnergyValue_pos L hk, u₀, hu₀_int, hu₀_en, hu_pos, hu_smooth, hψ_sol, hψ_smooth,
    hψ_per, hψ_pos, h2nd⟩

end ForwardVariational
end Papers.arxiv_2212_07561
