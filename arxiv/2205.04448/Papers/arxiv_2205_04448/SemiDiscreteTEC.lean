/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Zhang, Yulong Xing, Eirik Endeve,
   "Energy conserving and well-balanced discontinuous Galerkin methods for the Euler-Poisson
   equations in spherical symmetry", arXiv:2205.04448 (staged 2022-05-09 snapshot;
   arxiv_metadata.json absent), https://arxiv.org/abs/2205.04448, DOI:
   https://doi.org/10.1093/mnras/stac1257. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04448.TVBLimiter
public import Papers.arxiv_2205_04448.WellBalancedDG

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semi-Discrete Total-Energy-Conserving and Well-Balanced DG Scheme for Spherical Euler–Poisson

This module formalizes §3.5.1 (`eq:conservative-source-term-3`, `eq:semi-discrete-scheme`,
`eq:source-term-new`, `prop-semi`) from Weijie Zhang, Yulong Xing, and Eirik Endeve, *Energy
conserving and well-balanced discontinuous Galerkin methods for the Euler–Poisson equations in
spherical symmetry*, `arXiv:2205.04448` (staged 2022-05-09 snapshot; `mnras_body.tex`).
It provides the semi-discrete WB+TEC energy source, polynomial time-differentiation infrastructure
for the exact radial Poisson solver and cellwise total energy, the semi-discrete WB+TEC scheme,
well-balanced preservation, the repaired cellwise and global total energy conservation laws, and
a non-stationary errata disproof of the sign typo in `mnras_body.tex` ll. 616–617.

## Main declarations

All declarations reside in `Papers.arxiv_2205_04448`:
* **Polynomial & cellwise helpers**: `polyLin`, `singleComp`, `polyLin_apply_eq`,
  `dgFluxCell_singleComp_eq`, `dgFluxCell_eq_sum_singleComp`, `dgFluxCell_singleComp_add`,
  `dgFluxCell_singleComp_smul`, `wbMomentumSourceCell_zero`, `wbMomentumSourceCell_add`,
  `wbMomentumSourceCell_smul`, `cellTotalEnergy_eq_split`, `equilibrium_wb_parts`.
* **§3.5.1 Semi-discrete WB+TEC**: `tecEnergySourceCell`, `tecEnergySourceCell_zero`,
  `tecEnergySourceCell_one`, `tecEnergySourceCell_eq_zero_of_static`, `tecEnergySourceCell_add`,
  `tecEnergySourceCell_smul`, `polyTimeDeriv`, `brokenPolyTimeDeriv`,
  `isBrokenPoly_brokenPolyTimeDeriv`, `hasDerivAt_eval_of_coeff_diff`,
  `hasDerivAt_discreteGravFlux_time`, `hasDerivAt_discretePotentialDeriv_time`,
  `hasDerivAt_discretePotential_time`, `hasDerivAt_cellTotalEnergy_time`, `wbTecSpatialOpCell`,
  `SatisfiesWBTECSemiDiscreteDG`, `wbTecSpatialOpCell_equilibrium_eq_zero`,
  `semiDiscrete_wbTec_well_balanced`, `semiDiscrete_cell_totalEnergy_conservation`,
  `semiDiscrete_cell_totalEnergy_conservation_potentialDeriv`,
  `semiDiscrete_global_totalEnergy_balance`, `semiDiscrete_global_totalEnergy_conservation`.
* **Errata disproof & non-stationary witness**: `tecWitnessState`, `tecWitnessDeriv`,
  `tecWitnessTraj`, `tecWitness_flux_props`, `propSemi_paper_sign_error_counterexample`.

## Source correspondence

* §3.5.1 (`eq:conservative-source-term-3`, `eq:semi-discrete-scheme`, `eq:source-term-new`,
  `prop-semi`, ll. 589–654): `tecEnergySourceCell`, `polyTimeDeriv`, `brokenPolyTimeDeriv`,
  `wbTecSpatialOpCell`, `SatisfiesWBTECSemiDiscreteDG`, `semiDiscrete_wbTec_well_balanced`,
  `semiDiscrete_cell_totalEnergy_conservation`,
  `semiDiscrete_cell_totalEnergy_conservation_potentialDeriv`,
  `semiDiscrete_global_totalEnergy_balance`, `semiDiscrete_global_totalEnergy_conservation`,
  `propSemi_paper_sign_error_counterexample`.

## Formalization Notes

* In §3.5.1 (`prop-semi`, `mnras_body.tex` ll. 616–617), the gravitational flux boundary term prints
  `-(1 / (8πG)) (Φ ∂_t(∂_r Φ) - ∂_t Φ ∂_r Φ) r^2` instead of `+`; repaired in
  `semiDiscrete_cell_totalEnergy_conservation` and
  `semiDiscrete_cell_totalEnergy_conservation_potentialDeriv`, and refuted on the physically
  admissible non-stationary trajectory `tecWitnessTraj` in
  `propSemi_paper_sign_error_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2205_04448

open Filter MeasureTheory Set NumericalAnalysis.DiscontinuousGalerkin
open scoped Polynomial Matrix Topology Interval

/-! ### Algebraic, broken-polynomial, and integrability infrastructure -/

private lemma poly_eval_cont (p : ℝ[X]) : Continuous fun r : ℝ ↦ p.eval r :=
  continuous_iff_continuousAt.mpr fun r ↦ (p.hasDerivAt r).continuousAt

/-- Telescoping sum of face differences `∑ j : Fin N, (W (j + 1) - W j) = W N - W 0`. -/
theorem fin_sum_sub_faces {N : ℕ} (W : Fin (N + 1) → ℝ) :
    (∑ j : Fin N, (W j.succ - W j.castSucc)) = W (Fin.last N) - W 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show (∑ j : Fin n, (W j.castSucc.succ - W j.castSucc.castSucc)) =
      ∑ j : Fin n, (W j.succ.castSucc - W j.castSucc.castSucc) from rfl,
      ih (fun k : Fin (n + 1) ↦ W k.castSucc)]
    change W (Fin.last n).castSucc - W 0 + (W (Fin.last (n + 1)) - W (Fin.last n).castSucc) = _
    ring

private lemma validRadialPoissonBC_zero_of {N : ℕ} {x : Fin (N + 1) → ℝ} {g0 : ℝ}
    (hbc : ValidRadialPoissonBC x g0) : ValidRadialPoissonBC x 0 := by
  rw [validRadialPoissonBC_iff] at hbc ⊢; rcases hbc with ⟨hx0, _⟩ | hpos
  exacts [Or.inl ⟨hx0, rfl⟩, Or.inr hpos]

private lemma finset_sum_linear {ι : Type*} {α : Type*} [AddCommMonoid α] {P : α → Prop} {L : α → ℝ}
    (hPs : ∀ (t : Finset ι) (g : ι → α), (∀ i ∈ t, P (g i)) → P (∑ i ∈ t, g i))
    (h0 : L 0 = 0) (hadd : ∀ a b, P a → P b → L (a + b) = L a + L b) (s : Finset ι) (f : ι → α)
    (hf : ∀ i ∈ s, P (f i)) : L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd _ _ (hf a (Finset.mem_insert_self a s))
      (hPs s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Additivity in the test polynomial `p` of `∫ r in a..b, f r * p.eval r * r ^ 2`. -/
theorem integral_r_sq_poly_add {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn (fun r ↦ f r * r ^ 2) (Icc a b)) (p q : ℝ[X]) :
    (∫ r in a..b, f r * (p + q).eval r * r ^ 2) =
      (∫ r in a..b, f r * p.eval r * r ^ 2) + ∫ r in a..b, f r * q.eval r * r ^ 2 := by
  have hi : ∀ s : ℝ[X], IntervalIntegrable (fun r ↦ f r * s.eval r * r ^ 2) volume a b := fun s ↦
    ((hf.mul (poly_eval_cont s).continuousOn).congr fun r _ ↦ by
      change f r * s.eval r * r ^ 2 = (f r * r ^ 2) * s.eval r; ring).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add (hi p) (hi q)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [Polynomial.eval_add]; ring

/-- Homogeneity in the test polynomial `p` of `∫ r in a..b, f r * p.eval r * r ^ 2`. -/
theorem integral_r_sq_poly_smul {a b : ℝ} (f : ℝ → ℝ) (c : ℝ) (p : ℝ[X]) :
    (∫ r in a..b, f r * (c • p).eval r * r ^ 2) = c * ∫ r in a..b, f r * p.eval r * r ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    simp only [Polynomial.eval_smul, smul_eq_mul]; ring

private lemma poly_eq_sum_smul {k : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ k) :
    p = ∑ m ∈ Finset.range (k + 1), (p.coeff m) • (Polynomial.X ^ m : ℝ[X]) := by
  simpa only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul] using
    Polynomial.as_sum_range' p (k + 1)
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)))

private lemma poly_degreeLE_zero_eq_C {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 0) (a : ℝ) :
    p = Polynomial.C (p.eval a) := by
  have h : p = Polynomial.C (p.coeff 0) := by
    simpa [Polynomial.smul_eq_C_mul] using poly_eq_sum_smul (k := 0) hp
  conv_rhs => rw [h]; simp only [Polynomial.eval_C]
  exact h

private noncomputable def singlePolyBroken {N : ℕ} (j : Fin N) (m : ℕ) : Fin N → ℝ[X] :=
  fun j' ↦ if j' = j then Polynomial.X ^ m else 0

private lemma isBrokenPoly_singlePolyBroken {N k : ℕ} (j : Fin N) {m : ℕ} (hm : m ≤ k) :
    IsBrokenPoly k (singlePolyBroken j m) := fun j' ↦ by
  dsimp only [singlePolyBroken]; split_ifs
  · exact Polynomial.mem_degreeLE.mpr ((Polynomial.degree_X_pow_le m).trans (by exact_mod_cast hm))
  · exact Submodule.zero_mem _

private lemma isBrokenPoly_sum {ι : Type*} {N k : ℕ} (t : Finset ι) (g : ι → Fin N → ℝ[X])
    (hg : ∀ i ∈ t, IsBrokenPoly k (g i)) : IsBrokenPoly k (∑ i ∈ t, g i) := fun j ↦ by
  simp only [Finset.sum_apply]; exact Submodule.sum_mem _ fun i hi ↦ hg i hi j

private lemma linear_brokenPoly_eval_sum {N k : ℕ} {L : (Fin N → ℝ[X]) → ℝ} (h0 : L 0 = 0)
    (hadd : ∀ a b, IsBrokenPoly k a → IsBrokenPoly k b → L (a + b) = L a + L b)
    (hsmul : ∀ c a, IsBrokenPoly k a → L (c • a) = c * L a) {ρ : Fin N → ℝ[X]}
    (hρ : IsBrokenPoly k ρ) :
    L ρ = ∑ j : Fin N, ∑ m ∈ Finset.range (k + 1), (ρ j).coeff m * L (singlePolyBroken j m) := by
  conv_lhs => rw [show ρ = ∑ j : Fin N, ∑ m ∈ Finset.range (k + 1),
      ((ρ j).coeff m) • singlePolyBroken j m by
    ext j : 1; simp only [Finset.sum_apply, Pi.smul_apply, singlePolyBroken]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; exact poly_eq_sum_smul (hρ j)
    · intro j' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ j) h]
  rw [finset_sum_linear (isBrokenPoly_sum (ι := Fin N)) h0 hadd Finset.univ _ fun j _ ↦
    isBrokenPoly_sum _ _ fun m hm ↦
      (isBrokenPoly_singlePolyBroken j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).smul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finset_sum_linear (isBrokenPoly_sum (ι := ℕ)) h0 hadd (Finset.range (k + 1)) _ fun m hm ↦
    (isBrokenPoly_singlePolyBroken j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).smul _]
  exact Finset.sum_congr rfl fun m hm ↦
    hsmul _ _ (isBrokenPoly_singlePolyBroken j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))

/-- Linear functional on `Polynomial.degreeLE ℝ k` defined from values on `{1, X, …, X^k}`. -/
noncomputable def polyLin (k : ℕ) (F : ℝ[X] → ℝ) : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ where
  toFun q := ∑ m ∈ Finset.range (k + 1), q.1.coeff m * F (Polynomial.X ^ m)
  map_add' _ _ := by simp only [Submodule.coe_add, Polynomial.coeff_add, add_mul,
    Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [SetLike.val_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    RingHom.id_apply, Finset.mul_sum, mul_assoc]

lemma polyLin_def (k : ℕ) (F : ℝ[X] → ℝ) (q : Polynomial.degreeLE ℝ k) :
    polyLin k F q = ∑ m ∈ Finset.range (k + 1), q.1.coeff m * F (Polynomial.X ^ m) := rfl

/-- Evaluation of `polyLin k F` matches `F` on `Polynomial.degreeLE ℝ k` whenever `F` is linear
on `Polynomial.degreeLE ℝ k`. -/
theorem polyLin_apply_eq {k : ℕ} {F : ℝ[X] → ℝ} (h0 : F 0 = 0)
    (hadd : ∀ p q, p ∈ Polynomial.degreeLE ℝ k → q ∈ Polynomial.degreeLE ℝ k →
      F (p + q) = F p + F q)
    (hsmul : ∀ (c : ℝ) p, p ∈ Polynomial.degreeLE ℝ k → F (c • p) = c * F p)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ k) : polyLin k F ⟨q, hq⟩ = F q := by
  have hXm : ∀ m ∈ Finset.range (k + 1), (Polynomial.X ^ m : ℝ[X]) ∈ Polynomial.degreeLE ℝ k :=
    fun m hm ↦ Polynomial.mem_degreeLE.mpr ((Polynomial.degree_X_pow_le m).trans
      (by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))
  rw [polyLin_def]; conv_rhs => rw [poly_eq_sum_smul hq]
  rw [finset_sum_linear (fun _ _ hg ↦ Submodule.sum_mem _ hg) h0 hadd (Finset.range (k + 1)) _
    fun m hm ↦ Submodule.smul_mem _ _ (hXm m hm)]
  exact Finset.sum_congr rfl fun m hm ↦ (hsmul _ _ (hXm m hm)).symm

/-- Single-component, single-cell broken vector polynomial placing `p` in component `i`, cell `j`
and `0` elsewhere. -/
noncomputable def singleComp {N : ℕ} (i : Fin 3) (j : Fin N) (p : ℝ[X]) :
    Fin 3 → Fin N → ℝ[X] := fun i' j' ↦ if i' = i ∧ j' = j then p else 0

lemma singleComp_def {N : ℕ} (i : Fin 3) (j : Fin N) (p : ℝ[X]) :
    singleComp i j p = fun i' j' ↦ if i' = i ∧ j' = j then p else 0 := rfl

@[simp, grind =] lemma singleComp_apply {N : ℕ} (i : Fin 3) (j : Fin N) (p : ℝ[X]) (i' : Fin 3)
    (j' : Fin N) : singleComp i j p i' j' = if i' = i ∧ j' = j then p else 0 := rfl

/-- `singleComp i j p` belongs to `IsVectorBrokenPoly k` whenever `p ∈ Polynomial.degreeLE ℝ k`. -/
theorem isVectorBrokenPoly_singleComp {N k : ℕ} (i : Fin 3) (j : Fin N) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ k) : IsVectorBrokenPoly k (singleComp i j p) := fun i' j' ↦ by
  rw [singleComp_apply]; split_ifs; exacts [hp, Submodule.zero_mem _]

/-- `wbMomentumSourceCell` vanishes on the zero test polynomial. -/
@[simp, grind =] theorem wbMomentumSourceCell_zero {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    wbMomentumSourceCell k γ G θ x g0 uh j 0 = 0 := by
  rw [wbMomentumSourceCell_def, wbSourceCorrectionCell_def]; simp

private lemma continuousOn_statePressure_cell {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ)
    {uh : Fin 3 → Fin N → ℝ[X]} {j : Fin N}
    (hreg : (∀ r ∈ meshCell x j, (uh 0 j).eval r ≠ 0) ∨ uh 1 j = 0) :
    ContinuousOn (fun r ↦ statePressure γ (evalVectorCell uh j r)) (meshCell x j) := by
  rcases hreg with hρ | hm
  · exact continuousOn_const.mul ((poly_eval_cont (uh 2 j)).continuousOn.sub
      (((poly_eval_cont (uh 1 j)).pow 2).continuousOn.div
        (continuousOn_const.mul (poly_eval_cont (uh 0 j)).continuousOn)
        fun r hr ↦ mul_ne_zero two_ne_zero (hρ r hr)))
  · have hf : (fun r ↦ statePressure γ (evalVectorCell uh j r)) =
        fun r ↦ (γ - 1) * (uh 2 j).eval r := funext fun _ ↦ by
      simp [statePressure_def, stateInternalEnergy_def, hm]
    rw [hf]; exact continuousOn_const.mul (poly_eval_cont (uh 2 j)).continuousOn

private lemma continuousOn_eulerFlux_cell {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ)
    {uh : Fin 3 → Fin N → ℝ[X]} {j : Fin N}
    (hreg : (∀ r ∈ meshCell x j, (uh 0 j).eval r ≠ 0) ∨ uh 1 j = 0) (i : Fin 3) :
    ContinuousOn (fun r ↦ eulerFlux γ (evalVectorCell uh j r) i) (meshCell x j) := by
  have hp := continuousOn_statePressure_cell γ x hreg; fin_cases i
  · exact (poly_eval_cont (uh 1 j)).continuousOn
  · change ContinuousOn (fun r ↦ eulerFlux γ (evalVectorCell uh j r) 1) (meshCell x j)
    rcases hreg with hρ | hm
    · exact (((poly_eval_cont (uh 1 j)).pow 2).continuousOn.div
        (poly_eval_cont (uh 0 j)).continuousOn hρ).add hp
    · have hf : (fun r ↦ eulerFlux γ (evalVectorCell uh j r) 1) =
          fun r ↦ statePressure γ (evalVectorCell uh j r) := funext fun _ ↦ by
        simp [eulerFlux_apply_one, hm]
      rw [hf]; exact hp
  · change ContinuousOn (fun r ↦ eulerFlux γ (evalVectorCell uh j r) 2) (meshCell x j)
    rcases hreg with hρ | hm
    · exact ((poly_eval_cont (uh 2 j)).continuousOn.add hp).mul
        ((poly_eval_cont (uh 1 j)).continuousOn.div (poly_eval_cont (uh 0 j)).continuousOn hρ)
    · have hf : (fun r ↦ eulerFlux γ (evalVectorCell uh j r) 2) = fun _ ↦ 0 := funext fun _ ↦ by
        simp [eulerFlux_apply_two, hm]
      rw [hf]; exact continuousOn_const

/-- Evaluation of `dgFluxCell` on a single-component test function `singleComp i j s`. -/
theorem dgFluxCell_singleComp_eq {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (fhat : Fin (N + 1) → Fin 3 → ℝ) (i : Fin 3) (j : Fin N)
    (s : ℝ[X]) :
    dgFluxCell γ x uh fhat j (singleComp i j s) =
      -(x j.succ) ^ 2 * (fhat j.succ i * s.eval (x j.succ)) +
        (x j.castSucc) ^ 2 * (fhat j.castSucc i * s.eval (x j.castSucc)) +
        ∫ r in x j.castSucc..x j.succ,
          eulerFlux γ (evalVectorCell uh j r) i * (Polynomial.derivative s).eval r * r ^ 2 := by
  have hv : (∫ r in x j.castSucc..x j.succ, (eulerFlux γ (evalVectorCell uh j r) ⬝ᵥ fun i' ↦
      (Polynomial.derivative (singleComp i j s i' j)).eval r) * r ^ 2) = ∫ r in x j.castSucc..
      x j.succ, eulerFlux γ (evalVectorCell uh j r) i * (Polynomial.derivative s).eval r * r ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ by
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, singleComp]
  rw [dgFluxCell_def, hv]; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, singleComp]

/-- Componentwise decomposition of `dgFluxCell` into `singleComp` test functions. -/
theorem dgFluxCell_eq_sum_singleComp {N : ℕ} (γ : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {uh : Fin 3 → Fin N → ℝ[X]} {j : Fin N}
    (hreg : (∀ r ∈ meshCell x j, (uh 0 j).eval r ≠ 0) ∨ uh 1 j = 0)
    (fhat : Fin (N + 1) → Fin 3 → ℝ) (v : Fin 3 → Fin N → ℝ[X]) :
    dgFluxCell γ x uh fhat j v =
      ∑ i : Fin 3, dgFluxCell γ x uh fhat j (singleComp i j (v i j)) := by
  have hint : ∀ i : Fin 3, IntervalIntegrable (fun r ↦ eulerFlux γ (evalVectorCell uh j r) i *
      (Polynomial.derivative (v i j)).eval r * r ^ 2) volume (x j.castSucc) (x j.succ) := fun i ↦
    (((continuousOn_eulerFlux_cell γ x hreg i).mul
      (poly_eval_cont (Polynomial.derivative (v i j))).continuousOn).mul
      (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc (hx.le_succ j)
  rw [dgFluxCell_def, intervalIntegral.integral_congr (g := fun r ↦ ∑ i : Fin 3,
      eulerFlux γ (evalVectorCell uh j r) i * (Polynomial.derivative (v i j)).eval r * r ^ 2)
      fun _ _ ↦ by simp [dotProduct, Fin.sum_univ_three]; ring,
    intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
  simp_rw [dgFluxCell_singleComp_eq]; simp only [Fin.sum_univ_three, dotProduct,
    vectorRightTrace_apply, vectorLeftTrace_apply, cellRightTrace_apply, cellLeftTrace_apply]; ring

/-- Additivity of `dgFluxCell` in a single-component test polynomial. -/
theorem dgFluxCell_singleComp_add {N : ℕ} (γ : ℝ) {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    {uh : Fin 3 → Fin N → ℝ[X]} {j : Fin N}
    (hreg : (∀ r ∈ meshCell x j, (uh 0 j).eval r ≠ 0) ∨ uh 1 j = 0)
    (fhat : Fin (N + 1) → Fin 3 → ℝ) (i : Fin 3) (p q : ℝ[X]) :
    dgFluxCell γ x uh fhat j (singleComp i j (p + q)) =
      dgFluxCell γ x uh fhat j (singleComp i j p) +
        dgFluxCell γ x uh fhat j (singleComp i j q) := by
  simp_rw [dgFluxCell_singleComp_eq]; rw [map_add, integral_r_sq_poly_add (hx.le_succ j)
    ((continuousOn_eulerFlux_cell γ x hreg i).mul (continuous_pow 2).continuousOn)]
  simp only [Polynomial.eval_add]; ring

/-- Homogeneity of `dgFluxCell` in a single-component test polynomial. -/
theorem dgFluxCell_singleComp_smul {N : ℕ} (γ : ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (fhat : Fin (N + 1) → Fin 3 → ℝ) (i : Fin 3) (j : Fin N)
    (c : ℝ) (p : ℝ[X]) :
    dgFluxCell γ x uh fhat j (singleComp i j (c • p)) =
      c * dgFluxCell γ x uh fhat j (singleComp i j p) := by
  simp_rw [dgFluxCell_singleComp_eq]; rw [map_smul, integral_r_sq_poly_smul]
  simp only [Polynomial.eval_smul, smul_eq_mul]; ring

/-- Additivity of `wbMomentumSourceCell` in the test polynomial `ψ`. -/
theorem wbMomentumSourceCell_add {N k : ℕ} (γ G : ℝ) (θ : ℝ → ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0)
    {uh : Fin 3 → Fin N → ℝ[X]} (huh0 : IsBrokenPoly k (uh 0)) {j : Fin N}
    (hreg : (∀ r ∈ meshCell x j, (uh 0 j).eval r ≠ 0) ∨ uh 1 j = 0) (ψ₁ ψ₂ : ℝ[X]) :
    wbMomentumSourceCell k γ G θ x g0 uh j (ψ₁ + ψ₂) =
      wbMomentumSourceCell k γ G θ x g0 uh j ψ₁ + wbMomentumSourceCell k γ G θ x g0 uh j ψ₂ := by
  have hsub : meshCell x j ⊆ Icc (x 0) (x (Fin.last N)) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hsrc : ∀ (v : Fin 3 → Fin N → ℝ[X]),
      ContinuousOn (fun r ↦ statePressure γ (evalVectorCell v j r)) (meshCell x j) →
      ContinuousOn (discretePotentialDeriv G x g0 (v 0)) (meshCell x j) →
      ContinuousOn (fun r ↦ (2 * statePressure γ (evalVectorCell v j r) / r -
        (v 0 j).eval r * discretePotentialDeriv G x g0 (v 0) r) * r ^ 2) (meshCell x j) := by
    intro v hvp hΦc
    have hf : (fun r ↦ (2 * statePressure γ (evalVectorCell v j r) / r - (v 0 j).eval r *
        discretePotentialDeriv G x g0 (v 0) r) * r ^ 2) = fun r ↦ 2 * statePressure γ
        (evalVectorCell v j r) * r - (v 0 j).eval r * discretePotentialDeriv G x g0 (v 0) r *
        r ^ 2 := funext fun r ↦ by
      by_cases hr0 : r = 0
      · subst hr0; simp
      · field_simp [hr0]
    rw [hf]; exact ((continuousOn_const.mul hvp).mul continuousOn_id).sub
      (((poly_eval_cont (v 0 j)).continuousOn.mul hΦc).mul (continuous_pow 2).continuousOn)
  have hpe : ContinuousOn (fun r ↦ statePressure γ (evalVectorCell (equilibriumProj k γ G θ x uh)
      j r)) (meshCell x j) :=
    continuousOn_statePressure_cell γ x (Or.inr (by rw [equilibriumProj_one_eq_zero]; rfl))
  simp_rw [wbMomentumSourceCell_def, wbSourceCorrectionCell_def]
  rw [integral_r_sq_poly_add (hx.le_succ j) (hsrc uh (continuousOn_statePressure_cell γ x hreg)
      ((continuousOn_discretePotentialDeriv G hx hbc huh0).mono hsub)),
    map_add, integral_r_sq_poly_add (hx.le_succ j) (hpe.mul (continuous_pow 2).continuousOn),
    integral_r_sq_poly_add (hx.le_succ j) (hsrc (equilibriumProj k γ G θ x uh) hpe
      ((continuousOn_discretePotentialDeriv G hx hbc
        ((isVectorBrokenPoly_equilibriumProj k γ G θ x uh) 0)).mono hsub))]
  simp only [Polynomial.eval_add]; ring

/-- Homogeneity of `wbMomentumSourceCell` in the test polynomial `ψ`. -/
theorem wbMomentumSourceCell_smul {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (g0 : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (c : ℝ) (ψ : ℝ[X]) :
    wbMomentumSourceCell k γ G θ x g0 uh j (c • ψ) =
      c * wbMomentumSourceCell k γ G θ x g0 uh j ψ := by
  simp_rw [wbMomentumSourceCell_def, wbSourceCorrectionCell_def]
  rw [integral_r_sq_poly_smul, map_smul, integral_r_sq_poly_smul, integral_r_sq_poly_smul]
  simp only [Polynomial.eval_smul, smul_eq_mul]; ring

/-- Additive splitting of `cellTotalEnergy` into fluid energy and gravitational potential energy. -/
theorem cellTotalEnergy_eq_split {N k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ) {uh : Fin 3 → Fin N → ℝ[X]}
    (hρ : IsBrokenPoly k (uh 0)) (j : Fin N) :
    cellTotalEnergy G x g0 ΦR uh j =
      (∫ r in x j.castSucc..x j.succ, (uh 2 j).eval r * r ^ 2) +
        (1 / 2 : ℝ) * ∫ r in x j.castSucc..x j.succ,
          (uh 0 j).eval r * discretePotential G x g0 ΦR (uh 0) r * r ^ 2 := by
  have hsub : meshCell x j ⊆ Icc (x 0) (x (Fin.last N)) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have h1 : IntervalIntegrable (fun r ↦ (uh 2 j).eval r * r ^ 2) volume (x j.castSucc) (x j.succ) :=
    ((poly_eval_cont _).mul (continuous_pow 2)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r ↦ (uh 0 j).eval r * discretePotential G x g0 ΦR (uh 0) r *
      r ^ 2) volume (x j.castSucc) (x j.succ) :=
    (((poly_eval_cont _).continuousOn.mul
      ((continuousOn_discretePotential G hx hbc ΦR hρ).mono hsub)).mul
      (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc (hx.le_succ j)
  rw [cellTotalEnergy_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h1 (h2.const_mul _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-! ### §3.5.1 Semi-discrete WB+TEC scheme and repaired local/global total energy conservation -/

section SemiDiscreteWBTEC

variable {N : ℕ}

/-- Total-energy-conserving cellwise energy source term
$s_j^{[3],\mathrm{tec}}(\boldsymbol{u}_h, \hat{\boldsymbol{f}}^*, \dot{\rho}_h, \Phi, \delta)$. -/
noncomputable def tecEnergySourceCell (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (fhat : Fin (N + 1) → Fin 3 → ℝ) (ρdot : Fin N → ℝ[X]) (Φ : ℝ → ℝ) (j : Fin N) (δ : ℝ[X]) :
    ℝ :=
  -((x j.succ) ^ 2 * fhat j.succ 0 * Φ (x j.succ) * δ.eval (x j.succ) -
      (x j.castSucc) ^ 2 * fhat j.castSucc 0 * Φ (x j.castSucc) * δ.eval (x j.castSucc)) -
    (∫ r in x j.castSucc..x j.succ, (ρdot j).eval r * Φ r * δ.eval r * r ^ 2) +
    ∫ r in x j.castSucc..x j.succ, (uh 1 j).eval r * Φ r * (Polynomial.derivative δ).eval r * r ^ 2

lemma tecEnergySourceCell_def (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (fhat : Fin (N + 1) → Fin 3 → ℝ) (ρdot : Fin N → ℝ[X]) (Φ : ℝ → ℝ) (j : Fin N) (δ : ℝ[X]) :
    tecEnergySourceCell x uh fhat ρdot Φ j δ =
      -((x j.succ) ^ 2 * fhat j.succ 0 * Φ (x j.succ) * δ.eval (x j.succ) -
          (x j.castSucc) ^ 2 * fhat j.castSucc 0 * Φ (x j.castSucc) * δ.eval (x j.castSucc)) -
        (∫ r in x j.castSucc..x j.succ, (ρdot j).eval r * Φ r * δ.eval r * r ^ 2) +
        ∫ r in x j.castSucc..x j.succ,
          (uh 1 j).eval r * Φ r * (Polynomial.derivative δ).eval r * r ^ 2 := rfl

@[simp, grind =] theorem tecEnergySourceCell_zero (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (fhat : Fin (N + 1) → Fin 3 → ℝ) (ρdot : Fin N → ℝ[X]) (Φ : ℝ → ℝ) (j : Fin N) :
    tecEnergySourceCell x uh fhat ρdot Φ j 0 = 0 := by simp [tecEnergySourceCell_def]

/-- For $\delta = 1$, the derivative integral in `tecEnergySourceCell` vanishes identically. -/
theorem tecEnergySourceCell_one (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (fhat : Fin (N + 1) → Fin 3 → ℝ) (ρdot : Fin N → ℝ[X]) (Φ : ℝ → ℝ) (j : Fin N) :
    tecEnergySourceCell x uh fhat ρdot Φ j 1 =
      -((x j.succ) ^ 2 * fhat j.succ 0 * Φ (x j.succ) -
          (x j.castSucc) ^ 2 * fhat j.castSucc 0 * Φ (x j.castSucc)) -
        ∫ r in x j.castSucc..x j.succ, (ρdot j).eval r * Φ r * r ^ 2 := by
  simp [tecEnergySourceCell_def]

/-- When interface mass fluxes, density time rate, and cell momentum vanish, `tecEnergySourceCell`
vanishes for every test polynomial $\delta$. -/
theorem tecEnergySourceCell_eq_zero_of_static (x : Fin (N + 1) → ℝ) {uh : Fin 3 → Fin N → ℝ[X]}
    {fhat : Fin (N + 1) → Fin 3 → ℝ} {ρdot : Fin N → ℝ[X]} (Φ : ℝ → ℝ) {j : Fin N}
    (hfL : fhat j.castSucc 0 = 0) (hfR : fhat j.succ 0 = 0) (hρ : ρdot j = 0) (hm : uh 1 j = 0)
    (δ : ℝ[X]) : tecEnergySourceCell x uh fhat ρdot Φ j δ = 0 := by
  simp [tecEnergySourceCell_def, hfL, hfR, hρ, hm]

/-- Additivity of `tecEnergySourceCell` in the test polynomial `δ`. -/
theorem tecEnergySourceCell_add {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x)
    (uh : Fin 3 → Fin N → ℝ[X]) (fhat : Fin (N + 1) → Fin 3 → ℝ) (ρdot : Fin N → ℝ[X])
    {Φ : ℝ → ℝ} {j : Fin N} (hΦ : ContinuousOn Φ (meshCell x j)) (δ₁ δ₂ : ℝ[X]) :
    tecEnergySourceCell x uh fhat ρdot Φ j (δ₁ + δ₂) =
      tecEnergySourceCell x uh fhat ρdot Φ j δ₁ + tecEnergySourceCell x uh fhat ρdot Φ j δ₂ := by
  have hc : ∀ p : ℝ[X], ContinuousOn (fun r ↦ p.eval r * Φ r * r ^ 2) (meshCell x j) := fun p ↦
    ((poly_eval_cont p).continuousOn.mul hΦ).mul (continuous_pow 2).continuousOn
  simp_rw [tecEnergySourceCell_def]; rw [integral_r_sq_poly_add (hx.le_succ j) (hc (ρdot j)),
    map_add, integral_r_sq_poly_add (hx.le_succ j) (hc (uh 1 j))]
  simp only [Polynomial.eval_add]; ring

/-- Homogeneity of `tecEnergySourceCell` in the test polynomial `δ`. -/
theorem tecEnergySourceCell_smul (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X])
    (fhat : Fin (N + 1) → Fin 3 → ℝ) (ρdot : Fin N → ℝ[X]) (Φ : ℝ → ℝ) (j : Fin N) (c : ℝ)
    (δ : ℝ[X]) :
    tecEnergySourceCell x uh fhat ρdot Φ j (c • δ) =
      c * tecEnergySourceCell x uh fhat ρdot Φ j δ := by
  simp_rw [tecEnergySourceCell_def]
  rw [integral_r_sq_poly_smul, map_smul, integral_r_sq_poly_smul]
  simp only [Polynomial.eval_smul, smul_eq_mul]; ring

/-- Coefficientwise time derivative $\partial_t p(t) = \sum_{m=0}^k \frac{\mathrm{d}}{\mathrm{d}t}
(\mathrm{coeff}_m\,p(t))\,X^m$ of a time-dependent polynomial of degree at most $k$. -/
noncomputable def polyTimeDeriv (k : ℕ) (p : ℝ → ℝ[X]) (t : ℝ) : ℝ[X] :=
  ∑ m ∈ Finset.range (k + 1), Polynomial.C (deriv (fun τ ↦ (p τ).coeff m) t) * Polynomial.X ^ m

lemma polyTimeDeriv_def (k : ℕ) (p : ℝ → ℝ[X]) (t : ℝ) :
    polyTimeDeriv k p t = ∑ m ∈ Finset.range (k + 1),
      Polynomial.C (deriv (fun τ ↦ (p τ).coeff m) t) * Polynomial.X ^ m := rfl

/-- `polyTimeDeriv k p t` lies in `Polynomial.degreeLE ℝ k`. -/
theorem polyTimeDeriv_mem_degreeLE (k : ℕ) (p : ℝ → ℝ[X]) (t : ℝ) :
    polyTimeDeriv k p t ∈ Polynomial.degreeLE ℝ k := by
  rw [polyTimeDeriv_def]; refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Polynomial.mem_degreeLE.mpr ((Polynomial.degree_X_pow_le m).trans
    (by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))))

@[simp] theorem polyTimeDeriv_const (k : ℕ) (q : ℝ[X]) (t : ℝ) :
    polyTimeDeriv k (fun _ ↦ q) t = 0 := by simp [polyTimeDeriv_def]

/-- Cellwise coefficient time derivative $\partial_t \rho_h(t)$ of a broken polynomial field. -/
noncomputable def brokenPolyTimeDeriv (k : ℕ) (ρ : ℝ → Fin N → ℝ[X]) (t : ℝ) : Fin N → ℝ[X] :=
  fun j ↦ polyTimeDeriv k (fun τ ↦ ρ τ j) t

lemma brokenPolyTimeDeriv_def (k : ℕ) (ρ : ℝ → Fin N → ℝ[X]) (t : ℝ) :
    brokenPolyTimeDeriv k ρ t = fun j ↦ polyTimeDeriv k (fun τ ↦ ρ τ j) t := rfl

@[simp, grind =] lemma brokenPolyTimeDeriv_apply (k : ℕ) (ρ : ℝ → Fin N → ℝ[X]) (t : ℝ)
    (j : Fin N) : brokenPolyTimeDeriv k ρ t j = polyTimeDeriv k (fun τ ↦ ρ τ j) t := rfl

/-- `brokenPolyTimeDeriv k ρ t` belongs to `IsBrokenPoly k`. -/
theorem isBrokenPoly_brokenPolyTimeDeriv (k : ℕ) (ρ : ℝ → Fin N → ℝ[X]) (t : ℝ) :
    IsBrokenPoly k (brokenPolyTimeDeriv k ρ t) :=
  fun j ↦ polyTimeDeriv_mem_degreeLE k (fun τ ↦ ρ τ j) t

@[simp] theorem brokenPolyTimeDeriv_const (k : ℕ) (ρ₀ : Fin N → ℝ[X]) (t : ℝ) :
    brokenPolyTimeDeriv k (fun _ ↦ ρ₀) t = 0 := by ext j : 1; simp [brokenPolyTimeDeriv_apply]

/-- Exact time derivative of `τ ↦ (p τ).eval r` when `p τ ∈ Polynomial.degreeLE ℝ k` and each
coefficient of order `≤ k` is differentiable at `t`. -/
theorem hasDerivAt_eval_of_coeff_diff {k : ℕ} {p : ℝ → ℝ[X]} {t : ℝ}
    (hp_deg : ∀ τ, p τ ∈ Polynomial.degreeLE ℝ k)
    (hp_diff : ∀ m ≤ k, DifferentiableAt ℝ (fun τ ↦ (p τ).coeff m) t) (r : ℝ) :
    HasDerivAt (fun τ ↦ (p τ).eval r) ((polyTimeDeriv k p t).eval r) t := by
  have hrhs : (polyTimeDeriv k p t).eval r =
      ∑ m ∈ Finset.range (k + 1), deriv (fun τ ↦ (p τ).coeff m) t * r ^ m := by
    simp [polyTimeDeriv_def, Polynomial.eval_finsetSum]
  rw [show (fun τ ↦ (p τ).eval r) = fun τ ↦ ∑ m ∈ Finset.range (k + 1), (p τ).coeff m * r ^ m from
    funext fun τ ↦ Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp (hp_deg τ)))) r, hrhs]
  exact HasDerivAt.fun_sum fun m hm ↦
    (hp_diff m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).hasDerivAt.mul_const (r ^ m)

private lemma coeff_polyTimeDeriv {k : ℕ} (p : ℝ → ℝ[X]) (t : ℝ) {m : ℕ} (hm : m ≤ k) :
    (polyTimeDeriv k p t).coeff m = deriv (fun τ ↦ (p τ).coeff m) t := by
  rw [polyTimeDeriv_def, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single m]
  · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro n _ hnm
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hnm.symm]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) h

private lemma linear_brokenPoly_hasDerivAt {k : ℕ} {L : (Fin N → ℝ[X]) → ℝ} (h0 : L 0 = 0)
    (hadd : ∀ a b, IsBrokenPoly k a → IsBrokenPoly k b → L (a + b) = L a + L b)
    (hsmul : ∀ c a, IsBrokenPoly k a → L (c • a) = c * L a)
    {ρ : ℝ → Fin N → ℝ[X]} {t : ℝ} (hρ_deg : ∀ τ, IsBrokenPoly k (ρ τ))
    (hρ_diff : ∀ j : Fin N, ∀ m ≤ k, DifferentiableAt ℝ (fun τ ↦ (ρ τ j).coeff m) t) :
    HasDerivAt (fun τ ↦ L (ρ τ)) (L (brokenPolyTimeDeriv k ρ t)) t := by
  rw [show (fun τ ↦ L (ρ τ)) = fun τ ↦ ∑ j : Fin N, ∑ m ∈ Finset.range (k + 1),
      (ρ τ j).coeff m * L (singlePolyBroken j m) from
      funext fun τ ↦ linear_brokenPoly_eval_sum h0 hadd hsmul (hρ_deg τ),
    linear_brokenPoly_eval_sum h0 hadd hsmul (isBrokenPoly_brokenPolyTimeDeriv k ρ t)]
  refine (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun m hm ↦
    (hρ_diff j m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).hasDerivAt.mul_const
      _).congr_deriv ?_
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m hm ↦ by
    rw [brokenPolyTimeDeriv_apply, coeff_polyTimeDeriv _ t
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

private lemma discretePotential_zero_zero (G : ℝ) (x : Fin (N + 1) → ℝ) (r : ℝ) :
    discretePotential G x 0 0 (0 : Fin N → ℝ[X]) r = 0 := by
  have h0 : ∀ s, discretePotentialDeriv G x 0 (0 : Fin N → ℝ[X]) s = 0 := fun s ↦ by
    rw [discretePotentialDeriv_def, discreteGravFlux_zero]; split_ifs <;> simp
  simp [discretePotential_def, h0]

private lemma discretePotential_eq_base_add_zero {k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {ρ : Fin N → ℝ[X]} (hρ : IsBrokenPoly k ρ) {r : ℝ} (hr : r ∈ Icc (x 0) (x (Fin.last N))) :
    discretePotential G x g0 ΦR ρ r =
      discretePotential G x g0 ΦR 0 r + discretePotential G x 0 0 ρ r := by
  have hds : ∀ s, discretePotentialDeriv G x g0 ρ s =
      discretePotentialDeriv G x g0 0 s + discretePotentialDeriv G x 0 ρ s := fun s ↦ by
    by_cases hs0 : s = 0
    · subst hs0; simp
    · simp_rw [discretePotentialDeriv_def, ite_eq_right hs0]
      rw [show discreteGravFlux G x g0 (0 : Fin N → ℝ[X]) s = (x 0) ^ 2 * g0 by
        simp [discreteGravFlux_def, evalBrokenPoly_apply],
        show discreteGravFlux G x g0 ρ s = (x 0) ^ 2 * g0 + discreteGravFlux G x 0 ρ s by
          simp only [discreteGravFlux_def]; ring, add_div]
  have hsub : ∀ {g'} (hb : ValidRadialPoissonBC x g') {q : Fin N → ℝ[X]}, IsBrokenPoly k q →
      IntervalIntegrable (discretePotentialDeriv G x g' q) volume r (x (Fin.last N)) :=
    fun {_} hb {_} hq ↦ (intervalIntegrable_discretePotentialDeriv G hx hb hq).mono_set (by
      rw [uIcc_of_le hr.2, uIcc_of_le (hx.monotone (Fin.zero_le _))]
      exact Icc_subset_Icc hr.1 le_rfl)
  simp_rw [discretePotential_def]
  rw [intervalIntegral.integral_congr (g := fun s ↦ discretePotentialDeriv G x g0 0 s +
      discretePotentialDeriv G x 0 ρ s) fun s _ ↦ hds s,
    intervalIntegral.integral_add (hsub hbc (IsBrokenPoly.zero (k := k)))
      (hsub (validRadialPoissonBC_zero_of hbc) hρ)]; ring

/-- Exact time derivative of `discreteGravFlux G x g0 (ρ τ) r` at `t`. -/
theorem hasDerivAt_discreteGravFlux_time {k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (g0 : ℝ) {ρ : ℝ → Fin N → ℝ[X]} {t : ℝ}
    (hρ_deg : ∀ τ, IsBrokenPoly k (ρ τ))
    (hρ_diff : ∀ j : Fin N, ∀ m ≤ k, DifferentiableAt ℝ (fun τ ↦ (ρ τ j).coeff m) t)
    {r : ℝ} (hr : r ∈ Icc (x 0) (x (Fin.last N))) :
    HasDerivAt (fun τ ↦ discreteGravFlux G x g0 (ρ τ) r)
      (discreteGravFlux G x 0 (brokenPolyTimeDeriv k ρ t) r) t := by
  rw [show (fun τ ↦ discreteGravFlux G x g0 (ρ τ) r) = fun τ ↦ (x 0) ^ 2 * g0 +
    discreteGravFlux G x 0 (ρ τ) r from funext fun _ ↦ by simp only [discreteGravFlux_def]; ring]
  exact (linear_brokenPoly_hasDerivAt (L := fun q ↦ discreteGravFlux G x 0 q r) (by simp)
    (fun a b _ _ ↦ by simpa using discreteGravFlux_add G hx 0 0 a b hr)
    (fun c a _ ↦ by simpa using discreteGravFlux_smul G x c 0 a r) hρ_deg hρ_diff).const_add _

/-- Exact time derivative of `discretePotentialDeriv G x g0 (ρ τ) r` at `t`. -/
theorem hasDerivAt_discretePotentialDeriv_time {k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (g0 : ℝ) {ρ : ℝ → Fin N → ℝ[X]} {t : ℝ}
    (hρ_deg : ∀ τ, IsBrokenPoly k (ρ τ))
    (hρ_diff : ∀ j : Fin N, ∀ m ≤ k, DifferentiableAt ℝ (fun τ ↦ (ρ τ j).coeff m) t)
    {r : ℝ} (hr : r ∈ Icc (x 0) (x (Fin.last N))) :
    HasDerivAt (fun τ ↦ discretePotentialDeriv G x g0 (ρ τ) r)
      (discretePotentialDeriv G x 0 (brokenPolyTimeDeriv k ρ t) r) t := by
  by_cases hr0 : r = 0
  · subst hr0; simp only [discretePotentialDeriv_zero]; exact hasDerivAt_const t 0
  · rw [show (fun τ ↦ discretePotentialDeriv G x g0 (ρ τ) r) =
      fun τ ↦ discreteGravFlux G x g0 (ρ τ) r / r ^ 2 from
      funext fun _ ↦ by simp [discretePotentialDeriv_def, hr0],
      discretePotentialDeriv_def, ite_eq_right hr0]
    exact (hasDerivAt_discreteGravFlux_time G hx g0 hρ_deg hρ_diff hr).div_const (r ^ 2)

/-- Exact time derivative of `discretePotential G x g0 ΦR (ρ τ) r` (with constant `g0, ΦR`) at
`t`. -/
theorem hasDerivAt_discretePotential_time {k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {ρ : ℝ → Fin N → ℝ[X]} {t : ℝ} (hρ_deg : ∀ τ, IsBrokenPoly k (ρ τ))
    (hρ_diff : ∀ j : Fin N, ∀ m ≤ k, DifferentiableAt ℝ (fun τ ↦ (ρ τ j).coeff m) t)
    {r : ℝ} (hr : r ∈ Icc (x 0) (x (Fin.last N))) :
    HasDerivAt (fun τ ↦ discretePotential G x g0 ΦR (ρ τ) r)
      (discretePotential G x 0 0 (brokenPolyTimeDeriv k ρ t) r) t := by
  rw [show (fun τ ↦ discretePotential G x g0 ΦR (ρ τ) r) =
    fun τ ↦ discretePotential G x g0 ΦR 0 r + discretePotential G x 0 0 (ρ τ) r from
    funext fun τ ↦ discretePotential_eq_base_add_zero G hx hbc ΦR (hρ_deg τ) hr]
  exact (linear_brokenPoly_hasDerivAt (L := fun q ↦ discretePotential G x 0 0 q r)
    (discretePotential_zero_zero G x r)
    (fun a b ha hb ↦ discretePotential_add G hx (validRadialPoissonBC_zero_of hbc) ha hb hr)
    (fun c a _ ↦ discretePotential_smul G x c a r) hρ_deg hρ_diff).const_add _

private lemma integral_brokenPoly_r_sq_hasDerivAt {k : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) (j : Fin N) {p : ℝ → Fin N → ℝ[X]} {t : ℝ}
    (hp_deg : ∀ τ, IsBrokenPoly k (p τ))
    (hp_diff : ∀ j' : Fin N, ∀ m ≤ k, DifferentiableAt ℝ (fun τ ↦ (p τ j').coeff m) t) :
    HasDerivAt (fun τ ↦ ∫ r in x j.castSucc..x j.succ, (p τ j).eval r * r ^ 2)
      (∫ r in x j.castSucc..x j.succ, (brokenPolyTimeDeriv k p t j).eval r * r ^ 2) t :=
  linear_brokenPoly_hasDerivAt (L := fun q ↦ ∫ r in x j.castSucc..x j.succ, (q j).eval r * r ^ 2)
    (by simp) (fun a b _ _ ↦ by
      have hr : ∀ q : ℝ[X], (∫ r in x j.castSucc..x j.succ, q.eval r * r ^ 2) =
          ∫ r in x j.castSucc..x j.succ, (1 : ℝ) * q.eval r * r ^ 2 := fun _ ↦
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hr, hr, hr]; exact integral_r_sq_poly_add (hx.le_succ j)
        (continuousOn_const.mul (continuous_pow 2).continuousOn) (a j) (b j))
    (fun c a _ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        simp only [Pi.smul_apply, Polynomial.eval_smul, smul_eq_mul]; ring)
    hp_deg hp_diff

/-- Exact time derivative of `cellTotalEnergy G x g0 ΦR (uh τ) j` at `t`. -/
theorem hasDerivAt_cellTotalEnergy_time {k : ℕ} (G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ)
    {uh : ℝ → Fin 3 → Fin N → ℝ[X]} {t : ℝ} (huh_deg : ∀ τ, IsVectorBrokenPoly k (uh τ))
    (huh_diff : ∀ (i : Fin 3) (j' : Fin N), ∀ m ≤ k,
      DifferentiableAt ℝ (fun τ ↦ (uh τ i j').coeff m) t) (j : Fin N) :
    let ρdot := brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t
    let Edot := brokenPolyTimeDeriv k (fun τ ↦ uh τ 2) t
    let Φ := discretePotential G x g0 ΦR (uh t 0); let Φdot := discretePotential G x 0 0 ρdot
    HasDerivAt (fun τ ↦ cellTotalEnergy G x g0 ΦR (uh τ) j)
      (∫ r in x j.castSucc..x j.succ,
        ((Edot j).eval r + (1 / 2 : ℝ) * ((ρdot j).eval r * Φ r + (uh t 0 j).eval r * Φdot r)) *
          r ^ 2) t := by
  intro ρdot Edot Φ Φdot; set a := x j.castSucc; set b := x j.succ
  have hbc0 := validRadialPoissonBC_zero_of hbc; have hab := hx.le_succ j
  have hsub : Icc a b ⊆ Icc (x 0) (x (Fin.last N)) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hρ_deg : ∀ τ, IsBrokenPoly k (uh τ 0) := fun τ ↦ (huh_deg τ) 0
  have hρd := isBrokenPoly_brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t
  have hΦc := (continuousOn_discretePotential G hx hbc ΦR (hρ_deg t)).mono hsub
  have hΦdc := (continuousOn_discretePotential G hx hbc0 0 hρd).mono hsub
  have hΦ0c := (continuousOn_discretePotential G hx hbc ΦR (IsBrokenPoly.zero (k := k))).mono hsub
  have hLm : ∀ m : ℕ, HasDerivAt
      (fun τ ↦ ∫ r in a..b, r ^ (m + 2) * discretePotential G x g0 ΦR (uh τ 0) r)
      (∫ r in a..b, r ^ (m + 2) * Φdot r) t := fun m ↦ by
    have hip : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) →
        IntervalIntegrable (fun r ↦ r ^ (m + 2) * f r) volume a b :=
      fun {_} hf ↦ ((continuous_pow (m + 2)).continuousOn.mul hf).intervalIntegrable_of_Icc hab
    rw [show (fun τ ↦ ∫ r in a..b, r ^ (m + 2) * discretePotential G x g0 ΦR (uh τ 0) r) =
      fun τ ↦ (∫ r in a..b, r ^ (m + 2) * discretePotential G x g0 ΦR 0 r) +
        ∫ r in a..b, r ^ (m + 2) * discretePotential G x 0 0 (uh τ 0) r from funext fun τ ↦ by
        rw [← intervalIntegral.integral_add (hip hΦ0c)
          (hip ((continuousOn_discretePotential G hx hbc0 0 (hρ_deg τ)).mono hsub))]
        exact intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hab] at hr
          rw [discretePotential_eq_base_add_zero G hx hbc ΦR (hρ_deg τ) (hsub hr)]; ring]
    exact (linear_brokenPoly_hasDerivAt
      (L := fun q ↦ ∫ r in a..b, r ^ (m + 2) * discretePotential G x 0 0 q r)
      (by simp [discretePotential_zero_zero]) (fun u v hu hv ↦ by
        rw [← intervalIntegral.integral_add
          (hip ((continuousOn_discretePotential G hx hbc0 0 hu).mono hsub))
          (hip ((continuousOn_discretePotential G hx hbc0 0 hv).mono hsub))]
        exact intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hab] at hr; rw [discretePotential_add G hx hbc0 hu hv (hsub hr)]; ring)
      (fun c u _ ↦ by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun r _ ↦ by
          rw [discretePotential_smul G x c u r]; ring) hρ_deg (huh_diff 0)).const_add _
  have hpi_sum : ∀ {p : ℝ[X]} {f : ℝ → ℝ}, p ∈ Polynomial.degreeLE ℝ k → ContinuousOn f (Icc a b) →
      (∫ r in a..b, p.eval r * f r * r ^ 2) =
        ∑ m ∈ Finset.range (k + 1), p.coeff m * ∫ r in a..b, r ^ (m + 2) * f r :=
    fun {p f} hp hf ↦ by
      have hm : ∀ m ∈ Finset.range (k + 1), IntervalIntegrable
          (fun r ↦ p.coeff m * (r ^ (m + 2) * f r)) volume a b := fun m _ ↦
        (continuousOn_const.mul ((continuous_pow (m + 2)).continuousOn.mul
          hf)).intervalIntegrable_of_Icc hab
      rw [intervalIntegral.integral_congr (g := fun r ↦ ∑ m ∈ Finset.range (k + 1),
            p.coeff m * (r ^ (m + 2) * f r)) fun r _ ↦ by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le
            (Polynomial.mem_degreeLE.mp hp))) r, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        intervalIntegral.integral_finsetSum hm]
      exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
  have hgrav_d : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∫ r in a..b,
        (uh τ 0 j).eval r * discretePotential G x g0 ΦR (uh τ 0) r * r ^ 2)
      ((1 / 2 : ℝ) * ((∫ r in a..b, (ρdot j).eval r * Φ r * r ^ 2) +
        ∫ r in a..b, (uh t 0 j).eval r * Φdot r * r ^ 2)) t := by
    rw [show (fun τ ↦ (1 / 2 : ℝ) * ∫ r in a..b,
        (uh τ 0 j).eval r * discretePotential G x g0 ΦR (uh τ 0) r * r ^ 2) =
      fun τ ↦ (1 / 2 : ℝ) * ∑ m ∈ Finset.range (k + 1), (uh τ 0 j).coeff m *
        ∫ r in a..b, r ^ (m + 2) * discretePotential G x g0 ΦR (uh τ 0) r from
      funext fun τ ↦ congrArg ((1 / 2 : ℝ) * ·) (hpi_sum (hρ_deg τ j)
        ((continuousOn_discretePotential G hx hbc ΦR (hρ_deg τ)).mono hsub))]
    refine ((HasDerivAt.fun_sum fun m hm ↦
      (huh_diff 0 j m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).hasDerivAt.fun_mul
        (hLm m)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    congr 1; rw [hpi_sum (hρd j) hΦc, hpi_sum (hρ_deg t j) hΦdc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [brokenPolyTimeDeriv_apply, coeff_polyTimeDeriv _ t
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  have hi_pf : ∀ (p : ℝ[X]) {f : ℝ → ℝ}, ContinuousOn f (Icc a b) →
      IntervalIntegrable (fun r ↦ p.eval r * f r * r ^ 2) volume a b := fun p {_} hf ↦
    (((poly_eval_cont p).continuousOn.mul hf).mul
      (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hab
  rw [show (fun τ ↦ cellTotalEnergy G x g0 ΦR (uh τ) j) = fun τ ↦
      (∫ r in a..b, (uh τ 2 j).eval r * r ^ 2) + (1 / 2 : ℝ) * ∫ r in a..b,
        (uh τ 0 j).eval r * discretePotential G x g0 ΦR (uh τ 0) r * r ^ 2 from
      funext fun τ ↦ cellTotalEnergy_eq_split G hx hbc ΦR (hρ_deg τ) j]
  refine ((integral_brokenPoly_r_sq_hasDerivAt hx j (fun τ ↦ (huh_deg τ) 2)
    (huh_diff 2)).fun_add hgrav_d).congr_deriv ?_
  have hiE : IntervalIntegrable (fun r ↦ (Edot j).eval r * r ^ 2) volume a b :=
    ((poly_eval_cont _).mul (continuous_pow 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add (hi_pf (ρdot j) hΦc) (hi_pf (uh t 0 j) hΦdc),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hiE
      (((hi_pf (ρdot j) hΦc).add (hi_pf (uh t 0 j) hΦdc)).const_mul _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Cellwise well-balanced and total-energy-conserving spatial operator combining the DG flux,
well-balanced momentum source, and total-energy-conserving energy source. -/
noncomputable def wbTecSpatialOpCell (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (ρdot : Fin N → ℝ[X])
    (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  dgFluxCell γ x uh (wbInterfaceFlux bc k γ G θ x uh) j v +
    wbMomentumSourceCell k γ G θ x g0 uh j (v 1 j) +
    tecEnergySourceCell x uh (wbInterfaceFlux bc k γ G θ x uh) ρdot
      (discretePotential G x g0 ΦR (uh 0)) j (v 2 j)

lemma wbTecSpatialOpCell_def (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (g0 ΦR : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (ρdot : Fin N → ℝ[X]) (j : Fin N)
    (v : Fin 3 → Fin N → ℝ[X]) :
    wbTecSpatialOpCell bc k γ G θ x g0 ΦR uh ρdot j v =
      dgFluxCell γ x uh (wbInterfaceFlux bc k γ G θ x uh) j v +
        wbMomentumSourceCell k γ G θ x g0 uh j (v 1 j) +
        tecEnergySourceCell x uh (wbInterfaceFlux bc k γ G θ x uh) ρdot
          (discretePotential G x g0 ΦR (uh 0)) j (v 2 j) := rfl

/-- Predicate that a time-dependent broken polynomial field `uh` satisfies the semi-discrete
well-balanced and total-energy-conserving DG scheme at time `t`. -/
def SatisfiesWBTECSemiDiscreteDG (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (g0 ΦR : ℝ) (uh : ℝ → Fin 3 → Fin N → ℝ[X]) (t : ℝ) : Prop :=
  IsVectorBrokenPoly k (uh t) ∧
    ∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]), IsVectorBrokenPoly k v →
      deriv (fun τ ↦ ∫ r in x j.castSucc..x j.succ,
          (evalVectorCell (uh τ) j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) t =
        wbTecSpatialOpCell bc k γ G θ x g0 ΦR (uh t)
          (brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t) j v

@[simp, grind =] lemma satisfiesWBTECSemiDiscreteDG_iff (bc : OuterBC) (k : ℕ) (γ G : ℝ)
    (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ) (g0 ΦR : ℝ) (uh : ℝ → Fin 3 → Fin N → ℝ[X]) (t : ℝ) :
    SatisfiesWBTECSemiDiscreteDG bc k γ G θ x g0 ΦR uh t ↔
      IsVectorBrokenPoly k (uh t) ∧
        ∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]), IsVectorBrokenPoly k v →
          deriv (fun τ ↦ ∫ r in x j.castSucc..x j.succ,
              (evalVectorCell (uh τ) j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) t =
            wbTecSpatialOpCell bc k γ G θ x g0 ΦR (uh t)
              (brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t) j v := Iff.rfl

/-- Combined equilibrium identities at the Gauss–Radau projection `uh0` of a positive polytropic
Lane–Emden equilibrium: exact equilibrium projection, zero momentum, zero interface mass flux, and
vanishing DG flux plus well-balanced momentum source. -/
theorem equilibrium_wb_parts (hN : 0 < N) (bc : OuterBC) (k : ℕ) {γ κ G lam : ℝ}
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (hγ : 1 < γ)
    (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Icc 0 (x (Fin.last N)), 0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 : ℝ) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    equilibriumProj k γ G θ x uh0 = uh0 ∧ uh0 1 = 0 ∧
      (∀ m : Fin (N + 1), wbInterfaceFlux bc k γ G θ x uh0 m 0 = 0) ∧
      (∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]),
        dgFluxCell γ x uh0 (wbInterfaceFlux bc k γ G θ x uh0) j v +
          wbMomentumSourceCell k γ G θ x g0 uh0 j (v 1 j) = 0) := by
  intro uh0
  have hθ_nn : ∀ r ∈ Icc (x 0) (x (Fin.last N)),
      0 ≤ θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam) := fun r hr ↦ (hθ_pos r (hx0 ▸ hr)).le
  have heq : equilibriumProj k γ G θ x uh0 = uh0 :=
    equilibriumProj_of_proj_eq hN k hx hx0 hγ hκ hG hlam hθ0 hθ_nn
  have hmom0 : uh0 1 = 0 := by rw [← heq, equilibriumProj_one_eq_zero]
  obtain ⟨hρ0, _, hκ', hα', _, _⟩ := exact_center_recovery hN k hx0 hγ hκ hG hlam hθ0
  have hfluc := fluctuationPart_of_proj_eq_zero hN k hx hx0 hγ hκ hG hlam hθ0 hθ_nn
  refine ⟨heq, hmom0, fun m ↦ ?_, fun j v ↦ ?_⟩
  · have hm_dom : x m ∈ Icc 0 (x (Fin.last N)) :=
      ⟨hx0 ▸ hx.monotone (Fin.zero_le m), hx.monotone (Fin.le_last m)⟩
    have hρp : 0 < recoveredDensity γ G θ x uh0 (x m) := by
      rw [recoveredDensity_def, hρ0, hα']
      exact mul_pos hlam (Real.rpow_pos_of_pos (hθ_pos (x m) hm_dom) _)
    have hpp : 0 < recoveredPressure γ G θ x uh0 (x m) := by
      rw [recoveredPressure_eq_polytropicPressure (hρ0.symm ▸ hlam)
        (hα' ▸ (hθ_pos (x m) hm_dom).le), hκ']
      exact polytropicPressure_pos hκ hρp
    rw [(wbInterfaceFlux_eq_of_fluctuationPart_zero hN bc k hfluc hγ m hρp hpp).2.2]; rfl
  · have hwb : wbSpatialOpCell bc k γ G θ x g0 uh0 j v = 0 :=
      prop1_well_balanced_spatialOp_eq_zero hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 j v
    have hsrc : wbSourceCell k γ G θ x g0 uh0 j v =
        wbMomentumSourceCell k γ G θ x g0 uh0 j (v 1 j) := by
      rw [wbSourceCell_def, standardSourceCell_def, wbMomentumSourceCell_def]; congr 1
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        simp [eulerSource_def, dotProduct, Fin.sum_univ_three, evalVectorCell_apply, hmom0]
    rw [wbSpatialOpCell_def, hsrc] at hwb; exact hwb

/-- At the Gauss–Radau projection of any positive polytropic Lane–Emden equilibrium with zero
density time derivative, `wbTecSpatialOpCell` vanishes identically. -/
theorem wbTecSpatialOpCell_equilibrium_eq_zero (hN : 0 < N) (bc : OuterBC) (k : ℕ)
    {γ κ G lam : ℝ} {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    (hγ : 1 < γ) (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Icc 0 (x (Fin.last N)), 0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 ΦR : ℝ) (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    wbTecSpatialOpCell bc k γ G θ x g0 ΦR uh0 0 j v = 0 := by
  intro uh0
  obtain ⟨_, hmom, hfl, hdg⟩ := equilibrium_wb_parts hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0
  rw [wbTecSpatialOpCell_def, hdg j v, zero_add]
  exact tecEnergySourceCell_eq_zero_of_static x _ (hfl j.castSucc) (hfl j.succ) rfl
    (congrFun hmom j) (v 2 j)

/-- Exact semi-discrete well-balanced preservation at the Gauss–Radau projection of any positive
polytropic Lane–Emden equilibrium. -/
theorem semiDiscrete_wbTec_well_balanced (hN : 0 < N) (bc : OuterBC) (k : ℕ) {γ κ G lam : ℝ}
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (hγ : 1 < γ)
    (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Icc 0 (x (Fin.last N)), 0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 ΦR t : ℝ) :
    let uh0 := vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)
    SatisfiesWBTECSemiDiscreteDG bc k γ G θ x g0 ΦR (fun _ ↦ uh0) t := by
  intro uh0; refine ⟨isVectorBrokenPoly_vectorGaussRadauProj k x _, fun j v _ ↦ ?_⟩
  rw [deriv_const, brokenPolyTimeDeriv_const,
    wbTecSpatialOpCell_equilibrium_eq_zero hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 ΦR j v]

/-- Repaired cellwise local total energy conservation law for the semi-discrete WB+TEC DG scheme,
stated in terms of the discrete gravitational flux `F` and its time derivative `Fdot`. -/
theorem semiDiscrete_cell_totalEnergy_conservation {k : ℕ} (bc : OuterBC) {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) {g0 : ℝ}
    (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ) {uh : ℝ → Fin 3 → Fin N → ℝ[X]} {t : ℝ}
    (huh_deg : ∀ τ, IsVectorBrokenPoly k (uh τ))
    (huh_diff : ∀ (i : Fin 3) (j' : Fin N), ∀ m ≤ k,
      DifferentiableAt ℝ (fun τ ↦ (uh τ i j').coeff m) t)
    (hscheme : SatisfiesWBTECSemiDiscreteDG bc k γ G θ x g0 ΦR uh t) (j : Fin N) :
    let fhat := wbInterfaceFlux bc k γ G θ x (uh t)
    let ρdot := brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t
    let Φ := discretePotential G x g0 ΦR (uh t 0); let Φdot := discretePotential G x 0 0 ρdot
    let F := discreteGravFlux G x g0 (uh t 0); let Fdot := discreteGravFlux G x 0 ρdot
    deriv (fun τ ↦ cellTotalEnergy G x g0 ΦR (uh τ) j) t +
      ((x j.succ) ^ 2 * (fhat j.succ 2 + fhat j.succ 0 * Φ (x j.succ)) -
        (x j.castSucc) ^ 2 * (fhat j.castSucc 2 + fhat j.castSucc 0 * Φ (x j.castSucc))) +
      (1 / (8 * Real.pi * G)) *
        ((Φ (x j.succ) * Fdot (x j.succ) - Φdot (x j.succ) * F (x j.succ)) -
          (Φ (x j.castSucc) * Fdot (x j.castSucc) - Φdot (x j.castSucc) * F (x j.castSucc))) =
      0 := by
  intro fhat ρdot Φ Φdot F Fdot; set a := x j.castSucc; set b := x j.succ
  have hbc0 := validRadialPoissonBC_zero_of hbc; have hab := hx.le_succ j
  have hsub : Icc a b ⊆ Icc (x 0) (x (Fin.last N)) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hρd := isBrokenPoly_brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t
  have hΦc := (continuousOn_discretePotential G hx hbc ΦR ((huh_deg t) 0)).mono hsub
  have hΦdc := (continuousOn_discretePotential G hx hbc0 0 hρd).mono hsub
  let Edot := brokenPolyTimeDeriv k (fun τ ↦ uh τ 2) t
  have hdEtot := (hasDerivAt_cellTotalEnergy_time G hx hbc ΦR huh_deg huh_diff j).deriv
  let v1 : Fin 3 → Fin N → ℝ[X] := singleComp 2 j 1
  have htest := hscheme.2 j v1 (isVectorBrokenPoly_singleComp 2 j
    (Polynomial.mem_degreeLE.mpr (Polynomial.degree_one_le.trans (by simp))))
  have hLHS : (fun τ ↦ ∫ r in a..b, (evalVectorCell (uh τ) j r ⬝ᵥ evalVectorCell v1 j r) * r ^ 2) =
      fun τ ↦ ∫ r in a..b, (uh τ 2 j).eval r * r ^ 2 := funext fun _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ by
      simp [v1, singleComp, dotProduct, Fin.sum_univ_three]
  rw [hLHS, (integral_brokenPoly_r_sq_hasDerivAt hx j (fun τ ↦ (huh_deg τ) 2) (huh_diff 2)).deriv,
    wbTecSpatialOpCell_def, dgFluxCell_singleComp_eq, show v1 1 j = 0 by simp [v1],
    wbMomentumSourceCell_zero, add_zero, show v1 2 j = 1 by simp [v1],
    tecEnergySourceCell_one] at htest
  simp only [Polynomial.eval_one, mul_one, Polynomial.derivative_one, Polynomial.eval_zero,
    mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero] at htest
  have hgreen := discretePotential_green_cell G hx hbc hbc0 ΦR 0 ((huh_deg t) 0) hρd j
  have h8ne : 8 * Real.pi * G ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  have hpartII : (1 / 2 : ℝ) * (∫ r in a..b, ((uh t 0 j).eval r * Φdot r - (ρdot j).eval r * Φ r) *
        r ^ 2) = -(1 / (8 * Real.pi * G)) * ((Φ b * Fdot b - Φdot b * F b) -
        (Φ a * Fdot a - Φdot a * F a)) := by
    have hm : (8 * Real.pi * G) * ((1 / 2 : ℝ) * ∫ r in a..b, ((uh t 0 j).eval r * Φdot r -
        (ρdot j).eval r * Φ r) * r ^ 2) = -((Φ b * Fdot b - Φdot b * F b) -
        (Φ a * Fdot a - Φdot a * F a)) := by
      rw [← mul_assoc, show 8 * Real.pi * G * (1 / 2 : ℝ) = 4 * Real.pi * G by ring, hgreen]; ring
    rw [show (1 / 2 : ℝ) * ∫ r in a..b, ((uh t 0 j).eval r * Φdot r - (ρdot j).eval r * Φ r) *
      r ^ 2 = (1 / (8 * Real.pi * G)) * ((8 * Real.pi * G) * ((1 / 2 : ℝ) * ∫ r in a..b,
        ((uh t 0 j).eval r * Φdot r - (ρdot j).eval r * Φ r) * r ^ 2)) by field_simp [h8ne], hm]
    ring
  have hiE : IntervalIntegrable (fun r ↦ (Edot j).eval r * r ^ 2) volume a b :=
    ((poly_eval_cont _).mul (continuous_pow 2)).intervalIntegrable _ _
  have hiρΦ : IntervalIntegrable (fun r ↦ (ρdot j).eval r * Φ r * r ^ 2) volume a b :=
    (((poly_eval_cont _).continuousOn.mul hΦc).mul
      (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hab
  have hiII : IntervalIntegrable (fun r ↦ (1 / 2 : ℝ) * (((uh t 0 j).eval r * Φdot r -
      (ρdot j).eval r * Φ r) * r ^ 2)) volume a b :=
    (continuousOn_const.mul ((((poly_eval_cont _).continuousOn.mul hΦdc).sub
      ((poly_eval_cont _).continuousOn.mul hΦc)).mul
      (continuous_pow 2).continuousOn)).intervalIntegrable_of_Icc hab
  have hdec : (∫ r in a..b, ((Edot j).eval r + (1 / 2 : ℝ) * ((ρdot j).eval r * Φ r +
      (uh t 0 j).eval r * Φdot r)) * r ^ 2) = ((∫ r in a..b, (Edot j).eval r * r ^ 2) +
      (∫ r in a..b, (ρdot j).eval r * Φ r * r ^ 2)) + (1 / 2 : ℝ) * ∫ r in a..b,
      ((uh t 0 j).eval r * Φdot r - (ρdot j).eval r * Φ r) * r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hiE hiρΦ,
      ← intervalIntegral.integral_add (hiE.add hiρΦ) hiII]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  dsimp only [Edot] at hdec; linarith

/-- Equivalent form of the repaired semi-discrete local total energy conservation law written
directly in terms of `r ^ 2 * (Φ * ∂_t(∂_r Φ) - ∂_t Φ * ∂_r Φ)` at the cell endpoints. -/
theorem semiDiscrete_cell_totalEnergy_conservation_potentialDeriv {k : ℕ} (bc : OuterBC) {γ G : ℝ}
    (hG : G ≠ 0) {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) {g0 : ℝ}
    (hbc : ValidRadialPoissonBC x g0) (ΦR : ℝ) {uh : ℝ → Fin 3 → Fin N → ℝ[X]} {t : ℝ}
    (huh_deg : ∀ τ, IsVectorBrokenPoly k (uh τ))
    (huh_diff : ∀ (i : Fin 3) (j' : Fin N), ∀ m ≤ k,
      DifferentiableAt ℝ (fun τ ↦ (uh τ i j').coeff m) t)
    (hscheme : SatisfiesWBTECSemiDiscreteDG bc k γ G θ x g0 ΦR uh t) (j : Fin N) :
    let fhat := wbInterfaceFlux bc k γ G θ x (uh t)
    let Φ := fun τ r ↦ discretePotential G x g0 ΦR (uh τ 0) r
    let Φ' := fun τ r ↦ discretePotentialDeriv G x g0 (uh τ 0) r
    deriv (fun τ ↦ cellTotalEnergy G x g0 ΦR (uh τ) j) t +
      ((x j.succ) ^ 2 * (fhat j.succ 2 + fhat j.succ 0 * Φ t (x j.succ) +
          (1 / (8 * Real.pi * G)) * (Φ t (x j.succ) * deriv (fun τ ↦ Φ' τ (x j.succ)) t -
              deriv (fun τ ↦ Φ τ (x j.succ)) t * Φ' t (x j.succ))) -
        (x j.castSucc) ^ 2 * (fhat j.castSucc 2 + fhat j.castSucc 0 * Φ t (x j.castSucc) +
          (1 / (8 * Real.pi * G)) * (Φ t (x j.castSucc) * deriv (fun τ ↦ Φ' τ (x j.castSucc)) t -
              deriv (fun τ ↦ Φ τ (x j.castSucc)) t * Φ' t (x j.castSucc)))) = 0 := by
  intro fhat Φ Φ'
  have hface : ∀ m : Fin (N + 1),
      (x m) ^ 2 * (Φ t (x m) * deriv (fun τ ↦ Φ' τ (x m)) t -
          deriv (fun τ ↦ Φ τ (x m)) t * Φ' t (x m)) =
        discretePotential G x g0 ΦR (uh t 0) (x m) *
          discreteGravFlux G x 0 (brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t) (x m) -
        discretePotential G x 0 0 (brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t) (x m) *
          discreteGravFlux G x g0 (uh t 0) (x m) := fun m ↦ by
    have hm : x m ∈ Icc (x 0) (x (Fin.last N)) :=
      ⟨hx.monotone (Fin.zero_le m), hx.monotone (Fin.le_last m)⟩
    rw [(hasDerivAt_discretePotentialDeriv_time G hx g0 (fun τ ↦ (huh_deg τ) 0)
        (huh_diff 0) hm).deriv,
      (hasDerivAt_discretePotential_time G hx hbc ΦR (fun τ ↦ (huh_deg τ) 0)
        (huh_diff 0) hm).deriv]
    dsimp only [Φ, Φ']; linear_combination
      discretePotential G x g0 ΦR (uh t 0) (x m) *
        mul_sq_discretePotentialDeriv G (validRadialPoissonBC_zero_of hbc)
          (brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t) hm -
      discretePotential G x 0 0 (brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t) (x m) *
        mul_sq_discretePotentialDeriv G hbc (uh t 0) hm
  linear_combination
    semiDiscrete_cell_totalEnergy_conservation bc hG hx hbc ΦR huh_deg huh_diff hscheme j +
      (1 / (8 * Real.pi * G)) * (hface j.succ - hface j.castSucc)

/-- Global semi-discrete total energy balance with general outer boundary potential `ΦR` and outer
numerical flux when `x 0 = 0` and `g0 = 0`. -/
theorem semiDiscrete_global_totalEnergy_balance {k : ℕ} (bc : OuterBC) {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (ΦR : ℝ)
    {uh : ℝ → Fin 3 → Fin N → ℝ[X]} {t : ℝ} (huh_deg : ∀ τ, IsVectorBrokenPoly k (uh τ))
    (huh_diff : ∀ (i : Fin 3) (j' : Fin N), ∀ m ≤ k,
      DifferentiableAt ℝ (fun τ ↦ (uh τ i j').coeff m) t)
    (hscheme : SatisfiesWBTECSemiDiscreteDG bc k γ G θ x 0 ΦR uh t) :
    let fhat := wbInterfaceFlux bc k γ G θ x (uh t)
    let Fdot := discreteGravFlux G x 0 (brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t)
    deriv (fun τ ↦ globalTotalEnergy G x 0 ΦR (uh τ)) t +
      (x (Fin.last N)) ^ 2 * (fhat (Fin.last N) 2 + fhat (Fin.last N) 0 * ΦR) +
      (1 / (8 * Real.pi * G)) * (ΦR * Fdot (x (Fin.last N))) = 0 := by
  intro fhat Fdot; have hbc : ValidRadialPoissonBC x 0 := Or.inl ⟨hx0, rfl⟩
  let Φ := discretePotential G x 0 ΦR (uh t 0)
  let Φdot := discretePotential G x 0 0 (brokenPolyTimeDeriv k (fun τ ↦ uh τ 0) t)
  let F := discreteGravFlux G x 0 (uh t 0)
  rw [show (fun τ ↦ globalTotalEnergy G x 0 ΦR (uh τ)) =
      fun τ ↦ ∑ j : Fin N, cellTotalEnergy G x 0 ΦR (uh τ) j from funext fun _ ↦ rfl,
    (HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_cellTotalEnergy_time G hx hbc ΦR huh_deg huh_diff
        j).differentiableAt.hasDerivAt).deriv]
  let W : Fin (N + 1) → ℝ := fun m ↦ (x m) ^ 2 * (fhat m 2 + fhat m 0 * Φ (x m)) +
    (1 / (8 * Real.pi * G)) * (Φ (x m) * Fdot (x m) - Φdot (x m) * F (x m))
  have hcell : ∀ j : Fin N,
      deriv (fun τ ↦ cellTotalEnergy G x 0 ΦR (uh τ) j) t = -(W j.succ - W j.castSucc) := fun j ↦ by
    have hc := semiDiscrete_cell_totalEnergy_conservation bc hG hx hbc ΦR huh_deg huh_diff hscheme j
    dsimp only [W, Φ, Φdot, F, Fdot]; linarith
  simp_rw [hcell, Finset.sum_neg_distrib, fin_sum_sub_faces W]
  have hW0 : W 0 = 0 := by simp [W, hx0, F, Fdot, discreteGravFlux_def]
  have hWlast : W (Fin.last N) = (x (Fin.last N)) ^ 2 * (fhat (Fin.last N) 2 +
      fhat (Fin.last N) 0 * ΦR) + (1 / (8 * Real.pi * G)) * (ΦR * Fdot (x (Fin.last N))) := by
    simp [W, Φ, Φdot]
  rw [hW0, sub_zero, hWlast]; ring

/-- Global semi-discrete total energy conservation when `x 0 = 0`, `g0 = 0`, `ΦR = 0`, and the
outer numerical energy flux vanishes. -/
theorem semiDiscrete_global_totalEnergy_conservation {k : ℕ} (bc : OuterBC) {γ G : ℝ} (hG : G ≠ 0)
    {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    {uh : ℝ → Fin 3 → Fin N → ℝ[X]} {t : ℝ} (huh_deg : ∀ τ, IsVectorBrokenPoly k (uh τ))
    (huh_diff : ∀ (i : Fin 3) (j' : Fin N), ∀ m ≤ k,
      DifferentiableAt ℝ (fun τ ↦ (uh τ i j').coeff m) t)
    (hscheme : SatisfiesWBTECSemiDiscreteDG bc k γ G θ x 0 0 uh t)
    (hfN : wbInterfaceFlux bc k γ G θ x (uh t) (Fin.last N) 2 = 0) :
    deriv (fun τ ↦ globalTotalEnergy G x 0 0 (uh τ)) t = 0 := by
  have hbal := semiDiscrete_global_totalEnergy_balance bc hG hx hx0 0 huh_deg huh_diff hscheme
  simp only [hfN, mul_zero, add_zero, zero_mul] at hbal; exact hbal

end SemiDiscreteWBTEC

/-! ### §3.5.1 Errata disproof and non-stationary intended-domain witness -/

section PropSemiErrataWitness

/-- Concrete piecewise-constant (`k = 0`) physically admissible 2-cell state on `explosionMesh`
with unit density, zero velocity, and a 10-to-1 pressure jump across `r = 1` for `γ = 6 / 5`. -/
noncomputable def tecWitnessState : Fin 3 → Fin 2 → ℝ[X] :=
  ![![Polynomial.C 1, Polynomial.C 1], ![0, 0], ![Polynomial.C 50, Polynomial.C 5] ]

lemma tecWitnessState_def : tecWitnessState =
    ![![Polynomial.C 1, Polynomial.C 1], ![0, 0], ![Polynomial.C 50, Polynomial.C 5] ] := rfl

/-- Exact `k = 0` semi-discrete WB+TEC time derivative at `tecWitnessState`. -/
noncomputable def tecWitnessDeriv : Fin 3 → Fin 2 → ℝ[X] :=
  let G := 1 / (4 * Real.pi)
  let fhat := wbInterfaceFlux .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh tecWitnessState
  let ρdot : Fin 2 → ℝ[X] := fun j ↦ Polynomial.C (dgFluxCell (6 / 5) explosionMesh tecWitnessState
    fhat j (singleComp 0 j 1) / cellRSqMoment explosionMesh j)
  ![ρdot,
    fun j ↦ Polynomial.C ((dgFluxCell (6 / 5) explosionMesh tecWitnessState fhat j
      (singleComp 1 j 1) + wbMomentumSourceCell 0 (6 / 5) G laneEmdenTheta5 explosionMesh 0
      tecWitnessState j 1) / cellRSqMoment explosionMesh j),
    fun j ↦ Polynomial.C ((dgFluxCell (6 / 5) explosionMesh tecWitnessState fhat j
      (singleComp 2 j 1) + tecEnergySourceCell explosionMesh tecWitnessState fhat ρdot
        (discretePotential G explosionMesh 0 0 (tecWitnessState 0)) j 1) /
      cellRSqMoment explosionMesh j)]

lemma tecWitnessDeriv_def : tecWitnessDeriv =
    let G := 1 / (4 * Real.pi)
    let fhat := wbInterfaceFlux .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh
      tecWitnessState
    let ρdot : Fin 2 → ℝ[X] := fun j ↦ Polynomial.C (dgFluxCell (6 / 5) explosionMesh
      tecWitnessState fhat j (singleComp 0 j 1) / cellRSqMoment explosionMesh j)
    ![ρdot,
      fun j ↦ Polynomial.C ((dgFluxCell (6 / 5) explosionMesh tecWitnessState fhat j
        (singleComp 1 j 1) + wbMomentumSourceCell 0 (6 / 5) G laneEmdenTheta5 explosionMesh 0
        tecWitnessState j 1) / cellRSqMoment explosionMesh j),
      fun j ↦ Polynomial.C ((dgFluxCell (6 / 5) explosionMesh tecWitnessState fhat j
        (singleComp 2 j 1) + tecEnergySourceCell explosionMesh tecWitnessState fhat ρdot
          (discretePotential G explosionMesh 0 0 (tecWitnessState 0)) j 1) /
        cellRSqMoment explosionMesh j)] := rfl

/-- Linearized `k = 0` trajectory `τ ↦ tecWitnessState + τ • tecWitnessDeriv` solving the
semi-discrete WB+TEC equations at `t = 0`. -/
noncomputable def tecWitnessTraj (τ : ℝ) : Fin 3 → Fin 2 → ℝ[X] :=
  tecWitnessState + τ • tecWitnessDeriv

lemma tecWitnessTraj_def (τ : ℝ) : tecWitnessTraj τ = tecWitnessState + τ • tecWitnessDeriv := rfl

/-- `tecWitnessState` belongs to the `k = 0` broken vector polynomial space. -/
theorem isVectorBrokenPoly_tecWitnessState : IsVectorBrokenPoly 0 tecWitnessState := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [tecWitnessState_def, Polynomial.mem_degreeLE]

private lemma isVectorBrokenPoly_tecWitnessDeriv : IsVectorBrokenPoly 0 tecWitnessDeriv := by
  intro i j
  fin_cases i <;> simp [tecWitnessDeriv_def, Polynomial.mem_degreeLE, Polynomial.degree_C_le]

/-- Interface flux and physical admissibility properties of `tecWitnessState` on `explosionMesh`:
strictly positive interior mass flux at `r = 1`, physical outer left state at `r = 2`, and
vanishing reflecting outer mass and energy fluxes. -/
theorem tecWitness_flux_props :
    let G := 1 / (4 * Real.pi)
    let fhat := wbInterfaceFlux .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh
      tecWitnessState
    0 < fhat 1 0 ∧
      IsPhysicalEulerState (6 / 5)
        (wbLeftState 0 (6 / 5) G laneEmdenTheta5 explosionMesh tecWitnessState (Fin.last 2)) ∧
      fhat 2 0 = 0 ∧ fhat 2 2 = 0 := by
  intro G fhat; set x := explosionMesh; set u := tecWitnessState; have hpi := Real.pi_ne_zero
  set ud := recoveredEquilibrium (6 / 5) G laneEmdenTheta5 x u
  have hx0 : x (0 : Fin 2).castSucc = 0 := by simp [x, explosionMesh_def]
  have hx1 : x 1 = 1 := by simp [x, explosionMesh_def]
  have hx2 : x (Fin.last 2) = 2 := by simp [x, explosionMesh_def]
  have hrp3 : ∀ {a : ℝ}, 0 < a → a ^ (-(3 : ℝ)) = (a ^ (3 : ℕ))⁻¹ := fun ha ↦ by
    rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
  have hcenter : centerTraceState x u = ![1, 0, 50] := by
    rw [centerTraceState_of_pos (by decide : 0 < 2)]; ext i; fin_cases i <;>
      simp [vectorLeftTrace_apply, cellLeftTrace_apply, u, tecWitnessState_def]
  have hρ0 : recoveredCenterDensity x u = 1 := by rw [recoveredCenterDensity_def, hcenter]; rfl
  have hp0 : recoveredCenterPressure (6 / 5) x u = 10 := by
    rw [recoveredCenterPressure_def, hcenter, statePressure_zero_momentum]; norm_num
  have hκ : recoveredKappa (6 / 5) x u = 10 := by rw [recoveredKappa_def, hρ0, hp0]; norm_num
  have hα : recoveredAlpha (6 / 5) G x u = Real.sqrt 60 := by
    rw [recoveredAlpha_def, hκ, hρ0, laneEmdenAlphaGamma_def]; congr 1
    rw [show (1 : ℝ) ^ ((6 / 5 : ℝ) - 2) = 1 by simp]; dsimp only [G]; field_simp [hpi]; norm_num
  have hθ : ∀ r : ℝ, laneEmdenTheta5 (r / Real.sqrt 60) = 1 / Real.sqrt (1 + r ^ 2 / 180) :=
    fun r ↦ by
      rw [laneEmdenTheta5_def, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 60)]; ring_nf
  have hρd : ∀ r : ℝ, recoveredDensity (6 / 5) G laneEmdenTheta5 x u r =
      (1 + r ^ 2 / 180) ^ (-(5 / 2 : ℝ)) := fun r ↦ by
    have hp : 0 < 1 + r ^ 2 / 180 := by positivity
    rw [recoveredDensity_def, hρ0, one_mul, hα, hθ r, show (1 : ℝ) / ((6 / 5 : ℝ) - 1) = 5 by
      norm_num, one_div, Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hp.le, ← Real.rpow_neg hp.le]; congr 1; norm_num
  have hpd : ∀ r : ℝ, recoveredPressure (6 / 5) G laneEmdenTheta5 x u r =
      10 * (1 + r ^ 2 / 180) ^ (-(3 : ℝ)) := fun r ↦ by
    have hp : 0 < 1 + r ^ 2 / 180 := by positivity
    rw [recoveredPressure_def, hκ, hρ0, Real.one_rpow, mul_one, hα, hθ r,
      show (6 / 5 : ℝ) / ((6 / 5 : ℝ) - 1) = 6 by norm_num, one_div,
      Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le,
      ← Real.rpow_neg hp.le]; congr 2; norm_num
  have heqProj : ∀ (i : Fin 3) (j : Fin 2),
      equilibriumProj 0 (6 / 5) G laneEmdenTheta5 x u i j = Polynomial.C (ud (x j.castSucc) i) :=
    fun i j ↦ by
      have hv : (equilibriumProj 0 (6 / 5) G laneEmdenTheta5 x u i j).eval (x j.castSucc) =
          ud (x j.castSucc) i := congrFun (vectorLeftTrace_vectorGaussRadauProj 0 x _ j) i
      rw [poly_degreeLE_zero_eq_C ((isVectorBrokenPoly_equilibriumProj 0 (6 / 5) G laneEmdenTheta5
        x u) i j) (x j.castSucc), hv]
  have hfluc0 : ∀ i : Fin 3, fluctuationPart 0 (6 / 5) G laneEmdenTheta5 x u i 0 = 0 := fun i ↦ by
    rw [fluctuationPart_def, Pi.sub_apply, Pi.sub_apply, heqProj, hx0]
    dsimp only [ud]
    rw [recoveredEquilibrium_def, hydrostaticState_def, eulerState_def, hρd 0, hpd 0]
    fin_cases i <;> simp [u, tecWitnessState_def]; norm_num
  have hfluc1 : ∀ i : Fin 3, fluctuationPart 0 (6 / 5) G laneEmdenTheta5 x u i 1 =
      u i 1 - Polynomial.C (ud 1 i) := fun i ↦ by
    rw [fluctuationPart_def, Pi.sub_apply, Pi.sub_apply, heqProj,
      show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hx1]
  have hL1 : wbLeftState 0 (6 / 5) G laneEmdenTheta5 x u 1 = ud 1 := by
    rw [wbLeftState_def]; dsimp only
    rw [dite_eq_right (by decide : ((1 : Fin 3) : ℕ) ≠ 0),
      dite_eq_right (by decide : ((1 : Fin 3) : ℕ) ≠ 2)]
    have hidx : (⟨(1 : Fin 3).val - 1, by decide⟩ : Fin 2) = 0 := Fin.ext rfl
    rw [hidx, hx1]
    ext i; simp only [Pi.add_apply, vectorRightTrace_apply, cellRightTrace_apply, hfluc0,
      Polynomial.eval_zero, add_zero]; rfl
  have hR1 : wbRightState .reflecting 0 (6 / 5) G laneEmdenTheta5 x u 1 = ![1, 0, 5] := by
    rw [wbRightState_def]; dsimp only
    rw [dite_eq_right (by decide : ((1 : Fin 3) : ℕ) ≠ 0),
      dite_eq_right (by decide : ((1 : Fin 3) : ℕ) ≠ 2)]
    have hidx : (⟨(1 : Fin 3).val, by decide⟩ : Fin 2) = 1 := Fin.ext rfl
    rw [hidx, hx1]
    ext i; simp only [Pi.add_apply, vectorLeftTrace_apply, cellLeftTrace_apply]
    rw [hfluc1, Polynomial.eval_sub, Polynomial.eval_C, add_sub_cancel]
    fin_cases i <;> simp [u, tecWitnessState_def]
  have hL1p : IsPhysicalEulerState (6 / 5) (wbLeftState 0 (6 / 5) G laneEmdenTheta5 x u 1) := by
    rw [hL1, isPhysicalEulerState_iff]; dsimp only [ud]
    rw [recoveredEquilibrium_def, hydrostaticState_def, eulerState_def, statePressure_zero_momentum,
      hρd 1, hpd 1, mul_div_cancel₀ _ (by norm_num : (6 / 5 : ℝ) - 1 ≠ 0)]
    exact ⟨by norm_num, Real.rpow_pos_of_pos (by positivity) _,
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)⟩
  have hR1p : IsPhysicalEulerState (6 / 5)
      (wbRightState .reflecting 0 (6 / 5) G laneEmdenTheta5 x u 1) := by
    rw [hR1, isPhysicalEulerState_iff, statePressure_zero_momentum]; norm_num
  have hp_jump : statePressure (6 / 5) (wbRightState .reflecting 0 (6 / 5) G laneEmdenTheta5 x u 1)
      < statePressure (6 / 5) (wbLeftState 0 (6 / 5) G laneEmdenTheta5 x u 1) := by
    rw [hR1, hL1]; dsimp only [ud]
    rw [recoveredEquilibrium_def, hydrostaticState_def, eulerState_def, statePressure_zero_momentum,
      statePressure_zero_momentum, hpd 1, mul_div_cancel₀ _ (by norm_num : (6 / 5 : ℝ) - 1 ≠ 0),
      hrp3 (by positivity : (0 : ℝ) < 1 + 1 ^ 2 / 180)]; norm_num
  have hL2p : IsPhysicalEulerState (6 / 5)
      (wbLeftState 0 (6 / 5) G laneEmdenTheta5 x u (Fin.last 2)) := by
    have hL2 : wbLeftState 0 (6 / 5) G laneEmdenTheta5 x u (Fin.last 2) =
        ![1 + (1 + 2 ^ 2 / 180 : ℝ) ^ (-(5 / 2 : ℝ)) - (1 + 1 ^ 2 / 180 : ℝ) ^ (-(5 / 2 : ℝ)), 0,
          5 + (10 * (1 + 2 ^ 2 / 180 : ℝ) ^ (-(3 : ℝ)) - 10 * (1 + 1 ^ 2 / 180 : ℝ) ^ (-(3 : ℝ))) /
            (6 / 5 - 1)] := by
      rw [wbLeftState_def]; dsimp only
      rw [dite_eq_right (by decide : ((Fin.last 2 : Fin 3) : ℕ) ≠ 0),
        dite_eq_left (by decide : ((Fin.last 2 : Fin 3) : ℕ) = 2),
        dite_eq_left (by decide : 0 < 2)]
      have hidx : (⟨2 - 1, Nat.sub_lt (by decide : 0 < 2) zero_lt_one⟩ : Fin 2) = 1 := Fin.ext rfl
      rw [hidx, hx2]
      ext i; simp only [Pi.add_apply, vectorRightTrace_apply, cellRightTrace_apply, hfluc1,
        Polynomial.eval_sub, Polynomial.eval_C]
      dsimp only [ud]; simp only [recoveredEquilibrium_def, hydrostaticState_def, eulerState_def,
        hρd, hpd]
      fin_cases i <;> simp [u, tecWitnessState_def] <;> ring
    rw [hL2, isPhysicalEulerState_iff, statePressure_zero_momentum]
    refine ⟨by norm_num, ?_, ?_⟩
    · have h1 : 0 < (1 + 2 ^ 2 / 180 : ℝ) ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
      have h2 : (1 + 1 ^ 2 / 180 : ℝ) ^ (-(5 / 2 : ℝ)) < 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
      change 0 < 1 + _ - _; linarith
    · rw [mul_add, mul_div_cancel₀ _ (by norm_num : (6 / 5 : ℝ) - 1 ≠ 0),
        hrp3 (by positivity : (0 : ℝ) < 1 + 2 ^ 2 / 180),
        hrp3 (by positivity : (0 : ℝ) < 1 + 1 ^ 2 / 180)]; norm_num
  have hf1_pos : 0 < fhat 1 0 := by
    dsimp only [fhat]; rw [wbInterfaceFlux_def]
    set UL := wbLeftState 0 (6 / 5) G laneEmdenTheta5 x u 1
    set UR := wbRightState .reflecting 0 (6 / 5) G laneEmdenTheta5 x u 1
    have huL : UL 1 = 0 := by rw [hL1]; rfl
    have huR : UR 1 = 0 := by rw [hR1]; rfl
    have hvL : stateVelocity UL = 0 := by simp [stateVelocity_def, huL]
    have hvR : stateVelocity UR = 0 := by simp [stateVelocity_def, huR]
    have hSL : hllcLeftSpeed (6 / 5) UL UR < 0 := by
      have h := hllcLeftSpeed_lt_velocity_left (U_R := UR) hL1p; rwa [hvL] at h
    have hStar : 0 < hllcStarSpeed (6 / 5) UL UR := by
      rw [hllcStarSpeed_def, hvL, hvR]
      exact div_pos_of_neg_of_neg (by linarith) (hllcStarDenom_neg hL1p hR1p)
    have hstar0 : hllcStarStateLeft (6 / 5) UL UR 0 = UL 0 * ((hllcLeftSpeed (6 / 5) UL UR -
        stateVelocity UL) / (hllcLeftSpeed (6 / 5) UL UR - hllcStarSpeed (6 / 5) UL UR)) := by
      rw [hllcStarStateLeft_def]; rfl
    rw [hllcFlux_of_nonneg_star hSL hStar.le, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, eulerFlux_apply_zero, huL, zero_add, hstar0, hvL, sub_zero]
    have hne : hllcLeftSpeed (6 / 5) UL UR - hllcStarSpeed (6 / 5) UL UR ≠ 0 := by linarith
    rw [show hllcLeftSpeed (6 / 5) UL UR * (UL 0 * (hllcLeftSpeed (6 / 5) UL UR /
        (hllcLeftSpeed (6 / 5) UL UR - hllcStarSpeed (6 / 5) UL UR)) - UL 0) =
        UL 0 * hllcLeftSpeed (6 / 5) UL UR * hllcStarSpeed (6 / 5) UL UR /
          (hllcLeftSpeed (6 / 5) UL UR - hllcStarSpeed (6 / 5) UL UR) by field_simp [hne]; ring]
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hL1p.2.1 hSL) hStar)
      (by linarith)
  have hf2 := wbInterfaceFlux_reflecting_zero_mass_energy_right (by decide : 0 < 2) 0 hL2p
  exact ⟨hf1_pos, hL2p, hf2.1, hf2.2⟩

private lemma tecWitness_satisfies_semiDiscrete :
    brokenPolyTimeDeriv 0 (fun τ ↦ tecWitnessTraj τ 0) 0 = tecWitnessDeriv 0 ∧
      SatisfiesWBTECSemiDiscreteDG .reflecting 0 (6 / 5) (1 / (4 * Real.pi)) laneEmdenTheta5
        explosionMesh 0 0 tecWitnessTraj 0 := by
  set G := (1 : ℝ) / (4 * Real.pi)
  set f0 := wbInterfaceFlux .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh tecWitnessState
  have hx := isIntervalMesh_explosionMesh; have hbc := validRadialPoissonBC_explosionMesh
  have h0 : tecWitnessTraj 0 = tecWitnessState := by simp [tecWitnessTraj_def]
  have hderiv0 : brokenPolyTimeDeriv 0 (fun τ ↦ tecWitnessTraj τ 0) 0 = tecWitnessDeriv 0 := by
    ext j : 1; rw [brokenPolyTimeDeriv_apply, polyTimeDeriv_def, Finset.range_one,
      Finset.sum_singleton, pow_zero, mul_one]
    have hd : HasDerivAt (fun τ ↦ (tecWitnessTraj τ 0 j).coeff 0)
        ((tecWitnessDeriv 0 j).coeff 0) 0 := by
      have heq : (fun τ ↦ (tecWitnessTraj τ 0 j).coeff 0) = fun τ ↦ (tecWitnessState 0 j).coeff 0 +
          τ * (tecWitnessDeriv 0 j).coeff 0 := funext fun τ ↦ by simp [tecWitnessTraj_def]
      rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add
        ((tecWitnessState 0 j).coeff 0)
    rw [hd.deriv, Polynomial.coeff_zero_eq_eval_zero]
    exact (poly_degreeLE_zero_eq_C (isVectorBrokenPoly_tecWitnessDeriv 0 j) 0).symm
  refine ⟨hderiv0, isVectorBrokenPoly_tecWitnessState.add
    (isVectorBrokenPoly_tecWitnessDeriv.smul 0), fun j v hv ↦ ?_⟩
  rw [h0, hderiv0]
  have hvC : ∀ i : Fin 3, v i j = (v i j).coeff 0 • (1 : ℝ[X]) := fun i ↦ by
    rw [Polynomial.smul_eq_C_mul, mul_one, Polynomial.coeff_zero_eq_eval_zero]
    exact poly_degreeLE_zero_eq_C (hv i j) 0
  have hMpos := cellRSqMoment_pos_of_zero_le hx hbc.zero_le j
  have hLHS : (fun τ ↦ ∫ r in explosionMesh j.castSucc..explosionMesh j.succ,
        (evalVectorCell (tecWitnessTraj τ) j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) =
      fun τ ↦ ∑ i : Fin 3, ((v i j).coeff 0 * ((tecWitnessState i j).coeff 0 +
        τ * (tecWitnessDeriv i j).coeff 0)) * cellRSqMoment explosionMesh j := funext fun τ ↦ by
    rw [intervalIntegral.integral_congr (g := fun r ↦ (∑ i : Fin 3, (v i j).coeff 0 *
        ((tecWitnessState i j).coeff 0 + τ * (tecWitnessDeriv i j).coeff 0)) * r ^ 2) fun r _ ↦ by
      have hpe : ∀ {p : ℝ[X]}, p ∈ Polynomial.degreeLE ℝ 0 → p.eval r = p.coeff 0 := fun hp ↦ by
        conv_lhs => rw [poly_degreeLE_zero_eq_C hp 0]
        rw [Polynomial.eval_C, Polynomial.coeff_zero_eq_eval_zero]
      simp only [dotProduct, evalVectorCell_apply, tecWitnessTraj_def, Pi.add_apply, Pi.smul_apply,
        Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul,
        hpe (isVectorBrokenPoly_tecWitnessState _ j), hpe (isVectorBrokenPoly_tecWitnessDeriv _ j),
        hpe (hv _ j), Fin.sum_univ_three]; ring,
      intervalIntegral.integral_const_mul, ← cellRSqMoment_def, Finset.sum_mul]
  rw [hLHS, (HasDerivAt.fun_sum fun i _ ↦ by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ ((v i j).coeff 0 * ((tecWitnessState i j).coeff 0 +
        τ * (tecWitnessDeriv i j).coeff 0)) * cellRSqMoment explosionMesh j)
        ((v i j).coeff 0 * (tecWitnessDeriv i j).coeff 0 * cellRSqMoment explosionMesh j) 0 := by
      convert ((((hasDerivAt_id (0 : ℝ)).mul_const ((tecWitnessDeriv i j).coeff 0)).const_add
        ((tecWitnessState i j).coeff 0)).const_mul ((v i j).coeff 0)).mul_const
        (cellRSqMoment explosionMesh j) using 1
      · ext τ; simp
      · ring
    exact hd1).deriv]
  rw [wbTecSpatialOpCell_def, dgFluxCell_eq_sum_singleComp (6 / 5) hx
    (Or.inr (by fin_cases j <;> rfl))]
  have hdg : ∀ i : Fin 3, dgFluxCell (6 / 5) explosionMesh tecWitnessState f0 j
      (singleComp i j (v i j)) = (v i j).coeff 0 * dgFluxCell (6 / 5) explosionMesh tecWitnessState
        f0 j (singleComp i j 1) := fun i ↦ by conv_lhs => rw [hvC i, dgFluxCell_singleComp_smul]
  have hmom : wbMomentumSourceCell 0 (6 / 5) G laneEmdenTheta5 explosionMesh 0 tecWitnessState j
      (v 1 j) = (v 1 j).coeff 0 * wbMomentumSourceCell 0 (6 / 5) G laneEmdenTheta5 explosionMesh 0
        tecWitnessState j 1 := by conv_lhs => rw [hvC 1, wbMomentumSourceCell_smul]
  have htec : tecEnergySourceCell explosionMesh tecWitnessState f0 (tecWitnessDeriv 0)
      (discretePotential G explosionMesh 0 0 (tecWitnessState 0)) j (v 2 j) =
      (v 2 j).coeff 0 * tecEnergySourceCell explosionMesh tecWitnessState f0 (tecWitnessDeriv 0)
        (discretePotential G explosionMesh 0 0 (tecWitnessState 0)) j 1 := by
    conv_lhs => rw [hvC 2, tecEnergySourceCell_smul]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hdg 0, hdg 1, hdg 2, hmom, htec]
  have hc0 : (tecWitnessDeriv 0 j).coeff 0 * cellRSqMoment explosionMesh j =
      dgFluxCell (6 / 5) explosionMesh tecWitnessState f0 j (singleComp 0 j 1) := by
    have h0' : tecWitnessDeriv 0 j = Polynomial.C
        (dgFluxCell (6 / 5) explosionMesh tecWitnessState f0 j (singleComp 0 j 1) /
          cellRSqMoment explosionMesh j) := by
      conv_lhs => rw [tecWitnessDeriv_def]
      rfl
    rw [h0', Polynomial.coeff_C_zero, div_mul_cancel₀ _ hMpos.ne']
  have hc1 : (tecWitnessDeriv 1 j).coeff 0 * cellRSqMoment explosionMesh j =
      dgFluxCell (6 / 5) explosionMesh tecWitnessState f0 j (singleComp 1 j 1) +
      wbMomentumSourceCell 0 (6 / 5) G laneEmdenTheta5 explosionMesh 0 tecWitnessState j 1 := by
    have h1' : tecWitnessDeriv 1 j = Polynomial.C
        ((dgFluxCell (6 / 5) explosionMesh tecWitnessState f0 j (singleComp 1 j 1) +
          wbMomentumSourceCell 0 (6 / 5) G laneEmdenTheta5 explosionMesh 0 tecWitnessState j 1) /
          cellRSqMoment explosionMesh j) := by
      conv_lhs => rw [tecWitnessDeriv_def]
      rfl
    rw [h1', Polynomial.coeff_C_zero, div_mul_cancel₀ _ hMpos.ne']
  have hc2 : (tecWitnessDeriv 2 j).coeff 0 * cellRSqMoment explosionMesh j =
      dgFluxCell (6 / 5) explosionMesh tecWitnessState f0 j (singleComp 2 j 1) +
      tecEnergySourceCell explosionMesh tecWitnessState f0 (tecWitnessDeriv 0)
        (discretePotential G explosionMesh 0 0 (tecWitnessState 0)) j 1 := by
    have h2 : tecWitnessDeriv 2 j = Polynomial.C
        ((dgFluxCell (6 / 5) explosionMesh tecWitnessState f0 j (singleComp 2 j 1) +
          tecEnergySourceCell explosionMesh tecWitnessState f0 (tecWitnessDeriv 0)
            (discretePotential G explosionMesh 0 0 (tecWitnessState 0)) j 1) /
          cellRSqMoment explosionMesh j) := by
      conv_lhs => rw [tecWitnessDeriv_def]
      rfl
    rw [h2, Polynomial.coeff_C_zero, div_mul_cancel₀ _ hMpos.ne']
  linear_combination (v 0 j).coeff 0 * hc0 + (v 1 j).coeff 0 * hc1 + (v 2 j).coeff 0 * hc2

/-- **Errata disproof and non-stationary intended-domain witness**: on the physically
admissible 2-cell piecewise-constant (`k = 0`) trajectory `tecWitnessTraj`, all hypotheses of the
semi-discrete WB+TEC total energy conservation law hold at `t = 0`, global total energy is
conserved, the trajectory is genuinely non-stationary (`tecWitnessDeriv 0 0 ≠ 0`), and on cell `0`
the literal printed formula with a minus sign before `1 / (8πG)` is strictly nonzero. -/
theorem propSemi_paper_sign_error_counterexample :
    let G := 1 / (4 * Real.pi); let r₀ := explosionMesh (0 : Fin 2).castSucc
    let r₁ := explosionMesh (0 : Fin 2).succ
    let fhat := wbInterfaceFlux .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh
      (tecWitnessTraj 0)
    let Φ := fun τ r ↦ discretePotential G explosionMesh 0 0 (tecWitnessTraj τ 0) r
    let Φ' := fun τ r ↦ discretePotentialDeriv G explosionMesh 0 (tecWitnessTraj τ 0) r
    (∀ j : Fin 2, ∀ r ∈ meshCell explosionMesh j,
      IsPhysicalEulerState (6 / 5) (evalVectorCell (tecWitnessTraj 0) j r)) ∧
    (∀ τ, IsVectorBrokenPoly 0 (tecWitnessTraj τ)) ∧
    (∀ (i : Fin 3) (j : Fin 2), ∀ m ≤ 0,
      DifferentiableAt ℝ (fun τ ↦ (tecWitnessTraj τ i j).coeff m) 0) ∧
    SatisfiesWBTECSemiDiscreteDG .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh 0 0
      tecWitnessTraj 0 ∧
    tecWitnessDeriv 0 0 ≠ 0 ∧
    deriv (fun τ ↦ globalTotalEnergy G explosionMesh 0 0 (tecWitnessTraj τ)) 0 = 0 ∧
    deriv (fun τ ↦ cellTotalEnergy G explosionMesh 0 0 (tecWitnessTraj τ) 0) 0 +
      (r₁ ^ 2 * (fhat (0 : Fin 2).succ 2 + fhat (0 : Fin 2).succ 0 * Φ 0 r₁ -
          (1 / (8 * Real.pi * G)) * (Φ 0 r₁ * deriv (fun τ ↦ Φ' τ r₁) 0 -
            deriv (fun τ ↦ Φ τ r₁) 0 * Φ' 0 r₁)) -
        r₀ ^ 2 * (fhat (0 : Fin 2).castSucc 2 + fhat (0 : Fin 2).castSucc 0 * Φ 0 r₀ -
          (1 / (8 * Real.pi * G)) * (Φ 0 r₀ * deriv (fun τ ↦ Φ' τ r₀) 0 -
            deriv (fun τ ↦ Φ τ r₀) 0 * Φ' 0 r₀))) ≠ 0 := by
  intro G r₀ r₁ fhat Φ Φ'
  have hx := isIntervalMesh_explosionMesh; have hbc := validRadialPoissonBC_explosionMesh
  have hpi := Real.pi_ne_zero; have hG_ne : G ≠ 0 := div_ne_zero one_ne_zero (by positivity)
  have h4piG : 4 * Real.pi * G = 1 := by dsimp only [G]; field_simp [hpi]
  have h8piG : 1 / (8 * Real.pi * G) = 1 / 2 := by dsimp only [G]; field_simp [hpi]; norm_num
  have hx00 : explosionMesh (0 : Fin 2).castSucc = 0 := by simp [explosionMesh_def]
  have hx01 : explosionMesh (0 : Fin 2).succ = 1 := by simp [explosionMesh_def]
  have hx10 : explosionMesh (1 : Fin 2).castSucc = 1 := by simp [explosionMesh_def]
  have hxlast : explosionMesh (Fin.last 2) = 2 := by simp [explosionMesh_def]
  have h0 : tecWitnessTraj 0 = tecWitnessState := by simp [tecWitnessTraj_def]
  have hdeg : ∀ τ, IsVectorBrokenPoly 0 (tecWitnessTraj τ) := fun τ ↦
    isVectorBrokenPoly_tecWitnessState.add (isVectorBrokenPoly_tecWitnessDeriv.smul τ)
  have hdiff : ∀ (i : Fin 3) (j : Fin 2), ∀ m ≤ 0,
      DifferentiableAt ℝ (fun τ ↦ (tecWitnessTraj τ i j).coeff m) 0 := fun i j m _ ↦ by
    have heq : (fun τ ↦ (tecWitnessTraj τ i j).coeff m) = fun τ ↦ (tecWitnessState i j).coeff m +
        τ * (tecWitnessDeriv i j).coeff m := funext fun τ ↦ by simp [tecWitnessTraj_def]
    rw [heq]; fun_prop
  obtain ⟨hderiv0, hscheme⟩ := tecWitness_satisfies_semiDiscrete
  obtain ⟨hf1_pos, _, hf20, hf22⟩ := tecWitness_flux_props
  set f0 := wbInterfaceFlux .reflecting 0 (6 / 5) G laneEmdenTheta5 explosionMesh tecWitnessState
  have hM0 : cellRSqMoment explosionMesh 0 = 1 / 3 := by
    rw [cellRSqMoment_eq]; norm_num [explosionMesh_def]
  have hM1 : cellRSqMoment explosionMesh 1 = 7 / 3 := by
    rw [cellRSqMoment_eq]; norm_num [explosionMesh_def]
  have hf20' : f0 2 0 = 0 := hf20
  have hρdot0 : tecWitnessDeriv 0 0 = Polynomial.C (-3 * f0 1 0) := by
    have hdg : dgFluxCell (6 / 5) explosionMesh tecWitnessState f0 0 (singleComp 0 0 1) =
        -f0 1 0 := by simp [dgFluxCell_singleComp_eq, explosionMesh_def]
    rw [tecWitnessDeriv_def]; simp only [Matrix.cons_val_zero]; rw [hdg, hM0]; congr 1; ring
  have hρdot1 : tecWitnessDeriv 0 1 = Polynomial.C (3 / 7 * f0 1 0) := by
    have hdg : dgFluxCell (6 / 5) explosionMesh tecWitnessState f0 1 (singleComp 0 1 1) =
        f0 1 0 := by simp [dgFluxCell_singleComp_eq, explosionMesh_def, hf20']
    rw [tecWitnessDeriv_def]; simp only [Matrix.cons_val_zero]; rw [hdg, hM1]; congr 1; ring
  have hnonstat : tecWitnessDeriv 0 0 ≠ 0 := by
    rw [hρdot0]; intro h; have := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h; simp at this; linarith
  have hphys : ∀ j : Fin 2, ∀ r ∈ meshCell explosionMesh j,
      IsPhysicalEulerState (6 / 5) (evalVectorCell (tecWitnessTraj 0) j r) := fun j _ _ ↦ by
    rw [h0, isPhysicalEulerState_iff]
    fin_cases j <;> simp [tecWitnessState_def, statePressure_def, stateInternalEnergy_def] <;>
      norm_num
  refine ⟨hphys, hdeg, hdiff, hscheme, hnonstat,
    semiDiscrete_global_totalEnergy_conservation .reflecting hG_ne hx rfl hdeg hdiff hscheme
      (by rw [h0]; exact hf22), ?_⟩
  have hrep := semiDiscrete_cell_totalEnergy_conservation_potentialDeriv .reflecting hG_ne hx hbc 0
    hdeg hdiff hscheme 0; dsimp only at hrep
  have hm1 : (1 : ℝ) ∈ Icc (explosionMesh 0) (explosionMesh (Fin.last 2)) := by
    simp [explosionMesh_def]
  have hF_eval : ∀ (ρ : Fin 2 → ℝ[X]) (c : ℝ), ρ 0 = Polynomial.C c →
      discreteGravFlux G explosionMesh 0 ρ 1 = c / 3 := fun ρ c hc ↦ by
    have hr := discreteGravFlux_cell_rec G hx 0 ρ (j := 0) (r := 1) (by simp [explosionMesh_def])
    rw [show discreteGravFlux G explosionMesh 0 ρ (explosionMesh (0 : Fin 2).castSucc) = 0 by
      simp [discreteGravFlux_def, explosionMesh_def], zero_add, h4piG, one_mul, hc] at hr
    simp only [Polynomial.eval_C, intervalIntegral.integral_const_mul] at hr
    rw [← hx01, ← cellRSqMoment_def, hM0] at hr; exact hr.trans (by ring)
  have hΦ_eval : ∀ (ρ : Fin 2 → ℝ[X]) (c0 c1 : ℝ), IsBrokenPoly 0 ρ → ρ 0 = Polynomial.C c0 →
      ρ 1 = Polynomial.C c1 → discretePotential G explosionMesh 0 0 ρ 1 =
        -(3 / 2) * (c1 / 3) - (c0 / 3 - c1 / 3) * (1 / 2) := fun ρ c0 c1 hρ h0c h1c ↦ by
    have hr := discretePotential_eq_antideriv G hx hbc 0 hρ (j := 1) (r := 1)
      (by simp [explosionMesh_def])
    have hc1 : poissonPolyCoeff G (ρ 1) 1 = c1 / 3 := by
      rw [poissonPolyCoeff_of_pos _ _ le_rfl, h4piG, h1c]; simp; ring
    have hinv : poissonInvSqCoeff G explosionMesh 0 ρ 0 1 = c0 / 3 - c1 / 3 := by
      rw [poissonInvSqCoeff_def, hx10, mul_sq_discretePotentialDeriv G hbc _ hm1, hF_eval ρ c0 h0c,
        h4piG, h1c]; simp
    rw [show (1 : Fin 2).succ = Fin.last 2 from rfl, discretePotential_last, hx10,
      ite_eq_right one_ne_zero, Finset.Icc_self, Finset.sum_singleton, hc1, hinv, hxlast] at hr
    norm_num at hr; linarith
  have hΦ'01 : discretePotentialDeriv G explosionMesh 0 (tecWitnessTraj 0 0) 1 = 1 / 3 := by
    rw [h0, discretePotentialDeriv_def, ite_eq_right one_ne_zero, one_pow, div_one,
      hF_eval (tecWitnessState 0) 1 (by simp [tecWitnessState_def])]
  have hΦ01 : discretePotential G explosionMesh 0 0 (tecWitnessTraj 0 0) 1 = -(1 / 2) := by
    rw [h0]; have := hΦ_eval (tecWitnessState 0) 1 1 (isVectorBrokenPoly_tecWitnessState 0)
      (by simp [tecWitnessState_def]) (by simp [tecWitnessState_def]); linarith
  have hdΦ'1 : deriv (fun τ ↦ discretePotentialDeriv G explosionMesh 0 (tecWitnessTraj τ 0) 1) 0 =
      -f0 1 0 := by
    rw [(hasDerivAt_discretePotentialDeriv_time G hx 0 (fun τ ↦ (hdeg τ) 0) (hdiff 0) hm1).deriv,
      hderiv0, discretePotentialDeriv_def, ite_eq_right one_ne_zero, one_pow, div_one,
      hF_eval (tecWitnessDeriv 0) (-3 * f0 1 0) hρdot0]; ring
  have hdΦ1 : deriv (fun τ ↦ discretePotential G explosionMesh 0 0 (tecWitnessTraj τ 0) 1) 0 =
      5 / 14 * f0 1 0 := by
    rw [(hasDerivAt_discretePotential_time G hx hbc 0 (fun τ ↦ (hdeg τ) 0) (hdiff 0) hm1).deriv,
      hderiv0]
    have := hΦ_eval (tecWitnessDeriv 0) (-3 * f0 1 0) (3 / 7 * f0 1 0)
      (isVectorBrokenPoly_tecWitnessDeriv 0) hρdot0 hρdot1; linarith
  dsimp only [fhat, Φ, Φ']; rw [show r₀ = 0 from hx00, show r₁ = 1 from hx01]
  rw [hx00, hx01, zero_pow two_ne_zero, zero_mul, sub_zero, one_pow, one_mul, h8piG, hΦ01, hdΦ'1,
    hdΦ1, hΦ'01] at hrep
  rw [zero_pow two_ne_zero, zero_mul, sub_zero, one_pow, one_mul, h8piG, hΦ01, hdΦ'1, hdΦ1, hΦ'01]
  linarith

end PropSemiErrataWitness

end Papers.arxiv_2205_04448
