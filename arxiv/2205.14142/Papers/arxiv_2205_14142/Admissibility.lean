module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2205_14142.Defs
import Papers.arxiv_2205_14142.Bregman
import Papers.arxiv_2205_14142.DistinguishingEstimator
import Papers.arxiv_2205_14142.BregmanConvex
import Papers.arxiv_2205_14142.BregmanReal
import Papers.arxiv_2205_14142.BregmanTwoOutcome
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Compactness.Compact

/-!
# Inadmissibility of Refineable and Constant-Probability Measurements (Section 5)

This module formalizes Section 5 (Lemmas 5.1, 5.2, and the identity-measurement admissibility
characterization) of *Only Classical Parameterised States have Optimal Measurements under Least
Squares Loss* (`arXiv:2205.14142`).

## Main results

* `refineable_inadmissible`, `refineable_inadmissible_of_bregman_sep`,
  `refineable_inadmissible_of_closure`, `refineable_inadmissible_real`, &
  `refineable_inadmissible_leastSquares` (Lemma 5.1 / `lem:refinable_inadmis`; see
  `RefineableCounterexample` for a counterexample on a non-open, non-closed convex `Θ ⊆ ℝ²`
  where `g` does not extend as a Bregman generator to `closure Θ`).
* `constProb_inadmissible` & `constProb_inadmissible_leastSquares` (Lemma 5.2 /
  `lem:const_prob_inadmis`, holding on **arbitrary** convex `Θ ⊆ ℝ^N` for general Bregman
  divergences without topological hypotheses).
* `identityMeasurement_admissible_iff_const_bregman` & `identityMeasurement_admissible_iff_const`
  (Section 5 corollary, holding on **arbitrary** convex `Θ ⊆ ℝ^N` for general Bregman divergences).
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset MeasureTheory Filter Cslib.Quantum
open Cslib.MachineLearning.OnlineLearning.OCO
open scoped ComplexOrder Topology RealInnerProductSpace

/-! ### Lemma 5.1 (`lem:refinable_inadmis`) and Lemma 5.2 (`lem:const_prob_inadmis`) -/

/-- Refined POVM obtained by following outcome `i₀` of a Kraus measurement `K` with a binary
POVM `M : POVM Bool ι` on the post-measurement state. -/
private noncomputable def refinePOVM {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    [DecidableEq A] (K : KrausMeasurement A ι) (i₀ : A) (M : POVM Bool ι) :
    POVM (Sum Bool {i : A // i ≠ i₀}) ι where
  effect x := match x with
    | Sum.inl b => (K.op i₀)ᴴ * M.effect b * K.op i₀
    | Sum.inr i => K.toPOVM.effect i.1
  posSemidef x := by
    cases x with
    | inl b => exact (M.posSemidef b).conjTranspose_mul_mul_same (K.op i₀)
    | inr i => exact K.toPOVM.posSemidef i.1
  sum_effect := by
    rw [Fintype.sum_sum_type, ← Finset.sum_mul, ← Finset.mul_sum, M.sum_effect, Matrix.mul_one]
    have hcomp : (K.op i₀)ᴴ * K.op i₀ + ∑ i : {i : A // i ≠ i₀}, K.toPOVM.effect i.1 =
        ∑ i : A, K.toPOVM.effect i := by
      have hsub : ∑ i : {i : A // i ≠ i₀}, K.toPOVM.effect i.1 =
          ∑ i ∈ Finset.univ.erase i₀, K.toPOVM.effect i :=
        Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_erase.mpr
          ⟨x.2, Finset.mem_univ _⟩) (fun x _ y _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub, ← K.toPOVM_effect i₀, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact hcomp.trans K.toPOVM.sum_effect

/-- Shared core of Lemma 5.1 (`lem:refinable_inadmis`): given the conclusion of Lemma D.2 on `Θ`
for a Bregman generator `g`, every refineable Kraus measurement is inadmissible. -/
private theorem refineable_inadmissible_of_nonconst {E A ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E} (hg : IsBregmanGenerator Θ g gradg)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {K : KrausMeasurement A ι} (href : IsRefineable ρ Θ K)
    (hD2 : ∀ (i₀ : A) (M : POVM (Sum Bool {i : A // i ≠ i₀}) ι)
      (b₁ b₂ : Sum Bool {i : A // i ≠ i₀}) (θ₁ θ₂ : E),
      θ₁ ∈ Θ → θ₂ ∈ Θ →
      M.densityProb (ρ θ₁) b₁ * M.densityProb (ρ θ₂) b₂ ≠
        M.densityProb (ρ θ₂) b₁ * M.densityProb (ρ θ₁) b₂ →
      ∃ est : Sum Bool {i : A // i ≠ i₀} → E,
        IsAdmissibleEstimator (fun θ b => M.densityProb (ρ θ) b) Θ
          (bregmanDiv g gradg) est ∧ est b₁ ≠ est b₂) :
    ¬ IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) K.toPOVM := by
  classical
  obtain ⟨i₀, θ₁, θ₂, h1, h2, hp1, hp2, hpost_ne⟩ := href
  have hσ₁ : IsDensityMatrix (K.postState (ρ θ₁) i₀) := K.isDensityMatrix_postState (hρ θ₁ h1) hp1
  have hσ₂ : IsDensityMatrix (K.postState (ρ θ₂) i₀) := K.isDensityMatrix_postState (hρ θ₂ h2) hp2
  have hΔ : (K.postState (ρ θ₁) i₀ - K.postState (ρ θ₂) i₀).IsHermitian :=
    hσ₁.posSemidef.isHermitian.sub hσ₂.posSemidef.isHermitian
  let M : POVM Bool ι := helstromPOVM hΔ
  have htd_pos : 0 < traceDistance (K.postState (ρ θ₁) i₀) (K.postState (ρ θ₂) i₀) :=
    lt_of_le_of_ne (traceDistance_nonneg _ _)
      (Ne.symm (mt (traceDistance_eq_zero_iff _ _).mp hpost_ne))
  have hM_diff : M.densityProb (K.postState (ρ θ₁) i₀) false ≠
      M.densityProb (K.postState (ρ θ₂) i₀) false := by
    have hgap := helstromPOVM_densityProb_sub_false hΔ
      (by rw [hσ₁.trace_eq_one, hσ₂.trace_eq_one])
    intro heq
    change M.densityProb (K.postState (ρ θ₁) i₀) false -
      M.densityProb (K.postState (ρ θ₂) i₀) false = _ at hgap
    linarith
  let MF : POVM (Sum Bool {i : A // i ≠ i₀}) ι := refinePOVM K i₀ M
  have hMF_inl_sum : ∀ θ, MF.densityProb (ρ θ) (Sum.inl false) +
      MF.densityProb (ρ θ) (Sum.inl true) = K.toPOVM.densityProb (ρ θ) i₀ := fun θ => by
    simp only [POVM.densityProb, MF, refinePOVM, ← Complex.add_re, ← Matrix.trace_add,
      ← Matrix.add_mul]
    have hsum : (K.op i₀)ᴴ * M.effect false + (K.op i₀)ᴴ * M.effect true = (K.op i₀)ᴴ := by
      have hm : M.effect false + M.effect true = 1 := by
        simpa [Fintype.sum_bool, add_comm] using M.sum_effect
      rw [← Matrix.mul_add, hm, Matrix.mul_one]
    rw [hsum]; rfl
  have hMF_inl_prob : ∀ θ, 0 < K.toPOVM.densityProb (ρ θ) i₀ → ∀ b : Bool,
      MF.densityProb (ρ θ) (Sum.inl b) =
        K.toPOVM.densityProb (ρ θ) i₀ * M.densityProb (K.postState (ρ θ) i₀) b := fun θ hpos b => by
    have htr : ((K.op i₀)ᴴ * M.effect b * K.op i₀ * ρ θ).trace =
        (M.effect b * (K.op i₀ * ρ θ * (K.op i₀)ᴴ)).trace := by
      calc ((K.op i₀)ᴴ * M.effect b * K.op i₀ * ρ θ).trace
          = ((K.op i₀)ᴴ * (M.effect b * K.op i₀ * ρ θ)).trace := by simp only [Matrix.mul_assoc]
        _ = (M.effect b * K.op i₀ * ρ θ * (K.op i₀)ᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (M.effect b * (K.op i₀ * ρ θ * (K.op i₀)ᴴ)).trace := by simp only [Matrix.mul_assoc]
    change ((K.op i₀)ᴴ * M.effect b * K.op i₀ * ρ θ).trace.re =
      K.toPOVM.densityProb (ρ θ) i₀ *
        (M.effect b * ((K.toPOVM.densityProb (ρ θ) i₀)⁻¹ • (K.op i₀ * ρ θ * (K.op i₀)ᴴ))).trace.re
    rw [htr, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_inv_cancel_left₀ hpos.ne']
  -- Lift any estimator `estF` for `K.toPOVM` to `MF` with identical risk
  let liftEst : (A → E) → (Sum Bool {i : A // i ≠ i₀} → E) := fun estF x => match x with
    | Sum.inl _ => estF i₀
    | Sum.inr i => estF i.1
  have hlift_risk : ∀ (estF : A → E) (θ : E),
      quantumRisk ρ (bregmanDiv g gradg) MF (liftEst estF) θ =
        quantumRisk ρ (bregmanDiv g gradg) K.toPOVM estF θ := fun estF θ => by
    simp only [quantumRisk_eq_sum, Fintype.sum_sum_type, Fintype.sum_bool, liftEst]
    have h1 : MF.densityProb (ρ θ) (Sum.inl true) * bregmanDiv g gradg (estF i₀) θ +
        MF.densityProb (ρ θ) (Sum.inl false) * bregmanDiv g gradg (estF i₀) θ =
        K.toPOVM.densityProb (ρ θ) i₀ * bregmanDiv g gradg (estF i₀) θ := by
      rw [← add_mul, add_comm (MF.densityProb (ρ θ) (Sum.inl true)), hMF_inl_sum]
    rw [h1]
    have hsub : ∑ i : {i : A // i ≠ i₀}, MF.densityProb (ρ θ) (Sum.inr i) *
          bregmanDiv g gradg (estF i.1) θ =
        ∑ i ∈ Finset.univ.erase i₀, K.toPOVM.densityProb (ρ θ) i *
          bregmanDiv g gradg (estF i) θ :=
      Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun x _ y _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub]
    exact Finset.add_sum_erase Finset.univ
      (fun a => K.toPOVM.densityProb (ρ θ) a * bregmanDiv g gradg (estF a) θ) (Finset.mem_univ i₀)
  have hle_MF : MeasurementAtLeastAsGood ρ Θ (bregmanDiv g gradg) MF K.toPOVM := by
    intro estF hF
    refine ⟨liftEst estF, fun x => by cases x <;> exact hF _, fun θ _ => (hlift_risk estF θ).le⟩
  -- Show `¬ K.toPOVM ⪯ MF` using Lemma D.2 and Lemma D.3
  have hdet_MF : MF.densityProb (ρ θ₁) (Sum.inl false) * MF.densityProb (ρ θ₂) (Sum.inl true) ≠
      MF.densityProb (ρ θ₂) (Sum.inl false) * MF.densityProb (ρ θ₁) (Sum.inl true) := by
    rw [hMF_inl_prob θ₁ hp1 false, hMF_inl_prob θ₁ hp1 true,
      hMF_inl_prob θ₂ hp2 false, hMF_inl_prob θ₂ hp2 true]
    have hs1 : M.densityProb (K.postState (ρ θ₁) i₀) false +
        M.densityProb (K.postState (ρ θ₁) i₀) true = 1 := by
      have := M.sum_densityProb (K.postState (ρ θ₁) i₀)
      rw [Fintype.sum_bool, hσ₁.trace_eq_one, Complex.one_re] at this; linarith
    have hs2 : M.densityProb (K.postState (ρ θ₂) i₀) false +
        M.densityProb (K.postState (ρ θ₂) i₀) true = 1 := by
      have := M.sum_densityProb (K.postState (ρ θ₂) i₀)
      rw [Fintype.sum_bool, hσ₂.trace_eq_one, Complex.one_re] at this; linarith
    intro heq
    have hfac : K.toPOVM.densityProb (ρ θ₁) i₀ * K.toPOVM.densityProb (ρ θ₂) i₀ *
        (M.densityProb (K.postState (ρ θ₁) i₀) false -
          M.densityProb (K.postState (ρ θ₂) i₀) false) = 0 := by
      have h1' : M.densityProb (K.postState (ρ θ₁) i₀) true =
          1 - M.densityProb (K.postState (ρ θ₁) i₀) false := by linarith
      have h2' : M.densityProb (K.postState (ρ θ₂) i₀) true =
          1 - M.densityProb (K.postState (ρ θ₂) i₀) false := by linarith
      rw [h1', h2'] at heq
      linarith
    have hsub0 := (mul_eq_zero.mp hfac).resolve_left (mul_pos hp1 hp2).ne'
    exact hM_diff (sub_eq_zero.mp hsub0)
  obtain ⟨estMF, hadmMF, hne_MF⟩ :=
    hD2 i₀ MF (Sum.inl false) (Sum.inl true) θ₁ θ₂ h1 h2 hdet_MF
  have hnot_F : ¬ MeasurementAtLeastAsGood ρ Θ (bregmanDiv g gradg) K.toPOVM MF := by
    intro hFle
    obtain ⟨estF, hF_mem, hleF⟩ := hFle estMF hadmMF.1
    have hlift_le : ∀ θ ∈ Θ, quantumRisk ρ (bregmanDiv g gradg) MF (liftEst estF) θ ≤
        quantumRisk ρ (bregmanDiv g gradg) MF estMF θ := fun θ hθ =>
      (hlift_risk estF θ).le.trans (hleF θ hθ)
    have hsame : ∀ θ ∈ Θ, classicalRisk (fun θ' x => MF.densityProb (ρ θ') x)
        (bregmanDiv g gradg) (liftEst estF) θ =
        classicalRisk (fun θ' x => MF.densityProb (ρ θ') x) (bregmanDiv g gradg) estMF θ := by
      intro θ hθ
      refine le_antisymm (hlift_le θ hθ) ?_
      by_contra hlt
      push Not at hlt
      exact hadmMF.2 (liftEst estF) (fun x => by cases x <;> exact hF_mem _)
        ⟨hlift_le, θ, hθ, hlt⟩
    -- Both `Sum.inl false` and `Sum.inl true` occur with positive probability at `θ₁` or `θ₂`
    have hae_eq : ∀ θ ∈ Θ, ∀ x, 0 < MF.densityProb (ρ θ) x → liftEst estF x = estMF x := by
      intro θ hθ x hpos
      by_contra hne_x
      exact (inadmissible_of_same_risk_not_ae_eq hg
        (fun θ' hθ' y => MF.densityProb_nonneg (hρ θ' hθ').posSemidef y)
        (fun y => by cases y <;> exact hF_mem _) hadmMF.1 hsame ⟨θ, hθ, x, hpos, hne_x⟩).2 hadmMF
    have hp_nn' (θ : E) (hθ : θ ∈ Θ) (x : _) : 0 ≤ MF.densityProb (ρ θ) x :=
      MF.densityProb_nonneg (hρ θ hθ).posSemidef x
    have hor : (0 < MF.densityProb (ρ θ₁) (Sum.inl false) ∧
        0 < MF.densityProb (ρ θ₂) (Sum.inl true)) ∨
        (0 < MF.densityProb (ρ θ₂) (Sum.inl false) ∧
        0 < MF.densityProb (ρ θ₁) (Sum.inl true)) := by
      by_contra hneither
      push Not at hneither
      have hprod1 : MF.densityProb (ρ θ₁) (Sum.inl false) *
          MF.densityProb (ρ θ₂) (Sum.inl true) = 0 := by
        by_cases h : 0 < MF.densityProb (ρ θ₁) (Sum.inl false)
        · have h0 := le_antisymm (hneither.1 h) (hp_nn' θ₂ h2 _)
          simp [h0]
        · have h0 := le_antisymm (not_lt.mp h) (hp_nn' θ₁ h1 _)
          simp [h0]
      have hprod2 : MF.densityProb (ρ θ₂) (Sum.inl false) *
          MF.densityProb (ρ θ₁) (Sum.inl true) = 0 := by
        by_cases h : 0 < MF.densityProb (ρ θ₂) (Sum.inl false)
        · have h0 := le_antisymm (hneither.2 h) (hp_nn' θ₁ h1 _)
          simp [h0]
        · have h0 := le_antisymm (not_lt.mp h) (hp_nn' θ₂ h2 _)
          simp [h0]
      exact hdet_MF (hprod1.trans hprod2.symm)
    rcases hor with ⟨hf, ht⟩ | ⟨hf, ht⟩
    · have e1 := hae_eq θ₁ h1 (Sum.inl false) hf
      have e2 := hae_eq θ₂ h2 (Sum.inl true) ht
      exact hne_MF (e1.symm.trans e2)
    · have e1 := hae_eq θ₂ h2 (Sum.inl false) hf
      have e2 := hae_eq θ₁ h1 (Sum.inl true) ht
      exact hne_MF (e1.symm.trans e2)
  exact not_isAdmissibleMeasurement_of_dominates ⟨hle_MF, hnot_F⟩

/-- **Lemma 5.1 (`lem:refinable_inadmis`, open or closed convex Bregman case)**: on any open or
closed convex `Θ ⊆ E` (`[FiniteDimensional ℝ E]`) with any Bregman divergence loss, every
refineable measurement is inadmissible. -/
theorem refineable_inadmissible {E A ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (hΘ_oc : IsOpen Θ ∨ IsClosed Θ)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {K : KrausMeasurement A ι} (href : IsRefineable ρ Θ K) :
    ¬ IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) K.toPOVM := by
  classical
  exact refineable_inadmissible_of_nonconst hg hρ href fun _ M _ _ _ _ h1 h2 hdet =>
    exists_admissible_ne_of_nonproportional hg hΘ_oc
      (fun θ hθ b => M.densityProb_nonneg (hρ θ hθ).posSemidef b) h1 h2 hdet

/-- **Lemma 5.1 (`lem:refinable_inadmis`, arbitrary 1D convex Bregman case)**: on **any** convex
`Θ ⊆ ℝ` (open, closed, or half-open) with any Bregman divergence loss, every refineable
measurement is inadmissible. -/
theorem refineable_inadmissible_real {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    {Θ : Set ℝ} {g gradg : ℝ → ℝ}
    (hg : IsBregmanGenerator Θ g gradg)
    {ρ : ℝ → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {K : KrausMeasurement A ι} (href : IsRefineable ρ Θ K) :
    ¬ IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) K.toPOVM := by
  classical
  exact refineable_inadmissible_of_nonconst hg hρ href fun _ M _ _ _ _ h1 h2 hdet =>
    exists_admissible_ne_of_nonproportional_real hg
      (fun θ hθ b => M.densityProb_nonneg (hρ θ hθ).posSemidef b) h1 h2 hdet

/-- **Lemma 5.1 (`lem:refinable_inadmis`, arbitrary convex least-squares case)**: on any convex
`Θ ⊆ E` under least-squares loss, every refineable measurement is inadmissible. -/
theorem refineable_inadmissible_leastSquares {E A ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {Θ : Set E} (hΘ : Convex ℝ Θ)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {K : KrausMeasurement A ι} (href : IsRefineable ρ Θ K) :
    ¬ IsAdmissibleMeasurement ρ Θ leastSquaresLoss K.toPOVM := by
  classical
  have hL : leastSquaresLoss = bregmanDiv (fun z : E => ‖z‖ ^ 2) (fun z : E => (2 : ℝ) • z) := by
    ext x y; exact (bregmanDiv_sq_norm x y).symm
  rw [hL]
  exact refineable_inadmissible_of_nonconst (isBregmanGenerator_leastSquares hΘ) hρ href
    fun _ M _ _ _ _ h1 h2 hdet => by
      simpa [← hL] using exists_admissible_ne_of_nonproportional_leastSquares hΘ
        (fun θ hθ b => M.densityProb_nonneg (hρ θ hθ).posSemidef b) h1 h2 hdet

/-- **Lemma 5.1 (`lem:refinable_inadmis`, sharp Bregman separation criterion)**: in any real Hilbert
space `E` and on any convex `Θ ⊆ E` with any Bregman generator `g`, if a Kraus measurement `K` is
refineable at outcome `i₀` between `θ₁, θ₂ ∈ Θ` and the two-point Bregman sum is bounded away from
zero (`∃ c > 0, ∀ y ∈ Θ, c ≤ B_g(y, θ₁) + B_g(y, θ₂)`), then `K` is inadmissible. -/
theorem refineable_inadmissible_of_bregman_sep {E A ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E} (hg : IsBregmanGenerator Θ g gradg)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {K : KrausMeasurement A ι} {i₀ : A} {θ₁ θ₂ : E}
    (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ)
    (hp1 : 0 < K.toPOVM.densityProb (ρ θ₁) i₀) (hp2 : 0 < K.toPOVM.densityProb (ρ θ₂) i₀)
    (hpost_ne : K.postState (ρ θ₁) i₀ ≠ K.postState (ρ θ₂) i₀)
    {c : ℝ} (hc : 0 < c)
    (hsep : ∀ y ∈ Θ, c ≤ bregmanDiv g gradg y θ₁ + bregmanDiv g gradg y θ₂) :
    ¬ IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) K.toPOVM := by
  classical
  have hσ₁ : IsDensityMatrix (K.postState (ρ θ₁) i₀) := K.isDensityMatrix_postState (hρ θ₁ h1) hp1
  have hσ₂ : IsDensityMatrix (K.postState (ρ θ₂) i₀) := K.isDensityMatrix_postState (hρ θ₂ h2) hp2
  have hΔ : (K.postState (ρ θ₁) i₀ - K.postState (ρ θ₂) i₀).IsHermitian :=
    hσ₁.posSemidef.isHermitian.sub hσ₂.posSemidef.isHermitian
  let M : POVM Bool ι := helstromPOVM hΔ
  have htd_pos : 0 < traceDistance (K.postState (ρ θ₁) i₀) (K.postState (ρ θ₂) i₀) :=
    lt_of_le_of_ne (traceDistance_nonneg _ _)
      (Ne.symm (mt (traceDistance_eq_zero_iff _ _).mp hpost_ne))
  have hM_diff : M.densityProb (K.postState (ρ θ₁) i₀) false ≠
      M.densityProb (K.postState (ρ θ₂) i₀) false := by
    have hgap := helstromPOVM_densityProb_sub_false hΔ
      (by rw [hσ₁.trace_eq_one, hσ₂.trace_eq_one])
    intro heq
    change M.densityProb (K.postState (ρ θ₁) i₀) false -
      M.densityProb (K.postState (ρ θ₂) i₀) false = _ at hgap
    linarith
  let MF : POVM (Sum Bool {i : A // i ≠ i₀}) ι := refinePOVM K i₀ M
  have hMF_inl_sum : ∀ θ, MF.densityProb (ρ θ) (Sum.inl false) +
      MF.densityProb (ρ θ) (Sum.inl true) = K.toPOVM.densityProb (ρ θ) i₀ := fun θ => by
    simp only [POVM.densityProb, MF, refinePOVM, ← Complex.add_re, ← Matrix.trace_add,
      ← Matrix.add_mul]
    have hsum : (K.op i₀)ᴴ * M.effect false + (K.op i₀)ᴴ * M.effect true = (K.op i₀)ᴴ := by
      have hm : M.effect false + M.effect true = 1 := by
        simpa [Fintype.sum_bool, add_comm] using M.sum_effect
      rw [← Matrix.mul_add, hm, Matrix.mul_one]
    rw [hsum]; rfl
  have hMF_inl_prob : ∀ θ, 0 < K.toPOVM.densityProb (ρ θ) i₀ → ∀ b : Bool,
      MF.densityProb (ρ θ) (Sum.inl b) =
        K.toPOVM.densityProb (ρ θ) i₀ * M.densityProb (K.postState (ρ θ) i₀) b := fun θ hpos b => by
    have htr : ((K.op i₀)ᴴ * M.effect b * K.op i₀ * ρ θ).trace =
        (M.effect b * (K.op i₀ * ρ θ * (K.op i₀)ᴴ)).trace := by
      calc ((K.op i₀)ᴴ * M.effect b * K.op i₀ * ρ θ).trace
          = ((K.op i₀)ᴴ * (M.effect b * K.op i₀ * ρ θ)).trace := by simp only [Matrix.mul_assoc]
        _ = (M.effect b * K.op i₀ * ρ θ * (K.op i₀)ᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (M.effect b * (K.op i₀ * ρ θ * (K.op i₀)ᴴ)).trace := by simp only [Matrix.mul_assoc]
    change ((K.op i₀)ᴴ * M.effect b * K.op i₀ * ρ θ).trace.re =
      K.toPOVM.densityProb (ρ θ) i₀ *
        (M.effect b * ((K.toPOVM.densityProb (ρ θ) i₀)⁻¹ • (K.op i₀ * ρ θ * (K.op i₀)ᴴ))).trace.re
    rw [htr, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_inv_cancel_left₀ hpos.ne']
  -- Step 1: `MF ⪯ K.toPOVM` via lifting estimators
  have hle_MF : MeasurementAtLeastAsGood ρ Θ (bregmanDiv g gradg) MF K.toPOVM := by
    intro estF hF
    let liftEst : Sum Bool {i : A // i ≠ i₀} → E := fun x => match x with
      | Sum.inl _ => estF i₀
      | Sum.inr i => estF i.1
    refine ⟨liftEst, fun x => by cases x <;> exact hF _, fun θ _ => ?_⟩
    simp only [quantumRisk_eq_sum, Fintype.sum_sum_type, Fintype.sum_bool, liftEst]
    have h1' : MF.densityProb (ρ θ) (Sum.inl true) * bregmanDiv g gradg (estF i₀) θ +
        MF.densityProb (ρ θ) (Sum.inl false) * bregmanDiv g gradg (estF i₀) θ =
        K.toPOVM.densityProb (ρ θ) i₀ * bregmanDiv g gradg (estF i₀) θ := by
      rw [← add_mul, add_comm (MF.densityProb (ρ θ) (Sum.inl true)), hMF_inl_sum]
    rw [h1']
    have hsub : ∑ i : {i : A // i ≠ i₀}, MF.densityProb (ρ θ) (Sum.inr i) *
          bregmanDiv g gradg (estF i.1) θ =
        ∑ i ∈ Finset.univ.erase i₀, K.toPOVM.densityProb (ρ θ) i *
          bregmanDiv g gradg (estF i) θ :=
      Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun x _ y _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub, Finset.add_sum_erase Finset.univ
      (fun a => K.toPOVM.densityProb (ρ θ) a * bregmanDiv g gradg (estF a) θ) (Finset.mem_univ i₀)]
  -- Step 2: Analyze the concave infimum function `I u = inf_{y ∈ Θ} ((1-u) B(y,θ₁) + u B(y,θ₂))`
  let val : ℝ → E → ℝ := fun u y =>
    (1 - u) * bregmanDiv g gradg y θ₁ + u * bregmanDiv g gradg y θ₂
  let I : ℝ → ℝ := fun u => sInf {r : ℝ | ∃ y ∈ Θ, r = val u y}
  have hval_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Θ, 0 ≤ val u y := fun u hu y hy =>
    add_nonneg (mul_nonneg (by linarith [hu.2]) (bregmanDiv_nonneg hg hy h1))
      (mul_nonneg hu.1 (bregmanDiv_nonneg hg hy h2))
  have hset_ne : ∀ u : ℝ, {r : ℝ | ∃ y ∈ Θ, r = val u y}.Nonempty := fun u =>
    ⟨val u θ₁, θ₁, h1, rfl⟩
  have hset_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, BddBelow {r : ℝ | ∃ y ∈ Θ, r = val u y} :=
    fun u hu => ⟨0, by rintro r ⟨y, hy, rfl⟩; exact hval_nn u hu y hy⟩
  have hI_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Θ, I u ≤ val u y := fun u hu y hy =>
    csInf_le (hset_bdd u hu) ⟨y, hy, rfl⟩
  have hI_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ I u := fun u hu =>
    le_csInf (hset_ne u) (by rintro r ⟨y, hy, rfl⟩; exact hval_nn u hu y hy)
  have hI0 : I 0 = 0 := by
    refine le_antisymm ?_ (hI_nn 0 ⟨le_rfl, zero_le_one⟩)
    have hle := hI_le 0 ⟨le_rfl, zero_le_one⟩ θ₁ h1
    simpa [val, bregmanDiv_self] using hle
  have hI1 : I 1 = 0 := by
    refine le_antisymm ?_ (hI_nn 1 ⟨zero_le_one, le_rfl⟩)
    have hle := hI_le 1 ⟨zero_le_one, le_rfl⟩ θ₂ h2
    simpa [val, bregmanDiv_self] using hle
  have hI_half_pos : 0 < I (1 / 2) := by
    have hge : c / 2 ≤ I (1 / 2) := by
      refine le_csInf (hset_ne (1 / 2)) ?_
      rintro r ⟨y, hy, rfl⟩
      have hs := hsep y hy
      dsimp only [val]
      linarith
    linarith
  have hI_conc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) I := by
    refine ⟨convex_Icc 0 1, fun u hu v hv a b ha hb hab => ?_⟩
    have huv : a * u + b * v ∈ Set.Icc (0 : ℝ) 1 :=
      convex_Icc (0 : ℝ) 1 hu hv ha hb hab
    simp only [smul_eq_mul]
    refine le_csInf (hset_ne (a * u + b * v)) ?_
    rintro r ⟨y, hy, rfl⟩
    have hlin : val (a * u + b * v) y = a * val u y + b * val v y := by
      dsimp only [val]
      have h1_sub : 1 - (a * u + b * v) = a * (1 - u) + b * (1 - v) := by
        have : a + b = 1 := hab; linarith
      rw [h1_sub]; ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (hI_le u hu y hy) ha)
      (mul_le_mul_of_nonneg_left (hI_le v hv y hy) hb)
  have hI_cont : ContinuousOn I (Set.Icc (0 : ℝ) 1) := by
    have hneg_conv : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun u => -I u) :=
      (hI_conc.neg).subset Set.Ioo_subset_Icc_self (convex_Ioo 0 1)
    have hcont_open : ContinuousOn I (Set.Ioo (0 : ℝ) 1) := by
      have hc := hneg_conv.continuousOn isOpen_Ioo
      simpa using hc.neg
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let B12 : ℝ := bregmanDiv g gradg θ₁ θ₂ + 1
      have hB12_pos : 0 < B12 := by linarith [bregmanDiv_nonneg hg h1 h2]
      refine ⟨ε / B12, div_pos hε hB12_pos, fun v hv hdist => ?_⟩
      rw [Real.dist_eq, hI0, sub_zero, abs_of_nonneg (hI_nn v hv)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1] at hdist
      have hle1 : I v ≤ v * bregmanDiv g gradg θ₁ θ₂ := by
        have h := hI_le v hv θ₁ h1
        simpa [val, bregmanDiv_self] using h
      have hle2 : v * bregmanDiv g gradg θ₁ θ₂ ≤ v * B12 :=
        mul_le_mul_of_nonneg_left (by dsimp only [B12]; linarith) hv.1
      have hlt3 : v * B12 < ε := by
        have := mul_lt_mul_of_pos_right hdist hB12_pos
        rwa [div_mul_cancel₀ _ hB12_pos.ne'] at this
      linarith
    · by_cases hu1 : u = 1
      · subst hu1
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        let B21 : ℝ := bregmanDiv g gradg θ₂ θ₁ + 1
        have hB21_pos : 0 < B21 := by linarith [bregmanDiv_nonneg hg h2 h1]
        refine ⟨ε / B21, div_pos hε hB21_pos, fun v hv hdist => ?_⟩
        rw [Real.dist_eq, hI1, sub_zero, abs_of_nonneg (hI_nn v hv)]
        have h1v_nn : 0 ≤ 1 - v := by linarith [hv.2]
        have h1v_lt : 1 - v < ε / B21 := by
          rw [Real.dist_eq] at hdist
          have : |v - 1| = 1 - v := by rw [abs_sub_comm, abs_of_nonneg h1v_nn]
          linarith
        have hle1 : I v ≤ (1 - v) * bregmanDiv g gradg θ₂ θ₁ := by
          have h := hI_le v hv θ₂ h2
          simpa [val, bregmanDiv_self] using h
        have hle2 : (1 - v) * bregmanDiv g gradg θ₂ θ₁ ≤ (1 - v) * B21 :=
          mul_le_mul_of_nonneg_left (by dsimp only [B21]; linarith) h1v_nn
        have hlt3 : (1 - v) * B21 < ε := by
          have := mul_lt_mul_of_pos_right h1v_lt hB21_pos
          rwa [div_mul_cancel₀ _ hB21_pos.ne'] at this
        linarith
      · have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
        exact (hcont_open.continuousAt (isOpen_Ioo.mem_nhds hu_Ioo)).continuousWithinAt
  -- Step 3: Take `a = inf {u ∈ [0, 1] | I u = M_max}`: `a ∈ (0, 1)`, `I u < I a` for `u < a`
  obtain ⟨u_max, hu_max_mem, hu_max_isMax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hI_cont
  let Mmax : ℝ := I u_max
  have hMmax_pos : 0 < Mmax :=
    lt_of_lt_of_le hI_half_pos (hu_max_isMax ⟨by norm_num, by norm_num⟩)
  let Smax : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ I ⁻¹' {Mmax}
  have hSmax_closed : IsClosed Smax :=
    hI_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSmax_ne : Smax.Nonempty := ⟨u_max, hu_max_mem, rfl⟩
  have hSmax_bdd : BddBelow Smax := ⟨0, fun u hu => hu.1.1⟩
  let a : ℝ := sInf Smax
  have ha_mem : a ∈ Smax := hSmax_closed.csInf_mem hSmax_ne hSmax_bdd
  have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := ha_mem.1
  have hIa : I a = Mmax := ha_mem.2
  have ha_pos : 0 < a := by
    refine lt_of_le_of_ne ha_Icc.1 ?_
    intro h0; rw [← h0, hI0] at hIa; linarith
  have ha_lt1 : a < 1 := by
    refine lt_of_le_of_ne ha_Icc.2 ?_
    intro h1'; rw [h1', hI1] at hIa; linarith
  have hI_lt_of_lt : ∀ u ∈ Set.Icc (0 : ℝ) 1, u < a → I u < I a := fun u hu hlt => by
    have hle : I u ≤ I a := by rw [hIa]; exact hu_max_isMax hu
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hu_S : u ∈ Smax := ⟨hu, heq.trans hIa⟩
    have ha_le : a ≤ u := csInf_le hSmax_bdd hu_S
    linarith
  -- Step 4: Choose prior weight `t ∈ (0, 1)` matching posterior weight `a` at outcome `i₀`
  let p₁ : ℝ := K.toPOVM.densityProb (ρ θ₁) i₀
  let p₂ : ℝ := K.toPOVM.densityProb (ρ θ₂) i₀
  let denom_t : ℝ := a * p₁ + (1 - a) * p₂
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
  have hdenom_t_pos : 0 < denom_t :=
    add_pos (mul_pos ha_pos hp1) (mul_pos h1a_pos hp2)
  let t : ℝ := a * p₁ / denom_t
  have ht_pos : 0 < t := div_pos (mul_pos ha_pos hp1) hdenom_t_pos
  have h1t_eq : 1 - t = (1 - a) * p₂ / denom_t := by
    dsimp only [t]
    rw [one_sub_div hdenom_t_pos.ne']
    congr 1
    dsimp only [denom_t]
    ring
  have h1t_pos : 0 < 1 - t := by rw [h1t_eq]; exact div_pos (mul_pos h1a_pos hp2) hdenom_t_pos
  let C : ℝ := (1 - t) * p₁ + t * p₂
  have hC_pos : 0 < C := add_pos (mul_pos h1t_pos hp1) (mul_pos ht_pos hp2)
  have hC_1a : C * (1 - a) = (1 - t) * p₁ := by
    dsimp only [C]
    rw [h1t_eq]
    dsimp only [t]
    field_simp [hdenom_t_pos.ne']
    ring
  have hC_a : C * a = t * p₂ := by
    dsimp only [C]
    rw [h1t_eq]
    dsimp only [t]
    field_simp [hdenom_t_pos.ne']
    ring
  -- Step 5: Compute the split weights `w₀, w₁` and split parameters `τ₀, τ₁` for `MF`
  let q₁ : ℝ := M.densityProb (K.postState (ρ θ₁) i₀) false
  let q₂ : ℝ := M.densityProb (K.postState (ρ θ₂) i₀) false
  have hq₁_nn : 0 ≤ q₁ := M.densityProb_nonneg hσ₁.posSemidef false
  have hq₂_nn : 0 ≤ q₂ := M.densityProb_nonneg hσ₂.posSemidef false
  have hq₁_t : M.densityProb (K.postState (ρ θ₁) i₀) true = 1 - q₁ := by
    have h := M.sum_densityProb (K.postState (ρ θ₁) i₀)
    rw [Fintype.sum_bool, hσ₁.trace_eq_one, Complex.one_re] at h; dsimp only [q₁]; linarith
  have hq₂_t : M.densityProb (K.postState (ρ θ₂) i₀) true = 1 - q₂ := by
    have h := M.sum_densityProb (K.postState (ρ θ₂) i₀)
    rw [Fintype.sum_bool, hσ₂.trace_eq_one, Complex.one_re] at h; dsimp only [q₂]; linarith
  have h1q₁_nn : 0 ≤ 1 - q₁ := by rw [← hq₁_t]; exact M.densityProb_nonneg hσ₁.posSemidef true
  have h1q₂_nn : 0 ≤ 1 - q₂ := by rw [← hq₂_t]; exact M.densityProb_nonneg hσ₂.posSemidef true
  let w₀ : ℝ := (1 - a) * q₁ + a * q₂
  let w₁ : ℝ := (1 - a) * (1 - q₁) + a * (1 - q₂)
  have hw_sum : w₀ + w₁ = 1 := by dsimp only [w₀, w₁]; ring
  have hw₀_pos : 0 < w₀ := by
    by_contra hle
    push Not at hle
    have ht1 : 0 ≤ (1 - a) * q₁ := mul_nonneg h1a_pos.le hq₁_nn
    have ht2 : 0 ≤ a * q₂ := mul_nonneg ha_pos.le hq₂_nn
    have h1z : (1 - a) * q₁ = 0 := by dsimp only [w₀] at hle; linarith
    have h2z : a * q₂ = 0 := by dsimp only [w₀] at hle; linarith
    have hq1_0 : q₁ = 0 := (mul_eq_zero.mp h1z).resolve_left h1a_pos.ne'
    have hq2_0 : q₂ = 0 := (mul_eq_zero.mp h2z).resolve_left ha_pos.ne'
    exact hM_diff (hq1_0.trans hq2_0.symm)
  have hw₁_pos : 0 < w₁ := by
    by_contra hle
    push Not at hle
    have ht1 : 0 ≤ (1 - a) * (1 - q₁) := mul_nonneg h1a_pos.le h1q₁_nn
    have ht2 : 0 ≤ a * (1 - q₂) := mul_nonneg ha_pos.le h1q₂_nn
    have h1z : (1 - a) * (1 - q₁) = 0 := by dsimp only [w₁] at hle; linarith
    have h2z : a * (1 - q₂) = 0 := by dsimp only [w₁] at hle; linarith
    have hq1_1 : q₁ = 1 := by
      have := (mul_eq_zero.mp h1z).resolve_left h1a_pos.ne'; linarith
    have hq2_1 : q₂ = 1 := by
      have := (mul_eq_zero.mp h2z).resolve_left ha_pos.ne'; linarith
    exact hM_diff (hq1_1.trans hq2_1.symm)
  let τ₀ : ℝ := a * q₂ / w₀
  let τ₁ : ℝ := a * (1 - q₂) / w₁
  have hτ₀_Icc : τ₀ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg ha_pos.le hq₂_nn) hw₀_pos.le, ?_⟩
    rw [div_le_one hw₀_pos]
    dsimp only [w₀]
    linarith [mul_nonneg h1a_pos.le hq₁_nn]
  have hτ₁_Icc : τ₁ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg ha_pos.le h1q₂_nn) hw₁_pos.le, ?_⟩
    rw [div_le_one hw₁_pos]
    dsimp only [w₁]
    linarith [mul_nonneg h1a_pos.le h1q₁_nn]
  have hτ_avg : w₀ * τ₀ + w₁ * τ₁ = a := by
    dsimp only [τ₀, τ₁]; field_simp [hw₀_pos.ne', hw₁_pos.ne']; ring
  have hτ_ne : τ₀ ≠ τ₁ := by
    intro heq
    have h1 : q₂ * w₁ = w₀ * (1 - q₂) := by
      have := congrArg (fun x => x * (w₀ * w₁)) heq
      dsimp only [τ₀, τ₁] at this
      field_simp [hw₀_pos.ne', hw₁_pos.ne', ha_pos.ne'] at this
      linarith
    have h2 : (1 - a) * (q₂ - q₁) = 0 := by
      dsimp only [w₀, w₁] at h1; linarith
    have h4 : q₂ - q₁ = 0 := (mul_eq_zero.mp h2).resolve_left h1a_pos.ne'
    exact hM_diff (sub_eq_zero.mp h4).symm
  have hstrict : w₀ * I τ₀ + w₁ * I τ₁ < I a := by
    have hle0 : I τ₀ ≤ I a := by rw [hIa]; exact hu_max_isMax hτ₀_Icc
    have hle1 : I τ₁ ≤ I a := by rw [hIa]; exact hu_max_isMax hτ₁_Icc
    by_cases hlt0 : τ₀ < a
    · have h0 := hI_lt_of_lt τ₀ hτ₀_Icc hlt0
      have m0 := mul_lt_mul_of_pos_left h0 hw₀_pos
      have m1 := mul_le_mul_of_nonneg_left hle1 hw₁_pos.le
      have hsum_a : w₀ * I a + w₁ * I a = I a := by rw [← add_mul, hw_sum, one_mul]
      linarith
    · have hlt1 : τ₁ < a := by
        by_contra hge1
        push Not at hlt0 hge1
        have hsum_a : w₀ * a + w₁ * a = a := by rw [← add_mul, hw_sum, one_mul]
        have hm0 : w₀ * a ≤ w₀ * τ₀ := mul_le_mul_of_nonneg_left hlt0 hw₀_pos.le
        have hm1 : w₁ * a ≤ w₁ * τ₁ := mul_le_mul_of_nonneg_left hge1 hw₁_pos.le
        have heq0 : w₀ * τ₀ = w₀ * a := by linarith
        have heq1 : w₁ * τ₁ = w₁ * a := by linarith
        exact hτ_ne ((mul_left_cancel₀ hw₀_pos.ne' heq0).trans
          (mul_left_cancel₀ hw₁_pos.ne' heq1).symm)
      have h1' := hI_lt_of_lt τ₁ hτ₁_Icc hlt1
      have m0 := mul_le_mul_of_nonneg_left hle0 hw₀_pos.le
      have m1 := mul_lt_mul_of_pos_left h1' hw₁_pos
      have hsum_a : w₀ * I a + w₁ * I a = I a := by rw [← add_mul, hw_sum, one_mul]
      linarith
  -- Step 6: Build an ε-optimal estimator `estMF` strictly beating `inf_{estK} R_π(K, estK)`
  let gap : ℝ := C * (I a - (w₀ * I τ₀ + w₁ * I τ₁))
  have hgap_pos : 0 < gap := mul_pos hC_pos (sub_pos.mpr hstrict)
  have hf_ex : ∃ yf ∈ Θ, val τ₀ yf < I τ₀ + gap / (4 * C * w₀) := by
    have hlt : I τ₀ < I τ₀ + gap / (4 * C * w₀) :=
      lt_add_of_pos_right _ (div_pos hgap_pos (by positivity))
    obtain ⟨r, ⟨yf, hyf, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (hset_ne τ₀) hlt
    exact ⟨yf, hyf, hr⟩
  have ht_ex : ∃ yt ∈ Θ, val τ₁ yt < I τ₁ + gap / (4 * C * w₁) := by
    have hlt : I τ₁ < I τ₁ + gap / (4 * C * w₁) :=
      lt_add_of_pos_right _ (div_pos hgap_pos (by positivity))
    obtain ⟨r, ⟨yt, hyt, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (hset_ne τ₁) hlt
    exact ⟨yt, hyt, hr⟩
  obtain ⟨yf, hyf_mem, hyf_lt⟩ := hf_ex
  obtain ⟨yt, hyt_mem, hyt_lt⟩ := ht_ex
  let mRem : {i : A // i ≠ i₀} → ℝ := fun i =>
    sInf {r : ℝ | ∃ y ∈ Θ, r = (1 - t) * K.toPOVM.densityProb (ρ θ₁) i.1 *
      bregmanDiv g gradg y θ₁ + t * K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg y θ₂}
  let Nrem : ℝ := (Fintype.card {i : A // i ≠ i₀} : ℝ) + 1
  have hNrem_pos : 0 < Nrem := by positivity
  have hrem_ne : ∀ i : {i : A // i ≠ i₀},
      {r : ℝ | ∃ y ∈ Θ, r = (1 - t) * K.toPOVM.densityProb (ρ θ₁) i.1 *
        bregmanDiv g gradg y θ₁ +
          t * K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg y θ₂}.Nonempty :=
    fun i => ⟨_, θ₁, h1, rfl⟩
  have hrem_bdd : ∀ i : {i : A // i ≠ i₀},
      BddBelow {r : ℝ | ∃ y ∈ Θ, r = (1 - t) * K.toPOVM.densityProb (ρ θ₁) i.1 *
        bregmanDiv g gradg y θ₁ +
          t * K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg y θ₂} := fun i => by
    refine ⟨0, ?_⟩
    rintro r ⟨y, hy, rfl⟩
    exact add_nonneg
      (mul_nonneg (mul_nonneg h1t_pos.le (K.toPOVM.densityProb_nonneg (hρ θ₁ h1).posSemidef i.1))
        (bregmanDiv_nonneg hg hy h1))
      (mul_nonneg (mul_nonneg ht_pos.le (K.toPOVM.densityProb_nonneg (hρ θ₂ h2).posSemidef i.1))
        (bregmanDiv_nonneg hg hy h2))
  have hrem_ex : ∀ i : {i : A // i ≠ i₀}, ∃ y ∈ Θ,
      (1 - t) * K.toPOVM.densityProb (ρ θ₁) i.1 * bregmanDiv g gradg y θ₁ +
        t * K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg y θ₂ <
        mRem i + gap / (4 * Nrem) := fun i => by
    have hlt : mRem i < mRem i + gap / (4 * Nrem) :=
      lt_add_of_pos_right _ (div_pos hgap_pos (by positivity))
    obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (hrem_ne i) hlt
    exact ⟨y, hy, hr⟩
  choose yRem hyRem_mem hyRem_lt using hrem_ex
  let estMF : Sum Bool {i : A // i ≠ i₀} → E := fun x => match x with
    | Sum.inl false => yf
    | Sum.inl true => yt
    | Sum.inr i => yRem i
  have hestMF_mem : ∀ x, estMF x ∈ Θ := fun x => by
    cases x with
    | inl b => cases b <;> assumption
    | inr i => exact hyRem_mem i
  have hMF_risk_lt :
      (1 - t) * quantumRisk ρ (bregmanDiv g gradg) MF estMF θ₁ +
        t * quantumRisk ρ (bregmanDiv g gradg) MF estMF θ₂ <
        C * I a + ∑ i : {i : A // i ≠ i₀}, mRem i := by
    have hsplit : (1 - t) * quantumRisk ρ (bregmanDiv g gradg) MF estMF θ₁ +
        t * quantumRisk ρ (bregmanDiv g gradg) MF estMF θ₂ =
        (C * w₀) * val τ₀ yf + (C * w₁) * val τ₁ yt +
          ∑ i : {i : A // i ≠ i₀},
            ((1 - t) * K.toPOVM.densityProb (ρ θ₁) i.1 * bregmanDiv g gradg (yRem i) θ₁ +
              t * K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg (yRem i) θ₂) := by
      simp only [quantumRisk_eq_sum, Fintype.sum_sum_type, Fintype.sum_bool, estMF,
        hMF_inl_prob θ₁ hp1, hMF_inl_prob θ₂ hp2, hq₁_t, hq₂_t]
      have hrem_eq : (1 - t) * (∑ i : {i : A // i ≠ i₀},
            MF.densityProb (ρ θ₁) (Sum.inr i) * bregmanDiv g gradg (yRem i) θ₁) +
          t * (∑ i : {i : A // i ≠ i₀},
            MF.densityProb (ρ θ₂) (Sum.inr i) * bregmanDiv g gradg (yRem i) θ₂) =
          ∑ i : {i : A // i ≠ i₀},
            ((1 - t) * K.toPOVM.densityProb (ρ θ₁) i.1 * bregmanDiv g gradg (yRem i) θ₁ +
              t * K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg (yRem i) θ₂) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (1 - t) * (K.toPOVM.densityProb (ρ θ₁) i.1 * bregmanDiv g gradg (yRem i) θ₁) +
          t * (K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg (yRem i) θ₂) = _
        ring
      have hterm0 : (C * w₀) * val τ₀ yf =
          (1 - t) * (p₁ * q₁ * bregmanDiv g gradg yf θ₁) +
            t * (p₂ * q₂ * bregmanDiv g gradg yf θ₂) := by
        have h1_τ₀ : w₀ * (1 - τ₀) = (1 - a) * q₁ := by
          dsimp only [τ₀]; field_simp [hw₀_pos.ne']; dsimp only [w₀]; ring
        have h2_τ₀ : w₀ * τ₀ = a * q₂ := by
          dsimp only [τ₀]; field_simp [hw₀_pos.ne']
        dsimp only [val]
        calc C * w₀ * ((1 - τ₀) * bregmanDiv g gradg yf θ₁ + τ₀ * bregmanDiv g gradg yf θ₂)
            = C * (w₀ * (1 - τ₀)) * bregmanDiv g gradg yf θ₁ +
                C * (w₀ * τ₀) * bregmanDiv g gradg yf θ₂ := by ring
          _ = (C * (1 - a)) * q₁ * bregmanDiv g gradg yf θ₁ +
                (C * a) * q₂ * bregmanDiv g gradg yf θ₂ := by rw [h1_τ₀, h2_τ₀]; ring
          _ = (1 - t) * (p₁ * q₁ * bregmanDiv g gradg yf θ₁) +
                t * (p₂ * q₂ * bregmanDiv g gradg yf θ₂) := by rw [hC_1a, hC_a]; ring
      have hterm1 : (C * w₁) * val τ₁ yt =
          (1 - t) * (p₁ * (1 - q₁) * bregmanDiv g gradg yt θ₁) +
            t * (p₂ * (1 - q₂) * bregmanDiv g gradg yt θ₂) := by
        have h1_τ₁ : w₁ * (1 - τ₁) = (1 - a) * (1 - q₁) := by
          dsimp only [τ₁]; field_simp [hw₁_pos.ne']; dsimp only [w₁]; ring
        have h2_τ₁ : w₁ * τ₁ = a * (1 - q₂) := by
          dsimp only [τ₁]; field_simp [hw₁_pos.ne']
        dsimp only [val]
        calc C * w₁ * ((1 - τ₁) * bregmanDiv g gradg yt θ₁ + τ₁ * bregmanDiv g gradg yt θ₂)
            = C * (w₁ * (1 - τ₁)) * bregmanDiv g gradg yt θ₁ +
                C * (w₁ * τ₁) * bregmanDiv g gradg yt θ₂ := by ring
          _ = (C * (1 - a)) * (1 - q₁) * bregmanDiv g gradg yt θ₁ +
                (C * a) * (1 - q₂) * bregmanDiv g gradg yt θ₂ := by rw [h1_τ₁, h2_τ₁]; ring
          _ = (1 - t) * (p₁ * (1 - q₁) * bregmanDiv g gradg yt θ₁) +
                t * (p₂ * (1 - q₂) * bregmanDiv g gradg yt θ₂) := by rw [hC_1a, hC_a]; ring
      change (1 - t) * (p₁ * (1 - q₁) * bregmanDiv g gradg yt θ₁ +
          p₁ * q₁ * bregmanDiv g gradg yf θ₁ + _) +
        t * (p₂ * (1 - q₂) * bregmanDiv g gradg yt θ₂ +
          p₂ * q₂ * bregmanDiv g gradg yf θ₂ + _) = _
      linarith [hrem_eq, hterm0, hterm1]
    rw [hsplit]
    have hb0 : (C * w₀) * val τ₀ yf < C * w₀ * I τ₀ + gap / 4 := by
      have hm := mul_lt_mul_of_pos_left hyf_lt (mul_pos hC_pos hw₀_pos)
      have heq : C * w₀ * (I τ₀ + gap / (4 * C * w₀)) = C * w₀ * I τ₀ + gap / 4 := by
        field_simp [hC_pos.ne', hw₀_pos.ne']
      linarith
    have hb1 : (C * w₁) * val τ₁ yt < C * w₁ * I τ₁ + gap / 4 := by
      have hm := mul_lt_mul_of_pos_left hyt_lt (mul_pos hC_pos hw₁_pos)
      have heq : C * w₁ * (I τ₁ + gap / (4 * C * w₁)) = C * w₁ * I τ₁ + gap / 4 := by
        field_simp [hC_pos.ne', hw₁_pos.ne']
      linarith
    have hbRem : ∑ i : {i : A // i ≠ i₀},
        ((1 - t) * K.toPOVM.densityProb (ρ θ₁) i.1 * bregmanDiv g gradg (yRem i) θ₁ +
          t * K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg (yRem i) θ₂) ≤
        (∑ i : {i : A // i ≠ i₀}, mRem i) + gap / 4 := by
      calc ∑ i : {i : A // i ≠ i₀},
              ((1 - t) * K.toPOVM.densityProb (ρ θ₁) i.1 * bregmanDiv g gradg (yRem i) θ₁ +
                t * K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg (yRem i) θ₂)
          ≤ ∑ i : {i : A // i ≠ i₀}, (mRem i + gap / (4 * Nrem)) :=
            Finset.sum_le_sum fun i _ => (hyRem_lt i).le
        _ = (∑ i : {i : A // i ≠ i₀}, mRem i) +
              (Fintype.card {i : A // i ≠ i₀} : ℝ) * (gap / (4 * Nrem)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (∑ i : {i : A // i ≠ i₀}, mRem i) + gap / 4 := by
            have hle : (Fintype.card {i : A // i ≠ i₀} : ℝ) * (gap / (4 * Nrem)) ≤ gap / 4 := by
              have hcard_le : (Fintype.card {i : A // i ≠ i₀} : ℝ) ≤ Nrem := by
                dsimp only [Nrem]; linarith
              calc (Fintype.card {i : A // i ≠ i₀} : ℝ) * (gap / (4 * Nrem))
                  ≤ Nrem * (gap / (4 * Nrem)) :=
                    mul_le_mul_of_nonneg_right hcard_le (by positivity)
                _ = gap / 4 := by field_simp [hNrem_pos.ne']
            linarith
    dsimp only [gap] at hb0 hb1 hbRem ⊢
    linarith
  -- Step 7: No `estK` on `K.toPOVM` can match `estMF` at both `θ₁` and `θ₂`
  have hnot_K : ¬ MeasurementAtLeastAsGood ρ Θ (bregmanDiv g gradg) K.toPOVM MF := by
    intro hKle
    obtain ⟨estK, hK_mem, hleK⟩ := hKle estMF hestMF_mem
    have hK_ge : C * I a + ∑ i : {i : A // i ≠ i₀}, mRem i ≤
        (1 - t) * quantumRisk ρ (bregmanDiv g gradg) K.toPOVM estK θ₁ +
          t * quantumRisk ρ (bregmanDiv g gradg) K.toPOVM estK θ₂ := by
      have hsplitK : (1 - t) * quantumRisk ρ (bregmanDiv g gradg) K.toPOVM estK θ₁ +
          t * quantumRisk ρ (bregmanDiv g gradg) K.toPOVM estK θ₂ =
          C * val a (estK i₀) +
            ∑ i : {i : A // i ≠ i₀},
              ((1 - t) * K.toPOVM.densityProb (ρ θ₁) i.1 * bregmanDiv g gradg (estK i.1) θ₁ +
                t * K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg (estK i.1) θ₂) := by
        simp only [quantumRisk_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hsub : ∑ i ∈ Finset.univ.erase i₀,
              ((1 - t) * (K.toPOVM.densityProb (ρ θ₁) i * bregmanDiv g gradg (estK i) θ₁) +
                t * (K.toPOVM.densityProb (ρ θ₂) i * bregmanDiv g gradg (estK i) θ₂)) =
            ∑ i : {i : A // i ≠ i₀},
              ((1 - t) * K.toPOVM.densityProb (ρ θ₁) i.1 * bregmanDiv g gradg (estK i.1) θ₁ +
                t * K.toPOVM.densityProb (ρ θ₂) i.1 * bregmanDiv g gradg (estK i.1) θ₂) :=
          (Finset.sum_bij (fun x _ => x.1)
            (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
            (fun x _ y _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ => by ring)).symm
        rw [hsub]
        have hi0 : (1 - t) * (p₁ * bregmanDiv g gradg (estK i₀) θ₁) +
            t * (p₂ * bregmanDiv g gradg (estK i₀) θ₂) = C * val a (estK i₀) := by
          dsimp only [val]
          calc (1 - t) * (p₁ * bregmanDiv g gradg (estK i₀) θ₁) +
                  t * (p₂ * bregmanDiv g gradg (estK i₀) θ₂)
              = ((1 - t) * p₁) * bregmanDiv g gradg (estK i₀) θ₁ +
                  (t * p₂) * bregmanDiv g gradg (estK i₀) θ₂ := by ring
            _ = (C * (1 - a)) * bregmanDiv g gradg (estK i₀) θ₁ +
                  (C * a) * bregmanDiv g gradg (estK i₀) θ₂ := by rw [← hC_1a, ← hC_a]
            _ = C * ((1 - a) * bregmanDiv g gradg (estK i₀) θ₁ +
                  a * bregmanDiv g gradg (estK i₀) θ₂) := by ring
        change (1 - t) * (p₁ * bregmanDiv g gradg (estK i₀) θ₁) +
          t * (p₂ * bregmanDiv g gradg (estK i₀) θ₂) + _ = _
        rw [hi0]
      rw [hsplitK]
      refine add_le_add (mul_le_mul_of_nonneg_left (hI_le a ha_Icc (estK i₀) (hK_mem i₀)) hC_pos.le)
        (Finset.sum_le_sum fun i _ => csInf_le (hrem_bdd i) ⟨estK i.1, hK_mem i.1, rfl⟩)
    have hK_le : (1 - t) * quantumRisk ρ (bregmanDiv g gradg) K.toPOVM estK θ₁ +
        t * quantumRisk ρ (bregmanDiv g gradg) K.toPOVM estK θ₂ ≤
        (1 - t) * quantumRisk ρ (bregmanDiv g gradg) MF estMF θ₁ +
          t * quantumRisk ρ (bregmanDiv g gradg) MF estMF θ₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (hleK θ₁ h1) h1t_pos.le)
        (mul_le_mul_of_nonneg_left (hleK θ₂ h2) ht_pos.le)
    linarith
  exact not_isAdmissibleMeasurement_of_dominates ⟨hle_MF, hnot_K⟩

/-- **Lemma 5.1 (`lem:refinable_inadmis`, arbitrary convex domain with generator extending to
`closure Θ`)**: on **any** convex `Θ ⊆ E` (`[FiniteDimensional ℝ E]`, without requiring `Θ` to be
open or closed), if the Bregman generator `g` extends to `closure Θ` (in particular, if `g` is a
Bregman generator on all of `ℝ^N`), then every refineable measurement is inadmissible. -/
theorem refineable_inadmissible_of_closure {E A ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {Θ : Set E} (hΘ : Convex ℝ Θ) {g : E → ℝ} {gradg : E → E}
    (hg_cl : IsBregmanGenerator (closure Θ) g gradg)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {K : KrausMeasurement A ι} (href : IsRefineable ρ Θ K) :
    ¬ IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) K.toPOVM := by
  have hg : IsBregmanGenerator Θ g gradg :=
    { convex := hΘ
      strictConvexOn := ⟨hΘ, fun x hx y hy hne a b ha hb hab =>
        hg_cl.strictConvexOn.2 (subset_closure hx) (subset_closure hy) hne ha hb hab⟩
      hasGradientAt := fun x hx => hg_cl.hasGradientAt x (subset_closure hx)
      continuousOn_grad := hg_cl.continuousOn_grad.mono subset_closure }
  obtain ⟨i₀, θ₁, θ₂, h1, h2, hp1, hp2, hpost_ne⟩ := href
  have hne : θ₁ ≠ θ₂ := fun h => hpost_ne (by rw [h])
  obtain ⟨c, hc, hsep⟩ := bregman_sum_pos_of_closure hg_cl h1 h2 hne
  exact refineable_inadmissible_of_bregman_sep hg hρ h1 h2 hp1 hp2 hpost_ne hc hsep

/-- Shared core of Lemma 5.2 (`lem:const_prob_inadmis`): given the conclusion of Lemma D.2 on `Θ`
for a Bregman generator `g`, any measurement with `θ`-independent outcome probabilities on a
non-constant state is inadmissible. -/
private theorem constProb_inadmissible_of_nonconst {E A ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E} (hg : IsBregmanGenerator Θ g gradg)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hnonconst : ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, ρ θ₁ ≠ ρ θ₂)
    {F : POVM A ι}
    (hindep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ a, F.densityProb (ρ θ₁) a = F.densityProb (ρ θ₂) a)
    (hD2 : ∀ (M : POVM Bool ι) (θ₁ θ₂ : E), θ₁ ∈ Θ → θ₂ ∈ Θ →
      M.densityProb (ρ θ₁) false * M.densityProb (ρ θ₂) true ≠
        M.densityProb (ρ θ₂) false * M.densityProb (ρ θ₁) true →
      ∃ est : Bool → E, IsAdmissibleEstimator (fun θ b => M.densityProb (ρ θ) b) Θ
        (bregmanDiv g gradg) est ∧ est false ≠ est true) :
    ¬ IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) F := by
  obtain ⟨θ₁, h1, θ₂, h2, hne⟩ := hnonconst
  have hΔ : (ρ θ₁ - ρ θ₂).IsHermitian :=
    (hρ θ₁ h1).posSemidef.isHermitian.sub (hρ θ₂ h2).posSemidef.isHermitian
  let M : POVM Bool ι := helstromPOVM hΔ
  have htd_pos : 0 < traceDistance (ρ θ₁) (ρ θ₂) :=
    lt_of_le_of_ne (traceDistance_nonneg _ _) (Ne.symm (mt (traceDistance_eq_zero_iff _ _).mp hne))
  have hM_diff : M.densityProb (ρ θ₁) false ≠ M.densityProb (ρ θ₂) false := by
    have hgap := helstromPOVM_densityProb_sub_false hΔ
      (by rw [(hρ θ₁ h1).trace_eq_one, (hρ θ₂ h2).trace_eq_one])
    intro heq
    change M.densityProb (ρ θ₁) false - M.densityProb (ρ θ₂) false = _ at hgap
    linarith
  let q : A → ℝ := fun a => F.densityProb (ρ θ₁) a
  have hq_nn : ∀ a, 0 ≤ q a := fun a => F.densityProb_nonneg (hρ θ₁ h1).posSemidef a
  have hq_sum : ∑ a, q a = 1 := by
    simp only [q, F.sum_densityProb, (hρ θ₁ h1).trace_eq_one, Complex.one_re]
  -- `M ⪯ F`: any estimator on `F` is dominated by its constant average `∑ a, q a • estF a`
  have hconst_le : ∀ (estF : A → E), (∀ a, estF a ∈ Θ) →
      let θ₀ := ∑ a, q a • estF a
      θ₀ ∈ Θ ∧ ∀ θ ∈ Θ, quantumRisk ρ (bregmanDiv g gradg) M (fun _ => θ₀) θ ≤
        quantumRisk ρ (bregmanDiv g gradg) F estF θ := by
    intro estF hF
    let θ₀ : E := ∑ a, q a • estF a
    refine ⟨hg.convex.sum_mem (fun a _ => hq_nn a) hq_sum (fun a _ => hF a), fun θ hθ => ?_⟩
    have hMsum : ∑ b : Bool, M.densityProb (ρ θ) b = 1 := by
      rw [M.sum_densityProb, (hρ θ hθ).trace_eq_one, Complex.one_re]
    have hFq : ∀ a, F.densityProb (ρ θ) a = q a := fun a => hindep θ hθ θ₁ h1 a
    simp only [quantumRisk_eq_sum, ← Finset.sum_mul, hMsum, one_mul, hFq]
    exact (bregmanDiv_strictConvexOn_left hg θ).convexOn.map_sum_le
      (fun a _ => hq_nn a) hq_sum (fun a _ => hF a)
  have hM_le_F : MeasurementAtLeastAsGood ρ Θ (bregmanDiv g gradg) M F := by
    intro estF hF
    obtain ⟨hmem, hle⟩ := hconst_le estF hF
    exact ⟨fun _ => ∑ a, q a • estF a, fun _ => hmem, hle⟩
  -- `¬ F ⪯ M` via Lemma D.2 and Lemma D.3
  have hdet_M : M.densityProb (ρ θ₁) false * M.densityProb (ρ θ₂) true ≠
      M.densityProb (ρ θ₂) false * M.densityProb (ρ θ₁) true := by
    have hs1 : M.densityProb (ρ θ₁) false + M.densityProb (ρ θ₁) true = 1 := by
      have := M.sum_densityProb (ρ θ₁)
      rw [Fintype.sum_bool, (hρ θ₁ h1).trace_eq_one, Complex.one_re] at this; linarith
    have hs2 : M.densityProb (ρ θ₂) false + M.densityProb (ρ θ₂) true = 1 := by
      have := M.sum_densityProb (ρ θ₂)
      rw [Fintype.sum_bool, (hρ θ₂ h2).trace_eq_one, Complex.one_re] at this; linarith
    intro heq
    have h1' : M.densityProb (ρ θ₁) true = 1 - M.densityProb (ρ θ₁) false := by linarith
    have h2' : M.densityProb (ρ θ₂) true = 1 - M.densityProb (ρ θ₂) false := by linarith
    rw [h1', h2'] at heq
    exact hM_diff (by linarith)
  obtain ⟨estM, hadmM, hneM⟩ := hD2 M θ₁ θ₂ h1 h2 hdet_M
  have hnot_F : ¬ MeasurementAtLeastAsGood ρ Θ (bregmanDiv g gradg) F M := by
    intro hFle
    obtain ⟨estF, hF_mem, hleF⟩ := hFle estM hadmM.1
    obtain ⟨hθ₀_mem, hle_c⟩ := hconst_le estF hF_mem
    let estC : Bool → E := fun _ => ∑ a, q a • estF a
    have hleC : ∀ θ ∈ Θ, quantumRisk ρ (bregmanDiv g gradg) M estC θ ≤
        quantumRisk ρ (bregmanDiv g gradg) M estM θ := fun θ hθ =>
      (hle_c θ hθ).trans (hleF θ hθ)
    have hsame : ∀ θ ∈ Θ, classicalRisk (fun θ' b => M.densityProb (ρ θ') b)
        (bregmanDiv g gradg) estC θ =
        classicalRisk (fun θ' b => M.densityProb (ρ θ') b) (bregmanDiv g gradg) estM θ := by
      intro θ hθ
      refine le_antisymm (hleC θ hθ) ?_
      by_contra hlt
      push Not at hlt
      exact hadmM.2 estC (fun _ => hθ₀_mem) ⟨hleC, θ, hθ, hlt⟩
    have hae_eq : ∀ θ ∈ Θ, ∀ b : Bool, 0 < M.densityProb (ρ θ) b → estC b = estM b := by
      intro θ hθ b hpos
      by_contra hne_b
      exact (inadmissible_of_same_risk_not_ae_eq hg
        (fun θ' hθ' x => M.densityProb_nonneg (hρ θ' hθ').posSemidef x)
        (fun _ => hθ₀_mem) hadmM.1 hsame ⟨θ, hθ, b, hpos, hne_b⟩).2 hadmM
    have hp_nn' (θ : E) (hθ : θ ∈ Θ) (b : Bool) : 0 ≤ M.densityProb (ρ θ) b :=
      M.densityProb_nonneg (hρ θ hθ).posSemidef b
    have hor : (0 < M.densityProb (ρ θ₁) false ∧ 0 < M.densityProb (ρ θ₂) true) ∨
        (0 < M.densityProb (ρ θ₂) false ∧ 0 < M.densityProb (ρ θ₁) true) := by
      by_contra hneither
      push Not at hneither
      have hprod1 : M.densityProb (ρ θ₁) false * M.densityProb (ρ θ₂) true = 0 := by
        by_cases h : 0 < M.densityProb (ρ θ₁) false
        · simp [le_antisymm (hneither.1 h) (hp_nn' θ₂ h2 true)]
        · simp [le_antisymm (not_lt.mp h) (hp_nn' θ₁ h1 false)]
      have hprod2 : M.densityProb (ρ θ₂) false * M.densityProb (ρ θ₁) true = 0 := by
        by_cases h : 0 < M.densityProb (ρ θ₂) false
        · simp [le_antisymm (hneither.2 h) (hp_nn' θ₁ h1 true)]
        · simp [le_antisymm (not_lt.mp h) (hp_nn' θ₂ h2 false)]
      exact hdet_M (hprod1.trans hprod2.symm)
    rcases hor with ⟨hf, ht⟩ | ⟨hf, ht⟩
    · exact hneM ((hae_eq θ₁ h1 false hf).symm.trans (hae_eq θ₂ h2 true ht))
    · exact hneM ((hae_eq θ₂ h2 false hf).symm.trans (hae_eq θ₁ h1 true ht))
  exact not_isAdmissibleMeasurement_of_dominates ⟨hM_le_F, hnot_F⟩

/-- **Lemma 5.2 (`lem:const_prob_inadmis`, arbitrary convex Bregman case)**: on **any** convex
`Θ ⊆ E` (`[FiniteDimensional ℝ E]`, without requiring `Θ` to be open or closed) with a Bregman
divergence loss and a non-constant state `ρ`, any measurement whose outcome probabilities are
independent of `θ` is inadmissible. -/
theorem constProb_inadmissible {E A ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hnonconst : ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, ρ θ₁ ≠ ρ θ₂)
    {F : POVM A ι}
    (hindep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ a, F.densityProb (ρ θ₁) a = F.densityProb (ρ θ₂) a) :
    ¬ IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) F :=
  constProb_inadmissible_of_nonconst hg hρ hnonconst hindep fun M _ _ h1 h2 hdet =>
    exists_admissible_ne_of_nonproportional_twoOutcome hg
      (fun θ hθ b => M.densityProb_nonneg (hρ θ hθ).posSemidef b)
      (fun θ hθ => by
        have hsum := M.sum_densityProb (ρ θ)
        rw [Fintype.sum_bool, (hρ θ hθ).trace_eq_one, Complex.one_re] at hsum
        linarith)
      h1 h2 hdet

/-- **Lemma 5.2 (`lem:const_prob_inadmis`, arbitrary convex least-squares case)**: on any convex
`Θ ⊆ E` under least-squares loss and a non-constant state `ρ`, any measurement whose outcome
probabilities are independent of `θ` is inadmissible. -/
theorem constProb_inadmissible_leastSquares {E A ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {Θ : Set E} (hΘ : Convex ℝ Θ)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hnonconst : ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, ρ θ₁ ≠ ρ θ₂)
    {F : POVM A ι}
    (hindep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ a, F.densityProb (ρ θ₁) a = F.densityProb (ρ θ₂) a) :
    ¬ IsAdmissibleMeasurement ρ Θ leastSquaresLoss F := by
  have hL : leastSquaresLoss = bregmanDiv (fun z : E => ‖z‖ ^ 2) (fun z : E => (2 : ℝ) • z) := by
    ext x y; exact (bregmanDiv_sq_norm x y).symm
  rw [hL]
  exact constProb_inadmissible_of_nonconst (isBregmanGenerator_leastSquares hΘ) hρ hnonconst hindep
    fun M _ _ h1 h2 hdet => by
      simpa [← hL] using exists_admissible_ne_of_nonproportional_leastSquares hΘ
        (fun θ hθ b => M.densityProb_nonneg (hρ θ hθ).posSemidef b) h1 h2 hdet

private theorem identityMeasurement_admissible_of_const_bregman {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E} (hg : IsBregmanGenerator Θ g gradg)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hconst : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ρ θ₁ = ρ θ₂) :
    IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) (POVM.const () : POVM Unit ι) := by
  intro n M hdom
  apply hdom.2
  intro estM hM
  by_cases hemp : Θ = ∅
  · subst hemp
    exfalso
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      subst hn0
      have hsum := M.sum_effect
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      have i₀ : ι := Classical.arbitrary ι
      have := congrFun (congrFun hsum i₀) i₀
      simp at this
    exact hM ⟨0, hn⟩
  · obtain ⟨θ₁, h1⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    let q : Fin n → ℝ := fun k => M.densityProb (ρ θ₁) k
    have hq_nn : ∀ k, 0 ≤ q k := fun k => M.densityProb_nonneg (hρ θ₁ h1).posSemidef k
    have hq_sum : ∑ k, q k = 1 := by
      simp only [q, M.sum_densityProb, (hρ θ₁ h1).trace_eq_one, Complex.one_re]
    let θ₀ : E := ∑ k, q k • estM k
    have hθ₀_mem : θ₀ ∈ Θ := hg.convex.sum_mem (fun k _ => hq_nn k) hq_sum (fun k _ => hM k)
    refine ⟨fun _ => θ₀, fun _ => hθ₀_mem, fun θ hθ => ?_⟩
    have hρeq : ρ θ = ρ θ₁ := hconst θ hθ θ₁ h1
    have hconv := (bregmanDiv_strictConvexOn_left hg θ).convexOn
    have hj := hconv.map_sum_le (fun k _ => hq_nn k) hq_sum (fun k _ => hM k)
    have hprob1 : (POVM.const () : POVM Unit ι).densityProb (ρ θ₁) default = 1 := by
      simp [POVM.densityProb, POVM.const, (hρ θ₁ h1).trace_eq_one]
    simp only [quantumRisk_eq_sum, Fintype.sum_unique, hρeq, hprob1, one_mul]
    simpa only [smul_eq_mul, q] using hj

private theorem identityMeasurement_constProb_indep {E ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Set E} {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ)) :
    ∀ s₁ ∈ Θ, ∀ s₂ ∈ Θ, ∀ a : Unit,
      (POVM.const () : POVM Unit ι).densityProb (ρ s₁) a =
        (POVM.const () : POVM Unit ι).densityProb (ρ s₂) a := fun s₁ hs₁ s₂ hs₂ a => by
  cases a
  simp [POVM.densityProb, POVM.const, (hρ s₁ hs₁).trace_eq_one, (hρ s₂ hs₂).trace_eq_one]

/-- **Section 5 corollary (arbitrary convex Bregman case)**: on **any** convex `Θ ⊆ E`
(`[FiniteDimensional ℝ E]`, without requiring `Θ` to be open or closed) with any Bregman
divergence loss, the trivial single-outcome identity measurement `POVM.const ()` is admissible if
and only if `ρ` is constant on `Θ`. -/
theorem identityMeasurement_admissible_iff_const_bregman {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ)) :
    IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) (POVM.const () : POVM Unit ι) ↔
      ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ρ θ₁ = ρ θ₂ := by
  constructor
  · intro hadm θ₁ h1 θ₂ h2
    by_contra hne
    exact constProb_inadmissible hg hρ ⟨θ₁, h1, θ₂, h2, hne⟩
      (identityMeasurement_constProb_indep hρ) hadm
  · exact identityMeasurement_admissible_of_const_bregman hg hρ

/-- **Section 5 corollary (arbitrary convex least-squares case)**: under least-squares loss on a
convex `Θ`, the trivial single-outcome identity measurement `POVM.const ()` is admissible if and
only if `ρ` is constant on `Θ`. -/
theorem identityMeasurement_admissible_iff_const {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Θ : Set E} (hΘ : Convex ℝ Θ)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ)) :
    IsAdmissibleMeasurement ρ Θ leastSquaresLoss (POVM.const () : POVM Unit ι) ↔
      ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ρ θ₁ = ρ θ₂ := by
  constructor
  · intro hadm θ₁ h1 θ₂ h2
    by_contra hne
    exact constProb_inadmissible_leastSquares hΘ hρ ⟨θ₁, h1, θ₂, h2, hne⟩
      (identityMeasurement_constProb_indep hρ) hadm
  · intro hconst
    have hL : leastSquaresLoss =
        bregmanDiv (fun z : E => ‖z‖ ^ 2) (fun z : E => (2 : ℝ) • z) := by
      ext x y; exact (bregmanDiv_sq_norm x y).symm
    rw [hL]
    exact identityMeasurement_admissible_of_const_bregman
      (isBregmanGenerator_leastSquares hΘ) hρ hconst

/-- Non-vacuity and non-collapse witness for `KrausMeasurement`, `KrausMeasurement.postState`,
`IsRefineable`, and Lemma 5.1 (`refineable_inadmissible_leastSquares`) on a qutrit (`Fin 3`)
with a binary Kraus measurement (`Fin 2`) over `Θ = [0, 1]`. -/
theorem refineable_witness :
    let Θ : Set ℝ := Set.Icc 0 1
    let ρ : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun θ =>
      Matrix.diagonal ![((θ / 2 : ℝ) : ℂ), (((1 - θ) / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
    let K : KrausMeasurement (Fin 2) (Fin 3) := {
      op := fun i => if i = 0 then Matrix.diagonal ![1, 1, 0] else Matrix.diagonal ![0, 0, 1]
      sum_conjTranspose_mul_self := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply]
    }
    (∀ θ ∈ Θ, IsDensityMatrix (ρ θ)) ∧
    K.toPOVM.densityProb (ρ 0) 0 = 1 / 2 ∧
    K.postState (ρ 0) 0 ≠ K.postState (ρ 1) 0 ∧
    IsRefineable ρ Θ K ∧
    ¬ IsAdmissibleMeasurement ρ Θ leastSquaresLoss K.toPOVM := by
  intro Θ ρ K
  have hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ) := fun θ hθ => by
    refine ⟨Matrix.PosSemidef.diagonal fun i => ?_, ?_⟩
    · fin_cases i
      · exact Complex.zero_le_real.mpr (by linarith [hθ.1])
      · exact Complex.zero_le_real.mpr (by linarith [hθ.2])
      · exact Complex.zero_le_real.mpr (by norm_num)
    · simp only [ρ, Matrix.trace_diagonal, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_cast
      linarith
  have hprob : ∀ θ : ℝ, K.toPOVM.densityProb (ρ θ) 0 = 1 / 2 := fun θ => by
    simp only [POVM.densityProb, KrausMeasurement.toPOVM_effect, K, ↓reduceIte,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, star_one, mul_one, mul_zero, ρ]
    norm_num
    ring
  have hpost0 : K.postState (ρ 0) 0 = Matrix.diagonal ![0, 1, 0] := by
    ext a b
    rw [KrausMeasurement.postState_eq]
    simp only [hprob 0, K, ↓reduceIte, ρ,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
      Matrix.diagonal_apply]
    fin_cases a <;> fin_cases b <;> norm_num
  have hpost1 : K.postState (ρ 1) 0 = Matrix.diagonal ![1, 0, 0] := by
    ext a b
    rw [KrausMeasurement.postState_eq]
    simp only [hprob 1, K, ↓reduceIte, ρ,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
      Matrix.diagonal_apply]
    fin_cases a <;> fin_cases b <;> norm_num
  have hne : K.postState (ρ 0) 0 ≠ K.postState (ρ 1) 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hpost0, hpost1] at h00
    simp at h00
  have href : IsRefineable ρ Θ K :=
    ⟨0, 0, 1, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
      by rw [hprob 0]; norm_num, by rw [hprob 1]; norm_num, hne⟩
  exact ⟨hρ, hprob 0, hne, href, refineable_inadmissible_leastSquares (convex_Icc 0 1) hρ href⟩

end Papers.arxiv_2205_14142
