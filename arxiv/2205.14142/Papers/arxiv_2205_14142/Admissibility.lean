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


public import Papers.arxiv_2205_14142.DistinguishingEstimator
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing

/-!
# Inadmissibility of Refineable and Constant-Probability Measurements (Section 5)

This module formalizes Section 5 (Lemmas 5.1, 5.2, and the identity-measurement admissibility
characterization) of *Only Classical Parameterised States have Optimal Measurements under Least
Squares Loss* (`arXiv:2205.14142`).

## Main results

* `refineable_inadmissible` & `refineable_inadmissible_leastSquares`
  (Lemma 5.1 / `lem:refinable_inadmis`).
* `constProb_inadmissible` & `constProb_inadmissible_leastSquares`
  (Lemma 5.2 / `lem:const_prob_inadmis`).
* `identityMeasurement_admissible_iff_const` (Section 5 corollary).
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

/-- **Lemma 5.1 (`lem:refinable_inadmis`, open convex Bregman case)**: on any open convex
`Θ ⊆ E` (`[FiniteDimensional ℝ E]`) with any Bregman divergence loss, every refineable measurement
is inadmissible. -/
theorem refineable_inadmissible {E A ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (hopen : IsOpen Θ)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    {K : KrausMeasurement A ι} (href : IsRefineable ρ Θ K) :
    ¬ IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) K.toPOVM := by
  classical
  exact refineable_inadmissible_of_nonconst hg hρ href fun _ M _ _ _ _ h1 h2 hdet =>
    exists_admissible_ne_of_nonproportional_open hg hopen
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

/-- **Lemma 5.2 (`lem:const_prob_inadmis`, open convex Bregman case)**: on any open convex
`Θ ⊆ E` (`[FiniteDimensional ℝ E]`) with a Bregman divergence loss and a non-constant state `ρ`,
any measurement whose outcome probabilities are independent of `θ` is inadmissible. -/
theorem constProb_inadmissible {E A ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype A] [Fintype ι] [DecidableEq ι]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg) (hopen : IsOpen Θ)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ))
    (hnonconst : ∃ θ₁ ∈ Θ, ∃ θ₂ ∈ Θ, ρ θ₁ ≠ ρ θ₂)
    {F : POVM A ι}
    (hindep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ a, F.densityProb (ρ θ₁) a = F.densityProb (ρ θ₂) a) :
    ¬ IsAdmissibleMeasurement ρ Θ (bregmanDiv g gradg) F :=
  constProb_inadmissible_of_nonconst hg hρ hnonconst hindep fun M _ _ h1 h2 hdet =>
    exists_admissible_ne_of_nonproportional_open hg hopen
      (fun θ hθ b => M.densityProb_nonneg (hρ θ hθ).posSemidef b) h1 h2 hdet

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

/-- **Section 5 corollary**: under least-squares loss on a convex `Θ`, the trivial single-outcome
identity measurement `POVM.const ()` is admissible if and only if `ρ` is constant on `Θ`. -/
theorem identityMeasurement_admissible_iff_const {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Θ : Set E} (hΘ : Convex ℝ Θ)
    {ρ : E → Matrix ι ι ℂ} (hρ : ∀ θ ∈ Θ, IsDensityMatrix (ρ θ)) :
    IsAdmissibleMeasurement ρ Θ leastSquaresLoss (POVM.const () : POVM Unit ι) ↔
      ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ρ θ₁ = ρ θ₂ := by
  constructor
  · intro hadm θ₁ h1 θ₂ h2
    by_contra hne
    have hindep : ∀ s₁ ∈ Θ, ∀ s₂ ∈ Θ, ∀ a : Unit,
        (POVM.const () : POVM Unit ι).densityProb (ρ s₁) a =
          (POVM.const () : POVM Unit ι).densityProb (ρ s₂) a := fun s₁ hs₁ s₂ hs₂ a => by
      cases a
      simp [POVM.densityProb, POVM.const, (hρ s₁ hs₁).trace_eq_one, (hρ s₂ hs₂).trace_eq_one]
    exact constProb_inadmissible_leastSquares hΘ hρ ⟨θ₁, h1, θ₂, h2, hne⟩ hindep hadm
  · intro hconst n M hdom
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
      have hθ₀_mem : θ₀ ∈ Θ := hΘ.sum_mem (fun k _ => hq_nn k) hq_sum (fun k _ => hM k)
      refine ⟨fun _ => θ₀, fun _ => hθ₀_mem, fun θ hθ => ?_⟩
      have hρeq : ρ θ = ρ θ₁ := hconst θ hθ θ₁ h1
      have hconv := (bregmanDiv_strictConvexOn_left (isBregmanGenerator_leastSquares hΘ) θ).convexOn
      have hconv' : ConvexOn ℝ Θ (fun x => leastSquaresLoss x θ) := by
        simpa only [bregmanDiv_sq_norm] using hconv
      have hj := hconv'.map_sum_le (fun k _ => hq_nn k) hq_sum (fun k _ => hM k)
      have hprob1 : (POVM.const () : POVM Unit ι).densityProb (ρ θ₁) default = 1 := by
        simp [POVM.densityProb, POVM.const, (hρ θ₁ h1).trace_eq_one]
      simp only [quantumRisk_eq_sum, Fintype.sum_unique, hρeq, hprob1, one_mul]
      simpa only [smul_eq_mul, q] using hj

end Papers.arxiv_2205_14142
