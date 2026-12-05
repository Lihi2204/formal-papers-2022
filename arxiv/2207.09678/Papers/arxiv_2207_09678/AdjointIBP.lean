module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, "Optimal Structures for
   Failure Resistance Under Impact", arXiv:2207.09678 (arXiv:2207.09678v1),
   https://arxiv.org/abs/2207.09678, DOI: https://doi.org/10.1016/j.jmps.2022.105172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_09678.Constitutive

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # History and Spatial Integration-by-Parts Identities

Temporal history integration by parts, first- and second-order Hilbert-space integration by parts,
spatial divergence identities, and self-adjoint elliptic Green identities for Andrew Akerson,
*Optimal Structures for Failure Resistance Under Impact* (`arXiv:2207.09678v1`), formalized
under standard Lean axioms.

## Main declarations

- **History & temporal IBP**: `historyBoundaryTerm`, `integral_history_ibp_with_boundary`,
  `integral_history_ibp`, `integral_plasticHistory_ibp`, `integral_inner_deriv_cancel`,
  `integral_inner_second_deriv_ibp`.
- **Spatial kinematics & Green's identities**: `symmStrain`, `spatialDiv`,
  `continuous_spatialDiv`, `setIntegral_mul_neg_spatialDiv_eq_inner_gradient`,
  `setIntegral_selfAdjoint_div_grad`.

## Source correspondence

- `main.tex` (`arXiv:2207.09678v1`), Appendix A (Eqs. (69)–(74)).
-/

public section

namespace Papers.arxiv_2207_09678

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

section HistoryAndTemporalIBP

/-- Boundary product `(∫_t^T w) * (∫_0^t g)` arising in history integration by parts. -/
noncomputable def historyBoundaryTerm (w g : ℝ → ℝ) (T t : ℝ) : ℝ :=
  (∫ τ in t..T, w τ) * (∫ τ in (0 : ℝ)..t, g τ)

theorem historyBoundaryTerm_def (w g : ℝ → ℝ) (T t : ℝ) :
    historyBoundaryTerm w g T t = (∫ τ in t..T, w τ) * (∫ τ in (0 : ℝ)..t, g τ) := by rfl

@[simp, grind =] theorem historyBoundaryTerm_zero (w g : ℝ → ℝ) (T : ℝ) :
    historyBoundaryTerm w g T 0 = 0 := by simp [historyBoundaryTerm_def]

@[simp, grind =] theorem historyBoundaryTerm_terminal (w g : ℝ → ℝ) (T : ℝ) :
    historyBoundaryTerm w g T T = 0 := by simp [historyBoundaryTerm_def]

/-- Intermediate history integration-by-parts formula retaining the vanishing boundary bracket. -/
theorem integral_history_ibp_with_boundary {w g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw : ContinuousOn w (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, w t * (∫ τ in (0 : ℝ)..t, g τ) =
      -(historyBoundaryTerm w g T T - historyBoundaryTerm w g T 0) +
        ∫ t in (0 : ℝ)..T, (∫ τ in t..T, w τ) * g t := by
  let wExt : ℝ → ℝ := fun x ↦ w (projIcc 0 T hT x)
  let gExt : ℝ → ℝ := fun x ↦ g (projIcc 0 T hT x)
  have hwC : Continuous wExt := hw.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (projIcc 0 T hT x).2
  have hgC : Continuous gExt := hg.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (projIcc 0 T hT x).2
  let W : ℝ → ℝ := fun t ↦ ∫ τ in t..T, wExt τ
  let G : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, gExt τ
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := T)
    (u := W) (v := G) (u' := fun t ↦ -wExt t) (v' := gExt)
    (fun t _ ↦ intervalIntegral.integral_hasDerivAt_left (hwC.intervalIntegrable _ _)
      (hwC.stronglyMeasurableAtFilter _ _) hwC.continuousAt)
    (fun t _ ↦ intervalIntegral.integral_hasDerivAt_right (hgC.intervalIntegrable _ _)
      (hgC.stronglyMeasurableAtFilter _ _) hgC.continuousAt)
    (hwC.neg.intervalIntegrable _ _) (hgC.intervalIntegrable _ _)
  have hlhs : ∫ t in (0 : ℝ)..T, w t * (∫ τ in (0 : ℝ)..t, g τ) = ∫ t in (0 : ℝ)..T, wExt t * G t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      have hG : G t = ∫ τ in (0 : ℝ)..t, g τ := intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ
        exact congrArg g (congrArg Subtype.val (projIcc_of_mem hT ⟨hτ.1, hτ.2.trans ht.2⟩))
      rw [← hG]; simp [wExt, projIcc_of_mem hT ht]
  have hrhs : ∫ t in (0 : ℝ)..T, W t * gExt t = ∫ t in (0 : ℝ)..T, (∫ τ in t..T, w τ) * g t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      have hW : W t = ∫ τ in t..T, w τ := intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.2] at hτ
        exact congrArg w (congrArg Subtype.val (projIcc_of_mem hT ⟨ht.1.trans hτ.1, hτ.2⟩))
      rw [hW]; simp [gExt, projIcc_of_mem hT ht]
  have hneg : ∫ t in (0 : ℝ)..T, -wExt t * G t = -∫ t in (0 : ℝ)..T, wExt t * G t := by
    simp only [neg_mul, intervalIntegral.integral_neg]
  simp only [W, G, intervalIntegral.integral_same, zero_mul, mul_zero, sub_self] at hibp
  rw [historyBoundaryTerm_zero, historyBoundaryTerm_terminal, hlhs, ← hrhs]; linarith [hibp, hneg]

/-- History integration-by-parts identity exchanging `[0, t]` accumulation with `[t, T]` tail. -/
theorem integral_history_ibp {w g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw : ContinuousOn w (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, w t * (∫ τ in (0 : ℝ)..t, g τ) =
      ∫ t in (0 : ℝ)..T, (∫ τ in t..T, w τ) * g t := by
  rw [integral_history_ibp_with_boundary hT hw hg, historyBoundaryTerm_terminal,
    historyBoundaryTerm_zero, sub_zero, neg_zero, zero_add]

/-- Specialization of `integral_history_ibp` to the accumulated plastic dissipation variation. -/
theorem integral_plasticHistory_ibp (p : ElastoplasticMaterial) {b aDot a qDot dqDot : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hw : ContinuousOn (fun t ↦ b t * aDot t * degradationDeriv p.residualStiffness (a t))
      (Icc 0 T))
    (hg : ContinuousOn (fun τ ↦ plasticRateDeriv p (qDot τ) * dqDot τ) (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, (b t * aDot t * degradationDeriv p.residualStiffness (a t)) *
        (∫ τ in (0 : ℝ)..t, plasticRateDeriv p (qDot τ) * dqDot τ) =
      ∫ t in (0 : ℝ)..T,
        (∫ τ in t..T, b τ * aDot τ * degradationDeriv p.residualStiffness (a τ)) *
          (plasticRateDeriv p (qDot t) * dqDot t) :=
  integral_history_ibp hT hw hg

/-- First-order inner-product integration by parts vanishing under `δ 0 = 0` and `P T = 0`. -/
theorem integral_inner_deriv_cancel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {P P' δ δ' : ℝ → E}
    (hδ0 : δ 0 = 0) (hPT : P T = 0)
    (hP_d : ∀ t ∈ Icc 0 T, HasDerivAt P (P' t) t) (hδ_d : ∀ t ∈ Icc 0 T, HasDerivAt δ (δ' t) t)
    (hP_c : ContinuousOn P (Icc 0 T)) (hP'_c : ContinuousOn P' (Icc 0 T))
    (hδ_c : ContinuousOn δ (Icc 0 T)) (hδ'_c : ContinuousOn δ' (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, (⟪P' t, δ t⟫_ℝ + ⟪P t, δ' t⟫_ℝ) = 0 := by
  have hcont : ContinuousOn (fun t ↦ ⟪P' t, δ t⟫_ℝ + ⟪P t, δ' t⟫_ℝ) (uIcc 0 T) := by
    rw [uIcc_of_le hT]; exact (hP'_c.inner hδ_c).add (hP_c.inner hδ'_c)
  have hderiv : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ ⟪P s, δ s⟫_ℝ)
      (⟪P' t, δ t⟫_ℝ + ⟪P t, δ' t⟫_ℝ) t := fun t ht ↦ by
    rw [uIcc_of_le hT] at ht; exact ((hP_d t ht).inner ℝ (hδ_d t ht)).congr_deriv (add_comm _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, hPT, hδ0,
    inner_zero_left, inner_zero_right, sub_self]

/-- Second-order inner-product integration by parts under quiescent initial forward and terminal
adjoint conditions. -/
theorem integral_inner_second_deriv_ibp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {u u' u'' ξ ξ' ξ'' : ℝ → E}
    (hu0 : u 0 = 0) (hu'0 : u' 0 = 0) (hξT : ξ T = 0) (hξ'T : ξ' T = 0)
    (hu_d : ∀ t ∈ Icc 0 T, HasDerivAt u (u' t) t) (hu'_d : ∀ t ∈ Icc 0 T, HasDerivAt u' (u'' t) t)
    (hξ_d : ∀ t ∈ Icc 0 T, HasDerivAt ξ (ξ' t) t) (hξ'_d : ∀ t ∈ Icc 0 T, HasDerivAt ξ' (ξ'' t) t)
    (hu_c : ContinuousOn u (Icc 0 T)) (hu''_c : ContinuousOn u'' (Icc 0 T))
    (hξ_c : ContinuousOn ξ (Icc 0 T)) (hξ''_c : ContinuousOn ξ'' (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, (⟪u'' t, ξ t⟫_ℝ - ⟪ξ'' t, u t⟫_ℝ) = 0 := by
  have hcont : ContinuousOn (fun t ↦ ⟪u'' t, ξ t⟫_ℝ - ⟪ξ'' t, u t⟫_ℝ) (uIcc 0 T) := by
    rw [uIcc_of_le hT]; exact (hu''_c.inner hξ_c).sub (hξ''_c.inner hu_c)
  have hderiv : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ ⟪u' s, ξ s⟫_ℝ - ⟪ξ' s, u s⟫_ℝ)
      (⟪u'' t, ξ t⟫_ℝ - ⟪ξ'' t, u t⟫_ℝ) t := fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    refine (((hu'_d t ht).inner ℝ (hξ_d t ht)).sub
      ((hξ'_d t ht).inner ℝ (hu_d t ht))).congr_deriv ?_
    rw [real_inner_comm (ξ' t) (u' t)]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    hξT, hξ'T, hu0, hu'0]; simp only [inner_zero_left, inner_zero_right, sub_self]

end HistoryAndTemporalIBP

section SpatialGreenIBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Infinitesimal symmetric strain field `ε(u)(x) = symm(∇u(x))` on `EuclideanSpace ℝ ι`. -/
noncomputable def symmStrain (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (Matrix.deformationMatrix u x).infinitesimalStrain

theorem symmStrain_def (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    symmStrain u x = (Matrix.deformationMatrix u x).infinitesimalStrain := by rfl

/-- Spatial vector-field divergence `∇ · V(x) = tr(∇V(x))` on `EuclideanSpace ℝ ι`. -/
noncomputable def spatialDiv (V : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (Matrix.deformationMatrix V x).trace

theorem spatialDiv_def (V : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    spatialDiv V x = (Matrix.deformationMatrix V x).trace := by rfl

/-- Continuity of `spatialDiv V` for `C¹` vector fields. -/
theorem continuous_spatialDiv {V : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hV : ContDiff ℝ 1 V) : Continuous (spatialDiv V) := by
  have heq : spatialDiv V = fun x ↦
      ∑ i : ι, (fderiv ℝ V x (EuclideanSpace.single i 1)).ofLp i := by
    ext x; rw [spatialDiv_def, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i)
      (Matrix.deformationMatrix_mulVec V x (EuclideanSpace.single i 1)).symm).trans
        (by simp [Matrix.toLpLin_apply]) |> Eq.symm
  rw [heq]; exact continuous_finsetSum Finset.univ fun i _ ↦
    (EuclideanSpace.proj i).continuous.comp
      ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma integrable_and_integral_finset_sum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩

/-- Spatial divergence integration by parts `∫_Ω φ (-∇ · V) = ∫_Ω ⟪∇φ, V⟫` when either `φ` or
`V` is compactly supported inside `Ω`. -/
theorem setIntegral_mul_neg_spatialDiv_eq_inner_gradient {Ω : Set (EuclideanSpace ℝ ι)}
    {φ : EuclideanSpace ℝ ι → ℝ} {V : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hφ : ContDiff ℝ 1 φ) (hV : ContDiff ℝ 1 V)
    (hsupp : (HasCompactSupport φ ∧ tsupport φ ⊆ Ω) ∨ (HasCompactSupport V ∧ tsupport V ⊆ Ω)) :
    ∫ x in Ω, φ x * (-spatialDiv V x) = ∫ x in Ω, ⟪gradient φ x, V x⟫_ℝ := by
  let e : ι → EuclideanSpace ℝ ι := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let u : ι → EuclideanSpace ℝ ι → ℝ := fun i x ↦ φ x * EuclideanSpace.proj i (V x)
  have hu_cd : ∀ i, ContDiff ℝ 1 (u i) := fun i ↦ hφ.mul (contDiff_const.clm_apply hV)
  have hu_supp : ∀ i, HasCompactSupport (u i) ∧ tsupport (u i) ⊆ Ω := fun i ↦ by
    rcases hsupp with ⟨hs, hΩ⟩ | ⟨hs, hΩ⟩
    · exact ⟨hs.mul_right, fun z hz ↦ hΩ (tsupport_mul_subset_left hz)⟩
    · exact ⟨(hs.comp_left (map_zero (EuclideanSpace.proj i))).mul_left, fun z hz ↦
        hΩ (tsupport_comp_subset (map_zero (EuclideanSpace.proj i)) V
          (tsupport_mul_subset_right hz))⟩
  have hu_zero : ∀ i, ∫ x in Ω, fderiv ℝ (u i) x (e i) = 0 := fun i ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      by rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hx ((hu_supp i).2 h)]; rfl]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hu_cd i) (hu_supp i).1 (e i)
  have hpt : ∀ x, ∑ i : ι, fderiv ℝ (u i) x (e i) = ⟪gradient φ x, V x⟫_ℝ + φ x * spatialDiv V x :=
    fun x ↦ by
      have hfd : ∀ i, fderiv ℝ (u i) x (e i) = fderiv ℝ φ x (e i) * (V x).ofLp i +
          φ x * (fderiv ℝ V x (e i)).ofLp i := fun i ↦ by
        have h1 := (hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt (x := x)
        have h2 : HasFDerivAt (fun y ↦ EuclideanSpace.proj i (V y))
            ((EuclideanSpace.proj i).comp (fderiv ℝ V x)) x :=
          ((hasFDerivAt_const (EuclideanSpace.proj i) x).clm_apply
            (hV.differentiable one_ne_zero).differentiableAt.hasFDerivAt).congr_fderiv
              (by ext; simp)
        have hm := congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ L (e i)) (h1.fun_mul h2).fderiv
        change fderiv ℝ (u i) x (e i) = _ at hm
        rw [hm, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
          smul_eq_mul]
        change _ = fderiv ℝ φ x (e i) * EuclideanSpace.proj i (V x) +
          φ x * EuclideanSpace.proj i (fderiv ℝ V x (e i)); ring
      simp_rw [hfd, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hgrad : ∑ i : ι, fderiv ℝ φ x (e i) * (V x).ofLp i = ⟪gradient φ x, V x⟫_ℝ := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
        have hv : V x = ∑ i : ι, (V x).ofLp i • e i := by
          ext j; simp [e, PiLp.ofLp_single, Pi.single_apply]
        conv_rhs => rw [hv, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
      have hdiv : ∑ i : ι, (fderiv ℝ V x (e i)).ofLp i = spatialDiv V x := by
        rw [spatialDiv_def, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i)
          (Matrix.deformationMatrix_mulVec V x (e i)).symm).trans
            (by simp [e, Matrix.toLpLin_apply])
      rw [hgrad, hdiv]
  obtain ⟨h12_int, hsum⟩ := integrable_and_integral_finset_sum Finset.univ
    (μ := volume.restrict Ω) fun i _ ↦
      (TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hu_cd i) (hu_supp i).1
        (e i)).integrableOn
  simp_rw [hpt, hu_zero, Finset.sum_const_zero] at hsum h12_int
  have hint1 : IntegrableOn (fun x ↦ ⟪gradient φ x, V x⟫_ℝ) Ω := by
    refine ((((InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)).inner hV.continuous).integrable_of_hasCompactSupport
        ?_).integrableOn
    rcases hsupp with ⟨hs, _⟩ | ⟨hs, _⟩
    · exact HasCompactSupport.of_support_subset_isCompact hs fun x hx ↦ by
        by_contra hnot; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot])
    · exact HasCompactSupport.of_support_subset_isCompact hs fun x hx ↦ by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
  have hint2 : IntegrableOn (fun x ↦ φ x * spatialDiv V x) Ω :=
    (h12_int.sub hint1).congr (Eventually.of_forall fun x ↦ by dsimp; ring)
  rw [integral_add hint1 hint2, add_comm] at hsum; simp only [mul_neg, integral_neg]
  exact neg_eq_iff_add_eq_zero.mpr hsum

omit [DecidableEq ι] in
private lemma contDiff_smul_gradient (κ ψ : EuclideanSpace ℝ ι → ℝ)
    (hκ : ContDiff ℝ 1 κ) (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (fun y ↦ κ y • gradient ψ y) :=
  hκ.smul ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.contDiff.comp
    (hψ.fderiv_right (m := 1) (by norm_num)))

/-- Symmetric spatial Green's identity `∫_Ω (-β ∇·(κ ∇ψ)) = ∫_Ω (-∇·(κ ∇β)) ψ` for compactly
supported `β` inside `Ω`. -/
theorem setIntegral_selfAdjoint_div_grad {Ω : Set (EuclideanSpace ℝ ι)}
    {β ψ κ : EuclideanSpace ℝ ι → ℝ} (hβ : ContDiff ℝ 2 β) (hψ : ContDiff ℝ 2 ψ)
    (hκ : ContDiff ℝ 1 κ) (hsupp : HasCompactSupport β) (hΩ : tsupport β ⊆ Ω) :
    ∫ x in Ω, (-β x * spatialDiv (fun y ↦ κ y • gradient ψ y) x) =
      ∫ x in Ω, (-spatialDiv (fun y ↦ κ y • gradient β y) x) * ψ x := by
  have hgψ : ContDiff ℝ 1 (fun y ↦ κ y • gradient ψ y) := contDiff_smul_gradient κ ψ hκ hψ
  have hgβ : ContDiff ℝ 1 (fun y ↦ κ y • gradient β y) := contDiff_smul_gradient κ β hκ hβ
  have hts_V2 : tsupport (fun y ↦ κ y • gradient β y) ⊆ tsupport β :=
    closure_minimal (fun x hx ↦ by
      by_contra hn
      have h0 : gradient β x = 0 := by simp [gradient, fderiv_of_notMem_tsupport ℝ hn]
      exact hx (by simp [h0])) (isClosed_tsupport β)
  have hsupp_V2 : HasCompactSupport (fun y ↦ κ y • gradient β y) :=
    HasCompactSupport.of_support_subset_isCompact hsupp ((subset_tsupport _).trans hts_V2)
  have h1 := setIntegral_mul_neg_spatialDiv_eq_inner_gradient (hβ.of_le (by norm_num))
    hgψ (Or.inl ⟨hsupp, hΩ⟩)
  have h2 := setIntegral_mul_neg_spatialDiv_eq_inner_gradient (hψ.of_le (by norm_num))
    hgβ (Or.inr ⟨hsupp_V2, hts_V2.trans hΩ⟩)
  have hmid : ∫ x in Ω, ⟪gradient β x, κ x • gradient ψ x⟫_ℝ =
      ∫ x in Ω, ⟪gradient ψ x, κ x • gradient β x⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm])
  have hl : ∫ x in Ω, (-β x * spatialDiv (fun y ↦ κ y • gradient ψ y) x) =
      ∫ x in Ω, β x * (-spatialDiv (fun y ↦ κ y • gradient ψ y) x) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hr : ∫ x in Ω, ψ x * (-spatialDiv (fun y ↦ κ y • gradient β y) x) =
      ∫ x in Ω, (-spatialDiv (fun y ↦ κ y • gradient β y) x) * ψ x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  exact hl.trans (h1.trans (hmid.trans (h2.symm.trans hr)))

end SpatialGreenIBP

end Papers.arxiv_2207_09678
