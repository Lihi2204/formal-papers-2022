module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.InitialBoundaryDualAction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Euler--Lagrange Recovery for the Augmented IBVP Dual Principle

This module proves the main Euler--Lagrange recovery theorem for the augmented initial-boundary
value problem dual functional $S_{ibvp}[\lambda, \gamma, \rho]$ (`\label{eq:S_ibvp}`, lines 376–388
of `Dislocations_dual.tex`), showing that stationary points of $S_{ibvp}$ over admissible dual
variations recover all three interior PDEs `\label{eq:H-J_ibc}` on $\Omega \times (0, T)$ and all
four initial and boundary conditions `\label{eq:ibc}` on $\Omega \times \{0\}$,
$(\partial\Omega \cap \Gamma_\tau) \times (0, T)$,
$(\partial\Omega \cap \Gamma_u) \times (0, T)$, and
$(\partial\Omega \cap \Gamma_{\nabla u}) \times (0, T)$, together with the empty
$\partial\Omega_{\nabla u}$ prescription remark (line 307).

## Main declarations

* `isIbvpSolution_of_stationary_ibvpDualAction`: complete recovery of `IsIbvpSolution` from
  stationarity of `ibvpDualAction`.
* `isIbvpGradCondition_empty`, `isIbvpAdmissibleVariation_empty_grad_iff`: formalization of the
  line 307 remark that when $\partial\Omega_{\nabla u} = \emptyset$, $\rho$ is arbitrarily
  prescribed on $\partial\Omega \times (0, T)$ and the gradient boundary condition holds vacuously.

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v4`), Section 5
  (`\label{sec:nonlin_bc}`, lines 284–388):
  - Empty $\partial\Omega_{\nabla u}$ prescription remark (line 307):
    `isIbvpGradCondition_empty`, `isIbvpAdmissibleVariation_empty_grad_iff`.
  - Complete Euler--Lagrange recovery of `\label{eq:H-J_ibc}` and `\label{eq:ibc}` from
    stationarity of `\label{eq:S_ibvp}` (lines 384–388):
    `isIbvpSolution_of_stationary_ibvpDualAction`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

namespace Papers.arxiv_2211_00079

private lemma continuousOn_finset_sum {α ι : Type*} [TopologicalSpace α]
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a t ha ih =>
    convert (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    ext x
    exact Finset.sum_insert ha

private lemma continuousOn_add_fn {α : Type*} [TopologicalSpace α]
    {s : Set α} {f g : α → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x + g x) s := hf.add hg

private lemma continuousOn_sub_fn {α : Type*} [TopologicalSpace α]
    {s : Set α} {f g : α → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x - g x) s := hf.sub hg

private lemma continuousOn_const_mul_fn {α : Type*} [TopologicalSpace α]
    {s : Set α} (c : ℝ) {f : α → ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ c * f x) s := continuousOn_const.mul hf

section IbvpEulerLagrange

variable {d n : ℕ}

/-- **Euler--Lagrange recovery of the complete IBVP solution** (`Dislocations_dual.tex`, Section
5, lines 284–388):
on a bounded Gauss--Green domain with continuous outward unit normal and full-support boundary
measure, if $(\lambda, \gamma, \rho)$ is a stationary point of $S_{ibvp}$ and $U_H$ satisfies
primal stationarity $\partial_U M(U_H, L, x, t) = P$, then the reconstructed primal fields
$(u^H, B^H, C^H) = U_H(P, L, x, t)$ solve all three interior PDEs `\label{eq:H-J_ibc}` on
$\Omega \times (0, T)$ as well as all four initial and boundary conditions `\label{eq:ibc}` on
$\Omega \times \{0\}$, $(\partial\Omega \cap \Gamma_\tau) \times (0, T)$,
$(\partial\Omega \cap \Gamma_u) \times (0, T)$, and
$(\partial\Omega \cap \Gamma_{\nabla u}) \times (0, T)$. -/
theorem isIbvpSolution_of_stationary_ibvpDualAction
    {A_const : Fin n → Fin n → ℝ} {B_const : Fin n → Fin n → Fin d → ℝ}
    {C_const : Fin n → Fin n → Fin d → Fin d → ℝ}
    {f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ}
    {A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ}
    {H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n}
    {Ω Γ_τ Γ_u Γ_grad U_open : Set (EuclideanSpace ℝ (Fin d))}
    {D : MeasureTheory.GaussGreenBundle d} {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hn_cont : ContinuousOn D.outwardNormal (frontier Ω))
    (hsupp : HasFullSupportBoundaryMeasure Ω D) (hT : 0 < T)
    (hΓ_τ : IsOpen Γ_τ) (hΓ_u : IsOpen Γ_u) (hΓ_grad : IsOpen Γ_grad)
    (hU_open : IsOpen U_open) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {u_init : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {τ_bar u_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {B_bdry : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    (hu_init : ContinuousOn u_init (closure Ω))
    (hτ_bar : ContinuousOn τ_bar (frontier Ω ×ˢ Icc 0 T))
    (hu_bdry : ContinuousOn u_bdry (frontier Ω ×ˢ Icc 0 T))
    (hB_bdry : ContinuousOn B_bdry (frontier Ω ×ˢ Icc 0 T))
    {lam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {γ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ}
    (hlam : ContDiffOn ℝ 2 lam (U_open ×ˢ J))
    (hγ : ContDiffOn ℝ 2 γ (U_open ×ˢ J))
    (hρ : ContDiffOn ℝ 2 ρ (U_open ×ˢ J))
    (hUH_cd : ContDiff ℝ 2
      (fun q : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦ UH q.1.1 q.1.2 q.2.1 q.2.2))
    (hH_cd : ContDiff ℝ 2
      (fun q : IbvpPrimalSpace d n × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        H q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (hF_cd : ContDiff ℝ 2 (ibvpNonlinearFlux f_nl A_nl))
    (hprimal : ∀ p ∈ closure Ω ×ˢ Icc 0 T,
      IsIbvpStationaryPrimal f_nl A_nl H UH
        (ibvpDualP A_const B_const C_const lam γ ρ p) (ibvpDualL lam p) p.1 p.2)
    (hstat : IsStationaryIbvpDualAction A_const B_const C_const f_nl A_nl H UH
      Ω Γ_τ Γ_u Γ_grad U_open D J T u_init τ_bar u_bdry B_bdry lam γ ρ) :
    IsIbvpSolution A_const B_const C_const f_nl A_nl Ω Γ_τ Γ_u Γ_grad D T
      u_init τ_bar u_bdry B_bdry
      (fun q ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).1)
      (fun q ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).2.1)
      (fun q ↦
        (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).2.2) := by
  let W := U_open ×ˢ J
  have hW : IsOpen W := hU_open.prod hJ
  have hle12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hle1inf : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hlam1 : ContDiffOn ℝ 1 lam W := hlam.of_le hle12
  have hγ1 : ContDiffOn ℝ 1 γ W := hγ.of_le hle12
  have hρ1 : ContDiffOn ℝ 1 ρ W := hρ.of_le hle12
  have hUH1 : ContDiff ℝ 1
      (fun q : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦ UH q.1.1 q.1.2 q.2.1 q.2.2) := hUH_cd.of_le hle12
  have hH1 : ContDiff ℝ 1
      (fun q : IbvpPrimalSpace d n × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        H q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := hH_cd.of_le hle12
  have hF1 : ContDiff ℝ 1 (ibvpNonlinearFlux f_nl A_nl) := hF_cd.of_le hle12
  have hP1 : ContDiffOn ℝ 1 (fun p ↦ ibvpDualP A_const B_const C_const lam γ ρ p) W := by
    have hlt : ∀ I, ContDiffOn ℝ 1 (fun q ↦ timePartial (fun w ↦ lam w I) q) W := fun I ↦
      contDiffOn_timePartial (Iff.mp contDiffOn_pi hlam I) hW (m := 1) (by norm_num)
    have hls : ∀ k I, ContDiffOn ℝ 1 (fun q ↦ spacePartial k (fun w ↦ lam w I) q) W := fun k I ↦
      contDiffOn_spacePartial (Iff.mp contDiffOn_pi hlam I) hW (m := 1) (by norm_num) k
    have hgs : ∀ i I, ContDiffOn ℝ 1 (fun q ↦ spacePartial i (fun w ↦ γ w I i) q) W := fun i I ↦
      contDiffOn_spacePartial
        (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hγ I) i) hW (m := 1) (by norm_num) i
    have hrs : ∀ j I i, ContDiffOn ℝ 1 (fun q ↦ spacePartial j (fun w ↦ ρ w I i j) q) W :=
      fun j I i ↦ contDiffOn_spacePartial
        (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
          (Iff.mp contDiffOn_pi hρ I) i) j) hW (m := 1) (by norm_num) j
    simp only [ibvpDualP_apply]
    refine (contDiffOn_pi.2 fun I ↦ ?_).prodMk
      ((contDiffOn_pi.2 fun I ↦ contDiffOn_pi.2 fun i ↦ ?_).prodMk
        (contDiffOn_pi.2 fun I ↦ contDiffOn_pi.2 fun i ↦
          contDiffOn_pi.2 fun j ↦
            Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hρ1 I) i) j))
    · refine (((hlt I).add (ContDiffOn.sum fun i _ ↦ hgs i I)).add
        (ContDiffOn.sum fun J' _ ↦ contDiffOn_const.mul (Iff.mp contDiffOn_pi hlam1 J'))).sub
        (ContDiffOn.sum fun J' _ ↦ ContDiffOn.sum fun k _ ↦
          contDiffOn_const.mul (hls k J'))
    · refine ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hγ1 I) i).add
        (ContDiffOn.sum fun j _ ↦ hrs j I i)).sub
        (ContDiffOn.sum fun J' _ ↦ ContDiffOn.sum fun l _ ↦
          contDiffOn_const.mul (hls l J'))
  have hL1 : ContDiffOn ℝ 1 (fun p ↦ ibvpDualL lam p) W := by
    simp only [ibvpDualL_apply]
    exact (contDiffOn_pi.2 fun I ↦ Iff.mp contDiffOn_pi hlam1 I).prodMk
      (contDiffOn_pi.2 fun I ↦ contDiffOn_pi.2 fun k ↦
        (contDiffOn_spacePartial (Iff.mp contDiffOn_pi hlam I) hW (m := 1) (by norm_num) k).neg)
  let uH := fun q ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).1
  let BH := fun q ↦
    (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).2.1
  let CH := fun q ↦
    (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).2.2
  have hU_comp : ContDiffOn ℝ 1
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2) W :=
    hUH1.comp_contDiffOn ((hP1.prodMk hL1).prodMk contDiffOn_id)
  have huH1 : ContDiffOn ℝ 1 uH W := hU_comp.fst
  have hBH1 : ContDiffOn ℝ 1 BH W := hU_comp.snd.fst
  have hCH1 : ContDiffOn ℝ 1 CH W := hU_comp.snd.snd
  have hvar_eq : ∀ (δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
      (δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
      (δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ),
      (∀ I : Fin n, ContDiff ℝ ∞ (fun q ↦ δlam q I)) →
      (∀ I : Fin n, HasCompactSupport (fun q ↦ δlam q I)) →
      (∀ I : Fin n, tsupport (fun q ↦ δlam q I) ⊆ U_open ×ˢ J) →
      (∀ (I : Fin n) (i : Fin d), ContDiff ℝ ∞ (fun q ↦ δγ q I i)) →
      (∀ (I : Fin n) (i : Fin d), HasCompactSupport (fun q ↦ δγ q I i)) →
      (∀ (I : Fin n) (i : Fin d), tsupport (fun q ↦ δγ q I i) ⊆ U_open ×ˢ J) →
      (∀ (I : Fin n) (i j : Fin d), ContDiff ℝ ∞ (fun q ↦ δρ q I i j)) →
      (∀ (I : Fin n) (i j : Fin d), HasCompactSupport (fun q ↦ δρ q I i j)) →
      (∀ (I : Fin n) (i j : Fin d), tsupport (fun q ↦ δρ q I i j) ⊆ U_open ×ˢ J) →
      IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T δlam δγ δρ →
      (∫ x in Ω, ∑ I : Fin n, δlam (x, 0) I * (uH (x, 0) I - u_init x I)) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n,
        δlam p I * ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I) +
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
        ∑ I : Fin n, δlam (y, t) I *
          ((∑ k : Fin d,
              ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I k *
                D.outwardNormal y k) - τ_bar (y, t) I) ∂D.boundaryMeasure) -
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
        ∑ I : Fin n, ∑ i : Fin d,
          δγ (y, t) I i * (uH (y, t) I - u_bdry (y, t) I) * D.outwardNormal y i
            ∂D.boundaryMeasure) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d,
        δγ p I i * ibvpGradResidual uH BH p I i) -
      (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
        ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          δρ (y, t) I i j * (BH (y, t) I i - B_bdry (y, t) I i) * D.outwardNormal y j
            ∂D.boundaryMeasure) +
      (∫ p in Ω ×ˢ Ioo 0 T, ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        δρ p I i j * ibvpHessResidual BH CH p I i j) = 0 := by
    intro δlam δγ δρ hdl_s hdl_c hdl_t hdγ_s hdγ_c hdγ_t hdρ_s hdρ_c hdρ_t hadm
    have hdl1 : ContDiffOn ℝ 1 δlam W :=
      contDiffOn_pi.2 fun I ↦ ((hdl_s I).of_le hle1inf).contDiffOn
    have hdγ1 : ContDiffOn ℝ 1 δγ W :=
      contDiffOn_pi.2 fun I ↦ contDiffOn_pi.2 fun i ↦ ((hdγ_s I i).of_le hle1inf).contDiffOn
    have hdρ1 : ContDiffOn ℝ 1 δρ W :=
      contDiffOn_pi.2 fun I ↦ contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦
        ((hdρ_s I i j).of_le hle1inf).contDiffOn
    have hd := (hasDerivAt_ibvpDualAction hΩ_open hΩ_bdd hD hT hΓ_τ hΓ_u hΓ_grad
      hU_open hJ hsub hu_init hτ_bar hu_bdry hB_bdry
      hlam1 hdl1 hγ1 hdγ1 hρ1 hdρ1 hUH1 hH1 hF1 hprimal).deriv
    rw [← ibvpFirstVariation_eq_collected_of_admissible hΩ_open hΩ_bdd hD hT hΓ_τ hΓ_u hΓ_grad
      hU_open hJ hsub hu_init hτ_bar hu_bdry hB_bdry
      huH1 hBH1 hCH1 hdl1 hdγ1 hdρ1 hF1 hadm, ← hd]
    rw [isStationaryIbvpDualAction_iff] at hstat
    exact hstat δlam δγ δρ hdl_s hdl_c hdl_t hdγ_s hdγ_c hdγ_t hdρ_s hdρ_c hdρ_t hadm
  have hF_comp := hF1.comp_contDiffOn (huH1.prodMk (hBH1.prodMk hCH1))
  have hf_c : ContinuousOn (fun p ↦ f_nl (uH p) (BH p) (CH p)) W := by
    have h1 := hF_comp.fst.continuousOn
    simp only [Function.comp_apply, ibvpNonlinearFlux_apply] at h1
    exact h1
  have hAnl_1 : ∀ (I : Fin n) (k : Fin d),
      ContDiffOn ℝ 1 (fun p ↦ A_nl (uH p) (BH p) (CH p) I k) W := fun I k ↦ by
    have h2 := Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hF_comp.snd I) k
    simp only [Function.comp_apply, ibvpNonlinearFlux_apply] at h2
    exact h2
  have hev_cont : ∀ I : Fin n,
      ContinuousOn (fun p ↦ ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I)
        (Ω ×ˢ Ioo 0 T) := fun I ↦ by
    have hsub_o : Ω ×ˢ Ioo 0 T ⊆ W :=
      (prod_mono subset_closure Ioo_subset_Icc_self).trans hsub
    simp only [ibvpEvolutionResidual_apply]
    refine (continuousOn_sub_fn
      (continuousOn_timePartial hU_open hJ (Iff.mp contDiffOn_pi huH1 I))
      (continuousOn_add_fn
        (continuousOn_add_fn
          (continuousOn_add_fn
            (continuousOn_add_fn
              (continuousOn_finset_sum Finset.univ fun J' _ ↦
                continuousOn_const_mul_fn (A_const I J')
                  (Iff.mp contDiffOn_pi huH1 J').continuousOn)
              (continuousOn_finset_sum Finset.univ fun J' _ ↦
                continuousOn_finset_sum Finset.univ fun k _ ↦
                  continuousOn_const_mul_fn (B_const I J' k)
                    (continuousOn_spacePartial k hU_open hJ (Iff.mp contDiffOn_pi huH1 J'))))
            (continuousOn_finset_sum Finset.univ fun J' _ ↦
              continuousOn_finset_sum Finset.univ fun k _ ↦
                continuousOn_finset_sum Finset.univ fun l _ ↦
                  continuousOn_const_mul_fn (C_const I J' k l)
                    (continuousOn_spacePartial l hU_open hJ
                      (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH1 J') k))))
          (Iff.mp continuousOn_pi hf_c I))
        (continuousOn_finset_sum Finset.univ fun k _ ↦
          continuousOn_spacePartial k hU_open hJ (hAnl_1 I k)))).mono hsub_o
  have hgr_cont : ∀ (I : Fin n) (i : Fin d),
      ContinuousOn (fun p ↦ ibvpGradResidual uH BH p I i) (Ω ×ˢ Ioo 0 T) := fun I i ↦ by
    simp only [ibvpGradResidual_apply]
    exact ((continuousOn_spacePartial i hU_open hJ (Iff.mp contDiffOn_pi huH1 I)).sub
      (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH1 I) i).continuousOn).mono
      ((prod_mono subset_closure Ioo_subset_Icc_self).trans hsub)
  have hhs_cont : ∀ (I : Fin n) (i j : Fin d),
      ContinuousOn (fun p ↦ ibvpHessResidual BH CH p I i j) (Ω ×ˢ Ioo 0 T) := fun I i j ↦ by
    simp only [ibvpHessResidual_apply]
    exact ((continuousOn_spacePartial j hU_open hJ
        (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH1 I) i)).sub
      (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
        (Iff.mp contDiffOn_pi hCH1 I) i) j).continuousOn).mono
      ((prod_mono subset_closure Ioo_subset_Icc_self).trans hsub)
  have hsol_int : IsIbvpInteriorSolution A_const B_const C_const f_nl A_nl Ω T uH BH CH := by
    rw [isIbvpInteriorSolution_iff]
    refine ⟨fun x hx t ht I ↦ ?_, fun x hx t ht I i ↦ ?_, fun x hx t ht I i j ↦ ?_⟩
    · refine eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ_open (hev_cont I)
        (fun φ hφ hφ_cpt hφ_ts ↦ ?_) x hx t ht
      have hφ_W : tsupport φ ⊆ W :=
        hφ_ts.trans ((prod_mono subset_closure Ioo_subset_Icc_self).trans hsub)
      have hadm : IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T
          (fun q ↦ Pi.single I (φ q)) 0 0 := by
        rw [isIbvpAdmissibleVariation_iff]
        refine ⟨fun y _ I' ↦ ?_, fun y hy _ _ I' ↦ ?_,
          fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl⟩
        · by_cases hI : I' = I
          · subst hI; simp only [Pi.single_eq_same]
            exact image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl T (hφ_ts hm).2.2
          · simp [Pi.single_eq_of_ne hI]
        · by_cases hI : I' = I
          · subst hI; simp only [Pi.single_eq_same]
            exact image_eq_zero_of_notMem_tsupport fun hm ↦
              hy.1.2 (mem_interior_iff_mem_nhds.mpr (hΩ_open.mem_nhds (hφ_ts hm).1))
          · simp [Pi.single_eq_of_ne hI]
      have h0 := hvar_eq (fun q ↦ Pi.single I (φ q)) 0 0
        (fun I' ↦ by by_cases hI : I' = I <;> simp [hI, hφ, contDiff_const])
        (fun I' ↦ by
          by_cases hI : I' = I
          · subst hI; simpa only [Pi.single_eq_same] using hφ_cpt
          · simp only [Pi.single_eq_of_ne hI]; exact HasCompactSupport.zero)
        (fun I' ↦ by
          by_cases hI : I' = I
          · subst hI; simpa only [Pi.single_eq_same] using hφ_W
          · simp [Pi.single_eq_of_ne hI])
        (fun _ _ ↦ contDiff_const) (fun _ _ ↦ HasCompactSupport.zero)
        (fun _ _ ↦ by simp)
        (fun _ _ _ ↦ contDiff_const) (fun _ _ _ ↦ HasCompactSupport.zero)
        (fun _ _ _ ↦ by simp) hadm
      have hi0 : (∫ y in Ω, ∑ I' : Fin n, Pi.single (M := fun _ ↦ ℝ) I (φ (y, 0)) I' *
          (uH (y, 0) I' - u_init y I')) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦
          Finset.sum_eq_zero fun I' _ ↦ by
            by_cases hI : I' = I
            · subst hI; simp only [Pi.single_eq_same]
              have hφ0 : φ (y, 0) = 0 :=
                image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hφ_ts hm).2.1
              simp [hφ0]
            · simp [Pi.single_eq_of_ne hI]
      have hb0 : (∫ s in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
          ∑ I' : Fin n, Pi.single (M := fun _ ↦ ℝ) I (φ (y, s)) I' *
            ((∑ k : Fin d,
                ibvpTractionFlux B_const C_const A_nl (uH (y, s)) (BH (y, s)) (CH (y, s)) I' k *
                  D.outwardNormal y k) - τ_bar (y, s) I') ∂D.boundaryMeasure) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦
          setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
            Finset.sum_eq_zero fun I' _ ↦ by
              by_cases hI : I' = I
              · subst hI; simp only [Pi.single_eq_same]
                have hφy : φ (y, s) = 0 :=
                  image_eq_zero_of_notMem_tsupport fun hm ↦
                    hy.1.2 (mem_interior_iff_mem_nhds.mpr (hΩ_open.mem_nhds (hφ_ts hm).1))
                simp [hφy]
              · simp [Pi.single_eq_of_ne hI]
      simp only [hi0, hb0, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        MeasureTheory.integral_zero, zero_add, add_zero, sub_zero] at h0
      have hcongr : (∫ p in Ω ×ˢ Ioo 0 T, ∑ I' : Fin n, Pi.single (M := fun _ ↦ ℝ) I (φ p) I' *
            ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I') =
          ∫ p in Ω ×ˢ Ioo 0 T,
            ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I * φ p :=
        setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo) fun p _ ↦ by
          rw [Finset.sum_eq_single I (fun I' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
            (fun h ↦ absurd (Finset.mem_univ I) h), Pi.single_eq_same, mul_comm]
      rwa [hcongr] at h0
    · refine eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ_open (hgr_cont I i)
        (fun φ hφ hφ_cpt hφ_ts ↦ ?_) x hx t ht
      have hφ_W : tsupport φ ⊆ W :=
        hφ_ts.trans ((prod_mono subset_closure Ioo_subset_Icc_self).trans hsub)
      have hadm : IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T
          0 (fun q ↦ Pi.single I (Pi.single i (φ q))) 0 := by
        rw [isIbvpAdmissibleVariation_iff]
        refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun y hy _ _ I' i' ↦ ?_,
          fun _ _ _ _ _ _ _ ↦ rfl⟩
        by_cases hI : I' = I
        · subst hI; by_cases hi : i' = i
          · subst hi; simp only [Pi.single_eq_same]
            exact image_eq_zero_of_notMem_tsupport fun hm ↦
              hy.1.2 (mem_interior_iff_mem_nhds.mpr (hΩ_open.mem_nhds (hφ_ts hm).1))
          · simp [Pi.single_eq_of_ne hi]
        · simp [Pi.single_eq_of_ne hI]
      have h0 := hvar_eq 0 (fun q ↦ Pi.single I (Pi.single i (φ q))) 0
        (fun _ ↦ contDiff_const) (fun _ ↦ HasCompactSupport.zero) (fun _ ↦ by simp)
        (fun I' i' ↦ by
          by_cases hI : I' = I
          · subst hI; by_cases hi : i' = i <;> simp [hi, hφ, contDiff_const]
          · simp [Pi.single_eq_of_ne hI, contDiff_const])
        (fun I' i' ↦ by
          by_cases hI : I' = I
          · subst hI; by_cases hi : i' = i
            · subst hi; simpa only [Pi.single_eq_same] using hφ_cpt
            · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hi]; exact HasCompactSupport.zero
          · simp only [Pi.single_eq_of_ne hI]; exact HasCompactSupport.zero)
        (fun I' i' ↦ by
          by_cases hI : I' = I
          · subst hI; by_cases hi : i' = i
            · subst hi; simpa only [Pi.single_eq_same] using hφ_W
            · simp [Pi.single_eq_of_ne hi]
          · simp [Pi.single_eq_of_ne hI])
        (fun _ _ _ ↦ contDiff_const) (fun _ _ _ ↦ HasCompactSupport.zero)
        (fun _ _ _ ↦ by simp) hadm
      have hb0 : (∫ s in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
          ∑ I' : Fin n, ∑ i' : Fin d,
            Pi.single (M := fun _ ↦ (Fin d → ℝ)) I (Pi.single i (φ (y, s))) I' i' *
              (uH (y, s) I' - u_bdry (y, s) I') * D.outwardNormal y i' ∂D.boundaryMeasure) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦
          setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
            Finset.sum_eq_zero fun I' _ ↦ Finset.sum_eq_zero fun i' _ ↦ by
              by_cases hI : I' = I
              · subst hI; by_cases hi : i' = i
                · subst hi; simp only [Pi.single_eq_same]
                  have hφy : φ (y, s) = 0 :=
                    image_eq_zero_of_notMem_tsupport fun hm ↦
                      hy.1.2 (mem_interior_iff_mem_nhds.mpr (hΩ_open.mem_nhds (hφ_ts hm).1))
                  simp [hφy]
                · simp [Pi.single_eq_of_ne hi]
              · simp [Pi.single_eq_of_ne hI]
      simp only [hb0, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        MeasureTheory.integral_zero, zero_add, add_zero, sub_zero] at h0
      have hcongr : (∫ p in Ω ×ˢ Ioo 0 T, ∑ I' : Fin n, ∑ i' : Fin d,
            Pi.single (M := fun _ ↦ (Fin d → ℝ)) I (Pi.single i (φ p)) I' i' *
              ibvpGradResidual uH BH p I' i') =
          ∫ p in Ω ×ˢ Ioo 0 T, ibvpGradResidual uH BH p I i * φ p :=
        setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo) fun p _ ↦ by
          rw [Finset.sum_eq_single I (fun I' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
            (fun h ↦ absurd (Finset.mem_univ I) h),
            Finset.sum_eq_single i (fun i' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
            (fun h ↦ absurd (Finset.mem_univ i) h),
            Pi.single_eq_same, Pi.single_eq_same, mul_comm]
      rwa [hcongr] at h0
    · refine eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ_open (hhs_cont I i j)
        (fun φ hφ hφ_cpt hφ_ts ↦ ?_) x hx t ht
      have hφ_W : tsupport φ ⊆ W :=
        hφ_ts.trans ((prod_mono subset_closure Ioo_subset_Icc_self).trans hsub)
      have hadm : IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T
          0 0 (fun q ↦ Pi.single I (Pi.single i (Pi.single j (φ q)))) := by
        rw [isIbvpAdmissibleVariation_iff]
        refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl,
          fun y hy _ _ I' i' j' ↦ ?_⟩
        by_cases hI : I' = I
        · subst hI; by_cases hi : i' = i
          · subst hi; by_cases hj : j' = j
            · subst hj; simp only [Pi.single_eq_same]
              exact image_eq_zero_of_notMem_tsupport fun hm ↦
                hy.1.2 (mem_interior_iff_mem_nhds.mpr (hΩ_open.mem_nhds (hφ_ts hm).1))
            · simp [Pi.single_eq_of_ne hj]
          · simp [Pi.single_eq_of_ne hi]
        · simp [Pi.single_eq_of_ne hI]
      have h0 := hvar_eq 0 0 (fun q ↦ Pi.single I (Pi.single i (Pi.single j (φ q))))
        (fun _ ↦ contDiff_const) (fun _ ↦ HasCompactSupport.zero) (fun _ ↦ by simp)
        (fun _ _ ↦ contDiff_const) (fun _ _ ↦ HasCompactSupport.zero) (fun _ _ ↦ by simp)
        (fun I' i' j' ↦ by
          by_cases hI : I' = I
          · subst hI; by_cases hi : i' = i
            · subst hi; by_cases hj : j' = j <;> simp [hj, hφ, contDiff_const]
            · simp [Pi.single_eq_of_ne hi, contDiff_const]
          · simp [Pi.single_eq_of_ne hI, contDiff_const])
        (fun I' i' j' ↦ by
          by_cases hI : I' = I
          · subst hI; by_cases hi : i' = i
            · subst hi; by_cases hj : j' = j
              · subst hj; simpa only [Pi.single_eq_same] using hφ_cpt
              · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hj]; exact HasCompactSupport.zero
            · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hi]; exact HasCompactSupport.zero
          · simp only [Pi.single_eq_of_ne hI]; exact HasCompactSupport.zero)
        (fun I' i' j' ↦ by
          by_cases hI : I' = I
          · subst hI; by_cases hi : i' = i
            · subst hi; by_cases hj : j' = j
              · subst hj; simpa only [Pi.single_eq_same] using hφ_W
              · simp [Pi.single_eq_of_ne hj]
            · simp [Pi.single_eq_of_ne hi]
          · simp [Pi.single_eq_of_ne hI]) hadm
      have hb0 : (∫ s in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
          ∑ I' : Fin n, ∑ i' : Fin d, ∑ j' : Fin d,
            Pi.single (M := fun _ ↦ (Fin d → Fin d → ℝ)) I
              (Pi.single i (Pi.single j (φ (y, s)))) I' i' j' *
              (BH (y, s) I' i' - B_bdry (y, s) I' i') * D.outwardNormal y j' ∂D.boundaryMeasure) =
          0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦
          setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
            Finset.sum_eq_zero fun I' _ ↦ Finset.sum_eq_zero fun i' _ ↦
              Finset.sum_eq_zero fun j' _ ↦ by
                by_cases hI : I' = I
                · subst hI; by_cases hi : i' = i
                  · subst hi; by_cases hj : j' = j
                    · subst hj; simp only [Pi.single_eq_same]
                      have hφy : φ (y, s) = 0 :=
                        image_eq_zero_of_notMem_tsupport fun hm ↦
                          hy.1.2 (mem_interior_iff_mem_nhds.mpr (hΩ_open.mem_nhds (hφ_ts hm).1))
                      simp [hφy]
                    · simp [Pi.single_eq_of_ne hj]
                  · simp [Pi.single_eq_of_ne hi]
                · simp [Pi.single_eq_of_ne hI]
      simp only [hb0, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        MeasureTheory.integral_zero, zero_add, add_zero, sub_zero] at h0
      have hcongr : (∫ p in Ω ×ˢ Ioo 0 T, ∑ I' : Fin n, ∑ i' : Fin d, ∑ j' : Fin d,
            Pi.single (M := fun _ ↦ (Fin d → Fin d → ℝ)) I
              (Pi.single i (Pi.single j (φ p))) I' i' j' *
              ibvpHessResidual BH CH p I' i' j') =
          ∫ p in Ω ×ˢ Ioo 0 T, ibvpHessResidual BH CH p I i j * φ p :=
        setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo) fun p _ ↦ by
          rw [Finset.sum_eq_single I (fun I' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
            (fun h ↦ absurd (Finset.mem_univ I) h),
            Finset.sum_eq_single i (fun i' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
            (fun h ↦ absurd (Finset.mem_univ i) h),
            Finset.sum_eq_single j (fun j' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
            (fun h ↦ absurd (Finset.mem_univ j) h),
            Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, mul_comm]
      rwa [hcongr] at h0
  obtain ⟨hev0, hgr0, hhs0⟩ := (isIbvpInteriorSolution_iff _ _ _ _ _ _ _ _ _ _).mp hsol_int
  have hcl_U : closure Ω ⊆ U_open := fun x hx ↦ (hsub (mk_mem_prod hx (left_mem_Icc.mpr hT.le))).1
  have hinit_cond : IsIbvpInitialCondition Ω u_init uH := by
    rw [isIbvpInitialCondition_iff]
    intro x₀ hx₀ I
    have h0J : (0 : ℝ) ∈ J :=
      (hsub (mk_mem_prod (subset_closure hx₀) (left_mem_Icc.mpr hT.le))).2
    obtain ⟨r, hr, hballJ⟩ := Metric.isOpen_iff.mp hJ 0 h0J
    let δ := min (r / 2) (T / 2)
    have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hT)
    have hIoo_J : Ioo (-δ) δ ⊆ J := fun s hs ↦ hballJ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hδ_le : δ ≤ r / 2 := min_le_left _ _
      have hr2 : r / 2 < r := half_lt_self hr
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hT_not : T ∉ Ioo (-δ) δ := fun h ↦ by
      have : δ ≤ T / 2 := min_le_right _ _
      linarith [h.2]
    obtain ⟨η, hη, _, hη0_nhds, hη_cpt, hη_ts⟩ :=
      isCompact_singleton.exists_contDiff_cutoff (isOpen_Ioo : IsOpen (Ioo (-δ) δ))
        (singleton_subset_iff.mpr ⟨neg_lt_zero.mpr hδ, hδ⟩)
    have hη0 : η 0 = 1 := interior_subset (hη0_nhds rfl)
    have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hT_not (hη_ts hm)
    have hdiff_c : ContinuousOn (fun x ↦ uH (x, 0) I - u_init x I) Ω :=
      (((Iff.mp contDiffOn_pi huH1 I).continuousOn.mono hsub).comp
        (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨subset_closure hx, left_mem_Icc.mpr hT.le⟩).sub
        ((Iff.mp continuousOn_pi hu_init I).mono subset_closure)
    refine sub_eq_zero.mp (eq_zero_on_of_integral_contDiff_mul_eq_zero hΩ_open hdiff_c
      (fun ψ hψ hψ_cpt hψ_ts ↦ ?_) x₀ hx₀)
    let φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ ψ q.1 * η q.2
    have hφ : ContDiff ℝ ∞ φ := (hψ.comp contDiff_fst).mul (hη.comp contDiff_snd)
    have hφ_cpt : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact (hψ_cpt.prod hη_cpt) fun q hq ↦ ?_
      rw [Function.mem_support] at hq
      exact ⟨subset_tsupport ψ (left_ne_zero_of_mul hq),
        subset_tsupport η (right_ne_zero_of_mul hq)⟩
    have hφ_ts : tsupport φ ⊆ Ω ×ˢ Ioo (-δ) δ := by
      refine closure_minimal (fun q hq ↦ ?_)
        ((isClosed_tsupport ψ).prod (isClosed_tsupport η)) |>.trans (prod_mono hψ_ts hη_ts)
      rw [Function.mem_support] at hq
      exact ⟨subset_tsupport ψ (left_ne_zero_of_mul hq),
        subset_tsupport η (right_ne_zero_of_mul hq)⟩
    have hφ_W : tsupport φ ⊆ W :=
      hφ_ts.trans (prod_mono (subset_closure.trans hcl_U) hIoo_J)
    have hadm : IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T
        (fun q ↦ Pi.single I (φ q)) 0 0 := by
      rw [isIbvpAdmissibleVariation_iff]
      refine ⟨fun y _ I' ↦ ?_, fun y hy _ _ I' ↦ ?_,
        fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl⟩
      · by_cases hI : I' = I
        · subst hI; simp [φ, hηT]
        · simp [Pi.single_eq_of_ne hI]
      · by_cases hI : I' = I
        · subst hI; simp only [Pi.single_eq_same, φ]
          have hψy : ψ y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hy.1.2 (mem_interior_iff_mem_nhds.mpr (hΩ_open.mem_nhds (hψ_ts hm)))
          simp [hψy]
        · simp [Pi.single_eq_of_ne hI]
    have h0 := hvar_eq (fun q ↦ Pi.single I (φ q)) 0 0
      (fun I' ↦ by by_cases hI : I' = I <;> simp [hI, hφ, contDiff_const])
      (fun I' ↦ by
        by_cases hI : I' = I
        · subst hI; simpa only [Pi.single_eq_same] using hφ_cpt
        · simp only [Pi.single_eq_of_ne hI]; exact HasCompactSupport.zero)
      (fun I' ↦ by
        by_cases hI : I' = I
        · subst hI; simpa only [Pi.single_eq_same] using hφ_W
        · simp [Pi.single_eq_of_ne hI])
      (fun _ _ ↦ contDiff_const) (fun _ _ ↦ HasCompactSupport.zero) (fun _ _ ↦ by simp)
      (fun _ _ _ ↦ contDiff_const) (fun _ _ _ ↦ HasCompactSupport.zero)
      (fun _ _ _ ↦ by simp) hadm
    have hint_ev : (∫ p in Ω ×ˢ Ioo 0 T, ∑ I' : Fin n,
        Pi.single (M := fun _ ↦ ℝ) I (φ p) I' *
          ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I') = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦
        Finset.sum_eq_zero fun I' _ ↦ by
          rw [hev0 p.1 hp.1 p.2 hp.2 I', mul_zero]
    have hb0 : (∫ s in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
        ∑ I' : Fin n, Pi.single (M := fun _ ↦ ℝ) I (φ (y, s)) I' *
          ((∑ k : Fin d,
              ibvpTractionFlux B_const C_const A_nl (uH (y, s)) (BH (y, s)) (CH (y, s)) I' k *
                D.outwardNormal y k) - τ_bar (y, s) I') ∂D.boundaryMeasure) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
          Finset.sum_eq_zero fun I' _ ↦ by
            by_cases hI : I' = I
            · subst hI; simp only [Pi.single_eq_same, φ]
              have hψy : ψ y = 0 :=
                image_eq_zero_of_notMem_tsupport fun hm ↦
                  hy.1.2 (mem_interior_iff_mem_nhds.mpr (hΩ_open.mem_nhds (hψ_ts hm)))
              simp [hψy]
            · simp [Pi.single_eq_of_ne hI]
    simp only [hint_ev, hb0, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      MeasureTheory.integral_zero, add_zero, sub_zero] at h0
    have hcongr : (∫ x in Ω, ∑ I' : Fin n, Pi.single (M := fun _ ↦ ℝ) I (φ (x, 0)) I' *
          (uH (x, 0) I' - u_init x I')) =
        ∫ x in Ω, (uH (x, 0) I - u_init x I) * ψ x :=
      setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by
        rw [Finset.sum_eq_single I (fun I' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
          (fun h ↦ absurd (Finset.mem_univ I) h), Pi.single_eq_same]
        simp only [φ, hη0, mul_one]; ring
    rwa [hcongr] at h0
  rw [isIbvpSolution_iff]
  refine ⟨hsol_int, hinit_cond, ?_⟩
  by_cases hemp : (closure Ω).Nonempty
  swap
  · refine ⟨?_, ?_, ?_⟩
    · rw [isIbvpTractionCondition_iff]; intro y hy
      exact False.elim (hemp ⟨y, frontier_subset_closure hy.1⟩)
    · rw [isIbvpDirichletCondition_iff]; intro y hy
      exact False.elim (hemp ⟨y, frontier_subset_closure hy.1⟩)
    · rw [isIbvpGradCondition_iff]; intro y hy
      exact False.elim (hemp ⟨y, frontier_subset_closure hy.1⟩)
  obtain ⟨x_cl, hx_cl⟩ := hemp
  obtain ⟨χ, hχ, _, hχ_one, hχ_cpt, hχ_ts⟩ :=
    hΩ_bdd.isCompact_closure.exists_contDiff_cutoff hU_open hcl_U
  have hχ_fr : ∀ y ∈ frontier Ω, χ y = 1 := fun y hy ↦
    interior_subset (hχ_one (frontier_subset_closure hy))
  have hIoo_J : Ioo 0 T ⊆ J := fun s hs ↦
    (hsub (mk_mem_prod hx_cl (Ioo_subset_Icc_self hs))).2
  have hfr_sub : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)),
      (frontier Ω ∩ Γ) ×ˢ Ioo 0 T ⊆ W := fun Γ ↦
    (prod_mono (inter_subset_left.trans frontier_subset_closure) Ioo_subset_Icc_self).trans hsub
  have hn_comp_cont : ∀ k : Fin d,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ D.outwardNormal p.1 k)
        (frontier Ω ×ˢ Ioo 0 T) := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hn_cont).comp
      continuousOn_fst fun _ hp ↦ hp.1
  have hmk_φ : ∀ {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ},
      ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (χ q.1 * ψ q.1) * η q.2) ∧
      HasCompactSupport (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (χ q.1 * ψ q.1) * η q.2) ∧
      tsupport (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (χ q.1 * ψ q.1) * η q.2) ⊆ W := by
    intro ψ η hψ hη hη_cpt hη_ts
    refine ⟨((hχ.comp contDiff_fst).mul (hψ.comp contDiff_fst)).mul (hη.comp contDiff_snd), ?_, ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact (hχ_cpt.prod hη_cpt) fun q hq ↦ ?_
      rw [Function.mem_support] at hq
      exact ⟨subset_tsupport χ (left_ne_zero_of_mul (left_ne_zero_of_mul hq)),
        subset_tsupport η (right_ne_zero_of_mul hq)⟩
    · have hts_sub :
          tsupport (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (χ q.1 * ψ q.1) * η q.2) ⊆
            tsupport χ ×ˢ tsupport η := by
        refine closure_minimal (fun q hq ↦ ?_)
          ((isClosed_tsupport χ).prod (isClosed_tsupport η))
        rw [Function.mem_support] at hq
        exact ⟨subset_tsupport χ (left_ne_zero_of_mul (left_ne_zero_of_mul hq)),
          subset_tsupport η (right_ne_zero_of_mul hq)⟩
      exact hts_sub.trans (prod_mono hχ_ts (hη_ts.trans hIoo_J))
  have hτ_cond : IsIbvpTractionCondition B_const C_const A_nl Ω Γ_τ D T τ_bar uH BH CH := by
    rw [isIbvpTractionCondition_iff]
    intro y₀ hy₀ t₀ ht₀ I
    let gτ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦
      (∑ k : Fin d, ibvpTractionFlux B_const C_const A_nl (uH p) (BH p) (CH p) I k *
        D.outwardNormal p.1 k) - τ_bar p I
    have hgτ_cont : ContinuousOn gτ ((frontier Ω ∩ Γ_τ) ×ˢ Ioo 0 T) := by
      have hfl : ContinuousOn (fun p ↦ ∑ k : Fin d,
          ibvpTractionFlux B_const C_const A_nl (uH p) (BH p) (CH p) I k *
            D.outwardNormal p.1 k) ((frontier Ω ∩ Γ_τ) ×ˢ Ioo 0 T) :=
        continuousOn_finset_sum _ fun k _ ↦ by
          have hc1 : ContinuousOn
              (fun p ↦ ibvpTractionFlux B_const C_const A_nl (uH p) (BH p) (CH p) I k) W := by
            simp only [ibvpTractionFlux_apply]
            exact ((hAnl_1 I k).continuousOn.add
                (continuousOn_finset_sum _ fun J' _ ↦
                  continuousOn_const.mul (Iff.mp contDiffOn_pi huH1 J').continuousOn)).add
              (continuousOn_finset_sum _ fun J' _ ↦ continuousOn_finset_sum _ fun i _ ↦
                continuousOn_const.mul
                  (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH1 J') i).continuousOn)
          exact (hc1.mono (hfr_sub Γ_τ)).mul
            ((hn_comp_cont k).mono (prod_mono inter_subset_left Subset.rfl))
      exact hfl.sub ((Iff.mp continuousOn_pi hτ_bar I).mono
        (prod_mono inter_subset_left Ioo_subset_Icc_self))
    have hgτ0 : gτ (y₀, t₀) = 0 :=
      eq_zero_on_frontier_prod_of_integral_mul_eq_zero hD hsupp hΓ_τ hgτ_cont
        (fun ψ η hψ _ hψ_ts hη hη_cpt hη_ts ↦ ?_) y₀ hy₀ t₀ ht₀
    · exact sub_eq_zero.mp hgτ0
    let φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ (χ q.1 * ψ q.1) * η q.2
    obtain ⟨hφ, hφ_cpt, hφ_W⟩ := hmk_φ hψ hη hη_cpt hη_ts
    have hadm : IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T
        (fun q ↦ Pi.single I (φ q)) 0 0 := by
      rw [isIbvpAdmissibleVariation_iff]
      refine ⟨fun y _ I' ↦ ?_, fun y hy _ _ I' ↦ ?_,
        fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl⟩
      · by_cases hI : I' = I
        · subst hI; simp only [Pi.single_eq_same, φ]
          have hηT : η T = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl T (hη_ts hm).2
          simp [hηT]
        · simp [Pi.single_eq_of_ne hI]
      · by_cases hI : I' = I
        · subst hI; simp only [Pi.single_eq_same, φ]
          have hψy : ψ y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy.2 (hψ_ts hm)
          simp [hψy]
        · simp [Pi.single_eq_of_ne hI]
    have h0 := hvar_eq (fun q ↦ Pi.single I (φ q)) 0 0
      (fun I' ↦ by
        by_cases hI : I' = I
        · subst hI; simpa only [Pi.single_eq_same] using hφ
        · simp [Pi.single_eq_of_ne hI, contDiff_const])
      (fun I' ↦ by
        by_cases hI : I' = I
        · subst hI; simpa only [Pi.single_eq_same] using hφ_cpt
        · simp only [Pi.single_eq_of_ne hI]; exact HasCompactSupport.zero)
      (fun I' ↦ by
        by_cases hI : I' = I
        · subst hI; simpa only [Pi.single_eq_same] using hφ_W
        · simp [Pi.single_eq_of_ne hI])
      (fun _ _ ↦ contDiff_const) (fun _ _ ↦ HasCompactSupport.zero) (fun _ _ ↦ by simp)
      (fun _ _ _ ↦ contDiff_const) (fun _ _ _ ↦ HasCompactSupport.zero)
      (fun _ _ _ ↦ by simp) hadm
    have hi0 : (∫ x in Ω, ∑ I' : Fin n, Pi.single (M := fun _ ↦ ℝ) I (φ (x, 0)) I' *
        (uH (x, 0) I' - u_init x I')) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦
        Finset.sum_eq_zero fun I' _ ↦ by
          by_cases hI : I' = I
          · subst hI; simp only [Pi.single_eq_same, φ]
            have hη0 : η 0 = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hη_ts hm).1
            simp [hη0]
          · simp [Pi.single_eq_of_ne hI]
    have hint_ev : (∫ p in Ω ×ˢ Ioo 0 T, ∑ I' : Fin n,
        Pi.single (M := fun _ ↦ ℝ) I (φ p) I' *
          ibvpEvolutionResidual A_const B_const C_const f_nl A_nl uH BH CH p I') = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦
        Finset.sum_eq_zero fun I' _ ↦ by
          rw [hev0 p.1 hp.1 p.2 hp.2 I', mul_zero]
    simp only [hi0, hint_ev, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      MeasureTheory.integral_zero, zero_add, add_zero, sub_zero] at h0
    have hcongr : (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_τ,
          ∑ I' : Fin n, Pi.single (M := fun _ ↦ ℝ) I (φ (y, t)) I' *
            ((∑ k : Fin d,
                ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I' k *
                  D.outwardNormal y k) - τ_bar (y, t) I') ∂D.boundaryMeasure) =
        ∫ t in Ioo 0 T, ∫ y in frontier Ω, gτ (y, t) * (ψ y * η t) ∂D.boundaryMeasure := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      have hsub_eq : (∫ y in frontier Ω ∩ Γ_τ,
            ∑ I' : Fin n, Pi.single (M := fun _ ↦ ℝ) I (φ (y, t)) I' *
              ((∑ k : Fin d,
                  ibvpTractionFlux B_const C_const A_nl (uH (y, t)) (BH (y, t)) (CH (y, t)) I' k *
                    D.outwardNormal y k) - τ_bar (y, t) I') ∂D.boundaryMeasure) =
          ∫ y in frontier Ω ∩ Γ_τ, gτ (y, t) * (ψ y * η t) ∂D.boundaryMeasure :=
        setIntegral_congr_fun (isClosed_frontier.measurableSet.inter hΓ_τ.measurableSet)
          fun y hy ↦ by
            rw [Finset.sum_eq_single I (fun I' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
              (fun h ↦ absurd (Finset.mem_univ I) h), Pi.single_eq_same]
            simp only [φ, hχ_fr y hy.1, one_mul, gτ]; ring
      rw [hsub_eq, Set.inter_comm (frontier Ω) Γ_τ, ← Measure.restrict_restrict hΓ_τ.measurableSet,
        ← integral_indicator hΓ_τ.measurableSet]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
      by_cases hyΓ : y ∈ Γ_τ
      · rw [indicator_of_mem hyΓ]
      · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hyΓ (hψ_ts hm)
        simp [indicator_of_notMem hyΓ, hψy]
    rwa [hcongr] at h0
  have hu_cond : IsIbvpDirichletCondition Ω Γ_u T u_bdry uH := by
    rw [isIbvpDirichletCondition_iff]
    intro y₀ hy₀ t₀ ht₀ I
    let gu : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ uH p I - u_bdry p I
    have hgu_cont : ContinuousOn gu ((frontier Ω ∩ Γ_u) ×ˢ Ioo 0 T) :=
      ((Iff.mp contDiffOn_pi huH1 I).continuousOn.mono (hfr_sub Γ_u)).sub
        ((Iff.mp continuousOn_pi hu_bdry I).mono
          (prod_mono inter_subset_left Ioo_subset_Icc_self))
    have hgu0 : gu (y₀, t₀) = 0 :=
      eq_zero_of_forall_mul_outwardNormal_eq_zero hD hy₀.1 fun i ↦
        eq_zero_on_frontier_prod_of_integral_mul_eq_zero hD hsupp hΓ_u
          (hgu_cont.mul ((hn_comp_cont i).mono (prod_mono inter_subset_left Subset.rfl)))
          (fun ψ η hψ _ hψ_ts hη hη_cpt hη_ts ↦ ?_) y₀ hy₀ t₀ ht₀
    · exact sub_eq_zero.mp hgu0
    let φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ (χ q.1 * ψ q.1) * η q.2
    obtain ⟨hφ, hφ_cpt, hφ_W⟩ := hmk_φ hψ hη hη_cpt hη_ts
    have hadm : IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T
        0 (fun q ↦ Pi.single I (Pi.single i (φ q))) 0 := by
      rw [isIbvpAdmissibleVariation_iff]
      refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun y hy _ _ I' i' ↦ ?_,
        fun _ _ _ _ _ _ _ ↦ rfl⟩
      by_cases hI : I' = I
      · subst hI; by_cases hi : i' = i
        · subst hi; simp only [Pi.single_eq_same, φ]
          have hψy : ψ y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy.2 (hψ_ts hm)
          simp [hψy]
        · simp [Pi.single_eq_of_ne hi]
      · simp [Pi.single_eq_of_ne hI]
    have h0 := hvar_eq 0 (fun q ↦ Pi.single I (Pi.single i (φ q))) 0
      (fun _ ↦ contDiff_const) (fun _ ↦ HasCompactSupport.zero) (fun _ ↦ by simp)
      (fun I' i' ↦ by
        by_cases hI : I' = I
        · subst hI; by_cases hi : i' = i
          · subst hi; simpa only [Pi.single_eq_same] using hφ
          · simp [Pi.single_eq_of_ne hi, contDiff_const]
        · simp [Pi.single_eq_of_ne hI, contDiff_const])
      (fun I' i' ↦ by
        by_cases hI : I' = I
        · subst hI; by_cases hi : i' = i
          · subst hi; simpa only [Pi.single_eq_same] using hφ_cpt
          · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hi]; exact HasCompactSupport.zero
        · simp only [Pi.single_eq_of_ne hI]; exact HasCompactSupport.zero)
      (fun I' i' ↦ by
        by_cases hI : I' = I
        · subst hI; by_cases hi : i' = i
          · subst hi; simpa only [Pi.single_eq_same] using hφ_W
          · simp [Pi.single_eq_of_ne hi]
        · simp [Pi.single_eq_of_ne hI])
      (fun _ _ _ ↦ contDiff_const) (fun _ _ _ ↦ HasCompactSupport.zero)
      (fun _ _ _ ↦ by simp) hadm
    have hint_gr : (∫ p in Ω ×ˢ Ioo 0 T, ∑ I' : Fin n, ∑ i' : Fin d,
        Pi.single (M := fun _ ↦ (Fin d → ℝ)) I (Pi.single i (φ p)) I' i' *
          ibvpGradResidual uH BH p I' i') = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦
        Finset.sum_eq_zero fun I' _ ↦ Finset.sum_eq_zero fun i' _ ↦ by
          rw [hgr0 p.1 hp.1 p.2 hp.2 I' i', mul_zero]
    simp only [hint_gr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      MeasureTheory.integral_zero, add_zero, sub_zero, zero_sub, neg_eq_zero] at h0
    have hcongr : (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_u,
          ∑ I' : Fin n, ∑ i' : Fin d,
            Pi.single (M := fun _ ↦ (Fin d → ℝ)) I (Pi.single i (φ (y, t))) I' i' *
              (uH (y, t) I' - u_bdry (y, t) I') * D.outwardNormal y i' ∂D.boundaryMeasure) =
        ∫ t in Ioo 0 T, ∫ y in frontier Ω,
          (gu (y, t) * D.outwardNormal y i) * (ψ y * η t) ∂D.boundaryMeasure := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      have hsub_eq : (∫ y in frontier Ω ∩ Γ_u,
            ∑ I' : Fin n, ∑ i' : Fin d,
              Pi.single (M := fun _ ↦ (Fin d → ℝ)) I (Pi.single i (φ (y, t))) I' i' *
                (uH (y, t) I' - u_bdry (y, t) I') * D.outwardNormal y i' ∂D.boundaryMeasure) =
          ∫ y in frontier Ω ∩ Γ_u,
            (gu (y, t) * D.outwardNormal y i) * (ψ y * η t) ∂D.boundaryMeasure :=
        setIntegral_congr_fun (isClosed_frontier.measurableSet.inter hΓ_u.measurableSet)
          fun y hy ↦ by
            rw [Finset.sum_eq_single I (fun I' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
              (fun h ↦ absurd (Finset.mem_univ I) h),
              Finset.sum_eq_single i (fun i' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
              (fun h ↦ absurd (Finset.mem_univ i) h),
              Pi.single_eq_same, Pi.single_eq_same]
            simp only [φ, hχ_fr y hy.1, one_mul, gu]; ring
      rw [hsub_eq, Set.inter_comm (frontier Ω) Γ_u, ← Measure.restrict_restrict hΓ_u.measurableSet,
        ← integral_indicator hΓ_u.measurableSet]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
      by_cases hyΓ : y ∈ Γ_u
      · rw [indicator_of_mem hyΓ]
      · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hyΓ (hψ_ts hm)
        simp [indicator_of_notMem hyΓ, hψy]
    simp only [Pi.mul_apply]
    rwa [hcongr] at h0
  have hB_cond : IsIbvpGradCondition Ω Γ_grad T B_bdry BH := by
    rw [isIbvpGradCondition_iff]
    intro y₀ hy₀ t₀ ht₀ I i
    let gB : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ BH p I i - B_bdry p I i
    have hgB_cont : ContinuousOn gB ((frontier Ω ∩ Γ_grad) ×ˢ Ioo 0 T) :=
      ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hBH1 I) i).continuousOn.mono
        (hfr_sub Γ_grad)).sub
        ((Iff.mp continuousOn_pi (Iff.mp continuousOn_pi hB_bdry I) i).mono
          (prod_mono inter_subset_left Ioo_subset_Icc_self))
    have hgB0 : gB (y₀, t₀) = 0 :=
      eq_zero_of_forall_mul_outwardNormal_eq_zero hD hy₀.1 fun j ↦
        eq_zero_on_frontier_prod_of_integral_mul_eq_zero hD hsupp hΓ_grad
          (hgB_cont.mul ((hn_comp_cont j).mono (prod_mono inter_subset_left Subset.rfl)))
          (fun ψ η hψ _ hψ_ts hη hη_cpt hη_ts ↦ ?_) y₀ hy₀ t₀ ht₀
    · exact sub_eq_zero.mp hgB0
    let φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ (χ q.1 * ψ q.1) * η q.2
    obtain ⟨hφ, hφ_cpt, hφ_W⟩ := hmk_φ hψ hη hη_cpt hη_ts
    have hadm : IsIbvpAdmissibleVariation Ω Γ_τ Γ_u Γ_grad T
        0 0 (fun q ↦ Pi.single I (Pi.single i (Pi.single j (φ q)))) := by
      rw [isIbvpAdmissibleVariation_iff]
      refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl,
        fun y hy _ _ I' i' j' ↦ ?_⟩
      by_cases hI : I' = I
      · subst hI; by_cases hi : i' = i
        · subst hi; by_cases hj : j' = j
          · subst hj; simp only [Pi.single_eq_same, φ]
            have hψy : ψ y = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hy.2 (hψ_ts hm)
            simp [hψy]
          · simp [Pi.single_eq_of_ne hj]
        · simp [Pi.single_eq_of_ne hi]
      · simp [Pi.single_eq_of_ne hI]
    have h0 := hvar_eq 0 0 (fun q ↦ Pi.single I (Pi.single i (Pi.single j (φ q))))
      (fun _ ↦ contDiff_const) (fun _ ↦ HasCompactSupport.zero) (fun _ ↦ by simp)
      (fun _ _ ↦ contDiff_const) (fun _ _ ↦ HasCompactSupport.zero) (fun _ _ ↦ by simp)
      (fun I' i' j' ↦ by
        by_cases hI : I' = I
        · subst hI; by_cases hi : i' = i
          · subst hi; by_cases hj : j' = j
            · subst hj; simpa only [Pi.single_eq_same] using hφ
            · simp [Pi.single_eq_of_ne hj, contDiff_const]
          · simp [Pi.single_eq_of_ne hi, contDiff_const]
        · simp [Pi.single_eq_of_ne hI, contDiff_const])
      (fun I' i' j' ↦ by
        by_cases hI : I' = I
        · subst hI; by_cases hi : i' = i
          · subst hi; by_cases hj : j' = j
            · subst hj; simpa only [Pi.single_eq_same] using hφ_cpt
            · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hj]; exact HasCompactSupport.zero
          · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hi]; exact HasCompactSupport.zero
        · simp only [Pi.single_eq_of_ne hI]; exact HasCompactSupport.zero)
      (fun I' i' j' ↦ by
        by_cases hI : I' = I
        · subst hI; by_cases hi : i' = i
          · subst hi; by_cases hj : j' = j
            · subst hj; simpa only [Pi.single_eq_same] using hφ_W
            · simp [Pi.single_eq_of_ne hj]
          · simp [Pi.single_eq_of_ne hi]
        · simp [Pi.single_eq_of_ne hI]) hadm
    have hint_hs : (∫ p in Ω ×ˢ Ioo 0 T, ∑ I' : Fin n, ∑ i' : Fin d, ∑ j' : Fin d,
        Pi.single (M := fun _ ↦ (Fin d → Fin d → ℝ)) I
          (Pi.single i (Pi.single j (φ p))) I' i' j' *
          ibvpHessResidual BH CH p I' i' j') = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦
        Finset.sum_eq_zero fun I' _ ↦ Finset.sum_eq_zero fun i' _ ↦
          Finset.sum_eq_zero fun j' _ ↦ by
            rw [hhs0 p.1 hp.1 p.2 hp.2 I' i' j', mul_zero]
    simp only [hint_hs, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      MeasureTheory.integral_zero, add_zero, sub_zero, zero_sub, neg_eq_zero] at h0
    have hcongr : (∫ t in Ioo 0 T, ∫ y in frontier Ω ∩ Γ_grad,
          ∑ I' : Fin n, ∑ i' : Fin d, ∑ j' : Fin d,
            Pi.single (M := fun _ ↦ (Fin d → Fin d → ℝ)) I
              (Pi.single i (Pi.single j (φ (y, t)))) I' i' j' *
              (BH (y, t) I' i' - B_bdry (y, t) I' i') * D.outwardNormal y j' ∂D.boundaryMeasure) =
        ∫ t in Ioo 0 T, ∫ y in frontier Ω,
          (gB (y, t) * D.outwardNormal y j) * (ψ y * η t) ∂D.boundaryMeasure := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      have hsub_eq : (∫ y in frontier Ω ∩ Γ_grad,
            ∑ I' : Fin n, ∑ i' : Fin d, ∑ j' : Fin d,
              Pi.single (M := fun _ ↦ (Fin d → Fin d → ℝ)) I
                (Pi.single i (Pi.single j (φ (y, t)))) I' i' j' *
                (BH (y, t) I' i' - B_bdry (y, t) I' i') * D.outwardNormal y j' ∂D.boundaryMeasure) =
          ∫ y in frontier Ω ∩ Γ_grad,
            (gB (y, t) * D.outwardNormal y j) * (ψ y * η t) ∂D.boundaryMeasure :=
        setIntegral_congr_fun (isClosed_frontier.measurableSet.inter hΓ_grad.measurableSet)
          fun y hy ↦ by
            rw [Finset.sum_eq_single I (fun I' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
              (fun h ↦ absurd (Finset.mem_univ I) h),
              Finset.sum_eq_single i (fun i' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
              (fun h ↦ absurd (Finset.mem_univ i) h),
              Finset.sum_eq_single j (fun j' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
              (fun h ↦ absurd (Finset.mem_univ j) h),
              Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
            simp only [φ, hχ_fr y hy.1, one_mul, gB]; ring
      rw [hsub_eq, Set.inter_comm (frontier Ω) Γ_grad,
        ← Measure.restrict_restrict hΓ_grad.measurableSet,
        ← integral_indicator hΓ_grad.measurableSet]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
      by_cases hyΓ : y ∈ Γ_grad
      · rw [indicator_of_mem hyΓ]
      · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hyΓ (hψ_ts hm)
        simp [indicator_of_notMem hyΓ, hψy]
    simp only [Pi.mul_apply]
    rwa [hcongr] at h0
  exact ⟨hτ_cond, hu_cond, hB_cond⟩

/-- Empty gradient-boundary remark (`Dislocations_dual.tex`, Section 5, line 307): when
$\partial\Omega_{\nabla u} = \emptyset$ (`Γ_grad = ∅`), `IsIbvpGradCondition` holds vacuously for
any prescribed boundary field `B_bdry`. -/
theorem isIbvpGradCondition_empty
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (B_bdry B : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ) :
    IsIbvpGradCondition Ω ∅ T B_bdry B := by
  rw [isIbvpGradCondition_iff]
  intro y hy
  simp at hy

/-- Empty gradient-boundary variation condition (`Dislocations_dual.tex`, Section 5, line 307):
when $\partial\Omega_{\nabla u} = \emptyset$ (`Γ_grad = ∅`), `IsIbvpAdmissibleVariation` requires
$\delta\rho = 0$ across the entire lateral boundary $\partial\Omega \times (0, T)$ (so no lateral
boundary condition on $B$ is enforced). -/
theorem isIbvpAdmissibleVariation_empty_grad_iff
    (Ω Γ_τ Γ_u : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
    (δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
    (δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ) :
    IsIbvpAdmissibleVariation Ω Γ_τ Γ_u ∅ T δlam δγ δρ ↔
      (∀ y ∈ closure Ω, ∀ I : Fin n, δlam (y, T) I = 0) ∧
      (∀ y ∈ frontier Ω \ Γ_τ, ∀ t ∈ Ioo 0 T, ∀ I : Fin n, δlam (y, t) I = 0) ∧
      (∀ y ∈ frontier Ω \ Γ_u, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i : Fin d), δγ (y, t) I i = 0) ∧
      (∀ y ∈ frontier Ω, ∀ t ∈ Ioo 0 T, ∀ (I : Fin n) (i j : Fin d), δρ (y, t) I i j = 0) := by
  simp [isIbvpAdmissibleVariation_iff]

end IbvpEulerLagrange

end Papers.arxiv_2211_00079

end
