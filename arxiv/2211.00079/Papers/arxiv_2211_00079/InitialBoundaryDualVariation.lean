module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.InitialBoundaryDual

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Dual Variational Principle for Initial-Boundary Value PDE Systems: First Variation & Recovery

This module formalizes the second half of Section 5 (`\label{sec:nonlin_bc}`, lines 307 and
345–388) of Amit Acharya, *A dual variational principle for nonlinear dislocation dynamics*: the
first variation $\delta S$ of the interior dual functional, its spacetime integration-by-parts
expansion collecting interior PDE residuals and initial/boundary terms, the augmented IBVP dual
action $S_{ibvp}[\lambda, \gamma, \rho]$, admissible variations, full
Euler--Lagrange recovery of `IsIbvpSolution`, and the empty $\partial\Omega_{\nabla u}$ remark.

## Main declarations

* **Interior first variation and spacetime IBP**:
  `ibvpInteriorFirstVariation`, `ibvpInteriorFirstVariation_integrand_eq`,
  `hasDerivAt_ibvpInteriorDualAction`, `ibvpInteriorFirstVariation_eq_collected`.
* **IBVP dual action, admissible variations, and Euler--Lagrange recovery**:
  `ibvpDualAction`, `ibvpFirstVariation`, `hasDerivAt_ibvpDualAction`,
  `IsIbvpAdmissibleVariation`, `ibvpFirstVariation_eq_collected_of_admissible`,
  `IsStationaryIbvpDualAction`, `isIbvpSolution_of_stationary_ibvpDualAction`,
  `isIbvpGradCondition_empty`.

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v4`), Section 5
  (`\label{sec:nonlin_bc}`, lines 307, 345–388):
  - First variation $\delta S$ (lines 345–361): `ibvpInteriorFirstVariation`,
    `ibvpInteriorFirstVariation_integrand_eq`, `hasDerivAt_ibvpInteriorDualAction`.
  - Spacetime integration by parts of $\delta S$ (lines 363–374):
    `ibvpInteriorFirstVariation_eq_collected`.
  - Augmented IBVP dual functional $S_{ibvp}[\lambda, \gamma, \rho]$ and admissible variations
    `\label{eq:S_ibvp}` (lines 376–387): `ibvpDualAction`, `ibvpFirstVariation`,
    `hasDerivAt_ibvpDualAction`, `IsIbvpAdmissibleVariation`,
    `ibvpFirstVariation_eq_collected_of_admissible`.
  - Euler--Lagrange recovery of `\label{eq:H-J_ibc}` and `\label{eq:ibc}`:
    `IsStationaryIbvpDualAction`, `isIbvpSolution_of_stationary_ibvpDualAction`.
  - Empty $\partial\Omega_{\nabla u}$ prescription remark (line 307): `isIbvpGradCondition_empty`.

## Formalization Notes

* Display typo note on `Dislocations_dual.tex`
  (`arXiv:2211.00079v4`, Section 5, line 368): the collected boundary integral for $\delta\lambda_I$
  writes $(\mathbb{M}_{jk} \mathfrak{A}_{Ij}(U_H) + u^H_J \mathbb{B}_{IJk} +
  \mathbb{C}_{IJik} B^H_{JI}) n_k$, whereas integration by parts of line 359
  ($\mathfrak{A}_{Ik}(U_H) \partial_k \delta\lambda_I$) and line 358
  ($B^H_{Ii} \mathbb{C}_{JIil} \partial_l \delta\lambda_J$) yields
  $(\mathfrak{A}_{Ik}(U_H) + \mathbb{B}_{IJk} u^H_J + \mathbb{C}_{IJik} B^H_{Ji}) n_k$, matching
  the traction boundary condition `\label{eq:ibc}` (lines 299–300) and canceling the
  $\partial\Omega_\tau$ boundary term in `\label{eq:S_ibvp}` (line 379).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2211_00079

/-! ### Interior First Variation `\delta S` and Envelope Differentiation -/

section InteriorVariation

variable {d n : ℕ}
  (A_const : Fin n → Fin n → ℝ) (B_const : Fin n → Fin n → Fin d → ℝ)
  (C_const : Fin n → Fin n → Fin d → Fin d → ℝ)
  (f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ)
  (A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
    Fin n → Fin d → ℝ)
  (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
  (uH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
  (BH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
  (CH : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ)
  (δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
  (δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
  (δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ)

/-- First variation $\delta S = \int_{\Omega \times (0, T)} (-U_H \cdot \delta P -
F(U_H) \cdot \delta L)\,d^dx\,dt$ of the interior dual functional (lines 347–360 of
`Dislocations_dual.tex`). -/
def ibvpInteriorFirstVariation : ℝ :=
  ∫ p in Ω ×ˢ Ioo 0 T,
    (-ibvpPairingUP (uH p, BH p, CH p) (ibvpDualP A_const B_const C_const δlam δγ δρ p) -
      ibvpPairingLF (ibvpDualL δlam p) (ibvpNonlinearFlux f_nl A_nl (uH p, BH p, CH p)))

@[simp, grind =] theorem ibvpInteriorFirstVariation_apply :
    ibvpInteriorFirstVariation A_const B_const C_const f_nl A_nl Ω T uH BH CH δlam δγ δρ =
      ∫ p in Ω ×ˢ Ioo 0 T,
        (-ibvpPairingUP (uH p, BH p, CH p) (ibvpDualP A_const B_const C_const δlam δγ δρ p) -
          ibvpPairingLF (ibvpDualL δlam p) (ibvpNonlinearFlux f_nl A_nl (uH p, BH p, CH p))) := by
  rfl

/-- Pointwise expansion of the integrand of $\delta S$ matching lines 357–359 of
`Dislocations_dual.tex`. -/
theorem ibvpInteriorFirstVariation_integrand_eq (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    -ibvpPairingUP (uH p, BH p, CH p) (ibvpDualP A_const B_const C_const δlam δγ δρ p) -
      ibvpPairingLF (ibvpDualL δlam p) (ibvpNonlinearFlux f_nl A_nl (uH p, BH p, CH p)) =
      -(∑ I : Fin n, uH p I * (timePartial (fun q ↦ δlam q I) p +
          (∑ i : Fin d, spacePartial i (fun q ↦ δγ q I i) p) +
          (∑ J : Fin n, A_const J I * δlam p J) -
          (∑ J : Fin n, ∑ k : Fin d, B_const J I k * spacePartial k (fun q ↦ δlam q J) p))) -
        (∑ I : Fin n, ∑ i : Fin d, BH p I i * (δγ p I i +
          (∑ j : Fin d, spacePartial j (fun q ↦ δρ q I i j) p) -
          (∑ J : Fin n, ∑ l : Fin d, C_const J I i l * spacePartial l (fun q ↦ δlam q J) p))) -
        (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d, CH p I i j * δρ p I i j) -
        (∑ I : Fin n, f_nl (uH p) (BH p) (CH p) I * δlam p I) +
        (∑ I : Fin n, ∑ k : Fin d,
          A_nl (uH p) (BH p) (CH p) I k * spacePartial k (fun q ↦ δlam q I) p) := by
  have hneg : (∑ I : Fin n, ∑ k : Fin d,
        (-spacePartial k (fun q ↦ δlam q I) p) * A_nl (uH p) (BH p) (CH p) I k) =
      -∑ I : Fin n, ∑ k : Fin d,
        A_nl (uH p) (BH p) (CH p) I k * spacePartial k (fun q ↦ δlam q I) p := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hf : (∑ I : Fin n, δlam p I * f_nl (uH p) (BH p) (CH p) I) =
      ∑ I : Fin n, f_nl (uH p) (BH p) (CH p) I * δlam p I :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [ibvpPairingUP_apply, ibvpDualP_apply, ibvpPairingLF_apply, ibvpDualL_apply,
    ibvpNonlinearFlux_apply, hneg, hf]
  ring

end InteriorVariation

section EnvelopeAndIBP

variable {d n : ℕ}

/-- **Envelope directional derivative of the interior dual action** (lines 345–361 of
`Dislocations_dual.tex`): when `(P, L)` and `UH` are `C¹` on a neighborhood of
$\overline{\Omega} \times [0, T]$ and `IsIbvpStationaryPrimal` holds at $\varepsilon = 0$,
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
S[\lambda + \varepsilon \delta\lambda, \gamma + \varepsilon \delta\gamma,
\rho + \varepsilon \delta\rho] = \delta S$. -/
theorem hasDerivAt_ibvpInteriorDualAction
    {A_const : Fin n → Fin n → ℝ} {B_const : Fin n → Fin n → Fin d → ℝ}
    {C_const : Fin n → Fin n → Fin d → Fin d → ℝ}
    {f_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) → Fin n → ℝ}
    {A_nl : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      Fin n → Fin d → ℝ}
    {H : (Fin n → ℝ) → (Fin n → Fin d → ℝ) → (Fin n → Fin d → Fin d → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {UH : IbvpPrimalSpace d n → IbvpDualMultiplierSpace d n →
      EuclideanSpace ℝ (Fin d) → ℝ → IbvpPrimalSpace d n}
    {Ω U_open : Set (EuclideanSpace ℝ (Fin d))} {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU_open : IsOpen U_open) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {lam δlam : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ}
    {γ δγ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ}
    {ρ δρ : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (U_open ×ˢ J)) (hδlam : ContDiffOn ℝ 1 δlam (U_open ×ˢ J))
    (hγ : ContDiffOn ℝ 1 γ (U_open ×ˢ J)) (hδγ : ContDiffOn ℝ 1 δγ (U_open ×ˢ J))
    (hρ : ContDiffOn ℝ 1 ρ (U_open ×ˢ J)) (hδρ : ContDiffOn ℝ 1 δρ (U_open ×ˢ J))
    (hUH_cd : ContDiff ℝ 1
      (fun q : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦ UH q.1.1 q.1.2 q.2.1 q.2.2))
    (hH_cd : ContDiff ℝ 1
      (fun q : IbvpPrimalSpace d n × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        H q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (hF_cd : ContDiff ℝ 1 (ibvpNonlinearFlux f_nl A_nl))
    (hstat : ∀ p ∈ closure Ω ×ˢ Icc 0 T,
      IsIbvpStationaryPrimal f_nl A_nl H UH
        (ibvpDualP A_const B_const C_const lam γ ρ p) (ibvpDualL lam p) p.1 p.2) :
    HasDerivAt
      (fun ε : ℝ ↦ ibvpInteriorDualAction A_const B_const C_const f_nl A_nl H UH Ω T
        (fun q ↦ lam q + ε • δlam q) (fun q ↦ γ q + ε • δγ q) (fun q ↦ ρ q + ε • δρ q))
      (ibvpInteriorFirstVariation A_const B_const C_const f_nl A_nl Ω T
        (fun q ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).1)
        (fun q ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).2.1)
        (fun q ↦ (UH (ibvpDualP A_const B_const C_const lam γ ρ q) (ibvpDualL lam q) q.1 q.2).2.2)
        δlam δγ δρ) 0 := by
  let W := U_open ×ˢ J
  have hW : IsOpen W := hU_open.prod hJ
  let K := closure Ω ×ˢ Icc 0 T
  let P₀ : EuclideanSpace ℝ (Fin d) × ℝ → IbvpPrimalSpace d n :=
    ibvpDualP A_const B_const C_const lam γ ρ
  let δP : EuclideanSpace ℝ (Fin d) × ℝ → IbvpPrimalSpace d n :=
    ibvpDualP A_const B_const C_const δlam δγ δρ
  let L₀ : EuclideanSpace ℝ (Fin d) × ℝ → IbvpDualMultiplierSpace d n := ibvpDualL lam
  let δL : EuclideanSpace ℝ (Fin d) × ℝ → IbvpDualMultiplierSpace d n := ibvpDualL δlam
  have hsum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) {α : Type} [TopologicalSpace α]
      {S : Set α} {f : ι → α → ℝ}, (∀ i ∈ s, ContinuousOn (f i) S) →
      ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := fun {ι} _ s ↦
    Finset.induction_on s (fun _ ↦ continuousOn_const) fun a s ha ih hf ↦ by
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hcont_PL : ∀ (l : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → ℝ)
      (g : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → ℝ)
      (r : EuclideanSpace ℝ (Fin d) × ℝ → Fin n → Fin d → Fin d → ℝ),
      ContDiffOn ℝ 1 l W → ContDiffOn ℝ 1 g W → ContDiffOn ℝ 1 r W →
      ContinuousOn (fun q ↦ (ibvpDualP A_const B_const C_const l g r q, ibvpDualL l q)) K := by
    intro l g r hl hg hr
    have hlt : ∀ I, ContinuousOn (fun q ↦ timePartial (fun w ↦ l w I) q) K := fun I ↦
      (continuousOn_timePartial hU_open hJ (Iff.mp contDiffOn_pi hl I)).mono hsub
    have hls : ∀ k I, ContinuousOn (fun q ↦ spacePartial k (fun w ↦ l w I) q) K := fun k I ↦
      (continuousOn_spacePartial k hU_open hJ (Iff.mp contDiffOn_pi hl I)).mono hsub
    have hgs : ∀ i I, ContinuousOn (fun q ↦ spacePartial i (fun w ↦ g w I i) q) K := fun i I ↦
      (continuousOn_spacePartial i hU_open hJ
        (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hg I) i)).mono hsub
    have hrs : ∀ j I i, ContinuousOn (fun q ↦ spacePartial j (fun w ↦ r w I i j) q) K :=
      fun j I i ↦ (continuousOn_spacePartial j hU_open hJ
        (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hr I) i) j)).mono hsub
    have hlc : ∀ I, ContinuousOn (fun q ↦ l q I) K := fun I ↦
      ((Iff.mp contDiffOn_pi hl I).continuousOn).mono hsub
    have hgc : ∀ I i, ContinuousOn (fun q ↦ g q I i) K := fun I i ↦
      ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi hg I) i).continuousOn).mono hsub
    have hrc : ∀ I i j, ContinuousOn (fun q ↦ r q I i j) K := fun I i j ↦
      ((Iff.mp contDiffOn_pi (Iff.mp contDiffOn_pi
        (Iff.mp contDiffOn_pi hr I) i) j).continuousOn).mono hsub
    simp only [ibvpDualP_apply, ibvpDualL_apply]
    refine ((continuousOn_pi.2 fun I : Fin n ↦ ?_).prodMk
      ((continuousOn_pi.2 fun I : Fin n ↦ continuousOn_pi.2 fun i : Fin d ↦ ?_).prodMk
        (continuousOn_pi.2 fun I : Fin n ↦ continuousOn_pi.2 fun i : Fin d ↦
          continuousOn_pi.2 fun j : Fin d ↦ hrc I i j))).prodMk
      ((continuousOn_pi.2 fun I : Fin n ↦ hlc I).prodMk
        (continuousOn_pi.2 fun I : Fin n ↦ continuousOn_pi.2 fun k : Fin d ↦ (hls k I).neg))
    · refine (((hlt I).add (hsum Finset.univ fun i _ ↦ hgs i I)).add
        (hsum Finset.univ fun J' _ ↦ continuousOn_const.mul (hlc J'))).sub
        (hsum Finset.univ fun J' _ ↦ hsum Finset.univ fun k _ ↦
          continuousOn_const.mul (hls k J'))
    · refine ((hgc I i).add (hsum Finset.univ fun j _ ↦ hrs j I i)).sub
        (hsum Finset.univ fun J' _ ↦ hsum Finset.univ fun l' _ ↦
          continuousOn_const.mul (hls l' J'))
  let Φ : ℝ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun ε q ↦
    -ibvpLegendreM f_nl A_nl H UH (P₀ q + ε • δP q) (L₀ q + ε • δL q) q.1 q.2
  let Φ' : ℝ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun ε q ↦ (
    let eP := P₀ q + ε • δP q;
    let eL := L₀ q + ε • δL q;
    let Uq := UH eP eL q.1 q.2;
    let DUq := fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
      UH z.1 z.2 q.1 q.2) (eP, eL) (δP q, δL q);
    let DMq := fderiv ℝ (fun U : IbvpPrimalSpace d n ↦
      ibvpPotentialM f_nl A_nl H U eL q.1 q.2) Uq DUq;
    -(ibvpPairingUP DUq eP + ibvpPairingUP Uq (δP q) -
      (DMq - ibvpPairingLF (δL q) (ibvpNonlinearFlux f_nl A_nl Uq))))
  have hPL_ε : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2)) (univ ×ˢ K) := by
    have hsnd : ContinuousOn
        (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ x.2) (univ ×ˢ K) := continuousOn_snd
    have h0 := (hcont_PL lam γ ρ hlam hγ hρ).comp hsnd fun _ hx ↦ hx.2
    have h1 := (hcont_PL δlam δγ δρ hδlam hδγ hδρ).comp hsnd fun _ hx ↦ hx.2
    exact (h0.fst.add (continuousOn_fst.smul h1.fst)).prodMk
      (h0.snd.add (continuousOn_fst.smul h1.snd))
  have hUH_ε : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2) (univ ×ˢ K) :=
    hUH_cd.continuous.comp_continuousOn (hPL_ε.prodMk continuousOn_snd)
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (univ ×ˢ K) := by
    have hM_c : Continuous (fun z : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        ibvpLegendreM f_nl A_nl H UH z.1.1 z.1.2 z.2.1 z.2.2) := by
      rw [← continuousOn_univ]
      simp only [ibvpLegendreM_apply, ibvpPotentialM_apply, ibvpPairingUP_apply,
        ibvpPairingLF_apply, ibvpNonlinearFlux_apply]
      have hU_c : ContinuousOn (fun z : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦ UH z.1.1 z.1.2 z.2.1 z.2.2) univ :=
        hUH_cd.continuous.continuousOn
      have hH_c : ContinuousOn (fun z : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          H (UH z.1.1 z.1.2 z.2.1 z.2.2).1 (UH z.1.1 z.1.2 z.2.1 z.2.2).2.1
            (UH z.1.1 z.1.2 z.2.1 z.2.2).2.2 z.2.1 z.2.2) univ :=
        hH_cd.continuous.continuousOn.comp (hU_c.prodMk continuousOn_snd) fun _ _ ↦ mem_univ _
      have hF_c : ContinuousOn (fun z : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          (f_nl (UH z.1.1 z.1.2 z.2.1 z.2.2).1 (UH z.1.1 z.1.2 z.2.1 z.2.2).2.1
            (UH z.1.1 z.1.2 z.2.1 z.2.2).2.2,
           A_nl (UH z.1.1 z.1.2 z.2.1 z.2.2).1 (UH z.1.1 z.1.2 z.2.1 z.2.2).2.1
            (UH z.1.1 z.1.2 z.2.1 z.2.2).2.2)) univ :=
        (hF_cd.continuous.continuousOn.comp hU_c fun _ _ ↦ mem_univ _).congr fun _ _ ↦ by
          simp only [Function.comp_apply, ibvpNonlinearFlux_apply]
      have hUP_c : ContinuousOn (fun z : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          (∑ I : Fin n, (UH z.1.1 z.1.2 z.2.1 z.2.2).1 I * z.1.1.1 I) +
            (∑ I : Fin n, ∑ i : Fin d, (UH z.1.1 z.1.2 z.2.1 z.2.2).2.1 I i * z.1.1.2.1 I i) +
            (∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
              (UH z.1.1 z.1.2 z.2.1 z.2.2).2.2 I i j * z.1.1.2.2 I i j)) univ :=
        ((hsum Finset.univ fun I _ ↦
            ((continuous_apply I).comp_continuousOn hU_c.fst).mul
              ((continuous_apply I).comp_continuousOn continuousOn_fst.fst.fst)).add
          (hsum Finset.univ fun I _ ↦ hsum Finset.univ fun i _ ↦
            ((continuous_apply i).comp_continuousOn
              ((continuous_apply I).comp_continuousOn hU_c.snd.fst)).mul
              ((continuous_apply i).comp_continuousOn
                ((continuous_apply I).comp_continuousOn continuousOn_fst.fst.snd.fst)))).add
          (hsum Finset.univ fun I _ ↦ hsum Finset.univ fun i _ ↦
            hsum Finset.univ fun j _ ↦
              ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
                ((continuous_apply I).comp_continuousOn hU_c.snd.snd))).mul
                ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
                  ((continuous_apply I).comp_continuousOn continuousOn_fst.fst.snd.snd))))
      have hLF_c : ContinuousOn (fun z : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          (∑ I : Fin n, z.1.2.1 I *
              f_nl (UH z.1.1 z.1.2 z.2.1 z.2.2).1 (UH z.1.1 z.1.2 z.2.1 z.2.2).2.1
                (UH z.1.1 z.1.2 z.2.1 z.2.2).2.2 I) +
            (∑ I : Fin n, ∑ k : Fin d,
              z.1.2.2 I k *
                A_nl (UH z.1.1 z.1.2 z.2.1 z.2.2).1 (UH z.1.1 z.1.2 z.2.1 z.2.2).2.1
                  (UH z.1.1 z.1.2 z.2.1 z.2.2).2.2 I k)) univ :=
        (hsum Finset.univ fun I _ ↦
            ((continuous_apply I).comp_continuousOn continuousOn_fst.snd.fst).mul
              ((continuous_apply I).comp_continuousOn hF_c.fst)).add
          (hsum Finset.univ fun I _ ↦ hsum Finset.univ fun k _ ↦
            ((continuous_apply k).comp_continuousOn
              ((continuous_apply I).comp_continuousOn continuousOn_fst.snd.snd)).mul
              ((continuous_apply k).comp_continuousOn
                ((continuous_apply I).comp_continuousOn hF_c.snd)))
      exact hUP_c.sub (hH_c.sub hLF_c)
    exact (hM_c.comp_continuousOn (hPL_ε.prodMk continuousOn_snd)).neg
  have hΦ'_cont : ContinuousOn (Function.uncurry Φ') (univ ×ˢ K) := by
    have hδP_c : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ δP x.2) (univ ×ˢ K) :=
      ((hcont_PL δlam δγ δρ hδlam hδγ hδρ).comp continuousOn_snd
        fun _ (hx : _ ∈ univ ×ˢ K) ↦ hx.2).fst
    have hδL_c : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ δL x.2) (univ ×ˢ K) :=
      ((hcont_PL δlam δγ δρ hδlam hδγ hδρ).comp continuousOn_snd
        fun _ (hx : _ ∈ univ ×ˢ K) ↦ hx.2).snd
    have hF_ε : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        ibvpNonlinearFlux f_nl A_nl
          (UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2)) (univ ×ˢ K) :=
      hF_cd.continuous.comp_continuousOn hUH_ε
    have hDU_c : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
          UH z.1 z.2 x.2.1 x.2.2)
          (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2) (δP x.2, δL x.2)) (univ ×ˢ K) := by
      let gUH : ((IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
          (EuclideanSpace ℝ (Fin d) × ℝ)) → IbvpPrimalSpace d n :=
        fun z ↦ UH z.1.1 z.1.2 z.2.1 z.2.2
      have hfd_c : Continuous (fderiv ℝ gUH) := hUH_cd.continuous_fderiv one_ne_zero
      have heq : ∀ x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ),
          fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
            UH z.1 z.2 x.2.1 x.2.2)
            (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2) (δP x.2, δL x.2) =
          fderiv ℝ gUH ((P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2), x.2)
            ((δP x.2, δL x.2), 0) := fun x ↦ by
        have hcomp : HasFDerivAt
            (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦ gUH (z, x.2))
            ((fderiv ℝ gUH ((P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2), x.2)).comp
              (ContinuousLinearMap.inl ℝ (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n)
                (EuclideanSpace ℝ (Fin d) × ℝ)))
            (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2) :=
          (hUH_cd.differentiable one_ne_zero _).hasFDerivAt.comp _
            (hasFDerivAt_id _ |>.prodMk (hasFDerivAt_const x.2 _))
        rw [hcomp.fderiv]; rfl
      refine ContinuousOn.congr (f := fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          fderiv ℝ gUH ((P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2), x.2)
            ((δP x.2, δL x.2), 0)) ?_ fun x _ ↦ heq x
      exact (hfd_c.comp_continuousOn (hPL_ε.prodMk continuousOn_snd)).clm_apply
        ((hδP_c.prodMk hδL_c).prodMk continuousOn_const)
    have hDM_c : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        fderiv ℝ (fun U : IbvpPrimalSpace d n ↦
          ibvpPotentialM f_nl A_nl H U (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2)
          (UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2)
          (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
            UH z.1 z.2 x.2.1 x.2.2)
            (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2) (δP x.2, δL x.2))) (univ ×ˢ K) := by
      let gH : IbvpPrimalSpace d n × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
        fun z ↦ H z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2
      have hfdH_c : Continuous (fderiv ℝ gH) := hH_cd.continuous_fderiv one_ne_zero
      have hfdF_c : Continuous (fderiv ℝ (ibvpNonlinearFlux f_nl A_nl)) :=
        hF_cd.continuous_fderiv one_ne_zero
      have heq : ∀ x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ),
          let Uq := UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2
          let DUq := fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
            UH z.1 z.2 x.2.1 x.2.2)
            (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2) (δP x.2, δL x.2)
          fderiv ℝ (fun U : IbvpPrimalSpace d n ↦
            ibvpPotentialM f_nl A_nl H U (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2) Uq DUq =
          fderiv ℝ gH (Uq, x.2) (DUq, 0) -
            ibvpPairingLF (L₀ x.2 + x.1 • δL x.2)
              (fderiv ℝ (ibvpNonlinearFlux f_nl A_nl) Uq DUq) := fun x ↦ by
        dsimp only
        set Uq := UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2
        set eL := L₀ x.2 + x.1 • δL x.2
        have h1 : HasFDerivAt (fun U : IbvpPrimalSpace d n ↦ gH (U, x.2))
            ((fderiv ℝ gH (Uq, x.2)).comp
              (ContinuousLinearMap.inl ℝ (IbvpPrimalSpace d n)
                (EuclideanSpace ℝ (Fin d) × ℝ))) Uq :=
          (hH_cd.differentiable one_ne_zero _).hasFDerivAt.comp _
            (hasFDerivAt_id _ |>.prodMk (hasFDerivAt_const x.2 _))
        have h2 : HasFDerivAt
            (fun U : IbvpPrimalSpace d n ↦ ibvpPairingLF eL (ibvpNonlinearFlux f_nl A_nl U))
            ((ibvpPairingLFLeftCLM eL).comp (fderiv ℝ (ibvpNonlinearFlux f_nl A_nl) Uq)) Uq :=
          ((ibvpPairingLFLeftCLM eL).hasFDerivAt.comp Uq
            (hF_cd.differentiable one_ne_zero Uq).hasFDerivAt).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ by
              simp only [Function.comp_apply, ibvpPairingLFLeftCLM_apply])
        have hsub_fd : HasFDerivAt
            (fun U : IbvpPrimalSpace d n ↦ ibvpPotentialM f_nl A_nl H U eL x.2.1 x.2.2)
            (((fderiv ℝ gH (Uq, x.2)).comp
              (ContinuousLinearMap.inl ℝ (IbvpPrimalSpace d n)
                (EuclideanSpace ℝ (Fin d) × ℝ))) -
              ((ibvpPairingLFLeftCLM eL).comp
                (fderiv ℝ (ibvpNonlinearFlux f_nl A_nl) Uq))) Uq :=
          (h1.sub h2).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ by
              simp only [ibvpPotentialM_apply]; rfl)
        rw [hsub_fd.fderiv]
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ibvpPairingLFLeftCLM_apply]
      refine ContinuousOn.congr (f := fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          fderiv ℝ gH (UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2, x.2)
            (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
              UH z.1 z.2 x.2.1 x.2.2)
              (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2) (δP x.2, δL x.2), 0) -
          ibvpPairingLF (L₀ x.2 + x.1 • δL x.2)
            (fderiv ℝ (ibvpNonlinearFlux f_nl A_nl)
              (UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2)
              (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
                UH z.1 z.2 x.2.1 x.2.2)
                (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2) (δP x.2, δL x.2))))
        ?_ fun x _ ↦ heq x
      have hterm1 : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          fderiv ℝ gH (UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2, x.2)
            (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
              UH z.1 z.2 x.2.1 x.2.2)
              (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2) (δP x.2, δL x.2), 0))
          (univ ×ˢ K) :=
        (hfdH_c.comp_continuousOn (hUH_ε.prodMk continuousOn_snd)).clm_apply
          (hDU_c.prodMk continuousOn_const)
      have hdF_app : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          fderiv ℝ (ibvpNonlinearFlux f_nl A_nl)
            (UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2)
            (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
              UH z.1 z.2 x.2.1 x.2.2)
              (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2) (δP x.2, δL x.2))) (univ ×ˢ K) :=
        (hfdF_c.comp_continuousOn hUH_ε).clm_apply hDU_c
      have hterm2 : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          ibvpPairingLF (L₀ x.2 + x.1 • δL x.2)
            (fderiv ℝ (ibvpNonlinearFlux f_nl A_nl)
              (UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2)
              (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
                UH z.1 z.2 x.2.1 x.2.2)
                (P₀ x.2 + x.1 • δP x.2, L₀ x.2 + x.1 • δL x.2) (δP x.2, δL x.2))))
          (univ ×ˢ K) := by
        simp only [ibvpPairingLF_apply]
        refine (hsum Finset.univ fun I _ ↦
            ((continuous_apply I).comp continuous_fst |>.comp_continuousOn hPL_ε.snd).mul
              ((continuous_apply I).comp continuous_fst |>.comp_continuousOn hdF_app)).add
          (hsum Finset.univ fun I _ ↦ hsum Finset.univ fun k _ ↦
            ((continuous_apply k).comp ((continuous_apply I).comp continuous_snd)
              |>.comp_continuousOn hPL_ε.snd).mul
              ((continuous_apply k).comp ((continuous_apply I).comp continuous_snd)
                |>.comp_continuousOn hdF_app))
      exact hterm1.sub hterm2
    have hUP_cont : ∀ {A B : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) → IbvpPrimalSpace d n},
        ContinuousOn A (univ ×ˢ K) → ContinuousOn B (univ ×ˢ K) →
        ContinuousOn (fun x ↦ ibvpPairingUP (A x) (B x)) (univ ×ˢ K) := by
      intro A B hA hB
      simp only [ibvpPairingUP_apply]
      refine ((hsum Finset.univ fun I _ ↦
          ((continuous_apply I).comp continuous_fst |>.comp_continuousOn hA).mul
            ((continuous_apply I).comp continuous_fst |>.comp_continuousOn hB)).add
        (hsum Finset.univ fun I _ ↦ hsum Finset.univ fun i _ ↦
          ((continuous_apply i).comp ((continuous_apply I).comp
            (continuous_fst.comp continuous_snd)) |>.comp_continuousOn hA).mul
            ((continuous_apply i).comp ((continuous_apply I).comp
              (continuous_fst.comp continuous_snd)) |>.comp_continuousOn hB))).add
        (hsum Finset.univ fun I _ ↦ hsum Finset.univ fun i _ ↦
          hsum Finset.univ fun j _ ↦
            ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
              ((continuous_apply I).comp_continuousOn hA.snd.snd))).mul
              ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
                ((continuous_apply I).comp_continuousOn hB.snd.snd))))
    have hLF_cont : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        ibvpPairingLF (δL x.2) (ibvpNonlinearFlux f_nl A_nl
          (UH (P₀ x.2 + x.1 • δP x.2) (L₀ x.2 + x.1 • δL x.2) x.2.1 x.2.2))) (univ ×ˢ K) := by
      simp only [ibvpPairingLF_apply]
      refine (hsum Finset.univ fun I _ ↦
          ((continuous_apply I).comp continuous_fst |>.comp_continuousOn hδL_c).mul
            ((continuous_apply I).comp continuous_fst |>.comp_continuousOn hF_ε)).add
        (hsum Finset.univ fun I _ ↦ hsum Finset.univ fun k _ ↦
          ((continuous_apply k).comp ((continuous_apply I).comp continuous_snd)
            |>.comp_continuousOn hδL_c).mul
            ((continuous_apply k).comp ((continuous_apply I).comp continuous_snd)
              |>.comp_continuousOn hF_ε))
    exact (((hUP_cont hDU_c hPL_ε.fst).add (hUP_cont hUH_ε hδP_c)).sub (hDM_c.sub hLF_cont)).neg
  have hderiv_pt : ∀ q ∈ K, ∀ ε ∈ (univ : Set ℝ), HasDerivAt (fun s ↦ Φ s q) (Φ' ε q) ε := by
    intro q _ ε _
    let eP := P₀ q + ε • δP q
    let eL := L₀ q + ε • δL q
    have hline : HasDerivAt (fun s : ℝ ↦ (P₀ q + s • δP q, L₀ q + s • δL q)) (δP q, δL q) ε := by
      have h1 : HasDerivAt (fun s : ℝ ↦ P₀ q + s • δP q) (δP q) ε := by
        simpa using (hasDerivAt_const ε (P₀ q)).fun_add ((hasDerivAt_id ε).smul_const (δP q))
      have h2 : HasDerivAt (fun s : ℝ ↦ L₀ q + s • δL q) (δL q) ε := by
        simpa using (hasDerivAt_const ε (L₀ q)).fun_add ((hasDerivAt_id ε).smul_const (δL q))
      exact h1.prodMk h2
    have hUH_d : DifferentiableAt ℝ
        (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦ UH z.1 z.2 q.1 q.2)
        (eP, eL) := by
      have h1 : DifferentiableAt ℝ
          (fun z : (IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n) ×
            (EuclideanSpace ℝ (Fin d) × ℝ) ↦ UH z.1.1 z.1.2 z.2.1 z.2.2) ((eP, eL), q) :=
        hUH_cd.differentiable one_ne_zero ((eP, eL), q)
      have h2 : DifferentiableAt ℝ
          (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦ (z, q)) (eP, eL) :=
        differentiableAt_id.prodMk (differentiableAt_const q)
      exact h1.comp (eP, eL) h2
    have hUH_s : HasDerivAt
        (fun s : ℝ ↦ UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2)
        (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
          UH z.1 z.2 q.1 q.2) (eP, eL) (δP q, δL q)) ε :=
      (hUH_d.hasFDerivAt.comp_hasDerivAt ε hline :
        HasDerivAt ((fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
          UH z.1 z.2 q.1 q.2) ∘ fun s : ℝ ↦ (P₀ q + s • δP q, L₀ q + s • δL q)) _ ε)
    have hUP_s : HasDerivAt
        (fun s : ℝ ↦ ibvpPairingUP (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2)
          (P₀ q + s • δP q))
        (ibvpPairingUP (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
            UH z.1 z.2 q.1 q.2) (eP, eL) (δP q, δL q)) eP +
          ibvpPairingUP (UH eP eL q.1 q.2) (δP q)) ε := by
      have hP_s : HasDerivAt (fun s : ℝ ↦ P₀ q + s • δP q) (δP q) ε := by
        simpa using (hasDerivAt_const ε (P₀ q)).fun_add ((hasDerivAt_id ε).smul_const (δP q))
      simp only [ibvpPairingUP_apply]
      let pU1 : IbvpPrimalSpace d n →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.fst ℝ _ _
      let pU21 : IbvpPrimalSpace d n →L[ℝ] (Fin n → Fin d → ℝ) :=
        (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
      let pU22 : IbvpPrimalSpace d n →L[ℝ] (Fin n → Fin d → Fin d → ℝ) :=
        (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
      have h1 : HasDerivAt (fun s ↦ ∑ I : Fin n,
          (P₀ q + s • δP q).1 I * (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2).1 I) _ ε :=
        HasFDerivAt.hasDerivAt (HasFDerivAt.fun_sum fun I _ ↦
          (((ContinuousLinearMap.proj I).comp pU1).hasFDerivAt.comp ε hP_s.hasFDerivAt).fun_mul
            (((ContinuousLinearMap.proj I).comp pU1).hasFDerivAt.comp ε hUH_s.hasFDerivAt))
      have h2 : HasDerivAt (fun s ↦ ∑ I : Fin n, ∑ i : Fin d,
          (P₀ q + s • δP q).2.1 I i *
            (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2).2.1 I i) _ ε :=
        HasFDerivAt.hasDerivAt (HasFDerivAt.fun_sum fun I _ ↦ HasFDerivAt.fun_sum fun i _ ↦
          ((((ContinuousLinearMap.proj i).comp
              ((ContinuousLinearMap.proj I).comp pU21)).hasFDerivAt).comp
              ε hP_s.hasFDerivAt).fun_mul
            ((((ContinuousLinearMap.proj i).comp
                ((ContinuousLinearMap.proj I).comp pU21)).hasFDerivAt).comp
              ε hUH_s.hasFDerivAt))
      have h3 : HasDerivAt (fun s ↦ ∑ I : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          (P₀ q + s • δP q).2.2 I i j *
            (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2).2.2 I i j) _ ε :=
        HasFDerivAt.hasDerivAt (HasFDerivAt.fun_sum fun I _ ↦
          HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
            (((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
                ((ContinuousLinearMap.proj I).comp pU22))).hasFDerivAt.comp
              ε hP_s.hasFDerivAt).fun_mul
              (((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
                ((ContinuousLinearMap.proj I).comp pU22))).hasFDerivAt.comp
                ε hUH_s.hasFDerivAt))
      refine (((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          simp_rw [mul_comm _ ((UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2).1 _),
            mul_comm _ ((UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2).2.1 _ _),
            mul_comm _ ((UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2).2.2 _ _ _)])).congr_deriv
        ?_
      simp only [eP, eL, pU1, pU21, pU22, add_apply, sum_apply, smul_apply, Function.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_smul, Finset.sum_add_distrib]
      simp_rw [mul_comm ((P₀ q + ε • δP q).1 _) _,
        mul_comm ((P₀ q + ε • δP q).2.1 _ _) _,
        mul_comm ((P₀ q + ε • δP q).2.2 _ _ _) _]
      ring
    have hM_s : HasDerivAt
        (fun s : ℝ ↦ ibvpPotentialM f_nl A_nl H
          (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2) (L₀ q + s • δL q) q.1 q.2)
        (fderiv ℝ (fun U : IbvpPrimalSpace d n ↦
            ibvpPotentialM f_nl A_nl H U eL q.1 q.2) (UH eP eL q.1 q.2)
            (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
              UH z.1 z.2 q.1 q.2) (eP, eL) (δP q, δL q)) -
          ibvpPairingLF (δL q) (ibvpNonlinearFlux f_nl A_nl (UH eP eL q.1 q.2))) ε := by
      have hH_d : DifferentiableAt ℝ
          (fun U : IbvpPrimalSpace d n ↦ H U.1 U.2.1 U.2.2 q.1 q.2) (UH eP eL q.1 q.2) := by
        have h1 : DifferentiableAt ℝ
            (fun z : IbvpPrimalSpace d n × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
              H z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) (UH eP eL q.1 q.2, q) :=
          hH_cd.differentiable one_ne_zero (UH eP eL q.1 q.2, q)
        have h2 : DifferentiableAt ℝ
            (fun U : IbvpPrimalSpace d n ↦ (U, q)) (UH eP eL q.1 q.2) :=
          differentiableAt_id.prodMk (differentiableAt_const q)
        exact h1.comp (UH eP eL q.1 q.2) h2
      have hH_s : HasDerivAt
          (fun s : ℝ ↦ H (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2).1
            (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2).2.1
            (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2).2.2 q.1 q.2)
          (fderiv ℝ (fun U : IbvpPrimalSpace d n ↦ H U.1 U.2.1 U.2.2 q.1 q.2)
            (UH eP eL q.1 q.2) (fderiv ℝ
              (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
                UH z.1 z.2 q.1 q.2) (eP, eL) (δP q, δL q))) ε :=
        (hH_d.hasFDerivAt.comp_hasDerivAt ε hUH_s :
          HasDerivAt ((fun U : IbvpPrimalSpace d n ↦ H U.1 U.2.1 U.2.2 q.1 q.2) ∘
            fun s : ℝ ↦ UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2) _ ε)
      have hF_s : HasDerivAt
          (fun s : ℝ ↦ ibvpNonlinearFlux f_nl A_nl
            (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2))
          (fderiv ℝ (ibvpNonlinearFlux f_nl A_nl) (UH eP eL q.1 q.2)
            (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
              UH z.1 z.2 q.1 q.2) (eP, eL) (δP q, δL q))) ε :=
        ((hF_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hUH_s).congr_deriv rfl
      have hL_s : HasDerivAt (fun s : ℝ ↦ L₀ q + s • δL q) (δL q) ε := by
        simpa using (hasDerivAt_const ε (L₀ q)).fun_add ((hasDerivAt_id ε).smul_const (δL q))
      have hLF_s : HasDerivAt
          (fun s : ℝ ↦ ibvpPairingLF (L₀ q + s • δL q)
            (ibvpNonlinearFlux f_nl A_nl (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2)))
          (ibvpPairingLF (δL q) (ibvpNonlinearFlux f_nl A_nl (UH eP eL q.1 q.2)) +
            ibvpPairingLF eL (fderiv ℝ (ibvpNonlinearFlux f_nl A_nl) (UH eP eL q.1 q.2)
              (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
                UH z.1 z.2 q.1 q.2) (eP, eL) (δP q, δL q)))) ε := by
        simp only [ibvpPairingLF_apply]
        let pL1 : IbvpDualMultiplierSpace d n →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.fst ℝ _ _
        let pL2 : IbvpDualMultiplierSpace d n →L[ℝ] (Fin n → Fin d → ℝ) :=
          ContinuousLinearMap.snd ℝ _ _
        have h1 : HasDerivAt (fun s ↦ ∑ I : Fin n,
            (ibvpNonlinearFlux f_nl A_nl
              (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2)).1 I *
              (L₀ q + s • δL q).1 I) _ ε :=
          HasFDerivAt.hasDerivAt (HasFDerivAt.fun_sum fun I _ ↦
            (((ContinuousLinearMap.proj I).comp pL1).hasFDerivAt.comp ε hF_s.hasFDerivAt).fun_mul
              (((ContinuousLinearMap.proj I).comp pL1).hasFDerivAt.comp ε hL_s.hasFDerivAt))
        have h2 : HasDerivAt (fun s ↦ ∑ I : Fin n, ∑ k : Fin d,
            (ibvpNonlinearFlux f_nl A_nl
              (UH (P₀ q + s • δP q) (L₀ q + s • δL q) q.1 q.2)).2 I k *
              (L₀ q + s • δL q).2 I k) _ ε :=
          HasFDerivAt.hasDerivAt (HasFDerivAt.fun_sum fun I _ ↦ HasFDerivAt.fun_sum fun k _ ↦
            ((((ContinuousLinearMap.proj k).comp
                ((ContinuousLinearMap.proj I).comp pL2)).hasFDerivAt).comp
                ε hF_s.hasFDerivAt).fun_mul
              ((((ContinuousLinearMap.proj k).comp
                  ((ContinuousLinearMap.proj I).comp pL2)).hasFDerivAt).comp
                ε hL_s.hasFDerivAt))
        refine ((h1.fun_add h2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by
            simp_rw [mul_comm _ ((L₀ q + s • δL q).1 _),
              mul_comm _ ((L₀ q + s • δL q).2 _ _)])).congr_deriv ?_
        simp only [eP, eL, pL1, pL2, add_apply, sum_apply, smul_apply, Function.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_smul, Finset.sum_add_distrib]
        simp_rw [mul_comm _ ((δL q).1 _), mul_comm _ ((δL q).2 _ _)]
        ring
      have hM_fd : fderiv ℝ (fun U : IbvpPrimalSpace d n ↦
          ibvpPotentialM f_nl A_nl H U eL q.1 q.2) (UH eP eL q.1 q.2) =
          ((fderiv ℝ (fun U : IbvpPrimalSpace d n ↦ H U.1 U.2.1 U.2.2 q.1 q.2)
            (UH eP eL q.1 q.2)) -
            ((ibvpPairingLFLeftCLM eL).comp
              (fderiv ℝ (ibvpNonlinearFlux f_nl A_nl) (UH eP eL q.1 q.2)))) := by
        have hsub_fd : HasFDerivAt
            (fun U : IbvpPrimalSpace d n ↦ ibvpPotentialM f_nl A_nl H U eL q.1 q.2)
            ((fderiv ℝ (fun U : IbvpPrimalSpace d n ↦ H U.1 U.2.1 U.2.2 q.1 q.2)
              (UH eP eL q.1 q.2)) -
              ((ibvpPairingLFLeftCLM eL).comp
                (fderiv ℝ (ibvpNonlinearFlux f_nl A_nl) (UH eP eL q.1 q.2))))
            (UH eP eL q.1 q.2) :=
          (hH_d.hasFDerivAt.sub ((ibvpPairingLFLeftCLM eL).hasFDerivAt.comp _
            (hF_cd.differentiable one_ne_zero _).hasFDerivAt)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ by
              simp only [ibvpPotentialM_apply, Pi.sub_apply, Function.comp_apply,
                ibvpPairingLFLeftCLM_apply])
        exact hsub_fd.fderiv
      refine ((hH_s.fun_sub hLF_s).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp only [ibvpPotentialM_apply])).congr_deriv ?_
      rw [hM_fd]; simp only [sub_apply, ContinuousLinearMap.comp_apply,
        ibvpPairingLFLeftCLM_apply]; ring
    dsimp only [Φ, Φ']
    simp only [ibvpLegendreM_apply]
    exact (hUP_s.fun_sub hM_s).fun_neg
  have hint_deriv := hasDerivAt_integral_prod_of_continuousOn hΩ_bdd isOpen_univ (mem_univ (0 : ℝ))
    hΦ_cont hΦ'_cont hderiv_pt
  have heq_act : (fun ε : ℝ ↦ ibvpInteriorDualAction A_const B_const C_const f_nl A_nl H UH Ω T
      (fun q ↦ lam q + ε • δlam q) (fun q ↦ γ q + ε • δγ q) (fun q ↦ ρ q + ε • δρ q)) =
      fun ε ↦ ∫ q in Ω ×ˢ Ioo 0 T, Φ ε q := by
    ext ε
    rw [ibvpInteriorDualAction_apply, ← integral_neg]
    refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo) fun q hq ↦ ?_
    have hqW : q ∈ W := hsub ⟨subset_closure hq.1, Ioo_subset_Icc_self hq.2⟩
    dsimp only [Φ]
    rw [ibvpDualP_variation A_const B_const C_const hW hlam hδlam hγ hδγ hρ hδρ hqW ε,
      ibvpDualL_variation hW hlam hδlam hqW ε]
  have hrhs_eq : (∫ q in Ω ×ˢ Ioo 0 T, Φ' 0 q) =
      ibvpInteriorFirstVariation A_const B_const C_const f_nl A_nl Ω T
        (fun q ↦ (UH (P₀ q) (L₀ q) q.1 q.2).1)
        (fun q ↦ (UH (P₀ q) (L₀ q) q.1 q.2).2.1)
        (fun q ↦ (UH (P₀ q) (L₀ q) q.1 q.2).2.2) δlam δγ δρ := by
    rw [ibvpInteriorFirstVariation_apply]
    refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo) fun q hq ↦ ?_
    have hqK : q ∈ K := ⟨subset_closure hq.1, Ioo_subset_Icc_self hq.2⟩
    have hst := (isIbvpStationaryPrimal_iff _ _ _ _ _ _ _ _).mp (hstat q hqK)
      (fderiv ℝ (fun z : IbvpPrimalSpace d n × IbvpDualMultiplierSpace d n ↦
        UH z.1 z.2 q.1 q.2) (P₀ q, L₀ q) (δP q, δL q))
    dsimp only [Φ']
    simp only [zero_smul, add_zero] at hst ⊢
    rw [hst]; ring
  rw [heq_act, ← hrhs_eq]
  exact hint_deriv

end EnvelopeAndIBP

end Papers.arxiv_2211_00079

end
