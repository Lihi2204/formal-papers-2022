module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinzhuang Yi, Shumon Koga, Bogdan Gavrea,
   Nikolay Atanasov, "Control Synthesis for Stability and Safety by Differential Complementarity
   Problem", arXiv:2210.01978 (v3), https://arxiv.org/abs/2210.01978, DOI:
   https://doi.org/10.1109/LCSYS.2022.3228726. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01978.Defs
public import Papers.arxiv_2210_01978.LocallyLipschitz
public import Papers.arxiv_2210_01978.TriangularDcp

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# CLF-CBF-DCP Control Synthesis, Regularity, and Forward Invariance

CLF-CBF differential complementarity problem (DCP) control law, equivalence with a $2 \times 2$
lower-triangular LCP, pointwise uniqueness and closed form, local Lipschitz regularity, local ODE
well-posedness, naive and modified direction regularity, unforced vector-field regularity, the
alternative controller and safe-set forward invariance, modified closed-loop regularity,
well-posedness, and forward invariance, and a discontinuous-direction sharpness counterexample
(`arXiv:2210.01978v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_01978.dcp_lcp_iff`, `dcpClosedForm_eq_lowerTriangularLcpSol`,
  `thm_dcp_control_isLCPSolution_iff`, `thm_dcp_control_unique_closedForm`
* `Papers.arxiv_2210_01978.IsDcpLipschitzRegular`, `thm_dcp_control_locallyLipschitz`,
  `thm_dcp_control_locallyLipschitz_const`, `thm_dcp_control_exists_unique_ode`
* `Papers.arxiv_2210_01978.naiveWl_sign`, `naiveWh_sign`, `naiveWl_locallyLipschitzOn`,
  `naiveWh_locallyLipschitzOn`, `modifiedWh_locallyLipschitzOn`,
  `dcpUnforcedField_locallyLipschitzOn`, `dcpUnforcedField_continuousOn_diff_zero`,
  `dcpUnforcedField_continuousOn_frontier`, `dcpAlt_isLCPSolution`, `dcpAlt_mem_cbfInputSet`,
  `dcpAlt_mem_cbfInputSet_zero`, `dcpAlt_safeSet_forward_invariant`
* `Papers.arxiv_2210_01978.dcpModifiedClosedLoop_locallyLipschitzOn`,
  `dcpModifiedClosedLoop_exists_unique_ode`, `dcpModifiedClosedLoop_safeSet_forward_invariant`
* `Papers.arxiv_2210_01978.counterexample_thm1_discontinuous_direction`

## Source correspondence

* `tex/DCP_control.tex` (`arXiv:2210.01978v3`):
  `\label{DCP: ODE}`–`\label{DCP: CBC}`, `\label{assumption: lipschitz}`,
  `\label{trem: sol_DCP-BQ}`, `\label{sol: DCP-BQ}`, and `\label{alt: DCP-BQ}`.

## Formalization notes

* Local Lipschitz continuity in Theorem 1 holds verbatim for constant directions
  (`thm_dcp_control_locallyLipschitz_const`), while state-dependent directions require local
  Lipschitz continuity on `D \ {0}` (`counterexample_thm1_discontinuous_direction`; see
  `Papers/arxiv_2210_01978/README.md`, `## Formalization Notes`).
-/

public section

open Filter Metric Set Topology VariationalAnalysis
open scoped NNReal

namespace Papers.arxiv_2210_01978

section LcpAndMainTheorem

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {G : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
variable {D : Set (EuclideanSpace ℝ (Fin n))} {V h : EuclideanSpace ℝ (Fin n) → ℝ}
variable {α_l α_h : ℝ → ℝ} {w_l w_h w_p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Equivalence between `Complementarity.IsLCPSolution` for the CLF-CBF-DCP lower-triangular LCP
data and the coupled CLF and CBF complementarity constraints. -/
theorem dcp_lcp_iff (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (V h : EuclideanSpace ℝ (Fin n) → ℝ) (α_l α_h : ℝ → ℝ)
    (w_l w_h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin 2 → ℝ) :
    Complementarity.IsLCPSolution (dcpLcpMatrix G V h w_l w_h x)
      (dcpLcpOffset f V h α_l α_h x) z ↔
      (0 ≤ z 0 ∧ 0 ≤ -clfMargin f V α_l x - ODE.lieDerivMap G V x (w_l x) * z 0 ∧
        z 0 * (-clfMargin f V α_l x - ODE.lieDerivMap G V x (w_l x) * z 0) = 0) ∧
      (0 ≤ z 1 ∧
        0 ≤ cbfMargin f h α_h x + ODE.lieDerivMap G h x (dcpInput w_l w_h x (z 0) (z 1)) ∧
        z 1 *
          (cbfMargin f h α_h x + ODE.lieDerivMap G h x (dcpInput w_l w_h x (z 0) (z 1))) = 0) := by
  have h0 : ((dcpLcpMatrix G V h w_l w_h x).mulVec z + dcpLcpOffset f V h α_l α_h x) 0 =
      -clfMargin f V α_l x - ODE.lieDerivMap G V x (w_l x) * z 0 := by
    simp only [Pi.add_apply, dcpLcpMatrix_def, dcpLcpOffset_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, lowerTriangularMatrix_00, lowerTriangularMatrix_01]; ring
  have h1 : ((dcpLcpMatrix G V h w_l w_h x).mulVec z + dcpLcpOffset f V h α_l α_h x) 1 =
      cbfMargin f h α_h x + ODE.lieDerivMap G h x (dcpInput w_l w_h x (z 0) (z 1)) := by
    simp only [Pi.add_apply, dcpLcpMatrix_def, dcpLcpOffset_one, dcpInput_apply, map_add,
      map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      lowerTriangularMatrix_10, lowerTriangularMatrix_11]; ring
  rw [Complementarity.isLCPSolution_iff, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two, h0, h1]; tauto

private theorem max_neg_div_eq_max_div {b d : ℝ} (hd : 0 < d) :
    max (-b) 0 / d = max (-(b / d)) 0 := by
  rcases le_or_gt (-b) 0 with hle | hgt
  · rw [max_eq_right hle, zero_div,
      max_eq_right (by rw [← neg_div]; exact div_nonpos_of_nonpos_of_nonneg hle hd.le)]
  · rw [max_eq_left hgt.le,
      max_eq_left (by rw [← neg_div]; exact div_nonneg hgt.le hd.le), neg_div]

private theorem clfMargin_neg_of_lieDerivMap_eq_zero (hCLF : IsCLF f G D V α_l)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D \ {0}) (hG0 : ODE.lieDerivMap G V x = 0) :
    clfMargin f V α_l x < 0 :=
  lt_of_le_of_ne
    (by rw [clfMargin_apply]; linarith [hCLF.lieDeriv_le_of_lieDerivMap_eq_zero hx hG0])
    fun hzero ↦ hE x (mem_clfNullMarginSet_iff.mpr ⟨hx, hzero⟩) hG0

/-- Pointwise identification of the closed-form CLF-CBF-DCP control magnitudes with
`lowerTriangularLcpSol` on `D \ {0}`. -/
theorem dcpClosedForm_eq_lowerTriangularLcpSol (hCLF : IsCLF f G D V α_l)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0)
    (hwl : ∀ y ∈ D \ {0}, ODE.lieDerivMap G V y ≠ 0 → 0 < -ODE.lieDerivMap G V y (w_l y))
    (hwh : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y (w_h y))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D \ {0}) :
    lowerTriangularLcpSol (fun y ↦ -ODE.lieDerivMap G V y (w_l y))
      (fun y ↦ ODE.lieDerivMap G h y (w_l y))
      (fun y ↦ ODE.lieDerivMap G h y (w_h y)) (dcpLcpOffset f V h α_l α_h) x =
      ![dcpClosedFormUl f G V α_l w_l x,
        dcpClosedFormUh f G h α_h w_l w_h x (dcpClosedFormUl f G V α_l w_l x)] := by
  let a := fun y ↦ -ODE.lieDerivMap G V y (w_l y)
  have hz0 : lowerTriangularLcpSol a (fun y ↦ ODE.lieDerivMap G h y (w_l y))
      (fun y ↦ ODE.lieDerivMap G h y (w_h y)) (dcpLcpOffset f V h α_l α_h) x 0 =
      dcpClosedFormUl f G V α_l w_l x := by
    by_cases hG0 : ODE.lieDerivMap G V x = 0
    · have hFl := clfMargin_neg_of_lieDerivMap_eq_zero hCLF hE hx hG0
      rw [lowerTriangularLcpSol_zero_of_q0_nonneg (by rw [dcpLcpOffset_zero]; linarith),
        dcpClosedFormUl_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hFl)]
    · have ha : 0 < a x := hwl x hx hG0
      rw [lowerTriangularLcpSol_zero_of_pos ha, dcpLcpOffset_zero, neg_neg, dcpClosedFormUl_def]
      split_ifs with hFl
      · dsimp only [a]; rw [max_eq_left hFl, div_neg]
      · rw [max_eq_right (le_of_not_ge hFl), zero_div]
  funext i; fin_cases i
  · exact hz0
  · change lowerTriangularLcpSol a _ _ _ x 1 = _
    rw [lowerTriangularLcpSol_one, hz0, dcpLcpOffset_one, dcpClosedFormUh_def]
    have hneg : -(ODE.lieDerivMap G h x (w_l x) * dcpClosedFormUl f G V α_l w_l x) -
        cbfMargin f h α_h x =
        -(cbfMargin f h α_h x +
          ODE.lieDerivMap G h x (w_l x) * dcpClosedFormUl f G V α_l w_l x) := by
      ring
    rw [hneg]; exact max_neg_div_eq_max_div (hwh x hx)

/-- Pointwise characterization of all solutions to the CLF-CBF-DCP complementarity problem on
`D \ {0}`: a vector `z` solves the LCP iff it equals the closed-form pair. -/
theorem thm_dcp_control_isLCPSolution_iff (hCLF : IsCLF f G D V α_l)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0)
    (hwl : ∀ y ∈ D \ {0}, ODE.lieDerivMap G V y ≠ 0 → 0 < -ODE.lieDerivMap G V y (w_l y))
    (hwh : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y (w_h y))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D \ {0}) (z : Fin 2 → ℝ) :
    Complementarity.IsLCPSolution (dcpLcpMatrix G V h w_l w_h x)
      (dcpLcpOffset f V h α_l α_h x) z ↔
      z = ![dcpClosedFormUl f G V α_l w_l x,
        dcpClosedFormUh f G h α_h w_l w_h x (dcpClosedFormUl f G V α_l w_l x)] := by
  rw [← dcpClosedForm_eq_lowerTriangularLcpSol hCLF hE hwl hwh hx, dcpLcpMatrix_def]
  by_cases hG0 : ODE.lieDerivMap G V x = 0
  · have hFl := clfMargin_neg_of_lieDerivMap_eq_zero hCLF hE hx hG0
    exact isLCPSolution_lowerTriangular_iff_of_nonneg_of_q0_pos
      (a := fun y ↦ -ODE.lieDerivMap G V y (w_l y)) (c := fun y ↦ ODE.lieDerivMap G h y (w_l y))
      (d := fun y ↦ ODE.lieDerivMap G h y (w_h y)) (q := dcpLcpOffset f V h α_l α_h)
      (by rw [hG0, zero_apply, neg_zero]) (hwh x hx)
      (by rw [dcpLcpOffset_zero]; linarith)
  · exact isLCPSolution_lowerTriangular_iff_of_pos (a := fun y ↦ -ODE.lieDerivMap G V y (w_l y))
      (c := fun y ↦ ODE.lieDerivMap G h y (w_l y)) (d := fun y ↦ ODE.lieDerivMap G h y (w_h y))
      (q := dcpLcpOffset f V h α_l α_h) (hwl x hx hG0) (hwh x hx)

/-- Pointwise existence, uniqueness, and closed-form solution of the CLF-CBF-DCP complementarity
problem at every `x ∈ D \ {0}` without any Lipschitz regularity assumptions. -/
theorem thm_dcp_control_unique_closedForm (hCLF : IsCLF f G D V α_l)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0)
    (hwl : ∀ y ∈ D \ {0}, ODE.lieDerivMap G V y ≠ 0 → 0 < -ODE.lieDerivMap G V y (w_l y))
    (hwh : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y (w_h y))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D \ {0}) :
    (∃! z : Fin 2 → ℝ, Complementarity.IsLCPSolution (dcpLcpMatrix G V h w_l w_h x)
      (dcpLcpOffset f V h α_l α_h x) z) ∧
      Complementarity.IsLCPSolution (dcpLcpMatrix G V h w_l w_h x) (dcpLcpOffset f V h α_l α_h x)
        ![dcpClosedFormUl f G V α_l w_l x,
          dcpClosedFormUh f G h α_h w_l w_h x (dcpClosedFormUl f G V α_l w_l x)] := by
  have hiff := thm_dcp_control_isLCPSolution_iff (α_h := α_h) hCLF hE hwl hwh hx
  exact ⟨⟨_, (hiff _).mpr rfl, fun _ hz ↦ (hiff _).mp hz⟩, (hiff _).mpr rfl⟩

/-- Local Lipschitz regularity condition for the CLF-CBF-DCP data: `gradient V` and `gradient h`
are locally Lipschitz on `D \ {0}`, `α_l` on `[0, ∞)`, and `α_h` on `ℝ`. -/
def IsDcpLipschitzRegular (D : Set (EuclideanSpace ℝ (Fin n)))
    (V h : EuclideanSpace ℝ (Fin n) → ℝ) (α_l α_h : ℝ → ℝ) : Prop :=
  LocallyLipschitzOn (D \ {0}) (gradient V) ∧ LocallyLipschitzOn (D \ {0}) (gradient h) ∧
    LocallyLipschitzOn (Ici (0 : ℝ)) α_l ∧ LocallyLipschitz α_h

/-- Definitional unfolding of `IsDcpLipschitzRegular`. -/
theorem isDcpLipschitzRegular_def (D : Set (EuclideanSpace ℝ (Fin n)))
    (V h : EuclideanSpace ℝ (Fin n) → ℝ) (α_l α_h : ℝ → ℝ) :
    IsDcpLipschitzRegular D V h α_l α_h =
      (LocallyLipschitzOn (D \ {0}) (gradient V) ∧ LocallyLipschitzOn (D \ {0}) (gradient h) ∧
        LocallyLipschitzOn (Ici (0 : ℝ)) α_l ∧ LocallyLipschitz α_h) := by
  rw [IsDcpLipschitzRegular]

/-- Characterization of `IsDcpLipschitzRegular`. -/
@[simp]
theorem isDcpLipschitzRegular_iff {D : Set (EuclideanSpace ℝ (Fin n))}
    {V h : EuclideanSpace ℝ (Fin n) → ℝ} {α_l α_h : ℝ → ℝ} :
    IsDcpLipschitzRegular D V h α_l α_h ↔
      LocallyLipschitzOn (D \ {0}) (gradient V) ∧ LocallyLipschitzOn (D \ {0}) (gradient h) ∧
        LocallyLipschitzOn (Ici (0 : ℝ)) α_l ∧ LocallyLipschitz α_h := by
  rw [isDcpLipschitzRegular_def]

private theorem dcp_data_locallyLipschitzAt (hCLF : IsCLF f G D V α_l) (hh : ContDiff ℝ 1 h)
    (hf_lip : LocallyLipschitz f) (hG_lip : LocallyLipschitz G)
    (hRegLip : IsDcpLipschitzRegular D V h α_l α_h)
    (hwl_lip : LocallyLipschitzOn (D \ {0}) w_l) (hwh_lip : LocallyLipschitzOn (D \ {0}) w_h)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D \ {0}) (z₀ : Fin 2 → ℝ) :
    LocallyLipschitzAt (fun y ↦ -ODE.lieDerivMap G V y (w_l y)) x ∧
      LocallyLipschitzAt (fun y ↦ ODE.lieDerivMap G h y (w_l y)) x ∧
      LocallyLipschitzAt (fun y ↦ ODE.lieDerivMap G h y (w_h y)) x ∧
      LocallyLipschitzAt (dcpLcpOffset f V h α_l α_h) x ∧
      LocallyLipschitzAt (fun p : EuclideanSpace ℝ (Fin n) × (Fin 2 → ℝ) ↦
        f p.1 + G p.1 (dcpInput w_l w_h p.1 (p.2 0) (p.2 1))) (x, z₀) := by
  obtain ⟨hD_open, _, _, hV_c1, hV_pd, _, _⟩ := isCLF_iff.mp hCLF
  obtain ⟨hgradV_lip, hgradh_lip, hαl_lip, hαh_lip⟩ := isDcpLipschitzRegular_iff.mp hRegLip
  have hD0_open : IsOpen (D \ {0}) := hD_open.sdiff isClosed_singleton
  have hf_at := hf_lip.locallyLipschitzAt x
  have hG_at := hG_lip.locallyLipschitzAt x
  have hgradV_at := locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hgradV_lip hx
  have hgradh_at := locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hgradh_lip hx
  have hwl_at := locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hwl_lip hx
  have hwh_at := locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hwh_lip hx
  have hlieG : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      LocallyLipschitzAt (gradient φ) x → LocallyLipschitzAt w x →
      LocallyLipschitzAt (fun y ↦ ODE.lieDerivMap G φ y (w y)) x := fun φ w hgrad hw ↦ by
    rw [funext fun y ↦ lieDerivMap_eq_inner_gradient G φ y (w y)]
    exact locallyLipschitzAt_inner_real hgrad (locallyLipschitzAt_clm_apply hG_at hw)
  have hlieF : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ), LocallyLipschitzAt (gradient φ) x →
      LocallyLipschitzAt (fun y ↦ Dynamics.lieDeriv f φ y) x := fun φ hgrad ↦ by
    rw [funext fun y ↦ lieDeriv_eq_inner_gradient φ y f]
    exact locallyLipschitzAt_inner_real hgrad hf_at
  have hq : LocallyLipschitzAt (dcpLcpOffset f V h α_l α_h) x := by
    refine locallyLipschitzAt_fin_two_iff.mpr ⟨?_, ?_⟩
    · have hV_at := hV_c1.locallyLipschitz.locallyLipschitzAt x
      have hV_pos : 0 < V x := (ODE.isPositiveDefiniteOn_iff.mp hV_pd).2 x hx.1 hx.2
      have hαV : LocallyLipschitzAt (fun y ↦ α_l (V y)) x :=
        locallyLipschitzAt_comp_locallyLipschitzOn hαl_lip hV_at hV_pos.le
          ((hV_at.continuousAt.eventually (Ioi_mem_nhds hV_pos)).mono fun _ hy ↦ hy.le)
      have hq0 : (fun y ↦ dcpLcpOffset f V h α_l α_h y 0) =
          fun y ↦ -(Dynamics.lieDeriv f V y + α_l (V y)) :=
        funext fun y ↦ by rw [dcpLcpOffset_zero, clfMargin_apply]
      rw [hq0]; exact ((hlieF V hgradV_at).add hαV).neg
    · have hαh : LocallyLipschitzAt (fun y ↦ α_h (h y)) x :=
        (hαh_lip.locallyLipschitzAt (h x)).comp (hh.locallyLipschitz.locallyLipschitzAt x)
      have hq1 : (fun y ↦ dcpLcpOffset f V h α_l α_h y 1) =
          fun y ↦ Dynamics.lieDeriv f h y + α_h (h y) :=
        funext fun y ↦ by rw [dcpLcpOffset_one, cbfMargin_apply]
      rw [hq1]; exact (hlieF h hgradh_at).add hαh
  have hfst : LocallyLipschitzAt
      (Prod.fst : EuclideanSpace ℝ (Fin n) × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin n)) (x, z₀) :=
    (LipschitzWith.locallyLipschitz (K := 1) fun _ _ ↦ by
      simp only [ENNReal.coe_one, one_mul, Prod.edist_eq]; exact le_sup_left).locallyLipschitzAt
      (x, z₀)
  have hcoord : ∀ i : Fin 2, LocallyLipschitzAt
      (fun p : EuclideanSpace ℝ (Fin n) × (Fin 2 → ℝ) ↦ p.2 i) (x, z₀) := fun i ↦
    (LipschitzWith.locallyLipschitz (K := 1) fun p q ↦ by
      simp only [ENNReal.coe_one, one_mul, Prod.edist_eq]
      exact (edist_le_pi_edist p.2 q.2 i).trans le_sup_right).locallyLipschitzAt (x, z₀)
  have hinp : LocallyLipschitzAt (fun p : EuclideanSpace ℝ (Fin n) × (Fin 2 → ℝ) ↦
      dcpInput w_l w_h p.1 (p.2 0) (p.2 1)) (x, z₀) := by
    rw [funext fun p : EuclideanSpace ℝ (Fin n) × (Fin 2 → ℝ) ↦
      dcpInput_apply w_l w_h p.1 (p.2 0) (p.2 1)]
    exact (locallyLipschitzAt_smul (hcoord 0) (hwl_at.comp hfst)).add
      (locallyLipschitzAt_smul (hcoord 1) (hwh_at.comp hfst))
  exact ⟨(hlieG V w_l hgradV_at hwl_at).neg, hlieG h w_l hgradh_at hwl_at,
    hlieG h w_h hgradh_at hwh_at, hq,
    (hf_at.comp hfst).add (locallyLipschitzAt_clm_apply (hG_at.comp hfst) hinp)⟩

private theorem dcp_triangular_case (hCLF : IsCLF f G D V α_l)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0)
    (hwl : ∀ y ∈ D \ {0}, ODE.lieDerivMap G V y ≠ 0 → 0 < -ODE.lieDerivMap G V y (w_l y))
    (hwh : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y (w_h y))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D \ {0}) :
    (0 < -ODE.lieDerivMap G V x (w_l x) ∧ 0 < ODE.lieDerivMap G h x (w_h x)) ∨
      (-ODE.lieDerivMap G V x (w_l x) = 0 ∧ 0 < ODE.lieDerivMap G h x (w_h x) ∧
        0 < dcpLcpOffset f V h α_l α_h x 0 ∧
        ∀ᶠ y in 𝓝 x, 0 ≤ -ODE.lieDerivMap G V y (w_l y)) := by
  have hD0_open : IsOpen (D \ {0}) := (isCLF_iff.mp hCLF).1.sdiff isClosed_singleton
  by_cases hG0 : ODE.lieDerivMap G V x = 0
  · refine Or.inr ⟨by rw [hG0, zero_apply, neg_zero], hwh x hx, ?_,
      Filter.eventually_of_mem (hD0_open.mem_nhds hx) fun y hy ↦ by
        by_cases h0 : ODE.lieDerivMap G V y = 0
        · rw [h0, zero_apply, neg_zero]
        · exact (hwl y hy h0).le⟩
    rw [dcpLcpOffset_zero]; linarith [clfMargin_neg_of_lieDerivMap_eq_zero hCLF hE hx hG0]
  · exact Or.inl ⟨hwl x hx hG0, hwh x hx⟩

/-- Local Lipschitz continuity of both closed-form CLF-CBF-DCP control magnitudes on `D \ {0}` under
local Lipschitz regularity of `f`, `G`, `gradient V`, `gradient h`, `α_l`, `α_h`, `w_l`, and
`w_h`. -/
theorem thm_dcp_control_locallyLipschitz (hCLF : IsCLF f G D V α_l) (hh : ContDiff ℝ 1 h)
    (hf_lip : LocallyLipschitz f) (hG_lip : LocallyLipschitz G)
    (hRegLip : IsDcpLipschitzRegular D V h α_l α_h)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0)
    (hwl : ∀ y ∈ D \ {0}, ODE.lieDerivMap G V y ≠ 0 → 0 < -ODE.lieDerivMap G V y (w_l y))
    (hwh : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y (w_h y))
    (hwl_lip : LocallyLipschitzOn (D \ {0}) w_l) (hwh_lip : LocallyLipschitzOn (D \ {0}) w_h) :
    LocallyLipschitzOn (D \ {0}) (dcpClosedFormUl f G V α_l w_l) ∧
      LocallyLipschitzOn (D \ {0})
        (fun x ↦ dcpClosedFormUh f G h α_h w_l w_h x (dcpClosedFormUl f G V α_l w_l x)) := by
  have hD0_open : IsOpen (D \ {0}) := (isCLF_iff.mp hCLF).1.sdiff isClosed_singleton
  have hpoint : ∀ x ∈ D \ {0}, LocallyLipschitzAt (dcpClosedFormUl f G V α_l w_l) x ∧
      LocallyLipschitzAt
        (fun y ↦ dcpClosedFormUh f G h α_h w_l w_h y (dcpClosedFormUl f G V α_l w_l y)) x := by
    intro x hx
    obtain ⟨ha, hc, hd, hq, hF⟩ := dcp_data_locallyLipschitzAt hCLF hh hf_lip hG_lip hRegLip
      hwl_lip hwh_lip hx (lowerTriangularLcpSol (fun y ↦ -ODE.lieDerivMap G V y (w_l y))
        (fun y ↦ ODE.lieDerivMap G h y (w_l y)) (fun y ↦ ODE.lieDerivMap G h y (w_h y))
        (dcpLcpOffset f V h α_l α_h) x)
    have hsol_lip : LocallyLipschitzAt
        (lowerTriangularLcpSol (fun y ↦ -ODE.lieDerivMap G V y (w_l y))
          (fun y ↦ ODE.lieDerivMap G h y (w_l y)) (fun y ↦ ODE.lieDerivMap G h y (w_h y))
          (dcpLcpOffset f V h α_l α_h)) x := by
      rcases dcp_triangular_case hCLF hE hwl hwh hx with ⟨ha₀, hd₀⟩ | ⟨_, hd₀, hq₀, ha_nonneg⟩
      · obtain ⟨U, hU, hxU, _, _, hULip, _⟩ := dcp_uniqueness_case_one ha hc hd hq hF ha₀ hd₀
        exact locallyLipschitzAt_of_locallyLipschitzOn_open hU hULip hxU
      · obtain ⟨U, hU, hxU, _, _, hULip, _⟩ := dcp_uniqueness_case_two hd hq hF hd₀ hq₀ ha_nonneg
        exact locallyLipschitzAt_of_locallyLipschitzOn_open hU hULip hxU
    obtain ⟨hz0, hz1⟩ := locallyLipschitzAt_fin_two_iff.mp hsol_lip
    have hev := Filter.eventually_of_mem (hD0_open.mem_nhds hx) fun y hy ↦
      dcpClosedForm_eq_lowerTriangularLcpSol (α_h := α_h) hCLF hE hwl hwh hy
    exact ⟨hz0.congr (hev.mono fun y hy ↦ congr_fun hy 0),
      hz1.congr (hev.mono fun y hy ↦ congr_fun hy 1)⟩
  exact ⟨(locallyLipschitzOn_open_iff hD0_open).mpr fun x hx ↦ (hpoint x hx).1,
    (locallyLipschitzOn_open_iff hD0_open).mpr fun x hx ↦ (hpoint x hx).2⟩

/-- Local Lipschitz continuity of both closed-form CLF-CBF-DCP control magnitudes on `D \ {0}` for
constant direction vectors `w_l, w_h ∈ EuclideanSpace ℝ (Fin m)`. -/
theorem thm_dcp_control_locallyLipschitz_const (hCLF : IsCLF f G D V α_l) (hh : ContDiff ℝ 1 h)
    (hf_lip : LocallyLipschitz f) (hG_lip : LocallyLipschitz G)
    (hRegLip : IsDcpLipschitzRegular D V h α_l α_h)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0)
    (w_l w_h : EuclideanSpace ℝ (Fin m))
    (hwl : ∀ y ∈ D \ {0}, ODE.lieDerivMap G V y ≠ 0 → 0 < -ODE.lieDerivMap G V y w_l)
    (hwh : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y w_h) :
    LocallyLipschitzOn (D \ {0}) (dcpClosedFormUl f G V α_l (fun _ ↦ w_l)) ∧
      LocallyLipschitzOn (D \ {0}) (fun x ↦ dcpClosedFormUh f G h α_h (fun _ ↦ w_l) (fun _ ↦ w_h) x
        (dcpClosedFormUl f G V α_l (fun _ ↦ w_l) x)) :=
  thm_dcp_control_locallyLipschitz hCLF hh hf_lip hG_lip hRegLip hE hwl hwh
    (LipschitzWith.const w_l).locallyLipschitz.locallyLipschitzOn
    (LipschitzWith.const w_h).locallyLipschitz.locallyLipschitzOn

/-- Local existence and uniqueness of CLF-CBF-DCP trajectories: around every `x₀ ∈ D \ {0}`,
there exist an open neighborhood `U ⊆ D \ {0}` of `x₀` and `T > 0` admitting a unique local
trajectory `(x, z)` on `Icc (0 : ℝ) T` solving the coupled differential complementarity system
starting at `x₀` and remaining in `U`, with `z` given by the closed-form control magnitudes. -/
theorem thm_dcp_control_exists_unique_ode (hCLF : IsCLF f G D V α_l) (hh : ContDiff ℝ 1 h)
    (hf_lip : LocallyLipschitz f) (hG_lip : LocallyLipschitz G)
    (hRegLip : IsDcpLipschitzRegular D V h α_l α_h)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0)
    (hwl : ∀ y ∈ D \ {0}, ODE.lieDerivMap G V y ≠ 0 → 0 < -ODE.lieDerivMap G V y (w_l y))
    (hwh : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y (w_h y))
    (hwl_lip : LocallyLipschitzOn (D \ {0}) w_l) (hwh_lip : LocallyLipschitzOn (D \ {0}) w_h)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D \ {0}) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ D \ {0} ∧
      ∃ T > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ∃ z : ℝ → Fin 2 → ℝ,
        x 0 = x₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, x t ∈ U) ∧
        (∀ t ∈ Icc (0 : ℝ) T, z t = ![dcpClosedFormUl f G V α_l w_l (x t),
          dcpClosedFormUh f G h α_h w_l w_h (x t) (dcpClosedFormUl f G V α_l w_l (x t))]) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt x
            (f (x t) + G (x t) (dcpInput w_l w_h (x t) (z t 0) (z t 1))) (Icc (0 : ℝ) T) t ∧
          Complementarity.IsLCPSolution (dcpLcpMatrix G V h w_l w_h (x t))
            (dcpLcpOffset f V h α_l α_h (x t)) (z t)) ∧
        ∀ x' : ℝ → EuclideanSpace ℝ (Fin n), ∀ z' : ℝ → Fin 2 → ℝ,
          x' 0 = x₀ → (∀ t ∈ Icc (0 : ℝ) T, x' t ∈ U) →
          (∀ t ∈ Icc (0 : ℝ) T,
            HasDerivWithinAt x'
              (f (x' t) + G (x' t) (dcpInput w_l w_h (x' t) (z' t 0) (z' t 1))) (Icc (0 : ℝ) T) t ∧
            Complementarity.IsLCPSolution (dcpLcpMatrix G V h w_l w_h (x' t))
              (dcpLcpOffset f V h α_l α_h (x' t)) (z' t)) →
          EqOn x' x (Icc (0 : ℝ) T) ∧ EqOn z' z (Icc (0 : ℝ) T) := by
  have hD0_open : IsOpen (D \ {0}) := (isCLF_iff.mp hCLF).1.sdiff isClosed_singleton
  let a := fun y ↦ -ODE.lieDerivMap G V y (w_l y); let c := fun y ↦ ODE.lieDerivMap G h y (w_l y)
  let d := fun y ↦ ODE.lieDerivMap G h y (w_h y); let q := dcpLcpOffset f V h α_l α_h
  obtain ⟨ha, hc, hd, hq, hF⟩ := dcp_data_locallyLipschitzAt hCLF hh hf_lip hG_lip hRegLip
    hwl_lip hwh_lip hx₀ (lowerTriangularLcpSol a c d q x₀)
  obtain ⟨U₀, hU₀_open, hx₀U₀, _, _, hFLipU₀, hequivU₀, _⟩ :=
    prop_dcp_uniqueness ha hc hd hq hF (dcp_triangular_case hCLF hE hwl hwh hx₀)
  obtain ⟨K, s, hs, hKs⟩ := locallyLipschitzAt_iff.mp
    (locallyLipschitzAt_of_locallyLipschitzOn_open hU₀_open hFLipU₀ hx₀U₀)
  obtain ⟨W, hWs, hW_open, hx₀W⟩ := _root_.mem_nhds_iff.mp hs
  let U : Set (EuclideanSpace ℝ (Fin n)) := (U₀ ∩ W) ∩ (D \ {0})
  have hU_open : IsOpen U := (hU₀_open.inter hW_open).inter hD0_open
  obtain ⟨T, hT_pos, x, hx0, hx_memU, hx_deriv, hx_uniq⟩ := exists_unique_local_ode_solution
    hU_open ⟨⟨hx₀U₀, hx₀W⟩, hx₀⟩ (hKs.mono fun _ hy ↦ hWs hy.1.2)
  let z : ℝ → Fin 2 → ℝ := fun t ↦ lowerTriangularLcpSol a c d q (x t)
  refine ⟨U, hU_open, ⟨⟨hx₀U₀, hx₀W⟩, hx₀⟩, inter_subset_right, T, hT_pos, x, z, hx0, hx_memU,
    fun t ht ↦ dcpClosedForm_eq_lowerTriangularLcpSol hCLF hE hwl hwh (hx_memU t ht).2, ?_, ?_⟩
  · have hraw := (hequivU₀ (Icc (0 : ℝ) T) x z fun t ht ↦ (hx_memU t ht).1.1).mpr
      ⟨fun _ _ ↦ rfl, hx_deriv⟩
    exact fun t ht ↦ by simpa only [dcpLcpMatrix_def] using hraw t ht
  · intro x' z' hx'0 hx'_memU hx'_dcp
    obtain ⟨hz'_eq, hx'_deriv⟩ := (hequivU₀ (Icc (0 : ℝ) T) x' z'
      fun t ht ↦ (hx'_memU t ht).1.1).mp fun t ht ↦ by
        simpa only [dcpLcpMatrix_def] using hx'_dcp t ht
    have hx'_eq : EqOn x' x (Icc (0 : ℝ) T) := hx_uniq x' hx'0 hx'_memU hx'_deriv
    exact ⟨hx'_eq, fun t ht ↦ by rw [hz'_eq t ht, hx'_eq ht]⟩

/-- The naive stabilizing direction `naiveWl G V x = -lieDerivGVec G V x` satisfies the strict
CLF sign condition whenever `ODE.lieDerivMap G V x ≠ 0`. -/
theorem naiveWl_sign
    (G : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hGne : ODE.lieDerivMap G V x ≠ 0) : 0 < -ODE.lieDerivMap G V x (naiveWl G V x) := by
  rw [naiveWl_apply, map_neg, neg_neg, lieDerivMap_lieDerivGVec]
  exact sq_pos_of_pos (norm_pos_iff.mpr ((lieDerivGVec_eq_zero_iff G V x).not.mpr hGne))

/-- Under the regular relative-degree-one CBF condition, `lieDerivGVec G h x` satisfies the strict
CBF sign condition at every `x ∈ D`. -/
theorem naiveWh_sign (hReg : IsRegularCBFOn f G D h α_h) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D) : 0 < ODE.lieDerivMap G h x (lieDerivGVec G h x) := by
  rw [lieDerivMap_lieDerivGVec]
  exact sq_pos_of_pos (norm_pos_iff.mpr (hReg.lieDerivGVec_ne_zero hx))

private theorem locallyLipschitzOn_iff_subtype {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {s : Set α} {g : α → β} :
    LocallyLipschitzOn s g ↔ ∀ x : s, LocallyLipschitzAt (fun y : s ↦ g y.1) x := by
  refine ⟨fun hg x ↦ ?_, fun hg x hx ↦ ?_⟩
  · obtain ⟨K, t, ht, hKt⟩ := hg x.2; obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp ht
    exact locallyLipschitzAt_iff.mpr ⟨K, Metric.ball x r, Metric.ball_mem_nhds x hr,
      fun a ha b hb ↦ hKt (hball ⟨ha, a.2⟩) (hball ⟨hb, b.2⟩)⟩
  · obtain ⟨K, u, hu, hKu⟩ := locallyLipschitzAt_iff.mp (hg ⟨x, hx⟩)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu
    exact ⟨K, Metric.ball x r ∩ s, Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, Subset.rfl⟩,
      fun a ha b hb ↦ hKu (hball (a := ⟨a, ha.2⟩) ha.1) (hball (a := ⟨b, hb.2⟩) hb.1)⟩

private theorem lieDerivGVec_locallyLipschitzOn {s : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG_lip : LocallyLipschitz G) (hgrad_lip : LocallyLipschitzOn s (gradient φ)) :
    LocallyLipschitzOn s (lieDerivGVec G φ) := by
  rw [locallyLipschitzOn_iff_subtype] at hgrad_lip ⊢
  have hG_sub := locallyLipschitzOn_iff_subtype.mp (hG_lip.locallyLipschitzOn (s := s))
  intro x
  rw [show (fun y : s ↦ lieDerivGVec G φ y.1) = fun y : s ↦ (G y.1).adjoint (gradient φ y.1) from
    funext fun y ↦ lieDerivGVec_eq_adjoint_gradient G φ y.1]
  exact locallyLipschitzAt_clm_apply (locallyLipschitzAt_adjoint (hG_sub x)) (hgrad_lip x)

/-- Under local Lipschitz regularity of `G` and `gradient V`, `naiveWl G V` is locally Lipschitz on
`D \ {0}`. -/
theorem naiveWl_locallyLipschitzOn (hG_lip : LocallyLipschitz G)
    (hRegLip : IsDcpLipschitzRegular D V h α_l α_h) :
    LocallyLipschitzOn (D \ {0}) (naiveWl G V) := by
  have hvec := locallyLipschitzOn_iff_subtype.mp
    (lieDerivGVec_locallyLipschitzOn hG_lip (isDcpLipschitzRegular_iff.mp hRegLip).1)
  rw [locallyLipschitzOn_iff_subtype]; intro x
  rw [show (fun y : ↑(D \ {0}) ↦ naiveWl G V y.1) = fun y ↦ -lieDerivGVec G V y.1 from
    funext fun y ↦ naiveWl_apply G V y.1]
  exact (hvec x).neg

/-- Under local Lipschitz regularity of `G` and `gradient h`, `lieDerivGVec G h` is locally
Lipschitz on `D \ {0}`. -/
theorem naiveWh_locallyLipschitzOn (hG_lip : LocallyLipschitz G)
    (hRegLip : IsDcpLipschitzRegular D V h α_l α_h) :
    LocallyLipschitzOn (D \ {0}) (lieDerivGVec G h) :=
  lieDerivGVec_locallyLipschitzOn hG_lip (isDcpLipschitzRegular_iff.mp hRegLip).2.1

/-- Under local Lipschitz regularity of `G`, `gradient h`, and `w_p`, the modified safety direction
`fun x ↦ modifiedWh G h w_p x k` is locally Lipschitz on `D \ {0}` for every `k : ℝ`. -/
theorem modifiedWh_locallyLipschitzOn (hG_lip : LocallyLipschitz G)
    (hRegLip : IsDcpLipschitzRegular D V h α_l α_h)
    (hwp_lip : LocallyLipschitzOn (D \ {0}) w_p) (k : ℝ) :
    LocallyLipschitzOn (D \ {0}) (fun x ↦ modifiedWh G h w_p x k) := by
  have hwh := locallyLipschitzOn_iff_subtype.mp (naiveWh_locallyLipschitzOn hG_lip hRegLip)
  have hwp := locallyLipschitzOn_iff_subtype.mp hwp_lip
  rw [locallyLipschitzOn_iff_subtype]; intro x
  rw [show (fun y : ↑(D \ {0}) ↦ modifiedWh G h w_p y.1 k) =
      fun y ↦ lieDerivGVec G h y.1 + k • w_p y.1 from funext fun y ↦ modifiedWh_apply G h w_p y.1 k]
  exact (hwh x).add (locallyLipschitzAt_smul ((LipschitzWith.const k).locallyLipschitzAt x)
    (hwp x))

/-- Local Lipschitz continuity of `dcpUnforcedField` on `D \ {0}` under the CLF, regular CBF,
Lipschitz regularity, and zero-margin hypotheses. -/
theorem dcpUnforcedField_locallyLipschitzOn (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h) (hf_lip : LocallyLipschitz f)
    (hG_lip : LocallyLipschitz G) (hRegLip : IsDcpLipschitzRegular D V h α_l α_h)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0) :
    LocallyLipschitzOn (D \ {0}) (dcpUnforcedField f G V h α_l α_h) := by
  have hD0_open : IsOpen (D \ {0}) := (isCLF_iff.mp hCLF).1.sdiff isClosed_singleton
  have hwl_lip := naiveWl_locallyLipschitzOn hG_lip hRegLip
  have hwh_lip := naiveWh_locallyLipschitzOn hG_lip hRegLip
  obtain ⟨hul_lip, huh_lip⟩ := thm_dcp_control_locallyLipschitz hCLF
    (isCBF_iff.mp (isRegularCBFOn_iff.mp hReg).2.1).1 hf_lip hG_lip hRegLip hE
    (fun _ _ hGne ↦ naiveWl_sign G V hGne) (fun _ hy ↦ naiveWh_sign hReg hy.1) hwl_lip hwh_lip
  rw [locallyLipschitzOn_open_iff hD0_open]; intro x hx
  rw [show dcpUnforcedField f G V h α_l α_h = fun y ↦
      f y + G y (dcpClosedFormUl f G V α_l (naiveWl G V) y • naiveWl G V y +
        dcpClosedFormUh f G h α_h (naiveWl G V) (lieDerivGVec G h) y
          (dcpClosedFormUl f G V α_l (naiveWl G V) y) • lieDerivGVec G h y) from
    funext fun y ↦ by rw [dcpUnforcedField_def, dcpNaiveUl_def, dcpNaiveUh_def, dcpNaiveUl_def,
      dcpClosedFormUl_eq_dcpAltUl, naiveWl_apply]]
  exact (hf_lip.locallyLipschitzAt x).add
    (locallyLipschitzAt_clm_apply (hG_lip.locallyLipschitzAt x)
      ((locallyLipschitzAt_smul
          (locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hul_lip hx)
          (locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hwl_lip hx)).add
        (locallyLipschitzAt_smul
          (locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open huh_lip hx)
          (locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hwh_lip hx))))

/-- Continuity of `dcpUnforcedField` on `D \ {0}`, deduced directly from local Lipschitz
regularity. -/
theorem dcpUnforcedField_continuousOn_diff_zero (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h) (hf_lip : LocallyLipschitz f)
    (hG_lip : LocallyLipschitz G) (hRegLip : IsDcpLipschitzRegular D V h α_l α_h)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0) :
    ContinuousOn (dcpUnforcedField f G V h α_l α_h) (D \ {0}) :=
  (dcpUnforcedField_locallyLipschitzOn hCLF hReg hf_lip hG_lip hRegLip hE).continuousOn

/-- Continuity of `dcpUnforcedField` on `frontier (Dynamics.safeSet h)`. -/
theorem dcpUnforcedField_continuousOn_frontier (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h) (hf_lip : LocallyLipschitz f)
    (hG_lip : LocallyLipschitz G) (hRegLip : IsDcpLipschitzRegular D V h α_l α_h)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0) :
    ContinuousOn (dcpUnforcedField f G V h α_l α_h) (frontier (Dynamics.safeSet h)) :=
  (dcpUnforcedField_continuousOn_diff_zero hCLF hReg hf_lip hG_lip hRegLip hE).mono
    hReg.frontier_safeSet_subset_diff_zero

/-- Without the zero-margin non-degeneracy assumption, the alternative CLF-CBF-DCP controller
always solves the CLF-CBF complementarity problem at every `x ∈ D \ {0}`. -/
theorem dcpAlt_isLCPSolution (hCLF : IsCLF f G D V α_l)
    (hwl : ∀ y ∈ D \ {0}, ODE.lieDerivMap G V y ≠ 0 → 0 < -ODE.lieDerivMap G V y (w_l y))
    (hwh : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y (w_h y))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D \ {0}) :
    Complementarity.IsLCPSolution (dcpLcpMatrix G V h w_l w_h x) (dcpLcpOffset f V h α_l α_h x)
      ![dcpAltUl f G V α_l w_l x,
        dcpClosedFormUh f G h α_h w_l w_h x (dcpAltUl f G V α_l w_l x)] := by
  rw [dcp_lcp_iff]
  set u_l : ℝ := dcpAltUl f G V α_l w_l x; set u_h : ℝ := dcpClosedFormUh f G h α_h w_l w_h x u_l
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; refine ⟨?_, ?_⟩
  · by_cases hFl : 0 < clfMargin f V α_l x
    · have hGne : ODE.lieDerivMap G V x ≠ 0 := fun hG0 ↦ by
        have hle := hCLF.lieDeriv_le_of_lieDerivMap_eq_zero hx hG0
        rw [clfMargin_apply] at hFl; linarith
      have hul : u_l = -(clfMargin f V α_l x / ODE.lieDerivMap G V x (w_l x)) := by
        dsimp only [u_l]; rw [dcpAltUl_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hFl hnot]
      have ha : 0 < -ODE.lieDerivMap G V x (w_l x) := hwl x hx hGne
      have hres : -clfMargin f V α_l x - ODE.lieDerivMap G V x (w_l x) * u_l = 0 := by
        rw [hul, mul_neg, mul_div_cancel₀ _ (by linarith)]; ring
      exact ⟨by rw [hul, ← div_neg]; exact div_nonneg hFl.le ha.le, hres.ge, by rw [hres, mul_zero]⟩
    · have hul : u_l = 0 := by
        dsimp only [u_l]; rw [dcpAltUl_def, ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hFl]
      rw [hul, mul_zero, sub_zero, zero_mul]; exact ⟨le_rfl, by linarith [le_of_not_gt hFl], rfl⟩
  · have hd : 0 < ODE.lieDerivMap G h x (w_h x) := hwh x hx
    have hlin : cbfMargin f h α_h x + ODE.lieDerivMap G h x (dcpInput w_l w_h x u_l u_h) =
        ODE.lieDerivMap G h x (w_h x) * u_h +
          (cbfMargin f h α_h x + ODE.lieDerivMap G h x (w_l x) * u_l) := by
      simp only [dcpInput_apply, map_add, map_smul, smul_eq_mul]; ring
    rw [hlin, scalar_lcp_iff_of_pos hd]; dsimp only [u_h]
    rw [dcpClosedFormUh_def, max_neg_div_eq_max_div hd]

/-- For any `uBar_l`, the CLF-CBF-DCP control input with `dcpClosedFormUh` belongs to
`cbfInputSet f G h α_h x` whenever `0 < ODE.lieDerivMap G h x (w_h x)`. -/
theorem dcpAlt_mem_cbfInputSet {x : EuclideanSpace ℝ (Fin n)} {uBar_l : ℝ}
    (hwh : 0 < ODE.lieDerivMap G h x (w_h x)) :
    dcpInput w_l w_h x uBar_l (dcpClosedFormUh f G h α_h w_l w_h x uBar_l) ∈
      cbfInputSet f G h α_h x := by
  rw [mem_cbfInputSet_iff, dcpInput_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hle : -((cbfMargin f h α_h x + ODE.lieDerivMap G h x (w_l x) * uBar_l) /
      ODE.lieDerivMap G h x (w_h x)) ≤ dcpClosedFormUh f G h α_h w_l w_h x uBar_l := by
    rw [dcpClosedFormUh_def]; exact le_max_left _ 0
  have hmul := mul_le_mul_of_nonneg_right hle hwh.le
  rw [neg_mul, div_mul_cancel₀ _ hwh.ne', cbfMargin_apply] at hmul; linarith

/-- At the origin `0`, when `f 0 = 0`, the alternative CLF-CBF-DCP control input belongs to
`cbfInputSet f G h α_h 0` under the CLF and regular CBF hypotheses. -/
theorem dcpAlt_mem_cbfInputSet_zero (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h) (hf0 : f 0 = 0) :
    dcpInput w_l w_h 0 (dcpAltUl f G V α_l w_l 0)
        (dcpClosedFormUh f G h α_h w_l w_h 0 (dcpAltUl f G V α_l w_l 0)) ∈
      cbfInputSet f G h α_h 0 := by
  obtain ⟨_, _, _, _, hV_pd, hα_l, _⟩ := isCLF_iff.mp hCLF
  obtain ⟨_, hCBF, hh0_pos, _⟩ := isRegularCBFOn_iff.mp hReg
  have hFl0 : clfMargin f V α_l 0 = 0 := by
    rw [clfMargin_apply, Dynamics.lieDeriv_def, hf0, map_zero,
      (ODE.isPositiveDefiniteOn_iff.mp hV_pd).1, hα_l.map_zero, add_zero]
  have hul0 : dcpAltUl f G V α_l w_l 0 = 0 := by
    rw [dcpAltUl_def, hFl0, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl 0)]
  have hFh0 : 0 < cbfMargin f h α_h 0 := by
    rw [cbfMargin_apply, Dynamics.lieDeriv_def, hf0, map_zero, zero_add]
    exact (isCBF_iff.mp hCBF).2.1.pos_of_pos hh0_pos
  rw [hul0, mem_cbfInputSet_iff, dcpInput_apply, zero_smul, zero_add, map_smul, smul_eq_mul,
    dcpClosedFormUh_def, mul_zero, add_zero]
  set d : ℝ := ODE.lieDerivMap G h 0 (w_h 0)
  have hge : 0 ≤ cbfMargin f h α_h 0 + max (-(cbfMargin f h α_h 0 / d)) 0 * d := by
    rcases le_or_gt 0 d with hd | hd
    · rw [max_eq_right (neg_nonpos.mpr (div_nonneg hFh0.le hd)), zero_mul, add_zero]; exact hFh0.le
    · rw [max_eq_left (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hFh0.le hd.le)),
        neg_mul, div_mul_cancel₀ _ hd.ne, add_neg_cancel]
  rw [cbfMargin_apply] at hge ⊢; linarith

/-- Forward invariance of `Dynamics.safeSet h` along any trajectory of the alternative CLF-CBF-DCP
closed-loop system remaining in `D` on `(a, b)`. -/
theorem dcpAlt_safeSet_forward_invariant (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h) (hf0 : f 0 = 0)
    (hwh : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y (w_h y))
    {a b : ℝ} (hab : a ≤ b) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hxCont : ContinuousOn x (Icc a b)) (hxa : x a ∈ Dynamics.safeSet h)
    (hxD : ∀ t ∈ Ioo a b, x t ∈ D)
    (hxDeriv : ∀ t ∈ Ioo a b, HasDerivAt x (f (x t) + G (x t)
        (dcpInput w_l w_h (x t) (dcpAltUl f G V α_l w_l (x t))
          (dcpClosedFormUh f G h α_h w_l w_h (x t) (dcpAltUl f G V α_l w_l (x t))))) t) :
    ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet h := by
  obtain ⟨hh_c1, hα_h, _⟩ := isCBF_iff.mp (isRegularCBFOn_iff.mp hReg).2.1
  let u : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ dcpInput w_l w_h (x t)
    (dcpAltUl f G V α_l w_l (x t))
    (dcpClosedFormUh f G h α_h w_l w_h (x t) (dcpAltUl f G V α_l w_l (x t)))
  refine Dynamics.mem_safeSet_of_cbfCondition (f := fun y v ↦ f y + G y v) (dBar := 0)
    (d := fun _ ↦ 0) (u := u) hab (isExtendedClassK_dynamics_of_ode hα_h) hxCont
    hh_c1.continuous.continuousOn hxa
    (fun t ht ↦ by simpa only [add_zero] using hxDeriv t ht)
    (fun t _ ↦ hh_c1.differentiable one_ne_zero (x t)) (fun _ _ ↦ by simp) fun t ht ↦ ?_
  have hmem : u t ∈ cbfInputSet f G h α_h (x t) := by
    by_cases h0 : x t = 0
    · dsimp only [u]; rw [h0]; exact dcpAlt_mem_cbfInputSet_zero hCLF hReg hf0
    · exact dcpAlt_mem_cbfInputSet (hwh (x t) ⟨hxD t ht, h0⟩)
  rw [mem_cbfInputSet_iff] at hmem
  rw [Dynamics.cbfCondition_apply, mul_zero, sub_zero, Dynamics.lieDeriv_def, map_add,
    ← Dynamics.lieDeriv_def, ← ContinuousLinearMap.comp_apply, ← ODE.lieDerivMap_apply]; linarith

/-- Local Lipschitz continuity of the modified CLF-CBF-DCP closed-loop vector field
`dcpModifiedClosedLoop` on `D \ {0}` when `w_p` is orthogonal to `ODE.lieDerivMap G h` and
locally Lipschitz on `D \ {0}`. -/
theorem dcpModifiedClosedLoop_locallyLipschitzOn (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h) (hf_lip : LocallyLipschitz f)
    (hG_lip : LocallyLipschitz G) (hRegLip : IsDcpLipschitzRegular D V h α_l α_h)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0)
    (hwp_lip : LocallyLipschitzOn (D \ {0}) w_p) (k : ℝ) :
    LocallyLipschitzOn (D \ {0}) (fun x ↦ dcpModifiedClosedLoop f G V h α_l α_h w_p x k) := by
  have hD0_open : IsOpen (D \ {0}) := (isCLF_iff.mp hCLF).1.sdiff isClosed_singleton
  have hwl_lip := naiveWl_locallyLipschitzOn hG_lip hRegLip
  have hwh_lip := modifiedWh_locallyLipschitzOn hG_lip hRegLip hwp_lip k
  have hwh_sign : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y (modifiedWh G h w_p y k) :=
    fun y hy ↦ by
      rw [modifiedWh_apply, map_add, map_smul, hwp_orth y hy, smul_zero, add_zero,
        lieDerivMap_lieDerivGVec]
      exact sq_pos_of_pos (norm_pos_iff.mpr (hReg.lieDerivGVec_ne_zero hy.1))
  obtain ⟨hul_lip, huh_lip⟩ := thm_dcp_control_locallyLipschitz hCLF
    (isCBF_iff.mp (isRegularCBFOn_iff.mp hReg).2.1).1 hf_lip hG_lip hRegLip hE
    (fun _ _ hGne ↦ naiveWl_sign G V hGne) hwh_sign hwl_lip hwh_lip
  rw [locallyLipschitzOn_open_iff hD0_open]; intro x hx
  rw [show (fun y ↦ dcpModifiedClosedLoop f G V h α_l α_h w_p y k) = fun y ↦
      f y + G y (dcpClosedFormUl f G V α_l (naiveWl G V) y • naiveWl G V y +
        dcpClosedFormUh f G h α_h (naiveWl G V) (fun z ↦ modifiedWh G h w_p z k) y
          (dcpClosedFormUl f G V α_l (naiveWl G V) y) • modifiedWh G h w_p y k) from
    funext fun y ↦ by rw [dcpModifiedClosedLoop_def, dcpInput_apply,
      dcpClosedFormUl_eq_dcpAltUl]]
  exact (hf_lip.locallyLipschitzAt x).add
    (locallyLipschitzAt_clm_apply (hG_lip.locallyLipschitzAt x)
      ((locallyLipschitzAt_smul
          (locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hul_lip hx)
          (locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hwl_lip hx)).add
        (locallyLipschitzAt_smul
          (locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open huh_lip hx)
          (locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open hwh_lip hx))))

/-- Local existence and uniqueness of trajectories of the modified CLF-CBF-DCP closed-loop
system around every `x₀ ∈ D \ {0}` when `w_p` is orthogonal to `ODE.lieDerivMap G h` and
locally Lipschitz on `D \ {0}`. -/
theorem dcpModifiedClosedLoop_exists_unique_ode (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h) (hf_lip : LocallyLipschitz f)
    (hG_lip : LocallyLipschitz G) (hRegLip : IsDcpLipschitzRegular D V h α_l α_h)
    (hE : ∀ y ∈ clfNullMarginSet f V α_l D, ODE.lieDerivMap G V y ≠ 0)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0)
    (hwp_lip : LocallyLipschitzOn (D \ {0}) w_p) (k : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D \ {0}) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ D \ {0} ∧
      ∃ T > 0, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        x 0 = x₀ ∧
        (∀ t ∈ Icc (0 : ℝ) T, x t ∈ U) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt x (dcpModifiedClosedLoop f G V h α_l α_h w_p (x t) k)
            (Icc (0 : ℝ) T) t) ∧
        ∀ x' : ℝ → EuclideanSpace ℝ (Fin n),
          x' 0 = x₀ → (∀ t ∈ Icc (0 : ℝ) T, x' t ∈ U) →
          (∀ t ∈ Icc (0 : ℝ) T,
            HasDerivWithinAt x' (dcpModifiedClosedLoop f G V h α_l α_h w_p (x' t) k)
              (Icc (0 : ℝ) T) t) →
          EqOn x' x (Icc (0 : ℝ) T) := by
  have hD0_open : IsOpen (D \ {0}) := (isCLF_iff.mp hCLF).1.sdiff isClosed_singleton
  have hlip_at : LocallyLipschitzAt
      (fun x ↦ dcpModifiedClosedLoop f G V h α_l α_h w_p x k) x₀ :=
    locallyLipschitzAt_of_locallyLipschitzOn_open hD0_open
      (dcpModifiedClosedLoop_locallyLipschitzOn hCLF hReg hf_lip hG_lip hRegLip hE
        hwp_orth hwp_lip k) hx₀
  obtain ⟨K, s, hs, hKs⟩ := locallyLipschitzAt_iff.mp hlip_at
  obtain ⟨W, hWs, hW_open, hx₀W⟩ := _root_.mem_nhds_iff.mp hs
  let U : Set (EuclideanSpace ℝ (Fin n)) := W ∩ (D \ {0})
  have hU_open : IsOpen U := hW_open.inter hD0_open
  obtain ⟨T, hT_pos, x, hx0, hx_memU, hx_deriv, hx_uniq⟩ := exists_unique_local_ode_solution
    hU_open ⟨hx₀W, hx₀⟩ (hKs.mono fun _ hy ↦ hWs hy.1)
  exact ⟨U, hU_open, ⟨hx₀W, hx₀⟩, inter_subset_right, T, hT_pos, x, hx0, hx_memU, hx_deriv,
    hx_uniq⟩

/-- Forward invariance of `Dynamics.safeSet h` along any trajectory of the modified
CLF-CBF-DCP closed-loop system remaining in `D` on `(a, b)` when `w_p` is orthogonal to
`ODE.lieDerivMap G h` on `D \ {0}`. -/
theorem dcpModifiedClosedLoop_safeSet_forward_invariant (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h) (hf0 : f 0 = 0)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0) (k : ℝ)
    {a b : ℝ} (hab : a ≤ b) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hxCont : ContinuousOn x (Icc a b)) (hxa : x a ∈ Dynamics.safeSet h)
    (hxD : ∀ t ∈ Ioo a b, x t ∈ D)
    (hxDeriv : ∀ t ∈ Ioo a b,
      HasDerivAt x (dcpModifiedClosedLoop f G V h α_l α_h w_p (x t) k) t) :
    ∀ t ∈ Icc a b, x t ∈ Dynamics.safeSet h := by
  have hwh : ∀ y ∈ D \ {0}, 0 < ODE.lieDerivMap G h y (modifiedWh G h w_p y k) :=
    fun y hy ↦ by
      rw [modifiedWh_apply, map_add, map_smul, hwp_orth y hy, smul_zero, add_zero,
        lieDerivMap_lieDerivGVec]
      exact sq_pos_of_pos (norm_pos_iff.mpr (hReg.lieDerivGVec_ne_zero hy.1))
  refine dcpAlt_safeSet_forward_invariant (w_l := naiveWl G V) hCLF hReg hf0 hwh hab hxCont hxa hxD
    fun t ht ↦ ?_
  simpa only [dcpModifiedClosedLoop_def] using hxDeriv t ht

end LcpAndMainTheorem

section Counterexample

private def ceInput (_ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
private noncomputable def ceV (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2
private def ceH (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 + 1
private def ceE0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
private def ceWl (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := -x
private noncomputable def ceWh (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (if x 0 < -4 then (1 : ℝ) else 2) • ceE0

/-- Explicit counterexample showing that state-dependent directions require local Lipschitz
regularity for local Lipschitz continuity of the closed-form CLF-CBF-DCP controller: all CLF,
regular CBF, gradient/comparison Lipschitz, zero-margin, and strict sign hypotheses hold, yet a
discontinuous positive factor in `w_h` creates a jump discontinuity in `dcpClosedFormUh`. -/
theorem counterexample_thm1_discontinuous_direction :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (3 : ℝ) • x
    let G : EuclideanSpace ℝ (Fin 1) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 + 1
    let w_l : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
    let w_h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (if x 0 < -4 then (1 : ℝ) else 2) • WithLp.toLp 2 ![(1 : ℝ)]
    IsCLF f G univ V id ∧ IsRegularCBFOn f G univ h id ∧ f 0 = 0 ∧
      LocallyLipschitz f ∧ LocallyLipschitz G ∧ IsDcpLipschitzRegular univ V h id id ∧
      (∀ y ∈ clfNullMarginSet f V id univ, ODE.lieDerivMap G V y ≠ 0) ∧
      (∀ y ∈ univ \ {0}, ODE.lieDerivMap G V y ≠ 0 → 0 < -ODE.lieDerivMap G V y (w_l y)) ∧
      LocallyLipschitzOn (univ \ {0}) w_l ∧
      (∀ y ∈ univ \ {0}, 0 < ODE.lieDerivMap G h y (w_h y)) ∧
      ¬ ContinuousAt
        (fun x ↦ dcpClosedFormUh f G h id w_l w_h x (dcpClosedFormUl f G V id w_l x))
        (WithLp.toLp 2 ![-4]) ∧
      ¬ LocallyLipschitzOn (univ \ {0})
        (fun x ↦ dcpClosedFormUh f G h id w_l w_h x (dcpClosedFormUl f G V id w_l x)) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (3 : ℝ) • x
  change IsCLF f ceInput univ ceV id ∧ IsRegularCBFOn f ceInput univ ceH id ∧ f 0 = 0 ∧
    LocallyLipschitz f ∧ LocallyLipschitz ceInput ∧ IsDcpLipschitzRegular univ ceV ceH id id ∧
    (∀ y ∈ clfNullMarginSet f ceV id univ, ODE.lieDerivMap ceInput ceV y ≠ 0) ∧
    (∀ y ∈ univ \ {0}, ODE.lieDerivMap ceInput ceV y ≠ 0 →
      0 < -ODE.lieDerivMap ceInput ceV y (ceWl y)) ∧
    LocallyLipschitzOn (univ \ {0}) ceWl ∧
    (∀ y ∈ univ \ {0}, 0 < ODE.lieDerivMap ceInput ceH y (ceWh y)) ∧
    ¬ ContinuousAt (fun x ↦ dcpClosedFormUh f ceInput ceH id ceWl ceWh x
        (dcpClosedFormUl f ceInput ceV id ceWl x)) (WithLp.toLp 2 ![-4]) ∧
    ¬ LocallyLipschitzOn (univ \ {0}) (fun x ↦ dcpClosedFormUh f ceInput ceH id ceWl ceWh x
        (dcpClosedFormUl f ceInput ceV id ceWl x))
  have hfdV : ∀ x, fderiv ℝ ceV x = innerSL ℝ x := fun x ↦ by
    have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * inner ℝ (id y) (id y)) = ceV :=
      funext fun y ↦ by simp [ceV]
    rw [heq] at h1; exact (h1.congr_fderiv (by ext v; simp [real_inner_comm x v]; ring)).fderiv
  have hfdh : ∀ x, fderiv ℝ ceH x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := fun x ↦ by
    have h1 : HasFDerivAt ceH (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) + 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.add (hasFDerivAt_const (1 : ℝ) x)
    rw [add_zero] at h1; exact h1.fderiv
  have hGV : ∀ x u, ODE.lieDerivMap ceInput ceV x u = inner ℝ x u := fun x u ↦ by
    rw [ODE.lieDerivMap_apply, ContinuousLinearMap.comp_apply, hfdV]; simp [ceInput]
  have hGh : ∀ x u, ODE.lieDerivMap ceInput ceH x u = u 0 := fun x u ↦ by
    rw [ODE.lieDerivMap_apply, ContinuousLinearMap.comp_apply, hfdh]; simp [ceInput]
  have hfV : ∀ x, Dynamics.lieDeriv f ceV x = 3 * ‖x‖ ^ 2 := fun x ↦ by
    rw [Dynamics.lieDeriv_def, hfdV, innerSL_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hfh : ∀ x, Dynamics.lieDeriv f ceH x = 3 * x 0 := fun x ↦ by
    rw [Dynamics.lieDeriv_def, hfdh, map_smul, smul_eq_mul]; rfl
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin 1), inner ℝ x y = x 0 * y 0 := fun x y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
  have hCLF : IsCLF f ceInput univ ceV id := by
    refine isCLF_iff.mpr ⟨isOpen_univ, isConnected_univ, mem_univ _,
      contDiff_const.mul (contDiff_norm_sq ℝ),
      ODE.isPositiveDefiniteOn_iff.mpr ⟨by simp [ceV], fun x _ hx0 ↦ by
        have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0); dsimp [ceV]; linarith⟩,
      ODE.isClassK_id, fun x _ ↦ ?_⟩
    simp_rw [hGV]; refine iInf_affine_le_iff.mpr ⟨(-4 : ℝ) • x, ?_⟩
    rw [hfV, inner_smul_right, real_inner_self_eq_norm_sq, id_eq, ceV]; nlinarith [sq_nonneg ‖x‖]
  have hReg : IsRegularCBFOn f ceInput univ ceH id := by
    refine isRegularCBFOn_iff.mpr ⟨subset_univ _,
      isCBF_iff.mpr ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.add contDiff_const,
        ODE.isExtendedClassK_id, fun x _ ↦ ?_⟩,
      by change (0 : ℝ) + 1 > 0; norm_num, fun x _ h0 ↦ ?_⟩
    · have heq : ∀ u, ODE.lieDerivMap ceInput ceH x u = inner ℝ ceE0 u := fun u ↦ by
        rw [hGh, hinner]; simp [ceE0]
      simp_rw [heq]; refine le_iSup_affine_iff.mpr ⟨(-(4 * x 0 + 1)) • ceE0, ?_⟩
      rw [hfh, inner_smul_right, hinner, id_eq, ceH]; simp [ceE0]; linarith
    · have hv := DFunLike.congr_fun h0 ceE0
      rw [hGh, zero_apply] at hv; change (1 : ℝ) = 0 at hv; norm_num at hv
  have hf_lip : LocallyLipschitz f :=
    LipschitzWith.locallyLipschitz (K := 3) (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]; dsimp [f]; rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      norm_num)
  have hgradV : gradient ceV = id := funext fun x ↦ ext_inner_right ℝ fun v ↦ by
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfdV, innerSL_apply_apply, id_eq]
  have hgradh : gradient ceH = fun _ ↦ ceE0 := funext fun x ↦ ext_inner_right ℝ fun v ↦ by
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfdh, hinner]; simp [ceE0]
  have hRegLip : IsDcpLipschitzRegular univ ceV ceH id id := isDcpLipschitzRegular_iff.mpr
    ⟨by rw [hgradV]; exact LipschitzWith.id.locallyLipschitz.locallyLipschitzOn,
      by rw [hgradh]; exact (LipschitzWith.const ceE0).locallyLipschitz.locallyLipschitzOn,
      LipschitzWith.id.locallyLipschitz.locallyLipschitzOn, LipschitzWith.id.locallyLipschitz⟩
  have hE : ∀ y ∈ clfNullMarginSet f ceV id univ, ODE.lieDerivMap ceInput ceV y ≠ 0 := by
    intro y hy h0; have hv := DFunLike.congr_fun h0 y
    rw [hGV, real_inner_self_eq_norm_sq, zero_apply] at hv
    exact (mem_clfNullMarginSet_iff.mp hy).1.2 (norm_eq_zero.mp (sq_eq_zero_iff.mp hv))
  have hwl : ∀ y ∈ univ \ {0}, ODE.lieDerivMap ceInput ceV y ≠ 0 →
      0 < -ODE.lieDerivMap ceInput ceV y (ceWl y) := fun y hy _ ↦ by
    rw [hGV, ceWl, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hy.2)
  have hwh : ∀ y ∈ univ \ {0}, 0 < ODE.lieDerivMap ceInput ceH y (ceWh y) := fun y _ ↦ by
    rw [hGh, ceWh, PiLp.smul_apply, smul_eq_mul]
    change 0 < (if y 0 < -4 then (1 : ℝ) else 2) * 1; split_ifs <;> norm_num
  let u_h := fun x ↦ dcpClosedFormUh f ceInput ceH id ceWl ceWh x
    (dcpClosedFormUl f ceInput ceV id ceWl x)
  let p : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t]
  have hp_norm : ∀ t : ℝ, ‖p t‖ ^ 2 = t ^ 2 := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [p, Real.norm_eq_abs, sq_abs]
  have hp_ul : ∀ t : ℝ, t < 0 → dcpClosedFormUl f ceInput ceV id ceWl (p t) = 7 / 2 := by
    intro t ht
    have hFl : clfMargin f ceV id (p t) = (7 / 2 : ℝ) * t ^ 2 := by
      rw [clfMargin_apply, hfV, id_eq, ceV, hp_norm]; ring
    have hden : ODE.lieDerivMap ceInput ceV (p t) (ceWl (p t)) = -(t ^ 2) := by
      rw [hGV, ceWl, inner_neg_right, real_inner_self_eq_norm_sq, hp_norm]
    rw [dcpClosedFormUl_def, ite_eq_left_iff.mpr fun hnot ↦
      absurd (by rw [hFl]; positivity : 0 ≤ clfMargin f ceV id (p t)) hnot, hFl, hden]
    have ht_ne : t ≠ 0 := ht.ne; field_simp [ht_ne]
  have hp_uh_at : u_h (p (-4)) = 1 / 2 := by
    dsimp only [u_h]; rw [dcpClosedFormUh_def, hp_ul (-4) (by norm_num), cbfMargin_apply, hfh,
      id_eq, ceH, hGh, hGh, ceWl, ceWh, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    change max (-((3 * (-4) + (-4 + 1) + -(-4) * (7 / 2 : ℝ)) /
      ((if (-4 : ℝ) < -4 then (1 : ℝ) else 2) * 1))) 0 = 1 / 2; norm_num
  have hp_uh_lt : ∀ t : ℝ, t < -4 → u_h (p t) = -((1 / 2 : ℝ) * t + 1) := by
    intro t ht; dsimp only [u_h]
    rw [dcpClosedFormUh_def, hp_ul t (by linarith), cbfMargin_apply, hfh, id_eq, ceH, hGh, hGh,
      ceWl, ceWh, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    change max (-((3 * t + (t + 1) + -t * (7 / 2 : ℝ)) /
      ((if t < -4 then (1 : ℝ) else 2) * 1))) 0 = _
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot, one_mul, div_one]
    have hval : -(3 * t + (t + 1) + -t * (7 / 2 : ℝ)) = -((1 / 2 : ℝ) * t + 1) := by ring
    rw [hval, max_eq_left (by linarith)]
  have hnot_cont : ¬ ContinuousAt u_h (p (-4)) := by
    intro hcont
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (hcont.preimage_mem_nhds (Iio_mem_nhds (by rw [hp_uh_at]; norm_num : u_h (p (-4)) < 3 / 4)))
    have hdist : dist (p (-4 - r / 2)) (p (-4)) < r := by
      rw [dist_eq_norm]
      have hsq : ‖p (-4 - r / 2) - p (-4)‖ ^ 2 = (r / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [p, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        change ((-4 - r / 2) - (-4)) ^ 2 = (r / 2) ^ 2; ring
      nlinarith [norm_nonneg (p (-4 - r / 2) - p (-4))]
    have hlt : u_h (p (-4 - r / 2)) < 3 / 4 := hball hdist
    rw [hp_uh_lt (-4 - r / 2) (by linarith)] at hlt; linarith
  have hnot_lip : ¬ LocallyLipschitzOn (univ \ {0}) u_h := by
    intro hlip
    have hmem : p (-4) ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))) \ {0} :=
      ⟨mem_univ _, fun h0 ↦ by
        have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
        change (-4 : ℝ) = 0 at hval; norm_num at hval⟩
    exact hnot_cont (locallyLipschitzAt_of_locallyLipschitzOn_open
      (isOpen_univ.sdiff isClosed_singleton) hlip hmem).continuousAt
  exact ⟨hCLF, hReg, smul_zero (3 : ℝ), hf_lip, (LipschitzWith.const _).locallyLipschitz, hRegLip,
    hE, hwl, LipschitzWith.id.neg.locallyLipschitz.locallyLipschitzOn, hwh, hnot_cont, hnot_lip⟩

end Counterexample

end Papers.arxiv_2210_01978
