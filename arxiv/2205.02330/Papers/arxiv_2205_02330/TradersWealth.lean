module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Angiuli, Nils Detering, Jean-Pierre
   Fouque, Mathieu Laurière, Jimin Lin, "Reinforcement Learning Algorithm for Mixed Mean Field
   Control Games", arXiv:2205.02330 (v1), https://arxiv.org/abs/2205.02330. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.ItoProcess

/-!
# Finite-Player Self-Financing Portfolio Wealth Objective for the Trader's Game

This module formalizes the finite-player self-financing portfolio wealth dynamic, expected cost
objective rewrite, and non-degenerate multi-Brownian witness from Section 5.2 of Angiuli,
Detering, Fouque, Laurière, and Lin (`arXiv:2205.02330v1`):

1. **Self-financing portfolio wealth**: `traderPortfolioWealth K X S t ω = K t ω + X t ω * S t ω`.
2. **Expected wealth increment**: `integral_traderPortfolioWealth_sub` applies multi-dimensional Itô
   integration by parts across pairwise cross-orthogonal Brownian motions `(W^{m,n}, W^0)` to show
   $\mathbb{E}[V_T] - \mathbb{E}[V_0] = \mathbb{E}[\int_0^T (-c_\alpha(\alpha_t) + X_t
   \bar{h}_t)\,dt]$.
3. **Finite-player trader objective rewrite**: `traderFiniteObjective_eq` deduces that when
   $\mathbb{E}[V_0] = 0$, the liquidation-plus-terminal-wealth objective
   $\mathbb{E}[\int_0^T c_X(\bar{X}_t)\,dt + g(X_T) - V_T]$ equals
   $\mathbb{E}[\int_0^T (c_X(\bar{X}_t) + c_\alpha(\alpha_t) - X_t \bar{h}_t)\,dt + g(X_T)]$.
4. **Non-degenerate intended-domain witness**: `traderWealth_nondegenerate_witness` instantiates
   `integral_traderPortfolioWealth_sub` and `traderFiniteObjective_eq` on `MultiWienerSpace (Fin 2)`
   with nonzero trading rate, volatility, and price impact and vanishing initial expected wealth.

## Main declarations

* `Papers.arxiv_2205_02330.traderPortfolioWealth`,
  `Papers.arxiv_2205_02330.traderPortfolioWealth_def`,
  `Papers.arxiv_2205_02330.traderPortfolioWealth_apply`
* `Papers.arxiv_2205_02330.integral_traderPortfolioWealth_sub`
* `Papers.arxiv_2205_02330.traderFiniteObjective_eq`
* `Papers.arxiv_2205_02330.traderWealth_nondegenerate_witness`

## Source correspondence

* `main.tex` (`arXiv:2205.02330v1`):
  *  (Section 5.2, lines 540–556): finite-player self-financing portfolio
    wealth identity $V_t^{m,n} = K_t^{m,n} + X_t^{m,n} S_t$ and trader objective expectation
    rewrite.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02330

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

section FinitePlayerWealth

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Total self-financing portfolio wealth `V_t = K_t + X_t S_t` of a trader with cash position `K`,
stock inventory `X`, and stock price `S`. -/
def traderPortfolioWealth (K X S : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := K t ω + X t ω * S t ω

/-- Definitional unfolding of `traderPortfolioWealth`. -/
theorem traderPortfolioWealth_def (K X S : ℝ≥0 → Ω → ℝ) :
    traderPortfolioWealth K X S = fun t ω ↦ K t ω + X t ω * S t ω := rfl

/-- Pointwise evaluation of `traderPortfolioWealth`. -/
@[simp, grind =]
theorem traderPortfolioWealth_apply (K X S : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    traderPortfolioWealth K X S t ω = K t ω + X t ω * S t ω := rfl

/-- **Expected self-financing wealth increment** for `L²` multi-Brownian Itô processes `(X, K, S)`
driven by a pair of cross-orthogonal Brownian motions `(W^{m,n}, W^0)` (`ι = Fin 2`, index `0` for
idiosyncratic inventory noise `W^{m,n}` and index `1` for common price noise `W^0`). -/
theorem integral_traderPortfolioWealth_sub
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} {hW : ∀ j : Fin 2, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X K S : ℝ≥0 → Ω → ℝ} {X₀ K₀ S₀ : Ω → ℝ}
    {α cAlphaProc hBar σX σS : ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ α (fun j ↦ if j = 0 then σX else 0))
    (hK : IsMultiItoProcess ℱ W P hW K K₀
      (fun t ω ↦ -(α t ω * S t ω + cAlphaProc t ω)) (fun _ ↦ 0))
    (hS : IsMultiItoProcess ℱ W P hW S S₀ hBar (fun j ↦ if j = 1 then σS else 0))
    (T : ℝ≥0) :
    (∫ ω, traderPortfolioWealth K X S T ω ∂P) - (∫ ω, traderPortfolioWealth K X S 0 ω ∂P) =
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) T, (-cAlphaProc s ω + X s ω * hBar s ω) ∂nnvolume) ∂P := by
  have hK_exp : (∫ ω, K T ω ∂P) - (∫ ω, K 0 ω ∂P) =
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) T,
        (-(α s ω * S s ω + cAlphaProc s ω)) ∂nnvolume) ∂P := by
    have hK0 : ∫ ω, K 0 ω ∂P = ∫ ω, K₀ ω ∂P := integral_congr_ae (hK.zero_ae_eq hW_cont)
    rw [hK.integral_eq hW_cont T, hK0, add_sub_cancel_left]
    have hprod :=
      (TauCeti.BrownianIntegrable.memLp_timeMeasure hK.brownianIntegrable_drift T).integrable
        one_le_two
    have hfub := (integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod)
    simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using hfub
  have hXS_exp : (∫ ω, X T ω * S T ω ∂P) - (∫ ω, X 0 ω * S 0 ω ∂P) =
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) T, (X s ω * hBar s ω + S s ω * α s ω) ∂nnvolume) ∂P := by
    have hXS0 : ∫ ω, X 0 ω * S 0 ω ∂P = ∫ ω, X₀ ω * S₀ ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hX.zero_ae_eq hW_cont, hS.zero_ae_eq hW_cont] with ω h1 h2
      rw [h1, h2]
    rw [hXS0, hX.integral_mul_sub_eq_omega_time hW_cont hW_orth hS T]
    refine integral_congr_ae (.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)
    simp [Fin.sum_univ_two]
  have hK_drift_prod : Integrable
      (Function.uncurry fun s ω ↦ -(α s ω * S s ω + cAlphaProc s ω)) ((timeMeasure T).prod P) :=
    (TauCeti.BrownianIntegrable.memLp_timeMeasure hK.brownianIntegrable_drift T).integrable
      one_le_two
  have hK_drift_int : Integrable (fun ω ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) T, (-(α s ω * S s ω + cAlphaProc s ω)) ∂nnvolume) P := by
    simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
      hK_drift_prod.integral_prod_right
  have hXS_prod : Integrable (fun p : ℝ≥0 × Ω ↦
      X p.1 p.2 * hBar p.1 p.2 + S p.1 p.2 * α p.1 p.2) ((timeMeasure T).prod P) := by
    simpa [Fin.sum_univ_two] using hX.integrable_ibp_integrand hW_cont hS T
  have hXS_drift_int : Integrable (fun ω ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) T, (X s ω * hBar s ω + S s ω * α s ω) ∂nnvolume) P := by
    simpa only [timeMeasure_def, ← nnvolume_def] using hXS_prod.integral_prod_right
  have hV_split :
      (∫ ω, traderPortfolioWealth K X S T ω ∂P) - (∫ ω, traderPortfolioWealth K X S 0 ω ∂P) =
      ((∫ ω, K T ω ∂P) - (∫ ω, K 0 ω ∂P)) +
        ((∫ ω, X T ω * S T ω ∂P) - (∫ ω, X 0 ω * S 0 ω ∂P)) := by
    simp only [traderPortfolioWealth_apply]
    rw [integral_add (f := K T) (g := fun ω ↦ X T ω * S T ω)
        ((hK.memLp_X T).integrable one_le_two) ((hX.memLp_X T).integrable_mul (hS.memLp_X T)),
      integral_add (f := K 0) (g := fun ω ↦ X 0 ω * S 0 ω)
        ((hK.memLp_X 0).integrable one_le_two) ((hX.memLp_X 0).integrable_mul (hS.memLp_X 0))]
    ring
  rw [hV_split, hK_exp, hXS_exp, ← integral_add hK_drift_int hXS_drift_int]
  refine integral_congr_ae ?_
  filter_upwards [hK_drift_prod.prod_left_ae, hXS_prod.prod_left_ae] with ω hω1 hω2
  have hω1' : IntegrableOn (fun s ↦ -(α s ω * S s ω + cAlphaProc s ω))
      (Set.Ioc (0 : ℝ≥0) T) nnvolume := by
    simpa only [IntegrableOn, ← timeMeasure_def, nnvolume_def, Function.uncurry_apply_pair]
      using hω1
  have hω2' : IntegrableOn (fun s ↦ X s ω * hBar s ω + S s ω * α s ω)
      (Set.Ioc (0 : ℝ≥0) T) nnvolume := by
    simpa only [IntegrableOn, ← timeMeasure_def, nnvolume_def] using hω2
  rw [← integral_add hω1' hω2']
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_; ring

/-- **Finite-player trader cost objective rewrite**: when initial wealth vanishes in expectation
(`E[V_0] = 0`, e.g., `V_0 = 0`), replacing `-E[V_T]` in the trader's objective functional via
`integral_traderPortfolioWealth_sub` yields the exact running-plus-terminal cost representation
`E[∫₀ᵀ c_X(X̄_t) dt + g(X_T) - V_T] = E[∫₀ᵀ (c_X(X̄_t) + c_α(α_t) - X_t h̄_t) dt + g(X_T)]`. -/
theorem traderFiniteObjective_eq
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} {hW : ∀ j : Fin 2, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X K S : ℝ≥0 → Ω → ℝ} {X₀ K₀ S₀ : Ω → ℝ}
    {α cAlphaProc hBar σX σS cXProc : ℝ≥0 → Ω → ℝ} {gTerm : Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ α (fun j ↦ if j = 0 then σX else 0))
    (hK : IsMultiItoProcess ℱ W P hW K K₀
      (fun t ω ↦ -(α t ω * S t ω + cAlphaProc t ω)) (fun _ ↦ 0))
    (hS : IsMultiItoProcess ℱ W P hW S S₀ hBar (fun j ↦ if j = 1 then σS else 0))
    (T : ℝ≥0)
    (hV0 : ∫ ω, traderPortfolioWealth K X S 0 ω ∂P = 0)
    (hcX_prod : Integrable (Function.uncurry cXProc) ((timeMeasure T).prod P))
    (hg_int : Integrable gTerm P) :
    ∫ ω, ((∫ s in Set.Ioc (0 : ℝ≥0) T, cXProc s ω ∂nnvolume) + gTerm ω -
        traderPortfolioWealth K X S T ω) ∂P =
      ∫ ω, ((∫ s in Set.Ioc (0 : ℝ≥0) T,
        (cXProc s ω + cAlphaProc s ω - X s ω * hBar s ω) ∂nnvolume) + gTerm ω) ∂P := by
  have hVT_int : Integrable (traderPortfolioWealth K X S T) P :=
    ((hK.memLp_X T).integrable one_le_two).add ((hX.memLp_X T).integrable_mul (hS.memLp_X T))
  have hcX_int : Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) T, cXProc s ω ∂nnvolume) P := by
    simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
      hcX_prod.integral_prod_right
  have hK_drift_prod : Integrable
      (Function.uncurry fun s ω ↦ -(α s ω * S s ω + cAlphaProc s ω)) ((timeMeasure T).prod P) :=
    (TauCeti.BrownianIntegrable.memLp_timeMeasure hK.brownianIntegrable_drift T).integrable
      one_le_two
  have hXS_prod : Integrable (fun p : ℝ≥0 × Ω ↦
      X p.1 p.2 * hBar p.1 p.2 + S p.1 p.2 * α p.1 p.2) ((timeMeasure T).prod P) := by
    simpa [Fin.sum_univ_two] using hX.integrable_ibp_integrand hW_cont hS T
  have hnet_prod : Integrable
      (fun p : ℝ≥0 × Ω ↦ -cAlphaProc p.1 p.2 + X p.1 p.2 * hBar p.1 p.2)
      ((timeMeasure T).prod P) :=
    (hK_drift_prod.add hXS_prod).congr (.of_forall fun ⟨s, ω⟩ ↦ by
      change -(α s ω * S s ω + cAlphaProc s ω) + (X s ω * hBar s ω + S s ω * α s ω) = _; ring)
  have hnet_int : Integrable (fun ω ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) T, (-cAlphaProc s ω + X s ω * hBar s ω) ∂nnvolume) P := by
    simpa only [timeMeasure_def, ← nnvolume_def] using hnet_prod.integral_prod_right
  have hV_eq : ∫ ω, traderPortfolioWealth K X S T ω ∂P =
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) T, (-cAlphaProc s ω + X s ω * hBar s ω) ∂nnvolume) ∂P := by
    linarith [integral_traderPortfolioWealth_sub hW_cont hW_orth hX hK hS T]
  have hrun_ae : (fun ω ↦ (∫ s in Set.Ioc (0 : ℝ≥0) T, cXProc s ω ∂nnvolume) -
      ∫ s in Set.Ioc (0 : ℝ≥0) T, (-cAlphaProc s ω + X s ω * hBar s ω) ∂nnvolume) =ᵐ[P]
      fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (cXProc s ω + cAlphaProc s ω - X s ω * hBar s ω) ∂nnvolume := by
    filter_upwards [hcX_prod.prod_left_ae, hnet_prod.prod_left_ae] with ω hω1 hω2
    have hω1' : IntegrableOn (fun s ↦ cXProc s ω) (Set.Ioc (0 : ℝ≥0) T) nnvolume := by
      simpa only [IntegrableOn, ← timeMeasure_def, nnvolume_def, Function.uncurry_apply_pair]
        using hω1
    have hω2' : IntegrableOn (fun s ↦ -cAlphaProc s ω + X s ω * hBar s ω)
        (Set.Ioc (0 : ℝ≥0) T) nnvolume := by
      simpa only [IntegrableOn, ← timeMeasure_def, nnvolume_def] using hω2
    rw [← integral_sub hω1' hω2']
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_; ring
  have hrun_int : Integrable (fun ω ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (cXProc s ω + cAlphaProc s ω - X s ω * hBar s ω) ∂nnvolume) P :=
    (hcX_int.sub hnet_int).congr hrun_ae
  have hsub_eq := (integral_sub hcX_int hnet_int).symm.trans (integral_congr_ae hrun_ae)
  rw [integral_sub (f := fun ω ↦ (∫ s in Set.Ioc (0 : ℝ≥0) T, cXProc s ω ∂nnvolume) + gTerm ω)
      (g := traderPortfolioWealth K X S T) (hcX_int.add hg_int) hVT_int,
    integral_add hcX_int hg_int, hV_eq, integral_add hrun_int hg_int]
  linarith

end FinitePlayerWealth

/-- **Non-degenerate intended-domain witness** for the finite-player Trader's portfolio wealth
identity and objective rewrite: on the nontrivial two-dimensional Wiener space
`MultiWienerSpace (Fin 2)` carrying cross-orthogonal Brownian motions `(W⁰, W¹)`, with nonzero
horizon `T = 1`, nonzero trading rate `α = 1`, nonzero permanent price impact `h̄ = 1`, nonzero
volatilities `σ_X = σ_S = 1`, nonzero running costs `c_α = 1/2`, `c_X = 1`, quadratic terminal
penalty `g(ω) = (1/2) X_1(ω)²`, and initial cash `K₀ = -1`, `X₀ = S₀ = 1` giving
`E[V₀] = 0`, all hypotheses of `integral_traderPortfolioWealth_sub` and `traderFiniteObjective_eq`
hold simultaneously together with both exact expectation identities. -/
theorem traderWealth_nondegenerate_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 2 → ℝ≥0 → Ω → ℝ)
      (hW : ∀ j : Fin 2, IsFilteredPreBrownianReal ℱ (W j) P)
      (X K S : ℝ≥0 → Ω → ℝ) (X₀ K₀ S₀ : Ω → ℝ)
      (α cAlphaProc hBar σX σS cXProc : ℝ≥0 → Ω → ℝ) (gTerm : Ω → ℝ) (T : ℝ≥0),
      Nontrivial Ω ∧
      (∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      IsCrossOrthogonalBrownian ℱ W P hW ∧
      0 < T ∧
      (∀ t ω, α t ω ≠ 0) ∧
      (∀ t ω, hBar t ω ≠ 0) ∧
      (∀ t ω, σX t ω ≠ 0) ∧
      (∀ t ω, σS t ω ≠ 0) ∧
      (∀ t ω, cAlphaProc t ω ≠ 0) ∧
      (∀ t ω, cXProc t ω ≠ 0) ∧
      IsMultiItoProcess ℱ W P hW X X₀ α (fun j ↦ if j = 0 then σX else 0) ∧
      IsMultiItoProcess ℱ W P hW K K₀
        (fun t ω ↦ -(α t ω * S t ω + cAlphaProc t ω)) (fun _ ↦ 0) ∧
      IsMultiItoProcess ℱ W P hW S S₀ hBar (fun j ↦ if j = 1 then σS else 0) ∧
      ∫ ω, traderPortfolioWealth K X S 0 ω ∂P = 0 ∧
      Integrable (Function.uncurry cXProc) ((timeMeasure T).prod P) ∧
      Integrable gTerm P ∧
      ((∫ ω, traderPortfolioWealth K X S T ω ∂P) -
          (∫ ω, traderPortfolioWealth K X S 0 ω ∂P) =
        ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) T, (-cAlphaProc s ω + X s ω * hBar s ω) ∂nnvolume)
          ∂P) ∧
      (∫ ω, ((∫ s in Set.Ioc (0 : ℝ≥0) T, cXProc s ω ∂nnvolume) + gTerm ω -
          traderPortfolioWealth K X S T ω) ∂P =
        ∫ ω, ((∫ s in Set.Ioc (0 : ℝ≥0) T,
          (cXProc s ω + cAlphaProc s ω - X s ω * hBar s ω) ∂nnvolume) + gTerm ω) ∂P) := by
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let W := multiWienerCoord (κ := Fin 2)
  let hW := fun j : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) j
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  have hW_cont : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have hW_orth : IsCrossOrthogonalBrownian ℱ W P hW :=
    isCrossOrthogonalBrownian_multiWienerCoord
  let T : ℝ≥0 := 1
  let X₀ : Ω → ℝ := fun _ ↦ 1
  let K₀ : Ω → ℝ := fun _ ↦ -1
  let S₀ : Ω → ℝ := fun _ ↦ 1
  let α : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  let cAlphaProc : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1 / 2
  let hBar : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  let σX : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  let σS : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  let cXProc : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 + (t : ℝ) + W 0 t ω
  let S : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 + (t : ℝ) + W 1 t ω
  let aK : ℝ≥0 → Ω → ℝ := fun t ω ↦ -(α t ω * S t ω + cAlphaProc t ω)
  let K : ℝ≥0 → Ω → ℝ := fun t ω ↦ K₀ ω + ∫ s in Set.Ioc (0 : ℝ≥0) t, aK s ω ∂nnvolume
  let gTerm : Ω → ℝ := fun ω ↦ (1 / 2) * (X T ω) ^ 2
  have hbi_const (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hW_lp (j : Fin 2) (t : ℝ≥0) : MemLp (W j t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 2) j (zero_le : (0 : ℝ≥0) ≤ t) 2
  have hW_pred (j : Fin 2) : IsStronglyPredictable ℱ (W j) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (adapted_multiWienerCoord j t).stronglyMeasurable)
      (continuous_multiWienerCoord j)
  have hI_one (j : Fin 2) : (hW j).itoIntegral 1 ≡ᵐ[P] W j :=
    (hW j).itoIntegral_one_indist (hW_cont j)
  have hI_zero (j : Fin 2) : (hW j).itoIntegral 0 ≡ᵐ[P] 0 :=
    (hW j).itoIntegral_zero_indist (hW_cont j)
  have hint_one (t : ℝ≥0) : ∫ _ in Set.Ioc (0 : ℝ≥0) t, (1 : ℝ) ∂nnvolume = (t : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal]
  have hX : IsMultiItoProcess ℱ W P hW X X₀ α (fun j ↦ if j = 0 then σX else 0) := by
    rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const 1,
      (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const.add NNReal.continuous_coe)).add (hW_pred 0),
      .of_forall fun ω ↦ (continuous_const.add NNReal.continuous_coe).add
        (continuous_multiWienerCoord 0 ω),
      fun t ↦ (memLp_const (1 + (t : ℝ))).add (hW_lp 0 t), hbi_const 1,
      fun j ↦ by fin_cases j <;> [exact hbi_const 1; exact hbi_const 0], fun t ↦ ?_⟩
    filter_upwards [(hI_one 0).ae_eq_eval t, (hI_zero 1).ae_eq_eval t] with ω h0 h1
    have h0' : (hW 0).itoIntegral 1 t ω = W 0 t ω := h0
    have h1' : (hW 1).itoIntegral 0 t ω = 0 := h1
    have h_if0 : (if (0 : Fin 2) = 0 then σX else 0) = 1 := ite_eq_left rfl
    have h_if1 : (if (1 : Fin 2) = 0 then σX else 0) = 0 := ite_eq_right (by decide)
    rw [Fin.sum_univ_two, h_if0, h_if1]
    simp only [X, X₀, α, hint_one, h0', h1', add_zero]
  have hS : IsMultiItoProcess ℱ W P hW S S₀ hBar (fun j ↦ if j = 1 then σS else 0) := by
    rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const 1,
      (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const.add NNReal.continuous_coe)).add (hW_pred 1),
      .of_forall fun ω ↦ (continuous_const.add NNReal.continuous_coe).add
        (continuous_multiWienerCoord 1 ω),
      fun t ↦ (memLp_const (1 + (t : ℝ))).add (hW_lp 1 t), hbi_const 1,
      fun j ↦ by fin_cases j <;> [exact hbi_const 0; exact hbi_const 1], fun t ↦ ?_⟩
    filter_upwards [(hI_zero 0).ae_eq_eval t, (hI_one 1).ae_eq_eval t] with ω h0 h1
    have h0' : (hW 0).itoIntegral 0 t ω = 0 := h0
    have h1' : (hW 1).itoIntegral 1 t ω = W 1 t ω := h1
    have h_if0 : (if (0 : Fin 2) = 1 then σS else 0) = 0 := ite_eq_right (by decide)
    have h_if1 : (if (1 : Fin 2) = 1 then σS else 0) = 1 := ite_eq_left rfl
    rw [Fin.sum_univ_two, h_if0, h_if1]
    simp only [S, S₀, hBar, hint_one, h0', h1', zero_add]
  have haK : BrownianIntegrable ℱ P aK := by
    have haK_eq : aK = fun t ω ↦ (-1 : ℝ) * S t ω + (-1 / 2 : ℝ) := by
      ext t ω; simp only [aK, α, cAlphaProc]; ring
    rw [haK_eq]
    exact ((hS.brownianIntegrable hW_cont).const_mul (-1)).add (hbi_const (-1 / 2))
  have hK : IsMultiItoProcess ℱ W P hW K K₀ aK (fun _ ↦ 0) := by
    rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const (-1),
      (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const)).add (isStronglyPredictable_integral_Ioc
        haK.isStronglyPredictable),
      (ae_integrableOn_and_continuous_integral_Ioc haK).mono fun ω hω ↦
        continuous_const.add hω.2,
      fun t ↦ (memLp_const (-1)).add (memLp_and_integral_sq_integral_Ioc_le haK t).1,
      haK, fun _ ↦ hbi_const 0, fun t ↦ ?_⟩
    filter_upwards [(hI_zero 0).ae_eq_eval t, (hI_zero 1).ae_eq_eval t] with ω h0 h1
    have h0' : (hW 0).itoIntegral 0 t ω = 0 := h0
    have h1' : (hW 1).itoIntegral 0 t ω = 0 := h1
    simp only [K, Fin.sum_univ_two, h0', h1', add_zero]
  have hV0 : ∫ ω, traderPortfolioWealth K X S 0 ω ∂P = 0 := by
    have hae : traderPortfolioWealth K X S 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(hW 0).eval_zero_ae_eq_zero, (hW 1).eval_zero_ae_eq_zero] with ω h0 h1
      have h0' : W 0 0 ω = 0 := h0
      have h1' : W 1 0 ω = 0 := h1
      simp [traderPortfolioWealth_apply, K, K₀, X, S, h0', h1']
    rw [integral_congr_ae hae, integral_zero]
  have hcX_prod : Integrable (Function.uncurry cXProc) ((timeMeasure T).prod P) :=
    integrable_const 1
  have hg_int : Integrable gTerm P := (hX.memLp_X T).integrable_sq.const_mul (1 / 2)
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, X, K, S, X₀, K₀, S₀, α, cAlphaProc,
    hBar, σX, σS, cXProc, gTerm, T, hnt, hW_cont, hW_orth, zero_lt_one,
    fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero,
    fun _ _ ↦ one_ne_zero, fun _ _ ↦ by norm_num, fun _ _ ↦ one_ne_zero,
    hX, hK, hS, hV0, hcX_prod, hg_int,
    integral_traderPortfolioWealth_sub hW_cont hW_orth hX hK hS T,
    traderFiniteObjective_eq hW_cont hW_orth hX hK hS T hV0 hcX_prod hg_int⟩

end Papers.arxiv_2205_02330

end
end
