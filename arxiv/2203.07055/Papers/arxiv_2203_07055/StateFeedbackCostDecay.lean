module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07055.StateFeedbackStabilityHelpers

/-!
# One-Block Cost-Decay Inequality for State-Feedback MPC

Isolates the Lyapunov cost-decay estimate `J_L^*(x_{t+n}) ≤ ρ J_L^*(x_t) + (1 - ρ) β(w_max)`
used in the single-block step of Theorem 1 (, Subsection 3.2) of Klöppelt,
Berberich, Allgöwer, and Müller (`arXiv:2203.07055v1`).

## Main declarations

- `TunedParamsSF`: bundled regularization, tightening-bound, and Lyapunov-gain constants for
  Theorem 1.
- `cost_decay_block_sf`: one-block cost-decay inequality comparing the feasible candidate
  objective at `x_{t+n}` against the optimal value at `x_t`.

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`), Subsection 3.2,
Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix
open scoped NNReal

section CostDecaySF

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- Bundled regularization, tightening-bound, and Lyapunov-gain constants for the `n`-step
state-feedback MPC stability proof. -/
structure TunedParamsSF (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (N L : ℕ)
    (hdim : 0 < Fintype.card n) (xMax uMax kBar V_ROA : ℝ) where
  /-- Regularization weight `λ_α ∈ [1, 2]`. -/ lamAlpha : ℝ
  /-- Regularization weight `λ_σ ∈ [1, 2]`. -/ lamSigma : ℝ
  /-- Lower bound `1 ≤ λ_α`. -/ hlaMin : 1 ≤ lamAlpha
  /-- Upper bound `λ_α ≤ 2`. -/ hlaMax : lamAlpha ≤ 2
  /-- Lower bound `1 ≤ λ_σ`. -/ hlsMin : 1 ≤ lamSigma
  /-- Upper bound `λ_σ ≤ 2`. -/ hlsMax : lamSigma ≤ 2
  /-- Quadratic coercivity constant `c_Q > 0` of `Q`. -/ cQ : ℝ
  /-- Positivity of `c_Q`. -/ hcQ_pos : 0 < cQ
  /-- Coercivity of `Q`. -/ hQ_lb : ∀ v : n → ℝ, cQ * (∑ i : n, (v i) ^ 2) ≤ v ⬝ᵥ (Q *ᵥ v)
  /-- Quadratic coercivity constant `c_R > 0` of `R`. -/ cR : ℝ
  /-- Positivity of `c_R`. -/ hcR_pos : 0 < cR
  /-- Coercivity of `R`. -/ hR_lb : ∀ v : m → ℝ, cR * (∑ r : m, (v r) ^ 2) ≤ v ⬝ᵥ (R *ᵥ v)
  /-- Entrywise magnitude bound `C_Q` on `Q`. -/ CQ : ℝ
  /-- Non-negativity of `C_Q`. -/ hCQ_nn : 0 ≤ CQ
  /-- Entrywise bound `|Q i j| ≤ C_Q`. -/ hCQ_entry : ∀ i j, |Q i j| ≤ CQ
  /-- Entrywise magnitude bound `C_R` on `R`. -/ CR : ℝ
  /-- Non-negativity of `C_R`. -/ hCR_nn : 0 ≤ CR
  /-- Entrywise bound `|R i j| ≤ C_R`. -/ hCR_entry : ∀ i j, |R i j| ≤ CR
  /-- Data Hankel conditioning constant `c_{pe} > 0`. -/ cPe : ℝ
  /-- Positivity of `c_{pe}`. -/ hcPe_pos : 0 < cPe
  /-- Deadbeat controllability gain `Γ > 0`. -/ Gamma : ℝ
  /-- Positivity of `Γ`. -/ hGamma_pos : 0 < Gamma
  /-- Deadbeat certificate. -/ hGamma_spec : HasDeadbeatGain (preStabMatrix A B K) B Gamma
  /-- Linear scaling constant `A_U` for `a_{u,k}`. -/ AU : ℝ
  /-- Linear scaling constant `A_α` for `a_{α,k}`. -/ AA : ℝ
  /-- Constant upper bound `A_σ` for `a_{σ,k}`. -/ AS : ℝ
  /-- Linear scaling constant `A_c` for `a_{c,k}`. -/ AC : ℝ
  /-- Linear scaling constant `B_U` for `b_{u,k}`. -/ BU : ℝ
  /-- Linear scaling constant `B_α` for `b_{α,k}`. -/ BA : ℝ
  /-- Constant upper bound `B_σ` for `b_{σ,k}`. -/ BS : ℝ
  /-- Linear scaling constant `B_c` for `b_{c,k}`. -/ BC : ℝ
  /-- Non-negativity of `A_U`. -/ hAU : 0 ≤ AU
  /-- Non-negativity of `A_α`. -/ hAA : 0 ≤ AA
  /-- Non-negativity of `A_σ`. -/ hAS : 0 ≤ AS
  /-- Non-negativity of `A_c`. -/ hAC : 0 ≤ AC
  /-- Non-negativity of `B_U`. -/ hBU : 0 ≤ BU
  /-- Non-negativity of `B_α`. -/ hBA : 0 ≤ BA
  /-- Non-negativity of `B_σ`. -/ hBS : 0 ≤ BS
  /-- Non-negativity of `B_c`. -/ hBC : 0 ≤ BC
  /-- Uniform linear upper bounds on all state/input tightening sequences. -/
  htight_bnd : ∀ (wMax cPe' : ℝ), 0 ≤ wMax → wMax ≤ 1 → 0 ≤ cPe' → cPe' * wMax ≤ 1 →
    ∀ k < (L + 1) * Fintype.card n,
      let dBar := fun j ↦ canonicalDisturbanceBound (preStabMatrix A B K) 1 j * wMax
      aU (Fintype.card n) N L hdim (canonicalPowerBound (preStabMatrix A B K))
          dBar cPe' Gamma xMax k ≤
        AU * (cPe' * wMax) ∧
      aAlpha (Fintype.card n) N L hdim (canonicalPowerBound (preStabMatrix A B K))
          dBar cPe' Gamma xMax k ≤
        AA * wMax ∧
      aSigma (Fintype.card n) N L hdim (canonicalPowerBound (preStabMatrix A B K))
          dBar cPe' Gamma xMax k ≤
        AS ∧
      aC (Fintype.card n) N L hdim (canonicalPowerBound (preStabMatrix A B K))
          dBar cPe' Gamma xMax k ≤
        AC * (wMax + cPe' * wMax) ∧
      bU (Fintype.card n) N L hdim (canonicalPowerBound (preStabMatrix A B K))
          dBar cPe' Gamma xMax kBar k ≤
        BU * (cPe' * wMax) ∧
      bAlpha (Fintype.card n) N L hdim (canonicalPowerBound (preStabMatrix A B K))
          dBar cPe' Gamma xMax kBar k ≤
        BA * wMax ∧
      bSigma (Fintype.card n) N L hdim (canonicalPowerBound (preStabMatrix A B K))
          dBar cPe' Gamma xMax kBar k ≤
        BS ∧
      bC (Fintype.card n) N L hdim (canonicalPowerBound (preStabMatrix A B K))
          dBar cPe' Gamma xMax kBar k ≤
        BC * (wMax + cPe' * wMax)
  /-- Radius `r₀ > 0` of the local deadbeat neighborhood. -/ r0 : ℝ
  /-- Quadratic value upper-bound constant `C_upper > 0`. -/ C_upper : ℝ
  /-- Local deadbeat disturbance threshold `w̄₀ > 0`. -/ wBar0 : ℝ
  /-- Local deadbeat excitation threshold `c̄_{pe,0} > 0`. -/ cPeBar0 : ℝ
  /-- Positivity of `r₀`. -/ hr0_pos : 0 < r0
  /-- Positivity of `C_upper`. -/ hCupper_pos : 0 < C_upper
  /-- Positivity of `w̄₀`. -/ hwBar0_pos : 0 < wBar0
  /-- Positivity of `c̄_{pe,0}`. -/ hcPeBar0_pos : 0 < cPeBar0
  /-- Sublevel-set `ℓ₁` bound `C_α` on `α*(t)`. -/ C_alpha : ℝ
  /-- Formula `C_α`. -/ hC_alpha : C_alpha = Real.sqrt (((N + 1 - L : ℕ) : ℝ) * V_ROA / lamAlpha)
  /-- Sublevel-set `ℓ∞` bound `C_σ` on `σ*(t)`. -/ C_sigma : ℝ
  /-- Formula `C_σ`. -/ hC_sigma : C_sigma = Real.sqrt (V_ROA / lamSigma)
  /-- Unit-disturbance terminal prediction-error coefficient `c_{α,L}`. -/ cAL : ℝ
  /-- Formula for `cAL`. -/
  hcAL : cAL = cAlpha (canonicalPowerBound (preStabMatrix A B K))
    (canonicalDisturbanceBound (preStabMatrix A B K) 1) N L L
  /-- Terminal slack prediction-error coefficient `c_{σ,L}`. -/ cSL : ℝ
  /-- Formula for `cSL`. -/ hcSL : cSL = cSigma (canonicalPowerBound (preStabMatrix A B K)) L
  /-- Scaled terminal state error bound `E_L`. -/ E_L : ℝ
  /-- Formula for `E_L`. -/ hE_L : E_L = cAL * C_alpha + cSL * C_sigma
  /-- Cumulative matrix power bound `ρ_max = ∑_{k=0}^L ρ_{A,k}`. -/ rhoMax : ℝ
  /-- Formula for `rhoMax`. -/
  hrhoMax : rhoMax = (Finset.range (L + 1)).sum (canonicalPowerBound (preStabMatrix A B K))
  /-- Shifted input matrix norm bound `b_max = ‖B‖_∞ + 1`. -/ bMax : ℝ
  /-- Formula for `bMax`. -/ hbMax : bMax = Matrix.maxRowL1Norm B + 1
  /-- Scaled tail state bound `E_tail`. -/ E_tail : ℝ
  /-- Formula for `E_tail`. -/ hE_tail : E_tail = rhoMax * E_L + rhoMax * bMax * (Gamma * E_L)
  /-- Candidate input `ℓ₁` bound `maxNuBound`. -/ maxNuBound : ℝ
  /-- Formula for `maxNuBound`. -/
  hmaxNuBound : maxNuBound = (L : ℝ) * (Fintype.card m : ℝ) * uMax + Gamma * E_L
  /-- Unit-disturbance `N`-step cumulated bound `d_N`. -/ dN : ℝ
  /-- Formula for `dN`. -/ hdN : dN = canonicalDisturbanceBound (preStabMatrix A B K) 1 N
  /-- Unit-disturbance `n`-step cumulated bound `d_n`. -/ dd : ℝ
  /-- Formula `dd`. -/ hdd : dd = canonicalDisturbanceBound (preStabMatrix A B K) 1 (Fintype.card n)
  /-- Candidate multiplier `ℓ₁` scaling constant `maxAlphaBound`. -/ maxAlphaBound : ℝ
  /-- Formula for `maxAlphaBound`. -/
  hmaxAlphaBound : maxAlphaBound =
    cPe * (maxNuBound + (Fintype.card n : ℝ) * xMax + (Fintype.card n : ℝ) * dd)
  /-- Candidate slack `ℓ∞` scaling constant `maxSigmaBound`. -/ maxSigmaBound : ℝ
  /-- Formula for `maxSigmaBound`. -/ hmaxSigmaBound : maxSigmaBound = dN * maxAlphaBound + dd
  /-- Tail state-constraint slack sensitivity `tailSlackX`. -/ tailSlackX : ℝ
  /-- Formula for `tailSlackX`. -/
  htailSlackX : tailSlackX =
    E_tail + AU * maxNuBound + AA * maxAlphaBound + AS * maxSigmaBound + 2 * AC
  /-- Tail input-constraint slack sensitivity `tailSlackU`. -/ tailSlackU : ℝ
  /-- Formula for `tailSlackU`. -/
  htailSlackU : tailSlackU =
    Gamma * E_L + BU * maxNuBound + BA * maxAlphaBound + BS * maxSigmaBound + 2 * BC +
      kBar * E_tail
  /-- One-block Lyapunov decay parameter `κ ∈ (0, 1/2]`. -/ kappa : ℝ
  /-- Formula for `κ`. -/ hkappa : kappa = min (1 / 2) (min (cQ / C_upper) (cQ * r0 ^ 2 / V_ROA))
  /-- Positivity of `κ`. -/ hkappa_pos : 0 < kappa
  /-- Upper bound `κ ≤ 1/2`. -/ hkappa_le : kappa ≤ 1 / 2
  /-- Exponential contraction rate `ρ = 1 - κ / 2`. -/ rho : ℝ
  /-- Formula for `ρ`. -/ hrho : rho = 1 - kappa / 2
  /-- Cumulative prediction-error multiplier coefficient `c_{α,max}`. -/ cAmax : ℝ
  /-- Formula for `cAmax`. -/
  hcAmax : cAmax = (Finset.range (L + 1)).sum fun k ↦
    cAlpha (canonicalPowerBound (preStabMatrix A B K))
      (canonicalDisturbanceBound (preStabMatrix A B K) 1) N L k
  /-- Cumulative prediction-error slack coefficient `c_{σ,max}`. -/ cSmax : ℝ
  /-- Formula for `cSmax`. -/
  hcSmax : cSmax = (Finset.range (L + 1)).sum fun k ↦
    cSigma (canonicalPowerBound (preStabMatrix A B K)) k
  /-- Horizon-scaled quadratic stage-cost Lipschitz constant `K_stage`. -/ K_stage : ℝ
  /-- Formula for `K_stage`. -/ hK_stage : K_stage = (L : ℝ) * ((Fintype.card n : ℝ) ^ 2 * CQ)
  /-- Young inequality parameter `ε₁ > 0` for `α*` prediction error. -/ eps1 : ℝ
  /-- Formula for `ε₁`. -/
  heps1 : eps1 = kappa / (8 * (K_stage * cAmax * xMax * ((N + 1 - L : ℕ) : ℝ) + 1))
  /-- Young inequality parameter `ε₂ > 0` for `σ*` prediction error. -/ eps2 : ℝ
  /-- Formula for `ε₂`. -/ heps2 : eps2 = kappa / (8 * (K_stage * cSmax * xMax + 1))
  /-- Tail stage-cost contraction coefficient `C_tail_coef`. -/ C_tail_coef : ℝ
  /-- Formula for `C_tail_coef`. -/
  hC_tail_coef : C_tail_coef =
    (Fintype.card n : ℝ) * (2 * (Fintype.card m : ℝ) ^ 2 * CR * Gamma ^ 2 +
      2 * (Fintype.card n : ℝ) ^ 2 * CQ * (rhoMax * (1 + bMax * Gamma)) ^ 2) *
      (cAL ^ 2 * ((N + 1 - L : ℕ) : ℝ) / lamAlpha + cSL ^ 2 / lamSigma)
  /-- Candidate `α` regularization coefficient `C_reg_alpha`. -/ C_reg_alpha : ℝ
  /-- Formula for `C_reg_alpha`. -/ hC_reg_alpha : C_reg_alpha = lamAlpha * maxAlphaBound ^ 2
  /-- Candidate `σ` regularization coefficient `C_reg_sigma`. -/ C_reg_sigma : ℝ
  /-- Formula for `C_reg_sigma`. -/
  hC_reg_sigma : C_reg_sigma = lamSigma * ((L + 1) * Fintype.card n : ℝ) * maxSigmaBound ^ 2
  /-- Squared prediction-error stage-cost constant `C_err_sq`. -/ C_err_sq : ℝ
  /-- Formula for `C_err_sq`. -/
  hC_err_sq : C_err_sq =
    3 * K_stage * (cAmax ^ 2 * ((N + 1 - L : ℕ) : ℝ) * V_ROA / lamAlpha +
      cSmax ^ 2 * V_ROA / lamSigma + dd ^ 2)
  /-- Cross-term Young stage-cost constant `C_young`. -/ C_young : ℝ
  /-- Formula for `C_young`. -/
  hC_young : C_young =
    K_stage * xMax * (cAmax * (((N + 1 - L : ℕ) : ℝ) / eps1) + cSmax * (1 / eps2) + 2 * dd)
  /-- Aggregate additive disturbance-gain numerator `C_beta`. -/ C_beta : ℝ
  /-- Formula for `C_beta`. -/
  hC_beta : C_beta = C_err_sq + C_young + C_reg_alpha + C_reg_sigma + 1
  /-- Linear practical-stability gain slope `betaSlope`. -/ betaSlope : ℝ
  /-- Formula for `betaSlope`. -/ hbetaSlope : betaSlope = C_beta / (1 - rho) + 1
  /-- Threshold `b₁` for tail state-constraint feasibility. -/ b1 : ℝ
  /-- Formula for `b₁`. -/ hb1 : b1 = (xMax / (2 * (tailSlackX + 1))) ^ 2
  /-- Threshold `b₂` for tail input-constraint feasibility. -/ b2 : ℝ
  /-- Formula for `b₂`. -/ hb2 : b2 = (uMax / (2 * (tailSlackU + 1))) ^ 2
  /-- Threshold `b₃` for state tightening constant `a_{c,k}`. -/ b3 : ℝ
  /-- Formula for `b₃`. -/ hb3 : b3 = xMax / (4 * (AC + 1))
  /-- Threshold `b₄` for input tightening constant `b_{c,k}`. -/ b4 : ℝ
  /-- Formula for `b₄`. -/ hb4 : b4 = uMax / (4 * (BC + 1))
  /-- Threshold `b₅` for tail stage-cost absorption. -/ b5 : ℝ
  /-- Formula for `b₅`. -/ hb5 : b5 = kappa / (8 * (C_tail_coef + 1))
  /-- Threshold `b₆` ensuring `β(w̄_max) ≤ V_ROA`. -/ b6 : ℝ
  /-- Formula for `b₆`. -/ hb6 : b6 = V_ROA / betaSlope
  /-- Threshold `b₇` ensuring `c_{pe}² w_max ≤ 1`. -/ b7 : ℝ
  /-- Formula for `b₇`. -/ hb7 : b7 = 1 / (1 + cPe ^ 2)
  /-- Disturbance threshold `w̄_max > 0`. -/ wBar : ℝ
  /-- Formula for `w̄_max`. -/
  hwBar : wBar = min 1 (min wBar0 (min b1 (min b2 (min b3 (min b4 (min b5 (min b6 b7)))))))
  /-- Excitation-conditioning threshold `c̄_{pe} > 0`. -/ cPeBar : ℝ
  /-- Formula for `c̄_{pe}`. -/ hcPeBar : cPeBar = min 1 (min cPeBar0 (min b3 b4))

private lemma cost_decay_pref_diff_sf
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {N L : ℕ} (hdim : 0 < Fintype.card n) (hdim_lt_L : Fintype.card n < L)
    (hLN : L + Fintype.card n + 1 ≤ N)
    {nu_d : ℕ → m → ℝ} {xHat_d : ℕ → n → ℝ}
    (hxHat_d : ∀ k < N, xHat_d (k + 1) = preStabMatrix A B K *ᵥ xHat_d k + B *ᵥ nu_d k)
    {xMax uMax kBar : ℝ} (hxMax : 0 < xMax) {V_ROA : ℝ} (hV : 0 < V_ROA)
    (P : TunedParamsSF A B K Q R N L hdim xMax uMax kBar V_ROA)
    {wMax : ℝ} (hwMax_pos : 0 < wMax) (hwMax_le_wBar : wMax ≤ P.wBar)
    {w_d : ℕ → n → ℝ} (hw_d : ∀ i < N, inDisturbanceBox wMax (w_d i))
    (x_t : n → ℝ) (zStar : DecisionSF n m L (N + 1 - L))
    (hzStar : IsOptimalSF Q R P.lamAlpha P.lamSigma wMax nu_d
      (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
      K N L hdim (canonicalPowerBound (preStabMatrix A B K))
      (canonicalDisturbanceBound (preStabMatrix A B K) wMax)
      P.cPe P.Gamma xMax uMax kBar x_t zStar)
    (xNext dStep : n → ℝ)
    (hdStep : ‖dStep‖ ≤ canonicalDisturbanceBound (preStabMatrix A B K) wMax (Fintype.card n))
    (nuDb : Fin (Fintype.card n) → m → ℝ)
    (hxNext_eq : xNext =
      openLoopPredictedState (preStabMatrix A B K) B x_t
        (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) (Fintype.card n) + dStep)
    (hsum_stage_nn :
      0 ≤ ∑ k : Fin L, stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc))
    (ha_sq_nn : 0 ≤ ∑ j : Fin (N + 1 - L), (zStar.1 j) ^ 2)
    (hs_sq_nn : 0 ≤ ∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)
    (ha_l2_le : P.lamAlpha * wMax * (∑ j : Fin (N + 1 - L), (zStar.1 j) ^ 2) ≤ V_ROA)
    (hs_l2_le :
      (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) ≤ V_ROA)
    (ha_l1_l2 : wMax * (∑ j : Fin (N + 1 - L), |zStar.1 j|) ^ 2 ≤
      ((N + 1 - L : ℕ) : ℝ) / P.lamAlpha *
        (P.lamAlpha * wMax * (∑ j : Fin (N + 1 - L), (zStar.1 j) ^ 2)))
    (supSigma : ℝ) (hsupSigma_nn : 0 ≤ supSigma)
    (hsup_eq : ((Finset.univ.sup fun r : Fin (L + 1) ↦ ‖zStar.2.1 r‖₊ : ℝ≥0) : ℝ) = supSigma)
    (hsupSigma_sq : supSigma ^ 2 ≤
      (1 / P.lamSigma) * wMax *
        ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2))) :
    let dim := Fintype.card n
    let A_K := preStabMatrix A B K
    let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
    let zCand := candidateDecisionSF A_K B nu_d x_d xHat_d N L xNext zStar nuDb
    (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < L - dim),
      stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc)) -
    (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < dim),
      stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc)) ≤
    (P.kappa / 8) * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar +
      (P.C_err_sq + P.C_young) * wMax := by
  classical
  dsimp only
  let dim := Fintype.card n
  let A_K := preStabMatrix A B K
  let rhoA := canonicalPowerBound A_K
  let dUnit := canonicalDisturbanceBound A_K 1
  let dBar := canonicalDisturbanceBound A_K wMax
  let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
  let M_cols : ℕ := N + 1 - L
  have hM_pos : 0 < M_cols := by omega
  have hL1 : 1 ≤ L := by omega
  have hrho_nn : ∀ k, 0 ≤ rhoA k := fun k ↦ Matrix.maxRowL1Norm_nonneg _
  have hdUnit_nn : ∀ k, 0 ≤ dUnit k := (isDisturbanceBound_canonical A_K 1).nonneg zero_le_one
  have hd_canon : IsDisturbanceBound A_K wMax dBar := isDisturbanceBound_canonical A_K wMax
  have hrho_canon : IsPowerBound A_K rhoA := isPowerBound_canonical A_K
  have htraj_d : IsDisturbedStateTrajectory A_K B x_d nu_d w_d N := by
    intro k hk
    dsimp only [x_d]
    rw [hxHat_d k hk, cumulatedDisturbance_succ, mulVec_add]
    abel
  have hwMax_le_1 : wMax ≤ 1 := by
    have := hwMax_le_wBar; rw [P.hwBar] at this; exact le_trans this (min_le_left _ _)
  have hcAmax_nn : 0 ≤ P.cAmax := by
    rw [P.hcAmax]; exact Finset.sum_nonneg fun k _ ↦ cAlpha_nonneg hrho_nn hdUnit_nn N L k
  have hcSmax_nn : 0 ≤ P.cSmax := by
    rw [P.hcSmax]; exact Finset.sum_nonneg fun k _ ↦ cSigma_nonneg hrho_nn k
  have hK_stage_nn : 0 ≤ P.K_stage := by
    rw [P.hK_stage]; have := P.hCQ_nn; positivity
  have heps1_pos : 0 < P.eps1 := by
    rw [P.heps1]; have := P.hkappa_pos; have := hK_stage_nn; have := hcAmax_nn; positivity
  have heps2_pos : 0 < P.eps2 := by
    rw [P.heps2]; have := P.hkappa_pos; have := hK_stage_nn; have := hcSmax_nn; positivity
  have hzF := hzStar.1
  let nuExt : ℕ → m → ℝ := fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0
  let xHatStar : ℕ → n → ℝ := openLoopPredictedState A_K B x_t nuExt
  let zCand := candidateDecisionSF A_K B nu_d x_d xHat_d N L xNext zStar nuDb
  have hbij :
      (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < dim),
        stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < L - dim),
        stageCostSF Q R (zStar.2.2.1 ⟨min (k.1 + dim) (L - 1), by omega⟩)
          (zStar.2.2.2 (⟨min (k.1 + dim) (L - 1), by omega⟩ : Fin L).castSucc) := by
    refine (Finset.sum_bij (fun (k : Fin L) _ ↦
      (⟨min (k.1 + dim) (L - 1), by omega⟩ : Fin L))
      ?_ ?_ ?_ ?_).symm
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro j hj
      have hj_ge : dim ≤ j.1 := Nat.not_lt.mp (Finset.mem_filter.mp hj).2
      have hj_lt' : j.1 - dim < L := by omega
      have hj_sub : (⟨j.1 - dim, hj_lt'⟩ : Fin L).1 < L - dim := by dsimp only; omega
      refine ⟨⟨j.1 - dim, hj_lt'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_sub⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_sub_distrib]
  have hterm_pref : ∀ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < L - dim),
      stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc) -
        stageCostSF Q R (zStar.2.2.1 ⟨min (k.1 + dim) (L - 1), by omega⟩)
          (zStar.2.2.2 (⟨min (k.1 + dim) (L - 1), by omega⟩ : Fin L).castSucc) ≤
      (P.kappa / (8 * (L : ℝ))) * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar +
        ((P.C_err_sq + P.C_young) / (L : ℝ)) * wMax := by
    intro k hk
    have hk_lt : k.1 < L - dim := (Finset.mem_filter.mp hk).2
    let kShift : Fin L := ⟨min (k.1 + dim) (L - 1), by omega⟩
    have hkShift_val : kShift.1 = k.1 + dim := by dsimp only [kShift]; omega
    have hnu_eq : zCand.2.2.1 k = zStar.2.2.1 kShift := by
      simp only [zCand, candidateDecisionSF_def]
      rw [candidateNuSF_def]
      simp only [show k.1 < L - Fintype.card n from hk_lt, ↓reduceDIte]
      refine congrArg zStar.2.2.1 (Fin.ext ?_)
      exact hkShift_val.symm
    rw [stageCostSF_def, stageCostSF_def, hnu_eq, add_sub_add_left_eq_sub]
    let vk : n → ℝ := zCand.2.2.2 k.castSucc - zStar.2.2.2 kShift.castSucc
    have hsum_vk : zStar.2.2.2 kShift.castSucc + vk = zCand.2.2.2 k.castSucc := by
      ext i; simp [vk]
    have hq_diff := quad_diff_le_of_entry_bound Q P.CQ P.hCQ_entry P.hCQ_nn
      (zStar.2.2.2 kShift.castSucc) vk
    rw [hsum_vk] at hq_diff
    have herr_k := prediction_error_bound_sf (by omega) hdim hwMax_pos.le htraj_d hw_d
      hrho_canon hd_canon hzF kShift.castSucc
    rw [Fin.val_castSucc, hkShift_val, hsup_eq] at herr_k
    change ‖xHatStar (k.1 + dim) - zStar.2.2.2 kShift.castSucc‖ ≤
      cAlpha rhoA dBar N L (k.1 + dim) * (∑ j : Fin M_cols, |zStar.1 j|) +
        cSigma rhoA (k.1 + dim) * supSigma at herr_k
    have hvk_norm : ‖vk‖ ≤
        P.cAmax * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) + P.cSmax * supSigma + P.dd * wMax := by
      have hca_eq : cAlpha rhoA dBar N L (k.1 + dim) =
          cAlpha rhoA dUnit N L (k.1 + dim) * wMax :=
        cAlpha_canonical_eq_mul_wMax A_K wMax N L (k.1 + dim)
      have hca_le : cAlpha rhoA dUnit N L (k.1 + dim) ≤ P.cAmax := by
        rw [P.hcAmax]
        exact Finset.single_le_sum (fun j _ ↦ cAlpha_nonneg hrho_nn hdUnit_nn N L j)
          (Finset.mem_range.mpr (by omega))
      have hcs_le : cSigma rhoA (k.1 + dim) ≤ P.cSmax := by
        rw [P.hcSmax]
        exact Finset.single_le_sum (fun j _ ↦ cSigma_nonneg hrho_nn j)
          (Finset.mem_range.mpr (by omega))
      have hdd_eq : dBar dim = P.dd * wMax := by
        rw [P.hdd]; exact canonicalDisturbanceBound_eq_mul_wMax A_K wMax dim
      have hdiff_b : ‖vk‖ ≤ cAlpha rhoA dBar N L (k.1 + dim) * (∑ j : Fin M_cols, |zStar.1 j|) +
          cSigma rhoA (k.1 + dim) * supSigma + dBar dim := by
        by_cases hk0 : k.1 = 0
        · have hxc0 : zCand.2.2.2 k.castSucc = xNext := by
            simp only [zCand, candidateDecisionSF_def]
            rw [candidateXSF_def]
            simp [hk0]
          have hsplit : vk =
              (xHatStar (k.1 + dim) - zStar.2.2.2 kShift.castSucc) + dStep := by
            dsimp only [vk]
            rw [hxc0, hxNext_eq, hk0, zero_add]
            abel
          rw [hsplit]
          exact le_trans (norm_add_le _ _) (add_le_add herr_k hdStep)
        · have hxck : zCand.2.2.2 k.castSucc = xHatStar (k.1 + dim) := by
            simp only [zCand, xHatStar, nuExt, candidateDecisionSF_def]
            rw [candidateXSF_def, hzF.2.2.1]
            simp only [Fin.val_castSucc, hk0,
              show k.1 ≤ L - Fintype.card n from hk_lt.le, ↓reduceIte]
            rfl
          dsimp only [vk]
          rw [hxck]
          have hd_nn := hd_canon.nonneg hwMax_pos.le dim
          linarith only [herr_k, hd_nn]
      rw [hca_eq, hdd_eq] at hdiff_b
      have ha_nn : 0 ≤ wMax * ∑ j : Fin M_cols, |zStar.1 j| :=
        mul_nonneg hwMax_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right hca_le ha_nn
      have h2 := mul_le_mul_of_nonneg_right hcs_le hsupSigma_nn
      have heq1 : cAlpha rhoA dUnit N L (k.1 + dim) * wMax * (∑ j : Fin M_cols, |zStar.1 j|) =
          cAlpha rhoA dUnit N L (k.1 + dim) * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) := by ring
      linarith only [hdiff_b, h1, h2, heq1]
    have hxStar_norm : ‖zStar.2.2.2 kShift.castSucc‖ ≤ xMax := by
      have hsc := hzF.2.2.2.2.1 kShift
      have hnonneg := stateTighteningTuple_nonneg (N := N) (L := L) hdim hrho_nn
        (hd_canon.nonneg hwMax_pos.le) P.hcPe_pos.le P.hGamma_pos.le hxMax.le kShift.1
      dsimp only [A_K, rhoA, dBar, dim] at hnonneg
      have hnu_nn : 0 ≤ ∑ j : Fin L, ∑ r : m, |zStar.2.2.1 j r| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have ha_nn : 0 ≤ ∑ j : Fin M_cols, |zStar.1 j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have ht1 := mul_nonneg hnonneg.1 hnu_nn
      have ht2 := mul_nonneg hnonneg.2.1 ha_nn
      have ht3 := mul_nonneg hnonneg.2.2.1 (norm_nonneg zStar.2.1)
      linarith only [hsc, ht1, ht2, ht3, hnonneg.2.2.2]
    have hv_sq : ‖vk‖ ^ 2 ≤
        3 * (P.cAmax ^ 2 * ((M_cols : ℝ) * V_ROA / P.lamAlpha) +
          P.cSmax ^ 2 * (V_ROA / P.lamSigma) + P.dd ^ 2) * wMax := by
      have h1 : (wMax * ∑ j : Fin M_cols, |zStar.1 j|) ^ 2 ≤
          ((M_cols : ℝ) * V_ROA / P.lamAlpha) * wMax := by
        have h2 := le_trans ha_l1_l2
          (mul_le_mul_of_nonneg_left ha_l2_le
            (div_nonneg (Nat.cast_nonneg _) (by linarith only [P.hlaMin])))
        calc
          (wMax * ∑ j : Fin M_cols, |zStar.1 j|) ^ 2
              = wMax * (wMax * (∑ j : Fin M_cols, |zStar.1 j|) ^ 2) := by ring
          _ ≤ wMax * (((M_cols : ℝ) / P.lamAlpha) * V_ROA) :=
              mul_le_mul_of_nonneg_left h2 hwMax_pos.le
          _ = ((M_cols : ℝ) * V_ROA / P.lamAlpha) * wMax := by ring
      have h2 : supSigma ^ 2 ≤ (V_ROA / P.lamSigma) * wMax := by
        have h3 := le_trans hsupSigma_sq
          (mul_le_mul_of_nonneg_left hs_l2_le
            (mul_nonneg (one_div_nonneg.mpr (by linarith only [P.hlsMin])) hwMax_pos.le))
        have heq : (1 / P.lamSigma) * wMax * V_ROA = (V_ROA / P.lamSigma) * wMax := by ring
        linarith only [h3, heq]
      have h3 : (P.dd * wMax) ^ 2 ≤ P.dd ^ 2 * wMax := by
        have hsq : wMax ^ 2 ≤ wMax := by
          have hm := mul_le_mul_of_nonneg_right hwMax_le_1 hwMax_pos.le
          have heq : wMax * wMax = wMax ^ 2 := by ring
          have heq1 : 1 * wMax = wMax := one_mul _
          linarith only [hm, heq, heq1]
        have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg P.dd)
        have heq : (P.dd * wMax) ^ 2 = P.dd ^ 2 * wMax ^ 2 := by ring
        linarith only [hm, heq]
      have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
        have h1' : 0 ≤ (a - b) ^ 2 := sq_nonneg _
        have h2' : 0 ≤ (b - c) ^ 2 := sq_nonneg _
        have h3' : 0 ≤ (c - a) ^ 2 := sq_nonneg _
        have hexp : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 =
            2 * (a ^ 2 + b ^ 2 + c ^ 2) - 2 * a * b - 2 * b * c - 2 * c * a := by ring
        have hrhs : (a + b + c) ^ 2 =
            a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b + 2 * b * c + 2 * c * a := by ring
        linarith only [h1', h2', h3', hexp, hrhs]
      calc
        ‖vk‖ ^ 2 ≤ (P.cAmax * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) +
            P.cSmax * supSigma + P.dd * wMax) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hvk_norm 2
        _ ≤ 3 * ((P.cAmax * (wMax * ∑ j : Fin M_cols, |zStar.1 j|)) ^ 2 +
            (P.cSmax * supSigma) ^ 2 + (P.dd * wMax) ^ 2) := hsq3 _ _ _
        _ ≤ 3 * (P.cAmax ^ 2 * (((M_cols : ℝ) * V_ROA / P.lamAlpha) * wMax) +
            P.cSmax ^ 2 * ((V_ROA / P.lamSigma) * wMax) + P.dd ^ 2 * wMax) := by
          have ha_m := mul_le_mul_of_nonneg_left h1 (sq_nonneg P.cAmax)
          have hs_m := mul_le_mul_of_nonneg_left h2 (sq_nonneg P.cSmax)
          have heqA : (P.cAmax * (wMax * ∑ j : Fin M_cols, |zStar.1 j|)) ^ 2 =
              P.cAmax ^ 2 * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) ^ 2 := by ring
          have heqS : (P.cSmax * supSigma) ^ 2 = P.cSmax ^ 2 * supSigma ^ 2 := by ring
          linarith only [ha_m, hs_m, h3, heqA, heqS]
        _ = 3 * (P.cAmax ^ 2 * ((M_cols : ℝ) * V_ROA / P.lamAlpha) +
            P.cSmax ^ 2 * (V_ROA / P.lamSigma) + P.dd ^ 2) * wMax := by ring
    have hyoung1 : 2 * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) ≤
        P.eps1 * (((M_cols : ℝ) / P.lamAlpha) *
          (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) +
        ((M_cols : ℝ) / P.eps1) * wMax := by
      have hsq : 0 ≤ (Real.sqrt P.eps1 * (Real.sqrt wMax * ∑ j : Fin M_cols, |zStar.1 j|) -
          Real.sqrt (1 / P.eps1) * Real.sqrt wMax) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt P.eps1 * Real.sqrt (1 / P.eps1) = 1 := by
        rw [← Real.sqrt_mul heps1_pos.le, mul_one_div_cancel heps1_pos.ne', Real.sqrt_one]
      have hmain : 2 * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) ≤
          P.eps1 * (wMax * (∑ j : Fin M_cols, |zStar.1 j|) ^ 2) + (1 / P.eps1) * wMax := by
        have hexp : (Real.sqrt P.eps1 * (Real.sqrt wMax * ∑ j : Fin M_cols, |zStar.1 j|) -
            Real.sqrt (1 / P.eps1) * Real.sqrt wMax) ^ 2 =
            (Real.sqrt P.eps1) ^ 2 *
              ((Real.sqrt wMax) ^ 2 * (∑ j : Fin M_cols, |zStar.1 j|) ^ 2) +
            (Real.sqrt (1 / P.eps1)) ^ 2 * (Real.sqrt wMax) ^ 2 -
            2 * (Real.sqrt P.eps1 * Real.sqrt (1 / P.eps1)) *
              ((Real.sqrt wMax) ^ 2 * ∑ j : Fin M_cols, |zStar.1 j|) := by ring
        rw [hexp, Real.sq_sqrt heps1_pos.le, Real.sq_sqrt (one_div_nonneg.mpr heps1_pos.le),
          Real.sq_sqrt hwMax_pos.le, hprod] at hsq
        linarith only [hsq]
      have hM_ge : (1 : ℝ) ≤ (M_cols : ℝ) := by exact_mod_cast hM_pos
      have ha_mul := mul_le_mul_of_nonneg_left ha_l1_l2 heps1_pos.le
      have h1_mul := mul_le_mul_of_nonneg_right hM_ge
        (mul_nonneg (one_div_nonneg.mpr heps1_pos.le) hwMax_pos.le)
      have heq1 : 1 * ((1 / P.eps1) * wMax) = (1 / P.eps1) * wMax := one_mul _
      have heqM : (M_cols : ℝ) * ((1 / P.eps1) * wMax) = ((M_cols : ℝ) / P.eps1) * wMax := by ring
      linarith only [hmain, ha_mul, h1_mul, heq1, heqM]
    have hyoung2 : 2 * supSigma ≤
        P.eps2 * ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) +
        (1 / P.eps2) * wMax := by
      have hsq : 0 ≤ (Real.sqrt (P.eps2 / wMax) * supSigma - Real.sqrt (wMax / P.eps2)) ^ 2 :=
        sq_nonneg _
      have hprod : Real.sqrt (P.eps2 / wMax) * Real.sqrt (wMax / P.eps2) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have h1 : (P.eps2 / wMax) * (wMax / P.eps2) = 1 := by
          field_simp [heps2_pos.ne', hwMax_pos.ne']
        rw [h1, Real.sqrt_one]
      have hexp : (Real.sqrt (P.eps2 / wMax) * supSigma - Real.sqrt (wMax / P.eps2)) ^ 2 =
          (Real.sqrt (P.eps2 / wMax)) ^ 2 * supSigma ^ 2 + (Real.sqrt (wMax / P.eps2)) ^ 2 -
          2 * (Real.sqrt (P.eps2 / wMax) * Real.sqrt (wMax / P.eps2)) * supSigma := by ring
      rw [hexp, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hprod] at hsq
      have hmain : 2 * supSigma ≤ (P.eps2 / wMax) * supSigma ^ 2 + wMax / P.eps2 := by
        linarith only [hsq]
      have hdiv_le : (P.eps2 / wMax) * supSigma ^ 2 ≤
          P.eps2 * ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hsupSigma_sq
          (div_nonneg heps2_pos.le hwMax_pos.le)
        have h2 : (P.eps2 / wMax) * ((1 / P.lamSigma) * wMax *
            ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2))) =
            (P.eps2 / P.lamSigma) * ((P.lamSigma / wMax) *
              (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) := by
          field_simp [hwMax_pos.ne', show P.lamSigma ≠ 0 by linarith only [P.hlsMin]]
        have h3 : P.eps2 / P.lamSigma ≤ P.eps2 := div_le_self heps2_pos.le P.hlsMin
        have hs_nn : 0 ≤ (P.lamSigma / wMax) *
            (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) :=
          mul_nonneg (div_nonneg (by linarith only [P.hlsMin]) hwMax_pos.le) hs_sq_nn
        have h4 := mul_le_mul_of_nonneg_right h3 hs_nn
        linarith only [h1, h2, h4]
      have heq : wMax / P.eps2 = (1 / P.eps2) * wMax := by ring
      linarith only [hmain, hdiv_le, heq]
    have h2uv : 2 * ‖zStar.2.2.2 kShift.castSucc‖ * ‖vk‖ ≤
        xMax * (P.cAmax * (P.eps1 * (((M_cols : ℝ) / P.lamAlpha) *
          (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) +
          ((M_cols : ℝ) / P.eps1) * wMax) +
          P.cSmax * (P.eps2 * ((P.lamSigma / wMax) *
            (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) +
          (1 / P.eps2) * wMax) + 2 * P.dd * wMax) := by
      have h1 : 2 * ‖zStar.2.2.2 kShift.castSucc‖ * ‖vk‖ ≤ xMax * (2 * ‖vk‖) := by
        have hm := mul_le_mul_of_nonneg_right hxStar_norm
          (mul_nonneg zero_le_two (norm_nonneg vk))
        have heq : 2 * ‖zStar.2.2.2 kShift.castSucc‖ * ‖vk‖ =
            ‖zStar.2.2.2 kShift.castSucc‖ * (2 * ‖vk‖) := by ring
        linarith only [hm, heq]
      have h2 : 2 * ‖vk‖ ≤
          P.cAmax * (2 * (wMax * ∑ j : Fin M_cols, |zStar.1 j|)) +
          P.cSmax * (2 * supSigma) + 2 * P.dd * wMax := by linarith only [hvk_norm]
      have h2x := mul_le_mul_of_nonneg_left h2 hxMax.le
      have hy1 := mul_le_mul_of_nonneg_left hyoung1 hcAmax_nn
      have hy2 := mul_le_mul_of_nonneg_left hyoung2 hcSmax_nn
      have hy12 := mul_le_mul_of_nonneg_left (add_le_add hy1 hy2) hxMax.le
      have heq : xMax * (P.cAmax * (2 * (wMax * ∑ j : Fin M_cols, |zStar.1 j|)) +
          P.cSmax * (2 * supSigma) + 2 * P.dd * wMax) =
          xMax * (P.cAmax * (2 * (wMax * ∑ j : Fin M_cols, |zStar.1 j|)) +
            P.cSmax * (2 * supSigma)) + xMax * (2 * P.dd * wMax) := by ring
      have heq' : xMax * (P.cAmax * (P.eps1 * (((M_cols : ℝ) / P.lamAlpha) *
          (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) +
          ((M_cols : ℝ) / P.eps1) * wMax) +
          P.cSmax * (P.eps2 * ((P.lamSigma / wMax) *
            (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) +
          (1 / P.eps2) * wMax) + 2 * P.dd * wMax) =
          xMax * (P.cAmax * (P.eps1 * (((M_cols : ℝ) / P.lamAlpha) *
            (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) +
            ((M_cols : ℝ) / P.eps1) * wMax) +
            P.cSmax * (P.eps2 * ((P.lamSigma / wMax) *
              (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) +
            (1 / P.eps2) * wMax)) + xMax * (2 * P.dd * wMax) := by ring
      linarith only [h1, h2x, hy12, heq, heq']
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have heps1_b : (dim : ℝ) ^ 2 * P.CQ * xMax * P.cAmax * P.eps1 *
        ((M_cols : ℝ) / P.lamAlpha) ≤ P.kappa / (8 * (L : ℝ)) := by
      have hM_le : (M_cols : ℝ) / P.lamAlpha ≤ (M_cols : ℝ) :=
        div_le_self (Nat.cast_nonneg _) P.hlaMin
      have h1 : (L : ℝ) * ((dim : ℝ) ^ 2 * P.CQ * xMax * P.cAmax * P.eps1 *
          ((M_cols : ℝ) / P.lamAlpha)) ≤
          P.K_stage * P.cAmax * xMax * (M_cols : ℝ) * P.eps1 := by
        have hL_nn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        have hc_nn : 0 ≤ (dim : ℝ) ^ 2 * P.CQ * xMax * P.cAmax * P.eps1 := by
          have := P.hCQ_nn; positivity
        calc
          (L : ℝ) * ((dim : ℝ) ^ 2 * P.CQ * xMax * P.cAmax * P.eps1 *
              ((M_cols : ℝ) / P.lamAlpha))
              ≤ (L : ℝ) * ((dim : ℝ) ^ 2 * P.CQ * xMax * P.cAmax * P.eps1 * (M_cols : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le hc_nn) hL_nn
          _ = P.K_stage * P.cAmax * xMax * (M_cols : ℝ) * P.eps1 := by rw [P.hK_stage]; ring
      have h2 : P.K_stage * P.cAmax * xMax * (M_cols : ℝ) * P.eps1 ≤ P.kappa / 8 := by
        rw [P.heps1, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have hk_nn := P.hkappa_pos.le
        have hM1 : (1 : ℝ) ≤ (M_cols : ℝ) := by exact_mod_cast hM_pos
        have h2' := mul_le_mul_of_nonneg_left
          (show P.K_stage * P.cAmax * xMax * 1 ≤ P.K_stage * P.cAmax * xMax * (M_cols : ℝ) by
            exact mul_le_mul_of_nonneg_left hM1 (by positivity))
          hk_nn
        linarith only [h2', hk_nn]
      rw [le_div_iff₀' (by positivity)]
      linarith only [h1, h2]
    have heps2_b : (dim : ℝ) ^ 2 * P.CQ * xMax * P.cSmax * P.eps2 ≤
        P.kappa / (8 * (L : ℝ)) := by
      have h1 : (L : ℝ) * ((dim : ℝ) ^ 2 * P.CQ * xMax * P.cSmax * P.eps2) =
          P.K_stage * P.cSmax * xMax * P.eps2 := by rw [P.hK_stage]; ring
      have h2 : P.K_stage * P.cSmax * xMax * P.eps2 ≤ P.kappa / 8 := by
        rw [P.heps2, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have hk_nn := P.hkappa_pos.le
        have h2' := mul_le_mul_of_nonneg_left
          (show P.K_stage * P.cSmax * xMax ≤ P.K_stage * P.cSmax * xMax + 1 by linarith only)
          hk_nn
        linarith only [h2', hk_nn]
      rw [le_div_iff₀' (by positivity)]
      linarith only [h1, h2]
    have hreg_sum_le :
        P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) +
        (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) ≤
        objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar := by
      rw [objectiveSF_def]; linarith only [hsum_stage_nn]
    calc
      zCand.2.2.2 k.castSucc ⬝ᵥ (Q *ᵥ zCand.2.2.2 k.castSucc) -
          zStar.2.2.2 kShift.castSucc ⬝ᵥ (Q *ᵥ zStar.2.2.2 kShift.castSucc)
          ≤ (dim : ℝ) ^ 2 * P.CQ * (‖vk‖ ^ 2 + 2 * ‖zStar.2.2.2 kShift.castSucc‖ * ‖vk‖) :=
            hq_diff
      _ ≤ (P.kappa / (8 * (L : ℝ))) * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar +
            ((P.C_err_sq + P.C_young) / (L : ℝ)) * wMax := by
          have hC1 : (dim : ℝ) ^ 2 * P.CQ *
              (3 * (P.cAmax ^ 2 * ((M_cols : ℝ) * V_ROA / P.lamAlpha) +
                P.cSmax ^ 2 * (V_ROA / P.lamSigma) + P.dd ^ 2)) ≤ P.C_err_sq / (L : ℝ) := by
            dsimp only [dim, M_cols]
            rw [P.hC_err_sq, P.hK_stage]
            refine le_of_eq ?_
            field_simp [hL_pos.ne']
          have hC2 : (dim : ℝ) ^ 2 * P.CQ * xMax *
              (P.cAmax * ((M_cols : ℝ) / P.eps1) + P.cSmax * (1 / P.eps2) + 2 * P.dd) ≤
              P.C_young / (L : ℝ) := by
            dsimp only [dim, M_cols]
            rw [P.hC_young, P.hK_stage]
            refine le_of_eq ?_
            field_simp [hL_pos.ne']
          have hcq_nn : 0 ≤ (dim : ℝ) ^ 2 * P.CQ := mul_nonneg (sq_nonneg _) P.hCQ_nn
          have hcomb := mul_le_mul_of_nonneg_left (add_le_add hv_sq h2uv) hcq_nn
          have hC1w := mul_le_mul_of_nonneg_right hC1 hwMax_pos.le
          have hC2w := mul_le_mul_of_nonneg_right hC2 hwMax_pos.le
          have ht1 := mul_le_mul_of_nonneg_right heps1_b
            (mul_nonneg hwMax_pos.le (mul_nonneg (by linarith only [P.hlaMin]) ha_sq_nn))
          have ht2 := mul_le_mul_of_nonneg_right heps2_b
            (mul_nonneg (div_nonneg (by linarith only [P.hlsMin]) hwMax_pos.le) hs_sq_nn)
          have ht12 :
              (dim : ℝ) ^ 2 * P.CQ * xMax * P.cAmax * P.eps1 *
                  (((M_cols : ℝ) / P.lamAlpha) *
                    (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) +
                (dim : ℝ) ^ 2 * P.CQ * xMax * P.cSmax * P.eps2 *
                  ((P.lamSigma / wMax) *
                    (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) ≤
              (P.kappa / (8 * (L : ℝ))) * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar := by
            have h1' := mul_le_mul_of_nonneg_left hreg_sum_le
              (show 0 ≤ P.kappa / (8 * (L : ℝ)) by have := P.hkappa_pos; positivity)
            have hA_eq : (dim : ℝ) ^ 2 * P.CQ * xMax * P.cAmax * P.eps1 *
                ((M_cols : ℝ) / P.lamAlpha) *
                (wMax * (P.lamAlpha * ∑ j : Fin M_cols, zStar.1 j ^ 2)) =
                (dim : ℝ) ^ 2 * P.CQ * xMax * P.cAmax * P.eps1 *
                (((M_cols : ℝ) / P.lamAlpha) *
                  (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) := by ring
            have hS_eq : (dim : ℝ) ^ 2 * P.CQ * xMax * P.cSmax * P.eps2 *
                ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) =
                ((dim : ℝ) ^ 2 * P.CQ * xMax * P.cSmax * P.eps2) *
                  ((P.lamSigma / wMax) *
                    (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) := by ring
            linarith only [ht1, ht2, h1', hA_eq, hS_eq]
          have hlin_comb : (dim : ℝ) ^ 2 * P.CQ *
              (3 * (P.cAmax ^ 2 * ((M_cols : ℝ) * V_ROA / P.lamAlpha) +
                P.cSmax ^ 2 * (V_ROA / P.lamSigma) + P.dd ^ 2) * wMax +
                (xMax * (P.cAmax * ((M_cols : ℝ) / P.eps1) +
                  P.cSmax * (1 / P.eps2) + 2 * P.dd) * wMax +
                xMax * P.cAmax * P.eps1 *
                  (((M_cols : ℝ) / P.lamAlpha) *
                    (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) +
                xMax * P.cSmax * P.eps2 *
                  ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)))) =
              (dim : ℝ) ^ 2 * P.CQ *
                (3 * (P.cAmax ^ 2 * ((M_cols : ℝ) * V_ROA / P.lamAlpha) +
                  P.cSmax ^ 2 * (V_ROA / P.lamSigma) + P.dd ^ 2)) * wMax +
              (dim : ℝ) ^ 2 * P.CQ * xMax *
                (P.cAmax * ((M_cols : ℝ) / P.eps1) + P.cSmax * (1 / P.eps2) + 2 * P.dd) * wMax +
              ((dim : ℝ) ^ 2 * P.CQ * xMax * P.cAmax * P.eps1 *
                  (((M_cols : ℝ) / P.lamAlpha) *
                    (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) +
                (dim : ℝ) ^ 2 * P.CQ * xMax * P.cSmax * P.eps2 *
                  ((P.lamSigma / wMax) *
                    (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2))) := by ring
          have hadd_div : (P.C_err_sq / (L : ℝ)) * wMax + (P.C_young / (L : ℝ)) * wMax =
              ((P.C_err_sq + P.C_young) / (L : ℝ)) * wMax := by ring
          linarith only [hcomb, hC1w, hC2w, ht12, hlin_comb, hadd_div]
  have hcard_le : ((Finset.univ.filter (fun k : Fin L ↦ k.1 < L - dim)).card : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hC_ey_nn : 0 ≤ P.C_err_sq + P.C_young := by
    have hdd_nn : 0 ≤ P.dd := by
      rw [P.hdd]; exact hdUnit_nn dim
    rw [P.hC_err_sq, P.hC_young]
    have := hK_stage_nn; have := P.hlaMin; have := P.hlsMin
    have := hcAmax_nn; have := hcSmax_nn; have := hxMax.le
    have := heps1_pos; have := heps2_pos; have := hV.le
    positivity
  calc
    ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < L - dim),
        (stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc) -
          stageCostSF Q R (zStar.2.2.1 ⟨min (k.1 + dim) (L - 1), by omega⟩)
            (zStar.2.2.2 (⟨min (k.1 + dim) (L - 1), by omega⟩ : Fin L).castSucc))
        ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < L - dim),
            ((P.kappa / (8 * (L : ℝ))) * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar +
              ((P.C_err_sq + P.C_young) / (L : ℝ)) * wMax) :=
          Finset.sum_le_sum hterm_pref
    _ = ((Finset.univ.filter (fun k : Fin L ↦ k.1 < L - dim)).card : ℝ) *
          ((P.kappa / (8 * (L : ℝ))) * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar +
            ((P.C_err_sq + P.C_young) / (L : ℝ)) * wMax) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (L : ℝ) * ((P.kappa / (8 * (L : ℝ))) * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar +
          ((P.C_err_sq + P.C_young) / (L : ℝ)) * wMax) :=
          mul_le_mul_of_nonneg_right hcard_le
            (add_nonneg
              (mul_nonneg (div_nonneg P.hkappa_pos.le (by positivity))
                (objectiveSF_nonneg hQ hR (by linarith only [P.hlaMin])
                  (by linarith only [P.hlsMin]) hwMax_pos zStar))
              (mul_nonneg (div_nonneg hC_ey_nn (Nat.cast_nonneg _)) hwMax_pos.le))
    _ = (P.kappa / 8) * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar +
          (P.C_err_sq + P.C_young) * wMax := by
          field_simp [hL_pos.ne']

/-- One-block cost-decay inequality `J_L^*(x_{t+n}) ≤ ρ J_L^*(x_t) + (1 - ρ) β(w_max)`
(`Label: th:sf`), comparing the feasible candidate objective at `xNext` against the optimal
value at `x_t`. -/
lemma cost_decay_block_sf
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {N L : ℕ} (hdim : 0 < Fintype.card n) (hdim_lt_L : Fintype.card n < L)
    (hLN : L + Fintype.card n + 1 ≤ N)
    {nu_d : ℕ → m → ℝ} {xHat_d : ℕ → n → ℝ}
    (hxHat_d : ∀ k < N, xHat_d (k + 1) = preStabMatrix A B K *ᵥ xHat_d k + B *ᵥ nu_d k)
    {xMax uMax kBar : ℝ} (hxMax : 0 < xMax)
    {V_ROA : ℝ} (hV : 0 < V_ROA)
    (P : TunedParamsSF A B K Q R N L hdim xMax uMax kBar V_ROA)
    {wMax : ℝ} (hwMax_pos : 0 < wMax) (hwMax_le_wBar : wMax ≤ P.wBar)
    {w_d : ℕ → n → ℝ} (hw_d : ∀ i < N, inDisturbanceBox wMax (w_d i))
    (hdb_origin : ∀ x₀ : n → ℝ, ‖x₀‖ ≤ P.r0 →
      (feasibleSetSF nu_d
        (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
        K N L hdim (canonicalPowerBound (preStabMatrix A B K))
        (canonicalDisturbanceBound (preStabMatrix A B K) wMax)
        P.cPe P.Gamma xMax uMax kBar x₀).Nonempty ∧
      optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d
        (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
        K N L hdim (canonicalPowerBound (preStabMatrix A B K))
        (canonicalDisturbanceBound (preStabMatrix A B K) wMax)
        P.cPe P.Gamma xMax uMax kBar x₀ ≤
        P.C_upper * ‖x₀‖ ^ 2)
    (x_t : n → ℝ) (zStar : DecisionSF n m L (N + 1 - L))
    (hzStar : IsOptimalSF Q R P.lamAlpha P.lamSigma wMax nu_d
      (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
      K N L hdim (canonicalPowerBound (preStabMatrix A B K))
      (canonicalDisturbanceBound (preStabMatrix A B K) wMax)
      P.cPe P.Gamma xMax uMax kBar x_t zStar)
    (hzObj : objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar ≤ V_ROA)
    (xNext dStep : n → ℝ)
    (hdStep : ‖dStep‖ ≤ canonicalDisturbanceBound (preStabMatrix A B K) wMax (Fintype.card n))
    (nuDb : Fin (Fintype.card n) → m → ℝ)
    (hdb_norm : (∑ j : Fin (Fintype.card n), ∑ r : m, |nuDb j r|) ≤
      P.Gamma * ‖openLoopPredictedState (preStabMatrix A B K) B x_t
        (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) L‖)
    (hxNext_eq : xNext =
      openLoopPredictedState (preStabMatrix A B K) B x_t
        (fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0) (Fintype.card n) + dStep)
    (halphaCand_l1_le :
      (∑ j : Fin (N + 1 - L),
        |(candidateDecisionSF (preStabMatrix A B K) B nu_d
          (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
          xHat_d N L xNext zStar nuDb).1 j|) ≤ P.maxAlphaBound)
    (hsigmaCand_le : ∀ r : Fin (L + 1),
      ‖(candidateDecisionSF (preStabMatrix A B K) B nu_d
        (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
        xHat_d N L xNext zStar nuDb).2.1 r‖ ≤ P.maxSigmaBound * wMax)
    (hcand_feas :
      candidateDecisionSF (preStabMatrix A B K) B nu_d
        (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
        xHat_d N L xNext zStar nuDb ∈
      feasibleSetSF nu_d
        (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
        K N L hdim (canonicalPowerBound (preStabMatrix A B K))
        (canonicalDisturbanceBound (preStabMatrix A B K) wMax)
        P.cPe P.Gamma xMax uMax kBar xNext) :
    let A_K := preStabMatrix A B K
    let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
    let rhoA := canonicalPowerBound A_K
    let dBar := canonicalDisturbanceBound A_K wMax
    optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
      P.cPe P.Gamma xMax uMax kBar xNext ≤
      P.rho * optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
        P.cPe P.Gamma xMax uMax kBar x_t + (1 - P.rho) * (P.betaSlope * wMax) := by
  classical
  dsimp only
  let dim := Fintype.card n
  let A_K := preStabMatrix A B K
  let rhoA := canonicalPowerBound A_K
  let dUnit := canonicalDisturbanceBound A_K 1
  let dBar := canonicalDisturbanceBound A_K wMax
  let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
  let M_cols : ℕ := N + 1 - L
  have hM_pos : 0 < M_cols := by omega
  have hL1 : 1 ≤ L := by omega
  have hrho_nn : ∀ k, 0 ≤ rhoA k := fun k ↦ Matrix.maxRowL1Norm_nonneg _
  have hdUnit_nn : ∀ k, 0 ≤ dUnit k := (isDisturbanceBound_canonical A_K 1).nonneg zero_le_one
  have hd_canon : IsDisturbanceBound A_K wMax dBar := isDisturbanceBound_canonical A_K wMax
  have hrho_canon : IsPowerBound A_K rhoA := isPowerBound_canonical A_K
  have htraj_d : IsDisturbedStateTrajectory A_K B x_d nu_d w_d N := by
    intro k hk
    dsimp only [x_d]
    rw [hxHat_d k hk, cumulatedDisturbance_succ, mulVec_add]
    abel
  have hwMax_le_1 : wMax ≤ 1 := by
    have := hwMax_le_wBar; rw [P.hwBar] at this; exact le_trans this (min_le_left _ _)
  have hwMax_le_b5 : wMax ≤ P.b5 := by
    have := hwMax_le_wBar; rw [P.hwBar] at this
    exact le_trans this (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))))))
  have hrhoMax_nn : 0 ≤ P.rhoMax := by
    rw [P.hrhoMax]; exact Finset.sum_nonneg fun k _ ↦ hrho_nn k
  have hbMax_pos : 0 < P.bMax := by
    rw [P.hbMax]; have := Matrix.maxRowL1Norm_nonneg B; linarith
  have hcAmax_nn : 0 ≤ P.cAmax := by
    rw [P.hcAmax]; exact Finset.sum_nonneg fun k _ ↦ cAlpha_nonneg hrho_nn hdUnit_nn N L k
  have hcSmax_nn : 0 ≤ P.cSmax := by
    rw [P.hcSmax]; exact Finset.sum_nonneg fun k _ ↦ cSigma_nonneg hrho_nn k
  have hK_stage_nn : 0 ≤ P.K_stage := by
    rw [P.hK_stage]; have := P.hCQ_nn; positivity
  have heps1_pos : 0 < P.eps1 := by
    rw [P.heps1]; have := P.hkappa_pos; have := hK_stage_nn; have := hcAmax_nn; positivity
  have heps2_pos : 0 < P.eps2 := by
    rw [P.heps2]; have := P.hkappa_pos; have := hK_stage_nn; have := hcSmax_nn; positivity
  have hrho_lt_one : P.rho < 1 := by
    rw [P.hrho]; linarith only [P.hkappa_pos, P.hkappa_le]
  have hzF := hzStar.1
  let nuExt : ℕ → m → ℝ := fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0
  let xHatStar : ℕ → n → ℝ := openLoopPredictedState A_K B x_t nuExt
  let zCand := candidateDecisionSF A_K B nu_d x_d xHat_d N L xNext zStar nuDb
  have hstage_nn : ∀ k : Fin L,
      0 ≤ stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc) :=
    fun k ↦ add_nonneg
      (by simpa using Matrix.PosSemidef.dotProduct_mulVec_nonneg hR.posSemidef _)
      (by simpa using Matrix.PosSemidef.dotProduct_mulVec_nonneg hQ.posSemidef _)
  have hsum_stage_nn :
      0 ≤ ∑ k : Fin L, stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc) :=
    Finset.sum_nonneg fun k _ ↦ hstage_nn k
  have ha_sq_nn : 0 ≤ ∑ j : Fin M_cols, (zStar.1 j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_sq_nn : 0 ≤ ∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha_l2_le : P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) ≤ V_ROA := by
    rw [objectiveSF_def] at hzObj
    have hs_term_nn : 0 ≤ (P.lamSigma / wMax) *
        (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) :=
      mul_nonneg (div_nonneg (by linarith only [P.hlsMin]) hwMax_pos.le) hs_sq_nn
    linarith only [hzObj, hsum_stage_nn, hs_term_nn]
  have hs_l2_le :
      (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) ≤ V_ROA := by
    rw [objectiveSF_def] at hzObj
    have ha_term_nn : 0 ≤ P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith only [P.hlaMin]) hwMax_pos.le) ha_sq_nn
    linarith only [hzObj, hsum_stage_nn, ha_term_nn]
  have ha_l1_l2 : wMax * (∑ j : Fin M_cols, |zStar.1 j|) ^ 2 ≤
      ((M_cols : ℝ) / P.lamAlpha) * (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) := by
    have h1 : (∑ j : Fin M_cols, |zStar.1 j|) ^ 2 ≤
        (M_cols : ℝ) * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) := by
      have hcs := l1_norm_le_sqrt_card_mul_l2 zStar.1
      simp only [Fintype.card_fin] at hcs
      calc
        (∑ j : Fin M_cols, |zStar.1 j|) ^ 2
            ≤ (Real.sqrt (M_cols : ℝ) * Real.sqrt (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcs 2
        _ = (Real.sqrt (M_cols : ℝ)) ^ 2 *
              (Real.sqrt (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) ^ 2 := by ring
        _ = (M_cols : ℝ) * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) := by
              rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt ha_sq_nn]
    calc
      wMax * (∑ j : Fin M_cols, |zStar.1 j|) ^ 2
          ≤ wMax * ((M_cols : ℝ) * (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hwMax_pos.le
      _ = ((M_cols : ℝ) / P.lamAlpha) *
            (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) := by
            field_simp [show P.lamAlpha ≠ 0 by linarith only [P.hlaMin]]
  let supSigma : ℝ := Finset.univ.sup' Finset.univ_nonempty fun r : Fin (L + 1) ↦ ‖zStar.2.1 r‖
  have hsupSigma_nn : 0 ≤ supSigma :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun r : Fin (L + 1) ↦ ‖zStar.2.1 r‖)
      (Finset.mem_univ 0))
  have hsup_eq :
      ((Finset.univ.sup fun r : Fin (L + 1) ↦ ‖zStar.2.1 r‖₊ : ℝ≥0) : ℝ) = supSigma := by
    refine le_antisymm ?_ ?_
    · rw [← NNReal.coe_mk supSigma hsupSigma_nn, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro r _
      rw [← NNReal.coe_le_coe, NNReal.coe_mk, coe_nnNorm]
      exact Finset.le_sup' (fun s : Fin (L + 1) ↦ ‖zStar.2.1 s‖) (Finset.mem_univ r)
    · refine Finset.sup'_le _ _ fun r _ ↦ ?_
      change ((‖zStar.2.1 r‖₊ : ℝ≥0) : ℝ) ≤ _
      exact NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun s : Fin (L + 1) ↦ ‖zStar.2.1 s‖₊) (Finset.mem_univ r))
  have hsupSigma_sq : supSigma ^ 2 ≤
      (1 / P.lamSigma) * wMax *
        ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) := by
    obtain ⟨rMax, _, hrMax⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun r : Fin (L + 1) ↦ ‖zStar.2.1 r‖)
    have h1 : supSigma ^ 2 ≤ ∑ i : n, (zStar.2.1 rMax i) ^ 2 := by
      dsimp only [supSigma]
      rw [hrMax]
      have h2 : ‖zStar.2.1 rMax‖ ≤ Real.sqrt (∑ i : n, (zStar.2.1 rMax i) ^ 2) := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro i
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      calc
        ‖zStar.2.1 rMax‖ ^ 2 ≤ (Real.sqrt (∑ i : n, (zStar.2.1 rMax i) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = ∑ i : n, (zStar.2.1 rMax i) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : (∑ i : n, (zStar.2.1 rMax i) ^ 2) ≤
        ∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ rMax)
    calc
      supSigma ^ 2 ≤ ∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2 := le_trans h1 h2
      _ = (1 / P.lamSigma) * wMax *
            ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) := by
            field_simp [hwMax_pos.ne', show P.lamSigma ≠ 0 by linarith only [P.hlsMin]]
  rw [← hzStar.2]
  have hbdd : BddBelow (objectiveSF Q R P.lamAlpha P.lamSigma wMax ''
      feasibleSetSF nu_d x_d K N L hdim rhoA dBar P.cPe P.Gamma xMax uMax kBar xNext) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z', _, rfl⟩
    exact objectiveSF_nonneg hQ hR (by linarith only [P.hlaMin])
      (by linarith only [P.hlsMin]) hwMax_pos z'
  have hJ_cand : optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
      P.cPe P.Gamma xMax uMax kBar xNext ≤ objectiveSF Q R P.lamAlpha P.lamSigma wMax zCand :=
    csInf_le hbdd ⟨zCand, hcand_feas, rfl⟩
  -- 1. Lower bound on dropped first dim stage costs: ≥ kappa * objectiveSF ... zStar
  have hdrop_lb : P.kappa * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < dim),
        stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc) := by
    have h0_mem : (⟨0, hL1⟩ : Fin L) ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < dim) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdim⟩
    have h0_le : stageCostSF Q R (zStar.2.2.1 ⟨0, hL1⟩)
        (zStar.2.2.2 (⟨0, hL1⟩ : Fin L).castSucc) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < dim),
          stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc) :=
      Finset.single_le_sum (fun k _ ↦ hstage_nn k) h0_mem
    have hx0_cost : P.cQ * ‖x_t‖ ^ 2 ≤
        stageCostSF Q R (zStar.2.2.1 ⟨0, hL1⟩)
          (zStar.2.2.2 (⟨0, hL1⟩ : Fin L).castSucc) := by
      have h1 : zStar.2.2.2 (⟨0, hL1⟩ : Fin L).castSucc = x_t := hzF.2.2.1
      have h2 : P.cQ * (∑ i : n, (x_t i) ^ 2) ≤ x_t ⬝ᵥ (Q *ᵥ x_t) := P.hQ_lb x_t
      have h3 : ‖x_t‖ ^ 2 ≤ ∑ i : n, (x_t i) ^ 2 := by
        have : ‖x_t‖ ≤ Real.sqrt (∑ i : n, (x_t i) ^ 2) := by
          rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
          intro i
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
        calc
          ‖x_t‖ ^ 2 ≤ (Real.sqrt (∑ i : n, (x_t i) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
          _ = ∑ i : n, (x_t i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [stageCostSF_def, h1]
      have hR_nn : 0 ≤ zStar.2.2.1 ⟨0, hL1⟩ ⬝ᵥ (R *ᵥ zStar.2.2.1 ⟨0, hL1⟩) := by
        simpa using Matrix.PosSemidef.dotProduct_mulVec_nonneg hR.posSemidef _
      have hq := mul_le_mul_of_nonneg_left h3 P.hcQ_pos.le
      linarith only [hq, h2, hR_nn]
    have hkappa_b : P.kappa * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar ≤
        P.cQ * ‖x_t‖ ^ 2 := by
      by_cases hxt_small : ‖x_t‖ ≤ P.r0
      · have hJ_upper := (hdb_origin x_t hxt_small).2
        rw [← hzStar.2] at hJ_upper
        have hk1 : P.kappa ≤ P.cQ / P.C_upper := by
          rw [P.hkappa]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        have hk2 : P.kappa * P.C_upper ≤ P.cQ := (le_div_iff₀ P.hCupper_pos).mp hk1
        have h1 := mul_le_mul_of_nonneg_left hJ_upper P.hkappa_pos.le
        have h2 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg ‖x_t‖)
        have heq : P.kappa * (P.C_upper * ‖x_t‖ ^ 2) = P.kappa * P.C_upper * ‖x_t‖ ^ 2 := by ring
        linarith only [h1, h2, heq]
      · have hxt_gt : P.r0 < ‖x_t‖ := lt_of_not_ge hxt_small
        have hk1 : P.kappa ≤ P.cQ * P.r0 ^ 2 / V_ROA := by
          rw [P.hkappa]; exact le_trans (min_le_right _ _) (min_le_right _ _)
        have hk2 : P.kappa * V_ROA ≤ P.cQ * P.r0 ^ 2 := (le_div_iff₀ hV).mp hk1
        have hsq_lt : P.r0 ^ 2 ≤ ‖x_t‖ ^ 2 := pow_le_pow_left₀ P.hr0_pos.le hxt_gt.le 2
        have h1 := mul_le_mul_of_nonneg_left hzObj P.hkappa_pos.le
        have h2 := mul_le_mul_of_nonneg_left hsq_lt P.hcQ_pos.le
        linarith only [h1, hk2, h2]
    exact le_trans hkappa_b (le_trans hx0_cost h0_le)
  -- 2. Prefix stage cost difference (k < L - dim):
  have hpref_diff := cost_decay_pref_diff_sf hQ hR hdim hdim_lt_L hLN hxHat_d hxMax hV P
    hwMax_pos hwMax_le_wBar hw_d x_t zStar hzStar xNext dStep hdStep nuDb hxNext_eq
    hsum_stage_nn ha_sq_nn hs_sq_nn ha_l2_le hs_l2_le ha_l1_l2 supSigma hsupSigma_nn
    hsup_eq hsupSigma_sq
  -- 3. Tail stage costs (L - dim ≤ k < L): ≤ (kappa / 8) * objectiveSF ... zStar
  have htail_cost :
      (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < L - dim),
        stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc)) ≤
      (P.kappa / 8) * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar := by
    have hxHatL_sq : ‖xHatStar L‖ ^ 2 ≤
        2 * (P.cAL ^ 2 * (M_cols : ℝ) / P.lamAlpha + P.cSL ^ 2 / P.lamSigma) * wMax *
          objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar := by
      have herrL := prediction_error_bound_sf (by omega) hdim hwMax_pos.le htraj_d hw_d
        hrho_canon hd_canon hzF ⟨L, Nat.lt_succ_self L⟩
      simp only [hzF.2.2.2.1, sub_zero] at herrL
      have hca_eq : cAlpha rhoA dBar N L L = P.cAL * wMax := by
        rw [P.hcAL]; exact cAlpha_canonical_eq_mul_wMax A_K wMax N L L
      rw [hca_eq, ← P.hcSL] at herrL
      have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
        have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
        have hexp : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b := by ring
        have hrhs : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
        linarith only [h, hexp, hrhs]
      have herrL' : ‖xHatStar L‖ ≤
          P.cAL * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) + P.cSL * supSigma := by
        rw [hsup_eq] at herrL
        have heq : P.cAL * wMax * (∑ j : Fin M_cols, |zStar.1 j|) + P.cSL * supSigma =
            P.cAL * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) + P.cSL * supSigma := by ring
        linarith only [herrL, heq]
      have h1 : ‖xHatStar L‖ ^ 2 ≤
          (P.cAL * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) + P.cSL * supSigma) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) herrL' 2
      have h2 : (wMax * ∑ j : Fin M_cols, |zStar.1 j|) ^ 2 ≤
          ((M_cols : ℝ) / P.lamAlpha) * wMax *
            (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) := by
        calc
          (wMax * ∑ j : Fin M_cols, |zStar.1 j|) ^ 2
              = wMax * (wMax * (∑ j : Fin M_cols, |zStar.1 j|) ^ 2) := by ring
          _ ≤ wMax * (((M_cols : ℝ) / P.lamAlpha) *
                (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) :=
              mul_le_mul_of_nonneg_left ha_l1_l2 hwMax_pos.le
          _ = ((M_cols : ℝ) / P.lamAlpha) * wMax *
                (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) := by ring
      have hreg_sum_le :
          P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) +
          (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) ≤
          objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar := by
        rw [objectiveSF_def]; linarith only [hsum_stage_nn]
      have hA_term := mul_le_mul_of_nonneg_left h2 (sq_nonneg P.cAL)
      have hS_term := mul_le_mul_of_nonneg_left hsupSigma_sq (sq_nonneg P.cSL)
      have hA_nn : 0 ≤ P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith only [P.hlaMin]) hwMax_pos.le) ha_sq_nn
      have hS_nn : 0 ≤ (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) :=
        mul_nonneg (div_nonneg (by linarith only [P.hlsMin]) hwMax_pos.le) hs_sq_nn
      have hcoef_max_A : P.cAL ^ 2 * ((M_cols : ℝ) / P.lamAlpha) ≤
          P.cAL ^ 2 * (M_cols : ℝ) / P.lamAlpha + P.cSL ^ 2 / P.lamSigma := by
        have h1' : P.cAL ^ 2 * ((M_cols : ℝ) / P.lamAlpha) =
            P.cAL ^ 2 * (M_cols : ℝ) / P.lamAlpha := by ring
        have h2' : 0 ≤ P.cSL ^ 2 / P.lamSigma :=
          div_nonneg (sq_nonneg _) (by linarith only [P.hlsMin])
        linarith only [h1', h2']
      have hcoef_max_S : P.cSL ^ 2 * (1 / P.lamSigma) ≤
          P.cAL ^ 2 * (M_cols : ℝ) / P.lamAlpha + P.cSL ^ 2 / P.lamSigma := by
        have h1' : P.cSL ^ 2 * (1 / P.lamSigma) = P.cSL ^ 2 / P.lamSigma := by ring
        have h2' : 0 ≤ P.cAL ^ 2 * (M_cols : ℝ) / P.lamAlpha :=
          div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by linarith only [P.hlaMin])
        linarith only [h1', h2']
      calc
        ‖xHatStar L‖ ^ 2 ≤ 2 * ((P.cAL * (wMax * ∑ j : Fin M_cols, |zStar.1 j|)) ^ 2 +
            (P.cSL * supSigma) ^ 2) := le_trans h1 (hsq2 _ _)
        _ = 2 * (P.cAL ^ 2 * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) ^ 2 +
              P.cSL ^ 2 * supSigma ^ 2) := by ring
        _ ≤ 2 * (P.cAL ^ 2 * (((M_cols : ℝ) / P.lamAlpha) * wMax *
              (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) +
            P.cSL ^ 2 * ((1 / P.lamSigma) * wMax *
              ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)))) := by
            linarith only [hA_term, hS_term]
        _ ≤ 2 * ((P.cAL ^ 2 * (M_cols : ℝ) / P.lamAlpha + P.cSL ^ 2 / P.lamSigma) * wMax *
              (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) +
            (P.cAL ^ 2 * (M_cols : ℝ) / P.lamAlpha + P.cSL ^ 2 / P.lamSigma) * wMax *
              ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2))) := by
            have h1' := mul_le_mul_of_nonneg_right hcoef_max_A (mul_nonneg hwMax_pos.le hA_nn)
            have h2' := mul_le_mul_of_nonneg_right hcoef_max_S (mul_nonneg hwMax_pos.le hS_nn)
            have heqA : P.cAL ^ 2 * (((M_cols : ℝ) / P.lamAlpha) * wMax *
                (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) =
                P.cAL ^ 2 * ((M_cols : ℝ) / P.lamAlpha) *
                  (wMax * (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2))) := by ring
            have heqS : P.cSL ^ 2 * ((1 / P.lamSigma) * wMax *
                ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2))) =
                P.cSL ^ 2 * (1 / P.lamSigma) *
                  (wMax * ((P.lamSigma / wMax) *
                    (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2))) := by ring
            linarith only [h1', h2', heqA, heqS]
        _ ≤ 2 * (P.cAL ^ 2 * (M_cols : ℝ) / P.lamAlpha + P.cSL ^ 2 / P.lamSigma) * wMax *
              objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar := by
            have h1' := mul_le_mul_of_nonneg_left hreg_sum_le
              (show 0 ≤ 2 *
                (P.cAL ^ 2 * (M_cols : ℝ) / P.lamAlpha + P.cSL ^ 2 / P.lamSigma) * wMax by
                have := P.hlaMin; have := P.hlsMin; positivity)
            refine le_trans (le_of_eq (by ring)) h1'
    have hterm_tail : ∀ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < L - dim),
        stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc) ≤
          ((Fintype.card m : ℝ) ^ 2 * P.CR * P.Gamma ^ 2 +
            (dim : ℝ) ^ 2 * P.CQ * (P.rhoMax * (1 + P.bMax * P.Gamma)) ^ 2) *
            ‖xHatStar L‖ ^ 2 := by
      intro k hk
      have hk_ge := (Finset.mem_filter.mp hk).2
      have hkL : k.1 < L := k.2
      have hnu_k : ‖zCand.2.2.1 k‖ ≤ P.Gamma * ‖xHatStar L‖ := by
        have hdef : zCand.2.2.1 k =
            nuDb ⟨k.1 - (L - dim), by dsimp only [dim] at hk_ge ⊢; omega⟩ := by
          simp only [zCand, candidateDecisionSF_def, candidateNuSF_def,
            show ¬ (k.1 < L - Fintype.card n) by simpa [dim] using hk_ge, ↓reduceDIte]
          rfl
        rw [hdef, pi_norm_le_iff_of_nonneg (mul_nonneg P.hGamma_pos.le (norm_nonneg _))]
        intro r
        have h1 : |nuDb ⟨k.1 - (L - dim), by dsimp only [dim] at hk_ge ⊢; omega⟩ r| ≤
            ∑ r' : m, |nuDb ⟨k.1 - (L - dim), by dsimp only [dim] at hk_ge ⊢; omega⟩ r'| :=
          Finset.single_le_sum
            (f := fun r' : m ↦ |nuDb ⟨k.1 - (L - dim), by dsimp only [dim] at hk_ge ⊢; omega⟩ r'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
        have h2 : (∑ r' : m, |nuDb ⟨k.1 - (L - dim), by dsimp only [dim] at hk_ge ⊢; omega⟩ r'|) ≤
            ∑ j : Fin dim, ∑ r' : m, |nuDb j r'| :=
          Finset.single_le_sum (f := fun j : Fin dim ↦ ∑ r' : m, |nuDb j r'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ _)
        simpa [Real.norm_eq_abs] using le_trans h1 (le_trans h2 hdb_norm)
      have hx_k : ‖zCand.2.2.2 k.castSucc‖ ≤
          P.rhoMax * (1 + P.bMax * P.Gamma) * ‖xHatStar L‖ := by
        have hk0 : ¬ (k.1 = 0) := by dsimp only [dim] at hk_ge; omega
        let j := k.1 - (L - dim)
        have hj_lt : j < dim := by dsimp only [j, dim] at hk_ge ⊢; omega
        have hx_eq : zCand.2.2.2 k.castSucc =
            openLoopPredictedState A_K B (xHatStar L)
              (fun i ↦ if hi : i < dim then nuDb ⟨i, hi⟩ else 0) j := by
          have hk_ge' : ¬ (k.1 < L - Fintype.card n) := by simpa [dim] using hk_ge
          by_cases hk_le : k.1 ≤ L - Fintype.card n
          · have hk_eq : k.1 = L - Fintype.card n := by omega
            have hj0 : j = 0 := by dsimp [j, dim]; omega
            dsimp only [zCand, xHatStar, nuExt, dim]
            simp only [candidateDecisionSF_def, candidateXSF_def, hzF.2.2.1, hj0,
              Fin.val_castSucc, hk0, hk_le, ↓reduceIte, openLoopPredictedState_zero]
            congr 1
            omega
          · dsimp only [zCand, xHatStar, nuExt, dim, j]
            simp only [candidateDecisionSF_def, candidateXSF_def, hzF.2.2.1,
              Fin.val_castSucc, hk0, hk_le, ↓reduceIte]
            rw [openLoopPredictedState_def, openLoopPredictedState_def]
            rw [Matrix.controlTrajectory_eq_pow_add_sum]
            simp only [Matrix.mulVec_mulVec]
        rw [hx_eq]
        have h1 := openLoopPredictedState_norm_le A_K B (xHatStar L)
          (fun i ↦ if hi : i < dim then nuDb ⟨i, hi⟩ else 0) j P.rhoMax P.bMax
          (fun r hr ↦ by
            rw [P.hrhoMax]
            exact Finset.single_le_sum (fun s _ ↦ hrho_nn s) (Finset.mem_range.mpr (by omega)))
          (by rw [P.hbMax]; linarith) hrhoMax_nn hbMax_pos.le
        have hsum_nu : (∑ i ∈ Finset.range j, ∑ r : m,
            |(if hi : i < dim then nuDb ⟨i, hi⟩ else 0) r|) ≤ P.Gamma * ‖xHatStar L‖ := by
          calc
            (∑ i ∈ Finset.range j, ∑ r : m, |(if hi : i < dim then nuDb ⟨i, hi⟩ else 0) r|)
                ≤ ∑ i ∈ Finset.range dim, ∑ r : m,
                    |(if hi : i < dim then nuDb ⟨i, hi⟩ else 0) r| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj_lt.le)
                    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            _ = ∑ i : Fin dim, ∑ r : m, |nuDb i r| := by
                  rw [Finset.sum_fin_eq_sum_range]
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  simp [Finset.mem_range.mp hi]
            _ ≤ P.Gamma * ‖xHatStar L‖ := hdb_norm
        have h2 := mul_le_mul_of_nonneg_left hsum_nu (mul_nonneg hrhoMax_nn hbMax_pos.le)
        have heq : P.rhoMax * ‖xHatStar L‖ + P.rhoMax * P.bMax * (P.Gamma * ‖xHatStar L‖) =
            P.rhoMax * (1 + P.bMax * P.Gamma) * ‖xHatStar L‖ := by ring
        linarith only [h1, h2, heq]
      rw [stageCostSF_def]
      have hR_k := quad_le_of_entry_bound R P.CR P.hCR_entry P.hCR_nn (zCand.2.2.1 k)
      have hQ_k := quad_le_of_entry_bound Q P.CQ P.hCQ_entry P.hCQ_nn (zCand.2.2.2 k.castSucc)
      have hR_b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnu_k 2)
        (mul_nonneg (sq_nonneg (Fintype.card m : ℝ)) P.hCR_nn)
      have hQ_b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_k 2)
        (mul_nonneg (sq_nonneg (dim : ℝ)) P.hCQ_nn)
      have heq :
          (Fintype.card m : ℝ) ^ 2 * P.CR * (P.Gamma * ‖xHatStar L‖) ^ 2 +
            (dim : ℝ) ^ 2 * P.CQ * (P.rhoMax * (1 + P.bMax * P.Gamma) * ‖xHatStar L‖) ^ 2 =
          ((Fintype.card m : ℝ) ^ 2 * P.CR * P.Gamma ^ 2 +
            (dim : ℝ) ^ 2 * P.CQ * (P.rhoMax * (1 + P.bMax * P.Gamma)) ^ 2) *
            ‖xHatStar L‖ ^ 2 := by ring
      linarith only [hR_k, hQ_k, hR_b, hQ_b, heq]
    have hcard_tail :
        ((Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < L - dim)).card : ℝ) ≤ (dim : ℝ) := by
      have hbij : (Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < L - dim)).card ≤ dim := by
        refine le_trans (Finset.card_le_card_of_injOn (f := fun k : Fin L ↦ k.1 - (L - dim))
          (t := Finset.range (Fintype.card n))
          (fun k hk ↦ Finset.mem_range.mpr (by
            have hk' := (Finset.mem_filter.mp hk).2
            have hkL := k.2
            dsimp only [dim] at hk' ⊢
            omega)) ?_)
          (Finset.card_range (Fintype.card n)).le
        intro k₁ hk₁ k₂ hk₂ h
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        dsimp only [dim] at h1 h2 h
        exact Fin.ext (by omega)
      exact_mod_cast hbij
    have hCtail_nn : 0 ≤ P.C_tail_coef := by
      rw [P.hC_tail_coef]
      have := P.hCR_nn; have := P.hCQ_nn; have := P.hGamma_pos
      have := P.hlaMin; have := P.hlsMin
      positivity
    have hw_b5 : P.C_tail_coef * wMax ≤ P.kappa / 8 := by
      have hw5 := hwMax_le_b5; rw [P.hb5] at hw5
      have h1 : wMax * (8 * (P.C_tail_coef + 1)) ≤ P.kappa :=
        (le_div_iff₀ (by positivity)).mp hw5
      have h2 := mul_le_mul_of_nonneg_left
        (show P.C_tail_coef * wMax ≤ (P.C_tail_coef + 1) * wMax by
          have := hwMax_pos.le; linarith only [this])
        (show (0 : ℝ) ≤ 8 by norm_num)
      linarith only [h1, h2]
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < L - dim),
          stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc)
          ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < L - dim),
              (((Fintype.card m : ℝ) ^ 2 * P.CR * P.Gamma ^ 2 +
                (dim : ℝ) ^ 2 * P.CQ * (P.rhoMax * (1 + P.bMax * P.Gamma)) ^ 2) *
                ‖xHatStar L‖ ^ 2) :=
            Finset.sum_le_sum hterm_tail
      _ ≤ (dim : ℝ) * (((Fintype.card m : ℝ) ^ 2 * P.CR * P.Gamma ^ 2 +
            (dim : ℝ) ^ 2 * P.CQ * (P.rhoMax * (1 + P.bMax * P.Gamma)) ^ 2) *
            ‖xHatStar L‖ ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_tail
              (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) P.hCR_nn) (sq_nonneg _))
                (mul_nonneg (mul_nonneg (sq_nonneg _) P.hCQ_nn) (sq_nonneg _))) (sq_nonneg _))
      _ ≤ P.C_tail_coef * wMax * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar := by
            dsimp only [dim]
            have hM_eq : M_cols = N + 1 - L := rfl
            rw [hM_eq] at hxHatL_sq
            rw [P.hC_tail_coef]
            have h1 := mul_le_mul_of_nonneg_left hxHatL_sq
              (show 0 ≤ (Fintype.card n : ℝ) *
                ((Fintype.card m : ℝ) ^ 2 * P.CR * P.Gamma ^ 2 +
                  (Fintype.card n : ℝ) ^ 2 * P.CQ * (P.rhoMax * (1 + P.bMax * P.Gamma)) ^ 2) by
                have := P.hCR_nn; have := P.hCQ_nn; positivity)
            refine le_trans (le_of_eq (by ring)) (le_trans h1 (le_of_eq ?_))
            ring
      _ ≤ (P.kappa / 8) * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar :=
            mul_le_mul_of_nonneg_right hw_b5
              (objectiveSF_nonneg hQ hR
                (by linarith only [P.hlaMin]) (by linarith only [P.hlsMin]) hwMax_pos zStar)
  -- 4. Candidate regularization terms: ≤ (C_reg_alpha + C_reg_sigma) * wMax
  have hreg_cand :
      P.lamAlpha * wMax * (∑ j : Fin M_cols, (zCand.1 j) ^ 2) +
      (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zCand.2.1 k i) ^ 2) ≤
      (P.C_reg_alpha + P.C_reg_sigma) * wMax := by
    have hmaxAlpha_nn : 0 ≤ P.maxAlphaBound :=
      le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) halphaCand_l1_le
    have ha_sq : (∑ j : Fin M_cols, (zCand.1 j) ^ 2) ≤ P.maxAlphaBound ^ 2 := by
      calc
        (∑ j : Fin M_cols, (zCand.1 j) ^ 2)
            ≤ (∑ j : Fin M_cols, |zCand.1 j|) ^ 2 := by
              have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
                (f := fun j : Fin M_cols ↦ |zCand.1 j|) (fun _ _ ↦ abs_nonneg _)
              simpa [sq_abs] using h
        _ ≤ P.maxAlphaBound ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) halphaCand_l1_le 2
    have hs_sq : (∑ k : Fin (L + 1), ∑ i : n, (zCand.2.1 k i) ^ 2) ≤
        ((L + 1) * dim : ℝ) * (P.maxSigmaBound * wMax) ^ 2 := by
      calc
        (∑ k : Fin (L + 1), ∑ i : n, (zCand.2.1 k i) ^ 2)
            ≤ ∑ _k : Fin (L + 1), ∑ _i : n, (P.maxSigmaBound * wMax) ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
              have hi : |zCand.2.1 k i| ≤ P.maxSigmaBound * wMax :=
                le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (zCand.2.1 k) i)
                  (hsigmaCand_le k)
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = ((L + 1) * dim : ℝ) * (P.maxSigmaBound * wMax) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dim]
              ring
    have h1 : P.lamAlpha * wMax * (∑ j : Fin M_cols, (zCand.1 j) ^ 2) ≤ P.C_reg_alpha * wMax := by
      rw [P.hC_reg_alpha]
      have h1' := mul_le_mul_of_nonneg_left ha_sq
        (mul_nonneg (by linarith only [P.hlaMin]) hwMax_pos.le)
      have heq : P.lamAlpha * wMax * P.maxAlphaBound ^ 2 =
          P.lamAlpha * P.maxAlphaBound ^ 2 * wMax := by ring
      linarith only [h1', heq]
    have h2 : (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zCand.2.1 k i) ^ 2) ≤
        P.C_reg_sigma * wMax := by
      have h3 : (P.lamSigma / wMax) * (((L + 1) * dim : ℝ) * (P.maxSigmaBound * wMax) ^ 2) =
          P.C_reg_sigma * wMax := by
        dsimp only [dim]; rw [P.hC_reg_sigma]; field_simp [hwMax_pos.ne']
      exact le_trans (mul_le_mul_of_nonneg_left hs_sq
        (div_nonneg (by linarith only [P.hlsMin]) hwMax_pos.le)) h3.le
    linarith only [h1, h2]
  -- Combine all 4 pieces:
  have hsplit_star :
      (∑ k : Fin L, stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc)) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < dim),
        stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc)) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < dim),
        stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin L ↦ k.1 < dim) _).symm
  have hsplit_cand :
      (∑ k : Fin L, stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc)) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < L - dim),
        stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc)) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < L - dim),
        stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin L ↦ k.1 < L - dim) _).symm
  have hobj_le : objectiveSF Q R P.lamAlpha P.lamSigma wMax zCand ≤
      P.rho * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar +
        (1 - P.rho) * (P.betaSlope * wMax) := by
    have hobj_nn := objectiveSF_nonneg hQ hR
      (by linarith only [P.hlaMin]) (by linarith only [P.hlsMin]) hwMax_pos zStar
    have hkappa_obj : 0 ≤ P.kappa * objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar :=
      mul_nonneg P.hkappa_pos.le hobj_nn
    simp only [objectiveSF_def] at hkappa_obj hdrop_lb hpref_diff htail_cost ⊢
    set S_star := ∑ k : Fin L, stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc)
    set S_drop := ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < dim),
      stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc)
    set S_rem := ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < dim),
      stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc)
    set R_star := P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) +
      (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)
    set S_cand_pref := ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.1 < L - dim),
      stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc)
    set S_cand_tail := ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬ k.1 < L - dim),
      stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc)
    set R_cand := P.lamAlpha * wMax * (∑ j : Fin M_cols, (zCand.1 j) ^ 2) +
      (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zCand.2.1 k i) ^ 2)
    have hbeta_eq : (1 - P.rho) * (P.betaSlope * wMax) =
        (P.C_err_sq + P.C_young) * wMax + (P.C_reg_alpha + P.C_reg_sigma) * wMax +
          (1 + (1 - P.rho)) * wMax := by
      rw [P.hbetaSlope, P.hC_beta]
      field_simp [show 1 - P.rho ≠ 0 by linarith only [hrho_lt_one]]
      ring
    have hreg_star_nn : 0 ≤ R_star :=
      add_nonneg (mul_nonneg (mul_nonneg (by linarith only [P.hlaMin]) hwMax_pos.le) ha_sq_nn)
        (mul_nonneg (div_nonneg (by linarith only [P.hlsMin]) hwMax_pos.le) hs_sq_nn)
    rw [P.hrho] at hbeta_eq ⊢
    have hdist : (1 - P.kappa / 2) * (S_star + R_star) =
        S_star - (P.kappa / 2) * (S_star + R_star) + R_star := by ring
    have hkappa_lin :
        (P.kappa / 8) * (S_star + R_star) + (P.kappa / 8) * (S_star + R_star) -
          P.kappa * (S_star + R_star) ≤ -(P.kappa / 2) * (S_star + R_star) := by
      have h1 :
          (P.kappa / 8) * (S_star + R_star) + (P.kappa / 8) * (S_star + R_star) -
            P.kappa * (S_star + R_star) =
          -(1 / 4) * (P.kappa * (S_star + R_star)) - (P.kappa / 2) * (S_star + R_star) := by ring
      have hko : 0 ≤ P.kappa * (S_star + R_star) := by linarith only [hkappa_obj]
      linarith only [h1, hko]
    have hrem_nn : 0 ≤ (1 + (1 - (1 - P.kappa / 2))) * wMax :=
      mul_nonneg (by have := P.hkappa_pos; linarith only [this]) hwMax_pos.le
    have hss : S_star + R_star =
        ∑ k : Fin L, stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc) +
          P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) +
          (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) := by
      dsimp only [S_star, R_star]; ring
    have hsc : S_cand_pref + S_cand_tail + R_cand =
        ∑ k : Fin L, stageCostSF Q R (zCand.2.2.1 k) (zCand.2.2.2 k.castSucc) +
          P.lamAlpha * wMax * (∑ j : Fin M_cols, (zCand.1 j) ^ 2) +
          (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zCand.2.1 k i) ^ 2) := by
      dsimp only [S_cand_pref, S_cand_tail, R_cand]; rw [hsplit_cand]; ring
    rw [← hss, ← hsc]
    linarith only [hsplit_star, hdrop_lb, hpref_diff, htail_cost, hreg_cand,
      hbeta_eq, hreg_star_nn, hkappa_lin, hrem_nn, hdist]
  exact le_trans hJ_cand hobj_le

end CostDecaySF

end Papers.arxiv_2203_07055
