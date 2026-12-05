module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Petrella, Remi Abgrall, Siddhartha
   Mishra, "On the discrete equation model for compressible multiphase fluid flows",
   arXiv:2204.01083, https://arxiv.org/abs/2204.01083, DOI:
   https://doi.org/10.1016/j.jcp.2023.111974. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_01083.SchemeAndLimit

/-!
# Continuous Limit, Appendix B.3 Derivations, and Section 5.4 Regime Profile

Continuous-limit PDE derivation, Appendix B.3 stratified and dispersed flux-splitting derivations,
off-equilibrium dispersed counterexamples, interfacial velocity and energy-flux sign checks, and
Section 5.4 piecewise-constant regime profile for one-dimensional two-phase compressible fluid
flows, following Sections 4.1 and 5.4 and Appendix B.3 of Marco Petrella, Rémi Abgrall, and
Siddhartha Mishra, *On the discrete equation model for compressible multiphase fluid flows*
(`arXiv:2204.01083v1`).

## Main declarations

All declarations live in `Papers.«arxiv-2204.01083»`:
- **Stratified and dispersed Lagrangian boundary fluxes**: `stratRightLagFlux`
  (`stratRightLagFlux_def`), `stratLeftLagFlux` (`stratLeftLagFlux_def`), `dispRightLagFlux`
  (`dispRightLagFlux_def`), `dispLeftLagFlux` (`dispLeftLagFlux_def`),
  `demBoundaryLagFlux_eq_strat_add_disp`, `dispBoundaryLagFlux_of_eq_r`.
- **Stratified continuous limit and interfacial quantities**: `upwindVolFracDiffPos`
  (`upwindVolFracDiffPos_def`), `upwindVolFracDiffNeg` (`upwindVolFracDiffNeg_def`),
  `stratLagFlux_sum_eq_upwind`, `stratifiedLagSplitting_identity`, `interfacialPressure`
  (`interfacialPressure_def`), `interfacialVelocity` (`interfacialVelocity_def`),
  `interfacialVelocity_ne_printed`, `stratifiedInterfacialVec` (`stratifiedInterfacialVec_def`,
  `stratifiedInterfacialVec_zero`, `stratifiedInterfacialVec_one`, `stratifiedInterfacialVec_two`,
  `stratifiedInterfacialVec_three`), `stratLagFlux_sum_acoustic_eq`, `tendsto_stratLagFlux_div_dx`.
- **Dispersed continuous limit and off-equilibrium divergence**: `dispUpwindCoeff`
  (`dispUpwindCoeff_def`), `dispLagFlux_sum_eq_coeff`, `tendsto_dispLagFlux_div_dx`,
  `not_tendsto_dispLagFlux_div_dx_of_offEquil`, `exists_not_tendsto_dispLagFlux_div_dx`.
- **One-parameter continuous-limit PDE residual and Section 5.4 regime profile**:
  `oneParamContLimitResidual` (`oneParamContLimitResidual_def`, `oneParamContLimitResidual_zero`,
  `oneParamContLimitResidual_one`, `oneParamContLimitResidual_one_ne_printed_minus`),
  `sec5PiecewiseRegime` (`sec5PiecewiseRegime_def`, `sec5PiecewiseRegime_mem_Icc`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.01083v1`, all symbols in
`Papers.«arxiv-2204.01083»`):
- `\label{ConLim}`, `\label{interfacials}`, `\label{ConLim_OnePar}`, Remark 3,
  `\label{appendix:ContLimit}`, lines 860–902, 1750–1946: `stratRightLagFlux*`,
  `stratLeftLagFlux*`, `dispRightLagFlux*`, `dispLeftLagFlux*`,
  `demBoundaryLagFlux_eq_strat_add_disp`, `dispBoundaryLagFlux_of_eq_r`,
  `upwindVolFracDiffPos*`, `upwindVolFracDiffNeg*`, `stratLagFlux_sum_eq_upwind`,
  `stratifiedLagSplitting_identity`, `interfacialPressure*`, `interfacialVelocity*`,
  `stratifiedInterfacialVec*`, `stratLagFlux_sum_acoustic_eq`, `tendsto_stratLagFlux_div_dx`,
  `dispUpwindCoeff*`, `dispLagFlux_sum_eq_coeff`, `tendsto_dispLagFlux_div_dx`,
  `not_tendsto_dispLagFlux_div_dx_of_offEquil`, `exists_not_tendsto_dispLagFlux_div_dx`,
  `oneParamContLimitResidual*`.
- Section 5.4, lines 1354–1361: `sec5PiecewiseRegime*`.

## Formalization notes

- Sign and index discrepancies in `arXiv:2204.01083v1`, Section 4.1 (`\label{interfacials}`,
  line 872; `\label{ConLim_OnePar}`, line 893) and Appendix B.3 (lines 1804, 1926, 1930–1935):
  line 872 prints `(u_l - u_k)` in `u_I` for `(p_l - p_k)` in line 1889
  (`interfacialVelocity_ne_printed`); line 893 prints `- r \partial_x(p_I u_I \alpha_k)` for
  `+ r \partial_x(\alpha_k p_I u_I)` derived in Appendix B.3.2 (`tendsto_dispLagFlux_div_dx`,
  line 1935; `oneParamContLimitResidual_one_ne_printed_minus`); line 1804 prints
  `(\beta_{i+1/2}^{(p,q)})^-` for `(-\beta_{i+1/2}^{(p,q)})^+`; line 1926 repeats `lk` in
  `\alpha^{disp}_{lk} F_i^{lag}(k, l)` for `\alpha^{disp}_{kl}`; lines 1930–1931 write
  `|\sigma_i^\pm|` for `|\sigma_i|`; and line 1935 converges as `Δx → 0+` only at mechanical
  equilibrium `u_k = u_l, p_k = p_l` (`tendsto_dispLagFlux_div_dx`), whereas off mechanical
  equilibrium (`u_k ≠ u_l ∨ p_k ≠ p_l`) the `O(1 / Δx)` relaxation term diverges
  (`not_tendsto_dispLagFlux_div_dx_of_offEquil`, `exists_not_tendsto_dispLagFlux_div_dx`).
-/

namespace Papers.arxiv_2204_01083

open CompressibleEuler

@[expose] public section

noncomputable section

private lemma forall_fin_four_cl {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (m : Fin 4) : P m := by fin_cases m; exacts [h0, h1, h2, h3]

private lemma max_sub_zero_eq_neg_negPart_sub (a b : ℝ) : max (a - b) 0 = -negPart (b - a) := by
  rw [← posPart_neg, neg_sub, posPart_def]

private lemma oneParamProb_eq_add_sub_cl (r : ℝ) (αL αR : Fin 2 → ℝ) (p q : Fin 2) :
    oneParamProb r αL αR p q =
      stratifiedProb αL αR p q + r * (dispersedProb αL αR p q - stratifiedProb αL αR p q) := by
  rw [oneParamProb_def]; ring

section ContLimit

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Stratified right-interface Lagrangian flux $F^{lag}_{strat, i+1/2}$ (`r = 0`). -/
def stratRightLagFlux (αI αIp : Fin 2 → ℝ) (FlagR : Fin 2 → Fin 2 → V)
    (βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) : V :=
  demRightNonConsFlux (stratifiedProb αI αIp) FlagR βR k l
theorem stratRightLagFlux_def (αI αIp : Fin 2 → ℝ) (FlagR : Fin 2 → Fin 2 → V)
    (βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    stratRightLagFlux αI αIp FlagR βR k l =
      demRightNonConsFlux (stratifiedProb αI αIp) FlagR βR k l := rfl

/-- Stratified left-interface Lagrangian flux $F^{lag}_{strat, i-1/2}$ (`r = 0`). -/
def stratLeftLagFlux (αIm αI : Fin 2 → ℝ) (FlagL : Fin 2 → Fin 2 → V)
    (βL : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) : V :=
  demLeftNonConsFlux (stratifiedProb αIm αI) FlagL βL k l
theorem stratLeftLagFlux_def (αIm αI : Fin 2 → ℝ) (FlagL : Fin 2 → Fin 2 → V)
    (βL : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    stratLeftLagFlux αIm αI FlagL βL k l =
      demLeftNonConsFlux (stratifiedProb αIm αI) FlagL βL k l := rfl

/-- Dispersed right-interface Lagrangian flux $F^{lag}_{disp, i+1/2}$ (`r = 1`). -/
def dispRightLagFlux (αI αIp : Fin 2 → ℝ) (FlagR : Fin 2 → Fin 2 → V)
    (βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) : V :=
  demRightNonConsFlux (dispersedProb αI αIp) FlagR βR k l
theorem dispRightLagFlux_def (αI αIp : Fin 2 → ℝ) (FlagR : Fin 2 → Fin 2 → V)
    (βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    dispRightLagFlux αI αIp FlagR βR k l =
      demRightNonConsFlux (dispersedProb αI αIp) FlagR βR k l := rfl

/-- Dispersed left-interface Lagrangian flux $F^{lag}_{disp, i-1/2}$ (`r = 1`). -/
def dispLeftLagFlux (αIm αI : Fin 2 → ℝ) (FlagL : Fin 2 → Fin 2 → V)
    (βL : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) : V :=
  demLeftNonConsFlux (dispersedProb αIm αI) FlagL βL k l
theorem dispLeftLagFlux_def (αIm αI : Fin 2 → ℝ) (FlagL : Fin 2 → Fin 2 → V)
    (βL : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) :
    dispLeftLagFlux αIm αI FlagL βL k l =
      demLeftNonConsFlux (dispersedProb αIm αI) FlagL βL k l := rfl

/-- Stratified/dispersed boundary Lagrangian flux splitting (Appendix B.3, lines 1768–1800). -/
theorem demBoundaryLagFlux_eq_strat_add_disp (αIm αI αIp : Fin 2 → ℝ)
    (FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (rL rR : ℝ) :
    demBoundaryLagFlux (oneParamProb rL αIm αI) (oneParamProb rR αI αIp)
        FlagL FlagR βL βR k l =
      (stratLeftLagFlux αIm αI FlagL βL k l + stratRightLagFlux αI αIp FlagR βR k l) +
      (rL • (dispLeftLagFlux αIm αI FlagL βL k l - stratLeftLagFlux αIm αI FlagL βL k l) +
        rR • (dispRightLagFlux αI αIp FlagR βR k l - stratRightLagFlux αI αIp FlagR βR k l)) := by
  have hP : ∀ (r : ℝ) (αL αR : Fin 2 → ℝ), oneParamProb r αL αR = fun p q ↦
      stratifiedProb αL αR p q + r * (dispersedProb αL αR p q - stratifiedProb αL αR p q) :=
    fun r αL αR ↦ funext fun p ↦ funext fun q ↦ oneParamProb_eq_add_sub_cl r αL αR p q
  rw [demBoundaryLagFlux_def, hP rL αIm αI, hP rR αI αIp,
    demLeftNonConsFlux_add_prob, demLeftNonConsFlux_smul_prob, demLeftNonConsFlux_sub_prob,
    demRightNonConsFlux_add_prob, demRightNonConsFlux_smul_prob, demRightNonConsFlux_sub_prob,
    stratLeftLagFlux_def, stratRightLagFlux_def, dispLeftLagFlux_def, dispRightLagFlux_def]; abel

/-- Uniform-`r` rearrangement of the dispersed boundary contribution (Appendix B.3.2, line 1901). -/
theorem dispBoundaryLagFlux_of_eq_r (αIm αI αIp : Fin 2 → ℝ)
    (FlagL FlagR : Fin 2 → Fin 2 → V) (βL βR : Fin 2 → Fin 2 → ℝ) (k l : Fin 2) (r : ℝ) :
    r • (dispLeftLagFlux αIm αI FlagL βL k l - stratLeftLagFlux αIm αI FlagL βL k l) +
      r • (dispRightLagFlux αI αIp FlagR βR k l - stratRightLagFlux αI αIp FlagR βR k l) =
    -r • (stratLeftLagFlux αIm αI FlagL βL k l + stratRightLagFlux αI αIp FlagR βR k l) +
      r • (dispLeftLagFlux αIm αI FlagL βL k l + dispRightLagFlux αI αIp FlagR βR k l) := by
  simp only [smul_sub, smul_add, neg_smul]; abel

end ContLimit

/-- Upwind positive volume-fraction difference $\delta_i^+ \alpha^k$ (Appendix B.3.1, line 1843). -/
def upwindVolFracDiffPos (σlk αImk αIk αIpk : ℝ) : ℝ :=
  (posPart σlk / |σlk|) * posPart (αIk - αImk) - (negPart σlk / |σlk|) * posPart (αIpk - αIk)
theorem upwindVolFracDiffPos_def (σlk αImk αIk αIpk : ℝ) :
    upwindVolFracDiffPos σlk αImk αIk αIpk =
      (posPart σlk / |σlk|) * posPart (αIk - αImk) -
        (negPart σlk / |σlk|) * posPart (αIpk - αIk) := rfl

/-- Upwind negative volume-fraction difference $\delta_i^- \alpha^k$ (Appendix B.3.1, line 1845). -/
def upwindVolFracDiffNeg (σkl αImk αIk αIpk : ℝ) : ℝ :=
  -(posPart σkl / |σkl|) * negPart (αIk - αImk) + (negPart σkl / |σkl|) * negPart (αIpk - αIk)
theorem upwindVolFracDiffNeg_def (σkl αImk αIk αIpk : ℝ) :
    upwindVolFracDiffNeg σkl αImk αIk αIpk =
      -(posPart σkl / |σkl|) * negPart (αIk - αImk) +
        (negPart σkl / |σkl|) * negPart (αIpk - αIk) := rfl

/-- Exact upwind representation of $F^{lag}_{strat, i-1/2} + F^{lag}_{strat, i+1/2}$ under
saturation and frozen interface speeds (`\label{appendix:ContLimit}`, line 1849). -/
theorem stratLagFlux_sum_eq_upwind {V : Type*} [AddCommGroup V] [Module ℝ V]
    {αIm αI αIp : Fin 2 → ℝ} (hIm : IsSaturatedVolFrac αIm) (hI : IsSaturatedVolFrac αI)
    (hIp : IsSaturatedVolFrac αIp) (Flag : Fin 2 → Fin 2 → V) (σ : Fin 2 → Fin 2 → ℝ)
    {k l : Fin 2} (hkl : k ≠ l) (hσlk : σ l k ≠ 0) (hσkl : σ k l ≠ 0) :
    stratLeftLagFlux αIm αI Flag (fun p q ↦ contactFluxIndicator (σ p q)) k l +
      stratRightLagFlux αI αIp Flag (fun p q ↦ contactFluxIndicator (σ p q)) k l =
    upwindVolFracDiffPos (σ l k) (αIm k) (αI k) (αIp k) • Flag l k -
      upwindVolFracDiffNeg (σ k l) (αIm k) (αI k) (αIp k) • Flag k l := by
  have hIm_lk : αIm l - αI l = αI k - αIm k := by
    rw [hIm.eq_one_sub_of_ne hkl.symm, hI.eq_one_sub_of_ne hkl.symm]; ring
  have hI_lk : αI l - αIp l = αIp k - αI k := by
    rw [hI.eq_one_sub_of_ne hkl.symm, hIp.eq_one_sub_of_ne hkl.symm]; ring
  rw [stratLeftLagFlux_def, stratRightLagFlux_def, demLeftNonConsFlux_def, demRightNonConsFlux_def,
    stratifiedProb_of_ne αIm αI hkl.symm, stratifiedProb_of_ne αIm αI hkl,
    stratifiedProb_of_ne αI αIp hkl.symm, stratifiedProb_of_ne αI αIp hkl, hIm_lk, hI_lk,
    posPart_contactFluxIndicator_eq_div_abs hσlk, posPart_contactFluxIndicator_eq_div_abs hσkl,
    posPart_neg_contactFluxIndicator_eq_div_abs hσlk,
    posPart_neg_contactFluxIndicator_eq_div_abs hσkl,
    max_sub_zero_eq_neg_negPart_sub (αIm k) (αI k),
    max_sub_zero_eq_neg_negPart_sub (αI k) (αIp k),
    upwindVolFracDiffPos_def, upwindVolFracDiffNeg_def]
  simp only [← posPart_def, ← mul_smul, sub_eq_add_neg, ← neg_smul]
  rw [add_add_add_comm]; congr 1 <;> · rw [← add_smul]; congr 1; ring

/-- Symmetric–antisymmetric splitting identity (Appendix B.3.1, lines 1870–1875). -/
theorem stratifiedLagSplitting_identity (dPos dNeg S AS : ℝ) (hd : dPos - dNeg ≠ 0) :
    dPos * (S + AS) - dNeg * (S - AS) =
      (dPos - dNeg) * (S + ((dPos + dNeg) / (dPos - dNeg)) * AS) := by
  field_simp [hd]; ring

/-- Interfacial pressure $p_I := p'_I + \mathrm{sign}(\partial_x \alpha_k) \frac{Z_k Z_l}{Z_k + Z_l}
(u_l - u_k)$ (`\label{interfacials}`). -/
def interfacialPressure (Zk Zl pk pl uk ul sgn_dα : ℝ) : ℝ :=
  meanInterfacialPressure Zk Zl pk pl + sgn_dα * (Zk * Zl / (Zk + Zl) * (ul - uk))
theorem interfacialPressure_def (Zk Zl pk pl uk ul sgn_dα : ℝ) :
    interfacialPressure Zk Zl pk pl uk ul sgn_dα =
      meanInterfacialPressure Zk Zl pk pl + sgn_dα * (Zk * Zl / (Zk + Zl) * (ul - uk)) := rfl

/-- Interfacial velocity $u_I := u'_I + \mathrm{sign}(\partial_x \alpha_k) \frac{1}{Z_k + Z_l}
(p_l - p_k)$ (`\label{interfacials}`, line 1889). -/
def interfacialVelocity (Zk Zl pk pl uk ul sgn_dα : ℝ) : ℝ :=
  meanInterfacialVelocity Zk Zl uk ul + sgn_dα * ((pl - pk) / (Zk + Zl))
theorem interfacialVelocity_def (Zk Zl pk pl uk ul sgn_dα : ℝ) :
    interfacialVelocity Zk Zl pk pl uk ul sgn_dα =
      meanInterfacialVelocity Zk Zl uk ul + sgn_dα * ((pl - pk) / (Zk + Zl)) := rfl

/-- Concrete witness showing `interfacialVelocity` differs from the `main.tex:872` printed display
`meanInterfacialVelocity Zk Zl uk ul + sgn_dα * ((ul - uk) / (Zk + Zl))`. -/
theorem interfacialVelocity_ne_printed :
    ∃ (Zk Zl pk pl uk ul sgn_dα : ℝ),
      0 < Zk ∧ 0 < Zl ∧ sgn_dα ∈ ({-1, 1} : Set ℝ) ∧
      interfacialVelocity Zk Zl pk pl uk ul sgn_dα ≠
        meanInterfacialVelocity Zk Zl uk ul + sgn_dα * ((ul - uk) / (Zk + Zl)) := by
  refine ⟨1, 1, 1, 3, 10, 10, 1, zero_lt_one, zero_lt_one, by simp, ?_⟩
  rw [interfacialVelocity_def, meanInterfacialVelocity_def]
  norm_num

/-- Stratified non-conservative interfacial vector $[-u_I, 0, p_I, p_I u_I]^T$ (`\label{ConLim}`,
`\label{interfacials}`). -/
def stratifiedInterfacialVec (uI pI : ℝ) : Fin 4 → ℝ := ![-uI, 0, pI, pI * uI]
theorem stratifiedInterfacialVec_def (uI pI : ℝ) :
    stratifiedInterfacialVec uI pI = ![-uI, 0, pI, pI * uI] := rfl
@[simp, grind =] theorem stratifiedInterfacialVec_zero (uI pI : ℝ) :
    stratifiedInterfacialVec uI pI 0 = -uI := rfl
@[simp, grind =] theorem stratifiedInterfacialVec_one (uI pI : ℝ) :
    stratifiedInterfacialVec uI pI 1 = 0 := rfl
@[simp, grind =] theorem stratifiedInterfacialVec_two (uI pI : ℝ) :
    stratifiedInterfacialVec uI pI 2 = pI := rfl
@[simp, grind =] theorem stratifiedInterfacialVec_three (uI pI : ℝ) :
    stratifiedInterfacialVec uI pI 3 = pI * uI := rfl

/-- Exact algebraic equivalence connecting `stratLeftLagFlux + stratRightLagFlux` (on the
4-component acoustic Lagrangian flux `![-σ, 0, p*, p* * σ]`) to
`stratifiedInterfacialVec (interfacialVelocity ...) (interfacialPressure ...)` in the increasing
(`αIm k ≤ αI k ≤ αIp k`, sign `+1`) and decreasing (`αIp k ≤ αI k ≤ αIm k`, sign `-1`) regimes
(Appendix B.3.1, `\label{ConLim}`, `\label{interfacials}`). -/
theorem stratLagFlux_sum_acoustic_eq (Z u press : Fin 2 → ℝ)
    {αIm αI αIp : Fin 2 → ℝ} (hIm : αIm 0 + αIm 1 = 1) (hI : αI 0 + αI 1 = 1)
    (hIp : αIp 0 + αIp 1 = 1) {k l : Fin 2} (hkl : k ≠ l) :
    let σ := fun p q ↦ acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q)
    let pStar := fun p q ↦ acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q)
    let Flag : Fin 2 → Fin 2 → Fin 4 → ℝ := fun p q ↦ ![-σ p q, 0, pStar p q, pStar p q * σ p q]
    let β : Fin 2 → Fin 2 → ℝ := fun p q ↦ contactFluxIndicator (σ p q)
    (αIm k ≤ αI k → αI k ≤ αIp k →
      stratLeftLagFlux αIm αI Flag β k l + stratRightLagFlux αI αIp Flag β k l =
        (if 0 ≤ σ l k then αI k - αIm k else αIp k - αI k) •
          stratifiedInterfacialVec
            (interfacialVelocity (Z k) (Z l) (press k) (press l) (u k) (u l) 1)
            (interfacialPressure (Z k) (Z l) (press k) (press l) (u k) (u l) 1)) ∧
    (αIp k ≤ αI k → αI k ≤ αIm k →
      stratLeftLagFlux αIm αI Flag β k l + stratRightLagFlux αI αIp Flag β k l =
        (if 0 ≤ σ k l then αI k - αIm k else αIp k - αI k) •
          stratifiedInterfacialVec
            (interfacialVelocity (Z k) (Z l) (press k) (press l) (u k) (u l) (-1))
            (interfacialPressure (Z k) (Z l) (press k) (press l) (u k) (u l) (-1))) := by
  dsimp only
  have hsum_kl : ∀ α : Fin 2 → ℝ, α 0 + α 1 = 1 → α k + α l = 1 := fun α h ↦ by
    fin_cases k <;> fin_cases l <;> simp_all [add_comm]
  have hIm_lk : αIm l - αI l = αI k - αIm k := by linarith [hsum_kl αIm hIm, hsum_kl αI hI]
  have hI_lk : αI l - αIp l = αIp k - αI k := by linarith [hsum_kl αI hI, hsum_kl αIp hIp]
  have hu_pos : acousticContactSpeed (Z l) (Z k) (u l) (u k) (press l) (press k) =
      interfacialVelocity (Z k) (Z l) (press k) (press l) (u k) (u l) 1 := by
    rw [acousticContactSpeed_def, acousticSymSpeed_def, meanInterfacialVelocity_def,
      acousticAntiSymSpeed_def, interfacialVelocity_def, meanInterfacialVelocity_def,
      add_comm (Z l) (Z k)]; ring
  have hp_pos : acousticStarPressure (Z l) (Z k) (u l) (u k) (press l) (press k) =
      interfacialPressure (Z k) (Z l) (press k) (press l) (u k) (u l) 1 := by
    rw [acousticStarPressure_def, meanInterfacialPressure_def, interfacialPressure_def,
      meanInterfacialPressure_def, add_comm (Z l) (Z k)]; ring
  have hu_neg : acousticContactSpeed (Z k) (Z l) (u k) (u l) (press k) (press l) =
      interfacialVelocity (Z k) (Z l) (press k) (press l) (u k) (u l) (-1) := by
    rw [acousticContactSpeed_def, acousticSymSpeed_def, meanInterfacialVelocity_def,
      acousticAntiSymSpeed_def, interfacialVelocity_def, meanInterfacialVelocity_def]; ring
  have hp_neg : acousticStarPressure (Z k) (Z l) (u k) (u l) (press k) (press l) =
      interfacialPressure (Z k) (Z l) (press k) (press l) (u k) (u l) (-1) := by
    rw [acousticStarPressure_def, meanInterfacialPressure_def, interfacialPressure_def,
      meanInterfacialPressure_def]; ring
  have hFlag_pos : ![-acousticContactSpeed (Z l) (Z k) (u l) (u k) (press l) (press k), 0,
      acousticStarPressure (Z l) (Z k) (u l) (u k) (press l) (press k),
      acousticStarPressure (Z l) (Z k) (u l) (u k) (press l) (press k) *
        acousticContactSpeed (Z l) (Z k) (u l) (u k) (press l) (press k)] =
      stratifiedInterfacialVec (interfacialVelocity (Z k) (Z l) (press k) (press l) (u k) (u l) 1)
        (interfacialPressure (Z k) (Z l) (press k) (press l) (u k) (u l) 1) := by
    rw [stratifiedInterfacialVec_def, hu_pos, hp_pos]
  have hFlag_neg : ![-acousticContactSpeed (Z k) (Z l) (u k) (u l) (press k) (press l), 0,
      acousticStarPressure (Z k) (Z l) (u k) (u l) (press k) (press l),
      acousticStarPressure (Z k) (Z l) (u k) (u l) (press k) (press l) *
        acousticContactSpeed (Z k) (Z l) (u k) (u l) (press k) (press l)] =
      stratifiedInterfacialVec
        (interfacialVelocity (Z k) (Z l) (press k) (press l) (u k) (u l) (-1))
        (interfacialPressure (Z k) (Z l) (press k) (press l) (u k) (u l) (-1)) := by
    rw [stratifiedInterfacialVec_def, hu_neg, hp_neg]
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · rw [stratLeftLagFlux_def, stratRightLagFlux_def, demLeftNonConsFlux_def,
      demRightNonConsFlux_def, stratifiedProb_of_ne αIm αI hkl.symm,
      stratifiedProb_of_ne αIm αI hkl, stratifiedProb_of_ne αI αIp hkl.symm,
      stratifiedProb_of_ne αI αIp hkl, hIm_lk, hI_lk,
      max_eq_left (sub_nonneg.mpr h1), max_eq_right (sub_nonpos.mpr h1),
      max_eq_left (sub_nonneg.mpr h2), max_eq_right (sub_nonpos.mpr h2)]
    simp only [zero_smul, smul_zero, sub_zero, hFlag_pos, ← mul_smul, ← add_smul,
      posPart_contactFluxIndicator, posPart_neg_contactFluxIndicator]
    congr 1; split_ifs <;> ring
  · rw [stratLeftLagFlux_def, stratRightLagFlux_def, demLeftNonConsFlux_def,
      demRightNonConsFlux_def, stratifiedProb_of_ne αIm αI hkl.symm,
      stratifiedProb_of_ne αIm αI hkl, stratifiedProb_of_ne αI αIp hkl.symm,
      stratifiedProb_of_ne αI αIp hkl, hIm_lk, hI_lk,
      max_eq_right (sub_nonpos.mpr h2), max_eq_left (sub_nonneg.mpr h2),
      max_eq_right (sub_nonpos.mpr h1), max_eq_left (sub_nonneg.mpr h1)]
    simp only [zero_smul, smul_zero, zero_sub, hFlag_neg, ← mul_smul, ← neg_smul, ← add_smul,
      posPart_contactFluxIndicator, posPart_neg_contactFluxIndicator]
    congr 1; split_ifs <;> ring

private lemma tendsto_shift_nhdsWithin_Ioi (x s : ℝ) :
    Filter.Tendsto (fun Δx : ℝ ↦ x + s * Δx) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
  have h : Filter.Tendsto (fun Δx : ℝ ↦ x + s * Δx) (nhdsWithin 0 (Set.Ioi 0)) (nhds (x + s * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul continuousWithinAt_id)
  simpa only [mul_zero, add_zero] using h

private lemma tendsto_forward_diff_quot_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    Filter.Tendsto (fun Δx ↦ (f (x + Δx) - f x) / Δx) (nhdsWithin 0 (Set.Ioi 0)) (nhds f') := by
  have hmap : Filter.Tendsto (fun Δx : ℝ ↦ x + Δx) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin x {x}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [one_mul] using tendsto_shift_nhdsWithin_Ioi x 1)
      (by filter_upwards [self_mem_nhdsWithin] with Δx (hΔ : 0 < Δx); simp [hΔ.ne'])
  refine ((hasDerivAt_iff_tendsto_slope.mp hf).comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δx _
  simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]

private lemma tendsto_backward_diff_quot_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    Filter.Tendsto (fun Δx ↦ (f x - f (x - Δx)) / Δx) (nhdsWithin 0 (Set.Ioi 0)) (nhds f') := by
  have hmap : Filter.Tendsto (fun Δx : ℝ ↦ x - Δx) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin x {x}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [neg_one_mul, ← sub_eq_add_neg] using tendsto_shift_nhdsWithin_Ioi x (-1))
      (by filter_upwards [self_mem_nhdsWithin] with Δx (hΔ : 0 < Δx)
          simp [Set.mem_compl_iff, sub_eq_self, hΔ.ne'])
  refine ((hasDerivAt_iff_tendsto_slope.mp hf).comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δx _
  simp only [Function.comp_apply, slope_def_field, sub_sub_cancel_left, div_neg, ← neg_div, neg_sub]

private lemma le_of_sub_div_neg {a b Δx : ℝ} (hΔ : 0 < Δx) (h : (a - b) / Δx < 0) : a ≤ b := by
  have hmul : (a - b) / Δx * Δx < 0 := mul_neg_of_neg_of_pos h hΔ
  rw [div_mul_cancel₀ _ hΔ.ne'] at hmul; linarith

private lemma le_of_sub_div_pos {a b Δx : ℝ} (hΔ : 0 < Δx) (h : 0 < (a - b) / Δx) : b ≤ a := by
  have hmul : 0 < (a - b) / Δx * Δx := mul_pos h hΔ
  rw [div_mul_cancel₀ _ hΔ.ne'] at hmul; linarith

private def phaseCellVolFrac (αk : ℝ → ℝ) (k : Fin 2) (y : ℝ) (p : Fin 2) : ℝ :=
  if p = k then αk y else 1 - αk y

private def acousticLagFlux (Z u press : Fin 2 → ℝ) (p q : Fin 2) : Fin 4 → ℝ :=
  let σ := acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q)
  let pStar := acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q)
  ![-σ, 0, pStar, pStar * σ]

private def acousticContactInd (Z u press : Fin 2 → ℝ) (p q : Fin 2) : ℝ :=
  contactFluxIndicator (acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q))

private lemma acousticLagFlux_zero (Z u press : Fin 2 → ℝ) (p q : Fin 2) :
    acousticLagFlux Z u press p q 0 =
      -acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q) := rfl

private lemma acousticLagFlux_two (Z u press : Fin 2 → ℝ) (p q : Fin 2) :
    acousticLagFlux Z u press p q 2 =
      acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q) := rfl

private lemma dispLagFlux_sum_of_lt_half {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k l : Fin 2} (hkl : k ≠ l) {αk : ℝ → ℝ} {x Δx : ℝ}
    (hx_lt : αk x < 1 / 2) (hpl_lt : αk (x + Δx) < 1 / 2) (hmn_lt : αk (x - Δx) < 1 / 2)
    (Flag : Fin 2 → Fin 2 → V) (β : Fin 2 → Fin 2 → ℝ) :
    dispLeftLagFlux (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x) Flag β k l +
      dispRightLagFlux (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx)) Flag β k l =
    (posPart (β l k) * αk x + posPart (-β l k) * αk (x + Δx)) • Flag l k -
      (posPart (β k l) * αk (x - Δx) + posPart (-β k l) * αk x) • Flag k l := by
  have hα_k : ∀ y : ℝ, phaseCellVolFrac αk k y k = αk y := fun y ↦ by simp [phaseCellVolFrac]
  have hα_l : ∀ y : ℝ, phaseCellVolFrac αk k y l = 1 - αk y :=
    fun y ↦ by simp [phaseCellVolFrac, hkl.symm]
  rw [dispLeftLagFlux_def, dispRightLagFlux_def, demLeftNonConsFlux_def, demRightNonConsFlux_def,
    dispersedProb_of_ne (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x) hkl.symm,
    dispersedProb_of_ne (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x) hkl,
    dispersedProb_of_ne (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx)) hkl.symm,
    dispersedProb_of_ne (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx)) hkl,
    hα_k, hα_k, hα_k, hα_l, hα_l, hα_l,
    min_eq_right (by linarith : αk x ≤ 1 - αk (x - Δx)),
    min_eq_left (by linarith : αk (x - Δx) ≤ 1 - αk x),
    min_eq_right (by linarith : αk (x + Δx) ≤ 1 - αk x),
    min_eq_left (by linarith : αk x ≤ 1 - αk (x + Δx))]
  simp only [← mul_smul, add_smul, sub_eq_add_neg]
  abel

/-- Continuous limit of the stratified boundary Lagrangian flux divided by `Δx` as `Δx → 0+`
(Appendix B.3.1, `\label{ConLim}`, `main.tex:1879`). Here `α_cell y p = if p = k then αk y
else 1 - αk y` (specializing to `![αk y, 1 - αk y]` at `k = 0, l = 1`). -/
theorem tendsto_stratLagFlux_div_dx (Z u press : Fin 2 → ℝ) {αk : ℝ → ℝ} {dα x : ℝ}
    (hα : HasDerivAt αk dα x) (hdα : dα ≠ 0) {k l : Fin 2} (hkl : k ≠ l) :
    let α_cell : ℝ → Fin 2 → ℝ := fun y p ↦ if p = k then αk y else 1 - αk y
    let σ := fun p q ↦ acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q)
    let pStar := fun p q ↦ acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q)
    let Flag : Fin 2 → Fin 2 → Fin 4 → ℝ := fun p q ↦ ![-σ p q, 0, pStar p q, pStar p q * σ p q]
    let β : Fin 2 → Fin 2 → ℝ := fun p q ↦ contactFluxIndicator (σ p q)
    let uI := interfacialVelocity (Z k) (Z l) (press k) (press l) (u k) (u l) (Real.sign dα)
    let pI := interfacialPressure (Z k) (Z l) (press k) (press l) (u k) (u l) (Real.sign dα)
    Filter.Tendsto
      (fun Δx ↦ (1 / Δx) •
        (stratLeftLagFlux (α_cell (x - Δx)) (α_cell x) Flag β k l +
          stratRightLagFlux (α_cell x) (α_cell (x + Δx)) Flag β k l))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (dα • stratifiedInterfacialVec uI pI)) := by
  change Filter.Tendsto
    (fun Δx ↦ (1 / Δx) •
      (stratLeftLagFlux (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x)
          (acousticLagFlux Z u press) (acousticContactInd Z u press) k l +
        stratRightLagFlux (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx))
          (acousticLagFlux Z u press) (acousticContactInd Z u press) k l))
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds (dα • stratifiedInterfacialVec
      (interfacialVelocity (Z k) (Z l) (press k) (press l) (u k) (u l) (Real.sign dα))
      (interfacialPressure (Z k) (Z l) (press k) (press l) (u k) (u l) (Real.sign dα))))
  let σ := fun p q ↦ acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q)
  have hsum_cell : ∀ y : ℝ, phaseCellVolFrac αk k y 0 + phaseCellVolFrac αk k y 1 = 1 :=
    fun y ↦ by fin_cases k <;> simp [phaseCellVolFrac]
  have hα_at : ∀ y : ℝ, phaseCellVolFrac αk k y k = αk y := fun y ↦ by simp [phaseCellVolFrac]
  have hfwd := tendsto_forward_diff_quot_of_hasDerivAt hα
  have hbkwd := tendsto_backward_diff_quot_of_hasDerivAt hα
  rcases lt_trichotomy dα 0 with hd_neg | rfl | hd_pos
  · rw [Real.sign_of_neg hd_neg]
    let v := stratifiedInterfacialVec
      (interfacialVelocity (Z k) (Z l) (press k) (press l) (u k) (u l) (-1))
      (interfacialPressure (Z k) (Z l) (press k) (press l) (u k) (u l) (-1))
    have hev : (fun Δx ↦ (1 / Δx) •
          (stratLeftLagFlux (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x)
              (acousticLagFlux Z u press) (acousticContactInd Z u press) k l +
            stratRightLagFlux (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx))
              (acousticLagFlux Z u press) (acousticContactInd Z u press) k l))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun Δx ↦ (if 0 ≤ σ k l then
          (αk x - αk (x - Δx)) / Δx else (αk (x + Δx) - αk x) / Δx) • v := by
      filter_upwards [self_mem_nhdsWithin, hfwd.eventually (Iio_mem_nhds hd_neg),
        hbkwd.eventually (Iio_mem_nhds hd_neg)] with Δx (hΔ : 0 < Δx) hq1 hq2
      rw [show stratLeftLagFlux (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x)
          (acousticLagFlux Z u press) (acousticContactInd Z u press) k l +
        stratRightLagFlux (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx))
          (acousticLagFlux Z u press) (acousticContactInd Z u press) k l =
        (if 0 ≤ σ k l then phaseCellVolFrac αk k x k - phaseCellVolFrac αk k (x - Δx) k
          else phaseCellVolFrac αk k (x + Δx) k - phaseCellVolFrac αk k x k) • v from
        (stratLagFlux_sum_acoustic_eq Z u press (hsum_cell (x - Δx)) (hsum_cell x)
          (hsum_cell (x + Δx)) hkl).2
          (by rw [hα_at, hα_at]; exact le_of_sub_div_neg hΔ hq1)
          (by rw [hα_at, hα_at]; exact le_of_sub_div_neg hΔ hq2), smul_smul]
      simp only [hα_at]; congr 1; split_ifs <;> ring
    refine Filter.Tendsto.congr' hev.symm ?_
    by_cases hσ : 0 ≤ σ k l
    · exact (hbkwd.smul_const v).congr fun Δx ↦ by simp [hσ]
    · exact (hfwd.smul_const v).congr fun Δx ↦ by simp [hσ]
  · exact (hdα rfl).elim
  · rw [Real.sign_of_pos hd_pos]
    let v := stratifiedInterfacialVec
      (interfacialVelocity (Z k) (Z l) (press k) (press l) (u k) (u l) 1)
      (interfacialPressure (Z k) (Z l) (press k) (press l) (u k) (u l) 1)
    have hev : (fun Δx ↦ (1 / Δx) •
          (stratLeftLagFlux (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x)
              (acousticLagFlux Z u press) (acousticContactInd Z u press) k l +
            stratRightLagFlux (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx))
              (acousticLagFlux Z u press) (acousticContactInd Z u press) k l))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun Δx ↦ (if 0 ≤ σ l k then
          (αk x - αk (x - Δx)) / Δx else (αk (x + Δx) - αk x) / Δx) • v := by
      filter_upwards [self_mem_nhdsWithin, hfwd.eventually (Ioi_mem_nhds hd_pos),
        hbkwd.eventually (Ioi_mem_nhds hd_pos)] with Δx (hΔ : 0 < Δx) hq1 hq2
      rw [show stratLeftLagFlux (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x)
          (acousticLagFlux Z u press) (acousticContactInd Z u press) k l +
        stratRightLagFlux (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx))
          (acousticLagFlux Z u press) (acousticContactInd Z u press) k l =
        (if 0 ≤ σ l k then phaseCellVolFrac αk k x k - phaseCellVolFrac αk k (x - Δx) k
          else phaseCellVolFrac αk k (x + Δx) k - phaseCellVolFrac αk k x k) • v from
        (stratLagFlux_sum_acoustic_eq Z u press (hsum_cell (x - Δx)) (hsum_cell x)
          (hsum_cell (x + Δx)) hkl).1
          (by rw [hα_at, hα_at]; exact le_of_sub_div_pos hΔ hq2)
          (by rw [hα_at, hα_at]; exact le_of_sub_div_pos hΔ hq1), smul_smul]
      simp only [hα_at]; congr 1; split_ifs <;> ring
    refine Filter.Tendsto.congr' hev.symm ?_
    by_cases hσ : 0 ≤ σ l k
    · exact (hbkwd.smul_const v).congr fun Δx ↦ by simp [hσ]
    · exact (hfwd.smul_const v).congr fun Δx ↦ by simp [hσ]

/-- Discrete dispersed upwind coefficient $\alpha^{disp}_{pq}$ (Appendix B.3.2, lines 1930–1931). -/
def dispUpwindCoeff (σ αLm αL0 αR0 αRp : ℝ) : ℝ :=
  -(negPart σ / |σ|) * min αL0 αRp + (posPart σ / |σ|) * min αLm αR0
theorem dispUpwindCoeff_def (σ αLm αL0 αR0 αRp : ℝ) :
    dispUpwindCoeff σ αLm αL0 αR0 αRp =
      -(negPart σ / |σ|) * min αL0 αRp + (posPart σ / |σ|) * min αLm αR0 := rfl

/-- Exact representation of $F^{lag}_{disp, i-1/2} + F^{lag}_{disp, i+1/2}$ via `dispUpwindCoeff`
(Appendix B.3.2, line 1926). -/
theorem dispLagFlux_sum_eq_coeff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (αIm αI αIp : Fin 2 → ℝ) (Flag : Fin 2 → Fin 2 → V) (σ : Fin 2 → Fin 2 → ℝ)
    {k l : Fin 2} (hkl : k ≠ l) (hσlk : σ l k ≠ 0) (hσkl : σ k l ≠ 0) :
    dispLeftLagFlux αIm αI Flag (fun p q ↦ contactFluxIndicator (σ p q)) k l +
      dispRightLagFlux αI αIp Flag (fun p q ↦ contactFluxIndicator (σ p q)) k l =
    dispUpwindCoeff (σ l k) (αIm l) (αI l) (αI k) (αIp k) • Flag l k -
      dispUpwindCoeff (σ k l) (αIm k) (αI k) (αI l) (αIp l) • Flag k l := by
  rw [dispLeftLagFlux_def, dispRightLagFlux_def, demLeftNonConsFlux_def, demRightNonConsFlux_def,
    dispersedProb_of_ne αIm αI hkl.symm, dispersedProb_of_ne αIm αI hkl,
    dispersedProb_of_ne αI αIp hkl.symm, dispersedProb_of_ne αI αIp hkl,
    posPart_contactFluxIndicator_eq_div_abs hσlk, posPart_contactFluxIndicator_eq_div_abs hσkl,
    posPart_neg_contactFluxIndicator_eq_div_abs hσlk,
    posPart_neg_contactFluxIndicator_eq_div_abs hσkl, dispUpwindCoeff_def, dispUpwindCoeff_def]
  simp only [← mul_smul, sub_eq_add_neg, ← neg_smul]
  rw [add_add_add_comm]; congr 1 <;> · rw [← add_smul]; congr 1; ring

/-- Continuous limit of the dispersed boundary Lagrangian flux divided by `Δx` as `Δx → 0+` for
a minority phase (`αk x < 1 / 2`) at mechanical equilibrium (`u k = u l`, `press k = press l`)
(Appendix B.3.2, `main.tex:1935`). Note that `(hu : u k = u l)` and `(hp : press k = press l)` are
the equilibrium-restricted hypotheses of Appendix B.3.2 (`main.tex:1935`), since off mechanical
equilibrium `dispLeftLagFlux + dispRightLagFlux` converges to `αk x • (Flag l k - Flag k l) ≠ 0`
so `(1 / Δx) • (...)` diverges as `Δx → 0+` (see `not_tendsto_dispLagFlux_div_dx_of_offEquil`). -/
theorem tendsto_dispLagFlux_div_dx (Z u press : Fin 2 → ℝ) {k l : Fin 2} (hkl : k ≠ l)
    (hZ : Z k + Z l ≠ 0) (hu : u k = u l) (hp : press k = press l)
    {αk : ℝ → ℝ} {dα x : ℝ} (hα_lt : αk x < 1 / 2)
    (hα : HasDerivAt αk dα x) :
    let α_cell : ℝ → Fin 2 → ℝ := fun y p ↦ if p = k then αk y else 1 - αk y
    let σ := fun p q ↦ acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q)
    let pStar := fun p q ↦ acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q)
    let Flag : Fin 2 → Fin 2 → Fin 4 → ℝ := fun p q ↦ ![-σ p q, 0, pStar p q, pStar p q * σ p q]
    let β : Fin 2 → Fin 2 → ℝ := fun p q ↦ contactFluxIndicator (σ p q)
    Filter.Tendsto
      (fun Δx ↦ (1 / Δx) •
        (dispLeftLagFlux (α_cell (x - Δx)) (α_cell x) Flag β k l +
          dispRightLagFlux (α_cell x) (α_cell (x + Δx)) Flag β k l))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (dα • stratifiedInterfacialVec (u k) (press k))) := by
  change Filter.Tendsto
    (fun Δx ↦ (1 / Δx) •
      (dispLeftLagFlux (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x)
          (acousticLagFlux Z u press) (acousticContactInd Z u press) k l +
        dispRightLagFlux (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx))
          (acousticLagFlux Z u press) (acousticContactInd Z u press) k l))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (dα • stratifiedInterfacialVec (u k) (press k)))
  have hσ_eq : ∀ a b : Fin 2, Z a + Z b ≠ 0 → u a = u b → press a = press b →
      acousticContactSpeed (Z a) (Z b) (u a) (u b) (press a) (press b) = u a :=
    fun a b hZab hu' hp' ↦ by
      rw [acousticContactSpeed_def, acousticSymSpeed_def, acousticAntiSymSpeed_def, hu', hp',
        meanInterfacialVelocity_self hZab, sub_self, zero_div, sub_zero]
  have hp_eq : ∀ a b : Fin 2, Z a + Z b ≠ 0 → u a = u b → press a = press b →
      acousticStarPressure (Z a) (Z b) (u a) (u b) (press a) (press b) = press a :=
    fun a b hZab hu' hp' ↦ by
      rw [acousticStarPressure_def, hu', hp', meanInterfacialPressure_self hZab, sub_self,
        mul_zero, zero_div, sub_zero]
  have hZ' : Z l + Z k ≠ 0 := by rwa [add_comm]
  have hσ_kl := hσ_eq k l hZ hu hp
  have hσ_lk : acousticContactSpeed (Z l) (Z k) (u l) (u k) (press l) (press k) = u k :=
    (hσ_eq l k hZ' hu.symm hp.symm).trans hu.symm
  have hp_kl := hp_eq k l hZ hu hp
  have hp_lk : acousticStarPressure (Z l) (Z k) (u l) (u k) (press l) (press k) = press k :=
    (hp_eq l k hZ' hu.symm hp.symm).trans hp.symm
  have hFlag_eq : ∀ p q : Fin 2,
      acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q) = u k →
      acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q) = press k →
      acousticLagFlux Z u press p q = stratifiedInterfacialVec (u k) (press k) := fun p q h1 h2 ↦ by
    change ![-acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q), 0,
      acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q),
      acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q) *
        acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q)] = _
    rw [h1, h2, stratifiedInterfacialVec_def]
  have hFlag_kl := hFlag_eq k l hσ_kl hp_kl
  have hFlag_lk := hFlag_eq l k hσ_lk hp_lk
  have hβ_kl : acousticContactInd Z u press k l = contactFluxIndicator (u k) := by
    rw [acousticContactInd, hσ_kl]
  have hβ_lk : acousticContactInd Z u press l k = contactFluxIndicator (u k) := by
    rw [acousticContactInd, hσ_lk]
  have hplus := hα.continuousAt.tendsto.comp (show Filter.Tendsto (fun Δx : ℝ ↦ x + Δx)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds x) by
    simpa only [one_mul] using tendsto_shift_nhdsWithin_Ioi x 1)
  have hminus := hα.continuousAt.tendsto.comp (show Filter.Tendsto (fun Δx : ℝ ↦ x - Δx)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds x) by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using tendsto_shift_nhdsWithin_Ioi x (-1))
  have hfwd := tendsto_forward_diff_quot_of_hasDerivAt hα
  have hbkwd := tendsto_backward_diff_quot_of_hasDerivAt hα
  have hev : (fun Δx ↦ (1 / Δx) •
        (dispLeftLagFlux (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x)
            (acousticLagFlux Z u press) (acousticContactInd Z u press) k l +
          dispRightLagFlux (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx))
            (acousticLagFlux Z u press) (acousticContactInd Z u press) k l))
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun Δx ↦ (if 0 ≤ u k then (αk x - αk (x - Δx)) / Δx else (αk (x + Δx) - αk x) / Δx) •
        stratifiedInterfacialVec (u k) (press k) := by
    filter_upwards [self_mem_nhdsWithin, hplus.eventually (Iio_mem_nhds hα_lt),
      hminus.eventually (Iio_mem_nhds hα_lt)] with Δx _ hpl_lt hmn_lt
    rw [dispLagFlux_sum_of_lt_half hkl hα_lt hpl_lt hmn_lt (acousticLagFlux Z u press)
      (acousticContactInd Z u press), hFlag_kl, hFlag_lk, hβ_kl, hβ_lk,
      posPart_contactFluxIndicator, posPart_neg_contactFluxIndicator, ← sub_smul, smul_smul]
    congr 1; split_ifs <;> ring
  refine Filter.Tendsto.congr' hev.symm ?_
  by_cases hu0 : 0 ≤ u k
  · exact (hbkwd.smul_const (stratifiedInterfacialVec (u k) (press k))).congr fun Δx ↦ by simp [hu0]
  · exact (hfwd.smul_const (stratifiedInterfacialVec (u k) (press k))).congr fun Δx ↦ by simp [hu0]

/-- Off mechanical equilibrium (`u k ≠ u l ∨ press k ≠ press l`), the dispersed boundary
Lagrangian flux sum `dispLeftLagFlux + dispRightLagFlux` divided by `Δx` does not converge to any
limit `L : Fin 4 → ℝ` as `Δx → 0+`, because the unscaled flux sum converges to
`αk x • (Flag l k - Flag k l) ≠ 0` (`main.tex:1935`). -/
theorem not_tendsto_dispLagFlux_div_dx_of_offEquil (Z u press : Fin 2 → ℝ) {k l : Fin 2}
    (hkl : k ≠ l) (hZk : 0 < Z k) (hZl : 0 < Z l) (hne : u k ≠ u l ∨ press k ≠ press l)
    {αk : ℝ → ℝ} {x : ℝ} (hα_pos : 0 < αk x) (hα_lt : αk x < 1 / 2)
    (hα_cont : ContinuousAt αk x) :
    let α_cell : ℝ → Fin 2 → ℝ := fun y p ↦ if p = k then αk y else 1 - αk y
    let σ := fun p q ↦ acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q)
    let Flag : Fin 2 → Fin 2 → Fin 4 → ℝ := fun p q ↦
      let pStar := acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q)
      ![-σ p q, 0, pStar, pStar * σ p q]
    ∀ L : Fin 4 → ℝ, ¬ Filter.Tendsto
      (fun Δx ↦ (1 / Δx) •
        (dispLeftLagFlux (α_cell (x - Δx)) (α_cell x) Flag
            (fun p q ↦ contactFluxIndicator (σ p q)) k l +
          dispRightLagFlux (α_cell x) (α_cell (x + Δx)) Flag
            (fun p q ↦ contactFluxIndicator (σ p q)) k l))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  dsimp only
  intro L hL
  let Flag := acousticLagFlux Z u press
  let β := acousticContactInd Z u press
  let g : ℝ → Fin 4 → ℝ := fun Δx ↦
    dispLeftLagFlux (phaseCellVolFrac αk k (x - Δx)) (phaseCellVolFrac αk k x) Flag β k l +
      dispRightLagFlux (phaseCellVolFrac αk k x) (phaseCellVolFrac αk k (x + Δx)) Flag β k l
  have hplus : Filter.Tendsto (fun Δx : ℝ ↦ αk (x + Δx)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (αk x)) :=
    hα_cont.tendsto.comp (by simpa only [one_mul] using tendsto_shift_nhdsWithin_Ioi x 1)
  have hminus : Filter.Tendsto (fun Δx : ℝ ↦ αk (x - Δx))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (αk x)) :=
    hα_cont.tendsto.comp
      (by simpa only [neg_one_mul, ← sub_eq_add_neg] using tendsto_shift_nhdsWithin_Ioi x (-1))
  let c1 : ℝ := posPart (β l k) + posPart (-β l k)
  let c2 : ℝ := posPart (β k l) + posPart (-β k l)
  have hc1 : c1 = 1 := by
    change posPart (contactFluxIndicator _) + posPart (-contactFluxIndicator _) = 1
    rw [posPart_contactFluxIndicator, posPart_neg_contactFluxIndicator]
    split_ifs <;> ring
  have hc2 : c2 = 1 := by
    change posPart (contactFluxIndicator _) + posPart (-contactFluxIndicator _) = 1
    rw [posPart_contactFluxIndicator, posPart_neg_contactFluxIndicator]
    split_ifs <;> ring
  have hg_ev : g =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun Δx ↦
      (posPart (β l k) * αk x + posPart (-β l k) * αk (x + Δx)) • Flag l k -
        (posPart (β k l) * αk (x - Δx) + posPart (-β k l) * αk x) • Flag k l := by
    filter_upwards [hplus.eventually (Iio_mem_nhds hα_lt),
      hminus.eventually (Iio_mem_nhds hα_lt)] with Δx hpl_lt hmn_lt
    exact dispLagFlux_sum_of_lt_half hkl hα_lt hpl_lt hmn_lt Flag β
  have hg_lim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0))
      (nhds (αk x • (Flag l k - Flag k l))) := by
    refine Filter.Tendsto.congr' hg_ev.symm ?_
    have h1 : Filter.Tendsto
        (fun Δx ↦ (posPart (β l k) * αk x + posPart (-β l k) * αk (x + Δx)) • Flag l k)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((c1 * αk x) • Flag l k)) := by
      have hs : Filter.Tendsto
          (fun Δx ↦ posPart (β l k) * αk x + posPart (-β l k) * αk (x + Δx))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (c1 * αk x)) := by
        simpa only [c1, add_mul] using
          tendsto_const_nhds.add (tendsto_const_nhds.mul hplus)
      exact hs.smul_const (Flag l k)
    have h2 : Filter.Tendsto
        (fun Δx ↦ (posPart (β k l) * αk (x - Δx) + posPart (-β k l) * αk x) • Flag k l)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((c2 * αk x) • Flag k l)) := by
      have hs : Filter.Tendsto
          (fun Δx ↦ posPart (β k l) * αk (x - Δx) + posPart (-β k l) * αk x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (c2 * αk x)) := by
        simpa only [c2, add_mul] using
          (tendsto_const_nhds.mul hminus).add tendsto_const_nhds
      exact hs.smul_const (Flag k l)
    have hlim_eq : (c1 * αk x) • Flag l k - (c2 * αk x) • Flag k l =
        αk x • (Flag l k - Flag k l) := by
      rw [hc1, hc2, one_mul, smul_sub]
    rw [← hlim_eq]
    exact h1.sub h2
  have hZ_pos : 0 < Z k + Z l := add_pos hZk hZl
  have hlim_ne : αk x • (Flag l k - Flag k l) ≠ 0 := by
    intro hzero
    rcases hne with hu | hp
    · have h2 := congr_fun hzero 2
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply,
        Flag, acousticLagFlux_two] at h2
      rw [acousticStarPressure_sub_swap (Z k) (Z l) (u k) (u l) (press k) (press l)] at h2
      have hnum : αk x * (-2 * Z k * Z l * (u k - u l) / (Z k + Z l)) =
          (-2 * αk x * Z k * Z l * (u k - u l)) / (Z k + Z l) := by ring
      rw [hnum, div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · have hne0 : -2 * αk x * Z k * Z l * (u k - u l) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα_pos.ne') hZk.ne')
            hZl.ne') (sub_ne_zero.mpr hu)
        exact hne0 h2
      · exact hZ_pos.ne' h2
    · have h0 := congr_fun hzero 0
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply,
        Flag, acousticLagFlux_zero] at h0
      have hneg : -acousticContactSpeed (Z l) (Z k) (u l) (u k) (press l) (press k) -
          -acousticContactSpeed (Z k) (Z l) (u k) (u l) (press k) (press l) =
          -(acousticContactSpeed (Z l) (Z k) (u l) (u k) (press l) (press k) -
            acousticContactSpeed (Z k) (Z l) (u k) (u l) (press k) (press l)) := by ring
      rw [hneg, acousticContactSpeed_sub_swap (Z k) (Z l) (u k) (u l) (press k) (press l)] at h0
      have hnum : αk x * -(-2 * (press k - press l) / (Z k + Z l)) =
          (2 * αk x * (press k - press l)) / (Z k + Z l) := by ring
      rw [hnum, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · have hne0 : 2 * αk x * (press k - press l) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero hα_pos.ne') (sub_ne_zero.mpr hp)
        exact hne0 h0
      · exact hZ_pos.ne' h0
  have hmul : Filter.Tendsto (fun Δx : ℝ ↦ Δx • ((1 / Δx) • g Δx))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) • L)) :=
    Filter.Tendsto.smul continuousWithinAt_id hL
  rw [zero_smul] at hmul
  have hmul_eq : (fun Δx : ℝ ↦ Δx • ((1 / Δx) • g Δx)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] g := by
    filter_upwards [self_mem_nhdsWithin] with Δx (hΔ : 0 < Δx)
    rw [smul_smul, mul_one_div_cancel hΔ.ne', one_smul]
  have hg_zero : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Filter.Tendsto.congr' hmul_eq hmul
  exact hlim_ne (tendsto_nhds_unique hg_lim hg_zero)

/-- Concrete rational witness of off-equilibrium dispersed divergence as `Δx → 0+`
(`Z = ![1, 1]`, `u = ![10, 11]`, `press = ![1, 3]`, `k = 0`, `l = 1`, `αk y = 1 / 4 + y`, `x = 0`,
`dα = 1`, `main.tex:1935`). -/
theorem exists_not_tendsto_dispLagFlux_div_dx :
    ∃ (Z u press : Fin 2 → ℝ) (k l : Fin 2) (αk : ℝ → ℝ) (dα x : ℝ),
      let α_cell : ℝ → Fin 2 → ℝ := fun y p ↦ if p = k then αk y else 1 - αk y
      let σ := fun p q ↦ acousticContactSpeed (Z p) (Z q) (u p) (u q) (press p) (press q)
      let Flag : Fin 2 → Fin 2 → Fin 4 → ℝ := fun p q ↦
        ![-σ p q, 0, acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q),
          acousticStarPressure (Z p) (Z q) (u p) (u q) (press p) (press q) * σ p q]
      let β : Fin 2 → Fin 2 → ℝ := fun p q ↦ contactFluxIndicator (σ p q)
      k ≠ l ∧ (∀ p, 0 < Z p) ∧ 0 < αk x ∧ αk x < 1 / 2 ∧
      HasDerivAt αk dα x ∧ dα ≠ 0 ∧ u k ≠ u l ∧ press k ≠ press l ∧
      ∀ L : Fin 4 → ℝ, ¬ Filter.Tendsto
        (fun Δx ↦ (1 / Δx) •
          (dispLeftLagFlux (α_cell (x - Δx)) (α_cell x) Flag β k l +
            dispRightLagFlux (α_cell x) (α_cell (x + Δx)) Flag β k l))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let Z : Fin 2 → ℝ := ![1, 1]
  let u : Fin 2 → ℝ := ![10, 11]
  let press : Fin 2 → ℝ := ![1, 3]
  let αk : ℝ → ℝ := fun y ↦ 1 / 4 + y
  have hZ : ∀ p : Fin 2, 0 < Z p := fun p ↦ by fin_cases p <;> norm_num [Z]
  have hα_deriv : HasDerivAt αk 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (1 / 4)
  have hα_pos : 0 < αk 0 := by norm_num [αk]
  have hα_lt : αk 0 < 1 / 2 := by norm_num [αk]
  have hu_ne : u 0 ≠ u 1 := by norm_num [u]
  have hp_ne : press 0 ≠ press 1 := by norm_num [press]
  refine ⟨Z, u, press, 0, 1, αk, 1, 0, by decide, hZ, hα_pos, hα_lt,
    hα_deriv, one_ne_zero, hu_ne, hp_ne, ?_⟩
  exact not_tendsto_dispLagFlux_div_dx_of_offEquil Z u press (by decide) (hZ 0) (hZ 1)
    (Or.inl hu_ne) hα_pos hα_lt hα_deriv.continuousAt

/-- Four-equation continuous-limit PDE residual (`LHS - RHS`) for the one-parameter two-phase
model (`\label{ConLim_OnePar}`, lines 888–896, using `+ r ∂_x(α_k p_I u_I)` in the energy
equation per Appendix B.3.2, line 1935). -/
def oneParamContLimitResidual (r uI pI pI' uI' μ lam pk pl uk ul
    dt_αk dt_αρk dt_αρuk dt_αρEk dx_αk dx_mass dx_mom dx_energy
    dx_αk_uI dx_αk_pI dx_αk_pIuI : ℝ) : Fin 4 → ℝ :=
  ![dt_αk + (1 - r) * uI * dx_αk + r * dx_αk_uI - μ * (pk - pl),
    dt_αρk + dx_mass,
    dt_αρuk + dx_mom - (1 - r) * pI * dx_αk - r * dx_αk_pI + lam * (uk - ul),
    dt_αρEk + dx_energy - (1 - r) * pI * uI * dx_αk - r * dx_αk_pIuI +
      μ * pI' * (pk - pl) + lam * uI' * (uk - ul)]
theorem oneParamContLimitResidual_def (r uI pI pI' uI' μ lam pk pl uk ul
    dt_αk dt_αρk dt_αρuk dt_αρEk dx_αk dx_mass dx_mom dx_energy
    dx_αk_uI dx_αk_pI dx_αk_pIuI : ℝ) :
    oneParamContLimitResidual r uI pI pI' uI' μ lam pk pl uk ul
        dt_αk dt_αρk dt_αρuk dt_αρEk dx_αk dx_mass dx_mom dx_energy
        dx_αk_uI dx_αk_pI dx_αk_pIuI =
      ![dt_αk + (1 - r) * uI * dx_αk + r * dx_αk_uI - μ * (pk - pl),
        dt_αρk + dx_mass,
        dt_αρuk + dx_mom - (1 - r) * pI * dx_αk - r * dx_αk_pI + lam * (uk - ul),
        dt_αρEk + dx_energy - (1 - r) * pI * uI * dx_αk - r * dx_αk_pIuI +
          μ * pI' * (pk - pl) + lam * uI' * (uk - ul)] := rfl

/-- Reduction at `r = 0` to the Saurel–Abgrall stratified two-phase limit (`\label{ConLim}`). -/
theorem oneParamContLimitResidual_zero (uI pI pI' uI' μ lam pk pl uk ul
    dt_αk dt_αρk dt_αρuk dt_αρEk dx_αk dx_mass dx_mom dx_energy
    dx_αk_uI dx_αk_pI dx_αk_pIuI : ℝ) :
    oneParamContLimitResidual 0 uI pI pI' uI' μ lam pk pl uk ul
        dt_αk dt_αρk dt_αρuk dt_αρEk dx_αk dx_mass dx_mom dx_energy
        dx_αk_uI dx_αk_pI dx_αk_pIuI =
      ![dt_αk + uI * dx_αk - μ * (pk - pl), dt_αρk + dx_mass,
        dt_αρuk + dx_mom - pI * dx_αk + lam * (uk - ul),
        dt_αρEk + dx_energy - pI * uI * dx_αk + μ * pI' * (pk - pl) + lam * uI' * (uk - ul)] := by
  apply funext; refine forall_fin_four_cl ?_ ?_ ?_ ?_ <;>
    simp only [oneParamContLimitResidual_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

/-- Reduction at `r = 1` to the conservative dispersed two-phase limit (Remark 3). -/
theorem oneParamContLimitResidual_one (uI pI pI' uI' μ lam pk pl uk ul
    dt_αk dt_αρk dt_αρuk dt_αρEk dx_αk dx_mass dx_mom dx_energy
    dx_αk_uI dx_αk_pI dx_αk_pIuI : ℝ) :
    oneParamContLimitResidual 1 uI pI pI' uI' μ lam pk pl uk ul
        dt_αk dt_αρk dt_αρuk dt_αρEk dx_αk dx_mass dx_mom dx_energy
        dx_αk_uI dx_αk_pI dx_αk_pIuI =
      ![dt_αk + dx_αk_uI - μ * (pk - pl), dt_αρk + dx_mass,
        dt_αρuk + dx_mom - dx_αk_pI + lam * (uk - ul),
        dt_αρEk + dx_energy - dx_αk_pIuI + μ * pI' * (pk - pl) + lam * uI' * (uk - ul)] := by
  apply funext; refine forall_fin_four_cl ?_ ?_ ?_ ?_ <;>
    simp only [oneParamContLimitResidual_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

/-- At `r = 1`, component `3` of `oneParamContLimitResidual` differs from the `main.tex:893` printed
RHS `- ∂_x(p_I u_I α_k)` (which moves to `+ dx_αk_pIuI` in the `LHS - RHS` residual) whenever
`dx_αk_pIuI ≠ 0`. -/
theorem oneParamContLimitResidual_one_ne_printed_minus (uI pI pI' uI' μ lam pk pl uk ul
    dt_αk dt_αρk dt_αρuk dt_αρEk dx_αk dx_mass dx_mom dx_energy
    dx_αk_uI dx_αk_pI dx_αk_pIuI : ℝ) (h : dx_αk_pIuI ≠ 0) :
    oneParamContLimitResidual 1 uI pI pI' uI' μ lam pk pl uk ul
        dt_αk dt_αρk dt_αρuk dt_αρEk dx_αk dx_mass dx_mom dx_energy
        dx_αk_uI dx_αk_pI dx_αk_pIuI 3 ≠
      dt_αρEk + dx_energy + dx_αk_pIuI + μ * pI' * (pk - pl) + lam * uI' * (uk - ul) := by
  rw [oneParamContLimitResidual_one]
  change dt_αρEk + dx_energy - dx_αk_pIuI + μ * pI' * (pk - pl) + lam * uI' * (uk - ul) ≠
    dt_αρEk + dx_energy + dx_αk_pIuI + μ * pI' * (pk - pl) + lam * uI' * (uk - ul)
  intro heq
  apply h
  linarith

/-- Section 5.4 piecewise-constant flow-regime profile `r(x)` on `[-1, 1]` (lines 1354–1361). -/
def sec5PiecewiseRegime (x : ℝ) : ℝ :=
  if x < -0.52 then 0.13 else if x < 0.395 then 0.47 else if x < 0.761 then 1 else 0.69
theorem sec5PiecewiseRegime_def (x : ℝ) : sec5PiecewiseRegime x =
    if x < -0.52 then 0.13 else if x < 0.395 then 0.47 else if x < 0.761 then 1 else 0.69 := rfl

/-- Admissibility `sec5PiecewiseRegime x ∈ [0, 1]` for all `x ∈ ℝ`. -/
theorem sec5PiecewiseRegime_mem_Icc (x : ℝ) : sec5PiecewiseRegime x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sec5PiecewiseRegime_def]; split_ifs <;> norm_num

end

end

end Papers.arxiv_2204_01083
