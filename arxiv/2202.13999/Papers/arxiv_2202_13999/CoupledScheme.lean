module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon-Christian Klein, "Using the Dafermos
   Entropy Rate Criterion in Numerical Schemes", arXiv:2202.13999,
   https://arxiv.org/abs/2202.13999, DOI: https://doi.org/10.1007/s10543-022-00927-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13999.BurgersAndEulerModels
public import Papers.arxiv_2202_13999.DafermosAndHybridFlux
public import Papers.arxiv_2202_13999.EntropyPredictors

/-!
# Coupled Entropy-Predictor GT / LMR-GT Schemes and Contact-Discontinuity Invariance

This module couples the sup-mollified entropy inequality predictors (`EntropyPredictors.lean`) to
the hybrid GT and repaired high-order LMR-GT numerical fluxes (`DafermosAndHybridFlux.lean`) and
models (`BurgersAndEulerModels.lean`), formalizing the combined scheme theorems and remarks in
Section 3 (`gtscheme.tex`, lines 161–169, 466, 540, 582–584) and Section 4 (`NT.tex`, lines 37–43,
148) of Simon-Christian Klein, *Using the Dafermos Entropy Rate Criterion in Numerical Schemes*
(`arXiv:2202.13999v1`), under standard Lean axioms.

## Main declarations

- **Coupled scalar GT and high-order LMR-GT schemes**:
  `coupledScalarGTSchemeRHS`, `coupledScalarGTEntropyFlux`,
  `coupledScalarGTScheme_semidiscrete_entropy_le`,
  `coupledGodunovGTScheme_semidiscrete_entropy_le`,
  `coupledENO2GTScheme_semidiscrete_entropy_le`,
  `coupledLMRInnerGTSchemeRHS`, `coupledLMRInnerGTEntropyFlux`,
  `coupledLMRInnerGTScheme_semidiscrete_entropy_le`.
- **Smooth-region high-order reduction & periodic discrete entropy conservation**:
  `coupledLMRInnerGTSchemeRHS_eq_lmrFlux_of_alpha_zero`,
  `coupledLMRInnerGTScheme_periodic_entropy_conservation`.
- **Shock plateau activation**:
  `coupledGodunovPredictor_shock_activation`.
- **Euler contact discontinuities vs. shock sensors (`gtscheme.tex:582–584`, Remark 3)**:
  `eulerContactDiscontinuity_jump_ne`, `eulerContactDiscontinuity_rankine_hugoniot`,
  `eulerContactDiscontinuity_entropy_equality`,
  `eulerContactDiscontinuity_klein_entropy_equality`.

## Source correspondence

- `gtscheme.tex`:
  - Coupled semidiscrete GT scheme (lines 10, 49, 55, 466, 540):
    `coupledScalarGTSchemeRHS`, `coupledScalarGTScheme_semidiscrete_entropy_le`,
    `coupledGodunovGTScheme_semidiscrete_entropy_le`,
    `coupledENO2GTScheme_semidiscrete_entropy_le`.
  - High-order LMR-GT coupling & smooth-region reduction (lines 161–169, 182):
    `coupledLMRInnerGTSchemeRHS`, `coupledLMRInnerGTScheme_semidiscrete_entropy_le`,
    `coupledLMRInnerGTSchemeRHS_eq_lmrFlux_of_alpha_zero`.
  - Shock plateau activation (lines 376–392, 473–485):
    `coupledGodunovPredictor_shock_activation`.
  - Remark 3 on contact discontinuities vs. shock sensors (lines 582–584):
    `eulerContactDiscontinuity_jump_ne`, `eulerContactDiscontinuity_rankine_hugoniot`,
    `eulerContactDiscontinuity_entropy_equality`.
- `NT.tex`:
  - Smooth-region total discrete entropy conservation (lines 42, 148):
    `coupledLMRInnerGTScheme_periodic_entropy_conservation`.

## Formalization Notes

None (uses the repaired `lmrInnerGTFlux` and `repairedEno2LaxFriedrichsDissipationLimit`
established in `DafermosAndHybridFlux.lean` and `EntropyPredictors.lean`).
-/

public section

open NumericalAnalysis

namespace Papers.arxiv_2202_13999

/-! ### 1. Coupled Semidiscrete GT Scheme and Entropy Stability -/

section CoupledScalarGT

/-- Right-hand side of the semidiscrete scalar GT scheme driven by a state-dependent interface
predictor `α : (ℤ → ℝ) → ℤ → ℝ` (`gtscheme.tex:10, 49, 55`). -/
noncomputable def coupledScalarGTSchemeRHS (f0 : ℝ → ℝ) (fEC : ℝ → ℝ → ℝ)
    (α : (ℤ → ℝ) → ℤ → ℝ) (dx : ℝ) (u : ℤ → ℝ) (k : ℤ) : ℝ :=
  (scalarGTFlux (FiniteVolume.godunovFlux f0) fEC (α u (k - 1)) (u (k - 1)) (u k) -
    scalarGTFlux (FiniteVolume.godunovFlux f0) fEC (α u k) (u k) (u (k + 1))) / dx

theorem coupledScalarGTSchemeRHS_def (f0 : ℝ → ℝ) (fEC : ℝ → ℝ → ℝ)
    (α : (ℤ → ℝ) → ℤ → ℝ) (dx : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    coupledScalarGTSchemeRHS f0 fEC α dx u k =
      (scalarGTFlux (FiniteVolume.godunovFlux f0) fEC (α u (k - 1)) (u (k - 1)) (u k) -
        scalarGTFlux (FiniteVolume.godunovFlux f0) fEC (α u k) (u k) (u (k + 1))) / dx := by rfl

@[simp, grind =]
theorem coupledScalarGTSchemeRHS_apply (f0 : ℝ → ℝ) (fEC : ℝ → ℝ → ℝ)
    (α : (ℤ → ℝ) → ℤ → ℝ) (dx : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    coupledScalarGTSchemeRHS f0 fEC α dx u k =
      (scalarGTFlux (FiniteVolume.godunovFlux f0) fEC (α u (k - 1)) (u (k - 1)) (u k) -
        scalarGTFlux (FiniteVolume.godunovFlux f0) fEC (α u k) (u k) (u (k + 1))) / dx := by rfl

/-- Numerical entropy flux corresponding to `coupledScalarGTSchemeRHS` (`gtscheme.tex:59`). -/
noncomputable def coupledScalarGTEntropyFlux (f0 U0 F0 : ℝ → ℝ) (fEC : ℝ → ℝ → ℝ)
    (α uL uR : ℝ) : ℝ :=
  let FT := fun a b ↦
    ((deriv U0 a + deriv U0 b) * fEC a b + F0 a + F0 b -
      deriv U0 a * f0 a - deriv U0 b * f0 b) / 2
  scalarGTEntropyFlux (FiniteVolume.godunovEntropyFlux f0 F0) FT α uL uR

theorem coupledScalarGTEntropyFlux_def (f0 U0 F0 : ℝ → ℝ) (fEC : ℝ → ℝ → ℝ)
    (α uL uR : ℝ) :
    coupledScalarGTEntropyFlux f0 U0 F0 fEC α uL uR =
      let FT := fun a b ↦
        ((deriv U0 a + deriv U0 b) * fEC a b + F0 a + F0 b -
          deriv U0 a * f0 a - deriv U0 b * f0 b) / 2
      scalarGTEntropyFlux (FiniteVolume.godunovEntropyFlux f0 F0) FT α uL uR := by rfl

/-- Semidiscrete cell entropy inequality for `coupledScalarGTSchemeRHS` driven by any
`[0, 1]`-valued predictor `α` (`gtscheme.tex:55`). -/
theorem coupledScalarGTScheme_semidiscrete_entropy_le {f0 U0 F0 : ℝ → ℝ} {fEC : ℝ → ℝ → ℝ}
    (hf0 : Differentiable ℝ f0) (hU0 : Differentiable ℝ U0)
    (hU0_deriv : Differentiable ℝ (deriv U0))
    (hU0_conv : ∀ s, 0 ≤ deriv (deriv U0) s)
    (hF0 : ∀ s, HasDerivAt F0 (deriv U0 s * deriv f0 s) s)
    (hEC_self : ∀ u, fEC u u = f0 u)
    (hEC_symm : ∀ uL uR, fEC uL uR = fEC uR uL)
    (hEC : ∀ uL uR, (deriv U0 uR - deriv U0 uL) * fEC uL uR =
      (deriv U0 uR * f0 uR - F0 uR) - (deriv U0 uL * f0 uL - F0 uL))
    {α : (ℤ → ℝ) → ℤ → ℝ} (hα : ∀ v i, α v i ∈ Set.Icc (0 : ℝ) 1)
    {u : ℤ → ℝ → ℝ} {k : ℤ} {t dx : ℝ} (hdx : 0 < dx)
    (hu_ode : HasDerivAt (fun τ ↦ u k τ)
      (coupledScalarGTSchemeRHS f0 fEC α dx (fun j ↦ u j t) k) t) :
    deriv (fun τ ↦ U0 (u k τ)) t ≤
      (coupledScalarGTEntropyFlux f0 U0 F0 fEC (α (fun j ↦ u j t) (k - 1))
          (u (k - 1) t) (u k t) -
        coupledScalarGTEntropyFlux f0 U0 F0 fEC (α (fun j ↦ u j t) k)
          (u k t) (u (k + 1) t)) / dx :=
  scalarGTFlux_semidiscrete_entropy_le hf0 hU0 hU0_deriv hU0_conv hF0 hEC_self hEC_symm hEC hdx
    (hα _ (k - 1)).1 (hα _ (k - 1)).2 (hα _ k).1 (hα _ k).2 hu_ode

/-- Semidiscrete cell entropy inequality for the scalar GT scheme coupled to the Godunov
entropy-inequality predictor (`gtscheme.tex:55, 466`). -/
theorem coupledGodunovGTScheme_semidiscrete_entropy_le {f0 U0 F0 : ℝ → ℝ} {fEC : ℝ → ℝ → ℝ}
    (hf0 : Differentiable ℝ f0) (hU0 : Differentiable ℝ U0)
    (hU0_deriv : Differentiable ℝ (deriv U0))
    (hU0_conv : ∀ s, 0 ≤ deriv (deriv U0) s)
    (hF0 : ∀ s, HasDerivAt F0 (deriv U0 s * deriv f0 s) s)
    (hEC_self : ∀ u, fEC u u = f0 u)
    (hEC_symm : ∀ uL uR, fEC uL uR = fEC uR uL)
    (hEC : ∀ uL uR, (deriv U0 uR - deriv U0 uL) * fEC uL uR =
      (deriv U0 uR * f0 uR - F0 uR) - (deriv U0 uL * f0 uL - F0 uL))
    (dt sRef a b R : ℝ) {u : ℤ → ℝ → ℝ} {k : ℤ} {t dx : ℝ} (hdx : 0 < dx)
    (hu_ode : HasDerivAt (fun τ ↦ u k τ)
      (coupledScalarGTSchemeRHS f0 fEC
        (fun v i ↦ godunovEntropyPredictor
          (godunovCellDissipation f0 U0 F0 dx dt v) sRef a b R i)
        dx (fun j ↦ u j t) k) t) :
    let α := fun i ↦ godunovEntropyPredictor
      (godunovCellDissipation f0 U0 F0 dx dt (fun j ↦ u j t)) sRef a b R i
    deriv (fun τ ↦ U0 (u k τ)) t ≤
      (coupledScalarGTEntropyFlux f0 U0 F0 fEC (α (k - 1)) (u (k - 1) t) (u k t) -
        coupledScalarGTEntropyFlux f0 U0 F0 fEC (α k) (u k t) (u (k + 1) t)) / dx :=
  coupledScalarGTScheme_semidiscrete_entropy_le hf0 hU0 hU0_deriv hU0_conv hF0 hEC_self hEC_symm
    hEC (fun _v i ↦ godunovEntropyPredictor_mem_Icc _ sRef a b R i) hdx hu_ode

/-- Semidiscrete cell entropy inequality for the scalar GT scheme coupled to the ENO2
Lax–Friedrichs entropy-inequality predictor (`gtscheme.tex:55, 540`). -/
theorem coupledENO2GTScheme_semidiscrete_entropy_le {f0 U0 F0 : ℝ → ℝ} {fEC : ℝ → ℝ → ℝ}
    (hf0 : Differentiable ℝ f0) (hU0 : Differentiable ℝ U0)
    (hU0_deriv : Differentiable ℝ (deriv U0))
    (hU0_conv : ∀ s, 0 ≤ deriv (deriv U0) s)
    (hF0 : ∀ s, HasDerivAt F0 (deriv U0 s * deriv f0 s) s)
    (hEC_self : ∀ u, fEC u u = f0 u)
    (hEC_symm : ∀ uL uR, fEC uL uR = fEC uR uL)
    (hEC : ∀ uL uR, (deriv U0 uR - deriv U0 uL) * fEC uL uR =
      (deriv U0 uR * f0 uR - F0 uR) - (deriv U0 uL * f0 uL - F0 uL))
    (lam sRef a b R : ℝ) {u : ℤ → ℝ → ℝ} {k : ℤ} {t dx : ℝ} (hdx : 0 < dx)
    (hu_ode : HasDerivAt (fun τ ↦ u k τ)
      (coupledScalarGTSchemeRHS f0 fEC
        (fun v i ↦ eno2EntropyPredictor f0 U0 F0 lam dx v sRef a b R i)
        dx (fun j ↦ u j t) k) t) :
    let α := fun i ↦ eno2EntropyPredictor f0 U0 F0 lam dx (fun j ↦ u j t) sRef a b R i
    deriv (fun τ ↦ U0 (u k τ)) t ≤
      (coupledScalarGTEntropyFlux f0 U0 F0 fEC (α (k - 1)) (u (k - 1) t) (u k t) -
        coupledScalarGTEntropyFlux f0 U0 F0 fEC (α k) (u k t) (u (k + 1) t)) / dx :=
  coupledScalarGTScheme_semidiscrete_entropy_le hf0 hU0 hU0_deriv hU0_conv hF0 hEC_self hEC_symm
    hEC (fun v i ↦ eno2EntropyPredictor_mem_Icc f0 U0 F0 lam dx v sRef a b R i) hdx hu_ode

end CoupledScalarGT

/-! ### 2. Coupled High-Order LMR-GT Scheme, Smooth Conservation, and Shock Activation -/

section CoupledHighOrderLMRGT

/-- Right-hand side of the coupled $2p$-order LMR-GT semidiscrete scheme (`gtscheme.tex:176, 182`)
using the repaired `lmrInnerGTFlux`. -/
noncomputable def coupledLMRInnerGTSchemeRHS {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : (ℤ → Fin m → ℝ) → ℤ → ℝ) (dx : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) : Fin m → ℝ :=
  dx⁻¹ • (lmrInnerGTFlux p c fD fEC (α u (k - 1)) u (k - 1) -
    lmrInnerGTFlux p c fD fEC (α u k) u k)

theorem coupledLMRInnerGTSchemeRHS_def {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : (ℤ → Fin m → ℝ) → ℤ → ℝ) (dx : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    coupledLMRInnerGTSchemeRHS p c fD fEC α dx u k =
      dx⁻¹ • (lmrInnerGTFlux p c fD fEC (α u (k - 1)) u (k - 1) -
        lmrInnerGTFlux p c fD fEC (α u k) u k) := by rfl

@[simp, grind =]
theorem coupledLMRInnerGTSchemeRHS_apply {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : (ℤ → Fin m → ℝ) → ℤ → ℝ) (dx : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    coupledLMRInnerGTSchemeRHS p c fD fEC α dx u k =
      dx⁻¹ • (lmrInnerGTFlux p c fD fEC (α u (k - 1)) u (k - 1) -
        lmrInnerGTFlux p c fD fEC (α u k) u k) := by rfl

/-- Semidiscrete cell entropy inequality for the coupled $2p$-order LMR-GT scheme for any
`[0, 1]`-valued predictor `α`, arbitrary $p \ge 1$, and $c_p^1 \ge 0$ (`gtscheme.tex:182`). -/
theorem coupledLMRInnerGTScheme_semidiscrete_entropy_le {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hD : FiniteVolume.IsCellEntropyDissipativePair Ω f F w fD FD)
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    {p : ℕ} {c : Fin p → ℝ} (hc0 : ∀ r : Fin p, r.1 = 0 → 0 ≤ c r)
    {α : (ℤ → Fin m → ℝ) → ℤ → ℝ} (hα : ∀ v i, α v i ∈ Set.Icc (0 : ℝ) 1)
    {u : ℤ → ℝ → Fin m → ℝ} {k : ℤ} {t dx : ℝ} (hdx : 0 < dx)
    (hu : ∀ j : ℤ, u j t ∈ Ω)
    (hU_deriv : HasFDerivAt U
      (∑ i : Fin m,
        w (u k t) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i)
      (u k t))
    (hu_ode : HasDerivAt (fun τ ↦ u k τ)
      (coupledLMRInnerGTSchemeRHS p c fD fEC α dx (fun j ↦ u j t) k) t) :
    let FT := FiniteVolume.tadmorNumericalEntropyFlux f F w fEC
    deriv (fun τ ↦ U (u k τ)) t ≤
      (lmrInnerGTEntropyFlux p c FD FT (α (fun j ↦ u j t) (k - 1)) (fun j ↦ u j t) (k - 1) -
        lmrInnerGTEntropyFlux p c FD FT (α (fun j ↦ u j t) k) (fun j ↦ u j t) k) / dx :=
  lmrInnerGTScheme_semidiscrete_entropy_le hD hEC hc0 hdx
    (hα _ (k - 1)).1 (hα _ (k - 1)).2 (hα _ k).1 (hα _ k).2 hu hU_deriv hu_ode

/-- Smooth-region high-order reduction (`gtscheme.tex:161–169`, `NT.tex:42, 148`): whenever
$\alpha_{k-1/2} = \alpha_{k+1/2} = 0$, the coupled $2p$-order LMR-GT right-hand side reduces
identically to the $2p$-order entropy-conservative LMR scheme `dx⁻¹ • (lmrFlux p c fEC u (k - 1) -
lmrFlux p c fEC u k)`. -/
theorem coupledLMRInnerGTSchemeRHS_eq_lmrFlux_of_alpha_zero {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    {α : (ℤ → Fin m → ℝ) → ℤ → ℝ} (dx : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ)
    (hαL : α u (k - 1) = 0) (hαR : α u k = 0) :
    coupledLMRInnerGTSchemeRHS p c fD fEC α dx u k =
      dx⁻¹ • (FiniteVolume.lmrFlux p c fEC u (k - 1) - FiniteVolume.lmrFlux p c fEC u k) := by
  have hzero : ∀ j : ℤ, lmrInnerGTFlux p c fD fEC 0 u j = FiniteVolume.lmrFlux p c fEC u j := by
    intro j
    rw [lmrInnerGTFlux_apply, FiniteVolume.lmrFlux_def]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (c r • ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
    by_cases hr : r.1 = 0
    · simp [hr, gtFlux_apply]
    · simp [hr]
  rw [coupledLMRInnerGTSchemeRHS_apply, hαL, hαR, hzero, hzero]

/-- Periodic discrete entropy conservation in smooth regions (`NT.tex:42, 148`): on an $N$-periodic
grid (`N ≥ 1`), when the entropy-inequality predictor vanishes identically (`α u = 0`), the sum of
cell entropy productions $\sum_{k=0}^{N-1} w(u_k) \cdot \mathrm{RHS}_k$ equals `0`. -/
theorem coupledLMRInnerGTScheme_periodic_entropy_conservation {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    (p : ℕ) (c : Fin p → ℝ) {α : (ℤ → Fin m → ℝ) → ℤ → ℝ} {dx : ℝ}
    {u : ℤ → Fin m → ℝ} (hu : ∀ j : ℤ, u j ∈ Ω)
    {N : ℕ} (hN : 1 ≤ N) (hper : ∀ j : ℤ, u (j + (N : ℤ)) = u j)
    (hα0 : ∀ j : ℤ, α u j = 0) :
    ∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
      w (u k) ⬝ᵥ coupledLMRInnerGTSchemeRHS p c fD fEC α dx u k = 0 := by
  let FT := FiniteVolume.tadmorNumericalEntropyFlux f F w fEC
  have hflux_per : ∀ j : ℤ,
      FiniteVolume.lmrFlux p c FT u (j + (N : ℤ)) = FiniteVolume.lmrFlux p c FT u j := by
    intro j
    rw [FiniteVolume.lmrFlux_def, FiniteVolume.lmrFlux_def]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (c r * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
    have h1 : j + (N : ℤ) - (s : ℤ) = (j - (s : ℤ)) + (N : ℤ) := by ring
    have h2 : j - (s : ℤ) + (N : ℤ) + ((r.1 : ℤ) + 1) =
        (j - (s : ℤ) + ((r.1 : ℤ) + 1)) + (N : ℤ) := by ring
    rw [h1, h2, hper, hper]
  have hterm : ∀ k : ℤ,
      w (u k) ⬝ᵥ coupledLMRInnerGTSchemeRHS p c fD fEC α dx u k =
        (FiniteVolume.lmrFlux p c FT u (k - 1) - FiniteVolume.lmrFlux p c FT u k) / dx := by
    intro k
    rw [coupledLMRInnerGTSchemeRHS_eq_lmrFlux_of_alpha_zero p c fD fEC dx u k
      (hα0 (k - 1)) (hα0 k), dotProduct_smul, smul_eq_mul,
      FiniteVolume.lmrFlux_entropy_conservation hEC p c hu k, div_eq_inv_mul, mul_comm]
  have hcongr : ∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
      (FiniteVolume.lmrFlux p c FT u (k - 1) - FiniteVolume.lmrFlux p c FT u k) =
      ∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
        -(FiniteVolume.lmrFlux p c FT u k - FiniteVolume.lmrFlux p c FT u (k - 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_div, hcongr, Finset.sum_neg_distrib,
    FiniteVolume.sum_Icc_sub_pred_int (FiniteVolume.lmrFlux p c FT u)
      (by omega : (0 : ℤ) ≤ (N : ℤ) - 1)]
  have hbnd : (0 : ℤ) - 1 + (N : ℤ) = (N : ℤ) - 1 := by ring
  rw [neg_sub, ← hbnd, hflux_per, sub_self, zero_div]

/-- Shock plateau activation (`gtscheme.tex:376–392, 473–485`): if a shock at cell `j₀` has
normalized dissipation `a + b ≤ s j₀ / sRef` (`0 < b`), then for every interface `i` within
distance `R / 2` (`0 < R`), `godunovEntropyPredictor` saturates at `1`. -/
theorem coupledGodunovPredictor_shock_activation (s : ℤ → ℝ) (sRef a b : ℝ)
    (hb : 0 < b) {R : ℝ} (hR : 0 < R) {j₀ i : ℤ}
    (hshock : a + b ≤ s j₀ / sRef) (hdist : |((i - j₀ : ℤ) : ℝ)| ≤ R / 2) :
    godunovEntropyPredictor s sRef a b R i = 1 := by
  have hind : rawEntropyIndicator s sRef a b j₀ = 1 :=
    rawEntropyIndicator_eq_one_of_le hb hshock
  have hle := le_godunovEntropyPredictor_of_shock s sRef a b hR hdist
  rw [hind] at hle
  exact le_antisymm (godunovEntropyPredictor_mem_Icc s sRef a b R i).2 hle

end CoupledHighOrderLMRGT

/-! ### 3. Contact Discontinuities vs. Entropy Dissipation Sensors (`gtscheme.tex:582–584`) -/

section ContactDiscontinuityRemark

/-- Remark 3 (`gtscheme.tex:582–584`): two physical Euler states with distinct densities
`ρL ≠ ρR` (`0 < ρL, 0 < ρR`) and common velocity `v₀` and pressure `p₀ > 0` define a genuine
jump discontinuity `uL ≠ uR`. -/
theorem eulerContactDiscontinuity_jump_ne {γ ρL ρR v₀ p₀ : ℝ}
    (hρ : ρL ≠ ρR) :
    eulerConsOfPrim γ ρL v₀ p₀ ≠ eulerConsOfPrim γ ρR v₀ p₀ := by
  intro heq
  exact hρ (by simpa [eulerConsOfPrim_zero] using congrFun heq 0)

/-- Exact Rankine–Hugoniot jump condition `f(uR) - f(uL) = v₀ • (uR - uL)` across a contact
discontinuity moving with speed `v₀` (`gtscheme.tex:582–584`). -/
theorem eulerContactDiscontinuity_rankine_hugoniot {γ ρL ρR v₀ p₀ : ℝ}
    (hγ : γ ≠ 1) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) :
    let uL := eulerConsOfPrim γ ρL v₀ p₀
    let uR := eulerConsOfPrim γ ρR v₀ p₀
    eulerFlux γ uR - eulerFlux γ uL = v₀ • (uR - uL) := by
  intro uL uR
  have hpL : eulerPressure γ uL = p₀ := eulerPressure_eulerConsOfPrim hγ hρL
  have hpR : eulerPressure γ uR = p₀ := eulerPressure_eulerConsOfPrim hγ hρR
  have hvL : eulerVelocity uL = v₀ := eulerVelocity_eulerConsOfPrim γ v₀ p₀ hρL
  have hvR : eulerVelocity uR = v₀ := eulerVelocity_eulerConsOfPrim γ v₀ p₀ hρR
  ext i
  fin_cases i
  · change eulerFlux γ uR 0 - eulerFlux γ uL 0 = v₀ * (uR 0 - uL 0)
    simp only [eulerFlux_zero, uL, uR, eulerConsOfPrim_one, eulerConsOfPrim_zero]
    ring
  · change eulerFlux γ uR 1 - eulerFlux γ uL 1 = v₀ * (uR 1 - uL 1)
    simp only [eulerFlux_one, hpL, hpR, hvL, hvR, uL, uR, eulerConsOfPrim_zero,
      eulerConsOfPrim_one]
    ring
  · change eulerFlux γ uR 2 - eulerFlux γ uL 2 = v₀ * (uR 2 - uL 2)
    simp only [eulerFlux_two, hpL, hpR, hvL, hvR, uL, uR, eulerConsOfPrim_two]
    ring

/-- Exact Rankine–Hugoniot **entropy equality** `F(uR) - F(uL) = v₀ * (U(uR) - U(uL))` across a
contact discontinuity (`gtscheme.tex:582–584`): unlike a shock wave, a contact discontinuity
dissipates zero physical entropy despite having a jump discontinuity `uL ≠ uR`. -/
theorem eulerContactDiscontinuity_entropy_equality (γ ρL ρR v₀ p₀ : ℝ) :
    let uL := eulerConsOfPrim γ ρL v₀ p₀
    let uR := eulerConsOfPrim γ ρR v₀ p₀
    eulerEntropyFlux γ uR - eulerEntropyFlux γ uL =
      v₀ * (eulerEntropy γ uR - eulerEntropy γ uL) := by
  intro uL uR
  simp only [uL, uR, eulerEntropyFlux_apply, eulerEntropy_apply,
    eulerConsOfPrim_zero, eulerConsOfPrim_one]
  ring

/-- Unscaled Klein physical entropy equality `F_Klein(uR) - F_Klein(uL) =
v₀ * (U_Klein(uR) - U_Klein(uL))` across a contact discontinuity (`gtscheme.tex:582–584`). -/
theorem eulerContactDiscontinuity_klein_entropy_equality (γ ρL ρR v₀ p₀ : ℝ) :
    let uL := eulerConsOfPrim γ ρL v₀ p₀
    let uR := eulerConsOfPrim γ ρR v₀ p₀
    kleinEulerEntropyFlux γ uR - kleinEulerEntropyFlux γ uL =
      v₀ * (kleinEulerEntropy γ uR - kleinEulerEntropy γ uL) := by
  intro uL uR
  simp only [uL, uR, kleinEulerEntropyFlux_apply, kleinEulerEntropy_apply,
    eulerConsOfPrim_zero, eulerConsOfPrim_one]
  ring

end ContactDiscontinuityRemark

end Papers.arxiv_2202_13999
