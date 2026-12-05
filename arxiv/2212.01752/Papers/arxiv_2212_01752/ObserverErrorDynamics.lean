module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Tarek Ahmed Ali,
   "Sampled-Data Observer Design for Linear Kuramoto-Sivashinsky Systems with Non-Local Output",
   arXiv:2212.01752, https://arxiv.org/abs/2212.01752. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2212_01752.ObserverWellPosedness

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modal Error Integral Equations and Finite-Dimensional ODE Observer Reduction

This module formalizes in Lean with standard axioms the plant modal differential equations,
observer error high-mode exponential decay estimates in $L^2$, $H^2$, and $H^4$, the low-mode and
inter-sample predictor variation-of-constants integral equations, and the bidirectional equivalence
with the finite-dimensional ODE observer when $G_N f = f$ and $G_N \hat{u}_0 = \hat{u}_0$ for
`arXiv:2212.01752v1`.

## Main declarations

* `Papers.«arxiv-2212.01752».plant_modalCoord_ode`,
  `Papers.«arxiv-2212.01752».plant_modalCoord_ode_high`: modal differential equations for the
  Kuramoto–Sivashinsky plant state and homogeneous high-mode evolution under $G_N f = f$.
* `Papers.«arxiv-2212.01752».observerError`,
  `Papers.«arxiv-2212.01752».IsSampledDataSolution.contDiffOn_uHat_sdiff_range`,
  `Papers.«arxiv-2212.01752».IsSampledDataSolution.contDiffOn_observerError_sdiff_range`,
  `Papers.«arxiv-2212.01752».inner_cosineBasis_err_eq`,
  `Papers.«arxiv-2212.01752».norm_sub_modalProj_err_le`,
  `Papers.«arxiv-2212.01752».norm_sub_modalProj_deriv2L2_err_le`,
  `Papers.«arxiv-2212.01752».norm_sub_modalProj_deriv4L2_err_le`: observer error $e = \hat{u} - u$,
  global off-sample $C^1(\mathbb{R}_+ \setminus \{t_j\}; L^2((0, 1)))$ regularity, exact high-mode
  exponential evolution, and high-mode decay bounds on $(I - G_N) e$, $(I - G_N) e_{xx}$, and
  $(I - G_N) e_{xxxx}$.
* `Papers.«arxiv-2212.01752».modalCoord_err_eq_variationOfConstants`,
  `Papers.«arxiv-2212.01752».norm_modalCoord_err_le`,
  `Papers.«arxiv-2212.01752».predictor_err_at_sampling`,
  `Papers.«arxiv-2212.01752».predictor_err_eq_variationOfConstants`: low-mode variation-of-constants
  equation and norm estimate, predictor reset error formula, and inter-sample predictor error
  integral equation.
* `Papers.«arxiv-2212.01752».IsFiniteDimObserverODESol`,
  `Papers.«arxiv-2212.01752».sampledDataSolution_finiteDim_reduction`,
  `Papers.«arxiv-2212.01752».sampledDataSolution_of_isFiniteDimObserverODESol`: finite-dimensional
  ODE observer system and bidirectional equivalence with `IsSampledDataSolution` when
  $G_N f = f$ and $G_N \hat{u}_0 = \hat{u}_0$.

## Source correspondence

In `arxiv_version.tex` (`arXiv:2212.01752v1`):
* Section 3 (line 340): `IsSampledDataSolution.contDiffOn_uHat_sdiff_range`.
* Section 4, equations (24s)–(10a) (lines 462–498): `plant_modalCoord_ode`,
  `plant_modalCoord_ode_high`, `IsFiniteDimObserverODESol`,
  `sampledDataSolution_finiteDim_reduction`, `sampledDataSolution_of_isFiniteDimObserverODESol`.
* Section 5, Proof of Theorem 1, equations (31)–(47) (lines 605–725): `observerError`,
  `IsSampledDataSolution.contDiffOn_observerError_sdiff_range`,
  `inner_cosineBasis_err_eq`, `norm_sub_modalProj_err_le`,
  `norm_sub_modalProj_deriv2L2_err_le`, `norm_sub_modalProj_deriv4L2_err_le`,
  `modalCoord_err_eq_variationOfConstants`, `norm_modalCoord_err_le`,
  `predictor_err_at_sampling`, `predictor_err_eq_variationOfConstants`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01752

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.L2Operator Real Topology

/-! ### 1. Plant Modal ODEs and Inter-Sample Evolution Derivatives -/

section PlantAndInterSampleDerivs

/-- Plant modal differential equation on `[0, ∞)`:
`d/dt ⟪φ_n, u(t)⟫ = μ_n ⟪φ_n, u(t)⟫ + ⟪φ_n, f(t)⟫`. -/
theorem plant_modalCoord_ode_within {q : ℝ} {f : ℝ → L2Unit} {u₀ : L2Unit} {u : ℝ → L2Unit}
    (hu : IsGlobalEvolutionSol (ksPlantOp q) f u₀ u) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ⟪cosineBasis n, u s⟫_ℝ)
      (ksEigenvalue q n * ⟪cosineBasis n, u t⟫_ℝ + ⟪cosineBasis n, f t⟫_ℝ) (Set.Ici 0) t := by
  obtain ⟨_, u', _, hderiv⟩ := isGlobalEvolutionSol_iff.mp hu
  obtain ⟨hut_dom, hdu, heq⟩ := hderiv t ht
  have hut_L2 : u t ∈ ksDomainL2 := ksPlantOp_domain q ▸ hut_dom
  let uH4 := ksDomainEquiv.symm ⟨u t, hut_L2⟩
  have huH4_val : valL2 uH4.1 = u t := valL2_ksDomainEquiv_symm _
  have hBu : ksPlantOp q ⟨u t, hut_dom⟩ = ksPlantOpH4 q uH4.1 := by
    have hdom' : valL2 uH4.1 ∈ (ksPlantOp q).domain := huH4_val.symm ▸ hut_dom
    exact (congrArg (ksPlantOp q) (Subtype.ext huH4_val.symm)).trans
      (ksPlantOp_apply_valL2 q uH4.2 hdom')
  have hu'_eq : u' t = f t - ksPlantOpH4 q uH4.1 := eq_sub_of_add_eq (hBu ▸ heq)
  have hcomp := (innerSL ℝ (cosineBasis n)).hasFDerivAt.comp_hasDerivWithinAt t hdu
  refine hcomp.congr_deriv ?_
  change ⟪cosineBasis n, u' t⟫_ℝ = _
  rw [hu'_eq, inner_sub_right, inner_cosineBasis_ksPlantOpH4 uH4.2 n, huH4_val]
  ring

/-- Plant modal differential equation for `t > 0`:
`d/dt ⟪φ_n, u(t)⟫ = μ_n ⟪φ_n, u(t)⟫ + ⟪φ_n, f(t)⟫`. -/
theorem plant_modalCoord_ode {q : ℝ} {f : ℝ → L2Unit} {u₀ : L2Unit} {u : ℝ → L2Unit}
    (hu : IsGlobalEvolutionSol (ksPlantOp q) f u₀ u) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ⟪cosineBasis n, u s⟫_ℝ)
      (ksEigenvalue q n * ⟪cosineBasis n, u t⟫_ℝ + ⟪cosineBasis n, f t⟫_ℝ) t :=
  (plant_modalCoord_ode_within hu n ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Homogeneous high-mode plant ODE for `n ≥ N + 1` when `modalProj N (f t) = f t`:
`d/dt ⟪φ_n, u(t)⟫ = μ_n ⟪φ_n, u(t)⟫`. -/
theorem plant_modalCoord_ode_high {q : ℝ} {f : ℝ → L2Unit} {u₀ : L2Unit} {u : ℝ → L2Unit}
    (hu : IsGlobalEvolutionSol (ksPlantOp q) f u₀ u) {N n : ℕ} (hn : N + 1 ≤ n)
    {t : ℝ} (ht : 0 < t) (hGf : modalProj N (f t) = f t) :
    HasDerivAt (fun s ↦ ⟪cosineBasis n, u s⟫_ℝ)
      (ksEigenvalue q n * ⟪cosineBasis n, u t⟫_ℝ) t := by
  have hfn : ⟪cosineBasis n, f t⟫_ℝ = 0 := by
    rw [← hGf, inner_cosineBasis_modalProj, ite_eq_right_iff.mpr (by omega)]
  simpa [hfn] using plant_modalCoord_ode hu n ht

/-- Observer estimation error trajectory `e(t) = û(t) - u(t)` in `L²((0, 1))`. -/
def observerError (u uHat : ℝ → L2Unit) (t : ℝ) : L2Unit := uHat t - u t

/-- Definitional unfolding of `observerError`. -/
theorem observerError_def (u uHat : ℝ → L2Unit) (t : ℝ) :
    observerError u uHat t = uHat t - u t := by rfl

/-- Pointwise evaluation of `observerError`. -/
@[simp, grind =]
theorem observerError_apply (u uHat : ℝ → L2Unit) (t : ℝ) :
    observerError u uHat t = uHat t - u t := by rfl

/-- Logical characterization of `IsSampledDataSolution`. -/
@[simp, grind =]
theorem isSampledDataSolution_iff {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit}
    {f : ℝ → L2Unit} {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} {u uHat : ℝ → L2Unit} {w : ℝ → ℝ} :
    IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w ↔
      u 0 = valL2 u₀ ∧ uHat 0 = valL2 uHat₀ ∧
        ContDiffOn ℝ 1 u (Set.Ici 0) ∧ ContinuousOn uHat (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → u t ∈ ksDomainL2 ∧ uHat t ∈ ksDomainL2) ∧
        (∀ j : ℕ, ∃ v : ℝ → HBar,
          IsIntervalEvolutionSol (ksAugmentedOp q c N L r) (ksAugmentedForcing c N f)
            (tSeq j) (tSeq (j + 1))
            (mkHBar (u (tSeq j)) (uHat (tSeq j)) (predictorReset c N ξ u uHat (tSeq j))) v ∧
          Set.EqOn (fun t ↦ hbarU (v t)) u (Set.Icc (tSeq j) (tSeq (j + 1))) ∧
          Set.EqOn (fun t ↦ hbarUHat (v t)) uHat (Set.Icc (tSeq j) (tSeq (j + 1))) ∧
          Set.EqOn (fun t ↦ hbarW (v t)) w (Set.Ico (tSeq j) (tSeq (j + 1)))) := by
  rw [isSampledDataSolution_def]

/-- Initial observer error `e(0) = valL2 (û₀ - u₀)` for any sampled-data solution. -/
theorem IsSampledDataSolution.observerError_zero {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) :
    observerError u uHat 0 = valL2 (uHat₀ - u₀) := by
  have h := isSampledDataSolution_iff.mp hsol
  rw [observerError_apply, h.2.1, h.1, map_sub]

/-- Global continuity of `observerError u uHat` on `[0, ∞)`. -/
theorem IsSampledDataSolution.continuousOn_observerError {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) :
    ContinuousOn (observerError u uHat) (Set.Ici 0) := by
  have h := isSampledDataSolution_iff.mp hsol
  exact h.2.2.2.1.sub h.2.2.1.continuousOn

/-- Inter-sample `C¹` regularity of `observerError u uHat` on `(t_j, t_{j + 1})`. -/
theorem IsSampledDataSolution.contDiffOn_observerError_Ioo {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) (j : ℕ) :
    ContDiffOn ℝ 1 (observerError u uHat) (Set.Ioo (tSeq j) (tSeq (j + 1))) := by
  have h := isSampledDataSolution_iff.mp hsol
  exact (hsol.contDiffOn_uHat_Ioo j).sub
    (h.2.2.1.mono fun s hs ↦ (htSeq.nonneg j).trans hs.1.le)

/-- Global off-sample `C¹` regularity `uHat ∈ C¹(ℝ₊ \ {t_j : j ∈ ℕ}; L²((0, 1)))`. -/
theorem IsSampledDataSolution.contDiffOn_uHat_sdiff_range {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) :
    ContDiffOn ℝ 1 uHat (Set.Ici 0 \ Set.range tSeq) := by
  intro t ht
  let j := sampleIndex tSeq t
  have hj := htSeq.mem_Ico_sampleIndex ht.1
  have hlt : tSeq j < t := lt_of_le_of_ne hj.1 fun heq ↦ ht.2 ⟨j, heq⟩
  have hioo : t ∈ Set.Ioo (tSeq j) (tSeq (j + 1)) := ⟨hlt, hj.2⟩
  exact ((hsol.contDiffOn_uHat_Ioo j).contDiffAt (isOpen_Ioo.mem_nhds hioo)).contDiffWithinAt

/-- Global off-sample `C¹` regularity `e ∈ C¹(ℝ₊ \ {t_j : j ∈ ℕ}; L²((0, 1)))`. -/
theorem IsSampledDataSolution.contDiffOn_observerError_sdiff_range {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) :
    ContDiffOn ℝ 1 (observerError u uHat) (Set.Ici 0 \ Set.range tSeq) := by
  have h := isSampledDataSolution_iff.mp hsol
  exact (hsol.contDiffOn_uHat_sdiff_range htSeq).sub (h.2.2.1.mono Set.sdiff_subset)

/-- Spatial domain membership `observerError u uHat t ∈ ksDomainL2` for all `t ≥ 0`. -/
theorem IsSampledDataSolution.observerError_mem_ksDomainL2 {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    observerError u uHat t ∈ ksDomainL2 := by
  have h := isSampledDataSolution_iff.mp hsol
  exact ksDomainL2.sub_mem (h.2.2.2.2.1 t ht).2 (h.2.2.2.2.1 t ht).1

private lemma interSample_hasDerivAt_components {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (tSeq j) (tSeq (j + 1))) :
    ∃ uH4 uHatH4 : H4Unit, uH4 ∈ ksDomainSubmodule ∧ uHatH4 ∈ ksDomainSubmodule ∧
      valL2 uH4 = u t ∧ valL2 uHatH4 = uHat t ∧
      HasDerivAt u (f t - ksPlantOpH4 q uH4) t ∧
      HasDerivAt uHat
        (f t - ksPlantOpH4 q uHatH4 +
          (⟪modalProj N c, uHat t⟫_ℝ - w t) • observerGainProfile N L) t ∧
      HasDerivAt w
        (⟪modalProj N c, f t⟫_ℝ + predictorOp q c N r (uHat t) - r * w t) t := by
  obtain ⟨v, hv, hvu, hvuHat, hvw⟩ := (isSampledDataSolution_iff.mp hsol).2.2.2.2.2 j
  have ht_icc : t ∈ Set.Icc (tSeq j) (tSeq (j + 1)) := ⟨ht.1.le, ht.2.le⟩
  have ht_ico : t ∈ Set.Ico (tSeq j) (tSeq (j + 1)) := ⟨ht.1.le, ht.2⟩
  have hv_mem := hv.mem_domain ht_icc
  have hvDom : v t ∈ ksAugmentedDomain := ksAugmentedOp_domain q c N L r ▸ hv_mem
  let uSub := ksDomainEquiv.symm ⟨hbarU (v t), (mem_ksAugmentedDomain_iff.mp hvDom).1⟩
  let uHatSub := ksDomainEquiv.symm ⟨hbarUHat (v t), (mem_ksAugmentedDomain_iff.mp hvDom).2⟩
  have hu_val : valL2 uSub.1 = u t := (valL2_ksDomainEquiv_symm _).trans (hvu ht_icc)
  have huHat_val : valL2 uHatSub.1 = uHat t := (valL2_ksDomainEquiv_symm _).trans (hvuHat ht_icc)
  have hw_val : hbarW (v t) = w t := hvw ht_ico
  have hvt_eq : v t = mkHBar (valL2 uSub.1) (valL2 uHatSub.1) (w t) := by
    refine hbar_ext ?_ ?_ ?_
    · rw [hbarU_mkHBar, hu_val, ← hvu ht_icc]
    · rw [hbarUHat_mkHBar, huHat_val, ← hvuHat ht_icc]
    · rw [hbarW_mkHBar, ← hw_val]
  have hv_mk_mem : mkHBar (valL2 uSub.1) (valL2 uHatSub.1) (w t) ∈
      (ksAugmentedOp q c N L r).domain := hvt_eq ▸ hv_mem
  have hAv : ksAugmentedOp q c N L r ⟨v t, hv_mem⟩ =
      mkHBar (ksPlantOpH4 q uSub.1)
        (ksTildeOpH4 q c N L uHatSub.1 + w t • observerGainProfile N L)
        (-predictorOp q c N r (uHat t) + r * w t) :=
    (congrArg (ksAugmentedOp q c N L r) (Subtype.ext hvt_eq)).trans
      ((ksAugmentedOp_apply_mkHBar q c N L r uSub.2 uHatSub.2 (w t) hv_mk_mem).trans
        (by rw [huHat_val]))
  have hdv : HasDerivAt v
      (ksAugmentedForcing c N f t - ksAugmentedOp q c N L r ⟨v t, hv_mem⟩) t :=
    (hv.hasDerivWithinAt ht_icc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hev_u : (fun s ↦ hbarU (v s)) =ᶠ[nhds t] u :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ hvu hs
  have hev_uHat : (fun s ↦ hbarUHat (v s)) =ᶠ[nhds t] uHat :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ hvuHat hs
  have hev_w : (fun s ↦ hbarW (v s)) =ᶠ[nhds t] w :=
    Filter.eventually_of_mem (Ico_mem_nhds ht.1 ht.2) fun s hs ↦ hvw hs
  refine ⟨uSub.1, uHatSub.1, uSub.2, uHatSub.2, hu_val, huHat_val, ?_, ?_, ?_⟩
  · have hd := (hbarU.hasFDerivAt.comp_hasDerivAt t hdv).congr_of_eventuallyEq hev_u.symm
    refine hd.congr_deriv ?_
    change hbarU (ksAugmentedForcing c N f t - ksAugmentedOp q c N L r ⟨v t, hv_mem⟩) = _
    rw [map_sub, hbarU_ksAugmentedForcing, hAv, hbarU_mkHBar]
  · have hd := (hbarUHat.hasFDerivAt.comp_hasDerivAt t hdv).congr_of_eventuallyEq hev_uHat.symm
    refine hd.congr_deriv ?_
    change hbarUHat (ksAugmentedForcing c N f t - ksAugmentedOp q c N L r ⟨v t, hv_mem⟩) = _
    rw [map_sub, hbarUHat_ksAugmentedForcing, hAv, hbarUHat_mkHBar, ksTildeOpH4_apply, huHat_val,
      sub_smul]
    abel
  · have hd := (hbarW.hasFDerivAt.comp_hasDerivAt t hdv).congr_of_eventuallyEq hev_w.symm
    refine hd.congr_deriv ?_
    change hbarW (ksAugmentedForcing c N f t - ksAugmentedOp q c N L r ⟨v t, hv_mem⟩) = _
    rw [map_sub, hbarW_ksAugmentedForcing, hAv, hbarW_mkHBar]
    ring

end PlantAndInterSampleDerivs

/-! ### 2. High-Mode Error Decay and Low-Mode / Predictor Integral Equations -/

section ModalErrorAndPredictorEquations

private lemma piecewise_exp_of_hasDerivAt {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {φ : ℝ → ℝ} {μ : ℝ} (hcont : ContinuousOn φ (Set.Ici 0))
    (hderiv : ∀ j : ℕ, ∀ s ∈ Set.Ioo (tSeq j) (tSeq (j + 1)), HasDerivAt φ (μ * φ s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    φ t = Real.exp (μ * t) * φ 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * φ s
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont
  have hg_step : ∀ j : ℕ, ∀ s ∈ Set.Icc (tSeq j) (tSeq (j + 1)), g s = g (tSeq j) := by
    intro j s hs
    have hg_icc : ContinuousOn g (Set.Icc (tSeq j) s) :=
      hg_cont.mono fun u hu ↦ (htSeq.nonneg j).trans hu.1
    have hg_zero : ∀ u ∈ Set.Ioo (tSeq j) s, HasDerivAt g 0 u := fun u hu ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -μ * r) (-μ) u := by
        simpa using (hasDerivAt_id u).const_mul (-μ)
      exact (hlin.exp.mul (hderiv j u ⟨hu.1, hu.2.trans_le hs.2⟩)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hg_icc hg_zero
      intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_zero] at hftc
    linarith
  have hg_sample : ∀ j : ℕ, g (tSeq j) = g 0 := fun j ↦ by
    induction j with
    | zero => rw [htSeq.zero_eq]
    | succ k ih => exact (hg_step k (tSeq (k + 1)) ⟨(htSeq.lt_succ k).le, le_rfl⟩).trans ih
  let j := sampleIndex tSeq t
  have hj := htSeq.mem_Ico_sampleIndex ht
  have hgt : g t = g 0 := (hg_step j t ⟨hj.1, hj.2.le⟩).trans (hg_sample j)
  have hg0 : g 0 = φ 0 := by simp [g]
  calc φ t = Real.exp (μ * t) * g t := by
        simp only [g, ← mul_assoc, ← Real.exp_add]
        rw [show μ * t + -μ * t = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (μ * t) * φ 0 := by rw [hgt, hg0]

/-- Exact exponential evolution of high-frequency observer error modes:
for `n ≥ N + 1` and `t ≥ 0`, `⟪φ_n, e(t)⟫ = exp(μ_n t) ⟪φ_n, e(0)⟫`. -/
theorem inner_cosineBasis_err_eq {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    {n : ℕ} (hn : N + 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ⟪cosineBasis n, observerError u uHat t⟫_ℝ =
      Real.exp (ksEigenvalue q n * t) * ⟪cosineBasis n, observerError u uHat 0⟫_ℝ := by
  have hcont : ContinuousOn (fun s ↦ ⟪cosineBasis n, observerError u uHat s⟫_ℝ) (Set.Ici 0) :=
    (innerSL ℝ (cosineBasis n)).continuous.comp_continuousOn hsol.continuousOn_observerError
  refine piecewise_exp_of_hasDerivAt htSeq hcont (fun j s hs ↦ ?_) ht
  obtain ⟨uH4, uHatH4, hu_mem, huHat_mem, hu_val, huHat_val, hdu, hduHat, _⟩ :=
    interSample_hasDerivAt_components hsol j hs
  have hde := hduHat.sub hdu
  have hcomp := (innerSL ℝ (cosineBasis n)).hasFDerivAt.comp_hasDerivAt s hde
  refine hcomp.congr_deriv ?_
  change ⟪cosineBasis n,
      (f s - ksPlantOpH4 q uHatH4 + (⟪modalProj N c, uHat s⟫_ℝ - w s) • observerGainProfile N L) -
        (f s - ksPlantOpH4 q uH4)⟫_ℝ = _
  have hφ0 : ⟪cosineBasis n, observerGainProfile N L⟫_ℝ = 0 := by
    rw [inner_cosineBasis_observerGainProfile, dite_eq_right (by omega)]
  have herr_sub : (f s - ksPlantOpH4 q uHatH4 +
      (⟪modalProj N c, uHat s⟫_ℝ - w s) • observerGainProfile N L) - (f s - ksPlantOpH4 q uH4) =
      -ksPlantOpH4 q (uHatH4 - uH4) +
        (⟪modalProj N c, uHat s⟫_ℝ - w s) • observerGainProfile N L := by
    rw [map_sub]; abel
  rw [herr_sub, inner_add_right, inner_neg_right,
    inner_cosineBasis_ksPlantOpH4 (ksDomainSubmodule.sub_mem huHat_mem hu_mem) n,
    real_inner_smul_right, hφ0, mul_zero, add_zero, map_sub, huHat_val, hu_val]
  simp only [observerError_apply]; ring

private lemma weighted_high_mode_tsum_le {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) {t : ℝ} (ht : 0 ≤ t)
    {weight : ℕ → ℝ} (hw_nn : ∀ k : ℕ, 0 ≤ weight k)
    (hsum0 : Summable fun k : ℕ ↦
      weight k * ⟪cosineBasis (N + 1 + k), observerError u uHat 0⟫_ℝ ^ 2)
    (hsumt : Summable fun k : ℕ ↦
      weight k * ⟪cosineBasis (N + 1 + k), observerError u uHat t⟫_ℝ ^ 2) :
    (∑' k : ℕ, weight k * ⟪cosineBasis (N + 1 + k), observerError u uHat t⟫_ℝ ^ 2) ≤
      Real.exp (2 * ksEigenvalue q (N + 1) * t) *
        ∑' k : ℕ, weight k * ⟪cosineBasis (N + 1 + k), observerError u uHat 0⟫_ℝ ^ 2 := by
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hsumt (hsum0.mul_left _)
  rw [inner_cosineBasis_err_eq htSeq hsol (Nat.le_add_right (N + 1) k) ht, mul_pow,
    ← Real.exp_nat_mul]
  have hμ : ksEigenvalue q (N + 1 + k) ≤ ksEigenvalue q (N + 1) :=
    (ksEigenvalue_le_of_gt_q hq (Nat.le_add_right (N + 1) k)).1
  have hexp : Real.exp ((2 : ℕ) * (ksEigenvalue q (N + 1 + k) * t)) ≤
      Real.exp (2 * ksEigenvalue q (N + 1) * t) := by
    rw [Real.exp_le_exp]; push_cast; nlinarith
  calc weight k * (Real.exp ((2 : ℕ) * (ksEigenvalue q (N + 1 + k) * t)) *
        ⟪cosineBasis (N + 1 + k), observerError u uHat 0⟫_ℝ ^ 2)
      = Real.exp ((2 : ℕ) * (ksEigenvalue q (N + 1 + k) * t)) *
          (weight k * ⟪cosineBasis (N + 1 + k), observerError u uHat 0⟫_ℝ ^ 2) := by ring
    _ ≤ Real.exp (2 * ksEigenvalue q (N + 1) * t) *
          (weight k * ⟪cosineBasis (N + 1 + k), observerError u uHat 0⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_right hexp (mul_nonneg (hw_nn k) (sq_nonneg _))

private lemma summable_tail_inner_sq (N : ℕ) (v : L2Unit) :
    Summable fun k : ℕ ↦ ⟪cosineBasis (N + 1 + k), v⟫_ℝ ^ 2 := by
  have hpars := cosineBasis.hasSum_inner_mul_inner v v
  have hfn : (fun n : ℕ ↦ ⟪v, cosineBasis n⟫_ℝ * ⟪cosineBasis n, v⟫_ℝ) =
      fun n : ℕ ↦ ⟪cosineBasis n, v⟫_ℝ ^ 2 := by ext n; rw [real_inner_comm (cosineBasis n) v, sq]
  rw [hfn] at hpars
  exact (hpars.summable.comp_injective (add_right_injective (N + 1))).congr fun k ↦ by
    rw [Function.comp_apply, Nat.add_comm]

/-- Squared `L²` high-mode decay bound:
`‖(I - G_N) e(t)‖² ≤ exp(2 μ_{N + 1} t) ‖(I - G_N) e(0)‖²`. -/
theorem norm_sub_modalProj_err_sq_le {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 - modalProj N) (observerError u uHat t)‖ ^ 2 ≤
      Real.exp (2 * ksEigenvalue q (N + 1) * t) *
        ‖(1 - modalProj N) (observerError u uHat 0)‖ ^ 2 := by
  rw [norm_sub_modalProj_sq_eq_tsum, norm_sub_modalProj_sq_eq_tsum]
  simpa only [one_mul] using weighted_high_mode_tsum_le htSeq hsol hq ht (fun _ ↦ zero_le_one)
    (by simpa only [one_mul] using summable_tail_inner_sq N (observerError u uHat 0))
    (by simpa only [one_mul] using summable_tail_inner_sq N (observerError u uHat t))

/-- High-mode `L²` exponential decay bound:
`‖(I - G_N) e(t)‖ ≤ exp(μ_{N + 1} t) ‖(I - G_N) e(0)‖`. -/
theorem norm_sub_modalProj_err_le {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 - modalProj N) (observerError u uHat t)‖ ≤
      Real.exp (ksEigenvalue q (N + 1) * t) *
        ‖(1 - modalProj N) (observerError u uHat 0)‖ := by
  have hsq := norm_sub_modalProj_err_sq_le htSeq hsol hq ht
  have hexp_sq : Real.exp (2 * ksEigenvalue q (N + 1) * t) =
      Real.exp (ksEigenvalue q (N + 1) * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp_sq, ← mul_pow] at hsq
  have hnn : 0 ≤ Real.exp (ksEigenvalue q (N + 1) * t) *
      ‖(1 - modalProj N) (observerError u uHat 0)‖ := by positivity
  nlinarith [norm_nonneg ((1 - modalProj N) (observerError u uHat t))]

/-- High-mode second-derivative `L²` exponential decay bound: for any `e_t ∈ ksDomainSubmodule`
with `valL2 e_t = observerError u uHat t`,
`‖(I - G_N) (deriv2L2 e_t)‖ ≤ exp(μ_{N + 1} t) ‖(I - G_N) (deriv2L2 (û₀ - u₀))‖`. -/
theorem norm_sub_modalProj_deriv2L2_err_le {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit}
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    {f : ℝ → L2Unit} {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) {t : ℝ} (ht : 0 ≤ t)
    {e_t : H4Unit} (he_t : e_t ∈ ksDomainSubmodule) (hval : valL2 e_t = observerError u uHat t) :
    ‖(1 - modalProj N) (deriv2L2 e_t)‖ ≤
      Real.exp (ksEigenvalue q (N + 1) * t) *
        ‖(1 - modalProj N) (deriv2L2 (uHat₀ - u₀))‖ := by
  have he₀ : uHat₀ - u₀ ∈ ksDomainSubmodule := ksDomainSubmodule.sub_mem huHat₀ hu₀
  have hval0 : valL2 (uHat₀ - u₀) = observerError u uHat 0 := hsol.observerError_zero.symm
  have hterm_t : ∀ k : ℕ, ⟪cosineBasis (N + 1 + k), deriv2L2 e_t⟫_ℝ ^ 2 =
      slEigenvalue (N + 1 + k) ^ 2 *
        ⟪cosineBasis (N + 1 + k), observerError u uHat t⟫_ℝ ^ 2 := fun k ↦ by
    rw [inner_cosineBasis_deriv2L2 he_t, hval]; ring
  have hterm_0 : ∀ k : ℕ, ⟪cosineBasis (N + 1 + k), deriv2L2 (uHat₀ - u₀)⟫_ℝ ^ 2 =
      slEigenvalue (N + 1 + k) ^ 2 *
        ⟪cosineBasis (N + 1 + k), observerError u uHat 0⟫_ℝ ^ 2 := fun k ↦ by
    rw [inner_cosineBasis_deriv2L2 he₀, hval0]; ring
  have hsq : ‖(1 - modalProj N) (deriv2L2 e_t)‖ ^ 2 ≤
      (Real.exp (ksEigenvalue q (N + 1) * t) *
        ‖(1 - modalProj N) (deriv2L2 (uHat₀ - u₀))‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (ksEigenvalue q (N + 1) * t) =
      2 * ksEigenvalue q (N + 1) * t by push_cast; ring,
      norm_sub_modalProj_sq_eq_tsum, norm_sub_modalProj_sq_eq_tsum]
    simp_rw [hterm_t, hterm_0]
    exact weighted_high_mode_tsum_le htSeq hsol hq ht (fun k ↦ sq_nonneg _)
      ((summable_tail_inner_sq N (deriv2L2 (uHat₀ - u₀))).congr hterm_0)
      ((summable_tail_inner_sq N (deriv2L2 e_t)).congr hterm_t)
  have hnn : 0 ≤ Real.exp (ksEigenvalue q (N + 1) * t) *
      ‖(1 - modalProj N) (deriv2L2 (uHat₀ - u₀))‖ := by positivity
  nlinarith [norm_nonneg ((1 - modalProj N) (deriv2L2 e_t))]

/-- High-mode fourth-derivative `L²` exponential decay bound: for any `e_t ∈ ksDomainSubmodule`
with `valL2 e_t = observerError u uHat t`,
`‖(I - G_N) (deriv4L2 e_t)‖ ≤ exp(μ_{N + 1} t) ‖(I - G_N) (deriv4L2 (û₀ - u₀))‖`. -/
theorem norm_sub_modalProj_deriv4L2_err_le {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit}
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    {f : ℝ → L2Unit} {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) {t : ℝ} (ht : 0 ≤ t)
    {e_t : H4Unit} (he_t : e_t ∈ ksDomainSubmodule) (hval : valL2 e_t = observerError u uHat t) :
    ‖(1 - modalProj N) (deriv4L2 e_t)‖ ≤
      Real.exp (ksEigenvalue q (N + 1) * t) *
        ‖(1 - modalProj N) (deriv4L2 (uHat₀ - u₀))‖ := by
  have he₀ : uHat₀ - u₀ ∈ ksDomainSubmodule := ksDomainSubmodule.sub_mem huHat₀ hu₀
  have hval0 : valL2 (uHat₀ - u₀) = observerError u uHat 0 := hsol.observerError_zero.symm
  have hterm_t : ∀ k : ℕ, ⟪cosineBasis (N + 1 + k), deriv4L2 e_t⟫_ℝ ^ 2 =
      slEigenvalue (N + 1 + k) ^ 4 *
        ⟪cosineBasis (N + 1 + k), observerError u uHat t⟫_ℝ ^ 2 := fun k ↦ by
    rw [inner_cosineBasis_deriv4L2 he_t, hval]; ring
  have hterm_0 : ∀ k : ℕ, ⟪cosineBasis (N + 1 + k), deriv4L2 (uHat₀ - u₀)⟫_ℝ ^ 2 =
      slEigenvalue (N + 1 + k) ^ 4 *
        ⟪cosineBasis (N + 1 + k), observerError u uHat 0⟫_ℝ ^ 2 := fun k ↦ by
    rw [inner_cosineBasis_deriv4L2 he₀, hval0]; ring
  have hsq : ‖(1 - modalProj N) (deriv4L2 e_t)‖ ^ 2 ≤
      (Real.exp (ksEigenvalue q (N + 1) * t) *
        ‖(1 - modalProj N) (deriv4L2 (uHat₀ - u₀))‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (ksEigenvalue q (N + 1) * t) =
      2 * ksEigenvalue q (N + 1) * t by push_cast; ring,
      norm_sub_modalProj_sq_eq_tsum, norm_sub_modalProj_sq_eq_tsum]
    simp_rw [hterm_t, hterm_0]
    exact weighted_high_mode_tsum_le htSeq hsol hq ht (fun k ↦ by positivity)
      ((summable_tail_inner_sq N (deriv4L2 (uHat₀ - u₀))).congr hterm_0)
      ((summable_tail_inner_sq N (deriv4L2 e_t)).congr hterm_t)
  have hnn : 0 ≤ Real.exp (ksEigenvalue q (N + 1) * t) *
      ‖(1 - modalProj N) (deriv4L2 (uHat₀ - u₀))‖ := by positivity
  nlinarith [norm_nonneg ((1 - modalProj N) (deriv4L2 e_t))]

private lemma inner_modalProj_eq_mulVec (c : L2Unit) (N : ℕ) (v : L2Unit) :
    ⟪modalProj N c, v⟫_ℝ = ((ksOutputMatrix c N) *ᵥ (modalCoord N v).ofLp) 0 := by
  rw [modalProj_apply, ← Fin.sum_univ_eq_sum_range, sum_inner]
  simp only [real_inner_smul_left, Matrix.mulVec, dotProduct, ksOutputMatrix_apply,
    modalCoord_apply, outputCoeff_def]

private lemma sum_diag_add_mul (q : ℝ) (c : L2Unit) {N : ℕ} (i : Fin (N + 1)) (a : ℝ)
    (v : Fin (N + 1) → ℝ) :
    (∑ x : Fin (N + 1), ((if i = x then ksEigenvalue q i else 0) + a * outputCoeff c x) * v x) =
      ksEigenvalue q i * v i + a * ∑ x : Fin (N + 1), outputCoeff c x * v x := by
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte]

/-- Low-mode variation-of-constants integral equation on `[0, ∞)`:
`Q_N e(t) = exp(t (A_N + L C_N)) Q_N e(0)`
`- ∫_0^t exp((t - s) (A_N + L C_N)) L (w(s) - ⟪G_N c, u(s)⟫) ds`. -/
theorem modalCoord_err_eq_variationOfConstants {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    {t : ℝ} (ht : 0 ≤ t) :
    (modalCoord N (observerError u uHat t)).ofLp =
      NormedSpace.exp (t • (ksModeMatrix q N + L * ksOutputMatrix c N)) *ᵥ
          (modalCoord N (observerError u uHat 0)).ofLp -
        ∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • (ksModeMatrix q N + L * ksOutputMatrix c N)) *ᵥ
            (L *ᵥ ![w s - ⟪modalProj N c, u s⟫_ℝ]) := by
  let M := ksModeMatrix q N + L * ksOutputMatrix c N
  let y : ℝ → Fin (N + 1) → ℝ := fun s ↦ (modalCoord N (observerError u uHat s)).ofLp
  let g : ℝ → Fin (N + 1) → ℝ := fun s ↦ -(L *ᵥ ![w s - ⟪modalProj N c, u s⟫_ℝ])
  have hy_cont : ContinuousOn y (Set.Ici 0) :=
    continuousOn_pi.mpr fun i ↦
      ((innerSL ℝ (cosineBasis (i : ℕ))).continuous.comp_continuousOn
        hsol.continuousOn_observerError).congr fun s _ ↦ by
          dsimp only [y, Function.comp_apply, innerSL_apply_apply]; rw [modalCoord_apply]
  have hg_reg : ∀ j : ℕ, ContinuousOn g (Set.Ico (tSeq j) (tSeq (j + 1))) ∧
      ∃ l : Fin (N + 1) → ℝ,
        Filter.Tendsto g (nhdsWithin (tSeq (j + 1)) (Set.Iio (tSeq (j + 1)))) (nhds l) := by
    intro j
    obtain ⟨v, hv, hvu, _, hvw⟩ := (isSampledDataSolution_iff.mp hsol).2.2.2.2.2 j
    let gExt : ℝ → Fin (N + 1) → ℝ := fun s ↦
      -(L *ᵥ ![hbarW (v s) - ⟪modalProj N c, hbarU (v s)⟫_ℝ])
    have hscalar_cont : ContinuousOn (fun s ↦ hbarW (v s) - ⟪modalProj N c, hbarU (v s)⟫_ℝ)
        (Set.Icc (tSeq j) (tSeq (j + 1))) :=
      (hbarW.continuous.comp_continuousOn hv.continuousOn).sub
        ((innerSL ℝ (modalProj N c)).continuous.comp_continuousOn
          (hbarU.continuous.comp_continuousOn hv.continuousOn))
    have hgExt_cont : ContinuousOn gExt (Set.Icc (tSeq j) (tSeq (j + 1))) := by
      refine continuousOn_pi.mpr fun i ↦ ?_
      have heq : (fun s ↦ gExt s i) =
          fun s ↦ -(L i 0 * (hbarW (v s) - ⟪modalProj N c, hbarU (v s)⟫_ℝ)) := by
        ext s; simp [gExt, Matrix.mulVec, dotProduct]
      rw [heq]
      exact (continuousOn_const.mul hscalar_cont).neg
    have hcongr : Set.EqOn gExt g (Set.Ico (tSeq j) (tSeq (j + 1))) := fun s hs ↦ by
      ext i; simp [gExt, g, hvw hs, hvu ⟨hs.1, hs.2.le⟩]
    refine ⟨(hgExt_cont.mono Set.Ico_subset_Icc_self).congr fun s hs ↦ (hcongr hs).symm,
      gExt (tSeq (j + 1)), ?_⟩
    have hlim_icc := (hgExt_cont (tSeq (j + 1)) ⟨(htSeq.lt_succ j).le, le_rfl⟩).mono
      (fun s hs ↦ ⟨hs.1, hs.2.le⟩ :
        Set.Ico (tSeq j) (tSeq (j + 1)) ⊆ Set.Icc (tSeq j) (tSeq (j + 1)))
    have hmem : Set.Ico (tSeq j) (tSeq (j + 1)) ∈
        nhdsWithin (tSeq (j + 1)) (Set.Iio (tSeq (j + 1))) :=
      Filter.mem_of_superset
        (Filter.inter_mem
          (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (htSeq.lt_succ j))) self_mem_nhdsWithin)
        fun s hs ↦ ⟨hs.1, hs.2⟩
    have htend_ext : Filter.Tendsto gExt
        (nhdsWithin (tSeq (j + 1)) (Set.Iio (tSeq (j + 1)))) (nhds (gExt (tSeq (j + 1)))) :=
      hlim_icc.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
    exact htend_ext.congr' (Filter.eventuallyEq_of_mem hmem fun s hs ↦ hcongr hs)
  have hderiv : ∀ j : ℕ, ∀ s ∈ Set.Ioo (tSeq j) (tSeq (j + 1)),
      HasDerivAt y (M *ᵥ y s + g s) s := by
    intro j s hs
    obtain ⟨uH4, uHatH4, hu_mem, huHat_mem, hu_val, huHat_val, hdu, hduHat, _⟩ :=
      interSample_hasDerivAt_components hsol j hs
    have hde := hduHat.sub hdu
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hcomp := (innerSL ℝ (cosineBasis (i : ℕ))).hasFDerivAt.comp_hasDerivAt s hde
    have hyi : (fun τ ↦ y τ i) = ⇑(innerSL ℝ (cosineBasis (i : ℕ))) ∘ (uHat - u) := by
      ext τ; dsimp only [y, Function.comp_apply, innerSL_apply_apply, Pi.sub_apply]
      rw [modalCoord_apply, observerError_apply]
    rw [hyi]
    refine hcomp.congr_deriv ?_
    change ⟪cosineBasis (i : ℕ),
        (f s - ksPlantOpH4 q uHatH4 +
          (⟪modalProj N c, uHat s⟫_ℝ - w s) • observerGainProfile N L) -
          (f s - ksPlantOpH4 q uH4)⟫_ℝ = _
    have herr_sub : (f s - ksPlantOpH4 q uHatH4 +
        (⟪modalProj N c, uHat s⟫_ℝ - w s) • observerGainProfile N L) - (f s - ksPlantOpH4 q uH4) =
        -ksPlantOpH4 q (uHatH4 - uH4) +
          (⟪modalProj N c, observerError u uHat s⟫_ℝ -
            (w s - ⟪modalProj N c, u s⟫_ℝ)) • observerGainProfile N L := by
      rw [map_sub, observerError_apply, inner_sub_right]
      module
    have hφi : ⟪cosineBasis (i : ℕ), observerGainProfile N L⟫_ℝ = L i 0 := by
      rw [inner_cosineBasis_observerGainProfile, dite_eq_left i.2]
    rw [herr_sub, inner_add_right, inner_neg_right,
      inner_cosineBasis_ksPlantOpH4 (ksDomainSubmodule.sub_mem huHat_mem hu_mem) i,
      real_inner_smul_right, hφi, map_sub, huHat_val, hu_val, ← observerError_apply,
      inner_modalProj_eq_mulVec]
    simp only [M, y, g, Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      ksModeMatrix_apply, Matrix.mul_apply, ksOutputMatrix_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, modalCoord_apply]
    have hdiag := sum_diag_add_mul q c i (L i 0)
      (fun x : Fin (N + 1) ↦ ⟪cosineBasis (x : ℕ), observerError u uHat s⟫_ℝ)
    rw [hdiag]; ring
  have hvoc := piecewise_linearVariationOfConstants_of_tendsto_left htSeq M hy_cont
    (fun j ↦ (hg_reg j).1) (fun j ↦ (hg_reg j).2) hderiv ht
  have hneg_int : (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • M) *ᵥ g s) =
      -∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • M) *ᵥ (L *ᵥ ![w s - ⟪modalProj N c, u s⟫_ℝ]) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [g, Matrix.mulVec_neg]
  change y t = _
  rw [hvoc, hneg_int, sub_eq_add_neg]

/-- Norm estimate on the low-mode error `Q_N e(t)` under exponential decay of `A_N + L C_N`:
`‖Q_N e(t)‖ ≤ R exp(-ω t) ‖Q_N e(0)‖ + R ‖L‖ ∫_0^t exp(-ω (t - s)) |w(s) - ⟪G_N c, u(s)⟫| ds`.
-/
theorem norm_modalCoord_err_le {R ω q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (hdecay : ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • (ksModeMatrix q N + L * ksOutputMatrix c N))‖ ≤
        R * Real.exp (-ω * s))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖modalCoord N (observerError u uHat t)‖ ≤
      R * Real.exp (-ω * t) * ‖modalCoord N (observerError u uHat 0)‖ +
        R * ‖L‖ * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * |w s - ⟪modalProj N c, u s⟫_ℝ| := by
  have hR0 : 0 ≤ R := by
    have h0 := hdecay 0 le_rfl
    simp only [zero_smul, NormedSpace.exp_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let M := ksModeMatrix q N + L * ksOutputMatrix c N
  let δ : ℝ → ℝ := fun s ↦ w s - ⟪modalProj N c, u s⟫_ℝ
  have hδ_int : ∀ j : ℕ, IntervalIntegrable (fun s ↦ |δ s|) volume (tSeq j) (tSeq (j + 1)) := by
    intro j
    obtain ⟨v, hv, hvu, _, hvw⟩ := (isSampledDataSolution_iff.mp hsol).2.2.2.2.2 j
    let δExt : ℝ → ℝ := fun s ↦ |hbarW (v s) - ⟪modalProj N c, hbarU (v s)⟫_ℝ|
    have hcont_ext : ContinuousOn δExt (Set.Icc (tSeq j) (tSeq (j + 1))) :=
      ((hbarW.continuous.comp_continuousOn hv.continuousOn).sub
        ((innerSL ℝ (modalProj N c)).continuous.comp_continuousOn
          (hbarU.continuous.comp_continuousOn hv.continuousOn))).abs
    have hcongr : Set.EqOn δExt (fun s ↦ |δ s|) (Set.Ico (tSeq j) (tSeq (j + 1))) :=
      fun s hs ↦ by simp [δExt, δ, hvw hs, hvu ⟨hs.1, hs.2.le⟩]
    have hlim : Filter.Tendsto (fun s ↦ |δ s|)
        (nhdsWithin (tSeq (j + 1)) (Set.Iio (tSeq (j + 1)))) (nhds (δExt (tSeq (j + 1)))) := by
      have hmem : Set.Ico (tSeq j) (tSeq (j + 1)) ∈
          nhdsWithin (tSeq (j + 1)) (Set.Iio (tSeq (j + 1))) :=
        Filter.mem_of_superset
          (Filter.inter_mem
            (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (htSeq.lt_succ j))) self_mem_nhdsWithin)
          fun s hs ↦ ⟨hs.1, hs.2⟩
      exact (((hcont_ext (tSeq (j + 1)) ⟨(htSeq.lt_succ j).le, le_rfl⟩).mono
        Set.Ico_subset_Icc_self).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)).congr'
        (Filter.eventuallyEq_of_mem hmem fun s hs ↦ hcongr hs)
    have hcont_ico : ContinuousOn (fun s ↦ |δ s|) (Set.Ico (tSeq j) (tSeq (j + 1))) :=
      (hcont_ext.mono Set.Ico_subset_Icc_self).congr fun s hs ↦ (hcongr hs).symm
    exact intervalIntegrable_of_continuousOn_Ico_isBounded (htSeq.lt_succ j).le hcont_ico
      (isBounded_image_Ico_of_tendsto_left (htSeq.lt_succ j) hcont_ico ⟨_, hlim⟩)
  have hδ_0t : IntervalIntegrable (fun s ↦ |δ s|) volume 0 t := by
    have hpref : ∀ k : ℕ, IntervalIntegrable (fun s ↦ |δ s|) volume 0 (tSeq k) := fun k ↦ by
      induction k with
      | zero => rw [htSeq.zero_eq]
      | succ k ih => exact ih.trans (hδ_int k)
    let j := sampleIndex tSeq t
    have hj := htSeq.mem_Ico_sampleIndex ht
    exact (hpref j).trans ((hδ_int j).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (htSeq.lt_succ j).le]; exact ⟨hj.1, hj.2.le⟩)))
  have hexp_δ_int : IntervalIntegrable
      (fun s ↦ R * ‖L‖ * (Real.exp (-ω * (t - s)) * |δ s|)) volume 0 t := by
    have hexp_cont : Continuous fun s : ℝ ↦ R * ‖L‖ * Real.exp (-ω * (t - s)) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))
    simpa only [mul_assoc] using hδ_0t.continuousOn_mul hexp_cont.continuousOn
  have hvoc := congrArg (WithLp.toLp 2) (modalCoord_err_eq_variationOfConstants htSeq hsol ht)
  rw [WithLp.toLp_ofLp] at hvoc
  change modalCoord N (observerError u uHat t) =
      WithLp.toLp 2 (NormedSpace.exp (t • M) *ᵥ (modalCoord N (observerError u uHat 0)).ofLp) -
        WithLp.toLp 2 (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • M) *ᵥ (L *ᵥ ![δ s])) at hvoc
  have hnorm1 : ‖WithLp.toLp 2
      (NormedSpace.exp (t • M) *ᵥ (modalCoord N (observerError u uHat 0)).ofLp)‖ ≤
      R * Real.exp (-ω * t) * ‖modalCoord N (observerError u uHat 0)‖ :=
    (Matrix.l2_opNorm_mulVec (NormedSpace.exp (t • M))
      (modalCoord N (observerError u uHat 0))).trans
      (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _))
  let toLpCLM : (Fin (N + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (N + 1) → ℝ)).symm.toLinearMap.toContinuousLinearMap
  have hpush : WithLp.toLp 2 (∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • M) *ᵥ (L *ᵥ ![δ s])) =
      ∫ s in (0 : ℝ)..t,
        WithLp.toLp 2 (NormedSpace.exp ((t - s) • M) *ᵥ (L *ᵥ ![δ s])) := by
    have hg_vec : ∀ j : ℕ, IntervalIntegrable
        (fun s ↦ NormedSpace.exp ((t - s) • M) *ᵥ (L *ᵥ ![δ s])) volume
          (tSeq j) (tSeq (j + 1)) := by
      intro j
      obtain ⟨v, hv, hvu, _, hvw⟩ := (isSampledDataSolution_iff.mp hsol).2.2.2.2.2 j
      let g1 : ℝ → Fin (N + 1) → ℝ := fun s ↦ L *ᵥ ![δ s]
      let g1Ext : ℝ → Fin (N + 1) → ℝ := fun s ↦
        L *ᵥ ![hbarW (v s) - ⟪modalProj N c, hbarU (v s)⟫_ℝ]
      have hg1Ext : ContinuousOn g1Ext (Set.Icc (tSeq j) (tSeq (j + 1))) :=
        continuousOn_pi.mpr fun i ↦ by
          have heq : (fun s ↦ g1Ext s i) =
              fun s ↦ L i 0 * (hbarW (v s) - ⟪modalProj N c, hbarU (v s)⟫_ℝ) := by
            ext s; simp [g1Ext, Matrix.mulVec, dotProduct]
          rw [heq]
          exact continuousOn_const.mul
            ((hbarW.continuous.comp_continuousOn hv.continuousOn).sub
              ((innerSL ℝ (modalProj N c)).continuous.comp_continuousOn
                (hbarU.continuous.comp_continuousOn hv.continuousOn)))
      have hc1 : Set.EqOn g1Ext g1 (Set.Ico (tSeq j) (tSeq (j + 1))) := fun s hs ↦ by
        ext i; simp [g1Ext, g1, δ, hvw hs, hvu ⟨hs.1, hs.2.le⟩]
      have hmem : Set.Ico (tSeq j) (tSeq (j + 1)) ∈
          nhdsWithin (tSeq (j + 1)) (Set.Iio (tSeq (j + 1))) :=
        Filter.mem_of_superset
          (Filter.inter_mem
            (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (htSeq.lt_succ j))) self_mem_nhdsWithin)
          fun s hs ↦ ⟨hs.1, hs.2⟩
      have hlim1 : Filter.Tendsto g1
          (nhdsWithin (tSeq (j + 1)) (Set.Iio (tSeq (j + 1)))) (nhds (g1Ext (tSeq (j + 1)))) :=
        (((hg1Ext (tSeq (j + 1)) ⟨(htSeq.lt_succ j).le, le_rfl⟩).mono
          Set.Ico_subset_Icc_self).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)).congr'
          (Filter.eventuallyEq_of_mem hmem fun s hs ↦ hc1 hs)
      have hg1_int := intervalIntegrable_of_continuousOn_Ico_isBounded (htSeq.lt_succ j).le
        ((hg1Ext.mono Set.Ico_subset_Icc_self).congr fun s hs ↦ (hc1 hs).symm)
        (isBounded_image_Ico_of_tendsto_left (htSeq.lt_succ j)
          ((hg1Ext.mono Set.Ico_subset_Icc_self).congr fun s hs ↦ (hc1 hs).symm) ⟨_, hlim1⟩)
      have heq : (fun s ↦ NormedSpace.exp ((t - s) • M) *ᵥ g1 s) =
          ∑ i : Fin (N + 1), ∑ m : Fin (N + 1),
            fun s ↦ NormedSpace.exp ((t - s) • M) i m • Pi.single i (g1 s m) := by
        ext s i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [heq]
      refine IntervalIntegrable.sum Finset.univ fun i _ ↦
        IntervalIntegrable.sum Finset.univ fun m _ ↦ ?_
      have hexp_c : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • M) i m :=
        ((continuous_apply m).comp (continuous_apply i)).comp
          ((continuous_iff_continuousAt.mpr fun r ↦
            (hasDerivAt_exp_smul_const M r).continuousAt).comp
            (continuous_const.sub continuous_id))
      let P : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
        (LinearMap.single ℝ (fun _ : Fin (N + 1) ↦ ℝ) i).toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) m)
      have hP_int : IntervalIntegrable
          (fun s ↦ Pi.single (M := fun _ : Fin (N + 1) ↦ ℝ) i (g1 s m)) volume
          (tSeq j) (tSeq (j + 1)) :=
        ⟨P.integrable_comp hg1_int.1, P.integrable_comp hg1_int.2⟩
      exact hP_int.continuousOn_smul hexp_c.continuousOn
    have hpref : ∀ k : ℕ, IntervalIntegrable
        (fun s ↦ NormedSpace.exp ((t - s) • M) *ᵥ (L *ᵥ ![δ s])) volume 0 (tSeq k) := fun k ↦ by
      induction k with
      | zero => rw [htSeq.zero_eq]
      | succ k ih => exact ih.trans (hg_vec k)
    let j := sampleIndex tSeq t
    have hj := htSeq.mem_Ico_sampleIndex ht
    have hint_0t := (hpref j).trans ((hg_vec j).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (htSeq.lt_succ j).le]; exact ⟨hj.1, hj.2.le⟩)))
    exact (toLpCLM.intervalIntegral_comp_comm hint_0t).symm
  have hnorm2 : ‖WithLp.toLp 2 (∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • M) *ᵥ (L *ᵥ ![δ s]))‖ ≤
      R * ‖L‖ * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * |δ s| := by
    rw [hpush]
    have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        ‖WithLp.toLp 2 (NormedSpace.exp ((t - s) • M) *ᵥ (L *ᵥ ![δ s]))‖ ≤
          R * ‖L‖ * (Real.exp (-ω * (t - s)) * |δ s|) := by
      intro s hs
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hvec1 : ‖WithLp.toLp 2 ![δ s]‖ = |δ s| := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs]
      calc ‖WithLp.toLp 2 (NormedSpace.exp ((t - s) • M) *ᵥ (L *ᵥ ![δ s]))‖
          ≤ ‖NormedSpace.exp ((t - s) • M)‖ * ‖WithLp.toLp 2 (L *ᵥ ![δ s])‖ :=
            Matrix.l2_opNorm_mulVec _ (WithLp.toLp 2 (L *ᵥ ![δ s]))
        _ ≤ (R * Real.exp (-ω * (t - s))) * (‖L‖ * ‖WithLp.toLp 2 ![δ s]‖) :=
            mul_le_mul (hdecay (t - s) hts)
              (Matrix.l2_opNorm_mulVec L (WithLp.toLp 2 ![δ s])) (norm_nonneg _) (by positivity)
        _ = R * ‖L‖ * (Real.exp (-ω * (t - s)) * |δ s|) := by rw [hvec1]; ring
    calc ‖∫ s in (0 : ℝ)..t, WithLp.toLp 2 (NormedSpace.exp ((t - s) • M) *ᵥ (L *ᵥ ![δ s]))‖
        ≤ ∫ s in (0 : ℝ)..t, R * ‖L‖ * (Real.exp (-ω * (t - s)) * |δ s|) :=
          intervalIntegral.norm_integral_le_of_norm_le ht
            (Filter.Eventually.of_forall fun s hs ↦ hpt s hs) hexp_δ_int
      _ = R * ‖L‖ * ∫ s in (0 : ℝ)..t, Real.exp (-ω * (t - s)) * |δ s| :=
          intervalIntegral.integral_const_mul _ _
  rw [hvoc]
  exact (norm_sub_le _ _).trans (add_le_add hnorm1 hnorm2)

private lemma inner_modalProj_neg_ksPlantOpH4 {q : ℝ} (c : L2Unit) (N : ℕ) (r : ℝ)
    {u : H4Unit} (hu : u ∈ ksDomainSubmodule) :
    ⟪modalProj N c, -ksPlantOpH4 q u⟫_ℝ =
      predictorOp q c N r (valL2 u) - r * ⟪modalProj N c, valL2 u⟫_ℝ := by
  have hsum : predictorKernel q c N r - r • modalProj N c =
      ∑ i : Fin (N + 1), (ksEigenvalue q i * outputCoeff c i) • cosineBasis i := by
    rw [predictorKernel_def]; abel
  rw [predictorOp_apply, ← real_inner_smul_left, ← inner_sub_left, hsum, sum_inner,
    modalProj_apply, ← Fin.sum_univ_eq_sum_range, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_left, inner_neg_right,
    inner_cosineBasis_ksPlantOpH4 hu i, outputCoeff_def]
  ring

/-- Predictor error value at each sampling instant `t_j`:
`w(t_j) - ⟪G_N c, u(t_j)⟫ = ξ(t_j) - ⟪(I - G_N) c, (I - G_N) e(t_j)⟫`. -/
theorem predictor_err_at_sampling {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) (j : ℕ) :
    w (tSeq j) - ⟪modalProj N c, u (tSeq j)⟫_ℝ =
      ξ (tSeq j) - ⟪(1 - modalProj N) c, (1 - modalProj N) (observerError u uHat (tSeq j))⟫_ℝ := by
  obtain ⟨v, hv, _, _, hvw⟩ := (isSampledDataSolution_iff.mp hsol).2.2.2.2.2 j
  have hw_eq : w (tSeq j) = predictorReset c N ξ u uHat (tSeq j) := by
    rw [← hvw ⟨le_rfl, htSeq.lt_succ j⟩]
    dsimp only
    rw [hv.apply_left, hbarW_mkHBar]
  rw [hw_eq, predictorReset_def, plantOutput_def, ← inner_sub_modalProj_self, observerError_apply]
  change (⟪c, u (tSeq j)⟫_ℝ + ξ (tSeq j) + ⟪modalProj N c - c, uHat (tSeq j)⟫_ℝ) -
      ⟪modalProj N c, u (tSeq j)⟫_ℝ =
    ξ (tSeq j) - ⟪c - modalProj N c, uHat (tSeq j) - u (tSeq j)⟫_ℝ
  rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]
  ring

/-- Inter-sample predictor error integral equation on `[t_j, t_{j + 1})`:
`w(t) - ⟪G_N c, u(t)⟫ = exp(-r (t - t_j)) ξ(t_j)`
`- exp(-r (t - t_j)) ⟪(I - G_N) c, (I - G_N) e(t_j)⟫`
`+ ∫_{t_j}^t exp(-r (t - s)) (C_N (A_N + r I) Q_N e(s))_0 ds`. -/
theorem predictor_err_eq_variationOfConstants {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (tSeq j) (tSeq (j + 1))) :
    w t - ⟪modalProj N c, u t⟫_ℝ =
      Real.exp (-r * (t - tSeq j)) * ξ (tSeq j) -
        Real.exp (-r * (t - tSeq j)) *
          ⟪(1 - modalProj N) c, (1 - modalProj N) (observerError u uHat (tSeq j))⟫_ℝ +
        ∫ s in tSeq j..t,
          Real.exp (-r * (t - s)) *
            ((ksOutputMatrix c N * (ksModeMatrix q N + r • 1)) *ᵥ
              (modalCoord N (observerError u uHat s)).ofLp) 0 := by
  let δ : ℝ → ℝ := fun s ↦ w s - ⟪modalProj N c, u s⟫_ℝ
  let h : ℝ → ℝ := fun s ↦
    ((ksOutputMatrix c N * (ksModeMatrix q N + r • 1)) *ᵥ
      (modalCoord N (observerError u uHat s)).ofLp) 0
  obtain ⟨v, hv, hvu, _, hvw⟩ := (isSampledDataSolution_iff.mp hsol).2.2.2.2.2 j
  have hδ_cont : ContinuousOn δ (Set.Ico (tSeq j) (tSeq (j + 1))) := by
    have h1 : ContinuousOn (fun s ↦ hbarW (v s) - ⟪modalProj N c, hbarU (v s)⟫_ℝ)
        (Set.Ico (tSeq j) (tSeq (j + 1))) :=
      ((hbarW.continuous.comp_continuousOn hv.continuousOn).sub
        ((innerSL ℝ (modalProj N c)).continuous.comp_continuousOn
          (hbarU.continuous.comp_continuousOn hv.continuousOn))).mono Set.Ico_subset_Icc_self
    exact h1.congr fun s hs ↦ by simp [δ, hvw hs, hvu ⟨hs.1, hs.2.le⟩]
  have hh_cont : ContinuousOn h (Set.Ico (tSeq j) (tSeq (j + 1))) := by
    have heq : h = fun s ↦ predictorOp q c N r (observerError u uHat s) := by
      ext s; exact (predictorOp_eq_matrix_mulVec q c N r (observerError u uHat s)).symm
    rw [heq]
    exact (predictorOp q c N r).continuous.comp_continuousOn
      (hsol.continuousOn_observerError.mono fun s hs ↦ (htSeq.nonneg j).trans hs.1)
  have hδ_deriv : ∀ s ∈ Set.Ioo (tSeq j) (tSeq (j + 1)), HasDerivAt δ (h s - r * δ s) s := by
    intro s hs
    obtain ⟨uH4, _, hu_mem, _, hu_val, _, hdu, _, hdw⟩ :=
      interSample_hasDerivAt_components hsol j hs
    have hdu_c := (innerSL ℝ (modalProj N c)).hasFDerivAt.comp_hasDerivAt s hdu
    refine (hdw.sub hdu_c).congr_deriv ?_
    change (⟪modalProj N c, f s⟫_ℝ + predictorOp q c N r (uHat s) - r * w s) -
        ⟪modalProj N c, f s - ksPlantOpH4 q uH4⟫_ℝ = _
    have hsub : f s - ksPlantOpH4 q uH4 = f s + (-ksPlantOpH4 q uH4) := sub_eq_add_neg _ _
    rw [hsub, inner_add_right, inner_modalProj_neg_ksPlantOpH4 c N r hu_mem, hu_val]
    have hp : h s = predictorOp q c N r (uHat s) - predictorOp q c N r (u s) := by
      rw [← map_sub, ← observerError_apply]
      exact (predictorOp_eq_matrix_mulVec q c N r (observerError u uHat s)).symm
    rw [hp]; dsimp only [δ]; ring
  have hvoc := scalar_variationOfConstants_sampling j ht hδ_cont hh_cont hδ_deriv
  change δ t = _
  rw [hvoc, show δ (tSeq j) = ξ (tSeq j) -
      ⟪(1 - modalProj N) c, (1 - modalProj N) (observerError u uHat (tSeq j))⟫_ℝ from
    predictor_err_at_sampling htSeq hsol j]
  ring

end ModalErrorAndPredictorEquations

/-! ### 3. Finite-Dimensional ODE Observer Reduction -/

section FiniteDimObserverODE

/-- Finite-dimensional sampled-data ODE observer solution predicate on `[0, ∞)` for modal
coordinates `aHat` and scalar predictor `w` under `G_N f = f` and `G_N û₀ = û₀`. -/
def IsFiniteDimObserverODESol (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) (uHat₀ : H4Unit) (f : ℝ → L2Unit)
    (ξ : ℝ → ℝ) (tSeq : ℕ → ℝ) (u : ℝ → L2Unit)
    (aHat : ℝ → Fin (N + 1) → ℝ) (w : ℝ → ℝ) : Prop :=
  (∀ i : Fin (N + 1), aHat 0 i = ⟪cosineBasis i, valL2 uHat₀⟫_ℝ) ∧
    ContinuousOn aHat (Set.Ici 0) ∧
    (∀ j : ℕ, ContinuousOn w (Set.Ico (tSeq j) (tSeq (j + 1))) ∧
      w (tSeq j) = plantOutput c ξ u (tSeq j) +
        ⟪(modalProj N - 1) c, ∑ i : Fin (N + 1), aHat (tSeq j) i • cosineBasis i⟫_ℝ ∧
      (∀ t ∈ Set.Ioo (tSeq j) (tSeq (j + 1)),
        (∀ i : Fin (N + 1), HasDerivAt (fun s ↦ aHat s i)
          (ksEigenvalue q i * aHat t i + ⟪cosineBasis i, f t⟫_ℝ -
            L i 0 * (w t - ∑ m : Fin (N + 1), outputCoeff c m * aHat t m)) t) ∧
        HasDerivAt w
          ((∑ m : Fin (N + 1), ksEigenvalue q m * outputCoeff c m * aHat t m) +
            ⟪modalProj N c, f t⟫_ℝ -
            r * (w t - ∑ m : Fin (N + 1), outputCoeff c m * aHat t m)) t))

/-- Definitional unfolding of `IsFiniteDimObserverODESol`. -/
theorem isFiniteDimObserverODESol_def (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) (uHat₀ : H4Unit) (f : ℝ → L2Unit)
    (ξ : ℝ → ℝ) (tSeq : ℕ → ℝ) (u : ℝ → L2Unit)
    (aHat : ℝ → Fin (N + 1) → ℝ) (w : ℝ → ℝ) :
    IsFiniteDimObserverODESol q c N L r uHat₀ f ξ tSeq u aHat w =
      ((∀ i : Fin (N + 1), aHat 0 i = ⟪cosineBasis i, valL2 uHat₀⟫_ℝ) ∧
        ContinuousOn aHat (Set.Ici 0) ∧
        (∀ j : ℕ, ContinuousOn w (Set.Ico (tSeq j) (tSeq (j + 1))) ∧
          w (tSeq j) = plantOutput c ξ u (tSeq j) +
            ⟪(modalProj N - 1) c, ∑ i : Fin (N + 1), aHat (tSeq j) i • cosineBasis i⟫_ℝ ∧
          (∀ t ∈ Set.Ioo (tSeq j) (tSeq (j + 1)),
            (∀ i : Fin (N + 1), HasDerivAt (fun s ↦ aHat s i)
              (ksEigenvalue q i * aHat t i + ⟪cosineBasis i, f t⟫_ℝ -
                L i 0 * (w t - ∑ m : Fin (N + 1), outputCoeff c m * aHat t m)) t) ∧
            HasDerivAt w
              ((∑ m : Fin (N + 1), ksEigenvalue q m * outputCoeff c m * aHat t m) +
                ⟪modalProj N c, f t⟫_ℝ -
                r * (w t - ∑ m : Fin (N + 1), outputCoeff c m * aHat t m)) t))) := by
  rfl

/-- Logical characterization of `IsFiniteDimObserverODESol`. -/
@[simp, grind =]
theorem isFiniteDimObserverODESol_iff {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} {u : ℝ → L2Unit}
    {aHat : ℝ → Fin (N + 1) → ℝ} {w : ℝ → ℝ} :
    IsFiniteDimObserverODESol q c N L r uHat₀ f ξ tSeq u aHat w ↔
      (∀ i : Fin (N + 1), aHat 0 i = ⟪cosineBasis i, valL2 uHat₀⟫_ℝ) ∧
        ContinuousOn aHat (Set.Ici 0) ∧
        (∀ j : ℕ, ContinuousOn w (Set.Ico (tSeq j) (tSeq (j + 1))) ∧
          w (tSeq j) = plantOutput c ξ u (tSeq j) +
            ⟪(modalProj N - 1) c, ∑ i : Fin (N + 1), aHat (tSeq j) i • cosineBasis i⟫_ℝ ∧
          (∀ t ∈ Set.Ioo (tSeq j) (tSeq (j + 1)),
            (∀ i : Fin (N + 1), HasDerivAt (fun s ↦ aHat s i)
              (ksEigenvalue q i * aHat t i + ⟪cosineBasis i, f t⟫_ℝ -
                L i 0 * (w t - ∑ m : Fin (N + 1), outputCoeff c m * aHat t m)) t) ∧
            HasDerivAt w
              ((∑ m : Fin (N + 1), ksEigenvalue q m * outputCoeff c m * aHat t m) +
                ⟪modalProj N c, f t⟫_ℝ -
                r * (w t - ∑ m : Fin (N + 1), outputCoeff c m * aHat t m)) t)) := by
  rw [isFiniteDimObserverODESol_def]

/-- Reduction of the PDE sampled-data observer to the finite-dimensional ODE observer when
`G_N f(t) = f(t)` for all `t ≥ 0` and `G_N û₀ = û₀`. -/
theorem sampledDataSolution_finiteDim_reduction {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit}
    {f : ℝ → L2Unit} {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    (hGf : ∀ t : ℝ, 0 ≤ t → modalProj N (f t) = f t)
    (hGuHat₀ : modalProj N (valL2 uHat₀) = valL2 uHat₀)
    {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) :
    let aHat : ℝ → Fin (N + 1) → ℝ := fun t i ↦ ⟪cosineBasis i, uHat t⟫_ℝ
    (∀ t : ℝ, 0 ≤ t → uHat t = ∑ i : Fin (N + 1), aHat t i • cosineBasis i) ∧
      IsFiniteDimObserverODESol q c N L r uHat₀ f ξ tSeq u aHat w := by
  intro aHat
  have hs_iff := isSampledDataSolution_iff.mp hsol
  have hhigh_zero : ∀ n : ℕ, N + 1 ≤ n → ∀ t : ℝ, 0 ≤ t → ⟪cosineBasis n, uHat t⟫_ℝ = 0 := by
    intro n hn t ht
    have hcont : ContinuousOn (fun s ↦ ⟪cosineBasis n, uHat s⟫_ℝ) (Set.Ici 0) :=
      (innerSL ℝ (cosineBasis n)).continuous.comp_continuousOn hs_iff.2.2.2.1
    have h0 : ⟪cosineBasis n, uHat 0⟫_ℝ = 0 := by
      rw [hs_iff.2.1, ← hGuHat₀, inner_cosineBasis_modalProj, ite_eq_right_iff.mpr (by omega)]
    have heq := piecewise_exp_of_hasDerivAt (μ := ksEigenvalue q n) htSeq hcont
      (fun j s hs ↦ ?_) ht
    · rw [heq, h0, mul_zero]
    · obtain ⟨_, uHatH4, _, huHat_mem, _, huHat_val, _, hduHat, _⟩ :=
        interSample_hasDerivAt_components hsol j hs
      have hcomp := (innerSL ℝ (cosineBasis n)).hasFDerivAt.comp_hasDerivAt s hduHat
      refine hcomp.congr_deriv ?_
      change ⟪cosineBasis n, f s - ksPlantOpH4 q uHatH4 +
          (⟪modalProj N c, uHat s⟫_ℝ - w s) • observerGainProfile N L⟫_ℝ = _
      have hs0 : 0 ≤ s := (htSeq.nonneg j).trans hs.1.le
      have hfn : ⟪cosineBasis n, f s⟫_ℝ = 0 := by
        rw [← hGf s hs0, inner_cosineBasis_modalProj, ite_eq_right_iff.mpr (by omega)]
      have hφ0 : ⟪cosineBasis n, observerGainProfile N L⟫_ℝ = 0 := by
        rw [inner_cosineBasis_observerGainProfile, dite_eq_right (by omega)]
      rw [inner_add_right, inner_sub_right, hfn, inner_cosineBasis_ksPlantOpH4 huHat_mem n,
        huHat_val, real_inner_smul_right, hφ0]
      ring
  have huHat_sum : ∀ t : ℝ, 0 ≤ t → uHat t = ∑ i : Fin (N + 1), aHat t i • cosineBasis i := by
    intro t ht
    have hnorm0 : ‖(1 - modalProj N) (uHat t)‖ ^ 2 = 0 := by
      rw [norm_sub_modalProj_sq_eq_tsum]
      have hz : ∀ k : ℕ, ⟪cosineBasis (N + 1 + k), uHat t⟫_ℝ ^ 2 = 0 := fun k ↦ by
        rw [hhigh_zero (N + 1 + k) (Nat.le_add_right _ _) t ht]; ring
      simp [hz]
    have hsub0 : uHat t - modalProj N (uHat t) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    rw [sub_eq_zero.mp hsub0, modalProj_apply_inner_left, ← Fin.sum_univ_eq_sum_range]
  refine ⟨huHat_sum, isFiniteDimObserverODESol_iff.mpr ?_⟩
  refine ⟨fun i ↦ by simp [aHat, hs_iff.2.1],
    continuousOn_pi.mpr fun i ↦
      (innerSL ℝ (cosineBasis (i : ℕ))).continuous.comp_continuousOn hs_iff.2.2.2.1,
    fun j ↦ ?_⟩
  obtain ⟨v, hv, _, _, hvw⟩ := hs_iff.2.2.2.2.2 j
  have hw_cont : ContinuousOn w (Set.Ico (tSeq j) (tSeq (j + 1))) :=
    ((hbarW.continuous.comp_continuousOn hv.continuousOn).mono Set.Ico_subset_Icc_self).congr
      fun s hs ↦ (hvw hs).symm
  have hw_reset : w (tSeq j) = plantOutput c ξ u (tSeq j) +
      ⟪(modalProj N - 1) c, ∑ i : Fin (N + 1), aHat (tSeq j) i • cosineBasis i⟫_ℝ := by
    rw [← huHat_sum (tSeq j) (htSeq.nonneg j), ← predictorReset_def,
      ← hvw ⟨le_rfl, htSeq.lt_succ j⟩]
    dsimp only
    rw [hv.apply_left, hbarW_mkHBar]
  refine ⟨hw_cont, hw_reset, fun t ht ↦ ?_⟩
  obtain ⟨_, uHatH4, _, huHat_mem, _, huHat_val, _, hduHat, hdw⟩ :=
    interSample_hasDerivAt_components hsol j ht
  have hmc_uHat : ⟪modalProj N c, uHat t⟫_ℝ = ∑ m : Fin (N + 1), outputCoeff c m * aHat t m := by
    rw [modalProj_apply, ← Fin.sum_univ_eq_sum_range, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [real_inner_smul_left, outputCoeff_def]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hcomp := (innerSL ℝ (cosineBasis (i : ℕ))).hasFDerivAt.comp_hasDerivAt t hduHat
    refine hcomp.congr_deriv ?_
    change ⟪cosineBasis (i : ℕ), f t - ksPlantOpH4 q uHatH4 +
        (⟪modalProj N c, uHat t⟫_ℝ - w t) • observerGainProfile N L⟫_ℝ = _
    have hφi : ⟪cosineBasis (i : ℕ), observerGainProfile N L⟫_ℝ = L i 0 := by
      rw [inner_cosineBasis_observerGainProfile, dite_eq_left i.2]
    rw [inner_add_right, inner_sub_right, inner_cosineBasis_ksPlantOpH4 huHat_mem i, huHat_val,
      real_inner_smul_right, hφi, hmc_uHat]
    dsimp only [aHat]; ring
  · refine hdw.congr_deriv ?_
    rw [predictorOp_apply, predictorKernel_def, inner_add_left, real_inner_smul_left, sum_inner,
      hmc_uHat]
    have hsum : (∑ m : Fin (N + 1),
        ⟪(ksEigenvalue q m * outputCoeff c m) • cosineBasis m, uHat t⟫_ℝ) =
        ∑ m : Fin (N + 1), ksEigenvalue q m * outputCoeff c m * aHat t m :=
      Finset.sum_congr rfl fun m _ ↦ real_inner_smul_left _ _ _
    rw [hsum]; ring

private lemma isFiniteDimObserverODESol_unique {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq) {u : ℝ → L2Unit}
    {a₁ a₂ : ℝ → Fin (N + 1) → ℝ} {w₁ w₂ : ℝ → ℝ}
    (h₁ : IsFiniteDimObserverODESol q c N L r uHat₀ f ξ tSeq u a₁ w₁)
    (h₂ : IsFiniteDimObserverODESol q c N L r uHat₀ f ξ tSeq u a₂ w₂) :
    Set.EqOn a₁ a₂ (Set.Ici 0) ∧ Set.EqOn w₁ w₂ (Set.Ici 0) := by
  have h1 := isFiniteDimObserverODESol_iff.mp h₁
  have h2 := isFiniteDimObserverODESol_iff.mp h₂
  let M : Matrix (Fin (N + 1) ⊕ Fin 1) (Fin (N + 1) ⊕ Fin 1) ℝ := fun p₁ p₂ ↦
    match p₁, p₂ with
    | Sum.inl i, Sum.inl m => (if i = m then ksEigenvalue q i else 0) + L i 0 * outputCoeff c m
    | Sum.inl i, Sum.inr _ => -L i 0
    | Sum.inr _, Sum.inl m => (ksEigenvalue q m + r) * outputCoeff c m
    | Sum.inr _, Sum.inr _ => -r
  let z : ℝ → Fin (N + 1) ⊕ Fin 1 → ℝ := fun s ↦ Sum.elim (a₁ s - a₂ s) ![w₁ s - w₂ s]
  have hode_step : ∀ j : ℕ, a₁ (tSeq j) = a₂ (tSeq j) →
      ∀ τ ∈ Set.Ico (tSeq j) (tSeq (j + 1)), a₁ τ = a₂ τ ∧ w₁ τ = w₂ τ := by
    intro j haj τ hτ
    have hwj : w₁ (tSeq j) = w₂ (tSeq j) := by rw [(h1.2.2 j).2.1, (h2.2.2 j).2.1, haj]
    have hzj : z (tSeq j) = 0 := by
      ext p; cases p with
      | inl i => simp [z, haj]
      | inr m => fin_cases m; simp [z, hwj]
    have hsub : Set.Icc (tSeq j) τ ⊆ Set.Ico (tSeq j) (tSeq (j + 1)) :=
      fun s hs ↦ ⟨hs.1, hs.2.trans_lt hτ.2⟩
    have hz_cont : ContinuousOn z (Set.Icc (tSeq j) τ) := by
      refine continuousOn_pi.mpr fun p ↦ ?_
      cases p with
      | inl i =>
        exact (((continuous_apply i).comp_continuousOn
          (h1.2.1.sub h2.2.1)).mono fun s hs ↦ (htSeq.nonneg j).trans hs.1)
      | inr m =>
        fin_cases m
        exact ((h1.2.2 j).1.sub (h2.2.2 j).1).mono hsub
    have hz_deriv : ∀ s ∈ Set.Ioo (tSeq j) τ, HasDerivAt z (M *ᵥ z s) s := by
      intro s hs
      have hs' : s ∈ Set.Ioo (tSeq j) (tSeq (j + 1)) := ⟨hs.1, hs.2.trans_le hτ.2.le⟩
      refine hasDerivAt_pi.mpr fun p ↦ ?_
      cases p with
      | inl i =>
        have hd := (((h1.2.2 j).2.2 s hs').1 i).sub (((h2.2.2 j).2.2 s hs').1 i)
        refine hd.congr_deriv ?_
        simp only [M, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
          Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Matrix.cons_val_zero]
        have hdiag := sum_diag_add_mul q c i (L i 0) (fun x : Fin (N + 1) ↦ a₁ s x - a₂ s x)
        have hsub_sum : (∑ x : Fin (N + 1), outputCoeff c x * (a₁ s x - a₂ s x)) =
            (∑ x : Fin (N + 1), outputCoeff c x * a₁ s x) -
              ∑ x : Fin (N + 1), outputCoeff c x * a₂ s x := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ mul_sub _ _ _
        rw [hdiag, hsub_sum]; ring
      | inr m =>
        fin_cases m
        have hd := ((h1.2.2 j).2.2 s hs').2.sub ((h2.2.2 j).2.2 s hs').2
        refine hd.congr_deriv ?_
        simp only [M, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
          Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Matrix.cons_val_zero]
        have hsum_eq : (∑ x : Fin (N + 1), (ksEigenvalue q x + r) * outputCoeff c x *
            (a₁ s x - a₂ s x)) =
            (∑ x : Fin (N + 1), ksEigenvalue q x * outputCoeff c x * a₁ s x -
              ∑ x : Fin (N + 1), ksEigenvalue q x * outputCoeff c x * a₂ s x) +
            r * (∑ x : Fin (N + 1), outputCoeff c x * a₁ s x -
              ∑ x : Fin (N + 1), outputCoeff c x * a₂ s x) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hsum_eq]; ring
    have hzτ := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero hτ.1 hz_cont hz_deriv τ
      ⟨hτ.1, le_rfl⟩
    rw [hzj, Matrix.mulVec_zero] at hzτ
    refine ⟨?_, ?_⟩
    · ext i; exact sub_eq_zero.mp (congrFun hzτ (Sum.inl i))
    · exact sub_eq_zero.mp (congrFun hzτ (Sum.inr 0))
  have hstep : ∀ j : ℕ, a₁ (tSeq j) = a₂ (tSeq j) ∧
      (∀ t ∈ Set.Ico (tSeq j) (tSeq (j + 1)), a₁ t = a₂ t ∧ w₁ t = w₂ t) := by
    intro j
    induction j with
    | zero =>
      have ha0 : a₁ (tSeq 0) = a₂ (tSeq 0) := by
        rw [htSeq.zero_eq]; ext i; rw [h1.1 i, h2.1 i]
      exact ⟨ha0, hode_step 0 ha0⟩
    | succ k ih =>
      have hak : a₁ (tSeq (k + 1)) = a₂ (tSeq (k + 1)) := by
        have hcont1 : ContinuousOn a₁ (Set.Icc (tSeq k) (tSeq (k + 1))) :=
          h1.2.1.mono fun s hs ↦ (htSeq.nonneg k).trans hs.1
        have hcont2 : ContinuousOn a₂ (Set.Icc (tSeq k) (tSeq (k + 1))) :=
          h2.2.1.mono fun s hs ↦ (htSeq.nonneg k).trans hs.1
        have heq_ico : Set.EqOn a₁ a₂ (Set.Ico (tSeq k) (tSeq (k + 1))) :=
          fun s hs ↦ (ih.2 s hs).1
        exact heq_ico.of_subset_closure hcont1 hcont2 Set.Ico_subset_Icc_self
          (by rw [closure_Ico (htSeq.lt_succ k).ne]) ⟨(htSeq.lt_succ k).le, le_rfl⟩
      exact ⟨hak, hode_step (k + 1) hak⟩
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact ((hstep (sampleIndex tSeq t)).2 t (htSeq.mem_Ico_sampleIndex ht)).1
  · exact ((hstep (sampleIndex tSeq t)).2 t (htSeq.mem_Ico_sampleIndex ht)).2

/-- Reconstruction of the full PDE sampled-data observer solution from any solution `(aHat, w)`
of the finite-dimensional ODE observer when `G_N f = f` and `G_N û₀ = û₀`. -/
theorem sampledDataSolution_of_isFiniteDimObserverODESol {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ} {u₀ uHat₀ : H4Unit}
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    {f : ℝ → L2Unit} (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) {ξ : ℝ → ℝ}
    {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    (hGf : ∀ t : ℝ, 0 ≤ t → modalProj N (f t) = f t)
    (hGuHat₀ : modalProj N (valL2 uHat₀) = valL2 uHat₀)
    {u : ℝ → L2Unit} (hu : IsGlobalEvolutionSol (ksPlantOp q) f (valL2 u₀) u)
    {aHat : ℝ → Fin (N + 1) → ℝ} {w : ℝ → ℝ}
    (hode : IsFiniteDimObserverODESol q c N L r uHat₀ f ξ tSeq u aHat w) :
    IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u
      (fun t ↦ ∑ i : Fin (N + 1), aHat t i • cosineBasis i) w := by
  obtain ⟨uS, uHatS, wS, hsolS, _⟩ :=
    exists_unique_sampledDataSolution q c N L r hu₀ huHat₀ hf ξ htSeq
  have hS := isSampledDataSolution_iff.mp hsolS
  obtain ⟨SB, hgenSB⟩ := exists_ksPlantSemigroup q
  have hu_eq : Set.EqOn u uS (Set.Ici 0) :=
    hu.unique hgenSB.symm (hsolS.isGlobalEvolutionSol_plant htSeq)
  obtain ⟨huHatS_sum, hodeS⟩ :=
    sampledDataSolution_finiteDim_reduction htSeq hGf hGuHat₀ hsolS
  have hodeS_iff := isFiniteDimObserverODESol_iff.mp hodeS
  have hodeS_u : IsFiniteDimObserverODESol q c N L r uHat₀ f ξ tSeq u
      (fun t i ↦ ⟪cosineBasis i, uHatS t⟫_ℝ) wS := by
    refine isFiniteDimObserverODESol_iff.mpr ⟨hodeS_iff.1, hodeS_iff.2.1, fun j ↦ ?_⟩
    obtain ⟨hwS_cont, hwS_reset, hwS_deriv⟩ := hodeS_iff.2.2 j
    refine ⟨hwS_cont, ?_, hwS_deriv⟩
    rw [hwS_reset, plantOutput_def, plantOutput_def, hu_eq (htSeq.nonneg j)]
  obtain ⟨ha_eq, hw_eq⟩ := isFiniteDimObserverODESol_unique htSeq hode hodeS_u
  let uHat : ℝ → L2Unit := fun t ↦ ∑ i : Fin (N + 1), aHat t i • cosineBasis i
  change IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w
  have huHat_eq : Set.EqOn uHat uHatS (Set.Ici 0) := fun t ht ↦ by
    rw [huHatS_sum t ht]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [congrFun (ha_eq ht) i]
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Ici 0) :=
    hS.2.2.1.congr fun t ht ↦ hu_eq ht
  have huHat_cont : ContinuousOn uHat (Set.Ici 0) :=
    hS.2.2.2.1.congr fun t ht ↦ huHat_eq ht
  refine isSampledDataSolution_iff.mpr
    ⟨(isGlobalEvolutionSol_iff.mp hu).1, ?_, hu_c1, huHat_cont, fun t ht ↦ ?_, fun j ↦ ?_⟩
  · rw [huHat_eq le_rfl, hS.2.1]
  · rw [hu_eq ht, huHat_eq ht]
    exact hS.2.2.2.2.1 t ht
  · obtain ⟨v, hv, hvu, hvuHat, hvw⟩ := hS.2.2.2.2.2 j
    have hinit : mkHBar (u (tSeq j)) (uHat (tSeq j)) (predictorReset c N ξ u uHat (tSeq j)) =
        mkHBar (uS (tSeq j)) (uHatS (tSeq j)) (predictorReset c N ξ uS uHatS (tSeq j)) := by
      have hj0 := htSeq.nonneg j
      rw [predictorReset_def, predictorReset_def, plantOutput_def, plantOutput_def,
        hu_eq hj0, huHat_eq hj0]
    refine ⟨v, hinit ▸ hv, ?_, ?_, ?_⟩
    · exact fun t ht ↦ (hvu ht).trans (hu_eq ((htSeq.nonneg j).trans ht.1)).symm
    · exact fun t ht ↦ (hvuHat ht).trans (huHat_eq ((htSeq.nonneg j).trans ht.1)).symm
    · exact fun t ht ↦ (hvw ht).trans (hw_eq ((htSeq.nonneg j).trans ht.1)).symm

end FiniteDimObserverODE

end Papers.arxiv_2212_01752

end
