module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11184.DGSEMAccuracy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Semi-Discrete DGSEM Theorem 3.1 (i)–(iii) and Remark 3.1

Formalization of Theorem 3.1 parts (i)–(iii) (`thm: HO accuracy and entropy inequality`) and
Remark 3.1 (`rk:vol_fluct`) of Abgrall, Rai, Renac (`arXiv:2203.11184`):
- High-order `O(h^P)` accuracy of the 2D curvilinear conservative-plus-nonconservative DGSEM
  operators and semi-discrete PDE truncation error (`thm_dgsem_high_order_accuracy`,
  `thm_dgsem_high_order_accuracy_pde`).
- Free-stream preservation (`thm_dgsem_freestream_preservation`).
- Cell-averaged semi-discrete scheme (`thm_dgsem_cell_averaged_scheme`,
  `thm_dgsem_cell_averaged_scheme_hasDerivAt`, eq. (36)).
- Volpert-path skew-symmetric splitting family (`volpertSplitMinus`, `volpertSplitPlus`,
  `volpertSplit_structural`, Remark 3.1, `rk:vol_fluct`).
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open NumericalAnalysis.SummationByParts

/-- Theorem 3.1 (i) (`thm: HO accuracy and entropy inequality`, `main.tex:565–580, 614`):
High-order `O(h^P)` accuracy of the 2D curvilinear conservative-plus-nonconservative DGSEM
volume and spatial operators for `1 ≤ P`, GLL SBP quadrature (`isFSBPOperator_gll_phys`,
`isNormBoundedFamily_gll`, `hasDesignOrder_gll`), consistent volume/boundary fluctuations
(`ConsistentFluctuations`), structural matrix decomposition (`StructuralMatrixCondition`),
discrete metric identities eq. (24), and smooth solutions `u` on a curved element family
`xMap n`. -/
theorem thm_dgsem_high_order_accuracy
    {ι : Type*} {l : Filter ι} {P : ℕ} (hP : 1 ≤ P)
    {U_phys K_phys : Set (Fin 2 → ℝ)}
    (hUOpen : IsOpen U_phys) (hKCompact : IsCompact K_phys) (hKSub : K_phys ⊆ U_phys)
    {Ω W_open : Set (Fin 6 → ℝ)}
    (hWOpen : IsOpen W_open) (hWSub : W_open ⊆ Ω)
    (hWNz : ∀ v ∈ W_open, density v ≠ 0 ∧ gammaParam v ≠ 0)
    {h : ι → ℝ} (xMap : ι → (ℝ × ℝ) → Fin 2 → ℝ)
    (w : ι → Fin (P + 1) → ℝ)
    (jac : ι → Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : ι → Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ)
    (JEdge : ι → QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : ι → QuadEdge → Fin (P + 1) → Fin 2 → ℝ)
    (hVol dVolMinus dVolPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ)
    (hBnd dBndMinus dBndPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ)
    (cMinus cPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ)
    {u : (Fin 2 → ℝ) → Fin 6 → ℝ}
    (huCD : ContDiffOn ℝ (P + 1) u U_phys)
    (huMem : ∀ x ∈ U_phys, u x ∈ W_open)
    (hfVolCD : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hVol p.1 p.2.1 p.2.2)
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hcMinusCD : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cMinus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ))
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hcPlusCD : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cPlus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ))
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hhVolHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      hVol uL uR (a • n) = a • hVol uL uR n)
    (hcMinusHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      cMinus uL uR (a • n) = a • cMinus uL uR n)
    (hcPlusHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      cPlus uL uR (a • n) = a • cPlus uL uR n)
    (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hConsBnd : ConsistentFluctuations Ω hBnd dBndMinus dBndPlus)
    (hStruct : StructuralMatrixCondition Ω dVolMinus dVolPlus cMinus cPlus)
    (hxCD : ∀ᶠ n in l, ContDiff ℝ (P + 2) (xMap n))
    (hxGeom : ∃ C_x ≥ 0, ∃ c_J > 0, ∀ᶠ n in l,
      0 < h n ∧
      (∀ i : Fin (P + 1), w n i ≠ 0) ∧
      (∀ ξη ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        xMap n ξη ∈ K_phys ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ P + 2 →
          ‖iteratedFDeriv ℝ r (xMap n) ξη‖ ≤ C_x * |h n| ^ r)) ∧
      (∀ i j : Fin (P + 1),
        jac n i j = jacDet (xMap n) (gllRefNodes P i, gllRefNodes P j) ∧
        c_J * |h n| ^ 2 ≤ |jac n i j| ∧
        metricXi n i j = covMetricXi (xMap n) (gllRefNodes P i, gllRefNodes P j) ∧
        metricEta n i j = covMetricEta (xMap n) (gllRefNodes P i, gllRefNodes P j)) ∧
      (∀ i j : Fin (P + 1),
        ∑ k : Fin (P + 1),
          (gllDiffMatrix P i k • metricXi n k j +
            gllDiffMatrix P j k • metricEta n i k) = 0)) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i j : Fin (P + 1)) (c : Fin 6),
      let x_ij := xMap n (gllRefNodes P i, gllRefNodes P j)
      let U_n : Fin (P + 1) → Fin (P + 1) → Fin 6 → ℝ :=
        fun a b => u (xMap n (gllRefNodes P a, gllRefNodes P b))
      let uPlus_n : QuadEdge → Fin (P + 1) → Fin 6 → ℝ := fun e k => edgeState P U_n e k
      |(jac n i j)⁻¹ *
          dgsemVolumeFluctSum hVol dVolMinus dVolPlus U_n
            (normalAvgXi (metricXi n)) (normalAvgEta (metricEta n)) i j c -
          (physDivFlux u x_ij c + nonconsGrad u x_ij c)| ≤ C * |h n| ^ P ∧
      |(w n i * w n j * jac n i j)⁻¹ *
          dgsemSpatialResidual (w n) hVol dVolMinus dVolPlus hBnd dBndMinus
            (metricXi n) (metricEta n) (JEdge n) (nEdge n) U_n uPlus_n i j c -
          (physDivFlux u x_ij c + nonconsGrad u x_ij c)| ≤ C * |h n| ^ P :=
  dgsem_curvilinear_high_order_accuracy hP hUOpen hKCompact hKSub hWOpen hWSub hWNz xMap w jac
    metricXi metricEta JEdge nEdge hVol dVolMinus dVolPlus hBnd dBndMinus dBndPlus cMinus cPlus
    huCD huMem hfVolCD hcMinusCD hcPlusCD hhVolHom hcMinusHom hcPlusHom hConsVol hConsBnd
    hStruct hxCD hxGeom

/-- Theorem 3.1 (i) PDE form (`thm: HO accuracy and entropy inequality`, `main.tex:565–580,
614`): Semi-discrete PDE truncation error `O(h^P)` for smooth solutions `u(t, x)` satisfying
`∂_t u(t₀, x) + ∇ · f(u(t₀, x)) + c(u(t₀, x)) ∇u(t₀, x) = 0` on `K_phys`. -/
theorem thm_dgsem_high_order_accuracy_pde
    {ι : Type*} {l : Filter ι} {P : ℕ} (hP : 1 ≤ P)
    {U_phys K_phys : Set (Fin 2 → ℝ)}
    (hUOpen : IsOpen U_phys) (hKCompact : IsCompact K_phys) (hKSub : K_phys ⊆ U_phys)
    {Ω W_open : Set (Fin 6 → ℝ)}
    (hWOpen : IsOpen W_open) (hWSub : W_open ⊆ Ω)
    (hWNz : ∀ v ∈ W_open, density v ≠ 0 ∧ gammaParam v ≠ 0)
    {h : ι → ℝ} (xMap : ι → (ℝ × ℝ) → Fin 2 → ℝ)
    (w : ι → Fin (P + 1) → ℝ)
    (jac : ι → Fin (P + 1) → Fin (P + 1) → ℝ)
    (metricXi metricEta : ι → Fin (P + 1) → Fin (P + 1) → Fin 2 → ℝ)
    (JEdge : ι → QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : ι → QuadEdge → Fin (P + 1) → Fin 2 → ℝ)
    (hVol dVolMinus dVolPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ)
    (hBnd dBndMinus dBndPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ)
    (cMinus cPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ)
    {u : ℝ → (Fin 2 → ℝ) → Fin 6 → ℝ} (t₀ : ℝ)
    (huCD : ContDiffOn ℝ (P + 1) (u t₀) U_phys)
    (huMem : ∀ x ∈ U_phys, u t₀ x ∈ W_open)
    (hfVolCD : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hVol p.1 p.2.1 p.2.2)
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hcMinusCD : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cMinus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ))
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hcPlusCD : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cPlus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ))
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hhVolHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      hVol uL uR (a • n) = a • hVol uL uR n)
    (hcMinusHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      cMinus uL uR (a • n) = a • cMinus uL uR n)
    (hcPlusHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      cPlus uL uR (a • n) = a • cPlus uL uR n)
    (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hConsBnd : ConsistentFluctuations Ω hBnd dBndMinus dBndPlus)
    (hStruct : StructuralMatrixCondition Ω dVolMinus dVolPlus cMinus cPlus)
    (hxCD : ∀ᶠ n in l, ContDiff ℝ (P + 2) (xMap n))
    (hxGeom : ∃ C_x ≥ 0, ∃ c_J > 0, ∀ᶠ n in l,
      0 < h n ∧
      (∀ i : Fin (P + 1), w n i ≠ 0) ∧
      (∀ ξη ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        xMap n ξη ∈ K_phys ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ P + 2 →
          ‖iteratedFDeriv ℝ r (xMap n) ξη‖ ≤ C_x * |h n| ^ r)) ∧
      (∀ i j : Fin (P + 1),
        jac n i j = jacDet (xMap n) (gllRefNodes P i, gllRefNodes P j) ∧
        c_J * |h n| ^ 2 ≤ |jac n i j| ∧
        metricXi n i j = covMetricXi (xMap n) (gllRefNodes P i, gllRefNodes P j) ∧
        metricEta n i j = covMetricEta (xMap n) (gllRefNodes P i, gllRefNodes P j)) ∧
      (∀ i j : Fin (P + 1),
        ∑ k : Fin (P + 1),
          (gllDiffMatrix P i k • metricXi n k j +
            gllDiffMatrix P j k • metricEta n i k) = 0))
    (hPDE : ∀ x ∈ K_phys, ∀ c : Fin 6,
      deriv (fun t => u t x c) t₀ + physDivFlux (u t₀) x c + nonconsGrad (u t₀) x c = 0) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ (i j : Fin (P + 1)) (c : Fin 6),
      let x_ij := xMap n (gllRefNodes P i, gllRefNodes P j)
      let U_n : Fin (P + 1) → Fin (P + 1) → Fin 6 → ℝ :=
        fun a b => u t₀ (xMap n (gllRefNodes P a, gllRefNodes P b))
      let uPlus_n : QuadEdge → Fin (P + 1) → Fin 6 → ℝ := fun e k => edgeState P U_n e k
      |deriv (fun t => u t x_ij c) t₀ +
        (w n i * w n j * jac n i j)⁻¹ *
          dgsemSpatialResidual (w n) hVol dVolMinus dVolPlus hBnd dBndMinus
            (metricXi n) (metricEta n) (JEdge n) (nEdge n) U_n uPlus_n i j c| ≤
        C * |h n| ^ P :=
  dgsem_curvilinear_pde_truncation_error hP hUOpen hKCompact hKSub hWOpen hWSub hWNz xMap w jac
    metricXi metricEta JEdge nEdge hVol dVolMinus dVolPlus hBnd dBndMinus dBndPlus cMinus cPlus
    t₀ huCD huMem hfVolCD hcMinusCD hcPlusCD hhVolHom hcMinusHom hcPlusHom hConsVol hConsBnd
    hStruct hxCD hxGeom hPDE

/-- Theorem 3.1 (ii): Free-stream preservation (`thm: HO accuracy and entropy inequality`, (ii)).
For any uniform state `u₀ ∈ Ω`, consistent volume and interface fluctuations, and discrete
metric identities eq. (24), the spatial residual vanishes identically so `d/dt U^{ij}_κ = 0`. -/
theorem thm_dgsem_freestream_preservation {P d : ℕ}
    (w : Fin (P + 1) → ℝ)
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (hBnd dBndMinus dBndPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (hMet20 : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    {Ω : Set (Fin (d + 4) → ℝ)}
    (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hConsBnd : ConsistentFluctuations Ω hBnd dBndMinus dBndPlus)
    {u₀ : Fin (d + 4) → ℝ} (hu₀ : u₀ ∈ Ω) (i j : Fin (P + 1)) :
    dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
      metricXi metricEta JEdge nEdge (fun _ _ => u₀) (fun _ _ => u₀) i j = 0 := by
  rw [dgsemSpatialResidual_def]
  have hBndZero :
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (phiEdge P e i j k * w k * JEdge e k) •
          fluctMinus hBnd dBndMinus u₀ u₀ (nEdge e k) = 0 := by
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun k _ => ?_
    rcases hConsBnd u₀ hu₀ (nEdge e k) with ⟨hh, hdM, _⟩
    have hfl : fluctMinus hBnd dBndMinus u₀ u₀ (nEdge e k) = 0 := by
      rw [fluctMinus_def, hh, hdM, sub_self, add_zero]
    rw [hfl, smul_zero]
  have hVolZero :
      dgsemVolumeFluctSum hVol dVolMinus dVolPlus (fun _ _ => u₀)
        (normalAvgXi metricXi) (normalAvgEta metricEta) i j = 0 := by
    rw [dgsemVolumeFluctSum_eq_reduced hVol dVolMinus dVolPlus (fun _ _ => u₀)
        (normalAvgXi metricXi) (normalAvgEta metricEta)
        (eq_metId4nor metricXi metricEta hMet20) i j,
      dgsemVolumeFluctSumRed_def]
    have hTilde : ∀ n : Fin d → ℝ,
        fluctTildeRed hVol dVolMinus dVolPlus u₀ u₀ n = (2 : ℝ) • physFluxDot u₀ n := by
      intro n
      rcases hConsVol u₀ hu₀ n with ⟨hh, hdM, hdP⟩
      rw [fluctTildeRed_def, hh, hdM, hdP]
      simp only [add_zero, sub_zero, two_smul]
    have hMet33 := eq_metId4nor metricXi metricEta hMet20 i j
    have hLin : ∀ (c : Fin (d + 4)) (n : Fin d → ℝ),
        physFluxDot u₀ n c = ∑ dir : Fin d, n dir * physFlux dir u₀ c := by
      intro c n
      rw [physFluxDot_def]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ext c
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    have hTerm : ∀ k : Fin (P + 1),
        (gllDiffMatrix P i k * fluctTildeRed hVol dVolMinus dVolPlus u₀ u₀
            (normalAvgXi metricXi i k j) c +
          gllDiffMatrix P j k * fluctTildeRed hVol dVolMinus dVolPlus u₀ u₀
            (normalAvgEta metricEta i j k) c) =
          ∑ dir : Fin d, (2 : ℝ) * physFlux dir u₀ c *
            (gllDiffMatrix P i k * normalAvgXi metricXi i k j dir +
              gllDiffMatrix P j k * normalAvgEta metricEta i j k dir) := by
      intro k
      rw [hTilde, hTilde, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hLin, hLin]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun dir _ => ?_
      ring
    simp_rw [hTerm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun dir _ => ?_
    rw [← Finset.mul_sum]
    have hDir := congr_fun hMet33 dir
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hDir
    rw [hDir, mul_zero]
  rw [hVolZero, smul_zero, hBndZero, add_zero]

private lemma sbp_sum_pair_xi {P : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (G : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → E) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        ((w i * w j * gllDiffMatrix P i k) • G i k j +
         (w k * w j * gllDiffMatrix P k i) • G i k j) =
      ∑ j : Fin (P + 1), w j • (G (Fin.last P) (Fin.last P) j - G 0 0 j) := by
  have h1 :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          ((w i * w j * gllDiffMatrix P i k) • G i k j +
           (w k * w j * gllDiffMatrix P k i) • G i k j)) =
        ∑ j : Fin (P + 1), ∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          (w j * ((if i = Fin.last P ∧ k = Fin.last P then 1 else 0) -
            (if i = 0 ∧ k = 0 then 1 else 0))) • G i k j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hMul : w i * w j * gllDiffMatrix P i k + w k * w j * gllDiffMatrix P k i =
        w j * (w i * gllDiffMatrix P i k + w k * gllDiffMatrix P k i) := by ring
    rw [← add_smul, hMul, hSBP i k]
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hSplit :
      (∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
        (w j * ((if i = Fin.last P ∧ k = Fin.last P then 1 else 0) -
          (if i = 0 ∧ k = 0 then 1 else 0))) • G i k j) =
        (∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          (if i = Fin.last P ∧ k = Fin.last P then w j • G i k j else 0)) -
        (∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          (if i = 0 ∧ k = 0 then w j • G i k j else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hP_ik h0_ik
    · exfalso
      have h0P : (0 : Fin (P + 1)) = Fin.last P := h0_ik.1.symm.trans hP_ik.1
      have hv := congrArg Fin.val h0P
      simp at hv
      omega
    · simp
    · simp
    · simp
  rw [hSplit, smul_sub]
  congr 1
  · rw [Finset.sum_eq_single (Fin.last P)]
    · rw [Finset.sum_eq_single (Fin.last P)]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hm
        exact absurd (Finset.mem_univ (Fin.last P)) hm
    · intro i _ hi
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hi]
    · intro hm
      exact absurd (Finset.mem_univ (Fin.last P)) hm
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hm
        exact absurd (Finset.mem_univ (0 : Fin (P + 1))) hm
    · intro i _ hi
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hi]
    · intro hm
      exact absurd (Finset.mem_univ (0 : Fin (P + 1))) hm

private lemma sbp_sum_pair_eta {P : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (G : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → E) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        ((w i * w j * gllDiffMatrix P j k) • G i j k +
         (w i * w k * gllDiffMatrix P k j) • G i j k) =
      ∑ i : Fin (P + 1), w i • (G i (Fin.last P) (Fin.last P) - G i 0 0) := by
  have h1 :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          ((w i * w j * gllDiffMatrix P j k) • G i j k +
           (w i * w k * gllDiffMatrix P k j) • G i j k)) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * ((if j = Fin.last P ∧ k = Fin.last P then 1 else 0) -
            (if j = 0 ∧ k = 0 then 1 else 0))) • G i j k := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hMul : w i * w j * gllDiffMatrix P j k + w i * w k * gllDiffMatrix P k j =
        w i * (w j * gllDiffMatrix P j k + w k * gllDiffMatrix P k j) := by ring
    rw [← add_smul, hMul, hSBP j k]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hSplit :
      (∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * ((if j = Fin.last P ∧ k = Fin.last P then 1 else 0) -
          (if j = 0 ∧ k = 0 then 1 else 0))) • G i j k) =
        (∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (if j = Fin.last P ∧ k = Fin.last P then w i • G i j k else 0)) -
        (∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (if j = 0 ∧ k = 0 then w i • G i j k else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hP_jk h0_jk
    · exfalso
      have h0P : (0 : Fin (P + 1)) = Fin.last P := h0_jk.1.symm.trans hP_jk.1
      have hv := congrArg Fin.val h0P
      simp at hv
      omega
    · simp
    · simp
    · simp
  rw [hSplit, smul_sub]
  congr 1
  · rw [Finset.sum_eq_single (Fin.last P)]
    · rw [Finset.sum_eq_single (Fin.last P)]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hm
        exact absurd (Finset.mem_univ (Fin.last P)) hm
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hj]
    · intro hm
      exact absurd (Finset.mem_univ (Fin.last P)) hm
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hm
        exact absurd (Finset.mem_univ (0 : Fin (P + 1))) hm
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hj]
    · intro hm
      exact absurd (Finset.mem_univ (0 : Fin (P + 1))) hm

private lemma sum_triple_swap_ik {P : ℕ} {E : Type*} [AddCommMonoid E]
    {f g : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → E}
    (hfg : ∀ i j k, f i j k = g k j i) :
    (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1), f i j k) =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1), g i j k := by
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => hfg i j k

private lemma cellAverage_xi_sbp_sum {P d : ℕ}
    (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (F : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (nXi : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (hnXi : ∀ i k j, nXi k i j = nXi i k j) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P i k) • (F i j (nXi i k j) + F k j (nXi i k j)) =
      ∑ j : Fin (P + 1), w j • (F (Fin.last P) j (nXi (Fin.last P) (Fin.last P) j) -
        F 0 j (nXi 0 0 j)) := by
  have hSwap :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) • F k j (nXi i k j)) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w k * w j * gllDiffMatrix P k i) • F i j (nXi i k j) :=
    sum_triple_swap_ik fun i j k => by rw [hnXi k i j]
  simp_rw [smul_add, Finset.sum_add_distrib]
  rw [hSwap, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  exact sbp_sum_pair_xi hP w hSBP (fun i k j => F i j (nXi i k j))

private lemma cellAverage_eta_sbp_sum {P d : ℕ}
    (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (F : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (nEta : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (hnEta : ∀ i j k, nEta i k j = nEta i j k) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P j k) • (F i j (nEta i j k) + F i k (nEta i j k)) =
      ∑ i : Fin (P + 1), w i • (F i (Fin.last P) (nEta i (Fin.last P) (Fin.last P)) -
        F i 0 (nEta i 0 0)) := by
  have hSwap :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) • F i k (nEta i j k)) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w k * gllDiffMatrix P k j) • F i j (nEta i j k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hnEta i k j]
  simp_rw [smul_add, Finset.sum_add_distrib]
  rw [hSwap, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  exact sbp_sum_pair_eta hP w hSBP (fun i j k => F i j (nEta i j k))

private lemma xi_noncons_sum_eq {P d : ℕ}
    (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) →
        Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (nXi : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (hnXi : ∀ i k j, nXi k i j = nXi i k j)
    (hSymC : ∀ uMinus uPlus : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
      (cPlus uMinus uPlus n + cMinus uMinus uPlus n) +
        (cPlus uPlus uMinus n + cMinus uPlus uMinus n) =
          nonconsMatrix uMinus n + nonconsMatrix uPlus n)
    (hDiagC : ∀ i j : Fin (P + 1), ∀ n : Fin d → ℝ,
      cPlus (U i j) (U i j) n + cMinus (U i j) (U i j) n = nonconsMatrix (U i j) n) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P i k) •
          ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
            (U k j - U i j)) =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P i k) •
          (nonconsMatrix (U i j) (nXi i k j) *ᵥ U k j -
           nonconsMatrix (U i j) (nXi i k j) *ᵥ U i j) := by
  have hSBPDiag := sbp_sum_pair_xi hP w hSBP
    (fun i k j => nonconsMatrix (U i j) (nXi i k j) *ᵥ U i j)
  have hSwapDiag :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w k * w j * gllDiffMatrix P k i) •
            (nonconsMatrix (U i j) (nXi i k j) *ᵥ U i j)) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            (nonconsMatrix (U k j) (nXi i k j) *ᵥ U k j) :=
    sum_triple_swap_ik fun i j k => by rw [hnXi k i j]
  have hSwapC :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
              U i j)) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w k * w j * gllDiffMatrix P k i) •
            ((cPlus (U i j) (U k j) (nXi i k j) + cMinus (U k j) (U i j) (nXi i k j)) *ᵥ
              U k j) :=
    sum_triple_swap_ik fun i j k => by rw [hnXi k i j]
  have hZero :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            (nonconsMatrix (U i j) (nXi i k j) *ᵥ U i j)) +
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            (nonconsMatrix (U k j) (nXi i k j) *ᵥ U k j)) =
        ∑ j : Fin (P + 1), w j •
          (nonconsMatrix (U (Fin.last P) j) (nXi (Fin.last P) (Fin.last P) j) *ᵥ
              U (Fin.last P) j -
           nonconsMatrix (U 0 j) (nXi 0 0 j) *ᵥ U 0 j) := by
    rw [← hSwapDiag]
    simp_rw [← Finset.sum_add_distrib]
    exact hSBPDiag
  have hSBP_G := sbp_sum_pair_xi hP w hSBP
    (fun i k j => (cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
      U i j)
  have hBnd_G :
      (∑ j : Fin (P + 1), w j •
        (((cPlus (U (Fin.last P) j) (U (Fin.last P) j) (nXi (Fin.last P) (Fin.last P) j) +
           cMinus (U (Fin.last P) j) (U (Fin.last P) j) (nXi (Fin.last P) (Fin.last P) j)) *ᵥ
            U (Fin.last P) j) -
         ((cPlus (U 0 j) (U 0 j) (nXi 0 0 j) +
           cMinus (U 0 j) (U 0 j) (nXi 0 0 j)) *ᵥ U 0 j))) =
        ∑ j : Fin (P + 1), w j •
          (nonconsMatrix (U (Fin.last P) j) (nXi (Fin.last P) (Fin.last P) j) *ᵥ
              U (Fin.last P) j -
           nonconsMatrix (U 0 j) (nXi 0 0 j) *ᵥ U 0 j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hDiagC (Fin.last P) j, hDiagC 0 j]
  have hSwapG2 :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w k * w j * gllDiffMatrix P k i) •
            ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
              U i j)) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            ((cPlus (U i j) (U k j) (nXi i k j) + cMinus (U k j) (U i j) (nXi i k j)) *ᵥ
              U k j) :=
    sum_triple_swap_ik fun i j k => by rw [hnXi k i j]
  -- From hSBP_G + hBnd_G + hSwapG2:
  -- sum (w_i w_j D_{ik}) (C_{ij,kj} U_ij) = Bnd - sum (w_i w_j D_{ik}) (C_{kj,ij} U_kj)
  -- From hZero:
  -- Bnd = sum (w_i w_j D_{ik}) (c_ij U_ij) + sum (w_i w_j D_{ik}) (c_kj U_kj)
  -- Substitute both into LHS = sum (w_i w_j D_{ik}) (C_{ij,kj} U_kj - C_{ij,kj} U_ij):
  -- LHS = sum (w_i w_j D_{ik}) ((C_{ij,kj} + C_{kj,ij}) U_kj - c_kj U_kj - c_ij U_ij)
  --     = sum (w_i w_j D_{ik}) ((c_ij + c_kj) U_kj - c_kj U_kj - c_ij U_ij)
  --     = sum (w_i w_j D_{ik}) (c_ij U_kj - c_ij U_ij) = RHS!
  have hKey :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
              U i j)) =
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            (nonconsMatrix (U i j) (nXi i k j) *ᵥ U i j)) +
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            (nonconsMatrix (U k j) (nXi i k j) *ᵥ U k j)) -
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            ((cPlus (U i j) (U k j) (nXi i k j) + cMinus (U k j) (U i j) (nXi i k j)) *ᵥ
              U k j)) := by
    have hSumG :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P i k) •
              ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
                U i j)) +
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P i k) •
              ((cPlus (U i j) (U k j) (nXi i k j) + cMinus (U k j) (U i j) (nXi i k j)) *ᵥ
                U k j)) =
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P i k) •
              (nonconsMatrix (U i j) (nXi i k j) *ᵥ U i j)) +
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P i k) •
              (nonconsMatrix (U k j) (nXi i k j) *ᵥ U k j)) := by
      rw [← hSwapG2]
      have hL :
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              (w i * w j * gllDiffMatrix P i k) •
                ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
                  U i j)) +
            (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              (w k * w j * gllDiffMatrix P k i) •
                ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
                  U i j)) =
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              ((w i * w j * gllDiffMatrix P i k) •
                ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
                  U i j) +
               (w k * w j * gllDiffMatrix P k i) •
                ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
                  U i j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
      rw [hL, hSBP_G, hBnd_G, ← hZero]
    exact eq_sub_of_add_eq hSumG
  calc
    (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P i k) •
          ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
            (U k j - U i j)))
      = (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
              U k j)) -
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) *ᵥ
              U i j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mulVec_sub, smul_sub]
    _ = ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            (nonconsMatrix (U i j) (nXi i k j) *ᵥ U k j -
             nonconsMatrix (U i j) (nXi i k j) *ᵥ U i j) := by
          rw [hKey]
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hC := hSymC (U i j) (U k j) (nXi i k j)
          have hC_apply :
              ((cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) +
               (cPlus (U i j) (U k j) (nXi i k j) + cMinus (U k j) (U i j) (nXi i k j))) *ᵥ U k j =
                (nonconsMatrix (U i j) (nXi i k j) +
                  nonconsMatrix (U k j) (nXi i k j)) *ᵥ U k j := by
            have hC' :
                (cPlus (U k j) (U i j) (nXi i k j) + cMinus (U i j) (U k j) (nXi i k j)) +
                (cPlus (U i j) (U k j) (nXi i k j) + cMinus (U k j) (U i j) (nXi i k j)) =
                  nonconsMatrix (U i j) (nXi i k j) + nonconsMatrix (U k j) (nXi i k j) := by
              rw [← hC]
              abel
            rw [hC']
          simp_rw [Matrix.add_mulVec] at hC_apply
          rw [← smul_add, ← smul_sub, ← smul_sub]
          congr 1
          rw [← sub_eq_iff_eq_add'] at hC_apply
          rw [← hC_apply]
          simp only [Matrix.add_mulVec]
          abel_nf

private lemma eta_noncons_sum_eq {P d : ℕ}
    (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) →
        Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (nEta : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (hnEta : ∀ i j k, nEta i k j = nEta i j k)
    (hSymC : ∀ uMinus uPlus : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
      (cPlus uMinus uPlus n + cMinus uMinus uPlus n) +
        (cPlus uPlus uMinus n + cMinus uPlus uMinus n) =
          nonconsMatrix uMinus n + nonconsMatrix uPlus n)
    (hDiagC : ∀ i j : Fin (P + 1), ∀ n : Fin d → ℝ,
      cPlus (U i j) (U i j) n + cMinus (U i j) (U i j) n = nonconsMatrix (U i j) n) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P j k) •
          ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
            (U i k - U i j)) =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P j k) •
          (nonconsMatrix (U i j) (nEta i j k) *ᵥ U i k -
           nonconsMatrix (U i j) (nEta i j k) *ᵥ U i j) := by
  have hSBPDiag := sbp_sum_pair_eta hP w hSBP
    (fun i j k => nonconsMatrix (U i j) (nEta i j k) *ᵥ U i j)
  have hSwapDiag :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w k * gllDiffMatrix P k j) •
            (nonconsMatrix (U i j) (nEta i j k) *ᵥ U i j)) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            (nonconsMatrix (U i k) (nEta i j k) *ᵥ U i k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hnEta i k j]
  have hZero :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            (nonconsMatrix (U i j) (nEta i j k) *ᵥ U i j)) +
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            (nonconsMatrix (U i k) (nEta i j k) *ᵥ U i k)) =
        ∑ i : Fin (P + 1), w i •
          (nonconsMatrix (U i (Fin.last P)) (nEta i (Fin.last P) (Fin.last P)) *ᵥ
              U i (Fin.last P) -
           nonconsMatrix (U i 0) (nEta i 0 0) *ᵥ U i 0) := by
    rw [← hSBPDiag, ← hSwapDiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
  have hSBP_G := sbp_sum_pair_eta hP w hSBP
    (fun i j k => (cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
      U i j)
  have hBnd_G :
      (∑ i : Fin (P + 1), w i •
        (((cPlus (U i (Fin.last P)) (U i (Fin.last P)) (nEta i (Fin.last P) (Fin.last P)) +
           cMinus (U i (Fin.last P)) (U i (Fin.last P)) (nEta i (Fin.last P) (Fin.last P))) *ᵥ
            U i (Fin.last P)) -
         ((cPlus (U i 0) (U i 0) (nEta i 0 0) +
           cMinus (U i 0) (U i 0) (nEta i 0 0)) *ᵥ U i 0))) =
        ∑ i : Fin (P + 1), w i •
          (nonconsMatrix (U i (Fin.last P)) (nEta i (Fin.last P) (Fin.last P)) *ᵥ
              U i (Fin.last P) -
           nonconsMatrix (U i 0) (nEta i 0 0) *ᵥ U i 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hDiagC i (Fin.last P), hDiagC i 0]
  have hSwapG2 :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w k * gllDiffMatrix P k j) •
            ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
              U i j)) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            ((cPlus (U i j) (U i k) (nEta i j k) + cMinus (U i k) (U i j) (nEta i j k)) *ᵥ
              U i k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hnEta i k j]
  have hKey :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
              U i j)) =
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            (nonconsMatrix (U i j) (nEta i j k) *ᵥ U i j)) +
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            (nonconsMatrix (U i k) (nEta i j k) *ᵥ U i k)) -
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            ((cPlus (U i j) (U i k) (nEta i j k) + cMinus (U i k) (U i j) (nEta i j k)) *ᵥ
              U i k)) := by
    have hSumG :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P j k) •
              ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
                U i j)) +
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P j k) •
              ((cPlus (U i j) (U i k) (nEta i j k) + cMinus (U i k) (U i j) (nEta i j k)) *ᵥ
                U i k)) =
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P j k) •
              (nonconsMatrix (U i j) (nEta i j k) *ᵥ U i j)) +
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P j k) •
              (nonconsMatrix (U i k) (nEta i j k) *ᵥ U i k)) := by
      rw [← hSwapG2]
      have hL :
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              (w i * w j * gllDiffMatrix P j k) •
                ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
                  U i j)) +
            (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              (w i * w k * gllDiffMatrix P k j) •
                ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
                  U i j)) =
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              ((w i * w j * gllDiffMatrix P j k) •
                ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
                  U i j) +
               (w i * w k * gllDiffMatrix P k j) •
                ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
                  U i j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
      rw [hL, hSBP_G, hBnd_G, ← hZero]
    exact eq_sub_of_add_eq hSumG
  calc
    (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j * gllDiffMatrix P j k) •
          ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
            (U i k - U i j)))
      = (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
              U i k)) -
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) *ᵥ
              U i j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mulVec_sub, smul_sub]
    _ = ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            (nonconsMatrix (U i j) (nEta i j k) *ᵥ U i k -
             nonconsMatrix (U i j) (nEta i j k) *ᵥ U i j) := by
          rw [hKey]
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hC := hSymC (U i j) (U i k) (nEta i j k)
          have hC_apply :
              ((cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) +
               (cPlus (U i j) (U i k) (nEta i j k) +
                 cMinus (U i k) (U i j) (nEta i j k))) *ᵥ U i k =
                (nonconsMatrix (U i j) (nEta i j k) +
                  nonconsMatrix (U i k) (nEta i j k)) *ᵥ U i k := by
            have hC' :
                (cPlus (U i k) (U i j) (nEta i j k) + cMinus (U i j) (U i k) (nEta i j k)) +
                (cPlus (U i j) (U i k) (nEta i j k) + cMinus (U i k) (U i j) (nEta i j k)) =
                  nonconsMatrix (U i j) (nEta i j k) + nonconsMatrix (U i k) (nEta i j k) := by
              rw [← hC]
              abel
            rw [hC']
          simp_rw [Matrix.add_mulVec] at hC_apply
          rw [← smul_add, ← smul_sub, ← smul_sub]
          congr 1
          rw [← sub_eq_iff_eq_add'] at hC_apply
          rw [← hC_apply]
          simp only [Matrix.add_mulVec]
          abel_nf

/-- Theorem 3.1 (iii): Cell-averaged semi-discrete scheme (eq. (36), `eq:cell_averaged_DGSEM`),
proved for any quadrature weights `w` satisfying the SBP identity eq. (23) (e.g.
`gllRefWeights P` via `gllSBP`). -/
theorem thm_dgsem_cell_averaged_scheme {P d : ℕ} (hP : 1 ≤ P)
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hSBP : ∀ k l : Fin (P + 1),
      w k * gllDiffMatrix P k l + w l * gllDiffMatrix P l k =
        (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
          (if k = 0 ∧ l = 0 then 1 else 0))
    (hVolPos : elementVolume w jac ≠ 0)
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) →
        Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ)
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (hLink : EdgeMetricLink metricXi metricEta JEdge nEdge)
    (hMet20 : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    {Ω : Set (Fin (d + 4) → ℝ)}
    (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hStruct : StructuralMatrixCondition Ω dVolMinus dVolPlus cMinus cPlus)
    (U dU : ℝ → Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (uPlus : ℝ → QuadEdge → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (t : ℝ)
    (hSemi : dgsemSemiDiscrete w jac hVol dVolMinus dVolPlus hBnd dBndMinus
      metricXi metricEta JEdge nEdge U dU uPlus t)
    (hU : ∀ i j : Fin (P + 1), U t i j ∈ Ω) :
    elementVolume w jac • cellAverage w jac (dU t) +
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j) •
          (gllDiffMatrix P i k •
              (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t k j) +
           gllDiffMatrix P j k •
              (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i k)) +
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (w k * JEdge e k) •
          (hBnd (edgeState P (U t) e k) (uPlus t e k) (nEdge e k) +
            dBndMinus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k)) = 0 := by
  rcases hStruct with ⟨hFactor, hSymC, hDiagC⟩
  rcases hLink with ⟨hLinkXi, hLinkEta⟩
  rw [dgsemSemiDiscrete_def] at hSemi
  have hSumSemi :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        ((w i * w j * jac i j) • dU t i j +
          dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
            metricXi metricEta JEdge nEdge (U t) (uPlus t) i j)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hSemi i j
  simp_rw [Finset.sum_add_distrib, dgsemSpatialResidual_def, Finset.sum_add_distrib] at hSumSemi
  have hTime :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), (w i * w j * jac i j) • dU t i j) =
        elementVolume w jac • cellAverage w jac (dU t) :=
    (elementVolume_smul_cellAverage hVolPos (dU t)).symm
  have hBndTerm :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          (phiEdge P e i j k * w k * JEdge e k) •
            fluctMinus hBnd dBndMinus (U t i j) (uPlus t e k) (nEdge e k)) =
        (∑ e : QuadEdge, ∑ k : Fin (P + 1),
          (w k * JEdge e k) •
            (hBnd (edgeState P (U t) e k) (uPlus t e k) (nEdge e k) +
              dBndMinus (edgeState P (U t) e k) (uPlus t e k) (nEdge e k))) -
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          (w k * JEdge e k) • physFluxDot (edgeState P (U t) e k) (nEdge e k) := by
    have hEq :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
            (phiEdge P e i j k * w k * JEdge e k) •
              fluctMinus hBnd dBndMinus (U t i j) (uPlus t e k) (nEdge e k)) =
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
            phiEdge P e i j k •
              ((w k * JEdge e k) • fluctMinus hBnd dBndMinus (U t i j) (uPlus t e k) (nEdge e k))
                := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_assoc]
    rw [hEq, sum_phiEdge_nodal_smul (U t)
      (fun u e k => (w k * JEdge e k) • fluctMinus hBnd dBndMinus u (uPlus t e k) (nEdge e k)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fluctMinus_def, ← smul_sub]
    congr 1
    abel
  have hPhysDotNeg : ∀ u : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
      physFluxDot u (-n) = -physFluxDot u n := by
    intro u n
    rw [physFluxDot_def, physFluxDot_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun dir _ => ?_
    simp only [Pi.neg_apply, neg_smul]
  have hPhysDotSmul : ∀ (c : ℝ) (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ),
      physFluxDot u (c • n) = c • physFluxDot u n := by
    intro c u n
    rw [physFluxDot_def, physFluxDot_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun dir _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  have hTildeRedStruct : ∀ uMinus uPlus : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
      fluctTildeRed hVol dVolMinus dVolPlus uMinus uPlus n =
        (hVol uMinus uPlus n + hVol uPlus uMinus n) +
          (cPlus uPlus uMinus n + cMinus uMinus uPlus n) *ᵥ (uPlus - uMinus) := by
    intro uMinus uPlus n
    rw [fluctTildeRed_def, (hFactor uMinus uPlus n).1, (hFactor uPlus uMinus n).2]
    have hNegSub : uMinus - uPlus = -(uPlus - uMinus) := by abel
    rw [hNegSub, Matrix.mulVec_neg, sub_neg_eq_add, Matrix.add_mulVec, add_comm
      (cPlus uPlus uMinus n *ᵥ (uPlus - uMinus)) (cMinus uMinus uPlus n *ᵥ (uPlus - uMinus)),
      add_assoc]
  have hMetVanish :
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (w i * w j) •
          (gllDiffMatrix P i k •
              (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t i j) +
           gllDiffMatrix P j k •
              (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.smul_sum]
    have hMet33 := eq_metId4nor metricXi metricEta hMet20 i j
    have hInnerZero :
        ∑ k : Fin (P + 1),
          (gllDiffMatrix P i k •
              (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t i j) +
           gllDiffMatrix P j k •
              (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i j)) = 0 := by
      ext comp
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        nonconsMatrix_mulVec]
      have hTerm : ∀ k : Fin (P + 1),
          (gllDiffMatrix P i k *
              (mkState (0 : ℝ) (0 : Fin d → ℝ) 0
                ((velocity (U t i j) ⬝ᵥ normalAvgXi metricXi i k j) * gammaParam (U t i j))
                ((velocity (U t i j) ⬝ᵥ normalAvgXi metricXi i k j) * piParam (U t i j))) comp +
           gllDiffMatrix P j k *
              (mkState (0 : ℝ) (0 : Fin d → ℝ) 0
                ((velocity (U t i j) ⬝ᵥ normalAvgEta metricEta i j k) * gammaParam (U t i j))
                ((velocity (U t i j) ⬝ᵥ normalAvgEta metricEta i j k) * piParam (U t i j))) comp) =
            ∑ dir : Fin d, velocity (U t i j) dir *
              (gllDiffMatrix P i k * normalAvgXi metricXi i k j dir +
                gllDiffMatrix P j k * normalAvgEta metricEta i j k dir) *
              (if comp.1 = d + 2 then gammaParam (U t i j) else
                if comp.1 = d + 3 then piParam (U t i j) else 0) := by
        intro k
        let mXi := mkState (0 : ℝ) (fun _ : Fin d => 0) 0
          ((velocity (U t i j) ⬝ᵥ normalAvgXi metricXi i k j) * gammaParam (U t i j))
          ((velocity (U t i j) ⬝ᵥ normalAvgXi metricXi i k j) * piParam (U t i j))
        let mEta := mkState (0 : ℝ) (fun _ : Fin d => 0) 0
          ((velocity (U t i j) ⬝ᵥ normalAvgEta metricEta i j k) * gammaParam (U t i j))
          ((velocity (U t i j) ⬝ᵥ normalAvgEta metricEta i j k) * piParam (U t i j))
        change gllDiffMatrix P i k * mXi comp + gllDiffMatrix P j k * mEta comp = _
        revert comp
        refine forall_fin_add_four ?_ ?_ ?_ ?_ ?_
        · have h1 : mXi ⟨0, Nat.zero_lt_succ (d + 3)⟩ = 0 :=
            (density_def mXi).symm.trans (density_mkState _ _ _ _ _)
          have h2 : mEta ⟨0, Nat.zero_lt_succ (d + 3)⟩ = 0 :=
            (density_def mEta).symm.trans (density_mkState _ _ _ _ _)
          rw [h1, h2]
          simp only [mul_zero, add_zero,
            show ¬((0 : ℕ) = d + 2) by omega, ↓reduceIte, show ¬((0 : ℕ) = d + 3) by omega,
            Finset.sum_const_zero]
        · intro dir'
          have h1 : mXi ⟨dir'.1 + 1, by omega⟩ = 0 :=
            (momentum_def mXi dir').symm.trans (momentum_mkState _ _ _ _ _ dir')
          have h2 : mEta ⟨dir'.1 + 1, by omega⟩ = 0 :=
            (momentum_def mEta dir').symm.trans (momentum_mkState _ _ _ _ _ dir')
          rw [h1, h2]
          simp only [mul_zero, add_zero,
            show ¬(dir'.1 + 1 = d + 2) by omega, ↓reduceIte, show ¬(dir'.1 + 1 = d + 3) by omega,
            Finset.sum_const_zero]
        · have h1 : mXi ⟨d + 1, by omega⟩ = 0 :=
            (totalEnergy_def mXi).symm.trans (totalEnergy_mkState _ _ _ _ _)
          have h2 : mEta ⟨d + 1, by omega⟩ = 0 :=
            (totalEnergy_def mEta).symm.trans (totalEnergy_mkState _ _ _ _ _)
          rw [h1, h2]
          simp only [mul_zero, add_zero,
            show ¬(d + 1 = d + 2) by omega, ↓reduceIte, show ¬(d + 1 = d + 3) by omega,
            Finset.sum_const_zero]
        · have h1 : mXi ⟨d + 2, by omega⟩ =
              (velocity (U t i j) ⬝ᵥ normalAvgXi metricXi i k j) * gammaParam (U t i j) :=
            (gammaParam_def mXi).symm.trans (gammaParam_mkState _ _ _ _ _)
          have h2 : mEta ⟨d + 2, by omega⟩ =
              (velocity (U t i j) ⬝ᵥ normalAvgEta metricEta i j k) * gammaParam (U t i j) :=
            (gammaParam_def mEta).symm.trans (gammaParam_mkState _ _ _ _ _)
          rw [h1, h2]
          simp only [↓reduceIte, dotProduct, Finset.sum_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun dir _ => ?_
          ring
        · have h1 : mXi ⟨d + 3, by omega⟩ =
              (velocity (U t i j) ⬝ᵥ normalAvgXi metricXi i k j) * piParam (U t i j) :=
            (piParam_def mXi).symm.trans (piParam_mkState _ _ _ _ _)
          have h2 : mEta ⟨d + 3, by omega⟩ =
              (velocity (U t i j) ⬝ᵥ normalAvgEta metricEta i j k) * piParam (U t i j) :=
            (piParam_def mEta).symm.trans (piParam_mkState _ _ _ _ _)
          rw [h1, h2]
          simp only [show ¬(d + 3 = d + 2) by omega, ↓reduceIte,
            dotProduct, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun dir _ => ?_
          ring
      rw [Finset.sum_congr rfl fun k _ => hTerm k]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun dir _ => ?_
      have hDir := congr_fun hMet33 dir
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hDir
      have hPull :
          (∑ k : Fin (P + 1), velocity (U t i j) dir *
            (gllDiffMatrix P i k * normalAvgXi metricXi i k j dir +
              gllDiffMatrix P j k * normalAvgEta metricEta i j k dir) *
            (if comp.1 = d + 2 then gammaParam (U t i j) else
              if comp.1 = d + 3 then piParam (U t i j) else 0)) =
            velocity (U t i j) dir *
              (∑ k : Fin (P + 1),
                (gllDiffMatrix P i k * normalAvgXi metricXi i k j dir +
                  gllDiffMatrix P j k * normalAvgEta metricEta i j k dir)) *
              (if comp.1 = d + 2 then gammaParam (U t i j) else
                if comp.1 = d + 3 then piParam (U t i j) else 0) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [hPull, hDir, mul_zero, zero_mul]
    rw [hInnerZero, smul_zero]
  have hXiPart :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          (w i * w j) • ∑ k : Fin (P + 1),
            gllDiffMatrix P i k •
              fluctTildeRed hVol dVolMinus dVolPlus (U t i j) (U t k j)
                (normalAvgXi metricXi i k j)) =
        (∑ j : Fin (P + 1),
          ((w j * JEdge .xiPos j) • physFluxDot (U t (Fin.last P) j) (nEdge .xiPos j) +
           (w j * JEdge .xiNeg j) • physFluxDot (U t 0 j) (nEdge .xiNeg j))) +
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t k j -
             nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t i j) := by
    have hExpand :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
            (w i * w j) • ∑ k : Fin (P + 1),
              gllDiffMatrix P i k •
                fluctTildeRed hVol dVolMinus dVolPlus (U t i j) (U t k j)
                  (normalAvgXi metricXi i k j)) =
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P i k) •
              (hVol (U t i j) (U t k j) (normalAvgXi metricXi i k j) +
               hVol (U t k j) (U t i j) (normalAvgXi metricXi i k j))) +
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P i k) •
              ((cPlus (U t k j) (U t i j) (normalAvgXi metricXi i k j) +
                cMinus (U t i j) (U t k j) (normalAvgXi metricXi i k j)) *ᵥ
                  (U t k j - U t i j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hTildeRedStruct, smul_add, smul_add, smul_smul, smul_smul]
    have hFluxXi :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P i k) •
              (hVol (U t i j) (U t k j) (normalAvgXi metricXi i k j) +
               hVol (U t k j) (U t i j) (normalAvgXi metricXi i k j))) =
          ∑ j : Fin (P + 1), w j •
            (hVol (U t (Fin.last P) j) (U t (Fin.last P) j)
                (normalAvgXi metricXi (Fin.last P) (Fin.last P) j) -
             hVol (U t 0 j) (U t 0 j) (normalAvgXi metricXi 0 0 j)) := by
      have hSwap :
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              (w i * w j * gllDiffMatrix P i k) •
                hVol (U t k j) (U t i j) (normalAvgXi metricXi i k j)) =
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              (w k * w j * gllDiffMatrix P k i) •
                hVol (U t i j) (U t k j) (normalAvgXi metricXi i k j) := by
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [normalAvgXi_swap metricXi i k j]
      simp_rw [smul_add, Finset.sum_add_distrib]
      rw [hSwap, ← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      exact sbp_sum_pair_xi hP w hSBP
        (fun i k j => hVol (U t i j) (U t k j) (normalAvgXi metricXi i k j))
    have hFluxXiBnd :
        (∑ j : Fin (P + 1), w j •
          (hVol (U t (Fin.last P) j) (U t (Fin.last P) j)
              (normalAvgXi metricXi (Fin.last P) (Fin.last P) j) -
           hVol (U t 0 j) (U t 0 j) (normalAvgXi metricXi 0 0 j))) =
          ∑ j : Fin (P + 1),
            ((w j * JEdge .xiPos j) • physFluxDot (U t (Fin.last P) j) (nEdge .xiPos j) +
             (w j * JEdge .xiNeg j) • physFluxDot (U t 0 j) (nEdge .xiNeg j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [normalAvgXi_self, normalAvgXi_self,
        (hConsVol (U t (Fin.last P) j) (hU (Fin.last P) j) (metricXi (Fin.last P) j)).1,
        (hConsVol (U t 0 j) (hU 0 j) (metricXi 0 j)).1,
        (hLinkXi j).1, (hLinkXi j).2,
        hPhysDotSmul, hPhysDotNeg, hPhysDotSmul]
      rw [smul_sub, smul_smul, smul_neg, smul_smul, sub_neg_eq_add]
    have hMatXi := xi_noncons_sum_eq hP w hSBP cMinus cPlus (U t)
      (normalAvgXi metricXi) (normalAvgXi_swap metricXi) hSymC
      (fun a b n => hDiagC (U t a b) (hU a b) n)
    rw [hExpand, hFluxXi, hFluxXiBnd, hMatXi]
  have hEtaPart :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          (w i * w j) • ∑ k : Fin (P + 1),
            gllDiffMatrix P j k •
              fluctTildeRed hVol dVolMinus dVolPlus (U t i j) (U t i k)
                (normalAvgEta metricEta i j k)) =
        (∑ i : Fin (P + 1),
          ((w i * JEdge .etaPos i) • physFluxDot (U t i (Fin.last P)) (nEdge .etaPos i) +
           (w i * JEdge .etaNeg i) • physFluxDot (U t i 0) (nEdge .etaNeg i))) +
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i k -
             nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i j) := by
    have hExpand :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
            (w i * w j) • ∑ k : Fin (P + 1),
              gllDiffMatrix P j k •
                fluctTildeRed hVol dVolMinus dVolPlus (U t i j) (U t i k)
                  (normalAvgEta metricEta i j k)) =
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P j k) •
              (hVol (U t i j) (U t i k) (normalAvgEta metricEta i j k) +
               hVol (U t i k) (U t i j) (normalAvgEta metricEta i j k))) +
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P j k) •
              ((cPlus (U t i k) (U t i j) (normalAvgEta metricEta i j k) +
                cMinus (U t i j) (U t i k) (normalAvgEta metricEta i j k)) *ᵥ
                  (U t i k - U t i j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hTildeRedStruct, smul_add, smul_add, smul_smul, smul_smul]
    have hFluxEta :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P j k) •
              (hVol (U t i j) (U t i k) (normalAvgEta metricEta i j k) +
               hVol (U t i k) (U t i j) (normalAvgEta metricEta i j k))) =
          ∑ i : Fin (P + 1), w i •
            (hVol (U t i (Fin.last P)) (U t i (Fin.last P))
                (normalAvgEta metricEta i (Fin.last P) (Fin.last P)) -
             hVol (U t i 0) (U t i 0) (normalAvgEta metricEta i 0 0)) := by
      have hSwap :
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              (w i * w j * gllDiffMatrix P j k) •
                hVol (U t i k) (U t i j) (normalAvgEta metricEta i j k)) =
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              (w i * w k * gllDiffMatrix P k j) •
                hVol (U t i j) (U t i k) (normalAvgEta metricEta i j k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [normalAvgEta_swap metricEta i j k]
      simp_rw [smul_add, Finset.sum_add_distrib]
      rw [hSwap, ← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      exact sbp_sum_pair_eta hP w hSBP
        (fun i j k => hVol (U t i j) (U t i k) (normalAvgEta metricEta i j k))
    have hFluxEtaBnd :
        (∑ i : Fin (P + 1), w i •
          (hVol (U t i (Fin.last P)) (U t i (Fin.last P))
              (normalAvgEta metricEta i (Fin.last P) (Fin.last P)) -
           hVol (U t i 0) (U t i 0) (normalAvgEta metricEta i 0 0))) =
          ∑ i : Fin (P + 1),
            ((w i * JEdge .etaPos i) • physFluxDot (U t i (Fin.last P)) (nEdge .etaPos i) +
             (w i * JEdge .etaNeg i) • physFluxDot (U t i 0) (nEdge .etaNeg i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [normalAvgEta_self, normalAvgEta_self,
        (hConsVol (U t i (Fin.last P)) (hU i (Fin.last P)) (metricEta i (Fin.last P))).1,
        (hConsVol (U t i 0) (hU i 0) (metricEta i 0)).1,
        (hLinkEta i).1, (hLinkEta i).2,
        hPhysDotSmul, hPhysDotNeg, hPhysDotSmul]
      rw [smul_sub, smul_smul, smul_neg, smul_smul, sub_neg_eq_add]
    have hMatEta := eta_noncons_sum_eq hP w hSBP cMinus cPlus (U t)
      (normalAvgEta metricEta) (normalAvgEta_swap metricEta) hSymC
      (fun a b n => hDiagC (U t a b) (hU a b) n)
    rw [hExpand, hFluxEta, hFluxEtaBnd, hMatEta]
  have hEdgePhys :
      (∑ j : Fin (P + 1),
        ((w j * JEdge .xiPos j) • physFluxDot (U t (Fin.last P) j) (nEdge .xiPos j) +
         (w j * JEdge .xiNeg j) • physFluxDot (U t 0 j) (nEdge .xiNeg j))) +
      (∑ i : Fin (P + 1),
        ((w i * JEdge .etaPos i) • physFluxDot (U t i (Fin.last P)) (nEdge .etaPos i) +
         (w i * JEdge .etaNeg i) • physFluxDot (U t i 0) (nEdge .etaNeg i))) =
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          (w k * JEdge e k) • physFluxDot (edgeState P (U t) e k) (nEdge e k) := by
    rw [sum_quadEdge]
    simp_rw [edgeState_apply, edgeNode_xiNeg, edgeNode_xiPos, edgeNode_etaNeg, edgeNode_etaPos]
    simp_rw [Finset.sum_add_distrib]
    abel
  have hVolTotal :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          (w i * w j) • dgsemVolumeFluctSum hVol dVolMinus dVolPlus (U t)
            (normalAvgXi metricXi) (normalAvgEta metricEta) i j) =
        (∑ e : QuadEdge, ∑ k : Fin (P + 1),
          (w k * JEdge e k) • physFluxDot (edgeState P (U t) e k) (nEdge e k)) +
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j) •
            (gllDiffMatrix P i k •
                (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t k j) +
             gllDiffMatrix P j k •
                (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i k)) := by
    simp_rw [dgsemVolumeFluctSum_eq_reduced hVol dVolMinus dVolPlus (U t) _ _
      (eq_metId4nor metricXi metricEta hMet20), dgsemVolumeFluctSumRed_def]
    have hSplitVol :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
            (w i * w j) •
              ∑ k : Fin (P + 1),
                (gllDiffMatrix P i k •
                    fluctTildeRed hVol dVolMinus dVolPlus (U t i j) (U t k j)
                      (normalAvgXi metricXi i k j) +
                  gllDiffMatrix P j k •
                    fluctTildeRed hVol dVolMinus dVolPlus (U t i j) (U t i k)
                      (normalAvgEta metricEta i j k))) =
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
              (w i * w j) • ∑ k : Fin (P + 1),
                gllDiffMatrix P i k •
                  fluctTildeRed hVol dVolMinus dVolPlus (U t i j) (U t k j)
                    (normalAvgXi metricXi i k j)) +
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
              (w i * w j) • ∑ k : Fin (P + 1),
                gllDiffMatrix P j k •
                  fluctTildeRed hVol dVolMinus dVolPlus (U t i j) (U t i k)
                    (normalAvgEta metricEta i j k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_add_distrib, smul_add]
    rw [hSplitVol, hXiPart, hEtaPart]
    have hMatDiff :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P i k) •
              (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t k j -
               nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t i j)) +
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P j k) •
              (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i k -
               nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i j)) =
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j) •
              (gllDiffMatrix P i k •
                  (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t k j) +
               gllDiffMatrix P j k •
                  (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i k)) := by
      have hSubZero :
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              (w i * w j) •
                (gllDiffMatrix P i k •
                    (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t k j) +
                 gllDiffMatrix P j k •
                    (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i k))) -
            (0 : Fin (d + 4) → ℝ) =
            ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
              (w i * w j) •
                (gllDiffMatrix P i k •
                    (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t k j) +
                 gllDiffMatrix P j k •
                    (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i k)) :=
                      sub_zero _
      rw [← hMetVanish] at hSubZero
      rw [← hSubZero, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [smul_sub, smul_add, smul_smul]
      abel
    calc
      ((∑ j : Fin (P + 1),
          ((w j * JEdge .xiPos j) • physFluxDot (U t (Fin.last P) j) (nEdge .xiPos j) +
           (w j * JEdge .xiNeg j) • physFluxDot (U t 0 j) (nEdge .xiNeg j))) +
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P i k) •
            (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t k j -
             nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t i j)) +
       ((∑ i : Fin (P + 1),
          ((w i * JEdge .etaPos i) • physFluxDot (U t i (Fin.last P)) (nEdge .etaPos i) +
           (w i * JEdge .etaNeg i) • physFluxDot (U t i 0) (nEdge .etaNeg i))) +
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          (w i * w j * gllDiffMatrix P j k) •
            (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i k -
             nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i j))
        = ((∑ j : Fin (P + 1),
            ((w j * JEdge .xiPos j) • physFluxDot (U t (Fin.last P) j) (nEdge .xiPos j) +
             (w j * JEdge .xiNeg j) • physFluxDot (U t 0 j) (nEdge .xiNeg j))) +
           (∑ i : Fin (P + 1),
            ((w i * JEdge .etaPos i) • physFluxDot (U t i (Fin.last P)) (nEdge .etaPos i) +
             (w i * JEdge .etaNeg i) • physFluxDot (U t i 0) (nEdge .etaNeg i)))) +
          ((∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P i k) •
              (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t k j -
               nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t i j)) +
           (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j * gllDiffMatrix P j k) •
              (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i k -
               nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i j))) := by abel
      _ = (∑ e : QuadEdge, ∑ k : Fin (P + 1),
            (w k * JEdge e k) • physFluxDot (edgeState P (U t) e k) (nEdge e k)) +
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
            (w i * w j) •
              (gllDiffMatrix P i k •
                  (nonconsMatrix (U t i j) (normalAvgXi metricXi i k j) *ᵥ U t k j) +
               gllDiffMatrix P j k •
                  (nonconsMatrix (U t i j) (normalAvgEta metricEta i j k) *ᵥ U t i k)) := by
            rw [hEdgePhys, hMatDiff]
  rw [hTime, hVolTotal, hBndTerm] at hSumSemi
  rw [← hSumSemi]
  abel

/-- Derivative form of `thm_dgsem_cell_averaged_scheme` (Theorem 3.1 (iii), eq. (36)). -/
theorem thm_dgsem_cell_averaged_scheme_hasDerivAt {P d : ℕ} (hP : 1 ≤ P) (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) (hSBP : ∀ k l : Fin (P + 1), w k * gllDiffMatrix P k l +
      w l * gllDiffMatrix P l k = (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) - (if k = 0 ∧
      l = 0 then 1 else 0)) (hVolPos : elementVolume w jac ≠ 0) (hVol dVolMinus dVolPlus hBnd
      dBndMinus : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (cMinus cPlus : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → Matrix (Fin (d + 4))
      (Fin (d + 4)) ℝ) (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ)) (JEdge :
      QuadEdge → Fin (P + 1) → ℝ) (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ)) (hLink :
      EdgeMetricLink metricXi metricEta JEdge nEdge) (hMet20 : ∀ i j : Fin (P + 1), ∑ k,
      (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0) {Ω :
      Set (Fin (d + 4) → ℝ)} (hConsVol : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hStruct : StructuralMatrixCondition Ω dVolMinus dVolPlus cMinus cPlus) (U dU : ℝ →
      Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ)) (uPlus : ℝ → QuadEdge → Fin (P + 1) →
      (Fin (d + 4) → ℝ)) (t : ℝ) (hSemi : dgsemSemiDiscrete w jac hVol dVolMinus dVolPlus hBnd
      dBndMinus metricXi metricEta JEdge nEdge U dU uPlus t) (hU : ∀ i j : Fin (P + 1),
      U t i j ∈ Ω) (hOde : ∀ i j : Fin (P + 1), HasDerivAt (fun s => U s i j) (dU t i j) t) :
    HasDerivAt (fun s => cellAverage w jac (U s)) (cellAverage w jac (dU t)) t ∧
      elementVolume w jac • deriv (fun s => cellAverage w jac (U s)) t + ∑ i, ∑ j, ∑ k,
        (w i * w j) • (gllDiffMatrix P i k • (nonconsMatrix (U t i j) (normalAvgXi metricXi
          i k j) *ᵥ U t k j) + gllDiffMatrix P j k • (nonconsMatrix (U t i j) (normalAvgEta
          metricEta i j k) *ᵥ U t i k)) + ∑ e, ∑ k, (w k * JEdge e k) • (hBnd (edgeState P
          (U t) e k) (uPlus t e k) (nEdge e k) + dBndMinus (edgeState P (U t) e k) (uPlus t e k)
          (nEdge e k)) = 0 := by
  have hDeriv : HasDerivAt (fun s => cellAverage w jac (U s)) (cellAverage w jac (dU t)) t := by
    simp_rw [cellAverage_def]; exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hOde i j).const_smul (w i * w j * jac i j / elementVolume w jac)
  refine ⟨hDeriv, ?_⟩
  rw [hDeriv.deriv]
  exact thm_dgsem_cell_averaged_scheme hP w jac hSBP hVolPos hVol dVolMinus dVolPlus hBnd
    dBndMinus cMinus cPlus metricXi metricEta JEdge nEdge hLink hMet20 hConsVol hStruct U dU
    uPlus t hSemi hU

/-! ### Remark 3.1: Volpert-Path Skew-Symmetric Splitting Family -/

/-- Volpert-path skew-symmetric matrix splitting
`C^±(u^-, u^+, n) = 1/2 (α c(u^±) + (1 - α) c(u^∓)) n` (`rk:vol_fluct`). -/
def volpertSplitMinus {d : ℕ} (α : ℝ) (uMinus uPlus : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) : Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ :=
  (1 / 2 : ℝ) • (α • nonconsMatrix uMinus n + (1 - α) • nonconsMatrix uPlus n)

/-- Plus-branch of the Volpert-path skew-symmetric matrix splitting (`rk:vol_fluct`). -/
def volpertSplitPlus {d : ℕ} (α : ℝ) (uMinus uPlus : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) : Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ :=
  (1 / 2 : ℝ) • (α • nonconsMatrix uPlus n + (1 - α) • nonconsMatrix uMinus n)

lemma volpertSplitMinus_def {d : ℕ} (α : ℝ) (uMinus uPlus : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) :
    volpertSplitMinus α uMinus uPlus n =
      (1 / 2 : ℝ) • (α • nonconsMatrix uMinus n + (1 - α) • nonconsMatrix uPlus n) := by
  rfl

lemma volpertSplitPlus_def {d : ℕ} (α : ℝ) (uMinus uPlus : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) :
    volpertSplitPlus α uMinus uPlus n =
      (1 / 2 : ℝ) • (α • nonconsMatrix uPlus n + (1 - α) • nonconsMatrix uMinus n) := by
  rfl

/-- Remark 3.1 (`rk:vol_fluct`): For every `α ∈ ℝ`, the Volpert-path splitting
`C^±(u^-, u^+, n) = 1/2 (α c(u^±) + (1 - α) c(u^∓)) n` satisfies both the diagonal consistency
condition `C(u, u, n) = c(u) n` (eq. (35d)) and the symmetry relation
`C(u^-, u^+, n) + C(u^+, u^-, n) = (c(u^-) + c(u^+)) n` (eq. (35c)). -/
theorem volpertSplit_structural {d : ℕ} (α : ℝ) :
    StructuralMatrixCondition (Set.univ : Set (Fin (d + 4) → ℝ))
      (fun uMinus uPlus n => volpertSplitMinus α uMinus uPlus n *ᵥ (uPlus - uMinus))
      (fun uMinus uPlus n => volpertSplitPlus α uMinus uPlus n *ᵥ (uPlus - uMinus))
      (volpertSplitMinus α) (volpertSplitPlus α) := by
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro uMinus uPlus n
    ext i j
    simp only [volpertSplitPlus_def, volpertSplitMinus_def, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  · intro u _ n
    ext i j
    simp only [volpertSplitPlus_def, volpertSplitMinus_def, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

end

end Papers.arxiv_2203_11184
