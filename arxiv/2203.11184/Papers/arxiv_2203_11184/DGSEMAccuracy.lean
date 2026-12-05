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

public import Papers.arxiv_2203_11184.DGSEMCurvilinear

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: High-Order Accuracy of the 2D Curvilinear Nonconservative DGSEM

Formalization of Theorem 3.1 (i) (`thm: HO accuracy and entropy inequality`, `main.tex:565–580,
614`) for the 2D curvilinear conservative-plus-nonconservative DGSEM scheme (eq. (29)), building on
the continuous curvilinear identities and GLL SBP bridges in `DGSEMCurvilinear.lean`.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped ContDiff Matrix Matrix.Norms.Elementwise Nat Topology
open NumericalAnalysis.SummationByParts

/-! ### Section 3: High-Order Accuracy of the 2D Curvilinear Nonconservative DGSEM -/

private def fluctRedEval
    (hVol : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ)
    (cMinus cPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ)
    (c : Fin 6) (p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  hVol p.1 p.2.1 p.2.2 c + hVol p.2.1 p.1 p.2.2 c +
    (cMinus p.1 p.2.1 p.2.2 *ᵥ (p.2.1 - p.1)) c -
    (cPlus p.2.1 p.1 p.2.2 *ᵥ (p.1 - p.2.1)) c

private lemma fluctRedEval_eq
    {hVol dVolMinus dVolPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ}
    {cMinus cPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ}
    (hStruct1 : ∀ uL uR n,
      dVolMinus uL uR n = cMinus uL uR n *ᵥ (uR - uL) ∧
      dVolPlus uL uR n = cPlus uL uR n *ᵥ (uR - uL))
    (uL uR : Fin 6 → ℝ) (n : Fin 2 → ℝ) (c : Fin 6) :
    fluctRedEval hVol cMinus cPlus c (uL, uR, n) =
      fluctTildeRed hVol dVolMinus dVolPlus uL uR n c := by
  simp [fluctRedEval, fluctTildeRed_def, (hStruct1 uL uR n).1, (hStruct1 uR uL n).2]

private def swapPairCLM :
    ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) →L[ℝ]
      ((Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ)) :=
  let p1 := ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) ((Fin 6 → ℝ) × (Fin 2 → ℝ))
  let p2 := (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) (Fin 2 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) ((Fin 6 → ℝ) × (Fin 2 → ℝ)))
  let pm := (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) (Fin 2 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) ((Fin 6 → ℝ) × (Fin 2 → ℝ)))
  p2.prod (p1.prod pm)

private lemma contDiffOn_fluctRedEval {P : ℕ} {W_open : Set (Fin 6 → ℝ)}
    {hVol : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ}
    {cMinus cPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ}
    (hfVol : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hVol p.1 p.2.1 p.2.2)
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hcMinus : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cMinus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ))
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hcPlus : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cPlus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ))
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (c : Fin 6) :
    ContDiffOn ℝ (P + 1) (fluctRedEval hVol cMinus cPlus c)
      (W_open ×ˢ W_open ×ˢ Set.univ) := by
  let S := W_open ×ˢ W_open ×ˢ (Set.univ : Set (Fin 2 → ℝ))
  have hSwapMaps : Set.MapsTo swapPairCLM S S := fun _ hp =>
    ⟨hp.2.1, hp.1, trivial⟩
  have hSwapCD : ContDiffOn ℝ (P + 1) swapPairCLM S :=
    swapPairCLM.contDiff.contDiffOn
  let proj6 : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj c
  have h1 : ContDiffOn ℝ (P + 1) (fun p => hVol p.1 p.2.1 p.2.2 c) S :=
    proj6.contDiff.contDiffOn.comp hfVol (Set.mapsTo_univ _ _)
  have h2 : ContDiffOn ℝ (P + 1) (fun p => hVol p.2.1 p.1 p.2.2 c) S :=
    h1.comp hSwapCD hSwapMaps
  let p1 := ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) ((Fin 6 → ℝ) × (Fin 2 → ℝ))
  let p2 := (ContinuousLinearMap.fst ℝ (Fin 6 → ℝ) (Fin 2 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) ((Fin 6 → ℝ) × (Fin 2 → ℝ)))
  have hcM_entry : ∀ k : Fin 6, ContDiffOn ℝ (P + 1)
      (fun p => (cMinus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ) c k) S := fun k =>
    ((ContinuousLinearMap.proj k : (Fin 6 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj c : (Fin 6 → Fin 6 → ℝ) →L[ℝ] Fin 6 → ℝ)
      ).contDiff.contDiffOn.comp hcMinus (Set.mapsTo_univ _ _)
  have hcP_entry : ∀ k : Fin 6, ContDiffOn ℝ (P + 1)
      (fun p => (cPlus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ) c k) S := fun k =>
    ((ContinuousLinearMap.proj k : (Fin 6 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj c : (Fin 6 → Fin 6 → ℝ) →L[ℝ] Fin 6 → ℝ)
      ).contDiff.contDiffOn.comp hcPlus (Set.mapsTo_univ _ _)
  have h3 : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cMinus p.1 p.2.1 p.2.2 *ᵥ (p.2.1 - p.1)) c) S := by
    simp_rw [Matrix.mulVec, dotProduct]
    refine ContDiffOn.sum fun k _ => (hcM_entry k).mul ?_
    exact ((ContinuousLinearMap.proj k : (Fin 6 → ℝ) →L[ℝ] ℝ).comp (p2 - p1)
      ).contDiff.contDiffOn
  have h4 : ContDiffOn ℝ (P + 1)
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cPlus p.2.1 p.1 p.2.2 *ᵥ (p.1 - p.2.1)) c) S := by
    simp_rw [Matrix.mulVec, dotProduct]
    refine ContDiffOn.sum fun k _ => ((hcP_entry k).comp hSwapCD hSwapMaps).mul ?_
    exact ((ContinuousLinearMap.proj k : (Fin 6 → ℝ) →L[ℝ] ℝ).comp (p1 - p2)
      ).contDiff.contDiffOn
  exact ((h1.add h2).add h3).sub h4

private lemma fluctTildeRed_smul_pos {W_open : Set (Fin 6 → ℝ)}
    {hVol dVolMinus dVolPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ}
    {cMinus cPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ}
    (hStruct1 : ∀ uL uR n,
      dVolMinus uL uR n = cMinus uL uR n *ᵥ (uR - uL) ∧
      dVolPlus uL uR n = cPlus uL uR n *ᵥ (uR - uL))
    (hhVolHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      hVol uL uR (a • n) = a • hVol uL uR n)
    (hcMinusHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      cMinus uL uR (a • n) = a • cMinus uL uR n)
    (hcPlusHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      cPlus uL uR (a • n) = a • cPlus uL uR n)
    {uL uR : Fin 6 → ℝ} (huL : uL ∈ W_open) (huR : uR ∈ W_open)
    (n : Fin 2 → ℝ) {a : ℝ} (ha : 0 < a) :
    fluctTildeRed hVol dVolMinus dVolPlus uL uR (a • n) =
      a • fluctTildeRed hVol dVolMinus dVolPlus uL uR n := by
  rw [fluctTildeRed_def, fluctTildeRed_def,
    hhVolHom uL huL uR huR n a ha, hhVolHom uR huR uL huL n a ha,
    (hStruct1 uL uR (a • n)).1, (hStruct1 uR uL (a • n)).2,
    (hStruct1 uL uR n).1, (hStruct1 uR uL n).2,
    hcMinusHom uL huL uR huR n a ha, hcPlusHom uR huR uL huL n a ha,
    Matrix.smul_mulVec, Matrix.smul_mulVec]
  simp only [smul_add, smul_sub]

private lemma deriv_fluctTildeRed_slice
    {Ω W_open : Set (Fin 6 → ℝ)} (hWOpen : IsOpen W_open)
    {hVol dVolMinus dVolPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ}
    {cMinus cPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ}
    (hfVol : ContDiffOn ℝ 1
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) => hVol p.1 p.2.1 p.2.2)
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hcMinus : ContDiffOn ℝ 1
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cMinus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ))
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hcPlus : ContDiffOn ℝ 1
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cPlus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ))
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hCons : ConsistentFluctuations Ω hVol dVolMinus dVolPlus)
    (hStruct : StructuralMatrixCondition Ω dVolMinus dVolPlus cMinus cPlus)
    {U_line : ℝ → Fin 6 → ℝ} {m_full : ℝ → Fin 2 → ℝ} {t₀ : ℝ}
    {U' : Fin 6 → ℝ} {m' : Fin 2 → ℝ}
    (hu₀W : U_line t₀ ∈ W_open) (hΩ : Ω ∈ 𝓝 (U_line t₀))
    (hρ₀ : density (U_line t₀) ≠ 0) (hΓ₀ : gammaParam (U_line t₀) ≠ 0)
    (hU : HasDerivAt U_line U' t₀) (hm : HasDerivAt m_full m' t₀) (c : Fin 6) :
    deriv (fun t => fluctTildeRed hVol dVolMinus dVolPlus (U_line t₀) (U_line t)
      ((1 / 2 : ℝ) • (m_full t₀ + m_full t)) c) t₀ =
      deriv (fun t => physFluxDot (U_line t) (m_full t) c) t₀ +
        (nonconsMatrix (U_line t₀) (m_full t₀) *ᵥ U') c := by
  let u₀ := U_line t₀
  let m₀ := m_full t₀
  let m_avg : ℝ → Fin 2 → ℝ := fun t => (1 / 2 : ℝ) • (m₀ + m_full t)
  let S := W_open ×ˢ W_open ×ˢ (Set.univ : Set (Fin 2 → ℝ))
  have hSOpen : IsOpen S := hWOpen.prod (hWOpen.prod isOpen_univ)
  have hm_avg : HasDerivAt m_avg ((1 / 2 : ℝ) • m') t₀ :=
    (((hasDerivAt_const t₀ m₀).add hm).const_smul (1 / 2 : ℝ)).congr_deriv (by simp)
  have hm_avg0 : m_avg t₀ = m₀ := by
    simp only [m_avg, m₀, ← two_smul ℝ (m_full t₀), smul_smul]; norm_num
  let H : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) → Fin 6 → ℝ :=
    fun p => hVol p.1 p.2.1 p.2.2 + hVol p.2.1 p.1 p.2.2
  have hH_cd : ContDiffOn ℝ 1 H S :=
    hfVol.add (hfVol.comp swapPairCLM.contDiff.contDiffOn fun _ hp => ⟨hp.2.1, hp.1, trivial⟩)
  have hH_diff : DifferentiableAt ℝ H (u₀, u₀, m₀) :=
    (hH_cd.contDiffAt (hSOpen.mem_nhds ⟨hu₀W, hu₀W, trivial⟩)).differentiableAt one_ne_zero
  let L_H := fderiv ℝ H (u₀, u₀, m₀)
  have hH_swap : L_H (U', 0, 0) = L_H (0, U', 0) := by
    have hcomp := (hH_diff.hasFDerivAt.comp (u₀, u₀, m₀) swapPairCLM.hasFDerivAt)
    have hEq : H ∘ swapPairCLM = H := by
      ext p i; simp [H, swapPairCLM, add_comm]
    rw [hEq] at hcomp
    have hL := hH_diff.hasFDerivAt.unique hcomp
    simpa [L_H, swapPairCLM] using (congrArg (fun L => L (0, U', 0)) hL).symm
  have hPF_eq : physFluxDotFDeriv u₀ m₀ =
      ∑ α : Fin 2, m₀ α • fderiv ℝ (physFlux α) u₀ := by
    have h1 := hasFDerivAt_physFluxDot hρ₀ hΓ₀ m₀
    have h2 : HasFDerivAt (fun v => physFluxDot v m₀)
        (∑ α : Fin 2, m₀ α • fderiv ℝ (physFlux α) u₀) u₀ := by
      have heq : (fun v => physFluxDot v m₀) = fun v => ∑ α : Fin 2, m₀ α • physFlux α v := by
        ext v; rw [physFluxDot_def]
      rw [heq]
      exact HasFDerivAt.fun_sum fun α _ =>
        ((differentiableAt_physFlux α hρ₀ hΓ₀).hasFDerivAt).const_smul (m₀ α)
    exact h1.unique h2
  have hH_diag : L_H (U', U', 0) = (2 : ℝ) • physFluxDotFDeriv u₀ m₀ U' := by
    let diagCLM : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) :=
      (ContinuousLinearMap.id ℝ _).prod ((ContinuousLinearMap.id ℝ _).prod 0)
    have h1 : HasFDerivAt (fun v => H (v, v, m₀)) (L_H.comp diagCLM) u₀ := by
      have hmap : HasFDerivAt (fun v => (v, v, m₀)) diagCLM u₀ :=
        (hasFDerivAt_id u₀).prodMk ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const m₀ u₀))
      exact hH_diff.hasFDerivAt.comp u₀ hmap
    have hEv : (fun v => H (v, v, m₀)) =ᶠ[𝓝 u₀] fun v => (2 : ℝ) • physFluxDot v m₀ := by
      filter_upwards [hΩ] with v hv
      simp only [H, (hCons v hv m₀).1, two_smul]
    have h2 : HasFDerivAt (fun v => H (v, v, m₀))
        ((2 : ℝ) • physFluxDotFDeriv u₀ m₀) u₀ :=
      ((hasFDerivAt_physFluxDot hρ₀ hΓ₀ m₀).const_smul (2 : ℝ)).congr_of_eventuallyEq hEv
    have hL := h1.unique h2
    simpa [L_H, diagCLM] using congrArg (fun L => L U') hL
  have hLU : L_H (0, U', 0) = physFluxDotFDeriv u₀ m₀ U' := by
    have hsum : L_H (U', U', 0) = L_H (U', 0, 0) + L_H (0, U', 0) := by
      rw [← map_add]; congr 1; ext <;> simp
    rw [hH_swap, ← two_smul ℝ (L_H (0, U', 0)), hH_diag] at hsum
    ext i
    have hi := congr_fun hsum i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hLm : L_H (0, 0, (1 / 2 : ℝ) • m') = physFluxDot u₀ m' := by
    let insCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) :=
      (0 : (Fin 2 → ℝ) →L[ℝ] Fin 6 → ℝ).prod
        ((0 : (Fin 2 → ℝ) →L[ℝ] Fin 6 → ℝ).prod (ContinuousLinearMap.id ℝ _))
    let pfCLM : (Fin 2 → ℝ) →L[ℝ] Fin 6 → ℝ :=
      ∑ α : Fin 2, (ContinuousLinearMap.proj α : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight
        (physFlux α u₀)
    have h1 : HasFDerivAt (fun n => H (u₀, u₀, n)) (L_H.comp insCLM) m₀ := by
      have hmap : HasFDerivAt (fun n => (u₀, u₀, n)) insCLM m₀ :=
        (hasFDerivAt_const u₀ m₀).prodMk ((hasFDerivAt_const u₀ m₀).prodMk (hasFDerivAt_id m₀))
      exact hH_diff.hasFDerivAt.comp m₀ hmap
    have hEq : (fun n => H (u₀, u₀, n)) = fun n => (2 : ℝ) • pfCLM n := by
      ext n i
      simp only [H, (hCons u₀ (mem_of_mem_nhds hΩ) n).1, physFluxDot_def, pfCLM,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : HasFDerivAt (fun n => H (u₀, u₀, n)) ((2 : ℝ) • pfCLM) m₀ := by
      rw [hEq]; exact ((2 : ℝ) • pfCLM).hasFDerivAt
    have hL := h1.unique h2
    have hval := congrArg (fun L => L ((1 / 2 : ℝ) • m')) hL
    simp only [ContinuousLinearMap.comp_apply, insCLM, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply, smul_apply, map_smul, pfCLM, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      L_H] at hval
    have hSmul : ((0 : Fin 6 → ℝ), (0 : Fin 6 → ℝ), (1 / 2 : ℝ) • m') =
        (1 / 2 : ℝ) • ((0 : Fin 6 → ℝ), (0 : Fin 6 → ℝ), m') := by
      ext <;> simp
    rw [hSmul, map_smul, hval, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      physFluxDot_def]
  have hH_deriv : HasDerivAt (fun t => H (u₀, U_line t, m_avg t) c)
      (physFluxDotFDeriv u₀ m₀ U' c + physFluxDot u₀ m' c) t₀ := by
    have hpair : HasDerivAt (fun t => (u₀, U_line t, m_avg t)) (0, U', (1 / 2 : ℝ) • m') t₀ :=
      (hasDerivAt_const t₀ u₀).prodMk (hU.prodMk hm_avg)
    have hH_at : HasFDerivAt H L_H (u₀, U_line t₀, m_avg t₀) := by
      simpa [u₀, hm_avg0] using hH_diff.hasFDerivAt
    have hcomp := hH_at.comp_hasDerivAt t₀ hpair
    have hproj := (ContinuousLinearMap.proj c : (Fin 6 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t₀ hcomp
    refine hproj.congr_deriv ?_
    have hsum : (0, U', (1 / 2 : ℝ) • m') =
        (0, U', (0 : Fin 2 → ℝ)) + ((0 : Fin 6 → ℝ), (0 : Fin 6 → ℝ), (1 / 2 : ℝ) • m') := by
      ext <;> simp
    simp only [ContinuousLinearMap.proj_apply, hsum, map_add, hLU, hLm]
  have hPF_deriv : HasDerivAt (fun t => physFluxDot (U_line t) (m_full t) c)
      (physFluxDotFDeriv u₀ m₀ U' c + physFluxDot u₀ m' c) t₀ := by
    have heq : (fun t => physFluxDot (U_line t) (m_full t) c) =
        fun t => ∑ α : Fin 2, m_full t α * physFlux α (U_line t) c := by
      ext t; simp [physFluxDot_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    have hsum : HasDerivAt (fun t => ∑ α : Fin 2, m_full t α * physFlux α (U_line t) c)
        (∑ α : Fin 2, (m' α * physFlux α u₀ c +
          m₀ α * fderiv ℝ (physFlux α) u₀ U' c)) t₀ := by
      refine HasDerivAt.fun_sum fun α _ => ?_
      have hmα := (ContinuousLinearMap.proj α : (Fin 2 → ℝ) →L[ℝ] ℝ
        ).hasFDerivAt.comp_hasDerivAt t₀ hm
      have hfα := (ContinuousLinearMap.proj c : (Fin 6 → ℝ) →L[ℝ] ℝ
        ).hasFDerivAt.comp_hasDerivAt t₀
          ((differentiableAt_physFlux α hρ₀ hΓ₀).hasFDerivAt.comp_hasDerivAt t₀ hU)
      exact hmα.mul hfα
    refine hsum.congr_deriv ?_
    simp only [Finset.sum_add_distrib, hPF_eq, physFluxDot_def, Finset.sum_apply,
      FunLike.coe_sum, smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcM_diff : DifferentiableAt ℝ
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cMinus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ)) (u₀, u₀, m₀) :=
    (hcMinus.contDiffAt (hSOpen.mem_nhds ⟨hu₀W, hu₀W, trivial⟩)).differentiableAt one_ne_zero
  have hcP_diff : DifferentiableAt ℝ
      (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
        (cPlus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ)) (u₀, u₀, m₀) :=
    (hcPlus.contDiffAt (hSOpen.mem_nhds ⟨hu₀W, hu₀W, trivial⟩)).differentiableAt one_ne_zero
  have hNC_deriv : HasDerivAt
      (fun t => dVolMinus u₀ (U_line t) (m_avg t) c - dVolPlus (U_line t) u₀ (m_avg t) c)
      ((nonconsMatrix u₀ m₀ *ᵥ U') c) t₀ := by
    have heq : (fun t => dVolMinus u₀ (U_line t) (m_avg t) c -
          dVolPlus (U_line t) u₀ (m_avg t) c) =
        fun t => ∑ j : Fin 6,
          (cMinus u₀ (U_line t) (m_avg t) c j + cPlus (U_line t) u₀ (m_avg t) c j) *
            (U_line t j - u₀ j) := by
      ext t
      rw [(hStruct.1 u₀ (U_line t) (m_avg t)).1, (hStruct.1 (U_line t) u₀ (m_avg t)).2,
        show u₀ - U_line t = -(U_line t - u₀) from (neg_sub _ _).symm,
        Matrix.mulVec_neg, Pi.neg_apply, sub_neg_eq_add, ← Pi.add_apply, ← Matrix.add_mulVec]
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    have hsum : HasDerivAt
        (fun t => ∑ j : Fin 6,
          (cMinus u₀ (U_line t) (m_avg t) c j + cPlus (U_line t) u₀ (m_avg t) c j) *
            (U_line t j - u₀ j))
        (∑ j : Fin 6, (cMinus u₀ u₀ m₀ c j + cPlus u₀ u₀ m₀ c j) * U' j) t₀ := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hp1 : HasDerivAt (fun t => (u₀, U_line t, m_avg t))
          (0, U', (1 / 2 : ℝ) • m') t₀ :=
        (hasDerivAt_const t₀ u₀).prodMk (hU.prodMk hm_avg)
      have hp2 : HasDerivAt (fun t => (U_line t, u₀, m_avg t))
          (U', 0, (1 / 2 : ℝ) • m') t₀ :=
        hU.prodMk ((hasDerivAt_const t₀ u₀).prodMk hm_avg)
      let projCj : (Fin 6 → Fin 6 → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj j : (Fin 6 → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj c : (Fin 6 → Fin 6 → ℝ) →L[ℝ] Fin 6 → ℝ)
      have hcM_at : HasFDerivAt
          (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
            (cMinus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ))
          (fderiv ℝ (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
            (cMinus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ)) (u₀, u₀, m₀))
          (u₀, U_line t₀, m_avg t₀) := by
        simpa [u₀, hm_avg0] using hcM_diff.hasFDerivAt
      have hcP_at : HasFDerivAt
          (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
            (cPlus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ))
          (fderiv ℝ (fun p : (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) =>
            (cPlus p.1 p.2.1 p.2.2 : Fin 6 → Fin 6 → ℝ)) (u₀, u₀, m₀))
          (U_line t₀, u₀, m_avg t₀) := by
        simpa [u₀, hm_avg0] using hcP_diff.hasFDerivAt
      have hA1 := projCj.hasFDerivAt.comp_hasDerivAt t₀ (hcM_at.comp_hasDerivAt t₀ hp1)
      have hA2 := projCj.hasFDerivAt.comp_hasDerivAt t₀ (hcP_at.comp_hasDerivAt t₀ hp2)
      have hUj := ((ContinuousLinearMap.proj j : (Fin 6 → ℝ) →L[ℝ] ℝ
        ).hasFDerivAt.comp_hasDerivAt t₀ hU).sub (hasDerivAt_const t₀ (u₀ j))
      exact (((hA1.add hA2).mul hUj).congr_deriv (by
        simp only [one_div, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          Pi.sub_apply, Function.comp_apply, sub_self, mul_zero, Pi.add_apply, sub_zero,
          zero_add, mul_eq_mul_right_iff, projCj, u₀]
        left
        change cMinus (U_line t₀) (U_line t₀) (m_avg t₀) c j +
          cPlus (U_line t₀) (U_line t₀) (m_avg t₀) c j = _
        rw [hm_avg0])).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    refine hsum.congr_deriv ?_
    have hNC : cMinus u₀ u₀ m₀ + cPlus u₀ u₀ m₀ = nonconsMatrix u₀ m₀ := by
      rw [add_comm]; exact hStruct.2.2 u₀ (mem_of_mem_nhds hΩ) m₀
    simp_rw [← Matrix.add_apply, hNC, Matrix.mulVec, dotProduct]
  have hTot : HasDerivAt (fun t => fluctTildeRed hVol dVolMinus dVolPlus u₀ (U_line t)
      (m_avg t) c)
      ((physFluxDotFDeriv u₀ m₀ U' c + physFluxDot u₀ m' c) +
        (nonconsMatrix u₀ m₀ *ᵥ U') c) t₀ := by
    have heq : (fun t => fluctTildeRed hVol dVolMinus dVolPlus u₀ (U_line t) (m_avg t) c) =
        fun t => H (u₀, U_line t, m_avg t) c +
          (dVolMinus u₀ (U_line t) (m_avg t) c - dVolPlus (U_line t) u₀ (m_avg t) c) := by
      ext t; simp only [fluctTildeRed_def, H, Pi.add_apply, Pi.sub_apply]; ring
    rw [heq]
    exact hH_deriv.add hNC_deriv
  rw [hTot.deriv, hPF_deriv.deriv]

private lemma contDiffOn_compact_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S K : Set E} (hSOpen : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    {m : ℕ} {f : E → F} (hf : ContDiffOn ℝ m f S) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ i ≤ m, ‖iteratedFDerivWithin ℝ i f S x‖ ≤ C := by
  have hEx : ∀ i : Fin (m + 1), ∃ B ≥ 0, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ i.1 f S x‖ ≤ B := fun i => by
    have hCont : ContinuousOn (iteratedFDerivWithin ℝ i.1 f S) K :=
      (hf.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast Nat.le_of_lt_succ i.isLt) hSOpen.uniqueDiffOn).mono hKS
    obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hCont
    exact ⟨max 0 B₀, le_max_left 0 B₀, fun x hx => (hB₀ x hx).trans (le_max_right 0 B₀)⟩
  let B : Fin (m + 1) → ℝ := fun i => Classical.choose (hEx i)
  refine ⟨∑ i : Fin (m + 1), B i,
    Finset.sum_nonneg fun i _ => (Classical.choose_spec (hEx i)).1, fun x hx i hi => ?_⟩
  let idx : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  exact ((Classical.choose_spec (hEx idx)).2 x hx).trans
    (Finset.single_le_sum (fun j _ => (Classical.choose_spec (hEx j)).1) (Finset.mem_univ idx))

private lemma norm_iteratedFDeriv_comp_affine_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m r : ℕ} (hr : r ≤ m) {f : (ℝ × ℝ) → F} (hf : ContDiff ℝ m f)
    (L_axis : ℝ →L[ℝ] ℝ × ℝ) (hL : ‖L_axis‖ ≤ 1) (offset : ℝ × ℝ) (t : ℝ) :
    ‖iteratedFDeriv ℝ r (fun s => f (L_axis s + offset)) t‖ ≤
      ‖iteratedFDeriv ℝ r f (L_axis t + offset)‖ := by
  let fShift : (ℝ × ℝ) → F := fun w => f (w + offset)
  have hfShift : ContDiff ℝ m fShift := hf.comp (contDiff_id.add contDiff_const)
  have hComp : iteratedFDeriv ℝ r (fShift ∘ L_axis) t =
      (iteratedFDeriv ℝ r fShift (L_axis t)).compContinuousLinearMap fun _ => L_axis :=
    L_axis.iteratedFDeriv_comp_right hfShift t (by exact_mod_cast hr)
  have hShift : iteratedFDeriv ℝ r fShift (L_axis t) = iteratedFDeriv ℝ r f (L_axis t + offset) :=
    iteratedFDeriv_comp_add_right r offset (L_axis t)
  change ‖iteratedFDeriv ℝ r (fShift ∘ L_axis) t‖ ≤ _
  rw [hComp, hShift]
  calc ‖(iteratedFDeriv ℝ r f (L_axis t + offset)).compContinuousLinearMap fun _ => L_axis‖
      ≤ ‖iteratedFDeriv ℝ r f (L_axis t + offset)‖ * ∏ _ : Fin r, ‖L_axis‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ r f (L_axis t + offset)‖ * 1 :=
        mul_le_mul_of_nonneg_left (by simp [pow_le_one₀ (norm_nonneg _) hL]) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ r f (L_axis t + offset)‖ := mul_one _

private lemma slice_fluctTildeRed_error_le
    {P : ℕ} (hP : 1 ≤ P)
    {U_phys K_phys : Set (Fin 2 → ℝ)} (hUOpen : IsOpen U_phys) (hKSub : K_phys ⊆ U_phys)
    {Ω W_open : Set (Fin 6 → ℝ)} (hWOpen : IsOpen W_open)
    {xMap : (ℝ × ℝ) → Fin 2 → ℝ} (hxCD : ContDiff ℝ (P + 2) xMap)
    {h_step C_x C_u C_F C_P : ℝ}
    (hh_pos : 0 < h_step) (hCu : 0 ≤ C_u) (hCF : 0 ≤ C_F)
    (hCP_trunc : ∀ g : ℝ → ℝ,
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ (P + 1) g y) →
      ∀ M ≥ 0, (∀ y ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv (P + 1) g y| ≤ M) →
      ∀ i : Fin (P + 1),
        |(gllDiffMatrix P *ᵥ nodalEval (gllRefNodes P) g) i - deriv g (gllRefNodes P i)| ≤
          C_P * M)
    {hVol dVolMinus dVolPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ}
    {cMinus cPlus : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ}
    {u : (Fin 2 → ℝ) → Fin 6 → ℝ}
    (huCD : ContDiffOn ℝ (P + 1) u U_phys) (huMem : ∀ x ∈ U_phys, u x ∈ W_open)
    (hFCD : ∀ c : Fin 6, ContDiffOn ℝ (P + 1) (fluctRedEval hVol cMinus cPlus c)
      (W_open ×ˢ W_open ×ˢ Set.univ))
    (hhVolHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      hVol uL uR (a • n) = a • hVol uL uR n)
    (hcMinusHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      cMinus uL uR (a • n) = a • cMinus uL uR n)
    (hcPlusHom : ∀ uL ∈ W_open, ∀ uR ∈ W_open, ∀ n : Fin 2 → ℝ, ∀ a : ℝ, 0 < a →
      cPlus uL uR (a • n) = a • cPlus uL uR n)
    (hStruct : StructuralMatrixCondition Ω dVolMinus dVolPlus cMinus cPlus)
    (huBound : ∀ x ∈ K_phys, ∀ i ≤ P + 1, ‖iteratedFDerivWithin ℝ i u U_phys x‖ ≤ C_u)
    (hFBound : ∀ c : Fin 6,
      ∀ p ∈ (u '' K_phys) ×ˢ (u '' K_phys) ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) (max 1 C_x),
      ∀ i ≤ P + 1,
        ‖iteratedFDerivWithin ℝ i (fluctRedEval hVol cMinus cPlus c)
          (W_open ×ˢ W_open ×ˢ Set.univ) p‖ ≤ C_F)
    (L_axis : ℝ →L[ℝ] ℝ × ℝ) (hL : ‖L_axis‖ ≤ 1) (offset : ℝ × ℝ)
    (hxAxisK : ∀ t ∈ Set.Icc (-1 : ℝ) 1, xMap (L_axis t + offset) ∈ K_phys)
    (hxAxisDer : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ r : ℕ, 1 ≤ r → r ≤ P + 2 →
      ‖iteratedFDeriv ℝ r xMap (L_axis t + offset)‖ ≤ C_x * h_step ^ r)
    (mCLM : ((ℝ × ℝ) →L[ℝ] Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) (hmCLM : ‖mCLM‖ ≤ 1)
    (i₀ : Fin (P + 1)) (c : Fin 6) :
    let axis : ℝ → ℝ × ℝ := fun t => L_axis t + offset
    let t₀ := gllRefNodes P i₀
    let mVec : ℝ × ℝ → Fin 2 → ℝ := fun p => mCLM (fderiv ℝ xMap p)
    let g : ℝ → ℝ := fun t =>
      fluctTildeRed hVol dVolMinus dVolPlus (u (xMap (axis t₀))) (u (xMap (axis t)))
        ((1 / 2 : ℝ) • (mVec (axis t₀) + mVec (axis t))) c
    |(gllDiffMatrix P *ᵥ nodalEval (gllRefNodes P) g) i₀ - deriv g t₀| ≤
      (C_P * ((P + 1)! : ℝ) * C_F * (max 1 (((P + 1)! : ℝ) * C_u) * max 1 C_x) ^ (P + 1)) *
        h_step ^ (P + 2) := by
  intro axis t₀ mVec g
  let K_x : ℝ := max 1 C_x
  have hKx1 : 1 ≤ K_x := le_max_left 1 C_x
  have hCxKx : C_x ≤ K_x := le_max_right 1 C_x
  let D_scale : ℝ := max 1 (((P + 1)! : ℝ) * C_u) * K_x
  have hKxD : K_x ≤ D_scale := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  let I_open : Set ℝ := {t : ℝ | xMap (axis t) ∈ U_phys}
  have hAxisCD : ContDiff ℝ (P + 2) axis := L_axis.contDiff.add contDiff_const
  have hXAxisCD : ContDiff ℝ (P + 2) (xMap ∘ axis) := hxCD.comp hAxisCD
  have hIOpen : IsOpen I_open := hUOpen.preimage (hxCD.continuous.comp hAxisCD.continuous)
  have htIcc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, t ∈ I_open := fun t ht => hKSub (hxAxisK t ht)
  have ht₀Icc : t₀ ∈ Set.Icc (-1 : ℝ) 1 := gllRefNodes_mem_Icc P i₀
  have ht₀Open : t₀ ∈ I_open := htIcc t₀ ht₀Icc
  let m_hat : ℝ → Fin 2 → ℝ := fun t => ((1 / 2 : ℝ) * h_step⁻¹) • (mVec (axis t₀) + mVec (axis t))
  have hdfCD : ContDiff ℝ (P + 1) (fderiv ℝ xMap) := hxCD.fderiv_right (by norm_cast)
  have hmVecAxisCD : ContDiff ℝ (P + 1) (mVec ∘ axis) :=
    mCLM.contDiff.comp (hdfCD.comp (hAxisCD.of_le (by norm_cast; omega)))
  have hmHatCD : ContDiff ℝ (P + 1) m_hat := (contDiff_const.add hmVecAxisCD).const_smul _
  have hXAxisBound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ r : ℕ, 1 ≤ r → r ≤ P + 2 →
      ‖iteratedFDeriv ℝ r (xMap ∘ axis) t‖ ≤ (K_x * h_step) ^ r := fun t ht r hr1 hr2 => by
    have hNorm := (norm_iteratedFDeriv_comp_affine_le hr2 hxCD L_axis hL offset t).trans
      (hxAxisDer t ht r hr1 hr2)
    calc ‖iteratedFDeriv ℝ r (xMap ∘ axis) t‖ ≤ C_x * h_step ^ r := hNorm
      _ ≤ K_x ^ r * h_step ^ r := mul_le_mul_of_nonneg_right
          (hCxKx.trans (le_self_pow₀ hKx1 (by omega))) (by positivity)
      _ = (K_x * h_step) ^ r := (mul_pow K_x h_step r).symm
  have hmVecNorm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖mVec (axis t)‖ ≤ K_x * h_step := fun t ht => by
    have h1 := hxAxisDer t ht 1 (by omega) (by omega); rw [pow_one] at h1
    calc ‖mVec (axis t)‖ ≤ ‖mCLM‖ * ‖fderiv ℝ xMap (axis t)‖ := mCLM.le_opNorm _
      _ ≤ 1 * ‖iteratedFDeriv ℝ 1 xMap (axis t)‖ := by
          rw [norm_iteratedFDeriv_one]; exact mul_le_mul_of_nonneg_right hmCLM (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 1 xMap (axis t)‖ := one_mul _
      _ ≤ K_x * h_step := h1.trans (mul_le_mul_of_nonneg_right hCxKx hh_pos.le)
  have hmHatBall : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      m_hat t ∈ Metric.closedBall (0 : Fin 2 → ℝ) K_x := fun t ht => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hSum : ‖mVec (axis t₀) + mVec (axis t)‖ ≤ 2 * (K_x * h_step) :=
      (norm_add_le _ _).trans (by linarith [hmVecNorm t₀ ht₀Icc, hmVecNorm t ht])
    calc ‖m_hat t‖ = ((1 / 2 : ℝ) * h_step⁻¹) * ‖mVec (axis t₀) + mVec (axis t)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ ((1 / 2 : ℝ) * h_step⁻¹) * (2 * (K_x * h_step)) :=
          mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = K_x := by field_simp [hh_pos.ne']
  have hmHatBound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ r : ℕ, 1 ≤ r → r ≤ P + 1 →
      ‖iteratedFDeriv ℝ r m_hat t‖ ≤ (K_x * h_step) ^ r := fun t ht r hr1 hr2 => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hmConstAt : ContDiffAt ℝ r (fun _ : ℝ => mVec (axis t₀)) t := contDiff_const.contDiffAt
    have hmAxisAt : ContDiffAt ℝ r (mVec ∘ axis) t :=
      (hmVecAxisCD.of_le (by exact_mod_cast hr2)).contDiffAt
    have hDerivEq : iteratedDeriv r m_hat t =
        ((1 / 2 : ℝ) * h_step⁻¹) • iteratedDeriv r (mVec ∘ axis) t := by
      change iteratedDeriv r (((1 / 2 : ℝ) * h_step⁻¹) •
        fun s => mVec (axis t₀) + (mVec ∘ axis) s) t = _
      rw [iteratedDeriv_const_smul (hmConstAt.add hmAxisAt),
        iteratedDeriv_fun_add hmConstAt hmAxisAt, iteratedDeriv_const,
        ite_eq_right_iff.mpr (fun h => absurd h (by omega)), zero_add]
    rw [hDerivEq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hAxisNorm : ‖iteratedFDeriv ℝ r (mVec ∘ axis) t‖ ≤ C_x * h_step ^ (r + 1) := by
      change ‖iteratedFDeriv ℝ r (mCLM ∘ (fderiv ℝ xMap ∘ axis)) t‖ ≤ _
      calc ‖iteratedFDeriv ℝ r (mCLM ∘ (fderiv ℝ xMap ∘ axis)) t‖
          ≤ ‖mCLM‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ xMap ∘ axis) t‖ :=
            mCLM.norm_iteratedFDeriv_comp_left
              ((hdfCD.comp (hAxisCD.of_le (by norm_cast; omega))).contDiffAt)
              (by exact_mod_cast hr2)
        _ ≤ 1 * ‖iteratedFDeriv ℝ (r + 1) xMap (axis t)‖ := mul_le_mul hmCLM
            (by rw [← norm_iteratedFDeriv_fderiv]
                exact norm_iteratedFDeriv_comp_affine_le hr2 hdfCD L_axis hL offset t)
            (norm_nonneg _) zero_le_one
        _ = ‖iteratedFDeriv ℝ (r + 1) xMap (axis t)‖ := one_mul _
        _ ≤ C_x * h_step ^ (r + 1) := hxAxisDer t ht (r + 1) (by omega) (by omega)
    calc ((1 / 2 : ℝ) * h_step⁻¹) * ‖iteratedFDeriv ℝ r (mVec ∘ axis) t‖
        ≤ ((1 / 2 : ℝ) * h_step⁻¹) * (C_x * h_step ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left hAxisNorm (by positivity)
      _ = ((1 / 2 : ℝ) * C_x) * h_step ^ r := by rw [pow_succ]; field_simp [hh_pos.ne']
      _ ≤ K_x * h_step ^ r := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ K_x ^ r * h_step ^ r := mul_le_mul_of_nonneg_right
          (le_self_pow₀ hKx1 (by omega)) (by positivity)
      _ = (K_x * h_step) ^ r := (mul_pow K_x h_step r).symm
  let u₁ : ℝ → Fin 6 → ℝ := u ∘ (xMap ∘ axis)
  have hu₁CD : ContDiffOn ℝ (P + 1) u₁ I_open :=
    huCD.comp (hXAxisCD.of_le (by norm_cast; omega)).contDiffOn fun _ ht => ht
  have hu₁Bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ r : ℕ, 1 ≤ r → r ≤ P + 1 →
      ‖iteratedFDerivWithin ℝ r u₁ I_open t‖ ≤ (D_scale * h_step) ^ r := fun t ht r hr1 hr2 => by
    have hComp : ‖iteratedFDerivWithin ℝ r u₁ I_open t‖ ≤
        (r ! : ℝ) * C_u * (K_x * h_step) ^ r := by
      refine norm_iteratedFDerivWithin_comp_le huCD
        (hXAxisCD.of_le (by norm_cast; omega)).contDiffOn (by exact_mod_cast hr2)
        hUOpen.uniqueDiffOn hIOpen.uniqueDiffOn (fun _ hs => hs) (htIcc t ht)
        (fun i hi => huBound _ (hxAxisK t ht) i (hi.trans hr2)) fun i hi1 hi2 => ?_
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hIOpen.uniqueDiffOn
        ((hXAxisCD.contDiffAt).of_le (by exact_mod_cast (hi2.trans (by omega)))) (htIcc t ht)]
      exact hXAxisBound t ht i hi1 (hi2.trans (by omega))
    have hFac : (r ! : ℝ) * C_u ≤ (max 1 (((P + 1)! : ℝ) * C_u)) ^ r :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hr2) hCu).trans
        ((le_max_right 1 _).trans (le_self_pow₀ (le_max_left 1 _) (by omega)))
    calc ‖iteratedFDerivWithin ℝ r u₁ I_open t‖ ≤ (r ! : ℝ) * C_u * (K_x * h_step) ^ r := hComp
      _ ≤ (max 1 (((P + 1)! : ℝ) * C_u)) ^ r * (K_x * h_step) ^ r :=
          mul_le_mul_of_nonneg_right hFac (by positivity)
      _ = (D_scale * h_step) ^ r := by rw [← mul_pow]; dsimp only [D_scale]; ring
  let Φ : ℝ → (Fin 6 → ℝ) × (Fin 6 → ℝ) × (Fin 2 → ℝ) :=
    fun t => (u (xMap (axis t₀)), u₁ t, m_hat t)
  have hPhiCD : ContDiffOn ℝ (P + 1) Φ I_open :=
    contDiffOn_const.prodMk (hu₁CD.prodMk hmHatCD.contDiffOn)
  have hPhiMaps : Set.MapsTo Φ I_open (W_open ×ˢ W_open ×ˢ Set.univ) :=
    fun _ ht => ⟨huMem _ ht₀Open, huMem _ ht, trivial⟩
  have hPhiBound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ r : ℕ, 1 ≤ r → r ≤ P + 1 →
      ‖iteratedFDerivWithin ℝ r Φ I_open t‖ ≤ (D_scale * h_step) ^ r := fun t ht r hr1 hr2 => by
    have hPhiAt : ContDiffAt ℝ r Φ t :=
      (hPhiCD.of_le (by exact_mod_cast hr2)).contDiffAt (hIOpen.mem_nhds (htIcc t ht))
    have hu₁At : ContDiffAt ℝ r u₁ t :=
      (hu₁CD.of_le (by exact_mod_cast hr2)).contDiffAt (hIOpen.mem_nhds (htIcc t ht))
    have hmAt : ContDiffAt ℝ r m_hat t := (hmHatCD.of_le (by exact_mod_cast hr2)).contDiffAt
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hIOpen.uniqueDiffOn hPhiAt (htIcc t ht),
      iteratedFDeriv_prodMk contDiff_const.contDiffAt (hu₁At.prodMk hmAt) (le_refl _),
      iteratedFDeriv_prodMk hu₁At hmAt (le_refl _), ContinuousMultilinearMap.opNorm_prod,
      ContinuousMultilinearMap.opNorm_prod, iteratedFDeriv_const_of_ne (by omega),
      Pi.zero_apply, norm_zero]
    have hmBound : ‖iteratedFDeriv ℝ r m_hat t‖ ≤ (D_scale * h_step) ^ r :=
      (hmHatBound t ht r hr1 hr2).trans
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hKxD hh_pos.le) r)
    refine max_le (by positivity) (max_le ?_ hmBound)
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv hIOpen.uniqueDiffOn hu₁At (htIcc t ht)]
    exact hu₁Bound t ht r hr1 hr2
  have hCompCD := (hFCD c).comp hPhiCD hPhiMaps
  have hCompDeriv : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ContDiffAt ℝ (P + 1) g y ∧
      |iteratedDeriv (P + 1) g y| ≤
        (((P + 1)! : ℝ) * C_F * D_scale ^ (P + 1)) * h_step ^ (P + 2) := fun y hy => by
    have hyOpen : y ∈ I_open := htIcc y hy
    have hEv : g =ᶠ[𝓝 y] fun s => h_step • (fluctRedEval hVol cMinus cPlus c ∘ Φ) s := by
      filter_upwards [hIOpen.mem_nhds hyOpen] with s hs
      have hSmulVec : (1 / 2 : ℝ) • (mVec (axis t₀) + mVec (axis s)) = h_step • m_hat s := by
        simp only [m_hat, smul_smul, mul_left_comm h_step (1 / 2 : ℝ) h_step⁻¹,
          mul_inv_cancel₀ hh_pos.ne', mul_one]
      have hRedC := congrFun (fluctTildeRed_smul_pos hStruct.1 hhVolHom hcMinusHom hcPlusHom
        (huMem _ ht₀Open) (huMem _ hs) (m_hat s) hh_pos) c
      have hEvalC := @fluctRedEval_eq hVol dVolMinus dVolPlus cMinus cPlus hStruct.1
        (u (xMap (axis t₀))) (u (xMap (axis s))) (m_hat s) c
      dsimp only [g, Φ, u₁, Function.comp_def] at hRedC hEvalC ⊢
      rw [hSmulVec, hRedC, Pi.smul_apply, ← hEvalC]
    have hCompAt := hCompCD.contDiffAt (hIOpen.mem_nhds hyOpen)
    refine ⟨(hCompAt.const_smul h_step).congr_of_eventuallyEq hEv, ?_⟩
    have hNormComp : ‖iteratedFDerivWithin ℝ (P + 1)
          (fluctRedEval hVol cMinus cPlus c ∘ Φ) I_open y‖ ≤
        ((P + 1)! : ℝ) * C_F * (D_scale * h_step) ^ (P + 1) :=
      norm_iteratedFDerivWithin_comp_le (hFCD c) hPhiCD (le_refl _)
        (hWOpen.prod (hWOpen.prod isOpen_univ)).uniqueDiffOn hIOpen.uniqueDiffOn hPhiMaps hyOpen
        (fun i hi => hFBound c (Φ y)
          ⟨⟨xMap (axis t₀), hxAxisK t₀ ht₀Icc, rfl⟩, ⟨xMap (axis y), hxAxisK y hy, rfl⟩,
            hmHatBall y hy⟩ i hi)
        (hPhiBound y hy)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hIOpen.uniqueDiffOn hCompAt hyOpen,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hNormComp
    rw [hEv.iteratedDeriv_eq,
      show (fun s => h_step • (fluctRedEval hVol cMinus cPlus c ∘ Φ) s) =
        h_step • (fluctRedEval hVol cMinus cPlus c ∘ Φ) from rfl,
      iteratedDeriv_const_smul hCompAt, smul_eq_mul, abs_mul, abs_of_pos hh_pos]
    calc h_step * |iteratedDeriv (P + 1) (fluctRedEval hVol cMinus cPlus c ∘ Φ) y|
        ≤ h_step * (((P + 1)! : ℝ) * C_F * (D_scale * h_step) ^ (P + 1)) :=
          mul_le_mul_of_nonneg_left hNormComp hh_pos.le
      _ = (((P + 1)! : ℝ) * C_F * D_scale ^ (P + 1)) * h_step ^ (P + 2) := by
          rw [mul_pow, pow_succ h_step (P + 1)]; ring
  refine (hCP_trunc g (fun y hy => (hCompDeriv y hy).1) _ (by positivity)
    (fun y hy => (hCompDeriv y hy).2) i₀).trans_eq (by ring)

/-- Theorem 3.1 (i) (`thm: HO accuracy and entropy inequality`, `main.tex:565–580, 614`):
High-order `O(h^P)` accuracy of the 2D curvilinear conservative-plus-nonconservative DGSEM volume
and spatial operators for `1 ≤ P`, consistent volume/boundary fluctuations
(`ConsistentFluctuations`), structural matrix decomposition (`StructuralMatrixCondition`), discrete
metric identities eq. (24), and smooth solutions `u` on a curved element family `xMap n`. -/
theorem dgsem_curvilinear_high_order_accuracy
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
    (hVol dVolMinus dVolPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ)
    (hBnd dBndMinus dBndPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ)
    (cMinus cPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ)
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
      let uPlus_n : QuadEdge → Fin (P + 1) → Fin 6 → ℝ :=
        fun e k => edgeState P U_n e k
      |(jac n i j)⁻¹ *
          dgsemVolumeFluctSum hVol dVolMinus dVolPlus U_n
            (normalAvgXi (metricXi n)) (normalAvgEta (metricEta n)) i j c -
          (physDivFlux u x_ij c + nonconsGrad u x_ij c)| ≤ C * |h n| ^ P ∧
      |(w n i * w n j * jac n i j)⁻¹ *
          dgsemSpatialResidual (w n) hVol dVolMinus dVolPlus hBnd dBndMinus
            (metricXi n) (metricEta n) (JEdge n) (nEdge n) U_n uPlus_n i j c -
          (physDivFlux u x_ij c + nonconsGrad u x_ij c)| ≤ C * |h n| ^ P := by
  obtain ⟨C_x, _, c_J, hcJ, hGeomEv⟩ := hxGeom
  obtain ⟨C_u, hCu, huBound⟩ := contDiffOn_compact_bound hUOpen hKCompact hKSub huCD
  let K_W : Set (Fin 6 → ℝ) := u '' K_phys
  let K_x : ℝ := max 1 C_x
  have hKWCompact : IsCompact K_W := hKCompact.image_of_continuousOn (huCD.continuousOn.mono hKSub)
  have hKWSub : K_W ⊆ W_open := by rintro _ ⟨x, hx, rfl⟩; exact huMem x (hKSub hx)
  have hFCD (c : Fin 6) : ContDiffOn ℝ (P + 1) (fluctRedEval hVol cMinus cPlus c)
      (W_open ×ˢ W_open ×ˢ Set.univ) := contDiffOn_fluctRedEval hfVolCD hcMinusCD hcPlusCD c
  have hFEx : ∀ c : Fin 6, ∃ B ≥ 0,
      ∀ p ∈ K_W ×ˢ K_W ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) K_x, ∀ i ≤ P + 1,
        ‖iteratedFDerivWithin ℝ i (fluctRedEval hVol cMinus cPlus c)
          (W_open ×ˢ W_open ×ˢ Set.univ) p‖ ≤ B := fun c =>
    contDiffOn_compact_bound (hWOpen.prod (hWOpen.prod isOpen_univ))
      (hKWCompact.prod (hKWCompact.prod (isCompact_closedBall 0 K_x)))
      (Set.prod_mono hKWSub (Set.prod_mono hKWSub (Set.subset_univ _))) (hFCD c)
  let B_F : Fin 6 → ℝ := fun c => Classical.choose (hFEx c)
  have hBF0 : ∀ c : Fin 6, 0 ≤ B_F c := fun c => (Classical.choose_spec (hFEx c)).1
  let C_F : ℝ := ∑ c : Fin 6, B_F c
  have hCF : 0 ≤ C_F := Finset.sum_nonneg fun c _ => hBF0 c
  have hFBound : ∀ c : Fin 6,
      ∀ p ∈ K_W ×ˢ K_W ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) K_x, ∀ i ≤ P + 1,
        ‖iteratedFDerivWithin ℝ i (fluctRedEval hVol cMinus cPlus c)
          (W_open ×ˢ W_open ×ˢ Set.univ) p‖ ≤ C_F := fun c p hp i hi =>
    ((Classical.choose_spec (hFEx c)).2 p hp i hi).trans
      (Finset.single_le_sum (fun d _ => hBF0 d) (Finset.mem_univ c))
  obtain ⟨C_P, hCP, hCP_trunc⟩ := gllDiffMatrix_truncation_le hP
  let C_slice : ℝ := C_P * ((P + 1)! : ℝ) * C_F * (max 1 (((P + 1)! : ℝ) * C_u) * K_x) ^ (P + 1)
  refine ⟨2 * C_slice / c_J, by positivity, ?_⟩
  refine (hxCD.and hGeomEv).mono fun n ⟨hxCD_n, hh_pos, hw_nz, hx_ref, hGeom, hMet20⟩ i j c => ?_
  dsimp only
  set ξ_i := gllRefNodes P i
  set η_j := gllRefNodes P j
  set x_ij := xMap n (ξ_i, η_j)
  set U_n : Fin (P + 1) → Fin (P + 1) → Fin 6 → ℝ :=
    fun a b => u (xMap n (gllRefNodes P a, gllRefNodes P b))
  set uPlus_n : QuadEdge → Fin (P + 1) → Fin 6 → ℝ := fun e k => edgeState P U_n e k
  have hξ_mem : ξ_i ∈ Set.Icc (-1 : ℝ) 1 := gllRefNodes_mem_Icc P i
  have hη_mem : η_j ∈ Set.Icc (-1 : ℝ) 1 := gllRefNodes_mem_Icc P j
  have hxij_U : x_ij ∈ U_phys := hKSub (hx_ref (ξ_i, η_j) ⟨hξ_mem, hη_mem⟩).1
  have huxij_W : u x_ij ∈ W_open := huMem x_ij hxij_U
  have huxij_Ω : Ω ∈ 𝓝 (u x_ij) := Filter.mem_of_superset (hWOpen.mem_nhds huxij_W) hWSub
  obtain ⟨hρ₀, hΓ₀⟩ := hWNz (u x_ij) huxij_W
  have hAbs_h : |h n| = h n := abs_of_pos hh_pos
  have hxAt2 : ContDiffAt ℝ 2 (xMap n) (ξ_i, η_j) :=
    (hxCD_n.of_le (by norm_cast; omega)).contDiffAt
  have hxDiff : DifferentiableAt ℝ (xMap n) (ξ_i, η_j) := hxAt2.differentiableAt two_ne_zero
  have hdfAt : DifferentiableAt ℝ (fderiv ℝ (xMap n)) (ξ_i, η_j) :=
    (hxAt2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have huDiff : DifferentiableAt ℝ u x_ij := ((huCD.of_le (by norm_cast; omega)).contDiffAt
    (hUOpen.mem_nhds hxij_U)).differentiableAt one_ne_zero
  have hXiAxis (t : ℝ) : ContinuousLinearMap.inl ℝ ℝ ℝ t + (0, η_j) = (t, η_j) := by ext <;> simp
  have hEtaAxis (t : ℝ) : ContinuousLinearMap.inr ℝ ℝ ℝ t + (ξ_i, 0) = (ξ_i, t) := by ext <;> simp
  let g_xi : ℝ → ℝ := fun t =>
    fluctTildeRed hVol dVolMinus dVolPlus (u x_ij) (u (xMap n (t, η_j)))
      ((1 / 2 : ℝ) • (covMetricXi (xMap n) (ξ_i, η_j) + covMetricXi (xMap n) (t, η_j))) c
  let g_eta : ℝ → ℝ := fun t =>
    fluctTildeRed hVol dVolMinus dVolPlus (u x_ij) (u (xMap n (ξ_i, t)))
      ((1 / 2 : ℝ) • (covMetricEta (xMap n) (ξ_i, η_j) + covMetricEta (xMap n) (ξ_i, t))) c
  have hXiBound : |(gllDiffMatrix P *ᵥ nodalEval (gllRefNodes P) g_xi) i - deriv g_xi ξ_i| ≤
      C_slice * |h n| ^ (P + 2) := by
    simpa only [hXiAxis, covMetricXiCLM_fderiv, hAbs_h] using
      slice_fluctTildeRed_error_le hP hUOpen hKSub hWOpen hxCD_n hh_pos hCu hCF
        hCP_trunc huCD huMem hFCD hhVolHom hcMinusHom hcPlusHom hStruct huBound hFBound
        (ContinuousLinearMap.inl ℝ ℝ ℝ) (ContinuousLinearMap.norm_inl ℝ ℝ ℝ).le (0, η_j)
        (fun t ht => by rw [hXiAxis t]; exact (hx_ref (t, η_j) ⟨ht, hη_mem⟩).1)
        (fun t ht r hr1 hr2 => by
          rw [hXiAxis t, ← hAbs_h]; exact (hx_ref (t, η_j) ⟨ht, hη_mem⟩).2 r hr1 hr2)
        covMetricXiCLM norm_covMetricXiCLM_le i c
  have hEtaBound : |(gllDiffMatrix P *ᵥ nodalEval (gllRefNodes P) g_eta) j - deriv g_eta η_j| ≤
      C_slice * |h n| ^ (P + 2) := by
    simpa only [hEtaAxis, covMetricEtaCLM_fderiv, hAbs_h] using
      slice_fluctTildeRed_error_le hP hUOpen hKSub hWOpen hxCD_n hh_pos hCu hCF
        hCP_trunc huCD huMem hFCD hhVolHom hcMinusHom hcPlusHom hStruct huBound hFBound
        (ContinuousLinearMap.inr ℝ ℝ ℝ) (ContinuousLinearMap.norm_inr ℝ ℝ ℝ).le (ξ_i, 0)
        (fun t ht => by rw [hEtaAxis t]; exact (hx_ref (ξ_i, t) ⟨hξ_mem, ht⟩).1)
        (fun t ht r hr1 hr2 => by
          rw [hEtaAxis t, ← hAbs_h]; exact (hx_ref (ξ_i, t) ⟨hξ_mem, ht⟩).2 r hr1 hr2)
        covMetricEtaCLM norm_covMetricEtaCLM_le j c
  have hXiDeriv : deriv g_xi ξ_i =
      deriv (fun t => physFluxDot (u (xMap n (t, η_j))) (covMetricXi (xMap n) (t, η_j)) c) ξ_i +
        (nonconsMatrix (u x_ij) (covMetricXi (xMap n) (ξ_i, η_j)) *ᵥ
          deriv (fun t => u (xMap n (t, η_j))) ξ_i) c := by
    have hU_line : HasDerivAt (fun t => u (xMap n (t, η_j)))
        (deriv (fun t => u (xMap n (t, η_j))) ξ_i) ξ_i := (huDiff.comp ξ_i
      (hxDiff.comp ξ_i (differentiableAt_id.prodMk (differentiableAt_const η_j)))).hasDerivAt
    have hmDiff : DifferentiableAt ℝ (fun t => covMetricXi (xMap n) (t, η_j)) ξ_i := by
      simpa [Function.comp_def, covMetricXiCLM_fderiv] using covMetricXiCLM.differentiableAt.comp
        ξ_i (hdfAt.comp ξ_i (differentiableAt_id.prodMk (differentiableAt_const η_j)))
    exact deriv_fluctTildeRed_slice hWOpen (hfVolCD.of_le (by norm_cast; omega))
      (hcMinusCD.of_le (by norm_cast; omega)) (hcPlusCD.of_le (by norm_cast; omega))
      hConsVol hStruct huxij_W huxij_Ω hρ₀ hΓ₀ hU_line hmDiff.hasDerivAt c
  have hEtaDeriv : deriv g_eta η_j =
      deriv (fun t => physFluxDot (u (xMap n (ξ_i, t))) (covMetricEta (xMap n) (ξ_i, t)) c) η_j +
        (nonconsMatrix (u x_ij) (covMetricEta (xMap n) (ξ_i, η_j)) *ᵥ
          deriv (fun t => u (xMap n (ξ_i, t))) η_j) c := by
    have hU_line : HasDerivAt (fun t => u (xMap n (ξ_i, t)))
        (deriv (fun t => u (xMap n (ξ_i, t))) η_j) η_j := (huDiff.comp η_j
      (hxDiff.comp η_j ((differentiableAt_const ξ_i).prodMk differentiableAt_id))).hasDerivAt
    have hmDiff : DifferentiableAt ℝ (fun t => covMetricEta (xMap n) (ξ_i, t)) η_j := by
      simpa [Function.comp_def, covMetricEtaCLM_fderiv] using covMetricEtaCLM.differentiableAt.comp
        η_j (hdfAt.comp η_j ((differentiableAt_const ξ_i).prodMk differentiableAt_id))
    exact deriv_fluctTildeRed_slice hWOpen (hfVolCD.of_le (by norm_cast; omega))
      (hcMinusCD.of_le (by norm_cast; omega)) (hcPlusCD.of_le (by norm_cast; omega))
      hConsVol hStruct huxij_W huxij_Ω hρ₀ hΓ₀ hU_line hmDiff.hasDerivAt c
  have hSumSplit :
      dgsemVolumeFluctSum hVol dVolMinus dVolPlus U_n
        (normalAvgXi (metricXi n)) (normalAvgEta (metricEta n)) i j c =
        (gllDiffMatrix P *ᵥ nodalEval (gllRefNodes P) g_xi) i +
          (gllDiffMatrix P *ᵥ nodalEval (gllRefNodes P) g_eta) j := by
    rw [dgsemVolumeFluctSum_eq_reduced hVol dVolMinus dVolPlus U_n _ _
      (eq_metId4nor (metricXi n) (metricEta n) hMet20) i j,
      dgsemVolumeFluctSumRed_def, Finset.sum_apply]
    simp_rw [Pi.add_apply]; rw [Finset.sum_add_distrib]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, nodalEval_apply]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by
        rw [normalAvgXi_apply, (hGeom i j).2.2.1, (hGeom k j).2.2.1]
    · exact Finset.sum_congr rfl fun k _ => by
        rw [normalAvgEta_apply, (hGeom i j).2.2.2, (hGeom i k).2.2.2]
  have hContSum : deriv g_xi ξ_i + deriv g_eta η_j =
      jac n i j * (physDivFlux u x_ij c + nonconsGrad u x_ij c) := by
    rw [hXiDeriv, hEtaDeriv, (hGeom i j).1]
    have hDiv := curvilinear_physDivFlux_eq hxAt2 huDiff hρ₀ hΓ₀ c
    have hNC := curvilinear_nonconsGrad_eq hxDiff huDiff c
    dsimp only [x_ij, ξ_i, η_j] at hDiv hNC ⊢; rw [Pi.add_apply] at hNC; linarith
  have hVolNumBound :
      |dgsemVolumeFluctSum hVol dVolMinus dVolPlus U_n
          (normalAvgXi (metricXi n)) (normalAvgEta (metricEta n)) i j c -
        jac n i j * (physDivFlux u x_ij c + nonconsGrad u x_ij c)| ≤
        (2 * C_slice) * |h n| ^ (P + 2) := by
    rw [hSumSplit, ← hContSum]
    set S₁ := (gllDiffMatrix P *ᵥ nodalEval (gllRefNodes P) g_xi) i
    set S₂ := (gllDiffMatrix P *ᵥ nodalEval (gllRefNodes P) g_eta) j
    rw [show (S₁ + S₂) - (deriv g_xi ξ_i + deriv g_eta η_j) =
      (S₁ - deriv g_xi ξ_i) + (S₂ - deriv g_eta η_j) from by ring]
    exact (abs_add_le _ _).trans (by linarith [hXiBound, hEtaBound])
  have hJacPos : 0 < c_J * |h n| ^ 2 := by positivity
  have hJacAbs : c_J * |h n| ^ 2 ≤ |jac n i j| := (hGeom i j).2.1
  have hJacNe : jac n i j ≠ 0 := abs_pos.mp (hJacPos.trans_le hJacAbs)
  have hMain1 :
      |(jac n i j)⁻¹ *
          dgsemVolumeFluctSum hVol dVolMinus dVolPlus U_n
            (normalAvgXi (metricXi n)) (normalAvgEta (metricEta n)) i j c -
          (physDivFlux u x_ij c + nonconsGrad u x_ij c)| ≤
        (2 * C_slice / c_J) * |h n| ^ P := by
    rw [show (jac n i j)⁻¹ * dgsemVolumeFluctSum hVol dVolMinus dVolPlus U_n
            (normalAvgXi (metricXi n)) (normalAvgEta (metricEta n)) i j c -
          (physDivFlux u x_ij c + nonconsGrad u x_ij c) =
        (jac n i j)⁻¹ * (dgsemVolumeFluctSum hVol dVolMinus dVolPlus U_n
            (normalAvgXi (metricXi n)) (normalAvgEta (metricEta n)) i j c -
          jac n i j * (physDivFlux u x_ij c + nonconsGrad u x_ij c)) by field_simp [hJacNe],
      abs_mul, abs_inv]
    calc |jac n i j|⁻¹ * |dgsemVolumeFluctSum hVol dVolMinus dVolPlus U_n
            (normalAvgXi (metricXi n)) (normalAvgEta (metricEta n)) i j c -
          jac n i j * (physDivFlux u x_ij c + nonconsGrad u x_ij c)|
        ≤ (c_J * |h n| ^ 2)⁻¹ * ((2 * C_slice) * |h n| ^ (P + 2)) :=
          mul_le_mul (inv_anti₀ hJacPos hJacAbs) hVolNumBound (abs_nonneg _) (by positivity)
      _ = (2 * C_slice / c_J) * |h n| ^ P := by rw [pow_add]; field_simp [hcJ.ne', hh_pos.ne']
  have hBndZero :
      ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        (phiEdge P e i j k * w n k * JEdge n e k) •
          fluctMinus hBnd dBndMinus (U_n i j) (uPlus_n e k) (nEdge n e k) = 0 := by
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hEdge : edgeNode P e k = (i, j)
    · have hUeq : uPlus_n e k = U_n i j := by dsimp only [uPlus_n]; rw [edgeState_apply, hEdge]
      rcases hConsBnd (U_n i j) (hWSub huxij_W) (nEdge n e k) with ⟨hh, hdM, _⟩
      rw [hUeq, fluctMinus_def, hh, hdM, sub_self, add_zero, smul_zero]
    · simp [phiEdge_apply, hEdge]
  have hResEq :
      (w n i * w n j * jac n i j)⁻¹ *
          dgsemSpatialResidual (w n) hVol dVolMinus dVolPlus hBnd dBndMinus
            (metricXi n) (metricEta n) (JEdge n) (nEdge n) U_n uPlus_n i j c =
        (jac n i j)⁻¹ *
          dgsemVolumeFluctSum hVol dVolMinus dVolPlus U_n
            (normalAvgXi (metricXi n)) (normalAvgEta (metricEta n)) i j c := by
    rw [dgsemSpatialResidual_def, hBndZero, add_zero, Pi.smul_apply, smul_eq_mul]
    field_simp [hw_nz i, hw_nz j, hJacNe]
  exact ⟨hMain1, hResEq ▸ hMain1⟩

/-- Corollary of Theorem 3.1 (i): Semi-discrete PDE truncation error `O(h^P)` for smooth
solutions `u(t, x)` satisfying `∂_t u(t₀, x) + ∇ · f(u(t₀, x)) + c(u(t₀, x)) ∇u(t₀, x) = 0`
on `K_phys`. -/
theorem dgsem_curvilinear_pde_truncation_error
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
    (hVol dVolMinus dVolPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ)
    (hBnd dBndMinus dBndPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ)
    (cMinus cPlus :
      (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ)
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
      let uPlus_n : QuadEdge → Fin (P + 1) → Fin 6 → ℝ :=
        fun e k => edgeState P U_n e k
      |deriv (fun t => u t x_ij c) t₀ +
        (w n i * w n j * jac n i j)⁻¹ *
          dgsemSpatialResidual (w n) hVol dVolMinus dVolPlus hBnd dBndMinus
            (metricXi n) (metricEta n) (JEdge n) (nEdge n) U_n uPlus_n i j c| ≤
        C * |h n| ^ P := by
  obtain ⟨C, hC, hAcc⟩ := dgsem_curvilinear_high_order_accuracy hP hUOpen hKCompact hKSub hWOpen
    hWSub hWNz xMap w jac metricXi metricEta JEdge nEdge hVol dVolMinus dVolPlus hBnd dBndMinus
    dBndPlus cMinus cPlus huCD huMem hfVolCD hcMinusCD hcPlusCD hhVolHom hcMinusHom hcPlusHom
    hConsVol hConsBnd hStruct hxCD hxGeom
  obtain ⟨_, _, _, _, hGeomEv⟩ := hxGeom
  refine ⟨C, hC, (hAcc.and hGeomEv).mono fun n ⟨hAcc_n, _, _, hx_ref, _, _⟩ i j c => ?_⟩
  dsimp only
  set x_ij := xMap n (gllRefNodes P i, gllRefNodes P j)
  set U_n : Fin (P + 1) → Fin (P + 1) → Fin 6 → ℝ :=
    fun a b => u t₀ (xMap n (gllRefNodes P a, gllRefNodes P b))
  have hxij_K : x_ij ∈ K_phys := (hx_ref (gllRefNodes P i, gllRefNodes P j)
    ⟨gllRefNodes_mem_Icc P i, gllRefNodes_mem_Icc P j⟩).1
  set R := (w n i * w n j * jac n i j)⁻¹ * dgsemSpatialResidual (w n) hVol dVolMinus dVolPlus
    hBnd dBndMinus (metricXi n) (metricEta n) (JEdge n) (nEdge n) U_n (edgeState P U_n) i j c
  have hDiff := (hAcc_n i j c).2
  rwa [show R - (physDivFlux (u t₀) x_ij c + nonconsGrad (u t₀) x_ij c) =
    deriv (fun t => u t x_ij c) t₀ + R from by linear_combination -hPDE x_ij hxij_K c] at hDiff

end

end Papers.arxiv_2203_11184
