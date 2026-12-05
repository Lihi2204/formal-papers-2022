module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Florian Dörfler, "Hybrid Angle
   Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids",
   arXiv:2203.12256 (v1), https://arxiv.org/abs/2203.12256. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12256.Instability

import PaperLib.Dynamics.Flow.UnstableStableNull
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interconnected Counterexample to the Unscaled Angle-Damping Threshold

This module constructs a concrete interconnected non-synchronous hybrid AC/DC power grid
(`paperCounterexample : HybridGrid 2 1`, with $n = 2 \in \mathbb{Z}_{>0}$ AC grids/ILCs,
$m = 1 \in \mathbb{Z}_{>0}$ DC transmission line, directed-graph signed incidence matrix
$B = [1, -1]^\top$, and distinct nominal AC frequencies $\omega_{\mathrm{r}} = (1, 2)$) showing
that the printed critical ILC angle gain `gammaMinPaper` in Eq. (11) of
A. Tayyebi and F. Dörfler, *Hybrid Angle Control and Almost Global Stability of Non-synchronous
Hybrid AC/DC Power Grids* (`arXiv:2203.12256v1`, line 423), which omits $1 / \eta_j$ in its third
term $\frac{1}{2 (D_j - D_{\mathrm{min}, j})}$, fails to guarantee Theorem 2 (global attractivity of
$\Omega^\star$), Corollary 1 (local asymptotic stability of $x_{\mathrm{s}}^\star$), and Theorem 3
(almost global asymptotic stability of $x_{\mathrm{s}}^\star$):

1. **Standing assumptions and thresholds**: with $\eta = (1/100, 1/100)$, $\gamma = (1/2, 1/2)$,
   $\mu = (1/2, 1/2)$, $v_{\mathrm{dc,r}} = (10, 10)$, $\delta_{\mathrm{r}} = (\pi / 2, \pi / 2)$,
   $D = (4, 4)$, $\omega_{\mathrm{r}} = (1, 2)$, $b = (4, 2)$, $L = C = L_{\mathrm{g}} = (1/5,
   1/10)$, $L_{\mathrm{dc}} = (1)$, $R_{\mathrm{dc}} = (30000)$, $B = [1, -1]^\top$, and balanced
   references (`IsRegulated`), we obtain $D_{\mathrm{min}, 0} = 236 / 221 < 4$,
   $D_{\mathrm{min}, 1} = 59 / 221 < 4$, $\gamma_{\mathrm{min,paper}, 0} = 52411789 / 114566400 <
   1/2$, and $\gamma_{\mathrm{min,paper}, 1} = 785813 / 1867008 < 1/2$ (`HasPaperStabilityCond`),
   whereas $\gamma_{\mathrm{min}, j} > 1/2$ (`¬ HasStabilityCond`).
2. **Block-diagonal Lyapunov-inertia witnesses across all $2^2 = 4$ equilibria**: at every lift
   $x^\star \in \text{liftedEquilibriumSet}$ ($\text{signVec} \in \{1, -1\}^2$), the $23 \times 23$
   Jacobian $A$ admits a symmetric operator $S = \mathrm{diag}(-1, S_0(\sigma_0), S_1(\sigma_1))$
   with $\langle S e_{\delta_0}, e_{\delta_0} \rangle \in \{5798, 863\} > 0$ and
   $\langle S A v, v \rangle \ge \lVert v \rVert^2$ for all $v \in \mathbb{R}^{23}$.
3. **Simultaneous refutation of Theorem 2, Corollary 1, and Theorem 3**: every equilibrium in
   `equilibriumSet` (including `desiredEquilibrium`) is Lyapunov unstable on `StateManifold 2 1`
   with Lebesgue-measure-zero region of attraction, and the set of initial states converging to
   `equilibriumSet` (`infDist → 0`) has Lebesgue measure zero while `StateManifold 2 1` has
   nonzero volume.

## Main declarations

* `HybridGrid.paperCounterexample`, `HybridGrid.paperCounterexample_refACVec`
* `HybridGrid.paperCounterexample_isRegulated`
* `HybridGrid.paperCounterexample_hasPaperStabilityCond`
* `HybridGrid.paperCounterexample_not_hasStabilityCond`
* `HybridGrid.paperCounterexample_not_lyapunovStable_of_mem_equilibriumSet`
* `HybridGrid.paperCounterexample_measure_stableSet_eq_zero_of_mem_equilibriumSet`
* `HybridGrid.paperCounterexample_not_lyapunovStable_desiredEquilibrium`
* `HybridGrid.paperCounterexample_measure_stableSet_desiredEquilibrium_eq_zero`
* `HybridGrid.paperCounterexample_measure_compl_stableSet_desiredEquilibrium_ne_zero`
* `HybridGrid.paperCounterexample_measure_attractingSet_equilibriumSet_eq_zero`
* `HybridGrid.paperCounterexample_measure_compl_attractingSet_equilibriumSet_ne_zero`
* `HybridGrid.exists_regulated_hasPaperStabilityCond_unstable_desiredEquilibrium`

## Source correspondence

* `main.tex` (`arXiv:2203.12256v1`), Section II (`main.tex` lines
  174, 249) and Section III.B:
  - Theorem 2 (Eq. (11), line 423), Corollary 1 (lines 661–666), and Theorem 3 (lines 673–675).
-/

public section

open Filter MeasureTheory Metric Real Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_12256

open scoped Papers.arxiv_2203_12256

namespace HybridGrid

section CounterexampleParams

private noncomputable def paperCounterexampleBase : HybridGrid 2 1 :=
  { J := fun _ ↦ 1, hJ := fun _ ↦ by norm_num
    Df := fun _ ↦ 2, hDf := fun _ ↦ by norm_num
    Dd := fun _ ↦ 2, hDd := fun _ ↦ by norm_num
    tauG := fun _ ↦ 1, htauG := fun _ ↦ by norm_num
    kappaG := fun _ ↦ 1, hkappaG := fun _ ↦ by norm_num
    Tr := fun _ ↦ 0
    omegaR := ![1, 2], homegaR := fun j ↦ by fin_cases j <;> norm_num
    b := ![4, 2], hb := fun j ↦ by fin_cases j <;> norm_num
    Lg := ![1 / 5, 1 / 10], hLg := fun j ↦ by fin_cases j <;> norm_num
    Rg := fun _ ↦ 1, hRg := fun _ ↦ by norm_num
    tauDc := fun _ ↦ 1, htauDc := fun _ ↦ by norm_num
    kappaDc := fun _ ↦ 1, hkappaDc := fun _ ↦ by norm_num
    iDcR := fun _ ↦ 0, vDcR := fun _ ↦ 10
    Cdc := fun _ ↦ 1, hCdc := fun _ ↦ by norm_num
    Gdc := fun _ ↦ 1, hGdc := fun _ ↦ by norm_num
    mu := fun _ ↦ 1 / 2, hmu_nonneg := fun _ ↦ by norm_num, hmu_le := fun _ ↦ by norm_num
    L := ![1 / 5, 1 / 10], hL := fun j ↦ by fin_cases j <;> norm_num
    R := fun _ ↦ 1, hR := fun _ ↦ by norm_num
    C := ![1 / 5, 1 / 10], hC := fun j ↦ by fin_cases j <;> norm_num
    G := fun _ ↦ 1, hG := fun _ ↦ by norm_num
    Ldc := ![1], hLdc := fun k ↦ by fin_cases k; norm_num
    Rdc := ![30000], hRdc := fun k ↦ by fin_cases k; norm_num
    B := Matrix.of ![![1], ![-1]]
    eta := fun _ ↦ 1 / 100, heta := fun _ ↦ by norm_num
    gamma := fun _ ↦ 1 / 2, hgamma := fun _ ↦ by norm_num
    deltaR := fun _ ↦ Real.pi / 2 }

/-- Concrete interconnected non-synchronous two-grid, one-DC-line hybrid AC/DC system
(`n = 2, m = 1`, `ω_r = ![1, 2]`, `B = ![![1], ![-1]]`, `η_j = 1/100`, `γ_j = 1/2`,
`δ_{r,j} = π / 2`) with balanced steady-state references, satisfying `IsRegulated` and
`HasPaperStabilityCond` while rendering every equilibrium in `equilibriumSet` unstable. -/
noncomputable def paperCounterexample : HybridGrid 2 1 :=
  paperCounterexampleBase.withBalancedReferences

@[simp] lemma paperCounterexample_J (j : Fin 2) : paperCounterexample.J j = 1 := by rfl
@[simp] lemma paperCounterexample_Df (j : Fin 2) : paperCounterexample.Df j = 2 := by rfl
@[simp] lemma paperCounterexample_Dd (j : Fin 2) : paperCounterexample.Dd j = 2 := by rfl
@[simp] lemma paperCounterexample_tauG (j : Fin 2) : paperCounterexample.tauG j = 1 := by rfl
@[simp] lemma paperCounterexample_kappaG (j : Fin 2) : paperCounterexample.kappaG j = 1 := by rfl
@[simp] lemma paperCounterexample_omegaR_zero : paperCounterexample.omegaR 0 = 1 := by rfl
@[simp] lemma paperCounterexample_omegaR_one : paperCounterexample.omegaR 1 = 2 := by rfl
@[simp] lemma paperCounterexample_b_zero : paperCounterexample.b 0 = 4 := by rfl
@[simp] lemma paperCounterexample_b_one : paperCounterexample.b 1 = 2 := by rfl
@[simp] lemma paperCounterexample_Lg_zero : paperCounterexample.Lg 0 = 1 / 5 := by rfl
@[simp] lemma paperCounterexample_Lg_one : paperCounterexample.Lg 1 = 1 / 10 := by rfl
@[simp] lemma paperCounterexample_Rg (j : Fin 2) : paperCounterexample.Rg j = 1 := by rfl
@[simp] lemma paperCounterexample_tauDc (j : Fin 2) : paperCounterexample.tauDc j = 1 := by rfl
@[simp] lemma paperCounterexample_kappaDc (j : Fin 2) :
    paperCounterexample.kappaDc j = 1 := by rfl
@[simp] lemma paperCounterexample_vDcR (j : Fin 2) : paperCounterexample.vDcR j = 10 := by rfl
@[simp] lemma paperCounterexample_Cdc (j : Fin 2) : paperCounterexample.Cdc j = 1 := by rfl
@[simp] lemma paperCounterexample_Gdc (j : Fin 2) : paperCounterexample.Gdc j = 1 := by rfl
@[simp] lemma paperCounterexample_mu (j : Fin 2) : paperCounterexample.mu j = 1 / 2 := by rfl
@[simp] lemma paperCounterexample_L_zero : paperCounterexample.L 0 = 1 / 5 := by rfl
@[simp] lemma paperCounterexample_L_one : paperCounterexample.L 1 = 1 / 10 := by rfl
@[simp] lemma paperCounterexample_R (j : Fin 2) : paperCounterexample.R j = 1 := by rfl
@[simp] lemma paperCounterexample_C_zero : paperCounterexample.C 0 = 1 / 5 := by rfl
@[simp] lemma paperCounterexample_C_one : paperCounterexample.C 1 = 1 / 10 := by rfl
@[simp] lemma paperCounterexample_G (j : Fin 2) : paperCounterexample.G j = 1 := by rfl
@[simp] lemma paperCounterexample_Ldc_zero : paperCounterexample.Ldc 0 = 1 := by rfl
@[simp] lemma paperCounterexample_Rdc_zero : paperCounterexample.Rdc 0 = 30000 := by rfl
@[simp] lemma paperCounterexample_B : paperCounterexample.B = Matrix.of ![![1], ![-1]] := by rfl
@[simp] lemma paperCounterexample_B_zero_zero : paperCounterexample.B 0 0 = 1 := by rfl
@[simp] lemma paperCounterexample_B_one_zero : paperCounterexample.B 1 0 = -1 := by rfl
@[simp] lemma paperCounterexample_eta (j : Fin 2) : paperCounterexample.eta j = 1 / 100 := by rfl
@[simp] lemma paperCounterexample_gamma (j : Fin 2) :
    paperCounterexample.gamma j = 1 / 2 := by rfl
@[simp] lemma paperCounterexample_deltaR (j : Fin 2) :
    paperCounterexample.deltaR j = Real.pi / 2 := by rfl

lemma paperCounterexample_omegaR_ne :
    paperCounterexample.omegaR 0 ≠ paperCounterexample.omegaR 1 := by
  rw [paperCounterexample_omegaR_zero, paperCounterexample_omegaR_one]
  norm_num

/-- `paperCounterexample` satisfies the frequency and DC-voltage regulation condition
`IsRegulated`. -/
theorem paperCounterexample_isRegulated : paperCounterexample.IsRegulated := by
  exact withBalancedReferences_isRegulated paperCounterexampleBase

attribute [local irreducible] paperCounterexample

@[simp] lemma paperCounterexample_D (j : Fin 2) : paperCounterexample.D j = 4 := by
  rw [D_def, paperCounterexample_Df, paperCounterexample_Dd]; norm_num

/-- Explicit rational evaluation of the steady-state AC filter and line state
`(i_j^\star, v_j^\star, i_{\mathrm{g}, j}^\star)` for both grids `j ∈ {0, 1}` of
`paperCounterexample`. -/
theorem paperCounterexample_refACVec (j : Fin 2) :
    paperCounterexample.refACVec j = fun ab ↦ match ab with
      | (0, 0) => -1475 / 884 | (0, 1) => 625 / 221
      | (1, 0) => 75 / 68 | (1, 1) => 125 / 68
      | (2, 0) => -2775 / 884 | (2, 1) => 535 / 442 := by
  fin_cases j <;>
  · refine paperCounterexample.refACVec_eq_of_mulVec _ ?_
    ext ⟨r, a⟩
    fin_cases r <;> fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_two] <;> norm_num

/-- Exact rational value `DMin 0 = 236 / 221` for converter `0` of `paperCounterexample`. -/
theorem paperCounterexample_DMin_zero : paperCounterexample.DMin 0 = 236 / 221 := by
  rw [DMin_def]
  simp only [vec2SqNorm_apply, iStar_apply, vStar_apply, iGridStar_apply,
    paperCounterexample_refACVec, paperCounterexample_L_zero, paperCounterexample_R,
    paperCounterexample_C_zero, paperCounterexample_G, paperCounterexample_Lg_zero,
    paperCounterexample_Rg]
  norm_num

/-- Exact rational value `DMin 1 = 59 / 221` for converter `1` of `paperCounterexample`. -/
theorem paperCounterexample_DMin_one : paperCounterexample.DMin 1 = 59 / 221 := by
  rw [DMin_def]
  simp only [vec2SqNorm_apply, iStar_apply, vStar_apply, iGridStar_apply,
    paperCounterexample_refACVec, paperCounterexample_L_one, paperCounterexample_R,
    paperCounterexample_C_one, paperCounterexample_G, paperCounterexample_Lg_one,
    paperCounterexample_Rg]
  norm_num

/-- Exact rational value `gammaMinPaper 0 = 52411789 / 114566400` for converter `0`. -/
theorem paperCounterexample_gammaMinPaper_zero :
    paperCounterexample.gammaMinPaper 0 = 52411789 / 114566400 := by
  rw [gammaMinPaper_def, paperCounterexample_DMin_zero, paperCounterexample_D]
  simp only [vec2SqNorm_apply, iStar_apply, paperCounterexample_refACVec, paperCounterexample_eta,
    paperCounterexample_mu, paperCounterexample_Gdc, paperCounterexample_vDcR,
    paperCounterexample_R]
  norm_num

/-- Exact rational value `gammaMinPaper 1 = 785813 / 1867008` for converter `1`. -/
theorem paperCounterexample_gammaMinPaper_one :
    paperCounterexample.gammaMinPaper 1 = 785813 / 1867008 := by
  rw [gammaMinPaper_def, paperCounterexample_DMin_one, paperCounterexample_D]
  simp only [vec2SqNorm_apply, iStar_apply, paperCounterexample_refACVec, paperCounterexample_eta,
    paperCounterexample_mu, paperCounterexample_Gdc, paperCounterexample_vDcR,
    paperCounterexample_R]
  norm_num

/-- Exact rational value `gammaMin 0 = 1986515389 / 114566400` for converter `0`. -/
theorem paperCounterexample_gammaMin_zero :
    paperCounterexample.gammaMin 0 = 1986515389 / 114566400 := by
  rw [gammaMin_def, paperCounterexample_DMin_zero, paperCounterexample_D]
  simp only [vec2SqNorm_apply, iStar_apply, paperCounterexample_refACVec, paperCounterexample_eta,
    paperCounterexample_mu, paperCounterexample_Gdc, paperCounterexample_vDcR,
    paperCounterexample_R]
  norm_num

/-- Exact rational value `gammaMin 1 = 638558477 / 46675200` for converter `1`. -/
theorem paperCounterexample_gammaMin_one :
    paperCounterexample.gammaMin 1 = 638558477 / 46675200 := by
  rw [gammaMin_def, paperCounterexample_DMin_one, paperCounterexample_D]
  simp only [vec2SqNorm_apply, iStar_apply, paperCounterexample_refACVec, paperCounterexample_eta,
    paperCounterexample_mu, paperCounterexample_Gdc, paperCounterexample_vDcR,
    paperCounterexample_R]
  norm_num

/-- `paperCounterexample` strictly satisfies the printed unscaled decentralized condition
`HasPaperStabilityCond` at both converters (`j = 0` and `j = 1`). -/
theorem paperCounterexample_hasPaperStabilityCond :
    paperCounterexample.HasPaperStabilityCond := by
  rw [hasPaperStabilityCond_iff]
  intro j
  fin_cases j <;> dsimp
  · rw [paperCounterexample_DMin_zero, paperCounterexample_D,
      paperCounterexample_gammaMinPaper_zero, paperCounterexample_gamma]
    constructor <;> norm_num
  · rw [paperCounterexample_DMin_one, paperCounterexample_D,
      paperCounterexample_gammaMinPaper_one, paperCounterexample_gamma]
    constructor <;> norm_num

/-- `paperCounterexample` violates the repaired Schur-complement stability condition
`HasStabilityCond`, since `gammaMin 0 = 1986515389 / 114566400 > 1 / 2 = gamma 0`. -/
theorem paperCounterexample_not_hasStabilityCond :
    ¬ paperCounterexample.HasStabilityCond := by
  rw [hasStabilityCond_iff]
  intro h
  have h0 := (h 0).2
  rw [paperCounterexample_gammaMin_zero, paperCounterexample_gamma] at h0
  norm_num at h0

end CounterexampleParams

section IntegerLyapunovForm

private def fin11ToFullIdx (node : Fin 2) : Fin 11 → FullIdx 2 1
  | 0 => Sum.inl node
  | 1 => Sum.inr (.iDcG node)
  | 2 => Sum.inr (.vDc node)
  | 3 => Sum.inr (.iFilt node 0)
  | 4 => Sum.inr (.iFilt node 1)
  | 5 => Sum.inr (.vFilt node 0)
  | 6 => Sum.inr (.vFilt node 1)
  | 7 => Sum.inr (.iGrid node 0)
  | 8 => Sum.inr (.iGrid node 1)
  | 9 => Sum.inr (.omegaG node)
  | 10 => Sum.inr (.Tm node)

private def fullIdxToDecomp : FullIdx 2 1 → Unit ⊕ (Fin 2 × Fin 11)
  | Sum.inl j => Sum.inr (j, 0)
  | Sum.inr (.iDcN _) => Sum.inl ()
  | Sum.inr (.iDcG j) => Sum.inr (j, 1)
  | Sum.inr (.vDc j) => Sum.inr (j, 2)
  | Sum.inr (.iFilt j a) => Sum.inr (j, if a = 0 then 3 else 4)
  | Sum.inr (.vFilt j a) => Sum.inr (j, if a = 0 then 5 else 6)
  | Sum.inr (.iGrid j a) => Sum.inr (j, if a = 0 then 7 else 8)
  | Sum.inr (.omegaG j) => Sum.inr (j, 9)
  | Sum.inr (.Tm j) => Sum.inr (j, 10)

private def decompToFullIdx : Unit ⊕ (Fin 2 × Fin 11) → FullIdx 2 1
  | Sum.inl () => Sum.inr (.iDcN 0)
  | Sum.inr (node, p) => fin11ToFullIdx node p

private def fullIdxDecompEquiv : FullIdx 2 1 ≃ Unit ⊕ (Fin 2 × Fin 11) where
  toFun := fullIdxToDecomp
  invFun := decompToFullIdx
  left_inv := fun idx ↦ by
    rcases idx with j | idx
    · fin_cases j <;> rfl
    · cases idx with
      | iDcN k => fin_cases k; rfl
      | iDcG j => fin_cases j <;> rfl
      | vDc j => fin_cases j <;> rfl
      | iFilt j a => fin_cases j <;> fin_cases a <;> rfl
      | vFilt j a => fin_cases j <;> fin_cases a <;> rfl
      | iGrid j a => fin_cases j <;> fin_cases a <;> rfl
      | omegaG j => fin_cases j <;> rfl
      | Tm j => fin_cases j <;> rfl
  right_inv := fun x ↦ by
    rcases x with ⟨⟩ | ⟨node, p⟩
    · rfl
    · fin_cases node <;> fin_cases p <;> rfl

private lemma sum_fullIdx_decomp (f : FullIdx 2 1 → ℝ) :
    (∑ idx : FullIdx 2 1, f idx) =
      f (Sum.inr (.iDcN 0)) +
        (∑ p : Fin 11, f (fin11ToFullIdx 0 p)) +
        (∑ p : Fin 11, f (fin11ToFullIdx 1 p)) := by
  rw [← fullIdxDecompEquiv.symm.sum_comp, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, Fintype.sum_prod_type, Fin.sum_univ_two]
  dsimp only [fullIdxDecompEquiv, Equiv.coe_fn_symm_mk, decompToFullIdx]
  ring

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    (∑ j : Fin 11, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) = _
  ring

private def nodeJacNat (node : Fin 2) (posSign : Bool) (i j : ℕ) : ℤ :=
  let s00 : ℤ := if posSign then -11050 else 11050
  let w : ℤ := if node = 0 then 44200 else 88400
  let linv : ℤ := if node = 0 then 221000 else 442000
  let m0 : ℤ := if node = 0 then -1105000 else -2210000
  let m2 : ℤ := if node = 0 then 110500 else 221000
  let b9 : ℤ := if node = 0 then 176800 else 88400
  match i with
  | 0 => match j with | 0 => s00 | 2 => 442 | 9 => -44200 | _ => 0
  | 1 => match j with | 1 => -44200 | 2 => -44200 | _ => 0
  | 2 => match j with | 0 => -36875 | 1 => 44200 | 2 => -44200 | 4 => -22100 | _ => 0
  | 3 => match j with
    | 0 => m0 | 3 => -linv | 4 => -w | 5 => -linv | 9 => -125000 | _ => 0
  | 4 => match j with
    | 2 => m2 | 3 => w | 4 => -linv | 6 => -linv | 9 => -73750 | _ => 0
  | 5 => match j with
    | 3 => linv | 5 => -linv | 6 => -w | 7 => -linv | 9 => -81250 | _ => 0
  | 6 => match j with
    | 4 => linv | 5 => w | 6 => -linv | 8 => -linv | 9 => 48750 | _ => 0
  | 7 => match j with | 5 => linv | 7 => -linv | 8 => -w | 9 => -937500 | _ => 0
  | 8 => match j with | 6 => linv | 7 => w | 8 => -linv | 9 => -138750 | _ => 0
  | 9 => match j with | 7 => b9 | 9 => -176800 | 10 => 44200 | _ => 0
  | 10 => match j with | 9 => -44200 | 10 => -44200 | _ => 0
  | _ => 0

private def nodeJacZ (node : Fin 2) (posSign : Bool) (i j : Fin 11) : ℤ :=
  nodeJacNat node posSign i.val j.val

private def nodeLyapUpperZ (node : Fin 2) (posSign : Bool) (i j : ℕ) : ℤ :=
  match node.val, posSign with
  | 0, true =>
    match i, j with
    | 0, 0 => 5798 | 0, 1 => 85 | 0, 2 => 77 | 0, 3 => -63 | 0, 4 => 23 | 0, 5 => -112
    | 0, 6 => 17 | 0, 7 => -175 | 0, 8 => 18 | 0, 9 => -355 | 0, 10 => -405 | 1, 1 => -49
    | 1, 7 => -3 | 1, 9 => -5 | 1, 10 => -5 | 2, 2 => -49 | 2, 7 => -2 | 2, 9 => -5
    | 2, 10 => -4 | 3, 3 => -8 | 3, 5 => 2 | 3, 7 => 3 | 3, 9 => 5 | 3, 10 => 6 | 4, 4 => -10
    | 4, 10 => -2 | 5, 5 => -8 | 5, 7 => 4 | 5, 9 => 8 | 5, 10 => 7 | 6, 6 => -10 | 6, 9 => -2
    | 7, 7 => -3 | 7, 9 => 14 | 7, 10 => 13 | 8, 8 => -10 | 9, 9 => -11 | 9, 10 => 24
    | 10, 10 => -26 | _, _ => 0
  | 0, false =>
    match i, j with
    | 0, 0 => 863 | 0, 1 => 37 | 0, 2 => 17 | 0, 3 => 6 | 0, 4 => 2 | 0, 5 => -32 | 0, 6 => 5
    | 0, 7 => -22 | 0, 9 => -60 | 0, 10 => -155 | 1, 1 => -40 | 1, 5 => -1 | 1, 7 => -1
    | 1, 9 => -2 | 1, 10 => -2 | 2, 2 => -40 | 2, 9 => -1 | 2, 10 => -1 | 3, 3 => -7
    | 3, 5 => 1 | 3, 7 => 1 | 3, 9 => 1 | 3, 10 => 2 | 4, 4 => -8 | 4, 9 => 1 | 5, 5 => -7
    | 5, 7 => 1 | 5, 9 => 3 | 5, 10 => 3 | 6, 6 => -8 | 6, 9 => -1 | 7, 7 => -6 | 7, 9 => 4
    | 7, 10 => 5 | 8, 8 => -8 | 8, 9 => 2 | 9, 9 => -22 | 9, 10 => 10 | 10, 10 => -30
    | _, _ => 0
  | 1, true =>
    match i, j with
    | 0, 0 => 8283 | 0, 1 => 127 | 0, 2 => 112 | 0, 3 => -45 | 0, 4 => 17 | 0, 5 => -84
    | 0, 6 => 13 | 0, 7 => -130 | 0, 8 => 13 | 0, 9 => -1067 | 0, 10 => -1235 | 1, 1 => -74
    | 1, 2 => 1 | 1, 3 => -1 | 1, 5 => -1 | 1, 7 => -2 | 1, 9 => -16 | 1, 10 => -14
    | 2, 2 => -74 | 2, 3 => -1 | 2, 5 => -1 | 2, 7 => -2 | 2, 9 => -13 | 2, 10 => -13
    | 3, 3 => -7 | 3, 5 => 1 | 3, 7 => 1 | 3, 9 => 10 | 3, 10 => 10 | 4, 4 => -7 | 4, 9 => -2
    | 4, 10 => -3 | 5, 5 => -7 | 5, 7 => 1 | 5, 9 => 11 | 5, 10 => 10 | 6, 6 => -7 | 6, 9 => -2
    | 6, 10 => -2 | 7, 7 => -5 | 7, 9 => 20 | 7, 10 => 20 | 8, 8 => -7 | 8, 10 => -2
    | 9, 9 => 92 | 9, 10 => 156 | 10, 10 => 81 | _, _ => 0
  | _, _ =>
    match i, j with
    | 0, 0 => 1248 | 0, 1 => 48 | 0, 2 => 20 | 0, 3 => 5 | 0, 4 => 1 | 0, 5 => -20 | 0, 6 => 3
    | 0, 7 => -14 | 0, 9 => -161 | 0, 10 => -414 | 1, 1 => -50 | 1, 7 => -1 | 1, 9 => -6
    | 1, 10 => -4 | 2, 2 => -50 | 2, 9 => -2 | 2, 10 => -3 | 3, 3 => -5 | 3, 9 => 2
    | 3, 10 => 3 | 4, 4 => -5 | 4, 10 => -1 | 5, 5 => -5 | 5, 9 => 3 | 5, 10 => 3 | 6, 6 => -5
    | 7, 7 => -4 | 7, 9 => 4 | 7, 10 => 6 | 8, 8 => -5 | 8, 9 => 1 | 8, 10 => -1 | 9, 9 => -10
    | 9, 10 => 51 | 10, 10 => 1 | _, _ => 0

private def nodeLyapZ (node : Fin 2) (posSign : Bool) (i j : Fin 11) : ℤ :=
  if i.val ≤ j.val then nodeLyapUpperZ node posSign i.val j.val
  else nodeLyapUpperZ node posSign j.val i.val

private lemma nodeLyapZ_symm :
    ∀ (node : Fin 2) (posSign : Bool) (i j : Fin 11),
      nodeLyapZ node posSign i j = nodeLyapZ node posSign j i := by
  decide

private lemma nodeLyapZ_zero_zero_pos :
    ∀ (posSign : Bool), (0 : ℤ) < nodeLyapZ 0 posSign 0 0 := by
  decide

private lemma nodeLyapZ_col2_sq_le :
    ∀ (node : Fin 2) (posSign : Bool),
      (∑ p : Fin 11, (nodeLyapZ node posSign p 2) ^ 2) ≤ if node = 0 then 9000 else 19000 := by
  decide

private def nodeSymScaledZ (node : Fin 2) (posSign : Bool) (i j : Fin 11) : ℤ :=
  ∑ k : Fin 11,
    (nodeLyapZ node posSign i k * nodeJacZ node posSign k j +
      nodeLyapZ node posSign j k * nodeJacZ node posSign k i)

private lemma nodeSymScaledZ_symm (node : Fin 2) (posSign : Bool) (i j : Fin 11) :
    nodeSymScaledZ node posSign i j = nodeSymScaledZ node posSign j i :=
  Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

private lemma nodeSymScaledZ_diag_dom :
    ∀ (node : Fin 2) (posSign : Bool) (i : Fin 11),
      (700000 : ℤ) + ∑ j : Fin 11, (if j = i then 0 else |nodeSymScaledZ node posSign i j|) ≤
        nodeSymScaledZ node posSign i i := by
  decide

private lemma pair_quad_lower (m a b : ℝ) :
    -(1 / 2 * |m| * (a ^ 2 + b ^ 2)) ≤ m * a * b := by
  have h1 : -(|m| * |a * b|) ≤ m * a * b := by
    simpa only [abs_mul, mul_assoc] using neg_abs_le (m * (a * b))
  have h2 : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  nlinarith [abs_nonneg m]

private lemma quadForm_ge_of_diag_dom {k : ℕ} {M : Fin k → Fin k → ℝ} {c : ℝ}
    (hsym : ∀ i j, M i j = M j i)
    (hdom : ∀ i : Fin k, c + ∑ j : Fin k, (if j = i then 0 else |M i j|) ≤ M i i)
    (x : Fin k → ℝ) :
    c * ∑ i : Fin k, x i ^ 2 ≤ ∑ i : Fin k, ∑ j : Fin k, M i j * x i * x j := by
  have hsplit : ∀ i : Fin k,
      M i i * x i ^ 2 -
        ∑ j : Fin k, (1 / 2) * (if j = i then 0 else |M i j|) * (x i ^ 2 + x j ^ 2) ≤
      ∑ j : Fin k, M i j * x i * x j := fun i ↦ by
    have hdiag : M i i * x i ^ 2 = ∑ j : Fin k, (if j = i then M i i * x i ^ 2 else 0) := by
      simp
    have hsum_eq : ∑ j : Fin k, M i j * x i * x j =
        (∑ j : Fin k, if j = i then M i i * x i ^ 2 else 0) +
          ∑ j : Fin k, if j = i then 0 else M i j * x i * x j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h <;> [subst h; skip] <;> ring
    rw [hsum_eq, ← hdiag, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    by_cases h : j = i
    · simp [h]
    · simpa [h] using pair_quad_lower (M i j) (x i) (x j)
  have hswap : (∑ i : Fin k, ∑ j : Fin k, (1 / 2) * (if j = i then 0 else |M i j|) * x j ^ 2) =
      ∑ i : Fin k, ∑ j : Fin k, (1 / 2) * (if j = i then 0 else |M i j|) * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, hsym j i]
  have hhalf : (∑ i : Fin k,
        ∑ j : Fin k, (1 / 2) * (if j = i then 0 else |M i j|) * (x i ^ 2 + x j ^ 2)) =
      ∑ i : Fin k, (∑ j : Fin k, if j = i then 0 else |M i j|) * x i ^ 2 := by
    have h1 : ∀ i : Fin k,
        (∑ j : Fin k, (1 / 2) * (if j = i then 0 else |M i j|) * (x i ^ 2 + x j ^ 2)) =
          (∑ j : Fin k, (1 / 2) * (if j = i then 0 else |M i j|) * x i ^ 2) +
            ∑ j : Fin k, (1 / 2) * (if j = i then 0 else |M i j|) * x j ^ 2 :=
      fun i ↦ by simp_rw [mul_add, Finset.sum_add_distrib]
    simp_rw [h1, Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc c * ∑ i : Fin k, x i ^ 2
      = ∑ i : Fin k, c * x i ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin k,
          (M i i - ∑ j : Fin k, if j = i then 0 else |M i j|) * x i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (by linarith [hdom i]) (sq_nonneg (x i))
    _ = ∑ i : Fin k,
          (M i i * x i ^ 2 -
            ∑ j : Fin k, (1 / 2) * (if j = i then 0 else |M i j|) * (x i ^ 2 + x j ^ 2)) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hhalf]
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, M i j * x i * x j := Finset.sum_le_sum fun i _ ↦ hsplit i

private noncomputable def counterexampleS (posSign : Fin 2 → Bool) :
    FullState 2 1 →L[ℝ] FullState 2 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun idx ↦
        match fullIdxToDecomp idx with
        | Sum.inl () => -v (Sum.inr (.iDcN 0))
        | Sum.inr (node, p) =>
            ∑ q : Fin 11, (nodeLyapZ node (posSign node) p q : ℝ) * v (fin11ToFullIdx node q)
      map_add' := fun u v ↦ by
        ext idx
        simp only [PiLp.add_apply]
        cases fullIdxToDecomp idx with
        | inl _ => dsimp; ring
        | inr _ => simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext idx
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        cases fullIdxToDecomp idx with
        | inl _ => dsimp; ring
        | inr np =>
          dsimp
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }

private lemma counterexampleS_apply_iDcN (posSign : Fin 2 → Bool) (v : FullState 2 1) :
    counterexampleS posSign v (Sum.inr (.iDcN 0)) = -v (Sum.inr (.iDcN 0)) := rfl

private lemma counterexampleS_apply_node (posSign : Fin 2 → Bool) (v : FullState 2 1)
    (node : Fin 2) (p : Fin 11) :
    counterexampleS posSign v (fin11ToFullIdx node p) =
      ∑ q : Fin 11, (nodeLyapZ node (posSign node) p q : ℝ) * v (fin11ToFullIdx node q) := by
  have h : fullIdxToDecomp (fin11ToFullIdx node p) = Sum.inr (node, p) :=
    fullIdxDecompEquiv.right_inv (Sum.inr (node, p))
  change (match fullIdxToDecomp (fin11ToFullIdx node p) with
    | Sum.inl () => -v (Sum.inr (.iDcN 0))
    | Sum.inr (n', p') =>
        ∑ q : Fin 11, (nodeLyapZ n' (posSign n') p' q : ℝ) * v (fin11ToFullIdx n' q)) = _
  rw [h]

private lemma isSymmetric_counterexampleS (posSign : Fin 2 → Bool) :
    (counterexampleS posSign : FullState 2 1 →ₗ[ℝ] FullState 2 1).IsSymmetric := by
  intro u v
  change ⟪counterexampleS posSign u, v⟫_ℝ = ⟪u, counterexampleS posSign v⟫_ℝ
  rw [PiLp.inner_apply, PiLp.inner_apply, sum_fullIdx_decomp, sum_fullIdx_decomp]
  have h_dc : ⟪counterexampleS posSign u (Sum.inr (.iDcN 0)), v (Sum.inr (.iDcN 0))⟫_ℝ =
      ⟪u (Sum.inr (.iDcN 0)), counterexampleS posSign v (Sum.inr (.iDcN 0))⟫_ℝ := by
    simp only [counterexampleS_apply_iDcN, Real.inner_apply]; ring
  have h_node : ∀ node : Fin 2,
      (∑ p : Fin 11,
        ⟪counterexampleS posSign u (fin11ToFullIdx node p), v (fin11ToFullIdx node p)⟫_ℝ) =
      (∑ p : Fin 11,
        ⟪u (fin11ToFullIdx node p), counterexampleS posSign v (fin11ToFullIdx node p)⟫_ℝ) :=
    fun node ↦ by
      simp_rw [Real.inner_apply, counterexampleS_apply_node, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [nodeLyapZ_symm node (posSign node) p q]; ring
  linarith [h_dc, h_node 0, h_node 1]

private lemma exists_inner_counterexampleS_pos (posSign : Fin 2 → Bool) :
    ∃ v₀ : FullState 2 1, 0 < ⟪counterexampleS posSign v₀, v₀⟫_ℝ := by
  let v₀ : FullState 2 1 := WithLp.toLp 2 fun idx ↦
    if fullIdxToDecomp idx = Sum.inr (0, 0) then 1 else 0
  refine ⟨v₀, ?_⟩
  have hv_dc : v₀ (Sum.inr (.iDcN 0)) = 0 := rfl
  have hv_0 : ∀ p : Fin 11, v₀ (fin11ToFullIdx 0 p) = if p = 0 then 1 else 0 := fun p ↦ by
    have h : fullIdxToDecomp (fin11ToFullIdx 0 p) = Sum.inr (0, p) :=
      fullIdxDecompEquiv.right_inv (Sum.inr (0, p))
    change (if fullIdxToDecomp (fin11ToFullIdx 0 p) = Sum.inr (0, 0) then (1 : ℝ) else 0) = _
    rw [h]; simp
  have hv_1 : ∀ p : Fin 11, v₀ (fin11ToFullIdx 1 p) = 0 := fun p ↦ by
    have h : fullIdxToDecomp (fin11ToFullIdx 1 p) = Sum.inr (1, p) :=
      fullIdxDecompEquiv.right_inv (Sum.inr (1, p))
    change (if fullIdxToDecomp (fin11ToFullIdx 1 p) = Sum.inr (0, 0) then (1 : ℝ) else 0) = 0
    rw [h]; simp
  rw [PiLp.inner_apply, sum_fullIdx_decomp]
  simp only [Real.inner_apply, hv_dc, mul_zero, hv_1, Finset.sum_const_zero, add_zero, zero_add]
  have hS0 : counterexampleS posSign v₀ (fin11ToFullIdx 0 0) =
      (nodeLyapZ 0 (posSign 0) 0 0 : ℝ) := by
    rw [counterexampleS_apply_node]
    simp [hv_0]
  have hsum : (∑ p : Fin 11,
      counterexampleS posSign v₀ (fin11ToFullIdx 0 p) * v₀ (fin11ToFullIdx 0 p)) =
      counterexampleS posSign v₀ (fin11ToFullIdx 0 0) := by
    simp [hv_0]
  rw [hsum, hS0]
  exact_mod_cast nodeLyapZ_zero_zero_pos (posSign 0)

private def signOfBool (b : Bool) : ℝ := if b then 1 else -1

private def nodeJacRowExpr (node : Fin 2) (posSign : Bool) (u : Fin 11 → ℝ) : Fin 11 → ℝ
  | 0 => (if posSign then -11050 else 11050) * u 0 + 442 * u 2 - 44200 * u 9
  | 1 => -44200 * u 1 - 44200 * u 2
  | 2 => -36875 * u 0 + 44200 * u 1 - 44200 * u 2 - 22100 * u 4
  | 3 => (if node = 0 then -1105000 else -2210000) * u 0 -
      (if node = 0 then 221000 else 442000) * u 3 -
      (if node = 0 then 44200 else 88400) * u 4 -
      (if node = 0 then 221000 else 442000) * u 5 - 125000 * u 9
  | 4 => (if node = 0 then 110500 else 221000) * u 2 +
      (if node = 0 then 44200 else 88400) * u 3 -
      (if node = 0 then 221000 else 442000) * u 4 -
      (if node = 0 then 221000 else 442000) * u 6 - 73750 * u 9
  | 5 => (if node = 0 then 221000 else 442000) * u 3 -
      (if node = 0 then 221000 else 442000) * u 5 -
      (if node = 0 then 44200 else 88400) * u 6 -
      (if node = 0 then 221000 else 442000) * u 7 - 81250 * u 9
  | 6 => (if node = 0 then 221000 else 442000) * u 4 +
      (if node = 0 then 44200 else 88400) * u 5 -
      (if node = 0 then 221000 else 442000) * u 6 -
      (if node = 0 then 221000 else 442000) * u 8 + 48750 * u 9
  | 7 => (if node = 0 then 221000 else 442000) * u 5 -
      (if node = 0 then 221000 else 442000) * u 7 -
      (if node = 0 then 44200 else 88400) * u 8 - 937500 * u 9
  | 8 => (if node = 0 then 221000 else 442000) * u 6 +
      (if node = 0 then 44200 else 88400) * u 7 -
      (if node = 0 then 221000 else 442000) * u 8 - 138750 * u 9
  | 9 => (if node = 0 then 176800 else 88400) * u 7 - 176800 * u 9 + 44200 * u 10
  | 10 => -44200 * u 9 - 44200 * u 10

private lemma sum_nodeJacZ_eq (node : Fin 2) (posSign : Bool) (u : Fin 11 → ℝ) (i : Fin 11) :
    (∑ j : Fin 11, (nodeJacZ node posSign i j : ℝ) * u j) = nodeJacRowExpr node posSign u i := by
  have hv0 : (0 : Fin 11).val = 0 := rfl; have hv1 : (1 : Fin 11).val = 1 := rfl
  have hv2 : (2 : Fin 11).val = 2 := rfl; have hv3 : (3 : Fin 11).val = 3 := rfl
  have hv4 : (4 : Fin 11).val = 4 := rfl; have hv5 : (5 : Fin 11).val = 5 := rfl
  have hv6 : (6 : Fin 11).val = 6 := rfl; have hv7 : (7 : Fin 11).val = 7 := rfl
  have hv8 : (8 : Fin 11).val = 8 := rfl; have hv9 : (9 : Fin 11).val = 9 := rfl
  have hv10 : (10 : Fin 11).val = 10 := rfl
  rw [sum_fin11]
  fin_cases node <;> cases posSign <;> fin_cases i <;>
  · dsimp only [nodeJacZ, nodeJacRowExpr]
    rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
    dsimp only [nodeJacNat]; push_cast; ring

private lemma jacobianAtEq_iDcN_eq (posSign : Fin 2 → Bool) (v : FullState 2 1) :
    paperCounterexample.jacobianAtEq (fun j ↦ signOfBool (posSign j)) v (Sum.inr (.iDcN 0)) =
      -(v (fin11ToFullIdx 0 2) - v (fin11ToFullIdx 1 2)) -
        30000 * v (Sum.inr (.iDcN 0)) := by
  dsimp only [fin11ToFullIdx]
  rw [jacobianAtEq_apply_iDcN, fJacobianAtEq_apply_iDcN, paperCounterexample_Ldc_zero,
    paperCounterexample_Rdc_zero]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
    paperCounterexample_B_zero_zero, paperCounterexample_B_one_zero, vDcOf_eq, iDcNOf_eq,
    nonAnglePart_apply]
  ring

private lemma jacobianAtEq_node_scaled_eq (posSign : Fin 2 → Bool) (v : FullState 2 1)
    (node : Fin 2) (i : Fin 11) :
    (44200 : ℝ) *
        (paperCounterexample.jacobianAtEq (fun j ↦ signOfBool (posSign j)) v
          (fin11ToFullIdx node i)) =
      (∑ q : Fin 11, (nodeJacZ node (posSign node) i q : ℝ) * v (fin11ToFullIdx node q)) +
        if i = 2 then (if node = 0 then 44200 else -44200) * v (Sum.inr (.iDcN 0)) else 0 := by
  rw [sum_nodeJacZ_eq]
  have hi0 : paperCounterexample.iStar node 0 = -1475 / 884 := by
    rw [iStar_apply, paperCounterexample_refACVec]
  have hi1 : paperCounterexample.iStar node 1 = 625 / 221 := by
    rw [iStar_apply, paperCounterexample_refACVec]
  have hv0 : paperCounterexample.vStar node 0 = 75 / 68 := by
    rw [vStar_apply, paperCounterexample_refACVec]
  have hv1 : paperCounterexample.vStar node 1 = 125 / 68 := by
    rw [vStar_apply, paperCounterexample_refACVec]
  have hg0 : paperCounterexample.iGridStar node 0 = -2775 / 884 := by
    rw [iGridStar_apply, paperCounterexample_refACVec]
  have hg1 : paperCounterexample.iGridStar node 1 = 535 / 442 := by
    rw [iGridStar_apply, paperCounterexample_refACVec]
  fin_cases i
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr, signOfBool]
    rw [jacobianAtEq_apply_inl, fJacobianAtEq_apply_inl, paperCounterexample_eta,
      paperCounterexample_gamma, deltaOf_eq, vDcOf_eq, omegaGOf_eq, nonAnglePart_apply,
      nonAnglePart_apply]
    cases posSign node <;> simp <;> ring
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr]
    rw [jacobianAtEq_apply_iDcG, fJacobianAtEq_apply_iDcG, paperCounterexample_tauDc,
      paperCounterexample_kappaDc, vDcOf_eq, iDcGOf_eq, nonAnglePart_apply, nonAnglePart_apply]
    simp; ring
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr]
    rw [jacobianAtEq_apply_vDc, fJacobianAtEq_apply_vDc, paperCounterexample_Cdc,
      paperCounterexample_Gdc]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, J2_zero_zero,
      J2_zero_one, J2_one_zero, J2_one_one, modVec_apply, rotVec_zero_idx, rotVec_one_idx,
      paperCounterexample_deltaR, Real.cos_pi_div_two, Real.sin_pi_div_two, paperCounterexample_mu,
      hi0, hi1, deltaOf_eq, iDcGOf_eq, iDcNOf_eq, vDcOf_eq, iFiltOf_eq, nonAnglePart_apply]
    fin_cases node <;> simp [paperCounterexample_B_zero_zero, paperCounterexample_B_one_zero] <;>
      ring
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr]
    rw [jacobianAtEq_apply_iFilt, fJacobianAtEq_apply_iFilt, paperCounterexample_R,
      paperCounterexample_vDcR]
    simp only [J2_mulVec_zero, modVec_apply, rotVec_zero_idx, rotVec_one_idx,
      paperCounterexample_deltaR, Real.cos_pi_div_two, Real.sin_pi_div_two, paperCounterexample_mu,
      hi1, deltaOf_eq, vDcOf_eq, iFiltOf_eq, omegaGOf_eq, vFiltOf_eq, nonAnglePart_apply]
    fin_cases node <;>
      simp [paperCounterexample_L_zero, paperCounterexample_L_one,
        paperCounterexample_omegaR_zero, paperCounterexample_omegaR_one] <;> ring
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr]
    rw [jacobianAtEq_apply_iFilt, fJacobianAtEq_apply_iFilt, paperCounterexample_R,
      paperCounterexample_vDcR]
    simp only [J2_mulVec_one, modVec_apply, rotVec_zero_idx, rotVec_one_idx,
      paperCounterexample_deltaR, Real.cos_pi_div_two, Real.sin_pi_div_two, paperCounterexample_mu,
      hi0, deltaOf_eq, vDcOf_eq, iFiltOf_eq, omegaGOf_eq, vFiltOf_eq, nonAnglePart_apply]
    fin_cases node <;>
      simp [paperCounterexample_L_zero, paperCounterexample_L_one,
        paperCounterexample_omegaR_zero, paperCounterexample_omegaR_one] <;> ring
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr]
    rw [jacobianAtEq_apply_vFilt, fJacobianAtEq_apply_vFilt, paperCounterexample_G]
    simp only [J2_mulVec_zero, hv1, iFiltOf_eq, vFiltOf_eq, omegaGOf_eq, iGridOf_eq,
      nonAnglePart_apply]
    fin_cases node <;>
      simp [paperCounterexample_C_zero, paperCounterexample_C_one,
        paperCounterexample_omegaR_zero, paperCounterexample_omegaR_one] <;> ring
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr]
    rw [jacobianAtEq_apply_vFilt, fJacobianAtEq_apply_vFilt, paperCounterexample_G]
    simp only [J2_mulVec_one, hv0, iFiltOf_eq, vFiltOf_eq, omegaGOf_eq, iGridOf_eq,
      nonAnglePart_apply]
    fin_cases node <;>
      simp [paperCounterexample_C_zero, paperCounterexample_C_one,
        paperCounterexample_omegaR_zero, paperCounterexample_omegaR_one] <;> ring
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr]
    rw [jacobianAtEq_apply_iGrid, fJacobianAtEq_apply_iGrid, paperCounterexample_Rg]
    simp only [J2_mulVec_zero, psiVec_zero, hg1, vFiltOf_eq, iGridOf_eq,
      omegaGOf_eq, nonAnglePart_apply]
    fin_cases node <;>
      simp [paperCounterexample_Lg_zero, paperCounterexample_Lg_one,
        paperCounterexample_omegaR_zero, paperCounterexample_omegaR_one,
        paperCounterexample_b_zero, paperCounterexample_b_one] <;> ring
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr]
    rw [jacobianAtEq_apply_iGrid, fJacobianAtEq_apply_iGrid, paperCounterexample_Rg]
    simp only [J2_mulVec_one, psiVec_one, hg0, vFiltOf_eq, iGridOf_eq, omegaGOf_eq,
      nonAnglePart_apply]
    fin_cases node <;>
      simp [paperCounterexample_Lg_zero, paperCounterexample_Lg_one,
        paperCounterexample_omegaR_zero, paperCounterexample_omegaR_one] <;> ring
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr]
    rw [jacobianAtEq_apply_omegaG, fJacobianAtEq_apply_omegaG, paperCounterexample_J,
      paperCounterexample_D]
    simp only [dotProduct, Fin.sum_univ_two, psiVec_zero, psiVec_one,
      TmOf_eq, omegaGOf_eq, iGridOf_eq, nonAnglePart_apply]
    fin_cases node <;> simp [paperCounterexample_b_zero, paperCounterexample_b_one] <;> ring
  · dsimp only [fin11ToFullIdx, nodeJacRowExpr]
    rw [jacobianAtEq_apply_Tm, fJacobianAtEq_apply_Tm, paperCounterexample_tauG,
      paperCounterexample_kappaG, omegaGOf_eq, TmOf_eq, nonAnglePart_apply, nonAnglePart_apply]
    simp; ring

private lemma singleNode_quad_bound (node : Fin 2) (b : Bool) (u : Fin 11 → ℝ) :
    (700000 / 44200 : ℝ) * (∑ p : Fin 11, u p ^ 2) ≤
      2 * ∑ p : Fin 11, u p *
        ∑ q : Fin 11,
          (∑ k : Fin 11, (nodeLyapZ node b p k : ℝ) * ((nodeJacZ node b k q : ℝ) / 44200)) *
            u q := by
  have hsymR : ∀ i j : Fin 11, (nodeSymScaledZ node b i j : ℝ) = (nodeSymScaledZ node b j i : ℝ) :=
    fun i j ↦ by exact_mod_cast nodeSymScaledZ_symm node b i j
  have hdomR : ∀ i : Fin 11,
      (700000 : ℝ) + ∑ j : Fin 11, (if j = i then 0 else |(nodeSymScaledZ node b i j : ℝ)|) ≤
        (nodeSymScaledZ node b i i : ℝ) := fun i ↦ by
    have hcast : ((700000 : ℤ) +
        ∑ j : Fin 11, (if j = i then 0 else |nodeSymScaledZ node b i j|) : ℝ) ≤
        (nodeSymScaledZ node b i i : ℝ) := by exact_mod_cast nodeSymScaledZ_diag_dom node b i
    simpa only [Int.cast_add, Int.cast_ofNat, Int.cast_sum, apply_ite Int.cast, Int.cast_zero,
      Int.cast_abs] using hcast
  have hq := quadForm_ge_of_diag_dom hsymR hdomR u
  have hident : (∑ i : Fin 11, ∑ j : Fin 11, (nodeSymScaledZ node b i j : ℝ) * u i * u j) =
      (44200 : ℝ) * (2 * ∑ p : Fin 11, u p *
        ∑ q : Fin 11,
          (∑ k : Fin 11, (nodeLyapZ node b p k : ℝ) * ((nodeJacZ node b k q : ℝ) / 44200)) *
            u q) := by
    have h1 : (44200 : ℝ) * (∑ p : Fin 11, u p *
        ∑ q : Fin 11,
          (∑ k : Fin 11, (nodeLyapZ node b p k : ℝ) * ((nodeJacZ node b k q : ℝ) / 44200)) *
            u q) =
        ∑ i : Fin 11, ∑ j : Fin 11,
          (∑ k : Fin 11, (nodeLyapZ node b i k : ℝ) * (nodeJacZ node b k j : ℝ)) * u i * u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiv : (44200 : ℝ) *
          (∑ k : Fin 11, (nodeLyapZ node b i k : ℝ) * ((nodeJacZ node b k j : ℝ) / 44200)) =
          ∑ k : Fin 11, (nodeLyapZ node b i k : ℝ) * (nodeJacZ node b k j : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      calc (44200 : ℝ) * (u i * ((∑ k : Fin 11, (nodeLyapZ node b i k : ℝ) *
              ((nodeJacZ node b k j : ℝ) / 44200)) * u j))
          = ((44200 : ℝ) * (∑ k : Fin 11, (nodeLyapZ node b i k : ℝ) *
              ((nodeJacZ node b k j : ℝ) / 44200))) * u i * u j := by ring
        _ = (∑ k : Fin 11, (nodeLyapZ node b i k : ℝ) * (nodeJacZ node b k j : ℝ)) * u i * u j := by
            rw [hdiv]
    have h2 : ∑ i : Fin 11, ∑ j : Fin 11,
          (∑ k : Fin 11, (nodeLyapZ node b i k : ℝ) * (nodeJacZ node b k j : ℝ)) * u i * u j =
        ∑ i : Fin 11, ∑ j : Fin 11,
          (∑ k : Fin 11, (nodeLyapZ node b j k : ℝ) * (nodeJacZ node b k i : ℝ)) * u i * u j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (∑ i : Fin 11, ∑ j : Fin 11, (nodeSymScaledZ node b i j : ℝ) * u i * u j) =
        (∑ i : Fin 11, ∑ j : Fin 11,
          (∑ k : Fin 11, (nodeLyapZ node b i k : ℝ) * (nodeJacZ node b k j : ℝ)) * u i * u j) +
        (∑ i : Fin 11, ∑ j : Fin 11,
          (∑ k : Fin 11, (nodeLyapZ node b j k : ℝ) * (nodeJacZ node b k i : ℝ)) * u i * u j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [nodeSymScaledZ]; push_cast; simp only [add_mul, Finset.sum_add_distrib]
    linarith [h1, h2, h3]
  linarith [hq, hident]

private lemma cross_sum_lower (node : Fin 2) (b : Bool) (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
    (z : ℝ) (u : Fin 11 → ℝ) :
    -((if node = 0 then (9000 : ℝ) else 19000) * z ^ 2 +
        (1 / 4 : ℝ) * ∑ p : Fin 11, u p ^ 2) ≤
      ∑ p : Fin 11, u p * ((nodeLyapZ node b p 2 : ℝ) * (sgn * z)) := by
  have hterm : ∀ p : Fin 11,
      -((nodeLyapZ node b p 2 : ℝ) ^ 2 * z ^ 2 + (1 / 4 : ℝ) * u p ^ 2) ≤
        u p * ((nodeLyapZ node b p 2 : ℝ) * (sgn * z)) := fun p ↦ by
    have hsq := sq_nonneg ((1 / 2 : ℝ) * u p + (nodeLyapZ node b p 2 : ℝ) * (sgn * z))
    have hs : ((nodeLyapZ node b p 2 : ℝ) * (sgn * z)) ^ 2 =
        (nodeLyapZ node b p 2 : ℝ) ^ 2 * z ^ 2 := by
      calc ((nodeLyapZ node b p 2 : ℝ) * (sgn * z)) ^ 2
          = (nodeLyapZ node b p 2 : ℝ) ^ 2 * sgn ^ 2 * z ^ 2 := by ring
        _ = (nodeLyapZ node b p 2 : ℝ) ^ 2 * z ^ 2 := by rw [hsgn, mul_one]
    nlinarith [hsq, hs]
  have hcol : (∑ p : Fin 11, (nodeLyapZ node b p 2 : ℝ) ^ 2) ≤
      if node = 0 then 9000 else 19000 := by
    have hZ := nodeLyapZ_col2_sq_le node b
    fin_cases node <;> exact_mod_cast hZ
  calc -((if node = 0 then (9000 : ℝ) else 19000) * z ^ 2 +
          (1 / 4 : ℝ) * ∑ p : Fin 11, u p ^ 2)
      ≤ -((∑ p : Fin 11, (nodeLyapZ node b p 2 : ℝ) ^ 2) * z ^ 2 +
            (1 / 4 : ℝ) * ∑ p : Fin 11, u p ^ 2) := by
          nlinarith [sq_nonneg z, hcol]
    _ = ∑ p : Fin 11, -((nodeLyapZ node b p 2 : ℝ) ^ 2 * z ^ 2 + (1 / 4 : ℝ) * u p ^ 2) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    _ ≤ ∑ p : Fin 11, u p * ((nodeLyapZ node b p 2 : ℝ) * (sgn * z)) :=
          Finset.sum_le_sum fun p _ ↦ hterm p

private lemma lyapunovForm_coercive_paperCounterexample (posSign : Fin 2 → Bool)
    (v : FullState 2 1) :
    (1 : ℝ) * ‖v‖ ^ 2 ≤
      ⟪counterexampleS posSign
        (paperCounterexample.jacobianAtEq (fun j ↦ signOfBool (posSign j)) v), v⟫_ℝ := by
  let Av := paperCounterexample.jacobianAtEq (fun j ↦ signOfBool (posSign j)) v
  let z : ℝ := v (Sum.inr (.iDcN 0))
  let u : Fin 2 → Fin 11 → ℝ := fun node p ↦ v (fin11ToFullIdx node p)
  have hnorm : ‖v‖ ^ 2 = z ^ 2 + (∑ p : Fin 11, u 0 p ^ 2) + (∑ p : Fin 11, u 1 p ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, sum_fullIdx_decomp]
    simp only [Real.norm_eq_abs, sq_abs, z, u]
  have hAv_node : ∀ (node : Fin 2) (k : Fin 11),
      Av (fin11ToFullIdx node k) =
        (∑ q : Fin 11, ((nodeJacZ node (posSign node) k q : ℝ) / 44200) * u node q) +
          if k = 2 then (if node = 0 then 1 else -1) * z else 0 := fun node k ↦ by
    have hsc := jacobianAtEq_node_scaled_eq posSign v node k
    have hmul : (44200 : ℝ) *
        ((∑ q : Fin 11, ((nodeJacZ node (posSign node) k q : ℝ) / 44200) * u node q) +
          if k = 2 then (if node = 0 then (1 : ℝ) else -1) * z else 0) =
        (∑ q : Fin 11, (nodeJacZ node (posSign node) k q : ℝ) * u node q) +
          if k = 2 then (if node = 0 then 44200 else -44200) * z else 0 := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun q _ ↦ by ring
      · split_ifs <;> ring
    dsimp only [Av, z, u] at hsc ⊢
    linarith [hsc, hmul]
  have hnode_piece : ∀ node : Fin 2,
      (∑ p : Fin 11, u node p * counterexampleS posSign Av (fin11ToFullIdx node p)) =
        (∑ p : Fin 11, u node p *
          ∑ q : Fin 11,
            (∑ k : Fin 11,
              (nodeLyapZ node (posSign node) p k : ℝ) *
                ((nodeJacZ node (posSign node) k q : ℝ) / 44200)) * u node q) +
        (∑ p : Fin 11, u node p *
          ((nodeLyapZ node (posSign node) p 2 : ℝ) * ((if node = 0 then 1 else -1) * z))) :=
    fun node ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [counterexampleS_apply_node]
      simp_rw [hAv_node node, mul_add, Finset.sum_add_distrib]
      have h1 : (∑ k : Fin 11, (nodeLyapZ node (posSign node) p k : ℝ) *
          ∑ q : Fin 11, ((nodeJacZ node (posSign node) k q : ℝ) / 44200) * u node q) =
          ∑ q : Fin 11,
            (∑ k : Fin 11,
              (nodeLyapZ node (posSign node) p k : ℝ) *
                ((nodeJacZ node (posSign node) k q : ℝ) / 44200)) * u node q := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : (∑ k : Fin 11, (nodeLyapZ node (posSign node) p k : ℝ) *
          (if k = 2 then (if node = 0 then (1 : ℝ) else -1) * z else 0)) =
          (nodeLyapZ node (posSign node) p 2 : ℝ) * ((if node = 0 then 1 else -1) * z) := by
        simp
      rw [h1, h2, mul_add]
  have hdc_piece : z * counterexampleS posSign Av (Sum.inr (.iDcN 0)) =
      30000 * z ^ 2 + z * u 0 2 - z * u 1 2 := by
    rw [counterexampleS_apply_iDcN]
    dsimp only [Av]
    rw [jacobianAtEq_iDcN_eq]
    dsimp only [z, u]; ring
  have hinner : ⟪counterexampleS posSign Av, v⟫_ℝ =
      z * counterexampleS posSign Av (Sum.inr (.iDcN 0)) +
        (∑ p : Fin 11, u 0 p * counterexampleS posSign Av (fin11ToFullIdx 0 p)) +
        (∑ p : Fin 11, u 1 p * counterexampleS posSign Av (fin11ToFullIdx 1 p)) := by
    rw [PiLp.inner_apply, sum_fullIdx_decomp]
    simp only [Real.inner_apply, z, u]
    have hcomm : ∀ node : Fin 2,
        (∑ x : Fin 11, counterexampleS posSign Av (fin11ToFullIdx node x) *
          v (fin11ToFullIdx node x)) =
        ∑ p : Fin 11, v (fin11ToFullIdx node p) *
          counterexampleS posSign Av (fin11ToFullIdx node p) := fun node ↦
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm 0, hcomm 1]; ring
  have hq0 := singleNode_quad_bound 0 (posSign 0) (u 0)
  have hq1 := singleNode_quad_bound 1 (posSign 1) (u 1)
  have hc0 := cross_sum_lower 0 (posSign 0) 1 (by norm_num) z (u 0)
  have hc1 := cross_sum_lower 1 (posSign 1) (-1) (by norm_num) z (u 1)
  have hu0_2 : u 0 2 ^ 2 ≤ ∑ p : Fin 11, u 0 p ^ 2 :=
    Finset.single_le_sum (fun p _ ↦ sq_nonneg (u 0 p)) (Finset.mem_univ 2)
  have hu1_2 : u 1 2 ^ 2 ≤ ∑ p : Fin 11, u 1 p ^ 2 :=
    Finset.single_le_sum (fun p _ ↦ sq_nonneg (u 1 p)) (Finset.mem_univ 2)
  have hz0 : -(1 / 2 * z ^ 2 + 1 / 2 * u 0 2 ^ 2) ≤ z * u 0 2 := by
    nlinarith [sq_nonneg (z + u 0 2)]
  have hz1 : -(1 / 2 * z ^ 2 + 1 / 2 * u 1 2 ^ 2) ≤ -(z * u 1 2) := by
    nlinarith [sq_nonneg (z - u 1 2)]
  have hz_nn : 0 ≤ z ^ 2 := sq_nonneg z
  have hu0_nn : 0 ≤ ∑ p : Fin 11, u 0 p ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg (u 0 p)
  have hu1_nn : 0 ≤ ∑ p : Fin 11, u 1 p ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg (u 1 p)
  have hn0 := hnode_piece 0
  have hn1 := hnode_piece 1
  simp only [↓reduceIte] at hn0 hc0
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hn1 hc1
  rw [hinner, hdc_piece, hn0, hn1, hnorm]
  linarith

end IntegerLyapunovForm

section InstabilityResults

private lemma exists_posSign_hasFDerivAt_of_mem_liftedEquilibriumSet {xStar : FullState 2 1}
    (hx : xStar ∈ paperCounterexample.liftedEquilibriumSet) :
    ∃ posSign : Fin 2 → Bool,
      paperCounterexample.vectorField xStar = 0 ∧
      HasFDerivAt paperCounterexample.vectorField
        (paperCounterexample.jacobianAtEq (fun j ↦ signOfBool (posSign j))) xStar := by
  have ⟨hk_ex, hy⟩ := hx
  choose k hk using hk_ex
  let posSign : Fin 2 → Bool := fun j ↦ decide (Even (k j))
  refine ⟨posSign,
    paperCounterexample.isEquilibrium_of_mem_liftedEquilibriumSet paperCounterexample_isRegulated
      hx,
    paperCounterexample.hasFDerivAt_vectorField_at_eq hk hy fun j ↦ ?_⟩
  dsimp only [posSign, signOfBool]
  by_cases hev : Even (k j)
  · simp [hev, hev.neg_one_zpow]
  · have hodd : Odd (k j) := Int.not_even_iff_odd.mp hev
    simp [hev, hodd.neg_one_zpow]

/-- **Lyapunov instability of every lifted equilibrium in `liftedEquilibriumSet`**: for
`paperCounterexample`, every `xStar ∈ paperCounterexample.liftedEquilibriumSet` is Lyapunov
unstable on `FullState 2 1`. -/
theorem paperCounterexample_not_lyapunovStable_of_mem_liftedEquilibriumSet
    {xStar : FullState 2 1} (hx : xStar ∈ paperCounterexample.liftedEquilibriumSet) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ x₀ ∈ ball xStar δ,
        ¬ ∃ γ : ℝ → FullState 2 1,
          IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
          γ 0 = x₀ ∧
          MapsTo γ (Ici 0) (closedBall xStar r) := by
  obtain ⟨posSign, hx0, hA⟩ := exists_posSign_hasFDerivAt_of_mem_liftedEquilibriumSet hx
  exact Dynamics.not_lyapunovStable_of_lyapunovForm
    (paperCounterexample.contDiff_vectorField 1).contDiffAt hx0 hA
    (isSymmetric_counterexampleS posSign) one_pos
    (lyapunovForm_coercive_paperCounterexample posSign)
    (exists_inner_counterexampleS_pos posSign)

/-- **Measure-zero basin of every lifted equilibrium in `liftedEquilibriumSet`**: for
`paperCounterexample`, every `xStar ∈ paperCounterexample.liftedEquilibriumSet` has a
Lebesgue-measure-zero region of attraction in `FullState 2 1`. -/
theorem paperCounterexample_measure_stableSet_eq_zero_of_mem_liftedEquilibriumSet
    {xStar : FullState 2 1} (hx : xStar ∈ paperCounterexample.liftedEquilibriumSet) :
    (volume : Measure (FullState 2 1))
      {x₀ : FullState 2 1 | ∃ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
        γ 0 = x₀ ∧
        Tendsto γ atTop (𝓝 xStar)} = 0 := by
  obtain ⟨posSign, hx0, hA⟩ := exists_posSign_hasFDerivAt_of_mem_liftedEquilibriumSet hx
  exact Dynamics.measure_stableSet_eq_zero_of_lyapunovForm
    volume (paperCounterexample.contDiff_vectorField 1) hx0 hA
    (isSymmetric_counterexampleS posSign) one_pos
    (lyapunovForm_coercive_paperCounterexample posSign)
    (exists_inner_counterexampleS_pos posSign)

/-- **Lyapunov instability of `liftedDesiredEquilibrium` for `paperCounterexample`**. -/
theorem paperCounterexample_not_lyapunovStable_liftedDesiredEquilibrium :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ x₀ ∈ ball paperCounterexample.liftedDesiredEquilibrium δ,
        ¬ ∃ γ : ℝ → FullState 2 1,
          IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
          γ 0 = x₀ ∧
          MapsTo γ (Ici 0) (closedBall paperCounterexample.liftedDesiredEquilibrium r) :=
  paperCounterexample_not_lyapunovStable_of_mem_liftedEquilibriumSet
    paperCounterexample.liftedDesiredEquilibrium_mem_liftedEquilibriumSet

/-- **Measure-zero basin of `liftedDesiredEquilibrium` for `paperCounterexample`**. -/
theorem paperCounterexample_measure_stableSet_liftedDesiredEquilibrium_eq_zero :
    (volume : Measure (FullState 2 1))
      {x₀ : FullState 2 1 | ∃ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
        γ 0 = x₀ ∧
        Tendsto γ atTop (𝓝 paperCounterexample.liftedDesiredEquilibrium)} = 0 :=
  paperCounterexample_measure_stableSet_eq_zero_of_mem_liftedEquilibriumSet
    paperCounterexample.liftedDesiredEquilibrium_mem_liftedEquilibriumSet

private lemma abs_lt_pi_of_continuousOn_mod_four_pi {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg0 : |g 0| < Real.pi)
    (hmod : ∀ t ≥ (0 : ℝ), ∃ m : ℤ, |g t - (m : ℝ) * (4 * Real.pi)| < Real.pi) :
    ∀ t ≥ (0 : ℝ), |g t| < Real.pi := by
  have hlt2pi : ∀ t ≥ (0 : ℝ), |g t| < 2 * Real.pi := fun t ht ↦ by
    by_contra hnot; push Not at hnot
    have hcont : ContinuousOn (fun s ↦ |g s|) (Icc 0 t) :=
      continuous_abs.comp_continuousOn (hg_cont.mono fun _ hr ↦ hr.1)
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht hcont ⟨by linarith [Real.pi_pos], hnot⟩
    obtain ⟨m, hm⟩ := hmod s hs.1
    rcases abs_eq (by positivity : 0 ≤ 2 * Real.pi) |>.mp hs_eq with hsign | hsign
    · have hm_lt : |(2 - 4 * (m : ℝ)) * Real.pi| < Real.pi := by
        convert hm using 2; rw [hsign]; ring
      rw [abs_mul, abs_of_pos Real.pi_pos] at hm_lt
      obtain ⟨_, _⟩ := abs_lt.mp (by exact_mod_cast (by nlinarith [Real.pi_pos] :
        |(2 : ℝ) - 4 * (m : ℝ)| < 1) : |2 - 4 * m| < 1)
      omega
    · have hm_lt : |(-2 - 4 * (m : ℝ)) * Real.pi| < Real.pi := by
        convert hm using 2; rw [hsign]; ring
      rw [abs_mul, abs_of_pos Real.pi_pos] at hm_lt
      obtain ⟨_, _⟩ := abs_lt.mp (by exact_mod_cast (by nlinarith [Real.pi_pos] :
        |(-2 : ℝ) - 4 * (m : ℝ)| < 1) : |-2 - 4 * m| < 1)
      omega
  intro t ht
  obtain ⟨m, hm⟩ := hmod t ht
  have hm_bd : |(m : ℝ) * (4 * Real.pi)| < 3 * Real.pi := by
    have h1 := abs_sub_abs_le_abs_sub ((m : ℝ) * (4 * Real.pi)) (g t)
    rw [abs_sub_comm] at h1; linarith [hlt2pi t ht, Real.pi_pos]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)] at hm_bd
  obtain ⟨_, _⟩ := abs_lt.mp (by exact_mod_cast (by nlinarith [Real.pi_pos] :
    |(m : ℝ)| < 1) : |m| < 1)
  have hm0 : m = 0 := by omega
  simpa [hm0] using hm

private lemma exists_mem_liftedEquilibriumSet_of_mem_equilibriumSet
    {zStar : StateManifold 2 1} (hz : zStar ∈ paperCounterexample.equilibriumSet) :
    ∃ xStar ∈ paperCounterexample.liftedEquilibriumSet, projectState xStar = zStar := by
  obtain ⟨δ, hδ, rfl⟩ := hz
  refine ⟨toFullState δ paperCounterexample.refNonAngleEq,
    ⟨fun j ↦ ?_, nonAnglePart_toFullState _ _⟩, rfl⟩
  rcases hδ j with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

/-- **Lyapunov instability of every equilibrium in `equilibriumSet` on `StateManifold 2 1`**:
for `paperCounterexample`, all $2^2 = 4$ equilibria in `equilibriumSet` are Lyapunov unstable on
the quotient state manifold `𝕄^2 × ℝ^{21}`. -/
theorem paperCounterexample_not_lyapunovStable_of_mem_equilibriumSet
    {zStar : StateManifold 2 1} (hz : zStar ∈ paperCounterexample.equilibriumSet) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z₀ ∈ ball zStar δ,
      ¬ ∃ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        MapsTo (fun t ↦ projectState (γ t)) (Ici 0) (closedBall zStar r) := by
  obtain ⟨xStar, hxStar, rfl⟩ := exists_mem_liftedEquilibriumSet_of_mem_equilibriumSet hz
  obtain ⟨r_full, hr_full, hinst⟩ :=
    paperCounterexample_not_lyapunovStable_of_mem_liftedEquilibriumSet hxStar
  let r : ℝ := min (r_full / Real.sqrt 3) (Real.pi / 2)
  have hr : 0 < r := lt_min (div_pos hr_full (Real.sqrt_pos.mpr (by norm_num)))
    (half_pos Real.pi_pos)
  refine ⟨r, hr, fun δ hδ ↦ ?_⟩
  obtain ⟨x₀, hx₀_ball, hx₀_no⟩ := hinst (min δ (Real.pi / 2)) (lt_min hδ (half_pos Real.pi_pos))
  refine ⟨projectState x₀, ?_, ?_⟩
  · rw [mem_ball]
    exact ((dist_projectState_le x₀ xStar).trans_lt
      (mem_ball.mp hx₀_ball)).trans_le (min_le_left _ _)
  · rintro ⟨γ, hγ_ic, hγ0_proj, hγ_maps⟩
    obtain ⟨k, hk⟩ := (projectState_eq_iff_exists_shiftAngle x₀ (γ 0)).mp hγ0_proj.symm
    let γ' : ℝ → FullState 2 1 := fun t ↦ shiftAngle k (γ t)
    have hγ'_ic : IsIntegralCurveOn γ' (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) :=
      paperCounterexample.isIntegralCurveOn_shiftAngle k hγ_ic
    have hγ'0 : γ' 0 = x₀ := hk.symm
    refine hx₀_no ⟨γ', hγ'_ic, hγ'0, fun t ht ↦ ?_⟩
    have ht_mem : projectState (γ' t) ∈ closedBall (projectState xStar) r := by
      simpa [γ', projectState_shiftAngle] using hγ_maps ht
    rw [mem_closedBall, dist_eq_norm]
    have hdist_ang : ∀ j : Fin 2, |deltaOf (γ' t) j - deltaOf xStar j| ≤ r := fun j ↦ by
      let g : ℝ → ℝ := fun s ↦ deltaOf (γ' s) j - deltaOf xStar j
      have hg_cont : ContinuousOn g (Ici 0) :=
        (((continuous_apply j).comp continuous_deltaOf).comp_continuousOn
          (fun s hs ↦ (hγ'_ic s hs).continuousWithinAt)).sub continuousOn_const
      have hg0 : |g 0| < Real.pi := by
        have h0 : |deltaOf x₀ j - deltaOf xStar j| ≤ dist x₀ xStar := by
          rw [dist_eq_norm]
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [PiLp.norm_sq_eq_of_L2]
          have hterm : |deltaOf x₀ j - deltaOf xStar j| ^ 2 =
              ‖(x₀ - xStar) (Sum.inl j)‖ ^ 2 := by
            rw [Real.norm_eq_abs, PiLp.sub_apply, deltaOf_eq, deltaOf_eq]
          rw [hterm]
          exact Finset.single_le_sum (f := fun idx : FullIdx 2 1 ↦ ‖(x₀ - xStar) idx‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Sum.inl j))
        have h1 : dist x₀ xStar < Real.pi / 2 :=
          (mem_ball.mp hx₀_ball).trans_le (min_le_right _ _)
        dsimp only [g]; rw [hγ'0]; linarith [Real.pi_pos]
      have hmod : ∀ s ≥ (0 : ℝ),
          ∃ m_s : ℤ, |g s - (m_s : ℝ) * (4 * Real.pi)| < Real.pi := fun s hs ↦ by
        have hs_mem : projectState (γ' s) ∈ closedBall (projectState xStar) r := by
          simpa [γ', projectState_shiftAngle] using hγ_maps hs
        rw [mem_closedBall, Prod.dist_eq] at hs_mem
        have hd_s : dist ((deltaOf (γ' s) j : ℝ) : AddCircle (4 * Real.pi))
            ((deltaOf xStar j : ℝ) : AddCircle (4 * Real.pi)) ≤ Real.pi / 2 := by
          have h1 := ((dist_le_pi_dist _ _ j).trans (le_max_left _ _)).trans
            (hs_mem.trans (min_le_right _ _))
          simpa only [projectState_def] using h1
        refine ⟨round ((4 * Real.pi)⁻¹ * g s), ?_⟩
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq] at hd_s
        linarith [Real.pi_pos]
      have hlt_pi := abs_lt_pi_of_continuousOn_mod_four_pi hg_cont hg0 hmod t ht
      have hnorm : ‖((g t : ℝ) : AddCircle (4 * Real.pi))‖ = |g t| :=
        (AddCircle.norm_coe_eq_abs_iff (4 * Real.pi) (by positivity)).mpr (by
          rw [abs_of_pos (by positivity : 0 < 4 * Real.pi)]; linarith [Real.pi_pos])
      have hd_t : dist ((deltaOf (γ' t) j : ℝ) : AddCircle (4 * Real.pi))
          ((deltaOf xStar j : ℝ) : AddCircle (4 * Real.pi)) ≤ r := by
        rw [mem_closedBall, Prod.dist_eq] at ht_mem
        simpa only [projectState_def] using (dist_le_pi_dist _ _ j).trans
          ((le_max_left _ _).trans ht_mem)
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub] at hd_t
      simpa only [g, hnorm] using hd_t
    have hdist_y : ‖nonAnglePart (γ' t) - nonAnglePart xStar‖ ≤ r := by
      rw [mem_closedBall, Prod.dist_eq] at ht_mem
      simpa only [projectState_def, dist_eq_norm] using (le_max_right _ _).trans ht_mem
    refine le_of_sq_le_sq ?_ hr_full.le
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_two]
    have h_ang : ∀ j : Fin 2, ‖(γ' t - xStar) (Sum.inl j)‖ ^ 2 ≤ r ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs, PiLp.sub_apply, ← deltaOf_eq, ← deltaOf_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdist_ang j) 2
    have h_nonang : ∑ idx : NonAngleIdx 2 1, ‖(γ' t - xStar) (Sum.inr idx)‖ ^ 2 ≤ r ^ 2 := by
      have heq : ∑ idx : NonAngleIdx 2 1, ‖(γ' t - xStar) (Sum.inr idx)‖ ^ 2 =
          ‖nonAnglePart (γ' t) - nonAnglePart xStar‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun idx _ ↦ by
          rw [Real.norm_eq_abs, PiLp.sub_apply, Real.norm_eq_abs, PiLp.sub_apply,
            nonAnglePart_apply, nonAnglePart_apply]
      rw [heq]; exact pow_le_pow_left₀ (norm_nonneg _) hdist_y 2
    have hr_sq : 3 * r ^ 2 ≤ r_full ^ 2 := by
      calc 3 * r ^ 2 ≤ 3 * (r_full / Real.sqrt 3) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (min_le_left _ _) 2) (by norm_num)
        _ = r_full ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    linarith [h_ang 0, h_ang 1, h_nonang, hr_sq]

/-- **Zero-Lebesgue-measure region of attraction of every equilibrium in `equilibriumSet` on
`StateManifold 2 1`**. -/
theorem paperCounterexample_measure_stableSet_eq_zero_of_mem_equilibriumSet
    {zStar : StateManifold 2 1} (hz : zStar ∈ paperCounterexample.equilibriumSet) :
    (volume : Measure (StateManifold 2 1))
      {z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)} = 0 := by
  obtain ⟨xStar₀, hxStar₀, rfl⟩ := exists_mem_liftedEquilibriumSet_of_mem_equilibriumSet hz
  refine volume_eq_zero_of_volume_preimage_projectState_eq_zero ?_
  let Bq : (Fin 2 → ℤ) → Set (FullState 2 1) := fun q ↦
    {x₀ : FullState 2 1 | ∃ γ : ℝ → FullState 2 1,
      IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
      γ 0 = x₀ ∧
      Tendsto γ atTop (𝓝 (shiftAngle q xStar₀))}
  have hcover : projectState ⁻¹'
      {z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 (projectState xStar₀))} ⊆
      ⋃ q : Fin 2 → ℤ, Bq q := by
    rintro x₀ ⟨γ, hγ_ic, hγ0_proj, hγ_tend⟩
    obtain ⟨k, hk⟩ := (projectState_eq_iff_exists_shiftAngle x₀ (γ 0)).mp hγ0_proj.symm
    let γ' : ℝ → FullState 2 1 := fun t ↦ shiftAngle k (γ t)
    have hγ'_ic : IsIntegralCurveOn γ' (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) :=
      paperCounterexample.isIntegralCurveOn_shiftAngle k hγ_ic
    have hγ'_cont : ContinuousOn γ' (Ici 0) := fun t ht ↦ (hγ'_ic t ht).continuousWithinAt
    have hγ'_proj_tend :
        Tendsto (fun t ↦ projectState (γ' t)) atTop (𝓝 (projectState xStar₀)) := by
      simpa [γ', projectState_shiftAngle] using hγ_tend
    obtain ⟨xStar, hxStar_proj, hxStar_tend⟩ :=
      tendsto_lift_of_tendsto_projectState_equilibrium hγ'_cont hγ'_proj_tend
    obtain ⟨q, hq⟩ := (projectState_eq_iff_exists_shiftAngle xStar xStar₀).mp hxStar_proj
    refine mem_iUnion.mpr ⟨q, γ', hγ'_ic, hk.symm, ?_⟩
    simpa [hq] using hxStar_tend
  exact measure_mono_null hcover (measure_iUnion_null fun q ↦
    paperCounterexample_measure_stableSet_eq_zero_of_mem_liftedEquilibriumSet
      ((paperCounterexample.shiftAngle_mem_liftedEquilibriumSet_iff q xStar₀).mpr hxStar₀))

/-- **Refutation of Corollary 1 under `HasPaperStabilityCond`**: `desiredEquilibrium` is Lyapunov
unstable on `StateManifold 2 1`. -/
theorem paperCounterexample_not_lyapunovStable_desiredEquilibrium :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z₀ ∈ ball paperCounterexample.desiredEquilibrium δ,
      ¬ ∃ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        MapsTo (fun t ↦ projectState (γ t)) (Ici 0)
          (closedBall paperCounterexample.desiredEquilibrium r) :=
  paperCounterexample_not_lyapunovStable_of_mem_equilibriumSet
    paperCounterexample.desiredEquilibrium_mem_equilibriumSet

/-- **Zero-Lebesgue-measure region of attraction of `desiredEquilibrium` on
`StateManifold 2 1`**. -/
theorem paperCounterexample_measure_stableSet_desiredEquilibrium_eq_zero :
    (volume : Measure (StateManifold 2 1))
      {z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        Tendsto (fun t ↦ projectState (γ t)) atTop
          (𝓝 paperCounterexample.desiredEquilibrium)} = 0 :=
  paperCounterexample_measure_stableSet_eq_zero_of_mem_equilibriumSet
    paperCounterexample.desiredEquilibrium_mem_equilibriumSet

private lemma volume_univ_stateManifold_ne_zero :
    (volume : Measure (StateManifold 2 1)) Set.univ ≠ 0 := by
  intro huniv
  have hpos : 0 < (volume : Measure (StateManifold 2 1))
      (ball paperCounterexample.desiredEquilibrium 1) :=
    IsOpen.measure_pos volume isOpen_ball ⟨_, mem_ball_self one_pos⟩
  exact not_lt_of_ge ((measure_mono (Set.subset_univ _)).trans_eq huniv) hpos

/-- **Refutation of Theorem 3 (almost global asymptotic stability) under `HasPaperStabilityCond`**:
the set of manifold initial states failing to converge to `desiredEquilibrium` has nonzero Lebesgue
measure. -/
theorem paperCounterexample_measure_compl_stableSet_desiredEquilibrium_ne_zero :
    (volume : Measure (StateManifold 2 1))
      ({z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        Tendsto (fun t ↦ projectState (γ t)) atTop
          (𝓝 paperCounterexample.desiredEquilibrium)}ᶜ) ≠ 0 := by
  let S : Set (StateManifold 2 1) :=
    {z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
      IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
      projectState (γ 0) = z₀ ∧
      Tendsto (fun t ↦ projectState (γ t)) atTop
        (𝓝 paperCounterexample.desiredEquilibrium)}
  intro hcompl
  refine volume_univ_stateManifold_ne_zero (le_zero_iff.mp ?_)
  calc (volume : Measure (StateManifold 2 1)) Set.univ
      = (volume : Measure (StateManifold 2 1)) (S ∪ Sᶜ) := by rw [Set.union_compl_self]
    _ ≤ (volume : Measure (StateManifold 2 1)) S +
          (volume : Measure (StateManifold 2 1)) Sᶜ := measure_union_le S Sᶜ
    _ = 0 := by rw [paperCounterexample_measure_stableSet_desiredEquilibrium_eq_zero, hcompl,
        add_zero]

/-- **Measure-zero union of the basins of all $2^2 = 4$ equilibria in `equilibriumSet`**. -/
theorem paperCounterexample_measure_union_equilibriumSet_basins_eq_zero :
    (volume : Measure (StateManifold 2 1))
      (⋃ zStar ∈ paperCounterexample.equilibriumSet,
        {z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
          IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
          projectState (γ 0) = z₀ ∧
          Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)}) = 0 :=
  (measure_biUnion_null_iff paperCounterexample.finite_equilibriumSet.countable).mpr fun _ hz ↦
    paperCounterexample_measure_stableSet_eq_zero_of_mem_equilibriumSet hz

/-- **Refutation of Theorem 2 (global attractivity of `equilibriumSet`) under
`HasPaperStabilityCond`**: the set of initial states on `StateManifold 2 1` admitting a forward
trajectory approaching `equilibriumSet` (`infDist → 0`) has Lebesgue measure zero. -/
theorem paperCounterexample_measure_attractingSet_equilibriumSet_eq_zero :
    (volume : Measure (StateManifold 2 1))
      {z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        Tendsto (fun t ↦ Metric.infDist (projectState (γ t)) paperCounterexample.equilibriumSet)
          atTop (𝓝 0)} = 0 := by
  refine measure_mono_null (fun z₀ ⟨γ, hγ_ic, hγ0_proj, hinf⟩ ↦ ?_)
    paperCounterexample_measure_union_equilibriumSet_basins_eq_zero
  let ζ : ℝ → StateManifold 2 1 := fun t ↦ projectState (γ t)
  have hζ_cont : ContinuousOn ζ (Ici 0) :=
    continuous_projectState.comp_continuousOn fun t ht ↦ (hγ_ic t ht).continuousWithinAt
  rw [Metric.tendsto_atTop] at hinf
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  obtain ⟨T0, hT0⟩ := hinf (Real.pi / 2) hpi2
  set T : ℝ := max T0 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hne_eq : paperCounterexample.equilibriumSet.Nonempty :=
    ⟨paperCounterexample.desiredEquilibrium,
      paperCounterexample.desiredEquilibrium_mem_equilibriumSet⟩
  have hinf_T : ∀ t ≥ T, ∃ z ∈ paperCounterexample.equilibriumSet, dist (ζ t) z < Real.pi / 2 :=
    fun t ht ↦ (Metric.infDist_lt_iff hne_eq).mp (by
      simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using
        hT0 t ((le_max_left _ _).trans ht))
  obtain ⟨zStar, hzStar, hdz0⟩ := hinf_T T le_rfl
  have hstay : ∀ t ≥ T, dist (ζ t) zStar < Real.pi := fun t ht ↦ by
    by_contra hnot
    push Not at hnot
    have hcont : ContinuousOn (fun s ↦ dist (ζ s) zStar) (Icc T t) :=
      (continuous_id.dist continuous_const).comp_continuousOn
        (hζ_cont.mono fun _ hr ↦ hT_nonneg.trans hr.1)
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht hcont ⟨by linarith, hnot⟩
    obtain ⟨z₁, hz₁, hds⟩ := hinf_T s hs.1
    have hne : z₁ ≠ zStar := fun heq ↦ by linarith [heq ▸ hds]
    have hsep := paperCounterexample.dist_ge_two_pi_of_mem_equilibriumSet_ne hz₁ hzStar hne
    have htri := dist_triangle z₁ (ζ s) zStar
    rw [dist_comm z₁ (ζ s)] at htri
    linarith
  refine mem_iUnion₂.mpr ⟨zStar, hzStar, γ, hγ_ic, hγ0_proj,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨T1, hT1⟩ := hinf (min ε (Real.pi / 2)) (lt_min hε hpi2)
  refine ⟨max T T1, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htT1 : T1 ≤ t := (le_max_right _ _).trans ht
  have hlt : Metric.infDist (ζ t) paperCounterexample.equilibriumSet < min ε (Real.pi / 2) := by
    have h := hT1 t htT1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
  obtain ⟨zt, hzt, hdzt⟩ := (Metric.infDist_lt_iff hne_eq).mp hlt
  have heq : zt = zStar := by
    by_contra hne
    have hsep := paperCounterexample.dist_ge_two_pi_of_mem_equilibriumSet_ne hzt hzStar hne
    have htri := dist_triangle zt (ζ t) zStar
    rw [dist_comm zt (ζ t)] at htri
    have := hstay t htT
    have := hdzt.trans_le (min_le_right _ _)
    linarith
  rw [← heq]
  exact hdzt.trans_le (min_le_left _ _)

/-- **Almost no initial states converge to `equilibriumSet` for `paperCounterexample`**. -/
theorem paperCounterexample_measure_compl_attractingSet_equilibriumSet_ne_zero :
    (volume : Measure (StateManifold 2 1))
      ({z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
        IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
        projectState (γ 0) = z₀ ∧
        Tendsto (fun t ↦ Metric.infDist (projectState (γ t)) paperCounterexample.equilibriumSet)
          atTop (𝓝 0)}ᶜ) ≠ 0 := by
  let A : Set (StateManifold 2 1) :=
    {z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
      IsIntegralCurveOn γ (fun _ w ↦ paperCounterexample.vectorField w) (Ici 0) ∧
      projectState (γ 0) = z₀ ∧
      Tendsto (fun t ↦ Metric.infDist (projectState (γ t)) paperCounterexample.equilibriumSet)
        atTop (𝓝 0)}
  intro hcompl
  refine volume_univ_stateManifold_ne_zero (le_zero_iff.mp ?_)
  calc (volume : Measure (StateManifold 2 1)) Set.univ
      = (volume : Measure (StateManifold 2 1)) (A ∪ Aᶜ) := by rw [Set.union_compl_self]
    _ ≤ (volume : Measure (StateManifold 2 1)) A +
          (volume : Measure (StateManifold 2 1)) Aᶜ := measure_union_le A Aᶜ
    _ = 0 := by rw [paperCounterexample_measure_attractingSet_equilibriumSet_eq_zero, hcompl,
        add_zero]

/-- **Interconnected non-synchronous counterexample to the unscaled threshold `gammaMinPaper`**:
there exists a regulated interconnected two-grid, one-DC-line hybrid AC/DC system
`p : HybridGrid 2 1` with directed-graph signed incidence matrix `B = ![![1], ![-1]]` and distinct
nominal AC frequencies (`p.omegaR 0 ≠ p.omegaR 1`) satisfying `HasPaperStabilityCond` such that
`p.desiredEquilibrium` is Lyapunov unstable with measure-zero basin of attraction, and the set of
initial states converging to `p.equilibriumSet` (`infDist → 0`) has measure zero on
`StateManifold 2 1` (while `volume Set.univ ≠ 0`). -/
theorem exists_regulated_hasPaperStabilityCond_unstable_desiredEquilibrium :
    ∃ p : HybridGrid 2 1,
      p.IsRegulated ∧
      p.HasPaperStabilityCond ∧
      p.B = Matrix.of ![![1], ![-1]] ∧
      p.omegaR 0 ≠ p.omegaR 1 ∧
      (∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z₀ ∈ ball p.desiredEquilibrium δ,
        ¬ ∃ γ : ℝ → FullState 2 1,
          IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
          projectState (γ 0) = z₀ ∧
          MapsTo (fun t ↦ projectState (γ t)) (Ici 0) (closedBall p.desiredEquilibrium r)) ∧
      (volume : Measure (StateManifold 2 1))
        {z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
          IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
          projectState (γ 0) = z₀ ∧
          Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 p.desiredEquilibrium)} = 0 ∧
      (volume : Measure (StateManifold 2 1))
        ({z₀ : StateManifold 2 1 | ∃ γ : ℝ → FullState 2 1,
          IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) ∧
          projectState (γ 0) = z₀ ∧
          Tendsto (fun t ↦ Metric.infDist (projectState (γ t)) p.equilibriumSet)
            atTop (𝓝 0)}ᶜ) ≠ 0 :=
  ⟨paperCounterexample, paperCounterexample_isRegulated,
    paperCounterexample_hasPaperStabilityCond,
    paperCounterexample_B, paperCounterexample_omegaR_ne,
    paperCounterexample_not_lyapunovStable_desiredEquilibrium,
    paperCounterexample_measure_stableSet_desiredEquilibrium_eq_zero,
    paperCounterexample_measure_compl_attractingSet_equilibriumSet_ne_zero⟩

end InstabilityResults

end HybridGrid

end Papers.arxiv_2203_12256
