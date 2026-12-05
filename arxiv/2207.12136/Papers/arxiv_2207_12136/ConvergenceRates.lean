module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa Donat, Sergio López Ureña, "A
   Multiresolution approach to solve large-scale optimization problems", arXiv:2207.12136,
   https://arxiv.org/abs/2207.12136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12136.QuadraticAndConvexTheory
public import Papers.arxiv_2207_12136.Interpolatory1D
public import Papers.arxiv_2207_12136.Interpolatory2D
public import Papers.arxiv_2207_12136.SubdivisionStability

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact

/-!
# MR/OPT Distance Estimates and Convergence Rates

Formalization of the main analytical convergence theory in Section 2 ( forward
bounds) and Section 3.1
of Donat and López-Ureña, `arXiv:2207.12136`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Forward uniform stability**: uniform $\ell_\infty$ bounds
  $\|M_{m,j}\|_\infty \le 4$ in 1D (`interp1DMRF_mrTransform_norm_le`) and
  $\|M_{m,j}\|_\infty \le 10$ in 2D (`interp2DMRF_mrTransform_norm_le`), paired with the inverse
  erratum refutation in `Errata.lean` and the sharp level-$\ell_1$ / fixed-horizon bounds in
  `MRFramework.lean`.
* **Sub-optimal iterate vs. subspace distance**:
  `mrOpt_dist_iter_le_infDist_explicit`, `mrOpt_dist_iter_le_infDist_of_mem`, and
  `mrOpt_dist_iter_le_infDist`.
* **Detail-based distance estimate**:
  both the sharp level-$\ell_1$ estimate `mrOpt_dist_iter_le_sum_liftDetail` (whose constant is
  independent of $L$ except through the conditioning of $F$ on $D$) and the fixed-horizon literal
  form `mrOpt_dist_iter_le_detail_norm`.
* **Convergence rates under smoothness**:
  geometric series estimate `mrOpt_convergence_of_detail_decay`, high-order $O(h^{n+1})$
  estimates `mrOpt_interp1D_convergence` and `mrOpt_interp2D_convergence`, and Section 4 $C^2$
  estimates `mrOpt_interp1D_convergence_two` and `mrOpt_interp2D_convergence_two`.

## Source correspondence

`MRoptimization_final.tex`:
*  (forward half): `interp1DMRF_mrTransform_norm_le`,
  `interp2DMRF_mrTransform_norm_le`.
* ,  (lines 847–1007):
  `mrOpt_dist_iter_le_infDist_explicit`, `mrOpt_dist_iter_le_infDist`.
* ,  (lines 1011–1065):
  `mrOpt_dist_iter_le_sum_liftDetail`, `mrOpt_dist_iter_le_detail_norm`.
* , , ,
  (lines 1071–1106) and Section 4.2 $C^2$ rate remark (lines 1514–1525):
  `mrOpt_interp1D_convergence`, `mrOpt_interp1D_convergence_two`,
  `mrOpt_interp2D_convergence`, `mrOpt_interp2D_convergence_two`.

## Formalization notes

Because Property S alone does not imply an $L$-independent bound on $\|M_{m,j}^{-1}\|_\infty$
(`Papers.arxiv_2207_12136.Errata`), `mrOpt_dist_iter_le_detail_norm` establishes
 for fixed $L$ via `mrTransformInv_norm_le_fixed`, whereas
`mrOpt_interp1D_convergence` and `mrOpt_interp2D_convergence` (and their `C^2` variants) sum the
decaying details directly via `mrOpt_dist_iter_le_sum_liftDetail_explicit` and
`mrTransformInv_norm_le`, yielding constants `C₁, C₂, C₃` uniform over all horizons `L : ℕ`.
-/

public section

namespace Papers.arxiv_2207_12136

open Bornology Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff

section ForwardStability

/-- One-step 1D decimation does not increase the `ℓ_∞` norm: `‖interp1DDecim J₀ k z‖ ≤ ‖z‖`. -/
@[simp] theorem interp1DDecim_norm_le (J₀ k : ℕ) (z : Fin (gridCount J₀ (k + 1) + 1) → ℝ) :
    ‖interp1DDecim J₀ k z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ ?_
  rw [interp1DDecim_apply]
  exact norm_le_pi_norm z _

/-- Iterated 1D decimation is non-expansive in `ℓ_∞`: `‖decimIter ℓ k z‖ ≤ ‖z‖`. -/
theorem interp1DMRF_decimIter_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (z : Fin ((interp1DMRF ord J₀ hJ).dim k) → ℝ) :
    ‖(interp1DMRF ord J₀ hJ).decimIter ℓ k hℓk z‖ ≤ ‖z‖ := by
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓk
    rw [DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).decimIter_self 0) z,
      ContinuousLinearMap.id_apply]
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · rw [DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).decimIter_self (k + 1)) z,
        ContinuousLinearMap.id_apply]
    · have hℓk' : ℓ ≤ k := Nat.lt_succ_iff.mp hlt
      have hstep : (interp1DMRF ord J₀ hJ).decimIter ℓ (k + 1) hℓk z =
          (interp1DMRF ord J₀ hJ).decimIter ℓ k hℓk' (interp1DDecim J₀ k z) :=
        DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).decimIter_succ_right hℓk') z
      rw [hstep]
      exact (ih hℓk' _).trans (interp1DDecim_norm_le J₀ k z)

/-- One-step 1D detail extraction bound in `ℓ_∞`: `‖interp1DExtract ord J₀ hJ k z‖ ≤ 4 * ‖z‖`. -/
theorem interp1DExtract_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (gridCount J₀ (k + 1) + 1) → ℝ) :
    ‖interp1DExtract ord J₀ hJ k z‖ ≤ 4 * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, interp1DExtract_apply]
  have h1 : |z ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm z _
  have h2 : |interp1DOddVal ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k))
      (interp1DDecim J₀ k z) i| ≤ 3 * ‖z‖ :=
    (abs_interp1DOddVal_le ord _ _ _ i).trans
      (mul_le_mul_of_nonneg_left (interp1DDecim_norm_le J₀ k z) (by norm_num))
  exact (abs_sub _ _).trans (by linarith)

/-- Uniform forward stability for 1D interpolatory MRF:
`‖(interp1DMRF ord J₀ hJ).mrTransform m j hmj z‖ ≤ 4 * ‖z‖` independently of `m ≤ j`. -/
theorem interp1DMRF_mrTransform_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {m j : ℕ} (hmj : m ≤ j) (z : Fin ((interp1DMRF ord J₀ hJ).dim j) → ℝ) :
    ‖(interp1DMRF ord J₀ hJ).mrTransform m j hmj z‖ ≤ 4 * ‖z‖ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [LinearMultiresolution.mrTransform_fst]
    exact (interp1DMRF_decimIter_norm_le ord J₀ hJ hmj z).trans (by linarith [norm_nonneg z])
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r ↦ ?_
    rw [LinearMultiresolution.mrTransform_snd, LinearMultiresolution.detailMap_apply,
      interp1DMRF_extract]
    have hrj : r.1 + 1 ≤ j := Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2
    exact (interp1DExtract_norm_le ord J₀ hJ r.1 _).trans
      (mul_le_mul_of_nonneg_left (interp1DMRF_decimIter_norm_le ord J₀ hJ hrj z) (by norm_num))

/-- Operator-norm form of uniform 1D forward stability. -/
theorem interp1DMRF_mrTransform_opNorm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {m j : ℕ} (hmj : m ≤ j) :
    ‖((interp1DMRF ord J₀ hJ).mrTransform m j hmj :
      (Fin ((interp1DMRF ord J₀ hJ).dim j) → ℝ) →L[ℝ]
        (interp1DMRF ord J₀ hJ).MRCoeffs m j)‖ ≤ 4 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (interp1DMRF_mrTransform_norm_le ord J₀ hJ hmj)

private lemma interp2DDecimGrid_norm_le (J₀ k : ℕ)
    (G : Fin (gridCount J₀ (k + 1) + 1) × Fin (gridCount J₀ (k + 1) + 1) → ℝ) :
    ‖interp2DDecimGrid J₀ k G‖ ≤ ‖G‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg G)).mpr fun ⟨i, j⟩ ↦ ?_
  rw [interp2DDecimGrid_apply]
  exact norm_le_pi_norm G _

/-- One-step 2D grid prediction norm bound `‖interp2DPredGrid ord J₀ hJ k G‖ ≤ 9 * ‖G‖`. -/
theorem interp2DPredGrid_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (G : Fin (gridCount J₀ k + 1) × Fin (gridCount J₀ k + 1) → ℝ) :
    ‖interp2DPredGrid ord J₀ hJ k G‖ ≤ 9 * ‖G‖ := by
  rw [interp2DPredGrid_def, ContinuousLinearMap.comp_apply]
  have h2 := norm_tensorAxis2_le (gridCount J₀ (k + 1) + 1) (interp1DPred ord J₀ hJ k)
    (by norm_num) (interp1DPred_norm_le ord J₀ hJ k)
    (tensorAxis1 (interp1DPred ord J₀ hJ k) (gridCount J₀ k + 1) G)
  have h1 := norm_tensorAxis1_le (interp1DPred ord J₀ hJ k) (gridCount J₀ k + 1)
    (by norm_num) (interp1DPred_norm_le ord J₀ hJ k) G
  exact h2.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring))

/-- One-step 2D prediction norm bound `‖interp2DPred ord J₀ hJ k z‖ ≤ 9 * ‖z‖`. -/
theorem interp2DPred_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (interp2DDim J₀ k) → ℝ) :
    ‖interp2DPred ord J₀ hJ k z‖ ≤ 9 * ‖z‖ := by
  rw [← norm_interp2DToGrid J₀ (k + 1), interp2DToGrid_interp2DPred, ← norm_interp2DToGrid J₀ k]
  exact interp2DPredGrid_norm_le ord J₀ hJ k _

/-- One-step 2D detail extraction norm bound `‖interp2DExtract ord J₀ hJ k z‖ ≤ 10 * ‖z‖`. -/
theorem interp2DExtract_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (interp2DDim J₀ (k + 1)) → ℝ) :
    ‖interp2DExtract ord J₀ hJ k z‖ ≤ 10 * ‖z‖ := by
  rw [← norm_interp2DDetailCLE J₀ k, interp2DDetailCLE_interp2DExtract,
    ← norm_interp2DToGrid J₀ (k + 1)]
  set G := interp2DToGrid J₀ (k + 1) z
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun idx ↦ ?_
  rw [Real.norm_eq_abs, interp2DExtractGrid_apply]
  have h1 : |G (interp2DDetailToFine J₀ k idx)| ≤ ‖G‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm G _
  have h2 : |interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k G)
      (interp2DDetailToFine J₀ k idx)| ≤ 9 * ‖G‖ := by
    have ha : |interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k G)
        (interp2DDetailToFine J₀ k idx)| ≤
        ‖interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k G)‖ := by
      simpa only [Real.norm_eq_abs] using
        norm_le_pi_norm (interp2DPredGrid ord J₀ hJ k (interp2DDecimGrid J₀ k G))
          (interp2DDetailToFine J₀ k idx)
    exact ha.trans ((interp2DPredGrid_norm_le ord J₀ hJ k _).trans
      (mul_le_mul_of_nonneg_left (interp2DDecimGrid_norm_le J₀ k G) (by norm_num)))
  exact (abs_sub _ _).trans (by linarith)

/-- Uniform forward stability for 2D tensor-product interpolatory MRF:
`‖(interp2DMRF ord J₀ hJ).mrTransform m j hmj z‖ ≤ 10 * ‖z‖` independently of `m ≤ j`. -/
theorem interp2DMRF_mrTransform_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {m j : ℕ} (hmj : m ≤ j) (z : Fin ((interp2DMRF ord J₀ hJ).dim j) → ℝ) :
    ‖(interp2DMRF ord J₀ hJ).mrTransform m j hmj z‖ ≤ 10 * ‖z‖ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [LinearMultiresolution.mrTransform_fst]
    exact (interp2DMRF_decimIter_norm_le ord J₀ hJ hmj z).trans (by linarith [norm_nonneg z])
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r ↦ ?_
    rw [LinearMultiresolution.mrTransform_snd, LinearMultiresolution.detailMap_apply,
      interp2DMRF_extract]
    have hrj : r.1 + 1 ≤ j := Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2
    exact (interp2DExtract_norm_le ord J₀ hJ r.1 _).trans
      (mul_le_mul_of_nonneg_left (interp2DMRF_decimIter_norm_le ord J₀ hJ hrj z) (by norm_num))

/-- Operator-norm form of uniform 2D forward stability. -/
theorem interp2DMRF_mrTransform_opNorm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {m j : ℕ} (hmj : m ≤ j) :
    ‖((interp2DMRF ord J₀ hJ).mrTransform m j hmj :
      (Fin ((interp2DMRF ord J₀ hJ).dim j) → ℝ) →L[ℝ]
        (interp2DMRF ord J₀ hJ).MRCoeffs m j)‖ ≤ 10 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (interp2DMRF_mrTransform_norm_le ord J₀ hJ hmj)

end ForwardStability

section PropDistZXi

private lemma mrOpt_dist_iter_le_infDist_core
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ)
    {D : Set (Fin (M.dim L) → ℝ)} (hD_conv : Convex ℝ D)
    (hzD : ∀ m ≤ L + 1, mrOptUniqueIter M L hS hF hF_coerc hpos zBar m ∈ D)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {ρ_min ρ_max : ℝ} (hmin_pos : 0 < ρ_min) (hmax_pos : 0 < ρ_max)
    (hray : ∀ ξ ∈ D, ∀ v : Fin (M.dim L) → ℝ,
      ρ_min * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm F ξ v ∧
        TauCeti.hessianQuadraticForm F ξ v ≤ ρ_max * ‖v‖ ^ 2)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L)
    (hc_lo : ∀ v : Fin (M.dim k) → ℝ, c₁ * ‖v‖ ≤ ‖M.predIter k L hkL v‖)
    (hc_hi : ∀ v : Fin (M.dim k) → ℝ, ‖M.predIter k L hkL v‖ ≤ c₂ * ‖v‖) :
    ‖mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) -
        mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)‖ ≤
      (Real.sqrt (ρ_max / ρ_min) * (c₂ ^ 2 / c₁ ^ 2)) *
        Metric.infDist (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1))
          (mrOptApproxSpace M L (mrOptUniqueIter M L hS hF hF_coerc hpos zBar ℓ) ℓ
            (hℓk.trans hkL) ∩ D) := by
  let step := mrOptUniqueStep M L hS hF hF_coerc hpos zBar
  let z := mrOptUniqueIter M L hS hF hF_coerc hpos zBar
  have hℓL : ℓ ≤ L := hℓk.trans hkL
  obtain ⟨δ, hδ⟩ := exists_predIter_eq_mrOptIter_sub M L zBar step hℓk hkL
  have hδ' : z ℓ = z k + M.predIter k L hkL δ := by
    dsimp only [z]
    rw [mrOptUniqueIter_def]
    exact hδ
  let εA : Fin (M.dim k) → ℝ := step k hkL - δ
  let εB : Fin (M.dim k) → ℝ := M.predIter ℓ k hℓk (step ℓ hℓL)
  have hzA : z (k + 1) = z ℓ + M.predIter k L hkL εA := by
    have hzk1 : z (k + 1) = z k + M.predIter k L hkL (step k hkL) :=
      mrOptUniqueIter_succ M L hS hF hF_coerc hpos zBar hkL
    rw [hzk1, hδ', map_sub]
    abel
  have hzB : z (ℓ + 1) = z ℓ + M.predIter k L hkL εB := by
    have hzℓ1 : z (ℓ + 1) = z ℓ + M.predIter ℓ L hℓL (step ℓ hℓL) :=
      mrOptUniqueIter_succ M L hS hF hF_coerc hpos zBar hℓL
    rw [hzℓ1]
    change z ℓ + M.predIter ℓ L hℓL (step ℓ hℓL) =
      z ℓ + M.predIter k L hkL (M.predIter ℓ k hℓk (step ℓ hℓL))
    rw [M.predIter_predIter hℓk hkL]
  have hdiff_zk : z (k + 1) - z (ℓ + 1) = M.predIter k L hkL (εA - εB) := by
    rw [hzA, hzB, add_sub_add_left_eq_sub, ← map_sub]
  let Aset : Set (Fin (M.dim k) → ℝ) := { x | z ℓ + M.predIter k L hkL x ∈ D }
  let Bset : Set (Fin (M.dim k) → ℝ) := { x | x ∈ Aset ∧ ∃ y, x = M.predIter ℓ k hℓk y }
  have hA_conv : Convex ℝ Aset := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    change z ℓ + M.predIter k L hkL (a • x₁ + b • x₂) ∈ D
    have hpt : z ℓ + M.predIter k L hkL (a • x₁ + b • x₂) =
        a • (z ℓ + M.predIter k L hkL x₁) + b • (z ℓ + M.predIter k L hkL x₂) := by
      have hz : z ℓ = a • z ℓ + b • z ℓ := by rw [← add_smul, hab, one_smul]
      rw [map_add, map_smul, map_smul, smul_add, smul_add]
      conv_lhs => lhs; rw [hz]
      abel
    rw [hpt]; exact hD_conv hx₁ hx₂ ha hb hab
  have hεA_mem : εA ∈ Aset := by
    change z ℓ + M.predIter k L hkL εA ∈ D
    rw [← hzA]; exact hzD (k + 1) (Nat.succ_le_succ hkL)
  have hεB_mem : εB ∈ Bset :=
    ⟨by change z ℓ + M.predIter k L hkL εB ∈ D
        rw [← hzB]; exact hzD (ℓ + 1) (Nat.succ_le_succ hℓL), ⟨step ℓ hℓL, rfl⟩⟩
  let Flk : (Fin (M.dim k) → ℝ) → ℝ := mrOptAuxObj M L F (z ℓ) k hkL
  have hFlk_cd : ContDiff ℝ 2 Flk := mrOptAuxObj_contDiff M L hF (z ℓ) k hkL
  have hFlk_crit : fderiv ℝ Flk εA = 0 := by
    have hzk1 : z k + M.predIter k L hkL (step k hkL) = z ℓ + M.predIter k L hkL εA := by
      rw [← hzA]; exact (mrOptUniqueIter_succ M L hS hF hF_coerc hpos zBar hkL).symm
    have h1 := mrOptAuxObj_fderiv M L (z ℓ) k hkL εA (hF.differentiable (by norm_num) _)
    have h2 := mrOptAuxObj_fderiv M L (z k) k hkL (step k hkL)
      (hF.differentiable (by norm_num) _)
    have h0 := mrOptUniqueStep_fderiv_eq_zero M L hS hF hF_coerc hpos zBar k hkL
    rw [h2] at h0
    rw [← hzk1] at h1
    exact h1.trans h0
  have hFlk_minB : IsMinOn Flk Bset εB := by
    intro x hx
    rcases hx with ⟨_, y, rfl⟩
    change Flk εB ≤ Flk (M.predIter ℓ k hℓk y)
    simp only [Flk, mrOptAuxObj_apply, εB, M.predIter_predIter hℓk hkL]
    simpa only [mrOptAuxObj_apply, Set.mem_ofPred_eq] using
      mrOptUniqueStep_isMinOn M L hS hF hF_coerc hpos zBar ℓ hℓL (mem_univ y)
  have hray_k : ∀ ξ ∈ Aset, ∀ v : Fin (M.dim k) → ℝ,
      (ρ_min * c₁ ^ 2) * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm Flk ξ v ∧
        TauCeti.hessianQuadraticForm Flk ξ v ≤ (ρ_max * c₂ ^ 2) * ‖v‖ ^ 2 := by
    intro ξ hξ v
    rw [mrOptAuxObj_hessianQuadraticForm M L (z ℓ) k hkL ξ hF.contDiffAt,
      QuadraticMap.comp_apply]
    obtain ⟨hlo, hhi⟩ := hray (z ℓ + M.predIter k L hkL ξ) hξ (M.predIter k L hkL v)
    have h1 : (ρ_min * c₁ ^ 2) * ‖v‖ ^ 2 ≤ ρ_min * ‖M.predIter k L hkL v‖ ^ 2 := by
      have hsq : (c₁ * ‖v‖) ^ 2 ≤ ‖M.predIter k L hkL v‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hc_lo v) 2
      have := mul_le_mul_of_nonneg_left hsq hmin_pos.le
      linarith [show (c₁ * ‖v‖) ^ 2 = c₁ ^ 2 * ‖v‖ ^ 2 by ring]
    have h2 : ρ_max * ‖M.predIter k L hkL v‖ ^ 2 ≤ (ρ_max * c₂ ^ 2) * ‖v‖ ^ 2 := by
      have hsq : ‖M.predIter k L hkL v‖ ^ 2 ≤ (c₂ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hc_hi v) 2
      have := mul_le_mul_of_nonneg_left hsq hmax_pos.le
      linarith [show (c₂ * ‖v‖) ^ 2 = c₂ ^ 2 * ‖v‖ ^ 2 by ring]
    exact ⟨h1.trans hlo, hhi.trans h2⟩
  have hbound := hessian_bound_lemma_explicit hFlk_cd hA_conv hεA_mem hFlk_crit
    (show Bset ⊆ Aset from fun _ hx ↦ hx.1) ⟨εB, hεB_mem⟩ hεB_mem hFlk_minB
    (mul_pos hmin_pos (sq_pos_of_pos hc₁)) (mul_pos hmax_pos (sq_pos_of_pos hc₂)) hray_k
  have hsqrt_eq : Real.sqrt ((ρ_max * c₂ ^ 2) / (ρ_min * c₁ ^ 2)) =
      Real.sqrt (ρ_max / ρ_min) * (c₂ / c₁) := by
    rw [show (ρ_max * c₂ ^ 2) / (ρ_min * c₁ ^ 2) = (ρ_max / ρ_min) * (c₂ / c₁) ^ 2 by ring,
      Real.sqrt_mul (div_pos hmax_pos hmin_pos).le, Real.sqrt_sq (div_pos hc₂ hc₁).le]
  have hne_Xi : (mrOptApproxSpace M L (z ℓ) ℓ hℓL ∩ D).Nonempty :=
    ⟨z (ℓ + 1), (mem_mrOptApproxSpace_iff M L (z ℓ) ℓ hℓL (z (ℓ + 1))).mpr
      ⟨step ℓ hℓL, mrOptUniqueIter_succ M L hS hF hF_coerc hpos zBar hℓL⟩,
      hzD (ℓ + 1) (Nat.succ_le_succ hℓL)⟩
  have hinf_le : Metric.infDist εA Bset ≤
      c₁⁻¹ * Metric.infDist (z (k + 1)) (mrOptApproxSpace M L (z ℓ) ℓ hℓL ∩ D) := by
    refine (le_inv_mul_iff₀ hc₁).mpr ((Metric.le_infDist hne_Xi).mpr fun w ⟨hwX, hwD⟩ ↦ ?_)
    rw [mem_mrOptApproxSpace_iff] at hwX
    obtain ⟨y, rfl⟩ := hwX
    have hxB : M.predIter ℓ k hℓk y ∈ Bset :=
      ⟨by change z ℓ + M.predIter k L hkL (M.predIter ℓ k hℓk y) ∈ D
          simpa only [M.predIter_predIter hℓk hkL] using hwD, ⟨y, rfl⟩⟩
    have hsub : M.predIter k L hkL (M.predIter ℓ k hℓk y - εA) =
        (z ℓ + M.predIter ℓ L hℓL y) - z (k + 1) := by
      rw [map_sub, M.predIter_predIter hℓk hkL, hzA]; abel
    have hdist1 : c₁ * dist εA (M.predIter ℓ k hℓk y) ≤ dist (z (k + 1))
        (z ℓ + M.predIter ℓ L hℓL y) := by
      rw [dist_comm, dist_eq_norm, dist_comm (z (k + 1)), dist_eq_norm, ← hsub]
      exact hc_lo _
    exact (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hxB) hc₁.le).trans hdist1
  calc ‖z (k + 1) - z (ℓ + 1)‖
      = ‖M.predIter k L hkL (εA - εB)‖ := by rw [hdiff_zk]
    _ ≤ c₂ * ‖εA - εB‖ := hc_hi _
    _ ≤ c₂ * (Real.sqrt ((ρ_max * c₂ ^ 2) / (ρ_min * c₁ ^ 2)) * Metric.infDist εA Bset) :=
        mul_le_mul_of_nonneg_left hbound hc₂.le
    _ ≤ c₂ * ((Real.sqrt (ρ_max / ρ_min) * (c₂ / c₁)) *
          (c₁⁻¹ * Metric.infDist (z (k + 1)) (mrOptApproxSpace M L (z ℓ) ℓ hℓL ∩ D))) := by
        rw [hsqrt_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinf_le (by positivity)) hc₂.le
    _ = (Real.sqrt (ρ_max / ρ_min) * (c₂ ^ 2 / c₁ ^ 2)) *
          Metric.infDist (z (k + 1)) (mrOptApproxSpace M L (z ℓ) ℓ hℓL ∩ D) := by ring

/-- Explicit Rayleigh form of **Proposition**:
for any convex set `D` containing `{z^{L,m}}_{m=0}^{L+1}` on which the Hessian of `F` satisfies
uniform Rayleigh bounds `0 < ρ_min ≤ ρ_max`, and any `0 ≤ ℓ ≤ k < L`,
`‖z^{L,k+1} - z^{L,ℓ+1}‖ ≤ √(ρ_max / ρ_min) * (d₂^2 / d₁^2) * infDist(z^{L,k+1}, Ξ_ℓ ∩ D)`. -/
theorem mrOpt_dist_iter_le_infDist_explicit
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ)
    {D : Set (Fin (M.dim L) → ℝ)} (hD_conv : Convex ℝ D)
    (hzD : ∀ m ≤ L + 1, mrOptUniqueIter M L hS hF hF_coerc hpos zBar m ∈ D)
    {ρ_min ρ_max : ℝ} (hmin_pos : 0 < ρ_min) (hmax_pos : 0 < ρ_max)
    (hray : ∀ ξ ∈ D, ∀ v : Fin (M.dim L) → ℝ,
      ρ_min * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm F ξ v ∧
        TauCeti.hessianQuadraticForm F ξ v ≤ ρ_max * ‖v‖ ^ 2)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k < L) :
    ‖mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) -
        mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)‖ ≤
      (Real.sqrt (ρ_max / ρ_min) * (d₂ ^ 2 / d₁ ^ 2)) *
        Metric.infDist (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1))
          (mrOptApproxSpace M L (mrOptUniqueIter M L hS hF hF_coerc hpos zBar ℓ) ℓ
            (hℓk.trans hkL.le) ∩ D) := by
  obtain ⟨hd₁, hd₂, hS_b⟩ := (M.hasPropertySUpTo_iff L d₁ d₂).mp hS
  exact mrOpt_dist_iter_le_infDist_core M L hS hF hF_coerc hpos zBar hD_conv hzD
    hd₁ hd₂ hmin_pos hmax_pos hray hℓk hkL.le
    (fun v ↦ (hS_b k L hkL le_rfl hkL.le v).1)
    (fun v ↦ (hS_b k L hkL le_rfl hkL.le v).2)

/-- Extended explicit Rayleigh form of  valid for all `0 ≤ ℓ ≤ k ≤ L`
(including `k = L`, where `z^{L,L+1} = z_min`), replacing `(d₁, d₂)` by `(min d₁ 1, max d₂ 1)`. -/
theorem mrOpt_dist_iter_le_infDist_explicit_le
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ)
    {D : Set (Fin (M.dim L) → ℝ)} (hD_conv : Convex ℝ D)
    (hzD : ∀ m ≤ L + 1, mrOptUniqueIter M L hS hF hF_coerc hpos zBar m ∈ D)
    {ρ_min ρ_max : ℝ} (hmin_pos : 0 < ρ_min) (hmax_pos : 0 < ρ_max)
    (hray : ∀ ξ ∈ D, ∀ v : Fin (M.dim L) → ℝ,
      ρ_min * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm F ξ v ∧
        TauCeti.hessianQuadraticForm F ξ v ≤ ρ_max * ‖v‖ ^ 2)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L) :
    ‖mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) -
        mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)‖ ≤
      (Real.sqrt (ρ_max / ρ_min) * ((max d₂ 1) ^ 2 / (min d₁ 1) ^ 2)) *
        Metric.infDist (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1))
          (mrOptApproxSpace M L (mrOptUniqueIter M L hS hF hF_coerc hpos zBar ℓ) ℓ
            (hℓk.trans hkL) ∩ D) :=
  let hd₁ := ((M.hasPropertySUpTo_iff L d₁ d₂).mp hS).1
  mrOpt_dist_iter_le_infDist_core M L hS hF hF_coerc hpos zBar hD_conv hzD
    (lt_min hd₁ zero_lt_one) (lt_of_lt_of_le zero_lt_one (le_max_right d₂ 1))
    hmin_pos hmax_pos hray hℓk hkL
    (fun v ↦ hS.norm_le_predIter hkL le_rfl v)
    (fun v ↦ hS.predIter_norm_le hkL le_rfl v)

/-- Sharp membership version of **Proposition**:
for any compact convex `D` containing `{z^{L,m}}_{m=0}^{L+1}`, there exists `C > 0`
(independent of `ℓ, k`) such that `‖z^{L,k+1} - z^{L,ℓ+1}‖ ≤ C * infDist(z^{L,k+1}, Ξ_ℓ ∩ D)`
for all `0 ≤ ℓ ≤ k ≤ L`. -/
theorem mrOpt_dist_iter_le_infDist_of_mem
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ)
    {D : Set (Fin (M.dim L) → ℝ)} (hD_compact : IsCompact D) (hD_conv : Convex ℝ D)
    (hzD : ∀ m ≤ L + 1, mrOptUniqueIter M L hS hF hF_coerc hpos zBar m ∈ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ k : ℕ, (hℓk : ℓ ≤ k) → (hkL : k ≤ L) →
      ‖mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) -
          mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)‖ ≤
        C * Metric.infDist (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1))
          (mrOptApproxSpace M L (mrOptUniqueIter M L hS hF hF_coerc hpos zBar ℓ) ℓ
            (hℓk.trans hkL) ∩ D) := by
  by_cases hnt : Nontrivial (Fin (M.dim L) → ℝ)
  · have hD_ne : D.Nonempty := ⟨mrOptUniqueIter M L hS hF hF_coerc hpos zBar 0,
      hzD 0 (Nat.zero_le _)⟩
    obtain ⟨ρ_min, ρ_max, hmin_pos, hle, hray⟩ :=
      hessian_rayleigh_bounds hF hpos hD_compact hD_ne
    have hmax_pos : 0 < ρ_max := hmin_pos.trans_le hle
    have hd₁ : 0 < d₁ := ((M.hasPropertySUpTo_iff L d₁ d₂).mp hS).1
    refine ⟨Real.sqrt (ρ_max / ρ_min) * ((max d₂ 1) ^ 2 / (min d₁ 1) ^ 2),
      mul_pos (Real.sqrt_pos.mpr (div_pos hmax_pos hmin_pos))
        (div_pos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right d₂ 1)))
          (sq_pos_of_pos (lt_min hd₁ zero_lt_one))),
      fun ℓ k hℓk hkL ↦ mrOpt_dist_iter_le_infDist_explicit_le M L hS hF hF_coerc hpos zBar
        hD_conv hzD hmin_pos hmax_pos hray hℓk hkL⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, zero_lt_one, fun ℓ k _ _ ↦ ?_⟩
    rw [Subsingleton.elim (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1))
      (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)), sub_self, norm_zero, one_mul]
    exact Metric.infDist_nonneg

/-- **Proposition**: for any compact convex set
`D` containing `{z^{L,m}}_{m=0}^{L+1}` in its interior, there exists `C > 0` such that
`‖z^{L,k+1} - z^{L,ℓ+1}‖ ≤ C * infDist(z^{L,k+1}, Ξ_ℓ ∩ D)` for all `0 ≤ ℓ ≤ k < L`. -/
theorem mrOpt_dist_iter_le_infDist
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ)
    {D : Set (Fin (M.dim L) → ℝ)} (hD_compact : IsCompact D) (hD_conv : Convex ℝ D)
    (hzD : ∀ m ≤ L + 1, mrOptUniqueIter M L hS hF hF_coerc hpos zBar m ∈ interior D) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ k : ℕ, (hℓk : ℓ ≤ k) → (hkL : k < L) →
      ‖mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) -
          mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)‖ ≤
        C * Metric.infDist (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1))
          (mrOptApproxSpace M L (mrOptUniqueIter M L hS hF hF_coerc hpos zBar ℓ) ℓ
            (hℓk.trans hkL.le) ∩ D) := by
  obtain ⟨C, hC_pos, hC⟩ := mrOpt_dist_iter_le_infDist_of_mem M L hS hF hF_coerc hpos zBar
    hD_compact hD_conv fun m hm ↦ interior_subset (hzD m hm)
  exact ⟨C, hC_pos, fun ℓ k hℓk hkL ↦ hC ℓ k hℓk hkL.le⟩

end PropDistZXi

section ThmBound3

/-- Explicit affine projection witness `w^{ℓ,k} ∈ Ξ_ℓ` used in : matches `z^{L,k+1}` on level
`ℓ` while keeping `z^{L,ℓ+1}` details
above level `ℓ`. -/
noncomputable def mrOptProjWitness
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ) (ℓ k : ℕ) (hℓL : ℓ ≤ L) : Fin (M.dim L) → ℝ :=
  let z := mrOptUniqueIter M L hS hF hF_coerc hpos zBar
  z (ℓ + 1) + M.predIter ℓ L hℓL
    ((M.mrTransform ℓ L hℓL (z (k + 1))).1 - (M.mrTransform ℓ L hℓL (z (ℓ + 1))).1)

/-- Definitional unfolding of `mrOptProjWitness`. -/
theorem mrOptProjWitness_def
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ) (ℓ k : ℕ) (hℓL : ℓ ≤ L) :
    let z := mrOptUniqueIter M L hS hF hF_coerc hpos zBar
    mrOptProjWitness M L hS hF hF_coerc hpos zBar ℓ k hℓL =
      z (ℓ + 1) + M.predIter ℓ L hℓL
        ((M.mrTransform ℓ L hℓL (z (k + 1))).1 - (M.mrTransform ℓ L hℓL (z (ℓ + 1))).1) := by
  rfl

private lemma mrOptProjWitness_mem_approxSpace
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ) {ℓ k : ℕ} (hℓL : ℓ ≤ L) :
    mrOptProjWitness M L hS hF hF_coerc hpos zBar ℓ k hℓL ∈
      mrOptApproxSpace M L (mrOptUniqueIter M L hS hF hF_coerc hpos zBar ℓ) ℓ hℓL := by
  let z := mrOptUniqueIter M L hS hF hF_coerc hpos zBar
  let step := mrOptUniqueStep M L hS hF hF_coerc hpos zBar
  rw [mem_mrOptApproxSpace_iff]
  refine ⟨step ℓ hℓL +
    ((M.mrTransform ℓ L hℓL (z (k + 1))).1 - (M.mrTransform ℓ L hℓL (z (ℓ + 1))).1), ?_⟩
  rw [mrOptProjWitness_def]
  conv_lhs => lhs; rw [mrOptUniqueIter_succ M L hS hF hF_coerc hpos zBar hℓL]
  rw [map_add]
  abel

private lemma mrOptProjWitness_sub_eq_symm
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L) :
    let hℓL := hℓk.trans hkL
    let z := mrOptUniqueIter M L hS hF hF_coerc hpos zBar
    z (k + 1) - mrOptProjWitness M L hS hF hF_coerc hpos zBar ℓ k hℓL =
      (M.mrTransform ℓ L hℓL).symm
        (0, fun r : ↥(Finset.Ico ℓ L) ↦ if r.1 < k then
          M.detailMap r.1 L (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2) (z (k + 1) - zBar)
          else 0) := by
  intro hℓL z
  let step := mrOptUniqueStep M L hS hF hF_coerc hpos zBar
  apply (M.mrTransform ℓ L hℓL).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, map_sub]
  apply Prod.ext
  · simp only [mrOptProjWitness, map_add, M.mrTransform_predIter, Prod.fst_sub, Prod.fst_add]
    ring
  · funext r
    have hru := Finset.mem_Ico.mp r.2
    have hrL : r.1 + 1 ≤ L := Nat.succ_le_of_lt hru.2
    have hrℓ : ℓ ≤ r.1 := hru.1
    have hw_det : (M.mrTransform ℓ L hℓL
        (mrOptProjWitness M L hS hF hF_coerc hpos zBar ℓ k hℓL)).2 r =
        M.detailMap r.1 L hrL zBar := by
      simp only [mrOptProjWitness, map_add, M.mrTransform_predIter, Prod.snd_add, Pi.add_apply,
        Pi.zero_apply, add_zero, LinearMultiresolution.mrTransform_snd]
      rw [mrOptUniqueIter_succ M L hS hF hF_coerc hpos zBar hℓL, map_add,
        M.detailMap_predIter hrℓ hrL, add_zero, mrOptUniqueIter_def]
      exact detailMap_mrOptIter_eq M L zBar step hrℓ hrL
    simp only [Prod.snd_sub, Pi.sub_apply, hw_det, LinearMultiresolution.mrTransform_snd]
    by_cases hrk : r.1 < k
    · simp only [hrk, ↓reduceIte, map_sub]
    · simp only [hrk, ↓reduceIte]
      have hkr : k ≤ r.1 := Nat.le_of_not_lt hrk
      have hzk_det : M.detailMap r.1 L hrL (z (k + 1)) = M.detailMap r.1 L hrL zBar := by
        dsimp only [z]
        rw [mrOptUniqueIter_succ M L hS hF hF_coerc hpos zBar hkL, map_add,
          M.detailMap_predIter hkr hrL, add_zero, mrOptUniqueIter_def]
        exact detailMap_mrOptIter_eq M L zBar step hkr hrL
      rw [hzk_det, sub_self]

/-- Level-`ℓ₁` lifted-detail bound for **Theorem**:
given a convex set `D` containing `{z^{L,m}}_{m=0}^{L+1}` and the projection witnesses `w^{ℓ,k}`
on which the Hessian satisfies uniform Rayleigh bounds `0 < ρ_min ≤ ρ_max`,
`‖z^{L,k+1} - z^{L,ℓ+1}‖ ≤ C * ∑ r ∈ Ico ℓ k, ‖E_r^{r+1} d^r(z^{L,k+1} - zBar)‖`
with `C = √(ρ_max / ρ_min) * ((max d₂ 1)^2 / (min d₁ 1)^2) * max d₂ 1` independent of `L`. -/
theorem mrOpt_dist_iter_le_sum_liftDetail_explicit
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ)
    {D : Set (Fin (M.dim L) → ℝ)} (hD_conv : Convex ℝ D)
    (hzD : ∀ m ≤ L + 1, mrOptUniqueIter M L hS hF hF_coerc hpos zBar m ∈ D)
    {ρ_min ρ_max : ℝ} (hmin_pos : 0 < ρ_min) (hmax_pos : 0 < ρ_max)
    (hray : ∀ ξ ∈ D, ∀ v : Fin (M.dim L) → ℝ,
      ρ_min * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm F ξ v ∧
        TauCeti.hessianQuadraticForm F ξ v ≤ ρ_max * ‖v‖ ^ 2)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (hkL : k ≤ L)
    (hwD : mrOptProjWitness M L hS hF hF_coerc hpos zBar ℓ k (hℓk.trans hkL) ∈ D) :
    ‖mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) -
        mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)‖ ≤
      (Real.sqrt (ρ_max / ρ_min) * ((max d₂ 1) ^ 2 / (min d₁ 1) ^ 2) * max d₂ 1) *
        ∑ r : ↥(Finset.Ico ℓ k),
          ‖M.liftDetail r.1 (M.detailMap r.1 L
            (Nat.succ_le_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hkL))
            (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) - zBar))‖ := by
  let z := mrOptUniqueIter M L hS hF hF_coerc hpos zBar
  have hℓL : ℓ ≤ L := hℓk.trans hkL
  let w := mrOptProjWitness M L hS hF hF_coerc hpos zBar ℓ k hℓL
  have hprop := mrOpt_dist_iter_le_infDist_explicit_le M L hS hF hF_coerc hpos zBar
    hD_conv hzD hmin_pos hmax_pos hray hℓk hkL
  have hw_mem : w ∈ mrOptApproxSpace M L (z ℓ) ℓ hℓL ∩ D :=
    ⟨mrOptProjWitness_mem_approxSpace M L hS hF hF_coerc hpos zBar hℓL, hwD⟩
  have hinf : Metric.infDist (z (k + 1)) (mrOptApproxSpace M L (z ℓ) ℓ hℓL ∩ D) ≤
      ‖z (k + 1) - w‖ := by
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hw_mem
  let dvec : ∀ r : ↥(Finset.Ico ℓ L), Fin (M.detailDim r.1) → ℝ :=
    fun r ↦ if r.1 < k then
      M.detailMap r.1 L (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2) (z (k + 1) - zBar) else 0
  have hinv := M.mrTransformInv_norm_le hS hℓL le_rfl (0, dvec)
  rw [← mrOptProjWitness_sub_eq_symm M L hS hF hF_coerc hpos zBar hℓk hkL, norm_zero, zero_add]
    at hinv
  have hsum_eq : (∑ r : ↥(Finset.Ico ℓ L), ‖M.liftDetail r.1 (dvec r)‖) =
      ∑ r : ↥(Finset.Ico ℓ k), ‖M.liftDetail r.1 (M.detailMap r.1 L
        (Nat.succ_le_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hkL))
        (z (k + 1) - zBar))‖ := by
    let term (r : ℕ) : ℝ := if hr : r + 1 ≤ L then
      ‖M.liftDetail r (M.detailMap r L hr (z (k + 1) - zBar))‖ else 0
    have h1 : (∑ r : ↥(Finset.Ico ℓ L), ‖M.liftDetail r.1 (dvec r)‖) =
        ∑ r ∈ Finset.Ico ℓ L, (if r < k then term r else 0) := by
      rw [← Finset.sum_coe_sort (Finset.Ico ℓ L) (fun r ↦ if r < k then term r else 0)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hrL : r.1 + 1 ≤ L := Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2
      dsimp only [dvec, term]
      simp only [hrL, ↓reduceDIte]
      split_ifs
      · rfl
      · rw [map_zero, norm_zero]
    have h2 : (∑ r ∈ Finset.Ico ℓ L, (if r < k then term r else 0)) =
        ∑ r ∈ Finset.Ico ℓ k, term r := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega)
        fun _ _ ↦ rfl
    have h3 : (∑ r ∈ Finset.Ico ℓ k, term r) = ∑ r : ↥(Finset.Ico ℓ k),
        ‖M.liftDetail r.1 (M.detailMap r.1 L
          (Nat.succ_le_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hkL))
          (z (k + 1) - zBar))‖ := by
      rw [← Finset.sum_coe_sort (Finset.Ico ℓ k) term]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hrL : r.1 + 1 ≤ L := Nat.succ_le_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hkL)
      simp only [term, hrL, ↓reduceDIte]
    exact h1.trans (h2.trans h3)
  rw [hsum_eq] at hinv
  set Cprop : ℝ := Real.sqrt (ρ_max / ρ_min) * ((max d₂ 1) ^ 2 / (min d₁ 1) ^ 2)
  have hCprop_nn : 0 ≤ Cprop := by
    have hd₁ : 0 < min d₁ 1 := lt_min ((M.hasPropertySUpTo_iff L d₁ d₂).mp hS).1 zero_lt_one
    have : 0 < max d₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right d₂ 1)
    positivity
  calc ‖z (k + 1) - z (ℓ + 1)‖
      ≤ Cprop * Metric.infDist (z (k + 1)) (mrOptApproxSpace M L (z ℓ) ℓ hℓL ∩ D) := hprop
    _ ≤ Cprop * ‖z (k + 1) - w‖ := mul_le_mul_of_nonneg_left hinf hCprop_nn
    _ ≤ Cprop * (max d₂ 1 * ∑ r : ↥(Finset.Ico ℓ k), _) :=
        mul_le_mul_of_nonneg_left hinv hCprop_nn
    _ = (Cprop * max d₂ 1) * ∑ r : ↥(Finset.Ico ℓ k), _ := by ring

private lemma mrOpt_exists_compact_convex_containing_witnesses
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ) :
    ∃ D : Set (Fin (M.dim L) → ℝ), IsCompact D ∧ Convex ℝ D ∧
      (∀ m ≤ L + 1, mrOptUniqueIter M L hS hF hF_coerc hpos zBar m ∈ interior D) ∧
      (∀ ℓ k : ℕ, (hℓk : ℓ ≤ k) → (hkL : k ≤ L) →
        mrOptProjWitness M L hS hF hF_coerc hpos zBar ℓ k (hℓk.trans hkL) ∈ interior D) := by
  let z := mrOptUniqueIter M L hS hF hF_coerc hpos zBar
  let rwTerm (ℓ k : ℕ) : ℝ :=
    if hℓL : ℓ ≤ L then ‖mrOptProjWitness M L hS hF hF_coerc hpos zBar ℓ k hℓL‖ else 0
  have hrw_nn (ℓ k : ℕ) : 0 ≤ rwTerm ℓ k := by
    dsimp only [rwTerm]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  let Rz : ℝ := ∑ m ∈ Finset.range (L + 2), ‖z m‖
  let Rw : ℝ := ∑ ℓ ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1), rwTerm ℓ k
  let R : ℝ := 1 + Rz + Rw
  have hRz_nn : 0 ≤ Rz := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hRw_nn : 0 ≤ Rw := Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun k _ ↦ hrw_nn ℓ k
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, convex_closedBall 0 R,
    fun m hm ↦ Metric.ball_subset_interior_closedBall ?_,
    fun ℓ k hℓk hkL ↦ Metric.ball_subset_interior_closedBall ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖z m‖ ≤ Rz := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    linarith
  · rw [Metric.mem_ball, dist_zero_right]
    have hℓL : ℓ ≤ L := hℓk.trans hkL
    have h1 : rwTerm ℓ k ≤ ∑ k' ∈ Finset.range (L + 1), rwTerm ℓ k' :=
      Finset.single_le_sum (fun k' _ ↦ hrw_nn ℓ k')
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkL))
    have h2 : (∑ k' ∈ Finset.range (L + 1), rwTerm ℓ k') ≤ Rw :=
      Finset.single_le_sum (fun ℓ' _ ↦ Finset.sum_nonneg fun k' _ ↦ hrw_nn ℓ' k')
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓL))
    have h1' : ‖mrOptProjWitness M L hS hF hF_coerc hpos zBar ℓ k hℓL‖ = rwTerm ℓ k := by
      simp only [rwTerm, hℓL, ↓reduceDIte]
    linarith

/-- Level-`ℓ₁` lifted-detail version of **Theorem**:
for fixed `(F, L)` there exists `C > 0` independent of `0 ≤ ℓ ≤ k ≤ L` such that
`‖z^{L,k+1} - z^{L,ℓ+1}‖ ≤ C * ∑ r ∈ Ico ℓ k, ‖E_r^{r+1} d^r(z^{L,k+1} - zBar)‖`. -/
theorem mrOpt_dist_iter_le_sum_liftDetail
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ k : ℕ, (hℓk : ℓ ≤ k) → (hkL : k ≤ L) →
      ‖mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) -
          mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)‖ ≤
        C * ∑ r : ↥(Finset.Ico ℓ k),
          ‖M.liftDetail r.1 (M.detailMap r.1 L
            (Nat.succ_le_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hkL))
            (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) - zBar))‖ := by
  by_cases hnt : Nontrivial (Fin (M.dim L) → ℝ)
  · obtain ⟨D, hD_comp, hD_conv, hzD, hwD⟩ :=
      mrOpt_exists_compact_convex_containing_witnesses M L hS hF hF_coerc hpos zBar
    have hD_ne : D.Nonempty := ⟨_, interior_subset (hzD 0 (Nat.zero_le _))⟩
    obtain ⟨ρ_min, ρ_max, hmin_pos, hle, hray⟩ :=
      hessian_rayleigh_bounds hF hpos hD_comp hD_ne
    have hmax_pos : 0 < ρ_max := hmin_pos.trans_le hle
    have hd1 : 0 < min d₁ 1 := lt_min ((M.hasPropertySUpTo_iff L d₁ d₂).mp hS).1 zero_lt_one
    have hd2 : 0 < max d₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right d₂ 1)
    refine ⟨Real.sqrt (ρ_max / ρ_min) * ((max d₂ 1) ^ 2 / (min d₁ 1) ^ 2) * max d₂ 1,
      by positivity, fun ℓ k hℓk hkL ↦ ?_⟩
    exact mrOpt_dist_iter_le_sum_liftDetail_explicit M L hS hF hF_coerc hpos zBar
      hD_conv (fun m hm ↦ interior_subset (hzD m hm)) hmin_pos hmax_pos hray hℓk hkL
      (interior_subset (hwD ℓ k hℓk hkL))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, zero_lt_one, fun ℓ k _ _ ↦ ?_⟩
    rw [Subsingleton.elim (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1))
      (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)), sub_self, norm_zero, one_mul]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- **Theorem**:
for fixed `(F, L)` there exists `C > 0` independent of `0 ≤ ℓ ≤ k ≤ L` such that
`‖z^{L,k+1} - z^{L,ℓ+1}‖ ≤ C * ‖(d^r(z^{L,k+1} - zBar))_{r ∈ [ℓ, k)}‖`. -/
theorem mrOpt_dist_iter_le_detail_norm
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ k : ℕ, (hℓk : ℓ ≤ k) → (hkL : k ≤ L) →
      ‖mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) -
          mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)‖ ≤
        C * ‖fun r : ↥(Finset.Ico ℓ k) ↦ M.detailMap r.1 L
          (Nat.succ_le_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hkL))
          (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (k + 1) - zBar)‖ := by
  let z := mrOptUniqueIter M L hS hF hF_coerc hpos zBar
  obtain ⟨D, hD_comp, hD_conv, hzD, hwD⟩ :=
    mrOpt_exists_compact_convex_containing_witnesses M L hS hF hF_coerc hpos zBar
  obtain ⟨Cprop, hCprop_pos, hprop⟩ := mrOpt_dist_iter_le_infDist_of_mem M L hS hF hF_coerc hpos
    zBar hD_comp hD_conv fun m hm ↦ interior_subset (hzD m hm)
  obtain ⟨Cinv, hCinv_pos, hinv⟩ := M.mrTransformInv_norm_le_fixed hS
  refine ⟨Cprop * Cinv, mul_pos hCprop_pos hCinv_pos, fun ℓ k hℓk hkL ↦ ?_⟩
  have hℓL : ℓ ≤ L := hℓk.trans hkL
  let w := mrOptProjWitness M L hS hF hF_coerc hpos zBar ℓ k hℓL
  have hw_mem : w ∈ mrOptApproxSpace M L (z ℓ) ℓ hℓL ∩ D :=
    ⟨mrOptProjWitness_mem_approxSpace M L hS hF hF_coerc hpos zBar hℓL,
      interior_subset (hwD ℓ k hℓk hkL)⟩
  have hinf : Metric.infDist (z (k + 1)) (mrOptApproxSpace M L (z ℓ) ℓ hℓL ∩ D) ≤
      ‖z (k + 1) - w‖ := by
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hw_mem
  let det_full : ∀ r : ↥(Finset.Ico ℓ L), Fin (M.detailDim r.1) → ℝ :=
    fun r ↦ if r.1 < k then
      M.detailMap r.1 L (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2) (z (k + 1) - zBar) else 0
  let det_sub : ∀ r : ↥(Finset.Ico ℓ k), Fin (M.detailDim r.1) → ℝ :=
    fun r ↦ M.detailMap r.1 L
      (Nat.succ_le_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hkL)) (z (k + 1) - zBar)
  have hnorm_det : ‖((0 : Fin (M.dim ℓ) → ℝ), det_full)‖ ≤ ‖det_sub‖ := by
    rw [Prod.norm_def]
    refine max_le (by rw [norm_zero]; exact norm_nonneg _) ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg det_sub)).mpr fun r ↦ ?_
    dsimp only [det_full]
    split_ifs with hrk
    · have hr_mem : r.1 ∈ Finset.Ico ℓ k := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp r.2).1, hrk⟩
      exact norm_le_pi_norm det_sub ⟨r.1, hr_mem⟩
    · rw [norm_zero]; exact norm_nonneg _
  have hw_inv : ‖z (k + 1) - w‖ ≤ Cinv * ‖det_sub‖ := by
    rw [mrOptProjWitness_sub_eq_symm M L hS hF hF_coerc hpos zBar hℓk hkL]
    exact (hinv ℓ L hℓL le_rfl (0, det_full)).trans
      (mul_le_mul_of_nonneg_left hnorm_det hCinv_pos.le)
  calc ‖z (k + 1) - z (ℓ + 1)‖
      ≤ Cprop * Metric.infDist (z (k + 1)) (mrOptApproxSpace M L (z ℓ) ℓ hℓL ∩ D) :=
        hprop ℓ k hℓk hkL
    _ ≤ Cprop * ‖z (k + 1) - w‖ := mul_le_mul_of_nonneg_left hinf hCprop_pos.le
    _ ≤ Cprop * (Cinv * ‖det_sub‖) := mul_le_mul_of_nonneg_left hw_inv hCprop_pos.le
    _ = (Cprop * Cinv) * ‖det_sub‖ := by ring

end ThmBound3

section CorDistance1

private lemma geom_sum_half_le (m : ℕ) : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
    show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m by ring]
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  linarith

private lemma gridStep_add (J₀ a m : ℕ) :
    gridStep J₀ (a + m) = gridStep J₀ a / (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, gridStep_succ, ih, pow_succ]; ring

private lemma dyadic_gridStep_pow_sum_le (J₀ : ℕ) (hJ : 0 < J₀) {ℓ k p : ℕ} (_hℓk : ℓ ≤ k)
    (hp : 1 ≤ p) :
    ∑ r ∈ Finset.Ico ℓ k, (gridStep J₀ (r + 1)) ^ p ≤ 2 * (gridStep J₀ (ℓ + 1)) ^ p := by
  have hstep : 0 ≤ gridStep J₀ (ℓ + 1) := (gridStep_pos hJ (ℓ + 1)).le
  rw [Finset.sum_Ico_eq_sum_range]
  have hterm : ∀ m : ℕ, (gridStep J₀ (ℓ + m + 1)) ^ p ≤
      (gridStep J₀ (ℓ + 1)) ^ p * (1 / 2 : ℝ) ^ m := fun m ↦ by
    rw [show ℓ + m + 1 = (ℓ + 1) + m by omega, gridStep_add, div_pow, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hstep p)
    rw [← pow_mul, mul_comm m p, pow_mul, ← inv_pow, ← one_div]
    have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := le_self_pow₀ (by norm_num) (by omega)
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) h2p) m
  calc ∑ m ∈ Finset.range (k - ℓ), (gridStep J₀ (ℓ + m + 1)) ^ p
      ≤ ∑ m ∈ Finset.range (k - ℓ), (gridStep J₀ (ℓ + 1)) ^ p * (1 / 2 : ℝ) ^ m :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = (gridStep J₀ (ℓ + 1)) ^ p * ∑ m ∈ Finset.range (k - ℓ), (1 / 2 : ℝ) ^ m :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (gridStep J₀ (ℓ + 1)) ^ p * 2 :=
        mul_le_mul_of_nonneg_left (geom_sum_half_le _) (pow_nonneg hstep p)
    _ = 2 * (gridStep J₀ (ℓ + 1)) ^ p := mul_comm _ _

/-- Abstract geometric-series convergence theorem for **Corollary**:
if `‖E_r^{r+1} d‖ ≤ ‖d‖`, Property S holds, and `‖d^r(z_min - zBar)‖ ≤ A * h_{r+1}^p` (`p ≥ 1`),
then for all `ℓ < L` all three rates (`z_min - z^{L,ℓ+1}`, `z^{L,ℓ+1} - z^{L,ℓ}`, `ε_*^ℓ`)
decay as `O(h^{p})` with explicit constants depending only on `C_sum`, `d₁`, `A`, `‖z_min - zBar‖`,
and `gridStep J₀ 0`. -/
theorem mrOpt_convergence_of_detail_decay
    (M : LinearMultiresolution) (L : ℕ) {d₁ d₂ : ℝ} (hS : M.HasPropertySUpTo L d₁ d₂)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ)
    (h_lift : ∀ r : ℕ, ∀ d : Fin (M.detailDim r) → ℝ, ‖M.liftDetail r d‖ ≤ ‖d‖)
    {C_sum : ℝ} (hC_sum_pos : 0 < C_sum)
    (h_sum : ∀ ℓ : ℕ, (hℓL : ℓ ≤ L) →
      ‖mrOptUniqueIter M L hS hF hF_coerc hpos zBar (L + 1) -
          mrOptUniqueIter M L hS hF hF_coerc hpos zBar (ℓ + 1)‖ ≤
        C_sum * ∑ r : ↥(Finset.Ico ℓ L),
          ‖M.liftDetail r.1 (M.detailMap r.1 L (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
            (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (L + 1) - zBar))‖)
    {J₀ p : ℕ} (hJ₀ : 0 < J₀) (hp : 1 ≤ p) {A : ℝ} (hA : 0 ≤ A)
    (h_decay : ∀ (r : ℕ) (hrL : r + 1 ≤ L),
      ‖M.detailMap r L hrL (mrOptUniqueIter M L hS hF hF_coerc hpos zBar (L + 1) - zBar)‖ ≤
        A * (gridStep J₀ (r + 1)) ^ p) :
    let z := mrOptUniqueIter M L hS hF hF_coerc hpos zBar
    let step := mrOptUniqueStep M L hS hF hF_coerc hpos zBar
    let C₁ : ℝ := 2 * C_sum * A + 1
    let C₂ : ℝ := max (2 * C₁) ((C₁ * (gridStep J₀ 1) ^ p + ‖z (L + 1) - zBar‖) /
      (gridStep J₀ 0) ^ p)
    let C₃ : ℝ := (min d₁ 1)⁻¹ * C₂
    0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ ℓ : ℕ, (hℓL : ℓ < L) →
        ‖z (L + 1) - z (ℓ + 1)‖ ≤ C₁ * (gridStep J₀ (ℓ + 1)) ^ p ∧
        ‖z (ℓ + 1) - z ℓ‖ ≤ C₂ * (gridStep J₀ ℓ) ^ p ∧
        ‖step ℓ hℓL.le‖ ≤ C₃ * (gridStep J₀ ℓ) ^ p := by
  intro z step C₁ C₂ C₃
  have hC₁ : 0 < C₁ := by positivity
  have h0_pos : 0 < gridStep J₀ 0 := gridStep_pos hJ₀ 0
  have h1_pos : 0 < gridStep J₀ 1 := gridStep_pos hJ₀ 1
  have hC₂ : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hd₁ : 0 < min d₁ 1 := lt_min ((M.hasPropertySUpTo_iff L d₁ d₂).mp hS).1 zero_lt_one
  have hC₃ : 0 < C₃ := mul_pos (inv_pos.mpr hd₁) hC₂
  refine ⟨hC₁, hC₂, hC₃, fun ℓ hℓL ↦ ?_⟩
  have hpart1 : ∀ m ≤ L, ‖z (L + 1) - z (m + 1)‖ ≤ C₁ * (gridStep J₀ (m + 1)) ^ p := fun m hm ↦ by
    have hs1 : (∑ r : ↥(Finset.Ico m L),
        ‖M.liftDetail r.1 (M.detailMap r.1 L (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
          (z (L + 1) - zBar))‖) ≤ 2 * A * (gridStep J₀ (m + 1)) ^ p := by
      have hsub1 : (∑ r : ↥(Finset.Ico m L),
          ‖M.liftDetail r.1 (M.detailMap r.1 L (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
            (z (L + 1) - zBar))‖) ≤
          ∑ r ∈ Finset.Ico m L, A * (gridStep J₀ (r + 1)) ^ p := by
        have hlift : (∑ r : ↥(Finset.Ico m L),
            ‖M.liftDetail r.1 (M.detailMap r.1 L (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
              (z (L + 1) - zBar))‖) ≤
            ∑ r : ↥(Finset.Ico m L), A * (gridStep J₀ (r.1 + 1)) ^ p :=
          Finset.sum_le_sum fun r _ ↦ (h_lift r.1 _).trans
            (h_decay r.1 (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2))
        exact hlift.trans_eq
          (Finset.sum_coe_sort (Finset.Ico m L) (fun r ↦ A * (gridStep J₀ (r + 1)) ^ p))
      calc _ ≤ ∑ r ∈ Finset.Ico m L, A * (gridStep J₀ (r + 1)) ^ p := hsub1
        _ = A * ∑ r ∈ Finset.Ico m L, (gridStep J₀ (r + 1)) ^ p := (Finset.mul_sum _ _ _).symm
        _ ≤ A * (2 * (gridStep J₀ (m + 1)) ^ p) :=
            mul_le_mul_of_nonneg_left (dyadic_gridStep_pow_sum_le J₀ hJ₀ hm hp) hA
        _ = 2 * A * (gridStep J₀ (m + 1)) ^ p := by ring
    have hpow_nn : 0 ≤ (gridStep J₀ (m + 1)) ^ p := pow_nonneg (gridStep_pos hJ₀ (m + 1)).le p
    calc ‖z (L + 1) - z (m + 1)‖
        ≤ C_sum * _ := h_sum m hm
      _ ≤ C_sum * (2 * A * (gridStep J₀ (m + 1)) ^ p) :=
          mul_le_mul_of_nonneg_left hs1 hC_sum_pos.le
      _ ≤ C₁ * (gridStep J₀ (m + 1)) ^ p := by
          dsimp only [C₁]; nlinarith
  have h1 := hpart1 ℓ hℓL.le
  have h2 : ‖z (ℓ + 1) - z ℓ‖ ≤ C₂ * (gridStep J₀ ℓ) ^ p := by
    cases ℓ with
    | zero =>
      have htri : ‖z 1 - z 0‖ ≤ ‖z (L + 1) - z 1‖ + ‖z (L + 1) - zBar‖ := by
        have hsplit : z 1 - z 0 = (z (L + 1) - zBar) - (z (L + 1) - z 1) := by
          dsimp only [z]; rw [mrOptUniqueIter_zero]; abel
        rw [hsplit]
        exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      have h10 := hpart1 0 (Nat.zero_le L)
      have hdiv : (C₁ * (gridStep J₀ 1) ^ p + ‖z (L + 1) - zBar‖) ≤ C₂ * (gridStep J₀ 0) ^ p := by
        rw [← div_le_iff₀ (pow_pos h0_pos p)]
        exact le_max_right _ _
      linarith
    | succ ℓ' =>
      have htri : ‖z (ℓ' + 2) - z (ℓ' + 1)‖ ≤
          ‖z (L + 1) - z (ℓ' + 1)‖ + ‖z (L + 1) - z (ℓ' + 2)‖ := by
        have hsplit : z (ℓ' + 2) - z (ℓ' + 1) =
            (z (L + 1) - z (ℓ' + 1)) - (z (L + 1) - z (ℓ' + 2)) := by abel
        rw [hsplit]
        exact norm_sub_le _ _
      have ha := hpart1 ℓ' (by omega)
      have hb := hpart1 (ℓ' + 1) hℓL.le
      have hstep_le : gridStep J₀ (ℓ' + 2) ≤ gridStep J₀ (ℓ' + 1) := by
        rw [gridStep_succ]; linarith [gridStep_pos hJ₀ (ℓ' + 1)]
      have hpow_le : (gridStep J₀ (ℓ' + 2)) ^ p ≤ (gridStep J₀ (ℓ' + 1)) ^ p :=
        pow_le_pow_left₀ (gridStep_pos hJ₀ (ℓ' + 2)).le hstep_le p
      have hC1_le : 2 * C₁ ≤ C₂ := le_max_left _ _
      have hpow_nn : 0 ≤ (gridStep J₀ (ℓ' + 1)) ^ p :=
        pow_nonneg (gridStep_pos hJ₀ (ℓ' + 1)).le p
      nlinarith
  have h3 : ‖step ℓ hℓL.le‖ ≤ C₃ * (gridStep J₀ ℓ) ^ p := by
    have hlow := hS.norm_le_predIter hℓL.le le_rfl (step ℓ hℓL.le)
    have hstep_sub : M.predIter ℓ L hℓL.le (step ℓ hℓL.le) = z (ℓ + 1) - z ℓ := by
      dsimp only [z]; rw [mrOptUniqueIter_succ M L hS hF hF_coerc hpos zBar hℓL.le]; abel
    rw [hstep_sub] at hlow
    have h4 := (le_inv_mul_iff₀ hd₁).mpr (hlow.trans h2)
    exact h4.trans_eq (by dsimp only [C₃]; ring)
  exact ⟨h1, h2, h3⟩

/-- Every `C^m` function on `[0, 1]` has uniformly bounded `m`-th `iteratedDerivWithin`. -/
theorem exists_bound_iteratedDerivWithin_Icc {m : ℕ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ (m : ℕ) u (Set.Icc (0 : ℝ) 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin m u (Set.Icc (0 : ℝ) 1) t| ≤ B := by
  have hcont : ContinuousOn (fun t ↦ ‖iteratedFDerivWithin ℝ m u (Set.Icc (0 : ℝ) 1) t‖)
      (Set.Icc (0 : ℝ) 1) :=
    (hu.continuousOn_iteratedFDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).norm
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hcont
  refine ⟨‖iteratedFDerivWithin ℝ m u (Set.Icc (0 : ℝ) 1) t₀‖, norm_nonneg _, fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← Real.norm_eq_abs]
  have h1 := (iteratedFDerivWithin ℝ m u (Set.Icc (0 : ℝ) 1) t).le_opNorm_mul_pow_of_le
    (m := fun _ : Fin m ↦ (1 : ℝ)) (b := (1 : ℝ))
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num)
  rw [one_pow, mul_one] at h1
  exact h1.trans (hmax ht)

private lemma iteratedDerivWithin_slice_fst_eq {n : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ (n : ℕ) u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    {k : ℕ} (hk : k ≤ n) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k (fun t ↦ u (t, y)) (Set.Icc (0 : ℝ) 1) x =
        (iteratedFDerivWithin ℝ k u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (x, y))
          (fun _ ↦ ((1 : ℝ), (0 : ℝ))) := by
  let I : Set ℝ := Set.Icc 0 1
  let S : Set (ℝ × ℝ) := I ×ˢ I
  have uI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have uS : UniqueDiffOn ℝ S := uI.prod uI
  induction k with
  | zero =>
    intro x _
    simp [iteratedDerivWithin_zero, iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro x hx
    have ihk : Set.EqOn (iteratedDerivWithin k (fun t ↦ u (t, y)) I)
        (fun t ↦ (iteratedFDerivWithin ℝ k u S (t, y)) (fun _ ↦ ((1 : ℝ), (0 : ℝ)))) I :=
      fun t ht ↦ ih (Nat.le_of_succ_le hk) t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr ihk (ihk hx)]
    let ev : ((ℝ × ℝ) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun L ↦ L (fun _ ↦ ((1 : ℝ), (0 : ℝ)))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun L ↦ by
      have h := L.le_opNorm_mul_pow_of_le (m := fun _ : Fin k ↦ ((1 : ℝ), (0 : ℝ)))
        (b := (1 : ℝ)) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by
          rw [Prod.norm_def]; norm_num)
      change ‖L (fun _ ↦ ((1 : ℝ), (0 : ℝ)))‖ ≤ 1 * ‖L‖
      simpa only [one_pow, mul_one, one_mul] using h
    have hdiff := hu.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.mpr hk) uS (x, y) ⟨hx, hy⟩
    have hφ : HasFDerivWithinAt (fun t : ℝ ↦ (t, y))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) I x :=
      (hasFDerivWithinAt_id x I).prodMk (hasFDerivWithinAt_const y x I)
    have hmap : Set.MapsTo (fun t : ℝ ↦ (t, y)) I S := fun t ht ↦ ⟨ht, hy⟩
    have hcomp := (ev.hasFDerivAt.comp_hasFDerivWithinAt x
      (hdiff.hasFDerivWithinAt.comp x hφ hmap)).hasDerivWithinAt
    change derivWithin (⇑ev ∘ iteratedFDerivWithin ℝ k u S ∘ fun t : ℝ ↦ (t, y)) I x = _
    rw [hcomp.derivWithin (uI x hx)]
    change (fderivWithin ℝ (iteratedFDerivWithin ℝ k u S) S (x, y) ((1 : ℝ), (0 : ℝ)))
        (fun _ ↦ ((1 : ℝ), (0 : ℝ))) =
      iteratedFDerivWithin ℝ (k + 1) u S (x, y) (fun _ ↦ ((1 : ℝ), (0 : ℝ)))
    rw [iteratedFDerivWithin_succ_apply_left]; rfl

private lemma iteratedDerivWithin_slice_snd_eq {n : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ (n : ℕ) u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    {k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k (fun t ↦ u (x, t)) (Set.Icc (0 : ℝ) 1) y =
        (iteratedFDerivWithin ℝ k u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (x, y))
          (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  let I : Set ℝ := Set.Icc 0 1
  let S : Set (ℝ × ℝ) := I ×ˢ I
  have uI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have uS : UniqueDiffOn ℝ S := uI.prod uI
  induction k with
  | zero =>
    intro y _
    simp [iteratedDerivWithin_zero, iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro y hy
    have ihk : Set.EqOn (iteratedDerivWithin k (fun t ↦ u (x, t)) I)
        (fun t ↦ (iteratedFDerivWithin ℝ k u S (x, t)) (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) I :=
      fun t ht ↦ ih (Nat.le_of_succ_le hk) t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr ihk (ihk hy)]
    let ev : ((ℝ × ℝ) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun L ↦ L (fun _ ↦ ((0 : ℝ), (1 : ℝ)))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun L ↦ by
      have h := L.le_opNorm_mul_pow_of_le (m := fun _ : Fin k ↦ ((0 : ℝ), (1 : ℝ)))
        (b := (1 : ℝ)) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by
          rw [Prod.norm_def]; norm_num)
      change ‖L (fun _ ↦ ((0 : ℝ), (1 : ℝ)))‖ ≤ 1 * ‖L‖
      simpa only [one_pow, mul_one, one_mul] using h
    have hdiff := hu.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.mpr hk) uS (x, y) ⟨hx, hy⟩
    have hφ : HasFDerivWithinAt (fun t : ℝ ↦ (x, t))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) I y :=
      (hasFDerivWithinAt_const x y I).prodMk (hasFDerivWithinAt_id y I)
    have hmap : Set.MapsTo (fun t : ℝ ↦ (x, t)) I S := fun t ht ↦ ⟨hx, ht⟩
    have hcomp := (ev.hasFDerivAt.comp_hasFDerivWithinAt y
      (hdiff.hasFDerivWithinAt.comp y hφ hmap)).hasDerivWithinAt
    change derivWithin (⇑ev ∘ iteratedFDerivWithin ℝ k u S ∘ fun t : ℝ ↦ (x, t)) I y = _
    rw [hcomp.derivWithin (uI y hy)]
    change (fderivWithin ℝ (iteratedFDerivWithin ℝ k u S) S (x, y) ((0 : ℝ), (1 : ℝ)))
        (fun _ ↦ ((0 : ℝ), (1 : ℝ))) =
      iteratedFDerivWithin ℝ (k + 1) u S (x, y) (fun _ ↦ ((0 : ℝ), (1 : ℝ)))
    rw [iteratedFDerivWithin_succ_apply_left]; rfl

/-- Every `C^m` function on `[0, 1]^2` has uniformly bounded `m`-th coordinatewise slice
derivatives along both `x` and `y`. -/
theorem exists_bound_iteratedDerivWithin_Icc_prod {m : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ (m : ℕ) u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin m (fun t ↦ u (t, y)) (Set.Icc (0 : ℝ) 1) x| ≤ B) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin m (fun t ↦ u (x, t)) (Set.Icc (0 : ℝ) 1) y| ≤ B) := by
  let I : Set ℝ := Set.Icc 0 1
  let S : Set (ℝ × ℝ) := I ×ˢ I
  have uS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  have hcont : ContinuousOn (fun p ↦ ‖iteratedFDerivWithin ℝ m u S p‖) S :=
    (hu.continuousOn_iteratedFDerivWithin le_rfl uS).norm
  obtain ⟨p₀, hp₀, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩ hcont
  refine ⟨‖iteratedFDerivWithin ℝ m u S p₀‖, norm_nonneg _, fun y hy x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [iteratedDerivWithin_slice_fst_eq hu le_rfl hy x hx, ← Real.norm_eq_abs]
    have h1 := (iteratedFDerivWithin ℝ m u S (x, y)).le_opNorm_mul_pow_of_le
      (m := fun _ : Fin m ↦ ((1 : ℝ), (0 : ℝ))) (b := (1 : ℝ))
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by rw [Prod.norm_def]; norm_num)
    rw [one_pow, mul_one] at h1
    exact h1.trans (hmax ⟨hx, hy⟩)
  · rw [iteratedDerivWithin_slice_snd_eq hu le_rfl hx y hy, ← Real.norm_eq_abs]
    have h1 := (iteratedFDerivWithin ℝ m u S (x, y)).le_opNorm_mul_pow_of_le
      (m := fun _ : Fin m ↦ ((0 : ℝ), (1 : ℝ))) (b := (1 : ℝ))
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by rw [Prod.norm_def]; norm_num)
    rw [one_pow, mul_one] at h1
    exact h1.trans (hmax ⟨hx, hy⟩)

/-- Uniform `C^0` bound for a continuous function on `[0, 1]`. -/
private lemma exists_bound_abs_Icc {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |u t| ≤ M₀ := by
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hu.abs
  exact ⟨|u t₀|, abs_nonneg _, fun t ht ↦ hmax ht⟩

/-- Uniform `C^0` bound for a continuous function on `[0, 1]^2`. -/
private lemma exists_bound_abs_Icc_prod {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |u p| ≤ M₀ := by
  obtain ⟨p₀, _, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩ hu.abs
  exact ⟨|u p₀|, abs_nonneg _, fun p hp ↦ hmax hp⟩

/-- Hessian Rayleigh bounds `(ρ_min, ρ_max)` on a convex set `D` containing all MR/OPT iterates
`z^{L,m}` (`m ≤ L + 1`) and projection witnesses `w^{ℓ,L}` (`ℓ ≤ L`). -/
abbrev MROptRayleighOn (M : LinearMultiresolution) (L : ℕ) {d₂ : ℝ}
    (hS : M.HasPropertyS 1 d₂) {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ) (ρ_min ρ_max : ℝ) : Prop :=
  ∃ D : Set (Fin (M.dim L) → ℝ),
    Convex ℝ D ∧
    (∀ m ≤ L + 1, mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar m ∈ D) ∧
    (∀ ℓ : ℕ, (hℓL : ℓ ≤ L) →
      mrOptProjWitness M L (hS.upTo L) hF hF_coerc hpos zBar ℓ L hℓL ∈ D) ∧
    ∀ ξ ∈ D, ∀ v : Fin (M.dim L) → ℝ,
      ρ_min * ‖v‖ ^ 2 ≤ TauCeti.hessianQuadraticForm F ξ v ∧
        TauCeti.hessianQuadraticForm F ξ v ≤ ρ_max * ‖v‖ ^ 2

/-- The three MR/OPT rate bounds of Corollary  at order `p` for horizon `L`
and constants `C₁, C₂, C₃`. -/
abbrev MROptRatesHold (M : LinearMultiresolution) (J₀ L p : ℕ) {d₂ : ℝ}
    (hS : M.HasPropertyS 1 d₂) {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ) (C₁ C₂ C₃ : ℝ) : Prop :=
  let z := mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar
  let step := mrOptUniqueStep M L (hS.upTo L) hF hF_coerc hpos zBar
  ∀ ℓ : ℕ, (hℓL : ℓ < L) →
    ‖z (L + 1) - z (ℓ + 1)‖ ≤ C₁ * (gridStep J₀ (ℓ + 1)) ^ p ∧
    ‖z (ℓ + 1) - z ℓ‖ ≤ C₂ * (gridStep J₀ ℓ) ^ p ∧
    ‖step ℓ hℓL.le‖ ≤ C₃ * (gridStep J₀ ℓ) ^ p

private lemma mrOpt_uniform_constants
    {J₀ p : ℕ} {d₂ A M₀ : ℝ} (hA : 0 ≤ A) :
    let K₁ : ℝ := 2 * ((max d₂ 1) ^ 2 * max d₂ 1) * A + 1
    let K₂ : ℝ := max (2 * K₁) ((K₁ * (gridStep J₀ 1) ^ p + M₀) / (gridStep J₀ 0) ^ p)
    0 < K₁ ∧ 0 < K₂ := by
  intro K₁ K₂
  have hd2_pos : 0 < max d₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right d₂ 1)
  have hK₁ : 0 < K₁ := by positivity
  exact ⟨hK₁, lt_of_lt_of_le (by positivity) (le_max_left _ _)⟩

private lemma mrOpt_factored_rate_step
    (M : LinearMultiresolution) {d₂ : ℝ} (hS : M.HasPropertyS 1 d₂)
    (h_lift : ∀ r : ℕ, ∀ d : Fin (M.detailDim r) → ℝ, ‖M.liftDetail r d‖ ≤ ‖d‖)
    {J₀ p : ℕ} (hJ₀ : 0 < J₀) (hp : 1 ≤ p) {A M₀ : ℝ} (hA : 0 ≤ A) (hM₀ : 0 ≤ M₀)
    (L : ℕ) (hdim : 0 < M.dim L)
    {F : (Fin (M.dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_coerc : Filter.Tendsto F (Bornology.cobounded (Fin (M.dim L) → ℝ)) Filter.atTop)
    (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
    (zBar : Fin (M.dim L) → ℝ) {ρ_min ρ_max : ℝ} (hmin_pos : 0 < ρ_min)
    (hrayOn : MROptRayleighOn M L hS hF hF_coerc hpos zBar ρ_min ρ_max)
    (hdecay : ∀ (r : ℕ) (hrL : r + 1 ≤ L),
      ‖M.detailMap r L hrL
        (mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar (L + 1) - zBar)‖ ≤
        A * (gridStep J₀ (r + 1)) ^ p)
    (hR : ‖mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar (L + 1) - zBar‖ ≤ M₀) :
    let K₁ : ℝ := 2 * ((max d₂ 1) ^ 2 * max d₂ 1) * A + 1
    let K₂ : ℝ := max (2 * K₁) ((K₁ * (gridStep J₀ 1) ^ p + M₀) / (gridStep J₀ 0) ^ p)
    let κ : ℝ := Real.sqrt (ρ_max / ρ_min)
    MROptRatesHold M J₀ L p hS hF hF_coerc hpos zBar (K₁ * κ) (K₂ * κ) (K₂ * κ) := by
  intro K₁ K₂ κ
  obtain ⟨D, hD_conv, hzD, hwD, hray⟩ := hrayOn
  have hd2_pos : 0 < max d₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right d₂ 1)
  have h0_pos : 0 < gridStep J₀ 0 := gridStep_pos hJ₀ 0
  have hmin_le_max : ρ_min ≤ ρ_max := by
    let v : Fin (M.dim L) → ℝ := fun _ ↦ 1
    have hv_ne : v ≠ 0 := fun h ↦ by
      have := congrFun h ⟨0, hdim⟩; norm_num [v] at this
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hr := hray _ (hzD 0 (Nat.zero_le _)) v
    nlinarith
  have hmax_pos : 0 < ρ_max := lt_of_lt_of_le hmin_pos hmin_le_max
  have hκ_ge_one : 1 ≤ κ := by
    dsimp only [κ]
    rw [Real.one_le_sqrt, one_le_div hmin_pos]
    exact hmin_le_max
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge_one
  let C_sum : ℝ := κ * ((max d₂ 1) ^ 2 * max d₂ 1)
  have hC_sum_pos : 0 < C_sum := by positivity
  have hsum : ∀ ℓ : ℕ, (hℓL : ℓ ≤ L) →
      ‖mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar (L + 1) -
          mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar (ℓ + 1)‖ ≤
        C_sum * ∑ r : ↥(Finset.Ico ℓ L),
          ‖M.liftDetail r.1 (M.detailMap r.1 L (Nat.succ_le_of_lt (Finset.mem_Ico.mp r.2).2)
            (mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar (L + 1) - zBar))‖ := by
    intro ℓ hℓL
    have hexp := mrOpt_dist_iter_le_sum_liftDetail_explicit M L (hS.upTo L) hF hF_coerc hpos zBar
      hD_conv hzD hmin_pos hmax_pos hray hℓL le_rfl (hwD ℓ hℓL)
    simpa only [min_self, one_pow, div_one, C_sum, κ, mul_assoc] using hexp
  obtain ⟨_, _, _, hres⟩ := mrOpt_convergence_of_detail_decay M L (hS.upTo L)
    hF hF_coerc hpos zBar h_lift hC_sum_pos hsum hJ₀ hp hA hdecay
  intro ℓ hℓL
  obtain ⟨h1, h2, h3⟩ := hres ℓ hℓL
  have hC1_le : 2 * C_sum * A + 1 ≤ K₁ * κ := by
    dsimp only [C_sum, K₁]
    nlinarith
  have hC2_le : max (2 * (2 * C_sum * A + 1))
      (((2 * C_sum * A + 1) * (gridStep J₀ 1) ^ p +
        ‖mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar (L + 1) - zBar‖) /
          (gridStep J₀ 0) ^ p) ≤ K₂ * κ := by
    refine max_le ?_ ?_
    · calc 2 * (2 * C_sum * A + 1) ≤ 2 * (K₁ * κ) := by linarith
        _ = (2 * K₁) * κ := by ring
        _ ≤ K₂ * κ := mul_le_mul_of_nonneg_right (le_max_left _ _) hκ_pos.le
    · have h1_nn : 0 ≤ (gridStep J₀ 1) ^ p := pow_nonneg (gridStep_pos hJ₀ 1).le p
      have hnum : (2 * C_sum * A + 1) * (gridStep J₀ 1) ^ p +
          ‖mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar (L + 1) - zBar‖ ≤
          (K₁ * (gridStep J₀ 1) ^ p + M₀) * κ := by
        have hm1 : (2 * C_sum * A + 1) * (gridStep J₀ 1) ^ p ≤ K₁ * κ * (gridStep J₀ 1) ^ p :=
          mul_le_mul_of_nonneg_right hC1_le h1_nn
        have hm2 : ‖mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar (L + 1) - zBar‖ ≤
            M₀ * κ := hR.trans (by nlinarith)
        linarith
      calc ((2 * C_sum * A + 1) * (gridStep J₀ 1) ^ p +
            ‖mrOptUniqueIter M L (hS.upTo L) hF hF_coerc hpos zBar (L + 1) - zBar‖) /
              (gridStep J₀ 0) ^ p
          ≤ ((K₁ * (gridStep J₀ 1) ^ p + M₀) * κ) / (gridStep J₀ 0) ^ p :=
            div_le_div_of_nonneg_right hnum (pow_nonneg h0_pos.le p)
        _ = ((K₁ * (gridStep J₀ 1) ^ p + M₀) / (gridStep J₀ 0) ^ p) * κ := by ring
        _ ≤ K₂ * κ := mul_le_mul_of_nonneg_right (le_max_right _ _) hκ_pos.le
  have hstep1_nn : 0 ≤ (gridStep J₀ (ℓ + 1)) ^ p := pow_nonneg (gridStep_pos hJ₀ (ℓ + 1)).le p
  have hstep0_nn : 0 ≤ (gridStep J₀ ℓ) ^ p := pow_nonneg (gridStep_pos hJ₀ ℓ).le p
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hC1_le hstep1_nn),
    h2.trans (mul_le_mul_of_nonneg_right hC2_le hstep0_nn), ?_⟩
  simp only [min_self, inv_one, one_mul] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right hC2_le hstep0_nn)

/-- **Corollary (, 1D high-order `O(h^{n+1})`)**:
for `interp1DMRF ord J₀ hJ` with Property S constant `d₂`, if `uMin, uBar ∈ C^{n+1}([0, 1])`,
there exist `L`-independent constants `K₁, K₂, K₃ > 0` (depending only on `ord`, `J₀`, `d₂`,
`uMin`, and `uBar`) such that for every horizon `L : ℕ`, every `C^2` coercive objective `F` with
positive-definite Hessian and Rayleigh bounds `(ρ_min, ρ_max)` on a convex set containing the
MR/OPT iterates and projection witnesses, whenever `z_{min}` and `zBar` evaluate `uMin` and `uBar`
on `G^L`, all three Corollary 1 bounds hold across `0 ≤ ℓ < L` with constants
`K_i * √(ρ_max / ρ_min)`. -/
theorem mrOpt_interp1D_convergence
    (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {d₂ : ℝ} (hS : (interp1DMRF ord J₀ hJ).HasPropertyS 1 d₂)
    {uMin uBar : ℝ → ℝ}
    (huMin : ContDiffOn ℝ (ord.deg + 1 : ℕ) uMin (Set.Icc (0 : ℝ) 1))
    (huBar : ContDiffOn ℝ (ord.deg + 1 : ℕ) uBar (Set.Icc (0 : ℝ) 1)) :
    ∃ K₁ K₂ K₃ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ (L : ℕ) {F : (Fin ((interp1DMRF ord J₀ hJ).dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
        (hFc : Filter.Tendsto F (Bornology.cobounded _) Filter.atTop)
        (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
        (zBar : Fin ((interp1DMRF ord J₀ hJ).dim L) → ℝ)
        {ρ_min ρ_max : ℝ}, 0 < ρ_min →
        MROptRayleighOn (interp1DMRF ord J₀ hJ) L hS hF hFc hpos zBar ρ_min ρ_max →
        ((fun j : Fin (gridCount J₀ L + 1) ↦ uMin (gridPoint J₀ L j)) =
          mrOptUniqueIter (interp1DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1)) →
        ((fun j : Fin (gridCount J₀ L + 1) ↦ uBar (gridPoint J₀ L j)) = zBar) →
        let κ := Real.sqrt (ρ_max / ρ_min)
        MROptRatesHold (interp1DMRF ord J₀ hJ) J₀ L (ord.deg + 1) hS hF hFc hpos zBar
          (K₁ * κ) (K₂ * κ) (K₃ * κ) := by
  have hJ₀ : 0 < J₀ := lt_of_lt_of_le ord.deg_pos hJ
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_iteratedDerivWithin_Icc (huMin.sub huBar)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_abs_Icc (huMin.sub huBar).continuousOn
  have hA : 0 ≤ B / ((ord.deg + 1).factorial : ℝ) * (2 * ord.deg : ℝ) ^ (ord.deg + 1) := by
    positivity
  obtain ⟨hK₁, hK₂⟩ := mrOpt_uniform_constants (J₀ := J₀) (p := ord.deg + 1) (d₂ := d₂)
    (M₀ := M₀) hA
  refine ⟨_, _, _, hK₁, hK₂, hK₂, fun L F hF hFc hpos zBar ρm ρM hm hray hzM hzB ↦ ?_⟩
  have hev : mrOptUniqueIter (interp1DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) - zBar =
      fun j ↦ (uMin - uBar) (gridPoint J₀ L j) := by
    ext j; rw [Pi.sub_apply, ← hzM, ← hzB]; rfl
  have hR : ‖mrOptUniqueIter (interp1DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) -
      zBar‖ ≤ M₀ := by
    rw [hev]
    exact (pi_norm_le_iff_of_nonneg hM₀_nn).mpr fun j ↦ by
      rw [Real.norm_eq_abs]; exact hM₀ _ (gridPoint_mem_Icc J₀ L j)
  exact mrOpt_factored_rate_step _ hS (interp1DLiftDetail_norm_le J₀) hJ₀ (by omega) hA hM₀_nn L
    (Nat.succ_pos _) hF hFc hpos zBar hm hray (fun r hrL ↦ by
      rw [hev]; exact interp1D_detailMap_norm_le_of_contDiffOn ord J₀ hJ hrL (huMin.sub huBar) hB)
    hR

/-- **Corollary (, 1D `C^2` specialization)**:
for `interp1DMRF ord J₀ hJ` with Property S constant `d₂`, if `uMin, uBar ∈ C^2([0, 1])`,
there exist `L`-independent constants `K₁, K₂, K₃ > 0` yielding `O(h^2)` convergence with
conditioning factor `√(ρ_max / ρ_min)` across all `L : ℕ` and `0 ≤ ℓ < L`. -/
theorem mrOpt_interp1D_convergence_two
    (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {d₂ : ℝ} (hS : (interp1DMRF ord J₀ hJ).HasPropertyS 1 d₂)
    {uMin uBar : ℝ → ℝ}
    (huMin : ContDiffOn ℝ (2 : ℕ) uMin (Set.Icc (0 : ℝ) 1))
    (huBar : ContDiffOn ℝ (2 : ℕ) uBar (Set.Icc (0 : ℝ) 1)) :
    ∃ K₁ K₂ K₃ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ (L : ℕ) {F : (Fin ((interp1DMRF ord J₀ hJ).dim L) → ℝ) → ℝ}
        (hF : ContDiff ℝ 2 F) (hFc : Filter.Tendsto F (Bornology.cobounded _) Filter.atTop)
        (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
        (zBar : Fin ((interp1DMRF ord J₀ hJ).dim L) → ℝ)
        {ρ_min ρ_max : ℝ}, 0 < ρ_min →
        MROptRayleighOn (interp1DMRF ord J₀ hJ) L hS hF hFc hpos zBar ρ_min ρ_max →
        ((fun j : Fin (gridCount J₀ L + 1) ↦ uMin (gridPoint J₀ L j)) =
          mrOptUniqueIter (interp1DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1)) →
        ((fun j : Fin (gridCount J₀ L + 1) ↦ uBar (gridPoint J₀ L j)) = zBar) →
        let κ := Real.sqrt (ρ_max / ρ_min)
        MROptRatesHold (interp1DMRF ord J₀ hJ) J₀ L 2 hS hF hFc hpos zBar
          (K₁ * κ) (K₂ * κ) (K₃ * κ) := by
  have hJ₀ : 0 < J₀ := lt_of_lt_of_le ord.deg_pos hJ
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_iteratedDerivWithin_Icc (huMin.sub huBar)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_abs_Icc (huMin.sub huBar).continuousOn
  have hA : 0 ≤ 2 * B * (2 * ord.deg : ℝ) ^ 2 := by positivity
  obtain ⟨hK₁, hK₂⟩ := mrOpt_uniform_constants (J₀ := J₀) (p := 2) (d₂ := d₂) (M₀ := M₀) hA
  refine ⟨_, _, _, hK₁, hK₂, hK₂, fun L F hF hFc hpos zBar ρm ρM hm hray hzM hzB ↦ ?_⟩
  have hev : mrOptUniqueIter (interp1DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) - zBar =
      fun j ↦ (uMin - uBar) (gridPoint J₀ L j) := by
    ext j; rw [Pi.sub_apply, ← hzM, ← hzB]; rfl
  have hR : ‖mrOptUniqueIter (interp1DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) -
      zBar‖ ≤ M₀ := by
    rw [hev]
    exact (pi_norm_le_iff_of_nonneg hM₀_nn).mpr fun j ↦ by
      rw [Real.norm_eq_abs]; exact hM₀ _ (gridPoint_mem_Icc J₀ L j)
  exact mrOpt_factored_rate_step _ hS (interp1DLiftDetail_norm_le J₀) hJ₀ (by omega) hA hM₀_nn L
    (Nat.succ_pos _) hF hFc hpos zBar hm hray (fun r hrL ↦ by
      rw [hev]
      exact interp1D_detailMap_norm_le_of_contDiffOn_two ord J₀ hJ hrL (huMin.sub huBar) hB)
    hR

/-- **Corollary (, 2D tensor-product `O(h^{n+1})`)**:
for `interp2DMRF ord J₀ hJ` with Property S constant `d₂`, if `uMin, uBar ∈ C^{n+1}([0, 1]^2)`,
there exist `L`-independent constants `K₁, K₂, K₃ > 0` yielding `O(h^{n+1})` convergence with
conditioning factor `√(ρ_max / ρ_min)` across all `L : ℕ` and `0 ≤ ℓ < L`. -/
theorem mrOpt_interp2D_convergence
    (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {d₂ : ℝ} (hS : (interp2DMRF ord J₀ hJ).HasPropertyS 1 d₂)
    {uMin uBar : ℝ × ℝ → ℝ}
    (huMin : ContDiffOn ℝ (ord.deg + 1 : ℕ) uMin (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (huBar : ContDiffOn ℝ (ord.deg + 1 : ℕ) uBar (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ K₁ K₂ K₃ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ (L : ℕ) {F : (Fin ((interp2DMRF ord J₀ hJ).dim L) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
        (hFc : Filter.Tendsto F (Bornology.cobounded _) Filter.atTop)
        (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
        (zBar : Fin ((interp2DMRF ord J₀ hJ).dim L) → ℝ)
        {ρ_min ρ_max : ℝ}, 0 < ρ_min →
        MROptRayleighOn (interp2DMRF ord J₀ hJ) L hS hF hFc hpos zBar ρ_min ρ_max →
        interp2DEval J₀ L uMin =
          mrOptUniqueIter (interp2DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) →
        interp2DEval J₀ L uBar = zBar →
        let κ := Real.sqrt (ρ_max / ρ_min)
        MROptRatesHold (interp2DMRF ord J₀ hJ) J₀ L (ord.deg + 1) hS hF hFc hpos zBar
          (K₁ * κ) (K₂ * κ) (K₃ * κ) := by
  have hJ₀ : 0 < J₀ := lt_of_lt_of_le ord.deg_pos hJ
  obtain ⟨B, hB_nn, hBx, hBy⟩ := exists_bound_iteratedDerivWithin_Icc_prod (huMin.sub huBar)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_abs_Icc_prod (huMin.sub huBar).continuousOn
  have hA : 0 ≤ 4 * B / ((ord.deg + 1).factorial : ℝ) * (2 * ord.deg : ℝ) ^ (ord.deg + 1) := by
    positivity
  obtain ⟨hK₁, hK₂⟩ := mrOpt_uniform_constants (J₀ := J₀) (p := ord.deg + 1) (d₂ := d₂)
    (M₀ := M₀) hA
  refine ⟨_, _, _, hK₁, hK₂, hK₂, fun L F hF hFc hpos zBar ρm ρM hm hray hzM hzB ↦ ?_⟩
  have hdim_pos : 0 < (interp2DMRF ord J₀ hJ).dim L := by
    change 0 < (gridCount J₀ L + 1) * (gridCount J₀ L + 1); positivity
  have hev : mrOptUniqueIter (interp2DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) - zBar =
      interp2DEval J₀ L (uMin - uBar) := by
    have heq : (interp2DEval J₀ L uMin - interp2DEval J₀ L uBar : Fin (interp2DDim J₀ L) → ℝ) =
        interp2DEval J₀ L (uMin - uBar) := by ext idx; simp only [Pi.sub_apply, interp2DEval_apply]
    rw [show mrOptUniqueIter (interp2DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) =
      interp2DEval J₀ L uMin from hzM.symm, ← hzB]
    exact heq
  have hR : ‖mrOptUniqueIter (interp2DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) -
      zBar‖ ≤ M₀ := by
    rw [hev]
    refine (pi_norm_le_iff_of_nonneg hM₀_nn).mpr fun idx ↦ ?_
    rw [Real.norm_eq_abs, interp2DEval_apply]
    exact hM₀ _ ⟨gridPoint_mem_Icc J₀ L _, gridPoint_mem_Icc J₀ L _⟩
  exact mrOpt_factored_rate_step _ hS (interp2DLiftDetail_norm_le J₀) hJ₀ (by omega) hA hM₀_nn L
    hdim_pos hF hFc hpos zBar hm hray (fun r hrL ↦ by
      rw [hev]
      exact interp2D_detailMap_norm_le_of_contDiffOn ord J₀ hJ hrL (huMin.sub huBar) hBx hBy)
    hR

/-- **Corollary (, Section 4.2 `C^2` 2D specialization)**:
for `interp2DMRF ord J₀ hJ` with Property S constant `d₂`, if `uMin, uBar ∈ C^2([0, 1]^2)`,
there exist `L`-independent constants `K₁, K₂, K₃ > 0` yielding `O(h^2)` convergence with
conditioning factor `√(ρ_max / ρ_min)` across all `L : ℕ` and `0 ≤ ℓ < L`. -/
theorem mrOpt_interp2D_convergence_two
    (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {d₂ : ℝ} (hS : (interp2DMRF ord J₀ hJ).HasPropertyS 1 d₂)
    {uMin uBar : ℝ × ℝ → ℝ}
    (huMin : ContDiffOn ℝ (2 : ℕ) uMin (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (huBar : ContDiffOn ℝ (2 : ℕ) uBar (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ K₁ K₂ K₃ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ (L : ℕ) {F : (Fin ((interp2DMRF ord J₀ hJ).dim L) → ℝ) → ℝ}
        (hF : ContDiff ℝ 2 F) (hFc : Filter.Tendsto F (Bornology.cobounded _) Filter.atTop)
        (hpos : ∀ ξ, (TauCeti.hessianQuadraticForm F ξ).PosDef)
        (zBar : Fin ((interp2DMRF ord J₀ hJ).dim L) → ℝ)
        {ρ_min ρ_max : ℝ}, 0 < ρ_min →
        MROptRayleighOn (interp2DMRF ord J₀ hJ) L hS hF hFc hpos zBar ρ_min ρ_max →
        interp2DEval J₀ L uMin =
          mrOptUniqueIter (interp2DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) →
        interp2DEval J₀ L uBar = zBar →
        let κ := Real.sqrt (ρ_max / ρ_min)
        MROptRatesHold (interp2DMRF ord J₀ hJ) J₀ L 2 hS hF hFc hpos zBar
          (K₁ * κ) (K₂ * κ) (K₃ * κ) := by
  have hJ₀ : 0 < J₀ := lt_of_lt_of_le ord.deg_pos hJ
  obtain ⟨B, hB_nn, hBx, hBy⟩ := exists_bound_iteratedDerivWithin_Icc_prod (huMin.sub huBar)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_bound_abs_Icc_prod (huMin.sub huBar).continuousOn
  have hA : 0 ≤ 8 * B * (2 * ord.deg : ℝ) ^ 2 := by positivity
  obtain ⟨hK₁, hK₂⟩ := mrOpt_uniform_constants (J₀ := J₀) (p := 2) (d₂ := d₂) (M₀ := M₀) hA
  refine ⟨_, _, _, hK₁, hK₂, hK₂, fun L F hF hFc hpos zBar ρm ρM hm hray hzM hzB ↦ ?_⟩
  have hdim_pos : 0 < (interp2DMRF ord J₀ hJ).dim L := by
    change 0 < (gridCount J₀ L + 1) * (gridCount J₀ L + 1); positivity
  have hev : mrOptUniqueIter (interp2DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) - zBar =
      interp2DEval J₀ L (uMin - uBar) := by
    have heq : (interp2DEval J₀ L uMin - interp2DEval J₀ L uBar : Fin (interp2DDim J₀ L) → ℝ) =
        interp2DEval J₀ L (uMin - uBar) := by ext idx; simp only [Pi.sub_apply, interp2DEval_apply]
    rw [show mrOptUniqueIter (interp2DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) =
      interp2DEval J₀ L uMin from hzM.symm, ← hzB]
    exact heq
  have hR : ‖mrOptUniqueIter (interp2DMRF ord J₀ hJ) L (hS.upTo L) hF hFc hpos zBar (L + 1) -
      zBar‖ ≤ M₀ := by
    rw [hev]
    refine (pi_norm_le_iff_of_nonneg hM₀_nn).mpr fun idx ↦ ?_
    rw [Real.norm_eq_abs, interp2DEval_apply]
    exact hM₀ _ ⟨gridPoint_mem_Icc J₀ L _, gridPoint_mem_Icc J₀ L _⟩
  exact mrOpt_factored_rate_step _ hS (interp2DLiftDetail_norm_le J₀) hJ₀ (by omega) hA hM₀_nn L
    hdim_pos hF hFc hpos zBar hm hray (fun r hrL ↦ by
      rw [hev]
      exact interp2D_detailMap_norm_le_of_contDiffOn_two ord J₀ hJ hrL (huMin.sub huBar) hBx hBy)
    hR

end CorDistance1

end Papers.arxiv_2207_12136
