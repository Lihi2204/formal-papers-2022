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

public import Papers.arxiv_2207_12136.Interpolatory1D

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval

/-!
# Verified Source Discrepancies and Sharp Repairs

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the two
verified source discrepancies in Section 2 of Donat and López-Ureña (`arXiv:2207.12136`),
together with verification of the sharp repairs used in the formalization:

1. **Shifted odd-index prediction stencil  (`MRoptimization_final.tex:415`)**:
   The literal TeX formula sums $\beta_\ell (z^{k-1}_{i+\ell} + z^{k-1}_{i+1-\ell})$ over
   $(n+1)/2 \le i \le J_{k-1} - (n-1)/2$. At the upper endpoint $i = J_{k-1}$ ($n = 1$) or
   $i = J_{k-1} - 1$ ($n = 3$), this accesses $J_{k-1} + 1$ outside $\{0, \dots, J_{k-1}\}$
   (`erratum_eqPkdef_out_of_bounds`, `erratum_eqPkdef_out_of_bounds_deg3`), and even strictly
   in-bounds ($n = 1, J = 4, i = 1$) it fails to reproduce linear functions
   (`erratum_eqPkdef_not_linear_exact`). The sharp centered repair `interp1DPred` / `interp1DOddVal`
   in `Interpolatory1D.lean` stays strictly within `{0, ..., J}` and reproduces all polynomials
   of degree $\le n$ (`repair_eqPkdef_in_bounds_and_linear_exact`).

2. **Non-uniformity of `\|M_{m,j}^{-1}\|_\infty` under Property S
   (`MRoptimization_final.tex:313-317, 326, 444-445, 526-529`)**:
   The piecewise-linear interpolatory MRF `M := interp1DMRF .deg1 1 le_rfl` satisfies the sharpest
   possible Property S with `d₁ = d₂ = 1` (`erratum_interp1DMRF_deg1_hasPropertyS`), yet
   `\|(M.mrTransform 0 L le_rfl).symm (0, 1, ..., 1)\|_\infty ≥ L / 2`, refuting any uniform
   `L`-independent bound on `M_{m,j}^{-1}` (`not_uniform_mrTransformInv_bound_of_hasPropertyS`,
   `not_uniform_mrTransformInv_opNorm_of_hasPropertyS`). The sharp repairs are the level-`ℓ₁`
   inverse bound `mrTransformInv_norm_le` and fixed-horizon bound `mrTransformInv_norm_le_fixed`
   in `MRFramework.lean`, and the direct `∑ d₂ ‖d^j‖` estimate in `ConvergenceRates.lean`
   establishing `cor:distance1` with explicit constants avoiding any `L`-dependent factor from
   `M_{m,j}^{-1}`.

## Main declarations

* `Papers.arxiv_2207_12136.literalEqPkdefTerm`,
  `Papers.arxiv_2207_12136.literalEqPkdefIndices`: literal  prediction term
  and its explicit accessed stencil index set.
* `Papers.arxiv_2207_12136.erratum_eqPkdef_out_of_bounds`,
  `Papers.arxiv_2207_12136.erratum_eqPkdef_out_of_bounds_deg3`,
  `Papers.arxiv_2207_12136.erratum_eqPkdef_not_linear_exact`: counterexamples for
  .
* `Papers.arxiv_2207_12136.repair_eqPkdef_in_bounds_and_linear_exact`: sharp in-bounds and
  linear-exactness verification for `interp1DPred`.
* `Papers.arxiv_2207_12136.erratum_interp1DMRF_deg1_hasPropertyS`: proof that
  `interp1DMRF .deg1 1 le_rfl` satisfies `HasPropertyS 1 1`.
* `Papers.arxiv_2207_12136.not_uniform_mrTransformInv_bound_of_hasPropertyS`,
  `Papers.arxiv_2207_12136.not_uniform_mrTransformInv_opNorm_of_hasPropertyS`: refutations of
  a uniform inverse bound  from Property S.
-/

public section

namespace Papers.arxiv_2207_12136

open scoped BigOperators

section EqPkdefErratum

/-- Literal odd-index prediction formula from  (`MRoptimization_final.tex:415`)
on coarse data `z : ℕ → ℝ` with order `n` and 1-based index `i`:
`∑_{ℓ=1}^{(n+1)/2} β_ℓ (z_{i+ℓ} + z_{i+1-ℓ})`. -/
noncomputable def literalEqPkdefTerm (n i : ℕ) (β : ℕ → ℝ) (z : ℕ → ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 ((n + 1) / 2), β ℓ * (z (i + ℓ) + z (i + 1 - ℓ))

/-- Definitional unfolding of `literalEqPkdefTerm`. -/
theorem literalEqPkdefTerm_def (n i : ℕ) (β : ℕ → ℝ) :
    literalEqPkdefTerm n i β = fun z ↦
      ∑ ℓ ∈ Finset.Icc 1 ((n + 1) / 2), β ℓ * (z (i + ℓ) + z (i + 1 - ℓ)) := by rfl

/-- Pointwise evaluation of `literalEqPkdefTerm`. -/
@[simp, grind =]
theorem literalEqPkdefTerm_apply (n i : ℕ) (β : ℕ → ℝ) (z : ℕ → ℝ) :
    literalEqPkdefTerm n i β z =
      ∑ ℓ ∈ Finset.Icc 1 ((n + 1) / 2), β ℓ * (z (i + ℓ) + z (i + 1 - ℓ)) := by rfl

/-- Explicit finite set of coarse indices accessed by `literalEqPkdefTerm n i β z`. -/
def literalEqPkdefIndices (n i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((n + 1) / 2)).biUnion fun ℓ ↦ {i + ℓ, i + 1 - ℓ}

/-- Definitional unfolding of `literalEqPkdefIndices`. -/
theorem literalEqPkdefIndices_def (n : ℕ) :
    literalEqPkdefIndices n = fun i ↦
      (Finset.Icc 1 ((n + 1) / 2)).biUnion fun ℓ ↦ {i + ℓ, i + 1 - ℓ} := by rfl

/-- Membership characterization for `literalEqPkdefIndices`. -/
@[simp, grind =]
theorem mem_literalEqPkdefIndices_iff (n i m : ℕ) :
    m ∈ literalEqPkdefIndices n i ↔
      ∃ ℓ ∈ Finset.Icc 1 ((n + 1) / 2), m = i + ℓ ∨ m = i + 1 - ℓ := by
  simp [literalEqPkdefIndices]

/-- `literalEqPkdefTerm` depends only on the values of `z` at `literalEqPkdefIndices n i`. -/
theorem literalEqPkdefTerm_congr_indices (n i : ℕ) (β : ℕ → ℝ) {z₁ z₂ : ℕ → ℝ}
    (hz : ∀ m ∈ literalEqPkdefIndices n i, z₁ m = z₂ m) :
    literalEqPkdefTerm n i β z₁ = literalEqPkdefTerm n i β z₂ := by
  simp only [literalEqPkdefTerm_apply]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have h1 : i + ℓ ∈ literalEqPkdefIndices n i :=
    (mem_literalEqPkdefIndices_iff n i (i + ℓ)).mpr ⟨ℓ, hℓ, Or.inl rfl⟩
  have h2 : i + 1 - ℓ ∈ literalEqPkdefIndices n i :=
    (mem_literalEqPkdefIndices_iff n i (i + 1 - ℓ)).mpr ⟨ℓ, hℓ, Or.inr rfl⟩
  rw [hz _ h1, hz _ h2]

/-- Erratum 1a (, `n = 1`): for any `J ≥ 1`, the upper range endpoint `i = J`
lies in `(1 + 1) / 2 ≤ i ≤ J - (1 - 1) / 2`, yet the `ℓ = 1` upper index `i + 1 = J + 1` exceeds
`{0, ..., J}` and belongs to `literalEqPkdefIndices 1 i`. -/
theorem erratum_eqPkdef_out_of_bounds {J : ℕ} (hJ : 1 ≤ J) :
    let i : ℕ := J
    ((1 + 1) / 2 ≤ i ∧ i ≤ J - (1 - 1) / 2) ∧
      1 ∈ Finset.Icc 1 ((1 + 1) / 2) ∧
      i + 1 ∈ literalEqPkdefIndices 1 i ∧
      i + 1 ∉ Finset.Icc 0 J ∧
      J < i + 1 := by
  refine ⟨⟨hJ, by omega⟩, by decide, ?_, ?_, Nat.lt_succ_self J⟩
  · exact (mem_literalEqPkdefIndices_iff 1 J (J + 1)).mpr ⟨1, by decide, Or.inl rfl⟩
  · simp

/-- Modifying `z` strictly outside `{0, ..., J}` (at index `J + 1`) alters
`literalEqPkdefTerm 1 J (fun _ ↦ 1 / 2) z` while `J` lies in the stated range. -/
theorem erratum_eqPkdef_depends_outside_grid {J : ℕ} (hJ : 1 ≤ J) :
    ((1 + 1) / 2 ≤ J ∧ J ≤ J - (1 - 1) / 2) ∧
      ∃ z₁ z₂ : ℕ → ℝ,
        (∀ m ∈ Finset.Icc 0 J, z₁ m = z₂ m) ∧
        literalEqPkdefTerm 1 J (fun _ ↦ 1 / 2) z₁ ≠
          literalEqPkdefTerm 1 J (fun _ ↦ 1 / 2) z₂ := by
  refine ⟨⟨hJ, by omega⟩, fun _ ↦ 0, fun m ↦ if m = J + 1 then 1 else 0, fun m hm ↦ ?_, ?_⟩
  · have hlt : m < J + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2
    simp [hlt.ne]
  · simp [literalEqPkdefTerm_apply, show (1 + 1) / 2 = 1 by decide]

/-- Erratum 1a (, `n = 3`): for any `J ≥ 2` and `i = J - 1` (with `i` also
satisfying `(3 + 1) / 2 ≤ i` whenever `3 ≤ J`), the `ℓ = 2` upper index `i + 2 = J + 1` exceeds
`{0, ..., J}` and belongs to `literalEqPkdefIndices 3 i`. -/
theorem erratum_eqPkdef_out_of_bounds_deg3 {J : ℕ} (hJ : 2 ≤ J) :
    let i : ℕ := J - 1
    (3 ≤ J → (3 + 1) / 2 ≤ i) ∧
      i ≤ J - (3 - 1) / 2 ∧
      2 ∈ Finset.Icc 1 ((3 + 1) / 2) ∧
      i + 2 = J + 1 ∧
      i + 2 ∈ literalEqPkdefIndices 3 i ∧
      i + 2 ∉ Finset.Icc 0 J ∧
      J < i + 2 := by
  refine ⟨fun h3 ↦ by omega, by omega, by decide, by omega, ?_, ?_, by omega⟩
  · exact (mem_literalEqPkdefIndices_iff 3 (J - 1) (J - 1 + 2)).mpr
      ⟨2, by decide, Or.inl rfl⟩
  · simp only [Finset.mem_Icc, zero_le, true_and, not_le]; omega

/-- Erratum 1b (, loss of linear exactness strictly in-bounds): at `n = 1`,
`J = 4`, and `i = 1` (where all accessed indices `1, 2` lie inside `{0, ..., 4}`), evaluating
`literalEqPkdefTerm` on `u(x) = x` gives `3 / 8` instead of the midpoint value `1 / 8`, whereas
the centered repair `interp1DPred .deg1 4 (by decide) 0` at odd index `2 * 0 + 1` yields `1 / 8`.
-/
theorem erratum_eqPkdef_not_linear_exact :
    ((1 + 1) / 2 ≤ 1 ∧ 1 ≤ 4 - (1 - 1) / 2) ∧
      (literalEqPkdefIndices 1 1 ⊆ Finset.Icc 0 4) ∧
      literalEqPkdefTerm 1 1 (fun _ ↦ 1 / 2) (fun m ↦ (m : ℝ) / 4) = 3 / 8 ∧
      ((1 : ℝ) - 1 / 2) / 4 = 1 / 8 ∧
      literalEqPkdefTerm 1 1 (fun _ ↦ 1 / 2) (fun m ↦ (m : ℝ) / 4) ≠
        ((1 : ℝ) - 1 / 2) / 4 ∧
      interp1DPred .deg1 4 (by decide) 0 (fun m ↦ (m : ℝ) / 4)
          ⟨2 * 0 + 1, by decide⟩ = 1 / 8 := by
  have hsub : literalEqPkdefIndices 1 1 ⊆ Finset.Icc 0 4 := by
    intro m hm
    rcases (mem_literalEqPkdefIndices_iff 1 1 m).mp hm with ⟨ℓ, hℓ, rfl | rfl⟩ <;>
      · have hℓ1 : ℓ = 1 := by have := Finset.mem_Icc.mp hℓ; omega
        subst hℓ1; simp
  have hlit : literalEqPkdefTerm 1 1 (fun _ ↦ 1 / 2) (fun m ↦ (m : ℝ) / 4) = 3 / 8 := by
    rw [literalEqPkdefTerm_apply, show (1 + 1) / 2 = 1 by decide, Finset.Icc_self,
      Finset.sum_singleton]
    norm_num
  have hmid : ((1 : ℝ) - 1 / 2) / 4 = 1 / 8 := by norm_num
  have hrep :
      interp1DPred .deg1 4 (by decide) 0 (fun m ↦ (m : ℝ) / 4) ⟨2 * 0 + 1, by decide⟩ =
        1 / 8 := by
    let i₀ : Fin (gridCount 4 0) := ⟨0, by decide⟩
    have hi₀ : (⟨2 * 0 + 1, by decide⟩ : Fin (gridCount 4 1 + 1)) =
        ⟨2 * i₀.1 + 1, by decide⟩ := rfl
    rw [hi₀, interp1DPred_odd, interp1DOddVal_deg1]
    norm_num
  refine ⟨⟨by decide, by decide⟩, hsub, hlit, hmid, ?_, hrep⟩
  rw [hlit, hmid]; norm_num

/-- Sharp repair for  (`Interpolatory1D.lean`): for every interpolation order
`ord ∈ {.deg1, .deg3, .deg5}`, every stencil index accessed by `interp1DPred` lies within
`{0, ..., gridCount J₀ k}`, and odd-index prediction reproduces every affine function
`x ↦ a * x + b` exactly. -/
theorem repair_eqPkdef_in_bounds_and_linear_exact (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) (k : ℕ) (a b : ℝ) :
    (∀ i : Fin (gridCount J₀ k), ∀ m : Fin (ord.deg + 1),
      interp1DStencilStart ord (gridCount J₀ k) i + m.1 ∈ Finset.Icc 0 (gridCount J₀ k)) ∧
    (∀ i : Fin (gridCount J₀ k),
      interp1DPred ord J₀ hJ k (fun j ↦ a * gridPoint J₀ k j + b)
        ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ =
        a * gridPoint J₀ (k + 1)
          ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ + b) := by
  refine ⟨fun i m ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, fun i ↦ ?_⟩
  · exact Nat.lt_succ_iff.mp (interp1DStencilStart_add_fin_lt (hJ.trans (le_gridCount J₀ k)) i m)
  · rw [interp1DPred_odd]
    let p : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C b
    have hp : p.natDegree ≤ ord.deg := by
      have h1 : p.natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      exact h1.trans ord.deg_pos
    have hp_eval : ∀ x : ℝ, p.eval x = a * x + b := fun x ↦ by simp [p]
    simpa [hp_eval] using interp1DOddVal_eval_poly ord J₀ hJ k hp i

end EqPkdefErratum

section EqMStabErratum

private theorem deg1_le_one : InterpOrder.deg1.deg ≤ 1 := le_rfl

/-- Single-step isometric norm preservation for `n = 1` interpolatory prediction:
`‖interp1DPred .deg1 1 le_rfl k z‖ = ‖z‖`. -/
theorem interp1DPred_deg1_norm (k : ℕ) (z : Fin (gridCount 1 k + 1) → ℝ) :
    ‖interp1DPred .deg1 1 le_rfl k z‖ = ‖z‖ := by
  change ‖interp1DPred .deg1 1 deg1_le_one k z‖ = ‖z‖
  refine le_antisymm ?_ (norm_le_interp1DPred .deg1 1 deg1_le_one k z)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun j ↦ ?_
  rw [interp1DPred_apply]
  split_ifs with hj
  · exact norm_le_pi_norm z _
  · rw [interp1DOddVal_deg1, Real.norm_eq_abs]
    have ha : |z ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ 1 k; omega⟩| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm z ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ 1 k; omega⟩
    have hb :
        |z ⟨j.1 / 2 + 1, by have := j.isLt; have := gridCount_succ 1 k; omega⟩| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm z ⟨j.1 / 2 + 1, by have := j.isLt; have := gridCount_succ 1 k; omega⟩
    have htri :
        |1 / 2 * (z ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ 1 k; omega⟩ +
          z ⟨j.1 / 2 + 1, by have := j.isLt; have := gridCount_succ 1 k; omega⟩)| ≤
          1 / 2 * (|z ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ 1 k; omega⟩| +
            |z ⟨j.1 / 2 + 1, by have := j.isLt; have := gridCount_succ 1 k; omega⟩|) := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    linarith

/-- Iterated prediction preserves the `ℓ_∞` norm for `interp1DMRF .deg1 1 le_rfl`. -/
theorem interp1DMRF_deg1_predIter_norm {ℓ k : ℕ} (hℓk : ℓ ≤ k)
    (z : Fin ((interp1DMRF .deg1 1 le_rfl).dim ℓ) → ℝ) :
    ‖(interp1DMRF .deg1 1 le_rfl).predIter ℓ k hℓk z‖ = ‖z‖ := by
  change ‖(interp1DMRF .deg1 1 deg1_le_one).predIter ℓ k hℓk z‖ = ‖z‖
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓk
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · simp
    · have hℓk' : ℓ ≤ k := Nat.lt_succ_iff.mp hlt
      rw [LinearMultiresolution.predIter_succ_right _ hℓk', ContinuousLinearMap.comp_apply,
        interp1DMRF_pred]
      exact (interp1DPred_deg1_norm k _).trans (ih hℓk')

/-- The piecewise-linear interpolatory MRF `interp1DMRF .deg1 1 le_rfl` satisfies Property S
with optimal constants `d₁ = d₂ = 1`. -/
theorem erratum_interp1DMRF_deg1_hasPropertyS :
    (interp1DMRF .deg1 1 le_rfl).HasPropertyS 1 1 := by
  rw [LinearMultiresolution.hasPropertyS_iff]
  refine ⟨zero_lt_one, zero_lt_one, fun ℓ k _ hℓk z ↦ ?_⟩
  rw [interp1DMRF_deg1_predIter_norm hℓk]
  exact ⟨by simp, by simp⟩

private noncomputable def unitDetCoeffs (L : ℕ) :
    (interp1DMRF .deg1 1 deg1_le_one).MRCoeffs 0 L :=
  (0, fun _ _ ↦ (1 : ℝ))

private theorem norm_unitDetCoeffs {L : ℕ} (hL : 1 ≤ L) :
    ‖unitDetCoeffs L‖ = 1 := by
  rw [Prod.norm_def]
  have h1 : ‖(unitDetCoeffs L).1‖ = 0 := by simp [unitDetCoeffs]
  have h2 : ‖(unitDetCoeffs L).2‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ ?_
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ ?_
      simp [unitDetCoeffs]
    · let r₀ : ↥(Finset.Ico 0 L) := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, hL⟩⟩
      let i₀ : Fin ((interp1DMRF .deg1 1 deg1_le_one).detailDim r₀.1) :=
        ⟨0, by rw [interp1DMRF_detailDim]; exact gridCount_pos_of_pos zero_lt_one _⟩
      have ha := norm_le_pi_norm (unitDetCoeffs L).2 r₀
      have hb := norm_le_pi_norm ((unitDetCoeffs L).2 r₀) i₀
      have hc : ‖(unitDetCoeffs L).2 r₀ i₀‖ = 1 := by simp [unitDetCoeffs]
      linarith
  rw [h1, h2]
  norm_num

private noncomputable def unitDetReconVec (k : ℕ) :
    Fin ((interp1DMRF .deg1 1 deg1_le_one).dim k) → ℝ :=
  ((interp1DMRF .deg1 1 deg1_le_one).mrTransform 0 k (Nat.zero_le k)).symm (unitDetCoeffs k)

private theorem unitDetReconVec_zero : unitDetReconVec 0 = 0 := by
  apply ((interp1DMRF .deg1 1 deg1_le_one).mrTransform 0 0 le_rfl).injective
  rw [unitDetReconVec, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  apply Prod.ext
  · rfl
  · funext r
    exact absurd r.2 (by simp)

private theorem unitDetReconVec_succ (k : ℕ) :
    unitDetReconVec (k + 1) =
      (interp1DMRF .deg1 1 deg1_le_one).pred k (unitDetReconVec k) +
        (interp1DMRF .deg1 1 deg1_le_one).liftDetail k (fun _ ↦ 1) := by
  apply ((interp1DMRF .deg1 1 deg1_le_one).mrTransform 0 (k + 1) (Nat.zero_le (k + 1))).injective
  rw [unitDetReconVec, ContinuousLinearEquiv.apply_symm_apply]
  let w : Fin ((interp1DMRF .deg1 1 deg1_le_one).dim (k + 1)) → ℝ :=
    (interp1DMRF .deg1 1 deg1_le_one).pred k (unitDetReconVec k) +
      (interp1DMRF .deg1 1 deg1_le_one).liftDetail k (fun _ ↦ 1)
  change unitDetCoeffs (k + 1) =
    (interp1DMRF .deg1 1 deg1_le_one).mrTransform 0 (k + 1) (Nat.zero_le (k + 1)) w
  have hdec : (interp1DMRF .deg1 1 deg1_le_one).decim k w = unitDetReconVec k := by
    simp only [w, map_add, LinearMultiresolution.decim_comp_pred,
      LinearMultiresolution.decim_comp_liftDetail, add_zero]
  apply Prod.ext
  · rw [LinearMultiresolution.mrTransform_fst,
      LinearMultiresolution.decimIter_succ_right _ (Nat.zero_le k),
      ContinuousLinearMap.comp_apply, hdec]
    have h0 := congrArg Prod.fst
      (((interp1DMRF .deg1 1 deg1_le_one).mrTransform 0 k (Nat.zero_le k)).apply_symm_apply
        (unitDetCoeffs k))
    rw [LinearMultiresolution.mrTransform_fst] at h0
    exact h0.symm
  · funext r
    rw [LinearMultiresolution.mrTransform_snd]
    obtain ⟨rv, hrv⟩ := r
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_Ico.mp hrv).2 with hrk | rfl
    · have hrk1 : rv + 1 ≤ k := hrk
      rw [← LinearMultiresolution.detailMap_decimIter _ hrk1 k.le_succ w,
        LinearMultiresolution.decimIter_succ, hdec]
      have h2 := congrArg (fun p ↦ p.2 ⟨rv, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hrk1⟩⟩)
        (((interp1DMRF .deg1 1 deg1_le_one).mrTransform 0 k (Nat.zero_le k)).apply_symm_apply
          (unitDetCoeffs k))
      rw [LinearMultiresolution.mrTransform_snd] at h2
      exact h2.symm
    · rw [LinearMultiresolution.detailMap_apply, LinearMultiresolution.decimIter_self,
        ContinuousLinearMap.id_apply]
      simp only [w, map_add, LinearMultiresolution.extract_comp_pred,
        LinearMultiresolution.extract_comp_liftDetail, zero_add]
      rfl

private noncomputable def unitDetRecon (k : ℕ) :
    Fin (gridCount 1 k + 1) → ℝ :=
  unitDetReconVec k

private theorem unitDetRecon_zero : unitDetRecon 0 = 0 :=
  unitDetReconVec_zero

private theorem unitDetRecon_succ (k : ℕ) :
    unitDetRecon (k + 1) =
      interp1DPred .deg1 1 deg1_le_one k (unitDetRecon k) +
        interp1DLiftDetail 1 k (fun _ ↦ 1) :=
  unitDetReconVec_succ k

private theorem unitDetRecon_succ_even (k : ℕ) (i : Fin (gridCount 1 k + 1)) :
    unitDetRecon (k + 1)
        ⟨2 * i.1, by have := i.isLt; have := gridCount_succ 1 k; omega⟩ =
      unitDetRecon k i := by
  rw [unitDetRecon_succ]
  simp only [Pi.add_apply, interp1DPred_even, interp1DLiftDetail_even, add_zero]

private theorem unitDetRecon_succ_odd (k : ℕ) (i : Fin (gridCount 1 k)) :
    unitDetRecon (k + 1)
        ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ 1 k; omega⟩ =
      (1 / 2 : ℝ) *
        (unitDetRecon k ⟨i.1, by have := i.isLt; omega⟩ +
          unitDetRecon k ⟨i.1 + 1, by have := i.isLt; omega⟩) + 1 := by
  rw [unitDetRecon_succ]
  simp only [Pi.add_apply, interp1DPred_odd, interp1DOddVal_deg1, interp1DLiftDetail_odd]

private theorem unitDetRecon_nonneg_and_pair (k : ℕ) :
    (∀ j : Fin (gridCount 1 k + 1), 0 ≤ unitDetRecon k j) ∧
      ∃ i : Fin (gridCount 1 k),
        (k : ℝ) ≤ unitDetRecon k ⟨i.1, by have := i.isLt; omega⟩ +
          unitDetRecon k ⟨i.1 + 1, by have := i.isLt; omega⟩ := by
  induction k with
  | zero =>
    refine ⟨fun j ↦ ?_, ⟨0, by simp [gridCount_zero]⟩, ?_⟩
    · rw [unitDetRecon_zero]; rfl
    · simp [unitDetRecon_zero]
  | succ k ih =>
    obtain ⟨hnonneg, i, hpair⟩ := ih
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := j.isLt
      have hs := gridCount_succ 1 k
      by_cases hmod : j.1 % 2 = 0
      · let q : Fin (gridCount 1 k + 1) := ⟨j.1 / 2, by omega⟩
        have hjq : j = ⟨2 * q.1, by have := q.isLt; omega⟩ := Fin.ext (by simp [q]; omega)
        rw [hjq, unitDetRecon_succ_even]
        exact hnonneg q
      · let q : Fin (gridCount 1 k) := ⟨j.1 / 2, by omega⟩
        have hjq : j = ⟨2 * q.1 + 1, by have := q.isLt; omega⟩ := Fin.ext (by simp [q]; omega)
        rw [hjq, unitDetRecon_succ_odd]
        have hq0 := hnonneg ⟨q.1, by have := q.isLt; omega⟩
        have hq1 := hnonneg ⟨q.1 + 1, by have := q.isLt; omega⟩
        linarith
    · have hi := i.isLt
      have hs := gridCount_succ 1 k
      have hA :
          unitDetRecon (k + 1) ⟨2 * i.1, by omega⟩ =
            unitDetRecon k ⟨i.1, by omega⟩ :=
        unitDetRecon_succ_even k ⟨i.1, by omega⟩
      have hB :
          unitDetRecon (k + 1) ⟨2 * i.1 + 1, by omega⟩ =
            (1 / 2 : ℝ) *
              (unitDetRecon k ⟨i.1, by omega⟩ + unitDetRecon k ⟨i.1 + 1, by omega⟩) + 1 :=
        unitDetRecon_succ_odd k i
      have hC :
          unitDetRecon (k + 1) ⟨2 * i.1 + 1 + 1, by omega⟩ =
            unitDetRecon k ⟨i.1 + 1, by omega⟩ := by
        have hidx : (⟨2 * i.1 + 1 + 1, by omega⟩ : Fin (gridCount 1 (k + 1) + 1)) =
            ⟨2 * (i.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        exact unitDetRecon_succ_even k ⟨i.1 + 1, by omega⟩
      by_cases hleft :
          ((k + 1 : ℕ) : ℝ) ≤
            unitDetRecon (k + 1) ⟨2 * i.1, by omega⟩ +
              unitDetRecon (k + 1) ⟨2 * i.1 + 1, by omega⟩
      · exact ⟨⟨2 * i.1, by omega⟩, hleft⟩
      · refine ⟨⟨2 * i.1 + 1, by omega⟩, ?_⟩
        push Not at hleft
        rw [hB, hC]
        rw [hA, hB] at hleft
        push_cast at hleft ⊢
        linarith

private theorem unitDetRecon_norm_ge (k : ℕ) :
    (k : ℝ) / 2 ≤ ‖unitDetRecon k‖ := by
  obtain ⟨_, i, hpair⟩ := unitDetRecon_nonneg_and_pair k
  have ha : unitDetRecon k ⟨i.1, by have := i.isLt; omega⟩ ≤ ‖unitDetRecon k‖ := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (unitDetRecon k) ⟨i.1, by have := i.isLt; omega⟩
  have hb : unitDetRecon k ⟨i.1 + 1, by have := i.isLt; omega⟩ ≤ ‖unitDetRecon k‖ := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (unitDetRecon k) ⟨i.1 + 1, by have := i.isLt; omega⟩
  linarith

/-- Erratum 2a (, pointwise inverse bound): even though
`M := interp1DMRF .deg1 1 le_rfl` satisfies `HasPropertyS 1 1`, there is no constant `C_tilde > 0`
bounding `‖(M.mrTransform m j hmj).symm v‖ ≤ C_tilde * ‖v‖` uniformly in `0 ≤ m ≤ j ≤ L`. -/
theorem not_uniform_mrTransformInv_bound_of_hasPropertyS :
    ¬ ∃ C_tilde : ℝ, 0 < C_tilde ∧
      ∀ (L m j : ℕ) (hmj : m ≤ j) (_ : j ≤ L)
        (v : (interp1DMRF .deg1 1 le_rfl).MRCoeffs m j),
        ‖((interp1DMRF .deg1 1 le_rfl).mrTransform m j hmj).symm v‖ ≤ C_tilde * ‖v‖ := by
  rintro ⟨C_tilde, _, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C_tilde)
  let L : ℕ := N + 1
  have h1L : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le N)
  have hB := hbound L 0 L (Nat.zero_le L) le_rfl (unitDetCoeffs L)
  change ‖unitDetRecon L‖ ≤ C_tilde * ‖unitDetCoeffs L‖ at hB
  rw [norm_unitDetCoeffs h1L, mul_one] at hB
  have hLB := unitDetRecon_norm_ge L
  have hLN : (N : ℝ) < (L : ℝ) := by simp [L]
  linarith

/-- Erratum 2b (, operator-norm version): `interp1DMRF .deg1 1 le_rfl`
satisfies `HasPropertyS 1 1`, yet the operator norms `‖((M.mrTransform m j hmj).symm : _)‖` are
unbounded over `0 ≤ m ≤ j ≤ L`. -/
theorem not_uniform_mrTransformInv_opNorm_of_hasPropertyS :
    ¬ ∃ C_tilde : ℝ, 0 < C_tilde ∧
      ∀ (L m j : ℕ) (hmj : m ≤ j) (_ : j ≤ L),
        ‖(((interp1DMRF .deg1 1 le_rfl).mrTransform m j hmj).symm :
          (interp1DMRF .deg1 1 le_rfl).MRCoeffs m j →L[ℝ]
            (Fin ((interp1DMRF .deg1 1 le_rfl).dim j) → ℝ))‖ ≤ C_tilde := by
  rintro ⟨C_tilde, hCpos, hop⟩
  apply not_uniform_mrTransformInv_bound_of_hasPropertyS
  refine ⟨C_tilde, hCpos, fun L m j hmj hjL v ↦ ?_⟩
  let e := ((interp1DMRF .deg1 1 le_rfl).mrTransform m j hmj).symm
  calc ‖e v‖
      = ‖(e : (interp1DMRF .deg1 1 le_rfl).MRCoeffs m j →L[ℝ]
          (Fin ((interp1DMRF .deg1 1 le_rfl).dim j) → ℝ)) v‖ := rfl
    _ ≤ ‖(e : (interp1DMRF .deg1 1 le_rfl).MRCoeffs m j →L[ℝ]
          (Fin ((interp1DMRF .deg1 1 le_rfl).dim j) → ℝ))‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
    _ ≤ C_tilde * ‖v‖ := mul_le_mul_of_nonneg_right (hop L m j hmj hjL) (norm_nonneg v)

end EqMStabErratum

end Papers.arxiv_2207_12136
