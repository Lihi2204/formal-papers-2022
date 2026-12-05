module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Tarek, Yijiang Huang, "Simplifying
   deflation for non-convex optimization with applications in Bayesian inference and topology
   optimization", arXiv:2201.11926 (arXiv:2201.11926v1), https://arxiv.org/abs/2201.11926. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11926.DeflationConstraints

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Deflated Nonlinear Equation Systems, Boundary Sharpness, and Non-Convex Witnesses

Formalization of simple equality-constraint deflation for nonlinear equation systems, the
active-boundary failure mechanism of constant-bound deflation, and concrete two-dimensional
non-convex double-well witnesses from Sections 4.1–4.5 of Mohamed Tarek and Yijiang Huang,
*"Simplifying deflation for non-convex optimization with applications in Bayesian inference and
topology optimization"* (`arXiv:2201.11926v1`,
`arxiv_version.tex`):

1. **Simple deflation for nonlinear equation systems**: `IsDeflatedSystemSol` encoding the coupled
   system $F(x) = 0$ and $m(x; x_1) = y$ in extended-real arithmetic, root avoidance
   `isDeflatedSystemSol_ne_of_eq_top` whenever $m(x_1) = \top$, finite `.toReal` extraction for
   lower-bounded sublevel solutions `isDeflatedSystemSol_toReal_of_le_of_bdd`, and exact
   characterizations for `powerDeflationExt`, `sumPowerDeflationExt`, `hyperballDeflationExt`, and
   `sumHyperballDeflationExt`.
2. **Boundary-equality sharpness for constant-bound deflation**: a smooth two-dimensional
   box-constrained nonlinear program (`exists_deflatedConstBoxNLP_active_not_isBoxKKTPoint`) in
   which deflating the sole original KKT point $x_1 = (0, 0)$ produces a regular KKT point $x$ of
   `deflatedConstBoxNLP` on the active sphere $m(x; x_1) = M$ with $\eta > 0$ that fails
   `IsBoxKKTPoint` for every multiplier triple on the undeflated `boxNLP`.
3. **Non-degenerate two-dimensional double-well witnesses**: concrete smooth non-convex
   `EuclideanSpace ℝ (Fin 2)` witnesses (`exists_deflatedVarBoxNLP_witness_fin2`,
   `exists_deflatedConstBoxNLP_witness_fin2`, `exists_deflatedSystemSol_witness_fin2`) in which the
   deflated root $x_1 = (-1, 0)$ is a regular KKT solution (or root) of the undeflated problem and
   the distinct second solution $x_2 = (1, 0)$ satisfies all hypotheses of the deflated optimality
   and system theorems.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_11926.IsDeflatedSystemSol`,
  `Papers.arxiv_2201_11926.isDeflatedSystemSol_ne_of_eq_top`,
  `Papers.arxiv_2201_11926.isDeflatedSystemSol_toReal_of_le_of_bdd`,
  `Papers.arxiv_2201_11926.isDeflatedSystemSol_powerDeflationExt_iff`,
  `Papers.arxiv_2201_11926.isDeflatedSystemSol_powerDeflationExt_iff_pow_eq`,
  `Papers.arxiv_2201_11926.isDeflatedSystemSol_sumPowerDeflationExt_iff`,
  `Papers.arxiv_2201_11926.isDeflatedSystemSol_hyperballDeflationExt_iff`,
  `Papers.arxiv_2201_11926.isDeflatedSystemSol_sumHyperballDeflationExt_iff`.
- `Papers.arxiv_2201_11926.exists_deflatedConstBoxNLP_active_not_isBoxKKTPoint`.
- `Papers.arxiv_2201_11926.exists_deflatedVarBoxNLP_witness_fin2`,
  `Papers.arxiv_2201_11926.exists_deflatedConstBoxNLP_witness_fin2`,
  `Papers.arxiv_2201_11926.exists_deflatedSystemSol_witness_fin2`.

## Source correspondence

Anchored to `arxiv_version.tex` (`arXiv:2201.11926v1`):

- Section 4.3 (, lines 316–323) and Section 4.4
  (, lines 324–331): `IsDeflatedSystemSol`,
  `isDeflatedSystemSol_ne_of_eq_top`, `isDeflatedSystemSol_toReal_of_le_of_bdd`,
  `isDeflatedSystemSol_powerDeflationExt_iff`,
  `isDeflatedSystemSol_powerDeflationExt_iff_pow_eq`,
  `isDeflatedSystemSol_sumPowerDeflationExt_iff`,
  `isDeflatedSystemSol_hyperballDeflationExt_iff`,
  `isDeflatedSystemSol_sumHyperballDeflationExt_iff`.
- Section 4.2 (, line 302) and Section 4.5
  (, line 339):
  `exists_deflatedConstBoxNLP_active_not_isBoxKKTPoint`.
- Sections 4.1–4.3 non-vacuity witnesses: `exists_deflatedVarBoxNLP_witness_fin2`,
  `exists_deflatedConstBoxNLP_witness_fin2`, `exists_deflatedSystemSol_witness_fin2`.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Gradient InnerProductSpace RealInnerProductSpace ContDiff

namespace Papers.arxiv_2201_11926

/-! ### 1. Simple Deflation for Nonlinear Equation Systems -/

section NonlinearSystemConstraint

/-- Solution predicate for a deflated nonlinear equation system: `F x = 0` together with the
extended-real deflation equality `mExt x = (y : EReal)` for a finite scalar `y : ℝ`. -/
def IsDeflatedSystemSol {E G : Type*} [Zero G] (F : E → G) (mExt : E → EReal)
    (x : E) (y : ℝ) : Prop :=
  F x = 0 ∧ mExt x = (y : EReal)

/-- Definitional unfolding of `IsDeflatedSystemSol`. -/
theorem isDeflatedSystemSol_def {E G : Type*} [Zero G] (F : E → G) (mExt : E → EReal)
    (x : E) (y : ℝ) :
    IsDeflatedSystemSol F mExt x y = (F x = 0 ∧ mExt x = (y : EReal)) := by rfl

/-- Logical equivalence unfolding `IsDeflatedSystemSol`. -/
@[simp, grind =] theorem isDeflatedSystemSol_iff {E G : Type*} [Zero G] (F : E → G)
    (mExt : E → EReal) (x : E) (y : ℝ) :
    IsDeflatedSystemSol F mExt x y ↔ F x = 0 ∧ mExt x = (y : EReal) := Iff.rfl

/-- Any finite-`y` solution to the deflated nonlinear system satisfies `F x = 0`, has finite
deflation value `((mExt x).toReal : EReal) = mExt x`, and avoids every point `x₁` where `mExt`
blows up to `⊤`. -/
theorem isDeflatedSystemSol_ne_of_eq_top {E G : Type*} [Zero G] {F : E → G} {mExt : E → EReal}
    {x x₁ : E} {y : ℝ} (hsol : IsDeflatedSystemSol F mExt x y) (hm_top : mExt x₁ = ⊤) :
    F x = 0 ∧ ((mExt x).toReal : EReal) = mExt x ∧ x ≠ x₁ := by
  rw [isDeflatedSystemSol_iff] at hsol
  rcases hsol with ⟨hFx, hmy⟩
  refine ⟨hFx, by rw [hmy, EReal.toReal_coe], fun heq ↦ ?_⟩
  rw [heq, hm_top] at hmy
  exact EReal.coe_ne_top y hmy.symm

/-- If `F x = 0`, `mExt` is bounded below by a finite constant `B`, `mExt x₁ = ⊤`, and
`mExt x ≤ (y : EReal)` for finite `y : ℝ`, then `mExt x` is finite
(`((mExt x).toReal : EReal) = mExt x`), `(mExt x).toReal ≤ y`, `(x, (mExt x).toReal)` solves
`IsDeflatedSystemSol F mExt`, and `x ≠ x₁`. -/
theorem isDeflatedSystemSol_toReal_of_le_of_bdd {E G : Type*} [Zero G]
    {F : E → G} {mExt : E → EReal} {x x₁ : E} {y : ℝ}
    (hF : F x = 0) (hm_le : mExt x ≤ (y : EReal))
    (hbdd : ∃ B : ℝ, ∀ z, (B : EReal) ≤ mExt z) (hm_top : mExt x₁ = ⊤) :
    ((mExt x).toReal : EReal) = mExt x ∧ (mExt x).toReal ≤ y ∧
      IsDeflatedSystemSol F mExt x (mExt x).toReal ∧ x ≠ x₁ := by
  rcases hbdd with ⟨B, hB⟩
  have hne_top : mExt x ≠ ⊤ := fun ht ↦ EReal.coe_ne_top y (top_unique (ht ▸ hm_le))
  have hne_bot : mExt x ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot B (eq_bot_iff.mpr (hb ▸ hB x))
  have hfin : ((mExt x).toReal : EReal) = mExt x := EReal.coe_toReal hne_top hne_bot
  have hle_real : (mExt x).toReal ≤ y := EReal.coe_le_coe_iff.mp (hfin.symm ▸ hm_le)
  have hsol : IsDeflatedSystemSol F mExt x (mExt x).toReal :=
    (isDeflatedSystemSol_iff F mExt x (mExt x).toReal).mpr ⟨hF, hfin.symm⟩
  exact ⟨hfin, hle_real, hsol, (isDeflatedSystemSol_ne_of_eq_top hsol hm_top).2.2⟩

/-- Exact characterization of `IsDeflatedSystemSol` for the single-point power-law deflation
weight `powerDeflationExt p σ x₁`. -/
theorem isDeflatedSystemSol_powerDeflationExt_iff {E G : Type*} [NormedAddCommGroup E] [Zero G]
    (F : E → G) (p σ : ℝ) (x₁ x : E) (y : ℝ) :
    IsDeflatedSystemSol F (powerDeflationExt p σ x₁) x y ↔
      F x = 0 ∧ x ≠ x₁ ∧ powerDeflation p σ x₁ x = y := by
  rw [isDeflatedSystemSol_iff]
  refine and_congr_right fun _ ↦ ?_
  by_cases hx : x = x₁
  · subst hx
    rw [powerDeflationExt_self]
    exact ⟨fun h ↦ False.elim (EReal.coe_ne_top y h.symm), fun h ↦ False.elim (h.1 rfl)⟩
  · rw [powerDeflationExt_apply_ne p σ hx, EReal.coe_eq_coe_iff]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- For `0 < p` and `σ < y`, `IsDeflatedSystemSol` for `powerDeflationExt p σ x₁` is equivalent to
`F x = 0` together with the exact sphere equation `‖x - x₁‖ ^ p = (y - σ)⁻¹`. -/
theorem isDeflatedSystemSol_powerDeflationExt_iff_pow_eq {E G : Type*} [NormedAddCommGroup E]
    [Zero G] (F : E → G) {p σ y : ℝ} (hp : 0 < p) (hσy : σ < y) (x₁ x : E) :
    IsDeflatedSystemSol F (powerDeflationExt p σ x₁) x y ↔
      F x = 0 ∧ ‖x - x₁‖ ^ p = (y - σ)⁻¹ := by
  rw [isDeflatedSystemSol_powerDeflationExt_iff]
  refine and_congr_right fun _ ↦ ?_
  have hyσ : 0 < y - σ := sub_pos.mpr hσy
  constructor
  · rintro ⟨hx, heq⟩
    rw [powerDeflation_def] at heq
    have hnorm : 0 < ‖x - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hinv : (‖x - x₁‖ ^ p)⁻¹ = y - σ := by
      rw [← Real.rpow_neg hnorm.le]
      linarith
    rw [← hinv, inv_inv]
  · intro heq
    have hpow_pos : 0 < ‖x - x₁‖ ^ p := by rw [heq]; exact inv_pos.mpr hyσ
    have hnorm_pos : 0 < ‖x - x₁‖ := by
      by_contra h
      push Not at h
      have h0 : ‖x - x₁‖ = 0 := le_antisymm h (norm_nonneg _)
      rw [h0, Real.zero_rpow hp.ne'] at hpow_pos
      exact lt_irrefl 0 hpow_pos
    refine ⟨sub_ne_zero.mp (norm_pos_iff.mp hnorm_pos), ?_⟩
    rw [powerDeflation_def, Real.rpow_neg hnorm_pos.le, heq, inv_inv]
    ring

/-- Exact characterization of `IsDeflatedSystemSol` for the multi-point summed power-law deflation
weight `sumPowerDeflationExt p σ xs`. -/
theorem isDeflatedSystemSol_sumPowerDeflationExt_iff {E G : Type*} [NormedAddCommGroup E] [Zero G]
    {k : ℕ} (F : E → G) (p σ : ℝ) (xs : Fin k → E) (x : E) (y : ℝ) :
    IsDeflatedSystemSol F (sumPowerDeflationExt p σ xs) x y ↔
      F x = 0 ∧ (∀ j, x ≠ xs j) ∧ sumPowerDeflation p σ xs x = y := by
  rw [isDeflatedSystemSol_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro heq
    have hall : ∀ j, x ≠ xs j := ((sumPowerDeflationExt_le_coe_iff p σ y xs x).mp heq.le).1
    have hsum_eq : sumPowerDeflationExt p σ xs x = (sumPowerDeflation p σ xs x : EReal) := by
      rw [sumPowerDeflationExt_def, sumPowerDeflation_def, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ powerDeflationExt_apply_ne p σ (hall j)
    rw [hsum_eq, EReal.coe_eq_coe_iff] at heq
    exact ⟨hall, heq⟩
  · rintro ⟨hall, heq⟩
    have hsum_eq : sumPowerDeflationExt p σ xs x = (sumPowerDeflation p σ xs x : EReal) := by
      rw [sumPowerDeflationExt_def, sumPowerDeflation_def, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ powerDeflationExt_apply_ne p σ (hall j)
    rw [hsum_eq, EReal.coe_eq_coe_iff]
    exact heq

/-- Exact characterization of `IsDeflatedSystemSol` for the hyper-ball deflation weight
`hyperballDeflationExt r p x₁`. -/
theorem isDeflatedSystemSol_hyperballDeflationExt_iff {E G : Type*} [NormedAddCommGroup E]
    [Zero G] (F : E → G) (r p : ℝ) (x₁ x : E) (y : ℝ) :
    IsDeflatedSystemSol F (hyperballDeflationExt r p x₁) x y ↔
      F x = 0 ∧ r < ‖x - x₁‖ ∧ hyperballDeflation r p x₁ x = y := by
  rw [isDeflatedSystemSol_iff]
  refine and_congr_right fun _ ↦ ?_
  by_cases h : ‖x - x₁‖ ≤ r
  · rw [hyperballDeflationExt_apply_of_le r p h]
    exact ⟨fun ht ↦ False.elim (EReal.coe_ne_top y ht.symm),
      fun hp ↦ False.elim ((not_lt.mpr h) hp.1)⟩
  · have hgt : r < ‖x - x₁‖ := lt_of_not_ge h
    rw [hyperballDeflationExt_apply_of_gt r p hgt, EReal.coe_eq_coe_iff]
    exact ⟨fun heq ↦ ⟨hgt, heq⟩, fun hp ↦ hp.2⟩

/-- Exact characterization of `IsDeflatedSystemSol` for the multi-point summed hyper-ball
deflation weight `sumHyperballDeflationExt r p xs`. -/
theorem isDeflatedSystemSol_sumHyperballDeflationExt_iff {E G : Type*} [NormedAddCommGroup E]
    [Zero G] {k : ℕ} (F : E → G) (r p : ℝ) (xs : Fin k → E) (x : E) (y : ℝ) :
    IsDeflatedSystemSol F (sumHyperballDeflationExt r p xs) x y ↔
      F x = 0 ∧ (∀ j, r < ‖x - xs j‖) ∧ sumHyperballDeflation r p xs x = y := by
  rw [isDeflatedSystemSol_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro heq
    have hall : ∀ j, r < ‖x - xs j‖ :=
      ((sumHyperballDeflationExt_le_coe_iff r p y xs x).mp heq.le).1
    have hsum_eq : sumHyperballDeflationExt r p xs x =
        (sumHyperballDeflation r p xs x : EReal) := by
      rw [sumHyperballDeflationExt_def, sumHyperballDeflation_def, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ hyperballDeflationExt_apply_of_gt r p (hall j)
    rw [hsum_eq, EReal.coe_eq_coe_iff] at heq
    exact ⟨hall, heq⟩
  · rintro ⟨hall, heq⟩
    have hsum_eq : sumHyperballDeflationExt r p xs x =
        (sumHyperballDeflation r p xs x : EReal) := by
      rw [sumHyperballDeflationExt_def, sumHyperballDeflation_def, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ hyperballDeflationExt_apply_of_gt r p (hall j)
    rw [hsum_eq, EReal.coe_eq_coe_iff]
    exact heq

end NonlinearSystemConstraint

/-! ### 2. Boundary-Equality Sharpness for Constant-Bound Deflation -/

section BoundarySharpness

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (j : Fin 2) : StrongDual ℝ R2 :=
  EuclideanSpace.proj (𝕜 := ℝ) j

private def boxEq2 (x : R2) (_ : Fin 1) : ℝ := x 1
private def boxLower2 : Fin 2 → ℝ := fun _ ↦ -2
private def boxUpper2 : Fin 2 → ℝ := fun _ ↦ 2

private noncomputable def sphereQuadObj (x : R2) : ℝ := (x 0) ^ 2 + (x 1) ^ 2
private noncomputable def origin2 : R2 := WithLp.toLp 2 ![0, 0]
private noncomputable def dwX1 : R2 := WithLp.toLp 2 ![-1, 0]
private noncomputable def dwX2 : R2 := WithLp.toLp 2 ![1, 0]

private lemma contDiff_boxEq2 (i : Fin 1) : ContDiff ℝ ⊤ (fun z : R2 ↦ boxEq2 z i) :=
  (proj2 1).contDiff

private lemma fderiv_boxEq2 (x : R2) : fderiv ℝ (fun z : R2 ↦ boxEq2 z 0) x = proj2 1 :=
  (proj2 1).hasFDerivAt.fderiv

private lemma gradient_boxEq2 (i : Fin 1) (x : R2) :
    ∇ (fun z : R2 ↦ boxEq2 z i) x = EuclideanSpace.single 1 (1 : ℝ) := by
  have h : HasGradientAt (fun z : R2 ↦ boxEq2 z i) (EuclideanSpace.single 1 (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact ((proj2 1).hasFDerivAt (x := x)).congr_fderiv (by
      ext v
      simp [proj2, EuclideanSpace.inner_single_left])
  exact h.gradient

private lemma contDiff_sphereQuadObj : ContDiff ℝ ⊤ sphereQuadObj :=
  ((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)

private lemma gradient_sphereQuadObj (x : R2) :
    ∇ sphereQuadObj x = WithLp.toLp 2 ![2 * x 0, 2 * x 1] := by
  have h0 : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2) ((2 * x 0) • proj2 0) x := by
    simpa [pow_one, mul_comm] using (proj2 0).hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun y : R2 ↦ (y 1) ^ 2) ((2 * x 1) • proj2 1) x := by
    simpa [pow_one, mul_comm] using (proj2 1).hasFDerivAt.pow 2
  have hg : HasGradientAt sphereQuadObj (WithLp.toLp 2 ![2 * x 0, 2 * x 1]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (h0.fun_add h1).congr_fderiv (by
      ext v
      simp [proj2, PiLp.inner_apply, Fin.sum_univ_two, mul_comm])
  exact hg.gradient

private lemma box_strict_dwX2 (j : Fin 2) :
    boxLower2 j < dwX2 j ∧ dwX2 j < boxUpper2 j := by
  fin_cases j
  · change -2 < dwX2 0 ∧ dwX2 0 < 2
    have : dwX2 0 = 1 := rfl
    rw [this]; norm_num
  · change -2 < dwX2 1 ∧ dwX2 1 < 2
    have : dwX2 1 = 0 := rfl
    rw [this]; norm_num

private lemma norm_dwX2_sub_origin2 : ‖dwX2 - origin2‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 2, ‖(dwX2 - origin2) i‖ ^ 2 = 1 := by
    simp [dwX2, origin2, Fin.sum_univ_two]
  rw [hsum, Real.sqrt_one]

/-- **Sharpness of strict inequality in constant-bound deflation**:
there exists a smooth two-dimensional box-constrained nonlinear program whose deflated root
`x₁ = (0, 0)` satisfies `IsBoxKKTPoint`, while `x = (1, 0)` lies on the active constant-bound
deflation boundary `powerDeflation 2 1 x₁ x = M` (`¬ powerDeflationExt 2 1 x₁ x < (M : EReal)`),
satisfies `IsDeflatedConstBoxKKTPoint` with strictly positive deflation multiplier `η > 0` and
`(deflatedConstBoxNLP ...).HasLICQ x`, yet fails `IsBoxKKTPoint` for every multiplier triple
`(lam, zPlus, zMinus)` on the undeflated `boxNLP`. -/
theorem exists_deflatedConstBoxNLP_active_not_isBoxKKTPoint :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (l u : Fin 2 → ℝ)
      (x₁ x : EuclideanSpace ℝ (Fin 2)) (M η : ℝ)
      (lam₀ : Fin 1 → ℝ) (zP₀ zM₀ : Fin 2 → ℝ),
      ContDiff ℝ ⊤ f ∧
      (∀ i, ContDiff ℝ ⊤ (fun z ↦ c z i)) ∧
      IsBoxKKTPoint f c l u x₁ 0 0 0 ∧
      0 < η ∧
      powerDeflation 2 1 x₁ x = M ∧
      ¬ powerDeflationExt 2 1 x₁ x < (M : EReal) ∧
      IsDeflatedConstBoxKKTPoint f c l u (powerDeflation 2 1 x₁) M x lam₀ zP₀ zM₀ η ∧
      (deflatedConstBoxNLP f c l u (powerDeflation 2 1 x₁) M).HasLICQ x ∧
      ∀ (lam : Fin 1 → ℝ) (zPlus zMinus : Fin 2 → ℝ),
        ¬ IsBoxKKTPoint f c l u x lam zPlus zMinus := by
  let M : ℝ := 2
  let η : ℝ := 1
  let P := deflatedConstBoxNLP sphereQuadObj boxEq2 boxLower2 boxUpper2
    (powerDeflation 2 1 origin2) M
  have hkkt_x1 : IsBoxKKTPoint sphereQuadObj boxEq2 boxLower2 boxUpper2 origin2 0 0 0 := by
    rw [isBoxKKTPoint_iff]
    refine ⟨?_, fun _ ↦ rfl, ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl, by simp, by simp⟩
    · ext k
      fin_cases k <;> simp [gradient_sphereQuadObj, origin2]
    · intro j
      fin_cases j <;> (change -2 ≤ origin2 _ ∧ origin2 _ ≤ 2; simp [origin2])
  have hne : dwX2 ≠ origin2 := fun h ↦ by
    have := norm_dwX2_sub_origin2; rw [h, sub_self, norm_zero] at this; norm_num at this
  have hm_eq : powerDeflation 2 1 origin2 dwX2 = M := by
    rw [powerDeflation_def, norm_dwX2_sub_origin2]; norm_num [M]
  have hm_not_lt : ¬ powerDeflationExt 2 1 origin2 dwX2 < (M : EReal) := by
    rw [powerDeflationExt_apply_ne 2 1 hne, hm_eq]
    exact lt_irrefl _
  have hgrad_m : ∇ (powerDeflation 2 1 origin2) dwX2 = WithLp.toLp 2 ![-2, 0] := by
    rw [(hasGradientAt_powerDeflation 2 1 hne).gradient, norm_dwX2_sub_origin2]
    ext k
    fin_cases k <;> simp [dwX2, origin2]
  have hkkt_defl : IsDeflatedConstBoxKKTPoint sphereQuadObj boxEq2 boxLower2 boxUpper2
      (powerDeflation 2 1 origin2) M dwX2 0 0 0 η := by
    rw [isDeflatedConstBoxKKTPoint_iff]
    refine ⟨?_, fun _ ↦ rfl, hm_eq.le, fun j ↦
        ⟨(box_strict_dwX2 j).1.le, (box_strict_dwX2 j).2.le⟩,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, by norm_num [η], by simp, by simp, by rw [hm_eq]; ring⟩
    rw [gradient_sphereQuadObj, hgrad_m]
    ext k
    fin_cases k <;> simp [dwX2, η]
  have hlicq_defl : P.HasLICQ dwX2 := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero dwX2]
    intro μ lam hzero hsum
    have hact_box : ∀ j : Fin 2 ⊕ Fin 2, Sum.inl j ∉ P.activeSet dwX2 := by
      rintro (j | j) hj
      · rw [P.mem_activeSet_iff, deflatedConstBoxNLP_ineqCon_inl_inl] at hj
        linarith [(box_strict_dwX2 j).2]
      · rw [P.mem_activeSet_iff, deflatedConstBoxNLP_ineqCon_inl_inr] at hj
        linarith [(box_strict_dwX2 j).1]
    have hlam_box : ∀ j : Fin 2 ⊕ Fin 2, lam (Sum.inl j) = 0 := fun j ↦ hzero _ (hact_box j)
    rw [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      at hsum
    have hunit : (∑ a : Unit, lam (Sum.inr a) • fderiv ℝ (P.ineqCon (Sum.inr a)) dwX2) =
        lam (Sum.inr ()) • fderiv ℝ (P.ineqCon (Sum.inr ())) dwX2 := Fintype.sum_unique _
    have hzero_box : (∑ j : Fin 2 ⊕ Fin 2, lam (Sum.inl j) •
        fderiv ℝ (P.ineqCon (Sum.inl j)) dwX2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hlam_box j, zero_smul]
    have heq0 : fderiv ℝ (P.eqCon 0) dwX2 = proj2 1 := by
      have hfun : P.eqCon 0 = fun z : R2 ↦ boxEq2 z 0 :=
        funext fun z ↦ deflatedConstBoxNLP_eqCon _ _ _ _ _ _ 0 z
      rw [hfun, fderiv_boxEq2]
    have hinr_d : fderiv ℝ (P.ineqCon (Sum.inr ())) dwX2 =
        -(((-2 * ‖dwX2 - origin2‖ ^ (-(2 : ℝ) - 2)) • innerSL ℝ (dwX2 - origin2))) := by
      have hfun : P.ineqCon (Sum.inr ()) = fun z : R2 ↦ M - powerDeflation 2 1 origin2 z :=
        funext fun z ↦ deflatedConstBoxNLP_ineqCon_inr _ _ _ _ _ _ z
      rw [hfun]
      have hd := ((hasFDerivAt_const M dwX2).fun_sub
        (hasFDerivAt_powerDeflation 2 1 hne)).fderiv
      rwa [zero_sub] at hd
    rw [hzero_box, hunit, zero_add, heq0, hinr_d, norm_dwX2_sub_origin2] at hsum
    have hμ0 : μ 0 = 0 := by
      have hev := congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![0, 1])) hsum
      simpa [proj2, dwX2, origin2, innerSL_apply_apply,
        PiLp.inner_apply, Fin.sum_univ_two] using hev
    have hlam_inr : lam (Sum.inr ()) = 0 := by
      have hev := congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![1, 0])) hsum
      simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        proj2, PiLp.proj_apply, dwX2, origin2, zero_apply] at hev
      norm_num at hev
      exact hev
    refine ⟨funext fun i ↦ by fin_cases i; exact hμ0, funext ?_⟩
    rintro (j | ⟨⟩)
    · exact hlam_box j
    · exact hlam_inr
  have hnot_box_kkt : ∀ (lam : Fin 1 → ℝ) (zPlus zMinus : Fin 2 → ℝ),
      ¬ IsBoxKKTPoint sphereQuadObj boxEq2 boxLower2 boxUpper2 dwX2 lam zPlus zMinus := by
    intro lam zPlus zMinus hk
    have hzP0 : zPlus 0 = 0 := by
      have hc := hk.compl_upper 0
      change (1 - 2 : ℝ) * zPlus 0 = 0 at hc
      linarith
    have hzM0 : zMinus 0 = 0 := by
      have hc := hk.compl_lower 0
      change (1 - (-2) : ℝ) * zMinus 0 = 0 at hc
      linarith
    have hstat0 := congr_arg (fun v : R2 ↦ v 0) hk.stationarity
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      gradient_sphereQuadObj, gradient_boxEq2] at hstat0
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hzP0, hzM0, dwX2] at hstat0
    change (2 * 1 + lam 0 * (EuclideanSpace.single 1 (1 : ℝ) : R2) 0 + 0 - 0 : ℝ) = 0 at hstat0
    simp at hstat0
  exact ⟨sphereQuadObj, boxEq2, boxLower2, boxUpper2, origin2, dwX2, M, η, 0, 0, 0,
    contDiff_sphereQuadObj, contDiff_boxEq2, hkkt_x1, by norm_num [η], hm_eq, hm_not_lt,
    hkkt_defl, hlicq_defl, hnot_box_kkt⟩

end BoundarySharpness

/-! ### 3. Non-Degenerate Two-Dimensional Double-Well Witnesses -/

section DoubleWellWitnesses

private noncomputable def doubleWellObj (x : R2) : ℝ :=
  ((x 0) ^ 2 - 1) ^ 2 + (x 1) ^ 2

private noncomputable def doubleWellSys (x : R2) : R2 :=
  WithLp.toLp 2 ![(x 0) ^ 2 - 1, x 1]

private lemma contDiff_doubleWellObj : ContDiff ℝ ⊤ doubleWellObj :=
  ((((proj2 0).contDiff.pow 2).sub contDiff_const).pow 2).add ((proj2 1).contDiff.pow 2)

private lemma gradient_doubleWellObj_eq_zero {x : R2}
    (hx0 : (x 0) ^ 2 = 1) (hx1 : x 1 = 0) :
    ∇ doubleWellObj x = 0 := by
  have h1 : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2 - 1) ((2 * x 0) • proj2 0) x := by
    simpa [pow_one, mul_comm] using ((proj2 0).hasFDerivAt.pow 2).sub_const 1
  have hsq : HasFDerivAt (fun y : R2 ↦ ((y 0) ^ 2 - 1) ^ 2)
      ((2 * ((x 0) ^ 2 - 1)) • ((2 * x 0) • proj2 0)) x := by
    simpa [pow_one] using h1.pow 2
  have hy1 : HasFDerivAt (fun y : R2 ↦ (y 1) ^ 2) ((2 * x 1) • proj2 1) x := by
    simpa [pow_one, mul_comm] using (proj2 1).hasFDerivAt.pow 2
  have hsum : HasFDerivAt doubleWellObj
      ((2 * ((x 0) ^ 2 - 1)) • ((2 * x 0) • proj2 0) + (2 * x 1) • proj2 1) x :=
    hsq.fun_add hy1
  have hf0 : fderiv ℝ doubleWellObj x = 0 := by
    rw [hsum.fderiv, hx0, hx1]
    simp
  apply (InnerProductSpace.toDual ℝ R2).injective
  rw [toDual_gradient, map_zero, hf0]

private lemma box_strict_dwX1 (j : Fin 2) :
    boxLower2 j < dwX1 j ∧ dwX1 j < boxUpper2 j := by
  fin_cases j
  · change -2 < dwX1 0 ∧ dwX1 0 < 2
    have : dwX1 0 = -1 := rfl
    rw [this]; norm_num
  · change -2 < dwX1 1 ∧ dwX1 1 < 2
    have : dwX1 1 = 0 := rfl
    rw [this]; norm_num

private lemma hasLICQ_boxNLP_of_strict {x : R2}
    (hstrict : ∀ j : Fin 2, boxLower2 j < x j ∧ x j < boxUpper2 j) :
    (boxNLP doubleWellObj boxEq2 boxLower2 boxUpper2).HasLICQ x := by
  let B := boxNLP doubleWellObj boxEq2 boxLower2 boxUpper2
  rw [B.hasLICQ_iff_forall_sum_eq_zero x]
  intro μ lam hzero hsum
  have hact : ∀ j : Fin 2 ⊕ Fin 2, j ∉ B.activeSet x := by
    rintro (j | j) hj
    · rw [B.mem_activeSet_iff, boxNLP_ineqCon_inl] at hj; linarith [(hstrict j).2]
    · rw [B.mem_activeSet_iff, boxNLP_ineqCon_inr] at hj; linarith [(hstrict j).1]
  have hlam : lam = 0 := funext fun j ↦ hzero j (hact j)
  have hsum_z : (∑ j : Fin 2 ⊕ Fin 2, lam j • fderiv ℝ (B.ineqCon j) x) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hlam, Pi.zero_apply, zero_smul]
  rw [hsum_z, add_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
  have hc0 : fderiv ℝ (B.eqCon 0) x = proj2 1 := by
    have hfun : B.eqCon 0 = fun z : R2 ↦ boxEq2 z 0 := funext fun z ↦ boxNLP_eqCon _ _ _ _ 0 z
    rw [hfun, fderiv_boxEq2]
  rw [hc0] at hsum
  have hμ0 : μ 0 = 0 := by
    simpa [proj2] using congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![0, 1])) hsum
  exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, hlam⟩

private lemma isBoxKKTPoint_dwX1 :
    IsBoxKKTPoint doubleWellObj boxEq2 boxLower2 boxUpper2 dwX1 0 0 0 := by
  rw [isBoxKKTPoint_iff]
  refine ⟨?_, fun _ ↦ rfl, fun j ↦ ⟨(box_strict_dwX1 j).1.le, (box_strict_dwX1 j).2.le⟩,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, by simp, by simp⟩
  have hgrad : ∇ doubleWellObj dwX1 = 0 :=
    gradient_doubleWellObj_eq_zero (by change (-1 : ℝ) ^ 2 = 1; norm_num) rfl
  simp [hgrad]

private lemma norm_dwX2_sub_dwX1 : ‖dwX2 - dwX1‖ = 2 := by
  rw [EuclideanSpace.norm_eq]
  have hx : dwX2 - dwX1 = WithLp.toLp 2 ![2, 0] := by
    ext k; fin_cases k <;> simp [dwX2, dwX1]; norm_num
  have hsum : ∑ i : Fin 2, ‖(dwX2 - dwX1) i‖ ^ 2 = 4 := by
    rw [hx, Fin.sum_univ_two]; norm_num
  rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma dwX2_ne_dwX1 : dwX2 ≠ dwX1 := fun h ↦ by
  have := norm_dwX2_sub_dwX1; rw [h, sub_self, norm_zero] at this; norm_num at this

private lemma powerDeflation_dwX2 : powerDeflation 2 1 dwX1 dwX2 = 5 / 4 := by
  rw [powerDeflation_def, norm_dwX2_sub_dwX1]; norm_num

/-- **Two-dimensional non-convex double-well witness for slack-variable box-NLP deflation**:
on `EuclideanSpace ℝ (Fin 2)` with $f(x) = (x_0^2 - 1)^2 + x_1^2$, $c(x)_0 = x_1$,
$l = (-2, -2)$, $u = (2, 2)$, the deflated root `x₁ = (-1, 0)` is a regular KKT point of the
undeflated `boxNLP`, and the distinct solution `x₂ = (1, 0)` with slack `y = 5 / 4` satisfies all
hypotheses of `lemma_deflatedVarBoxNLP_power`, yielding `IsBoxKKTPoint`, `(boxNLP).HasLICQ x₂`,
`x₂ ≠ x₁`, and `(y - 1) ^ (-(2 : ℝ)⁻¹) ≤ ‖x₂ - x₁‖`. -/
theorem exists_deflatedVarBoxNLP_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (l u : Fin 2 → ℝ)
      (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (y : ℝ)
      (lam : Fin 1 → ℝ) (zPlus zMinus : Fin 2 → ℝ),
      ContDiff ℝ ⊤ f ∧
      (∀ i, ContDiff ℝ ⊤ (fun z ↦ c z i)) ∧
      IsBoxKKTPoint f c l u x₁ 0 0 0 ∧
      (boxNLP f c l u).HasLICQ x₁ ∧
      IsDeflatedVarBoxKKTPoint f c l u (powerDeflation 2 1 x₁) x₂ y lam zPlus zMinus 0 ∧
      (deflatedVarBoxNLP f c l u (powerDeflation 2 1 x₁)).HasLICQ (x₂, y) ∧
      powerDeflationExt 2 1 x₁ x₂ ≤ (y : EReal) ∧
      IsBoxKKTPoint f c l u x₂ lam zPlus zMinus ∧
      (boxNLP f c l u).HasLICQ x₂ ∧ x₂ ≠ x₁ ∧
      (y - 1) ^ (-(2 : ℝ)⁻¹) ≤ ‖x₂ - x₁‖ := by
  let y : ℝ := 5 / 4
  have hgrad2 : ∇ doubleWellObj dwX2 = 0 :=
    gradient_doubleWellObj_eq_zero (by change (1 : ℝ) ^ 2 = 1; norm_num) rfl
  have hkkt : IsDeflatedVarBoxKKTPoint doubleWellObj boxEq2 boxLower2 boxUpper2
      (powerDeflation 2 1 dwX1) dwX2 y 0 0 0 0 := by
    rw [isDeflatedVarBoxKKTPoint_iff]
    refine ⟨by simp [hgrad2], rfl, fun _ ↦ rfl, powerDeflation_dwX2.le,
      fun j ↦ ⟨(box_strict_dwX2 j).1.le, (box_strict_dwX2 j).2.le⟩,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, le_rfl, by simp, by simp, by simp⟩
  have hlicq : (deflatedVarBoxNLP doubleWellObj boxEq2 boxLower2 boxUpper2
      (powerDeflation 2 1 dwX1)).HasLICQ (dwX2, y) :=
    (hasLICQ_deflatedVarBoxNLP_iff
      (fun i ↦ (contDiff_boxEq2 i).contDiffAt.differentiableAt (by decide))
      (hasFDerivAt_powerDeflation 2 1 dwX2_ne_dwX1).differentiableAt).mpr
      (hasLICQ_boxNLP_of_strict box_strict_dwX2)
  have hm_le : powerDeflationExt 2 1 dwX1 dwX2 ≤ (y : EReal) := by
    rw [powerDeflationExt_apply_ne 2 1 dwX2_ne_dwX1, EReal.coe_le_coe_iff, powerDeflation_dwX2]
  obtain ⟨_, hkkt_box, hlicq_box, hne, hdist⟩ := lemma_deflatedVarBoxNLP_power
    (by norm_num) (by norm_num [y]) hkkt hlicq
    (contDiff_doubleWellObj.contDiffAt.differentiableAt (by decide))
    (fun i ↦ (contDiff_boxEq2 i).contDiffAt.differentiableAt (by decide)) hm_le
  exact ⟨doubleWellObj, boxEq2, boxLower2, boxUpper2, dwX1, dwX2, y, 0, 0, 0,
    contDiff_doubleWellObj, contDiff_boxEq2, isBoxKKTPoint_dwX1,
    hasLICQ_boxNLP_of_strict box_strict_dwX1, hkkt, hlicq, hm_le, hkkt_box, hlicq_box, hne, hdist⟩

/-- **Two-dimensional non-convex double-well witness for constant-bound box-NLP deflation**:
on the same double-well box-NLP with constant threshold `M = 2` (strictly above
`powerDeflation 2 1 x₁ x₂ = 5 / 4`), the deflated root `x₁ = (-1, 0)` is a regular KKT point of
`boxNLP` and `x₂ = (1, 0)` satisfies all hypotheses of `lemma_deflatedConstBoxNLP_power`, yielding
`IsBoxKKTPoint`, `(boxNLP).HasLICQ x₂`, `x₂ ≠ x₁`, and `(M - 1)⁻¹ < ‖x₂ - x₁‖ ^ (2 : ℝ)`. -/
theorem exists_deflatedConstBoxNLP_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (l u : Fin 2 → ℝ)
      (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (M : ℝ)
      (lam : Fin 1 → ℝ) (zPlus zMinus : Fin 2 → ℝ),
      ContDiff ℝ ⊤ f ∧
      (∀ i, ContDiff ℝ ⊤ (fun z ↦ c z i)) ∧
      IsBoxKKTPoint f c l u x₁ 0 0 0 ∧
      (boxNLP f c l u).HasLICQ x₁ ∧
      IsDeflatedConstBoxKKTPoint f c l u (powerDeflation 2 1 x₁) M x₂ lam zPlus zMinus 0 ∧
      (deflatedConstBoxNLP f c l u (powerDeflation 2 1 x₁) M).HasLICQ x₂ ∧
      powerDeflationExt 2 1 x₁ x₂ < (M : EReal) ∧
      IsBoxKKTPoint f c l u x₂ lam zPlus zMinus ∧
      (boxNLP f c l u).HasLICQ x₂ ∧ x₂ ≠ x₁ ∧
      (M - 1)⁻¹ < ‖x₂ - x₁‖ ^ (2 : ℝ) := by
  let M : ℝ := 2
  have hm_lt_real : powerDeflation 2 1 dwX1 dwX2 < M := by
    rw [powerDeflation_dwX2]; norm_num [M]
  have hgrad2 : ∇ doubleWellObj dwX2 = 0 :=
    gradient_doubleWellObj_eq_zero (by change (1 : ℝ) ^ 2 = 1; norm_num) rfl
  have hkkt : IsDeflatedConstBoxKKTPoint doubleWellObj boxEq2 boxLower2 boxUpper2
      (powerDeflation 2 1 dwX1) M dwX2 0 0 0 0 := by
    rw [isDeflatedConstBoxKKTPoint_iff]
    refine ⟨by simp [hgrad2], fun _ ↦ rfl, hm_lt_real.le,
      fun j ↦ ⟨(box_strict_dwX2 j).1.le, (box_strict_dwX2 j).2.le⟩,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, le_rfl, by simp, by simp, by simp⟩
  have hlicq : (deflatedConstBoxNLP doubleWellObj boxEq2 boxLower2 boxUpper2
      (powerDeflation 2 1 dwX1) M).HasLICQ dwX2 :=
    (hasLICQ_deflatedConstBoxNLP_iff_of_strict _ _ _ _ _ M hm_lt_real).mpr
      (hasLICQ_boxNLP_of_strict box_strict_dwX2)
  have hm_lt : powerDeflationExt 2 1 dwX1 dwX2 < (M : EReal) := by
    rw [powerDeflationExt_apply_ne 2 1 dwX2_ne_dwX1, EReal.coe_lt_coe_iff]
    exact hm_lt_real
  obtain ⟨_, hkkt_box, hlicq_box, hne, hdist⟩ := lemma_deflatedConstBoxNLP_power
    (by norm_num) (by norm_num [M]) hkkt hlicq hm_lt
  exact ⟨doubleWellObj, boxEq2, boxLower2, boxUpper2, dwX1, dwX2, M, 0, 0, 0,
    contDiff_doubleWellObj, contDiff_boxEq2, isBoxKKTPoint_dwX1,
    hasLICQ_boxNLP_of_strict box_strict_dwX1, hkkt, hlicq, hm_lt, hkkt_box, hlicq_box, hne, hdist⟩

/-- **Two-dimensional non-linear system witness for `IsDeflatedSystemSol`**:
for $F(x) = (x_0^2 - 1, x_1)$ on `EuclideanSpace ℝ (Fin 2)`, the prior root `x₁ = (-1, 0)`
satisfies `F x₁ = 0` and is excluded from `IsDeflatedSystemSol F (powerDeflationExt 2 1 x₁) x₁ y`
for every finite `y : ℝ`, whereas the distinct root `x₂ = (1, 0)` with `y = 5 / 4` satisfies
`IsDeflatedSystemSol`, `F x₂ = 0`, `x₂ ≠ x₁`, and `‖x₂ - x₁‖ ^ (2 : ℝ) = (y - 1)⁻¹`. -/
theorem exists_deflatedSystemSol_witness_fin2 :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (y : ℝ),
      F x₁ = 0 ∧
      (∀ y' : ℝ, ¬ IsDeflatedSystemSol F (powerDeflationExt 2 1 x₁) x₁ y') ∧
      IsDeflatedSystemSol F (powerDeflationExt 2 1 x₁) x₂ y ∧
      F x₂ = 0 ∧ x₂ ≠ x₁ ∧
      ‖x₂ - x₁‖ ^ (2 : ℝ) = (y - 1)⁻¹ := by
  let y : ℝ := 5 / 4
  have hF1 : doubleWellSys dwX1 = 0 := by
    ext k; fin_cases k <;> simp [doubleWellSys, dwX1]
  have hF2 : doubleWellSys dwX2 = 0 := by
    ext k; fin_cases k <;> simp [doubleWellSys, dwX2]
  have hnot1 : ∀ y' : ℝ,
      ¬ IsDeflatedSystemSol doubleWellSys (powerDeflationExt 2 1 dwX1) dwX1 y' := fun y' hs ↦
    (isDeflatedSystemSol_ne_of_eq_top hs (powerDeflationExt_self 2 1 dwX1)).2.2 rfl
  have hsol2 : IsDeflatedSystemSol doubleWellSys (powerDeflationExt 2 1 dwX1) dwX2 y :=
    (isDeflatedSystemSol_powerDeflationExt_iff doubleWellSys 2 1 dwX1 dwX2 y).mpr
      ⟨hF2, dwX2_ne_dwX1, powerDeflation_dwX2⟩
  have hpow := (isDeflatedSystemSol_powerDeflationExt_iff_pow_eq doubleWellSys
    (by norm_num) (by norm_num [y]) dwX1 dwX2).mp hsol2
  exact ⟨doubleWellSys, dwX1, dwX2, y, hF1, hnot1, hsol2, hF2, dwX2_ne_dwX1, hpow.2⟩

end DoubleWellWitnesses

end Papers.arxiv_2201_11926
