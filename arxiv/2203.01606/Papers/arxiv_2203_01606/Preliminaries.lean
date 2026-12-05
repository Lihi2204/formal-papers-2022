module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Ensemble Methods for Robust
   Support Vector Machines using Integer Programming", arXiv:2203.01606 (v1),
   https://arxiv.org/abs/2203.01606. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import TauCeti.Analysis.Normed.Lp.PiLp

import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm

/-!
# Preliminaries: Norms, Dual Norms, and Support Vector Machines

Foundational notation, norm-ball uncertainty sets, dual norms, classical linear support vector
machines, and robust support vector machines from Jannis Kurtz, *Ensemble Methods for Robust
Support Vector Machines using Integer Programming* (`arXiv:2203.01606v1`), formalized in Lean with
standard axioms.

## Main declarations

- **Seminorms, uncertainty sets, and $\ell_p$ norms**: `IsDefinite`, `seminorm_eq_zero_iff`,
  `seminorm_pos_iff`, `exists_seminorm_le_mul_norm`, `continuous_seminorm`,
  `exists_pos_mul_norm_le_seminorm`, `uncertaintySet`, `mem_uncertaintySet`, `lpSeminorm`,
  `lpSeminorm_apply`, `lpSeminorm_one_apply`, `lpSeminorm_two_sq`, `lpSeminorm_top_apply`,
  `lpSeminorm_nat_apply`, `instIsDefiniteLpSeminorm`.
- **Dual norms and $\ell_p / \ell_q$ duality**: `dualNorm`, `isGreatest_dualNorm`,
  `dualSeminorm`, `instIsDefiniteDualSeminorm`, `isGreatest_dotProduct_uncertaintySet`,
  `sSup_dotProduct_uncertaintySet`, `dualNorm_lpSeminorm_of_holderConjugate`,
  `dualSeminorm_lpSeminorm_of_holderConjugate`, `isGreatest_dotProduct_lpUncertaintySet`,
  `dualNorm_lpSeminorm_one`, `dualNorm_lpSeminorm_two`, `dualNorm_lpSeminorm_top`.
- **Sign, binary labels, positive part, hyperplanes, and hinge loss**: `binarySign`,
  `IsBinaryLabel`, `posPart`, `hyperplaneScore`, `hyperplane`, `hyperplanePredict`, `hingeLoss`,
  `IsLinearlySeparable`, `IsSupportVector`.
- **Classical `(SVM)` and quadratic program**: `svmObjective`, `convexOn_svmObjective`,
  `continuous_svmObjective`, `IsSvmQpFeasible`, `svmQpObjective`, `isLeast_svmObjective_iff_svmQp`,
  `exists_isLeast_svmObjective`.
- **Robust `(RO-SVM)` and dual-norm reformulations**: `worstCaseHingeLoss`,
  `isGreatest_marginLoss_uncertaintySet`, `forall_mem_uncertaintySet_marginLoss_le_iff`,
  `worstCaseHingeLoss_eq_posPart_dualNorm`, `roSvmObjective`, `convexOn_roSvmObjective`,
  `IsRoSvmSemiInfiniteFeasible`, `IsRoSvmDualFeasible`, `roSvmSlackObj`,
  `isRoSvmSemiInfiniteFeasible_iff_isRoSvmDualFeasible`, `isLeast_roSvmObjective_iff_dualFeasible`,
  `isLeast_roSvmObjective_iff_semiInfiniteFeasible`,
  `isRoSvmDualFeasible_lpSeminorm_one_iff_exists_linear`,
  `isRoSvmDualFeasible_lpSeminorm_top_iff_exists_linear`.

## Source correspondence

Source file: `main_paper.tex`, Section 2
(, lines 127–207):
- Section 2.1 (lines 130–147): `dualNorm`, `dualSeminorm`, `lpSeminorm` (formalizing the $\ell_p$
  norm with $|v_i|^p$ via `PiLp`, since line 136 omits absolute-value bars around $v_i$; see
  `lpSeminorm_nat_apply`), `binarySign` ($\mathrm{sgn}(0) = 1$), and `posPart`.
- Section 2.2 (lines 148–170): `hyperplaneScore`, `hyperplane`, `hyperplanePredict`,
  `IsLinearlySeparable`, `hingeLoss`, `(SVM)` (, `svmObjective`), QP reformulation
  (`IsSvmQpFeasible`, `svmQpObjective`, `isLeast_svmObjective_iff_svmQp`,
  `exists_isLeast_svmObjective`), and `IsSupportVector`.
- Section 2.3 (lines 171–205): `uncertaintySet`, `(RO-SVM)` (,
  `worstCaseHingeLoss`, `roSvmObjective`), semi-infinite epigraph `IsRoSvmSemiInfiniteFeasible`,
  robust constraint equivalence (,
  `forall_mem_uncertaintySet_marginLoss_le_iff`), finite dual-norm reformulation
  (, `IsRoSvmDualFeasible`,
  `isRoSvmSemiInfiniteFeasible_iff_isRoSvmDualFeasible`, `isLeast_roSvmObjective_iff_dualFeasible`),
  and $\ell_2 / \ell_1 / \ell_\infty$ specializations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_01606

open scoped NNReal ENNReal

private lemma seminorm_sum_le {n : ℕ} {ι : Type*} (N : Seminorm ℝ (Fin n → ℝ))
    (s : Finset ι) (f : ι → Fin n → ℝ) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    linarith [map_add_le_add N (f a) (∑ x ∈ s, f x), ih]

private lemma convexOn_univ_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 trivial trivial ha hb hab⟩

/-! ### Definite seminorms, uncertainty balls, and $\ell_p$ norms on `Fin n → ℝ` -/

/-- A seminorm `N` on `Fin n → ℝ` is *definite* when `N x = 0` implies `x = 0`. -/
class IsDefinite {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) : Prop where
  /-- Only the zero vector has zero seminorm. -/
  eq_zero_of_map_eq_zero : ∀ {x : Fin n → ℝ}, N x = 0 → x = 0

/-- Under `[IsDefinite N]`, `N x = 0` holds if and only if `x = 0`. -/
@[simp, grind =]
theorem seminorm_eq_zero_iff {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {x : Fin n → ℝ} : N x = 0 ↔ x = 0 :=
  ⟨IsDefinite.eq_zero_of_map_eq_zero, fun h ↦ h.symm ▸ map_zero N⟩

/-- Under `[IsDefinite N]`, `N x` is strictly positive if and only if `x ≠ 0`. -/
theorem seminorm_pos_iff {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {x : Fin n → ℝ} : 0 < N x ↔ x ≠ 0 :=
  (apply_nonneg N x).lt_iff_ne'.trans (not_congr (seminorm_eq_zero_iff N))

/-- Every seminorm on `Fin n → ℝ` is bounded above by a multiple of the supremum norm. -/
theorem exists_seminorm_le_mul_norm {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ, N x ≤ C * ‖x‖ := by
  refine ⟨∑ i : Fin n, N (Pi.single i (1 : ℝ)),
    Finset.sum_nonneg fun i _ ↦ apply_nonneg N _, fun x ↦ ?_⟩
  have hx_eq : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hx_eq]
  calc N (∑ i : Fin n, x i • Pi.single i (1 : ℝ))
      ≤ ∑ i : Fin n, N (x i • Pi.single i (1 : ℝ)) := seminorm_sum_le N _ _
    _ = ∑ i : Fin n, ‖x i‖ * N (Pi.single i (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul N (x i) _
    _ ≤ ∑ i : Fin n, ‖x‖ * N (Pi.single i (1 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (apply_nonneg N _)
    _ = (∑ i : Fin n, N (Pi.single i (1 : ℝ))) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]

/-- Every seminorm on `Fin n → ℝ` is continuous with respect to the standard topology. -/
theorem continuous_seminorm {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) : Continuous N := by
  obtain ⟨C, hC0, hC⟩ := exists_seminorm_le_mul_norm N
  refine (LipschitzWith.of_dist_le_mul (K := (⟨C, hC0⟩ : ℝ≥0)) fun x y ↦ ?_).continuous
  change |N x - N y| ≤ C * ‖x - y‖
  exact (N.norm_sub_map_le_sub x y).trans (hC (x - y))

/-- Every definite seminorm on `Fin n → ℝ` dominates a positive multiple of the supremum norm. -/
theorem exists_pos_mul_norm_le_seminorm {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * ‖x‖ ≤ N x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, norm_zero, mul_zero, map_zero]
  · let i₀ : Fin n := ⟨0, hn⟩
    let e₀ : Fin n → ℝ := Pi.single i₀ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        by_cases hi : i = i₀ <;> simp [e₀, hi])
      (by simpa [e₀] using norm_le_pi_norm e₀ i₀)
    obtain ⟨x₀, hx₀S, hx₀_min⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn ⟨e₀, by simp [he₀_norm]⟩
        (continuous_seminorm N).continuousOn
    have hx₀_ne : x₀ ≠ 0 := by intro h; simp [h] at hx₀S
    refine ⟨N x₀, (seminorm_pos_iff N).mpr hx₀_ne, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hyS : (‖x‖⁻¹ : ℝ) • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hle : N x₀ ≤ N ((‖x‖⁻¹ : ℝ) • x) := hx₀_min hyS
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] at hle
      exact mul_comm (N x₀) ‖x‖ ▸ (le_inv_mul_iff₀ hx_pos).mp hle

/-- Closed norm-ball uncertainty set `{δ : Fin n → ℝ | N δ ≤ r}` of radius `r` at the origin. -/
def uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℝ) :=
  N.closedBall 0 r

/-- Definitional unfolding of `uncertaintySet`. -/
theorem uncertaintySet_def {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) :
    uncertaintySet N r = N.closedBall 0 r := by rfl

/-- Membership characterization for `uncertaintySet`. -/
@[simp, grind =]
theorem mem_uncertaintySet {n : ℕ} {N : Seminorm ℝ (Fin n → ℝ)} {r : ℝ} {δ : Fin n → ℝ} :
    δ ∈ uncertaintySet N r ↔ N δ ≤ r := N.mem_closedBall_zero

/-- The zero perturbation belongs to `uncertaintySet N r` whenever `0 ≤ r`. -/
theorem zero_mem_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (0 : Fin n → ℝ) ∈ uncertaintySet N r := by simp [hr]

/-- `uncertaintySet N r` is nonempty whenever `0 ≤ r`. -/
theorem nonempty_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (uncertaintySet N r).Nonempty := ⟨0, zero_mem_uncertaintySet N hr⟩

/-- Symmetry of `uncertaintySet N r` under negation. -/
theorem neg_mem_uncertaintySet {n : ℕ} {N : Seminorm ℝ (Fin n → ℝ)} {r : ℝ} {δ : Fin n → ℝ} :
    -δ ∈ uncertaintySet N r ↔ δ ∈ uncertaintySet N r := by simp [map_neg_eq_map]

/-- Monotonicity of `uncertaintySet N r` in the radius `r`. -/
theorem uncertaintySet_mono {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    uncertaintySet N r₁ ⊆ uncertaintySet N r₂ := N.closedBall_mono hr

/-- `uncertaintySet N r` is convex for every seminorm `N` and radius `r`. -/
theorem convex_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) :
    Convex ℝ (uncertaintySet N r) := N.convex_closedBall 0 r

/-- `uncertaintySet N r` is closed in `Fin n → ℝ`. -/
theorem isClosed_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : ℝ) :
    IsClosed (uncertaintySet N r) := by
  have heq : uncertaintySet N r = N ⁻¹' Set.Iic r := by ext δ; simp
  exact heq ▸ isClosed_Iic.preimage (continuous_seminorm N)

/-- For a definite seminorm `N`, `uncertaintySet N r` is bounded in `Fin n → ℝ`. -/
theorem isBounded_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] (r : ℝ) :
    Bornology.IsBounded (uncertaintySet N r) := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_mul_norm_le_seminorm N
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := r / c)).subset fun δ hδ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc0, mul_comm]
  exact (hc δ).trans (mem_uncertaintySet.mp hδ)

/-- For a definite seminorm `N`, `uncertaintySet N r` is compact in `Fin n → ℝ`. -/
theorem isCompact_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] (r : ℝ) :
    IsCompact (uncertaintySet N r) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_uncertaintySet N r)
    (isBounded_uncertaintySet N r)

/-- The $\ell_p$ norm ($1 \le p \le \infty$) on `Fin n → ℝ` packaged as a `Seminorm`. -/
noncomputable def lpSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : Seminorm ℝ (Fin n → ℝ) :=
  (normSeminorm ℝ (PiLp p fun _ : Fin n ↦ ℝ)).comp
    (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm.toLinearMap

/-- Definitional unfolding of `lpSeminorm`. -/
theorem lpSeminorm_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    lpSeminorm p n = (normSeminorm ℝ (PiLp p fun _ : Fin n ↦ ℝ)).comp
      (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm.toLinearMap := by rfl

/-- Evaluation of `lpSeminorm p n` at `v` equals `‖WithLp.toLp p v‖`. -/
@[simp, grind =]
theorem lpSeminorm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (v : Fin n → ℝ) :
    lpSeminorm p n v = ‖WithLp.toLp p v‖ := by rfl

/-- Coordinatewise formula for the $\ell_1$ norm `lpSeminorm 1 n`. -/
theorem lpSeminorm_one_apply (n : ℕ) (v : Fin n → ℝ) :
    lpSeminorm 1 n v = ∑ l : Fin n, |v l| := by simp [PiLp.norm_eq_of_L1, Real.norm_eq_abs]

/-- Squared coordinatewise formula for the $\ell_2$ norm `lpSeminorm 2 n`. -/
theorem lpSeminorm_two_sq (n : ℕ) (v : Fin n → ℝ) :
    (lpSeminorm 2 n v) ^ 2 = ∑ l : Fin n, (v l) ^ 2 := by
  rw [lpSeminorm_apply, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]

/-- Coordinatewise supremum formula for the $\ell_\infty$ norm `lpSeminorm ∞ n`. -/
theorem lpSeminorm_top_apply (n : ℕ) (v : Fin n → ℝ) :
    lpSeminorm ∞ n v = ‖v‖ := by simp [PiLp.norm_toLp]

/-- Explicit $p$-th root formula for `lpSeminorm (p : ℝ≥0∞) n` when `p : ℕ` satisfies `1 ≤ p`. -/
theorem lpSeminorm_nat_apply (p : ℕ) [Fact (1 ≤ (p : ℝ≥0∞))] (n : ℕ) (v : Fin n → ℝ) :
    lpSeminorm (p : ℝ≥0∞) n v = (∑ l : Fin n, |v l| ^ p) ^ (1 / (p : ℝ)) := by
  have hp1 : 1 ≤ p := by exact_mod_cast (Fact.out : 1 ≤ (p : ℝ≥0∞))
  have hp_pos : (0 : ℝ) < (p : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_natCast]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [lpSeminorm_apply, PiLp.norm_eq_sum (f := WithLp.toLp (p : ℝ≥0∞) v) hp_pos,
    ENNReal.toReal_natCast]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Real.norm_eq_abs, Real.rpow_natCast]

/-- Every $\ell_p$ seminorm ($1 \le p \le \infty$) on `Fin n → ℝ` is definite. -/
instance instIsDefiniteLpSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    IsDefinite (lpSeminorm p n) where
  eq_zero_of_map_eq_zero hx := by simpa [lpSeminorm_apply] using hx

/-! ### Dual norms and exact $\ell_p / \ell_q$ duality -/

/-- Dual norm `‖v‖* = sup {vᵀ w | N w ≤ 1}` associated with a seminorm `N` on `Fin n → ℝ`. -/
noncomputable def dualNorm {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (v : Fin n → ℝ) : ℝ :=
  sSup ((fun w : Fin n → ℝ ↦ dotProduct v w) '' uncertaintySet N 1)

/-- Definitional unfolding of `dualNorm`. -/
theorem dualNorm_def {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    dualNorm N v = sSup ((fun w : Fin n → ℝ ↦ dotProduct v w) '' uncertaintySet N 1) := by rfl

/-- When `N` is definite, `dualNorm N v` is attained on `uncertaintySet N 1`. -/
theorem isGreatest_dualNorm {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    (v : Fin n → ℝ) :
    IsGreatest ((fun w : Fin n → ℝ ↦ dotProduct v w) '' uncertaintySet N 1) (dualNorm N v) := by
  have hcont : Continuous (fun w : Fin n → ℝ ↦ dotProduct v w) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := (isCompact_uncertaintySet N 1).exists_isMaxOn
    (nonempty_uncertaintySet N zero_le_one) hcont.continuousOn
  have hG : IsGreatest ((fun w : Fin n → ℝ ↦ dotProduct v w) '' uncertaintySet N 1)
      (dotProduct v w₀) := ⟨⟨w₀, hw₀_mem, rfl⟩, fun _ ⟨w, hw, h⟩ ↦ h ▸ hw₀_max hw⟩
  rwa [dualNorm_def, hG.csSup_eq]

/-- Any unit-ball `w` satisfies `dotProduct v w ≤ dualNorm N v` under `[IsDefinite N]`. -/
theorem dotProduct_le_dualNorm_of_mem {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    (v : Fin n → ℝ) {w : Fin n → ℝ} (hw : w ∈ uncertaintySet N 1) :
    dotProduct v w ≤ dualNorm N v := (isGreatest_dualNorm N v).2 ⟨w, hw, rfl⟩

/-- `dualNorm N v` is nonnegative under `[IsDefinite N]`. -/
theorem dualNorm_nonneg {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] (v : Fin n → ℝ) :
    0 ≤ dualNorm N v := by
  simpa using dotProduct_le_dualNorm_of_mem N v (zero_mem_uncertaintySet N zero_le_one)

/-- The dual norm of the zero vector is `0`. -/
@[simp]
theorem dualNorm_zero {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) :
    dualNorm N (0 : Fin n → ℝ) = 0 := by
  have himg : ((fun w : Fin n → ℝ ↦ dotProduct (0 : Fin n → ℝ) w) '' uncertaintySet N 1) =
      {(0 : ℝ)} := by
    ext t; constructor
    · rintro ⟨_, _, rfl⟩; simp
    · rintro rfl; exact ⟨0, zero_mem_uncertaintySet N zero_le_one, by simp⟩
  rw [dualNorm_def, himg, csSup_singleton]

/-- Negating `v` preserves `dualNorm N v`. -/
@[simp]
theorem dualNorm_neg {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    dualNorm N (-v) = dualNorm N v := by
  rw [dualNorm_def, dualNorm_def]; congr 1; ext t
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨-w, neg_mem_uncertaintySet.mpr hw, by simpa using h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨-w, neg_mem_uncertaintySet.mpr hw, by simpa using h⟩⟩

/-- Absolute homogeneity of `dualNorm N` under `[IsDefinite N]`. -/
theorem dualNorm_smul {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    (a : ℝ) (v : Fin n → ℝ) : dualNorm N (a • v) = |a| * dualNorm N v := by
  have hnn : ∀ {c : ℝ}, 0 ≤ c → ∀ u : Fin n → ℝ, dualNorm N (c • u) = c * dualNorm N u := by
    intro c hc u
    obtain ⟨⟨w₀, hw₀, hw₀_eq⟩, hmax⟩ := isGreatest_dualNorm N u
    dsimp only at hw₀_eq
    have hG : IsGreatest ((fun w : Fin n → ℝ ↦ dotProduct (c • u) w) '' uncertaintySet N 1)
        (c * dualNorm N u) := ⟨⟨w₀, hw₀, by simp [smul_dotProduct, hw₀_eq]⟩,
      fun _ ⟨w, hw, h⟩ ↦ h ▸ by
        simpa [smul_dotProduct] using mul_le_mul_of_nonneg_left (hmax ⟨w, hw, rfl⟩) hc⟩
    rw [dualNorm_def, hG.csSup_eq]
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha, hnn ha v]
  · have heq : a • v = -((-a) • v) := by simp
    rw [heq, dualNorm_neg, hnn (by linarith : 0 ≤ -a) v, abs_of_neg ha]

/-- Triangle inequality for `dualNorm N` under `[IsDefinite N]`. -/
theorem dualNorm_add_le {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    (u v : Fin n → ℝ) : dualNorm N (u + v) ≤ dualNorm N u + dualNorm N v := by
  obtain ⟨⟨w₀, hw₀, hw₀_eq⟩, _⟩ := isGreatest_dualNorm N (u + v)
  dsimp only at hw₀_eq; rw [← hw₀_eq, add_dotProduct]
  exact add_le_add (dotProduct_le_dualNorm_of_mem N u hw₀) (dotProduct_le_dualNorm_of_mem N v hw₀)

/-- Generalized Cauchy–Schwarz inequality `dotProduct v w ≤ dualNorm N v * N w`. -/
theorem dotProduct_le_dualNorm_mul {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    (v w : Fin n → ℝ) : dotProduct v w ≤ dualNorm N v * N w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hNw : 0 < N w := (seminorm_pos_iff N).mpr hw
    have hu : (N w)⁻¹ • w ∈ uncertaintySet N 1 := by
      rw [mem_uncertaintySet, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hNw.le),
        inv_mul_cancel₀ hNw.ne']
    have hle := dotProduct_le_dualNorm_of_mem N v hu
    rw [dotProduct_smul, smul_eq_mul] at hle
    exact mul_comm (dualNorm N v) (N w) ▸ (inv_mul_le_iff₀ hNw).mp hle

/-- Two-sided dual-norm inequality `|dotProduct v w| ≤ dualNorm N v * N w`. -/
theorem abs_dotProduct_le_dualNorm_mul {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    (v w : Fin n → ℝ) : |dotProduct v w| ≤ dualNorm N v * N w := by
  refine abs_le.mpr ⟨?_, dotProduct_le_dualNorm_mul N v w⟩
  have hneg := dotProduct_le_dualNorm_mul N (-v) w
  rw [neg_dotProduct, dualNorm_neg] at hneg; linarith

/-- The dual norm of a definite seminorm `N` packaged as a bundled `Seminorm ℝ (Fin n → ℝ)`. -/
noncomputable def dualSeminorm {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] :
    Seminorm ℝ (Fin n → ℝ) :=
  Seminorm.of (dualNorm N) (dualNorm_add_le N) fun a v ↦ by
    simpa [Real.norm_eq_abs] using dualNorm_smul N a v

/-- Definitional unfolding of `dualSeminorm`. -/
theorem dualSeminorm_def {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] :
    dualSeminorm N = Seminorm.of (dualNorm N) (dualNorm_add_le N) (fun a v ↦ by
      simpa [Real.norm_eq_abs] using dualNorm_smul N a v) := by rfl

/-- Evaluation of `dualSeminorm N` at `v` equals `dualNorm N v`. -/
@[simp, grind =]
theorem dualSeminorm_apply {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    (v : Fin n → ℝ) : dualSeminorm N v = dualNorm N v := by rfl

/-- The dual seminorm of a definite seminorm on `Fin n → ℝ` is again definite. -/
instance instIsDefiniteDualSeminorm {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] :
    IsDefinite (dualSeminorm N) where
  eq_zero_of_map_eq_zero {v} hv := by
    rw [dualSeminorm_apply] at hv
    have hdot : dotProduct v v ≤ 0 := by simpa [hv] using dotProduct_le_dualNorm_mul N v v
    have hsum : ∑ i : Fin n, v i * v i = 0 :=
      le_antisymm hdot (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp hsum
    ext i; exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Over `uncertaintySet N r` (`0 ≤ r`), `δ ↦ dotProduct v δ` attains `r * dualNorm N v`. -/
theorem isGreatest_dotProduct_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {r : ℝ} (hr : 0 ≤ r) (v : Fin n → ℝ) :
    IsGreatest ((fun δ : Fin n → ℝ ↦ dotProduct v δ) '' uncertaintySet N r) (r * dualNorm N v) := by
  obtain ⟨⟨w₀, hw₀, hw₀_eq⟩, _⟩ := isGreatest_dualNorm N v
  dsimp only at hw₀_eq
  refine ⟨⟨r • w₀, ?_, by simp [dotProduct_smul, hw₀_eq]⟩, ?_⟩
  · rw [mem_uncertaintySet, map_smul_eq_mul, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr (mem_uncertaintySet.mp hw₀)
  · rintro _ ⟨δ, hδ, rfl⟩
    calc dotProduct v δ ≤ dualNorm N v * N δ := dotProduct_le_dualNorm_mul N v δ
      _ ≤ dualNorm N v * r :=
          mul_le_mul_of_nonneg_left (mem_uncertaintySet.mp hδ) (dualNorm_nonneg N v)
      _ = r * dualNorm N v := mul_comm _ _

/-- Supremum form of `isGreatest_dotProduct_uncertaintySet`. -/
theorem sSup_dotProduct_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {r : ℝ} (hr : 0 ≤ r) (v : Fin n → ℝ) :
    sSup ((fun δ : Fin n → ℝ ↦ dotProduct v δ) '' uncertaintySet N r) = r * dualNorm N v :=
  (isGreatest_dotProduct_uncertaintySet N hr v).csSup_eq

private lemma mul_sign_eq_abs (x : ℝ) : x * Real.sign x = |x| := by
  obtain h | rfl | h := lt_trichotomy x 0
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp
  · simp [Real.sign_of_pos h, abs_of_pos h]

/-- Exact $\ell_p / \ell_q$ dual-norm identity on `Fin n → ℝ` for conjugate `(p, q)`. -/
theorem dualNorm_lpSeminorm_of_holderConjugate {n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [p.HolderConjugate q] (v : Fin n → ℝ) :
    dualNorm (lpSeminorm p n) v = ‖WithLp.toLp q v‖ := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : q.HolderConjugate p := (inferInstance : p.HolderConjugate q).symm
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨w₀, hw₀, hw₀_eq⟩, _⟩ := isGreatest_dualNorm (lpSeminorm p n) v
    dsimp only at hw₀_eq; rw [← hw₀_eq]
    have hholder := (le_abs_self _).trans
      (ChanceConstrained.abs_dotProduct_le_piLp_norm_mul q p v w₀)
    have hw₀_le : ‖WithLp.toLp p w₀‖ ≤ 1 := by simpa using hw₀
    exact hholder.trans <|
      (mul_le_mul_of_nonneg_left hw₀_le (norm_nonneg (WithLp.toLp q v))).trans (mul_one _).le
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    rcases eq_or_ne p 1 with rfl | hp1
    · obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
      let w := ChanceConstrained.worstCasePerturbationL1 (fun _ : Unit ↦ v) 1 () 0
      have hw_mem : w ∈ uncertaintySet (lpSeminorm 1 n) 1 := by
        simpa [w] using ChanceConstrained.norm_toLp_one_worstCasePerturbationL1_sub_le
          (fun _ : Unit ↦ v) zero_le_one () (0 : Fin n → ℝ)
      have hw_val : dotProduct v w = ‖WithLp.toLp ∞ v‖ := by
        simpa [w, dotProduct_comm] using ChanceConstrained.biaffineEval_worstCasePerturbationL1
          (fun _ : Unit ↦ v) (fun _ ↦ 0) 1 () (0 : Fin n → ℝ)
      exact hw_val ▸ dotProduct_le_dualNorm_of_mem (lpSeminorm 1 n) v hw_mem
    rcases eq_or_ne p ∞ with rfl | hp_top
    · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
      let w := ChanceConstrained.worstCasePerturbationLInf (fun _ : Unit ↦ v) 1 () 0
      have hw_mem : w ∈ uncertaintySet (lpSeminorm ∞ n) 1 := by
        simpa [w] using ChanceConstrained.norm_toLp_top_worstCasePerturbationLInf_sub_le
          (fun _ : Unit ↦ v) zero_le_one () (0 : Fin n → ℝ)
      have hw_val : dotProduct v w = ‖WithLp.toLp 1 v‖ := by
        simpa [w, dotProduct_comm] using ChanceConstrained.biaffineEval_worstCasePerturbationLInf
          (fun _ : Unit ↦ v) (fun _ ↦ 0) 1 () (0 : Fin n → ℝ)
      exact hw_val ▸ dotProduct_le_dualNorm_of_mem (lpSeminorm ∞ n) v hw_mem
    · have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp1
      have hpqR : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
      set P := p.toReal; set Q := q.toReal; set S := ‖WithLp.toLp q v‖
      have hP_pos : 0 < P := hpqR.pos
      have hQ_pos : 0 < Q := hpqR.symm.pos
      have hQm1_pos : 0 < Q - 1 := sub_pos.mpr hpqR.symm.lt
      have hQP_eq : (Q - 1) * P = Q := by
        have hinv := hpqR.inv_add_inv_eq_one; field_simp [hP_pos.ne', hQ_pos.ne'] at hinv; linarith
      have hS_pos : 0 < S := norm_pos_iff.mpr ((WithLp.toLp_eq_zero q).not.mpr hv)
      have hSQ : S ^ Q = ∑ l : Fin n, |v l| ^ Q := by
        have hsum_nn : 0 ≤ ∑ l : Fin n, |v l| ^ Q :=
          Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        have hS_def : S = (∑ l : Fin n, |v l| ^ Q) ^ (1 / Q) := by
          simpa [S, Q, Real.norm_eq_abs] using PiLp.norm_eq_sum (f := WithLp.toLp q v) hQ_pos
        rw [hS_def, ← Real.rpow_mul hsum_nn, one_div_mul_cancel hQ_pos.ne', Real.rpow_one]
      let w : Fin n → ℝ := fun l ↦ Real.sign (v l) * |v l| ^ (Q - 1) / S ^ (Q - 1)
      have hw_abs : ∀ l : Fin n, |w l| = |v l| ^ (Q - 1) / S ^ (Q - 1) := by
        intro l; dsimp [w]
        rcases eq_or_ne (v l) 0 with hvl | hvl
        · simp [hvl, Real.zero_rpow hQm1_pos.ne']
        · have hsign : |Real.sign (v l)| = 1 := by
            rcases lt_or_gt_of_ne hvl with hlt | hgt
            · simp [Real.sign_of_neg hlt]
            · simp [Real.sign_of_pos hgt]
          rw [abs_div, abs_mul, hsign, one_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            abs_of_nonneg (Real.rpow_nonneg hS_pos.le _)]
      have hw_mem : w ∈ uncertaintySet (lpSeminorm p n) 1 := by
        rw [mem_uncertaintySet, lpSeminorm_apply, PiLp.norm_eq_sum (f := WithLp.toLp p w) hP_pos]
        have hcongr : ∑ l : Fin n, ‖WithLp.toLp p w l‖ ^ P = (∑ l : Fin n, |v l| ^ Q) / S ^ Q := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [PiLp.toLp_apply, Real.norm_eq_abs, hw_abs l,
            Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hS_pos.le _) P,
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hS_pos.le, hQP_eq]
        rw [hcongr, ← hSQ, div_self (Real.rpow_pos_of_pos hS_pos Q).ne', Real.one_rpow]
      have hw_dot : dotProduct v w = S := by
        have hsum : dotProduct v w = (∑ l : Fin n, |v l| ^ Q) / S ^ (Q - 1) := by
          rw [dotProduct, Finset.sum_div]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hpow : |v l| * |v l| ^ (Q - 1) = |v l| ^ Q := by
            have h1 := Real.rpow_add' (x := |v l|) (y := 1) (z := Q - 1) (abs_nonneg _)
              (by linarith : (1 : ℝ) + (Q - 1) ≠ 0)
            rw [Real.rpow_one] at h1; exact h1.symm.trans (by ring_nf)
          dsimp [w]; rw [← mul_div_assoc, ← mul_assoc, mul_sign_eq_abs, hpow]
        rw [hsum, ← hSQ, ← Real.rpow_sub hS_pos]; ring_nf; exact Real.rpow_one S
      exact hw_dot ▸ dotProduct_le_dualNorm_of_mem (lpSeminorm p n) v hw_mem

/-- Bundled `Seminorm` equality `dualSeminorm (lpSeminorm p n) = lpSeminorm q n`. -/
theorem dualSeminorm_lpSeminorm_of_holderConjugate {n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    dualSeminorm (lpSeminorm p n) = lpSeminorm q n := by
  ext v; simp [dualNorm_lpSeminorm_of_holderConjugate p q v]

/-- Maximizing `δ ↦ dotProduct v δ` over `uncertaintySet (lpSeminorm p n) r` (`0 ≤ r`) attains
`r * ‖WithLp.toLp q v‖` for conjugate `(p, q)`. -/
theorem isGreatest_dotProduct_lpUncertaintySet {n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [p.HolderConjugate q] {r : ℝ} (hr : 0 ≤ r) (v : Fin n → ℝ) :
    IsGreatest ((fun δ : Fin n → ℝ ↦ dotProduct v δ) '' uncertaintySet (lpSeminorm p n) r)
      (r * ‖WithLp.toLp q v‖) := by
  simpa [dualNorm_lpSeminorm_of_holderConjugate p q v] using
    isGreatest_dotProduct_uncertaintySet (lpSeminorm p n) hr v

/-- Supremum form of `isGreatest_dotProduct_lpUncertaintySet`. -/
theorem sSup_dotProduct_lpUncertaintySet {n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [p.HolderConjugate q] {r : ℝ} (hr : 0 ≤ r) (v : Fin n → ℝ) :
    sSup ((fun δ : Fin n → ℝ ↦ dotProduct v δ) '' uncertaintySet (lpSeminorm p n) r) =
      r * ‖WithLp.toLp q v‖ :=
  (isGreatest_dotProduct_lpUncertaintySet p q hr v).csSup_eq

/-- The dual norm of the $\ell_1$ norm on `Fin n → ℝ` is the $\ell_\infty$ norm. -/
@[simp]
theorem dualNorm_lpSeminorm_one {n : ℕ} (v : Fin n → ℝ) :
    dualNorm (lpSeminorm 1 n) v = ‖WithLp.toLp ∞ v‖ := dualNorm_lpSeminorm_of_holderConjugate 1 ∞ v

/-- The dual norm of the $\ell_2$ norm on `Fin n → ℝ` is the $\ell_2$ norm. -/
@[simp]
theorem dualNorm_lpSeminorm_two {n : ℕ} (v : Fin n → ℝ) :
    dualNorm (lpSeminorm 2 n) v = ‖WithLp.toLp 2 v‖ := dualNorm_lpSeminorm_of_holderConjugate 2 2 v

/-- The dual norm of the $\ell_\infty$ norm on `Fin n → ℝ` is the $\ell_1$ norm. -/
@[simp]
theorem dualNorm_lpSeminorm_top {n : ℕ} (v : Fin n → ℝ) :
    dualNorm (lpSeminorm ∞ n) v = ‖WithLp.toLp 1 v‖ := dualNorm_lpSeminorm_of_holderConjugate ∞ 1 v

/-! ### Binary sign, binary labels, positive part, hyperplanes, and hinge loss -/

/-- Binary classification sign function (`1` on `[0, ∞)`, `-1` on `(-∞, 0)`). -/
noncomputable def binarySign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- Definitional unfolding of `binarySign`. -/
theorem binarySign_def (x : ℝ) : binarySign x = if 0 ≤ x then 1 else -1 := by rfl

/-- `binarySign x = 1` whenever `0 ≤ x`. -/
theorem binarySign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : binarySign x = 1 := by simp [binarySign_def, hx]

/-- `binarySign x = -1` whenever `x < 0`. -/
theorem binarySign_of_neg {x : ℝ} (hx : x < 0) : binarySign x = -1 := by
  simp [binarySign_def, not_le.mpr hx]

/-- Convention `binarySign 0 = 1`. -/
@[simp]
theorem binarySign_zero : binarySign 0 = 1 := by simp [binarySign_def]

/-- `|binarySign x| = 1` for every `x : ℝ`. -/
@[simp]
theorem abs_binarySign (x : ℝ) : |binarySign x| = 1 := by
  rw [binarySign_def]; split_ifs <;> norm_num

/-- `binarySign x ^ 2 = 1` for every `x : ℝ`. -/
@[simp]
theorem binarySign_sq (x : ℝ) : binarySign x ^ 2 = 1 := by
  rw [binarySign_def]; split_ifs <;> norm_num

/-- Predicate stating that `y : ℝ` belongs to the binary class set `{-1, 1}`. -/
def IsBinaryLabel (y : ℝ) : Prop := y = 1 ∨ y = -1

/-- Definitional unfolding of `IsBinaryLabel`. -/
theorem isBinaryLabel_def (y : ℝ) : IsBinaryLabel y = (y = 1 ∨ y = -1) := by rfl

/-- Equivalence characterization for `IsBinaryLabel`. -/
@[simp, grind =]
theorem isBinaryLabel_iff {y : ℝ} : IsBinaryLabel y ↔ y = 1 ∨ y = -1 := by rfl

/-- Every output of `binarySign` is a binary label in `{-1, 1}`. -/
theorem isBinaryLabel_binarySign (x : ℝ) : IsBinaryLabel (binarySign x) := by
  rw [binarySign_def]; split_ifs <;> simp

/-- Every binary label has absolute value `1`. -/
theorem IsBinaryLabel.abs_eq_one {y : ℝ} (hy : IsBinaryLabel y) : |y| = 1 := by
  rcases hy with rfl | rfl <;> norm_num

/-- Every binary label squares to `1`. -/
theorem IsBinaryLabel.sq_eq_one {y : ℝ} (hy : IsBinaryLabel y) : y ^ 2 = 1 := by
  rcases hy with rfl | rfl <;> norm_num

/-- Self-product of a binary label equals `1`. -/
theorem IsBinaryLabel.mul_self_eq_one {y : ℝ} (hy : IsBinaryLabel y) : y * y = 1 := by
  rcases hy with rfl | rfl <;> norm_num

/-- Every binary label is nonzero. -/
theorem IsBinaryLabel.ne_zero {y : ℝ} (hy : IsBinaryLabel y) : y ≠ 0 := by
  rcases hy with rfl | rfl <;> norm_num

/-- Negation preserves `IsBinaryLabel`. -/
theorem IsBinaryLabel.neg {y : ℝ} (hy : IsBinaryLabel y) : IsBinaryLabel (-y) := by
  rcases hy with rfl | rfl <;> simp

/-- Characterization of `binarySign x = y` for a binary label `y`. -/
theorem IsBinaryLabel.binarySign_eq_iff {y x : ℝ} (hy : IsBinaryLabel y) :
    binarySign x = y ↔ (y = 1 ∧ 0 ≤ x) ∨ (y = -1 ∧ x < 0) := by
  rcases hy with rfl | rfl <;> rw [binarySign_def] <;> split_ifs with h
  · exact ⟨fun _ ↦ Or.inl ⟨rfl, h⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h' ↦ by norm_num at h', fun h' ↦ h'.elim (fun hx ↦ (h hx.2).elim)
      (fun hx ↦ by norm_num at hx)⟩
  · exact ⟨fun h' ↦ by norm_num at h', fun h' ↦ h'.elim (fun hx ↦ by norm_num at hx)
      (fun hx ↦ by linarith [hx.2])⟩
  · exact ⟨fun _ ↦ Or.inr ⟨rfl, not_le.mp h⟩, fun _ ↦ rfl⟩

/-- For a binary label `y`, `y * binarySign x = 1` holds iff `binarySign x = y`. -/
theorem IsBinaryLabel.mul_binarySign_eq_one_iff {y x : ℝ} (hy : IsBinaryLabel y) :
    y * binarySign x = 1 ↔ binarySign x = y := by
  rcases hy with rfl | rfl <;> rw [binarySign_def] <;> split_ifs <;> norm_num

/-- For a binary label `y`, `y * binarySign x = -1` holds iff `binarySign x = -y`. -/
theorem IsBinaryLabel.mul_binarySign_eq_neg_one_iff {y x : ℝ} (hy : IsBinaryLabel y) :
    y * binarySign x = -1 ↔ binarySign x = -y := by
  rcases hy with rfl | rfl <;> rw [binarySign_def] <;> split_ifs <;> norm_num

/-- Strict positive signed score `0 < y * x` implies `y * binarySign x = 1`. -/
theorem IsBinaryLabel.mul_binarySign_of_mul_pos {y x : ℝ} (hy : IsBinaryLabel y)
    (h : 0 < y * x) : y * binarySign x = 1 := by
  rw [hy.mul_binarySign_eq_one_iff, hy.binarySign_eq_iff]
  rcases hy with rfl | rfl
  · exact Or.inl ⟨rfl, by linarith⟩
  · exact Or.inr ⟨rfl, by linarith⟩

/-- Strict negative signed score `y * x < 0` implies `y * binarySign x = -1`. -/
theorem IsBinaryLabel.mul_binarySign_of_mul_neg {y x : ℝ} (hy : IsBinaryLabel y)
    (h : y * x < 0) : y * binarySign x = -1 := by
  rw [hy.mul_binarySign_eq_neg_one_iff]
  rcases hy with rfl | rfl
  · simp [binarySign_of_neg (by linarith : x < 0)]
  · simp [binarySign_of_nonneg (by linarith : 0 ≤ x)]

/-- Positive-part operator `[x]_+ = max x 0` on `ℝ`. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

/-- `[0]_+ = 0`. -/
@[simp]
theorem posPart_zero : posPart 0 = 0 := by simp [posPart_def]

/-- `[x]_+` is nonnegative for all `x : ℝ`. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := by rw [posPart_def]; exact le_max_right x 0

/-- `x ≤ [x]_+` for all `x : ℝ`. -/
theorem le_posPart_self (x : ℝ) : x ≤ posPart x := by rw [posPart_def]; exact le_max_left x 0

/-- `[x]_+ = x` when `0 ≤ x`. -/
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := by
  rw [posPart_def]; exact max_eq_left hx

/-- `[x]_+ = 0` when `x ≤ 0`. -/
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := by
  rw [posPart_def]; exact max_eq_right hx

/-- Upper-bound characterization `posPart x ≤ a ↔ x ≤ a ∧ 0 ≤ a`. -/
theorem posPart_le_iff {x a : ℝ} : posPart x ≤ a ↔ x ≤ a ∧ 0 ≤ a := by
  rw [posPart_def]; exact max_le_iff

/-- `posPart` is convex on `ℝ`. -/
theorem convexOn_posPart : ConvexOn ℝ Set.univ posPart := by
  rw [funext posPart_def]; exact (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)

/-- `posPart` is continuous on `ℝ`. -/
theorem continuous_posPart : Continuous posPart := by
  rw [funext posPart_def]; exact continuous_id.max continuous_const

/-- `posPart` is monotone non-decreasing on `ℝ`. -/
theorem monotone_posPart : Monotone posPart := fun _ _ h ↦ by
  rw [posPart_def, posPart_def]; exact max_le_max_right 0 h

/-- Affine decision score `wᵀ x + b` of a hyperplane `(w, b)` at feature vector `x`. -/
def hyperplaneScore {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) : ℝ := dotProduct w x + b

/-- Definitional unfolding of `hyperplaneScore`. -/
theorem hyperplaneScore_def {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    hyperplaneScore w b x = dotProduct w x + b := by rfl

/-- At zero normal vector `w = 0`, `hyperplaneScore 0 b x = b`. -/
@[simp]
theorem hyperplaneScore_zero_weights {n : ℕ} (b : ℝ) (x : Fin n → ℝ) :
    hyperplaneScore (0 : Fin n → ℝ) b x = b := by simp [hyperplaneScore_def]

/-- Perturbation linearity of `hyperplaneScore` in `x + δ`. -/
theorem hyperplaneScore_add_right {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x δ : Fin n → ℝ) :
    hyperplaneScore w b (x + δ) = hyperplaneScore w b x + dotProduct w δ := by
  rw [hyperplaneScore_def, hyperplaneScore_def, dotProduct_add]; ring

/-- Difference linearity of `hyperplaneScore` in `x - δ`. -/
theorem hyperplaneScore_sub_right {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x δ : Fin n → ℝ) :
    hyperplaneScore w b (x - δ) = hyperplaneScore w b x - dotProduct w δ := by
  rw [hyperplaneScore_def, hyperplaneScore_def, dotProduct_sub]; ring

/-- Affine hyperplane `{x : Fin n → ℝ | wᵀ x + b = 0}`. -/
def hyperplane {n : ℕ} (w : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | hyperplaneScore w b x = 0}

/-- Definitional unfolding of `hyperplane`. -/
theorem hyperplane_def {n : ℕ} (w : Fin n → ℝ) (b : ℝ) :
    hyperplane w b = {x | hyperplaneScore w b x = 0} := by rfl

/-- Membership in `hyperplane w b`. -/
@[simp, grind =]
theorem mem_hyperplane {n : ℕ} {w : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ} :
    x ∈ hyperplane w b ↔ hyperplaneScore w b x = 0 := by rfl

/-- Binary class prediction `sgn(wᵀ x + b)` induced by hyperplane `(w, b)`. -/
noncomputable def hyperplanePredict {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) : ℝ :=
  binarySign (hyperplaneScore w b x)

/-- Definitional unfolding of `hyperplanePredict`. -/
theorem hyperplanePredict_def {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    hyperplanePredict w b x = binarySign (hyperplaneScore w b x) := by rfl

/-- Every prediction of `hyperplanePredict` is a binary label in `{-1, 1}`. -/
theorem isBinaryLabel_hyperplanePredict {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    IsBinaryLabel (hyperplanePredict w b x) := by
  rw [hyperplanePredict_def]; exact isBinaryLabel_binarySign _

/-- Hinge loss `[1 - y (wᵀ x + b)]_+` of hyperplane `(w, b)` on labeled sample `(x, y)`. -/
def hingeLoss {n : ℕ} (y : ℝ) (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) : ℝ :=
  posPart (1 - y * hyperplaneScore w b x)

/-- Definitional unfolding of `hingeLoss`. -/
theorem hingeLoss_def {n : ℕ} (y : ℝ) (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    hingeLoss y w b x = posPart (1 - y * hyperplaneScore w b x) := by rfl

/-- `hingeLoss` is always nonnegative. -/
theorem hingeLoss_nonneg {n : ℕ} (y : ℝ) (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    0 ≤ hingeLoss y w b x := by rw [hingeLoss_def]; exact posPart_nonneg _

/-- `hingeLoss y w b x = 0` holds iff `1 ≤ y * hyperplaneScore w b x`. -/
theorem hingeLoss_eq_zero_iff {n : ℕ} {y : ℝ} {w : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ} :
    hingeLoss y w b x = 0 ↔ 1 ≤ y * hyperplaneScore w b x := by
  rw [hingeLoss_def, posPart_def, max_eq_right_iff]; constructor <;> intro h <;> linarith

/-- Joint convexity of `hingeLoss y w b x` in the hyperplane parameters `(w, b)`. -/
theorem convexOn_hingeLoss {n : ℕ} (y : ℝ) (x : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun wb : (Fin n → ℝ) × ℝ ↦ hingeLoss y wb.1 wb.2 x) := by
  refine ⟨convex_univ, fun wb₁ _ wb₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hingeLoss_def, hingeLoss_def, hingeLoss_def]
  have hscore : hyperplaneScore (a₁ • wb₁.1 + a₂ • wb₂.1) (a₁ * wb₁.2 + a₂ * wb₂.2) x =
      a₁ * hyperplaneScore wb₁.1 wb₁.2 x + a₂ * hyperplaneScore wb₂.1 wb₂.2 x := by
    simp [hyperplaneScore_def, add_dotProduct, smul_dotProduct]; ring
  have hlin : 1 - y * hyperplaneScore (a₁ • wb₁.1 + a₂ • wb₂.1) (a₁ * wb₁.2 + a₂ * wb₂.2) x =
      a₁ * (1 - y * hyperplaneScore wb₁.1 wb₁.2 x) +
        a₂ * (1 - y * hyperplaneScore wb₂.1 wb₂.2 x) := by
    rw [hscore]; linear_combination -hab
  rw [hlin, posPart_le_iff]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left (le_posPart_self _) ha₁)
    (mul_le_mul_of_nonneg_left (le_posPart_self _) ha₂),
    add_nonneg (mul_nonneg ha₁ (posPart_nonneg _)) (mul_nonneg ha₂ (posPart_nonneg _))⟩

/-- Joint continuity of `hingeLoss y w b x` in the hyperplane parameters `(w, b)`. -/
theorem continuous_hingeLoss {n : ℕ} (y : ℝ) (x : Fin n → ℝ) :
    Continuous (fun wb : (Fin n → ℝ) × ℝ ↦ hingeLoss y wb.1 wb.2 x) := by
  have heq : (fun wb : (Fin n → ℝ) × ℝ ↦ hingeLoss y wb.1 wb.2 x) =
      fun wb ↦ posPart (1 - y * (dotProduct wb.1 x + wb.2)) := by
    ext wb; simp [hingeLoss_def, hyperplaneScore_def]
  rw [heq]
  have hdot : Continuous (fun wb : (Fin n → ℝ) × ℝ ↦ dotProduct wb.1 x) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_fst).mul
      continuous_const
  exact continuous_posPart.comp
    (continuous_const.sub (continuous_const.mul (hdot.add continuous_snd)))

/-- Strict linear separability of `(x, y)` (`∃ w b, ∀ j, 0 < y j * (wᵀ x^j + b)`). -/
def IsLinearlySeparable {m n : ℕ} (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  ∃ (w : Fin n → ℝ) (b : ℝ), ∀ j : Fin m, 0 < y j * hyperplaneScore w b (x j)

/-- Definitional unfolding of `IsLinearlySeparable`. -/
theorem isLinearlySeparable_def {m n : ℕ} (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    IsLinearlySeparable x y =
      ∃ (w : Fin n → ℝ) (b : ℝ), ∀ j : Fin m, 0 < y j * hyperplaneScore w b (x j) := by rfl

/-- `IsLinearlySeparable x y` holds iff some `(w, b)` achieves zero hinge loss on all samples. -/
theorem isLinearlySeparable_iff_exists_hingeLoss_eq_zero {m n : ℕ}
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    IsLinearlySeparable x y ↔
      ∃ (w : Fin n → ℝ) (b : ℝ), ∀ j : Fin m, hingeLoss (y j) w b (x j) = 0 := by
  rw [isLinearlySeparable_def]; simp_rw [hingeLoss_eq_zero_iff]
  refine ⟨?_, fun ⟨w, b, h⟩ ↦ ⟨w, b, fun j ↦ zero_lt_one.trans_le (h j)⟩⟩
  rintro ⟨w, b, hpos⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, 0, fun j ↦ Fin.elim0 j⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    let μ := Finset.univ.inf' hne fun j ↦ y j * hyperplaneScore w b (x j)
    have hμ_pos : 0 < μ := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hpos j
    refine ⟨μ⁻¹ • w, μ⁻¹ * b, fun j ↦ ?_⟩
    have hscore : hyperplaneScore (μ⁻¹ • w) (μ⁻¹ * b) (x j) = μ⁻¹ * hyperplaneScore w b (x j) := by
      simp [hyperplaneScore_def, smul_dotProduct, mul_add]
    have hj_le : μ ≤ y j * hyperplaneScore w b (x j) :=
      Finset.inf'_le (fun k ↦ y k * hyperplaneScore w b (x k)) (Finset.mem_univ j)
    rw [hscore, ← mul_assoc, mul_comm (y j) μ⁻¹, mul_assoc]
    exact (le_inv_mul_iff₀ hμ_pos).mpr (by simpa using hj_le)

/-- Linear separability implies existence of `(w, b)` with nonnegative signed margins. -/
theorem IsLinearlySeparable.exists_nonneg_margin {m n : ℕ} {x : Fin m → Fin n → ℝ}
    {y : Fin m → ℝ} (hsep : IsLinearlySeparable x y) :
    ∃ (w : Fin n → ℝ) (b : ℝ), ∀ j : Fin m, 0 ≤ y j * hyperplaneScore w b (x j) := by
  rw [isLinearlySeparable_def] at hsep; obtain ⟨w, b, h⟩ := hsep; exact ⟨w, b, fun j ↦ (h j).le⟩

/-- For binary labels `y j ∈ {-1, 1}`, linear separability implies exact training classification. -/
theorem IsLinearlySeparable.exists_hyperplanePredict_eq {m n : ℕ} {x : Fin m → Fin n → ℝ}
    {y : Fin m → ℝ} (hsep : IsLinearlySeparable x y) (hy : ∀ j, IsBinaryLabel (y j)) :
    ∃ (w : Fin n → ℝ) (b : ℝ), ∀ j : Fin m, hyperplanePredict w b (x j) = y j := by
  rw [isLinearlySeparable_def] at hsep; obtain ⟨w, b, hpos⟩ := hsep
  refine ⟨w, b, fun j ↦ ?_⟩
  rw [hyperplanePredict_def, ← (hy j).mul_binarySign_eq_one_iff]
  exact (hy j).mul_binarySign_of_mul_pos (hpos j)

/-- A sample `(x, y)` is a *support vector* of hyperplane `(w, b)` when `y * (wᵀ x + b) = 1`. -/
def IsSupportVector {n : ℕ} (y : ℝ) (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) : Prop :=
  y * hyperplaneScore w b x = 1

/-- Definitional unfolding of `IsSupportVector`. -/
theorem isSupportVector_def {n : ℕ} (y : ℝ) (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    IsSupportVector y w b x = (y * hyperplaneScore w b x = 1) := by rfl

/-- Equivalence characterization for `IsSupportVector`. -/
@[simp, grind =]
theorem isSupportVector_iff {n : ℕ} {y : ℝ} {w : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ} :
    IsSupportVector y w b x ↔ y * hyperplaneScore w b x = 1 := by rfl

/-- Every support vector has zero hinge loss. -/
theorem IsSupportVector.hingeLoss_eq_zero {n : ℕ} {y : ℝ} {w : Fin n → ℝ} {b : ℝ}
    {x : Fin n → ℝ} (hsv : IsSupportVector y w b x) : hingeLoss y w b x = 0 :=
  hingeLoss_eq_zero_iff.mpr (isSupportVector_iff.mp hsv).symm.le

/-! ### Classical `(SVM)`, quadratic epigraph reformulation, and global attainment -/

/-- Unconstrained convex objective `‖w‖₂² + ∑ j, c j * hingeLoss (y j) w b (x j)` of `(SVM)`. -/
noncomputable def svmObjective {m n : ℕ} (c : Fin m → ℝ) (x : Fin m → Fin n → ℝ)
    (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) : ℝ :=
  ‖WithLp.toLp 2 w‖ ^ 2 + ∑ j : Fin m, c j * hingeLoss (y j) w b (x j)

/-- Definitional unfolding of `svmObjective`. -/
theorem svmObjective_def {m n : ℕ} (c : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin n → ℝ) (b : ℝ) :
    svmObjective c x y w b =
      ‖WithLp.toLp 2 w‖ ^ 2 + ∑ j : Fin m, c j * hingeLoss (y j) w b (x j) := by rfl

/-- `svmObjective` is nonnegative whenever all sample weights `c j` are nonnegative. -/
theorem svmObjective_nonneg {m n : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) :
    0 ≤ svmObjective c x y w b := by
  rw [svmObjective_def]
  exact add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (hingeLoss_nonneg _ _ _ _))

/-- Joint convexity of `svmObjective c x y` on `(Fin n → ℝ) × ℝ` for nonnegative weights `c`. -/
theorem convexOn_svmObjective {m n : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (fun wb : (Fin n → ℝ) × ℝ ↦ svmObjective c x y wb.1 wb.2) := by
  have hdef : (fun wb : (Fin n → ℝ) × ℝ ↦ svmObjective c x y wb.1 wb.2) =
      fun wb ↦ (∑ i : Fin n, (wb.1 i) ^ 2) +
        ∑ j : Fin m, c j * hingeLoss (y j) wb.1 wb.2 (x j) := by
    ext wb; rw [svmObjective_def, ← lpSeminorm_apply, lpSeminorm_two_sq]
  rw [hdef]
  have hnorm_sq : ConvexOn ℝ Set.univ (fun wb : (Fin n → ℝ) × ℝ ↦ ∑ i : Fin n, (wb.1 i) ^ 2) := by
    refine convexOn_univ_sum Finset.univ fun i _ ↦
      ⟨convex_univ, fun wb₁ _ wb₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
    change (a₁ * wb₁.1 i + a₂ * wb₂.1 i) ^ 2 ≤ a₁ * (wb₁.1 i) ^ 2 + a₂ * (wb₂.1 i) ^ 2
    have hdiff : a₁ * (wb₁.1 i) ^ 2 + a₂ * (wb₂.1 i) ^ 2 -
        (a₁ * wb₁.1 i + a₂ * wb₂.1 i) ^ 2 = a₁ * a₂ * (wb₁.1 i - wb₂.1 i) ^ 2 := by
      linear_combination (a₁ * (wb₁.1 i) ^ 2 + a₂ * (wb₂.1 i) ^ 2) * hab.symm
    nlinarith [mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg (wb₁.1 i - wb₂.1 i))]
  exact hnorm_sq.add <|
    convexOn_univ_sum Finset.univ fun j _ ↦ (convexOn_hingeLoss (y j) (x j)).smul (hc j)

/-- Joint continuity of `svmObjective c x y` on `(Fin n → ℝ) × ℝ`. -/
theorem continuous_svmObjective {m n : ℕ} (c : Fin m → ℝ) (x : Fin m → Fin n → ℝ)
    (y : Fin m → ℝ) :
    Continuous (fun wb : (Fin n → ℝ) × ℝ ↦ svmObjective c x y wb.1 wb.2) := by
  have hdef : (fun wb : (Fin n → ℝ) × ℝ ↦ svmObjective c x y wb.1 wb.2) =
      fun wb ↦ (∑ i : Fin n, (wb.1 i) ^ 2) +
        ∑ j : Fin m, c j * hingeLoss (y j) wb.1 wb.2 (x j) := by
    ext wb; rw [svmObjective_def, ← lpSeminorm_apply, lpSeminorm_two_sq]
  rw [hdef]
  exact (continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_fst).pow 2).add
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_hingeLoss (y j) (x j)))

/-- Epigraph feasibility predicate for the quadratic program reformulation of `(SVM)`. -/
def IsSvmQpFeasible {m n : ℕ} (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin n → ℝ) (b : ℝ) (ξ : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, 0 ≤ ξ j) ∧ ∀ j : Fin m, 1 - y j * hyperplaneScore w b (x j) ≤ ξ j

/-- Definitional unfolding of `IsSvmQpFeasible`. -/
theorem isSvmQpFeasible_def {m n : ℕ} (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin n → ℝ) (b : ℝ) (ξ : Fin m → ℝ) :
    IsSvmQpFeasible x y w b ξ =
      ((∀ j : Fin m, 0 ≤ ξ j) ∧ ∀ j : Fin m, 1 - y j * hyperplaneScore w b (x j) ≤ ξ j) := by rfl

/-- Equivalence characterization for `IsSvmQpFeasible`. -/
@[simp, grind =]
theorem isSvmQpFeasible_iff {m n : ℕ} {x : Fin m → Fin n → ℝ} {y : Fin m → ℝ}
    {w : Fin n → ℝ} {b : ℝ} {ξ : Fin m → ℝ} :
    IsSvmQpFeasible x y w b ξ ↔
      (∀ j : Fin m, 0 ≤ ξ j) ∧ ∀ j : Fin m, 1 - y j * hyperplaneScore w b (x j) ≤ ξ j := by rfl

/-- `IsSvmQpFeasible x y w b ξ` holds iff `hingeLoss (y j) w b (x j) ≤ ξ j` for every `j`. -/
theorem isSvmQpFeasible_iff_hingeLoss_le {m n : ℕ} {x : Fin m → Fin n → ℝ} {y : Fin m → ℝ}
    {w : Fin n → ℝ} {b : ℝ} {ξ : Fin m → ℝ} :
    IsSvmQpFeasible x y w b ξ ↔ ∀ j : Fin m, hingeLoss (y j) w b (x j) ≤ ξ j := by
  simp_rw [isSvmQpFeasible_iff, hingeLoss_def, posPart_le_iff, forall_and, and_comm]

/-- Quadratic objective `‖w‖₂² + ∑ j, c j * ξ j` of the `(SVM)` epigraph program. -/
noncomputable def svmQpObjective {m n : ℕ} (c : Fin m → ℝ) (w : Fin n → ℝ)
    (ξ : Fin m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 w‖ ^ 2 + ∑ j : Fin m, c j * ξ j

/-- Definitional unfolding of `svmQpObjective`. -/
theorem svmQpObjective_def {m n : ℕ} (c : Fin m → ℝ) (w : Fin n → ℝ) (ξ : Fin m → ℝ) :
    svmQpObjective c w ξ = ‖WithLp.toLp 2 w‖ ^ 2 + ∑ j : Fin m, c j * ξ j := by rfl

/-- For nonnegative weights `c` and QP-feasible `ξ`, `svmObjective ≤ svmQpObjective`. -/
theorem svmObjective_le_svmQpObjective {m n : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    {x : Fin m → Fin n → ℝ} {y : Fin m → ℝ} {w : Fin n → ℝ} {b : ℝ} {ξ : Fin m → ℝ}
    (hfeas : IsSvmQpFeasible x y w b ξ) :
    svmObjective c x y w b ≤ svmQpObjective c w ξ := by
  rw [svmObjective_def, svmQpObjective_def]
  have hle := isSvmQpFeasible_iff_hingeLoss_le.mp hfeas
  linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hle j) (hc j)]

/-- Setting `ξ j = hingeLoss (y j) w b (x j)` satisfies `IsSvmQpFeasible`. -/
theorem isSvmQpFeasible_hingeLoss {m n : ℕ} (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    (w : Fin n → ℝ) (b : ℝ) :
    IsSvmQpFeasible x y w b (fun j ↦ hingeLoss (y j) w b (x j)) :=
  isSvmQpFeasible_iff_hingeLoss_le.mpr fun _ ↦ le_rfl

/-- Evaluating `svmQpObjective` at `ξ j = hingeLoss (y j) w b (x j)` recovers `svmObjective`. -/
@[simp]
theorem svmQpObjective_hingeLoss {m n : ℕ} (c : Fin m → ℝ) (x : Fin m → Fin n → ℝ)
    (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) :
    svmQpObjective c w (fun j ↦ hingeLoss (y j) w b (x j)) = svmObjective c x y w b := by
  rw [svmQpObjective_def, svmObjective_def]

/-- Exact equivalence between global minimizers of `(SVM)` and of its quadratic epigraph QP. -/
theorem isLeast_svmObjective_iff_svmQp {m n : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) :
    IsLeast (Set.range (fun wb : (Fin n → ℝ) × ℝ ↦ svmObjective c x y wb.1 wb.2))
        (svmObjective c x y w b) ↔
      IsLeast ((fun p : (Fin n → ℝ) × ℝ × (Fin m → ℝ) ↦ svmQpObjective c p.1 p.2.2) ''
        {p | IsSvmQpFeasible x y p.1 p.2.1 p.2.2}) (svmObjective c x y w b) := by
  refine ⟨fun ⟨_, hmin⟩ ↦ ⟨⟨(w, b, fun j ↦ hingeLoss (y j) w b (x j)),
    isSvmQpFeasible_hingeLoss x y w b, svmQpObjective_hingeLoss c x y w b⟩, ?_⟩,
    fun ⟨_, hmin⟩ ↦ ⟨⟨(w, b), rfl⟩, ?_⟩⟩
  · rintro _ ⟨⟨w', b', ξ'⟩, hfeas, rfl⟩
    exact (hmin ⟨(w', b'), rfl⟩).trans (svmObjective_le_svmQpObjective hc hfeas)
  · rintro _ ⟨⟨w', b'⟩, rfl⟩
    exact hmin ⟨(w', b', fun j ↦ hingeLoss (y j) w' b' (x j)),
      isSvmQpFeasible_hingeLoss x y w' b', svmQpObjective_hingeLoss c x y w' b'⟩

/-- Any optimal `(w, b, ξ)` of the `(SVM)` QP projects to a global minimizer `(w, b)` of `(SVM)`. -/
theorem isLeast_svmObjective_of_svmQp {m n : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    {x : Fin m → Fin n → ℝ} {y : Fin m → ℝ} {w : Fin n → ℝ} {b : ℝ} {ξ : Fin m → ℝ}
    (hopt : IsLeast ((fun p : (Fin n → ℝ) × ℝ × (Fin m → ℝ) ↦ svmQpObjective c p.1 p.2.2) ''
      {p | IsSvmQpFeasible x y p.1 p.2.1 p.2.2}) (svmQpObjective c w ξ))
    (hfeas : IsSvmQpFeasible x y w b ξ) :
    svmQpObjective c w ξ = svmObjective c x y w b ∧
      IsLeast (Set.range (fun wb : (Fin n → ℝ) × ℝ ↦ svmObjective c x y wb.1 wb.2))
        (svmObjective c x y w b) := by
  have hle1 := svmObjective_le_svmQpObjective hc hfeas
  have hle2 := hopt.2 ⟨(w, b, fun j ↦ hingeLoss (y j) w b (x j)),
    isSvmQpFeasible_hingeLoss x y w b, svmQpObjective_hingeLoss c x y w b⟩
  have heq : svmQpObjective c w ξ = svmObjective c x y w b := le_antisymm hle2 hle1
  rw [heq] at hopt
  exact ⟨heq, (isLeast_svmObjective_iff_svmQp hc x y w b).mpr hopt⟩

private lemma exists_isLeast_svmObjective_of_nonneg_labels {m n : ℕ} {c : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ c j) (x : Fin m → Fin n → ℝ) {y : Fin m → ℝ}
    (hy_nonneg : ∀ j, 0 < c j → 0 ≤ y j) :
    ∃ wb : (Fin n → ℝ) × ℝ,
      IsLeast (Set.range (fun p : (Fin n → ℝ) × ℝ ↦ svmObjective c x y p.1 p.2))
        (svmObjective c x y wb.1 wb.2) := by
  let b₀ : ℝ := ∑ j : Fin m, if 0 < y j then (y j)⁻¹ + 1 else 0
  refine ⟨(0, b₀), ⟨(0, b₀), rfl⟩, ?_⟩
  rintro _ ⟨⟨w, b⟩, rfl⟩
  dsimp only; rw [svmObjective_def, svmObjective_def]
  refine add_le_add (by simp) (Finset.sum_le_sum fun j _ ↦ ?_)
  rcases (hc j).eq_or_lt with hcj | hcj
  · simp [← hcj]
  · rcases (hy_nonneg j hcj).eq_or_lt with hyj | hyj
    · simp [← hyj, hingeLoss_def]
    · have hb₀_ge : (y j)⁻¹ ≤ b₀ :=
        (by simp [hyj, zero_le_one] : (y j)⁻¹ ≤ if 0 < y j then (y j)⁻¹ + 1 else 0).trans <|
          Finset.single_le_sum (f := fun k : Fin m ↦ if 0 < y k then (y k)⁻¹ + 1 else 0)
            (fun k _ ↦ by split_ifs with hk <;> positivity) (Finset.mem_univ j)
      have hmargin : 1 ≤ y j * hyperplaneScore (0 : Fin n → ℝ) b₀ (x j) := by
        rw [hyperplaneScore_zero_weights]
        calc (1 : ℝ) = y j * (y j)⁻¹ := (mul_inv_cancel₀ hyj.ne').symm
          _ ≤ y j * b₀ := mul_le_mul_of_nonneg_left hb₀_ge hyj.le
      rw [hingeLoss_eq_zero_iff.mpr hmargin, mul_zero]
      exact mul_nonneg hcj.le (hingeLoss_nonneg _ _ _ _)

private lemma exists_compact_sublevel_svmObjective {m n : ℕ} {c : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ c j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    {j₁ j₂ : Fin m} (hcj₁ : 0 < c j₁) (hyj₁ : 0 < y j₁) (hcj₂ : 0 < c j₂) (hyj₂ : y j₂ < 0)
    (M₀ : ℝ) :
    ∃ K : Set ((Fin n → ℝ) × ℝ), IsCompact K ∧ ((0 : Fin n → ℝ), (0 : ℝ)) ∈ K ∧
      ∀ wb : (Fin n → ℝ) × ℝ, svmObjective c x y wb.1 wb.2 ≤ M₀ → wb ∈ K := by
  obtain ⟨Rw, hRw_nn, hRw_sq⟩ : ∃ Rw : ℝ, 0 ≤ Rw ∧ ∀ t : ℝ, t ^ 2 ≤ M₀ → t ≤ Rw :=
    ⟨Real.sqrt M₀, Real.sqrt_nonneg M₀, fun _ ↦ Real.le_sqrt_of_sq_le⟩
  obtain ⟨B₁, hB₁_def⟩ : ∃ B₁ : ℝ,
      B₁ = (|1 - M₀ / c j₁| + |y j₁| * Rw * ‖WithLp.toLp 2 (x j₁)‖) / y j₁ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂_def⟩ : ∃ B₂ : ℝ,
      B₂ = (|1 - M₀ / c j₂| + |y j₂| * Rw * ‖WithLp.toLp 2 (x j₂)‖) / (-y j₂) := ⟨_, rfl⟩
  obtain ⟨B, hB0, hB1, hB2⟩ : ∃ B : ℝ, 0 ≤ B ∧ B₁ ≤ B ∧ B₂ ≤ B :=
    ⟨max 0 (max B₁ B₂), le_max_left _ _, (le_max_left B₁ B₂).trans (le_max_right _ _),
      (le_max_right B₁ B₂).trans (le_max_right _ _)⟩
  refine ⟨Metric.closedBall (0 : Fin n → ℝ) Rw ×ˢ Set.Icc (-B) B,
    (isCompact_closedBall (0 : Fin n → ℝ) Rw).prod isCompact_Icc,
    ⟨Metric.mem_closedBall_self hRw_nn, by linarith, hB0⟩, fun wb hle ↦ ?_⟩
  have hsum_le : ∑ j : Fin m, c j * hingeLoss (y j) wb.1 wb.2 (x j) ≤ M₀ := by
    rw [svmObjective_def] at hle; linarith [sq_nonneg ‖WithLp.toLp 2 wb.1‖]
  have hw_l2 : ‖WithLp.toLp 2 wb.1‖ ≤ Rw := hRw_sq _ <| by
    rw [svmObjective_def] at hle
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      mul_nonneg (hc j) (hingeLoss_nonneg (y j) wb.1 wb.2 (x j))]
  have hmargin_le : ∀ j : Fin m, 0 < c j →
      1 - y j * hyperplaneScore wb.1 wb.2 (x j) ≤ M₀ / c j := fun j hcj ↦
    (le_div_iff₀ hcj).mpr <| by
      have h1 := mul_le_mul_of_nonneg_left (le_posPart_self (1 - y j *
        hyperplaneScore wb.1 wb.2 (x j))) hcj.le
      have h2 := Finset.single_le_sum (fun k _ ↦ mul_nonneg (hc k)
        (hingeLoss_nonneg (y k) wb.1 wb.2 (x k))) (Finset.mem_univ j)
      rw [← hingeLoss_def] at h1; linarith
  have hdot_le : ∀ j : Fin m,
      |y j * dotProduct wb.1 (x j)| ≤ |y j| * Rw * ‖WithLp.toLp 2 (x j)‖ := fun j ↦ by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((ChanceConstrained.abs_dotProduct_le_piLp_norm_mul 2 2 wb.1 (x j)).trans
        (mul_le_mul_of_nonneg_right hw_l2 (norm_nonneg _))) (abs_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_le : ‖wb.1‖ ≤ ‖WithLp.toLp 2 wb.1‖ := by
      simpa [dist_zero_right] using
        PiLp.dist_ofLp_le (WithLp.toLp 2 wb.1) (0 : PiLp 2 fun _ : Fin n ↦ ℝ)
    exact hnorm_le.trans hw_l2
  · have hdiv := hmargin_le j₁ hcj₁; rw [hyperplaneScore_def, mul_add] at hdiv
    have h1 := neg_abs_le (1 - M₀ / c j₁)
    have h2 := (le_abs_self (y j₁ * dotProduct wb.1 (x j₁))).trans (hdot_le j₁)
    have hb_ge : -B₁ ≤ wb.2 := by
      rw [hB₁_def, ← neg_div, div_le_iff₀ hyj₁, mul_comm wb.2]; linarith
    linarith
  · have hdiv := hmargin_le j₂ hcj₂; rw [hyperplaneScore_def, mul_add] at hdiv
    have h1 := neg_abs_le (1 - M₀ / c j₂)
    have h2 := (le_abs_self (y j₂ * dotProduct wb.1 (x j₂))).trans (hdot_le j₂)
    have hb_le : wb.2 ≤ B₂ := by
      rw [hB₂_def, le_div_iff₀ (neg_pos.mpr hyj₂)]
      have : wb.2 * -y j₂ = -(y j₂ * wb.2) := by ring
      linarith
    linarith

/-- Global attainment for `(SVM)`: for every dataset `(x, y)` and nonnegative sample weights `c`,
`svmObjective c x y` attains its global minimum on `(Fin n → ℝ) × ℝ`. -/
theorem exists_isLeast_svmObjective {m n : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    ∃ wb : (Fin n → ℝ) × ℝ,
      IsLeast (Set.range (fun p : (Fin n → ℝ) × ℝ ↦ svmObjective c x y p.1 p.2))
        (svmObjective c x y wb.1 wb.2) := by
  by_cases hpos : ∃ j₁ : Fin m, 0 < c j₁ ∧ 0 < y j₁
  · by_cases hneg : ∃ j₂ : Fin m, 0 < c j₂ ∧ y j₂ < 0
    · obtain ⟨j₁, hcj₁, hyj₁⟩ := hpos; obtain ⟨j₂, hcj₂, hyj₂⟩ := hneg
      obtain ⟨K, hK_compact, h0K, hsub⟩ :=
        exists_compact_sublevel_svmObjective hc x y hcj₁ hyj₁ hcj₂ hyj₂ (svmObjective c x y 0 0)
      obtain ⟨wb₀, _, hwb₀_min⟩ :=
        hK_compact.exists_isMinOn ⟨(0, 0), h0K⟩ (continuous_svmObjective c x y).continuousOn
      refine ⟨wb₀, ⟨wb₀, rfl⟩, ?_⟩
      rintro _ ⟨wb, rfl⟩
      by_cases hle : svmObjective c x y wb.1 wb.2 ≤ svmObjective c x y 0 0
      · exact hwb₀_min (hsub wb hle)
      · exact (hwb₀_min h0K).trans (not_le.mp hle).le
    · refine exists_isLeast_svmObjective_of_nonneg_labels hc x fun j hcj ↦ ?_
      by_contra hlt; exact hneg ⟨j, hcj, not_le.mp hlt⟩
  · have hsymm : ∀ (w : Fin n → ℝ) (b : ℝ),
        svmObjective c x (-y) (-w) (-b) = svmObjective c x y w b := by
      intro w b; rw [svmObjective_def, svmObjective_def, WithLp.toLp_neg, norm_neg]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; simp only [hingeLoss_def, hyperplaneScore_def, Pi.neg_apply, neg_dotProduct]; ring_nf
    obtain ⟨⟨w₀, b₀⟩, _, hmin⟩ :=
      exists_isLeast_svmObjective_of_nonneg_labels hc x (y := -y) fun j hcj ↦ by
        simp only [Pi.neg_apply, Left.nonneg_neg_iff]
        by_contra hlt; exact hpos ⟨j, hcj, not_le.mp hlt⟩
    refine ⟨(-w₀, -b₀), ⟨(-w₀, -b₀), rfl⟩, ?_⟩
    rintro _ ⟨⟨w, b⟩, rfl⟩
    have h1 := hmin ⟨(-w, -b), rfl⟩; dsimp only at h1 ⊢
    have h2 : svmObjective c x (-y) w₀ b₀ = svmObjective c x y (-w₀) (-b₀) := by
      simpa only [neg_neg] using hsymm (-w₀) (-b₀)
    rw [hsymm w b, h2] at h1; exact h1

/-! ### Robust `(RO-SVM)` and finite dual-norm reformulations -/

/-- Worst-case perturbed hinge loss `sup_{δ ∈ uncertaintySet N r} hingeLoss y w b (x + δ)`. -/
noncomputable def worstCaseHingeLoss {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : ℝ)
    (y : ℝ) (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) : ℝ :=
  sSup ((fun δ : Fin n → ℝ ↦ hingeLoss y w b (x + δ)) '' uncertaintySet N r)

/-- Definitional unfolding of `worstCaseHingeLoss`. -/
theorem worstCaseHingeLoss_def {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : ℝ)
    (y : ℝ) (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    worstCaseHingeLoss N r y w b x =
      sSup ((fun δ : Fin n → ℝ ↦ hingeLoss y w b (x + δ)) '' uncertaintySet N r) := by rfl

/-- Under `[IsDefinite N]`, `0 ≤ r`, and `IsBinaryLabel y`, `δ ↦ -y * hyperplaneScore w b (x + δ)`
over `uncertaintySet N r` attains `-y * hyperplaneScore w b x + r * dualNorm N w`. -/
theorem isGreatest_neg_signedScore_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    IsGreatest ((fun δ : Fin n → ℝ ↦ -y * hyperplaneScore w b (x + δ)) '' uncertaintySet N r)
      (-y * hyperplaneScore w b x + r * dualNorm N w) := by
  have hG := isGreatest_dotProduct_uncertaintySet N hr ((-y) • w)
  rw [dualNorm_smul, abs_neg, hy.abs_eq_one, one_mul] at hG
  obtain ⟨⟨δ₀, hδ₀, hδ₀_eq⟩, hmax⟩ := hG; dsimp only at hδ₀_eq
  have hrew : ∀ δ : Fin n → ℝ, -y * hyperplaneScore w b (x + δ) =
      -y * hyperplaneScore w b x + dotProduct ((-y) • w) δ := fun δ ↦ by
    rw [hyperplaneScore_add_right, smul_dotProduct, smul_eq_mul]; ring
  refine ⟨⟨δ₀, hδ₀, by dsimp only; rw [hrew δ₀, hδ₀_eq]⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩; have hle := hmax ⟨δ, hδ, rfl⟩; dsimp only at hle ⊢; rw [hrew δ]; linarith

/-- Supremum form of `isGreatest_neg_signedScore_uncertaintySet`. -/
theorem sSup_neg_signedScore_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    sSup ((fun δ : Fin n → ℝ ↦ -y * hyperplaneScore w b (x + δ)) '' uncertaintySet N r) =
      -y * hyperplaneScore w b x + r * dualNorm N w :=
  (isGreatest_neg_signedScore_uncertaintySet N hr hy w b x).csSup_eq

/-- Under `[IsDefinite N]`, `0 ≤ r`, and `IsBinaryLabel y`, the affine margin loss
`δ ↦ 1 - y * hyperplaneScore w b (x + δ)` over `uncertaintySet N r` attains
`1 - y * hyperplaneScore w b x + r * dualNorm N w`. -/
theorem isGreatest_marginLoss_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    IsGreatest ((fun δ : Fin n → ℝ ↦ 1 - y * hyperplaneScore w b (x + δ)) '' uncertaintySet N r)
      (1 - y * hyperplaneScore w b x + r * dualNorm N w) := by
  obtain ⟨⟨δ₀, hδ₀, hδ₀_eq⟩, hmax⟩ := isGreatest_neg_signedScore_uncertaintySet N hr hy w b x
  dsimp only at hδ₀_eq
  refine ⟨⟨δ₀, hδ₀, by dsimp only; linarith⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩; have hle := hmax ⟨δ, hδ, rfl⟩; dsimp only at hle ⊢; linarith

/-- Robust constraint equivalence: `∀ δ ∈ uncertaintySet N r, 1 - y * score (x + δ) ≤ ξ` iff
`1 - y * score x + r * dualNorm N w ≤ ξ`. -/
theorem forall_mem_uncertaintySet_marginLoss_le_iff {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) (ξ : ℝ) :
    (∀ δ ∈ uncertaintySet N r, 1 - y * hyperplaneScore w b (x + δ) ≤ ξ) ↔
      1 - y * hyperplaneScore w b x + r * dualNorm N w ≤ ξ := by
  obtain ⟨⟨δ₀, hδ₀, hδ₀_eq⟩, hmax⟩ := isGreatest_marginLoss_uncertaintySet N hr hy w b x
  exact ⟨fun h ↦ hδ₀_eq ▸ h δ₀ hδ₀, fun h δ hδ ↦ (hmax ⟨δ, hδ, rfl⟩).trans h⟩

/-- Under `[IsDefinite N]`, `0 ≤ r`, and `IsBinaryLabel y`, `δ ↦ hingeLoss y w b (x + δ)` over
`uncertaintySet N r` attains `posPart (1 - y * hyperplaneScore w b x + r * dualNorm N w)`. -/
theorem isGreatest_hingeLoss_uncertaintySet {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    IsGreatest ((fun δ : Fin n → ℝ ↦ hingeLoss y w b (x + δ)) '' uncertaintySet N r)
      (posPart (1 - y * hyperplaneScore w b x + r * dualNorm N w)) := by
  obtain ⟨⟨δ₀, hδ₀, hδ₀_eq⟩, hmax⟩ := isGreatest_marginLoss_uncertaintySet N hr hy w b x
  dsimp only at hδ₀_eq
  refine ⟨⟨δ₀, hδ₀, by dsimp only; rw [hingeLoss_def, hδ₀_eq]⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩; dsimp only; rw [hingeLoss_def]
  exact monotone_posPart (hmax ⟨δ, hδ, rfl⟩)

/-- Closed-form dual-norm evaluation of `worstCaseHingeLoss`. -/
theorem worstCaseHingeLoss_eq_posPart_dualNorm {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : IsBinaryLabel y)
    (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    worstCaseHingeLoss N r y w b x =
      posPart (1 - y * hyperplaneScore w b x + r * dualNorm N w) := by
  rw [worstCaseHingeLoss_def]; exact (isGreatest_hingeLoss_uncertaintySet N hr hy w b x).csSup_eq

/-- Unconstrained objective `∑ j, worstCaseHingeLoss N (r j) (y j) w b (x j)` of `(RO-SVM)`. -/
noncomputable def roSvmObjective {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) : ℝ :=
  ∑ j : Fin m, worstCaseHingeLoss N (r j) (y j) w b (x j)

/-- Definitional unfolding of `roSvmObjective`. -/
theorem roSvmObjective_def {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) :
    roSvmObjective N r x y w b = ∑ j : Fin m, worstCaseHingeLoss N (r j) (y j) w b (x j) := by rfl

/-- Explicit dual-norm sum formula for `roSvmObjective`. -/
theorem roSvmObjective_eq_sum_posPart_dualNorm {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ)
    {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j)) (w : Fin n → ℝ) (b : ℝ) :
    roSvmObjective N r x y w b =
      ∑ j : Fin m, posPart (1 - y j * hyperplaneScore w b (x j) + r j * dualNorm N w) := by
  rw [roSvmObjective_def]
  exact Finset.sum_congr rfl fun j _ ↦ worstCaseHingeLoss_eq_posPart_dualNorm N (hr j) (hy j) w b _

/-- `roSvmObjective` is nonnegative under `[IsDefinite N]`, `0 ≤ r j`, and `IsBinaryLabel (y j)`. -/
theorem roSvmObjective_nonneg {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ)
    {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j)) (w : Fin n → ℝ) (b : ℝ) :
    0 ≤ roSvmObjective N r x y w b := by
  rw [roSvmObjective_eq_sum_posPart_dualNorm N hr x hy w b]
  exact Finset.sum_nonneg fun _ _ ↦ posPart_nonneg _

/-- Joint convexity of `roSvmObjective` on `(Fin n → ℝ) × ℝ`. -/
theorem convexOn_roSvmObjective {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ)
    {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j)) :
    ConvexOn ℝ Set.univ (fun wb : (Fin n → ℝ) × ℝ ↦ roSvmObjective N r x y wb.1 wb.2) := by
  refine ⟨convex_univ, fun wb₁ _ wb₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [roSvmObjective_eq_sum_posPart_dualNorm N hr x hy,
    roSvmObjective_eq_sum_posPart_dualNorm N hr x hy,
    roSvmObjective_eq_sum_posPart_dualNorm N hr x hy,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hscore : hyperplaneScore (a₁ • wb₁.1 + a₂ • wb₂.1) (a₁ * wb₁.2 + a₂ * wb₂.2) (x j) =
      a₁ * hyperplaneScore wb₁.1 wb₁.2 (x j) + a₂ * hyperplaneScore wb₂.1 wb₂.2 (x j) := by
    simp [hyperplaneScore_def, add_dotProduct, smul_dotProduct]; ring
  have hdual : dualNorm N (a₁ • wb₁.1 + a₂ • wb₂.1) ≤
      a₁ * dualNorm N wb₁.1 + a₂ * dualNorm N wb₂.1 :=
    (dualNorm_add_le N _ _).trans_eq <| by
      rw [dualNorm_smul, dualNorm_smul, abs_of_nonneg ha₁, abs_of_nonneg ha₂]
  have hlin : 1 - y j * (a₁ * hyperplaneScore wb₁.1 wb₁.2 (x j) +
      a₂ * hyperplaneScore wb₂.1 wb₂.2 (x j)) =
      a₁ * (1 - y j * hyperplaneScore wb₁.1 wb₁.2 (x j)) +
        a₂ * (1 - y j * hyperplaneScore wb₂.1 wb₂.2 (x j)) := by linear_combination -hab
  have harg : 1 - y j * hyperplaneScore (a₁ • wb₁.1 + a₂ • wb₂.1)
        (a₁ * wb₁.2 + a₂ * wb₂.2) (x j) + r j * dualNorm N (a₁ • wb₁.1 + a₂ • wb₂.1) ≤
      a₁ * (1 - y j * hyperplaneScore wb₁.1 wb₁.2 (x j) + r j * dualNorm N wb₁.1) +
        a₂ * (1 - y j * hyperplaneScore wb₂.1 wb₂.2 (x j) + r j * dualNorm N wb₂.1) := by
    have hmul := mul_le_mul_of_nonneg_left hdual (hr j)
    rw [hscore]; linarith
  rw [posPart_le_iff]
  exact ⟨harg.trans (add_le_add (mul_le_mul_of_nonneg_left (le_posPart_self _) ha₁)
    (mul_le_mul_of_nonneg_left (le_posPart_self _) ha₂)),
    add_nonneg (mul_nonneg ha₁ (posPart_nonneg _)) (mul_nonneg ha₂ (posPart_nonneg _))⟩

/-- Joint continuity of `roSvmObjective` on `(Fin n → ℝ) × ℝ`. -/
theorem continuous_roSvmObjective {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N]
    {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ)
    {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j)) :
    Continuous (fun wb : (Fin n → ℝ) × ℝ ↦ roSvmObjective N r x y wb.1 wb.2) := by
  have heq : (fun wb : (Fin n → ℝ) × ℝ ↦ roSvmObjective N r x y wb.1 wb.2) =
      fun wb ↦ ∑ j : Fin m,
        posPart (1 - y j * (dotProduct wb.1 (x j) + wb.2) + r j * dualSeminorm N wb.1) := by
    ext wb; simp [roSvmObjective_eq_sum_posPart_dualNorm N hr x hy, hyperplaneScore_def]
  rw [heq]; refine continuous_finsetSum _ fun j _ ↦ continuous_posPart.comp ?_
  have hdot : Continuous (fun wb : (Fin n → ℝ) × ℝ ↦ dotProduct wb.1 (x j)) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_fst).mul
      continuous_const
  exact (continuous_const.sub (continuous_const.mul (hdot.add continuous_snd))).add
    (continuous_const.mul ((continuous_seminorm (dualSeminorm N)).comp continuous_fst))

/-- Semi-infinite epigraph feasibility predicate for `(RO-SVM)`. -/
def IsRoSvmSemiInfiniteFeasible {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) (ξ : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, 0 ≤ ξ j) ∧
    ∀ j : Fin m, ∀ δ ∈ uncertaintySet N (r j), 1 - y j * hyperplaneScore w b (x j + δ) ≤ ξ j

/-- Definitional unfolding of `IsRoSvmSemiInfiniteFeasible`. -/
theorem isRoSvmSemiInfiniteFeasible_def {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) (ξ : Fin m → ℝ) :
    IsRoSvmSemiInfiniteFeasible N r x y w b ξ = ((∀ j : Fin m, 0 ≤ ξ j) ∧
      ∀ j : Fin m, ∀ δ ∈ uncertaintySet N (r j),
        1 - y j * hyperplaneScore w b (x j + δ) ≤ ξ j) := by rfl

/-- Equivalence characterization for `IsRoSvmSemiInfiniteFeasible`. -/
@[simp, grind =]
theorem isRoSvmSemiInfiniteFeasible_iff {m n : ℕ} {N : Seminorm ℝ (Fin n → ℝ)} {r : Fin m → ℝ}
    {x : Fin m → Fin n → ℝ} {y : Fin m → ℝ} {w : Fin n → ℝ} {b : ℝ} {ξ : Fin m → ℝ} :
    IsRoSvmSemiInfiniteFeasible N r x y w b ξ ↔ (∀ j : Fin m, 0 ≤ ξ j) ∧
      ∀ j : Fin m, ∀ δ ∈ uncertaintySet N (r j),
        1 - y j * hyperplaneScore w b (x j + δ) ≤ ξ j := by rfl

/-- Finite $m$-constraint dual-norm epigraph feasibility predicate for `(RO-SVM)`. -/
def IsRoSvmDualFeasible {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) (ξ : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, 0 ≤ ξ j) ∧
    ∀ j : Fin m, 1 - y j * hyperplaneScore w b (x j) + r j * dualNorm N w ≤ ξ j

/-- Definitional unfolding of `IsRoSvmDualFeasible`. -/
theorem isRoSvmDualFeasible_def {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) (ξ : Fin m → ℝ) :
    IsRoSvmDualFeasible N r x y w b ξ = ((∀ j : Fin m, 0 ≤ ξ j) ∧
      ∀ j : Fin m, 1 - y j * hyperplaneScore w b (x j) + r j * dualNorm N w ≤ ξ j) := by rfl

/-- Equivalence characterization for `IsRoSvmDualFeasible`. -/
@[simp, grind =]
theorem isRoSvmDualFeasible_iff {m n : ℕ} {N : Seminorm ℝ (Fin n → ℝ)} {r : Fin m → ℝ}
    {x : Fin m → Fin n → ℝ} {y : Fin m → ℝ} {w : Fin n → ℝ} {b : ℝ} {ξ : Fin m → ℝ} :
    IsRoSvmDualFeasible N r x y w b ξ ↔ (∀ j : Fin m, 0 ≤ ξ j) ∧
      ∀ j : Fin m, 1 - y j * hyperplaneScore w b (x j) + r j * dualNorm N w ≤ ξ j := by rfl

/-- Slack sum objective `∑ j, ξ j` shared by the epigraph reformulations of `(RO-SVM)`. -/
def roSvmSlackObj {m : ℕ} (ξ : Fin m → ℝ) : ℝ := ∑ j : Fin m, ξ j

/-- Definitional unfolding of `roSvmSlackObj`. -/
theorem roSvmSlackObj_def {m : ℕ} (ξ : Fin m → ℝ) : roSvmSlackObj ξ = ∑ j : Fin m, ξ j := by rfl

/-- Evaluation of `roSvmSlackObj`. -/
@[simp, grind =]
theorem roSvmSlackObj_apply {m : ℕ} (ξ : Fin m → ℝ) : roSvmSlackObj ξ = ∑ j : Fin m, ξ j := by rfl

/-- Equivalence between `IsRoSvmSemiInfiniteFeasible` and `IsRoSvmDualFeasible`. -/
theorem isRoSvmSemiInfiniteFeasible_iff_isRoSvmDualFeasible {m n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j)
    (x : Fin m → Fin n → ℝ) {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j))
    (w : Fin n → ℝ) (b : ℝ) (ξ : Fin m → ℝ) :
    IsRoSvmSemiInfiniteFeasible N r x y w b ξ ↔ IsRoSvmDualFeasible N r x y w b ξ := by
  rw [isRoSvmSemiInfiniteFeasible_iff, isRoSvmDualFeasible_iff]
  exact and_congr_right' <| forall_congr' fun j ↦
    forall_mem_uncertaintySet_marginLoss_le_iff N (hr j) (hy j) w b (x j) (ξ j)

/-- `IsRoSvmDualFeasible` holds iff `worstCaseHingeLoss N (r j) (y j) w b (x j) ≤ ξ j` for all
`j`. -/
theorem isRoSvmDualFeasible_iff_worstCaseHingeLoss_le {m n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j)
    (x : Fin m → Fin n → ℝ) {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j))
    (w : Fin n → ℝ) (b : ℝ) (ξ : Fin m → ℝ) :
    IsRoSvmDualFeasible N r x y w b ξ ↔
      ∀ j : Fin m, worstCaseHingeLoss N (r j) (y j) w b (x j) ≤ ξ j := by
  simp_rw [isRoSvmDualFeasible_iff,
    fun j ↦ worstCaseHingeLoss_eq_posPart_dualNorm N (hr j) (hy j) w b (x j),
    posPart_le_iff, forall_and, and_comm]

/-- Any dual-norm epigraph-feasible `(w, b, ξ)` satisfies `roSvmObjective ≤ roSvmSlackObj ξ`. -/
theorem roSvmObjective_le_roSvmSlackObj_of_dualFeasible {m n : ℕ}
    (N : Seminorm ℝ (Fin n → ℝ)) [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j)
    {x : Fin m → Fin n → ℝ} {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j))
    {w : Fin n → ℝ} {b : ℝ} {ξ : Fin m → ℝ} (hfeas : IsRoSvmDualFeasible N r x y w b ξ) :
    roSvmObjective N r x y w b ≤ roSvmSlackObj ξ := by
  rw [roSvmObjective_def, roSvmSlackObj_def]
  exact Finset.sum_le_sum fun j _ ↦
    (isRoSvmDualFeasible_iff_worstCaseHingeLoss_le N hr x hy w b ξ).mp hfeas j

/-- Setting `ξ j = worstCaseHingeLoss N (r j) (y j) w b (x j)` satisfies `IsRoSvmDualFeasible`. -/
theorem isRoSvmDualFeasible_worstCaseHingeLoss {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ)
    {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j)) (w : Fin n → ℝ) (b : ℝ) :
    IsRoSvmDualFeasible N r x y w b (fun j ↦ worstCaseHingeLoss N (r j) (y j) w b (x j)) :=
  (isRoSvmDualFeasible_iff_worstCaseHingeLoss_le N hr x hy w b _).mpr fun _ ↦ le_rfl

/-- Setting `ξ j = worstCaseHingeLoss N (r j) (y j) w b (x j)` satisfies
`IsRoSvmSemiInfiniteFeasible`. -/
theorem isRoSvmSemiInfiniteFeasible_worstCaseHingeLoss {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ)
    {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j)) (w : Fin n → ℝ) (b : ℝ) :
    IsRoSvmSemiInfiniteFeasible N r x y w b
      (fun j ↦ worstCaseHingeLoss N (r j) (y j) w b (x j)) :=
  (isRoSvmSemiInfiniteFeasible_iff_isRoSvmDualFeasible N hr x hy w b _).mpr
    (isRoSvmDualFeasible_worstCaseHingeLoss N hr x hy w b)

/-- Evaluating `roSvmSlackObj` at `ξ j = worstCaseHingeLoss N (r j) (y j) w b (x j)` recovers
`roSvmObjective`. -/
theorem roSvmSlackObj_worstCaseHingeLoss {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    (r : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) :
    roSvmSlackObj (fun j ↦ worstCaseHingeLoss N (r j) (y j) w b (x j)) =
      roSvmObjective N r x y w b := by
  rw [roSvmSlackObj_def, roSvmObjective_def]

/-- The feasible objective value sets of the semi-infinite and dual-norm `(RO-SVM)` problems
coincide identically. -/
theorem roSvmSlackObj_image_semiInfinite_eq_dual {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ)
    {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j)) :
    (fun p : (Fin n → ℝ) × ℝ × (Fin m → ℝ) ↦ roSvmSlackObj p.2.2) ''
        {p | IsRoSvmSemiInfiniteFeasible N r x y p.1 p.2.1 p.2.2} =
      (fun p : (Fin n → ℝ) × ℝ × (Fin m → ℝ) ↦ roSvmSlackObj p.2.2) ''
        {p | IsRoSvmDualFeasible N r x y p.1 p.2.1 p.2.2} := by
  congr 1; ext ⟨w, b, ξ⟩; exact isRoSvmSemiInfiniteFeasible_iff_isRoSvmDualFeasible N hr x hy w b ξ

/-- Equivalence between global minimizers of `roSvmObjective` and of the dual-norm problem. -/
theorem isLeast_roSvmObjective_iff_dualFeasible {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ)
    {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j)) (w : Fin n → ℝ) (b : ℝ) :
    IsLeast (Set.range (fun wb : (Fin n → ℝ) × ℝ ↦ roSvmObjective N r x y wb.1 wb.2))
        (roSvmObjective N r x y w b) ↔
      IsLeast ((fun p : (Fin n → ℝ) × ℝ × (Fin m → ℝ) ↦ roSvmSlackObj p.2.2) ''
        {p | IsRoSvmDualFeasible N r x y p.1 p.2.1 p.2.2}) (roSvmObjective N r x y w b) := by
  refine ⟨fun ⟨_, hmin⟩ ↦ ⟨⟨(w, b, fun j ↦ worstCaseHingeLoss N (r j) (y j) w b (x j)),
    isRoSvmDualFeasible_worstCaseHingeLoss N hr x hy w b,
    roSvmSlackObj_worstCaseHingeLoss N r x y w b⟩, ?_⟩,
    fun ⟨_, hmin⟩ ↦ ⟨⟨(w, b), rfl⟩, ?_⟩⟩
  · rintro _ ⟨⟨w', b', ξ'⟩, hfeas, rfl⟩
    exact (hmin ⟨(w', b'), rfl⟩).trans
      (roSvmObjective_le_roSvmSlackObj_of_dualFeasible N hr hy hfeas)
  · rintro _ ⟨⟨w', b'⟩, rfl⟩
    exact hmin ⟨(w', b', fun j ↦ worstCaseHingeLoss N (r j) (y j) w' b' (x j)),
      isRoSvmDualFeasible_worstCaseHingeLoss N hr x hy w' b',
      roSvmSlackObj_worstCaseHingeLoss N r x y w' b'⟩

/-- Equivalence between global minimizers of `roSvmObjective` and of the semi-infinite problem. -/
theorem isLeast_roSvmObjective_iff_semiInfiniteFeasible {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ)
    {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j)) (w : Fin n → ℝ) (b : ℝ) :
    IsLeast (Set.range (fun wb : (Fin n → ℝ) × ℝ ↦ roSvmObjective N r x y wb.1 wb.2))
        (roSvmObjective N r x y w b) ↔
      IsLeast ((fun p : (Fin n → ℝ) × ℝ × (Fin m → ℝ) ↦ roSvmSlackObj p.2.2) ''
        {p | IsRoSvmSemiInfiniteFeasible N r x y p.1 p.2.1 p.2.2})
        (roSvmObjective N r x y w b) := by
  rw [roSvmSlackObj_image_semiInfinite_eq_dual N hr x hy]
  exact isLeast_roSvmObjective_iff_dualFeasible N hr x hy w b

/-- Any optimal `(w, b, ξ)` of the dual-norm `(RO-SVM)` problem projects to an optimal `(w, b)`. -/
theorem isLeast_roSvmObjective_of_dualFeasible {m n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    [IsDefinite N] {r : Fin m → ℝ} (hr : ∀ j, 0 ≤ r j) {x : Fin m → Fin n → ℝ}
    {y : Fin m → ℝ} (hy : ∀ j, IsBinaryLabel (y j)) {w : Fin n → ℝ} {b : ℝ} {ξ : Fin m → ℝ}
    (hopt : IsLeast ((fun p : (Fin n → ℝ) × ℝ × (Fin m → ℝ) ↦ roSvmSlackObj p.2.2) ''
      {p | IsRoSvmDualFeasible N r x y p.1 p.2.1 p.2.2}) (roSvmSlackObj ξ))
    (hfeas : IsRoSvmDualFeasible N r x y w b ξ) :
    roSvmSlackObj ξ = roSvmObjective N r x y w b ∧
      IsLeast (Set.range (fun wb : (Fin n → ℝ) × ℝ ↦ roSvmObjective N r x y wb.1 wb.2))
        (roSvmObjective N r x y w b) := by
  have hle1 := roSvmObjective_le_roSvmSlackObj_of_dualFeasible N hr hy hfeas
  have hle2 := hopt.2 ⟨(w, b, fun j ↦ worstCaseHingeLoss N (r j) (y j) w b (x j)),
    isRoSvmDualFeasible_worstCaseHingeLoss N hr x hy w b,
    roSvmSlackObj_worstCaseHingeLoss N r x y w b⟩
  have heq : roSvmSlackObj ξ = roSvmObjective N r x y w b := le_antisymm hle2 hle1
  rw [heq] at hopt
  exact ⟨heq, (isLeast_roSvmObjective_iff_dualFeasible N hr x hy w b).mpr hopt⟩

/-- Quadratic / SOCP constraint characterization of `IsRoSvmDualFeasible` for `lpSeminorm 2 n`. -/
theorem isRoSvmDualFeasible_lpSeminorm_two_iff {m n : ℕ} (r : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ) (b : ℝ) (ξ : Fin m → ℝ) :
    IsRoSvmDualFeasible (lpSeminorm 2 n) r x y w b ξ ↔
      (∀ j : Fin m, 0 ≤ ξ j) ∧
        ∀ j : Fin m, 1 - y j * hyperplaneScore w b (x j) + r j * ‖WithLp.toLp 2 w‖ ≤ ξ j := by
  simp [isRoSvmDualFeasible_iff]

/-- Linear programming reformulation of `IsRoSvmDualFeasible` under $\ell_1$ uncertainty
(`lpSeminorm 1 n`) via an auxiliary scalar `z ≥ 0` with `-z ≤ w l ≤ z`. -/
theorem isRoSvmDualFeasible_lpSeminorm_one_iff_exists_linear {m n : ℕ} {r : Fin m → ℝ}
    (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ)
    (b : ℝ) (ξ : Fin m → ℝ) :
    IsRoSvmDualFeasible (lpSeminorm 1 n) r x y w b ξ ↔
      ∃ z : ℝ, 0 ≤ z ∧ (∀ l : Fin n, -z ≤ w l ∧ w l ≤ z) ∧ (∀ j : Fin m, 0 ≤ ξ j) ∧
        ∀ j : Fin m, 1 - y j * hyperplaneScore w b (x j) + r j * z ≤ ξ j := by
  rw [isRoSvmDualFeasible_iff]; simp_rw [dualNorm_lpSeminorm_one, PiLp.norm_toLp]
  refine ⟨fun ⟨hξ, hcon⟩ ↦ ⟨‖w‖, norm_nonneg w, fun l ↦
    abs_le.mp (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w l), hξ, hcon⟩, ?_⟩
  rintro ⟨z, hz0, hwl, hξ, hcon⟩; refine ⟨hξ, fun j ↦ ?_⟩
  have hnorm_le : ‖w‖ ≤ z := (pi_norm_le_iff_of_nonneg hz0).mpr fun l ↦ by
    simpa [Real.norm_eq_abs] using abs_le.mpr (hwl l)
  linarith [mul_le_mul_of_nonneg_left hnorm_le (hr j), hcon j]

/-- Linear programming reformulation of `IsRoSvmDualFeasible` under $\ell_\infty$ uncertainty
(`lpSeminorm ∞ n`) via auxiliary variables `u : Fin n → ℝ` with `-u l ≤ w l ≤ u l`. -/
theorem isRoSvmDualFeasible_lpSeminorm_top_iff_exists_linear {m n : ℕ} {r : Fin m → ℝ}
    (hr : ∀ j, 0 ≤ r j) (x : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (w : Fin n → ℝ)
    (b : ℝ) (ξ : Fin m → ℝ) :
    IsRoSvmDualFeasible (lpSeminorm ∞ n) r x y w b ξ ↔
      ∃ u : Fin n → ℝ, (∀ l : Fin n, -u l ≤ w l ∧ w l ≤ u l) ∧ (∀ j : Fin m, 0 ≤ ξ j) ∧
        ∀ j : Fin m, 1 - y j * hyperplaneScore w b (x j) + r j * (∑ l : Fin n, u l) ≤ ξ j := by
  rw [isRoSvmDualFeasible_iff]; simp_rw [dualNorm_lpSeminorm_top, PiLp.norm_eq_of_L1,
    Real.norm_eq_abs]
  refine ⟨fun ⟨hξ, hcon⟩ ↦ ⟨fun l ↦ |w l|, fun l ↦ abs_le.mp le_rfl, hξ, by simpa using hcon⟩, ?_⟩
  rintro ⟨u, hu, hξ, hcon⟩; refine ⟨hξ, fun j ↦ ?_⟩
  have hsum_le : ∑ l : Fin n, |(WithLp.toLp 1 w) l| ≤ ∑ l : Fin n, u l :=
    Finset.sum_le_sum fun l _ ↦ abs_le.mpr (hu l)
  linarith [mul_le_mul_of_nonneg_left hsum_le (hr j), hcon j]

end Papers.arxiv_2203_01606
