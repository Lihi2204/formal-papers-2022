module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On
   Nash-Solvability of Finite Two-Person Tight Vector Game Forms", arXiv:2204.10241 (v1),
   https://arxiv.org/abs/2204.10241. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10241.Section2VectorGameForms
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Section 2 (continued): Stochastic (BWR) Games and Mean Payoff Games

This module completes the formalization of Section 2 (Subsections 2.2 and 2.3) of Vladimir
Gurvich and Mariya Naumova, *On Nash-Solvability of Finite Two-Person Tight Vector Game Forms*
(`arXiv:2204.10241v1`), under standard Lean axioms:

- **Cesàro and Abel limits of finite row-stochastic matrices**:
  the Cesàro projection `cesaroLimit P` onto `ker (1 - P)` along `range (1 - P)`, matrix
  convergence `cesaroLimit_tendsto`, row-stochasticity `cesaroLimit_mem_rowStochastic`,
  invertibility `isUnit_one_sub_smul_of_rowStochastic` for `β ∈ [0, 1)`, and Abel convergence
  `abelLimit_tendsto` of `(1 - β) • (1 - β • P)⁻¹` as `β → 1⁻`.
- **Faithful BWR games (Subsection 2.3)**:
  position ownership `PlayerOrChance`, finite sink-free BWR games `BWRGame`, induced Markov
  transition matrix `BWRGame.transitionMatrix`, stationary limit vertex distribution
  `BWRGame.limitVertexDist`, induced simplex-valued vector game form `BWRGame.toVecForm`, and
  `BWRGame.isSimplexValuedVecForm`.
- **Unconditional Gillette (1957) / Liggett–Lipman (1969) zero-sum-solvability and tightness**:
  discounted Bellman contraction, Blackwell-optimal pure stationary strategies via Cramer's rule
  over `ℝ[X]`, and passing `β → 1⁻` via `abelLimit_tendsto` to prove unconditionally
  `BWRGame.isZeroSumSolvableVec` and `BWRGame.isTightVec`.
- **Unconditional Ehrenfeucht–Mycielski (1979) / Gurvich–Karzanov–Khachiyan (1988) for mean
  payoff games (Subsection 2.2)**:
  deterministic embedding `MeanPayoffGame.toBWRGame`, exact Cesàro agreement
  `MeanPayoffGame.toBWRGame_toVecForm_eq`, and unconditional
  `isZeroSumSolvableVec_meanPayoffVecForm` and `isTightVec_meanPayoffVecForm`.

## Main declarations

- `Papers.«arxiv-2204.10241».cesaroLimit`, `Papers.«arxiv-2204.10241».cesaroLimit_tendsto`,
  `Papers.«arxiv-2204.10241».cesaroLimit_mem_rowStochastic`,
  `Papers.«arxiv-2204.10241».abelLimit_tendsto`
- `Papers.«arxiv-2204.10241».PlayerOrChance`, `Papers.«arxiv-2204.10241».BWRGame`,
  `Papers.«arxiv-2204.10241».BWRAliceStrategy`, `Papers.«arxiv-2204.10241».BWRBobStrategy`,
  `Papers.«arxiv-2204.10241».BWRGame.transitionMatrix`,
  `Papers.«arxiv-2204.10241».BWRGame.limitVertexDist`,
  `Papers.«arxiv-2204.10241».BWRGame.toVecForm`,
  `Papers.«arxiv-2204.10241».BWRGame.isSimplexValuedVecForm`
- `Papers.«arxiv-2204.10241».BWRGame.isZeroSumSolvableVec`,
  `Papers.«arxiv-2204.10241».BWRGame.isTightVec`
- `Papers.«arxiv-2204.10241».MeanPayoffGame.toBWRGame`,
  `Papers.«arxiv-2204.10241».isZeroSumSolvableVec_meanPayoffVecForm`,
  `Papers.«arxiv-2204.10241».isTightVec_meanPayoffVecForm`
-/

public section

namespace Papers.arxiv_2204_10241

open Finset Function Filter Topology Matrix

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Part A: Cesàro and Abel Limits of Finite Row-Stochastic Matrices -/

section CesaroAbelLimits

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma rowStochastic_row_sum {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (i : V) : ∑ j : V, P i j = 1 := by
  have h1 := congrFun (Matrix.mem_rowStochastic.mp hP).2 i
  simpa [Matrix.mulVec, dotProduct] using h1

private lemma rowStochastic_nonneg {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (i j : V) : 0 ≤ P i j :=
  (Matrix.mem_rowStochastic.mp hP).1 i j

private lemma rowStochastic_norm_mulVec_le {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (y : V → ℝ) : ‖P *ᵥ y‖ ≤ ‖y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
  intro i
  calc
    ‖(P *ᵥ y) i‖ = |∑ j : V, P i j * y j| := by
      simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    _ ≤ ∑ j : V, |P i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : V, P i j * |y j| := Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (rowStochastic_nonneg hP i j)]
    _ ≤ ∑ j : V, P i j * ‖y‖ := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y j)
        (rowStochastic_nonneg hP i j)
    _ = (∑ j : V, P i j) * ‖y‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖y‖ := by rw [rowStochastic_row_sum hP i, one_mul]

private lemma sum_pow_mulVec_one_sub (P : Matrix V V ℝ) (T : ℕ) (y : V → ℝ) :
    (∑ t ∈ Finset.range T, P ^ t) *ᵥ ((1 - P) *ᵥ y) = y - P ^ T *ᵥ y := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Matrix.add_mulVec, ih, Matrix.mulVec_mulVec, mul_sub, mul_one,
      ← pow_succ, Matrix.sub_mulVec]
    abel

private lemma pow_mulVec_eq_self_of_mem_ker {P : Matrix V V ℝ} {x : V → ℝ}
    (hx : x ∈ LinearMap.ker (Matrix.toLin' (1 - P))) (t : ℕ) :
    P ^ t *ᵥ x = x := by
  have h1 : P *ᵥ x = x := by
    have h0 : x - P *ᵥ x = 0 := by simpa [LinearMap.mem_ker] using hx
    exact (sub_eq_zero.mp h0).symm
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, h1]

private lemma sum_pow_mulVec_of_mem_ker {P : Matrix V V ℝ} {x : V → ℝ}
    (hx : x ∈ LinearMap.ker (Matrix.toLin' (1 - P))) (T : ℕ) :
    (∑ t ∈ Finset.range T, P ^ t) *ᵥ x = (T : ℝ) • x := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Matrix.add_mulVec, ih, pow_mulVec_eq_self_of_mem_ker hx T,
      Nat.cast_succ, add_smul, one_smul]

private lemma isCompl_ker_range_one_sub {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) :
    IsCompl (LinearMap.ker (Matrix.toLin' (1 - P))) (LinearMap.range (Matrix.toLin' (1 - P))) := by
  set L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := Matrix.toLin' (1 - P)
  have hdisj : Disjoint (LinearMap.ker L) (LinearMap.range L) := by
    rw [Submodule.disjoint_def]
    intro x hxker hxran
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hxran
    have hbound : ∀ T : ℕ, (T : ℝ) * ‖x‖ ≤ 2 * ‖y‖ := fun T ↦ by
      have heq : (T : ℝ) • x = y - P ^ T *ᵥ y := by
        calc
          (T : ℝ) • x = (∑ t ∈ Finset.range T, P ^ t) *ᵥ x :=
            (sum_pow_mulVec_of_mem_ker hxker T).symm
          _ = (∑ t ∈ Finset.range T, P ^ t) *ᵥ ((1 - P) *ᵥ y) := by rw [← hy]; rfl
          _ = y - P ^ T *ᵥ y := sum_pow_mulVec_one_sub P T y
      have hpow : P ^ T ∈ Matrix.rowStochastic ℝ V :=
        (Matrix.rowStochastic ℝ V).pow_mem hP T
      calc
        (T : ℝ) * ‖x‖ = ‖(T : ℝ) • x‖ := by rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg T)]
        _ = ‖y - P ^ T *ᵥ y‖ := by rw [heq]
        _ ≤ ‖y‖ + ‖P ^ T *ᵥ y‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + ‖y‖ := add_le_add le_rfl (rowStochastic_norm_mulVec_le hpow y)
        _ = 2 * ‖y‖ := by ring
    by_contra hx0
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨T, hT⟩ := exists_nat_gt (2 * ‖y‖ / ‖x‖)
    linarith [(div_lt_iff₀ hpos).mp hT, hbound T]
  have hsup : LinearMap.ker L ⊔ LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L) (LinearMap.range L)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, add_comm,
      LinearMap.finrank_range_add_finrank_ker L] at h1
    exact h1
  exact ⟨hdisj, codisjoint_iff.mpr hsup⟩

/-- The Cesàro limit matrix `P*` of a finite square matrix `P`, defined as the matrix of the
projection onto `ker (1 - P)` along `range (1 - P)` whenever those subspaces are complementary
(which holds for every row-stochastic matrix `P`). -/
noncomputable def cesaroLimit (P : Matrix V V ℝ) : Matrix V V ℝ := by
  classical
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := Matrix.toLin' (1 - P)
  exact if h : IsCompl (LinearMap.ker L) (LinearMap.range L) then
    LinearMap.toMatrix' ((LinearMap.ker L).subtype.comp (Submodule.projectionOnto _ _ h))
  else
    0

private lemma cesaroLimit_decomp {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (w : V → ℝ) :
    cesaroLimit P *ᵥ w ∈ LinearMap.ker (Matrix.toLin' (1 - P)) ∧
      ∃ y : V → ℝ, w = cesaroLimit P *ᵥ w + (1 - P) *ᵥ y := by
  classical
  set L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := Matrix.toLin' (1 - P)
  have hcompl : IsCompl (LinearMap.ker L) (LinearMap.range L) := isCompl_ker_range_one_sub hP
  have hmul : cesaroLimit P *ᵥ w =
      ((LinearMap.ker L).subtype.comp (Submodule.projectionOnto _ _ hcompl)) w := by
    change Matrix.toLin' (cesaroLimit P) w = _
    simp only [cesaroLimit, L, hcompl, ↓reduceDIte, Matrix.toLin'_toMatrix']
  refine ⟨by rw [hmul]; exact (Submodule.projectionOnto _ _ hcompl w).2, ?_⟩
  have hmem : w - cesaroLimit P *ᵥ w ∈ LinearMap.range L := by
    have hdecomp : w ∈ LinearMap.ker L ⊔ LinearMap.range L := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hdecomp
    have hproj : cesaroLimit P *ᵥ (x + z) = x := by
      have hmul' : cesaroLimit P *ᵥ (x + z) =
          ((LinearMap.ker L).subtype.comp (Submodule.projectionOnto _ _ hcompl)) (x + z) := by
        change Matrix.toLin' (cesaroLimit P) (x + z) = _
        simp only [cesaroLimit, L, hcompl, ↓reduceDIte, Matrix.toLin'_toMatrix']
      rw [hmul', LinearMap.comp_apply, map_add,
        Submodule.projectionOnto_apply_of_mem_left hcompl hx,
        Submodule.projectionOnto_apply_right hcompl ⟨z, hz⟩, add_zero]
      rfl
    rw [hproj, add_sub_cancel_left]
    exact hz
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hmem
  exact ⟨y, by have hy' : (1 - P) *ᵥ y = w - cesaroLimit P *ᵥ w := hy; rw [hy']; abel⟩

/-- **Cesàro convergence** for finite row-stochastic matrices: the time averages
`T⁻¹ • ∑ t < T, P ^ t` converge to `cesaroLimit P` as `T → ∞`. -/
theorem cesaroLimit_tendsto {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, P ^ t) atTop (nhds (cesaroLimit P)) := by
  have hmulVec : ∀ w : V → ℝ,
      Tendsto (fun T : ℕ ↦ ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, P ^ t) *ᵥ w)
        atTop (nhds (cesaroLimit P *ᵥ w)) := fun w ↦ by
    obtain ⟨hxker, y, hw⟩ := cesaroLimit_decomp hP w
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ T : ℕ in atTop,
        ‖((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, P ^ t) *ᵥ w - cesaroLimit P *ᵥ w‖ ≤
          (T : ℝ)⁻¹ * (2 * ‖y‖) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hpow : P ^ T ∈ Matrix.rowStochastic ℝ V :=
        (Matrix.rowStochastic ℝ V).pow_mem hP T
      have hdiff : ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, P ^ t) *ᵥ w - cesaroLimit P *ᵥ w =
          (T : ℝ)⁻¹ • (y - P ^ T *ᵥ y) := by
        have h1 : ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, P ^ t) *ᵥ w =
            cesaroLimit P *ᵥ w + (T : ℝ)⁻¹ • (y - P ^ T *ᵥ y) := by
          conv_lhs => rw [hw]
          rw [Matrix.smul_mulVec, Matrix.mulVec_add, sum_pow_mulVec_of_mem_ker hxker T,
            sum_pow_mulVec_one_sub P T y, smul_add, smul_smul, inv_mul_cancel₀ hTpos.ne', one_smul]
        rw [h1, add_sub_cancel_left]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hTpos.le)
      calc
        ‖y - P ^ T *ᵥ y‖ ≤ ‖y‖ + ‖P ^ T *ᵥ y‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + ‖y‖ := add_le_add le_rfl (rowStochastic_norm_mulVec_le hpow y)
        _ = 2 * ‖y‖ := by ring
    have hzero : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * (2 * ‖y‖)) atTop (nhds 0) := by
      rw [show (0 : ℝ) = 0 * (2 * ‖y‖) by ring]
      exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * ‖y‖)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero
  change Tendsto (fun (T : ℕ) (i j : V) ↦ ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, P ^ t) i j) atTop
    (nhds (fun i j ↦ cesaroLimit P i j))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  have hcoord := (tendsto_pi_nhds.mp (hmulVec (Pi.single j (1 : ℝ)))) i
  simpa [Matrix.mulVec_single, mul_one] using hcoord

/-- The Cesàro limit `cesaroLimit P` of a row-stochastic matrix is itself row-stochastic. -/
theorem cesaroLimit_mem_rowStochastic {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) :
    cesaroLimit P ∈ Matrix.rowStochastic ℝ V := by
  have htend : ∀ i j : V, Tendsto (fun T : ℕ ↦ ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, P ^ t) i j)
      atTop (nhds (cesaroLimit P i j)) := fun i j ↦
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp (cesaroLimit_tendsto hP)) i)) j
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, funext fun i ↦ ?_⟩
  · refine ge_of_tendsto' (htend i j) fun T ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun t _ ↦
        rowStochastic_nonneg ((Matrix.rowStochastic ℝ V).pow_mem hP t) i j)
  · have hsum_tend := tendsto_finset_sum_real Finset.univ fun j _ ↦ htend i j
    have hev : (fun T : ℕ ↦ ∑ j : V, ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, P ^ t) i j) =ᶠ[atTop]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∑ t ∈ Finset.range T, ∑ j : V, (P ^ t) i j = (T : ℝ) := by
        calc
          ∑ t ∈ Finset.range T, ∑ j : V, (P ^ t) i j = ∑ _t ∈ Finset.range T, (1 : ℝ) :=
            Finset.sum_congr rfl fun t _ ↦
              rowStochastic_row_sum ((Matrix.rowStochastic ℝ V).pow_mem hP t) i
          _ = (T : ℝ) := by simp
      rw [hinner, inv_mul_cancel₀ hTpos.ne']
    have h1 : Tendsto (fun T : ℕ ↦ ∑ j : V, ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, P ^ t) i j)
        atTop (nhds (1 : ℝ)) := tendsto_const_nhds.congr' hev.symm
    simpa [Matrix.mulVec, dotProduct] using tendsto_nhds_unique hsum_tend h1

/-- For every row-stochastic matrix `P` and discount factor `β ∈ [0, 1)`, the matrix `1 - β • P`
is invertible. -/
theorem isUnit_one_sub_smul_of_rowStochastic {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsUnit (1 - β • P) := by
  have hinj : Function.Injective (Matrix.toLin' (1 - β • P)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : x = β • (P *ᵥ x) := by
      have h0 : (1 - β • P) *ᵥ x = 0 := hx
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at h0
      exact h0
    have hnorm : ‖x‖ ≤ β * ‖x‖ := by
      calc
        ‖x‖ = ‖β • (P *ᵥ x)‖ := by rw [← h1]
        _ = β * ‖P *ᵥ x‖ := by rw [norm_smul, Real.norm_of_nonneg hβ0]
        _ ≤ β * ‖x‖ := mul_le_mul_of_nonneg_left (rowStochastic_norm_mulVec_le hP x) hβ0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  have hlin_unit : IsUnit (Matrix.toLin' (1 - β • P)) :=
    (Module.End.isUnit_iff _).mpr ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  have hdet_unit : IsUnit (1 - β • P).det := by
    rw [← LinearMap.det_toLin']
    exact (LinearMap.isUnit_iff_isUnit_det _).mp hlin_unit
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit

private lemma one_sub_smul_inv_nonneg {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (i j : V) :
    0 ≤ (1 - β • P)⁻¹ i j := by
  have hdet : IsUnit (1 - β • P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_rowStochastic hP hβ0 hβ1)
  have htel : ∀ N : ℕ,
      (1 - β • P) * (∑ t ∈ Finset.range N, β ^ t • P ^ t) = 1 - β ^ N • P ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, mul_smul_comm, sub_mul, one_mul,
        smul_mul_assoc, ← pow_succ', smul_sub, smul_smul, ← pow_succ]
      abel
  have hpart : ∀ N : ℕ, (∑ t ∈ Finset.range N, β ^ t • P ^ t) =
      (1 - β • P)⁻¹ - β ^ N • ((1 - β • P)⁻¹ * P ^ N) := fun N ↦ by
    have h1 := congrArg ((1 - β • P)⁻¹ * ·) (htel N)
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, mul_sub, mul_one,
      mul_smul_comm] at h1
    exact h1
  set C : ℝ := ∑ k : V, |(1 - β • P)⁻¹ i k|
  have hnorm_rem : ∀ N : ℕ, |((1 - β • P)⁻¹ * P ^ N) i j| ≤ C := fun N ↦ by
    have hpow : P ^ N ∈ Matrix.rowStochastic ℝ V :=
      (Matrix.rowStochastic ℝ V).pow_mem hP N
    calc
      |((1 - β • P)⁻¹ * P ^ N) i j| = |∑ k : V, (1 - β • P)⁻¹ i k * (P ^ N) k j| := by
        simp [Matrix.mul_apply]
      _ ≤ ∑ k : V, |(1 - β • P)⁻¹ i k * (P ^ N) k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ C := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (rowStochastic_nonneg hpow k j)]
        have hle1 : (P ^ N) k j ≤ 1 :=
          (Finset.single_le_sum (fun l _ ↦ rowStochastic_nonneg hpow k l) (Finset.mem_univ j)).trans
            (le_of_eq (rowStochastic_row_sum hpow k))
        nlinarith [abs_nonneg ((1 - β • P)⁻¹ i k)]
  have hrem_zero : Tendsto (fun N : ℕ ↦ β ^ N * ((1 - β • P)⁻¹ * P ^ N) i j) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow0 : Tendsto (fun N : ℕ ↦ β ^ N * C) atTop (nhds 0) := by
      convert (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const C using 1
      rw [zero_mul]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hpow0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 N)]
    exact mul_le_mul_of_nonneg_left (hnorm_rem N) (pow_nonneg hβ0 N)
  have htend : Tendsto (fun N : ℕ ↦ (∑ t ∈ Finset.range N, β ^ t • P ^ t) i j)
      atTop (nhds ((1 - β • P)⁻¹ i j)) := by
    have hsub : Tendsto (fun N : ℕ ↦ (1 - β • P)⁻¹ i j - β ^ N * ((1 - β • P)⁻¹ * P ^ N) i j)
        atTop (nhds ((1 - β • P)⁻¹ i j)) := by
      convert tendsto_const_nhds.sub hrem_zero using 1
      rw [sub_zero]
    refine hsub.congr fun N ↦ ?_
    simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
      (congrFun (congrFun (hpart N) i) j).symm
  refine ge_of_tendsto' htend fun N ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun t _ ↦
    mul_nonneg (pow_nonneg hβ0 t)
      (rowStochastic_nonneg ((Matrix.rowStochastic ℝ V).pow_mem hP t) i j)

private lemma abelMatrix_mem_rowStochastic {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (1 - β) • (1 - β • P)⁻¹ ∈ Matrix.rowStochastic ℝ V := by
  have hdet : IsUnit (1 - β • P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_rowStochastic hP hβ0 hβ1)
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ mul_nonneg (sub_nonneg.mpr hβ1.le) (one_sub_smul_inv_nonneg hP hβ0 hβ1 i j), ?_⟩
  have h1 : (1 - β • P) *ᵥ (1 : V → ℝ) = (1 - β) • (1 : V → ℝ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      (Matrix.mem_rowStochastic.mp hP).2, sub_smul, one_smul]
  have h2 := congrArg ((1 - β • P)⁻¹ *ᵥ ·) h1
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_smul] at h2
  rw [Matrix.smul_mulVec]
  exact h2.symm

/-- **Abel convergence** for finite row-stochastic matrices: `(1 - β) • (1 - β • P)⁻¹` converges
to `cesaroLimit P` as `β → 1⁻`. -/
theorem abelLimit_tendsto {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) :
    Tendsto (fun β : ℝ ↦ (1 - β) • (1 - β • P)⁻¹) (nhdsWithin 1 (Set.Iio 1))
      (nhds (cesaroLimit P)) := by
  have hmulVec : ∀ w : V → ℝ,
      Tendsto (fun β : ℝ ↦ ((1 - β) • (1 - β • P)⁻¹) *ᵥ w)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (cesaroLimit P *ᵥ w)) := fun w ↦ by
    obtain ⟨hxker, y, hw⟩ := cesaroLimit_decomp hP w
    have hker_fix : P *ᵥ (cesaroLimit P *ᵥ w) = cesaroLimit P *ᵥ w := by
      simpa using pow_mulVec_eq_self_of_mem_ker hxker 1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ β : ℝ in nhdsWithin 1 (Set.Iio 1),
        ‖((1 - β) • (1 - β • P)⁻¹) *ᵥ w - cesaroLimit P *ᵥ w‖ ≤
          ((1 - β) / β) * (2 * ‖y‖) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with β ⟨hβ0, hβ1⟩
      have hdet : IsUnit (1 - β • P).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_rowStochastic hP hβ0.le hβ1)
      have hR := abelMatrix_mem_rowStochastic hP hβ0.le hβ1
      have hfix : ((1 - β) • (1 - β • P)⁻¹) *ᵥ (cesaroLimit P *ᵥ w) = cesaroLimit P *ᵥ w := by
        have h1 : (1 - β • P) *ᵥ (cesaroLimit P *ᵥ w) = (1 - β) • (cesaroLimit P *ᵥ w) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hker_fix, sub_smul,
            one_smul]
        have h2 := congrArg ((1 - β • P)⁻¹ *ᵥ ·) h1
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
          Matrix.mulVec_smul] at h2
        rw [Matrix.smul_mulVec]; exact h2.symm
      have hran : ((1 - β) • (1 - β • P)⁻¹) *ᵥ ((1 - P) *ᵥ y) =
          ((1 - β) / β) • (y - ((1 - β) • (1 - β • P)⁻¹) *ᵥ y) := by
        have hid : β • ((1 - P) *ᵥ y) = (1 - β • P) *ᵥ y - (1 - β) • y := by
          ext u
          simp only [Pi.smul_apply, Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, smul_eq_mul]; ring
        have h1 := congrArg (((1 - β) • (1 - β • P)⁻¹) *ᵥ ·) hid
        rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul] at h1
        have h2 : ((1 - β) • (1 - β • P)⁻¹) *ᵥ ((1 - β • P) *ᵥ y) = (1 - β) • y := by
          rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
            Matrix.one_mulVec]
        rw [h2, ← smul_sub] at h1
        have h3 := congrArg (β⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hβ0.ne', one_smul, smul_smul, inv_mul_eq_div] at h3
        exact h3
      have hdiff : ((1 - β) • (1 - β • P)⁻¹) *ᵥ w - cesaroLimit P *ᵥ w =
          ((1 - β) / β) • (y - ((1 - β) • (1 - β • P)⁻¹) *ᵥ y) := by
        have h1 : ((1 - β) • (1 - β • P)⁻¹) *ᵥ w =
            cesaroLimit P *ᵥ w + ((1 - β) • (1 - β • P)⁻¹) *ᵥ ((1 - P) *ᵥ y) := by
          conv_lhs => rw [hw]
          rw [Matrix.mulVec_add, hfix]
        rw [h1, add_sub_cancel_left, hran]
      have hcoeff_nn : 0 ≤ (1 - β) / β := div_nonneg (sub_nonneg.mpr hβ1.le) hβ0.le
      rw [hdiff, norm_smul, Real.norm_of_nonneg hcoeff_nn]
      refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
      calc
        ‖y - ((1 - β) • (1 - β • P)⁻¹) *ᵥ y‖ ≤ ‖y‖ + ‖((1 - β) • (1 - β • P)⁻¹) *ᵥ y‖ :=
          norm_sub_le _ _
        _ ≤ ‖y‖ + ‖y‖ := add_le_add le_rfl (rowStochastic_norm_mulVec_le hR y)
        _ = 2 * ‖y‖ := by ring
    have hzero : Tendsto (fun β : ℝ ↦ ((1 - β) / β) * (2 * ‖y‖))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have h1 : Tendsto (fun β : ℝ ↦ ((1 - β) / β) * (2 * ‖y‖))
          (nhds 1) (nhds (((1 - (1 : ℝ)) / 1) * (2 * ‖y‖))) :=
        ((tendsto_const_nhds.sub tendsto_id).div tendsto_id one_ne_zero).mul_const _
      rw [show (0 : ℝ) = ((1 - (1 : ℝ)) / 1) * (2 * ‖y‖) by ring]
      exact h1.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero
  change Tendsto (fun (β : ℝ) (i j : V) ↦ ((1 - β) • (1 - β • P)⁻¹) i j) (nhdsWithin 1 (Set.Iio 1))
    (nhds (fun i j ↦ cesaroLimit P i j))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  have hcoord := (tendsto_pi_nhds.mp (hmulVec (Pi.single j (1 : ℝ)))) i
  simpa [Matrix.mulVec_single, mul_one] using hcoord

end CesaroAbelLimits

/-! ### Part B: Faithful BWR Games and Induced Vector Game Forms -/

section BWRGames

variable {V : Type*}

/-- Position ownership in a BWR game: Alice (`W`), Bob (`B`), or chance (`R`) (Section 2.3). -/
inductive PlayerOrChance : Type
  | alice
  | bob
  | chance
  deriving DecidableEq

/-- Finite sink-free BWR game (`V = V_A ∪ V_B ∪ V_R`) with transition probabilities at chance
positions `V_R` and an initial position distribution on `V` (Section 2.3). -/
structure BWRGame (V : Type*) [Fintype V] where
  /-- Underlying directed graph of positions and moves. -/
  digraph : Digraph V
  /-- Absence of terminal positions (`V_T = ∅`). -/
  no_sink : ∀ v : V, (digraph.outNeighborSet v).Nonempty
  /-- Partition of vertices into Alice (`V_A`), Bob (`V_B`), and chance (`V_R`). -/
  role : V → PlayerOrChance
  /-- Transition probability distribution on outgoing arcs from each chance position `v ∈ V_R`. -/
  chanceTransition :
    ∀ v : {v : V // role v = .chance}, digraph.outNeighborSet v.1 → ℝ
  /-- Nonnegativity of chance transition probabilities. -/
  chanceTransition_nonneg : ∀ v e, 0 ≤ chanceTransition v e
  /-- Normalization of chance transition probabilities at each `v ∈ V_R`. -/
  sum_chanceTransition :
    ∀ (v : {v : V // role v = .chance}) [Fintype (digraph.outNeighborSet v.1)],
      ∑ e : digraph.outNeighborSet v.1, chanceTransition v e = 1
  /-- Initial probability distribution over `V`. -/
  initDist : V → ℝ
  /-- Nonnegativity of the initial distribution. -/
  initDist_nonneg : ∀ v, 0 ≤ initDist v
  /-- Normalization of the initial distribution. -/
  sum_initDist : ∑ v : V, initDist v = 1

/-- Stationary strategies of Alice in a BWR game `G`. -/
abbrev BWRAliceStrategy [Fintype V] (G : BWRGame V) :=
  ∀ v : {v : V // G.role v = .alice}, G.digraph.outNeighborSet v.1

/-- Stationary strategies of Bob in a BWR game `G`. -/
abbrev BWRBobStrategy [Fintype V] (G : BWRGame V) :=
  ∀ v : {v : V // G.role v = .bob}, G.digraph.outNeighborSet v.1

private lemma sum_dite_outNeighbor [Fintype V] (D : Digraph V) (u : V)
    [DecidablePred (D.Adj u)] [Fintype (D.outNeighborSet u)]
    (f : D.outNeighborSet u → ℝ) :
    (∑ v : V, if hv : D.Adj u v then f ⟨v, hv⟩ else 0) =
      ∑ e : D.outNeighborSet u, f e := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun e _ ↦ ⟨⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- The Markov transition matrix `P_{x, y}` induced on `V` by a stationary strategy pair `(x, y)`
in a BWR game `G` (Section 2.3). -/
noncomputable def BWRGame.transitionMatrix [Fintype V] [DecidableEq V] (G : BWRGame V)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) : Matrix V V ℝ := by
  classical
  exact fun u v ↦
    match h : G.role u with
    | .alice => if v = (x ⟨u, h⟩).1 then 1 else 0
    | .bob => if v = (y ⟨u, h⟩).1 then 1 else 0
    | .chance => if hv : G.digraph.Adj u v then G.chanceTransition ⟨u, h⟩ ⟨v, hv⟩ else 0

/-- `G.transitionMatrix x y` is row-stochastic. -/
theorem BWRGame.transitionMatrix_mem_rowStochastic [Fintype V] [DecidableEq V] (G : BWRGame V)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) :
    G.transitionMatrix x y ∈ Matrix.rowStochastic ℝ V := by
  classical
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun u v ↦ ?_, funext fun u ↦ ?_⟩
  · dsimp only [BWRGame.transitionMatrix]
    split
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · rename_i h
      split_ifs with hv
      · exact G.chanceTransition_nonneg ⟨u, h⟩ ⟨v, hv⟩
      · exact le_rfl
  · simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    dsimp only [BWRGame.transitionMatrix]
    split
    · simp
    · simp
    · rename_i h
      let _ : Fintype (G.digraph.outNeighborSet u) := Subtype.fintype _
      rw [sum_dite_outNeighbor G.digraph u (G.chanceTransition ⟨u, h⟩)]
      exact G.sum_chanceTransition ⟨u, h⟩

/-- `G.transitionMatrix x y u v = 0` whenever `(u, v)` is not an arc of `G.digraph`. -/
theorem BWRGame.transitionMatrix_eq_zero_of_not_adj [Fintype V] [DecidableEq V] (G : BWRGame V)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) {u v : V} (hnot : ¬ G.digraph.Adj u v) :
    G.transitionMatrix x y u v = 0 := by
  classical
  dsimp only [BWRGame.transitionMatrix]
  split
  · rename_i h
    have hne : v ≠ (x ⟨u, h⟩).1 := fun heq ↦ hnot (heq ▸ (x ⟨u, h⟩).2)
    simp [hne]
  · rename_i h
    have hne : v ≠ (y ⟨u, h⟩).1 := fun heq ↦ hnot (heq ▸ (y ⟨u, h⟩).2)
    simp [hne]
  · simp [hnot]

/-- The stationary limit vertex distribution `π(x, y) = initDist ᵥ* cesaroLimit P_{x, y}` of a
BWR game `G` under stationary strategies `(x, y)` (Section 2.3). -/
noncomputable def BWRGame.limitVertexDist [Fintype V] [DecidableEq V] (G : BWRGame V)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) : V → ℝ :=
  G.initDist ᵥ* cesaroLimit (G.transitionMatrix x y)

/-- Definitional unfolding of `BWRGame.limitVertexDist`. -/
theorem BWRGame.limitVertexDist_def [Fintype V] [DecidableEq V] (G : BWRGame V)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) :
    G.limitVertexDist x y = G.initDist ᵥ* cesaroLimit (G.transitionMatrix x y) := by
  rfl

/-- Every coordinate of `G.limitVertexDist x y` is nonnegative. -/
theorem BWRGame.limitVertexDist_nonneg [Fintype V] [DecidableEq V] (G : BWRGame V)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) (u : V) :
    0 ≤ G.limitVertexDist x y u :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.initDist_nonneg v)
    (rowStochastic_nonneg (cesaroLimit_mem_rowStochastic (G.transitionMatrix_mem_rowStochastic x y))
      v u)

/-- The coordinates of `G.limitVertexDist x y` sum to `1`. -/
theorem BWRGame.sum_limitVertexDist [Fintype V] [DecidableEq V] (G : BWRGame V)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) :
    ∑ u : V, G.limitVertexDist x y u = 1 := by
  have hC := cesaroLimit_mem_rowStochastic (G.transitionMatrix_mem_rowStochastic x y)
  simp only [BWRGame.limitVertexDist, Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  calc
    ∑ v : V, ∑ u : V, G.initDist v * cesaroLimit (G.transitionMatrix x y) v u =
        ∑ v : V, G.initDist v * ∑ u : V, cesaroLimit (G.transitionMatrix x y) v u :=
      Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ v : V, G.initDist v * 1 :=
      Finset.sum_congr rfl fun v _ ↦ by rw [rowStochastic_row_sum hC v]
    _ = 1 := by simpa using G.sum_initDist

/-- The vector game form (`v`-form) associated with a BWR game `G`, mapping `(x, y)` to the
stationary limit arc-occupation probability vector
`p_{(u, v)}(x, y) = limitVertexDist x y u * transitionMatrix x y u v` (Section 2.3). -/
noncomputable def BWRGame.toVecForm [Fintype V] [DecidableEq V] (G : BWRGame V)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) :
    EuclideanSpace ℝ (G.digraph.arcSet) :=
  WithLp.toLp 2 fun e : G.digraph.arcSet ↦
    G.limitVertexDist x y e.1.1 * G.transitionMatrix x y e.1.1 e.1.2

/-- Definitional unfolding of `BWRGame.toVecForm`. -/
theorem BWRGame.toVecForm_def [Fintype V] [DecidableEq V] (G : BWRGame V) :
    G.toVecForm = fun x y ↦
      WithLp.toLp 2 fun e : G.digraph.arcSet ↦
        G.limitVertexDist x y e.1.1 * G.transitionMatrix x y e.1.1 e.1.2 := by
  rfl

/-- Coordinate evaluation of `BWRGame.toVecForm`. -/
@[simp, grind =]
theorem BWRGame.toVecForm_apply [Fintype V] [DecidableEq V] (G : BWRGame V)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) (e : G.digraph.arcSet) :
    G.toVecForm x y e = G.limitVertexDist x y e.1.1 * G.transitionMatrix x y e.1.1 e.1.2 := by
  rfl

/-- Every BWR game induces a simplex-valued `v`-form (Section 2.3). -/
theorem BWRGame.isSimplexValuedVecForm [Fintype V] [DecidableEq V] (G : BWRGame V)
    [Fintype ↥G.digraph.arcSet] :
    IsSimplexValuedVecForm G.toVecForm := by
  classical
  intro x y
  have hP := G.transitionMatrix_mem_rowStochastic x y
  refine ⟨fun e ↦ mul_nonneg (G.limitVertexDist_nonneg x y e.1.1)
    (rowStochastic_nonneg hP e.1.1 e.1.2), ?_⟩
  simp_rw [BWRGame.toVecForm_apply]
  have hsum : (∑ e : G.digraph.arcSet,
      G.limitVertexDist x y e.1.1 * G.transitionMatrix x y e.1.1 e.1.2) =
      ∑ p : V × V, G.limitVertexDist x y p.1 * G.transitionMatrix x y p.1 p.2 := by
    have h1 : (∑ e : G.digraph.arcSet,
        G.limitVertexDist x y e.1.1 * G.transitionMatrix x y e.1.1 e.1.2) =
        ∑ p : V × V, if p ∈ G.digraph.arcSet then
          G.limitVertexDist x y p.1 * G.transitionMatrix x y p.1 p.2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ ↦ e.1)
        (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · rfl
    · rw [G.transitionMatrix_eq_zero_of_not_adj x y hp, mul_zero]
  rw [hsum, Fintype.sum_prod_type]
  calc
    ∑ u : V, ∑ v : V, G.limitVertexDist x y u * G.transitionMatrix x y u v =
        ∑ u : V, G.limitVertexDist x y u * ∑ v : V, G.transitionMatrix x y u v :=
      Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ u : V, G.limitVertexDist x y u * 1 :=
      Finset.sum_congr rfl fun u _ ↦ by rw [rowStochastic_row_sum hP u]
    _ = 1 := by simpa using G.sum_limitVertexDist x y

end BWRGames

/-! ### Part C: Unconditional Zero-Sum-Solvability and Tightness of BWR Games -/

section BWRZeroSumSolvability

variable {V : Type*} [Fintype V]

private noncomputable def arcReward (G : BWRGame V) (r : EuclideanSpace ℝ G.digraph.arcSet)
    (u v : V) : ℝ := by
  classical
  exact if hv : G.digraph.Adj u v then r ⟨(u, v), hv⟩ else 0

/-- Expected one-step reward `r_{x, y}(u)` earned upon leaving vertex `u` under `(x, y)`. -/
noncomputable def BWRGame.oneStepReward [DecidableEq V] (G : BWRGame V)
    (r : EuclideanSpace ℝ G.digraph.arcSet)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) (u : V) : ℝ :=
  ∑ v : V, G.transitionMatrix x y u v * arcReward G r u v

/-- The mean-payoff reward `vecReward r (G.toVecForm x y)` equals the initial-distribution
expectation of `cesaroLimit (G.transitionMatrix x y) *ᵥ G.oneStepReward r x y`. -/
theorem BWRGame.vecReward_toVecForm [DecidableEq V] (G : BWRGame V) [Fintype ↥G.digraph.arcSet]
    (r : EuclideanSpace ℝ G.digraph.arcSet) (x : BWRAliceStrategy G) (y : BWRBobStrategy G) :
    vecReward r (G.toVecForm x y) =
      ∑ v₀ : V, G.initDist v₀ *
        (cesaroLimit (G.transitionMatrix x y) *ᵥ G.oneStepReward r x y) v₀ := by
  classical
  rw [vecReward_apply]
  have h1 : (∑ e : G.digraph.arcSet, r e * G.toVecForm x y e) =
      ∑ p : V × V, G.limitVertexDist x y p.1 *
        (G.transitionMatrix x y p.1 p.2 * arcReward G r p.1 p.2) := by
    have hbij : (∑ e : G.digraph.arcSet, r e * G.toVecForm x y e) =
        ∑ p : V × V, if hp : p ∈ G.digraph.arcSet then
          r ⟨p, hp⟩ * (G.limitVertexDist x y p.1 * G.transitionMatrix x y p.1 p.2) else 0 := by
      rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun e _ ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun p _ ↦ ⟨⟨p.1, (Finset.mem_filter.mp p.2).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun e _ ↦ by simp [BWRGame.toVecForm_apply])
    rw [hbij]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : G.digraph.Adj p.1 p.2
    · have hp' : p ∈ G.digraph.arcSet := hp
      simp only [hp', ↓reduceDIte, arcReward, hp]; ring
    · have hp' : p ∉ G.digraph.arcSet := hp
      simp only [hp', ↓reduceDIte, arcReward, hp, mul_zero]
  rw [h1, Fintype.sum_prod_type]
  calc
    ∑ u : V, ∑ v : V,
        G.limitVertexDist x y u * (G.transitionMatrix x y u v * arcReward G r u v) =
        ∑ u : V, G.limitVertexDist x y u * G.oneStepReward r x y u :=
      Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ u : V, ∑ v₀ : V,
          G.initDist v₀ * (cesaroLimit (G.transitionMatrix x y) v₀ u *
            G.oneStepReward r x y u) := Finset.sum_congr rfl fun u _ ↦ by
      simp only [BWRGame.limitVertexDist, Matrix.vecMul, dotProduct, Finset.sum_mul, mul_assoc]
    _ = ∑ v₀ : V, ∑ u : V,
          G.initDist v₀ * (cesaroLimit (G.transitionMatrix x y) v₀ u *
            G.oneStepReward r x y u) := Finset.sum_comm
    _ = ∑ v₀ : V, G.initDist v₀ *
          (cesaroLimit (G.transitionMatrix x y) *ᵥ G.oneStepReward r x y) v₀ :=
      Finset.sum_congr rfl fun v₀ _ ↦ by simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]

private noncomputable def bellmanOp (G : BWRGame V) (r : EuclideanSpace ℝ G.digraph.arcSet)
    (β : ℝ) (w : V → ℝ) (u : V) : ℝ := by
  classical
  have hne : (Finset.univ : Finset (G.digraph.outNeighborSet u)).Nonempty :=
    ⟨(G.no_sink u).to_subtype.some, Finset.mem_univ _⟩
  exact match h : G.role u with
    | .alice => Finset.univ.sup' hne (fun e ↦ r ⟨(u, e.1), e.2⟩ + β * w e.1)
    | .bob => Finset.univ.inf' hne (fun e ↦ r ⟨(u, e.1), e.2⟩ + β * w e.1)
    | .chance => ∑ e : G.digraph.outNeighborSet u,
        G.chanceTransition ⟨u, h⟩ e * (r ⟨(u, e.1), e.2⟩ + β * w e.1)

private lemma bellmanOp_mono (G : BWRGame V) (r : EuclideanSpace ℝ G.digraph.arcSet)
    {β : ℝ} (hβ0 : 0 ≤ β) {w₁ w₂ : V → ℝ} (hw : ∀ v, w₁ v ≤ w₂ v) (u : V) :
    bellmanOp G r β w₁ u ≤ bellmanOp G r β w₂ u := by
  classical
  dsimp only [bellmanOp]
  split
  · refine Finset.sup'_le _ _ fun e he ↦
      le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw e.1) hβ0))
        (Finset.le_sup' (f := fun e : G.digraph.outNeighborSet u ↦
          r ⟨(u, e.1), e.2⟩ + β * w₂ e.1) he)
  · refine Finset.le_inf' _ _ fun e he ↦
      le_trans (Finset.inf'_le (f := fun e : G.digraph.outNeighborSet u ↦
          r ⟨(u, e.1), e.2⟩ + β * w₁ e.1) he)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw e.1) hβ0))
  · rename_i h
    exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw e.1) hβ0))
      (G.chanceTransition_nonneg ⟨u, h⟩ e)

private lemma sup'_add_const {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) (a : ℝ) :
    s.sup' hs (fun x ↦ f x + a) = s.sup' hs f + a := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun x hx ↦ by linarith [Finset.le_sup' f hx]
  · have h : s.sup' hs f ≤ s.sup' hs (fun x ↦ f x + a) - a :=
      Finset.sup'_le _ _ fun x hx ↦ by linarith [Finset.le_sup' (fun x ↦ f x + a) hx]
    linarith

private lemma inf'_add_const {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) (a : ℝ) :
    s.inf' hs (fun x ↦ f x + a) = s.inf' hs f + a := by
  apply le_antisymm
  · have h : s.inf' hs (fun x ↦ f x + a) - a ≤ s.inf' hs f :=
      Finset.le_inf' _ _ fun x hx ↦ by linarith [Finset.inf'_le (fun x ↦ f x + a) hx]
    linarith
  · exact Finset.le_inf' _ _ fun x hx ↦ by linarith [Finset.inf'_le f hx]

private lemma bellmanOp_add_const (G : BWRGame V) (r : EuclideanSpace ℝ G.digraph.arcSet)
    (β : ℝ) (w : V → ℝ) (c : ℝ) (u : V) :
    bellmanOp G r β (fun v ↦ w v + c) u = bellmanOp G r β w u + β * c := by
  classical
  dsimp only [bellmanOp]
  split
  · have hfun : (fun e : G.digraph.outNeighborSet u ↦ r ⟨(u, e.1), e.2⟩ + β * (w e.1 + c)) =
        fun e ↦ (r ⟨(u, e.1), e.2⟩ + β * w e.1) + β * c := funext fun _ ↦ by ring
    rw [hfun]; exact sup'_add_const _ _ _
  · have hfun : (fun e : G.digraph.outNeighborSet u ↦ r ⟨(u, e.1), e.2⟩ + β * (w e.1 + c)) =
        fun e ↦ (r ⟨(u, e.1), e.2⟩ + β * w e.1) + β * c := funext fun _ ↦ by ring
    rw [hfun]; exact inf'_add_const _ _ _
  · rename_i h
    calc
      ∑ e : G.digraph.outNeighborSet u,
          G.chanceTransition ⟨u, h⟩ e * (r ⟨(u, e.1), e.2⟩ + β * (w e.1 + c)) =
          (∑ e : G.digraph.outNeighborSet u,
            G.chanceTransition ⟨u, h⟩ e * (r ⟨(u, e.1), e.2⟩ + β * w e.1)) +
          (∑ e : G.digraph.outNeighborSet u, G.chanceTransition ⟨u, h⟩ e) * (β * c) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by ring
      _ = (∑ e : G.digraph.outNeighborSet u,
            G.chanceTransition ⟨u, h⟩ e * (r ⟨(u, e.1), e.2⟩ + β * w e.1)) + β * c := by
        rw [G.sum_chanceTransition ⟨u, h⟩, one_mul]

private lemma bellmanOp_contracting (G : BWRGame V) (r : EuclideanSpace ℝ G.digraph.arcSet)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (bellmanOp G r β) := by
  refine ⟨by exact_mod_cast hβ1, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  have hle : ∀ (a b : V → ℝ) (u : V),
      bellmanOp G r β a u ≤ bellmanOp G r β b u + β * dist a b := fun a b u ↦ by
    have hab : ∀ v : V, a v ≤ b v + dist a b := fun v ↦ by
      have h1 : |a v - b v| ≤ dist a b := by simpa [Real.dist_eq] using dist_le_pi_dist a b v
      linarith [(abs_le.mp h1).2]
    exact (bellmanOp_mono G r hβ0 hab u).trans (le_of_eq (bellmanOp_add_const G r β b (dist a b) u))
  change dist (bellmanOp G r β w₁) (bellmanOp G r β w₂) ≤ β * dist w₁ w₂
  rw [dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)]
  intro u
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith [hle w₁ w₂ u], by rw [dist_comm]; linarith [hle w₂ w₁ u]⟩

private noncomputable def discountedValue [DecidableEq V] (G : BWRGame V)
    (r : EuclideanSpace ℝ G.digraph.arcSet)
    (β : ℝ) (x : BWRAliceStrategy G) (y : BWRBobStrategy G) : V → ℝ :=
  (1 - β • G.transitionMatrix x y)⁻¹ *ᵥ G.oneStepReward r x y

private lemma policyOp_apply [DecidableEq V] (G : BWRGame V) (r : EuclideanSpace ℝ G.digraph.arcSet)
    (β : ℝ) (x : BWRAliceStrategy G) (y : BWRBobStrategy G) (w : V → ℝ) (u : V)
    [Fintype (G.digraph.outNeighborSet u)] :
    (G.oneStepReward r x y + β • (G.transitionMatrix x y *ᵥ w)) u =
      match h : G.role u with
      | .alice => r ⟨(u, (x ⟨u, h⟩).1), (x ⟨u, h⟩).2⟩ + β * w (x ⟨u, h⟩).1
      | .bob => r ⟨(u, (y ⟨u, h⟩).1), (y ⟨u, h⟩).2⟩ + β * w (y ⟨u, h⟩).1
      | .chance => ∑ e : G.digraph.outNeighborSet u,
          G.chanceTransition ⟨u, h⟩ e * (r ⟨(u, e.1), e.2⟩ + β * w e.1) := by
  classical
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, BWRGame.oneStepReward, Matrix.mulVec,
    dotProduct]
  dsimp only [BWRGame.transitionMatrix]
  split
  · rename_i h
    have hadj : G.digraph.Adj u (x ⟨u, h⟩).1 := (x ⟨u, h⟩).2
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      arcReward, hadj, ↓reduceDIte]
  · rename_i h
    have hadj : G.digraph.Adj u (y ⟨u, h⟩).1 := (y ⟨u, h⟩).2
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      arcReward, hadj, ↓reduceDIte]
  · rename_i h
    have hsum1 : (∑ v : V, (if hv : G.digraph.Adj u v then
        G.chanceTransition ⟨u, h⟩ ⟨v, hv⟩ else 0) * arcReward G r u v) =
        ∑ e : G.digraph.outNeighborSet u, G.chanceTransition ⟨u, h⟩ e * r ⟨(u, e.1), e.2⟩ := by
      have hite : ∀ v : V, (if hv : G.digraph.Adj u v then
          G.chanceTransition ⟨u, h⟩ ⟨v, hv⟩ else 0) * arcReward G r u v =
          if hv : G.digraph.Adj u v then
            G.chanceTransition ⟨u, h⟩ ⟨v, hv⟩ * r ⟨(u, v), hv⟩ else 0 := fun v ↦ by
        by_cases hv : G.digraph.Adj u v <;> simp [hv, arcReward]
      simp_rw [hite]
      exact sum_dite_outNeighbor G.digraph u fun e ↦
        G.chanceTransition ⟨u, h⟩ e * r ⟨(u, e.1), e.2⟩
    have hsum2 : (∑ v : V, (if hv : G.digraph.Adj u v then
        G.chanceTransition ⟨u, h⟩ ⟨v, hv⟩ else 0) * w v) =
        ∑ e : G.digraph.outNeighborSet u, G.chanceTransition ⟨u, h⟩ e * w e.1 := by
      have hite : ∀ v : V, (if hv : G.digraph.Adj u v then
          G.chanceTransition ⟨u, h⟩ ⟨v, hv⟩ else 0) * w v =
          if hv : G.digraph.Adj u v then
            G.chanceTransition ⟨u, h⟩ ⟨v, hv⟩ * w v else 0 := fun v ↦ by
        by_cases hv : G.digraph.Adj u v <;> simp [hv]
      simp_rw [hite]
      exact sum_dite_outNeighbor G.digraph u fun e ↦ G.chanceTransition ⟨u, h⟩ e * w e.1
    rw [hsum1, hsum2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by ring

private lemma mulVec_mono_of_nonneg {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {a b : V → ℝ} (hab : ∀ j, a j ≤ b j) (i : V) : (M *ᵥ a) i ≤ (M *ᵥ b) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hab j) (hM i j)

private lemma exists_discounted_saddlePoint [DecidableEq V] (G : BWRGame V)
    (r : EuclideanSpace ℝ G.digraph.arcSet) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (xstar : BWRAliceStrategy G) (ystar : BWRBobStrategy G),
      (∀ (x : BWRAliceStrategy G) (u : V),
        discountedValue G r β x ystar u ≤ discountedValue G r β xstar ystar u) ∧
      (∀ (y : BWRBobStrategy G) (u : V),
        discountedValue G r β xstar ystar u ≤ discountedValue G r β xstar y u) := by
  classical
  have hcontr := bellmanOp_contracting G r hβ0 hβ1
  let v : V → ℝ := hcontr.fixedPoint (bellmanOp G r β)
  have hv_fix : bellmanOp G r β v = v := hcontr.fixedPoint_isFixedPt
  have halice : ∀ u : {u : V // G.role u = .alice},
      ∃ e : G.digraph.outNeighborSet u.1, r ⟨(u.1, e.1), e.2⟩ + β * v e.1 = v u.1 := by
    rintro ⟨u, hu⟩
    have hne : (Finset.univ : Finset (G.digraph.outNeighborSet u)).Nonempty :=
      ⟨(G.no_sink u).to_subtype.some, Finset.mem_univ _⟩
    obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_sup' hne
      (fun e : G.digraph.outNeighborSet u ↦ r ⟨(u, e.1), e.2⟩ + β * v e.1)
    refine ⟨e, ?_⟩
    have hbu := congrFun hv_fix u
    rw [← hbu]; dsimp only [bellmanOp]
    split
    · exact he.symm
    · rename_i h; rw [hu] at h; cases h
    · rename_i h; rw [hu] at h; cases h
  have hbob : ∀ u : {u : V // G.role u = .bob},
      ∃ e : G.digraph.outNeighborSet u.1, r ⟨(u.1, e.1), e.2⟩ + β * v e.1 = v u.1 := by
    rintro ⟨u, hu⟩
    have hne : (Finset.univ : Finset (G.digraph.outNeighborSet u)).Nonempty :=
      ⟨(G.no_sink u).to_subtype.some, Finset.mem_univ _⟩
    obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf' hne
      (fun e : G.digraph.outNeighborSet u ↦ r ⟨(u, e.1), e.2⟩ + β * v e.1)
    refine ⟨e, ?_⟩
    have hbu := congrFun hv_fix u
    rw [← hbu]; dsimp only [bellmanOp]
    split
    · rename_i h; rw [hu] at h; cases h
    · exact he.symm
    · rename_i h; rw [hu] at h; cases h
  choose xstar hxstar using halice
  choose ystar hystar using hbob
  have hle_v : ∀ (x : BWRAliceStrategy G) (u : V), discountedValue G r β x ystar u ≤ v u := by
    intro x u
    have hP := G.transitionMatrix_mem_rowStochastic x ystar
    have hdet :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_rowStochastic hP hβ0 hβ1)
    have hinv_v : ((1 - β • G.transitionMatrix x ystar)⁻¹ *ᵥ
        ((1 - β • G.transitionMatrix x ystar) *ᵥ v)) u = v u := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [← hinv_v]
    refine mulVec_mono_of_nonneg (one_sub_smul_inv_nonneg hP hβ0 hβ1) (fun w ↦ ?_) u
    have hbu := congrFun hv_fix w
    have hpol : (G.oneStepReward r x ystar + β • (G.transitionMatrix x ystar *ᵥ v)) w ≤ v w := by
      rw [policyOp_apply]
      split
      · rename_i h
        rw [← hbu]; dsimp only [bellmanOp]
        split
        · exact Finset.le_sup' (f := fun e : G.digraph.outNeighborSet w ↦
            r ⟨(w, e.1), e.2⟩ + β * v e.1) (Finset.mem_univ (x ⟨w, h⟩))
        · rename_i h'; rw [h] at h'; cases h'
        · rename_i h'; rw [h] at h'; cases h'
      · rename_i h; exact le_of_eq (hystar ⟨w, h⟩)
      · rename_i h
        rw [← hbu]; dsimp only [bellmanOp]
        split
        · rename_i h'; rw [h] at h'; cases h'
        · rename_i h'; rw [h] at h'; cases h'
        · exact le_rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpol
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  have hv_le : ∀ (y : BWRBobStrategy G) (u : V), v u ≤ discountedValue G r β xstar y u := by
    intro y u
    have hP := G.transitionMatrix_mem_rowStochastic xstar y
    have hdet :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_rowStochastic hP hβ0 hβ1)
    have hinv_v : ((1 - β • G.transitionMatrix xstar y)⁻¹ *ᵥ
        ((1 - β • G.transitionMatrix xstar y) *ᵥ v)) u = v u := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [← hinv_v]
    refine mulVec_mono_of_nonneg (one_sub_smul_inv_nonneg hP hβ0 hβ1) (fun w ↦ ?_) u
    have hbu := congrFun hv_fix w
    have hpol : v w ≤ (G.oneStepReward r xstar y + β • (G.transitionMatrix xstar y *ᵥ v)) w := by
      rw [policyOp_apply]
      split
      · rename_i h; exact le_of_eq (hxstar ⟨w, h⟩).symm
      · rename_i h
        rw [← hbu]; dsimp only [bellmanOp]
        split
        · rename_i h'; rw [h] at h'; cases h'
        · exact Finset.inf'_le (f := fun e : G.digraph.outNeighborSet w ↦
            r ⟨(w, e.1), e.2⟩ + β * v e.1) (Finset.mem_univ (y ⟨w, h⟩))
        · rename_i h'; rw [h] at h'; cases h'
      · rename_i h
        rw [← hbu]; dsimp only [bellmanOp]
        split
        · rename_i h'; rw [h] at h'; cases h'
        · rename_i h'; rw [h] at h'; cases h'
        · exact le_rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpol
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  have hv_eq : ∀ u : V, discountedValue G r β xstar ystar u = v u := fun u ↦
    le_antisymm (hle_v xstar u) (hv_le ystar u)
  exact ⟨xstar, ystar, fun x u ↦ by rw [hv_eq u]; exact hle_v x u,
    fun y u ↦ by rw [hv_eq u]; exact hv_le y u⟩

private noncomputable def resolventPolyMatrix [DecidableEq V] (P : Matrix V V ℝ) :
    Matrix V V (Polynomial ℝ) :=
  (1 : Matrix V V (Polynomial ℝ)) -
    (Polynomial.X : Polynomial ℝ) • P.map (Polynomial.C (R := ℝ))

private lemma map_resolventPolyMatrix [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) :
    (Polynomial.evalRingHom β).mapMatrix (resolventPolyMatrix P) = 1 - β • P := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, resolventPolyMatrix, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_sub, Polynomial.coe_evalRingHom]
  split_ifs <;>
    simp only [Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]

private lemma det_resolventPolyMatrix_pos [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    0 < (resolventPolyMatrix P).det.eval β := by
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) β, (resolventPolyMatrix P).det.eval t ≠ 0 := by
    intro t ⟨ht0, htβ⟩
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_rowStochastic hP ht0 (lt_of_le_of_lt htβ hβ1))
    have h := RingHom.map_det (Polynomial.evalRingHom t) (resolventPolyMatrix P)
    rw [map_resolventPolyMatrix] at h
    have heval : (resolventPolyMatrix P).det.eval t = (1 - t • P).det := h
    rw [heval]
    exact hunit.ne_zero
  have h0 : (resolventPolyMatrix P).det.eval 0 = 1 := by
    have h := RingHom.map_det (Polynomial.evalRingHom (0 : ℝ)) (resolventPolyMatrix P)
    rw [map_resolventPolyMatrix, zero_smul, sub_zero, Matrix.det_one] at h
    exact h
  by_contra hle
  push Not at hle
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hβ0
    (resolventPolyMatrix P).det.continuousOn ⟨hle, by linarith⟩
  exact hne t ht ht0

private lemma discountedValue_eq_poly_div [DecidableEq V] (G : BWRGame V)
    (r : EuclideanSpace ℝ G.digraph.arcSet)
    (x : BWRAliceStrategy G) (y : BWRBobStrategy G) (β : ℝ) (u : V) :
    discountedValue G r β x y u =
      (((resolventPolyMatrix (G.transitionMatrix x y)).adjugate *ᵥ
          (Polynomial.C ∘ G.oneStepReward r x y)) u).eval β /
        (resolventPolyMatrix (G.transitionMatrix x y)).det.eval β := by
  set P := G.transitionMatrix x y
  set q := G.oneStepReward r x y
  have hdet_eval : (resolventPolyMatrix P).det.eval β = (1 - β • P).det := by
    have h := RingHom.map_det (Polynomial.evalRingHom β) (resolventPolyMatrix P)
    rw [map_resolventPolyMatrix] at h; exact h
  have hadj_eval : (((resolventPolyMatrix P).adjugate *ᵥ (Polynomial.C ∘ q)) u).eval β =
      ((1 - β • P).adjugate *ᵥ q) u := by
    have h := RingHom.map_adjugate (Polynomial.evalRingHom β) (resolventPolyMatrix P)
    rw [map_resolventPolyMatrix] at h
    change (Polynomial.evalRingHom β)
      (∑ j : V, (resolventPolyMatrix P).adjugate u j * Polynomial.C (q j)) =
      ∑ j : V, (1 - β • P).adjugate u j * q j
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    have hij := congrFun (congrFun h u) j
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] using
      congrArg (· * q j) hij
  rw [hdet_eval, hadj_eval, discountedValue, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

private lemma poly_nonneg_const_on_Ioo {p : Polynomial ℝ} {β₀ β₁ β₂ : ℝ}
    (hβ₁ : β₁ ∈ Set.Ioo β₀ 1) (hβ₂ : β₂ ∈ Set.Ioo β₀ 1)
    (hno_root : p ≠ 0 → ∀ t ∈ Set.Ioo β₀ 1, p.eval t ≠ 0) :
    0 ≤ p.eval β₁ ↔ 0 ≤ p.eval β₂ := by
  by_cases hp : p = 0
  · simp [hp]
  · have hne := hno_root hp
    have hdir : ∀ {a b : ℝ}, a ∈ Set.Ioo β₀ 1 → b ∈ Set.Ioo β₀ 1 →
        0 ≤ p.eval a → 0 ≤ p.eval b := by
      intro a b ha hb hpa
      by_contra hpb
      push Not at hpb
      have hpa_pos : 0 < p.eval a := lt_of_le_of_ne hpa (hne a ha).symm
      rcases le_total a b with hab | hba
      · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hab p.continuousOn ⟨hpb.le, hpa_pos.le⟩
        exact hne t ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩ ht0
      · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hba p.continuousOn ⟨hpb.le, hpa_pos.le⟩
        exact hne t ⟨lt_of_lt_of_le hb.1 ht.1, lt_of_le_of_lt ht.2 ha.2⟩ ht0
    exact ⟨hdir hβ₁ hβ₂, hdir hβ₂ hβ₁⟩

/-- **Gillette (1957) / Liggett–Lipman (1969) zero-sum-solvability of BWR games** (Section 2.3):
every finite sink-free BWR game has a zero-sum-solvable vector game form (in pure stationary
strategies). -/
theorem BWRGame.isZeroSumSolvableVec [DecidableEq V] (G : BWRGame V) [Fintype ↥G.digraph.arcSet] :
    IsZeroSumSolvableVec G.toVecForm := by
  classical
  let _ : Fintype (BWRAliceStrategy G) := Pi.instFintype
  let _ : Fintype (BWRBobStrategy G) := Pi.instFintype
  intro r
  let D : BWRAliceStrategy G → BWRBobStrategy G → Polynomial ℝ :=
    fun x y ↦ (resolventPolyMatrix (G.transitionMatrix x y)).det
  let N : BWRAliceStrategy G → BWRBobStrategy G → V → Polynomial ℝ :=
    fun x y u ↦ ((resolventPolyMatrix (G.transitionMatrix x y)).adjugate *ᵥ
      (Polynomial.C ∘ G.oneStepReward r x y)) u
  let Q : (BWRAliceStrategy G × BWRBobStrategy G) ×
      (BWRAliceStrategy G × BWRBobStrategy G) × V → Polynomial ℝ :=
    fun ⟨(x₁, y₁), (x₂, y₂), u⟩ ↦ N x₁ y₁ u * D x₂ y₂ - N x₂ y₂ u * D x₁ y₁
  let R : Finset ℝ :=
    Finset.univ.biUnion fun idx ↦ (Q idx).roots.toFinset.filter (· < 1)
  let β₀ : ℝ :=
    if hR : R.Nonempty then max (1 / 2) ((R.max' hR + 1) / 2) else 1 / 2
  have hβ₀_pos : 0 < β₀ := by
    dsimp only [β₀]; split_ifs with hR
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · norm_num
  have hβ₀_lt_one : β₀ < 1 := by
    dsimp only [β₀]; split_ifs with hR
    · have hmax : R.max' hR < 1 := by
        have hmem := R.max'_mem hR
        simp only [R, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hmem
        exact hmem.choose_spec.2
      exact max_lt (by norm_num) (by linarith)
    · norm_num
  have hno_root : ∀ idx, Q idx ≠ 0 → ∀ t ∈ Set.Ioo β₀ 1, (Q idx).eval t ≠ 0 := by
    intro idx hne t ⟨ht0, ht1⟩ hev
    have hmem : t ∈ R := by
      simp only [R, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Multiset.mem_toFinset]
      exact ⟨idx, (Polynomial.mem_roots hne).mpr hev, ht1⟩
    have hRne : R.Nonempty := ⟨t, hmem⟩
    have hle : t ≤ R.max' hRne := Finset.le_max' R t hmem
    have hmax_lt : R.max' hRne < 1 := by
      have hm := R.max'_mem hRne
      simp only [R, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hm
      exact hm.choose_spec.2
    have hβ₀_ge : (R.max' hRne + 1) / 2 ≤ β₀ := by
      simp only [β₀, hRne, ↓reduceDIte]
      exact le_max_right _ _
    linarith
  let β₁ : ℝ := (β₀ + 1) / 2
  have hβ₁_mem : β₁ ∈ Set.Ioo β₀ 1 := ⟨by dsimp [β₁]; linarith, by dsimp [β₁]; linarith⟩
  have hβ₁_nn : 0 ≤ β₁ := le_of_lt (lt_trans hβ₀_pos hβ₁_mem.1)
  obtain ⟨xstar, ystar, hA₁, hB₁⟩ := exists_discounted_saddlePoint G r hβ₁_nn hβ₁_mem.2
  have hiff_Q : ∀ (x₁ : BWRAliceStrategy G) (y₁ : BWRBobStrategy G)
      (x₂ : BWRAliceStrategy G) (y₂ : BWRBobStrategy G) (u : V) {β : ℝ},
      0 ≤ β → β < 1 →
      (discountedValue G r β x₂ y₂ u ≤ discountedValue G r β x₁ y₁ u ↔
        0 ≤ (Q ((x₁, y₁), (x₂, y₂), u)).eval β) := by
    intro x₁ y₁ x₂ y₂ u β hβ0 hβ1
    have hD₁ := det_resolventPolyMatrix_pos (G.transitionMatrix_mem_rowStochastic x₁ y₁) hβ0 hβ1
    have hD₂ := det_resolventPolyMatrix_pos (G.transitionMatrix_mem_rowStochastic x₂ y₂) hβ0 hβ1
    rw [discountedValue_eq_poly_div G r x₂ y₂ β u, discountedValue_eq_poly_div G r x₁ y₁ β u,
      div_le_div_iff₀ hD₂ hD₁]
    simp only [Q, N, D, Polynomial.eval_sub, Polynomial.eval_mul, sub_nonneg]
  have hA_all : ∀ (x : BWRAliceStrategy G) (u : V) {β : ℝ}, β ∈ Set.Ioo β₀ 1 →
      discountedValue G r β x ystar u ≤ discountedValue G r β xstar ystar u := by
    intro x u β hβ
    have hβ0 : 0 ≤ β := le_of_lt (lt_trans hβ₀_pos hβ.1)
    rw [hiff_Q xstar ystar x ystar u hβ0 hβ.2,
      ← poly_nonneg_const_on_Ioo hβ₁_mem hβ (hno_root ((xstar, ystar), (x, ystar), u))]
    exact (hiff_Q xstar ystar x ystar u hβ₁_nn hβ₁_mem.2).mp (hA₁ x u)
  have hB_all : ∀ (y : BWRBobStrategy G) (u : V) {β : ℝ}, β ∈ Set.Ioo β₀ 1 →
      discountedValue G r β xstar ystar u ≤ discountedValue G r β xstar y u := by
    intro y u β hβ
    have hβ0 : 0 ≤ β := le_of_lt (lt_trans hβ₀_pos hβ.1)
    rw [hiff_Q xstar y xstar ystar u hβ0 hβ.2,
      ← poly_nonneg_const_on_Ioo hβ₁_mem hβ (hno_root ((xstar, y), (xstar, ystar), u))]
    exact (hiff_Q xstar y xstar ystar u hβ₁_nn hβ₁_mem.2).mp (hB₁ y u)
  have htend_val : ∀ (x : BWRAliceStrategy G) (y : BWRBobStrategy G),
      Tendsto (fun β : ℝ ↦ ∑ v₀ : V, G.initDist v₀ * ((1 - β) * discountedValue G r β x y v₀))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (vecReward r (G.toVecForm x y))) := by
    intro x y
    rw [G.vecReward_toVecForm r x y]
    refine tendsto_finset_sum_real Finset.univ fun v₀ _ ↦ ?_
    have habel := abelLimit_tendsto (G.transitionMatrix_mem_rowStochastic x y)
    have hmv : Tendsto
        (fun β : ℝ ↦ (((1 - β) • (1 - β • G.transitionMatrix x y)⁻¹) *ᵥ
          G.oneStepReward r x y) v₀)
        (nhdsWithin 1 (Set.Iio 1))
        (nhds ((cesaroLimit (G.transitionMatrix x y) *ᵥ G.oneStepReward r x y) v₀)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finset_sum_real Finset.univ fun u _ ↦
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp habel) v₀)) u).mul_const _
    refine (hmv.const_mul (G.initDist v₀)).congr fun β ↦ ?_
    simp [discountedValue, Matrix.smul_mulVec]
  refine ⟨xstar, ystar, fun x ↦ ?_, fun y ↦ ?_⟩
  · refine le_of_tendsto_of_tendsto (htend_val x ystar) (htend_val xstar ystar) ?_
    filter_upwards [Ioo_mem_nhdsLT hβ₀_lt_one] with β hβ
    exact Finset.sum_le_sum fun v₀ _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hA_all x v₀ hβ) (sub_nonneg.mpr hβ.2.le))
      (G.initDist_nonneg v₀)
  · refine le_of_tendsto_of_tendsto (htend_val xstar ystar) (htend_val xstar y) ?_
    filter_upwards [Ioo_mem_nhdsLT hβ₀_lt_one] with β hβ
    exact Finset.sum_le_sum fun v₀ _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hB_all y v₀ hβ) (sub_nonneg.mpr hβ.2.le))
      (G.initDist_nonneg v₀)

/-- **Tightness of BWR vector game forms** (Section 2.3): by Theorem 1 and unconditional
zero-sum-solvability, every finite sink-free BWR game has a tight vector game form. -/
theorem BWRGame.isTightVec [DecidableEq V] (G : BWRGame V) : IsTightVec G.toVecForm := by
  classical
  let _ : Fintype ↥G.digraph.arcSet := Subtype.fintype _
  have : Nonempty (BWRAliceStrategy G) := ⟨fun v ↦ (G.no_sink v.1).to_subtype.some⟩
  have : Nonempty (BWRBobStrategy G) := ⟨fun v ↦ (G.no_sink v.1).to_subtype.some⟩
  exact isTightVec_iff_isZeroSumSolvableVec.mpr G.isZeroSumSolvableVec

end BWRZeroSumSolvability

/-! ### Part D: Deterministic Mean Payoff Games as BWR Games -/

section MeanPayoffAsBWR

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every deterministic finite mean payoff game embeds as a BWR game with empty chance set and
Dirac initial distribution at `v₀` (Section 2.3). -/
@[expose]
noncomputable def MeanPayoffGame.toBWRGame (G : MeanPayoffGame V) (v₀ : V) : BWRGame V where
  digraph := G.digraph
  no_sink := G.no_sink
  role v := if G.isAlice v then .alice else .bob
  chanceTransition v := False.elim (by
    have hv := v.2; cases h : G.isAlice v.1 <;> simp [h] at hv)
  chanceTransition_nonneg v := False.elim (by
    have hv := v.2; cases h : G.isAlice v.1 <;> simp [h] at hv)
  sum_chanceTransition v := False.elim (by
    have hv := v.2; cases h : G.isAlice v.1 <;> simp [h] at hv)
  initDist := Pi.single v₀ 1
  initDist_nonneg v := by simp only [Pi.single_apply]; split_ifs <;> norm_num
  sum_initDist := by simp

private def detMatrix (f : V → V) : Matrix V V ℝ :=
  fun u v ↦ if v = f u then 1 else 0

private lemma detMatrix_mem_rowStochastic (f : V → V) :
    detMatrix f ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic]
  exact ⟨fun u v ↦ by dsimp [detMatrix]; split_ifs <;> norm_num,
    funext fun u ↦ by simp [Matrix.mulVec, dotProduct, detMatrix]⟩

private lemma detMatrix_pow_apply (f : V → V) (t : ℕ) (u v : V) :
    (detMatrix f ^ t) u v = if v = f^[t] u then 1 else 0 := by
  induction t generalizing v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Function.iterate_zero_apply]
    by_cases h : u = v <;> simp [h, eq_comm]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, detMatrix, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (f^[t] u)]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← Function.iterate_succ_apply' f t u]

private lemma count_mod_eq_in_range (L r q : ℕ) (hr : r < L) :
    (∑ k ∈ Finset.range (q * L), if k % L = r then (1 : ℝ) else 0) = (q : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ]
    congr 1
    calc
      (∑ j ∈ Finset.range L, if (q * L + j) % L = r then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.range L, if j = r then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
      _ = 1 := by simp [Finset.mem_range.mpr hr]

private lemma cesaroLimit_detMatrix_eq (f : V → V) (v₀ : V) (C : List V)
    (hC_pos : 0 < C.length) (hC_nodup : C.Nodup)
    (hper : ∃ t₀ : ℕ, ∀ k : ℕ, f^[t₀ + k] v₀ = C[k % C.length]'(Nat.mod_lt _ hC_pos))
    (u : V) :
    cesaroLimit (detMatrix f) v₀ u = if u ∈ C then (C.length : ℝ)⁻¹ else 0 := by
  obtain ⟨t₀, ht₀⟩ := hper
  have htend := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp
    (cesaroLimit_tendsto (detMatrix_mem_rowStochastic f))) v₀)) u
  have havg_eq : ∀ T : ℕ,
      ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, detMatrix f ^ t) v₀ u =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, if u = f^[t] v₀ then (1 : ℝ) else 0 := fun T ↦ by
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, detMatrix_pow_apply]
  simp_rw [havg_eq] at htend
  set L : ℕ := C.length
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hC_pos
  have htarget : Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, if u = f^[t] v₀ then (1 : ℝ) else 0)
      atTop (nhds (if u ∈ C then (L : ℝ)⁻¹ else 0)) := by
    by_cases hu : u ∈ C
    · simp only [hu, ↓reduceIte]
      obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem hu
      have hinv0 : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hlow : Tendsto (fun T : ℕ ↦ (L : ℝ)⁻¹ - ((t₀ + L : ℝ) / L) * (T : ℝ)⁻¹)
          atTop (nhds (L : ℝ)⁻¹) := by
        have h := tendsto_const_nhds (x := (L : ℝ)⁻¹).sub (hinv0.const_mul ((t₀ + L : ℝ) / L))
        rwa [mul_zero, sub_zero] at h
      have hhigh : Tendsto (fun T : ℕ ↦ (L : ℝ)⁻¹ + (t₀ + L : ℝ) * (T : ℝ)⁻¹)
          atTop (nhds (L : ℝ)⁻¹) := by
        have h := tendsto_const_nhds (x := (L : ℝ)⁻¹).add (hinv0.const_mul (t₀ + L : ℝ))
        rwa [mul_zero, add_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (t₀ + 1)] with T hT
        have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
        set q : ℕ := (T - t₀) / L
        have hqL_le : q * L ≤ T - t₀ := Nat.div_mul_le_self (T - t₀) L
        have hsum_ge : (q : ℝ) ≤ ∑ t ∈ Finset.range T, if u = f^[t] v₀ then (1 : ℝ) else 0 := by
          calc
            (q : ℝ) = ∑ k ∈ Finset.range (q * L), if k % L = r then (1 : ℝ) else 0 :=
              (count_mod_eq_in_range L r q hr).symm
            _ = ∑ k ∈ Finset.range (q * L), if u = f^[t₀ + k] v₀ then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun k _ ↦ by
                simp only [ht₀ k, ← hr_eq, List.Nodup.getElem_inj_iff hC_nodup, eq_comm, L]
            _ ≤ ∑ k ∈ Finset.range (T - t₀), if u = f^[t₀ + k] v₀ then (1 : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hqL_le)
                fun _ _ _ ↦ by split_ifs <;> norm_num
            _ ≤ (∑ t ∈ Finset.range t₀, if u = f^[t] v₀ then (1 : ℝ) else 0) +
                (∑ k ∈ Finset.range (T - t₀), if u = f^[t₀ + k] v₀ then (1 : ℝ) else 0) :=
              le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            _ = ∑ t ∈ Finset.range T, if u = f^[t] v₀ then (1 : ℝ) else 0 := by
              rw [← Finset.sum_range_add, show t₀ + (T - t₀) = T by omega]
        have hq_lb : (T : ℝ) - (t₀ + L : ℝ) ≤ (q : ℝ) * L := by
          have hdiv' : ((T - t₀ : ℕ) : ℝ) ≤ (q * L + L : ℕ) := by
            exact_mod_cast (Nat.lt_div_mul_add (a := T - t₀) hC_pos).le
          rw [Nat.cast_sub (by omega : t₀ ≤ T)] at hdiv'; push_cast at hdiv'; linarith
        have h1 : (L : ℝ)⁻¹ - ((t₀ + L : ℝ) / L) * (T : ℝ)⁻¹ ≤ (T : ℝ)⁻¹ * (q : ℝ) := by
          rw [show (L : ℝ)⁻¹ - ((t₀ + L : ℝ) / L) * (T : ℝ)⁻¹ =
              ((T : ℝ) - (t₀ + L : ℝ)) / ((T : ℝ) * L) by field_simp,
            div_le_iff₀ (mul_pos hTpos hLpos)]
          have : (T : ℝ)⁻¹ * (q : ℝ) * ((T : ℝ) * L) = (q : ℝ) * L := by field_simp
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hTpos.le))
      · filter_upwards [Filter.eventually_ge_atTop (t₀ + 1)] with T hT
        have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
        set q : ℕ := (T - t₀) / L
        set rem : ℕ := (T - t₀) % L
        have hsum_le : (∑ t ∈ Finset.range T, if u = f^[t] v₀ then (1 : ℝ) else 0) ≤
            (t₀ : ℝ) + (q : ℝ) + (L : ℝ) := by
          have h1 : (∑ t ∈ Finset.range t₀, if u = f^[t] v₀ then (1 : ℝ) else 0) ≤ (t₀ : ℝ) :=
            (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans
              (by simp)
          have h2 : (∑ k ∈ Finset.range (q * L), if u = f^[t₀ + k] v₀ then (1 : ℝ) else 0) =
              (q : ℝ) :=
            (Finset.sum_congr rfl fun k _ ↦ by
              simp only [ht₀ k, ← hr_eq, List.Nodup.getElem_inj_iff hC_nodup, eq_comm, L]).trans
              (count_mod_eq_in_range L r q hr)
          have h3 : (∑ k ∈ Finset.range rem,
              if u = f^[t₀ + (q * L + k)] v₀ then (1 : ℝ) else 0) ≤ (L : ℝ) :=
            (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans
              (by simpa using (show (rem : ℝ) ≤ L by exact_mod_cast (Nat.mod_lt _ hC_pos).le))
          conv_lhs =>
            rw [show T = t₀ + (T - t₀) by omega, Finset.sum_range_add,
              (Nat.div_add_mod' (T - t₀) L).symm, Finset.sum_range_add]
          linarith
        have hq_ub : (T : ℝ)⁻¹ * (q : ℝ) ≤ (L : ℝ)⁻¹ := by
          have hqL_le : (q : ℝ) * L ≤ (T : ℝ) := by
            exact_mod_cast (Nat.div_mul_le_self (T - t₀) L).trans (Nat.sub_le T t₀)
          rw [inv_mul_le_iff₀ hTpos, ← div_eq_mul_inv, le_div_iff₀ hLpos]
          exact hqL_le
        calc
          (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, if u = f^[t] v₀ then (1 : ℝ) else 0) ≤
              (T : ℝ)⁻¹ * ((t₀ : ℝ) + (q : ℝ) + (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hTpos.le)
          _ = (T : ℝ)⁻¹ * (q : ℝ) + (t₀ + L : ℝ) * (T : ℝ)⁻¹ := by ring
          _ ≤ (L : ℝ)⁻¹ + (t₀ + L : ℝ) * (T : ℝ)⁻¹ := by linarith [hq_ub]
    · simp only [hu, ↓reduceIte]
      have hzero : Tendsto (fun T : ℕ ↦ (t₀ : ℝ) * (T : ℝ)⁻¹) atTop (nhds 0) := by
        have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (t₀ : ℝ)
        rwa [mul_zero] at h
      refine squeeze_zero' (Eventually.of_forall fun T ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)) ?_ hzero
      filter_upwards [Filter.eventually_ge_atTop (t₀ + 1)] with T hT
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
      have htail : (∑ k ∈ Finset.range (T - t₀), if u = f^[t₀ + k] v₀ then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hne : u ≠ f^[t₀ + k] v₀ := fun heq ↦ hu (heq ▸ ht₀ k ▸ List.getElem_mem _)
          simp [hne]
      have hhead : (∑ t ∈ Finset.range t₀, if u = f^[t] v₀ then (1 : ℝ) else 0) ≤ (t₀ : ℝ) :=
        (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans
          (by simp)
      have hsum : (∑ t ∈ Finset.range T, if u = f^[t] v₀ then (1 : ℝ) else 0) ≤ (t₀ : ℝ) := by
        rw [show T = t₀ + (T - t₀) by omega, Finset.sum_range_add, htail, add_zero]
        exact hhead
      rw [mul_comm (t₀ : ℝ)]
      exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
  exact tendsto_nhds_unique htend htarget

private def toBWRAliceEquiv (G : MeanPayoffGame V) (v₀ : V) :
    BWRAliceStrategy (G.toBWRGame v₀) ≃ AliceStrategy G where
  toFun x v := x ⟨v.1, by simp [MeanPayoffGame.toBWRGame, v.2]⟩
  invFun x v := x ⟨v.1, by
    have hv := v.2; simp only [MeanPayoffGame.toBWRGame] at hv
    cases h : G.isAlice v.1 <;> simp [h] at hv ⊢⟩
  left_inv x := by funext ⟨v, hv⟩; rfl
  right_inv x := by funext ⟨v, hv⟩; rfl

private def toBWRBobEquiv (G : MeanPayoffGame V) (v₀ : V) :
    BWRBobStrategy (G.toBWRGame v₀) ≃ BobStrategy G where
  toFun y v := y ⟨v.1, by simp [MeanPayoffGame.toBWRGame, v.2]⟩
  invFun y v := y ⟨v.1, by
    have hv := v.2; simp only [MeanPayoffGame.toBWRGame] at hv
    cases h : G.isAlice v.1 <;> simp [h] at hv ⊢⟩
  left_inv y := by funext ⟨v, hv⟩; rfl
  right_inv y := by funext ⟨v, hv⟩; rfl

private lemma toBWRGame_transitionMatrix_eq (G : MeanPayoffGame V) (v₀ : V)
    (x : BWRAliceStrategy (G.toBWRGame v₀)) (y : BWRBobStrategy (G.toBWRGame v₀)) :
    (G.toBWRGame v₀).transitionMatrix x y =
      detMatrix (G.step (toBWRAliceEquiv G v₀ x) (toBWRBobEquiv G v₀ y)) := by
  classical
  ext u v
  dsimp only [BWRGame.transitionMatrix, detMatrix]
  rw [MeanPayoffGame.step_def]
  split
  · rename_i h
    have ha : G.isAlice u = true := by
      cases hc : G.isAlice u <;> simp [MeanPayoffGame.toBWRGame, hc] at h ⊢
    simp only [ha, ↓reduceDIte]
    rfl
  · rename_i h
    have ha : G.isAlice u = false := by
      cases hc : G.isAlice u <;> simp [MeanPayoffGame.toBWRGame, hc] at h ⊢
    simp only [ha, Bool.false_eq_true, ↓reduceDIte]
    rfl
  · rename_i h
    exfalso
    simp only [MeanPayoffGame.toBWRGame] at h
    split_ifs at h

/-- The vector game form of the BWR embedding `G.toBWRGame v₀` agrees identically with the
mean-payoff vector game form `meanPayoffVecForm G v₀`. -/
theorem MeanPayoffGame.toBWRGame_toVecForm_eq (G : MeanPayoffGame V) (v₀ : V)
    (x : BWRAliceStrategy (G.toBWRGame v₀)) (y : BWRBobStrategy (G.toBWRGame v₀)) :
    (G.toBWRGame v₀).toVecForm x y =
      meanPayoffVecForm G v₀
        (fun v ↦ x ⟨v.1, by simp [MeanPayoffGame.toBWRGame, v.2]⟩)
        (fun v ↦ y ⟨v.1, by simp [MeanPayoffGame.toBWRGame, v.2]⟩) := by
  set x' : AliceStrategy G := toBWRAliceEquiv G v₀ x
  set y' : BobStrategy G := toBWRBobEquiv G v₀ y
  have hP := toBWRGame_transitionMatrix_eq G v₀ x y
  ext e
  let e' : G.digraph.arcSet := e
  change (G.toBWRGame v₀).toVecForm x y e' = meanPayoffVecForm G v₀ x' y' e'
  rw [BWRGame.toVecForm_apply, meanPayoffVecForm_apply, cycleArcIndicator_apply,
    BWRGame.limitVertexDist_def, hP]
  have hdirac : ((G.toBWRGame v₀).initDist ᵥ* cesaroLimit (detMatrix (G.step x' y'))) e'.1.1 =
      cesaroLimit (detMatrix (G.step x' y')) v₀ e'.1.1 := by
    simp [MeanPayoffGame.toBWRGame, Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [hdirac, cesaroLimit_detMatrix_eq (G.step x' y') v₀ (eventualCycle G x' y' v₀)
    (eventualCycle_length_pos G x' y' v₀) (eventualCycle_nodup G x' y' v₀)
    (eventualCycle_iterate_periodic G x' y' v₀) e'.1.1]
  simp only [mem_cycleArcFinset_iff, eventualCycle_mem_cycleArcList_iff, detMatrix]
  by_cases h1 : e.1.1 ∈ eventualCycle G x' y' v₀ <;>
    by_cases h2 : e.1.2 = G.step x' y' e.1.1 <;>
    simp [h1, h2, e', x', y']

/-- **Ehrenfeucht–Mycielski (1979) / Gurvich–Karzanov–Khachiyan (1988) zero-sum-solvability of
mean payoff games** (Section 2.2): every finite sink-free mean payoff game has a zero-sum-solvable
vector game form in pure stationary strategies. -/
theorem isZeroSumSolvableVec_meanPayoffVecForm (G : MeanPayoffGame V) [Fintype ↥G.digraph.arcSet]
    (v₀ : V) : IsZeroSumSolvableVec (meanPayoffVecForm G v₀) := by
  intro r
  have hzs := @BWRGame.isZeroSumSolvableVec V _ _ (G.toBWRGame v₀) ‹Fintype ↥G.digraph.arcSet›
  obtain ⟨x, y, hA, hB⟩ := hzs r
  refine ⟨toBWRAliceEquiv G v₀ x, toBWRBobEquiv G v₀ y, fun x' ↦ ?_, fun y' ↦ ?_⟩
  · have h := hA ((toBWRAliceEquiv G v₀).symm x')
    rw [G.toBWRGame_toVecForm_eq v₀, G.toBWRGame_toVecForm_eq v₀] at h
    have hx' : (fun (v : {v : V // G.isAlice v = true}) ↦
        ((toBWRAliceEquiv G v₀).symm x') ⟨v.1, by simp [MeanPayoffGame.toBWRGame, v.2]⟩) = x' :=
      (toBWRAliceEquiv G v₀).apply_symm_apply x'
    rwa [hx'] at h
  · have h := hB ((toBWRBobEquiv G v₀).symm y')
    rw [G.toBWRGame_toVecForm_eq v₀, G.toBWRGame_toVecForm_eq v₀] at h
    have hy' : (fun (v : {v : V // G.isAlice v = false}) ↦
        ((toBWRBobEquiv G v₀).symm y') ⟨v.1, by simp [MeanPayoffGame.toBWRGame, v.2]⟩) = y' :=
      (toBWRBobEquiv G v₀).apply_symm_apply y'
    rwa [hy'] at h

/-- **Tightness of mean payoff vector game forms** (Section 2.2): by Theorem 1 and unconditional
zero-sum-solvability, every finite sink-free mean payoff game induces a tight `v`-form. -/
theorem isTightVec_meanPayoffVecForm (G : MeanPayoffGame V) (v₀ : V) :
    IsTightVec (meanPayoffVecForm G v₀) := by
  classical
  let _ : Fintype ↥G.digraph.arcSet := Subtype.fintype _
  have : Nonempty (AliceStrategy G) := ⟨fun v ↦ (G.no_sink v.1).to_subtype.some⟩
  have : Nonempty (BobStrategy G) := ⟨fun v ↦ (G.no_sink v.1).to_subtype.some⟩
  exact isTightVec_iff_isZeroSumSolvableVec.mpr (isZeroSumSolvableVec_meanPayoffVecForm G v₀)

end MeanPayoffAsBWR

end Papers.arxiv_2204_10241
