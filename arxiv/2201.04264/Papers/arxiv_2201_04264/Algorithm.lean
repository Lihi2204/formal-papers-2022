module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang, "Optimization Condition and Algorithm of
Optimization with Convertible Nonconvex Function", arXiv:2201.04264 (staged source, 2022-01-11),
https://arxiv.org/abs/2201.04264. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import «Papers».arxiv_2201_04264.Duality

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.Differentiability

/-!
# Augmented Lagrange Penalty Function (ALPF) Algorithm and Block Decomposition

Convergence analysis, finite-termination optimality, block coordinate decomposition, and
constrained `(UOP)` equivalence for the Augmented Lagrange Penalty Function (ALPF) algorithm for
convertible nonconvex optimization `(CNP)` on real Hilbert product spaces `WithLp 2 (E × F)`.

## Main declarations

- **Level sets, quadratic penalty, and gradients**: `ConvertibleForm.levelSet`,
  `ConvertibleForm.HasBoundedLevelSets`, `ConvertibleForm.penaltyFun`, `hasDerivAt_max_zero_sq`,
  `ConvertibleForm.differentiableAt_augLagrangian`, `ConvertibleForm.gradient_augLagrangian_eq`,
  `continuous_gradient_of_convexOn`.
- **ALPF update rules and sequences**: `ConvertibleForm.alpfNextU`,
  `ConvertibleForm.alpfNextU_nonneg`, `ConvertibleForm.alpfNextV`,
  `ConvertibleForm.ALPFStep3Stop`, `ConvertibleForm.IsALPFSequence`,
  `ConvertibleForm.IsALPFSequence.rho_eq`, `ConvertibleForm.IsALPFSequence.rho_pos`,
  `ConvertibleForm.IsALPFSequence.tendsto_rho`, `ConvertibleForm.IsALPFSequence.u_nonneg`.
- **Inactive-multiplier vanishing, finite stop, and convergence**:
  `ConvertibleForm.alpf_u_eventually_zero_of_gIneq_lt_zero`,
  `ConvertibleForm.alpf_u_tendsto_zero_of_gIneq_lt_zero`,
  `ConvertibleForm.alpf_finite_stop_isMinOn`, `ConvertibleForm.alpf_note_exact_optimality`,
  `ConvertibleForm.alpf_sequence_isBounded`, `ConvertibleForm.alpf_subseq_mem_feasibleSet`,
  `ConvertibleForm.alpf_subseq_fritzJohn`,
  `ConvertibleForm.alpf_convergent_fritzJohn_and_optimality`,
  `ConvertibleForm.alpf_exists_clusterPt`.
- **Constrained `(UOP)` and block decomposition**:
  `ConvertibleForm.isMinOn_set_iff_isMinOn_feasibleSet_inter`,
  `ConvertibleForm.isMinOn_feasibleSet_inter_mem_exactSet`, `blockExtract`, `blockInsert`,
  `blockExtract_blockInsert`, `blockInsert_blockExtract`, `blockExtract_blockInsert_ne`,
  `ConvertibleForm.blockAugLagrangian`, `ConvertibleForm.blockAugLagrangian_eq_augLagrangian`,
  `ConvertibleForm.isMinOn_blockAugLagrangian_of_isMinOn_full`.
- **Theorem 9(ii) counterexample**: `thm9CounterexampleForm`, `theorem9_ii_counterexample`.

## Source correspondence

Anchored to Section 4 (lines 874–1018, 1054–1059) of
`CNP2_arXiv.tex` (`arXiv:2201.04264v1`):

- ALPF Algorithm (Steps 1–4, lines 884–902): `alpfNextU`, `alpfNextV`, `ALPFStep3Stop`,
  `IsALPFSequence`.
- Note (lines 904–905): `alpf_note_exact_optimality`.
- Level sets `S(π, g)` (lines 907–909) and penalty functions `H_k` / `F` (lines 923, 1054–1059):
  `levelSet`, `HasBoundedLevelSets`, `penaltyFun`.
- Lemma 3 (lines 911–916): `alpf_u_eventually_zero_of_gIneq_lt_zero`,
  `alpf_u_tendsto_zero_of_gIneq_lt_zero`.
- Theorem 9(i) (line 926): `alpf_finite_stop_isMinOn`.
- Theorem 9(ii) and `\eqref{eq:d31}`–`\eqref{eq:d35}` (lines 928–979):
  `gradient_augLagrangian_eq`, `alpf_sequence_isBounded`, `alpf_subseq_mem_feasibleSet`,
  `alpf_subseq_fritzJohn`, `alpf_convergent_fritzJohn_and_optimality`, `alpf_exists_clusterPt`,
  `thm9CounterexampleForm`, `theorem9_ii_counterexample`.
- Block decomposition `(CNP)_j` and `\eqref{eq:d45}` (lines 980–1006): `blockExtract`,
  `blockInsert`, `blockAugLagrangian`, `blockAugLagrangian_eq_augLagrangian`,
  `isMinOn_blockAugLagrangian_of_isMinOn_full`.
- Constrained `(UOP)` on `S` (lines 1008–1017): `isMinOn_set_iff_isMinOn_feasibleSet_inter`,
  `isMinOn_feasibleSet_inter_mem_exactSet`.

## Formalization notes

Three discrepancies in Theorem 9(ii) of `arXiv:2201.04264v1` (lines 928–979) are repaired here:

1. Normalization of unbounded multipliers yields the Fritz John condition `η ≥ 0` with
   `η + ∑ αᵢ + ∑ |βⱼ| = 1`, rather than `η > 0` unconditionally.
2. Complementary slackness from Lemma 3 is `αᵢ gᵢ(z*) = 0` rather than `αᵢ ∇ gᵢ(z*) = 0` as
   printed in `(29)` (`\eqref{eq:d32}`, witnessed on `thm9CounterexampleForm` by
   `theorem9_ii_counterexample`, noting that Step 3 would stop at `k = 1` if enabled).
3. Global optimality of `fstLp z*` for `(UOP)` under `βⱼ ≥ 0` requires `η > 0` (together with
   complementary slackness `αᵢ gᵢ(z*) = 0`), as formalized in
   `alpf_convergent_fritzJohn_and_optimality` under full-sequence convergence.
-/

@[expose] public section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2201_04264

/-! ### Calculus helpers: positive-part square derivative and convex gradient continuity -/

section CalculusHelpers

/-- The function `x ↦ (max x 0) ^ 2` is everywhere differentiable on `ℝ` with derivative
`2 * max t 0` at `t`. -/
theorem hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : (fun x : ℝ ↦ (max x 0) ^ 2) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with x hx; simp [max_eq_right (le_of_lt hx)]
    simpa [max_eq_right ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_eq_mul, mul_zero]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq : (max h 0) ^ 2 ≤ ‖h‖ ^ 2 :=
      sq_le_sq' (by linarith [le_max_right h 0, norm_nonneg h])
        (max_le (Real.le_norm_self h) (norm_nonneg h))
    calc (max h 0) ^ 2 ≤ ‖h‖ * ‖h‖ := by linarith [hsq]
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  · have heq : (fun x : ℝ ↦ (max x 0) ^ 2) =ᶠ[𝓝 t] fun x : ℝ ↦ x ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx; simp [max_eq_left (le_of_lt hx)]
    simpa [max_eq_left ht.le] using
      (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t)
        |>.congr_of_eventuallyEq heq

/-- Every globally Fréchet-differentiable convex function on a real Hilbert space has a continuous
gradient. -/
theorem continuous_gradient_of_convexOn {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] {φ : Z → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) :
    Continuous (gradient φ) := by
  let f : Z → EReal := fun z ↦ (φ z : EReal)
  have hf_toReal : (fun z ↦ (f z).toReal) = φ := funext fun z ↦ EReal.toReal_coe (φ z)
  have hf_conv : Convex ℝ {p : Z × ℝ | f p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    have hp' : φ p.1 ≤ p.2 := EReal.coe_le_coe_iff.1 hp
    have hq' : φ q.1 ≤ q.2 := EReal.coe_le_coe_iff.1 hq
    change (φ (a • p.1 + b • q.1) : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    refine EReal.coe_le_coe ?_
    have hle := hconv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hle
    exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left hp' ha)
      (mul_le_mul_of_nonneg_left hq' hb))
  have hbot : ∀ z : Z, f z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot (φ z)
  have htop : ∀ z : Z, f z ≠ ⊤ := fun z ↦ EReal.coe_ne_top (φ z)
  have hmem : ∀ z : Z, gradient φ z ∈ TauCeti.subdifferential (innerₗ Z) f z := fun z ↦ by
    have hd : DifferentiableAt ℝ (fun z' ↦ (f z').toReal) z := hf_toReal.symm ▸ hdiff z
    simpa only [hf_toReal] using
      TauCeti.gradient_toReal_mem_subdifferential hf_conv hbot (htop z) hd
  refine continuous_iff_continuousAt.2 fun z ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  have hgrad : HasGradientAt (fun z' ↦ (f z').toReal) (gradient φ z) z :=
    hf_toReal.symm ▸ (hdiff z).hasGradientAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (TauCeti.eventually_forall_mem_subdifferential_norm_sub_le
      (Filter.Eventually.of_forall htop) hgrad (half_pos hε))
  refine ⟨δ, hδ, fun z' hz' ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hball hz' (gradient φ z') (hmem z')).trans_lt (half_lt_self hε)

end CalculusHelpers

namespace ConvertibleForm

/-! ### Level sets, penalty function, and global gradient of the augmented Lagrangian -/

section LevelSetsAndPenalty

variable {E F : Type*} {s r : ℕ} (form : ConvertibleForm E F s r)

/-- Sublevel set `{z | form.g z ≤ π}` of the lifted objective `form.g`. -/
def levelSet (π : ℝ) : Set (WithLp 2 (E × F)) := {z | form.g z ≤ π}
theorem levelSet_def (π : ℝ) : form.levelSet π = {z | form.g z ≤ π} := rfl
@[simp, grind =] theorem mem_levelSet_iff {π : ℝ} {z : WithLp 2 (E × F)} :
    z ∈ form.levelSet π ↔ form.g z ≤ π := Iff.rfl

/-- Bounded-level-set condition: every positive sublevel set `form.levelSet π` (`π > 0`) is
bounded. -/
def HasBoundedLevelSets [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] : Prop :=
  ∀ π > 0, Bornology.IsBounded (form.levelSet π)
theorem hasBoundedLevelSets_def [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] :
    form.HasBoundedLevelSets = ∀ π > 0, Bornology.IsBounded (form.levelSet π) := rfl
theorem hasBoundedLevelSets_iff [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] :
    form.HasBoundedLevelSets ↔ ∀ π > 0, Bornology.IsBounded (form.levelSet π) := Iff.rfl

/-- Quadratic penalty function
`form.g z + ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 + ρ * ∑ j, (form.hEq j z) ^ 2`. -/
def penaltyFun (z : WithLp 2 (E × F)) (ρ : ℝ) : ℝ :=
  form.g z + ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 + ρ * ∑ j, (form.hEq j z) ^ 2
theorem penaltyFun_def :
    form.penaltyFun = fun z ρ ↦
      form.g z + ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 + ρ * ∑ j, (form.hEq j z) ^ 2 := rfl
@[simp, grind =] theorem penaltyFun_apply (z : WithLp 2 (E × F)) (ρ : ℝ) :
    form.penaltyFun z ρ =
      form.g z + ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 + ρ * ∑ j, (form.hEq j z) ^ 2 := rfl

end LevelSetsAndPenalty

section AugLagrangianCalculus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {s r : ℕ}
  {form : ConvertibleForm E F s r}

omit [InnerProductSpace ℝ E] [CompleteSpace E] [InnerProductSpace ℝ F] [CompleteSpace F] in
private lemma differentiableAt_lagrangian_aux [NormedSpace ℝ E] [NormedSpace ℝ F]
    {z : WithLp 2 (E × F)} {u : Fin s → ℝ} {v : Fin r → ℝ}
    (hg : DifferentiableAt ℝ form.g z) (hgI : ∀ i, DifferentiableAt ℝ (form.gIneq i) z)
    (hhE : ∀ j, DifferentiableAt ℝ (form.hEq j) z) :
    DifferentiableAt ℝ (fun w ↦ form.lagrangian w u v) z := by
  have hfn : (fun w ↦ form.lagrangian w u v) =
      fun w ↦ form.g w + (∑ i, u i * form.gIneq i w) + (∑ j, v j * form.hEq j w) :=
    funext fun w ↦ form.lagrangian_apply w u v
  rw [hfn]
  exact (hg.add (DifferentiableAt.fun_sum fun i _ ↦ (hgI i).const_mul _)).add
    (DifferentiableAt.fun_sum fun j _ ↦ (hhE j).const_mul _)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [InnerProductSpace ℝ F] [CompleteSpace F] in
private lemma hasFDerivAt_augLagrangian_aux [NormedSpace ℝ E] [NormedSpace ℝ F]
    {z : WithLp 2 (E × F)} (u : Fin s → ℝ) (v : Fin r → ℝ) (ρ : ℝ)
    (hg : DifferentiableAt ℝ form.g z) (hgI : ∀ i, DifferentiableAt ℝ (form.gIneq i) z)
    (hhE : ∀ j, DifferentiableAt ℝ (form.hEq j) z) :
    HasFDerivAt (fun w ↦ form.augLagrangian w u v ρ)
      (fderiv ℝ form.g z +
        (∑ i, (u i + 2 * ρ * max (form.gIneq i z) 0) • fderiv ℝ (form.gIneq i) z) +
        (∑ j, (v j + 2 * ρ * form.hEq j z) • fderiv ℝ (form.hEq j) z)) z := by
  have hL : HasFDerivAt (fun w ↦ form.lagrangian w u v)
      (fderiv ℝ form.g z + (∑ i, u i • fderiv ℝ (form.gIneq i) z) +
        (∑ j, v j • fderiv ℝ (form.hEq j) z)) z := by
    convert (hg.hasFDerivAt.add
      (HasFDerivAt.fun_sum fun i _ ↦ (hgI i).hasFDerivAt.const_mul (u i))).add
      (HasFDerivAt.fun_sum fun j _ ↦ (hhE j).hasFDerivAt.const_mul (v j)) using 1
    exact funext fun w ↦ (form.lagrangian_apply w u v).symm
  have hp1 : HasFDerivAt (fun w ↦ ρ * ∑ i, (max (form.gIneq i w) 0) ^ 2)
      (∑ i, (2 * ρ * max (form.gIneq i z) 0) • fderiv ℝ (form.gIneq i) z) z := by
    have hsum : HasFDerivAt (fun w ↦ ∑ i, (max (form.gIneq i w) 0) ^ 2)
        (∑ i, (2 * max (form.gIneq i z) 0) • fderiv ℝ (form.gIneq i) z) z :=
      HasFDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_max_zero_sq (form.gIneq i z)).comp_hasFDerivAt z (hgI i).hasFDerivAt
    convert hsum.const_mul ρ using 1
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul]; ring_nf
  have hp2 : HasFDerivAt (fun w ↦ ρ * ∑ j, (form.hEq j w) ^ 2)
      (∑ j, (2 * ρ * form.hEq j z) • fderiv ℝ (form.hEq j) z) z := by
    have hsum : HasFDerivAt (fun w ↦ ∑ j, (form.hEq j w) ^ 2)
        (∑ j, (2 * form.hEq j z) • fderiv ℝ (form.hEq j) z) z :=
      HasFDerivAt.fun_sum fun j _ ↦ by convert (hhE j).hasFDerivAt.pow 2 using 1; simp
    convert hsum.const_mul ρ using 1
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]; ring_nf
  convert (hL.add hp1).add hp2 using 1
  · exact funext fun w ↦ (form.augLagrangian_apply w u v ρ).symm
  · simp only [add_smul, Finset.sum_add_distrib]; abel

omit [InnerProductSpace ℝ E] [CompleteSpace E] [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- Differentiability of `w ↦ form.augLagrangian w u v ρ` at any point `z` where `form.g`,
`form.gIneq i`, and `form.hEq j` are differentiable. -/
theorem differentiableAt_augLagrangian [NormedSpace ℝ E] [NormedSpace ℝ F]
    {z : WithLp 2 (E × F)} (u : Fin s → ℝ) (v : Fin r → ℝ) (ρ : ℝ)
    (hg : DifferentiableAt ℝ form.g z) (hgI : ∀ i, DifferentiableAt ℝ (form.gIneq i) z)
    (hhE : ∀ j, DifferentiableAt ℝ (form.hEq j) z) :
    DifferentiableAt ℝ (fun w ↦ form.augLagrangian w u v ρ) z :=
  (hasFDerivAt_augLagrangian_aux u v ρ hg hgI hhE).differentiableAt

/-- Global gradient expansion of the augmented Lagrangian `w ↦ form.augLagrangian w u v ρ` at any
point `z` (not necessarily feasible) where `form.g`, `form.gIneq i`, and `form.hEq j` are
differentiable. -/
theorem gradient_augLagrangian_eq {z : WithLp 2 (E × F)} (u : Fin s → ℝ) (v : Fin r → ℝ) (ρ : ℝ)
    (hg : DifferentiableAt ℝ form.g z) (hgI : ∀ i, DifferentiableAt ℝ (form.gIneq i) z)
    (hhE : ∀ j, DifferentiableAt ℝ (form.hEq j) z) :
    gradient (fun w ↦ form.augLagrangian w u v ρ) z =
      gradient form.g z +
        (∑ i, (u i + 2 * ρ * max (form.gIneq i z) 0) • gradient (form.gIneq i) z) +
        (∑ j, (v j + 2 * ρ * form.hEq j z) • gradient (form.hEq j) z) := by
  have hgrad : HasGradientAt (fun w ↦ form.augLagrangian w u v ρ)
      (gradient form.g z +
        (∑ i, (u i + 2 * ρ * max (form.gIneq i z) 0) • gradient (form.gIneq i) z) +
        (∑ j, (v j + 2 * ρ * form.hEq j z) • gradient (form.hEq j) z)) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_sum, map_sum, toDual_gradient]
    simp only [map_smul, toDual_gradient]
    exact hasFDerivAt_augLagrangian_aux u v ρ hg hgI hhE
  exact hgrad.gradient

end AugLagrangianCalculus

/-! ### ALPF algorithm updates, stopping criterion, and iterate sequences -/

section ALPFDefinitions

variable {E F : Type*} {s r : ℕ} (form : ConvertibleForm E F s r)

/-- Inequality-multiplier update rule for the ALPF algorithm. -/
noncomputable def alpfNextU (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (ρ : ℝ) (i : Fin s) : ℝ :=
  if 0 ≤ form.gIneq i z then u i + 2 * ρ * max (form.gIneq i z) 0 else 0
theorem alpfNextU_def :
    form.alpfNextU = fun z u ρ i ↦
      if 0 ≤ form.gIneq i z then u i + 2 * ρ * max (form.gIneq i z) 0 else 0 := rfl
@[simp, grind =] theorem alpfNextU_apply (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (ρ : ℝ)
    (i : Fin s) :
    form.alpfNextU z u ρ i =
      if 0 ≤ form.gIneq i z then u i + 2 * ρ * max (form.gIneq i z) 0 else 0 := rfl

/-- The ALPF inequality-multiplier update preserves nonnegativity whenever `0 ≤ u` and `0 ≤ ρ`. -/
theorem alpfNextU_nonneg {z : WithLp 2 (E × F)} {u : Fin s → ℝ} {ρ : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hρ : 0 ≤ ρ) (i : Fin s) :
    0 ≤ form.alpfNextU z u ρ i := by
  rw [alpfNextU_apply]; split_ifs
  · exact add_nonneg (hu i) (mul_nonneg (mul_nonneg (by positivity) hρ) (le_max_right _ _))
  · exact le_rfl

/-- Equality-multiplier update rule for the ALPF algorithm. -/
def alpfNextV (z : WithLp 2 (E × F)) (v : Fin r → ℝ) (ρ : ℝ) (j : Fin r) : ℝ :=
  v j + 2 * ρ * form.hEq j z
theorem alpfNextV_def :
    form.alpfNextV = fun z v ρ j ↦ v j + 2 * ρ * form.hEq j z := rfl
@[simp, grind =] theorem alpfNextV_apply (z : WithLp 2 (E × F)) (v : Fin r → ℝ) (ρ : ℝ)
    (j : Fin r) :
    form.alpfNextV z v ρ j = v j + 2 * ρ * form.hEq j z := rfl

/-- Finite-termination optimality criterion for the ALPF algorithm: primal feasibility, dual
nonnegativity, complementary slackness, and global convexity of the Lagrangian. -/
def ALPFStep3Stop [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) : Prop :=
  z ∈ form.feasibleSet ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, u i * form.gIneq i z = 0) ∧
    ConvexOn ℝ Set.univ (fun w ↦ form.lagrangian w u v)
theorem alpfStep3Stop_def [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) :
    form.ALPFStep3Stop z u v = (z ∈ form.feasibleSet ∧ (∀ i, 0 ≤ u i) ∧
      (∀ i, u i * form.gIneq i z = 0) ∧
      ConvexOn ℝ Set.univ (fun w ↦ form.lagrangian w u v)) := rfl
@[simp, grind =] theorem alpfStep3Stop_iff [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {z : WithLp 2 (E × F)} {u : Fin s → ℝ} {v : Fin r → ℝ} :
    form.ALPFStep3Stop z u v ↔ z ∈ form.feasibleSet ∧ (∀ i, 0 ≤ u i) ∧
      (∀ i, u i * form.gIneq i z = 0) ∧
      ConvexOn ℝ Set.univ (fun w ↦ form.lagrangian w u v) := Iff.rfl

section SequenceDefs

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- An infinite sequence of iterates `(z, u, v, ρ)` generated by the ALPF algorithm with penalty
growth factor `N > 1`. -/
def IsALPFSequence (z : ℕ → WithLp 2 (E × F)) (u : ℕ → Fin s → ℝ) (v : ℕ → Fin r → ℝ)
    (ρ : ℕ → ℝ) (N : ℝ) : Prop :=
  0 < ρ 0 ∧ 1 < N ∧ (∀ i, 0 ≤ u 0 i) ∧
    (∀ k, gradient (fun w ↦ form.augLagrangian w (u k) (v k) (ρ k)) (z k) = 0) ∧
    (∀ k, u (k + 1) = form.alpfNextU (z k) (u k) (ρ k)) ∧
    (∀ k, v (k + 1) = form.alpfNextV (z k) (v k) (ρ k)) ∧
    (∀ k, ρ (k + 1) = N * ρ k)
theorem isALPFSequence_def (z : ℕ → WithLp 2 (E × F)) (u : ℕ → Fin s → ℝ) (v : ℕ → Fin r → ℝ)
    (ρ : ℕ → ℝ) (N : ℝ) :
    form.IsALPFSequence z u v ρ N = (0 < ρ 0 ∧ 1 < N ∧ (∀ i, 0 ≤ u 0 i) ∧
      (∀ k, gradient (fun w ↦ form.augLagrangian w (u k) (v k) (ρ k)) (z k) = 0) ∧
      (∀ k, u (k + 1) = form.alpfNextU (z k) (u k) (ρ k)) ∧
      (∀ k, v (k + 1) = form.alpfNextV (z k) (v k) (ρ k)) ∧
      (∀ k, ρ (k + 1) = N * ρ k)) := rfl
theorem isALPFSequence_iff {z : ℕ → WithLp 2 (E × F)} {u : ℕ → Fin s → ℝ} {v : ℕ → Fin r → ℝ}
    {ρ : ℕ → ℝ} {N : ℝ} :
    form.IsALPFSequence z u v ρ N ↔ 0 < ρ 0 ∧ 1 < N ∧ (∀ i, 0 ≤ u 0 i) ∧
      (∀ k, gradient (fun w ↦ form.augLagrangian w (u k) (v k) (ρ k)) (z k) = 0) ∧
      (∀ k, u (k + 1) = form.alpfNextU (z k) (u k) (ρ k)) ∧
      (∀ k, v (k + 1) = form.alpfNextV (z k) (v k) (ρ k)) ∧
      (∀ k, ρ (k + 1) = N * ρ k) := Iff.rfl

variable {form} {z : ℕ → WithLp 2 (E × F)} {u : ℕ → Fin s → ℝ} {v : ℕ → Fin r → ℝ}
  {ρ : ℕ → ℝ} {N : ℝ}

/-- Geometric progression formula `ρ k = N ^ k * ρ 0` for the ALPF penalty parameters. -/
theorem IsALPFSequence.rho_eq (h : form.IsALPFSequence z u v ρ N) (k : ℕ) :
    ρ k = N ^ k * ρ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [h.2.2.2.2.2.2 k, ih, pow_succ']; ring

/-- Every ALPF penalty parameter `ρ k` is strictly positive. -/
theorem IsALPFSequence.rho_pos (h : form.IsALPFSequence z u v ρ N) (k : ℕ) : 0 < ρ k :=
  h.rho_eq k ▸ mul_pos (pow_pos (by linarith [h.2.1]) k) h.1

/-- The ALPF penalty parameter sequence `ρ` diverges to `+∞`. -/
theorem IsALPFSequence.tendsto_rho (h : form.IsALPFSequence z u v ρ N) :
    Tendsto ρ atTop atTop :=
  ((tendsto_pow_atTop_atTop_of_one_lt h.2.1).atTop_mul_const h.1).congr fun k ↦ (h.rho_eq k).symm

/-- Every ALPF inequality multiplier iterate `u k i` is nonnegative. -/
theorem IsALPFSequence.u_nonneg (h : form.IsALPFSequence z u v ρ N) (k : ℕ) (i : Fin s) :
    0 ≤ u k i := by
  revert i
  induction k with
  | zero => exact h.2.2.1
  | succ k ih =>
    intro i; rw [h.2.2.2.2.1 k]; exact form.alpfNextU_nonneg ih (h.rho_pos k).le i

end SequenceDefs

end ALPFDefinitions

/-! ### Inactive-multiplier vanishing, finite termination, and convergence -/

section ALPFNote

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {s r : ℕ}
  {form : ConvertibleForm E F s r}

/-- Exactness note for the ALPF algorithm: if `z ∈ exactSet f`, `0 ≤ u`,
`A(z; u, v, ρ) = g(z)`, and `(L(z; u, v) : EReal) = θ(u, v)`, then `(g(z) : EReal) = θ(u, v)` and
`fstLp z` is a global minimizer of `f` on `Set.univ`. -/
theorem alpf_note_exact_optimality {f : E → ℝ} (hrep : form.Represents f)
    {z : WithLp 2 (E × F)} {u : Fin s → ℝ} {v : Fin r → ℝ} {ρ : ℝ}
    (hmem : z ∈ form.exactSet f) (hu : ∀ i, 0 ≤ u i)
    (hAg : form.augLagrangian z u v ρ = form.g z)
    (hLdual : (form.lagrangian z u v : EReal) = form.dualFun u v) :
    (form.g z : EReal) = form.dualFun u v ∧ IsMinOn f Set.univ (fstLp z) := by
  have hdual : (form.g z : EReal) = form.dualFun u v :=
    ((form.augLagrangian_of_mem_feasibleSet hmem.1 u v ρ).symm.trans hAg) ▸ hLdual
  have hmin_g : IsMinOn form.g form.feasibleSet z := fun w hw ↦
    EReal.coe_le_coe_iff.1 (hdual ▸ form.weakDuality_feasible hw u v hu)
  exact ⟨hdual, (form.isMinOn_feasibleSet_mem_exactSet hrep hmem.1 hmin_g).2⟩

end ALPFNote

section Convergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {s r : ℕ}
  {form : ConvertibleForm E F s r}

/-- If an ALPF iterate sequence converges to `zStar` and `form.gIneq i zStar < 0`, then both
`u k i` and its augmented effective weight `u k i + 2 * ρ k * max (form.gIneq i (z k)) 0`
eventually vanish identically. -/
theorem alpf_u_eventually_zero_of_gIneq_lt_zero {z : ℕ → WithLp 2 (E × F)}
    {u : ℕ → Fin s → ℝ} {v : ℕ → Fin r → ℝ} {ρ : ℕ → ℝ} {N : ℝ}
    {zStar : WithLp 2 (E × F)} {i : Fin s}
    (halpf : form.IsALPFSequence z u v ρ N) (hcont : Continuous (form.gIneq i))
    (htend : Tendsto z atTop (𝓝 zStar)) (hlt : form.gIneq i zStar < 0) :
    ∀ᶠ k in atTop, u k i = 0 ∧ u k i + 2 * ρ k * max (form.gIneq i (z k)) 0 = 0 := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (((hcont.tendsto zStar).comp htend).eventually (Iio_mem_nhds hlt))
  refine eventually_atTop.2 ⟨K + 1, fun k hk ↦ ?_⟩
  have hsucc : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
  have hu0 : u k i = 0 := by
    rw [← hsucc, halpf.2.2.2.2.1 (k - 1), alpfNextU_apply]
    exact ite_eq_right_iff.mpr fun hle ↦ (not_lt.2 hle (hK (k - 1) (by omega))).elim
  have hmax0 : max (form.gIneq i (z k)) 0 = 0 := max_eq_right (le_of_lt (hK k (by omega)))
  exact ⟨hu0, by rw [hu0, hmax0]; ring⟩

/-- If an ALPF iterate sequence converges to `zStar` and `form.gIneq i zStar < 0`, then
`u k i → 0` as `k → ∞`. -/
theorem alpf_u_tendsto_zero_of_gIneq_lt_zero {z : ℕ → WithLp 2 (E × F)}
    {u : ℕ → Fin s → ℝ} {v : ℕ → Fin r → ℝ} {ρ : ℕ → ℝ} {N : ℝ}
    {zStar : WithLp 2 (E × F)} {i : Fin s}
    (halpf : form.IsALPFSequence z u v ρ N) (hcont : Continuous (form.gIneq i))
    (htend : Tendsto z atTop (𝓝 zStar)) (hlt : form.gIneq i zStar < 0) :
    Tendsto (fun k ↦ u k i) atTop (𝓝 0) :=
  tendsto_const_nhds.congr'
    ((alpf_u_eventually_zero_of_gIneq_lt_zero halpf hcont htend hlt).mono fun _ hk ↦ hk.1.symm)

/-- Finite termination of the ALPF algorithm: if `∇ A(z; u, v, ρ) = 0` and the stopping criterion
`ALPFStep3Stop z u v` holds, then zero duality gap holds and `z` minimizes `g` on `feasibleSet`,
lies in `exactSet f`, and projects to a global minimizer of `f` on `Set.univ`. -/
theorem alpf_finite_stop_isMinOn {f : E → ℝ} (hrep : form.Represents f)
    (hdiff : form.IsDifferentiable) {z : WithLp 2 (E × F)} {u : Fin s → ℝ} {v : Fin r → ℝ}
    {ρ : ℝ} (hgrad : gradient (fun w ↦ form.augLagrangian w u v ρ) z = 0)
    (hstop : form.ALPFStep3Stop z u v) :
    (form.g z : EReal) = form.dualFun u v ∧ IsMinOn form.g form.feasibleSet z ∧
      z ∈ form.exactSet f ∧ IsMinOn f Set.univ (fstLp z) := by
  rcases (form.alpfStep3Stop_iff).1 hstop with ⟨hz, hu, hcomp, hconvL⟩
  have hz' := (form.mem_feasibleSet_iff).1 hz
  have hd := (form.isDifferentiable_iff).1 hdiff
  have hmax : ∀ i, max (form.gIneq i z) 0 = 0 := fun i ↦ max_eq_right (hz'.1 i)
  have hgradA := gradient_augLagrangian_eq (form := form) u v ρ (hd.2.2.1 z)
    (fun i ↦ hd.2.2.2.1 i z) (fun j ↦ hd.2.2.2.2 j z)
  have hgradL : gradient (fun w ↦ form.lagrangian w u v) z = 0 := by
    rw [gradient_lagrangian_eq (form := form) u v (hd.2.2.1 z)
      (fun i ↦ hd.2.2.2.1 i z) (fun j ↦ hd.2.2.2.2 j z)]
    simpa [hmax, hz'.2] using hgradA.symm.trans hgrad
  have hdiffL := differentiableAt_lagrangian_aux (u := u) (v := v) (hd.2.2.1 z)
    (fun i ↦ hd.2.2.2.1 i z) (fun j ↦ hd.2.2.2.2 j z)
  have hdual := corollary4_ii hz hconvL hdiffL hgradL hcomp
  have hmin_g := (strongDuality_of_g_eq_dualFun hz hu hdiff hdual).2.2.1
  have ⟨hexact, hmin_f⟩ := form.isMinOn_feasibleSet_mem_exactSet hrep hz hmin_g
  exact ⟨hdual, hmin_g, hexact, hmin_f⟩

/-- Boundedness of ALPF iterates: if positive sublevel sets of `form.g` are bounded and the
penalty values `form.penaltyFun (z k) (ρ k)` are bounded above, then `Set.range z` is bounded. -/
theorem alpf_sequence_isBounded {z : ℕ → WithLp 2 (E × F)} {u : ℕ → Fin s → ℝ}
    {v : ℕ → Fin r → ℝ} {ρ : ℕ → ℝ} {N : ℝ} (hbddLvl : form.HasBoundedLevelSets)
    (halpf : form.IsALPFSequence z u v ρ N)
    (hbddH : BddAbove (Set.range fun k ↦ form.penaltyFun (z k) (ρ k))) :
    Bornology.IsBounded (Set.range z) := by
  obtain ⟨M, hM⟩ := hbddH
  refine (hbddLvl (max M 1) (lt_of_lt_of_le zero_lt_one (le_max_right M 1))).subset ?_
  rintro _ ⟨k, rfl⟩
  have hpen : form.penaltyFun (z k) (ρ k) ≤ M := hM ⟨k, rfl⟩
  have hp1 : 0 ≤ ρ k * ∑ i, (max (form.gIneq i (z k)) 0) ^ 2 :=
    mul_nonneg (halpf.rho_pos k).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hp2 : 0 ≤ ρ k * ∑ j, (form.hEq j (z k)) ^ 2 :=
    mul_nonneg (halpf.rho_pos k).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [mem_levelSet_iff]; rw [penaltyFun_apply] at hpen; linarith [le_max_left M 1]

/-- Feasibility of cluster points: any limit point `zStar` of a convergent subsequence of an ALPF
sequence with bounded-above penalty values lies in `form.feasibleSet`. -/
theorem alpf_subseq_mem_feasibleSet {z : ℕ → WithLp 2 (E × F)} {u : ℕ → Fin s → ℝ}
    {v : ℕ → Fin r → ℝ} {ρ : ℕ → ℝ} {N : ℝ} (hdiff : form.IsDifferentiable)
    (halpf : form.IsALPFSequence z u v ρ N)
    (hbddH : BddAbove (Set.range fun k ↦ form.penaltyFun (z k) (ρ k)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {zStar : WithLp 2 (E × F)}
    (htend : Tendsto (z ∘ φ) atTop (𝓝 zStar)) :
    zStar ∈ form.feasibleSet := by
  obtain ⟨M, hM⟩ := hbddH
  have hd := (form.isDifferentiable_iff).1 hdiff
  let viol : WithLp 2 (E × F) → ℝ := fun w ↦
    (∑ i, (max (form.gIneq i w) 0) ^ 2) + (∑ j, (form.hEq j w) ^ 2)
  have hviol_cont : Continuous viol :=
    (continuous_finsetSum _ fun i _ ↦
      ((hd.2.2.2.1 i).continuous.max continuous_const).pow 2).add
      (continuous_finsetSum _ fun j _ ↦ (hd.2.2.2.2 j).continuous.pow 2)
  have hviol_zero : Tendsto (fun k ↦ viol (z (φ k))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun k ↦ M - form.g ((z ∘ φ) k)) atTop (𝓝 (M - form.g zStar)) :=
      tendsto_const_nhds.sub ((hd.2.2.1.continuous.tendsto zStar).comp htend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hnum.div_atTop (halpf.tendsto_rho.comp hφ.tendsto_atTop))
      (fun k ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun k ↦ ?_)
    have hpen : form.penaltyFun (z (φ k)) (ρ (φ k)) ≤ M := hM ⟨φ k, rfl⟩
    rw [penaltyFun_apply] at hpen
    dsimp only [viol, Function.comp_apply]
    rw [le_div_iff₀ (halpf.rho_pos (φ k))]
    linarith
  have hv0 := tendsto_nhds_unique ((hviol_cont.tendsto zStar).comp htend) hviol_zero
  have hsum1 : ∑ i, (max (form.gIneq i zStar) 0) ^ 2 = 0 := by
    have h1 : 0 ≤ ∑ i, (max (form.gIneq i zStar) 0) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ j, (form.hEq j zStar) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hv0]
  have hsum2 : ∑ j, (form.hEq j zStar) ^ 2 = 0 := by linarith [hv0, hsum1]
  refine (form.mem_feasibleSet_iff).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hsq0 : (max (form.gIneq i zStar) 0) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum1 i (Finset.mem_univ i)
    exact (le_max_left _ _).trans_eq (sq_eq_zero_iff.1 hsq0)
  · exact sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum2 j (Finset.mem_univ j))

private lemma alpf_subseq_fritzJohn_aux {z : ℕ → WithLp 2 (E × F)} {u : ℕ → Fin s → ℝ}
    {v : ℕ → Fin r → ℝ} {ρ : ℕ → ℝ} {N : ℝ} (hdiff : form.IsDifferentiable)
    (halpf : form.IsALPFSequence z u v ρ N)
    (hbddH : BddAbove (Set.range fun k ↦ form.penaltyFun (z k) (ρ k)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {zStar : WithLp 2 (E × F)}
    (htend : Tendsto (z ∘ φ) atTop (𝓝 zStar)) :
    zStar ∈ form.feasibleSet ∧
      ∃ (η : ℝ) (α : Fin s → ℝ) (β : Fin r → ℝ) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ 0 ≤ η ∧ (∀ i, 0 ≤ α i) ∧
        η + (∑ i, α i) + (∑ j, |β j|) = 1 ∧
        η • gradient form.g zStar + (∑ i, α i • gradient (form.gIneq i) zStar) +
          (∑ j, β j • gradient (form.hEq j) zStar) = 0 ∧
        ∀ i, Tendsto
          (fun k ↦ (u (φ (ψ k)) i + 2 * ρ (φ (ψ k)) * max (form.gIneq i (z (φ (ψ k)))) 0) /
            (1 + (∑ i', (u (φ (ψ k)) i' +
                2 * ρ (φ (ψ k)) * max (form.gIneq i' (z (φ (ψ k)))) 0)) +
              (∑ j', |v (φ (ψ k)) j' + 2 * ρ (φ (ψ k)) * form.hEq j' (z (φ (ψ k)))|)))
          atTop (𝓝 (α i)) := by
  have hzStar := alpf_subseq_mem_feasibleSet hdiff halpf hbddH hφ htend
  have hd := (form.isDifferentiable_iff).1 hdiff
  let uBar : ℕ → Fin s → ℝ := fun k i ↦ u k i + 2 * ρ k * max (form.gIneq i (z k)) 0
  let vBar : ℕ → Fin r → ℝ := fun k j ↦ v k j + 2 * ρ k * form.hEq j (z k)
  let γ : ℕ → ℝ := fun k ↦ 1 + (∑ i, uBar k i) + (∑ j, |vBar k j|)
  have huBar_nn : ∀ k i, 0 ≤ uBar k i := fun k i ↦
    add_nonneg (halpf.u_nonneg k i)
      (mul_nonneg (mul_nonneg (by positivity) (halpf.rho_pos k).le) (le_max_right _ _))
  have hγ_ge_one : ∀ k, 1 ≤ γ k := fun k ↦ by
    have h1 : 0 ≤ ∑ i, uBar k i := Finset.sum_nonneg fun i _ ↦ huBar_nn k i
    have h2 : 0 ≤ ∑ j, |vBar k j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [γ]; linarith
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ lt_of_lt_of_le zero_lt_one (hγ_ge_one k)
  let ηSeq : ℕ → ℝ := fun k ↦ (γ k)⁻¹
  let αSeq : ℕ → Fin s → ℝ := fun k i ↦ uBar k i / γ k
  let βSeq : ℕ → Fin r → ℝ := fun k j ↦ vBar k j / γ k
  let K : Set (ℝ × (Fin s → ℝ) × (Fin r → ℝ)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ.pi fun _ : Fin s ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin r ↦ Set.Icc (-1 : ℝ) 1)
  have hK_compact : IsCompact K :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hmemK : ∀ k : ℕ, (ηSeq (φ k), αSeq (φ k), βSeq (φ k)) ∈ K := fun k ↦ by
    refine ⟨⟨inv_nonneg.2 (hγ_pos (φ k)).le, inv_le_one_of_one_le₀ (hγ_ge_one (φ k))⟩,
      fun i _ ↦ ⟨div_nonneg (huBar_nn (φ k) i) (hγ_pos (φ k)).le, ?_⟩, fun j _ ↦ ?_⟩
    · rw [div_le_one (hγ_pos (φ k))]
      have hi := Finset.single_le_sum (fun i' _ ↦ huBar_nn (φ k) i') (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j', |vBar (φ k) j'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp only [γ]; linarith
    · refine abs_le.1 ?_
      rw [show |βSeq (φ k) j| = |vBar (φ k) j| / γ (φ k) by
        simp [βSeq, abs_div, abs_of_pos (hγ_pos (φ k))], div_le_one (hγ_pos (φ k))]
      have hj := Finset.single_le_sum (f := fun j' ↦ |vBar (φ k) j'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have h1 : 0 ≤ ∑ i', uBar (φ k) i' := Finset.sum_nonneg fun i' _ ↦ huBar_nn (φ k) i'
      dsimp only [γ]; linarith
  obtain ⟨⟨η, α, β⟩, hlimK, ψ, hψ, htendK⟩ := hK_compact.tendsto_subseq hmemK
  have hη_lim : Tendsto (fun k ↦ ηSeq (φ (ψ k))) atTop (𝓝 η) :=
    (continuous_fst.tendsto _).comp htendK
  have hα_lim : ∀ i, Tendsto (fun k ↦ αSeq (φ (ψ k)) i) atTop (𝓝 (α i)) := fun i ↦
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd) |>.tendsto _).comp htendK
  have hβ_lim : ∀ j, Tendsto (fun k ↦ βSeq (φ (ψ k)) j) atTop (𝓝 (β j)) := fun j ↦
    ((continuous_apply j).comp (continuous_snd.comp continuous_snd) |>.tendsto _).comp htendK
  have hnorm_eq : ∀ n : ℕ, ηSeq n + (∑ i, αSeq n i) + (∑ j, |βSeq n j|) = 1 := fun n ↦ by
    have hβabs : ∀ j, |βSeq n j| = |vBar n j| / γ n := fun j ↦ by
      simp [βSeq, abs_div, abs_of_pos (hγ_pos n)]
    simp only [ηSeq, αSeq, hβabs, ← Finset.sum_div, ← one_div]
    rw [← add_div, ← add_div]; exact div_self (hγ_pos n).ne'
  have hnorm : η + (∑ i, α i) + (∑ j, |β j|) = 1 :=
    tendsto_nhds_unique
      ((hη_lim.add (tendsto_finsetSum _ fun i _ ↦ hα_lim i)).add
        (tendsto_finsetSum _ fun j _ ↦ (hβ_lim j).abs))
      (tendsto_const_nhds.congr fun k ↦ (hnorm_eq (φ (ψ k))).symm)
  have hgrad_scaled : ∀ n : ℕ,
      ηSeq n • gradient form.g (z n) + (∑ i, αSeq n i • gradient (form.gIneq i) (z n)) +
        (∑ j, βSeq n j • gradient (form.hEq j) (z n)) = 0 := fun n ↦ by
    have h0 := (gradient_augLagrangian_eq (form := form) (u n) (v n) (ρ n) (hd.2.2.1 (z n))
      (fun i ↦ hd.2.2.2.1 i (z n)) (fun j ↦ hd.2.2.2.2 j (z n))).symm.trans (halpf.2.2.2.1 n)
    have hsmul := congrArg (fun w ↦ (γ n)⁻¹ • w) h0
    simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero] at hsmul
    simpa only [ηSeq, αSeq, βSeq, uBar, vBar, div_eq_inv_mul] using hsmul
  have hz_sub : Tendsto (fun k ↦ z (φ (ψ k))) atTop (𝓝 zStar) := htend.comp hψ.tendsto_atTop
  have hcg := continuous_gradient_of_convexOn hd.1.1 hd.2.2.1
  have hcgI : ∀ i, Continuous (gradient (form.gIneq i)) := fun i ↦
    continuous_gradient_of_convexOn (hd.1.2.1 i) (hd.2.2.2.1 i)
  have hchE : ∀ j, Continuous (gradient (form.hEq j)) := fun j ↦
    continuous_gradient_of_convexOn (hd.1.2.2 j) (hd.2.2.2.2 j)
  have hgrad_zero : η • gradient form.g zStar + (∑ i, α i • gradient (form.gIneq i) zStar) +
      (∑ j, β j • gradient (form.hEq j) zStar) = 0 :=
    tendsto_nhds_unique
      (((hη_lim.smul ((hcg.tendsto zStar).comp hz_sub)).add
        (tendsto_finsetSum _ fun i _ ↦
          (hα_lim i).smul (((hcgI i).tendsto zStar).comp hz_sub))).add
        (tendsto_finsetSum _ fun j _ ↦
          (hβ_lim j).smul (((hchE j).tendsto zStar).comp hz_sub)))
      (tendsto_const_nhds.congr fun k ↦ (hgrad_scaled (φ (ψ k))).symm)
  exact ⟨hzStar, η, α, β, ψ, hψ, hlimK.1.1, fun i ↦ (hlimK.2.1 i (mem_univ i)).1, hnorm,
    hgrad_zero, hα_lim⟩

/-- Fritz John stationarity at cluster points of an ALPF sequence: any limit point `zStar` of a
convergent subsequence lies in `form.feasibleSet` and admits normalized Fritz John multipliers
`(η, α, β)` with `0 ≤ η`, `0 ≤ α`, `η + ∑ αᵢ + ∑ |βⱼ| = 1`, and vanishing weighted gradient. -/
theorem alpf_subseq_fritzJohn {z : ℕ → WithLp 2 (E × F)} {u : ℕ → Fin s → ℝ}
    {v : ℕ → Fin r → ℝ} {ρ : ℕ → ℝ} {N : ℝ} (hdiff : form.IsDifferentiable)
    (halpf : form.IsALPFSequence z u v ρ N)
    (hbddH : BddAbove (Set.range fun k ↦ form.penaltyFun (z k) (ρ k)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {zStar : WithLp 2 (E × F)}
    (htend : Tendsto (z ∘ φ) atTop (𝓝 zStar)) :
    zStar ∈ form.feasibleSet ∧
      ∃ (η : ℝ) (α : Fin s → ℝ) (β : Fin r → ℝ),
        0 ≤ η ∧ (∀ i, 0 ≤ α i) ∧ η + (∑ i, α i) + (∑ j, |β j|) = 1 ∧
        η • gradient form.g zStar + (∑ i, α i • gradient (form.gIneq i) zStar) +
          (∑ j, β j • gradient (form.hEq j) zStar) = 0 := by
  obtain ⟨hzStar, η, α, β, _, _, hη, hα, hnorm, hgrad, _⟩ :=
    alpf_subseq_fritzJohn_aux hdiff halpf hbddH hφ htend
  exact ⟨hzStar, η, α, β, hη, hα, hnorm, hgrad⟩

/-- Repaired convergence and global optimality for a convergent ALPF sequence: the limit `zStar`
lies in `form.feasibleSet`, satisfies normalized Fritz John stationarity together with
complementary slackness `αᵢ gᵢ(z*) = 0`, and whenever `0 < η` and `0 ≤ β`, `zStar` minimizes
`form.g` on `form.feasibleSet`, lies in `form.exactSet f`, and projects to a global minimizer of
`f` on `Set.univ`. -/
theorem alpf_convergent_fritzJohn_and_optimality {f : E → ℝ} (hrep : form.Represents f)
    (hdiff : form.IsDifferentiable) {z : ℕ → WithLp 2 (E × F)} {u : ℕ → Fin s → ℝ}
    {v : ℕ → Fin r → ℝ} {ρ : ℕ → ℝ} {N : ℝ} (halpf : form.IsALPFSequence z u v ρ N)
    (hbddH : BddAbove (Set.range fun k ↦ form.penaltyFun (z k) (ρ k)))
    {zStar : WithLp 2 (E × F)} (htend : Tendsto z atTop (𝓝 zStar)) :
    zStar ∈ form.feasibleSet ∧
      ∃ (η : ℝ) (α : Fin s → ℝ) (β : Fin r → ℝ),
        0 ≤ η ∧ (∀ i, 0 ≤ α i) ∧ η + (∑ i, α i) + (∑ j, |β j|) = 1 ∧
        η • gradient form.g zStar + (∑ i, α i • gradient (form.gIneq i) zStar) +
          (∑ j, β j • gradient (form.hEq j) zStar) = 0 ∧
        (∀ i, α i * form.gIneq i zStar = 0) ∧
        (0 < η → (∀ j, 0 ≤ β j) →
          IsMinOn form.g form.feasibleSet zStar ∧ zStar ∈ form.exactSet f ∧
            IsMinOn f Set.univ (fstLp zStar)) := by
  obtain ⟨hzStar, η, α, β, ψ, hψ, hη, hα, hnorm, hgrad, hα_lim⟩ :=
    alpf_subseq_fritzJohn_aux hdiff halpf hbddH strictMono_id htend
  have hd := (form.isDifferentiable_iff).1 hdiff
  have hzStar' := (form.mem_feasibleSet_iff).1 hzStar
  have hcomp : ∀ i, α i * form.gIneq i zStar = 0 := fun i ↦ by
    rcases eq_or_lt_of_le (hzStar'.1 i) with heq | hlt
    · simp [heq]
    · have hev := hψ.tendsto_atTop.eventually
        (alpf_u_eventually_zero_of_gIneq_lt_zero halpf (hd.2.2.2.1 i).continuous htend hlt)
      have hα0 : α i = 0 := tendsto_nhds_unique (hα_lim i)
        (tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [hk.2]))
      simp [hα0]
  refine ⟨hzStar, η, α, β, hη, hα, hnorm, hgrad, hcomp, fun hη_pos hβ_nn ↦ ?_⟩
  let uStar : Fin s → ℝ := fun i ↦ α i / η
  let vStar : Fin r → ℝ := fun j ↦ β j / η
  have huStar : ∀ i, 0 ≤ uStar i := fun i ↦ div_nonneg (hα i) hη_pos.le
  have hvStar : ∀ j, 0 ≤ vStar j := fun j ↦ div_nonneg (hβ_nn j) hη_pos.le
  have hgrad_kkt : gradient form.g zStar + (∑ i, uStar i • gradient (form.gIneq i) zStar) +
      (∑ j, vStar j • gradient (form.hEq j) zStar) = 0 := by
    have hsmul := congrArg (fun w ↦ η⁻¹ • w) hgrad
    simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero, inv_mul_cancel₀ hη_pos.ne',
      one_smul] at hsmul
    simpa only [uStar, vStar, div_eq_inv_mul] using hsmul
  have hcomp_kkt : ∀ i, uStar i * form.gIneq i zStar = 0 := fun i ↦ by
    simp only [uStar, div_mul_eq_mul_div, hcomp i, zero_div]
  have hdual := (strongDualityPlus_kkt_iff hzStar huStar hvStar hdiff).1 ⟨hgrad_kkt, hcomp_kkt⟩
  have hmin_g := (strongDualityPlus_optimality hzStar huStar hdual).1
  have ⟨hexact, hmin_f⟩ := form.isMinOn_feasibleSet_mem_exactSet hrep hzStar hmin_g
  exact ⟨hmin_g, hexact, hmin_f⟩

/-- Existence of a convergent subsequence in finite dimensions: under bounded positive level sets
and bounded-above penalty values, every ALPF sequence admits a convergent subsequence. -/
theorem alpf_exists_clusterPt [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {z : ℕ → WithLp 2 (E × F)} {u : ℕ → Fin s → ℝ} {v : ℕ → Fin r → ℝ} {ρ : ℕ → ℝ} {N : ℝ}
    (hbddLvl : form.HasBoundedLevelSets) (halpf : form.IsALPFSequence z u v ρ N)
    (hbddH : BddAbove (Set.range fun k ↦ form.penaltyFun (z k) (ρ k))) :
    ∃ zStar, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 zStar) := by
  obtain ⟨R, hR⟩ := (alpf_sequence_isBounded hbddLvl halpf hbddH).subset_closedBall
    (0 : WithLp 2 (E × F))
  have _ : FiniteDimensional ℝ (WithLp 2 (E × F)) :=
    (jointEquiv (E := E) (F := F)).toLinearEquiv.finiteDimensional
  obtain ⟨zStar, _, φ, hφ, htend⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (E × F)) R).tendsto_subseq fun k ↦ hR ⟨k, rfl⟩
  exact ⟨zStar, φ, hφ, htend⟩

end Convergence

/-! ### Constrained optimization equivalence on `S` -/

section ConstrainedEquivalence

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {s r : ℕ} {form : ConvertibleForm E F s r}

/-- Constrained global optimality equivalence on `S`: at `pairLp xStar yStar ∈ exactSet f`,
`xStar` minimizes `f` on `S` iff `pairLp xStar yStar` minimizes `form.g` on
`{z ∈ form.feasibleSet | fstLp z ∈ S}`. -/
theorem isMinOn_set_iff_isMinOn_feasibleSet_inter {f : E → ℝ} (S : Set E)
    (hrep : form.Represents f) {xStar : E} {yStar : F}
    (hmem : pairLp xStar yStar ∈ form.exactSet f) :
    IsMinOn f S xStar ↔
      IsMinOn form.g {z ∈ form.feasibleSet | fstLp z ∈ S} (pairLp xStar yStar) := by
  have heq : form.g (pairLp xStar yStar) = f xStar := by simpa [fstLp_pairLp] using hmem.2
  refine ⟨fun hx z hz ↦ heq ▸ (hx hz.2).trans (hrep.f_le_g_of_mem_feasibleSet hz.1),
    fun hz x hxS ↦ ?_⟩
  obtain ⟨y, hy⟩ := hrep.exists_mem_exactSet x
  have hgx : form.g (pairLp x y) = f x := by simpa [fstLp_pairLp] using hy.2
  change f xStar ≤ f x
  rw [← heq, ← hgx]
  exact hz ⟨hy.1, by simpa [fstLp_pairLp] using hxS⟩

/-- Every global minimizer `zStar` of `form.g` on `{z ∈ form.feasibleSet | fstLp z ∈ S}` with
`zStar ∈ form.feasibleSet` and `fstLp zStar ∈ S` lies in `form.exactSet f` and projects to a
minimizer of `f` on `S`. -/
theorem isMinOn_feasibleSet_inter_mem_exactSet {f : E → ℝ} (S : Set E)
    (hrep : form.Represents f) {zStar : WithLp 2 (E × F)} (hz : zStar ∈ form.feasibleSet)
    (hzS : fstLp zStar ∈ S)
    (hmin : IsMinOn form.g {z ∈ form.feasibleSet | fstLp z ∈ S} zStar) :
    zStar ∈ form.exactSet f ∧ IsMinOn f S (fstLp zStar) := by
  obtain ⟨yBar, hyBar, hfg, hfiber⟩ := hrep.2 (fstLp zStar)
  have hsnd : sndLp zStar ∈ form.fiberSet (fstLp zStar) := by
    simpa [mem_fiberSet_iff, pairLp_fstLp_sndLp] using hz
  have hle₁ : form.g zStar ≤ form.g (pairLp (fstLp zStar) yBar) :=
    hmin ⟨hyBar, by simpa [fstLp_pairLp] using hzS⟩
  have hle₂ : form.g (pairLp (fstLp zStar) yBar) ≤ form.g zStar := by
    simpa [pairLp_fstLp_sndLp] using hfiber (sndLp zStar) hsnd
  have hmem : zStar ∈ form.exactSet f := ⟨hz, (le_antisymm hle₁ hle₂).trans hfg.symm⟩
  have hmem' : pairLp (fstLp zStar) (sndLp zStar) ∈ form.exactSet f := by
    simpa [pairLp_fstLp_sndLp] using hmem
  have hmin' : IsMinOn form.g {z ∈ form.feasibleSet | fstLp z ∈ S}
      (pairLp (fstLp zStar) (sndLp zStar)) := by
    simpa [pairLp_fstLp_sndLp] using hmin
  exact ⟨hmem, (isMinOn_set_iff_isMinOn_feasibleSet_inter S hrep hmem').2 hmin'⟩

end ConstrainedEquivalence

end ConvertibleForm

/-! ### Block coordinate decomposition and subproblem augmented Lagrangians -/

section BlockDecomposition

private lemma sigma_cast_snd {α : Type*} {β : α → Type*} {a : α} {b : β a} {q : Σ x, β x}
    (h : q.1 = a) (hq : q = ⟨a, b⟩) : h ▸ q.2 = b := by
  subst hq; rfl

private lemma sigma_mk_cast_snd {α : Type*} {β : α → Type*} {a : α} (q : Σ x, β x)
    (h : q.1 = a) : (⟨a, h ▸ q.2⟩ : Σ x, β x) = q := by
  cases q with | mk k l => cases h; rfl

variable {p n m : ℕ} {pLen qLen : Fin p → ℕ}
  (eX : (Σ k : Fin p, Fin (pLen k)) ≃ Fin n)
  (eY : (Σ k : Fin p, Fin (qLen k)) ≃ Fin m)

/-- Extract the `j`-th block `(x_j, y_j)` from a joint vector `z` under disjoint coordinate
partition equivalences `eX` and `eY`. -/
def blockExtract (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (j : Fin p) :
    WithLp 2 (EuclideanSpace ℝ (Fin (pLen j)) × EuclideanSpace ℝ (Fin (qLen j))) :=
  pairLp (WithLp.toLp 2 fun l ↦ (WithLp.ofLp (fstLp z)) (eX ⟨j, l⟩))
    (WithLp.toLp 2 fun l ↦ (WithLp.ofLp (sndLp z)) (eY ⟨j, l⟩))
theorem blockExtract_def :
    blockExtract eX eY = fun z j ↦
      pairLp (WithLp.toLp 2 fun l ↦ (WithLp.ofLp (fstLp z)) (eX ⟨j, l⟩))
        (WithLp.toLp 2 fun l ↦ (WithLp.ofLp (sndLp z)) (eY ⟨j, l⟩)) := rfl

/-- Replace the `j`-th block of `z` by `w` while keeping all other blocks fixed under disjoint
coordinate partition equivalences `eX` and `eY`. -/
def blockInsert (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (j : Fin p)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin (pLen j)) × EuclideanSpace ℝ (Fin (qLen j)))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  pairLp
    (WithLp.toLp 2 fun a ↦
      if h : (eX.symm a).1 = j then (WithLp.ofLp (fstLp w)) (h ▸ (eX.symm a).2)
      else (WithLp.ofLp (fstLp z)) a)
    (WithLp.toLp 2 fun b ↦
      if h : (eY.symm b).1 = j then (WithLp.ofLp (sndLp w)) (h ▸ (eY.symm b).2)
      else (WithLp.ofLp (sndLp z)) b)
theorem blockInsert_def :
    blockInsert eX eY = fun z j w ↦
      pairLp
        (WithLp.toLp 2 fun a ↦
          if h : (eX.symm a).1 = j then (WithLp.ofLp (fstLp w)) (h ▸ (eX.symm a).2)
          else (WithLp.ofLp (fstLp z)) a)
        (WithLp.toLp 2 fun b ↦
          if h : (eY.symm b).1 = j then (WithLp.ofLp (sndLp w)) (h ▸ (eY.symm b).2)
          else (WithLp.ofLp (sndLp z)) b) := rfl

/-- Extracting the `j`-th block after inserting `w` at block `j` recovers `w`. -/
@[simp, grind =] theorem blockExtract_blockInsert
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (j : Fin p)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin (pLen j)) × EuclideanSpace ℝ (Fin (qLen j)))) :
    blockExtract eX eY (blockInsert eX eY z j w) j = w := by
  conv_rhs => rw [← pairLp_fstLp_sndLp w]
  rw [blockExtract, blockInsert, fstLp_pairLp, sndLp_pairLp, pairLp_inj]
  refine ⟨?_, ?_⟩ <;> ext l <;> dsimp only [WithLp.ofLp_toLp]
  · split_ifs with h
    · exact congrArg (WithLp.ofLp (fstLp w)) (sigma_cast_snd h (eX.symm_apply_apply ⟨j, l⟩))
    · exact (h (by simp)).elim
  · split_ifs with h
    · exact congrArg (WithLp.ofLp (sndLp w)) (sigma_cast_snd h (eY.symm_apply_apply ⟨j, l⟩))
    · exact (h (by simp)).elim

/-- Reinserting the extracted `j`-th block of `z` leaves `z` unchanged. -/
@[simp, grind =] theorem blockInsert_blockExtract
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (j : Fin p) :
    blockInsert eX eY z j (blockExtract eX eY z j) = z := by
  conv_rhs => rw [← pairLp_fstLp_sndLp z]
  rw [blockInsert, blockExtract, fstLp_pairLp, sndLp_pairLp, pairLp_inj]
  refine ⟨?_, ?_⟩ <;> ext a <;> dsimp only [WithLp.ofLp_toLp]
  · split_ifs with h
    · rw [sigma_mk_cast_snd (eX.symm a) h, eX.apply_symm_apply]
    · rfl
  · split_ifs with h
    · rw [sigma_mk_cast_snd (eY.symm a) h, eY.apply_symm_apply]
    · rfl

/-- Inserting at block `j` leaves every other block `k ≠ j` unchanged. -/
theorem blockExtract_blockInsert_ne
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) {j k : Fin p}
    (hkj : k ≠ j)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin (pLen j)) × EuclideanSpace ℝ (Fin (qLen j)))) :
    blockExtract eX eY (blockInsert eX eY z j w) k = blockExtract eX eY z k := by
  rw [blockExtract, blockExtract, blockInsert, fstLp_pairLp, sndLp_pairLp, pairLp_inj]
  refine ⟨?_, ?_⟩ <;> ext l <;> simp [hkj]

namespace ConvertibleForm

variable {s r sJ rJ : ℕ}
  (form : ConvertibleForm (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) s r)
  (gIdx : Fin sJ → Fin s) (hIdx : Fin rJ → Fin r)

/-- Block subproblem augmented Lagrangian for the `j`-th coordinate block with constraint
reindexing maps `gIdx`, `hIdx`, equality multipliers `α`, inequality multipliers `β`, and
quadratic penalty parameter `σ` (entering with factor `σ / 2`). -/
noncomputable def blockAugLagrangian
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (j : Fin p)
    (α : Fin rJ → ℝ) (β : Fin sJ → ℝ) (σ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin (pLen j)) × EuclideanSpace ℝ (Fin (qLen j)))) : ℝ :=
  let z' := blockInsert eX eY z j w
  form.g z' + (∑ l : Fin rJ, α l * form.hEq (hIdx l) z') +
    (∑ i : Fin sJ, β i * form.gIneq (gIdx i) z') +
    (σ / 2) * (∑ l : Fin rJ, (form.hEq (hIdx l) z') ^ 2) +
    (σ / 2) * (∑ i : Fin sJ, (max (form.gIneq (gIdx i) z') 0) ^ 2)
theorem blockAugLagrangian_def :
    form.blockAugLagrangian eX eY gIdx hIdx = fun z j α β σ w ↦
      let z' := blockInsert eX eY z j w
      form.g z' + (∑ l : Fin rJ, α l * form.hEq (hIdx l) z') +
        (∑ i : Fin sJ, β i * form.gIneq (gIdx i) z') +
        (σ / 2) * (∑ l : Fin rJ, (form.hEq (hIdx l) z') ^ 2) +
        (σ / 2) * (∑ i : Fin sJ, (max (form.gIneq (gIdx i) z') 0) ^ 2) := rfl
@[simp, grind =] theorem blockAugLagrangian_apply
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (j : Fin p)
    (α : Fin rJ → ℝ) (β : Fin sJ → ℝ) (σ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin (pLen j)) × EuclideanSpace ℝ (Fin (qLen j)))) :
    form.blockAugLagrangian eX eY gIdx hIdx z j α β σ w =
      form.g (blockInsert eX eY z j w) +
        (∑ l : Fin rJ, α l * form.hEq (hIdx l) (blockInsert eX eY z j w)) +
        (∑ i : Fin sJ, β i * form.gIneq (gIdx i) (blockInsert eX eY z j w)) +
        (σ / 2) * (∑ l : Fin rJ, (form.hEq (hIdx l) (blockInsert eX eY z j w)) ^ 2) +
        (σ / 2) * (∑ i : Fin sJ, (max (form.gIneq (gIdx i) (blockInsert eX eY z j w)) 0) ^ 2) :=
  rfl

variable {form gIdx hIdx}

/-- When `gIdx` and `hIdx` bijectively reindex the full constraint sets and `β = u ∘ gIdx`,
`α = v ∘ hIdx`, the block augmented Lagrangian agrees pointwise with the full augmented Lagrangian
with penalty parameter `σ / 2` evaluated at `blockInsert eX eY z j w`. -/
theorem blockAugLagrangian_eq_augLagrangian
    (hg : Function.Bijective gIdx) (hh : Function.Bijective hIdx)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (j : Fin p)
    {u : Fin s → ℝ} {v : Fin r → ℝ} {α : Fin rJ → ℝ} {β : Fin sJ → ℝ}
    (hβ : ∀ i, β i = u (gIdx i)) (hα : ∀ l, α l = v (hIdx l)) (σ : ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin (pLen j)) × EuclideanSpace ℝ (Fin (qLen j)))) :
    form.blockAugLagrangian eX eY gIdx hIdx z j α β σ w =
      form.augLagrangian (blockInsert eX eY z j w) u v (σ / 2) := by
  let eG : Fin sJ ≃ Fin s := Equiv.ofBijective gIdx hg
  let eH : Fin rJ ≃ Fin r := Equiv.ofBijective hIdx hh
  let z' := blockInsert eX eY z j w
  have hs1 : ∑ l : Fin rJ, α l * form.hEq (hIdx l) z' = ∑ k : Fin r, v k * form.hEq k z' := by
    simp_rw [hα]; exact Equiv.sum_comp eH (fun k ↦ v k * form.hEq k z')
  have hs2 : ∑ i : Fin sJ, β i * form.gIneq (gIdx i) z' = ∑ k : Fin s, u k * form.gIneq k z' := by
    simp_rw [hβ]; exact Equiv.sum_comp eG (fun k ↦ u k * form.gIneq k z')
  have hs3 : ∑ l : Fin rJ, (form.hEq (hIdx l) z') ^ 2 = ∑ k : Fin r, (form.hEq k z') ^ 2 :=
    Equiv.sum_comp eH (fun k ↦ (form.hEq k z') ^ 2)
  have hs4 : ∑ i : Fin sJ, (max (form.gIneq (gIdx i) z') 0) ^ 2 =
      ∑ k : Fin s, (max (form.gIneq k z') 0) ^ 2 :=
    Equiv.sum_comp eG (fun k ↦ (max (form.gIneq k z') 0) ^ 2)
  rw [blockAugLagrangian_apply, augLagrangian_apply, lagrangian_apply]
  change form.g z' + (∑ l : Fin rJ, α l * form.hEq (hIdx l) z') +
      (∑ i : Fin sJ, β i * form.gIneq (gIdx i) z') +
      (σ / 2) * (∑ l : Fin rJ, (form.hEq (hIdx l) z') ^ 2) +
      (σ / 2) * (∑ i : Fin sJ, (max (form.gIneq (gIdx i) z') 0) ^ 2) =
    form.g z' + (∑ k : Fin s, u k * form.gIneq k z') + (∑ k : Fin r, v k * form.hEq k z') +
      (σ / 2) * (∑ k : Fin s, (max (form.gIneq k z') 0) ^ 2) +
      (σ / 2) * (∑ k : Fin r, (form.hEq k z') ^ 2)
  rw [hs1, hs2, hs3, hs4]; ring

/-- Block optimality induced by full optimality: if `z` minimizes the full `σ / 2`-penalty
augmented Lagrangian and `gIdx`, `hIdx` bijectively reindex the constraint set with matching
multipliers `β = u ∘ gIdx`, `α = v ∘ hIdx`, then `blockExtract eX eY z j` minimizes the `j`-th
block augmented Lagrangian over all `w`. -/
theorem isMinOn_blockAugLagrangian_of_isMinOn_full
    (hg : Function.Bijective gIdx) (hh : Function.Bijective hIdx)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} (j : Fin p)
    {u : Fin s → ℝ} {v : Fin r → ℝ} {α : Fin rJ → ℝ} {β : Fin sJ → ℝ}
    (hβ : ∀ i, β i = u (gIdx i)) (hα : ∀ l, α l = v (hIdx l)) {σ : ℝ}
    (hmin : IsMinOn (fun z' ↦ form.augLagrangian z' u v (σ / 2)) Set.univ z) :
    IsMinOn (form.blockAugLagrangian eX eY gIdx hIdx z j α β σ) Set.univ
      (blockExtract eX eY z j) := by
  intro w _
  change form.blockAugLagrangian eX eY gIdx hIdx z j α β σ (blockExtract eX eY z j) ≤
    form.blockAugLagrangian eX eY gIdx hIdx z j α β σ w
  rw [form.blockAugLagrangian_eq_augLagrangian eX eY hg hh z j hβ hα σ (blockExtract eX eY z j),
    form.blockAugLagrangian_eq_augLagrangian eX eY hg hh z j hβ hα σ w,
    blockInsert_blockExtract]
  exact hmin (mem_univ (blockInsert eX eY z j w))

end ConvertibleForm

end BlockDecomposition

/-! ### Counterexample to equation `\eqref{eq:d32}` in Theorem 9(ii) -/

section Theorem9Counterexample

/-- Form on `ℝ¹ × ℝ¹` (`s = 1`, `r = 0`) with `g(x, y) = x₀² - y₀ + y₀²` and `g₁(x, y) = y₀`,
witnessing that equation `\eqref{eq:d32}` (`αᵢ ∇ gᵢ(z*) = 0`) in Theorem 9(ii) fails when an
active inequality constraint has nonzero gradient at the limit point. -/
noncomputable def thm9CounterexampleForm :
    ConvertibleForm (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) 1 0 where
  g z := fstLp z 0 ^ 2 - sndLp z 0 + sndLp z 0 ^ 2
  gIneq _ z := sndLp z 0
  hEq j := Fin.elim0 j

/-- Counterexample showing that all hypotheses of Theorem 9(ii) can hold for a convergent ALPF
sequence `z k → z*` while `α₀ • gradient (gIneq 0) z* ≠ 0` (disproving `\eqref{eq:d32}` in favor
of complementary slackness `α₀ * gIneq 0 z* = 0`). -/
theorem theorem9_ii_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 2
    let z : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := fun _ ↦ 0
    let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let v : ℕ → Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let ρ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
    let zStar : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := 0
    thm9CounterexampleForm.Represents f ∧
      thm9CounterexampleForm.IsDifferentiable ∧
      thm9CounterexampleForm.HasBoundedLevelSets ∧
      thm9CounterexampleForm.IsALPFSequence z u v ρ 2 ∧
      BddAbove (Set.range fun k ↦ thm9CounterexampleForm.penaltyFun (z k) (ρ k)) ∧
      Tendsto z atTop (𝓝 zStar) ∧
      ∀ (η : ℝ) (α : Fin 1 → ℝ) (β : Fin 0 → ℝ),
        0 ≤ η → (∀ i, 0 ≤ α i) → η + (∑ i, α i) + (∑ j, |β j|) = 1 →
        η • gradient thm9CounterexampleForm.g zStar +
          (∑ i, α i • gradient (thm9CounterexampleForm.gIneq i) zStar) +
          (∑ j, β j • gradient (thm9CounterexampleForm.hEq j) zStar) = 0 →
        α 0 • gradient (thm9CounterexampleForm.gIneq 0) zStar ≠ 0 := by
  dsimp only
  let x0 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 ∘L fstLpCLM
  let y0 : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 ∘L sndLpCLM
  have hconv_g : ConvexOn ℝ Set.univ thm9CounterexampleForm.g := by
    have h1 : ConvexOn ℝ Set.univ (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1)) ↦ (x0 w) ^ 2) :=
      (Even.convexOn_pow (𝕜 := ℝ) even_two).comp_linearMap x0.toLinearMap
    have h2 : ConvexOn ℝ Set.univ (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1)) ↦ (y0 w) ^ 2) :=
      (Even.convexOn_pow (𝕜 := ℝ) even_two).comp_linearMap y0.toLinearMap
    exact ((h1.add ((-y0.toLinearMap).convexOn convex_univ)).add h2).congr fun w _ ↦ by
      simp [thm9CounterexampleForm, x0, y0, sub_eq_add_neg]
  have hconv_g1 : ConvexOn ℝ Set.univ (thm9CounterexampleForm.gIneq 0) :=
    y0.toLinearMap.convexOn convex_univ
  have hrep : thm9CounterexampleForm.Represents (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 ^ 2) := by
    rw [ConvertibleForm.represents_iff]
    refine ⟨⟨hconv_g, fun _ ↦ hconv_g1, fun j ↦ Fin.elim0 j⟩, fun x ↦ ?_⟩
    refine ⟨0, ?_, by simp [thm9CounterexampleForm], fun y hy ↦ ?_⟩
    · rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff]
      exact ⟨fun _ ↦ by simp [thm9CounterexampleForm], fun j ↦ Fin.elim0 j⟩
    · rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff] at hy
      have hy0 : y 0 ≤ 0 := by simpa [thm9CounterexampleForm] using hy.1 0
      change x 0 ^ 2 - (0 : EuclideanSpace ℝ (Fin 1)) 0 + (0 : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 ≤
        x 0 ^ 2 - y 0 + y 0 ^ 2
      simp only [PiLp.zero_apply]
      nlinarith
  have hdiff : thm9CounterexampleForm.IsDifferentiable := by
    rw [ConvertibleForm.isDifferentiable_iff]
    refine ⟨⟨hconv_g, fun _ ↦ hconv_g1, fun j ↦ Fin.elim0 j⟩, Nat.zero_lt_one, ?_,
      fun _ ↦ y0.differentiable, fun j ↦ Fin.elim0 j⟩
    exact ((x0.differentiable.pow 2).sub y0.differentiable).add (y0.differentiable.pow 2)
  have hbddLvl : thm9CounterexampleForm.HasBoundedLevelSets := by
    intro π hπ
    rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 _)]
    refine ⟨2 * Real.sqrt (π + 1) + 1, fun w hw ↦ ?_⟩
    rw [ConvertibleForm.mem_levelSet_iff] at hw
    change fstLp w 0 ^ 2 - sndLp w 0 + sndLp w 0 ^ 2 ≤ π at hw
    have hsq : fstLp w 0 ^ 2 + (sndLp w 0 - 1 / 2) ^ 2 ≤ π + 1 := by linarith
    have hx_le : |fstLp w 0| ≤ Real.sqrt (π + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hy_le : |sndLp w 0| ≤ Real.sqrt (π + 1) + 1 := by
      have hy1 : |sndLp w 0 - 1 / 2| ≤ Real.sqrt (π + 1) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have habs := abs_add_le (sndLp w 0 - 1 / 2) (1 / 2)
      norm_num at habs; linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnx : ‖fstLp w‖ ≤ Real.sqrt (π + 1) := by
      rw [EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs, sq_abs,
        Finset.sum_singleton, Real.sqrt_sq_eq_abs]
      exact hx_le
    have hny : ‖sndLp w‖ ≤ Real.sqrt (π + 1) + 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs, sq_abs,
        Finset.sum_singleton, Real.sqrt_sq_eq_abs]
      exact hy_le
    have hnw : ‖w‖ ≤ ‖fstLp w‖ + ‖sndLp w‖ := by
      have hsqw : ‖w‖ ^ 2 ≤ (‖fstLp w‖ + ‖sndLp w‖) ^ 2 := by
        calc ‖w‖ ^ 2 = ‖pairLp (fstLp w) (sndLp w)‖ ^ 2 := by rw [pairLp_fstLp_sndLp]
          _ = ‖fstLp w‖ ^ 2 + ‖sndLp w‖ ^ 2 := norm_pairLp_sq _ _
          _ ≤ (‖fstLp w‖ + ‖sndLp w‖) ^ 2 := by
            nlinarith [norm_nonneg (fstLp w), norm_nonneg (sndLp w)]
      nlinarith [norm_nonneg w, norm_nonneg (fstLp w), norm_nonneg (sndLp w)]
    linarith
  have hgradA : ∀ k : ℕ, gradient (fun w ↦ thm9CounterexampleForm.augLagrangian w
      (fun _ ↦ 1) Fin.elim0 ((2 : ℝ) ^ k)) 0 = 0 := fun k ↦ by
    have hmin : IsMinOn (fun w ↦ thm9CounterexampleForm.augLagrangian w
        (fun _ ↦ 1) Fin.elim0 ((2 : ℝ) ^ k)) Set.univ 0 := by
      intro w _
      simp only [ConvertibleForm.augLagrangian_apply, ConvertibleForm.lagrangian_apply,
        Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, one_mul, mul_zero, thm9CounterexampleForm,
        fstLp, sndLp, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, max_self]
      norm_num
      have h1 : 0 ≤ w.fst 0 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ w.snd 0 ^ 2 := sq_nonneg _
      have hpen : 0 ≤ (2 : ℝ) ^ k * max (w.snd 0) 0 ^ 2 :=
        mul_nonneg (pow_nonneg (by norm_num) k) (sq_nonneg _)
      linarith
    have hloc : IsLocalMin (fun w ↦ thm9CounterexampleForm.augLagrangian w
        (fun _ ↦ 1) Fin.elim0 ((2 : ℝ) ^ k)) 0 := hmin.isLocalMin Filter.univ_mem
    rw [gradient, hloc.fderiv_eq_zero, map_zero]
  have halpf : thm9CounterexampleForm.IsALPFSequence (fun _ ↦ 0) (fun _ _ ↦ 1)
      (fun _ ↦ Fin.elim0) (fun k ↦ (2 : ℝ) ^ k) 2 :=
    ⟨by norm_num, by norm_num, fun _ ↦ zero_le_one, hgradA,
      fun _ ↦ funext fun _ ↦ by simp [ConvertibleForm.alpfNextU_apply, thm9CounterexampleForm],
      fun _ ↦ funext fun j ↦ Fin.elim0 j, fun _ ↦ by ring⟩
  have hbddH : BddAbove (Set.range fun k ↦
      thm9CounterexampleForm.penaltyFun (0 : WithLp 2 _) ((2 : ℝ) ^ k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; simp [ConvertibleForm.penaltyFun_apply, thm9CounterexampleForm]⟩
  refine ⟨hrep, hdiff, hbddLvl, halpf, hbddH, tendsto_const_nhds,
    fun η α β _ _ hnorm hstat hzero ↦ ?_⟩
  let dir : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    pairLp 0 (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
  have hsmul : HasDerivAt (fun t : ℝ ↦ t • dir) dir 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const dir
  have hdg : HasGradientAt thm9CounterexampleForm.g (gradient thm9CounterexampleForm.g 0) 0 :=
    (((thm9CounterexampleForm.isDifferentiable_iff).1 hdiff).2.2.1 0).hasGradientAt
  have hdg1 : HasGradientAt (thm9CounterexampleForm.gIneq 0)
      (gradient (thm9CounterexampleForm.gIneq 0) 0) 0 :=
    (((thm9CounterexampleForm.isDifferentiable_iff).1 hdiff).2.2.2.1 0 0).hasGradientAt
  have hline_g : HasDerivAt (fun t : ℝ ↦ thm9CounterexampleForm.g (t • dir))
      ⟪gradient thm9CounterexampleForm.g 0, dir⟫ 0 := by
    have hdg0 : HasFDerivAt thm9CounterexampleForm.g
        (InnerProductSpace.toDual ℝ _ (gradient thm9CounterexampleForm.g 0))
        ((0 : ℝ) • dir) := by
      simpa only [zero_smul] using hdg.hasFDerivAt
    have hcomp := hdg0.comp_hasDerivAt (0 : ℝ) hsmul
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hline_g' : HasDerivAt (fun t : ℝ ↦ thm9CounterexampleForm.g (t • dir)) (-1) 0 := by
    have heq : (fun t : ℝ ↦ thm9CounterexampleForm.g (t • dir)) = fun t : ℝ ↦ -t + t ^ 2 := by
      ext t; simp [thm9CounterexampleForm, dir, pairLp, fstLp, sndLp]
    rw [heq]
    exact ((hasDerivAt_id (0 : ℝ)).neg.add ((hasDerivAt_id (0 : ℝ)).pow 2)).congr_deriv
      (by norm_num)
  have hinner_g : ⟪gradient thm9CounterexampleForm.g 0, dir⟫ = -1 :=
    hline_g.unique hline_g'
  have hline_g1 : HasDerivAt (fun t : ℝ ↦ thm9CounterexampleForm.gIneq 0 (t • dir))
      ⟪gradient (thm9CounterexampleForm.gIneq 0) 0, dir⟫ 0 := by
    have hdg10 : HasFDerivAt (thm9CounterexampleForm.gIneq 0)
        (InnerProductSpace.toDual ℝ _ (gradient (thm9CounterexampleForm.gIneq 0) 0))
        ((0 : ℝ) • dir) := by
      simpa only [zero_smul] using hdg1.hasFDerivAt
    have hcomp := hdg10.comp_hasDerivAt (0 : ℝ) hsmul
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hline_g1' : HasDerivAt (fun t : ℝ ↦ thm9CounterexampleForm.gIneq 0 (t • dir)) 1 0 := by
    have heq : (fun t : ℝ ↦ thm9CounterexampleForm.gIneq 0 (t • dir)) = fun t : ℝ ↦ t := by
      ext t; simp [thm9CounterexampleForm, dir, pairLp, sndLp]
    rw [heq]; exact hasDerivAt_id (0 : ℝ)
  have hinner_g1 : ⟪gradient (thm9CounterexampleForm.gIneq 0) 0, dir⟫ = 1 :=
    hline_g1.unique hline_g1'
  have hdot := congrArg (fun w ↦ ⟪w, dir⟫) hstat
  simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, hinner_g, hinner_g1, inner_zero_left] at hdot
  simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero] at hnorm
  have hdot0 : ⟪α 0 • gradient (thm9CounterexampleForm.gIneq 0) 0, dir⟫ = 0 := by
    rw [hzero, inner_zero_left]
  rw [inner_smul_left, RCLike.conj_to_real, hinner_g1, mul_one] at hdot0
  linarith

end Theorem9Counterexample

end Papers.arxiv_2201_04264
