module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Tan, Dimos V. Dimarogonas,
   "Compatibility checking of multiple control barrier functions for input constrained systems",
   arXiv:2209.02284 (v1), https://arxiv.org/abs/2209.02284. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02284.Prelims
public import Papers.arxiv_2209_02284.GridSampling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Discussions: Boundary-Shell Relaxation, Time-Varying Systems, and $\ell_2$ Sampling

This module formalizes Sections IV.A, IV.B, and IV.C of Xiao Tan and Dimos V. Dimarogonas,
"Compatibility checking of multiple control barrier functions for input constrained systems"
(`arXiv:2209.02284v1`), under standard Lean axioms.

## Main declarations

1. **Boundary-shell relaxation (Section IV.A)**:
   `innerSafeSet`, `boundaryShell`, `frontier_safeSet_subset_boundaryShell`,
   `mem_safeSet_of_boundary_shell_cbf_Icc`, `isForwardInvariantOn_safeSet_of_boundary_shell`,
   `mem_safeSet_of_open_nhd_frontier_cbf_Icc`,
   `mem_safeSet_of_open_nhd_closure_boundaryShell_cbf_Icc`,
   `isForwardInvariantOn_safeSet_of_open_nhd_closure_boundaryShell`, and
   `exists_linear_extendedClassK_dominating_on_innerSafeSet`.
2. **Time-varying dynamics and safety set (Section IV.B)**:
   `augState`, `augStateEquiv`, `augDrift`, `augInputMat`, `augBarrier`, `timeRestrictedSafeSet`,
   `hasFDerivAt_augBarrier`, `isCompact_timeRestrictedSafeSet`, and `timeVarying_cbf_invariance`.
3. **Norm equivalences, row-wise Lipschitz bounds, and $\ell_2$-sphere sampling (Section IV.C)**:
   `norm_inf_le_sum_abs`, `sum_abs_le_card_mul_norm_inf`, `norm_inf_le_norm_l2`,
   `norm_l2_le_sqrt_card_mul_norm_inf`, `linfty_row_sum_sub_le_iff`,
   `norm_mulVec_sub_le_of_row_sum`, `sum_abs_mulVec_le_of_col_sum`, `nSphere`,
   `probe_and_expand_ell2`, and `probe_and_expand_ell2_of_zero`.

## Source correspondence

- `main.tex` Section IV.A (lines 507--515): `innerSafeSet`, `boundaryShell`,
  `frontier_safeSet_subset_boundaryShell`, `isForwardInvariantOn_safeSet_of_boundary_shell`,
  `exists_linear_extendedClassK_dominating_on_innerSafeSet`.
- `main.tex` Section IV.B (lines 517--524): `augState`, `augDrift`, `augInputMat`, `augBarrier`,
  `timeRestrictedSafeSet`, `hasFDerivAt_augBarrier`, `isCompact_timeRestrictedSafeSet`,
  `timeVarying_cbf_invariance`.
- `main.tex` Section IV.C (lines 528--531) and norm inequality in Section V (line 619):
  norm equivalences, `linfty_row_sum_sub_le_iff`, `norm_mulVec_sub_le_of_row_sum`, `nSphere`,
  `probe_and_expand_ell2`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2209_02284

/-! ## 1. Boundary-Shell Relaxation (Section IV.A) -/

section BoundaryShell

/-- Inner safe set $\mathcal{C}_a = \{x \in \mathbb{R}^n : h_i(x) \ge a,\ \forall i\}$. -/
def innerSafeSet {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) (a : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, a ≤ h i x}

/-- Defining equality for `innerSafeSet`. -/
theorem innerSafeSet_def {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) (a : ℝ) :
    innerSafeSet h a = {x | ∀ i, a ≤ h i x} :=
  rfl

/-- Membership characterization for `innerSafeSet`. -/
@[simp, grind =]
theorem mem_innerSafeSet_iff {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} {a : ℝ}
    {x : Fin n → ℝ} :
    x ∈ innerSafeSet h a ↔ ∀ i, a ≤ h i x :=
  Iff.rfl

/-- For `0 ≤ a`, `innerSafeSet h a` is contained in `safeSet h`. -/
theorem innerSafeSet_subset_safeSet {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} {a : ℝ}
    (ha : 0 ≤ a) :
    innerSafeSet h a ⊆ safeSet h :=
  fun _ hx i ↦ ha.trans (hx i)

/-- If every barrier function `h i` is continuous, then `innerSafeSet h a` is closed. -/
theorem isClosed_innerSafeSet {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} (a : ℝ)
    (hh : ∀ i, Continuous (h i)) :
    IsClosed (innerSafeSet h a) := by
  have heq : innerSafeSet h a = ⋂ i, (h i) ⁻¹' Ici a := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (hh i)

/-- If `safeSet h` is compact, `0 ≤ a`, and every `h i` is continuous, then `innerSafeSet h a` is
compact. -/
theorem isCompact_innerSafeSet {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} {a : ℝ}
    (hC : IsCompact (safeSet h)) (ha : 0 ≤ a) (hh : ∀ i, Continuous (h i)) :
    IsCompact (innerSafeSet h a) :=
  hC.of_isClosed_subset (isClosed_innerSafeSet a hh) (innerSafeSet_subset_safeSet ha)

/-- For `0 < a` and continuous `h i`, `innerSafeSet h a` lies in the interior of `safeSet h`. -/
theorem innerSafeSet_subset_interior_safeSet {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} {a : ℝ}
    (ha : 0 < a) (hh : ∀ i, Continuous (h i)) :
    innerSafeSet h a ⊆ interior (safeSet h) := by
  let U : Set (Fin n → ℝ) := ⋂ i, (h i) ⁻¹' Ioi 0
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (hh i)
  have hsub : innerSafeSet h a ⊆ U := fun x hx ↦
    mem_iInter.mpr fun i ↦ ha.trans_le (hx i)
  have hU_sub : U ⊆ safeSet h := fun x hx i ↦ (mem_iInter.mp hx i).le
  exact hsub.trans (interior_maximal hU_sub hU_open)

/-- Boundary shell $\mathcal{C} \setminus \mathcal{C}_a$ around the boundary of `safeSet h`. -/
def boundaryShell {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) (a : ℝ) : Set (Fin n → ℝ) :=
  safeSet h \ innerSafeSet h a

/-- Defining equality for `boundaryShell`. -/
theorem boundaryShell_def {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) (a : ℝ) :
    boundaryShell h a = safeSet h \ innerSafeSet h a :=
  rfl

/-- Membership characterization for `boundaryShell`. -/
@[simp, grind =]
theorem mem_boundaryShell_iff {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} {a : ℝ}
    {x : Fin n → ℝ} :
    x ∈ boundaryShell h a ↔ (∀ i, 0 ≤ h i x) ∧ ∃ i, h i x < a := by
  simp only [boundaryShell_def, Set.mem_sdiff, mem_safeSet_iff, mem_innerSafeSet_iff, not_forall,
    not_le]

/-- `boundaryShell h a` is a subset of `safeSet h`. -/
theorem boundaryShell_subset_safeSet {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) (a : ℝ) :
    boundaryShell h a ⊆ safeSet h :=
  Set.sdiff_subset

/-- If `safeSet h` is compact, then `closure (boundaryShell h a)` is compact. -/
theorem isCompact_closure_boundaryShell {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} (a : ℝ)
    (hC : IsCompact (safeSet h)) :
    IsCompact (closure (boundaryShell h a)) :=
  hC.of_isClosed_subset isClosed_closure
    (hC.isClosed.closure_subset_iff.mpr (boundaryShell_subset_safeSet h a))

/-- If `0 < a` and every `h i` is continuous, the topological frontier of `safeSet h` is
contained in `boundaryShell h a`. -/
theorem frontier_safeSet_subset_boundaryShell {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} {a : ℝ}
    (ha : 0 < a) (hh : ∀ i, Continuous (h i)) :
    frontier (safeSet h) ⊆ boundaryShell h a := by
  intro x hx
  have hcl : closure (safeSet h) = safeSet h := (isClosed_safeSet hh).closure_eq
  rw [frontier, hcl] at hx
  exact ⟨hx.1, fun hmem ↦ hx.2 (innerSafeSet_subset_interior_safeSet ha hh hmem)⟩

/-- If `0 < a` and every `h i` is continuous, the topological frontier of `safeSet h` is
contained in `closure (boundaryShell h a)`. -/
theorem frontier_safeSet_subset_closure_boundaryShell {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {a : ℝ} (ha : 0 < a) (hh : ∀ i, Continuous (h i)) :
    frontier (safeSet h) ⊆ closure (boundaryShell h a) :=
  (frontier_safeSet_subset_boundaryShell ha hh).trans subset_closure

private lemma nonneg_of_hasDerivWithinAt_ge_neg_classK_of_lt {φ φ' α : ℝ → ℝ} {T a : ℝ}
    (ha : 0 < a) (hφ_cont : ContinuousOn φ (Icc 0 T)) (hφ0 : 0 ≤ φ 0)
    (hα : IsExtendedClassK α)
    (hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt φ (φ' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico 0 T, φ s < a → -α (φ s) ≤ φ' s) :
    ∀ t ∈ Icc 0 T, 0 ≤ φ t := by
  intro t ht
  by_contra hneg
  rw [not_le] at hneg
  let A : Set ℝ := {s ∈ Icc 0 t | 0 ≤ φ s}
  have htT : t ≤ T := ht.2
  have hφt_cont : ContinuousOn φ (Icc 0 t) := hφ_cont.mono (Icc_subset_Icc_right htT)
  have hA_closed : IsClosed A :=
    hφt_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, hφ0⟩
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_mem : t₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by linarith [h ▸ ht₀_mem.2]
  have hneg_after : ∀ s ∈ Ioc t₀ t, φ s < 0 := fun s hs ↦ by_contra fun hnot ↦
    not_lt_of_ge (le_csSup hA_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩) hs.1
  have hφt₀_le : φ t₀ ≤ 0 := by
    have hne : (𝓝[Ioo t₀ t] t₀).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ht₀_lt]
      infer_instance
    exact le_of_tendsto
      ((hφt_cont t₀ ht₀_mem.1).mono
        (show Ioo t₀ t ⊆ Icc 0 t from fun s hs ↦ ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩))
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg_after s ⟨hs.1, hs.2.le⟩).le)
  have hφt₀ : φ t₀ = 0 := le_antisymm hφt₀_le ht₀_mem.2
  have hderiv_ge : ∀ s ∈ Ico t₀ t, 0 ≤ φ' s := fun s hs ↦ by
    have hs_ico : s ∈ Ico 0 T := ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans_le htT⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · have hlt_a : φ t₀ < a := hφt₀ ▸ ha
      simpa only [hφt₀, hα.map_zero, neg_zero] using hineq t₀ hs_ico hlt_a
    · have hφs_neg : φ s < 0 := hneg_after s ⟨hgt, hs.2.le⟩
      have hlt_a : φ s < a := hφs_neg.trans ha
      exact ((neg_pos.mpr (hα.neg_lt_zero hφs_neg)).le).trans (hineq s hs_ico hlt_a)
  have hle : (0 : ℝ) ≤ φ t :=
    image_le_of_deriv_right_le_deriv_boundary (f := fun _ ↦ (0 : ℝ)) (f' := fun _ ↦ (0 : ℝ))
      continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
      (by linarith [ht₀_mem.2])
      (hφt_cont.mono fun _ hs ↦ ⟨ht₀_mem.1.1.trans hs.1, hs.2⟩)
      (fun s hs ↦ hderiv s ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans_le htT⟩)
      hderiv_ge ⟨ht₀_lt.le, le_rfl⟩
  linarith

/-- **Boundary-shell safe-set invariance on `[0, T]`**: if `0 < a` and the CBF admissibility
condition `u z ∈ cbfAdmissibleSet f g h α U z` holds at every `z ∈ D` where some barrier satisfies
`h i z < a`, then every local forward ODE solution on `[0, T]` in `D` starting in `safeSet h`
remains in `safeSet h`. -/
theorem mem_safeSet_of_boundary_shell_cbf_Icc {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {T a : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ODE.IsLocalForwardODESol (fun z ↦ controlAffineRHS f g (u z) z) D x₀ T x)
    (hx₀ : x₀ ∈ safeSet h) (ha : 0 < a)
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D, (∃ i, h i z < a) → u z ∈ cbfAdmissibleSet f g h α U z) :
    ∀ t ∈ Icc 0 T, x t ∈ safeSet h := fun t ht i ↦ by
  have hcont : ContinuousOn (fun s ↦ h i (x s)) (Icc 0 T) := fun s hs ↦
    (hh_diff (x s) (hx.mem_domain hs) i).continuousAt.comp_continuousWithinAt
      (hx.continuousOn s hs)
  have hderiv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun τ ↦ h i (x τ))
        (fderiv ℝ (h i) (x s) (controlAffineRHS f g (u (x s)) (x s))) (Ici s) s :=
    fun s hs ↦ (hh_diff (x s) (hx.mem_domain (Ico_subset_Icc_self hs)) i).hasFDerivAt
      |>.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs)
  have hineq : ∀ s ∈ Ico 0 T, h i (x s) < a →
      -α i (h i (x s)) ≤ fderiv ℝ (h i) (x s) (controlAffineRHS f g (u (x s)) (x s)) :=
    fun s hs hlt ↦ by
      rw [← lieDerivF_add_lieDerivG_dotProduct]
      have hu_mem := hu (x s) (hx.mem_domain (Ico_subset_Icc_self hs)) ⟨i, hlt⟩
      linarith [hu_mem.2 i]
  exact nonneg_of_hasDerivWithinAt_ge_neg_classK_of_lt ha hcont
    (hx.apply_zero ▸ hx₀ i) (hα i) hderiv hineq t ht

/-- **Boundary-shell forward invariance of `safeSet h` on `D`**: if `0 < a` and the CBF
admissibility condition holds at every `z ∈ D` with `∃ i, h i z < a`, then `safeSet h` is
forward invariant on `D`. -/
theorem isForwardInvariantOn_safeSet_of_boundary_shell {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)} {a : ℝ}
    (ha : 0 < a) (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D, (∃ i, h i z < a) → u z ∈ cbfAdmissibleSet f g h α U z) :
    ODE.IsForwardInvariantOn (fun z ↦ controlAffineRHS f g (u z) z) D (safeSet h) :=
  fun _ hx₀ _ hx t ht ↦
    mem_safeSet_of_boundary_shell_cbf_Icc (hx.restrict_Icc ht) hx₀ ha hh_diff hα hu t ⟨ht, le_rfl⟩

/-- **Frontier-neighborhood safe-set invariance on `[0, T]`**: if `safeSet h` is closed and the
CBF admissibility condition holds on `D ∩ W` for an open neighborhood `W ⊇ frontier (safeSet h)`,
then every local forward ODE solution on `[0, T]` in `D` starting in `safeSet h` remains in
`safeSet h`. -/
theorem mem_safeSet_of_open_nhd_frontier_cbf_Icc {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D W : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {T : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ODE.IsLocalForwardODESol (fun z ↦ controlAffineRHS f g (u z) z) D x₀ T x)
    (hx₀ : x₀ ∈ safeSet h)
    (hC_closed : IsClosed (safeSet h)) (hW_open : IsOpen W)
    (hW_front : frontier (safeSet h) ⊆ W)
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D ∩ W, u z ∈ cbfAdmissibleSet f g h α U z) :
    ∀ t ∈ Icc 0 T, x t ∈ safeSet h := by
  intro t ht
  by_contra hnot
  let B : Set ℝ := {s ∈ Icc 0 t | x s ∈ safeSet h}
  have hxt_cont : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono (Icc_subset_Icc_right ht.2)
  have hB_closed : IsClosed B := hxt_cont.preimage_isClosed_of_isClosed isClosed_Icc hC_closed
  have hB_ne : B.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, hx.apply_zero ▸ hx₀⟩
  have hB_bdd : BddAbove B := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup B
  have ht₀_mem : t₀ ∈ B := hB_closed.csSup_mem hB_ne hB_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ hnot (heq ▸ ht₀_mem.2)
  have hout_after : ∀ s ∈ Ioc t₀ t, x s ∉ safeSet h := fun s hs hmem ↦
    not_lt_of_ge (le_csSup hB_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hmem⟩) hs.1
  have hxt₀_cl_compl : x t₀ ∈ closure (safeSet h)ᶜ := by
    have hne : (𝓝[Ioo t₀ t] t₀).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ht₀_lt]
      infer_instance
    refine mem_closure_of_tendsto ((hxt_cont t₀ ht₀_mem.1).mono
      (fun s (hs : s ∈ Ioo t₀ t) ↦ ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩)) ?_
    exact eventually_nhdsWithin_of_forall fun s hs ↦ hout_after s ⟨hs.1, hs.2.le⟩
  have hxt₀_front : x t₀ ∈ frontier (safeSet h) := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure ht₀_mem.2, hxt₀_cl_compl⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((hxt_cont t₀ ht₀_mem.1) (hW_open.mem_nhds (hW_front hxt₀_front)))
  let t₁ : ℝ := min t (t₀ + δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt (by linarith)
  have ht₁_le_t : t₁ ≤ t := min_le_left _ _
  have hx_in_W : ∀ s ∈ Icc t₀ t₁, x s ∈ W := fun s hs ↦ by
    have hs_ball : s ∈ ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : s ≤ t₀ + δ / 2 := hs.2.trans (min_le_right _ _)
      linarith
    exact hδ_sub ⟨hs_ball, ht₀_mem.1.1.trans hs.1, hs.2.trans ht₁_le_t⟩
  have hnot_t₁ : x t₁ ∉ safeSet h := hout_after t₁ ⟨ht₀_lt_t₁, ht₁_le_t⟩
  simp only [mem_safeSet_iff, not_forall, not_le] at hnot_t₁
  obtain ⟨i, hi_neg⟩ := hnot_t₁
  let T' : ℝ := t₁ - t₀
  have hT'_pos : 0 < T' := sub_pos.mpr ht₀_lt_t₁
  let φ : ℝ → ℝ := fun τ ↦ h i (x (t₀ + τ))
  have hmaps : MapsTo (fun τ ↦ t₀ + τ) (Icc 0 T') (Icc 0 T) := fun τ hτ ↦
    ⟨by linarith [ht₀_mem.1.1, hτ.1], by linarith [hτ.2, ht₁_le_t, ht.2]⟩
  have hφ_cont : ContinuousOn φ (Icc 0 T') := fun τ hτ ↦
    ((hh_diff (x (t₀ + τ)) (hx.mem_domain (hmaps hτ)) i).continuousAt.comp_continuousWithinAt
      (hx.continuousOn (t₀ + τ) (hmaps hτ))).comp
        (continuous_const.add continuous_id).continuousWithinAt hmaps
  have hφ0 : 0 ≤ φ 0 := by
    simpa [φ] using ht₀_mem.2 i
  have hφ_deriv : ∀ s ∈ Ico 0 T',
      HasDerivWithinAt φ
        (fderiv ℝ (h i) (x (t₀ + s))
          (controlAffineRHS f g (u (x (t₀ + s))) (x (t₀ + s)))) (Ici s) s := by
    intro s hs
    have hs_maps : t₀ + s ∈ Ico 0 T :=
      ⟨by linarith [ht₀_mem.1.1, hs.1], by linarith [hs.2, ht₁_le_t, ht.2]⟩
    have hshift : MapsTo (fun τ ↦ t₀ + τ) (Ici s) (Ici (t₀ + s)) :=
      fun _ hτ ↦ add_le_add le_rfl hτ
    have hx_shift : HasDerivWithinAt (fun τ ↦ x (t₀ + τ))
        (controlAffineRHS f g (u (x (t₀ + s))) (x (t₀ + s))) (Ici s) s := by
      simpa only [one_smul, Function.comp_def] using
        (hx.hasDerivWithinAt_Ici hs_maps).scomp s
          (((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt) hshift
    exact (hh_diff (x (t₀ + s)) (hx.mem_domain (Ico_subset_Icc_self hs_maps)) i).hasFDerivAt
      |>.comp_hasDerivWithinAt s hx_shift
  have hineq : ∀ s ∈ Ico 0 T', φ s < (1 : ℝ) →
      -α i (φ s) ≤ fderiv ℝ (h i) (x (t₀ + s))
        (controlAffineRHS f g (u (x (t₀ + s))) (x (t₀ + s))) := by
    intro s hs _
    have hs_dom : x (t₀ + s) ∈ D := hx.mem_domain (hmaps (Ico_subset_Icc_self hs))
    have hs_W : x (t₀ + s) ∈ W := hx_in_W (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← lieDerivF_add_lieDerivG_dotProduct]
    linarith [(hu (x (t₀ + s)) ⟨hs_dom, hs_W⟩).2 i]
  have hnonneg := nonneg_of_hasDerivWithinAt_ge_neg_classK_of_lt zero_lt_one hφ_cont hφ0 (hα i)
    hφ_deriv hineq T' ⟨hT'_pos.le, le_rfl⟩
  have hφT' : φ T' = h i (x t₁) := by simp [φ, T']
  linarith

/-- **Open-neighborhood boundary-shell safe-set invariance on `[0, T]`**: if `0 < a`, every
`h i` is continuous, and the CBF admissibility condition holds on `D ∩ W` for an open
neighborhood `W ⊇ closure (boundaryShell h a)`, then every local forward ODE solution on `[0, T]`
in `D` starting in `safeSet h` remains in `safeSet h`. -/
theorem mem_safeSet_of_open_nhd_closure_boundaryShell_cbf_Icc {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D W : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {T a : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ODE.IsLocalForwardODESol (fun z ↦ controlAffineRHS f g (u z) z) D x₀ T x)
    (hx₀ : x₀ ∈ safeSet h) (ha : 0 < a)
    (hh_cont : ∀ i, Continuous (h i))
    (hW_open : IsOpen W) (hW_sub : closure (boundaryShell h a) ⊆ W)
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D ∩ W, u z ∈ cbfAdmissibleSet f g h α U z) :
    ∀ t ∈ Icc 0 T, x t ∈ safeSet h :=
  mem_safeSet_of_open_nhd_frontier_cbf_Icc hx hx₀ (isClosed_safeSet hh_cont) hW_open
    ((frontier_safeSet_subset_closure_boundaryShell ha hh_cont).trans hW_sub) hh_diff hα hu

/-- **Open-neighborhood boundary-shell forward invariance of `safeSet h` on `D`**: if `0 < a`,
every `h i` is continuous, and the CBF admissibility condition holds on `D ∩ W` for an open
neighborhood `W ⊇ closure (boundaryShell h a)`, then `safeSet h` is forward invariant on `D`. -/
theorem isForwardInvariantOn_safeSet_of_open_nhd_closure_boundaryShell {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D W : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)} {a : ℝ}
    (ha : 0 < a) (hh_cont : ∀ i, Continuous (h i))
    (hW_open : IsOpen W) (hW_sub : closure (boundaryShell h a) ⊆ W)
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D ∩ W, u z ∈ cbfAdmissibleSet f g h α U z) :
    ODE.IsForwardInvariantOn (fun z ↦ controlAffineRHS f g (u z) z) D (safeSet h) :=
  fun _ hx₀ _ hx t ht ↦
    mem_safeSet_of_open_nhd_closure_boundaryShell_cbf_Icc (hx.restrict_Icc ht) hx₀ ha hh_cont
      hW_open hW_sub hh_diff hα hu t ⟨ht, le_rfl⟩

/-- **Domination on the inner safe set by a linear extended class $\mathcal{K}$ function**: when
`safeSet h` is compact, `U` is nonempty and bounded, `0 < a`, `f` and `g` are continuous, and
every `h i` is $C^1$, there exists `γ > 0` such that `v ↦ γ * v` is an `IsExtendedClassK`
function and every input `u ∈ U` strictly satisfies the CBF inequality at every
`x ∈ innerSafeSet h a`. -/
theorem exists_linear_extendedClassK_dominating_on_innerSafeSet {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {U : Set (Fin m → ℝ)} {a : ℝ}
    (hC_comp : IsCompact (safeSet h)) (hU_ne : U.Nonempty) (hU_bdd : Bornology.IsBounded U)
    (ha : 0 < a) (hf : Continuous f) (hg : ∀ i j, Continuous (fun x ↦ g x i j))
    (hh : ∀ i, ContDiff ℝ 1 (h i)) :
    ∃ γ > (0 : ℝ), IsExtendedClassK (fun v ↦ γ * v) ∧
      (∀ x ∈ innerSafeSet h a, ∀ u ∈ U, ∀ i,
        0 < lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + γ * h i x) ∧
      (∀ x ∈ innerSafeSet h a, ∀ u ∈ U,
        u ∈ cbfAdmissibleSet f g h (fun _ v ↦ γ * v) U x) ∧
      AreCompatibleCBFsWithAlphaOn f g h (fun _ v ↦ γ * v) U (innerSafeSet h a) := by
  classical
  obtain ⟨R, _, hU_sub⟩ := hU_bdd.subset_closedBall_lt 0 (0 : Fin m → ℝ)
  let Kprod : Set ((Fin n → ℝ) × (Fin m → ℝ)) := safeSet h ×ˢ closedBall 0 R
  have hK_comp : IsCompact Kprod := hC_comp.prod (isCompact_closedBall 0 R)
  have hfderiv_cont : ∀ i, Continuous (fderiv ℝ (h i)) :=
    fun i ↦ (hh i).continuous_fderiv one_ne_zero
  have hΦ_cont : ∀ i : Fin N, Continuous
      (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        lieDerivF f (h i) p.1 + (lieDerivG g (h i) p.1) ⬝ᵥ p.2) := by
    intro i
    have h1 : Continuous (fun x : Fin n → ℝ ↦ lieDerivF f (h i) x) :=
      (hfderiv_cont i).clm_apply hf
    have h2 : Continuous (fun x : Fin n → ℝ ↦ lieDerivG g (h i) x) :=
      continuous_pi fun j ↦ (hfderiv_cont i).clm_apply (continuous_pi fun k ↦ hg k j)
    have h3 : Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        (lieDerivG g (h i) p.1) ⬝ᵥ p.2) := by
      change Continuous (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        ∑ j : Fin m, lieDerivG g (h i) p.1 j * p.2 j)
      fun_prop
    exact (h1.comp continuous_fst).add h3
  have hbound : ∀ i : Fin N, ∃ B : ℝ, ∀ p ∈ Kprod,
      |lieDerivF f (h i) p.1 + (lieDerivG g (h i) p.1) ⬝ᵥ p.2| ≤ B := by
    intro i
    have hcomp_img : IsCompact ((fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        |lieDerivF f (h i) p.1 + (lieDerivG g (h i) p.1) ⬝ᵥ p.2|) '' Kprod) :=
      hK_comp.image (hΦ_cont i).abs
    obtain ⟨B, hB⟩ := hcomp_img.bddAbove
    exact ⟨B, fun p hp ↦ hB ⟨p, hp, rfl⟩⟩
  choose B hB using hbound
  let M : ℝ := ∑ i : Fin N, max (B i) 0
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hM_ge : ∀ i : Fin N, B i ≤ M := fun i ↦
    (le_max_left (B i) 0).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (B j) 0) (Finset.mem_univ i))
  let γ : ℝ := (M + 1) / a
  have hγ_pos : 0 < γ := div_pos (by linarith) ha
  have hstrict : ∀ x ∈ innerSafeSet h a, ∀ u ∈ U, ∀ i,
      0 < lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + γ * h i x := by
    intro x hx u hu i
    have hmem : (x, u) ∈ Kprod := ⟨innerSafeSet_subset_safeSet ha.le hx, hU_sub hu⟩
    have hphi := (abs_le.mp ((hB i (x, u) hmem).trans (hM_ge i))).1
    have hγa : M + 1 = γ * a := by
      dsimp [γ]
      field_simp
    have hγh : M + 1 ≤ γ * h i x :=
      hγa.le.trans (mul_le_mul_of_nonneg_left (hx i) hγ_pos.le)
    linarith
  have hadm : ∀ x ∈ innerSafeSet h a, ∀ u ∈ U,
      u ∈ cbfAdmissibleSet f g h (fun _ v ↦ γ * v) U x :=
    fun x hx u hu ↦ ⟨hu, fun i ↦ (hstrict x hx u hu i).le⟩
  refine ⟨γ, hγ_pos, isExtendedClassK_mul_left hγ_pos, hstrict, hadm, fun x hx ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := hU_ne
  exact ⟨u₀, hadm x hx u₀ hu₀⟩

end BoundaryShell

/-! ## 2. Time-Varying Dynamics and Safety Set (Section IV.B) -/

section TimeVarying

/-- Augmented state `(x, t) ∈ ℝ^(n+1)` represented by `Fin.snoc x t`. -/
def augState {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc x t

/-- Defining equality for `augState`. -/
theorem augState_def {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    augState x t = Fin.snoc x t :=
  rfl

/-- Evaluation of `augState` on spatial coordinates `Fin.castSucc k`. -/
@[simp, grind =]
theorem augState_castSucc {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (k : Fin n) :
    augState x t (Fin.castSucc k) = x k := by
  simp [augState_def]

/-- Evaluation of `augState` on the time coordinate `Fin.last n`. -/
@[simp, grind =]
theorem augState_last {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    augState x t (Fin.last n) = t := by
  simp [augState_def]

/-- Extracting the spatial prefix of `augState x t` recovers `x`. -/
@[simp, grind =]
theorem init_augState {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    Fin.init (augState x t) = x := by
  simp [augState_def]

/-- Reconstructing `z` from `Fin.init z` and `z (Fin.last n)` recovers `z`. -/
@[simp, grind =]
theorem augState_init_last {n : ℕ} (z : Fin (n + 1) → ℝ) :
    augState (Fin.init z) (z (Fin.last n)) = z :=
  Fin.snoc_init_self z

/-- Continuous linear equivalence between `(Fin n → ℝ) × ℝ` and `Fin (n + 1) → ℝ` given by
`(x, t) ↦ augState x t`. -/
noncomputable def augStateEquiv {n : ℕ} : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) where
  toFun p := augState p.1 p.2
  invFun z := (Fin.init z, z (Fin.last n))
  map_add' p q := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast k => simp
  map_smul' c p := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast k => simp
  left_inv p := by ext <;> simp
  right_inv z := augState_init_last z
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
        simpa only [augState_last] using continuous_snd
    | cast k =>
        change Continuous (fun p : (Fin n → ℝ) × ℝ ↦ augState p.1 p.2 (Fin.castSucc k))
        simp only [augState_castSucc]
        fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ?_ (continuous_apply (Fin.last n))
    exact continuous_pi fun k ↦ continuous_apply k.castSucc

/-- Evaluation of `augStateEquiv`. -/
@[simp, grind =]
theorem augStateEquiv_apply {n : ℕ} (p : (Fin n → ℝ) × ℝ) :
    augStateEquiv p = augState p.1 p.2 :=
  rfl

/-- Evaluation of `augStateEquiv.symm`. -/
@[simp, grind =]
theorem augStateEquiv_symm_apply {n : ℕ} (z : Fin (n + 1) → ℝ) :
    augStateEquiv.symm z = (Fin.init z, z (Fin.last n)) :=
  rfl

/-- Augmented drift vector field `(x, t) ↦ (f x t, 1)` on `Fin (n + 1) → ℝ`. -/
def augDrift {n : ℕ} (f : (Fin n → ℝ) → ℝ → Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.snoc (f (Fin.init z) (z (Fin.last n))) 1

/-- Defining equality for `augDrift`. -/
theorem augDrift_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    augDrift f z = Fin.snoc (f (Fin.init z) (z (Fin.last n))) 1 :=
  rfl

/-- Evaluation of `augDrift` at `augState x t`. -/
@[simp, grind =]
theorem augDrift_augState {n : ℕ} (f : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    augDrift f (augState x t) = augState (f x t) 1 := by
  simp [augDrift_def, augState_def]

/-- Spatial coordinate evaluation of `augDrift`. -/
@[simp, grind =]
theorem augDrift_castSucc {n : ℕ} (f : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (z : Fin (n + 1) → ℝ) (k : Fin n) :
    augDrift f z (Fin.castSucc k) = f (Fin.init z) (z (Fin.last n)) k :=
  Fin.snoc_castSucc _ _ _

/-- Time coordinate evaluation of `augDrift`. -/
@[simp, grind =]
theorem augDrift_last {n : ℕ} (f : (Fin n → ℝ) → ℝ → Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    augDrift f z (Fin.last n) = 1 :=
  Fin.snoc_last _ _

/-- Augmented input matrix `z ↦ [g (init z) (z_last); 0]` in `Matrix (Fin (n + 1)) (Fin m) ℝ`. -/
def augInputMat {n m : ℕ} (g : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin m) ℝ)
    (z : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases 0 (fun k ↦ g (Fin.init z) (z (Fin.last n)) k j) i

/-- Defining equality for `augInputMat`. -/
theorem augInputMat_def {n m : ℕ} (g : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin m) ℝ)
    (z : Fin (n + 1) → ℝ) :
    augInputMat g z =
      Matrix.of fun i j ↦ Fin.lastCases 0 (fun k ↦ g (Fin.init z) (z (Fin.last n)) k j) i :=
  rfl

/-- Spatial rows of `augInputMat`. -/
@[simp, grind =]
theorem augInputMat_castSucc {n m : ℕ} (g : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin m) ℝ)
    (z : Fin (n + 1) → ℝ) (k : Fin n) (j : Fin m) :
    augInputMat g z (Fin.castSucc k) j = g (Fin.init z) (z (Fin.last n)) k j := by
  simp [augInputMat_def]

/-- Last (time) row of `augInputMat` vanishes. -/
@[simp, grind =]
theorem augInputMat_last {n m : ℕ} (g : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin m) ℝ)
    (z : Fin (n + 1) → ℝ) (j : Fin m) :
    augInputMat g z (Fin.last n) j = 0 := by
  simp [augInputMat_def]

/-- Action of `augInputMat g z` on an input vector `u`. -/
@[simp]
theorem augInputMat_mulVec {n m : ℕ} (g : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin m) ℝ)
    (z : Fin (n + 1) → ℝ) (u : Fin m → ℝ) :
    augInputMat g z *ᵥ u = augState (g (Fin.init z) (z (Fin.last n)) *ᵥ u) 0 := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [Matrix.mulVec, dotProduct]
  | cast k => simp [Matrix.mulVec, dotProduct]

/-- Closed-loop augmented control-affine vector field evaluated at `augState x t`. -/
theorem controlAffineRHS_augState {n m : ℕ} (f : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    controlAffineRHS (augDrift f) (augInputMat g) u (augState x t) =
      augState (controlAffineRHS (fun y ↦ f y t) (fun y ↦ g y t) u x) 1 := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [controlAffineRHS_apply]
  | cast k => simp [controlAffineRHS_apply]

/-- Time-varying barrier function lifted to the augmented state space `Fin (n + 1) → ℝ`. -/
def augBarrier {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ → ℝ) (i : Fin N)
    (z : Fin (n + 1) → ℝ) : ℝ :=
  h i (Fin.init z) (z (Fin.last n))

/-- Defining equality for `augBarrier`. -/
theorem augBarrier_def {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ → ℝ) (i : Fin N)
    (z : Fin (n + 1) → ℝ) :
    augBarrier h i z = h i (Fin.init z) (z (Fin.last n)) :=
  rfl

/-- Evaluation of `augBarrier`. -/
@[simp, grind =]
theorem augBarrier_apply {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ → ℝ) (i : Fin N)
    (z : Fin (n + 1) → ℝ) :
    augBarrier h i z = h i (Fin.init z) (z (Fin.last n)) :=
  rfl

/-- Evaluation of `augBarrier` at `augState x t`. -/
@[grind =]
theorem augBarrier_augState {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ → ℝ) (i : Fin N)
    (x : Fin n → ℝ) (t : ℝ) :
    augBarrier h i (augState x t) = h i x t := by
  simp [augBarrier_apply]

/-- Time-restricted augmented safety set
`{z ∈ safeSet (augBarrier h) | z (Fin.last n) ∈ Set.Icc t₀ t₁}`. -/
def timeRestrictedSafeSet {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ → ℝ) (t₀ t₁ : ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {z ∈ safeSet (augBarrier h) | z (Fin.last n) ∈ Set.Icc t₀ t₁}

/-- Defining equality for `timeRestrictedSafeSet`. -/
theorem timeRestrictedSafeSet_def {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ → ℝ) (t₀ t₁ : ℝ) :
    timeRestrictedSafeSet h t₀ t₁ =
      {z ∈ safeSet (augBarrier h) | z (Fin.last n) ∈ Set.Icc t₀ t₁} :=
  rfl

/-- Membership characterization for `timeRestrictedSafeSet`. -/
@[simp, grind =]
theorem mem_timeRestrictedSafeSet_iff {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ → ℝ}
    {t₀ t₁ : ℝ} {z : Fin (n + 1) → ℝ} :
    z ∈ timeRestrictedSafeSet h t₀ t₁ ↔
      (∀ i, 0 ≤ h i (Fin.init z) (z (Fin.last n))) ∧ z (Fin.last n) ∈ Set.Icc t₀ t₁ :=
  Iff.rfl

/-- Membership of `augState x t` in `safeSet (augBarrier h)`. -/
@[grind =]
theorem augState_mem_safeSet_iff {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ → ℝ}
    {x : Fin n → ℝ} {t : ℝ} :
    augState x t ∈ safeSet (augBarrier h) ↔ ∀ i, 0 ≤ h i x t := by
  simp [safeSet_def]

/-- Membership of `augState x t` in `timeRestrictedSafeSet h t₀ t₁`. -/
@[grind =]
theorem augState_mem_timeRestrictedSafeSet_iff {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ → ℝ}
    {t₀ t₁ : ℝ} {x : Fin n → ℝ} {t : ℝ} :
    augState x t ∈ timeRestrictedSafeSet h t₀ t₁ ↔ (∀ i, 0 ≤ h i x t) ∧ t ∈ Set.Icc t₀ t₁ := by
  simp [timeRestrictedSafeSet_def]

/-- Differentiability of `augBarrier h i` at `augState x t` is equivalent to joint
differentiability of `(p.1, p.2) ↦ h i p.1 p.2` at `(x, t)`. -/
theorem differentiableAt_augBarrier_iff {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ → ℝ}
    {i : Fin N} {x : Fin n → ℝ} {t : ℝ} :
    DifferentiableAt ℝ (augBarrier h i) (augState x t) ↔
      DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2) (x, t) := by
  constructor
  · intro hd
    have heq : (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2) = augBarrier h i ∘ augStateEquiv := by
      ext p
      simp
    rw [heq]
    exact hd.comp (x, t) (augStateEquiv (n := n)).toContinuousLinearMap.differentiableAt
  · intro hd
    have heq : augBarrier h i =
        (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2) ∘ augStateEquiv.symm := by
      ext z
      simp
    rw [heq]
    have hd' : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2)
        (augStateEquiv.symm (augState x t)) := by
      simpa only [augStateEquiv_symm_apply, init_augState, augState_last] using hd
    exact hd'.comp (augState x t)
      (augStateEquiv (n := n)).symm.toContinuousLinearMap.differentiableAt

/-- Chain-rule `HasFDerivAt` for `augBarrier h i` from the product-space `HasFDerivAt` of
`fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2` at `(x, t)`. -/
theorem hasFDerivAt_augBarrier_of_prod {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ → ℝ}
    {i : Fin N} {x : Fin n → ℝ} {t : ℝ} {L : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ}
    (hd : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2) L (x, t)) :
    HasFDerivAt (augBarrier h i)
      (L.comp (augStateEquiv (n := n)).symm.toContinuousLinearMap)
      (augState x t) := by
  have heq : augBarrier h i =
      (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2) ∘ augStateEquiv.symm := by
    ext z
    simp
  rw [heq]
  have hd' : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2) L
      (augStateEquiv.symm (augState x t)) := by
    simpa only [augStateEquiv_symm_apply, init_augState, augState_last] using hd
  exact hd'.comp (augState x t)
    (augStateEquiv (n := n)).symm.toContinuousLinearMap.hasFDerivAt

/-- **Augmented Lie derivative identity**: if `fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2` has
product derivative `dx.coprod (dt • ContinuousLinearMap.id ℝ ℝ)` at `(x, t)`, then the Fréchet
derivative of `augBarrier h i` along the augmented vector field at `augState x t` equals
`dx (controlAffineRHS (fun y ↦ f y t) (fun y ↦ g y t) u x) + dt`. -/
theorem hasFDerivAt_augBarrier {n m N : ℕ}
    {f : (Fin n → ℝ) → ℝ → Fin n → ℝ} {g : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ → ℝ} {i : Fin N}
    {x : Fin n → ℝ} {t : ℝ} {u : Fin m → ℝ}
    {dx : (Fin n → ℝ) →L[ℝ] ℝ} {dt : ℝ}
    (hd : HasFDerivAt (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2)
      (dx.coprod (dt • ContinuousLinearMap.id ℝ ℝ)) (x, t)) :
    fderiv ℝ (augBarrier h i) (augState x t)
        (controlAffineRHS (augDrift f) (augInputMat g) u (augState x t)) =
      dx (controlAffineRHS (fun y ↦ f y t) (fun y ↦ g y t) u x) + dt := by
  have haug := hasFDerivAt_augBarrier_of_prod hd
  rw [haug.fderiv, controlAffineRHS_augState]
  simp [ContinuousLinearMap.coprod_apply]

/-- Decomposition of the augmented directional derivative into spatial Lie derivatives plus
time partial derivative `deriv (fun s ↦ h i x s) t`. -/
theorem fderiv_augBarrier_controlAffineRHS {n m N : ℕ}
    (f : (Fin n → ℝ) → ℝ → Fin n → ℝ) (g : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin m) ℝ)
    {h : Fin N → (Fin n → ℝ) → ℝ → ℝ} {i : Fin N} {x : Fin n → ℝ} {t : ℝ} (u : Fin m → ℝ)
    (hd : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2) (x, t)) :
    fderiv ℝ (augBarrier h i) (augState x t)
        (controlAffineRHS (augDrift f) (augInputMat g) u (augState x t)) =
      lieDerivF (fun y ↦ f y t) (fun y ↦ h i y t) x +
        (lieDerivG (fun y ↦ g y t) (fun y ↦ h i y t) x) ⬝ᵥ u +
        deriv (fun s ↦ h i x s) t := by
  have haug := hasFDerivAt_augBarrier_of_prod hd.hasFDerivAt
  let L := fderiv ℝ (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2) (x, t)
  have hdx : HasFDerivAt (fun y : Fin n → ℝ ↦ h i y t)
      (L.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) x := by
    have hpair : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, t))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact hd.hasFDerivAt.comp x hpair
  have hdt : HasDerivAt (fun s : ℝ ↦ h i x s) (L (0, 1)) t := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpair : HasFDerivAt (fun s : ℝ ↦ (x, s))
        ((0 : ℝ →L[ℝ] (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
      (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
    exact (hd.hasFDerivAt.comp t hpair).congr_fderiv (by ext; simp [L])
  let v : Fin n → ℝ := controlAffineRHS (fun y ↦ f y t) (fun y ↦ g y t) u x
  have hv_split : (v, (1 : ℝ)) = (v, 0) + (0, 1) := by simp
  have hval : fderiv ℝ (augBarrier h i) (augState x t)
      (controlAffineRHS (augDrift f) (augInputMat g) u (augState x t)) =
      L (v, 0) + L (0, 1) := by
    rw [haug.fderiv, controlAffineRHS_augState]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, augStateEquiv_symm_apply, init_augState, augState_last]
    change L (v, 1) = L (v, 0) + L (0, 1)
    rw [hv_split, map_add]
  have h_lie : lieDerivF (fun y ↦ f y t) (fun y ↦ h i y t) x +
      (lieDerivG (fun y ↦ g y t) (fun y ↦ h i y t) x) ⬝ᵥ u =
      fderiv ℝ (fun y ↦ h i y t) x v :=
    lieDerivF_add_lieDerivG_dotProduct (f := fun y ↦ f y t) (g := fun y ↦ g y t)
      (h := fun y ↦ h i y t) (u := u) (x := x)
  rw [hval, h_lie, hdx.fderiv, hdt.deriv]
  simp

/-- If `fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2` is continuous for every `i`, then
`timeRestrictedSafeSet h t₀ t₁` is closed. -/
theorem isClosed_timeRestrictedSafeSet {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ → ℝ}
    (t₀ t₁ : ℝ) (hh : ∀ i, Continuous (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2)) :
    IsClosed (timeRestrictedSafeSet h t₀ t₁) := by
  have haug_cont : ∀ i, Continuous (augBarrier h i) := fun i ↦
    (hh i).comp augStateEquiv.symm.continuous
  have hsub : timeRestrictedSafeSet h t₀ t₁ =
      safeSet (augBarrier h) ∩ (fun z : Fin (n + 1) → ℝ ↦ z (Fin.last n)) ⁻¹' Icc t₀ t₁ := by
    ext z
    simp [timeRestrictedSafeSet_def]
  rw [hsub]
  exact (isClosed_safeSet haug_cont).inter (isClosed_Icc.preimage (continuous_apply (Fin.last n)))

/-- If `fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2` is continuous for every `i` and the union of
time-varying safe sets over `[t₀, t₁]` is bounded in `Fin n → ℝ`, then
`timeRestrictedSafeSet h t₀ t₁` is compact. -/
theorem isCompact_timeRestrictedSafeSet {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ → ℝ}
    {t₀ t₁ : ℝ} (hh : ∀ i, Continuous (fun p : (Fin n → ℝ) × ℝ ↦ h i p.1 p.2))
    (hbdd : Bornology.IsBounded {x | ∃ t ∈ Set.Icc t₀ t₁, ∀ i, 0 ≤ h i x t}) :
    IsCompact (timeRestrictedSafeSet h t₀ t₁) := by
  obtain ⟨R, hR_pos, hR⟩ := hbdd.subset_closedBall_lt 0 (0 : Fin n → ℝ)
  let T : ℝ := max |t₀| |t₁|
  let M : ℝ := max R T
  have hM_nonneg : 0 ≤ M := le_trans hR_pos.le (le_max_left _ _)
  have hsub : timeRestrictedSafeSet h t₀ t₁ ⊆ closedBall (0 : Fin (n + 1) → ℝ) M := by
    intro z hz
    rw [mem_timeRestrictedSafeSet_iff] at hz
    have hx_mem : Fin.init z ∈ {x | ∃ t ∈ Set.Icc t₀ t₁, ∀ i, 0 ≤ h i x t} :=
      ⟨z (Fin.last n), hz.2, hz.1⟩
    have hx_norm : ‖Fin.init z‖ ≤ R := by
      simpa only [mem_closedBall_zero_iff] using hR hx_mem
    have ht_norm : |z (Fin.last n)| ≤ T := by
      have hlo : t₀ ≤ z (Fin.last n) := hz.2.1
      have hhi : z (Fin.last n) ≤ t₁ := hz.2.2
      exact abs_le.mpr ⟨by linarith [neg_abs_le t₀, le_max_left |t₀| |t₁|],
        by linarith [le_abs_self t₁, le_max_right |t₀| |t₁|]⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM_nonneg]
    intro i
    induction i using Fin.lastCases with
    | last =>
        rw [Real.norm_eq_abs]
        exact ht_norm.trans (le_max_right _ _)
    | cast k =>
        exact (norm_le_pi_norm (Fin.init z) k).trans (hx_norm.trans (le_max_left _ _))
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_timeRestrictedSafeSet t₀ t₁ hh)
    (isBounded_closedBall.subset hsub)

/-- **Time-varying CBF forward invariance**: if `u` takes values in the augmented admissible set
`cbfAdmissibleSet (augDrift f) (augInputMat g) (augBarrier h) α U z` on `D_aug`, and `x` is a
time-varying closed-loop solution on `[t₀, t₁]` staying in `D_aug` (via `augState (x t) t`), then
`augState (x t) t ∈ safeSet (augBarrier h)` for all `t ∈ [t₀, t₁]`. -/
theorem timeVarying_cbf_invariance {n m N : ℕ}
    {f : (Fin n → ℝ) → ℝ → Fin n → ℝ} {g : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D_aug : Set (Fin (n + 1) → ℝ)}
    {u : (Fin (n + 1) → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {t₀ t₁ : ℝ} {x : ℝ → Fin n → ℝ}
    (ht : t₀ ≤ t₁) (hx₀ : x t₀ = x₀) (hx₀_safe : augState x₀ t₀ ∈ safeSet (augBarrier h))
    (hx_dom : ∀ t ∈ Set.Icc t₀ t₁, augState (x t) t ∈ D_aug)
    (hx_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt x
        (controlAffineRHS (fun y ↦ f y t) (fun y ↦ g y t) (u (augState (x t) t)) (x t))
        (Set.Icc t₀ t₁) t)
    (hh_diff : ∀ z ∈ D_aug, ∀ i, DifferentiableAt ℝ (augBarrier h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D_aug, u z ∈ cbfAdmissibleSet (augDrift f) (augInputMat g) (augBarrier h) α U z) :
    ∀ t ∈ Set.Icc t₀ t₁, augState (x t) t ∈ safeSet (augBarrier h) := by
  let T : ℝ := t₁ - t₀
  have hT_nonneg : 0 ≤ T := sub_nonneg.mpr ht
  let z : ℝ → Fin (n + 1) → ℝ := fun s ↦ augState (x (t₀ + s)) (t₀ + s)
  have hmaps : MapsTo (fun s : ℝ ↦ t₀ + s) (Icc 0 T) (Icc t₀ t₁) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hz_sol : ODE.IsLocalForwardODESol
      (fun w ↦ controlAffineRHS (augDrift f) (augInputMat g) (u w) w) D_aug
      (augState x₀ t₀) T z := by
    refine ⟨hT_nonneg, by simp [z, hx₀], fun s hs ↦ hx_dom (t₀ + s) (hmaps hs), fun s hs ↦ ?_⟩
    have hx_shift : HasDerivWithinAt (fun τ ↦ x (t₀ + τ))
        (controlAffineRHS (fun y ↦ f y (t₀ + s)) (fun y ↦ g y (t₀ + s))
          (u (z s)) (x (t₀ + s))) (Icc 0 T) s := by
      simpa only [one_smul, Function.comp_def] using
        (hx_deriv (t₀ + s) (hmaps hs)).scomp s
          (((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt) hmaps
    have ht_shift : HasDerivWithinAt (fun τ : ℝ ↦ t₀ + τ) 1 (Icc 0 T) s := by
      simpa only [zero_add] using ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt
    have hpair : HasDerivWithinAt (fun τ ↦ (x (t₀ + τ), t₀ + τ))
        (controlAffineRHS (fun y ↦ f y (t₀ + s)) (fun y ↦ g y (t₀ + s))
          (u (z s)) (x (t₀ + s)), 1) (Icc 0 T) s :=
      hx_shift.prodMk ht_shift
    have hderiv_aug :=
      (augStateEquiv (n := n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s hpair
    change HasDerivWithinAt z
      (controlAffineRHS (augDrift f) (augInputMat g) (u (z s)) (augState (x (t₀ + s)) (t₀ + s)))
      (Icc 0 T) s
    rw [controlAffineRHS_augState]
    exact hderiv_aug
  have hinv := mem_safeSet_of_cbf_Icc hz_sol hx₀_safe hh_diff hα hu
  intro t ht_mem
  have hs_mem : t - t₀ ∈ Icc 0 T := ⟨sub_nonneg.mpr ht_mem.1, sub_le_sub_right ht_mem.2 t₀⟩
  simpa only [z, add_sub_cancel] using hinv (t - t₀) hs_mem

/-- Corollary of `timeVarying_cbf_invariance`: the augmented trajectory remains in
`timeRestrictedSafeSet h t₀ t₁` for all `t ∈ [t₀, t₁]`. -/
theorem timeVarying_cbf_invariance_timeRestrictedSafeSet {n m N : ℕ}
    {f : (Fin n → ℝ) → ℝ → Fin n → ℝ} {g : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D_aug : Set (Fin (n + 1) → ℝ)}
    {u : (Fin (n + 1) → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {t₀ t₁ : ℝ} {x : ℝ → Fin n → ℝ}
    (ht : t₀ ≤ t₁) (hx₀ : x t₀ = x₀) (hx₀_safe : augState x₀ t₀ ∈ safeSet (augBarrier h))
    (hx_dom : ∀ t ∈ Set.Icc t₀ t₁, augState (x t) t ∈ D_aug)
    (hx_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt x
        (controlAffineRHS (fun y ↦ f y t) (fun y ↦ g y t) (u (augState (x t) t)) (x t))
        (Set.Icc t₀ t₁) t)
    (hh_diff : ∀ z ∈ D_aug, ∀ i, DifferentiableAt ℝ (augBarrier h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D_aug, u z ∈ cbfAdmissibleSet (augDrift f) (augInputMat g) (augBarrier h) α U z) :
    ∀ t ∈ Set.Icc t₀ t₁, augState (x t) t ∈ timeRestrictedSafeSet h t₀ t₁ := fun t ht_mem ↦
  augState_mem_timeRestrictedSafeSet_iff.mpr
    ⟨augState_mem_safeSet_iff.mp
      (timeVarying_cbf_invariance ht hx₀ hx₀_safe hx_dom hx_deriv hh_diff hα hu t ht_mem),
      ht_mem⟩

end TimeVarying

/-! ## 3. Norm Equivalences, Row-Wise Lipschitz Reduction, and $\ell_2$ Sampling (Section IV.C) -/

section NormEquivalencesAndEll2

/-- Equivalence between $\ell_\infty$ and $\ell_1$ norms (lower bound): `‖v‖ ≤ ∑ i, |v i|`. -/
theorem norm_inf_le_sum_abs {n : ℕ} (v : Fin n → ℝ) :
    ‖v‖ ≤ ∑ i : Fin n, |v i| := by
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)

/-- Equivalence between $\ell_1$ and $\ell_\infty$ norms (upper bound): `∑ i, |v i| ≤ n * ‖v‖`. -/
theorem sum_abs_le_card_mul_norm_inf {n : ℕ} (v : Fin n → ℝ) :
    ∑ i : Fin n, |v i| ≤ (n : ℝ) * ‖v‖ := by
  calc ∑ i : Fin n, |v i| = ∑ i : Fin n, ‖v i‖ := by simp only [Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin n, ‖v‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm v i
    _ = (n : ℝ) * ‖v‖ := by simp

/-- Equivalence between $\ell_\infty$ and $\ell_2$ norms (lower bound): `‖v.ofLp‖ ≤ ‖v‖`. -/
theorem norm_inf_le_norm_l2 {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v.ofLp‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  exact PiLp.norm_apply_le v i

/-- Equivalence between $\ell_2$ and $\ell_\infty$ norms (upper bound):
`‖v‖ ≤ Real.sqrt n * ‖v.ofLp‖`. -/
theorem norm_l2_le_sqrt_card_mul_norm_inf {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ Real.sqrt n * ‖v.ofLp‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (n : ℝ) * ‖v.ofLp‖ ^ 2 := by
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        ≤ ∑ _i : Fin n, ‖v.ofLp‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [norm_nonneg (v i), norm_le_pi_norm v.ofLp i])
            (norm_le_pi_norm v.ofLp i)
      _ = (n : ℝ) * ‖v.ofLp‖ ^ 2 := by simp
  calc √(∑ i : Fin n, ‖v i‖ ^ 2)
      ≤ √((n : ℝ) * ‖v.ofLp‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(n : ℝ) * √(‖v.ofLp‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt n * ‖v.ofLp‖ := by rw [Real.sqrt_sq (norm_nonneg v.ofLp)]

/-- Equivalence between $\ell_2$ and $\ell_1$ norms: `‖v‖ ≤ ∑ i, |v i|`. -/
theorem norm_l2_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i : Fin n, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i)

/-- Cauchy–Schwarz bound between $\ell_1$ and $\ell_2$ norms: `∑ i, |v i| ≤ Real.sqrt n * ‖v‖`. -/
theorem sum_abs_le_sqrt_card_mul_norm_l2 {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, |v i| ≤ Real.sqrt n * ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ |v i|)
  simpa [Real.norm_eq_abs] using hcs

/-- When `N ≠ 0`, a row-wise $\ell_1$ bound on `A x - A x'` automatically enforces `0 ≤ M`. -/
theorem linfty_row_sum_sub_le_iff {X : Type*} {N m : ℕ} [NeZero N]
    (A : X → Matrix (Fin N) (Fin m) ℝ) (x x' : X) (M : ℝ) :
    (∀ i : Fin N, ∑ j : Fin m, |A x i j - A x' i j| ≤ M) ↔
      (0 ≤ M ∧ ∀ i : Fin N, ∑ j : Fin m, |A x i j - A x' i j| ≤ M) :=
  ⟨fun h ↦ ⟨(Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (h 0), h⟩, fun h ↦ h.2⟩

/-- Row-wise $\ell_1$ bound on `A - B` with an explicit nonnegativity hypothesis `0 ≤ M` implies
`‖(A - B) *ᵥ u‖ ≤ M * ‖u‖` in the $\ell_\infty$ norm (valid for all `N : ℕ`). -/
theorem norm_mulVec_sub_le_of_row_sum_of_nonneg {N m : ℕ}
    (A B : Matrix (Fin N) (Fin m) ℝ) (u : Fin m → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hrow : ∀ i : Fin N, ∑ j : Fin m, |A i j - B i j| ≤ M) :
    ‖(A - B) *ᵥ u‖ ≤ M * ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg u))]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin m, (A - B) i j * u j|
      ≤ ∑ j : Fin m, |(A - B) i j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |A i j - B i j| * |u j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.sub_apply, abs_mul]
    _ ≤ ∑ j : Fin m, |A i j - B i j| * ‖u‖ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm u j
    _ = (∑ j : Fin m, |A i j - B i j|) * ‖u‖ := by rw [← Finset.sum_mul]
    _ ≤ M * ‖u‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg u)

/-- Row-wise $\ell_1$ bound `(∀ i, ∑ j, |A i j - B i j| ≤ L * d)` for `[NeZero N]` implies
`‖(A - B) *ᵥ u‖ ≤ L * d * ‖u‖`. -/
theorem norm_mulVec_sub_le_of_row_sum {N m : ℕ} [NeZero N]
    (A B : Matrix (Fin N) (Fin m) ℝ) (u : Fin m → ℝ) {L d : ℝ}
    (hrow : ∀ i : Fin N, ∑ j : Fin m, |A i j - B i j| ≤ L * d) :
    ‖(A - B) *ᵥ u‖ ≤ L * d * ‖u‖ :=
  norm_mulVec_sub_le_of_row_sum_of_nonneg A B u
    ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hrow 0)) hrow

/-- Column-wise $\ell_1$ bound (`‖A‖₁ ≤ M`) implies `∑ i, |(A *ᵥ u) i| ≤ M * ∑ j, |u j|`. -/
theorem sum_abs_mulVec_le_of_col_sum {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) (u : Fin m → ℝ)
    {M : ℝ} (hcol : ∀ j : Fin m, ∑ i : Fin N, |A i j| ≤ M) :
    ∑ i : Fin N, |(A *ᵥ u) i| ≤ M * ∑ j : Fin m, |u j| := by
  calc ∑ i : Fin N, |(A *ᵥ u) i|
      = ∑ i : Fin N, |∑ j : Fin m, A i j * u j| := by
        simp only [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin N, ∑ j : Fin m, |A i j * u j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, (∑ i : Fin N, |A i j|) * |u j| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ abs_mul (A i j) (u j)
    _ ≤ ∑ j : Fin m, M * |u j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg (u j))
    _ = M * ∑ j : Fin m, |u j| := by rw [← Finset.mul_sum]

section LinftyOperatorNorm

open scoped Matrix.Norms.Operator

/-- Characterization of the matrix $\ell_\infty$ operator norm bound `‖A‖ ≤ M` by row-wise
$\ell_1$ sums and `0 ≤ M`. -/
theorem linfty_opNorm_le_iff_row_sum {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) {M : ℝ} :
    ‖A‖ ≤ M ↔ 0 ≤ M ∧ ∀ i : Fin N, ∑ j : Fin m, |A i j| ≤ M := by
  constructor
  · intro h
    refine ⟨(norm_nonneg A).trans h, fun i ↦ ?_⟩
    have h1 : (∑ j : Fin m, ‖A i j‖₊ : ℝ≥0) ≤ ‖A‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i : Fin N ↦ ∑ j : Fin m, ‖A i j‖₊) (Finset.mem_univ i)
    have h2 : (∑ j : Fin m, |A i j|) = ((∑ j : Fin m, ‖A i j‖₊ : ℝ≥0) : ℝ) := by
      simp [NNReal.coe_sum, Real.norm_eq_abs]
    exact h2.symm ▸ (show ((∑ j : Fin m, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ ‖A‖ from h1).trans h
  · rintro ⟨hM, hrow⟩
    rw [Matrix.linfty_opNorm_def]
    let Mnn : ℝ≥0 := ⟨M, hM⟩
    have hsup : (Finset.univ.sup fun i : Fin N ↦ ∑ j : Fin m, ‖A i j‖₊) ≤ Mnn := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      have hcoe : (Mnn : ℝ) = M := rfl
      rw [hcoe]
      simpa [Real.norm_eq_abs] using hrow i
    exact_mod_cast hsup

/-- When `N ≠ 0`, `‖A - B‖ ≤ M` in the $\ell_\infty$ operator norm holds if and only if every row
sum `∑ j, |A i j - B i j|` is bounded by `M`. -/
theorem linfty_opNorm_sub_le_iff_row_sum {N m : ℕ} [NeZero N]
    (A B : Matrix (Fin N) (Fin m) ℝ) {M : ℝ} :
    ‖A - B‖ ≤ M ↔ ∀ i : Fin N, ∑ j : Fin m, |A i j - B i j| ≤ M := by
  rw [linfty_opNorm_le_iff_row_sum]
  constructor
  · rintro ⟨_, h⟩ i
    simpa [Matrix.sub_apply] using h i
  · intro h
    refine ⟨(Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (h 0), fun i ↦ ?_⟩
    simpa [Matrix.sub_apply] using h i

end LinftyOperatorNorm

/-- Closed $n$-sphere (Euclidean closed ball)
$B_S(x, r) = \{y \in \mathbb{R}^n : \|y - x\|_2 \le r\}$ in `Fin n → ℝ`. -/
def nSphere {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | dist (WithLp.toLp 2 y) (WithLp.toLp 2 x) ≤ r}

/-- Defining equality for `nSphere`. -/
theorem nSphere_def {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    nSphere x r = {y | dist (WithLp.toLp 2 y) (WithLp.toLp 2 x) ≤ r} :=
  rfl

/-- Membership characterization for `nSphere`. -/
@[simp, grind =]
theorem mem_nSphere_iff {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} :
    y ∈ nSphere x r ↔ dist (WithLp.toLp 2 y) (WithLp.toLp 2 x) ≤ r :=
  Iff.rfl

/-- Every `nSphere x r` is closed in `Fin n → ℝ`. -/
theorem isClosed_nSphere {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : IsClosed (nSphere x r) := by
  have heq : nSphere x r = (WithLp.toLp 2) ⁻¹' closedBall (WithLp.toLp 2 x) r := by
    ext y
    simp [mem_closedBall]
  rw [heq]
  exact isClosed_closedBall.preimage (PiLp.continuous_toLp 2 _)

/-- Every `nSphere x r` is compact in `Fin n → ℝ`. -/
theorem isCompact_nSphere {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : IsCompact (nSphere x r) := by
  have heq : nSphere x r = PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ) ''
      closedBall (WithLp.toLp 2 x) r := by
    ext y
    simp only [mem_nSphere_iff, mem_image, mem_closedBall]
    refine ⟨fun hy ↦ ⟨WithLp.toLp 2 y, hy, rfl⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact hz
  rw [heq]
  exact (isCompact_closedBall _ _).image
    (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).continuous

/-- Every `nSphere x r` is convex in `Fin n → ℝ`. -/
theorem convex_nSphere {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Convex ℝ (nSphere x r) := by
  have heq : nSphere x r =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ⁻¹' closedBall (WithLp.toLp 2 x) r := by
    ext y
    simp [mem_closedBall]
  rw [heq]
  exact (convex_closedBall (WithLp.toLp 2 x) r).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

/-- Any $n$-sphere of radius `r` is contained in the $n$-cube of side length `2 * r` when
`0 ≤ r`. -/
theorem nSphere_subset_nCube {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    nSphere x r ⊆ nCube x (2 * r) := by
  intro y hy
  rw [mem_nCube_iff_norm_sub_le (by linarith)]
  have h1 : ‖y - x‖ ≤ ‖WithLp.toLp 2 (y - x)‖ := norm_inf_le_norm_l2 (WithLp.toLp 2 (y - x))
  have h2 : ‖WithLp.toLp 2 (y - x)‖ = dist (WithLp.toLp 2 y) (WithLp.toLp 2 x) := by
    rw [dist_eq_norm, WithLp.toLp_sub]
  linarith [mem_nSphere_iff.mp hy]

/-- Any $n$-cube of side length `r` (`0 ≤ r`) is contained in the $n$-sphere of radius
`Real.sqrt n * (r / 2)`. -/
theorem nCube_subset_nSphere {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    nCube x r ⊆ nSphere x (Real.sqrt n * (r / 2)) := by
  intro y hy
  rw [mem_nCube_iff_norm_sub_le hr] at hy
  rw [mem_nSphere_iff, dist_eq_norm, ← WithLp.toLp_sub]
  have h1 : ‖WithLp.toLp 2 (y - x)‖ ≤ Real.sqrt n * ‖y - x‖ :=
    norm_l2_le_sqrt_card_mul_norm_inf (WithLp.toLp 2 (y - x))
  exact h1.trans (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg n))

/-- Multiplicative form of $\ell_2$-sphere probe-and-expand: if `uStar ∈ U` achieves margin
`c` at `x ∈ S`, and the $\ell_2$ Lipschitz bounds `LA₂`, `Lb₂` satisfy
`(LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) * dist (WithLp.toLp 2 x') (WithLp.toLp 2 x) ≤ c`, then
`uStar ∈ cbfAdmissibleSet f g h α U x'`. -/
theorem probe_and_expand_ell2_of_mul {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)}
    {S : Set (Fin n → ℝ)} {x x' : Fin n → ℝ} {uStar : Fin m → ℝ} {c LA₂ Lb₂ : ℝ}
    (hx : x ∈ S) (hx' : x' ∈ S) (hu_mem : uStar ∈ U)
    (hfeas : ∀ i, c ≤ (cbfMatrix g h x *ᵥ uStar + cbfVector f h α x) i)
    (hLip_b : ∀ y ∈ S, ∀ y' ∈ S,
      ‖WithLp.toLp 2 (cbfVector f h α y - cbfVector f h α y')‖ ≤
        Lb₂ * dist (WithLp.toLp 2 y) (WithLp.toLp 2 y'))
    (hLip_A : ∀ y ∈ S, ∀ y' ∈ S, ∀ v : Fin m → ℝ,
      ‖WithLp.toLp 2 ((cbfMatrix g h y - cbfMatrix g h y') *ᵥ v)‖ ≤
        LA₂ * dist (WithLp.toLp 2 y) (WithLp.toLp 2 y') * ‖WithLp.toLp 2 v‖)
    (hdist : (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) *
      dist (WithLp.toLp 2 x') (WithLp.toLp 2 x) ≤ c) :
    uStar ∈ cbfAdmissibleSet f g h α U x' := by
  rw [mem_cbfAdmissibleSet_iff_matrix]
  refine ⟨hu_mem, fun i ↦ ?_⟩
  let w : Fin N → ℝ :=
    (cbfMatrix g h x' - cbfMatrix g h x) *ᵥ uStar +
      (cbfVector f h α x' - cbfVector f h α x)
  have hdecomp : (cbfMatrix g h x' *ᵥ uStar + cbfVector f h α x') i =
      (cbfMatrix g h x *ᵥ uStar + cbfVector f h α x) i + w i := by
    simp only [w, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec]
    ring
  have hw_inf : |w i| ≤ ‖WithLp.toLp 2 w‖ := by
    have h1 : |w i| ≤ ‖w‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i
    exact h1.trans (norm_inf_le_norm_l2 (WithLp.toLp 2 w))
  have hw_l2 : ‖WithLp.toLp 2 w‖ ≤
      (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) * dist (WithLp.toLp 2 x') (WithLp.toLp 2 x) := by
    have hadd : WithLp.toLp 2 w =
        WithLp.toLp 2 ((cbfMatrix g h x' - cbfMatrix g h x) *ᵥ uStar) +
          WithLp.toLp 2 (cbfVector f h α x' - cbfVector f h α x) := by
      rw [← WithLp.toLp_add]
    rw [hadd]
    have hA := hLip_A x' hx' x hx uStar
    have hb := hLip_b x' hx' x hx
    calc ‖WithLp.toLp 2 ((cbfMatrix g h x' - cbfMatrix g h x) *ᵥ uStar) +
            WithLp.toLp 2 (cbfVector f h α x' - cbfVector f h α x)‖
        ≤ ‖WithLp.toLp 2 ((cbfMatrix g h x' - cbfMatrix g h x) *ᵥ uStar)‖ +
            ‖WithLp.toLp 2 (cbfVector f h α x' - cbfVector f h α x)‖ := norm_add_le _ _
      _ ≤ LA₂ * dist (WithLp.toLp 2 x') (WithLp.toLp 2 x) * ‖WithLp.toLp 2 uStar‖ +
            Lb₂ * dist (WithLp.toLp 2 x') (WithLp.toLp 2 x) := add_le_add hA hb
      _ = (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) * dist (WithLp.toLp 2 x') (WithLp.toLp 2 x) := by
          ring
  have hw_le_c : |w i| ≤ c := hw_inf.trans (hw_l2.trans hdist)
  rw [hdecomp]
  linarith [hfeas i, (abs_le.mp hw_le_c).1]

/-- **$\ell_2$-sphere probe-and-expand (positive Lipschitz denominator)**: if `uStar ∈ U`
achieves margin `c > 0` at `x ∈ S`, `LA₂, Lb₂` are $\ell_2$ Lipschitz constants on `S`, and
`0 < LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂`, then the probe radius
`c / (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂)` is positive and `uStar` remains admissible for every
`x' ∈ S` within that Euclidean distance of `x`. -/
theorem probe_and_expand_ell2_of_pos {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)}
    {S : Set (Fin n → ℝ)} {x x' : Fin n → ℝ} {uStar : Fin m → ℝ} {c LA₂ Lb₂ : ℝ}
    (hx : x ∈ S) (hx' : x' ∈ S) (hu_mem : uStar ∈ U) (hc : 0 < c)
    (hfeas : ∀ i, c ≤ (cbfMatrix g h x *ᵥ uStar + cbfVector f h α x) i)
    (hLip_b : ∀ y ∈ S, ∀ y' ∈ S,
      ‖WithLp.toLp 2 (cbfVector f h α y - cbfVector f h α y')‖ ≤
        Lb₂ * dist (WithLp.toLp 2 y) (WithLp.toLp 2 y'))
    (hLip_A : ∀ y ∈ S, ∀ y' ∈ S, ∀ v : Fin m → ℝ,
      ‖WithLp.toLp 2 ((cbfMatrix g h y - cbfMatrix g h y') *ᵥ v)‖ ≤
        LA₂ * dist (WithLp.toLp 2 y) (WithLp.toLp 2 y') * ‖WithLp.toLp 2 v‖)
    (hden : 0 < LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂)
    (hdist : dist (WithLp.toLp 2 x') (WithLp.toLp 2 x) ≤
      c / (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂)) :
    0 < c / (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) ∧
      uStar ∈ cbfAdmissibleSet f g h α U x' := by
  have hmul : (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) *
      dist (WithLp.toLp 2 x') (WithLp.toLp 2 x) ≤ c := by
    calc (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) * dist (WithLp.toLp 2 x') (WithLp.toLp 2 x)
        ≤ (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) * (c / (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂)) :=
          mul_le_mul_of_nonneg_left hdist hden.le
      _ = c := mul_div_cancel₀ c hden.ne'
  exact ⟨div_pos hc hden, probe_and_expand_ell2_of_mul hx hx' hu_mem hfeas hLip_b hLip_A hmul⟩

/-- **$\ell_2$-sphere probe-and-expand (zero Lipschitz denominator)**: when
`LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂ = 0`, `uStar` is unconditionally admissible at every
`x' ∈ S`. -/
theorem probe_and_expand_ell2_of_zero {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)}
    {S : Set (Fin n → ℝ)} {x x' : Fin n → ℝ} {uStar : Fin m → ℝ} {c LA₂ Lb₂ : ℝ}
    (hx : x ∈ S) (hx' : x' ∈ S) (hu_mem : uStar ∈ U) (hc : 0 < c)
    (hfeas : ∀ i, c ≤ (cbfMatrix g h x *ᵥ uStar + cbfVector f h α x) i)
    (hLip_b : ∀ y ∈ S, ∀ y' ∈ S,
      ‖WithLp.toLp 2 (cbfVector f h α y - cbfVector f h α y')‖ ≤
        Lb₂ * dist (WithLp.toLp 2 y) (WithLp.toLp 2 y'))
    (hLip_A : ∀ y ∈ S, ∀ y' ∈ S, ∀ v : Fin m → ℝ,
      ‖WithLp.toLp 2 ((cbfMatrix g h y - cbfMatrix g h y') *ᵥ v)‖ ≤
        LA₂ * dist (WithLp.toLp 2 y) (WithLp.toLp 2 y') * ‖WithLp.toLp 2 v‖)
    (hden : LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂ = 0) :
    uStar ∈ cbfAdmissibleSet f g h α U x' := by
  have hmul : (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) *
      dist (WithLp.toLp 2 x') (WithLp.toLp 2 x) ≤ c := by
    rw [hden, zero_mul]
    exact hc.le
  exact probe_and_expand_ell2_of_mul hx hx' hu_mem hfeas hLip_b hLip_A hmul

/-- **$\ell_2$-sphere probe-and-expand**: if `uStar ∈ U` achieves margin `c > 0` at `x ∈ S`
and `LA₂, Lb₂ ≥ 0` are $\ell_2$ Lipschitz constants on `S`, then the denominator
`LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂` is nonnegative; whenever it is positive, `uStar` remains
admissible on the $\ell_2$-ball of radius `c / (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂)` intersected
with `S`, and whenever it vanishes, `uStar` is unconditionally admissible on all of `S`. -/
theorem probe_and_expand_ell2 {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)}
    {S : Set (Fin n → ℝ)} {x : Fin n → ℝ} {uStar : Fin m → ℝ} {c LA₂ Lb₂ : ℝ}
    (hLA₂ : 0 ≤ LA₂) (hLb₂ : 0 ≤ Lb₂)
    (hx : x ∈ S) (hu_mem : uStar ∈ U) (hc : 0 < c)
    (hfeas : ∀ i, c ≤ (cbfMatrix g h x *ᵥ uStar + cbfVector f h α x) i)
    (hLip_b : ∀ y ∈ S, ∀ y' ∈ S,
      ‖WithLp.toLp 2 (cbfVector f h α y - cbfVector f h α y')‖ ≤
        Lb₂ * dist (WithLp.toLp 2 y) (WithLp.toLp 2 y'))
    (hLip_A : ∀ y ∈ S, ∀ y' ∈ S, ∀ v : Fin m → ℝ,
      ‖WithLp.toLp 2 ((cbfMatrix g h y - cbfMatrix g h y') *ᵥ v)‖ ≤
        LA₂ * dist (WithLp.toLp 2 y) (WithLp.toLp 2 y') * ‖WithLp.toLp 2 v‖) :
    0 ≤ LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂ ∧
      (0 < LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂ →
        0 < c / (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) ∧
        ∀ x' ∈ S,
          dist (WithLp.toLp 2 x') (WithLp.toLp 2 x) ≤
            c / (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂) →
          uStar ∈ cbfAdmissibleSet f g h α U x') ∧
      (LA₂ * ‖WithLp.toLp 2 uStar‖ + Lb₂ = 0 →
        ∀ x' ∈ S, uStar ∈ cbfAdmissibleSet f g h α U x') := by
  refine ⟨add_nonneg (mul_nonneg hLA₂ (norm_nonneg _)) hLb₂,
    fun hden ↦ ⟨div_pos hc hden, fun x' hx' hdist ↦
      (probe_and_expand_ell2_of_pos hx hx' hu_mem hc hfeas hLip_b hLip_A hden hdist).2⟩,
    fun hden x' hx' ↦
      probe_and_expand_ell2_of_zero hx hx' hu_mem hc hfeas hLip_b hLip_A hden⟩

end NormEquivalencesAndEll2

end Papers.arxiv_2209_02284
