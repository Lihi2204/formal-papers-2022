module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2211_17058.FieldsHigherOrder

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Section 5.3: Korteweg–De Vries Lagrangian and Eq. (47) Discrepancy

Formalization of Section 5.3 of *The Herglotz variational principle for dissipative field theories*
(`arXiv:2211.17058`), proved under standard Lean axioms:

1. **Second-order jet coordinates (`§5.3`)**: explicit `JetMultiIndex 2 2` basis `idx0`, `idxT`,
   `idxX`, `idxTT`, `idxTX`, `idxXX` and exhaustion `jetMultiIndex_2_2_univ`.
2. **Undamped and dissipative KdV equations (`§5.3`)**: `kdvUndampedL`, `dissipativeKdvL`,
   `dissipativeKdvL_closedActionDependence_iff`, `dissipativeKdvL_herglotz_iff`,
   `kdvUndampedL_herglotz_iff`, and full vakonomic equivalence `dissipativeKdvL_vakonomic_iff` via
   `herglotz_principle_fields_higherOrder`.
3. **Witness and eq. (47) discrepancy (`§5.3`, `main.tex:1099-1102`)**: agreement with displayed
   eq. (47) under spatially constant damping (`dissipativeKdvL_herglotz_iff_eq47_of_deriv_zero`),
   traveling-wave solution witness `dissipativeKdvL_constant_damping_witness`, and explicit
   discrepancy counterexample `kdv_eq47_discrepancy_counterexample`.

## Main declarations

* `Papers.arxiv_2211_17058.kdvUndampedL`, `Papers.arxiv_2211_17058.dissipativeKdvL`.
* `Papers.arxiv_2211_17058.dissipativeKdvL_closedActionDependence_iff`,
  `Papers.arxiv_2211_17058.dissipativeKdvL_herglotz_iff`,
  `Papers.arxiv_2211_17058.dissipativeKdvL_vakonomic_iff`.
* `Papers.arxiv_2211_17058.kdvDisplayedEq47`,
  `Papers.arxiv_2211_17058.dissipativeKdvL_constant_damping_witness`,
  `Papers.arxiv_2211_17058.kdv_eq47_discrepancy_counterexample`.

## Source correspondence

* Section 5.3 (`main.tex:1077-1108`): `idx0`, `idxT`, `idxX`, `idxTT`, `idxTX`, `idxXX`,
  `kdvUndampedL`, `kdvUndampedL_herglotz_iff`, `dissipativeKdvL`,
  `dissipativeKdvL_closedActionDependence_iff`, `dissipativeKdvL_herglotz_iff`,
  `dissipativeKdvL_vakonomic_iff`, `kdvDisplayedEq47`, `kdv_eq47_discrepancy_counterexample`.

## Formalization Notes

* Section 5.3 (`main.tex:1099-1102`): in expanding `D_x^L (D_x^L (-u_{xx}))`, the product rule
  produces `(∂_x γ_x) u_{xx}` rather than `(∂_x γ_x) u_{xxx}`, so the correct higher-order
  Herglotz field equation has `2 γ_x ∂_x^3 u + (∂_x γ_x + γ_x^2) ∂_x^2 u` whereas displayed
  eq. (47) writes `(2 γ_x + ∂_x γ_x) ∂_x^3 u + γ_x^2 ∂_x^2 u`. The theorem
  `kdv_eq47_discrepancy_counterexample` constructs an explicit smooth Lagrangian and constrained
  solution satisfying `ConstrainedFieldSectionsHO`, `HasClosedActionDependenceAlongHO`, and
  `IsHigherOrderHerglotzFieldSolution` on `Metric.ball ![0, 2] 1` where displayed eq. (47)
  evaluates to `5 / 24 ≠ 0`.
-/

public section

namespace Papers.arxiv_2211_17058

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

/-! ### Private Derivative and Projection Helpers -/

private lemma dirDeriv_eq_deriv_line {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin m → ℝ) → F} {x : Fin m → ℝ} (hf : DifferentiableAt ℝ f x) (μ : Fin m) :
    dirDeriv μ f x = deriv (fun t : ℝ ↦ f (x + t • Pi.single μ 1)) 0 := by
  rw [dirDeriv_apply]
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single μ (1 : ℝ)) (Pi.single μ 1) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ (1 : ℝ))).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single μ 1) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hpath).deriv.symm

private lemma dirDeriv_const_fn {m : ℕ} (c : ℝ) (μ : Fin m) (x : Fin m → ℝ) :
    dirDeriv μ (fun _ : Fin m → ℝ ↦ c) x = 0 := by
  simp [dirDeriv_apply]

private lemma dirDeriv_proj {m : ℕ} (i μ : Fin m) (x : Fin m → ℝ) :
    dirDeriv μ (fun y : Fin m → ℝ ↦ y i) x = if i = μ then 1 else 0 := by
  rw [dirDeriv_apply]
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) x
    (Pi.single μ 1) = _
  rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).fderiv]
  simp [Pi.single_apply]

private lemma dirDeriv_const_mul_at {m : ℕ} (c : ℝ) {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (μ : Fin m) :
    dirDeriv μ (fun y ↦ c * f y) x = c * dirDeriv μ f x := by
  rw [dirDeriv_apply, dirDeriv_apply]
  have hf' : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_smul c
  rw [hf'.fderiv, smul_apply, smul_eq_mul]

private lemma dirDeriv_neg_at {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin m → ℝ) → F} {x : Fin m → ℝ} (hf : DifferentiableAt ℝ f x) (μ : Fin m) :
    dirDeriv μ (fun y ↦ -f y) x = -dirDeriv μ f x := by
  rw [dirDeriv_apply, dirDeriv_apply]
  have hfun : (fun y ↦ -f y) = -f := rfl
  rw [hfun, hf.hasFDerivAt.neg.fderiv, neg_apply]

private lemma dirDeriv_congr_nhds_on {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {f g : (Fin m → ℝ) → F} (hfg : ∀ q ∈ D, f q = g q) {y : Fin m → ℝ} (hy : y ∈ D)
    (μ : Fin m) : dirDeriv μ f y = dirDeriv μ g y := by
  rw [dirDeriv_apply, dirDeriv_apply]
  have hev : f =ᶠ[𝓝 y] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨D, hD.mem_nhds hy, hfg⟩
  rw [hev.fderiv_eq]

private lemma contDiff_fin2_proj (i : Fin 2) :
    ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff

/-! ### 3. Section 5.3: KdV Lagrangian & Eq. (47) Discrepancy (`main.tex:1077-1108`) -/

/-- Zero-order jet multi-index `(0, 0) : JetMultiIndex 2 2`. -/
def idx0 : JetMultiIndex 2 2 := JetMultiIndex.zero 2 2

/-- Time-derivative jet multi-index `(1, 0) : JetMultiIndex 2 2`. -/
def idxT : JetMultiIndex 2 2 := JetMultiIndex.single (by decide) 0

/-- Spatial-derivative jet multi-index `(0, 1) : JetMultiIndex 2 2`. -/
def idxX : JetMultiIndex 2 2 := JetMultiIndex.single (by decide) 1

/-- Second time-derivative jet multi-index `(2, 0) : JetMultiIndex 2 2`. -/
def idxTT : JetMultiIndex 2 2 := ⟨![2, 0], by decide⟩

/-- Mixed derivative jet multi-index `(1, 1) : JetMultiIndex 2 2`. -/
def idxTX : JetMultiIndex 2 2 := ⟨![1, 1], by decide⟩

/-- Second spatial-derivative jet multi-index `(0, 2) : JetMultiIndex 2 2`. -/
def idxXX : JetMultiIndex 2 2 := ⟨![0, 2], by decide⟩

@[simp, grind =]
theorem idx0_val : idx0.1 = ![0, 0] := by
  change (JetMultiIndex.zero 2 2).1 = ![0, 0]
  rw [JetMultiIndex.zero_val]; ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem idxT_val : idxT.1 = ![1, 0] := by
  change (JetMultiIndex.single _ 0).1 = ![1, 0]
  rw [JetMultiIndex.single_val]; ext i; fin_cases i <;> simp

@[simp, grind =]
theorem idxX_val : idxX.1 = ![0, 1] := by
  change (JetMultiIndex.single _ 1).1 = ![0, 1]
  rw [JetMultiIndex.single_val]; ext i; fin_cases i <;> simp

@[simp, grind =] theorem idxTT_val : idxTT.1 = ![2, 0] := by rfl
@[simp, grind =] theorem idxTX_val : idxTX.1 = ![1, 1] := by rfl
@[simp, grind =] theorem idxXX_val : idxXX.1 = ![0, 2] := by rfl

private lemma idx_ne_of_val_ne {A B : JetMultiIndex 2 2} (h : A.1 0 ≠ B.1 0 ∨ A.1 1 ≠ B.1 1) :
    A ≠ B := by
  intro hAB
  rcases h with h0 | h1
  · exact h0 (congrArg (fun I : JetMultiIndex 2 2 ↦ I.1 0) hAB)
  · exact h1 (congrArg (fun I : JetMultiIndex 2 2 ↦ I.1 1) hAB)

private lemma idx0_ne_idxT : idx0 ≠ idxT :=
  idx_ne_of_val_ne (Or.inl (by simp [idx0_val, idxT_val]))

private lemma idx0_ne_idxX : idx0 ≠ idxX :=
  idx_ne_of_val_ne (Or.inr (by simp [idx0_val, idxX_val]))

private lemma idx0_ne_idxTT : idx0 ≠ idxTT :=
  idx_ne_of_val_ne (Or.inl (by simp [idx0_val, idxTT_val]))

private lemma idx0_ne_idxTX : idx0 ≠ idxTX :=
  idx_ne_of_val_ne (Or.inl (by simp [idx0_val, idxTX_val]))

private lemma idx0_ne_idxXX : idx0 ≠ idxXX :=
  idx_ne_of_val_ne (Or.inr (by simp [idx0_val, idxXX_val]))

private lemma idxT_ne_idxX : idxT ≠ idxX :=
  idx_ne_of_val_ne (Or.inl (by simp [idxT_val, idxX_val]))

private lemma idxT_ne_idxTT : idxT ≠ idxTT :=
  idx_ne_of_val_ne (Or.inl (by simp [idxT_val, idxTT_val]))

private lemma idxT_ne_idxTX : idxT ≠ idxTX :=
  idx_ne_of_val_ne (Or.inr (by simp [idxT_val, idxTX_val]))

private lemma idxT_ne_idxXX : idxT ≠ idxXX :=
  idx_ne_of_val_ne (Or.inl (by simp [idxT_val, idxXX_val]))

private lemma idxX_ne_idxTT : idxX ≠ idxTT :=
  idx_ne_of_val_ne (Or.inl (by simp [idxX_val, idxTT_val]))

private lemma idxX_ne_idxTX : idxX ≠ idxTX :=
  idx_ne_of_val_ne (Or.inl (by simp [idxX_val, idxTX_val]))

private lemma idxX_ne_idxXX : idxX ≠ idxXX :=
  idx_ne_of_val_ne (Or.inr (by simp [idxX_val, idxXX_val]))

private lemma idxTT_ne_idxTX : idxTT ≠ idxTX :=
  idx_ne_of_val_ne (Or.inl (by simp [idxTT_val, idxTX_val]))

private lemma idxTT_ne_idxXX : idxTT ≠ idxXX :=
  idx_ne_of_val_ne (Or.inl (by simp [idxTT_val, idxXX_val]))

private lemma idxTX_ne_idxXX : idxTX ≠ idxXX :=
  idx_ne_of_val_ne (Or.inl (by simp [idxTX_val, idxXX_val]))

/-- The six canonical multi-indices in `JetMultiIndex 2 2` have cardinality `6`, are pairwise
distinct, and exhaust `Finset.univ : Finset (JetMultiIndex 2 2)`. -/
theorem jetMultiIndex_2_2_univ :
    (Finset.univ : Finset (JetMultiIndex 2 2)) =
      {idx0, idxT, idxX, idxTT, idxTX, idxXX} ∧
      Fintype.card (JetMultiIndex 2 2) = 6 ∧
      [idx0, idxT, idxX, idxTT, idxTX, idxXX].Nodup := by
  have huniv :
      (Finset.univ : Finset (JetMultiIndex 2 2)) =
        {idx0, idxT, idxX, idxTT, idxTX, idxXX} := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsum : I.1 0 + I.1 1 ≤ 2 := by simpa [Fin.sum_univ_two] using I.2
    have h0 : I.1 0 ≤ 2 := Nat.le_trans (Nat.le_add_right _ _) hsum
    have h1 : I.1 1 ≤ 2 := Nat.le_trans (Nat.le_add_left _ _) hsum
    have hpair : I.1 = ![I.1 0, I.1 1] := by ext i; fin_cases i <;> rfl
    interval_cases h0v : I.1 0 <;> interval_cases h1v : I.1 1 <;> try omega
    · left; exact Subtype.ext (by rw [hpair, idx0_val])
    · right; right; left; exact Subtype.ext (by rw [hpair, idxX_val])
    · right; right; right; right; right; exact Subtype.ext (by rw [hpair, idxXX_val])
    · right; left; exact Subtype.ext (by rw [hpair, idxT_val])
    · right; right; right; right; left; exact Subtype.ext (by rw [hpair, idxTX_val])
    · right; right; right; left; exact Subtype.ext (by rw [hpair, idxTT_val])
  have hnodup : [idx0, idxT, idxX, idxTT, idxTX, idxXX].Nodup := by
    simp [List.nodup_cons, idx0_ne_idxT, idx0_ne_idxX, idx0_ne_idxTT, idx0_ne_idxTX,
      idx0_ne_idxXX, idxT_ne_idxX, idxT_ne_idxTT, idxT_ne_idxTX, idxT_ne_idxXX,
      idxX_ne_idxTT, idxX_ne_idxTX, idxX_ne_idxXX, idxTT_ne_idxTX, idxTT_ne_idxXX,
      idxTX_ne_idxXX]
  refine ⟨huniv, ?_, hnodup⟩
  have hcard : ({idx0, idxT, idxX, idxTT, idxTX, idxXX} : Finset (JetMultiIndex 2 2)).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [idx0_ne_idxT, idx0_ne_idxX, idx0_ne_idxTT, idx0_ne_idxTX, idx0_ne_idxXX,
      idxT_ne_idxX, idxT_ne_idxTT, idxT_ne_idxTX, idxT_ne_idxXX, idxX_ne_idxTT,
      idxX_ne_idxTX, idxX_ne_idxXX, idxTT_ne_idxTX, idxTT_ne_idxXX, idxTX_ne_idxXX]
  rw [← Finset.card_univ, huniv, hcard]

private lemma kdv_idx_orders :
    idx0.order = 0 ∧ idxT.order = 1 ∧ idxX.order = 1 ∧
      idxTT.order = 2 ∧ idxTX.order = 2 ∧ idxXX.order = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [JetMultiIndex.order_apply, Fin.sum_univ_two, idx0_val, idxT_val, idxX_val,
      idxTT_val, idxTX_val, idxXX_val]

private lemma kdv_multiIndexToList :
    multiIndexToList idx0.1 = [] ∧ multiIndexToList idxT.1 = [0] ∧
      multiIndexToList idxX.1 = [1] ∧ multiIndexToList idxTT.1 = [0, 0] ∧
      multiIndexToList idxTX.1 = [0, 1] ∧ multiIndexToList idxXX.1 = [1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [multiIndexToList_def, idx0_val]; decide
  · rw [multiIndexToList_def, idxT_val]; decide
  · rw [multiIndexToList_def, idxX_val]; decide
  · rw [multiIndexToList_def, idxTT_val]; decide
  · rw [multiIndexToList_def, idxTX_val]; decide
  · rw [multiIndexToList_def, idxXX_val]; decide

private lemma multiPartial_fin2 (I : Fin 2 → ℕ) (u : (Fin 2 → ℝ) → ℝ) :
    multiPartial I u = (dirDeriv 0)^[I 0] ((dirDeriv 1)^[I 1] u) := by
  rw [multiPartial_def, iteratedOp_def, Fin.foldr_succ, Fin.foldr_succ, Fin.foldr_zero]
  rfl

private lemma multiPartial_idx (u : (Fin 2 → ℝ) → ℝ) :
    multiPartial idx0.1 u = u ∧
      multiPartial idxT.1 u = dirDeriv 0 u ∧
      multiPartial idxX.1 u = dirDeriv 1 u ∧
      multiPartial idxTT.1 u = (dirDeriv 0)^[2] u ∧
      multiPartial idxXX.1 u = (dirDeriv 1)^[2] u := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [multiPartial_fin2, idx0_val, idxT_val, idxX_val, idxTT_val, idxXX_val]

private lemma multiPartial_idxTX (u : (Fin 2 → ℝ) → ℝ) :
    multiPartial idxTX.1 u = dirDeriv 0 (dirDeriv 1 u) := by
  simp [multiPartial_fin2, idxTX_val]

/-- Undamped Korteweg–De Vries second-order Lagrangian
`L₀ = (1/2) u_x u_t + u_x³ - (1/2) u_{xx}²` (`main.tex:1084`), with `0 = t` and `1 = x`. -/
noncomputable def kdvUndampedL : HigherOrderLagrangian 2 ℝ 2 :=
  fun q ↦ (1 / 2 : ℝ) * q.2.1 idxX * q.2.1 idxT + q.2.1 idxX ^ 3 -
    (1 / 2 : ℝ) * q.2.1 idxXX ^ 2

@[simp, grind =]
theorem kdvUndampedL_apply
    (q : (Fin 2 → ℝ) × (JetMultiIndex 2 2 → ℝ) × (Fin 2 → ℝ)) :
    kdvUndampedL q =
      (1 / 2 : ℝ) * q.2.1 idxX * q.2.1 idxT + q.2.1 idxX ^ 3 -
        (1 / 2 : ℝ) * q.2.1 idxXX ^ 2 := by rfl

/-- Dissipative Korteweg–De Vries Lagrangian `L = L₀ - γ₀(t, x) z^t - γ₁(t, x) z^x`
(`main.tex:1092-1093`). -/
noncomputable def dissipativeKdvL (γ : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    HigherOrderLagrangian 2 ℝ 2 :=
  fun q ↦ kdvUndampedL q - γ q.1 0 * q.2.2 0 - γ q.1 1 * q.2.2 1

@[simp, grind =]
theorem dissipativeKdvL_apply (γ : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (q : (Fin 2 → ℝ) × (JetMultiIndex 2 2 → ℝ) × (Fin 2 → ℝ)) :
    dissipativeKdvL γ q =
      (1 / 2 : ℝ) * q.2.1 idxX * q.2.1 idxT + q.2.1 idxX ^ 3 -
        (1 / 2 : ℝ) * q.2.1 idxXX ^ 2 - γ q.1 0 * q.2.2 0 - γ q.1 1 * q.2.2 1 := by rfl

theorem dissipativeKdvL_contDiff {γ : (Fin 2 → ℝ) → Fin 2 → ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (dissipativeKdvL γ) := by
  let E := (Fin 2 → ℝ) × (JetMultiIndex 2 2 → ℝ) × (Fin 2 → ℝ)
  have huT : ContDiff ℝ ∞ (fun q : E ↦ q.2.1 idxT) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetMultiIndex 2 2 ↦ ℝ) idxT).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have huX : ContDiff ℝ ∞ (fun q : E ↦ q.2.1 idxX) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetMultiIndex 2 2 ↦ ℝ) idxX).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have huXX : ContDiff ℝ ∞ (fun q : E ↦ q.2.1 idxXX) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetMultiIndex 2 2 ↦ ℝ) idxXX).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have hg0 : ContDiff ℝ ∞ (fun q : E ↦ γ q.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp hγ).comp
      contDiff_fst
  have hg1 : ContDiff ℝ ∞ (fun q : E ↦ γ q.1 1) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp hγ).comp
      contDiff_fst
  have hz0 : ContDiff ℝ ∞ (fun q : E ↦ q.2.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  have hz1 : ContDiff ℝ ∞ (fun q : E ↦ q.2.2 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  exact (((((contDiff_const.mul huX).mul huT).add (huX.pow 3)).sub
    (contDiff_const.mul (huXX.pow 2))).sub (hg0.mul hz0)).sub (hg1.mul hz1)

theorem kdvUndampedL_contDiff : ContDiff ℝ ∞ kdvUndampedL := by
  have hL : dissipativeKdvL (fun _ _ ↦ 0) = kdvUndampedL := by
    ext q; simp
  rw [← hL]
  exact dissipativeKdvL_contDiff contDiff_const

private lemma dissipativeKdvL_partialZHO (γ : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (p : JetSpace 2 ℝ 2) (ν : Fin 2) :
    partialZHO (dissipativeKdvL γ) p ν = -γ p.1 ν := by
  rw [partialZHO_apply]
  fin_cases ν
  · let c : ℝ := (1 / 2 : ℝ) * p.2.1 idxX * p.2.1 idxT + p.2.1 idxX ^ 3 -
        (1 / 2 : ℝ) * p.2.1 idxXX ^ 2 - γ p.1 1 * p.2.2 1 (JetMultiIndex.zero 2 2)
    have hfun : (fun s : ℝ ↦ dissipativeKdvL γ (p.1, p.2.1,
        Function.update (fun τ ↦ p.2.2 τ (JetMultiIndex.zero 2 2)) 0 s)) =
        fun s ↦ (-γ p.1 0) * s + c := by
      ext s; simp [c]; ring
    change deriv (fun s : ℝ ↦ dissipativeKdvL γ (p.1, p.2.1,
      Function.update (fun τ ↦ p.2.2 τ (JetMultiIndex.zero 2 2)) 0 s))
      (p.2.2 0 (JetMultiIndex.zero 2 2)) = _
    rw [hfun]; simp
  · let c : ℝ := (1 / 2 : ℝ) * p.2.1 idxX * p.2.1 idxT + p.2.1 idxX ^ 3 -
        (1 / 2 : ℝ) * p.2.1 idxXX ^ 2 - γ p.1 0 * p.2.2 0 (JetMultiIndex.zero 2 2)
    have hfun : (fun s : ℝ ↦ dissipativeKdvL γ (p.1, p.2.1,
        Function.update (fun τ ↦ p.2.2 τ (JetMultiIndex.zero 2 2)) 1 s)) =
        fun s ↦ (-γ p.1 1) * s + c := by
      ext s; simp [c]; ring
    change deriv (fun s : ℝ ↦ dissipativeKdvL γ (p.1, p.2.1,
      Function.update (fun τ ↦ p.2.2 τ (JetMultiIndex.zero 2 2)) 1 s))
      (p.2.2 1 (JetMultiIndex.zero 2 2)) = _
    rw [hfun]; simp

/-- Closed action dependence along any section `ρ` for `dissipativeKdvL γ` on open `D` holds iff
`∂_x γ_0 = ∂_t γ_1` on `D` (`main.tex:1095`). -/
theorem dissipativeKdvL_closedActionDependence_iff {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {γ : (Fin 2 → ℝ) → Fin 2 → ℝ} (hγ : DifferentiableOn ℝ γ D) (ρ : FieldSection 2 ℝ) :
    HasClosedActionDependenceAlongHO D (dissipativeKdvL γ) ρ ↔
      ∀ y ∈ D, dirDeriv 1 (fun q ↦ γ q 0) y = dirDeriv 0 (fun q ↦ γ q 1) y := by
  rw [hasClosedActionDependenceAlongHO_iff]
  have hd (y : Fin 2 → ℝ) (hy : y ∈ D) (i : Fin 2) :
      DifferentiableAt ℝ (fun q ↦ γ q i) y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).differentiableAt.comp y
      ((hγ.differentiableAt (hD.mem_nhds hy))))
  have hpz (ν : Fin 2) :
      (fun y ↦ partialZHO (dissipativeKdvL γ) (jetProlong 2 ρ y) ν) =
        fun y ↦ -(γ y ν) := by
    ext y; rw [dissipativeKdvL_partialZHO, jetProlong_fst]
  simp_rw [hpz]
  constructor
  · intro hcl y hy
    have heq := hcl y hy 0 1
    rw [dirDeriv_neg_at (hd y hy 0) 1, dirDeriv_neg_at (hd y hy 1) 0] at heq
    linarith
  · intro hcl y hy μ ν
    rw [dirDeriv_neg_at (hd y hy μ) ν, dirDeriv_neg_at (hd y hy ν) μ]
    fin_cases μ <;> fin_cases ν
    · rfl
    · exact congrArg Neg.neg (hcl y hy)
    · exact congrArg Neg.neg (hcl y hy).symm
    · rfl

private lemma dissipativeKdvL_partialUHO (γ : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (p : JetSpace 2 ℝ 2) :
    partialUHO (dissipativeKdvL γ) p idx0 = 0 ∧
      partialUHO (dissipativeKdvL γ) p idxT =
        ((1 / 2 : ℝ) * p.2.1 idxX) • ContinuousLinearMap.id ℝ ℝ ∧
      partialUHO (dissipativeKdvL γ) p idxX =
        ((1 / 2 : ℝ) * p.2.1 idxT + 3 * p.2.1 idxX ^ 2) • ContinuousLinearMap.id ℝ ℝ ∧
      partialUHO (dissipativeKdvL γ) p idxTT = 0 ∧
      partialUHO (dissipativeKdvL γ) p idxTX = 0 ∧
      partialUHO (dissipativeKdvL γ) p idxXX =
        (-p.2.1 idxXX) • ContinuousLinearMap.id ℝ ℝ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [partialUHO_apply]
    have hfun : (fun w : ℝ ↦ dissipativeKdvL γ (p.1, Function.update p.2.1 idx0 w,
        fun ν ↦ p.2.2 ν (JetMultiIndex.zero 2 2))) =
        Function.const ℝ (dissipativeKdvL γ (p.1, p.2.1,
          fun ν ↦ p.2.2 ν (JetMultiIndex.zero 2 2))) := by
      ext w
      simp [Function.update_of_ne idx0_ne_idxT.symm, Function.update_of_ne idx0_ne_idxX.symm,
        Function.update_of_ne idx0_ne_idxXX.symm]
    rw [hfun, fderiv_const]; rfl
  · rw [partialUHO_apply]
    let c : ℝ := p.2.1 idxX ^ 3 - (1 / 2 : ℝ) * p.2.1 idxXX ^ 2 -
      γ p.1 0 * p.2.2 0 (JetMultiIndex.zero 2 2) - γ p.1 1 * p.2.2 1 (JetMultiIndex.zero 2 2)
    have hfun : (fun w : ℝ ↦ dissipativeKdvL γ (p.1, Function.update p.2.1 idxT w,
        fun ν ↦ p.2.2 ν (JetMultiIndex.zero 2 2))) =
        fun w ↦ ((1 / 2 : ℝ) * p.2.1 idxX) * w + c := by
      ext w
      simp [c, Function.update_of_ne idxT_ne_idxX.symm, Function.update_of_ne idxT_ne_idxXX.symm]
      ring
    have hd : HasDerivAt (fun w : ℝ ↦ ((1 / 2 : ℝ) * p.2.1 idxX) * w + c)
        ((1 / 2 : ℝ) * p.2.1 idxX) (p.2.1 idxT) := by
      simpa using ((hasDerivAt_id (p.2.1 idxT)).const_mul ((1 / 2 : ℝ) * p.2.1 idxX)).add_const c
    rw [hfun, hd.hasFDerivAt.fderiv]; ext; simp
  · rw [partialUHO_apply]
    let c : ℝ := -(1 / 2 : ℝ) * p.2.1 idxXX ^ 2 -
      γ p.1 0 * p.2.2 0 (JetMultiIndex.zero 2 2) - γ p.1 1 * p.2.2 1 (JetMultiIndex.zero 2 2)
    have hfun : (fun w : ℝ ↦ dissipativeKdvL γ (p.1, Function.update p.2.1 idxX w,
        fun ν ↦ p.2.2 ν (JetMultiIndex.zero 2 2))) =
        fun w ↦ ((1 / 2 : ℝ) * p.2.1 idxT) * w + w ^ 3 + c := by
      ext w
      simp [c, Function.update_of_ne idxT_ne_idxX, Function.update_of_ne idxX_ne_idxXX.symm]
      ring
    have hd : HasDerivAt (fun w : ℝ ↦ ((1 / 2 : ℝ) * p.2.1 idxT) * w + w ^ 3 + c)
        ((1 / 2 : ℝ) * p.2.1 idxT + 3 * p.2.1 idxX ^ 2) (p.2.1 idxX) := by
      have h1 : HasDerivAt (fun w : ℝ ↦ ((1 / 2 : ℝ) * p.2.1 idxT) * w)
          ((1 / 2 : ℝ) * p.2.1 idxT) (p.2.1 idxX) := by
        simpa using (hasDerivAt_id (p.2.1 idxX)).const_mul ((1 / 2 : ℝ) * p.2.1 idxT)
      have h2 := hasDerivAt_pow 3 (p.2.1 idxX)
      convert (h1.add h2).add_const c using 1
    rw [hfun, hd.hasFDerivAt.fderiv]; ext; simp
  · rw [partialUHO_apply]
    have hfun : (fun w : ℝ ↦ dissipativeKdvL γ (p.1, Function.update p.2.1 idxTT w,
        fun ν ↦ p.2.2 ν (JetMultiIndex.zero 2 2))) =
        Function.const ℝ (dissipativeKdvL γ (p.1, p.2.1,
          fun ν ↦ p.2.2 ν (JetMultiIndex.zero 2 2))) := by
      ext w
      simp [Function.update_of_ne idxX_ne_idxTT, Function.update_of_ne idxT_ne_idxTT,
        Function.update_of_ne idxTT_ne_idxXX.symm]
    rw [hfun, fderiv_const]; rfl
  · rw [partialUHO_apply]
    have hfun : (fun w : ℝ ↦ dissipativeKdvL γ (p.1, Function.update p.2.1 idxTX w,
        fun ν ↦ p.2.2 ν (JetMultiIndex.zero 2 2))) =
        Function.const ℝ (dissipativeKdvL γ (p.1, p.2.1,
          fun ν ↦ p.2.2 ν (JetMultiIndex.zero 2 2))) := by
      ext w
      simp [Function.update_of_ne idxX_ne_idxTX, Function.update_of_ne idxT_ne_idxTX,
        Function.update_of_ne idxTX_ne_idxXX.symm]
    rw [hfun, fderiv_const]; rfl
  · rw [partialUHO_apply]
    let c : ℝ := (1 / 2 : ℝ) * p.2.1 idxX * p.2.1 idxT + p.2.1 idxX ^ 3 -
      γ p.1 0 * p.2.2 0 (JetMultiIndex.zero 2 2) - γ p.1 1 * p.2.2 1 (JetMultiIndex.zero 2 2)
    have hfun : (fun w : ℝ ↦ dissipativeKdvL γ (p.1, Function.update p.2.1 idxXX w,
        fun ν ↦ p.2.2 ν (JetMultiIndex.zero 2 2))) =
        fun w ↦ -(1 / 2 : ℝ) * w ^ 2 + c := by
      ext w
      simp [c, Function.update_of_ne idxX_ne_idxXX, Function.update_of_ne idxT_ne_idxXX]
      ring
    have hd : HasDerivAt (fun w : ℝ ↦ -(1 / 2 : ℝ) * w ^ 2 + c)
        (-p.2.1 idxXX) (p.2.1 idxXX) := by
      convert ((hasDerivAt_pow 2 (p.2.1 idxXX)).const_mul (-(1 / 2 : ℝ))).add_const c using 1
      ring
    rw [hfun, hd.hasFDerivAt.fderiv]; ext; simp

private lemma totalDeriv_comp_linear {k : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Fin 2) (A : JetSpace 2 ℝ k →L[ℝ] G) (f : G → F) (p : JetSpace 2 ℝ (k + 1))
    (hf : DifferentiableAt ℝ f (A (jetProj (Nat.le_succ k) p))) :
    totalDeriv μ (fun q ↦ f (A q)) p =
      fderiv ℝ f (A (jetProj (Nat.le_succ k) p)) (A (totalTangent μ p)) := by
  rw [totalDeriv_apply]
  have hcomp : HasFDerivAt (f ∘ A) ((fderiv ℝ f (A (jetProj (Nat.le_succ k) p))).comp A)
      (jetProj (Nat.le_succ k) p) :=
    hf.hasFDerivAt.comp (jetProj (Nat.le_succ k) p) A.hasFDerivAt
  change fderiv ℝ (f ∘ A) (jetProj (Nat.le_succ k) p) (totalTangent μ p) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]

private lemma totalDeriv_coordU {k : ℕ} (I : JetMultiIndex 2 k) (μ : Fin 2)
    (p : JetSpace 2 ℝ (k + 1)) :
    totalDeriv μ (fun q : JetSpace 2 ℝ k ↦ q.2.1 I) p = p.2.1 (I.step μ) := by
  let A : JetSpace 2 ℝ k →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetMultiIndex 2 k ↦ ℝ) I).comp
      (ContinuousLinearMap.fst ℝ (JetMultiIndex 2 k → ℝ) (Fin 2 → JetMultiIndex 2 k → ℝ) |>.comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  rw [totalDeriv_apply]
  change fderiv ℝ A (jetProj (Nat.le_succ k) p) (totalTangent μ p) = _
  rw [A.fderiv, totalTangent_apply]
  rfl

private lemma contDiff_coordU {k : ℕ} (I : JetMultiIndex 2 k) :
    ContDiff ℝ ∞ (fun q : JetSpace 2 ℝ k ↦ q.2.1 I) := by
  let A : JetSpace 2 ℝ k →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetMultiIndex 2 k ↦ ℝ) I).comp
      (ContinuousLinearMap.fst ℝ (JetMultiIndex 2 k → ℝ) (Fin 2 → JetMultiIndex 2 k → ℝ) |>.comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  have hA : (fun q : JetSpace 2 ℝ k ↦ q.2.1 I) = A := rfl
  rw [hA]
  exact A.contDiff

private lemma jetProj_fst_eq {k l : ℕ} (hkl : k ≤ l) (p : JetSpace 2 ℝ l) :
    (jetProj hkl p).1 = p.1 := by rw [jetProj_apply]

private lemma jetProj_u_eq {k l : ℕ} (hkl : k ≤ l) (p : JetSpace 2 ℝ l) (I : JetMultiIndex 2 k) :
    (jetProj hkl p).2.1 I = p.2.1 (I.mono hkl) := by rw [jetProj_apply]

private lemma jetProj_self {k : ℕ} (hk : k ≤ k) (p : JetSpace 2 ℝ k) :
    jetProj hk p = p := by
  rw [jetProj_apply]
  ext1
  · rfl
  · ext1
    · funext I
      exact congrArg p.2.1 (Subtype.ext (JetMultiIndex.mono_val hk I))
    · funext ν I
      exact congrArg (p.2.2 ν) (Subtype.ext (JetMultiIndex.mono_val hk I))

private lemma totalDeriv_comp_fst {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin 2) (f : (Fin 2 → ℝ) → F) (p : JetSpace 2 ℝ (k + 1))
    (hf : DifferentiableAt ℝ f p.1) :
    totalDeriv μ (fun q : JetSpace 2 ℝ k ↦ f q.1) p = dirDeriv μ f p.1 := by
  let Fst : JetSpace 2 ℝ k →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _
  have h1 : (jetProj (Nat.le_succ k) p).1 = p.1 := jetProj_fst_eq (Nat.le_succ k) p
  have hf' : DifferentiableAt ℝ f (Fst (jetProj (Nat.le_succ k) p)) := by
    simpa [Fst, h1] using hf
  have hcomp : (fun q : JetSpace 2 ℝ k ↦ f q.1) = fun q ↦ f (Fst q) := rfl
  rw [hcomp, totalDeriv_comp_linear μ Fst f p hf']
  simp [Fst, totalTangent_apply, dirDeriv_apply]

private lemma totalDeriv_smul_id_clm {k : ℕ} (μ : Fin 2) (g : JetSpace 2 ℝ k → ℝ)
    (p : JetSpace 2 ℝ (k + 1)) :
    totalDeriv μ (fun q ↦ g q • ContinuousLinearMap.id ℝ ℝ) p =
      totalDeriv μ g p • ContinuousLinearMap.id ℝ ℝ := by
  rw [totalDeriv_apply, totalDeriv_apply]
  by_cases hg : DifferentiableAt ℝ g (jetProj (Nat.le_succ k) p)
  · rw [(hg.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv]; rfl
  · have hng : ¬ DifferentiableAt ℝ (fun q ↦ g q • ContinuousLinearMap.id ℝ ℝ)
        (jetProj (Nat.le_succ k) p) := by
      intro hF
      exact hg (by simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp _ hF)
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hng]
    simp

private lemma herglotzOp_smul_id_clm {k : ℕ} (hk : 2 ≤ k + 1)
    (L : HigherOrderLagrangian 2 ℝ 2) (μ : Fin 2) (g : JetSpace 2 ℝ k → ℝ)
    (p : JetSpace 2 ℝ (k + 1)) :
    herglotzOp hk L μ (fun q ↦ g q • ContinuousLinearMap.id ℝ ℝ) p =
      herglotzOp hk L μ g p • ContinuousLinearMap.id ℝ ℝ := by
  rw [herglotzOp_apply, herglotzOp_apply, totalDeriv_smul_id_clm, smul_smul, ← sub_smul,
    smul_eq_mul]

private lemma herglotzOpList_nil_eq {r k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : HigherOrderLagrangian 2 ℝ r) (hk : r ≤ k + 1)
    (G : JetSpace 2 ℝ k → F) :
    herglotzOpList L ([] : List (Fin 2)) hk G = G := by
  ext p
  rw [herglotzOpList_nil, jetProj_self]

private lemma herglotzOpList_zero {idxs : List (Fin 2)} {k : ℕ} (hk : 2 ≤ k + 1)
    (L : HigherOrderLagrangian 2 ℝ 2) (p : JetSpace 2 ℝ (k + idxs.length)) :
    herglotzOpList L idxs hk (0 : JetSpace 2 ℝ k → (ℝ →L[ℝ] ℝ)) p = 0 := by
  induction idxs with
  | nil => rw [herglotzOpList_nil]; rfl
  | cons μ rest ih =>
    rw [herglotzOpList_cons]
    have ih' : herglotzOpList L rest hk (0 : JetSpace 2 ℝ k → (ℝ →L[ℝ] ℝ)) = 0 :=
      funext fun q ↦ ih q
    have hzero : (0 : JetSpace 2 ℝ (k + rest.length) → (ℝ →L[ℝ] ℝ)) = Function.const _ 0 := rfl
    rw [ih', herglotzOp_apply, totalDeriv_apply, hzero, fderiv_const]
    simp

private lemma iteratedHerglotzOp_eq_of_list {r : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : HigherOrderLagrangian 2 ℝ r) (I : JetMultiIndex 2 r)
    (G : JetSpace 2 ℝ r → F) (hlen : r + (multiIndexToList I.1).length ≤ 2 * r)
    {idxs : List (Fin 2)} (hl : multiIndexToList I.1 = idxs)
    (ρ : FieldSection 2 ℝ) (y : Fin 2 → ℝ) :
    iteratedHerglotzOp L I G hlen (jetProlong (2 * r) ρ y) =
      herglotzOpList L idxs (Nat.le_succ r) G (jetProlong (r + idxs.length) ρ y) := by
  rw [iteratedHerglotzOp_apply, jetProj_jetProlong]
  subst hl
  rfl

private lemma step_idxT_x :
    idxT.step 0 = idxTT.mono (Nat.le_succ 2) ∧ idxT.step 1 = idxTX.mono (Nat.le_succ 2) := by
  constructor <;> apply Subtype.ext <;> ext i <;> fin_cases i <;>
    simp [JetMultiIndex.step_val, JetMultiIndex.mono_val, idxT_val, idxTT_val, idxTX_val]

private lemma step_idxX_tx :
    idxX.step 0 = idxTX.mono (Nat.le_succ 2) ∧ idxX.step 1 = idxXX.mono (Nat.le_succ 2) := by
  constructor <;> apply Subtype.ext <;> ext i <;> fin_cases i <;>
    simp [JetMultiIndex.step_val, JetMultiIndex.mono_val, idxX_val, idxTX_val, idxXX_val]

private lemma step_mono_2_3 : (idxXX.step 1 : JetMultiIndex 2 3).1 = ![0, 3] := by
  ext i
  rw [JetMultiIndex.step_val, idxXX_val]
  fin_cases i <;> decide

private lemma step_mono_3_4 :
    ((idxXX.step 1).step 1 : JetMultiIndex 2 4).1 = ![0, 4] := by
  ext i
  rw [JetMultiIndex.step_val, JetMultiIndex.step_val, idxXX_val]
  fin_cases i <;> decide

private lemma multiPartial_idx3_x (u : (Fin 2 → ℝ) → ℝ) :
    multiPartial (idxXX.step 1).1 u = (dirDeriv 1)^[3] u := by
  simp only [multiPartial_fin2, step_mono_2_3]; rfl

private lemma multiPartial_idx4_x (u : (Fin 2 → ℝ) → ℝ) :
    multiPartial ((idxXX.step 1).step 1).1 u = (dirDeriv 1)^[4] u := by
  simp only [multiPartial_fin2, step_mono_3_4]; rfl

private lemma dirDeriv_comm_on {D : Set (Fin 2 → ℝ)} (hD : IsOpen D) {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u D) {y : Fin 2 → ℝ} (hy : y ∈ D) :
    dirDeriv 0 (dirDeriv 1 u) y = dirDeriv 1 (dirDeriv 0 u) y := by
  have hux : ContDiffAt ℝ 2 u y := hu.contDiffAt (hD.mem_nhds hy)
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hux.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd (σ τ : Fin 2) :
      dirDeriv σ (dirDeriv τ u) y = fderiv ℝ (fderiv ℝ u) y (Pi.single σ 1) (Pi.single τ 1) := by
    have hev : dirDeriv τ u = ⇑(ContinuousLinearMap.apply ℝ ℝ (Pi.single τ 1)) ∘ fderiv ℝ u := by
      ext q; rw [dirDeriv_apply, Function.comp_apply, apply_apply]
    rw [hev, dirDeriv_apply,
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single τ 1)).hasFDerivAt.comp y hdf.hasFDerivAt).fderiv]
    rfl
  rw [hd 0 1, hd 1 0]
  exact (hux.isSymmSndFDerivAt (by simp)).eq (Pi.single 0 1) (Pi.single 1 1)

private lemma kdv_jetProlong_diff {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ 4 u D) {y : Fin 2 → ℝ} (hy : y ∈ D) :
    dirDeriv 0 (dirDeriv 1 u) y = dirDeriv 1 (dirDeriv 0 u) y :=
  dirDeriv_comm_on hD (hu.of_le (by norm_cast)) hy

/-- Exact higher-order Herglotz field equation for `dissipativeKdvL γ` (`main.tex:1099-1102`,
corrected for the product-rule derivative `∂_x γ_x`): for `C⁴` `u` and `C²` `γ` on open `D`,
`IsHigherOrderHerglotzFieldSolution D (dissipativeKdvL γ) (u, ζ)` holds iff
`∂_t ∂_x u + (1/2)(γ₁ ∂_t u + γ₀ ∂_x u) + 6 ∂_x u ∂_x² u + 3 γ₁ (∂_x u)² + ∂_x⁴ u +
2 γ₁ ∂_x³ u + (∂_x γ₁ + γ₁²) ∂_x² u = 0`. -/
theorem dissipativeKdvL_herglotz_iff {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {γ : (Fin 2 → ℝ) → Fin 2 → ℝ} (hγ : ContDiffOn ℝ 2 γ D)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ 4 u D) (ζ : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    IsHigherOrderHerglotzFieldSolution D (dissipativeKdvL γ) (u, ζ) ↔
      ∀ y ∈ D,
        dirDeriv 0 (dirDeriv 1 u) y +
          (1 / 2 : ℝ) * (γ y 1 * dirDeriv 0 u y + γ y 0 * dirDeriv 1 u y) +
          6 * dirDeriv 1 u y * ((dirDeriv 1)^[2] u y) + 3 * γ y 1 * (dirDeriv 1 u y) ^ 2 +
          ((dirDeriv 1)^[4] u y) + 2 * γ y 1 * ((dirDeriv 1)^[3] u y) +
          (dirDeriv 1 (fun q ↦ γ q 1) y + (γ y 1) ^ 2) * ((dirDeriv 1)^[2] u y) = 0 := by
  rw [isHigherOrderHerglotzFieldSolution_iff]
  have hsum_eval (y : Fin 2 → ℝ) (hy : y ∈ D) :
      (∑ I : JetMultiIndex 2 2,
        ((-1 : ℝ) ^ I.order) •
          iteratedHerglotzOp (dissipativeKdvL γ) I
            (fun p ↦ partialUHO (dissipativeKdvL γ) p I) (jetMultiIndex_len_le I)
            (jetProlong 4 (u, ζ) y)) =
        -(dirDeriv 0 (dirDeriv 1 u) y +
          (1 / 2 : ℝ) * (γ y 1 * dirDeriv 0 u y + γ y 0 * dirDeriv 1 u y) +
          6 * dirDeriv 1 u y * ((dirDeriv 1)^[2] u y) + 3 * γ y 1 * (dirDeriv 1 u y) ^ 2 +
          ((dirDeriv 1)^[4] u y) + 2 * γ y 1 * ((dirDeriv 1)^[3] u y) +
          (dirDeriv 1 (fun q ↦ γ q 1) y + (γ y 1) ^ 2) * ((dirDeriv 1)^[2] u y)) •
          ContinuousLinearMap.id ℝ ℝ := by
    have huniv := jetMultiIndex_2_2_univ.1
    rw [huniv]
    have hnot : idx0 ∉ ({idxT, idxX, idxTT, idxTX, idxXX} : Finset (JetMultiIndex 2 2)) := by
      simp [idx0_ne_idxT, idx0_ne_idxX, idx0_ne_idxTT, idx0_ne_idxTX, idx0_ne_idxXX]
    have hnot1 : idxT ∉ ({idxX, idxTT, idxTX, idxXX} : Finset (JetMultiIndex 2 2)) := by
      simp [idxT_ne_idxX, idxT_ne_idxTT, idxT_ne_idxTX, idxT_ne_idxXX]
    have hnot2 : idxX ∉ ({idxTT, idxTX, idxXX} : Finset (JetMultiIndex 2 2)) := by
      simp [idxX_ne_idxTT, idxX_ne_idxTX, idxX_ne_idxXX]
    have hnot3 : idxTT ∉ ({idxTX, idxXX} : Finset (JetMultiIndex 2 2)) := by
      simp [idxTT_ne_idxTX, idxTT_ne_idxXX]
    have hnot4 : idxTX ∉ ({idxXX} : Finset (JetMultiIndex 2 2)) := by
      simp [idxTX_ne_idxXX]
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      Finset.sum_insert hnot3, Finset.sum_insert hnot4, Finset.sum_singleton]
    have ho := kdv_idx_orders
    have hl := kdv_multiIndexToList
    have h0_term :
        iteratedHerglotzOp (dissipativeKdvL γ) idx0
          (fun p ↦ partialUHO (dissipativeKdvL γ) p idx0) (jetMultiIndex_len_le idx0)
          (jetProlong 4 (u, ζ) y) = 0 := by
      rw [iteratedHerglotzOp_eq_of_list _ _ _ _ hl.1, herglotzOpList_nil_eq,
        (dissipativeKdvL_partialUHO γ _).1]
    have hTT_term :
        iteratedHerglotzOp (dissipativeKdvL γ) idxTT
          (fun p ↦ partialUHO (dissipativeKdvL γ) p idxTT) (jetMultiIndex_len_le idxTT)
          (jetProlong 4 (u, ζ) y) = 0 := by
      have hfn : (fun p : JetSpace 2 ℝ 2 ↦ partialUHO (dissipativeKdvL γ) p idxTT) = 0 :=
        funext fun p ↦ (dissipativeKdvL_partialUHO γ p).2.2.2.1
      rw [hfn, iteratedHerglotzOp_eq_of_list _ _ _ _ hl.2.2.2.1, herglotzOpList_zero]
    have hTX_term :
        iteratedHerglotzOp (dissipativeKdvL γ) idxTX
          (fun p ↦ partialUHO (dissipativeKdvL γ) p idxTX) (jetMultiIndex_len_le idxTX)
          (jetProlong 4 (u, ζ) y) = 0 := by
      have hfn : (fun p : JetSpace 2 ℝ 2 ↦ partialUHO (dissipativeKdvL γ) p idxTX) = 0 :=
        funext fun p ↦ (dissipativeKdvL_partialUHO γ p).2.2.2.2.1
      rw [hfn, iteratedHerglotzOp_eq_of_list _ _ _ _ hl.2.2.2.2.1, herglotzOpList_zero]
    have hT_term :
        iteratedHerglotzOp (dissipativeKdvL γ) idxT
          (fun p ↦ partialUHO (dissipativeKdvL γ) p idxT) (jetMultiIndex_len_le idxT)
          (jetProlong 4 (u, ζ) y) =
          ((1 / 2 : ℝ) * dirDeriv 0 (dirDeriv 1 u) y + (1 / 2 : ℝ) * γ y 0 * dirDeriv 1 u y) •
            ContinuousLinearMap.id ℝ ℝ := by
      let gT : JetSpace 2 ℝ 2 → ℝ := fun p ↦ (1 / 2 : ℝ) * p.2.1 idxX
      have hgT_fn : (fun p : JetSpace 2 ℝ 2 ↦ partialUHO (dissipativeKdvL γ) p idxT) =
          fun p ↦ gT p • ContinuousLinearMap.id ℝ ℝ :=
        funext fun p ↦ (dissipativeKdvL_partialUHO γ p).2.1
      rw [hgT_fn, iteratedHerglotzOp_eq_of_list _ _ _ _ hl.2.1, herglotzOpList_cons,
        herglotzOpList_nil_eq, jetProj_jetProlong]
      dsimp only [List.length_nil, Nat.add_zero]
      rw [herglotzOp_smul_id_clm, herglotzOp_apply]
      simp only [jetProj_jetProlong]
      congr 1
      have hgT_def : gT = (1 / 2 : ℝ) • fun p : JetSpace 2 ℝ 2 ↦ p.2.1 idxX := rfl
      have hlin : ContDiff ℝ ∞ (fun p : JetSpace 2 ℝ 2 ↦ p.2.1 idxX) := contDiff_coordU idxX
      have htd : totalDeriv 0 gT (jetProlong (2 + 1) (u, ζ) y) =
          (1 / 2 : ℝ) * dirDeriv 0 (dirDeriv 1 u) y := by
        rw [totalDeriv_apply, hgT_def, fderiv_const_smul (hlin.differentiable (by simp) _),
          smul_apply, smul_eq_mul, ← totalDeriv_apply, totalDeriv_coordU, jetProlong_u]
        have hstep : (idxX.step 0).1 = idxTX.1 := by
          rw [congrArg Subtype.val step_idxX_tx.1, JetMultiIndex.mono_val]
        rw [hstep, multiPartial_idxTX]
      have hgT_val : gT (jetProlong 2 (u, ζ) y) = (1 / 2 : ℝ) * dirDeriv 1 u y := by
        dsimp [gT]
        rw [jetProlong_u, (multiPartial_idx u).2.2.1]
      rw [htd, dissipativeKdvL_partialZHO, jetProlong_fst, hgT_val]
      ring
    have hX_term :
        iteratedHerglotzOp (dissipativeKdvL γ) idxX
          (fun p ↦ partialUHO (dissipativeKdvL γ) p idxX) (jetMultiIndex_len_le idxX)
          (jetProlong 4 (u, ζ) y) =
          ((1 / 2 : ℝ) * dirDeriv 1 (dirDeriv 0 u) y +
            6 * dirDeriv 1 u y * ((dirDeriv 1)^[2] u y) +
            γ y 1 * ((1 / 2 : ℝ) * dirDeriv 0 u y + 3 * (dirDeriv 1 u y) ^ 2)) •
            ContinuousLinearMap.id ℝ ℝ := by
      let gX : JetSpace 2 ℝ 2 → ℝ := fun p ↦ (1 / 2 : ℝ) * p.2.1 idxT + 3 * p.2.1 idxX ^ 2
      have hgX_fn : (fun p : JetSpace 2 ℝ 2 ↦ partialUHO (dissipativeKdvL γ) p idxX) =
          fun p ↦ gX p • ContinuousLinearMap.id ℝ ℝ :=
        funext fun p ↦ (dissipativeKdvL_partialUHO γ p).2.2.1
      rw [hgX_fn, iteratedHerglotzOp_eq_of_list _ _ _ _ hl.2.2.1, herglotzOpList_cons,
        herglotzOpList_nil_eq, jetProj_jetProlong]
      dsimp only [List.length_nil, Nat.add_zero]
      rw [herglotzOp_smul_id_clm, herglotzOp_apply]
      simp only [jetProj_jetProlong]
      congr 1
      let p2 : JetSpace 2 ℝ 2 := jetProlong 2 (u, ζ) y
      let p3 : JetSpace 2 ℝ 3 := jetProlong 3 (u, ζ) y
      have hp2 : p2 = jetProj (Nat.le_succ 2) p3 :=
        (jetProj_jetProlong (Nat.le_succ 2) (u, ζ) y).symm
      have hcoordT : DifferentiableAt ℝ (fun p : JetSpace 2 ℝ 2 ↦ p.2.1 idxT) p2 :=
        (contDiff_coordU idxT).differentiable (by simp) p2
      have hcoordX : DifferentiableAt ℝ (fun p : JetSpace 2 ℝ 2 ↦ p.2.1 idxX) p2 :=
        (contDiff_coordU idxX).differentiable (by simp) p2
      have htd_gX : totalDeriv 1 gX (jetProlong (2 + 1) (u, ζ) y) =
          (1 / 2 : ℝ) * dirDeriv 1 (dirDeriv 0 u) y +
            6 * dirDeriv 1 u y * ((dirDeriv 1)^[2] u y) := by
        rw [totalDeriv_apply, jetProj_jetProlong]
        have hpow_fd : HasFDerivAt (fun p : JetSpace 2 ℝ 2 ↦ 3 * p.2.1 idxX ^ 2)
            ((3 * (2 * p2.2.1 idxX)) •
              fderiv ℝ (fun p : JetSpace 2 ℝ 2 ↦ p.2.1 idxX) p2) p2 :=
          ((hcoordX.hasFDerivAt.pow 2).const_mul 3).congr_fderiv
            (ContinuousLinearMap.ext fun v ↦ by simp; ring)
        have hlin_fd := (hcoordT.hasFDerivAt.const_mul (1 / 2 : ℝ)).add hpow_fd
        change fderiv ℝ ((fun p ↦ (1 / 2 : ℝ) * p.2.1 idxT) +
            fun p ↦ 3 * p.2.1 idxX ^ 2) p2 (totalTangent 1 p3) = _
        rw [hlin_fd.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
        rw [hp2, ← totalDeriv_apply, ← totalDeriv_apply, totalDeriv_coordU, totalDeriv_coordU,
          jetProlong_u, jetProlong_u, ← hp2, jetProlong_u]
        have hT1 : (idxT.step 1).1 = idxTX.1 := by
          rw [congrArg Subtype.val step_idxT_x.2, JetMultiIndex.mono_val]
        have hX1 : (idxX.step 1).1 = idxXX.1 := by
          rw [congrArg Subtype.val step_idxX_tx.2, JetMultiIndex.mono_val]
        rw [hT1, hX1, multiPartial_idxTX, (multiPartial_idx u).2.2.2.2,
          (multiPartial_idx u).2.2.1, kdv_jetProlong_diff hD hu hy]
        ring
      have hgX_val : gX p2 = (1 / 2 : ℝ) * dirDeriv 0 u y + 3 * (dirDeriv 1 u y) ^ 2 := by
        dsimp [gX, p2]
        rw [jetProlong_u, jetProlong_u, (multiPartial_idx u).2.1, (multiPartial_idx u).2.2.1]
      rw [htd_gX, dissipativeKdvL_partialZHO, jetProlong_fst, hgX_val]
      ring
    have hXX_term :
        iteratedHerglotzOp (dissipativeKdvL γ) idxXX
          (fun p ↦ partialUHO (dissipativeKdvL γ) p idxXX) (jetMultiIndex_len_le idxXX)
          (jetProlong 4 (u, ζ) y) =
          (-((dirDeriv 1)^[4] u y) - 2 * γ y 1 * ((dirDeriv 1)^[3] u y) -
            (dirDeriv 1 (fun q ↦ γ q 1) y + (γ y 1) ^ 2) * ((dirDeriv 1)^[2] u y)) •
            ContinuousLinearMap.id ℝ ℝ := by
      let g0 : JetSpace 2 ℝ 2 → ℝ := fun p ↦ -p.2.1 idxXX
      have hg0_fn : (fun p : JetSpace 2 ℝ 2 ↦ partialUHO (dissipativeKdvL γ) p idxXX) =
          fun p ↦ g0 p • ContinuousLinearMap.id ℝ ℝ :=
        funext fun p ↦ (dissipativeKdvL_partialUHO γ p).2.2.2.2.2
      rw [hg0_fn, iteratedHerglotzOp_eq_of_list _ _ _ _ hl.2.2.2.2.2, herglotzOpList_cons,
        jetProj_jetProlong]
      have hinner_eq :
          herglotzOpList (dissipativeKdvL γ) [1] (Nat.le_succ 2)
              (fun p ↦ g0 p • ContinuousLinearMap.id ℝ ℝ) =
            fun p : JetSpace 2 ℝ (2 + ([1] : List (Fin 2)).length) ↦
              (-p.2.1 (idxXX.step 1) + γ p.1 1 * (-p.2.1 (idxXX.mono (Nat.le_succ 2)))) •
                ContinuousLinearMap.id ℝ ℝ := by
        funext p
        rw [herglotzOpList_cons, herglotzOpList_nil_eq, jetProj_self]
        let p' : JetSpace 2 ℝ (2 + 1) := p
        change herglotzOp (Nat.le_succ 2) (dissipativeKdvL γ) 1
            (fun q ↦ g0 q • ContinuousLinearMap.id ℝ ℝ) p' = _
        rw [herglotzOp_smul_id_clm, herglotzOp_apply]
        congr 1
        have htd : totalDeriv 1 g0 p' = -p'.2.1 (idxXX.step 1) := by
          rw [totalDeriv_apply]
          have hg0_def : g0 = -fun q : JetSpace 2 ℝ 2 ↦ q.2.1 idxXX := rfl
          rw [hg0_def, fderiv_neg, neg_apply, ← totalDeriv_apply, totalDeriv_coordU]
        rw [htd, dissipativeKdvL_partialZHO, jetProj_fst_eq]
        dsimp [g0, p']
        rw [jetProj_u_eq]
        ring
      rw [hinner_eq]
      dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
      rw [herglotzOp_smul_id_clm, herglotzOp_apply]
      simp only [jetProj_jetProlong]
      congr 1
      let g1 : JetSpace 2 ℝ 3 → ℝ :=
        fun p ↦ -p.2.1 (idxXX.step 1) + γ p.1 1 * (-p.2.1 (idxXX.mono (Nat.le_succ 2)))
      let p4 : JetSpace 2 ℝ 4 := jetProlong 4 (u, ζ) y
      let p3 : JetSpace 2 ℝ 3 := jetProlong 3 (u, ζ) y
      have hp3_proj : jetProj (Nat.le_succ 3) p4 = p3 :=
        jetProj_jetProlong (Nat.le_succ 3) (u, ζ) y
      have hγ1_diff : DifferentiableAt ℝ (fun q : JetSpace 2 ℝ 3 ↦ γ q.1 1) p3 := by
        have hγ1 : DifferentiableAt ℝ (fun x : Fin 2 → ℝ ↦ γ x 1) p3.1 :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt.comp
            p3.1 ((hγ.differentiableOn (by norm_num)).differentiableAt
              (hD.mem_nhds (by simpa [p3] using hy))))
        exact hγ1.comp p3 differentiableAt_fst
      have hcoord3 : DifferentiableAt ℝ (fun q : JetSpace 2 ℝ 3 ↦ q.2.1 (idxXX.step 1)) p3 :=
        (contDiff_coordU (idxXX.step 1 : JetMultiIndex 2 3)).differentiable (by simp) p3
      have hcoord2 : DifferentiableAt ℝ
          (fun q : JetSpace 2 ℝ 3 ↦ -q.2.1 (idxXX.mono (Nat.le_succ 2))) p3 :=
        ((contDiff_coordU (idxXX.mono (Nat.le_succ 2))).differentiable (by simp) p3).fun_neg
      have htd_g1 : totalDeriv 1 g1 p4 =
          -((dirDeriv 1)^[4] u y) - dirDeriv 1 (fun q ↦ γ q 1) y * ((dirDeriv 1)^[2] u y) -
            γ y 1 * ((dirDeriv 1)^[3] u y) := by
        rw [totalDeriv_apply, hp3_proj]
        change fderiv ℝ ((fun q ↦ -q.2.1 (idxXX.step 1)) +
            ((fun q ↦ γ q.1 1) * fun q ↦ -q.2.1 (idxXX.mono (Nat.le_succ 2)))) p3
            (totalTangent 1 p4) = _
        rw [fderiv_add hcoord3.fun_neg (hγ1_diff.mul hcoord2), add_apply,
          fderiv_fun_neg, neg_apply, fderiv_mul hγ1_diff hcoord2, add_apply,
          smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        have htd1 : fderiv ℝ (fun q : JetSpace 2 ℝ 3 ↦ q.2.1 (idxXX.step 1)) p3
            (totalTangent 1 p4) = (dirDeriv 1)^[4] u y := by
          rw [← hp3_proj, ← totalDeriv_apply, totalDeriv_coordU, jetProlong_u, multiPartial_idx4_x]
        have htd_γ : fderiv ℝ (fun q : JetSpace 2 ℝ 3 ↦ γ q.1 1) p3 (totalTangent 1 p4) =
            dirDeriv 1 (fun x ↦ γ x 1) y := by
          have hγ1 : DifferentiableAt ℝ (fun x : Fin 2 → ℝ ↦ γ x 1) p4.1 :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
              1).differentiableAt.comp p4.1 ((hγ.differentiableOn (by norm_num)).differentiableAt
                (hD.mem_nhds (by simpa [p4] using hy))))
          rw [← hp3_proj, ← totalDeriv_apply, totalDeriv_comp_fst 1 (fun x ↦ γ x 1) p4 hγ1,
            jetProlong_fst]
        have htd2 : fderiv ℝ (fun q : JetSpace 2 ℝ 3 ↦ -q.2.1 (idxXX.mono (Nat.le_succ 2))) p3
            (totalTangent 1 p4) = -((dirDeriv 1)^[3] u y) := by
          rw [fderiv_fun_neg, neg_apply, ← hp3_proj, ← totalDeriv_apply, totalDeriv_coordU,
            jetProlong_u]
          have hmono_step : ((idxXX.mono (Nat.le_succ 2)).step 1 : JetMultiIndex 2 4).1 =
              (idxXX.step 1).1 := by
            ext i; fin_cases i <;> simp [JetMultiIndex.step_val, JetMultiIndex.mono_val, idxXX_val]
          rw [hmono_step, multiPartial_idx3_x]
        have h2 : p3.2.1 (idxXX.mono (Nat.le_succ 2)) = (dirDeriv 1)^[2] u y := by
          rw [jetProlong_u, JetMultiIndex.mono_val, (multiPartial_idx u).2.2.2.2]
        rw [htd1, htd_γ, htd2, jetProlong_fst, h2]
        ring
      have hg1_val : g1 p3 = -((dirDeriv 1)^[3] u y) - γ y 1 * ((dirDeriv 1)^[2] u y) := by
        dsimp [g1, p3]
        rw [jetProlong_u, jetProlong_u, jetProlong_fst, JetMultiIndex.mono_val,
          multiPartial_idx3_x, (multiPartial_idx u).2.2.2.2]
        dsimp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
        ring
      change totalDeriv 1 g1 p4 - partialZHO (dissipativeKdvL γ) (jetProlong 2 (u, ζ) y) 1 *
          g1 p3 = _
      rw [htd_g1, dissipativeKdvL_partialZHO, jetProlong_fst, hg1_val]
      ring
    rw [h0_term, hT_term, hX_term, hTT_term, hTX_term, hXX_term]
    rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2]
    simp only [pow_zero, one_smul, pow_one, neg_one_smul, neg_one_pow_two, smul_zero, zero_add]
    rw [← neg_smul, ← neg_smul, ← add_smul, ← add_smul, kdv_jetProlong_diff hD hu hy]
    congr 1; ring
  constructor
  · intro hsol y hy
    have heq := congrArg (fun A : ℝ →L[ℝ] ℝ ↦ A 1) (hsum_eval y hy ▸ hsol y hy)
    simp only [smul_apply, id_apply, smul_eq_mul, mul_one, zero_apply, neg_eq_zero] at heq
    exact heq
  · intro hpde y hy
    rw [hsum_eval y hy, hpde y hy, neg_zero, zero_smul]

/-- Exact higher-order Herglotz PDE equivalence for the undamped KdV Lagrangian
`kdvUndampedL` (`main.tex:1088`): `∂_t ∂_x u + 6 ∂_x u ∂_x² u + ∂_x⁴ u = 0`. -/
theorem kdvUndampedL_herglotz_iff {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ 4 u D) (ζ : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    IsHigherOrderHerglotzFieldSolution D kdvUndampedL (u, ζ) ↔
      ∀ y ∈ D, dirDeriv 0 (dirDeriv 1 u) y + 6 * dirDeriv 1 u y * ((dirDeriv 1)^[2] u y) +
        ((dirDeriv 1)^[4] u y) = 0 := by
  have hL : kdvUndampedL = dissipativeKdvL (fun _ _ ↦ 0) := by
    ext q; simp
  rw [hL, dissipativeKdvL_herglotz_iff hD contDiffOn_const hu ζ]
  simp

/-- Displayed eq. (47) expression from `main.tex:1099-1102`, which writes `(2 γ_x + ∂_x γ_x) ∂_x³ u`
instead of placing `(∂_x γ_x)` on `∂_x² u`. -/
noncomputable def kdvDisplayedEq47 (γ : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) : ℝ :=
  dirDeriv 0 (dirDeriv 1 u) y +
    (1 / 2 : ℝ) * (γ y 1 * dirDeriv 0 u y + γ y 0 * dirDeriv 1 u y) +
    6 * dirDeriv 1 u y * ((dirDeriv 1)^[2] u y) + 3 * γ y 1 * (dirDeriv 1 u y) ^ 2 +
    ((dirDeriv 1)^[4] u y) + (2 * γ y 1 + dirDeriv 1 (fun q ↦ γ q 1) y) * ((dirDeriv 1)^[3] u y) +
    (γ y 1) ^ 2 * ((dirDeriv 1)^[2] u y)

@[simp, grind =]
theorem kdvDisplayedEq47_apply (γ : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (u : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) :
    kdvDisplayedEq47 γ u y =
      dirDeriv 0 (dirDeriv 1 u) y +
        (1 / 2 : ℝ) * (γ y 1 * dirDeriv 0 u y + γ y 0 * dirDeriv 1 u y) +
        6 * dirDeriv 1 u y * ((dirDeriv 1)^[2] u y) + 3 * γ y 1 * (dirDeriv 1 u y) ^ 2 +
        ((dirDeriv 1)^[4] u y) +
        (2 * γ y 1 + dirDeriv 1 (fun q ↦ γ q 1) y) * ((dirDeriv 1)^[3] u y) +
        (γ y 1) ^ 2 * ((dirDeriv 1)^[2] u y) := by rfl

/-- When `∂_x γ_1 = 0` on `D` (in particular for spatially constant damping), the exact
higher-order Herglotz field equation coincides identically with displayed eq. (47). -/
theorem dissipativeKdvL_herglotz_iff_eq47_of_deriv_zero {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {γ : (Fin 2 → ℝ) → Fin 2 → ℝ} (hγ : ContDiffOn ℝ 2 γ D)
    (hdx : ∀ y ∈ D, dirDeriv 1 (fun q ↦ γ q 1) y = 0)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ 4 u D) (ζ : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    IsHigherOrderHerglotzFieldSolution D (dissipativeKdvL γ) (u, ζ) ↔
      ∀ y ∈ D, kdvDisplayedEq47 γ u y = 0 := by
  rw [dissipativeKdvL_herglotz_iff hD hγ hu ζ]
  refine forall₂_congr fun y hy ↦ ?_
  rw [kdvDisplayedEq47_apply, hdx y hy]
  simp

/-- Non-trivial constant-damping KdV solution `u(t, x) = x - 6 t`, `ζ(t, x) = (-2 t, 0)` for
`γ = (0, 1)` on `Metric.ball 0 1`. -/
theorem dissipativeKdvL_constant_damping_witness :
    let D : Set (Fin 2 → ℝ) := Metric.ball 0 1
    let γ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let L : HigherOrderLagrangian 2 ℝ 2 := dissipativeKdvL γ
    let ρ : FieldSection 2 ℝ := (fun y ↦ y 1 - 6 * y 0, fun y ↦ ![-2 * y 0, 0])
    IsOpen D ∧ StarConvex ℝ (0 : Fin 2 → ℝ) D ∧ ContDiff ℝ ∞ L ∧
      ConstrainedFieldSectionsHO (by decide) D L ρ ∧
      HasClosedActionDependenceAlongHO D L ρ ∧
      IsHigherOrderHerglotzFieldSolution D L ρ ∧
      (∀ y ∈ D, kdvDisplayedEq47 γ ρ.1 y = 0) ∧
      dirDeriv 0 ρ.1 0 ≠ 0 ∧ dirDeriv 1 ρ.1 0 ≠ 0 := by
  intro D γ L ρ
  have hp0 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 0) := contDiff_fin2_proj 0
  have hp1 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 1) := contDiff_fin2_proj 1
  have hD : IsOpen D := Metric.isOpen_ball
  have h0D : (0 : Fin 2 → ℝ) ∈ D := Metric.mem_ball_self zero_lt_one
  have hstar : StarConvex ℝ (0 : Fin 2 → ℝ) D := (convex_ball (0 : Fin 2 → ℝ) 1).starConvex h0D
  have hL : ContDiff ℝ ∞ L := dissipativeKdvL_contDiff contDiff_const
  have hρ1 : ContDiff ℝ ∞ ρ.1 := hp1.sub (contDiff_const.mul hp0)
  have hρ2 : ContDiff ℝ ∞ ρ.2 := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const.mul hp0
    · exact contDiff_const
  have hdu0 (y : Fin 2 → ℝ) : dirDeriv 0 ρ.1 y = -6 := by
    have hfun : ρ.1 = fun q ↦ q 1 - 6 * q 0 := rfl
    rw [hfun, dirDeriv_apply]
    have hd1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    have hd0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ 6 * q 0)
        ((6 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.const_mul 6
    rw [(hd1.fun_sub hd0).fderiv]; simp
  have hdu1 (y : Fin 2 → ℝ) : dirDeriv 1 ρ.1 y = 1 := by
    have hfun : ρ.1 = fun q ↦ q 1 - 6 * q 0 := rfl
    rw [hfun, dirDeriv_apply]
    have hd1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    have hd0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ 6 * q 0)
        ((6 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.const_mul 6
    rw [(hd1.fun_sub hd0).fderiv]; simp
  have hdu2 (y : Fin 2 → ℝ) : (dirDeriv 1)^[2] ρ.1 y = 0 := by
    change dirDeriv 1 (dirDeriv 1 ρ.1) y = 0
    rw [funext hdu1, dirDeriv_const_fn]
  have hdz0 (y : Fin 2 → ℝ) : dirDeriv 0 (fun q ↦ ρ.2 q 0) y = -2 := by
    have hfun : (fun q : Fin 2 → ℝ ↦ ρ.2 q 0) = fun q ↦ (-2 : ℝ) * q 0 := by
      ext q; simp [ρ]
    rw [hfun, dirDeriv_const_mul_at (-2) (hp0.differentiable (by simp) y) 0, dirDeriv_proj 0 0 y]
    simp
  have hdz1 (y : Fin 2 → ℝ) : dirDeriv 1 (fun q ↦ ρ.2 q 1) y = 0 := by
    have hfun : (fun q : Fin 2 → ℝ ↦ ρ.2 q 1) = fun _ ↦ 0 := by ext q; simp [ρ]
    rw [hfun, dirDeriv_const_fn]
  have hcon : ConstrainedFieldSectionsHO (by decide) D L ρ := by
    rw [constrainedFieldSectionsHO_iff]
    refine ⟨hρ1.contDiffOn, hρ2.contDiffOn, fun y _ ↦ ?_⟩
    rw [constraintPhiHO_apply, Fin.sum_univ_two, evalHOLagrangian_apply]
    simp only [jetProlong_z, jetProlong_fst]
    have hs0 : (JetMultiIndex.single (by decide : 1 ≤ 2) 0 : JetMultiIndex 2 2).1 = idxT.1 := by
      ext i; fin_cases i <;> simp [idxT_val]
    have hs1 : (JetMultiIndex.single (by decide : 1 ≤ 2) 1 : JetMultiIndex 2 2).1 = idxX.1 := by
      ext i; fin_cases i <;> simp [idxX_val]
    have hz_zero : (JetMultiIndex.zero 2 2).1 = idx0.1 := by
      ext i; fin_cases i <;> simp [idx0_val]
    rw [hs0, hs1, hz_zero, (multiPartial_idx _).2.1, (multiPartial_idx _).2.2.1, hdz0 y, hdz1 y]
    simp only [(multiPartial_idx _).1]
    have hjT : (jetProlong 2 ρ y).2.1 idxT = -6 := by
      rw [jetProlong_u, (multiPartial_idx _).2.1, hdu0 y]
    have hjX : (jetProlong 2 ρ y).2.1 idxX = 1 := by
      rw [jetProlong_u, (multiPartial_idx _).2.2.1, hdu1 y]
    have hjXX : (jetProlong 2 ρ y).2.1 idxXX = 0 := by
      rw [jetProlong_u, (multiPartial_idx _).2.2.2.2, hdu2 y]
    simp only [L, dissipativeKdvL_apply, hjT, hjX, hjXX, γ, ρ]
    norm_num
  have hclosed : HasClosedActionDependenceAlongHO D L ρ := by
    rw [dissipativeKdvL_closedActionDependence_iff hD
      (differentiableOn_const (![0, 1] : Fin 2 → ℝ))]
    intro y _
    dsimp [γ]
    rw [dirDeriv_const_fn, dirDeriv_const_fn]
  have hsol : IsHigherOrderHerglotzFieldSolution D L ρ := by
    rw [dissipativeKdvL_herglotz_iff hD contDiffOn_const (hρ1.of_le (by simp)).contDiffOn ρ.2]
    intro y _
    have h01 : dirDeriv 0 (dirDeriv 1 ρ.1) y = 0 := by rw [funext hdu1, dirDeriv_const_fn]
    have h12 : (dirDeriv 1)^[2] ρ.1 y = 0 := hdu2 y
    have h13 : (dirDeriv 1)^[3] ρ.1 y = 0 := by
      change dirDeriv 1 ((dirDeriv 1)^[2] ρ.1) y = 0
      rw [funext hdu2, dirDeriv_const_fn]
    have h14 : (dirDeriv 1)^[4] ρ.1 y = 0 := by
      change dirDeriv 1 (fun q ↦ dirDeriv 1 ((dirDeriv 1)^[2] ρ.1) q) y = 0
      have hz : (fun q ↦ dirDeriv 1 ((dirDeriv 1)^[2] ρ.1) q) = fun _ ↦ 0 := by
        ext q; rw [funext hdu2, dirDeriv_const_fn]
      rw [hz, dirDeriv_const_fn]
    rw [h01, h12, h13, h14, hdu0 y, hdu1 y]
    simp; norm_num
  have heq47 : ∀ y ∈ D, kdvDisplayedEq47 γ ρ.1 y = 0 :=
    (dissipativeKdvL_herglotz_iff_eq47_of_deriv_zero hD contDiffOn_const
      (fun y _ ↦ dirDeriv_const_fn 1 1 y) (hρ1.of_le (by simp)).contDiffOn ρ.2).mp hsol
  refine ⟨hD, hstar, hL, hcon, hclosed, hsol, heq47, ?_, ?_⟩
  · rw [hdu0 0]; norm_num
  · rw [hdu1 0]; norm_num

/-- **Compiled-source discrepancy counterexample for displayed eq. (47) (`main.tex:1099-1102`)**:
on the open star-convex ball `D = Metric.ball ![0, 2] 1`, with globally smooth coupling `γ` agreeing
on `D` with `![0, (y 1)⁻¹]` and explicit section `u(t, x) = (4 / 3) x⁻¹`,
`ζ(t, x) = (-(160 / 27) t x⁻⁶, 0)`, the section `ρ = (u, ζ)` satisfies the second-order
constraint, closed action dependence, and the exact higher-order Herglotz field equations
`IsHigherOrderHerglotzFieldSolution D L ρ`, whereas displayed eq. (47) evaluates at `![0, 2] ∈ D`
to `5 / 24 ≠ 0`. -/
theorem kdv_eq47_discrepancy_counterexample :
    ∃ (γ : (Fin 2 → ℝ) → Fin 2 → ℝ),
      let D : Set (Fin 2 → ℝ) := Metric.ball ![0, 2] 1
      let L : HigherOrderLagrangian 2 ℝ 2 := dissipativeKdvL γ
      let u : (Fin 2 → ℝ) → ℝ := fun y ↦ (4 / 3 : ℝ) * (y 1)⁻¹
      let ζ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![-(160 / 27 : ℝ) * y 0 * (y 1 ^ 6)⁻¹, 0]
      let ρ : FieldSection 2 ℝ := (u, ζ)
      IsOpen D ∧ StarConvex ℝ (![0, 2] : Fin 2 → ℝ) D ∧ ContDiff ℝ ∞ L ∧
        ConstrainedFieldSectionsHO (by decide) D L ρ ∧
        HasClosedActionDependenceAlongHO D L ρ ∧
        IsHigherOrderHerglotzFieldSolution D L ρ ∧
        kdvDisplayedEq47 γ u ![0, 2] = 5 / 24 ∧ kdvDisplayedEq47 γ u ![0, 2] ≠ 0 := by
  let b : ContDiffBump (2 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  let γ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![0, b (y 1) * (y 1)⁻¹]
  refine ⟨γ, ?_⟩
  intro D L u ζ ρ
  have hp0 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 0) := contDiff_fin2_proj 0
  have hp1 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 1) := contDiff_fin2_proj 1
  have hD : IsOpen D := Metric.isOpen_ball
  have hcD : (![0, 2] : Fin 2 → ℝ) ∈ D := Metric.mem_ball_self zero_lt_one
  have hstar : StarConvex ℝ (![0, 2] : Fin 2 → ℝ) D :=
    (convex_ball (![0, 2] : Fin 2 → ℝ) 1).starConvex hcD
  have hγ_smooth : ContDiff ℝ ∞ γ := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · have h1d : ContDiff ℝ ∞ (fun s : ℝ ↦ b s * s⁻¹) := by
        refine contDiff_iff_contDiffAt.mpr fun s ↦ ?_
        by_cases hgt : s < 1 / 2
        · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [eventually_lt_nhds hgt] with r hr
          have hdist : b.rOut ≤ dist r 2 := by
            dsimp [b]; rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
          simp [b.zero_of_le_dist hdist]
        · have hsne : s ≠ 0 := by linarith
          exact (b.contDiff.contDiffAt).mul (contDiffAt_inv ℝ hsne)
      exact h1d.comp hp1
  have hL_smooth : ContDiff ℝ ∞ L := dissipativeKdvL_contDiff hγ_smooth
  have hy1_pos : ∀ y ∈ D, 1 < y 1 ∧ y 1 < 3 := fun y hy ↦ by
    have hlt : dist (y 1) 2 < 1 := (dist_pi_lt_iff zero_lt_one).mp hy 1
    rw [Real.dist_eq, abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩
  have hb_on : ∀ y ∈ D, b (y 1) = 1 := fun y hy ↦ by
    have ⟨h1, h3⟩ := hy1_pos y hy
    exact b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [b]; constructor <;> linarith)
  have hγ_on : ∀ y ∈ D, γ y = ![0, (y 1)⁻¹] := fun y hy ↦ by
    ext i; fin_cases i
    · rfl
    · simp [γ, hb_on y hy]
  have hy_ne : ∀ y ∈ D, y 1 ≠ 0 := fun y hy ↦ by linarith [(hy1_pos y hy).1]
  have hu_on : ContDiffOn ℝ ∞ u D :=
    contDiffOn_const.mul ((contDiffOn_inv ℝ).comp hp1.contDiffOn fun y hy ↦ hy_ne y hy)
  have hζ_on : ContDiffOn ℝ ∞ ζ D := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (contDiffOn_const.mul hp0.contDiffOn).mul
        ((contDiffOn_inv ℝ).comp (hp1.contDiffOn.pow 6) fun y hy ↦ pow_ne_zero 6 (hy_ne y hy))
    · exact contDiffOn_const
  have hdu0 : ∀ y ∈ D, dirDeriv 0 u y = 0 := fun y hy ↦ by
    have hdiff : DifferentiableAt ℝ u y :=
      (hu_on.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)
    rw [dirDeriv_eq_deriv_line hdiff 0]
    have hline : (fun s : ℝ ↦ u (y + s • Pi.single 0 1)) = fun _ ↦ u y := by ext s; simp [u]
    rw [hline, deriv_const]
  have hdu1 : ∀ y ∈ D, dirDeriv 1 u y = -(4 / 3 : ℝ) * (y 1 ^ 2)⁻¹ := fun y hy ↦ by
    have hdiff : DifferentiableAt ℝ u y :=
      (hu_on.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)
    rw [dirDeriv_eq_deriv_line hdiff 1]
    have hline : (fun s : ℝ ↦ u (y + s • Pi.single 1 1)) =
        fun s ↦ (4 / 3 : ℝ) * (y 1 + s)⁻¹ := by ext s; simp [u]
    have harg : HasDerivAt (fun s : ℝ ↦ y 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (y 1)
    have hinv := (harg.fun_inv (by simpa using hy_ne y hy)).const_mul (4 / 3 : ℝ)
    rw [hline, hinv.deriv]; simp; ring
  have hdu2 : ∀ y ∈ D, (dirDeriv 1)^[2] u y = (8 / 3 : ℝ) * (y 1 ^ 3)⁻¹ := fun y hy ↦ by
    change dirDeriv 1 (dirDeriv 1 u) y = _
    rw [dirDeriv_congr_nhds_on hD hdu1 hy 1]
    have hdiff : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -(4 / 3 : ℝ) * (q 1 ^ 2)⁻¹) y :=
      (contDiffAt_const.mul (((hp1.contDiffAt.pow 2).inv
        (pow_ne_zero 2 (hy_ne y hy))))).differentiableAt (by simp)
    rw [dirDeriv_eq_deriv_line hdiff 1]
    have hline :
        (fun s : ℝ ↦ -(4 / 3 : ℝ) * ((y + s • (Pi.single 1 1 : Fin 2 → ℝ)) 1 ^ 2)⁻¹) =
          fun s ↦ -(4 / 3 : ℝ) * ((y 1 + s) ^ 2)⁻¹ := by ext s; simp
    have hsq : HasDerivAt (fun s : ℝ ↦ (y 1 + s) ^ 2) (2 * y 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (y 1)).fun_pow 2).congr_deriv (by simp)
    have hd := (hsq.fun_inv (by simpa using pow_ne_zero 2 (hy_ne y hy))).const_mul (-(4 / 3 : ℝ))
    rw [hline, hd.deriv]
    have hne := hy_ne y hy
    field_simp [hne]; ring
  have hdu3 : ∀ y ∈ D, (dirDeriv 1)^[3] u y = -(8 : ℝ) * (y 1 ^ 4)⁻¹ := fun y hy ↦ by
    change dirDeriv 1 ((dirDeriv 1)^[2] u) y = _
    rw [dirDeriv_congr_nhds_on hD hdu2 hy 1]
    have hdiff : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ (8 / 3 : ℝ) * (q 1 ^ 3)⁻¹) y :=
      (contDiffAt_const.mul (((hp1.contDiffAt.pow 3).inv
        (pow_ne_zero 3 (hy_ne y hy))))).differentiableAt (by simp)
    rw [dirDeriv_eq_deriv_line hdiff 1]
    have hline :
        (fun s : ℝ ↦ (8 / 3 : ℝ) * ((y + s • (Pi.single 1 1 : Fin 2 → ℝ)) 1 ^ 3)⁻¹) =
          fun s ↦ (8 / 3 : ℝ) * ((y 1 + s) ^ 3)⁻¹ := by ext s; simp
    have hcu : HasDerivAt (fun s : ℝ ↦ (y 1 + s) ^ 3) (3 * y 1 ^ 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (y 1)).fun_pow 3).congr_deriv (by simp)
    have hd := (hcu.fun_inv (by simpa using pow_ne_zero 3 (hy_ne y hy))).const_mul (8 / 3 : ℝ)
    rw [hline, hd.deriv]
    have hne := hy_ne y hy
    field_simp [hne]; ring
  have hdu4 : ∀ y ∈ D, (dirDeriv 1)^[4] u y = (32 : ℝ) * (y 1 ^ 5)⁻¹ := fun y hy ↦ by
    change dirDeriv 1 ((dirDeriv 1)^[3] u) y = _
    rw [dirDeriv_congr_nhds_on hD hdu3 hy 1]
    have hdiff : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -(8 : ℝ) * (q 1 ^ 4)⁻¹) y :=
      (contDiffAt_const.mul (((hp1.contDiffAt.pow 4).inv
        (pow_ne_zero 4 (hy_ne y hy))))).differentiableAt (by simp)
    rw [dirDeriv_eq_deriv_line hdiff 1]
    have hline :
        (fun s : ℝ ↦ -(8 : ℝ) * ((y + s • (Pi.single 1 1 : Fin 2 → ℝ)) 1 ^ 4)⁻¹) =
          fun s ↦ -(8 : ℝ) * ((y 1 + s) ^ 4)⁻¹ := by ext s; simp
    have hfo : HasDerivAt (fun s : ℝ ↦ (y 1 + s) ^ 4) (4 * y 1 ^ 3) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (y 1)).fun_pow 4).congr_deriv (by simp)
    have hd := (hfo.fun_inv (by simpa using pow_ne_zero 4 (hy_ne y hy))).const_mul (-(8 : ℝ))
    rw [hline, hd.deriv]
    have hne := hy_ne y hy
    field_simp [hne]; ring
  have hdu01 : ∀ y ∈ D, dirDeriv 0 (dirDeriv 1 u) y = 0 := fun y hy ↦ by
    rw [dirDeriv_congr_nhds_on hD hdu1 hy 0]
    have hdiff : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -(4 / 3 : ℝ) * (q 1 ^ 2)⁻¹) y :=
      (contDiffAt_const.mul (((hp1.contDiffAt.pow 2).inv
        (pow_ne_zero 2 (hy_ne y hy))))).differentiableAt (by simp)
    rw [dirDeriv_eq_deriv_line hdiff 0]
    have hline :
        (fun s : ℝ ↦ -(4 / 3 : ℝ) * ((y + s • (Pi.single 0 1 : Fin 2 → ℝ)) 1 ^ 2)⁻¹) =
          fun _ ↦ -(4 / 3 : ℝ) * (y 1 ^ 2)⁻¹ := by ext s; simp
    rw [hline, deriv_const]
  have hdγ1 : ∀ y ∈ D, dirDeriv 1 (fun q ↦ γ q 1) y = -(y 1 ^ 2)⁻¹ := fun y hy ↦ by
    have h_eq : ∀ q ∈ D, γ q 1 = (q 1)⁻¹ := fun q hq ↦ by simp [hγ_on q hq]
    rw [dirDeriv_congr_nhds_on hD h_eq hy 1]
    have hdiff : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ (q 1)⁻¹) y :=
      (hp1.contDiffAt.inv (hy_ne y hy)).differentiableAt (by simp)
    rw [dirDeriv_eq_deriv_line hdiff 1]
    have hline : (fun s : ℝ ↦ ((y + s • (Pi.single 1 1 : Fin 2 → ℝ)) 1)⁻¹) =
        fun s ↦ (y 1 + s)⁻¹ := by ext s; simp
    have harg : HasDerivAt (fun s : ℝ ↦ y 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (y 1)
    rw [hline, (harg.fun_inv (by simpa using hy_ne y hy)).deriv]; simp; ring
  have hdz0 : ∀ y ∈ D, dirDeriv 0 (fun q ↦ ζ q 0) y = -(160 / 27 : ℝ) * (y 1 ^ 6)⁻¹ := by
    intro y hy
    have hfun : (fun q : Fin 2 → ℝ ↦ ζ q 0) = fun q ↦ -(160 / 27 : ℝ) * q 0 * (q 1 ^ 6)⁻¹ := by
      ext q; simp [ζ]
    have hdiff : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -(160 / 27 : ℝ) * q 0 * (q 1 ^ 6)⁻¹) y :=
      ((contDiffAt_const.mul hp0.contDiffAt).mul
        ((hp1.contDiffAt.pow 6).inv (pow_ne_zero 6 (hy_ne y hy)))).differentiableAt (by simp)
    rw [hfun, dirDeriv_eq_deriv_line hdiff 0]
    have hline :
        (fun s : ℝ ↦ -(160 / 27 : ℝ) * (y + s • (Pi.single 0 1 : Fin 2 → ℝ)) 0 *
          ((y + s • (Pi.single 0 1 : Fin 2 → ℝ)) 1 ^ 6)⁻¹) =
          fun s ↦ (-(160 / 27 : ℝ) * (y 1 ^ 6)⁻¹) * (y 0 + s) := by
      ext s; simp; ring
    have hd : HasDerivAt (fun s ↦ (-(160 / 27 : ℝ) * (y 1 ^ 6)⁻¹) * (y 0 + s))
        (-(160 / 27 : ℝ) * (y 1 ^ 6)⁻¹) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).const_add (y 0)).const_mul (-(160 / 27 : ℝ) * (y 1 ^ 6)⁻¹)
    rw [hline, hd.deriv]
  have hdz1 : ∀ y ∈ D, dirDeriv 1 (fun q ↦ ζ q 1) y = 0 := fun y _ ↦ by
    have hfun : (fun q : Fin 2 → ℝ ↦ ζ q 1) = fun _ ↦ 0 := by ext q; simp [ζ]
    rw [hfun, dirDeriv_const_fn]
  have hcon : ConstrainedFieldSectionsHO (by decide) D L ρ := by
    rw [constrainedFieldSectionsHO_iff]
    refine ⟨hu_on, hζ_on, fun y hy ↦ ?_⟩
    rw [constraintPhiHO_apply, Fin.sum_univ_two, evalHOLagrangian_apply]
    simp only [jetProlong_z, jetProlong_fst]
    have hs0 : (JetMultiIndex.single (by decide : 1 ≤ 2) 0 : JetMultiIndex 2 2).1 = idxT.1 := by
      ext i; fin_cases i <;> simp [idxT_val]
    have hs1 : (JetMultiIndex.single (by decide : 1 ≤ 2) 1 : JetMultiIndex 2 2).1 = idxX.1 := by
      ext i; fin_cases i <;> simp [idxX_val]
    have hz_zero : (JetMultiIndex.zero 2 2).1 = idx0.1 := by
      ext i; fin_cases i <;> simp [idx0_val]
    rw [hs0, hs1, hz_zero, (multiPartial_idx _).2.1, (multiPartial_idx _).2.2.1,
      hdz0 y hy, hdz1 y hy]
    simp only [(multiPartial_idx _).1]
    have hjT : (jetProlong 2 ρ y).2.1 idxT = 0 := by
      rw [jetProlong_u, (multiPartial_idx _).2.1, hdu0 y hy]
    have hjX : (jetProlong 2 ρ y).2.1 idxX = -(4 / 3 : ℝ) * (y 1 ^ 2)⁻¹ := by
      rw [jetProlong_u, (multiPartial_idx _).2.2.1, hdu1 y hy]
    have hjXX : (jetProlong 2 ρ y).2.1 idxXX = (8 / 3 : ℝ) * (y 1 ^ 3)⁻¹ := by
      rw [jetProlong_u, (multiPartial_idx _).2.2.2.2, hdu2 y hy]
    simp only [L, dissipativeKdvL_apply, hjT, hjX, hjXX, hγ_on y hy, ρ, ζ,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne := hy_ne y hy
    field_simp [hne]; ring
  have hclosed : HasClosedActionDependenceAlongHO D L ρ := by
    rw [dissipativeKdvL_closedActionDependence_iff hD
      (hγ_smooth.differentiable (by simp)).differentiableOn]
    intro y hy
    have h0 : ∀ q ∈ D, γ q 0 = 0 := fun q hq ↦ by simp [hγ_on q hq]
    have h1 : ∀ q ∈ D, γ q 1 = (q 1)⁻¹ := fun q hq ↦ by simp [hγ_on q hq]
    rw [dirDeriv_congr_nhds_on hD h0 hy 1, dirDeriv_const_fn, dirDeriv_congr_nhds_on hD h1 hy 0]
    have hdiff : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ (q 1)⁻¹) y :=
      (hp1.contDiffAt.inv (hy_ne y hy)).differentiableAt (by simp)
    rw [dirDeriv_eq_deriv_line hdiff 0]
    have hline : (fun s : ℝ ↦ ((y + s • (Pi.single 0 1 : Fin 2 → ℝ)) 1)⁻¹) = fun _ ↦ (y 1)⁻¹ := by
      ext s; simp
    rw [hline, deriv_const]
  have hsol : IsHigherOrderHerglotzFieldSolution D L ρ := by
    rw [dissipativeKdvL_herglotz_iff hD (hγ_smooth.contDiffOn.of_le (by simp))
      (hu_on.of_le (by simp)) ζ]
    intro y hy
    rw [hdu01 y hy, hdu0 y hy, hdu1 y hy, hdu2 y hy, hdu3 y hy, hdu4 y hy, hdγ1 y hy, hγ_on y hy]
    have hne := hy_ne y hy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne]; ring
  have heval47 : kdvDisplayedEq47 γ u ![0, 2] = 5 / 24 := by
    rw [kdvDisplayedEq47_apply, hdu01 _ hcD, hdu0 _ hcD, hdu1 _ hcD, hdu2 _ hcD, hdu3 _ hcD,
      hdu4 _ hcD, hdγ1 _ hcD, hγ_on _ hcD]
    norm_num
  have hne47 : kdvDisplayedEq47 γ u ![0, 2] ≠ 0 := by
    rw [heval47]; norm_num
  exact ⟨hD, hstar, hL_smooth, hcon, hclosed, hsol, heval47, hne47⟩


/-- Full higher-order vakonomic and exact PDE equivalence for the dissipative KdV Lagrangian on
open star-convex domains (`main.tex:1095-1102`, via Theorem 4.4). -/
theorem dissipativeKdvL_vakonomic_iff {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ D) (hstar : StarConvex ℝ x₀ D)
    {γ : (Fin 2 → ℝ) → Fin 2 → ℝ} (hγ : ContDiff ℝ ∞ γ) {ρ : FieldSection 2 ℝ}
    (hρ : ConstrainedFieldSectionsHO (by decide) D (dissipativeKdvL γ) ρ) :
    IsHigherOrderVakonomicField (by decide) D (dissipativeKdvL γ) ρ ↔
      (∀ y ∈ D,
        dirDeriv 0 (dirDeriv 1 ρ.1) y +
          (1 / 2 : ℝ) * (γ y 1 * dirDeriv 0 ρ.1 y + γ y 0 * dirDeriv 1 ρ.1 y) +
          6 * dirDeriv 1 ρ.1 y * ((dirDeriv 1)^[2] ρ.1 y) + 3 * γ y 1 * (dirDeriv 1 ρ.1 y) ^ 2 +
          ((dirDeriv 1)^[4] ρ.1 y) + 2 * γ y 1 * ((dirDeriv 1)^[3] ρ.1 y) +
          (dirDeriv 1 (fun q ↦ γ q 1) y + (γ y 1) ^ 2) * ((dirDeriv 1)^[2] ρ.1 y) = 0) ∧
      ∀ y ∈ D, dirDeriv 1 (fun q ↦ γ q 0) y = dirDeriv 0 (fun q ↦ γ q 1) y := by
  obtain ⟨hρ1, -, -⟩ := (constrainedFieldSectionsHO_iff (by decide) D _ ρ).mp hρ
  rw [herglotz_principle_fields_higherOrder (by decide) hD hx₀ hstar
      (dissipativeKdvL_contDiff hγ) hρ,
    dissipativeKdvL_herglotz_iff hD (hγ.contDiffOn.of_le (by simp))
      (hρ1.of_le (by simp)) ρ.2,
    dissipativeKdvL_closedActionDependence_iff hD
      (hγ.differentiable (by simp)).differentiableOn ρ]

end Papers.arxiv_2211_17058
