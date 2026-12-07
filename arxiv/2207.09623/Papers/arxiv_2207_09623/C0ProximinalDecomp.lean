module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "On
   property-$\bm{(R_1)}$ and relative Chebyshev centers in Banach spaces-II", arXiv:2207.09623,
   https://arxiv.org/abs/2207.09623, DOI: https://doi.org/10.2989/16073606.2023.2229557.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09623.Defs
public import PaperLib.Analysis.C0DirectSum.Defs
public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Finite-Codimensional Proximinal Subspaces of $c_0$

This module formalizes Remark 2.12 (`main.tex:349-354`) of Syamantak Das and Tanmoy Paul,
*On property-$(R_1)$ and relative Chebyshev centers in Banach spaces-II* (`arXiv:2207.09623v2`),
under standard Lean axioms:

* `c0ToLpTopLi`: canonical linear isometric inclusion `c_0 ↪ ℓ_∞`.
* `finiteCodim_isProximinal_c0_decomposition`: every finite-codimensional proximinal subspace
  `Y ≤ c_0` decomposes as `Y = F ⊕_∞ Z` for some `n > 0` and closed subspace `F ≤ ℓ_∞(n)`, i.e.
  `x ∈ Y ↔ (x 0, ..., x (n - 1)) ∈ F`.
* `hasPropertyR1_finiteCodim_isProximinal_c0_iff_piLpTop`,
  `hasStrongPropertyR1_finiteCodim_isProximinal_c0_iff_piLpTop` (and `finiteSets` companions):
  `(c_0, Y, ℬ(c_0))` exhibits (strong) property-$(R_1)$ iff `(ℓ_∞(n), F, ℬ(ℓ_∞(n)))` does.
* `hasPropertyR1_finiteCodim_isProximinal_c0_iff_lpTop`,
  `hasStrongPropertyR1_finiteCodim_isProximinal_c0_iff_lpTop` (and `finiteSets` companions):
  `(c_0, Y, ℬ(c_0))` exhibits (strong) property-$(R_1)$ iff `(ℓ_∞, Y, ℬ(ℓ_∞))` does.

## Source correspondence

* Remark 2.12 (`main.tex:349-354`) — `c0ToLpTopLi`, `finiteCodim_isProximinal_c0_decomposition`,
  `hasPropertyR1_finiteCodim_isProximinal_c0_iff_piLpTop`,
  `hasStrongPropertyR1_finiteCodim_isProximinal_c0_iff_piLpTop`,
  `hasPropertyR1_finiteCodim_isProximinal_c0_iff_lpTop`,
  `hasStrongPropertyR1_finiteCodim_isProximinal_c0_iff_lpTop` (and `finiteSets` companions).

## Formalization notes

None.
-/

public section

open Metric Set Bornology Filter Topology ENNReal
open scoped BigOperators

namespace Papers.arxiv_2207_09623

section Helpers

private lemma finiteSets_subset_closedBoundedSets (X : Type*) [NormedAddCommGroup X] :
    finiteSets X ⊆ closedBoundedSets X :=
  fun _ hF ↦ ⟨hF.1, hF.2.isClosed, hF.2.isBounded⟩

private lemma piLpTop_norm_le_iff {m : ℕ} {X : Type*} [NormedAddCommGroup X]
    {x : PiLp ∞ (fun _ : Fin m ↦ X)} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i : Fin m, ‖x i‖ ≤ r := by
  rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg hr]

private lemma chebyshevRadius_closure {X : Type*} [SeminormedAddCommGroup X]
    (x : X) {S : Set X} (hSne : S.Nonempty) (hSb : IsBounded S) :
    chebyshevRadius x (closure S) = chebyshevRadius x S := by
  refine le_antisymm ?_ ((chebyshevRadius_le_iff hSne hSb).mpr fun b hb ↦
    norm_sub_le_chebyshevRadius hSb.closure (subset_closure hb))
  refine (chebyshevRadius_le_iff hSne.closure hSb.closure).mpr fun b hb ↦ ?_
  have hsub : S ⊆ closedBall x (chebyshevRadius x S) := fun s hs ↦ by
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact norm_sub_le_chebyshevRadius hSb hs
  have hcl := isClosed_closedBall.closure_subset_iff.mpr hsub hb
  simpa only [mem_closedBall, dist_comm, dist_eq_norm] using hcl

private lemma chebyshevRadius_image_le {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) (hf : ∀ x₁ x₂, ‖f x₁ - f x₂‖ ≤ ‖x₁ - x₂‖)
    (x : X) {B : Set X} (hBne : B.Nonempty) (hBb : IsBounded B) :
    chebyshevRadius (f x) (f '' B) ≤ chebyshevRadius x B := by
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hf a b
  refine (chebyshevRadius_le_iff (hBne.image f) (hlip.isBounded_image hBb)).mpr ?_
  rintro _ ⟨b, hb, rfl⟩
  exact (hf x b).trans (norm_sub_le_chebyshevRadius hBb hb)

private lemma chebyshevRadius_image_eq_of_isometry {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) (hf : ∀ x₁ x₂, ‖f x₁ - f x₂‖ = ‖x₁ - x₂‖) (x : X) (B : Set X) :
    chebyshevRadius (f x) (f '' B) = chebyshevRadius x B := by
  simp only [chebyshevRadius_def, image_image]
  congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h ▸ (hf x b).symm⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h ▸ hf x b⟩⟩

end Helpers

section Remark212

/-- Canonical linear isometric inclusion `c_0 ↪ ℓ_∞` from `C0DirectSum ℝ (fun _ : ℕ ↦ X)` into
`lp (fun _ : ℕ ↦ X) ⊤`. -/
noncomputable def c0ToLpTopLi (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    C0DirectSum ℝ (fun _ : ℕ ↦ X) →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ X) ⊤ where
  toFun x := ⟨x.toFun, memℓp_infty (C0DirectSum.bddAbove_range_norm x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    refine le_antisymm ?_ ?_
    · exact lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦ C0DirectSum.norm_apply_le_norm x n
    · exact (C0DirectSum.norm_le_iff (norm_nonneg _)).mpr fun n ↦
        lp.norm_apply_le_norm top_ne_zero
          ⟨x.toFun, memℓp_infty (C0DirectSum.bddAbove_range_norm x)⟩ n

/-- Pointwise evaluation formula for `c0ToLpTopLi`. -/
@[simp]
theorem c0ToLpTopLi_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : C0DirectSum ℝ (fun _ : ℕ ↦ X)) (n : ℕ) :
    c0ToLpTopLi X x n = x n := by
  rfl

/-- Coordinatewise definitional identity for `c0ToLpTopLi`. -/
theorem c0ToLpTopLi_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : C0DirectSum ℝ (fun _ : ℕ ↦ X)) (n : ℕ) :
    c0ToLpTopLi X x n = x n := by
  rfl

private noncomputable def headProjLp (n : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp ∞ fun i : Fin n ↦ x i.1
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    1
    (fun x ↦ by
      rw [one_mul]
      refine (piLpTop_norm_le_iff (norm_nonneg x)).mpr fun i ↦ ?_
      change ‖x i.1‖ ≤ ‖x‖
      exact lp.norm_apply_le_norm top_ne_zero x i.1)

private noncomputable def headProjC0 (n : ℕ) :
    C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ) :=
  (headProjLp n).comp (c0ToLpTopLi ℝ).toContinuousLinearMap

private lemma headProjLp_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ⊤) (i : Fin n) :
    headProjLp n x i = x i.1 := by
  rfl

private lemma headProjC0_apply (n : ℕ) (x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (i : Fin n) :
    headProjC0 n x i = x i.1 := by
  rfl

private lemma headProjC0_eq_toLp (n : ℕ) (x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) :
    headProjC0 n x = WithLp.toLp ∞ fun i : Fin n ↦ x i.1 := by
  ext i
  rw [headProjC0_apply, PiLp.toLp_apply]

private lemma headProjLp_c0ToLpTop_eq_toLp (n : ℕ) (x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) :
    headProjLp n (c0ToLpTopLi ℝ x) = WithLp.toLp ∞ fun i : Fin n ↦ x i.1 := by
  ext i
  rw [headProjLp_apply, c0ToLpTopLi_apply, PiLp.toLp_apply]

private lemma norm_headProjLp_le (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    ‖headProjLp n x‖ ≤ ‖x‖ :=
  (piLpTop_norm_le_iff (norm_nonneg x)).mpr fun i ↦
    lp.norm_apply_le_norm top_ne_zero x i.1

private lemma norm_headProjC0_le (n : ℕ) (x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) :
    ‖headProjC0 n x‖ ≤ ‖x‖ := by
  simpa only [headProjC0, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, (c0ToLpTopLi ℝ).norm_map] using
    norm_headProjLp_le n (c0ToLpTopLi ℝ x)

private noncomputable def padZeroC0 (n : ℕ) :
    PiLp ∞ (fun _ : Fin n ↦ ℝ) →ₗᵢ[ℝ] C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) where
  toFun v := C0DirectSum.mk (𝕜 := ℝ) (fun k ↦ if h : k < n then v ⟨k, h⟩ else 0) (by
    rw [Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    simp [not_lt.mpr hk])
  map_add' u v := by
    ext k; simp only [C0DirectSum.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    ext k; simp only [C0DirectSum.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' v := by
    refine le_antisymm ?_ ?_
    · refine (C0DirectSum.norm_le_iff (norm_nonneg v)).mpr fun k ↦ ?_
      change ‖if h : k < n then v ⟨k, h⟩ else 0‖ ≤ ‖v‖
      split_ifs with hk
      · exact PiLp.norm_apply_le v ⟨k, hk⟩
      · simp
    · refine (piLpTop_norm_le_iff (norm_nonneg _)).mpr fun i ↦ ?_
      have hi : (C0DirectSum.mk (𝕜 := ℝ) (fun k ↦ if h : k < n then v ⟨k, h⟩ else 0) (by
          rw [Nat.cofinite_eq_atTop]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop n] with k hk
          simp [not_lt.mpr hk])) i.1 = v i := by
        rw [C0DirectSum.mk_apply]
        split_ifs with h
        · rfl
        · exact absurd i.2 h
      rw [← hi]
      exact C0DirectSum.norm_apply_le_norm _ i.1

private lemma padZeroC0_apply_lt {n : ℕ} (v : PiLp ∞ (fun _ : Fin n ↦ ℝ)) {k : ℕ} (hk : k < n) :
    padZeroC0 n v k = v ⟨k, hk⟩ := by
  change (if h : k < n then v ⟨k, h⟩ else 0) = v ⟨k, hk⟩
  split_ifs
  rfl

private lemma padZeroC0_apply_ge {n : ℕ} (v : PiLp ∞ (fun _ : Fin n ↦ ℝ)) {k : ℕ} (hk : n ≤ k) :
    padZeroC0 n v k = 0 := by
  change (if h : k < n then v ⟨k, h⟩ else 0) = 0
  split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

private lemma headProjC0_padZeroC0 (n : ℕ) (v : PiLp ∞ (fun _ : Fin n ↦ ℝ)) :
    headProjC0 n (padZeroC0 n v) = v := by
  ext i
  rw [headProjC0_apply, padZeroC0_apply_lt v i.2]

private lemma headProjLp_c0ToLpTop_padZeroC0 (n : ℕ) (v : PiLp ∞ (fun _ : Fin n ↦ ℝ)) :
    headProjLp n (c0ToLpTopLi ℝ (padZeroC0 n v)) = v :=
  headProjC0_padZeroC0 n v

private lemma projFinset_eq_padZeroC0_headProjC0 (n : ℕ)
    (x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) :
    C0DirectSum.projFinset ℝ (fun _ : ℕ ↦ ℝ) (Finset.range n) x =
      padZeroC0 n (headProjC0 n x) := by
  ext k
  simp only [C0DirectSum.projFinset_apply, Finset.mem_range]
  split_ifs with hk
  · rw [padZeroC0_apply_lt _ hk, headProjC0_apply]
  · rw [padZeroC0_apply_ge _ (not_lt.mp hk)]

private lemma eventually_apply_single_eq_zero_of_isProximinal
    {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    [FiniteDimensional ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)]
    (hY : NormedSpace.IsProximinal (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))))
    (φ : StrongDual ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      (φ.comp Y.mkQL) (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) k 1) = 0 := by
  let c₀ := C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)
  let Q := c₀ ⧸ Y
  let : NormedAddCommGroup Q := Submodule.Quotient.normedAddCommGroup (S := Y) (hS := hY.isClosed)
  have : ProperSpace Q := FiniteDimensional.proper ℝ Q
  let f : StrongDual ℝ c₀ := φ.comp Y.mkQL
  by_cases hφ : φ = 0
  · refine ⟨0, fun k _ ↦ ?_⟩
    simp [hφ]
  · obtain ⟨q₀, hq₀_ball, hq₀_max⟩ := (isCompact_closedBall (0 : Q) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ φ.continuous.norm.continuousOn
    have hnorm_q₀ : ‖φ q₀‖ = ‖φ‖ := by
      refine le_antisymm ?_ (ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg _) fun q ↦ ?_)
      · calc ‖φ q₀‖ ≤ ‖φ‖ * ‖q₀‖ := φ.le_opNorm q₀
          _ ≤ ‖φ‖ * 1 :=
              mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hq₀_ball) (norm_nonneg _)
          _ = ‖φ‖ := mul_one _
      · by_cases hq : q = 0
        · subst hq; simp
        · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
          have hunit : (‖q‖⁻¹ • q) ∈ closedBall (0 : Q) 1 := by
            rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hqpos.ne']
          have hmax := hq₀_max hunit
          change ‖φ (‖q‖⁻¹ • q)‖ ≤ ‖φ q₀‖ at hmax
          rw [map_smul, norm_smul, norm_inv, norm_norm] at hmax
          calc ‖φ q‖ = ‖q‖ * (‖q‖⁻¹ * ‖φ q‖) := by
                rw [← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
            _ ≤ ‖q‖ * ‖φ q₀‖ := mul_le_mul_of_nonneg_left hmax hqpos.le
            _ = ‖φ q₀‖ * ‖q‖ := mul_comm _ _
    let q₁ : Q := if 0 ≤ φ q₀ then q₀ else -q₀
    have hq₁_norm : ‖q₁‖ ≤ 1 := by
      dsimp only [q₁]; split_ifs
      · exact mem_closedBall_zero_iff.mp hq₀_ball
      · rw [norm_neg]; exact mem_closedBall_zero_iff.mp hq₀_ball
    have hq₁_eval : φ q₁ = ‖φ‖ := by
      rw [← hnorm_q₀]
      dsimp only [q₁]; split_ifs with h
      · exact (Real.norm_of_nonneg h).symm
      · rw [map_neg, Real.norm_eq_abs, abs_of_neg (not_le.mp h)]
    obtain ⟨x₁, hx₁⟩ := Y.mkQ_surjective q₁
    obtain ⟨y₁, hy₁Y, hy₁dist⟩ := hY x₁
    let u : c₀ := x₁ - y₁
    have hy₁0 : Y.mkQL y₁ = 0 := (Submodule.Quotient.mk_eq_zero Y).mpr hy₁Y
    have hu_mkQ : Y.mkQL u = q₁ := by
      rw [map_sub, hy₁0, sub_zero, Submodule.mkQL_apply, hx₁]
    have hu_norm : ‖u‖ ≤ 1 := by
      calc ‖u‖ = dist x₁ y₁ := (dist_eq_norm x₁ y₁).symm
        _ = infDist x₁ (Y : Set c₀) := hy₁dist
        _ = ‖Y.mkQL x₁‖ := (Submodule.norm_mkQL_apply Y x₁).symm
        _ = ‖q₁‖ := by rw [Submodule.mkQL_apply, hx₁]
        _ ≤ 1 := hq₁_norm
    have hf_u : f u = ‖f‖ := by
      change φ (Y.mkQL u) = ‖φ.comp Y.mkQL‖
      rw [hu_mkQ, hq₁_eval, Submodule.norm_comp_mkQL Y φ]
    have ht : Tendsto (fun k : ℕ ↦ ‖u k‖) atTop (𝓝 0) :=
      Nat.cofinite_eq_atTop ▸ u.tendsto_norm_cofinite
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2)))
    refine ⟨N, fun k hk ↦ ?_⟩
    by_contra hfk
    let s : ℝ := if 0 < f (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) k 1) then 1 / 2
      else -1 / 2
    let u' : c₀ := u + s • C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) k 1
    have hu'_norm : ‖u'‖ ≤ 1 := by
      refine (C0DirectSum.norm_le_iff zero_le_one).mpr fun j ↦ ?_
      rw [C0DirectSum.add_apply, C0DirectSum.smul_apply]
      by_cases hj : j = k
      · subst hj
        rw [C0DirectSum.single_eq_same, smul_eq_mul, mul_one]
        have hs_abs : |s| = 1 / 2 := by
          dsimp only [s]; split_ifs <;> norm_num
        have huk : |u j| < 1 / 2 := hN j hk
        calc ‖u j + s‖ = |u j + s| := rfl
          _ ≤ |u j| + |s| := abs_add_le _ _
          _ ≤ 1 / 2 + 1 / 2 := by linarith
          _ = 1 := by norm_num
      · rw [C0DirectSum.single_eq_of_ne hj, smul_zero, add_zero]
        exact (C0DirectSum.norm_apply_le_norm u j).trans hu_norm
    have hle : f u' ≤ ‖f‖ := by
      calc f u' ≤ ‖f u'‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖u'‖ := f.le_opNorm u'
        _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hu'_norm (norm_nonneg f)
        _ = ‖f‖ := mul_one _
    have hgt : ‖f‖ < f u' := by
      have hs_prod :
          0 < s * f (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) k 1) := by
        dsimp only [s]; split_ifs with h
        · positivity
        · have hneg : f (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) k 1) < 0 :=
            lt_of_le_of_ne (not_lt.mp h) hfk
          nlinarith
      dsimp only [u']
      rw [map_add, map_smul, smul_eq_mul, hf_u]
      linarith
    linarith

/-- **Remark 2.12** (`main.tex:349-354`), structural decomposition: every finite-codimensional
proximinal subspace `Y ≤ c₀` decomposes as `Y = F ⊕_∞ Z` for some `n > 0` and some closed
subspace `F ≤ ℓ_∞(n)`, meaning `x ∈ Y ↔ (x 0, ..., x (n - 1)) ∈ F`. -/
theorem finiteCodim_isProximinal_c0_decomposition
    {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    [FiniteDimensional ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)]
    (hY : NormedSpace.IsProximinal (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))) :
    ∃ (n : ℕ) (_ : 0 < n) (F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))),
      IsClosed (F : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ))) ∧
      ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
        x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F := by
  let c₀ := C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)
  let Q := c₀ ⧸ Y
  let : NormedAddCommGroup Q := Submodule.Quotient.normedAddCommGroup (S := Y) (hS := hY.isClosed)
  let d : ℕ := Module.finrank ℝ Q
  let B : Module.Basis (Fin d) ℝ Q := Module.finBasis ℝ Q
  let c : Fin d → StrongDual ℝ Q := fun j ↦
    { toLinearMap := B.coord j
      cont := (B.coord j).continuous_of_finiteDimensional }
  let f : Fin d → StrongDual ℝ c₀ := fun j ↦ (c j).comp Y.mkQL
  have hmem_iff : ∀ z : c₀, z ∈ Y ↔ ∀ j : Fin d, f j z = 0 := fun z ↦ by
    constructor
    · intro hz j
      have hz0 : Y.mkQL z = 0 := (Submodule.Quotient.mk_eq_zero Y).mpr hz
      change (c j) (Y.mkQL z) = 0
      rw [hz0, map_zero]
    · intro hfz
      have hq0 : Y.mkQL z = 0 := by
        rw [← B.sum_repr (Y.mkQL z)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : B.repr (Y.mkQL z) j = 0 := hfz j
        simp only [hj, zero_smul]
      exact (Submodule.Quotient.mk_eq_zero Y).mp hq0
  have hex : ∀ j : Fin d, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      f j (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) k 1) = 0 :=
    fun j ↦ eventually_apply_single_eq_zero_of_isProximinal hY (c j)
  choose N hN using hex
  let n : ℕ := max 1 (Finset.univ.sup N)
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  let F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ)) := Y.comap (padZeroC0 n).toLinearMap
  refine ⟨n, hn, F, Submodule.isClosed_of_finiteDimensional F, fun x ↦ ?_⟩
  have hfj_eq : ∀ j : Fin d, f j x = f j (padZeroC0 n (headProjC0 n x)) := by
    intro j
    have hsum : HasSum
        (fun k : ℕ ↦ f j (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) k (x k)))
        (f j x) :=
      x.hasSum_single.map (f j) (f j).continuous
    have hzero : ∀ k ∉ Finset.range n,
        f j (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) k (x k)) = 0 := by
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      have hle_N : N j ≤ k :=
        (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right 1 _).trans hk)
      have hsingle : C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) k (x k) =
          x k • C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) k 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hsingle, map_smul, smul_eq_mul, hN j k hle_N, mul_zero]
    rw [← hsum.tsum_eq, tsum_eq_sum hzero, ← map_sum,
      ← C0DirectSum.projFinset_eq_sum_single (Finset.range n) x, projFinset_eq_padZeroC0_headProjC0]
  rw [hmem_iff x, Submodule.mem_comap, LinearIsometry.coe_toLinearMap, hmem_iff]
  simp only [hfj_eq, headProjC0_eq_toLp]

private lemma exists_coord_in_interval_of_bounds
    {v y₀ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {B : Set ℝ} (hBne : B.Nonempty) (hBb : BddAbove B)
    (hBbel : BddBelow B) (hv : ∀ b ∈ B, |v - b| ≤ r₁ + r₂)
    (hy₀ : ∀ b ∈ B, |y₀ - b| ≤ r₂) :
    ∃ w : ℝ, |w - v| ≤ r₁ ∧ (∀ b ∈ B, |w - b| ≤ r₂) ∧ |w| ≤ max |y₀| |v| := by
  let L : ℝ := max (v - r₁) (sSup B - r₂)
  let U : ℝ := min (v + r₁) (sInf B + r₂)
  let w : ℝ := max L (min U 0)
  have hsSup_y₀ : sSup B - r₂ ≤ y₀ := by
    have h1 : sSup B ≤ y₀ + r₂ := csSup_le hBne fun b hb ↦ by
      have := abs_le.mp (hy₀ b hb); linarith
    linarith
  have hy₀_sInf : y₀ ≤ sInf B + r₂ := by
    have h1 : y₀ - r₂ ≤ sInf B := le_csInf hBne fun b hb ↦ by
      have := abs_le.mp (hy₀ b hb); linarith
    linarith
  have hvr₁_sInf : v - r₁ ≤ sInf B + r₂ := by
    have h1 : v - r₁ - r₂ ≤ sInf B := le_csInf hBne fun b hb ↦ by
      have := abs_le.mp (hv b hb); linarith
    linarith
  have hsSup_vr₁ : sSup B - r₂ ≤ v + r₁ := by
    have h1 : sSup B ≤ v + r₁ + r₂ := csSup_le hBne fun b hb ↦ by
      have := abs_le.mp (hv b hb); linarith
    linarith
  have hLU : L ≤ U :=
    max_le (le_min (by linarith) hvr₁_sInf)
      (le_min hsSup_vr₁ (hsSup_y₀.trans hy₀_sInf))
  refine ⟨w, abs_le.mpr ⟨by
      have := le_max_left (v - r₁) (sSup B - r₂)
      have := le_max_left L (min U 0)
      linarith,
    by
      have := min_le_left (v + r₁) (sInf B + r₂)
      have : w ≤ U := max_le hLU (min_le_left _ _)
      linarith⟩, fun b hb ↦ abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · have hb1 : b - r₂ ≤ sSup B - r₂ := sub_le_sub_right (le_csSup hBb hb) r₂
    have hL2 : sSup B - r₂ ≤ L := le_max_right _ _
    have hwL : L ≤ w := le_max_left _ _
    linarith
  · have hb2 : sInf B + r₂ ≤ b + r₂ := by linarith [csInf_le hBbel hb]
    have hU2 : U ≤ sInf B + r₂ := min_le_right _ _
    have hwU : w ≤ U := max_le hLU (min_le_left _ _)
    linarith
  · by_cases hL0 : 0 < L
    · have hw_eq : w = L := by
        have h0U : 0 ≤ U := hL0.le.trans hLU
        dsimp only [w]
        rw [min_eq_right h0U, max_eq_left hL0.le]
      rw [hw_eq, abs_of_pos hL0]
      dsimp only [L]
      rcases le_total (v - r₁) (sSup B - r₂) with h | h
      · rw [max_eq_right h]; exact hsSup_y₀.trans ((le_abs_self y₀).trans (le_max_left _ _))
      · rw [max_eq_left h]
        exact (by linarith : v - r₁ ≤ v).trans ((le_abs_self v).trans (le_max_right _ _))
    · by_cases hU0 : U < 0
      · have hw_eq : w = U := by
          dsimp only [w]
          rw [min_eq_left hU0.le, max_eq_right hLU]
        rw [hw_eq, abs_of_neg hU0]
        dsimp only [U]
        rcases le_total (v + r₁) (sInf B + r₂) with h | h
        · rw [min_eq_left h]
          exact (by linarith : -(v + r₁) ≤ -v).trans ((neg_le_abs v).trans (le_max_right _ _))
        · rw [min_eq_right h]
          exact (neg_le_neg hy₀_sInf).trans ((neg_le_abs y₀).trans (le_max_left _ _))
      · have hw0 : w = 0 := by
          dsimp only [w]
          rw [min_eq_right (not_lt.mp hU0), max_eq_right (not_lt.mp hL0)]
        rw [hw0, abs_zero]
        exact le_max_of_le_left (abs_nonneg _)

private lemma headTail_extend_c0
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F)
    {v y₀ : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)}
    {B : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)} (hBne : B.Nonempty) (hBb : IsBounded B)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hvB : chebyshevRadius (c0ToLpTopLi ℝ v) B ≤ r₁ + r₂)
    (hy₀B : (c0ToLpTopLi ℝ y₀) ∈ ballIntersectionSet B r₂)
    (hwhead : ∃ w₀ ∈ F,
      ‖w₀ - headProjC0 n v‖ ≤ r₁ ∧ ∀ b ∈ B, ‖w₀ - headProjLp n b‖ ≤ r₂) :
    ∃ w ∈ Y, ‖c0ToLpTopLi ℝ w - c0ToLpTopLi ℝ v‖ ≤ r₁ ∧
      (c0ToLpTopLi ℝ w) ∈ ballIntersectionSet B r₂ := by
  obtain ⟨w₀, hw₀F, hw₀v, hw₀B⟩ := hwhead
  have hBcoord_bdd : ∀ k : ℕ, ∃ R : ℝ, ∀ b ∈ B, |b k| ≤ R := by
    obtain ⟨R, hR⟩ := hBb.exists_norm_le
    exact fun k ↦ ⟨R, fun b hb ↦ (lp.norm_apply_le_norm top_ne_zero b k).trans (hR b hb)⟩
  have htail_ex : ∀ k : ℕ, ∃ wk : ℝ,
      |wk - v k| ≤ r₁ ∧ (∀ b ∈ B, |wk - b k| ≤ r₂) ∧ |wk| ≤ max |y₀ k| |v k| := by
    intro k
    let Bk : Set ℝ := (fun b : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ b k) '' B
    have ⟨b₀, hb₀⟩ := hBne
    have hBk_ne : Bk.Nonempty := ⟨b₀ k, b₀, hb₀, rfl⟩
    obtain ⟨R, hR⟩ := hBcoord_bdd k
    have hBk_bddA : BddAbove Bk :=
      ⟨R, by rintro _ ⟨b, hb, rfl⟩; exact (le_abs_self _).trans (hR b hb)⟩
    have hBk_bddB : BddBelow Bk :=
      ⟨-R, by rintro _ ⟨b, hb, rfl⟩; exact (neg_le_of_abs_le (hR b hb))⟩
    obtain ⟨wk, hwkv, hwkB, hwk_abs⟩ := exists_coord_in_interval_of_bounds hr₁ hBk_ne hBk_bddA
      hBk_bddB
      (by
        rintro _ ⟨b, hb, rfl⟩
        have h1 := (norm_sub_le_chebyshevRadius hBb hb).trans hvB
        have h2 := lp.norm_apply_le_norm top_ne_zero (c0ToLpTopLi ℝ v - b) k
        rw [lp.coeFn_sub, Pi.sub_apply, c0ToLpTopLi_apply] at h2
        exact h2.trans h1)
      (by
        rintro _ ⟨b, hb, rfl⟩
        have h1 := (chebyshevRadius_le_iff hBne hBb).mp hy₀B b hb
        have h2 := lp.norm_apply_le_norm top_ne_zero (c0ToLpTopLi ℝ y₀ - b) k
        rw [lp.coeFn_sub, Pi.sub_apply, c0ToLpTopLi_apply] at h2
        exact h2.trans h1)
    exact ⟨wk, hwkv, fun b hb ↦ hwkB (b k) ⟨b, hb, rfl⟩, hwk_abs⟩
  choose w_tail hw_tail_v hw_tail_B hw_tail_abs using htail_ex
  have hw_c0 : Tendsto (fun k : ℕ ↦ ‖if h : k < n then w₀ ⟨k, h⟩ else w_tail k‖)
      cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero' (g := fun k : ℕ ↦ max |y₀ k| |v k|)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop n] with k hk
      split_ifs with h
      · exact absurd h (not_lt.mpr hk)
      · exact hw_tail_abs k
    · have hy₀t : Tendsto (fun k : ℕ ↦ |y₀ k|) atTop (𝓝 0) :=
        Nat.cofinite_eq_atTop ▸ y₀.tendsto_norm_cofinite
      have hvt : Tendsto (fun k : ℕ ↦ |v k|) atTop (𝓝 0) :=
        Nat.cofinite_eq_atTop ▸ v.tendsto_norm_cofinite
      simpa only [max_self] using hy₀t.max hvt
  let w : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) :=
    C0DirectSum.mk (𝕜 := ℝ) (fun k ↦ if h : k < n then w₀ ⟨k, h⟩ else w_tail k) hw_c0
  have hw_apply : ∀ k : ℕ, w k = if h : k < n then w₀ ⟨k, h⟩ else w_tail k :=
    C0DirectSum.mk_apply _ _
  have hw_head : (WithLp.toLp ∞ fun i : Fin n ↦ w i.1) = w₀ := by
    ext i
    rw [PiLp.toLp_apply, hw_apply]
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  have hwY : w ∈ Y := (hdecomp w).mpr (hw_head ▸ hw₀F)
  refine ⟨w, hwY, ?_, ?_⟩
  · rw [← map_sub, (c0ToLpTopLi ℝ).norm_map, C0DirectSum.norm_le_iff hr₁.le]
    intro k
    rw [C0DirectSum.sub_apply]
    change |w k - v k| ≤ r₁
    rw [hw_apply]
    split_ifs with hk
    · have h1 : w₀ ⟨k, hk⟩ - v k = (w₀ - headProjC0 n v) ⟨k, hk⟩ := by
        simp [headProjC0_apply]
      rw [h1]
      exact (PiLp.norm_apply_le (w₀ - headProjC0 n v) ⟨k, hk⟩).trans hw₀v
    · exact hw_tail_v k
  · refine (chebyshevRadius_le_iff hBne hBb).mpr fun b hb ↦ ?_
    have hr₂_nn : 0 ≤ r₂ := (abs_nonneg _).trans (hw_tail_B 0 b hb)
    refine lp.norm_le_of_forall_le hr₂_nn fun k ↦ ?_
    change |w k - b k| ≤ r₂
    rw [hw_apply]
    split_ifs with hk
    · have h1 : w₀ ⟨k, hk⟩ - b k = (w₀ - headProjLp n b) ⟨k, hk⟩ := by
        simp [headProjLp_apply]
      rw [h1]
      exact (PiLp.norm_apply_le (w₀ - headProjLp n b) ⟨k, hk⟩).trans (hw₀B b hb)
    · exact hw_tail_B k b hb

private lemma c0_headTail_hasPropertyR1_forward
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    (hYclosed : IsClosed (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))))
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F)
    {ℱc₀ : Set (Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))}
    (hℱc₀ : ℱc₀ ⊆ closedBoundedSets _)
    {ℱn : Set (Set (PiLp ∞ (fun _ : Fin n ↦ ℝ)))} (hℱn : ℱn ⊆ closedBoundedSets _)
    (hproj : ∀ B ∈ ℱc₀, closure (headProjC0 n '' B) ∈ ℱn)
    (hR1 : HasPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) ℱn) :
    HasPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) ℱc₀ := by
  have hY_set : (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))) ∈ closedConvexSets _ :=
    ⟨⟨0, Y.zero_mem⟩, hYclosed, Y.convex⟩
  refine (hasPropertyR1_iff_strict hY_set hℱc₀).mpr fun v hv B hB r₁ r₂ hr₁ hr₂ hlt hinter ↦ ?_
  obtain ⟨hBne, _, hBb⟩ := hℱc₀ hB
  obtain ⟨y₀, hy₀S, hy₀Y⟩ := hinter
  let B' : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ)) := closure (headProjC0 n '' B)
  have hB'_b : IsBounded (headProjC0 n '' B) := (headProjC0 n).lipschitzWith.isBounded_image hBb
  have hvB' : chebyshevRadius (headProjC0 n v) B' < r₁ + r₂ := by
    rw [chebyshevRadius_closure _ (hBne.image _) hB'_b]
    refine (chebyshevRadius_image_le (headProjC0 n) (fun a b ↦ ?_) v hBne hBb).trans_lt hlt
    rw [← map_sub]; exact norm_headProjC0_le n (a - b)
  have hy₀B' : (ballIntersectionSet B' r₂ ∩ (F : Set _)).Nonempty := by
    refine ⟨headProjC0 n y₀, ?_, ?_⟩
    · change chebyshevRadius (headProjC0 n y₀) B' ≤ r₂
      rw [chebyshevRadius_closure _ (hBne.image _) hB'_b]
      refine (chebyshevRadius_image_le (headProjC0 n) (fun a b ↦ ?_) y₀ hBne hBb).trans hy₀S
      rw [← map_sub]; exact norm_headProjC0_le n (a - b)
    · rw [headProjC0_eq_toLp]
      exact (hdecomp y₀).mp hy₀Y
  have hFclosed : IsClosed (F : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ))) :=
    Submodule.isClosed_of_finiteDimensional F
  obtain ⟨w₀, ⟨hw₀F, hw₀ball⟩, hw₀S⟩ := (hasPropertyR1_iff_strict
    ⟨⟨0, F.zero_mem⟩, hFclosed, F.convex⟩ hℱn).mp hR1
    (headProjC0 n v) (by rw [headProjC0_eq_toLp]; exact (hdecomp v).mp hv)
    B' (hproj B hB) r₁ r₂ hr₁ hr₂ hvB' hy₀B'
  rw [mem_closedBall, dist_eq_norm] at hw₀ball
  obtain ⟨hB'_ne, _, hB'_bb⟩ := hℱn (hproj B hB)
  have hw₀S' : ∀ b ∈ c0ToLpTopLi ℝ '' B, ‖w₀ - headProjLp n b‖ ≤ r₂ := by
    rintro _ ⟨b, hb, rfl⟩
    exact (chebyshevRadius_le_iff hB'_ne hB'_bb).mp hw₀S (headProjC0 n b)
      (subset_closure ⟨b, hb, rfl⟩)
  have hc0_b : IsBounded (c0ToLpTopLi ℝ '' B) :=
    (c0ToLpTopLi ℝ).isometry.lipschitzWith.isBounded_image hBb
  obtain ⟨w, hwY, hwv, hwB⟩ := headTail_extend_c0 hdecomp (hBne.image _) hc0_b hr₁
    ((chebyshevRadius_image_eq_of_isometry (c0ToLpTopLi ℝ)
      (fun a b ↦ by rw [← map_sub, (c0ToLpTopLi ℝ).norm_map]) v B).trans_le hlt.le)
    (by
      change chebyshevRadius (c0ToLpTopLi ℝ y₀) (c0ToLpTopLi ℝ '' B) ≤ r₂
      rwa [chebyshevRadius_image_eq_of_isometry (c0ToLpTopLi ℝ)
        (fun a b ↦ by rw [← map_sub, (c0ToLpTopLi ℝ).norm_map]) y₀ B])
    ⟨w₀, hw₀F, hw₀ball, hw₀S'⟩
  refine ⟨w, ⟨hwY, mem_closedBall_iff_norm.mpr ?_⟩, ?_⟩
  · simpa only [← map_sub, (c0ToLpTopLi ℝ).norm_map] using hwv
  · change chebyshevRadius (c0ToLpTopLi ℝ w) (c0ToLpTopLi ℝ '' B) ≤ r₂ at hwB
    rwa [chebyshevRadius_image_eq_of_isometry (c0ToLpTopLi ℝ)
      (fun a b ↦ by rw [← map_sub, (c0ToLpTopLi ℝ).norm_map]) w B] at hwB

private lemma c0_headTail_hasStrongPropertyR1_forward
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F)
    {ℱc₀ : Set (Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))}
    (hℱc₀ : ℱc₀ ⊆ closedBoundedSets _)
    {ℱn : Set (Set (PiLp ∞ (fun _ : Fin n ↦ ℝ)))} (hℱn : ℱn ⊆ closedBoundedSets _)
    (hproj : ∀ B ∈ ℱc₀, closure (headProjC0 n '' B) ∈ ℱn)
    (hSR1 : HasStrongPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) ℱn) :
    HasStrongPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) ℱc₀ := by
  intro v hv B hB r₁ r₂ hr₁ hr₂ hle hinter
  obtain ⟨hBne, _, hBb⟩ := hℱc₀ hB
  obtain ⟨y₀, hy₀S, hy₀Y⟩ := hinter
  let B' : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ)) := closure (headProjC0 n '' B)
  have hB'_b : IsBounded (headProjC0 n '' B) := (headProjC0 n).lipschitzWith.isBounded_image hBb
  have hvB' : chebyshevRadius (headProjC0 n v) B' ≤ r₁ + r₂ := by
    rw [chebyshevRadius_closure _ (hBne.image _) hB'_b]
    refine (chebyshevRadius_image_le (headProjC0 n) (fun a b ↦ ?_) v hBne hBb).trans hle
    rw [← map_sub]; exact norm_headProjC0_le n (a - b)
  have hy₀B' : (ballIntersectionSet B' r₂ ∩ (F : Set _)).Nonempty := by
    refine ⟨headProjC0 n y₀, ?_, ?_⟩
    · change chebyshevRadius (headProjC0 n y₀) B' ≤ r₂
      rw [chebyshevRadius_closure _ (hBne.image _) hB'_b]
      refine (chebyshevRadius_image_le (headProjC0 n) (fun a b ↦ ?_) y₀ hBne hBb).trans hy₀S
      rw [← map_sub]; exact norm_headProjC0_le n (a - b)
    · rw [headProjC0_eq_toLp]
      exact (hdecomp y₀).mp hy₀Y
  obtain ⟨w₀, ⟨hw₀F, hw₀ball⟩, hw₀S⟩ := hSR1 (headProjC0 n v)
    (by rw [headProjC0_eq_toLp]; exact (hdecomp v).mp hv) B' (hproj B hB) r₁ r₂ hr₁ hr₂ hvB' hy₀B'
  rw [mem_closedBall, dist_eq_norm] at hw₀ball
  obtain ⟨hB'_ne, _, hB'_bb⟩ := hℱn (hproj B hB)
  have hw₀S' : ∀ b ∈ c0ToLpTopLi ℝ '' B, ‖w₀ - headProjLp n b‖ ≤ r₂ := by
    rintro _ ⟨b, hb, rfl⟩
    exact (chebyshevRadius_le_iff hB'_ne hB'_bb).mp hw₀S (headProjC0 n b)
      (subset_closure ⟨b, hb, rfl⟩)
  have hc0_b : IsBounded (c0ToLpTopLi ℝ '' B) :=
    (c0ToLpTopLi ℝ).isometry.lipschitzWith.isBounded_image hBb
  obtain ⟨w, hwY, hwv, hwB⟩ := headTail_extend_c0 hdecomp (hBne.image _) hc0_b hr₁
    ((chebyshevRadius_image_eq_of_isometry (c0ToLpTopLi ℝ)
      (fun a b ↦ by rw [← map_sub, (c0ToLpTopLi ℝ).norm_map]) v B).trans_le hle)
    (by
      change chebyshevRadius (c0ToLpTopLi ℝ y₀) (c0ToLpTopLi ℝ '' B) ≤ r₂
      rwa [chebyshevRadius_image_eq_of_isometry (c0ToLpTopLi ℝ)
        (fun a b ↦ by rw [← map_sub, (c0ToLpTopLi ℝ).norm_map]) y₀ B])
    ⟨w₀, hw₀F, hw₀ball, hw₀S'⟩
  refine ⟨w, ⟨hwY, mem_closedBall_iff_norm.mpr ?_⟩, ?_⟩
  · simpa only [← map_sub, (c0ToLpTopLi ℝ).norm_map] using hwv
  · change chebyshevRadius (c0ToLpTopLi ℝ w) (c0ToLpTopLi ℝ '' B) ≤ r₂ at hwB
    rwa [chebyshevRadius_image_eq_of_isometry (c0ToLpTopLi ℝ)
      (fun a b ↦ by rw [← map_sub, (c0ToLpTopLi ℝ).norm_map]) w B] at hwB

private lemma lpTop_headTail_hasPropertyR1_forward
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    (hYclosed : IsClosed (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))))
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F)
    {ℱinf : Set (Set (lp (fun _ : ℕ ↦ ℝ) ⊤))} (hℱinf : ℱinf ⊆ closedBoundedSets _)
    {ℱn : Set (Set (PiLp ∞ (fun _ : Fin n ↦ ℝ)))} (hℱn : ℱn ⊆ closedBoundedSets _)
    (hproj : ∀ B ∈ ℱinf, closure (headProjLp n '' B) ∈ ℱn)
    (hR1 : HasPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) ℱn) :
    HasPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤) (c0ToLpTopLi ℝ '' (Y : Set _)) ℱinf := by
  have hYinf_closed : IsClosed (c0ToLpTopLi ℝ '' (Y : Set _)) :=
    ((LinearIsometry.isComplete_image_iff (c0ToLpTopLi ℝ)).mpr hYclosed.isComplete).isClosed
  have hYinf_set : (c0ToLpTopLi ℝ '' (Y : Set _)) ∈ closedConvexSets (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
    ⟨⟨0, 0, Y.zero_mem, map_zero _⟩, hYinf_closed,
      Y.convex.linear_image (c0ToLpTopLi ℝ).toLinearMap⟩
  refine (hasPropertyR1_iff_strict hYinf_set hℱinf).mpr ?_
  rintro _ ⟨v, hv, rfl⟩ B hB r₁ r₂ hr₁ hr₂ hlt hinter
  obtain ⟨hBne, _, hBb⟩ := hℱinf hB
  obtain ⟨_, hy₀S, ⟨y₀, hy₀Y, rfl⟩⟩ := hinter
  let B' : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ)) := closure (headProjLp n '' B)
  have hB'_b : IsBounded (headProjLp n '' B) := (headProjLp n).lipschitzWith.isBounded_image hBb
  have hvB' : chebyshevRadius (headProjC0 n v) B' < r₁ + r₂ := by
    rw [chebyshevRadius_closure _ (hBne.image _) hB'_b]
    refine (chebyshevRadius_image_le (headProjLp n) (fun a b ↦ ?_)
      (c0ToLpTopLi ℝ v) hBne hBb).trans_lt hlt
    rw [← map_sub]; exact norm_headProjLp_le n (a - b)
  have hy₀B' : (ballIntersectionSet B' r₂ ∩ (F : Set _)).Nonempty := by
    refine ⟨headProjC0 n y₀, ?_, ?_⟩
    · change chebyshevRadius (headProjLp n (c0ToLpTopLi ℝ y₀)) B' ≤ r₂
      rw [chebyshevRadius_closure _ (hBne.image _) hB'_b]
      refine (chebyshevRadius_image_le (headProjLp n) (fun a b ↦ ?_)
        (c0ToLpTopLi ℝ y₀) hBne hBb).trans hy₀S
      rw [← map_sub]; exact norm_headProjLp_le n (a - b)
    · rw [headProjC0_eq_toLp]
      exact (hdecomp y₀).mp hy₀Y
  have hFclosed : IsClosed (F : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ))) :=
    Submodule.isClosed_of_finiteDimensional F
  obtain ⟨w₀, ⟨hw₀F, hw₀ball⟩, hw₀S⟩ := (hasPropertyR1_iff_strict
    ⟨⟨0, F.zero_mem⟩, hFclosed, F.convex⟩ hℱn).mp hR1
    (headProjC0 n v) (by rw [headProjC0_eq_toLp]; exact (hdecomp v).mp hv)
    B' (hproj B hB) r₁ r₂ hr₁ hr₂ hvB' hy₀B'
  rw [mem_closedBall, dist_eq_norm] at hw₀ball
  obtain ⟨hB'_ne, _, hB'_bb⟩ := hℱn (hproj B hB)
  have hw₀S' : ∀ b ∈ B, ‖w₀ - headProjLp n b‖ ≤ r₂ := fun b hb ↦
    (chebyshevRadius_le_iff hB'_ne hB'_bb).mp hw₀S (headProjLp n b)
      (subset_closure ⟨b, hb, rfl⟩)
  obtain ⟨w, hwY, hwv, hwB⟩ := headTail_extend_c0 hdecomp hBne hBb hr₁ hlt.le hy₀S
    ⟨w₀, hw₀F, hw₀ball, hw₀S'⟩
  exact ⟨c0ToLpTopLi ℝ w, ⟨⟨w, hwY, rfl⟩, mem_closedBall_iff_norm.mpr hwv⟩, hwB⟩

private lemma lpTop_headTail_hasStrongPropertyR1_forward
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F)
    {ℱinf : Set (Set (lp (fun _ : ℕ ↦ ℝ) ⊤))} (hℱinf : ℱinf ⊆ closedBoundedSets _)
    {ℱn : Set (Set (PiLp ∞ (fun _ : Fin n ↦ ℝ)))} (hℱn : ℱn ⊆ closedBoundedSets _)
    (hproj : ∀ B ∈ ℱinf, closure (headProjLp n '' B) ∈ ℱn)
    (hSR1 : HasStrongPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) ℱn) :
    HasStrongPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤) (c0ToLpTopLi ℝ '' (Y : Set _)) ℱinf := by
  rintro _ ⟨v, hv, rfl⟩ B hB r₁ r₂ hr₁ hr₂ hle hinter
  obtain ⟨hBne, _, hBb⟩ := hℱinf hB
  obtain ⟨_, hy₀S, ⟨y₀, hy₀Y, rfl⟩⟩ := hinter
  let B' : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ)) := closure (headProjLp n '' B)
  have hB'_b : IsBounded (headProjLp n '' B) := (headProjLp n).lipschitzWith.isBounded_image hBb
  have hvB' : chebyshevRadius (headProjC0 n v) B' ≤ r₁ + r₂ := by
    rw [chebyshevRadius_closure _ (hBne.image _) hB'_b]
    refine (chebyshevRadius_image_le (headProjLp n) (fun a b ↦ ?_)
      (c0ToLpTopLi ℝ v) hBne hBb).trans hle
    rw [← map_sub]; exact norm_headProjLp_le n (a - b)
  have hy₀B' : (ballIntersectionSet B' r₂ ∩ (F : Set _)).Nonempty := by
    refine ⟨headProjC0 n y₀, ?_, ?_⟩
    · change chebyshevRadius (headProjLp n (c0ToLpTopLi ℝ y₀)) B' ≤ r₂
      rw [chebyshevRadius_closure _ (hBne.image _) hB'_b]
      refine (chebyshevRadius_image_le (headProjLp n) (fun a b ↦ ?_)
        (c0ToLpTopLi ℝ y₀) hBne hBb).trans hy₀S
      rw [← map_sub]; exact norm_headProjLp_le n (a - b)
    · rw [headProjC0_eq_toLp]
      exact (hdecomp y₀).mp hy₀Y
  obtain ⟨w₀, ⟨hw₀F, hw₀ball⟩, hw₀S⟩ := hSR1 (headProjC0 n v)
    (by rw [headProjC0_eq_toLp]; exact (hdecomp v).mp hv) B' (hproj B hB) r₁ r₂ hr₁ hr₂ hvB' hy₀B'
  rw [mem_closedBall, dist_eq_norm] at hw₀ball
  obtain ⟨hB'_ne, _, hB'_bb⟩ := hℱn (hproj B hB)
  have hw₀S' : ∀ b ∈ B, ‖w₀ - headProjLp n b‖ ≤ r₂ := fun b hb ↦
    (chebyshevRadius_le_iff hB'_ne hB'_bb).mp hw₀S (headProjLp n b)
      (subset_closure ⟨b, hb, rfl⟩)
  obtain ⟨w, hwY, hwv, hwB⟩ := headTail_extend_c0 hdecomp hBne hBb hr₁ hle hy₀S
    ⟨w₀, hw₀F, hw₀ball, hw₀S'⟩
  exact ⟨c0ToLpTopLi ℝ w, ⟨⟨w, hwY, rfl⟩, mem_closedBall_iff_norm.mpr hwv⟩, hwB⟩

private lemma piLpTop_of_c0_headTail_step
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F)
    {v : PiLp ∞ (fun _ : Fin n ↦ ℝ)} (hv : v ∈ F)
    {B : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ))} (hBne : B.Nonempty) (hBb : IsBounded B)
    {r₁ r₂ δ₁ δ₂ : ℝ} (hle : chebyshevRadius v B ≤ r₁ + r₂)
    (hinter : (ballIntersectionSet B r₂ ∩ (F : Set _)).Nonempty)
    (hstep : ∀ v₀ ∈ Y,
      chebyshevRadius v₀ (padZeroC0 n '' B) ≤ r₁ + r₂ →
      (ballIntersectionSet (padZeroC0 n '' B) r₂ ∩ (Y : Set _)).Nonempty →
      ((Y : Set _) ∩ closedBall v₀ δ₁ ∩ ballIntersectionSet (padZeroC0 n '' B) δ₂).Nonempty) :
    ((F : Set _) ∩ closedBall v δ₁ ∩ ballIntersectionSet B δ₂).Nonempty := by
  have hiso : ∀ a b : PiLp ∞ (fun _ : Fin n ↦ ℝ), ‖padZeroC0 n a - padZeroC0 n b‖ = ‖a - b‖ :=
    fun a b ↦ by rw [← map_sub, (padZeroC0 n).norm_map]
  have hmemY : ∀ u ∈ F, padZeroC0 n u ∈ Y := fun u hu ↦ by
    rw [hdecomp, ← headProjC0_eq_toLp, headProjC0_padZeroC0]
    exact hu
  have hBb' : IsBounded (padZeroC0 n '' B) :=
    (padZeroC0 n).isometry.lipschitzWith.isBounded_image hBb
  obtain ⟨y₀, hy₀S, hy₀F⟩ := hinter
  obtain ⟨z, ⟨hzY, hzball⟩, hzS⟩ := hstep (padZeroC0 n v) (hmemY v hv)
    ((chebyshevRadius_image_eq_of_isometry (padZeroC0 n) hiso v B).trans_le hle)
    ⟨padZeroC0 n y₀, (chebyshevRadius_image_eq_of_isometry (padZeroC0 n) hiso y₀ B).trans_le hy₀S,
      hmemY y₀ hy₀F⟩
  rw [mem_closedBall, dist_eq_norm] at hzball
  refine ⟨headProjC0 n z, ⟨by rw [headProjC0_eq_toLp]; exact (hdecomp z).mp hzY, ?_⟩,
      (chebyshevRadius_le_iff hBne hBb).mpr fun b hb ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm, ← headProjC0_padZeroC0 n v, ← map_sub]
    exact (norm_headProjC0_le n _).trans hzball
  · rw [← headProjC0_padZeroC0 n b, ← map_sub]
    exact (norm_headProjC0_le n _).trans
      ((chebyshevRadius_le_iff (hBne.image _) hBb').mp hzS (padZeroC0 n b) ⟨b, hb, rfl⟩)

private lemma piLpTop_of_lpTop_headTail_step
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F)
    {v : PiLp ∞ (fun _ : Fin n ↦ ℝ)} (hv : v ∈ F)
    {B : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ))} (hBne : B.Nonempty) (hBb : IsBounded B)
    {r₁ r₂ δ₁ δ₂ : ℝ} (hle : chebyshevRadius v B ≤ r₁ + r₂)
    (hinter : (ballIntersectionSet B r₂ ∩ (F : Set _)).Nonempty)
    (hstep : ∀ v₀ ∈ c0ToLpTopLi ℝ '' (Y : Set _),
      chebyshevRadius v₀ ((fun u ↦ c0ToLpTopLi ℝ (padZeroC0 n u)) '' B) ≤ r₁ + r₂ →
      (ballIntersectionSet ((fun u ↦ c0ToLpTopLi ℝ (padZeroC0 n u)) '' B) r₂ ∩
        (c0ToLpTopLi ℝ '' (Y : Set _))).Nonempty →
      ((c0ToLpTopLi ℝ '' (Y : Set _)) ∩ closedBall v₀ δ₁ ∩
        ballIntersectionSet ((fun u ↦ c0ToLpTopLi ℝ (padZeroC0 n u)) '' B) δ₂).Nonempty) :
    ((F : Set _) ∩ closedBall v δ₁ ∩ ballIntersectionSet B δ₂).Nonempty := by
  let emb : PiLp ∞ (fun _ : Fin n ↦ ℝ) →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    (c0ToLpTopLi ℝ).comp (padZeroC0 n)
  have hiso : ∀ a b : PiLp ∞ (fun _ : Fin n ↦ ℝ), ‖emb a - emb b‖ = ‖a - b‖ :=
    fun a b ↦ by rw [← map_sub, emb.norm_map]
  have hmemY : ∀ u ∈ F, emb u ∈ c0ToLpTopLi ℝ '' (Y : Set _) := fun u hu ↦
    ⟨padZeroC0 n u,
      by
        change padZeroC0 n u ∈ Y
        rw [hdecomp, ← headProjC0_eq_toLp, headProjC0_padZeroC0]
        exact hu,
      rfl⟩
  have hBb' : IsBounded (emb '' B) := emb.isometry.lipschitzWith.isBounded_image hBb
  obtain ⟨y₀, hy₀S, hy₀F⟩ := hinter
  obtain ⟨z, ⟨⟨w, hwY, rfl⟩, hzball⟩, hzS⟩ := hstep (emb v) (hmemY v hv)
    ((chebyshevRadius_image_eq_of_isometry emb hiso v B).trans_le hle)
    ⟨emb y₀, (chebyshevRadius_image_eq_of_isometry emb hiso y₀ B).trans_le hy₀S, hmemY y₀ hy₀F⟩
  rw [mem_closedBall, dist_eq_norm] at hzball
  refine ⟨headProjLp n (c0ToLpTopLi ℝ w),
      ⟨by rw [headProjLp_c0ToLpTop_eq_toLp]; exact (hdecomp w).mp hwY, ?_⟩,
      (chebyshevRadius_le_iff hBne hBb).mpr fun b hb ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm, ← headProjLp_c0ToLpTop_padZeroC0 n v, ← map_sub]
    exact (norm_headProjLp_le n _).trans hzball
  · rw [← headProjLp_c0ToLpTop_padZeroC0 n b, ← map_sub]
    exact (norm_headProjLp_le n _).trans
      ((chebyshevRadius_le_iff (hBne.image _) hBb').mp hzS (emb b) ⟨b, hb, rfl⟩)

private lemma c0_headTail_closedBoundedSets_iff_piLpTop
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    (hYclosed : IsClosed (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))))
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F) :
    (HasPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (closedBoundedSets _) ↔
      HasPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (closedBoundedSets _)) ∧
    (HasStrongPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (closedBoundedSets _) ↔
      HasStrongPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (closedBoundedSets _)) := by
  have hproj : ∀ B ∈ closedBoundedSets (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)),
      closure (headProjC0 n '' B) ∈ closedBoundedSets (PiLp ∞ (fun _ : Fin n ↦ ℝ)) :=
    fun B hB ↦ ⟨(hB.1.image _).closure, isClosed_closure,
      ((headProjC0 n).lipschitzWith.isBounded_image hB.2.2).closure⟩
  have hemb_cb : ∀ B ∈ closedBoundedSets (PiLp ∞ (fun _ : Fin n ↦ ℝ)),
      padZeroC0 n '' B ∈ closedBoundedSets (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) :=
    fun B hB ↦ ⟨hB.1.image _, (padZeroC0 n).isometry.isClosedEmbedding.isClosedMap _ hB.2.1,
      (padZeroC0 n).isometry.lipschitzWith.isBounded_image hB.2.2⟩
  refine ⟨⟨fun hR1 v hv B hB r₁ r₂ hr₁ hr₂ hle hinter ε hε ↦ ?_,
      c0_headTail_hasPropertyR1_forward hYclosed hdecomp Subset.rfl Subset.rfl hproj⟩,
    ⟨fun hSR1 v hv B hB r₁ r₂ hr₁ hr₂ hle hinter ↦ ?_,
      c0_headTail_hasStrongPropertyR1_forward hdecomp Subset.rfl Subset.rfl hproj⟩⟩
  · exact piLpTop_of_c0_headTail_step hdecomp hv hB.1 hB.2.2 hle hinter fun v₀ hv₀ hle₀ hinter₀ ↦
      hR1 v₀ hv₀ _ (hemb_cb B hB) r₁ r₂ hr₁ hr₂ hle₀ hinter₀ ε hε
  · exact piLpTop_of_c0_headTail_step hdecomp hv hB.1 hB.2.2 hle hinter fun v₀ hv₀ hle₀ hinter₀ ↦
      hSR1 v₀ hv₀ _ (hemb_cb B hB) r₁ r₂ hr₁ hr₂ hle₀ hinter₀

private lemma c0_headTail_finiteSets_iff_piLpTop
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    (hYclosed : IsClosed (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))))
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F) :
    (HasPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (finiteSets _) ↔
      HasPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (finiteSets _)) ∧
    (HasStrongPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (finiteSets _) ↔
      HasStrongPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (finiteSets _)) := by
  have hproj : ∀ B ∈ finiteSets (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)),
      closure (headProjC0 n '' B) ∈ finiteSets (PiLp ∞ (fun _ : Fin n ↦ ℝ)) := fun B hB ↦ by
    rw [(hB.2.image _).isClosed.closure_eq]
    exact ⟨hB.1.image _, hB.2.image _⟩
  refine ⟨⟨fun hR1 v hv B hB r₁ r₂ hr₁ hr₂ hle hinter ε hε ↦ ?_,
      c0_headTail_hasPropertyR1_forward hYclosed hdecomp (finiteSets_subset_closedBoundedSets _)
        (finiteSets_subset_closedBoundedSets _) hproj⟩,
    ⟨fun hSR1 v hv B hB r₁ r₂ hr₁ hr₂ hle hinter ↦ ?_,
      c0_headTail_hasStrongPropertyR1_forward hdecomp (finiteSets_subset_closedBoundedSets _)
        (finiteSets_subset_closedBoundedSets _) hproj⟩⟩
  · exact piLpTop_of_c0_headTail_step hdecomp hv hB.1 hB.2.isBounded hle hinter
      fun v₀ hv₀ hle₀ hinter₀ ↦
        hR1 v₀ hv₀ _ ⟨hB.1.image _, hB.2.image _⟩ r₁ r₂ hr₁ hr₂ hle₀ hinter₀ ε hε
  · exact piLpTop_of_c0_headTail_step hdecomp hv hB.1 hB.2.isBounded hle hinter
      fun v₀ hv₀ hle₀ hinter₀ ↦
        hSR1 v₀ hv₀ _ ⟨hB.1.image _, hB.2.image _⟩ r₁ r₂ hr₁ hr₂ hle₀ hinter₀

private lemma lpTop_headTail_closedBoundedSets_iff_piLpTop
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    (hYclosed : IsClosed (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))))
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F) :
    (HasPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤) (c0ToLpTopLi ℝ '' (Y : Set _)) (closedBoundedSets _) ↔
      HasPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (closedBoundedSets _)) ∧
    (HasStrongPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤) (c0ToLpTopLi ℝ '' (Y : Set _))
        (closedBoundedSets _) ↔
      HasStrongPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (closedBoundedSets _)) := by
  let emb : PiLp ∞ (fun _ : Fin n ↦ ℝ) →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    (c0ToLpTopLi ℝ).comp (padZeroC0 n)
  have hproj : ∀ B ∈ closedBoundedSets (lp (fun _ : ℕ ↦ ℝ) ⊤),
      closure (headProjLp n '' B) ∈ closedBoundedSets (PiLp ∞ (fun _ : Fin n ↦ ℝ)) :=
    fun B hB ↦ ⟨(hB.1.image _).closure, isClosed_closure,
      ((headProjLp n).lipschitzWith.isBounded_image hB.2.2).closure⟩
  have hemb_cb : ∀ B ∈ closedBoundedSets (PiLp ∞ (fun _ : Fin n ↦ ℝ)),
      emb '' B ∈ closedBoundedSets (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
    fun B hB ↦ ⟨hB.1.image _, emb.isometry.isClosedEmbedding.isClosedMap _ hB.2.1,
      emb.isometry.lipschitzWith.isBounded_image hB.2.2⟩
  refine ⟨⟨fun hR1 v hv B hB r₁ r₂ hr₁ hr₂ hle hinter ε hε ↦ ?_,
      lpTop_headTail_hasPropertyR1_forward hYclosed hdecomp Subset.rfl Subset.rfl hproj⟩,
    ⟨fun hSR1 v hv B hB r₁ r₂ hr₁ hr₂ hle hinter ↦ ?_,
      lpTop_headTail_hasStrongPropertyR1_forward hdecomp Subset.rfl Subset.rfl hproj⟩⟩
  · exact piLpTop_of_lpTop_headTail_step hdecomp hv hB.1 hB.2.2 hle hinter
      fun v₀ hv₀ hle₀ hinter₀ ↦ hR1 v₀ hv₀ _ (hemb_cb B hB) r₁ r₂ hr₁ hr₂ hle₀ hinter₀ ε hε
  · exact piLpTop_of_lpTop_headTail_step hdecomp hv hB.1 hB.2.2 hle hinter
      fun v₀ hv₀ hle₀ hinter₀ ↦ hSR1 v₀ hv₀ _ (hemb_cb B hB) r₁ r₂ hr₁ hr₂ hle₀ hinter₀

private lemma lpTop_headTail_finiteSets_iff_piLpTop
    {n : ℕ} {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    (hYclosed : IsClosed (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))))
    {F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))}
    (hdecomp : ∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
      x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F) :
    (HasPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤) (c0ToLpTopLi ℝ '' (Y : Set _)) (finiteSets _) ↔
      HasPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (finiteSets _)) ∧
    (HasStrongPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤) (c0ToLpTopLi ℝ '' (Y : Set _)) (finiteSets _) ↔
      HasStrongPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (finiteSets _)) := by
  have hproj : ∀ B ∈ finiteSets (lp (fun _ : ℕ ↦ ℝ) ⊤),
      closure (headProjLp n '' B) ∈ finiteSets (PiLp ∞ (fun _ : Fin n ↦ ℝ)) := fun B hB ↦ by
    rw [(hB.2.image _).isClosed.closure_eq]
    exact ⟨hB.1.image _, hB.2.image _⟩
  refine ⟨⟨fun hR1 v hv B hB r₁ r₂ hr₁ hr₂ hle hinter ε hε ↦ ?_,
      lpTop_headTail_hasPropertyR1_forward hYclosed hdecomp (finiteSets_subset_closedBoundedSets _)
        (finiteSets_subset_closedBoundedSets _) hproj⟩,
    ⟨fun hSR1 v hv B hB r₁ r₂ hr₁ hr₂ hle hinter ↦ ?_,
      lpTop_headTail_hasStrongPropertyR1_forward hdecomp (finiteSets_subset_closedBoundedSets _)
        (finiteSets_subset_closedBoundedSets _) hproj⟩⟩
  · exact piLpTop_of_lpTop_headTail_step hdecomp hv hB.1 hB.2.isBounded hle hinter
      fun v₀ hv₀ hle₀ hinter₀ ↦
        hR1 v₀ hv₀ _ ⟨hB.1.image _, hB.2.image _⟩ r₁ r₂ hr₁ hr₂ hle₀ hinter₀ ε hε
  · exact piLpTop_of_lpTop_headTail_step hdecomp hv hB.1 hB.2.isBounded hle hinter
      fun v₀ hv₀ hle₀ hinter₀ ↦
        hSR1 v₀ hv₀ _ ⟨hB.1.image _, hB.2.image _⟩ r₁ r₂ hr₁ hr₂ hle₀ hinter₀

/-- **Remark 2.12(a)** (`main.tex:349-354`), property-$(R_1)$ part: a finite-codimensional
proximinal subspace `Y ≤ c₀` decomposes as `Y = F ⊕_∞ Z` for some `n > 0` and closed subspace
`F ≤ ℓ_∞(n)` such that `(c₀, Y, ℬ(c₀))` exhibits property-$(R_1)$ iff `(ℓ_∞(n), F, ℬ(ℓ_∞(n)))`
exhibits property-$(R_1)$. -/
theorem hasPropertyR1_finiteCodim_isProximinal_c0_iff_piLpTop
    {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    [FiniteDimensional ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)]
    (hY : NormedSpace.IsProximinal (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))) :
    ∃ (n : ℕ) (_ : 0 < n) (F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))),
      IsClosed (F : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ))) ∧
      (∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
        x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F) ∧
      (HasPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (closedBoundedSets _) ↔
        HasPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (closedBoundedSets _)) := by
  obtain ⟨n, hn, F, hFclosed, hdecomp⟩ := finiteCodim_isProximinal_c0_decomposition hY
  exact ⟨n, hn, F, hFclosed, hdecomp,
    (c0_headTail_closedBoundedSets_iff_piLpTop hY.isClosed hdecomp).1⟩

/-- **Remark 2.12(a)** (`main.tex:349-354`), strong property-$(R_1)$ part: a finite-codimensional
proximinal subspace `Y ≤ c₀` decomposes as `Y = F ⊕_∞ Z` for some `n > 0` and closed subspace
`F ≤ ℓ_∞(n)` such that `(c₀, Y, ℬ(c₀))` exhibits strong property-$(R_1)$ iff
`(ℓ_∞(n), F, ℬ(ℓ_∞(n)))` exhibits strong property-$(R_1)$. -/
theorem hasStrongPropertyR1_finiteCodim_isProximinal_c0_iff_piLpTop
    {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    [FiniteDimensional ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)]
    (hY : NormedSpace.IsProximinal (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))) :
    ∃ (n : ℕ) (_ : 0 < n) (F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))),
      IsClosed (F : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ))) ∧
      (∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
        x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F) ∧
      (HasStrongPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (closedBoundedSets _) ↔
        HasStrongPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (closedBoundedSets _)) := by
  obtain ⟨n, hn, F, hFclosed, hdecomp⟩ := finiteCodim_isProximinal_c0_decomposition hY
  exact ⟨n, hn, F, hFclosed, hdecomp,
    (c0_headTail_closedBoundedSets_iff_piLpTop hY.isClosed hdecomp).2⟩

/-- Finite-set version of Remark 2.12(a) (`main.tex:349-354`) for property-$(R_1)$ on `c₀`. -/
theorem hasPropertyR1_finiteCodim_isProximinal_c0_finiteSets_iff_piLpTop
    {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    [FiniteDimensional ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)]
    (hY : NormedSpace.IsProximinal (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))) :
    ∃ (n : ℕ) (_ : 0 < n) (F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))),
      IsClosed (F : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ))) ∧
      (∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
        x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F) ∧
      (HasPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (finiteSets _) ↔
        HasPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (finiteSets _)) := by
  obtain ⟨n, hn, F, hFclosed, hdecomp⟩ := finiteCodim_isProximinal_c0_decomposition hY
  exact ⟨n, hn, F, hFclosed, hdecomp,
    (c0_headTail_finiteSets_iff_piLpTop hY.isClosed hdecomp).1⟩

/-- Finite-set version of Remark 2.12(a) (`main.tex:349-354`) for strong property-$(R_1)$ on
`c₀`. -/
theorem hasStrongPropertyR1_finiteCodim_isProximinal_c0_finiteSets_iff_piLpTop
    {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    [FiniteDimensional ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)]
    (hY : NormedSpace.IsProximinal (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))) :
    ∃ (n : ℕ) (_ : 0 < n) (F : Submodule ℝ (PiLp ∞ (fun _ : Fin n ↦ ℝ))),
      IsClosed (F : Set (PiLp ∞ (fun _ : Fin n ↦ ℝ))) ∧
      (∀ x : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ),
        x ∈ Y ↔ (WithLp.toLp ∞ fun i : Fin n ↦ x i.1) ∈ F) ∧
      (HasStrongPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (finiteSets _) ↔
        HasStrongPropertyR1 (PiLp ∞ (fun _ : Fin n ↦ ℝ)) (F : Set _) (finiteSets _)) := by
  obtain ⟨n, hn, F, hFclosed, hdecomp⟩ := finiteCodim_isProximinal_c0_decomposition hY
  exact ⟨n, hn, F, hFclosed, hdecomp,
    (c0_headTail_finiteSets_iff_piLpTop hY.isClosed hdecomp).2⟩

/-- **Remark 2.12(b)** (`main.tex:349-354`), property-$(R_1)$ part: if `Y` is a finite-codimensional
proximinal subspace of `c₀`, then `(c₀, Y, ℬ(c₀))` exhibits property-$(R_1)$ iff
`(ℓ_∞, Y, ℬ(ℓ_∞))` exhibits property-$(R_1)$. -/
theorem hasPropertyR1_finiteCodim_isProximinal_c0_iff_lpTop
    {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    [FiniteDimensional ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)]
    (hY : NormedSpace.IsProximinal (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))) :
    HasPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (closedBoundedSets _) ↔
      HasPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤)
        (c0ToLpTopLi ℝ '' (Y : Set _)) (closedBoundedSets (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  obtain ⟨n, -, F, -, hdecomp⟩ := finiteCodim_isProximinal_c0_decomposition hY
  exact (c0_headTail_closedBoundedSets_iff_piLpTop hY.isClosed hdecomp).1.trans
    (lpTop_headTail_closedBoundedSets_iff_piLpTop hY.isClosed hdecomp).1.symm

/-- **Remark 2.12(b)** (`main.tex:349-354`), strong property-$(R_1)$ part: if `Y` is a
finite-codimensional proximinal subspace of `c₀`, then `(c₀, Y, ℬ(c₀))` exhibits strong
property-$(R_1)$ iff `(ℓ_∞, Y, ℬ(ℓ_∞))` exhibits strong property-$(R_1)$. -/
theorem hasStrongPropertyR1_finiteCodim_isProximinal_c0_iff_lpTop
    {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    [FiniteDimensional ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)]
    (hY : NormedSpace.IsProximinal (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))) :
    HasStrongPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (closedBoundedSets _) ↔
      HasStrongPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤)
        (c0ToLpTopLi ℝ '' (Y : Set _)) (closedBoundedSets (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  obtain ⟨n, -, F, -, hdecomp⟩ := finiteCodim_isProximinal_c0_decomposition hY
  exact (c0_headTail_closedBoundedSets_iff_piLpTop hY.isClosed hdecomp).2.trans
    (lpTop_headTail_closedBoundedSets_iff_piLpTop hY.isClosed hdecomp).2.symm

/-- Finite-set version of Remark 2.12(b) (`main.tex:349-354`) for property-$(R_1)$. -/
theorem hasPropertyR1_finiteCodim_isProximinal_c0_finiteSets_iff_lpTop
    {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    [FiniteDimensional ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)]
    (hY : NormedSpace.IsProximinal (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))) :
    HasPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (finiteSets _) ↔
      HasPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤)
        (c0ToLpTopLi ℝ '' (Y : Set _)) (finiteSets (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  obtain ⟨n, -, F, -, hdecomp⟩ := finiteCodim_isProximinal_c0_decomposition hY
  exact (c0_headTail_finiteSets_iff_piLpTop hY.isClosed hdecomp).1.trans
    (lpTop_headTail_finiteSets_iff_piLpTop hY.isClosed hdecomp).1.symm

/-- Finite-set version of Remark 2.12(b) (`main.tex:349-354`) for strong property-$(R_1)$. -/
theorem hasStrongPropertyR1_finiteCodim_isProximinal_c0_finiteSets_iff_lpTop
    {Y : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ))}
    [FiniteDimensional ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) ⧸ Y)]
    (hY : NormedSpace.IsProximinal (Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)))) :
    HasStrongPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (Y : Set _) (finiteSets _) ↔
      HasStrongPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤)
        (c0ToLpTopLi ℝ '' (Y : Set _)) (finiteSets (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  obtain ⟨n, -, F, -, hdecomp⟩ := finiteCodim_isProximinal_c0_decomposition hY
  exact (c0_headTail_finiteSets_iff_piLpTop hY.isClosed hdecomp).2.trans
    (lpTop_headTail_finiteSets_iff_piLpTop hY.isClosed hdecomp).2.symm

end Remark212

end Papers.arxiv_2207_09623
