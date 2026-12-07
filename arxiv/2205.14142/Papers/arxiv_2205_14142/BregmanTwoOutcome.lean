module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14142.Defs
import Papers.arxiv_2205_14142.Bregman
import Papers.arxiv_2205_14142.BregmanConvex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Compactness.Compact

/-!
# Arbitrary Convex 2-Outcome Lemma D.2 via Relative Interior

This module proves Lemma D.2 (`lem:non-const_estim`) for **arbitrary** convex parameter domains
`Θ ⊆ E` in finite dimensions (`[FiniteDimensional ℝ E]`) whenever the outcome space is binary
(`Bool`), without any `IsOpen Θ` or `IsClosed Θ` hypothesis.

The key geometric ingredient is that every nonempty convex subset `Θ ⊆ E` of a finite-dimensional
real inner product space has a relative interior point `θ₀ ∈ Θ` (an interior point inside the
closed affine hull of `Θ`). For any non-proportional binary probability family `p : E → Bool → ℝ`,
`p(θ₀, false)` must differ from at least one of `p(θ₁, false)` or `p(θ₂, false)`, yielding a
non-proportional pair `{θ₀, u}` anchored at a relative interior point `θ₀`. Trapping two-point
Bregman minimizers inside a small relative ball around `θ₀` then produces an admissible
distinguishing estimator `est : Bool → E` with `est false ≠ est true`.

This directly removes all topological hypotheses from Lemma 5.2 (`lem:const_prob_inadmis`) and the
Section 5 identity-measurement corollary for general Bregman divergences on `Θ ⊆ ℝ^N`.
-/

public section

namespace Papers.arxiv_2205_14142

open Finset Filter
open Cslib.MachineLearning.OnlineLearning.OCO
open scoped Topology RealInnerProductSpace

/-- Every nonempty convex subset `Θ` of a finite-dimensional real inner product space has a
relative interior ball: there exist a closed affine-hull superset `W ⊇ Θ` (closed under affine
combinations), a point `θ₀ ∈ Θ`, and `r₀ > 0` such that `Metric.closedBall θ₀ r₀ ∩ W ⊆ Θ`. -/
private theorem exists_relInterior_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Θ : Set E} (hΘ : Convex ℝ Θ) {v₀ : E} (hv₀ : v₀ ∈ Θ) :
    ∃ (W : Set E) (θ₀ : E) (r₀ : ℝ),
      IsClosed W ∧ Θ ⊆ W ∧
      (∀ x ∈ W, ∀ y ∈ W, ∀ a b : ℝ, a + b = 1 → a • x + b • y ∈ W) ∧
      θ₀ ∈ Θ ∧ 0 < r₀ ∧ Metric.closedBall θ₀ r₀ ∩ W ⊆ Θ := by
  classical
  let Sdiff : Set E := (fun x => x - v₀) '' Θ
  let V : Submodule ℝ E := Submodule.span ℝ Sdiff
  let W : Set E := {y : E | y - v₀ ∈ V}
  have hW_closed : IsClosed W :=
    V.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  have hΘ_sub_W : Θ ⊆ W := fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
  have hW_aff : ∀ x ∈ W, ∀ y ∈ W, ∀ a b : ℝ, a + b = 1 → a • x + b • y ∈ W := by
    intro x hx y hy a b hab
    change (a • x + b • y) - v₀ ∈ V
    have hid : (a • x + b • y) - v₀ = a • (x - v₀) + b • (y - v₀) := by
      have hv : v₀ = (a + b) • v₀ := by rw [hab, one_smul]
      calc (a • x + b • y) - v₀ = (a • x + b • y) - (a + b) • v₀ := by rw [← hv]
        _ = a • (x - v₀) + b • (y - v₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hid]
    exact V.add_mem (V.smul_mem a hx) (V.smul_mem b hy)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ Sdiff
  have : Fintype s := FiniteDimensional.fintypeBasisIndex (Module.Basis.span hs_li)
  have hs_fin : s.Finite := Set.toFinite s
  let m : ℕ := hs_fin.toFinset.card
  let e : Fin m ≃ hs_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let w : Fin m → E := fun i => (e i).1
  have hw_mem_Sdiff : ∀ i : Fin m, w i ∈ Sdiff := fun i =>
    hs_sub (hs_fin.mem_toFinset.mp (e i).2)
  have hw_mem_V : ∀ i : Fin m, w i ∈ V := fun i => Submodule.subset_span (hw_mem_Sdiff i)
  choose v hv_mem hv_eq using hw_mem_Sdiff
  let wV : Fin m → V := fun i => ⟨w i, hw_mem_V i⟩
  have hwV_li : LinearIndependent ℝ wV := by
    have hcomp : ((↑) : V → E) ∘ wV = (fun x : s => (x : E)) ∘
        (fun i : Fin m => ⟨w i, hs_fin.mem_toFinset.mp (e i).2⟩) := rfl
    have hinj : Function.Injective (fun i : Fin m =>
        (⟨w i, hs_fin.mem_toFinset.mp (e i).2⟩ : s)) := by
      intro i j hij
      apply e.injective
      exact Subtype.ext (congrArg (fun x : s => (x : E)) hij)
    have hliE : LinearIndependent ℝ (((↑) : V → E) ∘ wV) := by
      rw [hcomp]
      exact hs_li.comp _ hinj
    exact LinearIndependent.of_comp V.subtype hliE
  have hwV_span : ⊤ ≤ Submodule.span ℝ (Set.range wV) := by
    intro u _
    have hu_span : (u : E) ∈ Submodule.span ℝ s := by rw [hs_span]; exact u.2
    have hrange : V.subtype '' Set.range wV = s := by
      ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact hs_fin.mem_toFinset.mp (e i).2
      · intro hx
        let j : hs_fin.toFinset := ⟨x, hs_fin.mem_toFinset.mpr hx⟩
        refine ⟨wV (e.symm j), ⟨e.symm j, rfl⟩, ?_⟩
        change (e (e.symm j)).1 = x
        simp [j]
    have hmap : Submodule.map V.subtype (Submodule.span ℝ (Set.range wV)) = Submodule.span ℝ s := by
      rw [Submodule.map_span, hrange]
    have hu_in_map : (u : E) ∈ Submodule.map V.subtype (Submodule.span ℝ (Set.range wV)) := by
      rwa [hmap]
    obtain ⟨u', hu'_mem, hu'_eq⟩ := hu_in_map
    have : u' = u := Subtype.ext hu'_eq
    rwa [← this]
  let b : Module.Basis (Fin m) ℝ V := Module.Basis.mk hwV_li hwV_span
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have h2m1_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) ^ 2 := by nlinarith
  let pts : Fin (m + 1) → E := Fin.cons v₀ v
  have hpts_mem : ∀ j : Fin (m + 1), pts j ∈ Θ := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [pts] using hv₀
    · simpa [pts] using hv_mem i
  let θ₀ : E := ∑ j : Fin (m + 1), (1 / ((m : ℝ) + 1)) • pts j
  have hθ₀_mem : θ₀ ∈ Θ := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))), (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
      fun _ _ => div_nonneg zero_le_one hm1_pos.le
    have hsum : ∑ _j : Fin (m + 1), (1 / ((m : ℝ) + 1)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hm1_pos.ne']
    exact hΘ.sum_mem hnn hsum (fun j _ => hpts_mem j)
  let coordLin : V →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun u i => b.repr u i
      map_add' := fun u₁ u₂ => by ext i; simp
      map_smul' := fun r u => by ext i; simp }
  let coordCLM : V →L[ℝ] (Fin m → ℝ) := coordLin.toContinuousLinearMap
  let C : ℝ := ‖coordCLM‖ + 1
  have hC_pos : 0 < C := by dsimp only [C]; linarith [norm_nonneg coordCLM]
  let r₀ : ℝ := 1 / (2 * ((m : ℝ) + 1) ^ 2 * C)
  have hr₀_pos : 0 < r₀ := div_pos zero_lt_one (mul_pos h2m1_pos hC_pos)
  refine ⟨W, θ₀, r₀, hW_closed, hΘ_sub_W, hW_aff, hθ₀_mem, hr₀_pos, ?_⟩
  intro y ⟨hy_ball, hy_W⟩
  have hθ₀_W : θ₀ ∈ W := hΘ_sub_W hθ₀_mem
  have hy_sub_V : y - θ₀ ∈ V := by
    have h1 : y - θ₀ = (y - v₀) - (θ₀ - v₀) := by abel
    rw [h1]
    exact V.sub_mem hy_W hθ₀_W
  let u : V := ⟨y - θ₀, hy_sub_V⟩
  let c : Fin m → ℝ := fun i => b.repr u i
  have hu_expand : y - θ₀ = ∑ i : Fin m, c i • (v i - v₀) := by
    have hsumV : u = ∑ i : Fin m, c i • b i := (b.sum_repr u).symm
    have hval := congrArg V.subtype hsumV
    rw [map_sum] at hval
    change y - θ₀ = ∑ i : Fin m, V.subtype (c i • b i) at hval
    rw [hval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have hbi : V.subtype (b i) = w i := by simp [b, Module.Basis.mk_apply, wV]
    rw [hbi, ← hv_eq i]
  have hc_bound : ∀ i : Fin m, |c i| ≤ 1 / (2 * ((m : ℝ) + 1) ^ 2) := fun i => by
    have h1 : ‖coordCLM u i‖ ≤ ‖coordCLM u‖ := norm_le_pi_norm (coordCLM u) i
    have h2 : ‖coordCLM u‖ ≤ ‖coordCLM‖ * ‖u‖ := coordCLM.le_opNorm u
    have hu_norm : ‖u‖ = dist y θ₀ := by
      change ‖y - θ₀‖ = dist y θ₀; rw [dist_eq_norm]
    rw [hu_norm] at h2
    have hdist : dist y θ₀ ≤ r₀ := Metric.mem_closedBall.mp hy_ball
    have hci : |c i| = ‖coordCLM u i‖ := by simp [coordCLM, coordLin, c, Real.norm_eq_abs]
    have hleC : ‖coordCLM‖ ≤ C := by dsimp only [C]; linarith
    have hprod : ‖coordCLM‖ * dist y θ₀ ≤ C * r₀ :=
      mul_le_mul hleC hdist dist_nonneg hC_pos.le
    have hCr : C * r₀ = 1 / (2 * ((m : ℝ) + 1) ^ 2) := by
      dsimp only [r₀]; field_simp [hC_pos.ne']
    linarith [h1, h2, hci, hprod, hCr]
  let wt : Fin (m + 1) → ℝ :=
    Fin.cons (1 / ((m : ℝ) + 1) - ∑ i : Fin m, c i) (fun i => 1 / ((m : ℝ) + 1) + c i)
  have hwt_nn : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ wt j := fun j _ => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [wt, Fin.cons_zero]
      have hsum_abs : |∑ i : Fin m, c i| ≤ (m : ℝ) / (2 * ((m : ℝ) + 1) ^ 2) := by
        calc |∑ i : Fin m, c i| ≤ ∑ i : Fin m, |c i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin m, (1 / (2 * ((m : ℝ) + 1) ^ 2)) :=
            Finset.sum_le_sum fun i _ => hc_bound i
          _ = (m : ℝ) / (2 * ((m : ℝ) + 1) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      have hle_sum : ∑ i : Fin m, c i ≤ (m : ℝ) / (2 * ((m : ℝ) + 1) ^ 2) :=
        (le_abs_self _).trans hsum_abs
      have hcmp : (m : ℝ) / (2 * ((m : ℝ) + 1) ^ 2) ≤ 1 / ((m : ℝ) + 1) := by
        rw [div_le_div_iff₀ h2m1_pos hm1_pos]
        nlinarith
      linarith
    · simp only [wt, Fin.cons_succ]
      have hlo : -(1 / (2 * ((m : ℝ) + 1) ^ 2)) ≤ c i := (abs_le.mp (hc_bound i)).1
      have hcmp : 1 / (2 * ((m : ℝ) + 1) ^ 2) ≤ 1 / ((m : ℝ) + 1) := by
        rw [div_le_div_iff₀ h2m1_pos hm1_pos]
        nlinarith
      linarith
  have hwt_sum : ∑ j : Fin (m + 1), wt j = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [wt, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm1_pos.ne']
    ring
  have hy_eq : ∑ j : Fin (m + 1), wt j • pts j = y := by
    rw [Fin.sum_univ_succ]
    simp only [wt, pts, Fin.cons_zero, Fin.cons_succ, sub_smul, add_smul, Finset.sum_add_distrib]
    have hθ₀_split : θ₀ = (1 / ((m : ℝ) + 1)) • v₀ +
        ∑ i : Fin m, (1 / ((m : ℝ) + 1)) • v i := by
      dsimp only [θ₀]; rw [Fin.sum_univ_succ]; simp [pts]
    have hdiff_split : ∑ i : Fin m, c i • (v i - v₀) =
        (∑ i : Fin m, c i • v i) - (∑ i : Fin m, c i) • v₀ := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    calc (1 / ((m : ℝ) + 1)) • v₀ - (∑ i : Fin m, c i) • v₀ +
            (∑ i : Fin m, (1 / ((m : ℝ) + 1)) • v i + ∑ i : Fin m, c i • v i)
        = ((1 / ((m : ℝ) + 1)) • v₀ + ∑ i : Fin m, (1 / ((m : ℝ) + 1)) • v i) +
            ((∑ i : Fin m, c i • v i) - (∑ i : Fin m, c i) • v₀) := by abel
      _ = θ₀ + (y - θ₀) := by rw [← hθ₀_split, ← hdiff_split, ← hu_expand]
      _ = y := by abel
  rw [← hy_eq]
  exact hΘ.sum_mem hwt_nn hwt_sum (fun j _ => hpts_mem j)

/-- **Lemma D.2 (`lem:non-const_estim`, arbitrary convex 2-outcome Bregman case)**: on **any**
convex domain `Θ ⊆ E` in a finite-dimensional real inner product space (without requiring `Θ` to
be open or closed) and any binary probability family `p : E → Bool → ℝ` with
`p(θ₁, false) p(θ₂, true) ≠ p(θ₂, false) p(θ₁, true)`, there exists an admissible `Θ`-valued
estimator `est : Bool → E` satisfying `est false ≠ est true`. -/
theorem exists_admissible_ne_of_nonproportional_twoOutcome {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Θ : Set E} {g : E → ℝ} {gradg : E → E}
    (hg : IsBregmanGenerator Θ g gradg)
    {p : E → Bool → ℝ}
    (hp_nn : ∀ θ ∈ Θ, ∀ b, 0 ≤ p θ b)
    (hp_sum : ∀ θ ∈ Θ, p θ false + p θ true = 1)
    {θ₁ θ₂ : E} (h1 : θ₁ ∈ Θ) (h2 : θ₂ ∈ Θ)
    (hdet : p θ₁ false * p θ₂ true ≠ p θ₂ false * p θ₁ true) :
    ∃ est : Bool → E,
      IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est ∧ est false ≠ est true := by
  classical
  -- Step 1: Extract a relative interior point `θ₀ ∈ Θ` with `p θ₀ false ≠ p u false`
  obtain ⟨W, θ₀, r₀, hW_closed, hΘ_sub_W, hW_aff, hθ₀_mem, hr₀_pos, hball_sub⟩ :=
    exists_relInterior_ball hg.convex h1
  have hp12_ne : p θ₁ false ≠ p θ₂ false := by
    intro heq
    have ht1 : p θ₁ true = 1 - p θ₁ false := by linarith [hp_sum θ₁ h1]
    have ht2 : p θ₂ true = 1 - p θ₂ false := by linarith [hp_sum θ₂ h2]
    exact hdet (by rw [ht1, ht2, heq])
  obtain ⟨u, hu_mem, hpu_ne⟩ : ∃ u ∈ Θ, p θ₀ false ≠ p u false := by
    by_cases h01 : p θ₀ false ≠ p θ₁ false
    · exact ⟨θ₁, h1, h01⟩
    · push Not at h01
      exact ⟨θ₂, h2, fun h02 => hp12_ne (h01.symm.trans h02)⟩
  have hθ₀_ne_u : θ₀ ≠ u := fun h => hpu_ne (by rw [h])
  -- Step 2: Construct compact relative closed ball `K ⊆ Θ` and sphere `Sr ⊆ K` around `θ₀`
  let r : ℝ := min r₀ (dist u θ₀ / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (half_pos (dist_pos.mpr hθ₀_ne_u.symm))
  let K : Set E := Metric.closedBall θ₀ r ∩ W
  let Sr : Set E := Metric.sphere θ₀ r ∩ W
  have hK_cpt : IsCompact K := (isCompact_closedBall θ₀ r).inter_right hW_closed
  have hK_sub : K ⊆ Θ := fun y hy =>
    hball_sub ⟨Metric.closedBall_subset_closedBall (min_le_left _ _) hy.1, hy.2⟩
  have hθ₀_K : θ₀ ∈ K := ⟨Metric.mem_closedBall_self hr_pos.le, hΘ_sub_W hθ₀_mem⟩
  have hu_not_K : u ∉ K := by
    intro huK
    have hle : dist u θ₀ ≤ r := Metric.mem_closedBall.mp huK.1
    have hr_le : r ≤ dist u θ₀ / 2 := min_le_right _ _
    linarith [dist_pos.mpr hθ₀_ne_u.symm]
  have hSr_cpt : IsCompact Sr := (isCompact_sphere θ₀ r).inter_right hW_closed
  have hSr_sub : Sr ⊆ Θ := fun y hy => hK_sub ⟨Metric.sphere_subset_closedBall hy.1, hy.2⟩
  have hSr_ne : Sr.Nonempty := by
    let α : ℝ := r / dist u θ₀
    have hdist_pos : 0 < dist u θ₀ := dist_pos.mpr hθ₀_ne_u.symm
    let z : E := (1 - α) • θ₀ + α • u
    refine ⟨z, ?_, hW_aff θ₀ (hΘ_sub_W hθ₀_mem) u (hΘ_sub_W hu_mem) (1 - α) α (by ring)⟩
    rw [Metric.mem_sphere, dist_eq_norm]
    have hdiff : z - θ₀ = α • (u - θ₀) := by
      dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hdist_pos.le)]
    change (r / dist u θ₀) * ‖u - θ₀‖ = r
    rw [← dist_eq_norm, div_mul_cancel₀ _ hdist_pos.ne']
  -- Step 3: Strictly positive lower bound `m₀` on `Sr` extends by convexity outside `K`
  obtain ⟨z₀, hz₀_Sr, hz₀_min⟩ :=
    hSr_cpt.exists_isMinOn hSr_ne ((bregmanDiv_continuousOn_left hg θ₀).mono hSr_sub)
  let m₀ : ℝ := bregmanDiv g gradg z₀ θ₀
  have hz₀_ne : z₀ ≠ θ₀ := by
    intro h
    have hd : dist z₀ θ₀ = r := Metric.mem_sphere.mp hz₀_Sr.1
    rw [h, dist_self] at hd
    linarith
  have hm₀_pos : 0 < m₀ := bregmanDiv_pos_of_ne hg (hSr_sub hz₀_Sr) hθ₀_mem hz₀_ne
  have hout_ge : ∀ y ∈ Θ, y ∉ K → m₀ < bregmanDiv g gradg y θ₀ := by
    intro y hy hy_not_K
    have hy_W : y ∈ W := hΘ_sub_W hy
    have hdist_gt : r < dist y θ₀ := by
      by_contra hle
      push Not at hle
      exact hy_not_K ⟨Metric.mem_closedBall.mpr hle, hy_W⟩
    have hdist_pos : 0 < dist y θ₀ := lt_trans hr_pos hdist_gt
    let lam : ℝ := r / dist y θ₀
    have hlam_pos : 0 < lam := div_pos hr_pos hdist_pos
    have hlam_lt1 : lam < 1 := (div_lt_one hdist_pos).mpr hdist_gt
    let z : E := (1 - lam) • θ₀ + lam • y
    have hz_Sr : z ∈ Sr := by
      refine ⟨?_, hW_aff θ₀ (hΘ_sub_W hθ₀_mem) y hy_W (1 - lam) lam (by ring)⟩
      rw [Metric.mem_sphere, dist_eq_norm]
      have hdiff : z - θ₀ = lam • (y - θ₀) := by
        dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      change (r / dist y θ₀) * ‖y - θ₀‖ = r
      rw [← dist_eq_norm, div_mul_cancel₀ _ hdist_pos.ne']
    have hm₀_le : m₀ ≤ bregmanDiv g gradg z θ₀ := hz₀_min hz_Sr
    have hconv := (bregmanDiv_strictConvexOn_left hg θ₀).convexOn.2 hθ₀_mem hy
      (by linarith : 0 ≤ 1 - lam) hlam_pos.le (by ring)
    simp only [smul_eq_mul, bregmanDiv_self, mul_zero, zero_add] at hconv
    have hBy_pos : 0 < bregmanDiv g gradg y θ₀ :=
      bregmanDiv_pos_of_ne hg hy hθ₀_mem (fun h => by rw [h, dist_self] at hdist_pos; linarith)
    nlinarith
  -- Step 4: Unique global two-point minimizers `ψ(t) ∈ K` for `t ∈ [0, tmax]`
  have hB0u_pos : 0 < bregmanDiv g gradg θ₀ u :=
    bregmanDiv_pos_of_ne hg hθ₀_mem hu_mem hθ₀_ne_u
  let tmax : ℝ := min (1 / 2) (m₀ / (2 * (m₀ + bregmanDiv g gradg θ₀ u)))
  have htmax_pos : 0 < tmax := lt_min (by norm_num) (by positivity)
  have htmax_le : tmax ≤ 1 / 2 := min_le_left _ _
  have hmin_exists : ∀ t ∈ Set.Icc (0 : ℝ) tmax,
      ∃ xstar ∈ K,
        (∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg xstar θ₀ + t * bregmanDiv g gradg xstar u ≤
          (1 - t) * bregmanDiv g gradg y θ₀ + t * bregmanDiv g gradg y u) ∧
        (∀ y ∈ Θ, (1 - t) * bregmanDiv g gradg y θ₀ + t * bregmanDiv g gradg y u ≤
          (1 - t) * bregmanDiv g gradg xstar θ₀ + t * bregmanDiv g gradg xstar u →
            y = xstar) := by
    intro t ht
    let Φ : E → ℝ := fun x =>
      (1 - t) * bregmanDiv g gradg x θ₀ + t * bregmanDiv g gradg x u
    have hΦ_cont : ContinuousOn Φ K :=
      ((continuousOn_const.mul ((bregmanDiv_continuousOn_left hg θ₀).mono hK_sub)).add
        (continuousOn_const.mul ((bregmanDiv_continuousOn_left hg u).mono hK_sub)))
    obtain ⟨xstar, hxstar_K, hxstar_min⟩ := hK_cpt.exists_isMinOn ⟨θ₀, hθ₀_K⟩ hΦ_cont
    have hglob : ∀ y ∈ Θ, Φ xstar ≤ Φ y := fun y hy => by
      by_cases hyK : y ∈ K
      · exact hxstar_min hyK
      · have hle0 : Φ xstar ≤ Φ θ₀ := hxstar_min hθ₀_K
        have hΦ0 : Φ θ₀ = t * bregmanDiv g gradg θ₀ u := by
          dsimp only [Φ]; rw [bregmanDiv_self, mul_zero, zero_add]
        have hBy_gt : m₀ < bregmanDiv g gradg y θ₀ := hout_ge y hy hyK
        have hBy_u : 0 ≤ bregmanDiv g gradg y u := bregmanDiv_nonneg hg hy hu_mem
        have h1t_pos : 0 < 1 - t := by linarith [ht.2, htmax_le]
        have hΦy_gt : (1 - t) * m₀ < Φ y := by
          dsimp only [Φ]
          have h1 : (1 - t) * m₀ < (1 - t) * bregmanDiv g gradg y θ₀ :=
            mul_lt_mul_of_pos_left hBy_gt h1t_pos
          have h2 : 0 ≤ t * bregmanDiv g gradg y u := mul_nonneg ht.1 hBy_u
          linarith
        have ht_bound : t * (m₀ + bregmanDiv g gradg θ₀ u) ≤ m₀ / 2 := by
          have hle : t ≤ m₀ / (2 * (m₀ + bregmanDiv g gradg θ₀ u)) :=
            ht.2.trans (min_le_right _ _)
          have hden_pos : 0 < m₀ + bregmanDiv g gradg θ₀ u := by linarith
          have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m₀ + bregmanDiv g gradg θ₀ u))).mp
            hle
          linarith
        linarith
    have huniq : ∀ y ∈ Θ, Φ y ≤ Φ xstar → y = xstar := fun y hy hle => by
      by_contra hne
      let xm : E := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xstar
      have hxm : xm ∈ Θ :=
        hg.convex hy (hK_sub hxstar_K) (by norm_num) (by norm_num) (by norm_num)
      have hsc0 := (bregmanDiv_strictConvexOn_left hg θ₀).2 hy (hK_sub hxstar_K) hne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hcu := (bregmanDiv_strictConvexOn_left hg u).convexOn.2 hy (hK_sub hxstar_K)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hsc0 hcu
      have h1t_pos : 0 < 1 - t := by linarith [ht.2, htmax_le]
      have hΦ_lt : Φ xm < (1 / 2 : ℝ) * Φ y + (1 / 2 : ℝ) * Φ xstar := by
        dsimp only [Φ, xm]
        have h1 := mul_lt_mul_of_pos_left hsc0 h1t_pos
        have h2 := mul_le_mul_of_nonneg_left hcu ht.1
        linarith
      have hxm_ge := hglob xm hxm
      linarith
    exact ⟨xstar, hxstar_K, hglob, huniq⟩
  let ψ : ℝ → E := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) tmax then (hmin_exists t ht).choose else θ₀
  have hψ_K : ∀ t ∈ Set.Icc (0 : ℝ) tmax, ψ t ∈ K := fun t ht => by
    simp only [ψ, ht, ↓reduceDIte]; exact (hmin_exists t ht).choose_spec.1
  have hψ_min : ∀ t ∈ Set.Icc (0 : ℝ) tmax, ∀ y ∈ Θ,
      (1 - t) * bregmanDiv g gradg (ψ t) θ₀ + t * bregmanDiv g gradg (ψ t) u ≤
        (1 - t) * bregmanDiv g gradg y θ₀ + t * bregmanDiv g gradg y u := fun t ht => by
    simp only [ψ, ht, ↓reduceDIte]; exact (hmin_exists t ht).choose_spec.2.1
  have hψ_uniq : ∀ t ∈ Set.Icc (0 : ℝ) tmax, ∀ y ∈ Θ,
      (1 - t) * bregmanDiv g gradg y θ₀ + t * bregmanDiv g gradg y u ≤
        (1 - t) * bregmanDiv g gradg (ψ t) θ₀ + t * bregmanDiv g gradg (ψ t) u →
          y = ψ t := fun t ht => by
    simp only [ψ, ht, ↓reduceDIte]; exact (hmin_exists t ht).choose_spec.2.2
  have hψ0 : ψ 0 = θ₀ := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) tmax := ⟨le_rfl, htmax_pos.le⟩
    symm
    refine hψ_uniq 0 h0_mem θ₀ hθ₀_mem ?_
    simp only [sub_zero, one_mul, zero_mul, add_zero, bregmanDiv_self]
    exact bregmanDiv_nonneg hg (hK_sub (hψ_K 0 h0_mem)) hθ₀_mem
  -- Helper: package a two-point prior `(1, s)` on `![θ₀, u]` into admissibility
  let pts : Fin 2 → E := ![θ₀, u]
  have hpts_mem : ∀ j : Fin 2, pts j ∈ Θ := fun j => by
    fin_cases j
    · exact hθ₀_mem
    · exact hu_mem
  have hbuild : ∀ (s : ℝ), 0 < s → ∀ (est : Bool → E), (∀ b, est b ∈ Θ) →
      (∀ b : Bool,
        (∀ y ∈ Θ,
          p θ₀ b * bregmanDiv g gradg (est b) θ₀ + (s * p u b) * bregmanDiv g gradg (est b) u ≤
            p θ₀ b * bregmanDiv g gradg y θ₀ + (s * p u b) * bregmanDiv g gradg y u) ∧
        (∀ y ∈ Θ,
          p θ₀ b * bregmanDiv g gradg y θ₀ + (s * p u b) * bregmanDiv g gradg y u ≤
            p θ₀ b * bregmanDiv g gradg (est b) θ₀ + (s * p u b) * bregmanDiv g gradg (est b) u →
              y = est b)) →
      est false ≠ est true →
      ∃ est' : Bool → E,
        IsAdmissibleEstimator p Θ (bregmanDiv g gradg) est' ∧ est' false ≠ est' true := by
    intro s hs est hest_mem hopt hne_est
    let W : Fin 2 → ℝ := ![1, s]
    have hW_pos : ∀ j : Fin 2, 0 < W j := fun j => by
      fin_cases j <;> simp [W, hs]
    have hsum_eq : ∀ (b : Bool) (y : E),
        ∑ j : Fin 2, (W j * p (pts j) b) * bregmanDiv g gradg y (pts j) =
          p θ₀ b * bregmanDiv g gradg y θ₀ + (s * p u b) * bregmanDiv g gradg y u := fun b y => by
      simp [Fin.sum_univ_two, W, pts]
    refine ⟨est, admissible_of_unique_active_min' hp_nn hpts_mem hW_pos hest_mem ?_ ?_, hne_est⟩
    · intro b _ y hy
      rw [hsum_eq b (est b), hsum_eq b y]
      exact (hopt b).1 y hy
    · intro b _ y hy hle
      rw [hsum_eq b y, hsum_eq b (est b)] at hle
      exact (hopt b).2 y hy hle
  -- Helper: from `t = c₂ / (c₁ + c₂) ∈ [0, tmax]` with `c₁ > 0, c₂ ≥ 0`, `ψ t` uniquely minimizes
  -- `c₁ B_g(·, θ₀) + c₂ B_g(·, u)` on `Θ`
  have hopt_of_pos : ∀ {c₁ c₂ : ℝ}, 0 < c₁ → 0 ≤ c₂ →
      c₂ / (c₁ + c₂) ∈ Set.Icc (0 : ℝ) tmax →
      (∀ y ∈ Θ, c₁ * bregmanDiv g gradg (ψ (c₂ / (c₁ + c₂))) θ₀ +
          c₂ * bregmanDiv g gradg (ψ (c₂ / (c₁ + c₂))) u ≤
        c₁ * bregmanDiv g gradg y θ₀ + c₂ * bregmanDiv g gradg y u) ∧
      (∀ y ∈ Θ, c₁ * bregmanDiv g gradg y θ₀ + c₂ * bregmanDiv g gradg y u ≤
        c₁ * bregmanDiv g gradg (ψ (c₂ / (c₁ + c₂))) θ₀ +
          c₂ * bregmanDiv g gradg (ψ (c₂ / (c₁ + c₂))) u →
        y = ψ (c₂ / (c₁ + c₂))) := by
    intro c₁ c₂ hc₁ hc₂ ht_mem
    have hsum_pos : 0 < c₁ + c₂ := by linarith
    refine ⟨fun y hy => ?_, fun y hy hle => ?_⟩
    · have hm := hψ_min _ ht_mem y hy
      have hmul := mul_le_mul_of_nonneg_left hm hsum_pos.le
      rwa [mul_twoPoint_obj_eq hsum_pos.ne', mul_twoPoint_obj_eq hsum_pos.ne'] at hmul
    · refine hψ_uniq _ ht_mem y hy ?_
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsum_pos.le)
      rwa [inv_mul_twoPoint_obj_eq hsum_pos.ne', inv_mul_twoPoint_obj_eq hsum_pos.ne'] at hmul
  -- Helper: when `c₁ = 0` and `c₂ > 0`, `u` uniquely minimizes `0 * B_g(·, θ₀) + c₂ * B_g(·, u)`
  have hopt_of_zero : ∀ {c₂ : ℝ}, 0 < c₂ →
      (∀ y ∈ Θ, (0 : ℝ) * bregmanDiv g gradg u θ₀ + c₂ * bregmanDiv g gradg u u ≤
        (0 : ℝ) * bregmanDiv g gradg y θ₀ + c₂ * bregmanDiv g gradg y u) ∧
      (∀ y ∈ Θ, (0 : ℝ) * bregmanDiv g gradg y θ₀ + c₂ * bregmanDiv g gradg y u ≤
        (0 : ℝ) * bregmanDiv g gradg u θ₀ + c₂ * bregmanDiv g gradg u u → y = u) := by
    intro c₂ hc₂
    refine ⟨fun y hy => ?_, fun y hy hle => ?_⟩
    · simp only [zero_mul, zero_add, bregmanDiv_self, mul_zero]
      exact mul_nonneg hc₂.le (bregmanDiv_nonneg hg hy hu_mem)
    · simp only [zero_mul, zero_add, bregmanDiv_self, mul_zero] at hle
      have hle0 : bregmanDiv g gradg y u ≤ 0 := nonpos_of_mul_nonpos_right hle hc₂
      exact (bregmanDiv_eq_zero_iff hg hy hu_mem).mp
        (le_antisymm hle0 (bregmanDiv_nonneg hg hy hu_mem))
  -- Step 5: Split on whether `p θ₀ false = 0`, `p θ₀ true = 0`, or both are strictly positive
  have hp0f_nn : 0 ≤ p θ₀ false := hp_nn θ₀ hθ₀_mem false
  have hp0t_nn : 0 ≤ p θ₀ true := hp_nn θ₀ hθ₀_mem true
  have hpuf_nn : 0 ≤ p u false := hp_nn u hu_mem false
  have hput_nn : 0 ≤ p u true := hp_nn u hu_mem true
  by_cases hp0f0 : p θ₀ false = 0
  · have hp0t1 : p θ₀ true = 1 := by linarith [hp_sum θ₀ hθ₀_mem]
    have hpuf_pos : 0 < p u false :=
      lt_of_le_of_ne hpuf_nn (fun h => hpu_ne (by linarith))
    let s : ℝ := tmax / (1 + p u true)
    have hs_pos : 0 < s := div_pos htmax_pos (by linarith)
    have ht_mem : (s * p u true) / (1 + s * p u true) ∈ Set.Icc (0 : ℝ) tmax := by
      have hnn : 0 ≤ s * p u true := mul_nonneg hs_pos.le hput_nn
      refine ⟨div_nonneg hnn (by linarith), ?_⟩
      rw [div_le_iff₀ (by linarith)]
      have h1 : s * p u true ≤ tmax := by
        dsimp only [s]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [htmax_pos]
      nlinarith [htmax_pos]
    let est : Bool → E := fun b =>
      match b with
      | false => u
      | true => ψ ((s * p u true) / (1 + s * p u true))
    refine hbuild s hs_pos est (fun b => ?_) (fun b => ?_) ?_
    · cases b
      · exact hu_mem
      · exact hK_sub (hψ_K _ ht_mem)
    · cases b
      · rw [hp0f0]; exact hopt_of_zero (mul_pos hs_pos hpuf_pos)
      · rw [hp0t1]; exact hopt_of_pos zero_lt_one (mul_nonneg hs_pos.le hput_nn) ht_mem
    · intro heq
      dsimp only [est] at heq
      exact hu_not_K (heq ▸ hψ_K _ ht_mem)
  · by_cases hp0t0 : p θ₀ true = 0
    · have hp0f1 : p θ₀ false = 1 := by linarith [hp_sum θ₀ hθ₀_mem]
      have hput_pos : 0 < p u true := by
        have hne_t : p u true ≠ 0 := fun h => hpu_ne (by linarith [hp_sum u hu_mem])
        exact lt_of_le_of_ne hput_nn hne_t.symm
      let s : ℝ := tmax / (1 + p u false)
      have hs_pos : 0 < s := div_pos htmax_pos (by linarith)
      have ht_mem : (s * p u false) / (1 + s * p u false) ∈ Set.Icc (0 : ℝ) tmax := by
        have hnn : 0 ≤ s * p u false := mul_nonneg hs_pos.le hpuf_nn
        refine ⟨div_nonneg hnn (by linarith), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        have h1 : s * p u false ≤ tmax := by
          dsimp only [s]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith [htmax_pos]
        nlinarith [htmax_pos]
      let est : Bool → E := fun b =>
        match b with
        | false => ψ ((s * p u false) / (1 + s * p u false))
        | true => u
      refine hbuild s hs_pos est (fun b => ?_) (fun b => ?_) ?_
      · cases b
        · exact hK_sub (hψ_K _ ht_mem)
        · exact hu_mem
      · cases b
        · rw [hp0f1]; exact hopt_of_pos zero_lt_one (mul_nonneg hs_pos.le hpuf_nn) ht_mem
        · rw [hp0t0]; exact hopt_of_zero (mul_pos hs_pos hput_pos)
      · intro heq
        dsimp only [est] at heq
        exact hu_not_K (heq.symm ▸ hψ_K _ ht_mem)
    · -- Both `p θ₀ false > 0` and `p θ₀ true > 0`
      have hp0f_pos : 0 < p θ₀ false := lt_of_le_of_ne hp0f_nn (Ne.symm hp0f0)
      have hp0t_pos : 0 < p θ₀ true := lt_of_le_of_ne hp0t_nn (Ne.symm hp0t0)
      let rf : ℝ := p u false / p θ₀ false
      let rt : ℝ := p u true / p θ₀ true
      have hrf_nn : 0 ≤ rf := div_nonneg hpuf_nn hp0f_pos.le
      have hrt_nn : 0 ≤ rt := div_nonneg hput_nn hp0t_pos.le
      have hr_ne : rf ≠ rt := by
        intro heq
        have h1 : p u false * p θ₀ true = p u true * p θ₀ false := by
          have := congrArg (fun x => x * (p θ₀ false * p θ₀ true)) heq
          dsimp only [rf, rt] at this
          field_simp [hp0f_pos.ne', hp0t_pos.ne'] at this
          linarith
        have hsum0 := hp_sum θ₀ hθ₀_mem
        have hsumu := hp_sum u hu_mem
        exact hpu_ne (by nlinarith)
      have hratio_eq : ∀ (b : Bool) (s : ℝ), 0 < p θ₀ b →
          (s * p u b) / (p θ₀ b + s * p u b) =
            ((p u b / p θ₀ b) * s) / (1 + (p u b / p θ₀ b) * s) := fun b s hpos => by
        field_simp [hpos.ne']
      by_cases hrf0 : rf = 0
      · have hrt_pos : 0 < rt := lt_of_le_of_ne hrt_nn (fun h => hr_ne (hrf0.trans h))
        let s : ℝ := tmax / rt
        have hs_pos : 0 < s := div_pos htmax_pos hrt_pos
        have htf_eq : (s * p u false) / (p θ₀ false + s * p u false) = 0 := by
          rw [hratio_eq false s hp0f_pos]
          change (rf * s) / (1 + rf * s) = 0
          rw [hrf0]; simp
        have htt_eq : (s * p u true) / (p θ₀ true + s * p u true) = tmax / (1 + tmax) := by
          rw [hratio_eq true s hp0t_pos]
          change (rt * s) / (1 + rt * s) = tmax / (1 + tmax)
          have hmul : rt * s = tmax := by dsimp only [s]; field_simp [hrt_pos.ne']
          rw [hmul]
        have htf_mem : (s * p u false) / (p θ₀ false + s * p u false) ∈ Set.Icc (0 : ℝ) tmax := by
          rw [htf_eq]; exact ⟨le_rfl, htmax_pos.le⟩
        have htt_mem : (s * p u true) / (p θ₀ true + s * p u true) ∈ Set.Icc (0 : ℝ) tmax := by
          rw [htt_eq]
          refine ⟨div_nonneg htmax_pos.le (by linarith), ?_⟩
          rw [div_le_iff₀ (by linarith)]
          nlinarith [htmax_pos]
        have htt_Ioo : (s * p u true) / (p θ₀ true + s * p u true) ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [htt_eq]
          exact ⟨div_pos htmax_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        let est : Bool → E := fun b => ψ ((s * p u b) / (p θ₀ b + s * p u b))
        refine hbuild s hs_pos est (fun b => ?_) (fun b => ?_) ?_
        · cases b
          · exact hK_sub (hψ_K _ htf_mem)
          · exact hK_sub (hψ_K _ htt_mem)
        · cases b
          · exact hopt_of_pos hp0f_pos (mul_nonneg hs_pos.le hpuf_nn) htf_mem
          · exact hopt_of_pos hp0t_pos (mul_nonneg hs_pos.le hput_nn) htt_mem
        · dsimp only [est]
          rw [htf_eq, hψ0]
          exact (twoPoint_min_ne_left hg hθ₀_mem hu_mem hθ₀_ne_u htt_Ioo
            (hψ_min _ htt_mem)).symm
      · by_cases hrt0 : rt = 0
        · have hrf_pos : 0 < rf := lt_of_le_of_ne hrf_nn (Ne.symm hrf0)
          let s : ℝ := tmax / rf
          have hs_pos : 0 < s := div_pos htmax_pos hrf_pos
          have htt_eq : (s * p u true) / (p θ₀ true + s * p u true) = 0 := by
            rw [hratio_eq true s hp0t_pos]
            change (rt * s) / (1 + rt * s) = 0
            rw [hrt0]; simp
          have htf_eq : (s * p u false) / (p θ₀ false + s * p u false) = tmax / (1 + tmax) := by
            rw [hratio_eq false s hp0f_pos]
            change (rf * s) / (1 + rf * s) = tmax / (1 + tmax)
            have hmul : rf * s = tmax := by dsimp only [s]; field_simp [hrf_pos.ne']
            rw [hmul]
          have htf_mem : (s * p u false) / (p θ₀ false + s * p u false) ∈ Set.Icc (0 : ℝ) tmax := by
            rw [htf_eq]
            refine ⟨div_nonneg htmax_pos.le (by linarith), ?_⟩
            rw [div_le_iff₀ (by linarith)]
            nlinarith [htmax_pos]
          have htt_mem : (s * p u true) / (p θ₀ true + s * p u true) ∈ Set.Icc (0 : ℝ) tmax := by
            rw [htt_eq]; exact ⟨le_rfl, htmax_pos.le⟩
          have htf_Ioo : (s * p u false) / (p θ₀ false + s * p u false) ∈ Set.Ioo (0 : ℝ) 1 := by
            rw [htf_eq]
            exact ⟨div_pos htmax_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
          let est : Bool → E := fun b => ψ ((s * p u b) / (p θ₀ b + s * p u b))
          refine hbuild s hs_pos est (fun b => ?_) (fun b => ?_) ?_
          · cases b
            · exact hK_sub (hψ_K _ htf_mem)
            · exact hK_sub (hψ_K _ htt_mem)
          · cases b
            · exact hopt_of_pos hp0f_pos (mul_nonneg hs_pos.le hpuf_nn) htf_mem
            · exact hopt_of_pos hp0t_pos (mul_nonneg hs_pos.le hput_nn) htt_mem
          · dsimp only [est]
            rw [htt_eq, hψ0]
            exact twoPoint_min_ne_left hg hθ₀_mem hu_mem hθ₀_ne_u htf_Ioo (hψ_min _ htf_mem)
        · -- Both `rf > 0` and `rt > 0`, with `rf ≠ rt`: apply scaling-invariance contradiction
          have hrf_pos : 0 < rf := lt_of_le_of_ne hrf_nn (Ne.symm hrf0)
          have hrt_pos : 0 < rt := lt_of_le_of_ne hrt_nn (Ne.symm hrt0)
          obtain ⟨s, hs_pos, htf_mem', htt_mem', hne_ψ⟩ :=
            exists_twoPoint_scale_ne_of_pos hg hθ₀_mem hu_mem hθ₀_ne_u hK_cpt hK_sub hθ₀_K
              htmax_pos htmax_le ψ hψ_K hψ_min hrf_pos hrt_pos hr_ne
          have htf_mem : (s * p u false) / (p θ₀ false + s * p u false) ∈ Set.Icc (0 : ℝ) tmax := by
            rw [hratio_eq false s hp0f_pos]; exact htf_mem'
          have htt_mem : (s * p u true) / (p θ₀ true + s * p u true) ∈ Set.Icc (0 : ℝ) tmax := by
            rw [hratio_eq true s hp0t_pos]; exact htt_mem'
          let est : Bool → E := fun b => ψ ((s * p u b) / (p θ₀ b + s * p u b))
          refine hbuild s hs_pos est (fun b => ?_) (fun b => ?_) ?_
          · cases b
            · exact hK_sub (hψ_K _ htf_mem)
            · exact hK_sub (hψ_K _ htt_mem)
          · cases b
            · exact hopt_of_pos hp0f_pos (mul_nonneg hs_pos.le hpuf_nn) htf_mem
            · exact hopt_of_pos hp0t_pos (mul_nonneg hs_pos.le hput_nn) htt_mem
          · dsimp only [est]
            rw [hratio_eq false s hp0f_pos, hratio_eq true s hp0t_pos]
            exact hne_ψ

end Papers.arxiv_2205_14142
