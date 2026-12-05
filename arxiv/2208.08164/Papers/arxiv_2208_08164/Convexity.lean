module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Propagation of minima for nonlocal operators", arXiv:2208.08164 (v1),
   https://arxiv.org/abs/2208.08164v1, DOI: https://doi.org/10.1017/prm.2023.49. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08164.SupersolConstructions

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Convexity of Positivity Components for Nonlocal Eigenvalue Equations

This module establishes the convexity theorem for connected components of positivity sets under
`\mathcal{G}_{\mathbb{R}^N, U, N - 1}` (`convex_connectedComponentIn_of_geomEigen`) and for
viscosity supersolutions of `\mathcal{I}_{N-1} u \le 0` (`convex_connectedComponentIn_of_supersol`
and `convex_connectedComponentIn_of_supersol_subset`), together with the Section 3 cylindrical
annulus example (`annulusCyl`) showing that connected positivity sets can be nonconvex when
`k \le N - 2` (`N \ge 3`).

## Main declarations

* `Papers.arxiv_2208_08164.convex_connectedComponentIn_of_geomEigen`: Section 3, Theorem
  `\label{th9}` — under `\mathcal{G}_{\mathbb{R}^N, U, N - 1}`, every connected component of `U`
  is convex.
* `Papers.arxiv_2208_08164.convex_connectedComponentIn_of_supersol`,
  `Papers.arxiv_2208_08164.convex_connectedComponentIn_of_supersol_subset`: Section 3, Theorem
  `\label{th10}` — for a bounded nonnegative lower semicontinuous viscosity supersolution of
  `\mathcal{I}_{N-1} u \le 0` on `\mathbb{R}^N` attaining minimum `0` (globally or on `\Omega`),
  every connected component of `{x | 0 < u x}` is convex.
* `Papers.arxiv_2208_08164.annulusCyl`, `Papers.arxiv_2208_08164.annulusCyl_def`,
  `Papers.arxiv_2208_08164.isOpen_annulusCyl`,
  `Papers.arxiv_2208_08164.satisfiesGeomEigen_annulusCyl`,
  `Papers.arxiv_2208_08164.isConnected_annulusCyl`,
  `Papers.arxiv_2208_08164.not_convex_annulusCyl`,
  `Papers.arxiv_2208_08164.exists_supersol_annulusCyl`: Section 3 remark after Theorem
  `\label{th10}` constructing connected nonconvex positivity sets for `1 \le k \le N - 2`
  (`N \ge 3`).

## Source correspondence

* `main.tex` (`arXiv:2208.08164v1`):
  Section 3, Theorem `\label{th9}` (`convex_connectedComponentIn_of_geomEigen`),
  Theorem `\label{th10}` (`convex_connectedComponentIn_of_supersol`,
  `convex_connectedComponentIn_of_supersol_subset`), and the remark after Theorem `\label{th10}`
  (`annulusCyl`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_08164

open MeasureTheory Metric Set
open scoped Convex InnerProductSpace Topology

section Helpers

private lemma exists_unit_mem_orthogonal_of_finrank_eq_sub_one {N : ℕ} (hN : 2 ≤ N)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hV : Module.finrank ℝ V = N - 1) :
    ∃ ν : EuclideanSpace ℝ (Fin N), ‖ν‖ = 1 ∧ V = (Submodule.span ℝ {ν})ᗮ := by
  have hsum := V.finrank_add_finrank_orthogonal
  rw [hV, finrank_euclideanSpace_fin] at hsum
  have hVo : Module.finrank ℝ Vᗮ = 1 := by omega
  have hVne : Vᗮ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hVo; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
  let ν : EuclideanSpace ℝ (Fin N) := ‖w‖⁻¹ • w
  have hν_norm : ‖ν‖ = 1 := norm_smul_inv_norm hw0
  have hν_ne : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [hν_norm]; exact one_ne_zero)
  have hspan : Submodule.span ℝ {ν} = Vᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Vᗮ.smul_mem _ hw)))
      (by rw [finrank_span_singleton hν_ne, hVo])
  exact ⟨ν, hν_norm, by rw [hspan, Submodule.orthogonal_orthogonal]⟩

private lemma convex_of_isPreconnected_finOne {s : Set (EuclideanSpace ℝ (Fin 1))}
    (hs : IsPreconnected s) : Convex ℝ s := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id) }
  have hconv : Convex ℝ (e '' s) := (hs.image e e.continuous.continuousOn).convex
  have hpre : Convex ℝ (e ⁻¹' (e '' s)) := hconv.linear_preimage e.toLinearMap
  rwa [Set.preimage_image_eq s e.injective] at hpre

private lemma convex_subsingleton {E : Type*} [AddCommGroup E] [Module ℝ E] [Subsingleton E]
    (s : Set E) : Convex ℝ s := by
  intro x hx y _ a b _ _ hab
  rw [Subsingleton.elim y x, ← add_smul, hab, one_smul]
  exact hx

end Helpers

section ConvexityTheorems

/-- Section 3, Theorem `\label{th9}`: if `U ⊆ EuclideanSpace ℝ (Fin N)` satisfies
`\mathcal{G}_{\mathbb{R}^N, U, N - 1}`, then every connected component of `U` is convex. -/
theorem convex_connectedComponentIn_of_geomEigen {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hG : SatisfiesGeomEigen (N - 1) Set.univ U) (x₀ : EuclideanSpace ℝ (Fin N)) :
    Convex ℝ (connectedComponentIn U x₀) := by
  by_cases hN0 : N = 0
  · subst hN0; exact convex_subsingleton _
  by_cases hN1 : N = 1
  · subst hN1; exact convex_of_isPreconnected_finOne isPreconnected_connectedComponentIn
  have hN2 : 2 ≤ N := by omega
  rw [convex_iff_segment_subset]
  intro x hx y hy
  by_cases hseg : [x -[ℝ] y] ⊆ U
  · rw [connectedComponentIn_eq hx]
    exact (convex_segment x y).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ x y) hseg
  · obtain ⟨z, hz_seg, hzU⟩ := Set.not_subset.mp hseg
    obtain ⟨V, hV_dim, hV_disj⟩ := (satisfiesGeomEigen_iff _ _ _).mp hG |>.2 z
      ⟨Set.mem_univ z, hzU⟩
    obtain ⟨ν, _, hV_eq⟩ := exists_unit_mem_orthogonal_of_finrank_eq_sub_one hN2 hV_dim
    let f : EuclideanSpace ℝ (Fin N) → ℝ := fun p ↦ ⟪ν, p - z⟫_ℝ
    have hf_cont : Continuous f := continuous_const.inner (continuous_id.sub continuous_const)
    have hf_ne : ∀ p ∈ connectedComponentIn U x₀, f p ≠ 0 := by
      intro p hp hp0
      have hpV : p - z ∈ V := by
        rw [hV_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact hp0
      have hnot := hV_disj (p - z) hpV
      rw [add_sub_cancel] at hnot
      exact hnot (connectedComponentIn_subset U x₀ hp)
    obtain ⟨a, b, ha, hb, hab, hz_eq⟩ := hz_seg
    have hcomb_eq : a * f x + b * f y = 0 := by
      have hsub : a • (x - z) + b • (y - z) = 0 := by
        calc a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z := by module
          _ = z - (1 : ℝ) • z := by rw [hz_eq, hab]
          _ = 0 := by simp
      calc a * f x + b * f y
          = ⟪ν, a • (x - z) + b • (y - z)⟫_ℝ := by
            simp only [f, inner_add_right, inner_smul_right]
        _ = 0 := by rw [hsub, inner_zero_right]
    rcases isPreconnected_connectedComponentIn.mapsTo_Ioi_or_Iio hf_cont.continuousOn hf_ne with
      hpos | hneg
    · have hfx : 0 < f x := hpos hx
      have hfy : 0 < f y := hpos hy
      by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hab; subst hab; linarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        linarith [add_pos_of_pos_of_nonneg (mul_pos hap hfx) (mul_nonneg hb hfy.le)]
    · have hfx : f x < 0 := hneg hx
      have hfy : f y < 0 := hneg hy
      by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hab; subst hab; linarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        linarith [add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hap hfx)
          (mul_nonpos_of_nonneg_of_nonpos hb hfy.le)]

/-- Section 3, Theorem `\label{th10}`: if `u` is bounded, nonnegative, lower semicontinuous,
attains its global minimum `0`, and is a viscosity supersolution of `\mathcal{I}_{N-1} u \le 0`
in `\mathbb{R}^N`, then every connected component of `{x | 0 < u x}` is convex. -/
theorem convex_connectedComponentIn_of_supersol {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_lsc : LowerSemicontinuous u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_sub : IsFracEigenViscositySupersol s (N - 1) Set.univ u)
    (hmin : IsLeast (Set.range u) 0) (x₀ : EuclideanSpace ℝ (Fin N)) :
    Convex ℝ (connectedComponentIn {x | 0 < u x} x₀) := by
  by_cases hN0 : N = 0
  · subst hN0; exact convex_subsingleton _
  by_cases hN1 : N = 1
  · subst hN1; exact convex_of_isPreconnected_finOne isPreconnected_connectedComponentIn
  have hk1 : 1 ≤ N - 1 := by omega
  have hkN : N - 1 ≤ N := Nat.sub_le N 1
  have hmin' : IsLeast (u '' Set.univ) 0 := by simpa only [Set.image_univ] using hmin
  exact convex_connectedComponentIn_of_geomEigen
    (geomEigen_positivitySet_of_supersol hs hk1 hkN hu_lsc hu_bdd hu_nn hu_sub hmin') x₀

/-- Companion to `convex_connectedComponentIn_of_supersol` matching the literal
`\min_\Omega u = 0` notation in Theorem `\label{th10}` (`main.tex`, line 636) for any subset
`\Omega \subseteq \mathbb{R}^N`. -/
theorem convex_connectedComponentIn_of_supersol_subset {N : ℕ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_lsc : LowerSemicontinuous u) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_nn : ∀ x, 0 ≤ u x) (hu_sub : IsFracEigenViscositySupersol s (N - 1) Set.univ u)
    (hmin : IsLeast (u '' Ω) 0) (x₀ : EuclideanSpace ℝ (Fin N)) :
    Convex ℝ (connectedComponentIn {x | 0 < u x} x₀) := by
  obtain ⟨y, _, hy⟩ := hmin.1
  exact convex_connectedComponentIn_of_supersol hs hu_lsc hu_bdd hu_nn hu_sub
    ⟨⟨y, hy⟩, fun _ ⟨x, hx⟩ ↦ hx ▸ hu_nn x⟩ x₀

end ConvexityTheorems

section AnnulusExample

/-- Cylindrical annulus `{x ∈ \mathbb{R}^N | 1 < x_0^2 + x_1^2 < 2}` for `3 \le N`
(Section 3 remark after Theorem `\label{th10}`). -/
@[expose] def annulusCyl (N : ℕ) (hN : 3 ≤ N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | 1 < x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ∧
    x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 < 2}

theorem annulusCyl_def (N : ℕ) (hN : 3 ≤ N) :
    annulusCyl N hN =
      {x : EuclideanSpace ℝ (Fin N) | 1 < x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ∧
        x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 < 2} :=
  rfl

/-- `annulusCyl N hN` is open in `\mathbb{R}^N`. -/
theorem isOpen_annulusCyl {N : ℕ} (hN : 3 ≤ N) : IsOpen (annulusCyl N hN) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦
      x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) := by fun_prop
  rw [annulusCyl_def]
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

/-- `annulusCyl N hN` satisfies `\mathcal{G}_{\mathbb{R}^N, U, k}` for every `k \le N - 2`. -/
theorem satisfiesGeomEigen_annulusCyl {N : ℕ} (hN : 3 ≤ N) {k : ℕ} (hk : k ≤ N - 2) :
    SatisfiesGeomEigen k Set.univ (annulusCyl N hN) := by
  rw [satisfiesGeomEigen_iff]
  have h0_not : (0 : EuclideanSpace ℝ (Fin N)) ∉ annulusCyl N hN := by rw [annulusCyl_def]; simp
  refine ⟨⟨0, Set.mem_univ _, h0_not⟩, fun x hx ↦ ?_⟩
  let ξ : Fin k → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ EuclideanSpace.single ⟨i.1 + 2, by omega⟩ (1 : ℝ)
  have hξ_orth : Orthonormal ℝ ξ :=
    EuclideanSpace.orthonormal_single.comp _ fun i j hij ↦
      Fin.ext (by simpa using congrArg Fin.val hij)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range ξ)
  have hV_dim : Module.finrank ℝ V = k := by
    rw [finrank_span_eq_card hξ_orth.linearIndependent, Fintype.card_fin]
  refine ⟨V, hV_dim, fun v hv hmem ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  have hv_coord : ∀ j : Fin N, j.1 < 2 → v j = 0 := fun j hj ↦ by
    have hinner : ⟪v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
      rw [← hc, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      dsimp [ξ]
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
      have hne : (⟨i.1 + 2, by omega⟩ : Fin N) ≠ j := fun h ↦ by
        have hv' := congrArg Fin.val h; dsimp at hv'; omega
      simp [hne]
    simpa [EuclideanSpace.inner_single_right] using hinner
  have h0 : (x + v) ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
    change x ⟨0, by omega⟩ + v ⟨0, by omega⟩ = x ⟨0, by omega⟩
    rw [hv_coord ⟨0, by omega⟩ (by simp), add_zero]
  have h1 : (x + v) ⟨1, by omega⟩ = x ⟨1, by omega⟩ := by
    change x ⟨1, by omega⟩ + v ⟨1, by omega⟩ = x ⟨1, by omega⟩
    rw [hv_coord ⟨1, by omega⟩ (by simp), add_zero]
  rw [annulusCyl_def] at hmem
  exact hx.2 (by simpa [annulusCyl_def, h0, h1] using hmem)

/-- `annulusCyl N hN` is connected in `\mathbb{R}^N`. -/
theorem isConnected_annulusCyl {N : ℕ} (hN : 3 ≤ N) : IsConnected (annulusCyl N hN) := by
  let S : Set (ℝ × ℝ × (Fin (N - 2) → ℝ)) := Ioo 1 (Real.sqrt 2) ×ˢ Set.univ
  have h1_lt_rt2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hS_ne : S.Nonempty := ⟨((1 + Real.sqrt 2) / 2, 0, fun _ ↦ 0),
    ⟨⟨by linarith, by linarith⟩, Set.mem_univ _⟩⟩
  have hS_conn : IsConnected S := ((convex_Ioo _ _).prod convex_univ).isConnected hS_ne
  let coord : Fin N → ℝ × ℝ × (Fin (N - 2) → ℝ) → ℝ := fun i ↦
    if h0 : i.1 = 0 then (fun p ↦ p.1 * Real.cos p.2.1)
    else if h1 : i.1 = 1 then (fun p ↦ p.1 * Real.sin p.2.1)
    else (fun p ↦ p.2.2 ⟨i.1 - 2, by omega⟩)
  let f : ℝ × ℝ × (Fin (N - 2) → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun p ↦ WithLp.toLp 2 (fun i ↦ coord i p)
  have hf_cont : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    dsimp only [coord]
    split_ifs
    · fun_prop
    · fun_prop
    · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
  have himg : f '' S = annulusCyl N hN := by
    ext x
    constructor
    · rintro ⟨⟨r, θ, y⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
      rw [annulusCyl_def]
      have h0 : f (r, θ, y) ⟨0, by omega⟩ = r * Real.cos θ := by simp [f, coord]
      have h1 : f (r, θ, y) ⟨1, by omega⟩ = r * Real.sin θ := by simp [f, coord]
      have hsum : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have h1_lt_r2 : 1 < r ^ 2 := by nlinarith
      have hr2_lt_2 : r ^ 2 < 2 := by
        calc r ^ 2 < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith) hr2
          _ = 2 := Real.sq_sqrt zero_le_two
      change 1 < f (r, θ, y) ⟨0, by omega⟩ ^ 2 + f (r, θ, y) ⟨1, by omega⟩ ^ 2 ∧
        f (r, θ, y) ⟨0, by omega⟩ ^ 2 + f (r, θ, y) ⟨1, by omega⟩ ^ 2 < 2
      rw [h0, h1, hsum]
      exact ⟨h1_lt_r2, hr2_lt_2⟩
    · intro hx
      rw [annulusCyl_def] at hx
      let x₀ := x ⟨0, by omega⟩
      let x₁ := x ⟨1, by omega⟩
      let r : ℝ := Real.sqrt (x₀ ^ 2 + x₁ ^ 2)
      let z : ℂ := ⟨x₀, x₁⟩
      let y : Fin (N - 2) → ℝ := fun j ↦ x ⟨j.1 + 2, by omega⟩
      have hz_norm : ‖z‖ = r := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [z, r, sq]
      have hr1 : 1 < r := Real.lt_sqrt_of_sq_lt (by simpa [one_pow] using hx.1)
      have hr2 : r < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) hx.2
      refine ⟨(r, z.arg, y), ⟨⟨hr1, hr2⟩, Set.mem_univ _⟩, ?_⟩
      ext i
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]; simpa [f, coord, hz_norm, z] using Complex.norm_mul_cos_arg z
      · by_cases hi1 : i.1 = 1
        · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi_eq]; simpa [f, coord, hz_norm, z] using Complex.norm_mul_sin_arg z
        · have hi2 : 2 ≤ i.1 := by omega
          have hi_eq : (⟨i.1 - 2 + 2, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
          change coord i (r, z.arg, y) = x i
          dsimp only [coord]
          rw [dite_eq_right hi0, dite_eq_right hi1]
          simp only [y]; rw [hi_eq]
  rw [← himg]
  exact hS_conn.image f hf_cont.continuousOn

/-- `annulusCyl N hN` is not convex. -/
theorem not_convex_annulusCyl {N : ℕ} (hN : 3 ≤ N) : ¬ Convex ℝ (annulusCyl N hN) := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let a : EuclideanSpace ℝ (Fin N) := Real.sqrt (3 / 2) • e₀
  let b : EuclideanSpace ℝ (Fin N) := -a
  have ha0 : a ⟨0, by omega⟩ = Real.sqrt (3 / 2) := by simp [a, e₀]
  have ha1 : a ⟨1, by omega⟩ = 0 := by simp [a, e₀]
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have ha : a ∈ annulusCyl N hN := by
    rw [annulusCyl_def]
    change 1 < a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 ∧
      a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 < 2
    rw [ha0, ha1, hsq]; norm_num
  have hb : b ∈ annulusCyl N hN := by
    rw [annulusCyl_def]
    change 1 < (-a) ⟨0, by omega⟩ ^ 2 + (-a) ⟨1, by omega⟩ ^ 2 ∧
      (-a) ⟨0, by omega⟩ ^ 2 + (-a) ⟨1, by omega⟩ ^ 2 < 2
    simp only [PiLp.neg_apply, neg_sq]; rw [ha0, ha1, hsq]; norm_num
  have hmid := hconv ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hzero : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = 0 := by dsimp [b]; module
  rw [hzero, annulusCyl_def] at hmid
  simp at hmid
  norm_num at hmid

/-- Section 3 remark after Theorem `\label{th10}`: for `N \ge 3` and `1 \le k \le N - 2`, there
exists a bounded nonnegative globally Lipschitz viscosity supersolution of `\mathcal{I}_k u \le 0`
on `\mathbb{R}^N` whose positivity set is connected and nonconvex (`annulusCyl N hN`). -/
theorem exists_supersol_annulusCyl {N : ℕ} (hN : 3 ≤ N) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N - 2)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      (∃ L : NNReal, LipschitzWith L u) ∧ Bornology.IsBounded (Set.range u) ∧
      (∀ x, 0 ≤ u x) ∧ IsFracEigenViscositySupersol s k Set.univ u ∧
      {x | 0 < u x} = annulusCyl N hN ∧
      IsConnected {x | 0 < u x} ∧ ¬ Convex ℝ {x | 0 < u x} := by
  have hkN : k ≤ N := by omega
  obtain ⟨u, hL, hbdd, hnn, hsub, hpos⟩ := exists_lipschitz_supersol_of_geomEigen hs hk1 hkN
    (isOpen_annulusCyl hN) (satisfiesGeomEigen_annulusCyl hN hk)
  exact ⟨u, hL, hbdd, hnn, hsub, hpos, hpos ▸ isConnected_annulusCyl hN,
    hpos ▸ not_convex_annulusCyl hN⟩

end AnnulusExample

end Papers.arxiv_2208_08164

end
