/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chau, Ben Weinkove, "Instantaneous
   convexity breaking for the quasi-static droplet model", arXiv:2210.12281v1,
   https://arxiv.org/abs/2210.12281. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FreeBoundary.Torsion
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2210_12281.TriangleBase
public import Papers.arxiv_2210_12281.TriangleGeometry

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2210_12281.HalfBallBarrier
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# Smooth Convex Initial Data for Instantaneous Convexity Breaking

Proves Lemma 3.1 from Chau and Weinkove, *Instantaneous convexity breaking for
the quasi-static droplet model* (`arXiv:2210.12281v1`, `main.tex`,
Section 3, lines 201–276), under standard Lean axioms:

Given a real-analytic speed law `F : (0, ∞) → ℝ` with `F'(r) > 0` satisfying
`lim_{r → 0⁺} F''(r) / F'(r) ≥ γ > 0`, constructs a smooth bounded convex domain `Ω₀ ⊆ ℝ²` in the
upper half-plane `{y ≥ 0}` with flat bottom segment `[x₀, x₁] × {0} ⊆ ∂Ω₀` (`0 < x₀ < x₁`) such
that the normalized elastic torsion solution `u` on `Ω₀` satisfies strict midpoint convexity
`F(‖∇ u((x₀ + x₁) / 2, 0)‖) < (F(‖∇ u(x₀, 0)‖) + F(‖∇ u(x₁, 0)‖)) / 2`.

## Main declarations

* `Papers.arxiv_2210_12281.eqOn_normalizedTorsionGrad_of_pde`: any `C⁰(closure Ω) ∩ C²(Ω)`
  normalized torsion solution `(u, λ)` with continuous gradient extension `g` coincides with
  `normalizedTorsionSol`, `normalizedTorsionLambda`, and `normalizedTorsionGrad` on `closure Ω`.
* `Papers.arxiv_2210_12281.lemma_initialData`: smooth convex initial-data lemma (Lemma 3.1), valid
  for all solutions `(u, λ₀)` of the normalized torsion problem on `Ω₀`.
* `Papers.arxiv_2210_12281.lemma_initialData_torsion`: specialization directly exposing the
  canonical normalized torsion gradient `TauCeti.PDE.normalizedTorsionGrad` for `α ∈ (0, 1)`.

## Source correspondence

* `main.tex`, Section 3, Lemma 3.1 (lines 201–276).

## Formalization notes

* See `Papers.arxiv_2210_12281.TriangleBase` and `README.md`
  (`## Formalization Notes`) regarding the literal triangle inequality in line 215 of
  `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12281

open Filter InnerProductSpace MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace Laplacian NNReal RealInnerProductSpace

private lemma frontier_closure_eq_of_isC2AlphaDomain {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    frontier (closure Ω) = frontier Ω := by
  rw [frontier, closure_closure, hΩ.interior_closure_eq, frontier, hΩ.isOpen.interior_eq]

/-- Any solution `(u, lam)` of `-Δ u = lam` on `Ω`, `u = 0` on `frontier Ω`, `∫_Ω u = 1` with
`u ∈ C⁰(closure Ω) ∩ C²(Ω)` and continuous gradient extension `g` on `closure Ω` agrees with the
canonical normalized torsion solution, multiplier, and extended gradient. -/
theorem eqOn_normalizedTorsionGrad_of_pde {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2AlphaDomain hn Ω α) {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_lap : ∀ p ∈ Ω, -Δ u p = lam) (hu_bdry : ∀ p ∈ frontier Ω, u p = 0)
    (hu_int : ∫ p in Ω, u p = 1) (hg_cont : ContinuousOn g (closure Ω))
    (hg_eq : Set.EqOn g (gradient u) Ω) :
    Set.EqOn u (normalizedTorsionSol hn hα hα1 hΩ) (closure Ω) ∧
      lam = normalizedTorsionLambda hn hα hα1 hΩ ∧
      Set.EqOn g (normalizedTorsionGrad hn hα hα1 hΩ) (closure Ω) := by
  let u₀ := normalizedTorsionSol hn hα hα1 hΩ
  let lam₀ := normalizedTorsionLambda hn hα hα1 hΩ
  have hlam₀_pos : 0 < lam₀ := normalizedTorsionLambda_pos hn hα hα1 hΩ
  obtain ⟨hu₀_cont, hu₀_cd, _, _, hu₀_lap, hu₀_bdry, hu₀_int⟩ :=
    (isNormalizedTorsionPair_iff α Ω u₀ lam₀).mp (normalizedTorsionPair_spec hn hα hα1 hΩ)
  let c : ℝ := lam / lam₀
  have hfront : frontier (closure Ω) = frontier Ω := frontier_closure_eq_of_isC2AlphaDomain hΩ
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h⟩⟩
  have hEq_cu : Set.EqOn u (c • u₀) (closure Ω) :=
    TauCeti.eqOn_of_laplacian_eqOn_of_eqOn_frontier hΩ.isCompact_closure hu_cont
      (hu₀_cont.const_smul c)
      (fun x hx ↦ hu_cd.contDiffAt (hΩ.isOpen.mem_nhds (by rwa [hΩ.interior_closure_eq] at hx)))
      (fun x hx ↦ (hu₀_cd.contDiffAt (hΩ.isOpen.mem_nhds
        (by rwa [hΩ.interior_closure_eq] at hx))).const_smul c)
      (fun x hx ↦ by
        have hxΩ : x ∈ Ω := by rwa [hΩ.interior_closure_eq] at hx
        have hl : Δ (c • u₀) x = c • Δ u₀ x :=
          laplacian_smul c (hu₀_cd.contDiffAt (hΩ.isOpen.mem_nhds hxΩ))
        rw [hl, smul_eq_mul]
        have h1 : Δ u₀ x = -lam₀ := by linarith [hu₀_lap x hxΩ]
        have h2 : Δ u x = -lam := by linarith [hu_lap x hxΩ]
        rw [h1, h2]
        dsimp only [c]
        field_simp [hlam₀_pos.ne'])
      (fun z hz ↦ by
        have hz_fr : z ∈ frontier Ω := by rwa [← hfront]
        simp [hu_bdry z hz_fr, hu₀_bdry z hz_fr])
  have hInt : ∫ x in Ω, u x = ∫ x in Ω, c * u₀ x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ hEq_cu (subset_closure hx)
  rw [hu_int, integral_const_mul, hu₀_int, mul_one] at hInt
  have hc_one : c = 1 := hInt.symm
  have hlam_eq : lam = lam₀ := by
    dsimp only [c] at hc_one
    exact (div_eq_one_iff_eq hlam₀_pos.ne').mp hc_one
  have hu_eq : Set.EqOn u u₀ (closure Ω) := fun x hx ↦ by
    simpa [hc_one] using hEq_cu hx
  have hg_eq_Ω : Set.EqOn g (normalizedTorsionGrad hn hα hα1 hΩ) Ω := fun x hx ↦ by
    have hev : u =ᶠ[𝓝 x] u₀ :=
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hu_eq (subset_closure hy)
    have hgrad : gradient u x = gradient u₀ x := by
      simp only [gradient, hev.fderiv_eq]
    rw [hg_eq hx, hgrad, normalizedTorsionGrad_eq_gradient_of_mem hn hα hα1 hΩ hx]
  refine ⟨hu_eq, hlam_eq, hg_eq_Ω.of_subset_closure hg_cont
    (continuousOn_normalizedTorsionGrad hn hα hα1 hΩ) subset_closure le_rfl⟩

private lemma roundedTriangle_torsion_bounds {a C r : ℝ} (ha : 0 < a) (hC_pos : 0 < C)
    (hr_pos : 0 < r) (hr_a : r < a / 4) {α : ℝ≥0} (hα1 : α ≤ 1)
    (hC_bd : ∀ z ∈ frontier (roundedTriangle a r),
      0 ≤ triangleTorsionPoly a z ∧ triangleTorsionPoly a z ≤ C * r)
    (hv_int_D : IntegrableOn (triangleTorsionPoly a) (equilateralTriangle a))
    {u_r : EuclideanSpace ℝ (Fin 2) → ℝ} {lam_r : ℝ}
    (hu_pair : IsNormalizedTorsionPair α (roundedTriangle a r) u_r lam_r)
    (hlam_r_pos : 0 < lam_r) :
    let D_r := roundedTriangle a r
    let c_r : ℝ := (4 * a * triangleTorsionCoeff a * Real.sqrt 3) / lam_r
    (∀ p ∈ closure D_r, (c_r • u_r) p ≤ triangleTorsionPoly a p) ∧
      (∀ p ∈ closure D_r, triangleTorsionPoly a p ≤ (c_r • u_r) p + C * r) ∧
      (∫ p in D_r, triangleTorsionPoly a p) - volume.real (equilateralTriangle a) * (C * r) ≤ c_r ∧
      c_r ≤ ∫ p in D_r, triangleTorsionPoly a p := by
  intro D_r c_r
  let hD_r := isC2AlphaDomain_roundedTriangle ha hr_pos hr_a hα1
  let D : Set (EuclideanSpace ℝ (Fin 2)) := equilateralTriangle a
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := triangleTorsionPoly a
  let lamD : ℝ := 4 * a * triangleTorsionCoeff a * Real.sqrt 3
  have hlamD_pos : 0 < lamD := by have := triangleTorsionCoeff_pos ha; positivity
  obtain ⟨hu_cont, hu_cd, _, _, hu_lap, hu_bdry, hu_int⟩ :=
    (isNormalizedTorsionPair_iff α D_r u_r lam_r).mp hu_pair
  let w_r : EuclideanSpace ℝ (Fin 2) → ℝ := c_r • u_r
  have hw_cont : ContinuousOn w_r (closure D_r) := hu_cont.const_smul c_r
  have hw_cd : ContDiffOn ℝ 2 w_r D_r := contDiffOn_const.smul hu_cd
  have hw_lap : ∀ p ∈ D_r, Δ w_r p = -lamD := fun p hp ↦ by
    have hl : Δ (c_r • u_r) p = c_r • Δ u_r p :=
      laplacian_smul c_r (hu_cd.contDiffAt (hD_r.isOpen.mem_nhds hp))
    rw [show w_r = c_r • u_r from rfl, hl, smul_eq_mul]
    have h1 : Δ u_r p = -lam_r := by linarith [hu_lap p hp]
    rw [h1]
    dsimp only [c_r, lamD]
    field_simp [hlam_r_pos.ne']
  have hv_lap : ∀ p : EuclideanSpace ℝ (Fin 2), Δ v p = -lamD := fun p ↦ by
    linarith [neg_laplacian_triangleTorsionPoly a p]
  have hfront : frontier (closure D_r) = frontier D_r :=
    frontier_closure_eq_of_isC2AlphaDomain hD_r
  have hv_cont : ContinuousOn v (closure D_r) :=
    (contDiff_triangleTorsionPoly a).continuous.continuousOn
  have hw_le_v : ∀ p ∈ closure D_r, w_r p ≤ v p := fun p hp ↦
    TauCeti.le_of_laplacian_le_of_le_frontier hD_r.isCompact_closure hw_cont hv_cont
      (fun q hq ↦
        hw_cd.contDiffAt (hD_r.isOpen.mem_nhds (by rwa [hD_r.interior_closure_eq] at hq)))
      (fun _ _ ↦ (contDiff_triangleTorsionPoly a).contDiffAt.of_le (by simp))
      (fun q hq ↦ by
        have hqD : q ∈ D_r := by rwa [hD_r.interior_closure_eq] at hq
        rw [hv_lap q, hw_lap q hqD])
      (fun z hz ↦ by
        have hz_fr : z ∈ frontier D_r := by rwa [← hfront]
        have hwr0 : w_r z = 0 := by simp [w_r, hu_bdry z hz_fr]
        rw [hwr0]
        exact (hC_bd z hz_fr).1)
      hp
  have hv_le_w_cr : ∀ p ∈ closure D_r, v p ≤ w_r p + C * r := fun p hp ↦
    TauCeti.le_of_laplacian_le_of_le_frontier hD_r.isCompact_closure hv_cont
      (hw_cont.add continuousOn_const)
      (fun _ _ ↦ (contDiff_triangleTorsionPoly a).contDiffAt.of_le (by simp))
      (fun q hq ↦ (hw_cd.contDiffAt (hD_r.isOpen.mem_nhds
        (by rwa [hD_r.interior_closure_eq] at hq))).add contDiffAt_const)
      (fun q hq ↦ by
        have hqD : q ∈ D_r := by rwa [hD_r.interior_closure_eq] at hq
        have hadd : Δ (fun y ↦ w_r y + C * r) q = Δ w_r q := by
          have h1 := (hw_cd.contDiffAt (hD_r.isOpen.mem_nhds hqD)).laplacian_add
            (contDiffAt_const (x := q) (c := C * r))
          simpa [Pi.add_def, laplacian_const] using h1
        change Δ (fun y ↦ w_r y + C * r) q ≤ Δ v q
        rw [hadd, hw_lap q hqD, hv_lap q])
      (fun z hz ↦ by
        have hz_fr : z ∈ frontier D_r := by rwa [← hfront]
        have hwr0 : w_r z = 0 := by simp [w_r, hu_bdry z hz_fr]
        change v z ≤ w_r z + C * r
        rw [hwr0, zero_add]
        exact (hC_bd z hz_fr).2)
      hp
  have hD_r_sub : D_r ⊆ D := roundedTriangle_subset_equilateralTriangle hr_pos
  have hv_int_Dr : IntegrableOn v D_r := hv_int_D.mono_set hD_r_sub
  have hw_int_Dr : IntegrableOn w_r D_r :=
    (hw_cont.integrableOn_compact hD_r.isCompact_closure).mono_set subset_closure
  have hw_int_eq : ∫ p in D_r, w_r p = c_r := by
    change ∫ p in D_r, c_r * u_r p = c_r
    rw [integral_const_mul, hu_int, mul_one]
  have h_upper : c_r ≤ ∫ p in D_r, v p := by
    rw [← hw_int_eq]
    exact setIntegral_mono_on hw_int_Dr hv_int_Dr hD_r.isOpen.measurableSet fun p hp ↦
      hw_le_v p (subset_closure hp)
  have h_vol_Dr : volume.real D_r ≤ volume.real D :=
    measureReal_mono hD_r_sub (isBounded_equilateralTriangle a).measure_lt_top.ne
  have h_lower : (∫ p in D_r, v p) - volume.real D * (C * r) ≤ c_r := by
    have hc_int : IntegrableOn (fun p ↦ w_r p + C * r) D_r :=
      hw_int_Dr.add (integrableOn_const hD_r.isBounded.measure_lt_top.ne)
    have h1 : ∫ p in D_r, v p ≤ ∫ p in D_r, (w_r p + C * r) :=
      setIntegral_mono_on hv_int_Dr hc_int hD_r.isOpen.measurableSet fun p hp ↦
        hv_le_w_cr p (subset_closure hp)
    rw [integral_add hw_int_Dr (integrableOn_const hD_r.isBounded.measure_lt_top.ne),
      setIntegral_const, smul_eq_mul, hw_int_eq] at h1
    have hmul : volume.real D_r * (C * r) ≤ volume.real D * (C * r) :=
      mul_le_mul_of_nonneg_right h_vol_Dr (mul_nonneg hC_pos.le hr_pos.le)
    linarith
  exact ⟨hw_le_v, hv_le_w_cr, h_lower, h_upper⟩

private lemma roundedTriangle_torsion_grad_diff {a x₀ x₁ x C r : ℝ} (ha : 0 < a) (hx₀ : 0 < x₀)
    (hx : x ∈ Icc x₀ x₁) (hC_pos : 0 < C)
    (hr_pos : 0 < r) (hr_R : r < (a - x₁) / 4) (hr_a : r < a / 4) {α : ℝ≥0} (hα1 : α ≤ 1)
    {u_r : EuclideanSpace ℝ (Fin 2) → ℝ} {lam_r : ℝ}
    {g_r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_pair : IsNormalizedTorsionPair α (roundedTriangle a r) u_r lam_r)
    (hlam_r_pos : 0 < lam_r) (hg_cont : ContinuousOn g_r (closure (roundedTriangle a r)))
    (hg_eq : Set.EqOn g_r (gradient u_r) (roundedTriangle a r))
    (hw_le_v : ∀ p ∈ closure (roundedTriangle a r),
      (((4 * a * triangleTorsionCoeff a * Real.sqrt 3) / lam_r) • u_r) p ≤
        triangleTorsionPoly a p)
    (hv_le_w : ∀ p ∈ closure (roundedTriangle a r),
      triangleTorsionPoly a p ≤
        (((4 * a * triangleTorsionCoeff a * Real.sqrt 3) / lam_r) • u_r) p + C * r) :
    ‖gradient (triangleTorsionPoly a) (WithLp.toLp 2 ![x, 0]) -
        ((4 * a * triangleTorsionCoeff a * Real.sqrt 3) / lam_r) •
          g_r (WithLp.toLp 2 ![x, 0])‖ ≤
      4 * (C * r) / ((a - x₁) / 4) := by
  let R : ℝ := (a - x₁) / 4
  let c_r : ℝ := (4 * a * triangleTorsionCoeff a * Real.sqrt 3) / lam_r
  have hR_pos : 0 < R := by
    have : 0 < x₁ := hx₀.trans_le (hx.1.trans hx.2)
    have : r < R := hr_R
    dsimp only [R] at this ⊢
    linarith
  have hD_r : IsC2AlphaDomain (by decide : 0 < 2) (roundedTriangle a r) α :=
    isC2AlphaDomain_roundedTriangle ha hr_pos hr_a hα1
  let D_r := roundedTriangle a r
  let v := triangleTorsionPoly a
  let lamD : ℝ := 4 * a * triangleTorsionCoeff a * Real.sqrt 3
  have hlamD_pos : 0 < lamD := by have := triangleTorsionCoeff_pos ha; positivity
  obtain ⟨hu_cont, hu_cd, _, _, hu_lap, hu_bdry, _⟩ :=
    (isNormalizedTorsionPair_iff α D_r u_r lam_r).mp hu_pair
  let w_r : EuclideanSpace ℝ (Fin 2) → ℝ := c_r • u_r
  have hw_cont : ContinuousOn w_r (closure D_r) := hu_cont.const_smul c_r
  have hw_cd : ContDiffOn ℝ 2 w_r D_r := contDiffOn_const.smul hu_cd
  have hw_lap : ∀ p ∈ D_r, Δ w_r p = -lamD := fun p hp ↦ by
    have hl : Δ (c_r • u_r) p = c_r • Δ u_r p :=
      laplacian_smul c_r (hu_cd.contDiffAt (hD_r.isOpen.mem_nhds hp))
    rw [show w_r = c_r • u_r from rfl, hl, smul_eq_mul]
    have h1 : Δ u_r p = -lam_r := by linarith [hu_lap p hp]
    rw [h1]
    dsimp only [c_r, lamD]
    field_simp [hlam_r_pos.ne']
  have hv_lap : ∀ p : EuclideanSpace ℝ (Fin 2), Δ v p = -lamD := fun p ↦ by
    linarith [neg_laplacian_triangleTorsionPoly a p]
  have hv_cont : ContinuousOn v (closure D_r) :=
    (contDiff_triangleTorsionPoly a).continuous.continuousOn
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  let H : Set (EuclideanSpace ℝ (Fin 2)) := ball p₀ R ∩ {p | 0 < p 1}
  have hx_abs : |x| = x := abs_of_pos (hx₀.trans_le hx.1)
  have hxR_ineq : |x| + 2 * R ≤ a - 2 * r := by
    rw [hx_abs]
    have hrR : r < R := hr_R
    dsimp only [R] at hrR ⊢
    linarith [hx.2]
  have hH_sub : H ⊆ D_r := halfBall_subset_roundedTriangle hr_pos hxR_ineq
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ v p - w_r p
  let grad_ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ gradient v p - c_r • g_r p
  have hψ_cont : ContinuousOn ψ (closure H) := (hv_cont.sub hw_cont).mono (closure_mono hH_sub)
  have hψ_cd : ContDiffOn ℝ 2 ψ H :=
    (((contDiff_triangleTorsionPoly a).contDiffOn.of_le (by simp)).sub hw_cd).mono hH_sub
  have hψ_harm : ∀ p ∈ H, Δ ψ p = 0 := fun p hp ↦ by
    have hpD : p ∈ D_r := hH_sub hp
    have hv_at : ContDiffAt ℝ 2 v p := (contDiff_triangleTorsionPoly a).contDiffAt.of_le (by simp)
    have hw_at : ContDiffAt ℝ 2 w_r p := hw_cd.contDiffAt (hD_r.isOpen.mem_nhds hpD)
    have hsub := hv_at.laplacian_sub hw_at
    change Δ (v - w_r) p = _ at hsub
    change Δ (v - w_r) p = 0
    rw [hsub, hv_lap p, hw_lap p hpD]
    ring
  have hψ_bdry : ∀ s ∈ Icc (x - R) (x + R), ψ (WithLp.toLp 2 ![s, 0]) = 0 := fun s hs ↦ by
    have hs_abs : |s| ≤ a - 2 * r := by
      rw [abs_le]
      dsimp only [R] at hs ⊢
      constructor <;> linarith [hx₀, hx.1, hx.2, hr_pos, hr_R, hs.1, hs.2]
    have hs_fr : WithLp.toLp 2 ![s, 0] ∈ frontier D_r :=
      bottom_mem_frontier_roundedTriangle ha hr_pos hr_a hs_abs
    have hvs : v (WithLp.toLp 2 ![s, 0]) = 0 := by simp [v, triangleTorsionPoly_apply]
    have hws : w_r (WithLp.toLp 2 ![s, 0]) = 0 := by simp [w_r, hu_bdry _ hs_fr]
    simp [ψ, hvs, hws]
  have hψ_bdd : ∀ p ∈ H, 0 ≤ ψ p ∧ ψ p ≤ C * r := fun p hp ↦ by
    have hp_cl : p ∈ closure D_r := subset_closure (hH_sub hp)
    exact ⟨sub_nonneg.mpr (hw_le_v p hp_cl), sub_le_iff_le_add'.mpr (hv_le_w p hp_cl)⟩
  have hp₀_fr : p₀ ∈ frontier D_r :=
    bottom_mem_frontier_roundedTriangle ha hr_pos hr_a (by rw [hx_abs]; linarith [hx.2, hr_R])
  have hgrad_cont : ContinuousWithinAt grad_ψ H p₀ := by
    have hv_g : ContinuousWithinAt (gradient v) H p₀ :=
      ((contDiff_triangleTorsionPoly a).continuous_gradient (by simp)).continuousWithinAt
    have hg_c : ContinuousWithinAt (fun p ↦ c_r • g_r p) H p₀ :=
      (hg_cont.const_smul c_r).continuousWithinAt (frontier_subset_closure hp₀_fr) |>.mono
        (hH_sub.trans subset_closure)
    exact hv_g.sub hg_c
  have hgrad_eq : ∀ p ∈ H, grad_ψ p = gradient ψ p := fun p hp ↦ by
    have hpD : p ∈ D_r := hH_sub hp
    have hv_d : DifferentiableAt ℝ v p :=
      (contDiff_triangleTorsionPoly a).differentiable (by simp) p
    have hu_d : DifferentiableAt ℝ u_r p :=
      (hu_cd.contDiffAt (hD_r.isOpen.mem_nhds hpD)).differentiableAt (by decide)
    have hw_d : DifferentiableAt ℝ w_r p := hu_d.const_smul c_r
    have hg_p : g_r p = gradient u_r p := hg_eq hpD
    have hgw : gradient w_r p = c_r • gradient u_r p := by
      simpa [w_r] using TauCeti.gradient_const_smul (f := u_r) (x := p) c_r
    change gradient v p - c_r • g_r p = gradient (v - w_r) p
    rw [TauCeti.gradient_sub hv_d hw_d, hgw, hg_p]
  have hbar := harmonic_halfBall_normal_deriv_bound hR_pos (mul_nonneg hC_pos.le hr_pos.le)
    hψ_cont hψ_cd hψ_harm hψ_bdry hψ_bdd hgrad_cont hgrad_eq
  simpa [grad_ψ, v, c_r, R] using hbar

private lemma roundedTriangle_boundary_grad_tendsto {a x₀ x₁ : ℝ} (ha : 0 < a) (hx₀ : 0 < x₀)
    (hx₀₁ : x₀ < x₁) (hx₁ : x₁ < a) :
    let α : ℝ≥0 := 1 / 2
    have hα : 0 < α := by norm_num
    have hα1 : α < 1 := by norm_num
    ∀ x ∈ Icc x₀ x₁,
      Tendsto
        (fun r : ℝ ↦ if hr : 0 < r ∧ r < a / 4 then
          ‖normalizedTorsionGrad (by decide) hα hα1
            (isC2AlphaDomain_roundedTriangle ha hr.1 hr.2 hα1.le) (WithLp.toLp 2 ![x, 0])‖
          else 0)
        (𝓝[>] 0)
        (𝓝 (3 * triangleTorsionCoeff a * (a ^ 2 - x ^ 2))) := by
  intro α hα hα1 x hx
  let D : Set (EuclideanSpace ℝ (Fin 2)) := equilateralTriangle a
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := triangleTorsionPoly a
  let lamD : ℝ := 4 * a * triangleTorsionCoeff a * Real.sqrt 3
  have hlamD_pos : 0 < lamD := by have := triangleTorsionCoeff_pos ha; positivity
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_bound_triangleTorsionPoly_frontier_roundedTriangle ha
  let R : ℝ := (a - x₁) / 4
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_lt : R < a / 4 := by dsimp only [R]; linarith
  let Mvol : ℝ := volume.real D
  have hv_int_D : IntegrableOn v D :=
    ((contDiff_triangleTorsionPoly a).continuous.continuousOn.integrableOn_compact
      (isBounded_equilateralTriangle a).isCompact_closure).mono_set subset_closure
  have h_est : ∀ (r : ℝ) (hr : r ∈ Ioo 0 R),
      let hr_a : r < a / 4 := hr.2.trans hR_lt
      let D_r := roundedTriangle a r
      let hD_r := isC2AlphaDomain_roundedTriangle ha hr.1 hr_a hα1.le
      let lam_r := normalizedTorsionLambda (by decide) hα hα1 hD_r
      let g_r := normalizedTorsionGrad (by decide) hα hα1 hD_r
      (∫ p in D_r, v p) - Mvol * (C * r) ≤ lamD / lam_r ∧
        lamD / lam_r ≤ ∫ p in D_r, v p ∧
        ‖gradient v (WithLp.toLp 2 ![x, 0]) - (lamD / lam_r) • g_r (WithLp.toLp 2 ![x, 0])‖ ≤
          4 * (C * r) / R := fun r hr ↦ by
    have hr_a : r < a / 4 := hr.2.trans hR_lt
    let hD_r := isC2AlphaDomain_roundedTriangle ha hr.1 hr_a hα1.le
    obtain ⟨hw_le, hv_le, hlow, hupp⟩ :=
      roundedTriangle_torsion_bounds ha hC_pos hr.1 hr_a hα1.le (hC_bd r ⟨hr.1, hr_a⟩) hv_int_D
        (normalizedTorsionPair_spec (by decide) hα hα1 hD_r)
        (normalizedTorsionLambda_pos (by decide) hα hα1 hD_r)
    exact ⟨hlow, hupp,
      roundedTriangle_torsion_grad_diff ha hx₀ hx hC_pos hr.1 hr.2 hr_a hα1.le
        (normalizedTorsionPair_spec (by decide) hα hα1 hD_r)
        (normalizedTorsionLambda_pos (by decide) hα hα1 hD_r)
        (continuousOn_normalizedTorsionGrad (by decide) hα hα1 hD_r)
        (fun _ hp ↦ normalizedTorsionGrad_eq_gradient_of_mem (by decide) hα hα1 hD_r hp)
        hw_le hv_le⟩
  have hev_lam : Tendsto
      (fun r : ℝ ↦ if hr : 0 < r ∧ r < a / 4 then
        lamD / normalizedTorsionLambda (by decide) hα hα1
          (isC2AlphaDomain_roundedTriangle ha hr.1 hr.2 hα1.le)
        else 1)
      (𝓝[>] 0) (𝓝 1) := by
    have h_int_tend := tendsto_integral_triangleTorsionPoly_roundedTriangle ha
    have h_low_tend : Tendsto (fun r : ℝ ↦ (∫ p in roundedTriangle a r, v p) - Mvol * (C * r))
        (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun r : ℝ ↦ Mvol * (C * r)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ ↦ Mvol * (C * r)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h_int_tend.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low_tend h_int_tend ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr
      have hr_a : r < a / 4 := hr.2.trans hR_lt
      split_ifs with hcond
      · exact (h_est r hr).1
      · exact absurd ⟨hr.1, hr_a⟩ hcond
    · filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr
      have hr_a : r < a / 4 := hr.2.trans hR_lt
      split_ifs with hcond
      · exact (h_est r hr).2.1
      · exact absurd ⟨hr.1, hr_a⟩ hcond
  let gv : EuclideanSpace ℝ (Fin 2) := gradient v (WithLp.toLp 2 ![x, 0])
  have hgv_norm : ‖gv‖ = 3 * triangleTorsionCoeff a * (a ^ 2 - x ^ 2) :=
    norm_gradient_triangleTorsionPoly_bottom ha
      (by rw [abs_of_pos (hx₀.trans_le hx.1)]; linarith [hx.2])
  have h_prod_tend : Tendsto
      (fun r : ℝ ↦ if hr : 0 < r ∧ r < a / 4 then
        (lamD / normalizedTorsionLambda (by decide) hα hα1
            (isC2AlphaDomain_roundedTriangle ha hr.1 hr.2 hα1.le)) *
          ‖normalizedTorsionGrad (by decide) hα hα1
            (isC2AlphaDomain_roundedTriangle ha hr.1 hr.2 hα1.le) (WithLp.toLp 2 ![x, 0])‖
        else ‖gv‖)
      (𝓝[>] 0) (𝓝 ‖gv‖) := by
    have h_bar_tend : Tendsto (fun r : ℝ ↦ 4 * (C * r) / R) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ 4 * (C * r) / R) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_bar_tend
    filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr
    have hr_a : r < a / 4 := hr.2.trans hR_lt
    split_ifs with hcond
    · have hlam_r_pos : 0 < normalizedTorsionLambda (by decide) hα hα1
          (isC2AlphaDomain_roundedTriangle ha hr.1 hr_a hα1.le) :=
        normalizedTorsionLambda_pos (by decide) hα hα1 _
      have hc_pos : 0 < lamD / normalizedTorsionLambda (by decide) hα hα1
          (isC2AlphaDomain_roundedTriangle ha hr.1 hr_a hα1.le) :=
        div_pos hlamD_pos hlam_r_pos
      have hrev := abs_norm_sub_norm_le gv
        ((lamD / normalizedTorsionLambda (by decide) hα hα1
          (isC2AlphaDomain_roundedTriangle ha hr.1 hr_a hα1.le)) •
          normalizedTorsionGrad (by decide) hα hα1
            (isC2AlphaDomain_roundedTriangle ha hr.1 hr_a hα1.le) (WithLp.toLp 2 ![x, 0]))
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le] at hrev
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hrev.trans (h_est r hr).2.2
    · exact absurd ⟨hr.1, hr_a⟩ hcond
  have hdiv_tend := h_prod_tend.div hev_lam one_ne_zero
  rw [div_one, hgv_norm] at hdiv_tend
  refine hdiv_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr
  have hr_a : r < a / 4 := hr.2.trans hR_lt
  dsimp only [Pi.div_apply]
  split_ifs with hcond
  · have hlam_r_pos : 0 < normalizedTorsionLambda (by decide) hα hα1
        (isC2AlphaDomain_roundedTriangle ha hr.1 hr_a hα1.le) :=
      normalizedTorsionLambda_pos (by decide) hα hα1 _
    have hc_ne : lamD / normalizedTorsionLambda (by decide) hα hα1
        (isC2AlphaDomain_roundedTriangle ha hr.1 hr_a hα1.le) ≠ 0 :=
      (div_pos hlamD_pos hlam_r_pos).ne'
    field_simp [hc_ne]
  · exact absurd ⟨hr.1, hr_a⟩ hcond

/-- **Smooth convex initial-data lemma**: under the contact-line concavity
growth assumption `F'(r) > 0`, `F` analytic on `(0, ∞)`, and `lim_{r → 0⁺} F''(r) / F'(r) ≥ γ > 0`,
there exist a smooth bounded convex domain `Ω₀ ⊆ ℝ²` in `{y ≥ 0}` and `0 < x₀ < x₁` with
`[x₀, x₁] × {0} ⊆ frontier Ω₀` such that any normalized torsion solution `(u, λ₀)` with continuous
gradient extension `g` on `closure Ω₀` satisfies strict midpoint convexity of `x ↦ F(‖g(x, 0)‖)`
on `[x₀, x₁]`. -/
theorem lemma_initialData {F : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hFa : AnalyticOnNhd ℝ F (Ioi 0)) (hFp : ∀ r > 0, 0 < deriv F r)
    (hlim : ∃ L : EReal, (γ : EReal) ≤ L ∧
      Tendsto (fun r ↦ ((deriv (deriv F) r / deriv F r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L)) :
    ∃ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) (x₀ x₁ : ℝ),
      IsSmoothConnectedDomain Ω₀ ∧ Convex ℝ Ω₀ ∧ 0 < x₀ ∧ x₀ < x₁ ∧
      (∀ p ∈ Ω₀, 0 ≤ p 1) ∧
      (∀ x ∈ Icc x₀ x₁, WithLp.toLp 2 ![x, 0] ∈ frontier Ω₀) ∧
      ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (lam : ℝ)
        (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        ContinuousOn u (closure Ω₀) → ContDiffOn ℝ 2 u Ω₀ →
        (∀ p ∈ Ω₀, -Δ u p = lam) → (∀ p ∈ frontier Ω₀, u p = 0) →
        (∫ p in Ω₀, u p = 1) → ContinuousOn g (closure Ω₀) →
        Set.EqOn g (gradient u) Ω₀ →
        F ‖g (WithLp.toLp 2 ![(x₀ + x₁) / 2, 0])‖ <
          (F ‖g (WithLp.toLp 2 ![x₀, 0])‖ + F ‖g (WithLp.toLp 2 ![x₁, 0])‖) / 2 := by
  obtain ⟨a, x₀, x₁, ha, hx₀, hx₀₁, hx₁, hstrict⟩ :=
    exists_triangle_strict_midpoint_convexity hγ hFa hFp hlim
  let xm : ℝ := (x₀ + x₁) / 2
  have hxm_mem : xm ∈ Icc x₀ x₁ := ⟨by dsimp only [xm]; linarith, by dsimp only [xm]; linarith⟩
  have hx₀_mem : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl, hx₀₁.le⟩
  have hx₁_mem : x₁ ∈ Icc x₀ x₁ := ⟨hx₀₁.le, le_rfl⟩
  let q : ℝ → ℝ := fun x ↦ 3 * triangleTorsionCoeff a * (a ^ 2 - x ^ 2)
  have hq_pos : ∀ x ∈ Icc x₀ x₁, 0 < q x := fun x hx ↦ by
    have hc : 0 < triangleTorsionCoeff a := triangleTorsionCoeff_pos ha
    have hx_lt : x < a := hx.2.trans_lt hx₁
    have hsq : x ^ 2 < a ^ 2 := sq_lt_sq' (by linarith [hx₀, hx.1]) hx_lt
    exact mul_pos (by positivity) (sub_pos.mpr hsq)
  let α : ℝ≥0 := 1 / 2
  have hα : 0 < α := by norm_num
  have hα1 : α < 1 := by norm_num
  let G : ℝ → ℝ → ℝ := fun x r ↦
    if hr : 0 < r ∧ r < a / 4 then
      ‖normalizedTorsionGrad (by decide) hα hα1
        (isC2AlphaDomain_roundedTriangle ha hr.1 hr.2 hα1.le) (WithLp.toLp 2 ![x, 0])‖
    else 0
  have hF_tend : ∀ x ∈ Icc x₀ x₁, Tendsto (fun r ↦ F (G x r)) (𝓝[>] 0) (𝓝 (F (q x))) :=
    fun x hx ↦ ((hFa (q x) (hq_pos x hx)).continuousAt.tendsto).comp
      (roundedTriangle_boundary_grad_tendsto ha hx₀ hx₀₁ hx₁ x hx)
  have hL_tend : Tendsto (fun r ↦ F (G xm r)) (𝓝[>] 0) (𝓝 (F (q xm))) := hF_tend xm hxm_mem
  have hR_tend : Tendsto (fun r ↦ (F (G x₀ r) + F (G x₁ r)) / 2) (𝓝[>] 0)
      (𝓝 ((F (q x₀) + F (q x₁)) / 2)) :=
    ((hF_tend x₀ hx₀_mem).add (hF_tend x₁ hx₁_mem)).div_const 2
  have hev_lt : ∀ᶠ r : ℝ in 𝓝[>] 0,
      F (G xm r) < (F (G x₀ r) + F (G x₁ r)) / 2 := by
    let mid : ℝ := (F (q xm) + (F (q x₀) + F (q x₁)) / 2) / 2
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, F (G xm r) < mid :=
      hL_tend (Iio_mem_nhds (by dsimp only [mid]; linarith [hstrict]))
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, mid < (F (G x₀ r) + F (G x₁ r)) / 2 :=
      hR_tend (Ioi_mem_nhds (by dsimp only [mid]; linarith [hstrict]))
    filter_upwards [h1, h2] with r hr1 hr2
    exact hr1.trans hr2
  let R : ℝ := (a - x₁) / 4
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_lt : R < a / 4 := by dsimp only [R]; linarith
  obtain ⟨r, hr_ineq, hr_Ioo⟩ := (hev_lt.and (Ioo_mem_nhdsGT hR_pos)).exists
  have hr_pos : 0 < r := hr_Ioo.1
  have hr_a : r < a / 4 := hr_Ioo.2.trans hR_lt
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := roundedTriangle a r
  have hΩ₀_sm : IsSmoothConnectedDomain Ω₀ := isSmoothConnectedDomain_roundedTriangle ha hr_pos hr_a
  have hΩ₀_c2 : IsC2AlphaDomain (by decide) Ω₀ α :=
    isC2AlphaDomain_roundedTriangle ha hr_pos hr_a hα1.le
  refine ⟨Ω₀, x₀, x₁, hΩ₀_sm, convex_roundedTriangle a r, hx₀, hx₀₁,
    fun p hp ↦ (roundedTriangle_subset_upperHalf hr_pos hp).le,
    fun x hx ↦ bottom_mem_frontier_roundedTriangle ha hr_pos hr_a (by
      rw [abs_of_pos (hx₀.trans_le hx.1)]
      have hrR : r < R := hr_Ioo.2
      dsimp only [R] at hrR
      linarith [hx.2]),
    fun u lam g hu_cont hu_cd hu_lap hu_bdry hu_int hg_cont hg_eq ↦ ?_⟩
  have hg_eq_canonical :=
    (eqOn_normalizedTorsionGrad_of_pde (by decide) hα hα1 hΩ₀_c2 hu_cont hu_cd hu_lap hu_bdry
      hu_int hg_cont hg_eq).2.2
  have hbot : ∀ x ∈ Icc x₀ x₁, WithLp.toLp 2 ![x, 0] ∈ closure Ω₀ := fun x hx ↦
    frontier_subset_closure (bottom_mem_frontier_roundedTriangle ha hr_pos hr_a (by
      rw [abs_of_pos (hx₀.trans_le hx.1)]
      have hrR : r < R := hr_Ioo.2
      dsimp only [R] at hrR
      linarith [hx.2]))
  have hpt : ∀ x ∈ Icc x₀ x₁, g (WithLp.toLp 2 ![x, 0]) =
      normalizedTorsionGrad (by decide) hα hα1 hΩ₀_c2 (WithLp.toLp 2 ![x, 0]) := fun x hx ↦
    hg_eq_canonical (hbot x hx)
  have hG : ∀ x ∈ Icc x₀ x₁, ‖g (WithLp.toLp 2 ![x, 0])‖ = G x r := fun x hx ↦ by
    dsimp only [G]
    split_ifs with hcond
    · rw [hpt x hx]
    · exact absurd ⟨hr_pos, hr_a⟩ hcond
  simpa [xm, hG xm hxm_mem, hG x₀ hx₀_mem, hG x₁ hx₁_mem] using hr_ineq

/-- Specialization of `lemma_initialData` directly stating the strict midpoint inequality for the
canonical `TauCeti.PDE.normalizedTorsionGrad` at any Hölder exponent `α ∈ (0, 1)`. -/
theorem lemma_initialData_torsion {F : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hFa : AnalyticOnNhd ℝ F (Ioi 0)) (hFp : ∀ r > 0, 0 < deriv F r)
    (hlim : ∃ L : EReal, (γ : EReal) ≤ L ∧
      Tendsto (fun r ↦ ((deriv (deriv F) r / deriv F r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L)) :
    ∃ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) (x₀ x₁ : ℝ),
      IsSmoothConnectedDomain Ω₀ ∧ Convex ℝ Ω₀ ∧ 0 < x₀ ∧ x₀ < x₁ ∧
      (∀ p ∈ Ω₀, 0 ≤ p 1) ∧
      (∀ x ∈ Icc x₀ x₁, WithLp.toLp 2 ![x, 0] ∈ frontier Ω₀) ∧
      ∀ (hΩ₀ : IsSmoothConnectedDomain Ω₀) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1),
        F ‖normalizedTorsionGrad (by decide) hα hα1
            (hΩ₀.toIsC2AlphaDomain le_rfl hα1.le) (WithLp.toLp 2 ![(x₀ + x₁) / 2, 0])‖ <
          (F ‖normalizedTorsionGrad (by decide) hα hα1
              (hΩ₀.toIsC2AlphaDomain le_rfl hα1.le) (WithLp.toLp 2 ![x₀, 0])‖ +
            F ‖normalizedTorsionGrad (by decide) hα hα1
              (hΩ₀.toIsC2AlphaDomain le_rfl hα1.le) (WithLp.toLp 2 ![x₁, 0])‖) / 2 := by
  obtain ⟨Ω₀, x₀, x₁, hΩ₀, hconv, hx₀, hx₀₁, hupper, hbot, hV⟩ :=
    lemma_initialData hγ hFa hFp hlim
  refine ⟨Ω₀, x₀, x₁, hΩ₀, hconv, hx₀, hx₀₁, hupper, hbot, fun hΩ₀' α hα hα1 ↦ ?_⟩
  let hΩ₀_c2 : IsC2AlphaDomain (by decide) Ω₀ α := hΩ₀'.toIsC2AlphaDomain le_rfl hα1.le
  let u := normalizedTorsionSol (by decide) hα hα1 hΩ₀_c2
  let lam := normalizedTorsionLambda (by decide) hα hα1 hΩ₀_c2
  let g := normalizedTorsionGrad (by decide) hα hα1 hΩ₀_c2
  obtain ⟨hu_cont, hu_cd, _, _, hu_lap, hu_bdry, hu_int⟩ :=
    (isNormalizedTorsionPair_iff α Ω₀ u lam).mp
      (normalizedTorsionPair_spec (by decide) hα hα1 hΩ₀_c2)
  exact hV u lam g hu_cont hu_cd hu_lap hu_bdry hu_int
    (continuousOn_normalizedTorsionGrad (by decide) hα hα1 hΩ₀_c2)
    fun p hp ↦ normalizedTorsionGrad_eq_gradient_of_mem (by decide) hα hα1 hΩ₀_c2 hp

end Papers.arxiv_2210_12281

end
