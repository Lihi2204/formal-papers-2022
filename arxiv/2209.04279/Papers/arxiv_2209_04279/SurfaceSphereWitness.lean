module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Waters and Matthew Cherrie, "The normal map as a vector field", arXiv:2209.04279,
https://arxiv.org/abs/2209.04279 (Balkan Journal of Geometry and its Applications, 2022).
Original paper copyright (c) 2022 Thomas Waters and Matthew Cherrie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_04279.SurfaceCompactification
public import Papers.arxiv_2209_04279.SurfaceDistSqMorse

import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Section 4C: Unit-Sphere Witness for `D²_p` Morse Sum and `S³` Compactification

Verifies `morse_surfaceDistSqSphere_index_sum` and `compactifiedSurfaceNormalMap` on the unit
sphere `r(x) = x`, inward normal `n(x) = -x`, and external point `p = (2, 0, 0)`, proving
unconditionally that `D²_p(x) = 5 - 4 * sphereHeight e₀ x` is Morse on `S²` with
`n⁺_p + n⁻_p - n⁰_p = 2`, while `compactifiedSurfaceNormalMap` on `S³` vanishes at
`s3NorthPole`, `s3SouthPole`, and `Φ(e₀, -1)`, `Φ(-e₀, 3)`, with `i_N = -1`, `i_S = -1`, and
finite critical point index sum `2`.

## Source correspondence

* `normal_map_vector_field.tex` (`arXiv:2209.04279`, Section 4, lines 156–164).
-/

public section

noncomputable section

open Bundle Filter Metric Module PaperLib Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff EuclideanSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2209_04279

section UnitSphereWitness

local instance instFactFinrankSphereTwoWitness :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

/-- Non-vacuity witness on the unit sphere `r(x) = x`, inward normal `n(x) = -x`, and
generic external point `p = (2, 0, 0)`:
1. `D²_p(x) = 5 - 4 * sphereHeight e₀ x` is a Morse function on `S²` satisfying
   `n⁺_p + n⁻_p - n⁰_p = 2`;
2. its compactified normal-map vector field on `S³` vanishes at `s3NorthPole`, `s3SouthPole`, and
   the two finite critical points `Φ(e₀, -1)` and `Φ(-e₀, 3)`, has individual pole indices
   `i_N = -1` and `i_S = -1`, and finite critical point index sum `2`. -/
theorem unitSphere_compactified_witness :
    (let r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
      Subtype.val
    let n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ -(x : EuclideanSpace ℝ (Fin 3))
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let hr : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 r :=
      contMDiff_coe_sphere (n := 2) (m := 2)
    let hn : Continuous n := continuous_subtype_val.neg
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three]⟩
    TauCeti.IsMorse (𝓡 2) (surfaceDistSqSphere r p) ∧
    ((TauCeti.criticalCount (𝓡 2) (surfaceDistSqSphere r p) 2).toNat : ℤ) +
      (TauCeti.criticalCount (𝓡 2) (surfaceDistSqSphere r p) 0).toNat -
      (TauCeti.criticalCount (𝓡 2) (surfaceDistSqSphere r p) 1).toNat = 2 ∧
    PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
      (by simp [finrank_euclideanSpace])
      (continuous_compactifiedSurfaceNormalMap hr hn p) s3NorthPole = -1 ∧
    PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
      (by simp [finrank_euclideanSpace])
      (continuous_compactifiedSurfaceNormalMap hr hn p) s3SouthPole = -1 ∧
    compactifiedSurfaceNormalMap hr n p (sphereTwoProdRealToSphereThree e₀ (-1)) = 0 ∧
    compactifiedSurfaceNormalMap hr n p (sphereTwoProdRealToSphereThree (-e₀) 3) = 0 ∧
    ∃ hZ : {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        compactifiedSurfaceNormalMap hr n p y = 0}.Finite,
      ∑ z ∈ (hZ.toFinset \ {s3NorthPole, s3SouthPole}),
        PoincareHopf.vectorFieldIndex (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
          (by simp [finrank_euclideanSpace])
          (continuous_compactifiedSurfaceNormalMap hr hn p) z = 2) := by
  intro r n p hr hn e₀
  have hdist_eq : surfaceDistSqSphere r p = fun x ↦ 5 - 4 * TauCeti.sphereHeight e₀ x := by
    ext x
    have hx1 : inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
    have hp1 : inner ℝ p p = 4 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [p]
      norm_num
    have hxp : inner ℝ (x : EuclideanSpace ℝ (Fin 3)) p = 2 * TauCeti.sphereHeight e₀ x := by
      rw [TauCeti.sphereHeight_apply]
      have hp_eq : p = (2 : ℝ) • (e₀ : EuclideanSpace ℝ (Fin 3)) := by
        ext i; fin_cases i <;> simp [p, e₀]
      rw [hp_eq, real_inner_smul_right]
    have hrx : (r x : EuclideanSpace ℝ (Fin 3)) = x := rfl
    have hpx : inner ℝ p (x : EuclideanSpace ℝ (Fin 3)) = 2 * TauCeti.sphereHeight e₀ x := by
      rw [real_inner_comm]
      exact hxp
    rw [surfaceDistSqSphere_def, ← real_inner_self_eq_norm_sq, hrx,
      inner_sub_left, inner_sub_right, inner_sub_right, hx1, hp1, hxp, hpx]
    ring
  have hm_h := TauCeti.isMorse_sphereHeight (n := 2) e₀
  have hm_d2 : TauCeti.IsMorse (𝓡 2) (surfaceDistSqSphere r p) := by
    rw [hdist_eq, TauCeti.isMorse_iff]
    refine ⟨contMDiff_const.sub (contMDiff_const.mul (TauCeti.contMDiff_sphereHeight e₀)), ?_⟩
    intro x hcrit
    let ψ := (extChartAt (𝓡 2) x).symm
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.sphereHeight e₀ ∘ ψ
    let z₀ : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡 2) x x
    have hsymm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ ψ := by
      simpa [ψ, extChartAt_coe_symm, TauCeti.chartAt_sphere] using
        (TauCeti.isSmoothEmbedding_stereographic'_symm (-x) (k := ∞)).contMDiff
    have hg_cd : ContDiff ℝ ∞ g :=
      contMDiff_iff_contDiff.1 ((TauCeti.contMDiff_sphereHeight e₀).comp hsymm)
    have hg_diff : ∀ z, DifferentiableAt ℝ g z :=
      fun z ↦ hg_cd.differentiable (by simp) z
    have hf_eq : ((fun y ↦ (5 : ℝ) - 4 * TauCeti.sphereHeight e₀ y) ∘ ψ) =
        fun z ↦ 5 + (-4 : ℝ) • g z := by
      ext z; simp [g, smul_eq_mul]; ring
    have hfderiv_eq : fderiv ℝ (fun z ↦ 5 + (-4 : ℝ) • g z) = (-4 : ℝ) • fderiv ℝ g := by
      ext z v
      have hfd : HasFDerivAt (fun z ↦ 5 + (-4 : ℝ) • g z) ((-4 : ℝ) • fderiv ℝ g z) z :=
        ((hg_diff z).hasFDerivAt.const_smul (-4 : ℝ)).const_add 5
      rw [hfd.fderiv]
      rfl
    have hcrit_add : fderiv ℝ (fun z ↦ 5 + (-4 : ℝ) • g z) z₀ = 0 := by
      change fderiv ℝ ((fun y ↦ 5 - 4 * TauCeti.sphereHeight e₀ y) ∘ ψ) z₀ = 0 at hcrit
      rwa [hf_eq] at hcrit
    have hcrit_h : fderiv ℝ g z₀ = 0 := by
      have hcrit' := hcrit_add
      rw [hfderiv_eq, Pi.smul_apply] at hcrit'
      exact (smul_eq_zero.1 hcrit').resolve_left (by norm_num)
    have hnd_h := hm_h.isManifoldNondegenerateCriticalPoint hcrit_h
    rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff] at hnd_h ⊢
    change TauCeti.IsNondegenerateCriticalPoint
      ((fun y ↦ (5 : ℝ) - 4 * TauCeti.sphereHeight e₀ y) ∘ ψ) z₀
    rw [hf_eq]
    refine ⟨contDiffAt_const.add
      ((contDiffAt_const (c := (-4 : ℝ))).smul (hnd_h.contDiffAt : ContDiffAt ℝ 2 g z₀)),
      hcrit_add, ?_⟩
    · have hfg_diff : DifferentiableAt ℝ (fderiv ℝ g) z₀ :=
        ((contDiff_succ_iff_fderiv (n := 1)).mp (hg_cd.of_le (by simp))).2.2.differentiable
          one_ne_zero z₀
      have hf2 : fderiv ℝ (fderiv ℝ (fun z ↦ 5 + (-4 : ℝ) • g z)) z₀ =
          (-4 : ℝ) • fderiv ℝ (fderiv ℝ g) z₀ := by
        have hfd2 := hfg_diff.hasFDerivAt.const_smul (-4 : ℝ)
        rw [hfderiv_eq]
        exact hfd2.fderiv
      rw [hf2]
      obtain ⟨e, he⟩ := (hnd_h.isInvertible :
        (fderiv ℝ (fderiv ℝ g) z₀).IsInvertible)
      rw [← he]
      apply ContinuousLinearMap.IsInvertible.of_inverse
        (g := (-4 : ℝ)⁻¹ • e.symm.toContinuousLinearMap)
      all_goals ext v; simp [smul_smul]
  have hm_res := morse_surfaceDistSqSphere_index_sum hm_d2
  have hzero_set : {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      compactifiedSurfaceNormalMap hr n p y = 0} =
      {s3NorthPole, s3SouthPole,
        sphereTwoProdRealToSphereThree e₀ (-1),
        sphereTwoProdRealToSphereThree (-e₀) 3} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hyN : y = s3NorthPole
    · subst hyN; simp [compactifiedSurfaceNormalMap_northPole]
    by_cases hyS : y = s3SouthPole
    · subst hyS; simp [compactifiedSurfaceNormalMap_southPole]
    let xr := sphereThreeToSphereTwoProdReal y hyN hyS
    have hy_eq : sphereTwoProdRealToSphereThree xr.1 xr.2 = y :=
      sphereTwoProdRealToSphereThree_right_inv y hyN hyS
    have hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x) := by
      intro x u v huv
      have huv' : (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val x u :
          EuclideanSpace ℝ (Fin 3)) =
          (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val x v :
          EuclideanSpace ℝ (Fin 3)) :=
        congrArg (fun w : TangentSpace (𝓡 3) (r x) ↦ (w : EuclideanSpace ℝ (Fin 3))) huv
      rw [← TauCeti.coe_sphereTangentEquiv_apply x u,
          ← TauCeti.coe_sphereTangentEquiv_apply x v] at huv'
      exact (TauCeti.sphereTangentEquiv x).injective (Subtype.ext huv')
    have hn_norm : ∀ x, ‖n x‖ = 1 := fun x ↦ by
      simp [n, mem_sphere_zero_iff_norm.1 x.2]
    have hn_orth : ∀ x (v : TangentSpace (𝓡 2) x),
        inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r x v) (n x) = 0 := fun x v ↦ by
      let w : EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val x v
      change inner ℝ w (-(x : EuclideanSpace ℝ (Fin 3))) = 0
      rw [inner_neg_right, real_inner_comm, neg_eq_zero]
      exact inner_coe_mvfderiv_subtypeVal_sphere x v
    rw [← hy_eq, compactifiedSurfaceNormalMap_eq_zero_iff_normal hr hinj hn_norm hn_orth]
    constructor
    · intro hnorm
      have hsub : (1 - xr.2) • (xr.1 : EuclideanSpace ℝ (Fin 3)) = p := by
        have : r xr.1 + xr.2 • n xr.1 - p = 0 := hnorm
        simp only [r, n, smul_neg] at this
        calc
          (1 - xr.2) • (xr.1 : EuclideanSpace ℝ (Fin 3)) =
              (xr.1 : EuclideanSpace ℝ (Fin 3)) - xr.2 • (xr.1 : EuclideanSpace ℝ (Fin 3)) := by
            rw [sub_smul, one_smul]
          _ = p := sub_eq_zero.1 this
      have hnorm_eq : |1 - xr.2| = 2 := by
        have hn1 := congrArg norm hsub
        rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 xr.1.2, mul_one] at hn1
        have hp_norm : ‖p‖ = 2 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_three]
          simp [p]
        rw [hn1, hp_norm]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 hnorm_eq with hpos | hneg
      · have hρ : xr.2 = -1 := by linarith
        have hx1 : xr.1 = e₀ := by
          ext i
          have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hsub
          rw [hρ] at hi
          have h2 : (1 - (-1 : ℝ)) = 2 := by norm_num
          rw [h2] at hi
          fin_cases i <;> simp [p, e₀] at hi ⊢ <;> linarith
        right; right; left
        rw [hx1, hρ]
      · have hρ : xr.2 = 3 := by linarith
        have hx1 : xr.1 = -e₀ := by
          ext i
          have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hsub
          rw [hρ] at hi
          have h2 : (1 - (3 : ℝ)) = -2 := by norm_num
          rw [h2] at hi
          fin_cases i <;> simp [p, e₀] at hi ⊢ <;> linarith
        right; right; right
        rw [hx1, hρ]
    · have hfn : ∀ {y₁ y₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
          (h1N h1S h2N h2S), y₁ = y₂ →
          sphereThreeToSphereTwoProdReal y₁ h1N h1S =
          sphereThreeToSphereTwoProdReal y₂ h2N h2S := by
        rintro y₁ y₂ h1N h1S h2N h2S rfl; rfl
      rintro (hN | hS | h1 | h2)
      · exact (hyN (hy_eq.symm ▸ hN)).elim
      · exact (hyS (hy_eq.symm ▸ hS)).elim
      · have hp_eq : (xr.1, xr.2) = (e₀, -1) := by
          simpa [sphereTwoProdRealToSphereThree_left_inv] using
            hfn (sphereTwoProdRealToSphereThree_ne_northPole xr.1 xr.2)
                (sphereTwoProdRealToSphereThree_ne_southPole xr.1 xr.2)
                (sphereTwoProdRealToSphereThree_ne_northPole e₀ (-1))
                (sphereTwoProdRealToSphereThree_ne_southPole e₀ (-1)) h1
        have hx1 : xr.1 = e₀ := congrArg Prod.fst hp_eq
        have hρ : xr.2 = -1 := congrArg Prod.snd hp_eq
        rw [hx1, hρ]
        ext i; fin_cases i <;> simp [r, n, p, e₀]; norm_num
      · have hp_eq : (xr.1, xr.2) = (-e₀, 3) := by
          simpa [sphereTwoProdRealToSphereThree_left_inv] using
            hfn (sphereTwoProdRealToSphereThree_ne_northPole xr.1 xr.2)
                (sphereTwoProdRealToSphereThree_ne_southPole xr.1 xr.2)
                (sphereTwoProdRealToSphereThree_ne_northPole (-e₀) 3)
                (sphereTwoProdRealToSphereThree_ne_southPole (-e₀) 3) h2
        have hx1 : xr.1 = -e₀ := congrArg Prod.fst hp_eq
        have hρ : xr.2 = 3 := congrArg Prod.snd hp_eq
        rw [hx1, hρ]
        ext i; fin_cases i <;> simp [r, n, p, e₀]; norm_num
  have hZ_fin : {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      compactifiedSurfaceNormalMap hr n p y = 0}.Finite := by
    rw [hzero_set]
    exact ((Set.finite_singleton _).insert _).insert _ |>.insert _
  have hz1 : compactifiedSurfaceNormalMap hr n p (sphereTwoProdRealToSphereThree e₀ (-1)) = 0 := by
    change sphereTwoProdRealToSphereThree e₀ (-1) ∈
      {y | compactifiedSurfaceNormalMap hr n p y = 0}
    rw [hzero_set]
    simp
  have hz2 : compactifiedSurfaceNormalMap hr n p (sphereTwoProdRealToSphereThree (-e₀) 3) = 0 := by
    change sphereTwoProdRealToSphereThree (-e₀) 3 ∈
      {y | compactifiedSurfaceNormalMap hr n p y = 0}
    rw [hzero_set]
    simp
  exact ⟨hm_d2, hm_res.1,
    vectorFieldIndex_compactifiedSurfaceNormalMap_northPole hr hn p,
    vectorFieldIndex_compactifiedSurfaceNormalMap_southPole hr hn p,
    hz1, hz2, hZ_fin, compactifiedSurfaceNormalMap_finite_index_sum hr hn p hZ_fin⟩

end UnitSphereWitness

end Papers.arxiv_2209_04279
