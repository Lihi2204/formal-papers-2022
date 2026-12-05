module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00986.BanachAlgebra
public import Papers.arxiv_2206_00986.Subalgebras
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Papers.arxiv_2206_00986.VariationFactor

/-!
# Isometric Equivalence of Planar BV Algebras on Convex Polygons

Basic finite-set bundling (`PlanarBV.ofFinite`), `IsAnticlockwiseConvexPolygon` accessors, cyclic
orientation and line-crossing correspondence for anticlockwise convex polygons, and the isometric
Banach algebra equivalence between `BV(σ)` and `BV(σ̂)` for any two anticlockwise convex `m`-gons
(`arXiv:2206.00986v1`, Section 2.7, Theorem `finite-convex`).

## Main declarations

* `PlanarBV.ofFinite`, `IsAnticlockwiseConvexPolygon.three_le`,
  `IsAnticlockwiseConvexPolygon.injective`, `IsAnticlockwiseConvexPolygon.notMem_convexHull_ne`.
* `convexPolygon_cycle_crossings_le_two`.
* `convexPolygonVertexEquiv`, `vf_map_convexPolygonVertexEquiv`,
  `ePlanarVar_comp_convexPolygonVertexEquiv_symm`, `convexPolygonBVAlgEquiv`,
  `convexPolygonBVLIE`.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`), Section 2.7:
  Theorem `finite-convex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Finite-set bundling and basic `IsAnticlockwiseConvexPolygon` accessors -/

namespace PlanarBV

/-- Bundle any complex-valued function on a finite planar set `σ` as an element of `PlanarBV σ`. -/
def ofFinite {σ : Set ℂ} (hσ : σ.Finite) (f : σ → ℂ) : PlanarBV σ :=
  ⟨f, memPlanarBV_of_finite hσ f⟩

theorem ofFinite_def {σ : Set ℂ} (hσ : σ.Finite) (f : σ → ℂ) :
    ofFinite hσ f = ⟨f, memPlanarBV_of_finite hσ f⟩ := by rfl

@[simp, grind =] theorem ofFinite_apply {σ : Set ℂ} (hσ : σ.Finite) (f : σ → ℂ) (z : σ) :
    ofFinite hσ f z = f z := by rfl
@[simp] theorem coe_ofFinite {σ : Set ℂ} (hσ : σ.Finite) (f : σ → ℂ) :
    (ofFinite hσ f : σ → ℂ) = f := by rfl
@[simp, grind =] theorem supNorm_ofFinite {σ : Set ℂ} (hσ : σ.Finite) (f : σ → ℂ) :
    (ofFinite hσ f).supNorm = (eSupNorm f).toReal := by rfl
@[simp, grind =] theorem variation_ofFinite {σ : Set ℂ} (hσ : σ.Finite) (f : σ → ℂ) :
    (ofFinite hσ f).variation = (ePlanarVar f).toReal := by rfl

end PlanarBV

/-- Every anticlockwise convex polygon has at least `3` vertices. -/
theorem IsAnticlockwiseConvexPolygon.three_le {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) : 3 ≤ m := hz.1

/-- The vertex map of an anticlockwise convex polygon is injective. -/
theorem IsAnticlockwiseConvexPolygon.injective {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) : Function.Injective z := hz.2.1

/-- No vertex of an anticlockwise convex polygon belongs to the convex hull of the others. -/
theorem IsAnticlockwiseConvexPolygon.notMem_convexHull_ne {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (i : Fin m) :
    z i ∉ convexHull ℝ (z '' {j | j ≠ i}) := hz.2.2.1 i

/-! ### Planar orientation determinant and line-crossing characterization -/

/-- Two-dimensional cross product `u.re * v.im - u.im * v.re` in `ℂ`. -/
def cross2d (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem cross2d_def (u v : ℂ) : cross2d u v = u.re * v.im - u.im * v.re := by rfl

/-- Signed twice-area orientation determinant `cross2d (b - a) (c - a)` of three points in `ℂ`. -/
def orient2d (a b c : ℂ) : ℝ := cross2d (b - a) (c - a)

theorem orient2d_def (a b c : ℂ) : orient2d a b c = cross2d (b - a) (c - a) := by rfl

theorem orient2d_cyc (a b c : ℂ) : orient2d a b c = orient2d b c a := by
  dsimp [orient2d, cross2d]; ring

theorem orient2d_swap (a b c : ℂ) : orient2d a c b = -orient2d a b c := by
  dsimp [orient2d, cross2d]; ring

theorem orient2d_swap12 (a b c : ℂ) : orient2d a b c = -orient2d b a c := by
  dsimp [orient2d, cross2d]; ring

@[simp] theorem orient2d_self_left (a b : ℂ) : orient2d a a b = 0 := by
  dsimp [orient2d, cross2d]; ring

@[simp] theorem orient2d_self_right (a b : ℂ) : orient2d a b b = 0 := by
  dsimp [orient2d, cross2d]; ring

@[simp] theorem orient2d_self_outer (a b : ℂ) : orient2d a b a = 0 := by
  dsimp [orient2d, cross2d]; ring

theorem continuous_orient2d_right (a b : ℂ) : Continuous (orient2d a b) := by
  change Continuous fun c : ℂ ↦ (b - a).re * (c - a).im - (b - a).im * (c - a).re; fun_prop

/-- Incidence and strict-separation characterization of `PlanarLine.throughPair hpq` via
`orient2d`. -/
theorem throughPair_mem_and_sOppSide {p q : ℂ} (hpq : p ≠ q) :
    (∀ x : ℂ, x ∈ PlanarLine.throughPair hpq ↔ orient2d p q x = 0) ∧
    (∀ x y : ℂ, (PlanarLine.throughPair hpq).SOppSide x y ↔
      orient2d p q x * orient2d p q y < 0) := by
  obtain ⟨u, hu, c, hmem, hopp⟩ := (PlanarLine.throughPair hpq).exists_unit_normal
  have hp : inner ℝ u p = c := (hmem p).mp (PlanarLine.left_mem_throughPair hpq)
  have hq : inner ℝ u q = c := (hmem q).mp (PlanarLine.right_mem_throughPair hpq)
  have horth : u.re * (q.re - p.re) + u.im * (q.im - p.im) = 0 := by
    have h0 : inner ℝ u (q - p) = 0 := by rw [inner_sub_right, hq, hp, sub_self]
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im] at h0
    linarith
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq u
    rw [hu, one_pow, Complex.normSq_apply] at hns; linarith
  let D : ℝ := (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2
  have hD_pos : 0 < D := by
    have hns := Complex.normSq_pos.mpr (sub_ne_zero.mpr hpq.symm)
    rw [Complex.normSq_apply] at hns
    simp only [Complex.sub_re, Complex.sub_im] at hns; dsimp [D]; nlinarith
  let κ : ℝ := u.im * (q.re - p.re) - u.re * (q.im - p.im)
  have hκ_sq : κ ^ 2 = D := by
    dsimp [κ, D]
    calc (u.im * (q.re - p.re) - u.re * (q.im - p.im)) ^ 2
        = (u.re ^ 2 + u.im ^ 2) * ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) -
            (u.re * (q.re - p.re) + u.im * (q.im - p.im)) ^ 2 := by ring
      _ = (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 := by rw [hu_sq, horth]; ring
  have hκ_ne : κ ≠ 0 := fun h0 ↦ by rw [h0] at hκ_sq; linarith
  have hrel : ∀ x : ℂ, D * (inner ℝ u x - c) = κ * orient2d p q x := fun x ↦ by
    have hsub : inner ℝ u x - c = u.re * (x.re - p.re) + u.im * (x.im - p.im) := by
      rw [← hp, ← inner_sub_right]
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [hsub]; dsimp [D, κ, orient2d, cross2d]
    linear_combination ((q.re - p.re) * (x.re - p.re) + (q.im - p.im) * (x.im - p.im)) * horth
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hmem x, ← sub_eq_zero]
    exact ⟨fun h0 ↦ mul_left_cancel₀ hκ_ne (by rw [← hrel x, h0, mul_zero, mul_zero]),
      fun h0 ↦ mul_left_cancel₀ hD_pos.ne' (by rw [hrel x, h0, mul_zero, mul_zero])⟩
  · rw [hopp x y]
    have hprod : D ^ 2 * ((inner ℝ u x - c) * (inner ℝ u y - c)) =
        D * (orient2d p q x * orient2d p q y) := by
      calc D ^ 2 * ((inner ℝ u x - c) * (inner ℝ u y - c))
          = (D * (inner ℝ u x - c)) * (D * (inner ℝ u y - c)) := by ring
        _ = (κ * orient2d p q x) * (κ * orient2d p q y) := by rw [hrel x, hrel y]
        _ = κ ^ 2 * (orient2d p q x * orient2d p q y) := by ring
        _ = D * (orient2d p q x * orient2d p q y) := by rw [hκ_sq]
    have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD_pos
    exact ⟨fun hlt ↦ by have := hprod ▸ mul_neg_of_pos_of_neg hD2_pos hlt; nlinarith,
      fun hlt ↦ by have := hprod.symm ▸ mul_neg_of_pos_of_neg hD_pos hlt; nlinarith⟩

/-! ### Cyclic orientation and isometric isomorphism of convex polygon BV algebras -/

private lemma not_eq_combo_with_hull {m : ℕ} {z : Fin m → ℂ}
    (hext : ∀ r : Fin m, z r ∉ convexHull ℝ (z '' {s | s ≠ r}))
    {c : ℂ} (hc : c ∈ convexHull ℝ (Set.range z))
    {i j k : Fin m} (hij : i ≠ j) (hkj : k ≠ j) {b₁ b₂ r a : ℝ}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hr : 0 ≤ r) (hra : r < a) (hsum_a : b₁ + b₂ + r = a)
    (heq : a • z j = b₁ • z i + b₂ • z k + r • c) : False := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hc
  obtain ⟨s, w, hw_nonneg, hw_sum, hw_comb⟩ := hc
  rw [Finset.affineCombination_eq_linear_combination s z w hw_sum] at hw_comb
  let w' : Fin m → ℝ := fun t ↦ if t ∈ s then w t else 0
  have hw'_nonneg : ∀ t : Fin m, 0 ≤ w' t := fun t ↦ by
    dsimp [w']; split_ifs with ht; exacts [hw_nonneg t ht, le_rfl]
  have hw'_sum : ∑ t : Fin m, w' t = 1 := by
    dsimp [w']; rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hw_sum
  have hw'_comb : ∑ t : Fin m, w' t • z t = c := by
    have h1 : (∑ t : Fin m, w' t • z t) = ∑ t ∈ s, w t • z t := by
      simp only [w', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    exact h1.trans hw_comb
  have hw'j_le : w' j ≤ 1 :=
    hw'_sum ▸ Finset.single_le_sum (fun t _ ↦ hw'_nonneg t) (Finset.mem_univ j)
  let tSet : Finset (Fin m) := Finset.univ.erase j
  let S : ℝ := a - r * w' j
  have hS_pos : 0 < S := by dsimp [S]; nlinarith [hw'_nonneg j]
  let ν : Fin m → ℝ := fun t ↦
    ((if t = i then b₁ else 0) + (if t = k then b₂ else 0) + r * w' t) / S
  have hν_nonneg : ∀ t ∈ tSet, 0 ≤ ν t := fun t _ ↦
    div_nonneg (add_nonneg (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
      (mul_nonneg hr (hw'_nonneg t))) hS_pos.le
  have hi_mem : i ∈ tSet := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hk_mem : k ∈ tSet := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  have hsum_w'_erase : ∑ t ∈ tSet, w' t = 1 - w' j := by
    have := Finset.add_sum_erase Finset.univ w' (Finset.mem_univ j); linarith [hw'_sum]
  have hsum_comb_erase : ∑ t ∈ tSet, w' t • z t = c - w' j • z j :=
    eq_sub_of_add_eq' <|
      (Finset.add_sum_erase Finset.univ (fun t ↦ w' t • z t) (Finset.mem_univ j)).trans hw'_comb
  have hν_sum : ∑ t ∈ tSet, ν t = 1 := by
    dsimp only [ν]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' tSet i, Finset.sum_ite_eq' tSet k,
      ite_eq_left_iff.mpr fun h ↦ absurd hi_mem h, ite_eq_left_iff.mpr fun h ↦ absurd hk_mem h,
      ← Finset.mul_sum, hsum_w'_erase, div_eq_one_iff_eq hS_pos.ne']
    dsimp [S]; linarith
  have hν_cm : tSet.centerMass ν z = z j := by
    rw [Finset.centerMass_eq_of_sum_1 tSet z hν_sum]
    have hlin : ∑ t ∈ tSet,
        ((if t = i then b₁ else 0) + (if t = k then b₂ else 0) + r * w' t) • z t = S • z j := by
      simp_rw [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq' tSet i, Finset.sum_ite_eq' tSet k,
        ite_eq_left_iff.mpr fun h ↦ absurd hi_mem h, ite_eq_left_iff.mpr fun h ↦ absurd hk_mem h,
        mul_smul, ← Finset.smul_sum, hsum_comb_erase, smul_sub]
      calc b₁ • z i + b₂ • z k + (r • c - r • w' j • z j)
          = (b₁ • z i + b₂ • z k + r • c) - (r * w' j) • z j := by rw [smul_smul]; abel
        _ = a • z j - (r * w' j) • z j := by rw [← heq]
        _ = S • z j := by rw [← sub_smul]
    have hdiv : ∑ t ∈ tSet, ν t • z t = S⁻¹ • S • z j := by
      rw [← hlin, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by simp only [ν, div_eq_inv_mul, mul_smul]
    rw [hdiv, inv_smul_smul₀ hS_pos.ne']
  exact hext j (hν_cm ▸ tSet.centerMass_mem_convexHull hν_nonneg (by linarith) fun t ht ↦
    ⟨t, (Finset.mem_erase.mp ht).1, rfl⟩)

private lemma orient2d_pos_of_lt {m : ℕ} {z : Fin m → ℂ} (hz : IsAnticlockwiseConvexPolygon z)
    {i j k : Fin m} (hij : i < j) (hjk : j < k) : 0 < orient2d (z i) (z j) (z k) := by
  obtain ⟨hm, hinj, hext, c, hc_int, θ, hθ_mono, hθ_span, hpolar⟩ := hz
  have hc_hull : c ∈ convexHull ℝ (Set.range z) := interior_subset hc_int
  let ρ : Fin m → ℝ := fun r ↦ ‖z r - c‖
  have hρ_pos : ∀ r : Fin m, 0 < ρ r := by
    intro r
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hzr ↦ ?_)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc_int)
    let s : Fin m := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hsr : s ≠ r := by
      dsimp [s]; split_ifs with hr0 <;>
        (intro h; have h' := congrArg Fin.val h; simp at h'; omega)
    have hzs_ne : z s - c ≠ 0 := sub_ne_zero.mpr (hzr ▸ hinj.ne hsr)
    let ε : ℝ := δ / (2 * ‖z s - c‖)
    have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hzs_ne))
    let c' : ℂ := c - ε • (z s - c)
    have hc'_mem : c' ∈ convexHull ℝ (Set.range z) := hball <| Metric.mem_ball.mpr <| by
      rw [dist_eq_norm, show c' - c = -(ε • (z s - c)) by dsimp [c']; abel, norm_neg,
        norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      dsimp [ε]; rw [div_mul_eq_div_div, div_mul_cancel₀ _ (norm_pos_iff.mpr hzs_ne).ne']; linarith
    exact not_eq_combo_with_hull hext hc'_mem hsr hsr (b₁ := ε) (b₂ := 0) (r := 1) (a := 1 + ε)
      hε_pos.le le_rfl zero_le_one (by linarith) (by ring)
      (by simp only [c', Complex.real_smul]; push_cast; rw [hzr]; ring)
  have hv_re : ∀ r : Fin m, (z r - c).re = ρ r * Real.cos (θ r) := fun r ↦ by
    simpa [ρ, add_sub_cancel_left, Complex.exp_ofReal_mul_I_re] using
      congrArg (fun w ↦ (w - c).re) (hpolar r)
  have hv_im : ∀ r : Fin m, (z r - c).im = ρ r * Real.sin (θ r) := fun r ↦ by
    simpa [ρ, add_sub_cancel_left, Complex.exp_ofReal_mul_I_im] using
      congrArg (fun w ↦ (w - c).im) (hpolar r)
  let α : ℝ := θ j - θ i
  let β : ℝ := θ k - θ j
  let γ : ℝ := 2 * Real.pi - (θ k - θ i)
  have hα_pos : 0 < α := sub_pos.mpr (hθ_mono hij)
  have hβ_pos : 0 < β := sub_pos.mpr (hθ_mono hjk)
  have hγ_pos : 0 < γ := by
    have hi0 : θ ⟨0, by omega⟩ ≤ θ i :=
      hθ_mono.monotone (show (⟨0, by omega⟩ : Fin m) ≤ i by simp [Fin.le_def])
    have hkm : θ k ≤ θ ⟨m - 1, by omega⟩ :=
      hθ_mono.monotone (show k ≤ ⟨m - 1, by omega⟩ by simp [Fin.le_def]; omega)
    dsimp [γ]; linarith
  have hsum_2pi : α + β + γ = 2 * Real.pi := by dsimp [α, β, γ]; ring
  have horient_eq : orient2d (z i) (z j) (z k) =
      ρ i * ρ j * Real.sin α + ρ j * ρ k * Real.sin β + ρ k * ρ i * Real.sin γ := by
    have hsplit : orient2d (z i) (z j) (z k) =
        cross2d (z i - c) (z j - c) + cross2d (z j - c) (z k - c) +
          cross2d (z k - c) (z i - c) := by dsimp [orient2d, cross2d]; ring
    have hcr : ∀ a b : Fin m, cross2d (z a - c) (z b - c) = ρ a * ρ b * Real.sin (θ b - θ a) := by
      intro a b
      change (z a - c).re * (z b - c).im - (z a - c).im * (z b - c).re = _
      rw [hv_re, hv_im, hv_re, hv_im, Real.sin_sub]; ring
    rw [hsplit, hcr, hcr, hcr]
    have hγ_sin : Real.sin (θ i - θ k) = Real.sin γ := by
      dsimp [γ]; rw [Real.sin_two_pi_sub, show θ i - θ k = -(θ k - θ i) by ring, Real.sin_neg]
    dsimp [α, β]; rw [hγ_sin]
  have hcone : ∀ (a b d : Fin m) (φ u v : ℝ), a ≠ b → d ≠ b → 0 < u → 0 < v → u + v < Real.pi →
      (z a - c).re = ρ a * Real.cos φ → (z a - c).im = ρ a * Real.sin φ →
      (z b - c).re = ρ b * Real.cos (φ + u) → (z b - c).im = ρ b * Real.sin (φ + u) →
      (z d - c).re = ρ d * Real.cos (φ + u + v) → (z d - c).im = ρ d * Real.sin (φ + u + v) →
      0 < ρ a * ρ b * Real.sin u + ρ b * ρ d * Real.sin v - ρ d * ρ a * Real.sin (u + v) := by
    intro a b d φ u v hab hdb hu hv huv hare haim hbre hbim hdre hdim
    by_contra hle; push Not at hle
    have hsin_uv : 0 < Real.sin (u + v) := Real.sin_pos_of_pos_of_lt_pi (by linarith) huv
    have hsin_u : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
    have hsin_v : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv (by linarith)
    let S : ℝ := ρ d * ρ a * Real.sin (u + v)
    have hS_pos : 0 < S := mul_pos (mul_pos (hρ_pos d) (hρ_pos a)) hsin_uv
    let p : ℝ := ρ b * ρ d * Real.sin v / S
    let q : ℝ := ρ a * ρ b * Real.sin u / S
    have hp_pos : 0 < p := div_pos (mul_pos (mul_pos (hρ_pos b) (hρ_pos d)) hsin_v) hS_pos
    have hq_pos : 0 < q := div_pos (mul_pos (mul_pos (hρ_pos a) (hρ_pos b)) hsin_u) hS_pos
    have hpq_le : p + q ≤ 1 := by
      dsimp [p, q]; rw [← add_div, div_le_one hS_pos]; dsimp [S]; linarith
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, φ + u = ψ := ⟨φ + u, rfl⟩
    have hφ_eq : φ = ψ - u := by linarith
    have hφuv_eq : φ + u + v = ψ + v := by linarith
    have hlin_vec : p • (z a - c) + q • (z d - c) = z b - c := by
      have hna := (hρ_pos a).ne'; have hnd := (hρ_pos d).ne'; have hns := hsin_uv.ne'
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hare, hdre, hbre]
        dsimp [p, q, S]
        field_simp [hna, hnd, hns]
        rw [hφuv_eq, hψ, hφ_eq, Real.cos_sub, Real.cos_add, Real.sin_add]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, haim, hdim, hbim]
        dsimp [p, q, S]
        field_simp [hna, hnd, hns]
        rw [hφuv_eq, hψ, hφ_eq, Real.sin_sub, Real.sin_add, Real.sin_add]; ring
    have hcomb_b : (1 : ℝ) • z b = p • z a + q • z d + (1 - p - q) • c := by
      calc (1 : ℝ) • z b = (z b - c) + c := by simp
        _ = (p • (z a - c) + q • (z d - c)) + c := by rw [hlin_vec]
        _ = p • z a + q • z d + (1 - p - q) • c := by module
    exact not_eq_combo_with_hull hext hc_hull hab hdb hp_pos.le hq_pos.le (by linarith)
      (by linarith) (by ring) hcomb_b
  rw [horient_eq]
  by_cases hγ_gt : Real.pi < γ
  · have h := hcone i j k (θ i) α β hij.ne hjk.ne' hα_pos hβ_pos (by linarith)
      (hv_re i) (hv_im i) (by rw [hv_re j]; dsimp [α]; ring_nf)
      (by rw [hv_im j]; dsimp [α]; ring_nf) (by rw [hv_re k]; dsimp [α, β]; ring_nf)
      (by rw [hv_im k]; dsimp [α, β]; ring_nf)
    rw [show γ = 2 * Real.pi - (α + β) by linarith, Real.sin_two_pi_sub]; linarith
  · by_cases hα_gt : Real.pi < α
    · have hi2pi_re : (z i - c).re = ρ i * Real.cos (θ j + β + γ) := by
        rw [hv_re i, show θ j + β + γ = θ i + 2 * Real.pi by dsimp [β, γ]; ring,
          Real.cos_add_two_pi]
      have hi2pi_im : (z i - c).im = ρ i * Real.sin (θ j + β + γ) := by
        rw [hv_im i, show θ j + β + γ = θ i + 2 * Real.pi by dsimp [β, γ]; ring,
          Real.sin_add_two_pi]
      have h := hcone j k i (θ j) β γ hjk.ne (hij.trans hjk).ne hβ_pos hγ_pos (by linarith)
        (hv_re j) (hv_im j) (by rw [hv_re k]; dsimp [β]; ring_nf)
        (by rw [hv_im k]; dsimp [β]; ring_nf) hi2pi_re hi2pi_im
      rw [show α = 2 * Real.pi - (β + γ) by linarith, Real.sin_two_pi_sub]; linarith
    · by_cases hβ_gt : Real.pi < β
      · have hi2pi_re : (z i - c).re = ρ i * Real.cos (θ k + γ) := by
          rw [hv_re i, show θ k + γ = θ i + 2 * Real.pi by dsimp [γ]; ring, Real.cos_add_two_pi]
        have hi2pi_im : (z i - c).im = ρ i * Real.sin (θ k + γ) := by
          rw [hv_im i, show θ k + γ = θ i + 2 * Real.pi by dsimp [γ]; ring, Real.sin_add_two_pi]
        have hj2pi_re : (z j - c).re = ρ j * Real.cos (θ k + γ + α) := by
          rw [hv_re j, show θ k + γ + α = θ j + 2 * Real.pi by dsimp [γ, α]; ring,
            Real.cos_add_two_pi]
        have hj2pi_im : (z j - c).im = ρ j * Real.sin (θ k + γ + α) := by
          rw [hv_im j, show θ k + γ + α = θ j + 2 * Real.pi by dsimp [γ, α]; ring,
            Real.sin_add_two_pi]
        have h := hcone k i j (θ k) γ α (hij.trans hjk).ne' hij.ne' hγ_pos hα_pos (by linarith)
          (hv_re k) (hv_im k) hi2pi_re hi2pi_im hj2pi_re hj2pi_im
        rw [show β = 2 * Real.pi - (γ + α) by linarith, Real.sin_two_pi_sub]; linarith
      · push Not at hγ_gt hα_gt hβ_gt
        have hsin_α : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le hα_gt
        have hsin_β : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ_pos.le hβ_gt
        have hsin_γ : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi hγ_pos.le hγ_gt
        rcases eq_or_lt_of_le hα_gt with hα_pi | hα_lt
        · nlinarith [mul_pos (mul_pos (hρ_pos j) (hρ_pos k))
            (Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith)),
            mul_nonneg (mul_nonneg (hρ_pos i).le (hρ_pos j).le) hsin_α,
            mul_nonneg (mul_nonneg (hρ_pos k).le (hρ_pos i).le) hsin_γ]
        · nlinarith [mul_pos (mul_pos (hρ_pos i) (hρ_pos j))
            (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt),
            mul_nonneg (mul_nonneg (hρ_pos j).le (hρ_pos k).le) hsin_β,
            mul_nonneg (mul_nonneg (hρ_pos k).le (hρ_pos i).le) hsin_γ]

private lemma orient2d_vertex_sign {m : ℕ} {w : Fin m → ℂ} (hw : IsAnticlockwiseConvexPolygon w)
    {a b : Fin m} (hab : a ≤ b) (r : Fin m) :
    (a = b ∨ r = a ∨ r = b → orient2d (w a) (w b) (w r) = 0) ∧
    (a < r ∧ r < b → orient2d (w a) (w b) (w r) < 0) ∧
    (a < b ∧ (r < a ∨ b < r) → 0 < orient2d (w a) (w b) (w r)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact orient2d_self_left _ _
    · exact orient2d_self_outer _ _
    · exact orient2d_self_right _ _
  · rintro ⟨har, hrb⟩; rw [orient2d_swap]; linarith [orient2d_pos_of_lt hw har hrb]
  · rintro ⟨hab', hra | hbr⟩
    · rw [orient2d_cyc, orient2d_cyc]; exact orient2d_pos_of_lt hw hra hab'
    · exact orient2d_pos_of_lt hw hab' hbr

private lemma orient2d_le_zero_of_between {m : ℕ} {w : Fin m → ℂ}
    (hw : IsAnticlockwiseConvexPolygon w) {a b : Fin m} (r : Fin m) (har : a ≤ r) (hrb : r ≤ b) :
    orient2d (w a) (w b) (w r) ≤ 0 := by
  rcases eq_or_lt_of_le har with rfl | har'
  · rw [orient2d_self_outer]
  · rcases eq_or_lt_of_le hrb with rfl | hrb'
    · rw [orient2d_self_right]
    · exact ((orient2d_vertex_sign hw (har'.trans hrb').le r).2.1 ⟨har', hrb'⟩).le

private lemma orient2d_nonneg_of_outside {m : ℕ} {w : Fin m → ℂ}
    (hw : IsAnticlockwiseConvexPolygon w) {a b : Fin m} (r : Fin m) (hab : a ≤ b)
    (h : r ≤ a ∨ b ≤ r) : 0 ≤ orient2d (w a) (w b) (w r) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rw [orient2d_self_left]
  · rcases h with hra | hbr
    · rcases eq_or_lt_of_le hra with rfl | hra'
      · rw [orient2d_self_outer]
      · exact ((orient2d_vertex_sign hw hab r).2.2 ⟨hab', Or.inl hra'⟩).le
    · rcases eq_or_lt_of_le hbr with rfl | hbr'
      · rw [orient2d_self_right]
      · exact ((orient2d_vertex_sign hw hab r).2.2 ⟨hab', Or.inr hbr'⟩).le

private lemma plucker_affine {m : ℕ} {z : Fin m → ℂ} (hz : IsAnticlockwiseConvexPolygon z)
    (u : ℂ) (c₀ : ℝ) {i j k l : Fin m} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ∃ α₁ α₂ β₁ β₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < β₁ ∧ 0 < β₂ ∧
      α₁ * (inner ℝ u (z i) - c₀) + α₂ * (inner ℝ u (z k) - c₀) =
        β₁ * (inner ℝ u (z l) - c₀) + β₂ * (inner ℝ u (z j) - c₀) := by
  refine ⟨orient2d (z j) (z k) (z l), orient2d (z i) (z j) (z l),
    orient2d (z i) (z j) (z k), orient2d (z i) (z k) (z l),
    orient2d_pos_of_lt hz hjk hkl, orient2d_pos_of_lt hz hij (hjk.trans hkl),
    orient2d_pos_of_lt hz hij hjk, orient2d_pos_of_lt hz (hij.trans hjk) hkl, ?_⟩
  dsimp [orient2d, cross2d]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private def polyBdry {m : ℕ} (hm : 3 ≤ m) (w : Fin m → ℂ) (p : Fin (2 * m)) : ℂ :=
  (1 / 2 : ℝ) • w ⟨p.val / 2, by omega⟩ +
    (1 / 2 : ℝ) • w ⟨((p.val + 1) / 2) % m, Nat.mod_lt _ (by omega)⟩

private lemma orient2d_polyBdry {m : ℕ} (hm : 3 ≤ m) (w : Fin m → ℂ) (p q : Fin (2 * m))
    (x : ℂ) :
    4 * orient2d (polyBdry hm w p) (polyBdry hm w q) x =
      orient2d (w ⟨p.val / 2, by omega⟩) (w ⟨q.val / 2, by omega⟩) x +
      orient2d (w ⟨p.val / 2, by omega⟩)
        (w ⟨((q.val + 1) / 2) % m, Nat.mod_lt _ (by omega)⟩) x +
      orient2d (w ⟨((p.val + 1) / 2) % m, Nat.mod_lt _ (by omega)⟩)
        (w ⟨q.val / 2, by omega⟩) x +
      orient2d (w ⟨((p.val + 1) / 2) % m, Nat.mod_lt _ (by omega)⟩)
        (w ⟨((q.val + 1) / 2) % m, Nat.mod_lt _ (by omega)⟩) x := by
  dsimp [polyBdry, orient2d, cross2d]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma bdry_secant_line {m : ℕ} {w : Fin m → ℂ} (hw : IsAnticlockwiseConvexPolygon w)
    (p q : Fin (2 * m)) (hpq : p.val + 2 ≤ q.val)
    (hnot_wrap : ¬ (p.val = 0 ∧ q.val = 2 * m - 1)) :
    ∃ ℓ' : PlanarLine,
      (∀ r : Fin m, w r ∈ ℓ' ↔ 2 * r.val = p.val ∨ 2 * r.val = q.val) ∧
      (∀ r t : Fin m, 2 * r.val ≠ p.val → 2 * r.val ≠ q.val →
        2 * t.val ≠ p.val → 2 * t.val ≠ q.val →
        (ℓ'.SOppSide (w r) (w t) ↔
          (decide (p.val < 2 * r.val ∧ 2 * r.val < q.val) ≠
            decide (p.val < 2 * t.val ∧ 2 * t.val < q.val)))) := by
  have hm := hw.three_le
  have hp_lt := p.isLt; have hq_lt := q.isLt
  set p₁ := polyBdry hm w p
  set p₂ := polyBdry hm w q
  have hsign : ∀ r : Fin m,
      ((2 * r.val = p.val ∨ 2 * r.val = q.val) → orient2d p₁ p₂ (w r) = 0) ∧
      (p.val < 2 * r.val ∧ 2 * r.val < q.val → orient2d p₁ p₂ (w r) < 0) ∧
      ((2 * r.val < p.val ∨ q.val < 2 * r.val) → 0 < orient2d p₁ p₂ (w r)) := by
    intro r
    have hr_lt := r.isLt
    let pL : Fin m := ⟨p.val / 2, by omega⟩
    let pR : Fin m := ⟨((p.val + 1) / 2) % m, Nat.mod_lt _ (by omega)⟩
    let qL : Fin m := ⟨q.val / 2, by omega⟩
    let qR : Fin m := ⟨((q.val + 1) / 2) % m, Nat.mod_lt _ (by omega)⟩
    have h4 := orient2d_polyBdry hm w p q (w r)
    change 4 * orient2d p₁ p₂ (w r) = orient2d (w pL) (w qL) (w r) +
      orient2d (w pL) (w qR) (w r) + orient2d (w pR) (w qL) (w r) +
      orient2d (w pR) (w qR) (w r) at h4
    have hpR_val : pR.val = (p.val + 1) / 2 := Nat.mod_eq_of_lt (by omega)
    rcases eq_or_lt_of_le (show q.val ≤ 2 * m - 1 by omega) with hq_end | hq_mid
    · have hp_pos : 0 < p.val := by omega
      have hqL_val : qL.val = m - 1 := by dsimp [qL]; omega
      have hqR_val : qR.val = 0 := by
        dsimp [qR]; rw [show (q.val + 1) / 2 = m by omega, Nat.mod_self]
      have hpL_le_qL : pL ≤ qL := by simp [Fin.le_def, pL, hqL_val]; omega
      have hpR_le_qL : pR ≤ qL := by simp [Fin.le_def, hpR_val, hqL_val]; omega
      have hqR_le_pL : qR ≤ pL := by simp [Fin.le_def, hqR_val]
      have hqR_lt_pR : qR < pR := by simp [Fin.lt_def, hqR_val, hpR_val]; omega
      refine ⟨?_, ?_, ?_⟩
      · rintro (hp_eq | hq_eq)
        · have hpL_r : pL = r := Fin.ext (by dsimp [pL]; omega)
          have hpR_r : pR = r := Fin.ext (by rw [hpR_val]; omega)
          rw [hpL_r, hpR_r] at h4; simp only [orient2d_self_outer] at h4; linarith
        · omega
      · rintro ⟨hgt_p, hlt_q⟩
        have hpL_lt : pL < r := by simp [Fin.lt_def, pL]; omega
        have hpR_le : pR ≤ r := by simp [Fin.le_def, hpR_val]; omega
        have hr_le_qL : r ≤ qL := by simp [Fin.le_def, hqL_val]; omega
        have h1 := orient2d_le_zero_of_between hw r hpL_lt.le hr_le_qL
        have h2 : orient2d (w pL) (w qR) (w r) ≤ 0 := by
          rw [orient2d_swap12]
          linarith [orient2d_nonneg_of_outside hw r hqR_le_pL (Or.inr hpL_lt.le)]
        have h3 := orient2d_le_zero_of_between hw r hpR_le hr_le_qL
        have h4_le : orient2d (w pR) (w qR) (w r) ≤ 0 := by
          rw [orient2d_swap12]
          linarith [orient2d_nonneg_of_outside hw r hqR_lt_pR.le (Or.inr hpR_le)]
        rcases eq_or_lt_of_le hpR_le with heq | hpR_lt
        · rcases eq_or_lt_of_le hr_le_qL with hre | hr_lt_qL
          · have hqR_lt_pL : qR < pL := by
              simp [Fin.lt_def, hqR_val, pL]
              have := congrArg Fin.val (heq.trans hre); rw [hpR_val, hqL_val] at this; omega
            have hstrict : orient2d (w pL) (w qR) (w r) < 0 := by
              rw [orient2d_swap12]
              linarith [(orient2d_vertex_sign hw hqR_le_pL r).2.2 ⟨hqR_lt_pL, Or.inr hpL_lt⟩]
            linarith
          · linarith [(orient2d_vertex_sign hw hpL_le_qL r).2.1 ⟨hpL_lt, hr_lt_qL⟩]
        · have hstrict : orient2d (w pR) (w qR) (w r) < 0 := by
            rw [orient2d_swap12]
            linarith [(orient2d_vertex_sign hw hqR_lt_pR.le r).2.2 ⟨hqR_lt_pR, Or.inr hpR_lt⟩]
          linarith
      · rintro (hlt_p | hgt_q)
        · have hr_le_pL : r ≤ pL := by simp [Fin.le_def, pL]; omega
          have hr_lt_pR : r < pR := by simp [Fin.lt_def, hpR_val]; omega
          have hqR_le_r : qR ≤ r := by simp [Fin.le_def, hqR_val]
          have h1 := orient2d_nonneg_of_outside hw r hpL_le_qL (Or.inl hr_le_pL)
          have h2 : 0 ≤ orient2d (w pL) (w qR) (w r) := by
            rw [orient2d_swap12]; linarith [orient2d_le_zero_of_between hw r hqR_le_r hr_le_pL]
          have h3 := orient2d_nonneg_of_outside hw r hpR_le_qL (Or.inl hr_lt_pR.le)
          have h4_ge : 0 ≤ orient2d (w pR) (w qR) (w r) := by
            rw [orient2d_swap12]; linarith [orient2d_le_zero_of_between hw r hqR_le_r hr_lt_pR.le]
          rcases eq_or_lt_of_le hpR_le_qL with heq | hpR_lt_qL
          · have hp_odd : pR.val = m - 1 := by
              have := congrArg Fin.val heq; rw [hqL_val] at this; exact this
            have hpL_lt_qL : pL < qL := by
              dsimp [pL]; simp [Fin.lt_def, hqL_val]; rw [hpR_val] at hp_odd; omega
            rcases eq_or_lt_of_le hr_le_pL with hr_eq | hr_lt_pL
            · have hqR_lt_r : qR < r := by
                have hr_val : r.val = p.val / 2 := congrArg Fin.val hr_eq
                rw [Fin.lt_def, hqR_val, hr_val]; rw [hpR_val] at hp_odd; omega
              have hstrict : 0 < orient2d (w pR) (w qR) (w r) := by
                rw [orient2d_swap12]
                linarith [(orient2d_vertex_sign hw hqR_lt_pR.le r).2.1 ⟨hqR_lt_r, hr_lt_pR⟩]
              linarith
            · linarith [(orient2d_vertex_sign hw hpL_le_qL r).2.2 ⟨hpL_lt_qL, Or.inl hr_lt_pL⟩]
          · linarith [(orient2d_vertex_sign hw hpR_le_qL r).2.2 ⟨hpR_lt_qL, Or.inl hr_lt_pR⟩]
        · omega
    · have hqR_val : qR.val = (q.val + 1) / 2 := Nat.mod_eq_of_lt (by omega)
      have hpL_lt_qL : pL < qL := by simp [Fin.lt_def, pL, qL]; omega
      have hpL_lt_qR : pL < qR := by simp [Fin.lt_def, pL, hqR_val]; omega
      have hpR_le_qL : pR ≤ qL := by simp [Fin.le_def, hpR_val, qL]; omega
      have hpR_lt_qR : pR < qR := by simp [Fin.lt_def, hpR_val, hqR_val]; omega
      refine ⟨?_, ?_, ?_⟩
      · rintro (hp_eq | hq_eq)
        · have hpL_r : pL = r := Fin.ext (by dsimp [pL]; omega)
          have hpR_r : pR = r := Fin.ext (by rw [hpR_val]; omega)
          rw [hpL_r, hpR_r] at h4; simp only [orient2d_self_outer] at h4; linarith
        · have hqL_r : qL = r := Fin.ext (by dsimp [qL]; omega)
          have hqR_r : qR = r := Fin.ext (by rw [hqR_val]; omega)
          rw [hqL_r, hqR_r] at h4; simp only [orient2d_self_right] at h4; linarith
      · rintro ⟨hgt_p, hlt_q⟩
        have hpL_lt : pL < r := by simp [Fin.lt_def, pL]; omega
        have hpR_le : pR ≤ r := by simp [Fin.le_def, hpR_val]; omega
        have hqL_ge : r ≤ qL := by simp [Fin.le_def, qL]; omega
        have hqR_gt : r < qR := by simp [Fin.lt_def, hqR_val]; omega
        linarith [(orient2d_vertex_sign hw hpL_lt_qR.le r).2.1 ⟨hpL_lt, hqR_gt⟩,
          orient2d_le_zero_of_between hw r hpL_lt.le hqL_ge,
          orient2d_le_zero_of_between hw r hpR_le hqL_ge,
          orient2d_le_zero_of_between hw r hpR_le hqR_gt.le]
      · rintro (hlt_p | hgt_q)
        · have hr_le_pL : r ≤ pL := by simp [Fin.le_def, pL]; omega
          have hr_lt_pR : r < pR := by simp [Fin.lt_def, hpR_val]; omega
          linarith [(orient2d_vertex_sign hw hpR_lt_qR.le r).2.2 ⟨hpR_lt_qR, Or.inl hr_lt_pR⟩,
            orient2d_nonneg_of_outside hw r hpL_lt_qL.le (Or.inl hr_le_pL),
            orient2d_nonneg_of_outside hw r hpL_lt_qR.le (Or.inl hr_le_pL),
            orient2d_nonneg_of_outside hw r hpR_le_qL (Or.inl hr_lt_pR.le)]
        · have hqL_lt_r : qL < r := by simp [Fin.lt_def, qL]; omega
          have hqR_le_r : qR ≤ r := by simp [Fin.le_def, hqR_val]; omega
          linarith [(orient2d_vertex_sign hw hpL_lt_qL.le r).2.2 ⟨hpL_lt_qL, Or.inr hqL_lt_r⟩,
            orient2d_nonneg_of_outside hw r hpL_lt_qR.le (Or.inr hqR_le_r),
            orient2d_nonneg_of_outside hw r hpR_le_qL (Or.inr hqL_lt_r.le),
            orient2d_nonneg_of_outside hw r hpR_lt_qR.le (Or.inr hqR_le_r)]
  have hzero_iff : ∀ r : Fin m,
      orient2d p₁ p₂ (w r) = 0 ↔ 2 * r.val = p.val ∨ 2 * r.val = q.val := fun r ↦
    ⟨fun h0 ↦ by
      by_contra hne; push Not at hne
      rcases lt_or_gt_of_ne hne.1 with hlt_p | hgt_p
      · linarith [(hsign r).2.2 (Or.inl hlt_p)]
      · rcases lt_or_gt_of_ne hne.2 with hlt_q | hgt_q
        · linarith [(hsign r).2.1 ⟨hgt_p, hlt_q⟩]
        · linarith [(hsign r).2.2 (Or.inr hgt_q)], (hsign r).1⟩
  have hpq_ne : p₁ ≠ p₂ := fun h_eq ↦ by
    have hall : ∀ r : Fin m, 2 * r.val = p.val ∨ 2 * r.val = q.val := fun r ↦
      (hzero_iff r).mp (by rw [h_eq, orient2d_self_left])
    have h0 := hall ⟨0, by omega⟩; have h1 := hall ⟨1, by omega⟩; have h2 := hall ⟨2, by omega⟩
    simp at h0 h1 h2; omega
  obtain ⟨hmem, hopp⟩ := throughPair_mem_and_sOppSide hpq_ne
  refine ⟨PlanarLine.throughPair hpq_ne, fun r ↦ (hmem (w r)).trans (hzero_iff r), ?_⟩
  intro r t hrp hrq htp htq
  rw [hopp (w r) (w t)]
  have hr_sign : orient2d p₁ p₂ (w r) < 0 ↔ p.val < 2 * r.val ∧ 2 * r.val < q.val :=
    ⟨fun _ ↦ by by_contra hnot; linarith [(hsign r).2.2 (by omega)], (hsign r).2.1⟩
  have ht_sign : orient2d p₁ p₂ (w t) < 0 ↔ p.val < 2 * t.val ∧ 2 * t.val < q.val :=
    ⟨fun _ ↦ by by_contra hnot; linarith [(hsign t).2.2 (by omega)], (hsign t).2.1⟩
  have hr_ne : orient2d p₁ p₂ (w r) ≠ 0 := (hzero_iff r).not.mpr (by push Not; exact ⟨hrp, hrq⟩)
  have ht_ne : orient2d p₁ p₂ (w t) ≠ 0 := (hzero_iff t).not.mpr (by push Not; exact ⟨htp, htq⟩)
  by_cases hPr : p.val < 2 * r.val ∧ 2 * r.val < q.val <;>
    by_cases hPt : p.val < 2 * t.val ∧ 2 * t.val < q.val
  · simp [hPr, hPt, not_lt.mpr (mul_pos_of_neg_of_neg (hr_sign.mpr hPr) (ht_sign.mpr hPt)).le]
  · simp [hPr, hPt, mul_neg_of_neg_of_pos (hr_sign.mpr hPr)
      (lt_of_le_of_ne (not_lt.mp (ht_sign.not.mpr hPt)) ht_ne.symm)]
  · simp [hPr, hPt, mul_neg_of_pos_of_neg
      (lt_of_le_of_ne (not_lt.mp (hr_sign.not.mpr hPr)) hr_ne.symm) (ht_sign.mpr hPt)]
  · simp [hPr, hPt, not_lt.mpr (mul_pos
      (lt_of_le_of_ne (not_lt.mp (hr_sign.not.mpr hPr)) hr_ne.symm)
      (lt_of_le_of_ne (not_lt.mp (ht_sign.not.mpr hPt)) ht_ne.symm)).le]

private lemma supporting_vertex_line {m : ℕ} {w : Fin m → ℂ}
    (hw : IsAnticlockwiseConvexPolygon w) (k : Fin m) :
    ∃ ℓ' : PlanarLine,
      (∀ r : Fin m, w r ∈ ℓ' ↔ r = k) ∧ (∀ r t : Fin m, ¬ ℓ'.SOppSide (w r) (w t)) := by
  have hm := hw.three_le
  have hk_lt := k.isLt
  let a : Fin m :=
    ⟨if k.val = 0 then 1 else if k.val = m - 1 then 0 else k.val - 1, by split_ifs <;> omega⟩
  let b : Fin m :=
    ⟨if k.val = 0 then m - 1 else if k.val = m - 1 then m - 2 else k.val + 1,
      by split_ifs <;> omega⟩
  have hab : a < b := by rw [Fin.lt_def]; dsimp [a, b]; split_ifs <;> omega
  let p₂ : ℂ := w k + (w b - w a)
  have hpq : w k ≠ p₂ := fun h ↦ hw.injective.ne hab.ne' <| sub_eq_zero.mp <| by
    simpa [p₂] using h.symm
  obtain ⟨hmem, hopp⟩ := throughPair_mem_and_sOppSide hpq
  have horient : ∀ r : Fin m,
      orient2d (w k) p₂ (w r) = orient2d (w a) (w b) (w r) - orient2d (w a) (w b) (w k) := by
    intro r; dsimp [p₂, orient2d, cross2d]; ring
  have hsign : ∀ r : Fin m, r ≠ k →
      (if k.val = 0 ∨ k.val = m - 1 then orient2d (w k) p₂ (w r) < 0
       else 0 < orient2d (w k) p₂ (w r)) := by
    intro r hrk
    have hr_ne : r.val ≠ k.val := Fin.val_ne_of_ne hrk
    have hr_lt := r.isLt
    rw [horient r]
    by_cases hk_end : k.val = 0 ∨ k.val = m - 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_end h]
      rcases hk_end with hk0 | hkm
      · have ha : a.val = 1 := by dsimp [a]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]
        have hb : b.val = m - 1 := by dsimp [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]
        have hk_pos := (orient2d_vertex_sign hw hab.le k).2.2
          ⟨hab, Or.inl (Fin.lt_def.mpr (by omega))⟩
        have hr_le := orient2d_le_zero_of_between hw (a := a) (b := b) r
          (Fin.le_iff_val_le_val.mpr (by omega)) (Fin.le_iff_val_le_val.mpr (by omega))
        linarith
      · have hk0 : k.val ≠ 0 := by omega
        have ha : a.val = 0 := by dsimp [a]; split_ifs <;> omega
        have hb : b.val = m - 2 := by dsimp [b]; split_ifs <;> omega
        have hk_pos := (orient2d_vertex_sign hw hab.le k).2.2
          ⟨hab, Or.inr (Fin.lt_def.mpr (by omega))⟩
        have hr_le := orient2d_le_zero_of_between hw (a := a) (b := b) r
          (Fin.le_iff_val_le_val.mpr (by omega)) (Fin.le_iff_val_le_val.mpr (by omega))
        linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_end]
      push Not at hk_end
      have ha : a.val = k.val - 1 := by dsimp [a]; split_ifs <;> omega
      have hb : b.val = k.val + 1 := by dsimp [b]; split_ifs <;> omega
      have hk_neg := (orient2d_vertex_sign hw hab.le k).2.1
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
      have hr_ge := orient2d_nonneg_of_outside hw r hab.le
        (by rcases lt_or_gt_of_ne hr_ne with h | h
            · exact Or.inl (Fin.le_iff_val_le_val.mpr (by omega))
            · exact Or.inr (Fin.le_iff_val_le_val.mpr (by omega)))
      linarith
  refine ⟨PlanarLine.throughPair hpq, fun r ↦ ?_, fun r t h ↦ ?_⟩
  · rw [hmem (w r)]
    refine ⟨fun h0 ↦ by by_contra hrk; have hs := hsign r hrk; split_ifs at hs <;> linarith,
      fun hrk ↦ hrk ▸ orient2d_self_outer _ _⟩
  · rw [hopp (w r) (w t)] at h
    rcases eq_or_ne r k with rfl | hrk
    · rw [orient2d_self_outer, zero_mul] at h; exact lt_irrefl 0 h
    · rcases eq_or_ne t k with rfl | htk
      · rw [orient2d_self_outer, mul_zero] at h; exact lt_irrefl 0 h
      · have hsr := hsign r hrk; have hst := hsign t htk
        by_cases hk_end : k.val = 0 ∨ k.val = m - 1 <;>
          simp only [hk_end, ↓reduceIte] at hsr hst <;> nlinarith

private lemma sOppSide_notMem {ℓ : PlanarLine} {x y : ℂ} (h : ℓ.SOppSide x y) :
    x ∉ ℓ ∧ y ∉ ℓ := by
  obtain ⟨u, _, c, hmem, hopp⟩ := ℓ.exists_unit_normal
  have hneg := (hopp x y).mp h
  exact ⟨fun hx ↦ by rw [(hmem x).mp hx, sub_self, zero_mul] at hneg; exact lt_irrefl 0 hneg,
    fun hy ↦ by rw [(hmem y).mp hy, sub_self, mul_zero] at hneg; exact lt_irrefl 0 hneg⟩

private lemma cycle_transitions_bdry_secant {m : ℕ} (hm : 3 ≤ m) (z : Fin m → ℂ)
    (ℓ : PlanarLine) (p q : Fin (2 * m)) (hpq : p.val + 2 ≤ q.val)
    (hmem : ∀ r : Fin m, z r ∈ ℓ ↔ 2 * r.val = p.val ∨ 2 * r.val = q.val)
    (hopp : ∀ r t : Fin m, 2 * r.val ≠ p.val → 2 * r.val ≠ q.val →
      2 * t.val ≠ p.val → 2 * t.val ≠ q.val →
      (ℓ.SOppSide (z r) (z t) ↔
        (decide (p.val < 2 * r.val ∧ 2 * r.val < q.val) ≠
          decide (p.val < 2 * t.val ∧ 2 * t.val < q.val)))) :
    by
      classical
      exact (Finset.univ.filter fun r : Fin m ↦
        ℓ.SOppSide (z r) (z ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∨
        (z r ∉ ℓ ∧ z ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∈ ℓ)).card ≤ 2 := by
  classical
  let idx : Fin (2 * m) → Fin m := fun u ↦ ⟨((u.val + 2 * m - 1) / 2) % m, Nat.mod_lt _ (by omega)⟩
  have hsub : (Finset.univ.filter fun r : Fin m ↦
      ℓ.SOppSide (z r) (z ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∨
      (z r ∉ ℓ ∧ z ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∈ ℓ)) ⊆ {idx p, idx q} := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hr ⊢
    let r' : Fin m := ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hr_lt := r.isLt; have hp_lt := p.isLt; have hq_lt := q.isLt
    have hmod_add : ∀ k : ℕ, k < m → (k + m) % m = k := fun k hk ↦ by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    rcases eq_or_lt_of_le (show r.val ≤ m - 1 by omega) with hrm | hrm
    · have hr'_val : r'.val = 0 := by
        dsimp [r']; rw [show r.val + 1 = m by omega, Nat.mod_self]
      rcases hr with hop | ⟨hnr, hmr'⟩
      · obtain ⟨hnr, hnr'⟩ := sOppSide_notMem hop
        have hrp : 2 * r.val ≠ p.val := fun h ↦ hnr ((hmem r).mpr (Or.inl h))
        have hrq : 2 * r.val ≠ q.val := fun h ↦ hnr ((hmem r).mpr (Or.inr h))
        have hr'p : 2 * r'.val ≠ p.val := fun h ↦ hnr' ((hmem r').mpr (Or.inl h))
        have hr'q : 2 * r'.val ≠ q.val := fun h ↦ hnr' ((hmem r').mpr (Or.inr h))
        have hd := (hopp r r' hrp hrq hr'p hr'q).mp hop
        rw [hr'_val] at hd
        have hfalse : ¬ (p.val < 2 * 0 ∧ 2 * 0 < q.val) := by omega
        simp only [hfalse, decide_false, ne_eq, decide_eq_false_iff_not, not_not] at hd
        have hq_eq : q.val = 2 * m - 1 := by omega
        exact Or.inr (Fin.ext (by
          dsimp [idx]; rw [hq_eq, show (2 * m - 1 + 2 * m - 1) / 2 = m - 1 + m by omega,
            hmod_add (m - 1) (by omega), hrm]))
      · have hp0 : p.val = 0 := by have := (hmem r').mp hmr'; rw [hr'_val] at this; omega
        exact Or.inl (Fin.ext (by
          dsimp [idx]; rw [hp0, show (0 + 2 * m - 1) / 2 = m - 1 by omega,
            Nat.mod_eq_of_lt (by omega), hrm]))
    · have hr'_val : r'.val = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      rcases hr with hop | ⟨hnr, hmr'⟩
      · obtain ⟨hnr, hnr'⟩ := sOppSide_notMem hop
        have hrp : 2 * r.val ≠ p.val := fun h ↦ hnr ((hmem r).mpr (Or.inl h))
        have hrq : 2 * r.val ≠ q.val := fun h ↦ hnr ((hmem r).mpr (Or.inr h))
        have hr'p : 2 * r'.val ≠ p.val := fun h ↦ hnr' ((hmem r').mpr (Or.inl h))
        have hr'q : 2 * r'.val ≠ q.val := fun h ↦ hnr' ((hmem r').mpr (Or.inr h))
        have hd := (hopp r r' hrp hrq hr'p hr'q).mp hop
        rw [hr'_val] at hd hr'p hr'q
        have hpq_odd : p.val = 2 * r.val + 1 ∨ q.val = 2 * r.val + 1 := by
          by_contra hnot
          have hiff : (p.val < 2 * r.val ∧ 2 * r.val < q.val) ↔
              (p.val < 2 * (r.val + 1) ∧ 2 * (r.val + 1) < q.val) := by omega
          exact hd (decide_eq_decide.mpr hiff)
        rcases hpq_odd with hp1 | hq1
        · exact Or.inl (Fin.ext (by
            dsimp [idx]; rw [hp1, show (2 * r.val + 1 + 2 * m - 1) / 2 = r.val + m by omega,
              hmod_add r.val hr_lt]))
        · exact Or.inr (Fin.ext (by
            dsimp [idx]; rw [hq1, show (2 * r.val + 1 + 2 * m - 1) / 2 = r.val + m by omega,
              hmod_add r.val hr_lt]))
      · rcases (hmem r').mp hmr' with hp2 | hq2
        · rw [hr'_val] at hp2
          exact Or.inl (Fin.ext (by
            dsimp [idx]; rw [← hp2, show (2 * (r.val + 1) + 2 * m - 1) / 2 = r.val + m by omega,
              hmod_add r.val hr_lt]))
        · rw [hr'_val] at hq2
          exact Or.inr (Fin.ext (by
            dsimp [idx]; rw [← hq2, show (2 * (r.val + 1) + 2 * m - 1) / 2 = r.val + m by omega,
              hmod_add r.val hr_lt]))
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma exists_matching_line_and_cycle_bound {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w) (ℓ : PlanarLine) :
    (∃ ℓ' : PlanarLine,
      (∀ r : Fin m, z r ∈ ℓ ↔ w r ∈ ℓ') ∧
      (∀ r t : Fin m, ℓ.SOppSide (z r) (z t) ↔ ℓ'.SOppSide (w r) (w t))) ∧
    by
      classical
      exact (Finset.univ.filter fun r : Fin m ↦
        ℓ.SOppSide (z r) (z ⟨(r.val + 1) % m, Nat.mod_lt _ (by have := hz.three_le; omega)⟩) ∨
        (z r ∉ ℓ ∧ z ⟨(r.val + 1) % m, Nat.mod_lt _ (by have := hz.three_le; omega)⟩ ∈ ℓ)).card ≤
          2 := by
  classical
  have hm := hz.three_le
  obtain ⟨u, hu, c₀, hmem, hopp⟩ := ℓ.exists_unit_normal
  let s : Fin m → ℝ := fun r ↦ inner ℝ u (z r) - c₀
  have hs_mem : ∀ r : Fin m, z r ∈ ℓ ↔ s r = 0 := fun r ↦ (hmem (z r)).trans sub_eq_zero.symm
  have hs_opp : ∀ r t : Fin m, ℓ.SOppSide (z r) (z t) ↔ s r * s t < 0 := fun r t ↦ hopp (z r) (z t)
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq u; rw [hu, one_pow, Complex.normSq_apply] at hns; linarith
  have hinner_diff : ∀ a b : Fin m, s b - s a =
      u.re * ((z b).re - (z a).re) + u.im * ((z b).im - (z a).im) := fun a b ↦ by
    dsimp [s]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hno3 : ∀ {i j k : Fin m}, i < j → j < k → ¬ (s i = 0 ∧ s j = 0 ∧ s k = 0) := by
    rintro i j k hij hjk ⟨hi, hj, hk⟩
    have hpos := orient2d_pos_of_lt hz hij hjk
    have hji : u.re * ((z j).re - (z i).re) + u.im * ((z j).im - (z i).im) = 0 := by
      rw [← hinner_diff i j, hi, hj, sub_zero]
    have hki : u.re * ((z k).re - (z i).re) + u.im * ((z k).im - (z i).im) = 0 := by
      rw [← hinner_diff i k, hi, hk, sub_zero]
    have h0 : (u.re ^ 2 + u.im ^ 2) * orient2d (z i) (z j) (z k) = 0 := by
      dsimp [orient2d, cross2d]
      linear_combination
        (u.re * ((z k).im - (z i).im) - u.im * ((z k).re - (z i).re)) * hji -
        (u.re * ((z j).im - (z i).im) - u.im * ((z j).re - (z i).re)) * hki
    rw [hu_sq, one_mul] at h0; linarith
  have hno_alt : ∀ (ε : ℝ) {i j k l : Fin m}, ε ≠ 0 → i < j → j < k → k < l →
      ¬ (0 ≤ ε * s i ∧ ε * s j ≤ 0 ∧ 0 ≤ ε * s k ∧ ε * s l ≤ 0) := by
    rintro ε i j k l hε hij hjk hkl ⟨hi, hj, hk, hl⟩
    obtain ⟨α₁, α₂, β₁, β₂, hα₁, hα₂, hβ₁, hβ₂, hpl⟩ := plucker_affine hz u c₀ hij hjk hkl
    change α₁ * s i + α₂ * s k = β₁ * s l + β₂ * s j at hpl
    have hpl_ε : α₁ * (ε * s i) + α₂ * (ε * s k) = β₁ * (ε * s l) + β₂ * (ε * s j) := by
      linear_combination ε * hpl
    have hsi : ε * s i = 0 := by nlinarith
    have hsj : ε * s j = 0 := by nlinarith
    have hsk : ε * s k = 0 := by nlinarith
    exact hno3 hij hjk ⟨(mul_eq_zero.mp hsi).resolve_left hε,
      (mul_eq_zero.mp hsj).resolve_left hε, (mul_eq_zero.mp hsk).resolve_left hε⟩
  have hmatch_secant : ∀ (p q : Fin (2 * m)), p.val + 2 ≤ q.val →
      ¬ (p.val = 0 ∧ q.val = 2 * m - 1) →
      (∀ r : Fin m, s r = 0 ↔ 2 * r.val = p.val ∨ 2 * r.val = q.val) →
      (∃ ε : ℝ, ε ≠ 0 ∧ ∀ r : Fin m, s r ≠ 0 →
        (p.val < 2 * r.val ∧ 2 * r.val < q.val ↔ ε * s r < 0)) →
      (∃ ℓ' : PlanarLine,
        (∀ r : Fin m, z r ∈ ℓ ↔ w r ∈ ℓ') ∧
        (∀ r t : Fin m, ℓ.SOppSide (z r) (z t) ↔ ℓ'.SOppSide (w r) (w t))) ∧
      (Finset.univ.filter fun r : Fin m ↦
        ℓ.SOppSide (z r) (z ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∨
        (z r ∉ ℓ ∧ z ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∈ ℓ)).card ≤ 2 := by
    rintro p q hpq hnw hz0 ⟨ε, hε, hε_iff⟩
    have hz_mem : ∀ r : Fin m, z r ∈ ℓ ↔ 2 * r.val = p.val ∨ 2 * r.val = q.val := fun r ↦
      (hs_mem r).trans (hz0 r)
    have hz_opp : ∀ r t : Fin m, 2 * r.val ≠ p.val → 2 * r.val ≠ q.val →
        2 * t.val ≠ p.val → 2 * t.val ≠ q.val →
        (ℓ.SOppSide (z r) (z t) ↔
          (decide (p.val < 2 * r.val ∧ 2 * r.val < q.val) ≠
            decide (p.val < 2 * t.val ∧ 2 * t.val < q.val))) := by
      intro r t hrp hrq htp htq
      have hsr : s r ≠ 0 := (hz0 r).not.mpr (by push Not; exact ⟨hrp, hrq⟩)
      have hst : s t ≠ 0 := (hz0 t).not.mpr (by push Not; exact ⟨htp, htq⟩)
      have hεr : ε * s r ≠ 0 := mul_ne_zero hε hsr
      have hεt : ε * s t ≠ 0 := mul_ne_zero hε hst
      have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
      rw [hopp (z r) (z t), show (s r * s t < 0) ↔ (ε * s r) * (ε * s t) < 0 from
        ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩]
      by_cases hPr : p.val < 2 * r.val ∧ 2 * r.val < q.val <;>
        by_cases hPt : p.val < 2 * t.val ∧ 2 * t.val < q.val
      · simp [hPr, hPt, not_lt.mpr (mul_pos_of_neg_of_neg
          ((hε_iff r hsr).mp hPr) ((hε_iff t hst).mp hPt)).le]
      · simp [hPr, hPt, mul_neg_of_neg_of_pos ((hε_iff r hsr).mp hPr)
          (lt_of_le_of_ne (not_lt.mp ((hε_iff t hst).not.mp hPt)) hεt.symm)]
      · simp [hPr, hPt, mul_neg_of_pos_of_neg
          (lt_of_le_of_ne (not_lt.mp ((hε_iff r hsr).not.mp hPr)) hεr.symm)
          ((hε_iff t hst).mp hPt)]
      · simp [hPr, hPt, not_lt.mpr (mul_pos
          (lt_of_le_of_ne (not_lt.mp ((hε_iff r hsr).not.mp hPr)) hεr.symm)
          (lt_of_le_of_ne (not_lt.mp ((hε_iff t hst).not.mp hPt)) hεt.symm)).le]
    obtain ⟨ℓ', hw_mem, hw_opp⟩ := bdry_secant_line hw p q hpq hnw
    refine ⟨⟨ℓ', fun r ↦ (hz_mem r).trans (hw_mem r).symm, fun r t ↦ ?_⟩,
      cycle_transitions_bdry_secant hm z ℓ p q hpq hz_mem hz_opp⟩
    by_cases hr_on : 2 * r.val = p.val ∨ 2 * r.val = q.val
    · exact iff_of_false (fun h ↦ (sOppSide_notMem h).1 ((hz_mem r).mpr hr_on))
        (fun h ↦ (sOppSide_notMem h).1 ((hw_mem r).mpr hr_on))
    · by_cases ht_on : 2 * t.val = p.val ∨ 2 * t.val = q.val
      · exact iff_of_false (fun h ↦ (sOppSide_notMem h).2 ((hz_mem t).mpr ht_on))
          (fun h ↦ (sOppSide_notMem h).2 ((hw_mem t).mpr ht_on))
      · push Not at hr_on ht_on
        exact (hz_opp r t hr_on.1 hr_on.2 ht_on.1 ht_on.2).trans
          (hw_opp r t hr_on.1 hr_on.2 ht_on.1 ht_on.2).symm
  let Z : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ s r = 0
  have hZ_le : Z.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
    let i := Z.min' hZ_ne
    let k := Z.max' hZ_ne
    have hiZ : i ∈ Z := Z.min'_mem hZ_ne
    have hkZ : k ∈ Z := Z.max'_mem hZ_ne
    have hik : i ≠ k := fun heq ↦ by
      have hsub : Z ⊆ {i} := fun x hx ↦ Finset.mem_singleton.mpr
        (le_antisymm (heq ▸ Z.le_max' x hx) (Z.min'_le x hx))
      have := Finset.card_le_card hsub; simp at this; omega
    have herase_card : ((Z.erase i).erase k).card = Z.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hik.symm, hkZ⟩),
        Finset.card_erase_of_mem hiZ]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < ((Z.erase i).erase k).card)
    have hj_ne_k : j ≠ k := (Finset.mem_erase.mp hj).1
    have hj_ne_i : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjZ : j ∈ Z := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
    exact hno3 (lt_of_le_of_ne (Z.min'_le j hjZ) hj_ne_i.symm)
      (lt_of_le_of_ne (Z.le_max' j hjZ) hj_ne_k)
      ⟨(Finset.mem_filter.mp hiZ).2, (Finset.mem_filter.mp hjZ).2, (Finset.mem_filter.mp hkZ).2⟩
  interval_cases hZ_card : Z.card
  · have hs_nz : ∀ r : Fin m, s r ≠ 0 := fun r h0 ↦ by
      have : r ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ r, h0⟩
      rw [Finset.card_eq_zero.mp hZ_card] at this; exact Finset.notMem_empty r this
    by_cases hex_opp : ∃ r₀ t₀ : Fin m, s r₀ * s t₀ < 0
    · obtain ⟨r₀, t₀, hrt₀⟩ := hex_opp
      let i₀ : Fin m := ⟨0, by omega⟩
      let ε : ℝ := if 0 < s i₀ then 1 else -1
      have hε : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
      have hε0 : 0 < ε * s i₀ := by
        dsimp [ε]; split_ifs with h0
        · linarith
        · have hne := hs_nz i₀; have hlt : s i₀ < 0 := lt_of_le_of_ne (not_lt.mp h0) hne; linarith
      let N : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ ε * s r < 0
      have hN_ne : N.Nonempty := by
        by_contra hN_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hN_emp
        have hall : ∀ r : Fin m, 0 < ε * s r := fun r ↦ lt_of_le_of_ne (not_lt.mp fun hn ↦ by
          have : r ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hn⟩
          rw [hN_emp] at this; exact Finset.notMem_empty r this) (mul_ne_zero hε (hs_nz r)).symm
        have hp := mul_pos (hall r₀) (hall t₀)
        have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
        nlinarith
      let a := N.min' hN_ne
      let b := N.max' hN_ne
      have ha_mem : a ∈ N := N.min'_mem hN_ne
      have hb_mem : b ∈ N := N.max'_mem hN_ne
      have ha_pos : 1 ≤ a.val := by
        by_contra ha0; have ha_eq : a = i₀ := Fin.ext (by dsimp [i₀]; omega)
        linarith [(Finset.mem_filter.mp (ha_eq ▸ ha_mem)).2]
      have hab : a ≤ b := N.min'_le b hb_mem
      have ha_lt := a.isLt; have hb_lt := b.isLt
      refine hmatch_secant ⟨2 * a.val - 1, by omega⟩ ⟨2 * b.val + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
        (fun r ↦ ⟨fun h0 ↦ absurd h0 (hs_nz r), fun h ↦ by dsimp at h; omega⟩)
        ⟨ε, hε, fun r _ ↦ ?_⟩
      dsimp
      refine ⟨fun ⟨hgt, hlt⟩ ↦ ?_, fun hneg ↦ ?_⟩
      · have har : a ≤ r := Fin.le_iff_val_le_val.mpr (by omega)
        have hrb : r ≤ b := Fin.le_iff_val_le_val.mpr (by omega)
        rcases eq_or_lt_of_le har with rfl | har'
        · exact (Finset.mem_filter.mp ha_mem).2
        · rcases eq_or_lt_of_le hrb with rfl | hrb'
          · exact (Finset.mem_filter.mp hb_mem).2
          · by_contra hge
            have hr_pos : 0 < ε * s r :=
              lt_of_le_of_ne (not_lt.mp hge) (mul_ne_zero hε (hs_nz r)).symm
            exact hno_alt ε hε (Fin.lt_def.mpr (by dsimp [i₀]; omega)) har' hrb'
              ⟨hε0.le, (Finset.mem_filter.mp ha_mem).2.le, hr_pos.le,
                (Finset.mem_filter.mp hb_mem).2.le⟩
      · have hrN : r ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hneg⟩
        have har : a.val ≤ r.val := N.min'_le r hrN
        have hrb : r.val ≤ b.val := N.le_max' r hrN
        omega
    · push Not at hex_opp
      let img := Finset.univ.image fun r : Fin m ↦ (w r).im
      let y₀ : ℝ := img.max' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩ |>.image _) + 1
      have hw_lt : ∀ r : Fin m, (w r).im < y₀ := fun r ↦
        lt_add_of_le_of_pos (img.le_max' _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
          zero_lt_one
      let p₀ : ℂ := (y₀ : ℂ) * Complex.I
      let q₀ : ℂ := 1 + (y₀ : ℂ) * Complex.I
      have hpq₀ : p₀ ≠ q₀ := fun h ↦ by
        have := congrArg Complex.re h; simp [p₀, q₀] at this
      have hor₀ : ∀ x : ℂ, orient2d p₀ q₀ x = x.im - y₀ := fun x ↦ by
        dsimp [orient2d, cross2d, p₀, q₀]; simp
      obtain ⟨hmem₀, hopp₀⟩ := throughPair_mem_and_sOppSide hpq₀
      refine ⟨⟨PlanarLine.throughPair hpq₀,
        fun r ↦ iff_of_false (fun h ↦ hs_nz r ((hs_mem r).mp h))
          (fun h ↦ (hw_lt r).ne (by rw [hmem₀, hor₀, sub_eq_zero] at h; exact h)),
        fun r t ↦ iff_of_false (fun h ↦ not_lt_of_ge (hex_opp r t) ((hopp (z r) (z t)).mp h))
          (fun h ↦ by
            rw [hopp₀, hor₀, hor₀] at h
            exact not_lt_of_ge (mul_pos_of_neg_of_neg (sub_neg.mpr (hw_lt r))
              (sub_neg.mpr (hw_lt t))).le h)⟩, ?_⟩
      have hemp : (Finset.univ.filter fun r : Fin m ↦
          ℓ.SOppSide (z r) (z ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∨
          (z r ∉ ℓ ∧ z ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∈ ℓ)) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro (hop | ⟨_, hmr'⟩)
        · exact not_lt_of_ge (hex_opp r _) ((hopp _ _).mp hop)
        · exact hs_nz _ ((hs_mem _).mp hmr')
      rw [hemp]; simp
  · obtain ⟨k, hkZ⟩ := Finset.card_eq_one.mp hZ_card
    have hs_zero_iff : ∀ r : Fin m, s r = 0 ↔ r = k := fun r ↦ by
      have : r ∈ Z ↔ r = k := by rw [hkZ, Finset.mem_singleton]
      simpa [Z] using this
    have hk_lt := k.isLt
    by_cases hex_opp : ∃ r₀ t₀ : Fin m, s r₀ * s t₀ < 0
    · obtain ⟨r₀, t₀, hrt₀⟩ := hex_opp
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
      · let i₁ : Fin m := ⟨1, by omega⟩
        have hi₁_ne : s i₁ ≠ 0 := (hs_zero_iff i₁).not.mpr fun h ↦ by
          have := congrArg Fin.val h; simp [i₁, hk0] at this
        let ε : ℝ := if s i₁ < 0 then 1 else -1
        have hε : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
        have hε1 : ε * s i₁ < 0 := by
          dsimp [ε]; split_ifs with h
          · linarith
          · have hgt : 0 < s i₁ := lt_of_le_of_ne (not_lt.mp h) hi₁_ne.symm; linarith
        let Pset : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ 0 < ε * s r
        have hP_ne : Pset.Nonempty := by
          by_contra hP_emp
          rw [Finset.not_nonempty_iff_eq_empty] at hP_emp
          have hall : ∀ r : Fin m, ε * s r ≤ 0 := fun r ↦ not_lt.mp fun hp ↦ by
            have : r ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hp⟩
            rw [hP_emp] at this; exact Finset.notMem_empty r this
          have hnn := mul_nonneg_of_nonpos_of_nonpos (hall r₀) (hall t₀)
          have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
          nlinarith
        let a := Pset.min' hP_ne
        have ha_mem : a ∈ Pset := Pset.min'_mem hP_ne
        have ha_ge2 : 2 ≤ a.val := by
          by_contra hlt2
          have ha01 : a = k ∨ a = i₁ := by
            rcases Nat.eq_zero_or_pos a.val with ha0 | hap
            · exact Or.inl (Fin.ext (ha0.trans hk0.symm))
            · exact Or.inr (Fin.ext (by dsimp [i₁]; omega))
          rcases ha01 with ha_eq | ha_eq
          · have hsk : s k = 0 := (hs_zero_iff k).mpr rfl
            have ha_pos := (Finset.mem_filter.mp ha_mem).2
            rw [ha_eq, hsk, mul_zero] at ha_pos; linarith
          · have ha_pos := (Finset.mem_filter.mp ha_mem).2
            rw [ha_eq] at ha_pos; linarith
        have ha_lt := a.isLt
        refine hmatch_secant ⟨0, by omega⟩ ⟨2 * a.val - 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
          (fun r ↦ (hs_zero_iff r).trans ⟨fun hrk ↦ Or.inl (by dsimp; rw [hrk, hk0]),
            fun h ↦ Fin.ext (by dsimp at h; omega)⟩)
          ⟨ε, hε, fun r hsr ↦ ?_⟩
        have hr_ne_k : r ≠ k := (hs_zero_iff r).not.mp hsr
        have hr_pos : 0 < r.val := by
          have := Fin.val_ne_of_ne hr_ne_k; omega
        dsimp
        refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hneg ↦ ⟨by omega, ?_⟩⟩
        · have hr_notP : r ∉ Pset := fun hrP ↦ by have : a.val ≤ r.val := Pset.min'_le r hrP; omega
          have hle : ε * s r ≤ 0 := not_lt.mp fun hp ↦
            hr_notP (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hp⟩)
          exact lt_of_le_of_ne hle (mul_ne_zero hε hsr)
        · by_contra hge
          have hne : r ≠ a := fun h ↦ by subst h; linarith [(Finset.mem_filter.mp ha_mem).2]
          have hne_val := Fin.val_ne_of_ne hne
          have ha_le_r : a.val < r.val := by omega
          have hk_eq0 : k = ⟨0, by omega⟩ := Fin.ext hk0
          have hk_lt_i1 : k < i₁ := Fin.lt_def.mpr (by dsimp [i₁]; omega)
          have hi1_lt_a : i₁ < a := Fin.lt_def.mpr (by dsimp [i₁]; omega)
          have ha_lt_r : a < r := Fin.lt_def.mpr ha_le_r
          have hsk : s k = 0 := (hs_zero_iff k).mpr rfl
          exact hno_alt ε hε hk_lt_i1 hi1_lt_a ha_lt_r
            ⟨by rw [hsk, mul_zero], hε1.le, (Finset.mem_filter.mp ha_mem).2.le, hneg.le⟩
      · let i₀ : Fin m := ⟨0, by omega⟩
        have hi₀_ne : s i₀ ≠ 0 := (hs_zero_iff i₀).not.mpr fun h ↦ by
          have := congrArg Fin.val h; simp [i₀] at this; omega
        let ε : ℝ := if 0 < s i₀ then 1 else -1
        have hε : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
        have hε0 : 0 < ε * s i₀ := by
          dsimp [ε]; split_ifs with h
          · linarith
          · have hlt : s i₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hi₀_ne; linarith
        let N : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ ε * s r < 0
        have hN_ne : N.Nonempty := by
          by_contra hN_emp
          rw [Finset.not_nonempty_iff_eq_empty] at hN_emp
          have hall : ∀ r : Fin m, 0 ≤ ε * s r := fun r ↦ not_lt.mp fun hn ↦ by
            have : r ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hn⟩
            rw [hN_emp] at this; exact Finset.notMem_empty r this
          have hnn := mul_nonneg (hall r₀) (hall t₀)
          have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
          nlinarith
        let a := N.min' hN_ne
        let b := N.max' hN_ne
        have ha_mem : a ∈ N := N.min'_mem hN_ne
        have hb_mem : b ∈ N := N.max'_mem hN_ne
        have hsk : s k = 0 := (hs_zero_iff k).mpr rfl
        have hk_notN : k ∉ N := fun hkN ↦ by
          have := (Finset.mem_filter.mp hkN).2; rw [hsk, mul_zero] at this; linarith
        have ha_pos : 1 ≤ a.val := by
          by_contra ha0; have ha_eq : a = i₀ := Fin.ext (by dsimp [i₀]; omega)
          linarith [(Finset.mem_filter.mp (ha_eq ▸ ha_mem)).2]
        have hnot_straddle : ¬ (a < k ∧ k < b) := fun ⟨hak, hkb⟩ ↦
          hno_alt ε hε (Fin.lt_def.mpr (by dsimp [i₀]; omega)) hak hkb
            ⟨hε0.le, (Finset.mem_filter.mp ha_mem).2.le, by rw [hsk, mul_zero],
              (Finset.mem_filter.mp hb_mem).2.le⟩
        have ha_lt := a.isLt; have hb_lt := b.isLt
        rcases lt_or_gt_of_ne (show b ≠ k from fun h ↦ hk_notN (h ▸ hb_mem)) with hbk | hkb
        · refine hmatch_secant ⟨2 * a.val - 1, by omega⟩ ⟨2 * k.val, by omega⟩
            (by have : a.val ≤ b.val := N.min'_le b hb_mem; have : b.val < k.val := hbk
                dsimp; omega)
            (by dsimp; omega)
            (fun r ↦ (hs_zero_iff r).trans ⟨fun hrk ↦ Or.inr (by rw [hrk]),
              fun h ↦ Fin.ext (by dsimp at h; omega)⟩)
            ⟨ε, hε, fun r hsr ↦ ?_⟩
          dsimp
          refine ⟨fun ⟨hgt, hlt⟩ ↦ ?_, fun hneg ↦ ?_⟩
          · have har : a ≤ r := Fin.le_iff_val_le_val.mpr (by omega)
            have hrk : r < k := Fin.lt_def.mpr (by omega)
            rcases eq_or_lt_of_le har with rfl | har'
            · exact (Finset.mem_filter.mp ha_mem).2
            · by_contra hge
              have hr_pos : 0 < ε * s r :=
                lt_of_le_of_ne (not_lt.mp hge) (mul_ne_zero hε hsr).symm
              exact hno_alt ε hε (Fin.lt_def.mpr (by dsimp [i₀]; omega)) har' hrk
                ⟨hε0.le, (Finset.mem_filter.mp ha_mem).2.le, hr_pos.le, by rw [hsk, mul_zero]⟩
          · have hrN : r ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hneg⟩
            have har : a.val ≤ r.val := N.min'_le r hrN
            have hrb : r.val ≤ b.val := N.le_max' r hrN
            have : b.val < k.val := hbk
            omega
        · have hk_ne_a : k ≠ a := (fun h ↦ hk_notN (h ▸ ha_mem))
          have hka : k < a := lt_of_le_of_ne (not_lt.mp fun hak ↦ hnot_straddle ⟨hak, hkb⟩)
            hk_ne_a
          refine hmatch_secant ⟨2 * k.val, by omega⟩ ⟨2 * b.val + 1, by omega⟩
            (by have : k.val < b.val := hkb; dsimp; omega)
            (by dsimp; omega)
            (fun r ↦ (hs_zero_iff r).trans ⟨fun hrk ↦ Or.inl (by rw [hrk]),
              fun h ↦ Fin.ext (by dsimp at h; omega)⟩)
            ⟨ε, hε, fun r hsr ↦ ?_⟩
          dsimp
          refine ⟨fun ⟨hgt, hlt⟩ ↦ ?_, fun hneg ↦ ?_⟩
          · have hkr : k < r := Fin.lt_def.mpr (by omega)
            have hrb : r ≤ b := Fin.le_iff_val_le_val.mpr (by omega)
            rcases eq_or_lt_of_le hrb with rfl | hrb'
            · exact (Finset.mem_filter.mp hb_mem).2
            · by_contra hge
              have hr_pos : 0 < ε * s r :=
                lt_of_le_of_ne (not_lt.mp hge) (mul_ne_zero hε hsr).symm
              exact hno_alt ε hε (Fin.lt_def.mpr hk_pos) hkr hrb'
                ⟨hε0.le, by rw [hsk, mul_zero], hr_pos.le, (Finset.mem_filter.mp hb_mem).2.le⟩
          · have hrN : r ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hneg⟩
            have har : a.val ≤ r.val := N.min'_le r hrN
            have hrb : r.val ≤ b.val := N.le_max' r hrN
            have : k.val < a.val := hka
            omega
    · push Not at hex_opp
      obtain ⟨ℓ', hw_mem, hw_no_opp⟩ := supporting_vertex_line hw k
      refine ⟨⟨ℓ', fun r ↦ (hs_mem r).trans ((hs_zero_iff r).trans (hw_mem r).symm),
        fun r t ↦ iff_of_false (fun h ↦ not_lt_of_ge (hex_opp r t) ((hopp _ _).mp h))
          (hw_no_opp r t)⟩, ?_⟩
      let prv : Fin m := ⟨(k.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hsub : (Finset.univ.filter fun r : Fin m ↦
          ℓ.SOppSide (z r) (z ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∨
          (z r ∉ ℓ ∧ z ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∈ ℓ)) ⊆ {prv} := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hr ⊢
        rcases hr with hop | ⟨_, hmr'⟩
        · exact absurd ((hopp _ _).mp hop) (not_lt_of_ge (hex_opp r _))
        · have hr'k : (⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k :=
            (hs_zero_iff _).mp ((hs_mem _).mp hmr')
          have hk_val : (r.val + 1) % m = k.val := congrArg Fin.val hr'k
          have hr_lt := r.isLt
          apply Fin.ext; dsimp [prv]; rw [← hk_val]
          rcases eq_or_lt_of_le (show r.val ≤ m - 1 by omega) with hrm | hrm
          · rw [show r.val + 1 = m by omega, Nat.mod_self, Nat.zero_add,
              Nat.mod_eq_of_lt (by omega), hrm]
          · rw [Nat.mod_eq_of_lt (show r.val + 1 < m by omega),
              show r.val + 1 + m - 1 = r.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
      exact (Finset.card_le_card hsub).trans (by simp)
  · obtain ⟨x, y, hxy, hZ2⟩ := Finset.card_eq_two.mp hZ_card
    let a : Fin m := min x y
    let b : Fin m := max x y
    have hab : a < b := min_lt_max.mpr hxy
    have hZ_ab : Z = {a, b} := by
      rw [hZ2]; ext r; simp only [Finset.mem_insert, Finset.mem_singleton, a, b]
      rcases le_total x y with hle | hge
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hge, max_eq_left hge]; tauto
    have hs_zero_iff : ∀ r : Fin m, s r = 0 ↔ r = a ∨ r = b := fun r ↦ by
      have : r ∈ Z ↔ r = a ∨ r = b := by rw [hZ_ab, Finset.mem_insert, Finset.mem_singleton]
      simpa [Z] using this
    have hsa : s a = 0 := (hs_zero_iff a).mpr (Or.inl rfl)
    have hsb : s b = 0 := (hs_zero_iff b).mpr (Or.inr rfl)
    have ha_lt := a.isLt; have hb_lt := b.isLt; have hab_val : a.val < b.val := hab
    refine hmatch_secant ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩
      (by dsimp; omega) (by dsimp; omega)
      (fun r ↦ (hs_zero_iff r).trans ⟨by rintro (rfl | rfl) <;> simp,
        fun h ↦ by
          dsimp at h
          rcases h with h | h
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (Fin.ext (by omega))⟩) ?_
    by_cases hex_mid : ∃ r₁ : Fin m, a < r₁ ∧ r₁ < b
    · obtain ⟨r₁, har₁, hr₁b⟩ := hex_mid
      have hsr₁ : s r₁ ≠ 0 := (hs_zero_iff r₁).not.mpr (by push Not; exact ⟨har₁.ne', hr₁b.ne⟩)
      let ε : ℝ := if s r₁ < 0 then 1 else -1
      have hε : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
      have hε₁ : ε * s r₁ < 0 := by
        dsimp [ε]; split_ifs with h
        · linarith
        · have hgt : 0 < s r₁ := lt_of_le_of_ne (not_lt.mp h) hsr₁.symm; linarith
      refine ⟨ε, hε, fun r hsr ↦ ?_⟩
      have hrab : r ≠ a ∧ r ≠ b := by simpa [not_or] using (hs_zero_iff r).not.mp hsr
      dsimp
      refine ⟨fun ⟨hgt, hlt⟩ ↦ ?_, fun hneg ↦ ?_⟩
      · have har : a < r := Fin.lt_def.mpr (by omega)
        have hrb : r < b := Fin.lt_def.mpr (by omega)
        rcases lt_trichotomy r r₁ with hrr₁ | rfl | hr₁r
        · by_contra hge
          have hr_pos : 0 < ε * s r := lt_of_le_of_ne (not_lt.mp hge) (mul_ne_zero hε hsr).symm
          exact hno_alt (-ε) (neg_ne_zero.mpr hε) har hrr₁ hr₁b
            ⟨by rw [hsa, mul_zero], by linarith, by linarith, by rw [hsb, mul_zero]⟩
        · exact hε₁
        · by_contra hge
          have hr_pos : 0 < ε * s r := lt_of_le_of_ne (not_lt.mp hge) (mul_ne_zero hε hsr).symm
          exact hno_alt ε hε har₁ hr₁r hrb
            ⟨by rw [hsa, mul_zero], hε₁.le, hr_pos.le, by rw [hsb, mul_zero]⟩
      · by_contra hnot
        have hout : r < a ∨ b < r := by
          have := Fin.val_ne_of_ne hrab.1; have := Fin.val_ne_of_ne hrab.2
          rcases lt_or_gt_of_ne (show r.val ≠ a.val from Fin.val_ne_of_ne hrab.1) with h1 | h1
          · exact Or.inl (Fin.lt_def.mpr h1)
          · exact Or.inr (Fin.lt_def.mpr (by omega))
        rcases hout with hra | hbr
        · exact hno_alt (-ε) (neg_ne_zero.mpr hε) hra har₁ hr₁b
            ⟨by linarith, by rw [hsa, mul_zero], by linarith, by rw [hsb, mul_zero]⟩
        · exact hno_alt ε hε har₁ hr₁b hbr
            ⟨by rw [hsa, mul_zero], hε₁.le, by rw [hsb, mul_zero], hneg.le⟩
    · have hba1 : b.val = a.val + 1 := by
        by_contra hne
        exact hex_mid ⟨⟨a.val + 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega),
          Fin.lt_def.mpr (by dsimp; omega)⟩
      let r₀ : Fin m := if a.val = 0 then ⟨2, by omega⟩ else ⟨0, by omega⟩
      have hsr₀ : s r₀ ≠ 0 := (hs_zero_iff r₀).not.mpr (by
        dsimp [r₀]; split_ifs with ha0 <;> push Not <;>
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩)
      let ε : ℝ := if 0 < s r₀ then 1 else -1
      have hε : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
      have hε₀ : 0 < ε * s r₀ := by
        dsimp [ε]; split_ifs with h
        · linarith
        · have hlt : s r₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hsr₀; linarith
      refine ⟨ε, hε, fun r hsr ↦ ?_⟩
      have hrab : r ≠ a ∧ r ≠ b := by simpa [not_or] using (hs_zero_iff r).not.mp hsr
      dsimp
      refine ⟨fun ⟨hgt, hlt⟩ ↦ by omega, fun hneg ↦ ?_⟩
      exfalso
      have hr_lt := r.isLt
      have hr_ne_a := Fin.val_ne_of_ne hrab.1
      have hr_ne_b := Fin.val_ne_of_ne hrab.2
      have hr_ne_r₀ : r ≠ r₀ := fun h ↦ by subst h; linarith
      have hr_ne_r₀_val := Fin.val_ne_of_ne hr_ne_r₀
      by_cases ha0 : a.val = 0
      · have hr₀_val : r₀.val = 2 := by simp [r₀, ha0]
        exact hno_alt ε hε hab (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
          ⟨by rw [hsa, mul_zero], by rw [hsb, mul_zero], hε₀.le, hneg.le⟩
      · have hr₀_val : r₀.val = 0 := by simp [r₀, ha0]
        rcases lt_or_gt_of_ne hr_ne_a with hra | har
        · exact hno_alt ε hε (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr hra) hab
            ⟨hε₀.le, hneg.le, by rw [hsa, mul_zero], by rw [hsb, mul_zero]⟩
        · exact hno_alt ε hε (Fin.lt_def.mpr (by omega)) hab (Fin.lt_def.mpr (by omega))
            ⟨hε₀.le, by rw [hsa, mul_zero], by rw [hsb, mul_zero], hneg.le⟩

/-- For any anticlockwise convex polygon `z : Fin m → ℂ` and any planar line `ℓ`, at most `2`
cyclic boundary steps `r ↦ (r + 1) % m` cross `ℓ` strictly or enter `ℓ` from outside. -/
theorem convexPolygon_cycle_crossings_le_two {m : ℕ} {z : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (ℓ : PlanarLine) :
    by
      classical
      exact (Finset.univ.filter fun r : Fin m ↦
        ℓ.SOppSide (z r) (z ⟨(r.val + 1) % m, Nat.mod_lt _ (by have := hz.three_le; omega)⟩) ∨
        (z r ∉ ℓ ∧ z ⟨(r.val + 1) % m, Nat.mod_lt _ (by have := hz.three_le; omega)⟩ ∈ ℓ)).card ≤
          2 :=
  (exists_matching_line_and_cycle_bound hz hz ℓ).2

/-- Order-preserving bijection `z_i ↦ w_i` between the vertex sets of two anticlockwise convex
`m`-gons `z, w : Fin m → ℂ`. -/
def convexPolygonVertexEquiv {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w) :
    ↥(Set.range z) ≃ ↥(Set.range w) :=
  (Equiv.ofInjective z hz.injective).symm.trans (Equiv.ofInjective w hw.injective)

theorem convexPolygonVertexEquiv_def {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w) :
    convexPolygonVertexEquiv hz hw =
      (Equiv.ofInjective z hz.injective).symm.trans (Equiv.ofInjective w hw.injective) := by rfl

theorem convexPolygonVertexEquiv_apply {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w) (i : Fin m) :
    convexPolygonVertexEquiv hz hw ⟨z i, Set.mem_range_self i⟩ =
      ⟨w i, Set.mem_range_self i⟩ := by
  rw [convexPolygonVertexEquiv_def]; simp

@[simp]
theorem convexPolygonVertexEquiv_symm {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w) :
    (convexPolygonVertexEquiv hz hw).symm = convexPolygonVertexEquiv hw hz := by
  ext x; obtain ⟨i, hi⟩ := x.2
  have hx : x = ⟨w i, Set.mem_range_self i⟩ := Subtype.ext hi.symm
  have happ : (convexPolygonVertexEquiv hz hw).symm ⟨w i, Set.mem_range_self i⟩ =
      ⟨z i, Set.mem_range_self i⟩ :=
    (Equiv.symm_apply_eq _).mpr (convexPolygonVertexEquiv_apply hz hw i).symm
  rw [hx, happ, convexPolygonVertexEquiv_apply]

theorem convexPolygonVertexEquiv_symm_apply {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w) (i : Fin m) :
    (convexPolygonVertexEquiv hz hw).symm ⟨w i, Set.mem_range_self i⟩ =
      ⟨z i, Set.mem_range_self i⟩ := by
  rw [convexPolygonVertexEquiv_symm, convexPolygonVertexEquiv_apply]

/-- Order-preserving vertex bijections between anticlockwise convex `m`-gons preserve the
variation factor `vf` of every vertex list. -/
theorem vf_map_convexPolygonVertexEquiv {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (S : List ↥(Set.range z)) :
    vf ((S.map (convexPolygonVertexEquiv hz hw)).map Subtype.val) = vf (S.map Subtype.val) := by
  have hle : ∀ {z' w' : Fin m → ℂ} (hz' : IsAnticlockwiseConvexPolygon z')
      (hw' : IsAnticlockwiseConvexPolygon w') (L : List ↥(Set.range z')),
      vf ((L.map (convexPolygonVertexEquiv hz' hw')).map Subtype.val) ≤ vf (L.map Subtype.val) := by
    intro z' w' hz' hw' L
    classical
    rcases L with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
    · simp
    · simp
    · set L' := x₀ :: x₁ :: rest
      obtain ⟨ℓ', hℓ'_eq⟩ := exists_vfLine_eq_vf ((L'.map (convexPolygonVertexEquiv hz' hw')).map
        Subtype.val)
      obtain ⟨⟨ℓ, hmem_eq, hopp_eq⟩, _⟩ := exists_matching_line_and_cycle_bound hw' hz' ℓ'
      rw [← hℓ'_eq]
      refine le_trans ?_ (vfLine_le_vf (L'.map Subtype.val) ℓ)
      have hlen1 : 2 ≤ ((L'.map (convexPolygonVertexEquiv hz' hw')).map Subtype.val).length := by
        simp [L']
      have hlen2 : 2 ≤ (L'.map Subtype.val).length := by simp [L']
      rw [vfLine_eq_card_filter hlen1, vfLine_eq_card_filter hlen2]
      let idxOf : ↥(Set.range z') → Fin m := (Equiv.ofInjective z' hz'.injective).symm
      have hz_idx : ∀ x : ↥(Set.range z'), x.1 = z' (idxOf x) := fun x ↦ by
        have := (Equiv.ofInjective z' hz'.injective).apply_symm_apply x
        exact (congrArg Subtype.val this).symm
      have hw_idx : ∀ x : ↥(Set.range z'),
          (convexPolygonVertexEquiv hz' hw' x).1 = w' (idxOf x) := fun x ↦ by
        have hx : x = ⟨z' (idxOf x), Set.mem_range_self _⟩ := Subtype.ext (hz_idx x)
        conv_lhs => rw [hx, convexPolygonVertexEquiv_apply]
      refine Finset.card_le_card_of_injOn
        (fun j ↦ (⟨j.val, by simpa using j.isLt⟩ : Fin ((L'.map Subtype.val).length - 1))) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          isCrossingSegment_iff, List.length_map, List.getElem_map] at hj ⊢
        obtain ⟨hj_lt, hcross⟩ := hj
        refine ⟨hj_lt, ?_⟩
        rw [hw_idx L'[j.val], hw_idx L'[j.val + 1]] at hcross
        rw [hz_idx L'[j.val], hz_idx L'[j.val + 1]]
        rcases hcross with hop | ⟨hj0, hm0⟩ | ⟨hn0, hm1⟩
        · exact Or.inl ((hopp_eq _ _).mp hop)
        · exact Or.inr (Or.inl ⟨hj0, (hmem_eq _).mp hm0⟩)
        · exact Or.inr (Or.inr ⟨(hmem_eq _).not.mp hn0, (hmem_eq _).mp hm1⟩)
      · intro i _ j _ hij; exact Fin.ext (Fin.mk.inj hij)
  refine le_antisymm (hle hz hw S) ?_
  have hrev := hle hw hz (S.map (convexPolygonVertexEquiv hz hw))
  have hmap_id : (S.map (convexPolygonVertexEquiv hz hw)).map (convexPolygonVertexEquiv hw hz) =
      S := by
    rw [List.map_map]
    refine List.map_congr_left (f := ⇑(convexPolygonVertexEquiv hw hz) ∘
      ⇑(convexPolygonVertexEquiv hz hw)) (g := id) (fun x _ ↦ ?_) |>.trans (List.map_id S)
    change (convexPolygonVertexEquiv hw hz) ((convexPolygonVertexEquiv hz hw) x) = x
    rw [← convexPolygonVertexEquiv_symm hz hw, Equiv.symm_apply_apply]
  rwa [hmap_id] at hrev

private lemma cvar_comp_map' {σ₁ σ₂ : Set ℂ} (π : σ₁ → σ₂) (u : σ₂ → ℂ) (L : List σ₁) :
    cvar (u ∘ π) L = cvar u (L.map π) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rcases xs with _ | ⟨y, rest⟩
    · simp
    · simp only [List.map_cons, cvar_cons_cons, Function.comp_apply] at ih ⊢; rw [ih]

/-- Pullback along `convexPolygonVertexEquiv` preserves `ePlanarVar`. -/
theorem ePlanarVar_comp_convexPolygonVertexEquiv_symm {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (f : ↥(Set.range z) → ℂ) :
    ePlanarVar (f ∘ (convexPolygonVertexEquiv hz hw).symm) = ePlanarVar f := by
  let e := convexPolygonVertexEquiv hz hw
  have hle : ∀ {z' w' : Fin m → ℂ} (hz' : IsAnticlockwiseConvexPolygon z')
      (hw' : IsAnticlockwiseConvexPolygon w') (g : ↥(Set.range z') → ℂ),
      ePlanarVar (g ∘ (convexPolygonVertexEquiv hz' hw').symm) ≤ ePlanarVar g := by
    intro z' w' hz' hw' g
    refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
    let e' := convexPolygonVertexEquiv hz' hw'
    let T := S.map e'.symm
    have hT : T ≠ [] := fun h ↦ hS (List.map_eq_nil_iff.mp h)
    have hcvar : cvar (g ∘ e'.symm) S = cvar g T := cvar_comp_map' e'.symm g S
    have hvf : vf (S.map Subtype.val) = vf (T.map Subtype.val) := by
      have hS_eq : S = T.map e' := by simp [T, List.map_map]
      conv_lhs => rw [hS_eq]
      exact vf_map_convexPolygonVertexEquiv hz' hw' T
    rw [hcvar, hvf]
    exact ofReal_cvar_div_vf_le_ePlanarVar g hT
  refine le_antisymm (hle hz hw f) ?_
  have hrev := hle hw hz (f ∘ e.symm)
  have hcomp_id : (f ∘ e.symm) ∘ (convexPolygonVertexEquiv hw hz).symm = f := by
    ext x
    change f (e.symm ((convexPolygonVertexEquiv hw hz).symm x)) = f x
    rw [← convexPolygonVertexEquiv_symm hz hw, Equiv.symm_symm, Equiv.symm_apply_apply]
  rwa [hcomp_id] at hrev

theorem eSupNorm_comp_convexPolygonVertexEquiv_symm {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (f : ↥(Set.range z) → ℂ) :
    eSupNorm (f ∘ (convexPolygonVertexEquiv hz hw).symm) = eSupNorm f := by
  refine le_antisymm (eSupNorm_le_iff.mpr fun y ↦ coe_nnnorm_le_eSupNorm f _)
    (eSupNorm_le_iff.mpr fun x ↦ ?_)
  have h := coe_nnnorm_le_eSupNorm (f ∘ (convexPolygonVertexEquiv hz hw).symm)
    (convexPolygonVertexEquiv hz hw x)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h

theorem eBVNorm_comp_convexPolygonVertexEquiv_symm {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (f : ↥(Set.range z) → ℂ) :
    eBVNorm (f ∘ (convexPolygonVertexEquiv hz hw).symm) = eBVNorm f := by
  rw [eBVNorm_def, eBVNorm_def, eSupNorm_comp_convexPolygonVertexEquiv_symm,
    ePlanarVar_comp_convexPolygonVertexEquiv_symm]

/-- Isometric `ℂ`-algebra isomorphism `BV(Set.range z) ≃ₐ[ℂ] BV(Set.range w)` between the planar
bounded-variation algebras on the vertex sets of two anticlockwise convex `m`-gons. -/
def convexPolygonBVAlgEquiv {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w) :
    PlanarBV (Set.range z) ≃ₐ[ℂ] PlanarBV (Set.range w) where
  toFun f := ⟨f ∘ (convexPolygonVertexEquiv hz hw).symm, by
    rw [memPlanarBV_iff, eBVNorm_comp_convexPolygonVertexEquiv_symm]; exact f.memPlanarBV⟩
  invFun g := ⟨g ∘ convexPolygonVertexEquiv hz hw, by
    rw [memPlanarBV_iff, ← convexPolygonVertexEquiv_symm hw hz,
      eBVNorm_comp_convexPolygonVertexEquiv_symm]; exact g.memPlanarBV⟩
  left_inv f := PlanarBV.ext fun x ↦ by simp only [PlanarBV.mk_apply, Function.comp_apply,
    Equiv.symm_apply_apply]
  right_inv g := PlanarBV.ext fun y ↦ by simp only [PlanarBV.mk_apply, Function.comp_apply,
    Equiv.apply_symm_apply]
  map_mul' _ _ := PlanarBV.ext fun _ ↦ rfl
  map_add' _ _ := PlanarBV.ext fun _ ↦ rfl
  commutes' _ := PlanarBV.ext fun _ ↦ rfl

@[simp, grind =]
theorem convexPolygonBVAlgEquiv_apply {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (f : PlanarBV (Set.range z)) (y : ↥(Set.range w)) :
    convexPolygonBVAlgEquiv hz hw f y = f ((convexPolygonVertexEquiv hz hw).symm y) := by rfl

theorem convexPolygonBVAlgEquiv_symm_apply {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (g : PlanarBV (Set.range w)) (x : ↥(Set.range z)) :
    (convexPolygonBVAlgEquiv hz hw).symm g x = g (convexPolygonVertexEquiv hz hw x) := by rfl

@[simp, grind =]
theorem supNorm_convexPolygonBVAlgEquiv {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (f : PlanarBV (Set.range z)) :
    (convexPolygonBVAlgEquiv hz hw f).supNorm = f.supNorm := by
  rw [PlanarBV.supNorm_def, PlanarBV.supNorm_def]
  exact congrArg ENNReal.toReal (eSupNorm_comp_convexPolygonVertexEquiv_symm hz hw f)

@[simp, grind =]
theorem variation_convexPolygonBVAlgEquiv {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (f : PlanarBV (Set.range z)) :
    (convexPolygonBVAlgEquiv hz hw f).variation = f.variation := by
  rw [PlanarBV.variation_def, PlanarBV.variation_def]
  exact congrArg ENNReal.toReal (ePlanarVar_comp_convexPolygonVertexEquiv_symm hz hw f)

@[simp, grind =]
theorem norm_convexPolygonBVAlgEquiv {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (f : PlanarBV (Set.range z)) :
    ‖convexPolygonBVAlgEquiv hz hw f‖ = ‖f‖ := by
  rw [PlanarBV.norm_def, PlanarBV.norm_def, supNorm_convexPolygonBVAlgEquiv,
    variation_convexPolygonBVAlgEquiv]

/-- Linear isometric equivalence `BV(Set.range z) ≃ₗᵢ[ℂ] BV(Set.range w)` between the planar
bounded-variation algebras on the vertex sets of two anticlockwise convex `m`-gons. -/
def convexPolygonBVLIE {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w) :
    PlanarBV (Set.range z) ≃ₗᵢ[ℂ] PlanarBV (Set.range w) :=
  { (convexPolygonBVAlgEquiv hz hw).toLinearEquiv with
    norm_map' := norm_convexPolygonBVAlgEquiv hz hw }

@[simp, grind =]
theorem coe_convexPolygonBVLIE {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (f : PlanarBV (Set.range z)) :
    convexPolygonBVLIE hz hw f = convexPolygonBVAlgEquiv hz hw f := by rfl

@[simp, grind =]
theorem coe_convexPolygonBVLIE_symm {m : ℕ} {z w : Fin m → ℂ}
    (hz : IsAnticlockwiseConvexPolygon z) (hw : IsAnticlockwiseConvexPolygon w)
    (g : PlanarBV (Set.range w)) :
    (convexPolygonBVLIE hz hw).symm g = (convexPolygonBVAlgEquiv hz hw).symm g := by rfl

end

end Papers.arxiv_2206_00986
