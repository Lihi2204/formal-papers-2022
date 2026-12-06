module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youchan Kim, Pilsoo Shin, "A geometric
   result for composite materials with $C^{1,\gamma}$-boundaries", arXiv:2206.08291 (v1),
   https://arxiv.org/abs/2206.08291. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2206_08291.ReifenbergBridge

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Interior and Boundary $C^{1,\gamma}$ Slab Coordinates for Composite Domains

This module formalizes the main geometric coordinate theorems of Kim and Shin
(`arXiv:2206.08291v1`) under standard Lean axioms, constructing common oriented orthonormal
frames $V \in \mathrm{SO}(n)$ and stacked $C^{1,\gamma}$ graph functions on $B'_R$ that
simultaneously stratify all active components $W_{i_d}$ of a composite
$(C^{1,\gamma}, 80R, \theta)$-domain on $B_R$, proving $\mathrm{int}(\overline{W}) = W$ and
$\partial(\mathbb{R}^n \setminus \overline{W}) = \partial W$, and deriving the almost-everywhere
piecewise slab coefficient representation on $U \cap B_R$.

## Main declarations

* `Papers.arxiv_2206_08291.IsC1GammaDomain.interior_closure_eq`
* `Papers.arxiv_2206_08291.IsC1GammaDomain.frontier_compl_closure_eq`
* `Papers.arxiv_2206_08291.composite_interior_slab_coords`
* `Papers.arxiv_2206_08291.composite_boundary_slab_coords`
* `Papers.arxiv_2206_08291.slab_piecewise_coeff_ae_eq`

## Source correspondence

* `arXiv:2206.08291v1`:
  * Theorem 1.3, Equations (1.3)–(1.6) (Section 1 & Section 4): `composite_interior_slab_coords`
    (`radiusR0_mem_Ioc` in `Defs.lean`). In Equation (1.6), the preprint writes $0 \in W_k$ for
    $0 \in W_{i_k}$ under $B_R \not\subset W_0$, whereas Step 3 of the proof uses
    $\forall j,\, B_R \not\subset W_j$ (as $B_R \subset W_{i_0}$ with $i_0 \neq 0$ leaves no
    interior interface in $B_R$); `composite_interior_slab_coords` states
    `∀ j, ¬ (ball 0 R ⊆ compositeComponent U U_sub j)` and
    `0 ∈ compositeComponent U U_sub (compIdx k)` (see `README.md`).
  * Theorem 1.4, Equations (1.7)–(1.10) (Section 1 & Section 4):
    `composite_boundary_slab_coords`.
  * Piecewise slab coefficient remark (Section 1, following Theorem 1.4):
    `slab_piecewise_coeff_ae_eq`.
-/

public section
noncomputable section
namespace Papers.arxiv_2206_08291

open Metric Set Matrix Filter MeasureTheory EuclideanGeometry
open scoped InnerProductSpace BigOperators Topology

/-! ### 1. Connected-Ball Frontier Dichotomy and Exterior-Epigraph Recovery -/

private lemma frontier_nonempty_of_active {n : ℕ} {R : ℝ} (hR : 0 < R)
    {S U : Set (EuclideanSpace ℝ (Fin n))}
    (h : (S ∩ ball 0 R).Nonempty ∧ ¬ (U ∩ ball 0 R ⊆ S)) : (frontier S ∩ ball 0 R).Nonempty := by
  classical
  refine Set.nonempty_iff_ne_empty.mpr fun hfr ↦ ?_
  have hcov : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ interior S ∪ (closure S)ᶜ := fun x hxB ↦
    if hx_cl : x ∈ closure S then Or.inl (by_contra fun hx_ni ↦
      (Set.ext_iff.mp hfr x).mp ⟨⟨hx_cl, hx_ni⟩, hxB⟩) else Or.inr hx_cl
  rcases h.1 with ⟨x₁, hx₁S, hx₁B⟩
  rcases Set.not_subset.mp (fun hs : ball 0 R ⊆ S ↦ h.2 (inter_subset_right.trans hs)) with
    ⟨x₂, hx₂B, hx₂_notS⟩
  rcases ((convex_ball 0 R).isConnected ⟨0, mem_ball_self hR⟩).isPreconnected
      (interior S) (closure S)ᶜ isOpen_interior isClosed_closure.isOpen_compl hcov
      ⟨x₁, hx₁B, (hcov hx₁B).resolve_right fun hc ↦ hc (subset_closure hx₁S)⟩
      ⟨x₂, hx₂B, (hcov hx₂B).resolve_left fun hc ↦ hx₂_notS (interior_subset hc)⟩ with
    ⟨w, _, hw_int, hw_ncl⟩
  exact hw_ncl (subset_closure (interior_subset hw_int))

private lemma isC1GammaDomain_chain_member {n K : ℕ} {γ R₀ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R₀ θ U U_sub) (D : CompositeChainDecomp R U U_sub)
    {d : ℤ} (hdm : -(D.m : ℤ) ≤ d) (hdl : d ≤ D.l) :
    IsC1GammaDomain n γ R₀ θ (compositeExtendedFamily U U_sub (D.idx d)) := by
  rw [D.idx_eq_castSucc d hdm hdl, compositeExtendedFamily_castSucc]
  exact ((isCompositeC1GammaDomain_def n γ R₀ θ U U_sub).mp hcomp).1 (D.compIdx d)

private lemma unpack_composite_scale {n K : ℕ} {γ θ τ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hR : R ∈ Ioc 0 (radiusR0 n γ θ τ))
    (hcomp : IsCompositeC1GammaDomain n γ (80 * R) θ U U_sub) :
    0 < n ∧ 0 ≤ θ ∧ R ∈ Ioc 0 (radiusR4 n γ θ τ) ∧ R ∈ Ioc 0 (radiusR1 n γ θ τ) := by
  have hR4 : R ∈ Ioc 0 (radiusR4 n γ θ τ) := by rwa [radiusR0_def] at hR
  have hU0 : IsC1GammaDomain n γ (80 * R) θ U := by
    simpa using ((isCompositeC1GammaDomain_def n γ (80 * R) θ U U_sub).mp hcomp).1 0
  rcases (isC1GammaDomain_def n γ (80 * R) θ U).mp hU0 with ⟨hn, _, _, hθ0, _⟩
  exact ⟨by omega, hθ0, hR4,
    hR.1, hR4.2.trans ((radiusR4_le_min n γ θ τ).trans (min_le_left _ _))⟩

private lemma toFrameCoords_add_smul_frameFirstVec {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (y₀ z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    headCoord (toFrameCoords V y₀ (z + t • frameFirstVec V)) =
      headCoord (toFrameCoords V y₀ z) + t ∧
    tailCoords (toFrameCoords V y₀ (z + t • frameFirstVec V)) =
      tailCoords (toFrameCoords V y₀ z) := by
  have hv₁ : ‖frameFirstVec V‖ = 1 := norm_frameFirstVec_of_mem_orthogonalGroup hV hn
  have hsub : z + t • frameFirstVec V - y₀ = (z - y₀) + t • frameFirstVec V := by abel
  refine ⟨by rw [headCoord_toFrameCoords, headCoord_toFrameCoords, hsub, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hv₁]; ring, by
    ext i; rw [tailCoords_toFrameCoords_apply, tailCoords_toFrameCoords_apply, hsub,
      inner_add_left, real_inner_smul_left, frameFirstVec_of_pos hn V,
      inner_frameVec_eq_zero_of_ne hV (by intro h; injection h; omega), mul_zero, add_zero]⟩

private lemma exists_mem_ball_inter_frameGraphLower_of_le {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {y₀ z : EuclideanSpace ℝ (Fin n)} {R ε : ℝ} {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hzB : z ∈ ball y₀ R) (hε : 0 < ε)
    (hle : headCoord (toFrameCoords V y₀ z) ≤ ψ (tailCoords (toFrameCoords V y₀ z))) :
    ∃ z' ∈ ball z ε, z' ∈ frameGraphLower V y₀ ψ R := by
  have hd_lt : ‖z - y₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hzB
  let η : ℝ := min (ε / 2) ((R - ‖z - y₀‖) / 2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos (sub_pos.mpr hd_lt))
  have hsmul : ‖η • frameFirstVec V‖ = η := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη,
      norm_frameFirstVec_of_mem_orthogonalGroup hV hn, mul_one]
  obtain ⟨hhead, htail⟩ := toFrameCoords_add_smul_frameFirstVec hn hV y₀ z (-η)
  refine ⟨z + (-η) • frameFirstVec V, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, show z + (-η) • frameFirstVec V - z = -(η • frameFirstVec V)
      by module, norm_neg, hsmul]; exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · rw [frameGraphLower_def, mem_sep_iff]; refine ⟨?_, by rw [hhead, htail]; linarith⟩
    rw [mem_ball, dist_eq_norm,
      show z + (-η) • frameFirstVec V - y₀ = (z - y₀) - η • frameFirstVec V by module]
    exact (norm_sub_le _ _).trans_lt
      (by linarith [hsmul, min_le_right (ε / 2) ((R - ‖z - y₀‖) / 2)])

/-- Every `(C^{1,γ}, r₀, θ)`-domain `W ⊆ ℝⁿ` is regular open: `interior (closure W) = W`. -/
theorem IsC1GammaDomain.interior_closure_eq {n : ℕ} {γ r₀ θ : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsC1GammaDomain n γ r₀ θ W) :
    interior (closure W) = W := by
  refine Subset.antisymm (fun x hx_int ↦ by_contra fun hxW ↦ ?_)
    (interior_maximal subset_closure hW.isOpen)
  rcases (isC1GammaDomain_def n γ r₀ θ W).mp hW with ⟨hn, _, hr₀, _, hchart⟩
  obtain ⟨Vx, hVx, ψ, hψ, _, hWx⟩ :=
    hchart x ⟨x, mem_ball_self hr₀, interior_subset hx_int, by rwa [hW.isOpen.interior_eq]⟩
  have hle : headCoord (toFrameCoords Vx x x) ≤ ψ (tailCoords (toFrameCoords Vx x x)) :=
    not_lt.mp fun hlt ↦ hxW ((Set.ext_iff.mp hWx x).mpr
      (by rw [frameGraphUpper_def, mem_sep_iff]; exact ⟨mem_ball_self hr₀, hlt⟩)).1
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int) with ⟨ε, hε, hball_cl⟩
  obtain ⟨z', hz'ε, hz'L⟩ :=
    exists_mem_ball_inter_frameGraphLower_of_le (by omega) hVx.1 (mem_ball_self hr₀) hε hle
  rw [← compl_closure_inter_ball_eq_frameGraphLower (by omega) hVx.1
    ((isC1GammaOn_def _ _ _).mp hψ).1.continuousOn hWx] at hz'L
  exact hz'L.1 (hball_cl hz'ε)

/-- For every `(C^{1,γ}, r₀, θ)`-domain `W ⊆ ℝⁿ`, the exterior `(closure W)ᶜ` has the same
topological frontier as `W`. -/
theorem IsC1GammaDomain.frontier_compl_closure_eq {n : ℕ} {γ r₀ θ : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsC1GammaDomain n γ r₀ θ W) :
    frontier (closure W)ᶜ = frontier W := by
  rw [frontier_compl, frontier, frontier, closure_closure, hW.interior_closure_eq,
    hW.isOpen.interior_eq]

private lemma IsC1GammaDomain.inter_ball_eq_frameGraphUpper_of_compl_closure {n : ℕ}
    {γ r₀ θ R : ℝ} {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsC1GammaDomain n γ r₀ θ W)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hφ : ContinuousOn φ (ball 0 R))
    (hcompl : (closure W)ᶜ ∩ ball 0 R = frameGraphLower V 0 φ R) :
    W ∩ ball 0 R = frameGraphUpper V 0 φ R := by
  rcases (isC1GammaDomain_def n γ r₀ θ W).mp hW with ⟨hn, _, _, _, _⟩
  refine Subset.antisymm (fun z ⟨hzW, hzB⟩ ↦ ?_) ?_
  · rw [frameGraphUpper_def, mem_sep_iff]; refine ⟨hzB, by_contra fun hnot ↦ ?_⟩
    rcases Metric.isOpen_iff.mp hW.isOpen z hzW with ⟨ε, hε, hballW⟩
    obtain ⟨z', hz'ε, hz'L⟩ :=
      exists_mem_ball_inter_frameGraphLower_of_le (by omega) hV hzB hε (not_lt.mp hnot)
    exact ((Set.ext_iff.mp hcompl z').mpr hz'L).1 (subset_closure (hballW hz'ε))
  · have hsub_cl : frameGraphUpper V 0 φ R ⊆ closure W := fun z hzG ↦ by_contra fun hz_ncl ↦ by
      rw [frameGraphUpper_def, mem_sep_iff] at hzG
      have hzL := (Set.ext_iff.mp hcompl z).mp ⟨hz_ncl, hzG.1⟩
      rw [frameGraphLower_def, mem_sep_iff] at hzL; exact lt_asymm hzG.2 hzL.2
    have hsub_W : frameGraphUpper V 0 φ R ⊆ W :=
      hW.interior_closure_eq ▸ interior_maximal hsub_cl (isOpen_frameGraphUpper hV 0 hφ)
    exact fun z hzG ↦ ⟨hsub_W hzG, by rw [frameGraphUpper_def, mem_sep_iff] at hzG; exact hzG.1⟩

private lemma tangentialGrad_const {m : ℕ} (c : ℝ) (x' : EuclideanSpace ℝ (Fin m)) :
    tangentialGrad (fun _ : EuclideanSpace ℝ (Fin m) ↦ c) x' = 0 := by
  rw [tangentialGrad_def, fderiv_const_apply, map_zero]
private lemma isC1GammaOn_const {m : ℕ} (γ R c : ℝ) :
    IsC1GammaOn γ (fun _ : EuclideanSpace ℝ (Fin m) ↦ c) (ball 0 R) :=
  (isC1GammaOn_def _ _ _).mpr ⟨contDiffOn_const, ⟨|c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩,
    ⟨0, le_rfl, fun _ _ ↦ by simp [tangentialGrad_const]⟩,
    ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [tangentialGrad_const]⟩⟩
private lemma gradBounds_const {m : ℕ} {γ R c τ C : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C) :
    gradSupNormOn (fun _ : EuclideanSpace ℝ (Fin m) ↦ c) (ball 0 R) ≤ τ ∧
      gradHolderSeminormOn γ (fun _ : EuclideanSpace ℝ (Fin m) ↦ c) (ball 0 R) ≤ C :=
  ⟨(gradSupNormOn_le_of_forall le_rfl fun _ _ ↦ by simp [tangentialGrad_const]).trans hτ,
    (gradHolderSeminormOn_le_of_forall le_rfl fun _ _ _ _ ↦
      by simp [tangentialGrad_const]).trans hC⟩
private lemma abs_headCoord_lt_of_mem_ball {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {z : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hz : z ∈ ball 0 R) : |headCoord (toFrameCoords V 0 z)| < R :=
  (abs_headCoord_le_norm _).trans_lt
    ((norm_toFrameCoords_of_mem_orthogonalGroup hV 0 z).trans_lt (by simpa using hz))
private lemma frameGraphUpper_const_radius {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (R : ℝ) :
    frameGraphUpper V 0 (fun _ ↦ R) R = ∅ := by
  ext z; rw [frameGraphUpper_def, mem_sep_iff]; exact ⟨fun ⟨hz, hgt⟩ ↦ not_lt_of_ge
    ((le_abs_self _).trans (abs_headCoord_lt_of_mem_ball hV hz).le) hgt, False.elim⟩
/-! ### 2. Slab Sandwiching and Anchor Propagation Along Composite Chains -/
private abbrev SlabSandwich {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (R : ℝ)
    (φ_lo φ_hi : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  {z ∈ ball 0 R | φ_lo (tailCoords (toFrameCoords V 0 z)) < headCoord (toFrameCoords V 0 z) ∧
    headCoord (toFrameCoords V 0 z) < φ_hi (tailCoords (toFrameCoords V 0 z))} ⊆ W ∩ ball 0 R ∧
  W ∩ ball 0 R ⊆ {z ∈ ball 0 R | φ_lo (tailCoords (toFrameCoords V 0 z)) ≤
      headCoord (toFrameCoords V 0 z) ∧
    headCoord (toFrameCoords V 0 z) ≤ φ_hi (tailCoords (toFrameCoords V 0 z))}

private abbrev HasGraphEst {n : ℕ} (γ θ τ R : ℝ) (G B : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) : Prop :=
  IsC1GammaOn γ ψ (ball 0 R) ∧ B ∩ ball 0 R = G ∧
    gradSupNormOn ψ (ball 0 R) ≤ τ ∧ gradHolderSeminormOn γ ψ (ball 0 R) ≤ 288 * (n : ℝ) * θ

private lemma mem_inter_eq_upper {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {V : Matrix (Fin n) (Fin n) ℝ} {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    (h : E ∩ ball 0 R = frameGraphUpper V 0 φ R) {z : EuclideanSpace ℝ (Fin n)}
    (hzB : z ∈ ball 0 R) :
    z ∈ E ↔ φ (tailCoords (toFrameCoords V 0 z)) < headCoord (toFrameCoords V 0 z) := by
  have hz := Set.ext_iff.mp h z; rw [frameGraphUpper_def, mem_sep_iff] at hz
  exact ⟨fun hzE ↦ (hz.mp ⟨hzE, hzB⟩).2, fun hlt ↦ (hz.mpr ⟨hzB, hlt⟩).1⟩

private lemma mem_inter_eq_lower {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {V : Matrix (Fin n) (Fin n) ℝ} {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    (h : E ∩ ball 0 R = frameGraphLower V 0 φ R) {z : EuclideanSpace ℝ (Fin n)}
    (hzB : z ∈ ball 0 R) :
    z ∈ E ↔ headCoord (toFrameCoords V 0 z) < φ (tailCoords (toFrameCoords V 0 z)) := by
  have hz := Set.ext_iff.mp h z; rw [frameGraphLower_def, mem_sep_iff] at hz
  exact ⟨fun hzE ↦ (hz.mp ⟨hzE, hzB⟩).2, fun hlt ↦ (hz.mpr ⟨hzB, hlt⟩).1⟩

private lemma upper_sdiff_slab_inclusions {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} {R : ℝ}
    {W E_lo E_hi : Set (EuclideanSpace ℝ (Fin n))}
    {φ_lo φ_hi : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hW : W ∩ ball 0 R = (E_lo \ E_hi) ∩ ball 0 R)
    (hlo : E_lo ∩ ball 0 R = frameGraphUpper V 0 φ_lo R)
    (hhi : E_hi ∩ ball 0 R = frameGraphUpper V 0 φ_hi R) :
    SlabSandwich V R φ_lo φ_hi W :=
  ⟨fun z ⟨hzB, h1, h2⟩ ↦ by
    rw [hW, mem_inter_iff, Set.mem_sdiff, mem_inter_eq_upper hlo hzB, mem_inter_eq_upper hhi hzB]
    exact ⟨⟨h1, not_lt_of_ge h2.le⟩, hzB⟩, fun z hz ↦ by
    rw [hW, mem_inter_iff, Set.mem_sdiff] at hz
    rw [mem_inter_eq_upper hlo hz.2, mem_inter_eq_upper hhi hz.2] at hz
    exact ⟨hz.2, hz.1.1.le, not_lt.mp hz.1.2⟩⟩

private lemma interior_slab_inclusions_of_chain_graphs {n K : ℕ} {R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (D : CompositeChainDecomp R U U_sub) (hsub : ball 0 R ⊆ U)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (φ : ℤ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hφ_neg : φ (-(D.m : ℤ)) = fun _ ↦ -R) (hφ_pos : φ ((D.l : ℤ) + 1) = fun _ ↦ R)
    (hpos_eq : ∀ d : ℤ, 1 ≤ d → d ≤ D.l →
      compositeExtendedFamily U U_sub (D.idx d) ∩ ball 0 R = frameGraphUpper V 0 (φ d) R)
    (hneg_eq : ∀ d : ℤ, -(D.m : ℤ) ≤ d → d ≤ -1 →
      compositeExtendedFamily U U_sub (D.idx d) ∩ ball 0 R = frameGraphLower V 0 (φ (d + 1)) R) :
    ∀ d ∈ Icc (-(D.m : ℤ)) (D.l : ℤ),
      SlabSandwich V R (φ d) (φ (d + 1)) (compositeComponent U U_sub (D.compIdx d)) := by
  have hpos_all : ∀ d : ℤ, 1 ≤ d → d ≤ (D.l : ℤ) + 1 →
      compositeExtendedFamily U U_sub (D.idx d) ∩ ball 0 R = frameGraphUpper V 0 (φ d) R :=
    fun d hd1 hdl1 ↦ (eq_or_lt_of_le hdl1).elim
      (fun h ↦ by rw [h, D.idx_pos_end, compositeExtendedFamily_last, empty_inter, hφ_pos,
        frameGraphUpper_const_radius hV]) (fun _ ↦ hpos_eq d hd1 (by omega))
  have hneg_all : ∀ d : ℤ, -(D.m : ℤ) - 1 ≤ d → d ≤ -1 →
      compositeExtendedFamily U U_sub (D.idx d) ∩ ball 0 R = frameGraphLower V 0 (φ (d + 1)) R :=
    fun d hdm1 hd1 ↦ (eq_or_lt_of_le hdm1).elim (fun h ↦ by
      rw [← h, D.idx_neg_end, compositeExtendedFamily_last, empty_inter,
        show -(D.m : ℤ) - 1 + 1 = -(D.m : ℤ) by ring, hφ_neg]; ext z
      rw [mem_empty_iff_false, frameGraphLower_def, mem_sep_iff]
      exact ⟨False.elim, fun ⟨hz, hlt⟩ ↦ not_lt_of_ge
        (neg_lt_of_abs_lt (abs_headCoord_lt_of_mem_ball hV hz)).le hlt⟩)
      (fun _ ↦ hneg_eq d (by omega) hd1)
  rintro d ⟨hdm, hdl⟩; rcases lt_trichotomy d 0 with hd_neg | rfl | hd_pos
  · have hEd := hneg_all d (by omega) (by omega)
    have hEd_prev := hneg_all (d - 1) (by omega) (by omega)
    rw [show d - 1 + 1 = d by ring] at hEd_prev
    refine ⟨fun z ⟨hzB, h1, h2⟩ ↦ ?_, fun z hz ↦ ?_⟩
    · rw [D.component_neg_inter_ball_eq hdm (by omega), mem_inter_iff, Set.mem_sdiff,
        mem_inter_eq_lower hEd hzB, mem_inter_eq_lower hEd_prev hzB]
      exact ⟨⟨h2, not_lt_of_ge h1.le⟩, hzB⟩
    · rw [D.component_neg_inter_ball_eq hdm (by omega), mem_inter_iff, Set.mem_sdiff] at hz
      rw [mem_inter_eq_lower hEd hz.2, mem_inter_eq_lower hEd_prev hz.2] at hz
      exact ⟨hz.2, not_lt.mp hz.1.2, hz.1.1.le⟩
  · have hE0 : compositeExtendedFamily U U_sub (D.idx 0) ∩ ball 0 R = ball 0 R := by
      rw [← D.top_inter_ball_eq, inter_eq_self_of_subset_right hsub]
    have hE1 := hpos_all 1 le_rfl (by omega); have hE_1 := hneg_all (-1) (by omega) le_rfl
    rw [show (-1 : ℤ) + 1 = 0 by ring] at hE_1
    refine ⟨fun z ⟨hzB, h1, h2⟩ ↦ ?_, fun z hz ↦ ?_⟩
    · rw [D.component_zero_inter_ball_eq, mem_inter_iff, Set.mem_sdiff, mem_union,
        mem_inter_eq_upper hE1 hzB, mem_inter_eq_lower hE_1 hzB]
      exact ⟨⟨((Set.ext_iff.mp hE0 z).mpr hzB).1,
        not_or.mpr ⟨not_lt_of_ge h2.le, not_lt_of_ge h1.le⟩⟩, hzB⟩
    · rw [D.component_zero_inter_ball_eq, mem_inter_iff, Set.mem_sdiff, mem_union] at hz
      rw [mem_inter_eq_upper hE1 hz.2, mem_inter_eq_lower hE_1 hz.2, not_or] at hz
      exact ⟨hz.2, not_lt.mp hz.1.2.2, not_lt.mp hz.1.2.1⟩
  · exact upper_sdiff_slab_inclusions (D.component_pos_inter_ball_eq (by omega) hdl)
      (hpos_all d (by omega) (by omega)) (hpos_all (d + 1) (by omega) (by omega))

private lemma exists_epigraph_of_subset_anchor {n : ℕ} {γ θ τ R : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} {V : Matrix (Fin n) (Fin n) ℝ}
    {φA : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hτ : τ ∈ Ioc 0 1)
    (hR : R ∈ Ioc 0 (radiusR4 n γ θ τ)) (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hA : IsC1GammaDomain n γ (80 * R) θ A) (hB : IsC1GammaDomain n γ (80 * R) θ B)
    (hBA : B ⊆ A) (hfrB : (frontier B ∩ ball 0 R).Nonempty)
    (hφA : IsC1GammaOn γ φA (ball 0 R)) (hA_eq : A ∩ ball 0 R = frameGraphUpper V 0 φA R)
    (hφA_0 : |φA 0| < R) (hφA_grad0 : tangentialGrad φA 0 = 0)
    (hφA_hld : gradHolderSeminormOn γ φA (ball 0 R) ≤ 18 * (n : ℝ) * θ) :
    ∃ ψ, HasGraphEst γ θ τ R (frameGraphUpper V 0 ψ R) B ψ := by
  rcases (isC1GammaDomain_def n γ (80 * R) θ A).mp hA with ⟨hn, _, _, _, _⟩
  have hFV := Submonoid.mul_mem _ (flipFrameMat_mem_specialOrthogonalGroup hn) hV
  have hA'_eq :
      (closure A)ᶜ ∩ ball 0 R = frameGraphUpper (flipFrameMat n * V) 0 (flipGraphFn φA) R := by
    rw [frameGraphUpper_flipFrameMat]
    exact compl_closure_inter_ball_eq_frameGraphLower (by omega) hV.1
      ((isC1GammaOn_def _ _ _).mp hφA).1.continuousOn hA_eq
  obtain ⟨ψ', hψ', hB_low, _, hψ'_sup, _, hψ'_hld⟩ :=
    exists_disjoint_c1Gamma_subgraph_in_frame hτ hR hFV hA.compl_closure hB
      (Set.disjoint_left.mpr fun _ hxA' hxB ↦ hxA' (subset_closure (hBA hxB))) hfrB
      hφA.flipGraphFn hA'_eq ((abs_flipGraphFn_zero φA).trans_lt hφA_0)
      (tangentialGrad_flipGraphFn_zero_eq_zero hφA_grad0)
      ((gradHolderSeminormOn_flipGraphFn γ φA R).trans_le hφA_hld)
  exact ⟨flipGraphFn ψ', hψ'.flipGraphFn, by
      rw [← frameGraphLower_flipFrameMat, flipGraphFn_flipGraphFn]; exact hB_low,
    (gradSupNormOn_flipGraphFn ψ' R).trans_le hψ'_sup,
    (gradHolderSeminormOn_flipGraphFn γ ψ' R).trans_le hψ'_hld⟩

private lemma int_step_subset {α : Type*} (E : ℤ → Set α) {lo hi : ℤ}
    (h : ∀ k, lo ≤ k → k < hi → E (k + 1) ⊆ E k) {a b : ℤ} (ha : lo ≤ a) (hab : a ≤ b)
    (hb : b ≤ hi) : E b ⊆ E a := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, b = a + t := ⟨(b - a).toNat, by omega⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show a + ((t + 1 : ℕ) : ℤ) = a + (t : ℤ) + 1 by push_cast; ring]
    exact (h (a + t) (by omega) (by omega)).trans (ih (by omega) (by omega))

private lemma chain_pos_subset_of_le {n K : ℕ} {R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (D : CompositeChainDecomp R U U_sub) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (D.l : ℤ) + 1) :
    compositeExtendedFamily U U_sub (D.idx b) ⊆ compositeExtendedFamily U U_sub (D.idx a) :=
  int_step_subset (fun k ↦ compositeExtendedFamily U U_sub (D.idx k))
    (fun k hk1 hk2 ↦ (D.ssubset_pos k hk1 (by omega)).subset) ha hab hb

private lemma chain_neg_subset_of_le {n K : ℕ} {R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (D : CompositeChainDecomp R U U_sub) {a b : ℤ} (ha : -(D.m : ℤ) - 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 0) :
    compositeExtendedFamily U U_sub (D.idx a) ⊆ compositeExtendedFamily U U_sub (D.idx b) := by
  simpa using int_step_subset (fun k ↦ compositeExtendedFamily U U_sub (D.idx (-k)))
    (lo := 0) (hi := (D.m : ℤ) + 1) (fun k hk1 hk2 ↦ by
      simpa [neg_add_eq_sub] using (D.ssubset_neg (-k) (by omega) (by omega)).subset)
    (a := -b) (b := -a) (by omega) (by omega) (by omega)

/-! ### 3. Interior Composite $C^{1,\gamma}$ Slab Coordinates -/

/-- For `τ ∈ (0, 1]` and `R ∈ (0, radiusR0 n γ θ τ]`, if `(U, U_sub)` is a composite
`(C^{1,γ}, 80 * R, θ)`-domain containing `ball 0 R`, then there exist an oriented orthonormal
frame `V ∈ SO(n)`, nonnegative integers `m, l`, an injective index selection `compIdx` on
`[-m, l]`, and `C^{1,γ}` functions `φ_{-m}, ..., φ_{l+1}` on `ball 0 R` with `φ_{-m} = -R` and
`φ_{l+1} = R` stratifying `U ∩ ball 0 R` into slabs of gradient supremum norm at most `τ` and
gradient Hölder seminorm at most `288 * n * θ`, with vanishing tangential gradient at the origin
for the component containing `0` whenever no single component covers `ball 0 R`. -/
theorem composite_interior_slab_coords {n K : ℕ} {γ θ τ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ Ioc 0 1) (hR : R ∈ Ioc 0 (radiusR0 n γ θ τ))
    (hcomp : IsCompositeC1GammaDomain n γ (80 * R) θ U U_sub) (hsub : ball 0 R ⊆ U) :
    ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
    ∃ (m l : ℕ) (compIdx : ℤ → Fin (K + 1)) (φ : ℤ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      Set.InjOn compIdx (Icc (-(m : ℤ)) (l : ℤ)) ∧
      φ (-(m : ℤ)) = (fun _ ↦ -R) ∧ φ ((l : ℤ) + 1) = (fun _ ↦ R) ∧
      (∀ d ∈ Icc (-(m : ℤ)) ((l : ℤ) + 1), IsC1GammaOn γ (φ d) (ball 0 R)) ∧
      U ∩ ball 0 R =
        (⋃ d ∈ Icc (-(m : ℤ)) (l : ℤ), compositeComponent U U_sub (compIdx d)) ∩ ball 0 R ∧
      (∀ d ∈ Icc (-(m : ℤ)) (l : ℤ),
        {z ∈ ball 0 R |
          φ d (tailCoords (toFrameCoords V 0 z)) < headCoord (toFrameCoords V 0 z) ∧
          headCoord (toFrameCoords V 0 z) < φ (d + 1) (tailCoords (toFrameCoords V 0 z))} ⊆
          compositeComponent U U_sub (compIdx d) ∩ ball 0 R ∧
        compositeComponent U U_sub (compIdx d) ∩ ball 0 R ⊆
          {z ∈ ball 0 R |
            φ d (tailCoords (toFrameCoords V 0 z)) ≤ headCoord (toFrameCoords V 0 z) ∧
            headCoord (toFrameCoords V 0 z) ≤ φ (d + 1) (tailCoords (toFrameCoords V 0 z))}) ∧
      (∀ d ∈ Icc (-(m : ℤ)) (l : ℤ),
        gradSupNormOn (φ d) (ball 0 R) ≤ τ ∧
        gradHolderSeminormOn γ (φ d) (ball 0 R) ≤ 288 * (n : ℝ) * θ) ∧
      ((∀ j : Fin (K + 1), ¬ (ball 0 R ⊆ compositeComponent U U_sub j)) →
        ∃ k ∈ Icc (-(m : ℤ)) (l : ℤ),
          (0 : EuclideanSpace ℝ (Fin n)) ∈ compositeComponent U U_sub (compIdx k) ∧
          consCoords (n := n) (φ k 0) 0 ∈ ball 0 R ∧ tangentialGrad (φ k) 0 = 0) := by
  classical
  obtain ⟨hn0, hθ0, hR4, hR1⟩ := unpack_composite_scale hR hcomp
  have hR0 : 0 < R := hR.1
  have hnn_288 : 0 ≤ 288 * (n : ℝ) * θ := by positivity
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 R := mem_ball_self hR0
  obtain ⟨D₀⟩ := composite_chain_decomp hR4 hcomp ⟨0, hsub h0B, h0B⟩
  have hfr_empty : frontier U ∩ ball 0 R = ∅ := ext fun x ↦
    ⟨fun ⟨hx_fr, hxB⟩ ↦ hx_fr.2 (interior_maximal hsub isOpen_ball hxB), False.elim⟩
  rcases mem_iUnion₂.mp ((Set.ext_iff.mp D₀.cover_ball_eq 0).mp ⟨hsub h0B, h0B⟩).1 with
    ⟨k_init, ⟨hk_m, hk_l⟩, h0_Winit⟩
  obtain ⟨D, horient⟩ : ∃ D : CompositeChainDecomp R U U_sub, (D.m = 0 ∧ D.l = 0) ∨
      (∃ k₀ : ℤ, -(D.m : ℤ) < k₀ ∧ 0 ≤ k₀ ∧ k₀ ≤ D.l ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈ compositeComponent U U_sub (D.compIdx k₀)) := by
    rcases lt_trichotomy k_init 0 with hk_neg | rfl | hk_pos
    · exact ⟨D₀.symm hfr_empty, Or.inr ⟨-k_init, by omega, by omega,
        by rw [D₀.symm_l]; omega, by simpa using h0_Winit⟩⟩
    · by_cases hm : 1 ≤ D₀.m
      · exact ⟨D₀, Or.inr ⟨0, by omega, le_rfl, by omega, h0_Winit⟩⟩
      · by_cases hl : 1 ≤ D₀.l
        · exact ⟨D₀.symm hfr_empty, Or.inr ⟨0, by rw [D₀.symm_m]; omega, le_rfl,
            by omega, by simpa using h0_Winit⟩⟩
        · exact ⟨D₀, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨D₀, Or.inr ⟨k_init, by omega, by omega, hk_l, h0_Winit⟩⟩
  have hcover : U ∩ ball 0 R = (⋃ d ∈ Icc (-(D.m : ℤ)) (D.l : ℤ),
      compositeComponent U U_sub (D.compIdx d)) ∩ ball 0 R := by
    simpa [mem_Icc] using D.cover_ball_eq
  rcases horient with ⟨hm0, hl0⟩ | ⟨k₀, hk₀_lo, hk₀_nonneg, hk₀_hi, h0_Wk₀⟩
  · let φ : ℤ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
      fun d ↦ if d = 0 then (fun _ ↦ -R) else (fun _ ↦ R)
    have hφ_neg : φ (-(D.m : ℤ)) = fun _ ↦ -R := by simp [φ, hm0]
    have hφ_pos : φ ((D.l : ℤ) + 1) = fun _ ↦ R := by simp [φ, hl0]
    refine ⟨1, one_mem _, D.m, D.l, D.compIdx, φ, D.injOn_compIdx, hφ_neg, hφ_pos,
      fun _ _ ↦ by dsimp [φ]; split_ifs <;> exact isC1GammaOn_const γ R _, hcover,
      interior_slab_inclusions_of_chain_graphs D hsub (one_mem _) φ hφ_neg hφ_pos
        (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega), ?_, fun hnot ↦ ?_⟩
    · rintro d ⟨hdm, hdl⟩; rw [show d = 0 by omega]; simp only [φ, ↓reduceIte]
      exact gradBounds_const hτ.1.le hnn_288
    · refine False.elim (hnot (D.compIdx 0) fun x hxB ↦ ?_)
      rcases mem_iUnion₂.mp ((Set.ext_iff.mp D.cover_ball_eq x).mp ⟨hsub hxB, hxB⟩).1 with
        ⟨d, ⟨hdm, hdl⟩, hxd⟩
      rwa [show d = 0 by omega] at hxd
  · let A : Set (EuclideanSpace ℝ (Fin n)) :=
      if k₀ = 0 then (closure (compositeExtendedFamily U U_sub (D.idx (-1))))ᶜ
      else compositeExtendedFamily U U_sub (D.idx k₀)
    obtain ⟨hA_dom, hfrA⟩ :
        IsC1GammaDomain n γ (80 * R) θ A ∧ (frontier A ∩ ball 0 R).Nonempty := by
      by_cases hk0 : k₀ = 0
      · simp only [A, hk0, ↓reduceIte]
        have hdom := isC1GammaDomain_chain_member hcomp D (d := -1) (by omega) (by omega)
        exact ⟨hdom.compl_closure, hdom.frontier_compl_closure_eq.symm ▸
          frontier_nonempty_of_active hR0 (D.neg_active (-1) (by omega) le_rfl)⟩
      · simp only [A, hk0, ↓reduceIte]
        exact ⟨isC1GammaDomain_chain_member hcomp D (by omega) hk₀_hi,
          frontier_nonempty_of_active hR0 (D.pos_active k₀ (by omega) hk₀_hi)⟩
    obtain ⟨V, hV, φ_a, hφ_a, hA_eq, hφ_a0, hφ_ag0, hφ_asup, hφ_ahld18, _, _⟩ :=
      exists_tangentFrame_c1Gamma_graph hτ hR1
        (hA_dom.mono_radius (by positivity) (by linarith)) hfrA
    have hφ_ahld : gradHolderSeminormOn γ φ_a (ball 0 R) ≤ 288 * (n : ℝ) * θ :=
      hφ_ahld18.trans (by nlinarith [hθ0, Nat.cast_nonneg (α := ℝ) n])
    have hex_pos : ∀ d : ℤ, 1 ≤ d → d ≤ D.l → d ≠ k₀ →
        ∃ ψ, HasGraphEst γ θ τ R (frameGraphUpper V 0 ψ R)
          (compositeExtendedFamily U U_sub (D.idx d)) ψ := fun d hd1 hdl hdk ↦ by
      have hEd_dom := isC1GammaDomain_chain_member hcomp D (by omega) hdl
      have hEd_fr := frontier_nonempty_of_active hR0 (D.pos_active d hd1 hdl)
      rcases lt_or_gt_of_ne hdk with hlt | hgt
      · have hk0_ne : k₀ ≠ 0 := by omega
        have hsub_AE : A ⊆ compositeExtendedFamily U U_sub (D.idx d) := by
          simp only [A, hk0_ne, ↓reduceIte]
          exact chain_pos_subset_of_le D (by omega) hlt.le (by omega)
        obtain ⟨ψ, hψ, hlow, _, hsup, _, hhld⟩ :=
          exists_disjoint_c1Gamma_subgraph_in_frame hτ hR4 hV hA_dom hEd_dom.compl_closure
            (Set.disjoint_right.mpr fun _ hxE' hxA ↦ hxE' (subset_closure (hsub_AE hxA)))
            (by rwa [hEd_dom.frontier_compl_closure_eq]) hφ_a hA_eq hφ_a0 hφ_ag0 hφ_ahld18
        exact ⟨ψ, hψ, hEd_dom.inter_ball_eq_frameGraphUpper_of_compl_closure hV.1
          ((isC1GammaOn_def _ _ _).mp hψ).1.continuousOn hlow, hsup, hhld⟩
      · refine exists_epigraph_of_subset_anchor hτ hR4 hV hA_dom hEd_dom ?_ hEd_fr
          hφ_a hA_eq hφ_a0 hφ_ag0 hφ_ahld18
        by_cases hk0 : k₀ = 0
        · simp only [A, hk0, ↓reduceIte]; intro x hxd hx_cl
          rcases Metric.isOpen_iff.mp
              (isC1GammaDomain_chain_member hcomp D (d := 1) (by omega) (by omega)).isOpen x
              (chain_pos_subset_of_le D (by omega) hd1 (by omega) hxd) with ⟨ε, hε, hball1⟩
          obtain ⟨q, hq_1, hqd⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
          exact D.disjoint_pos_neg.le_bot ⟨hball1 (by simpa [dist_comm] using hqd), hq_1⟩
        · simp only [A, hk0, ↓reduceIte]
          exact chain_pos_subset_of_le D (by omega) hgt.le (by omega)
    have hex_neg : ∀ j : ℤ, -(D.m : ℤ) ≤ j → j ≤ -1 → j + 1 ≠ k₀ →
        ∃ ψ, HasGraphEst γ θ τ R (frameGraphLower V 0 ψ R)
          (compositeExtendedFamily U U_sub (D.idx j)) ψ := fun j hjm hj1 _ ↦ by
      have hdisj_AE : Disjoint A (compositeExtendedFamily U U_sub (D.idx j)) := by
        by_cases hk0 : k₀ = 0
        · simp only [A, hk0, ↓reduceIte]; exact Set.disjoint_left.mpr fun _ hxA hxEj ↦
            hxA (subset_closure (chain_neg_subset_of_le D (by omega) hj1 (by omega) hxEj))
        · simp only [A, hk0, ↓reduceIte]; exact D.disjoint_pos_neg.mono
            (chain_pos_subset_of_le D (by omega) (by omega) (by omega))
            (chain_neg_subset_of_le D (by omega) hj1 (by omega))
      obtain ⟨ψ, hψ, hlow, _, hsup, _, hhld⟩ :=
        exists_disjoint_c1Gamma_subgraph_in_frame hτ hR4 hV hA_dom
          (isC1GammaDomain_chain_member hcomp D hjm (by omega)) hdisj_AE
          (frontier_nonempty_of_active hR0 (D.neg_active j hjm hj1))
          hφ_a hA_eq hφ_a0 hφ_ag0 hφ_ahld18
      exact ⟨ψ, hψ, hlow, hsup, hhld⟩
    let φ : ℤ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun d ↦
      if d = -(D.m : ℤ) then (fun _ ↦ -R) else if hdk : d = k₀ then φ_a
      else if hneg : -(D.m : ℤ) ≤ d - 1 ∧ d - 1 ≤ -1 then
        (hex_neg (d - 1) hneg.1 hneg.2 (by omega)).choose
      else if hpos : 1 ≤ d ∧ d ≤ (D.l : ℤ) then (hex_pos d hpos.1 hpos.2 hdk).choose
      else (fun _ ↦ R)
    have hφ_neg_end : φ (-(D.m : ℤ)) = fun _ ↦ -R := by simp [φ]
    have hφ_pos_end : φ ((D.l : ℤ) + 1) = fun _ ↦ R := by
      dsimp only [φ]; split_ifs <;> first | rfl | exfalso; omega
    have hφ_k₀ : φ k₀ = φ_a := by dsimp only [φ]; split_ifs <;> first | rfl | exfalso; omega
    have hpos_branch : ∀ d : ℤ, 1 ≤ d → d ≤ D.l →
        HasGraphEst γ θ τ R (frameGraphUpper V 0 (φ d) R)
          (compositeExtendedFamily U U_sub (D.idx d)) (φ d) := fun d hd1 hdl ↦ by
      by_cases hdk : d = k₀
      · subst hdk; rw [hφ_k₀]; have hk0_ne : d ≠ 0 := by omega
        exact ⟨hφ_a, by simpa [A, hk0_ne] using hA_eq, hφ_asup, hφ_ahld⟩
      · have hφd : φ d = (hex_pos d hd1 hdl hdk).choose := by
          dsimp only [φ]; split_ifs <;> first | rfl | exfalso; omega
        rw [hφd]; exact (hex_pos d hd1 hdl hdk).choose_spec
    have hneg_branch : ∀ j : ℤ, -(D.m : ℤ) ≤ j → j ≤ -1 →
        HasGraphEst γ θ τ R (frameGraphLower V 0 (φ (j + 1)) R)
          (compositeExtendedFamily U U_sub (D.idx j)) (φ (j + 1)) := fun j hjm hj1 ↦ by
      by_cases hjk : j + 1 = k₀
      · have hk0 : k₀ = 0 := by omega
        have hj_1 : j = -1 := by omega
        subst hk0; subst hj_1; rw [show (-1 : ℤ) + 1 = 0 by ring, hφ_k₀]
        have h_1_dom := isC1GammaDomain_chain_member hcomp D (d := -1) (by omega) (by omega)
        rcases (isC1GammaDomain_def _ _ _ _ _).mp h_1_dom with ⟨hn2, _, _, _, _⟩
        have hW_eq := h_1_dom.inter_ball_eq_frameGraphUpper_of_compl_closure
          (Submonoid.mul_mem _ (flipFrameMat_mem_specialOrthogonalGroup hn2) hV).1
          ((isC1GammaOn_def _ _ _).mp hφ_a.flipGraphFn).1.continuousOn
          (by rw [frameGraphLower_flipFrameMat]; simpa [A] using hA_eq)
        rw [frameGraphUpper_flipFrameMat] at hW_eq; exact ⟨hφ_a, hW_eq, hφ_asup, hφ_ahld⟩
      · have h1 : -(D.m : ℤ) ≤ j + 1 - 1 := by omega
        have h2 : j + 1 - 1 ≤ -1 := by omega
        have h3 : j + 1 - 1 + 1 ≠ k₀ := by omega
        have hφd : φ (j + 1) = (hex_neg (j + 1 - 1) h1 h2 h3).choose := by
          dsimp only [φ]; split_ifs <;> first | rfl | exfalso; omega
        obtain ⟨g1, g2, g3, g4⟩ := (hex_neg (j + 1 - 1) h1 h2 h3).choose_spec
        rw [← hφd] at g1 g2 g3 g4; rw [add_sub_cancel_right] at g2; exact ⟨g1, g2, g3, g4⟩
    have hreg_le_l : ∀ d : ℤ, -(D.m : ℤ) ≤ d → d ≤ D.l →
        IsC1GammaOn γ (φ d) (ball 0 R) ∧ gradSupNormOn (φ d) (ball 0 R) ≤ τ ∧
        gradHolderSeminormOn γ (φ d) (ball 0 R) ≤ 288 * (n : ℝ) * θ := fun d hdm hdl ↦ by
      rcases eq_or_lt_of_le hdm with rfl | _
      · rw [hφ_neg_end]; exact ⟨isC1GammaOn_const γ R (-R), gradBounds_const hτ.1.le hnn_288⟩
      · by_cases hd0 : d ≤ 0
        · obtain ⟨h1, _, h3, h4⟩ := hneg_branch (d - 1) (by omega) (by omega)
          rw [sub_add_cancel] at h1 h3 h4; exact ⟨h1, h3, h4⟩
        · obtain ⟨h1, _, h3, h4⟩ := hpos_branch d (by omega) hdl; exact ⟨h1, h3, h4⟩
    refine ⟨V, hV, D.m, D.l, D.compIdx, φ, D.injOn_compIdx, hφ_neg_end, hφ_pos_end,
      fun d ⟨hdm, hdl1⟩ ↦ (eq_or_lt_of_le hdl1).elim
        (fun h ↦ by rw [h, hφ_pos_end]; exact isC1GammaOn_const γ R R)
        (fun _ ↦ (hreg_le_l d hdm (by omega)).1), hcover,
      interior_slab_inclusions_of_chain_graphs D hsub hV.1 φ hφ_neg_end hφ_pos_end
        (fun d hd1 hdl ↦ (hpos_branch d hd1 hdl).2.1)
        (fun j hjm hj1 ↦ (hneg_branch j hjm hj1).2.1),
      fun d hd ↦ (hreg_le_l d hd.1 hd.2).2,
      fun _ ↦ ⟨k₀, ⟨hk₀_lo.le, hk₀_hi⟩, h0_Wk₀, ?_, by rw [hφ_k₀]; exact hφ_ag0⟩⟩
    rw [hφ_k₀, mem_ball_zero_iff]
    have hsq : ‖consCoords (n := n) (φ_a 0) 0‖ ^ 2 = |φ_a 0| ^ 2 := by
      rw [norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords hn0,
        tailCoords_consCoords, norm_zero, sq_abs]; ring
    rwa [(sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq]

/-! ### 4. Boundary Composite $C^{1,\gamma}$ Slab Coordinates -/

/-- For `τ ∈ (0, 1]` and `R ∈ (0, radiusR0 n γ θ τ]`, if `(U, U_sub)` is a composite
`(C^{1,γ}, 80 * R, θ)`-domain with `0 ∈ frontier U`, then there exist an oriented orthonormal
frame `V ∈ SO(n)`, `l : ℕ`, an injective index selection `compIdx` on `[0, l]`, and `C^{1,γ}`
functions `φ_0, ..., φ_{l+1}` on `ball 0 R` with `φ_{l+1} = R`, `φ_0 0 = 0`, and
`tangentialGrad (φ 0) 0 = 0` stratifying `U ∩ ball 0 R` into slabs of gradient supremum norm at
most `τ` and gradient Hölder seminorm at most `288 * n * θ`. -/
theorem composite_boundary_slab_coords {n K : ℕ} {γ θ τ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ Ioc 0 1) (hR : R ∈ Ioc 0 (radiusR0 n γ θ τ))
    (hcomp : IsCompositeC1GammaDomain n γ (80 * R) θ U U_sub)
    (h0_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier U) :
    ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
    ∃ (l : ℕ) (compIdx : ℕ → Fin (K + 1)) (φ : ℕ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      Set.InjOn compIdx (Icc 0 l) ∧ φ (l + 1) = (fun _ ↦ R) ∧
      (∀ d ≤ l + 1, IsC1GammaOn γ (φ d) (ball 0 R)) ∧
      U ∩ ball 0 R = (⋃ d ≤ l, compositeComponent U U_sub (compIdx d)) ∩ ball 0 R ∧
      (∀ d ≤ l,
        {z ∈ ball 0 R |
          φ d (tailCoords (toFrameCoords V 0 z)) < headCoord (toFrameCoords V 0 z) ∧
          headCoord (toFrameCoords V 0 z) < φ (d + 1) (tailCoords (toFrameCoords V 0 z))} ⊆
          compositeComponent U U_sub (compIdx d) ∩ ball 0 R ∧
        compositeComponent U U_sub (compIdx d) ∩ ball 0 R ⊆
          {z ∈ ball 0 R |
            φ d (tailCoords (toFrameCoords V 0 z)) ≤ headCoord (toFrameCoords V 0 z) ∧
            headCoord (toFrameCoords V 0 z) ≤ φ (d + 1) (tailCoords (toFrameCoords V 0 z))}) ∧
      (∀ d ≤ l,
        gradSupNormOn (φ d) (ball 0 R) ≤ τ ∧
        gradHolderSeminormOn γ (φ d) (ball 0 R) ≤ 288 * (n : ℝ) * θ) ∧
      φ 0 0 = 0 ∧ tangentialGrad (φ 0) 0 = 0 := by
  classical
  obtain ⟨_, hθ0, hR4, hR1⟩ := unpack_composite_scale hR hcomp
  have hR0 : 0 < R := hR.1
  obtain ⟨q, hqU, hqd⟩ := Metric.mem_closure_iff.mp h0_fr.1 R hR0
  obtain ⟨D⟩ := composite_chain_decomp hR4 hcomp
    ⟨q, hqU, by simpa [mem_ball, dist_comm] using hqd⟩
  have hm0 : D.m = 0 := D.m_eq_zero_of_frontier ⟨0, h0_fr, mem_ball_self hR0⟩
  have h0_fr_E0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      frontier (compositeExtendedFamily U U_sub (D.idx 0)) := by
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h0_int ↦ h0_fr.2 ?_⟩
    · obtain ⟨z, hzU, hzd⟩ := Metric.mem_closure_iff.mp h0_fr.1 (min ε R) (lt_min hε hR0)
      have hzB : z ∈ ball 0 R := by
        rw [mem_ball, dist_comm]; exact hzd.trans_le (min_le_right _ _)
      exact ⟨z, ((Set.ext_iff.mp D.top_inter_ball_eq z).mp ⟨hzU, hzB⟩).1,
        hzd.trans_le (min_le_left _ _)⟩
    · have hsub : interior (compositeExtendedFamily U U_sub (D.idx 0)) ∩ ball 0 R ⊆ U :=
        fun x hx ↦ ((Set.ext_iff.mp D.top_inter_ball_eq x).mpr ⟨interior_subset hx.1, hx.2⟩).1
      exact interior_maximal hsub (isOpen_interior.inter isOpen_ball) ⟨h0_int, mem_ball_self hR0⟩
  have hE0_dom := isC1GammaDomain_chain_member hcomp D (d := 0) (by omega) (by omega)
  obtain ⟨V, hV, φ0, hφ0, hE0_eq, hφ0_0_lt, hφ0_grad0, hφ0_sup, hφ0_hld18, hφ0_zero_fn, _⟩ :=
    exists_tangentFrame_c1Gamma_graph hτ hR1
      (hE0_dom.mono_radius (by positivity) (by linarith)) ⟨0, h0_fr_E0, mem_ball_self hR0⟩
  have hφ0_hld : gradHolderSeminormOn γ φ0 (ball 0 R) ≤ 288 * (n : ℝ) * θ :=
    hφ0_hld18.trans (by nlinarith [hθ0, Nat.cast_nonneg (α := ℝ) n])
  have hex_pos : ∀ d : ℕ, 1 ≤ d → d ≤ D.l →
      ∃ ψ, HasGraphEst γ θ τ R (frameGraphUpper V 0 ψ R)
        (compositeExtendedFamily U U_sub (D.idx (d : ℤ))) ψ := fun d hd1 hdl ↦
    have hdlZ : (d : ℤ) ≤ D.l := by exact_mod_cast hdl
    exists_epigraph_of_subset_anchor hτ hR4 hV hE0_dom
      (isC1GammaDomain_chain_member hcomp D (by omega) hdlZ)
      (chain_pos_subset_of_le D le_rfl (Nat.cast_nonneg d) (by omega))
      (frontier_nonempty_of_active hR0 (D.pos_active (d : ℤ) (by exact_mod_cast hd1) hdlZ))
      hφ0 hE0_eq hφ0_0_lt hφ0_grad0 hφ0_hld18
  let compIdx : ℕ → Fin (K + 1) := fun d ↦ D.compIdx (d : ℤ)
  let φ : ℕ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun d ↦ if d = 0 then φ0
    else if hd : 1 ≤ d ∧ d ≤ D.l then (hex_pos d hd.1 hd.2).choose else (fun _ ↦ R)
  have hφ_zero_eq : φ 0 = φ0 := by simp [φ]
  have hφ_end_eq : φ (D.l + 1) = fun _ ↦ R := by
    dsimp only [φ]; split_ifs <;> first | rfl | exfalso; omega
  have hpos_branch : ∀ d ≤ D.l, HasGraphEst γ θ τ R (frameGraphUpper V 0 (φ d) R)
      (compositeExtendedFamily U U_sub (D.idx (d : ℤ))) (φ d) := fun d hd ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
    · rw [hφ_zero_eq]; exact ⟨hφ0, hE0_eq, hφ0_sup, hφ0_hld⟩
    · have hφd : φ d = (hex_pos d hd_pos hd).choose := by
        dsimp only [φ]; split_ifs <;> first | rfl | exfalso; omega
      rw [hφd]; exact (hex_pos d hd_pos hd).choose_spec
  have hpos_all : ∀ d ≤ D.l + 1,
      compositeExtendedFamily U U_sub (D.idx (d : ℤ)) ∩ ball 0 R = frameGraphUpper V 0 (φ d) R :=
    fun d hd ↦ (eq_or_lt_of_le hd).elim (fun h ↦ by
      rw [h, Nat.cast_add, Nat.cast_one, D.idx_pos_end, compositeExtendedFamily_last, empty_inter,
        hφ_end_eq, frameGraphUpper_const_radius hV.1]) (fun _ ↦ (hpos_branch d (by omega)).2.1)
  refine ⟨V, hV, D.l, compIdx, φ, fun a ha b hb heq ↦ Nat.cast_injective (D.injOn_compIdx
      ⟨by simp [hm0], by exact_mod_cast ha.2⟩ ⟨by simp [hm0], by exact_mod_cast hb.2⟩ heq),
    hφ_end_eq, fun d hd ↦ (eq_or_lt_of_le hd).elim
      (fun h ↦ by rw [h, hφ_end_eq]; exact isC1GammaOn_const γ R R)
      (fun _ ↦ (hpos_branch d (by omega)).1), ?_, ?_, fun d hd ↦ (hpos_branch d hd).2.2,
    by rw [hφ_zero_eq, hφ0_zero_fn h0_fr_E0], by rw [hφ_zero_eq, hφ0_grad0]⟩
  · rw [D.cover_ball_eq]; congr 1; ext x; constructor
    · rintro ⟨_, ⟨d, rfl⟩, _, ⟨⟨hdm, hdl⟩, rfl⟩, hx⟩
      exact mem_iUnion₂.mpr ⟨d.toNat, by omega,
        by simpa [compIdx, Int.toNat_of_nonneg (by omega : 0 ≤ d)] using hx⟩
    · rintro ⟨_, ⟨d, rfl⟩, _, ⟨hdl, rfl⟩, hx⟩
      exact mem_iUnion₂.mpr ⟨(d : ℤ), ⟨by simp [hm0], by exact_mod_cast hdl⟩, hx⟩
  · intro d hd
    refine upper_sdiff_slab_inclusions ?_ (hpos_all d (by omega)) (hpos_all (d + 1) (by omega))
    rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
    · have h_1 : compositeExtendedFamily U U_sub (D.idx (-1)) = ∅ := by
        rw [show (-1 : ℤ) = -(D.m : ℤ) - 1 by simp [hm0], D.idx_neg_end,
          compositeExtendedFamily_last]
      simpa [compIdx, h_1] using D.component_zero_inter_ball_eq
    · simpa [compIdx, Nat.cast_add, Nat.cast_one] using
        D.component_pos_inter_ball_eq (by exact_mod_cast hd_pos) (by exact_mod_cast hd)

/-! ### 5. Almost-Everywhere Piecewise Slab Coefficient Representation -/

private lemma isOpen_frameGraphLower_of_continuousOn {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    (hφ : ContinuousOn φ (ball 0 R)) : IsOpen (frameGraphLower V 0 φ R) := by
  have hnegV : -V ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff] at hV ⊢; simpa using hV
  suffices frameGraphLower V 0 φ R = frameGraphUpper (-V) 0 (fun x' ↦ -φ (-x')) R by
    rw [this]; exact isOpen_frameGraphUpper hnegV 0
      ((hφ.comp continuous_neg.continuousOn fun _ hx' ↦ by simpa using hx').neg)
  ext z; rw [frameGraphLower_def, frameGraphUpper_def]; simp only [mem_sep_iff]
  have htf : toFrameCoords (-V) 0 z = -toFrameCoords V 0 z := by
    ext k; simp [toFrameCoords_def, Matrix.neg_mulVec]
  rw [htf, headCoord_neg, tailCoords_neg, neg_neg, neg_lt_neg_iff]

private lemma volume_frameGraphEq_eq_zero {n : ℕ} (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    (hφ : ContinuousOn φ (ball 0 R)) : volume (frameGraphEq V 0 φ R) = 0 := by
  have hmeas : MeasurableSet (frameGraphEq V 0 φ R) := by
    suffices frameGraphEq V 0 φ R = ball 0 R \ (frameGraphUpper V 0 φ R ∪ frameGraphLower V 0 φ R)
      by rw [this]; exact isOpen_ball.measurableSet.diff ((isOpen_frameGraphUpper hV 0 hφ).union
        (isOpen_frameGraphLower_of_continuousOn hV hφ)).measurableSet
    ext z; rw [frameGraphEq_def, frameGraphUpper_def, frameGraphLower_def]
    simp only [mem_sep_iff, Set.mem_sdiff, mem_union]
    exact ⟨fun ⟨hzB, heq⟩ ↦ ⟨hzB, not_or.mpr ⟨fun h ↦ h.2.ne' heq, fun h ↦ h.2.ne heq⟩⟩,
      fun ⟨hzB, hnot⟩ ↦ ⟨hzB, le_antisymm (not_lt.mp fun h ↦ hnot (Or.inl ⟨hzB, h⟩))
        (not_lt.mp fun h ↦ hnot (Or.inr ⟨hzB, h⟩))⟩⟩
  rw [TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero (frameFirstVec V)
    (norm_frameFirstVec_of_mem_orthogonalGroup hV hn) hmeas.nullMeasurableSet]
  refine Filter.Eventually.of_forall fun y ↦ measure_mono_null (fun t ht ↦ ?_)
    (Real.volume_singleton
      (a := φ (tailCoords (toFrameCoords V 0 (y : EuclideanSpace ℝ (Fin n))))))
  change (y : EuclideanSpace ℝ (Fin n)) + t • frameFirstVec V ∈ frameGraphEq V 0 φ R at ht
  rw [frameGraphEq_def, mem_sep_iff] at ht
  have hy0 : headCoord (toFrameCoords V 0 (y : EuclideanSpace ℝ (Fin n))) = 0 := by
    rw [headCoord_toFrameCoords, sub_zero, real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
  obtain ⟨hhead, htail⟩ := toFrameCoords_add_smul_frameFirstVec hn hV 0 y t
  rw [hhead, hy0, zero_add, htail] at ht; exact ht.2

/-- Almost-everywhere piecewise slab representation of material coefficients: if pairwise disjoint
components `W : Fin (K + 1) → Set ℝⁿ` cover `U ∩ ball 0 R` along an injective chain selection
`compIdx` on `[-m, l]` and satisfy the two-sided slab inclusions with respect to `V ∈ O(n)`
(`0 < n`) and continuous functions `φ_{-m}, ..., φ_{l+1}` on `ball 0 R`, then
`∑ j, (W j).indicator (a j)` agrees almost everywhere on `U ∩ ball 0 R` with the sum of half-open
slab indicators `{w ∈ ball 0 R | φ d y' < y¹ ≤ φ (d + 1) y'}.indicator (a (compIdx d))`. -/
theorem slab_piecewise_coeff_ae_eq {n K : ℕ} (hn : 0 < n) {R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n))}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {m l : ℕ} {compIdx : ℤ → Fin (K + 1)} (hinj : Set.InjOn compIdx (Icc (-(m : ℤ)) (l : ℤ)))
    {φ : ℤ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ_cont : ∀ d ∈ Icc (-(m : ℤ)) ((l : ℤ) + 1), ContinuousOn (φ d) (ball 0 R))
    (hcover : U ∩ ball 0 R = (⋃ d ∈ Icc (-(m : ℤ)) (l : ℤ), W (compIdx d)) ∩ ball 0 R)
    (hslab : ∀ d ∈ Icc (-(m : ℤ)) (l : ℤ),
      {z ∈ ball 0 R |
        φ d (tailCoords (toFrameCoords V 0 z)) < headCoord (toFrameCoords V 0 z) ∧
        headCoord (toFrameCoords V 0 z) < φ (d + 1) (tailCoords (toFrameCoords V 0 z))} ⊆
        W (compIdx d) ∩ ball 0 R ∧
      W (compIdx d) ∩ ball 0 R ⊆
        {z ∈ ball 0 R |
          φ d (tailCoords (toFrameCoords V 0 z)) ≤ headCoord (toFrameCoords V 0 z) ∧
          headCoord (toFrameCoords V 0 z) ≤ φ (d + 1) (tailCoords (toFrameCoords V 0 z))})
    {E : Type*} [AddCommMonoid E] (a : Fin (K + 1) → EuclideanSpace ℝ (Fin n) → E) :
    ∀ᵐ z ∂volume.restrict (U ∩ ball 0 R), (∑ j : Fin (K + 1), (W j).indicator (a j) z) =
      ∑ d ∈ Finset.Icc (-(m : ℤ)) (l : ℤ),
        {w ∈ ball 0 R | φ d (tailCoords (toFrameCoords V 0 w)) < headCoord (toFrameCoords V 0 w) ∧
          headCoord (toFrameCoords V 0 w) ≤
            φ (d + 1) (tailCoords (toFrameCoords V 0 w))}.indicator (a (compIdx d)) z := by
  classical
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (l : ℤ)
  let J : Finset ℤ := Finset.Icc (-(m : ℤ)) ((l : ℤ) + 1)
  let G : Set (EuclideanSpace ℝ (Fin n)) := ⋃ d ∈ J, frameGraphEq V 0 (φ d) R
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ d ∈ I, (frameGraphUpper V 0 (φ d) R ∩ frameGraphLower V 0 (φ (d + 1)) R)
  have hG_null : volume G = 0 :=
    (MeasureTheory.measure_biUnion_null_iff J.countable_toSet).mpr fun d hd ↦
      volume_frameGraphEq_eq_zero hn hV (hφ_cont d (Finset.mem_Icc.mp hd))
  have hS_open : IsOpen S := isOpen_biUnion fun d hd ↦ by
    rcases Finset.mem_Icc.mp hd with ⟨hdm, hdl⟩
    exact (isOpen_frameGraphUpper hV 0 (hφ_cont d ⟨hdm, by omega⟩)).inter
      (isOpen_frameGraphLower_of_continuousOn hV (hφ_cont (d + 1) ⟨by omega, by omega⟩))
  have hae_good : ∀ᵐ z ∂volume.restrict (U ∩ ball 0 R), z ∈ S ∧ z ∉ G := by
    rw [eventually_iff, MeasureTheory.mem_ae_iff]
    have hcompl : {z | z ∈ S ∧ z ∉ G}ᶜ = Sᶜ ∪ G := by
      ext z; change ¬ (z ∈ S ∧ z ∉ G) ↔ z ∈ Sᶜ ∪ G; rw [mem_union, mem_compl_iff]; tauto
    rw [hcompl, (Measure.restrict_apply_eq_zero
      (hS_open.isClosed_compl.measurableSet.nullMeasurableSet.union (.of_null hG_null))).mpr]
    refine measure_mono_null (fun z ⟨hz_bad, hzU⟩ ↦ hz_bad.elim (fun hz_nS ↦ ?_) id) hG_null
    rcases mem_iUnion₂.mp ((Set.ext_iff.mp hcover z).mp hzU).1 with ⟨d, ⟨hdm, hdl⟩, hzd⟩
    obtain ⟨hzB, hle1, hle2⟩ := (hslab d ⟨hdm, hdl⟩).2 ⟨hzd, hzU.2⟩
    rcases eq_or_lt_of_le hle1 with heq1 | hlt1
    · exact mem_iUnion₂.mpr ⟨d, Finset.mem_Icc.mpr ⟨hdm, by omega⟩, by
        rw [frameGraphEq_def, mem_sep_iff]; exact ⟨hzB, heq1.symm⟩⟩
    · rcases eq_or_lt_of_le hle2 with heq2 | hlt2
      · exact mem_iUnion₂.mpr ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
          rw [frameGraphEq_def, mem_sep_iff]; exact ⟨hzB, heq2⟩⟩
      · refine False.elim (hz_nS (mem_iUnion₂.mpr ⟨d, Finset.mem_Icc.mpr ⟨hdm, hdl⟩, ?_, ?_⟩))
        · rw [frameGraphUpper_def, mem_sep_iff]; exact ⟨hzB, hlt1⟩
        · rw [frameGraphLower_def, mem_sep_iff]; exact ⟨hzB, hlt2⟩
  filter_upwards [hae_good] with z ⟨hzS, hz_notG⟩
  rcases mem_iUnion₂.mp hzS with ⟨d₀, hd₀I, hzd₀U, hzd₀L⟩
  rw [frameGraphUpper_def, mem_sep_iff] at hzd₀U; rw [frameGraphLower_def, mem_sep_iff] at hzd₀L
  have hzd₀ : z ∈ W (compIdx d₀) :=
    ((hslab d₀ (Finset.mem_Icc.mp hd₀I)).1 ⟨hzd₀U.1, hzd₀U.2, hzd₀L.2⟩).1
  let f : Fin (K + 1) → E := fun j ↦ (W j).indicator (a j) z
  have hsum_univ : (∑ j : Fin (K + 1), f j) = ∑ j ∈ I.image compIdx, f j :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦
      Set.indicator_of_notMem (fun hzj ↦ (hdisj fun heq ↦
        hj_not (heq ▸ Finset.mem_image_of_mem compIdx hd₀I)).le_bot ⟨hzj, hzd₀⟩) (a j)).symm
  change (∑ j : Fin (K + 1), f j) = _
  rw [hsum_univ, Finset.sum_image fun _ hd₁ _ hd₂ heq ↦
    hinj (Finset.mem_Icc.mp hd₁) (Finset.mem_Icc.mp hd₂) heq]
  refine Finset.sum_congr rfl fun d hdI ↦ Set.indicator_eq_indicator ?_ rfl
  rcases Finset.mem_Icc.mp hdI with ⟨hdm, hdl⟩
  have hne : ∀ k ∈ J, headCoord (toFrameCoords V 0 z) ≠ φ k (tailCoords (toFrameCoords V 0 z)) :=
    fun k hk heq ↦ hz_notG (mem_iUnion₂.mpr ⟨k, hk, by
      rw [frameGraphEq_def, mem_sep_iff]; exact ⟨hzd₀U.1, heq⟩⟩)
  exact ⟨fun hzW ↦ let ⟨hzB, hle1, hle2⟩ := (hslab d ⟨hdm, hdl⟩).2 ⟨hzW, hzd₀U.1⟩
      ⟨hzB, lt_of_le_of_ne hle1 (hne d (Finset.mem_Icc.mpr ⟨hdm, by omega⟩)).symm, hle2⟩,
    fun ⟨hzB, hlt1, hle2⟩ ↦ ((hslab d ⟨hdm, hdl⟩).1
      ⟨hzB, hlt1, lt_of_le_of_ne hle2 (hne (d + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))⟩).1⟩

end Papers.arxiv_2206_08291
