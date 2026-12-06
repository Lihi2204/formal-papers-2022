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

public import Papers.arxiv_2206_08291.MainTheorems
public import Papers.arxiv_2206_08291.ConcentricCounterexamples

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Piecewise $C^{1,\gamma'}$ Regularity on Composite $C^{1,\gamma}$-Domains

This module bridges the interior composite $C^{1,\gamma}$ slab-coordinate theorem of Kim and Shin
(`arXiv:2206.08291v1`) to `EllipticPDE.IsLocallyStratifiedC1Gamma`, establishes piecewise
$C^{1,\gamma'}$ and interior $L^\infty$ gradient estimates for divergence-form elliptic systems on
composite $(C^{1,\gamma}, 80R, \theta)$-domains via
`PaperLib.EllipticPDE.liNirenberg_piecewise_c1Holder` (Y. Y. Li and L. Nirenberg,
*Comm. Pure Appl. Math.* **56** (2003), 892–925, Theorem 1.1), and proves joint intended-domain
non-vacuity witnesses on curved planar disk inclusions in $\mathbb{R}^2$.

The geometric stratification bridge, Borel measurability lemmas, and geometric non-vacuity
witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
while the PDE regularity corollaries and `nonvacuous_composite_piecewise_c1Holder_curved_inclusion`
invoke the curated `PaperLib` megatheorem `PaperLib.EllipticPDE.liNirenberg_piecewise_c1Holder`.

## Main declarations

* `Papers.arxiv_2206_08291.IsCompositeC1GammaDomain.isLocallyStratifiedC1Gamma`: every composite
  $(C^{1,\gamma}, 80R, \theta)$-domain with $R \in (0, R_0(n, \gamma, \theta, 1)]$ satisfies
  `EllipticPDE.IsLocallyStratifiedC1Gamma γ R (288 * n * θ) U (compositeComponent U U_sub)`.
* `Papers.arxiv_2206_08291.measurableSet_compositeComponent`,
  `Papers.arxiv_2206_08291.aestronglyMeasurable_of_isHolderBoundedOn_closure`: automatic Borel
  measurability of piecewise $C^\mu(\overline{W_k})$ data on $U = \bigsqcup_k W_k$.
* `Papers.arxiv_2206_08291.compositeClosureSourceNorm`: combined $L^2(U) + L^\infty(U) +
  \sum_k C^{\gamma'}(\overline{W_k})$ right-hand side source norm.
* `Papers.arxiv_2206_08291.composite_piecewise_c1Holder_of_stronglyLegendre`: general-$N$
  piecewise $C^{1,\gamma'}$ and interior $L^\infty$ gradient regularity under strong Legendre
  ellipticity and piecewise $C^\mu(\overline{W_k})$ data.
* `Papers.arxiv_2206_08291.composite_piecewise_c1Holder_interior_of_stronglyLegendre`:
  general-$N$ regularity assuming Hölder bounds only on $\mathrm{int}(W_k)$, directly dual to
  `not_corollary_1_5_of_rankOneLegendreHadamard`.
* `Papers.arxiv_2206_08291.composite_piecewise_c1Holder_scalar_of_rankOneLegendreHadamard`:
  scalar ($N = 1$) regularity under rank-one Legendre–Hadamard ellipticity.
* `Papers.arxiv_2206_08291.nonvacuous_interior_slab_coords_curved_interface`,
  `Papers.arxiv_2206_08291.nonvacuous_boundary_slab_coords_curved_disk`,
  `Papers.arxiv_2206_08291.nonvacuous_composite_piecewise_c1Holder_curved_inclusion`: concrete
  curved-disk joint non-vacuity demonstrations in $\mathbb{R}^2$.

## Source correspondence

* `arXiv:2206.08291v1` (Section 1):
  * Bridge from Theorem 1.3: `IsCompositeC1GammaDomain.isLocallyStratifiedC1Gamma`.
  * Corollary 1.5:
    `composite_piecewise_c1Holder_of_stronglyLegendre`,
    `composite_piecewise_c1Holder_interior_of_stronglyLegendre`,
    `composite_piecewise_c1Holder_scalar_of_rankOneLegendreHadamard`.
    In Lean, `fderiv ℝ (u_rep i)` denotes the ambient derivative on $\mathbb{R}^n$; since weak
    solutions have normal-derivative jumps across $\partial W_k$, piecewise $C^{1,\gamma'}$
    regularity of a single representative $u_{\mathrm{rep}}$ is stated on the open pieces
    $\mathrm{int}(W_k) \cap U_\varepsilon$, where $\gamma'$-Hölder continuity of
    $u_{\mathrm{rep}}$ and $Du_{\mathrm{rep}}$ ensures unique continuous extension to
    $\overline{\mathrm{int}(W_k) \cap U_\varepsilon}$ with identical norms.

The preprint states Corollary 1.5 under the rank-one Legendre–Hadamard condition
$A_{ij}^{\alpha\beta}(x)\xi_\alpha\xi_\beta\eta^i\eta^j \ge \lambda|\xi|^2|\eta|^2$ for
arbitrary system dimension $N \ge 1$ while citing Theorem 1.1 of Li and Nirenberg (*Comm. Pure
Appl. Math.* **56** (2003), p. 893, Eq. (1.2)), which assumes strong Legendre ellipticity
$A_{ij}^{\alpha\beta}(x)\xi_\alpha^i\xi_\beta^j \ge \lambda|\xi|^2$. Because rank-one
Legendre–Hadamard ellipticity is insufficient for $N \ge 2$ on curved composite domains (proved in
`not_corollary_1_5_of_rankOneLegendreHadamard`), `composite_piecewise_c1Holder_of_stronglyLegendre`
and `composite_piecewise_c1Holder_interior_of_stronglyLegendre` establish the general-$N$ result
under strong Legendre ellipticity, while
`composite_piecewise_c1Holder_scalar_of_rankOneLegendreHadamard` establishes the verbatim rank-one
Legendre–Hadamard statement for $N = 1$, where the two ellipticity conditions coincide (see
`README.md`).
-/

public section
noncomputable section
namespace Papers.arxiv_2206_08291

open Metric Set Matrix Filter MeasureTheory EuclideanGeometry
open scoped InnerProductSpace BigOperators Topology

/-! ### 1. Bridging Interior Slab Coordinates to `EllipticPDE.IsLocallyStratifiedC1Gamma` -/

private lemma compositeFamily_image_add_left {n K : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n)))
    (v₀ : EuclideanSpace ℝ (Fin n)) (i : Fin (K + 1)) :
    compositeFamily ((v₀ + ·) '' U) (fun k ↦ (v₀ + ·) '' U_sub k) i =
      (v₀ + ·) '' compositeFamily U U_sub i :=
  Fin.cases (by simp) (fun _ ↦ by simp) i

private lemma compositeFamily_image_ssubset_iff {n K : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n)))
    (v₀ : EuclideanSpace ℝ (Fin n)) (i j : Fin (K + 1)) :
    compositeFamily ((v₀ + ·) '' U) (fun k ↦ (v₀ + ·) '' U_sub k) i ⊂
        compositeFamily ((v₀ + ·) '' U) (fun k ↦ (v₀ + ·) '' U_sub k) j ↔
      compositeFamily U U_sub i ⊂ compositeFamily U U_sub j := by
  have hinj : Function.Injective (v₀ + ·) := add_right_injective v₀
  rw [compositeFamily_image_add_left, compositeFamily_image_add_left,
    Set.ssubset_iff_subset_ne, Set.ssubset_iff_subset_ne,
    Set.image_subset_image_iff hinj, Ne, Set.image_eq_image hinj]

private lemma mem_compositeComponent_image_add_left {n K : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n)))
    (v₀ z : EuclideanSpace ℝ (Fin n)) (j : Fin (K + 1)) :
    v₀ + z ∈ compositeComponent ((v₀ + ·) '' U) (fun k ↦ (v₀ + ·) '' U_sub k) j ↔
      z ∈ compositeComponent U U_sub j := by
  have hinj : Function.Injective (v₀ + ·) := add_right_injective v₀
  simp_rw [compositeComponent_def, Set.mem_sdiff, mem_iUnion, exists_prop,
    compositeFamily_image_ssubset_iff, compositeFamily_image_add_left, hinj.mem_set_image]

private lemma isCompositeC1GammaDomain_image_add_left {n K : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R θ U U_sub)
    (v₀ : EuclideanSpace ℝ (Fin n)) :
    IsCompositeC1GammaDomain n γ R θ ((v₀ + ·) '' U) (fun k ↦ (v₀ + ·) '' U_sub k) := by
  have hinj : Function.Injective (v₀ + ·) := add_right_injective v₀
  rcases (isCompositeC1GammaDomain_def n γ R θ U U_sub).mp hcomp with ⟨hdom, hsub, htri⟩
  rw [isCompositeC1GammaDomain_def]
  refine ⟨fun i ↦ ?_, fun k ↦ Set.image_mono (hsub k), fun i j hij ↦ ?_⟩
  · rw [compositeFamily_image_add_left]; exact (hdom i).image_add_left v₀
  · rw [compositeFamily_image_ssubset_iff, compositeFamily_image_ssubset_iff,
      compositeFamily_image_add_left, compositeFamily_image_add_left, ← Set.image_inter hinj]
    rcases htri i j hij with h1 | h2 | hdisj
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by rw [hdisj, Set.image_empty]))

private lemma isCompositeC1GammaDomain_mono_radius {n K : ℕ} {γ R R' θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R θ U U_sub) (hR'0 : 0 < R') (hR' : R' ≤ R) :
    IsCompositeC1GammaDomain n γ R' θ U U_sub := by
  rcases (isCompositeC1GammaDomain_def n γ R θ U U_sub).mp hcomp with ⟨hdom, hsub, htri⟩
  exact (isCompositeC1GammaDomain_def n γ R' θ U U_sub).mpr
    ⟨fun i ↦ (hdom i).mono_radius hR'0 hR', hsub, htri⟩

/-- Every composite `(C^{1,γ}, 80 * R, θ)`-domain `(U, U_sub)` in `ℝⁿ` with
`R ∈ (0, radiusR0 n γ θ 1]` induces a locally stratified `C^{1,γ}` partition
`EllipticPDE.IsLocallyStratifiedC1Gamma γ R (288 * n * θ) U (compositeComponent U U_sub)`. -/
theorem IsCompositeC1GammaDomain.isLocallyStratifiedC1Gamma {n K : ℕ} {γ θ R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hR : R ∈ Ioc 0 (radiusR0 n γ θ 1))
    (hcomp : IsCompositeC1GammaDomain n γ (80 * R) θ U U_sub) :
    EllipticPDE.IsLocallyStratifiedC1Gamma γ R (288 * (n : ℝ) * θ) U
      (compositeComponent U U_sub) := by
  have hcomp_def := (isCompositeC1GammaDomain_def n γ (80 * R) θ U U_sub).mp hcomp
  have hU0 : IsC1GammaDomain n γ (80 * R) θ U := by simpa using hcomp_def.1 0
  rcases (isC1GammaDomain_def n γ (80 * R) θ U).mp hU0 with ⟨hn, hγ, _, hθ, _⟩
  have hM : 0 ≤ 288 * (n : ℝ) * θ := by positivity
  rw [EllipticPDE.isLocallyStratifiedC1Gamma_iff]
  refine ⟨hn, hγ, hR.1, hM, hU0.isOpen, pairwise_disjoint_compositeComponent hcomp,
    iUnion_compositeComponent_eq hcomp, fun x₀ _ r hr hball ↦ ?_⟩
  let U' : Set (EuclideanSpace ℝ (Fin n)) := (-x₀ + ·) '' U
  let U_sub' : Fin K → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ (-x₀ + ·) '' U_sub k
  have hcomp' : IsCompositeC1GammaDomain n γ (80 * r) θ U' U_sub' :=
    isCompositeC1GammaDomain_mono_radius
      (isCompositeC1GammaDomain_image_add_left hcomp (-x₀))
      (by linarith [hr.1]) (by linarith [hr.2])
  have hball_iff : ∀ z : EuclideanSpace ℝ (Fin n), -x₀ + z ∈ ball 0 r ↔ z ∈ ball x₀ r :=
    fun z ↦ by rw [mem_ball_zero_iff, mem_ball, dist_eq_norm, show -x₀ + z = z - x₀ by abel]
  have hball0 : ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ U' := fun w hw ↦
    ⟨x₀ + w, hball ((hball_iff (x₀ + w)).mp (by rwa [neg_add_cancel_left])),
      neg_add_cancel_left x₀ w⟩
  obtain ⟨V, hV, m, l, compIdx, φ_int, hinj_int, hφ_neg, hφ_pos, hφ_c1g, hcover0, hslab0,
    hgrad0, _⟩ := composite_interior_slab_coords ⟨zero_lt_one, le_rfl⟩
      ⟨hr.1, hr.2.trans hR.2⟩ hcomp' hball0
  let N_slab : ℕ := m + l + 1
  let idx : Fin N_slab → Fin (K + 1) := fun d ↦ compIdx (-(m : ℤ) + (d.1 : ℤ))
  let φ : Fin (N_slab + 1) → EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun d ↦ φ_int (-(m : ℤ) + (d.1 : ℤ))
  have hcoord : ∀ z : EuclideanSpace ℝ (Fin n),
      toFrameCoords V 0 (-x₀ + z) = toFrameCoords V x₀ z := fun z ↦ by
    ext k; simp [toFrameCoords_apply, sub_eq_neg_add]
  have hlast_idx : -(m : ℤ) + ((m + l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 := by push_cast; ring
  refine ⟨V, hV, N_slab, Nat.succ_pos _, idx, φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d₁ d₂ hd
    have heq := hinj_int ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hd
    exact Fin.ext (by omega)
  · dsimp [φ]; simpa using hφ_neg
  · change φ_int (-(m : ℤ) + ((m + l + 1 : ℕ) : ℤ)) = fun _ ↦ r
    rw [hlast_idx]; exact hφ_pos
  · intro d
    let d' : ℤ := -(m : ℤ) + (d.1 : ℤ)
    have hd'_mem : d' ∈ Icc (-(m : ℤ)) ((l : ℤ) + 1) := ⟨by omega, by omega⟩
    have hc1g := (isC1GammaOn_def γ (φ_int d') (ball 0 r)).mp (hφ_c1g d' hd'_mem)
    refine ⟨hc1g.1, ?_⟩
    by_cases hd_last : d.1 = N_slab
    · have hd_eq : φ d = fun _ ↦ r := by
        change φ_int (-(m : ℤ) + (d.1 : ℤ)) = fun _ ↦ r
        rw [hd_last, hlast_idx]; exact hφ_pos
      have hfd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦ r) = 0 := by ext y' v; simp
      rw [hd_eq, hfd]
      exact ⟨fun _ _ ↦ by simp, EllipticPDE.isHolderBoundedOn_const γ 0 (ball 0 r),
        by rw [EllipticPDE.holderSeminormOn_zero]; exact hM⟩
    · have hd'_le : d' ∈ Icc (-(m : ℤ)) (l : ℤ) := ⟨by omega, by omega⟩
      have hgrad_bd : ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
          ‖fderiv ℝ (φ_int d') y'‖ ≤ 1 := fun y' hy' ↦ by
        rw [← norm_tangentialGrad]
        exact (norm_tangentialGrad_le_gradSupNormOn hc1g.2.2.1 hy').trans (hgrad0 d' hd'_le).1
      have hhol_bd : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
          ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, x' ≠ y' →
          ‖fderiv ℝ (φ_int d') x' - fderiv ℝ (φ_int d') y'‖ ≤
            (288 * (n : ℝ) * θ) * dist x' y' ^ γ := fun x' hx' y' hy' _ ↦ by
        rw [← norm_tangentialGrad_sub]
        exact (norm_tangentialGrad_sub_le_gradHolderSeminormOn hc1g.2.2.2 hx' hy').trans
          (mul_le_mul_of_nonneg_right (hgrad0 d' hd'_le).2 (Real.rpow_nonneg dist_nonneg γ))
      refine ⟨hgrad_bd,
        EllipticPDE.isHolderBoundedOn_iff.mpr ⟨⟨1, zero_le_one, hgrad_bd⟩,
          ⟨288 * (n : ℝ) * θ, hM, hhol_bd⟩⟩,
        EllipticPDE.holderSeminormOn_le_of_forall_le hM hhol_bd⟩
  · refine Subset.antisymm (fun z ⟨hzU, hzB⟩ ↦ ?_) (fun z ⟨hzW, hzB⟩ ↦ ?_)
    · have hz' : -x₀ + z ∈ U' ∩ ball 0 r := ⟨⟨z, hzU, rfl⟩, (hball_iff z).mpr hzB⟩
      rw [hcover0] at hz'
      rcases mem_iUnion₂.mp hz'.1 with ⟨d', ⟨hd'_lo, hd'_hi⟩, hzd'⟩
      rw [mem_compositeComponent_image_add_left] at hzd'
      let d_fin : Fin N_slab := ⟨(d' + (m : ℤ)).toNat, by omega⟩
      have hd_eq : -(m : ℤ) + (d_fin.1 : ℤ) = d' := by dsimp [d_fin]; omega
      exact ⟨mem_iUnion.mpr ⟨d_fin, by dsimp [idx]; rwa [hd_eq]⟩, hzB⟩
    · rcases mem_iUnion.mp hzW with ⟨d, hzd⟩
      exact ⟨iUnion_compositeComponent_eq hcomp ▸ mem_iUnion.mpr ⟨idx d, hzd⟩, hzB⟩
  · intro d
    let d' : ℤ := -(m : ℤ) + (d.1 : ℤ)
    obtain ⟨hlo_sub, hhi_sub⟩ := hslab0 d' ⟨by omega, by omega⟩
    have hsucc : φ d.succ = φ_int (d' + 1) := by dsimp [φ, d']; congr 1; omega
    refine ⟨fun z ⟨hzB, h1, h2⟩ ↦ ?_, fun z ⟨hzW, hzB⟩ ↦ ?_⟩
    · rw [hsucc] at h2
      have hz0 : -x₀ + z ∈ compositeComponent U' U_sub' (compIdx d') ∩ ball 0 r :=
        hlo_sub ⟨(hball_iff z).mpr hzB, by rwa [hcoord], by rwa [hcoord]⟩
      exact ⟨(mem_compositeComponent_image_add_left U U_sub (-x₀) z (idx d)).mp hz0.1, hzB⟩
    · rcases hhi_sub ⟨(mem_compositeComponent_image_add_left U U_sub (-x₀) z (idx d)).mpr hzW,
        (hball_iff z).mpr hzB⟩ with ⟨_, hb1, hb2⟩
      rw [hcoord] at hb1 hb2; rw [hsucc]
      exact ⟨hzB, hb1, hb2⟩

/-! ### 2. Piecewise $C^{1,\gamma'}$ and Interior $L^\infty$ Gradient Estimates -/

/-- Every material component `compositeComponent U U_sub k` of a composite
`(C^{1,γ}, R, θ)`-domain is Borel measurable in `ℝⁿ`. -/
theorem measurableSet_compositeComponent {n K : ℕ} {γ R θ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R θ U U_sub) (k : Fin (K + 1)) :
    MeasurableSet (compositeComponent U U_sub k) := by
  have hdom := ((isCompositeC1GammaDomain_def n γ R θ U U_sub).mp hcomp).1
  rw [compositeComponent_def]
  exact (hdom k).isOpen.measurableSet.diff
    (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (hdom i).isOpen).measurableSet

/-- Any scalar function that is `μ`-Hölder bounded (`0 < μ`) on `closure (compositeComponent U
U_sub k)` for every `k : Fin (K + 1)` is automatically strongly measurable on `U`. -/
theorem aestronglyMeasurable_of_isHolderBoundedOn_closure {n K : ℕ} {γ R θ μ : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompositeC1GammaDomain n γ R θ U U_sub) (hμ : 0 < μ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k : Fin (K + 1),
      EllipticPDE.IsHolderBoundedOn μ f (closure (compositeComponent U U_sub k))) :
    AEStronglyMeasurable f (volume.restrict U) := by
  rw [← iUnion_compositeComponent_eq hcomp]
  exact MeasureTheory.AEStronglyMeasurable.iUnion fun k ↦
    (((hf k).continuousOn hμ).mono subset_closure).aestronglyMeasurable
      (measurableSet_compositeComponent hcomp k)

/-- Combined right-hand side source norm
`∑ᵢ ‖uⁱ‖_{L²(U)} + ∑ᵢ ‖hᵢ‖_{L^∞(U)} + ∑ₖ ∑ᵢ ∑_β ‖gᵢ^β‖_{C^{γ'}(closure (W k))}`
evaluated over component closures `closure (W k)`. -/
def compositeClosureSourceNorm {n N K : ℕ} (γ' : ℝ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin N → TauCeti.W1p volume U 2)
    (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∑ i, ‖TauCeti.W1p.value (u i)‖) +
    (∑ i, (eLpNorm (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))).toReal) +
    (∑ k, ∑ i, ∑ β, EllipticPDE.cHolderNormOn γ' (g i β) (closure (W k)))

/-- Unfolding identity for `compositeClosureSourceNorm`. -/
theorem compositeClosureSourceNorm_def {n N K : ℕ} (γ' : ℝ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin N → TauCeti.W1p volume U 2)
    (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    compositeClosureSourceNorm γ' U W u h g =
      (∑ i, ‖TauCeti.W1p.value (u i)‖) +
        (∑ i, (eLpNorm (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))).toReal) +
        (∑ k, ∑ i, ∑ β, EllipticPDE.cHolderNormOn γ' (g i β) (closure (W k))) := by
  rfl

@[simp]
theorem compositeClosureSourceNorm_zero {n N K : ℕ} (γ' : ℝ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n))) :
    compositeClosureSourceNorm γ' U W (0 : Fin N → TauCeti.W1p volume U 2) 0 0 = 0 := by
  have hu0 : (∑ i : Fin N,
      ‖TauCeti.W1p.value ((0 : Fin N → TauCeti.W1p volume U 2) i)‖) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change ‖TauCeti.W1p.value (0 : TauCeti.W1p volume U 2)‖ = 0
    rw [← TauCeti.W1p.valueL_apply, map_zero, norm_zero]
  rw [compositeClosureSourceNorm_def, hu0]; simp

/-- Monotonicity `PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U W u h g ≤
compositeClosureSourceNorm γ' U W u h g` whenever each `g i β` is `μ`-Hölder bounded on
`closure (W k)` and `0 ≤ γ' ≤ μ`. -/
theorem liNirenbergSourceNorm_le_compositeClosureSourceNorm {n N K : ℕ} {μ γ' : ℝ}
    (hγ'0 : 0 ≤ γ') (hγ'μ : γ' ≤ μ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin N → TauCeti.W1p volume U 2)
    (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ∀ i β k, EllipticPDE.IsHolderBoundedOn μ (g i β) (closure (W k))) :
    PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U W u h g ≤
      compositeClosureSourceNorm γ' U W u h g := by
  rw [PaperLib.EllipticPDE.liNirenbergSourceNorm_def, compositeClosureSourceNorm_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun β _ ↦ ?_)
  exact ((hg i β k).mono_exponent hγ'0 hγ'μ).cHolderNormOn_mono_set interior_subset_closure

/-- Piecewise `C^{1,γ'}` and interior `L^∞` gradient estimate on composite `(C^{1,γ}, 80 * R, θ)`
domains (`R ∈ (0, radiusR0 n γ θ 1]`) for strongly Legendre elliptic divergence-form systems with
`C^μ` coefficients and divergence data on component interiors `interior (W k)`. -/
theorem composite_piecewise_c1Holder_interior_of_stronglyLegendre {n N K : ℕ} (hn : 2 ≤ n)
    {γ θ R lam Lam μ γ' ε M_A : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hθ : 0 ≤ θ) (hR : R ∈ Ioc 0 (radiusR0 n γ θ 1))
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hμ : 0 < μ) (hγ' : γ' ∈ Ioc 0 (min μ (γ / (2 * (γ + 1)))))
    (hε : 0 < ε) (hMA : 0 ≤ M_A) :
    ∃ c > 0,
      ∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n)))
        (A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
        (u : Fin N → TauCeti.W1p volume U 2)
        (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
        (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        IsCompositeC1GammaDomain n γ (80 * R) θ (U : Set (EuclideanSpace ℝ (Fin n))) U_sub →
        EllipticPDE.IsStronglyLegendreElliptic (U : Set (EuclideanSpace ℝ (Fin n))) lam Lam A →
        (∀ i j α β,
          AEStronglyMeasurable (A i j α β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i j α β k,
          EllipticPDE.IsHolderBoundedOn μ (A i j α β)
              (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k)) ∧
            EllipticPDE.cHolderNormOn γ' (A i j α β)
              (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k)) ≤
              M_A) →
        (∀ i, MemLp (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i β,
          AEStronglyMeasurable (g i β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i β k,
          EllipticPDE.IsHolderBoundedOn μ (g i β)
            (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k))) →
        EllipticPDE.IsWeakDivergenceSystemSolution U A h g u →
        ∃ u_rep : Fin N → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ i, u_rep i =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
            TauCeti.W1p.value (u i)) ∧
          (∀ i k, EllipticPDE.IsC1HolderOn γ' (u_rep i)
            (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k) ∩
              EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε)) ∧
          (∑ k, ∑ i, EllipticPDE.c1HolderNormOn γ' (u_rep i)
              (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k) ∩
                EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε) ≤
            c * PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U
              (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) u h g) ∧
          (∀ i, ∀ᵐ x ∂volume.restrict
              (EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε),
            ‖TauCeti.W1p.gradient (u i) x‖ ≤
              c * PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U
                (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) u h g) := by
  have hM : 0 ≤ 288 * (n : ℝ) * θ := by positivity
  obtain ⟨c, hc, hLN⟩ := PaperLib.EllipticPDE.liNirenberg_piecewise_c1Holder (N := N) (K := K)
    hn hγ hR.1 hM hlam hLam hμ hγ'.1 hγ'.2 hε hMA
  exact ⟨c, hc, fun U U_sub A u h g hcomp hell hA_meas hA_hol hh hg_meas hg_hol hsol ↦
    hLN U (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) A u h g
      (hcomp.isLocallyStratifiedC1Gamma hR) hell hA_meas hA_hol hh hg_meas hg_hol hsol⟩

/-- Piecewise `C^{1,γ'}` and interior `L^∞` gradient estimate on composite `(C^{1,γ}, 80 * R, θ)`
domains (`R ∈ (0, radiusR0 n γ θ 1]`) for strongly Legendre elliptic divergence-form systems with
`C^μ` coefficients and divergence data on component closures `closure (W k)`, bounding norms
against both `PaperLib.EllipticPDE.liNirenbergSourceNorm` and `compositeClosureSourceNorm`.
Note that `EllipticPDE.IsStronglyLegendreElliptic univ lam Lam A` implies the ellipticity
hypothesis on `U` via `EllipticPDE.IsStronglyLegendreElliptic.mono_set`. -/
theorem composite_piecewise_c1Holder_of_stronglyLegendre {n N K : ℕ} (hn : 2 ≤ n)
    {γ θ R lam Lam μ γ' ε M_A : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hθ : 0 ≤ θ) (hR : R ∈ Ioc 0 (radiusR0 n γ θ 1))
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hμ : 0 < μ) (hγ' : γ' ∈ Ioc 0 (min μ (γ / (2 * (γ + 1)))))
    (hε : 0 < ε) (hMA : 0 ≤ M_A) :
    ∃ c > 0,
      ∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n)))
        (A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
        (u : Fin N → TauCeti.W1p volume U 2)
        (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
        (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        IsCompositeC1GammaDomain n γ (80 * R) θ (U : Set (EuclideanSpace ℝ (Fin n))) U_sub →
        EllipticPDE.IsStronglyLegendreElliptic (U : Set (EuclideanSpace ℝ (Fin n))) lam Lam A →
        (∀ i j α β k,
          EllipticPDE.IsHolderBoundedOn μ (A i j α β)
              (closure (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k)) ∧
            EllipticPDE.cHolderNormOn γ' (A i j α β)
              (closure (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k)) ≤
              M_A) →
        (∀ i, MemLp (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i β k,
          EllipticPDE.IsHolderBoundedOn μ (g i β)
            (closure (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k))) →
        EllipticPDE.IsWeakDivergenceSystemSolution U A h g u →
        ∃ u_rep : Fin N → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ i, u_rep i =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
            TauCeti.W1p.value (u i)) ∧
          (∀ i k, EllipticPDE.IsC1HolderOn γ' (u_rep i)
            (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k) ∩
              EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε)) ∧
          (∑ k, ∑ i, EllipticPDE.c1HolderNormOn γ' (u_rep i)
              (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k) ∩
                EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε) ≤
            c * PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U
              (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) u h g) ∧
          (∑ k, ∑ i, EllipticPDE.c1HolderNormOn γ' (u_rep i)
              (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k) ∩
                EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε) ≤
            c * compositeClosureSourceNorm γ' U
              (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) u h g) ∧
          (∀ i, ∀ᵐ x ∂volume.restrict
              (EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε),
            ‖TauCeti.W1p.gradient (u i) x‖ ≤
              c * PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U
                (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) u h g) ∧
          (∀ i, ∀ᵐ x ∂volume.restrict
              (EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε),
            ‖TauCeti.W1p.gradient (u i) x‖ ≤
              c * compositeClosureSourceNorm γ' U
                (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) u h g) := by
  have hγ'μ : γ' ≤ μ := hγ'.2.trans (min_le_left _ _)
  obtain ⟨c, hc, h_int⟩ := composite_piecewise_c1Holder_interior_of_stronglyLegendre (N := N)
    (K := K) hn hγ hθ hR hlam hLam hμ hγ' hε hMA
  refine ⟨c, hc, fun U U_sub A u h g hcomp hell hA_cl hh hg_cl hsol ↦ ?_⟩
  have hA_int : ∀ i j α β k,
      EllipticPDE.IsHolderBoundedOn μ (A i j α β)
          (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k)) ∧
        EllipticPDE.cHolderNormOn γ' (A i j α β)
          (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k)) ≤ M_A :=
    fun i j α β k ↦
      ⟨(hA_cl i j α β k).1.mono_set interior_subset_closure,
        (((hA_cl i j α β k).1.mono_exponent hγ'.1.le hγ'μ).cHolderNormOn_mono_set
          interior_subset_closure).trans (hA_cl i j α β k).2⟩
  obtain ⟨u_rep, hu_ae, hu_reg, hu_c1, hu_grad⟩ :=
    h_int U U_sub A u h g hcomp hell
      (fun i j α β ↦ aestronglyMeasurable_of_isHolderBoundedOn_closure hcomp hμ
        fun k ↦ (hA_cl i j α β k).1)
      hA_int hh
      (fun i β ↦ aestronglyMeasurable_of_isHolderBoundedOn_closure hcomp hμ (hg_cl i β))
      (fun i β k ↦ (hg_cl i β k).mono_set interior_subset_closure) hsol
  have hsrc_le := mul_le_mul_of_nonneg_left
    (liNirenbergSourceNorm_le_compositeClosureSourceNorm hγ'.1.le hγ'μ U _ u h g hg_cl) hc.le
  refine ⟨u_rep, hu_ae, hu_reg, hu_c1, hu_c1.trans hsrc_le, hu_grad, fun i ↦ ?_⟩
  filter_upwards [hu_grad i] with x hx
  exact hx.trans hsrc_le

/-- Scalar (`N = 1`) piecewise `C^{1,γ'}` and interior `L^∞` gradient estimate on composite
`(C^{1,γ}, 80 * R, θ)`-domains (`R ∈ (0, radiusR0 n γ θ 1]`) under rank-one Legendre–Hadamard
ellipticity (`EllipticPDE.IsRankOneLegendreHadamard`), which coincides with strong Legendre
ellipticity when `N = 1`. Note that `EllipticPDE.IsRankOneLegendreHadamard univ lam Lam A` implies
the ellipticity hypothesis on `U` via `EllipticPDE.IsRankOneLegendreHadamard.mono_set`. -/
theorem composite_piecewise_c1Holder_scalar_of_rankOneLegendreHadamard {n K : ℕ} (hn : 2 ≤ n)
    {γ θ R lam Lam μ γ' ε M_A : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hθ : 0 ≤ θ) (hR : R ∈ Ioc 0 (radiusR0 n γ θ 1))
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hμ : 0 < μ) (hγ' : γ' ∈ Ioc 0 (min μ (γ / (2 * (γ + 1)))))
    (hε : 0 < ε) (hMA : 0 ≤ M_A) :
    ∃ c > 0,
      ∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (U_sub : Fin K → Set (EuclideanSpace ℝ (Fin n)))
        (A : Fin 1 → Fin 1 → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
        (u : Fin 1 → TauCeti.W1p volume U 2)
        (h : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ)
        (g : Fin 1 → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        IsCompositeC1GammaDomain n γ (80 * R) θ (U : Set (EuclideanSpace ℝ (Fin n))) U_sub →
        EllipticPDE.IsRankOneLegendreHadamard (U : Set (EuclideanSpace ℝ (Fin n))) lam Lam A →
        (∀ i j α β k,
          EllipticPDE.IsHolderBoundedOn μ (A i j α β)
              (closure (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k)) ∧
            EllipticPDE.cHolderNormOn γ' (A i j α β)
              (closure (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k)) ≤
              M_A) →
        (∀ i, MemLp (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i β k,
          EllipticPDE.IsHolderBoundedOn μ (g i β)
            (closure (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k))) →
        EllipticPDE.IsWeakDivergenceSystemSolution U A h g u →
        ∃ u_rep : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ i, u_rep i =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
            TauCeti.W1p.value (u i)) ∧
          (∀ i k, EllipticPDE.IsC1HolderOn γ' (u_rep i)
            (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k) ∩
              EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε)) ∧
          (∑ k, ∑ i, EllipticPDE.c1HolderNormOn γ' (u_rep i)
              (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k) ∩
                EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε) ≤
            c * PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U
              (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) u h g) ∧
          (∑ k, ∑ i, EllipticPDE.c1HolderNormOn γ' (u_rep i)
              (interior (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub k) ∩
                EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε) ≤
            c * compositeClosureSourceNorm γ' U
              (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) u h g) ∧
          (∀ i, ∀ᵐ x ∂volume.restrict
              (EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε),
            ‖TauCeti.W1p.gradient (u i) x‖ ≤
              c * PaperLib.EllipticPDE.liNirenbergSourceNorm γ' U
                (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) u h g) ∧
          (∀ i, ∀ᵐ x ∂volume.restrict
              (EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε),
            ‖TauCeti.W1p.gradient (u i) x‖ ≤
              c * compositeClosureSourceNorm γ' U
                (compositeComponent (U : Set (EuclideanSpace ℝ (Fin n))) U_sub) u h g) := by
  obtain ⟨c, hc, hmain⟩ := composite_piecewise_c1Holder_of_stronglyLegendre (N := 1) (K := K)
    hn hγ hθ hR hlam hLam hμ hγ' hε hMA
  exact ⟨c, hc, fun U U_sub A u h g hcomp hro hA_cl hh hg_cl hsol ↦
    hmain U U_sub A u h g hcomp
      (EllipticPDE.isStronglyLegendreElliptic_iff_rankOne_of_scalar.mpr hro)
      hA_cl hh hg_cl hsol⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses on Curved Planar Inclusions -/

/-- Joint curved-interface non-vacuity demonstration for `composite_interior_slab_coords` on the
two-phase planar disk inclusion `(interfaceCompositeU, interfaceCompositeSub)` (`U = B_4((1, 0))`,
`U₁ = B_1((1, 0))`, where `0 ∈ ∂U₁`): at scale `R = radiusR0 2 (1 / 2) 4 1`, all hypotheses —
including `∀ j, ¬ (ball 0 R ⊆ W_j)` — hold simultaneously, yielding `1 ≤ m + l` (at least two
active slabs in `ball 0 R`) and an interior curved interface `φ k` with `0 ∈ W_{compIdx k}`,
`consCoords (φ k 0) 0 ∈ ball 0 R`, and `tangentialGrad (φ k) 0 = 0`. -/
theorem nonvacuous_interior_slab_coords_curved_interface :
    let R := radiusR0 2 (1 / 2) 4 1
    R ∈ Ioc 0 (radiusR0 2 (1 / 2) 4 1) ∧
    IsCompositeC1GammaDomain 2 (1 / 2) (80 * R) 4 interfaceCompositeU interfaceCompositeSub ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (interfaceCompositeSub 0) ∧
    ball 0 R ⊆ interfaceCompositeU ∧
    (∀ j : Fin 2,
      ¬ (ball 0 R ⊆ compositeComponent interfaceCompositeU interfaceCompositeSub j)) ∧
    ∃ V ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
    ∃ (m l : ℕ) (compIdx : ℤ → Fin 2) (φ : ℤ → EuclideanSpace ℝ (Fin 1) → ℝ),
      1 ≤ m + l ∧
      Set.InjOn compIdx (Icc (-(m : ℤ)) (l : ℤ)) ∧
      φ (-(m : ℤ)) = (fun _ ↦ -R) ∧ φ ((l : ℤ) + 1) = (fun _ ↦ R) ∧
      (∀ d ∈ Icc (-(m : ℤ)) ((l : ℤ) + 1), IsC1GammaOn (1 / 2) (φ d) (ball 0 R)) ∧
      (∀ d ∈ Icc (-(m : ℤ)) (l : ℤ),
        gradSupNormOn (φ d) (ball 0 R) ≤ 1 ∧
        gradHolderSeminormOn (1 / 2) (φ d) (ball 0 R) ≤ 288 * (2 : ℝ) * 4) ∧
      ∃ k ∈ Icc (-(m : ℤ)) (l : ℤ),
        (0 : EuclideanSpace ℝ (Fin 2)) ∈
          compositeComponent interfaceCompositeU interfaceCompositeSub (compIdx k) ∧
        consCoords (n := 2) (φ k 0) 0 ∈ ball 0 R ∧
        tangentialGrad (φ k) 0 = 0 := by
  let R := radiusR0 2 (1 / 2) 4 1
  have hγ : (1 / 2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  have hR_Ioc : R ∈ Ioc 0 1 := radiusR0_mem_Ioc 2 hγ.1 4 zero_lt_one
  have hR : R ∈ Ioc 0 (radiusR0 2 (1 / 2) 4 1) := ⟨hR_Ioc.1, le_rfl⟩
  have hcomp := isCompositeC1GammaDomain_interface_of_le_radiusR0 hγ le_rfl zero_lt_one hR
  obtain ⟨h0_fr, hsub, hnot_sub⟩ := interfaceComposite_origin_properties hR_Ioc
  obtain ⟨V, hV, m, l, compIdx, φ, hinj, hφ_neg, hφ_pos, hφ_c1g, hcover, _, hgrad, hcenter⟩ :=
    composite_interior_slab_coords ⟨zero_lt_one, le_rfl⟩ hR hcomp hsub
  have hml : 1 ≤ m + l := by
    by_contra h0
    apply hnot_sub (compIdx 0) fun z hzB ↦ ?_
    have hzU : z ∈ interfaceCompositeU ∩ ball 0 R := ⟨hsub hzB, hzB⟩
    rw [hcover] at hzU
    rcases mem_iUnion₂.mp hzU.1 with ⟨d, ⟨hdm, hdl⟩, hzd⟩
    rwa [show d = 0 by omega] at hzd
  exact ⟨hR, hcomp, h0_fr, hsub, hnot_sub,
    V, hV, m, l, compIdx, φ, hml, hinj, hφ_neg, hφ_pos, hφ_c1g, hgrad, hcenter hnot_sub⟩

/-- Joint curved-disk non-vacuity demonstration for `composite_boundary_slab_coords` on
`(boundaryCompositeU, boundaryCompositeSub)` (`U = B_4((4, 0))`, `U₁ = B_1((4, 0))`, `0 ∈ ∂U`) at
scale `R = radiusR0 2 (1 / 2) 4 1`, producing a curved boundary slab stratification with
`φ 0 0 = 0` and `tangentialGrad (φ 0) 0 = 0`. -/
theorem nonvacuous_boundary_slab_coords_curved_disk :
    let R := radiusR0 2 (1 / 2) 4 1
    R ∈ Ioc 0 (radiusR0 2 (1 / 2) 4 1) ∧
    IsCompositeC1GammaDomain 2 (1 / 2) (80 * R) 4 boundaryCompositeU boundaryCompositeSub ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier boundaryCompositeU ∧
    ∃ V ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
    ∃ (l : ℕ) (compIdx : ℕ → Fin 2) (φ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ),
      Set.InjOn compIdx (Icc 0 l) ∧ φ (l + 1) = (fun _ ↦ R) ∧
      (∀ d ≤ l + 1, IsC1GammaOn (1 / 2) (φ d) (ball 0 R)) ∧
      boundaryCompositeU ∩ ball 0 R =
        (⋃ d ≤ l, compositeComponent boundaryCompositeU boundaryCompositeSub (compIdx d)) ∩
          ball 0 R ∧
      (∀ d ≤ l,
        gradSupNormOn (φ d) (ball 0 R) ≤ 1 ∧
        gradHolderSeminormOn (1 / 2) (φ d) (ball 0 R) ≤ 288 * (2 : ℝ) * 4) ∧
      φ 0 0 = 0 ∧ tangentialGrad (φ 0) 0 = 0 := by
  let R := radiusR0 2 (1 / 2) 4 1
  have hγ : (1 / 2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  have hR : R ∈ Ioc 0 (radiusR0 2 (1 / 2) 4 1) :=
    ⟨(radiusR0_mem_Ioc 2 hγ.1 4 zero_lt_one).1, le_rfl⟩
  obtain ⟨hcomp, h0_fr⟩ :=
    isCompositeC1GammaDomain_boundary_of_le_radiusR0 hγ le_rfl zero_lt_one hR
  obtain ⟨V, hV, l, compIdx, φ, hinj, hφ_pos, hφ_c1g, hcover, _, hgrad, hφ0, hgrad0⟩ :=
    composite_boundary_slab_coords ⟨zero_lt_one, le_rfl⟩ hR hcomp h0_fr
  exact ⟨hR, hcomp, h0_fr, V, hV, l, compIdx, φ, hinj, hφ_pos, hφ_c1g, hcover, hgrad, hφ0,
    hgrad0⟩

private lemma concentric_piece_inter_interiorSubdomain_nonempty (k : Fin 2) :
    (interior (compositeComponent concentricCompositeU concentricCompositeSub k) ∩
      EllipticPDE.interiorSubdomain concentricCompositeU 1).Nonempty := by
  fin_cases k <;> dsimp
  · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    have hp_norm : ‖p‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp [p]
    refine ⟨p, ?_, ?_⟩
    · rw [compositeComponent_concentric_zero]
      refine interior_maximal ?_ isOpen_ball (mem_ball_self (ε := (1 / 2 : ℝ)) (by norm_num))
      intro x hx; rw [mem_ball, dist_eq_norm] at hx
      have htri1 := norm_add_le (x - p) p
      rw [sub_add_cancel, hp_norm] at htri1
      refine ⟨by rw [mem_ball_zero_iff]; linarith, fun hx1 ↦ ?_⟩
      rw [mem_ball_zero_iff] at hx1
      have htri2 := norm_add_le x (p - x)
      rw [add_sub_cancel, hp_norm, norm_sub_rev] at htri2
      linarith
    · rw [EllipticPDE.mem_interiorSubdomain, concentricCompositeU_def]
      refine ⟨by rw [mem_ball_zero_iff, hp_norm]; norm_num, 3 / 2, by norm_num, fun x hx ↦ ?_⟩
      rw [mem_ball, dist_eq_norm] at hx; rw [mem_ball_zero_iff]
      have htri := norm_add_le (x - p) p
      rw [sub_add_cancel, hp_norm] at htri
      linarith
  · refine ⟨0, ?_, ?_⟩
    · rw [compositeComponent_concentric_one, isOpen_ball.interior_eq]
      exact mem_ball_self zero_lt_one
    · rw [EllipticPDE.mem_interiorSubdomain, concentricCompositeU_def]
      exact ⟨mem_ball_self (by norm_num), 4, by norm_num, Subset.rfl⟩

/-- Joint curved-inclusion non-vacuity demonstration for
`composite_piecewise_c1Holder_of_stronglyLegendre` on `(concentricCompositeU,
concentricCompositeSub)` (`U = B_4(0)`, `U₁ = B_1(0)`, `N = 2`, `γ = 1 / 2`, `θ = 4`, `μ = 1 / 2`,
`γ' = 1 / 6`, `ε = 1`) with `A = EllipticPDE.identityEllipticTensor 2 2` and a non-constant vector
weak solution `u` whose gradient satisfies `‖∇u⁰(x)‖ = 1 > 0` almost everywhere on `U`, while
both curved phase interiors `interior (W k) ∩ U₁` (`k = 0, 1`) are nonempty. -/
theorem nonvacuous_composite_piecewise_c1Holder_curved_inclusion :
    let R := radiusR0 2 (1 / 2) 4 1
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨concentricCompositeU, isOpen_concentricCompositeU⟩
    let W := compositeComponent (U : Set (EuclideanSpace ℝ (Fin 2))) concentricCompositeSub
    let A := EllipticPDE.identityEllipticTensor 2 2
    IsCompositeC1GammaDomain 2 (1 / 2) (80 * R) 4 (U : Set (EuclideanSpace ℝ (Fin 2)))
      concentricCompositeSub ∧
    EllipticPDE.IsStronglyLegendreElliptic (U : Set (EuclideanSpace ℝ (Fin 2))) 1 1 A ∧
    (∀ k : Fin 2,
      (interior (W k) ∩
        EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin 2))) 1).Nonempty) ∧
    ∃ (c : ℝ) (_ : 0 < c) (u : Fin 2 → TauCeti.W1p volume U 2)
      (u_rep : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      EllipticPDE.IsWeakDivergenceSystemSolution U A 0 0 u ∧
      (∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))),
        ‖TauCeti.W1p.gradient (u 0) x‖ = 1) ∧
      (∀ i, u_rep i =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))]
        TauCeti.W1p.value (u i)) ∧
      (∀ i k, EllipticPDE.IsC1HolderOn (1 / 6) (u_rep i)
        (interior (W k) ∩
          EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin 2))) 1)) ∧
      (∑ k, ∑ i, EllipticPDE.c1HolderNormOn (1 / 6) (u_rep i)
          (interior (W k) ∩
            EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin 2))) 1) ≤
        c * compositeClosureSourceNorm (1 / 6) U W u 0 0) ∧
      (∀ i, ∀ᵐ x ∂volume.restrict
          (EllipticPDE.interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin 2))) 1),
        ‖TauCeti.W1p.gradient (u i) x‖ ≤
          c * compositeClosureSourceNorm (1 / 6) U W u 0 0) := by
  let R := radiusR0 2 (1 / 2) 4 1
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨concentricCompositeU, isOpen_concentricCompositeU⟩
  let W := compositeComponent (U : Set (EuclideanSpace ℝ (Fin 2))) concentricCompositeSub
  let A := EllipticPDE.identityEllipticTensor 2 2
  have hγ : (1 / 2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  have hR : R ∈ Ioc 0 (radiusR0 2 (1 / 2) 4 1) :=
    ⟨(radiusR0_mem_Ioc 2 hγ.1 4 zero_lt_one).1, le_rfl⟩
  have hγ' : (1 / 6 : ℝ) ∈ Ioc 0 (min (1 / 2) ((1 / 2) / (2 * ((1 / 2) + 1)))) := by
    constructor <;> norm_num
  have hcomp : IsCompositeC1GammaDomain 2 (1 / 2) (80 * R) 4
      (U : Set (EuclideanSpace ℝ (Fin 2))) concentricCompositeSub :=
    isCompositeC1GammaDomain_concentric_of_le_radiusR0 hγ le_rfl zero_lt_one hR
  have hell : EllipticPDE.IsStronglyLegendreElliptic
      (U : Set (EuclideanSpace ℝ (Fin 2))) 1 1 A :=
    EllipticPDE.isStronglyLegendreElliptic_identityEllipticTensor 2 2 _
  obtain ⟨c, hc, hreg⟩ := composite_piecewise_c1Holder_of_stronglyLegendre (n := 2) (N := 2)
    (K := 1) le_rfl hγ (by norm_num) hR zero_lt_one le_rfl (by norm_num) hγ' zero_lt_one
    zero_le_one
  have hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2))) := by
    change Bornology.IsBounded concentricCompositeU
    rw [concentricCompositeU_def]; exact Metric.isBounded_ball
  let c_vec : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have hc0_norm : ‖c_vec 0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [c_vec]
  obtain ⟨u, _, hu_grad, hsol⟩ :=
    PaperLib.EllipticPDE.exists_affineProfile_w1p_solution hU_bdd c_vec 0
  have hA_cl : ∀ i j α β k,
      EllipticPDE.IsHolderBoundedOn (1 / 2) (A i j α β) (closure (W k)) ∧
        EllipticPDE.cHolderNormOn (1 / 6) (A i j α β) (closure (W k)) ≤ 1 := by
    intro i j α β k
    have hA_eq : A i j α β = fun _ ↦ if i = j ∧ α = β then (1 : ℝ) else 0 := by ext x; simp [A]
    rw [hA_eq]
    refine ⟨EllipticPDE.isHolderBoundedOn_const (1 / 2) _ _, ?_⟩
    rw [EllipticPDE.cHolderNormOn_def, EllipticPDE.holderSeminormOn_const, add_zero]
    refine EllipticPDE.supNormOn_le_of_forall_le zero_le_one fun _ _ ↦ ?_
    split_ifs <;> norm_num
  obtain ⟨u_rep, hu_ae, hu_c1, _, hu_c1_cl, _, hu_grad_cl⟩ :=
    hreg U concentricCompositeSub A u 0 0 hcomp hell hA_cl (fun _ ↦ MemLp.zero)
      (fun _ _ _ ↦ EllipticPDE.isHolderBoundedOn_const (1 / 2) (0 : ℝ) _) hsol
  have hu0_norm_ae :
      ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))),
        ‖TauCeti.W1p.gradient (u 0) x‖ = 1 := by
    filter_upwards [hu_grad 0] with x hx; rw [hx, hc0_norm]
  exact ⟨hcomp, hell, concentric_piece_inter_interiorSubdomain_nonempty,
    c, hc, u, u_rep, hsol, hu0_norm_ae, hu_ae, hu_c1, hu_c1_cl, hu_grad_cl⟩

end Papers.arxiv_2206_08291
