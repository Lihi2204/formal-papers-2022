module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shusen Ding, Dylan Helliwell, Gavin Pandya,
   Arya Yae, "Further Study on Domains and Quasihyperbolic Distances", arXiv:2207.08039v1,
   https://arxiv.org/abs/2207.08039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08039.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Order.Interval.Finite

/-!
# Essential Tubes and Quasihyperbolic Lower Bounds

Formalization of Sections 3.1–3.2 of Ding, Helliwell, Pandya, and Yae (*Further
Study on Domains and Quasihyperbolic Distances*, `arXiv:2207.08039v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.Tube`, `Papers.arxiv_2207_08039.Tube.localCoord`,
  `Papers.arxiv_2207_08039.Tube.toSet`, `Papers.arxiv_2207_08039.Tube.ends`,
  `Papers.arxiv_2207_08039.Tube.wall`, `Papers.arxiv_2207_08039.Tube.slice`: oriented
  Euclidean tubes and their local cylinder coordinates, ends, walls, and slices.
* `Papers.arxiv_2207_08039.IsEssentialTube`,
  `Papers.arxiv_2207_08039.boundaryDist_le_of_mem_essentialTube`: essential tubes for a domain
  $\Omega$ and the upper bound $\delta_\Omega(z) \le r$ on $\Omega_T$.
* `Papers.arxiv_2207_08039.lintegral_quasihyperbolicDist_rpow_ge_of_isEssentialTube`,
  `Papers.arxiv_2207_08039.not_isLsAveraging_of_essentialTubes`,
  `Papers.arxiv_2207_08039.essentialTubeSum`,
  `Papers.arxiv_2207_08039.not_isLsAveraging_of_essentialTubeSum_eq_top`: lower bound on the $L^s$
  quasihyperbolic integral over an essential tube and divergence criteria for ruling out
  `MeasureTheory.IsLsAveraging`.

## Source correspondence

* Section 3.1 of `domains.tex`: `Tube`, `IsEssentialTube`.
* Section 3.2, first theorem and Corollary :
  `lintegral_quasihyperbolicDist_rpow_ge_of_isEssentialTube`,
  `not_isLsAveraging_of_essentialTubes`, `essentialTubeSum`,
  `not_isLsAveraging_of_essentialTubeSum_eq_top`.

## Formalization Notes

* In Section 3.2 of `domains.tex` (first theorem display), the
  displayed integrand literally writes $k(z, z_0; \Omega_T)$ even though $z_0 \in \Omega \setminus
  \Omega_T$. The proof actually bounds $k(z, z_0; \Omega)$, which is formalized here; with
  $k(z, z_0; \Omega_T)$, `quasihyperbolicEDist ΩT z z₀ = ⊤` (and `.toReal` totalization sets
  `quasihyperbolicDist ΩT z z₀ = 0`, making the integral `0`) because no curve in $\Omega_T$ joins
  $z \in \Omega_T$ to $z_0 \notin \Omega_T$.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2207_08039

/-! ### 1. Tubes and Essential Tubes -/

section EssentialTubeDefs

/-- An oriented Euclidean cylinder `[0, l] × closedBall 0 r` in `EuclideanSpace ℝ (Fin (m + 1))`
with length `l > 0`, cross-sectional radius `r > 0`, origin `origin`, and linear isometry
`orient`. -/
structure Tube (m : ℕ) where
  /-- Axial length `l > 0` of the cylinder. -/
  l : ℝ
  /-- Cross-sectional radius `r > 0` of the cylinder. -/
  r : ℝ
  hl : 0 < l
  hr : 0 < r
  /-- Basepoint corresponding to `(0, 0)` in local cylinder coordinates. -/
  origin : EuclideanSpace ℝ (Fin (m + 1))
  /-- Orthogonal orientation linear isometry mapping the standard axis to the tube axis. -/
  orient : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))

/-- Measurable equivalence mapping a point `z : EuclideanSpace ℝ (Fin (m + 1))` to its local
cylindrical coordinates `(t, y) : ℝ × EuclideanSpace ℝ (Fin m)` along `T`. -/
noncomputable def Tube.localCoord {m : ℕ} (T : Tube m) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  ((Homeomorph.addLeft (-T.origin)).toMeasurableEquiv.trans
    T.orient.symm.toHomeomorph.toMeasurableEquiv).trans (splitFirstEquiv m).symm

@[simp, grind =]
theorem Tube.localCoord_apply {m : ℕ} (T : Tube m) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    T.localCoord z = (splitFirstEquiv m).symm (T.orient.symm (z - T.origin)) := by
  change (splitFirstEquiv m).symm (T.orient.symm (-T.origin + z)) = _
  rw [neg_add_eq_sub]

@[simp, grind =]
theorem Tube.localCoord_symm_apply {m : ℕ} (T : Tube m) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    T.localCoord.symm p = T.origin + T.orient (splitFirstEquiv m p) := by
  change -(-T.origin) + T.orient (splitFirstEquiv m p) = _
  rw [neg_neg]

theorem Tube.measurePreserving_localCoord {m : ℕ} (T : Tube m) :
    MeasurePreserving T.localCoord volume volume := by
  refine (measurePreserving_splitFirstEquiv m).symm.comp ?_
  refine T.orient.symm.measurePreserving.comp ?_
  simpa using measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
    (-T.origin)

theorem Tube.continuous_localCoord {m : ℕ} (T : Tube m) : Continuous T.localCoord := by
  have heq : (T.localCoord : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin m)) =
      fun z ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m)))
        ((splitFirstLIE m).symm (T.orient.symm (z - T.origin))) := by
    ext z
    · simp
    · simp
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).continuous.comp
    ((splitFirstLIE m).symm.continuous.comp
      (T.orient.symm.continuous.comp (continuous_id.sub continuous_const)))

theorem Tube.continuous_localCoord_symm {m : ℕ} (T : Tube m) : Continuous T.localCoord.symm := by
  have heq : (T.localCoord.symm : ℝ × EuclideanSpace ℝ (Fin m) → _) =
      fun p ↦ T.origin + T.orient (splitFirstLIE m
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).symm p)) := by
    ext p i
    simp [Tube.localCoord_symm_apply]
    rfl
  rw [heq]
  exact continuous_const.add (T.orient.continuous.comp ((splitFirstLIE m).continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous))

/-- The underlying closed cylinder subset of a tube `T`. -/
noncomputable def Tube.toSet {m : ℕ} (T : Tube m) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  T.localCoord.symm '' (Icc 0 T.l ×ˢ closedBall 0 T.r)

/-- The union of the two closed ends `{0, l} × D_r^m` of a tube `T`. -/
noncomputable def Tube.ends {m : ℕ} (T : Tube m) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  T.localCoord.symm '' ({0, T.l} ×ˢ closedBall 0 T.r)

/-- The lateral wall `[0, l] × ∂D_r^m` of a tube `T`. -/
noncomputable def Tube.wall {m : ℕ} (T : Tube m) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  T.localCoord.symm '' (Icc 0 T.l ×ˢ sphere 0 T.r)

/-- The `t`-th cross-sectional slice of `ΩT` in `EuclideanSpace ℝ (Fin m)`. -/
def Tube.slice {m : ℕ} (T : Tube m) (ΩT : Set (EuclideanSpace ℝ (Fin (m + 1)))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {y | T.origin + T.orient (splitFirstEquiv m (t, y)) ∈ ΩT}

@[simp, grind =]
theorem Tube.mem_toSet {m : ℕ} (T : Tube m) {z : EuclideanSpace ℝ (Fin (m + 1))} :
    z ∈ T.toSet ↔ (T.localCoord z).1 ∈ Icc 0 T.l ∧ (T.localCoord z).2 ∈ closedBall 0 T.r := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro hz
    exact ⟨T.localCoord z, hz, T.localCoord.symm_apply_apply z⟩

@[simp, grind =]
theorem Tube.mem_ends {m : ℕ} (T : Tube m) {z : EuclideanSpace ℝ (Fin (m + 1))} :
    z ∈ T.ends ↔ ((T.localCoord z).1 = 0 ∨ (T.localCoord z).1 = T.l) ∧
      (T.localCoord z).2 ∈ closedBall 0 T.r := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro hz
    exact ⟨T.localCoord z, hz, T.localCoord.symm_apply_apply z⟩

@[simp, grind =]
theorem Tube.mem_wall {m : ℕ} (T : Tube m) {z : EuclideanSpace ℝ (Fin (m + 1))} :
    z ∈ T.wall ↔ (T.localCoord z).1 ∈ Icc 0 T.l ∧ (T.localCoord z).2 ∈ sphere 0 T.r := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro hz
    exact ⟨T.localCoord z, hz, T.localCoord.symm_apply_apply z⟩

@[simp, grind =]
theorem Tube.mem_slice {m : ℕ} (T : Tube m) (ΩT : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    y ∈ T.slice ΩT t ↔ T.localCoord.symm (t, y) ∈ ΩT := by
  simp [Tube.slice, Tube.localCoord_symm_apply]

theorem Tube.isClosed_toSet {m : ℕ} (T : Tube m) : IsClosed T.toSet := by
  have heq : T.toSet = T.localCoord ⁻¹' (Icc 0 T.l ×ˢ closedBall 0 T.r) := by
    ext z; simp
  rw [heq]
  exact (isClosed_Icc.prod isClosed_closedBall).preimage T.continuous_localCoord

theorem Tube.wall_subset_toSet {m : ℕ} (T : Tube m) : T.wall ⊆ T.toSet := by
  intro z hz
  rw [Tube.mem_wall] at hz
  exact T.mem_toSet.mpr ⟨hz.1, sphere_subset_closedBall hz.2⟩

theorem Tube.dist_localCoord_symm_eq {m : ℕ} (T : Tube m) (t : ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    dist (T.localCoord.symm (t, y₁)) (T.localCoord.symm (t, y₂)) = dist y₁ y₂ := by
  rw [Tube.localCoord_symm_apply, Tube.localCoord_symm_apply, dist_add_left,
    T.orient.isometry.dist_eq, dist_eq_norm, dist_eq_norm]
  have hdiff : splitFirstEquiv m (t, y₁) - splitFirstEquiv m (t, y₂) =
      splitFirstLIE m (WithLp.toLp 2 (0, y₁ - y₂)) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  rw [hdiff, (splitFirstLIE m).norm_map, EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2]
  simp [EuclideanSpace.norm_sq_eq]

theorem Tube.localCoord_symm_affine {m : ℕ} (T : Tube m) (t τ : ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    (1 - τ) • T.localCoord.symm (t, y₁) + τ • T.localCoord.symm (t, y₂) =
      T.localCoord.symm (t, (1 - τ) • y₁ + τ • y₂) := by
  rw [Tube.localCoord_symm_apply, Tube.localCoord_symm_apply, Tube.localCoord_symm_apply]
  have hsplit : (1 - τ) • splitFirstEquiv m (t, y₁) + τ • splitFirstEquiv m (t, y₂) =
      splitFirstEquiv m (t, (1 - τ) • y₁ + τ • y₂) := by
    apply (WithLp.equiv 2 (Fin (m + 1) → ℝ)).injective
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp; ring
    · simp
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, sub_add_cancel, one_smul]
  congr 1
  rw [← map_smul T.orient, ← map_smul T.orient, ← map_add T.orient, hsplit]

/-- An essential tube `(T, ΩT, c)` for `Ω`: `ΩT` is a connected component of `T.toSet ∩ Ω`
disjoint from `T.wall`, and every cross-sectional slice for `t ∈ [0, T.l]` has `m`-dimensional
volume at least `c * unitBallVol m * T.r ^ m` with `c > 0`. -/
def IsEssentialTube {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) (T : Tube m)
    (ΩT : Set (EuclideanSpace ℝ (Fin (m + 1)))) (c : ℝ) : Prop :=
  ΩT ⊆ T.toSet ∩ Ω ∧
    IsConnected ΩT ∧
    (∀ C, C ⊆ T.toSet ∩ Ω → IsConnected C → ΩT ⊆ C → C = ΩT) ∧
    Disjoint ΩT T.wall ∧
    0 < c ∧
    ∀ t ∈ Icc 0 T.l, ENNReal.ofReal (c * unitBallVol m * T.r ^ m) ≤ volume (T.slice ΩT t)

theorem isEssentialTube_def {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) (T : Tube m)
    (ΩT : Set (EuclideanSpace ℝ (Fin (m + 1)))) (c : ℝ) :
    IsEssentialTube Ω T ΩT c =
      (ΩT ⊆ T.toSet ∩ Ω ∧
        IsConnected ΩT ∧
        (∀ C, C ⊆ T.toSet ∩ Ω → IsConnected C → ΩT ⊆ C → C = ΩT) ∧
        Disjoint ΩT T.wall ∧
        0 < c ∧
        ∀ t ∈ Icc 0 T.l, ENNReal.ofReal (c * unitBallVol m * T.r ^ m) ≤ volume (T.slice ΩT t)) :=
  rfl

@[simp, grind =]
theorem isEssentialTube_iff {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Tube m}
    {ΩT : Set (EuclideanSpace ℝ (Fin (m + 1)))} {c : ℝ} :
    IsEssentialTube Ω T ΩT c ↔
      ΩT ⊆ T.toSet ∩ Ω ∧
        IsConnected ΩT ∧
        (∀ C, C ⊆ T.toSet ∩ Ω → IsConnected C → ΩT ⊆ C → C = ΩT) ∧
        Disjoint ΩT T.wall ∧
        0 < c ∧
        ∀ t ∈ Icc 0 T.l, ENNReal.ofReal (c * unitBallVol m * T.r ^ m) ≤ volume (T.slice ΩT t) :=
  Iff.rfl

namespace IsEssentialTube

variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Tube m}
  {ΩT : Set (EuclideanSpace ℝ (Fin (m + 1)))} {c : ℝ}

theorem subset_inter (h : IsEssentialTube Ω T ΩT c) : ΩT ⊆ T.toSet ∩ Ω := h.1
theorem subset_toSet (h : IsEssentialTube Ω T ΩT c) : ΩT ⊆ T.toSet := h.1.trans inter_subset_left
theorem subset_domain (h : IsEssentialTube Ω T ΩT c) : ΩT ⊆ Ω := h.1.trans inter_subset_right
theorem isConnected (h : IsEssentialTube Ω T ΩT c) : IsConnected ΩT := h.2.1
theorem maximal (h : IsEssentialTube Ω T ΩT c) :
    ∀ C, C ⊆ T.toSet ∩ Ω → IsConnected C → ΩT ⊆ C → C = ΩT := h.2.2.1
theorem disjoint_wall (h : IsEssentialTube Ω T ΩT c) : Disjoint ΩT T.wall := h.2.2.2.1
theorem c_pos (h : IsEssentialTube Ω T ΩT c) : 0 < c := h.2.2.2.2.1
theorem slice_volume_ge (h : IsEssentialTube Ω T ΩT c) :
    ∀ t ∈ Icc 0 T.l, ENNReal.ofReal (c * unitBallVol m * T.r ^ m) ≤ volume (T.slice ΩT t) :=
  h.2.2.2.2.2

theorem closure_inter_eq (h : IsEssentialTube Ω T ΩT c) : closure ΩT ∩ Ω = ΩT := by
  refine Subset.antisymm (fun w hw ↦ ?_) (Set.subset_inter subset_closure h.subset_domain)
  have hwT : w ∈ T.toSet := T.isClosed_toSet.closure_subset_iff.mpr h.subset_toSet hw.1
  have hpre : IsPreconnected (insert w ΩT) :=
    h.isConnected.isPreconnected.subset_closure (subset_insert w ΩT)
      (insert_subset hw.1 subset_closure)
  have hconn : IsConnected (insert w ΩT) := ⟨⟨w, mem_insert w ΩT⟩, hpre⟩
  have hsub : insert w ΩT ⊆ T.toSet ∩ Ω := by
    rintro u (rfl | hu)
    · exact ⟨hwT, hw.2⟩
    · exact h.subset_inter hu
  have heq := h.maximal (insert w ΩT) hsub hconn (subset_insert w ΩT)
  exact heq ▸ mem_insert w ΩT

theorem measurableSet (h : IsEssentialTube Ω T ΩT c) (hΩ : IsOpen Ω) : MeasurableSet ΩT := by
  rw [← h.closure_inter_eq]
  exact isClosed_closure.measurableSet.inter hΩ.measurableSet

theorem nhds_of_interior_coord (h : IsEssentialTube Ω T ΩT c) (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin (m + 1))} (hw : w ∈ ΩT) (ht : (T.localCoord w).1 ∈ Ioo 0 T.l) :
    ΩT ∈ 𝓝 w := by
  have hwT : w ∈ T.toSet := h.subset_toSet hw
  have hw_wall : w ∉ T.wall := Set.disjoint_left.mp h.disjoint_wall hw
  have hy_lt : (T.localCoord w).2 ∈ ball (0 : EuclideanSpace ℝ (Fin m)) T.r := by
    have hcb : (T.localCoord w).2 ∈ closedBall 0 T.r := (T.mem_toSet.mp hwT).2
    have hsp : (T.localCoord w).2 ∉ sphere (0 : EuclideanSpace ℝ (Fin m)) T.r := fun hs ↦
      hw_wall (T.mem_wall.mpr ⟨(T.mem_toSet.mp hwT).1, hs⟩)
    rw [mem_ball]
    rw [mem_closedBall] at hcb
    rw [mem_sphere] at hsp
    exact lt_of_le_of_ne hcb hsp
  let U : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (T.localCoord ⁻¹' (Ioo 0 T.l ×ˢ ball 0 T.r)) ∩ Ω
  have hU_open : IsOpen U :=
    ((isOpen_Ioo.prod isOpen_ball).preimage T.continuous_localCoord).inter hΩ
  have hwU : w ∈ U := ⟨⟨ht, hy_lt⟩, h.subset_domain hw⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open w hwU
  have hU_sub : U ⊆ T.toSet ∩ Ω := by
    intro u hu
    exact ⟨T.mem_toSet.mpr ⟨Ioo_subset_Icc_self hu.1.1, ball_subset_closedBall hu.1.2⟩, hu.2⟩
  have hunion_pre : IsPreconnected (ΩT ∪ ball w δ) :=
    h.isConnected.isPreconnected.union w hw (mem_ball_self hδ) (convex_ball w δ).isPreconnected
  have hunion_conn : IsConnected (ΩT ∪ ball w δ) := ⟨⟨w, Or.inl hw⟩, hunion_pre⟩
  have heq := h.maximal (ΩT ∪ ball w δ)
    (union_subset h.subset_inter (hball.trans hU_sub)) hunion_conn subset_union_left
  refine mem_of_superset (ball_mem_nhds w hδ) ?_
  rw [← heq]
  exact subset_union_right

end IsEssentialTube

end EssentialTubeDefs

/-! ### 2. Boundary Distance and Quasihyperbolic Lower Bounds -/

section TubeLowerBound

/-- Every point `z ∈ ΩT` of an essential tube `(T, ΩT, c)` in dimension `m + 1 ≥ 2` has boundary
distance at most the cross-sectional radius `T.r`. -/
theorem boundaryDist_le_of_mem_essentialTube {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Tube m}
    {ΩT : Set (EuclideanSpace ℝ (Fin (m + 1)))} {c : ℝ}
    (hT : IsEssentialTube Ω T ΩT c) {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ ΩT) :
    boundaryDist Ω z ≤ T.r := by
  let t : ℝ := (T.localCoord z).1
  let y : EuclideanSpace ℝ (Fin m) := (T.localCoord z).2
  have htz : t ∈ Icc 0 T.l := (T.mem_toSet.mp (hT.subset_toSet hz)).1
  have hy_norm : ‖y‖ ≤ T.r := by
    have hmem : (T.localCoord z).2 ∈ closedBall 0 T.r := (T.mem_toSet.mp (hT.subset_toSet hz)).2
    rw [mem_closedBall, dist_zero_right] at hmem
    exact hmem
  let i₀ : Fin m := ⟨0, hm⟩
  let u : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin m, ‖u i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [u]
      · intro b _ hb
        simp [u, hb]
      · simp
    rw [hsum, Real.sqrt_one]
  let w₀ : EuclideanSpace ℝ (Fin m) := if y = 0 then T.r • u else (T.r / ‖y‖) • y
  have hw₀_norm : ‖w₀‖ = T.r := by
    by_cases hy0 : y = 0
    · simp [w₀, hy0, norm_smul, hu_norm, abs_of_pos T.hr]
    · simp only [w₀, hy0, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos T.hr, abs_norm]
      exact div_mul_cancel₀ T.r (norm_ne_zero_iff.mpr hy0)
  have hdist_yw₀ : dist y w₀ ≤ T.r := by
    by_cases hy0 : y = 0
    · simp [w₀, hy0, dist_zero_left, norm_smul, hu_norm, abs_of_pos T.hr]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [dist_eq_norm]
      have hsub : y - w₀ = (1 - T.r / ‖y‖) • y := by
        simp [w₀, hy0, sub_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr
        ((one_le_div hyn).mpr hy_norm)), neg_sub, sub_mul, div_mul_cancel₀ _ hyn.ne', one_mul]
      linarith [hyn]
  let w : EuclideanSpace ℝ (Fin (m + 1)) := T.localCoord.symm (t, w₀)
  have hw_wall : w ∈ T.wall := by
    refine T.mem_wall.mpr ?_
    simpa [w, mem_sphere, dist_zero_right] using ⟨htz, hw₀_norm⟩
  have hzw_dist : dist z w ≤ T.r := by
    have hz_eq : z = T.localCoord.symm (t, y) := (T.localCoord.symm_apply_apply z).symm
    conv_lhs => rw [hz_eq]
    dsimp [w]
    rwa [T.dist_localCoord_symm_eq t y w₀]
  let γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun τ ↦ (1 - τ) • z + τ • w
  have hγ_toSet : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ T.toSet := by
    intro τ hτ
    have hz_eq : z = T.localCoord.symm (t, y) := (T.localCoord.symm_apply_apply z).symm
    have hγ_eq : γ τ = T.localCoord.symm (t, (1 - τ) • y + τ • w₀) := by
      dsimp [γ, w]
      conv_lhs => rw [hz_eq]
      exact T.localCoord_symm_affine t τ y w₀
    rw [hγ_eq, T.mem_toSet]
    simp only [MeasurableEquiv.apply_symm_apply]
    refine ⟨htz, (convex_closedBall 0 T.r)
      (by simpa [mem_closedBall, dist_zero_right] using hy_norm)
      (by simp [mem_closedBall, dist_zero_right, hw₀_norm]) (sub_nonneg.mpr hτ.2) hτ.1 (by ring)⟩
  have hex_out : ∃ τ ∈ Icc (0 : ℝ) 1, γ τ ∉ Ω := by
    by_contra h_all
    push Not at h_all
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hseg_conn : IsConnected (γ '' Icc 0 1) :=
      (isConnected_Icc zero_le_one).image γ hγ_cont.continuousOn
    have hz_seg : z ∈ γ '' Icc 0 1 := ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ]⟩
    have hunion_conn : IsConnected (ΩT ∪ γ '' Icc 0 1) :=
      ⟨⟨z, Or.inl hz⟩, hT.isConnected.isPreconnected.union z hz hz_seg hseg_conn.isPreconnected⟩
    have hunion_sub : ΩT ∪ γ '' Icc 0 1 ⊆ T.toSet ∩ Ω := by
      refine union_subset hT.subset_inter ?_
      rintro u ⟨τ, hτ, rfl⟩
      exact ⟨hγ_toSet τ hτ, h_all τ hτ⟩
    have heq := hT.maximal (ΩT ∪ γ '' Icc 0 1) hunion_sub hunion_conn subset_union_left
    have hw_in : w ∈ ΩT := by
      rw [← heq]
      exact Or.inr ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ]⟩
    exact Set.disjoint_left.mp hT.disjoint_wall hw_in hw_wall
  obtain ⟨τ, hτ, hτ_out⟩ := hex_out
  refine (boundaryDist_le_dist_of_notMem hτ_out).trans ?_
  have hdist_γ : dist z (γ τ) = τ * dist z w := by
    dsimp [γ]
    rw [dist_eq_norm, show z - ((1 - τ) • z + τ • w) = τ • (z - w) by module,
      norm_smul, Real.norm_of_nonneg hτ.1, ← dist_eq_norm]
  rw [hdist_γ]
  calc τ * dist z w ≤ 1 * T.r := mul_le_mul hτ.2 hzw_dist dist_nonneg zero_le_one
    _ = T.r := one_mul _

private lemma point_quasihyperbolicDist_ge_of_isEssentialTube {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩc : Ωᶜ.Nonempty) {T : Tube m} {ΩT : Set (EuclideanSpace ℝ (Fin (m + 1)))} {c : ℝ}
    (hT : IsEssentialTube Ω T ΩT c) {z z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ ΩT) (hz₀ : z₀ ∈ Ω) (hz₀T : z₀ ∉ ΩT) :
    min ((T.localCoord z).1 / T.r) ((T.l - (T.localCoord z).1) / T.r) ≤
      quasihyperbolicDist Ω z z₀ := by
  have hz_mem : z ∈ Ω := hT.subset_domain hz
  have hfin : quasihyperbolicEDist Ω z z₀ ≠ ⊤ :=
    (quasihyperbolicEDist_lt_top hΩ_open hΩ_conn hΩc hz_mem hz₀).ne
  rw [quasihyperbolicDist_def, ← ENNReal.ofReal_le_iff_le_toReal hfin, quasihyperbolicEDist_def]
  refine le_iInf fun γ ↦ le_iInf fun hγ0 ↦ le_iInf fun hγ1 ↦ le_iInf fun hγ_pc1 ↦
    le_iInf fun hγ_mem ↦ ENNReal.ofReal_le_ofReal ?_
  let x₁ : ℝ := (T.localCoord z).1
  have hx₁_icc : x₁ ∈ Icc 0 T.l := (T.mem_toSet.mp (hT.subset_toSet hz)).1
  rcases hx₁_icc.1.eq_or_lt with hx0 | hx0_pos
  · refine (min_le_left _ _).trans ?_
    rw [show (T.localCoord z).1 = 0 from hx0.symm, zero_div]
    exact quasihyperbolicLength_nonneg _ _ _ _
  rcases hx₁_icc.2.eq_or_lt with hxl | hxl_lt
  · refine (min_le_right _ _).trans ?_
    rw [show (T.localCoord z).1 = T.l from hxl, sub_self, zero_div]
    exact quasihyperbolicLength_nonneg _ _ _ _
  let Sout : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ ΩT}
  have h1_Sout : (1 : ℝ) ∈ Sout := ⟨right_mem_Icc.mpr zero_le_one, by rwa [hγ1]⟩
  have hSout_bdd : BddBelow Sout := ⟨0, fun _ ht ↦ ht.1.1⟩
  let β : ℝ := sInf Sout
  have hβ1 : β ≤ 1 := csInf_le hSout_bdd h1_Sout
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := uIcc_of_le (zero_le_one' ℝ) ▸ hγ_pc1.continuousOn
  have hΩT_nhds0 : ΩT ∈ 𝓝 (γ 0) := by
    rw [hγ0]
    exact hT.nhds_of_interior_coord hΩ_open hz ⟨hx0_pos, hxl_lt⟩
  have hδ_pos : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, t < δ → γ t ∈ ΩT := by
    have hcont0 := (hγ_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto hΩT_nhds0
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hcont0
    obtain ⟨δ, hδ, hball⟩ := hcont0
    refine ⟨δ, hδ, fun t ht hlt ↦ hball ⟨?_, ht⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := hδ_pos
  have hβ_pos : 0 < β := lt_of_lt_of_le hδ_pos (le_csInf ⟨1, h1_Sout⟩ fun t ht ↦ by
    by_contra! hlt
    exact ht.2 (hδ t ht.1 hlt))
  have hγ_in : ∀ t ∈ Ico 0 β, γ t ∈ ΩT := fun t ht ↦ by
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hβ1⟩
    by_contra hnot
    exact (csInf_le hSout_bdd ⟨ht1, hnot⟩).not_gt ht.2
  have hγβ_mem : γ β ∈ ΩT := by
    rw [← hT.closure_inter_eq]
    refine ⟨?_, hγ_mem β ⟨hβ_pos.le, hβ1⟩⟩
    let tseq : ℕ → ℝ := fun n ↦ β - β / (n + 2)
    have htseq_in : ∀ n : ℕ, tseq n ∈ Ico 0 β := fun n ↦ by
      have hn : (2 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : β / (n + 2 : ℝ) ≤ β / 2 := div_le_div_of_nonneg_left hβ_pos.le (by norm_num) hn
      exact ⟨by dsimp [tseq]; linarith,
        by dsimp [tseq]; linarith [div_pos hβ_pos (by positivity : (0 : ℝ) < n + 2)]⟩
    have htseq_tend : Tendsto tseq atTop (𝓝[Icc (0 : ℝ) 1] β) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦
        ⟨(htseq_in n).1, (htseq_in n).2.le.trans hβ1⟩⟩
      simpa [tseq] using tendsto_const_nhds.sub
        ((tendsto_const_div_atTop_nhds_zero_nat β).comp (tendsto_add_atTop_nat 2))
    exact mem_closure_of_tendsto ((hγ_cont β ⟨hβ_pos.le, hβ1⟩).tendsto.comp htseq_tend)
      (.of_forall fun n ↦ hγ_in (tseq n) (htseq_in n))
  have hγβ_end : (T.localCoord (γ β)).1 = 0 ∨ (T.localCoord (γ β)).1 = T.l := by
    have hβ_icc := (T.mem_toSet.mp (hT.subset_toSet hγβ_mem)).1
    by_contra hnot
    push Not at hnot
    have hβ_ioo : (T.localCoord (γ β)).1 ∈ Ioo 0 T.l :=
      ⟨lt_of_le_of_ne hβ_icc.1 hnot.1.symm, lt_of_le_of_ne hβ_icc.2 hnot.2⟩
    have hβ_lt1 : β < 1 := lt_of_le_of_ne hβ1 fun heq ↦ hz₀T (by rwa [← hγ1, ← heq])
    have hcontβ := (hγ_cont β ⟨hβ_pos.le, hβ1⟩).tendsto
      (hT.nhds_of_interior_coord hΩ_open hγβ_mem hβ_ioo)
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hcontβ
    obtain ⟨ε, hε, hball⟩ := hcontβ
    let η := min ε (1 - β)
    have hη : 0 < η := lt_min hε (sub_pos.mpr hβ_lt1)
    have hle : β + η ≤ β := le_csInf ⟨1, h1_Sout⟩ fun t ht ↦ by
      by_contra! hlt
      rcases lt_or_ge t β with hltβ | hgeβ
      · exact ht.2 (hγ_in t ⟨ht.1.1, hltβ⟩)
      · have hdist : t ∈ ball β ε := by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgeβ)]
          linarith [min_le_left ε (1 - β)]
        exact ht.2 (hball ⟨hdist, ht.1⟩)
    linarith
  let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).comp
      T.orient.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun w ↦ L (w - T.origin)
  have hφ_eq : ∀ w, φ w = (T.localCoord w).1 := fun w ↦ by
    simp [φ, L, Tube.localCoord_apply]
  have hL_norm : ∀ v, |L v| ≤ ‖v‖ := fun v ↦ by
    have h0 := PiLp.norm_apply_le (T.orient.symm v) 0
    simpa [L, T.orient.symm.norm_map, Real.norm_eq_abs] using h0
  have hint01 : IntervalIntegrable (fun t ↦ quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖)
      volume 0 1 :=
    intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hΩ_open hΩc hγ_pc1
      (uIcc_of_le (zero_le_one' ℝ) ▸ hγ_mem)
  have hsub_uIcc : uIcc 0 β ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hβ_pos.le, uIcc_of_le (zero_le_one' ℝ)]
    exact Icc_subset_Icc_right hβ1
  have hγβ_pc1 : TauCeti.IsPiecewiseC1On γ 0 β := hγ_pc1.mono hsub_uIcc
  obtain ⟨p, -, hC1⟩ := hγβ_pc1.exists_breakpoints
  have hdisp : |φ (γ β) - φ (γ 0)| ≤ T.r * quasihyperbolicLength Ω γ 0 β := by
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p)
      (Q := fun c d ↦ |φ (γ d) - φ (γ c)| ≤ T.r * quasihyperbolicLength Ω γ c d)
      (fun c d hcd hsub hdisj ↦ ?_) (fun c k d hck hkd hsub h₁ h₂ ↦ ?_) hβ_pos.le Subset.rfl
    · rcases hcd.eq_or_lt with rfl | hlt
      · simp
      have hsubu : Icc c d ⊆ uIcc 0 β := uIcc_of_le hβ_pos.le ▸ hsub
      have hc1 : ContDiffOn ℝ 1 γ (Icc c d) := hC1 c d hsubu hdisj
      have hφ_cont : ContDiff ℝ 1 φ :=
        L.contDiff.comp (contDiff_id.sub contDiff_const)
      have hφγ_c1 : ContDiffOn ℝ 1 (φ ∘ γ) (Icc c d) :=
        hφ_cont.contDiffOn.comp hc1 (mapsTo_univ _ _)
      have hderiv_cont : ContinuousOn (derivWithin (φ ∘ γ) (Icc c d)) (Icc c d) :=
        hφγ_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
      have hderiv_at : ∀ t ∈ Ioo c d, HasDerivAt (φ ∘ γ) (derivWithin (φ ∘ γ) (Icc c d) t) t :=
        fun t ht ↦ by
          have hnhds : Icc c d ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
          have hd := (hφγ_c1.differentiableOn one_ne_zero).differentiableAt hnhds
          simpa only [derivWithin_of_mem_nhds hnhds] using hd.hasDerivAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hφγ_c1.continuousOn
        hderiv_at (hderiv_cont.intervalIntegrable_of_Icc hlt.le)
      have hpt : ∀ t ∈ Ioo c d, |derivWithin (φ ∘ γ) (Icc c d) t| ≤
          T.r * (quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖) := fun t ht ↦ by
        have hnhds : Icc c d ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
        have hγt : DifferentiableAt ℝ γ t :=
          (hc1.differentiableOn one_ne_zero).differentiableAt hnhds
        have hφ_d : HasFDerivAt φ L (γ t) := by
          have hsub_d : HasFDerivAt (fun w ↦ L w - L T.origin) L (γ t) :=
            L.hasFDerivAt.sub_const (L T.origin)
          exact hsub_d.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [φ])
        have hcomp : HasDerivAt (φ ∘ γ) (L (deriv γ t)) t :=
          hφ_d.comp_hasDerivAt t hγt.hasDerivAt
        rw [derivWithin_of_mem_nhds hnhds, hcomp.deriv]
        have ht_ico : t ∈ Ico 0 β := ⟨(hsub (Ioo_subset_Icc_self ht)).1,
          lt_of_lt_of_le ht.2 (hsub (right_mem_Icc.mpr hlt.le)).2⟩
        have hγt_ΩT : γ t ∈ ΩT := hγ_in t ht_ico
        have hbd : boundaryDist Ω (γ t) ≤ T.r := boundaryDist_le_of_mem_essentialTube hm hT hγt_ΩT
        have hbd_pos : 0 < boundaryDist Ω (γ t) :=
          boundaryDist_pos_of_isOpen hΩ_open hΩc (hT.subset_domain hγt_ΩT)
        have hmul : 1 ≤ T.r * quasihyperbolicDensity Ω (γ t) := by
          rw [quasihyperbolicDensity_def, ← div_eq_mul_inv]
          exact (one_le_div hbd_pos).mpr hbd
        calc |L (deriv γ t)| ≤ ‖deriv γ t‖ := hL_norm _
          _ = 1 * ‖deriv γ t‖ := (one_mul _).symm
          _ ≤ (T.r * quasihyperbolicDensity Ω (γ t)) * ‖deriv γ t‖ :=
              mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
          _ = T.r * (quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖) := mul_assoc _ _ _
      have hint_sub : IntervalIntegrable
          (fun t ↦ T.r * (quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖)) volume c d :=
        (hint01.mono_set ((uIcc_of_le hlt.le ▸ hsubu).trans hsub_uIcc)).const_mul T.r
      have hint_le : ∫ t in c..d, |derivWithin (φ ∘ γ) (Icc c d) t| ≤
          ∫ t in c..d, T.r * (quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖) := by
        rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_mono_on
          ((hderiv_cont.abs.intervalIntegrable_of_Icc hlt.le).1.mono_set Ioo_subset_Ioc_self)
          (hint_sub.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo hpt
      calc |φ (γ d) - φ (γ c)| = |(φ ∘ γ) d - (φ ∘ γ) c| := rfl
        _ = |∫ t in c..d, derivWithin (φ ∘ γ) (Icc c d) t| := by rw [hftc]
        _ ≤ ∫ t in c..d, |derivWithin (φ ∘ γ) (Icc c d) t| :=
            intervalIntegral.abs_integral_le_integral_abs hlt.le
        _ ≤ ∫ t in c..d, T.r * (quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖) := hint_le
        _ = T.r * quasihyperbolicLength Ω γ c d := by
            rw [intervalIntegral.integral_const_mul, quasihyperbolicLength_def,
              TauCeti.densityLength_def, intervalIntegral.integral_of_le hlt.le,
              uIcc_of_le hlt.le, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    · have hadd := quasihyperbolicLength_add (mem_uIcc_of_le hck hkd)
        (hint01.mono_set ((uIcc_of_le (hck.trans hkd) ▸ (uIcc_of_le hβ_pos.le ▸ hsub)).trans
          hsub_uIcc))
      calc |φ (γ d) - φ (γ c)| = |(φ (γ d) - φ (γ k)) + (φ (γ k) - φ (γ c))| := by ring_nf
        _ ≤ |φ (γ d) - φ (γ k)| + |φ (γ k) - φ (γ c)| := abs_add_le _ _
        _ ≤ T.r * quasihyperbolicLength Ω γ k d + T.r * quasihyperbolicLength Ω γ c k :=
            add_le_add h₂ h₁
        _ = T.r * quasihyperbolicLength Ω γ c d := by
            rw [← mul_add, add_comm (quasihyperbolicLength Ω γ k d), hadd]
  have hlen_le : quasihyperbolicLength Ω γ 0 β ≤ quasihyperbolicLength Ω γ 0 1 := by
    have hadd := quasihyperbolicLength_add
      (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact ⟨hβ_pos.le, hβ1⟩) hint01
    linarith [quasihyperbolicLength_nonneg Ω γ β 1]
  have hmin_le : min (x₁ / T.r) ((T.l - x₁) / T.r) ≤ |φ (γ β) - φ (γ 0)| / T.r := by
    rw [hφ_eq, hφ_eq, hγ0]
    rcases hγβ_end with h0 | hl
    · refine (min_le_left _ _).trans (div_le_div_of_nonneg_right ?_ T.hr.le)
      rw [h0, zero_sub, abs_neg, abs_of_pos hx0_pos]
    · refine (min_le_right _ _).trans (div_le_div_of_nonneg_right ?_ T.hr.le)
      rw [hl, abs_of_pos (sub_pos.mpr hxl_lt)]
  exact hmin_le.trans (((div_le_iff₀ T.hr).mpr (hdisp.trans_eq (mul_comm _ _))).trans hlen_le)

/-- Lower bound on the $L^s$-integral over $\Omega_T$ of $k(z, z_0; \Omega)$ for an essential
tube `(T, ΩT, c)` and $z_0 \in \Omega \setminus \Omega_T$. -/
theorem lintegral_quasihyperbolicDist_rpow_ge_of_isEssentialTube {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩc : Ωᶜ.Nonempty) {T : Tube m} {ΩT : Set (EuclideanSpace ℝ (Fin (m + 1)))} {c s : ℝ}
    (hs : 1 ≤ s) (hT : IsEssentialTube Ω T ΩT c) {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hz₀ : z₀ ∈ Ω) (hz₀T : z₀ ∉ ΩT) :
    ENNReal.ofReal (unitBallVol m / ((s + 1) * 2 ^ (s + 1)) * c * T.r ^ (m + 1) *
        (T.l / T.r) ^ (s + 1)) ≤
      ∫⁻ z in ΩT, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  let ΩT' : Set (EuclideanSpace ℝ (Fin (m + 1))) := ΩT ∩ {z | (T.localCoord z).1 ≤ T.l / 2}
  have hΩT'_sub : ΩT' ⊆ ΩT := inter_subset_left
  have hΩT'_meas : MeasurableSet ΩT' := (hT.measurableSet hΩ_open).inter
    (measurableSet_le (continuous_fst.comp T.continuous_localCoord).measurable measurable_const)
  have hpt : ∀ z ∈ ΩT',
      ENNReal.ofReal ((T.localCoord z).1 / T.r) ^ s ≤
        ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s := fun z hz ↦ by
    have hz_in : z ∈ ΩT := hz.1
    have hlb := point_quasihyperbolicDist_ge_of_isEssentialTube hm hΩ_open hΩ_conn hΩc hT hz_in
      hz₀ hz₀T
    have hle_half_coord : (T.localCoord z).1 ≤ T.l / 2 := hz.2
    have hle_half : (T.localCoord z).1 / T.r ≤ (T.l - (T.localCoord z).1) / T.r :=
      div_le_div_of_nonneg_right (by linarith [hle_half_coord]) T.hr.le
    rw [min_eq_left hle_half] at hlb
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hlb) hs_pos.le
  have hstep1 :
      ∫⁻ z in ΩT', ENNReal.ofReal ((T.localCoord z).1 / T.r) ^ s ∂volume ≤
        ∫⁻ z in ΩT, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume :=
    (setLIntegral_mono_ae' hΩT'_meas (.of_forall hpt)).trans (lintegral_mono_set hΩT'_sub)
  let S : Set (ℝ × EuclideanSpace ℝ (Fin m)) := T.localCoord.symm ⁻¹' ΩT'
  have hS_meas : MeasurableSet S := hΩT'_meas.preimage T.localCoord.symm.measurable
  have hmp : MeasurePreserving T.localCoord.symm volume volume :=
    T.measurePreserving_localCoord.symm
  have hchg : ∫⁻ z in ΩT', ENNReal.ofReal ((T.localCoord z).1 / T.r) ^ s ∂volume =
      ∫⁻ p in S, ENNReal.ofReal (p.1 / T.r) ^ s ∂volume := by
    have hpre := hmp.setLIntegral_comp_preimage_emb T.localCoord.symm.measurableEmbedding
      (fun z ↦ ENNReal.ofReal ((T.localCoord z).1 / T.r) ^ s) ΩT'
    simpa only [S, Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hpre.symm
  have hS_iff : ∀ t y, (t, y) ∈ S ↔ t ∈ Icc 0 (T.l / 2) ∧ y ∈ T.slice ΩT t := fun t y ↦ by
    simp only [S, mem_preimage, ΩT', mem_inter_iff, mem_ofPred_eq,
      MeasurableEquiv.apply_symm_apply, Tube.mem_slice, mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨?_, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
    simpa using (T.mem_toSet.mp (hT.subset_toSet h1)).1.1
  let f : ℝ × EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    S.indicator fun p ↦ ENNReal.ofReal (p.1 / T.r) ^ s
  have hf_meas : Measurable f :=
    ((measurable_fst.div_const T.r).ennreal_ofReal.pow_const s).indicator hS_meas
  have hprod : ∫⁻ p in S, ENNReal.ofReal (p.1 / T.r) ^ s ∂volume =
      ∫⁻ t : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin m), f (t, y) ∂volume ∂volume := by
    rw [← lintegral_indicator hS_meas, Measure.volume_eq_prod]
    exact lintegral_prod f hf_meas.aemeasurable
  let Cslice : ℝ := c * unitBallVol m * T.r ^ m
  have hCslice_nn : 0 ≤ Cslice := mul_nonneg (mul_nonneg hT.c_pos.le (unitBallVol_pos m).le)
    (pow_nonneg T.hr.le m)
  have hinner : ∀ t : ℝ,
      (Icc 0 (T.l / 2)).indicator (fun τ ↦ ENNReal.ofReal (τ / T.r) ^ s * ENNReal.ofReal Cslice) t ≤
        ∫⁻ y : EuclideanSpace ℝ (Fin m), f (t, y) ∂volume := fun t ↦ by
    by_cases ht : t ∈ Icc 0 (T.l / 2)
    · rw [indicator_of_mem ht]
      have hslice_eq : (fun y : EuclideanSpace ℝ (Fin m) ↦ f (t, y)) =
          (T.slice ΩT t).indicator (fun _ ↦ ENNReal.ofReal (t / T.r) ^ s) := by
        ext y
        by_cases hy : y ∈ T.slice ΩT t
        · have hmem : (t, y) ∈ S := (hS_iff t y).mpr ⟨ht, hy⟩
          simp [f, hmem, hy]
        · have hnot : (t, y) ∉ S := fun h ↦ hy ((hS_iff t y).mp h).2
          simp [f, hnot, hy]
      have hslice_meas : MeasurableSet (T.slice ΩT t) := by
        have heq : T.slice ΩT t = (fun y ↦ T.localCoord.symm (t, y)) ⁻¹' ΩT := by
          ext y; simp
        rw [heq]
        exact (hT.measurableSet hΩ_open).preimage
          (T.continuous_localCoord_symm.measurable.comp (measurable_const.prodMk measurable_id))
      rw [hslice_eq, lintegral_indicator hslice_meas, setLIntegral_const]
      have ht_Icc : t ∈ Icc 0 T.l := ⟨ht.1, ht.2.trans (half_le_self T.hl.le)⟩
      exact mul_le_mul_right (hT.slice_volume_ge t ht_Icc) _
    · rw [indicator_of_notMem ht]
      exact zero_le
  have houter :
      ENNReal.ofReal Cslice * ∫⁻ t in Icc 0 (T.l / 2), ENNReal.ofReal (t / T.r) ^ s ∂volume ≤
        ∫⁻ t : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin m), f (t, y) ∂volume ∂volume := by
    calc ENNReal.ofReal Cslice * ∫⁻ t in Icc 0 (T.l / 2), ENNReal.ofReal (t / T.r) ^ s ∂volume
      _ = ∫⁻ t in Icc 0 (T.l / 2), ENNReal.ofReal Cslice * ENNReal.ofReal (t / T.r) ^ s ∂volume :=
          (lintegral_const_mul'' _
            ((measurable_id.div_const T.r).ennreal_ofReal.pow_const s).aemeasurable).symm
      _ = ∫⁻ t in Icc 0 (T.l / 2), ENNReal.ofReal (t / T.r) ^ s * ENNReal.ofReal Cslice ∂volume :=
          setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ mul_comm _ _
      _ = ∫⁻ t : ℝ, (Icc 0 (T.l / 2)).indicator
            (fun τ ↦ ENNReal.ofReal (τ / T.r) ^ s * ENNReal.ofReal Cslice) t ∂volume := by
          rw [lintegral_indicator measurableSet_Icc]
      _ ≤ ∫⁻ t : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin m), f (t, y) ∂volume ∂volume :=
          lintegral_mono hinner
  have hint_1d : ENNReal.ofReal ((T.l / 2) ^ (s + 1) / ((s + 1) * T.r ^ s)) =
      ∫⁻ t in Icc 0 (T.l / 2), ENNReal.ofReal (t / T.r) ^ s ∂volume := by
    have hl2_pos : 0 < T.l / 2 := half_pos T.hl
    have hl2_nn : 0 ≤ T.l / 2 := hl2_pos.le
    have hcont : ContinuousOn (fun t : ℝ ↦ (t / T.r) ^ s) (Icc 0 (T.l / 2)) :=
      ContinuousOn.rpow_const (continuousOn_id.div_const T.r) fun _ _ ↦ Or.inr hs_pos.le
    have hint_real : IntervalIntegrable (fun t : ℝ ↦ (t / T.r) ^ s) volume 0 (T.l / 2) :=
      (uIcc_of_le hl2_nn ▸ hcont).intervalIntegrable
    have heq_pow : ∫⁻ t in Icc 0 (T.l / 2), ENNReal.ofReal (t / T.r) ^ s ∂volume =
        ∫⁻ t in Ioc 0 (T.l / 2), ENNReal.ofReal ((t / T.r) ^ s) ∂volume := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      exact ENNReal.ofReal_rpow_of_nonneg (div_nonneg ht.1.le T.hr.le) hs_pos.le
    rw [heq_pow, ← ofReal_integral_eq_lintegral_ofReal hint_real.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        Real.rpow_nonneg (div_nonneg ht.1.le T.hr.le) s),
      ← intervalIntegral.integral_of_le hl2_nn]
    congr 1
    have hcongr : EqOn (fun t : ℝ ↦ (t / T.r) ^ s) (fun t : ℝ ↦ (T.r ^ s)⁻¹ * t ^ s)
        (uIcc 0 (T.l / 2)) := fun t ht ↦ by
      rw [uIcc_of_le hl2_nn] at ht
      dsimp only
      rw [Real.div_rpow ht.1 T.hr.le s, div_eq_inv_mul, mul_comm]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s)),
      Real.zero_rpow (by linarith : s + 1 ≠ 0), sub_zero]
    rw [div_eq_mul_inv, mul_inv]
    ring
  have halg : Cslice * ((T.l / 2) ^ (s + 1) / ((s + 1) * T.r ^ s)) =
      unitBallVol m / ((s + 1) * 2 ^ (s + 1)) * c * T.r ^ (m + 1) * (T.l / T.r) ^ (s + 1) := by
    have hpow_l2 : (T.l / 2) ^ (s + 1) = T.l ^ (s + 1) / 2 ^ (s + 1) :=
      Real.div_rpow T.hl.le zero_le_two (s + 1)
    have hpow_lr : (T.l / T.r) ^ (s + 1) = T.l ^ (s + 1) / T.r ^ (s + 1) :=
      Real.div_rpow T.hl.le T.hr.le (s + 1)
    have hpow_rs : T.r ^ (s + 1) = T.r ^ s * T.r := Real.rpow_add_one T.hr.ne' s
    rw [hpow_l2, hpow_lr, hpow_rs, pow_succ]
    have hr_ne : T.r ≠ 0 := T.hr.ne'
    have hrs_ne : T.r ^ s ≠ 0 := (Real.rpow_pos_of_pos T.hr s).ne'
    have h2s_ne : (2 : ℝ) ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two (s + 1)).ne'
    have hs1_ne : s + 1 ≠ 0 := by linarith
    dsimp [Cslice]
    field_simp
  calc ENNReal.ofReal (unitBallVol m / ((s + 1) * 2 ^ (s + 1)) * c * T.r ^ (m + 1) *
          (T.l / T.r) ^ (s + 1))
      = ENNReal.ofReal (Cslice * ((T.l / 2) ^ (s + 1) / ((s + 1) * T.r ^ s))) := by rw [halg]
    _ = ENNReal.ofReal Cslice * ENNReal.ofReal ((T.l / 2) ^ (s + 1) / ((s + 1) * T.r ^ s)) :=
        ENNReal.ofReal_mul hCslice_nn
    _ = ENNReal.ofReal Cslice * ∫⁻ t in Icc 0 (T.l / 2), ENNReal.ofReal (t / T.r) ^ s ∂volume := by
        rw [hint_1d]
    _ ≤ ∫⁻ t : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin m), f (t, y) ∂volume ∂volume := houter
    _ = ∫⁻ z in ΩT', ENNReal.ofReal ((T.localCoord z).1 / T.r) ^ s ∂volume := by
        rw [← hprod, ← hchg]
    _ ≤ ∫⁻ z in ΩT, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume := hstep1

/-- Essential-tube divergence criterion: if a bounded connected open proper domain `Ω` admits
a pairwise-disjoint family of essential tubes `(T i, ΩT i, c i)` indexed by `{ι : Type*}` whose
tube series diverges, then `Ω` is not an `L^s`-averaging domain. -/
theorem not_isLsAveraging_of_essentialTubes {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩc : Ωᶜ.Nonempty) {s : ℝ} (hs : 1 ≤ s) {ι : Type*}
    (T : ι → Tube m) (ΩT : ι → Set (EuclideanSpace ℝ (Fin (m + 1)))) (c : ι → ℝ)
    (hT : ∀ i, IsEssentialTube Ω (T i) (ΩT i) (c i))
    (hdisj : Pairwise fun i j ↦ Disjoint (ΩT i) (ΩT j))
    (hdiv : ¬ Summable fun i ↦ c i * (T i).r ^ (m + 1) * ((T i).l / (T i).r) ^ (s + 1)) :
    ¬ IsLsAveraging volume Ω s := by
  classical
  intro havg
  obtain ⟨z₀, hz₀⟩ := hΩ_conn.nonempty
  have hlt_top := (isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top_haar volume hs hΩ_open
    hΩ_conn hΩ_bdd hΩc hz₀).1 havg
  let Cconst : ℝ := unitBallVol m / ((s + 1) * 2 ^ (s + 1))
  have hCconst_pos : 0 < Cconst := by
    dsimp [Cconst]
    exact div_pos (unitBallVol_pos m) (mul_pos (by linarith) (Real.rpow_pos_of_pos zero_lt_two _))
  let I : ℝ≥0∞ := ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume
  let a : ι → ℝ := fun i ↦ c i * (T i).r ^ (m + 1) * ((T i).l / (T i).r) ^ (s + 1)
  let a' : ι → ℝ := fun i ↦ if z₀ ∈ ΩT i then 0 else a i
  have ha'_nn : ∀ i, 0 ≤ a' i := fun i ↦ by
    dsimp [a', a]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (hT i).c_pos.le (pow_nonneg (T i).hr.le _))
        (Real.rpow_nonneg (div_pos (T i).hl (T i).hr).le _)
  have hsum_le : ∀ F : Finset ι, ∑ i ∈ F, a' i ≤ I.toReal / Cconst := fun F ↦ by
    let F' : Finset ι := F.filter fun i ↦ z₀ ∉ ΩT i
    have hsum_eq : ∑ i ∈ F, a' i = ∑ i ∈ F', a i := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun i ↦ z₀ ∉ ΩT i)]
      have h0 : ∑ i ∈ F.filter (fun i ↦ ¬ z₀ ∉ ΩT i), a' i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hmem : z₀ ∈ ΩT i := not_not.mp (Finset.mem_filter.mp hi).2
          simp [a', hmem]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [a', (Finset.mem_filter.mp hi).2]
    have hle_I : ENNReal.ofReal (Cconst * ∑ i ∈ F', a i) ≤ I := by
      calc ENNReal.ofReal (Cconst * ∑ i ∈ F', a i)
        _ = ∑ i ∈ F', ENNReal.ofReal (Cconst * a i) := by
            rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg hCconst_pos.le
              (mul_nonneg (mul_nonneg (hT i).c_pos.le (pow_nonneg (T i).hr.le _))
                (Real.rpow_nonneg (div_pos (T i).hl (T i).hr).le _))]
        _ ≤ ∑ i ∈ F', ∫⁻ z in ΩT i, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume :=
            Finset.sum_le_sum fun i hi ↦
              (lintegral_quasihyperbolicDist_rpow_ge_of_isEssentialTube hm hΩ_open hΩ_conn hΩc hs
                (hT i) hz₀ (Finset.mem_filter.mp hi).2).trans_eq'
                (by congr 1; dsimp [Cconst, a]; ring)
        _ = ∫⁻ z in ⋃ i ∈ F', ΩT i, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂volume :=
            (lintegral_biUnion_finset (s := F') (fun i _ j _ hij ↦ hdisj hij)
              (fun i _ ↦ (hT i).measurableSet hΩ_open) _).symm
        _ ≤ I := lintegral_mono_set (iUnion₂_subset fun i _ ↦ (hT i).subset_domain)
    rw [hsum_eq, le_div_iff₀ hCconst_pos, mul_comm]
    exact (ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp hle_I
  have ha'_sum : Summable a' := summable_of_sum_le ha'_nn hsum_le
  have hdiff_sum : Summable (fun i ↦ a i - a' i) := by
    by_cases hex : ∃ i₀, z₀ ∈ ΩT i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      refine summable_of_ne_finset_zero (s := {i₀}) fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.mem_singleton.not.mp hi
      have hnot : z₀ ∉ ΩT i := fun hmem ↦ Set.disjoint_left.mp (hdisj hne) hmem hi₀
      simp [a', hnot]
    · refine summable_of_ne_finset_zero (s := ∅) fun i _ ↦ ?_
      have hnot : z₀ ∉ ΩT i := fun h ↦ hex ⟨i, h⟩
      simp [a', hnot]
  have ha_eq : a = fun i ↦ a' i + (a i - a' i) := by ext i; ring
  have ha_sum : Summable a := by
    rw [ha_eq]
    exact ha'_sum.add hdiff_sum
  exact hdiv ha_sum

/-- The essential-tube series
$E_{\mathcal{T}} = \sum_{T \in \mathcal{T}} c_T r_T^n (l_T / r_T)^{s+1}$ in $[0, \infty]$. -/
noncomputable def essentialTubeSum {m : ℕ} {ι : Type*} (T : ι → Tube m) (c : ι → ℝ) (s : ℝ) :
    ℝ≥0∞ :=
  ∑' i : ι, ENNReal.ofReal (c i * (T i).r ^ (m + 1) * ((T i).l / (T i).r) ^ (s + 1))

/-- Definitional unfolding of `essentialTubeSum`. -/
theorem essentialTubeSum_def {m : ℕ} {ι : Type*} (T : ι → Tube m) (c : ι → ℝ) (s : ℝ) :
    essentialTubeSum T c s =
      ∑' i : ι, ENNReal.ofReal (c i * (T i).r ^ (m + 1) * ((T i).l / (T i).r) ^ (s + 1)) :=
  rfl

/-- Essential-tube divergence criterion stated directly in terms of
`essentialTubeSum T c s = ⊤` for an arbitrary index type `{ι : Type*}`. -/
theorem not_isLsAveraging_of_essentialTubeSum_eq_top {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩc : Ωᶜ.Nonempty) {s : ℝ} (hs : 1 ≤ s) {ι : Type*}
    (T : ι → Tube m) (ΩT : ι → Set (EuclideanSpace ℝ (Fin (m + 1)))) (c : ι → ℝ)
    (hT : ∀ i, IsEssentialTube Ω (T i) (ΩT i) (c i))
    (hdisj : Pairwise fun i j ↦ Disjoint (ΩT i) (ΩT j))
    (hinf : essentialTubeSum T c s = ⊤) :
    ¬ IsLsAveraging volume Ω s := by
  refine not_isLsAveraging_of_essentialTubes hm hΩ_open hΩ_conn hΩ_bdd hΩc hs T ΩT c hT hdisj ?_
  intro hsum
  have hlt : essentialTubeSum T c s < ⊤ := by
    rw [essentialTubeSum_def, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦
      mul_nonneg (mul_nonneg (hT i).c_pos.le (pow_nonneg (T i).hr.le _))
        (Real.rpow_nonneg (div_pos (T i).hl (T i).hr).le _)) hsum]
    exact ENNReal.ofReal_lt_top
  exact hlt.ne hinf

end TubeLowerBound

end Papers.arxiv_2207_08039

end
