module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v4),
https://arxiv.org/abs/2205.00595v4. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.FlatTorusMetric
public import Papers.arxiv_2205_00595.FlatTorusAffine

/-!
# Flat Hexagonal Torus Isometry $h_{147} : B_{147} \to \beta_{147}$

Formalization of the hexagonal torus isometry $h_{147} : B_{147} \simeq_i \beta_{147}$ and its
equivariance and loop correspondences from Sections 5–6 of Richard Evan Schwartz, *Trisecting the
9-vertex complex projective plane* (`arXiv:2205.00595v4`, lines 569–581, 612–614, 688–699), proved
entirely under standard Lean axioms.

## Main definitions

* `b147IsometryEquivHexTorus`, `h147Isometry`: flat Euclidean isometry equivalences
  `B147Set ≃ᵢ HexTorus` and `B147Set ≃ᵢ beta147`.
* `b147EdgeMidpoint`, `center147B147`, `orig2B147`, `mid56B147`, `mid23B147`, `mid89B147`:
  distinguished vertices and edge midpoints in `B147Set`.
* `diagDirHex`, `hexLineLoop`, `a14Loop`, `basePrimeHex`, `a14PrimeLoop`: closed diagonal
  geodesic loops on `B147Set`.

## Main results

* `b147FlatDist_eq_dist_hexTorus`: the intrinsic equilateral simplicial metric `b147FlatDist` on
  `B147Set` agrees with the quotient Euclidean metric pulled back along `b147HomeomorphHexTorus`.
* `dist_b147Vertex_zero_one`: adjacent vertices `[147]` and `2` have flat distance `√(6 / 7)`.
* `h147_subdivRealS`, `h147_subdivRealT`: equivariance of `h147` under the $3$-fold symmetry $S$
  and involution $T$.
* `h147_image_a14`, `h147_image_a14Prime`: images of the green loops `a14Loop` and `a14PrimeLoop`
  under `h147`.
-/

public section

namespace Papers.arxiv_2205_00595.FlatTorusIsometry

open Metric Set Function Topology TauCeti TauCeti.ComplexProjectiveSpace
open Papers.arxiv_2205_00595.ComplexProjectiveTrisection
open Papers.arxiv_2205_00595.CP2Nine

noncomputable section

/-! ### 3. Flat Euclidean Metric on `B₁₄₇` and Isometry `h₁₄₇ : B₁₄₇ ≃ᵢ β₁₄₇` -/

private lemma dist_hexTorus_b147Homeomorph_le_stepDist {x y : B147Set} (h : B147SameSimplex x y) :
    dist (b147HomeomorphHexTorus x) (b147HomeomorphHexTorus y) ≤ b147StepDist x y := by
  let x' := torus7RealizationHomeomorphB147.symm x
  let y' := torus7RealizationHomeomorphB147.symm y
  obtain ⟨p, hp, -⟩ := exists_torus7Facet_anchor ((b147SameSimplex_iff_torus7 x y).1 h)
  have hx : x'.1.support ⊆ torus7Facet p := Finset.subset_union_left.trans hp
  have hy : y'.1.support ⊆ torus7Facet p := Finset.subset_union_right.trans hp
  have hx_eq : b147HomeomorphHexTorus x =
      QuotientAddGroup.mk (∑ v ∈ torus7Facet p, x'.1 v • torus7Lift p v) := by
    change torus7ToHexTorus x' = _
    exact torus7ToHexTorus_apply_of_subset hx
  have hy_eq : b147HomeomorphHexTorus y =
      QuotientAddGroup.mk (∑ v ∈ torus7Facet p, y'.1 v • torus7Lift p v) := by
    change torus7ToHexTorus y' = _
    exact torus7ToHexTorus_apply_of_subset hy
  rw [hx_eq, hy_eq, dist_hexTorus_mk]
  refine (Metric.infDist_le_dist_of_mem (zero_mem _)).trans ?_
  rw [dist_zero_right, ← Real.sqrt_sq (norm_nonneg _),
    torus7Lift_diff_eucl_norm_sq p x' y' hx hy, ← b147StepDist_eq_torus7]

private lemma dist_hexTorus_b147Homeomorph_le_length {x y : B147Set}
    (c : B147SimplexChain x y) :
    dist (b147HomeomorphHexTorus x) (b147HomeomorphHexTorus y) ≤ c.length := by
  induction c with
  | nil => simp
  | cons h c ih =>
    rw [B147SimplexChain.length_cons]
    exact (dist_triangle _ (b147HomeomorphHexTorus _) _).trans
      (add_le_add (dist_hexTorus_b147Homeomorph_le_stepDist h) ih)

private lemma hexPlaneToEucl_smul (c : ℝ) (x : hexPlane) :
    hexPlaneToEucl (c • x) = c • hexPlaneToEucl x :=
  Subtype.ext (by ext i; rfl)

private lemma u1Hex_sub (x y : hexPlane) : u1Hex (x - y) = u1Hex x - u1Hex y := by
  have h : x - y = x + (-1 : ℝ) • y := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, u1Hex_add, u1Hex_smul]; ring

private lemma u2Hex_sub (x y : hexPlane) : u2Hex (x - y) = u2Hex x - u2Hex y := by
  have h : x - y = x + (-1 : ℝ) • y := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, u2Hex_add, u2Hex_smul]; ring

private lemma abs_affine_le_add {x y t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |x + t * (y - x)| ≤ |x| + |y| := by
  have heq : x + t * (y - x) = (1 - t) * x + t * y := by ring
  rw [heq]
  calc |(1 - t) * x + t * y|
      ≤ |(1 - t) * x| + |t * y| := abs_add_le _ _
    _ = (1 - t) * |x| + t * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg ht0]
    _ ≤ 1 * |x| + 1 * |y| := by gcongr; linarith
    _ = |x| + |y| := by ring

private lemma floor_const_on_Ioo {g : ℝ → ℝ} (hg : Continuous g) {t₀ t₁ tₘ : ℝ}
    (htₘ : tₘ ∈ Set.Ioo t₀ t₁)
    (havoid : (∀ t, g t = g tₘ) ∨ ∀ t ∈ Set.Ioo t₀ t₁, ∀ k : ℤ, g t ≠ (k : ℝ)) :
    ∀ t ∈ Set.Ioo t₀ t₁, ⌊g t⌋ = ⌊g tₘ⌋ := by
  intro t ht
  rcases havoid with hconst | hav
  · rw [hconst t]
  · set m : ℤ := ⌊g tₘ⌋
    have hm_le : (m : ℝ) ≤ g tₘ := Int.floor_le (g tₘ)
    have hlt_m1 : g tₘ < (m : ℝ) + 1 := Int.lt_floor_add_one (g tₘ)
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · by_contra! hlt
      have hmid : ∃ s ∈ Set.Ioo t₀ t₁, g s = (m : ℝ) := by
        rcases le_total t tₘ with httm | htmt
        · obtain ⟨s, hs, hgs⟩ :=
            intermediate_value_Icc httm hg.continuousOn ⟨hlt.le, hm_le⟩
          exact ⟨s, ⟨ht.1.trans_le hs.1, hs.2.trans_lt htₘ.2⟩, hgs⟩
        · obtain ⟨s, hs, hgs⟩ :=
            intermediate_value_Icc' htmt hg.continuousOn ⟨hlt.le, hm_le⟩
          exact ⟨s, ⟨htₘ.1.trans_le hs.1, hs.2.trans_lt ht.2⟩, hgs⟩
      obtain ⟨s, hs, hgs⟩ := hmid
      exact hav s hs m hgs
    · by_contra! hle
      have hmid : ∃ s ∈ Set.Ioo t₀ t₁, g s = ((m + 1 : ℤ) : ℝ) := by
        rcases le_total t tₘ with httm | htmt
        · have hmem : ((m + 1 : ℤ) : ℝ) ∈ Set.Icc (g tₘ) (g t) := by
            push_cast; exact ⟨hlt_m1.le, hle⟩
          obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' httm hg.continuousOn hmem
          exact ⟨s, ⟨ht.1.trans_le hs.1, hs.2.trans_lt htₘ.2⟩, hgs⟩
        · have hmem : ((m + 1 : ℤ) : ℝ) ∈ Set.Icc (g tₘ) (g t) := by
            push_cast; exact ⟨hlt_m1.le, hle⟩
          obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc htmt hg.continuousOn hmem
          exact ⟨s, ⟨htₘ.1.trans_le hs.1, hs.2.trans_lt ht.2⟩, hgs⟩
      obtain ⟨s, hs, hgs⟩ := hmid
      exact hav s hs (m + 1) hgs

private lemma affine_avoid_int_of_disjoint {c₀ dc : ℝ} {N : ℤ} {t₀ t₁ tₘ : ℝ}
    {ts : Finset ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ 1)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |c₀ + t * dc| < (N : ℝ))
    (hroots : ∀ k ∈ Finset.Icc (-N) N, dc ≠ 0 →
      0 < ((k : ℝ) - c₀) / dc → ((k : ℝ) - c₀) / dc < 1 → ((k : ℝ) - c₀) / dc ∈ ts)
    (hdisj : ∀ s ∈ ts, s ∉ Set.Ioo t₀ t₁) :
    (∀ t, c₀ + t * dc = c₀ + tₘ * dc) ∨
      ∀ t ∈ Set.Ioo t₀ t₁, ∀ k : ℤ, c₀ + t * dc ≠ (k : ℝ) := by
  by_cases hdc : dc = 0
  · left; intro t; simp [hdc]
  · right; intro t ht k hk_eq
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀.trans ht.1.le, ht.2.le.trans ht₁⟩
    have hltN : |(k : ℝ)| < (N : ℝ) := hk_eq ▸ hbound t ht01
    have hk_bounds : -N ≤ k ∧ k ≤ N := by
      rcases abs_lt.1 hltN with ⟨h1, h2⟩
      have h1' : -N < k := by exact_mod_cast h1
      have h2' : k < N := by exact_mod_cast h2
      exact ⟨by omega, by omega⟩
    have ht_eq : t = ((k : ℝ) - c₀) / dc := (eq_div_iff hdc).2 (by linarith)
    have ht0 : 0 < ((k : ℝ) - c₀) / dc := ht_eq ▸ ht₀.trans_lt ht.1
    have ht1 : ((k : ℝ) - c₀) / dc < 1 := ht_eq ▸ ht.2.trans_le ht₁
    have hmem : ((k : ℝ) - c₀) / dc ∈ ts :=
      hroots k (Finset.mem_Icc.2 hk_bounds) hdc ht0 ht1
    exact hdisj _ hmem (ht_eq ▸ ht)

private lemma isClosed_support_subset_torus7Facet (p : Fin 7 × Bool) :
    IsClosed {w : AbstractSimplicialComplex.Realization torus7 |
      w.1.support ⊆ torus7Facet p} := by
  have heq : {w : AbstractSimplicialComplex.Realization torus7 | w.1.support ⊆ torus7Facet p} =
      ⋂ (k : Fin 7) (_ : k ∉ torus7Facet p),
        (fun w : AbstractSimplicialComplex.Realization torus7 ↦ w.1 k) ⁻¹' {0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.subset_iff, Finsupp.mem_support_iff]
    constructor
    · intro h k hk
      by_contra hne
      exact hk (h hne)
    · intro h k hk
      by_contra hnk
      exact hk (h k hnk)
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage ?_
  exact (continuous_apply k).comp (AbstractSimplicialComplex.continuous_realization_coe torus7)

private lemma hexPlaneToTorus7_interval_step (a b : hexPlane) {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (hp : ∃ p : Fin 7 × Bool, ∀ t ∈ Set.Icc t₀ t₁,
      (hexPlaneToTorus7 (a + t • (b - a))).1.support ⊆ torus7Facet p) :
    B147SameSimplex
      (torus7RealizationHomeomorphB147 (hexPlaneToTorus7 (a + t₀ • (b - a))))
      (torus7RealizationHomeomorphB147 (hexPlaneToTorus7 (a + t₁ • (b - a)))) ∧
    b147StepDist
      (torus7RealizationHomeomorphB147 (hexPlaneToTorus7 (a + t₀ • (b - a))))
      (torus7RealizationHomeomorphB147 (hexPlaneToTorus7 (a + t₁ • (b - a)))) =
      (t₁ - t₀) * ‖hexPlaneToEucl (b - a)‖ := by
  obtain ⟨p, hsupp⟩ := hp
  let γ : ℝ → hexPlane := fun t ↦ a + t • (b - a)
  let δ : Set.Icc t₀ t₁ → hexPlane := fun t ↦
    (∑ v ∈ torus7Facet p, (hexPlaneToTorus7 (γ t.1)).1 v • torus7Lift p v) - γ t.1
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hz_eq : (fun t : ℝ ↦ hexPlaneToTorus7 (γ t)) =
      torus7HomeomorphHexTorus.symm ∘ QuotientAddGroup.mk ∘ γ := by
    funext t
    symm
    exact torus7HomeomorphHexTorus.symm_apply_eq.2
      (torus7ToHexTorus_hexTorusToTorus7 (QuotientAddGroup.mk (γ t))).symm
  have hz_cont : Continuous (fun t : ℝ ↦ hexPlaneToTorus7 (γ t)) := by
    rw [hz_eq]
    exact torus7HomeomorphHexTorus.symm.continuous.comp
      (QuotientAddGroup.continuous_mk.comp hγ_cont)
  have hδ_cont : Continuous δ := by
    refine Continuous.subtype_mk ?_ _
    have hcoe : (fun t : Set.Icc t₀ t₁ ↦ (δ t).1) = fun t ↦
        (∑ v ∈ torus7Facet p, (hexPlaneToTorus7 (γ t.1)).1 v • (torus7Lift p v).1) -
          (γ t.1).1 := by
      funext t
      rw [coe_hexPlane_sub, coe_sum_hexPlane]
      rfl
    change Continuous (fun t : Set.Icc t₀ t₁ ↦ (δ t).1)
    rw [hcoe]
    refine (continuous_finsetSum _ fun v _ ↦ ?_).sub
      (continuous_subtype_val.comp (hγ_cont.comp continuous_subtype_val))
    exact (((continuous_apply v).comp
      (AbstractSimplicialComplex.continuous_realization_coe torus7)).comp
      (hz_cont.comp continuous_subtype_val)).smul continuous_const
  have hδ_lat : ∀ t : Set.Icc t₀ t₁, δ t ∈ hexLattice := by
    intro t
    have hq : (QuotientAddGroup.mk (∑ v ∈ torus7Facet p,
        (hexPlaneToTorus7 (γ t.1)).1 v • torus7Lift p v) : HexTorus) =
        QuotientAddGroup.mk (γ t.1) := by
      rw [← torus7ToHexTorus_apply_of_subset (hsupp t.1 t.2)]
      exact torus7ToHexTorus_hexTorusToTorus7 (QuotientAddGroup.mk (γ t.1))
    have h := QuotientAddGroup.eq.1 hq
    rwa [neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff] at h
  let s₀ : Set.Icc t₀ t₁ := ⟨t₀, left_mem_Icc.2 ht₀₁.le⟩
  let s₁ : Set.Icc t₀ t₁ := ⟨t₁, right_mem_Icc.2 ht₀₁.le⟩
  let S : Set (Set.Icc t₀ t₁) := {t | δ t = δ s₀}
  have hS_closed : IsClosed S := isClosed_singleton.preimage hδ_cont
  have hS_eq : S = (fun t : Set.Icc t₀ t₁ ↦ ‖hexPlaneToEucl (δ t - δ s₀)‖) ⁻¹'
      Set.Iio (Real.sqrt 6) := by
    ext t
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    constructor
    · intro h
      rw [h, sub_self, map_zero, norm_zero]
      exact Real.sqrt_pos.2 (by norm_num)
    · intro hlt
      by_contra hne
      have hsub_ne : δ t - δ s₀ ≠ 0 := sub_ne_zero.2 hne
      have hge := hexLattice_eucl_norm_sq_ge_six
        (sub_mem (hδ_lat t) (hδ_lat s₀)) hsub_ne
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
        norm_nonneg (hexPlaneToEucl (δ t - δ s₀))]
  have hS_open : IsOpen S := by
    rw [hS_eq]
    exact isOpen_Iio.preimage
      (continuous_norm.comp (hexPlaneEuclHomeomorph.continuous.comp (hδ_cont.sub continuous_const)))
  have : PreconnectedSpace (Set.Icc t₀ t₁) :=
    Subtype.preconnectedSpace (isConnected_Icc ht₀₁.le).isPreconnected
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨s₀, rfl⟩
  have hδ_eq : δ s₁ = δ s₀ := by
    change s₁ ∈ S
    rw [hS_univ]
    trivial
  have hlift_diff : ∑ v ∈ torus7Facet p, (hexPlaneToTorus7 (γ t₁)).1 v • torus7Lift p v -
      ∑ v ∈ torus7Facet p, (hexPlaneToTorus7 (γ t₀)).1 v • torus7Lift p v =
      (t₁ - t₀) • (b - a) := by
    have hsub_eq : (∑ v ∈ torus7Facet p, (hexPlaneToTorus7 (γ t₁)).1 v • torus7Lift p v) -
        (∑ v ∈ torus7Facet p, (hexPlaneToTorus7 (γ t₀)).1 v • torus7Lift p v) =
        γ t₁ - γ t₀ := by
      have hδ' : (∑ v ∈ torus7Facet p, (hexPlaneToTorus7 (γ t₁)).1 v • torus7Lift p v) - γ t₁ =
          (∑ v ∈ torus7Facet p, (hexPlaneToTorus7 (γ t₀)).1 v • torus7Lift p v) - γ t₀ := hδ_eq
      rw [sub_eq_sub_iff_sub_eq_sub] at hδ'
      exact hδ'
    rw [hsub_eq]
    simp only [γ]
    rw [add_sub_add_left_eq_sub, ← sub_smul]
  refine ⟨?_, ?_⟩
  · exact b147SameSimplex_of_torus7_subset (torus7Facet_mem p)
      (hsupp t₀ (left_mem_Icc.2 ht₀₁.le)) (hsupp t₁ (right_mem_Icc.2 ht₀₁.le))
  · rw [b147StepDist_comm, b147StepDist_eq_torus7]
    simp only [Homeomorph.symm_apply_apply]
    rw [← torus7Lift_diff_eucl_norm_sq p (hexPlaneToTorus7 (γ t₁)) (hexPlaneToTorus7 (γ t₀))
      (hsupp t₁ (right_mem_Icc.2 ht₀₁.le)) (hsupp t₀ (left_mem_Icc.2 ht₀₁.le)),
      hlift_diff, hexPlaneToEucl_smul, Real.sqrt_sq (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 ht₀₁.le)]

private lemma b147FlatDist_hexPlaneToTorus7_le (a b : hexPlane) :
    b147FlatDist (torus7RealizationHomeomorphB147 (hexPlaneToTorus7 a))
      (torus7RealizationHomeomorphB147 (hexPlaneToTorus7 b)) ≤
      ‖hexPlaneToEucl (b - a)‖ := by
  classical
  let γ : ℝ → hexPlane := fun t ↦ a + t • (b - a)
  let z : ℝ → B147Set := fun t ↦ torus7RealizationHomeomorphB147 (hexPlaneToTorus7 (γ t))
  have hz0 : z 0 = torus7RealizationHomeomorphB147 (hexPlaneToTorus7 a) := by simp [z, γ]
  have hz1 : z 1 = torus7RealizationHomeomorphB147 (hexPlaneToTorus7 b) := by simp [z, γ]
  let c₁ := u1Hex a; let dc₁ := u1Hex b - u1Hex a
  let c₂ := u2Hex a; let dc₂ := u2Hex b - u2Hex a
  let c₃ := u1Hex a - u2Hex a; let dc₃ := (u1Hex b - u2Hex b) - (u1Hex a - u2Hex a)
  let M : ℝ := |u1Hex a| + |u1Hex b| + |u2Hex a| + |u2Hex b|
  let N : ℤ := ⌈M⌉ + 1
  let roots (c₀ dc : ℝ) : Finset ℝ :=
    ((Finset.Icc (-N) N).image (fun k : ℤ ↦ ((k : ℝ) - c₀) / dc)).filter
      (fun t ↦ 0 < t ∧ t < 1)
  let ts : Finset ℝ := {0, 1} ∪ roots c₁ dc₁ ∪ roots c₂ dc₂ ∪ roots c₃ dc₃
  have hts_zero : (0 : ℝ) ∈ ts := by simp [ts]
  have hts_one : (1 : ℝ) ∈ ts := by simp [ts]
  have hts_range : ∀ s ∈ ts, 0 ≤ s ∧ s ≤ 1 := by
    intro s hs
    simp only [ts, roots, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter] at hs
    rcases hs with (((rfl | rfl) | ⟨_, h0, h1⟩) | ⟨_, h0, h1⟩) | ⟨_, h0, h1⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨h0.le, h1.le⟩
    · exact ⟨h0.le, h1.le⟩
    · exact ⟨h0.le, h1.le⟩
  have hcard_ge : 2 ≤ ts.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ ts := fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> assumption
    simpa [Finset.card_pair (zero_ne_one' ℝ)] using Finset.card_le_card hsub
  have hn_pos : 0 < ts.card := lt_of_lt_of_le (by norm_num) hcard_ge
  let t : Fin ts.card ↪o ℝ := ts.orderEmbOfFin rfl
  have ht_zero : t ⟨0, hn_pos⟩ = 0 := by
    rw [Finset.orderEmbOfFin_zero (k := ts.card) rfl hn_pos]
    exact le_antisymm (Finset.min'_le ts 0 hts_zero)
      (Finset.le_min' _ _ _ fun s hs ↦ (hts_range s hs).1)
  have ht_last : t ⟨ts.card - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ = 1 := by
    rw [Finset.orderEmbOfFin_last (k := ts.card) rfl hn_pos]
    exact le_antisymm (Finset.max'_le ts _ _ fun s hs ↦ (hts_range s hs).2)
      (Finset.le_max' ts 1 hts_one)
  have hM_lt_N : M < (N : ℝ) := by
    have hceil : M ≤ (⌈M⌉ : ℝ) := Int.le_ceil M
    dsimp only [N]; push_cast; linarith
  have hu1_eq : ∀ s : ℝ, u1Hex (γ s) = c₁ + s * dc₁ := fun s ↦ by
    simp only [γ, c₁, dc₁, u1Hex_add, u1Hex_smul, u1Hex_sub]
  have hu2_eq : ∀ s : ℝ, u2Hex (γ s) = c₂ + s * dc₂ := fun s ↦ by
    simp only [γ, c₂, dc₂, u2Hex_add, u2Hex_smul, u2Hex_sub]
  have hu3_eq : ∀ s : ℝ, u1Hex (γ s) - u2Hex (γ s) = c₃ + s * dc₃ := fun s ↦ by
    rw [hu1_eq, hu2_eq]; dsimp only [c₁, dc₁, c₂, dc₂, c₃, dc₃]; ring
  have hb1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |c₁ + s * dc₁| < (N : ℝ) := fun s hs ↦ by
    have hle := abs_affine_le_add (x := u1Hex a) (y := u1Hex b) hs.1 hs.2
    have hleM : |u1Hex a| + |u1Hex b| ≤ M := by
      dsimp only [M]; linarith [abs_nonneg (u2Hex a), abs_nonneg (u2Hex b)]
    exact (hle.trans hleM).trans_lt hM_lt_N
  have hb2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |c₂ + s * dc₂| < (N : ℝ) := fun s hs ↦ by
    have hle := abs_affine_le_add (x := u2Hex a) (y := u2Hex b) hs.1 hs.2
    have hleM : |u2Hex a| + |u2Hex b| ≤ M := by
      dsimp only [M]; linarith [abs_nonneg (u1Hex a), abs_nonneg (u1Hex b)]
    exact (hle.trans hleM).trans_lt hM_lt_N
  have hb3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |c₃ + s * dc₃| < (N : ℝ) := fun s hs ↦ by
    have h1 := abs_affine_le_add (x := u1Hex a) (y := u1Hex b) hs.1 hs.2
    have h2 := abs_affine_le_add (x := u2Hex a) (y := u2Hex b) hs.1 hs.2
    have h3 : c₃ + s * dc₃ = (u1Hex a + s * (u1Hex b - u1Hex a)) -
        (u2Hex a + s * (u2Hex b - u2Hex a)) := by
      dsimp only [c₃, dc₃]; ring
    rw [h3]
    exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_lt (by simpa [M, add_assoc] using hM_lt_N)
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hz_cont : Continuous (fun s : ℝ ↦ hexPlaneToTorus7 (γ s)) := by
    have hzeq : (fun s : ℝ ↦ hexPlaneToTorus7 (γ s)) =
        torus7HomeomorphHexTorus.symm ∘ QuotientAddGroup.mk ∘ γ := by
      funext s
      symm
      exact torus7HomeomorphHexTorus.symm_apply_eq.2
        (torus7ToHexTorus_hexTorusToTorus7 (QuotientAddGroup.mk (γ s))).symm
    rw [hzeq]
    exact torus7HomeomorphHexTorus.symm.continuous.comp
      (QuotientAddGroup.continuous_mk.comp hγ_cont)
  have hstep : ∀ (j : ℕ) (hj : j + 1 < ts.card),
      B147SameSimplex (z (t ⟨j, Nat.lt_of_succ_lt hj⟩)) (z (t ⟨j + 1, hj⟩)) ∧
      b147StepDist (z (t ⟨j, Nat.lt_of_succ_lt hj⟩)) (z (t ⟨j + 1, hj⟩)) =
        (t ⟨j + 1, hj⟩ - t ⟨j, Nat.lt_of_succ_lt hj⟩) * ‖hexPlaneToEucl (b - a)‖ := by
    intro j hj
    let t₀ := t ⟨j, Nat.lt_of_succ_lt hj⟩
    let t₁ := t ⟨j + 1, hj⟩
    have ht₀₁ : t₀ < t₁ := t.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
    have ht₀_ge : 0 ≤ t₀ := (hts_range t₀ (Finset.orderEmbOfFin_mem ts rfl _)).1
    have ht₁_le : t₁ ≤ 1 := (hts_range t₁ (Finset.orderEmbOfFin_mem ts rfl _)).2
    have hdisj : ∀ s ∈ ts, s ∉ Set.Ioo t₀ t₁ := by
      intro s hs hmem
      have hs_range : s ∈ Set.range t := by
        simpa [t, Finset.range_orderEmbOfFin ts rfl] using hs
      obtain ⟨k, rfl⟩ := hs_range
      have hjk : j < k.1 := Fin.mk_lt_mk.1 (t.strictMono.lt_iff_lt.1 hmem.1)
      have hkj : k.1 < j + 1 := Fin.mk_lt_mk.1 (t.strictMono.lt_iff_lt.1 hmem.2)
      omega
    let tₘ : ℝ := (t₀ + t₁) / 2
    have htₘ : tₘ ∈ Set.Ioo t₀ t₁ := ⟨by dsimp [tₘ]; linarith, by dsimp [tₘ]; linarith⟩
    have hav1 := affine_avoid_int_of_disjoint (tₘ := tₘ) ht₀_ge ht₁_le hb1
      (fun k hk _ h0 h1 ↦ by
        simp only [ts, roots, Finset.mem_union, Finset.mem_filter]
        left; left; right
        exact ⟨Finset.mem_image_of_mem _ hk, h0, h1⟩)
      hdisj
    have hav2 := affine_avoid_int_of_disjoint (tₘ := tₘ) ht₀_ge ht₁_le hb2
      (fun k hk _ h0 h1 ↦ by
        simp only [ts, roots, Finset.mem_union, Finset.mem_filter]
        left; right
        exact ⟨Finset.mem_image_of_mem _ hk, h0, h1⟩)
      hdisj
    have hav3 := affine_avoid_int_of_disjoint (tₘ := tₘ) ht₀_ge ht₁_le hb3
      (fun k hk _ h0 h1 ↦ by
        simp only [ts, roots, Finset.mem_union, Finset.mem_filter]
        right
        exact ⟨Finset.mem_image_of_mem _ hk, h0, h1⟩)
      hdisj
    have hm1 : ∀ s ∈ Set.Ioo t₀ t₁, ⌊u1Hex (γ s)⌋ = ⌊u1Hex (γ tₘ)⌋ := by
      simpa only [← hu1_eq] using
        floor_const_on_Ioo (g := fun s ↦ c₁ + s * dc₁)
          (continuous_const.add (continuous_id.smul continuous_const)) htₘ hav1
    have hm2 : ∀ s ∈ Set.Ioo t₀ t₁, ⌊u2Hex (γ s)⌋ = ⌊u2Hex (γ tₘ)⌋ := by
      simpa only [← hu2_eq] using
        floor_const_on_Ioo (g := fun s ↦ c₂ + s * dc₂)
          (continuous_const.add (continuous_id.smul continuous_const)) htₘ hav2
    have hm3 : ∀ s ∈ Set.Ioo t₀ t₁,
        ⌊u1Hex (γ s) - u2Hex (γ s)⌋ = ⌊u1Hex (γ tₘ) - u2Hex (γ tₘ)⌋ := by
      simpa only [← hu3_eq] using
        floor_const_on_Ioo (g := fun s ↦ c₃ + s * dc₃)
          (continuous_const.add (continuous_id.smul continuous_const)) htₘ hav3
    let m₁ := ⌊u1Hex (γ tₘ)⌋
    let m₂ := ⌊u2Hex (γ tₘ)⌋
    let i : Fin 7 := intToFin7 (m₁ + 2 * m₂)
    let bflag : Bool := if Int.fract (u2Hex (γ tₘ)) ≤ Int.fract (u1Hex (γ tₘ)) then false else true
    let p : Fin 7 × Bool := (i, bflag)
    have hfract_iff : ∀ s ∈ Set.Ioo t₀ t₁,
        (Int.fract (u2Hex (γ s)) ≤ Int.fract (u1Hex (γ s)) ↔
          Int.fract (u2Hex (γ tₘ)) ≤ Int.fract (u1Hex (γ tₘ))) := by
      intro s hs
      have h1 : Int.fract (u1Hex (γ s)) = u1Hex (γ s) - (m₁ : ℝ) := by rw [Int.fract, hm1 s hs]
      have h2 : Int.fract (u2Hex (γ s)) = u2Hex (γ s) - (m₂ : ℝ) := by rw [Int.fract, hm2 s hs]
      have h1m : Int.fract (u1Hex (γ tₘ)) = u1Hex (γ tₘ) - (m₁ : ℝ) := rfl
      have h2m : Int.fract (u2Hex (γ tₘ)) = u2Hex (γ tₘ) - (m₂ : ℝ) := rfl
      rw [h1, h2, h1m, h2m]
      have heq : (u2Hex (γ s) - (m₂ : ℝ) ≤ u1Hex (γ s) - (m₁ : ℝ)) ↔
          ((m₁ - m₂ : ℤ) : ℝ) ≤ u1Hex (γ s) - u2Hex (γ s) := by
        push_cast; constructor <;> intro h <;> linarith
      have heqm : (u2Hex (γ tₘ) - (m₂ : ℝ) ≤ u1Hex (γ tₘ) - (m₁ : ℝ)) ↔
          ((m₁ - m₂ : ℤ) : ℝ) ≤ u1Hex (γ tₘ) - u2Hex (γ tₘ) := by
        push_cast; constructor <;> intro h <;> linarith
      rw [heq, heqm, ← Int.le_floor, ← Int.le_floor, hm3 s hs]
    have hsupp_Ioo : ∀ s ∈ Set.Ioo t₀ t₁,
        (hexPlaneToTorus7 (γ s)).1.support ⊆ torus7Facet p := by
      intro s hs
      have hi_eq : intToFin7 (⌊u1Hex (γ s)⌋ + 2 * ⌊u2Hex (γ s)⌋) = i := by
        rw [hm1 s hs, hm2 s hs]
      by_cases hle : Int.fract (u2Hex (γ tₘ)) ≤ Int.fract (u1Hex (γ tₘ))
      · have hp_eq : p = (i, false) := by simp [p, bflag, hle]
        have hle_s : Int.fract (u2Hex (γ s)) ≤ Int.fract (u1Hex (γ s)) :=
          (hfract_iff s hs).2 hle
        intro v hv
        change v ∈ (hexPlaneToTorus7Finsupp (γ s)).support at hv
        rw [hexPlaneToTorus7Finsupp_of_le hle_s, hi_eq] at hv
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.single_apply, smul_eq_mul] at hv
        have hfac : torus7Facet (i, false) = {i, i + 1, i + 3} := rfl
        rw [hp_eq, hfac]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! hne
        simp [Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2] at hv
      · have hp_eq : p = (i, true) := by simp [p, bflag, hle]
        have hle_s : ¬Int.fract (u2Hex (γ s)) ≤ Int.fract (u1Hex (γ s)) := by
          rwa [hfract_iff s hs]
        intro v hv
        change v ∈ (hexPlaneToTorus7Finsupp (γ s)).support at hv
        rw [hexPlaneToTorus7Finsupp_of_not_le hle_s, hi_eq] at hv
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.single_apply, smul_eq_mul] at hv
        have hfac : torus7Facet (i, true) = {i, i + 2, i + 3} := rfl
        rw [hp_eq, hfac]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! hne
        simp [Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2] at hv
    have hsupp_Icc : ∀ s ∈ Set.Icc t₀ t₁,
        (hexPlaneToTorus7 (γ s)).1.support ⊆ torus7Facet p := by
      have hclosed : IsClosed {s : ℝ | (hexPlaneToTorus7 (γ s)).1.support ⊆ torus7Facet p} :=
        (isClosed_support_subset_torus7Facet p).preimage hz_cont
      have hclos : closure (Set.Ioo t₀ t₁) ⊆
          {s : ℝ | (hexPlaneToTorus7 (γ s)).1.support ⊆ torus7Facet p} :=
        (IsClosed.closure_subset_iff hclosed).2 fun s hs ↦ hsupp_Ioo s hs
      rw [closure_Ioo ht₀₁.ne] at hclos
      exact fun s hs ↦ hclos hs
    exact hexPlaneToTorus7_interval_step a b ht₀₁ ⟨p, hsupp_Icc⟩
  have hchain : ∀ (k : ℕ) (hk : k < ts.card),
      ∃ c : B147SimplexChain (z (t ⟨0, hn_pos⟩)) (z (t ⟨k, hk⟩)),
        c.length = (t ⟨k, hk⟩ - t ⟨0, hn_pos⟩) * ‖hexPlaneToEucl (b - a)‖ := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨.nil, ?_⟩
      simp
    | succ k ih =>
      intro hk1
      have hk : k < ts.card := Nat.lt_of_succ_lt hk1
      obtain ⟨c, hc⟩ := ih hk
      obtain ⟨hsame, hlen⟩ := hstep k hk1
      refine ⟨c.append (.cons hsame .nil), ?_⟩
      rw [B147SimplexChain.length_append, B147SimplexChain.length_cons,
        B147SimplexChain.length_nil, add_zero, hc, hlen]
      ring
  obtain ⟨c, hc⟩ := hchain (ts.card - 1) (Nat.sub_lt hn_pos Nat.one_pos)
  have hle := (b147FlatDist_le_length c).trans_eq hc
  rwa [ht_zero, ht_last, sub_zero, one_mul, hz0, hz1] at hle

/-- The intrinsic equilateral simplicial metric `b147FlatDist` on `B147Set` agrees with the
quotient Euclidean metric on `HexTorus` along `b147HomeomorphHexTorus`. -/
theorem b147FlatDist_eq_dist_hexTorus (x y : B147Set) :
    b147FlatDist x y = dist (b147HomeomorphHexTorus x) (b147HomeomorphHexTorus y) := by
  refine le_antisymm ?_ (le_b147FlatDist_of_forall dist_hexTorus_b147Homeomorph_le_length)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (b147HomeomorphHexTorus x)
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (b147HomeomorphHexTorus y)
  have hx_eq : torus7RealizationHomeomorphB147 (hexPlaneToTorus7 a) = x := by
    have ha' : (torus7HomeomorphHexTorus (hexPlaneToTorus7 a)) = b147HomeomorphHexTorus x := by
      change torus7ToHexTorus (hexTorusToTorus7 (QuotientAddGroup.mk a)) = _
      rw [torus7ToHexTorus_hexTorusToTorus7, ha]
    have hx' : hexPlaneToTorus7 a = torus7RealizationHomeomorphB147.symm x :=
      torus7HomeomorphHexTorus.injective ha'
    rw [hx', Homeomorph.apply_symm_apply]
  have hy_eq : ∀ v ∈ hexLattice,
      torus7RealizationHomeomorphB147 (hexPlaneToTorus7 (b + v)) = y := by
    intro v hv
    rw [hexPlaneToTorus7_add_mem hv]
    have hb' : (torus7HomeomorphHexTorus (hexPlaneToTorus7 b)) = b147HomeomorphHexTorus y := by
      change torus7ToHexTorus (hexTorusToTorus7 (QuotientAddGroup.mk b)) = _
      rw [torus7ToHexTorus_hexTorusToTorus7, hb]
    have hy' : hexPlaneToTorus7 b = torus7RealizationHomeomorphB147.symm y :=
      torus7HomeomorphHexTorus.injective hb'
    rw [hy', Homeomorph.apply_symm_apply]
  rw [← ha, ← hb, dist_hexTorus_mk, Metric.le_infDist ⟨0, zero_mem _⟩]
  rintro _ ⟨v, hv, rfl⟩
  have hle := b147FlatDist_hexPlaneToTorus7_le a (b + v)
  rw [hx_eq, hy_eq v hv] at hle
  refine hle.trans_eq ?_
  rw [dist_eq_norm, ← map_sub, ← norm_neg, ← map_neg]
  congr 2
  abel

/-- `b147HomeomorphHexTorus` is an isometry equivalence for the flat metric on `B147Set`. -/
@[expose] def b147IsometryEquivHexTorus : B147Set ≃ᵢ HexTorus where
  toEquiv := b147HomeomorphHexTorus.toEquiv
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist (b147HomeomorphHexTorus x) (b147HomeomorphHexTorus y) = dist x y
    rw [dist_b147Set_eq, b147FlatDist_eq_dist_hexTorus]

/-- The flat hexagonal torus isometry `h₁₄₇ : B₁₄₇ ≃ᵢ β₁₄₇` (`CP2paper.tex` lines 569–575). -/
@[expose] def h147Isometry : B147Set ≃ᵢ beta147 :=
  b147IsometryEquivHexTorus.trans hexTorusIsometryEquivBeta147

@[simp] theorem coe_h147Isometry (x : B147Set) : h147Isometry x = h147 x := rfl

@[simp] theorem b147HomeomorphHexTorus_b147Vertex (k : Fin 7) :
    b147HomeomorphHexTorus (b147Vertex k) = QuotientAddGroup.mk ((k.val : ℤ) • p2Hex) := by
  calc b147HomeomorphHexTorus (b147Vertex k)
      = torus7HomeomorphHexTorus (torus7RealizationHomeomorphB147.symm (b147Vertex k)) := rfl
    _ = torus7HomeomorphHexTorus (AbstractSimplicialComplex.vertex torus7 k) := by
        rw [torus7RealizationHomeomorphB147_symm_b147Vertex]
    _ = QuotientAddGroup.mk ((k.val : ℤ) • p2Hex) := torus7HomeomorphHexTorus_vertex k

/-- Adjacent vertices `[147]` and `2` of `B147Set` have flat distance `√(6/7)`, matching the
`√(6/7)` scaling of unit-edge equilateral triangles in `torus7` (`CP2paper.tex` line 569). -/
theorem dist_b147Vertex_zero_one : dist (b147Vertex 0) (b147Vertex 1) = Real.sqrt (6 / 7) :=
  dist_b147Vertex_ne (by decide)

/-! ### 4. $S$- and $T$-Equivariance of $h_{147}$ -/

theorem subdivRealS_mem_B147Set {x : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    (hx : x ∈ B147Set) : subdivRealS x ∈ B147Set :=
  ⟨⟨subdivRealS_image_cp2BSet 2 ▸ mem_image_of_mem subdivRealS hx.2,
    subdivRealS_image_cp2BSet 0 ▸ mem_image_of_mem subdivRealS hx.1.1⟩,
    subdivRealS_image_cp2BSet 1 ▸ mem_image_of_mem subdivRealS hx.1.2⟩

theorem subdivRealT_mem_B147Set {x : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    (hx : x ∈ B147Set) : subdivRealT x ∈ B147Set :=
  ⟨⟨subdivRealT_image_cp2BSet 0 ▸ mem_image_of_mem subdivRealT hx.1.1,
    subdivRealT_image_cp2BSet 1 ▸ mem_image_of_mem subdivRealT hx.1.2⟩,
    subdivRealT_image_cp2BSet 2 ▸ mem_image_of_mem subdivRealT hx.2⟩

private lemma b147VertexEmbed_mul_four (k : Fin 7) :
    b147VertexEmbed (4 * k) = subdivPermS (b147VertexEmbed k) := by
  fin_cases k <;> rfl

private lemma b147VertexEmbed_neg (k : Fin 7) :
    b147VertexEmbed (-k) = subdivPermT (b147VertexEmbed k) := by
  fin_cases k <;> rfl

private lemma torus7_invariant_mul_four :
    torus7.toPreAbstractSimplicialComplex.map (fun k : Fin 7 ↦ 4 * k) =
      torus7.toPreAbstractSimplicialComplex := by
  rw [torus7_def, map_ofFacetsFinset]; congr 1; decide

private lemma torus7_invariant_neg :
    torus7.toPreAbstractSimplicialComplex.map (fun k : Fin 7 ↦ -k) =
      torus7.toPreAbstractSimplicialComplex := by
  rw [torus7_def, map_ofFacetsFinset]; congr 1; decide

private def torus7SimplicialS :
    PreAbstractSimplicialComplex.SimplicialMap
      torus7.toPreAbstractSimplicialComplex torus7.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE (fun k : Fin 7 ↦ 4 * k)
    torus7_invariant_mul_four.le

private def torus7SimplicialT :
    PreAbstractSimplicialComplex.SimplicialMap
      torus7.toPreAbstractSimplicialComplex torus7.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE (fun k : Fin 7 ↦ -k)
    torus7_invariant_neg.le

private lemma torus7ToHexTorus_simplicialS
    (y : AbstractSimplicialComplex.Realization torus7) :
    torus7ToHexTorus (torus7SimplicialS.realizationMap y) =
      sigmaHexTorus (torus7ToHexTorus y) := by
  obtain ⟨p, hp, -⟩ := exists_torus7Facet_anchor (AbstractSimplicialComplex.support_mem torus7 y)
  obtain ⟨q, hq, -⟩ := exists_torus7Facet_anchor
    (AbstractSimplicialComplex.support_mem torus7 (torus7SimplicialS.realizationMap y))
  rw [torus7ToHexTorus_apply_of_subset hq, torus7ToHexTorus_apply_of_subset hp, sigmaHexTorus_mk]
  have hsum_q : ∑ v ∈ torus7Facet q,
      (torus7SimplicialS.realizationMap y).1 v • torus7Lift q v =
      ∑ k ∈ torus7Facet p, y.1 k • torus7Lift q (4 * k) := by
    rw [sum_facet_eq_sum_support _ hq, sum_facet_eq_sum_support y hp]
    change (torus7SimplicialS.realizationMap y).1.sum (fun v r ↦ r • torus7Lift q v) =
      y.1.sum (fun k r ↦ r • torus7Lift q (4 * k))
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      Finsupp.sum_mapDomain_index (fun v ↦ zero_smul ℝ (torus7Lift q v))
        (fun v r₁ r₂ ↦ add_smul r₁ r₂ (torus7Lift q v))]
    simp only [torus7SimplicialS, PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE]
  rw [hsum_q, map_sum]
  obtain ⟨k₀, hk₀⟩ := realization_support_nonempty y
  let d : hexPlane := torus7Lift q (4 * k₀) - sigmaHex (torus7Lift p k₀)
  have hsupp4 : ∀ k ∈ y.1.support, 4 * k ∈ torus7Facet q := fun k hk ↦ hq (by
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    have hmem := Finset.mem_image_of_mem (⇑torus7SimplicialS) hk
    simpa only [torus7SimplicialS, PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE]
      using hmem)
  have hd_mem : d ∈ hexLattice := by
    have h1 : (QuotientAddGroup.mk (torus7Lift q (4 * k₀)) : HexTorus) =
        QuotientAddGroup.mk (((4 * k₀).val : ℤ) • p2Hex) :=
      torus7Lift_mk_eq q (hsupp4 k₀ hk₀)
    have h3 : sigmaHexTorus (QuotientAddGroup.mk (torus7Lift p k₀)) =
        QuotientAddGroup.mk ((k₀.val : ℤ) • sigmaHex p2Hex) := by
      rw [torus7Lift_mk_eq p (hp hk₀), sigmaHexTorus_mk, map_zsmul]
    have h4 : (QuotientAddGroup.mk (((4 * k₀).val : ℤ) • p2Hex) : HexTorus) =
        QuotientAddGroup.mk ((k₀.val : ℤ) • sigmaHex p2Hex) := by
      rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff]
      obtain ⟨m, hm⟩ : ∃ m : ℤ, ((4 * k₀).val : ℤ) = 4 * (k₀.val : ℤ) - 7 * m := by
        fin_cases k₀ <;> [exact ⟨0, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩;
          exact ⟨2, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
      have heq : (((4 * k₀).val : ℤ) • p2Hex) - ((k₀.val : ℤ) • sigmaHex p2Hex) =
          (k₀.val : ℤ) • ((4 : ℤ) • p2Hex - sigmaHex p2Hex) - m • ((7 : ℤ) • p2Hex) := by
        rw [hm]; module
      rw [heq]
      refine sub_mem (zsmul_mem ?_ _) (zsmul_mem seven_smul_p2Hex_mem_hexLattice _)
      rw [four_smul_p2Hex_sub_sigmaHex]
      exact add_mem hexGen1_mem_hexLattice (zsmul_mem hexGen2_mem_hexLattice 2)
    have hqeq := QuotientAddGroup.eq.1 (h1.trans (h4.trans h3.symm))
    rwa [neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff] at hqeq
  have hconst : ∀ k ∈ y.1.support, torus7Lift q (4 * k) - sigmaHex (torus7Lift p k) = d := by
    intro k hk
    have hfin : ∀ p' q' : Fin 7 × Bool, ∀ a b : Fin 7,
        a ∈ torus7Facet p' → b ∈ torus7Facet p' →
        4 * a ∈ torus7Facet q' → 4 * b ∈ torus7Facet q' →
        (u1Lift q' (4 * a) - (-u1Lift p' a + u2Lift p' a)) -
          (u1Lift q' (4 * b) - (-u1Lift p' b + u2Lift p' b)) = 0 ∧
        (u2Lift q' (4 * a) - (-u1Lift p' a)) -
          (u2Lift q' (4 * b) - (-u1Lift p' b)) = 0 := by decide
    obtain ⟨hc1, hc2⟩ := hfin p q k k₀ (hp hk) (hp hk₀) (hsupp4 k hk) (hsupp4 k₀ hk₀)
    have hc1' : (u1Lift q (4 * k) : ℝ) - (-u1Lift p k + u2Lift p k) =
        u1Lift q (4 * k₀) - (-u1Lift p k₀ + u2Lift p k₀) := by
      exact_mod_cast sub_eq_zero.1 hc1
    have hc2' : (u2Lift q (4 * k) : ℝ) - (-u1Lift p k) =
        u2Lift q (4 * k₀) - (-u1Lift p k₀) := by
      exact_mod_cast sub_eq_zero.1 hc2
    have hL1 : torus7Lift q (4 * k) =
        (u1Lift q (4 * k) : ℝ) • p2Hex + (u2Lift q (4 * k) : ℝ) • w2Hex := rfl
    have hL2 : sigmaHex (torus7Lift p k) =
        (-(u1Lift p k : ℝ) + u2Lift p k) • p2Hex + (-(u1Lift p k : ℝ)) • w2Hex := by
      change sigmaHex (fromU1U2 (u1Lift p k) (u2Lift p k)) = _
      rw [sigmaHex_fromU1U2]
      rfl
    have hL1₀ : torus7Lift q (4 * k₀) =
        (u1Lift q (4 * k₀) : ℝ) • p2Hex + (u2Lift q (4 * k₀) : ℝ) • w2Hex := rfl
    have hL2₀ : sigmaHex (torus7Lift p k₀) =
        (-(u1Lift p k₀ : ℝ) + u2Lift p k₀) • p2Hex + (-(u1Lift p k₀ : ℝ)) • w2Hex := by
      change sigmaHex (fromU1U2 (u1Lift p k₀) (u2Lift p k₀)) = _
      rw [sigmaHex_fromU1U2]
      rfl
    dsimp only [d]
    rw [hL1, hL2, hL1₀, hL2₀]
    calc (u1Lift q (4 * k) : ℝ) • p2Hex + (u2Lift q (4 * k) : ℝ) • w2Hex -
          ((-(u1Lift p k : ℝ) + u2Lift p k) • p2Hex + (-(u1Lift p k : ℝ)) • w2Hex)
        = ((u1Lift q (4 * k) : ℝ) - (-u1Lift p k + u2Lift p k)) • p2Hex +
            ((u2Lift q (4 * k) : ℝ) - (-u1Lift p k)) • w2Hex := by module
      _ = ((u1Lift q (4 * k₀) : ℝ) - (-u1Lift p k₀ + u2Lift p k₀)) • p2Hex +
            ((u2Lift q (4 * k₀) : ℝ) - (-u1Lift p k₀)) • w2Hex := by rw [hc1', hc2']
      _ = (u1Lift q (4 * k₀) : ℝ) • p2Hex + (u2Lift q (4 * k₀) : ℝ) • w2Hex -
          ((-(u1Lift p k₀ : ℝ) + u2Lift p k₀) • p2Hex + (-(u1Lift p k₀ : ℝ)) • w2Hex) := by module
  have hsum1 : ∑ i ∈ y.1.support, y.1 i = 1 :=
    AbstractSimplicialComplex.Realization.sum_eq_one torus7 y
  have hdiff : ∑ k ∈ torus7Facet p, y.1 k • torus7Lift q (4 * k) -
      ∑ k ∈ torus7Facet p, sigmaHex (y.1 k • torus7Lift p k) = d := by
    rw [sum_facet_eq_sum_support y hp,
      (Finset.sum_subset hp fun k _ hkn ↦ by simp [Finsupp.notMem_support_iff.1 hkn]).symm,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ y.1.support,
        y.1 k • torus7Lift q (4 * k) - sigmaHex (y.1 k • torus7Lift p k) =
          y.1 k • d := fun k hk ↦ by
      rw [sigmaHex_smul, ← smul_sub, hconst k hk]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hsum1, one_smul]
  rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff, hdiff]
  exact hd_mem

private lemma torus7ToHexTorus_simplicialT
    (y : AbstractSimplicialComplex.Realization torus7) :
    torus7ToHexTorus (torus7SimplicialT.realizationMap y) = -torus7ToHexTorus y := by
  obtain ⟨p, hp, -⟩ := exists_torus7Facet_anchor (AbstractSimplicialComplex.support_mem torus7 y)
  obtain ⟨q, hq, -⟩ := exists_torus7Facet_anchor
    (AbstractSimplicialComplex.support_mem torus7 (torus7SimplicialT.realizationMap y))
  rw [torus7ToHexTorus_apply_of_subset hq, torus7ToHexTorus_apply_of_subset hp,
    ← QuotientAddGroup.mk_neg]
  have hsum_q : ∑ v ∈ torus7Facet q,
      (torus7SimplicialT.realizationMap y).1 v • torus7Lift q v =
      ∑ k ∈ torus7Facet p, y.1 k • torus7Lift q (-k) := by
    rw [sum_facet_eq_sum_support _ hq, sum_facet_eq_sum_support y hp]
    change (torus7SimplicialT.realizationMap y).1.sum (fun v r ↦ r • torus7Lift q v) =
      y.1.sum (fun k r ↦ r • torus7Lift q (-k))
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      Finsupp.sum_mapDomain_index (fun v ↦ zero_smul ℝ (torus7Lift q v))
        (fun v r₁ r₂ ↦ add_smul r₁ r₂ (torus7Lift q v))]
    simp only [torus7SimplicialT, PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE]
  rw [hsum_q]
  obtain ⟨k₀, hk₀⟩ := realization_support_nonempty y
  let d : hexPlane := torus7Lift q (-k₀) - (-(torus7Lift p k₀))
  have hsuppn : ∀ k ∈ y.1.support, -k ∈ torus7Facet q := fun k hk ↦ hq (by
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    have hmem := Finset.mem_image_of_mem (⇑torus7SimplicialT) hk
    simpa only [torus7SimplicialT, PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE]
      using hmem)
  have hd_mem : d ∈ hexLattice := by
    have h1 : (QuotientAddGroup.mk (torus7Lift q (-k₀)) : HexTorus) =
        QuotientAddGroup.mk (((-k₀).val : ℤ) • p2Hex) :=
      torus7Lift_mk_eq q (hsuppn k₀ hk₀)
    have h2 : (QuotientAddGroup.mk (-(torus7Lift p k₀)) : HexTorus) =
        -QuotientAddGroup.mk ((k₀.val : ℤ) • p2Hex) := by
      rw [QuotientAddGroup.mk_neg, neg_inj]; exact torus7Lift_mk_eq p (hp hk₀)
    have h3 : (QuotientAddGroup.mk (((-k₀).val : ℤ) • p2Hex) : HexTorus) =
        -QuotientAddGroup.mk ((k₀.val : ℤ) • p2Hex) := by
      rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub,
        hexLattice.neg_mem_iff]
      obtain ⟨m, hm⟩ : ∃ m : ℤ, ((-k₀).val : ℤ) + (k₀.val : ℤ) = 7 * m := by
        fin_cases k₀ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩;
          exact ⟨1, rfl⟩; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩]
      have heq : (((-k₀).val : ℤ) • p2Hex) - -((k₀.val : ℤ) • p2Hex) = m • ((7 : ℤ) • p2Hex) := by
        rw [sub_neg_eq_add, ← add_zsmul, hm]; module
      rw [heq]; exact zsmul_mem seven_smul_p2Hex_mem_hexLattice m
    have hqeq := QuotientAddGroup.eq.1 (h1.trans (h3.trans h2.symm))
    rwa [neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff] at hqeq
  have hconst : ∀ k ∈ y.1.support, torus7Lift q (-k) - (-(torus7Lift p k)) = d := by
    intro k hk
    have hfin : ∀ p' q' : Fin 7 × Bool, ∀ a b : Fin 7,
        a ∈ torus7Facet p' → b ∈ torus7Facet p' →
        -a ∈ torus7Facet q' → -b ∈ torus7Facet q' →
        (u1Lift q' (-a) + u1Lift p' a) - (u1Lift q' (-b) + u1Lift p' b) = 0 ∧
        (u2Lift q' (-a) + u2Lift p' a) - (u2Lift q' (-b) + u2Lift p' b) = 0 := by decide
    obtain ⟨hc1, hc2⟩ := hfin p q k k₀ (hp hk) (hp hk₀) (hsuppn k hk) (hsuppn k₀ hk₀)
    have hc1' : (u1Lift q (-k) : ℝ) + u1Lift p k = u1Lift q (-k₀) + u1Lift p k₀ := by
      exact_mod_cast sub_eq_zero.1 hc1
    have hc2' : (u2Lift q (-k) : ℝ) + u2Lift p k = u2Lift q (-k₀) + u2Lift p k₀ := by
      exact_mod_cast sub_eq_zero.1 hc2
    have hL1 : torus7Lift q (-k) =
        (u1Lift q (-k) : ℝ) • p2Hex + (u2Lift q (-k) : ℝ) • w2Hex := rfl
    have hL2 : torus7Lift p k = (u1Lift p k : ℝ) • p2Hex + (u2Lift p k : ℝ) • w2Hex := rfl
    have hL1₀ : torus7Lift q (-k₀) =
        (u1Lift q (-k₀) : ℝ) • p2Hex + (u2Lift q (-k₀) : ℝ) • w2Hex := rfl
    have hL2₀ : torus7Lift p k₀ = (u1Lift p k₀ : ℝ) • p2Hex + (u2Lift p k₀ : ℝ) • w2Hex := rfl
    dsimp only [d]
    rw [hL1, hL2, hL1₀, hL2₀]
    calc (u1Lift q (-k) : ℝ) • p2Hex + (u2Lift q (-k) : ℝ) • w2Hex -
          -((u1Lift p k : ℝ) • p2Hex + (u2Lift p k : ℝ) • w2Hex)
        = ((u1Lift q (-k) : ℝ) + u1Lift p k) • p2Hex +
            ((u2Lift q (-k) : ℝ) + u2Lift p k) • w2Hex := by module
      _ = ((u1Lift q (-k₀) : ℝ) + u1Lift p k₀) • p2Hex +
            ((u2Lift q (-k₀) : ℝ) + u2Lift p k₀) • w2Hex := by rw [hc1', hc2']
      _ = (u1Lift q (-k₀) : ℝ) • p2Hex + (u2Lift q (-k₀) : ℝ) • w2Hex -
          -((u1Lift p k₀ : ℝ) • p2Hex + (u2Lift p k₀ : ℝ) • w2Hex) := by module
  have hsum1 : ∑ i ∈ y.1.support, y.1 i = 1 :=
    AbstractSimplicialComplex.Realization.sum_eq_one torus7 y
  have hdiff : ∑ k ∈ torus7Facet p, y.1 k • torus7Lift q (-k) -
      -(∑ k ∈ torus7Facet p, y.1 k • torus7Lift p k) = d := by
    rw [sum_facet_eq_sum_support y hp, sum_facet_eq_sum_support y hp,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ y.1.support,
        y.1 k • torus7Lift q (-k) - -(y.1 k • torus7Lift p k) = y.1 k • d := fun k hk ↦ by
      rw [← smul_neg, ← smul_sub, hconst k hk]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hsum1, one_smul]
  rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff, hdiff]
  exact hd_mem

private lemma torus7RealizationHomeomorphB147_mapDomain
    (φ : PreAbstractSimplicialComplex.SimplicialMap
      torus7.toPreAbstractSimplicialComplex torus7.toPreAbstractSimplicialComplex)
    (ψ : CP2SubdivVertex → CP2SubdivVertex)
    (hcomm : ∀ k : Fin 7, b147VertexEmbed (φ k) = ψ (b147VertexEmbed k))
    (y : AbstractSimplicialComplex.Realization torus7) :
    (torus7RealizationHomeomorphB147 (φ.realizationMap y)).1.1 =
      Finsupp.mapDomain ψ (torus7RealizationHomeomorphB147 y).1.1 := by
  rw [torus7RealizationHomeomorphB147_apply, torus7RealizationHomeomorphB147_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1; funext k; exact hcomm k

/-- Equivariance of `h₁₄₇` with respect to the $3$-fold symmetry $S$ (`CP2paper.tex` line 571):
`h₁₄₇ (S x) = Σ (h₁₄₇ x)` for all `x ∈ B₁₄₇`. -/
theorem h147_subdivRealS {x : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    (hx : x ∈ B147Set) :
    (h147 ⟨subdivRealS x, subdivRealS_mem_B147Set hx⟩ : ComplexProjectiveSpace 2) =
      sigmaComplex (h147 ⟨x, hx⟩) := by
  let y := torus7RealizationHomeomorphB147.symm ⟨x, hx⟩
  have hy : torus7RealizationHomeomorphB147 y = ⟨x, hx⟩ :=
    torus7RealizationHomeomorphB147.apply_symm_apply ⟨x, hx⟩
  have hSy : torus7RealizationHomeomorphB147 (torus7SimplicialS.realizationMap y) =
      ⟨subdivRealS x, subdivRealS_mem_B147Set hx⟩ := by
    apply Subtype.ext; apply Subtype.ext
    rw [torus7RealizationHomeomorphB147_mapDomain _ subdivPermS
      (fun k ↦ by simpa [torus7SimplicialS] using b147VertexEmbed_mul_four k) y,
      hy, subdivRealS_val]
  rw [← hSy, ← hy]
  change (hexTorusHomeomorphBeta147 (torus7HomeomorphHexTorus
    (torus7RealizationHomeomorphB147.symm
      (torus7RealizationHomeomorphB147 (torus7SimplicialS.realizationMap y)))) :
    ComplexProjectiveSpace 2) =
    sigmaComplex (hexTorusHomeomorphBeta147 (torus7HomeomorphHexTorus
      (torus7RealizationHomeomorphB147.symm (torus7RealizationHomeomorphB147 y))))
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    torus7HomeomorphHexTorus_apply, torus7HomeomorphHexTorus_apply,
    torus7ToHexTorus_simplicialS, hexTorusHomeomorphBeta147_sigmaHexTorus]

/-- Equivariance of `h₁₄₇` with respect to the involution $T$ (`CP2paper.tex` line 612):
`h₁₄₇ (T x) = 𝒯 (h₁₄₇ x)` for all `x ∈ B₁₄₇`. -/
theorem h147_subdivRealT {x : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    (hx : x ∈ B147Set) :
    (h147 ⟨subdivRealT x, subdivRealT_mem_B147Set hx⟩ : ComplexProjectiveSpace 2) =
      tauComplex (h147 ⟨x, hx⟩) := by
  let y := torus7RealizationHomeomorphB147.symm ⟨x, hx⟩
  have hy : torus7RealizationHomeomorphB147 y = ⟨x, hx⟩ :=
    torus7RealizationHomeomorphB147.apply_symm_apply ⟨x, hx⟩
  have hTy : torus7RealizationHomeomorphB147 (torus7SimplicialT.realizationMap y) =
      ⟨subdivRealT x, subdivRealT_mem_B147Set hx⟩ := by
    apply Subtype.ext; apply Subtype.ext
    rw [torus7RealizationHomeomorphB147_mapDomain _ subdivPermT
      (fun k ↦ by simpa [torus7SimplicialT] using b147VertexEmbed_neg k) y,
      hy, subdivRealT_val]
  rw [← hTy, ← hy]
  change (hexTorusHomeomorphBeta147 (torus7HomeomorphHexTorus
    (torus7RealizationHomeomorphB147.symm
      (torus7RealizationHomeomorphB147 (torus7SimplicialT.realizationMap y)))) :
    ComplexProjectiveSpace 2) =
    tauComplex (hexTorusHomeomorphBeta147 (torus7HomeomorphHexTorus
      (torus7RealizationHomeomorphB147.symm (torus7RealizationHomeomorphB147 y))))
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    torus7HomeomorphHexTorus_apply, torus7HomeomorphHexTorus_apply,
    torus7ToHexTorus_simplicialT, hexTorusHomeomorphBeta147_neg]

/-! ### 5. Green Loop Correspondence (`a₁₄ ↦ α₁₄`, `a₁₄' ↦ ∂Δ₁₄'`) and Vertex/Midpoint Images -/

/-- Barycentric edge midpoint of an edge `{u, v}` of `torus7` realized in `B147Set`. -/
@[expose] def b147EdgeMidpoint (u v : Fin 7) (huv : ({u, v} : Finset (Fin 7)) ∈ torus7) : B147Set :=
  torus7RealizationHomeomorphB147
    (AbstractSimplicialComplex.faceInclusion torus7 ⟨{u, v}, huv⟩
      ⟨(1 / 2 : ℝ) • Finsupp.single u (1 : ℝ) + (1 / 2 : ℝ) • Finsupp.single v (1 : ℝ), by
        simpa only [zero_smul, add_zero] using
          triple_finsupp_mem_convexHull (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) le_rfl
            (by norm_num) (by simp) (by simp) (by simp : u ∈ ({u, v} : Finset (Fin 7)))⟩)

private lemma b147HomeomorphHexTorus_edgeMidpoint {u v : Fin 7}
    {huv : ({u, v} : Finset (Fin 7)) ∈ torus7} {p : Fin 7 × Bool}
    (hu : u ∈ torus7Facet p) (hv : v ∈ torus7Facet p) :
    b147HomeomorphHexTorus (b147EdgeMidpoint u v huv) =
      QuotientAddGroup.mk ((1 / 2 : ℝ) • torus7Lift p u + (1 / 2 : ℝ) • torus7Lift p v) := by
  have hsub : (torus7RealizationHomeomorphB147.symm (b147EdgeMidpoint u v huv)).1.support ⊆
      torus7Facet p := by
    intro w hw
    simp only [b147EdgeMidpoint, Homeomorph.symm_apply_apply,
      AbstractSimplicialComplex.faceInclusion_val, Finsupp.mem_support_iff,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hw
    by_cases hwu : w = u
    · exact hwu ▸ hu
    · by_cases hwv : w = v
      · exact hwv ▸ hv
      · simp [Ne.symm hwu, Ne.symm hwv] at hw
  change torus7ToHexTorus (torus7RealizationHomeomorphB147.symm (b147EdgeMidpoint u v huv)) = _
  rw [torus7ToHexTorus_apply_of_subset hsub]
  congr 1
  rw [sum_facet_eq_sum_support _ hsub]
  have hsupp : (torus7RealizationHomeomorphB147.symm (b147EdgeMidpoint u v huv)).1.support ⊆
      {u, v} := by
    intro w hw
    simp only [b147EdgeMidpoint, Homeomorph.symm_apply_apply,
      AbstractSimplicialComplex.faceInclusion_val, Finsupp.mem_support_iff,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! hne; simp [Ne.symm hne.1, Ne.symm hne.2] at hw
  rw [Finset.sum_subset hsupp fun w _ hwn ↦ by simp [Finsupp.notMem_support_iff.1 hwn]]
  by_cases huv_eq : u = v
  · subst huv_eq
    rw [Finset.pair_eq_singleton, Finset.sum_singleton]
    ext i
    simp only [b147EdgeMidpoint, Homeomorph.symm_apply_apply,
      AbstractSimplicialComplex.faceInclusion_val, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, Pi.add_apply, Pi.smul_apply,
      coe_hexPlane_add, coe_hexPlane_smul]
    ring
  · rw [Finset.sum_pair huv_eq]
    simp only [b147EdgeMidpoint, Homeomorph.symm_apply_apply,
      AbstractSimplicialComplex.faceInclusion_val, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, huv_eq, Ne.symm huv_eq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]

/-- The central vertex `[147]` in `B147Set`. -/
@[expose] def center147B147 : B147Set := b147Vertex 0

/-- Original vertex `2` (0-indexed `.orig 1`) in `B147Set`. -/
@[expose] def orig2B147 : B147Set := b147Vertex 1

/-- The edge midpoint `[56]` (`{3, 4}` in `torus7`) in `B147Set`. -/
@[expose] def mid56B147 : B147Set :=
  b147EdgeMidpoint 3 4 (torus7.isRelLowerSet_faces.mem_of_le (torus7Facet_mem (3, false))
    (by decide) (by decide))

/-- The edge midpoint `[23]` (`{6, 1}` in `torus7`) in `B147Set`. -/
@[expose] def mid23B147 : B147Set :=
  b147EdgeMidpoint 6 1 (torus7.isRelLowerSet_faces.mem_of_le (torus7Facet_mem (6, true))
    (by decide) (by decide))

/-- The edge midpoint `[89]` (`{2, 5}` in `torus7`) in `B147Set`. -/
@[expose] def mid89B147 : B147Set :=
  b147EdgeMidpoint 2 5 (torus7.isRelLowerSet_faces.mem_of_le (torus7Facet_mem (2, false))
    (by decide) (by decide))

/-- `h₁₄₇([147]) = [1 : 1 : 1]` (`CP2paper.tex` line 688). -/
theorem h147_center147 :
    (h147 center147B147 : ComplexProjectiveSpace 2) = affineParam 0 ![1, 1] := by
  simp only [h147, center147B147, Homeomorph.trans_apply, b147HomeomorphHexTorus_b147Vertex,
    Fin.val_zero, Nat.cast_zero, zero_smul, coe_hexTorusHomeomorphBeta147_mk]
  exact hexMap_zero

private lemma p2Hex_val0 : p2Hex.1 0 = -1 / 7 := rfl
private lemma p2Hex_val1 : p2Hex.1 1 = 5 / 7 := rfl
private lemma p2Hex_val2 : p2Hex.1 2 = -4 / 7 := rfl
private lemma w2Hex_val0 : w2Hex.1 0 = 5 / 7 := rfl
private lemma w2Hex_val1 : w2Hex.1 1 = -4 / 7 := rfl
private lemma w2Hex_val2 : w2Hex.1 2 = -1 / 7 := rfl
private lemma torus7Lift_eq (p : Fin 7 × Bool) (v : Fin 7) :
    torus7Lift p v = (u1Lift p v : ℝ) • p2Hex + (u2Lift p v : ℝ) • w2Hex := rfl

/-- `h₁₄₇(2) = [1 : e^{4πi/7} : e^{12πi/7}]` (`CP2paper.tex` line 690). -/
theorem h147_orig2 :
    (h147 orig2B147 : ComplexProjectiveSpace 2) =
      affineParam 0 ![Complex.exp (4 * Real.pi * Complex.I / 7),
        Complex.exp (12 * Real.pi * Complex.I / 7)] := by
  simp only [h147, orig2B147, Homeomorph.trans_apply, b147HomeomorphHexTorus_b147Vertex,
    Fin.val_one, Nat.cast_one, one_smul, coe_hexTorusHomeomorphBeta147_mk, hexMap_eq_affineParam]
  congr 1; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      p2Hex_val0, p2Hex_val1, p2Hex_val2]
  · congr 1; push_cast; ring
  · exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩

private lemma b147HomeomorphHexTorus_edgeMidpoint_eq {u v : Fin 7}
    {huv : ({u, v} : Finset (Fin 7)) ∈ torus7} {p : Fin 7 × Bool}
    (hu : u ∈ torus7Facet p) (hv : v ∈ torus7Facet p) (q : hexPlane)
    (hlat : (1 / 2 : ℝ) • torus7Lift p u + (1 / 2 : ℝ) • torus7Lift p v - q ∈ hexLattice) :
    b147HomeomorphHexTorus (b147EdgeMidpoint u v huv) = QuotientAddGroup.mk q := by
  rw [b147HomeomorphHexTorus_edgeMidpoint hu hv, QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub,
    hexLattice.neg_mem_iff]
  exact hlat

/-- `h₁₄₇([56]) = [1 : 1 : -1]` (`CP2paper.tex` line 689). -/
theorem h147_mid56 : (h147 mid56B147 : ComplexProjectiveSpace 2) = affineParam 0 ![1, -1] := by
  have hmk : b147HomeomorphHexTorus mid56B147 =
      QuotientAddGroup.mk ⟨![-1 / 2, -1 / 2, 1], by norm_num [mem_hexPlane_iff]⟩ := by
    refine b147HomeomorphHexTorus_edgeMidpoint_eq (p := (3, false)) (by decide) (by decide) _ ?_
    have hu13 : u1Lift (3, false) 3 = 3 := by decide
    have hu23 : u2Lift (3, false) 3 = 0 := by decide
    have hu14 : u1Lift (3, false) 4 = 4 := by decide
    have hu24 : u2Lift (3, false) 4 = 0 := by decide
    have heq : (1 / 2 : ℝ) • torus7Lift (3, false) 3 + (1 / 2 : ℝ) • torus7Lift (3, false) 4 -
        ⟨![-1 / 2, -1 / 2, 1], by norm_num [mem_hexPlane_iff]⟩ = hexGen2 - hexGen3 := by
      rw [torus7Lift_eq, torus7Lift_eq, hu13, hu23, hu14, hu24]
      ext k; fin_cases k <;>
        simp [hexGen2_def, hexGen3_def, coe_hexPlane_add, coe_hexPlane_sub, coe_hexPlane_smul,
          p2Hex_val0, p2Hex_val1, p2Hex_val2] <;> norm_num
    rw [heq]; exact sub_mem hexGen2_mem_hexLattice hexGen3_mem_hexLattice
  rw [h147, Homeomorph.trans_apply, hmk, coe_hexTorusHomeomorphBeta147_mk, hexMap_midpoint_three]

/-- `h₁₄₇([23]) = [1 : -1 : 1]` (`CP2paper.tex` lines 612–614). -/
theorem h147_mid23 : (h147 mid23B147 : ComplexProjectiveSpace 2) = affineParam 0 ![-1, 1] := by
  have hmk : b147HomeomorphHexTorus mid23B147 =
      QuotientAddGroup.mk ⟨![-1 / 2, 1, -1 / 2], by norm_num [mem_hexPlane_iff]⟩ := by
    refine b147HomeomorphHexTorus_edgeMidpoint_eq (p := (6, true)) (by decide) (by decide) _ ?_
    have hu16 : u1Lift (6, true) 6 = 6 := by decide
    have hu26 : u2Lift (6, true) 6 = 0 := by decide
    have hu11 : u1Lift (6, true) 1 = 6 := by decide
    have hu21 : u2Lift (6, true) 1 = 1 := by decide
    have heq : (1 / 2 : ℝ) • torus7Lift (6, true) 6 + (1 / 2 : ℝ) • torus7Lift (6, true) 1 -
        ⟨![-1 / 2, 1, -1 / 2], by norm_num [mem_hexPlane_iff]⟩ = hexGen1 + (2 : ℤ) • hexGen2 := by
      rw [torus7Lift_eq, torus7Lift_eq, hu16, hu26, hu11, hu21]
      ext k; fin_cases k <;>
        simp [hexGen1_def, hexGen2_def, coe_hexPlane_add, coe_hexPlane_sub, coe_hexPlane_smul,
          coe_hexPlane_zsmul, p2Hex_val0, p2Hex_val1, p2Hex_val2, w2Hex_val0, w2Hex_val1,
          w2Hex_val2] <;> norm_num
    rw [heq]; exact add_mem hexGen1_mem_hexLattice (zsmul_mem hexGen2_mem_hexLattice 2)
  rw [h147, Homeomorph.trans_apply, hmk, coe_hexTorusHomeomorphBeta147_mk, hexMap_midpoint_two]

/-- `h₁₄₇([89]) = [1 : -1 : -1]` (`CP2paper.tex` lines 612–614). -/
theorem h147_mid89 : (h147 mid89B147 : ComplexProjectiveSpace 2) = affineParam 0 ![-1, -1] := by
  have hmk : b147HomeomorphHexTorus mid89B147 =
      QuotientAddGroup.mk ⟨![1, -1 / 2, -1 / 2], by norm_num [mem_hexPlane_iff]⟩ := by
    refine b147HomeomorphHexTorus_edgeMidpoint_eq (p := (2, false)) (by decide) (by decide) _ ?_
    have hu12 : u1Lift (2, false) 2 = 2 := by decide
    have hu22 : u2Lift (2, false) 2 = 0 := by decide
    have hu15 : u1Lift (2, false) 5 = 3 := by decide
    have hu25 : u2Lift (2, false) 5 = 1 := by decide
    have heq : (1 / 2 : ℝ) • torus7Lift (2, false) 2 + (1 / 2 : ℝ) • torus7Lift (2, false) 5 -
        ⟨![1, -1 / 2, -1 / 2], by norm_num [mem_hexPlane_iff]⟩ = hexGen2 := by
      rw [torus7Lift_eq, torus7Lift_eq, hu12, hu22, hu15, hu25]
      ext k; fin_cases k <;>
        simp [hexGen2_def, coe_hexPlane_add, coe_hexPlane_sub, coe_hexPlane_smul,
          p2Hex_val0, p2Hex_val1, p2Hex_val2, w2Hex_val0, w2Hex_val1, w2Hex_val2] <;> norm_num
    rw [heq]; exact hexGen2_mem_hexLattice
  rw [h147, Homeomorph.trans_apply, hmk, coe_hexTorusHomeomorphBeta147_mk, hexMap_midpoint_one]

/-- Direction `(1, 1, -2) ∈ hexLattice` along `x₁ = x₄` (`x₀ = x₁`). -/
@[expose] def diagDirHex : hexPlane := ⟨![1, 1, -2], by norm_num [mem_hexPlane_iff]⟩

private lemma diagDirHex_mem_hexLattice : diagDirHex ∈ hexLattice := by
  have h : diagDirHex = -hexGen3 := by ext i; fin_cases i <;> norm_num [diagDirHex, hexGen3_def]
  rw [h]; exact neg_mem hexGen3_mem_hexLattice

/-- Closed diagonal geodesic loop in `B147Set` parallel to `x₁ = x₄` starting at `base`. -/
@[expose] def hexLineLoop (base : hexPlane) : C(Circle, B147Set) :=
  let line : AddCircle (1 : ℝ) → HexTorus :=
    Quotient.lift (fun r : ℝ ↦ (QuotientAddGroup.mk (base + (-r) • diagDirHex) : HexTorus))
      fun r s hrs ↦ by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 hrs)
        rw [zsmul_eq_mul, mul_one] at hk
        rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff]
        have heq : (base + (-r) • diagDirHex) - (base + (-s) • diagDirHex) = k • diagDirHex := by
          ext i; fin_cases i <;>
            (simp [diagDirHex, coe_hexPlane_add, coe_hexPlane_smul, coe_hexPlane_zsmul]; linarith)
        rw [heq]; exact zsmul_mem diagDirHex_mem_hexLattice k
  have hcont : Continuous line :=
    Continuous.quotient_lift (QuotientAddGroup.continuous_mk.comp
      (Continuous.subtype_mk
        (continuous_const.add (continuous_neg.smul continuous_const)) _)) _
  ⟨b147HomeomorphHexTorus.symm ∘ line ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
    b147HomeomorphHexTorus.symm.continuous.comp
      (hcont.comp (AddCircle.homeomorphCircle one_ne_zero).symm.continuous)⟩

private lemma h147_hexLineLoop_apply (base : hexPlane) (u : Circle) :
    ∃ r : ℝ, u = Circle.exp (2 * Real.pi * r) ∧
      (h147 (hexLineLoop base u) : ComplexProjectiveSpace 2) =
        hexMap (base + (-r) • diagDirHex) := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective
    ((AddCircle.homeomorphCircle one_ne_zero).symm u)
  refine ⟨r, ?_, ?_⟩
  · have h := congrArg (AddCircle.homeomorphCircle one_ne_zero) hr
    simpa [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk] using h.symm
  · have hx : b147HomeomorphHexTorus (hexLineLoop base u) =
        QuotientAddGroup.mk (base + (-r) • diagDirHex) := by
      dsimp only [hexLineLoop, ContinuousMap.coe_mk, comp_apply]
      rw [← hr, Homeomorph.apply_symm_apply]
      rfl
    change (hexTorusHomeomorphBeta147 (b147HomeomorphHexTorus (hexLineLoop base u)) :
      ComplexProjectiveSpace 2) = _
    rw [hx, coe_hexTorusHomeomorphBeta147_mk]
private lemma addCircle_symm_one :
    (AddCircle.homeomorphCircle one_ne_zero).symm 1 = (0 : AddCircle (1 : ℝ)) := by
  apply (AddCircle.homeomorphCircle one_ne_zero).injective; simp [AddCircle.homeomorphCircle_apply]
private lemma addCircle_symm_neg_one :
    (AddCircle.homeomorphCircle one_ne_zero).symm (-1) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  apply (AddCircle.homeomorphCircle one_ne_zero).injective
  simp only [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk, div_one]
  ext; simp only [Circle.coe_neg, Circle.coe_one, one_div, Circle.coe_exp, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_inv]
  rw [show (2 : ℂ) * Real.pi * 2⁻¹ * Complex.I = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]
/-- The green closed geodesic loop `a₁₄` in `B₁₄₇` along `x₁ = x₄` (`x₀ = x₁`), passing through
`[147]` and `[56]` (`CP2paper.tex` lines 387–391, 572). -/
@[expose] def a14Loop : C(Circle, B147Set) := hexLineLoop 0
theorem a14Loop_one : a14Loop 1 = center147B147 := by
  apply b147HomeomorphHexTorus.injective
  dsimp only [a14Loop, hexLineLoop, ContinuousMap.coe_mk, comp_apply]
  rw [addCircle_symm_one, Homeomorph.apply_symm_apply, center147B147,
    b147HomeomorphHexTorus_b147Vertex]
  change QuotientAddGroup.mk ((0 : hexPlane) + (-(0 : ℝ)) • diagDirHex) = _; simp
theorem a14Loop_neg_one : a14Loop (-1) = mid56B147 := by
  apply b147HomeomorphHexTorus.injective
  have hmid : b147HomeomorphHexTorus mid56B147 =
      QuotientAddGroup.mk ⟨![-1 / 2, -1 / 2, 1], by norm_num [mem_hexPlane_iff]⟩ := by
    apply hexTorusHomeomorphBeta147.injective; apply Subtype.ext
    rw [coe_hexTorusHomeomorphBeta147_mk, hexMap_midpoint_three]; exact h147_mid56
  dsimp only [a14Loop, hexLineLoop, ContinuousMap.coe_mk, comp_apply]
  rw [addCircle_symm_neg_one, Homeomorph.apply_symm_apply, hmid]
  change QuotientAddGroup.mk ((0 : hexPlane) + (-(1 / 2 : ℝ)) • diagDirHex) = _
  congr 1; ext i; fin_cases i <;> simp [diagDirHex, coe_hexPlane_smul] <;> norm_num
theorem h147_a14Loop (u : Circle) : h147 (a14Loop u) = alpha14 u := by
  obtain ⟨r, hu, h1⟩ := h147_hexLineLoop_apply 0 u
  apply Subtype.ext; rw [a14Loop, h1, hu, coe_alpha14, hexMap_eq_affineParam]
  congr 1; ext i; fin_cases i <;> simp [Circle.coe_exp, coe_hexPlane_smul, diagDirHex]
  congr 1; ring

/-- The green loop `a₁₄` maps onto `Set.range α₁₄ = {[1 : 1 : u] : ‖u‖ = 1}`
(`CP2paper.tex` lines 391, 572). -/
theorem h147_image_a14 :
    Set.range (Subtype.val ∘ h147 ∘ a14Loop) = Set.range (Subtype.val ∘ alpha14) := by
  ext p; simp only [mem_range, comp_apply]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, h147_a14Loop u ▸ hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, (h147_a14Loop u).symm ▸ hu⟩⟩

theorem range_alpha14_eq :
    Set.range (Subtype.val ∘ alpha14) =
      {p : ComplexProjectiveSpace 2 | ∃ u : ℂ, ‖u‖ = 1 ∧ p = affineParam 0 ![1, u]} := by
  ext p; simp only [mem_range, comp_apply, coe_alpha14, mem_ofPred_eq]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, Circle.norm_coe u, hu.symm⟩,
    fun ⟨u, hu, hp⟩ ↦ ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, hp.symm⟩⟩
/-- Basepoint `(-1/2, 1, -1/2) ∈ hexPlane` of the parallel loop `a₁₄'` (`[23]`). -/
@[expose] def basePrimeHex : hexPlane := ⟨![-1 / 2, 1, -1 / 2], by norm_num [mem_hexPlane_iff]⟩
/-- The parallel loop `a₁₄'` in `B₁₄₇` along `x₄ - x₁ = 3/2` (`x₁ - x₀ = 3/2`), passing through
the $T$-fixed edge midpoints `[23]` and `[89]` (`CP2paper.tex` lines 620–626, 660). -/
@[expose] def a14PrimeLoop : C(Circle, B147Set) := hexLineLoop basePrimeHex
theorem a14PrimeLoop_one : a14PrimeLoop 1 = mid23B147 := by
  apply b147HomeomorphHexTorus.injective
  have hmid : b147HomeomorphHexTorus mid23B147 = QuotientAddGroup.mk basePrimeHex := by
    apply hexTorusHomeomorphBeta147.injective; apply Subtype.ext
    rw [coe_hexTorusHomeomorphBeta147_mk]
    have hbp : hexMap basePrimeHex = affineParam 0 ![-1, 1] := hexMap_midpoint_two
    rw [hbp]; exact h147_mid23
  dsimp only [a14PrimeLoop, hexLineLoop, ContinuousMap.coe_mk, comp_apply]
  rw [addCircle_symm_one, Homeomorph.apply_symm_apply, hmid]
  change QuotientAddGroup.mk (basePrimeHex + (-(0 : ℝ)) • diagDirHex) = _; simp
theorem a14PrimeLoop_neg_one : a14PrimeLoop (-1) = mid89B147 := by
  apply b147HomeomorphHexTorus.injective
  have hmid : b147HomeomorphHexTorus mid89B147 =
      QuotientAddGroup.mk ⟨![1, -1 / 2, -1 / 2], by norm_num [mem_hexPlane_iff]⟩ := by
    apply hexTorusHomeomorphBeta147.injective; apply Subtype.ext
    rw [coe_hexTorusHomeomorphBeta147_mk, hexMap_midpoint_one]; exact h147_mid89
  dsimp only [a14PrimeLoop, hexLineLoop, ContinuousMap.coe_mk, comp_apply]
  rw [addCircle_symm_neg_one, Homeomorph.apply_symm_apply, hmid]
  change QuotientAddGroup.mk (basePrimeHex + (-(1 / 2 : ℝ)) • diagDirHex) = _
  rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff]
  have heq : basePrimeHex + (-(1 / 2 : ℝ)) • diagDirHex -
      ⟨![1, -1 / 2, -1 / 2], by norm_num [mem_hexPlane_iff]⟩ = -hexGen1 := by
    ext i; fin_cases i <;>
      simp [basePrimeHex, diagDirHex, hexGen1_def, coe_hexPlane_add, coe_hexPlane_sub,
        coe_hexPlane_smul] <;> norm_num
  rw [heq]; exact neg_mem hexGen1_mem_hexLattice
theorem h147_a14PrimeLoop_apply (u : Circle) :
    (h147 (a14PrimeLoop u) : ComplexProjectiveSpace 2) = affineParam 0 ![-1, (u : ℂ)] := by
  obtain ⟨r, hu, h1⟩ := h147_hexLineLoop_apply basePrimeHex u
  rw [a14PrimeLoop, h1, hu, hexMap_eq_affineParam]
  congr 1; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Circle.coe_exp, coe_hexPlane_add, coe_hexPlane_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, basePrimeHex, diagDirHex]
  · rw [show 2 * Real.pi * Complex.I * (((1 + -r * 1) - (-1 / 2 + -r * 1) : ℝ) : ℂ) / 3 =
        Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  · congr 1; push_cast; ring
/-- The parallel loop `a₁₄'` maps onto `∂Δ₁₄' = {[1 : -1 : u] : ‖u‖ = 1}`
(`CP2paper.tex` lines 624, 660). -/
theorem h147_image_a14Prime :
    Set.range (Subtype.val ∘ h147 ∘ a14PrimeLoop) =
      {p : ComplexProjectiveSpace 2 | ∃ u : ℂ, ‖u‖ = 1 ∧ p = affineParam 0 ![-1, u]} := by
  ext p; simp only [mem_range, comp_apply, h147_a14PrimeLoop_apply, mem_ofPred_eq]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, Circle.norm_coe u, hu.symm⟩,
    fun ⟨u, hu, hp⟩ ↦ ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, hp.symm⟩⟩
theorem a14Loop_def : a14Loop = hexLineLoop 0 := rfl
theorem a14PrimeLoop_def : a14PrimeLoop = hexLineLoop basePrimeHex := rfl
theorem h147_def : h147 = b147HomeomorphHexTorus.trans hexTorusHomeomorphBeta147 := rfl
theorem basePrimeHex_def :
    basePrimeHex = ⟨![-1 / 2, 1, -1 / 2], by norm_num [mem_hexPlane_iff]⟩ := rfl
theorem diagDirHex_def : diagDirHex = ⟨![1, 1, -2], by norm_num [mem_hexPlane_iff]⟩ := rfl
theorem torus7Facet_def (p : Fin 7 × Bool) :
    torus7Facet p = if p.2 then {p.1, p.1 + 2, p.1 + 3} else {p.1, p.1 + 1, p.1 + 3} := rfl
theorem hexPlaneToTorus7Finsupp_apply (x : hexPlane) :
    hexPlaneToTorus7Finsupp x =
      let f₁ := Int.fract (u1Hex x); let f₂ := Int.fract (u2Hex x)
      let i : Fin 7 := intToFin7 (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋)
      if f₂ ≤ f₁ then (1 - f₁) • Finsupp.single i 1 + (f₁ - f₂) • Finsupp.single (i + 1) 1 +
          f₂ • Finsupp.single (i + 3) 1
      else (1 - f₂) • Finsupp.single i 1 + (f₂ - f₁) • Finsupp.single (i + 2) 1 +
          f₁ • Finsupp.single (i + 3) 1 := rfl
theorem hexLineLoop_apply (base : hexPlane) (u : Circle) :
    hexLineLoop base u = b147HomeomorphHexTorus.symm
      (QuotientAddGroup.mk (base + (-(AddCircle.liftIco 1 (-1 / 7) id
        ((AddCircle.homeomorphCircle one_ne_zero).symm u))) • diagDirHex)) := by
  dsimp only [hexLineLoop, ContinuousMap.coe_mk, comp_apply]
  have hq : ((AddCircle.liftIco 1 (-1 / 7) id
      ((AddCircle.homeomorphCircle one_ne_zero).symm u) : ℝ) : AddCircle (1 : ℝ)) =
      (AddCircle.homeomorphCircle one_ne_zero).symm u :=
    (AddCircle.equivIco 1 (-1 / 7)).symm_apply_apply _
  nth_rw 1 [← hq]; rfl
end
end Papers.arxiv_2205_00595.FlatTorusIsometry
