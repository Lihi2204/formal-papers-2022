module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import Papers.arxiv_2204_01077.SphericalVoronoiConnected

import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Topology.Path.Arc
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Topology.ConnectedComponents

/-!
# Euler Formula and Closed-Form Spherical Voronoi Counts (`arXiv:2204.01077`)

Constructs the stereographic homeomorphism `stereoComplex` from the punctured unit 2-sphere onto
`ℂ`, proves Euler's formula `v_k + r_k = e_k + 2` for the spherical order-$k$ Voronoi complex
(`euler_sphericalVoronoi`), evaluates the order-1 base case `r_1 = n` and `N_0 = 2n - 4`, and
deduces the closed-form spherical Voronoi vertex count `N_j(A) = 2 (j + 1)(n - j - 2)`
(`sphericalVoronoiVertexCount_eq`).

## Main declarations

- `stereoComplex`
- `disjoint_openCell_sphericalVoronoiVertexSet`, `disjoint_openCell_sphericalVoronoiVertices`,
  `mem_openCell_of_notMem_biUnion_closedEdgeSet`,
  `natCard_connectedComponents_compl_of_sphere_cover`
- `euler_sphericalVoronoi`, `card_sphericalVoronoiRegions_one`,
  `sphericalVoronoiVertexCount_zero`, `sphericalVoronoiVertexCount_eq`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 412–425).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Stereographic Homeomorphism and Sphere-Complement Faces -/

section StereoAndFaces

open Function

/-- Linear-topological homeomorphism between `EuclideanSpace ℝ (Fin 2)` and `ℂ`. -/
private noncomputable def planeToComplexHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ where
  toFun x := Complex.equivRealProdCLM.symm (x 0, x 1)
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by
    ext i
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
    · rw [show i = 0 from Fin.ext hi]; simp [Complex.equivRealProdCLM_symm_apply]
    · rw [show i = 1 from Fin.ext hi]; simp [Complex.equivRealProdCLM_symm_apply]
  right_inv z := by
    simp [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0)
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1))
  continuous_invFun := (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i : Fin 2 ↦ by
      fin_cases i
      · simpa using Complex.continuous_re
      · simpa using Complex.continuous_im)

/-- Stereographic projection from `S² \ {p₀}` onto `ℂ`. -/
noncomputable def stereoComplex
    (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ↥({p₀}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ ℂ :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (Homeomorph.setCongr (stereographic'_source (v := p₀))).symm.trans
    ((stereographic' 2 p₀).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (v := p₀))).trans
        ((Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 2))).trans planeToComplexHomeo)))

theorem mem_sphere_of_mem_sphericalVoronoiVertices {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ sphericalVoronoiVertices k A) :
    p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphericalVoronoiVertices_iff] at hp
  rcases hp with ⟨_, h⟩ | h <;> exact (mem_sphericalVoronoiVertexSet_iff.1 h).1

theorem disjoint_openCell_sphericalVoronoiVertexSet {k j : ℕ}
    (hj_lt : j < k) (hk_lt : k < j + 3)
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hQ : Q ∈ A.powersetCard k) :
    Disjoint (sphericalVoronoiOpenCell A Q)
      (sphericalVoronoiVertexSet j A : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  rw [Set.disjoint_left]
  intro p hp_open hp_vert
  rw [Finset.mem_coe, mem_sphericalVoronoiVertexSet_iff] at hp_vert
  rcases Finset.mem_powersetCard.1 hQ with ⟨hQA, hQc⟩
  rcases hp_vert with ⟨_, T, hT, c, hcT, hcard, -⟩
  rw [mem_sphericalVoronoiOpenCell_iff] at hp_open
  by_cases hTQ : T ⊆ Q
  · obtain ⟨t₀, ht₀⟩ := Finset.card_pos.1
      (by rw [(Finset.mem_powersetCard.1 hT).2]; omega : 0 < T.card)
    let S₀ := A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c
    have hS₀Q : S₀ ⊆ Q := by
      intro b hb
      have hb' := Finset.mem_filter.1 hb
      by_contra hbQ
      have hlt := hp_open.2 t₀ (hTQ ht₀) b (Finset.mem_sdiff.2 ⟨hb'.1, hbQ⟩)
      linarith [hcT t₀ ht₀, hb'.2]
    have hdisj : Disjoint S₀ T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      linarith [(Finset.mem_filter.1 hx).2, hcT x hxT]
    have hle := Finset.card_le_card (Finset.union_subset hS₀Q hTQ)
    rw [Finset.card_union_of_disjoint hdisj, hcard, (Finset.mem_powersetCard.1 hT).2, hQc] at hle
    omega
  · obtain ⟨b₀, hb₀T, hb₀Q⟩ := Finset.not_subset.1 hTQ
    have hb₀A := (Finset.mem_powersetCard.1 hT).1 hb₀T
    have hQ_sub : Q ⊆ A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c := by
      intro q hq
      refine Finset.mem_filter.2 ⟨hQA hq, ?_⟩
      have hlt := hp_open.2 q hq b₀ (Finset.mem_sdiff.2 ⟨hb₀A, hb₀Q⟩)
      linarith [hcT b₀ hb₀T]
    have hle := Finset.card_le_card hQ_sub
    rw [hQc, hcard] at hle
    omega

theorem disjoint_openCell_sphericalVoronoiVertices {k : ℕ} (hk : 1 ≤ k)
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hQ : Q ∈ A.powersetCard k) :
    Disjoint (sphericalVoronoiOpenCell A Q)
      (sphericalVoronoiVertices k A : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [Set.disjoint_left]
  intro p hp_open hpV
  rw [Finset.mem_coe, mem_sphericalVoronoiVertices_iff] at hpV
  rcases hpV with ⟨hk2, hp1⟩ | hp2
  · exact Set.disjoint_left.1 (disjoint_openCell_sphericalVoronoiVertexSet
      (by omega) (by omega) hQ) hp_open hp1
  · exact Set.disjoint_left.1 (disjoint_openCell_sphericalVoronoiVertexSet
      (by omega) (by omega) hQ) hp_open hp2

theorem mem_openCell_of_notMem_biUnion_closedEdgeSet {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hgp : EuclideanSpace.InCrescentGeneralPosition
      (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hk1 : 1 ≤ k) (hkn : k ≤ A.card - 1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp_sp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hnot : p ∉ ⋃ e ∈ sphericalVoronoiEdgePairs k A, closedEdgeSet A e.1 e.2)
    (hA : 4 ≤ A.card) :
    ∃ Q ∈ sphericalVoronoiRegions k A, p ∈ sphericalVoronoiOpenCell A Q := by
  have hcov := sphere_eq_biUnion_sphericalVoronoiCell (A := A) (k := k) (by omega)
  have hp_mem : p ∈ ⋃ Q ∈ A.powersetCard k, sphericalVoronoiCell A Q := hcov ▸ hp_sp
  obtain ⟨Q, hQ_pow, hp_cell⟩ := Set.mem_iUnion₂.1 hp_mem
  rcases Finset.mem_powersetCard.1 hQ_pow with ⟨hQA, hQc⟩
  have hQ_ne : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hAQ_ne : (A \ Q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQA]; omega
  obtain ⟨p₀, hp₀⟩ := (nonempty_sphericalVoronoiOpenCell_iff hgp hQA hQ_ne hAQ_ne).2 ⟨p, hp_cell⟩
  have hQ_reg : Q ∈ sphericalVoronoiRegions k A :=
    mem_sphericalVoronoiRegions_iff.2 ⟨hQ_pow, ⟨p₀, hp₀⟩⟩
  by_cases hp_open : p ∈ sphericalVoronoiOpenCell A Q
  · exact ⟨Q, hQ_reg, hp_open⟩
  · have hp_fr : p ∈ sphericalVoronoiFrontier A Q :=
      mem_sphericalVoronoiFrontier_iff.2 ⟨hp_cell, hp_open⟩
    exact False.elim (hnot (frontier_subset_biUnion_closedEdgeSet hA hgp hk1 hkn hQ_reg hp_fr))

theorem natCard_connectedComponents_compl_of_sphere_cover
    {V ι : Type*} [Finite ι] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)}
    (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {Skel : Set (EuclideanSpace ℝ (Fin 3))}
    (hSkel_eq : SimpleGraph.planarDrawingSet G ν γ =
      stereoComplex p₀ '' {x : ↥({p₀}ᶜ : Set _) | x.1.1 ∈ Skel})
    (C : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hC_sp : ∀ i, C i ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hC_open : ∀ i, IsOpen ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) ⁻¹' C i))
    (hC_disj : Pairwise (Disjoint on C))
    (hC_skel : ∀ i, Disjoint (C i) Skel)
    (hC_cov : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, p ∉ Skel → ∃ i, p ∈ C i)
    (hC_conn : ∀ i, IsConnected (C i \ {p₀.1})) :
    Nat.card (ConnectedComponents ↥(SimpleGraph.planarDrawingSet G ν γ)ᶜ) = Nat.card ι := by
  classical
  let φ := stereoComplex p₀
  let U : ι → Set ↥(SimpleGraph.planarDrawingSet G ν γ)ᶜ :=
    fun i ↦ {z | (φ.symm z.1).1.1 ∈ C i}
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ by
    have hcont : Continuous (fun z : ↥(SimpleGraph.planarDrawingSet G ν γ)ᶜ ↦
        (φ.symm z.1).1) :=
      continuous_subtype_val.comp (φ.symm.continuous.comp continuous_subtype_val)
    exact (hC_open i).preimage hcont
  have hU_disj : Pairwise (Disjoint on U) := fun i j hij ↦ Set.disjoint_left.2 fun z hi hj ↦
    Set.disjoint_left.1 (hC_disj hij) hi hj
  have hU_cov : ⋃ i, U i = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    have hnot_skel : (φ.symm z.1).1.1 ∉ Skel := fun h ↦ by
      have hz_mem : z.1 ∈ φ '' {x : ↥({p₀}ᶜ : Set _) | x.1.1 ∈ Skel} :=
        ⟨φ.symm z.1, h, φ.apply_symm_apply z.1⟩
      rw [← hSkel_eq] at hz_mem
      exact z.2 hz_mem
    obtain ⟨i, hi⟩ := hC_cov (φ.symm z.1).1.1 (φ.symm z.1).1.2 hnot_skel
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hU_closed : ∀ i, IsClosed (U i) := fun i ↦ by
    rw [← isOpen_compl_iff]
    have hcompl : (U i)ᶜ = ⋃ j : {j : ι // j ≠ i}, U j.1 := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hzi
        have hmem : z ∈ ⋃ j, U j := hU_cov ▸ Set.mem_univ z
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hmem
        exact ⟨j, fun heq ↦ hzi (heq ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hzi
        exact Set.disjoint_left.1 (hU_disj hji) hj hzi
    rw [hcompl]
    exact isOpen_iUnion fun j ↦ hU_open j.1
  have hU_conn : ∀ i, IsConnected (U i) := fun i ↦ by
    let S : Set (EuclideanSpace ℝ (Fin 3)) := C i \ {p₀.1}
    let liftS : ↥S → ↥({p₀}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
      fun p ↦ ⟨⟨p.1, hC_sp i p.2.1⟩, fun h ↦ p.2.2 (congrArg Subtype.val h)⟩
    have hnot_mem : ∀ p : ↥S, φ (liftS p) ∉ SimpleGraph.planarDrawingSet G ν γ := by
      intro p hp
      rw [hSkel_eq] at hp
      obtain ⟨x, hx, hfx⟩ := hp
      have hxeq : x = liftS p := φ.injective hfx
      have hp_skel : p.1 ∈ Skel := by
        have h1 : x.1.1 = p.1 := congrArg (fun y ↦ y.1.1) hxeq
        exact h1 ▸ hx
      exact Set.disjoint_left.1 (hC_skel i) p.2.1 hp_skel
    let g : ↥S → ↥(SimpleGraph.planarDrawingSet G ν γ)ᶜ :=
      fun p ↦ ⟨φ (liftS p), hnot_mem p⟩
    have hg_cont : Continuous g := by
      refine Continuous.subtype_mk (φ.continuous.comp ?_) _
      exact Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
    have hrange_g : Set.range g = U i := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        change (φ.symm (φ (liftS p))).1.1 ∈ C i
        rw [φ.symm_apply_apply]
        exact p.2.1
      · intro hz
        let x := φ.symm z.1
        have hxS : x.1.1 ∈ S := ⟨hz, fun h ↦ x.2 (Subtype.ext h)⟩
        refine ⟨⟨x.1.1, hxS⟩, Subtype.ext ?_⟩
        change φ (liftS ⟨x.1.1, hxS⟩) = z.1
        have hx_eq : liftS ⟨x.1.1, hxS⟩ = x := Subtype.ext (Subtype.ext rfl)
        rw [hx_eq]
        exact φ.apply_symm_apply z.1
    have _ : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp (hC_conn i)
    rw [← hrange_g]
    exact isConnected_range hg_cont
  exact TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ hU_closed hU_disj hU_cov hU_conn

end StereoAndFaces

/-! ### Euler Formula and Closed-Form Vertex Enumeration -/

section EulerAndVertexCounts

private lemma sym2_out_cases {α : Type*} {u v : α} (hne : u ≠ v) :
    ((Quot.out s(u, v)).1 = u → (Quot.out s(u, v)).2 = v) ∧
      ((Quot.out s(u, v)).1 ≠ u → (Quot.out s(u, v)).1 = v ∧ (Quot.out s(u, v)).2 = u) := by
  have heq : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ ↦ h2, fun hnot ↦ False.elim (hnot h1)⟩
  · exact ⟨fun h1' ↦ False.elim (hne (h1'.symm.trans h1)), fun _ ↦ ⟨h1, h2⟩⟩

/-- **Euler's formula for the spherical order-$k$ Voronoi complex**:
`v_k + r_k = e_k + 2` for `4 ≤ A.card` in crescent general position and `1 ≤ k ≤ A.card - 1`. -/
theorem euler_sphericalVoronoi {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hk1 : 1 ≤ k) (hkn : k ≤ A.card - 1) :
    (sphericalVoronoiVertices k A).card + (sphericalVoronoiRegions k A).card =
      (sphericalVoronoiEdgePairs k A).card + 2 := by
  classical
  have hcov := sphere_eq_biUnion_sphericalVoronoiCell (A := A) (k := k) (by omega)
  have hp_mem : northernLift 0 ∈ ⋃ Q ∈ A.powersetCard k, sphericalVoronoiCell A Q :=
    hcov ▸ northernLift_mem_sphere 0
  obtain ⟨Q₀, hQ₀_pow, hp_cell⟩ := Set.mem_iUnion₂.1 hp_mem
  rcases Finset.mem_powersetCard.1 hQ₀_pow with ⟨hQ₀A, hQ₀c⟩
  have hQ₀_ne : Q₀.Nonempty := Finset.card_pos.1 (by omega)
  have hAQ₀_ne : (A \ Q₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQ₀A]; omega
  obtain ⟨pInf₀, hpInf_open, -⟩ :=
    exists_openCell_near_of_mem_cell hgp hQ₀A hQ₀_ne hAQ₀_ne hp_cell one_pos
  let pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨pInf₀, (mem_sphericalVoronoiOpenCell_iff.1 hpInf_open).1⟩
  have hpInf_notV : pInf.1 ∉ sphericalVoronoiVertices k A :=
    Set.disjoint_left.1 (disjoint_openCell_sphericalVoronoiVertices hk1 hQ₀_pow) hpInf_open
  have hpInf_notE : ∀ e ∈ sphericalVoronoiEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2 :=
    fun e he ↦ Set.disjoint_left.1 (disjoint_openCell_closedEdgeSet hk1 hQ₀_pow he) hpInf_open
  let G := sphericalVoronoiGraph k A
  let V := ↥(sphericalVoronoiVertices k A)
  let φ := stereoComplex pInf
  let liftV : V → ↥({pInf}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    fun u ↦ ⟨⟨u.1, mem_sphere_of_mem_sphericalVoronoiVertices u.2⟩,
      fun h ↦ hpInf_notV (congrArg Subtype.val h ▸ u.2)⟩
  let ν : V → ℂ := fun u ↦ φ (liftV u)
  have hν_inj : Function.Injective ν := fun u v huv ↦ by
    have h1 := φ.injective huv
    exact Subtype.ext (congrArg (fun x ↦ x.1.1) h1)
  have hout_adj : ∀ {e : Sym2 V}, e ∈ G.edgeSet → G.Adj (Quot.out e).1 (Quot.out e).2 := by
    intro e he
    have hmk : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    rw [← hmk, SimpleGraph.mem_edgeSet] at he
    exact he
  let canonSpec : ∀ (e : Sym2 V), e ∈ G.edgeSet →
      Σ S P : Finset (EuclideanSpace ℝ (Fin 2)),
        {γ : Path (Quot.out e).1.1 (Quot.out e).2.1 //
          (S, P) ∈ sphericalVoronoiEdgePairs k A ∧
          Function.Injective γ ∧
          Set.range γ = closedEdgeSet A S P ∧
          γ '' Set.Ioo (0 : unitInterval) 1 = openEdgeSet A S P} := fun e he ↦
    let h := exists_edgeArc_of_adj hA hgp (hout_adj he)
    ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
      ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))⟩⟩
  let canonSP : ∀ (e : Sym2 V), e ∈ G.edgeSet →
      Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun e he ↦ ((canonSpec e he).1, (canonSpec e he).2.1)
  let canonPath3 : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      Path (Quot.out e).1.1 (Quot.out e).2.1 := fun e he ↦ (canonSpec e he).2.2.1
  have hcanonMem : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      canonSP e he ∈ sphericalVoronoiEdgePairs k A := fun e he ↦ (canonSpec e he).2.2.2.1
  have hcanonInj : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      Function.Injective (canonPath3 e he) := fun e he ↦ (canonSpec e he).2.2.2.2.1
  have hcanonRange : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      Set.range (canonPath3 e he) = closedEdgeSet A (canonSP e he).1 (canonSP e he).2 :=
    fun e he ↦ (canonSpec e he).2.2.2.2.2.1
  have hcanonIoo : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      canonPath3 e he '' Set.Ioo (0 : unitInterval) 1 =
        openEdgeSet A (canonSP e he).1 (canonSP e he).2 :=
    fun e he ↦ (canonSpec e he).2.2.2.2.2.2
  let canonPath : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      Path (ν (Quot.out e).1) (ν (Quot.out e).2) := fun e he ↦
    { toFun := fun t ↦
        let p := canonPath3 e he t
        have hp_cl : p ∈ closedEdgeSet A (canonSP e he).1 (canonSP e he).2 :=
          (hcanonRange e he) ▸ Set.mem_range_self t
        φ ⟨⟨p, (mem_closedEdgeSet_iff.1 hp_cl).1⟩,
          fun h ↦ hpInf_notE (canonSP e he) (hcanonMem e he) (congrArg Subtype.val h ▸ hp_cl)⟩
      continuous_toFun := φ.continuous.comp
        (((canonPath3 e he).continuous.subtype_mk _).subtype_mk _)
      source' := congrArg φ (Subtype.ext (Subtype.ext (canonPath3 e he).source))
      target' := congrArg φ (Subtype.ext (Subtype.ext (canonPath3 e he).target)) }
  have hcp_inj : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      Function.Injective (canonPath e he) := fun e he t₁ t₂ ht ↦ by
    have h1 := φ.injective ht
    exact hcanonInj e he (congrArg (fun x ↦ x.1.1) h1)
  have hcp_range : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      Set.range (canonPath e he) =
        φ '' {x : ↥({pInf}ᶜ : Set _) |
          x.1.1 ∈ closedEdgeSet A (canonSP e he).1 (canonSP e he).2} :=
    fun e he ↦ by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        have hp_cl : canonPath3 e he t ∈
            closedEdgeSet A (canonSP e he).1 (canonSP e he).2 :=
          (hcanonRange e he) ▸ Set.mem_range_self t
        exact ⟨_, hp_cl, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hx_r : x.1.1 ∈ Set.range (canonPath3 e he) := (hcanonRange e he).symm ▸ hx
        obtain ⟨t, ht⟩ := hx_r
        refine ⟨t, congrArg φ (Subtype.ext (Subtype.ext ht))⟩
  have hcp_ioo : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      canonPath e he '' Set.Ioo (0 : unitInterval) 1 =
        φ '' {x : ↥({pInf}ᶜ : Set _) | x.1.1 ∈ openEdgeSet A (canonSP e he).1 (canonSP e he).2} :=
    fun e he ↦ by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, (hcanonIoo e he) ▸ ⟨t, ht, rfl⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hx_i : x.1.1 ∈ canonPath3 e he '' Set.Ioo (0 : unitInterval) 1 :=
          (hcanonIoo e he).symm ▸ hx
        obtain ⟨t, ht, htx⟩ := hx_i
        refine ⟨t, ht, congrArg φ (Subtype.ext (Subtype.ext htx))⟩
  let δ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v) := fun u v h ↦
    if h1 : (Quot.out s(u, v)).1 = u then
      (canonPath s(u, v) h).cast (congrArg ν h1.symm)
        (congrArg ν ((sym2_out_cases h.ne).1 h1).symm)
    else
      (canonPath s(u, v) h).symm.cast (congrArg ν ((sym2_out_cases h.ne).2 h1).2.symm)
        (congrArg ν ((sym2_out_cases h.ne).2 h1).1.symm)
  have hδ_inj : ∀ ⦃u v : V⦄ (h : G.Adj u v), Function.Injective (δ h) := fun u v h ↦ by
    dsimp only [δ]
    split_ifs
    · exact hcp_inj s(u, v) h
    · exact (Path.injective_symm_iff _).2 (hcp_inj s(u, v) h)
  have hδ_range : ∀ ⦃u v : V⦄ (h : G.Adj u v),
      Set.range (δ h) =
        φ '' {x : ↥({pInf}ᶜ : Set _) |
          x.1.1 ∈ closedEdgeSet A (canonSP s(u, v) h).1 (canonSP s(u, v) h).2} := by
    intro u v h
    dsimp only [δ]
    split_ifs
    · exact hcp_range s(u, v) h
    · change Set.range (canonPath s(u, v) h).symm = _
      rw [Path.symm_range]
      exact hcp_range s(u, v) h
  have hδ_ioo : ∀ ⦃u v : V⦄ (h : G.Adj u v),
      δ h '' Set.Ioo (0 : unitInterval) 1 =
        φ '' {x : ↥({pInf}ᶜ : Set _) |
          x.1.1 ∈ openEdgeSet A (canonSP s(u, v) h).1 (canonSP s(u, v) h).2} := by
    intro u v h
    rw [← Path.range_sdiff_endpoints_eq_image_Ioo (hδ_inj h), hδ_range h]
    have hcp_sdiff : canonPath s(u, v) h '' Set.Ioo (0 : unitInterval) 1 =
        Set.range (canonPath s(u, v) h) \ {ν (Quot.out s(u, v)).1, ν (Quot.out s(u, v)).2} :=
      (Path.range_sdiff_endpoints_eq_image_Ioo (hcp_inj s(u, v) h)).symm
    have hpair_eq : ({ν u, ν v} : Set ℂ) =
        {ν (Quot.out s(u, v)).1, ν (Quot.out s(u, v)).2} := by
      by_cases h1 : (Quot.out s(u, v)).1 = u
      · rw [h1, (sym2_out_cases h.ne).1 h1]
      · rw [((sym2_out_cases h.ne).2 h1).1, ((sym2_out_cases h.ne).2 h1).2, Set.pair_comm]
    rw [hpair_eq, ← hcp_range s(u, v) h, ← hcp_sdiff, hcp_ioo s(u, v) h]
  have hcanonSP_inj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → canonSP s(u₁, v₁) h₁ ≠ canonSP s(u₂, v₂) h₂ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne heq
    have hu₂_cl : (Quot.out s(u₂, v₂)).1.1 ∈
        closedEdgeSet A (canonSP s(u₁, v₁) h₁).1 (canonSP s(u₁, v₁) h₁).2 := by
      rw [heq, ← hcanonRange s(u₂, v₂) h₂]
      exact (canonPath3 s(u₂, v₂) h₂).source_mem_range
    have hv₂_cl : (Quot.out s(u₂, v₂)).2.1 ∈
        closedEdgeSet A (canonSP s(u₁, v₁) h₁).1 (canonSP s(u₁, v₁) h₁).2 := by
      rw [heq, ← hcanonRange s(u₂, v₂) h₂]
      exact (canonPath3 s(u₂, v₂) h₂).target_mem_range
    have h1_end := endpoints_mem_of_closedEdgeSet (hcanonMem s(u₁, v₁) h₁)
      (hcanonInj s(u₁, v₁) h₁) (hcanonRange s(u₁, v₁) h₁) (hcanonIoo s(u₁, v₁) h₁) hu₂_cl
    have h2_end := endpoints_mem_of_closedEdgeSet (hcanonMem s(u₁, v₁) h₁)
      (hcanonInj s(u₁, v₁) h₁) (hcanonRange s(u₁, v₁) h₁) (hcanonIoo s(u₁, v₁) h₁) hv₂_cl
    have h2_ne : (Quot.out s(u₂, v₂)).1.1 ≠ (Quot.out s(u₂, v₂)).2.1 :=
      Subtype.val_injective.ne (hout_adj h₂).ne
    have hsym_eq : s((Quot.out s(u₂, v₂)).1, (Quot.out s(u₂, v₂)).2) =
        s((Quot.out s(u₁, v₁)).1, (Quot.out s(u₁, v₁)).2) := by
      rw [Sym2.eq_iff]
      rcases h1_end with h1a | h1b <;> rcases h2_end with h2a | h2b
      · exact False.elim (h2_ne (h1a.trans h2a.symm))
      · exact Or.inl ⟨Subtype.ext h1a, Subtype.ext h2b⟩
      · exact Or.inr ⟨Subtype.ext h1b, Subtype.ext h2a⟩
      · exact False.elim (h2_ne (h1b.trans h2b.symm))
    have hq₂ : s((Quot.out s(u₂, v₂)).1, (Quot.out s(u₂, v₂)).2) = s(u₂, v₂) :=
      Quot.out_eq s(u₂, v₂)
    have hq₁ : s((Quot.out s(u₁, v₁)).1, (Quot.out s(u₁, v₁)).2) = s(u₁, v₁) :=
      Quot.out_eq s(u₁, v₁)
    rw [hq₂, hq₁] at hsym_eq
    exact hne hsym_eq.symm
  have hD : G.IsPlanarDrawing ν δ := by
    rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨hν_inj, hδ_inj, ?_, ?_, ?_⟩
    · intro u v h
      rw [hδ_range h.symm, hδ_range h]
      simp only [Sym2.eq_swap]
    · intro u v h w hw
      rw [hδ_ioo h] at hw
      rcases hw with ⟨x, hx, hfx⟩
      have hxeq := φ.injective hfx
      have hw_open : w.1 ∈ openEdgeSet A (canonSP s(u, v) h).1 (canonSP s(u, v) h).2 := by
        have h1 : x.1.1 = w.1 := congrArg (fun y ↦ y.1.1) hxeq
        exact h1 ▸ hx
      exact Set.disjoint_left.1
        (disjoint_sphericalVoronoiVertices_openEdgeSet (hcanonMem s(u, v) h)) w.2 hw_open
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
      rw [hδ_ioo h₁, hδ_ioo h₂, Set.disjoint_left]
      rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hfx⟩
      have hx_eq : x₁ = x₂ := φ.injective hfx.symm
      have hsp_ne := hcanonSP_inj h₁ h₂ hne
      have hdisj := disjoint_openEdgeSet (hcanonMem s(u₁, v₁) h₁) (hcanonMem s(u₂, v₂) h₂) hsp_ne
      exact Set.disjoint_left.1 hdisj hx₁ (hx_eq ▸ hx₂)
  let Skel : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ e ∈ sphericalVoronoiEdgePairs k A, closedEdgeSet A e.1 e.2
  have hSkel_eq : SimpleGraph.planarDrawingSet G ν δ =
      φ '' {x : ↥({pInf}ᶜ : Set _) | x.1.1 ∈ Skel} := by
    ext z
    rw [SimpleGraph.mem_planarDrawingSet_iff]
    constructor
    · rintro (⟨u, rfl⟩ | ⟨u, v, h, hz⟩)
      · have hdeg := sphericalVoronoiGraph_degree_eq_three hA hgp u
        rw [← G.card_neighborFinset_eq_degree] at hdeg
        obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (G.neighborFinset u).card)
        have huv : G.Adj u v := (G.mem_neighborFinset u v).1 hv
        have hz_range : ν u ∈ Set.range (δ huv) := (δ huv).source_mem_range
        rw [hδ_range huv] at hz_range
        rcases hz_range with ⟨x, hx, hfx⟩
        exact ⟨x, Set.mem_biUnion (hcanonMem s(u, v) huv) hx, hfx⟩
      · rw [hδ_range h] at hz
        rcases hz with ⟨x, hx, rfl⟩
        exact ⟨x, Set.mem_biUnion (hcanonMem s(u, v) h) hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨e, he, hx_cl⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨v₁, v₂, γ_sp, hv₁₂, hv₁, hv₂, _, hrange, _, -⟩ :=
        exists_edgeArc_param hA hgp he
      let u₁ : V := ⟨v₁, hv₁⟩
      let u₂ : V := ⟨v₂, hv₂⟩
      have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hv₁₂ (congrArg Subtype.val h)
      have hv₁_cl : v₁ ∈ closedEdgeSet A e.1 e.2 := hrange ▸ γ_sp.source_mem_range
      have hv₂_cl : v₂ ∈ closedEdgeSet A e.1 e.2 := hrange ▸ γ_sp.target_mem_range
      have hadj : G.Adj u₁ u₂ :=
        sphericalVoronoiGraph_adj_iff.2 ⟨hu₁₂, e.1, e.2, he, hv₁_cl, hv₂_cl⟩
      have hsp_eq : canonSP s(u₁, u₂) hadj = e := by
        have hq₁_cl : (Quot.out s(u₁, u₂)).1.1 ∈
            closedEdgeSet A (canonSP s(u₁, u₂) hadj).1 (canonSP s(u₁, u₂) hadj).2 := by
          rw [← hcanonRange s(u₁, u₂) hadj]
          exact (canonPath3 s(u₁, u₂) hadj).source_mem_range
        have hq₂_cl : (Quot.out s(u₁, u₂)).2.1 ∈
            closedEdgeSet A (canonSP s(u₁, u₂) hadj).1 (canonSP s(u₁, u₂) hadj).2 := by
          rw [← hcanonRange s(u₁, u₂) hadj]
          exact (canonPath3 s(u₁, u₂) hadj).target_mem_range
        have hq₁_e : (Quot.out s(u₁, u₂)).1.1 ∈ closedEdgeSet A e.1 e.2 := by
          by_cases h1 : (Quot.out s(u₁, u₂)).1 = u₁
          · rw [h1]; exact hv₁_cl
          · rw [((sym2_out_cases hu₁₂).2 h1).1]; exact hv₂_cl
        have hq₂_e : (Quot.out s(u₁, u₂)).2.1 ∈ closedEdgeSet A e.1 e.2 := by
          by_cases h1 : (Quot.out s(u₁, u₂)).1 = u₁
          · rw [(sym2_out_cases hu₁₂).1 h1]; exact hv₂_cl
          · rw [((sym2_out_cases hu₁₂).2 h1).2]; exact hv₁_cl
        exact eq_of_two_mem_closedEdgeSet hA hgp (hcanonMem s(u₁, u₂) hadj) he
          hq₁_cl hq₂_cl hq₁_e hq₂_e (Subtype.val_injective.ne (hout_adj hadj).ne)
      refine Or.inr ⟨u₁, u₂, hadj, ?_⟩
      rw [hδ_range hadj, hsp_eq]
      exact ⟨x, hx_cl, rfl⟩
  have hF_card : Nat.card (ConnectedComponents ↥(SimpleGraph.planarDrawingSet G ν δ)ᶜ) =
      (sphericalVoronoiRegions k A).card := by
    have hnat := natCard_connectedComponents_compl_of_sphere_cover pInf hSkel_eq
      (fun Q : ↥(sphericalVoronoiRegions k A) ↦ sphericalVoronoiOpenCell A Q.1)
      (fun Q p hp ↦ (mem_sphericalVoronoiOpenCell_iff.1 hp).1)
      (fun Q ↦ isOpen_preimage_sphericalVoronoiOpenCell A Q.1)
      (fun Q₁ Q₂ hne ↦ disjoint_sphericalVoronoiOpenCell
        (mem_sphericalVoronoiRegions_iff.1 Q₁.2).1
        (mem_sphericalVoronoiRegions_iff.1 Q₂.2).1 (Subtype.val_injective.ne hne))
      (fun Q ↦ Set.disjoint_iUnion₂_right.2 fun e he ↦ disjoint_openCell_closedEdgeSet hk1
        (mem_sphericalVoronoiRegions_iff.1 Q.2).1 he)
      (fun p hp_sp hp_not ↦ by
        obtain ⟨Q, hQ, hpQ⟩ := mem_openCell_of_notMem_biUnion_closedEdgeSet hgp hk1 hkn hp_sp
          hp_not hA
        exact ⟨⟨Q, hQ⟩, hpQ⟩)
      (fun Q ↦ by
        rcases mem_sphericalVoronoiRegions_iff.1 Q.2 with ⟨hQ_pow, ⟨p_op, hp_op⟩⟩
        rcases Finset.mem_powersetCard.1 hQ_pow with ⟨hQA, hQc⟩
        have hQ_ne : Q.1.Nonempty := Finset.card_pos.1 (by omega)
        have hAQ_ne : (A \ Q.1).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQA]; omega
        exact isConnected_sphericalVoronoiOpenCell_sdiff_singleton hA hgp hQA hQ_ne hAQ_ne
          ⟨p_op, sphericalVoronoiOpenCell_subset_cell A Q.1 hp_op⟩ pInf.1)
    rw [Nat.card_eq_fintype_card (α := ↥(sphericalVoronoiRegions k A)), Fintype.card_coe] at hnat
    exact hnat
  have heul := hD.euler_formula
  have hconn := sphericalVoronoiGraph_connected hA hgp hk1 hkn
  have hc_one : Nat.card G.ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.2 hconn
  have he_card : G.edgeSet.ncard = (sphericalVoronoiEdgePairs k A).card :=
    ncard_edgeSet_sphericalVoronoiGraph hA hgp
  have hv_card : Nat.card V = (sphericalVoronoiVertices k A).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hv_card, hF_card, he_card, hc_one] at heul
  exact heul

/-- In order `k = 1`, every site `a ∈ A` realizes a nonempty open spherical Voronoi cell at
`northernLift a`, so `r_1 = |A|`. -/
theorem card_sphericalVoronoiRegions_one (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    (sphericalVoronoiRegions 1 A).card = A.card := by
  classical
  symm
  refine Finset.card_bij (fun a _ ↦ ({a} : Finset (EuclideanSpace ℝ (Fin 2))))
    (fun a ha ↦ mem_sphericalVoronoiRegions_iff.2
      ⟨Finset.mem_powersetCard.2 ⟨Finset.singleton_subset_iff.2 ha, Finset.card_singleton a⟩,
       northernLift a, mem_sphericalVoronoiOpenCell_iff.2
        ⟨northernLift_mem_sphere a, fun q hq b hb ↦ by
          rw [Finset.mem_singleton.1 hq]
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
          rw [inner_northernLift_siteLiftVec_lt_iff, dist_self]
          exact dist_pos.2 (Ne.symm hb.2)⟩⟩)
    (fun a₁ _ a₂ _ h ↦ Finset.singleton_injective h)
    (fun Q hQ ↦ ?_)
  rcases Finset.mem_powersetCard.1 (mem_sphericalVoronoiRegions_iff.1 hQ).1 with ⟨hQA, hQc⟩
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hQc
  exact ⟨a, hQA (ha_eq ▸ Finset.mem_singleton_self a), ha_eq.symm⟩

/-- Base case `N_0(A) = 2 * |A| - 4` for `4 ≤ |A|` in general position. -/
theorem sphericalVoronoiVertexCount_zero
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    sphericalVoronoiVertexCount 0 A = 2 * A.card - 4 := by
  have heul := euler_sphericalVoronoi (k := 1) hA hgp le_rfl (by omega)
  have htriv := two_mul_edges_eq_three_mul_vertices (k := 1) hA hgp
  have hr1 := card_sphericalVoronoiRegions_one A
  have hold1 : sphericalVoronoiOldVertices 1 A = ∅ := by
    rw [sphericalVoronoiOldVertices_def]; simp
  have hv1 : (sphericalVoronoiVertices 1 A).card = sphericalVoronoiVertexCount 0 A := by
    rw [card_sphericalVoronoiVertices, hold1, Finset.card_empty, zero_add,
      sphericalVoronoiNewVertices_def, sphericalVoronoiVertexCount_def]
  omega

/-- Closed-form spherical Voronoi vertex count: `N_j(A) = 2 * (j + 1) * (|A| - j - 2)` for all
`j + 3 ≤ |A|` in crescent general position. -/
theorem sphericalVoronoiVertexCount_eq {j : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hj : j + 3 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    sphericalVoronoiVertexCount j A = 2 * (j + 1) * (A.card - j - 2) :=
  sphericalVoronoiVertexCount_eq_of_zero
    (fun _ hB hBgp ↦ sphericalVoronoiVertexCount_zero hB hBgp) j A hj hgp

end EulerAndVertexCounts

end Papers.arxiv_2204_01077

end
