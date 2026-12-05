module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Combinatorial
   Polyhedron Can Unfold with Overlap", arXiv:2212.14721 (v1), https://arxiv.org/abs/2212.14721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexDrawingGraph
public import Papers.arxiv_2212_14721.ZCutTree

/-!
# Section 4: Disjoint Faces, Single-Vertex Sharing, and the Tetrahedron Classification

Formalizes Section 4 (*No Pair of Disjoint Faces*, `arXiv:2212.14721v1`, lines 403–474) on
combinatorial polyhedral maps `M : SimpleGraph.PolyhedralMap D` under standard Lean axioms:

1. **Face Incidence Relations** (`FacesDisjoint`, `FacesShareSingleVert`, `FacesShareEdge`):
   characterizes when two faces are vertex-disjoint, share a single vertex, or share an edge, and
   proves that two distinct faces share two or more vertices if and only if they share an edge
   (`facesShareEdge_iff_exists_two_common_verts`, lines 434–436).
2. **Choice of Base Face $B$ and $\texttt{Z}$-Start Dart $d_0$**
   (`exists_zDart_disjoint_from_base_of_facesDisjoint`,
   `exists_zDart_disjoint_from_base_of_facesShareSingleVert`,
   `exists_zDart_disjoint_from_base_of_not_facesShareEdge`):
   whenever a polyhedral map has two disjoint faces (Case 1) or two faces sharing a single vertex
   $a_3$ (Case 2, Figure 9), there exist a base face $B$ and a corner dart $d_0$ on the second face
   $F$ such that the start vertices $a_1 = \mathrm{zVert1}(M, d_0)$ and
   $a_2 = \mathrm{zVert2}(M, d_0)$ of the $\texttt{Z}$-path are not incident to $B$ (and in Case 2
   $a_3 = \mathrm{zVert3}(M, d_0)$ is the unique shared vertex).
3. **Tetrahedron Classification When Every Pair of Faces Shares an Edge**
   (`card_eq_twelve_of_forall_facesShareEdge`, `isTetrahedron_of_forall_facesShareEdge`):
   proves that if every pair of distinct faces of `M` shares an edge (Case 3, lines 433–448 and
   Figure 10), then every face of `M` is a triangle (`M.faceSize y = 3`), every vertex has degree
   $3$ (`M.degree x = 3`), `M` has $4$ vertices, $4$ faces, and $12$ darts, and `M.graph` is
   isomorphic to `completeGraph (Fin 4)` and `SimpleGraph.tetrahedronMap.graph`.
4. **Section 4 Exhaustive Combinatorial Inventory** (`face_sharing_trichotomy`,
   `exists_zDart_disjoint_from_base_or_isTetrahedron`):
   every combinatorial polyhedral map `M` satisfies at least one of the three Section 4 regimes:
   (i) a pair of vertex-disjoint faces, (ii) no disjoint faces but a pair of faces sharing a single
   vertex, or (iii) every pair of distinct faces shares an edge and `M` is a tetrahedron.

## Main declarations

* `Papers.arxiv_2212_14721.FacesDisjoint`,
  `Papers.arxiv_2212_14721.FacesShareSingleVert`,
  `Papers.arxiv_2212_14721.FacesShareEdge`,
  `Papers.arxiv_2212_14721.facesShareEdge_iff_exists_two_common_verts`
* `Papers.arxiv_2212_14721.exists_zDart_disjoint_from_base_of_facesDisjoint`,
  `Papers.arxiv_2212_14721.exists_zDart_disjoint_from_base_of_facesShareSingleVert`,
  `Papers.arxiv_2212_14721.exists_zDart_disjoint_from_base_of_not_facesShareEdge`
* `Papers.arxiv_2212_14721.faceSize_eq_three_of_forall_facesShareEdge`,
  `Papers.arxiv_2212_14721.card_eq_twelve_of_forall_facesShareEdge`,
  `Papers.arxiv_2212_14721.isTetrahedron_of_forall_facesShareEdge`
* `Papers.arxiv_2212_14721.face_sharing_trichotomy`,
  `Papers.arxiv_2212_14721.exists_zDart_disjoint_from_base_or_isTetrahedron`

## Source correspondence

Corresponds to `AlwaysOverlap.tex`, Section 4 (lines 403–460,
Figures 9–10).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14721

open SimpleGraph Equiv Equiv.Perm TauCeti

section FaceSharingTetrahedron

variable {D : Type} [Fintype D] (M : PolyhedralMap D)

/-! ### 1. Face Incidence Predicates (`Section 4`, lines 405–436) -/

/-- Two faces `y₁, y₂ : M.Face` are **vertex-disjoint** if they share no common incident vertex
(`Section 3` Condition 4, line 312; `Section 4`, line 407). -/
def FacesDisjoint (y₁ y₂ : M.Face) : Prop :=
  ∀ x : M.Vert, ¬ (M.Incident x y₁ ∧ M.Incident x y₂)

/-- Definitional expansion of `FacesDisjoint`. -/
theorem facesDisjoint_def (y₁ y₂ : M.Face) :
    FacesDisjoint M y₁ y₂ = ∀ x : M.Vert, ¬ (M.Incident x y₁ ∧ M.Incident x y₂) := rfl

@[simp, grind =]
theorem facesDisjoint_iff {y₁ y₂ : M.Face} :
    FacesDisjoint M y₁ y₂ ↔ ∀ x : M.Vert, ¬ (M.Incident x y₁ ∧ M.Incident x y₂) := Iff.rfl

/-- Two vertex-disjoint faces of `M` are necessarily distinct. -/
theorem FacesDisjoint.ne {y₁ y₂ : M.Face} (h : FacesDisjoint M y₁ y₂) : y₁ ≠ y₂ := by
  rintro rfl
  obtain ⟨d, hd⟩ := Quotient.exists_rep y₁
  exact h (M.vertOf d) ⟨⟨d, rfl, hd⟩, ⟨d, rfl, hd⟩⟩

/-- Two distinct faces `y₁ ≠ y₂` of `M` **share a single vertex** if there is a unique vertex
`x : M.Vert` incident to both `y₁` and `y₂` (`Section 4`, lines 412–421). -/
def FacesShareSingleVert (y₁ y₂ : M.Face) : Prop :=
  y₁ ≠ y₂ ∧ ∃! x : M.Vert, M.Incident x y₁ ∧ M.Incident x y₂

/-- Definitional expansion of `FacesShareSingleVert`. -/
theorem facesShareSingleVert_def (y₁ y₂ : M.Face) :
    FacesShareSingleVert M y₁ y₂ =
      (y₁ ≠ y₂ ∧ ∃! x : M.Vert, M.Incident x y₁ ∧ M.Incident x y₂) := rfl

@[simp, grind =]
theorem facesShareSingleVert_iff {y₁ y₂ : M.Face} :
    FacesShareSingleVert M y₁ y₂ ↔
      y₁ ≠ y₂ ∧ ∃! x : M.Vert, M.Incident x y₁ ∧ M.Incident x y₂ := Iff.rfl

/-- Two distinct faces `y₁ ≠ y₂` of `M` **share an edge** if there is a dart `d : D` with
`M.faceOf d = y₁` and `M.faceOf (M.inv d) = y₂` (`Section 4`, lines 435–436). -/
def FacesShareEdge (y₁ y₂ : M.Face) : Prop :=
  y₁ ≠ y₂ ∧ ∃ d : D, M.faceOf d = y₁ ∧ M.faceOf (M.inv d) = y₂

/-- Definitional expansion of `FacesShareEdge`. -/
theorem facesShareEdge_def (y₁ y₂ : M.Face) :
    FacesShareEdge M y₁ y₂ =
      (y₁ ≠ y₂ ∧ ∃ d : D, M.faceOf d = y₁ ∧ M.faceOf (M.inv d) = y₂) := rfl

@[simp, grind =]
theorem facesShareEdge_iff {y₁ y₂ : M.Face} :
    FacesShareEdge M y₁ y₂ ↔
      y₁ ≠ y₂ ∧ ∃ d : D, M.faceOf d = y₁ ∧ M.faceOf (M.inv d) = y₂ := Iff.rfl

/-- Two distinct faces `y₁ ≠ y₂` of `M` share two or more distinct vertices if and only if they
share an edge (`Section 4`, lines 434–436). -/
theorem facesShareEdge_iff_exists_two_common_verts {y₁ y₂ : M.Face} (hne : y₁ ≠ y₂) :
    FacesShareEdge M y₁ y₂ ↔
      ∃ x₁ x₂ : M.Vert, x₁ ≠ x₂ ∧
        M.Incident x₁ y₁ ∧ M.Incident x₁ y₂ ∧ M.Incident x₂ y₁ ∧ M.Incident x₂ y₂ := by
  constructor
  · rintro ⟨_, d, hd1, hd2⟩
    refine ⟨M.vertOf d, M.vertOf (M.inv d), (M.vertOf_inv_ne d).symm,
      hd1 ▸ M.incident_vertOf_faceOf d, hd2 ▸ M.incident_vertOf_faceOf_inv d,
      hd1 ▸ M.incident_vertOf_inv_faceOf d, hd2 ▸ M.incident_vertOf_faceOf (M.inv d)⟩
  · rintro ⟨x₁, x₂, hx12, h11, h12, h21, h22⟩
    obtain ⟨d, _, _, hdf⟩ := M.exists_shared_edge_of_two_common_verts hne hx12 h11 h12 h21 h22
    rcases hdf with ⟨hf1, hf2⟩ | ⟨hf2, hf1⟩
    · exact ⟨hne, d, hf1, hf2⟩
    · exact ⟨hne, M.inv d, hf1, by rwa [M.inv_inv]⟩

/-- Any two distinct faces `y₁ ≠ y₂` of `M` are either vertex-disjoint, share a single vertex, or
share an edge. -/
theorem facesDisjoint_or_shareSingleVert_or_shareEdge {y₁ y₂ : M.Face} (hne : y₁ ≠ y₂) :
    FacesDisjoint M y₁ y₂ ∨ FacesShareSingleVert M y₁ y₂ ∨ FacesShareEdge M y₁ y₂ := by
  by_cases hdisj : FacesDisjoint M y₁ y₂
  · exact Or.inl hdisj
  · right
    rw [facesDisjoint_iff] at hdisj
    push Not at hdisj
    rcases hdisj with ⟨x₁, hx11, hx12⟩
    by_cases htwo : ∃ x₂ : M.Vert, x₁ ≠ x₂ ∧ M.Incident x₂ y₁ ∧ M.Incident x₂ y₂
    · rcases htwo with ⟨x₂, hx12_ne, hx21, hx22⟩
      exact Or.inr ((facesShareEdge_iff_exists_two_common_verts M hne).mpr
        ⟨x₁, x₂, hx12_ne, hx11, hx12, hx21, hx22⟩)
    · push Not at htwo
      refine Or.inl ⟨hne, x₁, ⟨hx11, hx12⟩, fun x₂ ⟨hx21, hx22⟩ ↦ ?_⟩
      by_contra hne_x
      exact htwo x₂ (Ne.symm hne_x) hx21 hx22

/-! ### 2. Selecting Base Face $B$ and $\texttt{Z}$-Start Dart $d_0$ (Cases 1 & 2) -/

/-- **Case 1 (Disjoint Faces)**: if faces `B` and `F` are vertex-disjoint, then for every dart `d₀`
of `F`, the first three $\texttt{Z}$-path vertices $a_1, a_2, a_3$ are all non-incident to `B`. -/
theorem exists_zDart_disjoint_from_base_of_facesDisjoint {B F : M.Face}
    (hBF : FacesDisjoint M B F) :
    ∃ d₀ : D, M.faceOf d₀ = F ∧ M.faceOf d₀ ≠ B ∧
      ¬ M.Incident (zVert1 M d₀) B ∧
      ¬ M.Incident (zVert2 M d₀) B ∧
      ¬ M.Incident (zVert3 M d₀) B := by
  obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep F
  have hd₀_face : M.faceOf d₀ = F := hd₀
  refine ⟨d₀, hd₀_face, hd₀_face.symm ▸ hBF.ne.symm,
    fun h ↦ hBF (zVert1 M d₀) ⟨h, hd₀_face ▸ incident_zVert1_faceOf M d₀⟩,
    fun h ↦ hBF (zVert2 M d₀) ⟨h, hd₀_face ▸ incident_zVert2_faceOf M d₀⟩,
    fun h ↦ hBF (zVert3 M d₀) ⟨h, hd₀_face ▸ incident_zVert3_faceOf M d₀⟩⟩

/-- **Case 2 (Single Shared Vertex, Figure 9)**: if faces `B` and `F` share a single vertex `v₀`,
there exists a corner dart `d₀` on `F` whose third $\texttt{Z}$-path vertex is the shared vertex
(`zVert3 M d₀ = v₀`), while the first two $\texttt{Z}$-path vertices $a_1 = \mathrm{zVert1}(M, d_0)$
and $a_2 = \mathrm{zVert2}(M, d_0)$ are not incident to `B`. -/
theorem exists_zDart_disjoint_from_base_of_facesShareSingleVert {B F : M.Face}
    (hBF : FacesShareSingleVert M B F) :
    ∃ d₀ : D, M.faceOf d₀ = F ∧ M.faceOf d₀ ≠ B ∧
      ¬ M.Incident (zVert1 M d₀) B ∧
      ¬ M.Incident (zVert2 M d₀) B ∧
      M.Incident (zVert3 M d₀) B := by
  rcases hBF with ⟨hne, v₀, ⟨hv₀B, hv₀F⟩, huniq⟩
  obtain ⟨e, he_vert, he_face⟩ := hv₀F
  let d₀ : D := M.faceRot (M.faceRot e)
  have hd₀_face : M.faceOf d₀ = F := by
    dsimp only [d₀]; rw [M.faceOf_faceRot, M.faceOf_faceRot, he_face]
  have hz3_eq : zVert3 M d₀ = v₀ := by
    have hcorner : zCornerDart M d₀ = M.faceRot e := by
      apply M.faceRot.injective
      rw [faceRot_zCornerDart]
    rw [zVert3_def, hcorner]
    change M.vertOf (M.inv (M.inv (M.rot e))) = v₀
    rw [M.inv_inv, M.vertOf_rot, he_vert]
  have ha₁_not_B : ¬ M.Incident (zVert1 M d₀) B := fun hB ↦
    zVert1_ne_zVert3 M d₀
      ((huniq (zVert1 M d₀) ⟨hB, hd₀_face ▸ incident_zVert1_faceOf M d₀⟩).trans hz3_eq.symm)
  have ha₂_not_B : ¬ M.Incident (zVert2 M d₀) B := fun hB ↦
    zVert2_ne_zVert3 M d₀
      ((huniq (zVert2 M d₀) ⟨hB, hd₀_face ▸ incident_zVert2_faceOf M d₀⟩).trans hz3_eq.symm)
  exact ⟨d₀, hd₀_face, hd₀_face.symm ▸ hne.symm, ha₁_not_B, ha₂_not_B, hz3_eq.symm ▸ hv₀B⟩

/-- Whenever two distinct faces `B ≠ F` do not share an edge (`¬ FacesShareEdge M B F`), there
exists a corner dart `d₀` on `F` such that neither `zVert1 M d₀` nor `zVert2 M d₀` is incident to
`B`. -/
theorem exists_zDart_disjoint_from_base_of_not_facesShareEdge {B F : M.Face}
    (hne : B ≠ F) (hnot : ¬ FacesShareEdge M B F) :
    ∃ d₀ : D, M.faceOf d₀ = F ∧ M.faceOf d₀ ≠ B ∧
      ¬ M.Incident (zVert1 M d₀) B ∧
      ¬ M.Incident (zVert2 M d₀) B := by
  rcases facesDisjoint_or_shareSingleVert_or_shareEdge M hne with hdisj | hsingle | hedge
  · obtain ⟨d₀, h1, h2, h3, h4, _⟩ := exists_zDart_disjoint_from_base_of_facesDisjoint M hdisj
    exact ⟨d₀, h1, h2, h3, h4⟩
  · obtain ⟨d₀, h1, h2, h3, h4, _⟩ :=
      exists_zDart_disjoint_from_base_of_facesShareSingleVert M hsingle
    exact ⟨d₀, h1, h2, h3, h4⟩
  · exact (hnot hedge).elim

/-! ### 3. Tetrahedron Classification (`Section 4`, lines 433–460) -/

private theorem two_mul_orbitCount_inv :
    2 * orbitCount M.inv = Fintype.card D := by
  classical
  let : Fintype (dartVert M.inv) := @Fintype.ofFinite _ (Quotient.finite _)
  have hcard : ∀ q : dartVert M.inv,
      (Finset.univ.filter fun x : D ↦ dartVertMk M.inv x = q).card = 2 := fun q ↦ by
    refine Quotient.inductionOn q fun x ↦ ?_
    change (Finset.univ.filter fun y : D ↦ dartVertMk M.inv y = dartVertMk M.inv x).card = 2
    have hset : (Finset.univ.filter fun y : D ↦ dartVertMk M.inv y = dartVertMk M.inv x) =
        ({x, M.inv x} : Finset D) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, dartVertMk_eq_iff]
      constructor
      · intro hsc
        obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc.symm
        have hpow : ∀ m : ℕ, (M.inv ^ m) x = x ∨ (M.inv ^ m) x = M.inv x := fun m ↦ by
          induction m with
          | zero => left; rfl
          | succ m ih =>
            rw [pow_succ', Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h]
            · left; rw [h, M.inv_inv x]
        rcases hpow k with h | h
        · left; exact hk.symm.trans h
        · right; exact hk.symm.trans h
      · rintro (rfl | rfl)
        · exact .rfl
        · exact ⟨-1, by simp⟩
    rw [hset, Finset.card_pair (M.inv_ne_self x).symm]
  have hsum : ∑ q : dartVert M.inv,
      (Finset.univ.filter fun x : D ↦ dartVertMk M.inv x = q).card = Fintype.card D := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro q₁ _ q₂ _ hne'
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      rintro x ⟨_, rfl⟩ ⟨_, hEq⟩; exact hne' hEq
  simp_rw [hcard] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card] at hsum
  rw [orbitCount_def]
  change 2 * Nat.card (dartVert M.inv) = Fintype.card D
  rw [Fintype.card_eq_nat_card]
  omega

/-- If every pair of distinct faces of `M` shares an edge, then for every face `y : M.Face`,
`M.faceSize y + 1 = Nat.card M.Face`. -/
theorem faceSize_add_one_eq_natCard_face_of_forall_facesShareEdge
    (h : ∀ y₁ y₂ : M.Face, y₁ ≠ y₂ → FacesShareEdge M y₁ y₂) (y : M.Face) :
    M.faceSize y + 1 = Nat.card M.Face := by
  classical
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  let Dy : Finset D := Finset.univ.filter fun d : D ↦ M.faceOf d = y
  have hDy_card : Dy.card = M.faceSize y := by
    rw [M.faceSize_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp [Dy]
  let φ : D → M.Face := fun d ↦ M.faceOf (M.inv d)
  have hinj : Set.InjOn φ (Dy : Set D) := fun d₁ hd₁ d₂ hd₂ hEq ↦ by
    simp only [Dy, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    exact M.dual_no_parallel d₁ d₂
      (M.faceOf_eq_iff.mp (hd₁.trans hd₂.symm)) (M.faceOf_eq_iff.mp hEq)
  have himg : Dy.image φ = Finset.univ.erase y := by
    ext y'
    simp only [Dy, φ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨d, hdy, rfl⟩
      exact ⟨fun hEq ↦ M.dual_no_loops d (M.faceOf_eq_iff.mp (hdy.trans hEq.symm)), trivial⟩
    · rintro ⟨hne, _⟩
      obtain ⟨_, d, h1, h2⟩ := h y y' hne.symm
      exact ⟨d, h1, h2⟩
  have hcard_img := congrArg Finset.card himg
  rw [Finset.card_image_of_injOn hinj, hDy_card,
    Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ] at hcard_img
  rw [Nat.card_eq_fintype_card]
  have hpos : 1 ≤ Fintype.card M.Face := Finset.card_pos.mpr ⟨y, Finset.mem_univ y⟩
  omega

/-- **Section 4 Tetrahedron Dart-Count Theorem**: if every pair of distinct faces of `M` shares an
edge, then `Fintype.card D = 12`. -/
theorem card_eq_twelve_of_forall_facesShareEdge
    (h : ∀ y₁ y₂ : M.Face, y₁ ≠ y₂ → FacesShareEdge M y₁ y₂) :
    Fintype.card D = 12 := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  set V := Fintype.card M.Vert
  set F := Fintype.card M.Face
  have hF_nat : Nat.card M.Face = F := Nat.card_eq_fintype_card
  have hV_nat : Nat.card M.Vert = V := Nat.card_eq_fintype_card
  obtain ⟨d₀⟩ := M.nonempty_dart
  let y₀ : M.Face := M.faceOf d₀
  have hfs_all : ∀ y : M.Face, M.faceSize y + 1 = F := fun y ↦ by
    rw [← hF_nat]
    exact faceSize_add_one_eq_natCard_face_of_forall_facesShareEdge M h y
  have hF4 : 4 ≤ F := by
    have h3 := M.three_le_faceSize y₀
    have h1 := hfs_all y₀
    omega
  have hsum_F : ∑ y : M.Face, M.faceSize y = Fintype.card D := by
    have hcard : ∀ y : M.Face,
        M.faceSize y = (Finset.univ.filter fun d : D ↦ M.faceOf d = y).card := fun y ↦ by
      rw [M.faceSize_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp
    simp_rw [hcard]
    rw [← Finset.card_biUnion]
    · congr 1; ext d; simp
    · intro y₁ _ y₂ _ h12
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      rintro d ⟨_, rfl⟩ ⟨_, hEq⟩; exact h12 hEq
  have hD_eq_F : Fintype.card D = F * (F - 1) := by
    have heq : ∀ y : M.Face, M.faceSize y = F - 1 := fun y ↦ by
      have := hfs_all y; omega
    rw [← hsum_F]
    simp [heq, F]
  have hsum_V : ∑ x : M.Vert, M.degree x = Fintype.card D := by
    have hcard : ∀ x : M.Vert,
        M.degree x = (Finset.univ.filter fun d : D ↦ M.vertOf d = x).card := fun x ↦ by
      rw [M.degree_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp
    simp_rw [hcard]
    rw [← Finset.card_biUnion]
    · congr 1; ext d; simp
    · intro x₁ _ x₂ _ h12
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      rintro d ⟨_, rfl⟩ ⟨_, hEq⟩; exact h12 hEq
  have h3V_le : 3 * V ≤ Fintype.card D := by
    calc 3 * V = ∑ _x : M.Vert, 3 := by simp [V, mul_comm]
      _ ≤ ∑ x : M.Vert, M.degree x := Finset.sum_le_sum fun x _ ↦ M.three_le_degree x
      _ = Fintype.card D := hsum_V
  have heuler : 2 * V + 2 * F = Fintype.card D + 4 := by
    have h2 := M.eulerChar_eq_two
    rw [dartEulerChar_def, involutionEdgeCount_def] at h2
    have hrot_V : orbitCount M.rot = V := by
      rw [orbitCount_def]; exact hV_nat
    have hface_F : orbitCount (M.inv * M.rot) = F := by
      rw [orbitCount_def]; exact hF_nat
    have hinv_D := two_mul_orbitCount_inv M
    omega
  have hF_eq_4 : F = 4 := by
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ F)]
  rw [hD_eq_F, hF_eq_4]

/-- **Section 4 Face-Size Corollary (Lines 440–447 & Figure 10)**: if every pair of distinct faces
of `M` shares an edge, then every face $B$ of `M` is a triangle (`M.faceSize B = 3`). -/
theorem faceSize_eq_three_of_forall_facesShareEdge
    (h : ∀ y₁ y₂ : M.Face, y₁ ≠ y₂ → FacesShareEdge M y₁ y₂) (B : M.Face) :
    M.faceSize B = 3 := by
  have hD12 := card_eq_twelve_of_forall_facesShareEdge M h
  have hF4 : Nat.card M.Face = 4 :=
    natCard_vert_eq_four_of_card_le_twelve M.dual hD12.le
  have h1 := faceSize_add_one_eq_natCard_face_of_forall_facesShareEdge M h B
  omega

/-- **Section 4 Tetrahedron Classification Theorem (Lines 437–460 & Figure 10)**:
if every pair of distinct faces of `M` shares an edge, then `M` has $4$ vertices, $4$ faces, and
$12$ darts, every face has size $3$, every vertex has degree $3$, and `M.graph` is isomorphic to
both `completeGraph (Fin 4)` and `SimpleGraph.tetrahedronMap.graph`. -/
theorem isTetrahedron_of_forall_facesShareEdge
    (h : ∀ y₁ y₂ : M.Face, y₁ ≠ y₂ → FacesShareEdge M y₁ y₂) :
    Nat.card M.Vert = 4 ∧
    Nat.card M.Face = 4 ∧
    Fintype.card D = 12 ∧
    (∀ y : M.Face, M.faceSize y = 3) ∧
    (∀ x : M.Vert, M.degree x = 3) ∧
    Nonempty (M.graph ≃g completeGraph (Fin 4)) ∧
    Nonempty (M.graph ≃g tetrahedronMap.graph) := by
  have hD12 := card_eq_twelve_of_forall_facesShareEdge M h
  have hV4 : Nat.card M.Vert = 4 := natCard_vert_eq_four_of_card_le_twelve M hD12.le
  have hF4 : Nat.card M.Face = 4 := natCard_vert_eq_four_of_card_le_twelve M.dual hD12.le
  have hfs3 : ∀ y : M.Face, M.faceSize y = 3 :=
    faceSize_eq_three_of_forall_facesShareEdge M h
  have hdeg3 : ∀ x : M.Vert, M.degree x = 3 := fun x ↦ by
    classical
    let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
    have hV4' : Fintype.card M.Vert = 4 := by rwa [← Nat.card_eq_fintype_card]
    let S : Finset D := Finset.univ.filter fun d : D ↦ M.vertOf d = x
    have hS : S.card = M.degree x := by
      rw [M.degree_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp [S]
    let f : D → M.Vert := fun d ↦ M.vertOf (M.inv d)
    have hinj : Set.InjOn f S := fun d₁ hd₁ d₂ hd₂ hEq ↦
      M.no_parallel d₁ d₂
        (M.vertOf_eq_iff.mp
          ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm))
        (M.vertOf_eq_iff.mp hEq)
    have hsub : S.image f ⊆ Finset.univ.erase x := by
      intro u hu
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rw [← (Finset.mem_filter.mp hd).2]
      exact M.vertOf_inv_ne d
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, hV4', hS] at hle
    have hge := M.three_le_degree x
    omega
  have : Finite M.Vert := Quotient.finite _
  obtain ⟨isoK4⟩ := nonempty_iso_completeGraph_fin4_of_card_four M.vertexConnected_three hV4
  exact ⟨hV4, hF4, hD12, hfs3, hdeg3, ⟨isoK4⟩, ⟨isoK4.trans tetrahedronMapGraphIso⟩⟩

/-- **Section 4 Exhaustive Combinatorial Inventory**:
every combinatorial polyhedral map `M : PolyhedralMap D` satisfies at least one of the three
Section 4 cases:
1. `M` contains two vertex-disjoint faces `B` and `F`;
2. `M` has no pair of vertex-disjoint faces, but contains two distinct faces `B` and `F` sharing a
   single vertex; or
3. every pair of distinct faces of `M` shares an edge, and `M` is a tetrahedron. -/
theorem face_sharing_trichotomy :
    (∃ B F : M.Face, FacesDisjoint M B F) ∨
    ((∀ y₁ y₂ : M.Face, ¬ FacesDisjoint M y₁ y₂) ∧
      ∃ B F : M.Face, FacesShareSingleVert M B F) ∨
    ((∀ y₁ y₂ : M.Face, y₁ ≠ y₂ → FacesShareEdge M y₁ y₂) ∧
      Nat.card M.Vert = 4 ∧ Nat.card M.Face = 4 ∧ Fintype.card D = 12 ∧
      Nonempty (M.graph ≃g tetrahedronMap.graph)) := by
  by_cases hdisj : ∃ B F : M.Face, FacesDisjoint M B F
  · exact Or.inl hdisj
  · right
    push Not at hdisj
    by_cases hsingle : ∃ B F : M.Face, FacesShareSingleVert M B F
    · exact Or.inl ⟨hdisj, hsingle⟩
    · right
      push Not at hsingle
      have hedge : ∀ y₁ y₂ : M.Face, y₁ ≠ y₂ → FacesShareEdge M y₁ y₂ := fun y₁ y₂ hne ↦ by
        rcases facesDisjoint_or_shareSingleVert_or_shareEdge M hne with h1 | h2 | h3
        · exact (hdisj y₁ y₂ h1).elim
        · exact (hsingle y₁ y₂ h2).elim
        · exact h3
      obtain ⟨hV4, hF4, hD12, _, _, _, hiso⟩ := isTetrahedron_of_forall_facesShareEdge M hedge
      exact ⟨hedge, hV4, hF4, hD12, hiso⟩

/-- **Unified Base-Disjoint $\texttt{Z}$-Start or Tetrahedron Dichotomy**:
for every combinatorial polyhedral map `M : PolyhedralMap D`, either:
1. there exist a base face `B : M.Face` and a corner dart `d₀ : D` with `M.faceOf d₀ ≠ B` such that
   neither `zVert1 M d₀` nor `zVert2 M d₀` is incident to `B` (covering both Section 4 Case 1 and
   Case 2); or
2. `M` is a tetrahedron (`Nat.card M.Vert = 4`, `Nat.card M.Face = 4`, `Fintype.card D = 12`, and
   `Nonempty (M.graph ≃g tetrahedronMap.graph)`). -/
theorem exists_zDart_disjoint_from_base_or_isTetrahedron :
    (∃ (B : M.Face) (d₀ : D), M.faceOf d₀ ≠ B ∧
      ¬ M.Incident (zVert1 M d₀) B ∧
      ¬ M.Incident (zVert2 M d₀) B) ∨
    (Nat.card M.Vert = 4 ∧ Nat.card M.Face = 4 ∧ Fintype.card D = 12 ∧
      Nonempty (M.graph ≃g tetrahedronMap.graph)) := by
  rcases face_sharing_trichotomy M with ⟨B, F, hdisj⟩ | ⟨_, B, F, hsingle⟩ | ⟨_, hV4, hF4, hD12, hI⟩
  · obtain ⟨d₀, _, hne, h1, h2, _⟩ := exists_zDart_disjoint_from_base_of_facesDisjoint M hdisj
    exact Or.inl ⟨B, d₀, hne, h1, h2⟩
  · obtain ⟨d₀, _, hne, h1, h2, _⟩ :=
      exists_zDart_disjoint_from_base_of_facesShareSingleVert M hsingle
    exact Or.inl ⟨B, d₀, hne, h1, h2⟩
  · exact Or.inr ⟨hV4, hF4, hD12, hI⟩

end FaceSharingTetrahedron

end Papers.arxiv_2212_14721
