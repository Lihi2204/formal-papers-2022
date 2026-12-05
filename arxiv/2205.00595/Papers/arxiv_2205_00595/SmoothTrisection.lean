module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v1),
https://arxiv.org/abs/2205.00595v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Topology.ComplexProjectiveSpace.Projectivization
public import PaperLib.Topology.ComplexProjectiveSpace.Subspace.Conjugation
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic

/-!
# The Smooth Trisection of $\mathbb{CP}^2$

Formalization of Section 3 ("The Smooth Trisection: Complex Case") of Richard Evan Schwartz,
*Trisecting the 9-vertex complex projective plane* (`arXiv:2205.00595v1`).

We construct the trisection `beta 0`, `beta 1`, `beta 2` ($\beta_1, \beta_4, \beta_7$) of
`TauCeti.ComplexProjectiveSpace 2`, prove they cover $\mathbb{CP}^2$ with pairwise disjoint
interiors, identify each piece with $D^2 \times D^2$, each boundary $\partial \beta_j$ with $S^3$,
the pairwise intersection `beta14` with `TauCeti.SolidTorus`, and the central torus `beta147` with
$S^1 \times S^1$. We then construct the hexagonal quotient `HexTorus`, identify it isometrically
with `beta147` under the flat Euclidean quotient metric, analyze the symmetries `sigmaComplex` and
`tauComplex` and their fixed loci, and prove `alpha14_nullhomotopic`.

## Main declarations

- Trisection and bi-disks: `beta`, `mem_beta_iff`, `mem_beta_iff_ratio`, `isClosed_beta`,
  `beta_union_eq_univ`, `interior_beta_eq`, `disjoint_interior_beta`, `betaBidiskHomeomorph`.
- Boundaries, solid tori, central torus: `beta14`, `beta17`, `beta47`, `beta147`, `partialBeta`,
  `partialBeta_zero`, `partialBeta_eq`, `partialBetaHomeomorphSphereThree`,
  `solidTorusHomeomorphBeta14`, `torusHomeomorphBeta147`, `mem_beta147_iff_norm_ratio`.
- Hexagonal structure and flat metric: `hexPlane`, `hexagonH`, `hexLattice`, `HexTorus`,
  `hexTorusHomeomorphAddCircleProd`, `hexMap`, `hexTorusHomeomorphBeta147`,
  `hexQuotient_hexagonH_eq_univ`, `hexTorusIsometryEquivBeta147`.
- Symmetries and contractible loop: `sigmaComplex`, `sigmaComplexLit`, `tauComplex`,
  `sigmaComplex_comm_tauComplex`, `fixedPoints_tauComplex`, `fixedPoints_sigmaComplex`,
  `range_ofRealProjectiveSpace_inter_beta147`, `alpha14`, `alpha14Loop`, `alpha14_nullhomotopic`.

## Source correspondence

Citing `CP2paper.tex`, Section 3 (lines 325–395):
- Bi-disks and trisection: `beta`, `beta_union_eq_univ`, `disjoint_interior_beta`,
  `betaBidiskHomeomorph`, `partialBetaHomeomorphSphereThree`, `solidTorusHomeomorphBeta14`,
  `torusHomeomorphBeta147`.
- Hexagonal structure $\mathbb{R}^3_0$, $H$, $\overline{H}$: `hexPlane`, `hexagonH`, `hexLattice`,
  `HexTorus`, `hexMap`, `hexTorusHomeomorphBeta147`, `hexQuotient_hexagonH_eq_univ`,
  `hexTorusIsometryEquivBeta147`.
- Symmetries and loop $\alpha_{14}$: `sigmaComplex`, `sigmaComplexLit`, `tauComplex`,
  `sigmaComplex_comm_tauComplex`, `fixedPoints_tauComplex`, `fixedPoints_sigmaComplex`,
  `range_ofRealProjectiveSpace_inter_beta147`, `alpha14`, `alpha14Loop`, `alpha14_nullhomotopic`.

## Formalization Notes

None in Section 3 itself; note that the literal coordinate formula `(z₀, z₁, z₂) ↦ (z₁, z₂, z₀)`
(`sigmaComplexLit`, lines 289/340) is the inverse of the covariant shift `sigmaComplex`
(`β_j → β_{j+1}`), and both are provided (`sigmaComplexLit = sigmaComplex.symm`).
-/

@[expose] public section

namespace Papers.arxiv_2205_00595.ComplexProjectiveTrisection

open Metric Set Function Topology TauCeti TauCeti.ComplexProjectiveSpace

noncomputable section

/-! ### 1. Complex Trisection of `CP²` into Bi-Disks, Solid Tori, and Central Torus -/

section Trisection

private lemma norm_coord_eq_of_mk_eq {v w : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1}
    (h : mk 2 v = mk 2 w) (m : Fin 3) : ‖v.1 m‖ = ‖w.1 m‖ := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff 2 v w).1 h
  have hm := congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 ↦ ‖u.1 m‖) hc
  simpa [Sphere.coe_sphere_smul, norm_smul, mem_sphere_zero_iff_norm.1 c.2] using hm.symm

private lemma eq_iff_ratio_eq {j : Fin 3} {p q : ComplexProjectiveSpace 2}
    (hp : p ∈ affineOpen j) (hq : q ∈ affineOpen j) :
    p = q ↔ ∀ i : Fin 2, ratio j (j.succAbove i) p = ratio j (j.succAbove i) q := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [← affineParam_ratio j hp, ← affineParam_ratio j hq]
  exact congrArg (affineParam j) (funext h)

private lemma eq_affineParam_zero {p : ComplexProjectiveSpace 2} (hp : p ∈ affineOpen 0)
    {a b : ℂ} (h1 : ratio 0 1 p = a) (h2 : ratio 0 2 p = b) : p = affineParam 0 ![a, b] :=
  (eq_iff_ratio_eq hp (by simp)).2 fun i ↦ by fin_cases i <;> simp [h1, h2]

private lemma affineParam_eq_ofNeZero (j : Fin 3) (z : Fin 2 → ℂ) :
    affineParam j z =
      ofNeZero (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) j 1 z)) (fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v j) h; simp at h0) := by
  have hmem : ofNeZero (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) j 1 z)) (fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v j) h; simp at h0) ∈
      affineOpen j := by rw [ofNeZero_mem_affineOpen_iff]; simp
  exact (eq_iff_ratio_eq (by simp) hmem).2 fun i ↦ by simp

private lemma isOpenEmbedding_affineParam (j : Fin 3) : IsOpenEmbedding (affineParam j) := by
  refine .of_continuous_injective_isOpenMap (continuous_affineParam j) ?_ ?_
  · intro z w h; ext i; simpa using congrArg (ratio j (j.succAbove i)) h
  · intro U hU
    have himg : affineParam j '' U = affineOpen j ∩ (fun p : ComplexProjectiveSpace 2 ↦
        fun i : Fin 2 ↦ ratio j (j.succAbove i) p) ⁻¹' U := by
      ext p; simp only [mem_image, mem_inter_iff, mem_preimage]
      refine ⟨?_, fun ⟨hp, hpU⟩ ↦ ⟨_, hpU, affineParam_ratio j hp⟩⟩
      rintro ⟨z, hz, rfl⟩; refine ⟨by simp, ?_⟩; convert hz using 1; ext i; simp
    rw [himg]
    exact (continuousOn_pi.2 fun i ↦ continuousOn_ratio j (j.succAbove i)).isOpen_inter_preimage
      (isOpen_affineOpen j) hU

private lemma norm_coord_ne_zero_of_forall_le {j : Fin 3}
    (v : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) (hv : ∀ k : Fin 3, ‖v.1 k‖ ≤ ‖v.1 j‖) :
    v.1 j ≠ 0 := fun hj ↦
  ne_zero_of_mem_unit_sphere v (by
    ext k; have hk := hv k; rw [hj, norm_zero] at hk; exact norm_le_zero_iff.1 hk)

/-- The `j`-th bi-disk piece `β_j` (`j : Fin 3`), where coordinate `j` achieves maximum norm. -/
def beta (j : Fin 3) : Set (ComplexProjectiveSpace 2) :=
  {p | ∃ v : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1,
    mk 2 v = p ∧ ∀ k : Fin 3, ‖v.1 k‖ ≤ ‖v.1 j‖}

theorem mem_beta_iff (j : Fin 3) (p : ComplexProjectiveSpace 2) :
    p ∈ beta j ↔ ∃ v : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1,
      mk 2 v = p ∧ ∀ k : Fin 3, ‖v.1 k‖ ≤ ‖v.1 j‖ := Iff.rfl

@[simp, grind =]
theorem mk_mem_beta_iff (j : Fin 3) (v : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
    mk 2 v ∈ beta j ↔ ∀ k : Fin 3, ‖v.1 k‖ ≤ ‖v.1 j‖ := by
  refine ⟨?_, fun h ↦ ⟨v, rfl, h⟩⟩
  rintro ⟨w, hw, hmax⟩ k
  rw [norm_coord_eq_of_mk_eq hw.symm k, norm_coord_eq_of_mk_eq hw.symm j]; exact hmax k

@[simp, grind =]
theorem ofNeZero_mem_beta_iff (j : Fin 3) {v : EuclideanSpace ℂ (Fin 3)} (hv : v ≠ 0) :
    ofNeZero v hv ∈ beta j ↔ ∀ k : Fin 3, ‖v k‖ ≤ ‖v j‖ := by
  rw [ofNeZero_def, mk_mem_beta_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [NormedSpace.normalize, PiLp.smul_apply, norm_smul, norm_inv, norm_norm]
  exact mul_le_mul_iff_right₀ (inv_pos.2 (norm_pos_iff.2 hv))

/-- Ratio characterization of `beta j`: `p ∈ affineOpen j` and `∀ k, ‖ratio j k p‖ ≤ 1`. -/
theorem mem_beta_iff_ratio (j : Fin 3) (p : ComplexProjectiveSpace 2) :
    p ∈ beta j ↔ p ∈ affineOpen j ∧ ∀ k : Fin 3, ‖ratio j k p‖ ≤ 1 := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [mk_mem_beta_iff, mk_mem_affineOpen_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hj, h⟩ k ↦ ?_⟩
  · have hj := norm_coord_ne_zero_of_forall_le v h
    exact ⟨hj, fun k ↦ by rw [ratio_mk, norm_div, div_le_one (norm_pos_iff.2 hj)]; exact h k⟩
  · have hrat := h k; rwa [ratio_mk, norm_div, div_le_one (norm_pos_iff.2 hj)] at hrat

theorem beta_subset_affineOpen (j : Fin 3) : beta j ⊆ affineOpen j := fun p hp ↦
  ((mem_beta_iff_ratio j p).1 hp).1

@[simp, grind =]
theorem affineParam_mem_beta_iff (j : Fin 3) (z : Fin 2 → ℂ) :
    affineParam j z ∈ beta j ↔ ∀ i : Fin 2, ‖z i‖ ≤ 1 := by
  rw [mem_beta_iff_ratio]
  refine ⟨fun ⟨_, h⟩ i ↦ by simpa using h (j.succAbove i), fun h ↦ ⟨by simp, fun k ↦ ?_⟩⟩
  induction k using j.succAboveCases with
  | x => simp
  | p i => simpa using h i

private lemma beta_eq_image_affineParam (j : Fin 3) :
    beta j = affineParam j '' closedBall (0 : Fin 2 → ℂ) 1 := by
  ext p; simp only [mem_image, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  refine ⟨fun hp ↦ ?_, fun ⟨z, hz, hp⟩ ↦ hp ▸ (affineParam_mem_beta_iff j z).2 hz⟩
  have hrat := (mem_beta_iff_ratio j p).1 hp
  exact ⟨_, fun i ↦ hrat.2 (j.succAbove i), affineParam_ratio j hrat.1⟩

theorem isCompact_beta (j : Fin 3) : IsCompact (beta j) := by
  have hS : beta j = mk 2 '' ⋂ k : Fin 3,
      {v : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 | ‖v.1 k‖ ≤ ‖v.1 j‖} := by
    ext p
    simp only [mem_beta_iff, mem_image, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, h, hv⟩, fun ⟨v, h, hv⟩ ↦ ⟨v, hv, h⟩⟩
  rw [hS]
  refine IsCompact.image (IsClosed.isCompact (isClosed_iInter fun k ↦ isClosed_le ?_ ?_))
    (continuous_mk 2) <;> exact ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).norm

theorem isClosed_beta (j : Fin 3) : IsClosed (beta j) := (isCompact_beta j).isClosed

theorem iUnion_beta : (⋃ j : Fin 3, beta j) = Set.univ := by
  ext p; simp only [mem_iUnion, mem_univ, iff_true]
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun k ↦ ‖v.1 k‖) Finset.univ_nonempty
  exact ⟨j, (mk_mem_beta_iff j v).2 fun k ↦ hj k (Finset.mem_univ k)⟩

theorem beta_union_eq_univ : beta 0 ∪ beta 1 ∪ beta 2 = Set.univ := by
  ext p; have hp : p ∈ ⋃ j : Fin 3, beta j := iUnion_beta.symm ▸ mem_univ p
  simp only [mem_iUnion, mem_union, mem_univ, iff_true] at hp ⊢
  obtain ⟨j, hj⟩ := hp; fin_cases j <;> tauto

private lemma interior_image_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) (s : Set X) :
    interior (f '' s) = f '' interior s := by
  refine subset_antisymm ?_ (interior_maximal (image_mono interior_subset)
    (hf.isOpenMap _ isOpen_interior))
  intro y hy; obtain ⟨x, -, rfl⟩ := interior_subset hy
  have hpre : f ⁻¹' interior (f '' s) ⊆ s := fun z hz ↦
    (hf.injective.mem_set_image).1 (interior_subset hz)
  exact mem_image_of_mem f (interior_maximal hpre (isOpen_interior.preimage hf.continuous) hy)

theorem interior_beta_eq (j : Fin 3) :
    interior (beta j) =
      {p | p ∈ affineOpen j ∧ ∀ k : Fin 3, k ≠ j → ‖ratio j k p‖ < 1} := by
  rw [beta_eq_image_affineParam j,
    interior_image_of_isOpenEmbedding (isOpenEmbedding_affineParam j),
    interior_closedBall 0 one_ne_zero]
  ext p; simp only [mem_image, mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, mem_ofPred_eq]
  refine ⟨fun ⟨z, hz, hp⟩ ↦ ?_, fun ⟨hp, h⟩ ↦
    ⟨_, fun i ↦ h (j.succAbove i) (Fin.succAbove_ne j i), affineParam_ratio j hp⟩⟩
  subst hp; refine ⟨by simp, fun k hkj ↦ ?_⟩
  induction k using j.succAboveCases with
  | x => exact absurd rfl hkj
  | p i => simpa using hz i

theorem mem_interior_beta_iff (j : Fin 3) (p : ComplexProjectiveSpace 2) :
    p ∈ interior (beta j) ↔ ∃ v : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1,
      mk 2 v = p ∧ ∀ k : Fin 3, k ≠ j → ‖v.1 k‖ < ‖v.1 j‖ := by
  rw [interior_beta_eq]
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [mem_ofPred_eq, mk_mem_affineOpen_iff]
  refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨v, rfl, fun k hkj ↦ by
      simpa [ratio_mk, norm_div, div_lt_one (norm_pos_iff.2 hj)] using hlt k hkj⟩,
    fun ⟨w, hw, hlt⟩ ↦ ?_⟩
  have hnorm (m : Fin 3) : ‖v.1 m‖ = ‖w.1 m‖ := norm_coord_eq_of_mk_eq hw.symm m
  have hne : j + 1 ≠ j := by fin_cases j <;> decide
  have hwj : w.1 j ≠ 0 := fun hz ↦ by
    have := hlt (j + 1) hne; rw [hz, norm_zero] at this; linarith [norm_nonneg (w.1 (j + 1))]
  have hvj : v.1 j ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm j]; exact norm_ne_zero_iff.2 hwj)
  refine ⟨hvj, fun k hkj ↦ ?_⟩
  rw [ratio_mk, norm_div, div_lt_one (norm_pos_iff.2 hvj), hnorm k, hnorm j]; exact hlt k hkj

theorem disjoint_interior_beta {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (interior (beta i)) (interior (beta j)) := by
  rw [Set.disjoint_left]; intro p hpi hpj
  obtain ⟨v, rfl, hv⟩ := (mem_interior_beta_iff i p).1 hpi
  obtain ⟨w, hw, hwv⟩ := (mem_interior_beta_iff j (mk 2 v)).1 hpj
  have h1 : ‖v.1 j‖ < ‖v.1 i‖ := hv j hij.symm
  have h2 : ‖w.1 i‖ < ‖w.1 j‖ := hwv i hij
  rw [← norm_coord_eq_of_mk_eq hw.symm i, ← norm_coord_eq_of_mk_eq hw.symm j] at h2
  linarith

/-- Homeomorphism identifying `beta j` with `closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1`. -/
def betaBidiskHomeomorph (j : Fin 3) :
    (closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) ≃ₜ beta j where
  toFun p := ⟨affineParam j ![(p.1 : ℂ), (p.2 : ℂ)], (affineParam_mem_beta_iff j _).2 fun i ↦ by
    fin_cases i <;> exact mem_closedBall_zero_iff.1 (by first | exact p.1.2 | exact p.2.2)⟩
  invFun q :=
    (⟨ratio j (j.succAbove 0) q.1, mem_closedBall_zero_iff.2
      (((mem_beta_iff_ratio j q.1).1 q.2).2 (j.succAbove 0))⟩,
     ⟨ratio j (j.succAbove 1) q.1, mem_closedBall_zero_iff.2
      (((mem_beta_iff_ratio j q.1).1 q.2).2 (j.succAbove 1))⟩)
  left_inv p := by ext <;> simp
  right_inv q := Subtype.ext <| by
    dsimp
    have hvec : ![ratio j (j.succAbove 0) q.1, ratio j (j.succAbove 1) q.1] =
        fun i : Fin 2 ↦ ratio j (j.succAbove i) q.1 := by ext i; fin_cases i <;> rfl
    rw [hvec]; exact affineParam_ratio j (beta_subset_affineOpen j q.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_affineParam j).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd
  continuous_invFun := by
    have hc (i : Fin 2) : Continuous fun q : beta j ↦ ratio j (j.succAbove i) q.1 :=
      (continuousOn_ratio j (j.succAbove i)).comp_continuous continuous_subtype_val
        fun q ↦ beta_subset_affineOpen j q.2
    exact (hc 0).subtype_mk _ |>.prodMk ((hc 1).subtype_mk _)

@[simp, grind =] theorem coe_betaBidiskHomeomorph_apply (j : Fin 3)
    (p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    (betaBidiskHomeomorph j p : ComplexProjectiveSpace 2) =
      affineParam j ![(p.1 : ℂ), (p.2 : ℂ)] := rfl

@[simp, grind =] theorem coe_betaBidiskHomeomorph_symm_fst (j : Fin 3) (q : beta j) :
    ((betaBidiskHomeomorph j).symm q).1.1 = ratio j (j.succAbove 0) q.1 := rfl

@[simp, grind =] theorem coe_betaBidiskHomeomorph_symm_snd (j : Fin 3) (q : beta j) :
    ((betaBidiskHomeomorph j).symm q).2.1 = ratio j (j.succAbove 1) q.1 := rfl

/-- Pairwise intersection `β₁₄ = β₁ ∩ β₄` inside `CP²`. -/
def beta14 : Set (ComplexProjectiveSpace 2) := beta 0 ∩ beta 1

/-- Pairwise intersection `β₁₇ = β₁ ∩ β₇` inside `CP²`. -/
def beta17 : Set (ComplexProjectiveSpace 2) := beta 0 ∩ beta 2

/-- Pairwise intersection `β₄₇ = β₄ ∩ β₇` inside `CP²`. -/
def beta47 : Set (ComplexProjectiveSpace 2) := beta 1 ∩ beta 2

/-- Central torus `β₁₄₇ = β₁ ∩ β₄ ∩ β₇` inside `CP²`. -/
def beta147 : Set (ComplexProjectiveSpace 2) := beta 0 ∩ beta 1 ∩ beta 2

/-- Boundary `∂β_j` (topological frontier) of the bi-disk `β_j`. -/
def partialBeta (j : Fin 3) : Set (ComplexProjectiveSpace 2) := frontier (beta j)

theorem beta147_subset_beta14 : beta147 ⊆ beta14 := inter_subset_left
theorem isClosed_beta14 : IsClosed beta14 := (isClosed_beta 0).inter (isClosed_beta 1)
theorem isClosed_beta47 : IsClosed beta47 := (isClosed_beta 1).inter (isClosed_beta 2)
theorem isClosed_beta147 : IsClosed beta147 := isClosed_beta14.inter (isClosed_beta 2)

theorem partialBeta_eq_image_sphere (j : Fin 3) :
    partialBeta j = affineParam j '' sphere (0 : Fin 2 → ℂ) 1 := by
  rw [partialBeta, (isClosed_beta j).frontier_eq, beta_eq_image_affineParam j,
    interior_image_of_isOpenEmbedding (isOpenEmbedding_affineParam j),
    interior_closedBall 0 one_ne_zero,
    ← Set.image_sdiff (isOpenEmbedding_affineParam j).injective, closedBall_sdiff_ball]

/-- Boundary decomposition `∂β_j = (β_j ∩ β_{j+1}) ∪ (β_j ∩ β_{j+2})`. -/
theorem partialBeta_eq (j : Fin 3) :
    partialBeta j = (beta j ∩ beta (j + 1)) ∪ (beta j ∩ beta (j + 2)) := by
  rw [partialBeta_eq_image_sphere j]; ext p; constructor
  · rintro ⟨z, hz, rfl⟩
    have hle : ∀ i : Fin 2, ‖z i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).1
      (mem_sphere_zero_iff_norm.1 hz).le
    have hbeta : affineParam j z ∈ beta j := (affineParam_mem_beta_iff j z).2 hle
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, ‖z i‖ = 1 := by
      by_contra! hne
      have hnorm : ‖z‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun i ↦ lt_of_le_of_ne (hle i) (hne i)
      linarith [mem_sphere_zero_iff_norm.1 hz]
    have hmemk : affineParam j z ∈ beta (j.succAbove i) := by
      rw [mem_beta_iff_ratio]
      refine ⟨by simp [norm_ne_zero_iff.1 (by rw [hi]; exact one_ne_zero)], fun k ↦ ?_⟩
      induction k using j.succAboveCases with
      | x => simp [hi]
      | p m =>
        rw [ratio_affineParam, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
          norm_div, hi, div_one]; exact hle m
    have hcases : j.succAbove i = j + 1 ∨ j.succAbove i = j + 2 := by
      fin_cases j <;> fin_cases i <;> decide
    rcases hcases with h1 | h2
    · exact Or.inl ⟨hbeta, h1 ▸ hmemk⟩
    · exact Or.inr ⟨hbeta, h2 ▸ hmemk⟩
  · intro hp
    have hmem (k : Fin 3) (hkj : k ≠ j) (hpk : p ∈ beta j ∩ beta k) :
        p ∈ affineParam j '' sphere (0 : Fin 2 → ℂ) 1 := by
      have hratj := (mem_beta_iff_ratio j p).1 hpk.1
      have hratk := (mem_beta_iff_ratio k p).1 hpk.2
      obtain ⟨v, rfl⟩ := mk_surjective 2 p
      have hvj : v.1 j ≠ 0 := by simpa using hratj.1
      have hvk : v.1 k ≠ 0 := by simpa using hratk.1
      have hle1 : ‖v.1 k‖ ≤ ‖v.1 j‖ := by
        simpa [ratio_mk, norm_div, div_le_one (norm_pos_iff.2 hvj)] using hratj.2 k
      have hle2 : ‖v.1 j‖ ≤ ‖v.1 k‖ := by
        simpa [ratio_mk, norm_div, div_le_one (norm_pos_iff.2 hvk)] using hratk.2 j
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, j.succAbove i₀ = k := by
        fin_cases j <;> fin_cases k <;> simp_all
      let z : Fin 2 → ℂ := fun i ↦ ratio j (j.succAbove i) (mk 2 v)
      have hzi : ‖z i₀‖ = 1 := by
        simp only [z, hi₀, ratio_mk, norm_div, le_antisymm hle1 hle2]
        exact div_self (norm_ne_zero_iff.2 hvj)
      refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ hratj.2 (j.succAbove i))
        (hzi ▸ norm_le_pi_norm z i₀)), affineParam_ratio j hratj.1⟩
    rcases hp with h1 | h2
    · exact hmem (j + 1) (by fin_cases j <;> decide) h1
    · exact hmem (j + 2) (by fin_cases j <;> decide) h2

theorem partialBeta_zero : partialBeta 0 = beta14 ∪ beta17 := by
  simpa [beta14, beta17] using partialBeta_eq 0

/-- Homeomorphism identifying each boundary `∂β_j` with `S³ ⊂ EuclideanSpace ℝ (Fin 4)`. -/
def partialBetaHomeomorphSphereThree (j : Fin 3) :
    partialBeta j ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  let hfin : Module.finrank ℝ (Fin 2 → ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [finrank_real_of_complex, Module.finrank_pi, Fintype.card_fin, finrank_euclideanSpace_fin]
  let e1 : partialBeta j ≃ₜ sphere (0 : Fin 2 → ℂ) 1 :=
    { toFun p := ⟨fun i ↦ ratio j (j.succAbove i) p.1, by
        obtain ⟨z, hz, hpz⟩ := (partialBeta_eq_image_sphere j).subset p.2
        rwa [show (fun i ↦ ratio j (j.succAbove i) p.1) = z from by ext i; rw [← hpz]; simp]⟩
      invFun z := ⟨affineParam j z.1, (partialBeta_eq_image_sphere j).symm.subset
        (mem_image_of_mem _ z.2)⟩
      left_inv p := Subtype.ext <| by
        obtain ⟨z, _, hpz⟩ := (partialBeta_eq_image_sphere j).subset p.2
        exact affineParam_ratio j (by rw [← hpz]; simp)
      right_inv z := Subtype.ext <| by ext i; simp
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦
        (continuousOn_ratio j (j.succAbove i)).comp_continuous continuous_subtype_val
          fun p ↦ by obtain ⟨z, _, hpz⟩ := (partialBeta_eq_image_sphere j).subset p.2
                     rw [← hpz]; simp) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_affineParam j).comp continuous_subtype_val) _ }
  e1.trans (TauCeti.sphereHomeomorphOfFinrankEq hfin)

theorem partialBetaHomeomorphSphereThree_symm_range (j : Fin 3) :
    Set.range (Subtype.val ∘ (partialBetaHomeomorphSphereThree j).symm) = partialBeta j := by
  ext p
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ ((partialBetaHomeomorphSphereThree j).symm z).2, fun hp ↦ ?_⟩
  exact ⟨partialBetaHomeomorphSphereThree j ⟨p, hp⟩, congrArg Subtype.val
    ((partialBetaHomeomorphSphereThree j).symm_apply_apply ⟨p, hp⟩)⟩

private lemma norm_div_le_one_of_eq {z w : ℂ} (hw : w ≠ 0) (h : ‖z‖ = ‖w‖) : ‖z / w‖ ≤ 1 := by
  rw [norm_div, h, div_self (norm_ne_zero_iff.2 hw)]

/-- Ratio characterization of `beta14`: `[1 : u : z]` with `|u| = 1` and `|z| ≤ 1`. -/
theorem mem_beta14_iff_norm_ratio (p : ComplexProjectiveSpace 2) :
    p ∈ beta14 ↔ p ∈ affineOpen 0 ∧ ‖ratio 0 1 p‖ = 1 ∧ ‖ratio 0 2 p‖ ≤ 1 := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [beta14, mem_inter_iff, mem_beta_iff_ratio, mem_beta_iff_ratio]
  simp only [mk_mem_affineOpen_iff, ratio_mk]
  constructor
  · rintro ⟨⟨hv0, h0⟩, ⟨hv1, h1⟩⟩
    have h01 := h0 1; have h10 := h1 0; have h02 := h0 2
    rw [norm_div, div_le_one (norm_pos_iff.2 hv0)] at h01 h02
    rw [norm_div, div_le_one (norm_pos_iff.2 hv1)] at h10
    exact ⟨hv0, by rw [norm_div, le_antisymm h01 h10, div_self (norm_ne_zero_iff.2 hv0)],
      by rw [norm_div, div_le_one (norm_pos_iff.2 hv0)]; exact h02⟩
  · rintro ⟨hv0, h01, h02⟩
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hv0)] at h01
    rw [norm_div, div_le_one (norm_pos_iff.2 hv0)] at h02
    have hv1 : v.1 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [h01]; exact norm_ne_zero_iff.2 hv0)
    refine ⟨⟨hv0, fun k ↦ ?_⟩, ⟨hv1, fun k ↦ ?_⟩⟩
    · fin_cases k
      · exact norm_div_le_one_of_eq hv0 rfl
      · exact norm_div_le_one_of_eq hv0 h01
      · simpa [norm_div, div_le_one (norm_pos_iff.2 hv0)] using h02
    · fin_cases k
      · exact norm_div_le_one_of_eq hv1 h01.symm
      · exact norm_div_le_one_of_eq hv1 rfl
      · rw [norm_div, div_le_one (norm_pos_iff.2 hv1), h01]; exact h02

/-- Explicit solid torus homeomorphism `TauCeti.SolidTorus ≃ₜ beta14`, `(z, u) ↦ [1 : u : z]`. -/
def solidTorusHomeomorphBeta14 : TauCeti.SolidTorus ≃ₜ beta14 where
  toFun p := ⟨affineParam 0 ![(p.2 : ℂ), (p.1 : ℂ)], (mem_beta14_iff_norm_ratio _).2
    ⟨by simp, by simp [Circle.norm_coe], by simpa using mem_closedBall_zero_iff.1 p.1.2⟩⟩
  invFun q :=
    (⟨ratio 0 2 q.1, mem_closedBall_zero_iff.2 ((mem_beta14_iff_norm_ratio q.1).1 q.2).2.2⟩,
     ⟨ratio 0 1 q.1, mem_sphere_zero_iff_norm.2 ((mem_beta14_iff_norm_ratio q.1).1 q.2).2.1⟩)
  left_inv p := by ext <;> simp
  right_inv q := Subtype.ext <| by
    dsimp
    have hvec : ![ratio 0 1 q.1, ratio 0 2 q.1] =
        fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) q.1 := by ext i; fin_cases i <;> rfl
    rw [hvec]; exact affineParam_ratio 0 ((mem_beta14_iff_norm_ratio q.1).1 q.2).1
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_affineParam 0).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_subtype_val.comp continuous_fst
  continuous_invFun := by
    have h (k : Fin 3) : Continuous fun q : beta14 ↦ ratio 0 k q.1 :=
      (continuousOn_ratio 0 k).comp_continuous continuous_subtype_val
        fun q ↦ ((mem_beta14_iff_norm_ratio q.1).1 q.2).1
    exact ((h 2).subtype_mk _).prodMk ((h 1).subtype_mk _)

@[simp, grind =] theorem coe_solidTorusHomeomorphBeta14_apply (p : TauCeti.SolidTorus) :
    (solidTorusHomeomorphBeta14 p : ComplexProjectiveSpace 2) =
      affineParam 0 ![(p.2 : ℂ), (p.1 : ℂ)] := rfl

@[simp, grind =] theorem coe_solidTorusHomeomorphBeta14_symm_fst (q : beta14) :
    ((solidTorusHomeomorphBeta14.symm q).1 : ℂ) = ratio 0 2 q.1 := rfl

@[simp, grind =] theorem coe_solidTorusHomeomorphBeta14_symm_snd (q : beta14) :
    ((solidTorusHomeomorphBeta14.symm q).2 : ℂ) = ratio 0 1 q.1 := rfl

/-- Ratio characterization of the central torus `beta147`: `|z₀| = |z₁| = |z₂|`. -/
theorem mem_beta147_iff_norm_ratio (p : ComplexProjectiveSpace 2) :
    p ∈ beta147 ↔ p ∈ affineOpen 0 ∧ ‖ratio 0 1 p‖ = 1 ∧ ‖ratio 0 2 p‖ = 1 := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [beta147, ← beta14, mem_inter_iff, mem_beta14_iff_norm_ratio, mem_beta_iff_ratio]
  simp only [mk_mem_affineOpen_iff, ratio_mk]
  constructor
  · rintro ⟨⟨hv0, h01, h02⟩, ⟨hv2, h2⟩⟩
    have h20 := h2 0
    rw [norm_div, div_le_one (norm_pos_iff.2 hv2)] at h20
    rw [norm_div, div_le_one (norm_pos_iff.2 hv0)] at h02
    exact ⟨hv0, h01, by rw [norm_div, le_antisymm h02 h20, div_self (norm_ne_zero_iff.2 hv0)]⟩
  · rintro ⟨hv0, h01, h02⟩
    have h02' := (div_eq_one_iff_eq (norm_ne_zero_iff.2 hv0)).1 (by simpa [norm_div] using h02)
    have h01' := (div_eq_one_iff_eq (norm_ne_zero_iff.2 hv0)).1 (by simpa [norm_div] using h01)
    have hv2 : v.1 2 ≠ 0 := norm_ne_zero_iff.1 (by rw [h02']; exact norm_ne_zero_iff.2 hv0)
    refine ⟨⟨hv0, h01, norm_div_le_one_of_eq hv0 h02'⟩, ⟨hv2, fun k ↦ ?_⟩⟩
    fin_cases k
    · exact norm_div_le_one_of_eq hv2 h02'.symm
    · exact norm_div_le_one_of_eq hv2 (h01'.trans h02'.symm)
    · exact norm_div_le_one_of_eq hv2 rfl

/-- Sphere-representative characterization of `beta147`. -/
theorem mem_beta147_iff (p : ComplexProjectiveSpace 2) :
    p ∈ beta147 ↔ ∃ v : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1,
      mk 2 v = p ∧ ‖v.1 0‖ = ‖v.1 1‖ ∧ ‖v.1 1‖ = ‖v.1 2‖ := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [mem_beta147_iff_norm_ratio, mk_mem_affineOpen_iff]
  constructor
  · rintro ⟨hv0, h01, h02⟩
    rw [ratio_mk, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hv0)] at h01 h02
    exact ⟨v, rfl, h01.symm, h01.trans h02.symm⟩
  · rintro ⟨w, hw, h01, h12⟩
    have hnorm (m : Fin 3) : ‖v.1 m‖ = ‖w.1 m‖ := norm_coord_eq_of_mk_eq hw.symm m
    have hw0 : w.1 0 ≠ 0 := fun hz ↦ ne_zero_of_mem_unit_sphere w (by
      ext k; fin_cases k
      · exact hz
      · exact norm_le_zero_iff.1 (by dsimp; rw [← h01, hz, norm_zero])
      · exact norm_le_zero_iff.1 (by dsimp; rw [← h12, ← h01, hz, norm_zero]))
    refine ⟨norm_ne_zero_iff.1 (by rw [hnorm 0]; exact norm_ne_zero_iff.2 hw0), ?_, ?_⟩
    · simp [ratio_mk, hnorm 1, hnorm 0, ← h01, div_self (norm_ne_zero_iff.2 hw0)]
    · simp [ratio_mk, hnorm 2, hnorm 0, ← h12, ← h01, div_self (norm_ne_zero_iff.2 hw0)]

/-- Explicit central torus homeomorphism `(Circle × Circle) ≃ₜ beta147`, `(u, v) ↦ [1 : u : v]`. -/
def torusHomeomorphBeta147 : (Circle × Circle) ≃ₜ beta147 where
  toFun q := ⟨affineParam 0 ![(q.1 : ℂ), (q.2 : ℂ)], (mem_beta147_iff_norm_ratio _).2
    ⟨by simp, by simp [Circle.norm_coe], by simp [Circle.norm_coe]⟩⟩
  invFun p :=
    (⟨ratio 0 1 p.1, mem_sphere_zero_iff_norm.2 ((mem_beta147_iff_norm_ratio p.1).1 p.2).2.1⟩,
     ⟨ratio 0 2 p.1, mem_sphere_zero_iff_norm.2 ((mem_beta147_iff_norm_ratio p.1).1 p.2).2.2⟩)
  left_inv q := by ext <;> simp
  right_inv p := Subtype.ext <| by
    dsimp
    have hvec : ![ratio 0 1 p.1, ratio 0 2 p.1] =
        fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) p.1 := by ext i; fin_cases i <;> rfl
    rw [hvec]; exact affineParam_ratio 0 ((mem_beta147_iff_norm_ratio p.1).1 p.2).1
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_affineParam 0).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd
  continuous_invFun := by
    have h (k : Fin 3) : Continuous fun p : beta147 ↦ ratio 0 k p.1 :=
      (continuousOn_ratio 0 k).comp_continuous continuous_subtype_val
        fun p ↦ ((mem_beta147_iff_norm_ratio p.1).1 p.2).1
    exact ((h 1).subtype_mk _).prodMk ((h 2).subtype_mk _)

@[simp, grind =] theorem coe_torusHomeomorphBeta147_apply (q : Circle × Circle) :
    (torusHomeomorphBeta147 q : ComplexProjectiveSpace 2) =
      affineParam 0 ![(q.1 : ℂ), (q.2 : ℂ)] := rfl

@[simp, grind =] theorem coe_torusHomeomorphBeta147_symm_fst (p : beta147) :
    ((torusHomeomorphBeta147.symm p).1 : ℂ) = ratio 0 1 p.1 := rfl

@[simp, grind =] theorem coe_torusHomeomorphBeta147_symm_snd (p : beta147) :
    ((torusHomeomorphBeta147.symm p).2 : ℂ) = ratio 0 2 p.1 := rfl

end Trisection

/-! ### 2. Hexagonal Structure of the Central Torus and Flat Quotient Metric -/

section HexagonalStructure

/-- Underlying `ℝ`-submodule of `Fin 3 → ℝ` with coordinate sum zero. -/
def hexPlaneSubmodule : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {x | x 0 + x 1 + x 2 = 0}
  add_mem' {x y} hx hy := by simp only [mem_ofPred_eq, Pi.add_apply] at hx hy ⊢; linarith
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢; linear_combination c * hx

/-- The zero-sum plane `ℝ³₀ = {x ∈ ℝ³ | x₀ + x₁ + x₂ = 0}`. -/
def hexPlane : Set (Fin 3 → ℝ) := (hexPlaneSubmodule : Set (Fin 3 → ℝ))

theorem mem_hexPlane_iff (x : Fin 3 → ℝ) : x ∈ hexPlane ↔ x 0 + x 1 + x 2 = 0 := Iff.rfl

instance : AddCommGroup hexPlane := inferInstanceAs (AddCommGroup hexPlaneSubmodule)

instance : IsTopologicalAddGroup hexPlane :=
  inferInstanceAs (IsTopologicalAddGroup hexPlaneSubmodule)

@[simp, grind =] theorem coe_hexPlane_zero : ((0 : hexPlane) : Fin 3 → ℝ) = 0 := rfl
@[simp, grind =]
theorem coe_hexPlane_add (x y : hexPlane) : ((x + y : hexPlane) : Fin 3 → ℝ) = x.1 + y.1 := rfl
@[simp, grind =]
theorem coe_hexPlane_neg (x : hexPlane) : ((-x : hexPlane) : Fin 3 → ℝ) = -x.1 := rfl
@[simp, grind =]
theorem coe_hexPlane_sub (x y : hexPlane) : ((x - y : hexPlane) : Fin 3 → ℝ) = x.1 - y.1 := rfl
@[simp, grind =]
theorem coe_hexPlane_zsmul (k : ℤ) (x : hexPlane) :
    ((k • x : hexPlane) : Fin 3 → ℝ) = k • x.1 := rfl

/-- The regular hexagon `H = ℝ³₀ ∩ [-1, 1]³`. -/
def hexagonH : Set hexPlane := {x | ∀ i : Fin 3, |x.1 i| ≤ 1}

theorem mem_hexagonH_iff (x : hexPlane) : x ∈ hexagonH ↔ ∀ i : Fin 3, |x.1 i| ≤ 1 := Iff.rfl

/-- First hexagonal lattice generator `(2, -1, -1) ∈ ℝ³₀`. -/
def hexGen1 : hexPlane := ⟨![2, -1, -1], by norm_num [mem_hexPlane_iff]⟩

/-- Second hexagonal lattice generator `(-1, 2, -1) ∈ ℝ³₀`. -/
def hexGen2 : hexPlane := ⟨![-1, 2, -1], by norm_num [mem_hexPlane_iff]⟩

/-- Third hexagonal lattice generator `(-1, -1, 2) ∈ ℝ³₀`. -/
def hexGen3 : hexPlane := ⟨![-1, -1, 2], by norm_num [mem_hexPlane_iff]⟩

theorem hexGen3_eq : hexGen3 = -(hexGen1 + hexGen2) := by
  ext i; fin_cases i <;> norm_num [hexGen1, hexGen2, hexGen3]

/-- The hexagonal lattice `Λ ⊂ ℝ³₀` generated by `(2, -1, -1)` and `(-1, 2, -1)`. -/
def hexLattice : AddSubgroup hexPlane := AddSubgroup.closure {hexGen1, hexGen2}

theorem hexGen1_mem_hexLattice : hexGen1 ∈ hexLattice := AddSubgroup.subset_closure (by simp)
theorem hexGen2_mem_hexLattice : hexGen2 ∈ hexLattice := AddSubgroup.subset_closure (by simp)
theorem hexGen3_mem_hexLattice : hexGen3 ∈ hexLattice := by
  rw [hexGen3_eq]; exact neg_mem (add_mem hexGen1_mem_hexLattice hexGen2_mem_hexLattice)

theorem mem_hexLattice_iff (v : hexPlane) :
    v ∈ hexLattice ↔ ∃ a b : ℤ, v = a • hexGen1 + b • hexGen2 := by
  refine ⟨fun hv ↦ ?_, fun ⟨a, b, hv⟩ ↦ hv ▸
    add_mem (zsmul_mem hexGen1_mem_hexLattice a) (zsmul_mem hexGen2_mem_hexLattice b)⟩
  refine AddSubgroup.closure_induction (p := fun w _ ↦ ∃ a b : ℤ, w = a • hexGen1 + b • hexGen2)
    ?_ ⟨0, 0, by simp⟩ ?_ ?_ hv
  · rintro w (rfl | rfl) <;> [exact ⟨1, 0, by simp⟩; exact ⟨0, 1, by simp⟩]
  · rintro x y _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by simp only [add_zsmul]; abel⟩
  · rintro x _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by simp only [neg_zsmul]; abel⟩

/-- The hexagonal flat torus `H̄ = ℝ³₀ / Λ`. -/
abbrev HexTorus : Type := hexPlane ⧸ hexLattice

/-- Quotient homomorphism `(x₀, x₁, x₂) ↦ (x₁ - x₀, x₂ - x₀) mod 3`. -/
def hexModHom : hexPlane →+ AddCircle (3 : ℝ) × AddCircle (3 : ℝ) where
  toFun x := (↑(x.1 1 - x.1 0), ↑(x.1 2 - x.1 0))
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp only [coe_hexPlane_add, Pi.add_apply, Prod.fst_add, Prod.snd_add,
      ← AddCircle.coe_add] <;> ring_nf

theorem continuous_hexModHom : Continuous hexModHom :=
  (AddCircle.continuous_mk' 3).comp (((continuous_apply 1).comp continuous_subtype_val).sub
    ((continuous_apply 0).comp continuous_subtype_val)) |>.prodMk <|
  (AddCircle.continuous_mk' 3).comp (((continuous_apply 2).comp continuous_subtype_val).sub
    ((continuous_apply 0).comp continuous_subtype_val))

theorem hexModHom_ker_eq : hexModHom.ker = hexLattice := by
  ext v; rw [AddMonoidHom.mem_ker, mem_hexLattice_iff]
  simp only [hexModHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
    AddCircle.coe_eq_zero_iff, zsmul_eq_mul]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; refine ⟨-b, a - b, ?_⟩
    have hvsum : v.1 0 + v.1 1 + v.1 2 = 0 := v.2
    ext i; fin_cases i <;>
      simp [coe_hexPlane_add, coe_hexPlane_zsmul, hexGen1, hexGen2] <;> linarith
  · rintro ⟨a, b, rfl⟩
    refine ⟨⟨b - a, ?_⟩, ⟨-a, ?_⟩⟩ <;>
      simp [coe_hexPlane_add, coe_hexPlane_zsmul, hexGen1, hexGen2] <;> ring

/-- Linear right inverse `ℝ × ℝ → ℝ³₀` to `(x₁ - x₀, x₂ - x₀)`. -/
def hexModLift (s t : ℝ) : hexPlane :=
  ⟨![-(s + t) / 3, (2 * s - t) / 3, (2 * t - s) / 3], by
    simp only [mem_hexPlane_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring⟩

private lemma continuous_hexModLift : Continuous (fun p : ℝ × ℝ ↦ hexModLift p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  fin_cases i <;> dsimp [hexModLift] <;> fun_prop

theorem hexModLift_sub_mem (s₁ s₂ t₁ t₂ : ℝ)
    (hs : (s₁ : AddCircle (3 : ℝ)) = s₂) (ht : (t₁ : AddCircle (3 : ℝ)) = t₂) :
    hexModLift s₁ t₁ - hexModLift s₂ t₂ ∈ hexLattice := by
  rw [← hexModHom_ker_eq, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  ext
  · have h1 : (hexModLift s₁ t₁).1 1 - (hexModLift s₁ t₁).1 0 = s₁ := by simp [hexModLift]; ring
    have h2 : (hexModLift s₂ t₂).1 1 - (hexModLift s₂ t₂).1 0 = s₂ := by simp [hexModLift]; ring
    change ((_ : ℝ) : AddCircle (3 : ℝ)) = ((_ : ℝ) : AddCircle (3 : ℝ)); rw [h1, h2, hs]
  · have h1 : (hexModLift s₁ t₁).1 2 - (hexModLift s₁ t₁).1 0 = t₁ := by simp [hexModLift]; ring
    have h2 : (hexModLift s₂ t₂).1 2 - (hexModLift s₂ t₂).1 0 = t₂ := by simp [hexModLift]; ring
    change ((_ : ℝ) : AddCircle (3 : ℝ)) = ((_ : ℝ) : AddCircle (3 : ℝ)); rw [h1, h2, ht]

/-- Homeomorphism `HexTorus ≃ₜ AddCircle (3 : ℝ) × AddCircle (3 : ℝ)`. -/
def hexTorusHomeomorphAddCircleProd : HexTorus ≃ₜ AddCircle (3 : ℝ) × AddCircle (3 : ℝ) where
  toFun := QuotientAddGroup.lift hexLattice hexModHom fun _ hv ↦ hexModHom_ker_eq ▸ hv
  invFun p := Quotient.liftOn₂ p.1 p.2 (fun s t ↦ QuotientAddGroup.mk (hexModLift s t))
    fun s₁ t₁ s₂ t₂ hs ht ↦ QuotientAddGroup.eq.2 <| by
      simpa [neg_add_eq_sub] using hexLattice.neg_mem_iff.2
        (hexModLift_sub_mem s₁ s₂ t₁ t₂ (Quotient.sound hs) (Quotient.sound ht))
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with | _ x => ?_
    change QuotientAddGroup.mk (hexModLift (x.1 1 - x.1 0) (x.1 2 - x.1 0)) =
      QuotientAddGroup.mk x
    congr 1; ext i; have hx : x.1 0 + x.1 1 + x.1 2 = 0 := x.2
    fin_cases i <;> simp [hexModLift] <;> linarith
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective p1
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective p2
    change hexModHom (hexModLift s t) = _
    ext <;> (change ((_ : ℝ) : AddCircle (3 : ℝ)) = _; congr 1; simp [hexModLift]; ring)
  continuous_toFun := continuous_coinduced_dom.mpr continuous_hexModHom
  continuous_invFun := by
    have hq : IsQuotientMap (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (3 : ℝ))
        (QuotientAddGroup.mk : ℝ → AddCircle (3 : ℝ))) :=
      (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
        QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
    rw [hq.continuous_iff]
    exact QuotientAddGroup.continuous_mk.comp continuous_hexModLift

@[simp, grind =] theorem hexTorusHomeomorphAddCircleProd_mk (x : hexPlane) :
    hexTorusHomeomorphAddCircleProd (QuotientAddGroup.mk x) =
      (((x.1 1 - x.1 0 : ℝ) : AddCircle (3 : ℝ)),
       ((x.1 2 - x.1 0 : ℝ) : AddCircle (3 : ℝ))) := rfl

@[simp, grind =] theorem hexTorusHomeomorphAddCircleProd_symm_mk (s t : ℝ) :
    hexTorusHomeomorphAddCircleProd.symm ((s : AddCircle (3 : ℝ)), (t : AddCircle (3 : ℝ))) =
      QuotientAddGroup.mk (hexModLift s t) := rfl

instance instCompactSpaceHexTorus : CompactSpace HexTorus :=
  have : Fact ((0 : ℝ) < 3) := ⟨by norm_num⟩
  hexTorusHomeomorphAddCircleProd.symm.compactSpace

instance instT2SpaceHexTorus : T2Space HexTorus :=
  hexTorusHomeomorphAddCircleProd.isEmbedding.t2Space

/-- Homogeneous representative vector `(e^{2πi x₀/3}, e^{2πi x₁/3}, e^{2πi x₂/3})` in `ℂ³`. -/
def hexVec (x : hexPlane) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ Complex.exp (2 * Real.pi * Complex.I * (x.1 i : ℂ) / 3)

theorem hexVec_norm_coord (x : hexPlane) (i : Fin 3) : ‖hexVec x i‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (x.1 i : ℂ) / 3 =
      ((2 * Real.pi * x.1 i / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp only [hexVec, PiLp.toLp_apply, heq]; exact Complex.norm_exp_ofReal_mul_I _

theorem hexVec_ne_zero (x : hexPlane) : hexVec x ≠ 0 := fun h ↦
  (one_ne_zero : (1 : ℝ) ≠ 0) <| by
    simpa [hexVec_norm_coord x 0] using congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ ‖v 0‖) h

/-- Exponential map `(x₀, x₁, x₂) ↦ [e^{2πi x₀/3} : e^{2πi x₁/3} : e^{2πi x₂/3}]` into `CP²`. -/
def hexMap (x : hexPlane) : ComplexProjectiveSpace 2 := ofNeZero (hexVec x) (hexVec_ne_zero x)

theorem hexMap_mem_beta147 (x : hexPlane) : hexMap x ∈ beta147 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    exact (ofNeZero_mem_beta_iff _ (hexVec_ne_zero x)).2 fun k ↦ by
      rw [hexVec_norm_coord, hexVec_norm_coord]

theorem hexMap_eq_affineParam (x : hexPlane) :
    hexMap x = affineParam 0
      ![Complex.exp (2 * Real.pi * Complex.I * ((x.1 1 - x.1 0 : ℝ) : ℂ) / 3),
        Complex.exp (2 * Real.pi * Complex.I * ((x.1 2 - x.1 0 : ℝ) : ℂ) / 3)] := by
  refine eq_affineParam_zero ((mem_beta147_iff_norm_ratio _).1 (hexMap_mem_beta147 x)).1 ?_ ?_ <;>
    · rw [hexMap, ratio_ofNeZero, hexVec, PiLp.toLp_apply, PiLp.toLp_apply, ← Complex.exp_sub]
      congr 1; push_cast; ring

private lemma hexMap_eq_comp (x : hexPlane) :
    hexMap x =
      (torusHomeomorphBeta147
        (AddCircle.homeomorphCircle three_ne_zero
          (hexTorusHomeomorphAddCircleProd (QuotientAddGroup.mk x)).1,
         AddCircle.homeomorphCircle three_ne_zero
          (hexTorusHomeomorphAddCircleProd (QuotientAddGroup.mk x)).2) :
        ComplexProjectiveSpace 2) := by
  rw [hexMap_eq_affineParam x]
  simp only [coe_torusHomeomorphBeta147_apply, AddCircle.homeomorphCircle_apply,
    hexTorusHomeomorphAddCircleProd_mk, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1; ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1; push_cast; ring

theorem hexMap_eq_hexMap_iff (x y : hexPlane) : hexMap x = hexMap y ↔ x - y ∈ hexLattice := by
  rw [hexMap_eq_comp x, hexMap_eq_comp y, Subtype.coe_inj,
    torusHomeomorphBeta147.injective.eq_iff, Prod.ext_iff,
    (AddCircle.homeomorphCircle three_ne_zero).injective.eq_iff,
    (AddCircle.homeomorphCircle three_ne_zero).injective.eq_iff,
    ← Prod.ext_iff, hexTorusHomeomorphAddCircleProd.injective.eq_iff,
    QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub x y, hexLattice.neg_mem_iff]

theorem hexMap_add_mem_hexLattice (x : hexPlane) {v : hexPlane} (hv : v ∈ hexLattice) :
    hexMap (x + v) = hexMap x := (hexMap_eq_hexMap_iff (x + v) x).2 (by simpa using hv)

theorem hexMap_one_one_neg_two :
    hexMap ⟨![1, 1, -2], by norm_num [mem_hexPlane_iff]⟩ = hexMap 0 := by
  rw [hexMap_eq_hexMap_iff, sub_zero]
  have h : (⟨![1, 1, -2], by norm_num [mem_hexPlane_iff]⟩ : hexPlane) = -hexGen3 := by
    ext i; fin_cases i <;> norm_num [hexGen3]
  exact h ▸ neg_mem hexGen3_mem_hexLattice

/-- Explicit homeomorphism `HexTorus ≃ₜ beta147` induced by `hexMap`. -/
def hexTorusHomeomorphBeta147 : HexTorus ≃ₜ beta147 :=
  (hexTorusHomeomorphAddCircleProd.trans
    ((AddCircle.homeomorphCircle three_ne_zero).prodCongr
      (AddCircle.homeomorphCircle three_ne_zero))).trans
    torusHomeomorphBeta147

@[simp, grind =] theorem coe_hexTorusHomeomorphBeta147_mk (x : hexPlane) :
    (hexTorusHomeomorphBeta147 (QuotientAddGroup.mk x) : ComplexProjectiveSpace 2) = hexMap x :=
  (hexMap_eq_comp x).symm

/-- Flat Euclidean zero-sum plane inside `EuclideanSpace ℝ (Fin 3)`. -/
def hexPlaneEucl : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | x 0 + x 1 + x 2 = 0}
  add_mem' {x y} hx hy := by simp only [mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢; linarith
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    linear_combination c * hx

/-- Additive isomorphism `hexPlane →+ hexPlaneEucl` equipping `ℝ³₀` with the `ℓ²` metric. -/
def hexPlaneToEucl : hexPlane →+ hexPlaneEucl where
  toFun x := ⟨WithLp.toLp 2 x.1, x.2⟩
  map_zero' := Subtype.ext (WithLp.toLp_zero 2)
  map_add' x y := Subtype.ext (WithLp.toLp_add 2 x.1 y.1)

/-- Inverse additive isomorphism `hexPlaneEucl →+ hexPlane`. -/
def hexPlaneOfEucl : hexPlaneEucl →+ hexPlane where
  toFun x := ⟨WithLp.ofLp x.1, x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Image of the hexagonal lattice `hexLattice` inside `hexPlaneEucl`. -/
def hexLatticeEucl : AddSubgroup hexPlaneEucl := hexLattice.map hexPlaneToEucl

private lemma isClosed_hexLatticeEucl : IsClosed (hexLatticeEucl : Set hexPlaneEucl) := by
  let ψ : hexPlaneEucl → AddCircle (3 : ℝ) × AddCircle (3 : ℝ) :=
    fun x ↦ (↑(x.1 1 - x.1 0), ↑(x.1 2 - x.1 0))
  have hψ : Continuous ψ :=
    (AddCircle.continuous_mk' 3).comp (((PiLp.continuous_apply 2 _ 1).comp
      continuous_subtype_val).sub ((PiLp.continuous_apply 2 _ 0).comp
      continuous_subtype_val)) |>.prodMk <|
    (AddCircle.continuous_mk' 3).comp (((PiLp.continuous_apply 2 _ 2).comp
      continuous_subtype_val).sub ((PiLp.continuous_apply 2 _ 0).comp
      continuous_subtype_val))
  have hpre : (hexLatticeEucl : Set hexPlaneEucl) = ψ ⁻¹' {(0, 0)} := by
    ext x; simp only [SetLike.mem_coe, hexLatticeEucl, AddSubgroup.mem_map, mem_preimage,
      mem_singleton_iff, ψ]
    refine ⟨?_, fun hx ↦ ⟨hexPlaneOfEucl x, ?_, Subtype.ext rfl⟩⟩
    · rintro ⟨v, hv, hvx⟩
      have hker := Prod.ext_iff.1 (AddMonoidHom.mem_ker.1 (hexModHom_ker_eq.symm ▸ hv))
      simpa [← hvx, hexPlaneToEucl, hexModHom] using hker
    · rw [← hexModHom_ker_eq, AddMonoidHom.mem_ker]
      exact Prod.ext (Prod.ext_iff.1 hx).1 (Prod.ext_iff.1 hx).2
  rw [hpre]; exact isClosed_singleton.preimage hψ

instance instIsClosedHexLatticeEucl : IsClosed (hexLatticeEucl : Set hexPlaneEucl) :=
  isClosed_hexLatticeEucl

/-- Homeomorphism identifying `hexPlane` with its Euclidean counterpart `hexPlaneEucl`. -/
def hexPlaneEuclHomeomorph : hexPlane ≃ₜ hexPlaneEucl where
  toFun := hexPlaneToEucl
  invFun := hexPlaneOfEucl
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val) _

/-- Homeomorphism identifying `HexTorus` with `hexPlaneEucl ⧸ hexLatticeEucl`. -/
def hexTorusToEuclQuot : HexTorus ≃ₜ (hexPlaneEucl ⧸ hexLatticeEucl) where
  toFun := QuotientAddGroup.lift hexLattice
    ((QuotientAddGroup.mk' hexLatticeEucl).comp hexPlaneToEucl) fun _ hv ↦
      (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hv, rfl⟩
  invFun := QuotientAddGroup.lift hexLatticeEucl
    ((QuotientAddGroup.mk' hexLattice).comp hexPlaneOfEucl) fun _ hv ↦ by
      rcases hv with ⟨v, hv, rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).2 hv
  left_inv q := by induction q using QuotientAddGroup.induction_on with | _ x => rfl
  right_inv q := by induction q using QuotientAddGroup.induction_on with | _ x => rfl
  continuous_toFun := continuous_coinduced_dom.mpr
    (QuotientAddGroup.continuous_mk.comp hexPlaneEuclHomeomorph.continuous)
  continuous_invFun := continuous_coinduced_dom.mpr
    (QuotientAddGroup.continuous_mk.comp hexPlaneEuclHomeomorph.symm.continuous)

@[simp, grind =] theorem hexTorusToEuclQuot_mk (x : hexPlane) :
    hexTorusToEuclQuot (QuotientAddGroup.mk x) = QuotientAddGroup.mk (hexPlaneToEucl x) := rfl

/-- Flat Euclidean quotient metric on `HexTorus`, compatible with the quotient topology. -/
instance instMetricSpaceHexTorus : MetricSpace HexTorus :=
  MetricSpace.replaceTopology
    (MetricSpace.induced hexTorusToEuclQuot hexTorusToEuclQuot.injective inferInstance)
    hexTorusToEuclQuot.isEmbedding.eq_induced

theorem dist_hexTorus_mk (x y : hexPlane) :
    dist (QuotientAddGroup.mk x : HexTorus) (QuotientAddGroup.mk y) =
      Metric.infDist (hexPlaneToEucl (x - y)) (hexLatticeEucl : Set hexPlaneEucl) := by
  change dist (hexTorusToEuclQuot (QuotientAddGroup.mk x))
    (hexTorusToEuclQuot (QuotientAddGroup.mk y)) = _
  have hd : dist (QuotientAddGroup.mk (hexPlaneToEucl x) : hexPlaneEucl ⧸ hexLatticeEucl)
      (QuotientAddGroup.mk (hexPlaneToEucl y)) =
      ‖(QuotientAddGroup.mk (hexPlaneToEucl x) : hexPlaneEucl ⧸ hexLatticeEucl) -
        QuotientAddGroup.mk (hexPlaneToEucl y)‖ := dist_eq_norm _ _
  rw [hexTorusToEuclQuot_mk, hexTorusToEuclQuot_mk, hd, ← QuotientAddGroup.mk_sub,
    ← map_sub, QuotientAddGroup.norm_mk]

/-- Flat metric on `beta147` transported along `hexTorusHomeomorphBeta147`. -/
instance instMetricSpaceBeta147 : MetricSpace beta147 :=
  MetricSpace.replaceTopology
    (MetricSpace.induced hexTorusHomeomorphBeta147.symm
      hexTorusHomeomorphBeta147.symm.injective inferInstance)
    hexTorusHomeomorphBeta147.symm.isEmbedding.eq_induced

/-- `hexTorusHomeomorphBeta147` is an isometry equivalence for the flat metric. -/
def hexTorusIsometryEquivBeta147 : HexTorus ≃ᵢ beta147 where
  toEquiv := hexTorusHomeomorphBeta147.toEquiv
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist (hexTorusHomeomorphBeta147.symm (hexTorusHomeomorphBeta147 x))
      (hexTorusHomeomorphBeta147.symm (hexTorusHomeomorphBeta147 y)) = dist x y
    rw [hexTorusHomeomorphBeta147.symm_apply_apply, hexTorusHomeomorphBeta147.symm_apply_apply]

theorem isometry_hexTorusHomeomorphBeta147 : Isometry hexTorusHomeomorphBeta147 :=
  hexTorusIsometryEquivBeta147.isometry

private lemma hexPlane_eucl_norm_sq (x : hexPlane) :
    ‖WithLp.toLp 2 x.1‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma hexLattice_eucl_norm_sq (a b : ℤ) :
    ‖WithLp.toLp 2 (a • hexGen1 + b • hexGen2).1‖ ^ 2 =
      6 * ((a : ℝ) ^ 2 - (a : ℝ) * b + (b : ℝ) ^ 2) := by
  rw [hexPlane_eucl_norm_sq]
  simp [coe_hexPlane_add, coe_hexPlane_zsmul, hexGen1, hexGen2]; ring

/-- Every point of `HexTorus` is represented by a point in `hexagonH`. -/
theorem hexQuotient_hexagonH_eq_univ :
    (QuotientAddGroup.mk : hexPlane → HexTorus) '' hexagonH = Set.univ := by
  rw [eq_univ_iff_forall]; intro q
  induction q using QuotientAddGroup.induction_on with | _ x => ?_
  let R : ℝ := ‖WithLp.toLp 2 x.1‖
  let N : ℤ := ⌈2 * R⌉ + 1
  have hNR : 2 * R < N := by
    have : (2 * R : ℝ) ≤ ⌈2 * R⌉ := Int.le_ceil _
    have : (N : ℝ) = (⌈2 * R⌉ : ℝ) + 1 := by simp [N]
    linarith
  have hN0 : 0 ≤ N := by
    have : 0 ≤ ⌈2 * R⌉ := Int.ceil_nonneg (by positivity); omega
  let S : Finset (ℤ × ℤ) := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  have h0S : (0, 0) ∈ S := Finset.mem_product.2
    ⟨Finset.mem_Icc.2 ⟨by omega, hN0⟩, Finset.mem_Icc.2 ⟨by omega, hN0⟩⟩
  let f : ℤ × ℤ → ℝ := fun p ↦ ‖WithLp.toLp 2 (x - (p.1 • hexGen1 + p.2 • hexGen2)).1‖ ^ 2
  obtain ⟨⟨a, b⟩, -, habmin⟩ := S.exists_min_image f ⟨(0, 0), h0S⟩
  have hmin_all (a' b' : ℤ) : f (a, b) ≤ f (a', b') := by
    by_cases hmem : (a', b') ∈ S
    · exact habmin (a', b') hmem
    · have hf0 : f (a, b) ≤ R ^ 2 := by simpa [f, R] using habmin (0, 0) h0S
      have hgt : (N : ℝ) < |(a' : ℝ)| ∨ (N : ℝ) < |(b' : ℝ)| := by
        simp only [S, Finset.mem_product, Finset.mem_Icc, not_and, not_le] at hmem
        by_cases ha1 : -N ≤ a'
        · by_cases ha2 : a' ≤ N
          · right; rcases lt_or_ge b' (-N) with hb1 | hb1
            · exact lt_abs.2 (Or.inr (by exact_mod_cast (by omega : N < -b')))
            · exact lt_abs.2 (Or.inl (by exact_mod_cast hmem ⟨ha1, ha2⟩ hb1))
          · exact Or.inl (lt_abs.2 (Or.inl (by exact_mod_cast not_le.1 ha2)))
        · exact Or.inl (lt_abs.2 (Or.inr (by exact_mod_cast (by omega : N < -a'))))
      let v' : hexPlane := a' • hexGen1 + b' • hexGen2
      have hNpos : (0 : ℝ) < N := by linarith [norm_nonneg (WithLp.toLp 2 x.1)]
      have hv'_sq : 4 * R ^ 2 < ‖WithLp.toLp 2 v'.1‖ ^ 2 := by
        rw [hexLattice_eucl_norm_sq]
        have h1 : 3 * ((a' : ℝ) ^ 2 + (b' : ℝ) ^ 2) ≤
            6 * ((a' : ℝ) ^ 2 - (a' : ℝ) * b' + (b' : ℝ) ^ 2) := by
          nlinarith [sq_nonneg ((a' : ℝ) - b')]
        have h2 : (N : ℝ) ^ 2 < (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 := by
          rcases hgt with ha | hb
          · have : (N : ℝ) ^ 2 < (a' : ℝ) ^ 2 := by nlinarith [sq_abs (a' : ℝ), abs_nonneg (a' : ℝ)]
            nlinarith [sq_nonneg (b' : ℝ)]
          · have : (N : ℝ) ^ 2 < (b' : ℝ) ^ 2 := by nlinarith [sq_abs (b' : ℝ), abs_nonneg (b' : ℝ)]
            nlinarith [sq_nonneg (a' : ℝ)]
        have hR0 : 0 ≤ R := norm_nonneg _; nlinarith
      have h2R_lt : 2 * R < ‖WithLp.toLp 2 v'.1‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 v'.1), norm_nonneg (WithLp.toLp 2 x.1)]
      have hR_lt : R < ‖WithLp.toLp 2 (x - v').1‖ := by
        rw [coe_hexPlane_sub, WithLp.toLp_sub 2 x.1 v'.1]
        have htri := norm_sub_norm_le (WithLp.toLp 2 v'.1) (WithLp.toLp 2 x.1)
        rw [norm_sub_rev] at htri; linarith
      have hf_eq : f (a', b') = ‖WithLp.toLp 2 (x - v').1‖ ^ 2 := rfl
      have hf_lt : R ^ 2 < f (a', b') := by rw [hf_eq]; nlinarith [norm_nonneg (WithLp.toLp 2 x.1)]
      linarith
  let y : hexPlane := x - (a • hexGen1 + b • hexGen2)
  have hy_mem : y ∈ hexagonH := by
    rw [mem_hexagonH_iff]
    have hstep (da db : ℤ) : ‖WithLp.toLp 2 y.1‖ ^ 2 ≤
        ‖WithLp.toLp 2 (y - (da • hexGen1 + db • hexGen2)).1‖ ^ 2 := by
      have heq : x - ((a + da) • hexGen1 + (b + db) • hexGen2) =
          y - (da • hexGen1 + db • hexGen2) := by simp only [y, add_zsmul]; abel
      simpa only [f, y, heq] using hmin_all (a + da) (b + db)
    have h1 := hstep 1 0; have h1n := hstep (-1) 0
    have h2 := hstep 0 1; have h2n := hstep 0 (-1)
    have h3 := hstep (-1) (-1); have h3n := hstep 1 1
    rw [hexPlane_eucl_norm_sq, hexPlane_eucl_norm_sq] at h1 h1n h2 h2n h3 h3n
    simp [hexGen1, hexGen2] at h1 h1n h2 h2n h3 h3n
    ring_nf at h1 h1n h2 h2n h3 h3n
    have hysum : y.1 0 + y.1 1 + y.1 2 = 0 := y.2
    intro i; fin_cases i <;> dsimp <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨y, hy_mem, ?_⟩
  rw [QuotientAddGroup.eq, neg_add_eq_sub, show x - y = a • hexGen1 + b • hexGen2 by
    dsimp [y]; abel]
  exact add_mem (zsmul_mem hexGen1_mem_hexLattice a) (zsmul_mem hexGen2_mem_hexLattice b)

/-- Opposite-side identification of `hexagonH`: distinct `x, y ∈ hexagonH` have the same image
in `HexTorus` iff `x - y` is a cyclic permutation of `±(1, 1, -2)`. -/
theorem hexTorus_mk_eq_mk_of_mem_hexagonH {x y : hexPlane} (hx : x ∈ hexagonH) (hy : y ∈ hexagonH)
    (hne : x ≠ y) :
    (QuotientAddGroup.mk x : HexTorus) = QuotientAddGroup.mk y ↔
      x - y ∈ ({hexGen1, -hexGen1, hexGen2, -hexGen2, hexGen3, -hexGen3} : Set hexPlane) := by
  constructor
  · intro heq
    have hlat : x - y ∈ hexLattice := by
      have hyx : -x + y ∈ hexLattice := QuotientAddGroup.eq.1 heq
      rw [neg_add_eq_sub] at hyx; simpa [neg_sub] using hexLattice.neg_mem hyx
    obtain ⟨a, b, hab⟩ := (mem_hexLattice_iff _).1 hlat
    have hsq : ‖WithLp.toLp 2 (x - y).1‖ ^ 2 ≤ 12 := by
      rw [hexPlane_eucl_norm_sq]
      have hbi (i : Fin 3) : (x - y).1 i ^ 2 ≤ 4 := by
        have h : |(x - y).1 i| ≤ 2 := (abs_sub (x.1 i) (y.1 i)).trans (by linarith [hx i, hy i])
        nlinarith [abs_le.1 h]
      linarith [hbi 0, hbi 1, hbi 2]
    rw [hab, hexLattice_eucl_norm_sq] at hsq
    have hq : a ^ 2 - a * b + b ^ 2 ≤ 2 := by
      have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) ≤ 2 := by push_cast; linarith
      exact_mod_cast this
    have hne0 : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h0; rcases h0 with ⟨rfl, rfl⟩
      simp only [zero_smul, add_zero, sub_eq_zero] at hab; exact hne hab
    have ha_bd : -2 ≤ a ∧ a ≤ 2 := by
      have h4 : 3 * a ^ 2 ≤ 4 * (a ^ 2 - a * b + b ^ 2) := by nlinarith [sq_nonneg (a - 2 * b)]
      exact ⟨by nlinarith, by nlinarith⟩
    have hb_bd : -2 ≤ b ∧ b ≤ 2 := by
      have h4 : 3 * b ^ 2 ≤ 4 * (a ^ 2 - a * b + b ^ 2) := by nlinarith [sq_nonneg (b - 2 * a)]
      exact ⟨by nlinarith, by nlinarith⟩
    have ha1 := ha_bd.1; have ha2 := ha_bd.2; have hb1 := hb_bd.1; have hb2 := hb_bd.2
    have hcases : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
        (a = 0 ∧ b = -1) ∨ (a = -1 ∧ b = -1) ∨ (a = 1 ∧ b = 1) := by
      interval_cases a <;> interval_cases b <;> omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; simpa using hab
    · right; left; simpa using hab
    · right; right; left; simpa using hab
    · right; right; right; left; simpa using hab
    · right; right; right; right; left; rw [hab, hexGen3_eq]; simp; abel
    · right; right; right; right; right; rw [hab, hexGen3_eq]; simp
  · rintro (h | h | h | h | h | h) <;>
    · rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff, h]
      first | exact hexGen1_mem_hexLattice | exact neg_mem hexGen1_mem_hexLattice |
        exact hexGen2_mem_hexLattice | exact neg_mem hexGen2_mem_hexLattice |
        exact hexGen3_mem_hexLattice | exact neg_mem hexGen3_mem_hexLattice

theorem sub_hexGen1_mem_hexagonH {x : hexPlane} (hx : x ∈ hexagonH) (hx0 : x.1 0 = 1) :
    x - hexGen1 ∈ hexagonH ∧ (x - hexGen1).1 0 = -1 ∧
      (QuotientAddGroup.mk (x - hexGen1) : HexTorus) = QuotientAddGroup.mk x := by
  have hxsum : x.1 0 + x.1 1 + x.1 2 = 0 := x.2
  obtain ⟨h1ge, h1le⟩ := abs_le.1 (hx 1)
  obtain ⟨h2ge, h2le⟩ := abs_le.1 (hx 2)
  refine ⟨fun i ↦ ?_, by simp [hexGen1, hx0]; norm_num, ?_⟩
  · fin_cases i
    · simp [hexGen1, hx0]; norm_num
    · simp [hexGen1, abs_le]; constructor <;> linarith
    · simp [hexGen1, abs_le]; constructor <;> linarith
  · rw [QuotientAddGroup.eq]; simpa [neg_add_eq_sub] using hexGen1_mem_hexLattice

/-- Norm-squared bound on `hexagonH` characterizing its six vertices (permutations of `(1,-1,0)`).
-/
theorem norm_sq_le_two_of_mem_hexagonH {x : hexPlane} (hx : x ∈ hexagonH) :
    ‖WithLp.toLp 2 x.1‖ ^ 2 ≤ 2 ∧
      (‖WithLp.toLp 2 x.1‖ ^ 2 = 2 ↔
        x.1 ∈ ({![1, -1, 0], ![1, 0, -1], ![0, 1, -1],
          ![-1, 1, 0], ![-1, 0, 1], ![0, -1, 1]} : Set (Fin 3 → ℝ))) := by
  rw [hexPlane_eucl_norm_sq]; have hxsum : x.1 0 + x.1 1 + x.1 2 = 0 := x.2
  have htrich : 0 ≤ x.1 0 * x.1 1 ∨ 0 ≤ x.1 1 * x.1 2 ∨ 0 ≤ x.1 2 * x.1 0 := by
    rcases le_total 0 (x.1 0) with h0 | h0 <;> rcases le_total 0 (x.1 1) with h1 | h1 <;>
    rcases le_total 0 (x.1 2) with h2 | h2
    · exact Or.inl (mul_nonneg h0 h1)
    · exact Or.inl (mul_nonneg h0 h1)
    · exact Or.inr (Or.inr (mul_nonneg h2 h0))
    · exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos h1 h2))
    · exact Or.inr (Or.inl (mul_nonneg h1 h2))
    · exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos h2 h0))
    · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos h0 h1)
    · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos h0 h1)
  have hid (u v w : ℝ) (hs : u + v + w = 0) : u ^ 2 + v ^ 2 + w ^ 2 = 2 * w ^ 2 - 2 * (u * v) := by
    linear_combination (u + v - w) * hs
  have hle_aux (u v w : ℝ) (hs : u + v + w = 0) (hw : |w| ≤ 1) (huv : 0 ≤ u * v) :
      u ^ 2 + v ^ 2 + w ^ 2 ≤ 2 := by
    have hw1 : w ^ 2 ≤ 1 := by nlinarith [abs_le.1 hw]
    linarith [hid u v w hs]
  have heq_aux (u v w : ℝ) (hs : u + v + w = 0) (hw : |w| ≤ 1) (huv : 0 ≤ u * v)
      (hsq : u ^ 2 + v ^ 2 + w ^ 2 = 2) :
      (u = 1 ∧ v = 0 ∧ w = -1) ∨ (u = 0 ∧ v = 1 ∧ w = -1) ∨
      (u = -1 ∧ v = 0 ∧ w = 1) ∨ (u = 0 ∧ v = -1 ∧ w = 1) := by
    have hw_ub : w ^ 2 ≤ 1 := by nlinarith [abs_le.1 hw]
    have hw1 : w ^ 2 = 1 := by linarith [hid u v w hs]
    have huv0 : u * v = 0 := by linarith [hid u v w hs]
    rcases mul_eq_zero.1 huv0 with rfl | rfl <;> rcases sq_eq_one_iff.1 hw1 with rfl | rfl
    · right; right; right; exact ⟨rfl, by linarith, rfl⟩
    · right; left; exact ⟨rfl, by linarith, rfl⟩
    · right; right; left; exact ⟨by linarith, rfl, rfl⟩
    · left; exact ⟨by linarith, rfl, rfl⟩
  have hle : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 ≤ 2 := by
    rcases htrich with h | h | h
    · exact hle_aux _ _ _ hxsum (hx 2) h
    · linarith [hle_aux _ _ _ (by linarith) (hx 0) h]
    · linarith [hle_aux _ _ _ (by linarith) (hx 1) h]
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩⟩
  · have hmem_of (a b c : ℝ) (ha : x.1 0 = a) (hb : x.1 1 = b) (hc : x.1 2 = c)
        (h : ![a, b, c] ∈ ({![1, -1, 0], ![1, 0, -1], ![0, 1, -1],
          ![-1, 1, 0], ![-1, 0, 1], ![0, -1, 1]} : Set (Fin 3 → ℝ))) :
        x.1 ∈ ({![1, -1, 0], ![1, 0, -1], ![0, 1, -1],
          ![-1, 1, 0], ![-1, 0, 1], ![0, -1, 1]} : Set (Fin 3 → ℝ)) := by
      rwa [show x.1 = ![a, b, c] from by ext i; fin_cases i <;> simp [ha, hb, hc]]
    rcases htrich with h01 | h12 | h20
    · rcases heq_aux _ _ _ hxsum (hx 2) h01 heq with
        ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
        exact hmem_of _ _ _ a0 a1 a2 (by simp)
    · rcases heq_aux _ _ _ (by linarith) (hx 0) h12 (by linarith) with
        ⟨a1, a2, a0⟩ | ⟨a1, a2, a0⟩ | ⟨a1, a2, a0⟩ | ⟨a1, a2, a0⟩ <;>
        exact hmem_of _ _ _ a0 a1 a2 (by simp)
    · rcases heq_aux _ _ _ (by linarith) (hx 1) h20 (by linarith) with
        ⟨a2, a0, a1⟩ | ⟨a2, a0, a1⟩ | ⟨a2, a0, a1⟩ | ⟨a2, a0, a1⟩ <;>
        exact hmem_of _ _ _ a0 a1 a2 (by simp)
  · rcases hmem with h | h | h | h | h | h <;> rw [h] <;> norm_num

end HexagonalStructure

/-! ### 3. Symmetries `Σ` and `𝒯`, Fixed Loci, and Contractible Loop `α₁₄` -/

section SymmetriesAndLoop

/-- Coordinate-shift linear isometry `(v₀, v₁, v₂) ↦ (v₂, v₀, v₁)` on `ℂ³`. -/
def sigmaLinearIsometry : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight (1 : Fin 3))

theorem sigmaLinearIsometry_apply (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    sigmaLinearIsometry v i = v (i - 1) := by
  simp [sigmaLinearIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
    sub_eq_add_neg]

/-- Covariant 3-fold symmetry `Σ : [z₀ : z₁ : z₂] ↦ [z₂ : z₀ : z₁]` on `CP²`. -/
def sigmaComplex : ComplexProjectiveSpace 2 ≃ₜ ComplexProjectiveSpace 2 where
  toFun := mapLinearIsometry sigmaLinearIsometry.toLinearIsometry
  invFun := mapLinearIsometry sigmaLinearIsometry.symm.toLinearIsometry
  left_inv p := by
    rw [← mapLinearIsometry_comp_apply]
    have h : sigmaLinearIsometry.symm.toLinearIsometry.comp
        sigmaLinearIsometry.toLinearIsometry = LinearIsometry.id := by ext v i; simp
    rw [h, mapLinearIsometry_id, id_eq]
  right_inv p := by
    rw [← mapLinearIsometry_comp_apply]
    have h : sigmaLinearIsometry.toLinearIsometry.comp
        sigmaLinearIsometry.symm.toLinearIsometry = LinearIsometry.id := by ext v i; simp
    rw [h, mapLinearIsometry_id, id_eq]
  continuous_toFun := continuous_mapLinearIsometry _
  continuous_invFun := continuous_mapLinearIsometry _

/-- Literal shift `(z₀, z₁, z₂) ↦ (z₁, z₂, z₀)` (`CP2paper.tex` lines 289, 340). -/
def sigmaComplexLit : ComplexProjectiveSpace 2 ≃ₜ ComplexProjectiveSpace 2 := sigmaComplex.symm

theorem sigmaComplexLit_eq_symm : sigmaComplexLit = sigmaComplex.symm := rfl

@[simp, grind =] theorem sigmaComplex_mk (v : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
    sigmaComplex (mk 2 v) = mk 2 (sigmaLinearIsometry.toLinearIsometry.unitSphereMap v) :=
  mapLinearIsometry_mk _ v

@[simp, grind =] theorem sigmaComplexLit_mk (v : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
    sigmaComplexLit (mk 2 v) =
      mk 2 (sigmaLinearIsometry.symm.toLinearIsometry.unitSphereMap v) :=
  mapLinearIsometry_mk _ v

theorem sigmaComplex_ofNeZero {v : EuclideanSpace ℂ (Fin 3)} (hv : v ≠ 0) :
    sigmaComplex (ofNeZero v hv) =
      ofNeZero (sigmaLinearIsometry v)
        (fun h ↦ hv (sigmaLinearIsometry.injective (by simpa using h))) := by
  rw [ofNeZero_def, sigmaComplex_mk, ofNeZero_def]
  exact congrArg (mk 2) (Subtype.ext (by
    simp [NormedSpace.normalize, RCLike.real_smul_eq_coe_smul (K := ℂ)]))

theorem sigmaComplex_mem_beta_iff (j : Fin 3) (p : ComplexProjectiveSpace 2) :
    sigmaComplex p ∈ beta (j + 1) ↔ p ∈ beta j := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [sigmaComplex_mk, mk_mem_beta_iff, mk_mem_beta_iff]
  exact ⟨fun h k ↦ by simpa [sigmaLinearIsometry_apply] using h (k + 1),
    fun h k ↦ by simpa [sigmaLinearIsometry_apply] using h (k - 1)⟩

theorem sigmaComplex_image_beta (j : Fin 3) : sigmaComplex '' beta j = beta (j + 1) := by
  ext p; rw [sigmaComplex.image_eq_preimage_symm]
  change sigmaComplex.symm p ∈ beta j ↔ p ∈ beta (j + 1)
  rw [← sigmaComplex_mem_beta_iff j (sigmaComplex.symm p), sigmaComplex.apply_symm_apply]

theorem sigmaComplex_image_beta14 : sigmaComplex '' beta14 = beta47 := by
  rw [beta14, beta47, Set.image_inter sigmaComplex.injective, sigmaComplex_image_beta 0,
    sigmaComplex_image_beta 1]; simp

theorem sigmaComplex_image_beta147 : sigmaComplex '' beta147 = beta147 := by
  ext p; rw [sigmaComplex.image_eq_preimage_symm]; simp only [mem_preimage, beta147, mem_inter_iff]
  have h0 := sigmaComplex_mem_beta_iff 0 (sigmaComplex.symm p)
  have h1 := sigmaComplex_mem_beta_iff 1 (sigmaComplex.symm p)
  have h2 := sigmaComplex_mem_beta_iff 2 (sigmaComplex.symm p)
  simp only [sigmaComplex.apply_symm_apply, zero_add, show (2 + 1 : Fin 3) = 0 by decide,
    show (1 + 1 : Fin 3) = 2 by decide] at h0 h1 h2; tauto

/-- Coordinatewise complex conjugation symmetry `𝒯 : CP² ≃ₜ CP²`. -/
def tauComplex : ComplexProjectiveSpace 2 ≃ₜ ComplexProjectiveSpace 2 :=
  TauCeti.ComplexProjectiveSpace.conjHomeomorph 2

theorem tauComplex_mem_beta_iff (j : Fin 3) (p : ComplexProjectiveSpace 2) :
    tauComplex p ∈ beta j ↔ p ∈ beta j := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [tauComplex, conjHomeomorph_mk, mk_mem_beta_iff, mk_mem_beta_iff]
  simp

theorem sigmaComplex_comm_tauComplex (p : ComplexProjectiveSpace 2) :
    sigmaComplex (tauComplex p) = tauComplex (sigmaComplex p) := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [tauComplex, conjHomeomorph_mk, sigmaComplex_mk, sigmaComplex_mk, conjHomeomorph_mk]
  exact congrArg (mk 2) (Subtype.ext (PiLp.ext fun i ↦ by simp [sigmaLinearIsometry_apply]))

/-- Homeomorphism identifying the fixed locus of `tauComplex` with `RP²`. -/
def fixedPointsTauComplexHomeomorph : RealProjectiveSpace 2 ≃ₜ Function.fixedPoints tauComplex :=
  TauCeti.ComplexProjectiveSpace.realProjectiveHomeomorphFixedPoints 2

@[simp, grind =] theorem coe_fixedPointsTauComplexHomeomorph_apply (q : RealProjectiveSpace 2) :
    (fixedPointsTauComplexHomeomorph q : ComplexProjectiveSpace 2) =
      TauCeti.ComplexProjectiveSpace.ofRealProjectiveSpace 2 q :=
  coe_realProjectiveHomeomorphFixedPoints_apply 2 q

theorem fixedPoints_tauComplex :
    Function.fixedPoints tauComplex =
      Set.range (TauCeti.ComplexProjectiveSpace.ofRealProjectiveSpace 2) :=
  (TauCeti.ComplexProjectiveSpace.range_ofRealProjectiveSpace_eq_fixedPoints_conjHomeomorph 2).symm

/-- Primitive cube root of unity `ω = exp (2πi / 3)`. -/
def cubeRootOmega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem cubeRootOmega_pow_three : cubeRootOmega ^ 3 = 1 := by
  rw [cubeRootOmega, ← Complex.exp_nat_mul]
  rw [show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
    push_cast; ring, Complex.exp_two_pi_mul_I]

theorem cubeRootOmega_ne_one : cubeRootOmega ≠ 1 := by
  intro h; rw [cubeRootOmega, Complex.exp_eq_one_iff] at h; obtain ⟨n, hn⟩ := h
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h13 : (1 : ℂ) / 3 = n := mul_right_cancel₀ h2piI (by linear_combination hn)
  have hreal : (1 : ℝ) / 3 = n := by simpa using congrArg Complex.re h13
  rcases le_or_gt n 0 with hn0 | hn1
  · have : (n : ℝ) ≤ 0 := Int.cast_nonpos.2 hn0; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
    linarith

private lemma cube_eq_one_iff {c : ℂ} :
    c ^ 3 = 1 ↔ c = 1 ∨ c = cubeRootOmega ∨ c = cubeRootOmega ^ 2 := by
  have hsum : 1 + cubeRootOmega + cubeRootOmega ^ 2 = 0 := by
    have hfac : (cubeRootOmega - 1) * (1 + cubeRootOmega + cubeRootOmega ^ 2) = 0 := by
      linear_combination cubeRootOmega_pow_three
    exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 cubeRootOmega_ne_one)
  have hpoly : c ^ 3 - 1 = (c - 1) * (c - cubeRootOmega) * (c - cubeRootOmega ^ 2) := by
    calc c ^ 3 - 1
        = c ^ 3 - (1 + cubeRootOmega + cubeRootOmega ^ 2) * c ^ 2 +
            (1 + cubeRootOmega + cubeRootOmega ^ 2 - 1 + cubeRootOmega ^ 3) * c -
            cubeRootOmega ^ 3 := by rw [hsum, cubeRootOmega_pow_three]; ring
      _ = (c - 1) * (c - cubeRootOmega) * (c - cubeRootOmega ^ 2) := by ring
  rw [← sub_eq_zero, hpoly, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]; tauto

/-- Fixed locus of `sigmaComplex`: `{[1:1:1], [1:ω:ω²], [1:ω²:ω]}` inside `beta147`. -/
theorem fixedPoints_sigmaComplex :
    Function.fixedPoints sigmaComplex =
      {affineParam 0 ![1, 1], affineParam 0 ![cubeRootOmega, cubeRootOmega ^ 2],
        affineParam 0 ![cubeRootOmega ^ 2, cubeRootOmega]} := by
  ext p; rw [Function.mem_fixedPoints_iff]; constructor
  · intro hp; induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
    rw [sigmaComplex_mk, mk_eq_mk_iff] at hp; obtain ⟨c, hc⟩ := hp
    have hcoord (k : Fin 3) : (c : ℂ) * v.1 k = v.1 (k - 1) := by
      simpa [Sphere.coe_sphere_smul, sigmaLinearIsometry_apply] using
        congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 ↦ u.1 k) hc
    have h0 : (c : ℂ) * v.1 0 = v.1 2 := by simpa using hcoord 0
    have h1 : (c : ℂ) * v.1 1 = v.1 0 := by simpa using hcoord 1
    have h2 : (c : ℂ) * v.1 2 = v.1 1 := by simpa using hcoord 2
    have hcube_v : (c : ℂ) ^ 3 * v.1 0 = v.1 0 := by
      calc (c : ℂ) ^ 3 * v.1 0 = (c : ℂ) * ((c : ℂ) * ((c : ℂ) * v.1 0)) := by ring
        _ = v.1 0 := by rw [h0, h2, h1]
    have hv0 : v.1 0 ≠ 0 := fun hz ↦ ne_zero_of_mem_unit_sphere v (by
      ext i; fin_cases i
      · exact hz
      · dsimp; rw [← h2, ← h0, hz, mul_zero, mul_zero]
      · dsimp; rw [← h0, hz, mul_zero])
    have hcube : (c : ℂ) ^ 3 = 1 := mul_right_cancel₀ hv0 (by linear_combination hcube_v)
    have haff : mk 2 v ∈ affineOpen 0 := by simp [hv0]
    have hr1 : ratio 0 1 (mk 2 v) = (c : ℂ) ^ 2 := by rw [ratio_mk, ← h2, ← h0]; field_simp
    have hr2 : ratio 0 2 (mk 2 v) = (c : ℂ) := by rw [ratio_mk, ← h0]; field_simp
    rcases cube_eq_one_iff.1 hcube with hc1 | hcω | hcω2
    · left; exact eq_affineParam_zero haff (by simp [hr1, hc1]) (by simp [hr2, hc1])
    · right; right; exact eq_affineParam_zero haff (by simp [hr1, hcω]) (by simp [hr2, hcω])
    · right; left; apply eq_affineParam_zero haff
      · rw [hr1, hcω2]; calc (cubeRootOmega ^ 2) ^ 2 = cubeRootOmega ^ 3 * cubeRootOmega := by ring
          _ = cubeRootOmega := by rw [cubeRootOmega_pow_three, one_mul]
      · simp [hr2, hcω2]
  · intro hp
    have hfix (a b : ℂ) (ha : a ^ 3 = 1) (hb : b = a ^ 2) :
        sigmaComplex (affineParam 0 ![a, b]) = affineParam 0 ![a, b] := by
      have hne : (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 ![a, b])) ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h; simp at h0
      rw [affineParam_eq_ofNeZero, sigmaComplex_ofNeZero hne]
      refine (ofNeZero_eq_ofNeZero_iff _ hne).2 ⟨b, fun hz ↦ ?_, ?_⟩
      · have : b * a = 1 := by rw [hb]; linear_combination ha
        rw [hz, zero_mul] at this; exact zero_ne_one this
      · ext i; fin_cases i
        · simp [sigmaLinearIsometry_apply, hb]
        · have : b * a = 1 := by rw [hb]; linear_combination ha
          simpa [sigmaLinearIsometry_apply, hb] using this
        · have : b * b = a := by
            rw [hb]; calc a ^ 2 * a ^ 2 = a ^ 3 * a := by ring
              _ = a := by rw [ha, one_mul]
          simpa [sigmaLinearIsometry_apply, hb] using this
    rcases hp with rfl | rfl | rfl
    · exact hfix 1 1 (by norm_num) (by norm_num)
    · exact hfix cubeRootOmega (cubeRootOmega ^ 2) cubeRootOmega_pow_three rfl
    · exact hfix (cubeRootOmega ^ 2) cubeRootOmega
        (by calc (cubeRootOmega ^ 2) ^ 3 = (cubeRootOmega ^ 3) ^ 2 := by ring
              _ = 1 := by rw [cubeRootOmega_pow_three, one_pow])
        (by calc cubeRootOmega = cubeRootOmega ^ 3 * cubeRootOmega := by
                  rw [cubeRootOmega_pow_three, one_mul]
              _ = (cubeRootOmega ^ 2) ^ 2 := by ring)

theorem fixedPoints_sigmaComplex_subset_beta147 : Function.fixedPoints sigmaComplex ⊆ beta147 := by
  intro p hp; rw [fixedPoints_sigmaComplex] at hp
  have hω : ‖cubeRootOmega‖ = 1 := by
    rw [cubeRootOmega, show 2 * Real.pi * Complex.I / 3 =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rcases hp with rfl | rfl | rfl <;> exact (mem_beta147_iff_norm_ratio _).2 (by simp [hω])

theorem hexMap_zero : hexMap 0 = affineParam 0 ![1, 1] := by
  rw [hexMap_eq_affineParam]; simp

theorem hexMap_shift (x : hexPlane) :
    sigmaComplex (hexMap x) =
      hexMap ⟨fun i ↦ x.1 (i - 1), by
        change x.1 (0 - 1) + x.1 (1 - 1) + x.1 (2 - 1) = 0
        have hsum : x.1 0 + x.1 1 + x.1 2 = 0 := x.2
        change x.1 2 + x.1 0 + x.1 1 = 0
        linarith⟩ := by
  have hv : sigmaLinearIsometry (hexVec x) =
      hexVec ⟨fun i ↦ x.1 (i - 1), by
        change x.1 (0 - 1) + x.1 (1 - 1) + x.1 (2 - 1) = 0
        have hsum : x.1 0 + x.1 1 + x.1 2 = 0 := x.2
        change x.1 2 + x.1 0 + x.1 1 = 0
        linarith⟩ := by
    ext i; simp [hexVec, sigmaLinearIsometry_apply]
  rw [hexMap, sigmaComplex_ofNeZero, hexMap]
  exact (ofNeZero_eq_ofNeZero_iff _ _).2 ⟨1, one_ne_zero, by simp [hv]⟩

theorem hexMap_neg (x : hexPlane) : tauComplex (hexMap x) = hexMap (-x) := by
  have hmem := ((mem_beta147_iff_norm_ratio _).1 (hexMap_mem_beta147 x)).1
  have hmem' := ((mem_beta147_iff_norm_ratio _).1 (hexMap_mem_beta147 (-x))).1
  refine (eq_iff_ratio_eq ((conjHomeomorph_mem_affineOpen_iff 0 _).2 hmem) hmem').2 fun i ↦ ?_
  change ratio 0 ((0 : Fin 3).succAbove i) (conjHomeomorph 2 (hexMap x)) = _
  rw [ratio_conjHomeomorph]
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.succAbove_zero, hexMap, ratio_ofNeZero, hexVec,
        coe_hexPlane_neg, Pi.neg_apply, Complex.ofReal_neg, map_div₀, ← Complex.exp_conj]
      congr 2 <;> simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I] <;> ring

theorem hexMap_vertex_one_neg_one_zero :
    hexMap ⟨![1, -1, 0], by norm_num [mem_hexPlane_iff]⟩ =
      affineParam 0 ![cubeRootOmega, cubeRootOmega ^ 2] := by
  rw [hexMap_eq_affineParam, cubeRootOmega, ← Complex.exp_nat_mul]
  congr 1; ext i; fin_cases i <;> dsimp
  · exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by simp; ring⟩
  · exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by simp; ring⟩

theorem hexMap_vertex_one_zero_neg_one :
    hexMap ⟨![1, 0, -1], by norm_num [mem_hexPlane_iff]⟩ =
      affineParam 0 ![cubeRootOmega ^ 2, cubeRootOmega] := by
  rw [hexMap_eq_affineParam, cubeRootOmega, ← Complex.exp_nat_mul]
  congr 1; ext i; fin_cases i <;> dsimp
  · exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by simp; ring⟩
  · exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by simp; ring⟩

/-- `RP² ∩ β₁₄₇` equals `{[1 : ±1 : ±1]}`, corresponding to the center and edge midpoints of `H`. -/
theorem range_ofRealProjectiveSpace_inter_beta147 :
    Set.range (TauCeti.ComplexProjectiveSpace.ofRealProjectiveSpace 2) ∩ beta147 =
      {affineParam 0 ![1, 1], affineParam 0 ![1, -1],
        affineParam 0 ![-1, 1], affineParam 0 ![-1, -1]} := by
  ext p; rw [mem_inter_iff, range_ofRealProjectiveSpace_eq_fixedPoints_conjHomeomorph,
    Function.mem_fixedPoints_iff, mem_beta147_iff_norm_ratio]
  constructor
  · rintro ⟨hfix, hp0, hr1, hr2⟩
    have hconj1 : starRingEnd ℂ (ratio 0 1 p) = ratio 0 1 p := by
      simpa using congrArg (ratio 0 1) hfix
    have hconj2 : starRingEnd ℂ (ratio 0 2 p) = ratio 0 2 p := by
      simpa using congrArg (ratio 0 2) hfix
    have hpm {z : ℂ} (hc : starRingEnd ℂ z = z) (hn : ‖z‖ = 1) : z = 1 ∨ z = -1 := by
      have him : z.im = 0 := Complex.conj_eq_iff_im.1 hc
      have hre : |z.re| = 1 := by
        simpa [Complex.norm_eq_sqrt_sq_add_sq, him, Real.sqrt_sq_eq_abs] using hn
      rcases (abs_eq zero_le_one).1 hre with h1 | h1
      · exact Or.inl (Complex.ext h1 him)
      · exact Or.inr (Complex.ext h1 (by simp [him]))
    rw [eq_affineParam_zero hp0 rfl rfl]
    rcases hpm hconj1 hr1 with h1 | h1 <;> rcases hpm hconj2 hr2 with h2 | h2
    · left; simp [h1, h2]
    · right; left; simp [h1, h2]
    · right; right; left; simp [h1, h2]
    · right; right; right; simp [h1, h2]
  · intro hp
    have hconj_aff (a b : ℂ) (ha : starRingEnd ℂ a = a) (hb : starRingEnd ℂ b = b)
        (han : ‖a‖ = 1) (hbn : ‖b‖ = 1) :
        conjHomeomorph 2 (affineParam 0 ![a, b]) = affineParam 0 ![a, b] ∧
          affineParam 0 ![a, b] ∈ affineOpen 0 ∧
          ‖ratio 0 1 (affineParam 0 ![a, b])‖ = 1 ∧
          ‖ratio 0 2 (affineParam 0 ![a, b])‖ = 1 :=
      ⟨eq_affineParam_zero ((conjHomeomorph_mem_affineOpen_iff 0 _).2 (by simp))
        (by simp [ha]) (by simp [hb]), by simp, by simp [han], by simp [hbn]⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact hconj_aff 1 1 (map_one _) (map_one _) (by simp) (by simp)
    · exact hconj_aff 1 (-1) (map_one _) (by simp) (by simp) (by simp)
    · exact hconj_aff (-1) 1 (by simp) (map_one _) (by simp) (by simp)
    · exact hconj_aff (-1) (-1) (by simp) (by simp) (by simp) (by simp)

theorem hexMap_midpoint_one :
    hexMap ⟨![1, -1 / 2, -1 / 2], by norm_num [mem_hexPlane_iff]⟩ = affineParam 0 ![-1, -1] := by
  rw [hexMap_eq_affineParam]; congr 1; ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [show 2 * Real.pi * Complex.I * ((-1 / 2 - 1 : ℝ) : ℂ) / 3 = -(Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

theorem hexMap_midpoint_two :
    hexMap ⟨![-1 / 2, 1, -1 / 2], by norm_num [mem_hexPlane_iff]⟩ = affineParam 0 ![-1, 1] := by
  rw [hexMap_eq_affineParam]; congr 1; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  · rw [show 2 * Real.pi * Complex.I * ((1 - (-1 / 2 : ℝ) : ℝ) : ℂ) / 3 = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  · rw [show 2 * Real.pi * Complex.I * ((-1 / 2 - (-1 / 2 : ℝ) : ℝ) : ℂ) / 3 = 0 by
      push_cast; ring, Complex.exp_zero]

theorem hexMap_midpoint_three :
    hexMap ⟨![-1 / 2, -1 / 2, 1], by norm_num [mem_hexPlane_iff]⟩ = affineParam 0 ![1, -1] := by
  rw [hexMap_eq_affineParam]; congr 1; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  · rw [show 2 * Real.pi * Complex.I * ((-1 / 2 - (-1 / 2 : ℝ) : ℝ) : ℂ) / 3 = 0 by
      push_cast; ring, Complex.exp_zero]
  · rw [show 2 * Real.pi * Complex.I * ((1 - (-1 / 2 : ℝ) : ℝ) : ℂ) / 3 = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]

/-- The loop `α₁₄ : Circle → beta147` given by `u ↦ [1 : 1 : u]`. -/
def alpha14 (u : Circle) : beta147 := torusHomeomorphBeta147 (1, u)

@[simp, grind =] theorem coe_alpha14 (u : Circle) :
    (alpha14 u : ComplexProjectiveSpace 2) = affineParam 0 ![1, (u : ℂ)] := rfl

@[fun_prop, continuity] theorem continuous_alpha14 : Continuous alpha14 :=
  torusHomeomorphBeta147.continuous.comp (continuous_const.prodMk continuous_id)

/-- The loop `α₁₄` corresponds under `hexMap` to the bisecting line `x₀ = x₁` in `hexPlane`. -/
theorem alpha14_eq_hexMap_line (t : ℝ) :
    (alpha14 (Circle.exp (-2 * Real.pi * t)) : ComplexProjectiveSpace 2) =
      hexMap ⟨![t, t, -2 * t], by simp only [mem_hexPlane_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring⟩ := by
  rw [coe_alpha14, hexMap_eq_affineParam]; congr 1; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Circle.coe_exp]
  · rw [show 2 * Real.pi * Complex.I * ((t - t : ℝ) : ℂ) / 3 = 0 by push_cast; ring,
      Complex.exp_zero]
  · congr 1; push_cast; ring

/-- The loop `α₁₄` viewed continuously in `beta14` via the inclusion `beta147 → beta14`. -/
def alpha14Loop : C(Circle, beta14) :=
  ⟨Set.inclusion beta147_subset_beta14 ∘ alpha14,
    (continuous_inclusion beta147_subset_beta14).comp continuous_alpha14⟩

@[simp, grind =] theorem coe_alpha14Loop_apply (u : Circle) :
    (alpha14Loop u : ComplexProjectiveSpace 2) = affineParam 0 ![1, (u : ℂ)] := rfl

/-- Explicit homotopy inside `beta14` contracting `alpha14Loop` to `[1 : 1 : 0]`. -/
def alpha14Homotopy :
    ContinuousMap.Homotopy alpha14Loop
      (ContinuousMap.const Circle (solidTorusHomeomorphBeta14 (⟨0, by simp⟩, 1))) where
  toFun p :=
    solidTorusHomeomorphBeta14
      (⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ), by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Circle.norm_coe, mul_one, abs_of_nonneg (sub_nonneg.2 p.1.2.2)]
        linarith [p.1.2.1]⟩,
       1)
  continuous_toFun := by
    refine solidTorusHomeomorphBeta14.continuous.comp (Continuous.prodMk ?_ continuous_const)
    exact Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd)) _
  map_zero_left u := Subtype.ext <| by simp
  map_one_left u := Subtype.ext <| by simp

/-- The loop `α₁₄` is nullhomotopic in the solid torus `beta14`. -/
theorem alpha14_nullhomotopic : ContinuousMap.Nullhomotopic alpha14Loop := ⟨_, ⟨alpha14Homotopy⟩⟩

theorem hexGen1_def : hexGen1 = ⟨![2, -1, -1], by norm_num [mem_hexPlane_iff]⟩ := rfl
theorem hexGen2_def : hexGen2 = ⟨![-1, 2, -1], by norm_num [mem_hexPlane_iff]⟩ := rfl
theorem hexGen3_def : hexGen3 = ⟨![-1, -1, 2], by norm_num [mem_hexPlane_iff]⟩ := rfl
theorem tauComplex_def : tauComplex = TauCeti.ComplexProjectiveSpace.conjHomeomorph 2 := rfl

end SymmetriesAndLoop

end

end Papers.arxiv_2205_00595.ComplexProjectiveTrisection
