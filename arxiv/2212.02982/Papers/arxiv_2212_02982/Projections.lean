module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Frolkina, "All projections of a
   typical Cantor set are Cantor sets", arXiv:2212.02982, https://arxiv.org/abs/2212.02982, DOI:
   https://doi.org/10.1016/j.topol.2020.107192. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.GeneralPosition
public import PaperLib.Topology.Grassmannian.GapMetric
public import Papers.arxiv_2212_02982.Defs

import PaperLib.Topology.Hyperspace.ConnectedLimits
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Oblique Projections, General Position, Grassmannian Continuity, and Finite Approximation

Geometric and analytic preliminaries for Olga Frolkina,
*All projections of a typical Cantor set are Cantor sets* (`arXiv:2212.02982v1`),
formalized under standard Lean axioms.

We establish the ambient continuous linear equivalence intertwining oblique and orthogonal
projections (Remark 1.7), develop general position for subsets of $\mathbb{R}^N$ including open
stability and fiber-cardinality bounds under orthogonal projection (Section 2), prove the
equivalence between convergence in `TauCeti.finiteGrassmannian` and Hausdorff convergence of
unit-sphere slices, establish joint continuity of orthogonal projection on compacta (Lemma 3.1),
and prove finite general-position Hausdorff approximation of compacta (Lemma 3.2).

## Main declarations

- **Oblique projections (Remark 1.7)**: `obliqueProj`, `obliqueProj_def`, `obliqueProj_mem`,
  `obliqueProj_apply_of_mem_left`, `obliqueProj_apply_of_mem_right`,
  `exists_continuousLinearEquiv_obliqueProj_eq_orthProj`.
- **General position and projection fibers**: `SetInGeneralPosition`, `setInGeneralPosition_def`,
  `setInGeneralPosition_iff`, `setInGeneralPosition_range_iff_of_injective`,
  `setInGeneralPosition_range_of_injective`, `setInGeneralPosition_coe_finset_iff`,
  `exists_pos_forall_inGeneralPosition_of_dist_lt`, `card_filter_orthProj_eq_le`,
  `card_filter_finset_orthProj_eq_le`.
- **Grassmannian sphere metric and Lemma 3.1**:
  `tendsto_grassmannian_iff_tendsto_hausdorffDist_sphere`, `hausdorffDist_orthProj_le`,
  `dist_orthProjCompacts_le`, `tendsto_hausdorffDist_orthProj_of_tendsto_grassmannian`,
  `tendsto_orthProjCompacts_of_tendsto_grassmannian`, `continuous_orthProjCompacts_grassmannian`.
- **Finite approximation (Lemma 3.2)**:
  `exists_finset_inGeneralPosition_hausdorffDist_lt`.

## Source correspondence

- `main.tex` (`arXiv:2212.02982v1`):
  - Section 1, Remark 1.7 (lines 379–391): `obliqueProj`,
    `exists_continuousLinearEquiv_obliqueProj_eq_orthProj`.
  - Section 2 (, lines 493–585): `SetInGeneralPosition`,
    `exists_pos_forall_inGeneralPosition_of_dist_lt`, `card_filter_orthProj_eq_le`,
    `card_filter_finset_orthProj_eq_le`,
    `tendsto_grassmannian_iff_tendsto_hausdorffDist_sphere`.
  - Section 3, Lemma 3.1 (, lines 591–615): `hausdorffDist_orthProj_le`,
    `dist_orthProjCompacts_le`, `tendsto_hausdorffDist_orthProj_of_tendsto_grassmannian`,
    `tendsto_orthProjCompacts_of_tendsto_grassmannian`, `continuous_orthProjCompacts_grassmannian`.
  - Section 3, Lemma 3.2 (, lines 693–705):
    `exists_finset_inGeneralPosition_hausdorffDist_lt`.
-/

public section

namespace Papers.arxiv_2212_02982

open Filter Function Metric Set TopologicalSpace Topology
open scoped NNReal Papers.arxiv_2212_02982

/-! ### 1. Oblique Projections and Orthogonal Equivalence -/

section ObliqueProj

/-- Continuous linear oblique projection of $\mathbb{R}^N$ onto $L_1$ parallel to a complementary
subspace $L_2$ ($\mathbb{R}^N = L_1 \oplus L_2$). -/
noncomputable def obliqueProj {N : ℕ}
    (L₁ L₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hCompl : IsCompl L₁ L₂) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (L₁.projection L₂ hCompl).toContinuousLinearMap

/-- Definitional unfolding of `obliqueProj`. -/
theorem obliqueProj_def {N : ℕ}
    (L₁ L₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hCompl : IsCompl L₁ L₂) :
    obliqueProj L₁ L₂ hCompl = (L₁.projection L₂ hCompl).toContinuousLinearMap := by
  unfold obliqueProj; rfl

/-- Every value of `obliqueProj L₁ L₂ hCompl` lies in $L_1$. -/
@[simp]
theorem obliqueProj_mem {N : ℕ}
    (L₁ L₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hCompl : IsCompl L₁ L₂)
    (x : EuclideanSpace ℝ (Fin N)) :
    obliqueProj L₁ L₂ hCompl x ∈ L₁ := by
  unfold obliqueProj
  exact Submodule.projection_apply_mem hCompl x

/-- `obliqueProj L₁ L₂ hCompl` acts as the identity on $L_1$. -/
theorem obliqueProj_apply_of_mem_left {N : ℕ}
    {L₁ L₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hCompl : IsCompl L₁ L₂)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ L₁) :
    obliqueProj L₁ L₂ hCompl x = x := by
  unfold obliqueProj
  exact Submodule.projection_apply_of_mem_left hCompl hx

/-- `obliqueProj L₁ L₂ hCompl` vanishes on $L_2$. -/
theorem obliqueProj_apply_of_mem_right {N : ℕ}
    {L₁ L₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hCompl : IsCompl L₁ L₂)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ L₂) :
    obliqueProj L₁ L₂ hCompl x = 0 := by
  unfold obliqueProj
  exact Submodule.projection_apply_of_mem_right hCompl hx

/-- Given complementary subspaces $\mathbb{R}^N = L_1 \oplus L_2$ and any subset
$X \subseteq \mathbb{R}^N$, there exists an ambient continuous linear equivalence
$e : \mathbb{R}^N \simeq_L \mathbb{R}^N$ intertwining the oblique projection onto $L_1$ along $L_2$
with the orthogonal projection onto $L_2^\perp$; consequently $p_{L_1 \parallel L_2}(X)$ and
$p_{L_2^\perp}(X)$ correspond under $e$ and are homeomorphic. -/
theorem exists_continuousLinearEquiv_obliqueProj_eq_orthProj {N : ℕ}
    (L₁ L₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hCompl : IsCompl L₁ L₂)
    (X : Set (EuclideanSpace ℝ (Fin N))) :
    ∃ e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N),
      (∀ x, e (obliqueProj L₁ L₂ hCompl x) = orthProj L₂ᗮ x) ∧
      e '' (obliqueProj L₁ L₂ hCompl '' X) = orthProj L₂ᗮ '' X ∧
      Nonempty ((obliqueProj L₁ L₂ hCompl '' X) ≃ₜ (orthProj L₂ᗮ '' X)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hsub_mem_L₂ : ∀ x : E, x - L₁.projection L₂ hCompl x ∈ L₂ := fun x ↦ by
    rw [← Submodule.projection_apply_eq_zero_iff hCompl, map_sub,
      Submodule.projection_apply_of_mem_left hCompl (Submodule.projection_apply_mem hCompl x),
      sub_self]
  let φ : L₁ ≃ₗ[ℝ] L₂ᗮ :=
    { toFun := fun u ↦ L₂ᗮ.orthogonalProjectionOnto (u : E)
      map_add' := fun u v ↦ map_add _ _ _
      map_smul' := fun r u ↦ map_smul _ _ _
      invFun := fun w ↦ L₁.projectionOnto L₂ hCompl (w : E)
      left_inv := fun u ↦ by
        ext1
        change L₁.projection L₂ hCompl (orthProj L₂ᗮ (u : E)) = (u : E)
        have hdiff : (u : E) - orthProj L₂ᗮ (u : E) ∈ L₂ := by
          have hmem : (u : E) - L₂ᗮ.starProjection (u : E) ∈ L₂ᗮᗮ :=
            Submodule.sub_starProjection_mem_orthogonal (u : E)
          rwa [Submodule.orthogonal_orthogonal] at hmem
        have hz : L₁.projection L₂ hCompl ((u : E) - orthProj L₂ᗮ (u : E)) = 0 :=
          Submodule.projection_apply_of_mem_right hCompl hdiff
        rw [map_sub, Submodule.projection_apply_of_mem_left hCompl u.2, sub_eq_zero] at hz
        exact hz.symm
      right_inv := fun w ↦ by
        ext1
        change orthProj L₂ᗮ (L₁.projection L₂ hCompl (w : E)) = (w : E)
        have hdiff : (w : E) - L₁.projection L₂ hCompl (w : E) ∈ L₂ᗮᗮ := by
          rw [Submodule.orthogonal_orthogonal]; exact hsub_mem_L₂ (w : E)
        have hz : L₂ᗮ.starProjection ((w : E) - L₁.projection L₂ hCompl (w : E)) = 0 := by
          rw [Submodule.starProjection_apply_eq_zero_iff]; exact hdiff
        rw [map_sub, Submodule.starProjection_eq_self_iff.mpr w.2, sub_eq_zero] at hz
        exact hz.symm }
  let e_lin : E ≃ₗ[ℝ] E :=
    (Submodule.prodEquivOfIsCompl L₁ L₂ hCompl).symm.trans
      ((φ.prodCongr (LinearEquiv.refl ℝ L₂)).trans
        (Submodule.prodEquivOfIsCompl L₂ᗮ L₂ L₂.isCompl_orthogonal.symm))
  let e : E ≃L[ℝ] E := e_lin.toContinuousLinearEquiv
  have hinter : ∀ x : E, e (obliqueProj L₁ L₂ hCompl x) = orthProj L₂ᗮ x := fun x ↦ by
    let u : L₁ := ⟨obliqueProj L₁ L₂ hCompl x, obliqueProj_mem L₁ L₂ hCompl x⟩
    have he_u : e (u : E) = orthProj L₂ᗮ (u : E) := by
      change e_lin (u : E) = orthProj L₂ᗮ (u : E)
      simp [e_lin, φ]
    rw [he_u]
    have hdiff : x - (u : E) ∈ L₂ᗮᗮ := by
      rw [Submodule.orthogonal_orthogonal]; exact hsub_mem_L₂ x
    have hz : L₂ᗮ.starProjection (x - (u : E)) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]; exact hdiff
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  have himg : e '' (obliqueProj L₁ L₂ hCompl '' X) = orthProj L₂ᗮ '' X := by
    rw [← Set.image_comp]; exact congrArg (· '' X) (funext hinter)
  exact ⟨e, hinter, himg,
    ⟨(e.toHomeomorph.image (obliqueProj L₁ L₂ hCompl '' X)).trans (Homeomorph.setCongr himg)⟩⟩

end ObliqueProj

/-! ### 2. General Position, Open Stability, and Projection Fiber Cardinality -/

section GeneralPosition

/-- A subset $A \subseteq \mathbb{R}^N$ is in *general position* if its canonical inclusion
$A \hookrightarrow \mathbb{R}^N$ satisfies `EuclideanSpace.InGeneralPosition`, i.e., every finite
subset of $A$ of cardinality at most $N + 1$ is affinely independent over $\mathbb{R}$. -/
def SetInGeneralPosition {N : ℕ} (A : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  EuclideanSpace.InGeneralPosition (fun x : A ↦ (x : EuclideanSpace ℝ (Fin N)))

/-- Definitional unfolding of `SetInGeneralPosition`. -/
theorem setInGeneralPosition_def {N : ℕ} (A : Set (EuclideanSpace ℝ (Fin N))) :
    SetInGeneralPosition A =
      EuclideanSpace.InGeneralPosition (fun x : A ↦ (x : EuclideanSpace ℝ (Fin N))) := by
  unfold SetInGeneralPosition; rfl

/-- Logical characterization of `SetInGeneralPosition` via `EuclideanSpace.InGeneralPosition`. -/
@[simp, grind =]
theorem setInGeneralPosition_iff {N : ℕ} {A : Set (EuclideanSpace ℝ (Fin N))} :
    SetInGeneralPosition A ↔
      EuclideanSpace.InGeneralPosition (fun x : A ↦ (x : EuclideanSpace ℝ (Fin N))) := by
  unfold SetInGeneralPosition; rfl

/-- For an injective family $p : \iota \to \mathbb{R}^N$, the range of $p$ is in general position
as a set if and only if $p$ is in general position as an indexed family. -/
theorem setInGeneralPosition_range_iff_of_injective {N : ℕ} {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin N)} (hinj : Function.Injective p) :
    SetInGeneralPosition (Set.range p) ↔ EuclideanSpace.InGeneralPosition p := by
  rw [setInGeneralPosition_iff,
    ← EuclideanSpace.inGeneralPosition_comp_equiv_iff (Equiv.ofInjective p hinj)]
  rfl

/-- If an injective family $p : \iota \to \mathbb{R}^N$ is in general position, then its range
`Set.range p` satisfies `SetInGeneralPosition`. -/
theorem setInGeneralPosition_range_of_injective {N : ℕ} {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin N)}
    (hp : EuclideanSpace.InGeneralPosition p) (hinj : Function.Injective p) :
    SetInGeneralPosition (Set.range p) :=
  (setInGeneralPosition_range_iff_of_injective hinj).mpr hp

/-- Characterization of `SetInGeneralPosition` on the coercion of a finite set
$A \subseteq \mathbb{R}^N$ in terms of finite subsets $B \subseteq A$ of cardinality at most
$N + 1$. -/
theorem setInGeneralPosition_coe_finset_iff {N : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin N))} :
    SetInGeneralPosition (A : Set (EuclideanSpace ℝ (Fin N))) ↔
      ∀ B : Finset (EuclideanSpace ℝ (Fin N)), B ⊆ A → B.card ≤ N + 1 →
        AffineIndependent ℝ (fun x : B ↦ (x : EuclideanSpace ℝ (Fin N))) := by
  rw [setInGeneralPosition_iff, EuclideanSpace.inGeneralPosition_iff]
  constructor
  · intro hA B hBA hBcard
    let emb : B ↪ (A : Set (EuclideanSpace ℝ (Fin N))) :=
      ⟨fun x ↦ ⟨x.1, hBA x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let s : Finset (A : Set (EuclideanSpace ℝ (Fin N))) := B.attach.map emb
    have hs_card : s.card ≤ N + 1 := by
      simpa [s, Finset.card_map, Finset.card_attach] using hBcard
    let emb' : B ↪ s :=
      ⟨fun x ↦ ⟨emb x, Finset.mem_map.mpr ⟨x, Finset.mem_attach B x, rfl⟩⟩,
        fun _ _ h ↦ emb.injective (Subtype.mk.inj h)⟩
    exact (hA s hs_card).comp_embedding emb'
  · intro h s hs_card
    let B : Finset (EuclideanSpace ℝ (Fin N)) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hBA : B ⊆ A := fun x hx ↦ by
      obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp hx; exact z.2
    have hBcard : B.card ≤ N + 1 := by simpa [B, Finset.card_map] using hs_card
    let emb : s ↪ B :=
      ⟨fun z ↦ ⟨z.1.1, Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
    exact (h B hBA hBcard).comp_embedding emb

/-- Open stability of general position for finite point configurations: for any finite family
$p : \iota \to \mathbb{R}^N$ in general position, there exists $\varepsilon > 0$ such that every
perturbation $q : \iota \to \mathbb{R}^N$ satisfying $\max_i d(q_i, p_i) < \varepsilon$ remains in
general position. -/
theorem exists_pos_forall_inGeneralPosition_of_dist_lt {N : ℕ} {ι : Type*} [Finite ι]
    {p : ι → EuclideanSpace ℝ (Fin N)} (hp : EuclideanSpace.InGeneralPosition p) :
    ∃ ε > 0, ∀ q : ι → EuclideanSpace ℝ (Fin N),
      (∀ i, dist (q i) (p i) < ε) → EuclideanSpace.InGeneralPosition q := by
  cases nonempty_fintype ι
  let E := EuclideanSpace ℝ (Fin N)
  have hopen : IsOpen {q : ι → E | EuclideanSpace.InGeneralPosition q} := by
    have heq : {q : ι → E | EuclideanSpace.InGeneralPosition q} =
        ⋂ s : Finset ι,
          {q : ι → E | s.card ≤ N + 1 → AffineIndependent ℝ (fun j : s ↦ q j.1)} := by
      ext q; simp [EuclideanSpace.inGeneralPosition_iff]
    rw [heq]
    refine isOpen_iInter_of_finite fun s : Finset ι ↦ ?_
    by_cases hs : s.card ≤ N + 1
    · have hcont : Continuous (fun (q : ι → E) (j : s) ↦ q j.1) := by fun_prop
      simpa [hs] using isOpen_setOfPred_affineIndependent.preimage hcont
    · simp [hs]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hp
  exact ⟨ε, hε, fun q hq ↦ hball ((dist_pi_lt_iff hε).mpr hq)⟩

/-- Along any orthogonal projection onto a nonzero subspace $L \subseteq \mathbb{R}^N$, every fiber
over a point $y \in \mathbb{R}^N$ contains at most $N$ indices of a finite family in general
position. -/
theorem card_filter_orthProj_eq_le {N : ℕ} {ι : Type*} [Fintype ι]
    {p : ι → EuclideanSpace ℝ (Fin N)} (hp : EuclideanSpace.InGeneralPosition p)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL : L ≠ ⊥)
    (y : EuclideanSpace ℝ (Fin N)) :
    (Finset.univ.filter fun i : ι ↦ orthProj L (p i) = y).card ≤ N := by
  by_contra hlt
  have hge : N + 1 ≤ (Finset.univ.filter fun i : ι ↦ orthProj L (p i) = y).card :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hge
  have haff : AffineIndependent ℝ (fun j : s ↦ p j.1) := hp s hs_card.le
  have hs_ne : Nonempty s := (Finset.card_pos.mp (by omega : 0 < s.card)).to_subtype
  have hfin_span : Module.finrank ℝ (vectorSpan ℝ (Set.range fun j : s ↦ p j.1)) = N :=
    haff.finrank_vectorSpan (by simpa using hs_card)
  have hspan_le : vectorSpan ℝ (Set.range fun j : s ↦ p j.1) ≤ Lᗮ := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ (fun j : s ↦ p j.1) hs_ne.some,
      Submodule.span_le]
    rintro v ⟨j, rfl⟩
    dsimp only
    have hj : orthProj L (p j.1) = y := (Finset.mem_filter.mp (hs_sub j.2)).2
    have h0 : orthProj L (p hs_ne.some.1) = y := (Finset.mem_filter.mp (hs_sub hs_ne.some.2)).2
    rw [vsub_eq_sub, SetLike.mem_coe, ← Submodule.starProjection_apply_eq_zero_iff]
    change orthProj L (p j.1 - p hs_ne.some.1) = 0
    rw [map_sub, hj, h0, sub_self]
  have hN_le : N ≤ Module.finrank ℝ Lᗮ :=
    hfin_span.symm.trans_le (Submodule.finrank_mono hspan_le)
  have hsum : Module.finrank ℝ L + Module.finrank ℝ Lᗮ = N := by
    simpa [finrank_euclideanSpace_fin] using L.finrank_add_finrank_orthogonal
  exact hL (Submodule.finrank_eq_zero.mp (by omega : Module.finrank ℝ L = 0))

/-- `Finset` variant of `card_filter_orthProj_eq_le`: for any finite set
$A \subseteq \mathbb{R}^N$ in general position and any nonzero subspace $L \subseteq \mathbb{R}^N$,
at most $N$ points of $A$ map to any given point $y \in \mathbb{R}^N$ under `orthProj L`. -/
theorem card_filter_finset_orthProj_eq_le {N : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin N))}
    (hA : SetInGeneralPosition (A : Set (EuclideanSpace ℝ (Fin N))))
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL : L ≠ ⊥)
    (y : EuclideanSpace ℝ (Fin N)) :
    (A.filter fun x ↦ orthProj L x = y).card ≤ N := by
  have heq : (A.filter fun x ↦ orthProj L x = y) =
      (Finset.univ.filter fun x : A ↦ orthProj L x.1 = y).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨hzA, hzy⟩ ↦ ⟨z, hzA, hzy, rfl⟩, fun ⟨_, hwA, hwy, rfl⟩ ↦ ⟨hwA, hwy⟩⟩
  rw [heq, Finset.card_map]
  exact card_filter_orthProj_eq_le (setInGeneralPosition_iff.mp hA) hL y

end GeneralPosition

/-! ### 3. Grassmannian Sphere-Hausdorff Bridge and Lemma 3.1 -/

section GrassmannianAndProjections

private lemma subspace_inter_sphere_nonempty {N ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (V : TauCeti.finiteGrassmannian ℝ ℓ N) :
    ((V.toEuclidean : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.sphere 0 1).Nonempty := by
  have hne_bot : V.toEuclidean ≠ ⊥ := fun hbot ↦ by
    have hfin := V.finrank_toEuclidean; rw [hbot, finrank_bot] at hfin; omega
  obtain ⟨v, hvV, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, V.toEuclidean.smul_mem ‖v‖⁻¹ hvV, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos,
    inv_mul_cancel₀ hv_pos.ne']

private lemma gapDist_le_hausdorffDist_sphere {N ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (V W : TauCeti.finiteGrassmannian ℝ ℓ N) :
    TauCeti.finiteGrassmannian.gapDist V W ≤
      Metric.hausdorffDist
        ((V.toEuclidean : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.sphere 0 1)
        ((W.toEuclidean : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.sphere 0 1) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1
  let SV : Set (EuclideanSpace ℝ (Fin N)) := (V.toEuclidean : Set _) ∩ S
  let SW : Set (EuclideanSpace ℝ (Fin N)) := (W.toEuclidean : Set _) ∩ S
  have hSW_ne : SW.Nonempty := subspace_inter_sphere_nonempty hℓ W
  have hfin : Metric.hausdorffEDist SV SW ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (subspace_inter_sphere_nonempty hℓ V) hSW_ne
      (isBounded_sphere.subset inter_subset_right) (isBounded_sphere.subset inter_subset_right)
  rw [TauCeti.finiteGrassmannian.gapDist_eq_directedProjectionGap,
    Submodule.directedProjectionGap_le_iff _ _ Metric.hausdorffDist_nonneg]
  intro u huV
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u₀ : EuclideanSpace ℝ (Fin N) := ‖u‖⁻¹ • u
    have hu₀_SV : u₀ ∈ SV := ⟨V.toEuclidean.smul_mem ‖u‖⁻¹ huV, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos,
        inv_mul_cancel₀ hu_pos.ne']⟩
    have hu₀_orth_le : ‖W.toEuclideanᗮ.starProjection u₀‖ ≤ Metric.hausdorffDist SV SW :=
      calc
        ‖W.toEuclideanᗮ.starProjection u₀‖
            = dist u₀ (W.toEuclidean.starProjection u₀) := by
              rw [Submodule.starProjection_orthogonal_val, dist_eq_norm]
        _ = Metric.infDist u₀ (W.toEuclidean : Set _) :=
              W.toEuclidean.dist_starProjection_eq_infDist u₀
        _ ≤ Metric.infDist u₀ SW := Metric.infDist_le_infDist_of_subset inter_subset_left hSW_ne
        _ ≤ Metric.hausdorffDist SV SW := Metric.infDist_le_hausdorffDist_of_mem hu₀_SV hfin
    have hscale : W.toEuclideanᗮ.starProjection u = ‖u‖ • W.toEuclideanᗮ.starProjection u₀ := by
      simp [u₀, map_smul, smul_inv_smul₀ hu_pos.ne']
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hu₀_orth_le hu_pos.le

private lemma dist_sphere_proj_le_two_mul_gapDist {N ℓ : ℕ}
    {V W : TauCeti.finiteGrassmannian ℝ ℓ N}
    (hgap : TauCeti.finiteGrassmannian.gapDist V W < 1 / 2)
    {u : EuclideanSpace ℝ (Fin N)}
    (hu : u ∈ (V.toEuclidean : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.sphere 0 1) :
    ∃ w ∈ (W.toEuclidean : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.sphere 0 1,
      dist u w ≤ 2 * TauCeti.finiteGrassmannian.gapDist V W := by
  rcases hu with ⟨huV, huS⟩
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp huS
  let y : EuclideanSpace ℝ (Fin N) := W.toEuclidean.starProjection u
  have huy_le : ‖u - y‖ ≤ TauCeti.finiteGrassmannian.gapDist V W := by
    have heq : u - y =
        (TauCeti.finiteGrassmannian.starProjectionMap V -
          TauCeti.finiteGrassmannian.starProjectionMap W) u := by
      rw [sub_apply, TauCeti.finiteGrassmannian.starProjectionMap_def,
        TauCeti.finiteGrassmannian.starProjectionMap_def,
        Submodule.starProjection_eq_self_iff.mpr huV]
    rw [heq, TauCeti.finiteGrassmannian.gapDist_eq_norm_sub]
    simpa [hu_norm] using ContinuousLinearMap.le_opNorm
      (TauCeti.finiteGrassmannian.starProjectionMap V -
        TauCeti.finiteGrassmannian.starProjectionMap W) u
  have hy_pos : 0 < ‖y‖ := by linarith [norm_sub_norm_le u y]
  let w : EuclideanSpace ℝ (Fin N) := ‖y‖⁻¹ • y
  have hw_mem : w ∈ (W.toEuclidean : Set _) ∩ Metric.sphere 0 1 :=
    ⟨W.toEuclidean.smul_mem ‖y‖⁻¹ (W.toEuclidean.starProjection_apply_mem u), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos,
        inv_mul_cancel₀ hy_pos.ne']⟩
  have hyw_le : ‖y - w‖ ≤ ‖u - y‖ := by
    have hdiff : y - w = (1 - ‖y‖⁻¹) • y := by simp [w, sub_smul]
    have hval : |1 - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - 1| := by
      rw [← abs_of_pos hy_pos, ← abs_mul, abs_of_pos hy_pos, sub_mul, one_mul,
        inv_mul_cancel₀ hy_pos.ne']
    rw [hdiff, norm_smul, Real.norm_eq_abs, hval, ← hu_norm]
    exact (abs_norm_sub_norm_le y u).trans_eq (norm_sub_rev y u)
  refine ⟨w, hw_mem, ?_⟩
  rw [dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub u y w]

private lemma hausdorffDist_sphere_le_four_mul_gapDist {N ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (V W : TauCeti.finiteGrassmannian ℝ ℓ N) :
    Metric.hausdorffDist
        ((V.toEuclidean : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.sphere 0 1)
        ((W.toEuclidean : Set (EuclideanSpace ℝ (Fin N))) ∩ Metric.sphere 0 1) ≤
      4 * TauCeti.finiteGrassmannian.gapDist V W := by
  let g := TauCeti.finiteGrassmannian.gapDist V W
  have hg_nonneg : 0 ≤ g := TauCeti.finiteGrassmannian.gapDist_nonneg V W
  by_cases hgap : g < 1 / 2
  · refine (Metric.hausdorffDist_le_of_mem_dist (by positivity : 0 ≤ 2 * g) ?_ ?_).trans
      (by linarith)
    · exact fun u hu ↦ dist_sphere_proj_le_two_mul_gapDist hgap hu
    · intro w hw
      have hgap' : TauCeti.finiteGrassmannian.gapDist W V < 1 / 2 := by
        rwa [TauCeti.finiteGrassmannian.gapDist_comm]
      obtain ⟨u, hu, hwu⟩ := dist_sphere_proj_le_two_mul_gapDist hgap' hw
      rw [TauCeti.finiteGrassmannian.gapDist_comm] at hwu
      exact ⟨u, hu, hwu⟩
  · have hge : 1 / 2 ≤ g := not_lt.mp hgap
    obtain ⟨v₀, hv₀⟩ := subspace_inter_sphere_nonempty hℓ V
    obtain ⟨w₀, hw₀⟩ := subspace_inter_sphere_nonempty hℓ W
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity : 0 ≤ 4 * g) ?_ ?_
    · intro u hu
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu.2
      have hw1 : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀.2
      refine ⟨w₀, hw₀, ?_⟩
      rw [dist_eq_norm]; linarith [norm_sub_le u w₀]
    · intro w hw
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw.2
      have hv1 : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀.2
      refine ⟨v₀, hv₀, ?_⟩
      rw [dist_eq_norm]; linarith [norm_sub_le w v₀]

/-- For $\ell \ge 1$, convergence $L_i \to L_0$ in the Grassmannian
`TauCeti.finiteGrassmannian ℝ ℓ N` is equivalent to convergence to $0$ of the Hausdorff distance
$d_H(L_i \cap S, L_0 \cap S)$ between their intersections with the unit sphere $S \subseteq
\mathbb{R}^N$. -/
theorem tendsto_grassmannian_iff_tendsto_hausdorffDist_sphere {N ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ι : Type*} {l : Filter ι}
    {L : ι → TauCeti.finiteGrassmannian ℝ ℓ N}
    {L₀ : TauCeti.finiteGrassmannian ℝ ℓ N} :
    Filter.Tendsto L l (𝓝 L₀) ↔
      Filter.Tendsto
        (fun i ↦ Metric.hausdorffDist
          ((L i).toEuclidean ∩ Metric.sphere 0 1 : Set (EuclideanSpace ℝ (Fin N)))
          (L₀.toEuclidean ∩ Metric.sphere 0 1 : Set (EuclideanSpace ℝ (Fin N))))
        l (𝓝 0) := by
  have hgap_iff : Filter.Tendsto L l (𝓝 L₀) ↔
      Filter.Tendsto (fun i ↦ TauCeti.finiteGrassmannian.gapDist (L i) L₀) l (𝓝 0) := by
    rw [(TauCeti.finiteGrassmannian.withGapHomeomorph
      (𝕜 := ℝ) (r := ℓ) (N := N)).symm.isInducing.tendsto_nhds_iff,
      tendsto_iff_dist_tendsto_zero]
    simp only [Function.comp_def, TauCeti.finiteGrassmannian.withGapHomeomorph_symm_apply,
      TauCeti.finiteGrassmannian.dist_toWithGap]
  rw [hgap_iff]
  refine ⟨fun hgap ↦ ?_, fun hhd ↦ ?_⟩
  · have h4 : Filter.Tendsto (fun i ↦ 4 * TauCeti.finiteGrassmannian.gapDist (L i) L₀) l (𝓝 0) := by
      simpa using hgap.const_mul 4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun _ ↦ Metric.hausdorffDist_nonneg)
      (fun i ↦ hausdorffDist_sphere_le_four_mul_gapDist hℓ (L i) L₀)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhd
      (fun i ↦ TauCeti.finiteGrassmannian.gapDist_nonneg (L i) L₀)
      (fun i ↦ gapDist_le_hausdorffDist_sphere hℓ (L i) L₀)

/-- Orthogonal projection onto any linear subspace $L \subseteq \mathbb{R}^N$ is $1$-Lipschitz
with respect to the Hausdorff distance on nonempty compact subsets of $\mathbb{R}^N$. -/
theorem hausdorffDist_orthProj_le {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    {X Y : Set (EuclideanSpace ℝ (Fin N))}
    (hX : IsCompact X) (hXne : X.Nonempty) (hY : IsCompact Y) (hYne : Y.Nonempty) :
    Metric.hausdorffDist (orthProj L '' X) (orthProj L '' Y) ≤
      Metric.hausdorffDist X Y := by
  have hfin : Metric.hausdorffEDist X Y ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hXne hYne hX.isBounded hY.isBounded
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r : ℝ := Metric.hausdorffDist X Y + ε
  have hr_nonneg : 0 ≤ r := add_nonneg Metric.hausdorffDist_nonneg hε.le
  have hXY_lt : Metric.hausdorffDist X Y < r := lt_add_of_pos_right _ hε
  refine Metric.hausdorffDist_le_of_mem_dist hr_nonneg ?_ ?_
  · rintro _ ⟨x, hxX, rfl⟩
    obtain ⟨y, hyY, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hxX hXY_lt hfin
    exact ⟨orthProj L y, mem_image_of_mem _ hyY, (dist_orthProj_le L x y).trans hxy.le⟩
  · rintro _ ⟨y, hyY, rfl⟩
    obtain ⟨x, hxX, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hyY hXY_lt hfin
    refine ⟨orthProj L x, mem_image_of_mem _ hxX, ?_⟩
    rw [dist_comm]; exact (dist_orthProj_le L x y).trans hxy.le

/-- `orthProjCompacts L` is $1$-Lipschitz on `NonemptyCompacts (EuclideanSpace ℝ (Fin N))`. -/
theorem dist_orthProjCompacts_le {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (X Y : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :
    dist (orthProjCompacts L X) (orthProjCompacts L Y) ≤ dist X Y := by
  simpa only [TopologicalSpace.NonemptyCompacts.dist_eq, coe_orthProjCompacts] using
    hausdorffDist_orthProj_le L X.isCompact X.nonempty Y.isCompact Y.nonempty

/-- If $L_i \to L_0$ in `TauCeti.finiteGrassmannian ℝ ℓ N`, then for every nonempty compact subset
$X \subseteq \mathbb{R}^N$, the Hausdorff distance $d_H(p_{L_i}(X), p_{L_0}(X))$ converges to $0$.
-/
theorem tendsto_hausdorffDist_orthProj_of_tendsto_grassmannian {N ℓ : ℕ}
    {ι : Type*} {l : Filter ι}
    {L : ι → TauCeti.finiteGrassmannian ℝ ℓ N}
    {L₀ : TauCeti.finiteGrassmannian ℝ ℓ N}
    (hL : Filter.Tendsto L l (𝓝 L₀))
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsCompact X) (hXne : X.Nonempty) :
    Filter.Tendsto
      (fun i ↦ Metric.hausdorffDist
        (orthProj (L i).toEuclidean '' X) (orthProj L₀.toEuclidean '' X))
      l (𝓝 0) := by
  obtain ⟨x₀, -, hmax⟩ := hX.exists_isMaxOn hXne continuous_norm.continuousOn
  let M : ℝ := ‖x₀‖
  have hgap : Filter.Tendsto (fun i ↦ TauCeti.finiteGrassmannian.gapDist (L i) L₀) l (𝓝 0) := by
    have hcont : Continuous (fun V : TauCeti.finiteGrassmannian ℝ ℓ N ↦
        TauCeti.finiteGrassmannian.gapDist V L₀) :=
      TauCeti.finiteGrassmannian.continuous_gapDist.comp (continuous_id.prodMk continuous_const)
    simpa [Function.comp_def, TauCeti.finiteGrassmannian.gapDist_self] using
      hcont.continuousAt.tendsto.comp hL
  have hmul : Filter.Tendsto
      (fun i ↦ TauCeti.finiteGrassmannian.gapDist (L i) L₀ * M) l (𝓝 0) := by
    simpa using hgap.mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ ↦ Metric.hausdorffDist_nonneg) fun i ↦ ?_
  have hpt : ∀ x ∈ X, dist (orthProj (L i).toEuclidean x) (orthProj L₀.toEuclidean x) ≤
      TauCeti.finiteGrassmannian.gapDist (L i) L₀ * M := fun x hxX ↦ by
    rw [dist_eq_norm]
    have hsub : orthProj (L i).toEuclidean x - orthProj L₀.toEuclidean x =
        (TauCeti.finiteGrassmannian.starProjectionMap (L i) -
          TauCeti.finiteGrassmannian.starProjectionMap L₀) x := by
      rw [sub_apply, TauCeti.finiteGrassmannian.starProjectionMap_def,
        TauCeti.finiteGrassmannian.starProjectionMap_def]
    rw [hsub]
    calc
      ‖(TauCeti.finiteGrassmannian.starProjectionMap (L i) -
          TauCeti.finiteGrassmannian.starProjectionMap L₀) x‖
          ≤ TauCeti.finiteGrassmannian.gapDist (L i) L₀ * ‖x‖ := by
            rw [TauCeti.finiteGrassmannian.gapDist_eq_norm_sub]
            exact ContinuousLinearMap.le_opNorm _ x
      _ ≤ TauCeti.finiteGrassmannian.gapDist (L i) L₀ * M :=
            mul_le_mul_of_nonneg_left (hmax hxX)
              (TauCeti.finiteGrassmannian.gapDist_nonneg (L i) L₀)
  refine Metric.hausdorffDist_le_of_mem_dist
    (mul_nonneg (TauCeti.finiteGrassmannian.gapDist_nonneg (L i) L₀) (norm_nonneg x₀)) ?_ ?_
  · rintro _ ⟨x, hxX, rfl⟩
    exact ⟨orthProj L₀.toEuclidean x, mem_image_of_mem _ hxX, hpt x hxX⟩
  · rintro _ ⟨x, hxX, rfl⟩
    refine ⟨orthProj (L i).toEuclidean x, mem_image_of_mem _ hxX, ?_⟩
    rw [dist_comm]; exact hpt x hxX

/-- If $L_i \to L_0$ in `TauCeti.finiteGrassmannian ℝ ℓ N`, then `orthProjCompacts (L_i) X`
converges to `orthProjCompacts L_0 X` in `NonemptyCompacts (EuclideanSpace ℝ (Fin N))`. -/
theorem tendsto_orthProjCompacts_of_tendsto_grassmannian {N ℓ : ℕ}
    {ι : Type*} {l : Filter ι}
    {L : ι → TauCeti.finiteGrassmannian ℝ ℓ N}
    {L₀ : TauCeti.finiteGrassmannian ℝ ℓ N}
    (hL : Filter.Tendsto L l (𝓝 L₀))
    (X : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :
    Filter.Tendsto (fun i ↦ orthProjCompacts (L i).toEuclidean X) l
      (𝓝 (orthProjCompacts L₀.toEuclidean X)) := by
  rw [TopologicalSpace.NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist]
  simpa only [coe_orthProjCompacts] using
    tendsto_hausdorffDist_orthProj_of_tendsto_grassmannian hL X.isCompact X.nonempty

/-- Joint continuity of `(X, L) ↦ orthProjCompacts L.toEuclidean X` on
`NonemptyCompacts (EuclideanSpace ℝ (Fin N)) × TauCeti.finiteGrassmannian ℝ ℓ N`. -/
@[fun_prop]
theorem continuous_orthProjCompacts_grassmannian (N ℓ : ℕ) :
    Continuous
      (fun p : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) ×
          TauCeti.finiteGrassmannian ℝ ℓ N ↦
        orthProjCompacts p.2.toEuclidean p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨X₀, L₀⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Filter.Tendsto
      (fun p : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) ×
          TauCeti.finiteGrassmannian ℝ ℓ N ↦ dist p.1 X₀)
      (𝓝 (X₀, L₀)) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp continuous_fst.continuousAt
  have h2 : Filter.Tendsto
      (fun p : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) ×
          TauCeti.finiteGrassmannian ℝ ℓ N ↦
        dist (orthProjCompacts p.2.toEuclidean X₀) (orthProjCompacts L₀.toEuclidean X₀))
      (𝓝 (X₀, L₀)) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp
      (tendsto_orthProjCompacts_of_tendsto_grassmannian continuous_snd.continuousAt X₀)
  have hsum : Filter.Tendsto
      (fun p : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) ×
          TauCeti.finiteGrassmannian ℝ ℓ N ↦
        dist p.1 X₀ +
          dist (orthProjCompacts p.2.toEuclidean X₀) (orthProjCompacts L₀.toEuclidean X₀))
      (𝓝 (X₀, L₀)) (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ dist_nonneg) fun p ↦ ?_
  linarith [dist_triangle (orthProjCompacts p.2.toEuclidean p.1)
    (orthProjCompacts p.2.toEuclidean X₀) (orthProjCompacts L₀.toEuclidean X₀),
    dist_orthProjCompacts_le p.2.toEuclidean p.1 X₀]

end GrassmannianAndProjections

/-! ### 4. Finite General-Position Hausdorff Approximation (Lemma 3.2) -/

section FiniteApproximation

/-- For $N \ge 1$, every nonempty compact subset $K \subseteq \mathbb{R}^N$ and every
$\varepsilon > 0$ admit a nonempty finite subset $A \subseteq \mathbb{R}^N$ of cardinality at
least $N + 1$ in general position satisfying $d_H(K, A) < \varepsilon$. -/
theorem exists_finset_inGeneralPosition_hausdorffDist_lt {N : ℕ} (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 < ε)
    (K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin N)),
      A.Nonempty ∧ N + 1 ≤ A.card ∧
        SetInGeneralPosition (A : Set (EuclideanSpace ℝ (Fin N))) ∧
        Metric.hausdorffDist (K : Set (EuclideanSpace ℝ (Fin N)))
          (A : Set (EuclideanSpace ℝ (Fin N))) < ε := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨F₀_set, hF₀_sub, hF₀_fin, hF₀_cov⟩ := K.isCompact.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball (x := x) (ε := ε / 3))
    (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (by positivity)⟩)
  lift F₀_set to Finset E using hF₀_fin
  obtain ⟨x₀, hx₀K⟩ := K.nonempty
  let ι := F₀_set ⊕ Fin (N + 1)
  let p₀ : ι → E := Sum.elim Subtype.val (fun _ ↦ x₀)
  have hp₀_mem : ∀ i : ι, p₀ i ∈ (K : Set E) := by
    rintro (x | _)
    · exact hF₀_sub x.2
    · exact hx₀K
  obtain ⟨p, hp_gp, hp_dist⟩ :=
    EuclideanSpace.exists_inGeneralPosition_dist_lt p₀ (by positivity : 0 < ε / 3)
  have hinj : Function.Injective p := hp_gp.injective hN
  let A : Finset E := Finset.univ.image p
  have hA_coe : (A : Set E) = Set.range p := by simp [A]
  refine ⟨A, ⟨p (Sum.inr ⟨0, Nat.succ_pos N⟩), Finset.mem_image_of_mem p (Finset.mem_univ _)⟩,
    ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_fin]
    omega
  · rw [hA_coe]; exact setInGeneralPosition_range_of_injective hp_gp hinj
  · rw [hA_coe]
    have hhd_le : Metric.hausdorffDist (K : Set E) (Set.range p) ≤ 2 * ε / 3 := by
      refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
      · intro z hzK
        obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hF₀_cov hzK)
        let i : ι := Sum.inl ⟨x, hxF⟩
        have hzx_lt : dist z (p₀ i) < ε / 3 := Metric.mem_ball.mp hzx
        have hpi_lt : dist (p₀ i) (p i) < ε / 3 := by rw [dist_comm]; exact hp_dist i
        exact ⟨p i, mem_range_self i, by linarith [dist_triangle z (p₀ i) (p i)]⟩
      · rintro _ ⟨i, rfl⟩
        exact ⟨p₀ i, hp₀_mem i, by linarith [hp_dist i]⟩
    linarith

end FiniteApproximation

end Papers.arxiv_2212_02982
