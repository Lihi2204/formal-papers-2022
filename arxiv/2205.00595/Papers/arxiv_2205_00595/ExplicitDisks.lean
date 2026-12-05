module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v1),
https://arxiv.org/abs/2205.00595v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.SmoothTrisection
public import Papers.arxiv_2205_00595.ComplexSubdivision
public import Papers.arxiv_2205_00595.FlatTorusIsometry

/-!
# Realized Pieces and Bounding Disks $D_{14}', D_{14}'', \Delta_{14}', \Delta_{14}''$

Formalization of Section 6 (part 1, `CP2paper.tex` lines 616–638 and 660–664) of Richard Evan
Schwartz, *Trisecting the 9-vertex complex projective plane* (`arXiv:2205.00595v1`): the realized
pieces $B_{14}'$ and $B_{14}''$, barycenters `[259]` and `[[23][89]]`, radial cone maps, and the
four bounding disks $D_{14}', D_{14}'', \Delta_{14}', \Delta_{14}''$ together with their
$T$- and $\mathcal{T}$-invariance.
-/

@[expose] public section

namespace Papers.arxiv_2205_00595.ExplicitFoliation

open Metric Set Function Topology TauCeti TauCeti.ComplexProjectiveSpace
open Papers.arxiv_2205_00595.ComplexProjectiveTrisection
open Papers.arxiv_2205_00595.CP2Nine
open Papers.arxiv_2205_00595.FlatTorusIsometry

noncomputable section

/-! ### 1. Realized Subcomplexes, Barycenters, and the Four Disks -/
/-- The realized $3$-tetrahedron piece $B_{14}' \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def B14PrimeSet : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  {x | x.1.support ∈ B14Prime}
/-- The realized $10$-tetrahedron piece $B_{14}'' \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def B14DoublePrimeSet : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  {x | x.1.support ∈ B14DoublePrime}
theorem b14PrimeSet_subset_B14Set : B14PrimeSet ⊆ B14Set := fun _ hx ↦ by
  rw [mem_B14Set_iff, B14_eq_B14Prime_sup_B14DoublePrime]; exact Or.inl hx
theorem b14DoublePrimeSet_subset_B14Set : B14DoublePrimeSet ⊆ B14Set := fun _ hx ↦ by
  rw [mem_B14Set_iff, B14_eq_B14Prime_sup_B14DoublePrime]; exact Or.inr hx
theorem b147Set_subset_B14Set : B147Set ⊆ B14Set := fun _ hx ↦
  mem_B14Set_iff.2 (mem_B147Set_iff.1 hx).1
theorem b14Set_eq_union : B14Set = B14PrimeSet ∪ B14DoublePrimeSet := by
  ext x; simp only [mem_B14Set_iff, B14_eq_B14Prime_sup_B14DoublePrime, mem_union,
    B14PrimeSet, B14DoublePrimeSet, mem_ofPred_eq]; rfl
/-- The grey triangle `{2, 5, 9}` (`{.orig 1, .orig 4, .orig 8}`). -/
def greyTriangle259 : Finset CP2SubdivVertex := {.orig 1, .orig 4, .orig 8}
/-- The realized grey triangle `{2, 5, 9}` in $|\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def greyTriangle259Set : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  {x | x.1.support ⊆ greyTriangle259}
lemma realization_mem_of_finsupp {f : CP2SubdivVertex →₀ ℝ}
    (hnonneg : ∀ v, 0 ≤ f v) (hsum : ∑ v ∈ f.support, f v = 1)
    {τ : Finset CP2SubdivVertex} (hτ : τ ∈ cp2NineSubdiv) (hsupp : f.support ⊆ τ) :
    f ∈ ((AbstractSimplicialComplex.standardGeometricComplex cp2NineSubdiv).space :
      Set (CP2SubdivVertex →₀ ℝ)) := by
  classical
  rw [AbstractSimplicialComplex.mem_realization_iff]
  refine ⟨τ, hτ, ?_⟩
  simpa only [Finset.coe_image] using
    (AbstractSimplicialComplex.mem_standardSimplex_iff (σ := τ)).2 ⟨hnonneg, hsum, hsupp⟩
lemma finsupp_sum_eq_of_subset {f : CP2SubdivVertex →₀ ℝ} {s : Finset CP2SubdivVertex}
    (hs : f.support ⊆ s) : ∑ v ∈ f.support, f v = ∑ v ∈ s, f v :=
  Finset.sum_subset hs fun _ _ hvn ↦ Finsupp.notMem_support_iff.1 hvn
lemma facet_B14Prime_mem_cp2NineSubdiv (τ : Finset CP2SubdivVertex)
    (hτ : τ ∈ B14PrimeFacets) : τ ∈ cp2NineSubdiv :=
  cp2B_le 0 (mem_B14_iff.1 (B14_eq_B14Prime_sup_B14DoublePrime ▸ Or.inl
    ⟨by rw [B14PrimeFacets_def] at hτ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
        rcases hτ with rfl | rfl | rfl <;> decide,
      τ, hτ, Finset.Subset.rfl⟩)).1
lemma facet_B14DoublePrime_mem_cp2NineSubdiv (τ : Finset CP2SubdivVertex)
    (hτ : τ ∈ B14DoublePrimeFacets) : τ ∈ cp2NineSubdiv :=
  cp2B_le 0 (mem_B14_iff.1 (B14_eq_B14Prime_sup_B14DoublePrime ▸ Or.inr
    ⟨by rw [B14DoublePrimeFacets_def] at hτ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
        rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
      τ, hτ, Finset.Subset.rfl⟩)).1
/-- Subdivision vertex `[14]` realized in $|\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def vertexMid14 : AbstractSimplicialComplex.Realization cp2NineSubdiv :=
  AbstractSimplicialComplex.vertex cp2NineSubdiv .mid14
/-- Barycenter `[259]` of the grey triangle `{2, 5, 9}`. -/
def bary259 : AbstractSimplicialComplex.Realization cp2NineSubdiv :=
  let f : CP2SubdivVertex →₀ ℝ :=
    (1 / 3 : ℝ) • Finsupp.single (.orig 1) 1 +
    (1 / 3 : ℝ) • Finsupp.single (.orig 4) 1 +
    (1 / 3 : ℝ) • Finsupp.single (.orig 8) 1
  have hsupp : f.support ⊆ greyTriangle259 := by
    intro v hv; simp only [f, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at hv
    simp only [greyTriangle259, Finset.mem_insert, Finset.mem_singleton]
    by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2] at hv
  ⟨f, realization_mem_of_finsupp
    (fun v ↦ by
      simp only [f, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul]; split_ifs <;> norm_num)
    (by rw [finsupp_sum_eq_of_subset hsupp]; simp [f, greyTriangle259]; norm_num)
    (cp2NineSubdiv.isRelLowerSet_faces.mem_of_le
      (facet_B14Prime_mem_cp2NineSubdiv {.orig 4, .orig 1, .orig 7, .orig 8}
        (by rw [B14PrimeFacets_def]; simp)) (by decide) (by decide)) hsupp⟩
lemma bary259_support_subset : bary259.1.support ⊆ greyTriangle259 := by
  intro v hv; simp only [bary259, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul] at hv
  simp only [greyTriangle259, Finset.mem_insert, Finset.mem_singleton]
  by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2] at hv
lemma bary259_mem_B14PrimeSet : bary259 ∈ B14PrimeSet :=
  ⟨(AbstractSimplicialComplex.support_mem cp2NineSubdiv _).1,
   {.orig 4, .orig 1, .orig 7, .orig 8}, by rw [B14PrimeFacets_def]; simp,
   bary259_support_subset.trans (by decide)⟩
lemma bary259_mem_B14DoublePrimeSet : bary259 ∈ B14DoublePrimeSet :=
  ⟨(AbstractSimplicialComplex.support_mem cp2NineSubdiv _).1,
   {.mid14, .orig 1, .orig 4, .orig 8}, by rw [B14DoublePrimeFacets_def]; simp,
   bary259_support_subset.trans (by decide)⟩
/-- Midpoint `[[23][89]]` of `[23]` and `[89]`, i.e. barycenter of tetrahedron `2389`. -/
def bary2389 : AbstractSimplicialComplex.Realization cp2NineSubdiv :=
  let f : CP2SubdivVertex →₀ ℝ :=
    (1 / 4 : ℝ) • Finsupp.single (.orig 1) 1 +
    (1 / 4 : ℝ) • Finsupp.single (.orig 2) 1 +
    (1 / 4 : ℝ) • Finsupp.single (.orig 7) 1 +
    (1 / 4 : ℝ) • Finsupp.single (.orig 8) 1
  have hsupp : f.support ⊆ {.orig 1, .orig 2, .orig 7, .orig 8} := by
    intro v hv; simp only [f, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2] at hv
  ⟨f, realization_mem_of_finsupp
    (fun v ↦ by
      simp only [f, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul]; split_ifs <;> norm_num)
    (by rw [finsupp_sum_eq_of_subset hsupp]; simp [f]; norm_num)
    (facet_B14Prime_mem_cp2NineSubdiv {.orig 1, .orig 2, .orig 7, .orig 8}
      (by rw [B14PrimeFacets_def]; simp)) hsupp⟩
lemma eq_iff_ratio_eq {j : Fin 3} {p q : ComplexProjectiveSpace 2}
    (hp : p ∈ affineOpen j) (hq : q ∈ affineOpen j) :
    p = q ↔ ∀ i : Fin 2, ratio j (j.succAbove i) p = ratio j (j.succAbove i) q := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [← affineParam_ratio j hp, ← affineParam_ratio j hq]
  exact congrArg (affineParam j) (funext h)
lemma tauComplex_involutive (p : ComplexProjectiveSpace 2) :
    tauComplex (tauComplex p) = p := by
  induction p using ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [tauComplex_def, conjHomeomorph_mk, conjHomeomorph_mk]
  exact congrArg (mk 2) (Subtype.ext (PiLp.ext fun i ↦ star_star _))
lemma subdivRealT_involutive (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    subdivRealT (subdivRealT x) = x := by
  apply Subtype.ext; ext v
  rw [subdivRealT_val, subdivRealT_val, ← Finsupp.mapDomain_comp]
  have hcomp : (⇑subdivPermT ∘ ⇑subdivPermT : CP2SubdivVertex → CP2SubdivVertex) = _root_.id := by
    funext w; exact subdivPermT_symm ▸ subdivPermT.symm_apply_apply w
  change Finsupp.mapDomain (⇑subdivPermT ∘ ⇑subdivPermT) x.1 v = x.1 v
  rw [hcomp, Finsupp.mapDomain_id]
/-- Radial normalization `ℂ → Circle`, defaulting to `1` at `0`. -/
def unitCircleOfComplex (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by simp [hz])⟩
@[simp] lemma unitCircleOfComplex_zero : unitCircleOfComplex 0 = 1 :=
  dite_eq_left rfl
lemma unitCircleOfComplex_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    unitCircleOfComplex z = ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by simp [hz])⟩ :=
  dite_eq_right hz
lemma unitCircleOfComplex_coe (u : Circle) : unitCircleOfComplex (u : ℂ) = u := by
  rw [unitCircleOfComplex_of_ne_zero (Circle.coe_ne_zero u)]
  ext; simp
lemma unitCircleOfComplex_smul_of_pos {r : ℝ} (hr : 0 < r) (u : Circle) :
    unitCircleOfComplex ((r : ℂ) * (u : ℂ)) = u := by
  have hne : (r : ℂ) * (u : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt hr)) (Circle.coe_ne_zero u)
  rw [unitCircleOfComplex_of_ne_zero hne]
  ext
  simp [abs_of_pos hr, ne_of_gt hr]
lemma unitCircleOfComplex_conj (z : ℂ) :
    unitCircleOfComplex (starRingEnd ℂ z) = (unitCircleOfComplex z)⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hzs : starRingEnd ℂ z ≠ 0 := by simp [hz]
    have hmul : unitCircleOfComplex (starRingEnd ℂ z) * unitCircleOfComplex z = 1 := by
      rw [unitCircleOfComplex_of_ne_zero hzs, unitCircleOfComplex_of_ne_zero hz]
      ext
      change (starRingEnd ℂ z / (‖starRingEnd ℂ z‖ : ℂ)) * (z / (‖z‖ : ℂ)) = 1
      have hns : (‖starRingEnd ℂ z‖ : ℂ) = (‖z‖ : ℂ) := by simp
      have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      rw [hns, div_mul_div_comm, ← Complex.ofReal_mul, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul, div_self (mul_ne_zero hnz hnz)]
    exact eq_inv_of_mul_eq_one_left hmul
lemma unitCircleOfComplex_continuousAt {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (hf : Continuous f) {x : X} (hx : f x ≠ 0) :
    ContinuousAt (fun y : X ↦ unitCircleOfComplex (f y)) x := by
  refine (Topology.IsInducing.subtypeVal (Y := ℂ)
    (t := (Submonoid.unitSphere ℂ : Set ℂ))).continuousAt_iff.2 ?_
  have hne_nhds : ∀ᶠ y in nhds x, f y ≠ 0 := (isOpen_ne.preimage hf).mem_nhds hx
  have hdiv : ContinuousAt (fun y ↦ f y / (‖f y‖ : ℂ)) x :=
    hf.continuousAt.div (Complex.continuous_ofReal.comp hf.norm).continuousAt
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx))
  refine hdiv.congr (hne_nhds.mono fun y hy ↦ ?_)
  change f y / (‖f y‖ : ℂ) = (unitCircleOfComplex (f y) : ℂ)
  rw [unitCircleOfComplex_of_ne_zero hy]
/-- Parametric polar-coordinate extension of `g : P → [0, 1] × S¹ → X` constant at `r = 0`. -/
def paramRadialConeMap {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (g : P → Set.Icc (0 : ℝ) 1 → Circle → X) (x₀ : P → X)
    (hg : Continuous (fun q : (P × Set.Icc (0 : ℝ) 1) × Circle ↦ g q.1.1 q.1.2 q.2))
    (hg0 : ∀ p u, g p ⟨0, le_rfl, zero_le_one⟩ u = x₀ p) :
    C(P × Metric.closedBall (0 : ℂ) 1, X) where
  toFun q :=
    g q.1 ⟨‖q.2.1‖, norm_nonneg q.2.1, mem_closedBall_zero_iff.1 q.2.2⟩
      (unitCircleOfComplex q.2.1)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; rintro ⟨p₀, w₀⟩
    by_cases hw : w₀.1 = 0
    · have hw0 : w₀ = 0 := Subtype.ext hw
      rw [hw0, continuousAt_def]; intro V hV
      obtain ⟨W, hWV, hWopen, hx₀W⟩ := mem_nhds_iff.1 hV
      have hx₀W' : g p₀ ⟨0, le_rfl, zero_le_one⟩ 1 ∈ W := by
        have h := hx₀W; dsimp only at h
        have h0 : (0 : Metric.closedBall (0 : ℂ) 1).1 = 0 := rfl
        simp only [h0, norm_zero, unitCircleOfComplex_zero] at h; exact h
      have hsub : ({(p₀, (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1))} :
          Set (P × Set.Icc (0 : ℝ) 1)) ×ˢ (Set.univ : Set Circle) ⊆
          (fun q : (P × Set.Icc (0 : ℝ) 1) × Circle ↦ g q.1.1 q.1.2 q.2) ⁻¹' W := by
        rintro ⟨⟨p, r⟩, u⟩ ⟨hp, -⟩; rw [mem_singleton_iff] at hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        simp only [Set.mem_preimage]
        rw [hg0 p u, ← hg0 p 1]
        exact hx₀W'
      obtain ⟨U, _, hU, -, hpU, hV', hUV⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ (hWopen.preimage hg) hsub
      obtain ⟨U₁, U₂, hU₁, hU₂, hp₀U₁, h0U₂, hU₁₂⟩ :=
        isOpen_prod_iff.1 hU p₀ ⟨0, le_rfl, zero_le_one⟩ (hpU rfl)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU₂ ⟨0, le_rfl, zero_le_one⟩ h0U₂
      have hnhds1 : U₁ ∈ nhds p₀ := IsOpen.mem_nhds hU₁ hp₀U₁
      have hnhds2 : Metric.ball (0 : Metric.closedBall (0 : ℂ) 1) δ ∈
          nhds (0 : Metric.closedBall (0 : ℂ) 1) := Metric.ball_mem_nhds _ hδ
      have hnhds : U₁ ×ˢ Metric.ball (0 : Metric.closedBall (0 : ℂ) 1) δ ∈
          nhds (p₀, (0 : Metric.closedBall (0 : ℂ) 1)) := by
        rw [nhds_prod_eq]; exact Filter.prod_mem_prod hnhds1 hnhds2
      refine Filter.mem_of_superset hnhds fun ⟨p, y⟩ ⟨hp1, hy2⟩ ↦ ?_
      apply hWV
      exact hUV (mk_mem_prod (hU₁₂ (mk_mem_prod hp1 (hball (by
        change |‖y.1‖ - 0| < δ; rw [sub_zero, abs_of_nonneg (norm_nonneg _)]
        simpa [Subtype.dist_eq, dist_zero_right] using hy2)))) (hV' (mem_univ _)))
    · exact hg.continuousAt.comp
        ((continuous_fst.continuousAt.prodMk
          ((Continuous.subtype_mk
            (continuous_subtype_val.comp continuous_snd).norm _).continuousAt)).prodMk
          (unitCircleOfComplex_continuousAt (fun q : P × Metric.closedBall (0 : ℂ) 1 ↦ q.2.1)
            (continuous_subtype_val.comp continuous_snd) hw))
/-- Radial polar-coordinate extension of `g : [0, 1] × S¹ → X` constant at `r = 0`. -/
def radialConeMap {X : Type*} [TopologicalSpace X]
    (g : Set.Icc (0 : ℝ) 1 → Circle → X) (x₀ : X)
    (hg : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ g p.1 p.2))
    (hg0 : ∀ u : Circle, g ⟨0, le_rfl, zero_le_one⟩ u = x₀) :
    C(Metric.closedBall (0 : ℂ) 1, X) :=
  (paramRadialConeMap (fun (_ : Unit) r u ↦ g r u) (fun _ ↦ x₀)
    (hg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (fun _ u ↦ hg0 u)).comp
    ⟨fun w ↦ ((), w), continuous_const.prodMk continuous_id⟩
lemma continuous_realization_apply (v : CP2SubdivVertex) :
    Continuous (fun x : AbstractSimplicialComplex.Realization cp2NineSubdiv ↦ x.1 v) := by
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]; intro σ
  have hcomp : (fun x : AbstractSimplicialComplex.Realization cp2NineSubdiv ↦ x.1 v) ∘
      AbstractSimplicialComplex.faceInclusion cp2NineSubdiv σ =
      fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ y.1 v := by funext y; simp
  rw [hcomp]; exact (continuous_apply v).comp continuous_induced_dom
lemma continuous_to_realization_of_subset {X : Type*} [TopologicalSpace X]
    (σ : Finset CP2SubdivVertex) (hσ : σ ∈ cp2NineSubdiv)
    (f : X → AbstractSimplicialComplex.Realization cp2NineSubdiv)
    (hsub : ∀ x, (f x).1.support ⊆ σ)
    (hf : ∀ v, Continuous fun x ↦ (f x).1 v) : Continuous f := by
  let g : X → AbstractSimplicialComplex.StandardSimplex σ := fun x ↦
    ⟨(f x).1, by
      simpa only [Finset.coe_image] using
        (AbstractSimplicialComplex.mem_standardSimplex_iff (σ := σ)).2
          ⟨AbstractSimplicialComplex.Realization.nonneg _ _,
           AbstractSimplicialComplex.Realization.sum_eq_one _ _, hsub x⟩⟩
  have hg : Continuous g := continuous_induced_rng.2 (continuous_pi hf)
  have hcomp : AbstractSimplicialComplex.faceInclusion cp2NineSubdiv ⟨σ, hσ⟩ ∘ g = f := by
    funext x; ext v; simp [g]
  rw [← hcomp]
  exact (AbstractSimplicialComplex.continuous_faceInclusion cp2NineSubdiv ⟨σ, hσ⟩).comp hg
/-- Affine coning to `[14]` inside `B14DoublePrimeSet`. -/
def coneMid14 (r : Set.Icc (0 : ℝ) 1) (x : B14DoublePrimeSet) : B14DoublePrimeSet :=
  let f : CP2SubdivVertex →₀ ℝ := (1 - r.1) • vertexMid14.1 + r.1 • x.1.1
  have hnonneg : ∀ v, 0 ≤ f v := fun v ↦ add_nonneg
    (mul_nonneg (sub_nonneg.2 r.2.2) (AbstractSimplicialComplex.Realization.nonneg _ _ v))
    (mul_nonneg r.2.1 (AbstractSimplicialComplex.Realization.nonneg _ _ v))
  have hsupp_sub : f.support ⊆ insert .mid14 x.1.1.support := by
    intro v hv; simp only [f, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
      vertexMid14, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply, smul_eq_mul] at hv
    simp only [Finset.mem_insert, Finsupp.mem_support_iff]
    by_cases hvm : v = .mid14
    · exact Or.inl hvm
    · right; intro hxv; simp [Ne.symm hvm, hxv] at hv
  have hmem14 : f.support ∈ B14DoublePrime :=
    B14DoublePrime.isRelLowerSet_faces.mem_of_le (isCone_B14DoublePrime.insert_mem x.2) hsupp_sub
      (Finsupp.support_nonempty_iff.2 fun hf0 ↦ by
        have h0 := congrArg (fun g : CP2SubdivVertex →₀ ℝ ↦ g .mid14) hf0
        have hx0 := AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 .mid14
        simp only [f, Finsupp.add_apply, Finsupp.smul_apply, vertexMid14,
          AbstractSimplicialComplex.vertex_val, Finsupp.single_eq_same, mul_one,
          Finsupp.zero_apply, smul_eq_mul] at h0
        have hr1 : r.1 = 1 := by linarith [r.2.1, r.2.2, mul_nonneg r.2.1 hx0]
        have hx0' : x.1.1 .mid14 = 0 := by
          rcases mul_eq_zero.1 (show r.1 * x.1.1 .mid14 = 0 by linarith) with h | h
          · linarith
          · exact h
        obtain ⟨⟨w, hw⟩, -, -, -⟩ := x.2
        have hfw := congrArg (fun g : CP2SubdivVertex →₀ ℝ ↦ g w) hf0
        have hwm : w ≠ .mid14 := fun h ↦ Finsupp.mem_support_iff.1 hw (h ▸ hx0')
        simp only [f, Finsupp.add_apply, Finsupp.smul_apply, vertexMid14,
          AbstractSimplicialComplex.vertex_val, Finsupp.single_apply, Ne.symm hwm, ↓reduceIte,
          mul_zero, zero_add, Finsupp.zero_apply, smul_eq_mul, hr1, one_mul] at hfw
        exact Finsupp.mem_support_iff.1 hw hfw)
  have hsum : ∑ v ∈ f.support, f v = 1 := by
    rw [finsupp_sum_eq_of_subset hsupp_sub]
    have hxsum : ∑ v ∈ x.1.1.support, x.1.1 v = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv x.1
    by_cases hvm : .mid14 ∈ x.1.1.support
    · rw [Finset.insert_eq_of_mem hvm]
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, Finset.sum_add_distrib,
        smul_eq_mul, ← Finset.mul_sum, hxsum, mul_one,
        vertexMid14, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
      rw [Finset.sum_ite_eq _ CP2SubdivVertex.mid14]; simp [hvm]
    · rw [Finset.sum_insert hvm]
      have h0 : ∑ v ∈ x.1.1.support, (if CP2SubdivVertex.mid14 = v then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun v hv ↦
          ite_eq_right fun h : CP2SubdivVertex.mid14 = v ↦ hvm (h ▸ hv)
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, Finset.sum_add_distrib,
        smul_eq_mul, ← Finset.mul_sum, hxsum, mul_one,
        vertexMid14, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply, ↓reduceIte,
        Finsupp.notMem_support_iff.1 hvm, mul_zero, add_zero, h0]; ring
  ⟨⟨f, realization_mem_of_finsupp hnonneg hsum
    (cp2B_le 0 (mem_B14_iff.1 (B14_eq_B14Prime_sup_B14DoublePrime ▸
      Or.inr (isCone_B14DoublePrime.insert_mem x.2))).1)
    hsupp_sub⟩, hmem14⟩
lemma continuous_coneMid14 :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × B14DoublePrimeSet ↦ coneMid14 p.1 p.2) := by
  let S (τ : Finset CP2SubdivVertex) : Set (Set.Icc (0 : ℝ) 1 × B14DoublePrimeSet) :=
    {p | p.2.1.1.support ⊆ τ}
  have hclosed : ∀ τ ∈ B14DoublePrimeFacets, IsClosed (S τ) := fun τ _ ↦ by
    have heq : S τ = ⋂ v ∈ ({v : CP2SubdivVertex | v ∉ τ} : Set CP2SubdivVertex),
        {p : Set.Icc (0 : ℝ) 1 × B14DoublePrimeSet | p.2.1.1 v = 0} := by
      ext p; simp only [S, mem_ofPred_eq, mem_iInter, Finsupp.notMem_support_iff.symm]
      exact ⟨fun h v hv hvs ↦ hv (h hvs), fun h v hvs ↦ by_contra fun hv ↦ h v hv hvs⟩
    rw [heq]; exact isClosed_biInter fun v _ ↦ isClosed_eq
      ((continuous_realization_apply v).comp (continuous_subtype_val.comp continuous_snd))
      continuous_const
  have hfin : ∀ F : Finset (Finset CP2SubdivVertex), F ⊆ B14DoublePrimeFacets →
      ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × B14DoublePrimeSet ↦ coneMid14 p.1 p.2)
        (⋃ τ ∈ F, S τ) := by
    intro F; induction F using Finset.induction_on with
    | empty => intro _; simp
    | @insert τ F _ ih =>
      intro hsub; rw [Finset.set_biUnion_insert]
      have hτ : τ ∈ B14DoublePrimeFacets := hsub (Finset.mem_insert_self _ _)
      have hcon1 : ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × B14DoublePrimeSet ↦
          coneMid14 p.1 p.2) (S τ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk (continuous_to_realization_of_subset τ
          (facet_B14DoublePrime_mem_cp2NineSubdiv τ hτ) _ (fun q ↦ ?_) (fun v ↦ ?_)) _
        · have hm : .mid14 ∈ τ := by
            rw [B14DoublePrimeFacets_def] at hτ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
            rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          intro v hv; simp only [Finsupp.mem_support_iff, Finsupp.add_apply,
            Finsupp.smul_apply, vertexMid14, AbstractSimplicialComplex.vertex_val,
            Finsupp.single_apply, smul_eq_mul] at hv
          by_cases hvm : v = .mid14
          · exact hvm ▸ hm
          · exact q.2 (Finsupp.mem_support_iff.2 fun hxv ↦ by simp [Ne.symm hvm, hxv] at hv)
        · have h1 : Continuous (fun q : ↥(S τ) ↦ (1 - q.1.1.1) * vertexMid14.1 v) := by
            fun_prop
          have h2 : Continuous (fun q : ↥(S τ) ↦ q.1.1.1 * q.1.2.1.1 v) :=
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
              ((continuous_realization_apply v).comp
                (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
          exact h1.add h2
      exact hcon1.union_of_isClosed (ih fun _ hm ↦ hsub (Finset.mem_insert_of_mem hm))
        (hclosed τ hτ) (isClosed_biUnion_finset fun σ hσ ↦ hclosed σ
          (hsub (Finset.mem_insert_of_mem hσ)))
  have huniv : (Set.univ : Set (Set.Icc (0 : ℝ) 1 × B14DoublePrimeSet)) =
      ⋃ τ ∈ B14DoublePrimeFacets, S τ := by
    ext p; simp only [mem_univ, true_iff, mem_iUnion, exists_prop, S, mem_ofPred_eq]
    obtain ⟨_, τ, hτ, hsub⟩ := p.2.2; exact ⟨τ, hτ, hsub⟩
  rw [← continuousOn_univ, huniv]; exact hfin B14DoublePrimeFacets Finset.Subset.rfl
lemma hexLineLoop_equivIco (a : ℝ) (base : hexPlane) (u : Circle) :
    ∃ r : ℝ, a ≤ r ∧ r < a + 1 ∧ u = Circle.exp (2 * Real.pi * r) ∧
      (hexLineLoop base u : AbstractSimplicialComplex.Realization cp2NineSubdiv) =
        (torus7RealizationHomeomorphB147
          (hexPlaneToTorus7 (base + (-r) • diagDirHex)) :
          AbstractSimplicialComplex.Realization cp2NineSubdiv) := by
  let q : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm u
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) a q).1
  have hr_mem : r ∈ Set.Ico a (a + 1) := (AddCircle.equivIco (1 : ℝ) a q).2
  have hr_mk : (r : AddCircle (1 : ℝ)) = q := (AddCircle.equivIco (1 : ℝ) a).symm_apply_apply q
  refine ⟨r, hr_mem.1, hr_mem.2, ?_, ?_⟩
  · have h := congrArg (AddCircle.homeomorphCircle one_ne_zero) hr_mk
    simpa [q, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk] using h.symm
  · dsimp only [hexLineLoop, ContinuousMap.coe_mk, comp_apply]
    change (b147HomeomorphHexTorus.symm
      (Quotient.lift (fun r : ℝ ↦ (QuotientAddGroup.mk (base + (-r) • diagDirHex) : HexTorus))
        _ q) : AbstractSimplicialComplex.Realization cp2NineSubdiv) = _
    rw [← hr_mk]; rfl
private lemma finsupp_mapDomain_apply_of_injective {α β M : Type*} [AddCommMonoid M]
    {f : α → β} (hf : Function.Injective f) (x : α →₀ M) (a : α) :
    Finsupp.mapDomain f x (f a) = x a := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single a
    (fun b _ hb ↦ by simp [hf.ne hb]) (fun _ ↦ by simp), Finsupp.single_eq_same]
lemma torus7_support_map_subset (y : AbstractSimplicialComplex.Realization torus7)
    {p : Fin 7 × Bool} (hy : y.1.support ⊆ torus7Facet p) :
    (torus7RealizationHomeomorphB147 y :
      AbstractSimplicialComplex.Realization cp2NineSubdiv).1.support ⊆
      (torus7Facet p).image b147VertexEmbed := by
  rw [torus7RealizationHomeomorphB147_apply]
  intro v hv; rw [Finsupp.mem_support_iff] at hv
  by_cases hrange : v ∈ Set.range b147VertexEmbed
  · obtain ⟨k, rfl⟩ := hrange
    rw [finsupp_mapDomain_apply_of_injective b147VertexEmbed.injective] at hv
    exact Finset.mem_image_of_mem _ (hy (Finsupp.mem_support_iff.2 hv))
  · exact absurd (Finsupp.mapDomain_of_notMem_range y.1 v hrange) hv
lemma hexPlaneToTorus7_support_of_bounds {x : hexPlane} {m₁ m₂ : ℤ} {b : Bool}
    (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < (m₁ : ℝ) + 1)
    (h2a : (m₂ : ℝ) ≤ u2Hex x) (h2b : u2Hex x < (m₂ : ℝ) + 1)
    (hb : if b then ¬(u2Hex x - m₂ ≤ u1Hex x - m₁) else u2Hex x - m₂ ≤ u1Hex x - m₁) :
    (hexPlaneToTorus7 x).1.support ⊆ torus7Facet (intToFin7 (m₁ + 2 * m₂), b) := by
  have hf1 : ⌊u1Hex x⌋ = m₁ := Int.floor_eq_iff.2 ⟨h1a, h1b⟩
  have hf2 : ⌊u2Hex x⌋ = m₂ := Int.floor_eq_iff.2 ⟨h2a, h2b⟩
  intro v hv; change v ∈ (hexPlaneToTorus7Finsupp x).support at hv
  rw [hexPlaneToTorus7Finsupp_apply] at hv
  simp only [Int.fract, hf1, hf2] at hv ⊢
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb; rw [ite_eq_left hb] at hv
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at hv
    rw [torus7Facet_def]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2] at hv
  · simp only [↓reduceIte] at hb; rw [ite_eq_right hb] at hv
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at hv
    rw [torus7Facet_def]
    simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2] at hv
lemma hexPlane_mem_B14DoublePrime_of_bounds {x : hexPlane} {m₁ m₂ : ℤ} {b : Bool}
    (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < (m₁ : ℝ) + 1)
    (h2a : (m₂ : ℝ) ≤ u2Hex x) (h2b : u2Hex x < (m₂ : ℝ) + 1)
    (hb : if b then ¬(u2Hex x - m₂ ≤ u1Hex x - m₁) else u2Hex x - m₂ ≤ u1Hex x - m₁)
    {τ : Finset CP2SubdivVertex}
    (hτ : τ ∈ B14DoublePrimeFacets := by rw [B14DoublePrimeFacets_def]; simp)
    (hsub : (torus7Facet (intToFin7 (m₁ + 2 * m₂), b)).image b147VertexEmbed ⊆ τ := by decide) :
    (torus7RealizationHomeomorphB147 (hexPlaneToTorus7 x) :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈ B14DoublePrimeSet :=
  ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
    (AbstractSimplicialComplex.support_mem cp2NineSubdiv _), τ, hτ,
    (torus7_support_map_subset _
      (hexPlaneToTorus7_support_of_bounds h1a h1b h2a h2b hb)).trans hsub⟩
lemma hexPlane_mem_B14Prime_of_bounds {x : hexPlane} {m₁ m₂ : ℤ} {b : Bool}
    (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < (m₁ : ℝ) + 1)
    (h2a : (m₂ : ℝ) ≤ u2Hex x) (h2b : u2Hex x < (m₂ : ℝ) + 1)
    (hb : if b then ¬(u2Hex x - m₂ ≤ u1Hex x - m₁) else u2Hex x - m₂ ≤ u1Hex x - m₁)
    {τ : Finset CP2SubdivVertex}
    (hτ : τ ∈ B14PrimeFacets := by rw [B14PrimeFacets_def]; simp)
    (hsub : (torus7Facet (intToFin7 (m₁ + 2 * m₂), b)).image b147VertexEmbed ⊆ τ := by decide) :
    (torus7RealizationHomeomorphB147 (hexPlaneToTorus7 x) :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈ B14PrimeSet :=
  ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
    (AbstractSimplicialComplex.support_mem cp2NineSubdiv _), τ, hτ,
    (torus7_support_map_subset _
      (hexPlaneToTorus7_support_of_bounds h1a h1b h2a h2b hb)).trans hsub⟩
lemma a14Loop_mem_B14DoublePrimeSet (u : Circle) :
    (a14Loop u : AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈ B14DoublePrimeSet := by
  obtain ⟨r, hr0, hr1, -, hloop⟩ := hexLineLoop_equivIco 0 0 u
  change (hexLineLoop 0 u : AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈ _; rw [hloop]
  set x : hexPlane := (0 : hexPlane) + (-r) • diagDirHex
  have hu1 : u1Hex x = -3 * r := by
    change (4 * (0 + (-r) * 1) + 5 * (0 + (-r) * 1)) / 3 = -3 * r; ring
  have hu2 : u2Hex x = -2 * r := by
    change (5 * (0 + (-r) * 1) + (0 + (-r) * 1)) / 3 = -2 * r; ring
  have dp {m₁ m₂ : ℤ} {b : Bool} (τ : Finset CP2SubdivVertex)
      (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < m₁ + 1)
      (h2a : (m₂ : ℝ) ≤ u2Hex x) (h2b : u2Hex x < m₂ + 1)
      (hb : if b then ¬(u2Hex x - m₂ ≤ u1Hex x - m₁) else u2Hex x - m₂ ≤ u1Hex x - m₁)
      (hτ : τ ∈ B14DoublePrimeFacets := by rw [B14DoublePrimeFacets_def]; simp)
      (hsub : (torus7Facet (intToFin7 (m₁ + 2 * m₂), b)).image b147VertexEmbed ⊆ τ := by decide) :=
    hexPlane_mem_B14DoublePrime_of_bounds h1a h1b h2a h2b hb hτ hsub
  by_cases hr_zero : r = 0
  · exact dp (m₁ := 0) (m₂ := 0) (b := false) {.mid14, .center147, .orig 1, .orig 5}
      (by rw [hu1, hr_zero]; norm_num) (by rw [hu1, hr_zero]; norm_num)
      (by rw [hu2, hr_zero]; norm_num) (by rw [hu2, hr_zero]; norm_num)
      (by rw [hu1, hu2, hr_zero]; norm_num)
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    by_cases h13 : r ≤ 1 / 3
    · exact dp (m₁ := -1) (m₂ := -1) (b := true) {.mid14, .center147, .orig 2, .orig 4}
        (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
        (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
        (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro _; linarith)
    · by_cases h12 : r ≤ 1 / 2
      · exact dp (m₁ := -2) (m₂ := -1) (b := false) {.mid14, .orig 2, .orig 4, .orig 5}
          (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
          (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
          (by rw [hu1, hu2]; push_cast; linarith)
      · by_cases h23 : r ≤ 2 / 3
        · exact dp (m₁ := -2) (m₂ := -2) (b := true) {.mid14, .orig 1, .orig 4, .orig 5}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro _; linarith)
        · exact dp (m₁ := -3) (m₂ := -2) (b := false) {.mid14, .center147, .orig 1, .orig 5}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by rw [hu1, hu2]; push_cast; linarith)
lemma vertexMid14_mem_B14DoublePrimeSet : vertexMid14 ∈ B14DoublePrimeSet := by
  have hs : (Finsupp.single CP2SubdivVertex.mid14 (1 : ℝ)).support = {.mid14} :=
    Finsupp.support_single (a := CP2SubdivVertex.mid14) (b := (1 : ℝ)) one_ne_zero
  refine ⟨?_, {.mid14, .orig 1, .orig 4, .orig 5}, by rw [B14DoublePrimeFacets_def]; simp, ?_⟩
  · rw [vertexMid14, AbstractSimplicialComplex.vertex_val, hs]; exact Finset.singleton_nonempty _
  · rw [vertexMid14, AbstractSimplicialComplex.vertex_val, hs]; simp
lemma coneMid14_zero (x : B14DoublePrimeSet) :
    coneMid14 ⟨0, le_rfl, zero_le_one⟩ x = ⟨vertexMid14, vertexMid14_mem_B14DoublePrimeSet⟩ :=
  Subtype.ext <| Subtype.ext <| by simp [coneMid14, vertexMid14]
/-- Polar parameterization `D² → B14DoublePrimeSet` of the disk `D_{14}''`. -/
def diskMapD14DoublePrime : C(Metric.closedBall (0 : ℂ) 1, B14DoublePrimeSet) :=
  radialConeMap
    (fun r u ↦ coneMid14 r ⟨(a14Loop u : AbstractSimplicialComplex.Realization cp2NineSubdiv),
      a14Loop_mem_B14DoublePrimeSet u⟩)
    ⟨vertexMid14, vertexMid14_mem_B14DoublePrimeSet⟩
    (continuous_coneMid14.comp (continuous_fst.prodMk (Continuous.subtype_mk
      ((continuous_subtype_val.comp a14Loop.continuous).comp continuous_snd)
      (fun p ↦ a14Loop_mem_B14DoublePrimeSet p.2))))
    (fun _ ↦ coneMid14_zero _)
/-- The disk `D_{14}''` obtained by coning `a14Loop` to `[14]` (`CP2paper.tex` line 622). -/
def diskD14DoublePrime : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  Set.range (Subtype.val ∘ diskMapD14DoublePrime)
theorem diskD14DoublePrime_subset_B14DoublePrimeSet :
    diskD14DoublePrime ⊆ B14DoublePrimeSet := by
  rintro _ ⟨w, rfl⟩; exact (diskMapD14DoublePrime w).2
theorem diskD14DoublePrime_subset_B14Set : diskD14DoublePrime ⊆ B14Set :=
  diskD14DoublePrime_subset_B14DoublePrimeSet.trans b14DoublePrimeSet_subset_B14Set

private lemma a14Loop_apply_mid14 (u : Circle) : (a14Loop u).1.1 .mid14 = 0 :=
  Finsupp.notMem_support_iff.1 fun hm ↦ by
    have hmid_b147 := (a14Loop u).2
    rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff] at hmid_b147
    obtain ⟨_, t, ht, hsubt⟩ := hmid_b147
    have hmt := hsubt hm
    rw [B147Triangles_def] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp at hmt

lemma diskMapD14DoublePrime_injective : Function.Injective diskMapD14DoublePrime := by
  intro w₁ w₂ heq
  have hmid (w : Metric.closedBall (0 : ℂ) 1) :
      (diskMapD14DoublePrime w).1.1 .mid14 = 1 - ‖w.1‖ := by
    dsimp only [diskMapD14DoublePrime, radialConeMap, ContinuousMap.comp_apply,
      paramRadialConeMap, ContinuousMap.coe_mk, coneMid14]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      vertexMid14, AbstractSimplicialComplex.vertex_val, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
    rw [a14Loop_apply_mid14]; ring
  have hnorm : ‖w₁.1‖ = ‖w₂.1‖ := by
    have h := congrArg (fun x : B14DoublePrimeSet ↦ x.1.1 .mid14) heq
    rw [hmid w₁, hmid w₂] at h; linarith
  by_cases hw1 : w₁.1 = 0
  · exact Subtype.ext (hw1.trans (norm_eq_zero.1 (hnorm.symm.trans (by simp [hw1]))).symm)
  · have hw2 : w₂.1 ≠ 0 := fun h ↦ hw1 (norm_eq_zero.1 (hnorm.trans (by simp [h])))
    have hval := congrArg (fun x : B14DoublePrimeSet ↦ x.1.1) heq
    dsimp only [diskMapD14DoublePrime, radialConeMap, ContinuousMap.comp_apply,
      paramRadialConeMap, ContinuousMap.coe_mk, coneMid14] at hval
    have hcoeff1 : (1 - ‖w₁.1‖) • vertexMid14.1 = (1 - ‖w₂.1‖) • vertexMid14.1 := by rw [hnorm]
    have hcoeff2 : ‖w₁.1‖ • (a14Loop (unitCircleOfComplex w₁.1)).1.1 =
        ‖w₂.1‖ • (a14Loop (unitCircleOfComplex w₁.1)).1.1 := by rw [hnorm]
    rw [hcoeff1, hcoeff2] at hval
    have ha : a14Loop (unitCircleOfComplex w₁.1) = a14Loop (unitCircleOfComplex w₂.1) :=
      Subtype.ext (Subtype.ext
        (smul_right_injective _ (norm_ne_zero_iff.2 hw2) (add_left_cancel hval)))
    have hh := congrArg (fun p : B147Set ↦ (h147 p : ComplexProjectiveSpace 2)) ha
    rw [congrArg Subtype.val (h147_a14Loop _), congrArg Subtype.val (h147_a14Loop _),
      coe_alpha14, coe_alpha14] at hh
    have hu : (unitCircleOfComplex w₁.1 : ℂ) = (unitCircleOfComplex w₂.1 : ℂ) := by
      simpa using congrArg (ratio 0 2) hh
    rw [unitCircleOfComplex_of_ne_zero hw1, unitCircleOfComplex_of_ne_zero hw2] at hu
    change w₁.1 / (‖w₁.1‖ : ℂ) = w₂.1 / (‖w₂.1‖ : ℂ) at hu
    apply Subtype.ext; rw [hnorm] at hu
    exact (div_left_inj₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw2))).1 hu

/-- Closed `2`-disk homeomorphism `D² ≃ₜ D₁₄''`. -/
def diskD14DoublePrimeHomeomorphDisk : Metric.closedBall (0 : ℂ) 1 ≃ₜ diskD14DoublePrime :=
  let e : Metric.closedBall (0 : ℂ) 1 ≃ diskD14DoublePrime :=
    Equiv.ofInjective (Subtype.val ∘ diskMapD14DoublePrime)
      (Subtype.val_injective.comp diskMapD14DoublePrime_injective)
  (Continuous.subtype_mk (continuous_subtype_val.comp diskMapD14DoublePrime.continuous)
    (fun w ↦ mem_range_self w)).homeoOfEquivCompactToT2 (f := e)

/-- Join coordinates `(p, e, μ)` for the 3-tetrahedron prism `B_{14}' = (5–2–3–6) * (8–9)`. -/
abbrev PrimeCoords :=
  {q : ℝ × ℝ × ℝ // 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 ∧ |q.1| ≤ (3 / 2 : ℝ) * q.2.2 ∧ |q.2.1| ≤ 1 - q.2.2}
/-- Barycentric coordinate function `PrimeCoords → (CP2SubdivVertex →₀ ℝ)` on `B14PrimeSet`. -/
def joinB14PrimeFinsupp (q : PrimeCoords) : CP2SubdivVertex →₀ ℝ :=
  let p := q.1.1; let e := q.1.2.1; let μ := q.1.2.2
  max 0 (-(1 / 2 : ℝ) * μ - p) • Finsupp.single (.orig 4) 1 +
    max 0 (min (p + (3 / 2 : ℝ) * μ) ((1 / 2 : ℝ) * μ - p)) • Finsupp.single (.orig 1) 1 +
    max 0 (min (p + (1 / 2 : ℝ) * μ) ((3 / 2 : ℝ) * μ - p)) • Finsupp.single (.orig 2) 1 +
    max 0 (p - (1 / 2 : ℝ) * μ) • Finsupp.single (.orig 5) 1 +
    ((1 - μ - e) / 2) • Finsupp.single (.orig 7) 1 +
    ((1 - μ + e) / 2) • Finsupp.single (.orig 8) 1
lemma joinB14PrimeFinsupp_mem (q : PrimeCoords) :
    (∃ (h : joinB14PrimeFinsupp q ∈ ((AbstractSimplicialComplex.standardGeometricComplex
      cp2NineSubdiv).space : Set (CP2SubdivVertex →₀ ℝ))),
      (⟨joinB14PrimeFinsupp q, h⟩ : AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈
        B14PrimeSet) := by
  let p := q.1.1; let e := q.1.2.1; let μ := q.1.2.2
  let w5 := max 0 (-(1 / 2 : ℝ) * μ - p)
  let w2 := max 0 (min (p + (3 / 2 : ℝ) * μ) ((1 / 2 : ℝ) * μ - p))
  let w3 := max 0 (min (p + (1 / 2 : ℝ) * μ) ((3 / 2 : ℝ) * μ - p))
  let w6 := max 0 (p - (1 / 2 : ℝ) * μ)
  let w8 := (1 - μ - e) / 2; let w9 := (1 - μ + e) / 2
  let f : CP2SubdivVertex →₀ ℝ := joinB14PrimeFinsupp q
  have hp_b := abs_le.1 q.2.2.2.1; have he_b := abs_le.1 q.2.2.2.2
  have hw_parts : w5 + w2 + w3 + w6 = μ ∧ ∃ τ ∈ B14PrimeFacets, f.support ⊆ τ := by
    by_cases hp1 : p ≤ -(1 / 2 : ℝ) * μ
    · have hw5 : w5 = -(1 / 2 : ℝ) * μ - p := max_eq_right (by linarith)
      have hw2 : w2 = p + (3 / 2 : ℝ) * μ := by
        dsimp [w2]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      have hw3 : w3 = 0 := max_eq_left (min_le_of_left_le (by linarith))
      have hw6 : w6 = 0 := max_eq_left (by linarith)
      refine ⟨by linarith, {.orig 4, .orig 1, .orig 7, .orig 8}, by rw [B14PrimeFacets_def]; simp,
        fun v hv ↦ ?_⟩
      simp only [f, joinB14PrimeFinsupp, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hv
      have hz3 : max 0 (min (q.1.1 + 1 / 2 * q.1.2.2) (3 / 2 * q.1.2.2 - q.1.1)) = 0 := hw3
      have hz6 : max 0 (q.1.1 - 1 / 2 * q.1.2.2) = 0 := hw6
      rw [hz3, hz6] at hv; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2] at hv
    · push Not at hp1
      by_cases hp2 : p ≤ (1 / 2 : ℝ) * μ
      · have hw5 : w5 = 0 := max_eq_left (by linarith)
        have hw2 : w2 = (1 / 2 : ℝ) * μ - p := by
          dsimp [w2]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have hw3 : w3 = p + (1 / 2 : ℝ) * μ := by
          dsimp [w3]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        have hw6 : w6 = 0 := max_eq_left (by linarith)
        refine ⟨by linarith, {.orig 1, .orig 2, .orig 7, .orig 8}, by rw [B14PrimeFacets_def]; simp,
          fun v hv ↦ ?_⟩
        simp only [f, joinB14PrimeFinsupp, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hv
        have hz5 : max 0 (-(1 / 2) * q.1.2.2 - q.1.1) = 0 := hw5
        have hz6 : max 0 (q.1.1 - 1 / 2 * q.1.2.2) = 0 := hw6
        rw [hz5, hz6] at hv; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2] at hv
      · push Not at hp2
        have hw5 : w5 = 0 := max_eq_left (by linarith)
        have hw2 : w2 = 0 := max_eq_left (min_le_of_right_le (by linarith))
        have hw3 : w3 = (3 / 2 : ℝ) * μ - p := by
          dsimp [w3]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have hw6 : w6 = p - (1 / 2 : ℝ) * μ := max_eq_right (by linarith)
        refine ⟨by linarith, {.orig 2, .orig 5, .orig 7, .orig 8}, by rw [B14PrimeFacets_def]; simp,
          fun v hv ↦ ?_⟩
        simp only [f, joinB14PrimeFinsupp, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hv
        have hz5 : max 0 (-(1 / 2) * q.1.2.2 - q.1.1) = 0 := hw5
        have hz2 : max 0 (min (q.1.1 + 3 / 2 * q.1.2.2) (1 / 2 * q.1.2.2 - q.1.1)) = 0 := hw2
        rw [hz5, hz2] at hv; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2] at hv
  obtain ⟨hwsum, τ, hτ, hsupp⟩ := hw_parts
  have hnonneg : ∀ v, 0 ≤ f v := fun v ↦ by
    dsimp only [f, joinB14PrimeFinsupp]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    repeat' apply add_nonneg
    all_goals first
      | exact mul_nonneg (le_max_left _ _) (by split_ifs <;> norm_num)
      | exact mul_nonneg (by linarith : 0 ≤ (1 - q.1.2.2 - q.1.2.1) / 2)
          (by split_ifs <;> norm_num)
      | exact mul_nonneg (by linarith : 0 ≤ (1 - q.1.2.2 + q.1.2.1) / 2)
          (by split_ifs <;> norm_num)
  have hsum : ∑ v ∈ f.support, f v = 1 := by
    rw [finsupp_sum_eq_of_subset (s := {.orig 4, .orig 1, .orig 2, .orig 5, .orig 7, .orig 8})
      (fun v hv ↦ by
        simp only [f, joinB14PrimeFinsupp, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2.1,
          Ne.symm h.2.2.2.2.1, Ne.symm h.2.2.2.2.2] at hv)]
    have hval (v : CP2SubdivVertex) : f v =
        (if (.orig 4 : CP2SubdivVertex) = v then w5 else 0) +
        (if (.orig 1 : CP2SubdivVertex) = v then w2 else 0) +
        (if (.orig 2 : CP2SubdivVertex) = v then w3 else 0) +
        (if (.orig 5 : CP2SubdivVertex) = v then w6 else 0) +
        (if (.orig 7 : CP2SubdivVertex) = v then w8 else 0) +
        (if (.orig 8 : CP2SubdivVertex) = v then w9 else 0) := by
      simp only [f, joinB14PrimeFinsupp, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, w5, w2, w3, w6, w8, w9]
      split_ifs <;> ring
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hval, ↓reduceIte, CP2SubdivVertex.orig.injEq, Fin.reduceEq, add_zero, zero_add]
    dsimp [w8, w9]; linarith
  have hne : f.support.Nonempty := Finsupp.support_nonempty_iff.2 fun hf0 ↦ by
    have : ∑ v ∈ f.support, f v = 0 := by rw [hf0]; simp
    linarith
  exact ⟨realization_mem_of_finsupp hnonneg hsum (facet_B14Prime_mem_cp2NineSubdiv τ hτ) hsupp,
    ⟨hne, τ, hτ, hsupp⟩⟩
/-- Join-coordinate parameterization `PrimeCoords → B14PrimeSet` of the prism `B_{14}'`. -/
def joinB14Prime (q : PrimeCoords) : B14PrimeSet :=
  ⟨⟨joinB14PrimeFinsupp q, (joinB14PrimeFinsupp_mem q).1⟩, (joinB14PrimeFinsupp_mem q).2⟩
/-- Inverse join-coordinate map `B14PrimeSet → PrimeCoords` recovering `(p, e, μ)`. -/
def invJoinB14Prime (x : B14PrimeSet) : PrimeCoords :=
  let μ := x.1.1 (.orig 4) + x.1.1 (.orig 1) + x.1.1 (.orig 2) + x.1.1 (.orig 5)
  let p := -(3 / 2 : ℝ) * x.1.1 (.orig 4) - (1 / 2 : ℝ) * x.1.1 (.orig 1) +
    (1 / 2 : ℝ) * x.1.1 (.orig 2) + (3 / 2 : ℝ) * x.1.1 (.orig 5)
  let e := -x.1.1 (.orig 7) + x.1.1 (.orig 8)
  have hnn (v : CP2SubdivVertex) : 0 ≤ x.1.1 v :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 v
  have htot : μ + (x.1.1 (.orig 7) + x.1.1 (.orig 8)) = 1 := by
    obtain ⟨_, τ, hτ, hsub⟩ := x.2
    have hxsum : ∑ v ∈ x.1.1.support, x.1.1 v = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv x.1
    rw [finsupp_sum_eq_of_subset (hsub.trans (show τ ⊆ {.orig 4, .orig 1, .orig 2,
      .orig 5, .orig 7, .orig 8} by
      rw [B14PrimeFacets_def] at hτ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl <;> decide))] at hxsum
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hxsum
    dsimp [μ]; linarith
  ⟨(p, e, μ),
    ⟨by dsimp [μ]; linarith [hnn (.orig 4), hnn (.orig 1), hnn (.orig 2), hnn (.orig 5)],
     by linarith [hnn (.orig 7), hnn (.orig 8)],
     abs_le.2 ⟨by
       dsimp [p, μ]
       linarith [hnn (.orig 4), hnn (.orig 1), hnn (.orig 2), hnn (.orig 5)],
       by
         dsimp [p, μ]
         linarith [hnn (.orig 4), hnn (.orig 1), hnn (.orig 2), hnn (.orig 5)]⟩,
     abs_le.2 ⟨by dsimp [e]; linarith [hnn (.orig 7), hnn (.orig 8)],
       by dsimp [e]; linarith [hnn (.orig 7), hnn (.orig 8)]⟩⟩⟩
/-- Radial contraction in `PrimeCoords` from `x` toward the midpoint `(0, 0, 1/2)`. -/
def coneB14PrimeCoords (r : Set.Icc (0 : ℝ) 1) (x : B14PrimeSet) : PrimeCoords :=
  let q := invJoinB14Prime x
  let μr := (1 - r.1) * (1 / 2 : ℝ) + r.1 * q.1.2.2
  have hr0 := r.2.1; have hr1 := r.2.2; have h1r : 0 ≤ 1 - r.1 := sub_nonneg.2 hr1
  have hμ0 := q.2.1; have hμ1 := q.2.2.1
  have hp_b := abs_le.1 q.2.2.2.1; have he_b := abs_le.1 q.2.2.2.2
  ⟨(r.1 * q.1.1, r.1 * q.1.2.1, μr),
    ⟨by dsimp [μr]; nlinarith, by dsimp [μr]; nlinarith,
     abs_le.2 ⟨by dsimp [μr]; nlinarith, by dsimp [μr]; nlinarith⟩,
     abs_le.2 ⟨by dsimp [μr]; nlinarith, by dsimp [μr]; nlinarith⟩⟩⟩
/-- Join-coordinate coning map `[0, 1] × B14PrimeSet → B14PrimeSet` to `[[23][89]]`. -/
def coneB14Prime (r : Set.Icc (0 : ℝ) 1) (x : B14PrimeSet) : B14PrimeSet :=
  joinB14Prime (coneB14PrimeCoords r x)
lemma bary2389_mem_B14PrimeSet : bary2389 ∈ B14PrimeSet := by
  refine ⟨Finsupp.support_nonempty_iff.2 fun h0 ↦ ?_,
    {.orig 1, .orig 2, .orig 7, .orig 8}, by rw [B14PrimeFacets_def]; simp, fun v hv ↦ ?_⟩
  · have := congrArg (fun g : CP2SubdivVertex →₀ ℝ ↦ g (.orig 1)) h0
    simp [bary2389] at this
  · simp only [bary2389, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2] at hv
lemma a14PrimeLoop_mem_B14PrimeSet (u : Circle) :
    (a14PrimeLoop u : AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈ B14PrimeSet := by
  obtain ⟨r, hr0, hr1, -, hloop⟩ := hexLineLoop_equivIco 0 basePrimeHex u
  change (hexLineLoop basePrimeHex u : AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈ _
  rw [hloop]
  set x : hexPlane := basePrimeHex + (-r) • diagDirHex
  have hu1 : u1Hex x = 1 - 3 * r := by
    change (4 * (-1 / 2 + (-r) * 1) + 5 * (1 + (-r) * 1)) / 3 = 1 - 3 * r; ring
  have hu2 : u2Hex x = -1 / 2 - 2 * r := by
    change (5 * (-1 / 2 + (-r) * 1) + (1 + (-r) * 1)) / 3 = -1 / 2 - 2 * r; ring
  have pr {m₁ m₂ : ℤ} {b : Bool} (τ : Finset CP2SubdivVertex)
      (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < m₁ + 1)
      (h2a : (m₂ : ℝ) ≤ u2Hex x) (h2b : u2Hex x < m₂ + 1)
      (hb : if b then ¬(u2Hex x - m₂ ≤ u1Hex x - m₁) else u2Hex x - m₂ ≤ u1Hex x - m₁)
      (hτ : τ ∈ B14PrimeFacets := by rw [B14PrimeFacets_def]; simp)
      (hsub : (torus7Facet (intToFin7 (m₁ + 2 * m₂), b)).image b147VertexEmbed ⊆ τ := by decide) :=
    hexPlane_mem_B14Prime_of_bounds h1a h1b h2a h2b hb hτ hsub
  by_cases hr_zero : r = 0
  · exact pr (m₁ := 1) (m₂ := -1) (b := true) {.orig 1, .orig 2, .orig 7, .orig 8}
      (by rw [hu1, hr_zero]; norm_num) (by rw [hu1, hr_zero]; norm_num)
      (by rw [hu2, hr_zero]; norm_num) (by rw [hu2, hr_zero]; norm_num)
      (by simp only [↓reduceIte]; rw [hu1, hu2, hr_zero]; norm_num)
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    by_cases h14 : r ≤ 1 / 4
    · exact pr (m₁ := 0) (m₂ := -1) (b := false) {.orig 1, .orig 2, .orig 7, .orig 8}
        (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
        (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
        (by rw [hu1, hu2]; push_cast; linarith)
    · by_cases h13 : r ≤ 1 / 3
      · exact pr (m₁ := 0) (m₂ := -2) (b := true) {.orig 2, .orig 5, .orig 7, .orig 8}
          (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
          (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
          (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro _; linarith)
      · by_cases h12 : r ≤ 1 / 2
        · exact pr (m₁ := -1) (m₂ := -2) (b := false) {.orig 2, .orig 5, .orig 7, .orig 8}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by rw [hu1, hu2]; push_cast; linarith)
        · by_cases h23 : r ≤ 2 / 3
          · exact pr (m₁ := -1) (m₂ := -2) (b := true) {.orig 4, .orig 1, .orig 7, .orig 8}
              (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
              (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
              (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro _; linarith)
          · by_cases h34 : r ≤ 3 / 4
            · exact pr (m₁ := -2) (m₂ := -2) (b := false) {.orig 4, .orig 1, .orig 7, .orig 8}
                (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
                (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
                (by rw [hu1, hu2]; push_cast; linarith)
            · exact pr (m₁ := -2) (m₂ := -3) (b := true) {.orig 1, .orig 2, .orig 7, .orig 8}
                (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
                (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
                (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro _; linarith)
/-- The boundary loop `a₁₄' : Circle → B14PrimeSet` valued in `B14PrimeSet`. -/
def a14PrimeLoopB14Prime (u : Circle) : B14PrimeSet :=
  ⟨(a14PrimeLoop u : AbstractSimplicialComplex.Realization cp2NineSubdiv),
    a14PrimeLoop_mem_B14PrimeSet u⟩
lemma continuous_a14PrimeLoopB14Prime : Continuous a14PrimeLoopB14Prime :=
  Continuous.subtype_mk (continuous_subtype_val.comp a14PrimeLoop.continuous)
    a14PrimeLoop_mem_B14PrimeSet
lemma continuous_joinB14Prime : Continuous joinB14Prime := by
  have hbranch (τ : Finset CP2SubdivVertex) (hτ : τ ∈ B14PrimeFacets) (P : Set PrimeCoords)
      (hsub : ∀ q : ↥P, (joinB14Prime q.1).1.1.support ⊆ τ) : ContinuousOn joinB14Prime P := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk (continuous_to_realization_of_subset τ
      (facet_B14Prime_mem_cp2NineSubdiv τ hτ) _ (fun q ↦ hsub q) (fun v ↦ ?_)) _
    change Continuous (fun q : ↥P ↦ joinB14PrimeFinsupp q.1 v)
    dsimp [joinB14PrimeFinsupp]; fun_prop
  have h1 : ContinuousOn joinB14Prime {q : PrimeCoords | q.1.1 ≤ -(1 / 2 : ℝ) * q.1.2.2} := by
    refine hbranch {.orig 4, .orig 1, .orig 7, .orig 8}
      (by rw [B14PrimeFacets_def]; simp) _ fun q v hv ↦ ?_
    have hle : q.1.1.1 ≤ -(1 / 2 : ℝ) * q.1.1.2.2 := q.2
    simp only [joinB14Prime, joinB14PrimeFinsupp, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hv
    have h3 : max 0 (min (q.1.1.1 + 1 / 2 * q.1.1.2.2) (3 / 2 * q.1.1.2.2 - q.1.1.1)) = 0 :=
      max_eq_left (min_le_of_left_le (by linarith))
    have h6 : max 0 (q.1.1.1 - 1 / 2 * q.1.1.2.2) = 0 := max_eq_left (by linarith [q.1.2.1])
    rw [h3, h6] at hv; simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2] at hv
  have h2 : ContinuousOn joinB14Prime {q : PrimeCoords | -(1 / 2 : ℝ) * q.1.2.2 ≤ q.1.1 ∧
      q.1.1 ≤ (1 / 2 : ℝ) * q.1.2.2} := by
    refine hbranch {.orig 1, .orig 2, .orig 7, .orig 8}
      (by rw [B14PrimeFacets_def]; simp) _ fun q v hv ↦ ?_
    obtain ⟨hle1, hle2⟩ : -(1 / 2 : ℝ) * q.1.1.2.2 ≤ q.1.1.1 ∧ q.1.1.1 ≤ (1 / 2 : ℝ) * q.1.1.2.2 :=
      q.2
    simp only [joinB14Prime, joinB14PrimeFinsupp, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hv
    have h4 : max 0 (-(1 / 2) * q.1.1.2.2 - q.1.1.1) = 0 := max_eq_left (by linarith)
    have h6 : max 0 (q.1.1.1 - 1 / 2 * q.1.1.2.2) = 0 := max_eq_left (by linarith)
    rw [h4, h6] at hv; simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2] at hv
  have h3 : ContinuousOn joinB14Prime {q : PrimeCoords | (1 / 2 : ℝ) * q.1.2.2 ≤ q.1.1} := by
    refine hbranch {.orig 2, .orig 5, .orig 7, .orig 8}
      (by rw [B14PrimeFacets_def]; simp) _ fun q v hv ↦ ?_
    have hge : (1 / 2 : ℝ) * q.1.1.2.2 ≤ q.1.1.1 := q.2
    simp only [joinB14Prime, joinB14PrimeFinsupp, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hv
    have h4 : max 0 (-(1 / 2) * q.1.1.2.2 - q.1.1.1) = 0 := max_eq_left (by linarith [q.1.2.1])
    have h1' : max 0 (min (q.1.1.1 + 3 / 2 * q.1.1.2.2) (1 / 2 * q.1.1.2.2 - q.1.1.1)) = 0 :=
      max_eq_left (min_le_of_right_le (by linarith))
    rw [h4, h1'] at hv; simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2] at hv
  have hp : Continuous (fun q : PrimeCoords ↦ q.1.1) := continuous_fst.comp continuous_subtype_val
  have hμ : Continuous (fun q : PrimeCoords ↦ q.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have h23 : ContinuousOn joinB14Prime {q : PrimeCoords | -(1 / 2 : ℝ) * q.1.2.2 ≤ q.1.1} := by
    have hunion : {q : PrimeCoords | -(1 / 2 : ℝ) * q.1.2.2 ≤ q.1.1} =
        ({q : PrimeCoords | -(1 / 2 : ℝ) * q.1.2.2 ≤ q.1.1} ∩
          {q | q.1.1 ≤ (1 / 2 : ℝ) * q.1.2.2}) ∪
        ({q : PrimeCoords | -(1 / 2 : ℝ) * q.1.2.2 ≤ q.1.1} ∩
          {q | (1 / 2 : ℝ) * q.1.2.2 ≤ q.1.1}) := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
      exact ⟨fun h ↦ (le_total q.1.1 ((1 / 2 : ℝ) * q.1.2.2)).imp (⟨h, ·⟩) (⟨h, ·⟩),
        fun h ↦ h.elim And.left And.left⟩
    rw [hunion]
    exact (h2.mono fun _ h ↦ h).union_of_isClosed (h3.mono fun _ h ↦ h.2)
      ((isClosed_le (continuous_const.mul hμ) hp).inter (isClosed_le hp (continuous_const.mul hμ)))
      ((isClosed_le (continuous_const.mul hμ) hp).inter (isClosed_le (continuous_const.mul hμ) hp))
  have huniv : (Set.univ : Set PrimeCoords) =
      {q : PrimeCoords | q.1.1 ≤ -(1 / 2 : ℝ) * q.1.2.2} ∪
      {q : PrimeCoords | -(1 / 2 : ℝ) * q.1.2.2 ≤ q.1.1} := by ext q; simp [le_total]
  rw [← continuousOn_univ, huniv]
  exact h1.union_of_isClosed h23 (isClosed_le hp (continuous_const.mul hμ))
    (isClosed_le (continuous_const.mul hμ) hp)

lemma continuous_invJoinB14Prime : Continuous invJoinB14Prime := by
  have hc (v : CP2SubdivVertex) : Continuous (fun x : B14PrimeSet ↦ x.1.1 v) :=
    (continuous_realization_apply v).comp continuous_subtype_val
  refine Continuous.subtype_mk ?_ (fun x ↦ (invJoinB14Prime x).2)
  have hp : Continuous (fun x : B14PrimeSet ↦
      -(3 / 2 : ℝ) * x.1.1 (.orig 4) - (1 / 2 : ℝ) * x.1.1 (.orig 1) +
        (1 / 2 : ℝ) * x.1.1 (.orig 2) + (3 / 2 : ℝ) * x.1.1 (.orig 5)) :=
    ((((continuous_const.mul (hc (.orig 4))).sub (continuous_const.mul (hc (.orig 1)))).add
      (continuous_const.mul (hc (.orig 2)))).add (continuous_const.mul (hc (.orig 5))))
  have he : Continuous (fun x : B14PrimeSet ↦ -x.1.1 (.orig 7) + x.1.1 (.orig 8)) :=
    (hc (.orig 7)).neg.add (hc (.orig 8))
  have hμ : Continuous (fun x : B14PrimeSet ↦
      x.1.1 (.orig 4) + x.1.1 (.orig 1) + x.1.1 (.orig 2) + x.1.1 (.orig 5)) :=
    (((hc (.orig 4)).add (hc (.orig 1))).add (hc (.orig 2))).add (hc (.orig 5))
  exact hp.prodMk (he.prodMk hμ)

lemma continuous_coneB14PrimeCoords :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × B14PrimeSet ↦ coneB14PrimeCoords p.1 p.2) := by
  refine Continuous.subtype_mk ?_ (fun p ↦ (coneB14PrimeCoords p.1 p.2).2)
  have hr : Continuous (fun p : Set.Icc (0 : ℝ) 1 × B14PrimeSet ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hq : Continuous (fun p : Set.Icc (0 : ℝ) 1 × B14PrimeSet ↦ (invJoinB14Prime p.2).1) :=
    continuous_subtype_val.comp (continuous_invJoinB14Prime.comp continuous_snd)
  have hp : Continuous (fun p : Set.Icc (0 : ℝ) 1 × B14PrimeSet ↦
      p.1.1 * (invJoinB14Prime p.2).1.1) := hr.mul (continuous_fst.comp hq)
  have he : Continuous (fun p : Set.Icc (0 : ℝ) 1 × B14PrimeSet ↦
      p.1.1 * (invJoinB14Prime p.2).1.2.1) :=
    hr.mul (continuous_fst.comp (continuous_snd.comp hq))
  have hμ : Continuous (fun p : Set.Icc (0 : ℝ) 1 × B14PrimeSet ↦
      (1 - p.1.1) * (1 / 2 : ℝ) + p.1.1 * (invJoinB14Prime p.2).1.2.2) :=
    ((continuous_const.sub hr).mul continuous_const).add
      (hr.mul (continuous_snd.comp (continuous_snd.comp hq)))
  exact hp.prodMk (he.prodMk hμ)

lemma continuous_coneB14Prime :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × B14PrimeSet ↦ coneB14Prime p.1 p.2) :=
  continuous_joinB14Prime.comp continuous_coneB14PrimeCoords

lemma coneB14Prime_zero (x : B14PrimeSet) :
    coneB14Prime ⟨0, le_rfl, zero_le_one⟩ x = ⟨bary2389, bary2389_mem_B14PrimeSet⟩ := by
  apply Subtype.ext; apply Subtype.ext; ext v
  change joinB14PrimeFinsupp _ v = bary2389.1 v
  simp [coneB14PrimeCoords, joinB14PrimeFinsupp, bary2389]; norm_num

lemma continuous_coneB14Prime_a14PrimeLoop :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦
      coneB14Prime p.1 (a14PrimeLoopB14Prime p.2)) := by
  have hq : Continuous (fun u : Circle ↦ (invJoinB14Prime (a14PrimeLoopB14Prime u)).1) :=
    continuous_subtype_val.comp
      (continuous_invJoinB14Prime.comp continuous_a14PrimeLoopB14Prime)
  have hr : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  refine continuous_joinB14Prime.comp (Continuous.subtype_mk ?_ _)
  have hp : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦
      p.1.1 * (invJoinB14Prime (a14PrimeLoopB14Prime p.2)).1.1) :=
    hr.mul ((continuous_fst.comp hq).comp continuous_snd)
  have he : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦
      p.1.1 * (invJoinB14Prime (a14PrimeLoopB14Prime p.2)).1.2.1) :=
    hr.mul ((continuous_fst.comp (continuous_snd.comp hq)).comp continuous_snd)
  have hμ : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦
      (1 - p.1.1) * (1 / 2 : ℝ) +
        p.1.1 * (invJoinB14Prime (a14PrimeLoopB14Prime p.2)).1.2.2) :=
    ((continuous_const.sub hr).mul continuous_const).add
      (hr.mul ((continuous_snd.comp (continuous_snd.comp hq)).comp continuous_snd))
  exact hp.prodMk (he.prodMk hμ)

/-- Polar parameterization `D² → B14PrimeSet` of the disk `D_{14}'`. -/
def diskMapD14Prime : C(Metric.closedBall (0 : ℂ) 1, B14PrimeSet) :=
  radialConeMap
    (fun r u ↦ coneB14Prime r (a14PrimeLoopB14Prime u))
    ⟨bary2389, bary2389_mem_B14PrimeSet⟩
    continuous_coneB14Prime_a14PrimeLoop
    (fun _ ↦ coneB14Prime_zero _)

/-- The disk `D_{14}'` obtained by coning `a14PrimeLoop` to `[[23][89]]`
(`CP2paper.tex` line 620). -/
def diskD14Prime : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  Set.range (Subtype.val ∘ diskMapD14Prime)

theorem diskD14Prime_subset_B14PrimeSet : diskD14Prime ⊆ B14PrimeSet := by
  rintro _ ⟨w, rfl⟩; exact (diskMapD14Prime w).2

theorem diskD14Prime_subset_B14Set : diskD14Prime ⊆ B14Set :=
  diskD14Prime_subset_B14PrimeSet.trans b14PrimeSet_subset_B14Set

lemma invJoinB14Prime_joinB14Prime (q : PrimeCoords) :
    invJoinB14Prime (joinB14Prime q) = q := by
  apply Subtype.ext
  have h1 : (joinB14Prime q).1.1 (.orig 4) = max 0 (-(1 / 2 : ℝ) * q.1.2.2 - q.1.1) := by
    simp [joinB14Prime, joinB14PrimeFinsupp]
  have h2 : (joinB14Prime q).1.1 (.orig 1) =
      max 0 (min (q.1.1 + (3 / 2 : ℝ) * q.1.2.2) ((1 / 2 : ℝ) * q.1.2.2 - q.1.1)) := by
    simp [joinB14Prime, joinB14PrimeFinsupp]
  have h3 : (joinB14Prime q).1.1 (.orig 2) =
      max 0 (min (q.1.1 + (1 / 2 : ℝ) * q.1.2.2) ((3 / 2 : ℝ) * q.1.2.2 - q.1.1)) := by
    simp [joinB14Prime, joinB14PrimeFinsupp]
  have h4 : (joinB14Prime q).1.1 (.orig 5) = max 0 (q.1.1 - (1 / 2 : ℝ) * q.1.2.2) := by
    simp [joinB14Prime, joinB14PrimeFinsupp]
  have h7 : (joinB14Prime q).1.1 (.orig 7) = (1 - q.1.2.2 - q.1.2.1) / 2 := by
    simp [joinB14Prime, joinB14PrimeFinsupp]
  have h8 : (joinB14Prime q).1.1 (.orig 8) = (1 - q.1.2.2 + q.1.2.1) / 2 := by
    simp [joinB14Prime, joinB14PrimeFinsupp]
  have hμ0 := q.2.1; have hp_b := abs_le.1 q.2.2.2.1
  by_cases hp1 : q.1.1 ≤ -(1 / 2 : ℝ) * q.1.2.2
  · rw [max_eq_right (by linarith)] at h1
    rw [min_eq_left (by linarith), max_eq_right (by linarith)] at h2
    rw [max_eq_left (min_le_of_left_le (by linarith))] at h3; rw [max_eq_left (by linarith)] at h4
    ext <;> simp only [invJoinB14Prime, h1, h2, h3, h4, h7, h8] <;> ring
  · by_cases hp2 : q.1.1 ≤ (1 / 2 : ℝ) * q.1.2.2
    · rw [max_eq_left (by linarith)] at h1
      rw [min_eq_right (by linarith), max_eq_right (by linarith)] at h2
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at h3
      rw [max_eq_left (by linarith)] at h4
      ext <;> simp only [invJoinB14Prime, h1, h2, h3, h4, h7, h8] <;> ring
    · rw [max_eq_left (by linarith)] at h1
      rw [max_eq_left (min_le_of_right_le (by linarith))] at h2
      rw [min_eq_right (by linarith), max_eq_right (by linarith)] at h3
      rw [max_eq_right (by linarith)] at h4
      ext <;> simp only [invJoinB14Prime, h1, h2, h3, h4, h7, h8] <;> ring

lemma joinB14Prime_invJoinB14Prime (x : B14PrimeSet) :
    joinB14Prime (invJoinB14Prime x) = x := by
  apply Subtype.ext; apply Subtype.ext; ext v
  change joinB14PrimeFinsupp (invJoinB14Prime x) v = x.1.1 v
  obtain ⟨_, τ, hτ, hsub⟩ := x.2
  have hxsum : ∑ u ∈ x.1.1.support, x.1.1 u = 1 :=
    AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv x.1
  have hzero : ∀ u ∉ τ, x.1.1 u = 0 := fun u hu ↦
    Finsupp.notMem_support_iff.1 fun hus ↦ hu (hsub hus)
  set c4 := x.1.1 (.orig 4); set c1 := x.1.1 (.orig 1); set c2 := x.1.1 (.orig 2)
  set c5 := x.1.1 (.orig 5); set c7 := x.1.1 (.orig 7); set c8 := x.1.1 (.orig 8)
  have hnn4 : 0 ≤ c4 := AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 (.orig 4)
  have hnn1 : 0 ≤ c1 := AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 (.orig 1)
  have hnn2 : 0 ≤ c2 := AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 (.orig 2)
  have hnn5 : 0 ≤ c5 := AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 (.orig 5)
  rw [B14PrimeFacets_def] at hτ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl
  · have h20 : c2 = 0 := hzero (.orig 2) (by decide)
    have h50 : c5 = 0 := hzero (.orig 5) (by decide)
    rw [finsupp_sum_eq_of_subset hsub] at hxsum
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hxsum
    have hsum4 : c4 + c1 + c7 + c8 = 1 := by dsimp [c4, c1, c7, c8]; linarith
    have hmax : max 0 (-(1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1) =
        -(1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1 :=
      max_eq_right (by dsimp [invJoinB14Prime]; linarith)
    have hmax2 : max 0 (min ((invJoinB14Prime x).1.1 + (3 / 2 : ℝ) * (invJoinB14Prime x).1.2.2)
        ((1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1)) =
        (invJoinB14Prime x).1.1 + (3 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 := by
      rw [min_eq_left (by dsimp [invJoinB14Prime]; linarith)]
      exact max_eq_right (by dsimp [invJoinB14Prime]; linarith)
    have hmax3 : max 0 (min ((invJoinB14Prime x).1.1 + (1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2)
        ((3 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1)) = 0 :=
      max_eq_left (le_trans (min_le_left _ _) (by dsimp [invJoinB14Prime]; linarith))
    have hmax4 : max 0 ((invJoinB14Prime x).1.1 - (1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2) = 0 :=
      max_eq_left (by dsimp [invJoinB14Prime]; linarith)
    rcases v with i | _ | _ | _ | _
    · simp only [joinB14PrimeFinsupp, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rw [hmax, hmax2, hmax3, hmax4]
      fin_cases i <;> norm_num <;>
        first
        | exact (hzero (.orig 0) (by decide)).symm
        | exact (hzero (.orig 3) (by decide)).symm
        | exact (hzero (.orig 6) (by decide)).symm
        | (dsimp [invJoinB14Prime, c4, c1, c7, c8] at hsum4 ⊢; linarith)
    all_goals
      simp only [joinB14PrimeFinsupp, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero,
        add_zero]
      exact (hzero _ (by decide)).symm
  · have h40 : c4 = 0 := hzero (.orig 4) (by decide)
    have h50 : c5 = 0 := hzero (.orig 5) (by decide)
    rw [finsupp_sum_eq_of_subset hsub] at hxsum
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hxsum
    have hsum4 : c1 + c2 + c7 + c8 = 1 := by dsimp [c1, c2, c7, c8]; linarith
    have hmax : max 0 (-(1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1) = 0 :=
      max_eq_left (by dsimp [invJoinB14Prime]; linarith)
    have hmax2 : max 0 (min ((invJoinB14Prime x).1.1 + (3 / 2 : ℝ) * (invJoinB14Prime x).1.2.2)
        ((1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1)) =
        (1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1 := by
      rw [min_eq_right (by dsimp [invJoinB14Prime]; linarith)]
      exact max_eq_right (by dsimp [invJoinB14Prime]; linarith)
    have hmax3 : max 0 (min ((invJoinB14Prime x).1.1 + (1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2)
        ((3 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1)) =
        (invJoinB14Prime x).1.1 + (1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 := by
      rw [min_eq_left (by dsimp [invJoinB14Prime]; linarith)]
      exact max_eq_right (by dsimp [invJoinB14Prime]; linarith)
    have hmax4 : max 0 ((invJoinB14Prime x).1.1 - (1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2) = 0 :=
      max_eq_left (by dsimp [invJoinB14Prime]; linarith)
    rcases v with i | _ | _ | _ | _
    · simp only [joinB14PrimeFinsupp, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rw [hmax, hmax2, hmax3, hmax4]
      fin_cases i <;> norm_num <;>
        first
        | exact (hzero (.orig 0) (by decide)).symm
        | exact (hzero (.orig 3) (by decide)).symm
        | exact (hzero (.orig 6) (by decide)).symm
        | (dsimp [invJoinB14Prime, c1, c2, c7, c8] at hsum4 ⊢; linarith)
    all_goals
      simp only [joinB14PrimeFinsupp, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero,
        add_zero]
      exact (hzero _ (by decide)).symm
  · have h40 : c4 = 0 := hzero (.orig 4) (by decide)
    have h10 : c1 = 0 := hzero (.orig 1) (by decide)
    rw [finsupp_sum_eq_of_subset hsub] at hxsum
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hxsum
    have hsum4 : c2 + c5 + c7 + c8 = 1 := by dsimp [c2, c5, c7, c8]; linarith
    have hmax : max 0 (-(1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1) = 0 :=
      max_eq_left (by dsimp [invJoinB14Prime]; linarith)
    have hmax2 : max 0 (min ((invJoinB14Prime x).1.1 + (3 / 2 : ℝ) * (invJoinB14Prime x).1.2.2)
        ((1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1)) = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (by dsimp [invJoinB14Prime]; linarith))
    have hmax3 : max 0 (min ((invJoinB14Prime x).1.1 + (1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2)
        ((3 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1)) =
        (3 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 - (invJoinB14Prime x).1.1 := by
      rw [min_eq_right (by dsimp [invJoinB14Prime]; linarith)]
      exact max_eq_right (by dsimp [invJoinB14Prime]; linarith)
    have hmax4 : max 0 ((invJoinB14Prime x).1.1 - (1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2) =
        (invJoinB14Prime x).1.1 - (1 / 2 : ℝ) * (invJoinB14Prime x).1.2.2 :=
      max_eq_right (by dsimp [invJoinB14Prime]; linarith)
    rcases v with i | _ | _ | _ | _
    · simp only [joinB14PrimeFinsupp, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rw [hmax, hmax2, hmax3, hmax4]
      fin_cases i <;> norm_num <;>
        first
        | exact (hzero (.orig 0) (by decide)).symm
        | exact (hzero (.orig 3) (by decide)).symm
        | exact (hzero (.orig 6) (by decide)).symm
        | (dsimp [invJoinB14Prime, c2, c5, c7, c8] at hsum4 ⊢; linarith)
    all_goals
      simp only [joinB14PrimeFinsupp, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero,
        add_zero]
      exact (hzero _ (by decide)).symm
lemma coneB14Prime_one (x : B14PrimeSet) :
    coneB14Prime ⟨1, zero_le_one, le_rfl⟩ x = x :=
  (congrArg joinB14Prime
    (Subtype.ext (by ext <;> dsimp [coneB14PrimeCoords] <;> ring))).trans
    (joinB14Prime_invJoinB14Prime x)
/-- Piecewise-linear radial scale on `B14PrimeSet`, vanishing on `B147Set` (`∂B_{14}`). -/
def primeScale (x : B14PrimeSet) : ℝ :=
  let q := (invJoinB14Prime x).1
  min (q.2.2 - (2 / 3 : ℝ) * |q.1|) (1 - q.2.2 - |q.2.1|)
lemma primeScale_nonneg (x : B14PrimeSet) : 0 ≤ primeScale x := by
  have hp := (invJoinB14Prime x).2.2.2.1
  have he := (invJoinB14Prime x).2.2.2.2
  dsimp only [primeScale]
  exact le_min (by linarith) (by linarith)
lemma primeScale_coneB14Prime (s : Set.Icc (0 : ℝ) 1) (x : B14PrimeSet) :
    primeScale (coneB14Prime s x) = (1 - s.1) * (1 / 2) + s.1 * primeScale x := by
  dsimp only [primeScale, coneB14Prime, coneB14PrimeCoords]
  rw [invJoinB14Prime_joinB14Prime, abs_mul, abs_of_nonneg s.2.1, abs_mul, abs_of_nonneg s.2.1]
  have h1 : (1 - s.1) * (1 / 2 : ℝ) + s.1 * (invJoinB14Prime x).1.2.2 -
      (2 / 3 : ℝ) * (s.1 * |(invJoinB14Prime x).1.1|) =
      (1 - s.1) * (1 / 2) +
        s.1 * ((invJoinB14Prime x).1.2.2 - (2 / 3) * |(invJoinB14Prime x).1.1|) := by ring
  have h2 : 1 - ((1 - s.1) * (1 / 2 : ℝ) + s.1 * (invJoinB14Prime x).1.2.2) -
      s.1 * |(invJoinB14Prime x).1.2.1| =
      (1 - s.1) * (1 / 2) +
        s.1 * (1 - (invJoinB14Prime x).1.2.2 - |(invJoinB14Prime x).1.2.1|) := by ring
  rw [h1, h2, min_add_add_left, mul_min_of_nonneg _ _ s.2.1]
lemma primeScale_eq_zero_of_mem_B147Set (x : B14PrimeSet) (hx : x.1 ∈ B147Set) :
    primeScale x = 0 := by
  have htot : (invJoinB14Prime x).1.2.2 + (x.1.1 (.orig 7) + x.1.1 (.orig 8)) = 1 := by
    obtain ⟨_, τ, hτ, hsub⟩ := x.2
    have hxsum : ∑ v ∈ x.1.1.support, x.1.1 v = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv x.1
    rw [finsupp_sum_eq_of_subset (hsub.trans (show τ ⊆ {.orig 4, .orig 1, .orig 2,
      .orig 5, .orig 7, .orig 8} by
      rw [B14PrimeFacets_def] at hτ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl <;> decide))] at hxsum
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hxsum
    dsimp only [invJoinB14Prime]; linarith
  have hnn (v : CP2SubdivVertex) : 0 ≤ x.1.1 v :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 v
  have hp := (invJoinB14Prime x).2.2.2.1
  have he := (invJoinB14Prime x).2.2.2.2
  rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff] at hx
  obtain ⟨_, t, ht, hsubt⟩ := hx
  have hz {v : CP2SubdivVertex} (hv : v ∉ t) : x.1.1 v = 0 :=
    Finsupp.notMem_support_iff.1 fun hvs ↦ hv (hsubt hvs)
  rw [B147Triangles_def] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (have h7 := hz (v := .orig 7) (by decide)
       have he0 : 1 - (invJoinB14Prime x).1.2.2 - |(invJoinB14Prime x).1.2.1| = 0 := by
         dsimp only [invJoinB14Prime] at htot ⊢
         rw [abs_of_nonneg (by linarith [h7, hnn (.orig 8)])]; linarith [h7]
       dsimp only [primeScale]; rw [he0, min_eq_right (by linarith [hp])])
    | (have h8 := hz (v := .orig 8) (by decide)
       have he0 : 1 - (invJoinB14Prime x).1.2.2 - |(invJoinB14Prime x).1.2.1| = 0 := by
         dsimp only [invJoinB14Prime] at htot ⊢
         rw [abs_of_nonpos (by linarith [h8, hnn (.orig 7)])]; linarith [h8]
       dsimp only [primeScale]; rw [he0, min_eq_right (by linarith [hp])])
    | (have h1 := hz (v := .orig 1) (by decide); have h2 := hz (v := .orig 2) (by decide)
       have h5 := hz (v := .orig 5) (by decide)
       have hp0 : (invJoinB14Prime x).1.2.2 - (2 / 3 : ℝ) * |(invJoinB14Prime x).1.1| = 0 := by
         dsimp only [invJoinB14Prime]
         rw [abs_of_nonpos (by linarith [h1, h2, h5, hnn (.orig 4)])]; linarith [h1, h2, h5]
       dsimp only [primeScale]; rw [hp0, min_eq_left (by linarith [he])])
    | (have h4 := hz (v := .orig 4) (by decide); have h1 := hz (v := .orig 1) (by decide)
       have h2 := hz (v := .orig 2) (by decide)
       have hp0 : (invJoinB14Prime x).1.2.2 - (2 / 3 : ℝ) * |(invJoinB14Prime x).1.1| = 0 := by
         dsimp only [invJoinB14Prime]
         rw [abs_of_nonneg (by linarith [h4, h1, h2, hnn (.orig 5)])]; linarith [h4, h1, h2]
       dsimp only [primeScale]; rw [hp0, min_eq_left (by linarith [he])])

lemma diskMapD14Prime_injective : Function.Injective diskMapD14Prime := by
  intro w₁ w₂ heq
  have hrad (w : Metric.closedBall (0 : ℂ) 1) :
      primeScale (diskMapD14Prime w) = (1 - ‖w.1‖) / 2 := by
    dsimp only [diskMapD14Prime, radialConeMap, ContinuousMap.comp_apply,
      paramRadialConeMap, ContinuousMap.coe_mk]
    rw [primeScale_coneB14Prime, primeScale_eq_zero_of_mem_B147Set _ (a14PrimeLoop _).2]; ring
  have hnorm : ‖w₁.1‖ = ‖w₂.1‖ := by
    have h1 := hrad w₁; have h2 := hrad w₂; rw [heq] at h1; linarith
  by_cases hw1 : w₁.1 = 0
  · exact Subtype.ext (hw1.trans (norm_eq_zero.1 (hnorm.symm.trans (by simp [hw1]))).symm)
  · have hw2 : w₂.1 ≠ 0 := fun h ↦ hw1 (norm_eq_zero.1 (hnorm.trans (by simp [h])))
    have hqeq := congrArg invJoinB14Prime heq
    dsimp only [diskMapD14Prime, radialConeMap, ContinuousMap.comp_apply,
      paramRadialConeMap, ContinuousMap.coe_mk, coneB14Prime, coneB14PrimeCoords] at hqeq
    rw [invJoinB14Prime_joinB14Prime, invJoinB14Prime_joinB14Prime] at hqeq
    have hq1 := congrArg (fun q : PrimeCoords ↦ q.1.1) hqeq
    have hq2 := congrArg (fun q : PrimeCoords ↦ q.1.2.1) hqeq
    have hq3 := congrArg (fun q : PrimeCoords ↦ q.1.2.2) hqeq
    dsimp only at hq1 hq2 hq3
    rw [hnorm] at hq1 hq2 hq3
    have hpos : (‖w₂.1‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hw2
    have hq_loop : invJoinB14Prime (a14PrimeLoopB14Prime (unitCircleOfComplex w₁.1)) =
        invJoinB14Prime (a14PrimeLoopB14Prime (unitCircleOfComplex w₂.1)) :=
      Subtype.ext (Prod.ext (mul_right_injective₀ hpos hq1)
        (Prod.ext (mul_right_injective₀ hpos hq2)
          (mul_right_injective₀ hpos (add_left_cancel hq3))))
    have ha := congrArg joinB14Prime hq_loop
    rw [joinB14Prime_invJoinB14Prime, joinB14Prime_invJoinB14Prime] at ha
    have ha' : a14PrimeLoop (unitCircleOfComplex w₁.1) = a14PrimeLoop (unitCircleOfComplex w₂.1) :=
      Subtype.ext (congrArg (fun p : B14PrimeSet ↦ p.1) ha)
    have hh := congrArg (fun p : B147Set ↦ (h147 p : ComplexProjectiveSpace 2)) ha'
    rw [h147_a14PrimeLoop_apply, h147_a14PrimeLoop_apply] at hh
    have hu : (unitCircleOfComplex w₁.1 : ℂ) = (unitCircleOfComplex w₂.1 : ℂ) := by
      simpa using congrArg (ratio 0 2) hh
    rw [unitCircleOfComplex_of_ne_zero hw1, unitCircleOfComplex_of_ne_zero hw2] at hu
    change w₁.1 / (‖w₁.1‖ : ℂ) = w₂.1 / (‖w₂.1‖ : ℂ) at hu
    apply Subtype.ext; rw [hnorm] at hu
    exact (div_left_inj₀ (Complex.ofReal_ne_zero.2 hpos)).1 hu

/-- Closed `2`-disk homeomorphism `D² ≃ₜ D₁₄'`. -/
def diskD14PrimeHomeomorphDisk : Metric.closedBall (0 : ℂ) 1 ≃ₜ diskD14Prime :=
  let e : Metric.closedBall (0 : ℂ) 1 ≃ diskD14Prime :=
    Equiv.ofInjective (Subtype.val ∘ diskMapD14Prime)
      (Subtype.val_injective.comp diskMapD14Prime_injective)
  (Continuous.subtype_mk (continuous_subtype_val.comp diskMapD14Prime.continuous)
    (fun w ↦ mem_range_self w)).homeoOfEquivCompactToT2 (f := e)

private lemma circle_conj_eq_inv (u : Circle) : starRingEnd ℂ (u : ℂ) = ((u⁻¹ : Circle) : ℂ) := by
  rw [Circle.coe_inv, Complex.inv_eq_conj (Circle.norm_coe u)]

lemma subdivRealT_a14Loop (u : Circle) :
    (subdivRealT (a14Loop u) : AbstractSimplicialComplex.Realization cp2NineSubdiv) =
      (a14Loop u⁻¹ : AbstractSimplicialComplex.Realization cp2NineSubdiv) := by
  have h1 : (h147 ⟨subdivRealT (a14Loop u), subdivRealT_mem_B147Set (a14Loop u).2⟩ :
      ComplexProjectiveSpace 2) = (h147 (a14Loop u⁻¹) : ComplexProjectiveSpace 2) := by
    rw [h147_subdivRealT (a14Loop u).2, congrArg Subtype.val (h147_a14Loop u),
      congrArg Subtype.val (h147_a14Loop u⁻¹), coe_alpha14, coe_alpha14]
    have hc : tauComplex (affineParam 0 ![1, (u : ℂ)]) ∈ affineOpen 0 :=
      (conjHomeomorph_mem_affineOpen_iff 0 _).2 (by simp)
    refine (eq_iff_ratio_eq hc (by simp)).2 fun i ↦ ?_
    change ratio 0 ((0 : Fin 3).succAbove i) (conjHomeomorph 2 (affineParam 0 ![1, (u : ℂ)])) = _
    rw [ratio_conjHomeomorph]; fin_cases i <;> simp [circle_conj_eq_inv]
  exact congrArg Subtype.val (h147.injective (Subtype.ext h1))

lemma subdivRealT_a14PrimeLoop (u : Circle) :
    (subdivRealT (a14PrimeLoop u) : AbstractSimplicialComplex.Realization cp2NineSubdiv) =
      (a14PrimeLoop u⁻¹ : AbstractSimplicialComplex.Realization cp2NineSubdiv) := by
  have h1 : (h147 ⟨subdivRealT (a14PrimeLoop u), subdivRealT_mem_B147Set (a14PrimeLoop u).2⟩ :
      ComplexProjectiveSpace 2) = (h147 (a14PrimeLoop u⁻¹) : ComplexProjectiveSpace 2) := by
    rw [h147_subdivRealT (a14PrimeLoop u).2, h147_a14PrimeLoop_apply u, h147_a14PrimeLoop_apply u⁻¹]
    have hc : tauComplex (affineParam 0 ![-1, (u : ℂ)]) ∈ affineOpen 0 :=
      (conjHomeomorph_mem_affineOpen_iff 0 _).2 (by simp)
    refine (eq_iff_ratio_eq hc (by simp)).2 fun i ↦ ?_
    change ratio 0 ((0 : Fin 3).succAbove i) (conjHomeomorph 2 (affineParam 0 ![-1, (u : ℂ)])) = _
    rw [ratio_conjHomeomorph]; fin_cases i <;> simp [circle_conj_eq_inv]
  exact congrArg Subtype.val (h147.injective (Subtype.ext h1))

lemma closedBall_conj_mem {w : Metric.closedBall (0 : ℂ) 1} :
    starRingEnd ℂ w.1 ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (by simpa using mem_closedBall_zero_iff.1 w.2)

lemma subdivRealT_diskMapD14DoublePrime (w : Metric.closedBall (0 : ℂ) 1) :
    subdivRealT (diskMapD14DoublePrime w).1 =
      (diskMapD14DoublePrime ⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩).1 := by
  apply Subtype.ext; ext v
  dsimp only [diskMapD14DoublePrime, radialConeMap, ContinuousMap.comp_apply,
    paramRadialConeMap, ContinuousMap.coe_mk, coneMid14]
  rw [subdivRealT_val, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
  have hmid : vertexMid14.1.mapDomain subdivPermT = vertexMid14.1 := by
    ext z; simp [vertexMid14, AbstractSimplicialComplex.vertex_val, Finsupp.mapDomain_single,
      subdivPermT_mid14]
  have hnorm : ‖starRingEnd ℂ w.1‖ = ‖w.1‖ := by simp
  simp only [hmid, hnorm, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, unitCircleOfComplex_conj]
  have hl := congrArg (fun x : AbstractSimplicialComplex.Realization cp2NineSubdiv ↦ x.1 v)
    (subdivRealT_a14Loop (unitCircleOfComplex w.1))
  rw [subdivRealT_val] at hl; rw [hl]

lemma subdivPermT_orig_swaps :
    subdivPermT (.orig 4) = .orig 5 ∧ subdivPermT (.orig 5) = .orig 4 ∧
    subdivPermT (.orig 1) = .orig 2 ∧ subdivPermT (.orig 2) = .orig 1 ∧
    subdivPermT (.orig 7) = .orig 8 ∧ subdivPermT (.orig 8) = .orig 7 := by decide

lemma subdivRealT_diskMapD14Prime (w : Metric.closedBall (0 : ℂ) 1) :
    subdivRealT (diskMapD14Prime w).1 =
      (diskMapD14Prime ⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩).1 := by
  obtain ⟨h4, h5, h1, h2, h7, h8⟩ := subdivPermT_orig_swaps
  have hr_eq : (⟨‖starRingEnd ℂ w.1‖, norm_nonneg _,
      mem_closedBall_zero_iff.1 closedBall_conj_mem⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨‖w.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩ :=
    Subtype.ext (by simp)
  set u : Circle := unitCircleOfComplex w.1
  have hu : unitCircleOfComplex (starRingEnd ℂ w.1) = u⁻¹ := unitCircleOfComplex_conj w.1
  have hloop_T := subdivRealT_a14PrimeLoop u
  have hq_T : (invJoinB14Prime (a14PrimeLoopB14Prime u⁻¹)).1 =
      (-(invJoinB14Prime (a14PrimeLoopB14Prime u)).1.1,
       -(invJoinB14Prime (a14PrimeLoopB14Prime u)).1.2.1,
       (invJoinB14Prime (a14PrimeLoopB14Prime u)).1.2.2) := by
    have hv (k : CP2SubdivVertex) :
        (a14PrimeLoopB14Prime u⁻¹).1.1 k = (a14PrimeLoopB14Prime u).1.1 (subdivPermT k) := by
      change (a14PrimeLoop u⁻¹).1.1 k = _
      rw [← hloop_T, subdivRealT_val]
      nth_rw 1 [← subdivPermT.apply_symm_apply k]
      exact finsupp_mapDomain_apply_of_injective subdivPermT.injective (a14PrimeLoop u).1.1
        (subdivPermT.symm k)
    simp only [invJoinB14Prime, hv, h4, h5, h1, h2, h7, h8]; ext <;> dsimp only <;> ring
  apply Subtype.ext; ext v
  dsimp only [diskMapD14Prime, radialConeMap, ContinuousMap.comp_apply,
    paramRadialConeMap, ContinuousMap.coe_mk]
  rw [hr_eq, hu, subdivRealT_val]
  change (joinB14PrimeFinsupp _).mapDomain subdivPermT v = joinB14PrimeFinsupp _ v
  simp only [coneB14PrimeCoords, hq_T, joinB14PrimeFinsupp, Finsupp.mapDomain_add,
    Finsupp.mapDomain_smul, Finsupp.mapDomain_single, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, h4, h5, h1, h2, h7, h8, u]
  rw [min_comm (‖w.1‖ * _ + 3 / 2 * _), min_comm (‖w.1‖ * _ + 1 / 2 * _)]
  ring_nf

theorem subdivRealT_image_diskD14DoublePrime :
    subdivRealT '' diskD14DoublePrime = diskD14DoublePrime := by
  ext x; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩,
      (subdivRealT_diskMapD14DoublePrime w).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨(diskMapD14DoublePrime ⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩).1,
      ⟨⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩, rfl⟩, ?_⟩
    change subdivRealT (diskMapD14DoublePrime ⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩).1 =
      (diskMapD14DoublePrime w).1
    rw [subdivRealT_diskMapD14DoublePrime]
    congr 2; apply Subtype.ext; exact Complex.conj_conj w.1

theorem subdivRealT_image_diskD14Prime :
    subdivRealT '' diskD14Prime = diskD14Prime := by
  ext x; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩,
      (subdivRealT_diskMapD14Prime w).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨(diskMapD14Prime ⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩).1,
      ⟨⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩, rfl⟩, ?_⟩
    change subdivRealT (diskMapD14Prime ⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩).1 =
      (diskMapD14Prime w).1
    rw [subdivRealT_diskMapD14Prime]
    congr 2; apply Subtype.ext; exact Complex.conj_conj w.1
/-- The two disks `Δ₁₄' = {[1 : -1 : z] : ‖z‖ ≤ 1}` and `Δ₁₄'' = {[1 : 1 : z] : ‖z‖ ≤ 1}`. -/
def delta14Prime : Set (ComplexProjectiveSpace 2) :=
  {p | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ p = affineParam 0 ![-1, z]}
/-- The disk `Δ₁₄'' = {[1 : 1 : z] : ‖z‖ ≤ 1}` in `ℂℙ²`. -/
def delta14DoublePrime : Set (ComplexProjectiveSpace 2) :=
  {p | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ p = affineParam 0 ![1, z]}
/-- The complex disk slice `{[1 : c : z] : ‖z‖ ≤ 1}` in `ℂℙ²`. -/
def delta14Slice (c : ℂ) : Set (ComplexProjectiveSpace 2) :=
  {p | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ p = affineParam 0 ![c, z]}
lemma delta14Slice_subset_beta14 {c : ℂ} (hc : ‖c‖ = 1) : delta14Slice c ⊆ beta14 := by
  rintro p ⟨z, hz, rfl⟩
  exact (mem_beta14_iff_norm_ratio _).2 ⟨by simp, by simpa using hc, by simpa using hz⟩
/-- Closed `2`-disk homeomorphism `D² ≃ₜ delta14Slice c` for `‖c‖ = 1`. -/
def delta14SliceHomeomorphDisk {c : ℂ} (hc : ‖c‖ = 1) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ delta14Slice c where
  toFun z := ⟨affineParam 0 ![c, z.1], ⟨z.1, mem_closedBall_zero_iff.1 z.2, rfl⟩⟩
  invFun p :=
    ⟨ratio 0 2 p.1, mem_closedBall_zero_iff.2
      ((mem_beta14_iff_norm_ratio p.1).1 (delta14Slice_subset_beta14 hc p.2)).2.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv p := Subtype.ext <| by rcases p.2 with ⟨z, _, hp⟩; simp [hp]
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_affineParam 0).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact continuous_const
    · exact continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk
    ((continuousOn_ratio 0 2).comp_continuous continuous_subtype_val
      fun p ↦ ((mem_beta14_iff_norm_ratio p.1).1 (delta14Slice_subset_beta14 hc p.2)).1) _
theorem delta14Prime_subset_beta14 : delta14Prime ⊆ beta14 :=
  delta14Slice_subset_beta14 (by simp)
theorem delta14DoublePrime_subset_beta14 : delta14DoublePrime ⊆ beta14 :=
  delta14Slice_subset_beta14 (by simp)
/-- Closed `2`-disk homeomorphism `D² ≃ₜ Δ₁₄'`. -/
def delta14PrimeHomeomorphDisk : Metric.closedBall (0 : ℂ) 1 ≃ₜ delta14Prime :=
  delta14SliceHomeomorphDisk (by simp)
/-- Closed `2`-disk homeomorphism `D² ≃ₜ Δ₁₄''`. -/
def delta14DoublePrimeHomeomorphDisk : Metric.closedBall (0 : ℂ) 1 ≃ₜ delta14DoublePrime :=
  delta14SliceHomeomorphDisk (by simp)
lemma tauComplex_affineParam (u z : ℂ) :
    tauComplex (affineParam 0 ![u, z]) = affineParam 0 ![starRingEnd ℂ u, starRingEnd ℂ z] := by
  have hc : tauComplex (affineParam 0 ![u, z]) ∈ affineOpen 0 :=
    (conjHomeomorph_mem_affineOpen_iff 0 _).2 (by simp)
  refine (eq_iff_ratio_eq hc (by simp)).2 fun i ↦ ?_
  change ratio 0 ((0 : Fin 3).succAbove i) (conjHomeomorph 2 (affineParam 0 ![u, z])) = _
  rw [ratio_conjHomeomorph]; fin_cases i <;> simp
private lemma tauComplex_image_delta14Slice {c : ℂ} (hc : starRingEnd ℂ c = c) :
    tauComplex '' delta14Slice c = delta14Slice c := by
  ext p; rw [tauComplex.image_eq_preimage_symm]
  have hsym : (tauComplex.symm p : ComplexProjectiveSpace 2) = tauComplex p := by
    apply tauComplex.injective; simp [tauComplex_involutive]
  change tauComplex.symm p ∈ delta14Slice c ↔ p ∈ delta14Slice c; rw [hsym]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, hp⟩; refine ⟨starRingEnd ℂ z, by simpa using hz, ?_⟩
    have h := congrArg tauComplex hp
    rwa [tauComplex_involutive, tauComplex_affineParam, hc] at h
  · rintro ⟨z, hz, rfl⟩
    rw [tauComplex_affineParam, hc]
    exact ⟨starRingEnd ℂ z, by simpa using hz, rfl⟩
theorem tauComplex_image_delta14Prime : tauComplex '' delta14Prime = delta14Prime :=
  tauComplex_image_delta14Slice (by simp)
theorem tauComplex_image_delta14DoublePrime :
    tauComplex '' delta14DoublePrime = delta14DoublePrime :=
  tauComplex_image_delta14Slice (by simp)
theorem greyTriangle259_def : greyTriangle259 = {.orig 1, .orig 4, .orig 8} := rfl
theorem vertexMid14_def :
    vertexMid14 = AbstractSimplicialComplex.vertex cp2NineSubdiv .mid14 := rfl
theorem bary259_val : bary259.1 =
    (1 / 3 : ℝ) • Finsupp.single (.orig 1) 1 +
    (1 / 3 : ℝ) • Finsupp.single (.orig 4) 1 +
    (1 / 3 : ℝ) • Finsupp.single (.orig 8) 1 := rfl
theorem coneMid14_val (r : Set.Icc (0 : ℝ) 1) (x : B14DoublePrimeSet) :
    (coneMid14 r x).1.1 = (1 - r.1) • vertexMid14.1 + r.1 • x.1.1 := rfl
theorem coneB14Prime_val (r : Set.Icc (0 : ℝ) 1) (x : B14PrimeSet) :
    (coneB14Prime r x).1 = joinB14PrimeFinsupp (coneB14PrimeCoords r x) := rfl
theorem paramRadialConeMap_apply {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (g : P → Set.Icc (0 : ℝ) 1 → Circle → X) (x₀ : P → X)
    (hg : Continuous (fun q : (P × Set.Icc (0 : ℝ) 1) × Circle ↦ g q.1.1 q.1.2 q.2))
    (hg0 : ∀ p u, g p ⟨0, le_rfl, zero_le_one⟩ u = x₀ p)
    (q : P × Metric.closedBall (0 : ℂ) 1) :
    paramRadialConeMap g x₀ hg hg0 q =
      g q.1 ⟨‖q.2.1‖, norm_nonneg q.2.1, mem_closedBall_zero_iff.1 q.2.2⟩
        (unitCircleOfComplex q.2.1) := rfl
theorem diskMapD14DoublePrime_apply (w : Metric.closedBall (0 : ℂ) 1) :
    diskMapD14DoublePrime w =
      coneMid14 ⟨‖w.1‖, norm_nonneg w.1, mem_closedBall_zero_iff.1 w.2⟩
        ⟨(a14Loop (unitCircleOfComplex w.1) : AbstractSimplicialComplex.Realization cp2NineSubdiv),
          a14Loop_mem_B14DoublePrimeSet _⟩ := rfl
theorem diskMapD14Prime_apply (w : Metric.closedBall (0 : ℂ) 1) :
    diskMapD14Prime w =
      coneB14Prime ⟨‖w.1‖, norm_nonneg w.1, mem_closedBall_zero_iff.1 w.2⟩
        (a14PrimeLoopB14Prime (unitCircleOfComplex w.1)) := rfl
theorem invJoinB14Prime_val (x : B14PrimeSet) :
    (invJoinB14Prime x).1 =
      (-(3 / 2 : ℝ) * x.1.1 (.orig 4) - (1 / 2 : ℝ) * x.1.1 (.orig 1) +
        (1 / 2 : ℝ) * x.1.1 (.orig 2) + (3 / 2 : ℝ) * x.1.1 (.orig 5),
       -x.1.1 (.orig 7) + x.1.1 (.orig 8),
       x.1.1 (.orig 4) + x.1.1 (.orig 1) + x.1.1 (.orig 2) + x.1.1 (.orig 5)) := rfl
theorem primeScale_def (x : B14PrimeSet) :
    primeScale x =
      min ((invJoinB14Prime x).1.2.2 - (2 / 3 : ℝ) * |(invJoinB14Prime x).1.1|)
        (1 - (invJoinB14Prime x).1.2.2 - |(invJoinB14Prime x).1.2.1|) := rfl
theorem invJoinB14Prime_coneB14Prime_val (r : Set.Icc (0 : ℝ) 1) (x : B14PrimeSet) :
    (invJoinB14Prime (coneB14Prime r x)).1 =
      (r.1 * (invJoinB14Prime x).1.1, r.1 * (invJoinB14Prime x).1.2.1,
        (1 - r.1) * (1 / 2 : ℝ) + r.1 * (invJoinB14Prime x).1.2.2) := by
  rw [coneB14Prime, invJoinB14Prime_joinB14Prime]; rfl
end
end Papers.arxiv_2205_00595.ExplicitFoliation
