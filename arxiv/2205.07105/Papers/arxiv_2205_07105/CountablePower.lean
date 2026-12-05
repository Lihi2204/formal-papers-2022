module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Karassev, E. Shchepin, V. Valov, "On
   homogeneity of $\mathbb N^\tau$", arXiv:2205.07105, https://arxiv.org/abs/2205.07105.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ZeroDimBaire.ZeroDimSelection
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.PiNat

import PaperLib.Topology.ZeroDimBaire.PollardExtension
import Mathlib.Basic.Denumerable

/-!
# Countable-Power Fibered Homeomorphism Extension

This module formalizes Lemma 2.1 of Karassev--Shchepin--Valov (`arXiv:2205.07105`), extending a
fiber-compatible homeomorphism `f : P ≃ₜ K` between compact subsets `P, K : Set (X × (ℕ → ℕ))`
over a base autohomeomorphism `g : X ≃ₜ X` of a zero-dimensional Tychonoff space `X` to a global
autohomeomorphism `F : (X × (ℕ → ℕ)) ≃ₜ (X × (ℕ → ℕ))` covering `g`, together with its corollary
for arbitrary countably infinite coordinate index types `I`.

## Main declarations

* `Papers.arxiv_2205_07105.exists_homeomorph_prod_piNat_extending_isCompact`: Lemma 2.1 for
  compact subsets `P, K : Set (X × (ℕ → ℕ))` over a space `X` admitting a zero-dimensional
  compactification.
* `Papers.arxiv_2205_07105.exists_homeomorph_prod_countable_extending_isCompact`: extension of
  Lemma 2.1 to `X × (I → ℕ)` for any countably infinite index type `I`.

## Source correspondence

* `arXiv:2205.07105` (`main.tex`, Lemma 2.1, lines 195–236):
  fibered homeomorphism extension over `X × ℕ^{ℵ_0}` via Michael's zero-dimensional selection
  theorem, Pollard's homeomorphism extension theorem on `ℕ^ℕ`, and compact-metric extension
  (`exists_homeomorph_prod_piNat_extending_isCompact`,
  `exists_homeomorph_prod_countable_extending_isCompact`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07105

open Filter Function Set TopologicalSpace Topology
open scoped PiNat

/-- Local Baire metric space structure on `ℕ → ℕ` from `PiNat.metricSpace`. -/
noncomputable local instance instMetricSpacePiNat : MetricSpace (ℕ → ℕ) :=
  PiNat.metricSpace

local instance instBoundedSpacePiNat : @BoundedSpace (ℕ → ℕ) instMetricSpacePiNat.toBornology :=
  Metric.boundedSpace_iff.mpr ⟨1, PiNat.dist_le_one⟩

local instance instCompleteSpacePiNat :
    @CompleteSpace (ℕ → ℕ) instMetricSpacePiNat.toUniformSpace :=
  PiNat.completeSpace

section PatchingAndSlices

private lemma apply_subtype_homeo_eq {I : Type*} {U V : I → Set (ℕ → ℕ)}
    (h : ∀ i, U i ≃ₜ V i) {i j : I} (hij : i = j) (c : ℕ → ℕ)
    (hci : c ∈ U i) (hcj : c ∈ U j) :
    (h i ⟨c, hci⟩).1 = (h j ⟨c, hcj⟩).1 := by
  subst hij
  rfl

private lemma symm_apply_subtype_homeo_eq {I : Type*} {U V : I → Set (ℕ → ℕ)}
    (h : ∀ i, U i ≃ₜ V i) {i j : I} (hij : i = j) (d : ℕ → ℕ)
    (hdi : d ∈ V i) (hdj : d ∈ V j) :
    ((h i).symm ⟨d, hdi⟩).1 = ((h j).symm ⟨d, hdj⟩).1 := by
  subst hij
  rfl

/-- Patch a family of homeomorphisms `h i : U i ≃ₜ V i` across two pairwise disjoint clopen
partitions `(U i)_{i : I}` and `(V i)_{i : I}` of `Set.univ : Set (ℕ → ℕ)` into a global
autohomeomorphism of `ℕ → ℕ`. -/
private noncomputable def patchClopenHomeomorph {I : Type*}
    {U V : I → Set (ℕ → ℕ)} (hUc : ∀ i, IsClopen (U i)) (hVc : ∀ i, IsClopen (V i))
    (hUdisj : Pairwise (Disjoint on U)) (hVdisj : Pairwise (Disjoint on V))
    (hUcov : (⋃ i, U i) = Set.univ) (hVcov : (⋃ i, V i) = Set.univ)
    (h : ∀ i, U i ≃ₜ V i) : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) := by
  have hexU : ∀ c : ℕ → ℕ, ∃ i, c ∈ U i := fun c ↦ mem_iUnion.mp (hUcov ▸ mem_univ c)
  have hexV : ∀ d : ℕ → ℕ, ∃ i, d ∈ V i := fun d ↦ mem_iUnion.mp (hVcov ▸ mem_univ d)
  let idxU : (ℕ → ℕ) → I := fun c ↦ (hexU c).choose
  let idxV : (ℕ → ℕ) → I := fun d ↦ (hexV d).choose
  have hidxU : ∀ c, c ∈ U (idxU c) := fun c ↦ (hexU c).choose_spec
  have hidxV : ∀ d, d ∈ V (idxV d) := fun d ↦ (hexV d).choose_spec
  have hidxU_eq : ∀ {i c}, c ∈ U i → idxU c = i := by
    intro i c hc
    by_contra hne
    exact Set.disjoint_left.mp (hUdisj hne) (hidxU c) hc
  have hidxV_eq : ∀ {i d}, d ∈ V i → idxV d = i := by
    intro i d hd
    by_contra hne
    exact Set.disjoint_left.mp (hVdisj hne) (hidxV d) hd
  let toF : (ℕ → ℕ) → (ℕ → ℕ) := fun c ↦ (h (idxU c) ⟨c, hidxU c⟩).1
  let invF : (ℕ → ℕ) → (ℕ → ℕ) := fun d ↦ ((h (idxV d)).symm ⟨d, hidxV d⟩).1
  have htoF_on : ∀ i (u : U i), toF u.1 = (h i u).1 := fun i u ↦
    apply_subtype_homeo_eq h (hidxU_eq u.2) u.1 (hidxU u.1) u.2
  have hinvF_on : ∀ i (v : V i), invF v.1 = ((h i).symm v).1 := fun i v ↦
    symm_apply_subtype_homeo_eq h (hidxV_eq v.2) v.1 (hidxV v.1) v.2
  have hcont_to : Continuous toF := by
    rw [continuous_def]
    intro W hW
    have heq : toF ⁻¹' W =
        ⋃ i : I, (Subtype.val : U i → (ℕ → ℕ)) ''
          ((h i) ⁻¹' ((Subtype.val : V i → (ℕ → ℕ)) ⁻¹' W)) := by
      ext c
      simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists]
      constructor
      · intro hcW
        refine ⟨idxU c, c, hidxU c, ?_, rfl⟩
        simpa [htoF_on (idxU c) ⟨c, hidxU c⟩] using hcW
      · rintro ⟨i, c', hc', hmem, rfl⟩
        have h1 := htoF_on i ⟨c', hc'⟩
        change toF c' ∈ W
        rw [h1]
        exact hmem
    rw [heq]
    refine isOpen_iUnion fun i ↦ (hUc i).isOpen.isOpenMap_subtype_val _ ?_
    exact (h i).continuous.isOpen_preimage _ (hW.preimage continuous_subtype_val)
  have hcont_inv : Continuous invF := by
    rw [continuous_def]
    intro W hW
    have heq : invF ⁻¹' W =
        ⋃ i : I, (Subtype.val : V i → (ℕ → ℕ)) ''
          ((h i).symm ⁻¹' ((Subtype.val : U i → (ℕ → ℕ)) ⁻¹' W)) := by
      ext d
      simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists]
      constructor
      · intro hdW
        refine ⟨idxV d, d, hidxV d, ?_, rfl⟩
        simpa [hinvF_on (idxV d) ⟨d, hidxV d⟩] using hdW
      · rintro ⟨i, d', hd', hmem, rfl⟩
        have h1 := hinvF_on i ⟨d', hd'⟩
        change invF d' ∈ W
        rw [h1]
        exact hmem
    rw [heq]
    refine isOpen_iUnion fun i ↦ (hVc i).isOpen.isOpenMap_subtype_val _ ?_
    exact (h i).symm.continuous.isOpen_preimage _ (hW.preimage continuous_subtype_val)
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun c ↦ ?_
      right_inv := fun d ↦ ?_
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  · let i := idxU c
    have hv : toF c ∈ V i := (h i ⟨c, hidxU c⟩).2
    rw [hinvF_on i ⟨toF c, hv⟩]
    have h1 : (⟨toF c, hv⟩ : V i) = h i ⟨c, hidxU c⟩ := Subtype.ext (htoF_on i ⟨c, hidxU c⟩)
    rw [h1, Homeomorph.symm_apply_apply]
  · let i := idxV d
    have hu : invF d ∈ U i := ((h i).symm ⟨d, hidxV d⟩).2
    rw [htoF_on i ⟨invF d, hu⟩]
    have h1 : (⟨invF d, hu⟩ : U i) = (h i).symm ⟨d, hidxV d⟩ :=
      Subtype.ext (hinvF_on i ⟨d, hidxV d⟩)
    rw [h1, Homeomorph.apply_symm_apply]

private theorem patchClopenHomeomorph_apply {I : Type*}
    {U V : I → Set (ℕ → ℕ)} (hUc : ∀ i, IsClopen (U i)) (hVc : ∀ i, IsClopen (V i))
    (hUdisj : Pairwise (Disjoint on U)) (hVdisj : Pairwise (Disjoint on V))
    (hUcov : (⋃ i, U i) = Set.univ) (hVcov : (⋃ i, V i) = Set.univ)
    (h : ∀ i, U i ≃ₜ V i) {i : I} (u : U i) :
    patchClopenHomeomorph hUc hVc hUdisj hVdisj hUcov hVcov h u.1 = (h i u).1 := by
  have hi : (mem_iUnion.mp (hUcov ▸ mem_univ u.1)).choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hUdisj hne)
      (mem_iUnion.mp (hUcov ▸ mem_univ u.1)).choose_spec u.2
  exact apply_subtype_homeo_eq h hi u.1
    (mem_iUnion.mp (hUcov ▸ mem_univ u.1)).choose_spec u.2

private theorem patchClopenHomeomorph_image {I : Type*}
    {U V : I → Set (ℕ → ℕ)} (hUc : ∀ i, IsClopen (U i)) (hVc : ∀ i, IsClopen (V i))
    (hUdisj : Pairwise (Disjoint on U)) (hVdisj : Pairwise (Disjoint on V))
    (hUcov : (⋃ i, U i) = Set.univ) (hVcov : (⋃ i, V i) = Set.univ)
    (h : ∀ i, U i ≃ₜ V i) (i : I) :
    (patchClopenHomeomorph hUc hVc hUdisj hVdisj hUcov hVcov h : (ℕ → ℕ) → (ℕ → ℕ)) '' U i =
      V i := by
  ext d
  simp only [mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [patchClopenHomeomorph_apply hUc hVc hUdisj hVdisj hUcov hVcov h ⟨c, hc⟩]
    exact (h i ⟨c, hc⟩).2
  · intro hd
    let u : U i := (h i).symm ⟨d, hd⟩
    refine ⟨u.1, u.2, ?_⟩
    rw [patchClopenHomeomorph_apply hUc hVc hUdisj hVdisj hUcov hVcov h u]
    exact congrArg Subtype.val ((h i).apply_symm_apply ⟨d, hd⟩)

/-- Fiber slice `{ c : ℕ → ℕ | (x, c) ∈ P }` of a subset `P : Set (X × (ℕ → ℕ))`. -/
private def fiberSlice {X : Type*} (P : Set (X × (ℕ → ℕ))) (x : X) : Set (ℕ → ℕ) :=
  { c | (x, c) ∈ P }

private theorem isCompact_fiberSlice {X : Type*} [TopologicalSpace X] [T2Space X]
    {P : Set (X × (ℕ → ℕ))} (hP : IsCompact P) (x : X) :
    IsCompact (fiberSlice P x) := by
  have hcomp : IsCompact (P ∩ { p : X × (ℕ → ℕ) | p.1 = x }) :=
    hP.inter_right (isClosed_singleton.preimage continuous_fst)
  have heq : Prod.snd '' (P ∩ { p : X × (ℕ → ℕ) | p.1 = x }) = fiberSlice P x := by
    ext c
    simp only [mem_image, mem_inter_iff, mem_ofPred_eq, Prod.exists, exists_eq_right, fiberSlice]
  rw [← heq]
  exact hcomp.image continuous_snd

/-- Induced homeomorphism between clopen-restricted slices `U ∩ fiberSlice P x` and
`V ∩ fiberSlice K (g x)`. -/
private def restrictSliceHomeomorph {X : Type*} [TopologicalSpace X]
    {P K : Set (X × (ℕ → ℕ))} (f : P ≃ₜ K) (g : X ≃ₜ X)
    (hfg : ∀ z : P, g z.1.1 = (f z).1.1) (x : X) (U V : Set (ℕ → ℕ))
    (hmap : ∀ c (hcP : (x, c) ∈ P), c ∈ U → (f ⟨(x, c), hcP⟩).1.2 ∈ V)
    (hinv : ∀ d (hdK : (g x, d) ∈ K), d ∈ V → (f.symm ⟨(g x, d), hdK⟩).1.2 ∈ U) :
    ↑(U ∩ fiberSlice P x) ≃ₜ ↑(V ∩ fiberSlice K (g x)) where
  toFun u :=
    ⟨(f ⟨(x, u.1), u.2.2⟩).1.2,
      ⟨hmap u.1 u.2.2 u.2.1,
        by
          have h1 : (f ⟨(x, u.1), u.2.2⟩).1.1 = g x := (hfg ⟨(x, u.1), u.2.2⟩).symm
          have hmem : (f ⟨(x, u.1), u.2.2⟩).1 ∈ K := (f ⟨(x, u.1), u.2.2⟩).2
          have hpair : (g x, (f ⟨(x, u.1), u.2.2⟩).1.2) = (f ⟨(x, u.1), u.2.2⟩).1 :=
            Prod.ext h1.symm rfl
          change (g x, (f ⟨(x, u.1), u.2.2⟩).1.2) ∈ K
          rwa [hpair]⟩⟩
  invFun v :=
    ⟨(f.symm ⟨(g x, v.1), v.2.2⟩).1.2,
      ⟨hinv v.1 v.2.2 v.2.1,
        by
          have h1 : g (f.symm ⟨(g x, v.1), v.2.2⟩).1.1 = g x := by
            have := hfg (f.symm ⟨(g x, v.1), v.2.2⟩)
            rw [Homeomorph.apply_symm_apply] at this
            exact this
          have hx_eq : (f.symm ⟨(g x, v.1), v.2.2⟩).1.1 = x := g.injective h1
          have hmem : (f.symm ⟨(g x, v.1), v.2.2⟩).1 ∈ P := (f.symm ⟨(g x, v.1), v.2.2⟩).2
          have hpair : (x, (f.symm ⟨(g x, v.1), v.2.2⟩).1.2) =
              (f.symm ⟨(g x, v.1), v.2.2⟩).1 := Prod.ext hx_eq.symm rfl
          change (x, (f.symm ⟨(g x, v.1), v.2.2⟩).1.2) ∈ P
          rwa [hpair]⟩⟩
  left_inv u := by
    apply Subtype.ext
    have h1 : (⟨(g x, (f ⟨(x, u.1), u.2.2⟩).1.2),
        by
          have hfst : (f ⟨(x, u.1), u.2.2⟩).1.1 = g x := (hfg ⟨(x, u.1), u.2.2⟩).symm
          have hmem : (f ⟨(x, u.1), u.2.2⟩).1 ∈ K := (f ⟨(x, u.1), u.2.2⟩).2
          have hpair : (g x, (f ⟨(x, u.1), u.2.2⟩).1.2) = (f ⟨(x, u.1), u.2.2⟩).1 :=
            Prod.ext hfst.symm rfl
          rwa [hpair]⟩ : K) = f ⟨(x, u.1), u.2.2⟩ := by
      apply Subtype.ext
      exact Prod.ext (hfg ⟨(x, u.1), u.2.2⟩) rfl
    change (f.symm ⟨(g x, (f ⟨(x, u.1), u.2.2⟩).1.2), _⟩).1.2 = u.1
    rw [h1, Homeomorph.symm_apply_apply]
  right_inv v := by
    apply Subtype.ext
    have hfst : g (f.symm ⟨(g x, v.1), v.2.2⟩).1.1 = g x := by
      have := hfg (f.symm ⟨(g x, v.1), v.2.2⟩)
      rw [Homeomorph.apply_symm_apply] at this
      exact this
    have hx_eq : (f.symm ⟨(g x, v.1), v.2.2⟩).1.1 = x := g.injective hfst
    have h1 : (⟨(x, (f.symm ⟨(g x, v.1), v.2.2⟩).1.2),
        by
          have hmem : (f.symm ⟨(g x, v.1), v.2.2⟩).1 ∈ P := (f.symm ⟨(g x, v.1), v.2.2⟩).2
          have hpair : (x, (f.symm ⟨(g x, v.1), v.2.2⟩).1.2) =
              (f.symm ⟨(g x, v.1), v.2.2⟩).1 := Prod.ext hx_eq.symm rfl
          rwa [hpair]⟩ : P) = f.symm ⟨(g x, v.1), v.2.2⟩ := by
      apply Subtype.ext
      exact Prod.ext hx_eq.symm rfl
    change (f ⟨(x, (f.symm ⟨(g x, v.1), v.2.2⟩).1.2), _⟩).1.2 = v.1
    rw [h1, Homeomorph.apply_symm_apply]
  continuous_toFun := by
    have hemb : Continuous (fun u : ↑(U ∩ fiberSlice P x) ↦ (⟨(x, u.1), u.2.2⟩ : P)) :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    exact (continuous_snd.comp (continuous_subtype_val.comp (f.continuous.comp hemb))).subtype_mk _
  continuous_invFun := by
    have hemb : Continuous (fun v : ↑(V ∩ fiberSlice K (g x)) ↦ (⟨(g x, v.1), v.2.2⟩ : K)) :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    exact (continuous_snd.comp
      (continuous_subtype_val.comp (f.symm.continuous.comp hemb))).subtype_mk _

end PatchingAndSlices

section CountablePowerLemma

/-- **Lemma 2.1 (`arXiv:2205.07105`)**: Let `X` be a zero-dimensional Tychonoff space (i.e. a space
admitting a Hausdorff compactification of covering dimension `0`, `HasZeroDimCompactification X`),
and let `P, K : Set (X × (ℕ → ℕ))` be compact subsets. If `f : P ≃ₜ K` and `g : X ≃ₜ X` are
homeomorphisms satisfying `g z.1.1 = (f z).1.1` for all `z : P`, then `f` extends to an
autohomeomorphism `F : (X × (ℕ → ℕ)) ≃ₜ (X × (ℕ → ℕ))` such that `(F p).1 = g p.1` for all `p` and
`F z.1 = (f z).1` for all `z : P`. -/
theorem exists_homeomorph_prod_piNat_extending_isCompact
    {X : Type*} [TopologicalSpace X] (hX : TopologicalSpace.HasZeroDimCompactification X)
    {P K : Set (X × (ℕ → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    (f : P ≃ₜ K) (g : X ≃ₜ X) (hfg : ∀ z : P, g z.1.1 = (f z).1.1) :
    ∃ F : (X × (ℕ → ℕ)) ≃ₜ (X × (ℕ → ℕ)),
      (∀ p : X × (ℕ → ℕ), g p.1 = (F p).1) ∧ (∀ z : P, F z.1 = (f z).1) := by
  obtain ⟨hXT2, hXZero⟩ :=
    TopologicalSpace.hasZeroDimCompactification_iff_t2Space_and_zeroDimensionalSpace.mp hX
  let _ := hXT2
  let _ := hXZero
  let PX : Set X := Prod.fst '' P
  have hPX_comp : IsCompact PX := hP.image continuous_fst
  let _ : CompactSpace PX := isCompact_iff_compactSpace.mp hPX_comp
  let _ : ZeroDimensionalSpace PX := Topology.IsInducing.subtypeVal.zeroDimensionalSpace
  let Φ : PX → Set (Homeomorph.UniformBilateral (ℕ → ℕ)) := fun x ↦
    { h | ∀ c (hcP : (x.1, c) ∈ P), (f ⟨(x.1, c), hcP⟩).1 = (g x.1, h c) }
  have hΦ_ne : ∀ x : PX, (Φ x).Nonempty := by
    intro x
    have hPs : IsCompact (Set.univ ∩ fiberSlice P x.1) := by
      rw [Set.univ_inter]
      exact isCompact_fiberSlice hP x.1
    have hKs : IsCompact (Set.univ ∩ fiberSlice K (g x.1)) := by
      rw [Set.univ_inter]
      exact isCompact_fiberSlice hK (g x.1)
    let fx := restrictSliceHomeomorph f g hfg x.1 Set.univ Set.univ
      (fun _ _ _ ↦ mem_univ _) (fun _ _ _ ↦ mem_univ _)
    obtain ⟨hx, hhx⟩ := PiNat.exists_homeomorph_extending_isCompact hPs hKs fx
    refine ⟨⟨hx⟩, fun c hcP ↦ ?_⟩
    have hc_eq : hx c = (f ⟨(x.1, c), hcP⟩).1.2 := hhx ⟨c, ⟨mem_univ c, hcP⟩⟩
    exact Prod.ext (hfg ⟨(x.1, c), hcP⟩).symm hc_eq.symm
  have hΦ_closed : ∀ x : PX, IsClosed (Φ x) := by
    intro x
    have heq : Φ x = ⋂ (c : ℕ → ℕ) (hcP : (x.1, c) ∈ P),
        { h : Homeomorph.UniformBilateral (ℕ → ℕ) | h c = (f ⟨(x.1, c), hcP⟩).1.2 } := by
      ext h
      simp only [Φ, mem_ofPred_eq, mem_iInter]
      constructor
      · intro hh c hcP
        exact congrArg Prod.snd (hh c hcP).symm
      · intro hh c hcP
        exact Prod.ext (hfg ⟨(x.1, c), hcP⟩).symm (hh c hcP).symm
    rw [heq]
    refine isClosed_iInter fun c ↦ isClosed_iInter fun hcP ↦ ?_
    have hev : Continuous (fun h : Homeomorph.UniformBilateral (ℕ → ℕ) ↦ h c) :=
      Homeomorph.UniformBilateral.continuous_eval.comp (continuous_id.prodMk continuous_const)
    exact isClosed_singleton.preimage hev
  have hΦ_lhc : LowerHemicontinuous Φ := by
    intro x₀ W ⟨hW, h₀, hh₀Φ, hh₀W⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW h₀ hh₀W
    obtain ⟨I, hIcnt, hIne, U, hUc, hUne, hUdisj, hUcov, hUball⟩ :=
      h₀.exists_clopen_partition_dist_lt hε
    let V : I → Set (ℕ → ℕ) := fun i ↦ (h₀ : (ℕ → ℕ) → (ℕ → ℕ)) '' U i
    have hVc : ∀ i, IsClopen (V i) := fun i ↦
      ⟨h₀.toHomeomorph.isClosedMap _ (hUc i).isClosed,
       h₀.toHomeomorph.isOpenMap _ (hUc i).isOpen⟩
    have hVne : ∀ i, (V i).Nonempty := fun i ↦ (hUne i).image _
    have hVdisj : Pairwise (Disjoint on V) := fun i j hij ↦
      (Set.disjoint_image_iff h₀.toHomeomorph.injective).mpr (hUdisj hij)
    have hVcov : (⋃ i, V i) = Set.univ := by
      rw [← Set.image_iUnion, hUcov, Set.image_univ_of_surjective (EquivLike.surjective h₀)]
    have hPs₀ : IsCompact (fiberSlice P x₀.1) := isCompact_fiberSlice hP x₀.1
    obtain ⟨S, hScov⟩ := hPs₀.elim_finite_subcover U (fun i ↦ (hUc i).isOpen)
      (fun c _ ↦ by rw [hUcov]; exact mem_univ c)
    let Uout : Set (ℕ → ℕ) := ⋃ i ∉ S, U i
    have hUout_open : IsOpen Uout := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (hUc i).isOpen
    have hdisj_out : Disjoint P ({x₀.1} ×ˢ Uout) := by
      rw [Set.disjoint_left]
      rintro ⟨y, c⟩ hyP ⟨rfl, hcU⟩
      obtain ⟨i, hiS, hci⟩ := mem_iUnion₂.mp (hScov hyP)
      obtain ⟨j, hjnotS, hcj⟩ := mem_iUnion₂.mp hcU
      obtain rfl : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hUdisj hne) hci hcj
      exact hjnotS hiS
    have hUout_compl : Uoutᶜ = ⋃ i ∈ S, U i := by
      ext c
      simp only [Uout, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro hall
        obtain ⟨i, hci⟩ := mem_iUnion.mp (hUcov ▸ mem_univ c)
        by_cases hiS : i ∈ S
        · exact ⟨i, hiS, hci⟩
        · exact (hall i hiS hci).elim
      · rintro ⟨i, hiS, hci⟩ j hjnotS hcj
        obtain rfl : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hUdisj hne) hci hcj
        exact hjnotS hiS
    have hUout_closed : IsClosed Uout := by
      rw [← isOpen_compl_iff, hUout_compl]
      exact isOpen_biUnion fun i _ ↦ (hUc i).isOpen
    let badOut : Set X := Prod.fst '' (P ∩ (Set.univ ×ˢ Uout))
    have hbadOut_closed : IsClosed badOut :=
      ((hP.inter_right (isClosed_univ.prod hUout_closed)).image continuous_fst).isClosed
    have hx₀_not_badOut : x₀.1 ∉ badOut := by
      rintro ⟨⟨y, c⟩, ⟨hyP, _, hcU⟩, rfl⟩
      exact Set.disjoint_left.mp hdisj_out hyP ⟨rfl, hcU⟩
    let badPiece : I → Set X := fun i ↦
      Prod.fst '' (P ∩ { p : X × (ℕ → ℕ) | ∃ hp : p ∈ P, p.2 ∈ U i ∧ (f ⟨p, hp⟩).1.2 ∉ V i })
    have hbadPiece_closed : ∀ i ∈ S, IsClosed (badPiece i) := by
      intro i _
      let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP
      let B : Set P := { z : P | z.1.2 ∈ U i ∧ (f z).1.2 ∉ V i }
      have hB_closed : IsClosed B :=
        ((hUc i).isClosed.preimage (continuous_snd.comp continuous_subtype_val)).inter
          ((hVc i).isOpen.isClosed_compl.preimage
            (continuous_snd.comp (continuous_subtype_val.comp f.continuous)))
      have heq : badPiece i = (fun z : P ↦ z.1.1) '' B := by
        ext y
        simp only [badPiece, B, mem_image, mem_inter_iff, mem_ofPred_eq, Subtype.exists]
        constructor
        · rintro ⟨p, ⟨hp, _, hpU, hpV⟩, rfl⟩
          exact ⟨p, hp, ⟨hpU, hpV⟩, rfl⟩
        · rintro ⟨p, hp, ⟨hpU, hpV⟩, rfl⟩
          exact ⟨p, ⟨hp, hp, hpU, hpV⟩, rfl⟩
      rw [heq]
      exact (hB_closed.isCompact.image (continuous_fst.comp continuous_subtype_val)).isClosed
    have hx₀_not_badPiece : ∀ i ∈ S, x₀.1 ∉ badPiece i := by
      intro i _
      rintro ⟨⟨y, c⟩, ⟨hp, _, hpU, hpV⟩, rfl⟩
      have h1 := congrArg Prod.snd (hh₀Φ c hp)
      apply hpV
      rw [h1]
      exact mem_image_of_mem _ hpU
    let O : Set X := badOutᶜ ∩ ⋂ i ∈ S, (badPiece i)ᶜ
    have hO_open : IsOpen O :=
      hbadOut_closed.isOpen_compl.inter
        (S.finite_toSet.isOpen_biInter fun i hi ↦ (hbadPiece_closed i hi).isOpen_compl)
    have hx₀O : x₀.1 ∈ O :=
      ⟨hx₀_not_badOut, mem_iInter₂.mpr fun i hi ↦ hx₀_not_badPiece i hi⟩
    refine Filter.mem_of_superset
      ((hO_open.preimage continuous_subtype_val).mem_nhds hx₀O) fun x hx ↦ ?_
    obtain ⟨hx_not_out, hx_not_piece⟩ :
        x.1 ∈ badOutᶜ ∧ x.1 ∈ ⋂ i ∈ S, (badPiece i)ᶜ := hx
    have hx_in_S : ∀ c, (x.1, c) ∈ P → ∃ i ∈ S, c ∈ U i := by
      intro c hcP
      have hc_not_out : c ∉ Uout := fun hcU ↦
        hx_not_out ⟨(x.1, c), ⟨hcP, mem_univ _, hcU⟩, rfl⟩
      have hc_compl : c ∈ Uoutᶜ := hc_not_out
      rw [hUout_compl] at hc_compl
      obtain ⟨i, hiS, hci⟩ := mem_iUnion₂.mp hc_compl
      exact ⟨i, hiS, hci⟩
    have hmap_piece : ∀ i ∈ S, ∀ c (hcP : (x.1, c) ∈ P),
        c ∈ U i → (f ⟨(x.1, c), hcP⟩).1.2 ∈ V i := by
      intro i hiS c hcP hcU
      by_contra hnotV
      exact mem_iInter₂.mp hx_not_piece i hiS
        ⟨(x.1, c), ⟨hcP, hcP, hcU, hnotV⟩, rfl⟩
    have hinv_piece : ∀ i ∈ S, ∀ d (hdK : (g x.1, d) ∈ K),
        d ∈ V i → (f.symm ⟨(g x.1, d), hdK⟩).1.2 ∈ U i := by
      intro i hiS d hdK hdV
      let z : P := f.symm ⟨(g x.1, d), hdK⟩
      have hfz : (f z).1 = (g x.1, d) := congrArg Subtype.val (f.apply_symm_apply ⟨(g x.1, d), hdK⟩)
      have hzx : z.1.1 = x.1 := g.injective ((hfg z).trans (congrArg Prod.fst hfz))
      have hzP : (x.1, z.1.2) ∈ P := by
        rw [← hzx]
        exact z.2
      obtain ⟨j, hjS, hzjU⟩ := hx_in_S z.1.2 hzP
      have hfz_eq : f ⟨(x.1, z.1.2), hzP⟩ = f z :=
        congrArg f (Subtype.ext (Prod.ext hzx.symm rfl))
      have hfz_snd : (f ⟨(x.1, z.1.2), hzP⟩).1.2 = d := by
        rw [hfz_eq]
        exact congrArg Prod.snd hfz
      have hdVj : d ∈ V j := by
        rw [← hfz_snd]
        exact hmap_piece j hjS z.1.2 hzP hzjU
      obtain rfl : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hVdisj hne) hdV hdVj
      exact hzjU
    have hex_piece : ∀ i : I, ∃ e : U i ≃ₜ V i,
        ∀ hiS : i ∈ S, ∀ c (hcP : (x.1, c) ∈ P) (hcU : c ∈ U i),
          (e ⟨c, hcU⟩).1 = (f ⟨(x.1, c), hcP⟩).1.2 := by
      intro i
      by_cases hiS : i ∈ S
      · have hPi_comp : IsCompact (U i ∩ fiberSlice P x.1) :=
          (isCompact_fiberSlice hP x.1).inter_left (hUc i).isClosed
        have hKi_comp : IsCompact (V i ∩ fiberSlice K (g x.1)) :=
          (isCompact_fiberSlice hK (g x.1)).inter_left (hVc i).isClosed
        let fi := restrictSliceHomeomorph f g hfg x.1 (U i) (V i)
          (hmap_piece i hiS) (hinv_piece i hiS)
        obtain ⟨ei, hei⟩ := PiNat.exists_homeomorph_clopen_extending_isCompact
          (hUc i) (hUne i) (hVc i) (hVne i) inter_subset_left inter_subset_left
          hPi_comp hKi_comp fi
        refine ⟨ei, fun _ c hcP hcU ↦ ?_⟩
        exact hei ⟨c, ⟨hcU, hcP⟩⟩
      · have hinv_mem : ∀ v : V i, h₀.symm v.1 ∈ U i := by
          intro v
          rcases v.2 with ⟨c, hcU, hc_eq⟩
          have hsymm_eq : h₀.symm v.1 = c := by
            rw [← hc_eq]
            exact h₀.symm_apply_apply c
          rwa [hsymm_eq]
        let ei : U i ≃ₜ V i :=
          { toFun := fun u ↦ ⟨h₀ u.1, mem_image_of_mem _ u.2⟩
            invFun := fun v ↦ ⟨h₀.symm v.1, hinv_mem v⟩
            left_inv := fun u ↦ Subtype.ext (h₀.symm_apply_apply u.1)
            right_inv := fun v ↦ Subtype.ext (h₀.apply_symm_apply v.1)
            continuous_toFun :=
              ((map_continuous h₀).comp continuous_subtype_val).subtype_mk
                (fun u ↦ mem_image_of_mem (h₀ : (ℕ → ℕ) → (ℕ → ℕ)) u.2)
            continuous_invFun :=
              ((map_continuous h₀.symm).comp continuous_subtype_val).subtype_mk hinv_mem }
        exact ⟨ei, fun h ↦ (hiS h).elim⟩
    choose e he using hex_piece
    let hxHomeo : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) :=
      patchClopenHomeomorph hUc hVc hUdisj hVdisj hUcov hVcov e
    let hx : Homeomorph.UniformBilateral (ℕ → ℕ) := ⟨hxHomeo⟩
    refine ⟨hW, hx, ?_, ?_⟩
    · intro c hcP
      obtain ⟨i, hiS, hcU⟩ := hx_in_S c hcP
      have h1 : hx c = (e i ⟨c, hcU⟩).1 :=
        patchClopenHomeomorph_apply hUc hVc hUdisj hVdisj hUcov hVcov e ⟨c, hcU⟩
      rw [h1, he i hiS c hcP hcU]
      exact Prod.ext (hfg ⟨(x.1, c), hcP⟩).symm rfl
    · apply hball
      rw [Metric.mem_ball]
      refine hUball hx fun i ↦ ?_
      exact patchClopenHomeomorph_image hUc hVc hUdisj hVdisj hUcov hVcov e i
  obtain ⟨φ, hφ_cont, hφ_sel⟩ :=
    LowerHemicontinuous.exists_continuous_selection_of_compact_zeroDimensional
      hΦ_lhc hΦ_ne hΦ_closed
  let _ : Nonempty (Homeomorph.UniformBilateral (ℕ → ℕ)) := ⟨⟨Homeomorph.refl _⟩⟩
  obtain ⟨φExt, hφExt_cont, hφExt_eq⟩ :=
    TopologicalSpace.exists_continuous_extension_of_isCompact_zeroDimensional
      hPX_comp φ hφ_cont
  let F := Homeomorph.UniformBilateral.fiberedHomeomorph g φExt hφExt_cont
  refine ⟨F, fun _ ↦ rfl, fun z ↦ ?_⟩
  have hzPX : z.1.1 ∈ PX := ⟨z.1, z.2, rfl⟩
  have h1 : φExt z.1.1 = φ ⟨z.1.1, hzPX⟩ := hφExt_eq ⟨z.1.1, hzPX⟩
  change (g z.1.1, φExt z.1.1 z.1.2) = (f z).1
  rw [h1]
  exact (hφ_sel ⟨z.1.1, hzPX⟩ z.1.2 z.2).symm

/-- **Countable-index corollary of Lemma 2.1 (`arXiv:2205.07105`)**: for any countably infinite
index type `I`, any space `X` admitting a zero-dimensional compactification, compact subsets
`P, K : Set (X × (I → ℕ))`, and fiber-compatible homeomorphisms `f : P ≃ₜ K` and `g : X ≃ₜ X`,
there exists an autohomeomorphism `F : (X × (I → ℕ)) ≃ₜ (X × (I → ℕ))` covering `g` and
extending `f`. -/
theorem exists_homeomorph_prod_countable_extending_isCompact
    {X I : Type*} [TopologicalSpace X] [Countable I] [Infinite I]
    (hX : TopologicalSpace.HasZeroDimCompactification X)
    {P K : Set (X × (I → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    (f : P ≃ₜ K) (g : X ≃ₜ X) (hfg : ∀ z : P, g z.1.1 = (f z).1.1) :
    ∃ F : (X × (I → ℕ)) ≃ₜ (X × (I → ℕ)),
      (∀ p : X × (I → ℕ), g p.1 = (F p).1) ∧ (∀ z : P, F z.1 = (f z).1) := by
  let _ : Denumerable I := (nonempty_denumerable I).some
  let e : (I → ℕ) ≃ₜ (ℕ → ℕ) :=
    @Homeomorph.piCongrLeft I ℕ (fun _ ↦ ℕ) _ (Denumerable.eqv I)
  let ψ : (X × (I → ℕ)) ≃ₜ (X × (ℕ → ℕ)) :=
    (Homeomorph.refl X).prodCongr e
  let P' : Set (X × (ℕ → ℕ)) := ψ '' P
  let K' : Set (X × (ℕ → ℕ)) := ψ '' K
  let eP : P ≃ₜ P' := ψ.image P
  let eK : K ≃ₜ K' := ψ.image K
  let f' : P' ≃ₜ K' := (eP.symm.trans f).trans eK
  have hf'g : ∀ z : P', g z.1.1 = (f' z).1.1 := by
    rintro ⟨_, ⟨w, hw, rfl⟩⟩
    have heP : eP.symm ⟨ψ w, mem_image_of_mem ψ hw⟩ = ⟨w, hw⟩ :=
      eP.symm_apply_apply ⟨w, hw⟩
    change g (ψ w).1 = (ψ (f (eP.symm ⟨ψ w, mem_image_of_mem ψ hw⟩)).1).1
    rw [heP]
    exact hfg ⟨w, hw⟩
  obtain ⟨F', hF'g, hF'ext⟩ := exists_homeomorph_prod_piNat_extending_isCompact
    hX (hP.image ψ.continuous) (hK.image ψ.continuous) f' g hf'g
  refine ⟨(ψ.trans F').trans ψ.symm, fun p ↦ ?_, fun z ↦ ?_⟩
  · change g p.1 = (ψ.symm (F' (ψ p))).1
    dsimp [ψ]
    exact hF'g (ψ p)
  · have h1 := hF'ext ⟨ψ z.1, mem_image_of_mem ψ z.2⟩
    have heP : eP.symm ⟨ψ z.1, mem_image_of_mem ψ z.2⟩ = z := eP.symm_apply_apply z
    change ψ.symm (F' (ψ z.1)) = (f z).1
    rw [h1]
    change ψ.symm (ψ (f (eP.symm ⟨ψ z.1, mem_image_of_mem ψ z.2⟩)).1) = (f z).1
    rw [heP, ψ.symm_apply_apply]

end CountablePowerLemma

end Papers.arxiv_2205_07105
