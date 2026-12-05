module

/- Source paper attribution (adapted work):
   Adapted from: Alejandro Illanes, Verónica Martínez-de-la-Vega,
   Jorge M. Martínez-Montejano, Daria Michalik, "Diagonals separating the square of a continuum",
   arXiv:2212.09893 (v1), https://arxiv.org/abs/2212.09893.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import PaperLib.Topology.Connected.Decomposability
public import Mathlib.Topology.Perfect

import PaperLib.Dynamics.Topological.Recurrence
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Suspension Quotient Space and Gutek's Indecomposability Theorem

This module constructs the suspension quotient space
$X = (C \times [0, 1]) / ((p, 1) \sim (f(p), 0))$ associated to a self-homeomorphism
$f : C \simeq_t C$ and proves Gutek's indecomposability theorem under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_09893.cantorSuspensionSetoid`,
  `Papers.arxiv_2212_09893.CantorSuspension`, `Papers.arxiv_2212_09893.phi`,
  `Papers.arxiv_2212_09893.sigmaMap`, `Papers.arxiv_2212_09893.lift`: equivalence relation,
  quotient space, quotient projection $\varphi$, product map $\sigma = \varphi \times \varphi$,
  and descent API (`phi_def`, `sigmaMap_def`, `sigmaMap_apply`, `phi_surjective`,
  `sigmaMap_surjective`, `isQuotientMap_phi`, `continuous_phi`, `continuous_sigmaMap`,
  `phi_eq_iff`, `phi_one_eq_phi_zero`, `phi_injOn_Ioo`, `preimage_image_phi_of_subset_Ioo`).
- `Papers.arxiv_2212_09893.instCompactSpaceCantorSuspension`,
  `Papers.arxiv_2212_09893.isClosedMap_phi`,
  `Papers.arxiv_2212_09893.isClosed_singleton_fiber_phi`,
  `Papers.arxiv_2212_09893.instT2SpaceCantorSuspension`,
  `Papers.arxiv_2212_09893.instSecondCountableTopologyCantorSuspension`,
  `Papers.arxiv_2212_09893.metrizableSpace_cantorSuspension`,
  `Papers.arxiv_2212_09893.instNonemptyCantorSuspension`,
  `Papers.arxiv_2212_09893.instNontrivialCantorSuspension`,
  `Papers.arxiv_2212_09893.connectedSpace_cantorSuspension`: topological invariants of
  `CantorSuspension f` (compactness, closedness of $\varphi$, Hausdorffness, second-countability,
  metrizability, nontriviality, and connectedness from a dense $\mathbb{Z}$-orbit).
- `Papers.arxiv_2212_09893.exists_iterate_mem_of_isOpen_of_forall_dense_zpow`,
  `Papers.arxiv_2212_09893.isIndecomposable_cantorSuspension`,
  `Papers.arxiv_2212_09893.isIndecomposable_cantorSuspension_of_dense_forwardOrbit`,
  `Papers.arxiv_2212_09893.not_connectedSpace_cantorSuspension_refl_bool`,
  `Papers.arxiv_2212_09893.not_isIndecomposable_cantorSuspension_refl_bool`: uniform return-time
  visiting lemma via Birkhoff minimal subsets (`Dynamics.exists_isMinimalSubset_of_isCompact`),
  Gutek's indecomposability theorem for suspensions of compact Hausdorff totally disconnected
  perfect spaces under minimal homeomorphisms, and disconnectedness/decomposability witnesses on
  `Bool`.

## Source correspondence

- `main.tex` (`arXiv:2212.09893v1`, Section 3, construction of $X$,
  $\varphi$, $\sigma$, and the indecomposability theorem citing Gutek 1980).
- Note: `Papers.arxiv_2212_09893.isIndecomposable_cantorSuspension` and
  `Papers.arxiv_2212_09893.isIndecomposable_cantorSuspension_of_dense_forwardOrbit` do not
  require second-countability of `C` in their hypotheses, while
  `Papers.arxiv_2212_09893.instSecondCountableTopologyCantorSuspension` and
  `Papers.arxiv_2212_09893.metrizableSpace_cantorSuspension` establish second-countability and
  metrizability when `[SecondCountableTopology C]` holds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09893

open TopologicalSpace

section SuspensionQuotient

open Set Topology

variable {C : Type*} [TopologicalSpace C]

/-- The equivalence relation on `C × unitInterval` identifying `(p, 1)` with `(f p, 0)` for every
`p : C`. -/
@[expose] def cantorSuspensionSetoid (f : C ≃ₜ C) : Setoid (C × unitInterval) where
  r z₁ z₂ := z₁ = z₂ ∨ (z₁.2 = 1 ∧ z₂.2 = 0 ∧ z₂.1 = f z₁.1) ∨
    (z₁.2 = 0 ∧ z₂.2 = 1 ∧ z₁.1 = f z₂.1)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro z₁ z₂ (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
        · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
      trans := by
        rintro z₁ z₂ z₃ h₁₂ h₂₃
        rcases h₁₂ with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact h₂₃
        · rcases h₂₃ with rfl | ⟨h4, _, _⟩ | ⟨_, h5, h6⟩
          · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
          · exact False.elim (zero_ne_one (h2.symm.trans h4))
          · exact Or.inl (Prod.ext (f.injective (h3.symm.trans h6)) (h1.trans h5.symm))
        · rcases h₂₃ with rfl | ⟨_, h5, h6⟩ | ⟨h4, _, _⟩
          · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
          · exact Or.inl (Prod.ext (h3.trans h6.symm) (h1.trans h5.symm))
          · exact False.elim (zero_ne_one (h4.symm.trans h2)) }

lemma cantorSuspensionSetoid_def (f : C ≃ₜ C) (z₁ z₂ : C × unitInterval) :
    (cantorSuspensionSetoid f).r z₁ z₂ =
      (z₁ = z₂ ∨ (z₁.2 = 1 ∧ z₂.2 = 0 ∧ z₂.1 = f z₁.1) ∨
        (z₁.2 = 0 ∧ z₂.2 = 1 ∧ z₁.1 = f z₂.1)) :=
  rfl

@[simp]
lemma cantorSuspensionSetoid_rel_iff (f : C ≃ₜ C) {z₁ z₂ : C × unitInterval} :
    (cantorSuspensionSetoid f).r z₁ z₂ ↔
      z₁ = z₂ ∨ (z₁.2 = 1 ∧ z₂.2 = 0 ∧ z₂.1 = f z₁.1) ∨
        (z₁.2 = 0 ∧ z₂.2 = 1 ∧ z₁.1 = f z₂.1) :=
  Iff.rfl

/-- The suspension quotient space `(C × [0, 1]) / ((p, 1) ~ (f p, 0))` associated to a
self-homeomorphism `f : C ≃ₜ C`. -/
@[expose] def CantorSuspension (f : C ≃ₜ C) : Type _ :=
  Quotient (cantorSuspensionSetoid f)

lemma cantorSuspension_def (f : C ≃ₜ C) :
    CantorSuspension f = Quotient (cantorSuspensionSetoid f) :=
  rfl

/-- Quotient topological space structure on `CantorSuspension f`. -/
instance instTopologicalSpaceCantorSuspension (f : C ≃ₜ C) :
    TopologicalSpace (CantorSuspension f) :=
  instTopologicalSpaceQuotient

/-- The canonical quotient projection `C × unitInterval → CantorSuspension f`. -/
@[expose] def phi (f : C ≃ₜ C) (z : C × unitInterval) : CantorSuspension f :=
  Quotient.mk (cantorSuspensionSetoid f) z

lemma phi_def (f : C ≃ₜ C) (z : C × unitInterval) :
    phi f z = Quotient.mk (cantorSuspensionSetoid f) z :=
  rfl

/-- The product quotient map `σ = φ × φ : (C × [0, 1])² → (CantorSuspension f)²`. -/
@[expose] def sigmaMap (f : C ≃ₜ C) :
    (C × unitInterval) × (C × unitInterval) → CantorSuspension f × CantorSuspension f :=
  Prod.map (phi f) (phi f)

lemma sigmaMap_def (f : C ≃ₜ C) :
    sigmaMap f = Prod.map (phi f) (phi f) :=
  rfl

@[simp, grind =]
lemma sigmaMap_apply (f : C ≃ₜ C) (z : (C × unitInterval) × (C × unitInterval)) :
    sigmaMap f z = (phi f z.1, phi f z.2) :=
  rfl

/-- The quotient projection `phi f` is surjective. -/
theorem phi_surjective (f : C ≃ₜ C) : Function.Surjective (phi f) :=
  Quotient.mk_surjective

/-- The product projection `sigmaMap f` is surjective. -/
theorem sigmaMap_surjective (f : C ≃ₜ C) : Function.Surjective (sigmaMap f) :=
  (phi_surjective f).prodMap (phi_surjective f)

/-- The quotient projection `phi f` is a topological quotient map. -/
theorem isQuotientMap_phi (f : C ≃ₜ C) : IsQuotientMap (phi f) :=
  isQuotientMap_quotient_mk'

/-- The quotient projection `phi f` is continuous. -/
@[continuity, fun_prop]
theorem continuous_phi (f : C ≃ₜ C) : Continuous (phi f) :=
  (isQuotientMap_phi f).continuous

/-- The product projection `sigmaMap f` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sigmaMap (f : C ≃ₜ C) : Continuous (sigmaMap f) :=
  (continuous_phi f).prodMap (continuous_phi f)

/-- Equality characterization for points in `CantorSuspension f` under `phi f`. -/
theorem phi_eq_iff (f : C ≃ₜ C) {z₁ z₂ : C × unitInterval} :
    phi f z₁ = phi f z₂ ↔
      z₁ = z₂ ∨ (z₁.2 = 1 ∧ z₂.2 = 0 ∧ z₂.1 = f z₁.1) ∨
        (z₁.2 = 0 ∧ z₂.2 = 1 ∧ z₁.1 = f z₂.1) :=
  Quotient.eq

/-- Fundamental gluing relation in `CantorSuspension f`: `(p, 1)` and `(f p, 0)` have the same
image under `phi f`. -/
@[simp]
theorem phi_one_eq_phi_zero (f : C ≃ₜ C) (p : C) :
    phi f (p, 1) = phi f (f p, 0) :=
  (phi_eq_iff f).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

private lemma eq_of_phi_eq_of_mem_Ioo (f : C ≃ₜ C) {z₁ z₂ : C × unitInterval}
    (hz₁ : z₁.2 ∈ Ioo (0 : unitInterval) 1) (h : phi f z₁ = phi f z₂) :
    z₁ = z₂ := by
  rcases (phi_eq_iff f).mp h with heq | ⟨h1, _, _⟩ | ⟨h0, _, _⟩
  · exact heq
  · exact False.elim (hz₁.2.ne h1)
  · exact False.elim (hz₁.1.ne' h0)

/-- The quotient projection `phi f` is injective on `Set.univ ×ˢ Set.Ioo 0 1`. -/
theorem phi_injOn_Ioo (f : C ≃ₜ C) :
    Set.InjOn (phi f) ((Set.univ : Set C) ×ˢ Ioo (0 : unitInterval) 1) :=
  fun _ hz₁ _ _ h ↦ eq_of_phi_eq_of_mem_Ioo f hz₁.2 h

/-- Any subset `S ⊆ Set.univ ×ˢ Set.Ioo 0 1` is saturated with respect to `phi f`. -/
theorem preimage_image_phi_of_subset_Ioo (f : C ≃ₜ C) {S : Set (C × unitInterval)}
    (hS : S ⊆ (Set.univ : Set C) ×ˢ Ioo (0 : unitInterval) 1) :
    phi f ⁻¹' (phi f '' S) = S := by
  refine Subset.antisymm (fun z hz ↦ ?_) (subset_preimage_image (phi f) S)
  obtain ⟨w, hwS, hwz⟩ := hz
  rwa [← eq_of_phi_eq_of_mem_Ioo f (hS hwS).2 hwz]

/-- Universal descent of maps `g : C × unitInterval → α` satisfying `g (p, 1) = g (f p, 0)` to
`CantorSuspension f`. -/
@[expose] def lift (f : C ≃ₜ C) {α : Type*} (g : C × unitInterval → α)
    (hg : ∀ p : C, g (p, 1) = g (f p, 0)) : CantorSuspension f → α :=
  Quotient.lift g fun z₁ z₂ h ↦ by
    rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rfl
    · have hz₁ : z₁ = (z₁.1, 1) := Prod.ext rfl h1
      have hz₂ : z₂ = (f z₁.1, 0) := Prod.ext h3 h2
      rw [hz₁, hz₂]
      exact hg z₁.1
    · have hz₁ : z₁ = (f z₂.1, 0) := Prod.ext h3 h1
      have hz₂ : z₂ = (z₂.1, 1) := Prod.ext rfl h2
      rw [hz₁, hz₂]
      exact (hg z₂.1).symm

lemma lift_def (f : C ≃ₜ C) {α : Type*} (g : C × unitInterval → α)
    (hg : ∀ p : C, g (p, 1) = g (f p, 0)) :
    lift f g hg = Quotient.lift g (s := cantorSuspensionSetoid f) (fun z₁ z₂ h ↦ by
      rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rfl
      · have hz₁ : z₁ = (z₁.1, 1) := Prod.ext rfl h1
        have hz₂ : z₂ = (f z₁.1, 0) := Prod.ext h3 h2
        rw [hz₁, hz₂]
        exact hg z₁.1
      · have hz₁ : z₁ = (f z₂.1, 0) := Prod.ext h3 h1
        have hz₂ : z₂ = (z₂.1, 1) := Prod.ext rfl h2
        rw [hz₁, hz₂]
        exact (hg z₂.1).symm) :=
  rfl

@[simp, grind =]
lemma lift_phi (f : C ≃ₜ C) {α : Type*} (g : C × unitInterval → α)
    (hg : ∀ p : C, g (p, 1) = g (f p, 0)) (z : C × unitInterval) :
    lift f g hg (phi f z) = g z :=
  rfl

/-- Continuity of the descended map `Papers.arxiv_2212_09893.lift`. -/
theorem continuous_lift {α : Type*} [TopologicalSpace α] (f : C ≃ₜ C)
    {g : C × unitInterval → α} (hg : ∀ p : C, g (p, 1) = g (f p, 0)) (hg_cont : Continuous g) :
    Continuous (lift f g hg) :=
  hg_cont.quotient_lift _

end SuspensionQuotient

section TopologicalProperties

open Set

variable {C : Type*} [TopologicalSpace C]

/-- If `C` is compact, then `CantorSuspension f` is compact. -/
instance instCompactSpaceCantorSuspension [CompactSpace C] (f : C ≃ₜ C) :
    CompactSpace (CantorSuspension f) :=
  ⟨by
    rw [← range_eq_univ.mpr (phi_surjective f)]
    exact isCompact_range (continuous_phi f)⟩

/-- If `C` is compact Hausdorff, then the quotient projection `phi f` is a closed map. -/
theorem isClosedMap_phi [CompactSpace C] [T2Space C] (f : C ≃ₜ C) :
    IsClosedMap (phi f) := by
  intro F hF
  rw [← (isQuotientMap_phi f).isClosed_preimage]
  let F₁ : Set (C × unitInterval) :=
    (fun p : C ↦ (f p, (0 : unitInterval))) '' (Prod.fst '' (F ∩ (univ ×ˢ {(1 : unitInterval)})))
  let F₂ : Set (C × unitInterval) :=
    (fun q : C ↦ (f.symm q, (1 : unitInterval))) ''
      (Prod.fst '' (F ∩ (univ ×ˢ {(0 : unitInterval)})))
  have hsat : phi f ⁻¹' (phi f '' F) = F ∪ F₁ ∪ F₂ := by
    ext z
    constructor
    · rintro ⟨w, hwF, hwz⟩
      rcases (phi_eq_iff f).mp hwz with rfl | ⟨hw1, hz0, hzw⟩ | ⟨hw0, hz1, hwz'⟩
      · exact Or.inl (Or.inl hwF)
      · refine Or.inl (Or.inr ⟨w.1, ⟨w, ⟨hwF, mem_univ _, hw1⟩, rfl⟩, Prod.ext hzw.symm hz0.symm⟩)
      · refine Or.inr ⟨w.1, ⟨w, ⟨hwF, mem_univ _, hw0⟩, rfl⟩, ?_⟩
        exact Prod.ext (by dsimp only; rw [hwz', f.symm_apply_apply]) hz1.symm
    · rintro ((hzF | ⟨p, ⟨w, ⟨hwF, -, hw1⟩, rfl⟩, rfl⟩) | ⟨q, ⟨w, ⟨hwF, -, hw0⟩, rfl⟩, rfl⟩)
      · exact ⟨z, hzF, rfl⟩
      · refine ⟨w, hwF, ?_⟩
        have hw : w = (w.1, (1 : unitInterval)) := Prod.ext rfl hw1
        dsimp only
        conv_lhs => rw [hw]
        exact phi_one_eq_phi_zero f w.1
      · refine ⟨w, hwF, ?_⟩
        have hw : w = (f (f.symm w.1), (0 : unitInterval)) := by
          rw [f.apply_symm_apply]
          exact Prod.ext rfl hw0
        dsimp only
        conv_lhs => rw [hw]
        exact (phi_one_eq_phi_zero f (f.symm w.1)).symm
  have hF₁_closed : IsClosed F₁ := by
    have hsub : IsClosed (F ∩ (univ ×ˢ {(1 : unitInterval)})) :=
      hF.inter (isClosed_univ.prod isClosed_singleton)
    have hcomp : IsCompact (Prod.fst '' (F ∩ (univ ×ˢ {(1 : unitInterval)}))) :=
      hsub.isCompact.image continuous_fst
    exact (hcomp.image (f.continuous.prodMk continuous_const)).isClosed
  have hF₂_closed : IsClosed F₂ := by
    have hsub : IsClosed (F ∩ (univ ×ˢ {(0 : unitInterval)})) :=
      hF.inter (isClosed_univ.prod isClosed_singleton)
    have hcomp : IsCompact (Prod.fst '' (F ∩ (univ ×ˢ {(0 : unitInterval)}))) :=
      hsub.isCompact.image continuous_fst
    exact (hcomp.image (f.symm.continuous.prodMk continuous_const)).isClosed
  rw [hsat]
  exact (hF.union hF₁_closed).union hF₂_closed

/-- If `C` is compact Hausdorff, every point fiber of `phi f` is closed in `C × unitInterval`. -/
theorem isClosed_singleton_fiber_phi [CompactSpace C] [T2Space C] (f : C ≃ₜ C)
    (x : CantorSuspension f) : IsClosed (phi f ⁻¹' {x}) := by
  obtain ⟨z, rfl⟩ := phi_surjective f x
  have hsing : IsClosed ({phi f z} : Set (CantorSuspension f)) := by
    simpa only [image_singleton] using isClosedMap_phi f {z} isClosed_singleton
  exact hsing.preimage (continuous_phi f)

/-- If `C` is compact Hausdorff, then `CantorSuspension f` is Hausdorff (`T2Space`). -/
instance instT2SpaceCantorSuspension [CompactSpace C] [T2Space C] (f : C ≃ₜ C) :
    T2Space (CantorSuspension f) := by
  rw [t2Space_iff]
  intro x y hxy
  have hdisj : Disjoint (phi f ⁻¹' {x}) (phi f ⁻¹' {y}) :=
    disjoint_left.mpr fun z hx hy ↦ hxy (hx.symm.trans hy)
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
    normal_separation (isClosed_singleton_fiber_phi f x) (isClosed_singleton_fiber_phi f y) hdisj
  let U' : Set (CantorSuspension f) := (phi f '' Uᶜ)ᶜ
  let V' : Set (CantorSuspension f) := (phi f '' Vᶜ)ᶜ
  have hU' : IsOpen U' := (isClosedMap_phi f Uᶜ hU.isClosed_compl).isOpen_compl
  have hV' : IsOpen V' := (isClosedMap_phi f Vᶜ hV.isClosed_compl).isOpen_compl
  have hxU' : x ∈ U' := by
    rintro ⟨z, hzU, rfl⟩
    exact hzU (hxU rfl)
  have hyV' : y ∈ V' := by
    rintro ⟨z, hzV, rfl⟩
    exact hzV (hyV rfl)
  refine ⟨U', V', hU', hV', hxU', hyV', disjoint_left.mpr fun w hwU hwV ↦ ?_⟩
  obtain ⟨z, rfl⟩ := phi_surjective f w
  have hzU : z ∈ U := by_contra fun hzUc ↦ hwU (mem_image_of_mem (phi f) hzUc)
  have hzV : z ∈ V := by_contra fun hzVc ↦ hwV (mem_image_of_mem (phi f) hzVc)
  exact disjoint_left.mp hUV hzU hzV

/-- If `C` is compact Hausdorff and second-countable, then `CantorSuspension f` is
second-countable. -/
instance instSecondCountableTopologyCantorSuspension [CompactSpace C] [T2Space C]
    [SecondCountableTopology C] (f : C ≃ₜ C) :
    SecondCountableTopology (CantorSuspension f) :=
  secondCountableTopology_of_isClosedMap_surjective (continuous_phi f) (isClosedMap_phi f)
    (phi_surjective f) fun z ↦ (isClosed_singleton_fiber_phi f z).isCompact

/-- If `C` is compact Hausdorff and second-countable, then `CantorSuspension f` is metrizable. -/
theorem metrizableSpace_cantorSuspension [CompactSpace C] [T2Space C]
    [SecondCountableTopology C] (f : C ≃ₜ C) :
    MetrizableSpace (CantorSuspension f) :=
  metrizableSpace_of_t3_secondCountable (CantorSuspension f)

/-- If `C` is nonempty, then `CantorSuspension f` is nonempty. -/
instance instNonemptyCantorSuspension [Nonempty C] (f : C ≃ₜ C) :
    Nonempty (CantorSuspension f) :=
  Nonempty.map (phi f) inferInstance

/-- If `C` is nonempty, then `CantorSuspension f` is nontrivial. -/
instance instNontrivialCantorSuspension [Nonempty C] (f : C ≃ₜ C) :
    Nontrivial (CantorSuspension f) := by
  obtain ⟨c⟩ := ‹Nonempty C›
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨phi f (c, 0), phi f (c, half), fun h ↦ ?_⟩⟩
  rcases (phi_eq_iff f).mp h with heq | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
  · have hcoe : (0 : ℝ) = 1 / 2 := congr_arg Subtype.val (congr_arg Prod.snd heq)
    norm_num at hcoe
  · exact zero_ne_one h1
  · have hcoe : (1 / 2 : ℝ) = 1 := congr_arg Subtype.val h2
    norm_num at hcoe

private lemma zpow_add_one_apply (f : C ≃ₜ C) (n : ℤ) (p : C) :
    (f ^ (n + 1 : ℤ)) p = f ((f ^ n) p) := by
  rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]

/-- If `C` is nonempty and `f : C ≃ₜ C` admits a point with dense `ℤ`-orbit, then
`CantorSuspension f` is connected. -/
theorem connectedSpace_cantorSuspension [Nonempty C] (f : C ≃ₜ C)
    (horb : ∃ p₀ : C, Dense (Set.range fun n : ℤ ↦ (f ^ n) p₀)) :
    ConnectedSpace (CantorSuspension f) := by
  obtain ⟨p₀, hp₀⟩ := horb
  let A : ℤ → Set (CantorSuspension f) := fun n ↦ phi f '' ({(f ^ n) p₀} ×ˢ univ)
  have hA_conn : ∀ n : ℤ, IsConnected (A n) := fun n ↦ by
    have heq : A n = (fun t : unitInterval ↦ phi f ((f ^ n) p₀, t)) '' univ := by
      ext x
      simp [A, eq_comm]
    rw [heq]
    exact isConnected_univ.image _
      ((continuous_phi f).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hA_inter : ∀ n : ℤ, (A n ∩ A (n + 1)).Nonempty := fun n ↦ by
    refine ⟨phi f ((f ^ n) p₀, 1), ⟨((f ^ n) p₀, 1), ⟨rfl, mem_univ _⟩, rfl⟩, ?_⟩
    rw [phi_one_eq_phi_zero, ← zpow_add_one_apply]
    exact ⟨((f ^ (n + 1)) p₀, 0), ⟨rfl, mem_univ _⟩, rfl⟩
  let B : ℕ → Set (CantorSuspension f) := fun N ↦ ⋃ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), A k
  have hB_conn : ∀ N : ℕ, IsConnected (B N) := by
    intro N
    induction N with
    | zero =>
      have hB0 : B 0 = A 0 := by
        ext x
        simp only [B, mem_iUnion, Finset.mem_Icc, Nat.cast_zero, neg_zero, exists_prop]
        exact ⟨fun ⟨k, hk, hx⟩ ↦ (show k = 0 by omega) ▸ hx,
          fun hx ↦ ⟨0, ⟨le_rfl, le_rfl⟩, hx⟩⟩
      rw [hB0]
      exact hA_conn 0
    | succ N ih =>
      have hB_eq : B (N + 1) = (B N ∪ A ((N : ℤ) + 1)) ∪ A (-(N + 1 : ℤ)) := by
        ext x
        simp only [B, mem_iUnion, Finset.mem_Icc, mem_union, exists_prop]
        constructor
        · rintro ⟨k, hk, hxk⟩
          have hle : -(N : ℤ) ≤ k ∧ k ≤ N ∨ k = (N : ℤ) + 1 ∨ k = -(N + 1 : ℤ) := by omega
          rcases hle with hk' | rfl | rfl
          · exact Or.inl (Or.inl ⟨k, hk', hxk⟩)
          · exact Or.inl (Or.inr hxk)
          · exact Or.inr hxk
        · rintro ((⟨k, hk, hxk⟩ | hxk) | hxk)
          · exact ⟨k, by omega, hxk⟩
          · exact ⟨(N : ℤ) + 1, by omega, hxk⟩
          · exact ⟨-(N + 1 : ℤ), by omega, hxk⟩
      have hN_mem : A (N : ℤ) ⊆ B N := subset_biUnion_of_mem (Finset.mem_Icc.mpr (by omega))
      have hnegN_mem : A (-(N : ℤ)) ⊆ B N := subset_biUnion_of_mem (Finset.mem_Icc.mpr (by omega))
      have h1 : IsConnected (B N ∪ A ((N : ℤ) + 1)) :=
        ih.union ((hA_inter N).mono (inter_subset_inter_left _ hN_mem)) (hA_conn ((N : ℤ) + 1))
      have hneg_inter : (A (-(N + 1 : ℤ)) ∩ A (-(N : ℤ))).Nonempty := by
        simpa only [show -(N + 1 : ℤ) + 1 = -(N : ℤ) by omega] using hA_inter (-(N + 1 : ℤ))
      have h2 : IsConnected ((B N ∪ A ((N : ℤ) + 1)) ∪ A (-(N + 1 : ℤ))) :=
        h1.union (let ⟨x, hx1, hx2⟩ := hneg_inter
          ⟨x, (hnegN_mem.trans subset_union_left) hx2, hx1⟩) (hA_conn (-(N + 1 : ℤ)))
      rw [hB_eq]
      exact h2
  let S : Set (CantorSuspension f) := ⋃ N : ℕ, B N
  have hS_conn : IsConnected S := by
    have hmem0 : ∀ N : ℕ, phi f (p₀, 0) ∈ B N := fun N ↦ by
      refine mem_biUnion (Finset.mem_Icc.mpr (by omega : -(N : ℤ) ≤ 0 ∧ 0 ≤ (N : ℤ))) ?_
      exact ⟨(p₀, 0), ⟨by simp, mem_univ _⟩, rfl⟩
    refine ⟨⟨phi f (p₀, 0), mem_iUnion.mpr ⟨0, hmem0 0⟩⟩,
      isPreconnected_iUnion ⟨phi f (p₀, 0), mem_iInter.mpr hmem0⟩
        (fun N ↦ (hB_conn N).isPreconnected)⟩
  have hS_dense : Dense S := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hprod_dense : Dense ((Set.range fun n : ℤ ↦ (f ^ n) p₀) ×ˢ (univ : Set unitInterval)) :=
      hp₀.prod dense_univ
    obtain ⟨⟨p, t⟩, hpt, hp_mem⟩ :=
      hprod_dense.inter_open_nonempty (phi f ⁻¹' U) (hU.preimage (continuous_phi f))
        (let ⟨x, hx⟩ := hUne; let ⟨z, hz⟩ := phi_surjective f x
          ⟨z, mem_preimage.mpr (hz.symm ▸ hx)⟩)
    obtain ⟨n, rfl⟩ := hp_mem.1
    refine ⟨phi f ((f ^ n) p₀, t), hpt, mem_iUnion.mpr ⟨n.natAbs, ?_⟩⟩
    exact mem_biUnion (Finset.mem_Icc.mpr (by omega)) ⟨((f ^ n) p₀, t), ⟨rfl, mem_univ _⟩, rfl⟩
  have hS_cl : closure S = univ := hS_dense.closure_eq
  have huniv_conn : IsConnected (univ : Set (CantorSuspension f)) := hS_cl ▸ hS_conn.closure
  exact { toPreconnectedSpace := ⟨huniv_conn.isPreconnected⟩, toNonempty := inferInstance }

end TopologicalProperties

section GutekIndecomposability

open Filter Set Topology

variable {C : Type*} [TopologicalSpace C]

private lemma homeomorph_pow_apply (f : C ≃ₜ C) (n : ℕ) (p : C) :
    (f ^ n) p = f^[n] p := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, Function.iterate_succ_apply']

private lemma homeomorph_zpow_nat_apply (f : C ≃ₜ C) (n : ℕ) (p : C) :
    (f ^ (n : ℤ)) p = f^[n] p := by
  rw [zpow_natCast, homeomorph_pow_apply]

private lemma homeomorph_zpow_neg_nat_apply (f : C ≃ₜ C) (n : ℕ) (p : C) :
    (f ^ (-(n : ℤ))) p = (f.symm)^[n] p := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact homeomorph_pow_apply f.symm n p

private lemma iterate_symm_iterate_eq (f : C ≃ₜ C) (n : ℕ) (p : C) :
    (f.symm)^[n] (f^[n] p) = p := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply f.symm k, Function.iterate_succ_apply' f k p,
      f.symm_apply_apply, ih]

/-- On a compact Hausdorff space `C`, if every two-sided `ℤ`-orbit of `f : C ≃ₜ C` is dense, then
every nonempty open set `V ⊆ C` is visited at some positive time `n ≥ 1` from every point `p : C`.
-/
theorem exists_iterate_mem_of_isOpen_of_forall_dense_zpow [CompactSpace C] [T2Space C]
    (f : C ≃ₜ C) (horb : ∀ p : C, Dense (Set.range fun n : ℤ ↦ (f ^ n) p))
    {V : Set C} (hVo : IsOpen V) (hVne : V.Nonempty) (p : C) :
    ∃ n : ℕ, 1 ≤ n ∧ f^[n] p ∈ V := by
  have : Nonempty C := ⟨p⟩
  have hmin : Dynamics.IsMinimalSubset (⇑f) (univ : Set C) := by
    rw [Dynamics.isMinimalSubset_iff]
    refine ⟨univ_nonempty, isClosed_univ, mapsTo_univ _ _, fun K _ hKne hKcl hKinv ↦ ?_⟩
    obtain ⟨M, hMK, hM⟩ := Dynamics.exists_isMinimalSubset_of_isCompact hKcl.isCompact hKne hKinv
    have hM_img : f '' M = M := hM.image_eq_of_isCompact f.continuous hM.isClosed.isCompact
    have hM_symm : MapsTo f.symm M M := by
      intro x hx
      rw [← hM_img] at hx
      obtain ⟨y, hyM, hyx⟩ := hx
      rwa [← hyx, f.symm_apply_apply]
    obtain ⟨q, hqM⟩ := hM.nonempty
    have hrange : Set.range (fun n : ℤ ↦ (f ^ n) q) ⊆ M := by
      rintro _ ⟨n, rfl⟩
      cases n with
      | ofNat k =>
        simpa only [Int.ofNat_eq_natCast, homeomorph_zpow_nat_apply] using hM.mapsTo.iterate k hqM
      | negSucc k =>
        have hk : (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
        dsimp only
        rw [hk, homeomorph_zpow_neg_nat_apply]
        exact hM_symm.iterate (k + 1) hqM
    have hM_univ : univ ⊆ M :=
      (horb q).closure_eq ▸ closure_minimal hrange hM.isClosed
    exact Subset.antisymm (subset_univ _) (hM_univ.trans hMK)
  have hfwd : ∀ q : C, Dense (Set.range fun n : ℕ ↦ f^[n] q) :=
    ((Dynamics.isMinimalSubset_univ_iff f.continuous).mp hmin).2
  obtain ⟨_, ⟨hmemV, k, rfl⟩⟩ := (hfwd (f p)).inter_open_nonempty V hVo hVne
  exact ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), (Function.iterate_succ_apply f k p) ▸ hmemV⟩

private lemma exists_mem_Ioo_of_isOpen_nonempty {J : Set unitInterval}
    (hJ_open : IsOpen J) (hJ_ne : J.Nonempty) :
    ∃ t₁ : unitInterval, t₁ ∈ J ∧ t₁ ∈ Ioo (0 : unitInterval) 1 := by
  obtain ⟨t₀, ht₀⟩ := hJ_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have ht₀_nonneg : (0 : ℝ) ≤ (t₀ : ℝ) := unitInterval.nonneg t₀
  have ht₀_le_one : (t₀ : ℝ) ≤ 1 := unitInterval.le_one t₀
  by_cases hhalf : (t₀ : ℝ) ≤ 1 / 2
  · have ht₁_pos : 0 < (t₀ : ℝ) + δ := by linarith
    have ht₁_lt : (t₀ : ℝ) + δ < 1 := by linarith
    let t₁ : unitInterval := ⟨(t₀ : ℝ) + δ, ht₁_pos.le, ht₁_lt.le⟩
    refine ⟨t₁, hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hdiff : ((t₁ : ℝ) - (t₀ : ℝ)) = δ := by simp [t₁]
      rw [hdiff, abs_of_pos hδ_pos]
      exact hδ_lt
    · exact Subtype.coe_lt_coe.mp ht₁_pos
    · exact Subtype.coe_lt_coe.mp ht₁_lt
  · have ht₁_pos : 0 < (t₀ : ℝ) - δ := by linarith
    have ht₁_lt : (t₀ : ℝ) - δ < 1 := by linarith
    let t₁ : unitInterval := ⟨(t₀ : ℝ) - δ, ht₁_pos.le, ht₁_lt.le⟩
    refine ⟨t₁, hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hdiff : ((t₁ : ℝ) - (t₀ : ℝ)) = -δ := by simp [t₁]
      rw [hdiff, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt
    · exact Subtype.coe_lt_coe.mp ht₁_pos
    · exact Subtype.coe_lt_coe.mp ht₁_lt

private lemma exists_clopen_Ioo_subset_preimage_compl [CompactSpace C] [T2Space C]
    [TotallyDisconnectedSpace C] (f : C ≃ₜ C) {K : Set (CantorSuspension f)}
    (hK : IsContinuum K) (hK_ne : K ≠ univ) :
    ∃ (V : Set C) (t₁ : unitInterval),
      IsClopen V ∧ V.Nonempty ∧ t₁ ∈ Ioo (0 : unitInterval) 1 ∧
        K ⊆ (phi f '' (V ×ˢ {t₁}))ᶜ := by
  have hKc_nonempty : Kᶜ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    exact hK_ne hemp
  have hW₀_open : IsOpen (phi f ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage (continuous_phi f)
  have hW₀_ne : (phi f ⁻¹' Kᶜ).Nonempty := by
    obtain ⟨w, hw⟩ := hKc_nonempty
    obtain ⟨z, rfl⟩ := phi_surjective f w
    exact ⟨z, hw⟩
  obtain ⟨⟨p₀, t₀⟩, hp₀t₀⟩ := hW₀_ne
  obtain ⟨U₀, J₀, hU₀_open, hJ₀_open, hp₀U₀, ht₀J₀, hprod₀⟩ :=
    isOpen_prod_iff.mp hW₀_open p₀ t₀ hp₀t₀
  obtain ⟨t₁, ht₁J₀, ht₁_Ioo⟩ := exists_mem_Ioo_of_isOpen_nonempty hJ₀_open ⟨t₀, ht₀J₀⟩
  obtain ⟨V, hV_clopen, hp₀V, hVU₀⟩ := exists_isClopen_mem_of_isOpen hU₀_open hp₀U₀
  have hVt₁_sub : V ×ˢ {t₁} ⊆ phi f ⁻¹' Kᶜ := by
    rintro ⟨p, s⟩ ⟨hpV, hs⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact hprod₀ (mk_mem_prod (hVU₀ hpV) ht₁J₀)
  refine ⟨V, t₁, hV_clopen, ⟨p₀, hp₀V⟩, ht₁_Ioo, fun x hxK hx_img ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := hx_img
  exact hVt₁_sub hz hxK

private lemma exists_finite_fst_cover_of_disjoint_clopen_slice [CompactSpace C] [T2Space C]
    [TotallyDisconnectedSpace C] (f : C ≃ₜ C)
    (horb : ∀ p : C, Dense (Set.range fun n : ℤ ↦ (f ^ n) p))
    {V : Set C} (hV_clopen : IsClopen V) (hV_ne : V.Nonempty)
    {t₁ : unitInterval} (ht₁_Ioo : t₁ ∈ Ioo (0 : unitInterval) 1)
    {K : Set (CantorSuspension f)} (hK : IsContinuum K)
    (hK_sub : K ⊆ (phi f '' (V ×ˢ {t₁}))ᶜ) :
    ∃ F : Set C, F.Finite ∧ ∀ (p : C) (s : unitInterval), phi f (p, s) ∈ K → p ∈ F := by
  classical
  have hvisit : ∀ p : C, ∃ n : ℕ, 1 ≤ n ∧ f^[n] p ∈ V :=
    fun p ↦ exists_iterate_mem_of_isOpen_of_forall_dense_zpow f horb hV_clopen.isOpen hV_ne p
  let retTime : C → ℕ := fun p ↦ Nat.find (hvisit p)
  have hret_pos : ∀ p : C, 1 ≤ retTime p := fun p ↦ (Nat.find_spec (hvisit p)).1
  have hret_mem : ∀ p : C, f^[retTime p] p ∈ V := fun p ↦ (Nat.find_spec (hvisit p)).2
  have hret_min : ∀ p : C, ∀ k : ℕ, 1 ≤ k → k < retTime p → f^[k] p ∉ V :=
    fun p k hk1 hk2 hmem ↦ Nat.find_min (hvisit p) hk2 ⟨hk1, hmem⟩
  have hret_eq_iff : ∀ (p : C) (n : ℕ), 1 ≤ n →
      (retTime p = n ↔ f^[n] p ∈ V ∧ ∀ k : ℕ, 1 ≤ k → k < n → f^[k] p ∉ V) := fun p n hn ↦ by
    refine ⟨fun h ↦ h ▸ ⟨hret_mem p, hret_min p⟩, fun ⟨hmem, hmin⟩ ↦ ?_⟩
    exact le_antisymm (Nat.find_le ⟨hn, hmem⟩) (le_of_not_gt fun hlt ↦ hmin (retTime p) (hret_pos p)
      hlt (hret_mem p))
  have hret_eq_open : ∀ n : ℕ, IsOpen {p : C | retTime p = n} := fun n ↦ by
    by_cases hn : 1 ≤ n
    · have heq : {p : C | retTime p = n} =
          (f^[n] ⁻¹' V) ∩ ⋂ k ∈ Finset.Ico 1 n, (f^[k] ⁻¹' Vᶜ) := by
        ext p
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_Ico,
          mem_compl_iff, hret_eq_iff p n hn]
        exact and_congr_right fun _ ↦ ⟨fun h k hk ↦ h k hk.1 hk.2, fun h k hk1 hk2 ↦ h k ⟨hk1, hk2⟩⟩
      rw [heq]
      exact (hV_clopen.isOpen.preimage (f.continuous.iterate n)).inter
        (isOpen_biInter_finset fun k _ ↦ hV_clopen.isClosed.isOpen_compl.preimage
          (f.continuous.iterate k))
    · have heq : {p : C | retTime p = n} = ∅ := by
        ext p
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hp ↦ hn (hp ▸ hret_pos p)
      rw [heq]
      exact isOpen_empty
  have hret_cont : Continuous (fun p : C ↦ f^[retTime p] p) := by
    rw [continuous_iff_continuousAt]
    intro p
    let n : ℕ := retTime p
    refine ((f.continuous.iterate n).continuousAt).congr ?_
    filter_upwards [(hret_eq_open n).mem_nhds rfl] with q hq
    exact congrArg (fun m ↦ f^[m] q) hq.symm
  let hitTime : C → ℕ := fun p ↦ if p ∈ V then 0 else retTime p
  have hret_succ : ∀ p : C, retTime p = hitTime (f p) + 1 := fun p ↦ by
    by_cases hfp : f p ∈ V
    · have h1 : retTime p = 1 :=
        (hret_eq_iff p 1 le_rfl).mpr ⟨hfp, fun k hk1 hk2 ↦ by omega⟩
      have hhit : hitTime (f p) = 0 := by simp [hitTime, hfp]
      omega
    · have hhit : hitTime (f p) = retTime (f p) := by simp [hitTime, hfp]
      rw [hhit]
      refine (hret_eq_iff p (retTime (f p) + 1) (by omega)).mpr ⟨?_, fun k hk1 hk2 ↦ ?_⟩
      · simpa only [Function.iterate_succ_apply] using hret_mem (f p)
      · rcases eq_or_lt_of_le hk1 with rfl | hk2'
        · exact hfp
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          simpa only [Function.iterate_succ_apply] using hret_min (f p) j (by omega) (by omega)
  let psiRaw : C × unitInterval → C := fun z ↦
    if z.2 < t₁ then f^[hitTime z.1] z.1 else f^[retTime z.1] z.1
  have hpsi_compat : ∀ p : C, psiRaw (p, 1) = psiRaw (f p, 0) := fun p ↦ by
    have hnot : ¬ ((1 : unitInterval) < t₁) := not_lt.mpr ht₁_Ioo.2.le
    have hlt0 : (0 : unitInterval) < t₁ := ht₁_Ioo.1
    simp only [psiRaw, hnot, ↓reduceIte, hlt0, hret_succ p, Function.iterate_succ_apply]
  let psi : CantorSuspension f → C := lift f psiRaw hpsi_compat
  let S : Set (C × unitInterval) := (V ×ˢ {t₁})ᶜ
  let T : Set (CantorSuspension f) := (phi f '' (V ×ˢ {t₁}))ᶜ
  have hpreT : phi f ⁻¹' T = S := by
    rw [preimage_compl, preimage_image_phi_of_subset_Ioo f
      (fun z hz ↦ ⟨mem_univ _, (mem_singleton_iff.mp (mem_prod.mp hz).2) ▸ ht₁_Ioo⟩)]
  have hpsiRaw_cont : ∀ z ∈ S, ContinuousAt psiRaw z := by
    rintro ⟨p, s⟩ hps
    have hcases : p ∉ V ∨ (p ∈ V ∧ s < t₁) ∨ (p ∈ V ∧ t₁ < s) := by
      by_cases hpV : p ∈ V
      · have hne : s ≠ t₁ := fun h ↦ hps ⟨hpV, h⟩
        exact Or.inr ((lt_or_gt_of_ne hne).imp (fun hlt ↦ ⟨hpV, hlt⟩) fun hgt ↦ ⟨hpV, hgt⟩)
      · exact Or.inl hpV
    rcases hcases with hpVc | ⟨hpV, hs_lt⟩ | ⟨hpV, hs_gt⟩
    · refine ((hret_cont.comp continuous_fst).continuousAt).congr ?_
      filter_upwards [(hV_clopen.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hpVc] with
        ⟨q, r⟩ hq
      have hq' : q ∉ V := hq
      have hhit : hitTime q = retTime q := by simp [hitTime, hq']
      by_cases hr : r < t₁ <;> simp [psiRaw, hr, hhit]
    · refine (continuous_fst.continuousAt (x := (p, s))).congr ?_
      filter_upwards [(hV_clopen.isOpen.prod isOpen_Iio).mem_nhds ⟨hpV, hs_lt⟩] with
        ⟨q, r⟩ ⟨hqV, hr_lt⟩
      have hhit : hitTime q = 0 := by simp [hitTime, hqV]
      have hr : r < t₁ := hr_lt
      simp [psiRaw, hr, hhit]
    · refine ((hret_cont.comp continuous_fst).continuousAt).congr ?_
      filter_upwards [(hV_clopen.isOpen.prod isOpen_Ioi).mem_nhds ⟨hpV, hs_gt⟩] with
        ⟨q, r⟩ ⟨_, hr_gt⟩
      have hnot : ¬ (r < t₁) := not_lt.mpr hr_gt.le
      simp [psiRaw, hnot]
  have hpsi_contOn : ContinuousOn psi T := by
    rw [continuousOn_iff']
    intro W hW
    refine ⟨T ∩ psi ⁻¹' W, ?_, by ext x; simp [and_comm]⟩
    rw [← (isQuotientMap_phi f).isOpen_preimage, preimage_inter, hpreT, isOpen_iff_mem_nhds]
    rintro z ⟨hzS, hzW⟩
    have hS_open : IsOpen S := (hV_clopen.isClosed.prod isClosed_singleton).isOpen_compl
    exact Filter.inter_mem (hS_open.mem_nhds hzS)
      ((hpsiRaw_cont z hzS).preimage_mem_nhds (hW.mem_nhds hzW))
  have hK_img_conn : IsConnected (psi '' K) := hK.isConnected.image psi (hpsi_contOn.mono hK_sub)
  obtain ⟨x₀, hx₀K⟩ := hK.nonempty
  let q : C := psi x₀
  have hpsi_const : ∀ x ∈ K, psi x = q := fun x hxK ↦
    TotallyDisconnectedSpace.isTotallyDisconnected_univ (psi '' K) (subset_univ _)
      hK_img_conn.isPreconnected (mem_image_of_mem psi hxK) (mem_image_of_mem psi hx₀K)
  have hcov : (univ : Set C) ⊆ ⋃ n : ℕ, f^[n + 1] ⁻¹' V := fun p _ ↦ by
    obtain ⟨n, hn1, hnV⟩ := hvisit p
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact mem_iUnion.mpr ⟨k, hnV⟩
  obtain ⟨t_fin, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun n : ℕ ↦ f^[n + 1] ⁻¹' V)
    (fun n ↦ hV_clopen.isOpen.preimage (f.continuous.iterate (n + 1))) hcov
  let N : ℕ := (t_fin.sup id) + 1
  have hret_le : ∀ p : C, retTime p ≤ N := fun p ↦ by
    obtain ⟨n, hn_mem, hnp⟩ := mem_iUnion₂.mp (ht_cov (mem_univ p))
    have hn_le : n ≤ t_fin.sup id := Finset.le_sup (f := id) hn_mem
    have hfind : retTime p ≤ n + 1 := Nat.find_le ⟨Nat.succ_le_succ (Nat.zero_le n), hnp⟩
    omega
  have hhit_le : ∀ p : C, hitTime p ≤ N := fun p ↦ by
    by_cases hp : p ∈ V
    · simp [hitTime, hp]
    · simp [hitTime, hp, hret_le p]
  refine ⟨(fun k : ℕ ↦ (f.symm)^[k] q) '' (Finset.range (N + 1) : Set ℕ),
    (Finset.finite_toSet _).image _, fun p s hpsK ↦ ?_⟩
  have hq : psiRaw (p, s) = q := hpsi_const (phi f (p, s)) hpsK
  by_cases hs : s < t₁
  · simp only [psiRaw, hs, ↓reduceIte] at hq
    have hinv := iterate_symm_iterate_eq f (hitTime p) p
    rw [hq] at hinv
    exact ⟨hitTime p, Finset.mem_range.mpr (Nat.lt_succ_of_le (hhit_le p)), hinv⟩
  · simp only [psiRaw, hs, ↓reduceIte] at hq
    have hinv := iterate_symm_iterate_eq f (retTime p) p
    rw [hq] at hinv
    exact ⟨retTime p, Finset.mem_range.mpr (Nat.lt_succ_of_le (hret_le p)), hinv⟩

/-- **Gutek's Indecomposability Theorem** (`ℤ`-orbit version): if `C` is a nonempty compact
Hausdorff totally disconnected perfect space and every two-sided `ℤ`-orbit of `f : C ≃ₜ C` is
dense, then the suspension quotient `CantorSuspension f` is an indecomposable continuum. -/
theorem isIndecomposable_cantorSuspension [CompactSpace C] [T2Space C]
    [TotallyDisconnectedSpace C] [PerfectSpace C] [Nonempty C] (f : C ≃ₜ C)
    (horb : ∀ p : C, Dense (Set.range fun n : ℤ ↦ (f ^ n) p)) :
    IsIndecomposable (CantorSuspension f) := by
  have : ConnectedSpace (CantorSuspension f) :=
    connectedSpace_cantorSuspension f ⟨Classical.arbitrary C, horb (Classical.arbitrary C)⟩
  refine isIndecomposable_of_forall_interior_eq_empty fun K hK hK_ne ↦ by_contra fun hint_ne ↦ ?_
  obtain ⟨V, t₁, hV_clopen, hV_ne, ht₁_Ioo, hK_sub⟩ :=
    exists_clopen_Ioo_subset_preimage_compl f hK hK_ne
  obtain ⟨F, hF_fin, hK_sub_F⟩ :=
    exists_finite_fst_cover_of_disjoint_clopen_slice f horb hV_clopen hV_ne ht₁_Ioo hK hK_sub
  have hint_pre_open : IsOpen (phi f ⁻¹' interior K) := isOpen_interior.preimage (continuous_phi f)
  have hint_pre_ne : (phi f ⁻¹' interior K).Nonempty := by
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hint_ne
    obtain ⟨z, rfl⟩ := phi_surjective f w
    exact ⟨z, hw⟩
  obtain ⟨⟨p₁, s₁⟩, hp₁s₁⟩ := hint_pre_ne
  obtain ⟨U, J, hU_open, _, hp₁U, hs₁J, hUJ⟩ := isOpen_prod_iff.mp hint_pre_open p₁ s₁ hp₁s₁
  have hUF : U ⊆ F := fun p hpU ↦ hK_sub_F p s₁ (interior_subset (hUJ (mk_mem_prod hpU hs₁J)))
  have hU_fin : U.Finite := hF_fin.subset hUF
  have hacc : AccPt p₁ (𝓟 U) := hU_open.preperfect p₁ hp₁U
  rw [accPt_iff_nhds] at hacc
  have hnhds : (U \ {p₁})ᶜ ∈ 𝓝 p₁ :=
    (hU_fin.sdiff.isClosed.isOpen_compl).mem_nhds fun h ↦ h.2 rfl
  obtain ⟨y, ⟨hy_not, hyU⟩, hy_ne⟩ := hacc _ hnhds
  exact hy_not ⟨hyU, hy_ne⟩

/-- **Gutek's Indecomposability Theorem** (forward `ℕ`-orbit version): if `C` is a nonempty compact
Hausdorff totally disconnected perfect space and every forward `ℕ`-orbit of `f : C ≃ₜ C` is
dense, then the suspension quotient `CantorSuspension f` is an indecomposable continuum. -/
theorem isIndecomposable_cantorSuspension_of_dense_forwardOrbit [CompactSpace C] [T2Space C]
    [TotallyDisconnectedSpace C] [PerfectSpace C] [Nonempty C] (f : C ≃ₜ C)
    (horb : ∀ p : C, Dense (Set.range fun n : ℕ ↦ f^[n] p)) :
    IsIndecomposable (CantorSuspension f) := by
  refine isIndecomposable_cantorSuspension f fun p ↦ (horb p).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨(n : ℤ), homeomorph_zpow_nat_apply f n p⟩

end GutekIndecomposability

section Witnesses

open Set

/-- For the identity homeomorphism on `Bool`, the suspension
`CantorSuspension (Homeomorph.refl Bool)` is disconnected (and therefore not indecomposable),
showing the necessity of a dense-orbit hypothesis in `connectedSpace_cantorSuspension` and
`isIndecomposable_cantorSuspension`. -/
theorem not_connectedSpace_cantorSuspension_refl_bool :
    ¬ ConnectedSpace (CantorSuspension (Homeomorph.refl Bool)) := by
  intro hconn
  let f : Bool ≃ₜ Bool := Homeomorph.refl Bool
  let A : Set (CantorSuspension f) := phi f '' (({true} : Set Bool) ×ˢ univ)
  have hpre : phi f ⁻¹' A = ({true} : Set Bool) ×ˢ univ := by
    ext ⟨b, s⟩
    simp only [A, mem_preimage, mem_image, mem_prod, mem_singleton_iff, mem_univ, and_true]
    constructor
    · rintro ⟨⟨b', s'⟩, rfl, h⟩
      rcases (phi_eq_iff f).mp h with heq | ⟨_, _, hb⟩ | ⟨_, _, hb⟩
      · exact congrArg Prod.fst heq.symm
      · exact hb
      · exact hb.symm
    · intro hb
      exact ⟨(b, s), hb, rfl⟩
  have hA_open : IsOpen A := by
    rw [← (isQuotientMap_phi f).isOpen_preimage, hpre]
    exact (isOpen_discrete {true}).prod isOpen_univ
  have hA_closed : IsClosed A :=
    isClosedMap_phi f _ ((isClosed_discrete {true}).prod isClosed_univ)
  have hA_univ : A = univ :=
    IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨phi f (true, 0), (true, 0), ⟨rfl, mem_univ _⟩, rfl⟩
  have hmem : phi f (false, 0) ∈ A := hA_univ.symm ▸ mem_univ _
  rw [← mem_preimage, hpre] at hmem
  exact Bool.false_ne_true hmem.1

/-- Non-indecomposability witness on `Bool` for `Homeomorph.refl Bool`. -/
theorem not_isIndecomposable_cantorSuspension_refl_bool :
    ¬ IsIndecomposable (CantorSuspension (Homeomorph.refl Bool)) :=
  fun h ↦ not_connectedSpace_cantorSuspension_refl_bool h.connectedSpace

end Witnesses

end Papers.arxiv_2212_09893
