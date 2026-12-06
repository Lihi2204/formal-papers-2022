module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themba Dube, Amartya Goswami, "Ideal
   spaces: An extension of structure spaces of rings", arXiv:2203.09586v2,
   https://arxiv.org/abs/2203.09586, DOI: https://doi.org/10.1142/s0219498823502456. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Ideals
public import Papers.arxiv_2203_09586.CompactnessSobriety

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.ZMod.LocalRing

/-!
# Connectedness of Ideal Spaces

Formalizes (inside `namespace Papers.arxiv_2203_09586`, under standard Lean axioms)
Subsection 3.3 of *Ideal spaces: An extension of structure spaces of rings* by
Themba Dube and Amartya Goswami (`arXiv:2203.09586v2`, `hull-kernel.tex`),
covering strong disconnectivity of closed subbases and bases, binary intersection closure of
$\mathcal{B}_{\mathtt{h}}$, the characterization of disconnectedness of quasi-compact ideal spaces
via $\mathcal{B}_{\mathtt{h}}$, nontrivial idempotents from strong disconnectivity of
$\mathcal{S}_{\mathtt{h}}$ over rings with zero Jacobson radical, the product counterexample
$\mathbb{Z} \times \mathbb{Z}$, connectedness of ideal spaces containing the zero ideal, examples of
connected ideal spaces, the homeomorphism between a compact Hausdorff space $Y$ and
$\mathtt{Max}(C(Y, \mathbb{R}))$, and supplementary results on $\mathtt{Max}(R)$ over integral
domains, fields, and local rings.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2203_09586` under `IdealSpace`:

- **Strong disconnectivity**: `IdealSpace.StronglyDisconnects`,
  `IdealSpace.not_connectedSpace_of_stronglyDisconnects`,
  `IdealSpace.stronglyDisconnects_isClosed_iff`,
  `IdealSpace.not_isPreconnected_univ_iff_stronglyDisconnects_isClosed`,
  `IdealSpace.stronglyDisconnects_of_isClosedBasis_of_not_isPreconnected`,
  `IdealSpace.stronglyDisconnects_of_isClosedBasis_of_not_connectedSpace`.
- **Disconnectedness of quasi-compact ideal spaces**: `IdealSpace.inter_mem_basicCloseds`,
  `IdealSpace.not_isPreconnected_iff_stronglyDisconnects_basicCloseds`,
  `IdealSpace.not_connectedSpace_iff_stronglyDisconnects_basicCloseds`.
- **Nontrivial idempotents & $\mathbb{Z} \times \mathbb{Z}$ counterexample**:
  `IdealSpace.exists_idempotent_span_eq_of_sup_eq_top_of_mul_eq_bot`,
  `IdealSpace.exists_nontrivial_idempotent_hull_partition_of_stronglyDisconnects`,
  `IdealSpace.exists_nontrivial_idempotent_of_stronglyDisconnects_subbasicCloseds`,
  `IdealSpace.jacobson_int_prod_int`,
  `IdealSpace.isIdempotentElem_int_prod_int_iff`,
  `IdealSpace.not_stronglyDisconnects_subbasicCloseds_properIdeals_int_prod_int`.
- **Connectedness from $\bot \in X$ & Examples**: `IdealSpace.irreducibleSpace_of_bot_mem`,
  `IdealSpace.connectedSpace_of_bot_mem`, `IdealSpace.connectedSpace_properIdeals`,
  `IdealSpace.connectedSpace_fgIdeals`, `IdealSpace.connectedSpace_principalIdeals`,
  `IdealSpace.connectedSpace_primeIdeals_of_isDomain`,
  `IdealSpace.connectedSpace_minimalPrimeIdeals_of_isDomain`,
  `IdealSpace.connectedSpace_maximalIdeals_of_isField`,
  `IdealSpace.connectedSpace_maximalIdeals_of_isLocalRing`,
  `IdealSpace.exists_isDomain_not_connectedSpace_maximalIdeals`,
  `IdealSpace.connectedSpace_maximalIdeals_zmod4_and_bot_notMem`,
  `IdealSpace.homeomorphMaximalSpectrumContinuousMap`,
  `IdealSpace.homeomorphMaximalSpectrumContinuousMap_apply_asIdeal`,
  `IdealSpace.homeomorphMaximalSpectrumContinuousMap_symm_apply_eq_iff`,
  `IdealSpace.connectedSpace_maximalIdeals_continuousMap_unitInterval_bot_notMem`.

## Source correspondence

- Definition 3.20 and Subsection 3.3 remarks: `StronglyDisconnects`,
  `not_isPreconnected_univ_of_stronglyDisconnects`, `not_connectedSpace_of_stronglyDisconnects`,
  `stronglyDisconnects_isClosed_iff`, `not_isPreconnected_univ_iff_stronglyDisconnects_isClosed`.
- Theorem 3.21: `stronglyDisconnects_of_isClosedBasis_of_not_isPreconnected`,
  `stronglyDisconnects_of_isClosedBasis_of_not_connectedSpace`.
- Lemma 3.22: `inter_mem_basicCloseds`.
- Corollary 3.23: `not_isPreconnected_iff_stronglyDisconnects_basicCloseds`,
  `not_connectedSpace_iff_stronglyDisconnects_basicCloseds`.
- Proposition 3.24 and Remark 3.25:
  `exists_idempotent_span_eq_of_sup_eq_top_of_mul_eq_bot`,
  `exists_nontrivial_idempotent_hull_partition_of_stronglyDisconnects`,
  `exists_nontrivial_idempotent_of_stronglyDisconnects_subbasicCloseds`.
- Example 3.26: `jacobson_int_prod_int`, `isIdempotentElem_int_prod_int_iff`,
  `not_stronglyDisconnects_subbasicCloseds_properIdeals_int_prod_int`.
- Theorem 3.27: `irreducibleSpace_of_bot_mem`, `connectedSpace_of_bot_mem`.
- Examples 3.28: `connectedSpace_properIdeals`, `connectedSpace_fgIdeals`,
  `connectedSpace_principalIdeals`, `connectedSpace_primeIdeals_of_isDomain`,
  `connectedSpace_minimalPrimeIdeals_of_isDomain`, plus supplementary results for
  `maximalIdeals` (`connectedSpace_maximalIdeals_of_isField`,
  `connectedSpace_maximalIdeals_of_isLocalRing`,
  `exists_isDomain_not_connectedSpace_maximalIdeals`).
- Subsection 3.3 converse counterexamples:
  `connectedSpace_maximalIdeals_zmod4_and_bot_notMem`,
  `homeomorphMaximalSpectrumContinuousMap`,
  `connectedSpace_maximalIdeals_continuousMap_unitInterval_bot_notMem`.
-/

public section

namespace Papers.arxiv_2203_09586

open Set TopologicalSpace Topology

namespace IdealSpace

/-! ### Strong Disconnectivity and Compact Disconnected Spaces -/

section StrongDisconnectivity

variable {Y : Type*}

/-- A collection `𝒮` of subsets of `Y` *strongly disconnects* `Y` if there exist two non-empty
members `A, B ∈ 𝒮` that partition `Y` (`A ∪ B = Set.univ` and `A ∩ B = ∅`). -/
def StronglyDisconnects (𝒮 : Set (Set Y)) : Prop :=
  ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ A ∩ B = ∅

lemma stronglyDisconnects_def (𝒮 : Set (Set Y)) :
    StronglyDisconnects 𝒮 =
      (∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ A ∩ B = ∅) := by rfl

@[grind =] theorem stronglyDisconnects_iff {𝒮 : Set (Set Y)} :
    StronglyDisconnects 𝒮 ↔
      ∃ A ∈ 𝒮, ∃ B ∈ 𝒮, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ A ∩ B = ∅ := Iff.rfl

private lemma biInter_mem_of_inter_mem {ℬ : Set (Set Y)}
    (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) {s : Finset (Set Y)} (hs : s.Nonempty)
    (hsub : (s : Set (Set Y)) ⊆ ℬ) : ⋂ F ∈ s, F ∈ ℬ := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t ha ih =>
    by_cases ht : t.Nonempty
    · have haℬ : a ∈ ℬ := hsub (Finset.mem_coe.mpr (Finset.mem_cons_self a t))
      have htℬ : (t : Set (Set Y)) ⊆ ℬ := fun x hx ↦
        hsub (Finset.mem_coe.mpr (Finset.mem_cons_of_mem hx))
      have hEq : (⋂ F ∈ Finset.cons a t ha, F) = a ∩ ⋂ F ∈ t, F := by
        ext x; simp
      rw [hEq]
      exact hinter a haℬ _ (ih ht htℬ)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hsub (Finset.mem_coe.mpr (Finset.mem_cons_self a ∅))

variable [TopologicalSpace Y]

/-- If a collection `𝒮` of closed subsets of `Y` strongly disconnects `Y`, then `Set.univ` is not
preconnected. -/
theorem not_isPreconnected_univ_of_stronglyDisconnects {𝒮 : Set (Set Y)}
    (hcl : ∀ A ∈ 𝒮, IsClosed A) (hdisc : StronglyDisconnects 𝒮) :
    ¬ IsPreconnected (Set.univ : Set Y) := by
  obtain ⟨A, hA, B, hB, hAne, hBne, hunion, hinter⟩ := stronglyDisconnects_iff.mp hdisc
  intro hpre
  have hne := (isPreconnected_closed_iff.mp hpre) A B (hcl A hA) (hcl B hB)
    (by rw [hunion]) (by simpa using hAne) (by simpa using hBne)
  simp [hinter] at hne

/-- If a collection `𝒮` of closed subsets of `Y` strongly disconnects `Y`, then `Y` is not
connected. -/
theorem not_connectedSpace_of_stronglyDisconnects {𝒮 : Set (Set Y)}
    (hcl : ∀ A ∈ 𝒮, IsClosed A) (hdisc : StronglyDisconnects 𝒮) :
    ¬ ConnectedSpace Y :=
  fun hconn ↦ not_isPreconnected_univ_of_stronglyDisconnects hcl hdisc hconn.isPreconnected_univ

/-- A topological space `Y` has non-preconnected `Set.univ` if and only if the collection of all
closed subsets of `Y` strongly disconnects `Y`. -/
theorem not_isPreconnected_univ_iff_stronglyDisconnects_isClosed :
    ¬ IsPreconnected (Set.univ : Set Y) ↔ StronglyDisconnects {A : Set Y | IsClosed A} := by
  refine ⟨fun hnot ↦ ?_, not_isPreconnected_univ_of_stronglyDisconnects (fun _ h ↦ h)⟩
  rw [isPreconnected_closed_iff] at hnot
  push Not at hnot
  obtain ⟨A, B, hA, hB, hcov, hAne, hBne, hdisj⟩ := hnot
  rw [stronglyDisconnects_iff]
  exact ⟨A, hA, B, hB, by simpa using hAne, by simpa using hBne,
    Set.eq_univ_of_univ_subset hcov, by simpa using hdisj⟩

/-- A non-empty topological space `Y` is disconnected if and only if the collection of all closed
subsets of `Y` strongly disconnects `Y`. -/
theorem stronglyDisconnects_isClosed_iff [Nonempty Y] :
    ¬ ConnectedSpace Y ↔ StronglyDisconnects {A : Set Y | IsClosed A} := by
  rw [← not_isPreconnected_univ_iff_stronglyDisconnects_isClosed]
  exact not_congr ⟨fun h ↦ h.isPreconnected_univ,
    fun h ↦ { isPreconnected_univ := h, toNonempty := inferInstance }⟩

/-- If a quasi-compact topological space `Y` is disconnected (in the sense that `Set.univ` is not
preconnected), then every closed basis `ℬ` closed under binary intersections strongly disconnects
`Y`. -/
theorem stronglyDisconnects_of_isClosedBasis_of_not_isPreconnected [CompactSpace Y]
    {ℬ : Set (Set Y)} (hℬ : IsClosedBasis ℬ) (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ)
    (hdisc : ¬ IsPreconnected (Set.univ : Set Y)) :
    StronglyDisconnects ℬ := by
  classical
  obtain ⟨A, hA, B, hB, hAne, hBne, hunion, hAB⟩ :=
    stronglyDisconnects_iff.mp (not_isPreconnected_univ_iff_stronglyDisconnects_isClosed.mp hdisc)
  obtain ⟨𝒜, h𝒜, rfl⟩ := hℬ.isClosed_iff_eq_sInter.mp hA
  obtain ⟨𝒞, h𝒞, rfl⟩ := hℬ.isClosed_iff_eq_sInter.mp hB
  have h𝒜ne : 𝒜.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.sInter_empty, Set.univ_inter] at hAB
    exact hBne.ne_empty hAB
  have h𝒞ne : 𝒞.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.sInter_empty, Set.inter_univ] at hAB
    exact hAne.ne_empty hAB
  obtain ⟨A₀, hA₀⟩ := h𝒜ne
  obtain ⟨C₀, hC₀⟩ := h𝒞ne
  have hcomp : IsCompact (Set.univ : Set Y) := isCompact_univ
  have hsInter_disj : Disjoint (Set.univ : Set Y) (⋂ F : ↥(𝒜 ∪ 𝒞), F.1) := by
    rw [Set.disjoint_iff_inter_eq_empty, Set.univ_inter]
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    have hx : x ∉ (⋂₀ 𝒜) ∩ (⋂₀ 𝒞) := by rw [hAB]; exact Set.notMem_empty x
    rw [Set.mem_inter_iff, not_and_or, Set.mem_sInter, Set.mem_sInter] at hx
    push Not at hx
    rcases hx with ⟨F, hF, hxF⟩ | ⟨F, hF, hxF⟩
    · exact ⟨⟨F, Or.inl hF⟩, hxF⟩
    · exact ⟨⟨F, Or.inr hF⟩, hxF⟩
  have hclosed_fam : ∀ F : ↥(𝒜 ∪ 𝒞), IsClosed F.1 := fun F ↦ by
    rcases F.2 with hF | hF
    · exact hℬ.isClosed (h𝒜 hF)
    · exact hℬ.isClosed (h𝒞 hF)
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subfamily_closed (fun F : ↥(𝒜 ∪ 𝒞) ↦ F.1) hclosed_fam
    hsInter_disj
  let t₁ : Finset (Set Y) := insert A₀ ((t.image Subtype.val).filter (· ∈ 𝒜))
  let t₂ : Finset (Set Y) := insert C₀ ((t.image Subtype.val).filter (· ∈ 𝒞))
  have ht₁_sub : (t₁ : Set (Set Y)) ⊆ 𝒜 := fun F hF ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hF) with rfl | hmem
    · exact hA₀
    · exact (Finset.mem_filter.mp hmem).2
  have ht₂_sub : (t₂ : Set (Set Y)) ⊆ 𝒞 := fun F hF ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hF) with rfl | hmem
    · exact hC₀
    · exact (Finset.mem_filter.mp hmem).2
  let Ahat : Set Y := ⋂ F ∈ t₁, F
  let Bhat : Set Y := ⋂ F ∈ t₂, F
  have hAhat_mem : Ahat ∈ ℬ := biInter_mem_of_inter_mem hinter (Finset.insert_nonempty _ _)
    (ht₁_sub.trans h𝒜)
  have hBhat_mem : Bhat ∈ ℬ := biInter_mem_of_inter_mem hinter (Finset.insert_nonempty _ _)
    (ht₂_sub.trans h𝒞)
  have hA_sub : ⋂₀ 𝒜 ⊆ Ahat := fun x hx ↦
    Set.mem_iInter₂.mpr fun F hF ↦ hx F (ht₁_sub (Finset.mem_coe.mpr hF))
  have hB_sub : ⋂₀ 𝒞 ⊆ Bhat := fun x hx ↦
    Set.mem_iInter₂.mpr fun F hF ↦ hx F (ht₂_sub (Finset.mem_coe.mpr hF))
  refine stronglyDisconnects_iff.mpr ⟨Ahat, hAhat_mem, Bhat, hBhat_mem, hAne.mono hA_sub,
    hBne.mono hB_sub, Set.eq_univ_of_subset (Set.union_subset_union hA_sub hB_sub) hunion, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hxA, hxB⟩
  refine Set.disjoint_left.mp ht (Set.mem_univ x) (Set.mem_iInter₂.mpr fun F hFt ↦ ?_)
  rcases F.2 with hFA | hFC
  · exact Set.mem_iInter₂.mp hxA F.1 (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Subtype.val hFt, hFA⟩))
  · exact Set.mem_iInter₂.mp hxB F.1 (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Subtype.val hFt, hFC⟩))

/-- Wrapper for non-empty quasi-compact disconnected spaces: if `Y` is a non-empty quasi-compact
space that is not connected, then every closed basis closed under binary intersections strongly
disconnects `Y`. -/
theorem stronglyDisconnects_of_isClosedBasis_of_not_connectedSpace [Nonempty Y] [CompactSpace Y]
    {ℬ : Set (Set Y)} (hℬ : IsClosedBasis ℬ) (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ)
    (hdisc : ¬ ConnectedSpace Y) :
    StronglyDisconnects ℬ :=
  stronglyDisconnects_of_isClosedBasis_of_not_isPreconnected hℬ hinter
    (fun hpre ↦ hdisc { isPreconnected_univ := hpre, toNonempty := inferInstance })

end StrongDisconnectivity

/-! ### Disconnectedness of Quasi-Compact Ideal Spaces -/

section IdealSpaceDisconnectedness

variable {R : Type*} [CommRing R]

/-- For any ideal space `IdealSpace X`, the closed basis `basicCloseds X` is closed under binary
intersections. -/
theorem inter_mem_basicCloseds (X : Set (Ideal R)) {A B : Set (IdealSpace X)}
    (hA : A ∈ basicCloseds X) (hB : B ∈ basicCloseds X) :
    A ∩ B ∈ basicCloseds X := by
  classical
  obtain ⟨s, rfl⟩ := (mem_basicCloseds_iff X).mp hA
  obtain ⟨t, rfl⟩ := (mem_basicCloseds_iff X).mp hB
  refine (mem_basicCloseds_iff X).mpr ⟨(s ×ˢ t).image (fun p ↦ p.1 ⊔ p.2), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, mem_hull, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩
    exact ⟨a ⊔ b, ⟨a, b, ⟨ha, hb⟩, rfl⟩, sup_le hax hbx⟩
  · rintro ⟨_, ⟨a, b, ⟨ha, hb⟩, rfl⟩, hab⟩
    exact ⟨⟨a, ha, le_sup_left.trans hab⟩, ⟨b, hb, le_sup_right.trans hab⟩⟩

/-- A quasi-compact ideal space `IdealSpace X` is disconnected (i.e., `Set.univ` is not
preconnected) if and only if its closed basis `basicCloseds X` strongly disconnects it. -/
theorem not_isPreconnected_iff_stronglyDisconnects_basicCloseds (X : Set (Ideal R))
    [CompactSpace (IdealSpace X)] :
    ¬ IsPreconnected (Set.univ : Set (IdealSpace X)) ↔ StronglyDisconnects (basicCloseds X) :=
  ⟨stronglyDisconnects_of_isClosedBasis_of_not_isPreconnected (isClosedBasis_basicCloseds X)
      (fun _ hA _ hB ↦ inter_mem_basicCloseds X hA hB),
    not_isPreconnected_univ_of_stronglyDisconnects (fun _ hA ↦ isClosed_basicCloseds hA)⟩

/-- A non-empty quasi-compact ideal space `IdealSpace X` is disconnected if and only if its closed
basis `basicCloseds X` strongly disconnects it. -/
theorem not_connectedSpace_iff_stronglyDisconnects_basicCloseds (X : Set (Ideal R))
    [Nonempty (IdealSpace X)] [CompactSpace (IdealSpace X)] :
    ¬ ConnectedSpace (IdealSpace X) ↔ StronglyDisconnects (basicCloseds X) := by
  rw [← not_isPreconnected_iff_stronglyDisconnects_basicCloseds X]
  exact not_congr ⟨fun h ↦ h.isPreconnected_univ,
    fun h ↦ { isPreconnected_univ := h, toNonempty := inferInstance }⟩

end IdealSpaceDisconnectedness

/-! ### Nontrivial Idempotents and the `ℤ × ℤ` Counterexample -/

section Idempotents

variable {R : Type*} [CommRing R]

/-- If two ideals `a` and `b` of a commutative ring `R` satisfy `a ⊔ b = ⊤` and `a * b = ⊥`, then
there exists an idempotent element `e : R` such that `a = Ideal.span {e}` and
`b = Ideal.span {1 - e}`. -/
theorem exists_idempotent_span_eq_of_sup_eq_top_of_mul_eq_bot {a b : Ideal R}
    (hsup : a ⊔ b = ⊤) (hmul : a * b = ⊥) :
    ∃ e : R, IsIdempotentElem e ∧ a = Ideal.span {e} ∧ b = Ideal.span {1 - e} := by
  have h1 : (1 : R) ∈ a ⊔ b := hsup ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨e, he, f, hf, hef⟩ := h1
  have hfe : f = 1 - e := eq_sub_of_add_eq' hef
  have hmulef : e * f = 0 := by
    have hmem : e * f ∈ a * b := Ideal.mul_mem_mul he hf
    rwa [hmul, Ideal.mem_bot] at hmem
  have hidem : IsIdempotentElem e := by
    change e * e = e
    calc e * e = e * e + e * f := by rw [hmulef, add_zero]
      _ = e * (e + f) := by ring
      _ = e * 1 := by rw [hef]
      _ = e := mul_one e
  refine ⟨e, hidem, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem a).mpr he),
    le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem b).mpr (hfe ▸ hf))⟩
  · intro x hx
    have hxf : x * f = 0 := by
      have hmem : x * f ∈ a * b := Ideal.mul_mem_mul hx hf
      rwa [hmul, Ideal.mem_bot] at hmem
    have hxe : x = e * x := by
      calc x = x * 1 := (mul_one x).symm
        _ = x * (e + f) := by rw [hef]
        _ = x * e + x * f := by ring
        _ = e * x := by rw [hxf, add_zero, mul_comm]
    exact Ideal.mem_span_singleton.mpr ⟨x, hxe⟩
  · intro y hy
    have hey : e * y = 0 := by
      have hmem : e * y ∈ a * b := Ideal.mul_mem_mul he hy
      rwa [hmul, Ideal.mem_bot] at hmem
    have hyf : y = (1 - e) * y := by
      calc y = 1 * y := (one_mul y).symm
        _ = (1 - e) * y + e * y := by ring
        _ = (1 - e) * y := by rw [hey, add_zero]
    exact Ideal.mem_span_singleton.mpr ⟨y, hyf⟩

/-- Strengthened idempotent theorem: if `R` has zero Jacobson radical, `⊤ ∉ X`, `X` contains all
maximal ideals of `R`, and the subbasis `subbasicCloseds X` strongly disconnects `IdealSpace X`,
then there is a non-trivial idempotent `e : R` whose principal-ideal hulls `hull X (Ideal.span {e})`
and `hull X (Ideal.span {1 - e})` partition `IdealSpace X` into two non-empty disjoint sets. -/
theorem exists_nontrivial_idempotent_hull_partition_of_stronglyDisconnects
    {X : Set (Ideal R)} (hjac : Ring.jacobson R = ⊥) (hX : (⊤ : Ideal R) ∉ X)
    (hmax : maximalIdeals R ⊆ X) (hdisc : StronglyDisconnects (subbasicCloseds X)) :
    ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 ∧
      (hull X (Ideal.span {e})).Nonempty ∧
      (hull X (Ideal.span {1 - e})).Nonempty ∧
      hull X (Ideal.span {e}) ∪ hull X (Ideal.span {1 - e}) = Set.univ ∧
      hull X (Ideal.span {e}) ∩ hull X (Ideal.span {1 - e}) = ∅ := by
  obtain ⟨A, hA, B, hB, hAne, hBne, hunion, hinter⟩ := stronglyDisconnects_iff.mp hdisc
  obtain ⟨a, rfl⟩ := (mem_subbasicCloseds_iff X).mp hA
  obtain ⟨b, rfl⟩ := (mem_subbasicCloseds_iff X).mp hB
  have hsup : a ⊔ b = ⊤ :=
    (hasPartitionOfUnity_iff.mp ((hasPartitionOfUnity_iff_maximalIdeals_subset hX).mpr hmax))
      (a ⊔ b) (by rw [hull_sup, hinter])
  have hmul_univ : hull X (a * b) = Set.univ := Set.eq_univ_of_subset
    ((hull_union_subset_hull_inf X a b).trans (hull_inf_subset_hull_mul X a b)) hunion
  have hmul_le_jac : a * b ≤ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal, le_sInf_iff]
    intro m hm
    exact mem_hull.mp (hmul_univ ▸ Set.mem_univ (⟨m, hmax hm⟩ : IdealSpace X))
  have hmul : a * b = ⊥ := le_bot_iff.mp (hmul_le_jac.trans hjac.le)
  obtain ⟨e, hidem, hae, hbe⟩ := exists_idempotent_span_eq_of_sup_eq_top_of_mul_eq_bot hsup hmul
  subst hae hbe
  have he0 : e ≠ 0 := fun h0 ↦ by
    subst h0; rw [show Ideal.span ({(1 - 0 : R)} : Set R) = ⊤ by simp, hull_top hX] at hBne
    exact hBne.ne_empty rfl
  have he1 : e ≠ 1 := fun h1 ↦ by
    subst h1; rw [show Ideal.span ({(1 : R)} : Set R) = ⊤ by simp, hull_top hX] at hAne
    exact hAne.ne_empty rfl
  exact ⟨e, hidem, he0, he1, hAne, hBne, hunion, hinter⟩

/-- If `R` has zero Jacobson radical, `⊤ ∉ X`, `X` contains all maximal ideals of `R`, and
`subbasicCloseds X` strongly disconnects `IdealSpace X`, then `R` has a non-trivial idempotent
element. -/
theorem exists_nontrivial_idempotent_of_stronglyDisconnects_subbasicCloseds
    {X : Set (Ideal R)} (hjac : Ring.jacobson R = ⊥) (hX : (⊤ : Ideal R) ∉ X)
    (hmax : maximalIdeals R ⊆ X) (hdisc : StronglyDisconnects (subbasicCloseds X)) :
    ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  obtain ⟨e, hidem, he0, he1, -⟩ :=
    exists_nontrivial_idempotent_hull_partition_of_stronglyDisconnects
      hjac hX hmax hdisc
  exact ⟨e, hidem, he0, he1⟩

private lemma jacobson_int_eq_bot : Ring.jacobson ℤ = ⊥ := by
  rw [eq_bot_iff]
  intro n hn
  rw [Ideal.mem_bot]
  by_contra hne
  obtain ⟨p, hp, hndvd⟩ : ∃ p : ℕ, Nat.Prime p ∧ ¬ (p : ℤ) ∣ n := by
    obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    refine ⟨p, hp, fun hdvd ↦ ?_⟩
    have hnat : p ∣ n.natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnat
    omega
  have hmax : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hmem : n ∈ Ideal.span ({(p : ℤ)} : Set ℤ) :=
    Ring.jacobson_le_of_isMaximal (Ideal.span {(p : ℤ)}) hn
  exact hndvd (Ideal.mem_span_singleton.mp hmem)

/-- The product ring `ℤ × ℤ` has zero Jacobson radical. -/
theorem jacobson_int_prod_int : Ring.jacobson (ℤ × ℤ) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  have h1 : x.1 ∈ Ring.jacobson ℤ := by
    have hle : Ring.jacobson (ℤ × ℤ) ≤ Ideal.comap (RingHom.fst ℤ ℤ) (Ring.jacobson ℤ) :=
      Ring.le_comap_jacobson (RingHom.fst ℤ ℤ)
    exact hle hx
  have h2 : x.2 ∈ Ring.jacobson ℤ := by
    have hle : Ring.jacobson (ℤ × ℤ) ≤ Ideal.comap (RingHom.snd ℤ ℤ) (Ring.jacobson ℤ) :=
      Ring.le_comap_jacobson (RingHom.snd ℤ ℤ)
    exact hle hx
  rw [jacobson_int_eq_bot, Ideal.mem_bot] at h1 h2
  exact Prod.ext h1 h2

/-- Classification of idempotent elements in `ℤ × ℤ`: they are precisely `(0, 0)`, `(1, 1)`,
`(1, 0)`, and `(0, 1)`. -/
theorem isIdempotentElem_int_prod_int_iff (e : ℤ × ℤ) :
    IsIdempotentElem e ↔ e = (0, 0) ∨ e = (1, 1) ∨ e = (1, 0) ∨ e = (0, 1) := by
  have hint : ∀ k : ℤ, k * k = k ↔ k = 0 ∨ k = 1 := fun k ↦ by
    constructor
    · intro h
      have h0 : k * (k - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (sub_eq_zero.mp h1)
    · rintro (rfl | rfl) <;> norm_num
  rcases e with ⟨a, b⟩
  simp only [IsIdempotentElem, Prod.mk_mul_mk, Prod.mk.injEq, hint]
  tauto

/-- Counterexample showing that having zero Jacobson radical, containing all maximal ideals, and
possessing non-trivial idempotents does not imply that `subbasicCloseds` strongly disconnects the
ideal space: on `ℤ × ℤ`, `subbasicCloseds (properIdeals (ℤ × ℤ))` does not strongly disconnect
`IdealSpace (properIdeals (ℤ × ℤ))`. -/
theorem not_stronglyDisconnects_subbasicCloseds_properIdeals_int_prod_int :
    ¬ StronglyDisconnects (subbasicCloseds (properIdeals (ℤ × ℤ))) := by
  intro hdisc
  have hmax : maximalIdeals (ℤ × ℤ) ⊆ properIdeals (ℤ × ℤ) := fun _ hm ↦ hm.ne_top
  obtain ⟨e, hidem, he0, he1, _, _, hunion, _⟩ :=
    exists_nontrivial_idempotent_hull_partition_of_stronglyDisconnects
      jacobson_int_prod_int (top_notMem_properIdeals (ℤ × ℤ)) hmax hdisc
  let I : Ideal (ℤ × ℤ) := Ideal.span {((2 : ℤ), (2 : ℤ))}
  have hI_mem : I ∈ properIdeals (ℤ × ℤ) := by
    rw [mem_properIdeals]
    intro htop
    have h1 : ((1 : ℤ), (1 : ℤ)) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp h1
    have hfst := congrArg Prod.fst hr
    dsimp at hfst
    omega
  have hmem : (⟨I, hI_mem⟩ : IdealSpace (properIdeals (ℤ × ℤ))) ∈
      hull (properIdeals (ℤ × ℤ)) (Ideal.span {e}) ∪
      hull (properIdeals (ℤ × ℤ)) (Ideal.span {1 - e}) := by
    rw [hunion]; exact Set.mem_univ _
  have hnot10 : ¬ Ideal.span {((1 : ℤ), (0 : ℤ))} ≤ I := by
    intro hle
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl))
    have hfst := congrArg Prod.fst hr
    dsimp at hfst
    omega
  have hnot01 : ¬ Ideal.span {((0 : ℤ), (1 : ℤ))} ≤ I := by
    intro hle
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl))
    have hsnd := congrArg Prod.snd hr
    dsimp at hsnd
    omega
  rcases (isIdempotentElem_int_prod_int_iff e).mp hidem with rfl | rfl | rfl | rfl
  · exact he0 rfl
  · exact he1 rfl
  · rcases hmem with hle | hle
    · exact hnot10 (mem_hull.mp hle)
    · have hsub : (1 : ℤ × ℤ) - (1, 0) = (0, 1) := by ext <;> norm_num
      rw [hsub] at hle
      exact hnot01 (mem_hull.mp hle)
  · rcases hmem with hle | hle
    · exact hnot01 (mem_hull.mp hle)
    · have hsub : (1 : ℤ × ℤ) - (0, 1) = (1, 0) := by ext <;> norm_num
      rw [hsub] at hle
      exact hnot10 (mem_hull.mp hle)

end Idempotents

/-! ### Connectedness from `⊥ ∈ X`, Examples, and Counterexamples -/

section ConnectednessFromBot

variable {R : Type*} [CommRing R]

/-- If the zero ideal `⊥` belongs to `X`, then `IdealSpace X` is an irreducible topological
space. -/
theorem irreducibleSpace_of_bot_mem {X : Set (Ideal R)} (hbot : (⊥ : Ideal R) ∈ X) :
    IrreducibleSpace (IdealSpace X) := by
  have hirr : IsIrreducible (Set.univ : Set (IdealSpace X)) := by
    rw [← hull_bot X]
    exact isIrreducible_hull_of_mem hbot
  exact { isPreirreducible_univ := hirr.isPreirreducible
          toNonempty := ⟨⟨⊥, hbot⟩⟩ }

/-- If the zero ideal `⊥` belongs to `X`, then `IdealSpace X` is a connected topological space. -/
theorem connectedSpace_of_bot_mem {X : Set (Ideal R)} (hbot : (⊥ : Ideal R) ∈ X) :
    ConnectedSpace (IdealSpace X) :=
  let _ := irreducibleSpace_of_bot_mem hbot
  inferInstance

/-- For any nontrivial commutative ring `R`, `IdealSpace (properIdeals R)` is connected. -/
theorem connectedSpace_properIdeals [Nontrivial R] :
    ConnectedSpace (IdealSpace (properIdeals R)) :=
  connectedSpace_of_bot_mem (mem_properIdeals.mpr bot_ne_top)

/-- For any nontrivial commutative ring `R`, `IdealSpace (fgIdeals R)` is connected. -/
theorem connectedSpace_fgIdeals [Nontrivial R] :
    ConnectedSpace (IdealSpace (fgIdeals R)) :=
  connectedSpace_of_bot_mem ⟨bot_ne_top, Submodule.fg_bot⟩

/-- For any nontrivial commutative ring `R`, `IdealSpace (principalIdeals R)` is connected. -/
theorem connectedSpace_principalIdeals [Nontrivial R] :
    ConnectedSpace (IdealSpace (principalIdeals R)) :=
  connectedSpace_of_bot_mem ⟨bot_ne_top, ⟨⟨0, by simp⟩⟩⟩

/-- If `R` is an integral domain, then `IdealSpace (primeIdeals R)` is connected. -/
theorem connectedSpace_primeIdeals_of_isDomain [IsDomain R] :
    ConnectedSpace (IdealSpace (primeIdeals R)) :=
  connectedSpace_of_bot_mem Ideal.isPrime_bot

/-- If `R` is an integral domain, then `IdealSpace (minimalPrimeIdeals R)` is connected. -/
theorem connectedSpace_minimalPrimeIdeals_of_isDomain [IsDomain R] :
    ConnectedSpace (IdealSpace (minimalPrimeIdeals R)) :=
  connectedSpace_of_bot_mem ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩

/-- If `R` is a field, then `IdealSpace (maximalIdeals R)` is connected (since `⊥` is maximal). -/
theorem connectedSpace_maximalIdeals_of_isField (hR : IsField R) :
    ConnectedSpace (IdealSpace (maximalIdeals R)) := by
  let _ : Field R := hR.toField
  exact connectedSpace_of_bot_mem Ideal.bot_isMaximal

/-- If `R` is a local ring, then `IdealSpace (maximalIdeals R)` is a singleton and hence
connected. -/
theorem connectedSpace_maximalIdeals_of_isLocalRing [IsLocalRing R] :
    ConnectedSpace (IdealSpace (maximalIdeals R)) := by
  have hsub : (Set.univ : Set (IdealSpace (maximalIdeals R))).Subsingleton := by
    intro s _ t _
    exact IdealSpace.ext
      ((IsLocalRing.eq_maximalIdeal s.mem).trans (IsLocalRing.eq_maximalIdeal t.mem).symm)
  exact { isPreconnected_univ := hsub.isPreconnected
          toNonempty := ⟨⟨IsLocalRing.maximalIdeal R, IsLocalRing.maximalIdeal.isMaximal R⟩⟩ }

end ConnectednessFromBot

/-! ### Supplementary Witness for `Max(R)` over an Integral Domain -/

section DomainMaximalCounterexample

private lemma isMaximal_span_int_prime {p : ℕ} (hp : Nat.Prime p) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible

/-- Counterexample refuting the claim that `IdealSpace (maximalIdeals R)` is connected for every
integral domain `R`: the localization of `ℤ` at the complement of `2ℤ ∪ 3ℤ` is an integral domain
whose maximal ideal space is a two-point $T_1$ (hence discrete) space and therefore disconnected. -/
theorem exists_isDomain_not_connectedSpace_maximalIdeals :
    ∃ (R : Type) (_ : CommRing R), IsDomain R ∧
      ¬ ConnectedSpace (IdealSpace (maximalIdeals R)) := by
  let p₂ : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let p₃ : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hp₂ : p₂.IsPrime :=
    (isMaximal_span_int_prime Nat.prime_two).isPrime
  have hp₃ : p₃.IsPrime :=
    (isMaximal_span_int_prime Nat.prime_three).isPrime
  let S : Submonoid ℤ := p₂.primeCompl ⊓ p₃.primeCompl
  let R := Localization S
  have hS_nzd : S ≤ nonZeroDivisors ℤ := fun x hx ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦ hx.1 (h0 ▸ p₂.zero_mem)
  have hDom : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hS_nzd
  have hdisj₂ : Disjoint (S : Set ℤ) (p₂ : Set ℤ) := Set.disjoint_left.mpr fun _ hxS ↦ hxS.1
  have hdisj₃ : Disjoint (S : Set ℤ) (p₃ : Set ℤ) := Set.disjoint_left.mpr fun _ hxS ↦ hxS.2
  let e := IsLocalization.orderIsoOfPrime S R
  let q₂ : Ideal R := (e.symm ⟨p₂, hp₂, hdisj₂⟩).1
  let q₃ : Ideal R := (e.symm ⟨p₃, hp₃, hdisj₃⟩).1
  have hq₂_prime : q₂.IsPrime := (e.symm ⟨p₂, hp₂, hdisj₂⟩).2
  have hq₃_prime : q₃.IsPrime := (e.symm ⟨p₃, hp₃, hdisj₃⟩).2
  have hle_two_or_three : ∀ (q : Ideal R) (hq : q.IsPrime), q ≤ q₂ ∨ q ≤ q₃ := by
    intro q hq
    have hdisj : Disjoint (S : Set ℤ) ((e ⟨q, hq⟩).1 : Set ℤ) := (e ⟨q, hq⟩).2.2
    have hfin : ((e ⟨q, hq⟩).1 : Set ℤ) ⊆ ⋃ i ∈ ({false, true} : Finset Bool),
        ((if i then p₃ else p₂ : Ideal ℤ) : Set ℤ) := by
      intro x hx
      have hsub : x ∈ (p₂ : Set ℤ) ∪ (p₃ : Set ℤ) := by
        by_contra hnot; rw [Set.mem_union, not_or] at hnot
        exact Set.disjoint_left.mp hdisj hnot hx
      rcases hsub with hx₂ | hx₃
      · exact Set.mem_biUnion (x := false) (by simp) (by simpa using hx₂)
      · exact Set.mem_biUnion (x := true) (by simp) (by simpa using hx₃)
    obtain ⟨i, _, hi⟩ := (Ideal.subset_union_prime (s := ({false, true} : Finset Bool))
      (f := fun b : Bool ↦ if b then p₃ else p₂) false true
      (fun b _ hbf hbt ↦ by cases b <;> contradiction)).mp hfin
    cases i
    · left
      exact show (⟨q, hq⟩ : {p : Ideal R // p.IsPrime}) ≤ e.symm ⟨p₂, hp₂, hdisj₂⟩ from
        by simpa using e.symm.monotone (show e ⟨q, hq⟩ ≤ ⟨p₂, hp₂, hdisj₂⟩ from hi)
    · right
      exact show (⟨q, hq⟩ : {p : Ideal R // p.IsPrime}) ≤ e.symm ⟨p₃, hp₃, hdisj₃⟩ from
        by simpa using e.symm.monotone (show e ⟨q, hq⟩ ≤ ⟨p₃, hp₃, hdisj₃⟩ from hi)
  have hnot_q₂₃ : ¬ q₂ ≤ q₃ := fun hle ↦ by
    have hp₂₃ : p₂ ≤ p₃ := by
      simpa using e.monotone (show e.symm ⟨p₂, hp₂, hdisj₂⟩ ≤ e.symm ⟨p₃, hp₃, hdisj₃⟩ from hle)
    have h2 : (2 : ℤ) ∈ p₃ := hp₂₃ (Ideal.subset_span rfl)
    rw [Ideal.mem_span_singleton] at h2; omega
  have hnot_q₃₂ : ¬ q₃ ≤ q₂ := fun hle ↦ by
    have hp₃₂ : p₃ ≤ p₂ := by
      simpa using e.monotone (show e.symm ⟨p₃, hp₃, hdisj₃⟩ ≤ e.symm ⟨p₂, hp₂, hdisj₂⟩ from hle)
    have h3 : (3 : ℤ) ∈ p₂ := hp₃₂ (Ideal.subset_span rfl)
    rw [Ideal.mem_span_singleton] at h3; omega
  have hq₂_max : q₂.IsMaximal := ⟨hq₂_prime.ne_top, fun J hJlt ↦ by
    by_contra hJne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJne
    rcases hle_two_or_three M hM.isPrime with hM₂ | hM₃
    · exact hJlt.not_ge (hJM.trans hM₂)
    · exact hnot_q₂₃ (hJlt.le.trans (hJM.trans hM₃))⟩
  have hq₃_max : q₃.IsMaximal := ⟨hq₃_prime.ne_top, fun J hJlt ↦ by
    by_contra hJne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJne
    rcases hle_two_or_three M hM.isPrime with hM₂ | hM₃
    · exact hnot_q₃₂ (hJlt.le.trans (hJM.trans hM₂))
    · exact hJlt.not_ge (hJM.trans hM₃)⟩
  refine ⟨R, inferInstance, hDom, ?_⟩
  let s₂ : IdealSpace (maximalIdeals R) := ⟨q₂, hq₂_max⟩
  let s₃ : IdealSpace (maximalIdeals R) := ⟨q₃, hq₃_max⟩
  have _ : T1Space (IdealSpace (maximalIdeals R)) := t1Space_of_subset_maximalIdeals Set.Subset.rfl
  refine not_connectedSpace_of_stronglyDisconnects (𝒮 := {A : Set _ | IsClosed A})
    (fun _ h ↦ h) (stronglyDisconnects_iff.mpr ⟨{s₂}, isClosed_singleton, {s₃}, isClosed_singleton,
      Set.singleton_nonempty s₂, Set.singleton_nonempty s₃, ?_, ?_⟩)
  · ext s
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases hle_two_or_three s.asIdeal s.mem.isPrime with h₂ | h₃
    · exact Or.inl (IdealSpace.ext (s.mem.eq_of_le hq₂_max.ne_top h₂))
    · exact Or.inr (IdealSpace.ext (s.mem.eq_of_le hq₃_max.ne_top h₃))
  · ext s
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩
    exact hnot_q₂₃ (congrArg asIdeal h).le

end DomainMaximalCounterexample

/-! ### Converse Counterexamples to Connectedness from `⊥ ∈ X` -/

section ConverseCounterexamples

/-- Trivial counterexample showing that `ConnectedSpace (IdealSpace X)` does not imply `⊥ ∈ X`:
`ZMod 4` is a local ring that is not a field, so `IdealSpace (maximalIdeals (ZMod 4))` is a
singleton (hence connected) while `(⊥ : Ideal (ZMod 4)) ∉ maximalIdeals (ZMod 4)`. -/
theorem connectedSpace_maximalIdeals_zmod4_and_bot_notMem :
    ConnectedSpace (IdealSpace (maximalIdeals (ZMod 4))) ∧
      (⊥ : Ideal (ZMod 4)) ∉ maximalIdeals (ZMod 4) := by
  have hloc : IsLocalRing (ZMod 4) := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4]
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    infer_instance
  refine ⟨connectedSpace_maximalIdeals_of_isLocalRing, fun hmax ↦ ?_⟩
  let I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have hIne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 4) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp h1
    revert r
    decide
  have hEq : (⊥ : Ideal (ZMod 4)) = I := hmax.eq_of_le hIne_top bot_le
  have h2mem : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) := hEq ▸ Ideal.subset_span rfl
  rw [Ideal.mem_bot] at h2mem
  revert h2mem
  decide

/-- For any compact Hausdorff topological space `Y`, the map sending `y : Y` to the maximal ideal
of continuous real-valued functions vanishing at `y` is a homeomorphism
`Y ≃ₜ IdealSpace (maximalIdeals C(Y, ℝ))`. -/
noncomputable def homeomorphMaximalSpectrumContinuousMap (Y : Type*) [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] :
    Y ≃ₜ IdealSpace (maximalIdeals C(Y, ℝ)) := by
  let f : Y → IdealSpace (maximalIdeals C(Y, ℝ)) :=
    fun y ↦ ⟨ContinuousMap.idealOfSet ℝ ({y}ᶜ : Set Y),
      ContinuousMap.idealOf_compl_singleton_isMaximal ℝ y⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨g, hx, hy, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
      (Set.disjoint_singleton.mpr hne)
    have hgx : g ∈ (f x).asIdeal := by
      rw [ContinuousMap.mem_idealOfSet_compl_singleton]
      exact hx rfl
    have hgy : g ∈ (f y).asIdeal := hxy ▸ hgx
    rw [ContinuousMap.mem_idealOfSet_compl_singleton] at hgy
    have h1 : g y = 1 := hy rfl
    exact zero_ne_one (hgy.symm.trans h1)
  have hf_surj : Function.Surjective f := by
    rintro ⟨I, hI⟩
    have hset_ne_univ : ContinuousMap.setOfIdeal I ≠ Set.univ := by
      intro huniv
      have hex : ∀ y : Y, ∃ g ∈ I, g y ≠ 0 := fun y ↦
        ContinuousMap.mem_setOfIdeal.mp (huniv ▸ Set.mem_univ y)
      choose g hgI hgy using hex
      have hopen : ∀ y : Y, IsOpen {z : Y | g y z ≠ 0} :=
        fun y ↦ isOpen_ne_fun (g y).continuous continuous_const
      have hcov : (Set.univ : Set Y) ⊆ ⋃ y : Y, {z : Y | g y z ≠ 0} := fun z _ ↦
        Set.mem_iUnion.mpr ⟨z, hgy z⟩
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
      let G : C(Y, ℝ) := ∑ y ∈ s, g y * g y
      have hGI : G ∈ I := I.sum_mem fun y _ ↦ I.mul_mem_left (g y) (hgI y)
      have hGpos : ∀ z : Y, 0 < G z := by
        intro z
        obtain ⟨y₀, hy₀s, hy₀z⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
        have hval : G z = ∑ y ∈ s, g y z * g y z := by simp [G]
        rw [hval]
        exact Finset.sum_pos' (fun y _ ↦ mul_self_nonneg (g y z))
          ⟨y₀, hy₀s, mul_self_pos.mpr hy₀z⟩
      let Ginv : C(Y, ℝ) := ⟨fun z ↦ (G z)⁻¹,
        continuous_iff_continuousAt.mpr fun z ↦
          (G.continuous.continuousAt).inv₀ (hGpos z).ne'⟩
      have h1 : Ginv * G = 1 := by
        ext z
        exact inv_mul_cancel₀ (hGpos z).ne'
      have htop : I = ⊤ := I.eq_top_iff_one.mpr (h1 ▸ I.mul_mem_left Ginv hGI)
      exact hI.ne_top htop
    obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hset_ne_univ
    have hIy : I ≤ (f y).asIdeal := by
      intro g hg
      rw [ContinuousMap.mem_idealOfSet_compl_singleton]
      exact ContinuousMap.notMem_setOfIdeal.mp hy hg
    exact ⟨y, IdealSpace.ext (hI.eq_of_le (f y).mem.ne_top hIy).symm⟩
  have hf_cont : Continuous f := by
    rw [continuous_iff_isClosed_preimage_hull]
    intro a
    have hpre : f ⁻¹' hull (maximalIdeals C(Y, ℝ)) a = ⋂ g ∈ a, {y : Y | g y = 0} := by
      ext y
      simp only [Set.mem_preimage, mem_hull, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hle g hg
        exact (ContinuousMap.mem_idealOfSet_compl_singleton y g).mp (hle hg)
      · intro h g hg
        exact (ContinuousMap.mem_idealOfSet_compl_singleton y g).mpr (h g hg)
    rw [hpre]
    exact isClosed_biInter fun g _ ↦ isClosed_eq g.continuous continuous_const
  have hf_closed : IsClosedMap f := by
    intro C hC
    let a : Ideal C(Y, ℝ) := ContinuousMap.idealOfSet ℝ Cᶜ
    have himg : f '' C = hull (maximalIdeals C(Y, ℝ)) a := by
      ext s
      obtain ⟨y, rfl⟩ := hf_surj s
      simp only [Set.mem_image, mem_hull]
      constructor
      · rintro ⟨x, hxC, hxy⟩
        have hEq : x = y := hf_inj hxy
        subst hEq
        intro g hg
        rw [ContinuousMap.mem_idealOfSet_compl_singleton]
        exact (ContinuousMap.mem_idealOfSet.mp hg) (Set.notMem_compl_iff.mpr hxC)
      · intro hle
        refine ⟨y, ?_, rfl⟩
        by_contra hyC
        obtain ⟨g, hC0, hy1, -⟩ := exists_continuous_zero_one_of_isClosed hC
          (isClosed_singleton (x := y)) (Set.disjoint_singleton_right.mpr hyC)
        have hga : g ∈ a := ContinuousMap.mem_idealOfSet.mpr fun z hz ↦
          hC0 (Set.notMem_compl_iff.mp hz)
        have hgy : g y = 0 := (ContinuousMap.mem_idealOfSet_compl_singleton y g).mp (hle hga)
        exact zero_ne_one (hgy.symm.trans (hy1 rfl))
    rw [himg]
    exact isClosed_hull (maximalIdeals C(Y, ℝ)) a
  have hf_emb : Topology.IsClosedEmbedding f :=
    Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨hf_cont, hf_inj, hf_closed⟩
  exact (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).toHomeomorphOfIsInducing hf_emb.isInducing

@[simp, grind =] theorem homeomorphMaximalSpectrumContinuousMap_apply_asIdeal
    (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y : Y) :
    (homeomorphMaximalSpectrumContinuousMap Y y).asIdeal =
      ContinuousMap.idealOfSet ℝ ({y}ᶜ : Set Y) := by rfl

/-- Evaluating the inverse of `homeomorphMaximalSpectrumContinuousMap Y` at a maximal ideal `s`
characterizes the point `y : Y` whose vanishing ideal equals `s.asIdeal`. -/
theorem homeomorphMaximalSpectrumContinuousMap_symm_apply_eq_iff
    (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (s : IdealSpace (maximalIdeals C(Y, ℝ))) (y : Y) :
    (homeomorphMaximalSpectrumContinuousMap Y).symm s = y ↔
      s.asIdeal = ContinuousMap.idealOfSet ℝ ({y}ᶜ : Set Y) := by
  rw [Homeomorph.symm_apply_eq, IdealSpace.ext_iff,
    homeomorphMaximalSpectrumContinuousMap_apply_asIdeal]

/-- Non-trivial counterexample showing that `ConnectedSpace (IdealSpace X)` does not imply `⊥ ∈ X`:
for the compact unit interval `Y = Set.Icc (0 : ℝ) 1`, `IdealSpace (maximalIdeals C(Y, ℝ))` is
homeomorphic to `Y` and hence connected, yet `(⊥ : Ideal C(Y, ℝ)) ∉ maximalIdeals C(Y, ℝ)`. -/
theorem connectedSpace_maximalIdeals_continuousMap_unitInterval_bot_notMem :
    ConnectedSpace (IdealSpace (maximalIdeals C(Set.Icc (0 : ℝ) 1, ℝ))) ∧
      (⊥ : Ideal C(Set.Icc (0 : ℝ) 1, ℝ)) ∉ maximalIdeals C(Set.Icc (0 : ℝ) 1, ℝ) := by
  let Y := Set.Icc (0 : ℝ) 1
  have h0Y : (0 : ℝ) ∈ Y := ⟨le_rfl, zero_le_one⟩
  have h1Y : (1 : ℝ) ∈ Y := ⟨zero_le_one, le_rfl⟩
  have hconnY : ConnectedSpace Y :=
    Subtype.connectedSpace ⟨⟨(0 : ℝ), h0Y⟩, isPreconnected_Icc⟩
  have hconn : ConnectedSpace (IdealSpace (maximalIdeals C(Y, ℝ))) :=
    (homeomorphMaximalSpectrumContinuousMap Y).connectedSpace_iff.mp hconnY
  refine ⟨hconn, fun hmax ↦ ?_⟩
  let y₀ : Y := ⟨0, h0Y⟩
  let y₁ : Y := ⟨1, h1Y⟩
  have hM : (ContinuousMap.idealOfSet ℝ ({y₀}ᶜ : Set Y)).IsMaximal :=
    ContinuousMap.idealOf_compl_singleton_isMaximal ℝ y₀
  have hEq : (⊥ : Ideal C(Y, ℝ)) = ContinuousMap.idealOfSet ℝ ({y₀}ᶜ : Set Y) :=
    hmax.eq_of_le hM.ne_top bot_le
  let g : C(Y, ℝ) := ⟨fun y ↦ (y : ℝ), continuous_subtype_val⟩
  have hg_mem : g ∈ ContinuousMap.idealOfSet ℝ ({y₀}ᶜ : Set Y) := by
    rw [ContinuousMap.mem_idealOfSet_compl_singleton]; rfl
  have hg_bot : g ∈ (⊥ : Ideal C(Y, ℝ)) := hEq ▸ hg_mem
  rw [Ideal.mem_bot] at hg_bot
  exact one_ne_zero (congrArg (fun f : C(Y, ℝ) ↦ f y₁) hg_bot)

end ConverseCounterexamples

end IdealSpace

end Papers.arxiv_2203_09586
