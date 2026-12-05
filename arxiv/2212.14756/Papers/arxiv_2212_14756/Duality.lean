module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Almiñana, G. Pelaitay, W. Zuluaga, "On
   Heyting algebras with negative tense operators", arXiv:2212.14756,
   https://arxiv.org/abs/2212.14756. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14756.TenseSpaces

/-!
# Topological Duality for Negative Tense Heyting Algebras

This module formalizes Section 4.2 of *On Heyting algebras with negative tense operators*
(`arXiv:2212.14756v1`) on top of `Papers.arxiv-2212.14756.TenseSpaces`, using standard Lean
axioms.

## Main declarations

- `specRel`, `specRel_def`, `specRel_iff`: the canonical accessibility relation $R_A$ on the
  prime filter spectrum `HeytingSpectrum A` of a tense H-algebra `A`.
- `specRel_eq_convex`, `preimage_tenseF_subset_compl_iff_tenseP`,
  `compl_subset_preimage_tenseG_iff_tenseH`, `specRel_iff_past`, `isClosed_specRel`,
  `isClosed_invSpecRel`: order-convexity of forward fibers, equivalence between the future
  $(f, g)$ and past $(p, h)$ characterizations of $R_A$, and closedness of forward and backward
  point fibers in the Priestley topology.
- `specRel_comp_le_iff`, `ge_comp_specRel_iff`, `le_comp_specRel_iff`, `specRel_comp_ge_iff`,
  `specRel_comp_ge_iff_f`, `ge_comp_specRel_iff_g`: relational-composition characterizations of
  the half-conditions $A \setminus T \subseteq g^{-1}(S)$, $A \setminus S \subseteq h^{-1}(T)$,
  $f^{-1}(S) \subseteq A \setminus T$, and $p^{-1}(T) \subseteq A \setminus S$.
- `tenseG_notMem_iff_forall_specRel`, `tenseH_notMem_iff_forall_specRel`,
  `tenseF_mem_iff_forall_specRel`, `tenseP_mem_iff_forall_specRel`, `relG_specRel_basicOpen`,
  `relH_specRel_basicOpen`, `relF_specRel_basicOpen`, `relP_specRel_basicOpen`: Kripke-style
  spectral representation of the four negative tense operators.
- `instIsTenseHSpaceSpecRel`, `spectrumClopenTenseEquiv`: the tense H-space structure on
  `HeytingSpectrum A` and the tense H-algebra isomorphism
  `A ≃ ClopenUpperSet (HeytingSpectrum A)`.
- `trivialTenseHeytingAlgebra`, `exists_map_not_tenseHHom_comap`, `spectrumComapTenseHHom`,
  `tenseAlgToSpace`: counterexample on `Bool` showing that a plain `HeytingHom` need not induce a
  `TenseHHom`, contravariant functoriality on tense H-homomorphisms, and the contravariant
  spectrum functor `tenseAlgToSpace : TenseHeytingCat.{u}ᵒᵖ ⥤ TenseHCat.{u}` ($\Phi$).
- `tenseHIsoOfBijective`, `isIso_tenseHCat_iff`, `clopenEvalSpectrum`,
  `evalSpectrum_specRel_of_rel`, `evalSpectrum_specRel_iff_rel`, `evalTenseHIso`,
  `evalTenseHCatIso`, `tenseHeytingDuality`, `tenseHeytingCatOpEquiv`: characterization of
  isomorphisms in `TenseHCat`, relational preservation and reflection of point evaluation
  $\varepsilon_X$, spatial representation $X \cong \Phi(\Psi(X))$, and the categorical duality
  equivalence `TenseHeytingCat.{u}ᵒᵖ ≌ TenseHCat.{u}` between tense H-algebras and tense
  H-spaces.

## Source correspondence

- `25_10_19.tex`, Section 4.2 (`25_10_19.tex:718-904`):
  - Definition `\label{relac}` (`25_10_19.tex:718-723`): `specRel`, `specRel_def`, `specRel_iff`
  - Remark `\label{remark1}` (`25_10_19.tex:726-727`): `specRel_eq_convex`
  - Lemma `\label{inversa}` (`25_10_19.tex:731-739`): `preimage_tenseF_subset_compl_iff_tenseP`,
    `compl_subset_preimage_tenseG_iff_tenseH`, `specRel_iff_past`
  - Lemma `\label{lemma11}` (`25_10_19.tex:748-757`): `isClosed_specRel`, `isClosed_invSpecRel`
  - Lemma `\label{lO}` (`25_10_19.tex:762-770`): `specRel_comp_le_iff`, `ge_comp_specRel_iff`,
    `le_comp_specRel_iff`, `specRel_comp_ge_iff`, `specRel_comp_ge_iff_f`,
    `ge_comp_specRel_iff_g`
  - Lemma `\label{2.10}` (`25_10_19.tex:775-795`): `tenseG_notMem_iff_forall_specRel`,
    `tenseH_notMem_iff_forall_specRel`, `tenseF_mem_iff_forall_specRel`,
    `tenseP_mem_iff_forall_specRel`
  - Equations `\label{gh}` and `\label{fp}` (`25_10_19.tex:807-812`): `relG_specRel_basicOpen`,
    `relH_specRel_basicOpen`, `relF_specRel_basicOpen`, `relP_specRel_basicOpen`
  - Lemma `\label{l13}` (`25_10_19.tex:801-829`): `instIsTenseHSpaceSpecRel`,
    `spectrumClopenTenseEquiv`
  - Lemma `\label{l14}` and functor $\Phi$ (`25_10_19.tex:834-850`):
    `exists_map_not_tenseHHom_comap`, `spectrumComapTenseHHom`, `tenseAlgToSpace`
  - Isomorphism characterization (`25_10_19.tex:855-866`): `tenseHIsoOfBijective`,
    `isIso_tenseHCat_iff`
  - Lemma (S4) (`25_10_19.tex:871-884`): `evalSpectrum_specRel_of_rel`,
    `evalSpectrum_specRel_iff_rel`
  - Proposition `\label{propo3}` (`25_10_19.tex:891-897`): `evalTenseHIso`, `evalTenseHCatIso`
  - Main Duality Theorem (`25_10_19.tex:902-904`): `tenseHeytingDuality`,
    `tenseHeytingCatOpEquiv`
-/

public section

namespace Papers.arxiv_2212_14756

open CategoryTheory TenseHeytingAlgebra
open scoped EsakiaIso

universe u

/-! ### Spectral accessibility relation `specRel` and basic properties -/

section SpecRelBasic

variable {A : Type*} [TenseHeytingAlgebra A]

/-- Canonical binary accessibility relation $R_A$ on the prime filter spectrum
`HeytingSpectrum A` of a tense H-algebra `A`, defined by
$f^{-1}(S) \subseteq A \setminus T \subseteq g^{-1}(S)$. -/
def specRel (S T : HeytingSpectrum A) : Prop :=
  (∀ a : A, tenseF a ∈ S → a ∉ T) ∧ (∀ a : A, a ∉ T → tenseG a ∈ S)

theorem specRel_def :
    specRel (A := A) = fun S T ↦
      (∀ a : A, tenseF a ∈ S → a ∉ T) ∧ (∀ a : A, a ∉ T → tenseG a ∈ S) := by
  ext S T; rw [specRel]

@[simp, grind =] lemma specRel_iff {S T : HeytingSpectrum A} :
    specRel S T ↔ (∀ a : A, tenseF a ∈ S → a ∉ T) ∧ (∀ a : A, a ∉ T → tenseG a ∈ S) := by
  rw [specRel]

/-- Every forward fiber `{T | specRel S T}` in `HeytingSpectrum A` is order-convex, coinciding
with the intersection of its downward and upward closures. -/
theorem specRel_eq_convex (S : HeytingSpectrum A) :
    {T : HeytingSpectrum A | specRel S T} =
      (lowerClosure {T : HeytingSpectrum A | specRel S T} : Set (HeytingSpectrum A)) ∩
        (upperClosure {T : HeytingSpectrum A | specRel S T} : Set (HeytingSpectrum A)) := by
  ext T
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, mem_lowerClosure,
    mem_upperClosure]
  refine ⟨fun h ↦ ⟨⟨T, h, le_rfl⟩, ⟨T, h, le_rfl⟩⟩,
    fun ⟨⟨T₂, hT₂, hle₂⟩, ⟨T₁, hT₁, hle₁⟩⟩ ↦ specRel_iff.mpr ⟨?_, ?_⟩⟩
  · intro a hfa haT
    exact (specRel_iff.mp hT₂).1 a hfa (hle₂ haT)
  · intro a haT
    exact (specRel_iff.mp hT₁).2 a fun haT₁ ↦ haT (hle₁ haT₁)

/-- For prime filters `S` and `T` of a tense H-algebra, $f^{-1}(S) \subseteq A \setminus T$ holds
if and only if $p^{-1}(T) \subseteq A \setminus S$. -/
theorem preimage_tenseF_subset_compl_iff_tenseP {S T : HeytingSpectrum A} :
    (∀ a : A, tenseF a ∈ S → a ∉ T) ↔ (∀ a : A, tenseP a ∈ T → a ∉ S) := by
  refine ⟨fun h a hpa haS ↦ ?_, fun h a hfa haT ↦ ?_⟩
  · exact h (tenseP a) (S.mem_of_le (le_tenseF_tenseP a) haS) hpa
  · exact h (tenseF a) (T.mem_of_le (le_tenseP_tenseF a) haT) hfa

/-- For prime filters `S` and `T` of a tense H-algebra, $A \setminus T \subseteq g^{-1}(S)$ holds
if and only if $A \setminus S \subseteq h^{-1}(T)$. -/
theorem compl_subset_preimage_tenseG_iff_tenseH {S T : HeytingSpectrum A} :
    (∀ a : A, a ∉ T → tenseG a ∈ S) ↔ (∀ a : A, a ∉ S → tenseH a ∈ T) := by
  refine ⟨fun h a haS ↦ ?_, fun h a haT ↦ ?_⟩
  · by_contra hhaT
    exact haS (S.mem_of_le (tenseG_tenseH_le a) (h (tenseH a) hhaT))
  · by_contra hgaS
    exact haT (T.mem_of_le (tenseH_tenseG_le a) (h (tenseG a) hgaS))

/-- Dual characterization of `specRel` via the past operators `tenseP` and `tenseH`:
`specRel S T` holds iff $p^{-1}(T) \subseteq A \setminus S \subseteq h^{-1}(T)$. -/
theorem specRel_iff_past {S T : HeytingSpectrum A} :
    specRel S T ↔ (∀ a : A, tenseP a ∈ T → a ∉ S) ∧ (∀ a : A, a ∉ S → tenseH a ∈ T) := by
  rw [specRel_iff, preimage_tenseF_subset_compl_iff_tenseP,
    compl_subset_preimage_tenseG_iff_tenseH]

/-- For every `S : HeytingSpectrum A`, the forward fiber `{T | specRel S T}` is closed in the
Priestley topology on `HeytingSpectrum A`. -/
theorem isClosed_specRel (S : HeytingSpectrum A) :
    IsClosed {T : HeytingSpectrum A | specRel S T} := by
  have heq : {T : HeytingSpectrum A | specRel S T} =
      (⋂ (a : A) (_ : tenseF a ∈ S), (HeytingSpectrum.basicOpen a)ᶜ) ∩
        (⋂ (a : A) (_ : tenseG a ∉ S), HeytingSpectrum.basicOpen a) := by
    ext T
    simp only [Set.mem_ofPred_eq, specRel_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, HeytingSpectrum.mem_basicOpen_iff]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun a hga ↦ by by_contra haT; exact hga (h₂ a haT)⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun a haT ↦ by by_contra hga; exact haT (h₂ a hga)⟩⟩
  rw [heq]
  exact (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
      (HeytingSpectrum.isClopen_basicOpen a).compl.isClosed).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
      (HeytingSpectrum.isClopen_basicOpen a).isClosed)

/-- For every `S : HeytingSpectrum A`, the backward fiber `{T | specRel T S}` is closed in the
Priestley topology on `HeytingSpectrum A`. -/
theorem isClosed_invSpecRel (S : HeytingSpectrum A) :
    IsClosed {T : HeytingSpectrum A | specRel T S} := by
  have heq : {T : HeytingSpectrum A | specRel T S} =
      (⋂ (a : A) (_ : tenseP a ∈ S), (HeytingSpectrum.basicOpen a)ᶜ) ∩
        (⋂ (a : A) (_ : tenseH a ∉ S), HeytingSpectrum.basicOpen a) := by
    ext T
    simp only [Set.mem_ofPred_eq, specRel_iff_past, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, HeytingSpectrum.mem_basicOpen_iff]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun a hha ↦ by by_contra haT; exact hha (h₂ a haT)⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun a haT ↦ by by_contra hha; exact haT (h₂ a hha)⟩⟩
  rw [heq]
  exact (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
      (HeytingSpectrum.isClopen_basicOpen a).compl.isClosed).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
      (HeytingSpectrum.isClopen_basicOpen a).isClosed)

end SpecRelBasic

/-! ### Relational composition characterizations -/

section RelationalComposition

variable {A : Type*} [TenseHeytingAlgebra A]

/-- Characterization of $A \setminus T \subseteq g^{-1}(S)$ via relational composition
$(S, T) \in (R_A \circ \subseteq)$. -/
theorem specRel_comp_le_iff {S T : HeytingSpectrum A} :
    (∀ a : A, a ∉ T → tenseG a ∈ S) ↔ ∃ Q : HeytingSpectrum A, specRel S Q ∧ Q ≤ T := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, hSQ, hQT⟩ a haT ↦
    (specRel_iff.mp hSQ).2 a fun haQ ↦ haT (hQT haQ)⟩
  let I : Order.Ideal A :=
    { carrier := {z : A | ∃ u : A, tenseF u ∈ S ∧ ∃ v : A, v ∉ T ∧ z ≤ u ⊔ v}
      lower' := fun _ _ hxy ⟨u, hu, v, hv, hle⟩ ↦ ⟨u, hu, v, hv, hxy.trans hle⟩
      nonempty' := ⟨⊥, ⊥, by simp [S.top_mem], ⊥, T.bot_notMem, bot_le⟩
      directed' := fun _ ⟨u₁, hu₁, v₁, hv₁, hx⟩ _ ⟨u₂, hu₂, v₂, hv₂, hy⟩ ↦
        ⟨_, ⟨u₁ ⊔ u₂, by rw [tenseF_sup, S.inf_mem_iff]; exact ⟨hu₁, hu₂⟩,
          v₁ ⊔ v₂, fun hmem ↦ (T.sup_mem_iff.mp hmem).elim hv₁ hv₂,
          (sup_le_sup hx hy).trans_eq (by ac_rfl)⟩, le_sup_left, le_sup_right⟩ }
  have hdisj : Disjoint (complPreimageTenseGPFilter S.toPFilter : Set A) (I : Set A) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨u, hu, v, hv, hle⟩
    rw [SetLike.mem_coe, mem_complPreimageTenseGPFilter_iff,
      HeytingSpectrum.mem_toPFilter_iff] at hz
    have hg : tenseG v ⊓ tenseF u ≤ tenseG z :=
      (sup_comm v u ▸ tenseG_inf_tenseF_le_tenseG_sup v u).trans (tenseG_anti hle)
    exact hz (S.mem_of_le hg (S.inf_mem_iff.mpr ⟨h v hv, hu⟩))
  obtain ⟨Q₀, hQ₀, hFQ, hQI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨Q₀, hQ₀⟩, specRel_iff.mpr ⟨fun a hfa haQ ↦ ?_, fun a haQ ↦ ?_⟩, fun a haQ ↦ ?_⟩
  · exact Set.disjoint_left.mp hQI haQ ⟨a, hfa, ⊥, T.bot_notMem, by simp⟩
  · by_contra hga
    exact haQ (hFQ ((mem_complPreimageTenseGPFilter_iff (S := S.toPFilter)).mpr hga))
  · by_contra haT
    exact Set.disjoint_left.mp hQI haQ ⟨⊥, by simp [S.top_mem], a, haT, by simp⟩

/-- Characterization of $A \setminus S \subseteq h^{-1}(T)$ via relational composition
$(S, T) \in (\supseteq \circ R_A)$. -/
theorem ge_comp_specRel_iff {S T : HeytingSpectrum A} :
    (∀ a : A, a ∉ S → tenseH a ∈ T) ↔ ∃ Q : HeytingSpectrum A, Q ≤ S ∧ specRel Q T := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, hQS, hQT⟩ a haS ↦
    (specRel_iff_past.mp hQT).2 a fun haQ ↦ haS (hQS haQ)⟩
  let I : Order.Ideal A :=
    { carrier := {z : A | ∃ u : A, tenseP u ∈ T ∧ ∃ v : A, v ∉ S ∧ z ≤ u ⊔ v}
      lower' := fun _ _ hxy ⟨u, hu, v, hv, hle⟩ ↦ ⟨u, hu, v, hv, hxy.trans hle⟩
      nonempty' := ⟨⊥, ⊥, by simp [T.top_mem], ⊥, S.bot_notMem, bot_le⟩
      directed' := fun _ ⟨u₁, hu₁, v₁, hv₁, hx⟩ _ ⟨u₂, hu₂, v₂, hv₂, hy⟩ ↦
        ⟨_, ⟨u₁ ⊔ u₂, by rw [tenseP_sup, T.inf_mem_iff]; exact ⟨hu₁, hu₂⟩,
          v₁ ⊔ v₂, fun hmem ↦ (S.sup_mem_iff.mp hmem).elim hv₁ hv₂,
          (sup_le_sup hx hy).trans_eq (by ac_rfl)⟩, le_sup_left, le_sup_right⟩ }
  have hdisj : Disjoint (complPreimageTenseHPFilter T.toPFilter : Set A) (I : Set A) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨u, hu, v, hv, hle⟩
    rw [SetLike.mem_coe, mem_complPreimageTenseHPFilter_iff,
      HeytingSpectrum.mem_toPFilter_iff] at hz
    have hh : tenseH v ⊓ tenseP u ≤ tenseH z :=
      (sup_comm v u ▸ tenseH_inf_tenseP_le_tenseH_sup v u).trans (tenseH_anti hle)
    exact hz (T.mem_of_le hh (T.inf_mem_iff.mpr ⟨h v hv, hu⟩))
  obtain ⟨Q₀, hQ₀, hFQ, hQI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨Q₀, hQ₀⟩, fun a haQ ↦ ?_, specRel_iff_past.mpr ⟨fun a hpa haQ ↦ ?_, fun a haQ ↦ ?_⟩⟩
  · by_contra haS
    exact Set.disjoint_left.mp hQI haQ ⟨⊥, by simp [T.top_mem], a, haS, by simp⟩
  · exact Set.disjoint_left.mp hQI haQ ⟨a, hpa, ⊥, S.bot_notMem, by simp⟩
  · by_contra hha
    exact haQ (hFQ ((mem_complPreimageTenseHPFilter_iff (S := T.toPFilter)).mpr hha))

/-- Characterization of $f^{-1}(S) \subseteq A \setminus T$ via relational composition
$(S, T) \in (\subseteq \circ R_A)$. -/
theorem le_comp_specRel_iff {S T : HeytingSpectrum A} :
    (∀ a : A, tenseF a ∈ S → a ∉ T) ↔ ∃ Q : HeytingSpectrum A, S ≤ Q ∧ specRel Q T := by
  rw [preimage_tenseF_subset_compl_iff_tenseP]
  refine ⟨fun h ↦ ?_, fun ⟨Q, hSQ, hQT⟩ a hpa haS ↦
    (specRel_iff_past.mp hQT).1 a hpa (hSQ haS)⟩
  let F : Order.PFilter A := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {z : A | ∃ s ∈ S, ∃ b : A, tenseH b ∉ T ∧ s ⊓ b ≤ z})
      ⟨⊤, ⊤, S.top_mem, ⊤, by simp [T.bot_notMem], le_top⟩
      (fun _ ⟨s₁, hs₁, b₁, hb₁, hx⟩ _ ⟨s₂, hs₂, b₂, hb₂, hy⟩ ↦
        ⟨_, ⟨s₁ ⊓ s₂, S.inf_mem_iff.mpr ⟨hs₁, hs₂⟩, b₁ ⊓ b₂,
          fun hmem ↦ by rw [tenseH_inf, T.sup_mem_iff] at hmem; exact hmem.elim hb₁ hb₂,
          ((by ac_rfl : (s₁ ⊓ s₂) ⊓ (b₁ ⊓ b₂) = (s₁ ⊓ b₁) ⊓ (s₂ ⊓ b₂))).trans_le
            (inf_le_inf hx hy)⟩, inf_le_left, inf_le_right⟩)
      (fun hxy ⟨s, hs, b, hb, hle⟩ ↦ ⟨s, hs, b, hb, hle.trans hxy⟩)
  have hdisj : Disjoint (F : Set A) (preimageTensePIdeal T.toPFilter : Set A) := by
    rw [Set.disjoint_left]
    rintro z ⟨s, hs, b, hb, hle⟩ hz
    rw [SetLike.mem_coe, mem_preimageTensePIdeal_iff, HeytingSpectrum.mem_toPFilter_iff] at hz
    have hp : tenseP z ≤ tenseP s ⊔ tenseH b :=
      (tenseP_anti hle).trans (tenseP_inf_le_tenseP_sup_tenseH s b)
    rcases T.sup_mem_iff.mp (T.mem_of_le hp hz) with hps | hhb
    · exact h s hps hs
    · exact hb hhb
  obtain ⟨Q₀, hQ₀, hFQ, hQI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨Q₀, hQ₀⟩, fun s hs ↦ hFQ ⟨s, hs, ⊤, by simp [T.bot_notMem], by simp⟩,
    specRel_iff_past.mpr ⟨fun a hpa haQ ↦ ?_, fun a haQ ↦ ?_⟩⟩
  · exact Set.disjoint_left.mp hQI haQ ((mem_preimageTensePIdeal_iff (S := T.toPFilter)).mpr hpa)
  · by_contra hha
    exact haQ (hFQ ⟨⊤, S.top_mem, a, hha, by simp⟩)

/-- Characterization of $p^{-1}(T) \subseteq A \setminus S$ via relational composition
$(S, T) \in (R_A \circ \supseteq)$. -/
theorem specRel_comp_ge_iff {S T : HeytingSpectrum A} :
    (∀ a : A, tenseP a ∈ T → a ∉ S) ↔ ∃ Q : HeytingSpectrum A, specRel S Q ∧ T ≤ Q := by
  rw [← preimage_tenseF_subset_compl_iff_tenseP]
  refine ⟨fun h ↦ ?_, fun ⟨Q, hSQ, hTQ⟩ a hfa haT ↦
    (specRel_iff.mp hSQ).1 a hfa (hTQ haT)⟩
  let F : Order.PFilter A := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {z : A | ∃ t ∈ T, ∃ b : A, tenseG b ∉ S ∧ t ⊓ b ≤ z})
      ⟨⊤, ⊤, T.top_mem, ⊤, by simp [S.bot_notMem], le_top⟩
      (fun _ ⟨t₁, ht₁, b₁, hb₁, hx⟩ _ ⟨t₂, ht₂, b₂, hb₂, hy⟩ ↦
        ⟨_, ⟨t₁ ⊓ t₂, T.inf_mem_iff.mpr ⟨ht₁, ht₂⟩, b₁ ⊓ b₂,
          fun hmem ↦ by rw [tenseG_inf, S.sup_mem_iff] at hmem; exact hmem.elim hb₁ hb₂,
          ((by ac_rfl : (t₁ ⊓ t₂) ⊓ (b₁ ⊓ b₂) = (t₁ ⊓ b₁) ⊓ (t₂ ⊓ b₂))).trans_le
            (inf_le_inf hx hy)⟩, inf_le_left, inf_le_right⟩)
      (fun hxy ⟨t, ht, b, hb, hle⟩ ↦ ⟨t, ht, b, hb, hle.trans hxy⟩)
  have hdisj : Disjoint (F : Set A) (preimageTenseFIdeal S.toPFilter : Set A) := by
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, b, hb, hle⟩ hz
    rw [SetLike.mem_coe, mem_preimageTenseFIdeal_iff, HeytingSpectrum.mem_toPFilter_iff] at hz
    have hf : tenseF z ≤ tenseF t ⊔ tenseG b :=
      (tenseF_anti hle).trans (tenseF_inf_le_tenseF_sup_tenseG t b)
    rcases S.sup_mem_iff.mp (S.mem_of_le hf hz) with hft | hgb
    · exact h t hft ht
    · exact hb hgb
  obtain ⟨Q₀, hQ₀, hFQ, hQI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨Q₀, hQ₀⟩, specRel_iff.mpr ⟨fun a hfa haQ ↦ ?_, fun a haQ ↦ ?_⟩,
    fun t ht ↦ hFQ ⟨t, ht, ⊤, by simp [S.bot_notMem], by simp⟩⟩
  · exact Set.disjoint_left.mp hQI haQ ((mem_preimageTenseFIdeal_iff (S := S.toPFilter)).mpr hfa)
  · by_contra hga
    exact haQ (hFQ ⟨⊤, T.top_mem, a, hga, by simp⟩)

/-- Direct $(R_A \circ \supseteq)$ characterization of $f^{-1}(S) \subseteq A \setminus T$. -/
theorem specRel_comp_ge_iff_f {S T : HeytingSpectrum A} :
    (∀ a : A, tenseF a ∈ S → a ∉ T) ↔ ∃ Q : HeytingSpectrum A, specRel S Q ∧ T ≤ Q :=
  preimage_tenseF_subset_compl_iff_tenseP.trans specRel_comp_ge_iff

/-- Direct $(\supseteq \circ R_A)$ characterization of $A \setminus T \subseteq g^{-1}(S)$. -/
theorem ge_comp_specRel_iff_g {S T : HeytingSpectrum A} :
    (∀ a : A, a ∉ T → tenseG a ∈ S) ↔ ∃ Q : HeytingSpectrum A, Q ≤ S ∧ specRel Q T :=
  compl_subset_preimage_tenseG_iff_tenseH.trans ge_comp_specRel_iff

end RelationalComposition

/-! ### Spectral representation of negative tense operators and `IsTenseHSpace` -/

section SpectralRepresentation

variable {A : Type*} [TenseHeytingAlgebra A]

/-- Spectral representation of `tenseG`: `tenseG a ∉ S` iff `a ∈ T` for every `T` with
`specRel S T`. -/
theorem tenseG_notMem_iff_forall_specRel {S : HeytingSpectrum A} {a : A} :
    tenseG a ∉ S ↔ ∀ T : HeytingSpectrum A, specRel S T → a ∈ T := by
  refine ⟨fun hga T hST ↦ by by_contra haT; exact hga ((specRel_iff.mp hST).2 a haT),
    fun hall hga ↦ ?_⟩
  have hdisj : Disjoint (complPreimageTenseGPFilter S.toPFilter : Set A)
      (Order.Ideal.principal a : Set A) := by
    rw [Set.disjoint_left]
    intro x hx hxa
    rw [SetLike.mem_coe, mem_complPreimageTenseGPFilter_iff,
      HeytingSpectrum.mem_toPFilter_iff] at hx
    exact hx (S.mem_of_le (tenseG_anti (Order.Ideal.mem_principal.mp hxa)) hga)
  obtain ⟨T₀, hT₀, hFT, hTI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  let T : HeytingSpectrum A := ⟨T₀, hT₀⟩
  have haT : a ∉ T := Set.disjoint_right.mp hTI Order.Ideal.mem_principal_self
  have hsub : ∀ b : A, b ∉ T → tenseG b ∈ S := fun b hbT ↦ by
    by_contra hgb
    exact hbT (hFT ((mem_complPreimageTenseGPFilter_iff (S := S.toPFilter)).mpr hgb))
  obtain ⟨Q, hSQ, hQT⟩ := specRel_comp_le_iff.mp hsub
  exact haT (hQT (hall Q hSQ))

/-- Spectral representation of `tenseH`: `tenseH a ∉ S` iff `a ∈ T` for every `T` with
`specRel T S`. -/
theorem tenseH_notMem_iff_forall_specRel {S : HeytingSpectrum A} {a : A} :
    tenseH a ∉ S ↔ ∀ T : HeytingSpectrum A, specRel T S → a ∈ T := by
  refine ⟨fun hha T hTS ↦ by by_contra haT; exact hha ((specRel_iff_past.mp hTS).2 a haT),
    fun hall hha ↦ ?_⟩
  have hdisj : Disjoint (complPreimageTenseHPFilter S.toPFilter : Set A)
      (Order.Ideal.principal a : Set A) := by
    rw [Set.disjoint_left]
    intro x hx hxa
    rw [SetLike.mem_coe, mem_complPreimageTenseHPFilter_iff,
      HeytingSpectrum.mem_toPFilter_iff] at hx
    exact hx (S.mem_of_le (tenseH_anti (Order.Ideal.mem_principal.mp hxa)) hha)
  obtain ⟨T₀, hT₀, hFT, hTI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  let T : HeytingSpectrum A := ⟨T₀, hT₀⟩
  have haT : a ∉ T := Set.disjoint_right.mp hTI Order.Ideal.mem_principal_self
  have hsub : ∀ b : A, b ∉ T → tenseH b ∈ S := fun b hbT ↦ by
    by_contra hhb
    exact hbT (hFT ((mem_complPreimageTenseHPFilter_iff (S := S.toPFilter)).mpr hhb))
  obtain ⟨Q, hQT, hQS⟩ := ge_comp_specRel_iff.mp hsub
  exact haT (hQT (hall Q hQS))

/-- Spectral representation of `tenseF`: `tenseF a ∈ S` iff `a ∉ T` for every `T` with
`specRel S T`. -/
theorem tenseF_mem_iff_forall_specRel {S : HeytingSpectrum A} {a : A} :
    tenseF a ∈ S ↔ ∀ T : HeytingSpectrum A, specRel S T → a ∉ T := by
  refine ⟨fun hfa T hST ↦ (specRel_iff.mp hST).1 a hfa, fun hall ↦ ?_⟩
  by_contra hfa
  have hdisj : Disjoint (Order.PFilter.principal a : Set A)
      (preimageTenseFIdeal S.toPFilter : Set A) := by
    rw [Set.disjoint_left]
    intro x hax hx
    rw [SetLike.mem_coe, mem_preimageTenseFIdeal_iff, HeytingSpectrum.mem_toPFilter_iff] at hx
    exact hfa (S.mem_of_le (tenseF_anti (Order.PFilter.mem_principal.mp hax)) hx)
  obtain ⟨Q₀, hQ₀, haQ₀, hQI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  let Q : HeytingSpectrum A := ⟨Q₀, hQ₀⟩
  have haQ : a ∈ Q := Order.PFilter.principal_le_iff.mp haQ₀
  have hsub : ∀ b : A, tenseF b ∈ S → b ∉ Q := fun b hfb hbQ ↦
    Set.disjoint_left.mp hQI hbQ ((mem_preimageTenseFIdeal_iff (S := S.toPFilter)).mpr hfb)
  obtain ⟨T, hST, hQT⟩ := specRel_comp_ge_iff_f.mp hsub
  exact hall T hST (hQT haQ)

/-- Spectral representation of `tenseP`: `tenseP a ∈ S` iff `a ∉ T` for every `T` with
`specRel T S`. -/
theorem tenseP_mem_iff_forall_specRel {S : HeytingSpectrum A} {a : A} :
    tenseP a ∈ S ↔ ∀ T : HeytingSpectrum A, specRel T S → a ∉ T := by
  refine ⟨fun hpa T hTS ↦ (specRel_iff_past.mp hTS).1 a hpa, fun hall ↦ ?_⟩
  by_contra hpa
  have hdisj : Disjoint (Order.PFilter.principal a : Set A)
      (preimageTensePIdeal S.toPFilter : Set A) := by
    rw [Set.disjoint_left]
    intro x hax hx
    rw [SetLike.mem_coe, mem_preimageTensePIdeal_iff, HeytingSpectrum.mem_toPFilter_iff] at hx
    exact hpa (S.mem_of_le (tenseP_anti (Order.PFilter.mem_principal.mp hax)) hx)
  obtain ⟨Q₀, hQ₀, haQ₀, hQI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  let Q : HeytingSpectrum A := ⟨Q₀, hQ₀⟩
  have haQ : a ∈ Q := Order.PFilter.principal_le_iff.mp haQ₀
  have hsub : ∀ b : A, tenseP b ∈ S → b ∉ Q := fun b hpb hbQ ↦
    Set.disjoint_left.mp hQI hbQ ((mem_preimageTensePIdeal_iff (S := S.toPFilter)).mpr hpb)
  obtain ⟨T, hQT, hTS⟩ := (preimage_tenseF_subset_compl_iff_tenseP.symm.trans
    le_comp_specRel_iff).mp hsub
  exact hall T hTS (hQT haQ)

/-- Relational operator `relG specRel` on `basicOpen a` equals `basicOpen (tenseG a)`. -/
@[simp, grind =] theorem relG_specRel_basicOpen (a : A) :
    relG (specRel (A := A)) (HeytingSpectrum.basicOpen a) =
      HeytingSpectrum.basicOpen (tenseG a) := by
  ext S
  simp only [mem_relG_iff, HeytingSpectrum.mem_basicOpen_iff]
  rw [← Classical.not_not (a := tenseG a ∈ S), tenseG_notMem_iff_forall_specRel]
  push Not
  rfl

/-- Relational operator `relH specRel` on `basicOpen a` equals `basicOpen (tenseH a)`. -/
@[simp, grind =] theorem relH_specRel_basicOpen (a : A) :
    relH (specRel (A := A)) (HeytingSpectrum.basicOpen a) =
      HeytingSpectrum.basicOpen (tenseH a) := by
  ext S
  simp only [mem_relH_iff, HeytingSpectrum.mem_basicOpen_iff]
  rw [← Classical.not_not (a := tenseH a ∈ S), tenseH_notMem_iff_forall_specRel]
  push Not
  rfl

/-- Relational operator `relF specRel` on `basicOpen a` equals `basicOpen (tenseF a)`. -/
@[simp, grind =] theorem relF_specRel_basicOpen (a : A) :
    relF (specRel (A := A)) (HeytingSpectrum.basicOpen a) =
      HeytingSpectrum.basicOpen (tenseF a) := by
  ext S
  simp only [mem_relF_iff, HeytingSpectrum.mem_basicOpen_iff, tenseF_mem_iff_forall_specRel]

/-- Relational operator `relP specRel` on `basicOpen a` equals `basicOpen (tenseP a)`. -/
@[simp, grind =] theorem relP_specRel_basicOpen (a : A) :
    relP (specRel (A := A)) (HeytingSpectrum.basicOpen a) =
      HeytingSpectrum.basicOpen (tenseP a) := by
  ext S
  simp only [mem_relP_iff, HeytingSpectrum.mem_basicOpen_iff, tenseP_mem_iff_forall_specRel]

end SpectralRepresentation

/-- The prime filter spectrum `HeytingSpectrum A` equipped with `specRel` is a tense H-space. -/
instance instIsTenseHSpaceSpecRel (A : Type*) [TenseHeytingAlgebra A] :
    IsTenseHSpace (specRel (A := A)) where
  isClosed_rel := isClosed_specRel
  isClosed_invRel := isClosed_invSpecRel
  rel_eq_convex := specRel_eq_convex
  relG_isClopen_upper U := by
    let a := (HeytingSpectrum.clopenUpperSetEquiv A).symm U
    have hU : (U : Set (HeytingSpectrum A)) = HeytingSpectrum.basicOpen a :=
      (HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm U).symm
    rw [hU, relG_specRel_basicOpen]
    exact ⟨HeytingSpectrum.isClopen_basicOpen _, HeytingSpectrum.isUpperSet_basicOpen _⟩
  relH_isClopen_upper U := by
    let a := (HeytingSpectrum.clopenUpperSetEquiv A).symm U
    have hU : (U : Set (HeytingSpectrum A)) = HeytingSpectrum.basicOpen a :=
      (HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm U).symm
    rw [hU, relH_specRel_basicOpen]
    exact ⟨HeytingSpectrum.isClopen_basicOpen _, HeytingSpectrum.isUpperSet_basicOpen _⟩
  relF_isClopen_upper U := by
    let a := (HeytingSpectrum.clopenUpperSetEquiv A).symm U
    have hU : (U : Set (HeytingSpectrum A)) = HeytingSpectrum.basicOpen a :=
      (HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm U).symm
    rw [hU, relF_specRel_basicOpen]
    exact ⟨HeytingSpectrum.isClopen_basicOpen _, HeytingSpectrum.isUpperSet_basicOpen _⟩
  relP_isClopen_upper U := by
    let a := (HeytingSpectrum.clopenUpperSetEquiv A).symm U
    have hU : (U : Set (HeytingSpectrum A)) = HeytingSpectrum.basicOpen a :=
      (HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm U).symm
    rw [hU, relP_specRel_basicOpen]
    exact ⟨HeytingSpectrum.isClopen_basicOpen _, HeytingSpectrum.isUpperSet_basicOpen _⟩

/-- Algebraic representation isomorphism sending a tense H-algebra `A` onto the tense H-algebra
of clopen upper sets of `(HeytingSpectrum A, specRel)`. -/
noncomputable def spectrumClopenTenseEquiv (A : Type*) [TenseHeytingAlgebra A] :
    @TenseHeytingEquiv A (ClopenUpperSet (HeytingSpectrum A)) _
      (clopenUpperTenseHeytingAlgebra (specRel (A := A))) := by
  refine @TenseHeytingEquiv.mk A (ClopenUpperSet (HeytingSpectrum A)) _
    (clopenUpperTenseHeytingAlgebra (specRel (A := A)))
    { toEquiv := (HeytingSpectrum.clopenUpperSetEquiv A).toEquiv
      map_rel_iff' := ?_ }
    ?_ ?_ ?_ ?_
  · intro a b
    have hHA := clopenUpperTenseHeytingAlgebra_toHeytingAlgebra (specRel (A := A))
    have hLE : (clopenUpperTenseHeytingAlgebra (specRel (A := A))).toLE =
        ClopenUpperSet.instHeytingAlgebra.toLE :=
      congrArg (fun inst : HeytingAlgebra _ ↦ inst.toLE) hHA
    rw [hLE]
    exact (HeytingSpectrum.clopenUpperSetEquiv A).map_rel_iff'
  · intro a
    rw [clopenUpperTenseHeytingAlgebra_tenseG]
    apply SetLike.ext'
    change HeytingSpectrum.basicOpen (tenseG a) =
      (clopenUpperRelG (specRel (A := A)) (HeytingSpectrum.clopenUpperSetEquiv A a) : Set _)
    rw [coe_clopenUpperRelG, HeytingSpectrum.coe_clopenUpperSetEquiv_apply,
      relG_specRel_basicOpen]
  · intro a
    rw [clopenUpperTenseHeytingAlgebra_tenseH]
    apply SetLike.ext'
    change HeytingSpectrum.basicOpen (tenseH a) =
      (clopenUpperRelH (specRel (A := A)) (HeytingSpectrum.clopenUpperSetEquiv A a) : Set _)
    rw [coe_clopenUpperRelH, HeytingSpectrum.coe_clopenUpperSetEquiv_apply,
      relH_specRel_basicOpen]
  · intro a
    rw [clopenUpperTenseHeytingAlgebra_tenseF]
    apply SetLike.ext'
    change HeytingSpectrum.basicOpen (tenseF a) =
      (clopenUpperRelF (specRel (A := A)) (HeytingSpectrum.clopenUpperSetEquiv A a) : Set _)
    rw [coe_clopenUpperRelF, HeytingSpectrum.coe_clopenUpperSetEquiv_apply,
      relF_specRel_basicOpen]
  · intro a
    rw [clopenUpperTenseHeytingAlgebra_tenseP]
    apply SetLike.ext'
    change HeytingSpectrum.basicOpen (tenseP a) =
      (clopenUpperRelP (specRel (A := A)) (HeytingSpectrum.clopenUpperSetEquiv A a) : Set _)
    rw [coe_clopenUpperRelP, HeytingSpectrum.coe_clopenUpperSetEquiv_apply,
      relP_specRel_basicOpen]

@[simp, grind =] lemma spectrumClopenTenseEquiv_apply (A : Type*) [TenseHeytingAlgebra A]
    (a : A) :
    @DFunLike.coe
      (@TenseHeytingEquiv A (ClopenUpperSet (HeytingSpectrum A)) _
        (clopenUpperTenseHeytingAlgebra (specRel (A := A))))
      A (fun _ ↦ ClopenUpperSet (HeytingSpectrum A))
      (@EquivLike.toFunLike _ _ _ (@TenseHeytingEquiv.instEquivLike _ _ _
        (clopenUpperTenseHeytingAlgebra (specRel (A := A)))))
      (spectrumClopenTenseEquiv A) a = HeytingSpectrum.clopenUpperSetEquiv A a := by
  unfold spectrumClopenTenseEquiv; rfl

@[simp, grind =] lemma spectrumClopenTenseEquiv_symm_apply (A : Type*) [TenseHeytingAlgebra A]
    (U : ClopenUpperSet (HeytingSpectrum A)) :
    @DFunLike.coe
      (@TenseHeytingEquiv (ClopenUpperSet (HeytingSpectrum A)) A
        (clopenUpperTenseHeytingAlgebra (specRel (A := A))) _)
      (ClopenUpperSet (HeytingSpectrum A)) (fun _ ↦ A)
      (@EquivLike.toFunLike _ _ _ (@TenseHeytingEquiv.instEquivLike _ _
        (clopenUpperTenseHeytingAlgebra (specRel (A := A))) _))
      (@TenseHeytingEquiv.symm _ _ _ (clopenUpperTenseHeytingAlgebra (specRel (A := A)))
        (spectrumClopenTenseEquiv A)) U =
      (HeytingSpectrum.clopenUpperSetEquiv A).symm U := by
  unfold spectrumClopenTenseEquiv; rfl

/-! ### Functoriality on morphisms, counterexample on `Bool`, and functor `tenseAlgToSpace` -/

section FunctorialComap

/-- Trivial negative tense Heyting algebra structure on any Heyting algebra `A`, setting
`tenseG = tenseH = const ⊥` and `tenseF = tenseP = const ⊤` (corresponding to the empty
relation). -/
@[instance_reducible]
def trivialTenseHeytingAlgebra (A : Type*) [HeytingAlgebra A] : TenseHeytingAlgebra A where
  toHeytingAlgebra := inferInstance
  tenseG _ := ⊥
  tenseH _ := ⊥
  tenseF _ := ⊤
  tenseP _ := ⊤
  tenseG_top := rfl
  tenseH_top := rfl
  tenseF_bot := rfl
  tenseP_bot := rfl
  tenseG_inf _ _ := by simp
  tenseH_inf _ _ := by simp
  tenseF_sup _ _ := by simp
  tenseP_sup _ _ := by simp
  tenseG_tenseH_le _ := bot_le
  tenseH_tenseG_le _ := bot_le
  le_tenseP_tenseF _ := le_top
  le_tenseF_tenseP _ := le_top
  tenseG_inf_tenseF_le_tenseG_sup _ _ := by simp
  tenseH_inf_tenseP_le_tenseH_sup _ _ := by simp
  tenseF_inf_le_tenseF_sup_tenseG _ _ := by simp
  tenseP_inf_le_tenseP_sup_tenseH _ _ := by simp

@[simp, grind =] lemma trivialTenseHeytingAlgebra_tenseG {A : Type*} [HeytingAlgebra A] (a : A) :
    @tenseG A (trivialTenseHeytingAlgebra A) a = ⊥ := by
  unfold trivialTenseHeytingAlgebra; rfl

@[simp, grind =] lemma trivialTenseHeytingAlgebra_tenseH {A : Type*} [HeytingAlgebra A] (a : A) :
    @tenseH A (trivialTenseHeytingAlgebra A) a = ⊥ := by
  unfold trivialTenseHeytingAlgebra; rfl

@[simp, grind =] lemma trivialTenseHeytingAlgebra_tenseF {A : Type*} [HeytingAlgebra A] (a : A) :
    @tenseF A (trivialTenseHeytingAlgebra A) a = ⊤ := by
  unfold trivialTenseHeytingAlgebra; rfl

@[simp, grind =] lemma trivialTenseHeytingAlgebra_tenseP {A : Type*} [HeytingAlgebra A] (a : A) :
    @tenseP A (trivialTenseHeytingAlgebra A) a = ⊤ := by
  unfold trivialTenseHeytingAlgebra; rfl

@[instance_reducible]
private def negBoolTenseHeytingAlgebra : TenseHeytingAlgebra Bool where
  toHeytingAlgebra := inferInstance
  tenseG := Bool.not
  tenseH := Bool.not
  tenseF := Bool.not
  tenseP := Bool.not
  tenseG_top := rfl
  tenseH_top := rfl
  tenseF_bot := rfl
  tenseP_bot := rfl
  tenseG_inf x y := by cases x <;> cases y <;> rfl
  tenseH_inf x y := by cases x <;> cases y <;> rfl
  tenseF_sup x y := by cases x <;> cases y <;> rfl
  tenseP_sup x y := by cases x <;> cases y <;> rfl
  tenseG_tenseH_le x := by cases x <;> decide
  tenseH_tenseG_le x := by cases x <;> decide
  le_tenseP_tenseF x := by cases x <;> decide
  le_tenseF_tenseP x := by cases x <;> decide
  tenseG_inf_tenseF_le_tenseG_sup x y := by cases x <;> cases y <;> decide
  tenseH_inf_tenseP_le_tenseH_sup x y := by cases x <;> cases y <;> decide
  tenseF_inf_le_tenseF_sup_tenseG x y := by cases x <;> cases y <;> decide
  tenseP_inf_le_tenseP_sup_tenseH x y := by cases x <;> cases y <;> decide

/-- Counterexample showing that a Heyting algebra homomorphism between two tense H-algebras
(with underlying carrier `Bool`) need not induce a `TenseHHom` between their prime filter spectra
when it does not commute with the negative tense operators. -/
theorem exists_map_not_tenseHHom_comap :
    ∃ (A₁ A₂ : TenseHeytingCat.{0}) (k : HeytingHom A₁ A₂),
      A₁.carrier = Bool ∧ A₂.carrier = Bool ∧
      ¬ ∃ φ : TenseHHom (specRel (A := A₂)) (specRel (A := A₁)),
        ∀ P : HeytingSpectrum A₂, φ P = HeytingSpectrum.comap k P := by
  let A₁ : TenseHeytingCat.{0} := @TenseHeytingCat.of Bool (trivialTenseHeytingAlgebra Bool)
  let A₂ : TenseHeytingCat.{0} := @TenseHeytingCat.of Bool negBoolTenseHeytingAlgebra
  refine ⟨A₁, A₂, HeytingHom.id Bool, rfl, rfl, ?_⟩
  rintro ⟨φ, hφ⟩
  let P : HeytingSpectrum A₂ :=
    { toPFilter := Order.PFilter.principal true
      isPrime' := by
        rw [Order.PFilter.isPrime_iff]
        refine ⟨fun a b hba hb ha ↦ hb (le_trans (Order.PFilter.mem_principal.mp ha) hba),
          ⟨false, fun h ↦ Bool.false_ne_true
            (eq_top_iff.mpr (Order.PFilter.mem_principal.mp h))⟩,
          fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦ ?_, le_sup_left, le_sup_right⟩⟩
        have htrue : (a ⊔ b : Bool) = true := eq_top_iff.mpr (Order.PFilter.mem_principal.mp hab)
        cases a <;> cases b
        · exact Bool.false_ne_true htrue
        · exact hb (Order.PFilter.mem_principal.mpr le_rfl)
        · exact ha (Order.PFilter.mem_principal.mpr le_rfl)
        · exact ha (Order.PFilter.mem_principal.mpr le_rfl) }
  have hrel₂ : @specRel Bool negBoolTenseHeytingAlgebra P P := by
    rw [@specRel_iff Bool negBoolTenseHeytingAlgebra]
    refine ⟨fun a hfa haP ↦ ?_, fun a haP ↦ ?_⟩
    · cases a
      · exact Bool.false_ne_true (eq_top_iff.mpr (Order.PFilter.mem_principal.mp haP))
      · exact Bool.false_ne_true (eq_top_iff.mpr (Order.PFilter.mem_principal.mp hfa))
    · cases a
      · exact Order.PFilter.mem_principal.mpr le_rfl
      · exact False.elim (haP (Order.PFilter.mem_principal.mpr le_rfl))
  have hrel₁ := φ.map_rel hrel₂
  rw [hφ P] at hrel₁
  have hrel₁' := ((@specRel_iff Bool (trivialTenseHeytingAlgebra Bool)).mp hrel₁).1 true P.top_mem
  exact hrel₁' (Order.PFilter.mem_principal.mpr le_rfl)

section ComapHom

variable {A₁ A₂ A₃ : Type*} [TenseHeytingAlgebra A₁] [TenseHeytingAlgebra A₂]
  [TenseHeytingAlgebra A₃]

/-- Contravariant spectral pullback `HeytingSpectrum A₂ → HeytingSpectrum A₁` along a tense
H-algebra homomorphism `k : TenseHeytingHom A₁ A₂`, bundled as a `TenseHHom`. -/
noncomputable def spectrumComapTenseHHom (k : TenseHeytingHom A₁ A₂) :
    TenseHHom (specRel (A := A₂)) (specRel (A := A₁)) :=
  tenseHHomOfConditionM (specRel (A := A₂)) (specRel (A := A₁))
    (HeytingSpectrum.comap k.toHeytingHom)
    (fun {S T} hST ↦ specRel_iff.mpr
      ⟨fun a hfa haT ↦ by
        rw [HeytingSpectrum.mem_comap_iff, TenseHeytingHom.coe_toHeytingHom, k.map_tenseF] at hfa
        exact (specRel_iff.mp hST).1 (k a) hfa haT,
       fun a haT ↦ by
        rw [HeytingSpectrum.mem_comap_iff, TenseHeytingHom.coe_toHeytingHom, k.map_tenseG]
        exact (specRel_iff.mp hST).2 (k a) haT⟩)
    (fun U ↦ by
      let a := (HeytingSpectrum.clopenUpperSetEquiv A₁).symm U
      have hU : (U : Set (HeytingSpectrum A₁)) = HeytingSpectrum.basicOpen a :=
        (HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm U).symm
      rw [hU, relG_specRel_basicOpen, HeytingSpectrum.preimage_basicOpen_comap,
        TenseHeytingHom.coe_toHeytingHom, k.map_tenseG, ← relG_specRel_basicOpen]
      congr 1)
    (fun U ↦ by
      let a := (HeytingSpectrum.clopenUpperSetEquiv A₁).symm U
      have hU : (U : Set (HeytingSpectrum A₁)) = HeytingSpectrum.basicOpen a :=
        (HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm U).symm
      rw [hU, relH_specRel_basicOpen, HeytingSpectrum.preimage_basicOpen_comap,
        TenseHeytingHom.coe_toHeytingHom, k.map_tenseH, ← relH_specRel_basicOpen]
      congr 1)
    (fun U ↦ by
      let a := (HeytingSpectrum.clopenUpperSetEquiv A₁).symm U
      have hU : (U : Set (HeytingSpectrum A₁)) = HeytingSpectrum.basicOpen a :=
        (HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm U).symm
      rw [hU, relF_specRel_basicOpen, HeytingSpectrum.preimage_basicOpen_comap,
        TenseHeytingHom.coe_toHeytingHom, k.map_tenseF, ← relF_specRel_basicOpen]
      congr 1)
    (fun U ↦ by
      let a := (HeytingSpectrum.clopenUpperSetEquiv A₁).symm U
      have hU : (U : Set (HeytingSpectrum A₁)) = HeytingSpectrum.basicOpen a :=
        (HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm U).symm
      rw [hU, relP_specRel_basicOpen, HeytingSpectrum.preimage_basicOpen_comap,
        TenseHeytingHom.coe_toHeytingHom, k.map_tenseP, ← relP_specRel_basicOpen]
      congr 1)

@[simp, grind =] lemma spectrumComapTenseHHom_apply (k : TenseHeytingHom A₁ A₂)
    (P : HeytingSpectrum A₂) :
    spectrumComapTenseHHom k P = HeytingSpectrum.comap k.toHeytingHom P := by
  unfold spectrumComapTenseHHom; simp

@[simp, grind =] lemma spectrumComapTenseHHom_toEsakiaHom (k : TenseHeytingHom A₁ A₂) :
    (spectrumComapTenseHHom k).toEsakiaHom = HeytingSpectrum.comap k.toHeytingHom := by
  unfold spectrumComapTenseHHom; simp

@[simp, grind =] lemma spectrumComapTenseHHom_id :
    spectrumComapTenseHHom (TenseHeytingHom.id A₁) = TenseHHom.id (specRel (A := A₁)) := by
  ext P; simp

@[simp, grind =] lemma spectrumComapTenseHHom_comp (g : TenseHeytingHom A₂ A₃)
    (f : TenseHeytingHom A₁ A₂) :
    spectrumComapTenseHHom (g.comp f) =
      (spectrumComapTenseHHom f).comp (spectrumComapTenseHHom g) := by
  ext P; simp

end ComapHom

/-- Contravariant prime-filter spectrum functor `TenseHeytingCat.{u}ᵒᵖ ⥤ TenseHCat.{u}`
($\Phi$). -/
noncomputable def tenseAlgToSpace : TenseHeytingCat.{u}ᵒᵖ ⥤ TenseHCat.{u} where
  obj A := TenseHCat.of (HeytingSpectrum A.unop) (specRel (A := A.unop))
  map f := TenseHCat.ofHom (spectrumComapTenseHHom f.unop.hom)
  map_id _ := TenseHCat.hom_ext spectrumComapTenseHHom_id
  map_comp _ _ := TenseHCat.hom_ext (spectrumComapTenseHHom_comp _ _)

@[simp] lemma tenseAlgToSpace_obj (A : TenseHeytingCat.{u}ᵒᵖ) :
    tenseAlgToSpace.obj A = TenseHCat.of (HeytingSpectrum A.unop) (specRel (A := A.unop)) := by
  unfold tenseAlgToSpace; rfl

@[simp] lemma tenseAlgToSpace_map {A B : TenseHeytingCat.{u}ᵒᵖ} (f : A ⟶ B) :
    tenseAlgToSpace.map f =
      tenseAlgToSpace_obj A ▸ tenseAlgToSpace_obj B ▸
        TenseHCat.ofHom (spectrumComapTenseHHom f.unop.hom) := by
  unfold tenseAlgToSpace; rfl

end FunctorialComap

/-! ### Characterization of isomorphisms in `TenseHCat` -/

section IsoCharacterization

/-- Construct a `TenseHIso` from a bijective `EsakiaHom` from a compact preordered space into a
Hausdorff preordered space that preserves and reflects the binary relation. -/
noncomputable def tenseHIsoOfBijective {X₁ X₂ : Type*} [Preorder X₁] [TopologicalSpace X₁]
    [CompactSpace X₁] [Preorder X₂] [TopologicalSpace X₂] [T2Space X₂]
    {R₁ : X₁ → X₁ → Prop} {R₂ : X₂ → X₂ → Prop}
    (k : EsakiaHom X₁ X₂) (hk : Function.Bijective k)
    (hm : ∀ x y : X₁, R₁ x y ↔ R₂ (k x) (k y)) : TenseHIso R₁ R₂ where
  toEsakiaIso := k.esakiaIsoOfBijective hk
  rel_iff' {x y} := hm x y

@[simp, grind =] lemma tenseHIsoOfBijective_apply {X₁ X₂ : Type*} [Preorder X₁]
    [TopologicalSpace X₁] [CompactSpace X₁] [Preorder X₂] [TopologicalSpace X₂] [T2Space X₂]
    {R₁ : X₁ → X₁ → Prop} {R₂ : X₂ → X₂ → Prop}
    (k : EsakiaHom X₁ X₂) (hk : Function.Bijective k)
    (hm : ∀ x y : X₁, R₁ x y ↔ R₂ (k x) (k y)) (x : X₁) :
    tenseHIsoOfBijective k hk hm x = k x := by
  unfold tenseHIsoOfBijective; rfl

@[simp, grind =] lemma tenseHIsoOfBijective_toEsakiaIso {X₁ X₂ : Type*} [Preorder X₁]
    [TopologicalSpace X₁] [CompactSpace X₁] [Preorder X₂] [TopologicalSpace X₂] [T2Space X₂]
    {R₁ : X₁ → X₁ → Prop} {R₂ : X₂ → X₂ → Prop}
    (k : EsakiaHom X₁ X₂) (hk : Function.Bijective k)
    (hm : ∀ x y : X₁, R₁ x y ↔ R₂ (k x) (k y)) :
    (tenseHIsoOfBijective k hk hm).toEsakiaIso = k.esakiaIsoOfBijective hk := by
  unfold tenseHIsoOfBijective; rfl

/-- Characterization of isomorphisms in `TenseHCat.{u}`: a function `k : X₁ → X₂` between tense
H-spaces underlies an isomorphism in `TenseHCat.{u}` if and only if `k` is a bijective Esakia
morphism preserving and reflecting the binary relation. -/
theorem isIso_tenseHCat_iff {X₁ X₂ : TenseHCat.{u}} (k : X₁ → X₂) :
    (∃ f : X₁ ⟶ X₂, IsIso f ∧ ∀ x : X₁, f x = k x) ↔
      Function.Bijective k ∧
        (∃ kh : EsakiaHom X₁ X₂, ∀ x : X₁, kh x = k x) ∧
        (∀ x y : X₁, X₁.rel x y ↔ X₂.rel (k x) (k y)) := by
  refine ⟨fun ⟨f, hf, hfk⟩ ↦ ?_, fun ⟨hbij, ⟨kh, hkh⟩, hm⟩ ↦ ?_⟩
  · let iso : X₁ ≅ X₂ := @asIso _ _ _ _ f hf
    let e : TenseHIso X₁.rel X₂.rel := TenseHCat.Iso.toTenseHIso iso
    have hek : (e : X₁ → X₂) = k := funext fun x ↦ by
      rw [TenseHCat.Iso.toTenseHIso_apply]; exact hfk x
    refine ⟨hek ▸ EquivLike.bijective e, ⟨f.hom.toEsakiaHom, hfk⟩, fun x y ↦ ?_⟩
    have hrel := e.rel_iff' (x := x) (y := y)
    change X₁.rel x y ↔ X₂.rel (e x) (e y) at hrel
    rwa [hek] at hrel
  · have hfun : (kh : X₁ → X₂) = k := funext hkh
    have hbij' : Function.Bijective kh := hfun.symm ▸ hbij
    have hm' : ∀ x y : X₁, X₁.rel x y ↔ X₂.rel (kh x) (kh y) := fun x y ↦ by
      rw [hkh x, hkh y]; exact hm x y
    let e : TenseHIso X₁.rel X₂.rel := tenseHIsoOfBijective kh hbij' hm'
    let iso : X₁ ≅ X₂ := TenseHCat.Iso.mk e
    refine ⟨iso.hom, inferInstance, fun x ↦ ?_⟩
    change e x = k x
    rw [tenseHIsoOfBijective_apply, hkh]

end IsoCharacterization

/-! ### Spatial representation via point evaluation and categorical duality -/

section SpatialDuality

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]

/-- Point evaluation `X → HeytingSpectrum (ClopenUpperSet X)` viewed in the prime filter spectrum
of `clopenUpperTenseHeytingAlgebra R`. -/
def clopenEvalSpectrum (R : X → X → Prop) [IsTenseHSpace R] (x : X) :
    @HeytingSpectrum (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra R).toHeytingAlgebra :=
  (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R).symm ▸ EsakiaSpace.evalSpectrum x

private lemma specRel_evalSpectrum_general (R : X → X → Prop) [IsTenseHSpace R]
    (N : TenseHeytingAlgebra (ClopenUpperSet X))
    (hHA : N.toHeytingAlgebra = ClopenUpperSet.instHeytingAlgebra)
    (hG : @tenseG (ClopenUpperSet X) N = clopenUpperRelG R)
    (hF : @tenseF (ClopenUpperSet X) N = clopenUpperRelF R) (x y : X) :
    @specRel (ClopenUpperSet X) N (hHA.symm ▸ EsakiaSpace.evalSpectrum x)
      (hHA.symm ▸ EsakiaSpace.evalSpectrum y) ↔ R x y := by
  revert hHA hG hF
  cases N
  dsimp only
  rintro rfl rfl rfl
  change ((∀ U : ClopenUpperSet X, x ∈ clopenUpperRelF R U → y ∉ U) ∧
      (∀ U : ClopenUpperSet X, y ∉ U → x ∈ clopenUpperRelG R U)) ↔ R x y
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun hxy ↦ ⟨fun U hxF ↦ (mem_clopenUpperRelF_iff R).mp hxF y hxy,
    fun U hyU ↦ (mem_clopenUpperRelG_iff R).mpr ⟨y, hxy, hyU⟩⟩⟩
  by_contra hnot
  rcases exists_clopenUpperSet_sep_of_not_rel R hnot with ⟨U, hxF, hyU⟩ | ⟨V, hyV, hxG⟩
  · exact h₁ U ((mem_clopenUpperRelF_iff R).mpr (mem_relF_iff.mp hxF)) hyU
  · exact hxG (mem_relG_iff.mpr ((mem_clopenUpperRelG_iff R).mp (h₂ V hyV)))

/-- Forward relational preservation of point evaluation: in any tense H-space `(X, R)`, `R x y`
implies `specRel (clopenEvalSpectrum R x) (clopenEvalSpectrum R y)`. -/
theorem evalSpectrum_specRel_of_rel (R : X → X → Prop) [IsTenseHSpace R] {x y : X}
    (hxy : R x y) :
    @specRel (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra R)
      (clopenEvalSpectrum R x) (clopenEvalSpectrum R y) :=
  (specRel_evalSpectrum_general R (clopenUpperTenseHeytingAlgebra R)
    (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R)
    (funext (clopenUpperTenseHeytingAlgebra_tenseG R))
    (funext (clopenUpperTenseHeytingAlgebra_tenseF R)) x y).mpr hxy

/-- Point evaluation preserves and reflects the relation `R` of a tense H-space:
`specRel (clopenEvalSpectrum R x) (clopenEvalSpectrum R y) ↔ R x y`. -/
theorem evalSpectrum_specRel_iff_rel (R : X → X → Prop) [IsTenseHSpace R]
    {x y : X} :
    @specRel (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra R)
      (clopenEvalSpectrum R x) (clopenEvalSpectrum R y) ↔ R x y :=
  specRel_evalSpectrum_general R (clopenUpperTenseHeytingAlgebra R)
    (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R)
    (funext (clopenUpperTenseHeytingAlgebra_tenseG R))
    (funext (clopenUpperTenseHeytingAlgebra_tenseF R)) x y

private noncomputable def evalTenseHIsoGeneral (R : X → X → Prop) [IsTenseHSpace R]
    (N : TenseHeytingAlgebra (ClopenUpperSet X))
    (hHA : N.toHeytingAlgebra = ClopenUpperSet.instHeytingAlgebra)
    (hG : @tenseG (ClopenUpperSet X) N = clopenUpperRelG R)
    (hF : @tenseF (ClopenUpperSet X) N = clopenUpperRelF R) :
    @TenseHIso X (@HeytingSpectrum (ClopenUpperSet X) N.toHeytingAlgebra) _ _
      (@HeytingSpectrum.instPartialOrder _ N.toHeytingAlgebra).toPreorder
      (@HeytingSpectrum.instTopologicalSpace _ N.toHeytingAlgebra)
      R (@specRel (ClopenUpperSet X) N) := by
  revert hHA hG hF
  cases N
  dsimp only
  rintro rfl rfl rfl
  refine tenseHIsoOfBijective (EsakiaSpace.evalEsakiaHom X) EsakiaSpace.evalSpectrum_bijective
    fun x y ↦ ?_
  exact (specRel_evalSpectrum_general R _ rfl rfl rfl x y).symm

private lemma evalTenseHIsoGeneral_apply (R : X → X → Prop) [IsTenseHSpace R]
    (N : TenseHeytingAlgebra (ClopenUpperSet X))
    (hHA : N.toHeytingAlgebra = ClopenUpperSet.instHeytingAlgebra)
    (hG : @tenseG (ClopenUpperSet X) N = clopenUpperRelG R)
    (hF : @tenseF (ClopenUpperSet X) N = clopenUpperRelF R) (x : X) :
    evalTenseHIsoGeneral R N hHA hG hF x = hHA.symm ▸ EsakiaSpace.evalSpectrum x := by
  revert hHA hG hF; cases N; dsimp only; rintro rfl rfl rfl; rfl

private lemma evalTenseHIsoGeneral_symm_apply (R : X → X → Prop) [IsTenseHSpace R]
    (N : TenseHeytingAlgebra (ClopenUpperSet X))
    (hHA : N.toHeytingAlgebra = ClopenUpperSet.instHeytingAlgebra)
    (hG : @tenseG (ClopenUpperSet X) N = clopenUpperRelG R)
    (hF : @tenseF (ClopenUpperSet X) N = clopenUpperRelF R)
    (P : @HeytingSpectrum (ClopenUpperSet X) N.toHeytingAlgebra) :
    (evalTenseHIsoGeneral R N hHA hG hF).symm P =
      (EsakiaSpace.evalOrderIso X).symm (hHA ▸ P) := by
  revert hHA hG hF P; cases N; dsimp only; rintro rfl rfl rfl P; rfl

/-- Spatial representation isomorphism sending any tense H-space `(X, R)` onto the prime filter
spectrum `HeytingSpectrum (ClopenUpperSet X)` equipped with `specRel`. -/
noncomputable def evalTenseHIso (R : X → X → Prop) [IsTenseHSpace R] :
    @TenseHIso X
      (@HeytingSpectrum (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra R).toHeytingAlgebra)
      _ _
      (@HeytingSpectrum.instPartialOrder _
        (clopenUpperTenseHeytingAlgebra R).toHeytingAlgebra).toPreorder
      (@HeytingSpectrum.instTopologicalSpace _
        (clopenUpperTenseHeytingAlgebra R).toHeytingAlgebra)
      R (@specRel (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra R)) :=
  evalTenseHIsoGeneral R (clopenUpperTenseHeytingAlgebra R)
    (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R)
    (funext (clopenUpperTenseHeytingAlgebra_tenseG R))
    (funext (clopenUpperTenseHeytingAlgebra_tenseF R))

@[simp, grind =] lemma evalTenseHIso_apply (R : X → X → Prop) [IsTenseHSpace R] (x : X) :
    evalTenseHIso R x = clopenEvalSpectrum R x :=
  evalTenseHIsoGeneral_apply R (clopenUpperTenseHeytingAlgebra R)
    (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R)
    (funext (clopenUpperTenseHeytingAlgebra_tenseG R))
    (funext (clopenUpperTenseHeytingAlgebra_tenseF R)) x

@[simp, grind =] lemma evalTenseHIso_symm_apply (R : X → X → Prop) [IsTenseHSpace R]
    (P : @HeytingSpectrum (ClopenUpperSet X)
      (clopenUpperTenseHeytingAlgebra R).toHeytingAlgebra) :
    (evalTenseHIso R).symm P =
      (EsakiaSpace.evalOrderIso X).symm
        (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R ▸ P) :=
  evalTenseHIsoGeneral_symm_apply R (clopenUpperTenseHeytingAlgebra R)
    (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra R)
    (funext (clopenUpperTenseHeytingAlgebra_tenseG R))
    (funext (clopenUpperTenseHeytingAlgebra_tenseF R)) P

end SpatialDuality

section CategoricalEquivalence

private lemma subst_hom_eq_eqToHom {C : Type*} [Category C] {W₁ W₂ Z₁ Z₂ : C}
    (h₁ : W₁ = Z₁) (h₂ : W₂ = Z₂) (g : Z₁ ⟶ Z₂) :
    (h₁ ▸ h₂ ▸ g : W₁ ⟶ W₂) = eqToHom h₁ ≫ g ≫ eqToHom h₂.symm := by
  subst h₁ h₂; simp

private lemma cast_comap_cast {H₁ H₂ : Type*} {i₁ j₁ : HeytingAlgebra H₁}
    {i₂ j₂ : HeytingAlgebra H₂} (h₁ : i₁ = j₁) (h₂ : i₂ = j₂)
    (g : @HeytingHom H₁ H₂ j₁ j₂) (P : @HeytingSpectrum H₂ i₂) :
    h₁ ▸ @HeytingSpectrum.comap H₁ H₂ i₁ i₂ (h₁ ▸ h₂ ▸ g) P =
      @HeytingSpectrum.comap H₁ H₂ j₁ j₂ g (h₂ ▸ P) := by
  subst h₁ h₂; rfl

private lemma cast_comap_symm_equiv {A : Type u} [TenseHeytingAlgebra A]
    {N : TenseHeytingAlgebra (ClopenUpperSet (HeytingSpectrum A))}
    (hHA : N.toHeytingAlgebra = ClopenUpperSet.instHeytingAlgebra)
    (e : @TenseHeytingEquiv A (ClopenUpperSet (HeytingSpectrum A)) _ N)
    (he : ∀ U, @TenseHeytingEquiv.symm _ _ _ N e U =
      (HeytingSpectrum.clopenUpperSetEquiv A).symm U)
    (P : HeytingSpectrum A) :
    hHA ▸ @HeytingSpectrum.comap (ClopenUpperSet (HeytingSpectrum A)) A N.toHeytingAlgebra _
      (@TenseHeytingHom.toHeytingHom _ _ N _
        (@TenseHeytingEquiv.toTenseHeytingHom _ _ N _ (@TenseHeytingEquiv.symm _ _ _ N e)))
      P = EsakiaSpace.evalSpectrum P := by
  revert hHA e
  cases N
  dsimp only
  rintro rfl e he
  ext U
  rw [HeytingSpectrum.mem_comap_iff, EsakiaSpace.mem_evalSpectrum_iff]
  exact Iff.of_eq (congrArg (· ∈ P) (he U)) |>.trans
    (HeytingSpectrum.mem_basicOpen_iff.symm.trans <|
      Iff.of_eq (congrArg (P ∈ ·) (HeytingSpectrum.basicOpen_clopenUpperSetEquiv_symm U)))

/-- Unit isomorphism `A ≅ tenseSpaceToAlg.obj (tenseAlgToSpace.obj A)` in `TenseHeytingCat.{u}ᵒᵖ`
for a tense H-algebra `A`. -/
noncomputable def spectrumClopenTenseCatIso (A : TenseHeytingCat.{u}ᵒᵖ) :
    A ≅ tenseSpaceToAlg.obj (tenseAlgToSpace.obj A) :=
  (@TenseHeytingCat.Iso.mk A.unop
      (@TenseHeytingCat.of (ClopenUpperSet (HeytingSpectrum A.unop))
        (clopenUpperTenseHeytingAlgebra (specRel (A := A.unop))))
      (spectrumClopenTenseEquiv A.unop)).op.symm ≪≫
    eqToIso (by rw [tenseAlgToSpace_obj, tenseSpaceToAlg_obj])

/-- Counit spatial isomorphism `X ≅ tenseAlgToSpace.obj (tenseSpaceToAlg.obj X)` in
`TenseHCat.{u}` for a tense H-space `X`. -/
noncomputable def evalTenseHCatIso (X : TenseHCat.{u}) :
    X ≅ tenseAlgToSpace.obj (tenseSpaceToAlg.obj X) :=
  (@TenseHCat.Iso.mk X
      (@TenseHCat.of
        (@HeytingSpectrum (ClopenUpperSet X)
          (clopenUpperTenseHeytingAlgebra X.rel).toHeytingAlgebra)
        _ _ _ _
        (@specRel (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra X.rel))
        (@instIsTenseHSpaceSpecRel (ClopenUpperSet X) (clopenUpperTenseHeytingAlgebra X.rel)))
      (evalTenseHIso X.rel)) ≪≫
    eqToIso (by rw [tenseSpaceToAlg_obj, tenseAlgToSpace_obj])

private lemma unit_eqToHom_cancel {C : Type*} [Category C]
    {A B Z_A Z_B W_A W_B Z'_A Z'_B : C}
    {f : A ⟶ B} {u_A : A ⟶ Z_A} {u_B : B ⟶ Z_B}
    {p_A : Z_A = W_A} {p_B : Z_B = W_B}
    {q_A : W_A = Z'_A} {q_B : Z'_B = W_B}
    (hzA : Z_A = Z'_A) (hzB : Z_B = Z'_B)
    {g : Z'_A ⟶ Z'_B}
    (h : f ≫ u_B = u_A ≫ eqToHom hzA ≫ g ≫ eqToHom hzB.symm) :
    f ≫ u_B ≫ eqToHom p_B =
      (u_A ≫ eqToHom p_A) ≫ eqToHom q_A ≫ g ≫ eqToHom q_B := by
  subst hzA hzB p_A p_B
  have hqA : q_A = rfl := Subsingleton.elim _ _
  have hqB : q_B = rfl := Subsingleton.elim _ _
  subst hqA hqB
  simpa using h

private lemma unit_naturality {A B : TenseHeytingCat.{u}ᵒᵖ} (f : A ⟶ B) :
    (𝟭 TenseHeytingCat.{u}ᵒᵖ).map f ≫ (spectrumClopenTenseCatIso B).hom =
      (spectrumClopenTenseCatIso A).hom ≫ (tenseAlgToSpace ⋙ tenseSpaceToAlg).map f := by
  unfold spectrumClopenTenseCatIso
  dsimp only [Functor.id_map, Functor.comp_map, Iso.trans_hom, Iso.symm_hom, Iso.op_inv,
    eqToIso.hom]
  rw [tenseSpaceToAlg_map,
    subst_hom_eq_eqToHom (tenseSpaceToAlg_obj _) (tenseSpaceToAlg_obj _)]
  refine unit_eqToHom_cancel rfl rfl ?_
  unfold tenseAlgToSpace
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unop_inj
  apply TenseHeytingCat.ext
  intro U
  change f.unop.hom
      (@TenseHeytingEquiv.symm _ _ _ (clopenUpperTenseHeytingAlgebra (specRel (A := B.unop)))
        (spectrumClopenTenseEquiv B.unop) U) =
    @TenseHeytingEquiv.symm _ _ _ (clopenUpperTenseHeytingAlgebra (specRel (A := A.unop)))
      (spectrumClopenTenseEquiv A.unop)
      ((spectrumComapTenseHHom f.unop.hom).comapTenseHeytingHom U)
  rw [TenseHHom.comapTenseHeytingHom_apply, spectrumComapTenseHHom_toEsakiaHom,
    spectrumClopenTenseEquiv_symm_apply, spectrumClopenTenseEquiv_symm_apply]
  apply (HeytingSpectrum.clopenUpperSetEquiv A.unop).injective
  rw [OrderIso.apply_symm_apply]
  conv_rhs => rw [← (HeytingSpectrum.clopenUpperSetEquiv B.unop).apply_symm_apply U]
  exact (HeytingSpectrum.comapHeytingHom_comap_clopenUpperSetEquiv
    f.unop.hom.toHeytingHom _).symm

private lemma counit_naturality {X Y : TenseHCat.{u}} (f : X ⟶ Y) :
    (tenseSpaceToAlg ⋙ tenseAlgToSpace).map f ≫ (evalTenseHCatIso Y).inv =
      (evalTenseHCatIso X).inv ≫ f := by
  unfold evalTenseHCatIso
  dsimp only [Functor.comp_map, Iso.trans_inv, eqToIso.inv, TenseHCat.Iso.mk_inv]
  rw [tenseSpaceToAlg_map, subst_hom_eq_eqToHom (tenseSpaceToAlg_obj X) (tenseSpaceToAlg_obj Y),
    Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  unfold tenseAlgToSpace
  dsimp only
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine congrArg (_ ≫ ·) ?_
  apply TenseHCat.ext
  intro P
  change (evalTenseHIso Y.rel).symm
      (@spectrumComapTenseHHom _ _ (clopenUpperTenseHeytingAlgebra Y.rel)
        (clopenUpperTenseHeytingAlgebra X.rel) f.hom.comapTenseHeytingHom P) =
    f.hom ((evalTenseHIso X.rel).symm P)
  rw [@spectrumComapTenseHHom_apply _ _ (clopenUpperTenseHeytingAlgebra Y.rel)
      (clopenUpperTenseHeytingAlgebra X.rel),
    TenseHHom.comapTenseHeytingHom_toHeytingHom, evalTenseHIso_symm_apply,
    evalTenseHIso_symm_apply,
    cast_comap_cast (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra Y.rel)
      (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra X.rel)]
  let P' : HeytingSpectrum (ClopenUpperSet X) :=
    clopenUpperTenseHeytingAlgebra_toHeytingAlgebra X.rel ▸ P
  change (EsakiaSpace.evalOrderIso Y).symm
      (HeytingSpectrum.comap f.hom.toEsakiaHom.comapHeytingHom P') =
    f.hom ((EsakiaSpace.evalOrderIso X).symm P')
  apply EsakiaSpace.evalSpectrum_injective
  have h1 : EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso Y).symm
      (HeytingSpectrum.comap f.hom.toEsakiaHom.comapHeytingHom P')) =
      HeytingSpectrum.comap f.hom.toEsakiaHom.comapHeytingHom P' :=
    (EsakiaSpace.evalOrderIso Y).apply_symm_apply _
  have h2 : EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso X).symm P') = P' :=
    (EsakiaSpace.evalOrderIso X).apply_symm_apply P'
  change EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso Y).symm
      (HeytingSpectrum.comap f.hom.toEsakiaHom.comapHeytingHom P')) =
    EsakiaSpace.evalSpectrum (f.hom.toEsakiaHom ((EsakiaSpace.evalOrderIso X).symm P'))
  rw [h1, ← EsakiaSpace.comap_comapHeytingHom_evalSpectrum f.hom.toEsakiaHom, h2]

private lemma triangle_identity (A : TenseHeytingCat.{u}ᵒᵖ) :
    tenseAlgToSpace.map (spectrumClopenTenseCatIso A).hom ≫
      (evalTenseHCatIso (tenseAlgToSpace.obj A)).inv = 𝟙 (tenseAlgToSpace.obj A) := by
  unfold spectrumClopenTenseCatIso evalTenseHCatIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, Iso.op_hom, eqToIso.hom, Iso.trans_inv,
    eqToIso.inv, TenseHCat.Iso.mk_inv]
  rw [Functor.map_comp, eqToHom_map]
  unfold tenseAlgToSpace
  dsimp only
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let X₀ : TenseHCat.{u} := TenseHCat.of (HeytingSpectrum A.unop) (specRel (A := A.unop))
  apply TenseHCat.ext
  intro P
  change (evalTenseHIso X₀.rel).symm
      (@spectrumComapTenseHHom _ _ (clopenUpperTenseHeytingAlgebra X₀.rel) _
        (@TenseHeytingEquiv.toTenseHeytingHom _ _ (clopenUpperTenseHeytingAlgebra X₀.rel) _
          (@TenseHeytingEquiv.symm _ _ _ (clopenUpperTenseHeytingAlgebra X₀.rel)
            (spectrumClopenTenseEquiv A.unop))) P) = P
  rw [@spectrumComapTenseHHom_apply _ _ (clopenUpperTenseHeytingAlgebra X₀.rel) _,
    evalTenseHIso_symm_apply,
    cast_comap_symm_equiv (clopenUpperTenseHeytingAlgebra_toHeytingAlgebra X₀.rel)
      (spectrumClopenTenseEquiv A.unop) (spectrumClopenTenseEquiv_symm_apply A.unop) P]
  exact (EsakiaSpace.evalOrderIso (HeytingSpectrum A.unop)).symm_apply_apply P

/-- Categorical topological duality: `TenseHeytingCat.{u}ᵒᵖ` and `TenseHCat.{u}` are equivalent
via the contravariant prime-filter spectrum functor `tenseAlgToSpace` and the clopen-upset
functor `tenseSpaceToAlg`. -/
noncomputable def tenseHeytingDuality : TenseHeytingCat.{u}ᵒᵖ ≌ TenseHCat.{u} where
  functor := tenseAlgToSpace
  inverse := tenseSpaceToAlg
  unitIso := NatIso.ofComponents spectrumClopenTenseCatIso fun f ↦ unit_naturality f
  counitIso := NatIso.ofComponents (fun X ↦ (evalTenseHCatIso X).symm)
    fun f ↦ counit_naturality f
  functor_unitIso_comp A := triangle_identity A

@[simp] lemma tenseHeytingDuality_functor :
    tenseHeytingDuality.{u}.functor = tenseAlgToSpace := by
  unfold tenseHeytingDuality; rfl

@[simp] lemma tenseHeytingDuality_inverse :
    tenseHeytingDuality.{u}.inverse = tenseSpaceToAlg := by
  unfold tenseHeytingDuality; rfl

/-- Equivalent opposite-direction formulation of topological duality: `TenseHeytingCat.{u}` is
equivalent to `TenseHCat.{u}ᵒᵖ`. -/
noncomputable def tenseHeytingCatOpEquiv : TenseHeytingCat.{u} ≌ TenseHCat.{u}ᵒᵖ :=
  (CategoryTheory.opOpEquivalence TenseHeytingCat.{u}).symm.trans tenseHeytingDuality.op

/-! ### Non-vacuity witness on `Fig1` -/

/-- Joint non-vacuity witness verifying that the 6-element non-Boolean tense H-algebra `Fig1`
maps under `tenseHeytingDuality` to a nontrivial tense H-space whose clopen-upset tense
H-algebra is isomorphic back to `Fig1`. -/
theorem exists_nonBoolean_duality_witness :
    ∃ (A : TenseHeytingCat.{0}),
      Nontrivial A ∧
      (∃ a : A, a ⊔ aᶜ ≠ ⊤) ∧
      Nonempty (TenseHeytingEquiv A
        (tenseSpaceToAlg.obj (tenseAlgToSpace.obj (Opposite.op A))).unop) := by
  refine ⟨TenseHeytingCat.of Fig1, inferInstance, ⟨Fig1.b, Fig1.not_em⟩, ?_⟩
  exact ⟨TenseHeytingCat.Iso.toTenseHeytingEquiv (spectrumClopenTenseCatIso
    (Opposite.op (TenseHeytingCat.of Fig1))).unop.symm⟩

end CategoricalEquivalence

end Papers.arxiv_2212_14756
