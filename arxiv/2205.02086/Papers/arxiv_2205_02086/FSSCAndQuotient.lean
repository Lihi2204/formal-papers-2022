module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, Enrico Le Donne,
   "Intrinsically Lipschitz sections and applications to metric groups", arXiv:2205.02086v2,
   https://arxiv.org/abs/2205.02086v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02086.Defs
public import Papers.arxiv_2205_02086.RelativeAndExamples
public import Papers.arxiv_2205_02086.MetricGroups
public import Papers.arxiv_2205_02086.LevelSetsAndExtensions
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# FSSC Intrinsically Lipschitz Maps, Quotient Metrics, and Semidirect Section Duality

Formalization of Sections 1 (`ideaCarnot` parts `(ii)`–`(iv)`) and 6.4–6.6 of Daniela Di Donato
and Enrico Le Donne, *Intrinsically Lipschitz sections and applications to metric groups*
(`arXiv:2205.02086`, `2023_10_02-DD_LD.tex`), under standard Lean axioms.

## Source correspondence

In `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
- Section 6.4 (`\eqref{FSSC_Noi}`, `\eqref{Noi_FSSC}`, `\eqref{equation2312}`,
  `\eqref{defintrlipnuova2}`): `intrinsicGraph`, `sectionOfMap`, `mapOfSection`,
  `IsFSSCIntrinsicallyLipschitz`, `IsFSSCIntrinsicallyLipschitzAt`,
  `coset_inter_coset_eq_singleton`, `standardSection`, `IsIntrinsicallyLipschitzWrtStandard`.
- Section 6.5 (`\label{propEQUIVprop}`, `\label{equationBIlip}`, `\label{propEQUIVprop.0}`):
  `quotientNormalDist`, `quotientNormalMetricSpace`,
  `isLipschitzQuotientWith_splitProjRightSub_quotientNormal`,
  `splitProjRight_lipschitz_iff_dist_le_mul_quotientNormalDist`,
  `quotientNormalDist_bilipschitz_of_splitProjRight_lipschitz`,
  `isLipschitzQuotientWith_splitProjRightSub`,
  `exists_isIntrinsicallyLipschitz_splitProjRightSub_iff_biLipschitzWith`.
- Section 6.6: `\label{propNEWequivNATALE}` (`isFSSCIntrinsicallyLipschitz_dist_le`,
  `isFSSCIntrinsicallyLipschitz_of_dist_le`,
  `isFSSCIntrinsicallyLipschitz_iff_dist_le_mul_splitProjLeft`), `\label{propNEWequivNATALE.2}`
  (`isFSSCIntrinsicallyLipschitz_iff_dist_standardSection`,
  `isFSSCIntrinsicallyLipschitz_iff_wrtStandard`,
  `isFSSCIntrinsicallyLipschitz_tfae_of_isLipschitzAtOne`), `\label{corol8.8}` (`fsscCone`,
  `disjoint_fsscCone_of_isFSSCIntrinsicallyLipschitzAt`,
  `isFSSCIntrinsicallyLipschitzAt_of_disjoint_fsscCone`, `corol8_8_iff`), and `\label{ideaCarnot}`
  parts `(ii)`–`(iv)` (`ideaCarnot_ii`, `ideaCarnot_iii`, `ideaCarnot_iv`, plus partial-domain
  `partial_ideaCarnot_iii`, `partial_ideaCarnot_iv`).

## Formalization notes

- In Corollary `\label{propEQUIVprop.0}` (`2023_10_02-DD_LD.tex`, lines 1790–1796), the roles of
  $N$ and $H$ are swapped in the conclusion, writing sections $\psi : N \to G$ of $\pi_N$ instead
  of sections $\phi : H \to G$ of $\pi_H$. The repaired statement for $\pi_H$ is proved here as
  `exists_isIntrinsicallyLipschitz_splitProjRightSub_iff_biLipschitzWith`.
- In Corollary `\label{corol8.8}` (`2023_10_02-DD_LD.tex`, lines 1885–1900), the converse
  `(2) ⇒ (1)` does not preserve the exact constant $L$ (only up to $L \mapsto \hat{L} + 1$). The
  forward bound with constant $(L + 1) k$, repaired quantitative converse, and existential
  equivalence are proved in `disjoint_fsscCone_of_isFSSCIntrinsicallyLipschitzAt`,
  `isFSSCIntrinsicallyLipschitzAt_of_disjoint_fsscCone`, and `corol8_8_iff`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_02086

open Function Metric Set TopologicalGroup
open scoped NNReal

/-! ### Section 6.4: Maps, Sections, FSSC Condition, and Standard Sections -/

section MapSectionDuality

variable {G : Type*} [Group G] {H₁ H₂ : Subgroup G}

private lemma mk_splitQuotientEquiv_mul (hsplit : IsGroupSplitting H₁ H₂) (q : G ⧸ H₂) {h : G}
    (hh : h ∈ H₂) :
    (QuotientGroup.mk : G → G ⧸ H₂) ((splitQuotientEquiv hsplit q : G) * h) = q := by
  have h1 : (QuotientGroup.mk : G → G ⧸ H₂) ((splitQuotientEquiv hsplit q : G) * h) =
      QuotientGroup.mk (splitQuotientEquiv hsplit q : G) := by
    rw [QuotientGroup.eq]; simpa only [mul_inv_rev, inv_mul_cancel_right] using H₂.inv_mem hh
  rw [h1]
  simpa only [splitQuotientEquiv_symm_apply] using (splitQuotientEquiv hsplit).symm_apply_apply q

private lemma coe_restrictProj_apply {X Y : Type*} (π : X → Y) (Y' : Set Y) (x : π ⁻¹' Y') :
    (restrictProj π Y' x : Y) = π x.1 := by rw [restrictProj_apply]

private lemma mem_coset_mul_splitProjLeft (hsplit : IsGroupSplitting H₁ H₂) (x₁ x₂ : G) :
    x₁ * splitProjLeft hsplit (x₁⁻¹ * x₂) ∈ (x₂ * ·) '' (H₂ : Set G) := by
  refine ⟨(splitProjRight hsplit (x₁⁻¹ * x₂))⁻¹,
    H₂.inv_mem (splitProjRight_mem hsplit (x₁⁻¹ * x₂)), ?_⟩
  have hmul := splitProjLeft_mul_splitProjRight hsplit (x₁⁻¹ * x₂)
  calc
    x₂ * (splitProjRight hsplit (x₁⁻¹ * x₂))⁻¹
        = x₁ * (x₁⁻¹ * x₂) * (splitProjRight hsplit (x₁⁻¹ * x₂))⁻¹ := by group
    _ = x₁ * (splitProjLeft hsplit (x₁⁻¹ * x₂) * splitProjRight hsplit (x₁⁻¹ * x₂)) *
          (splitProjRight hsplit (x₁⁻¹ * x₂))⁻¹ := by rw [hmul]
    _ = x₁ * splitProjLeft hsplit (x₁⁻¹ * x₂) := by group

/-- The intrinsic graph `Γ_ψ = {n * ψ n | n ∈ H₁}` of a map `ψ : H₁ → H₂`. -/
def intrinsicGraph (ψ : H₁ → H₂) : Set G := Set.range fun n : H₁ ↦ (n : G) * (ψ n : G)
theorem intrinsicGraph_def (ψ : H₁ → H₂) :
    intrinsicGraph ψ = Set.range fun n : H₁ ↦ (n : G) * (ψ n : G) := by rw [intrinsicGraph]
@[simp, grind =] theorem mem_intrinsicGraph_iff {ψ : H₁ → H₂} {x : G} :
    x ∈ intrinsicGraph ψ ↔ ∃ n : H₁, (n : G) * (ψ n : G) = x := Iff.rfl

/-- The section `G ⧸ H₂ → G` induced by `ψ : H₁ → H₂` under `G = H₁ · H₂`. -/
noncomputable def sectionOfMap (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂) (q : G ⧸ H₂) : G :=
  (splitQuotientEquiv hsplit q : G) * (ψ (splitQuotientEquiv hsplit q) : G)
theorem sectionOfMap_def (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂) :
    sectionOfMap hsplit ψ = fun q ↦
      (splitQuotientEquiv hsplit q : G) * (ψ (splitQuotientEquiv hsplit q) : G) := by
  funext q; rw [sectionOfMap]
@[simp, grind =] theorem sectionOfMap_apply (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂)
    (q : G ⧸ H₂) : sectionOfMap hsplit ψ q =
      (splitQuotientEquiv hsplit q : G) * (ψ (splitQuotientEquiv hsplit q) : G) := by
  rw [sectionOfMap]
theorem sectionOfMap_mk (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂) (g : G) :
    sectionOfMap hsplit ψ (QuotientGroup.mk g) =
      splitProjLeft hsplit g * (ψ (splitProjLeftSub hsplit g) : G) := by
  rw [sectionOfMap_apply, splitQuotientEquiv_mk, coe_splitProjLeftSub]
theorem leftInverse_sectionOfMap (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂) :
    LeftInverse (QuotientGroup.mk : G → G ⧸ H₂) (sectionOfMap hsplit ψ) := fun q ↦ by
  rw [sectionOfMap_apply]; exact mk_splitQuotientEquiv_mul hsplit q (ψ _).2
theorem range_sectionOfMap_eq_intrinsicGraph (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂) :
    Set.range (sectionOfMap hsplit ψ) = intrinsicGraph ψ := by
  ext x; simp only [Set.mem_range, sectionOfMap_apply, mem_intrinsicGraph_iff]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨splitQuotientEquiv hsplit q, hq⟩,
    fun ⟨n, hn⟩ ↦ ⟨(splitQuotientEquiv hsplit).symm n, by simpa only [Equiv.apply_symm_apply]⟩⟩

/-- The map `H₁ → H₂` induced by a section `φ : G ⧸ H₂ → G` of `QuotientGroup.mk`. -/
def mapOfSection (H₁ : Subgroup G) {H₂ : Subgroup G} (φ : G ⧸ H₂ → G)
    (hφ : LeftInverse (QuotientGroup.mk : G → G ⧸ H₂) φ) (n : H₁) : H₂ :=
  ⟨(n : G)⁻¹ * φ (QuotientGroup.mk (n : G)),
    QuotientGroup.eq.mp (hφ (QuotientGroup.mk (n : G))).symm⟩
@[simp, grind =] theorem coe_mapOfSection (H₁ : Subgroup G) {H₂ : Subgroup G} (φ : G ⧸ H₂ → G)
    (hφ : LeftInverse (QuotientGroup.mk : G → G ⧸ H₂) φ) (n : H₁) :
    (mapOfSection H₁ φ hφ n : G) = (n : G)⁻¹ * φ (QuotientGroup.mk (n : G)) := by rw [mapOfSection]
theorem mul_mapOfSection_eq (H₁ : Subgroup G) {H₂ : Subgroup G} (φ : G ⧸ H₂ → G)
    (hφ : LeftInverse (QuotientGroup.mk : G → G ⧸ H₂) φ) (n : H₁) :
    (n : G) * (mapOfSection H₁ φ hφ n : G) = φ (QuotientGroup.mk (n : G)) := by
  rw [coe_mapOfSection, mul_inv_cancel_left]
theorem sectionOfMap_mapOfSection (hsplit : IsGroupSplitting H₁ H₂) (φ : G ⧸ H₂ → G)
    (hφ : LeftInverse (QuotientGroup.mk : G → G ⧸ H₂) φ) :
    sectionOfMap hsplit (mapOfSection H₁ φ hφ) = φ := by
  funext q; rw [sectionOfMap_apply, mul_mapOfSection_eq]
  simpa only [splitQuotientEquiv_symm_apply] using
    congrArg φ ((splitQuotientEquiv hsplit).symm_apply_apply q)
theorem mapOfSection_sectionOfMap (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂) :
    mapOfSection H₁ (sectionOfMap hsplit ψ) (leftInverse_sectionOfMap hsplit ψ) = ψ := by
  funext n; apply Subtype.ext
  have hsub : splitProjLeftSub hsplit (n : G) = n :=
    Subtype.ext (by rw [coe_splitProjLeftSub, splitProjLeft_of_mem_left hsplit n.2])
  rw [coe_mapOfSection, sectionOfMap_mk, splitProjLeft_of_mem_left hsplit n.2, hsub,
    inv_mul_cancel_left]
theorem intrinsicGraph_mapOfSection_eq_range (hsplit : IsGroupSplitting H₁ H₂) (φ : G ⧸ H₂ → G)
    (hφ : LeftInverse (QuotientGroup.mk : G → G ⧸ H₂) φ) :
    intrinsicGraph (mapOfSection H₁ φ hφ) = Set.range φ := by
  rw [← range_sectionOfMap_eq_intrinsicGraph hsplit, sectionOfMap_mapOfSection]

/-- For any group splitting `G = H₁ · H₂` and `g, g₀ : G`, `gH₂ ∩ g₀H₁` is a singleton. -/
theorem coset_inter_coset_eq_singleton (hsplit : IsGroupSplitting H₁ H₂) (g g₀ : G) :
    (g * ·) '' (H₂ : Set G) ∩ (g₀ * ·) '' (H₁ : Set G) =
      {g₀ * splitProjLeft hsplit (g₀⁻¹ * g)} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h2, h1⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨mem_coset_mul_splitProjLeft hsplit g₀ g,
    splitProjLeft hsplit (g₀⁻¹ * g), splitProjLeft_mem hsplit _, rfl⟩⟩
  simp only [Set.mem_image, SetLike.mem_coe] at h1 h2
  obtain ⟨h₂, hh₂, hx₂⟩ := h2; obtain ⟨h₁, hh₁, hx₁⟩ := h1
  have hfac : g₀⁻¹ * g = h₁ * h₂⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hx₁, ← hx₂, mul_inv_cancel_right]
  rw [← hx₁, (splitProj_unique hsplit hh₁ (H₂.inv_mem hh₂) hfac).1]

/-- The standard section `G ⧸ H₂ → G` through `g₀ : G`, with range `(g₀ * ·) '' H₁`. -/
noncomputable def standardSection (hsplit : IsGroupSplitting H₁ H₂) (g₀ : G) : G ⧸ H₂ → G :=
  leftTranslateSection g₀ fun q ↦ (splitQuotientEquiv hsplit q : G)
theorem standardSection_def (hsplit : IsGroupSplitting H₁ H₂) (g₀ : G) :
    standardSection hsplit g₀ =
      leftTranslateSection g₀ fun q ↦ (splitQuotientEquiv hsplit q : G) := by
  funext q; rw [standardSection]
@[simp, grind =] theorem standardSection_apply (hsplit : IsGroupSplitting H₁ H₂) (g₀ : G)
    (q : G ⧸ H₂) :
    standardSection hsplit g₀ q = g₀ * (splitQuotientEquiv hsplit (g₀⁻¹ • q) : G) := by
  rw [standardSection, leftTranslateSection_apply]
theorem standardSection_mk (hsplit : IsGroupSplitting H₁ H₂) (g₀ g : G) :
    standardSection hsplit g₀ (QuotientGroup.mk g) = g₀ * splitProjLeft hsplit (g₀⁻¹ * g) := by
  rw [standardSection_def, leftTranslateSection_mk, splitQuotientEquiv_mk, coe_splitProjLeftSub]
theorem standardSection_mk_self (hsplit : IsGroupSplitting H₁ H₂) (g₀ : G) :
    standardSection hsplit g₀ (QuotientGroup.mk g₀) = g₀ := by
  rw [standardSection_mk, inv_mul_cancel, splitProjLeft_one, mul_one]
theorem leftInverse_standardSection (hsplit : IsGroupSplitting H₁ H₂) (g₀ : G) :
    LeftInverse (QuotientGroup.mk : G → G ⧸ H₂) (standardSection hsplit g₀) := by
  rw [standardSection_def]
  exact leftInverse_leftTranslateSection g₀ fun q ↦ by
    simpa only [splitQuotientEquiv_symm_apply] using (splitQuotientEquiv hsplit).symm_apply_apply q
theorem range_standardSection (hsplit : IsGroupSplitting H₁ H₂) (g₀ : G) :
    Set.range (standardSection hsplit g₀) = (g₀ * ·) '' (H₁ : Set G) := by
  rw [standardSection_def, range_leftTranslateSection]; congr 1; ext x
  simp only [Set.mem_range, SetLike.mem_coe]
  exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ (splitQuotientEquiv hsplit q).2,
    fun hx ↦ ⟨(splitQuotientEquiv hsplit).symm ⟨x, hx⟩, by rw [Equiv.apply_symm_apply]⟩⟩
theorem mem_range_standardSection_self (hsplit : IsGroupSplitting H₁ H₂) (g₀ : G) :
    g₀ ∈ Set.range (standardSection hsplit g₀) :=
  ⟨QuotientGroup.mk g₀, standardSection_mk_self hsplit g₀⟩
theorem coset_inter_coset_eq_singleton_standardSection (hsplit : IsGroupSplitting H₁ H₂)
    (g g₀ : G) : (g * ·) '' (H₂ : Set G) ∩ (g₀ * ·) '' (H₁ : Set G) =
      {standardSection hsplit g₀ (QuotientGroup.mk g)} := by
  rw [coset_inter_coset_eq_singleton, standardSection_mk]

/-- The partial intrinsic graph `{n * ψ n | n ∈ U}` of a partial map `ψ : U → H₂`. -/
def partialIntrinsicGraph {U : Set H₁} (ψ : U → H₂) : Set G :=
  Set.range fun n : U ↦ ((n : H₁) : G) * (ψ n : G)
theorem partialIntrinsicGraph_def {U : Set H₁} (ψ : U → H₂) :
    partialIntrinsicGraph ψ = Set.range fun n : U ↦ ((n : H₁) : G) * (ψ n : G) := by
  rw [partialIntrinsicGraph]
@[simp, grind =] theorem mem_partialIntrinsicGraph_iff {U : Set H₁} {ψ : U → H₂} {x : G} :
    x ∈ partialIntrinsicGraph ψ ↔ ∃ n : U, ((n : H₁) : G) * (ψ n : G) = x := Iff.rfl
theorem partialIntrinsicGraph_restrict_eq {ψ : H₁ → H₂} {S : Set G}
    (hS : S ⊆ intrinsicGraph ψ) :
    partialIntrinsicGraph (fun n : {n : H₁ | (n : G) * (ψ n : G) ∈ S} ↦ ψ n.1) = S := by
  ext x; simp only [mem_partialIntrinsicGraph_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ n.2, fun hx ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hS hx; exact ⟨⟨n, hx⟩, rfl⟩

/-- Partial section of `restrictProj QuotientGroup.mk` induced by `ψ : U → H₂`. -/
noncomputable def partialSectionOfMap (hsplit : IsGroupSplitting H₁ H₂) {U : Set H₁} (ψ : U → H₂)
    (q : (splitQuotientEquiv hsplit) ⁻¹' U) :
    (QuotientGroup.mk : G → G ⧸ H₂) ⁻¹' ((splitQuotientEquiv hsplit) ⁻¹' U) :=
  ⟨(splitQuotientEquiv hsplit q.1 : G) * (ψ ⟨splitQuotientEquiv hsplit q.1, q.2⟩ : G), by
    change (QuotientGroup.mk : G → G ⧸ H₂) _ ∈ (splitQuotientEquiv hsplit) ⁻¹' U
    rw [mk_splitQuotientEquiv_mul hsplit q.1 (ψ _).2]; exact q.2⟩
@[simp, grind =] theorem coe_partialSectionOfMap (hsplit : IsGroupSplitting H₁ H₂) {U : Set H₁}
    (ψ : U → H₂) (q : (splitQuotientEquiv hsplit) ⁻¹' U) :
    (partialSectionOfMap hsplit ψ q : G) =
      (splitQuotientEquiv hsplit q.1 : G) * (ψ ⟨splitQuotientEquiv hsplit q.1, q.2⟩ : G) := by
  rw [partialSectionOfMap]
theorem leftInverse_partialSectionOfMap (hsplit : IsGroupSplitting H₁ H₂) {U : Set H₁}
    (ψ : U → H₂) :
    LeftInverse (restrictProj (QuotientGroup.mk : G → G ⧸ H₂) ((splitQuotientEquiv hsplit) ⁻¹' U))
      (partialSectionOfMap hsplit ψ) := fun q ↦ by
  apply Subtype.ext; rw [coe_restrictProj_apply, coe_partialSectionOfMap]
  exact mk_splitQuotientEquiv_mul hsplit q.1 (ψ _).2
theorem range_partialSectionOfMap_eq_partialIntrinsicGraph (hsplit : IsGroupSplitting H₁ H₂)
    {U : Set H₁} (ψ : U → H₂) :
    Set.range (fun q ↦ (partialSectionOfMap hsplit ψ q : G)) = partialIntrinsicGraph ψ := by
  ext x; simp only [Set.mem_range, coe_partialSectionOfMap, mem_partialIntrinsicGraph_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨⟨splitQuotientEquiv hsplit q.1, q.2⟩, hq⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  refine ⟨⟨(splitQuotientEquiv hsplit).symm n.1, ?_⟩, by simpa only [Equiv.apply_symm_apply]⟩
  change splitQuotientEquiv hsplit ((splitQuotientEquiv hsplit).symm n.1) ∈ U
  rw [Equiv.apply_symm_apply]; exact n.2

/-- Partial map induced by a partial section `φ : Y' → QuotientGroup.mk ⁻¹' Y'`. -/
def partialMapOfSection (H₁ : Subgroup G) {H₂ : Subgroup G} {Y' : Set (G ⧸ H₂)}
    (φ : Y' → (QuotientGroup.mk : G → G ⧸ H₂) ⁻¹' Y')
    (hφ : LeftInverse (restrictProj (QuotientGroup.mk : G → G ⧸ H₂) Y') φ)
    (n : {n : H₁ | (QuotientGroup.mk : G → G ⧸ H₂) (n : G) ∈ Y'}) : H₂ :=
  ⟨(n.1 : G)⁻¹ * (φ ⟨QuotientGroup.mk (n.1 : G), n.2⟩ : G), QuotientGroup.eq.mp <| by
    have h := congrArg Subtype.val (hφ ⟨QuotientGroup.mk (n.1 : G), n.2⟩)
    rw [coe_restrictProj_apply] at h; exact h.symm⟩
@[simp, grind =] theorem coe_partialMapOfSection (H₁ : Subgroup G) {H₂ : Subgroup G}
    {Y' : Set (G ⧸ H₂)} (φ : Y' → (QuotientGroup.mk : G → G ⧸ H₂) ⁻¹' Y')
    (hφ : LeftInverse (restrictProj (QuotientGroup.mk : G → G ⧸ H₂) Y') φ)
    (n : {n : H₁ | (QuotientGroup.mk : G → G ⧸ H₂) (n : G) ∈ Y'}) :
    (partialMapOfSection H₁ φ hφ n : G) =
      (n.1 : G)⁻¹ * (φ ⟨QuotientGroup.mk (n.1 : G), n.2⟩ : G) := by rw [partialMapOfSection]
theorem partialIntrinsicGraph_partialMapOfSection_eq_range (hsplit : IsGroupSplitting H₁ H₂)
    {Y' : Set (G ⧸ H₂)} (φ : Y' → (QuotientGroup.mk : G → G ⧸ H₂) ⁻¹' Y')
    (hφ : LeftInverse (restrictProj (QuotientGroup.mk : G → G ⧸ H₂) Y') φ) :
    partialIntrinsicGraph (partialMapOfSection H₁ φ hφ) =
      Set.range (fun y : Y' ↦ (φ y : G)) := by
  ext x; simp only [mem_partialIntrinsicGraph_iff, coe_partialMapOfSection, mul_inv_cancel_left,
    Set.mem_range]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨⟨QuotientGroup.mk (n.1 : G), n.2⟩, hn⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  have hmk : (QuotientGroup.mk : G → G ⧸ H₂) (splitQuotientEquiv hsplit y.1 : G) = y.1 := by
    simpa only [splitQuotientEquiv_symm_apply] using
      (splitQuotientEquiv hsplit).symm_apply_apply y.1
  have hmem : (QuotientGroup.mk : G → G ⧸ H₂) (splitQuotientEquiv hsplit y.1 : G) ∈ Y' :=
    hmk.symm ▸ y.2
  refine ⟨⟨splitQuotientEquiv hsplit y.1, hmem⟩, ?_⟩
  simpa only [show (⟨QuotientGroup.mk (splitQuotientEquiv hsplit y.1 : G), hmem⟩ : Y') = y from
    Subtype.ext hmk] using hy

end MapSectionDuality

section FSSCCondition

variable {G : Type*} [Group G] [PseudoMetricSpace G] {H₁ H₂ : Subgroup G}

/-- FSSC intrinsic `K`-Lipschitz condition for `ψ : H₁ → H₂`. -/
def IsFSSCIntrinsicallyLipschitz (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂) (K : ℝ) : Prop :=
  0 < K ∧ ∀ x ∈ intrinsicGraph ψ, ∀ x' ∈ intrinsicGraph ψ,
    dist (1 : G) (splitProjRight hsplit (x⁻¹ * x')) ≤
      K * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x'))
theorem isFSSCIntrinsicallyLipschitz_def (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂) (K : ℝ) :
    IsFSSCIntrinsicallyLipschitz hsplit ψ K =
      (0 < K ∧ ∀ x ∈ intrinsicGraph ψ, ∀ x' ∈ intrinsicGraph ψ,
        dist (1 : G) (splitProjRight hsplit (x⁻¹ * x')) ≤
          K * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x'))) := by
  rw [IsFSSCIntrinsicallyLipschitz]
@[simp, grind =] theorem isFSSCIntrinsicallyLipschitz_iff {hsplit : IsGroupSplitting H₁ H₂}
    {ψ : H₁ → H₂} {K : ℝ} : IsFSSCIntrinsicallyLipschitz hsplit ψ K ↔
      0 < K ∧ ∀ x ∈ intrinsicGraph ψ, ∀ x' ∈ intrinsicGraph ψ,
        dist (1 : G) (splitProjRight hsplit (x⁻¹ * x')) ≤
          K * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x')) := Iff.rfl
theorem IsFSSCIntrinsicallyLipschitz.pos {hsplit : IsGroupSplitting H₁ H₂} {ψ : H₁ → H₂} {K : ℝ}
    (h : IsFSSCIntrinsicallyLipschitz hsplit ψ K) : 0 < K := h.1
theorem IsFSSCIntrinsicallyLipschitz.mono {hsplit : IsGroupSplitting H₁ H₂} {ψ : H₁ → H₂}
    {K K' : ℝ} (h : IsFSSCIntrinsicallyLipschitz hsplit ψ K) (hK : K ≤ K') :
    IsFSSCIntrinsicallyLipschitz hsplit ψ K' :=
  ⟨h.1.trans_le hK, fun x hx x' hx' ↦
    (h.2 x hx x' hx').trans (mul_le_mul_of_nonneg_right hK dist_nonneg)⟩

/-- Pointwise FSSC intrinsic `K`-Lipschitz condition for `ψ : H₁ → H₂` at `h₁ : H₁`. -/
def IsFSSCIntrinsicallyLipschitzAt (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂) (h₁ : H₁)
    (K : ℝ) : Prop :=
  0 < K ∧ ∀ x' ∈ intrinsicGraph ψ,
    dist (1 : G) (splitProjRight hsplit (((h₁ : G) * (ψ h₁ : G))⁻¹ * x')) ≤
      K * dist (1 : G) (splitProjLeft hsplit (((h₁ : G) * (ψ h₁ : G))⁻¹ * x'))
theorem isFSSCIntrinsicallyLipschitzAt_def (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂)
    (h₁ : H₁) (K : ℝ) : IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ K =
      (0 < K ∧ ∀ x' ∈ intrinsicGraph ψ,
        dist (1 : G) (splitProjRight hsplit (((h₁ : G) * (ψ h₁ : G))⁻¹ * x')) ≤
          K * dist (1 : G) (splitProjLeft hsplit (((h₁ : G) * (ψ h₁ : G))⁻¹ * x'))) := by
  rw [IsFSSCIntrinsicallyLipschitzAt]
@[simp, grind =] theorem isFSSCIntrinsicallyLipschitzAt_iff {hsplit : IsGroupSplitting H₁ H₂}
    {ψ : H₁ → H₂} {h₁ : H₁} {K : ℝ} : IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ K ↔
      0 < K ∧ ∀ x' ∈ intrinsicGraph ψ,
        dist (1 : G) (splitProjRight hsplit (((h₁ : G) * (ψ h₁ : G))⁻¹ * x')) ≤
          K * dist (1 : G) (splitProjLeft hsplit (((h₁ : G) * (ψ h₁ : G))⁻¹ * x')) := Iff.rfl
theorem IsFSSCIntrinsicallyLipschitzAt.pos {hsplit : IsGroupSplitting H₁ H₂} {ψ : H₁ → H₂}
    {h₁ : H₁} {K : ℝ} (h : IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ K) : 0 < K := h.1
theorem IsFSSCIntrinsicallyLipschitzAt.mono {hsplit : IsGroupSplitting H₁ H₂} {ψ : H₁ → H₂}
    {h₁ : H₁} {K K' : ℝ} (h : IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ K) (hK : K ≤ K') :
    IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ K' :=
  ⟨h.1.trans_le hK, fun x' hx' ↦
    (h.2 x' hx').trans (mul_le_mul_of_nonneg_right hK dist_nonneg)⟩
theorem isFSSCIntrinsicallyLipschitz_iff_forall_at {hsplit : IsGroupSplitting H₁ H₂}
    {ψ : H₁ → H₂} {K : ℝ} : IsFSSCIntrinsicallyLipschitz hsplit ψ K ↔
      ∀ h₁ : H₁, IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ K :=
  ⟨fun h h₁ ↦ ⟨h.1, fun x' hx' ↦ h.2 _ ⟨h₁, rfl⟩ x' hx'⟩,
    fun h ↦ ⟨(h 1).1, by rintro _ ⟨h₁, rfl⟩ x' hx'; exact (h h₁).2 x' hx'⟩⟩

/-- Intrinsic `L`-Lipschitzness of `φ : G ⧸ H₂ → G` with respect to the standard sections. -/
def IsIntrinsicallyLipschitzWrtStandard (hsplit : IsGroupSplitting H₁ H₂) (φ : G ⧸ H₂ → G)
    (L : ℝ) : Prop :=
  ∀ g₀ ∈ Set.range φ,
    IsIntrinsicallyLipschitzWrt (QuotientGroup.mk : G → G ⧸ H₂) φ (standardSection hsplit g₀) g₀ L
theorem isIntrinsicallyLipschitzWrtStandard_def (hsplit : IsGroupSplitting H₁ H₂)
    (φ : G ⧸ H₂ → G) (L : ℝ) : IsIntrinsicallyLipschitzWrtStandard hsplit φ L =
      ∀ g₀ ∈ Set.range φ, IsIntrinsicallyLipschitzWrt (QuotientGroup.mk : G → G ⧸ H₂) φ
        (standardSection hsplit g₀) g₀ L := by rw [IsIntrinsicallyLipschitzWrtStandard]
@[simp, grind =] theorem isIntrinsicallyLipschitzWrtStandard_iff {hsplit : IsGroupSplitting H₁ H₂}
    {φ : G ⧸ H₂ → G} {L : ℝ} : IsIntrinsicallyLipschitzWrtStandard hsplit φ L ↔
      ∀ g₀ ∈ Set.range φ, IsIntrinsicallyLipschitzWrt (QuotientGroup.mk : G → G ⧸ H₂) φ
        (standardSection hsplit g₀) g₀ L := Iff.rfl
theorem isIntrinsicallyLipschitzWrtStandard_iff_dist {hsplit : IsGroupSplitting H₁ H₂}
    {φ : G ⧸ H₂ → G} {L : ℝ} :
    IsIntrinsicallyLipschitzWrtStandard hsplit φ L ↔
      LeftInverse (QuotientGroup.mk : G → G ⧸ H₂) φ ∧ 1 ≤ L ∧
        ∀ g ∈ Set.range φ, ∀ g₀ ∈ Set.range φ,
          dist g (g₀ * splitProjLeft hsplit (g₀⁻¹ * g)) ≤
            L * dist g₀ (g₀ * splitProjLeft hsplit (g₀⁻¹ * g)) := by
  rw [isIntrinsicallyLipschitzWrtStandard_iff]; constructor
  · intro h
    have h0 := isIntrinsicallyLipschitzWrt_iff_mem_range.mp (h _ ⟨QuotientGroup.mk 1, rfl⟩)
    refine ⟨h0.1, h0.2.2.1, ?_⟩; rintro g ⟨q, rfl⟩ g₀ hg₀
    obtain ⟨_, _, _, y₀, _, hy₀, hdist⟩ := isIntrinsicallyLipschitzWrt_iff_mem_range.mp (h g₀ hg₀)
    have hst : standardSection hsplit g₀ q = g₀ * splitProjLeft hsplit (g₀⁻¹ * φ q) := by
      nth_rw 1 [← h0.1 q]; rw [standardSection_mk]
    have hq := hdist q; rw [← hy₀, hst] at hq; exact hq
  · rintro ⟨hφ, hL, hdist⟩ g₀ ⟨q₀, rfl⟩
    rw [isIntrinsicallyLipschitzWrt_iff_mem_range]
    have hself : standardSection hsplit (φ q₀) q₀ = φ q₀ := by
      simpa only [hφ q₀] using standardSection_mk_self hsplit (φ q₀)
    refine ⟨hφ, leftInverse_standardSection hsplit (φ q₀), hL, q₀, rfl, hself.symm, fun q ↦ ?_⟩
    have hst : standardSection hsplit (φ q₀) q = φ q₀ * splitProjLeft hsplit ((φ q₀)⁻¹ * φ q) := by
      nth_rw 1 [← hφ q]; rw [standardSection_mk]
    rw [hself, hst]; exact hdist (φ q) ⟨q, rfl⟩ (φ q₀) ⟨q₀, rfl⟩

/-- Partial FSSC intrinsic `K`-Lipschitz condition for `ψ : U → H₂` (`U : Set H₁`). -/
def IsPartialFSSCIntrinsicallyLipschitz (hsplit : IsGroupSplitting H₁ H₂) {U : Set H₁}
    (ψ : U → H₂) (K : ℝ) : Prop :=
  0 < K ∧ ∀ x ∈ partialIntrinsicGraph ψ, ∀ x' ∈ partialIntrinsicGraph ψ,
    dist (1 : G) (splitProjRight hsplit (x⁻¹ * x')) ≤
      K * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x'))
theorem isPartialFSSCIntrinsicallyLipschitz_def (hsplit : IsGroupSplitting H₁ H₂) {U : Set H₁}
    (ψ : U → H₂) (K : ℝ) : IsPartialFSSCIntrinsicallyLipschitz hsplit ψ K =
      (0 < K ∧ ∀ x ∈ partialIntrinsicGraph ψ, ∀ x' ∈ partialIntrinsicGraph ψ,
        dist (1 : G) (splitProjRight hsplit (x⁻¹ * x')) ≤
          K * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x'))) := by
  rw [IsPartialFSSCIntrinsicallyLipschitz]
@[simp, grind =] theorem isPartialFSSCIntrinsicallyLipschitz_iff {hsplit : IsGroupSplitting H₁ H₂}
    {U : Set H₁} {ψ : U → H₂} {K : ℝ} : IsPartialFSSCIntrinsicallyLipschitz hsplit ψ K ↔
      0 < K ∧ ∀ x ∈ partialIntrinsicGraph ψ, ∀ x' ∈ partialIntrinsicGraph ψ,
        dist (1 : G) (splitProjRight hsplit (x⁻¹ * x')) ≤
          K * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x')) := Iff.rfl
theorem IsPartialFSSCIntrinsicallyLipschitz.pos {hsplit : IsGroupSplitting H₁ H₂} {U : Set H₁}
    {ψ : U → H₂} {K : ℝ} (h : IsPartialFSSCIntrinsicallyLipschitz hsplit ψ K) : 0 < K := h.1
theorem IsPartialFSSCIntrinsicallyLipschitz.mono {hsplit : IsGroupSplitting H₁ H₂} {U : Set H₁}
    {ψ : U → H₂} {K K' : ℝ} (h : IsPartialFSSCIntrinsicallyLipschitz hsplit ψ K) (hK : K ≤ K') :
    IsPartialFSSCIntrinsicallyLipschitz hsplit ψ K' :=
  ⟨h.1.trans_le hK, fun x hx x' hx' ↦
    (h.2 x hx x' hx').trans (mul_le_mul_of_nonneg_right hK dist_nonneg)⟩
theorem IsFSSCIntrinsicallyLipschitz.restrict {hsplit : IsGroupSplitting H₁ H₂} {ψ : H₁ → H₂}
    {K : ℝ} (hψ : IsFSSCIntrinsicallyLipschitz hsplit ψ K) (U : Set H₁) :
    IsPartialFSSCIntrinsicallyLipschitz hsplit (fun n : U ↦ ψ n.1) K :=
  ⟨hψ.1, fun _ ⟨n₁, hn₁⟩ _ ⟨n₂, hn₂⟩ ↦ hψ.2 _ ⟨n₁.1, hn₁⟩ _ ⟨n₂.1, hn₂⟩⟩

end FSSCCondition

/-! ### Section 6.5: Quotient Metric `d_{G/N}`, Proposition `propEQUIVprop`, and Corollary -/

section QuotientMetric

variable {G : Type*} [Group G]

theorem normal_leftCoset_eq_rightCoset (N : Subgroup G) [hN : N.Normal] (g : G) :
    (g * ·) '' (N : Set G) = (· * g) '' (N : Set G) := by
  ext x; simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨n, hn, hx⟩ ↦ ⟨g * n * g⁻¹, hN.conj_mem n hn g, by rw [← hx]; group⟩,
    fun ⟨n, hn, hx⟩ ↦ ⟨g⁻¹ * n * g, by simpa only [inv_inv] using hN.conj_mem n hn g⁻¹,
      by rw [← hx]; group⟩⟩
theorem preimage_splitProjRightSub_singleton {N H : Subgroup G} (hsplit : IsGroupSplitting N H)
    (h : H) : (splitProjRightSub hsplit) ⁻¹' {h} = (· * (h : G)) '' (N : Set G) := by
  ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe,
    Subtype.ext_iff, coe_splitProjRightSub]
  exact ⟨fun hg ↦ ⟨splitProjLeft hsplit g, splitProjLeft_mem hsplit g,
      by rw [← hg, splitProjLeft_mul_splitProjRight]⟩,
    fun ⟨n, hn, hg⟩ ↦ (splitProj_unique hsplit hn h.2 hg.symm).2⟩
theorem preimage_splitProjRightSub_singleton_normal {N H : Subgroup G} [N.Normal]
    (hsplit : IsGroupSplitting N H) (h : H) :
    (splitProjRightSub hsplit) ⁻¹' {h} = ((h : G) * ·) '' (N : Set G) := by
  rw [preimage_splitProjRightSub_singleton, normal_leftCoset_eq_rightCoset]

end QuotientMetric

section QuotientNormalDist

variable {G : Type*} [Group G] [PseudoMetricSpace G]

private lemma infDist_mul_left_rightCoset (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (N : Subgroup G) {n : G} (hn : n ∈ N) (x g : G) :
    infDist (n * x) ((· * g) '' (N : Set G)) = infDist x ((· * g) '' (N : Set G)) := by
  have himg : (n * ·) '' ((· * g) '' (N : Set G)) = (· * g) '' (N : Set G) := by
    ext y; simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨fun ⟨_, ⟨m, hm, rfl⟩, hy⟩ ↦ ⟨n * m, N.mul_mem hn hm, by rw [← hy, mul_assoc]⟩,
      fun ⟨m, hm, hy⟩ ↦ ⟨(n⁻¹ * m) * g, ⟨n⁻¹ * m, N.mul_mem (N.inv_mem hn) hm, rfl⟩,
        by rw [← hy, ← mul_assoc, mul_inv_cancel_left]⟩⟩
  nth_rw 1 [← himg]; exact infDist_mul_left_image hd n x _

private lemma infDist_rightCoset_le_comm (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (N : Subgroup G) (x y : G) :
    infDist x ((· * y) '' (N : Set G)) ≤ infDist y ((· * x) '' (N : Set G)) := by
  have hne : ((· * x) '' (N : Set G)).Nonempty := ⟨x, 1, N.one_mem, one_mul x⟩
  refine (Metric.le_infDist hne).mpr ?_; rintro _ ⟨n, hn, rfl⟩
  have hmem : n⁻¹ * y ∈ (· * y) '' (N : Set G) := ⟨n⁻¹, N.inv_mem hn, rfl⟩
  refine (infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [← dist_mul_left_eq hd n x (n⁻¹ * y), ← mul_assoc, mul_inv_cancel, one_mul, dist_comm]

private lemma infDist_rightCoset_triangle (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (N : Subgroup G) (x y z : G) :
    infDist x ((· * z) '' (N : Set G)) ≤
      infDist x ((· * y) '' (N : Set G)) + infDist y ((· * z) '' (N : Set G)) := by
  have hne₁ : ((· * y) '' (N : Set G)).Nonempty := ⟨y, 1, N.one_mem, one_mul y⟩
  have hne₂ : ((· * z) '' (N : Set G)).Nonempty := ⟨z, 1, N.one_mem, one_mul z⟩
  rw [← sub_le_iff_le_add]; refine (Metric.le_infDist hne₁).mpr ?_; rintro _ ⟨n₁, hn₁, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine (Metric.le_infDist hne₂).mpr ?_; rintro _ ⟨n₂, hn₂, rfl⟩; rw [sub_le_iff_le_add']
  calc
    infDist x ((· * z) '' (N : Set G)) = infDist (n₁⁻¹ * x) ((· * z) '' (N : Set G)) :=
      (infDist_mul_left_rightCoset hd N (N.inv_mem hn₁) x z).symm
    _ ≤ dist (n₁⁻¹ * x) (n₂ * z) := infDist_le_dist_of_mem ⟨n₂, hn₂, rfl⟩
    _ ≤ dist (n₁⁻¹ * x) y + dist y (n₂ * z) := dist_triangle _ _ _
    _ = dist x (n₁ * y) + dist y (n₂ * z) := by
      rw [← dist_mul_left_eq hd n₁ (n₁⁻¹ * x) y, mul_inv_cancel_left]

/-- The quotient distance `d_{G/N}` transferred to `H` via `h₁, h₂ ↦ infDist h₁ (h₂ * N)`. -/
noncomputable def quotientNormalDist (N : Subgroup G) {H : Subgroup G} (h₁ h₂ : H) : ℝ :=
  infDist (h₁ : G) (((h₂ : G) * ·) '' (N : Set G))
theorem quotientNormalDist_def (N : Subgroup G) {H : Subgroup G} (h₁ h₂ : H) :
    quotientNormalDist N h₁ h₂ = infDist (h₁ : G) (((h₂ : G) * ·) '' (N : Set G)) := by
  rw [quotientNormalDist]
theorem quotientNormalDist_eq_infDist_rightCoset (N : Subgroup G) [N.Normal] {H : Subgroup G}
    (h₁ h₂ : H) : quotientNormalDist N h₁ h₂ = infDist (h₁ : G) ((· * (h₂ : G)) '' (N : Set G)) :=
  by rw [quotientNormalDist_def, normal_leftCoset_eq_rightCoset]
theorem quotientNormalDist_eq_infDist_preimage {N H : Subgroup G} [N.Normal]
    (hsplit : IsGroupSplitting N H) (h₁ h₂ : H) :
    quotientNormalDist N h₁ h₂ = infDist (h₁ : G) ((splitProjRightSub hsplit) ⁻¹' {h₂}) := by
  rw [quotientNormalDist_def, preimage_splitProjRightSub_singleton_normal]
theorem quotientNormalDist_eq_infDist_of_proj_eq (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    {N H : Subgroup G} [N.Normal] (hsplit : IsGroupSplitting N H) {p : G} (h₂ : H) :
    infDist p ((splitProjRightSub hsplit) ⁻¹' {h₂}) =
      quotientNormalDist N (splitProjRightSub hsplit p) h₂ := by
  rw [preimage_splitProjRightSub_singleton, quotientNormalDist_eq_infDist_rightCoset,
    coe_splitProjRightSub]
  nth_rw 1 [← splitProjLeft_mul_splitProjRight hsplit p]
  exact infDist_mul_left_rightCoset hd N (splitProjLeft_mem hsplit p) _ _
theorem quotientNormalDist_le_dist (N : Subgroup G) {H : Subgroup G} (h₁ h₂ : H) :
    quotientNormalDist N h₁ h₂ ≤ dist (h₁ : G) (h₂ : G) :=
  infDist_le_dist_of_mem ⟨1, N.one_mem, mul_one (h₂ : G)⟩
@[simp] theorem quotientNormalDist_self (N : Subgroup G) {H : Subgroup G} (h : H) :
    quotientNormalDist N h h = 0 :=
  le_antisymm ((quotientNormalDist_le_dist N h h).trans_eq (dist_self _)) infDist_nonneg
theorem quotientNormalDist_comm (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (N : Subgroup G) [N.Normal] {H : Subgroup G} (h₁ h₂ : H) :
    quotientNormalDist N h₁ h₂ = quotientNormalDist N h₂ h₁ := by
  rw [quotientNormalDist_eq_infDist_rightCoset, quotientNormalDist_eq_infDist_rightCoset]
  exact le_antisymm (infDist_rightCoset_le_comm hd N _ _) (infDist_rightCoset_le_comm hd N _ _)
theorem quotientNormalDist_triangle (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (N : Subgroup G) [N.Normal] {H : Subgroup G} (h₁ h₂ h₃ : H) :
    quotientNormalDist N h₁ h₃ ≤ quotientNormalDist N h₁ h₂ + quotientNormalDist N h₂ h₃ := by
  simp only [quotientNormalDist_eq_infDist_rightCoset]
  exact infDist_rightCoset_triangle hd N _ _ _

end QuotientNormalDist

section QuotientProper

variable {G : Type*} [Group G] [MetricSpace G]
variable {N H : Subgroup G}

/-- When `N` is boundedly compact (`ProperSpace N`), `infDist x (gN)` is attained at `g * n`. -/
theorem exists_dist_eq_infDist_coset (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (N : Subgroup G) [ProperSpace N] (x g : G) :
    ∃ n : N, dist x (g * (n : G)) = infDist x ((g * ·) '' (N : Set G)) := by
  let f : N → ℝ := fun n ↦ dist x (g * (n : G))
  have hf_cont : Continuous f := continuous_const.dist
    ((isometry_iff_dist_eq.mpr (dist_mul_left_eq hd g)).continuous.comp continuous_subtype_val)
  let r : ℝ := 2 * dist x g
  have h1_mem : (1 : N) ∈ Metric.closedBall (1 : N) r :=
    Metric.mem_closedBall_self (by dsimp [r]; positivity)
  obtain ⟨n₀, _, hn₀_min⟩ :=
    (isCompact_closedBall (1 : N) r).exists_isMinOn ⟨1, h1_mem⟩ hf_cont.continuousOn
  have hmin : ∀ n : N, f n₀ ≤ f n := fun n ↦ by
    by_cases hn : n ∈ Metric.closedBall (1 : N) r
    · exact hn₀_min hn
    · rw [Metric.mem_closedBall, not_le] at hn
      have hdn : dist n (1 : N) = dist (g * (n : G)) g := by
        change dist (n : G) 1 = _; rw [← dist_mul_left_eq hd g (n : G) 1, mul_one]
      have htri : dist (g * (n : G)) g ≤ f n + dist x g := by
        simpa only [f, dist_comm x (g * (n : G))] using dist_triangle (g * (n : G)) x g
      have h0 : f n₀ ≤ dist x g := by
        have h0' : f n₀ ≤ f 1 := hn₀_min h1_mem
        simpa only [f, OneMemClass.coe_one, mul_one] using h0'
      dsimp [r] at hn; linarith
  have hne : ((g * ·) '' (N : Set G)).Nonempty := ⟨g, 1, N.one_mem, mul_one g⟩
  refine ⟨n₀, le_antisymm ?_ (infDist_le_dist_of_mem ⟨(n₀ : G), n₀.2, rfl⟩)⟩
  refine (Metric.le_infDist hne).mpr ?_; rintro _ ⟨m, hm, rfl⟩; exact hmin ⟨m, hm⟩

theorem exists_dist_eq_quotientNormalDist (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    [hN : N.Normal] [ProperSpace N] (hsplit : IsGroupSplitting N H) (h₁ h₂ : H) :
    ∃ p q : G, splitProjRightSub hsplit p = h₁ ∧ splitProjRightSub hsplit q = h₂ ∧
      dist p q = quotientNormalDist N h₁ h₂ := by
  obtain ⟨n₀, hn₀⟩ := exists_dist_eq_infDist_coset hd N (h₁ : G) (h₂ : G)
  refine ⟨(h₁ : G), (h₂ : G) * (n₀ : G),
    Subtype.ext (by rw [coe_splitProjRightSub, splitProjRight_of_mem_right hsplit h₁.2]), ?_, hn₀⟩
  apply Subtype.ext; rw [coe_splitProjRightSub]
  exact (splitProj_unique hsplit (hN.conj_mem (n₀ : G) n₀.2 (h₂ : G)) h₂.2 (by group)).2

theorem eq_of_quotientNormalDist_eq_zero (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    [ProperSpace N] (hsplit : IsGroupSplitting N H) {h₁ h₂ : H}
    (h0 : quotientNormalDist N h₁ h₂ = 0) : h₁ = h₂ := by
  obtain ⟨n₀, hn₀⟩ := exists_dist_eq_infDist_coset hd N (h₁ : G) (h₂ : G)
  have heq : (h₁ : G) = (h₂ : G) * (n₀ : G) := dist_eq_zero.mp (hn₀.trans h0)
  have hmem : (h₂ : G)⁻¹ * (h₁ : G) ∈ N ⊓ H :=
    ⟨by rw [heq, inv_mul_cancel_left]; exact n₀.2, H.mul_mem (H.inv_mem h₂.2) h₁.2⟩
  rw [(isGroupSplitting_iff.mp hsplit).2, Subgroup.mem_bot] at hmem
  exact Subtype.ext (inv_mul_eq_one.mp hmem).symm

/-- The quotient metric space `(H, d_{G/N})` induced by `G ⧸ N` when `N` is normal and proper. -/
@[instance_reducible]
noncomputable def quotientNormalMetricSpace (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    [N.Normal] [ProperSpace N] (hsplit : IsGroupSplitting N H) : MetricSpace H where
  dist := quotientNormalDist N
  dist_self := quotientNormalDist_self N
  dist_comm := quotientNormalDist_comm hd N
  dist_triangle := quotientNormalDist_triangle hd N
  eq_of_dist_eq_zero h := eq_of_quotientNormalDist_eq_zero hd hsplit h
@[simp] theorem quotientNormalMetricSpace_dist (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    [N.Normal] [ProperSpace N] (hsplit : IsGroupSplitting N H) (h₁ h₂ : H) :
    @dist H (quotientNormalMetricSpace hd hsplit).toDist h₁ h₂ = quotientNormalDist N h₁ h₂ := by
  rw [quotientNormalMetricSpace]; rfl

/-- `splitProjRightSub : G → H` is a `1`-Lipschitz quotient (submetry) onto `(H, d_{G/N})`. -/
theorem isLipschitzQuotientWith_splitProjRightSub_quotientNormal
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) [N.Normal] [ProperSpace N]
    (hsplit : IsGroupSplitting N H) :
    @IsLipschitzQuotientWith G H _ (quotientNormalMetricSpace hd hsplit).toPseudoMetricSpace 1
      (splitProjRightSub hsplit) := by
  let pm := (quotientNormalMetricSpace hd hsplit).toPseudoMetricSpace
  rw [@isLipschitzQuotientWith_iff G H _ pm]
  refine ⟨le_rfl, fun g r hr ↦ ⟨fun h hh ↦ ?_, ?_⟩⟩
  · change quotientNormalDist N h (splitProjRightSub hsplit g) < ((1 : ℝ≥0) : ℝ)⁻¹ * r at hh
    rw [NNReal.coe_one, inv_one, one_mul, quotientNormalDist_comm hd N,
      ← quotientNormalDist_eq_infDist_of_proj_eq hd hsplit] at hh
    have hne : ((splitProjRightSub hsplit) ⁻¹' {h}).Nonempty :=
      ⟨(h : G), Subtype.ext (by rw [coe_splitProjRightSub, splitProjRight_of_mem_right hsplit h.2])⟩
    obtain ⟨p, hp_fib, hp_lt⟩ := (Metric.infDist_lt_iff hne).mp hh
    exact ⟨p, by rw [Metric.mem_ball, dist_comm]; exact hp_lt, hp_fib⟩
  · rintro _ ⟨p, hp, rfl⟩; rw [Metric.mem_ball] at hp
    change quotientNormalDist N (splitProjRightSub hsplit p) (splitProjRightSub hsplit g) <
      ((1 : ℝ≥0) : ℝ) * r
    rw [NNReal.coe_one, one_mul, ← quotientNormalDist_eq_infDist_of_proj_eq hd hsplit]
    exact (infDist_le_dist_of_mem (Set.mem_preimage.mpr rfl)).trans_lt hp

/-- Proposition (`propEQUIVprop`): `π_H : G → H` is `L`-Lipschitz iff
`dist h l ≤ L * d_{G/N}(h, l)` on `H`. -/
theorem splitProjRight_lipschitz_iff_dist_le_mul_quotientNormalDist
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) [N.Normal] [ProperSpace N]
    (hsplit : IsGroupSplitting N H) {L : ℝ} (hL : 0 ≤ L) :
    (∀ g p : G, dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ L * dist g p) ↔
      ∀ h l : H, dist (h : G) (l : G) ≤ L * quotientNormalDist N h l := by
  refine ⟨fun hLip h l ↦ ?_, fun hbound p q ↦ ?_⟩
  · obtain ⟨p, q, hp, hq, hdist⟩ := exists_dist_eq_quotientNormalDist hd hsplit h l
    have hp' : splitProjRight hsplit p = (h : G) := by
      simpa only [coe_splitProjRightSub] using congrArg Subtype.val hp
    have hq' : splitProjRight hsplit q = (l : G) := by
      simpa only [coe_splitProjRightSub] using congrArg Subtype.val hq
    rw [← hp', ← hq', ← hdist]; exact hLip p q
  · have h1 := hbound (splitProjRightSub hsplit p) (splitProjRightSub hsplit q)
    rw [coe_splitProjRightSub, coe_splitProjRightSub,
      ← quotientNormalDist_eq_infDist_of_proj_eq hd hsplit] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem rfl) hL)

theorem quotientNormalDist_bilipschitz_of_splitProjRight_lipschitz
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) [N.Normal] [ProperSpace N]
    (hsplit : IsGroupSplitting N H) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ g p : G, dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ L * dist g p)
    (h l : H) : L⁻¹ * dist (h : G) (l : G) ≤ quotientNormalDist N h l ∧
      quotientNormalDist N h l ≤ dist (h : G) (l : G) :=
  ⟨(inv_mul_le_iff₀ hL).mpr
      ((splitProjRight_lipschitz_iff_dist_le_mul_quotientNormalDist hd hsplit hL.le).mp hLip h l),
    quotientNormalDist_le_dist N h l⟩

/-- When `splitProjRight` is `L`-Lipschitz (`1 ≤ L`), `splitProjRightSub : G → H` is an
`L`-Lipschitz quotient onto `(H, dist|_H)`. -/
theorem isLipschitzQuotientWith_splitProjRightSub (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting N H) {L : ℝ} (hL : 1 ≤ L)
    (hLip : ∀ g p : G, dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ L * dist g p) :
    IsLipschitzQuotientWith L.toNNReal (splitProjRightSub hsplit) := by
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hL_coe : (L.toNNReal : ℝ) = L := Real.coe_toNNReal L hL_pos.le
  rw [isLipschitzQuotientWith_iff]
  refine ⟨by exact_mod_cast (show (1 : ℝ) ≤ (L.toNNReal : ℝ) by rwa [hL_coe]),
    fun g r hr ↦ ⟨fun h hh ↦ ?_, ?_⟩⟩
  · rw [Metric.mem_ball, hL_coe, Subtype.dist_eq, coe_splitProjRightSub] at hh
    have hlt : dist (h : G) (splitProjRight hsplit g) < r :=
      hh.trans_le (mul_le_of_le_one_left hr.le (inv_le_one_of_one_le₀ hL))
    refine ⟨splitProjLeft hsplit g * (h : G), ?_, Subtype.ext ?_⟩
    · rw [Metric.mem_ball]; nth_rw 2 [← splitProjLeft_mul_splitProjRight hsplit g]
      rw [dist_mul_left_eq hd]; exact hlt
    · rw [coe_splitProjRightSub]
      exact (splitProj_unique hsplit (splitProjLeft_mem hsplit g) h.2 rfl).2
  · rintro _ ⟨p, hp, rfl⟩; rw [Metric.mem_ball] at hp ⊢
    change dist (splitProjRightSub hsplit p : G) (splitProjRightSub hsplit g : G) <
      (L.toNNReal : ℝ) * r
    rw [coe_splitProjRightSub, coe_splitProjRightSub, hL_coe]
    exact (hLip p g).trans_lt (mul_lt_mul_of_pos_left hp hL_pos)

/-- Repaired Corollary (`propEQUIVprop.0`): when `splitProjRight` is Lipschitz, a section
`φ : H → G` of `splitProjRightSub` is intrinsically Lipschitz iff it is bi-Lipschitz. -/
theorem exists_isIntrinsicallyLipschitz_splitProjRightSub_iff_biLipschitzWith
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) (hsplit : IsGroupSplitting N H)
    (hLip : ∃ L > 0, ∀ g p : G,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ L * dist g p)
    {φ : H → G} (hφ : LeftInverse (splitProjRightSub hsplit) φ) :
    (∃ K, IsIntrinsicallyLipschitz (splitProjRightSub hsplit) φ K) ↔
      ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ φ := by
  obtain ⟨L, _, hL⟩ := hLip
  exact exists_isIntrinsicallyLipschitz_iff_exists_biLipschitzWith
    (isLipschitzQuotientWith_splitProjRightSub hd hsplit (le_max_left 1 L) fun g p ↦
      (hL g p).trans (mul_le_mul_of_nonneg_right (le_max_right 1 L) dist_nonneg)) hφ

end QuotientProper

/-! ### Section 6.6: Equivalences Between FSSC, Standard Sections, Cones, and `ideaCarnot` -/

section LinksAndEquivalences

variable {G : Type*} [Group G] [PseudoMetricSpace G]
variable {H₁ H₂ : Subgroup G}

private lemma dist_le_splitProjLeft_add_right (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (x x' : G) :
    dist x x' ≤ dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x')) +
      dist (1 : G) (splitProjRight hsplit (x⁻¹ * x')) := by
  rw [dist_eq_one_inv_mul hd, ← dist_eq_dist_one_splitProjRight hd hsplit (x⁻¹ * x'),
    dist_comm (x⁻¹ * x')]
  exact dist_triangle _ _ _

private lemma dist_splitProjRight_le_of_dist_le (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) {x x' : G}
    {K' : ℝ} (h : dist x x' ≤ K' * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x'))) :
    dist (1 : G) (splitProjRight hsplit (x⁻¹ * x')) ≤
      (K' + 1) * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x')) := by
  have h1 := dist_one_splitProjRight_le hd hsplit (x⁻¹ * x')
  rw [← dist_eq_one_inv_mul hd] at h1; linarith

private lemma splitProjLeft_le_mul_infDist (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) {k : ℝ} (hk : 1 ≤ k)
    (hπ₁ : IsLipschitzAtOne (splitProjLeft hsplit) k) :
    ∀ g : G, dist (1 : G) (splitProjLeft hsplit g) ≤ k * infDist 1 ((g * ·) '' (H₂ : Set G)) :=
  ((splitProjLeft_isLipschitzAtOne_tfae hd hsplit hk).out 2 3).mp hπ₁

private lemma infDist_one_inv_mul_coset (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (H₂ : Subgroup G) (x₁ x₂ : G) :
    infDist (1 : G) (((x₁⁻¹ * x₂) * ·) '' (H₂ : Set G)) =
      infDist x₁ ((x₂ * ·) '' (H₂ : Set G)) := by
  have himg : (x₁ * ·) '' (((x₁⁻¹ * x₂) * ·) '' (H₂ : Set G)) = (x₂ * ·) '' (H₂ : Set G) := by
    rw [← Set.image_comp]; congr 1; funext h; simp [mul_assoc]
  simpa only [mul_one, himg] using
    (infDist_mul_left_image hd x₁ 1 (((x₁⁻¹ * x₂) * ·) '' (H₂ : Set G))).symm

/-- Lemma (`propNEWequivNATALE`): forward, converse, equivalence, and pointwise forms. -/
theorem isFSSCIntrinsicallyLipschitz_dist_le (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    {hsplit : IsGroupSplitting H₁ H₂} {ψ : H₁ → H₂}
    {K : ℝ} (hψ : IsFSSCIntrinsicallyLipschitz hsplit ψ K) :
    ∀ x ∈ intrinsicGraph ψ, ∀ x' ∈ intrinsicGraph ψ,
      dist x x' ≤ (K + 1) * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x')) := fun x hx x' hx' ↦ by
  linarith [dist_le_splitProjLeft_add_right hd hsplit x x', hψ.2 x hx x' hx']
theorem isFSSCIntrinsicallyLipschitz_of_dist_le (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    {hsplit : IsGroupSplitting H₁ H₂} {ψ : H₁ → H₂}
    {K' : ℝ} (hK' : 0 < K') (h : ∀ x ∈ intrinsicGraph ψ, ∀ x' ∈ intrinsicGraph ψ,
      dist x x' ≤ K' * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x'))) :
    IsFSSCIntrinsicallyLipschitz hsplit ψ (K' + 1) :=
  ⟨by linarith, fun x hx x' hx' ↦ dist_splitProjRight_le_of_dist_le hd hsplit (h x hx x' hx')⟩
theorem isFSSCIntrinsicallyLipschitz_iff_dist_le_mul_splitProjLeft
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) (hsplit : IsGroupSplitting H₁ H₂)
    (ψ : H₁ → H₂) : (∃ K, IsFSSCIntrinsicallyLipschitz hsplit ψ K) ↔
      ∃ K' > 0, ∀ x ∈ intrinsicGraph ψ, ∀ x' ∈ intrinsicGraph ψ,
        dist x x' ≤ K' * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x')) :=
  ⟨fun ⟨K, hK⟩ ↦ ⟨K + 1, by linarith [hK.pos], isFSSCIntrinsicallyLipschitz_dist_le hd hK⟩,
    fun ⟨K', hK', h⟩ ↦ ⟨K' + 1, isFSSCIntrinsicallyLipschitz_of_dist_le hd hK' h⟩⟩
theorem isFSSCIntrinsicallyLipschitzAt_dist_le (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    {hsplit : IsGroupSplitting H₁ H₂} {ψ : H₁ → H₂}
    {h₁ : H₁} {K : ℝ} (hψ : IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ K) :
    ∀ x' ∈ intrinsicGraph ψ, dist ((h₁ : G) * (ψ h₁ : G)) x' ≤
      (K + 1) * dist (1 : G) (splitProjLeft hsplit (((h₁ : G) * (ψ h₁ : G))⁻¹ * x')) :=
  fun x' hx' ↦ by
    linarith [dist_le_splitProjLeft_add_right hd hsplit ((h₁ : G) * (ψ h₁ : G)) x', hψ.2 x' hx']
theorem isFSSCIntrinsicallyLipschitzAt_of_dist_le (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    {hsplit : IsGroupSplitting H₁ H₂} {ψ : H₁ → H₂}
    {h₁ : H₁} {K' : ℝ} (hK' : 0 < K') (h : ∀ x' ∈ intrinsicGraph ψ,
      dist ((h₁ : G) * (ψ h₁ : G)) x' ≤
        K' * dist (1 : G) (splitProjLeft hsplit (((h₁ : G) * (ψ h₁ : G))⁻¹ * x'))) :
    IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ (K' + 1) :=
  ⟨by linarith, fun x' hx' ↦ dist_splitProjRight_le_of_dist_le hd hsplit (h x' hx')⟩
theorem isFSSCIntrinsicallyLipschitzAt_iff_dist_le_mul_splitProjLeft
    (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (ψ : H₁ → H₂) (h₁ : H₁) :
    (∃ K, IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ K) ↔
      ∃ K' > 0, ∀ x' ∈ intrinsicGraph ψ, dist ((h₁ : G) * (ψ h₁ : G)) x' ≤
        K' * dist (1 : G) (splitProjLeft hsplit (((h₁ : G) * (ψ h₁ : G))⁻¹ * x')) :=
  ⟨fun ⟨K, hK⟩ ↦ ⟨K + 1, by linarith [hK.pos], isFSSCIntrinsicallyLipschitzAt_dist_le hd hK⟩,
    fun ⟨K', hK', h⟩ ↦ ⟨K' + 1, isFSSCIntrinsicallyLipschitzAt_of_dist_le hd hK' h⟩⟩

theorem dist_standardSection_eq_dist_splitProjRight (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (g g₀ : G) :
    dist g (g₀ * splitProjLeft hsplit (g₀⁻¹ * g)) =
      dist (1 : G) (splitProjRight hsplit (g₀⁻¹ * g)) := by
  rw [← dist_mul_left_eq hd g₀⁻¹ g (g₀ * splitProjLeft hsplit (g₀⁻¹ * g)), inv_mul_cancel_left]
  exact dist_eq_dist_one_splitProjRight hd hsplit (g₀⁻¹ * g)
theorem dist_self_standardSection_eq_dist_splitProjLeft
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) (hsplit : IsGroupSplitting H₁ H₂)
    (g g₀ : G) : dist g₀ (g₀ * splitProjLeft hsplit (g₀⁻¹ * g)) =
      dist (1 : G) (splitProjLeft hsplit (g₀⁻¹ * g)) := by
  simpa only [mul_one] using dist_mul_left_eq hd g₀ 1 (splitProjLeft hsplit (g₀⁻¹ * g))

/-- Generalized Proposition (`propNEWequivNATALE.2`). -/
theorem isFSSCIntrinsicallyLipschitz_iff_dist_standardSection
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) (hsplit : IsGroupSplitting H₁ H₂)
    (ψ : H₁ → H₂) : (∃ K, IsFSSCIntrinsicallyLipschitz hsplit ψ K) ↔
      ∃ L ≥ 1, ∀ x ∈ intrinsicGraph ψ, ∀ x' ∈ intrinsicGraph ψ,
        dist x (x' * splitProjLeft hsplit (x'⁻¹ * x)) ≤
          L * dist x' (x' * splitProjLeft hsplit (x'⁻¹ * x)) := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨max 1 K, le_max_left 1 K, fun x hx x' hx' ↦ ?_⟩,
    fun ⟨L, hL, h⟩ ↦ ⟨L, zero_lt_one.trans_le hL, fun x hx x' hx' ↦ ?_⟩⟩
  · rw [dist_standardSection_eq_dist_splitProjRight hd,
      dist_self_standardSection_eq_dist_splitProjLeft hd]
    exact (hK.mono (le_max_right 1 K)).2 x' hx' x hx
  · simpa only [dist_standardSection_eq_dist_splitProjRight hd,
      dist_self_standardSection_eq_dist_splitProjLeft hd] using h x' hx' x hx

theorem isFSSCIntrinsicallyLipschitz_iff_wrtStandard (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂)
    (ψ : H₁ → H₂) : (∃ K, IsFSSCIntrinsicallyLipschitz hsplit ψ K) ↔
      ∃ L, IsIntrinsicallyLipschitzWrtStandard hsplit (sectionOfMap hsplit ψ) L := by
  rw [isFSSCIntrinsicallyLipschitz_iff_dist_standardSection hd hsplit ψ]
  refine ⟨fun ⟨L, hL, h⟩ ↦ ⟨L, isIntrinsicallyLipschitzWrtStandard_iff_dist.mpr
      ⟨leftInverse_sectionOfMap hsplit ψ, hL,
        by simpa only [range_sectionOfMap_eq_intrinsicGraph hsplit ψ] using h⟩⟩,
    fun ⟨L, hL⟩ ↦ ?_⟩
  obtain ⟨_, h1, h⟩ := isIntrinsicallyLipschitzWrtStandard_iff_dist.mp hL
  exact ⟨L, h1, by rwa [range_sectionOfMap_eq_intrinsicGraph hsplit ψ] at h⟩

/-! #### Corollary `corol8.8`: FSSC Cones -/

/-- The FSSC cone `X_{H₂}(α) = {g ∈ G | infDist g⁻¹ H₂ < α * dist 1 g}`. -/
noncomputable def fsscCone (H₂ : Subgroup G) (α : ℝ) : Set G :=
  {g : G | infDist g⁻¹ (H₂ : Set G) < α * dist (1 : G) g}
theorem fsscCone_def (H₂ : Subgroup G) (α : ℝ) :
    fsscCone H₂ α = {g : G | infDist g⁻¹ (H₂ : Set G) < α * dist (1 : G) g} := by rw [fsscCone]
@[simp, grind =] theorem mem_fsscCone_iff {H₂ : Subgroup G} {α : ℝ} {g : G} :
    g ∈ fsscCone H₂ α ↔ infDist g⁻¹ (H₂ : Set G) < α * dist (1 : G) g := Iff.rfl

/-- Forward direction of Corollary (`corol8.8`) with the exact constant `(L + 1) * k`. -/
theorem disjoint_fsscCone_of_isFSSCIntrinsicallyLipschitzAt
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {hsplit : IsGroupSplitting H₁ H₂}
    {k : ℝ} (hk : 1 ≤ k) (hπ₁ : IsLipschitzAtOne (splitProjLeft hsplit) k) {ψ : H₁ → H₂}
    {h₁ : H₁} {L : ℝ} (hψ : IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ L) {L' : ℝ}
    (hL' : (L + 1) * k ≤ L') :
    Disjoint ((((h₁ : G) * (ψ h₁ : G)) * ·) '' fsscCone H₂ L'⁻¹) (intrinsicGraph ψ) := by
  have hL'_pos : 0 < L' := lt_of_lt_of_le (by nlinarith [hψ.pos]) hL'
  rw [Set.disjoint_left]; rintro x' ⟨g, hg_cone, rfl⟩ hx'
  rw [mem_fsscCone_iff] at hg_cone
  have h1 : dist (1 : G) g ≤ (L + 1) * dist (1 : G) (splitProjLeft hsplit g) := by
    have h0 := isFSSCIntrinsicallyLipschitzAt_dist_le hd hψ (((h₁ : G) * (ψ h₁ : G)) * g) hx'
    rwa [dist_eq_one_inv_mul hd, inv_mul_cancel_left] at h0
  have hcoset : dist (1 : G) (splitProjLeft hsplit g) ≤ k * infDist g⁻¹ (H₂ : Set G) := by
    simpa only [infDist_one_coset_eq_inv hd H₂ g] using
      splitProjLeft_le_mul_infDist hd hsplit hk hπ₁ g
  have h2 : dist (1 : G) g ≤ L' * infDist g⁻¹ (H₂ : Set G) := calc
    dist (1 : G) g ≤ (L + 1) * (k * infDist g⁻¹ (H₂ : Set G)) :=
      h1.trans (mul_le_mul_of_nonneg_left hcoset (by linarith [hψ.pos]))
    _ = (L + 1) * k * infDist g⁻¹ (H₂ : Set G) := (mul_assoc _ _ _).symm
    _ ≤ L' * infDist g⁻¹ (H₂ : Set G) := mul_le_mul_of_nonneg_right hL' infDist_nonneg
  exact h2.not_gt <| (mul_lt_mul_of_pos_left hg_cone hL'_pos).trans_eq <| by
    rw [← mul_assoc, mul_inv_cancel₀ hL'_pos.ne', one_mul]

/-- Quantitative converse of Corollary (`corol8.8`). -/
theorem isFSSCIntrinsicallyLipschitzAt_of_disjoint_fsscCone
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {hsplit : IsGroupSplitting H₁ H₂}
    {ψ : H₁ → H₂} {h₁ : H₁} {L' : ℝ} (hL' : 0 < L')
    (hdisj : Disjoint ((((h₁ : G) * (ψ h₁ : G)) * ·) '' fsscCone H₂ L'⁻¹) (intrinsicGraph ψ)) :
    IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ (L' + 1) := by
  refine isFSSCIntrinsicallyLipschitzAt_of_dist_le hd hL' fun x' hx' ↦ ?_
  set g : G := ((h₁ : G) * (ψ h₁ : G))⁻¹ * x'
  have hnot : g ∉ fsscCone H₂ L'⁻¹ := fun hg ↦
    Set.disjoint_left.mp hdisj ⟨g, hg, mul_inv_cancel_left _ x'⟩ hx'
  rw [mem_fsscCone_iff, not_lt] at hnot
  have hmem : splitProjLeft hsplit g ∈ (g * ·) '' (H₂ : Set G) := by
    simpa only [one_mul, inv_one] using mem_coset_mul_splitProjLeft hsplit 1 g
  rw [dist_eq_one_inv_mul hd]
  calc
    dist (1 : G) g ≤ L' * infDist g⁻¹ (H₂ : Set G) := (inv_mul_le_iff₀ hL').mp hnot
    _ = L' * infDist (1 : G) ((g * ·) '' (H₂ : Set G)) := by rw [infDist_one_coset_eq_inv hd]
    _ ≤ L' * dist (1 : G) (splitProjLeft hsplit g) :=
      mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hmem) hL'.le

/-- Existential equivalence of Corollary (`corol8.8`). -/
theorem corol8_8_iff (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) {k : ℝ} (hk : 1 ≤ k)
    (hπ₁ : IsLipschitzAtOne (splitProjLeft hsplit) k) (ψ : H₁ → H₂) (h₁ : H₁) :
    (∃ L, IsFSSCIntrinsicallyLipschitzAt hsplit ψ h₁ L) ↔ ∃ L' > 0,
      Disjoint ((((h₁ : G) * (ψ h₁ : G)) * ·) '' fsscCone H₂ L'⁻¹) (intrinsicGraph ψ) :=
  ⟨fun ⟨L, hL⟩ ↦ ⟨(L + 1) * k, by nlinarith [hL.pos],
      disjoint_fsscCone_of_isFSSCIntrinsicallyLipschitzAt hd hk hπ₁ hL le_rfl⟩,
    fun ⟨L', hL', hdisj⟩ ↦ ⟨L' + 1,
      isFSSCIntrinsicallyLipschitzAt_of_disjoint_fsscCone hd hL' hdisj⟩⟩

/-! #### Proposition `ideaCarnot` Parts `(ii)`, `(iii)`, `(iv)` and Partial-Domain Forms -/

theorem ideaCarnot_ii_of_isLipschitzAtOne (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) {K : ℝ} (hK : 1 ≤ K)
    (hπ₁ : IsLipschitzAtOne (splitProjLeft hsplit) K) (g : G) :
    IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H₂) (standardSection hsplit g) K ∧
      Set.range (standardSection hsplit g) = (g * ·) '' (H₁ : Set G) := by
  have h1 : IsIntrinsicallyLipschitz (splitProjLeftSub hsplit) (Subtype.val : H₁ → G) K :=
    ((splitProjLeft_isLipschitzAtOne_tfae hd hsplit hK).out 2 1).mp hπ₁
  refine ⟨?_, range_standardSection hsplit g⟩; rw [standardSection_def]
  exact isIntrinsicallyLipschitz_leftTranslateSection hd g
    ((isIntrinsicallyLipschitz_leftSection_iff hsplit).mp h1)

private lemma dist_le_mul_infDist_of_dist_le_splitProjLeft
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) (hsplit : IsGroupSplitting H₁ H₂)
    {K L : ℝ} (hK : 1 ≤ K) (hπ₁ : IsLipschitzAtOne (splitProjLeft hsplit) K) (hL : 0 < L)
    {x₁ x₂ : G} (hx : dist x₁ x₂ ≤ (L + 1) * dist (1 : G) (splitProjLeft hsplit (x₁⁻¹ * x₂))) :
    dist x₁ x₂ ≤ (L + 1) * K * infDist x₁ ((x₂ * ·) '' (H₂ : Set G)) :=
  calc
    dist x₁ x₂ ≤ (L + 1) * (K * infDist (1 : G) (((x₁⁻¹ * x₂) * ·) '' (H₂ : Set G))) :=
      hx.trans (mul_le_mul_of_nonneg_left (splitProjLeft_le_mul_infDist hd hsplit hK hπ₁ _)
        (by linarith))
    _ = (L + 1) * K * infDist x₁ ((x₂ * ·) '' (H₂ : Set G)) := by
      rw [infDist_one_inv_mul_coset hd, mul_assoc]

theorem ideaCarnot_iii_of_isLipschitzAtOne (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) {K : ℝ} (hK : 1 ≤ K)
    (hπ₁ : IsLipschitzAtOne (splitProjLeft hsplit) K) {ψ : H₁ → H₂} {L : ℝ}
    (hψ : IsFSSCIntrinsicallyLipschitz hsplit ψ L) :
    IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H₂) (sectionOfMap hsplit ψ)
        ((L + 1) * K) ∧ Set.range (sectionOfMap hsplit ψ) = intrinsicGraph ψ := by
  refine ⟨isIntrinsicallyLipschitz_quotient_iff_dist_coset.mpr
    ⟨leftInverse_sectionOfMap hsplit ψ, by nlinarith [hψ.pos], fun g₁ g₂ ↦ ?_⟩,
    range_sectionOfMap_eq_intrinsicGraph hsplit ψ⟩
  set x₁ := sectionOfMap hsplit ψ (QuotientGroup.mk g₁)
  set x₂ := sectionOfMap hsplit ψ (QuotientGroup.mk g₂)
  have hcoset_eq : (x₂ * ·) '' (H₂ : Set G) = (g₂ * ·) '' (H₂ : Set G) := by
    rw [← preimage_quotientGroup_mk_singleton, ← preimage_quotientGroup_mk_singleton,
      leftInverse_sectionOfMap hsplit ψ (QuotientGroup.mk g₂)]
  rw [← hcoset_eq]
  exact dist_le_mul_infDist_of_dist_le_splitProjLeft hd hsplit hK hπ₁ hψ.pos <|
    isFSSCIntrinsicallyLipschitz_dist_le hd hψ x₁
      (range_sectionOfMap_eq_intrinsicGraph hsplit ψ ▸ ⟨QuotientGroup.mk g₁, rfl⟩) x₂
      (range_sectionOfMap_eq_intrinsicGraph hsplit ψ ▸ ⟨QuotientGroup.mk g₂, rfl⟩)

theorem dist_le_mul_splitProjLeft_of_isIntrinsicallyLipschitz
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) (hsplit : IsGroupSplitting H₁ H₂)
    {φ : G ⧸ H₂ → G} {L : ℝ} (hφ : IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H₂) φ L) :
    ∀ x ∈ Set.range φ, ∀ x' ∈ Set.range φ,
      dist x x' ≤ L * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x')) := by
  rintro x ⟨q₁, rfl⟩ x' ⟨q₂, rfl⟩
  have h1 : dist (φ q₁) (φ q₂) ≤ L * infDist (φ q₁) ((φ q₂ * ·) '' (H₂ : Set G)) := by
    simpa only [hφ.leftInverse q₁, hφ.leftInverse q₂] using
      (isIntrinsicallyLipschitz_quotient_iff_dist_coset.mp hφ).2.2 (φ q₁) (φ q₂)
  have hinf : infDist (φ q₁) ((φ q₂ * ·) '' (H₂ : Set G)) ≤
      dist (1 : G) (splitProjLeft hsplit ((φ q₁)⁻¹ * φ q₂)) :=
    (infDist_le_dist_of_mem (mem_coset_mul_splitProjLeft hsplit (φ q₁) (φ q₂))).trans_eq
      (by simpa only [mul_one] using dist_mul_left_eq hd (φ q₁) 1 _)
  exact h1.trans (mul_le_mul_of_nonneg_left hinf hφ.pos.le)

/-- Proposition (`ideaCarnot.(iv)`). -/
theorem ideaCarnot_iv (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) {φ : G ⧸ H₂ → G} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H₂) φ L) :
    IsFSSCIntrinsicallyLipschitz hsplit (mapOfSection H₁ φ hφ.leftInverse) (L + 1) ∧
      Set.range φ = intrinsicGraph (mapOfSection H₁ φ hφ.leftInverse) := by
  refine ⟨isFSSCIntrinsicallyLipschitz_of_dist_le hd hφ.pos ?_,
    (intrinsicGraph_mapOfSection_eq_range hsplit φ hφ.leftInverse).symm⟩
  rw [intrinsicGraph_mapOfSection_eq_range hsplit φ hφ.leftInverse]
  exact dist_le_mul_splitProjLeft_of_isIntrinsicallyLipschitz hd hsplit hφ

/-- Three-way equivalence under `IsLipschitzAtOne (splitProjLeft hsplit) k` (`1 ≤ k`). -/
theorem isFSSCIntrinsicallyLipschitz_tfae_of_isLipschitzAtOne
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) (hsplit : IsGroupSplitting H₁ H₂)
    {k : ℝ} (hk : 1 ≤ k) (hπ₁ : IsLipschitzAtOne (splitProjLeft hsplit) k) (ψ : H₁ → H₂) :
    List.TFAE
      [ ∃ K, IsFSSCIntrinsicallyLipschitz hsplit ψ K,
        ∃ L, IsIntrinsicallyLipschitzWrtStandard hsplit (sectionOfMap hsplit ψ) L,
        ∃ M, IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H₂)
          (sectionOfMap hsplit ψ) M ] := by
  tfae_have 1 ↔ 2 := isFSSCIntrinsicallyLipschitz_iff_wrtStandard hd hsplit ψ
  tfae_have 2 ↔ 3 := isIntrinsicallyLipschitzWrt_iff_isIntrinsicallyLipschitz
    (mem_range_standardSection_self hsplit)
    (fun g ↦ (ideaCarnot_ii_of_isLipschitzAtOne hd hsplit hk hπ₁ g).1)
    (leftInverse_sectionOfMap hsplit ψ)
  tfae_finish

private lemma exists_isLipschitzAtOne_of_semidirect_cond
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {N H : Subgroup G} [N.Normal]
    (hsplit : IsGroupSplitting N H) (hcond : (∃ C > 0, ∀ g p : G,
        dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) ∨
      (∃ K > 0, IsLipschitzAtOne (splitProjLeft hsplit) K)) :
    ∃ K ≥ 1, IsLipschitzAtOne (splitProjLeft hsplit) K := by
  have hlip : ∃ C > 0, IsLipschitzAtOne (splitProjLeft hsplit) C := hcond.elim
    (fun hR ↦ ((semidirect_lipschitzAtOne_tfae hd hsplit).out 1 3).mp hR) id
  obtain ⟨C, _, hC⟩ := hlip
  exact ⟨max 1 C, le_max_left 1 C, isLipschitzAtOne_iff.mpr fun g ↦
    (isLipschitzAtOne_iff.mp hC g).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) dist_nonneg)⟩

/-- Proposition (`ideaCarnot.(ii)`). -/
theorem ideaCarnot_ii (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {N H : Subgroup G} [N.Normal]
    (hsplit : IsGroupSplitting N H)
    (hcond : (∃ C > 0, ∀ g p : G,
        dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) ∨
      (∃ K > 0, IsLipschitzAtOne (splitProjLeft hsplit) K)) (g : G) :
    ∃ L ≥ 1, IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H) (standardSection hsplit g) L ∧
      Set.range (standardSection hsplit g) = (g * ·) '' (N : Set G) := by
  obtain ⟨K, hK, hπ₁⟩ := exists_isLipschitzAtOne_of_semidirect_cond hd hsplit hcond
  exact ⟨K, hK, ideaCarnot_ii_of_isLipschitzAtOne hd hsplit hK hπ₁ g⟩

/-- Proposition (`ideaCarnot.(iii)`). -/
theorem ideaCarnot_iii (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {N H : Subgroup G} [N.Normal]
    (hsplit : IsGroupSplitting N H)
    (hcond : (∃ C > 0, ∀ g p : G,
        dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) ∨
      (∃ K > 0, IsLipschitzAtOne (splitProjLeft hsplit) K))
    {ψ : N → H} {K : ℝ} (hψ : IsFSSCIntrinsicallyLipschitz hsplit ψ K) :
    ∃ L, IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H) (sectionOfMap hsplit ψ) L ∧
      Set.range (sectionOfMap hsplit ψ) = intrinsicGraph ψ := by
  obtain ⟨k, hk, hπ₁⟩ := exists_isLipschitzAtOne_of_semidirect_cond hd hsplit hcond
  exact ⟨(K + 1) * k, ideaCarnot_iii_of_isLipschitzAtOne hd hsplit hk hπ₁ hψ⟩

theorem isPartialFSSCIntrinsicallyLipschitz_dist_le
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {hsplit : IsGroupSplitting H₁ H₂} {U : Set H₁}
    {ψ : U → H₂} {K : ℝ} (hψ : IsPartialFSSCIntrinsicallyLipschitz hsplit ψ K) :
    ∀ x ∈ partialIntrinsicGraph ψ, ∀ x' ∈ partialIntrinsicGraph ψ,
      dist x x' ≤ (K + 1) * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x')) := fun x hx x' hx' ↦ by
  linarith [dist_le_splitProjLeft_add_right hd hsplit x x', hψ.2 x hx x' hx']
theorem isPartialFSSCIntrinsicallyLipschitz_of_dist_le
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {hsplit : IsGroupSplitting H₁ H₂}
    {U : Set H₁} {ψ : U → H₂} {K' : ℝ} (hK' : 0 < K')
    (h : ∀ x ∈ partialIntrinsicGraph ψ, ∀ x' ∈ partialIntrinsicGraph ψ,
      dist x x' ≤ K' * dist (1 : G) (splitProjLeft hsplit (x⁻¹ * x'))) :
    IsPartialFSSCIntrinsicallyLipschitz hsplit ψ (K' + 1) :=
  ⟨by linarith, fun x hx x' hx' ↦ dist_splitProjRight_le_of_dist_le hd hsplit (h x hx x' hx')⟩

private lemma infDist_restrictProj_preimage {X Y : Type*} [PseudoMetricSpace X] (π : X → Y)
    (Y' : Set Y) (x : π ⁻¹' Y') (y : Y') :
    infDist x ((restrictProj π Y') ⁻¹' {y}) = infDist (x : X) (π ⁻¹' {y.1}) := by
  have himg : (Subtype.val : π ⁻¹' Y' → X) '' ((restrictProj π Y') ⁻¹' {y}) = π ⁻¹' {y.1} := by
    ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, restrictProj_apply]
    refine ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ congrArg Subtype.val hw, fun hz ↦ ?_⟩
    exact ⟨⟨z, by change π z ∈ Y'; rw [hz]; exact y.2⟩, Subtype.ext hz, rfl⟩
  rw [← himg, Metric.infDist_image (isometry_iff_dist_eq.mpr fun _ _ ↦ rfl :
    Isometry (Subtype.val : π ⁻¹' Y' → X))]

/-- Partial-domain form of `ideaCarnot.(iii)` under `IsLipschitzAtOne (splitProjLeft hsplit) K`. -/
theorem partial_ideaCarnot_iii_of_isLipschitzAtOne (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) {K : ℝ}
    (hK : 1 ≤ K) (hπ₁ : IsLipschitzAtOne (splitProjLeft hsplit) K) {U : Set H₁} {ψ : U → H₂}
    {L : ℝ} (hψ : IsPartialFSSCIntrinsicallyLipschitz hsplit ψ L) :
    IsIntrinsicallyLipschitz
        (restrictProj (QuotientGroup.mk : G → G ⧸ H₂) ((splitQuotientEquiv hsplit) ⁻¹' U))
        (partialSectionOfMap hsplit ψ) ((L + 1) * K) ∧
      Set.range (fun q ↦ (partialSectionOfMap hsplit ψ q : G)) = partialIntrinsicGraph ψ := by
  refine ⟨isIntrinsicallyLipschitz_iff.mpr
      ⟨leftInverse_partialSectionOfMap hsplit ψ, by nlinarith [hψ.pos], fun q₁ q₂ ↦ ?_⟩,
    range_partialSectionOfMap_eq_partialIntrinsicGraph hsplit ψ⟩
  rw [infDist_restrictProj_preimage, Subtype.dist_eq]
  set x₁ : G := (partialSectionOfMap hsplit ψ q₁ : G)
  set x₂ : G := (partialSectionOfMap hsplit ψ q₂ : G)
  have hpre : (QuotientGroup.mk : G → G ⧸ H₂) ⁻¹' {q₂.1} = (x₂ * ·) '' (H₂ : Set G) := by
    rw [← preimage_quotientGroup_mk_singleton]
    have hmk := congrArg Subtype.val (leftInverse_partialSectionOfMap hsplit ψ q₂)
    rw [coe_restrictProj_apply] at hmk; rw [hmk]
  rw [hpre]
  exact dist_le_mul_infDist_of_dist_le_splitProjLeft hd hsplit hK hπ₁ hψ.pos <|
    isPartialFSSCIntrinsicallyLipschitz_dist_le hd hψ x₁
      (range_partialSectionOfMap_eq_partialIntrinsicGraph hsplit ψ ▸ ⟨q₁, rfl⟩) x₂
      (range_partialSectionOfMap_eq_partialIntrinsicGraph hsplit ψ ▸ ⟨q₂, rfl⟩)

/-- Partial-domain form of `ideaCarnot.(iii)` in a semidirect metric group. -/
theorem partial_ideaCarnot_iii (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    {N H : Subgroup G} [N.Normal] (hsplit : IsGroupSplitting N H)
    (hcond : (∃ C > 0, ∀ g p : G,
        dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) ∨
      (∃ K > 0, IsLipschitzAtOne (splitProjLeft hsplit) K))
    {U : Set N} {ψ : U → H} {K : ℝ} (hψ : IsPartialFSSCIntrinsicallyLipschitz hsplit ψ K) :
    ∃ L, IsIntrinsicallyLipschitz
        (restrictProj (QuotientGroup.mk : G → G ⧸ H) ((splitQuotientEquiv hsplit) ⁻¹' U))
        (partialSectionOfMap hsplit ψ) L ∧
      Set.range (fun q ↦ (partialSectionOfMap hsplit ψ q : G)) = partialIntrinsicGraph ψ := by
  obtain ⟨k, hk, hπ₁⟩ := exists_isLipschitzAtOne_of_semidirect_cond hd hsplit hcond
  exact ⟨(K + 1) * k, partial_ideaCarnot_iii_of_isLipschitzAtOne hd hsplit hk hπ₁ hψ⟩

/-- Partial-domain form of `ideaCarnot.(iv)`. -/
theorem partial_ideaCarnot_iv (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) {Y' : Set (G ⧸ H₂)}
    {φ : Y' → (QuotientGroup.mk : G → G ⧸ H₂) ⁻¹' Y'} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz (restrictProj (QuotientGroup.mk : G → G ⧸ H₂) Y') φ L) :
    IsPartialFSSCIntrinsicallyLipschitz hsplit (partialMapOfSection H₁ φ hφ.leftInverse) (L + 1) ∧
      Set.range (fun y : Y' ↦ (φ y : G)) =
        partialIntrinsicGraph (partialMapOfSection H₁ φ hφ.leftInverse) := by
  refine ⟨isPartialFSSCIntrinsicallyLipschitz_of_dist_le hd hφ.pos ?_,
    (partialIntrinsicGraph_partialMapOfSection_eq_range hsplit φ hφ.leftInverse).symm⟩
  rw [partialIntrinsicGraph_partialMapOfSection_eq_range hsplit φ hφ.leftInverse]
  rintro x ⟨y₁, rfl⟩ x' ⟨y₂, rfl⟩
  set n := splitProjLeft hsplit ((φ y₁ : G)⁻¹ * (φ y₂ : G))
  have hz_eq : (QuotientGroup.mk : G → G ⧸ H₂) ((φ y₁ : G) * n) = y₂.1 := by
    obtain ⟨h₂, hh₂, hEq⟩ := mem_coset_mul_splitProjLeft hsplit (φ y₁ : G) (φ y₂ : G)
    rw [← hEq, ← hφ.restrictProj_map y₂, QuotientGroup.eq]
    simpa only [mul_inv_rev, inv_mul_cancel_right] using H₂.inv_mem hh₂
  simpa only [show dist (φ y₁ : G) ((φ y₁ : G) * n) = dist (1 : G) n from by
    simpa only [mul_one] using dist_mul_left_eq hd (φ y₁ : G) 1 n] using
    hφ.restrictProj_dist_le y₁ y₂ hz_eq

end LinksAndEquivalences

end Papers.arxiv_2205_02086
