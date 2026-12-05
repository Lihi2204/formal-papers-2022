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
public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import PaperLib.Analysis.HeisenbergHeat.Group
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Data.List.TFAE
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metric Groups, Group Splittings, Semidirect Products, and Lipschitz Property at `1`

Formalization of Sections 6.0–6.2 of Daniela Di Donato and Enrico Le Donne,
*Intrinsically Lipschitz sections and applications to metric groups* (`arXiv:2205.02086`,
`2023_10_02-DD_LD.tex`), under standard Lean axioms.

## Source correspondence

In `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
- `\label{def_ILS_GP}`, `\label{def_ILS_GP0}`: `isIntrinsicallyLipschitz_quotient_iff_dist_coset`,
  `isIntrinsicallyLipschitz_at_one_coset`.
- `\label{intr graph left translation}`, `\label{defintraslfunct}`: `leftTranslateSection`,
  `isIntrinsicallyLipschitz_leftTranslateSection`,
  `isIntrinsicallyLipschitz_leftTranslateSection_iff`.
- `\label{Semidirect products}`, `\label{formula_projection_conjugation_ginG}`: `IsGroupSplitting`,
  `isGroupSplitting_semidirectProduct`, `splitProjLeft`, `splitProjRight`, `splitQuotientEquiv`,
  `splitProjRightHom`, `splitProjLeft_mul_normal`, `splitProjLeft_inv_normal`.
- `\label{sec:Lip_at_1}`, `\label{def:Lip1}`: `IsLipschitzAtOne`, `heisenbergOneNormal`,
  `heisenbergOneNonHom`, `isGroupSplitting_heisenbergOneNonHom`,
  `not_dilation_mem_heisenbergOneNonHom`, `heisenbergOne_nonExample_not_lipschitzAtOne`.
- `\label{prop7nov1021}`: `isIntrinsicallyLipschitz_leftSection_iff`,
  `splitProjLeft_isLipschitzAtOne_tfae`.
- `\label{Defi splitting is locally Lipschitz}`: `semidirect_lipschitzAtOne_tfae` and general
  splitting implications (`isLipschitzAtOne_splitProjRight_of_lipschitz`,
  `isLipschitzAtOne_splitProjLeft_of_infDist_inv`, `isLipschitzAtOne_splitProjRight_of_infDist`,
  `conj_splitProjLeft_le_of_infDist`).
- `\label{Defi_usandog}`: `dist_eq_dist_one_splitProjRight`, `dist_splitProjRight_eq_inv_mul`,
  `dist_splitProjRight_eq_conj`, `conj_inv_splitProjLeft_eq`.
- `\label{remservepericoniX}`: `infDist_normal_le_dist_one_splitProjRight`,
  `infDist_right_le_dist_one_conj`, `dist_one_le_conj_add_splitProjRight`.
- Left-invariant metric helpers: `dist_mul_left_eq`, `dist_one_inv`, `dist_eq_one_inv_mul`,
  `infDist_mul_left_image`, `infDist_one_coset_eq_inv`.
-/

public section

namespace Papers.arxiv_2205_02086

open Function Metric Set TopologicalGroup

/-! ### Left-Invariant Metric Groups and Quotient Sections -/

section LeftInvariantMetric

variable {G : Type*} [Group G] [PseudoMetricSpace G]

theorem dist_mul_left_eq (hd : IsLeftInvariantDist (dist : G → G → ℝ)) (g x y : G) :
    dist (g * x) (g * y) = dist x y := (isLeftInvariantDist_iff.mp hd) x y g
theorem dist_one_inv (hd : IsLeftInvariantDist (dist : G → G → ℝ)) (g : G) :
    dist (1 : G) g⁻¹ = dist 1 g := by
  rw [← dist_mul_left_eq hd g 1 g⁻¹, mul_one, mul_inv_cancel, dist_comm]
theorem dist_eq_one_inv_mul (hd : IsLeftInvariantDist (dist : G → G → ℝ)) (x y : G) :
    dist x y = dist 1 (x⁻¹ * y) := by rw [← dist_mul_left_eq hd x⁻¹ x y, inv_mul_cancel]
theorem infDist_mul_left_image (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (g x : G) (s : Set G) : infDist (g * x) ((g * ·) '' s) = infDist x s :=
  Metric.infDist_image (isometry_iff_dist_eq.mpr fun a b ↦ dist_mul_left_eq hd g a b)
theorem infDist_one_coset_eq_inv (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (H : Subgroup G) (g : G) :
    infDist (1 : G) ((g * ·) '' (H : Set G)) = infDist g⁻¹ (H : Set G) := by
  simpa only [mul_inv_cancel] using infDist_mul_left_image hd g g⁻¹ (H : Set G)

end LeftInvariantMetric

section QuotientSection

variable {G : Type*} [Group G]

/-- The fiber of `QuotientGroup.mk : G → G ⧸ H` over `QuotientGroup.mk g` is `(g * ·) '' H`. -/
theorem preimage_quotientGroup_mk_singleton (H : Subgroup G) (g : G) :
    (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk g} = (g * ·) '' (H : Set G) := by
  ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe]
  refine ⟨fun hx ↦ ⟨g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩, fun ⟨h, hh, hEq⟩ ↦ ?_⟩
  · simpa only [mul_inv_rev, inv_inv] using H.inv_mem (QuotientGroup.eq.mp hx)
  · rw [← hEq, QuotientGroup.eq]
    simpa only [mul_inv_rev, inv_mul_cancel_right] using H.inv_mem hh

/-- The left-translated section `φ_g(q) := g * φ(g⁻¹ • q)` of `QuotientGroup.mk : G → G ⧸ H`. -/
def leftTranslateSection {H : Subgroup G} (g : G) (φ : G ⧸ H → G) (q : G ⧸ H) : G :=
  g * φ (g⁻¹ • q)

theorem leftTranslateSection_def {H : Subgroup G} (g : G) (φ : G ⧸ H → G) :
    leftTranslateSection g φ = fun q ↦ g * φ (g⁻¹ • q) := by funext q; rw [leftTranslateSection]
@[simp, grind =] theorem leftTranslateSection_apply {H : Subgroup G} (g : G) (φ : G ⧸ H → G)
    (q : G ⧸ H) : leftTranslateSection g φ q = g * φ (g⁻¹ • q) := by rw [leftTranslateSection]
theorem leftTranslateSection_mk {H : Subgroup G} (g : G) (φ : G ⧸ H → G) (x : G) :
    leftTranslateSection g φ (QuotientGroup.mk x) = g * φ (QuotientGroup.mk (g⁻¹ * x)) := by
  rw [leftTranslateSection_apply]; rfl
theorem leftInverse_leftTranslateSection {H : Subgroup G} (g : G) {φ : G ⧸ H → G}
    (hφ : LeftInverse (QuotientGroup.mk : G → G ⧸ H) φ) :
    LeftInverse (QuotientGroup.mk : G → G ⧸ H) (leftTranslateSection g φ) := fun q ↦ by
  rw [leftTranslateSection_apply]
  change g • QuotientGroup.mk (φ (g⁻¹ • q)) = q; rw [hφ (g⁻¹ • q), smul_inv_smul]
theorem range_leftTranslateSection {H : Subgroup G} (g : G) (φ : G ⧸ H → G) :
    Set.range (leftTranslateSection g φ) = (g * ·) '' Set.range φ := by
  ext x; simp only [Set.mem_range, Set.mem_image, leftTranslateSection_apply]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨φ (g⁻¹ • q), ⟨g⁻¹ • q, rfl⟩, hq⟩,
    fun ⟨_, ⟨q, rfl⟩, hq⟩ ↦ ⟨g • q, by rwa [inv_smul_smul]⟩⟩

end QuotientSection

section QuotientIntrLip

variable {G : Type*} [Group G] [PseudoMetricSpace G]

/-- Characterization of an intrinsically `L`-Lipschitz section of `QuotientGroup.mk : G → G ⧸ H`
in terms of distances to left cosets. -/
theorem isIntrinsicallyLipschitz_quotient_iff_dist_coset {H : Subgroup G} {φ : G ⧸ H → G}
    {L : ℝ} :
    IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H) φ L ↔
      LeftInverse QuotientGroup.mk φ ∧ 1 ≤ L ∧
        ∀ g₁ g₂ : G,
          dist (φ (QuotientGroup.mk g₁)) (φ (QuotientGroup.mk g₂)) ≤
            L * infDist (φ (QuotientGroup.mk g₁)) ((g₂ * ·) '' (H : Set G)) := by
  rw [isIntrinsicallyLipschitz_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h g₁ g₂ ↦ ?_, fun h q₁ q₂ ↦ ?_⟩
  · simpa only [preimage_quotientGroup_mk_singleton] using
      h (QuotientGroup.mk g₁) (QuotientGroup.mk g₂)
  · obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    simpa only [preimage_quotientGroup_mk_singleton] using h g₁ g₂

/-- Specialization of the intrinsic Lipschitz inequality at the identity coset. -/
theorem isIntrinsicallyLipschitz_at_one_coset {H : Subgroup G} {φ : G ⧸ H → G} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H) φ L)
    (h1 : φ (QuotientGroup.mk 1) = 1) (g : G) :
    dist (1 : G) (φ (QuotientGroup.mk g)) ≤ L * infDist 1 ((g * ·) '' (H : Set G)) := by
  simpa only [h1] using (isIntrinsicallyLipschitz_quotient_iff_dist_coset.mp hφ).2.2 1 g

/-- Left-invariance of intrinsically Lipschitz sections of `QuotientGroup.mk : G → G ⧸ H`. -/
theorem isIntrinsicallyLipschitz_leftTranslateSection (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    {H : Subgroup G} (g : G) {φ : G ⧸ H → G} {L : ℝ}
    (hφ : IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H) φ L) :
    IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H) (leftTranslateSection g φ) L := by
  rw [isIntrinsicallyLipschitz_quotient_iff_dist_coset] at hφ ⊢
  refine ⟨leftInverse_leftTranslateSection g hφ.1, hφ.2.1, fun g₁ g₂ ↦ ?_⟩
  rw [leftTranslateSection_mk, leftTranslateSection_mk, dist_mul_left_eq hd]
  have himg : (g * ·) '' (((g⁻¹ * g₂) * ·) '' (H : Set G)) = (g₂ * ·) '' (H : Set G) := by
    rw [← Set.image_comp]; congr 1; funext x; simp [mul_assoc]
  exact (hφ.2.2 (g⁻¹ * g₁) (g⁻¹ * g₂)).trans_eq <| by rw [← himg, infDist_mul_left_image hd]

/-- A section `φ : G ⧸ H → G` is intrinsically `L`-Lipschitz iff its left translate is. -/
theorem isIntrinsicallyLipschitz_leftTranslateSection_iff
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {H : Subgroup G} (g : G) {φ : G ⧸ H → G}
    {L : ℝ} :
    IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H) (leftTranslateSection g φ) L ↔
      IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H) φ L := by
  refine ⟨fun h ↦ ?_, isIntrinsicallyLipschitz_leftTranslateSection hd g⟩
  have heq : leftTranslateSection g⁻¹ (leftTranslateSection g φ) = φ := by
    funext q; simp [leftTranslateSection_apply]
  simpa only [heq] using isIntrinsicallyLipschitz_leftTranslateSection hd g⁻¹ h

end QuotientIntrLip

/-! ### Group Splittings and Semidirect Products -/

section GroupSplitting

variable {G : Type*} [Group G]

/-- A group `G` splits as `H₁ · H₂` if every `g : G` factors as `h₁ * h₂` (`h₁ ∈ H₁`, `h₂ ∈ H₂`)
and `H₁ ⊓ H₂ = ⊥`. -/
def IsGroupSplitting (H₁ H₂ : Subgroup G) : Prop :=
  (∀ g : G, ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, g = h₁ * h₂) ∧ H₁ ⊓ H₂ = ⊥

theorem isGroupSplitting_def (H₁ H₂ : Subgroup G) :
    IsGroupSplitting H₁ H₂ = ((∀ g : G, ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, g = h₁ * h₂) ∧ H₁ ⊓ H₂ = ⊥) := by
  rw [IsGroupSplitting]
@[simp, grind =] theorem isGroupSplitting_iff {H₁ H₂ : Subgroup G} :
    IsGroupSplitting H₁ H₂ ↔ (∀ g : G, ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, g = h₁ * h₂) ∧ H₁ ⊓ H₂ = ⊥ :=
  Iff.rfl

/-- Every element of a split group `G = H₁ · H₂` admits a unique factorization `g = h₁ * h₂`. -/
theorem IsGroupSplitting.exists_unique {H₁ H₂ : Subgroup G} (hsplit : IsGroupSplitting H₁ H₂)
    (g : G) : ∃! p : H₁ × H₂, g = (p.1 : G) * (p.2 : G) := by
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := hsplit.1 g
  refine ⟨(⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩), rfl, fun ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ hEq ↦ ?_⟩; dsimp at hEq
  have hcomm : a₁⁻¹ * h₁ = a₂ * h₂⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hEq, mul_inv_cancel_right]
  have hmem : a₁⁻¹ * h₁ ∈ H₁ ⊓ H₂ :=
    ⟨H₁.mul_mem (H₁.inv_mem ha₁) hh₁, hcomm ▸ H₂.mul_mem ha₂ (H₂.inv_mem hh₂)⟩
  rw [hsplit.2, Subgroup.mem_bot] at hmem
  have h1 : a₁ = h₁ := inv_mul_eq_one.mp hmem
  exact Prod.ext (Subtype.ext h1) (Subtype.ext (mul_left_cancel (h1 ▸ hEq)).symm)

/-- A `SemidirectProduct` splits as the product of the ranges of `inl` and `inr`. -/
theorem isGroupSplitting_semidirectProduct {N H : Type*} [Group N] [Group H]
    (φ : H →* MulAut N) :
    IsGroupSplitting (SemidirectProduct.inl (φ := φ)).range
      (SemidirectProduct.inr (φ := φ)).range := by
  refine ⟨fun g ↦ ⟨SemidirectProduct.inl g.left, ⟨g.left, rfl⟩,
    SemidirectProduct.inr g.right, ⟨g.right, rfl⟩,
    (SemidirectProduct.inl_left_mul_inr_right g).symm⟩, ?_⟩
  rw [eq_bot_iff]; rintro g ⟨⟨n, hn⟩, ⟨h, hh⟩⟩; rw [Subgroup.mem_bot]
  have hl : g.left = 1 := by simpa using (congrArg SemidirectProduct.left hh).symm
  have hr : g.right = 1 := by simpa using (congrArg SemidirectProduct.right hn).symm
  ext <;> simp [hl, hr]

variable {H₁ H₂ : Subgroup G}

/-- First-factor projection `π_{H₁} : G → G` of a group splitting `G = H₁ · H₂`. -/
noncomputable def splitProjLeft (hsplit : IsGroupSplitting H₁ H₂) (g : G) : G :=
  (hsplit.exists_unique g).choose.1

/-- Second-factor projection `π_{H₂} : G → G` of a group splitting `G = H₁ · H₂`. -/
noncomputable def splitProjRight (hsplit : IsGroupSplitting H₁ H₂) (g : G) : G :=
  (hsplit.exists_unique g).choose.2

theorem splitProjLeft_mem (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    splitProjLeft hsplit g ∈ H₁ := (hsplit.exists_unique g).choose.1.2
theorem splitProjRight_mem (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    splitProjRight hsplit g ∈ H₂ := (hsplit.exists_unique g).choose.2.2
theorem splitProjLeft_mul_splitProjRight (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    splitProjLeft hsplit g * splitProjRight hsplit g = g :=
  (hsplit.exists_unique g).choose_spec.1.symm
theorem splitProj_unique (hsplit : IsGroupSplitting H₁ H₂) {g h₁ h₂ : G}
    (hh₁ : h₁ ∈ H₁) (hh₂ : h₂ ∈ H₂) (hg : g = h₁ * h₂) :
    splitProjLeft hsplit g = h₁ ∧ splitProjRight hsplit g = h₂ := by
  have hp : (⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩) = (hsplit.exists_unique g).choose :=
    (hsplit.exists_unique g).choose_spec.2 (⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩) hg
  exact ⟨congrArg (fun p : H₁ × H₂ ↦ (p.1 : G)) hp.symm,
    congrArg (fun p : H₁ × H₂ ↦ (p.2 : G)) hp.symm⟩

theorem splitProjLeft_one (hsplit : IsGroupSplitting H₁ H₂) : splitProjLeft hsplit 1 = 1 :=
  (splitProj_unique hsplit H₁.one_mem H₂.one_mem (mul_one 1).symm).1
theorem splitProjRight_one (hsplit : IsGroupSplitting H₁ H₂) : splitProjRight hsplit 1 = 1 :=
  (splitProj_unique hsplit H₁.one_mem H₂.one_mem (mul_one 1).symm).2
@[simp] theorem splitProjLeft_of_mem_left (hsplit : IsGroupSplitting H₁ H₂) {h₁ : G}
    (hh₁ : h₁ ∈ H₁) : splitProjLeft hsplit h₁ = h₁ :=
  (splitProj_unique hsplit hh₁ H₂.one_mem (mul_one h₁).symm).1
@[simp] theorem splitProjRight_of_mem_left (hsplit : IsGroupSplitting H₁ H₂) {h₁ : G}
    (hh₁ : h₁ ∈ H₁) : splitProjRight hsplit h₁ = 1 :=
  (splitProj_unique hsplit hh₁ H₂.one_mem (mul_one h₁).symm).2
@[simp] theorem splitProjLeft_of_mem_right (hsplit : IsGroupSplitting H₁ H₂) {h₂ : G}
    (hh₂ : h₂ ∈ H₂) : splitProjLeft hsplit h₂ = 1 :=
  (splitProj_unique hsplit H₁.one_mem hh₂ (one_mul h₂).symm).1
@[simp] theorem splitProjRight_of_mem_right (hsplit : IsGroupSplitting H₁ H₂) {h₂ : G}
    (hh₂ : h₂ ∈ H₂) : splitProjRight hsplit h₂ = h₂ :=
  (splitProj_unique hsplit H₁.one_mem hh₂ (one_mul h₂).symm).2
@[simp] theorem splitProjLeft_mul_mem_right (hsplit : IsGroupSplitting H₁ H₂) (g : G) {h₂ : G}
    (hh₂ : h₂ ∈ H₂) : splitProjLeft hsplit (g * h₂) = splitProjLeft hsplit g :=
  (splitProj_unique hsplit (splitProjLeft_mem hsplit g)
    (H₂.mul_mem (splitProjRight_mem hsplit g) hh₂)
    (by rw [← mul_assoc, splitProjLeft_mul_splitProjRight])).1
@[simp] theorem splitProjRight_mul_mem_right (hsplit : IsGroupSplitting H₁ H₂) (g : G) {h₂ : G}
    (hh₂ : h₂ ∈ H₂) : splitProjRight hsplit (g * h₂) = splitProjRight hsplit g * h₂ :=
  (splitProj_unique hsplit (splitProjLeft_mem hsplit g)
    (H₂.mul_mem (splitProjRight_mem hsplit g) hh₂)
    (by rw [← mul_assoc, splitProjLeft_mul_splitProjRight])).2
@[simp] theorem splitProjLeft_idem (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    splitProjLeft hsplit (splitProjLeft hsplit g) = splitProjLeft hsplit g :=
  splitProjLeft_of_mem_left hsplit (splitProjLeft_mem hsplit g)
@[simp] theorem splitProjRight_idem (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    splitProjRight hsplit (splitProjRight hsplit g) = splitProjRight hsplit g :=
  splitProjRight_of_mem_right hsplit (splitProjRight_mem hsplit g)
@[simp] theorem splitProjLeft_eq_one_iff (hsplit : IsGroupSplitting H₁ H₂) {g : G} :
    splitProjLeft hsplit g = 1 ↔ g ∈ H₂ :=
  ⟨fun h ↦ by
    have hm := splitProjLeft_mul_splitProjRight hsplit g
    rw [h, one_mul] at hm; exact hm ▸ splitProjRight_mem hsplit g,
    splitProjLeft_of_mem_right hsplit⟩
@[simp] theorem splitProjRight_eq_one_iff (hsplit : IsGroupSplitting H₁ H₂) {g : G} :
    splitProjRight hsplit g = 1 ↔ g ∈ H₁ :=
  ⟨fun h ↦ by
    have hm := splitProjLeft_mul_splitProjRight hsplit g
    rw [h, mul_one] at hm; exact hm ▸ splitProjLeft_mem hsplit g,
    splitProjRight_of_mem_left hsplit⟩

/-- Subtype-valued left splitting projection `G → H₁`. -/
noncomputable def splitProjLeftSub (hsplit : IsGroupSplitting H₁ H₂) (g : G) : H₁ :=
  ⟨splitProjLeft hsplit g, splitProjLeft_mem hsplit g⟩

/-- Subtype-valued right splitting projection `G → H₂`. -/
noncomputable def splitProjRightSub (hsplit : IsGroupSplitting H₁ H₂) (g : G) : H₂ :=
  ⟨splitProjRight hsplit g, splitProjRight_mem hsplit g⟩

@[simp] theorem coe_splitProjLeftSub (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    (splitProjLeftSub hsplit g : G) = splitProjLeft hsplit g := by rw [splitProjLeftSub]
@[simp] theorem coe_splitProjRightSub (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    (splitProjRightSub hsplit g : G) = splitProjRight hsplit g := by rw [splitProjRightSub]

/-- The bijection `G ⧸ H₂ ≃ H₁` associated to a group splitting `G = H₁ · H₂`. -/
noncomputable def splitQuotientEquiv (hsplit : IsGroupSplitting H₁ H₂) : G ⧸ H₂ ≃ H₁ where
  toFun := Quotient.lift (splitProjLeftSub hsplit) fun a b hab ↦ Subtype.ext <| by
    simpa only [coe_splitProjLeftSub, mul_inv_cancel_left] using
      (splitProjLeft_mul_mem_right hsplit a (QuotientGroup.leftRel_apply.mp hab)).symm
  invFun h₁ := QuotientGroup.mk (h₁ : G)
  left_inv q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (splitProjLeft hsplit g) = QuotientGroup.mk g
    rw [QuotientGroup.eq]
    have hm : (splitProjLeft hsplit g)⁻¹ * g = splitProjRight hsplit g := by
      rw [inv_mul_eq_iff_eq_mul, splitProjLeft_mul_splitProjRight]
    exact hm ▸ splitProjRight_mem hsplit g
  right_inv h₁ := Subtype.ext (splitProjLeft_of_mem_left hsplit h₁.2)

@[simp] theorem splitQuotientEquiv_mk (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    splitQuotientEquiv hsplit (QuotientGroup.mk g) = splitProjLeftSub hsplit g := by
  rw [splitQuotientEquiv]; rfl
@[simp] theorem splitQuotientEquiv_symm_apply (hsplit : IsGroupSplitting H₁ H₂) (h₁ : H₁) :
    (splitQuotientEquiv hsplit).symm h₁ = QuotientGroup.mk (h₁ : G) := by
  rw [splitQuotientEquiv]; rfl

theorem coset_eq_splitProjLeft_coset (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    (g * ·) '' (H₂ : Set G) = (splitProjLeft hsplit g * ·) '' (H₂ : Set G) := by
  set n := splitProjLeft hsplit g; set k := splitProjRight hsplit g
  have hg : g = n * k := (splitProjLeft_mul_splitProjRight hsplit g).symm
  ext x; simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨h, hh, hx⟩ ↦ ⟨k * h, H₂.mul_mem (splitProjRight_mem hsplit g) hh,
      by rw [← mul_assoc, ← hg, hx]⟩,
    fun ⟨h, hh, hx⟩ ↦ ⟨k⁻¹ * h, H₂.mul_mem (H₂.inv_mem (splitProjRight_mem hsplit g)) hh,
      by rw [hg, mul_assoc, mul_inv_cancel_left, hx]⟩⟩

theorem preimage_splitProjLeftSub_singleton (hsplit : IsGroupSplitting H₁ H₂) (h₁ : H₁) :
    (splitProjLeftSub hsplit) ⁻¹' {h₁} = ((h₁ : G) * ·) '' (H₂ : Set G) := by
  ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe,
    Subtype.ext_iff, coe_splitProjLeftSub]
  exact ⟨fun hg ↦ ⟨splitProjRight hsplit g, splitProjRight_mem hsplit g,
      by rw [← hg, splitProjLeft_mul_splitProjRight]⟩,
    fun ⟨h₂, hh₂, hg⟩ ↦ (splitProj_unique hsplit h₁.2 hh₂ hg.symm).1⟩

theorem conj_inv_splitProjLeft_eq (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    g⁻¹ * splitProjLeft hsplit g * g =
      (splitProjRight hsplit g)⁻¹ * splitProjLeft hsplit g * splitProjRight hsplit g := by
  set n := splitProjLeft hsplit g; set k := splitProjRight hsplit g
  have hg : g = n * k := (splitProjLeft_mul_splitProjRight hsplit g).symm; rw [hg]; group

section Semidirect

variable {N H : Subgroup G}

/-- In a semidirect product `G = N · H` (`N` normal), `splitProjRight` is multiplicative. -/
theorem splitProjRight_mul (hsplit : IsGroupSplitting N H) [hN : N.Normal] (g₁ g₂ : G) :
    splitProjRight hsplit (g₁ * g₂) = splitProjRight hsplit g₁ * splitProjRight hsplit g₂ := by
  set n₁ := splitProjLeft hsplit g₁; set h₁ := splitProjRight hsplit g₁
  set n₂ := splitProjLeft hsplit g₂; set h₂ := splitProjRight hsplit g₂
  have hg₁ : g₁ = n₁ * h₁ := (splitProjLeft_mul_splitProjRight hsplit g₁).symm
  have hg₂ : g₂ = n₂ * h₂ := (splitProjLeft_mul_splitProjRight hsplit g₂).symm
  have hfac : g₁ * g₂ = (n₁ * (h₁ * n₂ * h₁⁻¹)) * (h₁ * h₂) := by rw [hg₁, hg₂]; group
  exact (splitProj_unique hsplit
    (N.mul_mem (splitProjLeft_mem hsplit g₁) (hN.conj_mem n₂ (splitProjLeft_mem hsplit g₂) h₁))
    (H.mul_mem (splitProjRight_mem hsplit g₁) (splitProjRight_mem hsplit g₂)) hfac).2

/-- The right projection of a semidirect product `G = N · H` as a group homomorphism `G →* G`. -/
noncomputable def splitProjRightHom (hsplit : IsGroupSplitting N H) [N.Normal] : G →* G where
  toFun := splitProjRight hsplit
  map_one' := splitProjRight_one hsplit
  map_mul' := splitProjRight_mul hsplit

@[simp] theorem splitProjRightHom_apply (hsplit : IsGroupSplitting N H) [N.Normal] (g : G) :
    splitProjRightHom hsplit g = splitProjRight hsplit g := by rw [splitProjRightHom]; rfl
theorem splitProjRight_inv (hsplit : IsGroupSplitting N H) [N.Normal] (g : G) :
    splitProjRight hsplit g⁻¹ = (splitProjRight hsplit g)⁻¹ := map_inv (splitProjRightHom hsplit) g
@[simp] theorem splitProjRight_mem_normal_mul (hsplit : IsGroupSplitting N H) [N.Normal] {n : G}
    (hn : n ∈ N) (g : G) : splitProjRight hsplit (n * g) = splitProjRight hsplit g := by
  rw [splitProjRight_mul, splitProjRight_of_mem_left hsplit hn, one_mul]
theorem splitProjLeft_mul_normal (hsplit : IsGroupSplitting N H) [hN : N.Normal] {m l n : G}
    (hm : m ∈ N) (hl : l ∈ H) (hn : n ∈ N) :
    splitProjLeft hsplit (m * l * n) = m * (l * n * l⁻¹) :=
  (splitProj_unique hsplit (N.mul_mem hm (hN.conj_mem n hn l)) hl (by group)).1
theorem splitProjLeft_inv_normal (hsplit : IsGroupSplitting N H) [hN : N.Normal] (g : G) :
    splitProjLeft hsplit g⁻¹ =
      (splitProjRight hsplit g)⁻¹ * (splitProjLeft hsplit g)⁻¹ * splitProjRight hsplit g := by
  set n := splitProjLeft hsplit g; set h := splitProjRight hsplit g
  have hg : g = n * h := (splitProjLeft_mul_splitProjRight hsplit g).symm
  have hconj : h⁻¹ * n⁻¹ * h ∈ N := by
    simpa only [inv_inv] using hN.conj_mem n⁻¹ (N.inv_mem (splitProjLeft_mem hsplit g)) h⁻¹
  have hfac : g⁻¹ = (h⁻¹ * n⁻¹ * h) * h⁻¹ := by rw [hg]; group
  exact (splitProj_unique hsplit hconj (H.inv_mem (splitProjRight_mem hsplit g)) hfac).1

end Semidirect

end GroupSplitting

/-! ### Lipschitz Property at the Identity Element -/

section LipschitzAtOne

variable {G : Type*} [Group G] [PseudoMetricSpace G]

/-- A map `f : G → G` is *`K`-Lipschitz at `1`* if `dist 1 (f g) ≤ K * dist 1 g` for all `g : G`. -/
def IsLipschitzAtOne (f : G → G) (K : ℝ) : Prop :=
  ∀ g : G, dist (1 : G) (f g) ≤ K * dist 1 g

theorem isLipschitzAtOne_def (f : G → G) (K : ℝ) :
    IsLipschitzAtOne f K = ∀ g : G, dist (1 : G) (f g) ≤ K * dist 1 g := by rw [IsLipschitzAtOne]
@[simp, grind =] theorem isLipschitzAtOne_iff {f : G → G} {K : ℝ} :
    IsLipschitzAtOne f K ↔ ∀ g : G, dist (1 : G) (f g) ≤ K * dist 1 g := Iff.rfl

variable {H₁ H₂ : Subgroup G}

/-- Identifying `G ⧸ H₂` with `H₁` via `splitQuotientEquiv`, `H₁ ↪ G` is an intrinsically
`K`-Lipschitz section of `splitProjLeftSub` iff the induced section `G ⧸ H₂ → G` is an
intrinsically `K`-Lipschitz section of `QuotientGroup.mk`. -/
theorem isIntrinsicallyLipschitz_leftSection_iff (hsplit : IsGroupSplitting H₁ H₂) {K : ℝ} :
    IsIntrinsicallyLipschitz (splitProjLeftSub hsplit) (Subtype.val : H₁ → G) K ↔
      IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H₂)
        (fun q ↦ (splitQuotientEquiv hsplit q : G)) K := by
  have hli₁ : LeftInverse (splitProjLeftSub hsplit) (Subtype.val : H₁ → G) :=
    fun h₁ ↦ Subtype.ext (splitProjLeft_of_mem_left hsplit h₁.2)
  have hli₂ : LeftInverse (QuotientGroup.mk : G → G ⧸ H₂)
      (fun q ↦ (splitQuotientEquiv hsplit q : G)) := fun q ↦ by
    simpa only [splitQuotientEquiv_symm_apply] using (splitQuotientEquiv hsplit).symm_apply_apply q
  rw [isIntrinsicallyLipschitz_iff, isIntrinsicallyLipschitz_quotient_iff_dist_coset]
  refine ⟨fun ⟨_, hK, h⟩ ↦ ⟨hli₂, hK, fun g₁ g₂ ↦ ?_⟩,
    fun ⟨_, hK, h⟩ ↦ ⟨hli₁, hK, fun h₁ h₁' ↦ ?_⟩⟩
  · have h' := h (splitProjLeftSub hsplit g₁) (splitProjLeftSub hsplit g₂)
    rw [preimage_splitProjLeftSub_singleton] at h'
    simpa only [splitQuotientEquiv_mk, coe_splitProjLeftSub,
      ← coset_eq_splitProjLeft_coset hsplit g₂] using h'
  · rw [preimage_splitProjLeftSub_singleton]
    simpa only [splitQuotientEquiv_mk, coe_splitProjLeftSub,
      splitProjLeft_of_mem_left hsplit h₁.2, splitProjLeft_of_mem_left hsplit h₁'.2] using
      h (h₁ : G) (h₁' : G)

/-- Equivalence of the intrinsic `K`-Lipschitz property of `H₁ ↪ G`, the `K`-Lipschitz property
of `π_{H₁}` at `1`, and the coset-distance inequality for a group splitting `G = H₁ · H₂`. -/
theorem splitProjLeft_isLipschitzAtOne_tfae (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) {K : ℝ} (hK : 1 ≤ K) :
    List.TFAE
      [ IsIntrinsicallyLipschitz (splitProjLeftSub hsplit) (Subtype.val : H₁ → G) K,
        IsLipschitzAtOne (splitProjLeft hsplit) K,
        ∀ g : G, dist (1 : G) (splitProjLeft hsplit g) ≤ K * infDist 1 ((g * ·) '' (H₂ : Set G)) ]
    := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  tfae_have 1 → 3 := fun h g ↦ by
    have h' := h.dist_le_mul_infDist 1 (splitProjLeftSub hsplit g)
    rwa [preimage_splitProjLeftSub_singleton, coe_splitProjLeftSub,
      ← coset_eq_splitProjLeft_coset hsplit g] at h'
  tfae_have 3 → 2 := fun h g ↦ (h g).trans <|
    mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem ⟨1, H₂.one_mem, mul_one g⟩) hKpos.le
  tfae_have 2 → 1 := fun h ↦ by
    refine isIntrinsicallyLipschitz_iff.mpr
      ⟨fun h₁ ↦ Subtype.ext (splitProjLeft_of_mem_left hsplit h₁.2), hK, fun h₁ h₁' ↦ ?_⟩
    rw [preimage_splitProjLeftSub_singleton, ← inv_mul_le_iff₀ hKpos]
    have hne : (((h₁' : G) * ·) '' (H₂ : Set G)).Nonempty := ⟨(h₁' : G), 1, H₂.one_mem, mul_one _⟩
    refine (le_infDist hne).mpr ?_; rintro _ ⟨h₂, hh₂, rfl⟩; rw [inv_mul_le_iff₀ hKpos]
    have hproj : splitProjLeft hsplit (((h₁ : G)⁻¹ * (h₁' : G)) * h₂) = (h₁ : G)⁻¹ * (h₁' : G) :=
      (splitProj_unique hsplit (H₁.mul_mem (H₁.inv_mem h₁.2) h₁'.2) hh₂ rfl).1
    rw [dist_eq_one_inv_mul hd (h₁ : G) (h₁' : G), ← hproj,
      dist_eq_one_inv_mul hd (h₁ : G), ← mul_assoc]
    exact h _
  tfae_finish

/-! #### Distance Identities and General-Splitting Implications -/

theorem dist_eq_dist_one_splitProjRight (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    dist g (splitProjLeft hsplit g) = dist 1 (splitProjRight hsplit g) := by
  set n := splitProjLeft hsplit g; set k := splitProjRight hsplit g
  have hg : g = n * k := (splitProjLeft_mul_splitProjRight hsplit g).symm
  rw [hg, ← mul_one n, mul_assoc, one_mul, dist_mul_left_eq hd, dist_comm]
theorem dist_splitProjRight_eq_inv_mul (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    dist g (splitProjRight hsplit g) = dist 1 (g⁻¹ * splitProjRight hsplit g) :=
  dist_eq_one_inv_mul hd g (splitProjRight hsplit g)
theorem dist_splitProjRight_eq_conj (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    dist g (splitProjRight hsplit g) =
      dist 1 ((splitProjRight hsplit g)⁻¹ * splitProjLeft hsplit g * splitProjRight hsplit g) := by
  rw [dist_splitProjRight_eq_inv_mul hd hsplit g]
  set n := splitProjLeft hsplit g; set k := splitProjRight hsplit g
  have hg : g = n * k := (splitProjLeft_mul_splitProjRight hsplit g).symm
  have hinv : g⁻¹ * k = (k⁻¹ * n * k)⁻¹ := by rw [hg]; group
  rw [hinv, dist_one_inv hd]

theorem infDist_normal_le_dist_one_splitProjRight (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    infDist g (H₁ : Set G) ≤ dist 1 (splitProjRight hsplit g) := by
  rw [← dist_eq_dist_one_splitProjRight hd hsplit g]
  exact infDist_le_dist_of_mem (splitProjLeft_mem hsplit g)
theorem infDist_right_le_dist_one_conj (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    infDist g (H₂ : Set G) ≤
      dist 1 ((splitProjRight hsplit g)⁻¹ * splitProjLeft hsplit g * splitProjRight hsplit g) := by
  rw [← dist_splitProjRight_eq_conj hd hsplit g]
  exact infDist_le_dist_of_mem (splitProjRight_mem hsplit g)
theorem dist_one_le_conj_add_splitProjRight (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    dist 1 g ≤
      dist 1 ((splitProjRight hsplit g)⁻¹ * splitProjLeft hsplit g * splitProjRight hsplit g) +
        dist 1 (splitProjRight hsplit g) := by
  rw [← dist_splitProjRight_eq_conj hd hsplit g, dist_comm g, add_comm]; exact dist_triangle _ _ _

theorem isLipschitzAtOne_splitProjRight_of_lipschitz (hsplit : IsGroupSplitting H₁ H₂) {C : ℝ}
    (h : ∀ g p : G, dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) :
    IsLipschitzAtOne (splitProjRight hsplit) C := fun g ↦ by
  simpa only [splitProjRight_one] using h 1 g
theorem isLipschitzAtOne_splitProjLeft_of_infDist_inv (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g : G, dist 1 (splitProjLeft hsplit g) ≤ C * infDist g⁻¹ (H₂ : Set G)) :
    IsLipschitzAtOne (splitProjLeft hsplit) C := fun g ↦
  (h g).trans <| (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem H₂.one_mem) hC).trans_eq <| by
    rw [dist_comm, dist_one_inv hd]
theorem isLipschitzAtOne_splitProjRight_of_infDist (hsplit : IsGroupSplitting H₁ H₂) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ g : G, dist 1 (splitProjRight hsplit g) ≤ C * infDist g (H₁ : Set G)) :
    IsLipschitzAtOne (splitProjRight hsplit) C := fun g ↦
  (h g).trans <| (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem H₁.one_mem) hC).trans_eq <| by
    rw [dist_comm]
theorem conj_splitProjLeft_le_of_infDist (hsplit : IsGroupSplitting H₁ H₂) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g : G,
      dist 1 ((splitProjRight hsplit g)⁻¹ * splitProjLeft hsplit g * splitProjRight hsplit g) ≤
        C * infDist g (H₂ : Set G)) :
    ∀ g : G,
      dist 1 ((splitProjRight hsplit g)⁻¹ * splitProjLeft hsplit g * splitProjRight hsplit g) ≤
        C * dist 1 g := fun g ↦
  (h g).trans <| (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem H₂.one_mem) hC).trans_eq <| by
    rw [dist_comm]

theorem dist_one_splitProjLeft_le (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    dist 1 (splitProjLeft hsplit g) ≤ dist 1 g + dist 1 (splitProjRight hsplit g) := by
  rw [← dist_eq_dist_one_splitProjRight hd hsplit g]; exact dist_triangle _ _ _
theorem dist_one_splitProjRight_le (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    (hsplit : IsGroupSplitting H₁ H₂) (g : G) :
    dist 1 (splitProjRight hsplit g) ≤ dist 1 (splitProjLeft hsplit g) + dist 1 g := by
  set n := splitProjLeft hsplit g; set k := splitProjRight hsplit g
  have hnk : dist n⁻¹ k = dist 1 g := by
    rw [← dist_mul_left_eq hd n n⁻¹ k, mul_inv_cancel, splitProjLeft_mul_splitProjRight]
  exact (dist_triangle 1 n⁻¹ k).trans_eq (by rw [dist_one_inv hd, hnk])

/-! #### Eight-Way Equivalence for Semidirect Metric Groups -/

/-- Eight-way equivalence characterizing when a semidirect metric group `G = N · H` (`N` normal)
has Lipschitz splitting projections. -/
theorem semidirect_lipschitzAtOne_tfae (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    {N H : Subgroup G} [hN : N.Normal] (hsplit : IsGroupSplitting N H) :
    List.TFAE
      [ ∃ C₁ > 0, ∀ g p : G,
          dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C₁ * dist g p,
        ∃ C₂ > 0, ∀ g : G,
          dist 1 (splitProjRight hsplit g) + dist 1 (splitProjLeft hsplit g) ≤ C₂ * dist 1 g,
        ∃ C₃ > 0, IsLipschitzAtOne (splitProjLeft hsplit) C₃,
        ∃ C₄ > 0, IsLipschitzAtOne (splitProjRight hsplit) C₄,
        ∃ C₅ > 0, ∀ g : G, dist 1 (splitProjLeft hsplit g) ≤ C₅ * infDist g⁻¹ (H : Set G),
        ∃ C₆ > 0, ∀ g : G, dist 1 (splitProjRight hsplit g) ≤ C₆ * infDist g (N : Set G),
        ∃ C₇ > 0, ∀ g : G,
          dist 1 ((splitProjRight hsplit g)⁻¹ * splitProjLeft hsplit g * splitProjRight hsplit g) ≤
            C₇ * dist 1 g,
        ∃ C₈ > 0, ∀ g : G,
          dist 1 ((splitProjRight hsplit g)⁻¹ * splitProjLeft hsplit g * splitProjRight hsplit g) ≤
            C₈ * infDist g (H : Set G) ] := by
  tfae_have 1 → 4 := fun ⟨C, hC, h⟩ ↦ ⟨C, hC, isLipschitzAtOne_splitProjRight_of_lipschitz hsplit h⟩
  tfae_have 4 → 1 := fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun g p ↦ by
    rw [dist_eq_one_inv_mul hd (splitProjRight hsplit g), ← splitProjRight_inv,
      ← splitProjRight_mul, dist_eq_one_inv_mul hd g p]; exact h (g⁻¹ * p)⟩
  tfae_have 2 → 3 := fun ⟨C, hC, h⟩ ↦
    ⟨C, hC, fun g ↦ (le_add_of_nonneg_left dist_nonneg).trans (h g)⟩
  tfae_have 2 → 4 := fun ⟨C, hC, h⟩ ↦
    ⟨C, hC, fun g ↦ (le_add_of_nonneg_right dist_nonneg).trans (h g)⟩
  tfae_have 3 → 2 := fun ⟨C, hC, h⟩ ↦
    ⟨2 * C + 1, by linarith, fun g ↦ by linarith [dist_one_splitProjRight_le hd hsplit g, h g]⟩
  tfae_have 4 → 2 := fun ⟨C, hC, h⟩ ↦
    ⟨2 * C + 1, by linarith, fun g ↦ by linarith [dist_one_splitProjLeft_le hd hsplit g, h g]⟩
  tfae_have 5 → 3 := fun ⟨C, hC, h⟩ ↦
    ⟨C, hC, isLipschitzAtOne_splitProjLeft_of_infDist_inv hd hsplit hC.le h⟩
  tfae_have 3 → 5 := fun ⟨C, _, h⟩ ↦ by
    refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left 1 C), fun g ↦ ?_⟩
    have hLip : IsLipschitzAtOne (splitProjLeft hsplit) (max 1 C) := fun x ↦
      (h x).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) dist_nonneg)
    have hcoset : ∀ x : G, dist (1 : G) (splitProjLeft hsplit x) ≤
        max 1 C * infDist 1 ((x * ·) '' (H : Set G)) :=
      ((splitProjLeft_isLipschitzAtOne_tfae hd hsplit (le_max_left 1 C)).out 2 3).mp hLip
    simpa only [infDist_one_coset_eq_inv hd H g] using hcoset g
  tfae_have 6 → 4 := fun ⟨C, hC, h⟩ ↦
    ⟨C, hC, isLipschitzAtOne_splitProjRight_of_infDist hsplit hC.le h⟩
  tfae_have 4 → 6 := fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun g ↦ by
    rw [← inv_mul_le_iff₀ hC]; refine (le_infDist ⟨1, N.one_mem⟩).mpr fun m hm ↦ ?_
    rw [inv_mul_le_iff₀ hC, ← splitProjRight_mem_normal_mul hsplit (N.inv_mem hm) g,
      dist_comm g m, dist_eq_one_inv_mul hd m g]; exact h (m⁻¹ * g)⟩
  tfae_have 2 → 7 := fun ⟨C, hC, h⟩ ↦ ⟨2 * C, by linarith, fun g ↦ by
    set n := splitProjLeft hsplit g; set k := splitProjRight hsplit g
    have h1 := dist_triangle (1 : G) k⁻¹ (k⁻¹ * n * k)
    have h2 : dist k⁻¹ (k⁻¹ * n * k) = dist 1 (n * k) := by
      rw [← dist_mul_left_eq hd k k⁻¹, mul_inv_cancel, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
        one_mul]
    have h3 : dist 1 (n * k) ≤ dist 1 n + dist 1 k :=
      (dist_triangle 1 n (n * k)).trans_eq (by rw [dist_eq_one_inv_mul hd n, inv_mul_cancel_left])
    linarith [dist_one_inv hd k, h g, (dist_nonneg : (0 : ℝ) ≤ dist 1 n)]⟩
  tfae_have 7 → 4 := fun ⟨C, hC, h⟩ ↦ ⟨1 + C, by linarith, fun g ↦ by
    linarith [dist_triangle (1 : G) g (splitProjRight hsplit g),
      dist_splitProjRight_eq_conj hd hsplit g, h g]⟩
  tfae_have 8 → 7 := fun ⟨C, hC, h⟩ ↦ ⟨C, hC, conj_splitProjLeft_le_of_infDist hsplit hC.le h⟩
  tfae_have 3 → 8 := fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun g ↦ by
    rw [← inv_mul_le_iff₀ hC]; refine (le_infDist ⟨1, H.one_mem⟩).mpr fun l hl ↦ ?_
    rw [inv_mul_le_iff₀ hC]
    set n := splitProjLeft hsplit g; set k := splitProjRight hsplit g
    have hg : g = n * k := (splitProjLeft_mul_splitProjRight hsplit g).symm
    have hconj : k⁻¹ * n⁻¹ * k ∈ N := by
      simpa only [inv_inv] using hN.conj_mem n⁻¹ (N.inv_mem (splitProjLeft_mem hsplit g)) k⁻¹
    have hfac : g⁻¹ * l = (k⁻¹ * n⁻¹ * k) * (k⁻¹ * l) := by rw [hg]; group
    have hproj : splitProjLeft hsplit (g⁻¹ * l) = k⁻¹ * n⁻¹ * k :=
      (splitProj_unique hsplit hconj
        (H.mul_mem (H.inv_mem (splitProjRight_mem hsplit g)) hl) hfac).1
    have hinv : k⁻¹ * n⁻¹ * k = (k⁻¹ * n * k)⁻¹ := by group
    rw [← dist_one_inv hd, ← hinv, ← hproj, dist_eq_one_inv_mul hd g l]; exact h (g⁻¹ * l)⟩
  tfae_finish

end LipschitzAtOne

/-! ### Heisenberg Group Non-Example -/

section HeisenbergNonExample

private lemma heisenbergOne_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ u v = u 0 * v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [mul_comm]

/-- Normal subgroup `N = {g ∈ HeisenbergGroupN 1 | g.x 0 = 0}` of the first Heisenberg group. -/
def heisenbergOneNormal : Subgroup (HeisenbergGroupN 1) where
  carrier := {g : HeisenbergGroupN 1 | g.x 0 = 0}
  mul_mem' {a b} ha hb := by
    change a.x 0 + b.x 0 = 0; change a.x 0 = 0 at ha; change b.x 0 = 0 at hb; linarith
  one_mem' := rfl
  inv_mem' {a} ha := by change -a.x 0 = 0; change a.x 0 = 0 at ha; linarith

/-- Membership characterization for `heisenbergOneNormal`. -/
@[simp, grind =]
theorem mem_heisenbergOneNormal_iff {g : HeisenbergGroupN 1} :
    g ∈ heisenbergOneNormal ↔ g.x 0 = 0 := Iff.rfl

/-- `heisenbergOneNormal` is a normal subgroup of `HeisenbergGroupN 1`. -/
instance heisenbergOneNormal_normal : heisenbergOneNormal.Normal where
  conj_mem n hn g := by rw [mem_heisenbergOneNormal_iff] at hn ⊢; simp [hn]

/-- Non-homogeneous complementary subgroup `H = {g ∈ HeisenbergGroupN 1 | g.y 0 = 0 ∧ g.τ = g.x 0}`
of the first Heisenberg group. -/
def heisenbergOneNonHom : Subgroup (HeisenbergGroupN 1) where
  carrier := {g : HeisenbergGroupN 1 | g.y 0 = 0 ∧ g.τ = g.x 0}
  mul_mem' {a b} ha hb := by
    change a.y 0 = 0 ∧ a.τ = a.x 0 at ha; change b.y 0 = 0 ∧ b.τ = b.x 0 at hb
    have hya : a.y = 0 := by ext i; fin_cases i; exact ha.1
    have hyb : b.y = 0 := by ext i; fin_cases i; exact hb.1
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    change a.τ + b.τ + 2 * (inner ℝ a.x b.y - inner ℝ b.x a.y) = a.x 0 + b.x 0
    simp [ha.2, hb.2, hya, hyb]
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {a} ha := by
    change a.y 0 = 0 ∧ a.τ = a.x 0 at ha; exact ⟨by simp [ha.1], by simp [ha.2]⟩

/-- Membership characterization for `heisenbergOneNonHom`. -/
@[simp, grind =]
theorem mem_heisenbergOneNonHom_iff {g : HeisenbergGroupN 1} :
    g ∈ heisenbergOneNonHom ↔ g.y 0 = 0 ∧ g.τ = g.x 0 := Iff.rfl

/-- `heisenbergOneNonHom` is not closed under Heisenberg dilations. -/
theorem not_dilation_mem_heisenbergOneNonHom :
    ¬ ∀ r : ℝ, 0 < r → ∀ g ∈ heisenbergOneNonHom,
      HeisenbergGroupN.dilation r g ∈ heisenbergOneNonHom := by
  intro h
  let g : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 1, 0, 1⟩
  have hg : g ∈ heisenbergOneNonHom := by simp [g]
  have h2 := h 2 zero_lt_two g hg
  rw [mem_heisenbergOneNonHom_iff] at h2
  have hbad := h2.2
  simp [g] at hbad
  norm_num at hbad

/-- `HeisenbergGroupN 1` splits as `heisenbergOneNormal · heisenbergOneNonHom`. -/
theorem isGroupSplitting_heisenbergOneNonHom :
    IsGroupSplitting heisenbergOneNormal heisenbergOneNonHom := by
  rw [isGroupSplitting_iff]
  refine ⟨fun g ↦ ⟨⟨0, g.y, g.τ - g.x 0 + 2 * g.x 0 * g.y 0⟩, rfl,
    ⟨EuclideanSpace.single 0 (g.x 0), 0, g.x 0⟩, by simp, ?_⟩, ?_⟩
  · ext i
    · fin_cases i; simp
    · fin_cases i; simp
    · simp only [HeisenbergGroupN.mul_τ, heisenbergOne_inner_eq, PiLp.zero_apply,
        PiLp.single_apply, ↓reduceIte]; ring
  · rw [eq_bot_iff]; rintro g ⟨hn, hh⟩; rw [Subgroup.mem_bot]
    change g ∈ heisenbergOneNormal at hn; change g ∈ heisenbergOneNonHom at hh
    rw [mem_heisenbergOneNormal_iff] at hn; rw [mem_heisenbergOneNonHom_iff] at hh
    ext i
    · fin_cases i; simp [hn]
    · fin_cases i; simp [hh.1]
    · simp [hh.2, hn]

/-- Non-example in the first Heisenberg group `HeisenbergGroupN 1` (with its canonical
left-invariant Korányi metric): for `heisenbergOneNormal · heisenbergOneNonHom`, neither
`splitProjLeft` nor `splitProjRight` is Lipschitz at `1`, even locally on `ball 1 r`. -/
theorem heisenbergOne_nonExample_not_lipschitzAtOne :
    ∀ L > 0, ∀ r > 0,
      (∃ g ∈ Metric.ball (1 : HeisenbergGroupN 1) r,
        L * dist 1 g < dist 1 (splitProjLeft isGroupSplitting_heisenbergOneNonHom g)) ∧
      (∃ g ∈ Metric.ball (1 : HeisenbergGroupN 1) r,
        L * dist 1 g < dist 1 (splitProjRight isGroupSplitting_heisenbergOneNonHom g)) := by
  intro L hL r hr
  set t : ℝ := min (r / 2) (1 / (2 * L ^ 2))
  have ht_pos : 0 < t := lt_min (half_pos hr) (div_pos one_pos (mul_pos two_pos (sq_pos_of_pos hL)))
  let g : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 t, 0, 0⟩
  have hfac : g = ⟨0, 0, -t⟩ * ⟨EuclideanSpace.single 0 t, 0, t⟩ := by
    ext i
    · fin_cases i; simp [g]
    · fin_cases i; simp [g]
    · simp [g, HeisenbergGroupN.mul_τ]
  have hproj := splitProj_unique isGroupSplitting_heisenbergOneNonHom (g := g)
    (h₁ := ⟨0, 0, -t⟩) (h₂ := ⟨EuclideanSpace.single 0 t, 0, t⟩) rfl (by simp) hfac
  have hg_dist : dist (1 : HeisenbergGroupN 1) g = t := by
    rw [HeisenbergGroupN.dist_one_left]
    have hpow : HeisenbergGroupN.koranyiNorm g ^ 4 = t ^ 4 := by
      rw [HeisenbergGroupN.koranyiNorm_pow_four]
      simp [g, PiLp.norm_single, Real.norm_eq_abs, sq_abs]; ring
    exact (pow_left_inj₀ (HeisenbergGroupN.koranyiNorm_nonneg g) ht_pos.le
      (by norm_num : 4 ≠ 0)).mp hpow
  have hg_ball : g ∈ Metric.ball (1 : HeisenbergGroupN 1) r := by
    rw [Metric.mem_ball, dist_comm, hg_dist]; exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hL_lt_sqrt : L * t < Real.sqrt t := by
    have h1 : 2 * L ^ 2 * t ≤ 1 :=
      (le_div_iff₀' (mul_pos two_pos (sq_pos_of_pos hL))).mp (min_le_right _ _)
    have hsq : (L * t) ^ 2 < t := by nlinarith
    nlinarith [Real.sq_sqrt ht_pos.le, Real.sqrt_nonneg t, mul_nonneg hL.le ht_pos.le]
  have hleft : dist (1 : HeisenbergGroupN 1)
      (splitProjLeft isGroupSplitting_heisenbergOneNonHom g) = Real.sqrt t := by
    rw [hproj.1, HeisenbergGroupN.dist_one_left]
    have hpow : HeisenbergGroupN.koranyiNorm (⟨0, 0, -t⟩ : HeisenbergGroupN 1) ^ 4 =
        Real.sqrt t ^ 4 := by
      rw [HeisenbergGroupN.koranyiNorm_pow_four]
      have hsq : Real.sqrt t ^ 4 = t ^ 2 := by
        calc Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 := by ring
          _ = t ^ 2 := by rw [Real.sq_sqrt ht_pos.le]
      simp [hsq]
    exact (pow_left_inj₀ (HeisenbergGroupN.koranyiNorm_nonneg _) (Real.sqrt_nonneg t)
      (by norm_num : 4 ≠ 0)).mp hpow
  have hright : Real.sqrt t ≤
      dist (1 : HeisenbergGroupN 1) (splitProjRight isGroupSplitting_heisenbergOneNonHom g) := by
    rw [hproj.2, HeisenbergGroupN.dist_one_left]
    have hτ := HeisenbergGroupN.abs_τ_le_koranyiNorm_sq
      (⟨EuclideanSpace.single 0 t, 0, t⟩ : HeisenbergGroupN 1)
    rw [abs_of_pos ht_pos] at hτ
    exact (Real.sqrt_le_iff.mpr ⟨HeisenbergGroupN.koranyiNorm_nonneg _, hτ⟩)
  exact ⟨⟨g, hg_ball, by rw [hg_dist, hleft]; exact hL_lt_sqrt⟩,
    ⟨g, hg_ball, by rw [hg_dist]; exact hL_lt_sqrt.trans_le hright⟩⟩

end HeisenbergNonExample

end Papers.arxiv_2205_02086
