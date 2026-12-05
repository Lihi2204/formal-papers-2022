module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.RootSystem.Defs
public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
public import Mathlib.LinearAlgebra.RootSystem.RootPositive
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import Papers.arxiv_2210_03111.VSystemDefs

/-!
# Weyl Root Systems and Subsystems of Euclidean Trigonometric V-Systems

This module proves under standard Lean axioms that crystallographic root systems equipped with
Weyl-invariant multiplicities form Euclidean trigonometric $\vee$-systems, and that every
non-isotropic subsystem of a Euclidean trigonometric $\vee$-system is again a Euclidean
trigonometric $\vee$-system on its linear span.

## Main declarations

- `Papers.«arxiv-2210.03111».rootFinset`: finite set of roots of a finite root pairing in $V$.
- `Papers.«arxiv-2210.03111».isEuclideanTrigVSystem_of_reflection_invariant`,
  `Papers.«arxiv-2210.03111».isEuclideanTrigVSystem_of_weylInvariant`: crystallographic root
  systems with reflection- or Weyl-invariant multiplicities and invariant bilinear form are
  Euclidean trigonometric $\vee$-systems.
- `Papers.«arxiv-2210.03111».subsystemSpanFinset`,
  `Papers.«arxiv-2210.03111».IsSubsystem.eq_subsystemOfSubspace_span`: intrinsic preimage
  configuration in $\langle \mathcal{B} \rangle$ and canonical subspace-intersection identity
  $\mathcal{B} = \mathcal{A} \cap \langle \mathcal{B} \rangle$.
- `Papers.«arxiv-2210.03111».IsNonIsotropicSubsystem.isEuclideanTrigVSystem`: every non-isotropic
  subsystem of a Euclidean trigonometric $\vee$-system is a Euclidean trigonometric $\vee$-system.

## Source correspondence

- Proposition `\label{root system is Euclidean}` (`main.tex:451-492`)
- Section 3, Theorem `\label{isotropic Euclid v-sys. is v-sys.}` (`main.tex:515-548`)

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_03111

open scoped BigOperators

noncomputable section

/-! ### Crystallographic Root Systems as Euclidean Trigonometric V-Systems -/

section RootSystems

variable {ι V N : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N]

/-- Finite set $\mathcal{R} = \{\alpha_i \mid i \in \iota\} \subset V$ of roots of a finite root
pairing. -/
def rootFinset (P : RootPairing ι ℂ V N) : Finset V :=
  by classical exact Finset.univ.image P.root

@[simp]
theorem mem_rootFinset {P : RootPairing ι ℂ V N} {x : V} :
    x ∈ rootFinset P ↔ ∃ i : ι, P.root i = x := by
  classical
  simp [rootFinset]

/-- A crystallographic root pairing equipped with a reflection-invariant bilinear form and a
reflection-invariant multiplicity function forms a Euclidean trigonometric $\vee$-system. -/
theorem isEuclideanTrigVSystem_of_reflection_invariant (P : RootPairing ι ℂ V N)
    [P.IsCrystallographic] (B : LinearMap.BilinForm ℂ V)
    (hB : ∀ i : ι, ∀ x y : V, B (P.reflection i x) (P.reflection i y) = B x y)
    (c : V → ℂ) (hc : ∀ i : ι, ∀ x ∈ rootFinset P, c (P.reflection i x) = c x) :
    IsEuclideanTrigVSystem B (rootFinset P) c := by
  classical
  rw [isEuclideanTrigVSystem_iff]
  refine ⟨?_, ?_⟩
  · intro α hα
    rcases mem_rootFinset.mp hα with ⟨i, rfl⟩
    exact P.ne_zero i
  · intro α hα β hβ hncol
    rcases mem_rootFinset.mp hα with ⟨i, rfl⟩
    let s : V → V := P.reflection i
    have hs_inv : ∀ x : V, s (s x) = x := P.reflection_same i
    have hs_root : ∀ x ∈ rootFinset P, s x ∈ rootFinset P := by
      intro x hx
      rcases mem_rootFinset.mp hx with ⟨j, rfl⟩
      exact mem_rootFinset.mpr ⟨P.reflectionPerm i j, P.root_reflectionPerm i j⟩
    have hs_diff : ∀ x ∈ rootFinset P, ∃ m : ℤ, x - s x = m • P.root i := by
      intro x hx
      rcases mem_rootFinset.mp hx with ⟨j, rfl⟩
      refine ⟨P.pairingIn ℤ j i, ?_⟩
      have hrefl := P.reflection_apply_root' ℤ (i := i) (j := j)
      dsimp only [s]
      rw [hrefl]
      abel
    have hs_mem : ∀ γ ∈ alphaString (rootFinset P) (P.root i) β,
        s γ ∈ alphaString (rootFinset P) (P.root i) β := by
      intro γ hγ
      rw [mem_alphaString] at hγ ⊢
      refine ⟨hs_root γ hγ.1, ?_, ?_⟩
      · intro hcol
        apply hγ.2.1
        rw [isCollinear_iff] at hcol ⊢
        rcases hcol with ⟨k, hk, hsk⟩
        refine ⟨-k, neg_ne_zero.mpr hk, ?_⟩
        calc γ = s (s γ) := (hs_inv γ).symm
          _ = s (k • P.root i) := by rw [hsk]
          _ = k • s (P.root i) := map_smul (P.reflection i) k (P.root i)
          _ = (-k) • P.root i := by
            dsimp only [s]
            rw [P.reflection_apply_self, smul_neg, neg_smul]
      · rcases hs_diff γ hγ.1 with ⟨m, hm⟩
        have hrel : InSameAlphaString (P.root i) (s γ) γ := by
          rw [inSameAlphaString_iff]
          exact ⟨-m, Or.inr (by rw [← neg_sub, hm, neg_zsmul])⟩
        exact hrel.trans hγ.2.2
    let term : V → ⋀[ℂ]^2 V := fun γ ↦ c γ • B (P.root i) γ • wedge2 (P.root i) γ
    have hbij : ∑ γ ∈ alphaString (rootFinset P) (P.root i) β, term (s γ) =
        ∑ γ ∈ alphaString (rootFinset P) (P.root i) β, term γ := by
      refine Finset.sum_bij (fun γ _ ↦ s γ) hs_mem
        (fun γ₁ _ γ₂ _ h ↦ by rw [← hs_inv γ₁, h, hs_inv γ₂])
        (fun γ hγ ↦ ⟨s γ, hs_mem γ hγ, hs_inv γ⟩)
        (fun _ _ ↦ rfl)
    have hterm_neg : ∀ γ ∈ alphaString (rootFinset P) (P.root i) β,
        term (s γ) = -term γ := by
      intro γ hγ
      have hγ_root : γ ∈ rootFinset P := (mem_alphaString.mp hγ).1
      have hB_neg : B (P.root i) (s γ) = -B (P.root i) γ := by
        calc B (P.root i) (s γ)
            = B (P.reflection i (P.root i)) (P.reflection i (P.reflection i γ)) :=
              (hB i _ _).symm
          _ = B (-P.root i) γ := by rw [P.reflection_apply_self, P.reflection_same]
          _ = -B (P.root i) γ := by simp
      rcases hs_diff γ hγ_root with ⟨m, hm⟩
      have hsγ_eq : s γ = γ - m • P.root i := eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hm).symm
      have hw : wedge2 (P.root i) (s γ) = wedge2 (P.root i) γ := by
        rw [hsγ_eq, sub_eq_add_neg, wedge2_add_right, wedge2_neg_right,
          wedge2_zsmul_right, wedge2_self, smul_zero, neg_zero, add_zero]
      dsimp only [term]
      have hcγ : c (s γ) = c γ := hc i γ hγ_root
      rw [hcγ, hB_neg, hw]
      module
    have hsum_neg : ∑ γ ∈ alphaString (rootFinset P) (P.root i) β, term (s γ) =
        -∑ γ ∈ alphaString (rootFinset P) (P.root i) β, term γ := by
      rw [Finset.sum_congr rfl hterm_neg, Finset.sum_neg_distrib]
    have htwo : (2 : ℂ) • ∑ γ ∈ alphaString (rootFinset P) (P.root i) β, term γ = 0 := by
      rw [two_smul]
      calc (∑ γ ∈ alphaString (rootFinset P) (P.root i) β, term γ) +
            ∑ γ ∈ alphaString (rootFinset P) (P.root i) β, term γ
          = (∑ γ ∈ alphaString (rootFinset P) (P.root i) β, term γ) +
              ∑ γ ∈ alphaString (rootFinset P) (P.root i) β, term (s γ) := by rw [hbij]
        _ = 0 := by rw [hsum_neg, add_neg_cancel]
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- A crystallographic root system equipped with a Weyl-invariant bilinear form and a
Weyl-invariant multiplicity function is a Euclidean trigonometric $\vee$-system. -/
theorem isEuclideanTrigVSystem_of_weylInvariant (P : RootPairing ι ℂ V N)
    [P.IsCrystallographic] (B : P.InvariantForm) (c : V → ℂ)
    (hc : ∀ (g : P.weylGroup) (x : V), c (g • x) = c x) :
    IsEuclideanTrigVSystem B.form (rootFinset P) c := by
  refine isEuclideanTrigVSystem_of_reflection_invariant P B.form
    (fun i x y ↦ B.apply_reflection_reflection (i := i) x y) c (fun i x _ ↦ ?_)
  have hg := hc (RootPairing.weylGroup.ofIdx P i) x
  rwa [RootPairing.weylGroup.ofIdx_smul] at hg

end RootSystems

/-! ### Subsystems of Euclidean Trigonometric V-Systems -/

section Subsystems

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Every subsystem $\mathcal{B} \subseteq \mathcal{A}$ coincides with the intersection
$\mathcal{A} \cap \langle \mathcal{B} \rangle$ with its own $\mathbb{C}$-linear span. -/
theorem IsSubsystem.eq_subsystemOfSubspace_span {A B_sub : Finset V}
    (hsub : IsSubsystem A B_sub) :
    B_sub = subsystemOfSubspace A (Submodule.span ℂ (B_sub : Set V)) := by
  rw [isSubsystem_iff] at hsub
  rcases hsub with ⟨W₀, hW₀⟩
  have hspan_le : Submodule.span ℂ (B_sub : Set V) ≤ W₀ :=
    Submodule.span_le.mpr fun x hx ↦ (hW₀ x).mp hx |>.2
  ext α
  rw [mem_subsystemOfSubspace]
  refine ⟨fun hα ↦ ⟨(hW₀ α).mp hα |>.1, Submodule.subset_span hα⟩, ?_⟩
  rintro ⟨hαA, hαSpan⟩
  exact (hW₀ α).mpr ⟨hαA, hspan_le hαSpan⟩

/-- Finite configuration in $\langle \mathcal{B} \rangle$ obtained by viewing the vectors of
$\mathcal{B}$ inside their $\mathbb{C}$-linear span. -/
def subsystemSpanFinset (B_sub : Finset V) : Finset (Submodule.span ℂ (B_sub : Set V)) :=
  B_sub.attach.map
    { toFun := fun x ↦ ⟨x.1, Submodule.subset_span x.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h) }

@[simp]
theorem mem_subsystemSpanFinset {B_sub : Finset V}
    {w : Submodule.span ℂ (B_sub : Set V)} :
    w ∈ subsystemSpanFinset B_sub ↔ w.1 ∈ B_sub := by
  rw [subsystemSpanFinset, Finset.mem_map]
  refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ x.2, fun hw ↦ ⟨⟨w.1, hw⟩, Finset.mem_attach _ _, ?_⟩⟩
  exact Subtype.ext rfl

private lemma isCollinear_subtype_iff {W : Submodule ℂ V} {u v : W} :
    IsCollinear u v ↔ IsCollinear u.1 v.1 := by
  simp only [isCollinear_iff]
  refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, congrArg Subtype.val h⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨k, hk, Subtype.ext h⟩⟩

private lemma inSameAlphaString_subtype_iff {W : Submodule ℂ V} {α u v : W} :
    InSameAlphaString α u v ↔ InSameAlphaString α.1 u.1 v.1 := by
  simp only [inSameAlphaString_iff]
  refine ⟨fun ⟨m, h⟩ ↦ ⟨m, h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩, ?_⟩
  rintro ⟨m, hsum | hdiff⟩
  · exact ⟨m, Or.inl (Subtype.ext hsum)⟩
  · exact ⟨m, Or.inr (Subtype.ext hdiff)⟩

/-- Any subsystem $\mathcal{B} \subseteq \mathcal{A}$ of a Euclidean trigonometric $\vee$-system
inherits the Euclidean trigonometric $\vee$-system string identities on its linear span
$\langle \mathcal{B} \rangle$. -/
theorem IsSubsystem.isEuclideanTrigVSystem_span {B : LinearMap.BilinForm ℂ V}
    {A B_sub : Finset V} {c : V → ℂ} (hsys : IsEuclideanTrigVSystem B A c)
    (hsub : IsSubsystem A B_sub) :
    IsEuclideanTrigVSystem (B.restrict (Submodule.span ℂ (B_sub : Set V)))
      (subsystemSpanFinset B_sub) (fun w ↦ c w.1) := by
  classical
  let W := Submodule.span ℂ (B_sub : Set V)
  have hB_eq : B_sub = subsystemOfSubspace A W := hsub.eq_subsystemOfSubspace_span
  have hB_sub_A : ∀ x ∈ B_sub, x ∈ A := fun x hx ↦ by
    rw [hB_eq, mem_subsystemOfSubspace] at hx
    exact hx.1
  rw [isEuclideanTrigVSystem_iff] at hsys ⊢
  refine ⟨?_, ?_⟩
  · intro w hw h0
    have hwA : w.1 ∈ A := hB_sub_A w.1 (mem_subsystemSpanFinset.mp hw)
    exact hsys.1 w.1 hwA (congrArg Subtype.val h0)
  · intro α hα β hβ hncol
    have hαB : α.1 ∈ B_sub := mem_subsystemSpanFinset.mp hα
    have hβB : β.1 ∈ B_sub := mem_subsystemSpanFinset.mp hβ
    have hαA : α.1 ∈ A := hB_sub_A α.1 hαB
    have hβA : β.1 ∈ A := hB_sub_A β.1 hβB
    have hncolV : ¬IsCollinear β.1 α.1 := fun hc ↦ hncol (isCollinear_subtype_iff.mpr hc)
    have hinj : Function.Injective (exteriorPower.map 2 W.subtype) :=
      exteriorPower.map_injective_field W.injective_subtype
    apply hinj
    rw [map_zero, map_sum]
    have hstr_mem : ∀ γ ∈ alphaString A α.1 β.1, γ ∈ W := by
      intro γ hγ
      have hrel := (mem_alphaString.mp hγ).2.2
      rw [inSameAlphaString_iff] at hrel
      rcases hrel with ⟨m, hsum | hdiff⟩
      · have hγ_eq : γ = m • α.1 - β.1 := eq_sub_of_add_eq hsum
        rw [hγ_eq]
        exact W.sub_mem (zsmul_mem α.2 m) β.2
      · have hγ_eq : γ = m • α.1 + β.1 := sub_eq_iff_eq_add.mp hdiff
        rw [hγ_eq]
        exact W.add_mem (zsmul_mem α.2 m) β.2
    have hbij : ∑ w ∈ alphaString (subsystemSpanFinset B_sub) α β,
          (exteriorPower.map 2 W.subtype)
            (c w.1 • (B.restrict W) α w • wedge2 α w) =
        ∑ γ ∈ alphaString A α.1 β.1, c γ • B α.1 γ • wedge2 α.1 γ := by
      refine Finset.sum_bij (fun w _ ↦ w.1) ?_ ?_ ?_ ?_
      · intro w hw
        rw [mem_alphaString] at hw ⊢
        exact ⟨hB_sub_A w.1 (mem_subsystemSpanFinset.mp hw.1),
          fun hc ↦ hw.2.1 (isCollinear_subtype_iff.mpr hc),
          inSameAlphaString_subtype_iff.mp hw.2.2⟩
      · intro w₁ _ w₂ _ h
        exact Subtype.ext h
      · intro γ hγ
        have hγW : γ ∈ W := hstr_mem γ hγ
        have hγA : γ ∈ A := (mem_alphaString.mp hγ).1
        have hγB : γ ∈ B_sub := by
          rw [hB_eq, mem_subsystemOfSubspace]
          exact ⟨hγA, hγW⟩
        refine ⟨⟨γ, hγW⟩, ?_, rfl⟩
        rw [mem_alphaString] at hγ ⊢
        exact ⟨mem_subsystemSpanFinset.mpr hγB,
          fun hc ↦ hγ.2.1 (isCollinear_subtype_iff.mp hc),
          inSameAlphaString_subtype_iff.mpr hγ.2.2⟩
      · intro w _
        rw [map_smul, map_smul, LinearMap.BilinForm.restrict_apply, wedge2_def,
          exteriorPower.map_apply_ιMulti, wedge2_def]
        exact congrArg (fun u ↦ c w.1 • B α.1 w.1 • exteriorPower.ιMulti ℂ 2 u)
          (by ext r; fin_cases r <;> rfl)
    rw [hbij]
    exact hsys.2 α.1 hαA β.1 hβA hncolV

/-- Every non-isotropic subsystem $\mathcal{B} \subseteq \mathcal{A}$ of a Euclidean trigonometric
$\vee$-system is a Euclidean trigonometric $\vee$-system on the Euclidean space
$(\langle \mathcal{B} \rangle, B|_{\langle \mathcal{B} \rangle})$. -/
theorem IsNonIsotropicSubsystem.isEuclideanTrigVSystem {B : LinearMap.BilinForm ℂ V}
    {A B_sub : Finset V} {c : V → ℂ} (hsys : IsEuclideanTrigVSystem B A c)
    (hsub : IsNonIsotropicSubsystem B A B_sub) :
    (B.restrict (Submodule.span ℂ (B_sub : Set V))).Nondegenerate ∧
      IsEuclideanTrigVSystem (B.restrict (Submodule.span ℂ (B_sub : Set V)))
        (subsystemSpanFinset B_sub) (fun w ↦ c w.1) := by
  rw [isNonIsotropicSubsystem_iff] at hsub
  exact ⟨hsub.2, hsub.1.isEuclideanTrigVSystem_span hsys⟩

end Subsystems

end

end Papers.arxiv_2210_03111
