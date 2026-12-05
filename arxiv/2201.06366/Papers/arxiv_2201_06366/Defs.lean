module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Altunbulak Aksu, İpek Tuvay, "A
   characterization of abelian group codes in terms of their parameters", arXiv:2201.06366,
   https://arxiv.org/abs/2201.06366, DOI: https://doi.org/10.55730/1300-0098.3296. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent


/-!
# Core Definitions and Coding-Theoretic API for Abelian Group Codes

Foundational group-theoretic and group-algebra definitions for `arXiv:2201.06366` (*A
characterization of abelian group codes in terms of their parameters*, Fatma Altunbulak Aksu and
İpek Tuvay): cocyclic subgroups, $G$-isomorphism of subgroups, homocyclic groups, Hamming weights,
weight distributions, dimensions, $G$-equivalence of group codes, Conditions A, B, and C, subgroup
averaging idempotents $\widehat{H}$, unique prime covers $H^*$, cocyclic idempotents $e_H$, and
the families $\mathcal{I}_{\mathbb{F}_q G}$ and $\mathcal{I}_{\min}(\mathbb{F} G)$.

## Main declarations

- `IsCocyclic`, `IsGIsomorphic`, `IsHomocyclic`: group-theoretic predicates for cocyclic
  subgroups, $G$-isomorphic subgroups, and finite homocyclic groups.
- `coeffFunLinearMap`, `codeOfIdeal`, `wordWeight`, `idealWeight`, `idealWeightDist`, `idealDim`,
  `IsGEquivalent`, `ConditionA`, `ConditionB`, `ConditionC`: coding-theoretic parameters,
  $G$-equivalence, invariance lemmas, and Conditions A, B, and C.
- `subgroupIdem`, `cocyclicPrimeLift`, `cocyclicCover`, `cocyclicIdem`, `cocyclicIdeal`,
  `cocyclicIdealSet`, `nontrivialCharIdealSet`: group-algebra idempotents and ideal families.
-/

public section

namespace Papers.arxiv_2201_06366

/-! ### 1. Group-Theoretic Predicates -/

section GroupPredicates

/-- A subgroup $H \le G$ is *cocyclic* if $H$ is normal in $G$, $H \ne G$, and $G / H$ is
cyclic. -/
def IsCocyclic {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ (_ : H.Normal), H ≠ ⊤ ∧ IsCyclic (G ⧸ H)

theorem isCocyclic_def {G : Type*} [Group G] (H : Subgroup G) :
    IsCocyclic H = ∃ (_ : H.Normal), H ≠ ⊤ ∧ IsCyclic (G ⧸ H) :=
  (rfl)

theorem isCocyclic_iff_of_normal {G : Type*} [Group G] {H : Subgroup G} [hN : H.Normal] :
    IsCocyclic H ↔ H ≠ ⊤ ∧ IsCyclic (G ⧸ H) :=
  ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hN, h1, h2⟩⟩

@[simp]
theorem isCocyclic_iff_of_comm {G : Type*} [CommGroup G] {H : Subgroup G} :
    IsCocyclic H ↔ H ≠ ⊤ ∧ IsCyclic (G ⧸ H) :=
  ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨inferInstance, h1, h2⟩⟩

theorem IsCocyclic.normal {G : Type*} [Group G] {H : Subgroup G} (h : IsCocyclic H) :
    H.Normal :=
  h.choose

theorem IsCocyclic.ne_top {G : Type*} [Group G] {H : Subgroup G} (h : IsCocyclic H) :
    H ≠ ⊤ :=
  h.choose_spec.1

theorem IsCocyclic.isCyclic_quotient {G : Type*} [Group G] {H : Subgroup G}
    (h : IsCocyclic H) :
    let _ := h.normal
    IsCyclic (G ⧸ H) :=
  h.choose_spec.2

/-- Two subgroups $H, K \le G$ are *$G$-isomorphic* if there exists an automorphism
$\theta \in \mathrm{Aut}(G)$ with $\theta(H) = K$. -/
def IsGIsomorphic {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  ∃ θ : MulAut G, H.map θ.toMonoidHom = K

theorem isGIsomorphic_def {G : Type*} [Group G] (H K : Subgroup G) :
    IsGIsomorphic H K = ∃ θ : MulAut G, H.map θ.toMonoidHom = K :=
  (rfl)

theorem isGIsomorphic_iff {G : Type*} [Group G] {H K : Subgroup G} :
    IsGIsomorphic H K ↔ ∃ θ : MulAut G, H.map θ.toMonoidHom = K :=
  Iff.rfl

@[refl]
theorem IsGIsomorphic.refl {G : Type*} [Group G] (H : Subgroup G) : IsGIsomorphic H H :=
  ⟨1, Subgroup.map_id H⟩

@[symm]
theorem IsGIsomorphic.symm {G : Type*} [Group G] {H K : Subgroup G} (h : IsGIsomorphic H K) :
    IsGIsomorphic K H := by
  obtain ⟨θ, rfl⟩ := h
  refine ⟨θ.symm, ?_⟩
  rw [Subgroup.map_map]
  ext x
  simp

@[trans]
theorem IsGIsomorphic.trans {G : Type*} [Group G] {H K L : Subgroup G}
    (h1 : IsGIsomorphic H K) (h2 : IsGIsomorphic K L) : IsGIsomorphic H L := by
  obtain ⟨θ₁, rfl⟩ := h1
  obtain ⟨θ₂, rfl⟩ := h2
  refine ⟨θ₁.trans θ₂, ?_⟩
  rw [Subgroup.map_map]
  rfl

theorem IsGIsomorphic.nonempty_mulEquiv {G : Type*} [Group G] {H K : Subgroup G}
    (h : IsGIsomorphic H K) : Nonempty (H ≃* K) := by
  obtain ⟨θ, rfl⟩ := h
  exact ⟨θ.subgroupMap H⟩

theorem IsGIsomorphic.card_eq {G : Type*} [Group G] {H K : Subgroup G}
    (h : IsGIsomorphic H K) : Nat.card H = Nat.card K := by
  obtain ⟨e⟩ := h.nonempty_mulEquiv
  exact Nat.card_congr e.toEquiv

theorem IsGIsomorphic.isCocyclic_iff {G : Type*} [Group G] {H K : Subgroup G}
    (h : IsGIsomorphic H K) : IsCocyclic H ↔ IsCocyclic K := by
  obtain ⟨θ, rfl⟩ := h
  constructor
  · rintro ⟨hN, hne, hcyc⟩
    have hN' : (H.map θ.toMonoidHom).Normal := hN.map θ.toMonoidHom θ.surjective
    refine ⟨hN', fun htop ↦ hne ?_, ?_⟩
    · ext x
      simp only [Subgroup.mem_top, iff_true]
      have hx : θ x ∈ H.map θ.toMonoidHom := htop ▸ Subgroup.mem_top (θ x)
      rcases hx with ⟨y, hy, hyx⟩
      exact θ.injective hyx ▸ hy
    · exact isCyclic_of_surjective _
        (QuotientGroup.congr H (H.map θ.toMonoidHom) θ rfl).surjective
  · rintro ⟨hN', hne, hcyc⟩
    have hN : H.Normal := by
      have hmap := hN'.map θ.symm.toMonoidHom θ.symm.surjective
      have heq : (H.map θ.toMonoidHom).map θ.symm.toMonoidHom = H := by
        rw [Subgroup.map_map]
        ext x
        simp
      rwa [heq] at hmap
    refine ⟨hN, fun htop ↦ hne ?_, ?_⟩
    · subst htop
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_top, true_and]
      exact iff_true_intro ⟨θ.symm x, by simp⟩
    · exact isCyclic_of_surjective _
        (QuotientGroup.congr H (H.map θ.toMonoidHom) θ rfl).symm.surjective

/-- A finite group $G$ is *homocyclic* if it is isomorphic to a direct product of pairwise
isomorphic finite cyclic groups $(\mathbb{Z}/n\mathbb{Z})^k$ ($0 < n$). -/
def IsHomocyclic (G : Type*) [Group G] : Prop :=
  ∃ (k n : ℕ), 0 < n ∧ Nonempty (G ≃* (Fin k → Multiplicative (ZMod n)))

theorem isHomocyclic_def (G : Type*) [Group G] :
    IsHomocyclic G =
      ∃ (k n : ℕ), 0 < n ∧ Nonempty (G ≃* (Fin k → Multiplicative (ZMod n))) :=
  (rfl)

theorem isHomocyclic_iff (G : Type*) [Group G] :
    IsHomocyclic G ↔
      ∃ (k n : ℕ), 0 < n ∧ Nonempty (G ≃* (Fin k → Multiplicative (ZMod n))) :=
  Iff.rfl

theorem IsHomocyclic.congr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : IsHomocyclic G) : IsHomocyclic H := by
  obtain ⟨k, n, hn, ⟨φ⟩⟩ := hG
  exact ⟨k, n, hn, ⟨e.symm.trans φ⟩⟩

end GroupPredicates

/-! ### 2. Coding-Theoretic Parameters and Conditions A, B, C -/

section CodingParameters

/-- Linear embedding of the group algebra `MonoidAlgebra F G` into the word space `G → F`. -/
noncomputable def coeffFunLinearMap (F G : Type*) [Semiring F] :
    MonoidAlgebra F G →ₗ[F] (G → F) where
  toFun x g := x.coeff g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeffFunLinearMap_def (F G : Type*) [Semiring F] :
    ⇑(coeffFunLinearMap F G) = fun x g ↦ x.coeff g :=
  (rfl)

@[simp]
theorem coeffFunLinearMap_apply (F G : Type*) [Semiring F]
    (x : MonoidAlgebra F G) (g : G) :
    coeffFunLinearMap F G x g = x.coeff g :=
  (rfl)

theorem coeffFunLinearMap_injective (F G : Type*) [Semiring F] :
    Function.Injective (coeffFunLinearMap F G) := by
  intro x y h
  ext g
  exact congrFun h g

/-- Linear equivalence between `MonoidAlgebra F G` and `G → F` on a finite type `G`. -/
noncomputable def funCoeffLinearEquiv (F G : Type*) [Semiring F] [Fintype G] :
    MonoidAlgebra F G ≃ₗ[F] (G → F) :=
  (MonoidAlgebra.coeffLinearEquiv F).trans (Finsupp.linearEquivFunOnFinite F F G)

theorem funCoeffLinearEquiv_def (F G : Type*) [Semiring F] [Fintype G] :
    funCoeffLinearEquiv F G =
      (MonoidAlgebra.coeffLinearEquiv F).trans (Finsupp.linearEquivFunOnFinite F F G) :=
  (rfl)

@[simp]
theorem funCoeffLinearEquiv_apply (F G : Type*) [Semiring F] [Fintype G]
    (x : MonoidAlgebra F G) (g : G) :
    funCoeffLinearEquiv F G x g = x.coeff g :=
  (rfl)

/-- Linear code in `G → F` associated to an ideal `I` of the group algebra `MonoidAlgebra F G`. -/
noncomputable def codeOfIdeal {F G : Type*} [Field F] [Monoid G]
    (I : Ideal (MonoidAlgebra F G)) : TauCeti.LinearCode F G :=
  (I.restrictScalars F).map (coeffFunLinearMap F G)

theorem codeOfIdeal_def {F G : Type*} [Field F] [Monoid G]
    (I : Ideal (MonoidAlgebra F G)) :
    codeOfIdeal I = (I.restrictScalars F).map (coeffFunLinearMap F G) :=
  (rfl)

@[simp]
theorem mem_codeOfIdeal_iff {F G : Type*} [Field F] [Monoid G]
    {I : Ideal (MonoidAlgebra F G)} {x : MonoidAlgebra F G} :
    coeffFunLinearMap F G x ∈ codeOfIdeal I ↔ x ∈ I := by
  rw [codeOfIdeal_def, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ coeffFunLinearMap_injective F G hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

theorem mem_codeOfIdeal_iff_exists {F G : Type*} [Field F] [Monoid G]
    {I : Ideal (MonoidAlgebra F G)} {f : G → F} :
    f ∈ codeOfIdeal I ↔ ∃ x ∈ I, coeffFunLinearMap F G x = f := by
  rw [codeOfIdeal_def, Submodule.mem_map]
  rfl

/-- Hamming weight $w(\alpha) = |\mathrm{supp}(\alpha)|$ of a group-algebra element
$\alpha \in \mathbb{F}G$. -/
noncomputable def wordWeight {F G : Type*} [Field F] [Fintype G]
    (x : MonoidAlgebra F G) : ℕ := by
  classical
  exact hammingNorm (fun g : G ↦ x.coeff g)

theorem wordWeight_def {F G : Type*} [Field F] [Fintype G]
    (x : MonoidAlgebra F G) :
    wordWeight x = (by classical exact hammingNorm (fun g : G ↦ x.coeff g)) :=
  (rfl)

theorem wordWeight_eq_card_support {F G : Type*} [Field F] [Fintype G]
    (x : MonoidAlgebra F G) :
    wordWeight x = x.coeff.support.card := by
  classical
  rw [wordWeight_def, hammingNorm]
  congr 1
  ext g
  simp

@[simp]
theorem wordWeight_zero {F G : Type*} [Field F] [Fintype G] :
    wordWeight (0 : MonoidAlgebra F G) = 0 := by
  rw [wordWeight_eq_card_support]
  simp

@[simp]
theorem wordWeight_eq_zero_iff {F G : Type*} [Field F] [Fintype G]
    {x : MonoidAlgebra F G} :
    wordWeight x = 0 ↔ x = 0 := by
  rw [wordWeight_eq_card_support, Finset.card_eq_zero, Finsupp.support_eq_empty,
    MonoidAlgebra.coeff_eq_zero]

@[simp]
theorem wordWeight_pos_iff {F G : Type*} [Field F] [Fintype G]
    {x : MonoidAlgebra F G} :
    0 < wordWeight x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, wordWeight_eq_zero_iff]

/-- Minimum Hamming weight $w(I) = \min \{w(\alpha) \mid \alpha \in I, \alpha \ne 0\}$ of an
ideal $I \subseteq \mathbb{F}G$ (with `0` for the zero ideal). -/
noncomputable def idealWeight {F G : Type*} [Field F] [Monoid G] [Fintype G]
    (I : Ideal (MonoidAlgebra F G)) : ℕ := by
  classical
  exact Set.hammingMinDist (codeOfIdeal I : Set (G → F))

theorem idealWeight_def {F G : Type*} [Field F] [Monoid G] [Fintype G]
    (I : Ideal (MonoidAlgebra F G)) :
    idealWeight I = (by classical exact Set.hammingMinDist (codeOfIdeal I : Set (G → F))) :=
  (rfl)

theorem idealWeight_eq_sInf {F G : Type*} [Field F] [Monoid G] [Fintype G]
    (I : Ideal (MonoidAlgebra F G)) :
    idealWeight I = sInf {d | ∃ x ∈ I, x ≠ 0 ∧ wordWeight x = d} := by
  classical
  rw [idealWeight_def]
  have hsub : (codeOfIdeal I : Set (G → F)) =
      ((codeOfIdeal I).toAddSubgroup : Set (G → F)) :=
    rfl
  rw [hsub, Set.hammingMinDist_eq_sInf_hammingNorm]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Submodule.mem_toAddSubgroup, mem_codeOfIdeal_iff_exists]
  constructor
  · rintro ⟨f, ⟨x, hx, rfl⟩, hf0, rfl⟩
    refine ⟨x, hx, fun hx0 ↦ hf0 (by simp [hx0]), ?_⟩
    rw [wordWeight_def]
    congr 1
  · rintro ⟨x, hx, hx0, rfl⟩
    refine ⟨coeffFunLinearMap F G x, ⟨x, hx, rfl⟩, ?_, ?_⟩
    · intro h0
      exact hx0 (coeffFunLinearMap_injective F G (by simpa using h0))
    · rw [wordWeight_def]
      congr 1

theorem idealWeight_le {F G : Type*} [Field F] [Monoid G] [Fintype G]
    {I : Ideal (MonoidAlgebra F G)} {x : MonoidAlgebra F G} (hx : x ∈ I) (hx0 : x ≠ 0) :
    idealWeight I ≤ wordWeight x := by
  rw [idealWeight_eq_sInf]
  exact Nat.sInf_le ⟨x, hx, hx0, rfl⟩

theorem exists_wordWeight_eq_idealWeight {F G : Type*} [Field F] [Monoid G] [Fintype G]
    {I : Ideal (MonoidAlgebra F G)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧ wordWeight x = idealWeight I := by
  have hne : {d | ∃ x ∈ I, x ≠ 0 ∧ wordWeight x = d}.Nonempty := by
    obtain ⟨⟨x, hx⟩, hx0⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hI)
    exact ⟨wordWeight x, x, hx, fun h ↦ hx0 (Subtype.ext h), rfl⟩
  rw [idealWeight_eq_sInf]
  exact Nat.sInf_mem hne

theorem le_idealWeight_iff {F G : Type*} [Field F] [Monoid G] [Fintype G]
    {I : Ideal (MonoidAlgebra F G)} (hI : I ≠ ⊥) {d : ℕ} :
    d ≤ idealWeight I ↔ ∀ x ∈ I, x ≠ 0 → d ≤ wordWeight x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (idealWeight_le hx hx0), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hwx⟩ := exists_wordWeight_eq_idealWeight hI
  exact hwx ▸ hd x hx hx0

/-- Weight distribution $w \mapsto |\{\alpha \in I \mid w(\alpha) = w\}|$ of an ideal
$I \subseteq \mathbb{F}G$. -/
noncomputable def idealWeightDist {F G : Type*} [Field F] [Monoid G] [Fintype G]
    (I : Ideal (MonoidAlgebra F G)) (w : ℕ) : ℕ := by
  classical
  exact Set.weightDistribution (codeOfIdeal I : Set (G → F)) w

theorem idealWeightDist_def {F G : Type*} [Field F] [Monoid G] [Fintype G]
    (I : Ideal (MonoidAlgebra F G)) (w : ℕ) :
    idealWeightDist I w =
      (by classical exact Set.weightDistribution (codeOfIdeal I : Set (G → F)) w) :=
  (rfl)

theorem idealWeightDist_eq_card {F G : Type*} [Field F] [Monoid G] [Fintype G]
    (I : Ideal (MonoidAlgebra F G)) (w : ℕ) :
    idealWeightDist I w = Nat.card {x : MonoidAlgebra F G // x ∈ I ∧ wordWeight x = w} := by
  classical
  rw [idealWeightDist_def, Set.weightDistribution_def]
  let e := funCoeffLinearEquiv F G
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x ↦ ?_)).symm
  simp only [SetLike.mem_coe]
  have heq : coeffFunLinearMap F G x = e.toEquiv x := rfl
  rw [← heq, mem_codeOfIdeal_iff, wordWeight_def]
  simp only [coeffFunLinearMap_def]

/-- Dimension $\dim_{\mathbb{F}}(I)$ of an ideal $I \subseteq \mathbb{F}G$ over $\mathbb{F}$. -/
noncomputable def idealDim (F : Type*) {G : Type*} [Field F] [Monoid G]
    (I : Ideal (MonoidAlgebra F G)) : ℕ :=
  Module.finrank F I

theorem idealDim_def (F : Type*) {G : Type*} [Field F] [Monoid G]
    (I : Ideal (MonoidAlgebra F G)) :
    idealDim F I = Module.finrank F I :=
  (rfl)

/-- Two ideals $I, J \subseteq \mathbb{F}G$ are *$G$-equivalent* if there is a group automorphism
$\varphi \in \mathrm{Aut}(G)$ whose linear extension to $\mathbb{F}G$ maps $I$ onto $J$. -/
def IsGEquivalent {F G : Type*} [Field F] [Group G] (I J : Ideal (MonoidAlgebra F G)) : Prop :=
  ∃ φ : MulAut G, I.map (MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom) = J

theorem isGEquivalent_def {F G : Type*} [Field F] [Group G]
    (I J : Ideal (MonoidAlgebra F G)) :
    IsGEquivalent I J =
      ∃ φ : MulAut G, I.map (MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom) = J :=
  (rfl)

theorem isGEquivalent_iff {F G : Type*} [Field F] [Group G]
    {I J : Ideal (MonoidAlgebra F G)} :
    IsGEquivalent I J ↔
      ∃ φ : MulAut G, I.map (MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom) = J :=
  Iff.rfl

theorem mem_map_mapDomainRingHom_iff {F G H : Type*} [Field F] [Group G] [Group H]
    (φ : G ≃* H) (I : Ideal (MonoidAlgebra F G)) (y : MonoidAlgebra F H) :
    y ∈ I.map (MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom) ↔
      ∃ x ∈ I, MonoidAlgebra.mapDomain φ x = y := by
  let J : Ideal (MonoidAlgebra F H) :=
    { carrier := {z | ∃ x ∈ I, MonoidAlgebra.mapDomain φ x = z}
      zero_mem' := ⟨0, I.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ + x₂, I.add_mem hx₁ hx₂, MonoidAlgebra.mapDomain_add _ _ _⟩
      smul_mem' := by
        rintro s _ ⟨x, hx, rfl⟩
        refine ⟨MonoidAlgebra.mapDomain φ.symm s * x, I.mul_mem_left _ hx, ?_⟩
        change MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom
          (MonoidAlgebra.mapDomain φ.symm s * x) = s * MonoidAlgebra.mapDomain φ x
        rw [map_mul]
        congr 1
        simp [MonoidAlgebra.mapDomain_mapDomain] }
  have hIJ : I.map (MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom) = J := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact ⟨x, hx, rfl⟩
    · rintro z ⟨x, hx, rfl⟩
      exact Ideal.mem_map_of_mem _ hx
  rw [hIJ]
  rfl

@[refl]
theorem IsGEquivalent.refl {F G : Type*} [Field F] [Group G]
    (I : Ideal (MonoidAlgebra F G)) : IsGEquivalent I I := by
  refine ⟨1, ?_⟩
  ext y
  rw [mem_map_mapDomainRingHom_iff]
  have hid : (⇑(1 : MulAut G) : G → G) = id := rfl
  simp [hid]

@[symm]
theorem IsGEquivalent.symm {F G : Type*} [Field F] [Group G]
    {I J : Ideal (MonoidAlgebra F G)} (h : IsGEquivalent I J) : IsGEquivalent J I := by
  obtain ⟨φ, rfl⟩ := h
  refine ⟨φ.symm, ?_⟩
  ext x
  rw [mem_map_mapDomainRingHom_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_map_mapDomainRingHom_iff] at hy
    rcases hy with ⟨z, hz, rfl⟩
    simpa [MonoidAlgebra.mapDomain_mapDomain] using hz
  · intro hx
    refine ⟨MonoidAlgebra.mapDomain φ x, ?_, ?_⟩
    · rw [mem_map_mapDomainRingHom_iff]
      exact ⟨x, hx, rfl⟩
    · simp [MonoidAlgebra.mapDomain_mapDomain]

@[trans]
theorem IsGEquivalent.trans {F G : Type*} [Field F] [Group G]
    {I J K : Ideal (MonoidAlgebra F G)} (h1 : IsGEquivalent I J) (h2 : IsGEquivalent J K) :
    IsGEquivalent I K := by
  obtain ⟨φ₁, rfl⟩ := h1
  obtain ⟨φ₂, rfl⟩ := h2
  refine ⟨φ₁.trans φ₂, ?_⟩
  rw [Ideal.map_map, ← MonoidAlgebra.mapDomainRingHom_comp]
  rfl

theorem IsGEquivalent.isPermutationEquivalent {F G : Type*} [Field F] [Group G]
    {I J : Ideal (MonoidAlgebra F G)} (h : IsGEquivalent I J) :
    TauCeti.IsPermutationEquivalent (codeOfIdeal I) (codeOfIdeal J) := by
  obtain ⟨φ, rfl⟩ := h
  refine TauCeti.isPermutationEquivalent_iff.mpr ⟨φ.toEquiv, ?_⟩
  ext f
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply,
    mem_codeOfIdeal_iff_exists, mem_map_mapDomainRingHom_iff]
  constructor
  · rintro ⟨g, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨MonoidAlgebra.mapDomain φ x, ⟨x, hx, rfl⟩, funext fun y ↦ ?_⟩
    rw [coeffFunLinearMap_apply]
    change (MonoidAlgebra.mapDomainRingEquiv F φ x).coeff y = x.coeff (φ.symm y)
    rw [MonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
    rfl
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨coeffFunLinearMap F G x, ⟨x, hx, rfl⟩, funext fun z ↦ ?_⟩
    rw [coeffFunLinearMap_apply]
    change x.coeff (φ.symm z) = (MonoidAlgebra.mapDomainRingEquiv F φ x).coeff z
    rw [MonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
    rfl

theorem IsGEquivalent.idealWeight_eq {F G : Type*} [Field F] [Group G] [Fintype G]
    {I J : Ideal (MonoidAlgebra F G)} (h : IsGEquivalent I J) :
    idealWeight I = idealWeight J := by
  classical
  exact h.isPermutationEquivalent.hammingMinDist_eq

theorem IsGEquivalent.idealWeightDist_eq {F G : Type*} [Field F] [Group G] [Fintype G]
    {I J : Ideal (MonoidAlgebra F G)} (h : IsGEquivalent I J) :
    idealWeightDist I = idealWeightDist J := by
  classical
  ext w
  exact h.isPermutationEquivalent.weightDistribution_eq w

theorem IsGEquivalent.idealDim_eq {F G : Type*} [Field F] [Group G]
    {I J : Ideal (MonoidAlgebra F G)} (h : IsGEquivalent I J) :
    idealDim F I = idealDim F J := by
  obtain ⟨φ, rfl⟩ := h
  let f : MonoidAlgebra F G ≃ₗ[F] MonoidAlgebra F G :=
    { toFun := MonoidAlgebra.mapDomain φ
      invFun := MonoidAlgebra.mapDomain φ.symm
      left_inv := fun x ↦ by simp [MonoidAlgebra.mapDomain_mapDomain]
      right_inv := fun x ↦ by simp [MonoidAlgebra.mapDomain_mapDomain]
      map_add' := MonoidAlgebra.mapDomain_add _
      map_smul' := fun c x ↦ by
        ext g
        change (MonoidAlgebra.mapDomainRingEquiv F φ (c • x)).coeff g =
          c * (MonoidAlgebra.mapDomainRingEquiv F φ x).coeff g
        rw [MonoidAlgebra.coeff_mapDomainRingEquiv, MonoidAlgebra.coeff_mapDomainRingEquiv,
          Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
        simp }
  have himg : (I.restrictScalars F).map f.toLinearMap =
      ((I.map (MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom)).restrictScalars F) := by
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.restrictScalars_mem,
      mem_map_mapDomainRingHom_iff]
    rfl
  rw [idealDim_def, idealDim_def]
  have h1 : Module.finrank F I = Module.finrank F (I.restrictScalars F) := rfl
  have h2 : Module.finrank F (I.map (MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom)) =
      Module.finrank F
        ((I.map (MonoidAlgebra.mapDomainRingHom F φ.toMonoidHom)).restrictScalars F) :=
    rfl
  rw [h1, h2, ← himg]
  exact (f.submoduleMap (I.restrictScalars F)).finrank_eq

/-- **Condition A** on a family $\mathcal{I}$ of ideals in $\mathbb{F}_q G$: two codes in
$\mathcal{I}$ are $G$-equivalent if and only if they have the same minimum weight. -/
def ConditionA {F G : Type*} [Field F] [Group G] [Fintype G]
    (S : Set (Ideal (MonoidAlgebra F G))) : Prop :=
  ∀ I₁ ∈ S, ∀ I₂ ∈ S, IsGEquivalent I₁ I₂ ↔ idealWeight I₁ = idealWeight I₂

theorem conditionA_def {F G : Type*} [Field F] [Group G] [Fintype G]
    (S : Set (Ideal (MonoidAlgebra F G))) :
    ConditionA S =
      (∀ I₁ ∈ S, ∀ I₂ ∈ S, IsGEquivalent I₁ I₂ ↔ idealWeight I₁ = idealWeight I₂) :=
  (rfl)

theorem conditionA_iff {F G : Type*} [Field F] [Group G] [Fintype G]
    {S : Set (Ideal (MonoidAlgebra F G))} :
    ConditionA S ↔
      ∀ I₁ ∈ S, ∀ I₂ ∈ S, IsGEquivalent I₁ I₂ ↔ idealWeight I₁ = idealWeight I₂ :=
  Iff.rfl

/-- **Condition B** on a family $\mathcal{I}$ of ideals in $\mathbb{F}_q G$: two codes in
$\mathcal{I}$ are $G$-equivalent if and only if they have the identical weight distribution. -/
def ConditionB {F G : Type*} [Field F] [Group G] [Fintype G]
    (S : Set (Ideal (MonoidAlgebra F G))) : Prop :=
  ∀ I₁ ∈ S, ∀ I₂ ∈ S, IsGEquivalent I₁ I₂ ↔ idealWeightDist I₁ = idealWeightDist I₂

theorem conditionB_def {F G : Type*} [Field F] [Group G] [Fintype G]
    (S : Set (Ideal (MonoidAlgebra F G))) :
    ConditionB S =
      (∀ I₁ ∈ S, ∀ I₂ ∈ S, IsGEquivalent I₁ I₂ ↔ idealWeightDist I₁ = idealWeightDist I₂) :=
  (rfl)

theorem conditionB_iff {F G : Type*} [Field F] [Group G] [Fintype G]
    {S : Set (Ideal (MonoidAlgebra F G))} :
    ConditionB S ↔
      ∀ I₁ ∈ S, ∀ I₂ ∈ S, IsGEquivalent I₁ I₂ ↔ idealWeightDist I₁ = idealWeightDist I₂ :=
  Iff.rfl

/-- **Condition C** on a family $\mathcal{I}$ of ideals in $\mathbb{F}_q G$: two codes in
$\mathcal{I}$ are $G$-equivalent if and only if they have the same dimension. -/
def ConditionC {F G : Type*} [Field F] [Group G]
    (S : Set (Ideal (MonoidAlgebra F G))) : Prop :=
  ∀ I₁ ∈ S, ∀ I₂ ∈ S, IsGEquivalent I₁ I₂ ↔ idealDim F I₁ = idealDim F I₂

theorem conditionC_def {F G : Type*} [Field F] [Group G]
    (S : Set (Ideal (MonoidAlgebra F G))) :
    ConditionC S =
      (∀ I₁ ∈ S, ∀ I₂ ∈ S, IsGEquivalent I₁ I₂ ↔ idealDim F I₁ = idealDim F I₂) :=
  (rfl)

theorem conditionC_iff {F G : Type*} [Field F] [Group G]
    {S : Set (Ideal (MonoidAlgebra F G))} :
    ConditionC S ↔
      ∀ I₁ ∈ S, ∀ I₂ ∈ S, IsGEquivalent I₁ I₂ ↔ idealDim F I₁ = idealDim F I₂ :=
  Iff.rfl

/-- Condition A always implies Condition B on any set of ideals in $\mathbb{F}_q G$. -/
theorem conditionB_of_conditionA {F G : Type*} [Field F] [Finite F] [Group G] [Fintype G]
    {S : Set (Ideal (MonoidAlgebra F G))} (hA : ConditionA S) : ConditionB S := by
  classical
  intro I₁ hI₁ I₂ hI₂
  refine ⟨fun h ↦ h.idealWeightDist_eq, fun hdist ↦ (hA I₁ hI₁ I₂ hI₂).mpr ?_⟩
  have h1 : idealWeight I₁ =
      sInf {w | 0 < w ∧ (codeOfIdeal I₁ : Set (G → F)).weightDistribution w ≠ 0} := by
    rw [idealWeight_def]
    exact Set.hammingMinDist_eq_sInf_weightDistribution
      (E := (codeOfIdeal I₁).toAddSubgroup) (Set.toFinite _)
  have h2 : idealWeight I₂ =
      sInf {w | 0 < w ∧ (codeOfIdeal I₂ : Set (G → F)).weightDistribution w ≠ 0} := by
    rw [idealWeight_def]
    exact Set.hammingMinDist_eq_sInf_weightDistribution
      (E := (codeOfIdeal I₂).toAddSubgroup) (Set.toFinite _)
  have hwd : (codeOfIdeal I₁ : Set (G → F)).weightDistribution =
      (codeOfIdeal I₂ : Set (G → F)).weightDistribution :=
    funext fun w ↦ congrFun hdist w
  rw [h1, h2]
  congr 2
  ext w
  rw [hwd]

end CodingParameters

/-! ### 3. Subgroup Averaging Idempotents, Cocyclic Covers, and Ideal Families -/

section IdempotentsAndIdeals

/-- Subgroup averaging idempotent $\widehat{H} = \frac{1}{|H|} \sum_{h \in H} h$ in
$\mathbb{F}G$. -/
noncomputable def subgroupIdem (F : Type*) {G : Type*} [Field F] [Group G]
    (H : Subgroup G) [Finite H] : MonoidAlgebra F G :=
  let _ := Fintype.ofFinite H
  (Nat.card H : F)⁻¹ • TauCeti.subgroupCharSum (1 : G →* F) H

theorem subgroupIdem_def (F : Type*) {G : Type*} [Field F] [Group G]
    (H : Subgroup G) [Finite H] :
    subgroupIdem F H =
      let _ := Fintype.ofFinite H
      (Nat.card H : F)⁻¹ • TauCeti.subgroupCharSum (1 : G →* F) H :=
  (rfl)

@[simp]
theorem subgroupIdem_coeff (F : Type*) {G : Type*} [Field F] [Group G]
    (H : Subgroup G) [Finite H] [DecidablePred (· ∈ H)] (g : G) :
    (subgroupIdem F H).coeff g = if g ∈ H then (Nat.card H : F)⁻¹ else 0 := by
  let _ := Fintype.ofFinite H
  rw [subgroupIdem_def]
  change (Nat.card H : F)⁻¹ * (TauCeti.subgroupCharSum (1 : G →* F) H).coeff g = _
  rw [TauCeti.subgroupCharSum_coeff]
  split_ifs <;> simp

@[simp]
theorem subgroupIdem_top_eq_charIdempotent (F G : Type*) [Field F] [Group G] [Fintype G] :
    subgroupIdem F (⊤ : Subgroup G) = TauCeti.charIdempotent (1 : G →* Fˣ) := by
  classical
  ext g
  simp [Ring.inverse_eq_inv']

/-- For a subgroup $H \le G$ of an abelian group $G$ and a finite set $T$ of primes, the
subgroup $\{g \in G \mid g^{\prod_{p \in T} p} \in H\}$. -/
def cocyclicPrimeLift (G : Type*) [CommGroup G] (H : Subgroup G) (T : Finset ℕ) :
    Subgroup G :=
  ((QuotientGroup.mk' H).comp (powMonoidHom (∏ p ∈ T, p))).ker

theorem cocyclicPrimeLift_def (G : Type*) [CommGroup G] (H : Subgroup G) (T : Finset ℕ) :
    cocyclicPrimeLift G H T = ((QuotientGroup.mk' H).comp (powMonoidHom (∏ p ∈ T, p))).ker :=
  (rfl)

@[simp]
theorem mem_cocyclicPrimeLift_iff (G : Type*) [CommGroup G] (H : Subgroup G) (T : Finset ℕ)
    (g : G) :
    g ∈ cocyclicPrimeLift G H T ↔ g ^ (∏ p ∈ T, p) ∈ H := by
  rw [cocyclicPrimeLift_def, MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

@[simp]
theorem cocyclicPrimeLift_empty (G : Type*) [CommGroup G] (H : Subgroup G) :
    cocyclicPrimeLift G H ∅ = H := by
  ext g
  simp

/-- For a cocyclic subgroup $H < G$, the unique subgroup $H^* \le G$ containing $H$ with
$[H^* : H] = p$, namely $\{g \in G \mid g^p \in H\}$. -/
def cocyclicCover (G : Type*) [CommGroup G] (p : ℕ) (H : Subgroup G) : Subgroup G :=
  cocyclicPrimeLift G H {p}

theorem cocyclicCover_def (G : Type*) [CommGroup G] (p : ℕ) (H : Subgroup G) :
    cocyclicCover G p H = cocyclicPrimeLift G H {p} :=
  (rfl)

@[simp]
theorem mem_cocyclicCover_iff (G : Type*) [CommGroup G] (p : ℕ) (H : Subgroup G) (g : G) :
    g ∈ cocyclicCover G p H ↔ g ^ p ∈ H := by
  rw [cocyclicCover_def, mem_cocyclicPrimeLift_iff, Finset.prod_singleton]

theorem le_cocyclicPrimeLift (G : Type*) [CommGroup G] (H : Subgroup G) (T : Finset ℕ) :
    H ≤ cocyclicPrimeLift G H T := by
  intro h hh
  rw [mem_cocyclicPrimeLift_iff]
  exact H.pow_mem hh _

theorem le_cocyclicCover (G : Type*) [CommGroup G] (p : ℕ) (H : Subgroup G) :
    H ≤ cocyclicCover G p H :=
  le_cocyclicPrimeLift G H {p}

/-- Cocyclic idempotent $e_H$ in $\mathbb{F}G$ for $H \le G$ (equal to $\widehat{G}$ when $H = G$,
$\widehat{H} - \widehat{H^*}$ when $G$ is a $p$-group and $H < G$ is cocyclic, and
$\prod_i e_{H_{p_i}}$ for composite $G$). -/
noncomputable def cocyclicIdem (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) : MonoidAlgebra F G :=
  ∑ T ∈ H.index.primeFactors.powerset,
    ((-1 : F) ^ T.card) • subgroupIdem F (cocyclicPrimeLift G H T)

theorem cocyclicIdem_def (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) :
    cocyclicIdem F G H =
      ∑ T ∈ H.index.primeFactors.powerset,
        ((-1 : F) ^ T.card) • subgroupIdem F (cocyclicPrimeLift G H T) :=
  (rfl)

@[simp]
theorem cocyclicIdem_top (F G : Type*) [Field F] [CommGroup G] [Fintype G] :
    cocyclicIdem F G (⊤ : Subgroup G) = subgroupIdem F (⊤ : Subgroup G) := by
  rw [cocyclicIdem_def]
  simp only [Subgroup.index_top, Nat.primeFactors_one, Finset.powerset_empty,
    Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul, cocyclicPrimeLift_empty]

/-- Ideal $I_H = (\mathbb{F}G) e_H$ generated by the cocyclic idempotent $e_H$. -/
noncomputable def cocyclicIdeal (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) : Ideal (MonoidAlgebra F G) :=
  Ideal.span {cocyclicIdem F G H}

theorem cocyclicIdeal_def (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) :
    cocyclicIdeal F G H = Ideal.span {cocyclicIdem F G H} :=
  (rfl)

/-- Family $\mathcal{I}_{\mathbb{F}_q G} = \{I_H \mid H < G \text{ cocyclic or } H = G\}$ of
cocyclic group codes in $\mathbb{F}_q G$. -/
def cocyclicIdealSet (F G : Type*) [Field F] [CommGroup G] [Fintype G] :
    Set (Ideal (MonoidAlgebra F G)) :=
  {I | ∃ H : Subgroup G, (IsCocyclic H ∨ H = ⊤) ∧ I = cocyclicIdeal F G H}

theorem cocyclicIdealSet_def (F G : Type*) [Field F] [CommGroup G] [Fintype G] :
    cocyclicIdealSet F G =
      {I | ∃ H : Subgroup G, (IsCocyclic H ∨ H = ⊤) ∧ I = cocyclicIdeal F G H} :=
  (rfl)

@[simp]
theorem mem_cocyclicIdealSet_iff (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (I : Ideal (MonoidAlgebra F G)) :
    I ∈ cocyclicIdealSet F G ↔
      ∃ H : Subgroup G, (IsCocyclic H ∨ H = ⊤) ∧ I = cocyclicIdeal F G H :=
  Iff.rfl

/-- Family $\mathcal{I}_{\min}(\mathbb{F}G)$ of minimal ideals generated by primitive character
idempotents $e_\chi$ for nontrivial characters $\chi \ne 1$ over a splitting field $\mathbb{F}$. -/
noncomputable def nontrivialCharIdealSet (F G : Type*) [Field F] [CommGroup G] [Fintype G] :
    Set (Ideal (MonoidAlgebra F G)) :=
  {I | ∃ χ : G →* Fˣ, χ ≠ 1 ∧ I = Ideal.span {TauCeti.charIdempotent χ}}

theorem nontrivialCharIdealSet_def (F G : Type*) [Field F] [CommGroup G] [Fintype G] :
    nontrivialCharIdealSet F G =
      {I | ∃ χ : G →* Fˣ, χ ≠ 1 ∧ I = Ideal.span {TauCeti.charIdempotent χ}} :=
  (rfl)

@[simp]
theorem mem_nontrivialCharIdealSet_iff (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (I : Ideal (MonoidAlgebra F G)) :
    I ∈ nontrivialCharIdealSet F G ↔
      ∃ χ : G →* Fˣ, χ ≠ 1 ∧ I = Ideal.span {TauCeti.charIdempotent χ} :=
  Iff.rfl

end IdempotentsAndIdeals

end Papers.arxiv_2201_06366
