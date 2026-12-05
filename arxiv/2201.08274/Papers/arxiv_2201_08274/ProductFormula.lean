module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Loukaki and Alexander Moretó,
   "On the number of constituents of products of characters", arXiv:2201.08274,
   https://arxiv.org/abs/2201.08274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.CharacterTable.Constituents
import PaperLib.RepresentationTheory.Character.Center

/-!
# Character Faithfulness, Induced Linear Products, Prime-Index Abelian Normals, and Iso Transport

This module establishes reusable character-theoretic infrastructure for finite groups used in the
analysis of irreducible constituents of character products (`arXiv:2201.08274`):

1. **Faithful characters**: `TauCeti.IsFaithfulChar`, kernel and injectivity characterizations
   (`TauCeti.isFaithfulChar_iff_ker_eq_bot`, `TauCeti.isFaithfulChar_iff_injective`), and
   unique-minimal-normal-subgroup faithfulness criteria
   (`TauCeti.isFaithfulChar_of_unique_min_normal`,
   `TauCeti.isFaithfulChar_of_unique_min_normal_zpowers`,
   `TauCeti.isFaithfulChar_mem_irreducibleCharacters_of_unique_min_normal_zpowers`).
2. **Product formula for induced linear characters**: for a normal subgroup `N ⊴ G`,
   `TauCeti.character_indFDRep_ofLinearCharacter_mul` expresses `(lam^G) * (mu^G)` as the sum of
   induced characters `∑ t : G ⧸ N, ((conjLinearChar t.out lam * mu)^G)`, and
   `TauCeti.irreducibleConstituents_indFDRep_ofLinearCharacter_mul` identifies its irreducible
   constituents when every summand is irreducible.
3. **Abelian normal subgroup of prime index**:
   `TauCeti.exists_indFDRep_ofLinearCharacter_of_normal_abelian_prime_index` shows that if `G` has
   an abelian normal subgroup `N ⊴ G` of prime index `p`, every non-linear complex irreducible
   character `χ` of `G` has degree `p` and is induced from a non-invariant linear character of `N`.
4. **Transport along group isomorphisms**:
   `TauCeti.irreducibleCharacters_comp_mulEquiv_iff`,
   `TauCeti.isFaithfulChar_comp_mulEquiv_iff`, `TauCeti.irreducibleConstituents_comp_mulEquiv`,
   and `TauCeti.card_irreducibleConstituents_comp_mulEquiv`.

## Main declarations

* `TauCeti.IsFaithfulChar`, `TauCeti.isFaithfulChar_def`, `TauCeti.isFaithfulChar_iff`,
  `TauCeti.isFaithfulChar_iff_ker_eq_bot`, `TauCeti.isFaithfulChar_iff_injective`,
  `TauCeti.isFaithfulChar_of_unique_min_normal`,
  `TauCeti.isFaithfulChar_of_unique_min_normal_zpowers`,
  `TauCeti.isFaithfulChar_mem_irreducibleCharacters_of_unique_min_normal_zpowers`.
* `TauCeti.character_indFDRep_ofLinearCharacter_mul`,
  `TauCeti.irreducibleConstituents_indFDRep_ofLinearCharacter_mul`.
* `TauCeti.exists_indFDRep_ofLinearCharacter_of_normal_abelian_prime_index`.
* `TauCeti.irreducibleCharacters_comp_mulEquiv_iff`,
  `TauCeti.isFaithfulChar_comp_mulEquiv_iff`,
  `TauCeti.irreducibleConstituents_comp_mulEquiv`,
  `TauCeti.card_irreducibleConstituents_comp_mulEquiv`.
-/

public section

namespace Papers.arxiv_2201_08274

open TauCeti

open CategoryTheory CategoryTheory.MonoidalCategory

/-! ### Section 1: Faithful Characters -/

section FaithfulCharacters

/-- A complex-valued function `χ : G → ℂ` on a group `G` is **faithful** if `χ g = χ 1` implies
`g = 1`. -/
def IsFaithfulChar {G : Type*} [Group G] (χ : G → ℂ) : Prop :=
  ∀ g : G, χ g = χ 1 → g = 1

/-- Defining formula for `TauCeti.IsFaithfulChar`. -/
theorem isFaithfulChar_def {G : Type*} [Group G] (χ : G → ℂ) :
    IsFaithfulChar χ = ∀ g : G, χ g = χ 1 → g = 1 :=
  (rfl)

/-- Pointwise characterization of `TauCeti.IsFaithfulChar`. -/
@[simp, grind =]
theorem isFaithfulChar_iff {G : Type*} [Group G] (χ : G → ℂ) :
    IsFaithfulChar χ ↔ ∀ g : G, χ g = χ 1 → g = 1 :=
  Iff.rfl

/-- For a finite group `G`, the character of `V : FDRep ℂ G` is faithful if and only if `V.ρ` has
trivial kernel. -/
theorem isFaithfulChar_iff_ker_eq_bot {G : Type*} [Group G] [Finite G] (V : FDRep ℂ G) :
    IsFaithfulChar V.character ↔ V.ρ.ker = ⊥ := by
  rw [isFaithfulChar_iff, FDRep.ker_eq_bot_iff V isOfFinOrder_of_finite]

/-- For a finite group `G`, the character of `V : FDRep ℂ G` is faithful if and only if `V.ρ` is
injective. -/
theorem isFaithfulChar_iff_injective {G : Type*} [Group G] [Finite G] (V : FDRep ℂ G) :
    IsFaithfulChar V.character ↔ Function.Injective V.ρ := by
  rw [isFaithfulChar_iff_ker_eq_bot, MonoidHom.ker_eq_bot_iff]

/-- If a finite group `G` has a unique minimal nontrivial normal subgroup `Z` (contained in every
nontrivial normal subgroup of `G`), then the character of `V : FDRep ℂ G` is faithful if and only
if `V.character` does not agree with `V.character 1` identically on `Z`. -/
theorem isFaithfulChar_of_unique_min_normal {G : Type*} [Group G] [Finite G] {Z : Subgroup G}
    (hZ_le : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → Z ≤ N) (hZ_ne : Z ≠ ⊥) (V : FDRep ℂ G) :
    IsFaithfulChar V.character ↔ ∃ z ∈ Z, V.character z ≠ V.character 1 := by
  constructor
  · intro hfaith
    obtain ⟨z, hz, hz1⟩ : ∃ z ∈ Z, z ≠ 1 := by
      by_contra! hcon
      exact hZ_ne ((Subgroup.eq_bot_iff_forall Z).mpr hcon)
    exact ⟨z, hz, fun hEq ↦ hz1 (hfaith z hEq)⟩
  · rintro ⟨z, hz, hzne⟩
    rw [isFaithfulChar_iff_ker_eq_bot]
    by_contra hker
    have hz_ker : z ∈ V.ρ.ker := hZ_le V.ρ.ker inferInstance hker hz
    exact hzne ((FDRep.mem_ker_iff_char_eq V (isOfFinOrder_of_finite z)).mp hz_ker)

/-- If `z₀ ≠ 1` generates a subgroup contained in every nontrivial normal subgroup of a finite group
`G`, then the character of `V : FDRep ℂ G` is faithful if and only if `V.character z₀ ≠
V.character 1`. -/
theorem isFaithfulChar_of_unique_min_normal_zpowers {G : Type*} [Group G] [Finite G] {z₀ : G}
    (hz₀ : z₀ ≠ 1)
    (hZ_le : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → Subgroup.zpowers z₀ ≤ N)
    (V : FDRep ℂ G) :
    IsFaithfulChar V.character ↔ V.character z₀ ≠ V.character 1 := by
  have hZ_ne : Subgroup.zpowers z₀ ≠ ⊥ := by
    intro hbot
    have hmem : z₀ ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_zpowers z₀
    exact hz₀ (Subgroup.mem_bot.mp hmem)
  constructor
  · intro hfaith hEq
    exact hz₀ (hfaith z₀ hEq)
  · intro hne
    exact (isFaithfulChar_of_unique_min_normal hZ_le hZ_ne V).mpr
      ⟨z₀, Subgroup.mem_zpowers z₀, hne⟩

/-- If `z₀ ≠ 1` generates a subgroup contained in every nontrivial normal subgroup of a finite group
`G`, then an irreducible character `χ ∈ irreducibleCharacters ℂ G` is faithful if and only if
`χ z₀ ≠ χ 1`. -/
theorem isFaithfulChar_mem_irreducibleCharacters_of_unique_min_normal_zpowers {G : Type*} [Group G]
    [Finite G] {z₀ : G} (hz₀ : z₀ ≠ 1)
    (hZ_le : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → Subgroup.zpowers z₀ ≤ N)
    {χ : G → ℂ} (hχ : χ ∈ irreducibleCharacters ℂ G) :
    IsFaithfulChar χ ↔ χ z₀ ≠ χ 1 := by
  obtain ⟨_, ρ, -, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  rw [← FDRep.character_of ρ]
  exact isFaithfulChar_of_unique_min_normal_zpowers hz₀ hZ_le (FDRep.of ρ)

end FaithfulCharacters

/-! ### Section 2: General Product Formula for Induced Linear Characters -/

section ProductFormula

/-- **Product formula for induced linear characters from a normal subgroup**: for `N ⊴ G` of finite
index and linear characters `lam, mu : N →* kˣ`, `(lam^G) * (mu^G)` decomposes as
`∑ t : G ⧸ N, (conjLinearChar t.out lam * mu)^G`. -/
theorem character_indFDRep_ofLinearCharacter_mul {k G : Type*} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] [N.FiniteIndex] [Fintype (G ⧸ N)] (lam mu : N →* kˣ) :
    (indFDRep (FDRep.ofLinearCharacter lam)).character *
        (indFDRep (FDRep.ofLinearCharacter mu)).character =
      ∑ t : G ⧸ N,
        (indFDRep (FDRep.ofLinearCharacter (conjLinearChar t.out lam * mu))).character := by
  funext g
  rw [Pi.mul_apply, Finset.sum_apply]
  by_cases hg : g ∈ N
  · let n : N := ⟨g, hg⟩
    change (indFDRep (FDRep.ofLinearCharacter lam)).character (n : G) *
        (indFDRep (FDRep.ofLinearCharacter mu)).character (n : G) =
      ∑ t : G ⧸ N,
        (indFDRep (FDRep.ofLinearCharacter (conjLinearChar t.out lam * mu))).character (n : G)
    rw [character_indFDRep_ofLinearCharacter_apply_mem,
      character_indFDRep_ofLinearCharacter_apply_mem, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrhs : ∀ u : G ⧸ N,
        (indFDRep (FDRep.ofLinearCharacter (conjLinearChar u.out lam * mu))).character (n : G) =
          ∑ s : G ⧸ N,
            (conjLinearChar (s.out * u.out) lam n : k) * (conjLinearChar s.out mu n : k) :=
      fun u ↦ by
        rw [character_indFDRep_ofLinearCharacter_apply_mem]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [conjLinearChar_mul_char, MonoidHom.mul_apply, Units.val_mul, conjLinearChar_mul]
    simp_rw [hrhs]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun u ↦ ?_
    have hmk : (QuotientGroup.mk (s.out * ((Equiv.mulLeft s⁻¹) u).out) : G ⧸ N) =
        QuotientGroup.mk u.out := by
      change (QuotientGroup.mk (s.out * (s⁻¹ * u).out) : G ⧸ N) = _
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq',
        QuotientGroup.out_eq', mul_inv_cancel_left]
    rw [← conjLinearChar_eq_of_mk_eq hmk]
  · rw [character_indFDRep_eq_zero_of_notMem _ hg, zero_mul]
    exact (Finset.sum_eq_zero fun t _ ↦ character_indFDRep_eq_zero_of_notMem _ hg).symm

/-- When every coset summand `(conjLinearChar t.out lam * mu)^G` is an irreducible character, the
irreducible constituents of `(lam^G) * (mu^G)` are precisely those induced characters. -/
theorem irreducibleConstituents_indFDRep_ofLinearCharacter_mul {k G : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {N : Subgroup G} [N.Normal]
    {lam mu : N →* kˣ}
    (hirr : ∀ t : G ⧸ N,
      (indFDRep (FDRep.ofLinearCharacter (conjLinearChar t.out lam * mu))).character ∈
        irreducibleCharacters k G) :
    irreducibleConstituents k
        ((indFDRep (FDRep.ofLinearCharacter lam)).character *
          (indFDRep (FDRep.ofLinearCharacter mu)).character) =
      Set.range fun t : G ⧸ N ↦
        (indFDRep (FDRep.ofLinearCharacter (conjLinearChar t.out lam * mu))).character := by
  let _ : Fintype (G ⧸ N) := N.fintypeQuotientOfFiniteIndex
  have : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let V : G ⧸ N → FDRep k G := fun t ↦
    indFDRep (FDRep.ofLinearCharacter (conjLinearChar t.out lam * mu))
  rw [character_indFDRep_ofLinearCharacter_mul, irreducibleConstituents_sum_character Finset.univ V]
  ext χ
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_range]
  refine exists_congr fun t ↦ ?_
  rw [irreducibleConstituents_eq_singleton_of_mem (hirr t), Set.mem_singleton_iff, eq_comm]

end ProductFormula

/-! ### Section 3: Non-Linear Irreducible Characters with Prime-Index Abelian Normal Subgroup -/

section PrimeIndexAbelianNormal

open scoped TensorProduct in
/-- If a finite group `G` has an abelian normal subgroup `N ⊴ G` of prime index `p`, then every
irreducible complex character `χ` of `G` either has degree `1` or has degree `p` and is induced
from a linear character `lam : N →* ℂˣ` whose inertia stabilizer is contained in `N`. -/
theorem exists_indFDRep_ofLinearCharacter_of_normal_abelian_prime_index {G : Type*} [Group G]
    [Finite G] {N : Subgroup G} [N.Normal] [IsMulCommutative N] {p : ℕ} [Fact p.Prime]
    (hidx : N.index = p) {χ : G → ℂ} (hχ : χ ∈ irreducibleCharacters ℂ G) :
    χ 1 = 1 ∨
      (χ 1 = (p : ℂ) ∧
        ∃ lam : N →* ℂˣ,
          (∀ g : G, conjLinearChar g lam = lam → g ∈ N) ∧
          χ = (indFDRep (FDRep.ofLinearCharacter lam)).character) := by
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  let W : FDRep ℂ G := FDRep.of ρ
  have hWirr : Representation.IsIrreducible W.ρ := hρ
  have : Simple W := (FDRep.simple_iff_isIrreducible W).mpr hWirr
  have : Nontrivial W := hWirr.nontrivial
  have hdvd : Module.finrank ℂ W ∣ p := by
    rw [← hidx]
    exact W.finrank_dvd_index_of_normal_of_isMulCommutative N
  rcases (Nat.dvd_prime Fact.out).mp hdvd with hdim1 | hdimp
  · left
    rw [← FDRep.character_of ρ, FDRep.char_one, hdim1, Nat.cast_one]
  · right
    have hdeg : ρ.character 1 = (p : ℂ) := by
      rw [← FDRep.character_of ρ, FDRep.char_one, hdimp]
    refine ⟨hdeg, ?_⟩
    obtain ⟨σ, hσ⟩ := Representation.exists_isAtom (W.ρ.comp N.subtype)
    let U : FDRep ℂ N := FDRep.of σ.toRepresentation
    have hUirr : Representation.IsIrreducible U.ρ :=
      Representation.isIrreducible_toRepresentation_of_isAtom hσ
    have : Simple U := (FDRep.simple_iff_isIrreducible U).mpr hUirr
    have hUdim : Module.finrank ℂ U = 1 := by
      have : IsMulCommutative (⊤ : Subgroup N) :=
        IsMulCommutative.of_setLike_mul_comm fun x _ y _ ↦ mul_comm' x y
      have hdvdU := U.finrank_dvd_index_of_normal_of_isMulCommutative (⊤ : Subgroup N)
      rwa [Subgroup.index_top, Nat.dvd_one] at hdvdU
    obtain ⟨lam, ⟨eU⟩⟩ :=
      (Representation.finrank_eq_one_iff_exists_equiv_ofLinearCharacter U.ρ).mp hUdim
    have hUiso : U ≅ FDRep.ofLinearCharacter (k := ℂ) lam := by
      rw [FDRep.ofLinearCharacter_def]
      exact LinearEquiv.toFDRepIso eU.toLinearEquiv fun m v ↦
        Representation.IntertwiningMap.isIntertwining _ _ eU.toIntertwiningMap m v
    let A : FDRep ℂ N := FDRep.ofLinearCharacter lam
    have hW_liesOver : W.LiesOver N.subtype A :=
      (FDRep.liesOver_of_ne_bot W N.subtype hσ.1).of_iso_right hUiso
    have h_inertia_ne_top : inertia A ≠ ⊤ := by
      intro hT
      have hcardQ : Nat.card (G ⧸ N) = p := by
        rw [← Subgroup.index_eq_card, hidx]
      have : Finite (G ⧸ N) := inferInstance
      have : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hcardQ
      have : IsMulCommutative (G ⧸ N) := inferInstance
      obtain ⟨B, -, hExt⟩ := exists_extension_to_top_of_isCyclic_quotient A hT
      have ⟨eB⟩ := hExt
      have hBdim : Module.finrank ℂ B = 1 := by
        calc Module.finrank ℂ B = Module.finrank ℂ (N.resFDRep B) := rfl
          _ = Module.finrank ℂ A := (FDRep.isoToLinearEquiv eB).finrank_eq
          _ = 1 := FDRep.finrank_ofLinearCharacter lam
      obtain ⟨V, hVsimple, ⟨eW⟩⟩ := (gallagher_liesOver_iff hExt W).mp hW_liesOver
      have : Simple V := hVsimple
      have hVdim : Module.finrank ℂ V = 1 := by
        have : IsMulCommutative (⊤ : Subgroup (G ⧸ N)) :=
          IsMulCommutative.of_setLike_mul_comm fun x _ y _ ↦ mul_comm' x y
        have hdvdV := V.finrank_dvd_index_of_normal_of_isMulCommutative (⊤ : Subgroup (G ⧸ N))
        rwa [Subgroup.index_top, Nat.dvd_one] at hdvdV
      have hWdim1 : Module.finrank ℂ W = 1 := by
        rw [← (FDRep.isoToLinearEquiv eW).finrank_eq]
        change Module.finrank ℂ (B ⊗[ℂ] inflFDRep N V) = 1
        rw [Module.finrank_tensorProduct, hBdim, finrank_inflFDRep, hVdim, mul_one]
      have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
      omega
    have h_inertia_idx : (inertia A).index = p := by
      have hdvd_i : (inertia A).index ∣ p := by
        rw [← hidx]
        exact Subgroup.index_dvd_of_le (le_inertia A)
      rcases (Nat.dvd_prime Fact.out).mp hdvd_i with h1 | hp
      · exact absurd (Subgroup.index_eq_one.mp h1) h_inertia_ne_top
      · exact hp
    have h_inertia_le : inertia A ≤ N := by
      have hrel := Subgroup.relIndex_mul_index (le_inertia A)
      rw [h_inertia_idx, hidx] at hrel
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      have hrel1 : N.relIndex (inertia A) = 1 := by nlinarith
      have hsub : N.subgroupOf (inertia A) = ⊤ := Subgroup.index_eq_one.mp hrel1
      intro g hg
      exact Subgroup.mem_subgroupOf.mp (hsub ▸ Subgroup.mem_top (⟨g, hg⟩ : inertia A))
    have hstab : ∀ g : G, conjLinearChar g lam = lam → g ∈ N := by
      intro g hg
      apply h_inertia_le
      have hconj_eq : conjNormalFDRep g A = A := by
        change (Action.res (FGModuleCat ℂ) (MulAut.conjNormal g⁻¹).toMonoidHom).obj
          (FDRep.ofLinearCharacter lam) = FDRep.ofLinearCharacter lam
        rw [FDRep.actionRes_obj_ofLinearCharacter, ← conjLinearChar_def, hg]
      exact mem_inertia_iff.mpr ⟨eqToIso hconj_eq⟩
    refine ⟨lam, hstab, ?_⟩
    obtain ⟨f, hf⟩ := FDRep.liesOver_iff.mp hW_liesOver
    let g : indFDRep A ⟶ W := (FDRep.indResFDRepHomEquiv A W).symm f
    have hg : g ≠ 0 := fun h0 ↦ hf <| by
      have := congrArg (FDRep.indResFDRepHomEquiv A W) h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at this
      exact this
    let gInt : Representation.IntertwiningMap (indFDRep A).ρ W.ρ :=
      g.hom.hom.hom.intertwiningMap_of_isIntertwiningMap _ _ fun x v ↦ by
        simpa using LinearMap.congr_fun (FDRep.hom_hom_hom_comm g x) v
    have hgInt : gInt ≠ 0 := fun h0 ↦ hg <| by
      apply Action.Hom.ext
      apply FGModuleCat.hom_ext
      exact LinearMap.ext fun v ↦ DFunLike.congr_fun h0 v
    have hsurj : Function.Surjective gInt :=
      (hWirr.surjective_or_eq_zero gInt).resolve_right hgInt
    have hdim_eq : Module.finrank ℂ (indFDRep A) = Module.finrank ℂ W := by
      rw [finrank_indFDRep_ofLinearCharacter, hidx, hdimp]
    have hinj : Function.Injective gInt :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj
    let eIso : indFDRep A ≅ W :=
      LinearEquiv.toFDRepIso (LinearEquiv.ofBijective gInt.toLinearMap ⟨hinj, hsurj⟩) fun x v ↦
        Representation.IntertwiningMap.isIntertwining _ _ gInt x v
    exact (FDRep.char_iso eIso).symm

end PrimeIndexAbelianNormal

/-! ### Section 4: Transport Across Group Isomorphisms -/

section MulEquivTransport

private lemma mem_irreducibleCharacters_comp_of_mem {k G₁ G₂ : Type*} [Field k] [Group G₁]
    [Group G₂] (e : G₁ ≃* G₂) {χ : G₂ → k} (hχ : χ ∈ irreducibleCharacters k G₂) :
    χ ∘ e ∈ irreducibleCharacters k G₁ := by
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  let σ : Representation k G₁ (Fin n → k) := ρ.comp e.toMonoidHom
  have hσ : σ.IsIrreducible := (MulEquiv.isIrreducible_comp_equiv_iff e ρ).mpr hρ
  have hchar : σ.character = ρ.character ∘ e := funext fun _ ↦ rfl
  exact mem_irreducibleCharacters_iff.mpr ⟨n, σ, hσ, hchar⟩

/-- Precomposition by a group isomorphism `e : G₁ ≃* G₂` preserves irreducible characters. -/
theorem irreducibleCharacters_comp_mulEquiv_iff {k G₁ G₂ : Type*} [Field k] [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (χ : G₂ → k) :
    χ ∘ e ∈ irreducibleCharacters k G₁ ↔ χ ∈ irreducibleCharacters k G₂ := by
  refine ⟨fun h ↦ ?_, mem_irreducibleCharacters_comp_of_mem e⟩
  have hcomp : (χ ∘ e) ∘ e.symm = χ := funext fun g₂ ↦ by simp
  rw [← hcomp]
  exact mem_irreducibleCharacters_comp_of_mem e.symm h

/-- Precomposition by a group isomorphism `e : G₁ ≃* G₂` preserves character faithfulness. -/
theorem isFaithfulChar_comp_mulEquiv_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (χ : G₂ → ℂ) :
    IsFaithfulChar (χ ∘ e) ↔ IsFaithfulChar χ := by
  rw [isFaithfulChar_iff, isFaithfulChar_iff]
  constructor
  · intro h g₂ hg₂
    have hsymm : e.symm g₂ = 1 := h (e.symm g₂) (by simpa using hg₂)
    calc g₂ = e (e.symm g₂) := (e.apply_symm_apply g₂).symm
      _ = e 1 := by rw [hsymm]
      _ = 1 := map_one e
  · intro h g₁ hg₁
    have heq : χ (e g₁) = χ 1 := by simpa using hg₁
    exact (map_eq_one_iff e e.injective).mp (h (e g₁) heq)

/-- Precomposition by a group isomorphism `e : G₁ ≃* G₂` transports the set of irreducible
constituents of `f : G₂ → k` by `(· ∘ e)`. -/
theorem irreducibleConstituents_comp_mulEquiv {k G₁ G₂ : Type*} [Field k] [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂) (f : G₂ → k) :
    irreducibleConstituents k (f ∘ e) = (· ∘ e) '' irreducibleConstituents k f := by
  have hcard : Nat.card G₁ = Nat.card G₂ := Nat.card_congr e.toEquiv
  have hsum : ∀ χ : G₂ → k,
      ∑ g₁ : G₁, (f ∘ e) g₁ * (χ ∘ e) g₁⁻¹ = ∑ g₂ : G₂, f g₂ * χ g₂⁻¹ := fun χ ↦
    Fintype.sum_equiv e.toEquiv _ _ fun g₁ ↦ by simp
  ext ψ
  rw [mem_irreducibleConstituents_iff, Set.mem_image]
  constructor
  · rintro ⟨hψ, hne⟩
    refine ⟨ψ ∘ e.symm, ?_, funext fun g₁ ↦ by simp⟩
    rw [mem_irreducibleConstituents_iff]
    refine ⟨(irreducibleCharacters_comp_mulEquiv_iff e.symm ψ).mpr hψ, ?_⟩
    have hsum' : ∑ g₂ : G₂, f g₂ * (ψ ∘ e.symm) g₂⁻¹ = ∑ g₁ : G₁, (f ∘ e) g₁ * ψ g₁⁻¹ := by
      have h1 := hsum (ψ ∘ e.symm)
      have hcomp : (ψ ∘ e.symm) ∘ e = ψ := funext fun g₁ ↦ by simp
      rw [hcomp] at h1
      exact h1.symm
    rwa [← hcard, hsum']
  · rintro ⟨χ, hχ, rfl⟩
    rw [mem_irreducibleConstituents_iff] at hχ
    refine ⟨(irreducibleCharacters_comp_mulEquiv_iff e χ).mpr hχ.1, ?_⟩
    rw [hcard, hsum χ]
    exact hχ.2

/-- Transporting a function `f : G₂ → k` along a group isomorphism `e : G₁ ≃* G₂` preserves the
cardinality of its set of irreducible constituents. -/
theorem card_irreducibleConstituents_comp_mulEquiv {k G₁ G₂ : Type*} [Field k] [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] (e : G₁ ≃* G₂) (f : G₂ → k) :
    Nat.card (irreducibleConstituents k (f ∘ e)) = Nat.card (irreducibleConstituents k f) := by
  rw [irreducibleConstituents_comp_mulEquiv]
  have hinj : Function.Injective (fun χ : G₂ → k ↦ χ ∘ e) := fun χ₁ χ₂ h ↦
    funext fun g₂ ↦ by simpa using congrFun h (e.symm g₂)
  exact (Nat.card_congr
    (Equiv.Set.image (fun χ : G₂ → k ↦ χ ∘ e) (irreducibleConstituents k f) hinj)).symm

end MulEquivTransport

end Papers.arxiv_2201_08274
