module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Simeon Ball, "On additive
   MDS codes with linear projections", arXiv:2209.09767, https://arxiv.org/abs/2209.09767, DOI:
   https://doi.org/10.1016/j.ffa.2023.102255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09767.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis

/-!
# Additive Codes, Equivalence Invariance, and Projective `h`-Systems

Formalization of Sections 1 and 2 of Sam Adriaensen and Simeon Ball, *"On additive MDS codes with
linear projections"* (`arXiv:2209.09767`), under standard Lean axioms:

1. **Preliminaries**: Singleton bound, invariance of dimension, minimum distance, MDS property,
   and code projections under `F`-equivalence, and characteristic properties of additive MDS codes.
2. **Projective `h`-systems**: generator submatrices, associated projective `h`-systems, basis
   independence, minimum distance formula, converse construction (`codeOfProjSystem`), and the
   correspondence between `F`-equivalence of codes and `PGL`-equivalence of projective `h`-systems.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09767

/-! ### 1. Singleton Bound, Equivalence Invariance, and Additive MDS Codes -/

section Preliminaries

/-- The Singleton bound for an arbitrary code over a finite alphabet. -/
theorem singleton_bound {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} (hC : C.Nontrivial) :
    Nat.card C ≤ Fintype.card α ^ (Fintype.card ι - C.hammingMinDist + 1) :=
  Set.natCard_le_pow_card_sub_hammingMinDist_add_one hC

/-- Cardinality form of the Singleton bound for a nonzero `F`-linear code over a finite field
extension `E`. -/
theorem singleton_bound_fLinearCode_card {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype E] [Fintype ι] [DecidableEq E] {C : Submodule F (ι → E)} (hC : C ≠ ⊥) :
    Nat.card C ≤ Fintype.card E ^ (Fintype.card ι - (C : Set (ι → E)).hammingMinDist + 1) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact Set.natCard_le_pow_card_sub_hammingMinDist_add_one ⟨x, hx, 0, C.zero_mem, hx0⟩

/-- Dimension form of the Singleton bound for a nonzero `F`-linear code over a finite-dimensional
extension `E/F`. -/
theorem singleton_bound_fLinearCode {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Fintype ι] [DecidableEq E] {C : Submodule F (ι → E)}
    (hC : C ≠ ⊥) :
    Module.finrank F C ≤
      (Fintype.card ι - (C : Set (ι → E)).hammingMinDist + 1) * Module.finrank F E := by
  classical
  set d := (C : Set (ι → E)).hammingMinDist
  have hd_pos : 0 < d := by
    rw [Set.hammingMinDist_pos_iff]
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    exact ⟨x, hx, 0, C.zero_mem, hx0⟩
  have hd_le : d ≤ Fintype.card ι := Set.hammingMinDist_le_card
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by omega :
    Fintype.card ι - d + 1 ≤ Fintype.card ι)
  let f : C →ₗ[F] (s → E) := (LinearMap.funLeft F E (Subtype.val : s → ι)).comp C.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_zero _).mpr fun ⟨x, hx⟩ hfx ↦
    Subtype.ext <| by_contra fun hx0 ↦ by
      have hnorm : d ≤ hammingNorm x := Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
      have hsub : Finset.univ.filter (fun i : ι ↦ x i ≠ 0) ⊆ sᶜ := fun i hi ↦
        Finset.mem_compl.mpr fun his ↦ (Finset.mem_filter.mp hi).2 (congr_fun hfx ⟨i, his⟩)
      have hle : hammingNorm x ≤ sᶜ.card := Finset.card_le_card hsub
      rw [Finset.card_compl, hs] at hle; omega
  calc Module.finrank F C ≤ Module.finrank F (s → E) := LinearMap.finrank_le_finrank_of_injective hf
    _ = (Fintype.card ι - d + 1) * Module.finrank F E := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_coe, hs]

section EquivalenceInvariance

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]

/-- `F`-equivalent codes have the same `F`-dimension. -/
theorem IsFqEquivalent.finrank_eq {C : Submodule F (ι → E)} {D : Submodule F (κ → E)}
    (h : IsFqEquivalent C D) : Module.finrank F C = Module.finrank F D := by
  obtain ⟨σ, φ, rfl⟩ := isFqEquivalent_iff.mp h; exact ((coordMap σ φ).submoduleMap C).finrank_eq

/-- Applying `coordMap σ φ` preserves Hamming distance. -/
theorem hammingDist_coordMap [Fintype ι] [Fintype κ] [DecidableEq E]
    (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E)) (x y : ι → E) :
    hammingDist (coordMap σ φ x) (coordMap σ φ y) = hammingDist x y := by
  simp only [hammingDist, coordMap_apply]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hxy ↦
      (Finset.mem_filter.mp hi).2 (congr_arg (φ i) hxy)⟩)
    (fun _ _ _ _ h ↦ σ.injective h) fun j hj ↦ ?_
  refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩, σ.apply_symm_apply j⟩
  exact (Finset.mem_filter.mp hj).2 (by simpa using (φ (σ.symm j)).injective heq)

/-- `F`-equivalent codes have the same Hamming minimum distance. -/
theorem IsFqEquivalent.hammingMinDist_eq [Fintype ι] [Fintype κ] [DecidableEq E]
    {C : Submodule F (ι → E)} {D : Submodule F (κ → E)} (h : IsFqEquivalent C D) :
    (C : Set (ι → E)).hammingMinDist = (D : Set (κ → E)).hammingMinDist := by
  obtain ⟨σ, φ, rfl⟩ := isFqEquivalent_iff.mp h
  change (C : Set (ι → E)).hammingMinDist = ((coordMap σ φ) '' (C : Set (ι → E))).hammingMinDist
  exact (Set.hammingMinDist_image (coordMap σ φ)
    (fun x _ y _ _ ↦ hammingDist_coordMap σ φ x y)).symm

/-- `F`-equivalence preserves the additive MDS property. -/
theorem IsFqEquivalent.isAdditiveMDS_iff [Fintype ι] [Fintype κ] [DecidableEq E]
    {C : Submodule F (ι → E)} {D : Submodule F (κ → E)} {k : ℕ}
    (h : IsFqEquivalent C D) :
    IsAdditiveMDS C k ↔ IsAdditiveMDS D k := by
  have h1 := h.finrank_eq; have h2 := h.hammingMinDist_eq
  obtain ⟨σ, -, -⟩ := isFqEquivalent_iff.mp h
  have hcard : Fintype.card ι = Fintype.card κ := Fintype.card_congr σ.symm
  rw [Papers.arxiv_2209_09767.isAdditiveMDS_iff,
    Papers.arxiv_2209_09767.isAdditiveMDS_iff, h1, h2, hcard]

/-- Explicit coordinatewise equivalence between projections of `F`-equivalent codes. -/
theorem IsFqEquivalent.codeProjSet_of_map {C : Submodule F (ι → E)} {D : Submodule F (κ → E)}
    {σ : κ ≃ ι} {φ : κ → (E ≃ₗ[F] E)} (h : C.map (coordMap σ φ).toLinearMap = D) (A : Set ι) :
    IsFqEquivalent (codeProjSet C A) (codeProjSet D (σ ⁻¹' A)) := by
  let τ : {j : κ // j ∉ σ ⁻¹' A} ≃ {i : ι // i ∉ A} :=
    ⟨fun j ↦ ⟨σ j.1, j.2⟩, fun i ↦ ⟨σ.symm i.1, by simp [i.2]⟩,
      fun j ↦ Subtype.ext (σ.symm_apply_apply j.1), fun i ↦ Subtype.ext (σ.apply_symm_apply i.1)⟩
  rw [isFqEquivalent_iff]; refine ⟨τ, fun j ↦ φ j.1, ?_⟩
  ext z; simp only [Submodule.mem_map, mem_codeProjSet]
  constructor
  · rintro ⟨y, ⟨x, hxC, hxA, hxy⟩, rfl⟩
    refine ⟨coordMap σ φ x, h ▸ Submodule.mem_map_of_mem hxC, fun j hj ↦ ?_, fun j ↦ ?_⟩
    · simp only [coordMap_apply, hxA (σ j) hj, map_zero]
    · change φ j.1 (x (σ j.1)) = φ j.1 (y (τ j)); rw [← hxy (τ j)]; rfl
  · rintro ⟨w, hwD, hwA, hwz⟩
    obtain ⟨x, hxC, rfl⟩ := Submodule.mem_map.mp (h.symm ▸ hwD)
    refine ⟨fun i ↦ x i.1, ⟨x, hxC, fun i hi ↦ ?_, fun _ ↦ rfl⟩, funext fun j ↦ ?_⟩
    · have h0 := hwA (σ.symm i) (by simp [hi])
      simp only [LinearEquiv.coe_toLinearMap, coordMap_apply, Equiv.apply_symm_apply] at h0
      exact (φ (σ.symm i)).injective (h0.trans (map_zero _).symm)
    · exact hwz j

/-- `F`-equivalence commutes with projection from a coordinate subset up to coordinate bijection. -/
theorem IsFqEquivalent.codeProjSet {C : Submodule F (ι → E)} {D : Submodule F (κ → E)}
    (h : IsFqEquivalent C D) (A : Set ι) :
    ∃ σ : κ ≃ ι, IsFqEquivalent (Papers.arxiv_2209_09767.codeProjSet C A)
      (Papers.arxiv_2209_09767.codeProjSet D (σ ⁻¹' A)) := by
  obtain ⟨σ, _, hmap⟩ :=
    isFqEquivalent_iff.mp h; exact ⟨σ, IsFqEquivalent.codeProjSet_of_map hmap A⟩

/-- `F`-equivalence between `codeProj C i` and `codeProjSet C {i}`. -/
theorem isFqEquivalent_codeProj_codeProjSet (C : Submodule F (ι → E)) (i : ι) :
    IsFqEquivalent (codeProj C i) (codeProjSet C ({i} : Set ι)) := by
  let τ : {j : ι // j ∉ ({i} : Set ι)} ≃ {j : ι // j ≠ i} :=
    Equiv.subtypeEquivRight (fun j ↦ Set.mem_singleton_iff.not)
  rw [isFqEquivalent_iff]; refine ⟨τ, fun _ ↦ LinearEquiv.refl F E, ?_⟩
  ext z; simp only [Submodule.mem_map, mem_codeProjSet, mem_codeProj]
  exact ⟨fun ⟨_, ⟨x, hxC, hxi, hxy⟩, rfl⟩ ↦ ⟨x, hxC, by simpa using hxi, fun j ↦ hxy (τ j)⟩,
    fun ⟨x, hxC, hxi, hxz⟩ ↦ ⟨fun j ↦ x j.1, ⟨x, hxC, hxi i rfl, fun _ ↦ rfl⟩, funext hxz⟩⟩

/-- `F`-equivalence commutes with projection from a single coordinate. -/
theorem IsFqEquivalent.codeProj {C : Submodule F (ι → E)} {D : Submodule F (κ → E)}
    (h : IsFqEquivalent C D) (i : ι) :
    ∃ j : κ, IsFqEquivalent (Papers.arxiv_2209_09767.codeProj C i)
      (Papers.arxiv_2209_09767.codeProj D j) := by
  obtain ⟨σ, _, hmap⟩ := isFqEquivalent_iff.mp h
  refine ⟨σ.symm i, ?_⟩
  have h2 := IsFqEquivalent.codeProjSet_of_map hmap ({i} : Set ι)
  have hpre : σ ⁻¹' ({i} : Set ι) = ({σ.symm i} : Set κ) := by ext x; simp [Equiv.eq_symm_apply]
  rw [hpre] at h2
  exact ((isFqEquivalent_codeProj_codeProjSet C i).trans h2).trans
    (isFqEquivalent_codeProj_codeProjSet D (σ.symm i)).symm

private theorem isFqEquivalent_restrictScalars_funCongrLeft
    (D : TauCeti.LinearCode E ι) (τ : κ ≃ ι) :
    IsFqEquivalent (D.restrictScalars F)
      ((D.map (LinearEquiv.funCongrLeft E E τ).toLinearMap).restrictScalars F) := by
  rw [isFqEquivalent_iff]; refine ⟨τ, fun _ ↦ LinearEquiv.refl F E, ?_⟩
  ext z; simp only [Submodule.mem_map, Submodule.restrictScalars_mem, LinearEquiv.coe_toLinearMap,
    LinearEquiv.funCongrLeft_apply]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz⟩⟩

/-- Projecting a code equivalent to an `E`-linear code from a subset yields a code equivalent to
an `E`-linear code. -/
theorem IsEquivalentToLinear.codeProjSet {C : Submodule F (ι → E)} (h : IsEquivalentToLinear C)
    (A : Set ι) : IsEquivalentToLinear (Papers.arxiv_2209_09767.codeProjSet C A) := by
  obtain ⟨D, hCD⟩ := isEquivalentToLinear_iff.mp h
  obtain ⟨σ, _, hmap⟩ := isFqEquivalent_iff.mp hCD
  have hproj := IsFqEquivalent.codeProjSet_of_map hmap A
  let τ : {j : ι // j ∉ A} ≃ {j : ι // j ∉ σ ⁻¹' A} :=
    ⟨fun j ↦ ⟨σ.symm j.1, by simp [j.2]⟩, fun j ↦ ⟨σ j.1, j.2⟩,
      fun j ↦ Subtype.ext (σ.apply_symm_apply j.1), fun j ↦ Subtype.ext (σ.symm_apply_apply j.1)⟩
  have hrestr : Papers.arxiv_2209_09767.codeProjSet (D.restrictScalars F) (σ ⁻¹' A) =
      (Papers.arxiv_2209_09767.codeProjSet D (σ ⁻¹' A)).restrictScalars F := by
    ext y; simp [mem_codeProjSet]
  rw [hrestr] at hproj
  exact isEquivalentToLinear_iff.mpr
    ⟨(Papers.arxiv_2209_09767.codeProjSet D (σ ⁻¹' A)).map
      (LinearEquiv.funCongrLeft E E τ).toLinearMap,
      hproj.trans (isFqEquivalent_restrictScalars_funCongrLeft _ τ)⟩

/-- Projecting a code equivalent to an `E`-linear code from a single coordinate yields a code
equivalent to an `E`-linear code. -/
theorem IsEquivalentToLinear.codeProj {C : Submodule F (ι → E)} (h : IsEquivalentToLinear C)
    (i : ι) : IsEquivalentToLinear (Papers.arxiv_2209_09767.codeProj C i) := by
  obtain ⟨D, hD⟩ := isEquivalentToLinear_iff.mp (h.codeProjSet ({i} : Set ι))
  let τ : {j : ι // j ≠ i} ≃ {j : ι // j ∉ ({i} : Set ι)} :=
    Equiv.subtypeEquivRight (fun j ↦ Set.mem_singleton_iff.not.symm)
  exact isEquivalentToLinear_iff.mpr ⟨D.map (LinearEquiv.funCongrLeft E E τ).toLinearMap,
    (isFqEquivalent_codeProj_codeProjSet C i).trans
      (hD.trans (isFqEquivalent_restrictScalars_funCongrLeft D τ))⟩

end EquivalenceInvariance

section AdditiveMDSProperties

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq E]

/-- Every nonzero codeword of an additive MDS code of parameter `k` has Hamming weight at least
`Fintype.card ι - k + 1`. -/
theorem IsAdditiveMDS.forall_hammingNorm_ge {C : Submodule F (ι → E)} {k : ℕ}
    (hC : IsAdditiveMDS C k) :
    ∀ x ∈ C, x ≠ 0 → Fintype.card ι - k + 1 ≤ hammingNorm x := fun _ hx hx0 ↦
  (isAdditiveMDS_iff.mp hC).2 ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0

variable [FiniteDimensional F E]

/-- An additive MDS code with `1 ≤ k` is nontrivial. -/
theorem IsAdditiveMDS.ne_bot {C : Submodule F (ι → E)} {k : ℕ}
    (hC : IsAdditiveMDS C k) (hk : 1 ≤ k) : C ≠ ⊥ := fun hbot ↦ by
  have hdim := (isAdditiveMDS_iff.mp hC).1
  rw [hbot, finrank_bot] at hdim
  have hpos : 0 < k * Module.finrank F E := Nat.mul_pos hk Module.finrank_pos
  omega

/-- Characteristic property of additive MDS codes: restricting `C` to any `k` coordinate positions
is bijective. -/
theorem IsAdditiveMDS.bijective_restrict {C : Submodule F (ι → E)} {k : ℕ}
    (hC : IsAdditiveMDS C k) (s : Finset ι) (hs : s.card = k) :
    Function.Bijective ((LinearMap.funLeft F E (Subtype.val : s → ι)).comp C.subtype) := by
  classical
  have hwt := hC.forall_hammingNorm_ge
  let f : C →ₗ[F] (s → E) := (LinearMap.funLeft F E (Subtype.val : s → ι)).comp C.subtype
  have hfin : Module.finrank F C = Module.finrank F (s → E) := by
    rw [(isAdditiveMDS_iff.mp hC).1, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Fintype.card_coe, hs]
  have hinj : Function.Injective f := (injective_iff_map_eq_zero _).mpr fun ⟨x, hx⟩ hfx ↦
    Subtype.ext <| by_contra fun hx0 ↦ by
      have hge := hwt x hx hx0
      have hsub : Finset.univ.filter (fun i : ι ↦ x i ≠ 0) ⊆ sᶜ := fun i hi ↦
        Finset.mem_compl.mpr fun his ↦ (Finset.mem_filter.mp hi).2 (congr_fun hfx ⟨i, his⟩)
      have hle : hammingNorm x ≤ sᶜ.card := Finset.card_le_card hsub
      rw [Finset.card_compl, hs] at hle; omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Characterization of additive MDS codes via minimum Hamming weight of nonzero codewords. -/
theorem isAdditiveMDS_iff_forall_hammingNorm_ge {C : Submodule F (ι → E)} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    IsAdditiveMDS C k ↔
      Module.finrank F C = k * Module.finrank F E ∧
        ∀ x ∈ C, x ≠ 0 → Fintype.card ι - k + 1 ≤ hammingNorm x := by
  refine ⟨fun hC ↦ ⟨(isAdditiveMDS_iff.mp hC).1, hC.forall_hammingNorm_ge⟩, fun ⟨hdim, hwt⟩ ↦ ?_⟩
  rw [isAdditiveMDS_iff]; refine ⟨hdim, ?_⟩
  have hne : C ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim
    have : 0 < k * Module.finrank F E := Nat.mul_pos hk Module.finrank_pos; omega
  have hge : Fintype.card ι - k + 1 ≤ (C : Set (ι → E)).hammingMinDist :=
    (Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) (fun h ↦
      hne (Submodule.ext fun x ↦ by simpa using SetLike.ext_iff.mp h x))).mpr hwt
  have hle_sing := singleton_bound_fLinearCode hne
  rw [hdim] at hle_sing
  have hk_le := Nat.le_of_mul_le_mul_right hle_sing Module.finrank_pos
  have hd_le : (C : Set (ι → E)).hammingMinDist ≤ Fintype.card ι := Set.hammingMinDist_le_card
  have hd_pos : 0 < (C : Set (ι → E)).hammingMinDist := by
    rw [Set.hammingMinDist_pos_iff]
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨x, hx, 0, C.zero_mem, hx0⟩
  omega

/-- Characterization of additive MDS codes via bijectivity of restriction to every `k`-subset. -/
theorem isAdditiveMDS_iff_bijective_restrict {C : Submodule F (ι → E)} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    IsAdditiveMDS C k ↔
      Module.finrank F C = k * Module.finrank F E ∧
        ∀ s : Finset ι, s.card = k →
          Function.Bijective ((LinearMap.funLeft F E (Subtype.val : s → ι)).comp C.subtype) := by
  classical
  refine ⟨fun hC ↦ ⟨(isAdditiveMDS_iff.mp hC).1, fun s hs ↦ hC.bijective_restrict s hs⟩,
    fun ⟨hdim, hbij⟩ ↦ ?_⟩
  rw [isAdditiveMDS_iff_forall_hammingNorm_ge hk hkn]
  refine ⟨hdim, fun x hx hx0 ↦ by_contra fun hlt ↦ ?_⟩
  push Not at hlt
  set z : Finset ι := Finset.univ.filter (fun i ↦ x i = 0)
  have hzc : z.card = Fintype.card ι - hammingNorm x := by
    have hcompl : z = (Finset.univ.filter (fun i ↦ x i ≠ 0))ᶜ := by ext i; simp [z]
    rw [hcompl, Finset.card_compl]; rfl
  obtain ⟨s, hsz, hsc⟩ := Finset.exists_subset_card_eq (by omega : k ≤ z.card)
  have h0 : ((LinearMap.funLeft F E (Subtype.val : s → ι)).comp C.subtype) ⟨x, hx⟩ =
      ((LinearMap.funLeft F E (Subtype.val : s → ι)).comp C.subtype) 0 :=
    funext fun i ↦ (Finset.mem_filter.mp (hsz i.2)).2
  exact hx0 (congr_arg Subtype.val ((hbij s hsc).1 h0))

/-- Every coordinate of a nontrivial additive MDS code with `1 ≤ k ≤ Fintype.card ι` is
non-identically-zero. -/
theorem IsAdditiveMDS.exists_apply_ne_zero {C : Submodule F (ι → E)} {k : ℕ}
    (hC : IsAdditiveMDS C k) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (j : ι) :
    ∃ x ∈ C, x j ≠ 0 := by
  classical
  obtain ⟨s, hjs, hsc⟩ := Finset.exists_superset_card_eq (s := ({j} : Finset ι)) (by simpa) hkn
  have hj_mem : j ∈ s := hjs (Finset.mem_singleton_self j)
  obtain ⟨⟨x, hx⟩, hfx⟩ := (hC.bijective_restrict s hsc).2 (Pi.single ⟨j, hj_mem⟩ (1 : E))
  refine ⟨x, hx, ?_⟩
  have h1 := congr_fun hfx ⟨j, hj_mem⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.funLeft_apply,
    Pi.single_eq_same] at h1
  rw [h1]; exact one_ne_zero

/-- Projecting an additive MDS code of parameter `k` from a coordinate subset `A` of size `< k`
yields an additive MDS code of parameter `k - A.card`. -/
theorem IsAdditiveMDS.codeProjSet [DecidableEq ι] {C : Submodule F (ι → E)} {k : ℕ}
    (hC : IsAdditiveMDS C k) (hkn : k ≤ Fintype.card ι) (A : Finset ι) (hAk : A.card < k) :
    IsAdditiveMDS (Papers.arxiv_2209_09767.codeProjSet C (A : Set ι)) (k - A.card) := by
  have hk' : 1 ≤ k - A.card := by omega
  have hcard_compl : Fintype.card {j : ι // j ∉ (A : Set ι)} = Fintype.card ι - A.card := by
    rw [Fintype.card_subtype_compl]; simp only [Finset.mem_coe, Fintype.card_coe]
  have hkn' : k - A.card ≤ Fintype.card {j : ι // j ∉ (A : Set ι)} := by omega
  rw [isAdditiveMDS_iff_forall_hammingNorm_ge hk' hkn']
  constructor
  · let rA : C →ₗ[F] (A → E) := (LinearMap.funLeft F E (Subtype.val : A → ι)).comp C.subtype
    have hrA_surj : Function.Surjective rA := fun v ↦ by
      obtain ⟨s, hAs, hsc⟩ := Finset.exists_superset_card_eq (Nat.le_of_lt hAk) hkn
      obtain ⟨c, hc⟩ := (hC.bijective_restrict s hsc).2
        (fun i : s ↦ if hi : i.1 ∈ A then v ⟨i.1, hi⟩ else 0)
      exact ⟨c, funext fun ⟨a, ha⟩ ↦ by simpa [rA, ha] using congr_fun hc ⟨a, hAs ha⟩⟩
    let fKer : LinearMap.ker rA →ₗ[F] Papers.arxiv_2209_09767.codeProjSet C (A : Set ι) :=
      { toFun := fun ⟨⟨x, hxC⟩, hxker⟩ ↦ ⟨fun j ↦ x j.1, mem_codeProjSet.mpr
          ⟨x, hxC, fun a ha ↦ congr_fun hxker ⟨a, ha⟩, fun _ ↦ rfl⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker_iso : LinearMap.ker rA ≃ₗ[F] Papers.arxiv_2209_09767.codeProjSet C (A : Set ι) :=
      LinearEquiv.ofBijective fKer
        ⟨fun ⟨⟨x, _⟩, hxker⟩ ⟨⟨y, _⟩, hyker⟩ hxy ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          by_cases hi : i ∈ A
          · exact (congr_fun hxker ⟨i, hi⟩).trans (congr_fun hyker ⟨i, hi⟩).symm
          · exact congr_fun (congr_arg Subtype.val hxy) ⟨i, hi⟩)),
         fun ⟨y, hy⟩ ↦ by
          obtain ⟨x, hxC, hxA, hxy⟩ := mem_codeProjSet.mp hy
          exact ⟨⟨⟨x, hxC⟩, LinearMap.mem_ker.mpr (funext fun ⟨a, ha⟩ ↦ hxA a ha)⟩,
            Subtype.ext (funext hxy)⟩⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker rA
    rw [LinearMap.range_eq_top.mpr hrA_surj, finrank_top, hker_iso.finrank_eq,
      (isAdditiveMDS_iff.mp hC).1, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_coe] at hrank
    have hsub : (k - A.card) * Module.finrank F E + A.card * Module.finrank F E =
        k * Module.finrank F E := by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hAk)]
    omega
  · intro y hy hy0
    obtain ⟨x, hxC, hxA, hxy⟩ := mem_codeProjSet.mp hy
    have hx0 : x ≠ 0 := fun h ↦ hy0 (funext fun j ↦ by rw [← hxy j, h]; rfl)
    have hge := hC.forall_hammingNorm_ge x hxC hx0
    have hnorm : hammingNorm y = hammingNorm x := by
      simp only [hammingNorm]
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hxy j]; exact (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun i hi ↦ ?_
      have hiA : i ∉ (A : Set ι) := fun hmem ↦ (Finset.mem_filter.mp hi).2 (hxA i hmem)
      exact ⟨⟨i, hiA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [← hxy ⟨i, hiA⟩]; exact (Finset.mem_filter.mp hi).2⟩, rfl⟩
    omega

/-- Projecting an additive MDS code of parameter `k ≥ 2` from a single coordinate yields an
additive MDS code of parameter `k - 1`. -/
theorem IsAdditiveMDS.codeProj [DecidableEq ι] {C : Submodule F (ι → E)} {k : ℕ}
    (hC : IsAdditiveMDS C k) (hk : 2 ≤ k) (hkn : k ≤ Fintype.card ι) (i : ι) :
    IsAdditiveMDS (Papers.arxiv_2209_09767.codeProj C i) (k - 1) := by
  have h1 := hC.codeProjSet hkn ({i} : Finset ι) (by simp; omega)
  rw [Finset.card_singleton] at h1
  have h2 := isFqEquivalent_codeProj_codeProjSet C i
  rw [← Finset.coe_singleton i] at h2; exact h2.isAdditiveMDS_iff.mpr h1

end AdditiveMDSProperties

end Preliminaries

/-! ### 2. Generator Submatrices, Projective `h`-Systems, and Equivalence Correspondence -/

section ProjectiveSystemsTheory

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]

/-- The `m × h` coordinate submatrix `G_j` associated to an `F`-basis `bC` of `C` and an `F`-basis
`bE` of `E`, whose `(r, c)` entry is the `c`-th coordinate of `(bC r).1 j` in `bE`. -/
def coordSubMatrix {m h : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E) (j : ι) :
    Matrix (Fin m) (Fin h) F :=
  fun r c ↦ bE.repr ((bC r).1 j) c

/-- Definitional unfolding of `coordSubMatrix`. -/
theorem coordSubMatrix_def {m h : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E) (j : ι) :
    coordSubMatrix bC bE j = fun r c ↦ bE.repr ((bC r).1 j) c := by unfold coordSubMatrix; rfl

/-- Entrywise evaluation of `coordSubMatrix`. -/
@[simp, grind =]
theorem coordSubMatrix_apply {m h : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E) (j : ι)
    (r : Fin m) (c : Fin h) :
    coordSubMatrix bC bE j r c = bE.repr ((bC r).1 j) c := by rw [coordSubMatrix_def]

/-- The projective `h`-system associated to an `F`-linear code `C` via bases `bC` and `bE`: the
column space of `coordSubMatrix bC bE j` in `Fin m → F`. -/
def associatedProjSystem {m h : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E) (j : ι) :
    Submodule F (Fin m → F) := LinearMap.range (Matrix.mulVecLin (coordSubMatrix bC bE j))

/-- Definitional unfolding of `associatedProjSystem`. -/
theorem associatedProjSystem_def {m h : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E) (j : ι) :
    associatedProjSystem bC bE j =
      LinearMap.range (Matrix.mulVecLin (coordSubMatrix bC bE j)) := by
  unfold associatedProjSystem; rfl

/-- Membership in `associatedProjSystem bC bE j`. -/
@[simp, grind =]
theorem mem_associatedProjSystem {m h : ℕ} {C : Submodule F (ι → E)}
    {bC : Module.Basis (Fin m) F C} {bE : Module.Basis (Fin h) F E} {j : ι} {v : Fin m → F} :
    v ∈ associatedProjSystem bC bE j ↔
      ∃ w : Fin h → F, (coordSubMatrix bC bE j).mulVec w = v := by
  rw [associatedProjSystem_def, LinearMap.mem_range]; rfl

private def coordDualMap {m : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (j : ι) : Module.Dual F E →ₗ[F] (Fin m → F) where
  toFun φ r := φ ((bC r).1 j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Basis-free definition of the projective system associated to `bC : Module.Basis (Fin m) F C`. -/
def codeProjSystem {m : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (j : ι) : Submodule F (Fin m → F) :=
  LinearMap.range (coordDualMap bC j)

/-- Membership in `codeProjSystem bC j`. -/
@[simp, grind =]
theorem mem_codeProjSystem {m : ℕ} {C : Submodule F (ι → E)}
    {bC : Module.Basis (Fin m) F C} {j : ι} {v : Fin m → F} :
    v ∈ codeProjSystem bC j ↔ ∃ φ : Module.Dual F E, (fun r ↦ φ ((bC r).1 j)) = v := by
  unfold codeProjSystem; rw [LinearMap.mem_range]; rfl

/-- `associatedProjSystem bC bE j` agrees with the basis-free subspace `codeProjSystem bC j`. -/
theorem associatedProjSystem_eq_codeProjSystem {m h : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E) (j : ι) :
    associatedProjSystem bC bE j = codeProjSystem bC j := by
  ext v; rw [mem_associatedProjSystem, mem_codeProjSystem]; constructor
  · rintro ⟨w, rfl⟩; refine ⟨∑ c : Fin h, w c • bE.dualBasis c, funext fun r ↦ ?_⟩
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, coordSubMatrix_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [bE.dualBasis_apply, mul_comm]
  · rintro ⟨φ, rfl⟩; refine ⟨fun c ↦ φ (bE c), funext fun r ↦ ?_⟩
    conv_rhs => rw [← bE.sum_repr ((bC r).1 j), map_sum]
    simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, coordSubMatrix_apply]

/-- Independence of the associated projective `h`-system from the choice of `F`-basis of `E`. -/
theorem associatedProjSystem_basis_indep {m h : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (bE₁ bE₂ : Module.Basis (Fin h) F E) :
    associatedProjSystem bC bE₁ = associatedProjSystem bC bE₂ :=
  funext fun j ↦ by rw [associatedProjSystem_eq_codeProjSystem,
    associatedProjSystem_eq_codeProjSystem]

private def matrixLinearEquiv {m : ℕ} (M N : Matrix (Fin m) (Fin m) F)
    (hMN : M * N = 1) (hNM : N * M = 1) : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
  LinearEquiv.ofLinearMap M.mulVecLin N.mulVecLin
    (LinearMap.ext fun v ↦ by simp only [LinearMap.comp_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec])
    (LinearMap.ext fun v ↦ by simp only [LinearMap.comp_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec])

/-- Changing the `F`-basis of `C` yields a `PGL`-equivalent projective system. -/
theorem associatedProjSystem_pglEquivalent_of_basis {m h : ℕ} {C : Submodule F (ι → E)}
    (bC₁ bC₂ : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E) :
    IsPGLEquivalent (associatedProjSystem bC₁ bE) (associatedProjSystem bC₂ bE) := by
  let M : Matrix (Fin m) (Fin m) F := fun r s ↦ bC₁.repr (bC₂ r) s
  let N : Matrix (Fin m) (Fin m) F := fun s t ↦ bC₂.repr (bC₁ s) t
  have hmul : ∀ (b₁ b₂ : Module.Basis (Fin m) F C) (r t : Fin m),
      ∑ s : Fin m, b₁.repr (b₂ r) s * b₂.repr (b₁ s) t = if r = t then 1 else 0 :=
        fun b₁ b₂ r t ↦ by
    have hrepr : b₂.equivFun (b₂ r) t = ∑ s : Fin m, b₁.repr (b₂ r) s * b₂.repr (b₁ s) t := by
      conv_lhs => rw [← b₁.sum_repr (b₂ r), map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl
    rw [← hrepr, Module.Basis.equivFun_self]
  let e := matrixLinearEquiv M N
    (by ext r t; rw [Matrix.mul_apply, Matrix.one_apply]; exact hmul bC₁ bC₂ r t)
    (by ext s u; rw [Matrix.mul_apply, Matrix.one_apply]; exact hmul bC₂ bC₁ s u)
  have hact : ∀ (j : ι) (φ : Module.Dual F E),
      e (fun s ↦ φ ((bC₁ s).1 j)) = fun r ↦ φ ((bC₂ r).1 j) := fun j φ ↦ funext fun r ↦ by
    have hsum := congr_arg (fun c : C ↦ c.1 j) (bC₁.sum_repr (bC₂ r))
    rw [Submodule.coe_sum, Finset.sum_apply] at hsum
    change ∑ s : Fin m, bC₁.repr (bC₂ r) s * φ ((bC₁ s).1 j) = φ ((bC₂ r).1 j)
    rw [← hsum, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [SetLike.val_smul, Pi.smul_apply, map_smul, smul_eq_mul]
  rw [isPGLEquivalent_iff]; refine ⟨e, Equiv.refl ι, fun j ↦ ?_⟩
  rw [Equiv.refl_apply, associatedProjSystem_eq_codeProjSystem,
    associatedProjSystem_eq_codeProjSystem]
  ext v; simp only [Submodule.mem_map, mem_codeProjSystem]
  exact ⟨fun ⟨_, ⟨φ, rfl⟩, h⟩ ↦ ⟨φ, (hact j φ).symm.trans h⟩,
    fun ⟨φ, h⟩ ↦ ⟨fun s ↦ φ ((bC₁ s).1 j), ⟨φ, rfl⟩, (hact j φ).trans h⟩⟩

private def dotFunctional {m : ℕ} (a : Fin m → F) : Module.Dual F (Fin m → F) where
  toFun v := dotProduct a v
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

private theorem dual_eq_dotFunctional {m : ℕ} (f : Module.Dual F (Fin m → F)) :
    f = dotFunctional (fun r ↦ f (Pi.single r 1)) := LinearMap.ext fun v ↦ by
  have hv : v = ∑ r : Fin m, v r • Pi.single r (1 : F) :=
    funext fun s ↦ by simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, dotFunctional, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private theorem exists_dotFunctional_ne_zero_of_ne_top {m : ℕ}
    {U : Submodule F (Fin m → F)} (hU : U ≠ ⊤) :
    ∃ a : Fin m → F, a ≠ 0 ∧ U ≤ LinearMap.ker (dotFunctional a) := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl U
  have hlt : Module.finrank F U < Module.finrank F (Fin m → F) := by
    simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hU)
  have hKne : K ≠ ⊥ := fun h0 ↦ by
    have := Submodule.finrank_add_eq_of_isCompl hK; rw [h0, finrank_bot] at this; omega
  obtain ⟨v₀, hv₀K, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  have hv₀U : v₀ ∉ U := fun h ↦ hv₀ne (Submodule.disjoint_def.mp hK.disjoint v₀ h hv₀K)
  obtain ⟨f, hfv₀, hfU⟩ := Submodule.exists_le_ker_of_notMem hv₀U
  let a : Fin m → F := fun r ↦ f (Pi.single r 1)
  have hf_eq : f = dotFunctional a := dual_eq_dotFunctional f
  refine ⟨a, fun ha0 ↦ hfv₀ ?_, hf_eq ▸ hfU⟩; rw [hf_eq, ha0]; exact zero_dotProduct v₀

private theorem codeword_apply_eq_zero_iff {m h : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E)
    (a : Fin m → F) (j : ι) :
    (∑ r : Fin m, a r • (bC r).1) j = 0 ↔
      associatedProjSystem bC bE j ≤ LinearMap.ker (dotFunctional a) := by
  have hcoord : (∑ r : Fin m, a r • (bC r).1) j =
      ∑ c : Fin h, Matrix.vecMul a (coordSubMatrix bC bE j) c • bE c := by
    rw [Finset.sum_apply]
    calc
      ∑ r : Fin m, (a r • (bC r).1) j
          = ∑ r : Fin m, ∑ c : Fin h, (a r * bE.repr ((bC r).1 j) c) • bE c := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Pi.smul_apply]; conv_lhs => rhs; rw [← bE.sum_repr ((bC r).1 j)]
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ ↦ smul_smul _ _ _
      _ = ∑ c : Fin h, Matrix.vecMul a (coordSubMatrix bC bE j) c • bE c := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_smul]; rfl
  have hzero : (∑ c : Fin h, Matrix.vecMul a (coordSubMatrix bC bE j) c • bE c = 0) ↔
      ∀ c, Matrix.vecMul a (coordSubMatrix bC bE j) c = 0 :=
    ⟨Fintype.linearIndependent_iff.mp bE.linearIndependent _,
      fun h ↦ Finset.sum_eq_zero fun c _ ↦ by rw [h c, zero_smul]⟩
  rw [hcoord, hzero]; constructor
  · intro h0 v hv; obtain ⟨w, rfl⟩ := mem_associatedProjSystem.mp hv
    change dotProduct a ((coordSubMatrix bC bE j).mulVec w) = 0
    rw [Matrix.dotProduct_mulVec]; exact Finset.sum_eq_zero fun c _ ↦ by rw [h0 c, zero_mul]
  · intro hle c; have hker := hle (mem_associatedProjSystem.mpr ⟨Pi.single c 1, rfl⟩)
    change dotProduct a ((coordSubMatrix bC bE j).mulVec (Pi.single c 1)) = 0 at hker
    rwa [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hker

private theorem isHyperplane_iff_exists_dotFunctional {m : ℕ} {H : Submodule F (Fin m → F)} :
    IsHyperplane H ↔ ∃ a : Fin m → F, a ≠ 0 ∧ H = LinearMap.ker (dotFunctional a) := by
  rw [isHyperplane_iff]; constructor
  · intro hH
    have hq : Module.finrank F ((Fin m → F) ⧸ H) = 1 := by
      have := Submodule.finrank_quotient_add_finrank H; omega
    let b := Module.finBasisOfFinrankEq F ((Fin m → F) ⧸ H) hq
    let g : ((Fin m → F) ⧸ H) →ₗ[F] F := (LinearMap.proj (0 : Fin 1)).comp b.equivFun.toLinearMap
    have hg_inj : Function.Injective g := fun x y hxy ↦
      b.equivFun.injective (funext fun i ↦ by fin_cases i; exact hxy)
    let f : Module.Dual F (Fin m → F) := g.comp H.mkQ
    let a : Fin m → F := fun r ↦ f (Pi.single r 1)
    have hker : LinearMap.ker (dotFunctional a) = H := by
      rw [← dual_eq_dotFunctional f]; ext v
      simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.mkQ_apply]
      exact ⟨fun hv ↦ (Submodule.Quotient.mk_eq_zero H).mp (hg_inj (by simpa using hv)),
        fun hv ↦ by rw [(Submodule.Quotient.mk_eq_zero H).mpr hv, map_zero]⟩
    refine ⟨a, fun ha0 ↦ ?_, hker.symm⟩
    have htop : H = ⊤ := by rw [← hker, ha0]; ext v; exact iff_of_true (zero_dotProduct v) trivial
    rw [htop, finrank_top] at hH; omega
  · rintro ⟨a, ha0, rfl⟩
    have hsurj : Function.Surjective (dotFunctional a) := fun c ↦ by
      obtain ⟨r, hr⟩ := Function.ne_iff.mp ha0; refine ⟨Pi.single r (c * (a r)⁻¹), ?_⟩
      change dotProduct a (Pi.single r (c * (a r)⁻¹)) = c
      rw [dotProduct_single, mul_comm c, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
    have hrank := LinearMap.finrank_range_add_finrank_ker (dotFunctional a)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank; omega

/-- The subspaces of an associated projective `h`-system span `Fin m → F`. -/
theorem iSup_associatedProjSystem_eq_top {m h : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E) :
    (⨆ j : ι, associatedProjSystem bC bE j) = ⊤ := by
  by_contra hne
  obtain ⟨a, ha0, hker⟩ := exists_dotFunctional_ne_zero_of_ne_top hne
  have hx0 : ∑ r : Fin m, a r • (bC r).1 = 0 := funext fun j ↦
    (codeword_apply_eq_zero_iff bC bE a j).mpr ((le_iSup (associatedProjSystem bC bE) j).trans hker)
  have hxC : ∑ r : Fin m, a r • bC r = 0 := Subtype.ext (by rw [Submodule.coe_sum]; simpa using hx0)
  exact ha0 (funext (Fintype.linearIndependent_iff.mp bC.linearIndependent a hxC))

/-- Minimum distance of an `F`-linear code equals the minimum distance of its associated
projective `h`-system. -/
theorem hammingMinDist_eq_projSystemMinDist [Fintype ι] [DecidableEq E] {m h : ℕ}
    {C : Submodule F (ι → E)} (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E) :
    (C : Set (ι → E)).hammingMinDist = projSystemMinDist (associatedProjSystem bC bE) := by
  classical
  change (C.toAddSubgroup : Set (ι → E)).hammingMinDist = _
  rw [Set.hammingMinDist_eq_sInf_hammingNorm, projSystemMinDist_def]
  congr 1; ext d; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, hxC, hx0, rfl⟩
    let a : Fin m → F := fun r ↦ bC.repr ⟨x, hxC⟩ r
    have hx_eq : x = ∑ r : Fin m, a r • (bC r).1 := by
      have := congr_arg Subtype.val (bC.sum_repr ⟨x, hxC⟩).symm
      rw [Submodule.coe_sum] at this; simpa [a] using this
    have ha0 : a ≠ 0 := fun h ↦ hx0 (by rw [hx_eq, h]; simp)
    refine ⟨LinearMap.ker (dotFunctional a),
      isHyperplane_iff_exists_dotFunctional.mpr ⟨a, ha0, rfl⟩, ?_⟩
    simp only [hammingNorm]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx_eq]
    exact (not_iff_not.mpr (codeword_apply_eq_zero_iff bC bE a j)).symm
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨a, ha0, rfl⟩ := isHyperplane_iff_exists_dotFunctional.mp hH
    let x : ι → E := ∑ r : Fin m, a r • (bC r).1
    have hxC : x ∈ C := C.sum_mem fun r _ ↦ C.smul_mem (a r) (bC r).2
    have hx0 : x ≠ 0 := fun h ↦ ha0 (funext (Fintype.linearIndependent_iff.mp bC.linearIndependent
      a (Subtype.ext (by rw [Submodule.coe_sum]; simpa [x] using h))))
    refine ⟨x, hxC, hx0, ?_⟩; simp only [hammingNorm]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
    exact not_iff_not.mpr (codeword_apply_eq_zero_iff bC bE a j)

/-- The associated projective system of an `F`-linear code is a projective `h`-system. -/
theorem isProjectiveHSystem_associatedProjSystem [Fintype ι] [DecidableEq E] {m h : ℕ}
    {C : Submodule F (ι → E)} (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E) :
    IsProjectiveHSystem h (C : Set (ι → E)).hammingMinDist (associatedProjSystem bC bE) := by
  rw [isProjectiveHSystem_iff]
  refine ⟨fun j ↦ ?_, iSup_associatedProjSystem_eq_top bC bE,
    (hammingMinDist_eq_projSystemMinDist bC bE).symm⟩
  rw [associatedProjSystem_def]
  exact (LinearMap.finrank_range_le _).trans (by rw [Module.finrank_fin_fun])

private theorem exists_matrix_range_eq {m h : ℕ} (U : Submodule F (Fin m → F))
    (hU : Module.finrank F U ≤ h) :
    ∃ G : Matrix (Fin m) (Fin h) F, LinearMap.range G.mulVecLin = U := by
  let bU := Module.finBasis F U
  let L : (Fin h → F) →ₗ[F] (Fin m → F) :=
    { toFun := fun w ↦ ∑ c : Fin (Module.finrank F U), w ⟨c.1, lt_of_lt_of_le c.2 hU⟩ • (bU c).1
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  change LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' L)) = U; rw [Matrix.toLin'_toMatrix']
  ext v; simp only [LinearMap.mem_range, L, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨fun ⟨_, hv⟩ ↦ hv ▸ U.sum_mem fun c _ ↦ U.smul_mem _ (bU c).2, fun hv ↦
    ⟨fun i ↦ if hi : i.1 < Module.finrank F U then bU.repr ⟨v, hv⟩ ⟨i.1, hi⟩ else 0, ?_⟩⟩
  have hsum := congr_arg Subtype.val (bU.sum_repr ⟨v, hv⟩)
  rw [Submodule.coe_sum] at hsum; simpa using hsum

/-- A chosen `m × h` matrix over `F` whose column space equals `π j`. -/
def projSystemSubMatrix {m h : ℕ} (π : ι → Submodule F (Fin m → F))
    (hdim : ∀ j, Module.finrank F (π j) ≤ h) (j : ι) : Matrix (Fin m) (Fin h) F :=
  (exists_matrix_range_eq (π j) (hdim j)).choose

/-- Specification of `projSystemSubMatrix`: its column space equals `π j`. -/
theorem projSystemSubMatrix_spec {m h : ℕ} (π : ι → Submodule F (Fin m → F))
    (hdim : ∀ j, Module.finrank F (π j) ≤ h) (j : ι) :
    LinearMap.range (projSystemSubMatrix π hdim j).mulVecLin = π j :=
  (exists_matrix_range_eq (π j) (hdim j)).choose_spec

/-- Canonical encoding linear map `(Fin m → F) →ₗ[F] (ι → E)` determined by a projective
`h`-system `π : ι → Submodule F (Fin m → F)` and an `F`-basis `bE` of `E`. -/
def projSystemEncode {m h : ℕ} (bE : Module.Basis (Fin h) F E)
    (π : ι → Submodule F (Fin m → F)) (hdim : ∀ j, Module.finrank F (π j) ≤ h) :
    (Fin m → F) →ₗ[F] (ι → E) where
  toFun a j := ∑ c : Fin h, Matrix.vecMul a (projSystemSubMatrix π hdim j) c • bE c
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply, Matrix.add_vecMul, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, Matrix.smul_vecMul, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Definitional unfolding of `projSystemEncode`. -/
theorem projSystemEncode_def {m h : ℕ} (bE : Module.Basis (Fin h) F E)
    (π : ι → Submodule F (Fin m → F)) (hdim : ∀ j, Module.finrank F (π j) ≤ h) :
    projSystemEncode bE π hdim =
      { toFun := fun a j ↦ ∑ c : Fin h, Matrix.vecMul a (projSystemSubMatrix π hdim j) c • bE c
        map_add' := fun _ _ ↦ funext fun _ ↦ by
          simp only [Pi.add_apply, Matrix.add_vecMul, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by
          simp only [Pi.smul_apply, Matrix.smul_vecMul, smul_eq_mul, mul_smul, Finset.smul_sum,
            RingHom.id_apply] } := by unfold projSystemEncode; rfl

/-- Evaluation of `projSystemEncode bE π hdim` at `a : Fin m → F` and coordinate `j : ι`. -/
@[simp, grind =]
theorem projSystemEncode_apply {m h : ℕ} (bE : Module.Basis (Fin h) F E)
    (π : ι → Submodule F (Fin m → F)) (hdim : ∀ j, Module.finrank F (π j) ≤ h)
    (a : Fin m → F) (j : ι) :
    projSystemEncode bE π hdim a j =
      ∑ c : Fin h, Matrix.vecMul a (projSystemSubMatrix π hdim j) c • bE c := by
  unfold projSystemEncode; rfl

/-- The `F`-linear code associated to a projective `h`-system `π : ι → Submodule F (Fin m → F)`
with respect to an `F`-basis `bE` of `E`. -/
def codeOfProjSystem {m h : ℕ} (bE : Module.Basis (Fin h) F E)
    (π : ι → Submodule F (Fin m → F)) (hdim : ∀ j, Module.finrank F (π j) ≤ h) :
    Submodule F (ι → E) := LinearMap.range (projSystemEncode bE π hdim)

/-- Definitional unfolding of `codeOfProjSystem`. -/
theorem codeOfProjSystem_def {m h : ℕ} (bE : Module.Basis (Fin h) F E)
    (π : ι → Submodule F (Fin m → F)) (hdim : ∀ j, Module.finrank F (π j) ≤ h) :
    codeOfProjSystem bE π hdim = LinearMap.range (projSystemEncode bE π hdim) := by
  unfold codeOfProjSystem; rfl

/-- Membership in `codeOfProjSystem bE π hdim`. -/
@[simp, grind =]
theorem mem_codeOfProjSystem {m h : ℕ} {bE : Module.Basis (Fin h) F E}
    {π : ι → Submodule F (Fin m → F)} {hdim : ∀ j, Module.finrank F (π j) ≤ h}
    {y : ι → E} :
    y ∈ codeOfProjSystem bE π hdim ↔ ∃ a : Fin m → F, projSystemEncode bE π hdim a = y := by
  rw [codeOfProjSystem_def, LinearMap.mem_range]

private theorem projSystemEncode_injective {m h : ℕ} (bE : Module.Basis (Fin h) F E)
    (π : ι → Submodule F (Fin m → F)) (hdim : ∀ j, Module.finrank F (π j) ≤ h)
    (hspan : (⨆ j, π j) = ⊤) : Function.Injective (projSystemEncode bE π hdim) :=
      (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
  have hker : (⨆ j, π j) ≤ LinearMap.ker (dotFunctional a) := iSup_le fun j ↦ by
    rw [← projSystemSubMatrix_spec π hdim j]; rintro v ⟨w, rfl⟩
    change dotProduct a ((projSystemSubMatrix π hdim j).mulVec w) = 0
    rw [Matrix.dotProduct_mulVec]
    have h0 := Fintype.linearIndependent_iff.mp bE.linearIndependent _ (congr_fun ha j)
    exact Finset.sum_eq_zero fun c _ ↦ by rw [h0 c, zero_mul]
  rw [hspan, top_le_iff] at hker; ext r
  have := LinearMap.mem_ker.mp (show Pi.single r (1 : F) ∈ LinearMap.ker (dotFunctional a) by
    rw [hker]; trivial)
  change dotProduct a (Pi.single r 1) = 0 at this; simpa [dotProduct_single] using this

private theorem exists_basis_codeOfProjSystem_eq {m h : ℕ} (bE : Module.Basis (Fin h) F E)
    (π : ι → Submodule F (Fin m → F)) (hdim : ∀ j, Module.finrank F (π j) ≤ h)
    (hspan : (⨆ j, π j) = ⊤) :
    ∃ bC₀ : Module.Basis (Fin m) F (codeOfProjSystem bE π hdim),
      associatedProjSystem bC₀ bE = π := by
  let eEnc : (Fin m → F) ≃ₗ[F] codeOfProjSystem bE π hdim :=
    (LinearEquiv.ofInjective (projSystemEncode bE π hdim)
      (projSystemEncode_injective bE π hdim hspan)).trans
      (LinearEquiv.ofEq _ _ (codeOfProjSystem_def bE π hdim).symm)
  refine ⟨(Pi.basisFun F (Fin m)).map eEnc, funext fun j ↦ ?_⟩
  rw [associatedProjSystem_def, ← projSystemSubMatrix_spec π hdim j]
  congr 2; ext r c; rw [coordSubMatrix_apply]
  have hval : (((Pi.basisFun F (Fin m)).map eEnc) r).1 j =
      ∑ d : Fin h, Matrix.vecMul (Pi.single r 1) (projSystemSubMatrix π hdim j) d • bE d := by
    simp only [eEnc, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply,
      LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply, projSystemEncode_apply]
  rw [hval, ← Module.Basis.equivFun_apply, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.vecMul,
    dotProduct, ite_mul, one_mul, zero_mul]

/-- The code constructed from a projective `h`-system has `F`-dimension `m`. -/
theorem finrank_codeOfProjSystem {m h : ℕ} (bE : Module.Basis (Fin h) F E)
    (π : ι → Submodule F (Fin m → F)) (hdim : ∀ j, Module.finrank F (π j) ≤ h)
    (hspan : (⨆ j, π j) = ⊤) :
    Module.finrank F (codeOfProjSystem bE π hdim) = m := by
  rw [codeOfProjSystem_def, LinearMap.finrank_range_of_inj
    (projSystemEncode_injective bE π hdim hspan), Module.finrank_fin_fun]

/-- The projective `h`-system associated to `codeOfProjSystem bE π hdim` is `PGL`-equivalent to
`π`. -/
theorem associatedProjSystem_codeOfProjSystem_pglEquivalent {m h : ℕ}
    (bE : Module.Basis (Fin h) F E) (π : ι → Submodule F (Fin m → F))
    (hdim : ∀ j, Module.finrank F (π j) ≤ h) (hspan : (⨆ j, π j) = ⊤)
    (bC : Module.Basis (Fin m) F (codeOfProjSystem bE π hdim)) :
    IsPGLEquivalent (associatedProjSystem bC bE) π := by
  obtain ⟨bC₀, hcoord⟩ := exists_basis_codeOfProjSystem_eq bE π hdim hspan
  have h1 := associatedProjSystem_pglEquivalent_of_basis bC bC₀ bE
  rwa [hcoord] at h1

/-- The code constructed from a projective `h`-system of minimum distance `d` has Hamming minimum
distance `d`. -/
theorem hammingMinDist_codeOfProjSystem [Fintype ι] [DecidableEq E] {m h d : ℕ}
    (bE : Module.Basis (Fin h) F E) (π : ι → Submodule F (Fin m → F))
    (hπ : IsProjectiveHSystem h d π) :
    (codeOfProjSystem bE π (isProjectiveHSystem_iff.mp hπ).1 : Set (ι → E)).hammingMinDist = d := by
  have hπ' := isProjectiveHSystem_iff.mp hπ
  obtain ⟨bC₀, hcoord⟩ := exists_basis_codeOfProjSystem_eq bE π hπ'.1 hπ'.2.1
  rw [hammingMinDist_eq_projSystemMinDist bC₀ bE, hcoord, hπ'.2.2]

private theorem exists_linearEquiv_comp_eq_of_range_eq {U V : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [AddCommGroup V] [Module F V] (A B : U →ₗ[F] V)
    (h : LinearMap.range A = LinearMap.range B) :
    ∃ ψ : U ≃ₗ[F] U, A.comp ψ.toLinearMap = B := by
  obtain ⟨KA, hKA⟩ := Submodule.exists_isCompl (LinearMap.ker A)
  obtain ⟨KB, hKB⟩ := Submodule.exists_isCompl (LinearMap.ker B)
  have hker_dim : Module.finrank F (LinearMap.ker B) = Module.finrank F (LinearMap.ker A) := by
    have hA := LinearMap.finrank_range_add_finrank_ker A
    have hB := LinearMap.finrank_range_add_finrank_ker B; rw [h] at hA; omega
  let eKer : LinearMap.ker B ≃ₗ[F] LinearMap.ker A := LinearEquiv.ofFinrankEq _ _ hker_dim
  have mkBij : ∀ {T : U →ₗ[F] V} {K : Submodule F U}, IsCompl (LinearMap.ker T) K →
      Function.Bijective (T.rangeRestrict.comp K.subtype) := fun {T K} hK ↦
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨u, hu⟩ h0 ↦ Subtype.ext
      (Submodule.disjoint_def.mp hK.disjoint u (LinearMap.mem_ker.mpr (congr_arg Subtype.val h0))
        hu),
     fun ⟨_, ⟨u, rfl⟩⟩ ↦ by
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp (hK.sup_eq_top ▸ trivial :
        u ∈ LinearMap.ker T ⊔ K)
      exact ⟨⟨u₂, hu₂⟩, Subtype.ext (by simp [LinearMap.mem_ker.mp hu₁])⟩⟩
  let eKA : KA ≃ₗ[F] LinearMap.range A := LinearEquiv.ofBijective _ (mkBij hKA)
  let eKB : KB ≃ₗ[F] LinearMap.range B := LinearEquiv.ofBijective _ (mkBij hKB)
  let eComp : KB ≃ₗ[F] KA := (eKB.trans (LinearEquiv.ofEq _ _ h.symm)).trans eKA.symm
  let eSplitB : (LinearMap.ker B × KB) ≃ₗ[F] U := Submodule.prodEquivOfIsCompl _ _ hKB
  let eSplitA : (LinearMap.ker A × KA) ≃ₗ[F] U := Submodule.prodEquivOfIsCompl _ _ hKA
  let ψ : U ≃ₗ[F] U := (eSplitB.symm.trans (eKer.prodCongr eComp)).trans eSplitA
  refine ⟨ψ, LinearMap.ext fun u ↦ ?_⟩
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := eSplitB.surjective u
  have h1 : A (eKer u₁).1 = 0 := LinearMap.mem_ker.mp (eKer u₁).2
  have h2 : B u₁.1 = 0 := LinearMap.mem_ker.mp u₁.2
  have h3 : A (eComp u₂).1 = B u₂.1 :=
    congr_arg Subtype.val (eKA.apply_symm_apply (LinearEquiv.ofEq _ _ h.symm (eKB u₂)))
  simp [ψ, eSplitA, eSplitB, h1, h2, h3]

/-- Two `F`-linear codes of the same dimension are `F`-equivalent if and only if their associated
projective `h`-systems are `PGL`-equivalent. -/
theorem isFqEquivalent_iff_associatedProjSystem_pglEquivalent {m h : ℕ}
    {C : Submodule F (ι → E)} {D : Submodule F (κ → E)}
    (bC : Module.Basis (Fin m) F C) (bD : Module.Basis (Fin m) F D)
    (bE : Module.Basis (Fin h) F E) :
    IsFqEquivalent C D ↔
      IsPGLEquivalent (associatedProjSystem bC bE) (associatedProjSystem bD bE) := by
  constructor
  · intro hCD; obtain ⟨σ, φ, rfl⟩ := isFqEquivalent_iff.mp hCD
    let bC' : Module.Basis (Fin m) F (C.map (coordMap σ φ).toLinearMap) :=
      bC.map ((coordMap σ φ).submoduleMap C)
    have hsys : ∀ j : κ, codeProjSystem bC' j = codeProjSystem bC (σ j) := fun j ↦ by
      ext v; simp only [mem_codeProjSystem]
      exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.comp (φ j).toLinearMap, hψ⟩,
        fun ⟨ψ, hψ⟩ ↦ ⟨ψ.comp (φ j).symm.toLinearMap,
          by rw [← hψ]; exact funext fun r ↦ congr_arg ψ ((φ j).symm_apply_apply _)⟩⟩
    obtain ⟨e, τ, hmap⟩ :=
      isPGLEquivalent_iff.mp (associatedProjSystem_pglEquivalent_of_basis bC' bD bE)
    refine isPGLEquivalent_iff.mpr ⟨e, τ.trans σ, fun j ↦ ?_⟩
    rw [Equiv.trans_apply, associatedProjSystem_eq_codeProjSystem, ← hsys (τ j),
      ← associatedProjSystem_eq_codeProjSystem bC' bE, hmap j]
  · intro hpgl; obtain ⟨e, σ, hmap⟩ := isPGLEquivalent_iff.mp hpgl
    let M : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' e.toLinearMap
    let N : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' e.symm.toLinearMap
    have hMN : M * N = 1 := by
      rw [← LinearMap.toMatrix'_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
        LinearMap.ext e.apply_symm_apply, LinearMap.toMatrix'_id]
    have hNM : N * M = 1 := by
      rw [← LinearMap.toMatrix'_comp, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
        LinearMap.ext e.symm_apply_apply, LinearMap.toMatrix'_id]
    let eAdj := matrixLinearEquiv M.transpose N.transpose
      (by rw [← Matrix.transpose_mul, hNM, Matrix.transpose_one])
      (by rw [← Matrix.transpose_mul, hMN, Matrix.transpose_one])
    let bC' : Module.Basis (Fin m) F C := bC.map ((bC.equivFun.trans eAdj).trans bC.equivFun.symm)
    have hbC' : ∀ r : Fin m, bC' r = ∑ s : Fin m, M r s • bC s := fun r ↦
      bC.equivFun.injective <| funext fun s ↦ by
        simp only [bC', Module.Basis.map_apply, LinearEquiv.trans_apply,
          LinearEquiv.apply_symm_apply, Module.Basis.equivFun_self, eAdj, matrixLinearEquiv,
          LinearEquiv.coe_ofLinearMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
    have hrange_eq : ∀ j : κ,
        LinearMap.range (coordSubMatrix bC' bE (σ j)).mulVecLin =
          LinearMap.range (coordSubMatrix bD bE j).mulVecLin := fun j ↦ by
      change associatedProjSystem bC' bE (σ j) = associatedProjSystem bD bE j
      rw [← hmap j, associatedProjSystem_eq_codeProjSystem, associatedProjSystem_eq_codeProjSystem]
      have heM : ∀ v : Fin m → F, e v = M.mulVec v := fun v ↦
        congr_fun (congr_arg DFunLike.coe (Matrix.toLin'_toMatrix' e.toLinearMap).symm) v
      have hact : ∀ ψ : Module.Dual F E,
          e (fun s ↦ ψ ((bC s).1 (σ j))) = fun r ↦ ψ ((bC' r).1 (σ j)) := fun ψ ↦ by
        rw [heM]; ext r
        simp only [Matrix.mulVec, dotProduct, hbC' r, Submodule.coe_sum, SetLike.val_smul,
          Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul]
      ext v; simp only [Submodule.mem_map, mem_codeProjSystem]
      exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨fun s ↦ ψ ((bC s).1 (σ j)), ⟨ψ, rfl⟩, (hact ψ).trans hψ⟩,
        fun ⟨_, ⟨ψ, rfl⟩, hv⟩ ↦ ⟨ψ, (hact ψ).symm.trans hv⟩⟩
    have hφ : ∀ j : κ, ∃ φj : E ≃ₗ[F] E,
        ∀ r : Fin m, φj ((bC' r).1 (σ j)) = (bD r).1 j := fun j ↦ by
      obtain ⟨ψ, hψ⟩ := exists_linearEquiv_comp_eq_of_range_eq
        (coordSubMatrix bC' bE (σ j)).mulVecLin (coordSubMatrix bD bE j).mulVecLin (hrange_eq j)
      let P : Matrix (Fin h) (Fin h) F := LinearMap.toMatrix' ψ.toLinearMap
      let Q : Matrix (Fin h) (Fin h) F := LinearMap.toMatrix' ψ.symm.toLinearMap
      have hPQ : P * Q = 1 := by
        rw [← LinearMap.toMatrix'_comp, show ψ.toLinearMap.comp ψ.symm.toLinearMap = LinearMap.id
          from LinearMap.ext ψ.apply_symm_apply, LinearMap.toMatrix'_id]
      have hQP : Q * P = 1 := by
        rw [← LinearMap.toMatrix'_comp, show ψ.symm.toLinearMap.comp ψ.toLinearMap = LinearMap.id
          from LinearMap.ext ψ.symm_apply_apply, LinearMap.toMatrix'_id]
      have hG : coordSubMatrix bC' bE (σ j) * P = coordSubMatrix bD bE j := by
        apply Matrix.toLin'.injective
        change (coordSubMatrix bC' bE (σ j) * P).mulVecLin = (coordSubMatrix bD bE j).mulVecLin
        rw [Matrix.mulVecLin_mul]
        change (coordSubMatrix bC' bE (σ j)).mulVecLin.comp (Matrix.toLin' P) = _
        rw [Matrix.toLin'_toMatrix']; exact hψ
      let eP := matrixLinearEquiv P.transpose Q.transpose
        (by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one])
        (by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one])
      refine ⟨(bE.equivFun.trans eP).trans bE.equivFun.symm, fun r ↦ ?_⟩
      apply bE.equivFun.injective; ext c
      have hrc := congr_fun (congr_fun hG r) c; rw [Matrix.mul_apply] at hrc
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      change (P.transpose.mulVec (bE.equivFun ((bC' r).1 (σ j)))) c = bE.equivFun ((bD r).1 j) c
      rw [Matrix.mulVec, dotProduct]
      simp_rw [Module.Basis.equivFun_apply, Matrix.transpose_apply, ← coordSubMatrix_apply]
      rw [← hrc]; exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    choose φ hφ using hφ; refine isFqEquivalent_iff.mpr ⟨σ, φ, ?_⟩
    ext y; constructor
    · rintro ⟨x, hxC, rfl⟩
      have hx : x = ∑ r : Fin m, bC'.repr ⟨x, hxC⟩ r • (bC' r).1 := by
        have := congr_arg Subtype.val (bC'.sum_repr ⟨x, hxC⟩).symm
        rw [Submodule.coe_sum] at this; simpa using this
      rw [hx, map_sum]; refine D.sum_mem fun r _ ↦ ?_
      rw [map_smul, LinearEquiv.coe_toLinearMap,
        show coordMap σ φ (bC' r).1 = (bD r).1 from funext fun j ↦ hφ j r]
      exact D.smul_mem _ (bD r).2
    · intro hyD
      have hy : y = ∑ r : Fin m, bD.repr ⟨y, hyD⟩ r • (bD r).1 := by
        have := congr_arg Subtype.val (bD.sum_repr ⟨y, hyD⟩).symm
        rw [Submodule.coe_sum] at this; simpa using this
      refine ⟨∑ r : Fin m, bD.repr ⟨y, hyD⟩ r • (bC' r).1,
        C.sum_mem fun r _ ↦ C.smul_mem _ (bC' r).2, ?_⟩
      rw [map_sum]; conv_rhs => rw [hy]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [map_smul, LinearEquiv.coe_toLinearMap]
        exact congr_arg (bD.repr ⟨y, hyD⟩ r • ·) (funext fun j ↦ hφ j r)

end ProjectiveSystemsTheory

end Papers.arxiv_2209_09767
