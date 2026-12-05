module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chungan Ji, Dasheng Wei, "On the number of
   certain Galois extensions of local fields", arXiv:2207.06575,
   https://arxiv.org/abs/2207.06575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Papers.arxiv_2207_06575.Notation
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex

import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2207_06575.AlternatingFourDescent
import Papers.arxiv_2207_06575.DihedralConstruction
import Papers.arxiv_2207_06575.DihedralStructure
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.FieldTheory.IntermediateField.Lift
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
import TauCeti.NumberTheory.LocalField.QuadraticForm.HilbertSymbolForm
import TauCeti.NumberTheory.LocalField.SquareClass
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Counting `D₈`-Galois Extensions of Dyadic Local Fields

This module computes the exact number `ν(F, D₈)` of `DihedralGroup 4`-Galois subextensions of
`SeparableClosure F / F` for any finite extension `F / ℚ_[2]` (Section 4, Proposition 4.3 of
Chungan Ji and Dasheng Wei, "On the number of certain Galois extensions of local fields",
`arXiv:2207.06575v1`).

Using the structural forward map `dihedralPair` and Hilbert-symbol admissibility criterion from
`DihedralStructure` together with the explicit `D₈`-field construction from `DihedralConstruction`,
we count admissible `(c, W)` pairs in `(Fˣ/(Fˣ)², hilbertSymbolForm F)` and parametrize each
`D₈`-fiber by `(Fˣ/(Fˣ)²) / W` of cardinality `q^e`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`.

## Main declarations

* `Papers.«arxiv-2207.06575».galoisExtensionCount_dihedralFour_of_isPrimitiveRoot`: when `F`
  contains a primitive `4`-th root of unity (`-1 ∈ (Fˣ)²`),
  `galoisExtensionCount F (DihedralGroup 4) = q ^ e * (q ^ e - 1) * (4 * q ^ e - 1)`.
* `Papers.«arxiv-2207.06575».galoisExtensionCount_dihedralFour_of_not_isPrimitiveRoot`: when `F`
  contains no primitive `4`-th root of unity (`-1 ∉ (Fˣ)²`),
  `galoisExtensionCount F (DihedralGroup 4) = q ^ e * (2 * q ^ e - 1) ^ 2`.

## Source correspondence

* `main.tex`, Section 4, proof of Proposition 4.3 (counting
  `ν(F, D₈)`):
  - `galoisExtensionCount_dihedralFour_of_isPrimitiveRoot`
  - `galoisExtensionCount_dihedralFour_of_not_isPrimitiveRoot`
-/

public section
noncomputable section

namespace Papers.arxiv_2207_06575

open ValuativeRel TauCeti IntermediateField

/-! ### 1. Counting admissible `(c, W)` pairs in an `𝔽₂`-bilinear space -/

section BilinearPairCounting

private lemma zmod_two_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact Or.inl rfl
  · right
    have hlt : t.val < 2 := t.isLt
    have hne : t.val ≠ 0 := fun h ↦ ht (ZMod.val_injective 2 h)
    have h1 : (1 : ZMod 2).val = 1 := by decide
    exact ZMod.val_injective 2 (by omega)

private lemma zmod_two_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
  simpa [two_smul] using h

private lemma zmod_two_neg_eq_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    -x = x :=
  neg_eq_iff_add_eq_zero.mpr (zmod_two_add_self x)

private lemma natCard_submodule_eq_four_of_finrank_eq_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] {W : Submodule (ZMod 2) V}
    (hW : Module.finrank (ZMod 2) W = 2) : Nat.card W = 4 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W), Nat.card_zmod, hW]; decide

private lemma ncard_two_dim_submodules_le_containing {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (U : Submodule (ZMod 2) V) {c : V}
    (hc0 : c ≠ 0) (hcU : c ∈ U) :
    {W : Submodule (ZMod 2) V | W ≤ U ∧ Module.finrank (ZMod 2) W = 2 ∧ c ∈ W}.ncard =
      (Nat.card U - 2) / 2 := by
  classical
  let S : Set (Submodule (ZMod 2) V) :=
    {W | W ≤ U ∧ Module.finrank (ZMod 2) W = 2 ∧ c ∈ W}
  let T : Set U := {a : U | (a : V) ≠ 0 ∧ (a : V) ≠ c}
  have hT_fin : T.Finite := Set.toFinite T
  have hS_fin : S.Finite := Set.toFinite S
  have h0ne : (0 : U) ≠ ⟨c, hcU⟩ := fun h ↦ hc0 (congrArg Subtype.val h).symm
  have hT_eq : T = Set.univ \ ({0, ⟨c, hcU⟩} : Set U) := by
    ext a
    simp only [T, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_and, not_or, ne_eq, Subtype.ext_iff]
    rfl
  have hT_card : hT_fin.toFinset.card = Nat.card U - 2 := by
    rw [← Set.ncard_coe_finset, hT_fin.coe_toFinset, hT_eq,
      Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Set.ncard_pair h0ne]
  let f : U → Submodule (ZMod 2) V := fun a ↦ Submodule.span (ZMod 2) ({c, (a : V)} : Set V)
  have hmaps : ∀ a ∈ hT_fin.toFinset, f a ∈ hS_fin.toFinset := fun a ha ↦ by
    have ha' := (hT_fin.mem_toFinset).mp ha
    rw [hS_fin.mem_toFinset]
    refine ⟨Submodule.span_le.mpr ?_, finrank_span_pair_zmod_two hc0 ha'.1 ha'.2,
      Submodule.subset_span (by simp)⟩
    rintro x (rfl | rfl) <;> [exact hcU; exact a.2]
  have hfiber : ∀ W ∈ hS_fin.toFinset, (hT_fin.toFinset.filter fun a ↦ f a = W).card = 2 := by
    intro W hW
    obtain ⟨hWU, hWdim, hcW⟩ := (hS_fin.mem_toFinset).mp hW
    have hWcard : Nat.card W = 4 := natCard_submodule_eq_four_of_finrank_eq_two hWdim
    have hfilt_eq : ((hT_fin.toFinset.filter fun a ↦ f a = W) : Set U) =
        {a : U | (a : V) ∈ W ∧ (a : V) ≠ 0 ∧ (a : V) ≠ c} := by
      ext a
      simp only [Finset.mem_coe, Finset.mem_filter, hT_fin.mem_toFinset, Set.mem_ofPred_eq, T]
      refine ⟨fun ⟨⟨ha0, hac⟩, hfa⟩ ↦ ⟨hfa ▸ Submodule.subset_span (by simp), ha0, hac⟩,
        fun ⟨haW, ha0, hac⟩ ↦ ⟨⟨ha0, hac⟩, Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> assumption))
          (by rw [finrank_span_pair_zmod_two hc0 ha0 hac, hWdim])⟩⟩
    let e : {a : U // (a : V) ∈ W ∧ (a : V) ≠ 0 ∧ (a : V) ≠ c} ≃
        {b : W // (b : V) ≠ 0 ∧ (b : V) ≠ c} :=
      { toFun := fun a ↦ ⟨⟨a.1.1, a.2.1⟩, a.2.2⟩
        invFun := fun b ↦ ⟨⟨b.1.1, hWU b.1.2⟩, ⟨b.1.2, b.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hWset : {b : W | (b : V) ≠ 0 ∧ (b : V) ≠ c} = Set.univ \ ({0, ⟨c, hcW⟩} : Set W) := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_and, not_or, ne_eq, Subtype.ext_iff]
      rfl
    rw [← Set.ncard_coe_finset, hfilt_eq, ← Nat.card_coe_set_eq]
    change Nat.card {a : U // (a : V) ∈ W ∧ (a : V) ≠ 0 ∧ (a : V) ≠ c} = 2
    rw [Nat.card_congr e]
    change Nat.card {b : W | (b : V) ≠ 0 ∧ (b : V) ≠ c} = 2
    rw [Nat.card_coe_set_eq, hWset, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, hWcard,
      Set.ncard_pair (fun h ↦ hc0 (congrArg Subtype.val h).symm)]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hT_card, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_coe_finset, hS_fin.coe_toFinset] at hsum
  exact Nat.eq_div_of_mul_eq_left (by decide : 2 ≠ 0) hsum.symm

private lemma natCard_ker_bilinForm {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (hB : B.Nondegenerate) (v : V) :
    (v = 0 → Nat.card (LinearMap.ker (B v)) = Nat.card V) ∧
      (v ≠ 0 → 2 * Nat.card (LinearMap.ker (B v)) = Nat.card V) := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · subst hv; rw [map_zero, LinearMap.ker_zero]
    exact Nat.card_congr (Submodule.topEquiv (R := ZMod 2) (M := V)).toEquiv
  · have hne : B v ≠ 0 := fun h0 ↦ hv (hB.1 v fun y ↦ by simpa using LinearMap.congr_fun h0 y)
    have hsurj : Function.Surjective (B v) := by
      obtain ⟨y, hy⟩ : ∃ y, B v y ≠ 0 := by by_contra! h; exact hne (LinearMap.ext h)
      exact fun r ↦ ⟨r • y, by
        rw [map_smul, (zmod_two_cases (B v y)).resolve_left hy, smul_eq_mul, mul_one]⟩
    have hq : Nat.card (V ⧸ LinearMap.ker (B v)) = 2 := by
      rw [Nat.card_congr ((B v).quotKerEquivOfSurjective hsurj).toEquiv, Nat.card_zmod]
    have hlag := (LinearMap.ker (B v)).toAddSubgroup.card_mul_index
    rw [AddSubgroup.index_eq_card] at hlag
    change Nat.card (LinearMap.ker (B v)) * Nat.card (V ⧸ LinearMap.ker (B v)) = Nat.card V
      at hlag
    rw [hq, mul_comm] at hlag; exact hlag

private lemma ncard_admissiblePairs_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (B : LinearMap.BilinForm (ZMod 2) V) (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) (ω : V)
    (hdiag : ∀ x, B x x = B x ω) {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card V = 4 * m) :
    (ω = 0 → (admissiblePairs B ω).ncard = (4 * m - 1) * (m - 1)) ∧
      (ω ≠ 0 → (admissiblePairs B ω).ncard = (2 * m - 1) ^ 2) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S := admissiblePairs B ω
  have hS_fin : S.Finite := Set.toFinite S
  let T : Finset V := Finset.univ.filter fun c : V ↦ c ≠ 0
  have hT_card : T.card = 4 * m - 1 := by
    have hsub : T = Finset.univ \ ({0} : Finset V) := by ext c; simp [T]
    rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcard, Finset.card_singleton]
  have hfib (c : V) (hc0 : c ≠ 0) :
      (hS_fin.toFinset.filter fun p ↦ p.1 = c).card =
        (if c = ω then 2 * m - 1 else m - 1) := by
    let U : Submodule (ZMod 2) V := LinearMap.ker (B (c + ω))
    have hcU : c ∈ U := by
      rw [LinearMap.mem_ker, hBsymm.eq, map_add (B c) c ω, hdiag c, zmod_two_add_self]
    let Tset : Set (Submodule (ZMod 2) V) :=
      {W | W ≤ U ∧ Module.finrank (ZMod 2) W = 2 ∧ c ∈ W}
    let e : {p : V × Submodule (ZMod 2) V // p ∈ hS_fin.toFinset.filter fun p ↦ p.1 = c} ≃
        Tset :=
      { toFun := fun ⟨⟨c', W⟩, hp⟩ ↦
          have hp' := Finset.mem_filter.mp hp
          have hc' : c' = c := hp'.2
          have hS' := mem_admissiblePairs_iff.mp ((hS_fin.mem_toFinset).mp hp'.1)
          ⟨W, ⟨fun x hxW ↦ by rw [LinearMap.mem_ker, hBsymm.eq]; exact hc' ▸ hS'.2.2.2 x hxW,
            hS'.2.1, hc' ▸ hS'.2.2.1⟩⟩
        invFun := fun ⟨W, hWU, hWdim, hcW⟩ ↦
          ⟨(c, W), Finset.mem_filter.mpr ⟨(hS_fin.mem_toFinset).mpr (mem_admissiblePairs_iff.mpr
            ⟨hc0, hWdim, hcW, fun x hxW ↦ by
              rw [hBsymm.eq]; exact LinearMap.mem_ker.mp (hWU hxW)⟩), rfl⟩⟩
        left_inv := fun ⟨⟨c', W⟩, hp⟩ ↦ by
          have hc' : c' = c := (Finset.mem_filter.mp hp).2; subst hc'; rfl
        right_inv := fun _ ↦ rfl }
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    change Nat.card {p : V × Submodule (ZMod 2) V //
      p ∈ hS_fin.toFinset.filter fun p ↦ p.1 = c} = _
    rw [Nat.card_congr e, Nat.card_coe_set_eq, ncard_two_dim_submodules_le_containing U hc0 hcU]
    split_ifs with hcω
    · rw [((natCard_ker_bilinForm B hBnd (c + ω)).1 (by rw [hcω, zmod_two_add_self])).trans hcard]
      omega
    · have hne0 : c + ω ≠ 0 := fun h ↦ hcω <| by
        have h' := congrArg (fun z ↦ z + ω) h; simpa [add_assoc, zmod_two_add_self] using h'
      have hU2 : 2 * Nat.card U = 4 * m :=
        ((natCard_ker_bilinForm B hBnd (c + ω)).2 hne0).trans hcard
      have hU_card : Nat.card U = 2 * m := by omega
      rw [hU_card]; omega
  have hmaps : ∀ p ∈ hS_fin.toFinset, p.1 ∈ T := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_admissiblePairs_iff.mp
      ((hS_fin.mem_toFinset).mp hp)).1⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl fun c hc ↦ hfib c (Finset.mem_filter.mp hc).2] at hsum
  have hScard : (admissiblePairs B ω).ncard = hS_fin.toFinset.card := by
    rw [← Set.ncard_coe_finset hS_fin.toFinset, hS_fin.coe_toFinset]
  rw [hScard, hsum]
  refine ⟨fun hω ↦ ?_, fun hω ↦ ?_⟩
  · rw [Finset.sum_congr rfl fun c hc ↦ ite_eq_right_iff.mpr
        (fun h ↦ ((hω ▸ (Finset.mem_filter.mp hc).2) h).elim),
      Finset.sum_const, smul_eq_mul, hT_card]
  · have hωT : ω ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩
    rw [← Finset.add_sum_erase T (fun c ↦ if c = ω then 2 * m - 1 else m - 1) hωT,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      Finset.sum_congr rfl fun c hc ↦ ite_eq_right_iff.mpr
        (fun h ↦ ((Finset.mem_erase.mp hc).1 h).elim),
      Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hωT, hT_card]
    zify [show 1 ≤ 4 * m by omega, show 1 ≤ 4 * m - 1 by omega,
      show 1 ≤ m by omega, show 1 ≤ 2 * m by omega]
    ring

end BilinearPairCounting

/-! ### 2. Fiber parametrization and exact count `|D₈-fiber| = q^e` -/

section FiberParametrization

private lemma exists_sq_eq_sep_field (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) (a : F) :
    ∃ y : SeparableClosure F, y ^ 2 = algebraMap F (SeparableClosure F) a := by
  have : NeZero (2 : F) := ⟨h2⟩
  have : NeZero ((2 : ℕ) : SeparableClosure F) :=
    NeZero.nat_of_injective (algebraMap F (SeparableClosure F)).injective
  exact IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) a) 2

private lemma sq_eq_mul_sq_of_mul_eq {E : Type*} [Field E] {a b u₀ y : E} (hu0 : u₀ ≠ 0)
    (h : (a * u₀) * (b * u₀) = y * y) : a * b = (y * u₀⁻¹) * (y * u₀⁻¹) := by
  field_simp [hu0]; linear_combination h

private lemma mul_eq_sq_of_sq_eq {E : Type*} [Field E] {a b u₀ y : E}
    (h : a * b = y * y) : (a * u₀) * (b * u₀) = (y * u₀) * (y * u₀) := by
  linear_combination u₀ ^ 2 * h

private lemma dihedralFiber_K_of_eq_iff (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    {a₀ c₀ : Fˣ} (ha₀ : ¬ IsSquare a₀) (hc₀ : ¬ IsSquare c₀)
    (hac : squareClass a₀ ≠ squareClass c₀)
    {r_a r_c : SeparableClosure F}
    (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    (α₀ : (F⟮r_a⟯ : IntermediateField F (SeparableClosure F))ˣ)
    {W : Submodule (ZMod 2) (SquareClassGroup F)}
    (hW_span : Submodule.span (ZMod 2) ({squareClass a₀, squareClass c₀} : Set _) = W)
    {s_of : Fˣ → SeparableClosure F}
    (hs_of_sq : ∀ d : Fˣ, (s_of d) ^ 2 = ((algebraMap F _ (d : F) * α₀.1 : F⟮r_a⟯) :
      SeparableClosure F))
    (d₁ d₂ : Fˣ) :
    ((F⟮r_c⟯ ⊔ F⟮r_a⟯ : IntermediateField F (SeparableClosure F)) ⊔ F⟮s_of d₁⟯) =
      ((F⟮r_c⟯ ⊔ F⟮r_a⟯ : IntermediateField F (SeparableClosure F)) ⊔ F⟮s_of d₂⟯) ↔
      QuotientAddGroup.mk (s := W.toAddSubgroup) (squareClass d₁) =
        QuotientAddGroup.mk (s := W.toAddSubgroup) (squareClass d₂) := by
  have : NeZero (2 : F) := ⟨h2⟩
  let E : IntermediateField F (SeparableClosure F) := F⟮r_c⟯ ⊔ F⟮r_a⟯
  have : NeZero (2 : E) := NeZero.nat_of_injective (algebraMap F E).injective
  have hM_le_E : F⟮r_a⟯ ≤ E := le_sup_right
  have hE1 : E ⊔ F⟮s_of d₁⟯ =
      (IntermediateField.adjoin E ({s_of d₁} : Set (SeparableClosure F))).restrictScalars F :=
    (IntermediateField.restrictScalars_adjoin_eq_sup F E ({s_of d₁} : Set _)).symm
  have hE2 : E ⊔ F⟮s_of d₂⟯ =
      (IntermediateField.adjoin E ({s_of d₂} : Set (SeparableClosure F))).restrictScalars F :=
    (IntermediateField.restrictScalars_adjoin_eq_sup F E ({s_of d₂} : Set _)).symm
  let α₀_E : E := ⟨(α₀.1 : SeparableClosure F), hM_le_E α₀.1.2⟩
  have hα₀E_ne0 : α₀_E ≠ 0 := fun h0 ↦ α₀.ne_zero (Subtype.ext (Subtype.ext (by
    simpa [α₀_E] using congrArg (Subtype.val : E → SeparableClosure F) h0)))
  have hsq1 : (s_of d₁) ^ 2 =
      algebraMap E (SeparableClosure F) (algebraMap F E (d₁ : F) * α₀_E) :=
    (hs_of_sq d₁).trans rfl
  have hsq2 : (s_of d₂) ^ 2 =
      algebraMap E (SeparableClosure F) (algebraMap F E (d₂ : F) * α₀_E) :=
    (hs_of_sq d₂).trans rfl
  have hne1 : algebraMap F E (d₁ : F) * α₀_E ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr d₁.ne_zero) hα₀E_ne0
  have hne2 : algebraMap F E (d₂ : F) * α₀_E ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr d₂.ne_zero) hα₀E_ne0
  have hK_iff_sq : E ⊔ F⟮s_of d₁⟯ = E ⊔ F⟮s_of d₂⟯ ↔
      IsSquare (algebraMap F E ((d₁ * d₂ : Fˣ) : F)) := by
    rw [hE1, hE2, (IntermediateField.restrictScalars_injective F).eq_iff]
    constructor
    · intro hEq
      obtain ⟨y, hy⟩ := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hsq1 hsq2 hEq
      refine ⟨y * α₀_E⁻¹, ?_⟩
      rw [Units.val_mul, map_mul]
      exact sq_eq_mul_sq_of_mul_eq hα₀E_ne0 hy
    · rintro ⟨y, hy⟩
      apply TauCeti.IntermediateField.adjoin_simple_eq_of_isSquare_mul hsq1 hsq2 hne1 hne2
      refine ⟨y * α₀_E, ?_⟩
      rw [Units.val_mul, map_mul] at hy
      exact mul_eq_sq_of_sq_eq hy
  rw [hK_iff_sq]
  have hspan_iff := isSquare_algebraMap_sup_quadKummer_iff h2 ha₀ hc₀ hac hra hrc (d₁ * d₂)
  let eComm : E ≃ₐ[F] (F⟮r_a⟯ ⊔ F⟮r_c⟯ : IntermediateField F (SeparableClosure F)) :=
    IntermediateField.equivOfEq (sup_comm _ _)
  have hsq_comm : IsSquare (algebraMap F E ((d₁ * d₂ : Fˣ) : F)) ↔
      IsSquare (algebraMap F (F⟮r_a⟯ ⊔ F⟮r_c⟯ : IntermediateField F (SeparableClosure F))
        ((d₁ * d₂ : Fˣ) : F)) :=
    ⟨fun ⟨y, hy⟩ ↦ ⟨eComm y, by rw [← map_mul, ← hy, eComm.commutes]⟩,
     fun ⟨y, hy⟩ ↦ ⟨eComm.symm y, by rw [← map_mul, ← hy, eComm.symm.commutes]⟩⟩
  rw [hsq_comm, hspan_iff, hW_span, squareClass_mul,
    QuotientAddGroup.eq, Submodule.mem_toAddSubgroup]
  have hsub_add : -squareClass d₁ + squareClass d₂ = squareClass d₁ + squareClass d₂ := by
    rw [zmod_two_neg_eq_self]
  rw [hsub_add]

private lemma dihedralFiber_surjective (F : Type*) [Field F] (h2 : (2 : F) ≠ 0)
    {c : SquareClassGroup F} {a₀ c₀ : Fˣ} {W : Submodule (ZMod 2) (SquareClassGroup F)}
    (hx₀ : squareClass a₀ ≠ 0) (hx₀W : squareClass a₀ ∈ W)
    {r_a r_c : SeparableClosure F}
    (hra : r_a ^ 2 = algebraMap F (SeparableClosure F) a₀)
    (hrc : r_c ^ 2 = algebraMap F (SeparableClosure F) c₀)
    {L M E : IntermediateField F (SeparableClosure F)}
    (hL_eq : L = F⟮r_c⟯) (hM_eq : M = F⟮r_a⟯) (hE_eq : E = L ⊔ M)
    (hcq : L = quadKummer F h2 c)
    (hxq : M = quadKummer F h2 (squareClass a₀))
    (hE_fin : Module.finrank F E = 4) (hML_ne : M ≠ L)
    (α₀ : Mˣ) (hα₀_norm : Algebra.norm F α₀.1 = (a₀ : F) * c₀)
    {s_of : Fˣ → SeparableClosure F}
    (hs_of_sq : ∀ d : Fˣ, (s_of d) ^ 2 = ((algebraMap F M (d : F) * α₀.1 : M) :
      SeparableClosure F))
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (DihedralGroup 4))
    (hKp : dihedralPair h2 K = (c, W)) :
    ∃ d : Fˣ, E ⊔ F⟮s_of d⟯ = K := by
  have hM_fin : Module.finrank F M = 2 := by rw [hxq]; exact finrank_quadKummer_of_ne_zero h2 hx₀
  have _ : FiniteDimensional F M := Module.finite_of_finrank_pos (by rw [hM_fin]; decide)
  have _ : Algebra.IsQuadraticExtension F M := ⟨hM_fin⟩
  have _ : Normal F M := Algebra.IsQuadraticExtension.normal F M
  have _ : IsGalois F M := inferInstance
  obtain ⟨σ_M, hσ_M_ne1⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F M
  have hσ_M_gen : ∀ σ : Gal(M/F), σ ∈ Subgroup.zpowers σ_M := fun σ ↦ by
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F M hσ_M_ne1 σ with h1 | h2'
    · exact h1 ▸ Subgroup.one_mem _
    · exact h2' ▸ Subgroup.mem_zpowers σ_M
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  have _ : IsGalois F K := hK.1
  obtain ⟨e⟩ := hK.2
  have _ : FiniteDimensional F (dihedralCenterSubfield K) :=
    Module.finite_of_finrank_pos (by rw [(dihedralCenterSubfield_props h2 hK).2.2.2.2.1]; decide)
  have hE_K_eq : dihedralCenterSubfield K = E := by
    have hLE : L ≤ dihedralCenterSubfield K := by
      have h1 := (dihedralPair_spec h2 hK).2.1
      rw [hKp] at h1; dsimp only at h1; rw [hcq, h1]
      exact (dihedralCenterSubfield_props h2 hK).2.1
    have hME : M ≤ dihedralCenterSubfield K := by
      have h2' := (dihedralPair_spec h2 hK).2.2
      rw [hKp] at h2'; dsimp only at h2'; rw [hxq]
      exact mem_submoduleOfField_iff.mp (h2' ▸ hx₀W)
    exact (IntermediateField.eq_of_le_of_finrank_eq (hE_eq ▸ sup_le hLE hME)
      (by rw [hE_fin, (dihedralCenterSubfield_props h2 hK).2.2.2.2.1])).symm
  have hL_K_eq : dihedralCyclicFixedField K = L := by
    have h1 := (dihedralPair_spec h2 hK).2.1
    rw [hKp] at h1; dsimp only at h1; rw [hcq, h1]
  have hEK : E ≤ K := hE_K_eq ▸ (dihedralCenterSubfield_props h2 hK).1
  have hMK : M ≤ K := (hE_eq ▸ le_sup_right : M ≤ E).trans hEK
  have hK_fin : Module.finrank F K = 8 := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  have hME_center :
      M ≤ IntermediateField.lift (IntermediateField.fixedField (Subgroup.center Gal(K/F))) := by
    rw [← dihedralCenterSubfield_eq hK, hE_K_eq, hE_eq]; exact le_sup_right
  have hL_cyc :
      IntermediateField.lift
        (IntermediateField.fixedField (dihedralCyclicSubgroup Gal(K/F) ⟨e⟩)) = F⟮r_c⟯ := by
    rw [← dihedralCyclicFixedField_eq hK, hL_K_eq, hL_eq]
  obtain ⟨u, α, t, hu_notE, hu_sq, hnorm⟩ := dihedral_tower_norm_eq h2 K e hMK
    hME_center hM_fin (fun hEq ↦ hML_ne (hEq.trans (hL_cyc.trans hL_eq.symm))) hra hrc hM_eq hL_cyc
  have hu_notE' : (u : SeparableClosure F) ∉ E := by
    rwa [← dihedralCenterSubfield_eq hK, hE_K_eq] at hu_notE
  have hK_eq_Eu : E ⊔ F⟮(u : SeparableClosure F)⟯ = K := IntermediateField.eq_of_le_of_finrank_eq
    (sup_le hEK (IntermediateField.adjoin_simple_le_iff.mpr u.2))
    (by rw [IntermediateField.finrank_sup_adjoin_simple_eq_mul_two E
          (by rw [hu_sq]; exact (hE_eq ▸ le_sup_right : M ≤ E) α.1.2) hu_notE', hE_fin, hK_fin])
  let x90 : Mˣ := α * (Units.map (algebraMap F M).toMonoidHom t)⁻¹ * α₀⁻¹
  have hx90_norm : Algebra.norm F x90.1 = 1 := by
    have hval : x90.1 = α.1 * (algebraMap F M (t : F))⁻¹ * (α₀.1)⁻¹ := by simp [x90]
    rw [hval, map_mul, map_mul, Algebra.norm_inv, Algebra.norm_inv, Algebra.norm_algebraMap,
      hM_fin, show Algebra.norm F α₀.1 = _ from hα₀_norm, hnorm]
    have hne1 : (t : F) ^ 2 ≠ 0 := pow_ne_zero 2 t.ne_zero
    have hne2 : (a₀ : F) * c₀ ≠ 0 := mul_ne_zero a₀.ne_zero c₀.ne_zero
    field_simp [hne1, hne2]
  obtain ⟨β, hβ⟩ := (TauCeti.exists_smul_div_eq_iff_norm_eq_one hσ_M_gen).mpr hx90_norm
  let nβ : Fˣ := Units.mk0 (Algebra.norm F β.1) (Algebra.norm_ne_zero_iff.mpr β.ne_zero)
  let d : Fˣ := t * nβ
  have hα_rel : Units.map (algebraMap F M).toMonoidHom d * α₀ = α * β ^ 2 := by
    have hβ_eq : σ_M β.1 * (β.1)⁻¹ = x90.1 := by
      have := congrArg Units.val hβ
      simpa [div_eq_mul_inv, AlgEquiv.smul_units_def] using this
    have hnorm_β : β.1 * σ_M β.1 = algebraMap F M (nβ : F) :=
      (Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F M hσ_M_ne1 β.1).symm
    apply Units.ext
    change algebraMap F M (d : F) * α₀.1 = α.1 * β.1 ^ 2
    have h1 : σ_M β.1 * (β.1)⁻¹ * β.1 ^ 2 * α₀.1 * algebraMap F M (t : F) =
        x90.1 * β.1 ^ 2 * α₀.1 * algebraMap F M (t : F) := by rw [hβ_eq]
    have hβ0 : β.1 ≠ 0 := β.ne_zero
    have ht0 : algebraMap F M (t : F) ≠ 0 := (map_ne_zero _).mpr t.ne_zero
    have hα₀0 : α₀.1 ≠ 0 := α₀.ne_zero
    have hlhs : σ_M β.1 * (β.1)⁻¹ * β.1 ^ 2 * α₀.1 * algebraMap F M (t : F) =
        algebraMap F M (d : F) * α₀.1 := by
      calc σ_M β.1 * (β.1)⁻¹ * β.1 ^ 2 * α₀.1 * algebraMap F M (t : F)
          = (β.1 * σ_M β.1) * α₀.1 * algebraMap F M (t : F) := by field_simp [hβ0]
        _ = algebraMap F M (nβ : F) * α₀.1 * algebraMap F M (t : F) := by rw [hnorm_β]
        _ = algebraMap F M (d : F) * α₀.1 := by
              simp only [d, Units.val_mul, map_mul]; ring
    have hrhs : x90.1 * β.1 ^ 2 * α₀.1 * algebraMap F M (t : F) = α.1 * β.1 ^ 2 := by
      have hval : x90.1 = α.1 * (algebraMap F M (t : F))⁻¹ * (α₀.1)⁻¹ := by simp [x90]
      rw [hval]
      field_simp [ht0, hα₀0]
    rw [← hlhs, h1, hrhs]
  refine ⟨d, ?_⟩
  rw [← hK_eq_Eu]
  have hE1 : E ⊔ F⟮s_of d⟯ =
      (IntermediateField.adjoin E ({s_of d} : Set (SeparableClosure F))).restrictScalars F :=
    (IntermediateField.restrictScalars_adjoin_eq_sup F E ({s_of d} : Set _)).symm
  have hE2 : E ⊔ F⟮(u : SeparableClosure F)⟯ =
      (IntermediateField.adjoin E ({(u : SeparableClosure F)} : Set _)).restrictScalars F :=
    (IntermediateField.restrictScalars_adjoin_eq_sup F E
      ({(u : SeparableClosure F)} : Set _)).symm
  rw [hE1, hE2]; congr 1
  let inclME : M →ₐ[F] E := IntermediateField.inclusion (hE_eq ▸ le_sup_right : M ≤ E)
  have hsd_E : (s_of d) ^ 2 = algebraMap E (SeparableClosure F)
      (inclME (algebraMap F M (d : F) * α₀.1)) := (hs_of_sq d).trans rfl
  have hu_E : (u : SeparableClosure F) ^ 2 = algebraMap E (SeparableClosure F) (inclME α.1) :=
    hu_sq
  have ha_ne0 : inclME (algebraMap F M (d : F) * α₀.1) ≠ 0 :=
    (map_ne_zero inclME).mpr (mul_ne_zero ((map_ne_zero _).mpr d.ne_zero) α₀.ne_zero)
  have hc_ne0 : inclME α.1 ≠ 0 := (map_ne_zero inclME).mpr α.ne_zero
  apply TauCeti.IntermediateField.adjoin_simple_eq_of_isSquare_mul hsd_E hu_E ha_ne0 hc_ne0
  refine ⟨inclME (α.1 * β.1), ?_⟩
  have hα_val : algebraMap F M (d : F) * α₀.1 = α.1 * β.1 ^ 2 := by
    have := congrArg Units.val hα_rel
    simpa using this
  rw [← map_mul, ← map_mul, hα_val]
  congr 1; ring

private lemma ncard_fiber_dihedralPair_eq
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    [CharZero F] [Invertible (2 : F)]
    {p : SquareClassGroup F × Submodule (ZMod 2) (SquareClassGroup F)}
    (hp : p ∈ admissiblePairs (hilbertSymbolForm F) (squareClass (-1 : Fˣ))) :
    {K ∈ galoisExtensionSet F (DihedralGroup 4) |
      dihedralPair (two_ne_zero : (2 : F) ≠ 0) K = p}.ncard =
      Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have : NeZero (2 : F) := ⟨h2⟩
  have hsq_card : Nat.card (SquareClassGroup F) =
      4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := natCard_squareClassGroup_dyadic
  have _ : Finite (SquareClassGroup F) := Nat.finite_of_card_ne_zero (by
    rw [hsq_card]; exact mul_ne_zero (by decide) (pow_ne_zero _ Nat.card_pos.ne'))
  rcases p with ⟨c, W⟩
  obtain ⟨hc0, hW_dim, hcW, hW_orth⟩ := mem_admissiblePairs_iff.mp hp
  have hW_card : Nat.card W = 4 := natCard_submodule_eq_four_of_finrank_eq_two hW_dim
  obtain ⟨x₀, hx₀W, hx₀, hx₀c⟩ : ∃ x₀ : SquareClassGroup F, x₀ ∈ W ∧ x₀ ≠ 0 ∧ x₀ ≠ c := by
    by_contra! hall
    have hsub : (W : Set (SquareClassGroup F)) ⊆ {0, c} := fun x hx ↦
      if hx0 : x = 0 then Or.inl hx0 else Or.inr (hall x hx hx0)
    have hle : Nat.card W ≤ 2 := by
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_pair hc0.symm).le
    omega
  have hW_span : Submodule.span (ZMod 2) ({x₀, c} : Set (SquareClassGroup F)) = W :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption))
      (by rw [finrank_span_pair_zmod_two hx₀ hc0 hx₀c.symm, hW_dim])
  let c₀ : Fˣ := Additive.toMul (Quotient.out c)
  let a₀ : Fˣ := Additive.toMul (Quotient.out x₀)
  have hc₀_eq : squareClass c₀ = c := squareClass_toMul_out c
  have ha₀_eq : squareClass a₀ = x₀ := squareClass_toMul_out x₀
  have hc₀_nsq : ¬ IsSquare c₀ := fun hsq ↦ hc0 (hc₀_eq ▸ (squareClass_eq_zero_iff c₀).mpr hsq)
  have ha₀_nsq : ¬ IsSquare a₀ := fun hsq ↦ hx₀ (ha₀_eq ▸ (squareClass_eq_zero_iff a₀).mpr hsq)
  have hac_ne : squareClass a₀ ≠ squareClass c₀ := by rw [ha₀_eq, hc₀_eq]; exact hx₀c
  obtain ⟨r_c, hrc⟩ := exists_sq_eq_sep_field F h2 (c₀ : F)
  obtain ⟨r_a, hra⟩ := exists_sq_eq_sep_field F h2 (a₀ : F)
  let L : IntermediateField F (SeparableClosure F) := F⟮r_c⟯
  let M : IntermediateField F (SeparableClosure F) := F⟮r_a⟯
  let E : IntermediateField F (SeparableClosure F) := L ⊔ M
  have hL_q : L = quadKummer F h2 c := (hc₀_eq ▸ quadKummer_squareClass_eq_adjoin h2 hrc).symm
  have hM_q : M = quadKummer F h2 x₀ := (ha₀_eq ▸ quadKummer_squareClass_eq_adjoin h2 hra).symm
  have hL_fin : Module.finrank F L = 2 := hL_q ▸ finrank_quadKummer_of_ne_zero h2 hc0
  have hM_fin : Module.finrank F M = 2 := hM_q ▸ finrank_quadKummer_of_ne_zero h2 hx₀
  have hML_ne : M ≠ L := fun hEq ↦
    hx₀c (quadKummer_injective h2 (hM_q.symm.trans (hEq.trans hL_q)))
  have hrcM : r_c ∉ M := fun hm ↦ hML_ne (IntermediateField.eq_of_le_of_finrank_eq
    (IntermediateField.adjoin_simple_le_iff.mpr hm) (by rw [hL_fin, hM_fin])).symm
  have hE_fin : Module.finrank F E = 4 := by
    rw [show E = M ⊔ F⟮r_c⟯ from sup_comm L M,
      IntermediateField.finrank_sup_adjoin_simple_eq_mul_two
        M (by rw [hrc]; exact M.algebraMap_mem (c₀ : F)) hrcM, hM_fin]
  have hW_sub : submoduleOfField F h2 E = W := by
    rw [show E = F⟮r_a⟯ ⊔ F⟮r_c⟯ from sup_comm L M,
      submoduleOfField_sup_quadKummer h2 ha₀_nsq hc₀_nsq hac_ne hra hrc, ha₀_eq, hc₀_eq, hW_span]
  have _ : FiniteDimensional F M := Module.finite_of_finrank_pos (by rw [hM_fin]; decide)
  have _ : Algebra.IsQuadraticExtension F M := ⟨hM_fin⟩
  let r_aM : M := ⟨r_a, IntermediateField.mem_adjoin_simple_self F r_a⟩
  have hraM_sq : r_aM ^ 2 = algebraMap F M (a₀ : F) := Subtype.ext (by simpa [r_aM] using hra)
  have hraM_notF : r_aM ∉ Set.range (algebraMap F M) := fun ⟨b, hb⟩ ↦ ha₀_nsq <| by
    have hb0 : b ≠ 0 := fun h0 ↦ a₀.ne_zero <| FaithfulSMul.algebraMap_injective F M
      (by simpa [h0, ← hb] using hraM_sq.symm)
    exact ⟨Units.mk0 b hb0, Units.ext <| FaithfulSMul.algebraMap_injective F M
      (by simpa [sq, ← hb] using hraM_sq.symm)⟩
  have hsym1 : hilbertSymbol a₀ (a₀ * c₀) = 1 := by
    have hx_orth := hW_orth x₀ hx₀W
    rw [hilbertSymbolForm_eq_zero_iff, ← ha₀_eq, ← hc₀_eq, ← squareClass_mul,
      hilbertSymbolOnSquareClasses_squareClass, show c₀ * (-1 : Fˣ) = -c₀ by simp] at hx_orth
    rwa [hilbertSymbol_self_mul]
  obtain ⟨p₀, q₀, hpq₀⟩ := (hilbertSymbol_eq_one_iff _ _).mp hsym1
  let α₀_val : M := algebraMap F M p₀ + algebraMap F M q₀ * r_aM
  have hα₀_norm : Algebra.norm F α₀_val = (a₀ : F) * c₀ := by
    rw [Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq
      hraM_notF hraM_sq]
    have hmul : (a₀ : F) * c₀ = p₀ ^ 2 - a₀ * q₀ ^ 2 := by simpa [Units.val_mul] using hpq₀
    linear_combination -hmul
  let α₀ : Mˣ := Units.mk0 α₀_val fun h0 ↦ mul_ne_zero a₀.ne_zero c₀.ne_zero
    (by simpa [h0] using hα₀_norm.symm)
  let α_of : Fˣ → Mˣ := fun d ↦ Units.map (algebraMap F M).toMonoidHom d * α₀
  have hα_of_norm (d : Fˣ) : Algebra.norm F (α_of d).1 = (d : F) ^ 2 * a₀ * c₀ := by
    calc Algebra.norm F (α_of d).1
        = Algebra.norm F (algebraMap F M (d : F) * α₀.1) := by simp [α_of]
      _ = (d : F) ^ 2 * Algebra.norm F α₀.1 := by
          rw [map_mul, Algebra.norm_algebraMap, hM_fin]
      _ = (d : F) ^ 2 * a₀ * c₀ := by rw [show Algebra.norm F α₀.1 = _ from hα₀_norm]; ring
  let s_of : Fˣ → SeparableClosure F := fun d ↦
    (IsSepClosed.exists_pow_nat_eq ((α_of d).1 : SeparableClosure F) 2).choose
  have hs_of_sq (d : Fˣ) : (s_of d) ^ 2 = ((α_of d).1 : SeparableClosure F) :=
    (IsSepClosed.exists_pow_nat_eq ((α_of d).1 : SeparableClosure F) 2).choose_spec
  let K_of : Fˣ → IntermediateField F (SeparableClosure F) := fun d ↦ E ⊔ F⟮s_of d⟯
  have hK_of_mem (d : Fˣ) :
      K_of d ∈ galoisExtensionSet F (DihedralGroup 4) ∧ dihedralPair h2 (K_of d) = (c, W) := by
    obtain ⟨_, hK_mem, hE_eq, hL_eq⟩ :=
      dihedralField_of_generators F h2 ha₀_nsq hc₀_nsq hac_ne hra hrc (α_of d) (hα_of_norm d)
        (hs_of_sq d)
    refine ⟨hK_mem, Prod.ext ?_ ?_⟩
    · have hspec := (dihedralPair_spec h2 hK_mem).2.1
      rw [hL_eq] at hspec
      change quadKummer F h2 (dihedralPair h2 (K_of d)).1 = L at hspec
      rw [hL_q] at hspec; exact quadKummer_injective h2 hspec
    · rw [(dihedralPair_spec h2 hK_mem).2.2, hE_eq, hW_sub]
  have hK_of_eq_iff (d₁ d₂ : Fˣ) :
      K_of d₁ = K_of d₂ ↔
        QuotientAddGroup.mk (s := W.toAddSubgroup) (squareClass d₁) =
          QuotientAddGroup.mk (s := W.toAddSubgroup) (squareClass d₂) :=
    dihedralFiber_K_of_eq_iff F h2 ha₀_nsq hc₀_nsq hac_ne hra hrc α₀
      (by rwa [ha₀_eq, hc₀_eq]) (fun d ↦ by simpa [α_of] using hs_of_sq d) d₁ d₂
  let Fiber : Set (IntermediateField F (SeparableClosure F)) :=
    {K ∈ galoisExtensionSet F (DihedralGroup 4) | dihedralPair h2 K = (c, W)}
  have hsurj : ∀ K ∈ Fiber, ∃ d : Fˣ, K_of d = K := fun K ⟨hK, hKp⟩ ↦
    dihedralFiber_surjective F h2 (ha₀_eq.symm ▸ hx₀) (ha₀_eq.symm ▸ hx₀W) hra hrc
      rfl rfl rfl hL_q (by simpa [ha₀_eq] using hM_q) hE_fin hML_ne α₀ hα₀_norm
      (fun d ↦ by simpa [α_of] using hs_of_sq d) hK hKp
  have hQ_card : Nat.card (SquareClassGroup F ⧸ W.toAddSubgroup) =
      Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := by
    have hlag := W.toAddSubgroup.card_mul_index
    rw [AddSubgroup.index_eq_card] at hlag
    change Nat.card W * Nat.card (SquareClassGroup F ⧸ W.toAddSubgroup) =
      Nat.card (SquareClassGroup F) at hlag
    rw [hW_card, hsq_card] at hlag; omega
  rw [← hQ_card, ← Nat.card_coe_set_eq]
  have hbij_fun : ∃ f : (SquareClassGroup F ⧸ W.toAddSubgroup) → Fiber, Function.Bijective f := by
    let g : (SquareClassGroup F ⧸ W.toAddSubgroup) → Fiber := fun q ↦
      let d := Additive.toMul (Quotient.out q.out)
      ⟨K_of d, hK_of_mem d⟩
    refine ⟨g, fun q₁ q₂ hq ↦ ?_, fun ⟨K, hK⟩ ↦ ?_⟩
    · have h1 := Subtype.ext_iff.mp hq
      dsimp [g] at h1
      rw [hK_of_eq_iff] at h1
      have hrep (q : SquareClassGroup F ⧸ W.toAddSubgroup) :
          QuotientAddGroup.mk (s := W.toAddSubgroup)
            (squareClass (Additive.toMul (Quotient.out q.out))) = q := by
        rw [squareClass_toMul_out]; exact QuotientAddGroup.out_eq' q
      rw [hrep q₁, hrep q₂] at h1; exact h1
    · obtain ⟨d, rfl⟩ := hsurj K hK
      refine ⟨QuotientAddGroup.mk (squareClass d), Subtype.ext ?_⟩
      dsimp [g]
      rw [hK_of_eq_iff, squareClass_toMul_out]
      exact QuotientAddGroup.out_eq' (QuotientAddGroup.mk (squareClass d))
  obtain ⟨f, hf⟩ := hbij_fun
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end FiberParametrization

/-! ### 3. Main dihedral counting theorems -/

section MainTheorems

private lemma ncard_galoisExtensionSet_dihedralFour
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    [CharZero F] [Invertible (2 : F)] :
    galoisExtensionCount F (DihedralGroup 4) =
      (admissiblePairs (hilbertSymbolForm F) (squareClass (-1 : Fˣ))).ncard *
        Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hsq_card : Nat.card (SquareClassGroup F) =
      4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := natCard_squareClassGroup_dyadic
  have _ : Finite (SquareClassGroup F) := Nat.finite_of_card_ne_zero (by
    rw [hsq_card]; exact mul_ne_zero (by decide) (pow_ne_zero _ Nat.card_pos.ne'))
  have hG_fin : (galoisExtensionSet F (DihedralGroup 4)).Finite :=
    finite_galoisExtensionSet_of_padic F 2 (DihedralGroup 4)
  let P := admissiblePairs (hilbertSymbolForm F) (squareClass (-1 : Fˣ))
  have hP_fin : P.Finite := Set.toFinite P
  have hmaps : ∀ K ∈ hG_fin.toFinset, dihedralPair h2 K ∈ hP_fin.toFinset := fun K hK ↦
    hP_fin.mem_toFinset.mpr (dihedralPair_mem_admissiblePairs F (hG_fin.mem_toFinset.mp hK))
  have hfib : ∀ p ∈ hP_fin.toFinset,
      (hG_fin.toFinset.filter fun K ↦ dihedralPair h2 K = p).card =
        Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := fun p hp ↦ by
    have hset : ((hG_fin.toFinset.filter fun K ↦ dihedralPair h2 K = p) : Set _) =
        {K ∈ galoisExtensionSet F (DihedralGroup 4) | dihedralPair h2 K = p} := by
      ext K; simp [hG_fin.mem_toFinset]
    rw [← Set.ncard_coe_finset, hset]
    exact ncard_fiber_dihedralPair_eq F (hP_fin.mem_toFinset.mp hp)
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_coe_finset hG_fin.toFinset, hG_fin.coe_toFinset,
    ← Set.ncard_coe_finset hP_fin.toFinset, hP_fin.coe_toFinset] at hsum
  exact hsum

private lemma two_le_residue_pow_ramification
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2] :
    2 ≤ Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := by
  have hq : 2 ≤ Nat.card 𝓀[F] := by
    have _ : Finite 𝓀[F] := inferInstance
    exact Nat.succ_le_of_lt Finite.one_lt_card
  have he : 1 ≤ absoluteRamificationIndex F 2 :=
    Nat.succ_le_of_lt (absoluteRamificationIndex_pos F 2)
  calc 2 ≤ Nat.card 𝓀[F] ^ 1 := by simpa using hq
    _ ≤ Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 :=
        Nat.pow_le_pow_right (by omega) he

/-- When a finite extension `F / ℚ_[2]` contains a primitive `4`-th root of unity,
`ν(F, D₈) = q ^ e * (q ^ e - 1) * (4 * q ^ e - 1)`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`. -/
theorem galoisExtensionCount_dihedralFour_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    (hμ : ∃ ζ : F, IsPrimitiveRoot ζ 4) :
    galoisExtensionCount F (DihedralGroup 4) =
      Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 *
        (Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 - 1) *
        (4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 - 1) := by
  have _ : CharZero F := FinitePadicExtension.charZero F 2
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have _ : Invertible (2 : F) := invertibleOfNonzero h2
  have hsq_card : Nat.card (SquareClassGroup F) =
      4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := natCard_squareClassGroup_dyadic
  have _ : Finite (SquareClassGroup F) := Nat.finite_of_card_ne_zero (by
    rw [hsq_card]; exact mul_ne_zero (by decide) (pow_ne_zero _ Nat.card_pos.ne'))
  have hadm := (ncard_admissiblePairs_eq (hilbertSymbolForm F) isSymm_hilbertSymbolForm
    nondegenerate_hilbertSymbolForm (squareClass (-1 : Fˣ))
    hilbertSymbolForm_self_eq (two_le_residue_pow_ramification F) hsq_card).1
    ((exists_isPrimitiveRoot_four_iff_squareClass_neg_one_eq_zero h2).mp hμ)
  rw [ncard_galoisExtensionSet_dihedralFour, hadm]; ring

/-- When a finite extension `F / ℚ_[2]` contains no primitive `4`-th root of unity,
`ν(F, D₈) = q ^ e * (2 * q ^ e - 1) ^ 2`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`. -/
theorem galoisExtensionCount_dihedralFour_of_not_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    (hμ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 4) :
    galoisExtensionCount F (DihedralGroup 4) =
      Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 *
        (2 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 - 1) ^ 2 := by
  have _ : CharZero F := FinitePadicExtension.charZero F 2
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have _ : Invertible (2 : F) := invertibleOfNonzero h2
  have hsq_card : Nat.card (SquareClassGroup F) =
      4 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := natCard_squareClassGroup_dyadic
  have _ : Finite (SquareClassGroup F) := Nat.finite_of_card_ne_zero (by
    rw [hsq_card]; exact mul_ne_zero (by decide) (pow_ne_zero _ Nat.card_pos.ne'))
  have hadm := (ncard_admissiblePairs_eq (hilbertSymbolForm F) isSymm_hilbertSymbolForm
    nondegenerate_hilbertSymbolForm (squareClass (-1 : Fˣ))
    hilbertSymbolForm_self_eq (two_le_residue_pow_ramification F) hsq_card).2
    (fun h0 ↦ hμ ((exists_isPrimitiveRoot_four_iff_squareClass_neg_one_eq_zero h2).mpr h0))
  rw [ncard_galoisExtensionSet_dihedralFour, hadm]; ring

end MainTheorems

end Papers.arxiv_2207_06575

end
