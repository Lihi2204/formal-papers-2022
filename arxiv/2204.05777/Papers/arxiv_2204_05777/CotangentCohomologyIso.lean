module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bitsch and Alexandru Constantinescu,
   "The first Cotangent Cohomology Module for Matroids", arXiv:2204.05777 (v1),
   https://arxiv.org/abs/2204.05777. Original paper copyright (c) 2022 William Bitsch and
   Alexandru Constantinescu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_05777.CotangentCohomology
public import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Combinatorial and Topological Characterization of Multigraded `T^1_{a - b}(Δ)`

Proves the Altmann–Christophersen isomorphism (`[AC00, Lemma 2, Proposition 11, Theorem 9]`)
identifying `T^1_{a - b}(Δ)` with `H⁰(⟨N_B(link_Δ A)⟩, ⟨Ñ_B(link_Δ A)⟩; K)` for `#B > 1` and
`H̃⁰(⟨N_B(link_Δ A)⟩; K)` for `#B = 1` (`gradedFirstCotangentEquivCohomology`), together with:

- `gradedFirstCotangentLinkEquiv`: `[AC00, Proposition 11]` / Eq. (2.1),
  `T^1_{a - b}(Δ) ≃ₗ[K] T^1_{-b}(link_Δ A)`.
- `firstCotangentNegEquivCohomology`: `[AC00, Theorem 9]` for purely negative degrees `T^1_{-b}(Δ)`.
- `subsingleton_gradedFirstCotangent_of_not_support_cond`: `[AC00, Lemma 2]` support conditions.
- `finrank_gradedFirstCotangent_eq_card_components`: Section 3 Eq. (3.1) expressing
  `dim_K T^1_{a - b}(Δ)` via connected components of `subsetGraph (nDel B (complexLink Δ A))`.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2204_05777

section HelperLemmas

variable {ι : Type*}

/-- A `{0, 1}`-valued finitely supported vector equals the indicator vector of its support. -/
lemma eq_indicatorFinsupp_support_of_le_one {b : ι →₀ ℕ} (hb : ∀ i, b i ≤ 1) :
    b = indicatorFinsupp b.support := by
  classical
  ext i
  rw [indicatorFinsupp_apply]
  by_cases hi : i ∈ b.support
  · rw [ite_eq_left hi]
    have h1 : 1 ≤ b i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have h2 : b i ≤ 1 := hb i
    omega
  · rw [ite_eq_right hi]
    exact Finsupp.notMem_support_iff.mp hi

/-- Over a field `K`, a monic monomial `X^m` lies in `I_Δ` iff `supp(m) ∉ Δ`. -/
lemma monomial_one_mem_stanleyReisnerIdeal_iff (K : Type*) [Field K]
    {Δ : LowerSet (Finset ι)} {m : ι →₀ ℕ} :
    monomial m (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet ↔ m.support ∉ Δ := by
  classical
  rw [mem_stanleyReisnerIdeal_iff]
  refine ⟨fun h hm ↦ ?_, fun h d hd ↦ ?_⟩
  · have hm_supp : m ∈ (monomial m (1 : K)).support := by
      rw [mem_support_iff, coeff_monomial, ite_eq_left rfl]
      exact one_ne_zero
    exact h m hm_supp (LowerSet.mem_toSetLowerSet_coe.mpr hm)
  · rw [mem_support_iff, coeff_monomial] at hd
    split_ifs at hd with hdm
    · subst hdm
      rw [LowerSet.mem_toSetLowerSet_coe]
      exact h
    · exact absurd rfl hd

/-- Coefficient of `stanleyReisnerMk K Δ.toSetLowerSet f` at `n` when `n.support ∈ Δ`. -/
lemma coeff_stanleyReisnerLinearEquiv_mk_of_mem (K : Type*) [Field K]
    {Δ : LowerSet (Finset ι)} (f : MvPolynomial ι K) {n : ι →₀ ℕ} (hn : n.support ∈ Δ) :
    ((stanleyReisnerLinearEquiv K Δ.toSetLowerSet
      (stanleyReisnerMk K Δ.toSetLowerSet f) : MvPolynomial ι K)).coeff n = f.coeff n := by
  rw [coe_stanleyReisnerLinearEquiv_mk,
    coeff_faceTruncate_of_mem K f (LowerSet.mem_toSetLowerSet_coe.mpr hn)]

/-- If `F ∈ N_B(link_Δ A)` and `Disjoint A B`, then `F ∪ B ∪ A ∉ Δ` and `X^{F ∪ B ∪ A} ∈ I_Δ`. -/
lemma indicatorFinsupp_union_of_nDel_mem_ideal (K : Type*) [Field K] [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} {A B F : Finset ι}
    (hdisj : Disjoint A B) (hF : F ∈ nDel B (complexLink Δ A)) :
    monomial (indicatorFinsupp (F ∪ B ∪ A)) (1 : K) ∈
      stanleyReisnerIdeal K Δ.toSetLowerSet := by
  rw [monomial_one_mem_stanleyReisnerIdeal_iff, support_indicatorFinsupp]
  intro hmem
  rcases hF with ⟨hFlink, _, hFBnot⟩
  rw [mem_complexLink_iff] at hFlink
  apply hFBnot
  rw [mem_complexLink_iff]
  exact ⟨Finset.disjoint_union_left.mpr ⟨hFlink.1, hdisj.symm⟩, hmem⟩

/-- If `F ∈ N_B(link_Δ A)`, `B' ⊂ B`, and `F ∪ B' ∉ link_Δ A`, then `X^{F ∪ B' ∪ A} ∈ I_Δ`. -/
lemma indicatorFinsupp_ssubset_mem_ideal (K : Type*) [Field K] [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} {A B B' F : Finset ι}
    (hdisj : Disjoint A B) (hF : F ∈ nDel B (complexLink Δ A))
    (hB'sub : B' ⊂ B) (hFB' : F ∪ B' ∉ complexLink Δ A) :
    monomial (indicatorFinsupp (F ∪ B' ∪ A)) (1 : K) ∈
      stanleyReisnerIdeal K Δ.toSetLowerSet := by
  rw [monomial_one_mem_stanleyReisnerIdeal_iff, support_indicatorFinsupp]
  intro hmem
  rcases hF with ⟨hFlink, _, _⟩
  rw [mem_complexLink_iff] at hFlink
  apply hFB'
  rw [mem_complexLink_iff]
  exact ⟨Finset.disjoint_union_left.mpr ⟨hFlink.1, (hdisj.mono_right hB'sub.subset).symm⟩, hmem⟩

/-- Exponent identity `1_{F ∪ B ∪ A} + a = 1_{F ∪ A} + a + 1_B` when `F ∈ N_B(link_Δ A)`. -/
lemma indicatorFinsupp_union_add_eq [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} {a : ι →₀ ℕ} {B F : Finset ι}
    (hdisj : Disjoint a.support B) (hF : F ∈ nDel B (complexLink Δ a.support)) :
    indicatorFinsupp (F ∪ B ∪ a.support) =
      indicatorFinsupp (F ∪ a.support) + indicatorFinsupp B := by
  rcases hF with ⟨hFlink, hFBdisj, _⟩
  have hFAdisj : Disjoint F a.support := (mem_complexLink_iff.mp hFlink).1
  have hrearr : F ∪ B ∪ a.support = (F ∪ a.support) ∪ B := by
    ext x; simp only [Finset.mem_union]; tauto
  have hdisj' : Disjoint (F ∪ a.support) B :=
    Finset.disjoint_union_left.mpr ⟨hFBdisj, hdisj⟩
  rw [hrearr, indicatorFinsupp_union_of_disjoint hdisj']

end HelperLemmas

section IdealHomEquiv

universe u

variable {ι : Type u} (K : Type u) [Field K] (Δ : LowerSet (Finset ι))

/-- Evaluates a `(a - b)`-homogeneous homomorphism `φ : I_Δ →_S K[Δ]` on `F ∈ N_B(link_Δ A)`
by taking the coefficient of `X^{F ∪ A} + a` in `φ(X^{F ∪ B ∪ A})`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def idealHomToLocallyConstant [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support) :
    gradedIdealHomSubmodule K Δ (degVec a b) →ₗ[K]
      subsetLocallyConstantSubmodule K (nDel b.support (complexLink Δ a.support)) where
  toFun φ :=
    ⟨fun F ↦
      let hmF := indicatorFinsupp_union_of_nDel_mem_ideal K hdisj F.2
      ((stanleyReisnerLinearEquiv K Δ.toSetLowerSet
        (φ.1 ⟨monomial (indicatorFinsupp (F.1 ∪ b.support ∪ a.support)) 1, hmF⟩) :
        MvPolynomial ι K)).coeff (indicatorFinsupp (F.1 ∪ a.support) + a),
      by
        rw [mem_subsetLocallyConstantSubmodule_iff]
        intro F₁ F₂ hsub
        let A := a.support
        let B := b.support
        let hm₁ := indicatorFinsupp_union_of_nDel_mem_ideal K hdisj F₁.2
        let hm₂ := indicatorFinsupp_union_of_nDel_mem_ideal K hdisj F₂.2
        let d := indicatorFinsupp (F₂.1 \ F₁.1)
        have hF₁_disj_AB : Disjoint F₁.1 (B ∪ A) :=
          Finset.disjoint_union_right.mpr
            ⟨F₁.2.2.1, (mem_complexLink_iff.mp F₁.2.1).1⟩
        have hF₂_disj_AB : Disjoint F₂.1 (B ∪ A) :=
          Finset.disjoint_union_right.mpr
            ⟨F₂.2.2.1, (mem_complexLink_iff.mp F₂.2.1).1⟩
        have hm_eq : indicatorFinsupp (F₂.1 ∪ B ∪ A) =
            d + indicatorFinsupp (F₁.1 ∪ B ∪ A) := by
          have hunion : F₂.1 ∪ B ∪ A = (F₂.1 \ F₁.1) ∪ (F₁.1 ∪ B ∪ A) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ((hx | hx) | hx)
              · by_cases hx1 : x ∈ F₁.1 <;> tauto
              · tauto
              · tauto
            · rintro (⟨hx, _⟩ | (hx | hx) | hx)
              · exact Or.inl (Or.inl hx)
              · exact Or.inl (Or.inl (hsub hx))
              · exact Or.inl (Or.inr hx)
              · exact Or.inr hx
          have hd_disj : Disjoint (F₂.1 \ F₁.1) (F₁.1 ∪ B ∪ A) := by
            rw [Finset.disjoint_left]
            intro x hx
            rw [Finset.mem_sdiff] at hx
            simp only [Finset.mem_union]
            rintro ((hx1 | hxB) | hxA)
            · exact hx.2 hx1
            · exact Finset.disjoint_left.mp hF₂_disj_AB hx.1
                (Finset.mem_union_left _ hxB)
            · exact Finset.disjoint_left.mp hF₂_disj_AB hx.1
                (Finset.mem_union_right _ hxA)
          rw [hunion, indicatorFinsupp_union_of_disjoint hd_disj]
        have hgen_eq :
            (⟨monomial (indicatorFinsupp (F₂.1 ∪ B ∪ A)) 1, hm₂⟩ :
              stanleyReisnerIdeal K Δ.toSetLowerSet) =
            monomial d (1 : K) •
              ⟨monomial (indicatorFinsupp (F₁.1 ∪ B ∪ A)) 1, hm₁⟩ := by
          apply Subtype.ext
          change monomial (indicatorFinsupp (F₂.1 ∪ B ∪ A)) (1 : K) =
            monomial d 1 * monomial (indicatorFinsupp (F₁.1 ∪ B ∪ A)) 1
          rw [monomial_mul_monomial, mul_one, hm_eq]
        have hφ_smul : φ.1 ⟨monomial (indicatorFinsupp (F₂.1 ∪ B ∪ A)) 1, hm₂⟩ =
            stanleyReisnerMk K Δ.toSetLowerSet
              (monomial d (1 : K) *
                (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
                  (φ.1 ⟨monomial (indicatorFinsupp (F₁.1 ∪ B ∪ A)) 1, hm₁⟩) :
                  MvPolynomial ι K)) := by
          have hsymm :
              (stanleyReisnerLinearEquiv K Δ.toSetLowerSet).symm
                ⟨(stanleyReisnerLinearEquiv K Δ.toSetLowerSet
                    (φ.1 ⟨monomial (indicatorFinsupp (F₁.1 ∪ B ∪ A)) 1, hm₁⟩) :
                    MvPolynomial ι K),
                  (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
                    (φ.1 ⟨monomial (indicatorFinsupp (F₁.1 ∪ B ∪ A)) 1, hm₁⟩)).2⟩ =
              φ.1 ⟨monomial (indicatorFinsupp (F₁.1 ∪ B ∪ A)) 1, hm₁⟩ := by
            simp
          rw [hgen_eq, φ.1.map_smul, map_mul, ← stanleyReisnerLinearEquiv_symm_apply, hsymm,
            Algebra.smul_def, Ideal.Quotient.algebraMap_eq, stanleyReisnerMk_def,
            Ideal.Quotient.mkₐ_eq_mk]
        have hF₂A_mem : (indicatorFinsupp (F₂.1 ∪ A) + a).support ∈ Δ := by
          have hsupp_eq : (indicatorFinsupp (F₂.1 ∪ A) + a).support = F₂.1 ∪ A := by
            ext x
            simp only [Finsupp.mem_support_iff, Finsupp.add_apply, indicatorFinsupp_apply,
              Finset.mem_union]
            by_cases hxA : x ∈ a.support
            · simp [A, hxA]
            · simp [A, hxA, Finsupp.notMem_support_iff.mp hxA]
          rw [hsupp_eq]
          exact (mem_complexLink_iff.mp F₂.2.1).2
        have hn_eq : indicatorFinsupp (F₂.1 ∪ A) + a =
            d + (indicatorFinsupp (F₁.1 ∪ A) + a) := by
          have hunion2 : F₂.1 ∪ A = (F₂.1 \ F₁.1) ∪ (F₁.1 ∪ A) := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          have hd_disj2 : Disjoint (F₂.1 \ F₁.1) (F₁.1 ∪ A) := by
            rw [Finset.disjoint_left]
            intro x hx
            rw [Finset.mem_sdiff] at hx
            simp only [Finset.mem_union]
            rintro (hx1 | hxA)
            · exact hx.2 hx1
            · exact Finset.disjoint_left.mp hF₂_disj_AB hx.1
                (Finset.mem_union_right _ hxA)
          rw [hunion2, indicatorFinsupp_union_of_disjoint hd_disj2, add_assoc]
        dsimp only
        rw [hφ_smul, coeff_stanleyReisnerLinearEquiv_mk_of_mem K _ hF₂A_mem, hn_eq,
          coeff_monomial_mul, one_mul]⟩
  map_add' φ₁ φ₂ := Subtype.ext (funext fun F ↦ by
    simp only [Submodule.coe_add, LinearMap.add_apply, map_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]; rfl)
  map_smul' r φ := Subtype.ext (funext fun F ↦ by
    simp only [Submodule.coe_smul, LinearMap.smul_apply, map_smul, coeff_smul,
      smul_eq_mul]; rfl)

/-- Every `(a - b)`-homogeneous homomorphism vanishes on `Ñ_B(link_Δ A)` when `#B > 1`. -/
lemma idealHomToLocallyConstant_eq_zero_of_mem_nDelRed [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (φ : gradedIdealHomSubmodule K Δ (degVec a b))
    {F : Finset ι} (hF : F ∈ nDelRed b.support (complexLink Δ a.support)) :
    (idealHomToLocallyConstant K Δ hdisj φ).1 ⟨F, hF.1⟩ = 0 := by
  let A := a.support
  let B := b.support
  obtain ⟨hFnDel, B', hB'sub, hFB'⟩ := hF
  let hm' := indicatorFinsupp_ssubset_mem_ideal K hdisj hFnDel hB'sub hFB'
  let hm := indicatorFinsupp_union_of_nDel_mem_ideal K hdisj hFnDel
  have hφ_sub_zero : φ.1 ⟨monomial (indicatorFinsupp (F ∪ B' ∪ A)) 1, hm'⟩ = 0 := by
    apply (stanleyReisnerLinearEquiv K Δ.toSetLowerSet).injective
    rw [map_zero]
    ext n
    rw [Submodule.coe_zero, AddMonoidAlgebra.coeff_zero]
    by_contra hn
    have hdeg := φ.2 (indicatorFinsupp (F ∪ B' ∪ A)) hm' n hn
    obtain ⟨v, hvB, hvB'⟩ := Finset.exists_of_ssubset hB'sub
    have hvF : v ∉ F := Finset.disjoint_right.mp hFnDel.2.1 hvB
    have hvA : v ∉ A := Finset.disjoint_right.mp hdisj hvB
    have hav : a v = 0 := Finsupp.notMem_support_iff.mp hvA
    have hbv : 1 ≤ b v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvB)
    have hvi := congrFun hdeg v
    have hvnot : v ∉ F ∪ B' ∪ A := by simp [hvF, hvB', hvA]
    simp only [degVec_apply, indicatorFinsupp_apply, hav, ite_eq_right hvnot] at hvi
    omega
  have hF_disj_AB : Disjoint F (B ∪ A) :=
    Finset.disjoint_union_right.mpr ⟨hFnDel.2.1, (mem_complexLink_iff.mp hFnDel.1).1⟩
  have hm_eq : indicatorFinsupp (F ∪ B ∪ A) =
      indicatorFinsupp (B \ B') + indicatorFinsupp (F ∪ B' ∪ A) := by
    have hunion : F ∪ B ∪ A = (B \ B') ∪ (F ∪ B' ∪ A) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((hx | hx) | hx)
        · exact Or.inr (Or.inl (Or.inl hx))
        · by_cases hx' : x ∈ B' <;> tauto
        · exact Or.inr (Or.inr hx)
      · rintro (⟨hx, _⟩ | (hx | hx) | hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr (hB'sub.subset hx))
        · exact Or.inr hx
    have hdisj_bb : Disjoint (B \ B') (F ∪ B' ∪ A) := by
      rw [Finset.disjoint_left]
      intro x hx
      rw [Finset.mem_sdiff] at hx
      simp only [Finset.mem_union]
      rintro ((hxF | hxB') | hxA)
      · exact Finset.disjoint_left.mp hFnDel.2.1 hxF hx.1
      · exact hx.2 hxB'
      · exact Finset.disjoint_left.mp hdisj hxA hx.1
    rw [hunion, indicatorFinsupp_union_of_disjoint hdisj_bb]
  have hgen_eq :
      (⟨monomial (indicatorFinsupp (F ∪ B ∪ A)) 1, hm⟩ :
        stanleyReisnerIdeal K Δ.toSetLowerSet) =
      monomial (indicatorFinsupp (B \ B')) (1 : K) •
        ⟨monomial (indicatorFinsupp (F ∪ B' ∪ A)) 1, hm'⟩ := by
    apply Subtype.ext
    change monomial (indicatorFinsupp (F ∪ B ∪ A)) (1 : K) =
      monomial (indicatorFinsupp (B \ B')) 1 * monomial (indicatorFinsupp (F ∪ B' ∪ A)) 1
    rw [monomial_mul_monomial, mul_one, hm_eq]
  dsimp only [idealHomToLocallyConstant, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hgen_eq, φ.1.map_smul, hφ_sub_zero, smul_zero, map_zero, Submodule.coe_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- The `K`-submodule of `subsetLocallyConstantSubmodule K (nDel B (complexLink Δ A))` consisting
of functions vanishing on `Ñ_B(link_Δ A)` when `1 < B.card`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cocycleKernelSubmodule [DecidableEq ι] (A B : Finset ι) :
    Submodule K (subsetLocallyConstantSubmodule K (nDel B (complexLink Δ A))) where
  carrier := {f | 1 < B.card →
    ∀ F (hF : F ∈ nDelRed B (complexLink Δ A)), f.1 ⟨F, nDelRed_subset_nDel _ _ hF⟩ = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {f₁ f₂} h₁ h₂ hB F hF := by
    change f₁.1 ⟨F, nDelRed_subset_nDel _ _ hF⟩ + f₂.1 ⟨F, nDelRed_subset_nDel _ _ hF⟩ = 0
    rw [h₁ hB F hF, h₂ hB F hF, add_zero]
  smul_mem' r {f} hf hB F hF := by
    change r • f.1 ⟨F, nDelRed_subset_nDel _ _ hF⟩ = 0
    rw [hf hB F hF, smul_zero]

/-- Predicate on `m : ι →₀ ℕ` characterizing monomials on which a cocycle `f` on `N_B(link_Δ A)`
acts nontrivially. -/
@[expose, nolint defsWithUnderscore]
def IsActiveMonomial [DecidableEq ι] (A B : Finset ι) (m : ι →₀ ℕ) : Prop :=
  m.support ∉ Δ ∧ B ⊆ m.support ∧ m.support \ (A ∪ B) ∈ nDel B (complexLink Δ A)

/-- `K`-linear map on `S` sending `X^m` to `f(supp(m) \ (A ∪ B)) * X^{m + a - b} mod I_Δ` when
`IsActiveMonomial Δ A B m`, and `0` otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cocycleRawPolyMap [DecidableEq ι]
    {a b : ι →₀ ℕ}
    (f : subsetLocallyConstantSubmodule K (nDel b.support (complexLink Δ a.support))) :
    MvPolynomial ι K →ₗ[K] StanleyReisnerRing K Δ.toSetLowerSet where
  toFun p :=
    let _ := Classical.decPred (IsActiveMonomial Δ a.support b.support)
    ∑ m ∈ p.support,
      if hm : IsActiveMonomial Δ a.support b.support m then
        (p.coeff m * f.1 ⟨m.support \ (a.support ∪ b.support), hm.2.2⟩) •
          stanleyReisnerMk K Δ.toSetLowerSet (monomial (m + a - b) 1)
      else 0
  map_add' p q := by
    classical
    let S := (p + q).support ∪ p.support ∪ q.support
    have h1 : ∀ u : MvPolynomial ι K, u.support ⊆ S →
        (∑ m ∈ u.support,
          if hm : IsActiveMonomial Δ a.support b.support m then
            (u.coeff m * f.1 ⟨m.support \ (a.support ∪ b.support), hm.2.2⟩) •
              stanleyReisnerMk K Δ.toSetLowerSet (monomial (m + a - b) 1)
          else 0) =
        ∑ m ∈ S,
          if hm : IsActiveMonomial Δ a.support b.support m then
            (u.coeff m * f.1 ⟨m.support \ (a.support ∪ b.support), hm.2.2⟩) •
              stanleyReisnerMk K Δ.toSetLowerSet (monomial (m + a - b) 1)
          else 0 := by
      intro u hu
      refine Finset.sum_subset hu fun m _ hmu ↦ ?_
      have hc0 : u.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmu
      split_ifs <;> simp [hc0]
    rw [h1 (p + q) (Finset.subset_union_left.trans Finset.subset_union_left),
      h1 p (Finset.subset_union_right.trans Finset.subset_union_left),
      h1 q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, add_smul]
    · simp
  map_smul' c p := by
    classical
    rw [RingHom.id_apply]
    let S := (c • p).support ∪ p.support
    have h1 : ∀ u : MvPolynomial ι K, u.support ⊆ S →
        (∑ m ∈ u.support,
          if hm : IsActiveMonomial Δ a.support b.support m then
            (u.coeff m * f.1 ⟨m.support \ (a.support ∪ b.support), hm.2.2⟩) •
              stanleyReisnerMk K Δ.toSetLowerSet (monomial (m + a - b) 1)
          else 0) =
        ∑ m ∈ S,
          if hm : IsActiveMonomial Δ a.support b.support m then
            (u.coeff m * f.1 ⟨m.support \ (a.support ∪ b.support), hm.2.2⟩) •
              stanleyReisnerMk K Δ.toSetLowerSet (monomial (m + a - b) 1)
          else 0 := by
      intro u hu
      refine Finset.sum_subset hu fun m _ hmu ↦ ?_
      have hc0 : u.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hmu
      split_ifs <;> simp [hc0]
    rw [h1 (c • p) Finset.subset_union_left, h1 p Finset.subset_union_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs
    · rw [coeff_smul, smul_eq_mul, mul_assoc, mul_smul]
    · simp

lemma cocycleRawPolyMap_monomial_of_active [DecidableEq ι]
    {a b : ι →₀ ℕ}
    (f : subsetLocallyConstantSubmodule K (nDel b.support (complexLink Δ a.support)))
    {m : ι →₀ ℕ} (hm : IsActiveMonomial Δ a.support b.support m) (r : K) :
    cocycleRawPolyMap K Δ f (monomial m r) =
      (r * f.1 ⟨m.support \ (a.support ∪ b.support), hm.2.2⟩) •
        stanleyReisnerMk K Δ.toSetLowerSet (monomial (m + a - b) 1) := by
  classical
  dsimp only [cocycleRawPolyMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_subset (MvPolynomial.support_monomial_subset (s := m) (a := r))
    (fun k _ hk ↦ by
      have hc0 : (monomial m r).coeff k = 0 := MvPolynomial.notMem_support_iff.mp hk
      split_ifs <;> simp [hc0])]
  rw [Finset.sum_singleton, coeff_monomial, ite_eq_left rfl, dite_eq_left hm]

lemma cocycleRawPolyMap_monomial_of_not_active [DecidableEq ι]
    {a b : ι →₀ ℕ}
    (f : subsetLocallyConstantSubmodule K (nDel b.support (complexLink Δ a.support)))
    {m : ι →₀ ℕ} (hm : ¬ IsActiveMonomial Δ a.support b.support m) (r : K) :
    cocycleRawPolyMap K Δ f (monomial m r) = 0 := by
  classical
  dsimp only [cocycleRawPolyMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_subset (MvPolynomial.support_monomial_subset (s := m) (a := r))
    (fun k _ hk ↦ by
      have hc0 : (monomial m r).coeff k = 0 := MvPolynomial.notMem_support_iff.mp hk
      split_ifs <;> simp [hc0])]
  rw [Finset.sum_singleton, dite_eq_right hm]

lemma cocycleRawPolyMap_monomial_mul_of_notMem [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hb_ne : b ≠ 0) (hb01 : ∀ i, b i ≤ 1)
    (f : cocycleKernelSubmodule K Δ a.support b.support)
    (d m : ι →₀ ℕ) (hm_not : m.support ∉ Δ) :
    cocycleRawPolyMap K Δ f.1 (monomial d 1 * monomial m 1) =
      monomial d (1 : K) • cocycleRawPolyMap K Δ f.1 (monomial m 1) := by
  classical
  let A := a.support
  let B := b.support
  have hb_ind : b = indicatorFinsupp B := eq_indicatorFinsupp_support_of_le_one hb01
  have hB_ne : B.Nonempty := Finsupp.support_nonempty_iff.mpr hb_ne
  rw [monomial_mul_monomial, mul_one]
  have hsub_supp : m.support ⊆ (d + m).support := by
    intro x hx
    rw [Finsupp.mem_support_iff] at hx ⊢
    rw [Finsupp.add_apply]
    omega
  have hm'_not : (d + m).support ∉ Δ := fun hmem ↦ hm_not (Δ.lower hsub_supp hmem)
  have hble_of_sub : ∀ (u : ι →₀ ℕ), B ⊆ u.support → b ≤ u := by
    intro u hBu i
    rw [hb_ind, indicatorFinsupp_apply]
    split_ifs with hi
    · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hBu hi))
    · exact Nat.zero_le _
  by_cases hlink' : ((d + m).support \ B) ∪ A ∈ Δ
  · have hlink : (m.support \ B) ∪ A ∈ Δ :=
      Δ.lower (Finset.union_subset_union_left
        (Finset.sdiff_subset_sdiff hsub_supp Finset.Subset.rfl)) hlink'
    by_cases hBm : B ⊆ m.support
    · have hBm' : B ⊆ (d + m).support := hBm.trans hsub_supp
      have hdisj_m_B : Disjoint (m.support \ (A ∪ B)) B :=
        Finset.disjoint_left.mpr fun x hx ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx; exact hx.2.2
      have hdisj_m'_B : Disjoint ((d + m).support \ (A ∪ B)) B :=
        Finset.disjoint_left.mpr fun x hx ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx; exact hx.2.2
      have hact : IsActiveMonomial Δ A B m := by
        refine ⟨hm_not, hBm, ⟨?_, hdisj_m_B, ?_⟩⟩
        · rw [mem_complexLink_iff]
          have hunion_eq : (m.support \ (A ∪ B)) ∪ A = (m.support \ B) ∪ A := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          exact ⟨Finset.disjoint_left.mpr (fun x hx ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx; exact hx.2.1),
            hunion_eq ▸ hlink⟩
        · intro hFB
          have hmem := (mem_complexLink_iff.mp hFB).2
          have hsub_m : m.support ⊆ (m.support \ (A ∪ B)) ∪ B ∪ A := by
            intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          exact hm_not (Δ.lower hsub_m hmem)
      have hact' : IsActiveMonomial Δ A B (d + m) := by
        refine ⟨hm'_not, hBm', ⟨?_, hdisj_m'_B, ?_⟩⟩
        · rw [mem_complexLink_iff]
          have hunion_eq : ((d + m).support \ (A ∪ B)) ∪ A = ((d + m).support \ B) ∪ A := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          exact ⟨Finset.disjoint_left.mpr (fun x hx ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx; exact hx.2.1),
            hunion_eq ▸ hlink'⟩
        · intro hFB
          have hmem := (mem_complexLink_iff.mp hFB).2
          have hsub_m' : (d + m).support ⊆ ((d + m).support \ (A ∪ B)) ∪ B ∪ A := by
            intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          exact hm'_not (Δ.lower hsub_m' hmem)
      rw [cocycleRawPolyMap_monomial_of_active K Δ f.1 hact',
        cocycleRawPolyMap_monomial_of_active K Δ f.1 hact, one_mul, one_mul]
      have hprop : ∀ F₁ F₂ : nDel B (complexLink Δ A), F₁.1 ⊆ F₂.1 → f.1.1 F₁ = f.1.1 F₂ :=
        mem_subsetLocallyConstantSubmodule_iff.mp f.1.2
      have hf_eq : f.1.1 ⟨(d + m).support \ (A ∪ B), hact'.2.2⟩ =
          f.1.1 ⟨m.support \ (A ∪ B), hact.2.2⟩ :=
        (hprop ⟨m.support \ (A ∪ B), hact.2.2⟩ ⟨(d + m).support \ (A ∪ B), hact'.2.2⟩
          (Finset.sdiff_subset_sdiff hsub_supp Finset.Subset.rfl)).symm
      have hexp_eq : d + m + a - b = d + (m + a - b) := by
        have hble := hble_of_sub m hBm
        ext i; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; have := hble i; omega
      have hmk_smul : ∀ z : StanleyReisnerRing K Δ.toSetLowerSet,
          stanleyReisnerMk K Δ.toSetLowerSet (monomial d 1) * z = monomial d (1 : K) • z := by
        intro z
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, stanleyReisnerMk_def,
          Ideal.Quotient.mkₐ_eq_mk]
      rw [hf_eq, hexp_eq, ← mul_one (1 : K), ← monomial_mul_monomial, mul_one, map_mul,
        hmk_smul, smul_comm]
    · rw [cocycleRawPolyMap_monomial_of_not_active K Δ f.1 (fun h ↦ hBm h.2.1), smul_zero]
      by_cases hact' : IsActiveMonomial Δ A B (d + m)
      · rw [cocycleRawPolyMap_monomial_of_active K Δ f.1 hact']
        have hBcard : 1 < B.card := by
          by_contra hle
          have hcard1 : B.card = 1 :=
            le_antisymm (not_lt.mp hle) (Finset.card_pos.mpr hB_ne)
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
          have hvm : v ∉ m.support := fun hvm ↦ hBm (hv ▸ Finset.singleton_subset_iff.mpr hvm)
          have hsub_del : m.support ⊆ ((d + m).support \ B) ∪ A := by
            intro x hx
            rw [Finset.mem_union, Finset.mem_sdiff, hv, Finset.mem_singleton]
            exact Or.inl ⟨hsub_supp hx, fun hxv ↦ hvm (hxv ▸ hx)⟩
          exact hm_not (Δ.lower hsub_del hlink')
        have hFred : (d + m).support \ (A ∪ B) ∈ nDelRed B (complexLink Δ A) := by
          refine ⟨hact'.2.2, B ∩ m.support, ?_, ?_⟩
          · rw [Finset.ssubset_iff_subset_ne]
            exact ⟨Finset.inter_subset_left, fun heq ↦ hBm (heq ▸ Finset.inter_subset_right)⟩
          · intro hmem
            have hmem' := (mem_complexLink_iff.mp hmem).2
            have hsub_m : m.support ⊆ ((d + m).support \ (A ∪ B)) ∪ (B ∩ m.support) ∪ A := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
              have hx' := hsub_supp hx
              tauto
            exact hm_not (Δ.lower hsub_m hmem')
        rw [f.2 hBcard _ hFred, mul_zero, zero_smul]
      · rw [cocycleRawPolyMap_monomial_of_not_active K Δ f.1 hact']
  · have hnot_act' : ¬ IsActiveMonomial Δ A B (d + m) := by
      rintro ⟨_, _, hFnDel⟩
      have hunion_eq : ((d + m).support \ (A ∪ B)) ∪ A = ((d + m).support \ B) ∪ A := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      exact hlink' (hunion_eq ▸ (mem_complexLink_iff.mp hFnDel.1).2)
    rw [cocycleRawPolyMap_monomial_of_not_active K Δ f.1 hnot_act']
    by_cases hact : IsActiveMonomial Δ A B m
    · rw [cocycleRawPolyMap_monomial_of_active K Δ f.1 hact, one_mul]
      have hexp_eq : d + m + a - b = d + (m + a - b) := by
        have hble := hble_of_sub m hact.2.1
        ext i; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; have := hble i; omega
      have hnot_mem : (d + (m + a - b)).support ∉ Δ := by
        intro hmem
        have hsub_union : ((d + m).support \ B) ∪ A ⊆ (d + (m + a - b)).support := by
          rw [← hexp_eq]
          intro z hz
          simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.add_apply,
            hb_ind, indicatorFinsupp_apply]
          simp only [Finset.mem_union, Finset.mem_sdiff] at hz
          rcases hz with ⟨hzdm, hzB⟩ | hzA
          · have hdmz : 1 ≤ (d + m) z :=
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hzdm)
            rw [Finsupp.add_apply] at hdmz
            rw [ite_eq_right hzB]; omega
          · have hzB : z ∉ B := Finset.disjoint_left.mp hdisj hzA
            have haz : 1 ≤ a z := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hzA)
            rw [ite_eq_right hzB, tsub_zero]; omega
        exact hlink' (Δ.lower hsub_union hmem)
      have hmk0 : monomial d (1 : K) •
          stanleyReisnerMk K Δ.toSetLowerSet (monomial (m + a - b) 1) = 0 := by
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          ← Ideal.Quotient.mkₐ_eq_mk K, ← stanleyReisnerMk_def, ← map_mul,
          monomial_mul_monomial, mul_one, stanleyReisnerMk_def,
          Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
          monomial_one_mem_stanleyReisnerIdeal_iff]
        exact hnot_mem
      rw [smul_comm, hmk0, smul_zero]
    · rw [cocycleRawPolyMap_monomial_of_not_active K Δ f.1 hact, smul_zero]

/-- Multiplicativity of `cocycleRawPolyMap` by arbitrary polynomials on elements of `I_Δ`. -/
lemma cocycleRawPolyMap_mul_of_mem_ideal [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hb_ne : b ≠ 0) (hb01 : ∀ i, b i ≤ 1)
    (f : cocycleKernelSubmodule K Δ a.support b.support)
    (s : MvPolynomial ι K) {p : MvPolynomial ι K}
    (hp : p ∈ stanleyReisnerIdeal K Δ.toSetLowerSet) :
    cocycleRawPolyMap K Δ f.1 (s * p) = s • cocycleRawPolyMap K Δ f.1 p := by
  have hmono := isMonomialIdeal_stanleyReisnerIdeal K Δ.toSetLowerSet
  rw [hmono.eq_span_monomial] at hp
  revert s
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨m, hm, rfl⟩ := hq
    have hm_notMem : m.support ∉ Δ := (monomial_one_mem_stanleyReisnerIdeal_iff (K := K)).mp hm
    intro s
    induction s using MvPolynomial.induction_on' with
    | add s₁ s₂ ih₁ ih₂ =>
      rw [add_mul, map_add, ih₁, ih₂, add_smul]
    | monomial d r =>
      have hmon : monomial d r = r • monomial d 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, smul_mul_assoc, map_smul, smul_assoc,
        cocycleRawPolyMap_monomial_mul_of_notMem K Δ hdisj hb_ne hb01 f d m hm_notMem]
  | zero =>
    intro s
    rw [mul_zero, map_zero, smul_zero]
  | add u v _ _ ihu ihv =>
    intro s
    rw [mul_add, map_add, map_add, ihu s, ihv s, smul_add]
  | smul c u _ ihu =>
    intro s
    rw [smul_eq_mul, ← mul_assoc, ihu (s * c), ihu c, mul_smul]

/-- Inverse linear map
`cocycleKernelSubmodule K Δ A B →ₗ[K] gradedIdealHomSubmodule K Δ (degVec a b)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cocycleKernelToIdealHom [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hb_ne : b ≠ 0) (hb01 : ∀ i, b i ≤ 1) :
    cocycleKernelSubmodule K Δ a.support b.support →ₗ[K]
      gradedIdealHomSubmodule K Δ (degVec a b) where
  toFun f :=
    { val :=
        { toFun := fun x ↦ cocycleRawPolyMap K Δ f.1 x.1
          map_add' := fun x y ↦ (cocycleRawPolyMap K Δ f.1).map_add x.1 y.1
          map_smul' := fun s x ↦
            cocycleRawPolyMap_mul_of_mem_ideal K Δ hdisj hb_ne hb01 f s x.2 }
      property := fun m hm n hn ↦ by
        classical
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hn
        by_cases hact : IsActiveMonomial Δ a.support b.support m
        · rw [cocycleRawPolyMap_monomial_of_active K Δ f.1 hact, map_smul, Submodule.coe_smul,
            coeff_smul, smul_eq_mul] at hn
          have hn' := right_ne_zero_of_mul hn
          rw [coe_stanleyReisnerLinearEquiv_mk, coeff_faceTruncate] at hn'
          split_ifs at hn' with hsupp
          · rw [coeff_monomial] at hn'
            split_ifs at hn' with heq
            · subst heq
              ext i
              have hble : b i ≤ m i := by
                rw [eq_indicatorFinsupp_support_of_le_one hb01, indicatorFinsupp_apply]
                split_ifs with hi
                · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hact.2.1 hi))
                · exact Nat.zero_le _
              simp only [Finsupp.tsub_apply, Finsupp.add_apply, degVec_apply]
              omega
            · exact absurd rfl hn'
          · exact absurd rfl hn'
        · rw [cocycleRawPolyMap_monomial_of_not_active K Δ f.1 hact, map_zero,
            Submodule.coe_zero, AddMonoidAlgebra.coeff_zero] at hn
          exact absurd rfl hn }
  map_add' f₁ f₂ := Subtype.ext (LinearMap.ext fun x ↦ by
    suffices h : ∀ p : MvPolynomial ι K, cocycleRawPolyMap K Δ (f₁.1 + f₂.1) p =
        cocycleRawPolyMap K Δ f₁.1 p + cocycleRawPolyMap K Δ f₂.1 p from h x.1
    intro p
    induction p using MvPolynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, map_add, map_add, ihp, ihq]; abel
    | monomial m r =>
      by_cases hm : IsActiveMonomial Δ a.support b.support m
      · rw [cocycleRawPolyMap_monomial_of_active K Δ (f₁.1 + f₂.1) hm,
          cocycleRawPolyMap_monomial_of_active K Δ f₁.1 hm,
          cocycleRawPolyMap_monomial_of_active K Δ f₂.1 hm]
        change (r * (f₁.1.1 _ + f₂.1.1 _)) • _ = _
        rw [mul_add, add_smul]
      · rw [cocycleRawPolyMap_monomial_of_not_active K Δ (f₁.1 + f₂.1) hm,
          cocycleRawPolyMap_monomial_of_not_active K Δ f₁.1 hm,
          cocycleRawPolyMap_monomial_of_not_active K Δ f₂.1 hm, add_zero])
  map_smul' r f := Subtype.ext (LinearMap.ext fun x ↦ by
    suffices h : ∀ p : MvPolynomial ι K, cocycleRawPolyMap K Δ (r • f.1) p =
        r • cocycleRawPolyMap K Δ f.1 p from h x.1
    intro p
    induction p using MvPolynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, map_add, smul_add, ihp, ihq]
    | monomial m s =>
      by_cases hm : IsActiveMonomial Δ a.support b.support m
      · rw [cocycleRawPolyMap_monomial_of_active K Δ (r • f.1) hm,
          cocycleRawPolyMap_monomial_of_active K Δ f.1 hm]
        change (s * (r • f.1.1 _)) • _ = _
        rw [smul_eq_mul, ← mul_assoc, mul_comm s r, mul_assoc, mul_smul]
      · rw [cocycleRawPolyMap_monomial_of_not_active K Δ (r • f.1) hm,
          cocycleRawPolyMap_monomial_of_not_active K Δ f.1 hm, smul_zero])

/-- Linear equivalence `Hom_S(I_Δ, K[Δ])_{a - b} ≃ₗ[K] cocycleKernelSubmodule K Δ A B`
for `B = supp(b) ≠ ∅` and `b ∈ {0, 1}^ι`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def idealHomEquivCocycleKernel [DecidableEq ι]
    {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hb_ne : b ≠ 0) (hb01 : ∀ i, b i ≤ 1) :
    gradedIdealHomSubmodule K Δ (degVec a b) ≃ₗ[K]
      cocycleKernelSubmodule K Δ a.support b.support := by
  let toKer : gradedIdealHomSubmodule K Δ (degVec a b) →ₗ[K]
      cocycleKernelSubmodule K Δ a.support b.support :=
    { toFun := fun φ ↦ ⟨idealHomToLocallyConstant K Δ hdisj φ,
        fun _ F hFred ↦ idealHomToLocallyConstant_eq_zero_of_mem_nDelRed K Δ hdisj φ hFred⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext ((idealHomToLocallyConstant K Δ hdisj).map_add φ₁ φ₂)
      map_smul' := fun r φ ↦ Subtype.ext ((idealHomToLocallyConstant K Δ hdisj).map_smul r φ) }
  refine LinearEquiv.ofLinearMap toKer (cocycleKernelToIdealHom K Δ hdisj hb_ne hb01) ?_ ?_
  · ext f F
    change ((idealHomToLocallyConstant K Δ hdisj)
        ((cocycleKernelToIdealHom K Δ hdisj hb_ne hb01) f)).1 F = f.1.1 F
    dsimp only [cocycleKernelToIdealHom, idealHomToLocallyConstant,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hact : IsActiveMonomial Δ a.support b.support
        (indicatorFinsupp (F.1 ∪ b.support ∪ a.support)) := by
      have hsupp : (indicatorFinsupp (F.1 ∪ b.support ∪ a.support)).support =
          F.1 ∪ b.support ∪ a.support := support_indicatorFinsupp _
      have hsdiff : (F.1 ∪ b.support ∪ a.support) \ (a.support ∪ b.support) = F.1 := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨(hxF | hxB) | hxA, hnot⟩ <;> tauto
        · intro hxF
          refine ⟨Or.inl (Or.inl hxF), ?_⟩
          rintro (hxA | hxB)
          · exact Finset.disjoint_left.mp (mem_complexLink_iff.mp F.2.1).1 hxF hxA
          · exact Finset.disjoint_left.mp F.2.2.1 hxF hxB
      refine ⟨?_, ?_, ?_⟩
      · rw [hsupp, ← support_indicatorFinsupp (F.1 ∪ b.support ∪ a.support),
          ← monomial_one_mem_stanleyReisnerIdeal_iff (K := K)]
        exact indicatorFinsupp_union_of_nDel_mem_ideal K hdisj F.2
      · rw [hsupp]
        exact Finset.subset_union_right.trans Finset.subset_union_left
      · rw [hsupp, hsdiff]; exact F.2
    rw [cocycleRawPolyMap_monomial_of_active K Δ f.1 hact, one_mul]
    have hF_eq : (⟨(indicatorFinsupp (F.1 ∪ b.support ∪ a.support)).support \
        (a.support ∪ b.support), hact.2.2⟩ :
        nDel b.support (complexLink Δ a.support)) = F := by
      ext x
      simp only [support_indicatorFinsupp, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(hxF | hxB) | hxA, hnot⟩ <;> tauto
      · intro hxF
        refine ⟨Or.inl (Or.inl hxF), ?_⟩
        rintro (hxA | hxB)
        · exact Finset.disjoint_left.mp (mem_complexLink_iff.mp F.2.1).1 hxF hxA
        · exact Finset.disjoint_left.mp F.2.2.1 hxF hxB
    have hexp_eq : indicatorFinsupp (F.1 ∪ b.support ∪ a.support) + a - b =
        indicatorFinsupp (F.1 ∪ a.support) + a := by
      rw [indicatorFinsupp_union_add_eq hdisj F.2, ← eq_indicatorFinsupp_support_of_le_one hb01]
      ext i; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    have hmem_supp : (indicatorFinsupp (F.1 ∪ a.support) + a).support ∈ Δ := by
      have hsupp_eq : (indicatorFinsupp (F.1 ∪ a.support) + a).support = F.1 ∪ a.support := by
        ext x; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, indicatorFinsupp_apply,
          Finset.mem_union]
        by_cases hxA : x ∈ a.support <;> simp at hxA <;> simp [hxA]
      rw [hsupp_eq]
      exact (mem_complexLink_iff.mp F.2.1).2
    rw [hF_eq, hexp_eq, map_smul, Submodule.coe_smul, coeff_smul, smul_eq_mul,
      coeff_stanleyReisnerLinearEquiv_mk_of_mem K _ hmem_supp, coeff_monomial,
      ite_eq_left rfl, mul_one]
  · ext φ ⟨x, hx⟩
    change cocycleRawPolyMap K Δ (idealHomToLocallyConstant K Δ hdisj φ) x = φ.1 ⟨x, hx⟩
    have hmono := isMonomialIdeal_stanleyReisnerIdeal K Δ.toSetLowerSet
    rw [hmono.eq_span_monomial] at hx
    induction hx using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨m, hm, rfl⟩ := hq
      have hm_not : m.support ∉ Δ := (monomial_one_mem_stanleyReisnerIdeal_iff K).mp hm
      apply (stanleyReisnerLinearEquiv K Δ.toSetLowerSet).injective
      ext n
      by_cases hact : IsActiveMonomial Δ a.support b.support m
      · rw [cocycleRawPolyMap_monomial_of_active K Δ _ hact, one_mul, map_smul, Submodule.coe_smul,
          coeff_smul, smul_eq_mul]
        let A := a.support
        let B := b.support
        have hb_ind : b = indicatorFinsupp B := eq_indicatorFinsupp_support_of_le_one hb01
        have hble : b ≤ m := by
          intro i
          rw [hb_ind, indicatorFinsupp_apply]
          split_ifs with hi
          · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hact.2.1 hi))
          · exact Nat.zero_le _
        have hF_mem := hact.2.2
        let F : nDel B (complexLink Δ A) := ⟨m.support \ (A ∪ B), hF_mem⟩
        let hmF := indicatorFinsupp_union_of_nDel_mem_ideal K hdisj hF_mem
        classical
        by_cases hn_eq : n = m + a - b
        · subst hn_eq
          by_cases hsupp_n : (m + a - b).support ∈ Δ
          · rw [coeff_stanleyReisnerLinearEquiv_mk_of_mem K _ hsupp_n, coeff_monomial,
              ite_eq_left rfl, mul_one]
            let eA := indicatorFinsupp (A \ m.support)
            let d := m - indicatorFinsupp (F.1 ∪ B ∪ (A ∩ m.support))
            have hshift_in : eA + m = d + indicatorFinsupp (F.1 ∪ B ∪ A) := by
              ext y
              simp only [eA, d, F, Finsupp.add_apply, Finsupp.tsub_apply, indicatorFinsupp_apply,
                Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finsupp.mem_support_iff]
              by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B
              · exact absurd hyB (Finset.disjoint_left.mp hdisj hyA)
              · by_cases hym : m y = 0 <;> simp [hyA, hyB, hym]; omega
              · have hmy : 1 ≤ m y :=
                  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hact.2.1 hyB))
                simp [hyA, hyB]
                omega
              · by_cases hym : m y = 0 <;> simp [hyA, hyB, hym]; omega
            have hshift_out : eA + (m + a - b) =
                d + (indicatorFinsupp (F.1 ∪ A) + a) := by
              ext y
              simp only [eA, d, F, Finsupp.add_apply, Finsupp.tsub_apply, hb_ind,
                indicatorFinsupp_apply, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
                Finsupp.mem_support_iff]
              by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B
              · exact absurd hyB (Finset.disjoint_left.mp hdisj hyA)
              · by_cases hym : m y = 0 <;> simp [hyA, hyB, hym]; omega
              · have hay : a y = 0 := Finsupp.notMem_support_iff.mp hyA
                have hmy : 1 ≤ m y :=
                  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hact.2.1 hyB))
                simp [hyA, hyB, hay]
              · have hay : a y = 0 := Finsupp.notMem_support_iff.mp hyA
                by_cases hym : m y = 0 <;> simp [hyA, hyB, hym, hay]; omega
            have hgen_rel :
                (monomial eA (1 : K) •
                  (⟨monomial m 1, hm⟩ : stanleyReisnerIdeal K Δ.toSetLowerSet)) =
                monomial d (1 : K) •
                  ⟨monomial (indicatorFinsupp (F.1 ∪ B ∪ A)) 1, hmF⟩ := by
              apply Subtype.ext
              change monomial eA (1 : K) * monomial m 1 =
                monomial d 1 * monomial (indicatorFinsupp (F.1 ∪ B ∪ A)) 1
              rw [monomial_mul_monomial, monomial_mul_monomial, hshift_in]
            have hφ_rel := congrArg φ.1 hgen_rel
            rw [φ.1.map_smul, φ.1.map_smul] at hφ_rel
            have hlhs_eq :
                (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
                  (monomial eA (1 : K) • φ.1 ⟨monomial m 1, hm⟩) : MvPolynomial ι K) =
                faceTruncate K Δ.toSetLowerSet
                  (monomial eA (1 : K) *
                    (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ.1 ⟨monomial m 1, hm⟩) :
                      MvPolynomial ι K)) := by
              have hsymm :
                  (stanleyReisnerLinearEquiv K Δ.toSetLowerSet).symm
                    ⟨(stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ.1 ⟨monomial m 1, hm⟩) :
                        MvPolynomial ι K),
                      (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ.1 ⟨monomial m 1, hm⟩)).2⟩ =
                  φ.1 ⟨monomial m 1, hm⟩ := by simp
              conv_lhs => rw [← hsymm, stanleyReisnerLinearEquiv_symm_apply,
                Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
                stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk K,
                ← (Ideal.Quotient.mk (stanleyReisnerIdeal K Δ.toSetLowerSet)).map_mul,
                ← Ideal.Quotient.mkₐ_eq_mk K, ← stanleyReisnerMk_def,
                coe_stanleyReisnerLinearEquiv_mk]
            have hrhs_eq :
                (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
                  (monomial d (1 : K) •
                    φ.1 ⟨monomial (indicatorFinsupp (F.1 ∪ B ∪ A)) 1, hmF⟩) : MvPolynomial ι K) =
                faceTruncate K Δ.toSetLowerSet
                  (monomial d (1 : K) *
                    (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
                      (φ.1 ⟨monomial (indicatorFinsupp (F.1 ∪ B ∪ A)) 1, hmF⟩) :
                      MvPolynomial ι K)) := by
              have hsymm :
                  (stanleyReisnerLinearEquiv K Δ.toSetLowerSet).symm
                    ⟨(stanleyReisnerLinearEquiv K Δ.toSetLowerSet
                        (φ.1 ⟨monomial (indicatorFinsupp (F.1 ∪ B ∪ A)) 1, hmF⟩) :
                        MvPolynomial ι K),
                      (stanleyReisnerLinearEquiv K Δ.toSetLowerSet
                        (φ.1 ⟨monomial (indicatorFinsupp (F.1 ∪ B ∪ A)) 1, hmF⟩)).2⟩ =
                  φ.1 ⟨monomial (indicatorFinsupp (F.1 ∪ B ∪ A)) 1, hmF⟩ := by simp
              conv_lhs => rw [← hsymm, stanleyReisnerLinearEquiv_symm_apply,
                Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
                stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk K,
                ← (Ideal.Quotient.mk (stanleyReisnerIdeal K Δ.toSetLowerSet)).map_mul,
                ← Ideal.Quotient.mkₐ_eq_mk K, ← stanleyReisnerMk_def,
                coe_stanleyReisnerLinearEquiv_mk]
            have hsupp_shift_mem : ((eA + (m + a - b)).support : Set ι) ∈ Δ.toSetLowerSet := by
              rw [LowerSet.mem_toSetLowerSet_coe]
              have hsub_sh : (eA + (m + a - b)).support ⊆ (m + a - b).support := by
                intro y hy
                simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.add_apply] at hy ⊢
                by_cases hyA : y ∈ A
                · have hay : 1 ≤ a y :=
                    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hyA)
                  have hby : b y = 0 :=
                    Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hyA)
                  omega
                · have heAy : eA y = 0 := by
                    simp [eA, indicatorFinsupp_apply, hyA]
                  omega
              exact Δ.lower hsub_sh hsupp_n
            have hcoeff_rel := congrArg
              (fun g : MvPolynomial ι K ↦ g.coeff (eA + (m + a - b)))
              (hlhs_eq.symm.trans ((congrArg (fun z ↦
                (stanleyReisnerLinearEquiv K Δ.toSetLowerSet z : MvPolynomial ι K)) hφ_rel).trans
                hrhs_eq))
            rw [coeff_faceTruncate_of_mem K _ hsupp_shift_mem,
              coeff_faceTruncate_of_mem K _ hsupp_shift_mem] at hcoeff_rel
            conv_rhs at hcoeff_rel => rw [hshift_out]
            rw [coeff_monomial_mul, one_mul, coeff_monomial_mul, one_mul] at hcoeff_rel
            dsimp only [idealHomToLocallyConstant, LinearMap.coe_mk, AddHom.coe_mk]
            exact hcoeff_rel.symm
          · dsimp only [idealHomToLocallyConstant, LinearMap.coe_mk, AddHom.coe_mk]
            rw [coe_stanleyReisnerLinearEquiv_mk,
              faceTruncate_monomial_of_notMem K (1 : K)
                (by rw [LowerSet.mem_toSetLowerSet_coe]; exact hsupp_n),
              AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
            symm
            have hsupp_φ := (mem_faceSupportedSubmodule_iff K).mp
              (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ.1 ⟨monomial m 1, hm⟩)).2
            by_contra hn0
            exact hsupp_n (LowerSet.mem_toSetLowerSet_coe.mp
              (hsupp_φ (m + a - b) (MvPolynomial.mem_support_iff.mpr hn0)))
        · rw [coe_stanleyReisnerLinearEquiv_mk, coeff_faceTruncate]
          have hcoeff0 : (monomial (m + a - b) (1 : K)).coeff n = 0 := by
            rw [coeff_monomial, ite_eq_right (Ne.symm hn_eq)]
          split_ifs <;> simp only [hcoeff0, mul_zero]
          all_goals
          · symm
            by_contra hn0
            have hdeg := φ.2 m hm n hn0
            apply hn_eq
            ext y
            have hy := congrFun hdeg y
            have hby := hble y
            simp only [degVec_apply, Finsupp.tsub_apply, Finsupp.add_apply] at hy ⊢
            omega
      · rw [cocycleRawPolyMap_monomial_of_not_active K Δ _ hact, map_zero, Submodule.coe_zero,
          AddMonoidAlgebra.coeff_zero]
        symm
        by_contra hn0
        have hdeg := φ.2 m hm n hn0
        have hn_mem : n.support ∈ Δ := by
          have hsupp := (mem_faceSupportedSubmodule_iff K).mp
            (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ.1 ⟨monomial m 1, hm⟩)).2
          exact LowerSet.mem_toSetLowerSet_coe.mp (hsupp n (MvPolynomial.mem_support_iff.mpr hn0))
        apply hact
        have hb_ind : b = indicatorFinsupp b.support := eq_indicatorFinsupp_support_of_le_one hb01
        have hBm : b.support ⊆ m.support := by
          intro y hy
          have hby : 1 ≤ b y := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy)
          have hay : a y = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hy)
          have hy_eq := congrFun hdeg y
          rw [degVec_apply, hay] at hy_eq
          rw [Finsupp.mem_support_iff]; omega
        have hn_eq : n = m + a - b := by
          ext y
          have hy_eq := congrFun hdeg y
          have hby : b y ≤ m y := by
            rw [hb_ind, indicatorFinsupp_apply]
            split_ifs with hy
            · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hBm hy))
            · exact Nat.zero_le _
          simp only [degVec_apply, Finsupp.tsub_apply, Finsupp.add_apply] at hy_eq ⊢
          omega
        have hsub_supp : (m.support \ b.support) ∪ a.support ⊆ n.support := by
          intro y hy
          rw [hn_eq, Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.add_apply,
            hb_ind, indicatorFinsupp_apply]
          simp only [Finset.mem_union, Finset.mem_sdiff] at hy
          rcases hy with ⟨hym, hyB⟩ | hyA
          · have hym' : m y ≠ 0 := Finsupp.mem_support_iff.mp hym
            rw [ite_eq_right hyB]; omega
          · have hay' : a y ≠ 0 := Finsupp.mem_support_iff.mp hyA
            have hyB : y ∉ b.support := Finset.disjoint_left.mp hdisj hyA
            rw [ite_eq_right hyB]; omega
        have hdisj_sdiff_B : Disjoint (m.support \ (a.support ∪ b.support)) b.support :=
          Finset.disjoint_left.mpr fun y hy ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
            exact hy.2.2
        refine ⟨hm_not, hBm, ⟨?_, hdisj_sdiff_B, ?_⟩⟩
        · rw [mem_complexLink_iff]
          have hunion_eq : (m.support \ (a.support ∪ b.support)) ∪ a.support =
              (m.support \ b.support) ∪ a.support := by
            ext y; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          exact ⟨Finset.disjoint_left.mpr (fun y hy ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
              exact hy.2.1),
            hunion_eq ▸ Δ.lower hsub_supp hn_mem⟩
        · intro hFB
          have hmem := (mem_complexLink_iff.mp hFB).2
          have hsub_m :
              m.support ⊆ (m.support \ (a.support ∪ b.support)) ∪ b.support ∪ a.support := by
            intro y hy; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          exact hm_not (Δ.lower hsub_m hmem)
    | zero =>
      have hzero : (⟨0, Submodule.zero_mem _⟩ : stanleyReisnerIdeal K Δ.toSetLowerSet) = 0 := rfl
      rw [map_zero, hzero, map_zero]
    | add u v hu hv ihu ihv =>
      have hu' : u ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
        rw [hmono.eq_span_monomial]; exact hu
      have hv' : v ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
        rw [hmono.eq_span_monomial]; exact hv
      have huv : (⟨u + v, Submodule.add_mem _ hu' hv'⟩ :
          stanleyReisnerIdeal K Δ.toSetLowerSet) = ⟨u, hu'⟩ + ⟨v, hv'⟩ := rfl
      rw [map_add, huv, map_add, ihu hu', ihv hv']
    | smul r u hu ihu =>
      have hu' : u ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
        rw [hmono.eq_span_monomial]; exact hu
      have hru : (⟨r • u, Ideal.mul_mem_left _ r hu'⟩ :
          stanleyReisnerIdeal K Δ.toSetLowerSet) = r • ⟨u, hu'⟩ := rfl
      rw [hru, φ.1.map_smul, ← ihu hu']
      exact (cocycleKernelToIdealHom K Δ hdisj hb_ne hb01
        (toKer φ)).1.map_smul r ⟨u, hu'⟩

end IdealHomEquiv

end Papers.arxiv_2204_05777
