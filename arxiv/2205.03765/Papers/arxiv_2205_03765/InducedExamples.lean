module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Properties of symbolic powers of edge ideals of weighted oriented graphs", arXiv:2205.03765,
   https://arxiv.org/abs/2205.03765v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03765.InducedDigraphs

import Mathlib.Data.Fin.VecNotation

/-!
# Concrete Induced Weighted Oriented Path Examples and Counterexamples

Concrete weighted oriented path examples and counterexamples from Section 4, including
`\label{fig.2}`, the refutation of the literal subcover-uniqueness wording in
`\label{induced}` on `figTwoDigraph`, and the containment example `\label{fig.3}`.

## Main declarations

- `figTwoDigraph`, `figTwoWeight`, `figTwoSubset`, `isWeightedOrientedGraph_figTwo`,
  `isSource_induce_figTwo_three_and_not_isSource`, `assocSymbolicPow_two_ne_pow_induce_figTwo`,
  `assocSymbolicPow_two_eq_pow_figTwo`, `not_hasUniqueMaxStrongSubcover_figTwo`,
  `literal_subcover_uniqueness_figTwo_and_counterexample`, `figThreeWeight`, `figThreeSubset`,
  `figThreeCover`, `isWeightedOrientedGraph_figThree`,
  `isMaximalStrongVertexCover_figThreeCover`,
  `not_exists_isMaximalStrongVertexCover_subset_figThreeCover`, `figFourDigraph`, `figFourWeight`,
  `figFourSubset`, `isWeightedOrientedGraph_figFour`, `isSource_induce_figFour_imp`,
  `assocSymbolicPow_two_ne_pow_induce_figFour`, `assocSymbolicPow_two_eq_pow_figFour`.

## Source correspondence

Formalizes Section 4 examples and remarks (`\label{fig.2}`, and
the remark on `\label{induced}`) of Mousumi Mandal and Dipak Kumar Pradhan, *Properties of symbolic
powers of edge ideals of weighted oriented graphs*, `arXiv:2205.03765v1`.
-/

public section

namespace Papers.arxiv_2205_03765
/-! ### 2. Concrete induced path examples and counterexamples -/

section ConcreteExamples

private lemma fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  rcases x with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp

private lemma fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma mem_coverIrreducibleIdeal_two_elim {V : Type*} [Finite V] {R : Type*} [CommRing R]
    [IsDomain R] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    {C : Set V} (hC : IsStrongVertexCover D w C) {P : (V →₀ ℕ) → Prop}
    (hL1 : ∀ γ : V →₀ ℕ, ∀ x ∈ coverL1 D C, 1 ≤ γ x → P γ)
    (hL23 : ∀ γ : V →₀ ℕ, ∀ x ∈ coverL2 D C ∪ coverL3 D C, w x ≤ γ x → P γ) {β : V →₀ ℕ}
    (hβ : MvPolynomial.monomial β (1 : R) ∈
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) 2) :
    ∃ γ₁ γ₂ : V →₀ ℕ, P γ₁ ∧ P γ₂ ∧ γ₁ + γ₂ ≤ β := by
  obtain ⟨Cmax, hsub, hCmax⟩ := hC.exists_subset_isMaximalStrongVertexCover
  rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD 2] at hβ
  have hle_irr : coverSubIdeal R D w Cmax ≤ coverIrreducibleIdeal R D w C :=
    (coverSubIdeal_anti R D w hsub).trans
      (by rw [coverSubIdeal_def]; exact iInf₂_le_of_le C hC (iInf_le _ Set.Subset.rfl))
  have hmem := Ideal.pow_right_mono hle_irr 2 (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hβ Cmax) hCmax)
  rw [sq, ← MvPolynomial.mem_monomialUpperSet_iff,
    (isMonomialIdeal_coverIrreducibleIdeal R D w C).mem_monomialUpperSet_mul_iff
      (isMonomialIdeal_coverIrreducibleIdeal R D w C)] at hmem
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hmem
  have hp : ∀ {γ : V →₀ ℕ},
      γ ∈ MvPolynomial.monomialUpperSet (coverIrreducibleIdeal R D w C) → P γ := fun {γ} hγ ↦ by
    rw [MvPolynomial.mem_monomialUpperSet_iff, monomial_one_mem_coverIrreducibleIdeal_iff] at hγ
    exact hγ.elim (fun ⟨x, hx, h⟩ ↦ hL1 γ x hx h) (fun ⟨x, hx, h⟩ ↦ hL23 γ x hx h)
  exact ⟨γ₁, γ₂, hp hγ₁, hp hγ₂, hle⟩

private lemma mem_assocSymbolicPow_two_elim {V : Type*} [Finite V] {R : Type*} [CommRing R]
    [IsDomain R] {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w)
    {C : Set V} (hC : IsStrongVertexCover D w C) {P : (V →₀ ℕ) → Prop}
    (hmono : ∀ ⦃α₁ α₂ : V →₀ ℕ⦄, α₁ ≤ α₂ → P α₁ → P α₂)
    (hL1 : ∀ x ∈ coverL1 D C, P (Finsupp.single x 1))
    (hL2 : ∀ x ∈ coverL2 D C, P (Finsupp.single x (w x)))
    (hEdge : ∀ x y : V, D.Adj x y → P (MvPolynomial.weightedEdgeExponent w x y)) {β : V →₀ ℕ}
    (hβ : MvPolynomial.monomial β (1 : R) ∈
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) 2) :
    ∃ γ₁ γ₂ : V →₀ ℕ, P γ₁ ∧ P γ₂ ∧ γ₁ + γ₂ ≤ β := by
  classical
  obtain ⟨Cmax, hsub, hCmax⟩ := hC.exists_subset_isMaximalStrongVertexCover
  rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD 2] at hβ
  have hmem := Ideal.pow_right_mono (coverSubIdeal_anti R D w hsub) 2
    (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hβ Cmax) hCmax)
  rw [sq, ← MvPolynomial.mem_monomialUpperSet_iff,
    (isMonomialIdeal_coverSubIdeal R D w C).mem_monomialUpperSet_mul_iff
      (isMonomialIdeal_coverSubIdeal R D w C)] at hmem
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hmem
  have hgen : ∀ {γ : V →₀ ℕ}, γ ∈ MvPolynomial.monomialUpperSet (coverSubIdeal R D w C) → P γ := by
    intro γ hγ
    rw [MvPolynomial.mem_monomialUpperSet_iff,
      coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hC.isVertexCover] at hγ
    have hspan : Ideal.span (MvPolynomial.X '' coverL1 D C) ⊔
        Ideal.span {m : MvPolynomial V R | ∃ x ∈ coverL2 D C, m = MvPolynomial.X x ^ w x} ⊔
        Ideal.span {m : MvPolynomial V R | ∃ x y : V, D.Adj x y ∧
          x ∈ coverL2 D C ∪ coverL3 D C ∧ y ∈ coverL3 D C ∧
          m = MvPolynomial.X x * MvPolynomial.X y ^ w y} ≤
        Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' {α | P α}) := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Ideal.span_le]; rintro _ ⟨x, hx, rfl⟩
        exact Ideal.subset_span ⟨Finsupp.single x 1, hL1 x hx, rfl⟩
      · rw [Ideal.span_le]; rintro _ ⟨x, hx, rfl⟩
        exact Ideal.subset_span
          ⟨Finsupp.single x (w x), hL2 x hx, MvPolynomial.X_pow_eq_monomial.symm⟩
      · rw [Ideal.span_le]; rintro _ ⟨x, y, hxy, _, _, rfl⟩
        exact Ideal.subset_span ⟨MvPolynomial.weightedEdgeExponent w x y, hEdge x y hxy,
          (MvPolynomial.weightedEdgeMonomial_eq_monomial R w x y).symm.trans
            (MvPolynomial.weightedEdgeMonomial_def R w x y)⟩
    have hγ' := hspan hγ; rw [MvPolynomial.mem_ideal_span_monomial_image] at hγ'
    obtain ⟨α, hPα, hαγ⟩ := hγ' γ
      (by rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
          exact Finset.mem_singleton_self _)
    exact hmono hαγ hPα
  exact ⟨γ₁, γ₂, hgen hγ₁, hgen hγ₂, hle⟩

private lemma mem_weightedEdgeIdeal_sq_of_adj {V : Type*} {R : Type*} [CommSemiring R]
    {D : Digraph V} {w : V → ℕ} {u₁ v₁ u₂ v₂ : V} (h₁ : D.Adj u₁ v₁) (h₂ : D.Adj u₂ v₂)
    {β : V →₀ ℕ} (hle : MvPolynomial.weightedEdgeExponent w u₁ v₁ +
      MvPolynomial.weightedEdgeExponent w u₂ v₂ ≤ β) :
    MvPolynomial.monomial β (1 : R) ∈ MvPolynomial.weightedEdgeIdeal R D w ^ 2 := by
  have hm₁ := MvPolynomial.weightedEdgeMonomial_eq_monomial R w u₁ v₁ ▸
    MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w h₁
  have hm₂ := MvPolynomial.weightedEdgeMonomial_eq_monomial R w u₂ v₂ ▸
    MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w h₂
  have hprod := Ideal.mul_mem_mul hm₁ hm₂
  rw [← sq, MvPolynomial.monomial_mul_monomial, one_mul] at hprod
  exact MvPolynomial.monomial_one_mem_of_le hle hprod

/-- The 5-vertex oriented path `0 → 1 → 2 ← 3 ← 4` on `Fin 5`. -/
def figTwoDigraph : Digraph (Fin 5) := commonSinkPathOne 2 2

/-- Vertex weights `(1, 3, 1, 3, 1)` on `figTwoDigraph`. -/
def figTwoWeight : Fin 5 → ℕ := ![1, 3, 1, 3, 1]

/-- Prefix 4-vertex subset `{0, 1, 2, 3}` of `Fin 5`. -/
def figTwoSubset : Set (Fin 5) := {0, 1, 2, 3}

private lemma figTwoDigraph_adj (u v : Fin 5) :
    figTwoDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2) ∨ (u = 4 ∧ v = 3) := by
  rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;> simp [figTwoDigraph]

private lemma figTwoSubset_cases (u : figTwoSubset) :
    u = ⟨0, by simp [figTwoSubset]⟩ ∨ u = ⟨1, by simp [figTwoSubset]⟩ ∨
    u = ⟨2, by simp [figTwoSubset]⟩ ∨ u = ⟨3, by simp [figTwoSubset]⟩ := by
  rcases u with ⟨x, hx⟩
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> simp [figTwoSubset] at hx ⊢

/-- `(figTwoDigraph, figTwoWeight)` is a weighted oriented graph. -/
theorem isWeightedOrientedGraph_figTwo :
    IsWeightedOrientedGraph figTwoDigraph figTwoWeight := by
  rw [isWeightedOrientedGraph_iff]
  refine ⟨isOriented_commonSinkPathOne 2 2, fun v ↦ ?_, fun v hv ↦ ?_⟩
  · rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl
    exacts [rfl, False.elim (hv.not_adj 0 (by simp [figTwoDigraph_adj])),
      False.elim (hv.not_adj 1 (by simp [figTwoDigraph_adj])),
      False.elim (hv.not_adj 4 (by simp [figTwoDigraph_adj])), rfl]

/-- Vertex `3` (`x₄`) is a source of weight `1` in `figTwoDigraph.induce figTwoSubset`, while not a
source in `figTwoDigraph` where its weight is `3`. -/
theorem isSource_induce_figTwo_three_and_not_isSource :
    (figTwoDigraph.induce figTwoSubset).IsSource ⟨3, by simp [figTwoSubset]⟩ ∧
    inducedWeight figTwoDigraph figTwoWeight figTwoSubset ⟨3, by simp [figTwoSubset]⟩ = 1 ∧
    ¬ figTwoDigraph.IsSource 3 ∧ figTwoWeight 3 = 3 := by
  have hsrc : (figTwoDigraph.induce figTwoSubset).IsSource ⟨3, by simp [figTwoSubset]⟩ := by
    rw [Digraph.isSource_iff]; intro u hadj; rw [Digraph.induce_adj] at hadj
    rcases figTwoSubset_cases u with rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at hadj
  exact ⟨hsrc, inducedWeight_of_isSource hsrc,
    fun h ↦ h.not_adj 4 (by simp [figTwoDigraph_adj]), rfl⟩

/-- On the induced 4-vertex path `(figTwoDigraph.induce figTwoSubset, inducedWeight ...)`, the
second symbolic power strictly contains the second ordinary power over `ℚ`. -/
theorem assocSymbolicPow_two_ne_pow_induce_figTwo :
    assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal ℚ (figTwoDigraph.induce figTwoSubset)
          (inducedWeight figTwoDigraph figTwoWeight figTwoSubset)) 2 ≠
      MvPolynomial.weightedEdgeIdeal ℚ (figTwoDigraph.induce figTwoSubset)
        (inducedWeight figTwoDigraph figTwoWeight figTwoSubset) ^ 2 := by
  let D' := figTwoDigraph.induce figTwoSubset
  let w' := inducedWeight figTwoDigraph figTwoWeight figTwoSubset
  have hD' : IsWeightedOrientedGraph D' w' := isWeightedOrientedGraph_figTwo.induce figTwoSubset
  let t₀ : figTwoSubset := ⟨0, by simp [figTwoSubset]⟩
  let t₁ : figTwoSubset := ⟨1, by simp [figTwoSubset]⟩
  let t₂ : figTwoSubset := ⟨2, by simp [figTwoSubset]⟩
  let t₃ : figTwoSubset := ⟨3, by simp [figTwoSubset]⟩
  have h₀₁ : D'.Adj t₀ t₁ := by rw [Digraph.induce_adj]; simp [figTwoDigraph_adj, t₀, t₁]
  have h₁₂ : D'.Adj t₁ t₂ := by rw [Digraph.induce_adj]; simp [figTwoDigraph_adj, t₁, t₂]
  have h₃₂ : D'.Adj t₃ t₂ := by rw [Digraph.induce_adj]; simp [figTwoDigraph_adj, t₃, t₂]
  have hw'₁ : w' t₁ = 3 := inducedWeight_of_not_isSource fun hs ↦ hs.not_adj t₀ h₀₁
  have hw'₂ : w' t₂ = 1 := inducedWeight_of_not_isSource fun hs ↦ hs.not_adj t₁ h₁₂
  have ht₃_src : D'.IsSource t₃ := isSource_induce_figTwo_three_and_not_isSource.1
  let β : figTwoSubset →₀ ℕ := Finsupp.single t₀ 1 + Finsupp.single t₁ 3 + Finsupp.single t₂ 1
  have hβ0 : β t₀ = 1 := by simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide
  have hβ1 : β t₁ = 3 := by simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide
  have hβ2 : β t₂ = 1 := by simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide
  have hβ3 : β t₃ = 0 := by simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide
  have hβ_sym : MvPolynomial.monomial β (1 : ℚ) ∈
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal ℚ D' w') 2 := by
    rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover ℚ hD' 2,
      Ideal.mem_iInf]; intro Ct; rw [Ideal.mem_iInf]; intro hCtmax
    have hCt := hCtmax.isStrongVertexCover
    by_cases ht₂ : t₂ ∈ Ct
    · have ht₂_not_L3 : t₂ ∉ coverL3 D' Ct := fun ht₂₃ ↦ by
        have ht₃_L3 : t₃ ∈ coverL3 D' Ct := mem_coverL3_iff.mpr
          ⟨(mem_coverL3_iff.mp ht₂₃).2.2 t₃ h₃₂, fun y hy ↦ by
            rw [Digraph.induce_adj] at hy
            rcases figTwoSubset_cases y with rfl | rfl | rfl | rfl <;>
              simp [figTwoDigraph_adj, t₃] at hy; exact ht₂,
          fun y hy ↦ False.elim (ht₃_src.not_adj y hy)⟩
        obtain ⟨y, hy, _⟩ := isSVCSupported_iff.mp (hCt.isSVCSupported ht₃_L3)
        exact ht₃_src.not_adj y hy
      have hXt₂ : MvPolynomial.monomial (Finsupp.single t₂ 1) (1 : ℚ) ∈
          coverSubIdeal ℚ D' w' Ct := by
        rw [coverSubIdeal_eq_of_isVertexCover ℚ hD'.isLoopless hD'.one_le_weight hCt.isVertexCover]
        rcases (coverL1_union_coverL2_union_coverL3 D' Ct ▸ ht₂) with (h₁ | h₂) | h₃
        · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨t₂, h₁, rfl⟩))
        · exact Ideal.mem_sup_left (Ideal.mem_sup_right
            (Ideal.subset_span ⟨t₂, h₂, by rw [hw'₂, pow_one]; rfl⟩))
        · exact False.elim (ht₂_not_L3 h₃)
      have he₀₁ : MvPolynomial.monomial (MvPolynomial.weightedEdgeExponent w' t₀ t₁) (1 : ℚ) ∈
          coverSubIdeal ℚ D' w' Ct :=
        weightedEdgeIdeal_le_coverSubIdeal ℚ hD'.one_le_weight Ct
          (MvPolynomial.weightedEdgeMonomial_eq_monomial ℚ w' t₀ t₁ ▸
            MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal ℚ w' h₀₁)
      have hprod := Ideal.mul_mem_mul he₀₁ hXt₂
      rw [← sq, MvPolynomial.monomial_mul_monomial, one_mul] at hprod
      refine MvPolynomial.monomial_one_mem_of_le (fun z ↦ ?_) hprod
      rcases figTwoSubset_cases z with rfl | rfl | rfl | rfl <;>
        (simp only [β, MvPolynomial.weightedEdgeExponent_def, Finsupp.add_apply,
          Finsupp.single_apply, hw'₁]; decide)
    · have ht₁_L1 : t₁ ∈ coverL1 D' Ct :=
        mem_coverL1_iff.mpr ⟨(hCt.isVertexCover.mem_or_mem h₁₂).resolve_right ht₂, t₂, h₁₂, ht₂⟩
      have hXt₁ : MvPolynomial.monomial (Finsupp.single t₁ 1) (1 : ℚ) ∈
          coverSubIdeal ℚ D' w' Ct := by
        rw [coverSubIdeal_eq_of_isVertexCover ℚ hD'.isLoopless hD'.one_le_weight hCt.isVertexCover]
        exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨t₁, ht₁_L1, rfl⟩))
      have hprod := Ideal.mul_mem_mul hXt₁ hXt₁
      rw [← sq, MvPolynomial.monomial_mul_monomial, one_mul] at hprod
      refine MvPolynomial.monomial_one_mem_of_le (fun z ↦ ?_) hprod
      rcases figTwoSubset_cases z with rfl | rfl | rfl | rfl <;>
        (simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide)
  intro heq; rw [heq] at hβ_sym
  have hI' := MvPolynomial.isMonomialIdeal_weightedEdgeIdeal ℚ D' w'
  rw [sq, ← MvPolynomial.mem_monomialUpperSet_iff, hI'.mem_monomialUpperSet_mul_iff hI'] at hβ_sym
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hβ_sym
  have hex_arc : ∀ {γ : figTwoSubset →₀ ℕ},
      γ ∈ MvPolynomial.monomialUpperSet (MvPolynomial.weightedEdgeIdeal ℚ D' w') →
      (1 ≤ γ t₀ ∧ 3 ≤ γ t₁) ∨ (1 ≤ γ t₁ ∧ 1 ≤ γ t₂) ∨ (1 ≤ γ t₂ ∧ 1 ≤ γ t₃) := fun {γ} hγ ↦ by
    rw [MvPolynomial.mem_monomialUpperSet_iff, MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
      MvPolynomial.mem_ideal_span_monomial_image] at hγ
    obtain ⟨_, ⟨u, v, huv, rfl⟩, he⟩ := hγ γ
      (by classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
          exact Finset.mem_singleton_self _)
    have huvD := Digraph.induce_adj.mp huv
    rcases figTwoSubset_cases u with rfl | rfl | rfl | rfl <;>
      rcases figTwoSubset_cases v with rfl | rfl | rfl | rfl <;>
      simp [figTwoDigraph_adj] at huvD
    · exact .inl ⟨(MvPolynomial.weightedEdgeExponent_apply_left (by decide)).symm.trans_le (he t₀),
        hw'₁ ▸ (MvPolynomial.weightedEdgeExponent_apply_right (by decide)).symm.trans_le (he t₁)⟩
    · exact .inr (.inl ⟨(MvPolynomial.weightedEdgeExponent_apply_left (by decide)).symm.trans_le
        (he t₁), hw'₂ ▸ (MvPolynomial.weightedEdgeExponent_apply_right (by decide)).symm.trans_le
        (he t₂)⟩)
    · exact .inr (.inr ⟨hw'₂ ▸ (MvPolynomial.weightedEdgeExponent_apply_right
        (by decide)).symm.trans_le (he t₂),
        (MvPolynomial.weightedEdgeExponent_apply_left (by decide)).symm.trans_le (he t₃)⟩)
  have h₁ := hex_arc hγ₁; have h₂ := hex_arc hγ₂
  have b0 : γ₁ t₀ + γ₂ t₀ ≤ 1 := hβ0 ▸ hle t₀; have b1 : γ₁ t₁ + γ₂ t₁ ≤ 3 := hβ1 ▸ hle t₁
  have b2 : γ₁ t₂ + γ₂ t₂ ≤ 1 := hβ2 ▸ hle t₂; have b3 : γ₁ t₃ + γ₂ t₃ ≤ 0 := hβ3 ▸ hle t₃
  omega

private lemma isStrongVertexCover_figTwo_123 :
    IsStrongVertexCover figTwoDigraph figTwoWeight ({1, 2, 3} : Set (Fin 5)) := by
  rw [isStrongVertexCover_iff]
  refine ⟨isVertexCover_iff.mpr fun u v huv ↦ ?_, fun x hx ↦ ?_⟩
  · rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at huv ⊢
  · rw [mem_coverL3_iff] at hx
    rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at hx
    exact isSVCSupported_iff.mpr ⟨1, by simp [figTwoDigraph_adj],
      .inl (mem_coverL2_iff.mpr ⟨by simp, by simp [figTwoDigraph_adj],
        0, by simp [figTwoDigraph_adj], by simp⟩), by decide⟩

/-- On `(figTwoDigraph, figTwoWeight)`, the second symbolic power equals the second ordinary power
over `ℚ`. -/
theorem assocSymbolicPow_two_eq_pow_figTwo :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal ℚ figTwoDigraph figTwoWeight) 2 =
      MvPolynomial.weightedEdgeIdeal ℚ figTwoDigraph figTwoWeight ^ 2 := by
  have hD := isWeightedOrientedGraph_figTwo
  rw [(isMonomialIdeal_assocSymbolicPow_weightedEdgeIdeal ℚ hD 2).ext_iff
    ((MvPolynomial.isMonomialIdeal_weightedEdgeIdeal ℚ figTwoDigraph figTwoWeight).pow 2)]
  intro β; refine ⟨fun hβ ↦ ?_, fun hβ ↦ pow_le_assocSymbolicPow _ 2 hβ⟩
  have hstr_emp : ∀ {C : Set (Fin 5)}, IsVertexCover figTwoDigraph C →
      (∀ x : Fin 5, x ∉ coverL3 figTwoDigraph C) →
      IsStrongVertexCover figTwoDigraph figTwoWeight C :=
    fun hvc hL3 ↦ isStrongVertexCover_iff.mpr ⟨hvc, fun x hx ↦ False.elim (hL3 x hx)⟩
  have hC024 : IsStrongVertexCover figTwoDigraph figTwoWeight {0, 2, 4} := hstr_emp
    (isVertexCover_iff.mpr fun u v huv ↦ by
      rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at huv ⊢)
    (fun x hx ↦ by rw [mem_coverL3_iff] at hx; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
      <;> simp [figTwoDigraph_adj] at hx)
  have hC023 : IsStrongVertexCover figTwoDigraph figTwoWeight {0, 2, 3} := hstr_emp
    (isVertexCover_iff.mpr fun u v huv ↦ by
      rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at huv ⊢)
    (fun x hx ↦ by rw [mem_coverL3_iff] at hx; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
      <;> simp [figTwoDigraph_adj] at hx)
  have hC124 : IsStrongVertexCover figTwoDigraph figTwoWeight {1, 2, 4} := hstr_emp
    (isVertexCover_iff.mpr fun u v huv ↦ by
      rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at huv ⊢)
    (fun x hx ↦ by rw [mem_coverL3_iff] at hx; rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
      <;> simp [figTwoDigraph_adj] at hx)
  have hc1 : 2 ≤ β 0 + β 2 + β 4 := by
    obtain ⟨γ₁, γ₂, h₁, h₂, hle⟩ := mem_coverIrreducibleIdeal_two_elim hD hC024
      (P := fun γ ↦ 1 ≤ γ 0 + γ 2 + γ 4)
      (fun γ x hx h ↦ by
        have hm := coverL1_subset _ _ hx
        rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> simp at hm <;> omega)
      (fun γ x hx h ↦ by
        have hm : x ∈ ({0, 2, 4} : Set (Fin 5)) :=
          hx.elim (coverL2_subset _ _ ·) (coverL3_subset _ _ ·)
        rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
          simp [figTwoWeight] at hm h <;> omega) hβ
    have h0 := hle 0; have h2 := hle 2; have h4 := hle 4
    simp only [Finsupp.add_apply] at h0 h2 h4; omega
  have hc2 : 2 ≤ β 0 + β 2 ∨ (1 ≤ β 0 + β 2 ∧ 3 ≤ β 3) ∨ 6 ≤ β 3 := by
    obtain ⟨γ₁, γ₂, h₁, h₂, hle⟩ := mem_coverIrreducibleIdeal_two_elim hD hC023
      (P := fun γ ↦ 1 ≤ γ 0 + γ 2 ∨ 3 ≤ γ 3)
      (fun γ x hx h ↦ by
        rw [mem_coverL1_iff] at hx
        rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
          simp [figTwoDigraph_adj] at hx
        exact .inl (by omega))
      (fun γ x hx h ↦ by
        have hm : x ∈ ({0, 2, 3} : Set (Fin 5)) :=
          hx.elim (coverL2_subset _ _ ·) (coverL3_subset _ _ ·)
        rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
          simp [figTwoWeight] at hm h <;> omega) hβ
    have h0 := hle 0; have h2 := hle 2; have h3 := hle 3
    simp only [Finsupp.add_apply] at h0 h2 h3; omega
  have hc3 : 2 ≤ β 2 + β 4 ∨ (1 ≤ β 2 + β 4 ∧ 3 ≤ β 1) ∨ 6 ≤ β 1 := by
    obtain ⟨γ₁, γ₂, h₁, h₂, hle⟩ := mem_coverIrreducibleIdeal_two_elim hD hC124
      (P := fun γ ↦ 1 ≤ γ 2 + γ 4 ∨ 3 ≤ γ 1)
      (fun γ x hx h ↦ by
        rw [mem_coverL1_iff] at hx
        rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
          simp [figTwoDigraph_adj] at hx
        exact .inl (by omega))
      (fun γ x hx h ↦ by
        have hm : x ∈ ({1, 2, 4} : Set (Fin 5)) :=
          hx.elim (coverL2_subset _ _ ·) (coverL3_subset _ _ ·)
        rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
          simp [figTwoWeight] at hm h <;> omega) hβ
    have h1 := hle 1; have h2 := hle 2; have h4 := hle 4
    simp only [Finsupp.add_apply] at h1 h2 h4; omega
  obtain ⟨γ₁, γ₂, h₁, h₂, hle4⟩ := mem_assocSymbolicPow_two_elim hD isStrongVertexCover_figTwo_123
    (P := fun γ ↦ 3 ≤ γ 1 ∨ 3 ≤ γ 3 ∨ (1 ≤ γ 1 ∧ 1 ≤ γ 2) ∨ (1 ≤ γ 2 ∧ 1 ≤ γ 3))
    (fun α₁ α₂ h hp ↦ by have := h 1; have := h 2; have := h 3; omega)
    (fun x hx ↦ by
      rw [mem_coverL1_iff] at hx
      rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at hx)
    (fun x hx ↦ by
      rw [mem_coverL2_iff] at hx
      rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [figTwoDigraph_adj, figTwoWeight] at hx ⊢)
    (fun x y hxy ↦ by
      rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
        simp [figTwoDigraph_adj] at hxy <;>
        simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight]) hβ
  have l1 : γ₁ 1 + γ₂ 1 ≤ β 1 := hle4 1; have l2 : γ₁ 2 + γ₂ 2 ≤ β 2 := hle4 2
  have l3 : γ₁ 3 + γ₂ 3 ≤ β 3 := hle4 3
  have hmk : ∀ {u₁ v₁ u₂ v₂ : Fin 5}, figTwoDigraph.Adj u₁ v₁ → figTwoDigraph.Adj u₂ v₂ →
      (∀ i : Fin 5, (MvPolynomial.weightedEdgeExponent figTwoWeight u₁ v₁ +
        MvPolynomial.weightedEdgeExponent figTwoWeight u₂ v₂) i ≤ β i) →
      MvPolynomial.monomial β (1 : ℚ) ∈
        MvPolynomial.weightedEdgeIdeal ℚ figTwoDigraph figTwoWeight ^ 2 :=
    fun ha₁ ha₂ h ↦ mem_weightedEdgeIdeal_sq_of_adj ha₁ ha₂ h
  have h01 : figTwoDigraph.Adj 0 1 := by simp [figTwoDigraph_adj]
  have h12 : figTwoDigraph.Adj 1 2 := by simp [figTwoDigraph_adj]
  have h32 : figTwoDigraph.Adj 3 2 := by simp [figTwoDigraph_adj]
  have h43 : figTwoDigraph.Adj 4 3 := by simp [figTwoDigraph_adj]
  by_cases hb22 : 2 ≤ β 2
  · by_cases hb12 : 2 ≤ β 1
    · exact hmk h12 h12 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
        simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
    · by_cases hb11 : 1 ≤ β 1
      · exact hmk h12 h32 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
          simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
      · exact hmk h32 h32 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
          simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
  · by_cases hb21 : 1 ≤ β 2
    · by_cases hb0 : 1 ≤ β 0
      · by_cases hb14 : 4 ≤ β 1
        · exact hmk h01 h12 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
            simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
        · by_cases hb13 : 3 ≤ β 1
          · exact hmk h01 h32 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
              simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
          · by_cases hb34 : 4 ≤ β 3
            · exact hmk h32 h43 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
                simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
            · exact hmk h12 h43 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
                simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
      · by_cases hb34 : 4 ≤ β 3
        · exact hmk h32 h43 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
            simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
        · exact hmk h12 h43 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
            simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
    · by_cases hb13 : 3 ≤ β 1
      · by_cases hb33 : 3 ≤ β 3
        · by_cases hb01 : 1 ≤ β 0
          · by_cases hb41 : 1 ≤ β 4
            · exact hmk h01 h43 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
                simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
            · exact hmk h01 h01 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
                simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
          · exact hmk h43 h43 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
              simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
        · exact hmk h01 h01 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
            simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega
      · exact hmk h43 h43 fun i ↦ by rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
          simp [MvPolynomial.weightedEdgeExponent_def, figTwoWeight] <;> omega

private lemma eq_of_isStrongVertexCover_induce_figTwo {C₁ C₂ : Set figTwoSubset}
    (h₁ : IsStrongVertexCover (figTwoDigraph.induce figTwoSubset)
      (inducedWeight figTwoDigraph figTwoWeight figTwoSubset) C₁)
    (h₂ : IsStrongVertexCover (figTwoDigraph.induce figTwoSubset)
      (inducedWeight figTwoDigraph figTwoWeight figTwoSubset) C₂)
    (hsub : C₁ ⊆ C₂) : C₁ = C₂ := by
  let D' := figTwoDigraph.induce figTwoSubset
  let t₀ : figTwoSubset := ⟨0, by simp [figTwoSubset]⟩
  let t₁ : figTwoSubset := ⟨1, by simp [figTwoSubset]⟩
  let t₂ : figTwoSubset := ⟨2, by simp [figTwoSubset]⟩
  let t₃ : figTwoSubset := ⟨3, by simp [figTwoSubset]⟩
  have h₀₁ : D'.Adj t₀ t₁ := by rw [Digraph.induce_adj]; simp [figTwoDigraph_adj, t₀, t₁]
  have h₃₂ : D'.Adj t₃ t₂ := by rw [Digraph.induce_adj]; simp [figTwoDigraph_adj, t₃, t₂]
  have hsrc₀ : D'.IsSource t₀ := by
    rw [Digraph.isSource_iff]; intro u hadj; rw [Digraph.induce_adj] at hadj
    rcases figTwoSubset_cases u with rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj, t₀] at hadj
  have hsrc₃ : D'.IsSource t₃ := isSource_induce_figTwo_three_and_not_isSource.1
  have hnot_01 : ¬ (t₀ ∈ C₂ ∧ t₁ ∈ C₂) := fun ⟨h0, h1⟩ ↦ by
    have h0L3 : t₀ ∈ coverL3 D' C₂ := mem_coverL3_iff.mpr ⟨h0, fun y hy ↦ by
      rw [Digraph.induce_adj] at hy
      rcases figTwoSubset_cases y with rfl | rfl | rfl | rfl <;>
        simp [figTwoDigraph_adj, t₀] at hy; exact h1, fun y hy ↦ False.elim (hsrc₀.not_adj y hy)⟩
    obtain ⟨y, hy, _⟩ := isSVCSupported_iff.mp (h₂.isSVCSupported h0L3); exact hsrc₀.not_adj y hy
  have hnot_23 : ¬ (t₂ ∈ C₂ ∧ t₃ ∈ C₂) := fun ⟨h2, h3⟩ ↦ by
    have h3L3 : t₃ ∈ coverL3 D' C₂ := mem_coverL3_iff.mpr ⟨h3, fun y hy ↦ by
      rw [Digraph.induce_adj] at hy
      rcases figTwoSubset_cases y with rfl | rfl | rfl | rfl <;>
        simp [figTwoDigraph_adj, t₃] at hy; exact h2, fun y hy ↦ False.elim (hsrc₃.not_adj y hy)⟩
    obtain ⟨y, hy, _⟩ := isSVCSupported_iff.mp (h₂.isSVCSupported h3L3); exact hsrc₃.not_adj y hy
  refine Set.Subset.antisymm hsub fun z hz ↦ ?_
  rcases figTwoSubset_cases z with rfl | rfl | rfl | rfl
  · exact (h₁.isVertexCover.mem_or_mem h₀₁).resolve_right fun ht₁ ↦ hnot_01 ⟨hz, hsub ht₁⟩
  · by_cases ht₀ : t₀ ∈ C₁
    · exact False.elim (hnot_01 ⟨hsub ht₀, hz⟩)
    · exact (h₁.isVertexCover.mem_or_mem h₀₁).resolve_left ht₀
  · exact (h₁.isVertexCover.mem_or_mem h₃₂).resolve_left fun ht₃ ↦ hnot_23 ⟨hz, hsub ht₃⟩
  · exact (h₁.isVertexCover.mem_or_mem h₃₂).resolve_right fun ht₂ ↦ hnot_23 ⟨hsub ht₂, hz⟩

/-- `HasUniqueMaxStrongSubcover` fails on `(figTwoDigraph, figTwoWeight, figTwoSubset)`: the maximal
strong cover `{1, 2, 3}` contains both incomparable strong covers `{1, 2}` and `{1, 3}` of the
induced subdigraph. -/
theorem not_hasUniqueMaxStrongSubcover_figTwo :
    ¬ HasUniqueMaxStrongSubcover figTwoDigraph figTwoWeight figTwoSubset := by
  intro huniq
  have h123_max : IsMaximalStrongVertexCover figTwoDigraph figTwoWeight {1, 2, 3} := by
    rw [isMaximalStrongVertexCover_iff]
    refine ⟨isStrongVertexCover_figTwo_123, fun C' hC' hsub z hz ↦ ?_⟩
    rcases fin5_cases z with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h0L3 : (0 : Fin 5) ∈ coverL3 figTwoDigraph C' := mem_coverL3_iff.mpr
        ⟨hz, fun y hy ↦ by rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
            simp [figTwoDigraph_adj] at hy; exact hsub (by simp),
          fun y hy ↦ by rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
            simp [figTwoDigraph_adj] at hy⟩
      obtain ⟨y, hy, _⟩ := isSVCSupported_iff.mp (hC'.isSVCSupported h0L3)
      rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at hy
    · simp
    · simp
    · simp
    · exfalso
      have h4L3 : (4 : Fin 5) ∈ coverL3 figTwoDigraph C' := mem_coverL3_iff.mpr
        ⟨hz, fun y hy ↦ by rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
            simp [figTwoDigraph_adj] at hy; exact hsub (by simp),
          fun y hy ↦ by rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
            simp [figTwoDigraph_adj] at hy⟩
      obtain ⟨y, hy, _⟩ := isSVCSupported_iff.mp (hC'.isSVCSupported h4L3)
      rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at hy
  obtain ⟨C₀, _, hC₀str, hC₀max⟩ := hasUniqueMaxStrongSubcover_iff.mp huniq h123_max
  let D' := figTwoDigraph.induce figTwoSubset
  let w' := inducedWeight figTwoDigraph figTwoWeight figTwoSubset
  let t₀ : figTwoSubset := ⟨0, by simp [figTwoSubset]⟩
  let t₁ : figTwoSubset := ⟨1, by simp [figTwoSubset]⟩
  let t₂ : figTwoSubset := ⟨2, by simp [figTwoSubset]⟩
  let t₃ : figTwoSubset := ⟨3, by simp [figTwoSubset]⟩
  have h12_str : IsStrongVertexCover D' w' {t₁, t₂} := isStrongVertexCover_iff.mpr
    ⟨isVertexCover_iff.mpr fun u v huv ↦ by
      rw [Digraph.induce_adj] at huv
      rcases figTwoSubset_cases u with rfl | rfl | rfl | rfl <;>
        rcases figTwoSubset_cases v with rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at huv
      exacts [.inr (.inl rfl), .inl (.inl rfl), .inr (.inr rfl)],
    fun x hx ↦ by
      rw [mem_coverL3_iff] at hx; rcases figTwoSubset_cases x with rfl | rfl | rfl | rfl
      · rcases hx.1 with h | h <;> exact absurd (congrArg Subtype.val h) (by decide)
      · rcases hx.2.2 t₀ (by rw [Digraph.induce_adj]; simp [figTwoDigraph_adj, t₀]) with h | h <;>
          exact absurd (congrArg Subtype.val h) (by decide)
      · rcases hx.2.2 t₃ (by rw [Digraph.induce_adj]; simp [figTwoDigraph_adj, t₃]) with h | h <;>
          exact absurd (congrArg Subtype.val h) (by decide)
      · rcases hx.1 with h | h <;> exact absurd (congrArg Subtype.val h) (by decide)⟩
  have h13_str : IsStrongVertexCover D' w' {t₁, t₃} := isStrongVertexCover_iff.mpr
    ⟨isVertexCover_iff.mpr fun u v huv ↦ by
      rw [Digraph.induce_adj] at huv
      rcases figTwoSubset_cases u with rfl | rfl | rfl | rfl <;>
        rcases figTwoSubset_cases v with rfl | rfl | rfl | rfl <;> simp [figTwoDigraph_adj] at huv
      exacts [.inr (.inl rfl), .inl (.inl rfl), .inl (.inr rfl)],
    fun x hx ↦ by
      rw [mem_coverL3_iff] at hx; rcases figTwoSubset_cases x with rfl | rfl | rfl | rfl
      · rcases hx.1 with h | h <;> exact absurd (congrArg Subtype.val h) (by decide)
      · rcases hx.2.1 t₂ (by rw [Digraph.induce_adj]; simp [figTwoDigraph_adj, t₂]) with h | h <;>
          exact absurd (congrArg Subtype.val h) (by decide)
      · rcases hx.1 with h | h <;> exact absurd (congrArg Subtype.val h) (by decide)
      · rcases hx.2.1 t₂ (by rw [Digraph.induce_adj]; simp [figTwoDigraph_adj, t₂]) with h | h <;>
          exact absurd (congrArg Subtype.val h) (by decide)⟩
  have h12_sub := hC₀max h12_str (by rintro _ (rfl | rfl) <;> simp [t₁, t₂])
  have h13_sub := hC₀max h13_str (by rintro _ (rfl | rfl) <;> simp [t₁, t₃])
  have heq := (eq_of_isStrongVertexCover_induce_figTwo h12_str hC₀str h12_sub).trans
    (eq_of_isStrongVertexCover_induce_figTwo h13_str hC₀str h13_sub).symm
  have ht₃_in : t₃ ∈ ({t₁, t₂} : Set figTwoSubset) := heq.symm ▸ Set.mem_insert_of_mem t₁ rfl
  rcases ht₃_in with h | h <;> exact absurd (congrArg Subtype.val h) (by decide)

/-- Counterexample refuting the literal quantifier phrasing in the induced-subdigraph theorem: on
`(figTwoDigraph, figTwoWeight, figTwoSubset)`, every strong vertex cover `C₁ ⊆ Subtype.val ⁻¹' C`
of `(D', w')` is contained in at most one globally maximal strong vertex cover `Ct ⊆ Subtype.val ⁻¹'
C` of `(D', w')`, yet `assocSymbolicPow I' 2 ≠ I' ^ 2` while `assocSymbolicPow I 2 = I ^ 2`. -/
theorem literal_subcover_uniqueness_figTwo_and_counterexample :
    IsWeightedOrientedGraph figTwoDigraph figTwoWeight ∧
    (∀ C : Set (Fin 5), IsMaximalStrongVertexCover figTwoDigraph figTwoWeight C →
      ∀ C₁ : Set figTwoSubset,
        IsStrongVertexCover (figTwoDigraph.induce figTwoSubset)
          (inducedWeight figTwoDigraph figTwoWeight figTwoSubset) C₁ →
        C₁ ⊆ Subtype.val ⁻¹' C →
        {Ct : Set figTwoSubset |
          IsMaximalStrongVertexCover (figTwoDigraph.induce figTwoSubset)
            (inducedWeight figTwoDigraph figTwoWeight figTwoSubset) Ct ∧
          Ct ⊆ Subtype.val ⁻¹' C ∧ C₁ ⊆ Ct}.Subsingleton) ∧
    assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal ℚ (figTwoDigraph.induce figTwoSubset)
          (inducedWeight figTwoDigraph figTwoWeight figTwoSubset)) 2 ≠
      MvPolynomial.weightedEdgeIdeal ℚ (figTwoDigraph.induce figTwoSubset)
        (inducedWeight figTwoDigraph figTwoWeight figTwoSubset) ^ 2 ∧
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal ℚ figTwoDigraph figTwoWeight) 2 =
      MvPolynomial.weightedEdgeIdeal ℚ figTwoDigraph figTwoWeight ^ 2 :=
  ⟨isWeightedOrientedGraph_figTwo, fun _ _ _ hC₁ _ _ h₁ _ h₂ ↦
    (eq_of_isStrongVertexCover_induce_figTwo hC₁ h₁.1.isStrongVertexCover h₁.2.2).symm.trans
      (eq_of_isStrongVertexCover_induce_figTwo hC₁ h₂.1.isStrongVertexCover h₂.2.2),
    assocSymbolicPow_two_ne_pow_induce_figTwo, assocSymbolicPow_two_eq_pow_figTwo⟩

/-- Vertex weights `(1, 7, 1, 1, 1, 1)` on `Digraph.orientedPath 6`. -/
def figThreeWeight : Fin 6 → ℕ := ![1, 7, 1, 1, 1, 1]

/-- Prefix 3-vertex subset `{0, 1, 2}` of `Fin 6`. -/
def figThreeSubset : Set (Fin 6) := {0, 1, 2}

/-- Vertex cover `{1, 3, 4}` (`{x₂, x₄, x₅}`) of `Digraph.orientedPath 6`. -/
def figThreeCover : Set (Fin 6) := {1, 3, 4}

private lemma figThreeSubset_cases (u : figThreeSubset) :
    u = ⟨0, by simp [figThreeSubset]⟩ ∨ u = ⟨1, by simp [figThreeSubset]⟩ ∨
    u = ⟨2, by simp [figThreeSubset]⟩ := by
  rcases u with ⟨x, hx⟩
  rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [figThreeSubset] at hx ⊢

/-- `(Digraph.orientedPath 6, figThreeWeight)` is a weighted oriented graph. -/
theorem isWeightedOrientedGraph_figThree :
    IsWeightedOrientedGraph (Digraph.orientedPath 6) figThreeWeight := by
  rw [isWeightedOrientedGraph_iff]
  refine ⟨Digraph.isOriented_orientedPath 6, fun v ↦ ?_, fun v hv ↦ ?_⟩
  · rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [Digraph.isSource_orientedPath_succ_iff] at hv; subst hv; rfl

/-- `figThreeCover = {1, 3, 4}` is a maximal strong vertex cover of
`(Digraph.orientedPath 6, figThreeWeight)`. -/
theorem isMaximalStrongVertexCover_figThreeCover :
    IsMaximalStrongVertexCover (Digraph.orientedPath 6) figThreeWeight figThreeCover := by
  have hstr : IsStrongVertexCover (Digraph.orientedPath 6) figThreeWeight figThreeCover :=
    isStrongVertexCover_iff.mpr ⟨isVertexCover_iff.mpr fun u v huv ↦ by
        rw [Digraph.orientedPath_adj] at huv
        rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [figThreeCover] at huv ⊢,
      fun x hx ↦ by
        rw [mem_coverL3_iff] at hx
        rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hx.1 (by simp [figThreeCover])
        · exact absurd (hx.2.2 0 ((Digraph.orientedPath_adj 6 _ _).mpr rfl))
            (by simp [figThreeCover])
        · exact absurd hx.1 (by simp [figThreeCover])
        · exact absurd (hx.2.2 2 ((Digraph.orientedPath_adj 6 _ _).mpr rfl))
            (by simp [figThreeCover])
        · exact absurd (hx.2.1 5 ((Digraph.orientedPath_adj 6 _ _).mpr rfl))
            (by simp [figThreeCover])
        · exact absurd hx.1 (by simp [figThreeCover])⟩
  rw [isMaximalStrongVertexCover_iff]
  refine ⟨hstr, fun C' hC' hsub ↦ ?_⟩
  have h0_not : (0 : Fin 6) ∉ C' := fun h0 ↦ by
    have h0L3 : (0 : Fin 6) ∈ coverL3 (Digraph.orientedPath 6) C' := mem_coverL3_iff.mpr
      ⟨h0, fun y hy ↦ by
          rw [Digraph.orientedPath_adj] at hy
          exact (Fin.ext (by omega) : y = 1) ▸ hsub (by simp [figThreeCover]),
        fun y hy ↦ by rw [Digraph.orientedPath_adj] at hy; omega⟩
    obtain ⟨y, hy, _⟩ := isSVCSupported_iff.mp (hC'.isSVCSupported h0L3)
    rw [Digraph.orientedPath_adj] at hy; omega
  have h5_not : (5 : Fin 6) ∉ C' := fun h5 ↦ by
    have h5L3 : (5 : Fin 6) ∈ coverL3 (Digraph.orientedPath 6) C' := mem_coverL3_iff.mpr
      ⟨h5, fun y hy ↦ by rw [Digraph.orientedPath_adj] at hy; have := y.isLt; omega,
        fun y hy ↦ by
          rw [Digraph.orientedPath_adj] at hy
          exact (Fin.ext (by omega) : y = 4) ▸ hsub (by simp [figThreeCover])⟩
    obtain ⟨y, hy, _, hwy⟩ := isSVCSupported_iff.mp (hC'.isSVCSupported h5L3)
    rw [Digraph.orientedPath_adj] at hy
    have hy4 : y = 4 := Fin.ext (by omega); subst hy4; simp [figThreeWeight] at hwy
  have h2_not : (2 : Fin 6) ∉ C' := fun h2 ↦ by
    have h3L3 : (3 : Fin 6) ∈ coverL3 (Digraph.orientedPath 6) C' := mem_coverL3_iff.mpr
      ⟨hsub (by simp [figThreeCover]),
        fun y hy ↦ by
          rw [Digraph.orientedPath_adj] at hy
          exact (Fin.ext (by omega) : y = 4) ▸ hsub (by simp [figThreeCover]),
        fun y hy ↦ by rw [Digraph.orientedPath_adj] at hy; exact (Fin.ext (by omega) : y = 2) ▸ h2⟩
    obtain ⟨y, hy, _, hwy⟩ := isSVCSupported_iff.mp (hC'.isSVCSupported h3L3)
    rw [Digraph.orientedPath_adj] at hy
    have hy2 : y = 2 := Fin.ext (by omega); subst hy2; simp [figThreeWeight] at hwy
  intro z hz; rcases fin6_cases z with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [False.elim (h0_not hz), by simp [figThreeCover], False.elim (h2_not hz),
    by simp [figThreeCover], by simp [figThreeCover], False.elim (h5_not hz)]

/-- `Subtype.val ⁻¹' figThreeCover` contains no maximal strong vertex cover of the induced 3-vertex
path `(Digraph.orientedPath 6).induce figThreeSubset`. -/
theorem not_exists_isMaximalStrongVertexCover_subset_figThreeCover :
    ¬ ∃ Ct : Set figThreeSubset,
      IsMaximalStrongVertexCover ((Digraph.orientedPath 6).induce figThreeSubset)
        (inducedWeight (Digraph.orientedPath 6) figThreeWeight figThreeSubset) Ct ∧
      Ct ⊆ Subtype.val ⁻¹' figThreeCover := by
  rintro ⟨Ct, hCt, hsub⟩
  let D' := (Digraph.orientedPath 6).induce figThreeSubset
  let w' := inducedWeight (Digraph.orientedPath 6) figThreeWeight figThreeSubset
  let s₀ : figThreeSubset := ⟨0, by simp [figThreeSubset]⟩
  let s₁ : figThreeSubset := ⟨1, by simp [figThreeSubset]⟩
  let s₂ : figThreeSubset := ⟨2, by simp [figThreeSubset]⟩
  have h₀₁ : D'.Adj s₀ s₁ := by rw [Digraph.induce_adj]; simp [s₀, s₁]
  have h₁₂ : D'.Adj s₁ s₂ := by rw [Digraph.induce_adj]; simp [s₁, s₂]
  have hw'₁ : w' s₁ = 7 := inducedWeight_of_not_isSource fun hs ↦ hs.not_adj s₀ h₀₁
  have h12_str : IsStrongVertexCover D' w' {s₁, s₂} := isStrongVertexCover_iff.mpr
    ⟨isVertexCover_iff.mpr fun u v huv ↦ by
      rw [Digraph.induce_adj] at huv
      rcases figThreeSubset_cases u with rfl | rfl | rfl <;>
        rcases figThreeSubset_cases v with rfl | rfl | rfl <;>
        simp [Digraph.orientedPath_adj] at huv
      exacts [.inr (.inl rfl), .inl (.inl rfl)],
    fun x hx ↦ by
      rcases figThreeSubset_cases x with rfl | rfl | rfl
      · rcases coverL3_subset D' _ hx with h | h <;>
          exact absurd (congrArg Subtype.val h) (by decide)
      · rcases (mem_coverL3_iff.mp hx).2.2 s₀ h₀₁ with h | h <;>
          exact absurd (congrArg Subtype.val h) (by decide)
      · refine isSVCSupported_iff.mpr ⟨s₁, h₁₂, .inl (mem_coverL2_iff.mpr ⟨.inl rfl, fun y hy ↦ ?_,
          s₀, h₀₁, fun h ↦ ?_⟩), by omega⟩
        · rw [Digraph.induce_adj] at hy
          rcases figThreeSubset_cases y with rfl | rfl | rfl <;>
            simp [Digraph.orientedPath_adj, s₁] at hy; exact .inr rfl
        · rcases h with h | h <;> exact absurd (congrArg Subtype.val h) (by decide)⟩
  have hCt_le : Ct ⊆ {s₁, s₂} := fun z hz ↦ by
    have hzC := hsub hz
    rcases figThreeSubset_cases z with rfl | rfl | rfl <;> simp [figThreeCover] at hzC
    exact .inl rfl
  have hs₂_C : (2 : Fin 6) ∈ figThreeCover :=
    hsub (hCt.subset_of_subset h12_str hCt_le (.inr rfl))
  simp [figThreeCover] at hs₂_C

/-- The 6-vertex oriented path `0 → 1 → 2 → 3 ← 4 ← 5` on `Fin 6`. -/
def figFourDigraph : Digraph (Fin 6) := commonSinkPathOne 3 2

/-- Vertex weights `(1, 2, 1, 2, 2, 1)` on `figFourDigraph`. -/
def figFourWeight : Fin 6 → ℕ := ![1, 2, 1, 2, 2, 1]

/-- Prefix 4-vertex subset `{0, 1, 2, 3}` of `Fin 6`. -/
def figFourSubset : Set (Fin 6) := {0, 1, 2, 3}

private lemma figFourDigraph_adj (u v : Fin 6) :
    figFourDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 4 ∧ v = 3) ∨ (u = 5 ∧ v = 4) := by
  rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [figFourDigraph]

private lemma figFourSubset_cases (u : figFourSubset) :
    u = ⟨0, by simp [figFourSubset]⟩ ∨ u = ⟨1, by simp [figFourSubset]⟩ ∨
    u = ⟨2, by simp [figFourSubset]⟩ ∨ u = ⟨3, by simp [figFourSubset]⟩ := by
  rcases u with ⟨x, hx⟩
  rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [figFourSubset] at hx ⊢

/-- `(figFourDigraph, figFourWeight)` is a weighted oriented graph. -/
theorem isWeightedOrientedGraph_figFour :
    IsWeightedOrientedGraph figFourDigraph figFourWeight := by
  rw [isWeightedOrientedGraph_iff]
  refine ⟨isOriented_commonSinkPathOne 3 2, fun v ↦ ?_, fun v hv ↦ ?_⟩
  · rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, False.elim (hv.not_adj 0 (by simp [figFourDigraph_adj])),
      False.elim (hv.not_adj 1 (by simp [figFourDigraph_adj])),
      False.elim (hv.not_adj 2 (by simp [figFourDigraph_adj])),
      False.elim (hv.not_adj 5 (by simp [figFourDigraph_adj])), rfl]

/-- Every source vertex of `figFourDigraph.induce figFourSubset` is also a source vertex of
`figFourDigraph`. -/
theorem isSource_induce_figFour_imp (u : figFourSubset)
    (hu : (figFourDigraph.induce figFourSubset).IsSource u) :
    figFourDigraph.IsSource u.1 := by
  rcases figFourSubset_cases u with rfl | rfl | rfl | rfl
  · intro z hz; simp [figFourDigraph_adj] at hz
  · exact False.elim (hu.not_adj ⟨0, by simp [figFourSubset]⟩
      (Digraph.induce_adj.mpr (by simp [figFourDigraph_adj])))
  · exact False.elim (hu.not_adj ⟨1, by simp [figFourSubset]⟩
      (Digraph.induce_adj.mpr (by simp [figFourDigraph_adj])))
  · exact False.elim (hu.not_adj ⟨2, by simp [figFourSubset]⟩
      (Digraph.induce_adj.mpr (by simp [figFourDigraph_adj])))

/-- On the induced 4-vertex path `(figFourDigraph.induce figFourSubset, inducedWeight ...)`, the
second symbolic power strictly contains the second ordinary power over `ℚ`. -/
theorem assocSymbolicPow_two_ne_pow_induce_figFour :
    assocSymbolicPow
        (MvPolynomial.weightedEdgeIdeal ℚ (figFourDigraph.induce figFourSubset)
          (inducedWeight figFourDigraph figFourWeight figFourSubset)) 2 ≠
      MvPolynomial.weightedEdgeIdeal ℚ (figFourDigraph.induce figFourSubset)
        (inducedWeight figFourDigraph figFourWeight figFourSubset) ^ 2 := by
  let D' := figFourDigraph.induce figFourSubset
  let w' := inducedWeight figFourDigraph figFourWeight figFourSubset
  have hD' : IsWeightedOrientedGraph D' w' := isWeightedOrientedGraph_figFour.induce figFourSubset
  let t₀ : figFourSubset := ⟨0, by simp [figFourSubset]⟩
  let t₁ : figFourSubset := ⟨1, by simp [figFourSubset]⟩
  let t₂ : figFourSubset := ⟨2, by simp [figFourSubset]⟩
  let t₃ : figFourSubset := ⟨3, by simp [figFourSubset]⟩
  have h₀₁ : D'.Adj t₀ t₁ := Digraph.induce_adj.mpr (by simp [figFourDigraph_adj, t₀, t₁])
  have h₁₂ : D'.Adj t₁ t₂ := Digraph.induce_adj.mpr (by simp [figFourDigraph_adj, t₁, t₂])
  have h₂₃ : D'.Adj t₂ t₃ := Digraph.induce_adj.mpr (by simp [figFourDigraph_adj, t₂, t₃])
  have hsrc₀ : D'.IsSource t₀ := fun u hu ↦ by
    rw [Digraph.induce_adj] at hu
    rcases figFourSubset_cases u with rfl | rfl | rfl | rfl <;> simp [figFourDigraph_adj, t₀] at hu
  have hw'₁ : w' t₁ = 2 := inducedWeight_of_not_isSource fun hs ↦ hs.not_adj t₀ h₀₁
  have hw'₂ : w' t₂ = 1 := inducedWeight_of_not_isSource fun hs ↦ hs.not_adj t₁ h₁₂
  have hw'₃ : w' t₃ = 2 := inducedWeight_of_not_isSource fun hs ↦ hs.not_adj t₂ h₂₃
  let β : figFourSubset →₀ ℕ := Finsupp.single t₀ 1 + Finsupp.single t₁ 2 + Finsupp.single t₂ 1
  have hβ0 : β t₀ = 1 := by simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide
  have hβ1 : β t₁ = 2 := by simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide
  have hβ2 : β t₂ = 1 := by simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide
  have hβ3 : β t₃ = 0 := by simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide
  have hβ_sym : MvPolynomial.monomial β (1 : ℚ) ∈
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal ℚ D' w') 2 := by
    rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover ℚ hD' 2,
      Ideal.mem_iInf]; intro Ct; rw [Ideal.mem_iInf]; intro hCtmax
    have hCt := hCtmax.isStrongVertexCover
    have hJ : ∀ {α₁ α₂ : figFourSubset →₀ ℕ},
        MvPolynomial.monomial α₁ (1 : ℚ) ∈ coverSubIdeal ℚ D' w' Ct →
        MvPolynomial.monomial α₂ (1 : ℚ) ∈ coverSubIdeal ℚ D' w' Ct →
        α₁ + α₂ ≤ β →
        MvPolynomial.monomial β (1 : ℚ) ∈ coverSubIdeal ℚ D' w' Ct ^ 2 := by
      intro α₁ α₂ h₁ h₂ hle
      have hprod := Ideal.mul_mem_mul h₁ h₂
      rw [← sq, MvPolynomial.monomial_mul_monomial, one_mul] at hprod
      exact MvPolynomial.monomial_one_mem_of_le hle hprod
    have hL1 : ∀ {x : figFourSubset}, x ∈ coverL1 D' Ct →
        MvPolynomial.monomial (Finsupp.single x 1) (1 : ℚ) ∈ coverSubIdeal ℚ D' w' Ct := by
      intro x hx
      rw [coverSubIdeal_eq_of_isVertexCover ℚ hD'.isLoopless hD'.one_le_weight hCt.isVertexCover]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨x, hx, rfl⟩))
    have hL2 : ∀ {x : figFourSubset}, x ∈ coverL2 D' Ct →
        MvPolynomial.monomial (Finsupp.single x (w' x)) (1 : ℚ) ∈ coverSubIdeal ℚ D' w' Ct := by
      intro x hx
      rw [coverSubIdeal_eq_of_isVertexCover ℚ hD'.isLoopless hD'.one_le_weight hCt.isVertexCover]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right
        (Ideal.subset_span ⟨x, hx, MvPolynomial.X_pow_eq_monomial.symm⟩))
    by_cases ht₁ : t₁ ∈ Ct
    · by_cases ht₀ : t₀ ∈ Ct
      · exfalso
        have ht₀_L3 : t₀ ∈ coverL3 D' Ct := mem_coverL3_iff.mpr ⟨ht₀, fun y hy ↦ by
          rw [Digraph.induce_adj] at hy
          rcases figFourSubset_cases y with rfl | rfl | rfl | rfl <;>
            simp [figFourDigraph_adj, t₀] at hy; exact ht₁,
              fun y hy ↦ False.elim (hsrc₀.not_adj y hy)⟩
        obtain ⟨y, hy, _⟩ := isSVCSupported_iff.mp (hCt.isSVCSupported ht₀_L3)
        exact hsrc₀.not_adj y hy
      · by_cases ht₂ : t₂ ∈ Ct
        · have ht₃ : t₃ ∉ Ct := fun ht₃C ↦ by
            have ht₃_L3 : t₃ ∈ coverL3 D' Ct := mem_coverL3_iff.mpr ⟨ht₃C, fun y hy ↦ by
              rw [Digraph.induce_adj] at hy
              rcases figFourSubset_cases y with rfl | rfl | rfl | rfl <;>
                simp [figFourDigraph_adj, t₃] at hy, fun y hy ↦ by
              rw [Digraph.induce_adj] at hy
              rcases figFourSubset_cases y with rfl | rfl | rfl | rfl <;>
                simp [figFourDigraph_adj, t₃] at hy; exact ht₂⟩
            obtain ⟨y, hy, _, hwy⟩ := isSVCSupported_iff.mp (hCt.isSVCSupported ht₃_L3)
            have hy2 : y = t₂ := by
              rw [Digraph.induce_adj] at hy
              rcases figFourSubset_cases y with rfl | rfl | rfl | rfl <;>
                simp [figFourDigraph_adj, t₃] at hy; rfl
            rw [hy2, hw'₂] at hwy; omega
          have ht₁_L2 : t₁ ∈ coverL2 D' Ct := mem_coverL2_iff.mpr ⟨ht₁, fun y hy ↦ by
            rw [Digraph.induce_adj] at hy
            rcases figFourSubset_cases y with rfl | rfl | rfl | rfl <;>
              simp [figFourDigraph_adj, t₁] at hy; exact ht₂, t₀, h₀₁, ht₀⟩
          have ht₂_L1 : t₂ ∈ coverL1 D' Ct := mem_coverL1_iff.mpr ⟨ht₂, t₃, h₂₃, ht₃⟩
          have h1 := hL2 ht₁_L2; rw [hw'₁] at h1
          refine hJ h1 (hL1 ht₂_L1) fun z ↦ ?_
          rcases figFourSubset_cases z with rfl | rfl | rfl | rfl <;>
            (simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide)
        · have ht₁_L1 : t₁ ∈ coverL1 D' Ct := mem_coverL1_iff.mpr ⟨ht₁, t₂, h₁₂, ht₂⟩
          refine hJ (hL1 ht₁_L1) (hL1 ht₁_L1) fun z ↦ ?_
          rcases figFourSubset_cases z with rfl | rfl | rfl | rfl <;>
            (simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide)
    · have ht₀ : t₀ ∈ Ct := (hCt.isVertexCover.mem_or_mem h₀₁).resolve_right ht₁
      have ht₂ : t₂ ∈ Ct := (hCt.isVertexCover.mem_or_mem h₁₂).resolve_left ht₁
      have ht₀_L1 : t₀ ∈ coverL1 D' Ct := mem_coverL1_iff.mpr ⟨ht₀, t₁, h₀₁, ht₁⟩
      by_cases ht₃ : t₃ ∈ Ct
      · have ht₂_L2 : t₂ ∈ coverL2 D' Ct := mem_coverL2_iff.mpr ⟨ht₂, fun y hy ↦ by
          rw [Digraph.induce_adj] at hy
          rcases figFourSubset_cases y with rfl | rfl | rfl | rfl <;>
            simp [figFourDigraph_adj, t₂] at hy; exact ht₃, t₁, h₁₂, ht₁⟩
        have h2 := hL2 ht₂_L2; rw [hw'₂] at h2
        refine hJ (hL1 ht₀_L1) h2 fun z ↦ ?_
        rcases figFourSubset_cases z with rfl | rfl | rfl | rfl <;>
          (simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide)
      · have ht₂_L1 : t₂ ∈ coverL1 D' Ct := mem_coverL1_iff.mpr ⟨ht₂, t₃, h₂₃, ht₃⟩
        refine hJ (hL1 ht₀_L1) (hL1 ht₂_L1) fun z ↦ ?_
        rcases figFourSubset_cases z with rfl | rfl | rfl | rfl <;>
          (simp only [β, Finsupp.add_apply, Finsupp.single_apply]; decide)
  intro heq; rw [heq] at hβ_sym
  have hI' := MvPolynomial.isMonomialIdeal_weightedEdgeIdeal ℚ D' w'
  rw [sq, ← MvPolynomial.mem_monomialUpperSet_iff, hI'.mem_monomialUpperSet_mul_iff hI'] at hβ_sym
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hle⟩ := hβ_sym
  have hex_arc : ∀ {γ : figFourSubset →₀ ℕ},
      γ ∈ MvPolynomial.monomialUpperSet (MvPolynomial.weightedEdgeIdeal ℚ D' w') →
      (1 ≤ γ t₀ ∧ 2 ≤ γ t₁) ∨ (1 ≤ γ t₁ ∧ 1 ≤ γ t₂) ∨ (1 ≤ γ t₂ ∧ 2 ≤ γ t₃) := fun {γ} hγ ↦ by
    rw [MvPolynomial.mem_monomialUpperSet_iff, MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
      MvPolynomial.mem_ideal_span_monomial_image] at hγ
    obtain ⟨_, ⟨u, v, huv, rfl⟩, he⟩ := hγ γ
      (by classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
          exact Finset.mem_singleton_self _)
    have huvD := Digraph.induce_adj.mp huv
    rcases figFourSubset_cases u with rfl | rfl | rfl | rfl <;>
      rcases figFourSubset_cases v with rfl | rfl | rfl | rfl <;>
      simp [figFourDigraph_adj] at huvD
    · exact .inl ⟨(MvPolynomial.weightedEdgeExponent_apply_left (by decide)).symm.trans_le (he t₀),
        hw'₁ ▸ (MvPolynomial.weightedEdgeExponent_apply_right (by decide)).symm.trans_le (he t₁)⟩
    · exact .inr (.inl ⟨(MvPolynomial.weightedEdgeExponent_apply_left (by decide)).symm.trans_le
        (he t₁), hw'₂ ▸ (MvPolynomial.weightedEdgeExponent_apply_right (by decide)).symm.trans_le
        (he t₂)⟩)
    · exact .inr (.inr ⟨(MvPolynomial.weightedEdgeExponent_apply_left (by decide)).symm.trans_le
        (he t₂), hw'₃ ▸ (MvPolynomial.weightedEdgeExponent_apply_right (by decide)).symm.trans_le
        (he t₃)⟩)
  have h₁ := hex_arc hγ₁; have h₂ := hex_arc hγ₂
  have b0 : γ₁ t₀ + γ₂ t₀ ≤ 1 := hβ0 ▸ hle t₀; have b1 : γ₁ t₁ + γ₂ t₁ ≤ 2 := hβ1 ▸ hle t₁
  have b2 : γ₁ t₂ + γ₂ t₂ ≤ 1 := hβ2 ▸ hle t₂; have b3 : γ₁ t₃ + γ₂ t₃ ≤ 0 := hβ3 ▸ hle t₃
  omega

private lemma figFour_hA {x0 x2 x3 x4 y0 y2 y3 y4 b0 b2 b3 b4 : ℕ}
    (s0 : x0 + y0 ≤ b0) (s2 : x2 + y2 ≤ b2) (s3 : x3 + y3 ≤ b3) (s4 : x4 + y4 ≤ b4)
    (hx : 1 ≤ x0 ∨ 1 ≤ x2 ∨ 2 ≤ x4 ∨ (1 ≤ x4 ∧ 2 ≤ x3))
    (hy : 1 ≤ y0 ∨ 1 ≤ y2 ∨ 2 ≤ y4 ∨ (1 ≤ y4 ∧ 2 ≤ y3)) :
    2 ≤ b0 + b2 ∨ (1 ≤ b0 + b2 ∧ 2 ≤ b4) ∨ (1 ≤ b0 + b2 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨
      4 ≤ b4 ∨ (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3) := by
  rcases hx with h₁ | h₁ | h₁ | ⟨h₁, h₁'⟩ <;>
    rcases hy with h₂ | h₂ | h₂ | ⟨h₂, h₂'⟩ <;>
    omega

private lemma figFour_hB {x1 x2 x3 x5 y1 y2 y3 y5 b1 b2 b3 b5 : ℕ}
    (s1 : x1 + y1 ≤ b1) (s2 : x2 + y2 ≤ b2) (s3 : x3 + y3 ≤ b3) (s5 : x5 + y5 ≤ b5)
    (hx : 1 ≤ x5 ∨ 2 ≤ x1 ∨ 2 ≤ x3 ∨ (1 ≤ x1 ∧ 1 ≤ x2))
    (hy : 1 ≤ y5 ∨ 2 ≤ y1 ∨ 2 ≤ y3 ∨ (1 ≤ y1 ∧ 1 ≤ y2)) :
    2 ≤ b5 ∨ (1 ≤ b5 ∧ 2 ≤ b1) ∨ (1 ≤ b5 ∧ 2 ≤ b3) ∨
      (1 ≤ b5 ∧ 1 ≤ b1 ∧ 1 ≤ b2) ∨ 4 ≤ b1 ∨ (2 ≤ b1 ∧ 2 ≤ b3) ∨
      (3 ≤ b1 ∧ 1 ≤ b2) ∨ 4 ≤ b3 ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨
      (2 ≤ b1 ∧ 2 ≤ b2) := by
  rcases hx with h₁ | h₁ | h₁ | ⟨h₁, h₁'⟩ <;>
    rcases hy with h₂ | h₂ | h₂ | ⟨h₂, h₂'⟩ <;>
    omega

private lemma figFour_hC {x1 x2 x3 x4 y1 y2 y3 y4 b1 b2 b3 b4 : ℕ}
    (s1 : x1 + y1 ≤ b1) (s2 : x2 + y2 ≤ b2) (s3 : x3 + y3 ≤ b3) (s4 : x4 + y4 ≤ b4)
    (hx : 2 ≤ x1 ∨ 2 ≤ x4 ∨ (1 ≤ x1 ∧ 1 ≤ x2) ∨ (1 ≤ x2 ∧ 2 ≤ x3) ∨ (1 ≤ x4 ∧ 2 ≤ x3))
    (hy : 2 ≤ y1 ∨ 2 ≤ y4 ∨ (1 ≤ y1 ∧ 1 ≤ y2) ∨ (1 ≤ y2 ∧ 2 ≤ y3) ∨ (1 ≤ y4 ∧ 2 ≤ y3)) :
    4 ≤ b1 ∨ (2 ≤ b1 ∧ 2 ≤ b4) ∨ (3 ≤ b1 ∧ 1 ≤ b2) ∨
      (2 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨ (2 ≤ b1 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨ 4 ≤ b4 ∨
      (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b4) ∨ (1 ≤ b2 ∧ 2 ≤ b3 ∧ 2 ≤ b4) ∨
      (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3) ∨ (2 ≤ b1 ∧ 2 ≤ b2) ∨
      (1 ≤ b1 ∧ 2 ≤ b2 ∧ 2 ≤ b3) ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨
      (2 ≤ b2 ∧ 4 ≤ b3) ∨ (1 ≤ b2 ∧ 1 ≤ b4 ∧ 4 ≤ b3) := by
  rcases hx with h₁ | h₁ | ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;>
    rcases hy with h₂ | h₂ | ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ <;>
    omega

private lemma figFour_hC_1 {b1 b2 b3 b4 : ℕ}
    (hC : 4 ≤ b1 ∨ (2 ≤ b1 ∧ 2 ≤ b4) ∨ (3 ≤ b1 ∧ 1 ≤ b2) ∨
      (2 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨ (2 ≤ b1 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨ 4 ≤ b4 ∨
      (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b4) ∨ (1 ≤ b2 ∧ 2 ≤ b3 ∧ 2 ≤ b4) ∨
      (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3) ∨ (2 ≤ b1 ∧ 2 ≤ b2) ∨
      (1 ≤ b1 ∧ 2 ≤ b2 ∧ 2 ≤ b3) ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨
      (2 ≤ b2 ∧ 4 ≤ b3) ∨ (1 ≤ b2 ∧ 1 ≤ b4 ∧ 4 ≤ b3))
    (h1 : ¬ 3 ≤ b1) (h3 : ¬ 2 ≤ b3) : (2 ≤ b1 ∧ 2 ≤ b2) ∨ 2 ≤ b4 := by
  rcases hC with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private lemma figFour_hC_2 {b1 b2 b3 b4 : ℕ}
    (hC : 4 ≤ b1 ∨ (2 ≤ b1 ∧ 2 ≤ b4) ∨ (3 ≤ b1 ∧ 1 ≤ b2) ∨
      (2 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨ (2 ≤ b1 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨ 4 ≤ b4 ∨
      (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b4) ∨ (1 ≤ b2 ∧ 2 ≤ b3 ∧ 2 ≤ b4) ∨
      (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3) ∨ (2 ≤ b1 ∧ 2 ≤ b2) ∨
      (1 ≤ b1 ∧ 2 ≤ b2 ∧ 2 ≤ b3) ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨
      (2 ≤ b2 ∧ 4 ≤ b3) ∨ (1 ≤ b2 ∧ 1 ≤ b4 ∧ 4 ≤ b3))
    (h1 : ¬ 1 ≤ b1) (h3 : ¬ 2 ≤ b3) : 4 ≤ b4 := by
  rcases hC with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private lemma figFour_hC_3 {b1 b2 b3 b4 : ℕ}
    (hC : 4 ≤ b1 ∨ (2 ≤ b1 ∧ 2 ≤ b4) ∨ (3 ≤ b1 ∧ 1 ≤ b2) ∨
      (2 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨ (2 ≤ b1 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨ 4 ≤ b4 ∨
      (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b4) ∨ (1 ≤ b2 ∧ 2 ≤ b3 ∧ 2 ≤ b4) ∨
      (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3) ∨ (2 ≤ b1 ∧ 2 ≤ b2) ∨
      (1 ≤ b1 ∧ 2 ≤ b2 ∧ 2 ≤ b3) ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨
      (2 ≤ b2 ∧ 4 ≤ b3) ∨ (1 ≤ b2 ∧ 1 ≤ b4 ∧ 4 ≤ b3))
    (h1 : ¬ 1 ≤ b1) (h3 : ¬ 4 ≤ b3) : 2 ≤ b4 := by
  rcases hC with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private lemma figFour_hC_4 {b1 b2 b3 b4 : ℕ}
    (hC : 4 ≤ b1 ∨ (2 ≤ b1 ∧ 2 ≤ b4) ∨ (3 ≤ b1 ∧ 1 ≤ b2) ∨
      (2 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨ (2 ≤ b1 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨ 4 ≤ b4 ∨
      (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b4) ∨ (1 ≤ b2 ∧ 2 ≤ b3 ∧ 2 ≤ b4) ∨
      (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3) ∨ (2 ≤ b1 ∧ 2 ≤ b2) ∨
      (1 ≤ b1 ∧ 2 ≤ b2 ∧ 2 ≤ b3) ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨
      (2 ≤ b2 ∧ 4 ≤ b3) ∨ (1 ≤ b2 ∧ 1 ≤ b4 ∧ 4 ≤ b3))
    (h2 : b2 = 1) (h1 : ¬ 2 ≤ b1) : 1 ≤ b4 := by
  rcases hC with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private lemma figFour_hC_5 {b1 b2 b3 b4 : ℕ}
    (hC : 4 ≤ b1 ∨ (2 ≤ b1 ∧ 2 ≤ b4) ∨ (3 ≤ b1 ∧ 1 ≤ b2) ∨
      (2 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨ (2 ≤ b1 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨ 4 ≤ b4 ∨
      (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b4) ∨ (1 ≤ b2 ∧ 2 ≤ b3 ∧ 2 ≤ b4) ∨
      (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3) ∨ (2 ≤ b1 ∧ 2 ≤ b2) ∨
      (1 ≤ b1 ∧ 2 ≤ b2 ∧ 2 ≤ b3) ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨
      (2 ≤ b2 ∧ 4 ≤ b3) ∨ (1 ≤ b2 ∧ 1 ≤ b4 ∧ 4 ≤ b3))
    (h2 : b2 = 0) (h1 : ¬ 4 ≤ b1) : 2 ≤ b4 ∨ (1 ≤ b4 ∧ 2 ≤ b3) := by
  rcases hC with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private lemma figFour_hC_6 {b1 b2 b3 b4 : ℕ}
    (hC : 4 ≤ b1 ∨ (2 ≤ b1 ∧ 2 ≤ b4) ∨ (3 ≤ b1 ∧ 1 ≤ b2) ∨
      (2 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨ (2 ≤ b1 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨ 4 ≤ b4 ∨
      (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b4) ∨ (1 ≤ b2 ∧ 2 ≤ b3 ∧ 2 ≤ b4) ∨
      (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3) ∨ (2 ≤ b1 ∧ 2 ≤ b2) ∨
      (1 ≤ b1 ∧ 2 ≤ b2 ∧ 2 ≤ b3) ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨
      (2 ≤ b2 ∧ 4 ≤ b3) ∨ (1 ≤ b2 ∧ 1 ≤ b4 ∧ 4 ≤ b3))
    (h2 : b2 = 0) (h1 : ¬ 2 ≤ b1) : 2 ≤ b4 ∧ (¬ 4 ≤ b3 → 3 ≤ b4) ∧ (¬ 2 ≤ b3 → 4 ≤ b4) := by
  rcases hC with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private lemma figFour_exists_edge_pair {b0 b1 b2 b3 b4 b5 : ℕ}
    (h0235 : 2 ≤ b0 + b2 + b5 ∨ (1 ≤ b0 + b2 + b5 ∧ 2 ≤ b3) ∨ 4 ≤ b3)
    (hA : 2 ≤ b0 + b2 ∨ (1 ≤ b0 + b2 ∧ 2 ≤ b4) ∨ (1 ≤ b0 + b2 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨
      4 ≤ b4 ∨ (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3))
    (hB : 2 ≤ b5 ∨ (1 ≤ b5 ∧ 2 ≤ b1) ∨ (1 ≤ b5 ∧ 2 ≤ b3) ∨
      (1 ≤ b5 ∧ 1 ≤ b1 ∧ 1 ≤ b2) ∨ 4 ≤ b1 ∨ (2 ≤ b1 ∧ 2 ≤ b3) ∨
      (3 ≤ b1 ∧ 1 ≤ b2) ∨ 4 ≤ b3 ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨
      (2 ≤ b1 ∧ 2 ≤ b2))
    (hC : 4 ≤ b1 ∨ (2 ≤ b1 ∧ 2 ≤ b4) ∨ (3 ≤ b1 ∧ 1 ≤ b2) ∨
      (2 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨ (2 ≤ b1 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨ 4 ≤ b4 ∨
      (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b4) ∨ (1 ≤ b2 ∧ 2 ≤ b3 ∧ 2 ≤ b4) ∨
      (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3) ∨ (2 ≤ b1 ∧ 2 ≤ b2) ∨
      (1 ≤ b1 ∧ 2 ≤ b2 ∧ 2 ≤ b3) ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b4 ∧ 2 ≤ b3) ∨
      (2 ≤ b2 ∧ 4 ≤ b3) ∨ (1 ≤ b2 ∧ 1 ≤ b4 ∧ 4 ≤ b3)) :
    (2 ≤ b0 ∧ 4 ≤ b1) ∨
    (1 ≤ b0 ∧ 3 ≤ b1 ∧ 1 ≤ b2) ∨
    (1 ≤ b0 ∧ 2 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨
    (1 ≤ b0 ∧ 2 ≤ b1 ∧ 2 ≤ b3 ∧ 1 ≤ b4) ∨
    (1 ≤ b0 ∧ 2 ≤ b1 ∧ 2 ≤ b4 ∧ 1 ≤ b5) ∨
    (2 ≤ b1 ∧ 2 ≤ b2) ∨
    (1 ≤ b1 ∧ 2 ≤ b2 ∧ 2 ≤ b3) ∨
    (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3 ∧ 1 ≤ b4) ∨
    (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b4 ∧ 1 ≤ b5) ∨
    (2 ≤ b2 ∧ 4 ≤ b3) ∨
    (1 ≤ b2 ∧ 4 ≤ b3 ∧ 1 ≤ b4) ∨
    (1 ≤ b2 ∧ 2 ≤ b3 ∧ 2 ≤ b4 ∧ 1 ≤ b5) ∨
    (4 ≤ b3 ∧ 2 ≤ b4) ∨
    (2 ≤ b3 ∧ 3 ≤ b4 ∧ 1 ≤ b5) ∨
    (4 ≤ b4 ∧ 2 ≤ b5) := by
  have h0_1 : b0 + b2 = 0 → (¬ 4 ≤ b3 → 1 ≤ b5) ∧ (¬ 2 ≤ b3 → 2 ≤ b5) := by
    rcases h0235 with h | h | h <;> omega
  have h0_2 : b0 + b2 = 1 → (¬ 2 ≤ b3 → 1 ≤ b5) ∧ (b5 = 0 → 2 ≤ b3) := by
    rcases h0235 with h | h | h <;> omega
  have hA_1 : b0 + b2 = 0 → 4 ≤ b4 ∨ (3 ≤ b4 ∧ 2 ≤ b3) ∨ (2 ≤ b4 ∧ 4 ≤ b3) := by
    rcases hA with h | h | h | h | h | h <;> omega
  have hA_2 : b0 + b2 = 1 → 2 ≤ b4 ∨ (1 ≤ b4 ∧ 2 ≤ b3) := by
    rcases hA with h | h | h | h | h | h <;> omega
  have hB_1a : ¬ 2 ≤ b1 → ¬ 2 ≤ b3 → 1 ≤ b5 ∧ (¬ 1 ≤ b1 → 2 ≤ b5) := by
    rcases hB with h | h | h | h | h | h | h | h | h | h <;> omega
  have hB_1b : ¬ 2 ≤ b2 → ¬ 3 ≤ b1 → ¬ 2 ≤ b3 → 1 ≤ b5 := by
    rcases hB with h | h | h | h | h | h | h | h | h | h <;> omega
  have hB_2 : ¬ 1 ≤ b1 → ¬ 4 ≤ b3 → 1 ≤ b5 := by
    rcases hB with h | h | h | h | h | h | h | h | h | h <;> omega
  have hB_3 : b2 = 0 → ¬ 4 ≤ b1 → b5 = 0 → 2 ≤ b3 := by
    rcases hB with h | h | h | h | h | h | h | h | h | h <;> omega
  have hB_4 : b2 = 0 → ¬ 2 ≤ b1 → ¬ 4 ≤ b3 → 1 ≤ b5 := by
    rcases hB with h | h | h | h | h | h | h | h | h | h <;> omega
  have hB_5 : b2 = 0 → ¬ 2 ≤ b1 → ¬ 2 ≤ b3 → 2 ≤ b5 := by
    rcases hB with h | h | h | h | h | h | h | h | h | h <;> omega
  clear h0235 hA hB
  let P :=
    (2 ≤ b0 ∧ 4 ≤ b1) ∨ (1 ≤ b0 ∧ 3 ≤ b1 ∧ 1 ≤ b2) ∨
    (1 ≤ b0 ∧ 2 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3) ∨ (1 ≤ b0 ∧ 2 ≤ b1 ∧ 2 ≤ b3 ∧ 1 ≤ b4) ∨
    (1 ≤ b0 ∧ 2 ≤ b1 ∧ 2 ≤ b4 ∧ 1 ≤ b5) ∨ (2 ≤ b1 ∧ 2 ≤ b2) ∨
    (1 ≤ b1 ∧ 2 ≤ b2 ∧ 2 ≤ b3) ∨ (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b3 ∧ 1 ≤ b4) ∨
    (1 ≤ b1 ∧ 1 ≤ b2 ∧ 2 ≤ b4 ∧ 1 ≤ b5) ∨ (2 ≤ b2 ∧ 4 ≤ b3) ∨
    (1 ≤ b2 ∧ 4 ≤ b3 ∧ 1 ≤ b4) ∨ (1 ≤ b2 ∧ 2 ≤ b3 ∧ 2 ≤ b4 ∧ 1 ≤ b5) ∨
    (4 ≤ b3 ∧ 2 ≤ b4) ∨ (2 ≤ b3 ∧ 3 ≤ b4 ∧ 1 ≤ b5) ∨ (4 ≤ b4 ∧ 2 ≤ b5)
  have c0 : 2 ≤ b0 → 4 ≤ b1 → P := fun h0 h1 ↦ .inl ⟨h0, h1⟩
  have c1 : 1 ≤ b0 → 3 ≤ b1 → 1 ≤ b2 → P := fun h0 h1 h2 ↦ .inr (.inl ⟨h0, h1, h2⟩)
  have c2 : 1 ≤ b0 → 2 ≤ b1 → 1 ≤ b2 → 2 ≤ b3 → P :=
    fun h0 h1 h2 h3 ↦ .inr (.inr (.inl ⟨h0, h1, h2, h3⟩))
  have c3 : 1 ≤ b0 → 2 ≤ b1 → 2 ≤ b3 → 1 ≤ b4 → P :=
    fun h0 h1 h3 h4 ↦ .inr (.inr (.inr (.inl ⟨h0, h1, h3, h4⟩)))
  have c4 : 1 ≤ b0 → 2 ≤ b1 → 2 ≤ b4 → 1 ≤ b5 → P :=
    fun h0 h1 h4 h5 ↦ .inr (.inr (.inr (.inr (.inl ⟨h0, h1, h4, h5⟩))))
  have c5 : 2 ≤ b1 → 2 ≤ b2 → P :=
    fun h1 h2 ↦ .inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2⟩)))))
  have c6 : 1 ≤ b1 → 2 ≤ b2 → 2 ≤ b3 → P :=
    fun h1 h2 h3 ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3⟩))))))
  have c7 : 1 ≤ b1 → 1 ≤ b2 → 2 ≤ b3 → 1 ≤ b4 → P :=
    fun h1 h2 h3 h4 ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3, h4⟩)))))))
  have c8 : 1 ≤ b1 → 1 ≤ b2 → 2 ≤ b4 → 1 ≤ b5 → P :=
    fun h1 h2 h4 h5 ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2, h4, h5⟩))))))))
  have c9 : 2 ≤ b2 → 4 ≤ b3 → P :=
    fun h2 h3 ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h2, h3⟩)))))))))
  have c10 : 1 ≤ b2 → 4 ≤ b3 → 1 ≤ b4 → P := fun h2 h3 h4 ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h2, h3, h4⟩))))))))))
  have c11 : 1 ≤ b2 → 2 ≤ b3 → 2 ≤ b4 → 1 ≤ b5 → P := fun h2 h3 h4 h5 ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h2, h3, h4,
      h5⟩)))))))))))
  have c12 : 4 ≤ b3 → 2 ≤ b4 → P := fun h3 h4 ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h3,
      h4⟩))))))))))))
  have c13 : 2 ≤ b3 → 3 ≤ b4 → 1 ≤ b5 → P := fun h3 h4 h5 ↦ .inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h3, h4, h5⟩)))))))))))))
  have c14 : 4 ≤ b4 → 2 ≤ b5 → P := fun h4 h5 ↦ .inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h4, h5⟩)))))))))))))
  by_cases hb22 : 2 ≤ b2
  · by_cases hb12 : 2 ≤ b1
    · exact c5 hb12 hb22
    · by_cases hb11 : 1 ≤ b1
      · by_cases hb32 : 2 ≤ b3
        · exact c6 hb11 hb22 hb32
        · rcases figFour_hC_1 hC (by omega) hb32 with ⟨h1, h2⟩ | hb42
          · exact c5 h1 h2
          · exact c8 hb11 (by omega) hb42 (hB_1a hb12 hb32).1
      · by_cases hb34 : 4 ≤ b3
        · exact c9 hb22 hb34
        · by_cases hb32 : 2 ≤ b3
          · exact c11 (by omega) hb32 (figFour_hC_3 hC hb11 hb34) (hB_2 hb11 hb34)
          · exact c14 (figFour_hC_2 hC hb11 hb32) ((hB_1a hb12 hb32).2 hb11)
  · by_cases hb21 : 1 ≤ b2
    · by_cases hb13 : 3 ≤ b1
      · by_cases hb01 : 1 ≤ b0
        · exact c1 hb01 hb13 hb21
        · rcases hA_2 (by omega) with hb42 | ⟨hb41, hb32⟩
          · by_cases hb32 : 2 ≤ b3
            · exact c7 (by omega) hb21 hb32 (by omega)
            · exact c8 (by omega) hb21 hb42 ((h0_2 (by omega)).1 hb32)
          · exact c7 (by omega) hb21 hb32 hb41
      · by_cases hb12 : 2 ≤ b1
        · by_cases hb01 : 1 ≤ b0
          · by_cases hb32 : 2 ≤ b3
            · exact c2 hb01 hb12 hb21 hb32
            · rcases figFour_hC_1 hC hb13 hb32 with ⟨h1, h2⟩ | hb42
              · exact c5 h1 h2
              · exact c8 (by omega) hb21 hb42 (hB_1b hb22 hb13 hb32)
          · rcases hA_2 (by omega) with hb42 | ⟨hb41, hb32⟩
            · by_cases hb32 : 2 ≤ b3
              · exact c7 (by omega) hb21 hb32 (by omega)
              · exact c8 (by omega) hb21 hb42 ((h0_2 (by omega)).1 hb32)
            · exact c7 (by omega) hb21 hb32 hb41
        · by_cases hb11 : 1 ≤ b1
          · by_cases hb32 : 2 ≤ b3
            · exact c7 hb11 hb21 hb32 (figFour_hC_4 hC (by omega) hb12)
            · rcases figFour_hC_1 hC hb13 hb32 with ⟨h1, h2⟩ | hb42
              · exact c5 h1 h2
              · exact c8 hb11 hb21 hb42 (hB_1a hb12 hb32).1
          · by_cases hb34 : 4 ≤ b3
            · exact c10 hb21 hb34 (figFour_hC_4 hC (by omega) hb12)
            · by_cases hb32 : 2 ≤ b3
              · exact c11 hb21 hb32 (figFour_hC_3 hC hb11 hb34) (hB_2 hb11 hb34)
              · exact c14 (figFour_hC_2 hC hb11 hb32) ((hB_1a hb12 hb32).2 hb11)
    · by_cases hb14 : 4 ≤ b1
      · by_cases hb02 : 2 ≤ b0
        · exact c0 hb02 hb14
        · by_cases hb01 : 1 ≤ b0
          · rcases hA_2 (by omega) with hb42 | ⟨hb41, hb32⟩
            · by_cases hb51 : 1 ≤ b5
              · exact c4 hb01 (by omega) hb42 hb51
              · exact c3 hb01 (by omega) ((h0_2 (by omega)).2 (by omega)) (by omega)
            · exact c3 hb01 (by omega) hb32 hb41
          · rcases hA_1 (by omega) with hb44 | ⟨hb43, hb32⟩ | ⟨hb42, hb34⟩
            · by_cases hb34 : 4 ≤ b3
              · exact c12 hb34 (by omega)
              · by_cases hb32 : 2 ≤ b3
                · exact c13 hb32 (by omega) ((h0_1 (by omega)).1 hb34)
                · exact c14 hb44 ((h0_1 (by omega)).2 hb32)
            · by_cases hb34 : 4 ≤ b3
              · exact c12 hb34 (by omega)
              · exact c13 hb32 hb43 ((h0_1 (by omega)).1 hb34)
            · exact c12 hb34 hb42
      · by_cases hb12 : 2 ≤ b1
        · by_cases hb01 : 1 ≤ b0
          · rcases figFour_hC_5 hC (by omega) hb14 with hb42 | ⟨hb41, hb32⟩
            · by_cases hb51 : 1 ≤ b5
              · exact c4 hb01 hb12 hb42 hb51
              · exact c3 hb01 hb12 (hB_3 (by omega) hb14 (by omega)) (by omega)
            · exact c3 hb01 hb12 hb32 hb41
          · rcases hA_1 (by omega) with hb44 | ⟨hb43, hb32⟩ | ⟨hb42, hb34⟩
            · by_cases hb34 : 4 ≤ b3
              · exact c12 hb34 (by omega)
              · by_cases hb32 : 2 ≤ b3
                · exact c13 hb32 (by omega) ((h0_1 (by omega)).1 hb34)
                · exact c14 hb44 ((h0_1 (by omega)).2 hb32)
            · by_cases hb34 : 4 ≤ b3
              · exact c12 hb34 (by omega)
              · exact c13 hb32 hb43 ((h0_1 (by omega)).1 hb34)
            · exact c12 hb34 hb42
        · obtain ⟨hb42, hb43, hb44⟩ := figFour_hC_6 hC (by omega) hb12
          by_cases hb34 : 4 ≤ b3
          · exact c12 hb34 hb42
          · by_cases hb32 : 2 ≤ b3
            · exact c13 hb32 (hb43 hb34) (hB_4 (by omega) hb12 hb34)
            · exact c14 (hb44 hb32) (hB_5 (by omega) hb12 hb32)

/-- On `(figFourDigraph, figFourWeight)`, the second symbolic power equals the second ordinary
power over `ℚ`. -/
theorem assocSymbolicPow_two_eq_pow_figFour :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal ℚ figFourDigraph figFourWeight) 2 =
      MvPolynomial.weightedEdgeIdeal ℚ figFourDigraph figFourWeight ^ 2 := by
  have hD := isWeightedOrientedGraph_figFour
  rw [(isMonomialIdeal_assocSymbolicPow_weightedEdgeIdeal ℚ hD 2).ext_iff
    ((MvPolynomial.isMonomialIdeal_weightedEdgeIdeal ℚ figFourDigraph figFourWeight).pow 2)]
  intro β; refine ⟨fun hβ ↦ ?_, fun hβ ↦ pow_le_assocSymbolicPow _ 2 hβ⟩
  have hstr_emp : ∀ {C : Set (Fin 6)}, IsVertexCover figFourDigraph C →
      (∀ x : Fin 6, x ∉ coverL3 figFourDigraph C) →
      IsStrongVertexCover figFourDigraph figFourWeight C :=
    fun hvc hL3 ↦ isStrongVertexCover_iff.mpr ⟨hvc, fun x hx ↦ False.elim (hL3 x hx)⟩
  have hC0235 : IsStrongVertexCover figFourDigraph figFourWeight {0, 2, 3, 5} := hstr_emp
    (isVertexCover_iff.mpr fun u v huv ↦ by
      rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at huv ⊢)
    (fun x hx ↦ by
      rw [mem_coverL3_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx)
  have hC0234 : IsStrongVertexCover figFourDigraph figFourWeight {0, 2, 3, 4} := by
    rw [isStrongVertexCover_iff]
    refine ⟨isVertexCover_iff.mpr fun u v huv ↦ ?_, fun x hx ↦ ?_⟩
    · rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at huv ⊢
    · rw [mem_coverL3_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx
      exact isSVCSupported_iff.mpr ⟨4, by simp [figFourDigraph_adj],
        .inl (mem_coverL2_iff.mpr ⟨by simp, by simp [figFourDigraph_adj],
          5, by simp [figFourDigraph_adj], by simp⟩), by decide⟩
  have hC1235 : IsStrongVertexCover figFourDigraph figFourWeight {1, 2, 3, 5} := by
    rw [isStrongVertexCover_iff]
    refine ⟨isVertexCover_iff.mpr fun u v huv ↦ ?_, fun x hx ↦ ?_⟩
    · rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at huv ⊢
    · rw [mem_coverL3_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx
      exact isSVCSupported_iff.mpr ⟨1, by simp [figFourDigraph_adj],
        .inl (mem_coverL2_iff.mpr ⟨by simp, by simp [figFourDigraph_adj],
          0, by simp [figFourDigraph_adj], by simp⟩), by decide⟩
  have hC1234 : IsStrongVertexCover figFourDigraph figFourWeight {1, 2, 3, 4} := by
    rw [isStrongVertexCover_iff]
    refine ⟨isVertexCover_iff.mpr fun u v huv ↦ ?_, fun x hx ↦ ?_⟩
    · rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at huv ⊢
    · rw [mem_coverL3_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx
      · exact isSVCSupported_iff.mpr ⟨1, by simp [figFourDigraph_adj],
          .inl (mem_coverL2_iff.mpr ⟨by simp, by simp [figFourDigraph_adj],
            0, by simp [figFourDigraph_adj], by simp⟩), by decide⟩
      · exact isSVCSupported_iff.mpr ⟨4, by simp [figFourDigraph_adj],
          .inl (mem_coverL2_iff.mpr ⟨by simp, by simp [figFourDigraph_adj],
            5, by simp [figFourDigraph_adj], by simp⟩), by decide⟩
  have h0235 : 2 ≤ β 0 + β 2 + β 5 ∨ (1 ≤ β 0 + β 2 + β 5 ∧ 2 ≤ β 3) ∨ 4 ≤ β 3 := by
    obtain ⟨γ₁, γ₂, h₁, h₂, hle⟩ := mem_coverIrreducibleIdeal_two_elim hD hC0235
      (P := fun γ ↦ 1 ≤ γ 0 + γ 2 + γ 5 ∨ 2 ≤ γ 3)
      (fun γ x hx h ↦ by
        rw [mem_coverL1_iff] at hx
        rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [figFourDigraph_adj] at hx <;> omega)
      (fun γ x hx h ↦ by
        have hm : x ∈ ({0, 2, 3, 5} : Set (Fin 6)) :=
          hx.elim (coverL2_subset _ _ ·) (coverL3_subset _ _ ·)
        rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [figFourWeight] at hm h <;> omega) hβ
    have h0 := hle 0; have h2 := hle 2; have h3 := hle 3; have h5 := hle 5
    simp only [Finsupp.add_apply] at h0 h2 h3 h5; omega
  obtain ⟨a₁, a₂, ha₁, ha₂, hleA⟩ := mem_assocSymbolicPow_two_elim hD hC0234
    (P := fun γ ↦ 1 ≤ γ 0 ∨ 1 ≤ γ 2 ∨ 2 ≤ γ 4 ∨ (1 ≤ γ 4 ∧ 2 ≤ γ 3))
    (fun α₁ α₂ h hp ↦ by
      have := h 0; have := h 2; have := h 3; have := h 4; omega)
    (fun x hx ↦ by
      rw [mem_coverL1_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx; simp)
    (fun x hx ↦ by
      rw [mem_coverL2_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj, figFourWeight] at hx ⊢)
    (fun x y hxy ↦ by
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hxy <;>
        simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]) hβ
  have hA := figFour_hA (hleA 0) (hleA 2) (hleA 3) (hleA 4) ha₁ ha₂
  clear a₁ a₂ ha₁ ha₂ hleA
  obtain ⟨b₁, b₂, hb₁, hb₂, hleB⟩ := mem_assocSymbolicPow_two_elim hD hC1235
    (P := fun γ ↦ 1 ≤ γ 5 ∨ 2 ≤ γ 1 ∨ 2 ≤ γ 3 ∨ (1 ≤ γ 1 ∧ 1 ≤ γ 2))
    (fun α₁ α₂ h hp ↦ by
      have := h 1; have := h 2; have := h 3; have := h 5; omega)
    (fun x hx ↦ by
      rw [mem_coverL1_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx; simp)
    (fun x hx ↦ by
      rw [mem_coverL2_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj, figFourWeight] at hx ⊢)
    (fun x y hxy ↦ by
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hxy <;>
        simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]) hβ
  have hB := figFour_hB (hleB 1) (hleB 2) (hleB 3) (hleB 5) hb₁ hb₂
  clear b₁ b₂ hb₁ hb₂ hleB
  obtain ⟨c₁, c₂, hc₁, hc₂, hleC⟩ := mem_assocSymbolicPow_two_elim hD hC1234
    (P := fun γ ↦ 2 ≤ γ 1 ∨ 2 ≤ γ 4 ∨ (1 ≤ γ 1 ∧ 1 ≤ γ 2) ∨
      (1 ≤ γ 2 ∧ 2 ≤ γ 3) ∨ (1 ≤ γ 4 ∧ 2 ≤ γ 3))
    (fun α₁ α₂ h hp ↦ by
      have := h 1; have := h 2; have := h 3; have := h 4; omega)
    (fun x hx ↦ by
      rw [mem_coverL1_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx)
    (fun x hx ↦ by
      rw [mem_coverL2_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj, figFourWeight] at hx ⊢)
    (fun x y hxy ↦ by
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hxy <;>
        simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]) hβ
  have hC := figFour_hC (hleC 1) (hleC 2) (hleC 3) (hleC 4) hc₁ hc₂
  clear c₁ c₂ hc₁ hc₂ hleC
  have hmk : ∀ {u₁ v₁ u₂ v₂ : Fin 6}, figFourDigraph.Adj u₁ v₁ → figFourDigraph.Adj u₂ v₂ →
      (∀ i : Fin 6, (MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ +
        MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂) i ≤ β i) →
      MvPolynomial.monomial β (1 : ℚ) ∈
        MvPolynomial.weightedEdgeIdeal ℚ figFourDigraph figFourWeight ^ 2 :=
    fun ha₁' ha₂' h ↦ mem_weightedEdgeIdeal_sq_of_adj ha₁' ha₂' h
  have h01 : figFourDigraph.Adj 0 1 := by simp [figFourDigraph_adj]
  have h12 : figFourDigraph.Adj 1 2 := by simp [figFourDigraph_adj]
  have h23 : figFourDigraph.Adj 2 3 := by simp [figFourDigraph_adj]
  have h43 : figFourDigraph.Adj 4 3 := by simp [figFourDigraph_adj]
  have h54 : figFourDigraph.Adj 5 4 := by simp [figFourDigraph_adj]
  have hedge : ∀ {u₁ v₁ u₂ v₂ : Fin 6}, figFourDigraph.Adj u₁ v₁ → figFourDigraph.Adj u₂ v₂ →
      (MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 0 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 0 ≤ β 0 ∧
        MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 1 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 1 ≤ β 1 ∧
        MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 2 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 2 ≤ β 2 ∧
        MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 3 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 3 ≤ β 3 ∧
        MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 4 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 4 ≤ β 4 ∧
        MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 5 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 5 ≤ β 5) →
      MvPolynomial.monomial β (1 : ℚ) ∈
        MvPolynomial.weightedEdgeIdeal ℚ figFourDigraph figFourWeight ^ 2 := by
    intro u₁ v₁ u₂ v₂ ha₁' ha₂' ⟨p0, p1, p2, p3, p4, p5⟩
    refine hmk ha₁' ha₂' fun i ↦ ?_
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Finsupp.add_apply] <;> assumption
  rcases figFour_exists_edge_pair h0235 hA hB hC with
    ⟨p0, p1⟩ | ⟨p0, p1, p2⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p3, p4⟩ | ⟨p0, p1, p4, p5⟩ |
    ⟨p1, p2⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p4, p5⟩ | ⟨p2, p3⟩ |
    ⟨p2, p3, p4⟩ | ⟨p2, p3, p4, p5⟩ | ⟨p3, p4⟩ | ⟨p3, p4, p5⟩ | ⟨p4, p5⟩
  · exact hedge h01 h01 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h01 h12 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h01 h23 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h01 h43 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h01 h54 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h12 h12 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h12 h23 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h12 h43 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h12 h54 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h23 h23 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h23 h43 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h23 h54 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h43 h43 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h43 h54 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h54 h54 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)

end ConcreteExamples

end Papers.arxiv_2205_03765
