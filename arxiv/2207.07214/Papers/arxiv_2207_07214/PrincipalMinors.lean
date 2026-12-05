module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.ComponentBlocks
public import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Principal Minors of Hermitian (Quasi-)Laplacian Matrices (Lemmas 2.5–2.6, Theorems 2.7–2.8)

Formalizes Lemmas 2.5 and 2.6 for square substructures `S(M_R)` and `T(M_R)`, and Theorems 2.7
and 2.8 for principal minors `det L[V₁]` and `det Q[V₁]` of `arXiv:2207.07214` via the
Cauchy–Binet formula.

## Main declarations

- `norm_det_isIncidenceS_substructure` (Lemma 2.5)
- `norm_det_isIncidenceT_substructure` (Lemma 2.6)
- `substructureIFinset`, `mem_substructureIFinset`, `substructureIIFinset`,
  `mem_substructureIIFinset`
- `det_hermitianLapSecond_principalMinor` (Theorem 2.7)
- `det_hermitianQuasiLapSecond_principalMinor` (Theorem 2.8)

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Lemma 2.5 (lines 349–360): `norm_det_isIncidenceS_substructure`.
  - Lemma 2.6 (lines 362–371): `norm_det_isIncidenceT_substructure`.
  - Theorem 2.7 (lines 375–381): `det_hermitianLapSecond_principalMinor`.
  - Theorem 2.8 (lines 383–389): `det_hermitianQuasiLapSecond_principalMinor`.

## Formalization Notes

None for the results in this module.
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Lemmas 2.5 and 2.6: Determinants of Square Substructures -/

section Lemmas25And26

variable {V : Type*}

/-- Lifting a component walk via `compWalkMap` preserves `walkPhiClass`. -/
theorem walkPhiClass_compWalkMap (X : MixedGraph V) [DecidableRel X.arc]
    (E₁ : Finset (Sym2 V)) (c : (edgeSubgraph X E₁).ConnectedComponent)
    {u v : c.supp} (p : (compGraph X E₁ c).Walk u v) :
    walkPhiClass X (compWalkMap X E₁ c p) = walkPhiClass X (p.map (compHom X E₁ c)) := by
  rw [walkPhiClass_def, walkPhiClass_def]
  have hf : walkForwardCount X (compWalkMap X E₁ c p) =
      walkForwardCount X (p.map (compHom X E₁ c)) := by
    rw [compWalkMap_def]; rfl
  have hb : walkBackwardCount X (compWalkMap X E₁ c p) =
      walkBackwardCount X (p.map (compHom X E₁ c)) := by
    rw [compWalkMap_def]; rfl
  rw [hf, hb]

/-- Lifting a component walk via `compWalkMap` preserves `walkPsiClass`. -/
theorem walkPsiClass_compWalkMap (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (E₁ : Finset (Sym2 V)) (c : (edgeSubgraph X E₁).ConnectedComponent)
    {u v : c.supp} (p : (compGraph X E₁ c).Walk u v) :
    walkPsiClass X (compWalkMap X E₁ c p) = walkPsiClass X (p.map (compHom X E₁ c)) := by
  rw [walkPsiClass_def, walkPsiClass_def]
  have hf : walkForwardCount X (compWalkMap X E₁ c p) =
      walkForwardCount X (p.map (compHom X E₁ c)) := by
    rw [compWalkMap_def]; rfl
  have hb : walkBackwardCount X (compWalkMap X E₁ c p) =
      walkBackwardCount X (p.map (compHom X E₁ c)) := by
    rw [compWalkMap_def]; rfl
  have hd : walkDigonCount X (compWalkMap X E₁ c p) =
      walkDigonCount X (p.map (compHom X E₁ c)) := by
    rw [compWalkMap_def]; rfl
  rw [hf, hb, hd]

private lemma phiWeight_prod_eq [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (hSI : IsSubstructureI X V₁ E₁)
    (w : (edgeSubgraph X E₁).ConnectedComponent → ℝ)
    (hw_tree : ∀ c, IsRootlessTreeComp X V₁ E₁ c → w c = 1)
    (hw_uni : ∀ c, IsUnicyclicComp X V₁ E₁ c →
      ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
        w c = phiWeight (walkPhiClass X (compWalkMap X E₁ c p))) :
    ∏ c : (edgeSubgraph X E₁).ConnectedComponent, w c =
      (Real.sqrt 3) ^ countPhiComps X V₁ E₁ .phi2 * (2 : ℝ) ^ countPhiComps X V₁ E₁ .phi3 := by
  classical
  let P2 : (edgeSubgraph X E₁).ConnectedComponent → Prop := fun c ↦
    IsUnicyclicComp X V₁ E₁ c ∧
      ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
        p.IsCycle ∧ walkPhiClass X (compWalkMap X E₁ c p) = .phi2
  let P3 : (edgeSubgraph X E₁).ConnectedComponent → Prop := fun c ↦
    IsUnicyclicComp X V₁ E₁ c ∧
      ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
        p.IsCycle ∧ walkPhiClass X (compWalkMap X E₁ c p) = .phi3
  let S2 := Finset.univ.filter P2
  let S3 := Finset.univ.filter P3
  have hcount2 : countPhiComps X V₁ E₁ .phi2 = S2.card := by
    convert countPhiComps_eq_card X V₁ E₁ .phi2 P2 (fun _ ↦ Iff.rfl)
  have hcount3 : countPhiComps X V₁ E₁ .phi3 = S3.card := by
    convert countPhiComps_eq_card X V₁ E₁ .phi3 P3 (fun _ ↦ Iff.rfl)
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro c hc2 hc3
    obtain ⟨huni, u₁, p₁, hp₁, hcl₁⟩ := (Finset.mem_filter.mp hc2).2
    obtain ⟨_, u₂, p₂, hp₂, hcl₂⟩ := (Finset.mem_filter.mp hc3).2
    rw [isUnicyclicComp_iff] at huni
    have heq := (unicyclic_cycle_class_unique X huni.1 (compHom X E₁ c) (compHom_injective X E₁ c)
      p₁ p₂ hp₁ hp₂).1
    rw [walkPhiClass_compWalkMap] at hcl₁ hcl₂
    rw [hcl₁, hcl₂] at heq
    exact PhiClass.noConfusion heq
  rw [isSubstructureI_iff] at hSI
  have hval : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
      w c = (if c ∈ S2 then Real.sqrt 3 else 1) * (if c ∈ S3 then 2 else 1) := by
    intro c
    rcases hSI.2 c with htree | ⟨huni, hno4⟩
    · have htr := (isRootlessTreeComp_iff X V₁ E₁ c).mp htree
      have hnot2 : c ∉ S2 := fun hc ↦ by
        obtain ⟨huni, _⟩ := (Finset.mem_filter.mp hc).2
        rw [isUnicyclicComp_iff] at huni
        exact huni.1.not_isAcyclic htr.1.isAcyclic
      have hnot3 : c ∉ S3 := fun hc ↦ by
        obtain ⟨huni, _⟩ := (Finset.mem_filter.mp hc).2
        rw [isUnicyclicComp_iff] at huni
        exact huni.1.not_isAcyclic htr.1.isAcyclic
      simp [hw_tree c htree, hnot2, hnot3]
    · have huni' := (isUnicyclicComp_iff X V₁ E₁ c).mp huni
      have hnotac : ¬ (compGraph X E₁ c).IsAcyclic := huni'.1.not_isAcyclic
      unfold SimpleGraph.IsAcyclic at hnotac
      push Not at hnotac
      obtain ⟨u, p, hp⟩ := hnotac
      have hwc := hw_uni c huni u p hp
      have hne4 := hno4 u p hp
      cases hcl : walkPhiClass X (compWalkMap X E₁ c p)
      · have hnot2 : c ∉ S2 := fun hc ↦ by
          obtain ⟨_, u', p', hp', hcl'⟩ := (Finset.mem_filter.mp hc).2
          have heq := (unicyclic_cycle_class_unique X huni'.1 (compHom X E₁ c)
            (compHom_injective X E₁ c) p p' hp hp').1
          have hcl0 : walkPhiClass X (p.map (compHom X E₁ c)) = .phi1 := by
            rw [← walkPhiClass_compWalkMap]; exact hcl
          rw [walkPhiClass_compWalkMap] at hcl'
          rw [hcl0, hcl'] at heq
          exact PhiClass.noConfusion heq
        have hnot3 : c ∉ S3 := fun hc ↦ by
          obtain ⟨_, u', p', hp', hcl'⟩ := (Finset.mem_filter.mp hc).2
          have heq := (unicyclic_cycle_class_unique X huni'.1 (compHom X E₁ c)
            (compHom_injective X E₁ c) p p' hp hp').1
          have hcl0 : walkPhiClass X (p.map (compHom X E₁ c)) = .phi1 := by
            rw [← walkPhiClass_compWalkMap]; exact hcl
          rw [walkPhiClass_compWalkMap] at hcl'
          rw [hcl0, hcl'] at heq
          exact PhiClass.noConfusion heq
        simp [hwc, hcl, hnot2, hnot3]
      · have hm2 : c ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huni, u, p, hp, hcl⟩
        have hnot3 : c ∉ S3 := Finset.disjoint_left.mp hdisj hm2
        simp [hwc, hcl, hm2, hnot3]
      · have hm3 : c ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huni, u, p, hp, hcl⟩
        have hnot2 : c ∉ S2 := Finset.disjoint_right.mp hdisj hm3
        simp [hwc, hcl, hnot2, hm3]
      · exact absurd hcl hne4
  simp_rw [hval, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
    Finset.prod_const, mul_one, hcount2, hcount3]
  congr 2
  · congr 1; ext c; simp
  · congr 1; ext c; simp

private lemma psiWeight_prod_eq [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (hSII : IsSubstructureII X V₁ E₁)
    (w : (edgeSubgraph X E₁).ConnectedComponent → ℝ)
    (hw_tree : ∀ c, IsRootlessTreeComp X V₁ E₁ c → w c = 1)
    (hw_uni : ∀ c, IsUnicyclicComp X V₁ E₁ c →
      ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
        w c = psiWeight (walkPsiClass X (compWalkMap X E₁ c p))) :
    ∏ c : (edgeSubgraph X E₁).ConnectedComponent, w c =
      (Real.sqrt 3) ^ countPsiComps X V₁ E₁ .psi2 * (2 : ℝ) ^ countPsiComps X V₁ E₁ .psi3 := by
  classical
  let P2 : (edgeSubgraph X E₁).ConnectedComponent → Prop := fun c ↦
    IsUnicyclicComp X V₁ E₁ c ∧
      ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
        p.IsCycle ∧ walkPsiClass X (compWalkMap X E₁ c p) = .psi2
  let P3 : (edgeSubgraph X E₁).ConnectedComponent → Prop := fun c ↦
    IsUnicyclicComp X V₁ E₁ c ∧
      ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
        p.IsCycle ∧ walkPsiClass X (compWalkMap X E₁ c p) = .psi3
  let S2 := Finset.univ.filter P2
  let S3 := Finset.univ.filter P3
  have hcount2 : countPsiComps X V₁ E₁ .psi2 = S2.card := by
    convert countPsiComps_eq_card X V₁ E₁ .psi2 P2 (fun _ ↦ Iff.rfl)
  have hcount3 : countPsiComps X V₁ E₁ .psi3 = S3.card := by
    convert countPsiComps_eq_card X V₁ E₁ .psi3 P3 (fun _ ↦ Iff.rfl)
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro c hc2 hc3
    obtain ⟨huni, u₁, p₁, hp₁, hcl₁⟩ := (Finset.mem_filter.mp hc2).2
    obtain ⟨_, u₂, p₂, hp₂, hcl₂⟩ := (Finset.mem_filter.mp hc3).2
    rw [isUnicyclicComp_iff] at huni
    have heq := (unicyclic_cycle_class_unique X huni.1 (compHom X E₁ c) (compHom_injective X E₁ c)
      p₁ p₂ hp₁ hp₂).2
    rw [walkPsiClass_compWalkMap] at hcl₁ hcl₂
    rw [hcl₁, hcl₂] at heq
    exact PsiClass.noConfusion heq
  rw [isSubstructureII_iff] at hSII
  have hval : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
      w c = (if c ∈ S2 then Real.sqrt 3 else 1) * (if c ∈ S3 then 2 else 1) := by
    intro c
    rcases hSII.2 c with htree | ⟨huni, hno4⟩
    · have htr := (isRootlessTreeComp_iff X V₁ E₁ c).mp htree
      have hnot2 : c ∉ S2 := fun hc ↦ by
        obtain ⟨huni, _⟩ := (Finset.mem_filter.mp hc).2
        rw [isUnicyclicComp_iff] at huni
        exact huni.1.not_isAcyclic htr.1.isAcyclic
      have hnot3 : c ∉ S3 := fun hc ↦ by
        obtain ⟨huni, _⟩ := (Finset.mem_filter.mp hc).2
        rw [isUnicyclicComp_iff] at huni
        exact huni.1.not_isAcyclic htr.1.isAcyclic
      simp [hw_tree c htree, hnot2, hnot3]
    · have huni' := (isUnicyclicComp_iff X V₁ E₁ c).mp huni
      have hnotac : ¬ (compGraph X E₁ c).IsAcyclic := huni'.1.not_isAcyclic
      unfold SimpleGraph.IsAcyclic at hnotac
      push Not at hnotac
      obtain ⟨u, p, hp⟩ := hnotac
      have hwc := hw_uni c huni u p hp
      have hne4 := hno4 u p hp
      cases hcl : walkPsiClass X (compWalkMap X E₁ c p)
      · have hnot2 : c ∉ S2 := fun hc ↦ by
          obtain ⟨_, u', p', hp', hcl'⟩ := (Finset.mem_filter.mp hc).2
          have heq := (unicyclic_cycle_class_unique X huni'.1 (compHom X E₁ c)
            (compHom_injective X E₁ c) p p' hp hp').2
          have hcl0 : walkPsiClass X (p.map (compHom X E₁ c)) = .psi1 := by
            rw [← walkPsiClass_compWalkMap]; exact hcl
          rw [walkPsiClass_compWalkMap] at hcl'
          rw [hcl0, hcl'] at heq
          exact PsiClass.noConfusion heq
        have hnot3 : c ∉ S3 := fun hc ↦ by
          obtain ⟨_, u', p', hp', hcl'⟩ := (Finset.mem_filter.mp hc).2
          have heq := (unicyclic_cycle_class_unique X huni'.1 (compHom X E₁ c)
            (compHom_injective X E₁ c) p p' hp hp').2
          have hcl0 : walkPsiClass X (p.map (compHom X E₁ c)) = .psi1 := by
            rw [← walkPsiClass_compWalkMap]; exact hcl
          rw [walkPsiClass_compWalkMap] at hcl'
          rw [hcl0, hcl'] at heq
          exact PsiClass.noConfusion heq
        simp [hwc, hcl, hnot2, hnot3]
      · have hm2 : c ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huni, u, p, hp, hcl⟩
        have hnot3 : c ∉ S3 := Finset.disjoint_left.mp hdisj hm2
        simp [hwc, hcl, hm2, hnot3]
      · have hm3 : c ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huni, u, p, hp, hcl⟩
        have hnot2 : c ∉ S2 := Finset.disjoint_right.mp hdisj hm3
        simp [hwc, hcl, hnot2, hm3]
      · exact absurd hcl hne4
  simp_rw [hval, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
    Finset.prod_const, mul_one, hcount2, hcount3]
  congr 2
  · congr 1; ext c; simp
  · congr 1; ext c; simp

/-- **Lemma 2.5** (lines 349–360): for any square substructure `(V₁, E₁)` (`E₁ ⊆ E(X)`,
`|V₁| = |E₁|`) and any general incidence matrix `S` (`IsIncidenceS X S`),
`‖det S[V₁, E₁]‖ = √3 ^ γ₁ * 2 ^ γ₂` if `(V₁, E₁)` is an `SI` substructure and `0` otherwise. -/
theorem norm_det_isIncidenceS_substructure [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) (hE₁ : E₁ ⊆ X.underlyingGraph.edgeFinset)
    [Decidable (IsSubstructureI X V₁ E₁)]
    {α : Type*} [Fintype α] [DecidableEq α] (eV : α ≃ V₁) (eE : α ≃ E₁) :
    ‖(Matrix.of fun i j : α ↦ S (eV i).1 ⟨(eE j).1, hE₁ (eE j).2⟩).det‖ =
      if IsSubstructureI X V₁ E₁ then
        (Real.sqrt 3) ^ countPhiComps X V₁ E₁ .phi2 * (2 : ℝ) ^ countPhiComps X V₁ E₁ .phi3
      else 0 := by
  classical
  let M : Matrix α α ℂ := Matrix.of fun i j ↦ S (eV i).1 ⟨(eE j).1, hE₁ (eE j).2⟩
  let f : α → (edgeSubgraph X E₁).ConnectedComponent :=
    fun i ↦ (edgeSubgraph X E₁).connectedComponentMk (eV i).1
  let g : α → (edgeSubgraph X E₁).ConnectedComponent :=
    fun j ↦ edgeComp X E₁ (eE j)
  have hzero : ∀ i j : α, f i ≠ g j → M i j = 0 := fun i j hne ↦ by
    apply hS.eq_zero_of_notMem
    intro hmem
    exact hne (edgeComp_eq_of_mem X E₁ hE₁ (eE j) hmem).symm
  by_cases hbal : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
      (Finset.univ.filter fun i : α ↦ f i = c).card =
        (Finset.univ.filter fun j : α ↦ g j = c).card
  · have he : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
        {i : α // f i = c} ≃ {j : α // g j = c} := fun c ↦
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact hbal c)
    have hcomp_eq : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
        Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} =
          Fintype.card {e : E₁ // edgeComp X E₁ e = c} := fun c ↦ by
      have h1 : Fintype.card {i : α // f i = c} =
          Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} :=
        Fintype.card_congr
          ⟨fun i ↦ ⟨eV i.1, i.2⟩, fun v ↦ ⟨eV.symm v.1, by simpa [f] using v.2⟩,
            fun i ↦ Subtype.ext (eV.symm_apply_apply i.1),
            fun v ↦ Subtype.ext (eV.apply_symm_apply v.1)⟩
      have h2 : Fintype.card {j : α // g j = c} =
          Fintype.card {e : E₁ // edgeComp X E₁ e = c} :=
        Fintype.card_congr
          ⟨fun j ↦ ⟨eE j.1, j.2⟩, fun e ↦ ⟨eE.symm e.1, by simpa [g] using e.2⟩,
            fun j ↦ Subtype.ext (eE.symm_apply_apply j.1),
            fun e ↦ Subtype.ext (eE.apply_symm_apply e.1)⟩
      rw [← h1, ← h2]
      exact Fintype.card_congr (he c)
    rw [norm_det_eq_prod_blocks M f g hzero he]
    let blkNorm : (edgeSubgraph X E₁).ConnectedComponent → ℝ := fun c ↦
      ‖(Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (he c j).1).det‖
    have hblk_tree : ∀ c, IsRootlessTreeComp X V₁ E₁ c → blkNorm c = 1 := fun c htree ↦ by
      rw [isRootlessTreeComp_iff] at htree
      obtain ⟨hT, r, hr, huniq⟩ := htree
      let eV_c : {a : α // f a = c} ≃ {w : c.supp // w ≠ r} :=
        { toFun := fun i ↦ ⟨⟨(eV i.1).1, i.2⟩, fun hwr ↦ hr (hwr ▸ (eV i.1).2)⟩
          invFun := fun w ↦
            ⟨eV.symm ⟨w.1.1, by_contra fun hn ↦ w.2 (huniq w.1 hn)⟩, by
              dsimp only [f]; rw [eV.apply_symm_apply]; exact w.1.2⟩
          left_inv := fun i ↦ Subtype.ext (by simp)
          right_inv := fun w ↦ Subtype.ext (Subtype.ext (by simp)) }
      let eE_c : {a : α // f a = c} ≃ (compGraph X E₁ c).edgeFinset :=
        (he c).trans <|
          ({ toFun := fun j ↦ ⟨eE j.1, j.2⟩
             invFun := fun e ↦ ⟨eE.symm e.1, by simpa [g] using e.2⟩
             left_inv := fun j ↦ Subtype.ext (eE.symm_apply_apply j.1)
             right_inv := fun e ↦ Subtype.ext (eE.apply_symm_apply e.1) } :
            {j : α // g j = c} ≃ {e : E₁ // edgeComp X E₁ e = c}).trans
          (compEdgeEquiv X E₁ hE₁ c)
      have hmat : (Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (he c j).1) =
          Matrix.of fun i j ↦
            S (compHom X E₁ c (eV_c i).1) (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
        ext i j
        have hmap := compEdgeEquiv_map X E₁ hE₁ c ⟨eE (he c j).1, (he c j).2⟩
        simp only [Matrix.of_apply, M, eV_c, eE_c, Equiv.trans_apply, compHom_apply]
        congr 1
        exact hmap.symm
      change ‖(Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (he c j).1).det‖ = 1
      rw [hmat]
      exact norm_det_isIncidenceS_rootlessTree X hS hT (compHom X E₁ c)
        (compHom_injective X E₁ c) r eV_c eE_c
    have hblk_uni : ∀ c, IsUnicyclicComp X V₁ E₁ c →
        ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
          blkNorm c = phiWeight (walkPhiClass X (compWalkMap X E₁ c p)) := fun c huni u p hp ↦ by
      rw [isUnicyclicComp_iff] at huni
      let eV_c : {a : α // f a = c} ≃ c.supp :=
        { toFun := fun i ↦ ⟨(eV i.1).1, i.2⟩
          invFun := fun w ↦ ⟨eV.symm ⟨w.1, huni.2 w⟩, by
            dsimp only [f]; rw [eV.apply_symm_apply]; exact w.2⟩
          left_inv := fun i ↦ Subtype.ext (by simp)
          right_inv := fun w ↦ Subtype.ext (by simp) }
      let eE_c : {a : α // f a = c} ≃ (compGraph X E₁ c).edgeFinset :=
        (he c).trans <|
          ({ toFun := fun j ↦ ⟨eE j.1, j.2⟩
             invFun := fun e ↦ ⟨eE.symm e.1, by simpa [g] using e.2⟩
             left_inv := fun j ↦ Subtype.ext (eE.symm_apply_apply j.1)
             right_inv := fun e ↦ Subtype.ext (eE.apply_symm_apply e.1) } :
            {j : α // g j = c} ≃ {e : E₁ // edgeComp X E₁ e = c}).trans
          (compEdgeEquiv X E₁ hE₁ c)
      have hmat : (Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (he c j).1) =
          Matrix.of fun i j ↦
            S (compHom X E₁ c (eV_c i)) (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
        ext i j
        have hmap := compEdgeEquiv_map X E₁ hE₁ c ⟨eE (he c j).1, (he c j).2⟩
        simp only [Matrix.of_apply, M, eV_c, eE_c, Equiv.trans_apply, compHom_apply]
        congr 1
        exact hmap.symm
      change ‖(Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (he c j).1).det‖ = _
      rw [hmat, compWalkMap_def]
      exact norm_det_isIncidenceS_unicyclic X hS huni.1 (compHom X E₁ c)
        (compHom_injective X E₁ c) p hp eV_c eE_c
    by_cases hSI : IsSubstructureI X V₁ E₁
    · simp only [hSI, ↓reduceIte]
      convert phiWeight_prod_eq X V₁ E₁ hSI blkNorm hblk_tree hblk_uni
    · simp only [hSI, ↓reduceIte]
      have hex_bad : ∃ c : (edgeSubgraph X E₁).ConnectedComponent,
          IsUnicyclicComp X V₁ E₁ c ∧
          ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
            p.IsCycle ∧ walkPhiClass X (compWalkMap X E₁ c p) = .phi4 := by
        by_contra hnone
        apply hSI
        rw [isSubstructureI_iff]
        refine ⟨hE₁, fun c ↦ ?_⟩
        rcases rootlessOrUnicyclic_of_comp_card_eq X V₁ E₁ hE₁ c (hcomp_eq c) with ht | hu
        · exact Or.inl ht
        · refine Or.inr ⟨hu, fun u p hp h4 ↦ hnone ⟨c, hu, u, p, hp, h4⟩⟩
      obtain ⟨c₀, huni₀, u₀, p₀, hp₀, h4⟩ := hex_bad
      refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
      change blkNorm c₀ = 0
      rw [hblk_uni c₀ huni₀ u₀ p₀ hp₀, h4, phiWeight_phi4]
  · have hnotSI : ¬ IsSubstructureI X V₁ E₁ := fun hSI ↦ hbal fun c ↦ by
      rw [isSubstructureI_iff] at hSI
      have h1 : (Finset.univ.filter fun i : α ↦ f i = c).card =
          Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr
          ⟨fun i ↦ ⟨eV i.1, i.2⟩, fun v ↦ ⟨eV.symm v.1, by simpa [f] using v.2⟩,
            fun i ↦ Subtype.ext (eV.symm_apply_apply i.1),
            fun v ↦ Subtype.ext (eV.apply_symm_apply v.1)⟩
      have h2 : (Finset.univ.filter fun j : α ↦ g j = c).card =
          Fintype.card {e : E₁ // edgeComp X E₁ e = c} := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr
          ⟨fun j ↦ ⟨eE j.1, j.2⟩, fun e ↦ ⟨eE.symm e.1, by simpa [g] using e.2⟩,
            fun j ↦ Subtype.ext (eE.symm_apply_apply j.1),
            fun e ↦ Subtype.ext (eE.apply_symm_apply e.1)⟩
      rw [h1, h2]
      refine comp_card_eq_of_rootlessOrUnicyclic X V₁ E₁ hE₁ c ?_
      rcases hSI.2 c with ht | ⟨hu, _⟩
      · exact Or.inl ht
      · exact Or.inr hu
    simp only [hnotSI, ↓reduceIte]
    have hex_lt : ∃ c₀ : (edgeSubgraph X E₁).ConnectedComponent,
        (Finset.univ.filter fun i : α ↦ f i = c₀).card <
          (Finset.univ.filter fun j : α ↦ g j = c₀).card := by
      by_contra hge
      push Not at hge
      have hsum_eq :
          ∑ c : (edgeSubgraph X E₁).ConnectedComponent,
            (Finset.univ.filter fun i : α ↦ f i = c).card =
          ∑ c : (edgeSubgraph X E₁).ConnectedComponent,
            (Finset.univ.filter fun j : α ↦ g j = c).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _),
          ← Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
      have hall := (Finset.sum_eq_sum_iff_of_le (fun c _ ↦ hge c)).mp hsum_eq.symm
      exact hbal fun c ↦ (hall c (Finset.mem_univ c)).symm
    obtain ⟨c₀, hlt⟩ := hex_lt
    rw [det_eq_zero_of_block_card_lt M f g hzero c₀ hlt, norm_zero]

/-- **Lemma 2.6** (lines 362–371): for any square substructure `(V₁, E₁)` (`E₁ ⊆ E(X)`,
`|V₁| = |E₁|`) and any general quasi-incidence matrix `Tmat` (`IsIncidenceT X Tmat`),
`‖det T[V₁, E₁]‖ = √3 ^ τ₁ * 2 ^ τ₂` if `(V₁, E₁)` is an `SII` substructure and `0` otherwise. -/
theorem norm_det_isIncidenceT_substructure [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {Tmat : Matrix V X.underlyingGraph.edgeFinset ℂ} (hTmat : IsIncidenceT X Tmat)
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) (hE₁ : E₁ ⊆ X.underlyingGraph.edgeFinset)
    [Decidable (IsSubstructureII X V₁ E₁)]
    {α : Type*} [Fintype α] [DecidableEq α] (eV : α ≃ V₁) (eE : α ≃ E₁) :
    ‖(Matrix.of fun i j : α ↦ Tmat (eV i).1 ⟨(eE j).1, hE₁ (eE j).2⟩).det‖ =
      if IsSubstructureII X V₁ E₁ then
        (Real.sqrt 3) ^ countPsiComps X V₁ E₁ .psi2 * (2 : ℝ) ^ countPsiComps X V₁ E₁ .psi3
      else 0 := by
  classical
  let M : Matrix α α ℂ := Matrix.of fun i j ↦ Tmat (eV i).1 ⟨(eE j).1, hE₁ (eE j).2⟩
  let f : α → (edgeSubgraph X E₁).ConnectedComponent :=
    fun i ↦ (edgeSubgraph X E₁).connectedComponentMk (eV i).1
  let g : α → (edgeSubgraph X E₁).ConnectedComponent :=
    fun j ↦ edgeComp X E₁ (eE j)
  have hzero : ∀ i j : α, f i ≠ g j → M i j = 0 := fun i j hne ↦ by
    apply hTmat.eq_zero_of_notMem
    intro hmem
    exact hne (edgeComp_eq_of_mem X E₁ hE₁ (eE j) hmem).symm
  by_cases hbal : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
      (Finset.univ.filter fun i : α ↦ f i = c).card =
        (Finset.univ.filter fun j : α ↦ g j = c).card
  · have he : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
        {i : α // f i = c} ≃ {j : α // g j = c} := fun c ↦
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact hbal c)
    have hcomp_eq : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
        Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} =
          Fintype.card {e : E₁ // edgeComp X E₁ e = c} := fun c ↦ by
      have h1 : Fintype.card {i : α // f i = c} =
          Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} :=
        Fintype.card_congr
          ⟨fun i ↦ ⟨eV i.1, i.2⟩, fun v ↦ ⟨eV.symm v.1, by simpa [f] using v.2⟩,
            fun i ↦ Subtype.ext (eV.symm_apply_apply i.1),
            fun v ↦ Subtype.ext (eV.apply_symm_apply v.1)⟩
      have h2 : Fintype.card {j : α // g j = c} =
          Fintype.card {e : E₁ // edgeComp X E₁ e = c} :=
        Fintype.card_congr
          ⟨fun j ↦ ⟨eE j.1, j.2⟩, fun e ↦ ⟨eE.symm e.1, by simpa [g] using e.2⟩,
            fun j ↦ Subtype.ext (eE.symm_apply_apply j.1),
            fun e ↦ Subtype.ext (eE.apply_symm_apply e.1)⟩
      rw [← h1, ← h2]
      exact Fintype.card_congr (he c)
    rw [norm_det_eq_prod_blocks M f g hzero he]
    let blkNorm : (edgeSubgraph X E₁).ConnectedComponent → ℝ := fun c ↦
      ‖(Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (he c j).1).det‖
    have hblk_tree : ∀ c, IsRootlessTreeComp X V₁ E₁ c → blkNorm c = 1 := fun c htree ↦ by
      rw [isRootlessTreeComp_iff] at htree
      obtain ⟨hT, r, hr, huniq⟩ := htree
      let eV_c : {a : α // f a = c} ≃ {w : c.supp // w ≠ r} :=
        { toFun := fun i ↦ ⟨⟨(eV i.1).1, i.2⟩, fun hwr ↦ hr (hwr ▸ (eV i.1).2)⟩
          invFun := fun w ↦
            ⟨eV.symm ⟨w.1.1, by_contra fun hn ↦ w.2 (huniq w.1 hn)⟩, by
              dsimp only [f]; rw [eV.apply_symm_apply]; exact w.1.2⟩
          left_inv := fun i ↦ Subtype.ext (by simp)
          right_inv := fun w ↦ Subtype.ext (Subtype.ext (by simp)) }
      let eE_c : {a : α // f a = c} ≃ (compGraph X E₁ c).edgeFinset :=
        (he c).trans <|
          ({ toFun := fun j ↦ ⟨eE j.1, j.2⟩
             invFun := fun e ↦ ⟨eE.symm e.1, by simpa [g] using e.2⟩
             left_inv := fun j ↦ Subtype.ext (eE.symm_apply_apply j.1)
             right_inv := fun e ↦ Subtype.ext (eE.apply_symm_apply e.1) } :
            {j : α // g j = c} ≃ {e : E₁ // edgeComp X E₁ e = c}).trans
          (compEdgeEquiv X E₁ hE₁ c)
      have hmat : (Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (he c j).1) =
          Matrix.of fun i j ↦
            Tmat (compHom X E₁ c (eV_c i).1) (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
        ext i j
        have hmap := compEdgeEquiv_map X E₁ hE₁ c ⟨eE (he c j).1, (he c j).2⟩
        simp only [Matrix.of_apply, M, eV_c, eE_c, Equiv.trans_apply, compHom_apply]
        congr 1
        exact hmap.symm
      change ‖(Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (he c j).1).det‖ = 1
      rw [hmat]
      exact norm_det_isIncidenceT_rootlessTree X hTmat hT (compHom X E₁ c)
        (compHom_injective X E₁ c) r eV_c eE_c
    have hblk_uni : ∀ c, IsUnicyclicComp X V₁ E₁ c →
        ∀ (u : c.supp) (p : (compGraph X E₁ c).Walk u u), p.IsCycle →
          blkNorm c = psiWeight (walkPsiClass X (compWalkMap X E₁ c p)) := fun c huni u p hp ↦ by
      rw [isUnicyclicComp_iff] at huni
      let eV_c : {a : α // f a = c} ≃ c.supp :=
        { toFun := fun i ↦ ⟨(eV i.1).1, i.2⟩
          invFun := fun w ↦ ⟨eV.symm ⟨w.1, huni.2 w⟩, by
            dsimp only [f]; rw [eV.apply_symm_apply]; exact w.2⟩
          left_inv := fun i ↦ Subtype.ext (by simp)
          right_inv := fun w ↦ Subtype.ext (by simp) }
      let eE_c : {a : α // f a = c} ≃ (compGraph X E₁ c).edgeFinset :=
        (he c).trans <|
          ({ toFun := fun j ↦ ⟨eE j.1, j.2⟩
             invFun := fun e ↦ ⟨eE.symm e.1, by simpa [g] using e.2⟩
             left_inv := fun j ↦ Subtype.ext (eE.symm_apply_apply j.1)
             right_inv := fun e ↦ Subtype.ext (eE.apply_symm_apply e.1) } :
            {j : α // g j = c} ≃ {e : E₁ // edgeComp X E₁ e = c}).trans
          (compEdgeEquiv X E₁ hE₁ c)
      have hmat : (Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (he c j).1) =
          Matrix.of fun i j ↦
            Tmat (compHom X E₁ c (eV_c i)) (mapEdgeFinset X (compHom X E₁ c) (eE_c j)) := by
        ext i j
        have hmap := compEdgeEquiv_map X E₁ hE₁ c ⟨eE (he c j).1, (he c j).2⟩
        simp only [Matrix.of_apply, M, eV_c, eE_c, Equiv.trans_apply, compHom_apply]
        congr 1
        exact hmap.symm
      change ‖(Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (he c j).1).det‖ = _
      rw [hmat, compWalkMap_def]
      exact norm_det_isIncidenceT_unicyclic X hTmat huni.1 (compHom X E₁ c)
        (compHom_injective X E₁ c) p hp eV_c eE_c
    by_cases hSII : IsSubstructureII X V₁ E₁
    · simp only [hSII, ↓reduceIte]
      convert psiWeight_prod_eq X V₁ E₁ hSII blkNorm hblk_tree hblk_uni
    · simp only [hSII, ↓reduceIte]
      have hex_bad : ∃ c : (edgeSubgraph X E₁).ConnectedComponent,
          IsUnicyclicComp X V₁ E₁ c ∧
          ∃ (u : c.supp) (p : (compGraph X E₁ c).Walk u u),
            p.IsCycle ∧ walkPsiClass X (compWalkMap X E₁ c p) = .psi4 := by
        by_contra hnone
        apply hSII
        rw [isSubstructureII_iff]
        refine ⟨hE₁, fun c ↦ ?_⟩
        rcases rootlessOrUnicyclic_of_comp_card_eq X V₁ E₁ hE₁ c (hcomp_eq c) with ht | hu
        · exact Or.inl ht
        · refine Or.inr ⟨hu, fun u p hp h4 ↦ hnone ⟨c, hu, u, p, hp, h4⟩⟩
      obtain ⟨c₀, huni₀, u₀, p₀, hp₀, h4⟩ := hex_bad
      refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
      change blkNorm c₀ = 0
      rw [hblk_uni c₀ huni₀ u₀ p₀ hp₀, h4, psiWeight_psi4]
  · have hnotSII : ¬ IsSubstructureII X V₁ E₁ := fun hSII ↦ hbal fun c ↦ by
      rw [isSubstructureII_iff] at hSII
      have h1 : (Finset.univ.filter fun i : α ↦ f i = c).card =
          Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr
          ⟨fun i ↦ ⟨eV i.1, i.2⟩, fun v ↦ ⟨eV.symm v.1, by simpa [f] using v.2⟩,
            fun i ↦ Subtype.ext (eV.symm_apply_apply i.1),
            fun v ↦ Subtype.ext (eV.apply_symm_apply v.1)⟩
      have h2 : (Finset.univ.filter fun j : α ↦ g j = c).card =
          Fintype.card {e : E₁ // edgeComp X E₁ e = c} := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr
          ⟨fun j ↦ ⟨eE j.1, j.2⟩, fun e ↦ ⟨eE.symm e.1, by simpa [g] using e.2⟩,
            fun j ↦ Subtype.ext (eE.symm_apply_apply j.1),
            fun e ↦ Subtype.ext (eE.apply_symm_apply e.1)⟩
      rw [h1, h2]
      refine comp_card_eq_of_rootlessOrUnicyclic X V₁ E₁ hE₁ c ?_
      rcases hSII.2 c with ht | ⟨hu, _⟩
      · exact Or.inl ht
      · exact Or.inr hu
    simp only [hnotSII, ↓reduceIte]
    have hex_lt : ∃ c₀ : (edgeSubgraph X E₁).ConnectedComponent,
        (Finset.univ.filter fun i : α ↦ f i = c₀).card <
          (Finset.univ.filter fun j : α ↦ g j = c₀).card := by
      by_contra hge
      push Not at hge
      have hsum_eq :
          ∑ c : (edgeSubgraph X E₁).ConnectedComponent,
            (Finset.univ.filter fun i : α ↦ f i = c).card =
          ∑ c : (edgeSubgraph X E₁).ConnectedComponent,
            (Finset.univ.filter fun j : α ↦ g j = c).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _),
          ← Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
      have hall := (Finset.sum_eq_sum_iff_of_le (fun c _ ↦ hge c)).mp hsum_eq.symm
      exact hbal fun c ↦ (hall c (Finset.mem_univ c)).symm
    obtain ⟨c₀, hlt⟩ := hex_lt
    rw [det_eq_zero_of_block_card_lt M f g hzero c₀ hlt, norm_zero]

end Lemmas25And26

/-! ### 2. Theorems 2.7 and 2.8: Principal Minors of `L(M_G)` and `Q(M_G)` -/

section Theorems27And28

variable {V : Type*}

/-- Finset of all `SI` edge sets `E₁ ⊆ E(X)` with respect to `V₁`. -/
noncomputable def substructureIFinset [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ : Finset V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact X.underlyingGraph.edgeFinset.powerset.filter (fun E₁ ↦ IsSubstructureI X V₁ E₁)

/-- Membership characterization of `substructureIFinset`. -/
@[simp] theorem mem_substructureIFinset [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ : Finset V) (E₁ : Finset (Sym2 V)) :
    E₁ ∈ substructureIFinset X V₁ ↔ IsSubstructureI X V₁ E₁ := by
  classical
  unfold substructureIFinset
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨((isSubstructureI_iff X V₁ E₁).mp h).1, h⟩⟩

/-- Finset of all `SII` edge sets `E₁ ⊆ E(X)` with respect to `V₁`. -/
noncomputable def substructureIIFinset [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ : Finset V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact X.underlyingGraph.edgeFinset.powerset.filter (fun E₁ ↦ IsSubstructureII X V₁ E₁)

/-- Membership characterization of `substructureIIFinset`. -/
@[simp] theorem mem_substructureIIFinset [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ : Finset V) (E₁ : Finset (Sym2 V)) :
    E₁ ∈ substructureIIFinset X V₁ ↔ IsSubstructureII X V₁ E₁ := by
  classical
  unfold substructureIIFinset
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨((isSubstructureII_iff X V₁ E₁).mp h).1, h⟩⟩

private lemma det_submatrix_mul_conjTranspose_eq_sum [DecidableEq V]
    {E : Finset (Sym2 V)} (M : Matrix V E ℂ) (V₁ : Finset V)
    (w : Finset (Sym2 V) → ℝ)
    (hw : ∀ (E₁ : Finset (Sym2 V)) (hsub : E₁ ⊆ E)
      (eV : Fin V₁.card ≃ V₁) (eE : Fin V₁.card ≃ E₁),
      ‖(Matrix.of fun i j : Fin V₁.card ↦ M (eV i).1 ⟨(eE j).1, hsub (eE j).2⟩).det‖ = w E₁) :
    ((M * Mᴴ).submatrix (Subtype.val : V₁ → V) Subtype.val).det =
      ∑ E₁ ∈ Finset.powersetCard V₁.card E, ((w E₁ : ℝ) ^ 2 : ℂ) := by
  classical
  let eV : Fin V₁.card ≃ V₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe V₁)).symm
  let eE : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let A : Matrix (Fin V₁.card) (Fin E.card) ℂ := Matrix.of fun i j ↦ M (eV i).1 (eE j)
  have hmul : ((M * Mᴴ).submatrix (Subtype.val : V₁ → V) Subtype.val).submatrix eV eV = A * Aᴴ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A,
      Matrix.of_apply]
    exact (eE.sum_comp (fun e : E ↦ M (eV i).1 e * star (M (eV j).1 e))).symm
  rw [← Matrix.det_submatrix_equiv_self eV, hmul, Matrix.det_mul_eq_sum_fin_orderEmb]
  let imgFin : (Fin V₁.card ↪o Fin E.card) → Finset (Sym2 V) :=
    fun emb ↦ Finset.univ.image (fun j : Fin V₁.card ↦ (eE (emb j)).1)
  have himg_mem : ∀ emb : Fin V₁.card ↪o Fin E.card,
      imgFin emb ∈ Finset.powersetCard V₁.card E := fun emb ↦ by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (eE (emb j)).2
    · rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
        emb.injective (eE.injective (Subtype.ext h))), Finset.card_fin]
  have himg_inj : ∀ emb₁ ∈ (Finset.univ : Finset (Fin V₁.card ↪o Fin E.card)),
      ∀ emb₂ ∈ (Finset.univ : Finset (Fin V₁.card ↪o Fin E.card)),
      imgFin emb₁ = imgFin emb₂ → emb₁ = emb₂ := by
    intro emb₁ _ emb₂ _ heq
    let s : Finset (Fin E.card) := Finset.univ.image emb₁
    have hs_eq : s = Finset.univ.image emb₂ := by
      ext k
      simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
      have hmem : (eE k).1 ∈ imgFin emb₁ ↔ (eE k).1 ∈ imgFin emb₂ := by rw [heq]
      simp only [imgFin, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      constructor
      · rintro ⟨j, rfl⟩
        obtain ⟨j', hj'⟩ := hmem.mp ⟨j, rfl⟩
        exact ⟨j', eE.injective (Subtype.ext hj')⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨j', hj'⟩ := hmem.mpr ⟨j, rfl⟩
        exact ⟨j', eE.injective (Subtype.ext hj')⟩
    have hcard_s : s.card = V₁.card := by
      rw [Finset.card_image_of_injective _ emb₁.injective, Finset.card_fin]
    have h1 : emb₁ = s.orderEmbOfFin hcard_s :=
      DFunLike.coe_injective <| Finset.orderEmbOfFin_unique hcard_s
        (fun j ↦ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) emb₁.strictMono
    have h2 : emb₂ = s.orderEmbOfFin hcard_s :=
      DFunLike.coe_injective <| Finset.orderEmbOfFin_unique hcard_s (fun j ↦ by
        rw [hs_eq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) emb₂.strictMono
    exact h1.trans h2.symm
  have himg_surj : ∀ E₁ ∈ Finset.powersetCard V₁.card E,
      ∃ emb, ∃ (_ : emb ∈ (Finset.univ : Finset (Fin V₁.card ↪o Fin E.card))),
        imgFin emb = E₁ := by
    intro E₁ hE₁
    rw [Finset.mem_powersetCard] at hE₁
    let s : Finset (Fin E.card) := E₁.attach.image (fun e ↦ eE.symm ⟨e.1, hE₁.1 e.2⟩)
    have hcard_s : s.card = V₁.card := by
      rw [Finset.card_image_of_injective E₁.attach (f := fun e : E₁ ↦ eE.symm ⟨e.1, hE₁.1 e.2⟩)
        (fun a b h ↦ Subtype.ext (congrArg (fun z : E ↦ z.1) (eE.symm.injective h))),
        Finset.card_attach, hE₁.2]
    refine ⟨s.orderEmbOfFin hcard_s, Finset.mem_univ _, ?_⟩
    ext x
    simp only [imgFin, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      have hj : s.orderEmbOfFin hcard_s j ∈ s := Finset.orderEmbOfFin_mem s hcard_s j
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp hj
      rw [← he, Equiv.apply_symm_apply]
      exact e.2
    · intro hx
      have hmem_s : eE.symm ⟨x, hE₁.1 hx⟩ ∈ s :=
        Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      have hrange : Set.range (s.orderEmbOfFin hcard_s) = (s : Set (Fin E.card)) :=
        Finset.range_orderEmbOfFin s hcard_s
      have hmem_r : eE.symm ⟨x, hE₁.1 hx⟩ ∈ Set.range (s.orderEmbOfFin hcard_s) := by
        rw [hrange]; exact hmem_s
      obtain ⟨j, hj⟩ := hmem_r
      exact ⟨j, by rw [hj, Equiv.apply_symm_apply]⟩
  refine Finset.sum_bij (fun emb _ ↦ imgFin emb) (fun emb _ ↦ himg_mem emb) himg_inj himg_surj ?_
  intro emb _
  have hconj : Aᴴ.submatrix emb id = (A.submatrix id emb)ᴴ := by
    ext i j; rfl
  rw [hconj, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj']
  have hsub : imgFin emb ⊆ E := (Finset.mem_powersetCard.mp (himg_mem emb)).1
  have hcard : (imgFin emb).card = V₁.card := (Finset.mem_powersetCard.mp (himg_mem emb)).2
  let eE_emb : Fin V₁.card ≃ imgFin emb :=
    Equiv.ofBijective
      (fun j ↦ ⟨(eE (emb j)).1, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩) <|
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun j₁ j₂ h ↦
          emb.injective (eE.injective (Subtype.ext (congrArg (fun z : imgFin emb ↦ z.1) h))),
          by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
  have hmat : A.submatrix id emb =
      Matrix.of fun i j : Fin V₁.card ↦ M (eV i).1 ⟨(eE_emb j).1, hsub (eE_emb j).2⟩ := by
    ext i j
    simp [A, eE_emb]
  rw [hmat, hw (imgFin emb) hsub eV eE_emb]

/-- **Theorem 2.7** (lines 375–381): for any vertex subset `V₁` of a finite mixed graph `X`,
the principal minor `det L(X)[V₁]` equals `∑ E₁ ∈ SI(V₁), 3 ^ γ₁ * 4 ^ γ₂`, where `γ₁` and `γ₂`
count the unicyclic components of class `Φ₂` and `Φ₃` in `edgeSubgraph X E₁`. -/
theorem det_hermitianLapSecond_principalMinor [Fintype V] [DecidableEq V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ : Finset V) :
    ((hermitianLapSecond X).submatrix (Subtype.val : V₁ → V) Subtype.val).det =
      ∑ E₁ ∈ substructureIFinset X V₁,
        ((3 : ℂ) ^ countPhiComps X V₁ E₁ .phi2 * (4 : ℂ) ^ countPhiComps X V₁ E₁ .phi3) := by
  classical
  obtain ⟨o⟩ := DigonOrientation.nonempty X
  rw [← incidenceS_mul_conjTranspose X o]
  let w : Finset (Sym2 V) → ℝ := fun E₁ ↦
    if IsSubstructureI X V₁ E₁ then
      (Real.sqrt 3) ^ countPhiComps X V₁ E₁ .phi2 * (2 : ℝ) ^ countPhiComps X V₁ E₁ .phi3
    else 0
  rw [det_submatrix_mul_conjTranspose_eq_sum (incidenceS X o) V₁ w (fun E₁ hsub eV eE ↦
    norm_det_isIncidenceS_substructure X (isIncidenceS_incidenceS X o) V₁ E₁ hsub eV eE)]
  have hsub_fin : substructureIFinset X V₁ ⊆
      Finset.powersetCard V₁.card X.underlyingGraph.edgeFinset := by
    intro E₁ hE₁
    rw [mem_substructureIFinset] at hE₁
    exact Finset.mem_powersetCard.mpr
      ⟨((isSubstructureI_iff X V₁ E₁).mp hE₁).1, (isSubstructureI_card_eq X hE₁).symm⟩
  rw [← Finset.sum_subset hsub_fin]
  · refine Finset.sum_congr rfl fun E₁ hE₁ ↦ ?_
    rw [mem_substructureIFinset] at hE₁
    simp only [w, hE₁, ↓reduceIte]
    rw [← Complex.ofReal_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hsq3 : (Real.sqrt 3) ^ (countPhiComps X V₁ E₁ .phi2 * 2) =
        (3 : ℝ) ^ countPhiComps X V₁ E₁ .phi2 := by
      rw [mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hsq2 : (2 : ℝ) ^ (countPhiComps X V₁ E₁ .phi3 * 2) =
        (4 : ℝ) ^ countPhiComps X V₁ E₁ .phi3 := by
      rw [mul_comm, pow_mul]; norm_num
    rw [hsq3, hsq2]
    push_cast
    rfl
  · intro E₁ _ hnot
    rw [mem_substructureIFinset] at hnot
    simp [w, hnot]

/-- **Theorem 2.8** (lines 383–389): for any vertex subset `V₁` of a finite mixed graph `X`,
the principal minor `det Q(X)[V₁]` equals `∑ E₁ ∈ SII(V₁), 3 ^ τ₁ * 4 ^ τ₂`, where `τ₁` and `τ₂`
count the unicyclic components of class `Ψ₂` and `Ψ₃` in `edgeSubgraph X E₁`. -/
theorem det_hermitianQuasiLapSecond_principalMinor [Fintype V] [DecidableEq V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (V₁ : Finset V) :
    ((hermitianQuasiLapSecond X).submatrix (Subtype.val : V₁ → V) Subtype.val).det =
      ∑ E₁ ∈ substructureIIFinset X V₁,
        ((3 : ℂ) ^ countPsiComps X V₁ E₁ .psi2 * (4 : ℂ) ^ countPsiComps X V₁ E₁ .psi3) := by
  classical
  rw [← incidenceT_mul_conjTranspose X]
  let w : Finset (Sym2 V) → ℝ := fun E₁ ↦
    if IsSubstructureII X V₁ E₁ then
      (Real.sqrt 3) ^ countPsiComps X V₁ E₁ .psi2 * (2 : ℝ) ^ countPsiComps X V₁ E₁ .psi3
    else 0
  rw [det_submatrix_mul_conjTranspose_eq_sum (incidenceT X) V₁ w (fun E₁ hsub eV eE ↦
    norm_det_isIncidenceT_substructure X (isIncidenceT_incidenceT X) V₁ E₁ hsub eV eE)]
  have hsub_fin : substructureIIFinset X V₁ ⊆
      Finset.powersetCard V₁.card X.underlyingGraph.edgeFinset := by
    intro E₁ hE₁
    rw [mem_substructureIIFinset] at hE₁
    exact Finset.mem_powersetCard.mpr
      ⟨((isSubstructureII_iff X V₁ E₁).mp hE₁).1, (isSubstructureII_card_eq X hE₁).symm⟩
  rw [← Finset.sum_subset hsub_fin]
  · refine Finset.sum_congr rfl fun E₁ hE₁ ↦ ?_
    rw [mem_substructureIIFinset] at hE₁
    simp only [w, hE₁, ↓reduceIte]
    rw [← Complex.ofReal_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hsq3 : (Real.sqrt 3) ^ (countPsiComps X V₁ E₁ .psi2 * 2) =
        (3 : ℝ) ^ countPsiComps X V₁ E₁ .psi2 := by
      rw [mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hsq2 : (2 : ℝ) ^ (countPsiComps X V₁ E₁ .psi3 * 2) =
        (4 : ℝ) ^ countPsiComps X V₁ E₁ .psi3 := by
      rw [mul_comm, pow_mul]; norm_num
    rw [hsq3, hsq2]
    push_cast
    rfl
  · intro E₁ _ hnot
    rw [mem_substructureIIFinset] at hnot
    simp [w, hnot]

end Theorems27And28

end Papers.arxiv_2207_07214
