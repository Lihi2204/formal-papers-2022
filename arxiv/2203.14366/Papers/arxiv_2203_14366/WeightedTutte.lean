module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14366.Defs
import Mathlib.Tactic.FinCases

/-!
# Weighted Tutte Polynomials and Harmonic Chromatic-Tutte Correspondence

Weighted and harmonic Tutte polynomials of matroids and graphic matroids, deletion-contraction
recurrences, the harmonic chromatic-Tutte relation, and the four-vertex, four-edge reference
example under standard Lean axioms (`arXiv:2203.14366`).

## Main declarations
- `cycleMatroid_rk_add_componentCount_restrict`,
  `ncard_vertexSet_eq_cycleMatroid_rank_add_componentCount`: graphic rank identities.
- `univTuttePoly_of_ground_eq_empty`, `univTuttePoly_of_isLoop`, `univTuttePoly_of_isColoop`,
  `univTuttePoly_of_isColoop_delete`, `univTuttePoly_of_not_isLoop_of_not_isColoop`, and
  `weightedTuttePoly` / `weightedTuttePolyWith` specializations: weighted Tutte recurrences.
- `weightedChromaticPoly_eq_weightedTuttePoly_aeval`,
  `eval_weightedChromaticPoly_eq_eval_weightedTuttePoly`: harmonic chromatic-Tutte relation.
- `tutteLinWeightFin4`, `weightedTuttePoly_exampleGraphG44`,
  `weightedTuttePoly_exampleGraphG44_of_mem_harmonicSpace`,
  `exampleGraphG44_weightedTuttePoly_ne_displayed_of_sum_ne_zero`,
  `exampleGraphG44_weightedTuttePoly_counterexample`: `exampleGraphG44` evaluation and
  discrepancy witness.

## Source correspondence (`main.tex`)
- `\label{Sec:WeightedTutte}`, `\label{Rem:rho_k}`: `cycleMatroid_rk_add_componentCount_restrict`,
  `ncard_vertexSet_eq_cycleMatroid_rank_add_componentCount`.
- `\label{Ex:WeightedTutte}`: `weightedTuttePoly_exampleGraphG44`,
  `weightedTuttePoly_exampleGraphG44_of_mem_harmonicSpace`,
  `exampleGraphG44_weightedTuttePoly_counterexample`.
- `\label{Prop:TutteInduc}`: `univTuttePoly_of_ground_eq_empty`, `univTuttePoly_of_isLoop`,
  `univTuttePoly_of_isColoop`, `univTuttePoly_of_not_isLoop_of_not_isColoop`.
- `\label{Thm:RelationChromTutte}`: `weightedChromaticPoly_eq_weightedTuttePoly_aeval`,
  `eval_weightedChromaticPoly_eq_eval_weightedTuttePoly`.

## Formalization notes
- In `\label{Ex:WeightedTutte}`, the displayed formula for $T_f(M_G(s); x, y)$ on $f \in
  \mathrm{Hom}_1(4)$ omits $(a_1 + a_2 + a_3 + a_4)(y - 1)$ from $A = E$ ($\rho(E) = 3$,
  $|E| - \rho(E) = 1$). On $\mathrm{Harm}_1(4)$ this term vanishes; for general homogeneous
  weights it is restored in `weightedTuttePoly_exampleGraphG44` and separated in
  `exampleGraphG44_weightedTuttePoly_counterexample`.
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson
open scoped Graph Matroid

/-! ### Graphic matroid rank and connected-component count identities -/

section CycleMatroidRank
variable {α β : Type*}

/-- For `A ⊆ E(G)` on finite `V(G)`, `G.cycleMatroid.rk A = V(G).ncard - c(G ↾ A)`. -/
theorem cycleMatroid_rk_eq_sub_componentCount_restrict {G : Graph α β} [Finite V(G)]
    {A : Set β} (hA : A ⊆ E(G)) :
    G.cycleMatroid.rk A = V(G).ncard - (G.restrict A).componentCount := by
  have := G.cycleMatroid_rk_add_componentCount_restrict hA; omega
/-- For `A ⊆ E(G)` on finite `V(G)`, `G.cycleMatroid.rk A + c(G ↾ A) = V(G).ncard`. -/
theorem cycleMatroid_rk_add_componentCount_restrict {G : Graph α β} [Finite V(G)]
    {A : Set β} (hA : A ⊆ E(G)) :
    G.cycleMatroid.rk A + (G.restrict A).componentCount = V(G).ncard :=
  G.cycleMatroid_rk_add_componentCount_restrict hA
/-- For any multigraph `G` on finite `V(G)`, `V(G).ncard = G.cycleMatroid.rank + c(G)`. -/
theorem ncard_vertexSet_eq_cycleMatroid_rank_add_componentCount (G : Graph α β) [Finite V(G)] :
    V(G).ncard = G.cycleMatroid.rank + G.componentCount :=
  G.cycleMatroid_rank_add_componentCount.symm
/-- For `A ⊆ E(G)` on finite `V(G)`, `G.cycleMatroid.rk A + c(G ↾ A) = rank + c(G)`. -/
theorem cycleMatroid_rk_add_componentCount_eq_rank_add_componentCount {G : Graph α β}
    [Finite V(G)] {A : Set β} (hA : A ⊆ E(G)) :
    G.cycleMatroid.rk A + (G.restrict A).componentCount =
      G.cycleMatroid.rank + G.componentCount :=
  (G.cycleMatroid_rk_add_componentCount_restrict hA).trans
    G.cycleMatroid_rank_add_componentCount.symm
end CycleMatroidRank

/-! ### Deletion-contraction recurrence for weighted Tutte polynomials -/

section WeightedTutteRecurrence

private noncomputable def powersetSdiffSingletonEquiv {β : Type*} {S : Set β} {e : β}
    (he : e ∈ S) :
    {B : Set β // B ⊆ S \ {e}} ⊕ {B : Set β // B ⊆ S \ {e}} ≃ {A : Set β // A ⊆ S} where
  toFun | Sum.inl B => ⟨B.1, B.2.trans Set.sdiff_subset⟩
        | Sum.inr B => ⟨insert e B.1, Set.insert_subset he (B.2.trans Set.sdiff_subset)⟩
  invFun A := by
    classical exact if heA : e ∈ A.1 then Sum.inr ⟨A.1 \ {e}, Set.sdiff_subset_sdiff A.2 .rfl⟩
      else Sum.inl ⟨A.1, Set.subset_sdiff.mpr ⟨A.2, Set.disjoint_singleton_right.mpr heA⟩⟩
  left_inv x := by
    classical rcases x with B | B <;> have heB : e ∉ B.1 := fun h ↦ (B.2 h).2 rfl
    · simp [heB]
    · simp [Set.insert_sdiff_self_of_notMem heB]
  right_inv A := by
    classical
    by_cases heA : e ∈ A.1
    · simp only [heA, ↓reduceDIte]; ext x
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨by rintro (rfl | ⟨hx, _⟩) <;> assumption,
        fun hx ↦ if hxe : x = e then Or.inl hxe else Or.inr ⟨hx, hxe⟩⟩
    · simp [heA]
private lemma finsum_powerset_sdiff_singleton {β R : Type*} [AddCommMonoid R] {S : Set β}
    (hS : S.Finite) {e : β} (he : e ∈ S) (g : Set β → R) :
    (∑ᶠ A : {A : Set β // A ⊆ S}, g A.1) = (∑ᶠ B : {B : Set β // B ⊆ S \ {e}}, g B.1) +
        ∑ᶠ B : {B : Set β // B ⊆ S \ {e}}, g (insert e B.1) := by
  have : Finite {A : Set β // A ⊆ S} := hS.powerset.to_subtype
  have : Finite {B : Set β // B ⊆ S \ {e}} := hS.sdiff.powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ S} := Fintype.ofFinite _
  let _ : Fintype {B : Set β // B ⊆ S \ {e}} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_equiv (powersetSdiffSingletonEquiv he)
      (Sum.elim (fun B ↦ g B.1) (fun B ↦ g (insert e B.1))) (fun A ↦ g A.1)
      (fun x ↦ by rcases x with B | B <;> rfl), Fintype.sum_sum_type]; rfl
private lemma mul_finsum_powerset {β R : Type*} [Semiring R] {S : Set β} (hS : S.Finite)
    (c : R) (g : {B : Set β // B ⊆ S} → R) :
    c * (∑ᶠ B : {B : Set β // B ⊆ S}, g B) = ∑ᶠ B : {B : Set β // B ⊆ S}, c * g B := by
  have : Finite {B : Set β // B ⊆ S} := hS.powerset.to_subtype
  let _ : Fintype {B : Set β // B ⊆ S} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_sum]
private lemma finsum_powerset_congr_set_eq {β R : Type*} [AddCommMonoid R] {S₁ S₂ : Set β}
    (hS : S₁ = S₂) (g : Set β → R) :
    (∑ᶠ A : {A : Set β // A ⊆ S₁}, g A.1) = ∑ᶠ A : {A : Set β // A ⊆ S₂}, g A.1 := by
  subst hS; rfl
private lemma rk_insert_loop {β : Type*} {M : Matroid β} [M.RankFinite] {e : β}
    (he : M.IsLoop e) (A : Set β) : M.rk (insert e A) = M.rk A :=
  (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) he.mem_ground).mp (he.mem_closure A)
private lemma rk_insert_coloop {β : Type*} {M : Matroid β} [M.RankFinite] {e : β}
    (he : M.IsColoop e) {A : Set β} (heA : e ∉ A) : M.rk (insert e A) = M.rk A + 1 := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' A
  have hbasis : M.IsBasis' (insert e I) (insert e A) := by
    rw [Matroid.isBasis'_iff_isBasis_inter_ground, Set.insert_inter_of_mem he.mem_ground]
    exact hI.isBasis_inter_ground.insert_isBasis_insert (he.insert_indep_of_indep hI.indep)
  rw [hbasis.rk_eq_ncard, hI.rk_eq_ncard,
    Set.ncard_insert_of_notMem (fun h ↦ heA (hI.subset h)) hI.indep.finite]
private lemma rk_add_nullity_subset {β : Type*} {M : Matroid β} [M.Finite] {A : Set β}
    (hA : A ⊆ M.E) : M.rk A + M.nullity A = A.ncard := by
  have hsub : A ∩ M.E = A := Set.inter_eq_self_of_subset_left hA
  simpa [hsub] using M.rk_add_nullity (X := A) (hsub.symm ▸ M.set_finite A hA)
private lemma corank_deleteElem_eq_of_not_isColoop {β : Type*} {M : Matroid β} {e : β}
    (hc : ¬ M.IsColoop e) {A : Set β} (hA : A ⊆ M.E \ {e}) :
    (M ＼ {e}).corank A = M.corank A := by
  rw [Matroid.corank_def, Matroid.corank_def, Matroid.deleteElem_rank_eq_of_not_isColoop hc,
    Matroid.delete_rk_eq, Set.sdiff_singleton_eq_self (fun h ↦ (hA h).2 rfl)]
private lemma nullity_deleteElem_eq {β : Type*} {M : Matroid β} {e : β} {A : Set β}
    (hA : A ⊆ M.E \ {e}) : (M ＼ {e}).nullity A = M.nullity A := by
  rw [Matroid.nullity_def, Matroid.nullity_def, Matroid.delete_ground,
    Set.inter_eq_self_of_subset_left hA,
    Set.inter_eq_self_of_subset_left (hA.trans Set.sdiff_subset), Matroid.delete_rk_eq,
    Set.sdiff_singleton_eq_self (fun h ↦ (hA h).2 rfl)]
private lemma corank_contractElem_eq {β : Type*} {M : Matroid β} [M.RankFinite] {e : β}
    (hl : M.IsNonloop e) (A : Set β) : (M ／ {e}).corank A = M.corank (insert e A) := by
  have h1 := M.contract_rk_add_rk_eq {e} A
  rw [Set.union_singleton, hl.indep.rk_eq_ncard, Set.ncard_singleton] at h1
  have := hl.contractElem_rank_add_one_eq
  have := (M ／ {e}).rk_add_corank A; have := M.rk_add_corank (insert e A); omega
private lemma nullity_contractElem_eq {β : Type*} {M : Matroid β} [M.Finite] {e : β}
    (hl : M.IsNonloop e) {A : Set β} (hA : A ⊆ M.E \ {e}) :
    (M ／ {e}).nullity A = M.nullity (insert e A) := by
  have h1 := M.contract_rk_add_rk_eq {e} A
  rw [Set.union_singleton, hl.indep.rk_eq_ncard, Set.ncard_singleton] at h1
  have h2 : (M ／ {e}).rk A + (M ／ {e}).nullity A = A.ncard :=
    rk_add_nullity_subset (M := M ／ {e}) (by rwa [Matroid.contract_ground])
  have h3 := rk_add_nullity_subset (M := M)
    (Set.insert_subset hl.mem_ground (hA.trans Set.sdiff_subset))
  rw [Set.ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl)
    (M.set_finite A (hA.trans Set.sdiff_subset))] at h3; omega
private lemma C_elem_labelImage_insert {β Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : Set β}
    (s : ↥S → Ω) (e : β) (B : Set β) :
    (MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s (insert e B))) :
        MvPolynomial (Fin 2) (SubsetUnionAlgebra Ω)) =
      MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
        MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s B)) := by
  rw [← Set.singleton_union, labelImage_union, ← SubsetUnionAlgebra.elem_mul, map_mul]
private lemma mapMvPoly_X_sub_one_mul {Ω : Type*} [DecidableEq Ω] (w : Finset Ω → ℝ)
    (i : Fin 2) (p : MvPolynomial (Fin 2) (SubsetUnionAlgebra Ω)) :
    SubsetUnionAlgebra.mapMvPoly w ((MvPolynomial.X i - 1) * p) =
      (MvPolynomial.X i - 1) * SubsetUnionAlgebra.mapMvPoly w p := by
  have hX : (MvPolynomial.X i - 1 : MvPolynomial (Fin 2) (SubsetUnionAlgebra Ω)) =
      MvPolynomial.map (algebraMap ℝ (SubsetUnionAlgebra Ω)) (MvPolynomial.X i - 1) := by simp
  rw [hX, SubsetUnionAlgebra.mapMvPoly_mul_real_poly]
private noncomputable abbrev univTutteTerm {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : Matroid β) (s : ↥M.E → Ω) (X : Set β) : MvPolynomial (Fin 2) (SubsetUnionAlgebra Ω) :=
  MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s X)) *
    (MvPolynomial.X 0 - 1) ^ M.corank X * (MvPolynomial.X 1 - 1) ^ M.nullity X

variable {β Ω : Type*} [Fintype Ω]

/-- On any matroid with empty ground set `M.E = ∅`, `univTuttePoly M s = 1`. -/
theorem univTuttePoly_of_ground_eq_empty [DecidableEq Ω] {M : Matroid β} (hE : M.E = ∅)
    (s : ↥M.E → Ω) : univTuttePoly M s = 1 := by
  have hrank : M.rank = 0 := by rw [← M.rk_ground, hE, M.rk_empty]
  let _ : Unique {A : Set β // A ⊆ M.E} :=
    ⟨⟨⟨∅, Set.empty_subset _⟩⟩, fun A ↦ Subtype.ext (Set.eq_empty_of_subset (hE ▸ A.2) rfl)⟩
  rw [univTuttePoly_def, finsum_eq_sum_of_fintype, Fintype.sum_unique]
  change univTutteTerm M s ∅ = 1
  rw [univTutteTerm, labelImage_empty, SubsetUnionAlgebra.elem_empty, map_one, M.corank_empty,
    hrank, M.nullity_empty, pow_zero, pow_zero, mul_one, mul_one]
/-- On `Matroid.emptyOn β`, `univTuttePoly` equals `1`. -/
@[simp] theorem univTuttePoly_emptyOn [DecidableEq Ω] (s : ↥(Matroid.emptyOn β).E → Ω) :
    univTuttePoly (Matroid.emptyOn β) s = 1 :=
  univTuttePoly_of_ground_eq_empty Matroid.emptyOn_ground s
/-- On any matroid with empty ground set `M.E = ∅`, `weightedTuttePolyWith w M s = C (w ∅)`. -/
theorem weightedTuttePolyWith_of_ground_eq_empty (w : Finset Ω → ℝ) {M : Matroid β}
    (hE : M.E = ∅) (s : ↥M.E → Ω) : weightedTuttePolyWith w M s = MvPolynomial.C (w ∅) := by
  classical rw [weightedTuttePolyWith_def, univTuttePoly_of_ground_eq_empty hE,
    SubsetUnionAlgebra.mapMvPoly_one]
/-- On any matroid with `M.E = ∅`, `weightedTuttePoly f M s = C (upwardExt f ∅)`. -/
theorem weightedTuttePoly_of_ground_eq_empty {d : ℕ} (f : Space Ω d) {M : Matroid β}
    (hE : M.E = ∅) (s : ↥M.E → Ω) :
    weightedTuttePoly f M s = MvPolynomial.C (upwardExt f ∅) := by
  rw [weightedTuttePoly_def, weightedTuttePolyWith_of_ground_eq_empty (upwardExt f) hE s]
/-- On `Matroid.emptyOn β`, `weightedTuttePoly f` equals `MvPolynomial.C (upwardExt f ∅)`. -/
@[simp] theorem weightedTuttePoly_emptyOn {d : ℕ} (f : Space Ω d)
    (s : ↥(Matroid.emptyOn β).E → Ω) :
    weightedTuttePoly f (Matroid.emptyOn β) s = MvPolynomial.C (upwardExt f ∅) :=
  weightedTuttePoly_of_ground_eq_empty f Matroid.emptyOn_ground s

/-- Loop recurrence for `univTuttePoly` at a loop `e` of a finite matroid `M`. -/
theorem univTuttePoly_of_isLoop [DecidableEq Ω] {M : Matroid β} [M.Finite] {e : β}
    (he : M.IsLoop e) (s : ↥M.E → Ω) :
    univTuttePoly M s = univTuttePoly (M ＼ {e}) (matroidDeleteLabel s {e}) +
      (MvPolynomial.X 1 - 1) * MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
        univTuttePoly (M ＼ {e}) (matroidDeleteLabel s {e}) := by
  rw [univTuttePoly_def,
    finsum_powerset_sdiff_singleton M.ground_finite he.mem_ground (univTutteTerm M s),
    univTuttePoly_def, finsum_powerset_congr_set_eq (Matroid.delete_ground M {e})
      (univTutteTerm (M ＼ {e}) (matroidDeleteLabel s {e})),
    mul_finsum_powerset M.ground_finite.sdiff]
  congr 1
  · exact finsum_congr fun B ↦ by
      rw [univTutteTerm, univTutteTerm, labelImage_matroidDeleteLabel s B.2,
        corank_deleteElem_eq_of_not_isColoop he.not_isColoop B.2, nullity_deleteElem_eq B.2]
  · refine finsum_congr fun B ↦ ?_
    have hrk : M.rk (insert e B.1) = M.rk B.1 := rk_insert_loop he B.1
    have hcorank : M.corank (insert e B.1) = (M ＼ {e}).corank B.1 := by
      rw [corank_deleteElem_eq_of_not_isColoop he.not_isColoop B.2, Matroid.corank_def,
        Matroid.corank_def, hrk]
    have hnull : M.nullity (insert e B.1) = (M ＼ {e}).nullity B.1 + 1 := by
      rw [nullity_deleteElem_eq B.2]
      have h1 := rk_add_nullity_subset (M := M) (B.2.trans Set.sdiff_subset)
      have h2 := rk_add_nullity_subset (M := M)
        (Set.insert_subset he.mem_ground (B.2.trans Set.sdiff_subset))
      rw [Set.ncard_insert_of_notMem (fun h ↦ (B.2 h).2 rfl)
        (M.set_finite B.1 (B.2.trans Set.sdiff_subset)), hrk] at h2; omega
    rw [univTutteTerm, univTutteTerm, C_elem_labelImage_insert,
      labelImage_matroidDeleteLabel s B.2, hcorank, hnull, pow_succ]; ring
/-- Loop recurrence for `weightedTuttePolyWith` at a loop `e` of a finite matroid `M`. -/
theorem weightedTuttePolyWith_of_isLoop [DecidableEq Ω] (w : Finset Ω → ℝ) {M : Matroid β}
    [M.Finite] {e : β} (he : M.IsLoop e) (s : ↥M.E → Ω) :
    weightedTuttePolyWith w M s = weightedTuttePolyWith w (M ＼ {e}) (matroidDeleteLabel s {e}) +
      (MvPolynomial.X 1 - 1) * weightedTuttePolyWith
        (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) w) (M ＼ {e})
        (matroidDeleteLabel s {e}) := by
  rw [weightedTuttePolyWith_def, weightedTuttePolyWith_def, weightedTuttePolyWith_def,
    univTuttePoly_of_isLoop he s, map_add, mul_assoc, mapMvPoly_X_sub_one_mul,
    SubsetUnionAlgebra.mapMvPoly_C_elem_mul]
/-- Loop recurrence for `weightedTuttePoly` at a loop `e` via `mapMvPoly (upwardExt f)`. -/
theorem weightedTuttePoly_of_isLoop [DecidableEq Ω] {d : ℕ} (f : Space Ω d) {M : Matroid β}
    [M.Finite] {e : β} (he : M.IsLoop e) (s : ↥M.E → Ω) :
    weightedTuttePoly f M s = weightedTuttePoly f (M ＼ {e}) (matroidDeleteLabel s {e}) +
      (MvPolynomial.X 1 - 1) * SubsetUnionAlgebra.mapMvPoly (upwardExt f)
        (MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
          univTuttePoly (M ＼ {e}) (matroidDeleteLabel s {e})) := by
  rw [weightedTuttePoly_def, weightedTuttePoly_def, weightedTuttePolyWith_def,
    weightedTuttePolyWith_def, univTuttePoly_of_isLoop he s, map_add, mul_assoc,
    mapMvPoly_X_sub_one_mul]
/-- Loop recurrence for `weightedTuttePoly` at a loop `e` via `shiftWeight`. -/
theorem weightedTuttePoly_of_isLoop_shiftWeight [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {M : Matroid β} [M.Finite] {e : β} (he : M.IsLoop e) (s : ↥M.E → Ω) :
    weightedTuttePoly f M s = weightedTuttePoly f (M ＼ {e}) (matroidDeleteLabel s {e}) +
      (MvPolynomial.X 1 - 1) * weightedTuttePolyWith
        (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f)) (M ＼ {e})
        (matroidDeleteLabel s {e}) := by
  rw [weightedTuttePoly_def, weightedTuttePoly_def,
    weightedTuttePolyWith_of_isLoop (upwardExt f) he s]

private lemma univTuttePoly_congr_matroid_eq [DecidableEq Ω] {M₁ M₂ : Matroid β}
    (hM : M₁ = M₂) {s₁ : ↥M₁.E → Ω} {s₂ : ↥M₂.E → Ω}
    (hs : ∀ (x : β) (hx₁ : x ∈ M₁.E) (hx₂ : x ∈ M₂.E), s₁ ⟨x, hx₁⟩ = s₂ ⟨x, hx₂⟩) :
    univTuttePoly M₁ s₁ = univTuttePoly M₂ s₂ := by
  subst hM; obtain rfl : s₁ = s₂ := funext fun ⟨x, hx⟩ ↦ hs x hx hx; rfl
/-- At a coloop `e`, contracting and deleting `e` give equal `univTuttePoly`. -/
theorem univTuttePoly_contract_eq_delete_of_isColoop [DecidableEq Ω] {M : Matroid β} {e : β}
    (he : M.IsColoop e) (s : ↥M.E → Ω) :
    univTuttePoly (M ／ {e}) (matroidContractLabel s {e}) =
      univTuttePoly (M ＼ {e}) (matroidDeleteLabel s {e}) :=
  univTuttePoly_congr_matroid_eq
    (Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr he))
    fun _ _ _ ↦ by rw [matroidContractLabel_apply, matroidDeleteLabel_apply]
/-- At a coloop `e`, contracting and deleting `e` give equal `weightedTuttePolyWith`. -/
theorem weightedTuttePolyWith_contract_eq_delete_of_isColoop (w : Finset Ω → ℝ) {M : Matroid β}
    {e : β} (he : M.IsColoop e) (s : ↥M.E → Ω) :
    weightedTuttePolyWith w (M ／ {e}) (matroidContractLabel s {e}) =
      weightedTuttePolyWith w (M ＼ {e}) (matroidDeleteLabel s {e}) := by
  classical rw [weightedTuttePolyWith_def, weightedTuttePolyWith_def,
    univTuttePoly_contract_eq_delete_of_isColoop he s]
/-- At a coloop `e`, contracting and deleting `e` give equal `weightedTuttePoly`. -/
theorem weightedTuttePoly_contract_eq_delete_of_isColoop {d : ℕ} (f : Space Ω d) {M : Matroid β}
    {e : β} (he : M.IsColoop e) (s : ↥M.E → Ω) :
    weightedTuttePoly f (M ／ {e}) (matroidContractLabel s {e}) =
      weightedTuttePoly f (M ＼ {e}) (matroidDeleteLabel s {e}) := by
  rw [weightedTuttePoly_def, weightedTuttePoly_def,
    weightedTuttePolyWith_contract_eq_delete_of_isColoop (upwardExt f) he s]

/-- Coloop recurrence for `univTuttePoly` at a coloop `e` in contraction form. -/
theorem univTuttePoly_of_isColoop [DecidableEq Ω] {M : Matroid β} [M.Finite] {e : β}
    (he : M.IsColoop e) (s : ↥M.E → Ω) :
    univTuttePoly M s =
      (MvPolynomial.X 0 - 1) * univTuttePoly (M ／ {e}) (matroidContractLabel s {e}) +
        MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
          univTuttePoly (M ／ {e}) (matroidContractLabel s {e}) := by
  rw [univTuttePoly_def,
    finsum_powerset_sdiff_singleton M.ground_finite he.mem_ground (univTutteTerm M s),
    univTuttePoly_def, finsum_powerset_congr_set_eq (Matroid.contract_ground M {e})
      (univTutteTerm (M ／ {e}) (matroidContractLabel s {e})),
    mul_finsum_powerset M.ground_finite.sdiff, mul_finsum_powerset M.ground_finite.sdiff]
  congr 1
  · refine finsum_congr fun B ↦ ?_
    have hrk : M.rk (insert e B.1) = M.rk B.1 + 1 :=
      rk_insert_coloop he fun h ↦ (B.2 h).2 rfl
    have hcorank : M.corank B.1 = (M ／ {e}).corank B.1 + 1 := by
      have := corank_contractElem_eq he.isNonloop B.1
      have := M.rk_add_corank B.1; have := M.rk_add_corank (insert e B.1); omega
    have hnull : M.nullity B.1 = (M ／ {e}).nullity B.1 := by
      have := nullity_contractElem_eq he.isNonloop B.2
      have := rk_add_nullity_subset (M := M) (B.2.trans Set.sdiff_subset)
      have h3 := rk_add_nullity_subset (M := M)
        (Set.insert_subset he.mem_ground (B.2.trans Set.sdiff_subset))
      rw [Set.ncard_insert_of_notMem (fun h ↦ (B.2 h).2 rfl)
        (M.set_finite B.1 (B.2.trans Set.sdiff_subset)), hrk] at h3; omega
    rw [univTutteTerm, univTutteTerm, labelImage_matroidContractLabel s B.2, hcorank, hnull,
      pow_succ]; ring
  · exact finsum_congr fun B ↦ by
      rw [univTutteTerm, univTutteTerm, C_elem_labelImage_insert,
        labelImage_matroidContractLabel s B.2, ← corank_contractElem_eq he.isNonloop B.1,
        ← nullity_contractElem_eq he.isNonloop B.2]; ring
/-- Coloop recurrence for `univTuttePoly` at a coloop `e` in deletion form. -/
theorem univTuttePoly_of_isColoop_delete [DecidableEq Ω] {M : Matroid β} [M.Finite] {e : β}
    (he : M.IsColoop e) (s : ↥M.E → Ω) :
    univTuttePoly M s =
      (MvPolynomial.X 0 - 1) * univTuttePoly (M ＼ {e}) (matroidDeleteLabel s {e}) +
        MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
          univTuttePoly (M ＼ {e}) (matroidDeleteLabel s {e}) := by
  rw [univTuttePoly_of_isColoop he s, univTuttePoly_contract_eq_delete_of_isColoop he s]
/-- Coloop recurrence for `weightedTuttePolyWith` at a coloop `e` in contraction form. -/
theorem weightedTuttePolyWith_of_isColoop [DecidableEq Ω] (w : Finset Ω → ℝ) {M : Matroid β}
    [M.Finite] {e : β} (he : M.IsColoop e) (s : ↥M.E → Ω) :
    weightedTuttePolyWith w M s =
      (MvPolynomial.X 0 - 1) * weightedTuttePolyWith w (M ／ {e}) (matroidContractLabel s {e}) +
        weightedTuttePolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) w) (M ／ {e})
          (matroidContractLabel s {e}) := by
  rw [weightedTuttePolyWith_def, weightedTuttePolyWith_def, weightedTuttePolyWith_def,
    univTuttePoly_of_isColoop he s, map_add, mapMvPoly_X_sub_one_mul,
    SubsetUnionAlgebra.mapMvPoly_C_elem_mul]
/-- Coloop recurrence for `weightedTuttePolyWith` at a coloop `e` in deletion form. -/
theorem weightedTuttePolyWith_of_isColoop_delete [DecidableEq Ω] (w : Finset Ω → ℝ)
    {M : Matroid β} [M.Finite] {e : β} (he : M.IsColoop e) (s : ↥M.E → Ω) :
    weightedTuttePolyWith w M s =
      (MvPolynomial.X 0 - 1) * weightedTuttePolyWith w (M ＼ {e}) (matroidDeleteLabel s {e}) +
        weightedTuttePolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) w) (M ＼ {e})
          (matroidDeleteLabel s {e}) := by
  rw [weightedTuttePolyWith_of_isColoop w he s,
    weightedTuttePolyWith_contract_eq_delete_of_isColoop _ he s,
    weightedTuttePolyWith_contract_eq_delete_of_isColoop _ he s]
/-- Coloop recurrence for `weightedTuttePoly` in contraction form via `mapMvPoly`. -/
theorem weightedTuttePoly_of_isColoop [DecidableEq Ω] {d : ℕ} (f : Space Ω d) {M : Matroid β}
    [M.Finite] {e : β} (he : M.IsColoop e) (s : ↥M.E → Ω) :
    weightedTuttePoly f M s =
      (MvPolynomial.X 0 - 1) * weightedTuttePoly f (M ／ {e}) (matroidContractLabel s {e}) +
        SubsetUnionAlgebra.mapMvPoly (upwardExt f)
          (MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
            univTuttePoly (M ／ {e}) (matroidContractLabel s {e})) := by
  rw [weightedTuttePoly_def, weightedTuttePoly_def, weightedTuttePolyWith_def,
    weightedTuttePolyWith_def, univTuttePoly_of_isColoop he s, map_add, mapMvPoly_X_sub_one_mul]
/-- Coloop recurrence for `weightedTuttePoly` in deletion form via `mapMvPoly`. -/
theorem weightedTuttePoly_of_isColoop_delete [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {M : Matroid β} [M.Finite] {e : β} (he : M.IsColoop e) (s : ↥M.E → Ω) :
    weightedTuttePoly f M s =
      (MvPolynomial.X 0 - 1) * weightedTuttePoly f (M ＼ {e}) (matroidDeleteLabel s {e}) +
        SubsetUnionAlgebra.mapMvPoly (upwardExt f)
          (MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
            univTuttePoly (M ＼ {e}) (matroidDeleteLabel s {e})) := by
  rw [weightedTuttePoly_of_isColoop f he s,
    weightedTuttePoly_contract_eq_delete_of_isColoop f he s,
    univTuttePoly_contract_eq_delete_of_isColoop he s]
/-- Coloop recurrence for `weightedTuttePoly` in contraction form via `shiftWeight`. -/
theorem weightedTuttePoly_of_isColoop_shiftWeight [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {M : Matroid β} [M.Finite] {e : β} (he : M.IsColoop e) (s : ↥M.E → Ω) :
    weightedTuttePoly f M s =
      (MvPolynomial.X 0 - 1) * weightedTuttePoly f (M ／ {e}) (matroidContractLabel s {e}) +
        weightedTuttePolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (M ／ {e}) (matroidContractLabel s {e}) := by
  rw [weightedTuttePoly_def, weightedTuttePoly_def,
    weightedTuttePolyWith_of_isColoop (upwardExt f) he s]
/-- Coloop recurrence for `weightedTuttePoly` in deletion form via `shiftWeight`. -/
theorem weightedTuttePoly_of_isColoop_delete_shiftWeight [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {M : Matroid β} [M.Finite] {e : β} (he : M.IsColoop e) (s : ↥M.E → Ω) :
    weightedTuttePoly f M s =
      (MvPolynomial.X 0 - 1) * weightedTuttePoly f (M ＼ {e}) (matroidDeleteLabel s {e}) +
        weightedTuttePolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (M ＼ {e}) (matroidDeleteLabel s {e}) := by
  rw [weightedTuttePoly_def, weightedTuttePoly_def,
    weightedTuttePolyWith_of_isColoop_delete (upwardExt f) he s]

/-- Deletion-contraction recurrence for `univTuttePoly` at `e ∈ M.E` neither loop nor coloop. -/
theorem univTuttePoly_of_not_isLoop_of_not_isColoop [DecidableEq Ω] {M : Matroid β} [M.Finite]
    {e : β} (he : e ∈ M.E) (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) (s : ↥M.E → Ω) :
    univTuttePoly M s = univTuttePoly (M ＼ {e}) (matroidDeleteLabel s {e}) +
      MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
        univTuttePoly (M ／ {e}) (matroidContractLabel s {e}) := by
  have hnl : M.IsNonloop e := Matroid.isNonloop_of_not_isLoop he hl
  rw [univTuttePoly_def, finsum_powerset_sdiff_singleton M.ground_finite he (univTutteTerm M s),
    univTuttePoly_def, univTuttePoly_def,
    finsum_powerset_congr_set_eq (Matroid.delete_ground M {e})
      (univTutteTerm (M ＼ {e}) (matroidDeleteLabel s {e})),
    finsum_powerset_congr_set_eq (Matroid.contract_ground M {e})
      (univTutteTerm (M ／ {e}) (matroidContractLabel s {e})),
    mul_finsum_powerset M.ground_finite.sdiff]
  congr 1
  · exact finsum_congr fun B ↦ by
      rw [univTutteTerm, univTutteTerm, labelImage_matroidDeleteLabel s B.2,
        corank_deleteElem_eq_of_not_isColoop hc B.2, nullity_deleteElem_eq B.2]
  · exact finsum_congr fun B ↦ by
      rw [univTutteTerm, univTutteTerm, C_elem_labelImage_insert,
        labelImage_matroidContractLabel s B.2, ← corank_contractElem_eq hnl B.1,
        ← nullity_contractElem_eq hnl B.2]; ring
/-- Deletion-contraction recurrence for `weightedTuttePolyWith` at ordinary `e ∈ M.E`. -/
theorem weightedTuttePolyWith_of_not_isLoop_of_not_isColoop [DecidableEq Ω] (w : Finset Ω → ℝ)
    {M : Matroid β} [M.Finite] {e : β} (he : e ∈ M.E) (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e)
    (s : ↥M.E → Ω) :
    weightedTuttePolyWith w M s = weightedTuttePolyWith w (M ＼ {e}) (matroidDeleteLabel s {e}) +
      weightedTuttePolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) w) (M ／ {e})
        (matroidContractLabel s {e}) := by
  rw [weightedTuttePolyWith_def, weightedTuttePolyWith_def, weightedTuttePolyWith_def,
    univTuttePoly_of_not_isLoop_of_not_isColoop he hl hc s, map_add,
    SubsetUnionAlgebra.mapMvPoly_C_elem_mul]
/-- Deletion-contraction recurrence for `weightedTuttePoly` at ordinary `e ∈ M.E`. -/
theorem weightedTuttePoly_of_not_isLoop_of_not_isColoop [DecidableEq Ω] {d : ℕ} (f : Space Ω d)
    {M : Matroid β} [M.Finite] {e : β} (he : e ∈ M.E) (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e)
    (s : ↥M.E → Ω) :
    weightedTuttePoly f M s = weightedTuttePoly f (M ＼ {e}) (matroidDeleteLabel s {e}) +
      SubsetUnionAlgebra.mapMvPoly (upwardExt f)
        (MvPolynomial.C (SubsetUnionAlgebra.elem (labelImage s {e})) *
          univTuttePoly (M ／ {e}) (matroidContractLabel s {e})) := by
  rw [weightedTuttePoly_def, weightedTuttePoly_def, weightedTuttePolyWith_def,
    weightedTuttePolyWith_def, univTuttePoly_of_not_isLoop_of_not_isColoop he hl hc s, map_add]
/-- Shifted-weight deletion-contraction recurrence for `weightedTuttePoly` at ordinary `e`. -/
theorem weightedTuttePoly_of_not_isLoop_of_not_isColoop_shiftWeight [DecidableEq Ω] {d : ℕ}
    (f : Space Ω d) {M : Matroid β} [M.Finite] {e : β} (he : e ∈ M.E) (hl : ¬ M.IsLoop e)
    (hc : ¬ M.IsColoop e) (s : ↥M.E → Ω) :
    weightedTuttePoly f M s = weightedTuttePoly f (M ＼ {e}) (matroidDeleteLabel s {e}) +
      weightedTuttePolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
        (M ／ {e}) (matroidContractLabel s {e}) := by
  rw [weightedTuttePoly_def, weightedTuttePoly_def,
    weightedTuttePolyWith_of_not_isLoop_of_not_isColoop (upwardExt f) he hl hc s]
end WeightedTutteRecurrence

/-! ### Correspondence between harmonic chromatic and harmonic Tutte polynomials -/

section HarmonicChromaticTutte

/-- Polynomial identity relating `weightedChromaticPoly f G (⇑s)` to
`weightedTuttePoly f G.cycleMatroid` evaluated at `(1 - X, 0)` for `f ∈ harmonicSpace Ω d` and
bijective `s : ↥E(G) ≃ Ω`. -/
theorem weightedChromaticPoly_eq_weightedTuttePoly_aeval {α β Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] {d : ℕ} {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d)
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    weightedChromaticPoly f G (⇑s) =
      (-1 : Polynomial ℝ) ^ (G.cycleMatroid.rank + d) * Polynomial.X ^ G.componentCount *
        MvPolynomial.aeval ![1 - Polynomial.X, 0]
          (weightedTuttePoly f G.cycleMatroid (⇑(cycleMatroidLabelEquiv s))) := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  rw [weightedChromaticPoly_eq_finsum, weightedTuttePoly_eq_finsum,
    finsum_powerset_congr_set_eq G.cycleMatroid_ground (fun X ↦
      MvPolynomial.C (upwardExt f (labelImage (⇑(cycleMatroidLabelEquiv s)) X)) *
        (MvPolynomial.X 0 - 1) ^ G.cycleMatroid.corank X *
        (MvPolynomial.X 1 - 1) ^ G.cycleMatroid.nullity X),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [coe_cycleMatroidLabelEquiv, labelImage_cycleMatroidLabel, labelImage_sdiff_of_equiv s A.1,
    upwardExt_compl_of_mem_harmonicSpace hf (labelImage (⇑s) A.1),
    G.componentCount_restrict_eq_add_cycleMatroid_corank A.2]
  simp only [map_mul, map_pow, map_sub, map_neg, map_one, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_sub_cancel_left, zero_sub]
  have hnegX : (-Polynomial.X : Polynomial ℝ) ^ G.cycleMatroid.corank A.1 =
      (-1 : Polynomial ℝ) ^ G.cycleMatroid.corank A.1 *
        Polynomial.X ^ G.cycleMatroid.corank A.1 := by
    rw [show (-Polynomial.X : Polynomial ℝ) = (-1) * Polynomial.X by ring, mul_pow]
  have h1 := G.cycleMatroid.rk_add_corank A.1
  have h2 : G.cycleMatroid.rk A.1 + G.cycleMatroid.nullity A.1 = A.1.ncard :=
    rk_add_nullity_subset (M := G.cycleMatroid) (by rw [G.cycleMatroid_ground]; exact A.2)
  have hsign : (-1 : Polynomial ℝ) ^ G.cycleMatroid.rank *
        (-1 : Polynomial ℝ) ^ G.cycleMatroid.corank A.1 *
        (-1 : Polynomial ℝ) ^ G.cycleMatroid.nullity A.1 = (-1 : Polynomial ℝ) ^ A.1.ncard := by
    rw [← pow_add, ← pow_add,
      show G.cycleMatroid.rank + G.cycleMatroid.corank A.1 + G.cycleMatroid.nullity A.1 =
        A.1.ncard + 2 * G.cycleMatroid.corank A.1 by omega, pow_add, pow_mul]; simp
  rw [pow_add (-1 : Polynomial ℝ) G.cycleMatroid.rank d, pow_add Polynomial.X, hnegX, ← hsign]
  ring
/-- Scalar evaluation of the harmonic chromatic-Tutte relation at any `lam : ℝ`. -/
theorem eval_weightedChromaticPoly_eq_eval_weightedTuttePoly {α β Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] {d : ℕ} {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d)
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (lam : ℝ) :
    (weightedChromaticPoly f G (⇑s)).eval lam =
      (-1 : ℝ) ^ (G.cycleMatroid.rank + d) * lam ^ G.componentCount *
        MvPolynomial.eval ![1 - lam, 0]
          (weightedTuttePoly f G.cycleMatroid (⇑(cycleMatroidLabelEquiv s))) := by
  have hcomp : ∀ p : MvPolynomial (Fin 2) ℝ,
      (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℝ)] p).eval lam =
        MvPolynomial.eval ![1 - lam, 0] p := fun p ↦ by
    change Polynomial.aeval lam
      (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℝ)] p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hv : (fun i : Fin 2 ↦ Polynomial.aeval lam
        (![1 - Polynomial.X, (0 : Polynomial ℝ)] i)) = ![1 - lam, 0] := by
      ext i; fin_cases i <;> simp
    rw [hv, MvPolynomial.aeval_eq_eval]
  rw [weightedChromaticPoly_eq_weightedTuttePoly_aeval hf G s, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_X_pow, hcomp]
end HarmonicChromaticTutte

/-! ### Explicit weighted Tutte polynomial and counterexample on `exampleGraphG44` -/

section ExampleGraphG44Tutte

/-- Explicit degree-`1` homogeneous function on `Fin 4` taking values `a₁, a₂, a₃, a₄` on
`{0}, {1}, {2}, {3}`. -/
noncomputable def tutteLinWeightFin4 (a₁ a₂ a₃ a₄ : ℝ) : Space (Fin 4) 1 :=
  WithLp.toLp 2 fun Z ↦ if (0 : Fin 4) ∈ Z.1 then a₁ else if (1 : Fin 4) ∈ Z.1 then a₂
    else if (2 : Fin 4) ∈ Z.1 then a₃ else a₄
/-- Definitional expansion of `tutteLinWeightFin4`. -/
theorem tutteLinWeightFin4_def (a₁ a₂ a₃ a₄ : ℝ) :
    tutteLinWeightFin4 a₁ a₂ a₃ a₄ = WithLp.toLp 2 fun Z ↦
      if (0 : Fin 4) ∈ Z.1 then a₁ else if (1 : Fin 4) ∈ Z.1 then a₂
      else if (2 : Fin 4) ∈ Z.1 then a₃ else a₄ := by rfl
/-- Value of `tutteLinWeightFin4` on `{i}` for `i : Fin 4`. -/
@[simp] theorem tutteLinWeightFin4_singleton (a₁ a₂ a₃ a₄ : ℝ) (i : Fin 4) :
    tutteLinWeightFin4 a₁ a₂ a₃ a₄ ⟨{i}, card_singleton i⟩ =
      match i with | 0 => a₁ | 1 => a₂ | 2 => a₃ | 3 => a₄ := by
  fin_cases i <;> simp [tutteLinWeightFin4_def]

private lemma eq_tutteLinWeightFin4 (f : Space (Fin 4) 1) :
    f = tutteLinWeightFin4 (f ⟨{0}, card_singleton 0⟩) (f ⟨{1}, card_singleton 1⟩)
      (f ⟨{2}, card_singleton 2⟩) (f ⟨{3}, card_singleton 3⟩) := by
  ext Z; obtain ⟨i, hi⟩ := card_eq_one.mp Z.2
  obtain rfl : Z = ⟨{i}, card_singleton i⟩ := Subtype.ext hi; fin_cases i <;> simp
private noncomputable def sliceOneFin4Equiv : Fin 4 ≃ Slice (Fin 4) 1 where
  toFun i := ⟨{i}, card_singleton i⟩
  invFun Z := (card_eq_one.mp Z.2).choose
  left_inv i := singleton_injective (card_eq_one.mp (card_singleton i)).choose_spec.symm
  right_inv Z := Subtype.ext (card_eq_one.mp Z.2).choose_spec.symm
private lemma upwardExt_tutteLinWeightFin4 (a₁ a₂ a₃ a₄ : ℝ) (S : Finset (Fin 4)) :
    upwardExt (tutteLinWeightFin4 a₁ a₂ a₃ a₄) S =
      (if (0 : Fin 4) ∈ S then a₁ else 0) + (if (1 : Fin 4) ∈ S then a₂ else 0) +
        (if (2 : Fin 4) ∈ S then a₃ else 0) + (if (3 : Fin 4) ∈ S then a₄ else 0) := by
  rw [upwardExt_def, ← Fintype.sum_equiv sliceOneFin4Equiv
    (fun i : Fin 4 ↦
      if i ∈ S then tutteLinWeightFin4 a₁ a₂ a₃ a₄ ⟨{i}, card_singleton i⟩ else 0)
    (fun Z : Slice (Fin 4) 1 ↦ if Z.1 ⊆ S then tutteLinWeightFin4 a₁ a₂ a₃ a₄ Z else 0)
    fun i ↦ by simp [sliceOneFin4Equiv], Fin.sum_univ_four]; simp
private lemma sum_slice_fin4_one (f : Space (Fin 4) 1) :
    (∑ Z : Slice (Fin 4) 1, f Z) = f ⟨{0}, card_singleton 0⟩ + f ⟨{1}, card_singleton 1⟩ +
      f ⟨{2}, card_singleton 2⟩ + f ⟨{3}, card_singleton 3⟩ := by
  rw [← Fintype.sum_equiv sliceOneFin4Equiv (fun i : Fin 4 ↦ f ⟨{i}, card_singleton i⟩)
    (fun Z ↦ f Z) fun _ ↦ rfl, Fin.sum_univ_four]

private def bool4ToFinset (b : Bool × Bool × Bool × Bool) : Finset (Fin 4) :=
  (if b.1 then {0} else ∅) ∪ (if b.2.1 then {1} else ∅) ∪
    (if b.2.2.1 then {2} else ∅) ∪ (if b.2.2.2 then {3} else ∅)
private noncomputable def bool4SubtypeEquiv :
    (Bool × Bool × Bool × Bool) ≃ {A : Set (Fin 4) // A ⊆ exampleGraphG44.cycleMatroid.E} :=
  ({ toFun := bool4ToFinset
     invFun := fun S ↦ (decide ((0 : Fin 4) ∈ S), decide ((1 : Fin 4) ∈ S),
       decide ((2 : Fin 4) ∈ S), decide ((3 : Fin 4) ∈ S))
     left_inv := by
       rintro ⟨b₀, b₁, b₂, b₃⟩; cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
     right_inv := fun S ↦ by
       ext x; fin_cases x <;> by_cases h0 : (0 : Fin 4) ∈ S <;>
         by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S <;>
         by_cases h3 : (3 : Fin 4) ∈ S <;> simp [bool4ToFinset, h0, h1, h2, h3] } :
    (Bool × Bool × Bool × Bool) ≃ Finset (Fin 4)).trans
  { toFun := fun S ↦ ⟨(S : Set (Fin 4)), by rw [exampleGraphG44.cycleMatroid_ground]; simp⟩
    invFun := fun A ↦ by classical exact A.1.toFinset
    left_inv := fun S ↦ by classical ext x; simp
    right_inv := fun A ↦ by classical ext x; simp }
private def vG44 (i : Fin 4) : V(exampleGraphG44) := ⟨i, by simp⟩
private def monoBool4 (S : Finset (Fin 4)) (v : Bool × Bool × Bool × Bool) : Bool :=
  (!decide ((0 : Fin 4) ∈ S) || (v.2.1 == v.2.2.1)) &&
    (!decide ((1 : Fin 4) ∈ S) || (v.2.1 == v.2.2.2)) &&
    (!decide ((2 : Fin 4) ∈ S) || (v.1 == v.2.2.2)) &&
    (!decide ((3 : Fin 4) ∈ S) || (v.1 == v.2.1))
private lemma isMonochromaticOn_exampleGraphG44_iff (S : Finset (Fin 4))
    (c : V(exampleGraphG44) → Bool) :
    exampleGraphG44.IsMonochromaticOn (S : Set (Fin 4)) c ↔
      monoBool4 S (c (vG44 0), c (vG44 1), c (vG44 2), c (vG44 3)) = true := by
  rw [Graph.isMonochromaticOn_iff]
  simp only [monoBool4, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_iff_eq, Finset.mem_coe, and_assoc, ← imp_iff_not_or]
  refine ⟨fun hc ↦ ⟨fun h ↦ hc h (by simp [vG44]), fun h ↦ hc h (by simp [vG44]),
    fun h ↦ hc h (by simp [vG44]), fun h ↦ hc h (by simp [vG44])⟩,
    fun ⟨h0, h1, h2, h3⟩ e ⟨x, _⟩ ⟨y, _⟩ he hl ↦ ?_⟩
  fin_cases e <;> rcases (exampleGraphG44_isLink _ _ _).mp hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    [exact h0 he; exact (h0 he).symm; exact h1 he; exact (h1 he).symm; exact h2 he;
      exact (h2 he).symm; exact h3 he; exact (h3 he).symm]
private def coloringBool4Equiv (S : Finset (Fin 4)) :
    {c : V(exampleGraphG44) → Bool // exampleGraphG44.IsMonochromaticOn (S : Set (Fin 4)) c} ≃
      {v : Bool × Bool × Bool × Bool // monoBool4 S v = true} :=
  Equiv.subtypeEquiv
    { toFun := fun c ↦ (c (vG44 0), c (vG44 1), c (vG44 2), c (vG44 3))
      invFun := fun v x ↦ match x.1 with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2
      left_inv := fun c ↦ by ext ⟨x, _⟩; fin_cases x <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    (isMonochromaticOn_exampleGraphG44_iff S)
private lemma rk_bool4ToFinset (b₀ b₁ b₂ b₃ : Bool) :
    let c := (if b₀ then 1 else 0) + (if b₁ then 1 else 0) +
      (if b₂ then 1 else 0) + (if b₃ then 1 else 0)
    exampleGraphG44.cycleMatroid.rk ((bool4ToFinset (b₀, b₁, b₂, b₃) : Finset (Fin 4)) :
        Set (Fin 4)) = if b₁ && b₂ && b₃ then c - 1 else c := by
  intro c; set S := bool4ToFinset (b₀, b₁, b₂, b₃); set r := if b₁ && b₂ && b₃ then c - 1 else c
  have hle : r ≤ 4 := by
    dsimp [r, c]; cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  have hpow : #(univ.filter fun v ↦ monoBool4 S v = true) = 2 ^ (4 - r) := by
    dsimp [S, r, c]; cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  have hcard := exampleGraphG44.natCard_isMonochromaticOn (S : Set (Fin 4)) Bool
  rw [Nat.card_congr (coloringBool4Equiv S), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_bool, hpow] at hcard
  have hcc := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard.symm
  have hrk := exampleGraphG44.cycleMatroid_rk_add_componentCount_restrict
    (A := (S : Set (Fin 4))) (by simp)
  rw [vertexSet_exampleGraphG44, Set.ncard_univ, Nat.card_fin, hcc] at hrk; omega
private lemma rank_exampleGraphG44 : exampleGraphG44.cycleMatroid.rank = 3 := by
  have huniv : ((bool4ToFinset (true, true, true, true) : Finset (Fin 4)) : Set (Fin 4)) =
      exampleGraphG44.cycleMatroid.E := by
    rw [exampleGraphG44.cycleMatroid_ground, edgeSet_exampleGraphG44]
    ext x; simp only [Finset.mem_coe, Set.mem_univ, iff_true]; fin_cases x <;> decide
  rw [← exampleGraphG44.cycleMatroid.rk_ground, ← huniv, rk_bool4ToFinset]; decide
private lemma bool4ToFinset_props (b₀ b₁ b₂ b₃ : Bool) :
    ((0 : Fin 4) ∈ bool4ToFinset (b₀, b₁, b₂, b₃) ↔ b₀ = true) ∧
      ((1 : Fin 4) ∈ bool4ToFinset (b₀, b₁, b₂, b₃) ↔ b₁ = true) ∧
      ((2 : Fin 4) ∈ bool4ToFinset (b₀, b₁, b₂, b₃) ↔ b₂ = true) ∧
      ((3 : Fin 4) ∈ bool4ToFinset (b₀, b₁, b₂, b₃) ↔ b₃ = true) ∧
      #(bool4ToFinset (b₀, b₁, b₂, b₃)) = (if b₀ then 1 else 0) + (if b₁ then 1 else 0) +
        (if b₂ then 1 else 0) + (if b₃ then 1 else 0) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
private lemma weightedTuttePoly_exampleGraphG44_tutteLinWeightFin4 (a₁ a₂ a₃ a₄ : ℝ) :
    weightedTuttePoly (tutteLinWeightFin4 a₁ a₂ a₃ a₄) exampleGraphG44.cycleMatroid
        (⇑(cycleMatroidLabelEquiv exampleLabelG44)) =
      MvPolynomial.C (a₁ + a₂ + a₃ + a₄) * (MvPolynomial.X 0 - 1) ^ 2 +
        MvPolynomial.C (a₂ + a₃ + a₄) * (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) +
        MvPolynomial.C (3 * (a₁ + a₂ + a₃ + a₄)) * (MvPolynomial.X 0 - 1) +
        MvPolynomial.C (a₁ + a₂ + a₃ + a₄) * (MvPolynomial.X 1 - 1) +
        MvPolynomial.C (2 * (a₁ + a₂ + a₃ + a₄) + a₁) := by
  let M := exampleGraphG44.cycleMatroid
  let _ : Fintype {A : Set (Fin 4) // A ⊆ M.E} := Fintype.ofFinite _
  rw [weightedTuttePoly_eq_finsum_rk, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv bool4SubtypeEquiv
    (fun b : Bool × Bool × Bool × Bool ↦
      let c := (if b.1 then 1 else 0) + (if b.2.1 then 1 else 0) +
        (if b.2.2.1 then 1 else 0) + (if b.2.2.2 then 1 else 0)
      let r := if b.2.1 && b.2.2.1 && b.2.2.2 then c - 1 else c
      MvPolynomial.C ((if b.1 then a₁ else 0) + (if b.2.1 then a₂ else 0) +
          (if b.2.2.1 then a₃ else 0) + (if b.2.2.2 then a₄ else 0)) *
        (MvPolynomial.X (0 : Fin 2) - 1) ^ (3 - r) * (MvPolynomial.X (1 : Fin 2) - 1) ^ (c - r))
    (fun A ↦ MvPolynomial.C (upwardExt (tutteLinWeightFin4 a₁ a₂ a₃ a₄)
        (labelImage (⇑(cycleMatroidLabelEquiv exampleLabelG44)) A.1)) *
      (MvPolynomial.X (0 : Fin 2) - 1) ^ (M.rank - M.rk A.1) *
      (MvPolynomial.X (1 : Fin 2) - 1) ^ (A.1.ncard - M.rk A.1))
    fun ⟨b₀, b₁, b₂, b₃⟩ ↦ ?_).symm.trans ?_
  · rcases bool4ToFinset_props b₀ b₁ b₂ b₃ with ⟨h0, h1, h2, h3, hcard⟩
    dsimp only [M, bool4SubtypeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [coe_cycleMatroidLabelEquiv, labelImage_cycleMatroidLabel,
      labelImage_exampleLabelG44_coe, upwardExt_tutteLinWeightFin4, rank_exampleGraphG44,
      rk_bool4ToFinset, Set.ncard_coe_finset]
    simp only [h0, h1, h2, h3, hcard]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, Bool.and_true,
      Bool.and_false, ↓reduceIte, map_zero, map_add, map_mul, map_ofNat]; ring

/-- Exact repaired evaluation of the weighted Tutte polynomial of `exampleGraphG44` under
`exampleLabelG44` for any degree-`1` homogeneous weight `f : Space (Fin 4) 1`, including the
`(a₁ + a₂ + a₃ + a₄)(y - 1)` term from `A = E`. -/
theorem weightedTuttePoly_exampleGraphG44 (f : Space (Fin 4) 1) :
    weightedTuttePoly f exampleGraphG44.cycleMatroid
        (⇑(cycleMatroidLabelEquiv exampleLabelG44)) =
      MvPolynomial.C (f ⟨{0}, card_singleton 0⟩ + f ⟨{1}, card_singleton 1⟩ +
          f ⟨{2}, card_singleton 2⟩ + f ⟨{3}, card_singleton 3⟩) * (MvPolynomial.X 0 - 1) ^ 2 +
      MvPolynomial.C (f ⟨{1}, card_singleton 1⟩ + f ⟨{2}, card_singleton 2⟩ +
          f ⟨{3}, card_singleton 3⟩) * (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) +
      MvPolynomial.C (3 * (f ⟨{0}, card_singleton 0⟩ + f ⟨{1}, card_singleton 1⟩ +
          f ⟨{2}, card_singleton 2⟩ + f ⟨{3}, card_singleton 3⟩)) * (MvPolynomial.X 0 - 1) +
      MvPolynomial.C (f ⟨{0}, card_singleton 0⟩ + f ⟨{1}, card_singleton 1⟩ +
          f ⟨{2}, card_singleton 2⟩ + f ⟨{3}, card_singleton 3⟩) * (MvPolynomial.X 1 - 1) +
      MvPolynomial.C (2 * (f ⟨{0}, card_singleton 0⟩ + f ⟨{1}, card_singleton 1⟩ +
          f ⟨{2}, card_singleton 2⟩ + f ⟨{3}, card_singleton 3⟩) +
        f ⟨{0}, card_singleton 0⟩) := by
  conv_lhs => rw [eq_tutteLinWeightFin4 f]
  exact weightedTuttePoly_exampleGraphG44_tutteLinWeightFin4 _ _ _ _
/-- Harmonic specialization of the weighted Tutte polynomial of `exampleGraphG44`: when
`f ∈ harmonicSpace (Fin 4) 1`, the slice sum `a₁ + a₂ + a₃ + a₄` vanishes and the polynomial
reduces to `(a₂ + a₃ + a₄)(x - 1)(y - 1) + a₁`. -/
theorem weightedTuttePoly_exampleGraphG44_of_mem_harmonicSpace {f : Space (Fin 4) 1}
    (hf : f ∈ harmonicSpace (Fin 4) 1) :
    weightedTuttePoly f exampleGraphG44.cycleMatroid
        (⇑(cycleMatroidLabelEquiv exampleLabelG44)) =
      MvPolynomial.C (f ⟨{1}, card_singleton 1⟩ + f ⟨{2}, card_singleton 2⟩ +
          f ⟨{3}, card_singleton 3⟩) * (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) +
      MvPolynomial.C (f ⟨{0}, card_singleton 0⟩) := by
  have hsum : f ⟨{0}, card_singleton 0⟩ + f ⟨{1}, card_singleton 1⟩ +
      f ⟨{2}, card_singleton 2⟩ + f ⟨{3}, card_singleton 3⟩ = 0 := by
    rw [← sum_slice_fin4_one f]; exact sum_slice_eq_zero_of_mem_harmonicSpace (by decide) hf
  rw [weightedTuttePoly_exampleGraphG44 f, hsum]; simp
/-- Whenever `f : Space (Fin 4) 1` has nonzero slice sum `a₁ + a₂ + a₃ + a₄ ≠ 0`, the weighted
Tutte polynomial of `exampleGraphG44` differs from the expression omitting
`(a₁ + a₂ + a₃ + a₄)(y - 1)`. -/
theorem exampleGraphG44_weightedTuttePoly_ne_displayed_of_sum_ne_zero {f : Space (Fin 4) 1}
    (hsum : f ⟨{0}, card_singleton 0⟩ + f ⟨{1}, card_singleton 1⟩ +
      f ⟨{2}, card_singleton 2⟩ + f ⟨{3}, card_singleton 3⟩ ≠ 0) :
    weightedTuttePoly f exampleGraphG44.cycleMatroid
        (⇑(cycleMatroidLabelEquiv exampleLabelG44)) ≠
      MvPolynomial.C (f ⟨{0}, card_singleton 0⟩ + f ⟨{1}, card_singleton 1⟩ +
          f ⟨{2}, card_singleton 2⟩ + f ⟨{3}, card_singleton 3⟩) * (MvPolynomial.X 0 - 1) ^ 2 +
      MvPolynomial.C (f ⟨{1}, card_singleton 1⟩ + f ⟨{2}, card_singleton 2⟩ +
          f ⟨{3}, card_singleton 3⟩) * (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) +
      MvPolynomial.C (3 * (f ⟨{0}, card_singleton 0⟩ + f ⟨{1}, card_singleton 1⟩ +
          f ⟨{2}, card_singleton 2⟩ + f ⟨{3}, card_singleton 3⟩)) * (MvPolynomial.X 0 - 1) +
      MvPolynomial.C (2 * (f ⟨{0}, card_singleton 0⟩ + f ⟨{1}, card_singleton 1⟩ +
          f ⟨{2}, card_singleton 2⟩ + f ⟨{3}, card_singleton 3⟩) +
        f ⟨{0}, card_singleton 0⟩) := by
  intro heq; have heval := congrArg (MvPolynomial.eval ![1, 2]) heq
  rw [weightedTuttePoly_exampleGraphG44 f] at heval
  simp only [map_add, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at heval
  apply hsum; linarith
/-- Concrete counterexample on `exampleGraphG44` at `a₁ = 1, a₂ = 0, a₃ = 0, a₄ = 0`:
evaluating `weightedTuttePoly` at `(1, 2)` yields `4`, whereas evaluating the expression
omitting `(a₁ + a₂ + a₃ + a₄)(y - 1)` at `(1, 2)` yields `3 ≠ 4`. -/
theorem exampleGraphG44_weightedTuttePoly_counterexample :
    let f := tutteLinWeightFin4 1 0 0 0
    let displayed : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C ((1 : ℝ) + 0 + 0 + 0) * (MvPolynomial.X 0 - 1) ^ 2 +
        MvPolynomial.C ((0 : ℝ) + 0 + 0) * (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) +
        MvPolynomial.C (3 * ((1 : ℝ) + 0 + 0 + 0)) * (MvPolynomial.X 0 - 1) +
        MvPolynomial.C (2 * ((1 : ℝ) + 0 + 0 + 0) + 1)
    MvPolynomial.eval ![1, 2]
        (weightedTuttePoly f exampleGraphG44.cycleMatroid
          (⇑(cycleMatroidLabelEquiv exampleLabelG44))) = 4 ∧
      MvPolynomial.eval ![1, 2] displayed = 3 ∧
      weightedTuttePoly f exampleGraphG44.cycleMatroid
          (⇑(cycleMatroidLabelEquiv exampleLabelG44)) ≠ displayed := by
  refine ⟨?_, ?_, exampleGraphG44_weightedTuttePoly_ne_displayed_of_sum_ne_zero (by simp)⟩
  · rw [weightedTuttePoly_exampleGraphG44_tutteLinWeightFin4]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · simp only [map_add, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
end ExampleGraphG44Tutte

end Papers.arxiv_2203_14366
