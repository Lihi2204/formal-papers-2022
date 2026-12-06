module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Phan, "Quasiperfect graph",
   arXiv:2208.14894, https://arxiv.org/abs/2208.14894. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14894.OddCycleConstruction
public import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication

/-!
# Further Remarks and Proof-Step Counterexamples

This module formalizes Section 4 and proof-step counterexamples for Subsection 3.2 of Veronica
Phan, *"Quasiperfect graph"* (`arXiv:2208.14894`, `main.tex`),
under standard Lean axioms:

1. **Clique replication does not preserve quasiperfection (Section 4, line 76)**:
   - `Papers.arxiv_2208_14894.cycleBlowupWeight` and
     `Papers.arxiv_2208_14894.cliqueExpandedOddCycle`: replaces each cycle vertex of
     `oddCycleWithTriangles n K` with a clique of size `m` and each attached apex vertex with a
     singleton clique.
   - `Papers.arxiv_2208_14894.cliqueNum_cliqueExpandedOddCycle_five_singleton`,
     `Papers.arxiv_2208_14894.seven_lt_chromaticNumber_cliqueExpandedOddCycle_five_singleton`,
     `Papers.arxiv_2208_14894.not_cliqueNumber_eq_chromaticNumber_cliqueExpandedOddCycle_five`,
     and `Papers.arxiv_2208_14894.not_isQuasiperfect_cliqueExpandedOddCycle_five`: although
     `oddCycleWithTriangles 5 {0}` is quasiperfect, its blowup `cliqueExpandedOddCycle 5 {0} 3`
     has clique number `7` and chromatic number strictly greater than `7`, so it is not
     quasiperfect.
   - `Papers.arxiv_2208_14894.isPerfect_iff_forall_isQuasiperfect_cliqueReplication`: on any
     finite simple graph `G`, all strictly positive-weight clique replications
     `G.cliqueReplication w` (`∀ v, 0 < w v`) are quasiperfect if and only if `G` is Berge-perfect.
2. **Subsection 3.2 proof-step counterexamples (`main.tex`, lines 66 and 72)**:
   - `Papers.arxiv_2208_14894.not_isPrimeClique_triangle_oddCycle_five_singleton`: in
     `oddCycleWithTriangles 5 {0}`, the attached triangle `{.inr k₀, .inl 0, .inl 1}` is not a
     prime clique because `.inl 0` lies in no maximum independent set.
   - `Papers.arxiv_2208_14894.not_isPrimeClique_triangle_oddCycle_five_univ`: in
     `oddCycleWithTriangles 5 Finset.univ`, `{.inr k₀, .inl 0, .inl 1}` is not a prime clique
     because the maximum independent set has size `5` whereas any independent set containing
     `.inl 0` has size at most `4`.
   - `Papers.arxiv_2208_14894.not_isIndepSet_oddCycle_five_pair`: in
     `oddCycleWithTriangles 5 {0, 1}`, `{.inl 0, .inl 1}` is not an independent set.
   - `Papers.arxiv_2208_14894.not_intersects_maxClique_oddCycle_five_triple`: in
     `oddCycleWithTriangles 5 {0, 1, 3}`, `{.inl 0, .inl 3}` is disjoint from the maximum clique
     `{.inr k₁, .inl 1, .inl 2}` and hence is not a prime independent set.

## Main declarations

- `Papers.arxiv_2208_14894.cycleBlowupWeight`
- `Papers.arxiv_2208_14894.cliqueExpandedOddCycle`
- `Papers.arxiv_2208_14894.cliqueNum_cliqueExpandedOddCycle_five_singleton`
- `Papers.arxiv_2208_14894.seven_lt_chromaticNumber_cliqueExpandedOddCycle_five_singleton`
- `Papers.arxiv_2208_14894.not_cliqueNumber_eq_chromaticNumber_cliqueExpandedOddCycle_five`
- `Papers.arxiv_2208_14894.not_isQuasiperfect_cliqueExpandedOddCycle_five`
- `Papers.arxiv_2208_14894.isPerfect_iff_forall_isQuasiperfect_cliqueReplication`
- `Papers.arxiv_2208_14894.not_isPrimeClique_triangle_oddCycle_five_singleton`
- `Papers.arxiv_2208_14894.not_isPrimeClique_triangle_oddCycle_five_univ`
- `Papers.arxiv_2208_14894.not_isIndepSet_oddCycle_five_pair`
- `Papers.arxiv_2208_14894.not_intersects_maxClique_oddCycle_five_triple`

## Source correspondence

- `main.tex`:
  - Section 4 (*"Further remarks"*, line 76): `cycleBlowupWeight`, `cliqueExpandedOddCycle`,
    `cliqueNum_cliqueExpandedOddCycle_five_singleton`,
    `seven_lt_chromaticNumber_cliqueExpandedOddCycle_five_singleton`,
    `not_cliqueNumber_eq_chromaticNumber_cliqueExpandedOddCycle_five`,
    `not_isQuasiperfect_cliqueExpandedOddCycle_five`,
    `isPerfect_iff_forall_isQuasiperfect_cliqueReplication`.
  - Subsection 3.2 (lines 66 and 72):
    `not_isPrimeClique_triangle_oddCycle_five_singleton`,
    `not_isPrimeClique_triangle_oddCycle_five_univ`,
    `not_isIndepSet_oddCycle_five_pair`,
    `not_intersects_maxClique_oddCycle_five_triple`.

## Formalization Notes

- In `main.tex` (Subsection 3.2, line 66), the attached triangle
  `{w_{k₁}, v_{k₁}, v_{k₁+1}}` need not be a prime clique because cycle vertices of the triangle
  can fail to belong to any maximum independent set (as in `oddCycleWithTriangles 5 {0}` and
  `oddCycleWithTriangles 5 Finset.univ`).
- In line 72 (`o < n`), the three-vertex deletion rule on `P = {v_{k₁}, …, v_{k_o}}` does not
  fire when `P` consists of two adjacent vertices (`oddCycleWithTriangles 5 {0, 1}`), and deleting
  a vertex whose adjacent neighbor also belongs to `P` can leave an independent set disjoint from
  another attached triangle (`oddCycleWithTriangles 5 {0, 1, 3}`).
-/

public section

namespace Papers.arxiv_2208_14894

open SimpleGraph

section CliqueExpansionCounterexample

/-! ### Clique expansion of `oddCycleWithTriangles` and failure of quasiperfection -/

/-- Vertex weight function on `Fin n ⊕ ↥K` assigning weight `m` to each cycle vertex `.inl i`
and weight `1` to each attached apex vertex `.inr k`. -/
@[expose, nolint defsWithUnderscore]
def cycleBlowupWeight (n : ℕ) (K : Finset (Fin n)) (m : ℕ) : Fin n ⊕ ↥K → ℕ
  | .inl _ => m
  | .inr _ => 1

/-- Definitional expansion of `cycleBlowupWeight`. -/
lemma cycleBlowupWeight_def (n : ℕ) (K : Finset (Fin n)) (m : ℕ) :
    cycleBlowupWeight n K m = fun x : Fin n ⊕ ↥K ↦ match x with
      | .inl _ => m
      | .inr _ => 1 :=
  rfl

/-- Evaluation of `cycleBlowupWeight` at a cycle vertex `.inl i`. -/
@[simp, grind =]
theorem cycleBlowupWeight_apply_inl (n : ℕ) (K : Finset (Fin n)) (m : ℕ) (i : Fin n) :
    cycleBlowupWeight n K m (.inl i) = m :=
  rfl

/-- Evaluation of `cycleBlowupWeight` at an apex vertex `.inr k`. -/
@[simp, grind =]
theorem cycleBlowupWeight_apply_inr (n : ℕ) (K : Finset (Fin n)) (m : ℕ) (k : ↥K) :
    cycleBlowupWeight n K m (.inr k) = 1 :=
  rfl

/-- Clique expansion of `oddCycleWithTriangles n K` obtained by replacing each cycle vertex
`.inl i` with a clique of size `m` and each attached apex vertex `.inr k` with a single vertex. -/
@[expose, nolint defsWithUnderscore]
def cliqueExpandedOddCycle (n : ℕ) (K : Finset (Fin n)) (m : ℕ) :
    SimpleGraph ((x : Fin n ⊕ ↥K) × Fin (cycleBlowupWeight n K m x)) :=
  (oddCycleWithTriangles n K).cliqueReplication (cycleBlowupWeight n K m)

/-- Definitional expansion of `cliqueExpandedOddCycle`. -/
lemma cliqueExpandedOddCycle_def (n : ℕ) (K : Finset (Fin n)) (m : ℕ) :
    cliqueExpandedOddCycle n K m =
      (oddCycleWithTriangles n K).cliqueReplication (cycleBlowupWeight n K m) :=
  rfl

/-- Adjacency characterization of `cliqueExpandedOddCycle`. -/
@[simp, grind =]
theorem cliqueExpandedOddCycle_adj {n : ℕ} {K : Finset (Fin n)} {m : ℕ}
    {p q : (x : Fin n ⊕ ↥K) × Fin (cycleBlowupWeight n K m x)} :
    (cliqueExpandedOddCycle n K m).Adj p q ↔
      (p.1 = q.1 ∧ p.2.val ≠ q.2.val) ∨ (oddCycleWithTriangles n K).Adj p.1 q.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `cliqueExpandedOddCycle`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelCliqueExpandedOddCycle (n : ℕ) (K : Finset (Fin n)) (m : ℕ) :
    DecidableRel (cliqueExpandedOddCycle n K m).Adj :=
  SimpleGraph.instDecidableRelCliqueReplication
    (oddCycleWithTriangles n K) (cycleBlowupWeight n K m)

private lemma cycleGraph_five_clique_card_le_two {C : Finset (Fin 5)}
    (hC : (cycleGraph 5).IsClique (C : Set (Fin 5))) : C.card ≤ 2 := by
  have h : ∀ S : Finset (Fin 5),
      (cycleGraph 5).IsClique (S : Set (Fin 5)) → S.card ≤ 2 := by
    decide
  exact h C hC

private lemma cycleGraph_five_indep_card_le_two {I : Finset (Fin 5)}
    (hI : (cycleGraph 5).IsIndepSet (I : Set (Fin 5))) : I.card ≤ 2 := by
  have h : ∀ S : Finset (Fin 5),
      (cycleGraph 5).IsIndepSet (S : Set (Fin 5)) → S.card ≤ 2 := by
    decide
  exact h I hI

/-- The clique expansion of `oddCycleWithTriangles 5 {0}` with weight `3` on cycle vertices has
clique number `7`. -/
theorem cliqueNum_cliqueExpandedOddCycle_five_singleton :
    (cliqueExpandedOddCycle 5 {0} 3).cliqueNum = 7 := by
  classical
  let H := cliqueExpandedOddCycle 5 {0} 3
  let V := (x : Fin 5 ⊕ ↥({0} : Finset (Fin 5))) × Fin (cycleBlowupWeight 5 {0} 3 x)
  let k₀ : ↥({0} : Finset (Fin 5)) := ⟨0, by simp⟩
  apply le_antisymm
  · obtain ⟨C, hC⟩ := H.exists_isNClique_cliqueNum
    rw [← hC.card_eq]
    let CL : Finset (Fin 5) :=
      Finset.univ.filter fun i : Fin 5 ↦ ∃ j : Fin 3, (⟨.inl i, j⟩ : V) ∈ C
    have hCL_cl : (cycleGraph 5).IsClique (CL : Set (Fin 5)) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_filter] at hi hj
      obtain ⟨j₁, hj₁⟩ := hi.2
      obtain ⟨j₂, hj₂⟩ := hj.2
      have hne : (⟨.inl i, j₁⟩ : V) ≠ ⟨.inl j, j₂⟩ :=
        fun h ↦ hij (Sum.inl.inj (congrArg Sigma.fst h))
      have hadj := hC.isClique hj₁ hj₂ hne
      rw [cliqueExpandedOddCycle_adj] at hadj
      rcases hadj with ⟨h1, _⟩ | hadj
      · exact (hij (Sum.inl.inj h1)).elim
      · exact (oddCycleWithTriangles_adj_inl_inl).mp hadj
    have hCL_le : CL.card ≤ 2 := cycleGraph_five_clique_card_le_two hCL_cl
    let f : V → Unit ⊕ (↥CL × Fin 3)
      | ⟨.inl i, j⟩ =>
          if hi : i ∈ CL then .inr (⟨i, hi⟩, j) else .inl ()
      | ⟨.inr _, _⟩ => .inl ()
    have hinj : Set.InjOn f (C : Set V) := by
      rintro ⟨x₁, j₁⟩ hp ⟨x₂, j₂⟩ hq hfpq
      rcases x₁ with i₁ | k₁ <;> rcases x₂ with i₂ | k₂
      · have hi₁ : i₁ ∈ CL := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, j₁, hp⟩
        have hi₂ : i₂ ∈ CL := Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, j₂, hq⟩
        dsimp only [f] at hfpq
        split_ifs at hfpq
        rcases Prod.mk.inj (Sum.inr.inj hfpq) with ⟨hi, rfl⟩
        cases Subtype.mk.inj hi
        rfl
      · have hi₁ : i₁ ∈ CL := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, j₁, hp⟩
        simp [f, hi₁] at hfpq
      · have hi₂ : i₂ ∈ CL := Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, j₂, hq⟩
        simp [f, hi₂] at hfpq
      · have hk : k₁ = k₂ := Subtype.ext ((Finset.mem_singleton.mp k₁.2).trans
          (Finset.mem_singleton.mp k₂.2).symm)
        subst hk
        have hj₁ : j₁.val = 0 := Nat.lt_one_iff.mp (by simpa using j₁.isLt)
        have hj₂ : j₂.val = 0 := Nat.lt_one_iff.mp (by simpa using j₂.isLt)
        have hj : j₁ = j₂ := Fin.ext (hj₁.trans hj₂.symm)
        subst hj
        rfl
    have hle := Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin] at hle
    omega
  · let K₇ : Finset V :=
      Finset.univ.filter fun p : V ↦ p.1 = .inr k₀ ∨ p.1 = .inl 0 ∨ p.1 = .inl 1
    have hK₇_cl : H.IsClique (K₇ : Set V) := by
      decide
    have hK₇_card : K₇.card = 7 := by
      decide
    simpa [hK₇_card] using hK₇_cl.card_le_cliqueNum

/-- The chromatic number of `cliqueExpandedOddCycle 5 {0} 3` is strictly greater than `7`. -/
theorem seven_lt_chromaticNumber_cliqueExpandedOddCycle_five_singleton :
    (7 : ℕ∞) < (cliqueExpandedOddCycle 5 {0} 3).chromaticNumber := by
  classical
  let H := cliqueExpandedOddCycle 5 {0} 3
  by_contra! hle
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hle
  let I : Fin 7 → Finset (Fin 5 × Fin 3) := fun a ↦
    Finset.univ.filter fun p : Fin 5 × Fin 3 ↦ c ⟨.inl p.1, p.2⟩ = a
  have hI_le : ∀ a : Fin 7, (I a).card ≤ 2 := by
    intro a
    have hinj : Set.InjOn Prod.fst ((I a : Finset (Fin 5 × Fin 3)) : Set (Fin 5 × Fin 3)) := by
      rintro ⟨i₁, j₁⟩ hp ⟨i₂, j₂⟩ hq (rfl : i₁ = i₂)
      by_contra hne
      have hjne : j₁.val ≠ j₂.val :=
        fun h ↦ hne (Prod.ext rfl (Fin.ext h))
      have hadj : H.Adj ⟨.inl i₁, j₁⟩ ⟨.inl i₁, j₂⟩ :=
        (cliqueExpandedOddCycle_adj).mpr (.inl ⟨rfl, hjne⟩)
      have hcp : c ⟨.inl i₁, j₁⟩ = a := (Finset.mem_filter.mp hp).2
      have hcq : c ⟨.inl i₁, j₂⟩ = a := (Finset.mem_filter.mp hq).2
      exact c.valid hadj (hcp.trans hcq.symm)
    have hind : (cycleGraph 5).IsIndepSet
        (((I a).image Prod.fst : Finset (Fin 5)) : Set (Fin 5)) := by
      rw [Finset.coe_image]
      rintro _ ⟨⟨i₁, j₁⟩, hp, rfl⟩ _ ⟨⟨i₂, j₂⟩, hq, rfl⟩ hij hadj
      have hcp : c ⟨.inl i₁, j₁⟩ = a := (Finset.mem_filter.mp hp).2
      have hcq : c ⟨.inl i₂, j₂⟩ = a := (Finset.mem_filter.mp hq).2
      have hadjH : H.Adj ⟨.inl i₁, j₁⟩ ⟨.inl i₂, j₂⟩ :=
        (cliqueExpandedOddCycle_adj).mpr (.inr ((oddCycleWithTriangles_adj_inl_inl).mpr hadj))
      exact c.valid hadjH (hcp.trans hcq.symm)
    rw [← Finset.card_image_of_injOn hinj]
    exact cycleGraph_five_indep_card_le_two hind
  have hsub : (Finset.univ : Finset (Fin 5 × Fin 3)) ⊆ Finset.univ.biUnion I := by
    intro p _
    exact Finset.mem_biUnion.mpr
      ⟨c ⟨.inl p.1, p.2⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
  have hcard15 : (Finset.univ : Finset (Fin 5 × Fin 3)).card ≤ 14 := by
    calc (Finset.univ : Finset (Fin 5 × Fin 3)).card
        ≤ (Finset.univ.biUnion I).card := Finset.card_le_card hsub
      _ ≤ ∑ a : Fin 7, (I a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : Fin 7, 2 := Finset.sum_le_sum fun a _ ↦ hI_le a
      _ = 14 := by simp
  have huniv : (Finset.univ : Finset (Fin 5 × Fin 3)).card = 15 := by decide
  omega

/-- The chromatic number of `cliqueExpandedOddCycle 5 {0} 3` does not equal its clique number. -/
theorem not_cliqueNumber_eq_chromaticNumber_cliqueExpandedOddCycle_five :
    (cliqueExpandedOddCycle 5 {0} 3).chromaticNumber ≠
      (cliqueExpandedOddCycle 5 {0} 3).cliqueNum := by
  intro heq
  have hlt := seven_lt_chromaticNumber_cliqueExpandedOddCycle_five_singleton
  rw [heq, cliqueNum_cliqueExpandedOddCycle_five_singleton] at hlt
  exact lt_irrefl _ hlt

/-- Clique replication does not preserve quasiperfection: although `oddCycleWithTriangles 5 {0}`
is quasiperfect, its clique expansion `cliqueExpandedOddCycle 5 {0} 3` is not quasiperfect. -/
theorem not_isQuasiperfect_cliqueExpandedOddCycle_five :
    ¬ IsQuasiperfect (cliqueExpandedOddCycle 5 {0} 3) :=
  fun h ↦ not_cliqueNumber_eq_chromaticNumber_cliqueExpandedOddCycle_five
    (chromaticNumber_eq_cliqueNum_of_isQuasiperfect h)

private lemma exists_minimal_imperfect_finset {V : Type*} [Finite V]
    {G : SimpleGraph V} (hnot : ¬ G.IsPerfect) :
    ∃ F : Finset V, ¬ (G.induce (F : Set V)).IsPerfect ∧
      ∀ F' : Finset V, F' ⊂ F → (G.induce (F' : Set V)).IsPerfect := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let ℱ : Finset (Finset V) :=
    Finset.univ.filter fun F ↦ ¬ (G.induce (F : Set V)).IsPerfect
  have huniv : Finset.univ ∈ ℱ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hnot ?_⟩
    let e : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
      { toFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
        invFun := fun v ↦ v.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (Iso.isPerfect_iff e).mpr h
  obtain ⟨F, hF_mem, hF_min⟩ := ℱ.exists_min_image Finset.card ⟨Finset.univ, huniv⟩
  refine ⟨F, (Finset.mem_filter.mp hF_mem).2, fun F' hF' ↦ ?_⟩
  by_contra hnot'
  have hcard := hF_min F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot'⟩)
  exact (Finset.card_lt_card hF').not_ge hcard

private def induceSubsetIso {V : Type*} (G : SimpleGraph V) (F : Finset V) (T : Set F)
    (F' : Finset V) (hF' : ∀ v, v ∈ F' ↔ ∃ hv : v ∈ F, (⟨v, hv⟩ : F) ∈ T) :
    (G.induce (F : Set V)).induce T ≃g G.induce (F' : Set V) where
  toFun u := ⟨u.1.1, Finset.mem_coe.mpr ((hF' u.1.1).mpr ⟨u.1.2, u.2⟩)⟩
  invFun v :=
    have hv := (hF' v.1).mp (Finset.mem_coe.mp v.2)
    ⟨⟨v.1, hv.choose⟩, hv.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Clique replication preserves quasiperfection for all strictly positive vertex weight
functions `w : V → ℕ` (`∀ v, 0 < w v`) on a finite simple graph `G` if and only if `G` is
Berge-perfect. -/
theorem isPerfect_iff_forall_isQuasiperfect_cliqueReplication
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsPerfect ↔
      ∀ w : V → ℕ, (∀ v : V, 0 < w v) → IsQuasiperfect (G.cliqueReplication w) := by
  refine ⟨fun hG w _ ↦ isQuasiperfect_of_isPerfect (hG.cliqueReplication w), fun hw ↦ ?_⟩
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hnot
  obtain ⟨F, hH_not, hH_min⟩ := exists_minimal_imperfect_finset hnot
  let H := G.induce (F : Set V)
  have hH_proper : ∀ T : Set F, T ≠ Set.univ → (H.induce T).IsPerfect := by
    intro T hT
    have hT_ne : ∃ x : F, x ∉ T := by
      by_contra! hall
      exact hT (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨x, hx⟩ := hT_ne
    let F' : Finset V := F.filter fun v ↦ ∃ hv : v ∈ F, (⟨v, hv⟩ : F) ∈ T
    have hF'_ssub : F' ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ F, fun heq ↦ hx ?_⟩
      have hxF' : x.1 ∈ F' := by rw [heq]; exact x.2
      obtain ⟨_, _, hmem⟩ := Finset.mem_filter.mp hxF'
      exact hmem
    have hF'_mem : ∀ v, v ∈ F' ↔ ∃ hv : v ∈ F, (⟨v, hv⟩ : F) ∈ T := fun v ↦ by
      simp only [F', Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hv, hT'⟩ ↦ ⟨hv, hv, hT'⟩⟩
    exact (Iso.isPerfect_iff (induceSubsetIso G F T F' hF'_mem)).mpr (hH_min F' hF'_ssub)
  have hF_ne : Nonempty F := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    apply hH_not
    intro S _
    have : IsEmpty S := Subtype.isEmpty_of_false fun x ↦ (hempty.false x).elim
    rw [chromaticNumber_eq_zero_of_isEmpty, cliqueNum_of_isEmpty, Nat.cast_zero]
  have hHc_ne : Hᶜ.chromaticNumber ≠ Hᶜ.cliqueNum := by
    have hHc_not : ¬ Hᶜ.IsPerfect := fun h ↦ hH_not (isPerfect_compl_iff_of_weakPerfect.mp h)
    rw [isPerfect_iff_forall_set] at hHc_not
    push Not at hHc_not
    obtain ⟨T, hT⟩ := hHc_not
    by_cases hTu : T = Set.univ
    · subst hTu
      rwa [← chromaticNumber_congr (induceUnivIso (G := Hᶜ)),
        ← cliqueNum_congr (induceUnivIso (G := Hᶜ))]
    · exfalso
      apply hT
      have hTperf : (H.induce T).IsPerfect := hH_proper T hTu
      have hind : Hᶜ.induce T = (H.induce T)ᶜ := by
        ext x y
        simp [Subtype.coe_ne_coe]
      rw [hind, ← chromaticNumber_congr (induceUnivIso (G := (H.induce T)ᶜ)),
        ← cliqueNum_congr (induceUnivIso (G := (H.induce T)ᶜ))]
      exact hTperf.compl_of_weakPerfect (Set.toFinite Set.univ)
  have hno_hit : ∀ K : Finset F, H.IsClique (K : Set F) →
      ∃ I : Finset F, H.IsMaximumIndepSet I ∧ K ∩ I = ∅ := by
    intro K hKcl
    by_contra! hhit'
    obtain ⟨I₀, hI₀⟩ := H.maximumIndepSet_exists
    obtain ⟨v₀, hv₀⟩ := hhit' I₀ hI₀
    have hv₀K : v₀ ∈ K := (Finset.mem_inter.mp hv₀).1
    have hK_ne : (K : Set F)ᶜ ≠ Set.univ := by
      intro heq
      have : v₀ ∈ (K : Set F)ᶜ := heq ▸ Set.mem_univ v₀
      exact this hv₀K
    let H' := H.induce (K : Set F)ᶜ
    have hH'perf : H'.IsPerfect := hH_proper (K : Set F)ᶜ hK_ne
    obtain ⟨c'⟩ := hH'perf.colorable_compl_indepNum
    have hα_lt : H'.indepNum < H.indepNum := by
      obtain ⟨I', hI'⟩ := H'.maximumIndepSet_exists
      let I : Finset F := I'.map ⟨Subtype.val, Subtype.val_injective⟩
      have hI_ind : H.IsIndepSet (I : Set F) := by
        rw [Finset.coe_map]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        exact hI'.isIndepSet hx hy (fun h ↦ hxy (congrArg Subtype.val h))
      have hI_card : I.card = H'.indepNum := by
        rw [Finset.card_map, H'.maximumIndepSet_card_eq_indepNum I' hI']
      have hle : H'.indepNum ≤ H.indepNum := hI_card ▸ hI_ind.card_le_indepNum
      have hne : H'.indepNum ≠ H.indepNum := by
        intro heq
        have hI_max : H.IsMaximumIndepSet I :=
          ⟨hI_ind, fun J hJ ↦ hJ.card_le_indepNum.trans_eq (hI_card.trans heq).symm⟩
        obtain ⟨x, hx⟩ := hhit' I hI_max
        rw [Finset.mem_inter, Finset.mem_map] at hx
        obtain ⟨hxK, y, _, rfl⟩ := hx
        exact y.2 hxK
      omega
    have hα_pos : 0 < H.indepNum := by
      rw [← cliqueNum_compl]
      exact Nat.pos_of_ne_zero Hᶜ.cliqueNum_ne_zero_of_finite
    have hm : H'.indepNum ≤ H.indepNum - 1 := by omega
    let c'' : (H')ᶜ.Coloring (Fin (H.indepNum - 1)) :=
      Coloring.mk (fun x ↦ Fin.castLE hm (c' x)) (fun hadj heq ↦
        c'.valid hadj (Fin.ext (by simpa using congrArg Fin.val heq)))
    let c : Hᶜ.Coloring (Fin (H.indepNum - 1 + 1)) := Coloring.mk
      (fun u ↦ if hu : u ∈ K then Fin.last (H.indepNum - 1) else (c'' ⟨u, hu⟩).castSucc)
      (fun {x y} hxy ↦ by
        rw [compl_adj] at hxy
        rcases hxy with ⟨hne, hnadj⟩
        by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
        · exact (hnadj (hKcl hx hy hne)).elim
        · simp only [hx, hy, ↓reduceDIte]
          exact (Fin.castSucc_ne_last _).symm
        · simp only [hx, hy, ↓reduceDIte]
          exact Fin.castSucc_ne_last _
        · simp only [hx, hy, ↓reduceDIte]
          have hadj' : (H')ᶜ.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
            rw [compl_adj]
            exact ⟨fun h ↦ hne (congrArg Subtype.val h), hnadj⟩
          exact (Fin.castSucc_injective _).ne (c''.valid hadj'))
    have hcol : Hᶜ.Colorable H.indepNum := by
      rw [show H.indepNum = H.indepNum - 1 + 1 by omega]
      exact ⟨c⟩
    have hle_eq : Hᶜ.chromaticNumber = Hᶜ.cliqueNum :=
      le_antisymm (hcol.chromaticNumber_le.trans (by rw [H.cliqueNum_compl]))
        Hᶜ.cliqueNum_le_chromaticNumber
    exact hHc_ne hle_eq
  let 𝒦 : Finset (Finset F) := Finset.univ.filter fun K : Finset F ↦ H.IsClique (K : Set F)
  have hmem_𝒦 : ∀ K : Finset F, K ∈ 𝒦 ↔ H.IsClique (K : Set F) := fun K ↦ by simp [𝒦]
  have h𝒦_pos : 1 ≤ 𝒦.card := Finset.card_pos.mpr ⟨∅, (hmem_𝒦 ∅).mpr (by simp)⟩
  let I_of : Finset F → Finset F := fun K ↦
    if hK : H.IsClique (K : Set F) then Classical.choose (hno_hit K hK) else ∅
  have hI_max : ∀ K : Finset F, H.IsClique (K : Set F) → H.IsMaximumIndepSet (I_of K) := by
    intro K hK
    simpa [I_of, hK] using (Classical.choose_spec (hno_hit K hK)).1
  have hI_disj : ∀ K : Finset F, H.IsClique (K : Set F) → K ∩ I_of K = ∅ := by
    intro K hK
    simpa [I_of, hK] using (Classical.choose_spec (hno_hit K hK)).2
  let w₀ : F → ℕ := fun u ↦ (𝒦.filter fun K ↦ u ∈ I_of K).card
  have hw₀_sum : (∑ u : F, w₀ u) = 𝒦.card * H.indepNum := by
    calc (∑ u : F, w₀ u)
        = ∑ u ∈ Finset.univ, ∑ K ∈ 𝒦, (if u ∈ I_of K then 1 else 0) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            dsimp only [w₀]
            rw [Finset.card_filter]
      _ = ∑ K ∈ 𝒦, ∑ u ∈ Finset.univ, (if u ∈ I_of K then 1 else 0) := Finset.sum_comm
      _ = ∑ K ∈ 𝒦, (I_of K).card := by
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ _K ∈ 𝒦, H.indepNum := by
            refine Finset.sum_congr rfl fun K hK ↦ ?_
            exact H.maximumIndepSet_card_eq_indepNum (I_of K) (hI_max K ((hmem_𝒦 K).mp hK))
      _ = 𝒦.card * H.indepNum := by simp
  have hw₀_clique : ∀ C : Finset F, H.IsClique (C : Set F) →
      (∑ u ∈ C, w₀ u) ≤ 𝒦.card - 1 := by
    intro C hCcl
    have hCmem : C ∈ 𝒦 := (hmem_𝒦 C).mpr hCcl
    have hsum_w : (∑ u ∈ C, w₀ u) = ∑ K ∈ 𝒦, (C ∩ I_of K).card := by
      calc (∑ u ∈ C, w₀ u)
          = ∑ u ∈ C, ∑ K ∈ 𝒦, (if u ∈ I_of K then 1 else 0) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              dsimp only [w₀]
              rw [Finset.card_filter]
        _ = ∑ K ∈ 𝒦, ∑ u ∈ C, (if u ∈ I_of K then 1 else 0) := Finset.sum_comm
        _ = ∑ K ∈ 𝒦, (C ∩ I_of K).card := by
              refine Finset.sum_congr rfl fun K _ ↦ ?_
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    have hinter_le : ∀ K ∈ 𝒦, (C ∩ I_of K).card ≤ 1 := by
      intro K hK
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      by_contra hxy
      rw [Finset.mem_inter] at hx hy
      exact (hI_max K ((hmem_𝒦 K).mp hK)).isIndepSet hx.2 hy.2 hxy (hCcl hx.1 hy.1 hxy)
    have hC_inter_zero : (C ∩ I_of C).card = 0 := by
      rw [hI_disj C hCcl, Finset.card_empty]
    calc (∑ u ∈ C, w₀ u)
        = ∑ K ∈ 𝒦, (C ∩ I_of K).card := hsum_w
      _ = (C ∩ I_of C).card + ∑ K ∈ 𝒦.erase C, (C ∩ I_of K).card :=
          (Finset.add_sum_erase 𝒦 (fun K ↦ (C ∩ I_of K).card) hCmem).symm
      _ ≤ 0 + ∑ _K ∈ 𝒦.erase C, 1 := by
          rw [hC_inter_zero]
          exact Nat.add_le_add_left
            (Finset.sum_le_sum fun K hK ↦ hinter_le K (Finset.erase_subset C 𝒦 hK)) 0
      _ = 𝒦.card - 1 := by simp [Finset.card_erase_of_mem hCmem]
  let M : ℕ := H.indepNum * Fintype.card V + 1
  let w₀_V : V → ℕ := fun v ↦ if hv : v ∈ F then w₀ ⟨v, hv⟩ else 0
  let w : V → ℕ := fun v ↦ M * w₀_V v + 1
  have hw_pos : ∀ v : V, 0 < w v := fun v ↦ Nat.succ_pos _
  let G' := G.cliqueReplication w
  have hG'_qp : IsQuasiperfect G' := hw w hw_pos
  have hG'_eq : G'.chromaticNumber = G'.cliqueNum :=
    chromaticNumber_eq_cliqueNum_of_isQuasiperfect hG'_qp
  have hclique_le : G'.cliqueNum ≤ M * (𝒦.card - 1) + Fintype.card V := by
    obtain ⟨K', hK'⟩ := G'.exists_isNClique_cliqueNum
    let C_V : Finset V := K'.image Sigma.fst
    have hC_V_cl : G.IsClique (C_V : Set V) := by
      rw [Finset.coe_image]
      rintro _ ⟨⟨u, i⟩, hp, rfl⟩ _ ⟨⟨v, j⟩, hq, rfl⟩ huv
      have hpq : (⟨u, i⟩ : (x : V) × Fin (w x)) ≠ ⟨v, j⟩ :=
        fun h ↦ huv (congrArg Sigma.fst h)
      rcases hK'.isClique hp hq hpq with ⟨rfl, _⟩ | hadj
      · exact (huv rfl).elim
      · exact hadj
    let C : Finset F := Finset.univ.filter fun u : F ↦ u.1 ∈ C_V
    have hC_cl : H.IsClique (C : Set F) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact hC_V_cl hx.2 hy.2 (fun h ↦ hxy (Subtype.ext h))
    have hK'_sub : K' ⊆ C_V.sigma fun v ↦ (Finset.univ : Finset (Fin (w v))) := by
      intro ⟨v, i⟩ hv
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hv, Finset.mem_univ i⟩
    have hsum_CV : (∑ v ∈ C_V, w v) = M * (∑ u ∈ C, w₀ u) + C_V.card := by
      have hsplit : (∑ v ∈ C_V, w v) =
          M * (∑ v ∈ C_V, w₀_V v) + C_V.card := by
        calc (∑ v ∈ C_V, w v)
            = (∑ v ∈ C_V, M * w₀_V v) + ∑ _v ∈ C_V, 1 := Finset.sum_add_distrib
          _ = M * (∑ v ∈ C_V, w₀_V v) + C_V.card := by
              rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      have hmap : (∑ v ∈ C_V, w₀_V v) = ∑ u ∈ C, w₀ u := by
        have hzero : ∀ v ∈ C_V, v ∉ F → w₀_V v = 0 := fun v _ hv ↦ by simp [w₀_V, hv]
        rw [← Finset.sum_filter_of_ne (p := fun v ↦ v ∈ F) (fun v hv hne ↦ by
          by_contra hvF
          exact hne (hzero v hv hvF))]
        symm
        refine Finset.sum_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_) (fun u _ ↦ ?_)
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, u.2⟩
        · obtain ⟨hvC, hvF⟩ := Finset.mem_filter.mp hv
          exact ⟨⟨v, hvF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩, rfl⟩
        · simp [w₀_V, u.2]
      rw [hsplit, hmap]
    have hCV_le : C_V.card ≤ Fintype.card V := Finset.card_le_univ C_V
    calc G'.cliqueNum
        = K'.card := hK'.card_eq.symm
      _ ≤ (C_V.sigma fun v ↦ (Finset.univ : Finset (Fin (w v)))).card :=
          Finset.card_le_card hK'_sub
      _ = ∑ v ∈ C_V, w v := by simp [Finset.card_sigma]
      _ = M * (∑ u ∈ C, w₀ u) + C_V.card := hsum_CV
      _ ≤ M * (𝒦.card - 1) + Fintype.card V :=
          Nat.add_le_add (Nat.mul_le_mul_left M (hw₀_clique C hC_cl)) hCV_le
  have hcol : G'.Colorable G'.cliqueNum := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hG'_eq]
  obtain ⟨c⟩ := hcol
  let T : Finset ((v : V) × Fin (w v)) :=
    F.sigma fun v ↦ (Finset.univ : Finset (Fin (w v)))
  let J : Fin G'.cliqueNum → Finset ((v : V) × Fin (w v)) :=
    fun i ↦ T.filter fun p ↦ c p = i
  have hT_sub : T ⊆ (Finset.univ : Finset (Fin G'.cliqueNum)).biUnion J := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨c p, Finset.mem_univ (c p), Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hJ_card : ∀ i : Fin G'.cliqueNum, (J i).card ≤ H.indepNum := by
    intro i
    have hinj : Set.InjOn Sigma.fst ((J i : Finset ((v : V) × Fin (w v))) :
        Set ((v : V) × Fin (w v))) := by
      rintro ⟨v₁, j₁⟩ hp ⟨v₂, j₂⟩ hq (rfl : v₁ = v₂)
      by_contra hne
      have hjne : j₁.val ≠ j₂.val := fun h ↦ hne (congrArg (Sigma.mk v₁) (Fin.ext h))
      have hadj : G'.Adj ⟨v₁, j₁⟩ ⟨v₁, j₂⟩ := cliqueReplication_adj.mpr (.inl ⟨rfl, hjne⟩)
      exact c.valid hadj ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
    let I_V : Finset V := (J i).image Sigma.fst
    have hI_V_sub : I_V ⊆ F := by
      intro v hv
      obtain ⟨⟨u, j⟩, hp, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1).1
    let I_F : Finset F := Finset.univ.filter fun u : F ↦ u.1 ∈ I_V
    have hI_F_card : I_F.card = I_V.card := by
      symm
      refine Finset.card_bij' (fun v hv ↦ ⟨v, hI_V_sub hv⟩) (fun u _ ↦ u.1)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        (fun u hu ↦ (Finset.mem_filter.mp hu).2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hI_F_ind : H.IsIndepSet (I_F : Set F) := by
      intro x hx y hy hxy hadj
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      obtain ⟨⟨vx, jx⟩, hpx, hvx⟩ := Finset.mem_image.mp hx.2
      obtain ⟨⟨vy, jy⟩, hqy, hvy⟩ := Finset.mem_image.mp hy.2
      have hadj' : G'.Adj ⟨vx, jx⟩ ⟨vy, jy⟩ := by
        rw [cliqueReplication_adj]
        refine .inr ?_
        dsimp only at hvx hvy ⊢
        rw [hvx, hvy]
        exact hadj
      exact c.valid hadj' ((Finset.mem_filter.mp hpx).2.trans (Finset.mem_filter.mp hqy).2.symm)
    calc (J i).card
        = I_V.card := (Finset.card_image_of_injOn hinj).symm
      _ = I_F.card := hI_F_card.symm
      _ ≤ H.indepNum := hI_F_ind.card_le_indepNum
  have hT_card : M * (𝒦.card * H.indepNum) ≤ T.card := by
    have hsum_F : (∑ v ∈ F, w v) = M * (∑ u : F, w₀ u) + F.card := by
      calc (∑ v ∈ F, w v)
          = ∑ u : F, w u.1 := (Finset.sum_coe_sort F w).symm
        _ = ∑ u : F, (M * w₀ u + 1) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp [w, w₀_V, u.2]
        _ = (∑ u : F, M * w₀ u) + ∑ _u : F, 1 := Finset.sum_add_distrib
        _ = M * (∑ u : F, w₀ u) + F.card := by
            rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_univ, Fintype.card_coe]
    calc M * (𝒦.card * H.indepNum)
        = M * (∑ u : F, w₀ u) := by rw [hw₀_sum]
      _ ≤ ∑ v ∈ F, w v := by rw [hsum_F]; exact Nat.le_add_right _ _
      _ = T.card := by simp [T, Finset.card_sigma]
  have hmul_le : M * (𝒦.card * H.indepNum) ≤ G'.cliqueNum * H.indepNum := by
    calc M * (𝒦.card * H.indepNum)
        ≤ T.card := hT_card
      _ ≤ ((Finset.univ : Finset (Fin G'.cliqueNum)).biUnion J).card :=
          Finset.card_le_card hT_sub
      _ ≤ ∑ i : Fin G'.cliqueNum, (J i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin G'.cliqueNum, H.indepNum := Finset.sum_le_sum fun i _ ↦ hJ_card i
      _ = G'.cliqueNum * H.indepNum := by simp
  have hα_pos : 0 < H.indepNum := by
    rw [← cliqueNum_compl]
    exact Nat.pos_of_ne_zero Hᶜ.cliqueNum_ne_zero_of_finite
  have hM_le : M * 𝒦.card ≤ M * (𝒦.card - 1) + Fintype.card V :=
    (Nat.le_of_mul_le_mul_right ((Nat.mul_assoc M 𝒦.card H.indepNum).trans_le hmul_le)
      hα_pos).trans hclique_le
  have hM_eq : M * 𝒦.card = M * (𝒦.card - 1) + M := by
    conv_lhs => rw [show 𝒦.card = (𝒦.card - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  have hM_le_V : M ≤ Fintype.card V := by omega
  have hV_lt_M : Fintype.card V < M := by
    dsimp only [M]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hα_pos)
  omega

end CliqueExpansionCounterexample

section ProofStepCounterexamples

/-! ### Subsection 3.2 proof-step counterexamples -/

/-- In `oddCycleWithTriangles 5 {0}`, the attached triangle `{.inr k₀, .inl 0, .inl 1}` is
not a prime clique: `{.inr k₀, .inl 2, .inl 4}` is an independent set of size `3`, whereas
every independent set containing `.inl 0` has size at most `2`, so `.inl 0` lies in no
maximum independent set. -/
theorem not_isPrimeClique_triangle_oddCycle_five_singleton :
    ¬ IsPrimeClique (oddCycleWithTriangles 5 {0})
      {.inr ⟨0, by simp⟩, .inl 0, .inl 1} := by
  let G := oddCycleWithTriangles 5 {0}
  let V := Fin 5 ⊕ ↥({0} : Finset (Fin 5))
  let k₀ : ↥({0} : Finset (Fin 5)) := ⟨0, by simp⟩
  intro hPK
  obtain ⟨I, hI_max, h0I⟩ := ((isPrimeClique_iff G _).mp hPK).2.2 (.inl 0) (by simp)
  let I₀ : Finset V := {.inr k₀, .inl 2, .inl 4}
  have hI₀_ind : G.IsIndepSet (I₀ : Set V) := by decide
  have hI₀_card : I₀.card = 3 := by decide
  have h3_le : 3 ≤ I.card := hI₀_card ▸ hI_max.2 I₀ hI₀_ind
  have hI_sub : I ⊆ {.inl 0, .inl 2, .inl 3} := by
    intro x hx
    rcases x with i | k
    · fin_cases i
      · simp
      · exact absurd (hI_max.1 h0I hx (by simp) (by decide : G.Adj (.inl 0) (.inl 1))) False.elim
      · simp
      · simp
      · exact absurd (hI_max.1 h0I hx (by simp) (by decide : G.Adj (.inl 0) (.inl 4))) False.elim
    · have hk : k = k₀ := Subtype.ext (Finset.mem_singleton.mp k.2)
      subst hk
      exact absurd (hI_max.1 h0I hx (by simp) (by decide : G.Adj (.inl 0) (.inr k₀))) False.elim
  have hI_le : I.card ≤ 2 := by
    by_cases h2 : (.inl 2 : V) ∈ I
    · have h3_not : (.inl 3 : V) ∉ I := fun h3 ↦
        hI_max.1 h2 h3 (by simp) (by decide : G.Adj (.inl 2) (.inl 3))
      have hsub2 : I ⊆ {.inl 0, .inl 2} := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hI_sub hx) with rfl | hx'
        · simp
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · simp
          · rw [Finset.mem_singleton.mp hx''] at hx
            exact (h3_not hx).elim
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    · have hsub3 : I ⊆ {.inl 0, .inl 3} := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hI_sub hx) with rfl | hx'
        · simp
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact (h2 hx).elim
          · rw [Finset.mem_singleton.mp hx'']
            simp
      exact (Finset.card_le_card hsub3).trans Finset.card_le_two
  omega

/-- In `oddCycleWithTriangles 5 Finset.univ`, the attached triangle `{.inr k₀, .inl 0, .inl 1}`
is not a prime clique: the `5` apex vertices form an independent set of size `5`, whereas every
independent set containing `.inl 0` has size at most `4`, so `.inl 0` lies in no maximum
independent set. -/
theorem not_isPrimeClique_triangle_oddCycle_five_univ :
    ¬ IsPrimeClique (oddCycleWithTriangles 5 Finset.univ)
      {.inr ⟨0, by simp⟩, .inl 0, .inl 1} := by
  classical
  let G := oddCycleWithTriangles 5 Finset.univ
  let V := Fin 5 ⊕ ↥(Finset.univ : Finset (Fin 5))
  intro hPK
  obtain ⟨I, hI_max, h0I⟩ := ((isPrimeClique_iff G _).mp hPK).2.2 (.inl 0) (by simp)
  let IR : Finset V := Finset.univ.image Sum.inr
  have hIR_ind : G.IsIndepSet (IR : Set V) := by
    intro x hx y hy _ hadj
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨k₁, _, rfl⟩ := hx
    obtain ⟨k₂, _, rfl⟩ := hy
    exact (oddCycleWithTriangles_adj_inr_inr).mp hadj
  have hIR_card : IR.card = 5 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_coe,
      Finset.card_univ, Fintype.card_fin]
  have h5_le : 5 ≤ I.card := by
    simpa [hIR_card] using hI_max.2 IR hIR_ind
  let φ : V → Fin 5
    | .inl i => i
    | .inr k => k.1
  have hφ_inj : Set.InjOn φ (I : Set V) := by
    intro x hx y hy hxy
    rcases x with i | k₁ <;> rcases y with j | k₂
    · exact congrArg Sum.inl hxy
    · exact (hI_max.1 hx hy (by simp) ((oddCycleWithTriangles_adj_inl_inr).mpr (.inl hxy))).elim
    · exact (hI_max.1 hx hy (by simp)
        ((oddCycleWithTriangles_adj_inr_inl).mpr (.inl hxy.symm))).elim
    · exact congrArg Sum.inr (Subtype.ext hxy)
  have h4_not : (4 : Fin 5) ∉ I.image φ := by
    intro hmem
    obtain ⟨x, hxI, hx4⟩ := Finset.mem_image.mp hmem
    rcases x with i | k
    · change i = 4 at hx4
      subst hx4
      exact hI_max.1 h0I hxI (by simp) (by decide : G.Adj (.inl 0) (.inl 4))
    · change k.1 = 4 at hx4
      have h0eq : (0 : Fin 5) = k.1 + 1 := by rw [hx4]; decide
      exact hI_max.1 h0I hxI (by simp) ((oddCycleWithTriangles_adj_inl_inr).mpr (.inr h0eq))
  have himg_sub : I.image φ ⊆ Finset.univ.erase (4 : Fin 5) :=
    fun y hy ↦ Finset.mem_erase.mpr ⟨fun heq ↦ h4_not (heq ▸ hy), Finset.mem_univ y⟩
  have hI_le : I.card ≤ 4 := by
    calc I.card = (I.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ (Finset.univ.erase (4 : Fin 5)).card := Finset.card_le_card himg_sub
      _ = 4 := by decide
  omega

/-- In `oddCycleWithTriangles 5 {0, 1}`, the pair `{.inl 0, .inl 1}` is adjacent along the
cycle and is therefore not an independent set. -/
theorem not_isIndepSet_oddCycle_five_pair :
    ¬ (oddCycleWithTriangles 5 {0, 1}).IsIndepSet
      ({.inl 0, .inl 1} : Set (Fin 5 ⊕ ↥({0, 1} : Finset (Fin 5)))) := by
  intro h
  have hadj : (oddCycleWithTriangles 5 {0, 1}).Adj (.inl 0) (.inl 1) := by decide
  exact h (by simp) (by simp) (by simp) hadj

/-- In `oddCycleWithTriangles 5 {0, 1, 3}`, the attached triangle `{.inr k₁, .inl 1, .inl 2}`
is a maximum clique disjoint from `{.inl 0, .inl 3}`, so `{.inl 0, .inl 3}` is not a prime
independent set. -/
theorem not_intersects_maxClique_oddCycle_five_triple :
    ¬ IsPrimeIndepSet (oddCycleWithTriangles 5 {0, 1, 3}) {.inl 0, .inl 3} := by
  let G := oddCycleWithTriangles 5 {0, 1, 3}
  let V := Fin 5 ⊕ ↥({0, 1, 3} : Finset (Fin 5))
  let k₁ : ↥({0, 1, 3} : Finset (Fin 5)) := ⟨1, by simp⟩
  intro hPI
  let C : Finset V := {.inr k₁, .inl 1, .inl 2}
  have hC_max : G.IsMaximumClique C :=
    (isMaximumClique_oddCycleWithTriangles_iff (by decide) ⟨0, by simp⟩ C).mpr ⟨k₁, rfl⟩
  obtain ⟨v, hvPI, hvC⟩ := ((isPrimeIndepSet_iff G _).mp hPI).2.1 C hC_max
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvPI hvC
  rcases hvPI with rfl | rfl <;> exact absurd hvC (by decide)

end ProofStepCounterexamples

end Papers.arxiv_2208_14894
