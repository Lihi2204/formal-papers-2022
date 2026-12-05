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
     finite simple graph `G`, all clique replications `G.cliqueReplication w` are quasiperfect if
     and only if `G` is Berge-perfect.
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

@[expose] public section

namespace Papers.arxiv_2208_14894

open SimpleGraph

section CliqueExpansionCounterexample

/-! ### Clique expansion of `oddCycleWithTriangles` and failure of quasiperfection -/

/-- Vertex weight function on `Fin n ⊕ ↥K` assigning weight `m` to each cycle vertex `.inl i`
and weight `1` to each attached apex vertex `.inr k`. -/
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

private noncomputable def induceIsoCliqueReplicationIndicator {V : Type*} (G : SimpleGraph V)
    (S : Set V) [DecidablePred (· ∈ S)] :
    G.induce S ≃g G.cliqueReplication (fun v ↦ if v ∈ S then 1 else 0) where
  toFun v := ⟨v.1, ⟨0, by simp [v.2]⟩⟩
  invFun p := ⟨p.1, by
    have hlt := p.2.isLt
    by_cases hv : p.1 ∈ S
    · exact hv
    · simp [hv] at hlt⟩
  left_inv _ := rfl
  right_inv
    | ⟨v, i⟩ => by
      have hlt := i.isLt
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte] at hlt
        exact congrArg (Sigma.mk v) (Fin.ext (Nat.lt_one_iff.mp hlt)).symm
      · simp [hv] at hlt
  map_rel_iff' {u v} := by
    simp [cliqueReplication_adj]

/-- Clique replication preserves quasiperfection for all nonnegative vertex weight functions on
a finite simple graph `G` if and only if `G` is Berge-perfect. -/
theorem isPerfect_iff_forall_isQuasiperfect_cliqueReplication
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsPerfect ↔ ∀ w : V → ℕ, IsQuasiperfect (G.cliqueReplication w) := by
  refine ⟨fun hG w ↦ isQuasiperfect_of_isPerfect (hG.cliqueReplication w), fun hw ↦ ?_⟩
  classical
  rw [isPerfect_iff_forall_set]
  intro S
  let w : V → ℕ := fun v ↦ if v ∈ S then 1 else 0
  let e := induceIsoCliqueReplicationIndicator G S
  rw [chromaticNumber_congr e, cliqueNum_congr e]
  exact chromaticNumber_eq_cliqueNum_of_isQuasiperfect (hw w)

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
