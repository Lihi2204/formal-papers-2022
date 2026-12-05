module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Seyed Fakhari, "Lower bounds for the
   depth of second power of edge ideals", arXiv:2202.12661v1, https://arxiv.org/abs/2202.12661.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_12661.ColonDepth
public import PaperLib.RingTheory.Ideal.SymbolicPower

import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Main Theorem: Lower Bounds for the Depth of the Second Power of Edge Ideals

This module formalizes Theorem 3.6 of S. A. Seyed Fakhari, *Lower bounds for
the depth of second power of edge ideals* (`arXiv:2202.12661v1`), together with the direct
characteristic-free proof of Rinaldo–Terai–Yoshida's symbolic-square equality $I(G)^2 = I(G)^{(2)}$
for triangle-free graphs (`\cite[Lemma 3.10]{rty}`), under standard Lean axioms over arbitrary
universes `K : Type u`, `V : Type v`:

1. **Edge-subset colon decomposition and variable elimination**:
   for any `F ⊆ G.edgeSet` and edge `s(xi, xj) ∈ G.edgeSet \ F`,
   `(G.edgeIdeal R ^ 2 ⊔ edgeSpan R F).colon {X xi * X xj}` equals
   `(G.edgeIdeal R ^ 2).colon {X xi * X xj} ⊔ coordVarIdeal R A` where
   `A := {r ∈ (G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj} | s(r, xi) ∈ F ∨ s(r, xj) ∈ F}`,
   and adjoining `coordVarIdeal R A` eliminates `A` to
   `(G.induce Aᶜ).edgeIdeal R ^ 2 : X xi' * X xj'`.
2. **Theorem 3.6 (, parts (1), (2), (3))**:
   * `(1)` `packingNumber_le_depth_edgeIdeal_sq_add_two` and signed `WithTop ℤ` form
     `packingNumber_sub_two_le_depth_edgeIdeal_sq`: for every finite simple graph `G`,
     $\mathrm{depth}_S\, I(G)^2 \ge \alpha_2(G) - 2$.
   * `(2)` `packingNumber_le_depth_edgeIdeal_sq_add_one_of_whiskeredTriangle_free` and signed
     `WithTop ℤ` form `packingNumber_sub_one_le_depth_edgeIdeal_sq_of_whiskeredTriangle_free`:
     for every $W(K_3)$-free graph `G`, $\mathrm{depth}_S\, I(G)^2 \ge \alpha_2(G) - 1$.
   * `(3)` `packingNumber_le_depth_edgeIdeal_sq_of_cliqueFree_three` and signed `WithTop ℤ` form
     `packingNumber_le_depth_edgeIdeal_sq_int_of_cliqueFree_three`: for any triangle-free
     graph `G`, $\mathrm{depth}_S\, I(G)^2 \ge \alpha_2(G)$.
3. **Second symbolic power of triangle-free edge ideals**:
   `edgeIdeal_sq_eq_minimalSymbolicPow_two_of_cliqueFree_three` proves directly over any domain
   `[CommRing R] [IsDomain R] [Finite V]` that `G.CliqueFree 3 → G.edgeIdeal R ^ 2 =
   (G.edgeIdeal R).minimalSymbolicPow 2`.

## Main declarations

* `Papers.arxiv_2202_12661.packingNumber_le_depth_edgeIdeal_sq_add_two`
* `Papers.arxiv_2202_12661.packingNumber_sub_two_le_depth_edgeIdeal_sq`
* `packingNumber_le_depth_edgeIdeal_sq_add_one_of_whiskeredTriangle_free`
  and `packingNumber_sub_one_le_depth_edgeIdeal_sq_of_whiskeredTriangle_free`
  (in `Papers.arxiv_2202_12661`)
* `Papers.arxiv_2202_12661.packingNumber_le_depth_edgeIdeal_sq_of_cliqueFree_three`
* `Papers.arxiv_2202_12661.packingNumber_le_depth_edgeIdeal_sq_int_of_cliqueFree_three`
* `Papers.arxiv_2202_12661.edgeIdeal_sq_eq_minimalSymbolicPow_two_of_cliqueFree_three`

## Source correspondence

Cites `main.tex` (`arXiv:2202.12661v1`):
* Theorem 3.6 (, lines 339–380):
  `packingNumber_le_depth_edgeIdeal_sq_add_two`,
  `packingNumber_sub_two_le_depth_edgeIdeal_sq`,
  `packingNumber_le_depth_edgeIdeal_sq_add_one_of_whiskeredTriangle_free`,
  `packingNumber_sub_one_le_depth_edgeIdeal_sq_of_whiskeredTriangle_free`,
  `packingNumber_le_depth_edgeIdeal_sq_of_cliqueFree_three`,
  `packingNumber_le_depth_edgeIdeal_sq_int_of_cliqueFree_three`,
  and `edgeIdeal_sq_eq_minimalSymbolicPow_two_of_cliqueFree_three` (`\cite[Lemma 3.10]{rty}`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators DirectSum Pointwise

universe u v

namespace Papers.arxiv_2202_12661

/-! ### 1. Edge-Subset Ideals, Quadratic Colon Decomposition, and Elimination -/

section EdgeSubsetColon

private noncomputable def edgeSpan (R : Type*) [CommSemiring R] {V : Type*} (F : Set (Sym2 V)) :
    Ideal (MvPolynomial V R) :=
  Ideal.span {p : MvPolynomial V R |
    ∃ u v : V, s(u, v) ∈ F ∧ p = MvPolynomial.X u * MvPolynomial.X v}

private lemma edgeSpan_empty (R : Type*) [CommSemiring R] {V : Type*} :
    edgeSpan R (∅ : Set (Sym2 V)) = ⊥ := by
  rw [edgeSpan, Ideal.span_eq_bot]
  rintro _ ⟨_, _, h, _⟩
  exact h.elim

private lemma edgeSpan_insert (R : Type*) [CommSemiring R] {V : Type*} (F : Set (Sym2 V))
    (u v : V) :
    edgeSpan R (insert s(u, v) F) =
      edgeSpan R F ⊔ Ideal.span {MvPolynomial.X u * MvPolynomial.X v} := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_))
  · rintro _ ⟨a, b, hab, rfl⟩
    rw [Set.mem_insert_iff] at hab
    rcases hab with heq | hF
    · refine Ideal.mem_sup_right ?_
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Ideal.mem_span_singleton_self _
      · rw [mul_comm]; exact Ideal.mem_span_singleton_self _
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨a, b, hF, rfl⟩)
  · rintro _ ⟨a, b, hF, rfl⟩
    exact Ideal.subset_span ⟨a, b, Set.mem_insert_of_mem _ hF, rfl⟩
  · rintro _ rfl
    exact Ideal.subset_span ⟨u, v, Set.mem_insert _ _, rfl⟩

private lemma edgeSpan_le_edgeIdeal (R : Type*) [CommSemiring R] {V : Type*}
    {G : SimpleGraph V} {F : Set (Sym2 V)} (hF : F ⊆ G.edgeSet) :
    edgeSpan R F ≤ G.edgeIdeal R := by
  rw [edgeSpan, Ideal.span_le]
  rintro _ ⟨a, b, hmem, rfl⟩
  exact G.mul_X_mem_edgeIdeal_of_adj R (hF hmem)

private lemma edgeSpan_edgeSet (R : Type*) [CommSemiring R] {V : Type*} (G : SimpleGraph V) :
    edgeSpan R G.edgeSet = G.edgeIdeal R := by
  refine le_antisymm (edgeSpan_le_edgeIdeal R Set.Subset.rfl) ?_
  rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
  rintro _ ⟨a, b, hadj, rfl⟩
  exact Ideal.subset_span ⟨a, b, hadj, rfl⟩

private lemma isMonomialIdeal_edgeSpan (R : Type*) [CommSemiring R] {V : Type*}
    (F : Set (Sym2 V)) :
    MvPolynomial.IsMonomialIdeal (edgeSpan R F) := by
  have heq : edgeSpan R F =
      Ideal.span ((fun m : V →₀ ℕ ↦ MvPolynomial.monomial m (1 : R)) ''
        {m : V →₀ ℕ | ∃ a b : V, s(a, b) ∈ F ∧ m = Finsupp.single a 1 + Finsupp.single b 1}) := by
    rw [edgeSpan]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, hF, rfl⟩
      exact ⟨Finsupp.single a 1 + Finsupp.single b 1, ⟨a, b, hF, rfl⟩, by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]⟩
    · rintro ⟨_, ⟨a, b, hF, rfl⟩, rfl⟩
      exact ⟨a, b, hF, by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]⟩
  rw [heq]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma mem_edgeSpan_monomial_iff (R : Type*) [CommSemiring R] [Nontrivial R] {V : Type*}
    {F : Set (Sym2 V)} {β : V →₀ ℕ} :
    MvPolynomial.monomial β (1 : R) ∈ edgeSpan R F ↔
      ∃ a b : V, s(a, b) ∈ F ∧ Finsupp.single a 1 + Finsupp.single b 1 ≤ β := by
  have heq : edgeSpan R F =
      Ideal.span ((fun m : V →₀ ℕ ↦ MvPolynomial.monomial m (1 : R)) ''
        {m : V →₀ ℕ | ∃ a b : V, s(a, b) ∈ F ∧ m = Finsupp.single a 1 + Finsupp.single b 1}) := by
    rw [edgeSpan]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, hF, rfl⟩
      exact ⟨Finsupp.single a 1 + Finsupp.single b 1, ⟨a, b, hF, rfl⟩, by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]⟩
    · rintro ⟨_, ⟨a, b, hF, rfl⟩, rfl⟩
      exact ⟨a, b, hF, by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]⟩
  rw [heq, MvPolynomial.mem_ideal_span_monomial_image]
  have hsupp : (MvPolynomial.monomial β (1 : R)).support = {β} := by
    classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  simp only [hsupp, Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨a, b, hF, rfl⟩, hle⟩ ↦ ⟨a, b, hF, hle⟩,
    fun ⟨a, b, hF, hle⟩ ↦ ⟨_, ⟨a, b, hF, rfl⟩, hle⟩⟩

private lemma colon_edgeIdeal_sq_sup_edgeSpan (R : Type*) [CommSemiring R] {V : Type*}
    {G : SimpleGraph V} {F : Set (Sym2 V)} (hF : F ⊆ G.edgeSet) {xi xj : V} (hij : G.Adj xi xj)
    (hnem : s(xi, xj) ∉ F) :
    (G.edgeIdeal R ^ 2 ⊔ edgeSpan R F).colon {MvPolynomial.X xi * MvPolynomial.X xj} =
      (G.edgeIdeal R ^ 2).colon {MvPolynomial.X xi * MvPolynomial.X xj} ⊔
        MvPolynomial.coordVarIdeal R
          {r ∈ (G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj} |
            s(r, xi) ∈ F ∨ s(r, xj) ∈ F} := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  let A : Set V :=
    {r ∈ (G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj} | s(r, xi) ∈ F ∨ s(r, xj) ∈ F}
  have hL_mon : MvPolynomial.IsMonomialIdeal
      ((G.edgeIdeal R ^ 2 ⊔ edgeSpan R F).colon {MvPolynomial.X xi * MvPolynomial.X xj}) := by
    rw [show (MvPolynomial.X xi * MvPolynomial.X xj : MvPolynomial V R) =
        MvPolynomial.monomial (Finsupp.single xi 1 + Finsupp.single xj 1) 1 from by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]]
    exact ((isMonomialIdeal_edgeIdeal_pow R G 2).sup
      (isMonomialIdeal_edgeSpan R F)).isMonomialIdeal_colon_singleton_monomial _
  refine le_antisymm ?_ (sup_le (fun x hx ↦ ?_) ?_)
  · rw [hL_mon.eq_span_monomial, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    rw [Set.mem_ofPred_eq, Submodule.mem_colon_singleton, smul_eq_mul] at hα
    have hmul_eq : MvPolynomial.monomial α (1 : R) * (MvPolynomial.X xi * MvPolynomial.X xj) =
        MvPolynomial.monomial (α + Finsupp.single xi 1 + Finsupp.single xj 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, mul_one, add_assoc]
    rw [hmul_eq] at hα
    rcases ((isMonomialIdeal_edgeIdeal_pow R G 2).monomial_mem_sup_iff
        (isMonomialIdeal_edgeSpan R F)).mp hα with hsq | hspan
    · refine Ideal.mem_sup_left ?_
      rw [Submodule.mem_colon_singleton, smul_eq_mul, hmul_eq]
      exact hsq
    · obtain ⟨a, b, habF, hle⟩ := (mem_edgeSpan_monomial_iff R).mp hspan
      have hadj_ab : G.Adj a b := hF habF
      by_cases ha : a = xi ∨ a = xj <;> by_cases hb : b = xi ∨ b = xj
      · exfalso
        apply hnem
        have heq_sym : s(a, b) = s(xi, xj) := by
          rw [Sym2.eq_iff]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hadj_ab.ne
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hadj_ab.ne
        exact heq_sym ▸ habF
      · refine Ideal.mem_sup_right ?_
        have hvb : b ∈ A := by
          refine ⟨⟨?_, hb⟩, ?_⟩
          · rcases ha with rfl | rfl
            · exact Or.inl hadj_ab
            · exact Or.inr hadj_ab
          · rcases ha with rfl | rfl
            · exact Or.inl (Sym2.eq_swap ▸ habF)
            · exact Or.inr (Sym2.eq_swap ▸ habF)
        have hαb : α b ≠ 0 := by
          have hb_le := hle b
          have hba : b ≠ a := hadj_ab.ne.symm
          have hbi : b ≠ xi := fun h ↦ hb (Or.inl h)
          have hbj : b ≠ xj := fun h ↦ hb (Or.inr h)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hba, Finsupp.single_eq_same, zero_add,
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hbi,
            Finsupp.single_eq_of_ne hbj, add_zero, add_zero] at hb_le
          omega
        rw [MvPolynomial.mem_coordVarIdeal_iff]
        intro m hm
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
        exact ⟨b, hvb, hαb⟩
      · refine Ideal.mem_sup_right ?_
        have hva : a ∈ A := by
          refine ⟨⟨?_, ha⟩, ?_⟩
          · rcases hb with rfl | rfl
            · exact Or.inl hadj_ab.symm
            · exact Or.inr hadj_ab.symm
          · rcases hb with rfl | rfl
            · exact Or.inl habF
            · exact Or.inr habF
        have hαa : α a ≠ 0 := by
          have ha_le := hle a
          have hab : a ≠ b := hadj_ab.ne
          have hai : a ≠ xi := fun h ↦ ha (Or.inl h)
          have haj : a ≠ xj := fun h ↦ ha (Or.inr h)
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab, add_zero,
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hai,
            Finsupp.single_eq_of_ne haj, add_zero, add_zero] at ha_le
          omega
        rw [MvPolynomial.mem_coordVarIdeal_iff]
        intro m hm
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
        exact ⟨a, hva, hαa⟩
      · refine Ideal.mem_sup_left ?_
        have hleα : Finsupp.single a 1 + Finsupp.single b 1 ≤ α := fun w ↦ by
          have hw := hle w
          by_cases hwa : w = a <;> by_cases hwb : w = b
          · exact absurd (hwa.symm.trans hwb) hadj_ab.ne
          · subst hwa
            have hwi : w ≠ xi := fun h ↦ ha (Or.inl h)
            have hwj : w ≠ xj := fun h ↦ ha (Or.inr h)
            rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hwb, add_zero]
            rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hwb, add_zero,
              Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hwi,
              Finsupp.single_eq_of_ne hwj, add_zero, add_zero] at hw
            exact hw
          · subst hwb
            have hwi : w ≠ xi := fun h ↦ hb (Or.inl h)
            have hwj : w ≠ xj := fun h ↦ hb (Or.inr h)
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hwa, Finsupp.single_eq_same, zero_add]
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hwa, Finsupp.single_eq_same, zero_add,
              Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hwi,
              Finsupp.single_eq_of_ne hwj, add_zero, add_zero] at hw
            exact hw
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hwa, Finsupp.single_eq_of_ne hwb,
              add_zero]
            exact Nat.zero_le _
        have hXab : MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : R) =
            MvPolynomial.X a * MvPolynomial.X b := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        have hmem_I : MvPolynomial.monomial α (1 : R) ∈ G.edgeIdeal R :=
          MvPolynomial.monomial_one_mem_of_le hleα
            (hXab.symm ▸ G.mul_X_mem_edgeIdeal_of_adj R hadj_ab)
        rw [Submodule.mem_colon_singleton, smul_eq_mul, sq]
        exact Ideal.mul_mem_mul hmem_I (G.mul_X_mem_edgeIdeal_of_adj R hij)
  · rw [Submodule.mem_colon_singleton] at hx ⊢
    exact Ideal.mem_sup_left hx
  · rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
    rcases hr.2 with hrF | hrF
    · have hmem : MvPolynomial.X r * MvPolynomial.X xi ∈ edgeSpan R F :=
        Ideal.subset_span ⟨r, xi, hrF, rfl⟩
      rw [← mul_assoc]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hmem)
    · have hmem : MvPolynomial.X r * MvPolynomial.X xj ∈ edgeSpan R F :=
        Ideal.subset_span ⟨r, xj, hrF, rfl⟩
      rw [mul_left_comm]
      exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hmem)

private lemma colon_edgeIdeal_sq_sup_coordVarIdeal (R : Type*) [CommSemiring R] {V : Type*}
    {G : SimpleGraph V} {xi xj : V} (hij : G.Adj xi xj)
    {A : Set V} (hxi : xi ∉ A) (hxj : xj ∉ A) :
    (G.edgeIdeal R ^ 2).colon {MvPolynomial.X xi * MvPolynomial.X xj} ⊔
        MvPolynomial.coordVarIdeal R A =
      Ideal.map (MvPolynomial.rename (Subtype.val : ↥Aᶜ → V)).toRingHom
          (((G.induce Aᶜ).edgeIdeal R ^ 2).colon
            {MvPolynomial.X (⟨xi, hxi⟩ : ↥Aᶜ) * MvPolynomial.X ⟨xj, hxj⟩}) ⊔
        MvPolynomial.coordVarIdeal R A := by
  let HA := G.induce Aᶜ
  let xi' : ↥Aᶜ := ⟨xi, hxi⟩
  let xj' : ↥Aᶜ := ⟨xj, hxj⟩
  have hij' : HA.Adj xi' xj' := hij
  rw [colon_edgeIdeal_sq_mul_X R hij, colon_edgeIdeal_sq_mul_X R hij', Ideal.map_sup,
    sup_right_comm, edgeIdeal_sup_coordVarIdeal R G A, ← sup_right_comm]
  refine le_antisymm (sup_le (sup_le (le_sup_left.trans le_sup_left) (Ideal.span_le.mpr ?_))
      le_sup_right)
    (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_right)
  · rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    by_cases h₁ : w₁ ∈ A
    · refine Ideal.mem_sup_right ?_
      rw [MvPolynomial.coordVarIdeal_def]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨w₁, h₁, rfl⟩)
    · by_cases h₂ : w₂ ∈ A
      · refine Ideal.mem_sup_right ?_
        rw [MvPolynomial.coordVarIdeal_def]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w₂, h₂, rfl⟩)
      · refine Ideal.mem_sup_left (Ideal.mem_sup_right ?_)
        have hmem : MvPolynomial.X (⟨w₁, h₁⟩ : ↥Aᶜ) * MvPolynomial.X ⟨w₂, h₂⟩ ∈
            Ideal.span {p : MvPolynomial ↥Aᶜ R |
              ∃ w₁ ∈ HA.neighborSet xi', ∃ w₂ ∈ HA.neighborSet xj',
                p = MvPolynomial.X w₁ * MvPolynomial.X w₂} :=
          Ideal.subset_span ⟨⟨w₁, h₁⟩, hw₁, ⟨w₂, h₂⟩, hw₂, rfl⟩
        simpa using Ideal.mem_map_of_mem
          (MvPolynomial.rename (Subtype.val : ↥Aᶜ → V)).toRingHom hmem
  · rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, rfl⟩
    refine Ideal.mem_sup_left (Ideal.mem_sup_right ?_)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.rename_X,
      MvPolynomial.rename_X]
    exact Ideal.subset_span ⟨w₁.1, hw₁, w₂.1, hw₂, rfl⟩

private lemma depth_colon_edgeIdeal_sq_sup_edgeSpan_ge {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) {F : Set (Sym2 V)} (hF : F ⊆ G.edgeSet)
    {xi xj : V} (hij : G.Adj xi xj) (hnem : s(xi, xj) ∉ F) {k : ℕ}
    (hk : k = 2 ∨ (k = 1 ∧ G.IsInducedSubgraphFree whiskeredTriangle) ∨ (k = 0 ∧ G.CliqueFree 3)) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K)
          ↥((G.edgeIdeal K ^ 2 ⊔ edgeSpan K F).colon {MvPolynomial.X xi * MvPolynomial.X xj})) +
        (k : ℕ∞) := by
  let A : Set V :=
    {r ∈ (G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj} | s(r, xi) ∈ F ∨ s(r, xj) ∈ F}
  have hA : A ⊆ G.neighborSet xi ∪ G.neighborSet xj := fun _ hr ↦ hr.1.1
  have hxi : xi ∉ A := fun hr ↦ hr.1.2 (Or.inl rfl)
  have hxj : xj ∉ A := fun hr ↦ hr.1.2 (Or.inr rfl)
  let HA := G.induce Aᶜ
  let xi' : ↥Aᶜ := ⟨xi, hxi⟩
  let xj' : ↥Aᶜ := ⟨xj, hxj⟩
  have hij' : HA.Adj xi' xj' := hij
  obtain ⟨hbot, htop⟩ := colon_edgeIdeal_sq_mul_X_ne_bot_and_ne_top K hij'
  have hhom := isHomogeneous_colon_edgeIdeal_sq_mul_X K HA xi' xj'
  rw [colon_edgeIdeal_sq_sup_edgeSpan K hF hij hnem,
    colon_edgeIdeal_sq_sup_coordVarIdeal K hij hxi hxj,
    depth_ideal_map_rename_compl_sup_coordVarIdeal A hhom hbot htop]
  rcases hk with rfl | ⟨rfl, hfree⟩ | ⟨rfl, htri⟩
  · exact depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge G hij hA hxi hxj
  · exact depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_whiskeredTriangle_free
      G hfree hij hA hxi hxj
  · simpa using depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_cliqueFree_three
      G htri hij hA hxi hxj

private lemma packingNumber_le_depth_edgeIdeal_sq_bound {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k = 2 ∨ (k = 1 ∧ G.IsInducedSubgraphFree whiskeredTriangle) ∨ (k = 0 ∧ G.CliqueFree 3)) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) ↥(G.edgeIdeal K ^ 2)) + (k : ℕ∞) := by
  classical
  have step : ∀ (l : List (Sym2 V)) (F : Set (Sym2 V)),
      l.Nodup → (∀ e ∈ l, e ∈ G.edgeSet ∧ e ∉ F) → F ⊆ G.edgeSet →
      (∀ e ∈ G.edgeSet, e ∈ F ∨ e ∈ l) →
      (G.packingNumber : ℕ∞) ≤
        (MvPolynomial.idealOfVars V K).depth
          (ModuleCat.of (MvPolynomial V K) ↥(G.edgeIdeal K ^ 2 ⊔ edgeSpan K F)) + (k : ℕ∞) := by
    intro l
    induction l with
    | nil =>
      intro F _ _ hF hcov
      have hFG : F = G.edgeSet := Set.Subset.antisymm hF fun e he ↦
        (hcov e he).resolve_right List.not_mem_nil
      rw [hFG, edgeSpan_edgeSet, sup_of_le_right (Ideal.pow_le_self (by decide))]
      exact le_self_add.trans
        ((packingNumber_add_one_le_depth_edgeIdeal (K := K) G).trans le_self_add)
    | cons e l ih =>
      intro F hnodup hl hF hcov
      obtain ⟨hFl, hnotF⟩ := List.forall_mem_cons.mp hl
      obtain ⟨heG, heF⟩ := hFl
      refine Sym2.inductionOn e (fun xi xj hnodup heG heF hcov ↦ ?_) hnodup heG heF hcov
      have hij : G.Adj xi xj := heG
      let I₀ : Ideal (MvPolynomial V K) := G.edgeIdeal K ^ 2 ⊔ edgeSpan K F
      have hI₀_mon : MvPolynomial.IsMonomialIdeal I₀ :=
        (isMonomialIdeal_edgeIdeal_pow K G 2).sup (isMonomialIdeal_edgeSpan K F)
      have hI₀_le : I₀ ≤ G.edgeIdeal K :=
        sup_le (Ideal.pow_le_self (by decide)) (edgeSpan_le_edgeIdeal K hF)
      have hI₀_top : I₀ ≠ ⊤ :=
        ne_top_of_le_ne_top (G.edgeIdeal_ne_top K) hI₀_le
      have hXij_mem : MvPolynomial.X xi * MvPolynomial.X xj ∈ MvPolynomial.idealOfVars V K :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨xi, rfl⟩)
      have hCol_mon :
          MvPolynomial.IsMonomialIdeal (I₀.colon {MvPolynomial.X xi * MvPolynomial.X xj}) := by
        rw [show (MvPolynomial.X xi * MvPolynomial.X xj : MvPolynomial V K) =
            MvPolynomial.monomial (Finsupp.single xi 1 + Finsupp.single xj 1) 1 from by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]]
        exact hI₀_mon.isMonomialIdeal_colon_singleton_monomial _
      have hSup_mon : MvPolynomial.IsMonomialIdeal
          (I₀ ⊔ Ideal.span {MvPolynomial.X xi * MvPolynomial.X xj}) := by
        refine hI₀_mon.sup ?_
        have hsp : Ideal.span ({MvPolynomial.X xi * MvPolynomial.X xj} : Set (MvPolynomial V K)) =
            Ideal.span ((fun m : V →₀ ℕ ↦ MvPolynomial.monomial m (1 : K)) ''
              {Finsupp.single xi 1 + Finsupp.single xj 1}) := by
          rw [Set.image_singleton, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hsp]
        exact MvPolynomial.isMonomialIdeal_span_monomial_image _
      have hsplit := depth_ideal_colon_inf_sup_le hI₀_mon.isHomogeneous hCol_mon.isHomogeneous
        hSup_mon.isHomogeneous hI₀_top hXij_mem
      have hleft : (G.packingNumber : ℕ∞) ≤
          (MvPolynomial.idealOfVars V K).depth
            (ModuleCat.of (MvPolynomial V K) ↥(I₀.colon {MvPolynomial.X xi * MvPolynomial.X xj})) +
            (k : ℕ∞) :=
        depth_colon_edgeIdeal_sq_sup_edgeSpan_ge G hF hij heF hk
      have hright : (G.packingNumber : ℕ∞) ≤
          (MvPolynomial.idealOfVars V K).depth
            (ModuleCat.of (MvPolynomial V K)
              ↥(I₀ ⊔ Ideal.span {MvPolynomial.X xi * MvPolynomial.X xj})) + (k : ℕ∞) := by
        have hnodup' : l.Nodup := (List.nodup_cons.mp hnodup).2
        have hmem_l : ∀ e' ∈ l, e' ∈ G.edgeSet ∧ e' ∉ insert s(xi, xj) F := fun e' he' ↦
          ⟨(hnotF e' he').1, fun hins ↦ hins.elim
            (fun heq ↦ (List.nodup_cons.mp hnodup).1 (heq ▸ he')) (hnotF e' he').2⟩
        have hF' : insert s(xi, xj) F ⊆ G.edgeSet := Set.insert_subset hij hF
        have hcov' : ∀ e' ∈ G.edgeSet, e' ∈ insert s(xi, xj) F ∨ e' ∈ l := fun e' he' ↦ by
          rcases hcov e' he' with h | h
          · exact Or.inl (Set.mem_insert_of_mem _ h)
          · rcases List.mem_cons.mp h with rfl | hl'
            · exact Or.inl (Set.mem_insert _ _)
            · exact Or.inr hl'
        have hIH := ih (insert s(xi, xj) F) hnodup' hmem_l hF' hcov'
        rwa [edgeSpan_insert, ← sup_assoc] at hIH
      have hmin : (G.packingNumber : ℕ∞) ≤
          min ((MvPolynomial.idealOfVars V K).depth
                (ModuleCat.of (MvPolynomial V K)
                  ↥(I₀.colon {MvPolynomial.X xi * MvPolynomial.X xj})))
              ((MvPolynomial.idealOfVars V K).depth
                (ModuleCat.of (MvPolynomial V K)
                  ↥(I₀ ⊔ Ideal.span {MvPolynomial.X xi * MvPolynomial.X xj}))) + (k : ℕ∞) := by
        rw [min_add]
        exact le_min hleft hright
      exact hmin.trans (add_le_add_left hsplit _)
  let edges : Finset (Sym2 V) := G.edgeFinset
  have hmain := step edges.toList ∅ (Finset.nodup_toList edges)
    (fun e he ↦ ⟨G.mem_edgeFinset.mp (Finset.mem_toList.mp he), Set.notMem_empty e⟩)
    (Set.empty_subset _)
    (fun e he ↦ Or.inr (Finset.mem_toList.mpr (G.mem_edgeFinset.mpr he)))
  rwa [edgeSpan_empty, sup_bot_eq] at hmain

end EdgeSubsetColon

/-! ### 2. Theorem 3.6: Lower Bounds for `depth_S I(G)^2` -/

section MainTheorems

/-- **Theorem 3.6(1) (, additive `ℕ∞` form).** Over `[Field K] [Fintype V]`, for
every finite simple graph `G`, `(G.packingNumber : ℕ∞) ≤ depth_𝔪 (G.edgeIdeal K ^ 2) + 2`. -/
theorem packingNumber_le_depth_edgeIdeal_sq_add_two {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) ↥(G.edgeIdeal K ^ 2)) + 2 :=
  packingNumber_le_depth_edgeIdeal_sq_bound G (Or.inl rfl)

/-- **Theorem 3.6(1) (, signed `WithTop ℤ` form).** Over `[Field K] [Fintype V]`,
for every finite simple graph `G`, `((G.packingNumber : ℤ) : WithTop ℤ) - 2 ≤
(depth_𝔪 (G.edgeIdeal K ^ 2)).map Int.ofNat`. -/
theorem packingNumber_sub_two_le_depth_edgeIdeal_sq {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) :
    ((G.packingNumber : ℤ) : WithTop ℤ) - 2 ≤
      ((MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) ↥(G.edgeIdeal K ^ 2))).map Int.ofNat :=
  withTop_int_sub_le_of_enat_le_add (packingNumber_le_depth_edgeIdeal_sq_add_two G)

/-- **Theorem 3.6(2) (, additive `ℕ∞` form).** Over `[Field K] [Fintype V]`, if `G`
is $W(K_3)$-free (`G.IsInducedSubgraphFree whiskeredTriangle`), then
`(G.packingNumber : ℕ∞) ≤ depth_𝔪 (G.edgeIdeal K ^ 2) + 1`. -/
theorem packingNumber_le_depth_edgeIdeal_sq_add_one_of_whiskeredTriangle_free
    {K : Type u} {V : Type v} [Field K] [Fintype V] (G : SimpleGraph V)
    (hfree : G.IsInducedSubgraphFree whiskeredTriangle) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) ↥(G.edgeIdeal K ^ 2)) + 1 :=
  packingNumber_le_depth_edgeIdeal_sq_bound G (Or.inr (Or.inl ⟨rfl, hfree⟩))

/-- **Theorem 3.6(2) (, signed `WithTop ℤ` form).** Over `[Field K] [Fintype V]`,
if `G` is $W(K_3)$-free, then `((G.packingNumber : ℤ) : WithTop ℤ) - 1 ≤
(depth_𝔪 (G.edgeIdeal K ^ 2)).map Int.ofNat`. -/
theorem packingNumber_sub_one_le_depth_edgeIdeal_sq_of_whiskeredTriangle_free
    {K : Type u} {V : Type v} [Field K] [Fintype V] (G : SimpleGraph V)
    (hfree : G.IsInducedSubgraphFree whiskeredTriangle) :
    ((G.packingNumber : ℤ) : WithTop ℤ) - 1 ≤
      ((MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) ↥(G.edgeIdeal K ^ 2))).map Int.ofNat :=
  withTop_int_sub_le_of_enat_le_add
    (packingNumber_le_depth_edgeIdeal_sq_add_one_of_whiskeredTriangle_free G hfree)

/-- **Theorem 3.6(3) (, `ℕ∞` form).** Over `[Field K] [Fintype V]`, if `G` is
triangle-free (`G.CliqueFree 3`), then `(G.packingNumber : ℕ∞) ≤ depth_𝔪 (G.edgeIdeal K ^ 2)`.
-/
theorem packingNumber_le_depth_edgeIdeal_sq_of_cliqueFree_three
    {K : Type u} {V : Type v} [Field K] [Fintype V] (G : SimpleGraph V) (hfree : G.CliqueFree 3) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) ↥(G.edgeIdeal K ^ 2)) := by
  simpa using packingNumber_le_depth_edgeIdeal_sq_bound G (Or.inr (Or.inr ⟨rfl, hfree⟩))

/-- **Theorem 3.6(3) (, `WithTop ℤ` form).** Over `[Field K] [Fintype V]`, if `G` is
triangle-free, then `((G.packingNumber : ℤ) : WithTop ℤ) ≤
(depth_𝔪 (G.edgeIdeal K ^ 2)).map Int.ofNat`. -/
theorem packingNumber_le_depth_edgeIdeal_sq_int_of_cliqueFree_three
    {K : Type u} {V : Type v} [Field K] [Fintype V] (G : SimpleGraph V) (hfree : G.CliqueFree 3) :
    ((G.packingNumber : ℤ) : WithTop ℤ) ≤
      ((MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) ↥(G.edgeIdeal K ^ 2))).map Int.ofNat := by
  simpa using withTop_int_sub_le_of_enat_le_add (k := 0)
    (by simpa using packingNumber_le_depth_edgeIdeal_sq_of_cliqueFree_three (K := K) G hfree)

end MainTheorems

/-! ### 3. Rinaldo–Terai–Yoshida: $I(G)^2 = I(G)^{(2)}$ for Triangle-Free Graphs -/

section TriangleFreeSymbolicSquare

private lemma exists_subset_isMinimalVertexCover {V : Type*} [Finite V] {G : SimpleGraph V}
    {D : Set V} (hD : G.IsVertexCover D) :
    ∃ C ⊆ D, G.IsMinimalVertexCover C := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices key : ∀ (n : ℕ) (D : Finset V), D.card = n → G.IsVertexCover (D : Set V) →
      ∃ C : Finset V, C ⊆ D ∧ G.IsMinimalVertexCover (C : Set V) by
    obtain ⟨C, hCD, hCmin⟩ := key D.toFinite.toFinset.card D.toFinite.toFinset rfl
      (by simpa using hD)
    exact ⟨C, fun x hx ↦ (D.toFinite.mem_toFinset).mp (hCD hx), hCmin⟩
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro D hn hDc
  by_cases hmin : G.IsMinimalVertexCover (D : Set V)
  · exact ⟨D, Finset.Subset.rfl, hmin⟩
  · rw [SimpleGraph.isMinimalVertexCover_iff, not_and] at hmin
    push Not at hmin
    obtain ⟨E, hEc, hED, hnot⟩ := hmin hDc
    have hEfin : E.Finite := D.finite_toSet.subset hED
    have hE_ssub : hEfin.toFinset ⊂ D := by
      rw [← Finset.coe_ssubset, Set.Finite.coe_toFinset]
      exact ssubset_of_subset_not_subset hED hnot
    have hcard_lt : hEfin.toFinset.card < n := hn ▸ Finset.card_lt_card hE_ssub
    obtain ⟨C, hCE, hCmin⟩ := ih _ hcard_lt _ rfl (by simpa using hEc)
    exact ⟨C, hCE.trans (Finset.ssubset_iff_subset_ne.mp hE_ssub).1, hCmin⟩

private lemma coordVarIdeal_mem_minimalPrimes_of_isMinimalVertexCover (R : Type*) [CommRing R]
    [IsDomain R] {V : Type*} {G : SimpleGraph V} {C : Set V} (hC : G.IsMinimalVertexCover C) :
    MvPolynomial.coordVarIdeal R C ∈ (G.edgeIdeal R).minimalPrimes := by
  have hC' := SimpleGraph.isMinimalVertexCover_iff.mp hC
  refine ⟨⟨MvPolynomial.isPrime_coordVarIdeal R C, ?_⟩, fun Q ⟨hQ_prime, hGQ⟩ hQP ↦ ?_⟩
  · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    rcases hC'.1 huv with hu | hv
    · rw [MvPolynomial.coordVarIdeal_def]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨u, hu, rfl⟩)
    · rw [MvPolynomial.coordVarIdeal_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, hv, rfl⟩)
  · let D : Set V := {v : V | MvPolynomial.X v ∈ Q}
    have hDc : G.IsVertexCover D := fun u v huv ↦
      hQ_prime.mem_or_mem (hGQ (G.mul_X_mem_edgeIdeal_of_adj R huv))
    have hDC : D ⊆ C := fun v hv ↦ by
      have hv_mem : MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal R C := hQP hv
      rw [MvPolynomial.mem_coordVarIdeal_iff] at hv_mem
      have hsupp : Finsupp.single v 1 ∈ (MvPolynomial.X v : MvPolynomial V R).support := by
        classical
        rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
        exact Finset.mem_singleton_self _
      obtain ⟨w, hwC, hne⟩ := hv_mem _ hsupp
      by_cases hvw : v = w
      · exact hvw ▸ hwC
      · exact absurd (Finsupp.single_eq_of_ne (Ne.symm hvw)) hne
    have hCD := hC'.2 hDc hDC
    rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hvC, rfl⟩
    exact hCD hvC

private lemma two_le_sum_of_mem_symbolicPow_coordVarIdeal {R : Type*} [CommRing R] [IsDomain R]
    {V : Type*} {C : Finset V} [(MvPolynomial.coordVarIdeal R (C : Set V)).IsPrime]
    {f : MvPolynomial V R}
    (hf : f ∈ (MvPolynomial.coordVarIdeal R (C : Set V)).symbolicPow 2) :
    ∀ m ∈ f.support, 2 ≤ ∑ c ∈ C, m c := by
  classical
  let P : Ideal (MvPolynomial V R) := MvPolynomial.coordVarIdeal R (C : Set V)
  let degC : (V →₀ ℕ) → ℕ := fun α ↦ ∑ c ∈ C, α c
  have hdegC_add : ∀ α β : V →₀ ℕ, degC (α + β) = degC α + degC β := fun α β ↦ by
    simp [degC, Finset.sum_add_distrib]
  have hmem_P_iff : ∀ g : MvPolynomial V R, g ∈ P ↔ ∀ α ∈ g.support, 1 ≤ degC α := fun g ↦ by
    rw [MvPolynomial.mem_coordVarIdeal_iff]
    refine forall₂_congr fun α _ ↦ ?_
    simp only [degC, Nat.one_le_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_coe,
      not_forall]
    exact ⟨fun ⟨c, hc, hne⟩ ↦ ⟨c, hc, hne⟩, fun ⟨c, hc, hne⟩ ↦ ⟨c, hc, hne⟩⟩
  have hmem_P2_of : ∀ g : MvPolynomial V R, (∀ α ∈ g.support, 2 ≤ degC α) → g ∈ P ^ 2 := by
    intro g hg
    rw [g.as_sum]
    refine Ideal.sum_mem _ fun α hα ↦ ?_
    have h2 : 2 ≤ ∑ c ∈ C, α c := hg α hα
    have hne0 : ∑ c ∈ C, α c ≠ 0 := by omega
    obtain ⟨c₁, hc₁C, hc₁0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    let α₁ := α - Finsupp.single c₁ 1
    have hα₁ : α = α₁ + Finsupp.single c₁ 1 := by
      ext w
      by_cases hwc : w = c₁
      · subst hwc; simp [α₁]; omega
      · simp [α₁, hwc]
    have h2' : 1 ≤ ∑ c ∈ C, α₁ c := by
      have hc₁_le : α c₁ = α₁ c₁ + 1 := by simp [α₁]; omega
      have hsum_eq : degC α = degC α₁ + 1 := by
        rw [hα₁, hdegC_add]
        dsimp [degC]
        rw [Finset.sum_eq_single c₁ (fun _ _ hne ↦ Finsupp.single_eq_of_ne hne)
          (fun h ↦ absurd hc₁C h), Finsupp.single_eq_same]
      dsimp [degC] at hsum_eq
      omega
    obtain ⟨c₂, hc₂C, hc₂0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ c ∈ C, α₁ c ≠ 0)
    let α₂ := α₁ - Finsupp.single c₂ 1
    have hα₂ : α₁ = α₂ + Finsupp.single c₂ 1 := by
      ext w
      by_cases hwc : w = c₂
      · subst hwc; simp [α₂]; omega
      · simp [α₂, hwc]
    have hprod : MvPolynomial.monomial α (g.coeff α) =
        (MvPolynomial.monomial α₂ (g.coeff α) * MvPolynomial.X c₂) * MvPolynomial.X c₁ := by
      rw [hα₁, hα₂, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
    rw [hprod, sq]
    refine Ideal.mul_mem_mul ?_ ?_
    · dsimp only [P]; rw [MvPolynomial.coordVarIdeal_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c₂, hc₂C, rfl⟩)
    · dsimp only [P]; rw [MvPolynomial.coordVarIdeal_def]
      exact Ideal.subset_span ⟨c₁, hc₁C, rfl⟩
  have hdeg_P2 : ∀ g ∈ P ^ 2, ∀ α ∈ g.support, 2 ≤ degC α := by
    intro g hg
    rw [sq] at hg
    refine Submodule.mul_induction_on hg (fun a ha b hb α hα ↦ ?_) (fun x y hx hy α hα ↦ ?_)
    · obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hα)
      rw [hdegC_add]
      have h1 := (hmem_P_iff a).mp ha α₁ hα₁
      have h2 := (hmem_P_iff b).mp hb α₂ hα₂
      omega
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
      · exact hx α h
      · exact hy α h
  obtain ⟨s, hsP, hsf⟩ := Ideal.mem_symbolicPow_iff.mp hf
  let s₀ : MvPolynomial V R :=
    ∑ β ∈ s.support.filter (fun β ↦ degC β = 0), MvPolynomial.monomial β (s.coeff β)
  let s_pos : MvPolynomial V R :=
    ∑ β ∈ s.support.filter (fun β ↦ 1 ≤ degC β), MvPolynomial.monomial β (s.coeff β)
  have hs_split : s = s₀ + s_pos := by
    have hsum : s.support =
        s.support.filter (fun β ↦ degC β = 0) ∪ s.support.filter (fun β ↦ 1 ≤ degC β) := by
      ext β
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases Nat.eq_zero_or_pos (degC β) with h0 | h1
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h1⟩
    have hdisj : Disjoint (s.support.filter (fun β ↦ degC β = 0))
        (s.support.filter (fun β ↦ 1 ≤ degC β)) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    conv_lhs => rw [s.as_sum, hsum, Finset.sum_union hdisj]
  have hs_pos_mem : s_pos ∈ P := by
    refine (hmem_P_iff s_pos).mpr fun α hα ↦ ?_
    obtain ⟨β, hβ, hβsupp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβsupp)]
    exact (Finset.mem_filter.mp hβ).2
  have hs₀_ne : s₀ ≠ 0 := fun hz ↦ hsP <| by
    rw [hs_split, hz, zero_add]; exact hs_pos_mem
  have hs₀_deg : ∀ β ∈ s₀.support, degC β = 0 := fun β hβ ↦ by
    obtain ⟨γ, hγ, hγsupp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hβ)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγsupp)]
    exact (Finset.mem_filter.mp hγ).2
  let f₀ : MvPolynomial V R :=
    ∑ α ∈ f.support.filter (fun α ↦ degC α = 0), MvPolynomial.monomial α (f.coeff α)
  let f₁ : MvPolynomial V R :=
    ∑ α ∈ f.support.filter (fun α ↦ degC α = 1), MvPolynomial.monomial α (f.coeff α)
  let f₂ : MvPolynomial V R :=
    ∑ α ∈ f.support.filter (fun α ↦ 2 ≤ degC α), MvPolynomial.monomial α (f.coeff α)
  have hf_split : f = f₀ + f₁ + f₂ := by
    have hsum : f.support =
        (f.support.filter (fun α ↦ degC α = 0) ∪ f.support.filter (fun α ↦ degC α = 1)) ∪
          f.support.filter (fun α ↦ 2 ≤ degC α) := by
      ext α
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left⟩
      rcases lt_trichotomy (degC α) 1 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨h, by omega⟩)
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
    have hdisj1 : Disjoint (f.support.filter (fun α ↦ degC α = 0))
        (f.support.filter (fun α ↦ degC α = 1)) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hdisj2 : Disjoint (f.support.filter (fun α ↦ degC α = 0) ∪
        f.support.filter (fun α ↦ degC α = 1)) (f.support.filter (fun α ↦ 2 ≤ degC α)) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
         Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
    conv_lhs => rw [f.as_sum, hsum, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hf₁_deg : ∀ α ∈ f₁.support, degC α = 1 := fun α hα ↦ by
    obtain ⟨γ, hγ, hγsupp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγsupp)]
    exact (Finset.mem_filter.mp hγ).2
  have hf₀_deg : ∀ α ∈ f₀.support, degC α = 0 := fun α hα ↦ by
    obtain ⟨γ, hγ, hγsupp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγsupp)]
    exact (Finset.mem_filter.mp hγ).2
  have hf₁_mem : f₁ ∈ P := (hmem_P_iff f₁).mpr fun α hα ↦ by rw [hf₁_deg α hα]
  have hf₂_mem : f₂ ∈ P ^ 2 := hmem_P2_of f₂ fun α hα ↦ by
    obtain ⟨γ, hγ, hγsupp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγsupp)]
    exact (Finset.mem_filter.mp hγ).2
  have hf₀_zero : f₀ = 0 := by
    have hprod_mem : s₀ * f₀ ∈ P := by
      have hid : s₀ * f₀ = s * f - (s_pos * f + s₀ * f₁ + s₀ * f₂) := by
        rw [hs_split, hf_split]; ring
      rw [hid]
      exact P.sub_mem (Ideal.pow_le_self (by decide) hsf)
        (P.add_mem (P.add_mem (P.mul_mem_right _ hs_pos_mem) (P.mul_mem_left _ hf₁_mem))
          (P.mul_mem_left _ (Ideal.pow_le_self (by decide) hf₂_mem)))
    have hprod_zero : s₀ * f₀ = 0 := by
      by_contra hnz
      obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hnz)
      have h1 := (hmem_P_iff _).mp hprod_mem γ hγ
      obtain ⟨β, hβ, α, hα, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul s₀ f₀ hγ)
      rw [hdegC_add, hs₀_deg β hβ, hf₀_deg α hα] at h1
      omega
    exact (mul_eq_zero.mp hprod_zero).resolve_left hs₀_ne
  have hf₁_zero : f₁ = 0 := by
    have hprod_mem : s₀ * f₁ ∈ P ^ 2 := by
      have hid : s₀ * f₁ = s * f - (s_pos * f₁ + s * f₂) := by
        rw [hs_split, hf_split, hf₀_zero, zero_add]; ring
      rw [hid]
      refine (P ^ 2).sub_mem hsf ((P ^ 2).add_mem ?_ ((P ^ 2).mul_mem_left s hf₂_mem))
      rw [sq]
      exact Ideal.mul_mem_mul hs_pos_mem hf₁_mem
    have hprod_zero : s₀ * f₁ = 0 := by
      by_contra hnz
      obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hnz)
      have h2 := hdeg_P2 _ hprod_mem γ hγ
      obtain ⟨β, hβ, α, hα, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul s₀ f₁ hγ)
      rw [hdegC_add, hs₀_deg β hβ, hf₁_deg α hα] at h2
      omega
    exact (mul_eq_zero.mp hprod_zero).resolve_left hs₀_ne
  intro m hm
  have hf_eq : f = f₂ := by rw [hf_split, hf₀_zero, hf₁_zero, zero_add, zero_add]
  rw [hf_eq] at hm
  obtain ⟨γ, hγ, hγsupp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγsupp)]
  exact (Finset.mem_filter.mp hγ).2

/-- **Rinaldo–Terai–Yoshida (`\cite[Lemma 3.10]{rty}`).** Over any commutative domain `R` and
finite vertex type `V`, if a simple graph `G` is triangle-free (`G.CliqueFree 3`), then the
second ordinary power and second symbolic power of its edge ideal coincide:
`G.edgeIdeal R ^ 2 = (G.edgeIdeal R).minimalSymbolicPow 2`. -/
theorem edgeIdeal_sq_eq_minimalSymbolicPow_two_of_cliqueFree_three {R : Type*} {V : Type*}
    [CommRing R] [IsDomain R] [Finite V] {G : SimpleGraph V} (hfree : G.CliqueFree 3) :
    G.edgeIdeal R ^ 2 = (G.edgeIdeal R).minimalSymbolicPow 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm (Ideal.pow_le_minimalSymbolicPow (G.edgeIdeal R) 2) fun f hf ↦ ?_
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hcov_bound : ∀ C : Set V, G.IsMinimalVertexCover C →
      2 ≤ ∑ c ∈ C.toFinite.toFinset, m c := fun C hC ↦ by
    have hP_min : MvPolynomial.coordVarIdeal R C ∈ (G.edgeIdeal R).minimalPrimes :=
      coordVarIdeal_mem_minimalPrimes_of_isMinimalVertexCover R hC
    have : (MvPolynomial.coordVarIdeal R C).IsPrime := MvPolynomial.isPrime_coordVarIdeal R C
    have hfP := Ideal.mem_minimalSymbolicPow_iff_forall.mp hf
      (MvPolynomial.coordVarIdeal R C) hP_min
    have : (MvPolynomial.coordVarIdeal R ((C.toFinite.toFinset : Finset V) : Set V)).IsPrime :=
      MvPolynomial.isPrime_coordVarIdeal R _
    have hfC : f ∈ (MvPolynomial.coordVarIdeal R
        ((C.toFinite.toFinset : Finset V) : Set V)).symbolicPow 2 := by
      simpa using hfP
    exact two_le_sum_of_mem_symbolicPow_coordVarIdeal hfC m hm
  have hnot_indep : ¬ G.IsIndepSet (m.support : Set V) := by
    intro hind
    have hcov : G.IsVertexCover (m.support : Set V)ᶜ :=
      G.isVertexCover_iff_isIndepSet_compl.mpr (by simpa using hind)
    obtain ⟨C, hCD, hCmin⟩ := exists_subset_isMinimalVertexCover hcov
    have h2 := hcov_bound C hCmin
    have h0 : ∑ c ∈ C.toFinite.toFinset, m c = 0 := Finset.sum_eq_zero fun c hc ↦ by
      have hcC : c ∈ C := (C.toFinite.mem_toFinset).mp hc
      exact Finsupp.notMem_support_iff.mp (hCD hcC)
    omega
  rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot_indep
  push Not at hnot_indep
  obtain ⟨u, hu, v, hv, huv_ne, huv_adj⟩ := hnot_indep
  let m' : V →₀ ℕ := m - (Finsupp.single u 1 + Finsupp.single v 1)
  have hm_eq : m = m' + (Finsupp.single u 1 + Finsupp.single v 1) := by
    ext w
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.add_apply]
    by_cases hwu : w = u
    · subst hwu
      have hmu : 1 ≤ m w := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
      simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv_ne, hmu]
    · by_cases hwv : w = v
      · subst hwv
        have hmv : 1 ≤ m w := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
        simp [Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_same, hmv]
      · simp [Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_of_ne hwv]
  have hXuv : MvPolynomial.X u * MvPolynomial.X v ∈ G.edgeIdeal R :=
    G.mul_X_mem_edgeIdeal_of_adj R huv_adj
  by_cases hm'_indep : G.IsIndepSet (m'.support : Set V)
  · have hIu_not : ¬ G.IsIndepSet (insert u (m'.support : Set V)) := fun hind ↦ by
      have hcov : G.IsVertexCover (insert u (m'.support : Set V))ᶜ :=
        G.isVertexCover_iff_isIndepSet_compl.mpr (by simpa using hind)
      obtain ⟨C, hCD, hCmin⟩ := exists_subset_isMinimalVertexCover hcov
      have h2 := hcov_bound C hCmin
      have hle1 : ∑ c ∈ C.toFinite.toFinset, m c ≤
          ∑ c ∈ C.toFinite.toFinset, Finsupp.single v 1 c :=
        Finset.sum_le_sum fun c hc ↦ by
          have hcC : c ∈ C := (C.toFinite.mem_toFinset).mp hc
          have hc_not := hCD hcC
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Finset.mem_coe,
            Finsupp.mem_support_iff, not_or, not_not] at hc_not
          rw [hm_eq, Finsupp.add_apply, Finsupp.add_apply, hc_not.2,
            Finsupp.single_eq_of_ne hc_not.1, zero_add, zero_add]
      have hle_single : ∑ c ∈ C.toFinite.toFinset, Finsupp.single v 1 c ≤ 1 := by
        by_cases hvC : v ∈ C.toFinite.toFinset
        · rw [Finset.sum_eq_single v (fun _ _ hne ↦ Finsupp.single_eq_of_ne hne)
            (fun h ↦ absurd hvC h), Finsupp.single_eq_same]
        · rw [Finset.sum_eq_zero fun c hc ↦ Finsupp.single_eq_of_ne fun (h : c = v) ↦ hvC (h ▸ hc)]
          omega
      omega
    have hIv_not : ¬ G.IsIndepSet (insert v (m'.support : Set V)) := fun hind ↦ by
      have hcov : G.IsVertexCover (insert v (m'.support : Set V))ᶜ :=
        G.isVertexCover_iff_isIndepSet_compl.mpr (by simpa using hind)
      obtain ⟨C, hCD, hCmin⟩ := exists_subset_isMinimalVertexCover hcov
      have h2 := hcov_bound C hCmin
      have hle1 : ∑ c ∈ C.toFinite.toFinset, m c ≤
          ∑ c ∈ C.toFinite.toFinset, Finsupp.single u 1 c :=
        Finset.sum_le_sum fun c hc ↦ by
          have hcC : c ∈ C := (C.toFinite.mem_toFinset).mp hc
          have hc_not := hCD hcC
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Finset.mem_coe,
            Finsupp.mem_support_iff, not_or, not_not] at hc_not
          rw [hm_eq, Finsupp.add_apply, Finsupp.add_apply, hc_not.2,
            Finsupp.single_eq_of_ne hc_not.1, zero_add, add_zero]
      have hle_single : ∑ c ∈ C.toFinite.toFinset, Finsupp.single u 1 c ≤ 1 := by
        by_cases huC : u ∈ C.toFinite.toFinset
        · rw [Finset.sum_eq_single u (fun _ _ hne ↦ Finsupp.single_eq_of_ne hne)
            (fun h ↦ absurd huC h), Finsupp.single_eq_same]
        · rw [Finset.sum_eq_zero fun c hc ↦ Finsupp.single_eq_of_ne fun (h : c = u) ↦ huC (h ▸ hc)]
          omega
      omega
    have hex_w₁ : ∃ w₁ ∈ m'.support, G.Adj u w₁ := by
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hIu_not
      push Not at hIu_not
      obtain ⟨a, ha, b, hb, _, hab⟩ := hIu_not
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      · exact (G.loopless.irrefl _ hab).elim
      · exact ⟨b, hb', hab⟩
      · exact ⟨a, ha', hab.symm⟩
      · exact absurd hab (hm'_indep ha' hb' (G.ne_of_adj hab))
    have hex_w₂ : ∃ w₂ ∈ m'.support, G.Adj v w₂ := by
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hIv_not
      push Not at hIv_not
      obtain ⟨a, ha, b, hb, _, hab⟩ := hIv_not
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      · exact (G.loopless.irrefl _ hab).elim
      · exact ⟨b, hb', hab⟩
      · exact ⟨a, ha', hab.symm⟩
      · exact absurd hab (hm'_indep ha' hb' (G.ne_of_adj hab))
    obtain ⟨w₁, hw₁, huw₁⟩ := hex_w₁
    obtain ⟨w₂, hw₂, hvw₂⟩ := hex_w₂
    have hw₁₂ : w₁ ≠ w₂ := fun heq ↦ by
      subst heq
      refine hfree {u, v, w₁} ?_
      simp only [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact huv_adj
        · exact huw₁
        · exact huv_adj.symm
        · exact (hab rfl).elim
        · exact hvw₂
        · exact huw₁.symm
        · exact hvw₂.symm
        · exact (hab rfl).elim
      · have h1 : u ≠ v := G.ne_of_adj huv_adj
        have h2 : u ≠ w₁ := G.ne_of_adj huw₁
        have h3 : v ≠ w₁ := G.ne_of_adj hvw₂
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    have hle_m' : Finsupp.single w₁ 1 + Finsupp.single w₂ 1 ≤ m' := fun z ↦ by
      rw [Finsupp.add_apply]
      by_cases hzw₁ : z = w₁
      · subst hzw₁
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hw₁₂, add_zero]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw₁)
      · by_cases hzw₂ : z = w₂
        · subst hzw₂
          rw [Finsupp.single_eq_of_ne hzw₁, Finsupp.single_eq_same, zero_add]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hw₂)
        · rw [Finsupp.single_eq_of_ne hzw₁, Finsupp.single_eq_of_ne hzw₂, add_zero]
          exact Nat.zero_le _
    obtain ⟨δ, hδ⟩ := exists_add_of_le hle_m'
    have hm_split : m = δ + (Finsupp.single u 1 + Finsupp.single w₁ 1) +
        (Finsupp.single v 1 + Finsupp.single w₂ 1) := by
      rw [hm_eq, hδ]; abel
    have hmon_eq : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.monomial δ (f.coeff m) *
          (MvPolynomial.X u * MvPolynomial.X w₁) *
          (MvPolynomial.X v * MvPolynomial.X w₂) := by
      rw [hm_split]
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc]
    rw [hmon_eq, sq]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (G.mul_X_mem_edgeIdeal_of_adj R huw₁))
      (G.mul_X_mem_edgeIdeal_of_adj R hvw₂)
  · rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hm'_indep
    push Not at hm'_indep
    obtain ⟨a, ha, b, hb, hab_ne, hab_adj⟩ := hm'_indep
    have hle_m' : Finsupp.single a 1 + Finsupp.single b 1 ≤ m' := fun z ↦ by
      rw [Finsupp.add_apply]
      by_cases hza : z = a
      · subst hza
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab_ne, add_zero]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
      · by_cases hzb : z = b
        · subst hzb
          rw [Finsupp.single_eq_of_ne hza, Finsupp.single_eq_same, zero_add]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb)
        · rw [Finsupp.single_eq_of_ne hza, Finsupp.single_eq_of_ne hzb, add_zero]
          exact Nat.zero_le _
    obtain ⟨δ, hδ⟩ := exists_add_of_le hle_m'
    have hm_split : m = δ + (Finsupp.single a 1 + Finsupp.single b 1) +
        (Finsupp.single u 1 + Finsupp.single v 1) := by
      rw [hm_eq, hδ]; abel
    have hmon_eq : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.monomial δ (f.coeff m) *
          (MvPolynomial.X a * MvPolynomial.X b) *
          (MvPolynomial.X u * MvPolynomial.X v) := by
      rw [hm_split]
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc]
    rw [hmon_eq, sq]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (G.mul_X_mem_edgeIdeal_of_adj R hab_adj)) hXuv

end TriangleFreeSymbolicSquare

end Papers.arxiv_2202_12661
