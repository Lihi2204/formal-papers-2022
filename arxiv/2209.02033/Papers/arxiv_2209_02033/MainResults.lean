module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Wiedmer, "Right-angled Artin groups
   as finite-index subgroups of their outer automorphism groups", arXiv:2209.02033v2,
   https://arxiv.org/abs/2209.02033, DOI: https://doi.org/10.1112/blms.12975. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.DayWade
public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.WadeBruck
public import Papers.arxiv_2209_02033.Construction
public import Papers.arxiv_2209_02033.RigidAutomorphisms
public import Papers.arxiv_2209_02033.RigidConstruction
public import Papers.arxiv_2209_02033.SmallGraphs

import PaperLib.GroupTheory.RightAngledArtin.NormalForm
import Mathlib.Tactic

/-!
# Main Results of Wiedmer (`arXiv:2209.02033v2`)

This module assembles all main theorems, lemmas, corollaries, remarks, and Appendix A realizations
from Manuel Wiedmer, *Right-angled Artin groups as finite-index subgroups of their outer
automorphism groups* (`arXiv:2209.02033v2`, DOI `10.1112/blms.12975`), together with a formal
counterexample to the literal `min(N(v) - 1, 0)` typo at `main.tex:155` and a joint non-vacuity
witness on the 4-cycle `C₄`.

## Declarations and Source Correspondence

- **Section 2 (Preliminaries)**:
  - `theorem_2_2_finiteIndex_iff` (Theorem 2.2, `thm:condforfiniteindex`),
    `theorem_2_2_quotient_equiv` (`main.tex:132`): proved under standard Lean axioms via
    `PaperLib.GroupTheory.RightAngledArtin.OuterAut.WadeBruck`.
  - `theorem_2_5_pso_isRaag_iff`, `theorem_2_5_pso_equiv_dayWade` (Theorem 2.5,
    `thm:condforpsobeingaraag`): via `PaperLib.GroupTheory.RightAngledArtin.OuterAut.DayWade`.
  - `remark_complete_graph_pso_trivial` (`main.tex:162-164`): proved under standard Lean axioms.
- **Section 3 (Constructions $\Gamma(\Lambda)$ and $\Gamma'(\Lambda)$)**:
  - `lemma_3_2_pso_gammaGraph_equiv` (Lemma 3.2, `lem:PSOAGammaisALambda`),
    `lemma_3_3_pso_gammaGraph_finiteIndex` (Lemma 3.3, `lem:PSOAGammahasfiniteindex`, standard Lean
    axioms), `theorem_3_1_exists_graph_pso_equiv_finiteIndex` (Theorem 3.1,
    `thm:anyraagisfinindsubgrofoutraag`), `theorem_A_raag_finiteIndex_subgroup_out` (Theorem A,
    `thm:anyraagisfinindsubgrofoutraagintro`).
  - `lemma_3_5_pso_gammaPrimeGraph_equiv` (Lemma 3.5, `lem:PSOAGamma'isALambda`),
    `lemma_3_6_pso_gammaPrimeGraph_finiteIndex` (Lemma 3.6, `lem:PSOAGamma'hasfiniteindex`,
    standard Lean axioms), `lemma_3_7_gammaPrimeGraph_no_nontrivial_aut` (Lemma 3.7,
    `lem:Gamma'hasnographautos`, standard Lean axioms), `theorem_3_4_exists_rigid_graph`
    (Theorem 3.4, `thm:anyraagisfinindsubgrofoutraagnographauto`).
  - `corollary_3_8_normal_pso_gammaPrimeGraph`, `corollary_3_8_quotient_equiv`,
    `corollary_3_8_index` (Corollary 3.8, `cor:structureofquotient`, standard Lean axioms),
    `corollary_3_8_all_graphs` (Abstract and `main.tex:885` for all finite graphs).
- **Appendix A and Section 4**:
  - `appendix_A_empty_graph` (standard Lean axioms), `appendix_A_smallGamma1`,
    `appendix_A_smallGamma2`, `appendix_A_smallGamma3` (`app:smallgraphs`).
  - `section_4_outQuotient_equiv_autQuotient`, `section_4_index_pso_eq_index_psa`
    (`main.tex:904-908`, standard Lean axioms).
- **Erratum Counterexample (`main.tex:155`) and Non-Vacuity**:
  - `LiteralMinDayWadeVertex`, `literalMinDayWadeGraph`, `erratum_main_tex_155_counterexample`
    (proved under standard Lean axioms on `smallGamma1`).
  - `cycle4`, `nonvacuity_cycle4_rigid_realization`.
-/

public section

namespace Papers.arxiv_2209_02033

open SimpleGraph SimpleGraph.RightAngledArtinGroup

universe u v

/-! ### 1. Section 2 Preliminaries (Theorems 2.2 and 2.5, Complete-Graph Remark) -/

section Preliminaries

/-- **Theorem 2.2 (`thm:condforfiniteindex`, Wade--Brück)**: for any finite simple graph `Γ`, the
no-transvections condition `∀ v w, lk(v) ⊆ st(w) → v = w` holds if and only if `PSO(A(Γ))` has
finite index in `Out(A(Γ))`. Proved under standard Lean axioms. -/
theorem theorem_2_2_finiteIndex_iff {V : Type u} [Finite V] (Γ : SimpleGraph V) :
    (∀ v w : V, Γ.neighborSet v ⊆ closedStar Γ w → v = w) ↔
      (pureSymmetricOuterSubgroup Γ).FiniteIndex :=
  (finiteIndex_pureSymmetricOuterSubgroup_iff_hasNoTransvections Γ).symm

/-- **Quotient structure for Theorem 2.2 (`main.tex:132`)**: when a finite simple graph `Γ` has no
transvections, `Out(A(Γ)) ⧸ PSO(A(Γ)) ≃* (ℤ/2ℤ)^V ⋊ Aut(Γ)`. Proved under standard Lean axioms. -/
noncomputable def theorem_2_2_quotient_equiv {V : Type u} [Finite V] (Γ : SimpleGraph V)
    (hΓ : ∀ v w : V, Γ.neighborSet v ⊆ closedStar Γ w → v = w)
    [Subgroup.Normal (pureSymmetricOuterSubgroup Γ)] :
    (MulAut.OutAut Γ.RightAngledArtinGroup ⧸ pureSymmetricOuterSubgroup Γ) ≃*
      InversionGraphAutSemidirect Γ :=
  quotientPureSymmetricOuterEquivSemidirect hΓ

/-- **Theorem 2.5 (`thm:condforpsobeingaraag`, Day--Wade Theorem 5.12), Part 1**: for any finite
simple graph `Γ`, `PSO(A(Γ))` is isomorphic to a right-angled Artin group over some finite simple
graph if and only if every support graph `S_v^Γ` is acyclic (a forest). -/
theorem theorem_2_5_pso_isRaag_iff {V : Type u} [Finite V] (Γ : SimpleGraph V) :
    (∃ (W : Type v) (_ : Finite W) (Λ : SimpleGraph W),
      Nonempty (pureSymmetricOuterSubgroup Γ ≃* Λ.RightAngledArtinGroup)) ↔
    ∀ v : V, (supportGraph Γ v).IsAcyclic :=
  pureSymmetricOuterSubgroup_isRaag_iff Γ

/-- **Theorem 2.5 (`thm:condforpsobeingaraag`, Day--Wade Theorem 5.12), Part 2**: whenever every
support graph `S_v^Γ` of a finite simple graph `Γ` is acyclic, `PSO(A(Γ))` is isomorphic to the
right-angled Artin group of the Day--Wade graph `Θ(Γ)`. -/
theorem theorem_2_5_pso_equiv_dayWade {V : Type u} [Finite V] (Γ : SimpleGraph V)
    (h : ∀ v : V, (supportGraph Γ v).IsAcyclic) :
    Nonempty (pureSymmetricOuterSubgroup Γ ≃* (dayWadeGraph Γ).RightAngledArtinGroup) :=
  pureSymmetricOuterSubgroup_equiv_dayWade Γ h

/-- **Remark after Theorem 2.5 (`main.tex:162-164`)**: for any complete graph `⊤` on `V`,
`PSO(A(⊤))` is trivial and isomorphic to `A(Θ(⊤)) = A(∅)`. Proved under standard Lean axioms. -/
theorem remark_complete_graph_pso_trivial (V : Type u) :
    pureSymmetricOuterSubgroup (⊤ : SimpleGraph V) = ⊥ ∧
    Nonempty (pureSymmetricOuterSubgroup (⊤ : SimpleGraph V) ≃*
      (dayWadeGraph (⊤ : SimpleGraph V)).RightAngledArtinGroup) :=
  ⟨pureSymmetricOuterSubgroup_top_eq_bot V, ⟨pureSymmetricOuterSubgroupTopEquivDayWade V⟩⟩

end Preliminaries

/-! ### 2. Internal Graph-Reindexing Helpers -/

section ReindexingHelpers

private noncomputable def reindexGraph {V W : Type*} (e : V ≃ W) (Γ : SimpleGraph V) :
    SimpleGraph W :=
  SimpleGraph.comap e.symm Γ

private noncomputable def reindexGraphIso {V W : Type*} (e : V ≃ W) (Γ : SimpleGraph V) :
    Γ ≃g reindexGraph e Γ where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [reindexGraph]

private noncomputable def autIsoCongr {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (e : Γ ≃g Δ) : (Γ ≃g Γ) ≃ (Δ ≃g Δ) where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := by
    ext x
    simp
  right_inv ψ := by
    ext y
    simp

private lemma subsingleton_aut_of_iso {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (e : Γ ≃g Δ) (h : Subsingleton (Γ ≃g Γ)) : Subsingleton (Δ ≃g Δ) :=
  (autIsoCongr e).symm.injective.subsingleton

private lemma finiteIndex_pureSymmetricOuter_of_iso {V W : Type*} [Finite V] [Finite W]
    {Γ : SimpleGraph V} {Δ : SimpleGraph W} (e : Γ ≃g Δ)
    (hfi : (pureSymmetricOuterSubgroup Γ).FiniteIndex) :
    (pureSymmetricOuterSubgroup Δ).FiniteIndex := by
  rw [finiteIndex_pureSymmetricOuterSubgroup_iff_hasNoTransvections] at hfi ⊢
  exact hfi.congr e

private lemma hasNoTransvections_of_iso {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (e : Γ ≃g Δ) (h : HasNoTransvections Γ) : HasNoTransvections Δ :=
  h.congr e

private def mulEquivPiZModCongr {V W : Type*} (e : V ≃ W) :
    Multiplicative (V → ZMod 2) ≃* Multiplicative (W → ZMod 2) where
  toFun ε := Multiplicative.ofAdd fun w ↦ ε.toAdd (e.symm w)
  invFun η := Multiplicative.ofAdd fun v ↦ η.toAdd (e v)
  left_inv ε := by
    apply Multiplicative.toAdd.injective
    ext v
    simp
  right_inv η := by
    apply Multiplicative.toAdd.injective
    ext w
    simp
  map_mul' ε₁ ε₂ := by
    apply Multiplicative.toAdd.injective
    ext w
    simp

private noncomputable def gammaVertexEquivFin (n : ℕ) : GammaVertex n ≃ Fin (2 * n + 6) :=
  (Fintype.equivFin (GammaVertex n)).trans (finCongr (card_gammaVertex n))

private noncomputable def gammaPrimeVertexEquivFin (n : ℕ) :
    GammaPrimeVertex n ≃ Fin (2 * n + 9) :=
  (Fintype.equivFin (GammaPrimeVertex n)).trans (finCongr (card_gammaPrimeVertex n))

end ReindexingHelpers

/-! ### 3. Appendix A Small-Graph Realizations (`app:smallgraphs`) -/

section AppendixA

/-- **Appendix A (`n = 0`, empty graph $\Lambda = \emptyset$)**: the one-vertex graph
`⊤ : SimpleGraph (Fin 1)` realizes `A(∅)` as a rigid, normal, finite-index `PSO` subgroup of index
`2`. Proved under standard Lean axioms. -/
theorem appendix_A_empty_graph :
    Nonempty ((⊥ : SimpleGraph (Fin 0)).RightAngledArtinGroup ≃*
      pureSymmetricOuterSubgroup (⊤ : SimpleGraph (Fin 1))) ∧
    (pureSymmetricOuterSubgroup (⊤ : SimpleGraph (Fin 1))).FiniteIndex ∧
    Subsingleton ((⊤ : SimpleGraph (Fin 1)) ≃g (⊤ : SimpleGraph (Fin 1))) ∧
    (pureSymmetricOuterSubgroup (⊤ : SimpleGraph (Fin 1))).index = 2 ^ 1 := by
  have h1 : Nonempty ((⊥ : SimpleGraph (Fin 0)).RightAngledArtinGroup ≃*
      pureSymmetricOuterSubgroup (⊤ : SimpleGraph (Fin 1))) :=
    ⟨(mapEquiv dayWadeGraphTopFin1Equiv.symm).trans
      (pureSymmetricOuterSubgroupTopEquivDayWade (Fin 1)).symm⟩
  have h2 : (pureSymmetricOuterSubgroup (⊤ : SimpleGraph (Fin 1))).FiniteIndex :=
    finiteIndex_pureSymmetricOuterSubgroup_of_hasNoTransvections hasNoTransvections_top_fin1
  have h4 : (pureSymmetricOuterSubgroup (⊤ : SimpleGraph (Fin 1))).index = 2 ^ 1 := by
    rw [index_pureSymmetricOuterSubgroup_of_subsingleton_aut hasNoTransvections_top_fin1
      subsingleton_aut_top_fin1, Nat.card_fin]
  exact ⟨h1, h2, subsingleton_aut_top_fin1, h4⟩

/-- **Appendix A ($\Gamma_1$, Figure A.1a)**: the 11-vertex graph `smallGamma1` realizes
`A(Λ₁) ≃* ℤ` as a rigid, finite-index `PSO` subgroup of index `2 ^ 11`. -/
theorem appendix_A_smallGamma1 :
    Nonempty ((⊥ : SimpleGraph (Fin 1)).RightAngledArtinGroup ≃*
      pureSymmetricOuterSubgroup smallGamma1) ∧
    (pureSymmetricOuterSubgroup smallGamma1).FiniteIndex ∧
    Subsingleton (smallGamma1 ≃g smallGamma1) ∧
    (pureSymmetricOuterSubgroup smallGamma1).index = 2 ^ 11 := by
  obtain ⟨e⟩ := pureSymmetricOuterSubgroup_equiv_of_dayWade_iso
    isAcyclic_supportGraph_smallGamma1 dayWadeGraphSmallGamma1Equiv
  have h2 : (pureSymmetricOuterSubgroup smallGamma1).FiniteIndex :=
    finiteIndex_pureSymmetricOuterSubgroup_of_hasNoTransvections hasNoTransvections_smallGamma1
  have h4 : (pureSymmetricOuterSubgroup smallGamma1).index = 2 ^ 11 := by
    rw [index_pureSymmetricOuterSubgroup_of_subsingleton_aut hasNoTransvections_smallGamma1
      subsingleton_aut_smallGamma1, Nat.card_fin]
  exact ⟨⟨e.symm⟩, h2, subsingleton_aut_smallGamma1, h4⟩

/-- **Appendix A ($\Gamma_2$, Figure A.1b)**: the 9-vertex graph `smallGamma2` realizes
`A(Λ₂) ≃* F₂` as a rigid, finite-index `PSO` subgroup of index `2 ^ 9`. -/
theorem appendix_A_smallGamma2 :
    Nonempty ((⊥ : SimpleGraph (Fin 2)).RightAngledArtinGroup ≃*
      pureSymmetricOuterSubgroup smallGamma2) ∧
    (pureSymmetricOuterSubgroup smallGamma2).FiniteIndex ∧
    Subsingleton (smallGamma2 ≃g smallGamma2) ∧
    (pureSymmetricOuterSubgroup smallGamma2).index = 2 ^ 9 := by
  obtain ⟨e⟩ := pureSymmetricOuterSubgroup_equiv_of_dayWade_iso
    isAcyclic_supportGraph_smallGamma2 dayWadeGraphSmallGamma2Equiv
  have h2 : (pureSymmetricOuterSubgroup smallGamma2).FiniteIndex :=
    finiteIndex_pureSymmetricOuterSubgroup_of_hasNoTransvections hasNoTransvections_smallGamma2
  have h4 : (pureSymmetricOuterSubgroup smallGamma2).index = 2 ^ 9 := by
    rw [index_pureSymmetricOuterSubgroup_of_subsingleton_aut hasNoTransvections_smallGamma2
      subsingleton_aut_smallGamma2, Nat.card_fin]
  exact ⟨⟨e.symm⟩, h2, subsingleton_aut_smallGamma2, h4⟩

/-- **Appendix A ($\Gamma_3$, Figure A.1c)**: the 11-vertex graph `smallGamma3` realizes
`A(Λ₃) ≃* ℤ²` as a rigid, finite-index `PSO` subgroup of index `2 ^ 11`. -/
theorem appendix_A_smallGamma3 :
    Nonempty ((⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup ≃*
      pureSymmetricOuterSubgroup smallGamma3) ∧
    (pureSymmetricOuterSubgroup smallGamma3).FiniteIndex ∧
    Subsingleton (smallGamma3 ≃g smallGamma3) ∧
    (pureSymmetricOuterSubgroup smallGamma3).index = 2 ^ 11 := by
  obtain ⟨e⟩ := pureSymmetricOuterSubgroup_equiv_of_dayWade_iso
    isAcyclic_supportGraph_smallGamma3 dayWadeGraphSmallGamma3Equiv
  have h2 : (pureSymmetricOuterSubgroup smallGamma3).FiniteIndex :=
    finiteIndex_pureSymmetricOuterSubgroup_of_hasNoTransvections hasNoTransvections_smallGamma3
  have h4 : (pureSymmetricOuterSubgroup smallGamma3).index = 2 ^ 11 := by
    rw [index_pureSymmetricOuterSubgroup_of_subsingleton_aut hasNoTransvections_smallGamma3
      subsingleton_aut_smallGamma3, Nat.card_fin]
  exact ⟨⟨e.symm⟩, h2, subsingleton_aut_smallGamma3, h4⟩

private lemma exists_rigid_with_quotient_of_lt_three {n : ℕ} (hn : n < 3)
    (Λ : SimpleGraph (Fin n)) :
    ∃ (N : ℕ) (_ : 0 < N) (Γ : SimpleGraph (Fin N)),
      Nonempty (Λ.RightAngledArtinGroup ≃* pureSymmetricOuterSubgroup Γ) ∧
      (pureSymmetricOuterSubgroup Γ).FiniteIndex ∧
      Subsingleton (Γ ≃g Γ) ∧
      ∃ (_ : Subgroup.Normal (pureSymmetricOuterSubgroup Γ)),
        Nonempty ((MulAut.OutAut Γ.RightAngledArtinGroup ⧸ pureSymmetricOuterSubgroup Γ) ≃*
          Multiplicative (Fin N → ZMod 2)) ∧
        (pureSymmetricOuterSubgroup Γ).index = 2 ^ N := by
  match n with
  | 0 =>
    have hΛ : Λ = ⊥ := by ext x; exact Fin.elim0 x
    subst hΛ
    have hN := normal_pureSymmetricOuterSubgroup_of_hasNoTransvections hasNoTransvections_top_fin1
    exact ⟨1, by omega, ⊤, appendix_A_empty_graph.1, appendix_A_empty_graph.2.1,
      appendix_A_empty_graph.2.2.1, hN,
      ⟨quotientPureSymmetricOuterEquivZModOfSubsingletonAut hasNoTransvections_top_fin1
        subsingleton_aut_top_fin1⟩, appendix_A_empty_graph.2.2.2⟩
  | 1 =>
    have hΛ : Λ = ⊥ := by
      ext x y
      simp [Subsingleton.elim x y]
    subst hΛ
    have hN := normal_pureSymmetricOuterSubgroup_of_hasNoTransvections
      hasNoTransvections_smallGamma1
    exact ⟨11, by omega, smallGamma1, appendix_A_smallGamma1.1, appendix_A_smallGamma1.2.1,
      appendix_A_smallGamma1.2.2.1, hN,
      ⟨quotientPureSymmetricOuterEquivZModOfSubsingletonAut hasNoTransvections_smallGamma1
        subsingleton_aut_smallGamma1⟩, appendix_A_smallGamma1.2.2.2⟩
  | 2 =>
    by_cases h01 : Λ.Adj 0 1
    · have hΛ : Λ = ⊤ := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [h01, h01.symm]
      subst hΛ
      have hN := normal_pureSymmetricOuterSubgroup_of_hasNoTransvections
        hasNoTransvections_smallGamma3
      exact ⟨11, by omega, smallGamma3, appendix_A_smallGamma3.1, appendix_A_smallGamma3.2.1,
        appendix_A_smallGamma3.2.2.1, hN,
        ⟨quotientPureSymmetricOuterEquivZModOfSubsingletonAut hasNoTransvections_smallGamma3
          subsingleton_aut_smallGamma3⟩, appendix_A_smallGamma3.2.2.2⟩
    · have h10 : ¬ Λ.Adj 1 0 := fun h ↦ h01 h.symm
      have hΛ : Λ = ⊥ := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [h01, h10]
      subst hΛ
      have hN := normal_pureSymmetricOuterSubgroup_of_hasNoTransvections
        hasNoTransvections_smallGamma2
      exact ⟨9, by omega, smallGamma2, appendix_A_smallGamma2.1, appendix_A_smallGamma2.2.1,
        appendix_A_smallGamma2.2.2.1, hN,
        ⟨quotientPureSymmetricOuterEquivZModOfSubsingletonAut hasNoTransvections_smallGamma2
          subsingleton_aut_smallGamma2⟩, appendix_A_smallGamma2.2.2.2⟩
  | _ + 3 => omega

end AppendixA

/-! ### 4. First Construction $\Gamma(\Lambda)$: Lemmas 3.2, 3.3, Theorem 3.1, and Theorem A -/

section FirstConstruction

/-- **Lemma 3.2 (`lem:PSOAGammaisALambda`)**: for `3 ≤ n` and any simple graph
`Λ : SimpleGraph (Fin n)`, `PSO(A(Γ(Λ))) ≃* A(Λ)`. -/
theorem lemma_3_2_pso_gammaGraph_equiv {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    Nonempty (pureSymmetricOuterSubgroup (gammaGraph Λ) ≃* Λ.RightAngledArtinGroup) :=
  pureSymmetricOuterSubgroup_equiv_of_dayWade_iso
    (isAcyclic_supportGraph_gammaGraph hn Λ) (dayWadeGraphGammaEquiv hn Λ)

/-- **Lemma 3.3 (`lem:PSOAGammahasfiniteindex`)**: for `3 ≤ n` and any simple graph
`Λ : SimpleGraph (Fin n)`, `PSO(A(Γ(Λ)))` has finite index in `Out(A(Γ(Λ)))`. Proved under
standard Lean axioms. -/
theorem lemma_3_3_pso_gammaGraph_finiteIndex {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    (pureSymmetricOuterSubgroup (gammaGraph Λ)).FiniteIndex :=
  finiteIndex_pureSymmetricOuterSubgroup_of_hasNoTransvections
    ((hasNoTransvections_iff).mpr (no_transvections_gammaGraph hn Λ))

private lemma exists_fin_graph_iso {V : Type u} [Finite V] (Λ : SimpleGraph V) :
    ∃ (n : ℕ) (Λ' : SimpleGraph (Fin n)), Nonempty (Λ ≃g Λ') := by
  have _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, reindexGraph (Fintype.equivFin V) Λ,
    ⟨reindexGraphIso (Fintype.equivFin V) Λ⟩⟩

/-- **Theorem 3.1 (`thm:anyraagisfinindsubgrofoutraag`)**: for any finite simple graph `Λ` on `V`,
there exists a non-empty finite simple graph `Γ` on `Fin m` such that `A(Λ) ≃* PSO(A(Γ))` and
`PSO(A(Γ))` has finite index in `Out(A(Γ))`. Uses `gammaGraph` for `|V| ≥ 3` and Appendix A for
`|V| < 3`. -/
theorem theorem_3_1_exists_graph_pso_equiv_finiteIndex {V : Type u} [Finite V]
    (Λ : SimpleGraph V) :
    ∃ (m : ℕ) (_ : 0 < m) (Γ : SimpleGraph (Fin m)),
      Nonempty (Λ.RightAngledArtinGroup ≃* pureSymmetricOuterSubgroup Γ) ∧
      (pureSymmetricOuterSubgroup Γ).FiniteIndex := by
  obtain ⟨n, Λ', ⟨isoΛ⟩⟩ := exists_fin_graph_iso Λ
  by_cases hn : 3 ≤ n
  · let eG : GammaVertex n ≃ Fin (2 * n + 6) := gammaVertexEquivFin n
    let Γ : SimpleGraph (Fin (2 * n + 6)) := reindexGraph eG (gammaGraph Λ')
    let isoΓ : gammaGraph Λ' ≃g Γ := reindexGraphIso eG (gammaGraph Λ')
    obtain ⟨φ⟩ := lemma_3_2_pso_gammaGraph_equiv hn Λ'
    have hfi : (pureSymmetricOuterSubgroup Γ).FiniteIndex :=
      finiteIndex_pureSymmetricOuter_of_iso isoΓ (lemma_3_3_pso_gammaGraph_finiteIndex hn Λ')
    exact ⟨2 * n + 6, by omega, Γ,
      ⟨((mapEquiv isoΛ).trans φ.symm).trans (pureSymmetricOuterCongr isoΓ)⟩, hfi⟩
  · have hlt : n < 3 := by omega
    obtain ⟨m, hm, Γ, ⟨ψ⟩, hfi, _⟩ := exists_rigid_with_quotient_of_lt_three hlt Λ'
    exact ⟨m, hm, Γ, ⟨(mapEquiv isoΛ).trans ψ⟩, hfi⟩

/-- **Theorem A (`thm:anyraagisfinindsubgrofoutraagintro`)**: for any finite simple graph `Λ`,
`A(Λ)` occurs as a finite-index subgroup of `Out(A(Γ))` for some non-empty finite simple graph
`Γ`. -/
theorem theorem_A_raag_finiteIndex_subgroup_out {V : Type u} [Finite V] (Λ : SimpleGraph V) :
    ∃ (m : ℕ) (_ : 0 < m) (Γ : SimpleGraph (Fin m))
      (H : Subgroup (MulAut.OutAut Γ.RightAngledArtinGroup)),
      Nonempty (Λ.RightAngledArtinGroup ≃* H) ∧ H.FiniteIndex := by
  obtain ⟨m, hm, Γ, hIso, hfi⟩ := theorem_3_1_exists_graph_pso_equiv_finiteIndex Λ
  exact ⟨m, hm, Γ, pureSymmetricOuterSubgroup Γ, hIso, hfi⟩

end FirstConstruction

/-! ### 5. Rigid Construction $\Gamma'(\Lambda)$: Lemmas 3.5--3.7, Theorem 3.4, Corollary 3.8 -/

section RigidConstructionResults

/-- **Lemma 3.5 (`lem:PSOAGamma'isALambda`)**: for `3 ≤ n` and any simple graph
`Λ : SimpleGraph (Fin n)`, `PSO(A(Γ'(Λ))) ≃* A(Λ)`. -/
theorem lemma_3_5_pso_gammaPrimeGraph_equiv {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    Nonempty (pureSymmetricOuterSubgroup (gammaPrimeGraph Λ) ≃* Λ.RightAngledArtinGroup) :=
  pureSymmetricOuterSubgroup_equiv_of_dayWade_iso
    (isAcyclic_supportGraph_gammaPrimeGraph hn Λ) (dayWadeGraphGammaPrimeEquiv hn Λ)

/-- **Lemma 3.6 (`lem:PSOAGamma'hasfiniteindex`)**: for `3 ≤ n` and any simple graph
`Λ : SimpleGraph (Fin n)`, `PSO(A(Γ'(Λ)))` has finite index in `Out(A(Γ'(Λ)))`. Proved under
standard Lean axioms. -/
theorem lemma_3_6_pso_gammaPrimeGraph_finiteIndex {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) :
    (pureSymmetricOuterSubgroup (gammaPrimeGraph Λ)).FiniteIndex :=
  finiteIndex_pureSymmetricOuterSubgroup_of_hasNoTransvections
    ((hasNoTransvections_iff).mpr (no_transvections_gammaPrimeGraph hn Λ))

/-- **Lemma 3.7 (`lem:Gamma'hasnographautos`)**: for `3 ≤ n` and any simple graph
`Λ : SimpleGraph (Fin n)`, `Γ'(Λ)` has no non-trivial graph automorphisms. Proved under standard
Lean axioms. -/
theorem lemma_3_7_gammaPrimeGraph_no_nontrivial_aut {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) :
    Subsingleton (gammaPrimeGraph Λ ≃g gammaPrimeGraph Λ) :=
  subsingleton_aut_gammaPrimeGraph hn Λ

/-- **Corollary 3.8 (normality)**: for `3 ≤ n` and `Λ : SimpleGraph (Fin n)`,
`PSO(A(Γ'(Λ)))` is normal in `Out(A(Γ'(Λ)))`. Proved under standard Lean axioms. -/
theorem corollary_3_8_normal_pso_gammaPrimeGraph {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) :
    Subgroup.Normal (pureSymmetricOuterSubgroup (gammaPrimeGraph Λ)) :=
  normal_pureSymmetricOuterSubgroup_of_hasNoTransvections
    ((hasNoTransvections_iff).mpr (no_transvections_gammaPrimeGraph hn Λ))

/-- **Corollary 3.8 (`cor:structureofquotient`, quotient isomorphism)**: for `3 ≤ n` and
`Λ : SimpleGraph (Fin n)`, `Out(A(Γ'(Λ))) ⧸ PSO(A(Γ'(Λ))) ≃* (ℤ/2ℤ)^(2n + 9)`. Proved under
standard Lean axioms. -/
noncomputable def corollary_3_8_quotient_equiv {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n))
    [Subgroup.Normal (pureSymmetricOuterSubgroup (gammaPrimeGraph Λ))] :
    (MulAut.OutAut (gammaPrimeGraph Λ).RightAngledArtinGroup ⧸
      pureSymmetricOuterSubgroup (gammaPrimeGraph Λ)) ≃*
      Multiplicative (Fin (2 * n + 9) → ZMod 2) :=
  (quotientPureSymmetricOuterEquivZModOfSubsingletonAut
    ((hasNoTransvections_iff).mpr (no_transvections_gammaPrimeGraph hn Λ))
    (subsingleton_aut_gammaPrimeGraph hn Λ)).trans
    (mulEquivPiZModCongr (gammaPrimeVertexEquivFin n))

/-- **Corollary 3.8 (`cor:structureofquotient`, index formula)**: for `3 ≤ n` and
`Λ : SimpleGraph (Fin n)`, `[Out(A(Γ'(Λ))) : PSO(A(Γ'(Λ)))] = 2 ^ (2 * n + 9)`. Proved under
standard Lean axioms. -/
theorem corollary_3_8_index {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    (pureSymmetricOuterSubgroup (gammaPrimeGraph Λ)).index = 2 ^ (2 * n + 9) := by
  rw [index_pureSymmetricOuterSubgroup_of_subsingleton_aut
      ((hasNoTransvections_iff).mpr (no_transvections_gammaPrimeGraph hn Λ))
      (subsingleton_aut_gammaPrimeGraph hn Λ),
    Nat.card_eq_fintype_card, card_gammaPrimeVertex]

/-- **Abstract and Corollary 3.8 for all finite graphs (`main.tex:79`, `main.tex:885`)**: for any
finite simple graph `Λ` on `V`, there exists a non-empty finite simple graph `Γ'` on `Fin N` such
that `A(Λ) ≃* PSO(A(Γ'))`, `PSO(A(Γ'))` is a normal finite-index subgroup of `Out(A(Γ'))`,
`Aut(Γ')` is trivial, `Out(A(Γ')) ⧸ PSO(A(Γ')) ≃* (ℤ/2ℤ)^N`, and
`[Out(A(Γ')) : PSO(A(Γ'))] = 2^N`. -/
theorem corollary_3_8_all_graphs {V : Type u} [Finite V] (Λ : SimpleGraph V) :
    ∃ (N : ℕ) (_ : 0 < N) (Γ' : SimpleGraph (Fin N)),
      Nonempty (Λ.RightAngledArtinGroup ≃* pureSymmetricOuterSubgroup Γ') ∧
      (pureSymmetricOuterSubgroup Γ').FiniteIndex ∧
      Subsingleton (Γ' ≃g Γ') ∧
      ∃ (_ : Subgroup.Normal (pureSymmetricOuterSubgroup Γ')),
        Nonempty ((MulAut.OutAut Γ'.RightAngledArtinGroup ⧸ pureSymmetricOuterSubgroup Γ') ≃*
          Multiplicative (Fin N → ZMod 2)) ∧
        (pureSymmetricOuterSubgroup Γ').index = 2 ^ N := by
  obtain ⟨n, Λ', ⟨isoΛ⟩⟩ := exists_fin_graph_iso Λ
  by_cases hn : 3 ≤ n
  · let eG : GammaPrimeVertex n ≃ Fin (2 * n + 9) := gammaPrimeVertexEquivFin n
    let Γ' : SimpleGraph (Fin (2 * n + 9)) := reindexGraph eG (gammaPrimeGraph Λ')
    let isoΓ' : gammaPrimeGraph Λ' ≃g Γ' := reindexGraphIso eG (gammaPrimeGraph Λ')
    obtain ⟨φ⟩ := lemma_3_5_pso_gammaPrimeGraph_equiv hn Λ'
    have hnt : HasNoTransvections Γ' :=
      hasNoTransvections_of_iso isoΓ'
        ((hasNoTransvections_iff).mpr (no_transvections_gammaPrimeGraph hn Λ'))
    have hrig : Subsingleton (Γ' ≃g Γ') :=
      subsingleton_aut_of_iso isoΓ' (lemma_3_7_gammaPrimeGraph_no_nontrivial_aut hn Λ')
    have hfi : (pureSymmetricOuterSubgroup Γ').FiniteIndex :=
      finiteIndex_pureSymmetricOuterSubgroup_of_hasNoTransvections hnt
    have hnorm : Subgroup.Normal (pureSymmetricOuterSubgroup Γ') :=
      normal_pureSymmetricOuterSubgroup_of_hasNoTransvections hnt
    have hidx : (pureSymmetricOuterSubgroup Γ').index = 2 ^ (2 * n + 9) := by
      rw [index_pureSymmetricOuterSubgroup_of_subsingleton_aut hnt hrig, Nat.card_fin]
    exact ⟨2 * n + 9, by omega, Γ',
      ⟨((mapEquiv isoΛ).trans φ.symm).trans (pureSymmetricOuterCongr isoΓ')⟩,
      hfi, hrig, hnorm,
      ⟨quotientPureSymmetricOuterEquivZModOfSubsingletonAut hnt hrig⟩, hidx⟩
  · have hlt : n < 3 := by omega
    obtain ⟨N, hNpos, Γ', ⟨ψ⟩, hfi, hrig, hnorm, hq, hidx⟩ :=
      exists_rigid_with_quotient_of_lt_three hlt Λ'
    exact ⟨N, hNpos, Γ', ⟨(mapEquiv isoΛ).trans ψ⟩, hfi, hrig, hnorm, hq, hidx⟩

/-- **Theorem 3.4 (`thm:anyraagisfinindsubgrofoutraagnographauto`)**: for any finite simple graph
`Λ` on `V`, there exists a non-empty finite simple graph `Γ'` on `Fin m` such that
`A(Λ) ≃* PSO(A(Γ'))`, `PSO(A(Γ'))` has finite index in `Out(A(Γ'))`, and `Γ'` has no non-trivial
graph automorphisms. -/
theorem theorem_3_4_exists_rigid_graph {V : Type u} [Finite V] (Λ : SimpleGraph V) :
    ∃ (m : ℕ) (_ : 0 < m) (Γ' : SimpleGraph (Fin m)),
      Nonempty (Λ.RightAngledArtinGroup ≃* pureSymmetricOuterSubgroup Γ') ∧
      (pureSymmetricOuterSubgroup Γ').FiniteIndex ∧
      Subsingleton (Γ' ≃g Γ') := by
  obtain ⟨m, hm, Γ', hIso, hfi, hrig, _⟩ := corollary_3_8_all_graphs Λ
  exact ⟨m, hm, Γ', hIso, hfi, hrig⟩

end RigidConstructionResults

/-! ### 6. Section 4 Quotient Bijection and Index Equality (`main.tex:904-908`) -/

section Section4IndexRemark

/-- **Section 4 coset bijection (`main.tex:905-907`)**: the canonical map
`Out(A(Γ)) ⧸ PSO(A(Γ)) ≃ Aut(A(Γ)) ⧸ PSA(A(Γ))` induced by `Aut(A(Γ)) → Out(A(Γ))` is a
bijection for every simple graph `Γ`. Proved under standard Lean axioms. -/
noncomputable def section_4_outQuotient_equiv_autQuotient {V : Type u} (Γ : SimpleGraph V) :
    (MulAut.OutAut Γ.RightAngledArtinGroup ⧸ pureSymmetricOuterSubgroup Γ) ≃
      (MulAut Γ.RightAngledArtinGroup ⧸ pureSymmetricAutSubgroup Γ) := by
  let f : (MulAut Γ.RightAngledArtinGroup ⧸ pureSymmetricAutSubgroup Γ) →
      (MulAut.OutAut Γ.RightAngledArtinGroup ⧸ pureSymmetricOuterSubgroup Γ) :=
    Quotient.lift (fun φ ↦ QuotientGroup.mk (MulAut.outAutMk Γ.RightAngledArtinGroup φ)) <| by
      intro φ₁ φ₂ hrel
      rw [QuotientGroup.eq, ← map_inv, ← map_mul, outAutMk_mem_pureSymmetricOuterSubgroup_iff]
      exact (QuotientGroup.leftRel_apply).mp hrel
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ h
      obtain ⟨φ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨φ₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      change QuotientGroup.mk (MulAut.outAutMk Γ.RightAngledArtinGroup φ₁) =
        QuotientGroup.mk (MulAut.outAutMk Γ.RightAngledArtinGroup φ₂) at h
      rw [QuotientGroup.eq, ← map_inv, ← map_mul, outAutMk_mem_pureSymmetricOuterSubgroup_iff] at h
      exact QuotientGroup.eq.mpr h
    · intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective _ y
      exact ⟨QuotientGroup.mk φ, rfl⟩
  exact (Equiv.ofBijective f hf_bij).symm

/-- **Section 4 index equality (`main.tex:904-908`)**: for every simple graph `Γ`,
`[Out(A(Γ)) : PSO(A(Γ))] = [Aut(A(Γ)) : PSA(A(Γ))]`, and `PSO(A(Γ))` has finite index in
`Out(A(Γ))` iff `PSA(A(Γ))` has finite index in `Aut(A(Γ))`. Proved under standard Lean axioms. -/
theorem section_4_index_pso_eq_index_psa {V : Type u} (Γ : SimpleGraph V) :
    (pureSymmetricOuterSubgroup Γ).index = (pureSymmetricAutSubgroup Γ).index ∧
    ((pureSymmetricOuterSubgroup Γ).FiniteIndex ↔ (pureSymmetricAutSubgroup Γ).FiniteIndex) :=
  ⟨index_pureSymmetricOuterSubgroup_eq Γ, finiteIndex_pureSymmetricOuterSubgroup_iff Γ⟩

end Section4IndexRemark

/-! ### 7. Counterexample to the Literal `min(N(v) - 1, 0)` Formula at `main.tex:155` -/

section ErratumMainTex155

/-- Vertex type of the Day--Wade graph obtained by reading `main.tex:155` literally: Type II
vertices at `v` are indexed by integers `1 ≤ k ≤ min(N(v) - 1, 0)`. -/
inductive LiteralMinDayWadeVertex {V : Type u} (Γ : SimpleGraph V) : Type u
  /-- Type I vertex associated to an edge of `supportGraph Γ v`. -/
  | typeI (v : V) (e : (supportGraph Γ v).edgeSet) : LiteralMinDayWadeVertex Γ
  /-- Type II vertex indexed literally by `1 ≤ k ≤ min(N(v) - 1, 0)`. -/
  | typeII (v : V) (k : {m : ℤ // 1 ≤ m ∧ m ≤ min ((supportGraphComponentCount Γ v : ℤ) - 1) 0}) :
      LiteralMinDayWadeVertex Γ

/-- The Day--Wade graph defined using the literal `min(N(v) - 1, 0)` Type II index range from
`main.tex:155`. -/
def literalMinDayWadeGraph {V : Type u} (Γ : SimpleGraph V) :
    SimpleGraph (LiteralMinDayWadeVertex Γ) where
  Adj x y :=
    x ≠ y ∧
      match x, y with
      | .typeI v e, .typeI w f => ¬ IsDayWadeSILObstruction Γ v e w f
      | _, _ => True
  symm := ⟨by
    rintro (⟨v, e⟩ | ⟨v, i⟩) (⟨w, f⟩ | ⟨w, j⟩) ⟨hne, h⟩
    · exact ⟨hne.symm, fun h' ↦ h h'.symm⟩
    · exact ⟨hne.symm, trivial⟩
    · exact ⟨hne.symm, trivial⟩
    · exact ⟨hne.symm, trivial⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- At `v = 8` (`v₉`) in `smallGamma1`, `N(8) = 2`, so `min(N(8) - 1, 0) = 0 ≠ 1 = max(N(8) - 1, 0)`
and the literal `min(N(v) - 1, 0)` graph `literalMinDayWadeGraph smallGamma1` has no vertices. -/
theorem erratum_smallGamma1_literalMinDayWade_isEmpty :
    min ((supportGraphComponentCount smallGamma1 8 : ℤ) - 1) 0 = 0 ∧
    max ((supportGraphComponentCount smallGamma1 8 : ℤ) - 1) 0 = 1 ∧
    IsEmpty (LiteralMinDayWadeVertex smallGamma1) := by
  have hcount : supportGraphComponentCount smallGamma1 8 = 2 :=
    supportGraphComponentCount_smallGamma1_eight
  refine ⟨by omega, by omega, ⟨?_⟩⟩
  rintro (⟨v, e⟩ | ⟨v, ⟨k, hk1, hk2⟩⟩)
  · rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ A B => exact not_supportGraph_adj_smallGamma1 v A B he
  · have : min ((supportGraphComponentCount smallGamma1 v : ℤ) - 1) 0 ≤ 0 := min_le_right _ _
    omega

private lemma smallGamma1_not_adj_8_0 : ¬ smallGamma1.Adj 8 0 := by
  rw [smallGamma1_adj]
  decide

private lemma smallGamma1_not_adj_8_9 : ¬ smallGamma1.Adj 8 9 := by
  rw [smallGamma1_adj]
  decide

private lemma smallGamma1_0_notMem_star8 : (0 : Fin 11) ∉ closedStar smallGamma1 8 := by
  rw [mem_closedStar_iff]
  rintro (h | h)
  · exact absurd h (by decide)
  · exact smallGamma1_not_adj_8_0 h

private lemma smallGamma1_9_notMem_star8 : (9 : Fin 11) ∉ closedStar smallGamma1 8 := by
  rw [mem_closedStar_iff]
  rintro (h | h)
  · exact absurd h (by decide)
  · exact smallGamma1_not_adj_8_9 h

private lemma smallGamma1_deletedStar8_le_two_inv
    {x y : ((closedStar smallGamma1 8)ᶜ : Set (Fin 11))}
    (h : (deletedStar smallGamma1 8).Adj x y) : x.1.1 ≤ 2 ↔ y.1.1 ≤ 2 := by
  have hx : x.1 ≠ 8 ∧ ¬ smallGamma1.Adj 8 x.1 := by
    have := x.2
    rw [Set.mem_compl_iff, mem_closedStar_iff, not_or] at this
    exact this
  have hy : y.1 ≠ 8 ∧ ¬ smallGamma1.Adj 8 y.1 := by
    have := y.2
    rw [Set.mem_compl_iff, mem_closedStar_iff, not_or] at this
    exact this
  have hadj : smallGamma1.Adj x.1 y.1 := h
  have h1 := (smallGamma1_adj x.1 y.1).mp hadj
  have hx1 := hx.1
  have hy1 := hy.1
  have hx2 := hx.2
  have hy2 := hy.2
  rw [smallGamma1_adj] at hx2 hy2
  dsimp only at h1 hx2 hy2
  rcases h1 with h1 | h1 <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 <;>
    rcases h1 with
      ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ |
      ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ |
      ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ |
      ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ |
      ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ <;>
    simp only [hxa, hyb] at hx1 hy1 hx2 hy2 ⊢ <;>
    first
    | exact absurd rfl hx1
    | exact absurd rfl hy1
    | exact absurd (by decide) hx2
    | exact absurd (by decide) hy2
    | decide

private lemma smallGamma1_9_notMem_comp0 :
    (9 : Fin 11) ∉ deletedStarComponentSet smallGamma1 8
      (deletedStarComponent smallGamma1 8 smallGamma1_0_notMem_star8) := by
  intro hmem
  rcases hmem with ⟨h9, hcomp⟩
  have hreach : (deletedStar smallGamma1 8).Reachable
      ⟨9, h9⟩ ⟨0, smallGamma1_0_notMem_star8⟩ :=
    SimpleGraph.ConnectedComponent.exact hcomp
  obtain ⟨p⟩ := hreach
  have hinv : ∀ {a b : ((closedStar smallGamma1 8)ᶜ : Set (Fin 11))},
      (deletedStar smallGamma1 8).Walk a b → (a.1.1 ≤ 2 ↔ b.1.1 ≤ 2) := by
    intro a b w
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (smallGamma1_deletedStar8_le_two_inv hadj).trans ih
  have hle : (9 : Fin 11).1 ≤ 2 := (hinv p).mpr (by decide : (0 : Fin 11).1 ≤ 2)
  exact absurd hle (by decide)

private noncomputable def smallGamma1CoordProj (w : Fin 11) :
    smallGamma1.RightAngledArtinGroup →* Multiplicative ℤ :=
  smallGamma1.raagLift (fun v ↦ if v = w then Multiplicative.ofAdd (1 : ℤ) else 1)
    (fun _ ↦ Commute.all _ _)

private lemma smallGamma1CoordProj_raagGen (w v : Fin 11) :
    smallGamma1CoordProj w (smallGamma1.raagGen v) =
      if v = w then Multiplicative.ofAdd (1 : ℤ) else 1 :=
  smallGamma1.raagLift_raagGen _ (fun _ ↦ Commute.all _ _) v

private lemma smallGamma1CoordProj_eq_one_of_commute {w u : Fin 11}
    {g : smallGamma1.RightAngledArtinGroup} (hcomm : Commute g (smallGamma1.raagGen u))
    (hw : w ∉ insert u (smallGamma1.neighborSet u)) :
    smallGamma1CoordProj w g = 1 := by
  have hsub : (support g : Set (Fin 11)) ⊆ insert u (smallGamma1.neighborSet u) :=
    commute_raagGen_right_iff.mp hcomm
  have hmem : g ∈ parabolicSubgroup smallGamma1 (insert u (smallGamma1.neighborSet u)) :=
    mem_parabolicSubgroup_iff_support_subset.mpr hsub
  obtain ⟨y, rfl⟩ := mem_parabolicSubgroup_def.mp hmem
  have hcomp : (smallGamma1CoordProj w).comp
      (induceHom smallGamma1 (insert u (smallGamma1.neighborSet u))) = 1 := by
    refine (smallGamma1.induce (insert u (smallGamma1.neighborSet u))).raag_hom_ext fun z ↦ ?_
    have hne : z.1 ≠ w := fun h ↦ hw (h ▸ z.2)
    rw [MonoidHom.comp_apply, induceHom_raagGen, smallGamma1CoordProj_raagGen, MonoidHom.one_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  exact congrArg (fun φ : _ →* Multiplicative ℤ ↦ φ y) hcomp

/-- Under standard Lean axioms (without invoking the Day--Wade theorem),
`pureSymmetricOuterSubgroup smallGamma1` is nontrivial: the partial conjugation of the component
`{0, 1, 2}` by generator `8` (`v₉`) is a non-identity element of `PSO(A(Γ₁))`. -/
theorem erratum_smallGamma1_pso_nontrivial :
    Nontrivial (pureSymmetricOuterSubgroup smallGamma1) := by
  let A := deletedStarComponent smallGamma1 8 smallGamma1_0_notMem_star8
  let x : pureSymmetricOuterSubgroup smallGamma1 :=
    ⟨MulAut.outAutMk smallGamma1.RightAngledArtinGroup (partialConj smallGamma1 8 A),
      outAutMk_partialConj_mem_pureSymmetricOuterSubgroup smallGamma1 8 A⟩
  refine ⟨⟨x, 1, fun hx ↦ ?_⟩⟩
  have hout : MulAut.outAutMk smallGamma1.RightAngledArtinGroup (partialConj smallGamma1 8 A) =
      MulAut.outAutMk smallGamma1.RightAngledArtinGroup 1 := by
    simpa [x] using congrArg Subtype.val hx
  obtain ⟨h, hh⟩ := (MulAut.outAutMk_eq_iff (G := smallGamma1.RightAngledArtinGroup)).mp hout
  have hh9 : smallGamma1.raagGen 9 = h * smallGamma1.raagGen 9 * h⁻¹ := by
    have h1 := hh (smallGamma1.raagGen 9)
    rw [partialConj_raagGen_of_notMem smallGamma1 8 A smallGamma1_9_notMem_comp0] at h1
    simpa using h1
  have hcomm9 : Commute h (smallGamma1.raagGen 9) := by
    rw [commute_iff_eq]
    calc h * smallGamma1.raagGen 9
        = (h * smallGamma1.raagGen 9 * h⁻¹) * h := by group
      _ = smallGamma1.raagGen 9 * h := by rw [← hh9]
  have hw9 : (8 : Fin 11) ∉ insert 9 (smallGamma1.neighborSet 9) := by
    rintro (h | h)
    · exact absurd h (by decide)
    · exact smallGamma1_not_adj_8_9 h.symm
  have hproj_h : smallGamma1CoordProj 8 h = 1 :=
    smallGamma1CoordProj_eq_one_of_commute hcomm9 hw9
  have h0mem : (0 : Fin 11) ∈ deletedStarComponentSet smallGamma1 8 A :=
    ⟨smallGamma1_0_notMem_star8, rfl⟩
  have hh0 : smallGamma1.raagGen 0 =
      h * (smallGamma1.raagGen 8 * smallGamma1.raagGen 0 * (smallGamma1.raagGen 8)⁻¹) * h⁻¹ := by
    have h1 := hh (smallGamma1.raagGen 0)
    rw [partialConj_raagGen_of_mem smallGamma1 8 A h0mem] at h1
    simpa using h1
  let g : smallGamma1.RightAngledArtinGroup := h * smallGamma1.raagGen 8
  have hcomm0 : Commute g (smallGamma1.raagGen 0) := by
    rw [commute_iff_eq]
    calc g * smallGamma1.raagGen 0
        = (h * (smallGamma1.raagGen 8 * smallGamma1.raagGen 0 * (smallGamma1.raagGen 8)⁻¹) *
            h⁻¹) * g := by dsimp only [g]; group
      _ = smallGamma1.raagGen 0 * g := by rw [← hh0]
  have hw0 : (8 : Fin 11) ∉ insert 0 (smallGamma1.neighborSet 0) := by
    rintro (h | h)
    · exact absurd h (by decide)
    · exact smallGamma1_not_adj_8_0 h.symm
  have hproj_g : smallGamma1CoordProj 8 g = 1 :=
    smallGamma1CoordProj_eq_one_of_commute hcomm0 hw0
  have hcalc : smallGamma1CoordProj 8 g = Multiplicative.ofAdd (1 : ℤ) := by
    dsimp only [g]
    rw [map_mul, hproj_h, one_mul, smallGamma1CoordProj_raagGen]
    simp
  rw [hcalc] at hproj_g
  have hzero : (1 : ℤ) = 0 := by
    have := congrArg Multiplicative.toAdd hproj_g
    simp at this
  omega

/-- **Counterexample to the literal `main.tex:155` formula (`min(N(v) - 1, 0)`)**: `smallGamma1` is
a finite non-empty simple graph whose support graphs are all acyclic, yet
`PSO(A(smallGamma1))` is not isomorphic to `A(literalMinDayWadeGraph smallGamma1)` because the
literal `min` formula leaves the graph empty (trivial RAAG) while `PSO(A(smallGamma1))` is
nontrivial. Proved strictly under standard Lean axioms. -/
theorem erratum_main_tex_155_counterexample :
    (∀ v : Fin 11, (supportGraph smallGamma1 v).IsAcyclic) ∧
    IsEmpty (pureSymmetricOuterSubgroup smallGamma1 ≃*
      (literalMinDayWadeGraph smallGamma1).RightAngledArtinGroup) := by
  refine ⟨isAcyclic_supportGraph_smallGamma1, ⟨fun e ↦ ?_⟩⟩
  have hEmpty : IsEmpty (LiteralMinDayWadeVertex smallGamma1) :=
    erratum_smallGamma1_literalMinDayWade_isEmpty.2.2
  have htriv : ∀ y : (literalMinDayWadeGraph smallGamma1).RightAngledArtinGroup, y = 1 := by
    intro y
    have hid : MonoidHom.id (literalMinDayWadeGraph smallGamma1).RightAngledArtinGroup = 1 :=
      (literalMinDayWadeGraph smallGamma1).raag_hom_ext fun w ↦ hEmpty.elim w
    exact congrArg (fun f : _ →* _ ↦ f y) hid
  obtain ⟨a, b, hab⟩ := erratum_smallGamma1_pso_nontrivial
  exact hab (e.injective ((htriv (e a)).trans (htriv (e b)).symm))

end ErratumMainTex155

/-! ### 8. Joint Non-Vacuity Witness on the 4-Cycle `C₄` -/

section NonVacuity

/-- The 4-cycle `C₄` on `Fin 4`: a non-degenerate graph (neither complete nor edgeless, with
`n = 4 ≥ 3`). -/
def cycle4 : SimpleGraph (Fin 4) where
  Adj i j := (i.1 + 1) % 4 = j.1 ∨ (j.1 + 1) % 4 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with h | h <;> omega⟩

/-- Joint non-vacuity witness on `C₄`: `gammaPrimeGraph cycle4` has `17` vertices, realizes
`A(C₄) ≃* PSO(A(Γ'(C₄)))`, has trivial graph automorphism group, and has index `2 ^ 17` in
`Out(A(Γ'(C₄)))`. -/
theorem nonvacuity_cycle4_rigid_realization :
    Fintype.card (GammaPrimeVertex 4) = 17 ∧
    Nonempty (cycle4.RightAngledArtinGroup ≃*
      pureSymmetricOuterSubgroup (gammaPrimeGraph cycle4)) ∧
    (pureSymmetricOuterSubgroup (gammaPrimeGraph cycle4)).FiniteIndex ∧
    Subsingleton (gammaPrimeGraph cycle4 ≃g gammaPrimeGraph cycle4) ∧
    (pureSymmetricOuterSubgroup (gammaPrimeGraph cycle4)).index = 2 ^ 17 := by
  obtain ⟨e⟩ := lemma_3_5_pso_gammaPrimeGraph_equiv (by omega : 3 ≤ 4) cycle4
  exact ⟨card_gammaPrimeVertex 4,
    ⟨e.symm⟩,
    lemma_3_6_pso_gammaPrimeGraph_finiteIndex (by omega : 3 ≤ 4) cycle4,
    lemma_3_7_gammaPrimeGraph_no_nontrivial_aut (by omega : 3 ≤ 4) cycle4,
    corollary_3_8_index (by omega : 3 ≤ 4) cycle4⟩

end NonVacuity

end Papers.arxiv_2209_02033
