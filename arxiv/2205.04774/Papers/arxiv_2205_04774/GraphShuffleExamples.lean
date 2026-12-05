module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Kengo Miyamoto,
   "Automorphism Shuffles for Graphs and Hypergraphs and Its Applications", arXiv:2205.04774
   (v1), https://arxiv.org/abs/2205.04774, DOI: https://doi.org/10.1587/transfun.2022CIP0020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04774.GraphShuffleProtocol

/-!
# Graph Shuffle Protocol: Remark 3.1 Counterexample & Subsection 3.4 Execution

Concrete examples and non-vacuity witnesses for Section 3 of Shinagawa and Miyamoto (2022):

1. **Remark 3.1 PSS Count Counterexample**:
   - Six-vertex directed graph `remark3_1_quiver` with outdegree sequence `(0, 1, 2, 2, 2, 2)` and
     indegree sequence `(1, 1, 1, 2, 2, 2)`, establishing `k_in = 2`, `k_out = 3`,
     `k_in^(≥2) = 2`, `k_out^(≥2) = 1`, `n' = 4`, raw PSS count `2 + 3 + 6 = 11 ≠ 12`,
     nontrivial PSS count `2 + 1 + 4 = 7 ≠ 10`, and Step (4) trimmed PSS count
     `graphProtocolStep4TrimmedPSSCount` `2 + 3 + 4 = 9 ≠ 10`.
2. **Subsection 3.4 Illustrative Execution & Non-Vacuity**:
   - Five-vertex, six-edge graph `example3_4_quiver`, card count `16`, nontrivial PSS count `6`,
     automorphism group `Aut₀(G) = {id, (0 2), (3 4), (0 2)(3 4)}` of order `4`, explicit
     randomness `example3_4_rand` realizing `example3_4_trace`, Step (8) isomorphism
     `example3_4_psi0 = ![2, 1, 3, 0, 4]`, output sequence `![y 3, y 1, y 0, y 2, y 4]`, and
     explicit correctness and security witnesses `example3_4_isCorrect` and `example3_4_isSecure`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_04774

/-! ### 1. Remark 3.1 pile-scramble shuffle count counterexample -/

section Remark3_1Example

/-- Adjacency predicate for the 6-vertex directed graph resolving Remark 3.1. -/
def remark3_1_adj : Fin 6 → Fin 6 → Bool
  | 1, 3 => true
  | 2, 0 => true
  | 2, 1 => true
  | 3, 2 => true
  | 3, 3 => true
  | 4, 4 => true
  | 4, 5 => true
  | 5, 4 => true
  | 5, 5 => true
  | _, _ => false

/-- Six-vertex directed graph with outdegree sequence `(0, 1, 2, 2, 2, 2)` and indegree sequence
`(1, 1, 1, 2, 2, 2)`, resolving Remark 3.1. -/
@[instance_reducible] def remark3_1_quiver : Quiver (Fin 6) where
  Hom i j := PLift (remark3_1_adj i j = true)

namespace Remark3_1
/-- Scoped quiver instance on `Fin 6` for the 6-vertex directed graph resolving Remark 3.1. -/
@[instance_reducible] scoped instance instQuiverFin6 : Quiver (Fin 6) := remark3_1_quiver
/-- Scoped `Fintype` instance for hom-types of `remark3_1_quiver`. -/
scoped instance instFintypeHomFin6 (u v : Fin 6) : Fintype (u ⟶ v) :=
  inferInstanceAs (Fintype (PLift (remark3_1_adj u v = true)))
end Remark3_1

section Remark3_1Proofs
open scoped Remark3_1

theorem remark3_1_inDegree_classCount :
    genPileScrambleClassCount (inDegree (V := Fin 6)) = 2 := by decide

theorem remark3_1_outDegree_classCount :
    genPileScrambleClassCount (outDegree (V := Fin 6)) = 3 := by decide

theorem remark3_1_inDegree_nontrivialCount :
    genPileScrambleNontrivialCount (inDegree (V := Fin 6)) = 2 := by decide

theorem remark3_1_outDegree_nontrivialCount :
    genPileScrambleNontrivialCount (outDegree (V := Fin 6)) = 1 := by decide

theorem remark3_1_outDegree_ge_two_card :
    (Finset.univ.filter fun v : Fin 6 ↦ 2 ≤ outDegree v).card = 4 := by decide

theorem remark3_1_rawPSSCount_ne :
    graphProtocolRawPSSCount (Fin 6) = 11 ∧
      graphProtocolRawPSSCount (Fin 6) ≠
        2 * genPileScrambleClassCount (outDegree (V := Fin 6)) + 6 := by decide

theorem remark3_1_nontrivialPSSCount_ne :
    graphProtocolNontrivialPSSCount (Fin 6) = 7 ∧
      graphProtocolNontrivialPSSCount (Fin 6) ≠
        2 * genPileScrambleClassCount (outDegree (V := Fin 6)) +
          (Finset.univ.filter fun v : Fin 6 ↦ 2 ≤ outDegree v).card := by decide

theorem remark3_1_step4TrimmedPSSCount_ne :
    graphProtocolStep4TrimmedPSSCount (Fin 6) = 9 ∧
      graphProtocolStep4TrimmedPSSCount (Fin 6) ≠
        2 * genPileScrambleClassCount (outDegree (V := Fin 6)) +
          (Finset.univ.filter fun v : Fin 6 ↦ 2 ≤ outDegree v).card := by decide

end Remark3_1Proofs

@[instance_reducible]
private def remark3_1_quiver_ulift.{v} : Quiver.{v, 0} (Fin 6) where
  Hom i j := ULift.{v} (PLift (remark3_1_adj i j = true))

@[instance_reducible]
private def remark3_1_fintype_ulift.{v} (u w : Fin 6) :
    Fintype (@Quiver.Hom (Fin 6) remark3_1_quiver_ulift.{v} u w) :=
  inferInstanceAs (Fintype (ULift.{v} (PLift (remark3_1_adj u w = true))))

private lemma remark3_1_outDegree_ulift.{v} :
    @outDegree (Fin 6) remark3_1_quiver_ulift.{v} _ remark3_1_fintype_ulift.{v} =
      @outDegree (Fin 6) Remark3_1.instQuiverFin6 _ Remark3_1.instFintypeHomFin6 := by
  funext x
  rw [@outDegree_eq_sum (Fin 6) remark3_1_quiver_ulift.{v} _ remark3_1_fintype_ulift.{v},
    @outDegree_eq_sum (Fin 6) Remark3_1.instQuiverFin6 _ Remark3_1.instFintypeHomFin6]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact Fintype.card_ulift _

private lemma remark3_1_inDegree_ulift.{v} :
    @inDegree (Fin 6) remark3_1_quiver_ulift.{v} _ remark3_1_fintype_ulift.{v} =
      @inDegree (Fin 6) Remark3_1.instQuiverFin6 _ Remark3_1.instFintypeHomFin6 := by
  funext x
  rw [@inDegree_eq_sum (Fin 6) remark3_1_quiver_ulift.{v} _ remark3_1_fintype_ulift.{v},
    @inDegree_eq_sum (Fin 6) Remark3_1.instQuiverFin6 _ Remark3_1.instFintypeHomFin6]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact Fintype.card_ulift _

/-- Negation of Remark 3.1's raw PSS count formula `2 * k_out + n` over finite nonempty
quivers. -/
theorem not_forall_graphProtocolRawPSSCount_eq.{v} :
    ¬ ∀ (V : Type) [Nonempty V] [Quiver.{v, 0} V] [Fintype V] [DecidableEq V]
        [∀ u v : V, Fintype (u ⟶ v)],
      graphProtocolRawPSSCount V =
        2 * genPileScrambleClassCount (outDegree (V := V)) + Fintype.card V := by
  intro h
  have h6 := @h (Fin 6) inferInstance remark3_1_quiver_ulift.{v} inferInstance inferInstance
    remark3_1_fintype_ulift.{v}
  rw [@graphProtocolRawPSSCount_def (Fin 6) remark3_1_quiver_ulift.{v} _
      remark3_1_fintype_ulift.{v},
    remark3_1_inDegree_ulift.{v}, remark3_1_outDegree_ulift.{v},
    ← @graphProtocolRawPSSCount_def (Fin 6) Remark3_1.instQuiverFin6 _
      Remark3_1.instFintypeHomFin6] at h6
  exact remark3_1_rawPSSCount_ne.2 h6

/-- Negation of Remark 3.1's nontrivial PSS count formula `2 * k_out + n'` over finite nonempty
quivers. -/
theorem not_forall_graphProtocolNontrivialPSSCount_eq.{v} :
    ¬ ∀ (V : Type) [Nonempty V] [Quiver.{v, 0} V] [Fintype V] [DecidableEq V]
        [∀ u v : V, Fintype (u ⟶ v)],
      graphProtocolNontrivialPSSCount V =
        2 * genPileScrambleClassCount (outDegree (V := V)) +
          (Finset.univ.filter fun v : V ↦ 2 ≤ outDegree v).card := by
  intro h
  have h6 := @h (Fin 6) inferInstance remark3_1_quiver_ulift.{v} inferInstance inferInstance
    remark3_1_fintype_ulift.{v}
  rw [@graphProtocolNontrivialPSSCount_def (Fin 6) remark3_1_quiver_ulift.{v} _
      remark3_1_fintype_ulift.{v},
    remark3_1_inDegree_ulift.{v}, remark3_1_outDegree_ulift.{v},
    ← @graphProtocolNontrivialPSSCount_def (Fin 6) Remark3_1.instQuiverFin6 _
      Remark3_1.instFintypeHomFin6] at h6
  exact remark3_1_nontrivialPSSCount_ne.2 h6

/-- Negation of Remark 3.1's Step (4)-trimmed PSS count formula `2 * k_out + n'` over finite
nonempty quivers. -/
theorem not_forall_graphProtocolStep4TrimmedPSSCount_eq.{v} :
    ¬ ∀ (V : Type) [Nonempty V] [Quiver.{v, 0} V] [Fintype V] [DecidableEq V]
        [∀ u v : V, Fintype (u ⟶ v)],
      graphProtocolStep4TrimmedPSSCount V =
        2 * genPileScrambleClassCount (outDegree (V := V)) +
          (Finset.univ.filter fun v : V ↦ 2 ≤ outDegree v).card := by
  intro h
  have h6 := @h (Fin 6) inferInstance remark3_1_quiver_ulift.{v} inferInstance inferInstance
    remark3_1_fintype_ulift.{v}
  rw [@graphProtocolStep4TrimmedPSSCount_def (Fin 6) remark3_1_quiver_ulift.{v} _
      remark3_1_fintype_ulift.{v},
    remark3_1_inDegree_ulift.{v}, remark3_1_outDegree_ulift.{v},
    ← @graphProtocolStep4TrimmedPSSCount_def (Fin 6) Remark3_1.instQuiverFin6 _
      Remark3_1.instFintypeHomFin6] at h6
  exact remark3_1_step4TrimmedPSSCount_ne.2 h6

end Remark3_1Example

/-! ### 2. Subsection 3.4 illustrative execution and non-vacuity -/

section ExampleExecution

/-- Adjacency predicate for the 5-vertex, 6-edge directed graph `G` from Subsection 3.4
(`0 → 2`, `2 → 0`, `0 → 1`, `2 → 1`, `1 → 3`, `1 → 4` in 0-indexed `Fin 5`). -/
def example3_4_adj : Fin 5 → Fin 5 → Bool
  | 0, 1 => true
  | 0, 2 => true
  | 1, 3 => true
  | 1, 4 => true
  | 2, 0 => true
  | 2, 1 => true
  | _, _ => false

/-- Five-vertex, six-edge directed graph `G` from Subsection 3.4. -/
@[instance_reducible] def example3_4_quiver : Quiver (Fin 5) where
  Hom i j := PLift (example3_4_adj i j = true)

namespace Example3_4
/-- Scoped quiver instance on `Fin 5` for the 5-vertex directed graph in Subsection 3.4. -/
@[instance_reducible] scoped instance instQuiverFin5 : Quiver (Fin 5) := example3_4_quiver
/-- Scoped `Fintype` instance for hom-types of `example3_4_quiver`. -/
scoped instance instFintypeHomFin5 (u v : Fin 5) : Fintype (u ⟶ v) :=
  inferInstanceAs (Fintype (PLift (example3_4_adj u v = true)))
/-- Scoped `Fintype` instance for `QuiverAut₀ (Fin 5)` on `example3_4_quiver`. -/
scoped instance instFintypeQuiverAut₀Fin5 : Fintype (QuiverAut₀ (Fin 5)) :=
  Fintype.ofFinite _
end Example3_4

section Example3_4Proofs
open scoped Example3_4

theorem example3_4_cardCount : graphProtocolCardCount (Fin 5) = 16 := by decide

theorem example3_4_nontrivialPSSCount : graphProtocolNontrivialPSSCount (Fin 5) = 6 := by decide

/-- The four vertex automorphisms `{id, (0 2), (3 4), (0 2)(3 4)}` of `example3_4_quiver`
(corresponding to `{id, (1 3), (4 5), (1 3)(4 5)}` in 1-indexed notation). -/
def example3_4_autSet : Finset (Equiv.Perm (Fin 5)) :=
  {1, Equiv.swap 0 2, Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 3 4}

lemma example3_4_autSet_def :
    example3_4_autSet =
      {1, Equiv.swap 0 2, Equiv.swap 3 4, Equiv.swap 0 2 * Equiv.swap 3 4} := rfl

private lemma example3_4_aut_filter :
    (Finset.univ.filter fun π : Equiv.Perm (Fin 5) ↦
      ∀ a b : Fin 5, Fintype.card (a ⟶ b) = Fintype.card (π a ⟶ π b)) =
      example3_4_autSet := by decide

/-- Characterization of `Aut₀(G)` in Subsection 3.4 as `{id, (0 2), (3 4), (0 2)(3 4)}`. -/
theorem example3_4_mem_quiverAut₀_iff (π : Equiv.Perm (Fin 5)) :
    π ∈ QuiverAut₀ (Fin 5) ↔ π ∈ example3_4_autSet := by
  rw [mem_quiverAut₀_iff_card]
  simpa using Finset.ext_iff.mp example3_4_aut_filter π

/-- `|Aut₀(G)| = 4` for the 5-vertex graph of Subsection 3.4. -/
theorem example3_4_quiverAut₀_card : Fintype.card (QuiverAut₀ (Fin 5)) = 4 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight example3_4_mem_quiverAut₀_iff),
    Fintype.card_coe]
  decide

/-- Opened-card trace at Step (6) in Subsection 3.4 (shifted from `{1,…,5}` to `Fin 5`). -/
def example3_4_trace : ∀ i : Fin 5, Fin 5 × (Fin (outDegree i) → Fin 5)
  | 0 => (1, ![4, 2])
  | 1 => (0, ![1, 3])
  | 2 => (3, ![1, 0])
  | 3 => (4, ![])
  | 4 => (2, ![])

/-- Local outgoing-edge permutation placing `target₀` first at a degree-2 vertex `v`. -/
def example3_4_rho_of (v : Fin 5) (hv : outDegree v = 2) (target₀ : Fin 5) :
    Equiv.Perm (Fin (outDegree v)) :=
  if ((starEquivFin v).symm
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_two hv.symm⟩).1 = target₀ then 1
  else
    Equiv.permCongr (finCongr hv.symm) (Equiv.swap 0 1)

private lemma example3_4_rho_of_spec (v : Fin 5) (hv : outDegree v = 2)
    (target₀ target₁ : Fin 5) (hne : target₀ ≠ target₁)
    (hc₀ : ∑ s : Quiver.Star v, (if s.1 = target₀ then 1 else 0) = 1)
    (hc₁ : ∑ s : Quiver.Star v, (if s.1 = target₁ then 1 else 0) = 1) :
    ((starEquivFin v).symm
      (example3_4_rho_of v hv target₀
        ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_two hv.symm⟩)).1 = target₀ ∧
    ((starEquivFin v).symm
      (example3_4_rho_of v hv target₀
        ⟨1, Nat.lt_of_lt_of_eq Nat.one_lt_two hv.symm⟩)).1 = target₁ := by
  let e : Fin 2 ≃ Quiver.Star v := (finCongr hv.symm).trans (starEquivFin v).symm
  have hs₀ : (if (e 0).1 = target₀ then 1 else 0) +
      (if (e 1).1 = target₀ then 1 else 0) = 1 := by
    rw [← Fin.sum_univ_two (fun k ↦ if (e k).1 = target₀ then 1 else 0),
      Equiv.sum_comp e (fun s : Quiver.Star v ↦ if s.1 = target₀ then 1 else 0), hc₀]
  have hs₁ : (if (e 0).1 = target₁ then 1 else 0) +
      (if (e 1).1 = target₁ then 1 else 0) = 1 := by
    rw [← Fin.sum_univ_two (fun k ↦ if (e k).1 = target₁ then 1 else 0),
      Equiv.sum_comp e (fun s : Quiver.Star v ↦ if s.1 = target₁ then 1 else 0), hc₁]
  have he0 : (starEquivFin v).symm ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_two hv.symm⟩ = e 0 := rfl
  have he1 : (starEquivFin v).symm ⟨1, Nat.lt_of_lt_of_eq Nat.one_lt_two hv.symm⟩ = e 1 := rfl
  dsimp only [example3_4_rho_of]
  split_ifs with h0
  · refine ⟨h0, ?_⟩
    rw [he0] at h0; rw [Equiv.Perm.coe_one, id_eq, he1]
    by_cases h1 : (e 1).1 = target₁
    · exact h1
    · exfalso; simp [h0, h1, hne] at hs₁
  · have h0' : (e 0).1 ≠ target₀ := by rwa [he0] at h0
    have h10 : (e 1).1 = target₀ := by
      by_cases h : (e 1).1 = target₀ <;> simp_all
    have h01 : (e 0).1 = target₁ := by
      by_cases h : (e 0).1 = target₁
      · exact h
      · exfalso; split_ifs at hs₁ with heq <;> simp_all
    refine ⟨?_, ?_⟩
    · have harg : ((Equiv.permCongr (finCongr hv.symm)) (Equiv.swap 0 1))
          ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_two hv.symm⟩ =
          ⟨1, Nat.lt_of_lt_of_eq Nat.one_lt_two hv.symm⟩ := Fin.ext rfl
      rw [harg, he1]; exact h10
    · have harg : ((Equiv.permCongr (finCongr hv.symm)) (Equiv.swap 0 1))
          ⟨1, Nat.lt_of_lt_of_eq Nat.one_lt_two hv.symm⟩ =
          ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_two hv.symm⟩ := Fin.ext rfl
      rw [harg, he0]; exact h01

private lemma example3_4_edgeTarget_apply (v : Fin 5) (hv : outDegree v = 2)
    (target₀ target₁ : Fin 5) (hne : target₀ ≠ target₁)
    (hc₀ : ∑ s : Quiver.Star v, (if s.1 = target₀ then 1 else 0) = 1)
    (hc₁ : ∑ s : Quiver.Star v, (if s.1 = target₁ then 1 else 0) = 1)
    (k : Fin (outDegree v)) :
    ((starEquivFin v).symm (example3_4_rho_of v hv target₀ k)).1 =
      if k.1 = 0 then target₀ else target₁ := by
  have hspec := example3_4_rho_of_spec v hv target₀ target₁ hne hc₀ hc₁
  rcases k with ⟨_ | _ | _, hk⟩
  · exact hspec.1
  · exact hspec.2
  · omega

lemma example3_4_alpha_mem :
    Equiv.swap (2 : Fin 5) 3 ∈ inDegreeSubgroup (Fin 5) :=
  (mem_inDegreeSubgroup _).mpr (by decide)

lemma example3_4_beta_mem :
    Equiv.swap (0 : Fin 5) 1 * Equiv.swap 3 4 ∈ outDegreeSubgroup (Fin 5) :=
  (mem_outDegreeSubgroup _).mpr (by decide)

lemma example3_4_out0 : outDegree (0 : Fin 5) = 2 := by decide
lemma example3_4_out1 : outDegree (1 : Fin 5) = 2 := by decide
lemma example3_4_out2 : outDegree (2 : Fin 5) = 2 := by decide
lemma example3_4_out3 : outDegree (3 : Fin 5) = 0 := by decide
lemma example3_4_out4 : outDegree (4 : Fin 5) = 0 := by decide

/-- Explicit randomness tuple `(α, ρ, β)` realizing `example3_4_trace` on `example3_4_quiver`,
with `α = (2 3)` and `β = (0 1)(3 4)`. -/
def example3_4_rand : GraphProtocolRand (Fin 5) :=
  ⟨⟨Equiv.swap 2 3, example3_4_alpha_mem⟩,
    fun v ↦ match v with
      | 0 => example3_4_rho_of 0 example3_4_out0 1
      | 1 => example3_4_rho_of 1 example3_4_out1 4
      | 2 => example3_4_rho_of 2 example3_4_out2 1
      | 3 => 1
      | 4 => 1,
    ⟨Equiv.swap 0 1 * Equiv.swap 3 4, example3_4_beta_mem⟩⟩

private lemma example3_4_trace_eq_of {i v : Fin 5} (hv : example3_4_rand.2.2.1 i = v)
    (expected_fst : Fin 5) (hfst : example3_4_rand.1.1 v = expected_fst)
    (expected_snd : Fin (outDegree i) → Fin 5)
    (hsnd : ∀ k : Fin (outDegree i),
      edgeTargetSymbols (Fin 5) example3_4_rand.1 example3_4_rand.2.1 v
        (k.cast ((example3_4_rand.2.2.2 i).symm.trans (congrArg outDegree hv))) =
      expected_snd k) :
    graphProtocolTrace (Fin 5) example3_4_rand i = (expected_fst, expected_snd) := by
  subst hv
  refine Prod.ext hfst ?_
  funext k
  exact hsnd k

/-- Executing Steps (2)–(6) on `example3_4_rand` reproduces `example3_4_trace`. -/
theorem graphProtocolTrace_example3_4 :
    graphProtocolTrace (Fin 5) example3_4_rand = example3_4_trace := by
  have hr0 := example3_4_edgeTarget_apply 0 example3_4_out0 1 2 (by decide) (by decide) (by decide)
  have hr1 := example3_4_edgeTarget_apply 1 example3_4_out1 4 3 (by decide) (by decide) (by decide)
  have hr2 := example3_4_edgeTarget_apply 2 example3_4_out2 1 0 (by decide) (by decide) (by decide)
  funext i
  fin_cases i
  · exact example3_4_trace_eq_of (i := 0) (v := 1) (by decide) 1 (by decide) ![4, 2]
      fun ⟨k, hk⟩ ↦ by
        have hk2 : k < 2 := example3_4_out0 ▸ hk
        rw [edgeTargetSymbols_def]
        dsimp only [example3_4_rand]
        rw [hr1]
        rcases k with _ | _ | _ <;> first | decide +revert | omega
  · exact example3_4_trace_eq_of (i := 1) (v := 0) (by decide) 0 (by decide) ![1, 3]
      fun ⟨k, hk⟩ ↦ by
        have hk2 : k < 2 := example3_4_out1 ▸ hk
        rw [edgeTargetSymbols_def]
        dsimp only [example3_4_rand]
        rw [hr0]
        rcases k with _ | _ | _ <;> first | decide +revert | omega
  · exact example3_4_trace_eq_of (i := 2) (v := 2) (by decide) 3 (by decide) ![1, 0]
      fun ⟨k, hk⟩ ↦ by
        have hk2 : k < 2 := example3_4_out2 ▸ hk
        rw [edgeTargetSymbols_def]
        dsimp only [example3_4_rand]
        rw [hr2]
        rcases k with _ | _ | _ <;> first | decide +revert | omega
  · exact example3_4_trace_eq_of (i := 3) (v := 4) (by decide) 4 (by decide) ![]
      fun ⟨k, hk⟩ ↦ by
        have : k < 0 := example3_4_out3 ▸ hk; omega
  · exact example3_4_trace_eq_of (i := 4) (v := 3) (by decide) 2 (by decide) ![]
      fun ⟨k, hk⟩ ↦ by
        have : k < 0 := example3_4_out4 ▸ hk; omega

/-- Explicit Step (8) isomorphism `ψ₀ : G' → G` from Subsection 3.4:
`(ψ₀(0), ψ₀(1), ψ₀(2), ψ₀(3), ψ₀(4)) = (2, 1, 3, 0, 4)`. -/
def example3_4_psi0 : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 3 * Equiv.swap 0 2

theorem example3_4_psi0_values :
    (example3_4_psi0 0, example3_4_psi0 1, example3_4_psi0 2,
      example3_4_psi0 3, example3_4_psi0 4) = (2, 1, 3, 0, 4) := by
  decide

/-- `example3_4_psi0` is a valid vertex-level quiver isomorphism from the opened graph `G'`
to `G`. -/
theorem example3_4_psi0_mem_quiverIso₀ :
    example3_4_psi0 ∈
      @QuiverIso₀ (Fin 5) (Fin 5) (openedQuiverOfTrace (Fin 5) example3_4_trace)
        example3_4_quiver := by
  rw [@mem_quiverIso₀_iff_card (Fin 5) (Fin 5) (openedQuiverOfTrace (Fin 5) example3_4_trace)
    example3_4_quiver]
  decide

/-- Applying `example3_4_psi0` to the sorted first-card tuple `y` yields
`(y 3, y 1, y 0, y 2, y 4)`, matching `(y_4, y_2, y_1, y_3, y_5)` in 1-indexed notation. -/
theorem example3_4_outCard {Card : Type*} (y : Fin 5 → Card) :
    permAction example3_4_psi0 y = ![y 3, y 1, y 0, y 2, y 4] := by
  funext i
  fin_cases i <;> rfl

/-- Explicit non-vacuity witness instantiating protocol correctness on `example3_4_quiver`. -/
theorem example3_4_isCorrect :
    IsCorrectProtocol (graphProtocolPMF (Fin 5))
      (fun ω ↦ (graphProtocolOutPerm (Fin 5) ω).1) :=
  graphProtocol_isCorrect (Fin 5)

/-- Explicit non-vacuity witness instantiating protocol security on `example3_4_quiver`. -/
theorem example3_4_isSecure :
    IsSecureProtocol (graphProtocolPMF (Fin 5))
      (fun ω ↦ (graphProtocolOutPerm (Fin 5) ω).1)
      (graphProtocolTrace (Fin 5)) :=
  graphProtocol_isSecure (Fin 5)

end Example3_4Proofs

end ExampleExecution

end Papers.arxiv_2205_04774
