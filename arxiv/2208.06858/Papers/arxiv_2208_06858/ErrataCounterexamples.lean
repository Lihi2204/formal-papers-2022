module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxIndepHitting
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2208_06858.BlockersMain
public import Papers.arxiv_2208_06858.Defs
public import Papers.arxiv_2208_06858.ShiftAndRegularHitting

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Errata Counterexamples and Sharp Repairs (`arXiv:2208.06858v2`)

Concrete genuine-carrier counterexamples proving two statement/proof discrepancies in
Alon–Friedgut–Kalai–Kindler (`arXiv:2208.06858v2`), together with the corresponding sharp
statements under standard Lean axioms, instantiated on the canonical paper carriers
(`Fin d → Fin n → Bool` with `IsDictBlocker` and `ShiftVertex k` with `shiftGraph k`).

## Main declarations

- **Blocker Construction Lemma counterexamples**:
  `Papers.arxiv_2208_06858.blockerSize_two`,
  `Papers.arxiv_2208_06858.blockerMeasure_two`,
  `Papers.arxiv_2208_06858.erratum_blocker_lemma_fails_at_d2_n1`,
  `Papers.arxiv_2208_06858.erratum_blocker_lemma_d2_n1`,
  `Papers.arxiv_2208_06858.erratum_blocker_lemma_d2_n2_no_two_disjoint`,
  `Papers.arxiv_2208_06858.erratum_blocker_lemma_d3_n2`.
- **Shift-graph proof-step counterexamples and tail repair**:
  `Papers.arxiv_2208_06858.erratum_t12_head_typo_k1`,
  `Papers.arxiv_2208_06858.erratum_t12_head_typo_forall_k1`,
  `Papers.arxiv_2208_06858.disjoint_shiftBipartite_of_forall_tail_notMem`,
  `Papers.arxiv_2208_06858.exists_maxIndepSet_disjoint_of_card_le`.

## Source correspondence

- **Section 3.2 (`main.tex:666–673`)**: unguarded Blocker Construction Lemma (Lemma 3.3) omitting
  `n ≥ n₀(d)` (repaired in `Papers.arxiv_2208_06858.exists_dictBlockers`).
- **Section 4 (`main.tex:812–816`)**: proof of Theorem 4.2 requiring `S` to avoid heads
  rather than tails (repaired in `Papers.arxiv_2208_06858.maxIndepHittingNum_shiftGraph`).
-/

public section

namespace Papers.arxiv_2208_06858

open Finset SimpleGraph

section BlockerLemmaErratum

/-- Exact evaluation of the blocker cardinality parameter at `d = 2`: `blockerSize 2 = 12`. -/
theorem blockerSize_two : blockerSize 2 = 12 := by
  rw [blockerSize_succ (le_refl 1), blockerSize_one]
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [hchoose]

/-- Exact evaluation of the blocker measure lower bound at `d = 2`:
`blockerMeasure 2 = 1 / 12`. -/
theorem blockerMeasure_two : blockerMeasure 2 = 1 / 12 := by
  rw [blockerMeasure_succ (le_refl 1), blockerMeasure_one, blockerSize_one]
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [hchoose]
  norm_num

/-- At `d = 2` and `n = 1`, the ambient space `Fin 2 → Fin 1 → Bool` has cardinality `4 < 12`,
so no nonempty family of `blockerSize 2`-element subsets exists. -/
theorem erratum_blocker_lemma_fails_at_d2_n1 :
    Fintype.card (Fin 2 → Fin 1 → Bool) = 4 ∧
      blockerSize 2 = 12 ∧
      blockerMeasure 2 = 1 / 12 ∧
      ¬ ∃ (r : ℕ) (A : Fin r → Finset (Fin 2 → Fin 1 → Bool)),
        1 ≤ r ∧ ∀ i, (A i).card = blockerSize 2 := by
  have hcard_univ : Fintype.card (Fin 2 → Fin 1 → Bool) = 4 := by
    simp [Fintype.card_bool, Fintype.card_fin]
  refine ⟨hcard_univ, blockerSize_two, blockerMeasure_two, ?_⟩
  rintro ⟨r, A, hr, hcard⟩
  let i₀ : Fin r := ⟨0, hr⟩
  have hle : (A i₀).card ≤ Fintype.card (Fin 2 → Fin 1 → Bool) := Finset.card_le_univ _
  rw [hcard i₀, blockerSize_two, hcard_univ] at hle
  omega

/-- Refutation of the unguarded blocker-construction statement at `d = 2` and `n = 1`:
no pairwise disjoint family of `blockerSize 2`-element `dictFamily 1`-blockers on
`Fin 2 → Fin 1 → Bool` can achieve union probability at least `blockerMeasure 2`. -/
theorem erratum_blocker_lemma_d2_n1 :
    ¬ ∃ (r : ℕ) (A : Fin r → Finset (Fin 2 → Fin 1 → Bool)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, IsDictBlocker 2 1 (A i)) ∧
      (∀ i, (A i).card = blockerSize 2) ∧
      blockerMeasure 2 ≤ unifProb (Finset.univ.biUnion A) := by
  rintro ⟨r, A, _, _, hcard, hmeas⟩
  rcases r with _ | r'
  · have hunion : (Finset.univ.biUnion A : Finset (Fin 2 → Fin 1 → Bool)) = ∅ := by
      ext x
      simp
    rw [hunion, unifProb_empty, blockerMeasure_two] at hmeas
    norm_num at hmeas
  · exact erratum_blocker_lemma_fails_at_d2_n1.2.2.2 ⟨r' + 1, A, Nat.succ_pos r', hcard⟩

/-- At `d = 2` and `n = 2`, the ambient space `Fin 2 → Fin 2 → Bool` has cardinality `16`,
so any pairwise disjoint family of `blockerSize 2`-element subsets has at most one member. -/
theorem erratum_blocker_lemma_d2_n2_no_two_disjoint (r : ℕ)
    (A : Fin r → Finset (Fin 2 → Fin 2 → Bool))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcard : ∀ i, (A i).card = blockerSize 2) :
    r ≤ 1 := by
  have hcard_univ : Fintype.card (Fin 2 → Fin 2 → Bool) = 16 := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hunion : (Finset.univ.biUnion A).card = r * 12 := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj i j hij)]
    simp [hcard, blockerSize_two]
  have hle : (Finset.univ.biUnion A).card ≤ Fintype.card (Fin 2 → Fin 2 → Bool) :=
    Finset.card_le_univ _
  rw [hunion, hcard_univ] at hle
  omega

/-- Refutation of the unguarded blocker-construction statement at `d = 3` and `n = 2`:
`Fintype.card (Fin 3 → Fin 2 → Bool) = 64 < blockerSize 3`, so even `n = 2` fails at
dimension `3`. -/
theorem erratum_blocker_lemma_d3_n2 :
    Fintype.card (Fin 3 → Fin 2 → Bool) < blockerSize 3 ∧
      ¬ ∃ (r : ℕ) (A : Fin r → Finset (Fin 3 → Fin 2 → Bool)),
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i, IsDictBlocker 3 2 (A i)) ∧
        (∀ i, (A i).card = blockerSize 3) ∧
        blockerMeasure 3 ≤ unifProb (Finset.univ.biUnion A) := by
  have hcard_univ : Fintype.card (Fin 3 → Fin 2 → Bool) = 64 := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hmid : 24 ≤ Nat.choose 24 12 := by
    simpa [Nat.choose_one_right] using Nat.choose_le_middle 1 24
  have hsz3 : 288 ≤ blockerSize 3 := by
    rw [blockerSize_succ (by omega : 1 ≤ 2), blockerSize_two]
    exact Nat.mul_le_mul_left 12 hmid
  have hlt : Fintype.card (Fin 3 → Fin 2 → Bool) < blockerSize 3 := by omega
  refine ⟨hlt, ?_⟩
  rintro ⟨r, A, _, _, hcard, hmeas⟩
  rcases r with _ | r'
  · have hunion : (Finset.univ.biUnion A : Finset (Fin 3 → Fin 2 → Bool)) = ∅ := by
      ext x
      simp
    rw [hunion, unifProb_empty] at hmeas
    have hpos : 0 < blockerMeasure 3 := blockerMeasure_pos 3
    linarith
  · have hle : (A 0).card ≤ Fintype.card (Fin 3 → Fin 2 → Bool) := Finset.card_le_univ _
    rw [hcard 0] at hle
    omega

end BlockerLemmaErratum

section ShiftGraphHeadTypoErratum

/-- Concrete counterexample at `k = 1` to the head-avoiding claim for the shift graph: for
`H = {⟨(0, 1), _⟩}` (`H.card ≤ 1`) and `S = {0}` (`S.card = 1`), no vertex in `H` has its
head in `S`, yet `H` intersects the maximum independent set induced by `S`. -/
theorem erratum_t12_head_typo_k1 :
    let H : Finset (ShiftVertex 1) := {⟨(0, 1), by decide⟩}
    let S : Finset (Fin 2) := {0}
    let I : Finset (ShiftVertex 1) :=
      Finset.univ.filter fun u : ShiftVertex 1 ↦ u.1.1 ∈ S ∧ u.1.2 ∈ Finset.univ \ S
    H.card ≤ 1 ∧ S.card = 1 ∧ (∀ u ∈ H, u.1.2 ∉ S) ∧
      I ∈ (shiftGraph 1).maxIndepFamily ∧ ¬ Disjoint H I := by
  dsimp only
  let v₀ : ShiftVertex 1 := ⟨(0, 1), by decide⟩
  let H : Finset (ShiftVertex 1) := {v₀}
  let S : Finset (Fin 2) := {0}
  let I : Finset (ShiftVertex 1) :=
    Finset.univ.filter fun u : ShiftVertex 1 ↦ u.1.1 ∈ S ∧ u.1.2 ∈ Finset.univ \ S
  have hH_card : H.card ≤ 1 := by simp [H]
  have hS_card : S.card = 1 := by simp [S]
  have hhead : ∀ u ∈ H, u.1.2 ∉ S := by
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    decide
  have hI_eq : I = Finset.univ.filter fun u : ShiftVertex 1 ↦ u.1.1 ∈ S ∧ u.1.2 ∉ S := by
    ext u
    simp [I]
  have hI_max : I ∈ (shiftGraph 1).maxIndepFamily := by
    rw [maxIndepSets_shiftGraph]
    exact ⟨S, hS_card, hI_eq⟩
  have hv₀_I : v₀ ∈ I := by
    simp [I, S, v₀]
  have hnot_disj : ¬ Disjoint H I := by
    rw [Finset.not_disjoint_iff]
    exact ⟨v₀, Finset.mem_singleton_self v₀, hv₀_I⟩
  exact ⟨hH_card, hS_card, hhead, hI_max, hnot_disj⟩

/-- Strengthening of the `k = 1` head-avoiding counterexample: for `H = {⟨(0, 1), _⟩}`,
every `1`-subset `S ⊆ Fin 2` avoiding all heads in `H` defines a maximum independent set
that intersects `H`. -/
theorem erratum_t12_head_typo_forall_k1 :
    let H : Finset (ShiftVertex 1) := {⟨(0, 1), by decide⟩}
    ∀ S : Finset (Fin 2), S.card = 1 → (∀ u ∈ H, u.1.2 ∉ S) →
      let I : Finset (ShiftVertex 1) :=
        Finset.univ.filter fun u : ShiftVertex 1 ↦ u.1.1 ∈ S ∧ u.1.2 ∈ Finset.univ \ S
      I ∈ (shiftGraph 1).maxIndepFamily ∧ ¬ Disjoint H I := by
  intro H S hS_card hhead I
  have h1_not : (1 : Fin 2) ∉ S := hhead ⟨(0, 1), by decide⟩ (Finset.mem_singleton_self _)
  have hS_sub : S ⊆ ({0} : Finset (Fin 2)) := by
    intro x hx
    fin_cases x
    · exact Finset.mem_singleton_self 0
    · exact absurd hx h1_not
  have hS_eq : S = ({0} : Finset (Fin 2)) :=
    Finset.eq_of_subset_of_card_le hS_sub (by simp [hS_card])
  have hbase := erratum_t12_head_typo_k1
  dsimp only at hbase
  subst hS_eq
  exact ⟨hbase.2.2.2.1, hbase.2.2.2.2⟩

/-- Sharp tail-avoiding repair for the shift graph: if `S ⊆ Fin (2 * k)` has cardinality `k`
and contains no tail `u.1.1` of any vertex `u ∈ H`, then the induced bipartite set is a
maximum independent set of `shiftGraph k` disjoint from `H`. -/
theorem disjoint_shiftBipartite_of_forall_tail_notMem {k : ℕ}
    {H : Finset (ShiftVertex k)} {S : Finset (Fin (2 * k))}
    (hS_card : S.card = k) (htails : ∀ u ∈ H, u.1.1 ∉ S) :
    let I : Finset (ShiftVertex k) :=
      Finset.univ.filter fun u : ShiftVertex k ↦ u.1.1 ∈ S ∧ u.1.2 ∈ Finset.univ \ S
    I ∈ (shiftGraph k).maxIndepFamily ∧ Disjoint H I := by
  intro I
  have hI_eq : I = Finset.univ.filter fun u : ShiftVertex k ↦ u.1.1 ∈ S ∧ u.1.2 ∉ S := by
    ext u
    simp [I]
  refine ⟨(maxIndepSets_shiftGraph k I).mpr ⟨S, hS_card, hI_eq⟩, ?_⟩
  rw [Finset.disjoint_left]
  intro u huH huI
  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at huI
  exact htails u huH huI.1

/-- Existence of a tail-avoiding `k`-subset producing a maximum independent set disjoint from
any vertex subset `H` of size at most `k` in `shiftGraph k`. -/
theorem exists_maxIndepSet_disjoint_of_card_le {k : ℕ}
    {H : Finset (ShiftVertex k)} (hH : H.card ≤ k) :
    ∃ S : Finset (Fin (2 * k)), S.card = k ∧ (∀ u ∈ H, u.1.1 ∉ S) ∧
      let I : Finset (ShiftVertex k) :=
        Finset.univ.filter fun u : ShiftVertex k ↦ u.1.1 ∈ S ∧ u.1.2 ∈ Finset.univ \ S
      I ∈ (shiftGraph k).maxIndepFamily ∧ Disjoint H I := by
  let tails : Finset (Fin (2 * k)) := H.image fun u ↦ u.1.1
  have htails_card : tails.card ≤ k := (Finset.card_image_le).trans hH
  have hcomp : k ≤ (Finset.univ \ tails).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcomp
  have hnot : ∀ u ∈ H, u.1.1 ∉ S := by
    intro u huH huS
    exact (Finset.mem_sdiff.mp (hS_sub huS)).2 (Finset.mem_image_of_mem _ huH)
  exact ⟨S, hS_card, hnot, disjoint_shiftBipartite_of_forall_tail_notMem hS_card hnot⟩

end ShiftGraphHeadTypoErratum

end Papers.arxiv_2208_06858
