module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2205_02749.SearchSequent

/-!
# Termination, Constructive Thread-Zipping Proof Reconstruction, and Correctness

Proves quadratic termination of bottom-up proof search in the paper's subformula-cardinality size
$|\Phi| = |\mathcal{S}| + |\mathrm{sufo}(\varphi)|$ (Theorem 4) together with $O(|\Phi|^4)$ thread
formula-occurrence bounds, proves constructive thread-zipping proof reconstruction into
$\mathsf{NS}(\mathcal{V})$ (Lemma 2), and establishes full correctness of
$\mathtt{Prove}_{\mathcal{V}}$ (Theorem 3: both proof construction on acceptance and finite
counter-model construction on rejection).

## Main declarations

- `Papers.arxiv_2205_02749.standpointList`, `proofSearch`, `proofThread`, `prove`:
  canonical total proof-search execution, proof threads, and decision procedure
  $\mathtt{Prove}_{\mathcal{V}}$.
- `Papers.arxiv_2205_02749.proofSearch_steps_le_sufoCard`,
  `proofSearch_steps_le_size_quadratic`, `proofThread_sequent_bounds`,
  `proofThread_totalFormulas_le_quartic`: Theorem 4 termination and polynomial thread bounds.
- `Papers.arxiv_2205_02749.buildProof`, `derivable_of_proofSearch_all_true`: Lemma 2 constructive
  reconstruction of an $\mathsf{NS}(\mathcal{V})$ derivation by zipping proof threads.
- `Papers.arxiv_2205_02749.prove_true_derivable_and_valid`,
  `prove_false_counterModel_and_not_valid`, `prove_eq_true_iff_valid`,
  `prove_normalizeStar_eq_true_iff_valid`: Theorem 3 correctness of $\mathtt{Prove}_{\mathcal{V}}$.

## Source correspondence

- `alg1.tex` (lines 1--11) and
  `alg2.tex` (lines 1--42): `proofSearch`, `proofThread`, `prove`.
- `proof-search.tex` (Lemma 2, lines 67--126):
  `buildProof`, `derivable_of_proofSearch_all_true`.
- `proof-search.tex` (Theorem 3, lines 233--282):
  `prove_true_derivable_and_valid`, `prove_false_counterModel_and_not_valid`,
  `prove_eq_true_iff_valid`, `prove_normalizeStar_eq_true_iff_valid`.
- `proof-search.tex` (Theorem 4, lines 318--351, and
  Corollary 1 proof, lines 365--366):
  `proofSearch_steps_le_sufoCard`, `proofSearch_steps_le_size_quadratic`,
  `proofThread_sequent_bounds`, `proofThread_totalFormulas_le_quartic`.

## Formalization Notes

- Evaluates $\mathtt{Prove}_{\mathcal{V}}$ over component-indexed conjunctive choices
  `ComponentColoring` (`FiniteColoring`), so Lemma 2, Theorem 3, and Theorem 4 hold unconditionally
  with literal `Formula.sufoCard` and `StandpointImplication.size`.
-/

public section

namespace Papers.arxiv_2205_02749

universe u v w

/-! ### Canonical Standpoint Enumeration -/

/-- Canonical duplicate-free list of all elements of a finite standpoint type `S` ordered by
`Fintype.equivFin S`. -/
noncomputable def standpointList (S : Type v) [Fintype S] : List S := by
  classical exact (List.finRange (Fintype.card S)).map (Fintype.equivFin S).symm

lemma standpointList_def (S : Type v) [Fintype S] :
    standpointList S = by
      classical exact (List.finRange (Fintype.card S)).map (Fintype.equivFin S).symm := by rfl

@[simp]
theorem length_standpointList (S : Type v) [Fintype S] :
    (standpointList S).length = Fintype.card S := by
  classical simp [standpointList_def]

theorem nodup_standpointList (S : Type v) [Fintype S] : (standpointList S).Nodup := by
  classical
  rw [standpointList_def]
  exact (List.nodup_finRange _).map (Fintype.equivFin S).symm.injective

theorem mem_standpointList {S : Type v} [Fintype S] (s : S) : s ∈ standpointList S := by
  classical
  rw [standpointList_def, List.mem_map]
  exact ⟨Fintype.equivFin S s, List.mem_finRange _, by simp⟩

/-! ### Termination Potential and Fuel-Independent Execution -/

section PotentialAndReconstruction
variable {P : Type u} {S : Type v} [DecidableEq P] [DecidableEq S]

private def inUniverse (U : Finset (Formula P S)) (Φ : SearchSequent P S) : Prop :=
  (∀ ψ ∈ Φ.root, ψ ∈ U) ∧ ∀ N ∈ Φ.nestings, ∀ ψ ∈ N.formulas, ψ ∈ U

omit [DecidableEq P] [DecidableEq S] in
private lemma mem_u_of_component {U : Finset (Formula P S)} {Φ : SearchSequent P S}
    (hU : inUniverse U Φ) {i : Fin (Φ.nestings.length + 1)} {ψ : Formula P S}
    (hm : ψ ∈ Φ.component i) : ψ ∈ U := by
  refine Fin.cases ?_ ?_ i hm
  · intro hr; exact hU.1 ψ (by simpa using hr)
  · intro j hj; exact hU.2 (Φ.nestings.get j) (List.get_mem _ _) ψ (by simpa using hj)

omit [DecidableEq P] [DecidableEq S] in
private lemma inUniverse_addFormulas {U : Finset (Formula P S)} {Φ : SearchSequent P S}
    {i : Fin (Φ.nestings.length + 1)} {Δ : Multiset (Formula P S)}
    (hU : inUniverse U Φ) (hΔ : ∀ χ ∈ Δ, χ ∈ U) : inUniverse U (Φ.addFormulas i Δ) := by
  refine Fin.cases ?_ ?_ i
  · rw [SearchSequent.addFormulas_zero]
    refine ⟨fun ψ hm ↦ ?_, hU.2⟩
    rcases Multiset.mem_add.mp hm with hd | hr
    · exact hΔ ψ hd
    · exact hU.1 ψ hr
  · intro j
    rw [SearchSequent.addFormulas_succ]
    refine ⟨hU.1, fun N hN ψ hm ↦ ?_⟩
    rcases List.mem_or_eq_of_mem_set hN with hmem | rfl
    · exact hU.2 N hmem ψ hm
    · rcases Multiset.mem_add.mp hm with hd | hn
      · exact hΔ ψ hd
      · exact hU.2 (Φ.nestings.get j) (List.get_mem _ _) ψ hn

private lemma inUniverse_step {U : Finset (Formula P S)}
    (hclosed : ∀ ψ ∈ U, ψ.subformulas ⊆ U) {star : S} {c : ComponentColoring P S}
    {r : SearchRuleTag} {Φ Φ' : SearchSequent P S} (h : SearchStep star c r Φ Φ')
    (hU : inUniverse U Φ) : inUniverse U Φ' := by
  cases h with
  | orStep _ hmem _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    refine inUniverse_addFormulas hU fun χ hχ ↦ hsub ?_
    rcases Multiset.mem_cons.mp hχ with rfl | hχ'
    · simp
    · rw [Multiset.mem_singleton.mp hχ']; simp
  | andLeftStep _ hmem _ _ _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    refine inUniverse_addFormulas hU fun χ hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | andRightStep _ hmem _ _ _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    refine inUniverse_addFormulas hU fun χ hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | diaStep _ hmem _ _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    refine inUniverse_addFormulas hU fun χ hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | diaStarStep _ hmem _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    refine inUniverse_addFormulas hU fun χ hχ ↦ hsub ?_
    rw [Multiset.mem_singleton.mp hχ]; simp
  | boxStep _ hmem _ =>
    have hsub := hclosed _ (mem_u_of_component hU hmem)
    rw [SearchSequent.appendNesting_def]
    refine ⟨hU.1, fun N hN ψ hm ↦ ?_⟩
    rcases List.mem_append.mp hN with hmem' | hsing
    · exact hU.2 N hmem' ψ hm
    · rw [List.mem_singleton.mp hsing] at hm
      rw [Multiset.mem_singleton.mp hm]; exact hsub (by simp)
  | nestStep _ _ =>
    rw [SearchSequent.appendNesting_def]
    refine ⟨hU.1, fun N hN ψ hm ↦ ?_⟩
    rcases List.mem_append.mp hN with hmem' | hsing
    · exact hU.2 N hmem' ψ hm
    · rw [List.mem_singleton.mp hsing] at hm; simp at hm

private def remNestList (sList : List S) (Φ : SearchSequent P S) : ℕ :=
  (sList.toFinset.filter fun s ↦ ∀ N ∈ Φ.nestings, N.standpoint ≠ s).card

private def isBoxFormula : Formula P S → Bool
  | .box _ _ => true
  | _ => false

private def isStepFormula : Formula P S → Bool
  | .or _ _ | .and _ _ | .dia _ _ => true
  | _ => false

private def boxSet (U : Finset (Formula P S)) : Finset (Formula P S) :=
  U.filter fun ψ ↦ isBoxFormula ψ

private def stepSet (U : Finset (Formula P S)) : Finset (Formula P S) :=
  U.filter fun ψ ↦ isStepFormula ψ

private noncomputable def satBoxSet (U : Finset (Formula P S))
    (Φ : SearchSequent P S) : Finset (Formula P S) := by
  classical
  exact (boxSet U).filter fun ψ ↦
    match ψ with
    | .box s a => ∃ N ∈ Φ.nestings, N.standpoint = s ∧ a ∈ N.formulas
    | _ => False

private noncomputable def remBox (U : Finset (Formula P S)) (Φ : SearchSequent P S) : ℕ :=
  (boxSet U).card - (satBoxSet U Φ).card

private def localSat (Mf : Multiset (Formula P S)) : Formula P S → Prop
  | .or a b => a ∈ Mf ∧ b ∈ Mf
  | .and a b => a ∈ Mf ∨ b ∈ Mf
  | .dia _ a => a ∈ Mf
  | _ => False

private noncomputable def compSatCount (U : Finset (Formula P S))
    (Mf : Multiset (Formula P S)) : ℕ := by
  classical
  exact ((stepSet U).filter fun ψ ↦ localSat Mf ψ).card

private noncomputable def satPairs (U : Finset (Formula P S)) (Φ : SearchSequent P S) : ℕ :=
  ((Φ.root :: Φ.nestings.map Nesting.formulas).map (compSatCount U)).sum

private noncomputable def stepPotential (sList : List S) (U : Finset (Formula P S))
    (Kmax : ℕ) (Φ : SearchSequent P S) : ℕ :=
  remNestList sList Φ + remBox U Φ + (Kmax * (stepSet U).card - satPairs U Φ)

omit [DecidableEq P] [DecidableEq S] in
private lemma sum_map_compSatCount_le (U : Finset (Formula P S)) :
    ∀ L : List (Multiset (Formula P S)),
      (L.map (compSatCount U)).sum ≤ L.length * (stepSet U).card
  | [] => by simp
  | Mf :: rest => by
    classical
    have hhead : compSatCount U Mf ≤ (stepSet U).card := Finset.card_filter_le _ _
    have htail := sum_map_compSatCount_le U rest
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]; omega

omit [DecidableEq P] [DecidableEq S] in
private lemma satPairs_le (U : Finset (Formula P S)) (Φ : SearchSequent P S) :
    satPairs U Φ ≤ (Φ.nestings.length + 1) * (stepSet U).card := by
  simpa [satPairs] using
    sum_map_compSatCount_le U (Φ.root :: Φ.nestings.map Nesting.formulas)

omit [DecidableEq P] [DecidableEq S] in
private lemma compSatCount_lt_of_new {U : Finset (Formula P S)}
    {M₁ M₂ : Multiset (Formula P S)} (hsub : ∀ x ∈ M₁, x ∈ M₂)
    {ψ₀ : Formula P S} (hψ₀ : ψ₀ ∈ stepSet U)
    (hnot : ¬ localSat M₁ ψ₀) (hyes : localSat M₂ ψ₀) :
    compSatCount U M₁ + 1 ≤ compSatCount U M₂ := by
  classical
  refine Nat.succ_le_of_lt (Finset.card_lt_card ?_)
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun ψ h ↦ ?_, fun heq ↦ ?_⟩
  · rw [Finset.mem_filter] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases ψ with _ | _ | ⟨a, b⟩ | ⟨a, b⟩ | _ | ⟨s, a⟩ <;> try exact h.2
    · exact ⟨hsub _ h.2.1, hsub _ h.2.2⟩
    · rcases h.2 with ha | hb
      · exact Or.inl (hsub _ ha)
      · exact Or.inr (hsub _ hb)
    · exact hsub _ h.2
  · have hm : ψ₀ ∈ (stepSet U).filter (fun ψ ↦ localSat M₂ ψ) :=
      Finset.mem_filter.mpr ⟨hψ₀, hyes⟩
    rw [← heq, Finset.mem_filter] at hm; exact hnot hm.2

private lemma sum_map_lt_set {α : Type*} (f : α → ℕ) :
    ∀ (xs : List α) (k : ℕ) (hk : k < xs.length) (y : α),
      f xs[k] + 1 ≤ f y → (xs.map f).sum + 1 ≤ ((xs.set k y).map f).sum
  | [], _, hk, _, _ => by simp at hk
  | _ :: xs, 0, _, y, hy => by
    simp only [List.getElem_cons_zero, List.set_cons_zero, List.map_cons, List.sum_cons] at hy ⊢
    omega
  | _ :: xs, k + 1, hk, y, hy => by
    have ih := sum_map_lt_set f xs k (Nat.lt_of_succ_lt_succ hk) y (by simpa using hy)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega

omit [DecidableEq P] [DecidableEq S] in
private lemma satPairs_lt_addFormulas {U : Finset (Formula P S)} {Φ : SearchSequent P S}
    (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (Formula P S))
    {ψ₀ : Formula P S} (hψ₀ : ψ₀ ∈ stepSet U)
    (hnot : ¬ localSat (Φ.component i) ψ₀) (hyes : localSat (Δ + Φ.component i) ψ₀) :
    satPairs U Φ + 1 ≤ satPairs U (Φ.addFormulas i Δ) := by
  have hcomp : compSatCount U (Φ.component i) + 1 ≤ compSatCount U (Δ + Φ.component i) :=
    compSatCount_lt_of_new (fun _ hx ↦ Multiset.mem_add.mpr (Or.inr hx)) hψ₀ hnot hyes
  refine Fin.cases ?_ ?_ i hcomp
  · intro h0
    simp only [SearchSequent.component_zero] at h0
    simp only [satPairs, SearchSequent.addFormulas_zero, List.map_cons, List.sum_cons]; omega
  · intro j hj
    simp only [SearchSequent.component_succ, List.get_eq_getElem] at hj
    simp only [satPairs, SearchSequent.addFormulas_succ, List.map_cons, List.sum_cons]
    have hmap :
        (Φ.nestings.set j.1
          ⟨(Φ.nestings.get j).standpoint, Δ + (Φ.nestings.get j).formulas,
            (Φ.nestings.get j).label⟩).map Nesting.formulas =
          (Φ.nestings.map Nesting.formulas).set j.1 (Δ + Φ.nestings[j.1].formulas) := by
      rw [List.map_set]; rfl
    rw [hmap]
    have hsum := sum_map_lt_set (compSatCount U) (Φ.nestings.map Nesting.formulas)
      j.1 (by simp [j.2]) (Δ + Φ.nestings[j.1].formulas) (by simpa using hj)
    omega

omit [DecidableEq P] in
private lemma remNestList_addFormulas (sList : List S) (Φ : SearchSequent P S)
    (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (Formula P S)) :
    remNestList sList (Φ.addFormulas i Δ) = remNestList sList Φ := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [SearchSequent.addFormulas_zero]; rfl
  · dsimp only [remNestList]; congr 1; ext s
    simp only [Finset.mem_filter, SearchSequent.addFormulas_succ, and_congr_right_iff]
    intro _
    constructor
    · intro hs N hN
      rcases List.mem_iff_getElem.mp hN with ⟨k, hk, rfl⟩
      by_cases hkj : j.1 = k
      · subst hkj
        have hmem := List.getElem_mem (l := Φ.nestings.set j.1
          ⟨(Φ.nestings.get j).standpoint, Δ + (Φ.nestings.get j).formulas,
            (Φ.nestings.get j).label⟩) (n := j.1) (by simp [j.2])
        simpa [List.get_eq_getElem] using hs _ hmem
      · have hmem := List.getElem_mem (l := Φ.nestings.set j.1
          ⟨(Φ.nestings.get j).standpoint, Δ + (Φ.nestings.get j).formulas,
            (Φ.nestings.get j).label⟩) (n := k) (by simp [hk])
        simpa [List.getElem_set, hkj] using hs _ hmem
    · intro hs N hN
      rcases List.mem_or_eq_of_mem_set hN with hm | rfl
      · exact hs N hm
      · exact hs (Φ.nestings.get j) (List.get_mem _ _)

omit [DecidableEq P] [DecidableEq S] in
private lemma remBox_addFormulas_le (U : Finset (Formula P S)) (Φ : SearchSequent P S)
    (i : Fin (Φ.nestings.length + 1)) (Δ : Multiset (Formula P S)) :
    remBox U (Φ.addFormulas i Δ) ≤ remBox U Φ := by
  classical
  refine Nat.sub_le_sub_left (Finset.card_le_card fun ψ h ↦ ?_) _
  rw [satBoxSet, Finset.mem_filter] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases ψ with _ | _ | _ | _ | ⟨s, a⟩ | _ <;> try exact h.2
  rcases h.2 with ⟨N, hN, rfl, hma⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [SearchSequent.addFormulas_zero]; exact ⟨N, hN, rfl, hma⟩
  · rcases List.mem_iff_getElem.mp hN with ⟨k, hk, rfl⟩
    refine ⟨((Φ.addFormulas j.succ Δ).nestings)[k]'(by simp [hk]), List.getElem_mem _, ?_⟩
    simp only [SearchSequent.addFormulas_succ, List.getElem_set, List.get_eq_getElem]
    split_ifs with heq
    · subst heq; exact ⟨rfl, Multiset.mem_add.mpr (Or.inr hma)⟩
    · exact ⟨rfl, hma⟩

omit [DecidableEq P] in
private lemma potential_addFormulas_step (sList : List S) {U : Finset (Formula P S)}
    {Kmax : ℕ} {Φ : SearchSequent P S} (i : Fin (Φ.nestings.length + 1))
    (Δ : Multiset (Formula P S)) {ψ₀ : Formula P S} (hψ₀ : ψ₀ ∈ stepSet U)
    (hnot : ¬ localSat (Φ.component i) ψ₀) (hyes : localSat (Δ + Φ.component i) ψ₀)
    (hK : Φ.nestings.length + remNestList sList Φ + remBox U Φ + 1 ≤ Kmax) :
    ((Φ.addFormulas i Δ).nestings.length + remNestList sList (Φ.addFormulas i Δ) +
        remBox U (Φ.addFormulas i Δ) + 1 ≤ Kmax) ∧
      stepPotential sList U Kmax (Φ.addFormulas i Δ) + 1 ≤ stepPotential sList U Kmax Φ := by
  classical
  have hremN := remNestList_addFormulas sList Φ i Δ
  have hremB := remBox_addFormulas_le U Φ i Δ
  have hlen : (Φ.addFormulas i Δ).nestings.length = Φ.nestings.length := by simp
  have hK' : (Φ.addFormulas i Δ).nestings.length + remNestList sList (Φ.addFormulas i Δ) +
      remBox U (Φ.addFormulas i Δ) + 1 ≤ Kmax := by omega
  have hsp := satPairs_lt_addFormulas (U := U) i Δ hψ₀ hnot hyes
  have hub : satPairs U (Φ.addFormulas i Δ) ≤ Kmax * (stepSet U).card :=
    (satPairs_le U _).trans (Nat.mul_le_mul_right _ (by omega))
  exact ⟨hK', by simp only [stepPotential]; omega⟩

omit [DecidableEq P] in
private lemma potential_step_lt {sList : List S} (hcov : ∀ s : S, s ∈ sList)
    {U : Finset (Formula P S)} {Kmax : ℕ} {star : S} {c : ComponentColoring P S}
    {r : SearchRuleTag} {Φ Φ' : SearchSequent P S}
    (hstep : SearchStep star c r Φ Φ') (hU : inUniverse U Φ)
    (hK : Φ.nestings.length + remNestList sList Φ + remBox U Φ + 1 ≤ Kmax) :
    (Φ'.nestings.length + remNestList sList Φ' + remBox U Φ' + 1 ≤ Kmax) ∧
      stepPotential sList U Kmax Φ' + 1 ≤ stepPotential sList U Kmax Φ := by
  classical
  cases hstep with
  | @orStep _ i φ ψ _ hmem hnot =>
    exact potential_addFormulas_step sList i (φ ::ₘ {ψ})
      (Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩) hnot (by simp [localSat]) hK
  | @andLeftStep _ i φ ψ _ hmem hna hnb _ =>
    exact potential_addFormulas_step sList i {φ}
      (Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩)
      (by simp [localSat, hna, hnb]) (by simp [localSat]) hK
  | @andRightStep _ i φ ψ _ hmem hna hnb _ =>
    exact potential_addFormulas_step sList i {ψ}
      (Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩)
      (by simp [localSat, hna, hnb]) (by simp [localSat]) hK
  | @diaStep _ _ j s φ _ hmem _ hnot =>
    exact potential_addFormulas_step sList j.succ {φ}
      (Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩)
      (by simpa [localSat] using hnot) (by simp [localSat]) hK
  | @diaStarStep _ _ φ _ hmem hnot =>
    exact potential_addFormulas_step sList 0 {φ}
      (Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩)
      (by simpa [localSat] using hnot) (by simp [localSat]) hK
  | @boxStep _ _ s φ _ hmem hnone =>
    have hremN : remNestList sList (Φ.appendNesting s {φ} Φ.freshLabel) ≤ remNestList sList Φ := by
      dsimp only [remNestList]
      refine Finset.card_le_card fun t ht ↦ ?_
      rw [Finset.mem_filter] at ht ⊢
      simp only [SearchSequent.appendNesting_nestings] at ht
      exact ⟨ht.1, fun N hN ↦ ht.2 N (List.mem_append_left _ hN)⟩
    have hsatB_lt : (satBoxSet U Φ).card + 1 ≤
        (satBoxSet U (Φ.appendNesting s {φ} Φ.freshLabel)).card := by
      refine Nat.succ_le_of_lt (Finset.card_lt_card ?_)
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun ψ h ↦ ?_, fun heq ↦ ?_⟩
      · rw [satBoxSet, Finset.mem_filter] at h ⊢
        refine ⟨h.1, ?_⟩
        rcases ψ with _ | _ | _ | _ | ⟨s', a⟩ | _ <;> try exact h.2
        rcases h.2 with ⟨N, hN, hs', hma⟩
        simp only [SearchSequent.appendNesting_nestings]
        exact ⟨N, List.mem_append_left _ hN, hs', hma⟩
      · have hboxU : Formula.box s φ ∈ boxSet U :=
          Finset.mem_filter.mpr ⟨mem_u_of_component hU hmem, rfl⟩
        have hin : Formula.box s φ ∈ satBoxSet U (Φ.appendNesting s {φ} Φ.freshLabel) :=
          Finset.mem_filter.mpr ⟨hboxU, ⟨⟨s, {φ}, Φ.freshLabel⟩, by simp, rfl, by simp⟩⟩
        rw [← heq, satBoxSet, Finset.mem_filter] at hin
        rcases hin.2 with ⟨N, hN, hNs, hNφ⟩
        rcases List.mem_iff_getElem.mp hN with ⟨k, hk, rfl⟩
        exact hnone ⟨k, hk⟩ hNs hNφ
    have hsatB_ub : (satBoxSet U (Φ.appendNesting s {φ} Φ.freshLabel)).card ≤ (boxSet U).card :=
      Finset.card_filter_le _ _
    have hremB : remBox U (Φ.appendNesting s {φ} Φ.freshLabel) + 1 ≤ remBox U Φ := by
      simp only [remBox]; omega
    have hlen : (Φ.appendNesting s {φ} Φ.freshLabel).nestings.length =
        Φ.nestings.length + 1 := by simp
    have hK' : (Φ.appendNesting s {φ} Φ.freshLabel).nestings.length +
        remNestList sList (Φ.appendNesting s {φ} Φ.freshLabel) +
        remBox U (Φ.appendNesting s {φ} Φ.freshLabel) + 1 ≤ Kmax := by omega
    have hsp_ge : satPairs U Φ ≤ satPairs U (Φ.appendNesting s {φ} Φ.freshLabel) := by
      simp [satPairs, List.map_append, List.sum_append]
    have hub : satPairs U (Φ.appendNesting s {φ} Φ.freshLabel) ≤ Kmax * (stepSet U).card :=
      (satPairs_le U _).trans (Nat.mul_le_mul_right _ (by omega))
    exact ⟨hK', by simp only [stepPotential]; omega⟩
  | @nestStep _ s _ hnone =>
    have hremN : remNestList sList (Φ.appendNesting s 0 Φ.freshLabel) + 1 ≤
        remNestList sList Φ := by
      dsimp only [remNestList]
      refine Nat.succ_le_of_lt (Finset.card_lt_card ?_)
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
      · rw [Finset.mem_filter] at ht ⊢
        simp only [SearchSequent.appendNesting_nestings] at ht
        exact ⟨ht.1, fun N hN ↦ ht.2 N (List.mem_append_left _ hN)⟩
      · have hs_old : s ∈ sList.toFinset.filter
            (fun t : S ↦ ∀ N ∈ Φ.nestings, N.standpoint ≠ t) := by
          rw [Finset.mem_filter]
          refine ⟨List.mem_toFinset.mpr (hcov s), fun N hN ↦ ?_⟩
          rcases List.mem_iff_getElem.mp hN with ⟨k, hk, rfl⟩
          exact hnone ⟨k, hk⟩
        rw [← heq, Finset.mem_filter] at hs_old
        exact hs_old.2 ⟨s, 0, Φ.freshLabel⟩ (by simp) rfl
    have hremB : remBox U (Φ.appendNesting s 0 Φ.freshLabel) ≤ remBox U Φ := by
      refine Nat.sub_le_sub_left (Finset.card_le_card fun ψ h ↦ ?_) _
      rw [satBoxSet, Finset.mem_filter] at h ⊢
      refine ⟨h.1, ?_⟩
      rcases ψ with _ | _ | _ | _ | ⟨s', a⟩ | _ <;> try exact h.2
      rcases h.2 with ⟨N, hN, hs', hma⟩
      simp only [SearchSequent.appendNesting_nestings]
      exact ⟨N, List.mem_append_left _ hN, hs', hma⟩
    have hlen : (Φ.appendNesting s 0 Φ.freshLabel).nestings.length =
        Φ.nestings.length + 1 := by simp
    have hK' : (Φ.appendNesting s 0 Φ.freshLabel).nestings.length +
        remNestList sList (Φ.appendNesting s 0 Φ.freshLabel) +
        remBox U (Φ.appendNesting s 0 Φ.freshLabel) + 1 ≤ Kmax := by omega
    have hsp_ge : satPairs U Φ ≤ satPairs U (Φ.appendNesting s 0 Φ.freshLabel) := by
      simp [satPairs, List.map_append, List.sum_append]
    have hub : satPairs U (Φ.appendNesting s 0 Φ.freshLabel) ≤ Kmax * (stepSet U).card :=
      (satPairs_le U _).trans (Nat.mul_le_mul_right _ (by omega))
    exact ⟨hK', by simp only [stepPotential]; omega⟩

private def atomLeaf : Formula P S → Formula P S
  | .atom p => .atom p
  | .negAtom p => .negAtom p
  | .or φ _ | .and φ _ | .box _ φ | .dia _ φ => atomLeaf φ

private lemma atomLeaf_mem_subformulas (φ : Formula P S) : atomLeaf φ ∈ φ.subformulas := by
  induction φ with
  | atom _ | negAtom _ => simp [atomLeaf]
  | or _ _ ih _ | and _ _ ih _ | box _ _ ih | dia _ _ ih => simp [atomLeaf, ih]

omit [DecidableEq P] [DecidableEq S] in
private lemma not_box_or_step_atomLeaf (φ : Formula P S) :
    isBoxFormula (atomLeaf φ) = false ∧ isStepFormula (atomLeaf φ) = false := by
  induction φ with
  | atom _ | negAtom _ => exact ⟨rfl, rfl⟩
  | or _ _ ih _ | and _ _ ih _ | box _ _ ih | dia _ _ ih => exact ih

private lemma card_boxSet_add_stepSet_lt (φ : Formula P S) :
    (boxSet φ.subformulas).card + (stepSet φ.subformulas).card + 1 ≤ φ.sufoCard := by
  have hdisj : Disjoint (boxSet φ.subformulas) (stepSet φ.subformulas) := by
    rw [Finset.disjoint_left]; intro x hx hy
    rw [boxSet, Finset.mem_filter] at hx; rw [stepSet, Finset.mem_filter] at hy
    cases x <;> simp [isBoxFormula, isStepFormula] at hx hy
  have hunion :
      insert (atomLeaf φ) (boxSet φ.subformulas ∪ stepSet φ.subformulas) ⊆ φ.subformulas := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact atomLeaf_mem_subformulas φ
    · rcases Finset.mem_union.mp hx' with hb | hs
      · exact (Finset.mem_filter.mp hb).1
      · exact (Finset.mem_filter.mp hs).1
  have hnotmem : atomLeaf φ ∉ boxSet φ.subformulas ∪ stepSet φ.subformulas := by
    rcases not_box_or_step_atomLeaf φ with ⟨hb, hs⟩
    rintro hm
    rcases Finset.mem_union.mp hm with hmb | hms
    · rw [boxSet, Finset.mem_filter, hb] at hmb; simp at hmb
    · rw [stepSet, Finset.mem_filter, hs] at hms; simp at hms
  have hcard := Finset.card_le_card hunion
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
    ← Formula.sufoCard_def] at hcard
  exact hcard

private lemma subformulas_closed (φ : Formula P S) :
    ∀ ψ ∈ φ.subformulas, ψ.subformulas ⊆ φ.subformulas := by
  intro ψ hψ χ hχ
  rw [← Formula.isSubformula_iff_mem_subformulas] at hψ hχ ⊢
  exact hχ.trans hψ

private lemma proofSearchAux_fuel_irrel {star : S} {sList : List S} (hnd : sList.Nodup)
    (hcov : ∀ s : S, s ∈ sList) {uList : List (Formula P S)} {U : Finset (Formula P S)}
    (hclosed : ∀ ψ ∈ U, ψ.subformulas ⊆ U) {Kmax : ℕ} {c : ComponentColoring P S} :
    ∀ {fuel₁ fuel₂ : ℕ} {Φ : SearchSequent P S},
      inUniverse U Φ →
      Φ.nestings.length + remNestList sList Φ + remBox U Φ + 1 ≤ Kmax →
      stepPotential sList U Kmax Φ < fuel₁ →
      stepPotential sList U Kmax Φ < fuel₂ →
      proofSearchAux star sList uList c fuel₁ Φ = proofSearchAux star sList uList c fuel₂ Φ
  | 0, _, _, _, _, h₁, _ => by omega
  | _, 0, _, _, _, _, h₂ => by omega
  | fuel₁ + 1, fuel₂ + 1, Φ, hU, hK, h₁, h₂ => by
    rw [proofSearchAux_succ, proofSearchAux_succ]
    split_ifs with hclash
    · rfl
    · have hnoclash : ¬ Φ.HasClash := fun hc ↦
        Bool.eq_false_iff.mp (Bool.not_eq_true _ ▸ hclash)
          ((SearchSequent.hasClashBool_eq_true_iff Φ).mpr hc)
      cases hnext : nextSearchStep star sList uList c Φ with
      | none => rfl
      | some p =>
        have hstep := nextSearchStep_some hnd hcov hnoclash hnext
        rcases potential_step_lt hcov hstep hU hK with ⟨hK', hpot⟩
        have ih := proofSearchAux_fuel_irrel (star := star) (uList := uList) (c := c)
          hnd hcov hclosed (inUniverse_step hclosed hstep hU) hK' (by omega) (by omega)
          (fuel₁ := fuel₁) (fuel₂ := fuel₂)
        dsimp only; rw [ih]

private lemma proofSearchAux_congr {star : S} {sList : List S} (hnd : sList.Nodup)
    (hcov : ∀ s : S, s ∈ sList) {uList : List (Formula P S)} {U : Finset (Formula P S)}
    (hclosed : ∀ ψ ∈ U, ψ.subformulas ⊆ U) {Kmax : ℕ} :
    ∀ (fuel : ℕ) (Φ : SearchSequent P S) (c₁ c₂ : ComponentColoring P S),
      inUniverse U Φ →
      Φ.nestings.length + remNestList sList Φ + remBox U Φ + 1 ≤ Kmax →
      (∀ k < Kmax, ∀ a b, Formula.and a b ∈ U →
        (∀ hk : k < Φ.nestings.length + 1, a ∉ Φ.component ⟨k, hk⟩ ∧ b ∉ Φ.component ⟨k, hk⟩) →
        c₁ k (.and a b) = c₂ k (.and a b)) →
      proofSearchAux star sList uList c₁ fuel Φ = proofSearchAux star sList uList c₂ fuel Φ
  | 0, _, _, _, _, _, _ => by simp only [proofSearchAux_zero]
  | fuel + 1, Φ, c₁, c₂, hU, hK, hagree => by
    rw [proofSearchAux_succ, proofSearchAux_succ]
    split_ifs with hclash
    · rfl
    · have hstep_eq : nextSearchStep star sList uList c₁ Φ =
          nextSearchStep star sList uList c₂ Φ := by
        refine nextSearchStep_congr_of_agree hnd hcov fun i a b hm hna hnb ↦ ?_
        refine hagree i.1 (by have := i.2; omega) a b (mem_u_of_component hU hm) fun hk ↦ ?_
        have hi : (⟨i.1, hk⟩ : Fin (Φ.nestings.length + 1)) = i := Fin.ext rfl
        rw [hi]; exact ⟨hna, hnb⟩
      rw [← hstep_eq]
      have hnoclash : ¬ Φ.HasClash := fun hc ↦
        Bool.eq_false_iff.mp (Bool.not_eq_true _ ▸ hclash)
          ((SearchSequent.hasClashBool_eq_true_iff Φ).mpr hc)
      cases hnext : nextSearchStep star sList uList c₁ Φ with
      | none => rfl
      | some p =>
        have hstep := nextSearchStep_some hnd hcov hnoclash hnext
        rcases potential_step_lt hcov hstep hU hK with ⟨hK', _⟩
        have ih := proofSearchAux_congr (star := star) (uList := uList)
          hnd hcov hclosed fuel p.2 c₁ c₂ (inUniverse_step hclosed hstep hU) hK'
          fun k hk a b hab hnot' ↦ by
            refine hagree k hk a b hab fun hk₀ ↦ ?_
            have hk₁ : k < p.2.nestings.length + 1 :=
              Nat.lt_of_lt_of_le hk₀ (Nat.add_le_add_right hstep.length_nestings_ge 1)
            rcases hnot' hk₁ with ⟨hna', hnb'⟩
            exact ⟨fun ha ↦ hna' (hstep.component_mono hk₀ hk₁ ha),
              fun hb ↦ hnb' (hstep.component_mono hk₀ hk₁ hb)⟩
        dsimp only; rw [ih]

private lemma proofSearchAux_spec {star : S} {sList : List S} (hnd : sList.Nodup)
    (hcov : ∀ s : S, s ∈ sList) {uList : List (Formula P S)} {U : Finset (Formula P S)}
    (huCov : ∀ ψ ∈ U, ψ ∈ uList) (hclosed : ∀ ψ ∈ U, ψ.subformulas ⊆ U)
    {Kmax : ℕ} (c : ComponentColoring P S) :
    ∀ (fuel : ℕ) (Φ : SearchSequent P S),
      inUniverse U Φ →
      Φ.nestings.length + remNestList sList Φ + remBox U Φ + 1 ≤ Kmax →
      stepPotential sList U Kmax Φ < fuel →
      let res := proofSearchAux star sList uList c fuel Φ
      res.2.1.antecedent = Φ.antecedent ∧
      (∀ ψ ∈ Φ.root, ψ ∈ res.2.1.root) ∧
      res.2.2.1 ≤ stepPotential sList U Kmax Φ ∧
      res.2.2.2.length = res.2.2.1 + 1 ∧
      (∀ Ψ ∈ res.2.2.2, inUniverse U Ψ ∧ Ψ.nestings.length + 1 ≤ Kmax ∧
        Ψ.formulaCount ≤ Φ.formulaCount + 2 * res.2.2.1) ∧
      (res.1 = true → res.2.1.HasClash) ∧
      (res.1 = false → res.2.1.IsSaturated star)
  | 0, _, _, _, hlt => by omega
  | fuel + 1, Φ, hU, hK, hlt => by
    dsimp only
    rw [proofSearchAux_succ]
    split_ifs with hclash
    · refine ⟨rfl, fun _ h ↦ h, Nat.zero_le _, rfl, ?_,
        fun _ ↦ (SearchSequent.hasClashBool_eq_true_iff Φ).mp hclash, fun hf ↦ by simp at hf⟩
      intro Ψ hΨ; rw [List.mem_singleton.mp hΨ]
      exact ⟨hU, by omega, by omega⟩
    · have hnoclash : ¬ Φ.HasClash := fun hc ↦
        Bool.eq_false_iff.mp (Bool.not_eq_true _ ▸ hclash)
          ((SearchSequent.hasClashBool_eq_true_iff Φ).mpr hc)
      cases hnext : nextSearchStep star sList uList c Φ with
      | none =>
        have hsel : selectRawRule star sList uList Φ = none := by
          simpa [nextSearchStep_def] using hnext
        have hsat := selectRawRule_none hnd hcov
          (fun i ψ hm ↦ huCov ψ (mem_u_of_component hU hm)) hnoclash hsel
        refine ⟨rfl, fun _ h ↦ h, Nat.zero_le _, rfl, ?_, fun ht ↦ by simp at ht, fun _ ↦ hsat⟩
        intro Ψ hΨ; rw [List.mem_singleton.mp hΨ]
        exact ⟨hU, by omega, by omega⟩
      | some p =>
        have hstep := nextSearchStep_some hnd hcov hnoclash hnext
        have hU' := inUniverse_step hclosed hstep hU
        rcases potential_step_lt hcov hstep hU hK with ⟨hK', hpot⟩
        have ih := proofSearchAux_spec (star := star) (uList := uList) hnd hcov huCov hclosed c
          fuel p.2 hU' hK' (by omega)
        have hfc := hstep.formulaCount_le
        dsimp only at ih ⊢
        refine ⟨ih.1.trans hstep.antecedent_eq,
          fun ψ hψ ↦ ih.2.1 ψ ?_,
          by omega, by simp [ih.2.2.2.1], ?_, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2⟩
        · have h0 := hstep.component_mono (k := 0) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            (ψ := ψ) (by simpa [SearchSequent.component_zero] using hψ)
          simpa [SearchSequent.component_zero] using h0
        · intro Ψ hΨ
          rcases List.mem_cons.mp hΨ with rfl | hmem
          · exact ⟨hU, by omega, by omega⟩
          · rcases ih.2.2.2.2.1 Ψ hmem with ⟨hUΨ, hKΨ, hfcΨ⟩
            exact ⟨hUΨ, hKΨ, by omega⟩

/-! ### Constructive Thread-Zipping Proof Reconstruction (Lemma 2) -/

private noncomputable def nsDerivOfClash {star : S} {Φ : SearchSequent P S}
    (hclash : Φ.HasClash) : NSDeriv star Φ.toNestedSequent := by
  have hex : ∃ (i : Fin (Φ.nestings.length + 1)) (p : P),
      Formula.atom p ∈ Φ.component i ∧ Formula.negAtom p ∈ Φ.component i :=
    (SearchSequent.hasClash_iff Φ).mp hclash
  let i := Classical.choose hex
  have hi := Classical.choose_spec hex
  let p := Classical.choose hi
  have hp : Formula.atom p ∈ Φ.component i ∧ Formula.negAtom p ∈ Φ.component i :=
    Classical.choose_spec hi
  exact Fin.cases
    (fun (h0 : Formula.atom p ∈ Φ.component 0 ∧ Formula.negAtom p ∈ Φ.component 0) ↦ by
      rw [SearchSequent.toNestedSequent_def]
      exact NSDeriv.idRoot (by simpa using h0.1) (by simpa using h0.2))
    (fun j (hj : Formula.atom p ∈ Φ.component j.succ ∧ Formula.negAtom p ∈ Φ.component j.succ) ↦ by
      rw [SearchSequent.toNestedSequent_def]
      exact NSDeriv.idNest (Multiset.mem_coe.mpr (List.get_mem _ j))
        (by simpa [SearchSequent.component_succ] using hj.1)
        (by simpa [SearchSequent.component_succ] using hj.2))
    i hp

private lemma ofList_eq_cons_eraseIdx {α : Type*} :
    ∀ (xs : List α) (k : ℕ) (hk : k < xs.length),
      Multiset.ofList xs = xs[k] ::ₘ Multiset.ofList (xs.eraseIdx k)
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => rfl
  | x :: xs, k + 1, hk => by
    have hlt : k < xs.length := by simpa using hk
    have ih := ofList_eq_cons_eraseIdx xs k hlt
    change x ::ₘ Multiset.ofList xs = xs[k] ::ₘ x ::ₘ Multiset.ofList (xs.eraseIdx k)
    rw [ih, Multiset.cons_swap]

private lemma ofList_set_eq_cons_eraseIdx {α : Type*} :
    ∀ (xs : List α) (k : ℕ) (_ : k < xs.length) (y : α),
      Multiset.ofList (xs.set k y) = y ::ₘ Multiset.ofList (xs.eraseIdx k)
  | [], _, hk, _ => by simp at hk
  | _ :: _, 0, _, _ => rfl
  | x :: xs, k + 1, hk, y => by
    have hlt : k < xs.length := by simpa using hk
    have ih := ofList_set_eq_cons_eraseIdx xs k hlt y
    change x ::ₘ Multiset.ofList (xs.set k y) = y ::ₘ x ::ₘ Multiset.ofList (xs.eraseIdx k)
    rw [ih, Multiset.cons_swap]

private noncomputable def nsDerivOfUnaryCand {star : S} {Φ : SearchSequent P S}
    (cand : RawSearchRule P S Φ) {c₀ : ComponentColoring P S}
    (hv : cand.Valid star) (hnand : ∀ i φ ψ, cand ≠ .andCand i φ ψ)
    (d : NSDeriv star (cand.apply c₀).2.toNestedSequent) :
    NSDeriv star Φ.toNestedSequent := by
  cases cand with
  | andCand i φ ψ => exact False.elim (hnand i φ ψ rfl)
  | orCand i φ ψ =>
    rw [RawSearchRule.apply_orCand] at d
    refine Fin.cases ?_ ?_ i hv.1 d
    · intro hm₀ d₀
      dsimp only at d₀
      rw [SearchSequent.addFormulas_zero, SearchSequent.toNestedSequent_def] at d₀
      have heq : (φ ::ₘ {ψ}) + Φ.root = φ ::ₘ ψ ::ₘ Φ.root := by simp
      rw [heq] at d₀
      rw [SearchSequent.toNestedSequent_def]
      exact .orRoot (by simpa using hm₀) d₀
    · intro j hmj dj
      dsimp only at dj
      rw [SearchSequent.addFormulas_succ, SearchSequent.toNestedSequent_def] at dj
      have h₁ := ofList_eq_cons_eraseIdx Φ.nestings j.1 j.2
      have h₂ := ofList_set_eq_cons_eraseIdx Φ.nestings j.1 j.2
        ⟨(Φ.nestings.get j).standpoint, (φ ::ₘ {ψ}) + (Φ.nestings.get j).formulas,
          (Φ.nestings.get j).label⟩
      have heq : (φ ::ₘ {ψ}) + (Φ.nestings.get j).formulas =
          φ ::ₘ ψ ::ₘ (Φ.nestings.get j).formulas := by simp
      rw [h₂, heq] at dj
      have hconc : Φ.toNestedSequent =
          ⟨Φ.antecedent, Φ.root,
            Φ.nestings[j.1] ::ₘ Multiset.ofList (Φ.nestings.eraseIdx j.1)⟩ := by
        rw [SearchSequent.toNestedSequent_def, h₁]
      rw [hconc]
      exact .orNest (by simpa [List.get_eq_getElem] using hmj)
        (by simpa [List.get_eq_getElem] using dj)
  | diaCand i j s φ =>
    rw [RawSearchRule.apply_diaCand] at d
    dsimp only at d
    rw [SearchSequent.addFormulas_succ, SearchSequent.toNestedSequent_def] at d
    have h₁ := ofList_eq_cons_eraseIdx Φ.nestings j.1 j.2
    have h₂ := ofList_set_eq_cons_eraseIdx Φ.nestings j.1 j.2
      ⟨(Φ.nestings.get j).standpoint, {φ} + (Φ.nestings.get j).formulas,
        (Φ.nestings.get j).label⟩
    have heq : ({φ} : Multiset (Formula P S)) + (Φ.nestings.get j).formulas =
        φ ::ₘ (Φ.nestings.get j).formulas := by simp
    rw [h₂, heq] at d
    have hconc : Φ.toNestedSequent =
        ⟨Φ.antecedent, Φ.root,
          Φ.nestings[j.1] ::ₘ Multiset.ofList (Φ.nestings.eraseIdx j.1)⟩ := by
      rw [SearchSequent.toNestedSequent_def, h₁]
    have hdia : Formula.dia s φ ∈ Φ.root ∨
        ∃ N₁ ∈ Φ.nestings[j.1] ::ₘ Multiset.ofList (Φ.nestings.eraseIdx j.1),
          Formula.dia s φ ∈ N₁.formulas := by
      rw [← h₁]
      refine Fin.cases ?_ ?_ i hv.1
      · intro hr; exact Or.inl (by simpa using hr)
      · intro k hk
        exact Or.inr ⟨Φ.nestings.get k, Multiset.mem_coe.mpr (List.get_mem _ k),
          by simpa using hk⟩
    have hsc : SharpeningClosure star Φ.antecedent Φ.nestings[j.1].standpoint s := by
      rw [sharpeningClosure_iff]
      rcases hv.2.1 with hr | hs | hsr
      · exact Or.inl (by simpa [List.get_eq_getElem] using hr)
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr hsr)
    rw [hconc]
    exact NSDeriv.diaToNesting hdia hsc (by simpa [List.get_eq_getElem] using d)
  | diaStarCand i φ =>
    rw [RawSearchRule.apply_diaStarCand] at d
    dsimp only at d
    rw [SearchSequent.addFormulas_zero, SearchSequent.toNestedSequent_def] at d
    have heq : ({φ} : Multiset (Formula P S)) + Φ.root = φ ::ₘ Φ.root := by simp
    rw [heq] at d
    have hdia : Formula.dia star φ ∈ Φ.root ∨
        ∃ N ∈ Multiset.ofList Φ.nestings, Formula.dia star φ ∈ N.formulas := by
      refine Fin.cases ?_ ?_ i hv.1
      · intro hr; exact Or.inl (by simpa using hr)
      · intro k hk
        exact Or.inr ⟨Φ.nestings.get k, Multiset.mem_coe.mpr (List.get_mem _ k),
          by simpa using hk⟩
    rw [SearchSequent.toNestedSequent_def]
    exact .diaStar hdia d
  | boxCand i s φ =>
    rw [RawSearchRule.apply_boxCand] at d
    dsimp only at d
    rw [SearchSequent.appendNesting_def, SearchSequent.toNestedSequent_def] at d
    have hlist : Multiset.ofList (Φ.nestings ++ [⟨s, {φ}, Φ.freshLabel⟩]) =
        ⟨s, {φ}, Φ.freshLabel⟩ ::ₘ Multiset.ofList Φ.nestings := by simp
    rw [hlist] at d
    have hbox : Formula.box s φ ∈ Φ.root ∨
        ∃ N ∈ Multiset.ofList Φ.nestings, Formula.box s φ ∈ N.formulas := by
      refine Fin.cases ?_ ?_ i hv.1
      · intro hr; exact Or.inl (by simpa using hr)
      · intro k hk
        exact Or.inr ⟨Φ.nestings.get k, Multiset.mem_coe.mpr (List.get_mem _ k),
          by simpa using hk⟩
    have hfresh := Φ.isFresh_freshLabel
    rw [SearchSequent.toNestedSequent_def] at hfresh ⊢
    exact .box hbox hfresh d
  | nestCand s =>
    rw [RawSearchRule.apply_nestCand] at d
    dsimp only at d
    rw [SearchSequent.appendNesting_def, SearchSequent.toNestedSequent_def] at d
    have hlist : Multiset.ofList (Φ.nestings ++ [⟨s, 0, Φ.freshLabel⟩]) =
        ⟨s, 0, Φ.freshLabel⟩ ::ₘ Multiset.ofList Φ.nestings := by simp
    rw [hlist] at d
    have hfresh := Φ.isFresh_freshLabel
    rw [SearchSequent.toNestedSequent_def] at hfresh ⊢
    exact .nest s hfresh d

private def nsDerivOfAndCand {star : S} {Φ : SearchSequent P S}
    (i : Fin (Φ.nestings.length + 1)) {φ ψ : Formula P S}
    (hmem : Formula.and φ ψ ∈ Φ.component i)
    (dL : NSDeriv star (Φ.addFormulas i {φ}).toNestedSequent)
    (dR : NSDeriv star (Φ.addFormulas i {ψ}).toNestedSequent) :
    NSDeriv star Φ.toNestedSequent := by
  refine Fin.cases ?_ ?_ i hmem dL dR
  · intro hm₀ dL₀ dR₀
    rw [SearchSequent.addFormulas_zero, SearchSequent.toNestedSequent_def] at dL₀ dR₀
    have heqL : ({φ} : Multiset (Formula P S)) + Φ.root = φ ::ₘ Φ.root := by simp
    have heqR : ({ψ} : Multiset (Formula P S)) + Φ.root = ψ ::ₘ Φ.root := by simp
    rw [heqL] at dL₀; rw [heqR] at dR₀
    rw [SearchSequent.toNestedSequent_def]
    exact .andRoot (by simpa using hm₀) dL₀ dR₀
  · intro j hmj dLj dRj
    rw [SearchSequent.addFormulas_succ, SearchSequent.toNestedSequent_def] at dLj dRj
    have h₁ := ofList_eq_cons_eraseIdx Φ.nestings j.1 j.2
    have h₂L := ofList_set_eq_cons_eraseIdx Φ.nestings j.1 j.2
      ⟨(Φ.nestings.get j).standpoint, {φ} + (Φ.nestings.get j).formulas,
        (Φ.nestings.get j).label⟩
    have h₂R := ofList_set_eq_cons_eraseIdx Φ.nestings j.1 j.2
      ⟨(Φ.nestings.get j).standpoint, {ψ} + (Φ.nestings.get j).formulas,
        (Φ.nestings.get j).label⟩
    have heqL : ({φ} : Multiset (Formula P S)) + (Φ.nestings.get j).formulas =
        φ ::ₘ (Φ.nestings.get j).formulas := by simp
    have heqR : ({ψ} : Multiset (Formula P S)) + (Φ.nestings.get j).formulas =
        ψ ::ₘ (Φ.nestings.get j).formulas := by simp
    rw [h₂L, heqL] at dLj; rw [h₂R, heqR] at dRj
    have hconc : Φ.toNestedSequent =
        ⟨Φ.antecedent, Φ.root,
          Φ.nestings[j.1] ::ₘ Multiset.ofList (Φ.nestings.eraseIdx j.1)⟩ := by
      rw [SearchSequent.toNestedSequent_def, h₁]
    rw [hconc]
    exact .andNest (by simpa [List.get_eq_getElem] using hmj)
      (by simpa [List.get_eq_getElem] using dLj)
      (by simpa [List.get_eq_getElem] using dRj)

omit [DecidableEq P] [DecidableEq S] in
private lemma mem_added_self {Φ : SearchSequent P S} (i : Fin (Φ.nestings.length + 1))
    (χ : Formula P S) (hk : i.1 < (Φ.addFormulas i {χ}).nestings.length + 1) :
    χ ∈ (Φ.addFormulas i {χ}).component ⟨i.1, hk⟩ := by
  refine Fin.cases ?_ ?_ i hk
  · intro _
    change χ ∈ (Φ.addFormulas 0 {χ}).component 0
    rw [SearchSequent.component_zero, SearchSequent.addFormulas_zero]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self χ))
  · intro j hkj
    have hfin : (⟨j.succ.1, hkj⟩ : Fin ((Φ.addFormulas j.succ {χ}).nestings.length + 1)) =
        Fin.succ ⟨j.1, by simp⟩ := rfl
    rw [hfin, SearchSequent.component_succ]
    simp only [SearchSequent.addFormulas_succ, List.get_eq_getElem, List.getElem_set_self]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self χ))

private noncomputable def buildProofAux {star : S} {sList : List S} (hnd : sList.Nodup)
    (hcov : ∀ s : S, s ∈ sList) {uList : List (Formula P S)} {U : Finset (Formula P S)}
    (hclosed : ∀ ψ ∈ U, ψ.subformulas ⊆ U) {Kmax : ℕ} :
    ∀ (fuel : ℕ) (Φ : SearchSequent P S),
      inUniverse U Φ →
      Φ.nestings.length + remNestList sList Φ + remBox U Φ + 1 ≤ Kmax →
      stepPotential sList U Kmax Φ < fuel →
      (∀ c : ComponentColoring P S, (proofSearchAux star sList uList c fuel Φ).1 = true) →
      NSDeriv star Φ.toNestedSequent
  | 0, _, _, _, hlt, _ => False.elim (by omega)
  | fuel + 1, Φ, hU, hK, hlt, hall =>
    if hclash : Φ.hasClashBool = true then
      nsDerivOfClash ((SearchSequent.hasClashBool_eq_true_iff Φ).mp hclash)
    else by
      have hnoclash : ¬ Φ.HasClash := fun hc ↦
        hclash ((SearchSequent.hasClashBool_eq_true_iff Φ).mpr hc)
      let c₀ : ComponentColoring P S := fun _ _ ↦ false
      cases hsel : selectRawRule star sList uList Φ with
      | none =>
        exfalso
        have hfalse := hall c₀
        simp [proofSearchAux_succ, hclash, nextSearchStep_def, hsel] at hfalse
      | some cand =>
        have hv := selectRawRule_some_valid hnd hcov hsel
        cases cand with
        | andCand i φ ψ =>
          let ΦL := Φ.addFormulas i {φ}
          let ΦR := Φ.addFormulas i {ψ}
          have hstepL : SearchStep star c₀ .andLeft Φ ΦL :=
            .andLeftStep hnoclash hv.1 hv.2.1 hv.2.2 rfl
          let c₁ : ComponentColoring P S := fun _ _ ↦ true
          have hstepR : SearchStep star c₁ .andRight Φ ΦR :=
            .andRightStep hnoclash hv.1 hv.2.1 hv.2.2 rfl
          rcases potential_step_lt hcov hstepL hU hK with ⟨hKL, hpotL⟩
          rcases potential_step_lt hcov hstepR hU hK with ⟨hKR, hpotR⟩
          have hUL := inUniverse_step hclosed hstepL hU
          have hUR := inUniverse_step hclosed hstepR hU
          have hallL : ∀ c : ComponentColoring P S,
              (proofSearchAux star sList uList c fuel ΦL).1 = true := by
            intro c
            let cL : ComponentColoring P S :=
              fun k χ ↦ if k = i.1 ∧ χ = .and φ ψ then false else c k χ
            have hcL_top := hall cL
            have hcL_eval : cL i.1 (.and φ ψ) = false := by simp [cL]
            simp only [proofSearchAux_succ, hclash, Bool.false_eq_true, ↓reduceIte,
              nextSearchStep_def, hsel, Option.map_some, RawSearchRule.apply_andCand,
              hcL_eval] at hcL_top
            have hcongr := proofSearchAux_congr (star := star) (uList := uList)
              hnd hcov hclosed fuel ΦL c cL hUL hKL
              fun k _ a b _ hnot ↦ by
                dsimp only [cL]
                split_ifs with heq
                · rcases heq with ⟨rfl, hab⟩
                  injection hab with ha _
                  have hkL : i.1 < ΦL.nestings.length + 1 := by simp [ΦL, i.2]
                  exact False.elim ((ha ▸ (hnot hkL).1) (mem_added_self i φ hkL))
                · rfl
            rw [hcongr]
            exact hcL_top
          have hallR : ∀ c : ComponentColoring P S,
              (proofSearchAux star sList uList c fuel ΦR).1 = true := by
            intro c
            let cR : ComponentColoring P S :=
              fun k χ ↦ if k = i.1 ∧ χ = .and φ ψ then true else c k χ
            have hcR_top := hall cR
            have hcR_eval : cR i.1 (.and φ ψ) = true := by simp [cR]
            simp only [proofSearchAux_succ, hclash, Bool.false_eq_true, ↓reduceIte,
              nextSearchStep_def, hsel, Option.map_some, RawSearchRule.apply_andCand,
              hcR_eval] at hcR_top
            have hcongr := proofSearchAux_congr (star := star) (uList := uList)
              hnd hcov hclosed fuel ΦR c cR hUR hKR
              fun k _ a b _ hnot ↦ by
                dsimp only [cR]
                split_ifs with heq
                · rcases heq with ⟨rfl, hab⟩
                  injection hab with _ hb
                  have hkR : i.1 < ΦR.nestings.length + 1 := by simp [ΦR, i.2]
                  exact False.elim ((hb ▸ (hnot hkR).2) (mem_added_self i ψ hkR))
                · rfl
            rw [hcongr]
            exact hcR_top
          exact nsDerivOfAndCand i hv.1
            (buildProofAux hnd hcov hclosed fuel ΦL hUL hKL (by omega) hallL)
            (buildProofAux hnd hcov hclosed fuel ΦR hUR hKR (by omega) hallR)
        | orCand i φ ψ =>
          have hstep := hv.toSearchStep hnoclash c₀
          rcases potential_step_lt hcov hstep hU hK with ⟨hK', hpot⟩
          have hU' := inUniverse_step hclosed hstep hU
          have hall' : ∀ c : ComponentColoring P S,
              (proofSearchAux star sList uList c fuel
                (RawSearchRule.orCand i φ ψ |>.apply c₀).2).1 = true := by
            intro c
            have htop := hall c
            simp only [proofSearchAux_succ, hclash, Bool.false_eq_true, ↓reduceIte,
              nextSearchStep_def, hsel, Option.map_some, RawSearchRule.apply_orCand] at htop ⊢
            exact htop
          exact nsDerivOfUnaryCand (.orCand i φ ψ) hv (fun _ _ _ h ↦ by cases h)
            (buildProofAux hnd hcov hclosed fuel _ hU' hK' (by omega) hall')
        | diaCand i j s φ =>
          have hstep := hv.toSearchStep hnoclash c₀
          rcases potential_step_lt hcov hstep hU hK with ⟨hK', hpot⟩
          have hU' := inUniverse_step hclosed hstep hU
          have hall' : ∀ c : ComponentColoring P S,
              (proofSearchAux star sList uList c fuel
                (RawSearchRule.diaCand i j s φ |>.apply c₀).2).1 = true := by
            intro c
            have htop := hall c
            simp only [proofSearchAux_succ, hclash, Bool.false_eq_true, ↓reduceIte,
              nextSearchStep_def, hsel, Option.map_some, RawSearchRule.apply_diaCand] at htop ⊢
            exact htop
          exact nsDerivOfUnaryCand (.diaCand i j s φ) hv (fun _ _ _ h ↦ by cases h)
            (buildProofAux hnd hcov hclosed fuel _ hU' hK' (by omega) hall')
        | diaStarCand i φ =>
          have hstep := hv.toSearchStep hnoclash c₀
          rcases potential_step_lt hcov hstep hU hK with ⟨hK', hpot⟩
          have hU' := inUniverse_step hclosed hstep hU
          have hall' : ∀ c : ComponentColoring P S,
              (proofSearchAux star sList uList c fuel
                (RawSearchRule.diaStarCand i φ |>.apply c₀).2).1 = true := by
            intro c
            have htop := hall c
            simp only [proofSearchAux_succ, hclash, Bool.false_eq_true, ↓reduceIte,
              nextSearchStep_def, hsel, Option.map_some, RawSearchRule.apply_diaStarCand] at htop ⊢
            exact htop
          exact nsDerivOfUnaryCand (.diaStarCand i φ) hv (fun _ _ _ h ↦ by cases h)
            (buildProofAux hnd hcov hclosed fuel _ hU' hK' (by omega) hall')
        | boxCand i s φ =>
          have hstep := hv.toSearchStep hnoclash c₀
          rcases potential_step_lt hcov hstep hU hK with ⟨hK', hpot⟩
          have hU' := inUniverse_step hclosed hstep hU
          have hall' : ∀ c : ComponentColoring P S,
              (proofSearchAux star sList uList c fuel
                (RawSearchRule.boxCand i s φ |>.apply c₀).2).1 = true := by
            intro c
            have htop := hall c
            simp only [proofSearchAux_succ, hclash, Bool.false_eq_true, ↓reduceIte,
              nextSearchStep_def, hsel, Option.map_some, RawSearchRule.apply_boxCand] at htop ⊢
            exact htop
          exact nsDerivOfUnaryCand (.boxCand i s φ) hv (fun _ _ _ h ↦ by cases h)
            (buildProofAux hnd hcov hclosed fuel _ hU' hK' (by omega) hall')
        | nestCand s =>
          have hstep := hv.toSearchStep hnoclash c₀
          rcases potential_step_lt hcov hstep hU hK with ⟨hK', hpot⟩
          have hU' := inUniverse_step hclosed hstep hU
          have hall' : ∀ c : ComponentColoring P S,
              (proofSearchAux star sList uList c fuel
                ((RawSearchRule.nestCand (Φ := Φ) s).apply c₀).2).1 = true := by
            intro c
            have htop := hall c
            simp only [proofSearchAux_succ, hclash, Bool.false_eq_true, ↓reduceIte,
              nextSearchStep_def, hsel, Option.map_some, RawSearchRule.apply_nestCand] at htop ⊢
            exact htop
          exact nsDerivOfUnaryCand (.nestCand s) hv (fun _ _ _ h ↦ by cases h)
            (buildProofAux hnd hcov hclosed fuel _ hU' hK' (by omega) hall')

/-! ### Public `proofSearch`, `proofThread`, `prove`, and Main Theorems -/

/-- Canonical step budget $|\varphi| \cdot (1 + |\mathcal{S}| + |\varphi|) + 1$ for
$\mathtt{ProofSearch}_{\mathcal{V}}$ on $\Gamma \vdash \varphi$. -/
def searchFuel [Fintype S] (φ : Formula P S) : ℕ :=
  φ.sufoCard * (1 + Fintype.card S + φ.sufoCard) + 1

lemma searchFuel_def [Fintype S] (φ : Formula P S) :
    searchFuel φ = φ.sufoCard * (1 + Fintype.card S + φ.sufoCard) + 1 := by rfl

/-- Total deterministic execution of $\mathtt{ProofSearch}_{\mathcal{V}}$ on initial sequent
$\Gamma \vdash \varphi$ under component coloring `c`, returning
`(accepted, finalSequent, recursiveCalls, thread)`. -/
noncomputable def proofSearch [Fintype S] (star : S) (Γ : Finset (Sharpening S))
    (φ : Formula P S) (c : ComponentColoring P S) :
    Bool × SearchSequent P S × ℕ × List (SearchSequent P S) :=
  proofSearchAux star (standpointList S) φ.subformulaList c (searchFuel φ)
    (SearchSequent.initial Γ φ)

lemma proofSearch_def [Fintype S] (star : S) (Γ : Finset (Sharpening S))
    (φ : Formula P S) (c : ComponentColoring P S) :
    proofSearch star Γ φ c =
      proofSearchAux star (standpointList S) φ.subformulaList c (searchFuel φ)
        (SearchSequent.initial Γ φ) := by rfl

/-- Proof thread $T(c) = (\Gamma \vdash \Sigma_0, \dots, \Gamma \vdash \Sigma_h)$ generated by
`proofSearch star Γ φ c`. -/
noncomputable def proofThread [Fintype S] (star : S) (Γ : Finset (Sharpening S))
    (φ : Formula P S) (c : ComponentColoring P S) : List (SearchSequent P S) :=
  (proofSearch star Γ φ c).2.2.2

lemma proofThread_def [Fintype S] (star : S) (Γ : Finset (Sharpening S))
    (φ : Formula P S) (c : ComponentColoring P S) :
    proofThread star Γ φ c = (proofSearch star Γ φ c).2.2.2 := by rfl

/-- Total decision procedure $\mathtt{Prove}_{\mathcal{V}}(\Gamma \vdash \varphi)$ testing whether
`proofSearch` accepts for every finite component coloring over
$K = 1 + |\mathcal{S}| + |\mathrm{sufo}(\varphi)|$ components and `φ.subformulas`. -/
noncomputable def prove [Fintype S] (star : S) (I : StandpointImplication P S) : Bool :=
  let _ : Fintype ↥I.succedent.subformulas := I.succedent.subformulas.fintypeCoeSort
  decide (∀ cf : FiniteColoring (1 + Fintype.card S + I.succedent.sufoCard)
      I.succedent.subformulas,
    (proofSearch star I.antecedent I.succedent cf.toComponentColoring).1 = true)

lemma prove_def [Fintype S] (star : S) (I : StandpointImplication P S) :
    prove star I =
      (let _ : Fintype ↥I.succedent.subformulas := I.succedent.subformulas.fintypeCoeSort
      decide (∀ cf : FiniteColoring (1 + Fintype.card S + I.succedent.sufoCard)
          I.succedent.subformulas,
        (proofSearch star I.antecedent I.succedent cf.toComponentColoring).1 = true)) := by rfl

private lemma initial_potential_bound [Fintype S] (Γ : Finset (Sharpening S)) (φ : Formula P S) :
    let Φ₀ := SearchSequent.initial Γ φ
    let K₀ := Φ₀.nestings.length + remNestList (standpointList S) Φ₀ +
      remBox φ.subformulas Φ₀ + 1
    inUniverse φ.subformulas Φ₀ ∧
    K₀ ≤ 1 + Fintype.card S + φ.sufoCard ∧
    stepPotential (standpointList S) φ.subformulas K₀ Φ₀ ≤
      φ.sufoCard * (1 + Fintype.card S + φ.sufoCard) := by
  have hU₀ : inUniverse φ.subformulas (SearchSequent.initial Γ φ) := by
    refine ⟨fun ψ hm ↦ ?_, fun _ hN ↦ by simp at hN⟩
    rw [SearchSequent.initial_root, Multiset.mem_singleton] at hm
    rw [hm]; exact Formula.self_mem_subformulas φ
  have hN : remNestList (standpointList S) (SearchSequent.initial Γ φ) ≤ Fintype.card S := by
    dsimp only [remNestList]
    exact (Finset.card_filter_le _ _).trans
      (List.toFinset_card_le (standpointList S) |>.trans (by simp))
  have hB : remBox φ.subformulas (SearchSequent.initial Γ φ) ≤
      (boxSet φ.subformulas).card := Nat.sub_le _ _
  have hsum := card_boxSet_add_stepSet_lt φ
  set K₀ := (SearchSequent.initial Γ φ).nestings.length +
      remNestList (standpointList S) (SearchSequent.initial Γ φ) +
      remBox φ.subformulas (SearchSequent.initial Γ φ) + 1
  have hlen₀ : (SearchSequent.initial Γ φ).nestings.length = 0 := by simp
  have hK₀ : K₀ ≤ 1 + Fintype.card S + φ.sufoCard := by omega
  have hpot : stepPotential (standpointList S) φ.subformulas K₀ (SearchSequent.initial Γ φ) ≤
      K₀ * (1 + (stepSet φ.subformulas).card) := by
    simp only [stepPotential, Nat.mul_add, Nat.mul_one]; omega
  have hmul : K₀ * (1 + (stepSet φ.subformulas).card) ≤
      (1 + Fintype.card S + φ.sufoCard) * φ.sufoCard :=
    Nat.mul_le_mul hK₀ (by omega)
  rw [Nat.mul_comm (1 + Fintype.card S + φ.sufoCard) φ.sufoCard] at hmul
  exact ⟨hU₀, hK₀, hpot.trans hmul⟩

/-- Any fuel strictly exceeding $|\varphi| \cdot (1 + |\mathcal{S}| + |\varphi|)$ computes the
exact same result and thread as `proofSearch`. -/
theorem proofSearch_eq_proofSearchAux_of_gt [Fintype S] (star : S)
    (Γ : Finset (Sharpening S)) (φ : Formula P S) (c : ComponentColoring P S)
    {fuel : ℕ} (hfuel : φ.sufoCard * (1 + Fintype.card S + φ.sufoCard) < fuel) :
    proofSearchAux star (standpointList S) φ.subformulaList c fuel (SearchSequent.initial Γ φ) =
      proofSearch star Γ φ c := by
  rcases initial_potential_bound Γ φ with ⟨hU₀, _, hpot⟩
  exact proofSearchAux_fuel_irrel (nodup_standpointList S) mem_standpointList
    (subformulas_closed φ) hU₀ (Nat.le_refl _) (Nat.lt_of_le_of_lt hpot hfuel)
    (Nat.lt_succ_of_le hpot)

/-- Restriction to `FiniteColoring (1 + Fintype.card S + φ.sufoCard) φ.subformulas` preserves the
exact execution of `proofSearch`. -/
theorem proofSearch_eq_toComponentColoring [Fintype S] (star : S)
    (Γ : Finset (Sharpening S)) (φ : Formula P S) (c : ComponentColoring P S) :
    let cf : FiniteColoring (1 + Fintype.card S + φ.sufoCard) φ.subformulas :=
      fun p ↦ c p.1.1 p.2.1
    proofSearch star Γ φ cf.toComponentColoring = proofSearch star Γ φ c := by
  rcases initial_potential_bound Γ φ with ⟨hU₀, hK₀, _⟩
  exact proofSearchAux_congr (nodup_standpointList S) mem_standpointList (subformulas_closed φ)
    (searchFuel φ) (SearchSequent.initial Γ φ) _ c hU₀ hK₀ fun k hk a b hab _ ↦ by
      simp [FiniteColoring.toComponentColoring_apply, hk, hab]

@[simp]
theorem prove_eq_true_iff [Fintype S] (star : S) (I : StandpointImplication P S) :
    prove star I = true ↔
      ∀ c : ComponentColoring P S,
        (proofSearch star I.antecedent I.succedent c).1 = true := by
  rw [prove_def]
  let _ : Fintype ↥I.succedent.subformulas := I.succedent.subformulas.fintypeCoeSort
  rw [decide_eq_true_eq]
  constructor
  · intro hcf c
    rw [← proofSearch_eq_toComponentColoring star I.antecedent I.succedent c]
    exact hcf _
  · intro hall cf
    exact hall cf.toComponentColoring

@[simp]
theorem prove_eq_false_iff [Fintype S] (star : S) (I : StandpointImplication P S) :
    prove star I = false ↔
      ∃ c : ComponentColoring P S,
        (proofSearch star I.antecedent I.succedent c).1 = false := by
  rw [← Bool.not_eq_true, prove_eq_true_iff star I]; push Not; simp

/-- Theorem 4 (Termination in subformula cardinality): the number of recursive calls in
`proofSearch star Γ φ c` is at most
$|\mathrm{sufo}(\varphi)| \cdot (1 + |\mathcal{S}| + |\mathrm{sufo}(\varphi)|)$. -/
theorem proofSearch_steps_le_sufoCard [Fintype S] (star : S) (Γ : Finset (Sharpening S))
    (φ : Formula P S) (c : ComponentColoring P S) :
    (proofSearch star Γ φ c).2.2.1 ≤ φ.sufoCard * (1 + Fintype.card S + φ.sufoCard) := by
  rcases initial_potential_bound Γ φ with ⟨hU₀, _, hpot⟩
  have hspec := proofSearchAux_spec (star := star) (nodup_standpointList S) mem_standpointList
    (fun ψ hψ ↦ (Formula.mem_subformulaList_iff ψ φ).mpr hψ) (subformulas_closed φ) c
    (searchFuel φ) (SearchSequent.initial Γ φ) hU₀ (Nat.le_refl _) (Nat.lt_succ_of_le hpot)
  exact hspec.2.2.1.trans hpot

/-- Theorem 4 (Quadratic termination in sequent size $|\Phi| = |\mathcal{S}| + |\varphi|$):
the number of recursive calls in `proofSearch` on `I = ⟨Γ, φ⟩` is at most
$|I| \cdot (1 + 2 |I|)$. -/
theorem proofSearch_steps_le_size_quadratic [Fintype S] (star : S)
    (I : StandpointImplication P S) (c : ComponentColoring P S) :
    (proofSearch star I.antecedent I.succedent c).2.2.1 ≤ I.size * (1 + 2 * I.size) := by
  have h := proofSearch_steps_le_sufoCard star I.antecedent I.succedent c
  have h₁ : I.succedent.sufoCard ≤ I.size := by rw [StandpointImplication.size_def]; omega
  have h₂ : 1 + Fintype.card S + I.succedent.sufoCard ≤ 1 + 2 * I.size := by
    rw [StandpointImplication.size_def]; omega
  exact h.trans (Nat.mul_le_mul h₁ h₂)

/-- Exact length of the generated proof thread `proofThread`. -/
theorem proofThread_length_eq [Fintype S] (star : S) (Γ : Finset (Sharpening S))
    (φ : Formula P S) (c : ComponentColoring P S) :
    (proofThread star Γ φ c).length = (proofSearch star Γ φ c).2.2.1 + 1 := by
  rcases initial_potential_bound Γ φ with ⟨hU₀, _, hpot⟩
  exact (proofSearchAux_spec (star := star) (nodup_standpointList S) mem_standpointList
    (fun ψ hψ ↦ (Formula.mem_subformulaList_iff ψ φ).mpr hψ) (subformulas_closed φ) c
    (searchFuel φ) (SearchSequent.initial Γ φ) hU₀ (Nat.le_refl _)
    (Nat.lt_succ_of_le hpot)).2.2.2.1

/-- Component, distinct-subformula, and occurrence-count bounds on every sequent in `proofThread`.
-/
theorem proofThread_sequent_bounds [Fintype S] (star : S) (I : StandpointImplication P S)
    (c : ComponentColoring P S) {Ψ : SearchSequent P S}
    (hΨ : Ψ ∈ proofThread star I.antecedent I.succedent c) :
    Ψ.nestings.length + 1 ≤ 1 + Fintype.card S + I.succedent.sufoCard ∧
    (∀ i : Fin (Ψ.nestings.length + 1), (Ψ.component i).toFinset.card ≤ I.succedent.sufoCard) ∧
    Ψ.formulaCount ≤ 1 + 2 * I.size * (1 + 2 * I.size) := by
  rcases initial_potential_bound I.antecedent I.succedent with ⟨hU₀, hK₀, hpot⟩
  have hspec := proofSearchAux_spec (star := star) (nodup_standpointList S) mem_standpointList
    (fun ψ hψ ↦ (Formula.mem_subformulaList_iff ψ I.succedent).mpr hψ)
    (subformulas_closed I.succedent) c (searchFuel I.succedent)
    (SearchSequent.initial I.antecedent I.succedent) hU₀ (Nat.le_refl _) (Nat.lt_succ_of_le hpot)
  rcases hspec.2.2.2.2.1 Ψ hΨ with ⟨hUΨ, hKΨ, hfcΨ⟩
  have hsteps := proofSearch_steps_le_size_quadratic star I c
  refine ⟨hKΨ.trans hK₀, fun i ↦ ?_, ?_⟩
  · rw [Formula.sufoCard_def]
    exact Finset.card_le_card fun ψ hψ ↦
      mem_u_of_component hUΨ (Multiset.mem_toFinset.mp hψ)
  · simp only [SearchSequent.formulaCount_initial] at hfcΨ
    change Ψ.formulaCount ≤ 1 + 2 * (proofSearch star I.antecedent I.succedent c).2.2.1 at hfcΨ
    have hmul := Nat.mul_le_mul_left 2 hsteps
    rw [← Nat.mul_assoc 2 I.size] at hmul
    omega

/-- Quartic bound $O(|I|^4)$ on total formula occurrences across the entire generated thread
(Corollary 1(3) proof). -/
theorem proofThread_totalFormulas_le_quartic [Fintype S] (star : S)
    (I : StandpointImplication P S) (c : ComponentColoring P S) :
    ((proofThread star I.antecedent I.succedent c).map SearchSequent.formulaCount).sum ≤
      (1 + I.size * (1 + 2 * I.size)) * (1 + 2 * I.size * (1 + 2 * I.size)) := by
  have hsum_le : ∀ {L : List (SearchSequent P S)} {B : ℕ},
      (∀ Ψ ∈ L, Ψ.formulaCount ≤ B) →
      (L.map SearchSequent.formulaCount).sum ≤ L.length * B := by
    intro L B hB
    induction L with
    | nil => simp
    | cons x xs ih =>
      have hx := hB x (List.mem_cons_self ..)
      have hxs := ih fun y hy ↦ hB y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]; omega
  have h1 := hsum_le (L := proofThread star I.antecedent I.succedent c)
    (fun Ψ hΨ ↦ (proofThread_sequent_bounds star I c hΨ).2.2)
  rw [proofThread_length_eq] at h1
  have hsteps := proofSearch_steps_le_size_quadratic star I c
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

/-- Lemma 2 (`buildProof`): constructive reconstruction of an $\mathsf{NS}(\mathcal{V})$ derivation
of $\Gamma \vdash \varphi$ whenever `proofSearch` returns `true` for every component coloring `c`.
-/
noncomputable def buildProof [Fintype S] (star : S) (I : StandpointImplication P S)
    (hall : ∀ c : ComponentColoring P S,
      (proofSearch star I.antecedent I.succedent c).1 = true) :
    NSDeriv star (NestedSequent.ofImplication I) := by
  rcases initial_potential_bound I.antecedent I.succedent with ⟨hU₀, _, hpot⟩
  exact SearchSequent.toNestedSequent_initial I.antecedent I.succedent ▸
    buildProofAux (nodup_standpointList S) mem_standpointList (subformulas_closed I.succedent)
      (searchFuel I.succedent) (SearchSequent.initial I.antecedent I.succedent)
      hU₀ (Nat.le_refl _) (Nat.lt_succ_of_le hpot) hall

/-- Propositional derivability form of Lemma 2. -/
theorem derivable_of_proofSearch_all_true [Fintype S] {star : S} {I : StandpointImplication P S}
    (hall : ∀ c : ComponentColoring P S,
      (proofSearch star I.antecedent I.succedent c).1 = true) :
    (NestedSequent.ofImplication I).Derivable star :=
  (NestedSequent.derivable_iff star _).mpr ⟨buildProof star I hall⟩

/-- Theorem 3, item 1: if `prove star I = true`, then `NestedSequent.ofImplication I` is derivable
in $\mathsf{NS}(\mathcal{V})$ and valid across all standpoint models in any universe `w`. -/
theorem prove_true_derivable_and_valid [Fintype S] {star : S} {I : StandpointImplication P S}
    (ht : prove star I = true) :
    (NestedSequent.ofImplication I).Derivable star ∧
      (Nonempty P → I.ValidUniv.{u, v, w} star) := by
  have hd : NSDeriv star (NestedSequent.ofImplication I) :=
    buildProof star I ((prove_eq_true_iff star I).mp ht)
  refine ⟨(NestedSequent.derivable_iff star _).mpr ⟨hd⟩, fun hne ↦ ?_⟩
  exact (NestedSequent.validUniv_ofImplication_iff.{u, v, w} star I).mp
    (@NSDeriv.soundUniv P S hne star _ hd)

/-- Theorem 3, item 2: if `prove star I = false` (under the nested-sequent antecedent condition
$\star \preceq s \in \Gamma \Rightarrow s = \star$), then `proofSearch` yields a finite standpoint
counter-model of cardinality at most $1 + |\mathcal{S}| + |\mathrm{sufo}(\varphi)|$ witnessing that
`I` is invalid. -/
theorem prove_false_counterModel_and_not_valid [Fintype S] {star : S}
    {I : StandpointImplication P S} (hf : prove star I = false)
    (hΓ : ∀ γ ∈ I.antecedent, γ.lhs = star → γ.rhs = star) :
    (∃ (n : ℕ) (M : StandpointModel P S star (Fin (n + 1))),
      n ≤ Fintype.card S + I.succedent.sufoCard ∧
      M.SatisfiesAntecedent I.antecedent ∧ ¬ I.succedent.Satisfies M 0) ∧
    ¬ I.Valid star := by
  rcases (prove_eq_false_iff star I).mp hf with ⟨c, hc⟩
  rcases initial_potential_bound I.antecedent I.succedent with ⟨hU₀, hK₀, hpot⟩
  have hspec := proofSearchAux_spec (star := star) (nodup_standpointList S) mem_standpointList
    (fun ψ hψ ↦ (Formula.mem_subformulaList_iff ψ I.succedent).mpr hψ)
    (subformulas_closed I.succedent) c (searchFuel I.succedent)
    (SearchSequent.initial I.antecedent I.succedent) hU₀ (Nat.le_refl _) (Nat.lt_succ_of_le hpot)
  let Φ' := (proofSearch star I.antecedent I.succedent c).2.1
  have hsat : Φ'.IsSaturated star := hspec.2.2.2.2.2.2 hc
  have hAntEq : Φ'.antecedent = I.antecedent := by
    simpa [Φ', proofSearch_def, SearchSequent.initial_antecedent] using hspec.1
  have hmem : I.succedent ∈ Φ'.root := by
    simpa [Φ', proofSearch_def] using
      hspec.2.1 I.succedent (by simp [SearchSequent.initial_root])
  have hAnt : (Φ'.counterModel star hsat).SatisfiesAntecedent I.antecedent :=
    hAntEq ▸ Φ'.counterModel_satisfiesAntecedent hsat (hAntEq ▸ hΓ)
  have hnotSat : ¬ I.succedent.Satisfies (Φ'.counterModel star hsat) 0 :=
    Φ'.not_satisfies_counterModel hsat 0 I.succedent (by simpa using hmem)
  have hlen : Φ'.nestings.length ≤ Fintype.card S + I.succedent.sufoCard := by
    let rec mem_aux (fuel : ℕ) (Ψ : SearchSequent P S) :
        (proofSearchAux star (standpointList S) I.succedent.subformulaList c fuel Ψ).2.1 ∈
          (proofSearchAux star (standpointList S) I.succedent.subformulaList c fuel Ψ).2.2.2 :=
      match fuel with
      | 0 => by simp [proofSearchAux_zero]
      | fuel + 1 => by
        rw [proofSearchAux_succ]
        split_ifs with hcl
        · simp
        · cases hnx : nextSearchStep star (standpointList S) I.succedent.subformulaList c Ψ with
          | none => simp
          | some p => exact List.mem_cons_of_mem _ (mem_aux fuel p.2)
    have hmem_last : Φ' ∈ proofThread star I.antecedent I.succedent c :=
      mem_aux (searchFuel I.succedent) (SearchSequent.initial I.antecedent I.succedent)
    have hb := (proofThread_sequent_bounds star I c hmem_last).1
    omega
  refine ⟨⟨Φ'.nestings.length, Φ'.counterModel star hsat, hlen, hAnt, hnotSat⟩, ?_⟩
  intro hvalid
  rw [StandpointImplication.valid_iff, StandpointImplication.validUniv_iff] at hvalid
  exact hnotSat (((I.satisfiesAt_iff _ 0).mp
    ((I.validInModel_iff _).mp (hvalid _ (Φ'.counterModel star hsat)) 0)) hAnt)

/-- Theorem 3 (Soundness and Completeness of $\mathtt{Prove}_{\mathcal{V}}$): on any standpoint
implication whose antecedent satisfies $\star \preceq s \in \Gamma \Rightarrow s = \star$,
`prove star I = true` holds if and only if `I` is valid. -/
theorem prove_eq_true_iff_valid [Nonempty P] [Fintype S] {star : S}
    {I : StandpointImplication P S} (hΓ : ∀ γ ∈ I.antecedent, γ.lhs = star → γ.rhs = star) :
    prove star I = true ↔ I.Valid star := by
  constructor
  · intro ht
    exact StandpointImplication.valid_of_validUniv
      ((prove_true_derivable_and_valid.{u, v, 0} ht).2 ‹Nonempty P›)
  · intro hv
    by_contra hne
    have hf : prove star I = false := Bool.eq_false_iff.mpr hne
    exact (prove_false_counterModel_and_not_valid hf hΓ).2 hv

/-- Unrestricted decision equivalence via `I.normalizeStar star` (without any restriction on
`I.antecedent`): `prove star (I.normalizeStar star) = true` holds if and only if `I.Valid star`. -/
theorem prove_normalizeStar_eq_true_iff_valid [Nonempty P] [Fintype S] (star : S)
    (I : StandpointImplication P S) :
    prove star (I.normalizeStar star) = true ↔ I.Valid star := by
  rw [prove_eq_true_iff_valid (fun γ hγ _ ↦
    False.elim ((I.mem_normalizeStar_antecedent_ne_star star hγ).1 ‹_›)),
    I.valid_normalizeStar_iff star]

omit [DecidableEq P] [DecidableEq S] in
private lemma component_mono_of_eq {Φ₁ Φ₂ : SearchSequent P S} (heq : Φ₁ = Φ₂)
    {k : ℕ} (hk₁ : k < Φ₁.nestings.length + 1) (hk₂ : k < Φ₂.nestings.length + 1)
    {ψ : Formula P S} (hm : ψ ∈ Φ₁.component ⟨k, hk₁⟩) :
    ψ ∈ Φ₂.component ⟨k, hk₂⟩ := by
  subst heq; exact hm

omit [DecidableEq P] [DecidableEq S] in
private lemma nesting_standpoint_eq_of_eq {Φ₁ Φ₂ : SearchSequent P S} (heq : Φ₁ = Φ₂)
    {m : ℕ} (hm₁ : m < Φ₁.nestings.length) (hm₂ : m < Φ₂.nestings.length) :
    (Φ₂.nestings[m]'hm₂).standpoint = (Φ₁.nestings[m]'hm₁).standpoint := by
  subst heq; rfl

private lemma proofSearchAux_preserves {star : S} {sList : List S} (hnd : sList.Nodup)
    (hcov : ∀ s : S, s ∈ sList) {uList : List (Formula P S)} (c : ComponentColoring P S) :
    ∀ (fuel : ℕ) (Φ : SearchSequent P S),
      let Φ' := (proofSearchAux star sList uList c fuel Φ).2.1
      Φ.nestings.length ≤ Φ'.nestings.length ∧
      (∀ (k : ℕ) (hk : k < Φ.nestings.length + 1) (hk' : k < Φ'.nestings.length + 1)
        (ψ : Formula P S), ψ ∈ Φ.component ⟨k, hk⟩ → ψ ∈ Φ'.component ⟨k, hk'⟩) ∧
      (∀ (m : ℕ) (hm : m < Φ.nestings.length) (hm' : m < Φ'.nestings.length),
        (Φ'.nestings[m]'hm').standpoint = (Φ.nestings[m]'hm).standpoint)
  | 0, Φ => by
    dsimp only
    have h0 : Φ = (proofSearchAux star sList uList c 0 Φ).2.1 := by rw [proofSearchAux_zero]
    refine ⟨h0 ▸ Nat.le_refl _, fun k hk hk' ψ hm ↦ component_mono_of_eq h0 hk hk' hm,
      fun m hm hm' ↦ nesting_standpoint_eq_of_eq h0 hm hm'⟩
  | fuel + 1, Φ => by
    dsimp only
    by_cases hclash : Φ.hasClashBool = true
    · have h0 : Φ = (proofSearchAux star sList uList c (fuel + 1) Φ).2.1 := by
        rw [proofSearchAux_succ, ite_eq_left hclash]
      refine ⟨h0 ▸ Nat.le_refl _, fun k hk hk' ψ hm ↦ component_mono_of_eq h0 hk hk' hm,
        fun m hm hm' ↦ nesting_standpoint_eq_of_eq h0 hm hm'⟩
    · have hnoclash : ¬ Φ.HasClash := fun hc ↦
        hclash ((SearchSequent.hasClashBool_eq_true_iff Φ).mpr hc)
      cases hnext : nextSearchStep star sList uList c Φ with
      | none =>
        have h0 : Φ = (proofSearchAux star sList uList c (fuel + 1) Φ).2.1 := by
          rw [proofSearchAux_succ, ite_eq_right hclash, hnext]
        refine ⟨h0 ▸ Nat.le_refl _, fun k hk hk' ψ hm ↦ component_mono_of_eq h0 hk hk' hm,
          fun m hm hm' ↦ nesting_standpoint_eq_of_eq h0 hm hm'⟩
      | some p =>
        have hres : (proofSearchAux star sList uList c (fuel + 1) Φ).2.1 =
            (proofSearchAux star sList uList c fuel p.2).2.1 := by
          rw [proofSearchAux_succ, ite_eq_right hclash, hnext]
        have hstep := nextSearchStep_some hnd hcov hnoclash hnext
        have ih := proofSearchAux_preserves (star := star) (uList := uList) hnd hcov c fuel p.2
        dsimp only at ih
        refine ⟨by rw [hres]; exact hstep.length_nestings_ge.trans ih.1,
          fun k hk hk'' ψ hm ↦ ?_, fun m hm hm'' ↦ ?_⟩
        · have hk' : k < (proofSearchAux star sList uList c fuel p.2).2.1.nestings.length + 1 := by
            rw [← hres]; exact hk''
          exact component_mono_of_eq hres.symm hk' hk''
            (ih.2.1 k
              (Nat.lt_of_lt_of_le hk (Nat.add_le_add_right hstep.length_nestings_ge 1)) hk' ψ
              (hstep.component_mono hk _ hm))
        · have hm' : m < (proofSearchAux star sList uList c fuel p.2).2.1.nestings.length := by
            rw [← hres]; exact hm''
          exact (nesting_standpoint_eq_of_eq hres.symm hm' hm'').trans
            ((ih.2.2 m (Nat.lt_of_lt_of_le hm hstep.length_nestings_ge) hm').trans
              (hstep.nesting_standpoint_eq hm _))

omit [DecidableEq P] [DecidableEq S] in
/-- Completeness of $\mathsf{NS}(\mathcal{V})$ for arbitrary search sequents over finite standpoint
alphabets `S`. -/
theorem SearchSequent.complete_finite [Nonempty P] [Finite S] {star : S}
    {Φ : SearchSequent P S} (hΓ : ∀ γ ∈ Φ.antecedent, γ.lhs = star → γ.rhs = star)
    (hvalid : Φ.toNestedSequent.Valid star) :
    Φ.toNestedSequent.Derivable star := by
  classical
  have := Fintype.ofFinite S
  let U : Finset (Formula P S) :=
    Φ.root.toFinset.biUnion Formula.subformulas ∪
      Φ.nestings.toFinset.biUnion fun N ↦ N.formulas.toFinset.biUnion Formula.subformulas
  have hU : inUniverse U Φ := by
    refine ⟨fun ψ hm ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨ψ, Multiset.mem_toFinset.mpr hm, Formula.self_mem_subformulas ψ⟩),
      fun N hN ψ hm ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨N, List.mem_toFinset.mpr hN, Finset.mem_biUnion.mpr
          ⟨ψ, Multiset.mem_toFinset.mpr hm, Formula.self_mem_subformulas ψ⟩⟩)⟩
  have hclosed : ∀ ψ ∈ U, ψ.subformulas ⊆ U := by
    intro ψ hψ χ hχ
    rcases Finset.mem_union.mp hψ with h₁ | h₂
    · rcases Finset.mem_biUnion.mp h₁ with ⟨θ, hθ, hψθ⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨θ, hθ, subformulas_closed θ ψ hψθ hχ⟩)
    · rcases Finset.mem_biUnion.mp h₂ with ⟨N, hN, hNψ⟩
      rcases Finset.mem_biUnion.mp hNψ with ⟨θ, hθ, hψθ⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨N, hN, Finset.mem_biUnion.mpr ⟨θ, hθ, subformulas_closed θ ψ hψθ hχ⟩⟩)
  let uList := U.toList
  let Kmax := Φ.nestings.length + remNestList (standpointList S) Φ + remBox U Φ + 1
  let fuel := stepPotential (standpointList S) U Kmax Φ + 1
  by_cases hall : ∀ c : ComponentColoring P S,
      (proofSearchAux star (standpointList S) uList c fuel Φ).1 = true
  · exact (NestedSequent.derivable_iff star Φ.toNestedSequent).mpr
      ⟨buildProofAux (nodup_standpointList S) mem_standpointList hclosed fuel Φ hU
        (Nat.le_refl _) (Nat.lt_succ_self _) hall⟩
  · exfalso
    push Not at hall
    rcases hall with ⟨c, hc_ne⟩
    have hc : (proofSearchAux star (standpointList S) uList c fuel Φ).1 = false :=
      Bool.eq_false_iff.mpr hc_ne
    have hspec := proofSearchAux_spec (star := star) (nodup_standpointList S) mem_standpointList
      (fun ψ hψ ↦ Finset.mem_toList.mpr hψ) hclosed c fuel Φ hU (Nat.le_refl _)
      (Nat.lt_succ_self _)
    have hpres := proofSearchAux_preserves (star := star) (nodup_standpointList S)
      mem_standpointList (uList := uList) c fuel Φ
    let Φ' := (proofSearchAux star (standpointList S) uList c fuel Φ).2.1
    have hsat : Φ'.IsSaturated star := hspec.2.2.2.2.2.2 hc
    have hAntEq : Φ'.antecedent = Φ.antecedent := hspec.1
    let M := Φ'.counterModel star hsat
    have hAnt : M.SatisfiesAntecedent Φ.antecedent :=
      hAntEq ▸ Φ'.counterModel_satisfiesAntecedent hsat (hAntEq ▸ hΓ)
    have hvalM : Φ.toNestedSequent.ValidInModel M :=
      ((NestedSequent.validUniv_iff.{u, v, 0} star Φ.toNestedSequent).mp
        ((NestedSequent.valid_iff star Φ.toNestedSequent).mp hvalid)) _ M
    have hvalM' := (NestedSequent.validInModel_iff Φ.toNestedSequent M).mp hvalM 0
    rw [SearchSequent.toNestedSequent_def] at hvalM'
    rcases hvalM' hAnt with ⟨φ, hφ, hsat0⟩ | ⟨N, hN, hboxN⟩
    · have hm' : φ ∈ Φ'.component 0 :=
        hpres.2.1 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) φ (by simpa using hφ)
      exact Φ'.not_satisfies_counterModel hsat 0 φ hm' hsat0
    · rw [Multiset.mem_coe, List.mem_iff_getElem] at hN
      rcases hN with ⟨m, hm, rfl⟩
      have hm' : m < Φ'.nestings.length := Nat.lt_of_lt_of_le hm hpres.1
      let j' : Fin Φ'.nestings.length := ⟨m, hm'⟩
      have hj's : (Φ'.nestings.get j').standpoint = Φ.nestings[m].standpoint := by
        simpa [j', List.get_eq_getElem] using hpres.2.2 m hm hm'
      have hmem_sp : j'.succ ∈ M.standpoints Φ.nestings[m].standpoint := by
        rw [SearchSequent.counterModel_standpoints]
        refine Or.inr ⟨j', rfl, Or.inl ?_⟩
        rw [hj's]; exact .refl _
      rcases hboxN j'.succ hmem_sp with ⟨ψ, hψ, hsatψ⟩
      have hψ_comp : ψ ∈ Φ.component ⟨m + 1, Nat.succ_lt_succ hm⟩ := by
        change ψ ∈ Φ.component (Fin.succ ⟨m, hm⟩)
        rw [SearchSequent.component_succ]
        simpa [List.get_eq_getElem] using hψ
      have hψ_comp' : ψ ∈ Φ'.component j'.succ :=
        hpres.2.1 (m + 1) (Nat.succ_lt_succ hm) (Nat.succ_lt_succ hm') ψ hψ_comp
      exact Φ'.not_satisfies_counterModel hsat j'.succ ψ hψ_comp' hsatψ

end PotentialAndReconstruction

end Papers.arxiv_2205_02749
