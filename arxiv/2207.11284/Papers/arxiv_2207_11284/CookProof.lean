module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Naifeng Zhang, Marijn J. H.
   Heule, "Towards the shortest DRAT proof of the Pigeonhole Principle", arXiv:2207.11284,
   https://arxiv.org/abs/2207.11284. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11284.AMOEncoding
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!
# Cook's $O(n^4)$ DRAT Proof of the Pigeonhole Principle

This module formalizes Cook's Extended Resolution / DRAT proof of the Pigeonhole Principle
as analyzed in Section 2.3 and Section 5.2 (`main.tex:297-311`, `776-815`) of Grosof, Zhang,
and Heule (`arXiv:2207.11284`), together with its exact per-iteration clause count.

At each iteration `k = n - 1, ..., 1`, Cook's proof introduces:
1. All `4(k + 1)k` base-variable definition clauses `allBaseDefClausesFull k`;
2. Two RUP clauses per triple `0 ≤ p < q ≤ k`, `0 ≤ h < k` (`(k + 1)k²` clauses in total)
   deriving the pairwise hole constraint `¬x(k, p, h) ∨ ¬x(k, q, h)`;
3. All `k + 1` pigeon clauses `allLevelPigeonClauses k` via RUP.

## Main definitions

* `Papers.arxiv_2207_11284.cookPairClauses`, `allCookPairClauses`: the 2-clause RUP derivation
  of each pairwise hole constraint at level `k`.
* `Papers.arxiv_2207_11284.cookIterClauses`: all `k³ + 5k² + 5k + 1` clauses added in
  iteration `k`.
* `Papers.arxiv_2207_11284.cookDRATProof`: Cook's complete DRAT refutation of `phpCNF n`.

## Main results

* `Papers.arxiv_2207_11284.validDRATSteps_cookIterClauses`: validity of a single iteration.
* `Papers.arxiv_2207_11284.cookDRATProof_valid`: for every `n ≥ 1`, `cookDRATProof n` is a
  valid DRAT refutation of `phpCNF n`.
* `Papers.arxiv_2207_11284.not_satisfiable_pigeonhole_via_cookDRAT`: unsatisfiability of
  `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n` derived directly from `cookDRATProof_valid`.
* `Papers.arxiv_2207_11284.length_allCookPairClauses`, `length_cookIterClauses`,
  `cookDRATProof_length_one`, `cookDRATProof_length_succ`: exact per-iteration clause counts.
-/

public section

namespace Papers.arxiv_2207_11284

open Cslib.Logic.PL

/-! ### Cook's Pairwise Derivation Clauses (`main.tex:788-794`) -/

/-- The 2 RUP clauses in Cook's proof deriving `¬x(k, p, h) ∨ ¬x(k, q, h)` for `p < q ≤ k` and
`h < k`:
1. `¬x(k, p, h) ∨ ¬x(k, q, h) ∨ x(k + 1, p, h)` (auxiliary RUP clause);
2. `¬x(k, p, h) ∨ ¬x(k, q, h)` (the level-`k` pairwise hole clause). -/
@[expose] def cookPairClauses (k p q h : ℕ) : CNF PHPVar :=
  [ [(.x k p h, false), (.x k q h, false), (.x (k + 1) p h, true)],
    [(.x k p h, false), (.x k q h, false)] ]

/-- All `(k + 1)k²` pairwise derivation clauses at level `k`. -/
@[expose] def allCookPairClauses (k : ℕ) : CNF PHPVar :=
  (List.range k).flatMap fun h ↦
    (List.range (k + 1)).flatMap fun p ↦
      ((List.range (k + 1)).filter (p < ·)).flatMap fun q ↦
        cookPairClauses k p q h

/-- All clauses added in iteration `k` of Cook's DRAT proof (`main.tex:778-804`). -/
@[expose] def cookIterClauses (k : ℕ) : CNF PHPVar :=
  allBaseDefClausesFull k ++ allCookPairClauses k ++ allLevelPigeonClauses k

/-- Cook's complete DRAT refutation of `phpCNF n` (`main.tex:805-808`). -/
@[expose] def cookDRATProof (n : ℕ) : List (DRATStep PHPVar) :=
  dratAddClauses ((iterLevels n).flatMap cookIterClauses ++ [[]])

/-! ### RUP Validity of Cook's Pairwise Clauses -/

private theorem cookAuxClause_nodup {k p q h : ℕ} (hpq : p < q) :
    ([(.x k p h, false), (.x k q h, false), (.x (k + 1) p h, true)] : Clause PHPVar).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, Prod.mk.injEq, PHPVar.x.injEq, Bool.false_eq_true, and_false, not_false_eq_true,
    true_and]
  omega

/-- The two clauses of `cookPairClauses k p q h` are both valid RUP additions. -/
theorem validDRATSteps_cookPairClauses {F : CNF PHPVar} {k p q h : ℕ}
    (hpq : p < q) (hq : q ≤ k) (hh : h < k)
    (hamo : HasLevelAMOProp F (k + 1))
    (hneg1p : defNeg1 k p h ∈ F) (hneg2p : defNeg2 k p h ∈ F)
    (hneg1q : defNeg1 k q h ∈ F) (hneg2q : defNeg2 k q h ∈ F)
    (hfresh1 : [(.x k p h, false), (.x k q h, false), (.x (k + 1) p h, true)] ∉ F)
    (hfresh2 : [(.x k p h, false), (.x k q h, false)] ∉ F) :
    ValidDRATSteps F (dratAddClauses (cookPairClauses k p q h)) := by
  have hrup1 : IsRUP F [(.x k p h, false), (.x k q h, false), (.x (k + 1) p h, true)] := by
    refine unitImplies_of_contradiction fun φ hFφ htrail hno ↦ ?_
    have hxp' : (.x k p h, true) ∈ φ.unitTrail :=
      htrail (.x k p h, false) (by simp)
    have hxq' : (.x k q h, true) ∈ φ.unitTrail :=
      htrail (.x k q h, false) (by simp)
    have hneg_xph : (.x (k + 1) p h, false) ∈ φ.unitTrail :=
      htrail (.x (k + 1) p h, true) (by simp)
    have hxpk : (.x (k + 1) p k, true) ∈ φ.unitTrail :=
      mem_unitTrail_of_triple_third (hFφ _ hneg1p) (defNeg1_nodup hh) hxp' hneg_xph hno
    have hxk1h : (.x (k + 1) (k + 1) h, true) ∈ φ.unitTrail :=
      mem_unitTrail_of_triple_third (hFφ _ hneg2p) (defNeg2_nodup (by omega)) hxp' hneg_xph hno
    have hneg_xqk : (.x (k + 1) q k, false) ∈ φ.unitTrail :=
      hamo φ hFφ hno k (Nat.lt_succ_self k) p (by omega) q (by omega) (by omega) hxpk
    have hneg_xqh : (.x (k + 1) q h, false) ∈ φ.unitTrail :=
      hamo φ hFφ hno h (by omega) (k + 1) le_rfl q (by omega) (by omega) hxk1h
    refine hno (nil_mem_unitPropagate_of_clause_all_neg (hFφ _ hneg1q) fun m hm ↦ ?_)
    rcases mem_defNeg1_iff.mp hm with rfl | rfl | rfl
    · exact hxq'
    · exact hneg_xqh
    · exact hneg_xqk
  have hrup2 : IsRUP (F ++ [[(.x k p h, false), (.x k q h, false), (.x (k + 1) p h, true)]])
      [(.x k p h, false), (.x k q h, false)] := by
    refine unitImplies_of_contradiction fun φ hFφ htrail hno ↦ ?_
    have hFφ₀ : ∀ d ∈ F, d ∈ φ := fun d hd ↦ hFφ d (List.mem_append_left _ hd)
    have hstep1 : [(.x k p h, false), (.x k q h, false), (.x (k + 1) p h, true)] ∈ φ :=
      hFφ _ (List.mem_append_right _ List.mem_cons_self)
    have hxp' : (.x k p h, true) ∈ φ.unitTrail :=
      htrail (.x k p h, false) (by simp)
    have hxq' : (.x k q h, true) ∈ φ.unitTrail :=
      htrail (.x k q h, false) (by simp)
    have hxph : (.x (k + 1) p h, true) ∈ φ.unitTrail :=
      mem_unitTrail_of_triple_third hstep1 (cookAuxClause_nodup hpq) hxp' hxq' hno
    have hneg_xqh : (.x (k + 1) q h, false) ∈ φ.unitTrail :=
      hamo φ hFφ₀ hno h (by omega) p (by omega) q (by omega) (by omega) hxph
    have hneg_xk1h : (.x (k + 1) (k + 1) h, false) ∈ φ.unitTrail :=
      hamo φ hFφ₀ hno h (by omega) p (by omega) (k + 1) le_rfl (by omega) hxph
    refine hno (nil_mem_unitPropagate_of_clause_all_neg (hFφ₀ _ hneg2q) fun m hm ↦ ?_)
    rcases mem_defNeg2_iff.mp hm with rfl | rfl | rfl
    · exact hxq'
    · exact hneg_xqh
    · exact hneg_xk1h
  refine ⟨⟨hfresh1, Or.inl hrup1⟩, ⟨⟨?_, Or.inl hrup2⟩, trivial⟩⟩
  simp only [DRATStep.apply_add, List.mem_append, List.mem_singleton, not_or]
  exact ⟨hfresh2, by simp⟩

private theorem cookPair_not_mem_base {F : CNF PHPVar} {k p q h : ℕ}
    (hF : AllVarsAbove F k) {c : Clause PHPVar} (hc : c ∈ cookPairClauses k p q h) :
    c ∉ F ++ allBaseDefClausesFull k := by
  intro hmem
  rcases List.mem_append.mp hmem with hF0 | hB
  · have hhead : (.x k p h, false) ∈ c := by
      simp only [cookPairClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp
    have hlt := hF c hF0 (.x k p h, false) hhead
    rw [PHPVar.level_x] at hlt
    omega
  · simp only [cookPairClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    exact cookPair_notMem_allBaseDefClausesFull hc hB

/-- Adding all Cook pairwise clauses `allCookPairClauses k` after `allBaseDefClausesFull k` is a
valid DRAT step sequence of RUP steps. -/
theorem validDRATSteps_allCookPairClauses {F : CNF PHPVar} {k : ℕ}
    (hF : AllVarsAbove F k) (hamo : HasLevelAMOProp F (k + 1)) :
    ValidDRATSteps (F ++ allBaseDefClausesFull k) (dratAddClauses (allCookPairClauses k)) := by
  set triples : List (ℕ × ℕ × ℕ) :=
    (List.range k).flatMap fun h ↦
      (List.range (k + 1)).flatMap fun p ↦
        ((List.range (k + 1)).filter (p < ·)).map fun q ↦ (h, p, q)
  have hflat : allCookPairClauses k =
      triples.flatMap fun t ↦ cookPairClauses k t.2.1 t.2.2 t.1 := by
    simp [allCookPairClauses, triples, List.flatMap_assoc, List.flatMap_map]
  have hnd : triples.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun h _ ↦ ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun p _ ↦ ?_, ?_⟩
      · exact List.Nodup.map (fun _ _ heq ↦ (Prod.mk.inj (Prod.mk.inj heq).2).2)
          (List.Nodup.filter _ List.nodup_range)
      · refine List.Pairwise.imp (fun hne x hx₁ hx₂ ↦ ?_) List.nodup_range
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨_, -, heq⟩ := List.mem_map.mp hx₂
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    · refine List.Pairwise.imp (fun hne x hx₁ hx₂ ↦ ?_) List.nodup_range
      obtain ⟨_, -, hx₁'⟩ := List.mem_flatMap.mp hx₁
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx₁'
      obtain ⟨_, -, hx₂'⟩ := List.mem_flatMap.mp hx₂
      obtain ⟨_, -, heq⟩ := List.mem_map.mp hx₂'
      exact hne (Prod.mk.inj heq).1.symm
  have hmem_triples : ∀ t ∈ triples, t.1 < k ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ k := by
    intro ⟨h, p, q⟩ ht
    simp only [triples, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at ht
    obtain ⟨h', hh', p', hp', q', ⟨hq', hpq'⟩, heq⟩ := ht
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hh', hpq', Nat.le_of_lt_succ hq'⟩
  have hpair_inj : ∀ t₁ t₂ : ℕ × ℕ × ℕ, ∀ c,
      c ∈ cookPairClauses k t₁.2.1 t₁.2.2 t₁.1 →
      c ∈ cookPairClauses k t₂.2.1 t₂.2.2 t₂.1 → t₁ = t₂ := by
    rintro ⟨h₁, p₁, q₁⟩ ⟨h₂, p₂, q₂⟩ c hc₁ hc₂
    simp only [cookPairClauses, List.mem_cons, List.not_mem_nil, or_false] at hc₁ hc₂
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with h' | h'
    · simp only [List.cons.injEq, Prod.mk.injEq, PHPVar.x.injEq, and_true, true_and] at h'
      rcases h' with ⟨⟨rfl, rfl⟩, ⟨rfl, -⟩, -⟩; rfl
    · simp at h'
    · simp at h'
    · simp only [List.cons.injEq, Prod.mk.injEq, PHPVar.x.injEq, and_true, true_and] at h'
      rcases h' with ⟨⟨rfl, rfl⟩, ⟨rfl, -⟩⟩; rfl
  rw [hflat]
  have hgen : ∀ (ts pre : List (ℕ × ℕ × ℕ)), ts.Nodup →
      (∀ t ∈ ts, t.1 < k ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ k) →
      (∀ t ∈ ts, t ∉ pre) →
      ValidDRATSteps ((F ++ allBaseDefClausesFull k) ++
        pre.flatMap fun t ↦ cookPairClauses k t.2.1 t.2.2 t.1)
        (dratAddClauses (ts.flatMap fun t ↦ cookPairClauses k t.2.1 t.2.2 t.1)) := by
    intro ts
    induction ts with
    | nil => intro _ _ _ _; trivial
    | cons t ts ih =>
      intro pre hts_nd hspec hdisj
      rw [List.nodup_cons] at hts_nd
      rw [List.flatMap_cons, dratAddClauses_append]
      obtain ⟨hh, hpq, hq⟩ := hspec t List.mem_cons_self
      have hnot_cur : ∀ c ∈ cookPairClauses k t.2.1 t.2.2 t.1,
          c ∉ (F ++ allBaseDefClausesFull k) ++
            pre.flatMap fun s ↦ cookPairClauses k s.2.1 s.2.2 s.1 := by
        intro c hc hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact cookPair_not_mem_base hF hc h1
        · obtain ⟨s, hs, hcs⟩ := List.mem_flatMap.mp h2
          have hts : t = s := hpair_inj t s c hc hcs
          exact hdisj t List.mem_cons_self (hts ▸ hs)
      have hstep := validDRATSteps_cookPairClauses (k := k) (p := t.2.1) (q := t.2.2) (h := t.1)
        hpq hq hh
        (hamo.mono fun d hd ↦ List.mem_append_left _ (List.mem_append_left _ hd))
        (List.mem_append_left _ (List.mem_append_right _
          (mem_allBaseDefClausesFull_neg1 (by omega) hh)))
        (List.mem_append_left _ (List.mem_append_right _
          (mem_allBaseDefClausesFull_neg2 (by omega) hh)))
        (List.mem_append_left _ (List.mem_append_right _
          (mem_allBaseDefClausesFull_neg1 hq hh)))
        (List.mem_append_left _ (List.mem_append_right _
          (mem_allBaseDefClausesFull_neg2 hq hh)))
        (hnot_cur _ (by simp [cookPairClauses]))
        (hnot_cur _ (by simp [cookPairClauses]))
      refine validDRATSteps_append hstep ?_
      rw [foldl_apply_dratAddClauses, List.append_assoc]
      have hpre_eq : (pre.flatMap fun s ↦ cookPairClauses k s.2.1 s.2.2 s.1) ++
          cookPairClauses k t.2.1 t.2.2 t.1 =
          (pre ++ [t]).flatMap fun s ↦ cookPairClauses k s.2.1 s.2.2 s.1 := by
        simp
      rw [hpre_eq]
      exact ih (pre ++ [t]) hts_nd.2
        (fun s hs ↦ hspec s (List.mem_cons_of_mem _ hs))
        (fun s hs hm ↦ (List.mem_append.mp hm).elim
          (hdisj s (List.mem_cons_of_mem _ hs))
          (fun hsing ↦ hts_nd.1 ((List.mem_singleton.mp hsing) ▸ hs)))
  simpa using hgen triples [] hnd hmem_triples (fun _ _ h ↦ absurd h List.not_mem_nil)

/-- Level-`k` AMO unit-propagation property holds directly from `allCookPairClauses k`. -/
theorem hasLevelAMOProp_of_cookPairClauses {F : CNF PHPVar} {k : ℕ}
    (hpair : ∀ c ∈ allCookPairClauses k, c ∈ F) :
    HasLevelAMOProp F k := by
  intro φ hFφ hno h hh a ha b hb hab ha_tr
  have hmem : ∀ p q, p < q → q ≤ k → [(.x k p h, false), (.x k q h, false)] ∈ φ := by
    intro p q hpq hqk
    refine hFφ _ (hpair _ ?_)
    refine List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh,
      List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
          decide_eq_true hpq⟩, by simp [cookPairClauses]⟩⟩⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact mem_unitTrail_of_pair_left (hmem a b hlt hb) ha_tr hno
  · exact mem_unitTrail_of_pair_right (hmem b a hgt ha) ha_tr hno

/-! ### Full Iteration Validity and Main Theorem (`main.tex:776-815`) -/

private theorem allVarsGe_allCookPairClauses (k : ℕ) : AllVarsGe (allCookPairClauses k) k := by
  intro c hc l hl
  obtain ⟨h, -, p, -, q, -, hcp⟩ := by simpa [allCookPairClauses] using hc
  simp only [cookPairClauses, List.mem_cons, List.not_mem_nil, or_false] at hcp
  rcases hcp with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  · rcases hl with rfl | rfl | rfl <;> simp
  · rcases hl with rfl | rfl <;> simp

private theorem allVarsGe_cookIterClauses (k : ℕ) : AllVarsGe (cookIterClauses k) k :=
  allVarsGe_append
    (allVarsGe_append (allVarsGe_allBaseDefClausesFull k) (allVarsGe_allCookPairClauses k))
    (allVarsGe_allLevelPigeonClauses k)

private theorem nil_notMem_cookIterClauses {k : ℕ} (hk : 1 ≤ k) : [] ∉ cookIterClauses k := by
  intro hnil
  simp only [cookIterClauses, List.mem_append] at hnil
  rcases hnil with (h1 | h2) | h3
  · exact nil_notMem_allBaseDefClausesFull k h1
  · obtain ⟨h, -, p, -, q, -, hc⟩ := by simpa [allCookPairClauses] using h2
    simp [cookPairClauses] at hc
  · obtain ⟨p, -, heq⟩ := List.mem_map.mp h3
    have hlen := congrArg List.length heq
    rw [length_levelPigeonClause] at hlen
    simp at hlen
    omega

/-- A single iteration `cookIterClauses k` (`k ≥ 1`) of Cook's DRAT proof is valid. -/
theorem validDRATSteps_cookIterClauses {F : CNF PHPVar} {k : ℕ} (hk : 1 ≤ k)
    (hF : AllVarsAbove F k)
    (hamo : HasLevelAMOProp F (k + 1))
    (hpig : ∀ q ≤ k + 1, levelPigeonClause (k + 1) q ∈ F) :
    ValidDRATSteps F (dratAddClauses (cookIterClauses k)) := by
  have hsplit : dratAddClauses (cookIterClauses k) =
      dratAddClauses (allBaseDefClausesFull k) ++
      dratAddClauses (allCookPairClauses k) ++
      dratAddClauses (allLevelPigeonClauses k) := by
    simp [cookIterClauses]
  rw [hsplit]
  have hp1 : ValidDRATSteps F (dratAddClauses (allBaseDefClausesFull k)) :=
    validDRATSteps_allBaseDefClausesFull hF
  have hp2 : ValidDRATSteps (F ++ allBaseDefClausesFull k)
      (dratAddClauses (allCookPairClauses k)) :=
    validDRATSteps_allCookPairClauses hF hamo
  have hp3 : ValidDRATSteps (F ++ allBaseDefClausesFull k ++ allCookPairClauses k)
      (dratAddClauses (allLevelPigeonClauses k)) := by
    refine validDRATSteps_allLevelPigeonClauses hk
      (hamo.mono fun d hd ↦ List.mem_append_left _ (List.mem_append_left _ hd))
      (fun q hq ↦ List.mem_append_left _ (List.mem_append_left _ (hpig q hq)))
      (fun p hp h hh ↦ List.mem_append_left _ (List.mem_append_right _
        (mem_allBaseDefClausesFull_pos1 hp hh)))
      (fun p hp h hh ↦ List.mem_append_left _ (List.mem_append_right _
        (mem_allBaseDefClausesFull_pos2 hp hh)))
      fun p _ hmem ↦ ?_
    have hall_pos : ∀ l ∈ levelPigeonClause k p, l.2 = true := fun l hl ↦ by
      obtain ⟨_, -, rfl⟩ := mem_levelPigeonClause_iff.mp hl; rfl
    have hmem0 : (.x k p 0, true) ∈ levelPigeonClause k p :=
      mem_levelPigeonClause_iff.mpr ⟨0, hk, rfl⟩
    simp only [List.mem_append] at hmem
    rcases hmem with (hF0 | hB) | hP
    · have hlt := hF _ hF0 (.x k p 0, true) hmem0
      rw [PHPVar.level_x] at hlt
      omega
    · exact levelPigeonClause_notMem_allBaseDefClausesFull hB
    · obtain ⟨h', -, p', -, q', -, hcp⟩ := by simpa [allCookPairClauses] using hP
      simp only [cookPairClauses, List.mem_cons, List.not_mem_nil, or_false] at hcp
      rcases hcp with h1 | h2
      · have := hall_pos (.x k p' h', false) (h1 ▸ by simp); simp at this
      · have := hall_pos (.x k p' h', false) (h2 ▸ by simp); simp at this
  refine validDRATSteps_append (validDRATSteps_append hp1 ?_) ?_
  · rw [foldl_apply_dratAddClauses]; exact hp2
  · rw [List.foldl_append, foldl_apply_dratAddClauses, foldl_apply_dratAddClauses]; exact hp3

/-- **Validity of Cook's DRAT proof** (Sections 2.3 and 5.2 of `arXiv:2207.11284`): for every
`n ≥ 1`, `cookDRATProof n` is a valid DRAT refutation of `phpCNF n`. -/
theorem cookDRATProof_valid {n : ℕ} (hn : 1 ≤ n) :
    IsDRATRefutation (phpCNF n) (cookDRATProof n) := by
  have hind : ∀ (m : ℕ), 1 ≤ m → ∀ (F : CNF PHPVar),
      AllVarsGe F m →
      HasLevelAMOProp F m →
      (∀ q ≤ m, levelPigeonClause m q ∈ F) →
      [] ∉ F →
      ValidDRATSteps F (dratAddClauses ((iterLevels m).flatMap cookIterClauses ++ [[]])) := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ F hge hamo hpig hnil
      cases m with
      | zero =>
        simp only [Nat.zero_add, iterLevels_one, List.flatMap_nil, List.nil_append,
          dratAddClauses_singleton]
        exact ⟨⟨hnil, Or.inl (isRUP_nil_of_level1 hamo (hpig 0 (by omega)) (hpig 1 le_rfl))⟩,
          trivial⟩
      | succ k =>
        rw [iterLevels_succ (k + 1) (by omega), List.flatMap_cons, List.append_assoc,
          dratAddClauses_append]
        have hiter := validDRATSteps_cookIterClauses (k := k + 1) (by omega)
          (allVarsAbove_of_allVarsGe hge) hamo hpig
        refine validDRATSteps_append hiter ?_
        rw [foldl_apply_dratAddClauses]
        refine ih (by omega) (F ++ cookIterClauses (k + 1)) ?_ ?_ ?_ ?_
        · exact allVarsGe_append
            (fun c hc l hl ↦ le_trans (Nat.le_succ _) (hge c hc l hl))
            (allVarsGe_cookIterClauses (k + 1))
        · refine hasLevelAMOProp_of_cookPairClauses fun c hc ↦
            List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hc))
        · intro q hq
          exact List.mem_append_right _ (List.mem_append_right _ (mem_allLevelPigeonClauses hq))
        · intro hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hnil h1
          · exact nil_notMem_cookIterClauses (by omega) h2
  refine ⟨hind n hn (phpCNF n) (allVarsGe_phpCNF n) (hasLevelAMOProp_phpCNF n)
    (fun _ hq ↦ mem_phpCNF_levelPigeonClause hq) (nil_notMem_phpCNF hn), ?_⟩
  exact getLast?_dratAddClauses_append_nil _

/-- Unsatisfiability of `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n` derived via Cook's DRAT proof. -/
theorem not_satisfiable_pigeonhole_via_cookDRAT {n : ℕ} (hn : 1 ≤ n) :
    ¬ (CNF.pigeonhole (n + 1) n).Satisfiable := by
  rw [← satisfiable_phpCNF_iff]
  exact not_satisfiable_of_isDRATRefutation (cookDRATProof_valid hn)

/-! ### Exact Per-Iteration Length Lemmas for Cook's Proof (`main.tex:785-808`) -/

private theorem sum_map_const_cook {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem length_filter_range_gt_cook (m a : ℕ) :
    ((List.range m).filter (a < ·)).length = m - (a + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    simp only [List.filter_cons, List.filter_nil]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      simp; omega
    · simp only [decide_eq_true_eq] at h
      simp; omega

private theorem sum_range_sub_double_cook (m : ℕ) :
    ((List.range m).map fun p ↦ (m - (p + 1)) * 2).sum = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmap : (List.range (m + 1)).map (fun p ↦ (m + 1 - (p + 1)) * 2) =
        (m * 2) :: (List.range m).map (fun p ↦ (m - (p + 1)) * 2) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_sub_cancel, List.cons.injEq, true_and]
      refine List.map_congr_left fun x _ ↦ ?_
      simp only [Function.comp_apply]
      omega
    rw [hmap, List.sum_cons, ih, Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Exact count of Cook's pairwise clauses at level `k`: `(k + 1) k²` (`main.tex:793`). -/
theorem length_allCookPairClauses (k : ℕ) :
    (allCookPairClauses k).length = (k + 1) * k ^ 2 := by
  simp only [allCookPairClauses, List.length_flatMap]
  have hinner : ∀ h : ℕ, ((List.range (k + 1)).map fun p ↦
      (((List.range (k + 1)).filter (p < ·)).map fun q ↦ (cookPairClauses k p q h).length).sum).sum
      = (k + 1) * k := by
    intro h
    have h1 : ∀ p : ℕ, (((List.range (k + 1)).filter (p < ·)).map fun q ↦
        (cookPairClauses k p q h).length).sum = (k + 1 - (p + 1)) * 2 := by
      intro p
      have : (((List.range (k + 1)).filter (p < ·)).map fun q ↦
          (cookPairClauses k p q h).length) =
          ((List.range (k + 1)).filter (p < ·)).map fun _ ↦ 2 := rfl
      rw [this, sum_map_const_cook, length_filter_range_gt_cook]
    have h2 : ((List.range (k + 1)).map fun p ↦
        (((List.range (k + 1)).filter (p < ·)).map fun q ↦
          (cookPairClauses k p q h).length).sum) =
        (List.range (k + 1)).map fun p ↦ (k + 1 - (p + 1)) * 2 :=
      List.map_congr_left fun p _ ↦ h1 p
    rw [h2, sum_range_sub_double_cook (k + 1), Nat.add_sub_cancel]
  have houter : ((List.range k).map fun h ↦
      ((List.range (k + 1)).map fun p ↦
        (((List.range (k + 1)).filter (p < ·)).map fun q ↦
          (cookPairClauses k p q h).length).sum).sum) =
      (List.range k).map fun _ ↦ (k + 1) * k :=
    List.map_congr_left fun h _ ↦ hinner h
  rw [houter, sum_map_const_cook, List.length_range]
  ring

/-- Exact clause count of iteration `k` of Cook's proof: `k³ + 5k² + 5k + 1`
(`main.tex:802-803`). -/
theorem length_cookIterClauses (k : ℕ) :
    (cookIterClauses k).length = k ^ 3 + 5 * k ^ 2 + 5 * k + 1 := by
  simp only [cookIterClauses, List.length_append, length_allBaseDefClausesFull,
    length_allCookPairClauses, length_allLevelPigeonClauses]
  ring

/-- Exact length of `cookDRATProof 1` (only the final empty clause). -/
theorem cookDRATProof_length_one : dratProofLength (cookDRATProof 1) = 1 := by
  decide

/-- Recurrence for the length of `cookDRATProof (m + 1)`. -/
theorem cookDRATProof_length_succ {m : ℕ} (hm : 1 ≤ m) :
    dratProofLength (cookDRATProof (m + 1)) =
      (cookIterClauses m).length + dratProofLength (cookDRATProof m) := by
  simp only [cookDRATProof, dratProofLength_dratAddClauses, iterLevels_succ m hm,
    List.flatMap_cons, List.length_append, List.length_singleton]
  omega

end Papers.arxiv_2207_11284
