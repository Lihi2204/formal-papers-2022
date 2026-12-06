/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srečko Brlek, Shuo Li, "On the number of
   squares in a finite word", arXiv:2204.10204v2, https://arxiv.org/abs/2204.10204, DOI:
   https://doi.org/10.5070/c65165014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10204.Defs
public import Papers.arxiv_2204_10204.SmallCircuits

/-!
# Maximal Edges, Circuit Arrangement Order, Independence, and Small-Circuit Bounds

Formalizes the second part of Section 3 (`Rauzy graph and small circuits`) of S. Brlek and S. Li,
*"On the number of squares in a finite word"* (`arXiv:2204.10204v2`,
`number-of-squares-2.tex:89-196`): circuit indicator `1`-chains,
lexicographically maximal edges of small circuits (Lemma 7), the Circuit
Arrangement Order $\prec_{\mathrm{CAO}}$ and linear independence of small circuits
(Lemma 8), the per-order complexity bound $sc_r \le C_w(r+1) - C_w(r) + 1$
(Lemma 10), and the global telescoping bound $sc(w) \le |w| - |\mathrm{Alph}(w)|$
(Lemma 11) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_10204.rauzyCircuitChain`,
  `Papers.arxiv_2204_10204.rauzyCircuitChain_eq_walkChain`,
  `Papers.arxiv_2204_10204.rauzyCircuitChain_real_eq_unsignedCycleVector`
* `Papers.arxiv_2204_10204.IsMaxLexEdge`, `Papers.arxiv_2204_10204.rauzyMaxEdge`,
  `Papers.arxiv_2204_10204.small_circuit_existsUnique_max_edge`,
  `Papers.arxiv_2204_10204.isRotated_of_rauzyMaxEdge_rauzySmallCircuit_eq`,
  `Papers.arxiv_2204_10204.small_circuit_max_edge_injective`
* `Papers.arxiv_2204_10204.rauzySmallCircuitSet`,
  `Papers.arxiv_2204_10204.rauzySmallCircuitCount`,
  `Papers.arxiv_2204_10204.RauzyCircuitOrder`,
  `Papers.arxiv_2204_10204.isWellOrder_rauzyCircuitOrder`,
  `Papers.arxiv_2204_10204.linearIndependent_rauzyCircuitChain`,
  `Papers.arxiv_2204_10204.small_circuits_independent_walkChain`,
  `Papers.arxiv_2204_10204.small_circuits_independent`
* `Papers.arxiv_2204_10204.rauzySmallCircuitCount_le_wordComplexity_int`,
  `Papers.arxiv_2204_10204.rauzySmallCircuitCount_le_wordComplexity`,
  `Papers.arxiv_2204_10204.rauzyTotalSmallCircuits`,
  `Papers.arxiv_2204_10204.rauzyTotalSmallCircuits_ncard_le`,
  `Papers.arxiv_2204_10204.rauzyTotalSmallCircuits_ncard_le_int`

## Source correspondence

* `number-of-squares-2.tex:89-103` — `IsMaxLexEdge`, `rauzyMaxEdge`,
  `small_circuit_existsUnique_max_edge`, `isRotated_of_rauzyMaxEdge_rauzySmallCircuit_eq`,
  `eq_of_isRauzySmallCircuit_of_rauzyMaxEdge_eq`, `small_circuit_max_edge_injective`.
* `number-of-squares-2.tex:105-114` — `RauzyCircuitOrder`,
  `isStrictTotalOrder_rauzyCircuitOrder`, `wellFounded_rauzyCircuitOrder`,
  `isWellOrder_rauzyCircuitOrder`, `linearIndependent_rauzyCircuitChain`,
  `linearIndependent_rauzyCircuitChain_real`, `small_circuits_independent_walkChain`,
  `small_circuits_independent`.
* `number-of-squares-2.tex:173-180` —
  `rauzySmallCircuitCount_le_cyclomaticNumber`, `rauzySmallCircuitCount_le_subwordComplexity`,
  `rauzySmallCircuitCount_le_wordComplexity_int`, `rauzySmallCircuitCount_le_wordComplexity`.
* `number-of-squares-2.tex:182-196` — `rauzyTotalSmallCircuits`,
  `ncard_rauzyTotalSmallCircuits_eq_sum`, `rauzyTotalSmallCircuits_ncard_le`,
  `rauzyTotalSmallCircuits_ncard_le_int`, `rauzyTotalSmallCircuits_ncard_le_card_toFinset`.
-/

public section

namespace Papers.arxiv_2204_10204

open List Set
open scoped Graph

/-! ### 1. Circuit Indicator Chains -/

section CircuitChain

variable {α : Type*}

/-- The `0`/`1`-indicator `1`-chain in `E(w.rauzyGraph r) →₀ R` supported on `E(C)`. -/
noncomputable def rauzyCircuitChain (w : List α) (r : ℕ) (R : Type*) [Ring R]
    (C : Graph (List α) (List α)) : E(w.rauzyGraph r) →₀ R :=
  Finsupp.equivFunOnFinite.symm fun e ↦ @ite R (e.1 ∈ E(C)) (Classical.propDecidable _) 1 0
/-- Unfolding characterization of `rauzyCircuitChain`. -/
theorem rauzyCircuitChain_def (w : List α) (r : ℕ) (R : Type*) [Ring R]
    (C : Graph (List α) (List α)) :
    rauzyCircuitChain w r R C = Finsupp.equivFunOnFinite.symm fun e ↦
      @ite R (e.1 ∈ E(C)) (Classical.propDecidable _) 1 0 := by rfl
/-- Evaluation formula for `rauzyCircuitChain` at an edge `e : E(w.rauzyGraph r)`. -/
@[simp, grind =] theorem rauzyCircuitChain_apply (w : List α) (r : ℕ) (R : Type*) [Ring R]
    (C : Graph (List α) (List α)) (e : E(w.rauzyGraph r)) :
    rauzyCircuitChain w r R C e = @ite R (e.1 ∈ E(C)) (Classical.propDecidable _) 1 0 := by rfl

/-- For any oriented cycle `c` in `w.rauzyGraph r`, `rauzyCircuitChain w r R (walkGraph c)`
equals `(w.rauzyOrientation r).walkChain R c`. -/
theorem rauzyCircuitChain_eq_walkChain {w : List α} {r : ℕ} (R : Type*) [Ring R]
    {u : List α} {c : (w.rauzyGraph r).Walk u u} (hc : c.IsCycle)
    (ho : c.FollowsOrientation (w.rauzyOrientation r)) :
    rauzyCircuitChain w r R ((w.rauzyGraph r).walkGraph c) =
      (w.rauzyOrientation r).walkChain R c := by
  classical
  ext e
  rw [rauzyCircuitChain_apply,
    (w.rauzyOrientation r).walkChain_apply_of_followsOrientation_of_isTrail R ho hc.isTrail]
  by_cases he : e.1 ∈ c.edges <;> simp [he]

/-- Over `ℝ`, evaluating `rauzyCircuitChain` on an oriented cycle `c` agrees with
`unsignedCycleVector (w.rauzyGraph r) c`. -/
theorem rauzyCircuitChain_real_eq_unsignedCycleVector {w : List α} {r : ℕ}
    {u : List α} {c : (w.rauzyGraph r).Walk u u} (hc : c.IsCycle)
    (ho : c.FollowsOrientation (w.rauzyOrientation r)) (e : E(w.rauzyGraph r)) :
    rauzyCircuitChain w r ℝ ((w.rauzyGraph r).walkGraph c) e =
      unsignedCycleVector (w.rauzyGraph r) c e := by
  rw [rauzyCircuitChain_eq_walkChain ℝ hc ho, walkChain_eq_unsignedCycleVector _ ho]

end CircuitChain

/-! ### 2. Maximal Edges and Distinctness across Small Circuits -/

section MaximalEdge

variable {α : Type*}

/-- Predicate asserting that `e` is the lexicographically greatest edge in `C`. -/
def IsMaxLexEdge [LinearOrder α] (C : Graph (List α) (List α)) (e : List α) : Prop :=
  e ∈ E(C) ∧ ∀ e' ∈ E(C), e' ≤ e
/-- Unfolding characterization of `IsMaxLexEdge`. -/
theorem isMaxLexEdge_def [LinearOrder α] (C : Graph (List α) (List α)) (e : List α) :
    IsMaxLexEdge C e ↔ e ∈ E(C) ∧ ∀ e' ∈ E(C), e' ≤ e := by rfl
/-- Characterization of `IsMaxLexEdge`. -/
@[simp, grind =] theorem isMaxLexEdge_iff [LinearOrder α] (C : Graph (List α) (List α))
    (e : List α) : IsMaxLexEdge C e ↔ e ∈ E(C) ∧ ∀ e' ∈ E(C), e' ≤ e := by rfl

/-- Every graph with a finite nonempty edge set has a unique lexicographically maximal edge. -/
theorem existsUnique_isMaxLexEdge [LinearOrder α] {C : Graph (List α) (List α)}
    (hfin : E(C).Finite) (hne : E(C).Nonempty) : ∃! e : List α, IsMaxLexEdge C e := by
  let S := hfin.toFinset
  have hSne : S.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr hne
  refine ⟨S.max' hSne, ⟨(Set.Finite.mem_toFinset hfin).mp (Finset.max'_mem S hSne),
    fun e' he' ↦ Finset.le_max' S e' ((Set.Finite.mem_toFinset hfin).mpr he')⟩, fun e he ↦ ?_⟩
  exact le_antisymm (Finset.le_max' S e ((Set.Finite.mem_toFinset hfin).mpr he.1))
    (he.2 _ ((Set.Finite.mem_toFinset hfin).mp (Finset.max'_mem S hSne)))

/-- The lexicographically greatest edge of `C` (`[]` if `E(C)` is infinite or empty). -/
noncomputable def rauzyMaxEdge [LinearOrder α] (C : Graph (List α) (List α)) : List α :=
  @dite (List α) (E(C).Finite ∧ E(C).Nonempty) (Classical.propDecidable _)
    (fun h ↦ h.1.toFinset.max' ((Set.Finite.toFinset_nonempty h.1).mpr h.2)) (fun _ ↦ [])
/-- Unfolding characterization of `rauzyMaxEdge`. -/
theorem rauzyMaxEdge_def [LinearOrder α] (C : Graph (List α) (List α)) :
    rauzyMaxEdge C = @dite (List α) (E(C).Finite ∧ E(C).Nonempty) (Classical.propDecidable _)
      (fun h ↦ h.1.toFinset.max' ((Set.Finite.toFinset_nonempty h.1).mpr h.2))
      (fun _ ↦ []) := by rfl

/-- Specification of `rauzyMaxEdge` whenever `E(C)` is finite and nonempty. -/
theorem rauzyMaxEdge_spec [LinearOrder α] {C : Graph (List α) (List α)}
    (hfin : E(C).Finite) (hne : E(C).Nonempty) : IsMaxLexEdge C (rauzyMaxEdge C) := by
  simp only [rauzyMaxEdge_def, hfin, hne, and_self, ↓reduceDIte]
  exact ⟨(Set.Finite.mem_toFinset hfin).mp (Finset.max'_mem _ _),
    fun e' he' ↦ Finset.le_max' _ e' ((Set.Finite.mem_toFinset hfin).mpr he')⟩
/-- Membership `rauzyMaxEdge C ∈ E(C)` when `E(C)` is finite and nonempty. -/
theorem rauzyMaxEdge_mem [LinearOrder α] {C : Graph (List α) (List α)}
    (hfin : E(C).Finite) (hne : E(C).Nonempty) : rauzyMaxEdge C ∈ E(C) :=
  (rauzyMaxEdge_spec hfin hne).1
/-- Every edge of `C` is lexicographically at most `rauzyMaxEdge C`. -/
theorem le_rauzyMaxEdge [LinearOrder α] {C : Graph (List α) (List α)}
    (hfin : E(C).Finite) (hne : E(C).Nonempty) {e : List α} (he : e ∈ E(C)) :
    e ≤ rauzyMaxEdge C := (rauzyMaxEdge_spec hfin hne).2 e he
/-- Uniqueness characterization `rauzyMaxEdge C = e ↔ IsMaxLexEdge C e`. -/
theorem rauzyMaxEdge_eq_iff [LinearOrder α] {C : Graph (List α) (List α)}
    (hfin : E(C).Finite) (hne : E(C).Nonempty) {e : List α} :
    rauzyMaxEdge C = e ↔ IsMaxLexEdge C e :=
  ⟨fun h ↦ h ▸ rauzyMaxEdge_spec hfin hne, fun he ↦
    (existsUnique_isMaxLexEdge hfin hne).unique (rauzyMaxEdge_spec hfin hne) he⟩

/-- Every small circuit `C` in `w.rauzyGraph r` contains a unique lexicographically maximal edge. -/
theorem small_circuit_existsUnique_max_edge [LinearOrder α] {w : List α} {r : ℕ}
    {C : Graph (List α) (List α)} (hC : IsRauzySmallCircuit w r C) :
    ∃! e : List α, IsMaxLexEdge C e :=
  existsUnique_isMaxLexEdge hC.isRauzyDirectedCircuit.finite_edgeSet
    hC.isRauzyDirectedCircuit.edgeSet_nonempty

private lemma list_lt_iff_lex [LinearOrder α] {a b : List α} :
    a < b ↔ List.Lex (· < ·) a b := Iff.rfl

private lemma rotate_wordPow_eq (u : List α) (j d : ℕ) :
    (u.wordPow j).rotate d = (u.rotate d).wordPow j := by
  cases j with
  | zero => simp
  | succ j =>
    rcases eq_or_ne u [] with rfl | hu
    · simp
    · have hu_pos : 0 < u.length := length_pos_of_ne_nil hu
      refine ext_getElem (by simp [length_wordPow]) fun i hi _ ↦ ?_
      have hi2 : i < ((u.rotate d).wordPow (j + 1)).length := by simpa [length_wordPow] using hi
      rw [getElem_rotate, getElem_wordPow, getElem_wordPow hi2]
      simp only [getElem_rotate, length_rotate]; congr 1
      have hmod1 : (i + d) % (u.wordPow (j + 1)).length % u.length = (i + d) % u.length := by
        rw [length_wordPow]; exact Nat.mod_mod_of_dvd (i + d) (dvd_mul_left u.length (j + 1))
      exact hmod1.trans (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] :
        (i % u.length + d) % u.length = (i + d) % u.length).symm

private lemma isMaxLexEdge_rauzySmallCircuit_iff [LinearOrder α] {q : List α}
    (hq : q.IsPrimitive) {r : ℕ} (hr : q.length ≤ r) {e : List α} :
    IsMaxLexEdge (rauzySmallCircuit q r) e ↔
      ∃ p : List α, p ~r q ∧ (∀ p' : List α, p' ~r q → p' ≤ p) ∧ e = p.periodicPrefix (r + 1) := by
  constructor
  · rintro ⟨he, hmax⟩; rw [mem_edgeSet_rauzySmallCircuit_iff hq.ne_nil] at he
    obtain ⟨p, hpq, rfl⟩ := he; refine ⟨p, hpq, fun p' hp'q ↦ ?_, rfl⟩
    have hle := hmax _ ((mem_edgeSet_rauzySmallCircuit_iff hq.ne_nil).mpr ⟨p', hp'q, rfl⟩)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (list_lt_iff_lex.mpr ((lex_periodicPrefix_iff
        (hp'q.perm.length_eq.trans hpq.perm.length_eq.symm)
        (hp'q.perm.length_eq ▸ hr.trans (Nat.le_succ r))).mp (list_lt_iff_lex.mp hlt))).le
    · exact (periodicPrefix_injOn_isRotated hp'q hpq (hr.trans (Nat.le_succ r)) heq).le
  · rintro ⟨p, hpq, hp_max, rfl⟩
    refine ⟨(mem_edgeSet_rauzySmallCircuit_iff hq.ne_nil).mpr ⟨p, hpq, rfl⟩, fun e' he' ↦ ?_⟩
    rw [mem_edgeSet_rauzySmallCircuit_iff hq.ne_nil] at he'; obtain ⟨p', hp'q, rfl⟩ := he'
    rcases lt_or_eq_of_le (hp_max p' hp'q) with hlt | heq
    · exact (list_lt_iff_lex.mpr ((lex_periodicPrefix_iff
        (hp'q.perm.length_eq.trans hpq.perm.length_eq.symm)
        (hp'q.perm.length_eq ▸ hr.trans (Nat.le_succ r))).mpr (list_lt_iff_lex.mp hlt))).le
    · rw [heq]

private lemma finite_rauzySmallCircuit_edgeSet {q : List α} (hq : q.IsPrimitive) {r : ℕ}
    (hr : q.length ≤ r) : E(rauzySmallCircuit q r).Finite :=
  Set.finite_of_ncard_pos ((ncard_edgeSet_rauzySmallCircuit hq hr) ▸ hq.length_pos)
private lemma nonempty_rauzySmallCircuit_edgeSet {q : List α} (hq : q.IsPrimitive) (r : ℕ) :
    E(rauzySmallCircuit q r).Nonempty :=
  ⟨q.periodicPrefix (r + 1), (mem_edgeSet_rauzySmallCircuit_iff hq.ne_nil).mpr
    ⟨q, IsRotated.refl q, rfl⟩⟩

private lemma max_conj_no_same_max_edge [LinearOrder α] {p₀ q₀ : List α}
    (hp₀ : p₀.IsPrimitive) (hq₀ : q₀.IsPrimitive) {r : ℕ}
    (hp_le : p₀.length ≤ r) (hq_le : q₀.length ≤ r)
    (hmax_q : ∀ q' : List α, q' ~r q₀ → q' ≤ q₀)
    (heq : p₀.periodicPrefix (r + 1) = q₀.periodicPrefix (r + 1))
    (hlt_len : (r + 1) / p₀.length * p₀.length < (r + 1) / q₀.length * q₀.length) : False := by
  set i := (r + 1) / p₀.length; set j := (r + 1) / q₀.length
  have hi_pos : 0 < i := Nat.div_pos (hp_le.trans (Nat.le_succ r)) hp₀.length_pos
  have hj_pos : 0 < j := Nat.div_pos (hq_le.trans (Nat.le_succ r)) hq₀.length_pos
  have hp_pref : p₀.wordPow i <+: p₀.periodicPrefix (r + 1) := by
    rw [periodicPrefix_def]; exact prefix_append _ _
  have hq_pref : q₀.wordPow j <+: q₀.periodicPrefix (r + 1) := by
    rw [periodicPrefix_def]; exact prefix_append _ _
  have hlen_pi : (p₀.wordPow i).length = i * p₀.length := length_wordPow p₀ i
  have hlen_qj : (q₀.wordPow j).length = j * q₀.length := length_wordPow q₀ j
  have hlt_pow : (p₀.wordPow i).length < (q₀.wordPow j).length := by
    rw [hlen_pi, hlen_qj]; exact hlt_len
  have hlt_r1_pi1 : r + 1 < (p₀.wordPow i).length + p₀.length := by
    rw [hlen_pi]; have := Nat.lt_div_mul_add hp₀.length_pos (a := r + 1); omega
  rw [heq] at hp_pref
  have hp_pref_q : p₀.wordPow i <+: q₀.wordPow j := by
    obtain ⟨s₁, hs₁⟩ := hp_pref; obtain ⟨s₂, hs₂⟩ := hq_pref
    have h1 := congrArg (List.take (p₀.wordPow i).length) (hs₁.trans hs₂.symm)
    rw [List.take_left, List.take_append_of_le_length hlt_pow.le] at h1
    rw [h1]; exact List.take_prefix _ _
  obtain ⟨p'', hp''_eq⟩ := hp_pref_q
  have hp''_ne : p'' ≠ [] := fun hnil ↦ by
    subst hnil; rw [List.append_nil] at hp''_eq; have := congrArg List.length hp''_eq; omega
  have hp''_pref_p0 : p'' <+: p₀ := by
    have hqj_pref_p : p₀.wordPow i ++ p'' <+: p₀.periodicPrefix (r + 1) := by
      rw [hp''_eq, heq]; exact hq_pref
    have hper_pref_i1 : p₀.periodicPrefix (r + 1) <+: p₀.wordPow i ++ p₀ := by
      have h1 := periodicPrefix_isPrefix_of_le p₀
        (show r + 1 ≤ (i + 1) * p₀.length by rw [Nat.add_mul, Nat.one_mul, ← hlen_pi]; omega)
      rwa [periodicPrefix_mul_length, wordPow_succ'] at h1
    exact (prefix_append_right_inj (p₀.wordPow i)).mp (hqj_pref_p.trans hper_pref_i1)
  have hp''_len_lt : p''.length < p₀.length := by
    have hlt_qj_r1 : (q₀.wordPow j).length ≤ r + 1 :=
      hlen_qj ▸ Nat.div_mul_le_self (r + 1) q₀.length
    have hlen_sum := congrArg List.length hp''_eq; rw [List.length_append] at hlen_sum; omega
  have hp''_pref_pow : p'' <+: p₀.wordPow i := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
    rw [hk', wordPow_succ]; exact hp''_pref_p0.trans (prefix_append p₀ _)
  obtain ⟨s, hs_eq⟩ := hp''_pref_pow
  have hqj_tri : q₀.wordPow j = p'' ++ s ++ p'' := by rw [← hp''_eq, ← hs_eq, List.append_assoc]
  have hmax_pow : ∀ z : List α, z ~r q₀.wordPow j → z ≤ q₀.wordPow j := fun z hz ↦ by
    obtain ⟨d, rfl⟩ := hz.symm; rw [rotate_wordPow_eq]
    rcases lt_or_eq_of_le (hmax_q (q₀.rotate d) (IsRotated.forall q₀ d)) with hlt | heq_q
    · exact (list_lt_iff_lex.mpr ((lex_wordPow_iff (length_rotate q₀ d) hj_pos).mpr
        (list_lt_iff_lex.mp hlt))).le
    · rw [heq_q]
  have hle1 : p'' ++ (p'' ++ s) ≤ p'' ++ s ++ p'' :=
    hqj_tri ▸ hmax_pow _ (hqj_tri ▸ (isRotated_append (l := p'' ++ s) (l' := p'')).symm)
  have hle2 : s ++ (p'' ++ p'') ≤ p'' ++ s ++ p'' := hqj_tri ▸ hmax_pow _
    (by rw [hqj_tri, List.append_assoc, ← List.append_assoc s p'' p'']
        exact isRotated_append (l := s ++ p'') (l' := p''))
  have hcomm_lt : p'' ++ s < s ++ p'' := by
    have hle_ps : p'' ++ s ≤ s ++ p'' := by
      rcases lt_or_eq_of_le hle1 with hlt1 | heq1
      · rw [list_lt_iff_lex, List.append_assoc, lex_append_left_iff, ← list_lt_iff_lex] at hlt1
        exact hlt1.le
      · rw [List.append_assoc] at heq1; exact (List.append_cancel_left heq1).le
    rcases lt_or_eq_of_le hle_ps with hlt_ps | heq_ps
    · exact hlt_ps
    · exfalso
      obtain ⟨a, ha_prim, t₁, t₂, hp''_a, hs_a⟩ :=
        eq_wordPow_of_append_eq_append heq_ps (Or.inl hp''_ne)
      have ht₁_pos : 0 < t₁ := by
        rcases Nat.eq_zero_or_pos t₁ with rfl | hpos
        · simp [hp''_ne] at hp''_a
        · exact hpos
      have hpow_eq : p₀.wordPow i = a.wordPow (t₁ + t₂) := by
        rw [← hs_eq, hp''_a, hs_a, wordPow_add]
      have ha_eq := IsPrimitive.eq_of_wordPow_eq_wordPow hp₀ ha_prim hi_pos (by omega) hpow_eq
      rw [← ha_eq.1] at hp''_a
      have hlen_p'' := congrArg List.length hp''_a; rw [length_wordPow] at hlen_p''
      have := Nat.le_mul_of_pos_left p₀.length ht₁_pos; omega
  exact not_le_of_gt (by
    rw [list_lt_iff_lex, ← List.append_assoc]
    exact (lex_append_right_iff_of_length_eq (by simp [List.length_append, Nat.add_comm]) p'').mpr
      (list_lt_iff_lex.mp hcomm_lt)) hle2

/-- Distinct canonical small circuits at the same order `r` have distinct maximal edges. -/
theorem isRotated_of_rauzyMaxEdge_rauzySmallCircuit_eq [LinearOrder α] {p q : List α}
    (hp : p.IsPrimitive) (hq : q.IsPrimitive) {r : ℕ} (hp_le : p.length ≤ r) (hq_le : q.length ≤ r)
    (heq : rauzyMaxEdge (rauzySmallCircuit p r) = rauzyMaxEdge (rauzySmallCircuit q r)) :
    p ~r q := by
  have hspec_p := rauzyMaxEdge_spec (finite_rauzySmallCircuit_edgeSet hp hp_le)
    (nonempty_rauzySmallCircuit_edgeSet hp r)
  have hspec_q := rauzyMaxEdge_spec (finite_rauzySmallCircuit_edgeSet hq hq_le)
    (nonempty_rauzySmallCircuit_edgeSet hq r)
  rw [heq] at hspec_p
  obtain ⟨p₀, hp₀p, hmax_p, he_p⟩ := (isMaxLexEdge_rauzySmallCircuit_iff hp hp_le).mp hspec_p
  obtain ⟨q₀, hq₀q, hmax_q, he_q⟩ := (isMaxLexEdge_rauzySmallCircuit_iff hq hq_le).mp hspec_q
  have hp₀ : p₀.IsPrimitive := IsPrimitive.isRotated hp hp₀p.symm
  have hq₀ : q₀.IsPrimitive := IsPrimitive.isRotated hq hq₀q.symm
  have hp₀_le : p₀.length ≤ r := hp₀p.perm.length_eq ▸ hp_le
  have hq₀_le : q₀.length ≤ r := hq₀q.perm.length_eq ▸ hq_le
  have he_pq : p₀.periodicPrefix (r + 1) = q₀.periodicPrefix (r + 1) := he_p.symm.trans he_q
  set i := (r + 1) / p₀.length; set j := (r + 1) / q₀.length
  have hi_pos : 0 < i := Nat.div_pos (hp₀_le.trans (Nat.le_succ r)) hp₀.length_pos
  have hj_pos : 0 < j := Nat.div_pos (hq₀_le.trans (Nat.le_succ r)) hq₀.length_pos
  rcases lt_trichotomy (i * p₀.length) (j * q₀.length) with hlt | hlen_eq | hgt
  · exact absurd (max_conj_no_same_max_edge hp₀ hq₀ hp₀_le hq₀_le
      (fun q' hq' ↦ hmax_q q' (hq'.trans hq₀q)) he_pq hlt) id
  · have hpow_eq : p₀.wordPow i = q₀.wordPow j := by
      have hp_pref : p₀.wordPow i <+: p₀.periodicPrefix (r + 1) := by
        rw [periodicPrefix_def]; exact prefix_append _ _
      have hq_pref : q₀.wordPow j <+: q₀.periodicPrefix (r + 1) := by
        rw [periodicPrefix_def]; exact prefix_append _ _
      rw [he_pq] at hp_pref; obtain ⟨s₁, hs₁⟩ := hp_pref; obtain ⟨s₂, hs₂⟩ := hq_pref
      have h1 := congrArg (List.take (p₀.wordPow i).length) (hs₁.trans hs₂.symm)
      rw [List.take_left, length_wordPow, hlen_eq, ← length_wordPow, List.take_left] at h1; exact h1
    exact hp₀p.symm.trans
      ((IsPrimitive.eq_of_wordPow_eq_wordPow hp₀ hq₀ hi_pos hj_pos hpow_eq).1 ▸ hq₀q)
  · exact absurd (max_conj_no_same_max_edge hq₀ hp₀ hq₀_le hp₀_le
      (fun p' hp' ↦ hmax_p p' (hp'.trans hp₀p)) he_pq.symm hgt) id

/-- Two small circuits in `w.rauzyGraph r` with equal maximal edges are equal. -/
theorem eq_of_isRauzySmallCircuit_of_rauzyMaxEdge_eq [LinearOrder α] {w : List α} {r : ℕ}
    {C₁ C₂ : Graph (List α) (List α)} (hC₁ : IsRauzySmallCircuit w r C₁)
    (hC₂ : IsRauzySmallCircuit w r C₂) (heq : rauzyMaxEdge C₁ = rauzyMaxEdge C₂) : C₁ = C₂ := by
  obtain ⟨p, hp, hpr, rfl, _⟩ := existsUnique_isRauzySmallCircuit_param hC₁
  obtain ⟨q, hq, hqr, rfl, _⟩ := existsUnique_isRauzySmallCircuit_param hC₂
  exact rauzySmallCircuit_congr_isRotated
    (isRotated_of_rauzyMaxEdge_rauzySmallCircuit_eq hp hq hpr hqr heq) r

/-- The set of all small circuits in `w.rauzyGraph r`. -/
def rauzySmallCircuitSet (w : List α) (r : ℕ) : Set (Graph (List α) (List α)) :=
  {C : Graph (List α) (List α) | IsRauzySmallCircuit w r C}
/-- Unfolding characterization of `rauzySmallCircuitSet`. -/
theorem rauzySmallCircuitSet_def (w : List α) (r : ℕ) :
    rauzySmallCircuitSet w r = {C : Graph (List α) (List α) | IsRauzySmallCircuit w r C} := by rfl
/-- Membership characterization of `rauzySmallCircuitSet`. -/
@[simp, grind =] theorem mem_rauzySmallCircuitSet {w : List α} {r : ℕ}
    {C : Graph (List α) (List α)} : C ∈ rauzySmallCircuitSet w r ↔ IsRauzySmallCircuit w r C := by
  rfl

/-- Finiteness of `rauzySmallCircuitSet w r` for arbitrary alphabet `α`. -/
theorem finite_rauzySmallCircuitSet (w : List α) (r : ℕ) : (rauzySmallCircuitSet w r).Finite := by
  let f : rauzySmallCircuitSet w r → Set E(w.rauzyGraph r) :=
    fun C ↦ {e : E(w.rauzyGraph r) | e.1 ∈ E(C.1)}
  have hinj : Function.Injective f := fun C₁ C₂ hfeq ↦
    Subtype.ext (C₁.2.isRauzyDirectedCircuit.ext_edgeSet C₂.2.isRauzyDirectedCircuit (by
      ext e; constructor <;> intro he
      · have hm : (⟨e, C₁.2.isRauzyDirectedCircuit.le.edgeSet_mono he⟩ :
          E(w.rauzyGraph r)) ∈ f C₁ := he
        rwa [hfeq] at hm
      · have hm : (⟨e, C₂.2.isRauzyDirectedCircuit.le.edgeSet_mono he⟩ :
          E(w.rauzyGraph r)) ∈ f C₂ := he
        rwa [← hfeq] at hm))
  exact @Set.toFinite _ (rauzySmallCircuitSet w r) (Finite.of_injective f hinj)

/-- Number of small circuits $sc_r$ in `w.rauzyGraph r`. -/
noncomputable def rauzySmallCircuitCount (w : List α) (r : ℕ) : ℕ :=
  Nat.card (rauzySmallCircuitSet w r)
/-- Unfolding characterization of `rauzySmallCircuitCount`. -/
theorem rauzySmallCircuitCount_def (w : List α) (r : ℕ) :
    rauzySmallCircuitCount w r = Nat.card (rauzySmallCircuitSet w r) := by rfl
/-- `rauzySmallCircuitCount w r` equals `(rauzySmallCircuitSet w r).ncard`. -/
theorem rauzySmallCircuitCount_eq_ncard (w : List α) (r : ℕ) :
    rauzySmallCircuitCount w r = (rauzySmallCircuitSet w r).ncard := (Set.ncard_def _).symm

/-- Maximal edges of small circuits in `w.rauzyGraph r` are pairwise distinct. -/
theorem small_circuit_max_edge_injective [LinearOrder α] (w : List α) (r : ℕ) :
    Set.InjOn (rauzyMaxEdge : Graph (List α) (List α) → List α) (rauzySmallCircuitSet w r) :=
  fun _ h₁ _ h₂ heq ↦ eq_of_isRauzySmallCircuit_of_rauzyMaxEdge_eq h₁ h₂ heq

end MaximalEdge

/-! ### 3. Circuit Arrangement Order $\prec_{\mathrm{CAO}}$ and Linear Independence -/

section CAOAndIndependence

variable {α : Type*}

/-- The Circuit Arrangement Order $\prec_{\mathrm{CAO}}$ comparing maximal edges
lexicographically. -/
noncomputable def RauzyCircuitOrder [LinearOrder α] (C₁ C₂ : Graph (List α) (List α)) : Prop :=
  rauzyMaxEdge C₁ < rauzyMaxEdge C₂
/-- Unfolding characterization of `RauzyCircuitOrder`. -/
theorem rauzyCircuitOrder_def [LinearOrder α] (C₁ C₂ : Graph (List α) (List α)) :
    RauzyCircuitOrder C₁ C₂ ↔ rauzyMaxEdge C₁ < rauzyMaxEdge C₂ := by rfl
/-- Characterization of `RauzyCircuitOrder`. -/
@[simp, grind =] theorem rauzyCircuitOrder_iff [LinearOrder α]
    (C₁ C₂ : Graph (List α) (List α)) :
    RauzyCircuitOrder C₁ C₂ ↔ rauzyMaxEdge C₁ < rauzyMaxEdge C₂ := by rfl

/-- If `RauzyCircuitOrder C₁ C₂` for a small circuit `C₁`, then `rauzyMaxEdge C₂ ∉ E(C₁)`. -/
theorem notMem_edgeSet_of_rauzyCircuitOrder [LinearOrder α] {w : List α} {r : ℕ}
    {C₁ C₂ : Graph (List α) (List α)} (hC₁ : IsRauzySmallCircuit w r C₁)
    (hlt : RauzyCircuitOrder C₁ C₂) : rauzyMaxEdge C₂ ∉ E(C₁) := fun hmem ↦
  not_le_of_gt ((rauzyCircuitOrder_iff C₁ C₂).mp hlt)
    (le_rauzyMaxEdge hC₁.isRauzyDirectedCircuit.finite_edgeSet
      hC₁.isRauzyDirectedCircuit.edgeSet_nonempty hmem)

/-- `RauzyCircuitOrder` restricts to a strict total order on `rauzySmallCircuitSet w r`. -/
theorem isStrictTotalOrder_rauzyCircuitOrder [LinearOrder α] (w : List α) (r : ℕ) :
    IsStrictTotalOrder (rauzySmallCircuitSet w r) (fun C₁ C₂ ↦ RauzyCircuitOrder C₁.1 C₂.1) where
  irrefl C h := lt_irrefl _ ((rauzyCircuitOrder_iff C.1 C.1).mp h)
  trans _ _ _ h₁₂ h₂₃ := (rauzyCircuitOrder_iff _ _).mpr
    (lt_trans ((rauzyCircuitOrder_iff _ _).mp h₁₂) ((rauzyCircuitOrder_iff _ _).mp h₂₃))
  trichotomous C₁ C₂ hn₁₂ hn₂₁ := Subtype.ext
    (eq_of_isRauzySmallCircuit_of_rauzyMaxEdge_eq C₁.2 C₂.2 (le_antisymm
      (not_lt.mp fun h ↦ hn₂₁ ((rauzyCircuitOrder_iff _ _).mpr h))
      (not_lt.mp fun h ↦ hn₁₂ ((rauzyCircuitOrder_iff _ _).mpr h))))

/-- `RauzyCircuitOrder` is well-founded on `rauzySmallCircuitSet w r`. -/
theorem wellFounded_rauzyCircuitOrder [LinearOrder α] (w : List α) (r : ℕ) :
    WellFounded (fun C₁ C₂ : rauzySmallCircuitSet w r ↦ RauzyCircuitOrder C₁.1 C₂.1) := by
  have _ : Finite (rauzySmallCircuitSet w r) := finite_rauzySmallCircuitSet w r
  have _ := isStrictTotalOrder_rauzyCircuitOrder w r
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Small circuits in `w.rauzyGraph r` are well-ordered under `RauzyCircuitOrder`. -/
theorem isWellOrder_rauzyCircuitOrder [LinearOrder α] (w : List α) (r : ℕ) :
    IsWellOrder (rauzySmallCircuitSet w r) (fun C₁ C₂ ↦ RauzyCircuitOrder C₁.1 C₂.1) :=
  have _ := isStrictTotalOrder_rauzyCircuitOrder w r
  { wf := wellFounded_rauzyCircuitOrder w r }

/-- Over any linearly ordered alphabet `α` and ring `R`, the indicator chains
`rauzyCircuitChain w r R C.1` of small circuits in `w.rauzyGraph r` are `R`-linearly
independent. -/
theorem linearIndependent_rauzyCircuitChain [LinearOrder α] (w : List α) (r : ℕ)
    (R : Type*) [Ring R] :
    LinearIndependent R fun C : rauzySmallCircuitSet w r ↦ rauzyCircuitChain w r R C.1 := by
  classical
  rw [linearIndependent_iff']; intro s g hsum C' hC's; by_contra hgC'
  let s₀ : Finset (rauzySmallCircuitSet w r) := s.filter fun C ↦ g C ≠ 0
  have hs₀_ne : s₀.Nonempty := ⟨C', Finset.mem_filter.mpr ⟨hC's, hgC'⟩⟩
  let imgs := s₀.image fun C ↦ rauzyMaxEdge C.1
  let m := imgs.max' (hs₀_ne.image _)
  obtain ⟨C₀, hC₀s₀, hC₀m⟩ := Finset.mem_image.mp (Finset.max'_mem imgs (hs₀_ne.image _))
  have hm_eq : m = rauzyMaxEdge C₀.1 := hC₀m.symm
  have hm_mem : m ∈ E(C₀.1) :=
    hm_eq ▸ rauzyMaxEdge_mem C₀.2.isRauzyDirectedCircuit.finite_edgeSet
      C₀.2.isRauzyDirectedCircuit.edgeSet_nonempty
  let e₀ : E(w.rauzyGraph r) := ⟨m, C₀.2.isRauzyDirectedCircuit.le.edgeSet_mono hm_mem⟩
  have hval := congrArg (fun z : E(w.rauzyGraph r) →₀ R ↦ z e₀) hsum
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hval
  have hterm : ∀ C ∈ s, g C * rauzyCircuitChain w r R C.1 e₀ = if C = C₀ then g C₀ else 0 := by
    intro C hCs; rw [rauzyCircuitChain_apply]
    by_cases hCC₀ : C = C₀
    · subst hCC₀; simp [e₀, hm_mem]
    · simp only [hCC₀, ↓reduceIte]
      by_cases hg0 : g C = 0
      · simp [hg0]
      · have hle : rauzyMaxEdge C.1 ≤ m :=
          Finset.le_max' imgs _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hCs, hg0⟩))
        have hne_max : rauzyMaxEdge C.1 ≠ m := fun heqm ↦
          hCC₀ (Subtype.ext (eq_of_isRauzySmallCircuit_of_rauzyMaxEdge_eq C.2 C₀.2
            (heqm.trans hm_eq)))
        have hlt : RauzyCircuitOrder C.1 C₀.1 :=
          (rauzyCircuitOrder_iff C.1 C₀.1).mpr ((lt_of_le_of_ne hle hne_max).trans_eq hm_eq)
        have hnot : m ∉ E(C.1) := hm_eq ▸ notMem_edgeSet_of_rauzyCircuitOrder C.2 hlt
        simp [e₀, hnot]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hval
  simp only [(Finset.mem_filter.mp hC₀s₀).1, ↓reduceIte] at hval
  exact (Finset.mem_filter.mp hC₀s₀).2 hval

/-- Over an arbitrary alphabet `α`, the indicator chains `rauzyCircuitChain w r ℝ C.1` of small
circuits in `w.rauzyGraph r` are `ℝ`-linearly independent. -/
theorem linearIndependent_rauzyCircuitChain_real (w : List α) (r : ℕ) :
    LinearIndependent ℝ fun C : rauzySmallCircuitSet w r ↦ rauzyCircuitChain w r ℝ C.1 := by
  let instLO : LinearOrder α :=
    @linearOrderOfSTO α WellOrderingRel _ (Classical.decRel WellOrderingRel)
  exact @linearIndependent_rauzyCircuitChain α instLO w r ℝ _

/-- For any family of oriented cycles `c C` tracing the small circuits of `w.rauzyGraph r`, both
`(w.rauzyOrientation r).walkChain ℝ (c C)` and `unsignedCycleVector (w.rauzyGraph r) (c C)` are
`ℝ`-linearly independent. -/
theorem small_circuits_independent_walkChain {w : List α} {r : ℕ}
    {u : rauzySmallCircuitSet w r → List α}
    (c : ∀ C : rauzySmallCircuitSet w r, (w.rauzyGraph r).Walk (u C) (u C))
    (hc : ∀ C, (c C).IsCycle)
    (hori : ∀ C, (c C).FollowsOrientation (w.rauzyOrientation r))
    (hwalk : ∀ C, C.1 = (w.rauzyGraph r).walkGraph (c C)) :
    LinearIndependent ℝ (fun C ↦ (w.rauzyOrientation r).walkChain ℝ (c C)) ∧
      LinearIndependent ℝ (fun C ↦ unsignedCycleVector (w.rauzyGraph r) (c C)) := by
  have hchain : LinearIndependent ℝ
      (fun C : rauzySmallCircuitSet w r ↦ (w.rauzyOrientation r).walkChain ℝ (c C)) := by
    have h1 := linearIndependent_rauzyCircuitChain_real w r
    have hfun : (fun C : rauzySmallCircuitSet w r ↦ rauzyCircuitChain w r ℝ C.1) =
        fun C ↦ (w.rauzyOrientation r).walkChain ℝ (c C) :=
      funext fun C ↦ by rw [hwalk C, rauzyCircuitChain_eq_walkChain ℝ (hc C) (hori C)]
    rwa [← hfun]
  let f : (E(w.rauzyGraph r) →₀ ℝ) →ₗ[ℝ] (E(w.rauzyGraph r) → ℝ) :=
    { toFun := fun z e ↦ z e, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hli_fun : LinearIndependent ℝ
      (f ∘ fun C : rauzySmallCircuitSet w r ↦ (w.rauzyOrientation r).walkChain ℝ (c C)) :=
    hchain.map' f (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ DFunLike.coe_injective h)
  have hfun : (f ∘ fun C : rauzySmallCircuitSet w r ↦ (w.rauzyOrientation r).walkChain ℝ (c C)) =
      fun C ↦ unsignedCycleVector (w.rauzyGraph r) (c C) := by
    ext C e; exact walkChain_eq_unsignedCycleVector (w.rauzyOrientation r) (hori C) e
  exact ⟨hchain, hfun ▸ hli_fun⟩

/-- Representative oriented cycles of all small circuits in `w.rauzyGraph r` have `ℝ`-linearly
independent unsigned cycle vectors. -/
theorem small_circuits_independent (w : List α) (r : ℕ) :
    ∃ (u : rauzySmallCircuitSet w r → List α)
      (c : ∀ C : rauzySmallCircuitSet w r, (w.rauzyGraph r).Walk (u C) (u C)),
      (∀ C, (c C).IsCycle ∧ (c C).FollowsOrientation (w.rauzyOrientation r) ∧
        C.1 = (w.rauzyGraph r).walkGraph (c C)) ∧
      LinearIndependent ℝ fun C ↦ unsignedCycleVector (w.rauzyGraph r) (c C) := by
  choose u c hc hori hwalk using fun C : rauzySmallCircuitSet w r ↦
    C.2.isRauzyDirectedCircuit.exists_cycle
  exact ⟨u, c, fun C ↦ ⟨hc C, hori C, hwalk C⟩,
    (small_circuits_independent_walkChain c hc hori hwalk).2⟩

end CAOAndIndependence

/-! ### 4. Per-Order and Global Small-Circuit Bounds -/

section Bounds

variable {α : Type*}

/-- Per-order cyclomatic bound `rauzySmallCircuitCount w r ≤ (w.rauzyGraph r).cyclomaticNumber`. -/
theorem rauzySmallCircuitCount_le_cyclomaticNumber (w : List α) (r : ℕ) :
    rauzySmallCircuitCount w r ≤ (w.rauzyGraph r).cyclomaticNumber := by
  let instLO : LinearOrder α :=
    @linearOrderOfSTO α WellOrderingRel _ (Classical.decRel WellOrderingRel)
  have instFin : Fintype (rauzySmallCircuitSet w r) := (finite_rauzySmallCircuitSet w r).fintype
  choose u c hc hori hwalk using fun C : rauzySmallCircuitSet w r ↦
    C.2.isRauzyDirectedCircuit.exists_cycle
  have hli : LinearIndependent ℚ
      (fun C : rauzySmallCircuitSet w r ↦ (w.rauzyOrientation r).walkChain ℚ (c C)) := by
    have h1 := @linearIndependent_rauzyCircuitChain α instLO w r ℚ _
    have hfun : (fun C : rauzySmallCircuitSet w r ↦ rauzyCircuitChain w r ℚ C.1) =
        fun C ↦ (w.rauzyOrientation r).walkChain ℚ (c C) :=
      funext fun C ↦ by rw [hwalk C, rauzyCircuitChain_eq_walkChain ℚ (hc C) (hori C)]
    rwa [← hfun]
  simpa [rauzySmallCircuitCount_def, Nat.card_eq_fintype_card] using
    (w.rauzyOrientation r).fintype_card_le_cyclomaticNumber_of_linearIndependent_walkChain ℚ c hli

/-- Per-order complexity bound over a decidable alphabet:
`rauzySmallCircuitCount w r ≤ w.subwordComplexity (r + 1) + 1 - w.subwordComplexity r`. -/
theorem rauzySmallCircuitCount_le_subwordComplexity [DecidableEq α] (w : List α) (r : ℕ) :
    rauzySmallCircuitCount w r ≤ w.subwordComplexity (r + 1) + 1 - w.subwordComplexity r := by
  by_cases hr : r ≤ w.length
  · rw [← cyclomaticNumber_rauzyGraph hr]; exact rauzySmallCircuitCount_le_cyclomaticNumber w r
  · have hemp : rauzySmallCircuitSet w r = ∅ := by
      ext C; simp only [mem_rauzySmallCircuitSet, Set.mem_empty_iff_false, iff_false]
      exact not_isRauzySmallCircuit_of_length_le (by omega) C
    rw [rauzySmallCircuitCount_eq_ncard, hemp, Set.ncard_empty]; exact Nat.zero_le _

/-- Per-order integer complexity bound
`(rauzySmallCircuitCount w r : ℤ) ≤ (wordComplexity w (r + 1) : ℤ) - (wordComplexity w r : ℤ) + 1`
over an arbitrary alphabet `α`. -/
theorem rauzySmallCircuitCount_le_wordComplexity_int (w : List α) (r : ℕ) :
    (rauzySmallCircuitCount w r : ℤ) ≤
      (wordComplexity w (r + 1) : ℤ) - (wordComplexity w r : ℤ) + 1 := by
  classical
  have hnat := rauzySmallCircuitCount_le_subwordComplexity w r
  have hstep := wordComplexity_le_succ w r
  rw [← wordComplexity_eq_subwordComplexity w (r + 1),
    ← wordComplexity_eq_subwordComplexity w r] at hnat
  omega

/-- Per-order natural-number complexity bound over an arbitrary alphabet `α`:
`rauzySmallCircuitCount w r ≤ wordComplexity w (r + 1) + 1 - wordComplexity w r`. -/
theorem rauzySmallCircuitCount_le_wordComplexity (w : List α) (r : ℕ) :
    rauzySmallCircuitCount w r ≤ wordComplexity w (r + 1) + 1 - wordComplexity w r := by
  have hz := rauzySmallCircuitCount_le_wordComplexity_int w r; omega

/-- The total set of small circuits across all orders on `rauzyTotalGraph w`. -/
def rauzyTotalSmallCircuits (w : List α) : Set (Graph (List α) (List α)) :=
  ⋃ r : ℕ, rauzySmallCircuitSet w r
/-- Unfolding characterization of `rauzyTotalSmallCircuits`. -/
theorem rauzyTotalSmallCircuits_def (w : List α) :
    rauzyTotalSmallCircuits w = ⋃ r : ℕ, rauzySmallCircuitSet w r := by rfl
/-- Membership characterization of `rauzyTotalSmallCircuits`. -/
@[simp, grind =] theorem mem_rauzyTotalSmallCircuits {w : List α} {C : Graph (List α) (List α)} :
    C ∈ rauzyTotalSmallCircuits w ↔ ∃ r : ℕ, IsRauzySmallCircuit w r C := by
  rw [rauzyTotalSmallCircuits_def, Set.mem_iUnion]; rfl

/-- Small-circuit sets at distinct orders `r₁ ≠ r₂` are disjoint. -/
theorem pairwiseDisjoint_rauzySmallCircuitSet (w : List α) :
    Set.Pairwise (Set.univ : Set ℕ) fun r₁ r₂ ↦
      _root_.Disjoint (rauzySmallCircuitSet w r₁) (rauzySmallCircuitSet w r₂) := by
  intro r₁ _ r₂ _ hne; rw [Set.disjoint_left]; intro C hC₁ hC₂
  rw [mem_rauzySmallCircuitSet] at hC₁ hC₂
  obtain ⟨e, he⟩ := hC₁.isRauzyDirectedCircuit.edgeSet_nonempty
  have he1 := (mem_edgeSet_rauzyGraph.mp (hC₁.isRauzyDirectedCircuit.le.edgeSet_mono he)).2
  have he2 := (mem_edgeSet_rauzyGraph.mp (hC₂.isRauzyDirectedCircuit.le.edgeSet_mono he)).2
  exact hne (by omega)

/-- `rauzyTotalSmallCircuits w` coincides with the union over `r ∈ Finset.Icc 1 w.length`. -/
theorem rauzyTotalSmallCircuits_eq_biUnion_Icc (w : List α) :
    rauzyTotalSmallCircuits w = ⋃ r ∈ Finset.Icc 1 w.length, rauzySmallCircuitSet w r := by
  ext C; simp only [rauzyTotalSmallCircuits_def, Set.mem_iUnion, Finset.mem_Icc, exists_prop,
    mem_rauzySmallCircuitSet]
  refine ⟨fun ⟨r, hC⟩ ↦ ⟨r, ⟨hC.one_le_r, ?_⟩, hC⟩, fun ⟨r, _, hC⟩ ↦ ⟨r, hC⟩⟩
  by_contra hgt; exact not_isRauzySmallCircuit_of_length_le (by omega) C hC

/-- Finiteness of `rauzyTotalSmallCircuits w`. -/
theorem finite_rauzyTotalSmallCircuits (w : List α) : (rauzyTotalSmallCircuits w).Finite := by
  rw [rauzyTotalSmallCircuits_eq_biUnion_Icc]
  exact (Finset.finite_toSet _).biUnion fun r _ ↦ finite_rauzySmallCircuitSet w r

private lemma ncard_biUnion_finset {β γ : Type*} (t : Finset β) (s : β → Set γ)
    (hs : ∀ i ∈ t, (s i).Finite) (hdisj : (t : Set β).PairwiseDisjoint s) :
    (⋃ i ∈ t, s i).ncard = ∑ i ∈ t, (s i).ncard := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hdisj_a : _root_.Disjoint (s a) (⋃ i ∈ t, s i) := by
      simp only [Set.disjoint_iUnion_right]
      exact fun i hi ↦ hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun heq ↦ ha (heq ▸ hi))
    have hfin_a : (s a).Finite := hs a (Finset.mem_insert_self a t)
    have hfin_t : (⋃ i ∈ t, s i).Finite :=
      t.finite_toSet.biUnion fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj_a hfin_a hfin_t, Finset.sum_insert ha,
      ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))]

/-- Exact partition formula summing `rauzySmallCircuitCount w r` over `1 ≤ r ≤ w.length`. -/
theorem ncard_rauzyTotalSmallCircuits_eq_sum (w : List α) :
    (rauzyTotalSmallCircuits w).ncard =
      ∑ r ∈ Finset.Icc 1 w.length, rauzySmallCircuitCount w r := by
  rw [rauzyTotalSmallCircuits_eq_biUnion_Icc, ncard_biUnion_finset (Finset.Icc 1 w.length)
    (rauzySmallCircuitSet w) (fun r _ ↦ finite_rauzySmallCircuitSet w r)
    (fun r₁ _ r₂ _ hne ↦ pairwiseDisjoint_rauzySmallCircuitSet w (Set.mem_univ _)
      (Set.mem_univ _) hne)]
  exact Finset.sum_congr rfl fun r _ ↦ (rauzySmallCircuitCount_eq_ncard w r).symm

private lemma sum_Icc_sub_succ (f : ℕ → ℤ) (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, (f (r + 1) - f r + 1) = f (n + 1) - f 1 + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]; push_cast; ring

/-- Global telescoping bound over an arbitrary alphabet `α`:
`(rauzyTotalSmallCircuits w).ncard ≤ w.length - (wordAlphabet w).ncard`. -/
theorem rauzyTotalSmallCircuits_ncard_le (w : List α) :
    (rauzyTotalSmallCircuits w).ncard ≤ w.length - (wordAlphabet w).ncard := by
  rw [ncard_rauzyTotalSmallCircuits_eq_sum]
  have hcard_le : (wordAlphabet w).ncard ≤ w.length := wordAlphabet_ncard_le_length w
  have hsum_le :
      ((∑ r ∈ Finset.Icc 1 w.length, rauzySmallCircuitCount w r : ℕ) : ℤ) ≤
        ∑ r ∈ Finset.Icc 1 w.length,
          ((wordComplexity w (r + 1) : ℤ) - (wordComplexity w r : ℤ) + 1) := by
    push_cast; exact Finset.sum_le_sum fun r _ ↦ rauzySmallCircuitCount_le_wordComplexity_int w r
  have htele := sum_Icc_sub_succ (fun r ↦ (wordComplexity w r : ℤ)) w.length
  rw [wordComplexity_eq_zero_of_lt (Nat.lt_succ_self w.length),
    wordComplexity_one_eq_ncard_alphabet] at htele
  have hres := hsum_le.trans_eq htele
  omega

/-- Global integer bound
`((rauzyTotalSmallCircuits w).ncard : ℤ) ≤ (w.length : ℤ) - ((wordAlphabet w).ncard : ℤ)`. -/
theorem rauzyTotalSmallCircuits_ncard_le_int (w : List α) :
    ((rauzyTotalSmallCircuits w).ncard : ℤ) ≤ (w.length : ℤ) - ((wordAlphabet w).ncard : ℤ) := by
  have h1 := rauzyTotalSmallCircuits_ncard_le w
  have h2 := wordAlphabet_ncard_le_length w
  omega

/-- Over a decidable alphabet, `(rauzyTotalSmallCircuits w).ncard ≤ w.length - w.toFinset.card`. -/
theorem rauzyTotalSmallCircuits_ncard_le_card_toFinset [DecidableEq α] (w : List α) :
    (rauzyTotalSmallCircuits w).ncard ≤ w.length - w.toFinset.card := by
  rw [← wordAlphabet_ncard_eq_card_toFinset]
  exact rauzyTotalSmallCircuits_ncard_le w

end Bounds

end Papers.arxiv_2204_10204
