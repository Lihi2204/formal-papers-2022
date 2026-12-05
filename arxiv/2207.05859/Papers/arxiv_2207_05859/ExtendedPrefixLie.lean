module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "A note on the Lie complexity and
   beyond", arXiv:2207.05859, https://arxiv.org/abs/2207.05859, DOI:
   https://doi.org/10.1016/j.tcs.2023.114343. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05859.RauzyGraph

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Extended Lie Complexity and Prefix Lie Complexity

Formalization of the `\Gamma_4((abaaabaaaaba)^\omega)` Rauzy example (`Rauzy.tex:46-101`) and
Section `\ref{sec:elc}` ("Extended Lie complexity and prefix Lie complexity",
`quasi-small.tex:1-93`) of Shuo Li, *A note on the Lie complexity and beyond* (`arXiv:2207.05859`),
proved under standard Lean axioms strictly inside `namespace Papers.arxiv_2207_05859`:

1. **Example `\Gamma_4((abaaabaaaaba)^\omega)` (`Rauzy.tex:46-101`)**: exact vertex and edge counts
   `oneSidedComplexity_ex4Word_four` (`= 6`) and `oneSidedComplexity_ex4Word_five` (`= 8`),
   discrepancy witness `ex4_vertex_edge_counts_ne` (`≠ 8`, `≠ 10`), complete circuit classification
   `ex4_circuits_eq`, `quasiSmallComplexity_ex4Word_four` (`= 3`), and tight bound
   `ex4_bound_tight`.
2. **Extended Lie complexity (`quasi-small.tex:1-64`)**: Lemma `bijection`
   (`circuitOfPrim_pred_isQuasiSmall`, `circuitOfPrim_pred_eq_iff`,
   `extLieClassSetEquivQuasiSmall`), Theorem `ELie`
   (`extLieComplexity_le_complexity_sub_add_one`), and the complete Example `v = (aba)^\omega`
   (`lieComplexity_abaWord`, `extLieComplexity_abaWord`,
   `lieComplexity_le_extLieComplexity_abaWord`).
3. **Prefix Lie complexity (`quasi-small.tex:65-93`)**: Theorem `prefix`
   (`prefixLieComplexityFinite_mono`, `prefixLieComplexityFinite_succ_sub_le_one`,
   `prefixLieComplexityFinite_step_bounds`) and Corollary `cor`
   (`diffPrefixLieComplexity_le_one`, `diffPrefixLieComplexity_eq_zero_or_one`).

## Main declarations

* `Papers.arxiv_2207_05859.ex4Base`, `Papers.arxiv_2207_05859.ex4Word`,
  `Papers.arxiv_2207_05859.oneSidedComplexity_ex4Word_four`,
  `Papers.arxiv_2207_05859.oneSidedComplexity_ex4Word_five`,
  `Papers.arxiv_2207_05859.ex4_vertex_edge_counts_ne`,
  `Papers.arxiv_2207_05859.ex4_circuits_eq`,
  `Papers.arxiv_2207_05859.quasiSmallComplexity_ex4Word_four`,
  `Papers.arxiv_2207_05859.ex4_bound_tight`
* `Papers.arxiv_2207_05859.extLieComplexity_zero`,
  `Papers.arxiv_2207_05859.fracPowClass_eq_iff_isConjugate_of_le`,
  `Papers.arxiv_2207_05859.circuitOfPrim_pred_isQuasiSmall`,
  `Papers.arxiv_2207_05859.circuitOfPrim_pred_eq_iff`,
  `Papers.arxiv_2207_05859.extLieClassSetEquivQuasiSmall`,
  `Papers.arxiv_2207_05859.extLieComplexity_le_complexity_sub_add_one`
* `Papers.arxiv_2207_05859.abaBase`, `Papers.arxiv_2207_05859.abaWord`,
  `Papers.arxiv_2207_05859.lieComplexity_abaWord`,
  `Papers.arxiv_2207_05859.extLieComplexity_abaWord`
* `Papers.arxiv_2207_05859.prefixLieComplexityFinite_mono`,
  `Papers.arxiv_2207_05859.prefixLieComplexityFinite_succ_sub_le_one`,
  `Papers.arxiv_2207_05859.prefixLieComplexityFinite_step_bounds`,
  `Papers.arxiv_2207_05859.diffPrefixLieComplexity_le_one`,
  `Papers.arxiv_2207_05859.diffPrefixLieComplexity_eq_zero_or_one`

## Source correspondence

* `Rauzy.tex:46-101`: Example `\Gamma_4((abaaabaaaaba)^\omega)`.
* `quasi-small.tex:1-93`: Theorem `ELie`,
  Example `v = (aba)^\omega`, Lemma `bijection`, Theorem `prefix`, Corollary `cor`.

## Formalization Notes

* In Example `\Gamma_4((abaaabaaaaba)^\omega)` (`Rauzy.tex:46-101`),
  the TikZ diagram draws vertices `abaa`, `baaa` and edges `aabaa`, `abaaa` twice, leading line 100
  to state 8 vertices and 10 edges; actually `C_{u^\omega}(4) = 6` and `C_{u^\omega}(5) = 8`
  (`ex4_vertex_edge_counts_ne`), while `Qs_{u^\omega}(4) = 3 = 8 - 6 + 1` (`ex4_bound_tight`).
-/

public section

namespace Papers.arxiv_2207_05859

open Graph InfiniteWord List

/-! ### 1. Example `\Gamma_4((abaaabaaaaba)^\omega)` (`Rauzy.tex:46-101`) -/

section ExampleGamma4

/-- The base period `u = abaaabaaaaba` (`a = false`, `b = true`). -/
def ex4Base : List Bool :=
  [false, true, false, false, false, true, false, false, false, false, true, false]

/-- The periodic infinite word `u^\omega = (abaaabaaaaba)^\omega`. -/
def ex4Word : ℕ → Bool :=
  List.periodicWord ex4Base (by decide)

private lemma infSlice_ex4Word_mod (i m : ℕ) :
    infSlice ex4Word i m = infSlice ex4Word (i % 12) m := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [getElem_infSlice, ex4Word, List.periodicWord_def]
  congr 1
  change (i + j) % 12 = (i % 12 + j) % 12
  rw [Nat.mod_add_mod]

private lemma mem_oneSidedLanguageOfLength_ex4Word_four_iff {v : List Bool} :
    v ∈ oneSidedLanguageOfLength ex4Word 4 ↔
      v ∈ ({[false, false, false, false], [false, false, false, true],
        [false, false, true, false], [false, true, false, false],
        [true, false, false, false], [true, false, false, true]} : Finset (List Bool)) := by
  rw [mem_oneSidedLanguageOfLength_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ by
    rw [← hi, infSlice_ex4Word_mod i 4]
    have hlt : i % 12 < 12 := Nat.mod_lt i (by decide)
    interval_cases (i % 12) <;> decide, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨6, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨10, by decide⟩

private lemma mem_oneSidedLanguageOfLength_ex4Word_five_iff {e : List Bool} :
    e ∈ oneSidedLanguageOfLength ex4Word 5 ↔
      e ∈ ({[false, false, false, false, true], [false, false, false, true, false],
        [false, false, true, false, false], [false, true, false, false, true],
        [false, true, false, false, false], [true, false, false, false, false],
        [true, false, false, false, true],
        [true, false, false, true, false]} : Finset (List Bool)) := by
  rw [mem_oneSidedLanguageOfLength_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ by
    rw [← hi, infSlice_ex4Word_mod i 5]
    have hlt : i % 12 < 12 := Nat.mod_lt i (by decide)
    interval_cases (i % 12) <;> decide, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨6, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨10, by decide⟩

/-- The exact vertex count `C_{(abaaabaaaaba)^\omega}(4) = 6`. -/
theorem oneSidedComplexity_ex4Word_four : oneSidedComplexity ex4Word 4 = 6 := by
  rw [oneSidedComplexity_def, show oneSidedLanguageOfLength ex4Word 4 =
      (({[false, false, false, false], [false, false, false, true], [false, false, true, false],
        [false, true, false, false], [true, false, false, false],
        [true, false, false, true]} : Finset (List Bool)) : Set (List Bool)) from
    Set.ext fun _ ↦ mem_oneSidedLanguageOfLength_ex4Word_four_iff, Set.ncard_coe_finset]; decide

/-- The exact edge count `C_{(abaaabaaaaba)^\omega}(5) = 8`. -/
theorem oneSidedComplexity_ex4Word_five : oneSidedComplexity ex4Word 5 = 8 := by
  rw [oneSidedComplexity_def, show oneSidedLanguageOfLength ex4Word 5 =
      (({[false, false, false, false, true], [false, false, false, true, false],
        [false, false, true, false, false], [false, true, false, false, true],
        [false, true, false, false, false], [true, false, false, false, false],
        [true, false, false, false, true],
        [true, false, false, true, false]} : Finset (List Bool)) : Set (List Bool)) from
    Set.ext fun _ ↦ mem_oneSidedLanguageOfLength_ex4Word_five_iff, Set.ncard_coe_finset]; decide

/-- Discrepancy witness for `Rauzy.tex:100`: the Rauzy graph `\Gamma_4((abaaabaaaaba)^\omega)` has
`6` vertices and `8` edges rather than the `8` vertices and `10` edges drawn with duplicates. -/
theorem ex4_vertex_edge_counts_ne :
    oneSidedComplexity ex4Word 4 ≠ 8 ∧ oneSidedComplexity ex4Word 5 ≠ 10 := by
  rw [oneSidedComplexity_ex4Word_four, oneSidedComplexity_ex4Word_five]; decide

private lemma ex4_prim_aaaab : IsPrimitive ([false, false, false, false, true] : List Bool) :=
  isPrimitive_iff.2 ⟨by decide, fun d hd hlt ↦ by
    simp only [List.length_cons, List.length_nil] at hlt; interval_cases d <;> decide⟩

private lemma ex4_prim_aaab : IsPrimitive ([false, false, false, true] : List Bool) :=
  isPrimitive_iff.2 ⟨by decide, fun d hd hlt ↦ by
    simp only [List.length_cons, List.length_nil] at hlt; interval_cases d <;> decide⟩

private lemma ex4_prim_aab : IsPrimitive ([false, false, true] : List Bool) :=
  isPrimitive_iff.2 ⟨by decide, fun d hd hlt ↦ by
    simp only [List.length_cons, List.length_nil] at hlt; interval_cases d <;> decide⟩

private lemma ex4_sub_of_rot {p : List Bool} (hp : p ≠ [])
    (hrot : ∀ k < p.length, fracPow (p.rotate k) 5 ∈ oneSidedLanguageOfLength ex4Word 5) :
    fracPowClass p 5 ⊆ oneSidedWordFactors ex4Word := fun _ he ↦ by
  obtain ⟨v, hv, rfl⟩ := (mem_fracPowClass_iff).1 he
  obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hv
  rw [← List.rotate_mod p k]
  exact (mem_oneSidedLanguageOfLength_iff_factors_and_length.1
    (hrot (k % p.length) (Nat.mod_lt k (List.length_pos_of_ne_nil hp)))).1

private lemma ex4_sub_aaaab :
    fracPowClass [false, false, false, false, true] 5 ⊆ oneSidedWordFactors ex4Word :=
  ex4_sub_of_rot (by decide) fun k hk ↦ by
    rw [mem_oneSidedLanguageOfLength_ex4Word_five_iff]
    simp only [List.length_cons, List.length_nil] at hk; interval_cases k <;> simp [fracPow_def]

private lemma ex4_sub_aaab :
    fracPowClass [false, false, false, true] 5 ⊆ oneSidedWordFactors ex4Word :=
  ex4_sub_of_rot (by decide) fun k hk ↦ by
    rw [mem_oneSidedLanguageOfLength_ex4Word_five_iff]
    simp only [List.length_cons, List.length_nil] at hk; interval_cases k <;> simp [fracPow_def]

private lemma ex4_sub_aab :
    fracPowClass [false, false, true] 5 ⊆ oneSidedWordFactors ex4Word :=
  ex4_sub_of_rot (by decide) fun k hk ↦ by
    rw [mem_oneSidedLanguageOfLength_ex4Word_five_iff]
    simp only [List.length_cons, List.length_nil] at hk; interval_cases k <;> simp [fracPow_def]

/-- The primitive (non-small) circuit `C(aaaab, 4)` in `\Gamma_4((abaaabaaaaba)^\omega)`. -/
def ex4CircuitAAAAB : RauzyCircuit ex4Word 4 := circuitOfPrim ex4Word 4
  [false, false, false, false, true] ex4_prim_aaaab (by decide) ex4_sub_aaaab

/-- The small circuit `C(aaab, 4)` in `\Gamma_4((abaaabaaaaba)^\omega)`. -/
def ex4CircuitAAAB : RauzyCircuit ex4Word 4 :=
  circuitOfPrim ex4Word 4 [false, false, false, true] ex4_prim_aaab (by decide) ex4_sub_aaab

/-- The small circuit `C(aab, 4)` in `\Gamma_4((abaaabaaaaba)^\omega)`. -/
def ex4CircuitAAB : RauzyCircuit ex4Word 4 :=
  circuitOfPrim ex4Word 4 [false, false, true] ex4_prim_aab (by decide) ex4_sub_aab

/-- `C(aaab, 4)` is a small circuit (`size = 4 ≤ 4`). -/
theorem ex4CircuitAAAB_isSmall : IsSmallCircuit ex4CircuitAAAB := by
  rw [isSmallCircuit_iff, ex4CircuitAAAB, size_circuitOfPrim]; decide

/-- `C(aab, 4)` is a small circuit (`size = 3 ≤ 4`). -/
theorem ex4CircuitAAB_isSmall : IsSmallCircuit ex4CircuitAAB := by
  rw [isSmallCircuit_iff, ex4CircuitAAB, size_circuitOfPrim]; decide

/-- `C(aaaab, 4)` is not small (`size = 5 > 4`). -/
theorem ex4CircuitAAAAB_not_isSmall : ¬ IsSmallCircuit ex4CircuitAAAAB := by
  rw [isSmallCircuit_iff, ex4CircuitAAAAB, size_circuitOfPrim]; decide

/-- `C(aaaab, 4)` is a primitive circuit. -/
theorem ex4CircuitAAAAB_isPrimitive : IsPrimitiveCircuit ex4CircuitAAAAB := by
  rw [isPrimitiveCircuit_iff, ex4CircuitAAAAB, vertexSet_circuitOfPrim, edgeSet_circuitOfPrim]
  refine ⟨[false, false, false, false, true], ?_, ex4_prim_aaaab, rfl, rfl⟩
  rw [mem_oneSidedLanguageOfLength_ex4Word_five_iff]; decide

private lemma ex4_next_of_mem {e : List Bool} (he : e ∈ oneSidedLanguageOfLength ex4Word 5) :
    (e.take 4 = [false, false, false, false] →
        e = [false, false, false, false, true] ∧ e.drop 1 = [false, false, false, true]) ∧
    (e.take 4 = [false, false, false, true] →
        e = [false, false, false, true, false] ∧ e.drop 1 = [false, false, true, false]) ∧
    (e.take 4 = [false, false, true, false] →
        e = [false, false, true, false, false] ∧ e.drop 1 = [false, true, false, false]) ∧
    (e.take 4 = [true, false, false, true] →
        e = [true, false, false, true, false] ∧ e.drop 1 = [false, false, true, false]) ∧
    (e.take 4 = [false, true, false, false] →
        (e = [false, true, false, false, true] ∧ e.drop 1 = [true, false, false, true]) ∨
        (e = [false, true, false, false, false] ∧ e.drop 1 = [true, false, false, false])) ∧
    (e.take 4 = [true, false, false, false] →
        (e = [true, false, false, false, false] ∧ e.drop 1 = [false, false, false, false]) ∨
        (e = [true, false, false, false, true] ∧ e.drop 1 = [false, false, false, true])) := by
  rw [mem_oneSidedLanguageOfLength_ex4Word_five_iff] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma ex4_circuit_mem_aaba {vs es : List (List Bool)}
    (hC : IsElementaryCircuit ex4Word 4 vs es) : [false, false, true, false] ∈ vs := by
  rw [isElementaryCircuit_iff, isSimpleClosedPath_iff] at hC
  obtain ⟨⟨hvs_ne, hlen_es, _, hvs_mem, hes_mem, hstep_eq⟩, _⟩ := hC
  have hk_pos : 0 < vs.length := List.length_pos_of_ne_nil hvs_ne
  have hstep : ∀ i (hi : i < vs.length), let e := es[i]'(by omega)
      e ∈ oneSidedLanguageOfLength ex4Word 5 ∧ e.take 4 = vs[i]'hi ∧
        e.drop 1 = vs[(i + 1) % vs.length]'(Nat.mod_lt _ hk_pos) := fun i hi ↦
    ⟨hes_mem _ (List.getElem_mem (by omega)),
      (hstep_eq i hi (by omega)).1, (hstep_eq i hi (by omega)).2⟩
  have h_aaab : ∀ i (hi : i < vs.length), vs[i]'hi = [false, false, false, true] →
      [false, false, true, false] ∈ vs := fun i hi h ↦ by
    obtain ⟨he, ht, hd⟩ := hstep i hi
    rw [← ((ex4_next_of_mem he).2.1 (ht.trans h)).2, hd]; exact List.getElem_mem _
  have h_aaaa : ∀ i (hi : i < vs.length), vs[i]'hi = [false, false, false, false] →
      [false, false, true, false] ∈ vs := fun i hi h ↦ by
    obtain ⟨he, ht, hd⟩ := hstep i hi
    exact h_aaab _ (Nat.mod_lt _ hk_pos) (hd.symm.trans ((ex4_next_of_mem he).1 (ht.trans h)).2)
  have h_baaa : ∀ i (hi : i < vs.length), vs[i]'hi = [true, false, false, false] →
      [false, false, true, false] ∈ vs := fun i hi h ↦ by
    obtain ⟨he, ht, hd⟩ := hstep i hi
    rcases (ex4_next_of_mem he).2.2.2.2.2 (ht.trans h) with h1 | h2
    · exact h_aaaa _ (Nat.mod_lt _ hk_pos) (hd.symm.trans h1.2)
    · exact h_aaab _ (Nat.mod_lt _ hk_pos) (hd.symm.trans h2.2)
  have h_baab : ∀ i (hi : i < vs.length), vs[i]'hi = [true, false, false, true] →
      [false, false, true, false] ∈ vs := fun i hi h ↦ by
    obtain ⟨he, ht, hd⟩ := hstep i hi
    rw [← ((ex4_next_of_mem he).2.2.2.1 (ht.trans h)).2, hd]; exact List.getElem_mem _
  have hv0 := mem_oneSidedLanguageOfLength_ex4Word_four_iff.1
    (hvs_mem _ (List.getElem_mem hk_pos))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv0
  rcases hv0 with h | h | h | h | h | h
  · exact h_aaaa 0 hk_pos h
  · exact h_aaab 0 hk_pos h
  · rw [← h]; exact List.getElem_mem _
  · obtain ⟨he, ht, hd⟩ := hstep 0 hk_pos
    rcases (ex4_next_of_mem he).2.2.2.2.1 (ht.trans h) with h1 | h2
    · exact h_baab _ (Nat.mod_lt _ hk_pos) (hd.symm.trans h1.2)
    · exact h_baaa _ (Nat.mod_lt _ hk_pos) (hd.symm.trans h2.2)
  · exact h_baaa 0 hk_pos h
  · exact h_baab 0 hk_pos h

private lemma rauzyCircuit_eq_circuitOfPrim_of_edges {α : Type*} {w : ℕ → α} {l : ℕ}
    {C : RauzyCircuit w l} {vs es : List (List α)}
    (hC : IsElementaryCircuit w l vs es) (hv_set : C.vertexSet = { v | v ∈ vs })
    (he_set : C.edgeSet = { e | e ∈ es }) {i₀ s : ℕ} {p : List α}
    (hp : IsPrimitive p) (hplen : p.length - 1 ≤ l)
    (hsub : fracPowClass p (l + 1) ⊆ oneSidedWordFactors w)
    (hlen : vs.length = p.length)
    (he_step : ∀ (r : ℕ) (_hr : r < p.length) (hlt : (i₀ + r) % vs.length < es.length),
      es[(i₀ + r) % vs.length]'hlt = fracPow (p.rotate (s + r)) (l + 1)) :
    C = circuitOfPrim w l p hp hplen hsub := by
  rw [isElementaryCircuit_iff, isSimpleClosedPath_iff] at hC
  obtain ⟨⟨hvs_ne, hlen_es, _, _, _, hstep_eq⟩, _⟩ := hC
  have hk_pos : 0 < vs.length := List.length_pos_of_ne_nil hvs_ne
  have hp_pos : 0 < p.length := by omega
  have hshift : ∀ a b : ℕ, b < p.length → ∃ r < p.length, (a + r) % p.length = b := fun a b hb ↦ by
    refine ⟨(b + p.length - a % p.length) % p.length, Nat.mod_lt _ hp_pos, ?_⟩
    have h1 : a % p.length < p.length := Nat.mod_lt a hp_pos
    have hsum : a % p.length + (b + p.length - a % p.length) = b + p.length := by omega
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hlist_eq : ∀ {L : List (List α)} {m : ℕ} (hL : L.length = p.length),
      (∀ r < p.length, L[(i₀ + r) % p.length]'(hL.symm ▸ Nat.mod_lt _ hp_pos) =
        fracPow (p.rotate (s + r)) m) →
      { x | x ∈ L } = fracPowClass p m := by
    intro L m hL hget
    ext x; simp only [Set.mem_ofPred_eq, mem_fracPowClass_iff, isConjugate_iff_exists_rotate]
    refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨k, rfl⟩, hx⟩ ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨r, hr, hidx⟩ := hshift i₀ j (by omega)
      exact ⟨p.rotate (s + r), ⟨s + r, rfl⟩, by rw [← hget r hr]; simp only [hidx]⟩
    · obtain ⟨r, hr, hidx⟩ := hshift s (k % p.length) (Nat.mod_lt k hp_pos)
      have hrot : p.rotate (s + r) = p.rotate k := by
        rw [← List.rotate_mod p (s + r), hidx, List.rotate_mod]
      rw [← hx, ← hrot, ← hget r hr]; exact List.getElem_mem _
  refine RauzyCircuit.ext ?_ ?_
  · rw [vertexSet_circuitOfPrim]
    refine hv_set.trans (hlist_eq hlen fun r hr ↦ ?_)
    have hlt_v : (i₀ + r) % vs.length < vs.length := Nat.mod_lt _ hk_pos
    have hlt_e : (i₀ + r) % vs.length < es.length := hlen_es.symm ▸ hlt_v
    have hstep := (hstep_eq _ hlt_v hlt_e).1
    rw [he_step r hr hlt_e, take_fracPow _ (Nat.le_succ l)] at hstep
    simpa only [hlen] using hstep.symm
  · rw [edgeSet_circuitOfPrim]
    refine he_set.trans (hlist_eq (hlen_es.trans hlen) fun r hr ↦ ?_)
    have hlt_e : (i₀ + r) % vs.length < es.length := hlen_es.symm ▸ Nat.mod_lt _ hk_pos
    simpa only [hlen] using he_step r hr hlt_e

/-- Every elementary circuit in `\Gamma_4((abaaabaaaaba)^\omega)` is one of `C(aaaab, 4)`,
`C(aaab, 4)`, or `C(aab, 4)`. -/
theorem ex4_circuits_eq (C : RauzyCircuit ex4Word 4) :
    C = ex4CircuitAAAAB ∨ C = ex4CircuitAAAB ∨ C = ex4CircuitAAB := by
  obtain ⟨vs, es, hC, hv_set, he_set⟩ := C.exists_circuit
  have hC' := hC
  rw [isElementaryCircuit_iff, isSimpleClosedPath_iff] at hC'
  obtain ⟨⟨hvs_ne, hlen_es, _, _, hes_mem, hstep_eq⟩, hvs_nodup⟩ := hC'
  have hk_pos : 0 < vs.length := List.length_pos_of_ne_nil hvs_ne
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := List.getElem_of_mem (ex4_circuit_mem_aaba hC)
  let stepE := fun r : ℕ ↦ es[(i₀ + r) % vs.length]'(hlen_es.symm ▸ Nat.mod_lt _ hk_pos)
  let stepV := fun r : ℕ ↦ vs[(i₀ + r) % vs.length]'(Nat.mod_lt _ hk_pos)
  have hstepV0 : stepV 0 = [false, false, true, false] := by
    simpa [stepV, Nat.mod_eq_of_lt hi₀] using hi₀_eq
  have hlink : ∀ r : ℕ, stepE r ∈ oneSidedLanguageOfLength ex4Word 5 ∧
      (stepE r).take 4 = stepV r ∧ (stepE r).drop 1 = stepV (r + 1) := fun r ↦ by
    have hlt_v : (i₀ + r) % vs.length < vs.length := Nat.mod_lt _ hk_pos
    have hlt_e : (i₀ + r) % vs.length < es.length := hlen_es.symm ▸ hlt_v
    refine ⟨hes_mem _ (List.getElem_mem hlt_e), (hstep_eq _ hlt_v hlt_e).1, ?_⟩
    have hmod : ((i₀ + r) % vs.length + 1) % vs.length = (i₀ + (r + 1)) % vs.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    simpa [stepV, hmod] using (hstep_eq _ hlt_v hlt_e).2
  have hmod_eq_len : ∀ {m : ℕ}, 1 ≤ m →
      (∀ r < m, stepV r ≠ stepV 0 ∨ r = 0) → stepV m = stepV 0 → vs.length = m := by
    intro m hm hne heq
    have h0 : (i₀ + m) % vs.length = i₀ := by
      simpa [Nat.mod_eq_of_lt hi₀] using (List.Nodup.getElem_inj_iff hvs_nodup).1 heq
    have hle : vs.length ≤ m := by
      by_contra hgt
      by_cases hsum : i₀ + m < vs.length
      · rw [Nat.mod_eq_of_lt hsum] at h0; omega
      · have hsub : i₀ + m - vs.length < vs.length := by omega
        rw [show i₀ + m = (i₀ + m - vs.length) + vs.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at h0; omega
    rcases Nat.eq_or_lt_of_le hle with h | hlt
    · exact h
    · have hv_len : stepV vs.length = stepV 0 := by
        simp [stepV, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
      rcases hne vs.length hlt with hne' | h0'
      · exact absurd hv_len hne'
      · omega
  have h0_info := (ex4_next_of_mem (hlink 0).1).2.2.1 ((hlink 0).2.1.trans hstepV0)
  have hE0 := h0_info.1; have hV1 := (hlink 0).2.2.symm.trans h0_info.2
  rcases (ex4_next_of_mem (hlink 1).1).2.2.2.2.1 ((hlink 1).2.1.trans hV1) with h1a | h1b
  · have hE1 := h1a.1; have hV2 := (hlink 1).2.2.symm.trans h1a.2
    have h2_info := (ex4_next_of_mem (hlink 2).1).2.2.2.1 ((hlink 2).2.1.trans hV2)
    have hE2 := h2_info.1; have hV3 := (hlink 2).2.2.symm.trans (h2_info.2.trans hstepV0.symm)
    have hlen : vs.length = 3 := hmod_eq_len (by decide) (fun r hr ↦ by
      interval_cases r
      · exact Or.inr rfl
      · exact Or.inl (by rw [hV1, hstepV0]; decide)
      · exact Or.inl (by rw [hV2, hstepV0]; decide)) hV3
    right; right
    exact rauzyCircuit_eq_circuitOfPrim_of_edges hC hv_set he_set (i₀ := i₀) (s := 0)
      ex4_prim_aab (by decide) ex4_sub_aab hlen fun r hr _ ↦ by
        change stepE r = _; simp only [List.length_cons, List.length_nil] at hr
        interval_cases r <;> simp [hE0, hE1, hE2, fracPow_def]
  · have hE1 := h1b.1; have hV2 := (hlink 1).2.2.symm.trans h1b.2
    rcases (ex4_next_of_mem (hlink 2).1).2.2.2.2.2 ((hlink 2).2.1.trans hV2) with h2a | h2b
    · have hE2 := h2a.1; have hV3 := (hlink 2).2.2.symm.trans h2a.2
      have h3_info := (ex4_next_of_mem (hlink 3).1).1 ((hlink 3).2.1.trans hV3)
      have hE3 := h3_info.1; have hV4 := (hlink 3).2.2.symm.trans h3_info.2
      have h4_info := (ex4_next_of_mem (hlink 4).1).2.1 ((hlink 4).2.1.trans hV4)
      have hE4 := h4_info.1; have hV5 := (hlink 4).2.2.symm.trans (h4_info.2.trans hstepV0.symm)
      have hlen : vs.length = 5 := hmod_eq_len (by decide) (fun r hr ↦ by
        interval_cases r
        · exact Or.inr rfl
        · exact Or.inl (by rw [hV1, hstepV0]; decide)
        · exact Or.inl (by rw [hV2, hstepV0]; decide)
        · exact Or.inl (by rw [hV3, hstepV0]; decide)
        · exact Or.inl (by rw [hV4, hstepV0]; decide)) hV5
      left
      exact rauzyCircuit_eq_circuitOfPrim_of_edges hC hv_set he_set (i₀ := i₀) (s := 2)
        ex4_prim_aaaab (by decide) ex4_sub_aaaab hlen fun r hr _ ↦ by
          change stepE r = _; simp only [List.length_cons, List.length_nil] at hr
          interval_cases r <;> simp [hE0, hE1, hE2, hE3, hE4, fracPow_def]
    · have hE2 := h2b.1; have hV3 := (hlink 2).2.2.symm.trans h2b.2
      have h3_info := (ex4_next_of_mem (hlink 3).1).2.1 ((hlink 3).2.1.trans hV3)
      have hE3 := h3_info.1; have hV4 := (hlink 3).2.2.symm.trans (h3_info.2.trans hstepV0.symm)
      have hlen : vs.length = 4 := hmod_eq_len (by decide) (fun r hr ↦ by
        interval_cases r
        · exact Or.inr rfl
        · exact Or.inl (by rw [hV1, hstepV0]; decide)
        · exact Or.inl (by rw [hV2, hstepV0]; decide)
        · exact Or.inl (by rw [hV3, hstepV0]; decide)) hV4
      right; left
      exact rauzyCircuit_eq_circuitOfPrim_of_edges hC hv_set he_set (i₀ := i₀) (s := 1)
        ex4_prim_aaab (by decide) ex4_sub_aaab hlen fun r hr _ ↦ by
          change stepE r = _; simp only [List.length_cons, List.length_nil] at hr
          interval_cases r <;> simp [hE0, hE1, hE2, hE3, fracPow_def]

/-- The quasi-small complexity of `(abaaabaaaaba)^\omega` at length `4` equals `3`. -/
theorem quasiSmallComplexity_ex4Word_four : quasiSmallComplexity ex4Word 4 = 3 := by
  have hne : ex4CircuitAAAAB ≠ ex4CircuitAAAB ∧ ex4CircuitAAAAB ≠ ex4CircuitAAB ∧
      ex4CircuitAAAB ≠ ex4CircuitAAB := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      have hs := congrArg RauzyCircuit.size h <;>
      simp only [ex4CircuitAAAAB, ex4CircuitAAAB, ex4CircuitAAB, size_circuitOfPrim] at hs <;>
      exact absurd hs (by decide)
  have hset : quasiSmallCircuitSet ex4Word 4 =
      {ex4CircuitAAAAB, ex4CircuitAAAB, ex4CircuitAAB} := by
    ext C
    simp only [mem_quasiSmallCircuitSet_iff, isQuasiSmallCircuit_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun _ ↦ ex4_circuits_eq C, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact Or.inr ex4CircuitAAAAB_isPrimitive
    · exact Or.inl ex4CircuitAAAB_isSmall
    · exact Or.inl ex4CircuitAAB_isSmall
  rw [quasiSmallComplexity_def, hset, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · simp [hne.2.2]
  · simp [hne.1, hne.2.1]

/-- Theorem `bound` is tight on `\Gamma_4((abaaabaaaaba)^\omega)`: `3 = 8 - 6 + 1`. -/
theorem ex4_bound_tight :
    quasiSmallComplexity ex4Word 4 =
      oneSidedComplexity ex4Word 5 - oneSidedComplexity ex4Word 4 + 1 := by
  rw [quasiSmallComplexity_ex4Word_four, oneSidedComplexity_ex4Word_five,
    oneSidedComplexity_ex4Word_four]

end ExampleGamma4

/-! ### 2. Extended Lie Complexity, Lemma `bijection`, Theorem `ELie`, and Example `(aba)^\omega` -/

section ExtendedLie

variable {α : Type*}

/-- At length `0`, `extLieClassSet w 0` is empty because every primitive word is nonempty, so
`extLieComplexity w 0 = 0`. -/
@[simp]
theorem extLieComplexity_zero (w : ℕ → α) : extLieComplexity w 0 = 0 := by
  have hempty : extLieClassSet w 0 = ∅ := by
    ext S
    simp only [mem_extLieClassSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨p, _, hp_prim, hp_le, _, _⟩
    have := List.length_pos_of_ne_nil (isPrimitive_iff.1 hp_prim).1
    omega
  rw [extLieComplexity_def, hempty, Set.ncard_empty]

/-- For primitive words `p` and `q` of lengths `≤ n` (without assuming `p.length = q.length`
upfront), `[p]_n = [q]_n` holds if and only if `p` and `q` are conjugate (`quasi-small.tex:56`). -/
theorem fracPowClass_eq_iff_isConjugate_of_le {p q : List α} {n : ℕ}
    (hp : IsPrimitive p) (hq : IsPrimitive q) (hple : p.length ≤ n) (hqle : q.length ≤ n) :
    fracPowClass p n = fracPowClass q n ↔ IsConjugate p q := by
  refine ⟨fun heq ↦ ?_, fun hconj ↦ fracPowClass_eq_of_isConjugate hconj n⟩
  have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil (isPrimitive_iff.1 hp).1
  have hcard_p : (fracPowClass p n).ncard = p.length := ncard_fracPowClass hp (by omega)
  have hcard_q : (fracPowClass q n).ncard = q.length := ncard_fracPowClass hq (by omega)
  have hlen_eq : p.length = q.length := by rw [← hcard_p, heq, hcard_q]
  exact (fracPowClass_eq_iff hp hq hlen_eq (by omega) (by omega)).1 heq

/-- **Lemma `bijection`, existence part (`quasi-small.tex:49-50`)**: for `1 ≤ n` and any primitive
factor `p` of `w` with `p.length ≤ n` and `[p]_n ⊆ Fac(w)`, `C(p, n - 1)` is a quasi-small circuit
in `\Gamma_{n-1}(w)`. -/
theorem circuitOfPrim_pred_isQuasiSmall {w : ℕ → α} {n : ℕ} (hn : 1 ≤ n) {p : List α}
    (hp : IsPrimitive p) (hlen : p.length ≤ n)
    (hsub : fracPowClass p n ⊆ oneSidedWordFactors w) :
    IsQuasiSmallCircuit (circuitOfPrim w (n - 1) p hp (by omega)
      (by simpa [Nat.sub_add_cancel hn] using hsub)) :=
  isQuasiSmallCircuit_circuitOfPrim hp (by omega) _

/-- **Lemma `bijection`, uniqueness part (`quasi-small.tex:50-51`)**: for `1 ≤ n` and primitive
words `p, q` with `p.length ≤ n`, `q.length ≤ n`, and `[p]_n, [q]_n ⊆ Fac(w)`,
`C(p, n - 1) = C(q, n - 1)` holds if and only if `p` and `q` are conjugate. -/
theorem circuitOfPrim_pred_eq_iff {w : ℕ → α} {n : ℕ} (hn : 1 ≤ n) {p q : List α}
    (hp : IsPrimitive p) (hq : IsPrimitive q) (hple : p.length ≤ n) (hqle : q.length ≤ n)
    (hpsub : fracPowClass p n ⊆ oneSidedWordFactors w)
    (hqsub : fracPowClass q n ⊆ oneSidedWordFactors w) :
    circuitOfPrim w (n - 1) p hp (by omega) (by simpa [Nat.sub_add_cancel hn] using hpsub) =
      circuitOfPrim w (n - 1) q hq (by omega) (by simpa [Nat.sub_add_cancel hn] using hqsub) ↔
      IsConjugate p q :=
  circuitOfPrim_eq_iff hp hq (by omega) (by omega) _ _

/-- **Lemma `bijection` as an explicit bijection (`quasi-small.tex:47-51`)**: `extLieClassSet w n`
bijects onto the corresponding subset of quasi-small circuits in `\Gamma_{n-1}(w)`. -/
noncomputable def extLieClassSetEquivQuasiSmall (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    extLieClassSet w n ≃
      {C : RauzyCircuit w (n - 1) //
        ∃ p ∈ oneSidedWordFactors w, ∃ (hp : IsPrimitive p) (_ : p.length ≤ n)
          (hsub : fracPowClass p n ⊆ oneSidedWordFactors w),
          C = circuitOfPrim w (n - 1) p hp (by omega)
            (by simpa [Nat.sub_add_cancel hn] using hsub)} where
  toFun S := by
    classical
    have hp_spec := S.2.choose_spec
    have hp_le : S.2.choose.length ≤ n := hp_spec.2.2.1
    have hp_sub : fracPowClass S.2.choose n ⊆ oneSidedWordFactors w :=
      hp_spec.2.2.2.1 ▸ hp_spec.2.2.2.2
    exact ⟨circuitOfPrim w (n - 1) S.2.choose hp_spec.2.1 (by omega)
      (by simpa [Nat.sub_add_cancel hn] using hp_sub),
      S.2.choose, hp_spec.1, hp_spec.2.1, hp_le, hp_sub, rfl⟩
  invFun C := by
    classical
    refine ⟨fracPowClass C.2.choose n, ?_⟩
    obtain ⟨hp_prim, hp_le, hsub, _⟩ := C.2.choose_spec.2
    exact ⟨C.2.choose, C.2.choose_spec.1, hp_prim, hp_le, rfl, hsub⟩
  left_inv S := by
    classical
    apply Subtype.ext
    dsimp only
    have hp₁ := S.2.choose_spec
    have hp₁_le : S.2.choose.length ≤ n := hp₁.2.2.1
    have hp₁_sub : fracPowClass S.2.choose n ⊆ oneSidedWordFactors w :=
      hp₁.2.2.2.1 ▸ hp₁.2.2.2.2
    set T : {C : RauzyCircuit w (n - 1) //
        ∃ p ∈ oneSidedWordFactors w, ∃ (hp : IsPrimitive p) (_ : p.length ≤ n)
          (hsub : fracPowClass p n ⊆ oneSidedWordFactors w),
          C = circuitOfPrim w (n - 1) p hp (by omega)
            (by simpa [Nat.sub_add_cancel hn] using hsub)} :=
      ⟨circuitOfPrim w (n - 1) S.2.choose hp₁.2.1 (by omega)
        (by simpa [Nat.sub_add_cancel hn] using hp₁_sub),
        S.2.choose, hp₁.1, hp₁.2.1, hp₁_le, hp₁_sub, rfl⟩
    obtain ⟨hp₂_prim, hp₂_le, hsub₂, hC₂⟩ := T.2.choose_spec.2
    have hconj : IsConjugate T.2.choose S.2.choose :=
      (circuitOfPrim_pred_eq_iff hn hp₂_prim hp₁.2.1 hp₂_le hp₁_le hsub₂ hp₁_sub).1 hC₂.symm
    exact (fracPowClass_eq_of_isConjugate hconj n).trans hp₁.2.2.2.1.symm
  right_inv C := by
    classical
    apply Subtype.ext
    dsimp only
    obtain ⟨hp₁_prim, hp₁_le, hsub₁, hC₁⟩ := C.2.choose_spec.2
    set S : extLieClassSet w n :=
      ⟨fracPowClass C.2.choose n, C.2.choose, C.2.choose_spec.1, hp₁_prim, hp₁_le, rfl, hsub₁⟩
    have hp₂ := S.2.choose_spec
    have hconj : IsConjugate S.2.choose C.2.choose :=
      (fracPowClass_eq_iff_isConjugate_of_le hp₂.2.1 hp₁_prim hp₂.2.2.1 hp₁_le).1
        hp₂.2.2.2.1.symm
    exact ((circuitOfPrim_pred_eq_iff hn hp₂.2.1 hp₁_prim hp₂.2.2.1 hp₁_le
      (hp₂.2.2.2.1 ▸ hp₂.2.2.2.2) hsub₁).2 hconj).trans hC₁.symm

/-- **Theorem `ELie` (`quasi-small.tex:10-13`)**: for every infinite word `w` over a finite
alphabet and every `n ≥ 1`, `eL_w(n) ≤ C_w(n) - C_w(n - 1) + 1`. -/
theorem extLieComplexity_le_complexity_sub_add_one [Finite α] (w : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    extLieComplexity w n ≤ oneSidedComplexity w n - oneSidedComplexity w (n - 1) + 1 := by
  have _ : Finite (RauzyCircuit w (n - 1)) := finite_rauzyCircuit w (n - 1)
  let eqv := extLieClassSetEquivQuasiSmall w hn
  let Target : Set (RauzyCircuit w (n - 1)) :=
    {C | ∃ p ∈ oneSidedWordFactors w, ∃ (hp : IsPrimitive p) (_ : p.length ≤ n)
      (hsub : fracPowClass p n ⊆ oneSidedWordFactors w),
      C = circuitOfPrim w (n - 1) p hp (by omega)
        (by simpa [Nat.sub_add_cancel hn] using hsub)}
  have hsub_qs : Target ⊆ quasiSmallCircuitSet w (n - 1) := by
    rintro C ⟨p, _, hp, hple, hsub, rfl⟩
    rw [mem_quasiSmallCircuitSet_iff]
    exact circuitOfPrim_pred_isQuasiSmall hn hp hple hsub
  have hncard_eq : extLieComplexity w n = Target.ncard := by
    rw [extLieComplexity_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr eqv
  calc extLieComplexity w n
      = Target.ncard := hncard_eq
    _ ≤ quasiSmallComplexity w (n - 1) := by
        rw [quasiSmallComplexity_def]
        exact Set.ncard_le_ncard hsub_qs (Set.toFinite _)
    _ ≤ oneSidedComplexity w ((n - 1) + 1) - oneSidedComplexity w (n - 1) + 1 :=
        quasiSmallComplexity_le_complexity_sub_add_one w (n - 1)
    _ = oneSidedComplexity w n - oneSidedComplexity w (n - 1) + 1 := by
        rw [Nat.sub_add_cancel hn]

/-! #### Example `v = (aba)^\omega` (`quasi-small.tex:15-29`) -/

/-- The base word `aba` (`a = false`, `b = true`). -/
@[expose] def abaBase : List Bool := [false, true, false]

/-- The periodic infinite word `v = (aba)^\omega` (`quasi-small.tex:16`). -/
@[expose] def abaWord : ℕ → Bool := List.periodicWord abaBase (by decide)

/-- `abaBase = [false, true, false]` is primitive. -/
theorem abaBase_isPrimitive : IsPrimitive abaBase :=
  isPrimitive_iff.2 ⟨by decide, fun d hd hlt ↦ by
    simp only [abaBase, List.length_cons, List.length_nil] at hlt
    interval_cases d <;> decide⟩

private lemma infSlice_abaWord_eq_fracPow (i m : ℕ) :
    infSlice abaWord i m = fracPow (abaBase.rotate (i % 3)) m := by
  have hne : abaBase.rotate (i % 3) ≠ [] := by simp [abaBase]
  refine List.ext_getElem (by rw [length_infSlice, length_fracPow hne]) fun j hj _ ↦ ?_
  rw [length_infSlice] at hj
  rw [getElem_infSlice, getElem_fracPow hne hj, List.getElem_rotate]
  simp only [abaWord, List.periodicWord_def, abaBase, List.length_rotate, List.length_cons,
    List.length_nil]
  congr 1
  omega

/-- Every length-`n` factor of `abaWord = (aba)^\omega` lies in `fracPowClass abaBase n` and
conversely. -/
theorem oneSidedLanguageOfLength_abaWord (n : ℕ) :
    oneSidedLanguageOfLength abaWord n = fracPowClass abaBase n := by
  ext u
  rw [mem_oneSidedLanguageOfLength_iff, mem_fracPowClass_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨abaBase.rotate (i % 3), isConjugate_iff_exists_rotate.2 ⟨i % 3, rfl⟩,
      (infSlice_abaWord_eq_fracPow i n).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hv
    refine ⟨k % 3, ?_⟩
    have hlen3 : abaBase.length = 3 := rfl
    rw [infSlice_abaWord_eq_fracPow, Nat.mod_mod, ← hlen3, List.rotate_mod]

private lemma alphabetCard_abaWord : alphabetCard abaWord = 2 := by
  rw [alphabetCard_eq_oneSidedComplexity_one, oneSidedComplexity_def,
    oneSidedLanguageOfLength_abaWord 1]
  have hset : fracPowClass abaBase 1 = ({[false], [true]} : Set (List Bool)) := by
    ext u
    simp only [mem_fracPowClass_iff, isConjugate_iff_exists_rotate, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      have hlen3 : abaBase.length = 3 := rfl
      rw [← List.rotate_mod abaBase k, hlen3]
      set r := k % 3
      have hr : r < 3 := Nat.mod_lt k (by decide)
      interval_cases r <;> decide
    · rintro (rfl | rfl)
      · exact ⟨abaBase.rotate 0, ⟨0, rfl⟩, by decide⟩
      · exact ⟨abaBase.rotate 1, ⟨1, rfl⟩, by decide⟩
  rw [hset, Set.ncard_pair (by decide)]

/-- For `n ≥ 3`, every primitive word `p` of length `≤ n` with `[p]_n ⊆ Fac((aba)^\omega)` has
length `3` and is conjugate to `abaBase`. -/
theorem abaWord_prim_length_eq_three {p : List Bool} {n : ℕ} (hn : 3 ≤ n)
    (hp : IsPrimitive p) (hple : p.length ≤ n)
    (hsub : fracPowClass p n ⊆ oneSidedWordFactors abaWord) :
    p.length = 3 ∧ IsConjugate abaBase p := by
  have hp_ne : p ≠ [] := (isPrimitive_iff.1 hp).1
  have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil hp_ne
  have hlen_aba : abaBase.length = 3 := rfl
  have hsub_n : fracPowClass p n ⊆ fracPowClass abaBase n := by
    rw [← oneSidedLanguageOfLength_abaWord n]
    intro u hu
    exact mem_oneSidedLanguageOfLength_iff_factors_and_length.2
      ⟨hsub hu, length_eq_of_mem_fracPowClass hp_ne hu⟩
  have hle3 : p.length ≤ 3 := by
    have hc1 : (fracPowClass p n).ncard = p.length := ncard_fracPowClass hp (by omega)
    have hc2 : (fracPowClass abaBase n).ncard = 3 :=
      (ncard_fracPowClass abaBase_isPrimitive (by omega)).trans hlen_aba
    rw [← hc1, ← hc2]
    exact Set.ncard_le_ncard hsub_n (fracPowClass_finite abaBase n)
  have hsub3 : fracPowClass p 3 ⊆ fracPowClass abaBase 3 := by
    rw [← oneSidedLanguageOfLength_abaWord 3]
    intro u hu
    have hsub' : fracPowClass p 3 ⊆ oneSidedWordFactors abaWord :=
      fracPowClass_subset_of_le hn hsub fun _ hv _ htv ↦ isInfix_mem_oneSidedWordFactors hv htv
    exact mem_oneSidedLanguageOfLength_iff_factors_and_length.2
      ⟨hsub' hu, length_eq_of_mem_fracPowClass hp_ne hu⟩
  have haba3 : ∀ u ∈ fracPowClass abaBase 3,
      u = [false, true, false] ∨ u = [true, false, false] ∨ u = [false, false, true] := by
    rintro u ⟨_, hv, rfl⟩
    obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hv
    rw [← List.rotate_mod abaBase k, hlen_aba]
    set r := k % 3
    have hr : r < 3 := Nat.mod_lt k (by decide)
    interval_cases r <;> decide
  have hp_not_1 : p.length ≠ 1 := by
    intro h1
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 h1
    have hmem := haba3 (fracPow [b] 3)
      (hsub3 (mem_fracPowClass_iff.2 ⟨[b], isConjugate_refl _, rfl⟩))
    cases b <;> simp [fracPow_def] at hmem
  have hp_not_2 : p.length ≠ 2 := by
    intro h2
    rcases p with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at h2
    · simp at h2
    · by_cases hab : a = b
      · subst hab
        exact (isPrimitive_iff_not_pow.1 hp).2 [a] 2 (by decide) rfl
      · cases a <;> cases b
        · exact hab rfl
        · have hmem := haba3 (fracPow ([false, true].rotate 1) 3)
            (hsub3 (mem_fracPowClass_iff.2 ⟨_, isConjugate_iff_exists_rotate.2 ⟨1, rfl⟩, rfl⟩))
          simp [fracPow_def] at hmem
        · have hmem := haba3 (fracPow [true, false] 3)
            (hsub3 (mem_fracPowClass_iff.2 ⟨_, isConjugate_refl _, rfl⟩))
          simp [fracPow_def] at hmem
        · exact hab rfl
    · simp at h2
  have hp3 : p.length = 3 := by omega
  have hp_mem : p ∈ fracPowClass abaBase 3 := by
    have : fracPow p 3 = p := by rw [← hp3, fracPow_length]
    exact this ▸ hsub3 (mem_fracPowClass_iff.2 ⟨p, isConjugate_refl p, rfl⟩)
  rw [show (3 : ℕ) = abaBase.length from rfl, fracPowClass_self_length (by decide)] at hp_mem
  exact ⟨hp3, hp_mem⟩

private lemma lieAndExt_abaWord_two :
    lieComplexity abaWord 2 = 2 ∧ extLieComplexity abaWord 2 = 2 := by
  have hfac2 : ∀ u : List Bool, u.length = 2 →
      (u ∈ oneSidedWordFactors abaWord ↔
        u = [false, true] ∨ u = [true, false] ∨ u = [false, false]) := fun u hu ↦ by
    rw [show (u ∈ oneSidedWordFactors abaWord) ↔ u ∈ oneSidedLanguageOfLength abaWord 2 from
      ⟨fun h ↦ mem_oneSidedLanguageOfLength_iff_factors_and_length.2 ⟨h, hu⟩,
       fun h ↦ (mem_oneSidedLanguageOfLength_iff_factors_and_length.1 h).1⟩,
      oneSidedLanguageOfLength_abaWord 2, mem_fracPowClass_iff]
    constructor
    · rintro ⟨_, hv, rfl⟩
      obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hv
      have hlen3 : abaBase.length = 3 := rfl
      rw [← List.rotate_mod abaBase k, hlen3]
      set r := k % 3
      have hr : r < 3 := Nat.mod_lt k (by decide)
      interval_cases r <;> decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨abaBase.rotate 0, isConjugate_iff_exists_rotate.2 ⟨0, rfl⟩, by decide⟩
      · exact ⟨abaBase.rotate 1, isConjugate_iff_exists_rotate.2 ⟨1, rfl⟩, by decide⟩
      · exact ⟨abaBase.rotate 2, isConjugate_iff_exists_rotate.2 ⟨2, rfl⟩, by decide⟩
  have hlie_eq : lieClassSet abaWord 2 =
      {conjClass [false, false], conjClass [false, true]} := by
    ext C
    simp only [mem_lieClassSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp_len, rfl, hsub⟩
      rcases p with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · simp at hp_len
      · simp at hp_len
      · cases a <;> cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
        · right; exact conjClass_eq_iff.2 (isConjugate_iff_exists_rotate.2 ⟨1, rfl⟩)
        · exfalso
          have hmem := (hfac2 [true, true] rfl).1 (hsub (self_mem_conjClass _))
          simp at hmem
      · simp at hp_len
    · rintro (rfl | rfl)
      · refine ⟨[false, false], rfl, rfl, fun u hu ↦ ?_⟩
        obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hu
        have hlen2 : ([false, false] : List Bool).length = 2 := rfl
        rw [← List.rotate_mod [false, false] k, hlen2]
        generalize hr_eq : k % 2 = r
        have hr : r < 2 := hr_eq ▸ Nat.mod_lt k (by decide)
        interval_cases r <;> exact (hfac2 _ rfl).2 (by decide)
      · refine ⟨[false, true], rfl, rfl, fun u hu ↦ ?_⟩
        obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hu
        have hlen2 : ([false, true] : List Bool).length = 2 := rfl
        rw [← List.rotate_mod [false, true] k, hlen2]
        generalize hr_eq : k % 2 = r
        have hr : r < 2 := hr_eq ▸ Nat.mod_lt k (by decide)
        interval_cases r <;> exact (hfac2 _ rfl).2 (by decide)
  have hext_eq : extLieClassSet abaWord 2 = lieClassSet abaWord 2 := by
    apply Set.Subset.antisymm _ (fun C hC ↦ by
      rw [lieClassSet_eq_biUnion_prim abaWord (by decide)] at hC
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hC
      obtain ⟨i, ⟨hdvd, _⟩, p, hpf, hpp, rfl, rfl, hsub⟩ := hC
      exact ⟨p, hpf, hpp, Nat.le_of_dvd (by decide) hdvd, rfl, hsub⟩)
    rintro S ⟨p, hp_fac, hp_prim, hp_le, rfl, hsub⟩
    have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil (isPrimitive_iff.1 hp_prim).1
    have hdvd : p.length ∣ 2 := by interval_cases p.length <;> decide
    rw [lieClassSet_eq_biUnion_prim abaWord (by decide)]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨p.length, ⟨hdvd, hp_pos⟩, p, hp_fac, hp_prim, rfl, rfl, hsub⟩
  have hne : conjClass ([false, false] : List Bool) ≠ conjClass [false, true] := fun h ↦ by
    have hconj := conjClass_eq_iff.1 h
    obtain ⟨k, hk⟩ := isConjugate_iff_exists_rotate.1 hconj
    have hlen2 : ([false, false] : List Bool).length = 2 := rfl
    rw [← List.rotate_mod [false, false] k, hlen2] at hk
    generalize hr_eq : k % 2 = r at hk
    have hlt : r < 2 := hr_eq ▸ Nat.mod_lt k (by decide)
    interval_cases r <;> simp at hk
  have hcard : lieComplexity abaWord 2 = 2 := by
    rw [lieComplexity_def, hlie_eq, Set.ncard_pair hne]
  exact ⟨hcard, by rw [extLieComplexity_def, hext_eq, ← lieComplexity_def, hcard]⟩

/-- Complete evaluation of `lieComplexity abaWord n` (`quasi-small.tex:15-29`): `1, 2, 2` for
`n = 0, 1, 2`, and `if 3 ∣ n then 1 else 0` for all `n ≥ 3`. -/
theorem lieComplexity_abaWord (n : ℕ) :
    lieComplexity abaWord n =
      if n = 0 then 1 else if n = 1 ∨ n = 2 then 2 else if 3 ∣ n then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [lieComplexity_one, alphabetCard_abaWord]
    · rcases eq_or_ne n 2 with rfl | hn2
      · simp [lieAndExt_abaWord_two.1]
      · have hn3 : 3 ≤ n := by omega
        simp only [hn0, hn1, hn2, or_self, ↓reduceIte]
        have haba_sub : fracPowClass abaBase n ⊆ oneSidedWordFactors abaWord := by
          intro u hu
          have hmem : u ∈ oneSidedLanguageOfLength abaWord n := by
            rwa [oneSidedLanguageOfLength_abaWord]
          exact (mem_oneSidedLanguageOfLength_iff_factors_and_length.1 hmem).1
        have haba_fac : abaBase ∈ oneSidedWordFactors abaWord :=
          mem_oneSidedWordFactors_iff.2 ⟨0, by decide⟩
        by_cases hdvd : 3 ∣ n
        · rw [ite_eq_left hdvd]
          have hset : lieClassSet abaWord n = {fracPowClass abaBase n} := by
            ext S
            rw [lieClassSet_eq_biUnion_prim abaWord (by omega)]
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Set.mem_singleton_iff]
            constructor
            · rintro ⟨i, ⟨hid, _⟩, p, _, hp_prim, rfl, rfl, hsub⟩
              have ⟨_, hconj⟩ := abaWord_prim_length_eq_three hn3 hp_prim
                (Nat.le_of_dvd (by omega) hid) hsub
              exact fracPowClass_eq_of_isConjugate (isConjugate_symm hconj) n
            · rintro rfl
              exact ⟨3, ⟨hdvd, by decide⟩, abaBase, haba_fac, abaBase_isPrimitive, rfl, rfl,
                haba_sub⟩
          rw [lieComplexity_def, hset, Set.ncard_singleton]
        · rw [ite_eq_right hdvd]
          have hset : lieClassSet abaWord n = ∅ := by
            ext S
            rw [lieClassSet_eq_biUnion_prim abaWord (by omega)]
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Set.mem_empty_iff_false,
              iff_false]
            rintro ⟨i, ⟨hid, _⟩, p, _, hp_prim, rfl, rfl, hsub⟩
            obtain ⟨hp3, _⟩ := abaWord_prim_length_eq_three hn3 hp_prim
              (Nat.le_of_dvd (by omega) hid) hsub
            exact hdvd (hp3 ▸ hid)
          rw [lieComplexity_def, hset, Set.ncard_empty]

/-- Complete evaluation of `extLieComplexity abaWord n` (`quasi-small.tex:15-29`): `0` at `n = 0`,
`2` at `n = 1, 2`, and `1` for all `n ≥ 3`. -/
theorem extLieComplexity_abaWord (n : ℕ) :
    extLieComplexity abaWord n =
      if n = 0 then 0 else if n = 1 ∨ n = 2 then 2 else 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [extLieComplexity_one, alphabetCard_abaWord]
    · rcases eq_or_ne n 2 with rfl | hn2
      · simp [lieAndExt_abaWord_two.2]
      · have hn3 : 3 ≤ n := by omega
        simp only [hn0, hn1, hn2, or_self, ↓reduceIte]
        have haba_sub : fracPowClass abaBase n ⊆ oneSidedWordFactors abaWord := by
          intro u hu
          have hmem : u ∈ oneSidedLanguageOfLength abaWord n := by
            rwa [oneSidedLanguageOfLength_abaWord]
          exact (mem_oneSidedLanguageOfLength_iff_factors_and_length.1 hmem).1
        have haba_fac : abaBase ∈ oneSidedWordFactors abaWord :=
          mem_oneSidedWordFactors_iff.2 ⟨0, by decide⟩
        have hset : extLieClassSet abaWord n = {fracPowClass abaBase n} := by
          ext S
          simp only [mem_extLieClassSet_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨p, _, hp_prim, hp_le, rfl, hsub⟩
            obtain ⟨_, hconj⟩ := abaWord_prim_length_eq_three hn3 hp_prim hp_le hsub
            exact fracPowClass_eq_of_isConjugate (isConjugate_symm hconj) n
          · rintro rfl
            exact ⟨abaBase, haba_fac, abaBase_isPrimitive, hn3, rfl, haba_sub⟩
        rw [extLieComplexity_def, hset, Set.ncard_singleton]

/-- Verification of `L_v(n) ≤ eL_v(n)` for every positive integer `n` on `v = (aba)^\omega`
(`quasi-small.tex:28`). -/
theorem lieComplexity_le_extLieComplexity_abaWord {n : ℕ} (hn : 1 ≤ n) :
    lieComplexity abaWord n ≤ extLieComplexity abaWord n :=
  lieComplexity_le_extLieComplexity abaWord hn

end ExtendedLie

/-! ### 3. Prefix Lie Complexity: Theorem `prefix` and Corollary `cor` (`quasi-small.tex:65-93`) -/

section PrefixLie

variable {α : Type*}

private lemma infix_append_singleton_not_infix {v : List α} {a : α} {p : List α}
    (hp_in : p <:+: v ++ [a]) (hp_not : ¬ p <:+: v) : p <:+ v ++ [a] := by
  obtain ⟨s, t, hst⟩ := hp_in
  rcases List.eq_nil_or_concat t with rfl | ⟨t', b, rfl⟩
  · rw [List.append_nil] at hst
    exact ⟨s, hst⟩
  · exfalso
    have heq : (s ++ p ++ t') ++ [b] = v ++ [a] := by
      simpa [List.concat_eq_append, List.append_assoc] using hst
    have hlen : (s ++ p ++ t').length = v.length := by
      have := congrArg List.length heq
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    obtain ⟨hv, _⟩ := List.append_inj heq hlen
    exact hp_not ⟨s, t', hv⟩

private lemma prefixLieClassSetFinite_append_singleton_diff_subsingleton (v : List α) (a : α) :
    (prefixLieClassSetFinite (v ++ [a]) \ prefixLieClassSetFinite v).Subsingleton := by
  rintro C₁ ⟨⟨p₁, rfl, hsub₁⟩, hnot₁⟩ C₂ ⟨⟨p₂, rfl, hsub₂⟩, hnot₂⟩
  have h1 : ¬ conjClass p₁ ⊆ finiteFactors v := fun h ↦ hnot₁ ⟨p₁, rfl, h⟩
  have h2 : ¬ conjClass p₂ ⊆ finiteFactors v := fun h ↦ hnot₂ ⟨p₂, rfl, h⟩
  rw [Set.not_subset] at h1 h2
  obtain ⟨p', hp'₁, hp'_not⟩ := h1
  obtain ⟨q', hq'₂, hq'_not⟩ := h2
  have hp'_suf : p' <:+ v ++ [a] := infix_append_singleton_not_infix (hsub₁ hp'₁) hp'_not
  have hq'_suf : q' <:+ v ++ [a] := infix_append_singleton_not_infix (hsub₂ hq'₂) hq'_not
  have htrich := lt_trichotomy p'.length q'.length
  rcases htrich with hlt | heq_len | hgt
  · exfalso
    obtain ⟨sp, hsp⟩ := hp'_suf
    obtain ⟨sq, hsq⟩ := hq'_suf
    have hsp_sq : sq.length < sp.length := by
      have hlen1 := congrArg List.length hsp
      have hlen2 := congrArg List.length hsq
      simp only [List.length_append] at hlen1 hlen2
      omega
    let r := (v ++ [a]).drop sq.length |>.take (sp.length - sq.length)
    have hq'_eq : q' = r ++ p' := by
      have hd1 : (v ++ [a]).drop sq.length = q' := by rw [← hsq, List.drop_left]
      have hd2 : (v ++ [a]).drop sp.length = p' := by rw [← hsp, List.drop_left]
      rw [← hd1]
      conv_lhs => rw [← List.take_append_drop (sp.length - sq.length) ((v ++ [a]).drop sq.length)]
      congr 1
      rw [List.drop_drop, show sq.length + (sp.length - sq.length) = sp.length by omega, hd2]
    have hr_ne : r ≠ [] := by
      intro hr0
      rw [hr0, List.nil_append] at hq'_eq
      rw [hq'_eq] at hlt
      exact lt_irrefl _ hlt
    have hpr_conj : IsConjugate p₂ (p' ++ r) :=
      isConjugate_trans hq'₂ ⟨r, p', hq'_eq, rfl⟩
    obtain ⟨s₀, t₀, hst₀⟩ := hsub₂ hpr_conj
    have hrt_ne : r ++ t₀ ≠ [] := List.append_ne_nil_of_left_ne_nil hr_ne t₀
    rcases List.eq_nil_or_concat (r ++ t₀) with hnil | ⟨u₀, c, hrt_concat⟩
    · exact hrt_ne hnil
    rw [List.concat_eq_append] at hrt_concat
    have heq_v : (s₀ ++ p' ++ u₀) ++ [c] = v ++ [a] := by
      calc (s₀ ++ p' ++ u₀) ++ [c]
          = s₀ ++ (p' ++ r) ++ t₀ := by simp [List.append_assoc, ← hrt_concat]
        _ = v ++ [a] := hst₀
    have hlen_v : (s₀ ++ p' ++ u₀).length = v.length := by
      have := congrArg List.length heq_v
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    obtain ⟨hv_eq, _⟩ := List.append_inj heq_v hlen_v
    exact hp'_not ⟨s₀, u₀, hv_eq⟩
  · obtain ⟨sp, hsp⟩ := hp'_suf
    obtain ⟨sq, hsq⟩ := hq'_suf
    have hlen_sp : sp.length = sq.length := by
      have h1 := congrArg List.length hsp
      have h2 := congrArg List.length hsq
      simp only [List.length_append] at h1 h2
      omega
    have hpq : p' = q' := (List.append_inj (hsp.trans hsq.symm) hlen_sp).2
    exact conjClass_eq_iff.2 (isConjugate_trans hp'₁ (hpq ▸ isConjugate_symm hq'₂))
  · exfalso
    obtain ⟨sp, hsp⟩ := hp'_suf
    obtain ⟨sq, hsq⟩ := hq'_suf
    have hsq_sp : sp.length < sq.length := by
      have hlen1 := congrArg List.length hsp
      have hlen2 := congrArg List.length hsq
      simp only [List.length_append] at hlen1 hlen2
      omega
    let r := (v ++ [a]).drop sp.length |>.take (sq.length - sp.length)
    have hp'_eq : p' = r ++ q' := by
      have hd1 : (v ++ [a]).drop sp.length = p' := by rw [← hsp, List.drop_left]
      have hd2 : (v ++ [a]).drop sq.length = q' := by rw [← hsq, List.drop_left]
      rw [← hd1]
      conv_lhs => rw [← List.take_append_drop (sq.length - sp.length) ((v ++ [a]).drop sp.length)]
      congr 1
      rw [List.drop_drop, show sp.length + (sq.length - sp.length) = sq.length by omega, hd2]
    have hr_ne : r ≠ [] := by
      intro hr0
      rw [hr0, List.nil_append] at hp'_eq
      rw [hp'_eq] at hgt
      exact lt_irrefl _ hgt
    have hqr_conj : IsConjugate p₁ (q' ++ r) :=
      isConjugate_trans hp'₁ ⟨r, q', hp'_eq, rfl⟩
    obtain ⟨s₀, t₀, hst₀⟩ := hsub₁ hqr_conj
    have hrt_ne : r ++ t₀ ≠ [] := List.append_ne_nil_of_left_ne_nil hr_ne t₀
    rcases List.eq_nil_or_concat (r ++ t₀) with hnil | ⟨u₀, c, hrt_concat⟩
    · exact hrt_ne hnil
    rw [List.concat_eq_append] at hrt_concat
    have heq_v : (s₀ ++ q' ++ u₀) ++ [c] = v ++ [a] := by
      calc (s₀ ++ q' ++ u₀) ++ [c]
          = s₀ ++ (q' ++ r) ++ t₀ := by simp [List.append_assoc, ← hrt_concat]
        _ = v ++ [a] := hst₀
    have hlen_v : (s₀ ++ q' ++ u₀).length = v.length := by
      have := congrArg List.length heq_v
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    obtain ⟨hv_eq, _⟩ := List.append_inj heq_v hlen_v
    exact hq'_not ⟨s₀, u₀, hv_eq⟩

private lemma ncard_le_one_of_subsingleton {β : Type*} {s : Set β} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have h1 : s = {x} :=
      Set.Subset.antisymm (fun y hy ↦ hs hy hx) (Set.singleton_subset_iff.2 hx)
    rw [h1, Set.ncard_singleton]

/-- Monotonicity of finite-word prefix Lie complexity: `pL_u(i) ≤ pL_u(i + 1)`. -/
theorem prefixLieComplexityFinite_mono (u : List α) (i : ℕ) :
    prefixLieComplexityFinite u i ≤ prefixLieComplexityFinite u (i + 1) := by
  have hsub : prefixLieClassSetFinite (u.take i) ⊆ prefixLieClassSetFinite (u.take (i + 1)) :=
    fun _ ⟨p, hC, hp⟩ ↦ ⟨p, hC, hp.trans (finiteFactors_take_subset u (Nat.le_succ i))⟩
  exact Set.ncard_le_ncard hsub (prefixLieClassSetFinite_finite (u.take (i + 1)))

/-- Step-at-most-one bound for finite-word prefix Lie complexity:
`pL_u(i + 1) - pL_u(i) ≤ 1` for every `i : ℕ`. -/
theorem prefixLieComplexityFinite_succ_sub_le_one (u : List α) (i : ℕ) :
    prefixLieComplexityFinite u (i + 1) - prefixLieComplexityFinite u i ≤ 1 := by
  by_cases hi : i < u.length
  · have htake : u.take (i + 1) = u.take i ++ [u[i]'hi] := List.take_succ_eq_append_getElem hi
    have hsub : prefixLieClassSetFinite (u.take i) ⊆ prefixLieClassSetFinite (u.take (i + 1)) :=
      fun _ ⟨p, hC, hp⟩ ↦ ⟨p, hC, hp.trans (finiteFactors_take_subset u (Nat.le_succ i))⟩
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub
      (prefixLieClassSetFinite_finite (u.take (i + 1)))
    have hle1 : (prefixLieClassSetFinite (u.take (i + 1)) \
        prefixLieClassSetFinite (u.take i)).ncard ≤ 1 := by
      rw [htake]
      exact ncard_le_one_of_subsingleton
        (prefixLieClassSetFinite_append_singleton_diff_subsingleton (u.take i) (u[i]'hi))
    rw [prefixLieComplexityFinite_def, prefixLieComplexityFinite_def]
    omega
  · have h1 : u.take (i + 1) = u := List.take_of_length_le (by omega)
    have h2 : u.take i = u := List.take_of_length_le (by omega)
    rw [prefixLieComplexityFinite_def, prefixLieComplexityFinite_def, h1, h2, Nat.sub_self]
    exact Nat.zero_le 1

/-- **Theorem `prefix` (`quasi-small.tex:68-73`)**: for any finite word `u` and any `i ≥ 1`,
`pL_u(i) ≤ pL_u(i + 1)` and `pL_u(i + 1) - pL_u(i) ≤ 1`. -/
theorem prefixLieComplexityFinite_step_bounds (u : List α) {i : ℕ} (_hi : 1 ≤ i) :
    prefixLieComplexityFinite u i ≤ prefixLieComplexityFinite u (i + 1) ∧
      prefixLieComplexityFinite u (i + 1) - prefixLieComplexityFinite u i ≤ 1 :=
  ⟨prefixLieComplexityFinite_mono u i, prefixLieComplexityFinite_succ_sub_le_one u i⟩

/-- Monotonicity of infinite-word prefix Lie complexity: `pL_w(n) ≤ pL_w(n + 1)`. -/
theorem prefixLieComplexity_mono (w : ℕ → α) (n : ℕ) :
    prefixLieComplexity w n ≤ prefixLieComplexity w (n + 1) := by
  have h1 : wordPrefix w n = (wordPrefix w (n + 1)).take n := by
    simp [wordPrefix_def, infSlice_take]
  have h2 : wordPrefix w (n + 1) = (wordPrefix w (n + 1)).take (n + 1) := by
    simp [wordPrefix_def, infSlice_take]
  rw [prefixLieComplexity_def, prefixLieComplexity_def]
  conv_lhs => rw [h1]
  conv_rhs => rw [h2]
  exact prefixLieComplexityFinite_mono (wordPrefix w (n + 1)) n

/-- Upper bound `ΔpL_w(n) ≤ 1` for every infinite word `w` and every `n : ℕ`. -/
theorem diffPrefixLieComplexity_le_one (w : ℕ → α) (n : ℕ) :
    diffPrefixLieComplexity w n ≤ 1 := by
  have h1 : wordPrefix w n = (wordPrefix w (n + 1)).take n := by
    simp [wordPrefix_def, infSlice_take]
  have h2 : wordPrefix w (n + 1) = (wordPrefix w (n + 1)).take (n + 1) := by
    simp [wordPrefix_def, infSlice_take]
  rw [diffPrefixLieComplexity_def, prefixLieComplexity_def, prefixLieComplexity_def]
  conv_lhs => arg 1; rw [h2]
  conv_lhs => arg 2; rw [h1]
  exact prefixLieComplexityFinite_succ_sub_le_one (wordPrefix w (n + 1)) n

/-- **Corollary `cor` (`quasi-small.tex:89-92`)**: for every infinite sequence `w`, `(ΔpL_w(n))`
is a `{0, 1}`-valued sequence. -/
theorem diffPrefixLieComplexity_eq_zero_or_one (w : ℕ → α) (n : ℕ) :
    diffPrefixLieComplexity w n = 0 ∨ diffPrefixLieComplexity w n = 1 := by
  have := diffPrefixLieComplexity_le_one w n
  omega

end PrefixLie

end Papers.arxiv_2207_05859
