module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Péter Frankl, "Turán graphs with
   bounded matching number", arXiv:2210.15076, https://arxiv.org/abs/2210.15076, DOI:
   https://doi.org/10.1016/j.jctb.2023.12.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15076.Defs

/-!
# Turán-Plus-Isolates Construction, Boundary Regimes, and Regime Witnesses

This module constructs the Case 1 extremal graph
$T(2s + 1, k) \sqcup \overline{K_{n - (2s + 1)}}$ (`turanPlusIsolatesGraph`) together with its
barrier-free Tutte–Berge odd decomposition (`turanPlusIsolatesComponents`), proves the small-$n$
($n \le 2s + 1$) and $k = 1$ boundary extremal theorems, records the $k = 0$ and $k = 1, s \ge 1$
boundary counterexamples documented in `README.md#formalization-notes`, and exhibits concrete
regime-separation witnesses on `Fin 6` for Noga Alon and Péter Frankl, *Turán graphs with bounded
matching number* (`arXiv:2210.15076`).

## Main declarations

- **The Turán-plus-isolates construction $T(2s + 1, k) \sqcup \overline{K_{n - (2s + 1)}}$**:
  - `turanPlusIsolatesGraph`, `turanPlusIsolatesGraph_def`, `turanPlusIsolatesGraph_adj`,
    `instDecidableRelTuranPlusIsolatesGraphAdj`, `colorable_turanPlusIsolatesGraph`,
    `cliqueNum_turanPlusIsolatesGraph_le`, `cliqueFree_turanPlusIsolatesGraph`,
    `maxMatchingSize_turanPlusIsolatesGraph_le`, `maxMatchingSize_turanPlusIsolatesGraph_eq`,
    `card_edgeFinset_turanPlusIsolatesGraph`.
  - `turanPlusIsolatesComponents`, `turanPlusIsolatesComponents_def`,
    `turanPlusIsolatesComponents_zero`, `turanPlusIsolatesComponents_ne_zero`,
    `turanPlusIsolatesComponents_add_one`, `card_turanPlusIsolatesComponents_zero`,
    `card_turanPlusIsolatesComponents_ne_zero`,
    `isTutteBergeOddDecomposition_turanPlusIsolatesGraph`,
    `sum_sq_card_turanPlusIsolatesComponents`.
- **Small-$n$ theorem, $k = 1$ theorem, boundary counterexamples, and `Fin 6` witnesses**:
  - `isGreatest_ncard_edgeSet_of_card_le`,
    `isGreatest_ncard_edgeSet_cliqueNum_le_one`, `alonFrankl_errata_empty_at_k_zero`,
    `alonFrankl_errata_no_split_classes_at_k_one`, `alonFrankl_witness_fin6_split_gt_turan`,
    `alonFrankl_witness_fin6_turan_gt_split`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\label{t11}`, lines 100–107): parenthetical $n \le 2s + 1$ regime and $k = 1$
  boundary regime.
- Section 2 (lines 249–251): Case 1 extremal construction
  $T(2s + 1, k) \sqcup \overline{K_{n - (2s + 1)}}$ with barrier $B = \emptyset$,
  $a_1 = 2s + 1$, and $a_2 = \dots = a_m = 1$.

## Formalization Notes

See `README.md#formalization-notes`:
1. At $k = 0$ and $n \ge 2s + 1 \ge 1$, the admissible family
   $\{G \mid \omega(G) \le 0 \wedge \nu(G) \le s\}$ is empty (`alonFrankl_errata_empty_at_k_zero`).
2. At $k = 1$ and $s \ge 1$ with $n \ge 2s + 1$, no tuple of $1 - 1 = 0$ split-class sizes sums to
   $s$, whereas every graph with $\omega(G) \le 1$ is edgeless
   (`alonFrankl_errata_no_split_classes_at_k_one`).
-/

public section

namespace Papers.arxiv_2210_15076

open SimpleGraph Finset

/-! ### 1. The Turán-Plus-Isolates Construction $T(2s + 1, k) \sqcup \overline{K_{n - (2s + 1)}}$ -/

section TuranPlusIsolates

private lemma sum_fin_fin_eq_sum_range' (n : ℕ) (g : ℕ → ℕ → ℕ) :
    (∑ u : Fin n, ∑ v : Fin n, g u.1 v.1) =
      ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, g u v := by
  conv_lhs => enter [2, u]; rw [Fin.sum_univ_eq_sum_range (g u.1)]
  exact Fin.sum_univ_eq_sum_range (fun u ↦ ∑ v ∈ Finset.range n, g u v) n

private lemma card_filter_val_lt_le' (n m : ℕ) :
    #(Finset.univ.filter (fun u : Fin n ↦ u.1 < m)) ≤ m := by
  let S := Finset.univ.filter (fun u : Fin n ↦ u.1 < m)
  have hinj : Function.Injective (fun u : S ↦ (⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩ : Fin m)) := by
    intro a b hab
    exact Subtype.ext (Fin.ext (Fin.mk.inj hab))
  calc
    #S = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin m) := Fintype.card_le_of_injective _ hinj
    _ = m := Fintype.card_fin m

/-- The Turán-plus-isolates graph $T(2s + 1, k) \sqcup \overline{K_{n - (2s + 1)}}$ on `Fin n`:
two vertices strictly below `2 * s + 1` are adjacent iff they lie in distinct residue classes modulo
`k`, and all vertices `≥ 2 * s + 1` are isolated. -/
@[expose]
def turanPlusIsolatesGraph (n k s : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 < 2 * s + 1 ∧ v.1 < 2 * s + 1 ∧ u.1 % k ≠ v.1 % k
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

/-- Definitional unfolding of `turanPlusIsolatesGraph`. -/
theorem turanPlusIsolatesGraph_def (n k s : ℕ) :
    turanPlusIsolatesGraph n k s =
      { Adj := fun u v ↦ u.1 < 2 * s + 1 ∧ v.1 < 2 * s + 1 ∧ u.1 % k ≠ v.1 % k
        symm := (turanPlusIsolatesGraph n k s).symm
        loopless := (turanPlusIsolatesGraph n k s).loopless } :=
  rfl

@[simp, grind =]
theorem turanPlusIsolatesGraph_adj {n k s : ℕ} {u v : Fin n} :
    (turanPlusIsolatesGraph n k s).Adj u v ↔
      u.1 < 2 * s + 1 ∧ v.1 < 2 * s + 1 ∧ u.1 % k ≠ v.1 % k :=
  Iff.rfl

/-- Decidable adjacency instance for `turanPlusIsolatesGraph`. -/
instance instDecidableRelTuranPlusIsolatesGraphAdj (n k s : ℕ) :
    DecidableRel (turanPlusIsolatesGraph n k s).Adj :=
  inferInstanceAs <| DecidableRel fun u v : Fin n ↦
    u.1 < 2 * s + 1 ∧ v.1 < 2 * s + 1 ∧ u.1 % k ≠ v.1 % k

/-- For `1 ≤ k`, `turanPlusIsolatesGraph n k s` is `k`-colorable. -/
theorem colorable_turanPlusIsolatesGraph (n : ℕ) {k : ℕ} (s : ℕ) (hk : 1 ≤ k) :
    (turanPlusIsolatesGraph n k s).Colorable k :=
  ⟨Coloring.mk (fun u ↦ ⟨u.1 % k, Nat.mod_lt u.1 hk⟩) (fun {_ _} h heq ↦ h.2.2 (Fin.mk.inj heq))⟩

/-- For `1 ≤ k`, `turanPlusIsolatesGraph n k s` has clique number at most `k`. -/
theorem cliqueNum_turanPlusIsolatesGraph_le (n : ℕ) {k : ℕ} (s : ℕ) (hk : 1 ≤ k) :
    (turanPlusIsolatesGraph n k s).cliqueNum ≤ k := by
  have hchr : ((turanPlusIsolatesGraph n k s).cliqueNum : ℕ∞) ≤ k :=
    (turanPlusIsolatesGraph n k s).cliqueNum_le_chromaticNumber.trans
      (colorable_turanPlusIsolatesGraph n s hk).chromaticNumber_le
  exact Nat.cast_le.mp hchr

/-- For `1 ≤ k`, `turanPlusIsolatesGraph n k s` is `(k + 1)`-clique-free. -/
theorem cliqueFree_turanPlusIsolatesGraph (n : ℕ) {k : ℕ} (s : ℕ) (hk : 1 ≤ k) :
    (turanPlusIsolatesGraph n k s).CliqueFree (k + 1) :=
  cliqueNum_le_iff_cliqueFree_succ.mp (cliqueNum_turanPlusIsolatesGraph_le n s hk)

/-- The matching number of `turanPlusIsolatesGraph n k s` is at most `s`. -/
theorem maxMatchingSize_turanPlusIsolatesGraph_le (n k s : ℕ) :
    (turanPlusIsolatesGraph n k s).maxMatchingSize ≤ s := by
  rw [maxMatchingSize_le_iff]
  intro M hM
  have hsub : edgeMatchingVerts M ⊆ Finset.univ.filter (fun u : Fin n ↦ u.1 < 2 * s + 1) := by
    intro u hu
    obtain ⟨e, heM, hue⟩ := mem_edgeMatchingVerts_iff.mp hu
    induction e using Sym2.ind with | _ a b =>
    have hadj : (turanPlusIsolatesGraph n k s).Adj a b := hM.1 heM
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj.2.1⟩
  have hcard : 2 * #M ≤ 2 * s + 1 := by
    calc
      2 * #M = #(edgeMatchingVerts M) := (hM.card_edgeMatchingVerts).symm
      _ ≤ #(Finset.univ.filter (fun u : Fin n ↦ u.1 < 2 * s + 1)) := Finset.card_le_card hsub
      _ ≤ 2 * s + 1 := card_filter_val_lt_le' n (2 * s + 1)
  omega

private lemma mod_ne_succ_mod {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    m % k ≠ (m + 1) % k := by
  intro heq
  have hdiv₁ : k * (m / k) + m % k = m := Nat.div_add_mod m k
  have hdiv₂ : k * ((m + 1) / k) + (m + 1) % k = m + 1 := Nat.div_add_mod (m + 1) k
  have hle : m / k ≤ (m + 1) / k := Nat.div_le_div_right (Nat.le_succ m)
  have hmul : k * ((m + 1) / k - m / k) = 1 := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdvd : k ∣ 1 := ⟨(m + 1) / k - m / k, hmul.symm⟩
  have hk_le : k ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  omega

/-- For `2 ≤ k` and `2 * s + 1 ≤ n`, `turanPlusIsolatesGraph n k s` has matching number `s`. -/
theorem maxMatchingSize_turanPlusIsolatesGraph_eq {n k s : ℕ} (hk : 2 ≤ k)
    (hn : 2 * s + 1 ≤ n) :
    (turanPlusIsolatesGraph n k s).maxMatchingSize = s := by
  refine le_antisymm (maxMatchingSize_turanPlusIsolatesGraph_le n k s) ?_
  refine le_maxMatchingSize_of_pairs (fun i : Fin s ↦ ⟨2 * i.1, by omega⟩)
    (fun i : Fin s ↦ ⟨2 * i.1 + 1, by omega⟩)
    (fun i ↦ ⟨by dsimp only; omega, by dsimp only; omega, mod_ne_succ_mod hk (2 * i.1)⟩)
    (fun i j hij ↦ ?_)
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := Fin.mk.inj h <;> omega

/-- For `2 * s + 1 ≤ n`, `turanPlusIsolatesGraph n k s` has `#(turanGraph (2 * s + 1) k).edgeFinset`
edges. -/
theorem card_edgeFinset_turanPlusIsolatesGraph {n : ℕ} (k : ℕ) {s : ℕ} (hn : 2 * s + 1 ≤ n) :
    #(turanPlusIsolatesGraph n k s).edgeFinset = #(turanGraph (2 * s + 1) k).edgeFinset := by
  rw [← mul_right_inj' two_ne_zero]
  simp_rw [← sum_degrees_eq_twice_card_edges, degree, neighborFinset_eq_filter, card_filter,
    turanPlusIsolatesGraph_adj, turanGraph_adj]
  let g : ℕ → ℕ → ℕ := fun u v ↦
    if u < 2 * s + 1 ∧ v < 2 * s + 1 ∧ u % k ≠ v % k then 1 else 0
  change (∑ u : Fin n, ∑ v : Fin n, g u.1 v.1) = _
  rw [sum_fin_fin_eq_sum_range' n g,
    sum_fin_fin_eq_sum_range' (2 * s + 1) (fun u v ↦ if u % k ≠ v % k then 1 else 0)]
  have hn_split : n = (2 * s + 1) + (n - (2 * s + 1)) := (Nat.add_sub_of_le hn).symm
  conv_lhs =>
    rw [hn_split, Finset.sum_range_add]
    enter [1, 2, u]; rw [Finset.sum_range_add]
  have hright : (∑ x ∈ Finset.range (n - (2 * s + 1)),
      ∑ v ∈ Finset.range ((2 * s + 1) + (n - (2 * s + 1))), g (2 * s + 1 + x) v) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun v _ ↦ by
      simp only [g, ite_eq_right_iff]; intro; omega
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hus : u < 2 * s + 1 := Finset.mem_range.mp hu
  have htail : (∑ y ∈ Finset.range (n - (2 * s + 1)), g u (2 * s + 1 + y)) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by simp only [g, ite_eq_right_iff]; intro; omega
  rw [htail, add_zero]
  exact Finset.sum_congr rfl fun v hv ↦ by
    simp only [g, hus, Finset.mem_range.mp hv, true_and]

/-- Canonical odd-component family of `turanPlusIsolatesGraph n k s` for `2 * s + 1 ≤ n`:
component `0` is `{v : Fin n | v.1 < 2 * s + 1}` of odd cardinality `2 * s + 1`, and component
`j` (`j.1 ≠ 0`) is the singleton `{⟨2 * s + j.1, _⟩}` of odd cardinality `1`. -/
@[expose]
def turanPlusIsolatesComponents (n s : ℕ) (hn : 2 * s + 1 ≤ n)
    (j : Fin (1 + (n - (2 * s + 1)))) : Finset (Fin n) :=
  if j.1 = 0 then
    Finset.univ.filter (fun v : Fin n ↦ v.1 < 2 * s + 1)
  else
    {⟨2 * s + j.1, by omega⟩}

/-- Definitional unfolding of `turanPlusIsolatesComponents`. -/
theorem turanPlusIsolatesComponents_def (n s : ℕ) (hn : 2 * s + 1 ≤ n)
    (j : Fin (1 + (n - (2 * s + 1)))) :
    turanPlusIsolatesComponents n s hn j =
      if j.1 = 0 then
        Finset.univ.filter (fun v : Fin n ↦ v.1 < 2 * s + 1)
      else
        {⟨2 * s + j.1, by omega⟩} :=
  rfl

@[simp]
theorem turanPlusIsolatesComponents_zero {n s : ℕ} (hn : 2 * s + 1 ≤ n) :
    turanPlusIsolatesComponents n s hn 0 =
      Finset.univ.filter (fun v : Fin n ↦ v.1 < 2 * s + 1) :=
  rfl

/-- Explicit singleton description of `turanPlusIsolatesComponents n s hn j` for `j.1 ≠ 0`. -/
theorem turanPlusIsolatesComponents_ne_zero {n s : ℕ} (hn : 2 * s + 1 ≤ n)
    {j : Fin (1 + (n - (2 * s + 1)))} (hj : j.1 ≠ 0) :
    turanPlusIsolatesComponents n s hn j = {⟨2 * s + j.1, by omega⟩} := by
  simp [turanPlusIsolatesComponents_def, hj]

/-- Component `i + 1` of `turanPlusIsolatesComponents` is `{⟨2 * s + 1 + i, _⟩}`. -/
@[simp]
theorem turanPlusIsolatesComponents_add_one {n s i : ℕ} (hn : 2 * s + 1 ≤ n)
    (hi : i + 1 < 1 + (n - (2 * s + 1))) :
    turanPlusIsolatesComponents n s hn ⟨i + 1, hi⟩ = {⟨2 * s + 1 + i, by omega⟩} := by
  rw [turanPlusIsolatesComponents_ne_zero hn (Nat.succ_ne_zero i)]
  congr 2
  dsimp only
  omega

private lemma val_eq_of_mem_turanPlusIsolatesComponents_ne_zero {n s : ℕ} (hn : 2 * s + 1 ≤ n)
    {j : Fin (1 + (n - (2 * s + 1)))} (hj : j.1 ≠ 0) {v : Fin n}
    (hv : v ∈ turanPlusIsolatesComponents n s hn j) :
    v.1 = 2 * s + j.1 := by
  rw [turanPlusIsolatesComponents_ne_zero hn hj, Finset.mem_singleton] at hv
  exact congrArg Fin.val hv

/-- Component `0` of `turanPlusIsolatesComponents` has cardinality `2 * s + 1`. -/
theorem card_turanPlusIsolatesComponents_zero {n s : ℕ} (hn : 2 * s + 1 ≤ n) :
    #(turanPlusIsolatesComponents n s hn 0) = 2 * s + 1 := by
  rw [turanPlusIsolatesComponents_zero]
  have hbij : Finset.image (fun x : Fin (2 * s + 1) ↦ (⟨x.1, lt_of_lt_of_le x.2 hn⟩ : Fin n))
      Finset.univ = Finset.univ.filter (fun v : Fin n ↦ v.1 < 2 * s + 1) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hv ↦ ⟨⟨v.1, hv⟩, rfl⟩⟩
  rw [← hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (Fin.mk.inj hab)

/-- Every component `j` with `j.1 ≠ 0` of `turanPlusIsolatesComponents` has cardinality `1`. -/
theorem card_turanPlusIsolatesComponents_ne_zero {n s : ℕ} (hn : 2 * s + 1 ≤ n)
    {j : Fin (1 + (n - (2 * s + 1)))} (hj : j.1 ≠ 0) :
    #(turanPlusIsolatesComponents n s hn j) = 1 := by
  rw [turanPlusIsolatesComponents_ne_zero hn hj, Finset.card_singleton]

private lemma sum_map_card_turanPlusIsolatesComponents {n s : ℕ} (hn : 2 * s + 1 ≤ n)
    (f : ℕ → ℕ) :
    (∑ j, f #(turanPlusIsolatesComponents n s hn j)) =
      f (2 * s + 1) + (n - (2 * s + 1)) * f 1 := by
  let e : Fin ((n - (2 * s + 1)) + 1) ≃ Fin (1 + (n - (2 * s + 1))) :=
    finCongr (Nat.add_comm _ _)
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  have he0 : e 0 = 0 := rfl
  rw [he0, card_turanPlusIsolatesComponents_zero hn]
  congr 1
  trans ∑ _i : Fin (n - (2 * s + 1)), f 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [card_turanPlusIsolatesComponents_ne_zero hn (by simp [e])]
  · simp

/-- For `2 ≤ k` and `2 * s + 1 ≤ n`, `turanPlusIsolatesGraph n k s` admits the barrier-free
maximal Tutte–Berge odd decomposition `B = ∅` and `A = turanPlusIsolatesComponents n s hn`. -/
theorem isTutteBergeOddDecomposition_turanPlusIsolatesGraph {n k s : ℕ} (hk : 2 ≤ k)
    (hn : 2 * s + 1 ≤ n) :
    (turanPlusIsolatesGraph n k s).IsTutteBergeOddDecomposition ∅
      (turanPlusIsolatesComponents n s hn) where
  disjoint_B _ := Finset.disjoint_empty_left _
  pairwise_disjoint i j hij := Finset.disjoint_left.mpr fun v hvi hvj ↦ by
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact hij (Fin.ext (hi.trans hj.symm))
    · have h1 : v.1 < 2 * s + 1 := by simpa [turanPlusIsolatesComponents_def, hi] using hvi
      have h2 := val_eq_of_mem_turanPlusIsolatesComponents_ne_zero hn hj hvj; omega
    · have h1 := val_eq_of_mem_turanPlusIsolatesComponents_ne_zero hn hi hvi
      have h2 : v.1 < 2 * s + 1 := by simpa [turanPlusIsolatesComponents_def, hj] using hvj
      omega
    · have h1 := val_eq_of_mem_turanPlusIsolatesComponents_ne_zero hn hi hvi
      have h2 := val_eq_of_mem_turanPlusIsolatesComponents_ne_zero hn hj hvj
      exact hij (Fin.ext (by omega))
  cover v := Or.inr <| by
    have hvn := v.2
    by_cases hv : v.1 < 2 * s + 1
    · exact ⟨0, by simpa [turanPlusIsolatesComponents_zero] using hv⟩
    · refine ⟨⟨v.1 - 2 * s, by omega⟩, ?_⟩
      rw [turanPlusIsolatesComponents_ne_zero hn (by dsimp only; omega), Finset.mem_singleton]
      ext; dsimp only; omega
  connected j := by
    by_cases hj : j.1 = 0
    · rw [show j = 0 from Fin.ext hj]
      let A0 := turanPlusIsolatesComponents n s hn 0
      let v₀ : A0 := ⟨⟨0, by omega⟩, by simp [A0]⟩
      have hne : Nonempty A0 := ⟨v₀⟩
      refine ⟨fun u w ↦ ?_⟩
      suffices hreach : ∀ x : A0,
          ((turanPlusIsolatesGraph n k s).induce (A0 : Set (Fin n))).Reachable v₀ x from
        (hreach u).symm.trans (hreach w)
      intro x
      have hx_lt : x.1.1 < 2 * s + 1 := by simpa [A0, turanPlusIsolatesComponents_zero] using x.2
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · rw [show x = v₀ by ext; dsimp only [v₀]; omega]
      · by_cases hmod : x.1.1 % k = 0
        · let v₁ : A0 := ⟨⟨1, by omega⟩, by simp [A0]; omega⟩
          have hadj₀₁ : ((turanPlusIsolatesGraph n k s).induce (A0 : Set (Fin n))).Adj v₀ v₁ :=
            ⟨by dsimp [v₀]; omega, by dsimp [v₁]; omega, by
              dsimp [v₀, v₁]; rw [Nat.mod_eq_of_lt hk]; omega⟩
          have hadj₁x : ((turanPlusIsolatesGraph n k s).induce (A0 : Set (Fin n))).Adj v₁ x :=
            ⟨by dsimp [v₁]; omega, hx_lt, by dsimp [v₁]; rw [Nat.mod_eq_of_lt hk, hmod]; omega⟩
          exact hadj₀₁.reachable.trans hadj₁x.reachable
        · have hadj₀x : ((turanPlusIsolatesGraph n k s).induce (A0 : Set (Fin n))).Adj v₀ x :=
            ⟨by dsimp [v₀]; omega, hx_lt, Ne.symm hmod⟩
          exact hadj₀x.reachable
    · let w₀ : turanPlusIsolatesComponents n s hn j :=
        ⟨⟨2 * s + j.1, by omega⟩, by simp [turanPlusIsolatesComponents_ne_zero hn hj]⟩
      have hne : Nonempty (turanPlusIsolatesComponents n s hn j) := ⟨w₀⟩
      refine ⟨fun a b ↦ ?_⟩
      have ha : a = w₀ := Subtype.ext (Fin.ext
        (val_eq_of_mem_turanPlusIsolatesComponents_ne_zero hn hj a.2))
      have hb : b = w₀ := Subtype.ext (Fin.ext
        (val_eq_of_mem_turanPlusIsolatesComponents_ne_zero hn hj b.2))
      rw [ha, hb]
  no_cross_adj i j hij u hu v hv hadj := by
    by_cases hi : i.1 = 0
    · have hj : j.1 ≠ 0 := fun hj0 ↦ hij (Fin.ext (hi.trans hj0.symm))
      have hv_eq := val_eq_of_mem_turanPlusIsolatesComponents_ne_zero hn hj hv
      have hv_lt := hadj.2.1; omega
    · have hu_eq := val_eq_of_mem_turanPlusIsolatesComponents_ne_zero hn hi hu
      have hu_lt := hadj.1; omega
  odd_card j := by
    by_cases hj : j.1 = 0
    · rw [show j = 0 from Fin.ext hj, card_turanPlusIsolatesComponents_zero hn]; exact ⟨s, rfl⟩
    · rw [card_turanPlusIsolatesComponents_ne_zero hn hj]; exact odd_one
  antitone_card i j hij := by
    dsimp only
    by_cases hj : j.1 = 0
    · have hle : i.1 ≤ j.1 := hij
      rw [show i = j from Fin.ext (by omega)]
    · rw [card_turanPlusIsolatesComponents_ne_zero hn hj]
      by_cases hi : i.1 = 0
      · rw [show i = 0 from Fin.ext hi, card_turanPlusIsolatesComponents_zero hn]; omega
      · rw [card_turanPlusIsolatesComponents_ne_zero hn hi]
  maxMatchingSize_eq := by
    rw [Finset.card_empty, zero_add, maxMatchingSize_turanPlusIsolatesGraph_eq hk hn,
      sum_map_card_turanPlusIsolatesComponents hn (fun c ↦ (c - 1) / 2)]
    omega

/-- Sum of squared component cardinalities of `turanPlusIsolatesComponents`:
`∑ j, #(A j) ^ 2 = (2 * s + 1) ^ 2 + (n - (2 * s + 1))`. -/
theorem sum_sq_card_turanPlusIsolatesComponents {n s : ℕ} (hn : 2 * s + 1 ≤ n) :
    ∑ j, #(turanPlusIsolatesComponents n s hn j) ^ 2 =
      (2 * s + 1) ^ 2 + (n - (2 * s + 1)) := by
  rw [sum_map_card_turanPlusIsolatesComponents hn (· ^ 2)]
  simp

end TuranPlusIsolates

/-! ### 2. Small-$n$ Case, $k = 1$ Case, Boundary Counterexamples, and `Fin 6` Witnesses -/

section SmallParametersAndWitnesses

variable {V : Type*}

/-- **Small-$n$ Turán-Matching Theorem**: when `1 ≤ k` and `Fintype.card V ≤ 2 * s + 1`, the
maximum number of edges among graphs on `V` with `cliqueNum ≤ k` and `maxMatchingSize ≤ s` is
`#(turanGraph (Fintype.card V) k).edgeFinset`. -/
theorem isGreatest_ncard_edgeSet_of_card_le [Fintype V] {k s : ℕ} (hk : 1 ≤ k)
    (hV : Fintype.card V ≤ 2 * s + 1) :
    IsGreatest
      (Set.image (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
        {G | G.cliqueNum ≤ k ∧ G.maxMatchingSize ≤ s})
      #(turanGraph (Fintype.card V) k).edgeFinset := by
  classical
  refine ⟨?_, ?_⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G₀ : SimpleGraph V := (turanGraph (Fintype.card V) k).map e.symm.toEmbedding
    let φ : turanGraph (Fintype.card V) k ≃g G₀ := Iso.map e.symm (turanGraph (Fintype.card V) k)
    refine ⟨G₀, ⟨?_, maxMatchingSize_le_of_card_le hV⟩, ?_⟩
    · rw [cliqueNum_le_iff_cliqueFree_succ]
      exact (turanGraph_cliqueFree hk).comap φ.symm.isContained
    · dsimp only
      rw [ncard_edgeSet_eq_card_edgeFinset G₀, ← φ.card_edgeFinset_eq]
  · rintro _ ⟨G, hG, rfl⟩
    exact ncard_edgeSet_le_turanGraph_of_cliqueNum_le hG.1

/-- **$k = 1$ Boundary Theorem**: on any finite vertex type `V`, the maximum number of edges among
graphs on `V` with `cliqueNum ≤ 1` and `maxMatchingSize ≤ s` is `0`. -/
theorem isGreatest_ncard_edgeSet_cliqueNum_le_one [Fintype V] (s : ℕ) :
    IsGreatest
      (Set.image (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
        {G | G.cliqueNum ≤ 1 ∧ G.maxMatchingSize ≤ s})
      0 := by
  refine ⟨⟨⊥, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [cliqueNum_le_iff_cliqueFree_succ]
    exact cliqueFree_bot (by omega)
  · rw [maxMatchingSize_le_iff]
    intro M hM
    have hempty : M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hadj := hM.1 he
      simp at hadj
    simp [hempty]
  · simp
  · rintro _ ⟨G, hG, rfl⟩
    exact (ncard_edgeSet_eq_zero_of_cliqueNum_le_one hG.1).le

/-- **Boundary Discrepancy 1 ($k = 0$)**: for any `s : ℕ` and `2 * s + 1 ≤ n`, no graph on `Fin n`
satisfies `G.cliqueNum ≤ 0` and `G.maxMatchingSize ≤ s`, so the admissible family is empty. -/
theorem alonFrankl_errata_empty_at_k_zero {n s : ℕ} (hn : 2 * s + 1 ≤ n) :
    {G : SimpleGraph (Fin n) | G.cliqueNum ≤ 0 ∧ G.maxMatchingSize ≤ s} = ∅ := by
  ext G
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hω _
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact absurd (Nat.le_zero.mp hω) G.cliqueNum_ne_zero_of_finite

/-- **Boundary Discrepancy 2 ($k = 1, s \ge 1$)**: for `1 ≤ s` and `2 * s + 1 ≤ n`, no tuple of
`1 - 1 = 0` split-class sizes can sum to `s`, the cross-edge formula `s * (n - s)` is strictly
positive, yet every graph on `Fin n` with `G.cliqueNum ≤ 1` has `0` edges. -/
theorem alonFrankl_errata_no_split_classes_at_k_one {n s : ℕ} (hs : 1 ≤ s)
    (hn : 2 * s + 1 ≤ n) :
    (¬ ∃ c : Fin (1 - 1) → ℕ, ∑ i, c i = s) ∧
      0 < s * (n - s) ∧
      ∀ G : SimpleGraph (Fin n), G.cliqueNum ≤ 1 → G.edgeSet.ncard = 0 := by
  refine ⟨?_, ?_, fun G hG ↦ ncard_edgeSet_eq_zero_of_cliqueNum_le_one hG⟩
  · rintro ⟨c, hc⟩
    have hzero : (∑ i : Fin (1 - 1), c i) = 0 := by simp
    omega
  · exact Nat.mul_pos hs (by omega)

/-- **Regime Witness 1 (`Fin 6`, `k = 3`, `s = 2`)**: the Alon–Frankl split-Turán graph
`alonFranklGraph 6 3 2` has `9` edges, strictly exceeding `#(turanGraph 5 3).edgeFinset = 8`, while
satisfying `cliqueNum ≤ 3` and `maxMatchingSize = 2`. -/
theorem alonFrankl_witness_fin6_split_gt_turan :
    #(turanGraph 5 3).edgeFinset = 8 ∧
      alonFranklEdgeCount 6 3 2 = 9 ∧
      #(turanGraph 5 3).edgeFinset < alonFranklEdgeCount 6 3 2 ∧
      (alonFranklGraph 6 3 2).cliqueNum ≤ 3 ∧
      (alonFranklGraph 6 3 2).maxMatchingSize = 2 := by
  refine ⟨by decide, by decide, by decide,
    cliqueNum_alonFranklGraph_le 6 2 (by omega),
    maxMatchingSize_alonFranklGraph_eq (by omega) (by omega)⟩

/-- **Regime Witness 2 (`Fin 6`, `k = 5`, `s = 2`)**: the Turán-plus-isolates graph
`turanPlusIsolatesGraph 6 5 2` has `#(turanGraph 5 5).edgeFinset = 10` edges, strictly exceeding
`alonFranklEdgeCount 6 5 2 = 9`, while satisfying `cliqueNum ≤ 5` and `maxMatchingSize = 2`. -/
theorem alonFrankl_witness_fin6_turan_gt_split :
    alonFranklEdgeCount 6 5 2 = 9 ∧
      #(turanGraph 5 5).edgeFinset = 10 ∧
      alonFranklEdgeCount 6 5 2 < #(turanGraph 5 5).edgeFinset ∧
      (turanPlusIsolatesGraph 6 5 2).cliqueNum ≤ 5 ∧
      (turanPlusIsolatesGraph 6 5 2).maxMatchingSize = 2 := by
  refine ⟨by decide, by decide, by decide,
    cliqueNum_turanPlusIsolatesGraph_le 6 2 (by omega),
    maxMatchingSize_turanPlusIsolatesGraph_eq (by omega) (by omega)⟩

end SmallParametersAndWitnesses

end Papers.arxiv_2210_15076
