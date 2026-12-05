module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sviatlana Kniahnitskaya, Michele Ortiz,
   Olivia Ramirez, Katharine Shultis, Hays Whitlatch, "Counting Power Domination Sets in
   Complete m-ary Trees", arXiv:2201.09111, https://arxiv.org/abs/2201.09111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09111.MainTheorem

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Source Discrepancy Verifications and Repairs

Formalizes constructive counterexamples and verified repairs for mathematical discrepancies in
Kniahnitskaya, Ortiz, Ramirez, Shultis, and Whitlatch (`arXiv:2201.09111`):

1. **Remark 1 (simultaneous forcing example, `main.tex` lines 133–135)**: proves generally that no
   vertex in $N_G[S]$ can ever be power-forced (`not_powerForces_of_mem_setClosedNeighborSet`),
   verifies on the three-vertex path `pathGraph 3` with $S = \{0, 2\}$ that neither $0$ nor $2$
   power-forces $1$ (`remark1_counterexample_pathGraph_three`), and records the repaired
   simultaneous-forcing example on `pathGraph 5` with $S = \{0, 4\}$
   (`simultaneous_powerForces_repair_pathGraph_five`).
2. **Lemma 3 proof remark (`main.tex` line 325)**: exhibits `lemma3Case1Set` on
   `extCompleteMaryTree 2 2` (Case 1 of Lemma 3 with $m = 2$, $S = \{q_{0,1}, q_{1,1}\}$), proving
   that $S \cup \{r\}$ is a power dominating set rather than a dominating set
   (`lemma3_case1_not_isDominatingSet_and_isPowerDominatingSet`).
3. **Section 3 total-count sequence indexing (`main.tex` lines 564–566)**: proves exact algebraic
   recurrences for `totalHelpCount`, `totalExitCount`, and `totalPowerDomCount` over all subset
   sizes, evaluates `totalPowerDomCount 2 h` for $h \in \{0, 1, 2, 3\}$ as `{1, 7, 94, 19192}`,
   and confirms that `{1, 7, 94, 19192, ...}` begins at $h = 0$ rather than $h = 1$
   (`section3_indexing_counterexample`).

## Main declarations

- **Remark 1 counterexample and repair**:
  `Papers.arxiv_2201_09111.not_powerForces_of_mem_setClosedNeighborSet`,
  `Papers.arxiv_2201_09111.remark1_counterexample_pathGraph_three`,
  `Papers.arxiv_2201_09111.simultaneous_powerForces_repair_pathGraph_five`.
- **Lemma 3 Case 1 check**:
  `Papers.arxiv_2201_09111.lemma3Case1Set`,
  `Papers.arxiv_2201_09111.lemma3_case1_not_isDominatingSet_and_isPowerDominatingSet`.
- **Total-count recurrences and Section 3 sequence**:
  `Papers.arxiv_2201_09111.totalPowerDomCount`,
  `Papers.arxiv_2201_09111.totalHelpCount`,
  `Papers.arxiv_2201_09111.totalExitCount`,
  `Papers.arxiv_2201_09111.totalPowerDomCount_eq_sum`,
  `Papers.arxiv_2201_09111.totalPowerDomCount_zero`,
  `Papers.arxiv_2201_09111.sum_range_bracketSum_eq`,
  `Papers.arxiv_2201_09111.totalHelpCount_odd`,
  `Papers.arxiv_2201_09111.totalHelpCount_even`,
  `Papers.arxiv_2201_09111.totalExitCount_odd`,
  `Papers.arxiv_2201_09111.totalExitCount_even`,
  `Papers.arxiv_2201_09111.totalPowerDomCount_even_eq`,
  `Papers.arxiv_2201_09111.totalPowerDomCount_odd_eq`,
  `Papers.arxiv_2201_09111.totalPowerDomCount_two_sequence`,
  `Papers.arxiv_2201_09111.section3_indexing_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.09111`):
- Remark 1 (lines 133–135): `not_powerForces_of_mem_setClosedNeighborSet`,
  `remark1_counterexample_pathGraph_three`, `simultaneous_powerForces_repair_pathGraph_five`.
- Lemma 3 proof, Case 1 (line 325): `lemma3Case1Set`,
  `lemma3_case1_not_isDominatingSet_and_isPowerDominatingSet`.
- Section 3 inline sequence claim (line 564): `totalPowerDomCount_two_sequence`,
  `section3_indexing_counterexample`.

## Formalization Notes

See the three discrepancies documented above and in `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_09111

open SimpleGraph

/-! ### 1. Erratum 1: Remark 1 Simultaneous Forcing Counterexample and Repair -/

section RemarkOneErratum

/-- No vertex already in the closed neighborhood `G.setClosedNeighborSet S` can be power-forced by
any vertex from `S` in `G`. -/
theorem not_powerForces_of_mem_setClosedNeighborSet {V : Type*} (G : SimpleGraph V) (S : Set V)
    (x y : V) (hy : y ∈ G.setClosedNeighborSet S) : ¬ G.PowerForces S x y := by
  rintro ⟨k, hk⟩
  exact hk.2.1 (G.setClosedNeighborSet_subset_powerDomStep S k hy)

/-- Counterexample refuting Remark 1 (`main.tex` lines 133–135): on `pathGraph 3` (`x = 0`,
`x' = 2`, `y = 1`, edges `{0, 1}` and `{2, 1}`), setting `S = {0, 2}` places `1` in `N[S]`, so
`powerDomStep {0, 2} 0 = Set.univ` and neither `0` nor `2` power-forces `1`. -/
theorem remark1_counterexample_pathGraph_three :
    (pathGraph 3).Adj 0 1 ∧ (pathGraph 3).Adj 2 1 ∧ (0 : Fin 3) ≠ 2 ∧
      (pathGraph 3).powerDomStep ({0, 2} : Set (Fin 3)) 0 = Set.univ ∧
      ¬ (pathGraph 3).PowerForces ({0, 2} : Set (Fin 3)) 0 1 ∧
      ¬ (pathGraph 3).PowerForces ({0, 2} : Set (Fin 3)) 2 1 := by
  have hmem : (1 : Fin 3) ∈ (pathGraph 3).setClosedNeighborSet ({0, 2} : Set (Fin 3)) :=
    ((pathGraph 3).mem_setClosedNeighborSet ({0, 2} : Set (Fin 3)) 1).mpr
      (Or.inr ⟨0, Or.inl rfl, by simp [pathGraph_adj]⟩)
  have huniv : (pathGraph 3).powerDomStep ({0, 2} : Set (Fin 3)) 0 = Set.univ := by
    ext v
    simp only [powerDomStep_zero, mem_setClosedNeighborSet, Set.mem_univ, iff_true]
    fin_cases v
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨0, Or.inl rfl, by simp [pathGraph_adj]⟩
    · exact Or.inl (Or.inr rfl)
  exact ⟨by simp [pathGraph_adj], by simp [pathGraph_adj], by decide, huniv,
    not_powerForces_of_mem_setClosedNeighborSet (pathGraph 3) {0, 2} 0 1 hmem,
    not_powerForces_of_mem_setClosedNeighborSet (pathGraph 3) {0, 2} 2 1 hmem⟩

/-- Repaired simultaneous forcing witness (`main.tex` lines 133–135): subdividing both edges to
`pathGraph 5` with `S = {0, 4}` yields simultaneous forcing `1 → 2` and `3 → 2`. -/
theorem simultaneous_powerForces_repair_pathGraph_five :
    (1 : Fin 5) ≠ 3 ∧
      (pathGraph 5).PowerForces ({0, 4} : Set (Fin 5)) 1 2 ∧
      (pathGraph 5).PowerForces ({0, 4} : Set (Fin 5)) 3 2 :=
  ⟨by decide, powerForces_pathGraph_five_one_two, powerForces_pathGraph_five_three_two⟩

end RemarkOneErratum

/-! ### 2. Lemma 3 Case 1 Remark: Power Domination vs Domination -/

section LemmaThreeRemark

/-- The set $S \cup \{r\}$ from Case 1 of Lemma 3 on `extCompleteMaryTree 2 2` with
$S = \{q_{0,1}, q_{1,1}\}$. -/
def lemma3Case1Set : Set (Option (CompleteMaryVert 2 2)) :=
  { some (completeMaryRoot 2 2),
    some (completeMaryChild 0 (completeMaryChild 1 (completeMaryRoot 2 0))),
    some (completeMaryChild 1 (completeMaryChild 1 (completeMaryRoot 2 0))) }

/-- In Case 1 of Lemma 3 (`main.tex` line 325), `lemma3Case1Set` ($S \cup \{r\}$) is a power
dominating set of `extCompleteMaryTree 2 2`, but not a dominating set (omitted leaves `q_{0,0}`
and `q_{1,0}` lie outside $N[S \cup \{r\}]$). -/
theorem lemma3_case1_not_isDominatingSet_and_isPowerDominatingSet :
    ¬ (extCompleteMaryTree 2 2).IsDominatingSet lemma3Case1Set ∧
      (extCompleteMaryTree 2 2).IsPowerDominatingSet lemma3Case1Set := by
  refine ⟨?_, ?_⟩
  · intro hdom
    let q00 : Option (CompleteMaryVert 2 2) :=
      some (completeMaryChild 0 (completeMaryChild 0 (completeMaryRoot 2 0)))
    have hq00_not : q00 ∉ lemma3Case1Set := by
      simp [q00, lemma3Case1Set]
    obtain ⟨v, hv, hadj⟩ := hdom q00 hq00_not
    simp only [lemma3Case1Set, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · simp [q00, extCompleteMaryTree_adj_some_some] at hadj
    · simp only [q00, extCompleteMaryTree_adj_some_some, completeMaryTree_adj_child_child] at hadj
      simp at hadj
    · simp only [q00, extCompleteMaryTree_adj_some_some, completeMaryTree_adj_child_child] at hadj
      simp at hadj
  · refine isPowerDominatingSet_extSucc_of_root_mem (by simp [lemma3Case1Set]) fun i ↦ ?_
    have hsub : insert none ((extMarySubtreeEmbed 2 1 i) ⁻¹' lemma3Case1Set) =
        insert none ({some (completeMaryChild 1 (completeMaryRoot 2 0))} :
          Set (Option (CompleteMaryVert 2 1))) := by
      ext x
      cases x with
      | none => simp
      | some v =>
        simp only [Set.mem_insert_iff, reduceCtorEq, Set.mem_preimage, extMarySubtreeEmbed_some,
          Set.mem_singleton_iff, false_or, Option.some.injEq]
        simp only [lemma3Case1Set, Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq]
        constructor
        · rintro (h | h | h)
          · exact absurd h (completeMaryChild_ne_root _ _)
          · rcases completeMaryChild_inj.mp h with ⟨hi, rfl⟩
            rfl
          · rcases completeMaryChild_inj.mp h with ⟨hi, rfl⟩
            rfl
        · rintro rfl
          fin_cases i
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
    rw [hsub]
    have hII : IsTypeII 2 1
        ({some (completeMaryChild 1 (completeMaryRoot 2 0))} :
          Set (Option (CompleteMaryVert 2 1))) := by
      rw [isTypeII_one_iff 2 (by decide) (by simp)]
      refine ⟨by simp, 0, by simp, fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exfalso; apply hj; simp
    exact hII.isPowerDominatingSet_insert

end LemmaThreeRemark

/-! ### 3. Erratum 2: Total Power Domination Counts and Section 3 Sequence Indexing -/

section SectionThreeErratum

/-- Total number of power dominating sets (of any cardinality) in `completeMaryTree m h`. -/
noncomputable def totalPowerDomCount (m h : ℕ) : ℕ :=
  (completeMaryTree m h).powerDominatingFinsets.card

/-- Total number of Type II subsets (of any cardinality) in `extCompleteMaryTree m h`. -/
noncomputable def totalHelpCount (m h : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card (CompleteMaryVert m h) + 1), helpCount m h (k : ℤ)

/-- Total number of Type I subsets (of any cardinality) in `extCompleteMaryTree m h`. -/
noncomputable def totalExitCount (m h : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card (CompleteMaryVert m h) + 1), exitCount m h (k : ℤ)

/-- `totalPowerDomCount m h` equals the sum of `(completeMaryTree m h).powerDomCount k` over all
cardinalities `0 ≤ k ≤ |V(T_{m,h})|`. -/
theorem totalPowerDomCount_eq_sum (m h : ℕ) :
    totalPowerDomCount m h =
      ∑ k ∈ Finset.range (Fintype.card (CompleteMaryVert m h) + 1),
        (completeMaryTree m h).powerDomCount k := by
  classical
  rw [totalPowerDomCount]
  have hmaps : Set.MapsTo Finset.card
      ((completeMaryTree m h).powerDominatingFinsets : Set (Finset (CompleteMaryVert m h)))
      (Finset.range (Fintype.card (CompleteMaryVert m h) + 1)) := fun S _ ↦ by
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.card_le_univ S
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [powerDomCount_def]
  congr 1

/-- At height `0`, the unique nonempty subset is power dominating, so `totalPowerDomCount m 0 = 1`.
-/
theorem totalPowerDomCount_zero (m : ℕ) : totalPowerDomCount m 0 = 1 := by
  rw [totalPowerDomCount_eq_sum, card_completeMaryVert_zero, Finset.sum_range_succ,
    Finset.sum_range_one, powerDomCount_zero_of_nonempty, zero_add]
  simpa [card_completeMaryVert_zero] using (completeMaryTree m 0).powerDomCount_card_univ

private lemma card_le_card_of_notMem_none {α : Type*} [Fintype α] {S : Finset (Option α)}
    (hnone : none ∉ S) : S.card ≤ Fintype.card α := by
  have hsub : S ⊆ (Finset.univ : Finset α).map Function.Embedding.some :=
    fun x hx ↦ by
      cases x with
      | none => exact absurd hx hnone
      | some a => exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
  exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_map, Finset.card_univ])

private lemma helpCount_eq_zero_of_card_lt {m h k : ℕ}
    (hk : Fintype.card (CompleteMaryVert m h) < k) : helpCount m h (k : ℤ) = 0 := by
  rw [helpCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨hII, hc⟩ := (mem_typeIIFinsets m h (k : ℤ) S).mp hS
  have hle := card_le_card_of_notMem_none hII.notMem_none
  have hcNat : S.card = k := Int.ofNat.inj hc
  omega

private lemma exitCount_eq_zero_of_card_lt {m h k : ℕ}
    (hk : Fintype.card (CompleteMaryVert m h) < k) : exitCount m h (k : ℤ) = 0 := by
  rw [exitCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨hI, hc⟩ := (mem_typeIFinsets m h (k : ℤ) S).mp hS
  have hle := card_le_card_of_notMem_none hI.notMem_none
  have hcNat : S.card = k := Int.ofNat.inj hc
  omega

private lemma sum_range_finAntidiagonal_eq_pow (w : ℤ → ℕ) (M r N : ℕ)
    (hw : ∀ n : ℕ, M < n → w (n : ℤ) = 0) (hrN : r * M ≤ N) :
    ∑ n ∈ Finset.range (N + 1),
      ∑ c ∈ Finset.finAntidiagonal r n, ∏ i : Fin r, w (c i : ℤ) =
      (∑ x ∈ Finset.range (M + 1), w (x : ℤ)) ^ r := by
  classical
  let Q : Finset (Fin r → ℕ) :=
    (Fintype.piFinset fun _ : Fin r ↦ Finset.range (N + 1)).filter fun c ↦ ∑ i, c i ≤ N
  let P : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ Finset.range (M + 1)
  have hQ :
      ∑ n ∈ Finset.range (N + 1),
        ∑ c ∈ Finset.finAntidiagonal r n, ∏ i : Fin r, w (c i : ℤ) =
        ∑ c ∈ Q, ∏ i : Fin r, w (c i : ℤ) := by
    have hsig :
        ∑ n ∈ Finset.range (N + 1),
          ∑ c ∈ Finset.finAntidiagonal r n, ∏ i : Fin r, w (c i : ℤ) =
          ∑ p ∈ (Finset.range (N + 1)).sigma (fun n ↦ Finset.finAntidiagonal r n),
            ∏ i : Fin r, w (p.2 i : ℤ) :=
      (Finset.sum_sigma (Finset.range (N + 1)) (fun n ↦ Finset.finAntidiagonal r n)
        (fun p ↦ ∏ i : Fin r, w (p.2 i : ℤ))).symm
    rw [hsig]
    refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
      (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_finAntidiagonal] at hp
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ Finset.mem_range.mpr ?_, by omega⟩
      have hle : p.2 i ≤ ∑ j : Fin r, p.2 j :=
        Finset.single_le_sum (f := p.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    · have h1 : p₁.1 = ∑ i, p₁.2 i :=
        (Finset.mem_finAntidiagonal.mp (Finset.mem_sigma.mp hp₁).2).symm
      have h2 : p₂.1 = ∑ i, p₂.2 i :=
        (Finset.mem_finAntidiagonal.mp (Finset.mem_sigma.mp hp₂).2).symm
      exact Sigma.ext (by rw [h1, h2, hEq]) (heq_of_eq hEq)
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hc
      refine ⟨⟨∑ i, c i, c⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc.2), Finset.mem_finAntidiagonal.mpr rfl⟩, rfl⟩
  have hPQ : P ⊆ Q := fun c hc ↦ by
    rw [Fintype.mem_piFinset] at hc
    have hsum : ∑ i : Fin r, c i ≤ N := by
      calc ∑ i : Fin r, c i ≤ ∑ _ : Fin r, M :=
            Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc i))
        _ = r * M := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ N := hrN
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_range.mpr ?_, hsum⟩
    have hle : c i ≤ ∑ j : Fin r, c j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (hle.trans hsum)
  have hzero : ∀ c ∈ Q, c ∉ P → (∏ i : Fin r, w (c i : ℤ)) = 0 := fun c _ hcP ↦ by
    rw [Fintype.mem_piFinset] at hcP
    push Not at hcP
    obtain ⟨i, hi⟩ := hcP
    rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hw (c i) hi)
  rw [hQ, ← Finset.sum_subset hPQ hzero, Finset.sum_pow']

/-- Total sum of `bracketSum m h l n` over `0 ≤ n ≤ N` equals
`m.choose l * (totalHelpCount m h) ^ l * (totalExitCount m h) ^ (m - l)` whenever `l ≤ m` and
`m * Fintype.card (CompleteMaryVert m h) ≤ N`. -/
theorem sum_range_bracketSum_eq (m h : ℕ) {l : ℕ} (hl : l ≤ m) {N : ℕ}
    (hN : m * Fintype.card (CompleteMaryVert m h) ≤ N) :
    ∑ n ∈ Finset.range (N + 1), bracketSum m h l (n : ℤ) =
      m.choose l * (totalHelpCount m h) ^ l * (totalExitCount m h) ^ (m - l) := by
  classical
  let M := Fintype.card (CompleteMaryVert m h)
  let f : ℕ → ℕ :=
    fun p ↦ ∑ c₁ ∈ Finset.finAntidiagonal l p, ∏ i : Fin l, helpCount m h (c₁ i : ℤ)
  let g : ℕ → ℕ :=
    fun q ↦ ∑ c₂ ∈ Finset.finAntidiagonal (m - l) q, ∏ j : Fin (m - l), exitCount m h (c₂ j : ℤ)
  have hf_zero : ∀ p : ℕ, l * M < p → f p = 0 := fun p hp ↦ by
    refine Finset.sum_eq_zero fun c₁ hc₁ ↦ ?_
    have hsum : ∑ i : Fin l, c₁ i = p := Finset.mem_finAntidiagonal.mp hc₁
    by_contra hnz
    have hle : ∀ i : Fin l, c₁ i ≤ M := fun i ↦ by
      by_contra hlt
      exact hnz (Finset.prod_eq_zero (Finset.mem_univ i) (helpCount_eq_zero_of_card_lt (by omega)))
    have hsum_le : ∑ i : Fin l, c₁ i ≤ l * M := by
      calc ∑ i : Fin l, c₁ i ≤ ∑ _ : Fin l, M := Finset.sum_le_sum fun i _ ↦ hle i
        _ = l * M := by simp [Finset.sum_const, smul_eq_mul]
    omega
  have hg_zero : ∀ q : ℕ, (m - l) * M < q → g q = 0 := fun q hq ↦ by
    refine Finset.sum_eq_zero fun c₂ hc₂ ↦ ?_
    have hsum : ∑ j : Fin (m - l), c₂ j = q := Finset.mem_finAntidiagonal.mp hc₂
    by_contra hnz
    have hle : ∀ j : Fin (m - l), c₂ j ≤ M := fun j ↦ by
      by_contra hlt
      exact hnz (Finset.prod_eq_zero (Finset.mem_univ j) (exitCount_eq_zero_of_card_lt (by omega)))
    have hsum_le : ∑ j : Fin (m - l), c₂ j ≤ (m - l) * M := by
      calc ∑ j : Fin (m - l), c₂ j ≤ ∑ _ : Fin (m - l), M := Finset.sum_le_sum fun j _ ↦ hle j
        _ = (m - l) * M := by simp [Finset.sum_const, smul_eq_mul]
    omega
  have hcongr :
      ∑ n ∈ Finset.range (N + 1), bracketSum m h l (n : ℤ) =
        m.choose l *
          ∑ n ∈ Finset.range (N + 1), ∑ pq ∈ Finset.antidiagonal n, f pq.1 * g pq.2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ bracketSum_eq_choose_mul_sum_antidiagonal m h hl n
  let R : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun pq ↦ pq.1 + pq.2 ≤ N
  let S : Finset (ℕ × ℕ) := Finset.range (l * M + 1) ×ˢ Finset.range ((m - l) * M + 1)
  have hR :
      ∑ n ∈ Finset.range (N + 1), ∑ pq ∈ Finset.antidiagonal n, f pq.1 * g pq.2 =
        ∑ pq ∈ R, f pq.1 * g pq.2 := by
    have hsig :
        ∑ n ∈ Finset.range (N + 1), ∑ pq ∈ Finset.antidiagonal n, f pq.1 * g pq.2 =
          ∑ s ∈ (Finset.range (N + 1)).sigma Finset.antidiagonal, f s.2.1 * g s.2.2 :=
      (Finset.sum_sigma (Finset.range (N + 1)) Finset.antidiagonal
        (fun s ↦ f s.2.1 * g s.2.2)).symm
    rw [hsig]
    refine Finset.sum_bij (fun s _ ↦ s.2) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_)
      (fun pq hpq ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · have h1 : s₁.1 = s₁.2.1 + s₁.2.2 :=
        (Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs₁).2).symm
      have h2 : s₂.1 = s₂.2.1 + s₂.2.2 :=
        (Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs₂).2).symm
      exact Sigma.ext (by rw [h1, h2, hEq]) (heq_of_eq hEq)
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      refine ⟨⟨pq.1 + pq.2, pq⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpq.2), Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩
  have hm_sum : l * M + (m - l) * M = m * M := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hl]
  have hN' : m * M ≤ N := hN
  have hlN : l * M ≤ m * M := Nat.mul_le_mul_right M hl
  have hmlN : (m - l) * M ≤ m * M := Nat.mul_le_mul_right M (Nat.sub_le m l)
  have hSR : S ⊆ R := fun pq hpq ↦ by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hzero_pair : ∀ pq ∈ R, pq ∉ S → f pq.1 * g pq.2 = 0 := fun pq _ hpq ↦ by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or,
      Nat.lt_succ_iff, Nat.lt_succ_iff, not_le, not_le] at hpq
    rcases hpq with hp | hq
    · rw [hf_zero pq.1 hp, zero_mul]
    · rw [hg_zero pq.2 hq, mul_zero]
  rw [hcongr, hR, ← Finset.sum_subset hSR hzero_pair, Finset.sum_product, ← Finset.sum_mul_sum]
  have hf_sum : ∑ p ∈ Finset.range (l * M + 1), f p = (totalHelpCount m h) ^ l :=
    sum_range_finAntidiagonal_eq_pow (helpCount m h) M l (l * M)
      (fun n hn ↦ helpCount_eq_zero_of_card_lt hn) le_rfl
  have hg_sum : ∑ q ∈ Finset.range ((m - l) * M + 1), g q = (totalExitCount m h) ^ (m - l) :=
    sum_range_finAntidiagonal_eq_pow (exitCount m h) M (m - l) ((m - l) * M)
      (fun n hn ↦ exitCount_eq_zero_of_card_lt hn) le_rfl
  rw [hf_sum, hg_sum, mul_assoc]

/-- Base height-`0` total Type II count: `totalHelpCount m 0 = 1`. -/
theorem totalHelpCount_zero (m : ℕ) : totalHelpCount m 0 = 1 := by
  rw [totalHelpCount, card_completeMaryVert_zero, Finset.sum_range_succ, Finset.sum_range_one]
  simp [helpCount_zero]

/-- Base height-`0` total Type I count: `totalExitCount m 0 = 1`. -/
theorem totalExitCount_zero (m : ℕ) : totalExitCount m 0 = 1 := by
  rw [totalExitCount, card_completeMaryVert_zero, Finset.sum_range_succ, Finset.sum_range_one]
  simp [exitCount_zero]

private lemma sum_bracketSum_succ_shift (m h l : ℕ) (hl : l ≤ m) :
    ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h) + 1),
      bracketSum m h l ((k : ℤ) - 1) =
      m.choose l * (totalHelpCount m h) ^ l * (totalExitCount m h) ^ (m - l) := by
  rw [Finset.sum_range_succ', Int.natCast_zero, zero_sub, bracketSum_of_neg _ _ _ (by decide),
    add_zero]
  have hcongr :
      ∑ x ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h)),
        bracketSum m h l (((x + 1 : ℕ) : ℤ) - 1) =
        ∑ x ∈ Finset.range (m * Fintype.card (CompleteMaryVert m h) + 1),
          bracketSum m h l (x : ℤ) := by
    rw [show 1 + m * Fintype.card (CompleteMaryVert m h) =
      m * Fintype.card (CompleteMaryVert m h) + 1 from Nat.add_comm _ _]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    omega
  rw [hcongr]
  exact sum_range_bracketSum_eq m h hl le_rfl

private lemma sum_all_bracketSum_succ_shift (m h : ℕ) :
    ∑ l ∈ Finset.range (m + 1),
      ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h) + 1),
        bracketSum m h l ((k : ℤ) - 1) =
      (totalHelpCount m h + totalExitCount m h) ^ m := by
  have hsum :
      ∑ l ∈ Finset.range (m + 1),
        ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h) + 1),
          bracketSum m h l ((k : ℤ) - 1) =
        ∑ l ∈ Finset.range (m + 1),
          m.choose l * (totalHelpCount m h) ^ l * (totalExitCount m h) ^ (m - l) :=
    Finset.sum_congr rfl fun l hl ↦
      sum_bracketSum_succ_shift m h l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  rw [hsum, add_pow]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Nat.cast_id]
  ring

/-- Odd-height total Type II recurrence (`2 ≤ m`, `1 ≤ h` odd). -/
theorem totalHelpCount_odd (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (hodd : Odd h) :
    totalHelpCount m h = m * totalHelpCount m (h - 1) * (totalExitCount m (h - 1)) ^ (m - 1) := by
  cases h with
  | zero => omega
  | succ h' =>
    rw [totalHelpCount, card_completeMaryVert_succ, Nat.add_sub_cancel]
    have hcongr :
        ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
          helpCount m (h' + 1) (k : ℤ) =
          ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
            bracketSum m h' 1 (k : ℤ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [helpCount_odd m hm hh hodd (k : ℤ), Nat.add_sub_cancel]
    rw [hcongr, sum_range_bracketSum_eq m h' (by omega) (by omega), Nat.choose_one_right, pow_one]

/-- Even-height total Type II recurrence (`2 ≤ m`, `1 ≤ h` even). -/
theorem totalHelpCount_even (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (heven : Even h) :
    totalHelpCount m h = (totalHelpCount m (h - 1)) ^ m := by
  cases h with
  | zero => omega
  | succ h' =>
    rw [totalHelpCount, card_completeMaryVert_succ, Nat.add_sub_cancel]
    have hcongr :
        ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
          helpCount m (h' + 1) (k : ℤ) =
          ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
            bracketSum m h' m (k : ℤ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [helpCount_even m hm hh heven (k : ℤ), Nat.add_sub_cancel]
    rw [hcongr, sum_range_bracketSum_eq m h' le_rfl (by omega), Nat.choose_self, Nat.sub_self,
      pow_zero, one_mul, mul_one]

/-- Odd-height total Type I recurrence (`2 ≤ m`, `1 ≤ h` odd). -/
theorem totalExitCount_odd (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (hodd : Odd h) :
    totalExitCount m h =
      (totalExitCount m (h - 1)) ^ m +
        (totalHelpCount m (h - 1) + totalExitCount m (h - 1)) ^ m := by
  cases h with
  | zero => omega
  | succ h' =>
    rw [totalExitCount, card_completeMaryVert_succ, Nat.add_sub_cancel]
    have hcongr :
        ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
          exitCount m (h' + 1) (k : ℤ) =
          (∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
            bracketSum m h' 0 (k : ℤ)) +
            ∑ l ∈ Finset.range (m + 1),
              ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
                bracketSum m h' l ((k : ℤ) - 1) := by
      have hexp :
          ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
            exitCount m (h' + 1) (k : ℤ) =
            ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
              (bracketSum m h' 0 (k : ℤ) +
                ∑ l ∈ Finset.range (m + 1), bracketSum m h' l ((k : ℤ) - 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [exitCount_odd m hm hh hodd (k : ℤ), Nat.add_sub_cancel]
      rw [hexp, Finset.sum_add_distrib, Finset.sum_comm]
    rw [hcongr, sum_range_bracketSum_eq m h' (Nat.zero_le m) (by omega),
      sum_all_bracketSum_succ_shift m h', Nat.choose_zero_right, pow_zero, Nat.sub_zero,
      one_mul, one_mul]

/-- Even-height total Type I recurrence (`2 ≤ m`, `1 ≤ h` even). -/
theorem totalExitCount_even (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (heven : Even h) :
    totalExitCount m h =
      (∑ l ∈ Finset.range m,
          m.choose l * (totalHelpCount m (h - 1)) ^ l * (totalExitCount m (h - 1)) ^ (m - l)) +
        (totalHelpCount m (h - 1) + totalExitCount m (h - 1)) ^ m := by
  cases h with
  | zero => omega
  | succ h' =>
    rw [totalExitCount, card_completeMaryVert_succ, Nat.add_sub_cancel]
    have hcongr :
        ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
          exitCount m (h' + 1) (k : ℤ) =
          (∑ l ∈ Finset.range m,
            ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
              bracketSum m h' l (k : ℤ)) +
            ∑ l ∈ Finset.range (m + 1),
              ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
                bracketSum m h' l ((k : ℤ) - 1) := by
      have hexp :
          ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
            exitCount m (h' + 1) (k : ℤ) =
            ∑ k ∈ Finset.range (1 + m * Fintype.card (CompleteMaryVert m h') + 1),
              ((∑ l ∈ Finset.range m, bracketSum m h' l (k : ℤ)) +
                ∑ l ∈ Finset.range (m + 1), bracketSum m h' l ((k : ℤ) - 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [exitCount_even m hm hh heven (k : ℤ), Nat.add_sub_cancel]
      rw [hexp, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      exact Finset.sum_comm
    rw [hcongr, sum_all_bracketSum_succ_shift m h']
    congr 1
    exact Finset.sum_congr rfl fun l hl ↦
      sum_range_bracketSum_eq m h' (Finset.mem_range.mp hl).le (by omega)

/-- At positive even height `h`, `totalPowerDomCount m h = totalExitCount m h`. -/
theorem totalPowerDomCount_even_eq (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (heven : Even h) :
    totalPowerDomCount m h = totalExitCount m h := by
  rw [totalPowerDomCount_eq_sum, totalExitCount]
  exact Finset.sum_congr rfl fun k _ ↦
    powerDomCount_completeMaryTree_even_eq_exitCount m hm hh heven k

/-- At positive odd height `h`, `totalPowerDomCount m h = totalExitCount m h + totalHelpCount m h`.
-/
theorem totalPowerDomCount_odd_eq (m : ℕ) (hm : 2 ≤ m) {h : ℕ} (hh : 1 ≤ h) (hodd : Odd h) :
    totalPowerDomCount m h = totalExitCount m h + totalHelpCount m h := by
  rw [totalPowerDomCount_eq_sum, totalExitCount, totalHelpCount, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦
    powerDomCount_completeMaryTree_odd_eq_exitCount_add_helpCount m hm hh hodd k

/-- Exact values of `totalPowerDomCount 2 h` for `h ∈ {0, 1, 2, 3}`:
`1, 7, 94, 19192`. -/
theorem totalPowerDomCount_two_sequence :
    totalPowerDomCount 2 0 = 1 ∧
      totalPowerDomCount 2 1 = 7 ∧
      totalPowerDomCount 2 2 = 94 ∧
      totalPowerDomCount 2 3 = 19192 := by
  have hH0 : totalHelpCount 2 0 = 1 := totalHelpCount_zero 2
  have hE0 : totalExitCount 2 0 = 1 := totalExitCount_zero 2
  have hH1 : totalHelpCount 2 1 = 2 := by
    rw [totalHelpCount_odd 2 (by decide) (by decide) (by decide), hH0, hE0]
    decide
  have hE1 : totalExitCount 2 1 = 5 := by
    rw [totalExitCount_odd 2 (by decide) (by decide) (by decide), hH0, hE0]
    decide
  have hH2 : totalHelpCount 2 2 = 4 := by
    rw [totalHelpCount_even 2 (by decide) (by decide) (by decide), hH1]
    decide
  have hE2 : totalExitCount 2 2 = 94 := by
    rw [totalExitCount_even 2 (by decide) (by decide) (by decide), Finset.sum_range_succ,
      Finset.sum_range_one, hH1, hE1]
    decide
  have hH3 : totalHelpCount 2 3 = 752 := by
    rw [totalHelpCount_odd 2 (by decide) (by decide) (by decide), hH2, hE2]
    decide
  have hE3 : totalExitCount 2 3 = 18440 := by
    rw [totalExitCount_odd 2 (by decide) (by decide) (by decide), hH2, hE2]
    decide
  refine ⟨totalPowerDomCount_zero 2, ?_, ?_, ?_⟩
  · rw [totalPowerDomCount_odd_eq 2 (by decide) (by decide) (by decide), hE1, hH1]
  · rw [totalPowerDomCount_even_eq 2 (by decide) (by decide) (by decide), hE2]
  · rw [totalPowerDomCount_odd_eq 2 (by decide) (by decide) (by decide), hE3, hH3]

/-- Discrepancy in Section 3 (`main.tex` lines 564–566): the sequence `{1, 7, 94, 19192, ...}`
begins at height `h = 0` (`totalPowerDomCount 2 0 = 1`), whereas for `h = 1` the count is `7 ≠ 1`.
-/
theorem section3_indexing_counterexample :
    totalPowerDomCount 2 1 ≠ 1 ∧ totalPowerDomCount 2 1 = 7 := by
  have hseq := totalPowerDomCount_two_sequence
  exact ⟨by omega, hseq.2.1⟩

end SectionThreeErratum

end Papers.arxiv_2201_09111
