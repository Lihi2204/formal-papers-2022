module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiyou Li, Sicheng Zhao, "Combinatorial
   meaning of the number of the even parts in a partition of $n$ into distinct parts",
   arXiv:2207.03661, https://arxiv.org/abs/2207.03661. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03661.CombinatorialProof

/-!
# Worked Examples under Glaisher's Bijection (`arXiv:2207.03661`)

This module formalizes the concrete numerical partition examples from Section 1 and Section 3 of:

- **Title**: *Combinatorial meaning of the number of the even parts in a partition of $n$ into
  distinct parts*
- **Authors**: Jiyou Li, Sicheng Zhao
- **Source**: `arXiv:2207.03661` (2022)

## Main declarations

- `Papers.arxiv_2207_03661.example_134_glaisher`: verifies that Glaisher's map sends the
  distinct partition `{12, 7, 6, 5, 3}` of `33` to the odd partition `{7, 5, 3_7}`.
- `Papers.arxiv_2207_03661.example_351`: verifies the two examples for `equivBOddPrimeCOdd`
  under Glaisher's bijection (`{3, 2_3, 1_2} ↦ {3_3, 2}` at `n = 11` and
  `{5, 3_2, 2} ↦ {6, 5, 1_2}` at `n = 13`).
- `Papers.arxiv_2207_03661.example_375_and_379`: verifies the two examples for
  `equivBOddPrimeBEvenPrimeSumDistinctEven` under Glaisher's bijection
  (`{5, 2_3, 1_3} ↦ Sum.inl {5, 2_4, 1}` at `n = 14` and `{5, 3_2, 2} ↦ Sum.inr ({6, 5, 2}, 2)`
  at `n = 13`).
- `Papers.arxiv_2207_03661.example_377_discrepancy_and_repair`: verifies the example calculation
  discrepancy at `n = 24` (`6 ∈ φ({3_2}) = {6}`, `¬ ({6, 6} : Multiset ℕ).Nodup`,
  `θ({6_3, 3_2}) = Sum.inl {6_4}`, and `θ({6, 3_6}) = Sum.inl {6_2, 3_4}`).
- `Papers.arxiv_2207_03661.example_377_branch2_witness`: verifies the Branch 2 example at
  `n = 24` from `README.md#formalization-notes` (`θ({6_3, 5, 1}) = Sum.inl {6_2, 5, 3_2, 1}`).

## Source correspondence

- `main.tex:133-135`: `example_134_glaisher`.
- `main.tex:351`: `example_351`.
- `main.tex:375, 379`: `example_375_and_379`.
- `main.tex:377`: `example_377_discrepancy_and_repair`, `example_377_branch2_witness`.

## Formalization Notes

- `main.tex:377` (`arXiv:2207.03661`): In the worked example $\lambda = \{6_3, 3_2\}$ of $24$,
  the text states that $\varphi(\{3_2\}) = \{6\}$ does not include $6$ as a part and evaluates
  $\{6_2\} + \varphi^{-1}(\{6, 6\}) = \{6_2, 3_4\}$. Since $6 \in \{6\}$, Case 1 of eq. (8)
  applies instead of Case 2 (and $\{6, 6\}$ is not a distinct partition), giving
  $\theta(\{6_3, 3_2\}) = \{6_4\}$, whereas the partition mapping to $\{6_2, 3_4\}$ is
  $\{6, 3_6\}$; see `example_377_discrepancy_and_repair`, `example_377_branch2_witness`, and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_03661

open scoped Finset

private def mkPart {n : ℕ} (l : List ℕ) (hl : l.sum = n) (hpos : ∀ x ∈ l, 0 < x) :
    n.Partition where
  parts := (l : Multiset ℕ)
  parts_pos hx := hpos _ hx
  parts_sum := by simpa using hl

private theorem glaisherContract_pair (a b : ℕ) {s : Multiset ℕ} (hne : a ≠ b)
    (hf : s.toFinset = {a, b}) :
    Nat.Partition.glaisherContractParts 2 s =
      Nat.Partition.glaisherContractAt 2 a (s.count a) +
        Nat.Partition.glaisherContractAt 2 b (s.count b) := by
  rw [Nat.Partition.glaisherContractParts_def, hf, Finset.sum_pair hne]

private theorem glaisherContract_singleton (a : ℕ) {s : Multiset ℕ}
    (hf : s.toFinset = {a}) :
    Nat.Partition.glaisherContractParts 2 s =
      Nat.Partition.glaisherContractAt 2 a (s.count a) := by
  rw [Nat.Partition.glaisherContractParts_def, hf, Finset.sum_singleton]

private theorem glaisherContract_3_1_1 :
    Nat.Partition.glaisherContractParts 2 {3, 1, 1} = {3, 2} := by
  rw [glaisherContract_pair 3 1 (by decide) (by decide)]
  simp only [Nat.Partition.glaisherContractAt_def]; decide

private theorem glaisherContract_5_3_3 :
    Nat.Partition.glaisherContractParts 2 {5, 3, 3} = {6, 5} := by
  rw [glaisherContract_pair 5 3 (by decide) (by decide)]
  simp only [Nat.Partition.glaisherContractAt_def]; decide

private theorem glaisherContract_5_1_1_1 :
    Nat.Partition.glaisherContractParts 2 {5, 1, 1, 1} = {5, 2, 1} := by
  rw [glaisherContract_pair 5 1 (by decide) (by decide)]
  simp only [Nat.Partition.glaisherContractAt_def]; decide

private theorem glaisherContract_3_3 :
    Nat.Partition.glaisherContractParts 2 {3, 3} = {6} := by
  rw [glaisherContract_singleton 3 (by decide)]
  simp only [Nat.Partition.glaisherContractAt_def]; decide

private theorem glaisherContract_3_six :
    Nat.Partition.glaisherContractParts 2 {3, 3, 3, 3, 3, 3} = {12, 6} := by
  rw [glaisherContract_singleton 3 (by decide)]
  simp only [Nat.Partition.glaisherContractAt_def]; decide

private theorem splitBase_two {k r x : ℕ} (hx : 0 < x) (h : 2 ^ k * r = x) (hr : ¬ 2 ∣ r) :
    Nat.splitBase 2 x = (k, r) :=
  Nat.splitBase_eq_of_pow_mul (by omega) hx h hr

private theorem glaisherExpand_5_1 :
    Nat.Partition.glaisherExpandParts 2 (5 ::ₘ 1 ::ₘ 0) = {5, 1} := by
  rw [Nat.Partition.glaisherExpandParts_cons, Nat.Partition.glaisherExpandParts_cons,
    Nat.Partition.glaisherExpandParts_zero,
    splitBase_two (k := 0) (r := 5) (by omega) (by norm_num) (by decide),
    splitBase_two (k := 0) (r := 1) (by omega) (by norm_num) (by decide)]
  decide

private theorem glaisherExpand_12 :
    Nat.Partition.glaisherExpandParts 2 (12 ::ₘ 0) = {3, 3, 3, 3} := by
  rw [Nat.Partition.glaisherExpandParts_cons, Nat.Partition.glaisherExpandParts_zero,
    splitBase_two (k := 2) (r := 3) (by omega) (by norm_num) (by decide)]
  decide

private theorem glaisher_oddSubpartition_parts {n : ℕ} {p : n.Partition}
    (hp : HasUniqueEvenPart p) {μ_parts D_parts : Multiset ℕ}
    (hsub : p.parts.filter (fun x ↦ ¬ Even x) = μ_parts)
    (hcontract : Nat.Partition.glaisherContractParts 2 μ_parts = D_parts) :
    (Nat.Partition.glaisherOddDistinctEquiv
      (n - p.parts.count (uniqueEvenPart p) * uniqueEvenPart p)
      (oddSubpartition hp)).1.parts = D_parts := by
  rw [Nat.Partition.glaisherOddDistinctEquiv_parts, oddSubpartition_parts, hsub, hcontract]

private theorem sum_inl_glaisher_case1 {n : ℕ} (e m : ℕ)
    (p : {p : n.Partition // p ∈ uniqueEvenOddMult n})
    (hue : uniqueEvenPart p.1 = e) (hcnt : p.1.parts.count e = m)
    {μ_parts D_parts rest_parts : Multiset ℕ}
    (hsub : p.1.parts.filter (fun x ↦ ¬ Even x) = μ_parts)
    (hcontract : Nat.Partition.glaisherContractParts 2 μ_parts = D_parts)
    (he_mem : e ∈ D_parts)
    (hexp : Nat.Partition.glaisherExpandParts 2 (D_parts.erase e) = rest_parts) :
    Sum.map (fun q ↦ q.1.parts) (fun x ↦ (x.1.1.parts, x.1.2))
      (equivBOddPrimeBEvenPrimeSumDistinctEven Nat.Partition.glaisherOddDistinctEquiv n p) =
      Sum.inl (Multiset.replicate (m + 1) e + rest_parts) := by
  have hp := (mem_uniqueEvenOddMult.mp p.2).1
  have hD := glaisher_oddSubpartition_parts hp hsub hcontract
  have he_in : uniqueEvenPart p.1 ∈ (Nat.Partition.glaisherOddDistinctEquiv
      (n - p.1.parts.count (uniqueEvenPart p.1) * uniqueEvenPart p.1)
      (oddSubpartition hp)).1.parts := by rw [hD, hue]; exact he_mem
  rw [equivBOddPrimeBEvenPrimeSumDistinctEven_apply]
  split_ifs with he
  · have hinv : ((Nat.Partition.glaisherOddDistinctEquiv
        ((n - p.1.parts.count (uniqueEvenPart p.1) * uniqueEvenPart p.1) -
          uniqueEvenPart p.1)).symm (eraseDistinctPart
            (Nat.Partition.glaisherOddDistinctEquiv
              (n - p.1.parts.count (uniqueEvenPart p.1) * uniqueEvenPart p.1)
              (oddSubpartition hp)) he)).1.parts = rest_parts := by
      change (Nat.Partition.glaisherDistinctOddEquiv _ _).1.parts = rest_parts
      rw [Nat.Partition.glaisherDistinctOddEquiv_parts, eraseDistinctPart_parts, hD, hue, hexp]
    rw [hinv, hue, hcnt]
  · exact absurd he_in ‹_›

/-- Glaisher's map sends the distinct partition `{12, 7, 6, 5, 3}` of `33` to the odd partition
`{7, 5, 3, 3, 3, 3, 3, 3, 3}`. -/
theorem example_134_glaisher :
    ∃ q : {q : (33 : ℕ).Partition // q ∈ Nat.Partition.distincts 33},
      q.1.parts = {12, 7, 6, 5, 3} ∧
        (Nat.Partition.glaisherDistinctOddEquiv 33 q).1.parts =
          {7, 5, 3, 3, 3, 3, 3, 3, 3} := by
  refine ⟨⟨mkPart [12, 7, 6, 5, 3] rfl (by decide), by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    decide⟩, rfl, ?_⟩
  rw [Nat.Partition.glaisherDistinctOddEquiv_parts]
  change Nat.Partition.glaisherExpandParts 2 (12 ::ₘ 7 ::ₘ 6 ::ₘ 5 ::ₘ 3 ::ₘ 0) =
    {7, 5, 3, 3, 3, 3, 3, 3, 3}
  rw [Nat.Partition.glaisherExpandParts_cons, Nat.Partition.glaisherExpandParts_cons,
    Nat.Partition.glaisherExpandParts_cons, Nat.Partition.glaisherExpandParts_cons,
    Nat.Partition.glaisherExpandParts_cons, Nat.Partition.glaisherExpandParts_zero,
    splitBase_two (k := 2) (r := 3) (by omega) (by norm_num) (by decide),
    splitBase_two (k := 0) (r := 7) (by omega) (by norm_num) (by decide),
    splitBase_two (k := 1) (r := 3) (by omega) (by norm_num) (by decide),
    splitBase_two (k := 0) (r := 5) (by omega) (by norm_num) (by decide),
    splitBase_two (k := 0) (r := 3) (by omega) (by norm_num) (by decide)]
  decide

/-- Under `equivBOddPrimeCOdd` instantiated with Glaisher's bijection, `{3, 2, 2, 2, 1, 1}` maps
to `{3, 3, 3, 2}` at `n = 11` and `{5, 3, 3, 2}` maps to `{6, 5, 1, 1}` at `n = 13`. -/
theorem example_351 :
    (∃ p : {p : (11 : ℕ).Partition // p ∈ uniqueEvenOddMult 11},
      p.1.parts = {3, 2, 2, 2, 1, 1} ∧
        (equivBOddPrimeCOdd Nat.Partition.glaisherOddDistinctEquiv 11 p).1.parts =
          {3, 3, 3, 2}) ∧
    (∃ p : {p : (13 : ℕ).Partition // p ∈ uniqueEvenOddMult 13},
      p.1.parts = {5, 3, 3, 2} ∧
        (equivBOddPrimeCOdd Nat.Partition.glaisherOddDistinctEquiv 13 p).1.parts =
          {6, 5, 1, 1}) := by
  let p1 : {p : (11 : ℕ).Partition // p ∈ uniqueEvenOddMult 11} :=
    ⟨mkPart [3, 2, 2, 2, 1, 1] rfl (by decide),
      mem_uniqueEvenOddMult_iff_exists.mpr ⟨2, by decide, by decide, by decide, by decide⟩⟩
  let p2 : {p : (13 : ℕ).Partition // p ∈ uniqueEvenOddMult 13} :=
    ⟨mkPart [5, 3, 3, 2] rfl (by decide),
      mem_uniqueEvenOddMult_iff_exists.mpr ⟨2, by decide, by decide, by decide, by decide⟩⟩
  refine ⟨⟨p1, rfl, ?_⟩, ⟨p2, rfl, ?_⟩⟩
  · have hue : uniqueEvenPart p1.1 = 2 := uniqueEvenPart_eq_of (by decide) (by decide) (by decide)
    have hcnt : p1.1.parts.count (uniqueEvenPart p1.1) = 3 := by rw [hue]; decide
    have hD := glaisher_oddSubpartition_parts (mem_uniqueEvenOddMult.mp p1.2).1
      (by decide) glaisherContract_3_1_1
    rw [equivBOddPrimeCOdd_parts, hD, hcnt, hue]; decide
  · have hue : uniqueEvenPart p2.1 = 2 := uniqueEvenPart_eq_of (by decide) (by decide) (by decide)
    have hcnt : p2.1.parts.count (uniqueEvenPart p2.1) = 1 := by rw [hue]; decide
    have hD := glaisher_oddSubpartition_parts (mem_uniqueEvenOddMult.mp p2.2).1
      (by decide) glaisherContract_5_3_3
    rw [equivBOddPrimeCOdd_parts, hD, hcnt, hue]; decide

/-- Under `equivBOddPrimeBEvenPrimeSumDistinctEven` instantiated with Glaisher's bijection,
`{5, 2, 2, 2, 1, 1, 1}` maps to `Sum.inl {5, 2, 2, 2, 2, 1}` at `n = 14` and `{5, 3, 3, 2}` maps
to `Sum.inr ({6, 5, 2}, 2)` at `n = 13`. -/
theorem example_375_and_379 :
    (∃ p : {p : (14 : ℕ).Partition // p ∈ uniqueEvenOddMult 14},
      p.1.parts = {5, 2, 2, 2, 1, 1, 1} ∧
        Sum.map (fun q ↦ q.1.parts) (fun x ↦ (x.1.1.parts, x.1.2))
          (equivBOddPrimeBEvenPrimeSumDistinctEven
            Nat.Partition.glaisherOddDistinctEquiv 14 p) =
          Sum.inl {5, 2, 2, 2, 2, 1}) ∧
    (∃ p : {p : (13 : ℕ).Partition // p ∈ uniqueEvenOddMult 13},
      p.1.parts = {5, 3, 3, 2} ∧
        Sum.map (fun q ↦ q.1.parts) (fun x ↦ (x.1.1.parts, x.1.2))
          (equivBOddPrimeBEvenPrimeSumDistinctEven
            Nat.Partition.glaisherOddDistinctEquiv 13 p) =
          Sum.inr ({6, 5, 2}, 2)) := by
  let p1 : {p : (14 : ℕ).Partition // p ∈ uniqueEvenOddMult 14} :=
    ⟨mkPart [5, 2, 2, 2, 1, 1, 1] rfl (by decide),
      mem_uniqueEvenOddMult_iff_exists.mpr ⟨2, by decide, by decide, by decide, by decide⟩⟩
  let p2 : {p : (13 : ℕ).Partition // p ∈ uniqueEvenOddMult 13} :=
    ⟨mkPart [5, 3, 3, 2] rfl (by decide),
      mem_uniqueEvenOddMult_iff_exists.mpr ⟨2, by decide, by decide, by decide, by decide⟩⟩
  refine ⟨⟨p1, rfl, ?_⟩, ⟨p2, rfl, ?_⟩⟩
  · have hue : uniqueEvenPart p1.1 = 2 := uniqueEvenPart_eq_of (by decide) (by decide) (by decide)
    have hexp : Nat.Partition.glaisherExpandParts 2 (({5, 2, 1} : Multiset ℕ).erase 2) =
        {5, 1} := by
      rw [show ({5, 2, 1} : Multiset ℕ).erase 2 = 5 ::ₘ 1 ::ₘ 0 by decide]; exact glaisherExpand_5_1
    rw [sum_inl_glaisher_case1 2 3 p1 hue (by decide) (by decide)
      glaisherContract_5_1_1_1 (by decide) hexp]
    simp only [Sum.inl.injEq]; decide
  · have hue : uniqueEvenPart p2.1 = 2 := uniqueEvenPart_eq_of (by decide) (by decide) (by decide)
    have hcnt : p2.1.parts.count (uniqueEvenPart p2.1) = 1 := by rw [hue]; decide
    have hD := glaisher_oddSubpartition_parts (mem_uniqueEvenOddMult.mp p2.2).1
      (by decide) glaisherContract_5_3_3
    have hnot : uniqueEvenPart p2.1 ∉ (Nat.Partition.glaisherOddDistinctEquiv
        (13 - p2.1.parts.count (uniqueEvenPart p2.1) * uniqueEvenPart p2.1)
        (oddSubpartition (mem_uniqueEvenOddMult.mp p2.2).1)).1.parts := by
      rw [hD, hue]; decide
    have hm1 : ¬ (p2.1.parts.count (uniqueEvenPart p2.1) ≠ 1) := by rw [hcnt]; simp
    rw [equivBOddPrimeBEvenPrimeSumDistinctEven_apply]
    split_ifs
    rw [hD, hue]
    simp only [Sum.inr.injEq, Prod.mk.injEq, and_true]; decide

/-- At `n = 24`, Glaisher's bijection maps `{3, 3}` to `{6}` (which contains `6`), `{6, 6}` is not
a distinct multiset, `equivBOddPrimeBEvenPrimeSumDistinctEven` sends `{6, 6, 6, 3, 3}` to
`Sum.inl {6, 6, 6, 6}` (distinct from `Sum.inl {6, 6, 3, 3, 3, 3}`), and the partition in
`uniqueEvenOddMult 24` mapping to `Sum.inl {6, 6, 3, 3, 3, 3}` is `{6, 3, 3, 3, 3, 3, 3}`. -/
theorem example_377_discrepancy_and_repair :
    (∃ μ : {μ : (6 : ℕ).Partition // μ ∈ Nat.Partition.odds 6},
      μ.1.parts = {3, 3} ∧
        6 ∈ (Nat.Partition.glaisherOddDistinctEquiv 6 μ).1.parts) ∧
    (¬ ({6, 6} : Multiset ℕ).Nodup) ∧
    (∃ p : {p : (24 : ℕ).Partition // p ∈ uniqueEvenOddMult 24},
      p.1.parts = {6, 6, 6, 3, 3} ∧
        Sum.map (fun q ↦ q.1.parts) (fun x ↦ (x.1.1.parts, x.1.2))
          (equivBOddPrimeBEvenPrimeSumDistinctEven
            Nat.Partition.glaisherOddDistinctEquiv 24 p) =
          Sum.inl {6, 6, 6, 6} ∧
        ({6, 6, 6, 6} : Multiset ℕ) ≠ {6, 6, 3, 3, 3, 3}) ∧
    (∃ p' : {p : (24 : ℕ).Partition // p ∈ uniqueEvenOddMult 24},
      p'.1.parts = {6, 3, 3, 3, 3, 3, 3} ∧
        Sum.map (fun q ↦ q.1.parts) (fun x ↦ (x.1.1.parts, x.1.2))
          (equivBOddPrimeBEvenPrimeSumDistinctEven
            Nat.Partition.glaisherOddDistinctEquiv 24 p') =
          Sum.inl {6, 6, 3, 3, 3, 3}) := by
  let μ0 : {μ : (6 : ℕ).Partition // μ ∈ Nat.Partition.odds 6} :=
    ⟨mkPart [3, 3] rfl (by decide), by
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
        true_and]; decide⟩
  let p1 : {p : (24 : ℕ).Partition // p ∈ uniqueEvenOddMult 24} :=
    ⟨mkPart [6, 6, 6, 3, 3] rfl (by decide),
      mem_uniqueEvenOddMult_iff_exists.mpr ⟨6, by decide, by decide, by decide, by decide⟩⟩
  let p2 : {p : (24 : ℕ).Partition // p ∈ uniqueEvenOddMult 24} :=
    ⟨mkPart [6, 3, 3, 3, 3, 3, 3] rfl (by decide),
      mem_uniqueEvenOddMult_iff_exists.mpr ⟨6, by decide, by decide, by decide, by decide⟩⟩
  refine ⟨⟨μ0, rfl, ?_⟩, by decide, ⟨p1, rfl, ?_, by decide⟩, ⟨p2, rfl, ?_⟩⟩
  · rw [Nat.Partition.glaisherOddDistinctEquiv_parts]
    change 6 ∈ Nat.Partition.glaisherContractParts 2 {3, 3}; rw [glaisherContract_3_3]; decide
  · have hue : uniqueEvenPart p1.1 = 6 := uniqueEvenPart_eq_of (by decide) (by decide) (by decide)
    have hexp : Nat.Partition.glaisherExpandParts 2 (({6} : Multiset ℕ).erase 6) = 0 := by
      rw [show ({6} : Multiset ℕ).erase 6 = 0 by decide, Nat.Partition.glaisherExpandParts_zero]
    rw [sum_inl_glaisher_case1 6 3 p1 hue (by decide) (by decide)
      glaisherContract_3_3 (by decide) hexp]
    simp only [Sum.inl.injEq]; decide
  · have hue : uniqueEvenPart p2.1 = 6 := uniqueEvenPart_eq_of (by decide) (by decide) (by decide)
    have hexp : Nat.Partition.glaisherExpandParts 2 (({12, 6} : Multiset ℕ).erase 6) =
        {3, 3, 3, 3} := by
      rw [show ({12, 6} : Multiset ℕ).erase 6 = 12 ::ₘ 0 by decide]; exact glaisherExpand_12
    rw [sum_inl_glaisher_case1 6 1 p2 hue (by decide) (by decide)
      glaisherContract_3_six (by decide) hexp]
    simp only [Sum.inl.injEq]; decide

private theorem glaisherContract_5_1 :
    Nat.Partition.glaisherContractParts 2 {5, 1} = {5, 1} := by
  rw [glaisherContract_pair 5 1 (by decide) (by decide)]
  simp only [Nat.Partition.glaisherContractAt_def]; decide

private theorem glaisherExpand_6_5_1 :
    Nat.Partition.glaisherExpandParts 2 (6 ::ₘ 5 ::ₘ 1 ::ₘ 0) = {5, 3, 3, 1} := by
  rw [Nat.Partition.glaisherExpandParts_cons, Nat.Partition.glaisherExpandParts_cons,
    Nat.Partition.glaisherExpandParts_cons, Nat.Partition.glaisherExpandParts_zero,
    splitBase_two (k := 1) (r := 3) (by omega) (by norm_num) (by decide),
    splitBase_two (k := 0) (r := 5) (by omega) (by norm_num) (by decide),
    splitBase_two (k := 0) (r := 1) (by omega) (by norm_num) (by decide)]
  decide

/-- Concrete witness for the second branch (`2k ∉ D`, `s ≠ 1`) of
`equivBOddPrimeBEvenPrimeSumDistinctEven` at `n = 24` under Glaisher's bijection:
`{6, 6, 6, 5, 1}` maps to `Sum.inl {6, 6, 5, 3, 3, 1}`. -/
theorem example_377_branch2_witness :
    ∃ p : {p : (24 : ℕ).Partition // p ∈ uniqueEvenOddMult 24},
      p.1.parts = {6, 6, 6, 5, 1} ∧
        Sum.map (fun q ↦ q.1.parts) (fun x ↦ (x.1.1.parts, x.1.2))
          (equivBOddPrimeBEvenPrimeSumDistinctEven
            Nat.Partition.glaisherOddDistinctEquiv 24 p) =
          Sum.inl {6, 6, 5, 3, 3, 1} := by
  let p : {p : (24 : ℕ).Partition // p ∈ uniqueEvenOddMult 24} :=
    ⟨mkPart [6, 6, 6, 5, 1] rfl (by decide),
      mem_uniqueEvenOddMult_iff_exists.mpr ⟨6, by decide, by decide, by decide, by decide⟩⟩
  refine ⟨p, rfl, ?_⟩
  have hp := (mem_uniqueEvenOddMult.mp p.2).1
  have hue : uniqueEvenPart p.1 = 6 := uniqueEvenPart_eq_of (by decide) (by decide) (by decide)
  have hcnt : p.1.parts.count (uniqueEvenPart p.1) = 3 := by rw [hue]; decide
  have hD := glaisher_oddSubpartition_parts hp (by decide) glaisherContract_5_1
  have hnot : uniqueEvenPart p.1 ∉ (Nat.Partition.glaisherOddDistinctEquiv
      (24 - p.1.parts.count (uniqueEvenPart p.1) * uniqueEvenPart p.1)
      (oddSubpartition hp)).1.parts := by
    rw [hD, hue]; decide
  have hmne : p.1.parts.count (uniqueEvenPart p.1) ≠ 1 := by rw [hcnt]; decide
  rw [equivBOddPrimeBEvenPrimeSumDistinctEven_apply]
  split_ifs with he
  · exact absurd he hnot
  · have hinv : ((Nat.Partition.glaisherOddDistinctEquiv
        (uniqueEvenPart p.1 +
          (24 - p.1.parts.count (uniqueEvenPart p.1) * uniqueEvenPart p.1))).symm
        (insertDistinctPart (uniqueEvenPart_pos hp)
          (Nat.Partition.glaisherOddDistinctEquiv
            (24 - p.1.parts.count (uniqueEvenPart p.1) * uniqueEvenPart p.1)
            (oddSubpartition hp)) he)).1.parts = {5, 3, 3, 1} := by
      change (Nat.Partition.glaisherDistinctOddEquiv _ _).1.parts = {5, 3, 3, 1}
      rw [Nat.Partition.glaisherDistinctOddEquiv_parts, insertDistinctPart_parts, hD, hue]
      exact glaisherExpand_6_5_1
    rw [hinv, hcnt, hue]
    simp only [Sum.inl.injEq]; decide

end Papers.arxiv_2207_03661
