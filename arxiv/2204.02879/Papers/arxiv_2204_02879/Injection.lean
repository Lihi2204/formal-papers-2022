module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02879.Defs

/-!
# Injective Proof of $\sum \mathrm{mod}'_d \le \sum \mathrm{dif}_d$

This module formalizes Section 3.2 (`main.tex:679-731`) of Lin--Xiong--Yan (`arXiv:2204.02879`)
under standard Lean axioms (see `InjectionExamples` for numerical verifications, Example 3.5, and
compiling errata counterexamples):

- `partAt`, `D n d`, `M n d`: 1-based part accessor and the labeled partition sets
  $\mathcal{D}_{n,d}$ and $\mathcal{M}_{n,d}$, proved equal in cardinality to
  $\sum_{\lambda \in \mathcal{H}_n} \mathrm{dif}_d(\lambda)$ and
  $\sum_{\lambda \in \mathcal{H}_n} \mathrm{mod}'_d(\lambda)$ (`card_D_eq_sum_difCount`,
  `card_M_eq_sum_modComplCount`).
- `xi`, `xi_mapsTo`, `xi_injOn`, `sum_modComplCount_le_sum_difCount_injective`: explicit injection
  $\xi : \mathcal{M}_{n,d} \to \mathcal{D}_{n,d}$ for all `d ≥ 1`.
- `sdiff_image_xi_eq`: exact sharp complement characterization
  $\mathcal{D}_{n,d} \setminus \xi(\mathcal{M}_{n,d}) = \{(\lambda, i) \in \mathcal{D}_{n,d} :
  \lambda_i \not\equiv 1 \pmod{d+1} \land \exists q,\, \lambda_i < q(d+1) + 1 \le \lambda_{i-1}\}$.
- `sdiff_image_xi_eq_of_le_two`, `card_sdiff_image_xi`: coincidence with `p:inject` when
  `d ∈ {1, 2}` and cardinality difference formula.

## Source correspondence

Corresponds to Section 3.2 (`main.tex:679-731`) of `arXiv:2204.02879`.

## Formalization Notes

- Equation `p:inject` (`main.tex:702`): fails for `d ≥ 3` (first counterexample at `(n, d) = (7, 3)`
  in `InjectionExamples.erratum_p_inject_disproof`); `sdiff_image_xi_eq` proves the sharp
  complement identity for all `d ≥ 1`, and `sdiff_image_xi_eq_of_le_two` shows agreement with
  `main.tex:702` for `d ∈ {1, 2}`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

/-! ### 1-based part accessor `partAt` and labeled partition sets $\mathcal{D}_{n,d}$,
$\mathcal{M}_{n,d}$ -/

/-- 1-based part accessor $\lambda_i$ for a partition `p`, returning `0` for `i = 0` or
`i > p.parts.card` (matching $\lambda_{\ell(\lambda)+1} = 0$). -/
def partAt {m : ℕ} (p : Nat.Partition m) (i : ℕ) : ℕ :=
  if i = 0 then 0 else (partsList p).getD (i - 1) 0

/-- Definitional unfolding of `partAt`. -/
theorem partAt_def {m : ℕ} (p : Nat.Partition m) (i : ℕ) :
    partAt p i = if i = 0 then 0 else (partsList p).getD (i - 1) 0 := by rfl

@[simp]
theorem partAt_zero {m : ℕ} (p : Nat.Partition m) : partAt p 0 = 0 := by
  simp [partAt_def]

@[simp]
theorem partAt_succ {m : ℕ} (p : Nat.Partition m) (i : ℕ) :
    partAt p (i + 1) = (partsList p).getD i 0 := by
  simp [partAt_def]

theorem partAt_eq_getD {m : ℕ} (p : Nat.Partition m) {i : ℕ} (hi : 1 ≤ i) :
    partAt p i = (partsList p).getD (i - 1) 0 := by
  simp [partAt_def, show i ≠ 0 from by omega]

theorem partAt_eq_getElem {m : ℕ} (p : Nat.Partition m) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ p.parts.card) :
    partAt p i = (partsList p)[i - 1]'(by rw [length_partsList]; omega) := by
  rw [partAt_eq_getD p hi1, List.getD_eq_getElem]

theorem partAt_eq_zero_of_lt {m : ℕ} (p : Nat.Partition m) {i : ℕ} (hi : p.parts.card < i) :
    partAt p i = 0 := by
  rw [partAt_eq_getD p (by omega), List.getD_eq_default]
  rw [length_partsList]
  omega

theorem one_le_partAt {m : ℕ} (p : Nat.Partition m) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ p.parts.card) : 1 ≤ partAt p i := by
  rw [partAt_eq_getElem p hi1 hi2]
  exact pos_of_mem_partsList (List.getElem_mem _)

theorem partAt_one {m : ℕ} (p : Nat.Partition m) : partAt p 1 = p.largestPart := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hcard : 1 ≤ p.parts.card := (largestPart_add_card_of_pos hm p).2
    rw [partAt_eq_getElem p le_rfl hcard]
    simpa using getElem_zero_partsList p (by rw [length_partsList]; exact hcard)

theorem partAt_antitone {m : ℕ} (p : Nat.Partition m) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) : partAt p j ≤ partAt p i := by
  by_cases hj : j ≤ p.parts.card
  · have hi2 : i ≤ p.parts.card := hij.trans hj
    rw [partAt_eq_getElem p hi hi2, partAt_eq_getElem p (hi.trans hij) hj]
    exact antitone_partsList p (by rw [length_partsList]; omega)
      (by rw [length_partsList]; omega) (by omega)
  · rw [partAt_eq_zero_of_lt p (by omega)]
    exact Nat.zero_le _

theorem partAt_pos_iff {m : ℕ} (p : Nat.Partition m) {i : ℕ} :
    0 < partAt p i ↔ 1 ≤ i ∧ i ≤ p.parts.card := by
  constructor
  · intro hpos
    have hi1 : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      simp at hpos
    refine ⟨hi1, ?_⟩
    by_contra hlt
    have h0 := partAt_eq_zero_of_lt p (i := i) (by omega)
    omega
  · rintro ⟨hi1, hi2⟩
    exact one_le_partAt p hi1 hi2

/-- The set $\mathcal{D}_{n,d}$ of labeled partitions $(\lambda, i)$ with
$\lambda \in \mathcal{H}_n$, $2 \le i \le \ell(\lambda)$, and $\lambda_{i-1} - \lambda_i < d$. -/
def D (n d : ℕ) : Finset (SizedPartition × ℕ) :=
  (H n).biUnion fun lam ↦
    ((Finset.Icc 2 lam.2.parts.card).filter
      fun i ↦ partAt lam.2 (i - 1) - partAt lam.2 i < d).image (lam, ·)

/-- Definitional unfolding of `D`. -/
theorem D_def (n d : ℕ) :
    D n d = (H n).biUnion fun lam ↦
      ((Finset.Icc 2 lam.2.parts.card).filter
        fun i ↦ partAt lam.2 (i - 1) - partAt lam.2 i < d).image (lam, ·) := by rfl

@[simp]
theorem mem_D_iff {n d : ℕ} {x : SizedPartition × ℕ} :
    x ∈ D n d ↔ x.1 ∈ H n ∧ 2 ≤ x.2 ∧ x.2 ≤ x.1.2.parts.card ∧
      partAt x.1.2 (x.2 - 1) - partAt x.1.2 x.2 < d := by
  rcases x with ⟨lam, i⟩
  simp only [D_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
    Prod.ext_iff]
  constructor
  · rintro ⟨lam', hlam', j, ⟨⟨hj2, hjc⟩, hdif⟩, rfl, rfl⟩
    exact ⟨hlam', hj2, hjc, hdif⟩
  · rintro ⟨hlam, hi2, hic, hdif⟩
    exact ⟨lam, hlam, i, ⟨⟨hi2, hic⟩, hdif⟩, rfl, rfl⟩

/-- The set $\mathcal{M}_{n,d}$ of labeled partitions $(\lambda, i)$ with
$\lambda \in \mathcal{H}_n$, $1 \le i \le \ell(\lambda)$, and
$\lambda_i \not\equiv 1 \pmod{d+1}$. -/
def M (n d : ℕ) : Finset (SizedPartition × ℕ) :=
  (H n).biUnion fun lam ↦
    ((Finset.Icc 1 lam.2.parts.card).filter
      fun i ↦ ¬ (partAt lam.2 i ≡ 1 [MOD d + 1])).image (lam, ·)

/-- Definitional unfolding of `M`. -/
theorem M_def (n d : ℕ) :
    M n d = (H n).biUnion fun lam ↦
      ((Finset.Icc 1 lam.2.parts.card).filter
        fun i ↦ ¬ (partAt lam.2 i ≡ 1 [MOD d + 1])).image (lam, ·) := by rfl

@[simp]
theorem mem_M_iff {n d : ℕ} {x : SizedPartition × ℕ} :
    x ∈ M n d ↔ x.1 ∈ H n ∧ 1 ≤ x.2 ∧ x.2 ≤ x.1.2.parts.card ∧
      ¬ (partAt x.1.2 x.2 ≡ 1 [MOD d + 1]) := by
  rcases x with ⟨lam, i⟩
  simp only [M_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
    Prod.ext_iff]
  constructor
  · rintro ⟨lam', hlam', j, ⟨⟨hj1, hjc⟩, hmod⟩, rfl, rfl⟩
    exact ⟨hlam', hj1, hjc, hmod⟩
  · rintro ⟨hlam, hi1, hic, hmod⟩
    exact ⟨lam, hlam, i, ⟨⟨hi1, hic⟩, hmod⟩, rfl, rfl⟩

private theorem pairwiseDisjoint_image_pair (s : Finset SizedPartition)
    (f : SizedPartition → Finset ℕ) :
    Set.PairwiseDisjoint (s : Set SizedPartition) fun lam ↦ (f lam).image (lam, ·) := by
  intro lam₁ _ lam₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨_, _, h⟩
  exact hne (Prod.ext_iff.mp h).1.symm

theorem card_D_eq_sum_difCount (n d : ℕ) :
    (D n d).card = ∑ lam ∈ H n, difCount d lam.2 := by
  rw [D_def, Finset.card_biUnion (pairwiseDisjoint_image_pair (H n) _)]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2]
  rw [difCount_eq_card_fin]
  refine Finset.card_bij (fun i hi ↦ ⟨i - 2, by
    have hi_mem := (Finset.mem_filter.mp hi).1
    rw [Finset.mem_Icc] at hi_mem
    rw [length_partsList]
    omega⟩) ?_ ?_ ?_
  · intro i hi
    have hi_mem := Finset.mem_filter.mp hi
    have hic := Finset.mem_Icc.mp hi_mem.1
    have hdif := hi_mem.2
    rw [partAt_eq_getElem lam.2 (by omega) (by omega),
      partAt_eq_getElem lam.2 (by omega) hic.2] at hdif
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [show i - 1 - 1 = i - 2 from by omega, show i - 1 = i - 2 + 1 from by omega] using hdif
  · intro i₁ hi₁ i₂ hi₂ h
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).1
    have hval := congrArg Fin.val h
    dsimp at hval
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj_lt : j.val + 2 ≤ lam.2.parts.card := by
      have hlt : j.val < lam.2.parts.card - 1 :=
        Nat.lt_of_lt_of_eq j.isLt (by rw [length_partsList])
      omega
    refine ⟨j.val + 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj_lt⟩, ?_⟩,
      by ext; simp⟩
    rw [partAt_eq_getElem lam.2 (by omega) (by omega),
      partAt_eq_getElem lam.2 (by omega) hj_lt]
    simpa [show j.val + 2 - 1 - 1 = j.val from by omega,
      show j.val + 2 - 1 = j.val + 1 from by omega] using hj

theorem card_M_eq_sum_modComplCount (n d : ℕ) :
    (M n d).card = ∑ lam ∈ H n, modComplCount d lam.2 := by
  rw [M_def, Finset.card_biUnion (pairwiseDisjoint_image_pair (H n) _)]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2]
  rw [modComplCount_eq_card_fin]
  refine Finset.card_bij (fun i hi ↦ ⟨i - 1, by
    have hi_mem := (Finset.mem_filter.mp hi).1
    rw [Finset.mem_Icc] at hi_mem
    rw [length_partsList]
    omega⟩) ?_ ?_ ?_
  · intro i hi
    have hi_mem := Finset.mem_filter.mp hi
    have hic := Finset.mem_Icc.mp hi_mem.1
    have hmod := hi_mem.2
    rw [partAt_eq_getElem lam.2 hic.1 hic.2] at hmod
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmod
  · intro i₁ hi₁ i₂ hi₂ h
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).1
    have hval := congrArg Fin.val h
    dsimp at hval
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj_lt : j.val + 1 ≤ lam.2.parts.card := by
      have hlt : j.val < lam.2.parts.card := Nat.lt_of_lt_of_eq j.isLt (length_partsList lam.2)
      omega
    refine ⟨j.val + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj_lt⟩, ?_⟩,
      by ext; simp⟩
    rw [partAt_eq_getElem lam.2 (by omega) hj_lt]
    simpa using hj

/-! ### Explicit injection $\xi : \mathcal{M}_{n,d} \to \mathcal{D}_{n,d}$ (`main.tex:699-731`) -/

private def xiList (d i : ℕ) (L : List ℕ) : List ℕ :=
  let a := L.getD (i - 1) 0
  let l := (a - 2) / (d + 1)
  (L.take i).map (· - 1) ++ [l * (d + 1) + 1] ++ L.drop i

/-- The explicit map $\xi_d : \mathcal{M}_{n,d} \to \mathcal{D}_{n,d}$ (`main.tex:707-718`). -/
def xi (d : ℕ) (x : SizedPartition × ℕ) : SizedPartition × ℕ :=
  let lam := x.1
  let i := x.2
  let a := partAt lam.2 i
  let b := partAt lam.2 (i + 1)
  let r := (a - 2) % (d + 1)
  if a - b ≤ r then
    (lam, i + 1)
  else
    let L' := xiList d i (partsList lam.2)
    if hpos : ∀ c ∈ L', 0 < c then
      (ofPosSortedList L' hpos, i + 1)
    else
      (lam, i + 1)

/-- Definitional unfolding of `xi`. -/
theorem xi_def (d : ℕ) (x : SizedPartition × ℕ) :
    xi d x =
      let lam := x.1
      let i := x.2
      let a := partAt lam.2 i
      let b := partAt lam.2 (i + 1)
      let r := (a - 2) % (d + 1)
      if a - b ≤ r then
        (lam, i + 1)
      else
        let L' := ((partsList lam.2).take i).map (· - 1) ++
          [(((partsList lam.2).getD (i - 1) 0 - 2) / (d + 1)) * (d + 1) + 1] ++
          (partsList lam.2).drop i
        if hpos : ∀ c ∈ L', 0 < c then
          (ofPosSortedList L' hpos, i + 1)
        else
          (lam, i + 1) := by rfl

private theorem xi_eq_xiList (d : ℕ) (x : SizedPartition × ℕ) :
    xi d x =
      let lam := x.1
      let i := x.2
      let a := partAt lam.2 i
      let b := partAt lam.2 (i + 1)
      let r := (a - 2) % (d + 1)
      if a - b ≤ r then
        (lam, i + 1)
      else
        let L' := xiList d i (partsList lam.2)
        if hpos : ∀ c ∈ L', 0 < c then
          (ofPosSortedList L' hpos, i + 1)
        else
          (lam, i + 1) := by rfl

@[simp]
theorem xi_snd (d : ℕ) (x : SizedPartition × ℕ) : (xi d x).2 = x.2 + 1 := by
  rw [xi_eq_xiList]
  dsimp only
  split_ifs <;> rfl

private theorem rem_lt_of_not_modEq {a d : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a)
    (hmod : ¬ (a ≡ 1 [MOD d + 1])) :
    2 ≤ a ∧ (a - 2) % (d + 1) < d := by
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by omega
    subst ha1
    exact hmod (Nat.ModEq.refl 1)
  refine ⟨ha2, ?_⟩
  have hlt : (a - 2) % (d + 1) < d + 1 := Nat.mod_lt _ (by omega)
  by_contra hge
  have heq : (a - 2) % (d + 1) = d := by omega
  have hdiv := Nat.div_add_mod (a - 2) (d + 1)
  rw [heq] at hdiv
  have hmul : ((a - 2) / (d + 1) + 1) * (d + 1) =
      (d + 1) * ((a - 2) / (d + 1)) + (d + 1) := by ring
  have haeq : a = ((a - 2) / (d + 1) + 1) * (d + 1) + 1 := by omega
  have hcong : a ≡ 1 [MOD d + 1] := by
    rw [haeq, Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  exact hmod hcong

private theorem mem_take_ge_of_sortedGE {L : List ℕ} (hsort : L.SortedGE) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ L.length) {u : ℕ} (hu : u ∈ L.take i) :
    L[i - 1] ≤ u := by
  rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
  have hjlen : j < L.length := by rw [List.length_take] at hj; omega
  have hj_lt : j < i := by rw [List.length_take] at hj; omega
  simpa [List.getElem_take] using
    hsort.pairwise.rel_get_of_le (a := ⟨j, hjlen⟩) (b := ⟨i - 1, by omega⟩) (by simp; omega)

private theorem mem_drop_le_of_sortedGE {L : List ℕ} (hsort : L.SortedGE) {i : ℕ}
    (hi : i < L.length) {u : ℕ} (hu : u ∈ L.drop i) :
    u ≤ L[i] := by
  rw [List.drop_eq_getElem_cons hi] at hu
  have hpair : (L[i] :: L.drop (i + 1)).Pairwise (· ≥ ·) := by
    rw [← List.drop_eq_getElem_cons hi]
    exact hsort.pairwise.sublist (List.drop_sublist i L)
  rw [List.pairwise_cons] at hpair
  rcases List.mem_cons.mp hu with rfl | hmem
  · exact le_rfl
  · exact hpair.1 u hmem

private theorem head?_take_partsList {m i : ℕ} {p : Nat.Partition m}
    (hi : 1 ≤ i) (hc : 1 ≤ p.parts.card) :
    ((partsList p).take i).head? = some p.largestPart := by
  have hlen : 0 < (partsList p).length := by rw [length_partsList]; omega
  rcases hL : partsList p with _ | ⟨a, t⟩
  · simp [hL] at hlen
  · have h0 : (partsList p)[0] = a := by simp [hL]
    have ha : a = p.largestPart := h0 ▸ getElem_zero_partsList p hlen
    rcases i with _ | i
    · omega
    · simp [ha]

private theorem xiList_pos {m d i : ℕ} {p : Nat.Partition m}
    (hi1 : 1 ≤ i) (hi2 : i ≤ p.parts.card) (ha2 : 2 ≤ partAt p i) :
    ∀ c ∈ xiList d i (partsList p), 0 < c := by
  intro c hc
  simp only [xiList, List.append_assoc, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨u, hu, rfl⟩ | rfl | hc
  · have hge := mem_take_ge_of_sortedGE (sortedGE_partsList p) hi1
      (by rw [length_partsList]; exact hi2) hu
    rw [← partAt_eq_getElem p hi1 hi2] at hge
    omega
  · omega
  · exact pos_of_mem_partsList (List.mem_of_mem_drop hc)

private theorem xiList_sortedGE {m d i : ℕ} {p : Nat.Partition m}
    (hd : 1 ≤ d) (hi1 : 1 ≤ i) (hi2 : i ≤ p.parts.card)
    (hmod : ¬ (partAt p i ≡ 1 [MOD d + 1]))
    (hgt : (partAt p i - 2) % (d + 1) < partAt p i - partAt p (i + 1)) :
    (xiList d i (partsList p)).SortedGE := by
  set L := partsList p
  set a := partAt p i
  set b := partAt p (i + 1)
  set l := (a - 2) / (d + 1)
  set r := (a - 2) % (d + 1)
  have hlen : L.length = p.parts.card := length_partsList p
  have ha1 : 1 ≤ a := one_le_partAt p hi1 hi2
  obtain ⟨ha2, hr_lt⟩ := rem_lt_of_not_modEq hd ha1 hmod
  have ha_eq : a = l * (d + 1) + r + 2 := by
    have hdiv := Nat.div_add_mod (a - 2) (d + 1)
    change (d + 1) * l + r = a - 2 at hdiv
    rw [Nat.mul_comm] at hdiv
    omega
  have ha_getD : L.getD (i - 1) 0 = a := by rw [← partAt_eq_getD p hi1]
  have hb_le : b ≤ l * (d + 1) + 1 := by omega
  have hsort : L.SortedGE := sortedGE_partsList p
  have hdrop : ∀ y ∈ L.drop i, y ≤ l * (d + 1) + 1 := by
    intro y hy
    have hi_lt : i < L.length := by
      by_contra hge
      rw [List.drop_of_length_le (by omega)] at hy
      simp at hy
    have hle := mem_drop_le_of_sortedGE hsort hi_lt hy
    have hb_eq : b = L[i] := by
      change partAt p (i + 1) = L[i]
      rw [partAt_eq_getElem p (by omega) (by rw [← hlen]; exact hi_lt)]
      simp [L]
    omega
  rw [List.sortedGE_iff_pairwise, xiList, List.append_assoc, List.pairwise_append]
  rw [ha_getD]
  refine ⟨?_, ?_, ?_⟩
  · exact ((hsort.pairwise.sublist (List.take_sublist i L)).map _ fun _ _ h ↦ by omega)
  · rw [List.singleton_append, List.pairwise_cons]
    exact ⟨fun y hy ↦ hdrop y hy, hsort.pairwise.sublist (List.drop_sublist i L)⟩
  · intro x hx y hy
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hge := mem_take_ge_of_sortedGE hsort hi1 (by rw [hlen]; exact hi2) hu
    rw [← partAt_eq_getElem p hi1 hi2] at hge
    change a ≤ u at hge
    have hx_ge : l * (d + 1) + 1 ≤ u - 1 := by omega
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx_ge
    · exact (hdrop y hy').trans hx_ge

private theorem xiList_mem_H {n d i : ℕ} {lam : SizedPartition}
    (hlam : lam ∈ H n) (hd : 1 ≤ d) (hi1 : 1 ≤ i) (hi2 : i ≤ lam.2.parts.card)
    (hmod : ¬ (partAt lam.2 i ≡ 1 [MOD d + 1]))
    (hgt : (partAt lam.2 i - 2) % (d + 1) < partAt lam.2 i - partAt lam.2 (i + 1))
    (hpos : ∀ c ∈ xiList d i (partsList lam.2), 0 < c) :
    ofPosSortedList (xiList d i (partsList lam.2)) hpos ∈ H n := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hlam
    · exact hn
  have hsort := xiList_sortedGE hd hi1 hi2 hmod hgt
  set lam' := ofPosSortedList (xiList d i (partsList lam.2)) hpos
  have hL' : partsList lam'.2 = xiList d i (partsList lam.2) :=
    partsList_ofPosSortedList _ hpos hsort
  have hlen : (partsList lam.2).length = lam.2.parts.card := length_partsList lam.2
  have hlen' : lam'.2.parts.card = lam.2.parts.card + 1 := by
    rw [← length_partsList lam'.2, hL', xiList, List.length_append, List.length_append,
      List.length_map, List.length_take, List.length_drop, List.length_singleton]
    omega
  have ha2 : 2 ≤ partAt lam.2 i := (rem_lt_of_not_modEq hd (one_le_partAt lam.2 hi1 hi2) hmod).1
  have h1_ge : 2 ≤ lam.2.largestPart := by
    rw [← partAt_one lam.2]
    exact ha2.trans (partAt_antitone lam.2 le_rfl hi1)
  have hhd_take : ((partsList lam.2).take i).head? = some lam.2.largestPart :=
    head?_take_partsList hi1 (by omega)
  have hhd' : lam'.2.largestPart = lam.2.largestPart - 1 := by
    rw [← headD_partsList lam'.2, hL', xiList, List.append_assoc]
    rcases htk : (partsList lam.2).take i with _ | ⟨u, ut⟩
    · rw [htk] at hhd_take; simp at hhd_take
    · rw [htk] at hhd_take
      simp only [List.head?_cons, Option.some.injEq] at hhd_take
      subst hhd_take
      simp
  have hper : perimeter lam.2 = n := (mem_H_iff hn1).mp hlam
  rw [mem_H_iff hn1, perimeter_def, hhd', hlen']
  rw [perimeter_def] at hper
  omega

private theorem xi_case1_not_modEq {a b d : ℕ} (hd : 1 ≤ d) (ha1 : 1 ≤ a) (hba : b ≤ a)
    (hmod : ¬ (a ≡ 1 [MOD d + 1])) (hle : a - b ≤ (a - 2) % (d + 1)) :
    ¬ (b ≡ 1 [MOD d + 1]) := by
  obtain ⟨ha2, hr⟩ := rem_lt_of_not_modEq hd ha1 hmod
  set l := (a - 2) / (d + 1)
  set r := (a - 2) % (d + 1)
  have hdiv : l * (d + 1) + r = a - 2 := by
    have := Nat.div_add_mod (a - 2) (d + 1)
    rw [Nat.mul_comm] at this
    exact this
  have hlo : l * (d + 1) + 2 ≤ b := by omega
  have hhi : b ≤ l * (d + 1) + d + 1 := by omega
  intro hb
  have hb_mod : b % (d + 1) = 1 := by
    have := hb
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < d + 1)] at this
    exact this
  have hb_div := Nat.div_add_mod b (d + 1)
  rw [hb_mod] at hb_div
  set q := b / (d + 1)
  have hq : b = q * (d + 1) + 1 := by rw [Nat.mul_comm]; omega
  have hlt1 : l * (d + 1) < q * (d + 1) := by omega
  have hlt2 : q * (d + 1) < (l + 1) * (d + 1) := by
    have hmul : (l + 1) * (d + 1) = l * (d + 1) + (d + 1) := by ring
    omega
  have hql : l < q := (Nat.mul_lt_mul_right (by omega : 0 < d + 1)).mp hlt1
  have hql2 : q < l + 1 := (Nat.mul_lt_mul_right (by omega : 0 < d + 1)).mp hlt2
  omega

theorem xi_mapsTo {n d : ℕ} (hd : 1 ≤ d) : Set.MapsTo (xi d) (M n d) (D n d) := by
  rintro ⟨lam, i⟩ hx
  rw [Finset.mem_coe, mem_M_iff] at hx
  rcases hx with ⟨hlam, hi1, hic, hmod⟩
  dsimp only at hlam hi1 hic hmod
  set a := partAt lam.2 i
  set b := partAt lam.2 (i + 1)
  set r := (a - 2) % (d + 1)
  have ha1 : 1 ≤ a := one_le_partAt lam.2 hi1 hic
  obtain ⟨ha2, hr_lt⟩ := rem_lt_of_not_modEq hd ha1 hmod
  have hr_le : r ≤ a - 2 := Nat.mod_le (a - 2) (d + 1)
  rw [Finset.mem_coe, xi_eq_xiList]
  dsimp only
  by_cases hcase : a - b ≤ r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcase h, mem_D_iff]
    dsimp only
    have hbpos : 0 < b := by omega
    have hi1_le : i + 1 ≤ lam.2.parts.card := ((partAt_pos_iff lam.2).mp hbpos).2
    refine ⟨hlam, by omega, hi1_le, ?_⟩
    change a - b < d
    omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcase]
    have hpos : ∀ c ∈ xiList d i (partsList lam.2), 0 < c :=
      xiList_pos hi1 hic ha2
    rw [dite_eq_left hpos, mem_D_iff]
    dsimp only
    set lam' := ofPosSortedList (xiList d i (partsList lam.2)) hpos
    have hgt : (partAt lam.2 i - 2) % (d + 1) < partAt lam.2 i - partAt lam.2 (i + 1) := by
      dsimp only [a, b, r] at hcase; omega
    have hsort := xiList_sortedGE hd hi1 hic hmod hgt
    have hL' : partsList lam'.2 = xiList d i (partsList lam.2) :=
      partsList_ofPosSortedList _ hpos hsort
    have hlen : (partsList lam.2).length = lam.2.parts.card := length_partsList lam.2
    have hlen_take : ((partsList lam.2).take i).length = i := by
      rw [List.length_take]; omega
    have hcard' : i + 1 ≤ lam'.2.parts.card := by
      rw [← length_partsList lam'.2, hL', xiList, List.length_append, List.length_append,
        List.length_map, hlen_take, List.length_singleton]
      omega
    have hlam' : lam' ∈ H n := xiList_mem_H hlam hd hi1 hic hmod hgt hpos
    refine ⟨hlam', by omega, hcard', ?_⟩
    have hi_idx : i - 1 < (partsList lam'.2).length := by
      rw [← length_partsList lam'.2] at hcard'; omega
    have hi1_idx : i < (partsList lam'.2).length := by
      rw [← length_partsList lam'.2] at hcard'; omega
    have hp1 : partAt lam'.2 i = a - 1 := by
      rw [partAt_eq_getElem lam'.2 hi1 (by omega)]
      simp only [hL', xiList, List.append_assoc]
      rw [List.getElem_append_left (by rw [List.length_map, hlen_take]; omega),
        List.getElem_map, List.getElem_take,
        ← partAt_eq_getElem lam.2 (i := i) hi1 hic]
    have hp2 : partAt lam'.2 (i + 1) = ((a - 2) / (d + 1)) * (d + 1) + 1 := by
      rw [partAt_eq_getElem lam'.2 (by omega) hcard']
      simp only [hL', xiList, List.append_assoc, Nat.add_sub_cancel]
      rw [List.getElem_append_right (by rw [List.length_map, hlen_take])]
      simp only [List.length_map, hlen_take, Nat.sub_self, List.singleton_append,
        List.getElem_cons_zero]
      rw [← partAt_eq_getD lam.2 hi1]
    rw [Nat.add_sub_cancel, hp1, hp2]
    have hdiv := Nat.div_add_mod (a - 2) (d + 1)
    rw [Nat.mul_comm] at hdiv
    change ((a - 2) / (d + 1)) * (d + 1) + r = a - 2 at hdiv
    omega

private theorem xi_apply_case2_modEq {n d : ℕ} (hd : 1 ≤ d) {lam : SizedPartition} {i : ℕ}
    (hx : (lam, i) ∈ M n d)
    (hgt : (partAt lam.2 i - 2) % (d + 1) < partAt lam.2 i - partAt lam.2 (i + 1)) :
    partAt (xi d (lam, i)).1.2 (i + 1) ≡ 1 [MOD d + 1] := by
  rcases mem_M_iff.mp hx with ⟨_, hi1, hic, hmod⟩
  dsimp only at hi1 hic hmod
  obtain ⟨ha2, _⟩ := rem_lt_of_not_modEq hd (one_le_partAt lam.2 hi1 hic) hmod
  have hpos := xiList_pos (d := d) hi1 hic ha2
  have hsort := xiList_sortedGE hd hi1 hic hmod hgt
  rw [xi_eq_xiList]
  dsimp only
  rw [ite_eq_right (by omega), dite_eq_left hpos]
  set lam' := ofPosSortedList (xiList d i (partsList lam.2)) hpos
  have hL' : partsList lam'.2 = xiList d i (partsList lam.2) :=
    partsList_ofPosSortedList _ hpos hsort
  have hlen : (partsList lam.2).length = lam.2.parts.card := length_partsList lam.2
  have hlen_take : ((partsList lam.2).take i).length = i := by rw [List.length_take]; omega
  have hcard' : i + 1 ≤ lam'.2.parts.card := by
    rw [← length_partsList lam'.2, hL', xiList, List.length_append, List.length_append,
      List.length_map, hlen_take, List.length_singleton]
    omega
  rw [partAt_eq_getElem lam'.2 (by omega) hcard']
  simp only [hL', xiList, List.append_assoc, Nat.add_sub_cancel]
  rw [List.getElem_append_right (by rw [List.length_map, hlen_take])]
  simp only [List.length_map, hlen_take, Nat.sub_self, List.singleton_append,
    List.getElem_cons_zero]
  rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]

private theorem xi_apply_case2_partsList {n d : ℕ} (hd : 1 ≤ d) {lam : SizedPartition} {i : ℕ}
    (hx : (lam, i) ∈ M n d)
    (hgt : (partAt lam.2 i - 2) % (d + 1) < partAt lam.2 i - partAt lam.2 (i + 1)) :
    partsList (xi d (lam, i)).1.2 = xiList d i (partsList lam.2) := by
  rcases mem_M_iff.mp hx with ⟨_, hi1, hic, hmod⟩
  dsimp only at hi1 hic hmod
  obtain ⟨ha2, _⟩ := rem_lt_of_not_modEq hd (one_le_partAt lam.2 hi1 hic) hmod
  have hpos := xiList_pos (d := d) hi1 hic ha2
  have hsort := xiList_sortedGE hd hi1 hic hmod hgt
  rw [xi_eq_xiList]
  dsimp only
  rw [ite_eq_right (by omega), dite_eq_left hpos]
  exact partsList_ofPosSortedList _ hpos hsort

private def invCase2List (i : ℕ) (M : List ℕ) : List ℕ :=
  (M.take i).map (· + 1) ++ M.drop (i + 1)

private theorem invCase2List_pos {m i : ℕ} {p : Nat.Partition m} :
    ∀ c ∈ invCase2List i (partsList p), 0 < c := by
  intro c hc
  simp only [invCase2List, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨u, _, rfl⟩ | hc
  · omega
  · exact pos_of_mem_partsList (List.mem_of_mem_drop hc)

private theorem invCase2List_sortedGE {m i : ℕ} {p : Nat.Partition m}
    (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ p.parts.card) :
    (invCase2List i (partsList p)).SortedGE := by
  set L := partsList p
  have hlen : L.length = p.parts.card := length_partsList p
  have hsort := sortedGE_partsList p
  rw [List.sortedGE_iff_pairwise, invCase2List, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (hsort.pairwise.sublist (List.take_sublist i L)).map _ fun _ _ h ↦ by omega
  · exact hsort.pairwise.sublist (List.drop_sublist (i + 1) L)
  · intro x hx y hy
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hu_ge : L[i - 1] ≤ u := mem_take_ge_of_sortedGE hsort hi1 (by rw [hlen]; omega) hu
    have hi1_lt : i + 1 < L.length := by
      by_contra hge
      rw [List.drop_of_length_le (by omega)] at hy
      simp at hy
    have hy_le : y ≤ L[i + 1] := mem_drop_le_of_sortedGE hsort hi1_lt hy
    have hanti : L[i + 1] ≤ L[i - 1] :=
      antitone_partsList p (by rw [length_partsList]; omega) hi1_lt (by omega)
    omega

private theorem invCase2_exists {n d : ℕ} (hd : 1 ≤ d) {mu : SizedPartition} {j : ℕ}
    (hy : (mu, j) ∈ D n d) (hmod : partAt mu.2 j ≡ 1 [MOD d + 1]) :
    ∃ x ∈ M n d, xi d x = (mu, j) := by
  rcases mem_D_iff.mp hy with ⟨hmu, hj2, hjc, hdif⟩
  dsimp only at hmu hj2 hjc hdif
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hmu
    · exact hn
  set i := j - 1
  have hj_eq : j = i + 1 := by omega
  set L := invCase2List i (partsList mu.2)
  have hpos : ∀ c ∈ L, 0 < c := invCase2List_pos
  have hsort : L.SortedGE := invCase2List_sortedGE (by omega) (by omega)
  set lam := ofPosSortedList L hpos
  have hL : partsList lam.2 = L := partsList_ofPosSortedList L hpos hsort
  have hlenM : (partsList mu.2).length = mu.2.parts.card := length_partsList mu.2
  have htakeM : ((partsList mu.2).take i).length = i := by rw [List.length_take]; omega
  have hdropM : ((partsList mu.2).drop (i + 1)).length = mu.2.parts.card - (i + 1) := by
    rw [List.length_drop, hlenM]
  have hlen_lam : lam.2.parts.card = mu.2.parts.card - 1 := by
    rw [← length_partsList lam.2, hL]
    dsimp only [L]
    rw [invCase2List, List.length_append, List.length_map, htakeM, hdropM]
    omega
  have hhd_take : ((partsList mu.2).take i).head? = some mu.2.largestPart :=
    head?_take_partsList (by omega) (by omega)
  have hhd_lam : lam.2.largestPart = mu.2.largestPart + 1 := by
    rw [← headD_partsList lam.2, hL]
    dsimp only [L]
    rw [invCase2List]
    rcases htk : (partsList mu.2).take i with _ | ⟨u, ut⟩
    · rw [htk] at hhd_take; simp at hhd_take
    · rw [htk] at hhd_take
      simp only [List.head?_cons, Option.some.injEq] at hhd_take
      subst hhd_take
      simp
  have hlam : lam ∈ H n := by
    have hper := (mem_H_iff hn1).mp hmu
    rw [mem_H_iff hn1, perimeter_def, hhd_lam, hlen_lam]
    rw [perimeter_def] at hper
    omega
  set u := partAt mu.2 i
  set v := partAt mu.2 j
  have hv1 : 1 ≤ v := one_le_partAt mu.2 (by omega) hjc
  have hvu : v ≤ u := partAt_antitone mu.2 (by omega) (by omega)
  have hvm : v % (d + 1) = 1 := by
    have hv := hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < d + 1)] at hv
    exact hv
  have hv_div : v = (v / (d + 1)) * (d + 1) + 1 := by
    have h := Nat.div_add_mod v (d + 1)
    rw [hvm, Nat.mul_comm] at h
    exact h.symm
  set q := v / (d + 1)
  have hpi : partAt lam.2 i = u + 1 := by
    rw [partAt_eq_getD lam.2 (by omega), hL]
    dsimp only [L]
    rw [invCase2List,
      List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map, htakeM]; omega),
      List.getElem_append_left (by rw [List.length_map, htakeM]; omega),
      List.getElem_map, List.getElem_take,
      ← partAt_eq_getElem mu.2 (i := i) (by omega) (by omega)]
  have hpi_not_mod : ¬ (partAt lam.2 i ≡ 1 [MOD d + 1]) := by
    rw [hpi]
    intro hcong
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < d + 1)] at hcong
    have hdiv := Nat.div_add_mod (u + 1) (d + 1)
    rw [hcong, Nat.mul_comm] at hdiv
    set q' := (u + 1) / (d + 1)
    have hq'_ge : q < q' := by
      by_contra hle
      have hmul : q' * (d + 1) ≤ q * (d + 1) := Nat.mul_le_mul_right (d + 1) (by omega)
      omega
    have hmul : (q + 1) * (d + 1) ≤ q' * (d + 1) := Nat.mul_le_mul_right (d + 1) hq'_ge
    have hex : (q + 1) * (d + 1) = q * (d + 1) + d + 1 := by ring
    omega
  have hx_mem : (lam, i) ∈ M n d :=
    mem_M_iff.mpr ⟨hlam, by omega, by dsimp only; rw [hlen_lam]; omega, hpi_not_mod⟩
  have hdiv_u : (u + 1 - 2) / (d + 1) = q ∧ (u + 1 - 2) % (d + 1) = u - v := by
    have heq : u + 1 - 2 = (d + 1) * q + (u - v) := by
      have : q * (d + 1) = (d + 1) * q := Nat.mul_comm _ _
      omega
    rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, rfl⟩
  have hpb : partAt lam.2 (i + 1) ≤ v := by
    by_cases hlt : i + 1 ≤ lam.2.parts.card
    · rw [partAt_eq_getD lam.2 (by omega), hL]
      dsimp only [L]
      rw [invCase2List, Nat.add_sub_cancel,
        List.getD_eq_getElem _ _
          (by rw [List.length_append, List.length_map, htakeM, hdropM]; omega),
        List.getElem_append_right (by rw [List.length_map, htakeM])]
      simp only [List.length_map, htakeM, Nat.sub_self, List.getElem_drop, Nat.add_zero]
      have hcard_j : j + 1 ≤ mu.2.parts.card := by rw [hlen_lam] at hlt; omega
      have hget_eq : (partsList mu.2)[i + 1]'(by omega) = partAt mu.2 (j + 1) := by
        rw [partAt_eq_getElem mu.2 (i := j + 1) (by omega) hcard_j]
        simp [hj_eq]
      rw [hget_eq]
      exact partAt_antitone mu.2 (by omega) (by omega)
    · rw [partAt_eq_zero_of_lt lam.2 (by omega)]
      exact Nat.zero_le _
  have hgt : (partAt lam.2 i - 2) % (d + 1) < partAt lam.2 i - partAt lam.2 (i + 1) := by
    rw [hpi, hdiv_u.2]
    omega
  refine ⟨(lam, i), hx_mem, ?_⟩
  have hxiL := xi_apply_case2_partsList hd hx_mem hgt
  have htakeL : L.take i = ((partsList mu.2).take i).map (· + 1) := by
    dsimp only [L]
    rw [invCase2List, List.take_append_of_le_length (by rw [List.length_map, htakeM])]
    simp
  have hdropL : L.drop i = (partsList mu.2).drop (i + 1) := by
    dsimp only [L]
    rw [invCase2List, List.drop_append_of_le_length (by rw [List.length_map, htakeM])]
    simp
  have hparts_eq : partsList (xi d (lam, i)).1.2 = partsList mu.2 := by
    rw [hxiL, xiList, hL, htakeL, List.map_map, hdropL]
    have hmap : ((partsList mu.2).take i).map ((· - 1) ∘ (· + 1)) = (partsList mu.2).take i := by
      simp [Function.comp_def]
    have hgetL : L.getD (i - 1) 0 = u + 1 := by
      rw [partAt_eq_getD lam.2 (by omega), hL] at hpi
      exact hpi
    rw [hmap, hgetL, hdiv_u.1, ← hv_div]
    have htake_j : (partsList mu.2).take (i + 1) = (partsList mu.2).take i ++ [v] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega),
        ← partAt_eq_getElem mu.2 (by omega) (by omega)]
      simp [v, hj_eq]
    rw [← htake_j, ← hj_eq]
    exact List.take_append_drop j (partsList mu.2)
  obtain ⟨hm, hheq⟩ := partsList_eq_iff_eq.mp hparts_eq
  exact Prod.ext (Sigma.ext hm hheq) (by simp [hj_eq])

private theorem xi_unique_of_modEq {n d : ℕ} (hd : 1 ≤ d) {lam : SizedPartition} {i' : ℕ}
    {mu : SizedPartition} {j : ℕ} (hx : (lam, i') ∈ M n d) (hxi : xi d (lam, i') = (mu, j))
    (hmod : partAt mu.2 j ≡ 1 [MOD d + 1]) :
    i' = j - 1 ∧ partsList lam.2 = invCase2List (j - 1) (partsList mu.2) := by
  have hi' : i' = j - 1 := by
    have hsnd := congrArg Prod.snd hxi
    simp only [xi_snd] at hsnd
    omega
  have hx_mem := mem_M_iff.mp hx
  rcases hx_mem with ⟨_, hi1, hic, hmod_i⟩
  dsimp only at hi1 hic hmod_i
  have hgt : (partAt lam.2 i' - 2) % (d + 1) < partAt lam.2 i' - partAt lam.2 (i' + 1) := by
    by_contra hle
    have hcase1 : xi d (lam, i') = (lam, i' + 1) := by
      rw [xi_eq_xiList]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : partAt lam.2 i' - partAt lam.2 (i' + 1) ≤
        (partAt lam.2 i' - 2) % (d + 1)) h]
    rw [hcase1] at hxi
    have hlam_eq : lam = mu := (Prod.ext_iff.mp hxi).1
    have hj_eq : i' + 1 = j := (Prod.ext_iff.mp hxi).2
    rw [← hlam_eq, ← hj_eq] at hmod
    exact xi_case1_not_modEq hd (one_le_partAt lam.2 hi1 hic)
      (partAt_antitone lam.2 hi1 (by omega : i' ≤ i' + 1)) hmod_i (by omega) hmod
  have hparts := congrArg (fun p : SizedPartition ↦ partsList p.2) (congrArg Prod.fst hxi)
  dsimp only at hparts
  rw [xi_apply_case2_partsList hd hx hgt] at hparts
  have hlenL : (partsList lam.2).length = lam.2.parts.card := length_partsList lam.2
  have hlen_take : ((partsList lam.2).take i').length = i' := by rw [List.length_take]; omega
  have htake : (partsList mu.2).take i' = ((partsList lam.2).take i').map (· - 1) := by
    rw [← hparts, xiList, List.append_assoc, List.take_append_of_le_length
      (by rw [List.length_map, hlen_take])]
    simp
  have hdrop : (partsList mu.2).drop (i' + 1) = (partsList lam.2).drop i' := by
    have hlen_pre :
        (((partsList lam.2).take i').map (· - 1) ++
          [(((partsList lam.2).getD (i' - 1) 0 - 2) / (d + 1)) * (d + 1) + 1]).length =
          i' + 1 := by
      rw [List.length_append, List.length_map, hlen_take, List.length_singleton]
    rw [← hparts, xiList, List.drop_append_of_le_length (by rw [hlen_pre]),
      List.drop_of_length_le (by rw [hlen_pre]), List.nil_append]
  have ha2 : 2 ≤ partAt lam.2 i' := (rem_lt_of_not_modEq hd (one_le_partAt lam.2 hi1 hic) hmod_i).1
  have hmap_back : ((partsList mu.2).take i').map (· + 1) = (partsList lam.2).take i' := by
    rw [htake, List.map_map]
    conv_rhs => rw [← List.map_id ((partsList lam.2).take i')]
    refine List.map_congr_left fun c hc ↦ ?_
    have hge := mem_take_ge_of_sortedGE (sortedGE_partsList lam.2) hi1 (by omega) hc
    rw [← partAt_eq_getElem lam.2 hi1 hic] at hge
    dsimp [Function.comp_def]; omega
  refine ⟨hi', ?_⟩
  rw [← hi', invCase2List, hmap_back, hdrop, List.take_append_drop i' (partsList lam.2)]

private theorem not_exists_mod1_between_iff {d u v : ℕ} (hd : 1 ≤ d) (hv1 : 1 ≤ v) (hvu : v ≤ u)
    (hmodv : ¬ (v ≡ 1 [MOD d + 1])) :
    (¬ (u ≡ 1 [MOD d + 1]) ∧ u - v ≤ (u - 2) % (d + 1)) ↔
      ¬ ∃ q : ℕ, v < q * (d + 1) + 1 ∧ q * (d + 1) + 1 ≤ u := by
  constructor
  · rintro ⟨hmodu, hle⟩ ⟨q, hqv, hqu⟩
    have hu_ne : u ≠ q * (d + 1) + 1 := by
      intro heq
      apply hmodu
      rw [heq, Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
    have hu_ge : q * (d + 1) + 2 ≤ u := by omega
    have hdiv := Nat.div_add_mod (u - 2) (d + 1)
    set qu := (u - 2) / (d + 1)
    set ru := (u - 2) % (d + 1)
    have hq_le : q ≤ qu := by
      by_contra hlt
      have hmul : (qu + 1) * (d + 1) ≤ q * (d + 1) := Nat.mul_le_mul_right (d + 1) (by omega)
      have hmul2 : (qu + 1) * (d + 1) = (d + 1) * qu + (d + 1) := by ring
      have hru : ru < d + 1 := Nat.mod_lt _ (by omega)
      omega
    have hmul : q * (d + 1) ≤ qu * (d + 1) := Nat.mul_le_mul_right (d + 1) hq_le
    have hmul2 : qu * (d + 1) = (d + 1) * qu := Nat.mul_comm _ _
    omega
  · intro hno
    obtain ⟨hv2, hr0⟩ := rem_lt_of_not_modEq hd hv1 hmodv
    set q0 := (v - 2) / (d + 1)
    set r0 := (v - 2) % (d + 1)
    have hv_eq : v = q0 * (d + 1) + r0 + 2 := by
      have hdiv := Nat.div_add_mod (v - 2) (d + 1)
      rw [Nat.mul_comm] at hdiv
      change q0 * (d + 1) + r0 = v - 2 at hdiv
      omega
    have hu_le : u ≤ (q0 + 1) * (d + 1) := by
      by_contra hlt
      apply hno
      refine ⟨q0 + 1, ?_, by omega⟩
      have hmul : (q0 + 1) * (d + 1) = q0 * (d + 1) + d + 1 := by ring
      omega
    have hmodu : ¬ (u ≡ 1 [MOD d + 1]) := by
      intro hcong
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < d + 1)] at hcong
      have hdiv := Nat.div_add_mod u (d + 1)
      rw [hcong, Nat.mul_comm] at hdiv
      set qu := u / (d + 1)
      have h1 : q0 * (d + 1) < qu * (d + 1) := by omega
      have h2 : qu * (d + 1) < (q0 + 1) * (d + 1) := by omega
      have hq1 : q0 < qu := (Nat.mul_lt_mul_right (by omega : 0 < d + 1)).mp h1
      have hq2 : qu < q0 + 1 := (Nat.mul_lt_mul_right (by omega : 0 < d + 1)).mp h2
      omega
    refine ⟨hmodu, ?_⟩
    have hru_eq : u - 2 = (d + 1) * q0 + (u - (q0 * (d + 1) + 2)) := by
      have hmul : (d + 1) * q0 = q0 * (d + 1) := Nat.mul_comm _ _
      omega
    have hru_lt : u - (q0 * (d + 1) + 2) < d + 1 := by
      have hmul : (q0 + 1) * (d + 1) = q0 * (d + 1) + d + 1 := by ring
      omega
    have hmod_u : (u - 2) % (d + 1) = u - (q0 * (d + 1) + 2) := by
      rw [hru_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hru_lt]
    rw [hmod_u]
    omega

theorem xi_injOn {n d : ℕ} (hd : 1 ≤ d) : Set.InjOn (xi d) (M n d) := by
  rintro ⟨lam₁, i₁⟩ hx₁ ⟨lam₂, i₂⟩ hx₂ hxi
  have hy1 : xi d (lam₁, i₁) ∈ D n d := xi_mapsTo hd hx₁
  rcases hxi_eq : xi d (lam₁, i₁) with ⟨mu, j⟩
  rw [hxi_eq] at hy1 hxi
  by_cases hmod : partAt mu.2 j ≡ 1 [MOD d + 1]
  · obtain ⟨hi1, hL1⟩ := xi_unique_of_modEq hd hx₁ hxi_eq hmod
    obtain ⟨hi2, hL2⟩ := xi_unique_of_modEq hd hx₂ hxi.symm hmod
    have hparts : partsList lam₁.2 = partsList lam₂.2 := hL1.trans hL2.symm
    obtain ⟨hm, hheq⟩ := partsList_eq_iff_eq.mp hparts
    exact Prod.ext (Sigma.ext hm hheq) (hi1.trans hi2.symm)
  · have hnot_case2 : ∀ {lam : SizedPartition} {i : ℕ}, (lam, i) ∈ M n d →
        xi d (lam, i) = (mu, j) → (lam, i + 1) = (mu, j) := by
      intro lam i hx hxe
      have hsnd := congrArg Prod.snd hxe
      simp only [xi_snd] at hsnd
      by_cases hle : partAt lam.2 i - partAt lam.2 (i + 1) ≤ (partAt lam.2 i - 2) % (d + 1)
      · rw [xi_eq_xiList] at hxe
        dsimp only at hxe
        rwa [ite_eq_left_iff.mpr fun h ↦ absurd hle h] at hxe
      · have hmod' := xi_apply_case2_modEq hd hx (by omega)
        rw [hxe] at hmod'
        exact absurd (by simpa [hsnd] using hmod') hmod
    have he1 := hnot_case2 hx₁ hxi_eq
    have he2 := hnot_case2 hx₂ hxi.symm
    have hlam : lam₁ = lam₂ := (Prod.ext_iff.mp he1).1.trans (Prod.ext_iff.mp he2).1.symm
    have hi : i₁ + 1 = i₂ + 1 := (Prod.ext_iff.mp he1).2.trans (Prod.ext_iff.mp he2).2.symm
    exact Prod.ext hlam (Nat.succ.inj hi)

/-- **Theorem `thm:ineq` (`main.tex:269-271, 548, 697`), injective proof**: for all `d ≥ 1` and
`n : ℕ`, $\sum_{\lambda \in \mathcal{H}_n} \mathrm{mod}'_d(\lambda) \le
\sum_{\lambda \in \mathcal{H}_n} \mathrm{dif}_d(\lambda)$. -/
theorem sum_modComplCount_le_sum_difCount_injective {n d : ℕ} (hd : 1 ≤ d) :
    ∑ lam ∈ H n, modComplCount d lam.2 ≤ ∑ lam ∈ H n, difCount d lam.2 := by
  rw [← card_M_eq_sum_modComplCount, ← card_D_eq_sum_difCount]
  exact Finset.card_le_card_of_injOn (xi d) (xi_mapsTo hd) (xi_injOn hd)

/-! ### Sharp image and complement characterization (`p:inject` repair) -/

/-- Exact complement characterization for $\mathcal{D}_{n,d} \setminus \xi(\mathcal{M}_{n,d})$ for
all `n` and `d ≥ 1` (repairing `p:inject` at `main.tex:702`). -/
theorem sdiff_image_xi_eq {n d : ℕ} (hd : 1 ≤ d) :
    D n d \ (M n d).image (xi d) =
      (D n d).filter fun (x : SizedPartition × ℕ) ↦
        ¬ (partAt x.1.2 x.2 ≡ 1 [MOD d + 1]) ∧
          ∃ q : ℕ, q < partAt x.1.2 (x.2 - 1) + 1 ∧
            partAt x.1.2 x.2 < q * (d + 1) + 1 ∧ q * (d + 1) + 1 ≤ partAt x.1.2 (x.2 - 1) := by
  ext ⟨mu, j⟩
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, not_exists, not_and]
  constructor
  · rintro ⟨hy, hno_img⟩
    refine ⟨hy, ?_⟩
    by_cases hmod : partAt mu.2 j ≡ 1 [MOD d + 1]
    · obtain ⟨x, hx, hxi⟩ := invCase2_exists hd hy hmod
      exact absurd hxi (hno_img x hx)
    · refine ⟨hmod, ?_⟩
      rcases mem_D_iff.mp hy with ⟨hmu, hj2, hjc, hdif⟩
      dsimp only at hmu hj2 hjc hdif
      set u := partAt mu.2 (j - 1)
      set v := partAt mu.2 j
      have hv1 : 1 ≤ v := one_le_partAt mu.2 (by omega) hjc
      have hvu : v ≤ u := partAt_antitone mu.2 (by omega) (by omega)
      by_contra hno
      have hno' : ¬ ∃ q : ℕ, v < q * (d + 1) + 1 ∧ q * (d + 1) + 1 ≤ u :=
        fun ⟨q, hqv, hqu⟩ ↦ hno ⟨q,
          Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right q (by omega)).trans
            ((Nat.le_succ _).trans hqu)), hqv, hqu⟩
      have hcond := (not_exists_mod1_between_iff hd hv1 hvu hmod).mpr hno'
      have hx_mem : (mu, j - 1) ∈ M n d :=
        mem_M_iff.mpr ⟨hmu, show 1 ≤ j - 1 from by omega,
          show j - 1 ≤ mu.2.parts.card from by omega, hcond.1⟩
      have hxi : xi d (mu, j - 1) = (mu, j) := by
        rw [xi_eq_xiList]
        dsimp only
        rw [show j - 1 + 1 = j from by omega, ite_eq_left_iff.mpr fun h ↦ absurd hcond.2 h]
      exact hno_img (mu, j - 1) hx_mem hxi
  · rintro ⟨hy, hmod, q, _, hqv, hqu⟩
    refine ⟨hy, ?_⟩
    rintro ⟨lam, i⟩ hx hxi
    have hcase1 : (lam, i + 1) = (mu, j) := by
      by_cases hle : partAt lam.2 i - partAt lam.2 (i + 1) ≤ (partAt lam.2 i - 2) % (d + 1)
      · rw [xi_eq_xiList] at hxi
        dsimp only at hxi
        rwa [ite_eq_left_iff.mpr fun h ↦ absurd hle h] at hxi
      · have hmod' := xi_apply_case2_modEq hd hx (by omega)
        have hsnd := congrArg Prod.snd hxi
        simp only [xi_snd] at hsnd
        rw [hxi] at hmod'
        exact absurd (by simpa [hsnd] using hmod') hmod
    have hlam_eq : lam = mu := (Prod.ext_iff.mp hcase1).1
    have hj_eq : i + 1 = j := (Prod.ext_iff.mp hcase1).2
    subst lam
    have hi_eq : i = j - 1 := by omega
    subst i
    have hx_mem := mem_M_iff.mp hx
    have hle : partAt mu.2 (j - 1) - partAt mu.2 j ≤ (partAt mu.2 (j - 1) - 2) % (d + 1) := by
      by_contra hgt
      have hgt' : (partAt mu.2 (j - 1) - 2) % (d + 1) <
          partAt mu.2 (j - 1) - partAt mu.2 (j - 1 + 1) := by
        rw [show j - 1 + 1 = j from by omega]
        exact Nat.lt_of_not_le hgt
      have hmod' := xi_apply_case2_modEq hd hx hgt'
      have hsnd := congrArg Prod.snd hxi
      simp only [xi_snd] at hsnd
      rw [hxi] at hmod'
      exact hmod (by simpa [hsnd] using hmod')
    rcases mem_D_iff.mp hy with ⟨_, hj2, hjc, hdif⟩
    dsimp only at hj2 hjc hdif
    have hv1 : 1 ≤ partAt mu.2 j := one_le_partAt mu.2 (by omega) hjc
    have hvu : partAt mu.2 j ≤ partAt mu.2 (j - 1) :=
      partAt_antitone mu.2 (by omega) (by omega)
    have hno := (not_exists_mod1_between_iff hd hv1 hvu hmod).mp ⟨hx_mem.2.2.2, hle⟩
    exact hno ⟨q, hqv, hqu⟩

/-- For `d ∈ {1, 2}`, the sharp complement coincides with the paper's `p:inject` RHS
(`main.tex:702`). -/
theorem sdiff_image_xi_eq_of_le_two {n d : ℕ} (hd : d = 1 ∨ d = 2) :
    D n d \ (M n d).image (xi d) =
      (D n d).filter fun x ↦ partAt x.1.2 (x.2 - 1) ≡ 1 [MOD d + 1] ∧
        ¬ (partAt x.1.2 x.2 ≡ 1 [MOD d + 1]) := by
  have hd1 : 1 ≤ d := by rcases hd with rfl | rfl <;> omega
  rw [sdiff_image_xi_eq hd1]
  ext ⟨mu, j⟩
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, hmodv, q, _, hqv, hqu⟩
    rcases mem_D_iff.mp hy with ⟨_, _, _, hdif⟩
    dsimp only at hdif hqv hqu hmodv
    have hu_eq : partAt mu.2 (j - 1) = q * (d + 1) + 1 := by
      rcases hd with rfl | rfl <;> omega
    refine ⟨hy, ?_, hmodv⟩
    rw [hu_eq, Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  · rintro ⟨hy, hmodu, hmodv⟩
    rcases mem_D_iff.mp hy with ⟨_, hj2, hjc, _⟩
    dsimp only at hj2 hjc hmodu hmodv
    have hv1 : 1 ≤ partAt mu.2 j := one_le_partAt mu.2 (by omega) hjc
    have hvu : partAt mu.2 j ≤ partAt mu.2 (j - 1) :=
      partAt_antitone mu.2 (by omega) (by omega)
    have hne : partAt mu.2 j ≠ partAt mu.2 (j - 1) := fun h ↦ by
      rw [h] at hmodv
      exact hmodv hmodu
    have hlt : partAt mu.2 j < partAt mu.2 (j - 1) := by omega
    have hum : partAt mu.2 (j - 1) % (d + 1) = 1 := by
      have hu := hmodu
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < d + 1)] at hu
      exact hu
    have hdiv := Nat.div_add_mod (partAt mu.2 (j - 1)) (d + 1)
    rw [hum, Nat.mul_comm] at hdiv
    refine ⟨hy, hmodv, partAt mu.2 (j - 1) / (d + 1),
      Nat.lt_succ_of_le (Nat.div_le_self _ _), by omega, by omega⟩

theorem card_sdiff_image_xi {n d : ℕ} (hd : 1 ≤ d) :
    (D n d).card - (M n d).card = (D n d \ (M n d).image (xi d)).card := by
  have hsub : (M n d).image (xi d) ⊆ D n d := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact xi_mapsTo hd hx
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn (xi_injOn hd)]

end Papers.arxiv_2204_02879
