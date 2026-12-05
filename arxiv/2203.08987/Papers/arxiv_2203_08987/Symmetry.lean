module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Alberts, Olivia Beckwith, Irfan
   Demetoglu, Robert Dicks, John H. Smith, Jasmine Wang, "Integer partitions with large Dyson
   rank", arXiv:2203.08987, https://arxiv.org/abs/2203.08987. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08987.Defs

/-!
# Large-Rank Symmetry and Part-Count Partitions (Proposition 1)

Formalizes Proposition 1 ( / ) and its supporting
bijection from *Integer partitions with large Dyson rank*
(`arXiv:2203.08987`, Sections 1 and 2.1):

1. `partsCardMemCount k` ($g(k)$): the number of integer partitions of $k$ for which the number
   of parts occurs as a part ($g(k) = 0$ for $k \le 0$).
2. `partsCardMemCount_eq_sub_partCount`: the explicit bijection proving
   $g(k) = p(k - 1) - p(k - 2)$ for all $k \ge 1$ (and for all $k \in \mathbb{Z}$ via the
   extended partition function $p(x)$).
3. `rankCount_le_partsCardMemCount`: for all $m, n \in \mathbb{Z}$, $N(m, n) \le g(n - |m|)$.
4. `rankCount_eq_partsCardMemCount`: equality $N(m, n) = g(n - |m|)$ whenever
   $|m| \ge n / 2 - 2$ (equivalently $n - 4 \le 2 |m|$).
5. `rankCount_le_sub_partCount` and `rankCount_eq_sub_partCount`: the combined bound and equality
   $N(m, n) \le g(n - |m|) = p(n - 1 - |m|) - p(n - 2 - |m|)$ for all $m, n \in \mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2203_08987.partsCardMemCount`,
  `Papers.arxiv_2203_08987.partsCardMemCount_eq_sub_partCount`
- `Papers.arxiv_2203_08987.rankCount_le_partsCardMemCount`,
  `Papers.arxiv_2203_08987.rankCount_eq_partsCardMemCount`
- `Papers.arxiv_2203_08987.rankCount_le_sub_partCount`,
  `Papers.arxiv_2203_08987.rankCount_eq_sub_partCount`

## Source correspondence

- `main.tex`:
  - Sec. 1 ($g(k)$) and : `partsCardMemCount`,
    `partsCardMemCount_eq_sub_partCount`.
  -  and : `rankCount_le_partsCardMemCount`,
    `rankCount_eq_partsCardMemCount`, `rankCount_le_sub_partCount`, `rankCount_eq_sub_partCount`.

## Formalization Notes

None for the declarations in this module (see `README.md#formalization-notes` for global notes).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2203_08987

/-! ### Partitions for which the number of parts is a part (`g(k)`) -/

/-- $g(k)$: the number of partitions of $k$ for which the number of parts occurs as a part,
equal to $0$ when $k \le 0$. -/
def partsCardMemCount (k : ℤ) : ℕ :=
  ((partSet k).filter fun mu ↦ mu.parts.card ∈ mu.parts).card

theorem partsCardMemCount_def (k : ℤ) :
    partsCardMemCount k =
      ((partSet k).filter fun mu ↦ mu.parts.card ∈ mu.parts).card := rfl

@[simp]
theorem partsCardMemCount_of_nonpos {k : ℤ} (hk : k ≤ 0) :
    partsCardMemCount k = 0 := by
  simp [partsCardMemCount_def, hk]

private lemma sum_map_add_one {l : Multiset ℕ} :
    (l.map (· + 1)).sum = l.sum + l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

private lemma sum_map_sub_one_of_two_le {l : Multiset ℕ} (h2 : ∀ x ∈ l, 2 ≤ x) :
    (l.map (· - 1)).sum + l.card = l.sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : 2 ≤ a := h2 a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 2 ≤ x := fun x hx ↦ h2 x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have := ih hs
    omega

private lemma map_add_one_map_sub_one_of_two_le {l : Multiset ℕ} (h2 : ∀ x ∈ l, 2 ≤ x) :
    (l.map (· - 1)).map (· + 1) = l := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' l]
  refine Multiset.map_congr rfl fun x hx ↦ ?_
  have hx2 := h2 x hx
  dsimp
  omega

private lemma map_sub_one_map_add_one {l : Multiset ℕ} :
    (l.map (· + 1)).map (· - 1) = l := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' l]
  exact Multiset.map_congr rfl fun x _ ↦ Nat.add_sub_cancel x 1

/-- Bijection formula: for every $k \ge 1$,
$g(k) = p(k - 1) - p(k - 2)$, and in fact this holds in $\mathbb{Z}$ for all $k \in \mathbb{Z}$. -/
theorem partsCardMemCount_eq_sub_partCount (k : ℤ) :
    (partsCardMemCount k : ℤ) = (partCount (k - 1) : ℤ) - (partCount (k - 2) : ℤ) := by
  by_cases hk1 : k ≤ 0
  · simp [hk1, partCount_of_neg (by omega : k - 1 < 0),
      partCount_of_neg (by omega : k - 2 < 0)]
  · have hk_pos : 1 ≤ k := by omega
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have hg1 : partsCardMemCount 1 = 1 := by
        rw [partsCardMemCount_def, partSet_of_pos (by omega)]
        have h1 : (1 : ℤ).toNat = 1 := rfl
        have hfilt : ((Finset.univ : Finset (Nat.Partition (1 : ℤ).toNat)).filter
            fun mu ↦ mu.parts.card ∈ mu.parts) = Finset.univ := by
          rw [Finset.filter_eq_self]
          intro mu _
          have hmu_parts : mu.parts = {1} := by
            let mu' : Nat.Partition 1 := h1 ▸ mu
            have hall : ∀ a ∈ mu'.parts, a = 1 := fun a ha ↦ by
              have ha1 : 0 < a := mu'.parts_pos ha
              have ha2 : a ≤ 1 := (Multiset.le_sum_of_mem ha).trans_eq mu'.parts_sum
              omega
            have hrep := Multiset.eq_replicate_card.mpr hall
            have hsum := congrArg Multiset.sum hrep
            rw [mu'.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
            have hp : mu'.parts = {1} := by
              rw [hrep, ← hsum]
              rfl
            exact hp
          rw [hmu_parts]
          simp
        rw [hfilt, Finset.card_univ]
        rfl
      have hp0 : partCount ((1 : ℤ) - 1) = 1 := by simp
      have hpneg : partCount ((1 : ℤ) - 2) = 0 := partCount_of_neg (by omega)
      rw [hg1, hp0, hpneg]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      let K : ℕ := k.toNat
      have hK2 : 2 ≤ K := by omega
      have hK_cast : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have hK1_cast : (K - 1 : ℕ) = (k - 1).toNat := by omega
      have hK2_cast : (K - 2 : ℕ) = (k - 2).toNat := by omega
      have hp1_eq : partCount (k - 1) = Fintype.card (Nat.Partition (K - 1)) := by
        have h : partCount (k - 1) = Fintype.card (Nat.Partition (k - 1).toNat) := by
          rw [partCount_def, ite_eq_left]
          omega
        rw [h, ← hK1_cast]
      have hp2_eq : partCount (k - 2) = Fintype.card (Nat.Partition (K - 2)) := by
        have h : partCount (k - 2) = Fintype.card (Nat.Partition (k - 2).toNat) := by
          rw [partCount_def, ite_eq_left]
          omega
        rw [h, ← hK2_cast]
      have hmem : ((Finset.univ : Finset (Nat.Partition (K - 1))).filter
          fun lam ↦ 1 ∈ lam.parts).card = Fintype.card (Nat.Partition (K - 2)) := by
        rw [← Finset.card_univ]
        let fwd1 : ∀ lam : Nat.Partition (K - 1), 1 ∈ lam.parts → Nat.Partition (K - 2) :=
          fun lam h1 ↦
          { parts := lam.parts.erase 1
            parts_pos := fun hx ↦ lam.parts_pos (Multiset.mem_of_mem_erase hx)
            parts_sum := by
              have h := congrArg Multiset.sum (Multiset.cons_erase h1)
              rw [Multiset.sum_cons, lam.parts_sum] at h
              omega }
        refine Finset.card_bij
          (fun lam hlam ↦ fwd1 lam (Finset.mem_filter.mp hlam).2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro lam₁ hlam₁ lam₂ hlam₂ heq
          have h1₁ : 1 ∈ lam₁.parts := (Finset.mem_filter.mp hlam₁).2
          have h1₂ : 1 ∈ lam₂.parts := (Finset.mem_filter.mp hlam₂).2
          have he := congrArg Nat.Partition.parts heq
          change lam₁.parts.erase 1 = lam₂.parts.erase 1 at he
          apply Nat.Partition.ext
          rw [← Multiset.cons_erase h1₁, ← Multiset.cons_erase h1₂, he]
        · intro mu _
          let lam : Nat.Partition (K - 1) :=
            { parts := 1 ::ₘ mu.parts
              parts_pos := by
                intro x hx
                rcases Multiset.mem_cons.mp hx with rfl | hx
                · omega
                · exact mu.parts_pos hx
              parts_sum := by
                rw [Multiset.sum_cons, mu.parts_sum]
                omega }
          refine ⟨lam, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.mem_cons_self _ _⟩,
            ?_⟩
          apply Nat.Partition.ext
          exact Multiset.erase_cons_head 1 mu.parts
      have hdisj : Disjoint
          ((Finset.univ : Finset (Nat.Partition (K - 1))).filter fun lam ↦ 1 ∈ lam.parts)
          ((Finset.univ : Finset (Nat.Partition (K - 1))).filter fun lam ↦ 1 ∉ lam.parts) := by
        rw [Finset.disjoint_filter]
        intro lam _ h1 h2
        exact h2 h1
      have hunion : ((Finset.univ : Finset (Nat.Partition (K - 1))).filter
            fun lam ↦ 1 ∈ lam.parts) ∪
          ((Finset.univ : Finset (Nat.Partition (K - 1))).filter
            fun lam ↦ 1 ∉ lam.parts) = Finset.univ := by
        ext lam
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ em (1 ∈ lam.parts)⟩
      have hcard_tot : Fintype.card (Nat.Partition (K - 1)) =
          Fintype.card (Nat.Partition (K - 2)) +
          ((Finset.univ : Finset (Nat.Partition (K - 1))).filter
            fun lam ↦ 1 ∉ lam.parts).card := by
        conv_lhs => rw [← Finset.card_univ, ← hunion]
        rw [Finset.card_union_of_disjoint hdisj, hmem]
      have hp_sub : (partCount (k - 1) : ℤ) - (partCount (k - 2) : ℤ) =
          (((Finset.univ : Finset (Nat.Partition (K - 1))).filter
            fun lam ↦ 1 ∉ lam.parts).card : ℤ) := by
        rw [hp1_eq, hp2_eq, hcard_tot]
        push_cast
        omega
      rw [hp_sub]
      congr 1
      rw [partsCardMemCount_def, partSet_of_pos (by omega)]
      change ((Finset.univ : Finset (Nat.Partition K)).filter
          fun mu ↦ mu.parts.card ∈ mu.parts).card =
        ((Finset.univ : Finset (Nat.Partition (K - 1))).filter
          fun lam ↦ 1 ∉ lam.parts).card
      symm
      let fwd : ∀ lam : Nat.Partition (K - 1), 1 ∉ lam.parts → Nat.Partition K := fun lam hno1 ↦
        { parts := (lam.parts.card + 1) ::ₘ lam.parts.map (· - 1)
          parts_pos := by
            intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hx
            · omega
            · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
              have hy1 : 1 ≤ y := lam.parts_pos hy
              have hy_ne1 : y ≠ 1 := fun h ↦ hno1 (h ▸ hy)
              omega
          parts_sum := by
            have h2 : ∀ y ∈ lam.parts, 2 ≤ y := fun y hy ↦ by
              have hy1 := lam.parts_pos hy
              have hne1 : y ≠ 1 := fun h ↦ hno1 (h ▸ hy)
              omega
            have hsum := sum_map_sub_one_of_two_le h2
            rw [Multiset.sum_cons, lam.parts_sum] at *
            omega }
      refine Finset.card_bij
        (fun lam hlam ↦ fwd lam (Finset.mem_filter.mp hlam).2) ?_ ?_ ?_
      · intro lam hlam
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (Multiset.card ((lam.parts.card + 1) ::ₘ lam.parts.map (· - 1))) ∈
          ((lam.parts.card + 1) ::ₘ lam.parts.map (· - 1))
        rw [Multiset.card_cons, Multiset.card_map]
        exact Multiset.mem_cons_self _ _
      · intro lam₁ hlam₁ lam₂ hlam₂ heq
        have hno₁ : 1 ∉ lam₁.parts := (Finset.mem_filter.mp hlam₁).2
        have hno₂ : 1 ∉ lam₂.parts := (Finset.mem_filter.mp hlam₂).2
        have hparts_eq := congrArg Nat.Partition.parts heq
        change (lam₁.parts.card + 1) ::ₘ lam₁.parts.map (· - 1) =
          (lam₂.parts.card + 1) ::ₘ lam₂.parts.map (· - 1) at hparts_eq
        have hcard_eq : lam₁.parts.card = lam₂.parts.card := by
          have hc := congrArg Multiset.card hparts_eq
          simp only [Multiset.card_cons, Multiset.card_map] at hc
          omega
        rw [hcard_eq] at hparts_eq
        have htail := Multiset.cons_inj_right _ |>.mp hparts_eq
        have hmap := congrArg (Multiset.map (· + 1)) htail
        have h2₁ : ∀ x ∈ lam₁.parts, 2 ≤ x := fun x hx ↦ by
          have := lam₁.parts_pos hx
          have hne : x ≠ 1 := fun h ↦ hno₁ (h ▸ hx)
          omega
        have h2₂ : ∀ x ∈ lam₂.parts, 2 ≤ x := fun x hx ↦ by
          have := lam₂.parts_pos hx
          have hne : x ≠ 1 := fun h ↦ hno₂ (h ▸ hx)
          omega
        rw [map_add_one_map_sub_one_of_two_le h2₁, map_add_one_map_sub_one_of_two_le h2₂] at hmap
        exact Nat.Partition.ext hmap
      · intro mu hmu
        have hc_mem : mu.parts.card ∈ mu.parts := (Finset.mem_filter.mp hmu).2
        let rem := mu.parts.erase mu.parts.card
        have hrem_card : rem.card + 1 = mu.parts.card := Multiset.card_erase_add_one hc_mem
        have hrem_sum : rem.sum + mu.parts.card = K := by
          have h := congrArg Multiset.sum (Multiset.cons_erase hc_mem)
          rw [Multiset.sum_cons, mu.parts_sum, add_comm] at h
          exact h
        have hrem_pos : ∀ x ∈ rem, 0 < x := fun x hx ↦ mu.parts_pos (Multiset.mem_of_mem_erase hx)
        let lam : Nat.Partition (K - 1) :=
          { parts := rem.map (· + 1)
            parts_pos := by
              intro x hx
              obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
              omega
            parts_sum := by
              rw [sum_map_add_one]
              omega }
        have hlam_no1 : 1 ∉ lam.parts := by
          change 1 ∉ rem.map (· + 1)
          intro h1
          obtain ⟨y, hy, hy1⟩ := Multiset.mem_map.mp h1
          have := hrem_pos y hy
          omega
        refine ⟨lam, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam_no1⟩, ?_⟩
        apply Nat.Partition.ext
        change (lam.parts.card + 1) ::ₘ lam.parts.map (· - 1) = mu.parts
        have hlam_parts : lam.parts = rem.map (· + 1) := rfl
        have hlam_card : lam.parts.card + 1 = mu.parts.card := by
          rw [hlam_parts, Multiset.card_map, hrem_card]
        rw [hlam_card, hlam_parts, map_sub_one_map_add_one, Multiset.cons_erase hc_mem]

/-! ### Main symmetry proposition ( and ) -/

private lemma rankCount_le_partsCardMemCount_nonneg {m n : ℤ} (hm : 0 ≤ m) :
    rankCount m n ≤ partsCardMemCount (n - m) := by
  by_cases hnm : n - m ≤ 0
  · rw [partsCardMemCount_of_nonpos hnm]
    by_cases hn0 : n ≤ 0
    · simp [hn0]
    · have hn1 : 1 ≤ n := by omega
      exact (rankCount_eq_zero_of_abs_gt hn1 (by rw [abs_of_nonneg hm]; omega)).le
  · have hnm_pos : 1 ≤ n - m := by omega
    have hn_pos : 1 ≤ n := by omega
    let N : ℕ := n.toNat
    let K : ℕ := (n - m).toNat
    let M : ℕ := m.toNat
    have hN1 : 1 ≤ N := by omega
    have hK1 : 1 ≤ K := by omega
    have hN_cast : (N : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hK_cast : (K : ℤ) = n - m := Int.toNat_of_nonneg (by omega)
    have hM_cast : (M : ℤ) = m := Int.toNat_of_nonneg hm
    have hNMK : M + K = N := by omega
    rw [rankCount_def, partsCardMemCount_def, partSet_of_pos hn_pos, partSet_of_pos hnm_pos]
    change ((Finset.univ : Finset (Nat.Partition N)).filter fun lam ↦ dysonRank lam = m).card ≤
      ((Finset.univ : Finset (Nat.Partition K)).filter fun mu ↦ mu.parts.card ∈ mu.parts).card
    let fFun : ∀ lam : Nat.Partition N, dysonRank lam = m → Nat.Partition K := fun lam hlam ↦
      have hl_mem : lam.largestPart ∈ lam.parts := Nat.Partition.largestPart_mem_parts hN1 lam
      have hrk : (lam.largestPart : ℤ) - (lam.parts.card : ℤ) = m := by
        simpa [dysonRank_def] using hlam
      let rem := lam.parts.erase lam.largestPart
      have hrem_sum : rem.sum + lam.largestPart = N := by
        have h := congrArg Multiset.sum (Multiset.cons_erase hl_mem)
        rw [Multiset.sum_cons, lam.parts_sum, add_comm] at h
        exact h
      have hc_pos : 0 < lam.parts.card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hl_mem⟩
      { parts := lam.parts.card ::ₘ rem
        parts_pos := by
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact hc_pos
          · exact lam.parts_pos (Multiset.mem_of_mem_erase hx)
        parts_sum := by
          rw [Multiset.sum_cons]
          omega }
    let f : Nat.Partition N → Nat.Partition K := fun lam ↦
      if hlam : dysonRank lam = m then fFun lam hlam else Nat.Partition.indiscrete K
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro lam hlam
      have hlam' : dysonRank lam = m := (Finset.mem_filter.mp hlam).2
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
      have hf : f lam = fFun lam hlam' := by
        dsimp [f]
        rw [dite_eq_left]
        exact hlam'
      have hparts : (f lam).parts = lam.parts.card ::ₘ lam.parts.erase lam.largestPart := by
        rw [hf]
      have hl_mem := Nat.Partition.largestPart_mem_parts hN1 lam
      have hrem_card : (lam.parts.erase lam.largestPart).card + 1 = lam.parts.card :=
        Multiset.card_erase_add_one hl_mem
      rw [hparts, Multiset.card_cons, hrem_card]
      exact Multiset.mem_cons_self _ _
    · intro lam₁ hlam₁ lam₂ hlam₂ heq
      have hlam₁' : dysonRank lam₁ = m := (Finset.mem_filter.mp hlam₁).2
      have hlam₂' : dysonRank lam₂ = m := (Finset.mem_filter.mp hlam₂).2
      have hparts_eq := congrArg Nat.Partition.parts heq
      have hf₁ : f lam₁ = fFun lam₁ hlam₁' := by
        dsimp [f]
        rw [dite_eq_left]
        exact hlam₁'
      have hf₂ : f lam₂ = fFun lam₂ hlam₂' := by
        dsimp [f]
        rw [dite_eq_left]
        exact hlam₂'
      rw [hf₁, hf₂] at hparts_eq
      change lam₁.parts.card ::ₘ lam₁.parts.erase lam₁.largestPart =
        lam₂.parts.card ::ₘ lam₂.parts.erase lam₂.largestPart at hparts_eq
      have hcard_eq : lam₁.parts.card = lam₂.parts.card := by
        have hc := congrArg Multiset.card hparts_eq
        have hl₁ := Nat.Partition.largestPart_mem_parts hN1 lam₁
        have hl₂ := Nat.Partition.largestPart_mem_parts hN1 lam₂
        have hc₁ := Multiset.card_erase_add_one hl₁
        have hc₂ := Multiset.card_erase_add_one hl₂
        rw [Multiset.card_cons, Multiset.card_cons] at hc
        omega
      have hl_eq₁ : lam₁.largestPart = M + lam₁.parts.card := by
        rw [dysonRank_def] at hlam₁'; omega
      have hl_eq₂ : lam₂.largestPart = M + lam₂.parts.card := by
        rw [dysonRank_def] at hlam₂'; omega
      have hlargest_eq : lam₁.largestPart = lam₂.largestPart := by omega
      rw [hcard_eq] at hparts_eq
      have htail := Multiset.cons_inj_right _ |>.mp hparts_eq
      apply Nat.Partition.ext
      have hce₁ := Multiset.cons_erase (Nat.Partition.largestPart_mem_parts hN1 lam₁)
      have hce₂ := Multiset.cons_erase (Nat.Partition.largestPart_mem_parts hN1 lam₂)
      rw [← hce₁, ← hce₂]
      calc lam₁.largestPart ::ₘ lam₁.parts.erase lam₁.largestPart
          = lam₂.largestPart ::ₘ lam₁.parts.erase lam₁.largestPart := by rw [hlargest_eq]
        _ = lam₂.largestPart ::ₘ lam₂.parts.erase lam₂.largestPart := by rw [htail]

/-- Proposition 1 (inequality part, ): for all $m, n \in \mathbb{Z}$,
$N(m, n) \le g(n - |m|)$. -/
theorem rankCount_le_partsCardMemCount (m n : ℤ) :
    rankCount m n ≤ partsCardMemCount (n - |m|) := by
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm]
    exact rankCount_le_partsCardMemCount_nonneg hm
  · rw [abs_of_neg hm, ← rankCount_neg m n]
    exact rankCount_le_partsCardMemCount_nonneg (by omega)

private lemma rankCount_eq_partsCardMemCount_nonneg {m n : ℤ} (hm : 0 ≤ m)
    (hge : n - 4 ≤ 2 * m) :
    rankCount m n = partsCardMemCount (n - m) := by
  by_cases hnm : n - m ≤ 0
  · rw [partsCardMemCount_of_nonpos hnm]
    by_cases hn0 : n ≤ 0
    · simp [hn0]
    · exact rankCount_eq_zero_of_abs_gt (by omega) (by rw [abs_of_nonneg hm]; omega)
  · have hnm_pos : 1 ≤ n - m := by omega
    have hn_pos : 1 ≤ n := by omega
    let N : ℕ := n.toNat
    let K : ℕ := (n - m).toNat
    let M : ℕ := m.toNat
    have hN1 : 1 ≤ N := by omega
    have hK1 : 1 ≤ K := by omega
    have hN_cast : (N : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hK_cast : (K : ℤ) = n - m := Int.toNat_of_nonneg (by omega)
    have hM_cast : (M : ℤ) = m := Int.toNat_of_nonneg hm
    have hNMK : M + K = N := by omega
    rw [rankCount_def, partsCardMemCount_def, partSet_of_pos hn_pos, partSet_of_pos hnm_pos]
    change ((Finset.univ : Finset (Nat.Partition N)).filter fun lam ↦ dysonRank lam = m).card =
      ((Finset.univ : Finset (Nat.Partition K)).filter fun mu ↦ mu.parts.card ∈ mu.parts).card
    let f : ∀ lam : Nat.Partition N, dysonRank lam = m → Nat.Partition K := fun lam hlam ↦
      have hl_mem : lam.largestPart ∈ lam.parts := Nat.Partition.largestPart_mem_parts hN1 lam
      have hrk : (lam.largestPart : ℤ) - (lam.parts.card : ℤ) = m := by
        simpa [dysonRank_def] using hlam
      let rem := lam.parts.erase lam.largestPart
      have hrem_sum : rem.sum + lam.largestPart = N := by
        have h := congrArg Multiset.sum (Multiset.cons_erase hl_mem)
        rw [Multiset.sum_cons, lam.parts_sum, add_comm] at h
        exact h
      have hrem_card : rem.card + 1 = lam.parts.card := Multiset.card_erase_add_one hl_mem
      have hc_pos : 0 < lam.parts.card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hl_mem⟩
      { parts := lam.parts.card ::ₘ rem
        parts_pos := by
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact hc_pos
          · exact lam.parts_pos (Multiset.mem_of_mem_erase hx)
        parts_sum := by
          rw [Multiset.sum_cons]
          omega }
    refine Finset.card_bij
      (fun lam hlam ↦ f lam (Finset.mem_filter.mp hlam).2) ?_ ?_ ?_
    · intro lam hlam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (Multiset.card (lam.parts.card ::ₘ lam.parts.erase lam.largestPart)) ∈
        lam.parts.card ::ₘ lam.parts.erase lam.largestPart
      have hl_mem : lam.largestPart ∈ lam.parts := Nat.Partition.largestPart_mem_parts hN1 lam
      have hrem_card : (lam.parts.erase lam.largestPart).card + 1 = lam.parts.card :=
        Multiset.card_erase_add_one hl_mem
      rw [Multiset.card_cons, hrem_card]
      exact Multiset.mem_cons_self _ _
    · intro lam₁ hlam₁ lam₂ hlam₂ heq
      have hlam₁' : dysonRank lam₁ = m := (Finset.mem_filter.mp hlam₁).2
      have hlam₂' : dysonRank lam₂ = m := (Finset.mem_filter.mp hlam₂).2
      have hparts_eq := congrArg Nat.Partition.parts heq
      change lam₁.parts.card ::ₘ lam₁.parts.erase lam₁.largestPart =
        lam₂.parts.card ::ₘ lam₂.parts.erase lam₂.largestPart at hparts_eq
      have hcard_eq : lam₁.parts.card = lam₂.parts.card := by
        have hc := congrArg Multiset.card hparts_eq
        have hl₁ := Nat.Partition.largestPart_mem_parts hN1 lam₁
        have hl₂ := Nat.Partition.largestPart_mem_parts hN1 lam₂
        have hc₁ := Multiset.card_erase_add_one hl₁
        have hc₂ := Multiset.card_erase_add_one hl₂
        rw [Multiset.card_cons, Multiset.card_cons] at hc
        omega
      have hl_eq₁ : lam₁.largestPart = M + lam₁.parts.card := by
        rw [dysonRank_def] at hlam₁'
        omega
      have hl_eq₂ : lam₂.largestPart = M + lam₂.parts.card := by
        rw [dysonRank_def] at hlam₂'
        omega
      have hlargest_eq : lam₁.largestPart = lam₂.largestPart := by omega
      rw [hcard_eq] at hparts_eq
      have htail := Multiset.cons_inj_right _ |>.mp hparts_eq
      apply Nat.Partition.ext
      have hce₁ := Multiset.cons_erase (Nat.Partition.largestPart_mem_parts hN1 lam₁)
      have hce₂ := Multiset.cons_erase (Nat.Partition.largestPart_mem_parts hN1 lam₂)
      rw [← hce₁, ← hce₂]
      calc lam₁.largestPart ::ₘ lam₁.parts.erase lam₁.largestPart
          = lam₂.largestPart ::ₘ lam₁.parts.erase lam₁.largestPart := by rw [hlargest_eq]
        _ = lam₂.largestPart ::ₘ lam₂.parts.erase lam₂.largestPart := by rw [htail]
    · intro mu hmu
      have hmu_mem : mu.parts.card ∈ mu.parts := (Finset.mem_filter.mp hmu).2
      let c := mu.parts.card
      let rem := mu.parts.erase c
      have hrem_card : rem.card + 1 = c := Multiset.card_erase_add_one hmu_mem
      have hrem_sum : rem.sum + c = K := by
        have h := congrArg Multiset.sum (Multiset.cons_erase hmu_mem)
        rw [Multiset.sum_cons, mu.parts_sum, add_comm] at h
        exact h
      have hc_pos : 1 ≤ c := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hmu_mem⟩
      have hrem_le : ∀ a ∈ rem, a ≤ c + M := by
        intro a ha
        have ha_le : a ≤ rem.sum := Multiset.le_sum_of_mem ha
        by_cases hc1 : c = 1
        · have hrem0 : rem = 0 := by
            have hc0 : rem.card = 0 := by omega
            exact Multiset.card_eq_zero.mp hc0
          rw [hrem0] at ha
          simp at ha
        · have hc2 : 2 ≤ c := by omega
          have hcm : (c : ℤ) + (M : ℤ) ≥ (K : ℤ) - (c : ℤ) := by omega
          omega
      let delta : Nat.Partition N :=
        { parts := (c + M) ::ₘ rem
          parts_pos := by
            intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hx
            · omega
            · exact mu.parts_pos (Multiset.mem_of_mem_erase hx)
          parts_sum := by
            rw [Multiset.sum_cons]
            omega }
      have hdelta_card : delta.parts.card = c := by
        change ((c + M) ::ₘ rem).card = c
        rw [Multiset.card_cons, hrem_card]
      have hdelta_largest : delta.largestPart = c + M := by
        rw [Nat.Partition.largestPart_eq_iff (by omega)]
        refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact le_rfl
        · exact hrem_le a ha
      have hdelta_rk : dysonRank delta = m := by
        rw [dysonRank_def, hdelta_largest, hdelta_card]
        omega
      refine ⟨delta, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdelta_rk⟩, ?_⟩
      apply Nat.Partition.ext
      have hdelta_erase : delta.parts.erase delta.largestPart = rem := by
        rw [hdelta_largest]
        exact Multiset.erase_cons_head (c + M) rem
      change delta.parts.card ::ₘ delta.parts.erase delta.largestPart = mu.parts
      rw [hdelta_card, hdelta_erase, Multiset.cons_erase hmu_mem]

/-- Proposition 1 (equality part, ): whenever $|m| \ge n / 2 - 2$
(equivalently $n - 4 \le 2 |m|$), $N(m, n) = g(n - |m|)$. -/
theorem rankCount_eq_partsCardMemCount {m n : ℤ} (hm : n - 4 ≤ 2 * |m|) :
    rankCount m n = partsCardMemCount (n - |m|) := by
  rcases le_or_gt 0 m with hm0 | hm0
  · rw [abs_of_nonneg hm0] at hm ⊢
    exact rankCount_eq_partsCardMemCount_nonneg hm0 hm
  · rw [abs_of_neg hm0] at hm ⊢
    rw [← rankCount_neg m n]
    exact rankCount_eq_partsCardMemCount_nonneg (by omega) hm

/-- Proposition 1 combined inequality form:
for all $m, n \in \mathbb{Z}$, $N(m, n) \le p(n - 1 - |m|) - p(n - 2 - |m|)$. -/
theorem rankCount_le_sub_partCount (m n : ℤ) :
    (rankCount m n : ℤ) ≤ (partCount (n - 1 - |m|) : ℤ) - (partCount (n - 2 - |m|) : ℤ) := by
  have h1 : (rankCount m n : ℤ) ≤ (partsCardMemCount (n - |m|) : ℤ) :=
    Int.ofNat_le.mpr (rankCount_le_partsCardMemCount m n)
  have h2 := partsCardMemCount_eq_sub_partCount (n - |m|)
  rw [show n - |m| - 1 = n - 1 - |m| by ring, show n - |m| - 2 = n - 2 - |m| by ring] at h2
  linarith

/-- Proposition 1 combined equality form:
for all $m, n \in \mathbb{Z}$ with $|m| \ge n / 2 - 2$ (i.e. $n - 4 \le 2 |m|$),
$N(m, n) = p(n - 1 - |m|) - p(n - 2 - |m|)$. -/
theorem rankCount_eq_sub_partCount {m n : ℤ} (hm : n - 4 ≤ 2 * |m|) :
    (rankCount m n : ℤ) = (partCount (n - 1 - |m|) : ℤ) - (partCount (n - 2 - |m|) : ℤ) := by
  have h1 := rankCount_eq_partsCardMemCount hm
  have h2 := partsCardMemCount_eq_sub_partCount (n - |m|)
  rw [show n - |m| - 1 = n - 1 - |m| by ring, show n - |m| - 2 = n - 2 - |m| by ring] at h2
  omega

/-- Concrete non-vacuity check for Proposition 1 (`rankCount_eq_sub_partCount` and strict
inequality outside $|m| \ge n / 2 - 2$): at $n = 6, m = 1$, $|m| = 1 \ge 6/2 - 2 = 1$ gives
$N(1, 6) = g(5) = p(4) - p(3) = 5 - 3 = 2$. -/
theorem proposition_symmetry_witness :
    rankCount 1 6 = 2 ∧ partsCardMemCount 5 = 2 ∧
      (partCount 4 : ℤ) - (partCount 3 : ℤ) = 2 := by
  have hp3 : partCount 3 = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, partCount_ofNat]
    let q1 : Nat.Partition 3 := Nat.Partition.ofSums 3 {3} rfl
    let q2 : Nat.Partition 3 := Nat.Partition.ofSums 3 {2, 1} rfl
    let q3 : Nat.Partition 3 := Nat.Partition.ofSums 3 {1, 1, 1} rfl
    have hq1 : q1.parts = {3} := by dsimp [q1, Nat.Partition.ofSums]; decide
    have hq2 : q2.parts = {2, 1} := by dsimp [q2, Nat.Partition.ofSums]; decide
    have hq3 : q3.parts = {1, 1, 1} := by dsimp [q3, Nat.Partition.ofSums]; decide
    have h12 : q1 ≠ q2 := fun h ↦ by
      have hp := congrArg Nat.Partition.parts h
      rw [hq1, hq2] at hp; revert hp; decide
    have h13 : q1 ≠ q3 := fun h ↦ by
      have hp := congrArg Nat.Partition.parts h
      rw [hq1, hq3] at hp; revert hp; decide
    have h23 : q2 ≠ q3 := fun h ↦ by
      have hp := congrArg Nat.Partition.parts h
      rw [hq2, hq3] at hp; revert hp; decide
    have huniv : (Finset.univ : Finset (Nat.Partition 3)) = {q1, q2, q3} := by
      ext lam
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hs : lam.parts.sort (· ≥ ·) = [3] ∨ lam.parts.sort (· ≥ ·) = [2, 1] ∨
          lam.parts.sort (· ≥ ·) = [1, 1, 1] := by
        have hsort_sum : (lam.parts.sort (· ≥ ·)).sum = 3 := by
          rw [← Multiset.sum_coe, Multiset.sort_eq, lam.parts_sum]
        have hsort_pos : ∀ x ∈ lam.parts.sort (· ≥ ·), 0 < x :=
          fun x hx ↦ lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
        have hpair := Multiset.pairwise_sort lam.parts (· ≥ ·)
        generalize lam.parts.sort (· ≥ ·) = w at hsort_sum hsort_pos hpair
        rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
        · simp at hsort_sum
        · left; simp only [List.sum_cons, List.sum_nil, add_zero] at hsort_sum; subst hsort_sum; rfl
        · right; left
          simp only [List.sum_cons, List.sum_nil, add_zero] at hsort_sum
          have hab : a ≥ b := (List.pairwise_cons.mp hpair).1 b (by simp)
          have ha := hsort_pos a (by simp)
          have hb := hsort_pos b (by simp)
          have ha2 : a = 2 := by omega
          have hb1 : b = 1 := by omega
          subst ha2 hb1; rfl
        · right; right
          simp only [List.sum_cons, List.sum_nil, add_zero] at hsort_sum
          have ha := hsort_pos a (by simp)
          have hb := hsort_pos b (by simp)
          have hc := hsort_pos c (by simp)
          have ha1 : a = 1 := by omega
          have hb1 : b = 1 := by omega
          have hc1 : c = 1 := by omega
          subst ha1 hb1 hc1; rfl
        · have ha := hsort_pos a (by simp)
          have hb := hsort_pos b (by simp)
          have hc := hsort_pos c (by simp)
          have hd := hsort_pos d (by simp)
          simp only [List.sum_cons] at hsort_sum
          omega
      rcases hs with hs | hs | hs
      · left; apply Nat.Partition.ext; rw [hq1]
        simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hs
      · right; left; apply Nat.Partition.ext; rw [hq2]
        have h0 : lam.parts = (([2, 1] : List ℕ) : Multiset ℕ) := by
          simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hs
        exact h0
      · right; right; apply Nat.Partition.ext; rw [hq3]
        have h0 : lam.parts = (([1, 1, 1] : List ℕ) : Multiset ℕ) := by
          simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hs
        exact h0
    rw [← Finset.card_univ, huniv]
    simp [h12, h13, h23]
  have hp4 : partCount 4 = 5 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, partCount_ofNat]
    let q1 : Nat.Partition 4 := Nat.Partition.ofSums 4 {4} rfl
    let q2 : Nat.Partition 4 := Nat.Partition.ofSums 4 {3, 1} rfl
    let q3 : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 2} rfl
    let q4 : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 1, 1} rfl
    let q5 : Nat.Partition 4 := Nat.Partition.ofSums 4 {1, 1, 1, 1} rfl
    have hq1 : q1.parts = {4} := by dsimp [q1, Nat.Partition.ofSums]; decide
    have hq2 : q2.parts = {3, 1} := by dsimp [q2, Nat.Partition.ofSums]; decide
    have hq3 : q3.parts = {2, 2} := by dsimp [q3, Nat.Partition.ofSums]; decide
    have hq4 : q4.parts = {2, 1, 1} := by dsimp [q4, Nat.Partition.ofSums]; decide
    have hq5 : q5.parts = {1, 1, 1, 1} := by dsimp [q5, Nat.Partition.ofSums]; decide
    have hne : ∀ {x y : Nat.Partition 4}, x.parts ≠ y.parts → x ≠ y :=
      fun hxy h ↦ hxy (congrArg Nat.Partition.parts h)
    have h12 : q1 ≠ q2 := hne (by rw [hq1, hq2]; decide)
    have h13 : q1 ≠ q3 := hne (by rw [hq1, hq3]; decide)
    have h14 : q1 ≠ q4 := hne (by rw [hq1, hq4]; decide)
    have h15 : q1 ≠ q5 := hne (by rw [hq1, hq5]; decide)
    have h23 : q2 ≠ q3 := hne (by rw [hq2, hq3]; decide)
    have h24 : q2 ≠ q4 := hne (by rw [hq2, hq4]; decide)
    have h25 : q2 ≠ q5 := hne (by rw [hq2, hq5]; decide)
    have h34 : q3 ≠ q4 := hne (by rw [hq3, hq4]; decide)
    have h35 : q3 ≠ q5 := hne (by rw [hq3, hq5]; decide)
    have h45 : q4 ≠ q5 := hne (by rw [hq4, hq5]; decide)
    have huniv : (Finset.univ : Finset (Nat.Partition 4)) = {q1, q2, q3, q4, q5} := by
      ext lam
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hsort4 : lam.parts.sort (· ≥ ·) = [4] ∨ lam.parts.sort (· ≥ ·) = [3, 1] ∨
          lam.parts.sort (· ≥ ·) = [2, 2] ∨ lam.parts.sort (· ≥ ·) = [2, 1, 1] ∨
          lam.parts.sort (· ≥ ·) = [1, 1, 1, 1] := by
        have hsort_sum : (lam.parts.sort (· ≥ ·)).sum = 4 := by
          rw [← Multiset.sum_coe, Multiset.sort_eq, lam.parts_sum]
        have hsort_pos : ∀ x ∈ lam.parts.sort (· ≥ ·), 0 < x :=
          fun x hx ↦ lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
        have hpair := Multiset.pairwise_sort lam.parts (· ≥ ·)
        generalize lam.parts.sort (· ≥ ·) = w at hsort_sum hsort_pos hpair
        rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
        · simp at hsort_sum
        · left
          simp only [List.sum_cons, List.sum_nil, add_zero] at hsort_sum
          subst hsort_sum; rfl
        · simp only [List.sum_cons, List.sum_nil, add_zero] at hsort_sum
          have hab : a ≥ b := (List.pairwise_cons.mp hpair).1 b (by simp)
          have ha := hsort_pos a (by simp)
          have hb := hsort_pos b (by simp)
          rcases show (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · right; left; rfl
          · right; right; left; rfl
        · right; right; right; left
          simp only [List.sum_cons, List.sum_nil, add_zero] at hsort_sum
          have hab : a ≥ b := (List.pairwise_cons.mp hpair).1 b (by simp)
          have hbc : b ≥ c :=
            (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 c (by simp)
          have ha := hsort_pos a (by simp)
          have hb := hsort_pos b (by simp)
          have hc := hsort_pos c (by simp)
          obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ b = 1 ∧ c = 1 := by omega
          rfl
        · right; right; right; right
          simp only [List.sum_cons, List.sum_nil, add_zero] at hsort_sum
          have ha := hsort_pos a (by simp)
          have hb := hsort_pos b (by simp)
          have hc := hsort_pos c (by simp)
          have hd := hsort_pos d (by simp)
          obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
          rfl
        · have ha := hsort_pos a (by simp)
          have hb := hsort_pos b (by simp)
          have hc := hsort_pos c (by simp)
          have hd := hsort_pos d (by simp)
          have he := hsort_pos e (by simp)
          simp only [List.sum_cons] at hsort_sum
          omega
      rcases hsort4 with hs | hs | hs | hs | hs
      · left; apply Nat.Partition.ext; rw [hq1]
        simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hs
      · right; left; apply Nat.Partition.ext; rw [hq2]
        have h0 : lam.parts = (([3, 1] : List ℕ) : Multiset ℕ) := by
          simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hs
        exact h0
      · right; right; left; apply Nat.Partition.ext; rw [hq3]
        have h0 : lam.parts = (([2, 2] : List ℕ) : Multiset ℕ) := by
          simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hs
        exact h0
      · right; right; right; left; apply Nat.Partition.ext; rw [hq4]
        have h0 : lam.parts = (([2, 1, 1] : List ℕ) : Multiset ℕ) := by
          simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hs
        exact h0
      · right; right; right; right; apply Nat.Partition.ext; rw [hq5]
        have h0 : lam.parts = (([1, 1, 1, 1] : List ℕ) : Multiset ℕ) := by
          simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hs
        exact h0
    rw [← Finset.card_univ, huniv]
    simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have h5 : partsCardMemCount 5 = 2 := by
    have heq := partsCardMemCount_eq_sub_partCount 5
    norm_num at heq
    rw [hp4, hp3] at heq
    omega
  have hr16 : rankCount 1 6 = 2 := by
    have heq := rankCount_eq_partsCardMemCount (m := 1) (n := 6) (by decide)
    norm_num at heq
    omega
  exact ⟨hr16, h5, by omega⟩

end Papers.arxiv_2203_08987
