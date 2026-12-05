module

/- Source paper attribution (adapted work):
   Adapted from: Nathan Nichols, "The Binary Enots Wolley Sequence",
   arXiv:2207.01448 (v2, 2022-10-03), https://arxiv.org/abs/2207.01448.
   Copyright (c) 2022 Nathan Nichols, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization; no endorsement
   by the original author is implied.
-/

public import Papers.arxiv_2207_01448.FirstAppearance

/-!
# Surjectivity of the Binary Enots Wolley Sequence

Formalizes Section 2 of Nathan Nichols, *The Binary Enots Wolley Sequence* (`arXiv:2207.01448v2`),
culminating in the main surjectivity theorem onto all positive integers of binary weight at least
`2`.

## Main declarations

* `Papers.arxiv_2207_01448.exists_isFirstBitAt`: every bit index `v : ℕ` appears in
  `binaryEnotsWolley`.
* `Papers.arxiv_2207_01448.charFun_two_pow_zero_one_infinite`: **Lemma 1** (`lemma2`,
  lines 190–210) — for every `m : ℕ`, `charFun (2 ^ m)` has infinitely many `01` transitions.
* `Papers.arxiv_2207_01448.mem_range_of_zero_one_infinite`: **Theorem 4** (`theorem3`,
  lines 235–239) — if `k > 0`, `s₂(k) ≥ 2`, and `charFun k` has infinitely many `01` transitions,
  then `k` appears in `binaryEnotsWolley`.
* `Papers.arxiv_2207_01448.mem_range_of_popcount_two_zero_one_infinite`: **Lemma 2** (`lemma1`,
  lines 212–232) — the `s₂(k) = 2` specialization of Theorem 4.
* `Papers.arxiv_2207_01448.not_eventually_charFun_eq_one`: **Lemma 3** (`lemma2`,
  lines 241–269) — for `k = 2 ^ p + 2 ^ q` with `p ≠ q`, `charFun k` is not eventually `1`.
* `Papers.arxiv_2207_01448.mem_range_of_two_le_popcount`: **Theorem 5** (`theorem6`,
  lines 271–278) — every positive integer `n` with `s₂(n) ≥ 2` appears in `binaryEnotsWolley`.
* `Papers.arxiv_2207_01448.mem_range_binaryEnotsWolley_iff`: exact characterization of the range
  of `binaryEnotsWolley` on positive indices as `{1, 2} ∪ {n | 2 ≤ n.popcount}`.

## Source correspondence

* `main_enots.tex` (Section 2):
  * Lemma 1 (`lemma2`, lines 190–210) — `charFun_two_pow_zero_one_infinite`
  * Lemma 2 (`lemma1`, lines 212–232) — `mem_range_of_popcount_two_zero_one_infinite`
  * Theorem 4 (`theorem3`, lines 235–239) — `mem_range_of_zero_one_infinite`
  * Lemma 3 (`lemma2`, lines 241–269) — `not_eventually_charFun_eq_one`
  * Theorem 5 (`theorem6`, lines 271–278) — `mem_range_of_two_le_popcount`
-/

public section

namespace Papers.arxiv_2207_01448

/-! ### Bitwise support and set-transition helpers -/

private theorem sum_two_pow_range_lt (b : ℕ) : ∑ x ∈ Finset.range b, 2 ^ x < 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem lt_two_pow_of_forall_mem_equivBitIndices_lt {n b : ℕ}
    (hb : ∀ x ∈ Finset.equivBitIndices n, x < b) : n < 2 ^ b := by
  have hsub : Finset.equivBitIndices n ⊆ Finset.range b :=
    fun x hx ↦ Finset.mem_range.mpr (hb x hx)
  calc
    n = ∑ x ∈ Finset.equivBitIndices n, 2 ^ x :=
      (Finset.equivBitIndices.symm_apply_apply n).symm
    _ ≤ ∑ x ∈ Finset.range b, 2 ^ x := Finset.sum_le_sum_of_subset hsub
    _ < 2 ^ b := sum_two_pow_range_lt b

private theorem equivBitIndices_two_pow_add_add {u v m : ℕ}
    (huv : u ≠ v) (hum : u ≠ m) (hvm : v ≠ m) :
    Finset.equivBitIndices (2 ^ u + 2 ^ v + 2 ^ m) = {u, v, m} := by
  have hsum : 2 ^ u + 2 ^ v + 2 ^ m = Finset.equivBitIndices.symm ({u, v, m} : Finset ℕ) := by
    change 2 ^ u + 2 ^ v + 2 ^ m = ∑ j ∈ ({u, v, m} : Finset ℕ), 2 ^ j
    have hu_not : u ∉ ({v, m} : Finset ℕ) := by simp [huv, hum]
    rw [Finset.sum_insert hu_not, Finset.sum_pair hvm]
    omega
  rw [hsum, Finset.equivBitIndices.apply_symm_apply]

private theorem exists_zero_one_of_infinite_zero_and_one {f : ℕ → ℕ}
    (hf01 : ∀ i, f i = 0 ∨ f i = 1)
    (hzero : Set.Infinite {i | 1 ≤ i ∧ f i = 0})
    (hone : Set.Infinite {i | 1 ≤ i ∧ f i = 1}) :
    Set.Infinite {j | 1 ≤ j ∧ f j = 0 ∧ f (j + 1) = 1} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨j₀, ⟨hj₀_ge, hj₀_val⟩, hj₀_gt⟩ := (Set.infinite_iff_exists_gt.mp hzero) N
  obtain ⟨j₁, ⟨_, hj₁_val⟩, hj₁_gt⟩ := (Set.infinite_iff_exists_gt.mp hone) j₀
  let P : ℕ → Prop := fun t ↦ j₀ < t ∧ f t = 1
  have hex : ∃ t, P t := ⟨j₁, hj₁_gt, hj₁_val⟩
  classical
  let t := Nat.find hex
  have ht : j₀ < t ∧ f t = 1 := Nat.find_spec hex
  have ht_prev_ne : f (t - 1) ≠ 1 := by
    rcases eq_or_lt_of_le (show j₀ + 1 ≤ t by omega) with heq | hlt
    · rw [show t - 1 = j₀ by omega, hj₀_val]
      decide
    · intro h1
      exact Nat.find_min hex (by omega : t - 1 < t) ⟨by omega, h1⟩
  have ht_prev_zero : f (t - 1) = 0 := by
    rcases hf01 (t - 1) with h0 | h1
    · exact h0
    · exact absurd h1 ht_prev_ne
  refine ⟨t - 1, ⟨by omega, ht_prev_zero, ?_⟩, by omega⟩
  rw [show t - 1 + 1 = t by omega]
  exact ht.2

private theorem charFun_two_pow_no_triple_one (m j : ℕ) (hj : 1 ≤ j)
    (h1 : charFun (2 ^ m) j = 1) : charFun (2 ^ m) (j + 2) = 0 := by
  rw [charFun_two_pow_eq_one_iff] at h1
  rw [charFun_two_pow_eq_zero_iff]
  have hdisj := binaryEnotsWolley_disjoint_sub_two (show 2 < j + 2 by omega)
  rw [show j + 2 - 2 = j by omega] at hdisj
  exact Finset.disjoint_right.mp hdisj h1

private theorem eventually_zero_of_finite_zero_one_two_pow (m : ℕ)
    (hfin : ¬ Set.Infinite {j | 1 ≤ j ∧ charFun (2 ^ m) j = 0 ∧ charFun (2 ^ m) (j + 1) = 1}) :
    ∃ i', 4 ≤ i' ∧ ∀ i, i' < i → charFun (2 ^ m) i = 0 := by
  rw [Set.not_infinite] at hfin
  let M : ℕ := if h : hfin.toFinset.Nonempty then max 4 (hfin.toFinset.max' h + 1) else 4
  have hM4 : 4 ≤ M := by
    dsimp only [M]
    split_ifs <;> omega
  have hno01 : ∀ j, M ≤ j → ¬ (charFun (2 ^ m) j = 0 ∧ charFun (2 ^ m) (j + 1) = 1) := by
    intro j hj ⟨h0, h1⟩
    have hjmem : j ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨by omega, h0, h1⟩
    dsimp only [M] at hj
    split_ifs at hj with hne
    · have hle : j ≤ hfin.toFinset.max' hne := Finset.le_max' _ j hjmem
      omega
    · exact False.elim (hne ⟨j, hjmem⟩)
  have hzero_from : ∀ k, M ≤ k → charFun (2 ^ m) k = 0 →
      ∀ i, k ≤ i → charFun (2 ^ m) i = 0 := by
    intro k hk hzk i hik
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
    induction d with
    | zero => simpa using hzk
    | succ d ih =>
      have hd : charFun (2 ^ m) (k + d) = 0 := ih (by omega)
      rcases charFun_eq_zero_or_one (2 ^ m) (k + d + 1) with h0 | h1
      · exact h0
      · exact absurd ⟨hd, h1⟩ (hno01 (k + d) (by omega))
  by_cases hM0 : charFun (2 ^ m) M = 0
  · exact ⟨M, hM4, fun i hi ↦ hzero_from M le_rfl hM0 i (by omega)⟩
  · have hM1 : charFun (2 ^ m) M = 1 := by
      rcases charFun_eq_zero_or_one (2 ^ m) M with h0 | h1
      · exact absurd h0 hM0
      · exact h1
    rcases charFun_eq_zero_or_one (2 ^ m) (M + 1) with h10 | h11
    · exact ⟨M + 1, by omega, fun i hi ↦ hzero_from (M + 1) (by omega) h10 i (by omega)⟩
    · have h20 : charFun (2 ^ m) (M + 2) = 0 :=
        charFun_two_pow_no_triple_one m M (by omega) hM1
      exact ⟨M + 2, by omega, fun i hi ↦ hzero_from (M + 2) (by omega) h20 i (by omega)⟩

/-! ### Every bit index appears in `binaryEnotsWolley` -/

/-- Every bit position `v : ℕ` eventually appears in `binaryEnotsWolley` at a unique first
appearance index `n ≥ 1`. -/
theorem exists_isFirstBitAt (v : ℕ) : ∃ n, IsFirstBitAt v n := by
  by_cases hv0 : v = 0
  · subst hv0
    exact ⟨1, isFirstBitAt_zero_one⟩
  by_cases hv1 : v = 1
  · subst hv1
    exact ⟨2, isFirstBitAt_one_two⟩
  have hv2 : 2 ≤ v := by omega
  have happears : ∃ n, 1 ≤ n ∧ v ∈ Finset.equivBitIndices (binaryEnotsWolley n) := by
    by_contra hnever
    push Not at hnever
    have hunbounded : ∃ n, 1 ≤ n ∧ 2 ^ v ≤ binaryEnotsWolley n := by
      by_contra hbd
      push Not at hbd
      let S : Finset ℕ := Finset.Icc 1 (2 ^ v + 1)
      have himg : S.image binaryEnotsWolley ⊆ Finset.range (2 ^ v) := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (hbd j hj.1)
      have hinj : Set.InjOn binaryEnotsWolley (S : Set ℕ) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
        exact binaryEnotsWolley_injective_of_pos ha.1 hb.1 hab
      have hcard : S.card ≤ (Finset.range (2 ^ v)).card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg
      rw [Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel] at hcard
      omega
    have hgt_exists :
        ∃ n, 1 ≤ n ∧ ∃ c, v < c ∧ c ∈ Finset.equivBitIndices (binaryEnotsWolley n) := by
      obtain ⟨n, hn1, hge⟩ := hunbounded
      by_contra hno
      push Not at hno
      have hlt : binaryEnotsWolley n < 2 ^ v := by
        apply lt_two_pow_of_forall_mem_equivBitIndices_lt
        intro x hx
        have hle : x ≤ v := by
          by_contra hxgt
          exact hno n hn1 x (by omega) hx
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact absurd hx (hnever n hn1)
        · exact hlt
      omega
    classical
    let n := Nat.find hgt_exists
    have hn_spec : 1 ≤ n ∧ ∃ c, v < c ∧ c ∈ Finset.equivBitIndices (binaryEnotsWolley n) :=
      Nat.find_spec hgt_exists
    obtain ⟨c, hvc, hcn⟩ := hn_spec.2
    have hn2 : 2 < n := by
      by_contra hle2
      have hn_cases : n ≤ 2 := by omega
      interval_cases n
      · omega
      · rw [binaryEnotsWolley_one, show (1 : ℕ) = 2 ^ 0 by rfl, equivBitIndices_two_pow,
          Finset.mem_singleton] at hcn
        omega
      · rw [binaryEnotsWolley_two, show (2 : ℕ) = 2 ^ 1 by rfl, equivBitIndices_two_pow,
          Finset.mem_singleton] at hcn
        omega
    have hlt_prev :
        ∀ j, 1 ≤ j → j < n → ∀ x ∈ Finset.equivBitIndices (binaryEnotsWolley j), x < v := by
      intro j hj1 hjn x hx
      have hle : x ≤ v := by
        by_contra hxgt
        exact Nat.find_min hgt_exists hjn ⟨hj1, x, by omega, hx⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd hx (hnever j hj1)
      · exact hlt
    let T := Finset.equivBitIndices (binaryEnotsWolley (n - 1)) \
      Finset.equivBitIndices (binaryEnotsWolley (n - 2))
    have hT : T.Nonempty := binaryEnotsWolley_sdiff_nonempty (by omega)
    obtain ⟨w, hwT⟩ := hT
    rw [Finset.mem_sdiff] at hwT
    have hw_lt : w < v := hlt_prev (n - 1) (by omega) (by omega) w hwT.1
    have hvw : v ≠ w := by omega
    have hsupp : Finset.equivBitIndices (2 ^ v + 2 ^ w) = {v, w} :=
      equivBitIndices_two_pow_add_two_pow hvw
    have hv_not_p1 : v ∉ Finset.equivBitIndices (binaryEnotsWolley (n - 1)) :=
      hnever (n - 1) (by omega)
    have hv_not_p2 : v ∉ Finset.equivBitIndices (binaryEnotsWolley (n - 2)) :=
      hnever (n - 2) (by omega)
    have hunused : ∀ j, 1 ≤ j → j < n → binaryEnotsWolley j ≠ 2 ^ v + 2 ^ w := by
      intro j hj1 hjn heq
      have hv_mem : v ∈ Finset.equivBitIndices (binaryEnotsWolley j) := by
        rw [heq, hsupp]
        simp
      exact hnever j hj1 hv_mem
    have hcand : IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1))
        (2 ^ v + 2 ^ w) := by
      refine ⟨by positivity, ?_, ?_, ?_⟩
      · rw [Finset.not_disjoint_iff]
        exact ⟨w, by simp [hsupp], hwT.1⟩
      · rw [Finset.disjoint_left, hsupp]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv_not_p2
        · exact hwT.2
      · exact ⟨v, Finset.mem_sdiff.mpr ⟨by simp [hsupp], hv_not_p1⟩⟩
    have hle : binaryEnotsWolley n ≤ 2 ^ v + 2 ^ w :=
      binaryEnotsWolley_min_of_candidate hn2 hunused hcand
    have h2c_le : 2 ^ c ≤ binaryEnotsWolley n := two_pow_le_of_mem_equivBitIndices hcn
    have hpow_w : 2 ^ w < 2 ^ v := Nat.pow_lt_pow_right (by omega) hw_lt
    have hpow_v1 : 2 ^ (v + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at hpow_v1
    omega
  classical
  let n := Nat.find happears
  have hn_spec : 1 ≤ n ∧ v ∈ Finset.equivBitIndices (binaryEnotsWolley n) :=
    Nat.find_spec happears
  exact ⟨n, hn_spec.1, hn_spec.2, fun j hj1 hjn hmem ↦
    Nat.find_min happears hjn ⟨hj1, hmem⟩⟩

/-! ### Lemma 1 (`lemma2`, lines 190–210): `01` transitions for powers of `2` -/

private theorem two_pow_add_add_contradiction {m i' a n u v : ℕ}
    (hma : m ≤ a) (hn_gt : i' + 4 < n)
    (hlt_a : ∀ t, 1 ≤ t → t ≤ i' + 4 →
      ∀ x ∈ Finset.equivBitIndices (binaryEnotsWolley t), x < a)
    (hm_not : ∀ t, i' < t → m ∉ Finset.equivBitIndices (binaryEnotsWolley t))
    (hu_p1 : u ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 1)))
    (hu_not_p2 : u ∉ Finset.equivBitIndices (binaryEnotsWolley (n - 2)))
    (han_eq : binaryEnotsWolley n = 2 ^ (a + 4) + 2 ^ u)
    (hva : a < v) (hvb : v < a + 4) (hvu : v ≠ u)
    (hv_not_n2 : v ∉ Finset.equivBitIndices (binaryEnotsWolley (n - 2))) : False := by
  have hvm : v ≠ m := by omega
  have hum : u ≠ m := fun h ↦ hm_not (n - 1) (by omega) (h ▸ hu_p1)
  have hsupp : Finset.equivBitIndices (2 ^ u + 2 ^ v + 2 ^ m) = {u, v, m} :=
    equivBitIndices_two_pow_add_add hvu.symm hum hvm
  have hunused : ∀ j, 1 ≤ j → j < n → binaryEnotsWolley j ≠ 2 ^ u + 2 ^ v + 2 ^ m := by
    intro j hj1 hjn heq
    rcases le_or_gt j i' with hle | hgt
    · have hv_mem : v ∈ Finset.equivBitIndices (binaryEnotsWolley j) := by
        rw [heq, hsupp]
        simp
      exact absurd (hlt_a j hj1 (by omega) v hv_mem) (by omega)
    · have hm_mem : m ∈ Finset.equivBitIndices (binaryEnotsWolley j) := by
        rw [heq, hsupp]
        simp
      exact hm_not j hgt hm_mem
  have hcand : IsStepCandidate (binaryEnotsWolley (n - 2)) (binaryEnotsWolley (n - 1))
      (2 ^ u + 2 ^ v + 2 ^ m) := by
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · rw [Finset.not_disjoint_iff]
      exact ⟨u, by simp [hsupp], hu_p1⟩
    · rw [Finset.disjoint_left, hsupp]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu_not_p2
      · exact hv_not_n2
      · exact hm_not (n - 2) (by omega)
    · exact ⟨m, Finset.mem_sdiff.mpr ⟨by simp [hsupp], hm_not (n - 1) (by omega)⟩⟩
  have hle : binaryEnotsWolley n ≤ 2 ^ u + 2 ^ v + 2 ^ m :=
    binaryEnotsWolley_min_of_candidate (by omega) hunused hcand
  have hpow_v : 2 ^ v ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_m : 2 ^ m < 2 ^ (a + 3) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow_b : 2 ^ (a + 3) + 2 ^ (a + 3) = 2 ^ (a + 4) := by
    rw [← two_mul, ← pow_succ']
  rw [han_eq] at hle
  omega

private theorem erase_bit_sub_two_contradiction {m i' a n vkeep verase y : ℕ}
    (hma : m ≤ a) (hn_gt : i' + 4 < n)
    (hlt_a : ∀ t, 1 ≤ t → t ≤ i' + 4 →
      ∀ x ∈ Finset.equivBitIndices (binaryEnotsWolley t), x < a)
    (hm_not : ∀ t, i' < t → m ∉ Finset.equivBitIndices (binaryEnotsWolley t))
    (hvk_a : a < vkeep) (hve_a : a < verase) (hkeep_ne : vkeep ≠ verase)
    (hvk_n2 : vkeep ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 2)))
    (hve_n2 : verase ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 2)))
    (hy_sdiff : y ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 2)) \ {verase})
    (hy_n3 : y ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 3))) : False := by
  let S' : Finset ℕ :=
    insert m (Finset.equivBitIndices (binaryEnotsWolley (n - 2)) \ {verase})
  let m' : ℕ := Finset.equivBitIndices.symm S'
  have hsupp_m' : Finset.equivBitIndices m' = S' := Finset.equivBitIndices.apply_symm_apply S'
  have hm_n2 : m ∉ Finset.equivBitIndices (binaryEnotsWolley (n - 2)) := hm_not (n - 2) (by omega)
  have hm_not_sdiff : m ∉ Finset.equivBitIndices (binaryEnotsWolley (n - 2)) \ {verase} :=
    fun hmem ↦ hm_n2 (Finset.mem_sdiff.mp hmem).1
  have hm'_add : m' + 2 ^ verase = binaryEnotsWolley (n - 2) + 2 ^ m := by
    have hm'_sum : m' =
        2 ^ m + ∑ z ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 2)) \ {verase}, 2 ^ z := by
      change Finset.equivBitIndices.symm S' = _
      change ∑ z ∈ S', 2 ^ z = _
      exact Finset.sum_insert hm_not_sdiff
    have hn2_sum : binaryEnotsWolley (n - 2) =
        2 ^ verase +
          ∑ z ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 2)) \ {verase}, 2 ^ z := by
      have hs := Finset.add_sum_erase (Finset.equivBitIndices (binaryEnotsWolley (n - 2)))
        (fun z ↦ 2 ^ z) hve_n2
      rw [Finset.erase_eq] at hs
      calc
        binaryEnotsWolley (n - 2) =
            ∑ z ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 2)), 2 ^ z :=
          (Finset.equivBitIndices.symm_apply_apply _).symm
        _ = _ := hs.symm
    omega
  have hm_lt_erase : 2 ^ m < 2 ^ verase := Nat.pow_lt_pow_right (by omega) (by omega)
  have hm'_lt : m' < binaryEnotsWolley (n - 2) := by omega
  have hunused' : ∀ j, 1 ≤ j → j < n - 2 → binaryEnotsWolley j ≠ m' := by
    intro j hj1 hjn heq
    rcases le_or_gt j i' with hle | hgt
    · have hvkeep_mem : vkeep ∈ Finset.equivBitIndices (binaryEnotsWolley j) := by
        rw [heq, hsupp_m']
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hvk_n2, by simp [hkeep_ne]⟩)
      exact absurd (hlt_a j hj1 (by omega) vkeep hvkeep_mem) (by omega)
    · have hm_mem : m ∈ Finset.equivBitIndices (binaryEnotsWolley j) := by
        rw [heq, hsupp_m']
        exact Finset.mem_insert_self m _
      exact hm_not j hgt hm_mem
  have hcand' : IsStepCandidate (binaryEnotsWolley (n - 2 - 2))
      (binaryEnotsWolley (n - 2 - 1)) m' := by
    rw [show n - 2 - 2 = n - 4 by omega, show n - 2 - 1 = n - 3 by omega]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pos_iff_equivBitIndices_nonempty, hsupp_m']
      exact ⟨m, Finset.mem_insert_self m _⟩
    · rw [Finset.not_disjoint_iff, hsupp_m']
      exact ⟨y, Finset.mem_insert_of_mem hy_sdiff, hy_n3⟩
    · rw [Finset.disjoint_left, hsupp_m']
      intro z hz hzn4
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact hm_not (n - 4) (by omega) hzn4
      · have hdisj4 := binaryEnotsWolley_disjoint_sub_two (show 2 < n - 2 by omega)
        rw [show n - 2 - 2 = n - 4 by omega] at hdisj4
        exact Finset.disjoint_left.mp hdisj4 (Finset.mem_sdiff.mp hz).1 hzn4
    · refine ⟨m, Finset.mem_sdiff.mpr ⟨?_, hm_not (n - 3) (by omega)⟩⟩
      rw [hsupp_m']
      exact Finset.mem_insert_self m _
  have hle' := binaryEnotsWolley_min_of_candidate (show 2 < n - 2 by omega) hunused' hcand'
  omega

/-- For every `m : ℕ`, the truth table of `charFun (2 ^ m)` has infinitely many occurrences of
`01`. -/
theorem charFun_two_pow_zero_one_infinite (m : ℕ) :
    Set.Infinite {j | 1 ≤ j ∧ charFun (2 ^ m) j = 0 ∧ charFun (2 ^ m) (j + 1) = 1} := by
  by_contra hfin
  obtain ⟨i', hi'4, hzero_after⟩ := eventually_zero_of_finite_zero_one_two_pow m hfin
  let S_used : Finset ℕ :=
    (Finset.Icc 1 (i' + 4)).biUnion (fun t ↦ Finset.equivBitIndices (binaryEnotsWolley t))
  let a : ℕ := max m (S_used.sup id + 1)
  have hma : m ≤ a := le_max_left _ _
  have hlt_a : ∀ t, 1 ≤ t → t ≤ i' + 4 →
      ∀ x ∈ Finset.equivBitIndices (binaryEnotsWolley t), x < a := by
    intro t ht1 hti x hx
    have hx_mem : x ∈ S_used :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, hti⟩, hx⟩
    have hle : x ≤ S_used.sup id := Finset.le_sup (f := id) hx_mem
    have ha_ge : S_used.sup id + 1 ≤ a := le_max_right _ _
    omega
  obtain ⟨n, hfirst⟩ := exists_isFirstBitAt (a + 4)
  have hn_gt : i' + 4 < n := by
    by_contra hle
    exact absurd (hlt_a n hfirst.1 (by omega) (a + 4) hfirst.2.1) (by omega)
  have hm_not : ∀ t, i' < t → m ∉ Finset.equivBitIndices (binaryEnotsWolley t) := fun t ht ↦
    charFun_two_pow_eq_zero_iff.mp (hzero_after t ht)
  obtain ⟨u, hu_sdiff, _, _, han_eq⟩ :=
    eq_two_pow_add_two_pow_of_isFirstBitAt (by omega : 2 < n) hfirst
  rw [Finset.mem_sdiff] at hu_sdiff
  let V : Finset ℕ := Finset.Ioo a (a + 4)
  have hV_card : (V \ {u}).card ≥ 2 := by
    have hcardV : V.card = 3 := by
      dsimp only [V]
      rw [Nat.card_Ioo]
      omega
    have hle := Finset.card_sdiff_add_card_inter V {u}
    have hinter : (V ∩ {u}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    omega
  obtain ⟨v₁, hv₁_mem, v₂, hv₂_mem, hv₁₂⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (V \ {u}).card)
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hv₁_mem hv₂_mem
  have hv₁_range : a < v₁ ∧ v₁ < a + 4 := Finset.mem_Ioo.mp hv₁_mem.1
  have hv₂_range : a < v₂ ∧ v₂ < a + 4 := Finset.mem_Ioo.mp hv₂_mem.1
  by_cases hv₁_n2 : v₁ ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 2))
  · by_cases hv₂_n2 : v₂ ∈ Finset.equivBitIndices (binaryEnotsWolley (n - 2))
    · have hndisj_3 : ¬ Disjoint (Finset.equivBitIndices (binaryEnotsWolley (n - 2)))
          (Finset.equivBitIndices (binaryEnotsWolley (n - 3))) := by
        have h := binaryEnotsWolley_not_disjoint_sub_one (show 2 < n - 2 by omega)
        rwa [show n - 2 - 1 = n - 3 by omega] at h
      rw [Finset.not_disjoint_iff] at hndisj_3
      obtain ⟨x, hxn2, hxn3⟩ := hndisj_3
      by_cases hxv₁ : x = v₁
      · exact erase_bit_sub_two_contradiction hma hn_gt hlt_a hm_not hv₁_range.1 hv₂_range.1
          hv₁₂ hv₁_n2 hv₂_n2 (Finset.mem_sdiff.mpr ⟨hxn2, by simp [hxv₁, hv₁₂]⟩) hxn3
      · exact erase_bit_sub_two_contradiction hma hn_gt hlt_a hm_not hv₂_range.1 hv₁_range.1
          hv₁₂.symm hv₂_n2 hv₁_n2 (Finset.mem_sdiff.mpr ⟨hxn2, by simp [hxv₁]⟩) hxn3
    · exact two_pow_add_add_contradiction hma hn_gt hlt_a hm_not hu_sdiff.1 hu_sdiff.2
        han_eq hv₂_range.1 hv₂_range.2 hv₂_mem.2 hv₂_n2
  · exact two_pow_add_add_contradiction hma hn_gt hlt_a hm_not hu_sdiff.1 hu_sdiff.2
      han_eq hv₁_range.1 hv₁_range.2 hv₁_mem.2 hv₁_n2

/-! ### Theorem 4 (`theorem3`) and Lemma 2 (`lemma1`): `01` transition criterion -/

private def IsPartialHit (k t : ℕ) : Prop :=
  charFun k t = 1 ∧ ¬ (Finset.equivBitIndices k ⊆ Finset.equivBitIndices (binaryEnotsWolley t))

private theorem subset_of_finite_candidates_zero_one {k j₀ : ℕ} (hk_pos : 0 < k)
    (hk_pop : 2 ≤ k.popcount) (hj₀ : 1 ≤ j₀)
    (hstep_bound : ∀ j, j₀ ≤ j → ¬ IsCandidateAt k (j + 2))
    {j : ℕ} (hj : j₀ ≤ j) (hj0 : charFun k j = 0) (hj1 : charFun k (j + 1) = 1) :
    Finset.equivBitIndices k ⊆ Finset.equivBitIndices (binaryEnotsWolley (j + 1)) ∧
      charFun k (j + 3) = 0 := by
  have hsub : Finset.equivBitIndices k ⊆ Finset.equivBitIndices (binaryEnotsWolley (j + 1)) := by
    by_contra hnsub
    rw [Finset.not_subset] at hnsub
    obtain ⟨r, hrk, hr_not⟩ := hnsub
    apply hstep_bound j hj
    refine ⟨by omega, hk_pop, hk_pos, ?_, ?_, ⟨r, Finset.mem_sdiff.mpr ⟨hrk, hr_not⟩⟩⟩
    · rw [show j + 2 - 1 = j + 1 by omega]
      exact charFun_eq_one_iff.mp hj1
    · rw [show j + 2 - 2 = j by omega]
      exact charFun_eq_zero_iff.mp hj0
  have hdisj3 : Disjoint (Finset.equivBitIndices k)
      (Finset.equivBitIndices (binaryEnotsWolley (j + 3))) := by
    have hdisj := binaryEnotsWolley_disjoint_sub_two (show 2 < j + 3 by omega)
    rw [show j + 3 - 2 = j + 1 by omega] at hdisj
    exact Finset.disjoint_of_subset_left hsub hdisj.symm
  exact ⟨hsub, charFun_eq_zero_iff.mpr hdisj3⟩

private theorem partialHit_eq_add_two {k j₀ t : ℕ} (hj₀ : 2 ≤ j₀)
    (hchar_j₀ : charFun k j₀ = 0)
    (hstep : ∀ j, j₀ ≤ j → charFun k j = 0 → charFun k (j + 1) = 1 →
      Finset.equivBitIndices k ⊆ Finset.equivBitIndices (binaryEnotsWolley (j + 1)) ∧
        charFun k (j + 3) = 0)
    (ht_gt : j₀ < t) (ht_hit : IsPartialHit k t) :
    3 ≤ t ∧ j₀ ≤ t - 2 ∧ charFun k (t - 2) = 0 ∧ charFun k (t - 2 + 1) = 1 := by
  let U : Finset ℕ := (Finset.Ico j₀ t).filter (fun u ↦ charFun k u = 0)
  have hU_ne : U.Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ht_gt⟩, hchar_j₀⟩⟩
  let u := U.max' hU_ne
  have hu_mem := Finset.max'_mem U hU_ne
  rw [Finset.mem_filter, Finset.mem_Ico] at hu_mem
  have hu_one : ∀ x, u < x → x ≤ t → charFun k x = 1 := by
    intro x hux hxt
    rcases eq_or_lt_of_le hxt with rfl | hxlt
    · exact ht_hit.1
    · by_contra hne1
      have hx0 : charFun k x = 0 := by
        rcases charFun_eq_zero_or_one k x with h0 | h1
        · exact h0
        · exact absurd h1 hne1
      have hx_mem : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hxlt⟩, hx0⟩
      have hxle := Finset.le_max' U x hx_mem
      omega
  have hu1_eq : charFun k (u + 1) = 1 := hu_one (u + 1) (by omega) (by omega)
  have hstep_u := hstep u hu_mem.1.1 hu_mem.2 hu1_eq
  have ht_lt_u3 : t < u + 3 := by
    by_contra hge
    have hu3_le : u + 3 ≤ t := by omega
    have hu3_one : charFun k (u + 3) = 1 := hu_one (u + 3) (by omega) hu3_le
    rw [hstep_u.2] at hu3_one
    omega
  have ht_ne_u1 : t ≠ u + 1 := by
    intro htu
    rw [htu] at ht_hit
    exact ht_hit.2 hstep_u.1
  have htu2 : t = u + 2 := by omega
  rw [htu2]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simpa [show u + 2 - 2 = u by omega] using hu_mem.2
  · simpa [show u + 2 - 2 + 1 = u + 1 by omega] using hu1_eq

private noncomputable def partialBranch (k b j : ℕ) : ℕ :=
  Finset.equivBitIndices.symm
    (insert b (Finset.equivBitIndices (binaryEnotsWolley (j + 1)) \ Finset.equivBitIndices k))

private theorem equivBitIndices_partialBranch (k b j : ℕ) :
    Finset.equivBitIndices (partialBranch k b j) =
      insert b (Finset.equivBitIndices (binaryEnotsWolley (j + 1)) \ Finset.equivBitIndices k) :=
  Finset.equivBitIndices.apply_symm_apply _

private theorem partialBranch_add_sdiff {k b j : ℕ}
    (hbk : b ∈ Finset.equivBitIndices k)
    (hsub : Finset.equivBitIndices k ⊆ Finset.equivBitIndices (binaryEnotsWolley (j + 1))) :
    partialBranch k b j + Finset.equivBitIndices.symm (Finset.equivBitIndices k \ {b}) =
      binaryEnotsWolley (j + 1) := by
  let A := insert b (Finset.equivBitIndices (binaryEnotsWolley (j + 1)) \ Finset.equivBitIndices k)
  let B := Finset.equivBitIndices k \ {b}
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hzB
    rw [Finset.mem_insert, Finset.mem_sdiff] at hzA
    rcases hzA with rfl | hzA
    · exact hzB.2 rfl
    · exact hzA.2 hzB.1
  have hunion : A ∪ B = Finset.equivBitIndices (binaryEnotsWolley (j + 1)) := by
    ext z
    simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hz
      rcases hz with (rfl | ⟨hz1, _⟩) | ⟨hz2, _⟩
      · exact hsub hbk
      · exact hz1
      · exact hsub hz2
    · intro hz
      by_cases hzk : z ∈ Finset.equivBitIndices k
      · by_cases hzb : z = b
        · left; left; exact hzb
        · right; exact ⟨hzk, hzb⟩
      · left; right; exact ⟨hz, hzk⟩
  change ∑ z ∈ A, 2 ^ z + ∑ z ∈ B, 2 ^ z = binaryEnotsWolley (j + 1)
  rw [← Finset.sum_union hdisj, hunion]
  exact Finset.equivBitIndices.symm_apply_apply (binaryEnotsWolley (j + 1))

private theorem partialBranch_appears {k b c j : ℕ} (hj2 : 2 ≤ j)
    (hbk : b ∈ Finset.equivBitIndices k) (hck : c ∈ Finset.equivBitIndices k) (hbc : b ≠ c)
    (hj0 : charFun k j = 0)
    (hsub : Finset.equivBitIndices k ⊆ Finset.equivBitIndices (binaryEnotsWolley (j + 1))) :
    ∃ t, 1 ≤ t ∧ t ≤ j ∧ binaryEnotsWolley t = partialBranch k b j ∧ IsPartialHit k t := by
  have hlt : partialBranch k b j < binaryEnotsWolley (j + 1) := by
    have hadd := partialBranch_add_sdiff hbk hsub
    have hc_mem : c ∈ Finset.equivBitIndices k \ {b} :=
      Finset.mem_sdiff.mpr ⟨hck, by simp [hbc.symm]⟩
    have h2c_le : 2 ^ c ≤ Finset.equivBitIndices.symm (Finset.equivBitIndices k \ {b}) := by
      change 2 ^ c ≤ ∑ z ∈ Finset.equivBitIndices k \ {b}, 2 ^ z
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc_mem
    have h2c_pos : 0 < 2 ^ c := by positivity
    omega
  have hcand : IsStepCandidate (binaryEnotsWolley (j + 1 - 2)) (binaryEnotsWolley (j + 1 - 1))
      (partialBranch k b j) := by
    rw [show j + 1 - 2 = j - 1 by omega, show j + 1 - 1 = j by omega]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pos_iff_equivBitIndices_nonempty, equivBitIndices_partialBranch]
      exact ⟨b, Finset.mem_insert_self b _⟩
    · have hndisj := binaryEnotsWolley_not_disjoint_sub_one (show 2 < j + 1 by omega)
      rw [show j + 1 - 1 = j by omega, Finset.not_disjoint_iff] at hndisj
      obtain ⟨y, hyn1, hyj⟩ := hndisj
      have hyk : y ∉ Finset.equivBitIndices k :=
        Finset.disjoint_left.mp (charFun_eq_zero_iff.mp hj0).symm hyj
      rw [Finset.not_disjoint_iff, equivBitIndices_partialBranch]
      exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hyn1, hyk⟩), hyj⟩
    · have hdisj := binaryEnotsWolley_disjoint_sub_two (show 2 < j + 1 by omega)
      rw [show j + 1 - 2 = j - 1 by omega] at hdisj
      rw [Finset.disjoint_left, equivBitIndices_partialBranch]
      intro z hz hzn1
      apply Finset.disjoint_left.mp hdisj _ hzn1
      rw [Finset.mem_insert, Finset.mem_sdiff] at hz
      rcases hz with rfl | hz
      · exact hsub hbk
      · exact hz.1
    · refine ⟨b, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · rw [equivBitIndices_partialBranch]
        exact Finset.mem_insert_self b _
      · exact Finset.disjoint_left.mp (charFun_eq_zero_iff.mp hj0) hbk
  have hused : ∃ t, 1 ≤ t ∧ t < j + 1 ∧ binaryEnotsWolley t = partialBranch k b j := by
    by_contra hnot_used
    push Not at hnot_used
    have hle := binaryEnotsWolley_min_of_candidate (show 2 < j + 1 by omega) hnot_used hcand
    omega
  obtain ⟨t, ht1, ht_lt, hteq⟩ := hused
  refine ⟨t, ht1, by omega, hteq, ?_, ?_⟩
  · rw [charFun_eq_one_iff, Finset.not_disjoint_iff]
    refine ⟨b, hbk, ?_⟩
    rw [hteq, equivBitIndices_partialBranch]
    exact Finset.mem_insert_self b _
  · intro hsub_t
    have hc_mem : c ∈ Finset.equivBitIndices (binaryEnotsWolley t) := hsub_t hck
    rw [hteq, equivBitIndices_partialBranch, Finset.mem_insert, Finset.mem_sdiff] at hc_mem
    rcases hc_mem with hcb | ⟨_, hcn⟩
    · exact hbc hcb.symm
    · exact hcn hck

/-- If `k > 0`, `s₂(k) ≥ 2`, and `charFun k` has infinitely many `01` transitions, then `k` appears
in `binaryEnotsWolley`. -/
theorem mem_range_of_zero_one_infinite {k : ℕ} (hk_pos : 0 < k) (hk_pop : 2 ≤ k.popcount)
    (hinf : Set.Infinite {j | 1 ≤ j ∧ charFun k j = 0 ∧ charFun k (j + 1) = 1}) :
    ∃ n, 1 ≤ n ∧ binaryEnotsWolley n = k := by
  classical
  by_contra hnot
  have hcand_fin' : {i | IsCandidateAt k i}.Finite := Set.not_infinite.mp fun hcand_inf ↦
    hnot (mem_range_of_infinite_isCandidateAt hk_pos hcand_inf fun _ hi ↦ hi)
  let M₀ : ℕ := if h : hcand_fin'.toFinset.Nonempty then hcand_fin'.toFinset.max' h + 2 else 2
  have hM₀_ge : 2 ≤ M₀ := by
    dsimp only [M₀]
    split_ifs <;> omega
  obtain ⟨j₀, ⟨_, hj₀_0, hj₀_1⟩, hj₀_gt⟩ := (Set.infinite_iff_exists_gt.mp hinf) M₀
  have hj₀_ge : 2 ≤ j₀ := by omega
  have hstep_bound : ∀ j, j₀ ≤ j → ¬ IsCandidateAt k (j + 2) := by
    intro j hj hcand
    have hmem : j + 2 ∈ hcand_fin'.toFinset := hcand_fin'.mem_toFinset.mpr hcand
    dsimp only [M₀] at hj₀_gt
    split_ifs at hj₀_gt with hne
    · exact absurd (Finset.le_max' _ _ hmem) (by omega)
    · exact False.elim (hne ⟨j + 2, hmem⟩)
  have hstep := fun j hj hj0 hj1 ↦
    subset_of_finite_candidates_zero_one hk_pos hk_pop (by omega) hstep_bound (j := j) hj hj0 hj1
  have hk_card : 2 ≤ (Finset.equivBitIndices k).card := by rwa [← Nat.popcount_def]
  obtain ⟨p, hpk, q, hqk, hpq⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.equivBitIndices k).card)
  let S : Set ℕ := {j | 1 ≤ j ∧ charFun k j = 0 ∧ charFun k (j + 1) = 1}
  have hS_ge_inf : (S ∩ Set.Ici j₀).Infinite := by
    refine (hinf.sdiff (Set.finite_lt_nat j₀)).mono ?_
    rintro j ⟨hjS, hjnot⟩
    exact ⟨hjS, Nat.not_lt.mp fun hlt ↦ hjnot hlt⟩
  obtain ⟨F₀, hF₀_sub, hF₀_card⟩ := hS_ge_inf.exists_subset_card_eq (j₀ + 1)
  have hF₀_ne : F₀.Nonempty := Finset.card_pos.mp (by omega)
  let i : ℕ := F₀.max' hF₀_ne + 1
  let F : Finset ℕ := (Finset.Ico j₀ i).filter (fun j ↦ charFun k j = 0 ∧ charFun k (j + 1) = 1)
  have hF₀_le_F : F₀ ⊆ F := fun j hj ↦ by
    have hj' := hF₀_sub hj
    have hle : j ≤ F₀.max' hF₀_ne := Finset.le_max' F₀ j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj'.2, by omega⟩, hj'.1.2.1, hj'.1.2.2⟩
  have hF_card : j₀ + 1 ≤ F.card := hF₀_card ▸ Finset.card_le_card hF₀_le_F
  have hF_prop : ∀ j ∈ F, j₀ ≤ j ∧ j < i ∧ charFun k j = 0 ∧ charFun k (j + 1) = 1 := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    exact ⟨hj.1.1, hj.1.2, hj.2.1, hj.2.2⟩
  let hits : Finset ℕ := (Finset.Icc 1 i).filter (fun t ↦ IsPartialHit k t)
  let vals : Finset ℕ := hits.image binaryEnotsWolley
  have himg_branch : ∀ b c, b ∈ Finset.equivBitIndices k → c ∈ Finset.equivBitIndices k →
      b ≠ c → F.image (partialBranch k b) ⊆ vals := by
    intro b c hbk hck hbc y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hjF, rfl⟩ := hy
    have hFp := hF_prop j hjF
    have hsub := (hstep j hFp.1 hFp.2.2.1 hFp.2.2.2).1
    obtain ⟨t, ht1, htj, hteq, hhit⟩ :=
      partialBranch_appears (by omega) hbk hck hbc hFp.2.2.1 hsub
    exact Finset.mem_image.mpr
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htj.trans hFp.2.1.le⟩, hhit⟩, hteq⟩
  have hinj_branch :
      ∀ b, b ∈ Finset.equivBitIndices k → Set.InjOn (partialBranch k b) (F : Set ℕ) :=
    fun b hbk j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := hF_prop j₁ hj₁
      have h2 := hF_prop j₂ hj₂
      have ha1 := partialBranch_add_sdiff hbk (hstep j₁ h1.1 h1.2.2.1 h1.2.2.2).1
      have ha2 := partialBranch_add_sdiff hbk (hstep j₂ h2.1 h2.2.2.1 h2.2.2.2).1
      have ha_eq : binaryEnotsWolley (j₁ + 1) = binaryEnotsWolley (j₂ + 1) := by
        rw [← ha1, ← ha2, heq]
      have hj_eq := binaryEnotsWolley_injective_of_pos (by omega) (by omega) ha_eq
      omega
  have hdisj_pq : Disjoint (F.image (partialBranch k p)) (F.image (partialBranch k q)) := by
    rw [Finset.disjoint_left]
    intro y hyp hyq
    rw [Finset.mem_image] at hyp hyq
    obtain ⟨j₁, _, rfl⟩ := hyp
    obtain ⟨j₂, _, heq⟩ := hyq
    have hp_mem : p ∈ Finset.equivBitIndices (partialBranch k p j₁) := by
      rw [equivBitIndices_partialBranch]
      exact Finset.mem_insert_self p _
    rw [← heq, equivBitIndices_partialBranch, Finset.mem_insert, Finset.mem_sdiff] at hp_mem
    rcases hp_mem with hpq_eq | ⟨_, hpk_not⟩
    · exact hpq hpq_eq
    · exact hpk_not hpk
  have hlower : 2 * F.card ≤ hits.card := by
    have hunion_sub : F.image (partialBranch k p) ∪ F.image (partialBranch k q) ⊆ vals :=
      Finset.union_subset (himg_branch p q hpk hqk hpq) (himg_branch q p hqk hpk hpq.symm)
    have hcard_union : (F.image (partialBranch k p) ∪ F.image (partialBranch k q)).card =
        (F.image (partialBranch k p)).card + (F.image (partialBranch k q)).card :=
      Finset.card_union_of_disjoint hdisj_pq
    have hcp := Finset.card_image_of_injOn (hinj_branch p hpk)
    have hcq := Finset.card_image_of_injOn (hinj_branch q hqk)
    have hvals_le : vals.card ≤ hits.card := Finset.card_image_le
    have := Finset.card_le_card hunion_sub
    omega
  have hhits_split : hits ⊆ Finset.Icc 1 j₀ ∪ F.image (· + 2) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    rcases le_or_gt t j₀ with hle | hgt
    · left; exact ⟨ht.1.1, hle⟩
    · right
      have hph := partialHit_eq_add_two hj₀_ge hj₀_0 hstep hgt ht.2
      refine ⟨t - 2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hph.2.1, by omega⟩,
        hph.2.2.1, hph.2.2.2⟩, by omega⟩
  have hupper : hits.card ≤ j₀ + F.card := by
    have h1 := Finset.card_le_card hhits_split
    have h2 : (Finset.Icc 1 j₀ ∪ F.image (· + 2)).card ≤
        (Finset.Icc 1 j₀).card + (F.image (· + 2)).card := Finset.card_union_le _ _
    have h3 : (Finset.Icc 1 j₀).card = j₀ := Nat.card_Icc 1 j₀
    have h4 : (F.image (· + 2)).card ≤ F.card := Finset.card_image_le
    omega
  omega

/-- Specialization of the `01`-transition criterion to `k = 2 ^ p + 2 ^ q` with `s₂(k) = 2`
(`p ≠ q`). -/
theorem mem_range_of_popcount_two_zero_one_infinite {p q : ℕ} (hpq : p ≠ q)
    (hinf : Set.Infinite {j | 1 ≤ j ∧ charFun (2 ^ p + 2 ^ q) j = 0 ∧
      charFun (2 ^ p + 2 ^ q) (j + 1) = 1}) :
    ∃ n, 1 ≤ n ∧ binaryEnotsWolley n = 2 ^ p + 2 ^ q := by
  have hk_pop : (2 ^ p + 2 ^ q).popcount = 2 := by
    rw [Nat.popcount_def, equivBitIndices_two_pow_add_two_pow hpq, Finset.card_pair hpq]
  exact mem_range_of_zero_one_infinite (by positivity) (by omega) hinf

/-! ### Lemma 3 (`lemma2`, lines 241–269) and Theorem 5 (`theorem6`, lines 271–278) -/

/-- For `k = 2 ^ p + 2 ^ q` with `p ≠ q`, there is no `i'` such that `charFun k i = 1` for all
`i > i'`. -/
theorem not_eventually_charFun_eq_one {p q : ℕ} (hpq : p ≠ q) :
    ¬ ∃ i', 1 ≤ i' ∧ ∀ i, i' < i → charFun (2 ^ p + 2 ^ q) i = 1 := by
  rintro ⟨i', hi', hall⟩
  let S_used : Finset ℕ :=
    (Finset.Icc 1 i').biUnion (fun t ↦ Finset.equivBitIndices (binaryEnotsWolley t))
  let R : ℕ := max (max p q + 1) (S_used.sup id + 1)
  have hp_lt_R : p < R := by omega
  have hq_lt_R : q < R := by omega
  have hlt_R : ∀ t, 1 ≤ t → t ≤ i' →
      ∀ x ∈ Finset.equivBitIndices (binaryEnotsWolley t), x < R := by
    intro t ht1 hti x hx
    have hx_mem : x ∈ S_used := Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, hti⟩, hx⟩
    have hle : x ≤ S_used.sup id := Finset.le_sup (f := id) hx_mem
    have hR : S_used.sup id + 1 ≤ R := le_max_right _ _
    omega
  let m : ℕ := 2 ^ R + 2 ^ (R + 1)
  have hm_supp : Finset.equivBitIndices m = {R, R + 1} :=
    equivBitIndices_two_pow_add_two_pow (by omega)
  have hk_supp : Finset.equivBitIndices (2 ^ p + 2 ^ q) = {p, q} :=
    equivBitIndices_two_pow_add_two_pow hpq
  have hm_disj_k :
      Disjoint (Finset.equivBitIndices m) (Finset.equivBitIndices (2 ^ p + 2 ^ q)) := by
    rw [hm_supp, hk_supp, Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> omega
  have hzero_inf : Set.Infinite {i | 1 ≤ i ∧ charFun m i = 0} := by
    let firstIdx : ℕ → ℕ := fun B ↦ Classical.choose (exists_isFirstBitAt B)
    have hfirst_spec : ∀ B, IsFirstBitAt B (firstIdx B) :=
      fun B ↦ Classical.choose_spec (exists_isFirstBitAt B)
    have hB_gt : ∀ B, R + 1 < B → i' < firstIdx B := by
      intro B hB
      by_contra hle
      have hlt := hlt_R (firstIdx B) (hfirst_spec B).1 (by omega) B (hfirst_spec B).2.1
      omega
    have hB_form : ∀ B, R + 1 < B → ∃ w, w ∈ ({p, q} : Finset ℕ) ∧ B ≠ w ∧
        binaryEnotsWolley (firstIdx B) = 2 ^ B + 2 ^ w := by
      intro B hB
      have hn_gt : 2 < firstIdx B := by
        have h1 := hfirst_spec B
        have hv2 : 2 ≤ B := by omega
        exact (two_lt_iff_two_le_of_isFirstBitAt h1).mpr hv2
      obtain ⟨w, _, _, hBw, heq⟩ := eq_two_pow_add_two_pow_of_isFirstBitAt hn_gt (hfirst_spec B)
      have hchar1 : charFun (2 ^ p + 2 ^ q) (firstIdx B) = 1 := hall (firstIdx B) (hB_gt B hB)
      rw [charFun_eq_one_iff, Finset.not_disjoint_iff] at hchar1
      obtain ⟨z, hzk, hza⟩ := hchar1
      rw [hk_supp] at hzk
      rw [heq, equivBitIndices_two_pow_add_two_pow hBw] at hza
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzk hza
      rcases hza with hzB | hzw
      · subst hzB
        rcases hzk with rfl | rfl <;> omega
      · subst hzw
        exact ⟨z, by simpa using hzk, hBw, heq⟩
    have hB_zero : ∀ B, R + 1 < B → charFun m (firstIdx B) = 0 := by
      intro B hB
      obtain ⟨w, hw_pq, hBw, heq⟩ := hB_form B hB
      rw [charFun_eq_zero_iff, hm_supp, heq, equivBitIndices_two_pow_add_two_pow hBw,
        Finset.disjoint_left]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hw_pq ⊢
      rcases hx with rfl | rfl <;> rcases hw_pq with rfl | rfl <;> omega
    have hB_inj : Set.InjOn firstIdx {B | R + 1 < B} := by
      intro B₁ hB₁ B₂ hB₂ heq
      rw [Set.mem_ofPred_eq] at hB₁ hB₂
      obtain ⟨w₁, hw₁, hBw₁, heq₁⟩ := hB_form B₁ hB₁
      obtain ⟨w₂, hw₂, hBw₂, heq₂⟩ := hB_form B₂ hB₂
      have hsupp_eq : Finset.equivBitIndices (binaryEnotsWolley (firstIdx B₁)) =
          Finset.equivBitIndices (binaryEnotsWolley (firstIdx B₂)) := by
        rw [heq]
      rw [heq₁, heq₂, equivBitIndices_two_pow_add_two_pow hBw₁,
        equivBitIndices_two_pow_add_two_pow hBw₂] at hsupp_eq
      have hmem : B₁ ∈ ({B₂, w₂} : Finset ℕ) := by
        rw [← hsupp_eq]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hw₂
      rcases hmem with rfl | rfl
      · rfl
      · rcases hw₂ with rfl | rfl <;> omega
    have himg_inf : (firstIdx '' {B | R + 1 < B}).Infinite := by
      have hIoi : (Set.Ioi (R + 1)).Infinite := by
        rw [Set.infinite_iff_exists_gt]
        intro N
        exact ⟨max (R + 2) (N + 1), by simp only [Set.mem_Ioi]; omega, by omega⟩
      exact hIoi.image hB_inj
    refine himg_inf.mono ?_
    rintro i ⟨B, hB, rfl⟩
    rw [Set.mem_ofPred_eq] at hB
    exact ⟨(hfirst_spec B).1, hB_zero B hB⟩
  have hone_inf : Set.Infinite {i | 1 ≤ i ∧ charFun m i = 1} := by
    have h01 := charFun_two_pow_zero_one_infinite R
    have himg : (fun j ↦ j + 1) '' {j | 1 ≤ j ∧ charFun (2 ^ R) j = 0 ∧
        charFun (2 ^ R) (j + 1) = 1} ⊆ {i | 1 ≤ i ∧ charFun m i = 1} := by
      rintro i ⟨j, hj, rfl⟩
      have hj1_val := hj.2.2
      rw [charFun_two_pow_eq_one_iff] at hj1_val
      refine ⟨Nat.le_add_left 1 j, ?_⟩
      rw [charFun_eq_one_iff, Finset.not_disjoint_iff]
      exact ⟨R, by rw [hm_supp]; simp, hj1_val⟩
    exact (h01.image (fun a _ b _ h ↦ by omega)).mono himg
  have hm_01 : Set.Infinite {j | 1 ≤ j ∧ charFun m j = 0 ∧ charFun m (j + 1) = 1} :=
    exists_zero_one_of_infinite_zero_and_one (charFun_eq_zero_or_one m) hzero_inf hone_inf
  obtain ⟨t, ht1, ht_eq⟩ := mem_range_of_popcount_two_zero_one_infinite (by omega : R ≠ R + 1) hm_01
  have ht_gt : i' < t := by
    by_contra hle
    have hR_mem : R ∈ Finset.equivBitIndices (binaryEnotsWolley t) := by
      rw [ht_eq, hm_supp]
      simp
    exact absurd (hlt_R t ht1 (by omega) R hR_mem) (lt_irrefl R)
  have hchar_t1 : charFun (2 ^ p + 2 ^ q) t = 1 := hall t ht_gt
  rw [charFun_eq_one_iff] at hchar_t1
  apply hchar_t1
  rw [ht_eq]
  exact hm_disj_k.symm

private theorem mem_range_two_pow_add_two_pow {p q : ℕ} (hpq : p ≠ q) :
    ∃ n, 1 ≤ n ∧ binaryEnotsWolley n = 2 ^ p + 2 ^ q := by
  let k := 2 ^ p + 2 ^ q
  have hk_supp : Finset.equivBitIndices k = {p, q} := equivBitIndices_two_pow_add_two_pow hpq
  have hone_inf : Set.Infinite {i | 1 ≤ i ∧ charFun k i = 1} := by
    have h01 := charFun_two_pow_zero_one_infinite p
    have himg : (fun j ↦ j + 1) '' {j | 1 ≤ j ∧ charFun (2 ^ p) j = 0 ∧
        charFun (2 ^ p) (j + 1) = 1} ⊆ {i | 1 ≤ i ∧ charFun k i = 1} := by
      rintro i ⟨j, hj, rfl⟩
      have hj1_val := hj.2.2
      rw [charFun_two_pow_eq_one_iff] at hj1_val
      refine ⟨Nat.le_add_left 1 j, ?_⟩
      rw [charFun_eq_one_iff, Finset.not_disjoint_iff]
      exact ⟨p, by rw [hk_supp]; simp, hj1_val⟩
    exact (h01.image (fun a _ b _ h ↦ by omega)).mono himg
  have hzero_inf : Set.Infinite {i | 1 ≤ i ∧ charFun k i = 0} := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    have hnot := not_eventually_charFun_eq_one hpq
    push Not at hnot
    obtain ⟨i, hi_gt, hi_ne⟩ := hnot (max N 1) (le_max_right N 1)
    rcases charFun_eq_zero_or_one k i with h0 | h1
    · exact ⟨i, ⟨by omega, h0⟩, by omega⟩
    · exact absurd h1 hi_ne
  have hk_01 : Set.Infinite {j | 1 ≤ j ∧ charFun k j = 0 ∧ charFun k (j + 1) = 1} :=
    exists_zero_one_of_infinite_zero_and_one (charFun_eq_zero_or_one k) hzero_inf hone_inf
  exact mem_range_of_popcount_two_zero_one_infinite hpq hk_01

/-- Every positive integer `n` with binary weight `s₂(n) ≥ 2` appears in `binaryEnotsWolley`. -/
theorem mem_range_of_two_le_popcount {n : ℕ} (hn_pos : 0 < n) (hn_pop : 2 ≤ n.popcount) :
    ∃ i, 1 ≤ i ∧ binaryEnotsWolley i = n := by
  have hn_nonempty : (Finset.equivBitIndices n).Nonempty :=
    pos_iff_equivBitIndices_nonempty.mp hn_pos
  obtain ⟨p, hp_mem⟩ := hn_nonempty
  have hone_inf : Set.Infinite {i | 1 ≤ i ∧ charFun n i = 1} := by
    let idx : ℕ → ℕ := fun q ↦
      if h : p ≠ q then Classical.choose (mem_range_two_pow_add_two_pow h) else 0
    have hidx_spec : ∀ q, p ≠ q →
        1 ≤ idx q ∧ binaryEnotsWolley (idx q) = 2 ^ p + 2 ^ q := by
      intro q hq
      dsimp only [idx]
      rw [dite_eq_left_of_eq_true (eq_true hq)]
      exact Classical.choose_spec (mem_range_two_pow_add_two_pow hq)
    have hidx_inj : Set.InjOn idx {q | p < q} := by
      intro q₁ hq₁ q₂ hq₂ heq
      rw [Set.mem_ofPred_eq] at hq₁ hq₂
      have h1 := (hidx_spec q₁ (by omega)).2
      have h2 := (hidx_spec q₂ (by omega)).2
      have hpow : 2 ^ q₁ = 2 ^ q₂ := by
        have := h1.symm.trans ((congrArg binaryEnotsWolley heq).trans h2)
        omega
      exact Nat.pow_right_injective (by omega : 1 < 2) hpow
    have himg_inf : (idx '' {q | p < q}).Infinite := by
      have hIoi : {q | p < q}.Infinite := by
        rw [Set.infinite_iff_exists_gt]
        intro N
        exact ⟨max (p + 1) (N + 1), by rw [Set.mem_ofPred_eq]; omega, by omega⟩
      exact hIoi.image hidx_inj
    refine himg_inf.mono ?_
    rintro i ⟨q, hq, rfl⟩
    rw [Set.mem_ofPred_eq] at hq
    have hsp := hidx_spec q (by omega)
    refine ⟨hsp.1, ?_⟩
    rw [charFun_eq_one_iff, Finset.not_disjoint_iff]
    refine ⟨p, hp_mem, ?_⟩
    rw [hsp.2, equivBitIndices_two_pow_add_two_pow (by omega)]
    simp
  have hzero_inf : Set.Infinite {i | 1 ≤ i ∧ charFun n i = 0} := by
    let R : ℕ := (Finset.equivBitIndices n).sup id + 1
    have hlt_R : ∀ x ∈ Finset.equivBitIndices n, x < R := fun x hx ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
    let idx : ℕ → ℕ := fun q ↦
      if h : R ≠ q then Classical.choose (mem_range_two_pow_add_two_pow h) else 0
    have hidx_spec : ∀ q, R ≠ q →
        1 ≤ idx q ∧ binaryEnotsWolley (idx q) = 2 ^ R + 2 ^ q := by
      intro q hq
      dsimp only [idx]
      rw [dite_eq_left_of_eq_true (eq_true hq)]
      exact Classical.choose_spec (mem_range_two_pow_add_two_pow hq)
    have hidx_inj : Set.InjOn idx {q | R < q} := by
      intro q₁ hq₁ q₂ hq₂ heq
      rw [Set.mem_ofPred_eq] at hq₁ hq₂
      have h1 := (hidx_spec q₁ (by omega)).2
      have h2 := (hidx_spec q₂ (by omega)).2
      have hpow : 2 ^ q₁ = 2 ^ q₂ := by
        have := h1.symm.trans ((congrArg binaryEnotsWolley heq).trans h2)
        omega
      exact Nat.pow_right_injective (by omega : 1 < 2) hpow
    have himg_inf : (idx '' {q | R < q}).Infinite := by
      have hIoi : {q | R < q}.Infinite := by
        rw [Set.infinite_iff_exists_gt]
        intro N
        exact ⟨max (R + 1) (N + 1), by rw [Set.mem_ofPred_eq]; omega, by omega⟩
      exact hIoi.image hidx_inj
    refine himg_inf.mono ?_
    rintro i ⟨q, hq, rfl⟩
    rw [Set.mem_ofPred_eq] at hq
    have hsp := hidx_spec q (by omega)
    refine ⟨hsp.1, ?_⟩
    rw [charFun_eq_zero_iff, hsp.2, equivBitIndices_two_pow_add_two_pow (by omega),
      Finset.disjoint_right]
    intro x hx hx_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hlt := hlt_R x hx_mem
    rcases hx with rfl | rfl <;> omega
  have hn_01 : Set.Infinite {j | 1 ≤ j ∧ charFun n j = 0 ∧ charFun n (j + 1) = 1} :=
    exists_zero_one_of_infinite_zero_and_one (charFun_eq_zero_or_one n) hzero_inf hone_inf
  exact mem_range_of_zero_one_infinite hn_pos hn_pop hn_01

/-- Complete characterization of the image of `binaryEnotsWolley` on positive indices:
`n` appears iff `n = 1`, `n = 2`, or `s₂(n) ≥ 2`. -/
theorem mem_range_binaryEnotsWolley_iff {n : ℕ} :
    (∃ i, 1 ≤ i ∧ binaryEnotsWolley i = n) ↔ n = 1 ∨ n = 2 ∨ 2 ≤ n.popcount := by
  constructor
  · rintro ⟨i, hi1, rfl⟩
    rcases eq_or_lt_of_le hi1 with rfl | h1lt
    · left; exact binaryEnotsWolley_one
    · rcases eq_or_lt_of_le (show 2 ≤ i by omega) with rfl | h2lt
      · right; left; exact binaryEnotsWolley_two
      · right; right; exact two_le_popcount_binaryEnotsWolley_of_two_lt h2lt
  · rintro (rfl | rfl | hpop)
    · exact ⟨1, le_rfl, binaryEnotsWolley_one⟩
    · exact ⟨2, by omega, binaryEnotsWolley_two⟩
    · have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        simp at hpop
      exact mem_range_of_two_le_popcount hn_pos hpop

end Papers.arxiv_2207_01448

