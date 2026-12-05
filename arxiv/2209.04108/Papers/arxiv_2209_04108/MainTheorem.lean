module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, and Walter Trump,
"The Binary Two-Up Sequence", arXiv:2209.04108 (v1), https://arxiv.org/abs/2209.04108.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04108.LocalRules

/-!
# Main Structure Theorem, Atom Stream, and Hamming-Weight Corollaries

This module formalizes Section 4 (`\label{SecMainTh}`, Theorem 4.1 `\label{MainTh}`, Table 14
`\label{Table18}`, and Corollary 4.2 `\label{Cor1}`) and Section 5 (`\label{Sec5}`) of
De Vlieger, Scheuerle, Sigrist, Sloane, and Trump, *The Binary Two-Up Sequence*
(`arXiv:2209.04108v1`).

## Main declarations

* `Papers.«arxiv-2209.04108».BinaryTwoUp.IsValidRBlock`: inductive block invariant capturing the
  atom decomposition, boundary state, input blocks, and ancestor property across `R(k)`.
* `Papers.«arxiv-2209.04108».BinaryTwoUp.isValidRBlock`: proof that `IsValidRBlock k` holds for all
  `k ≥ 2` by induction using `local_six_to_VW` and `local_XU_to_VWXU`.
* `Papers.«arxiv-2209.04108».BinaryTwoUp.matchesAtomWord_wordPrefix`: every prefix
  `S R(1) ... R(k)` (`k ≥ 1`) decomposes into the exact atom word `wordPrefix k` starting at `1`.
* `Papers.«arxiv-2209.04108».BinaryTwoUp.atomType`,
  `Papers.«arxiv-2209.04108».BinaryTwoUp.atomStart`: the infinite limiting atom decomposition of
  `binaryTwoUp` (`A = lim_{k → ∞} S R(1) ... R(k)`).
* `Papers.«arxiv-2209.04108».BinaryTwoUp.ancestorProperty_in_R`: **Theorem 4.1 (`\label{MainTh}`)**
  ancestor property at both `X U` pairs in every block `R(k)` (`k ≥ 2`).
* `Papers.«arxiv-2209.04108».BinaryTwoUp.cor1_weight_one_or_two`,
  `Papers.«arxiv-2209.04108».BinaryTwoUp.cor1_no_consecutive_weight_two`,
  `Papers.«arxiv-2209.04108».BinaryTwoUp.cor1_weight_two_odd`,
  `Papers.«arxiv-2209.04108».BinaryTwoUp.cor1_at_most_three_consecutive_weight_one`:
  **Corollary 4.2 (`\label{Cor1}`)** on the Hamming weights of `binaryTwoUp`.
* `Papers.«arxiv-2209.04108».BinaryTwoUp.blockR_bounds`: Section 5 (`\label{Sec5}`) index bounds
  `12 * muSeq (2 * k) + 1 .. 12 * muSeq (2 * k + 2)` for `R(k)`.

## Source correspondence

* Section 4 (`\label{SecMainTh}`, `\label{MainTh}`, `\label{Table18}`) — `IsValidRBlock`,
  `isValidRBlock`, `matchesAtomWord_wordPrefix`, `atomType`, `atomStart`, `ancestorProperty_in_R`
* Section 4 (`\label{Cor1}`) — `cor1_weight_one_or_two`, `cor1_no_consecutive_weight_two`,
  `cor1_weight_two_odd`, `cor1_at_most_three_consecutive_weight_one`
* Section 5 (`\label{Sec5}`) — `blockR_bounds`
-/

public section

namespace Papers.arxiv_2209_04108.BinaryTwoUp

/-! ### Block start and end index formulas (`Section 5`) -/

/-- Starting index `12 * muSeq (2 * k) + 1` of block `R(k)` (`k ≥ 1`) in `binaryTwoUp`. -/
noncomputable def blockRStart (k : ℕ) : ℕ := 12 * muSeq (2 * k) + 1

/-- Definitional expansion of `blockRStart`. -/
theorem blockRStart_def (k : ℕ) : blockRStart k = 12 * muSeq (2 * k) + 1 := by rfl

/-- Ending index `12 * muSeq (2 * k + 2)` of block `R(k)` (`k ≥ 1`) in `binaryTwoUp`. -/
noncomputable def blockREnd (k : ℕ) : ℕ := 12 * muSeq (2 * k + 2)

/-- Definitional expansion of `blockREnd`. -/
theorem blockREnd_def (k : ℕ) : blockREnd k = 12 * muSeq (2 * k + 2) := by rfl

@[simp]
theorem blockRStart_one : blockRStart 1 = 25 := by
  simp [blockRStart_def, muSeq_initial_values]

@[simp]
theorem blockREnd_one : blockREnd 1 = 48 := by
  simp [blockREnd_def, muSeq_initial_values]

@[simp]
theorem blockRStart_two : blockRStart 2 = 49 := by
  simp [blockRStart_def, muSeq_initial_values]

@[simp]
theorem blockREnd_two : blockREnd 2 = 96 := by
  simp [blockREnd_def, muSeq_initial_values]

/-- **Section 5 (`\label{Sec5}`) Block Boundaries**: for `k ≥ 1`, `R(k)` begins at
`12 * muSeq (2 * k) + 1`, ends at `12 * muSeq (2 * k + 2)`, has length `12 * muSeq (2 * k)`, and
immediately precedes `R(k + 1)`. -/
theorem blockR_bounds {k : ℕ} (hk : 1 ≤ k) :
    blockRStart k + wordTermLength (wordR k) - 1 = blockREnd k ∧
      blockREnd k + 1 = blockRStart (k + 1) ∧
      2 * blockRStart k - 2 = blockREnd k := by
  have h1 : muSeq (2 * k + 2) = 2 * muSeq (2 * k) := by
    have h := muSeq_add_two (m := 2 * k) (by omega)
    simpa [show 2 * k + 2 = (2 * k) + 2 by omega] using h
  have hpos : 1 ≤ muSeq (2 * k) := by
    rw [muSeq_two_mul hk]
    exact Nat.one_le_two_pow
  have hlen := wordTermLength_wordR_eq_muSeq hk
  simp only [blockRStart_def, blockREnd_def]
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, h1, hlen,
    show 12 * (2 * muSeq (2 * k)) = 24 * muSeq (2 * k) by ring]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ### Inductive half-block and full-block inflation invariants -/

/-- A `12`-term `V W` pair at index `p` consists of two valid `6`-term `V`/`W` input blocks at
`p` and `p + 6`, each satisfying the `d ≤ z` gap invariant relative to the preceding local
boundary. -/
def IsVWPairBlockAt (p : ℕ) : Prop :=
  ∃ b₁ c₁ d₁ e₁ f₁ b₂ c₂ d₂ e₂ f₂ : ℕ,
    IsVWInputBlockAt p b₁ c₁ d₁ e₁ f₁ ∧
    IsVWInputBlockAt (p + 6) b₂ c₂ d₂ e₂ f₂ ∧
    ∀ t u z, LocalBoundaryAt (2 * p - 2) t u z → d₁ ≤ z ∧ d₂ ≤ z + 4

/-- A `12`-term `X U` pair at index `p` satisfies `IsXUInputBlockAt p` together with the gap,
unused-sum, and non-coincidence conditions required by `local_XU_to_VWXU`. -/
def IsReadyXUBlockAt (p : ℕ) : Prop :=
  ∃ b c d e f t' u' v' w' : ℕ,
    IsXUInputBlockAt p b c d e f t' u' v' w' ∧
    2 ^ u' + 2 ^ w' ∉ (Finset.Iic (2 * p - 2)).image binaryTwoUp ∧
    ∀ t u z, LocalBoundaryAt (2 * p - 2) t u z →
      d ≤ z ∧ twoPowPair t u ≠ twoPowPair u' w'

/-- Definitional expansion of `BinaryTwoUp.IsReadyXUBlockAt`. -/
theorem isReadyXUBlockAt_def (p : ℕ) :
    IsReadyXUBlockAt p =
      (∃ b c d e f t' u' v' w' : ℕ,
        IsXUInputBlockAt p b c d e f t' u' v' w' ∧
        2 ^ u' + 2 ^ w' ∉ (Finset.Iic (2 * p - 2)).image binaryTwoUp ∧
        ∀ t u z, LocalBoundaryAt (2 * p - 2) t u z →
          d ≤ z ∧ twoPowPair t u ≠ twoPowPair u' w') := by rfl

/-- Inductive state of a half-block `(V W)^m X U` (`m = 2^(k - 1) - 1`) starting at `s` (`7 ≤ s`),
preceded by a local boundary at `2 * s - 2`. -/
def IsValidHalfBlock (m s : ℕ) : Prop :=
  7 ≤ s ∧
    (∃ t₀ u₀ z₀, LocalBoundaryAt (2 * s - 2) t₀ u₀ z₀) ∧
    MatchesAtomWordAt s ((List.replicate m [.V, .W]).flatten ++ [.X, .U]) ∧
    (∀ j < m, IsVWPairBlockAt (s + 12 * j)) ∧
    IsReadyXUBlockAt (s + 12 * m)

/-- Definitional expansion of `BinaryTwoUp.IsValidHalfBlock`. -/
theorem isValidHalfBlock_def (m s : ℕ) :
    IsValidHalfBlock m s =
      (7 ≤ s ∧
        (∃ t₀ u₀ z₀, LocalBoundaryAt (2 * s - 2) t₀ u₀ z₀) ∧
        MatchesAtomWordAt s ((List.replicate m [.V, .W]).flatten ++ [.X, .U]) ∧
        (∀ j < m, IsVWPairBlockAt (s + 12 * j)) ∧
        IsReadyXUBlockAt (s + 12 * m)) := by rfl

/-- Inductive state of the full block `R(k)` (`k ≥ 2`) starting at `blockRStart k`. -/
def IsValidRBlock (k : ℕ) : Prop :=
  IsValidHalfBlock (2 ^ (k - 1) - 1) (blockRStart k) ∧
    IsValidHalfBlock (2 ^ (k - 1) - 1) (blockRStart k + 12 * 2 ^ (k - 1))

/-- Definitional expansion of `BinaryTwoUp.IsValidRBlock`. -/
theorem isValidRBlock_def (k : ℕ) :
    IsValidRBlock k =
      (IsValidHalfBlock (2 ^ (k - 1) - 1) (blockRStart k) ∧
        IsValidHalfBlock (2 ^ (k - 1) - 1) (blockRStart k + 12 * 2 ^ (k - 1))) := by rfl

private theorem wordTermLength_rep_vw :
    ∀ m : ℕ, wordTermLength (List.replicate m [.V, .W]).flatten = 12 * m
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, wordTermLength_append,
      wordTermLength_rep_vw m]
    simp; omega

private theorem monotone_nextExp : Monotone nextExp := by
  intro m₁ m₂ hm
  rw [nextExp_eq_card_filter_popcount_one, nextExp_eq_card_filter_popcount_one]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hm))

private theorem not_mem_freeBitsAfter_of_testBit {n k b : ℕ}
    (hlo : (n + 2) / 2 ≤ k) (hhi : k ≤ n) (hb : (binaryTwoUp k).testBit b = true) :
    b ∉ freeBitsAfter n := by
  rw [freeBitsAfter_def, Finset.mem_sdiff, not_and]
  intro _ hnot
  exact hnot (mem_blockedBitsBefore.mpr ⟨k, hlo, by omega, hb⟩)

private theorem localBoundaryAt_unique {m t₁ u₁ z₁ t₂ u₂ z₂ : ℕ}
    (h₁ : LocalBoundaryAt m t₁ u₁ z₁) (h₂ : LocalBoundaryAt m t₂ u₂ z₂) :
    t₁ = t₂ ∧ u₁ = u₂ ∧ z₁ = z₂ := by
  obtain ⟨_, _, ht₁u₁, _, hf₁, _, hn₁⟩ := localBoundaryAt_iff.mp h₁
  obtain ⟨_, _, ht₂u₂, _, hf₂, _, hn₂⟩ := localBoundaryAt_iff.mp h₂
  have hset : ({t₁, u₁} : Finset ℕ) = {t₂, u₂} := hf₁.symm.trans hf₂
  have ht₁_mem : t₁ ∈ ({t₂, u₂} : Finset ℕ) := hset ▸ Finset.mem_insert_self t₁ {u₁}
  have hu₁_mem : u₁ ∈ ({t₂, u₂} : Finset ℕ) :=
    hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁_mem hu₁_mem
  refine ⟨?_, ?_, hn₁.symm.trans hn₂⟩ <;> omega

private theorem hasAncestorPropertyAt_not_mem {p u₀ w₀ v₀ w₁ : ℕ}
    (huw₀ : u₀ < w₀) (hvw₁ : v₀ < w₁)
    (hp0 : binaryTwoUp p = twoPowPair u₀ w₀)
    (hp2 : binaryTwoUp (p + 2) = twoPowPair v₀ w₁)
    (hanc : HasAncestorPropertyAt p) :
    2 ^ w₀ + 2 ^ w₁ ∉ (Finset.Iic (p + 5)).image binaryTwoUp := by
  obtain ⟨_, _, _, t, u, v, w, _, _, htu, hvw, _, _, h0, _, h2, _, _, _, _, hnot⟩ :=
    hasAncestorPropertyAt_iff.mp hanc
  rw [hp0, ← twoPowPair_def, twoPowPair_eq_twoPowPair_iff huw₀ htu] at h0
  rw [hp2, ← twoPowPair_def, twoPowPair_eq_twoPowPair_iff hvw₁ hvw] at h2
  obtain ⟨_, rfl⟩ := h0
  obtain ⟨_, rfl⟩ := h2
  exact hnot

private theorem inflate_vw_pair {p : ℕ} (hp : 2 ≤ p) (hvw : IsVWPairBlockAt p)
    {t u z : ℕ} (hbnd : LocalBoundaryAt (2 * p - 2) t u z) :
    MatchesAtomWordAt (2 * p - 1) [.V, .W, .V, .W] ∧
      IsVWPairBlockAt (2 * p - 1) ∧
      IsVWPairBlockAt (2 * p + 11) ∧
      ∃ t' u' z', LocalBoundaryAt (2 * (p + 12) - 2) t' u' z' := by
  obtain ⟨b₁, c₁, d₁, e₁, f₁, b₂, c₂, d₂, e₂, f₂, hblk₁, hblk₂, hgap⟩ := hvw
  obtain ⟨hd₁, hd₂⟩ := hgap t u z hbnd
  have hz_eq : nextExp (2 * p - 2) = z := (localBoundaryAt_iff.mp hbnd).2.2.2.2.2.2
  obtain ⟨hm₁, hbnd₁, hV₁, hW₁⟩ := local_six_to_VW hp hbnd hblk₁ hd₁
  have hbnd₁' : LocalBoundaryAt (2 * (p + 6) - 2) f₁ (d₁ + 3) (z + 8) := by
    rw [show 2 * (p + 6) - 2 = 2 * p + 10 by omega]
    exact hbnd₁
  obtain ⟨hm₂, hbnd₂, hV₂, hW₂⟩ :=
    local_six_to_VW (by omega) hbnd₁' hblk₂ (by omega : d₂ ≤ z + 8)
  rw [show 2 * (p + 6) - 1 = 2 * p + 11 by omega] at hm₂ hV₂
  rw [show 2 * (p + 6) + 10 = 2 * (p + 12) - 2 by omega, show z + 8 + 8 = z + 16 by omega] at hbnd₂
  rw [show 2 * (p + 6) + 5 = 2 * p + 17 by omega, show z + 8 + 4 = z + 12 by omega] at hW₂
  have hmatch : MatchesAtomWordAt (2 * p - 1) [.V, .W, .V, .W] := by
    rw [show ([AtomType.V, .W, .V, .W] : List AtomType) = [.V, .W] ++ [.V, .W] from rfl,
      matchesAtomWordAt_append,
      show 2 * p - 1 + wordTermLength [.V, .W] = 2 * p + 11 by simp; omega]
    exact ⟨hm₁, hm₂⟩
  have hpair₁ : IsVWPairBlockAt (2 * p - 1) := by
    refine ⟨t, u, z, b₁, d₁, c₁, d₁ + 1, z + 4, e₁, d₁ + 2, hV₁, ?_, fun t₀ u₀ z₀ hb0 ↦ ?_⟩
    · simpa [show 2 * p - 1 + 6 = 2 * p + 5 by omega] using hW₁
    · have hz₀ : nextExp (2 * (2 * p - 1) - 2) = z₀ := (localBoundaryAt_iff.mp hb0).2.2.2.2.2.2
      have hzz₀ : z ≤ z₀ := hz_eq ▸ hz₀ ▸ monotone_nextExp (by omega)
      exact ⟨by omega, by omega⟩
  have hpair₂ : IsVWPairBlockAt (2 * p + 11) := by
    refine ⟨f₁, d₁ + 3, z + 8, b₂, d₂, c₂, d₂ + 1, z + 12, e₂, d₂ + 2, hV₂, ?_,
      fun t₀ u₀ z₀ hb0 ↦ ?_⟩
    · simpa [show 2 * p + 11 + 6 = 2 * p + 17 by omega] using hW₂
    · have hz1_eq : nextExp (2 * p + 10) = z + 8 := (localBoundaryAt_iff.mp hbnd₁).2.2.2.2.2.2
      have hz₀ : nextExp (2 * (2 * p + 11) - 2) = z₀ :=
        (localBoundaryAt_iff.mp hb0).2.2.2.2.2.2
      have hzz₀ : z + 8 ≤ z₀ := hz1_eq ▸ hz₀ ▸ monotone_nextExp (by omega)
      exact ⟨by omega, by omega⟩
  exact ⟨hmatch, hpair₁, hpair₂, f₂, d₂ + 3, z + 16, hbnd₂⟩

private theorem inflate_xu_pair {p : ℕ} (hp : 7 ≤ p) (hxu : IsReadyXUBlockAt p)
    {t u z : ℕ} (hbnd : LocalBoundaryAt (2 * p - 2) t u z) :
    MatchesAtomWordAt (2 * p - 1) [.V, .W, .X, .U] ∧
      IsVWPairBlockAt (2 * p - 1) ∧
      IsReadyXUBlockAt (2 * p + 11) ∧
      ∃ t' u' z', LocalBoundaryAt (2 * (p + 12) - 2) t' u' z' := by
  obtain ⟨b, c, d, e, f, t', u', v', w', hblk, hnot_uw, hgap⟩ := hxu
  obtain ⟨hdz, hnot_tu⟩ := hgap t u z hbnd
  have hz_eq : nextExp (2 * p - 2) = z := (localBoundaryAt_iff.mp hbnd).2.2.2.2.2.2
  obtain ⟨hm, hbnd22, hV, hW, hXU⟩ := local_XU_to_VWXU hp hbnd hblk hdz hnot_uw hnot_tu
  obtain ⟨hvw, _, _, _, _, hw'd, hv'w', _, hp6, hp9, _, _, hanc⟩ :=
    isXUInputBlockAt_iff.mp hblk
  have hfd : f ≤ d := (isVWInputBlockAt_iff.mp hvw).2.2.2.1
  have hpair : IsVWPairBlockAt (2 * p - 1) := by
    refine ⟨t, u, z, b, d, c, d + 1, z + 4, e, d + 2, hV, ?_, fun t₀ u₀ z₀ hb0 ↦ ?_⟩
    · simpa [show 2 * p - 1 + 6 = 2 * p + 5 by omega] using hW
    · have hz₀ : nextExp (2 * (2 * p - 1) - 2) = z₀ := (localBoundaryAt_iff.mp hb0).2.2.2.2.2.2
      have hzz₀ : z ≤ z₀ := hz_eq ▸ hz₀ ▸ monotone_nextExp (by omega)
      exact ⟨by omega, by omega⟩
  have hnot_wd5_4p20 :
      2 ^ w' + 2 ^ (d + 5) ∉ (Finset.Iic (2 * (2 * p + 11) - 2)).image binaryTwoUp := by
    have hv19 : binaryTwoUp (2 * p + 19) = twoPowPair v' (d + 5) :=
      (isXUInputBlockAt_iff.mp hXU).2.2.2.2.2.2.2.2.1
    rw [Finset.mem_image]
    rintro ⟨m, hm, hEq⟩
    have hm_le : m ≤ 2 * (2 * p + 11) - 2 := Finset.mem_Iic.mp hm
    by_cases hm18 : m < 2 * p + 18
    · by_cases hmp9 : m = p + 9
      · subst hmp9
        rw [hp9] at hEq
        have := Nat.two_pow_pos w'
        omega
      · exact ne_binaryTwoUp_of_two_pow_freed hp9 (by omega)
          (fun j hj1 hj2 ↦ by omega) (show m ≤ 2 * (p + 9) by omega) hEq.symm
    · by_cases hm18eq : m = 2 * p + 18
      · have h18 : binaryTwoUp (2 * p + 18) = 2 ^ (z + 12) :=
          (isXUInputBlockAt_iff.mp hXU).2.2.2.2.2.2.2.1
        subst hm18eq
        rw [h18, ← twoPowPair_def] at hEq
        have hpop := congrArg Nat.popcount hEq
        rw [Nat.popcount_two_pow, popcount_twoPowPair (by omega : w' ≠ d + 5)] at hpop
        omega
      · by_cases hm19eq : m = 2 * p + 19
        · subst hm19eq
          rw [hv19, ← twoPowPair_def,
            twoPowPair_eq_twoPowPair_iff (by omega : v' < d + 5) (by omega : w' < d + 5)] at hEq
          omega
        · have hperp : BinPerp (binaryTwoUp m) (binaryTwoUp (2 * p + 19)) :=
            binaryTwoUp_perp (n := m) (k := 2 * p + 19) (by omega) (by omega)
          have hbit : (binaryTwoUp m).testBit (d + 5) = false := by
            rw [hv19, twoPowPair_def, add_comm, ← twoPowPair_def, binPerp_iff_land_eq_zero] at hperp
            have h := congrArg (fun x ↦ x.testBit (d + 5)) hperp
            simp only [Nat.testBit_and, Nat.zero_testBit, twoPowPair_def,
              Nat.testBit_two_pow_add_eq] at h
            cases hbm : (binaryTwoUp m).testBit (d + 5)
            · rfl
            · simp [hbm, Nat.testBit_two_pow] at h
              omega
          have hsum : ∑ i ∈ ({w', d + 5} : Finset ℕ), 2 ^ i = binaryTwoUp m :=
            (Finset.sum_pair (by omega)).trans hEq.symm
          have hbit' : (binaryTwoUp m).testBit (d + 5) = true := by
            rw [← hsum, Nat.testBit_sum_two_pow]; simp
          exact Bool.false_ne_true (hbit.symm.trans hbit')
  have hready : IsReadyXUBlockAt (2 * p + 11) := by
    refine ⟨f, d + 3, z + 8, t', d + 4, u', w', v', d + 5, hXU, hnot_wd5_4p20,
      fun t₀ u₀ z₀ hb0 ↦ ?_⟩
    obtain ⟨_, _, ht₀u₀, _, hfree, _, hz₀⟩ := localBoundaryAt_iff.mp hb0
    have hz22 : nextExp (2 * p + 22) = z + 16 := (localBoundaryAt_iff.mp hbnd22).2.2.2.2.2.2
    have hzz₀ : z + 16 ≤ z₀ := hz22 ▸ hz₀ ▸ monotone_nextExp (by omega)
    refine ⟨by omega, fun hEq ↦ ?_⟩
    obtain ⟨rfl, _⟩ := (twoPowPair_eq_twoPowPair_iff ht₀u₀ (by omega : w' < d + 5)).mp hEq
    have h17 : binaryTwoUp (2 * p + 17) = twoPowPair u' t₀ :=
      (isXUInputBlockAt_iff.mp hXU).2.2.2.2.2.2.1
    have hbit : (binaryTwoUp (2 * p + 17)).testBit t₀ = true := by
      rw [h17]
      simp only [twoPowPair_def, add_comm (2 ^ u'), Nat.testBit_two_pow_add_eq,
        Nat.testBit_two_pow]
      simp [ne_of_lt ‹u' < t₀›]
    have hmem : t₀ ∈ freeBitsAfter (2 * (2 * p + 11) - 2) := by rw [hfree]; simp
    exact not_mem_freeBitsAfter_of_testBit (by omega) (by omega) hbit hmem
  refine ⟨hm, hpair, hready, d + 6, d + 7, z + 16, ?_⟩
  simpa [show 2 * (p + 12) - 2 = 2 * p + 22 by omega] using hbnd22

private theorem inflate_vw_prefix :
    ∀ (r s : ℕ), 7 ≤ s →
      (∃ t₀ u₀ z₀, LocalBoundaryAt (2 * s - 2) t₀ u₀ z₀) →
      (∀ j < r, IsVWPairBlockAt (s + 12 * j)) →
      MatchesAtomWordAt (2 * s - 1) (List.replicate (2 * r) [.V, .W]).flatten ∧
        (∀ j < 2 * r, IsVWPairBlockAt (2 * s - 1 + 12 * j)) ∧
        ∃ t₁ u₁ z₁, LocalBoundaryAt (2 * (s + 12 * r) - 2) t₁ u₁ z₁
  | 0, s, _, hbnd0, _ => by
    refine ⟨by simp [matchesAtomWordAt_nil], fun j hj ↦ by omega, ?_⟩
    simpa using hbnd0
  | r + 1, s, hs, hbnd0, hvw => by
    obtain ⟨hm_pre, hvw_pre, t_r, u_r, z_r, hbnd_r⟩ :=
      inflate_vw_prefix r s hs hbnd0 (fun j hj ↦ hvw j (by omega))
    obtain ⟨hm_step, hp₁, hp₂, t', u', z', hbnd'⟩ :=
      inflate_vw_pair (by omega : 2 ≤ s + 12 * r) (hvw r (by omega)) hbnd_r
    have hmatch :
        MatchesAtomWordAt (2 * s - 1) (List.replicate (2 * (r + 1)) [.V, .W]).flatten := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega,
        List.replicate_add, List.flatten_append, matchesAtomWordAt_append]
      refine ⟨hm_pre, ?_⟩
      have hlen : 2 * s - 1 + wordTermLength (List.replicate (2 * r) [AtomType.V, .W]).flatten =
          2 * (s + 12 * r) - 1 := by
        rw [wordTermLength_rep_vw]; omega
      rw [hlen]
      simpa using hm_step
    have hvw_all : ∀ j < 2 * (r + 1), IsVWPairBlockAt (2 * s - 1 + 12 * j) := by
      intro j hj
      by_cases hjlt : j < 2 * r
      · exact hvw_pre j hjlt
      · rcases (by omega : j = 2 * r ∨ j = 2 * r + 1) with rfl | rfl
        · simpa [show 2 * s - 1 + 12 * (2 * r) = 2 * (s + 12 * r) - 1 by omega] using hp₁
        · simpa [show 2 * s - 1 + 12 * (2 * r + 1) = 2 * (s + 12 * r) + 11 by omega] using hp₂
    refine ⟨hmatch, hvw_all, t', u', z', ?_⟩
    simpa [show 2 * (s + 12 * (r + 1)) - 2 = 2 * (s + 12 * r + 12) - 2 by omega] using hbnd'

private theorem inflate_half_step {m s : ℕ} (hs : 7 ≤ s)
    (hbnd0 : ∃ t₀ u₀ z₀, LocalBoundaryAt (2 * s - 2) t₀ u₀ z₀)
    (hvw : ∀ j < m, IsVWPairBlockAt (s + 12 * j))
    (hxu : IsReadyXUBlockAt (s + 12 * m)) :
    MatchesAtomWordAt (2 * s - 1) ((List.replicate (2 * m + 1) [.V, .W]).flatten ++ [.X, .U]) ∧
      (∀ j < 2 * m + 1, IsVWPairBlockAt (2 * s - 1 + 12 * j)) ∧
      IsReadyXUBlockAt (2 * s - 1 + 12 * (2 * m + 1)) ∧
      ∃ t₁ u₁ z₁, LocalBoundaryAt (2 * (s + 12 * m + 12) - 2) t₁ u₁ z₁ := by
  obtain ⟨hm_vw, hvw_new, t_m, u_m, z_m, hbnd_m⟩ := inflate_vw_prefix m s hs hbnd0 hvw
  obtain ⟨hm_xu, hp_last, hxu_new, t', u', z', hbnd'⟩ :=
    inflate_xu_pair (by omega : 7 ≤ s + 12 * m) hxu hbnd_m
  refine ⟨?_, ?_, ?_, t', u', z', hbnd'⟩
  · rw [List.replicate_add, List.flatten_append, List.append_assoc, matchesAtomWordAt_append]
    refine ⟨hm_vw, ?_⟩
    have hlen : 2 * s - 1 + wordTermLength (List.replicate (2 * m) [AtomType.V, .W]).flatten =
        2 * (s + 12 * m) - 1 := by
      rw [wordTermLength_rep_vw]; omega
    rw [hlen]; exact hm_xu
  · intro j hj
    by_cases hjlt : j < 2 * m
    · exact hvw_new j hjlt
    · obtain rfl : j = 2 * m := by omega
      simpa [show 2 * s - 1 + 12 * (2 * m) = 2 * (s + 12 * m) - 1 by omega] using hp_last
  · simpa [show 2 * s - 1 + 12 * (2 * m + 1) = 2 * (s + 12 * m) + 11 by omega] using hxu_new

/-! ### Base case `IsValidRBlock 2` and induction for all `k ≥ 2` -/

private theorem isValidRBlock_two : IsValidRBlock 2 := by
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10⟩ := terms_atom_V_0_0
  obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10⟩ := terms_atom_W_0_0
  obtain ⟨hx1, hu1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12,
    hu2, hu3, hu4, hu5, hu6, hu7, hu8⟩ := terms_atoms_XU_4
  obtain ⟨hv1', hv2', hv3', hv4', hv5', hv6', hv7', hv8', hv9', hv10'⟩ := terms_atom_V_1_0
  obtain ⟨hw1', hw2', hw3', hw4', hw5', hw6', hw7', hw8', hw9', hw10'⟩ := terms_atom_W_1_0
  obtain ⟨hx1', hu1', hx2', hx3', hx4', hx5', hx6', hx7', hx8', hx9', hx10', hx11', hx12',
    hu2', hu3', hu4', hu5', hu6', hu7', hu8'⟩ := terms_atoms_XU_5
  have hbnd96 : LocalBoundaryAt 96 32 33 66 :=
    localBoundaryAt_iff.mpr ⟨by omega, ⟨48, rfl⟩, by omega, by omega,
      freeBitsAfter_96, isAtomEnd_96, nextExp_96⟩
  have hnot_5_23 : 2 ^ 5 + 2 ^ 23 ∉ (Finset.Iic 120).image binaryTwoUp := by
    rw [Finset.mem_image]
    rintro ⟨m, hm, hEq⟩
    have hm_le : m ≤ 120 := Finset.mem_Iic.mp hm
    by_cases hm72 : m ≤ 72
    · have hnot := hasAncestorPropertyAt_not_mem (by omega : 4 < 5) (by omega : 11 < 23)
        hx8 hu2 hasAncestorPropertyAt_67
      exact hnot (Finset.mem_image.mpr ⟨m, Finset.mem_Iic.mpr (by omega), hEq⟩)
    · have hperp := binaryTwoUp_perp (by omega : (m + 1) / 2 ≤ 69) (by omega : 69 < m)
      rw [hu2, twoPowPair_def, add_comm, ← twoPowPair_def, binPerp_iff_land_eq_zero] at hperp
      have h := congrArg (fun x ↦ x.testBit 23) hperp
      simp only [Nat.testBit_and, Nat.zero_testBit, twoPowPair_def,
        Nat.testBit_two_pow_add_eq] at h
      have hsum : ∑ i ∈ ({5, 23} : Finset ℕ), 2 ^ i = binaryTwoUp m :=
        (Finset.sum_pair (by omega)).trans hEq.symm
      have hbit : (binaryTwoUp m).testBit 23 = true := by
        rw [← hsum, Nat.testBit_sum_two_pow]; simp
      simp only [hbit, Bool.true_and, Bool.not_eq_false'] at h
      revert h; decide
  have hnot_7_31 : 2 ^ 7 + 2 ^ 31 ∉ (Finset.Iic 168).image binaryTwoUp := by
    rw [Finset.mem_image]
    rintro ⟨m, hm, hEq⟩
    have hm_le : m ≤ 168 := Finset.mem_Iic.mp hm
    by_cases hm96 : m ≤ 96
    · have hnot := hasAncestorPropertyAt_not_mem (by omega : 6 < 7) (by omega : 15 < 31)
        hx8' hu2' hasAncestorPropertyAt_91
      exact hnot (Finset.mem_image.mpr ⟨m, Finset.mem_Iic.mpr (by omega), hEq⟩)
    · have hperp := binaryTwoUp_perp (by omega : (m + 1) / 2 ≤ 93) (by omega : 93 < m)
      rw [hu2', twoPowPair_def, add_comm, ← twoPowPair_def, binPerp_iff_land_eq_zero] at hperp
      have h := congrArg (fun x ↦ x.testBit 31) hperp
      simp only [Nat.testBit_and, Nat.zero_testBit, twoPowPair_def,
        Nat.testBit_two_pow_add_eq] at h
      have hsum : ∑ i ∈ ({7, 31} : Finset ℕ), 2 ^ i = binaryTwoUp m :=
        (Finset.sum_pair (by omega)).trans hEq.symm
      have hbit : (binaryTwoUp m).testBit 31 = true := by
        rw [← hsum, Nat.testBit_sum_two_pow]; simp
      simp only [hbit, Bool.true_and, Bool.not_eq_false'] at h
      revert h; decide
  have hm2 := matchesAtomWord_wordPrefix_two
  rw [wordPrefix_succ, wordPrefix_def, listIcc_self, List.flatMap_singleton,
    matchesAtomWord_def, matchesAtomWordAt_append,
    show 1 + wordTermLength (wordS ++ wordR 1) = 49 by
      rw [wordTermLength_append, wordTermLength_wordS, wordTermLength_wordR_eq_muSeq le_rfl]
      simp [muSeq_initial_values],
    show wordR (1 + 1) = wordRHalf 2 ++ wordRHalf 2 by rw [wordR_def]] at hm2
  rw [matchesAtomWordAt_append, matchesAtomWordAt_append,
    show 49 + wordTermLength (wordRHalf 2) = 73 by
      rw [wordRHalf_def, wordTermLength_append, wordTermLength_rep_vw]; simp] at hm2
  have hvw₁ : ∀ j < 1, IsVWPairBlockAt (49 + 12 * j) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    refine ⟨16, 17, 34, 8, 18, 9, 19, 38, 0, 20,
      isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
        hv2, hv3, hv4, hv5, hv6, hv7⟩,
      isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
        hw2, hw3, hw4, hw5, hw6, hw7⟩,
      fun t₀ u₀ z₀ hb0 ↦ ?_⟩
    obtain ⟨_, _, hz₀⟩ := localBoundaryAt_unique hb0 hbnd96
    subst hz₀; exact ⟨by omega, by omega⟩
  obtain ⟨_, _, _, _, _, hbnd120⟩ :=
    inflate_vw_prefix 1 49 (by omega) ⟨32, 33, 66, hbnd96⟩ hvw₁
  have hxu₁ : IsReadyXUBlockAt (49 + 12 * 1) := by
    refine ⟨10, 21, 42, 1, 22, 4, 5, 11, 23,
      isXUInputBlockAt_iff.mpr ⟨isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
        hx2, hx3, hx4, hx5, hx6, hx7⟩, by omega, by omega, by omega, by omega, by omega,
        hx8, hx9, hu2, hu3, hu4, hu5, hasAncestorPropertyAt_67⟩,
      hnot_5_23, fun t₀ u₀ z₀ hb0 ↦ ?_⟩
    obtain ⟨_, _, ht₀u₀, _, hfree, _, hz₀⟩ := localBoundaryAt_iff.mp hb0
    have h66 : 66 ≤ z₀ := nextExp_96 ▸ hz₀ ▸ monotone_nextExp (by omega)
    refine ⟨by omega, fun hEq ↦ ?_⟩
    obtain ⟨rfl, _⟩ := (twoPowPair_eq_twoPowPair_iff ht₀u₀ (by omega : 5 < 23)).mp hEq
    have hbit : (binaryTwoUp 67).testBit 5 = true := by rw [hx8, twoPowPair_def]; decide
    have hmem : 5 ∈ freeBitsAfter (2 * (49 + 12 * 1) - 2) := by rw [hfree]; simp
    exact not_mem_freeBitsAfter_of_testBit (by omega) (by omega) hbit hmem
  obtain ⟨_, _, _, _, _, _, hbnd144⟩ :=
    inflate_half_step (by omega : 7 ≤ 49) ⟨32, 33, 66, hbnd96⟩ hvw₁ hxu₁
  have hbnd144' : ∃ t₁ u₁ z₁, LocalBoundaryAt (2 * 73 - 2) t₁ u₁ z₁ := by
    rw [show 2 * (49 + 12 * 1 + 12) - 2 = 2 * 73 - 2 by omega] at hbnd144
    exact ⟨_, _, _, hbnd144⟩
  have hvw₂ : ∀ j < 1, IsVWPairBlockAt (73 + 12 * j) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    refine ⟨24, 25, 50, 12, 26, 13, 27, 54, 2, 28,
      isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
        hv2', hv3', hv4', hv5', hv6', hv7'⟩,
      isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
        hw2', hw3', hw4', hw5', hw6', hw7'⟩,
      fun t₀ u₀ z₀ hb0 ↦ ?_⟩
    have hz₀ := (localBoundaryAt_iff.mp hb0).2.2.2.2.2.2
    have h66 : 66 ≤ z₀ := nextExp_96 ▸ hz₀ ▸ monotone_nextExp (by omega)
    exact ⟨by omega, by omega⟩
  have hxu₂ : IsReadyXUBlockAt (73 + 12 * 1) := by
    refine ⟨14, 29, 58, 3, 30, 6, 7, 15, 31,
      isXUInputBlockAt_iff.mpr ⟨isVWInputBlockAt_iff.mpr ⟨by omega, by omega, by omega, by omega,
        hx2', hx3', hx4', hx5', hx6', hx7'⟩, by omega, by omega, by omega, by omega, by omega,
        hx8', hx9', hu2', hu3', hu4', hu5', hasAncestorPropertyAt_91⟩,
      hnot_7_31, fun t₀ u₀ z₀ hb0 ↦ ?_⟩
    obtain ⟨_, _, ht₀u₀, _, hfree, _, hz₀⟩ := localBoundaryAt_iff.mp hb0
    have h66 : 66 ≤ z₀ := nextExp_96 ▸ hz₀ ▸ monotone_nextExp (by omega)
    refine ⟨by omega, fun hEq ↦ ?_⟩
    obtain ⟨rfl, _⟩ := (twoPowPair_eq_twoPowPair_iff ht₀u₀ (by omega : 7 < 31)).mp hEq
    have hbit : (binaryTwoUp 91).testBit 7 = true := by rw [hx8', twoPowPair_def]; decide
    have hmem : 7 ∈ freeBitsAfter (2 * (73 + 12 * 1) - 2) := by rw [hfree]; simp
    exact not_mem_freeBitsAfter_of_testBit (by omega) (by omega) hbit hmem
  rw [IsValidRBlock, blockRStart_two]
  refine ⟨⟨by omega, ⟨32, 33, 66, hbnd96⟩, ?_, ?_, ?_⟩,
    ⟨by omega, hbnd144', ?_, ?_, ?_⟩⟩
  · simpa [wordRHalf_def] using hm2.2.1
  · exact hvw₁
  · exact hxu₁
  · simpa [wordRHalf_def] using hm2.2.2
  · exact hvw₂
  · exact hxu₂

/-- **Inductive Block Theorem**: `IsValidRBlock k` holds for every `k ≥ 2`. -/
theorem isValidRBlock : ∀ {k : ℕ}, 2 ≤ k → IsValidRBlock k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => isValidRBlock_two
  | k + 3, _ => by
    have hk2 : 2 ≤ k + 2 := by omega
    obtain ⟨h1, h2⟩ := isValidRBlock hk2
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpow' : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hb := blockR_bounds (k := k + 2) (by omega)
    have hs_val : blockRStart (k + 2) = 24 * 2 ^ (k + 1) + 1 := by
      rw [blockRStart_def, muSeq_two_mul (by omega), pow_succ']
      ring
    rw [show k + 3 = k + 2 + 1 by omega]
    have hs_step : 2 * blockRStart (k + 2) - 1 = blockRStart (k + 2 + 1) := by omega
    have hm_step : 2 * (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 2) - 1 := by omega
    have hs2_step : 2 * (blockRStart (k + 2) + 12 * 2 ^ (k + 1)) - 1 =
        blockRStart (k + 2 + 1) + 12 * 2 ^ (k + 2) := by
      have hlin : 2 * (blockRStart (k + 2) + 12 * 2 ^ (k + 1)) - 1 =
          (2 * blockRStart (k + 2) - 1) + 12 * (2 * 2 ^ (k + 1)) := by omega
      rw [hlin, hs_step, ← hpow']
    obtain ⟨hm₁', hvw₁', hxu₁', hbnd_s₂⟩ :=
      inflate_half_step h1.1 h1.2.1 h1.2.2.2.1 h1.2.2.2.2
    rw [hs_step] at hm₁' hvw₁' hxu₁'
    have hbnd_s₂' : ∃ t₁ u₁ z₁,
        LocalBoundaryAt (2 * (blockRStart (k + 2) + 12 * 2 ^ (k + 1)) - 2) t₁ u₁ z₁ := by
      simpa [show blockRStart (k + 2) + 12 * (2 ^ (k + 1) - 1) + 12 =
        blockRStart (k + 2) + 12 * 2 ^ (k + 1) by omega] using hbnd_s₂
    obtain ⟨hm₂', hvw₂', hxu₂', hbnd_s₁'⟩ :=
      inflate_half_step h2.1 hbnd_s₂' h2.2.2.2.1 h2.2.2.2.2
    rw [show k + 2 - 1 = k + 1 by omega] at hm₂' hvw₂' hxu₂'
    rw [hs2_step] at hm₂' hvw₂' hxu₂'
    have hbnd_s₁'' : ∃ t₁ u₁ z₁,
        LocalBoundaryAt (2 * blockRStart (k + 2 + 1) - 2) t₁ u₁ z₁ := by
      simpa [show blockRStart (k + 2) + 12 * 2 ^ (k + 1) + 12 * (2 ^ (k + 1) - 1) + 12 =
        blockRStart (k + 2 + 1) by omega] using hbnd_s₁'
    obtain ⟨_, _, _, hbnd_s₂_next⟩ :=
      inflate_half_step (by omega : 7 ≤ blockRStart (k + 2 + 1)) hbnd_s₁'' hvw₁' hxu₁'
    have hbnd_s₂_next' : ∃ t₁ u₁ z₁,
        LocalBoundaryAt (2 * (blockRStart (k + 2 + 1) + 12 * 2 ^ (k + 2)) - 2) t₁ u₁ z₁ := by
      rcases hbnd_s₂_next with ⟨t₁, u₁, z₁, hbnd_s₂_next⟩
      refine ⟨t₁, u₁, z₁, ?_⟩
      rw [show blockRStart (k + 2 + 1) + 12 * 2 ^ (k + 2) =
        blockRStart (k + 2 + 1) + 12 * (2 * (2 ^ (k + 1) - 1) + 1) + 12 by omega]
      exact hbnd_s₂_next
    refine ⟨⟨by omega, hbnd_s₁'', ?_, ?_, ?_⟩, ⟨by omega, hbnd_s₂_next', ?_, ?_, ?_⟩⟩
    · rwa [show k + 2 + 1 - 1 = k + 2 by omega, ← hm_step]
    · intro j hj
      rw [show k + 2 + 1 - 1 = k + 2 by omega, ← hm_step] at hj
      exact hvw₁' j hj
    · rwa [show k + 2 + 1 - 1 = k + 2 by omega, ← hm_step]
    · rwa [show k + 2 + 1 - 1 = k + 2 by omega, ← hm_step]
    · intro j hj
      rw [show k + 2 + 1 - 1 = k + 2 by omega, ← hm_step] at hj
      exact hvw₂' j hj
    · rwa [show k + 2 + 1 - 1 = k + 2 by omega, ← hm_step]

/-! ### Main Theorem (`Theorem 4.1 \label{MainTh}`) and infinite atom stream -/

/-- For every `k ≥ 2`, block `R(k)` matches `wordR k` starting at `blockRStart k`. -/
theorem matchesAtomWordAt_wordR {k : ℕ} (hk : 2 ≤ k) :
    MatchesAtomWordAt (blockRStart k) (wordR k) := by
  obtain ⟨h1, h2⟩ := isValidRBlock hk
  rw [wordR_def, wordRHalf_def, matchesAtomWordAt_append]
  refine ⟨h1.2.2.1, ?_⟩
  have hlen : blockRStart k +
      wordTermLength ((List.replicate (2 ^ (k - 1) - 1) [.V, .W]).flatten ++ [.X, .U]) =
      blockRStart k + 12 * 2 ^ (k - 1) := by
    have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    rw [wordTermLength_append, wordTermLength_rep_vw]; simp; omega
  rw [hlen]
  exact h2.2.2.1

/-- **Theorem 4.1 (`\label{MainTh}`, finite-prefix decomposition)**: for every `k ≥ 1`, the prefix
`S R(1) ... R(k)` decomposes `binaryTwoUp` into atoms starting at `1`. -/
theorem matchesAtomWord_wordPrefix : ∀ {k : ℕ}, 1 ≤ k → MatchesAtomWord (wordPrefix k)
  | 0, hk => by omega
  | 1, _ => matchesAtomWord_wordPrefix_one
  | 2, _ => matchesAtomWord_wordPrefix_two
  | k + 3, _ => by
    have hpre := matchesAtomWord_wordPrefix (k := k + 2) (by omega)
    rw [matchesAtomWord_def] at hpre
    rw [wordPrefix_succ, matchesAtomWord_def, matchesAtomWordAt_append,
      wordTermLength_wordPrefix_eq_muSeq (by omega)]
    refine ⟨hpre, ?_⟩
    have hs : 1 + 12 * muSeq (2 * (k + 2) + 2) = blockRStart (k + 3) := by
      rw [blockRStart_def, show 2 * (k + 3) = 2 * (k + 2) + 2 by omega]; omega
    rw [hs]
    exact matchesAtomWordAt_wordR (by omega)

/-- **Theorem 4.1 (`\label{MainTh}`, ancestor property)**: for every `k ≥ 2`, both `X U` atom
pairs in `R(k)` satisfy `HasAncestorPropertyAt`. -/
theorem ancestorProperty_in_R {k : ℕ} (hk : 2 ≤ k) :
    HasAncestorPropertyAt (blockRStart k + 12 * (2 ^ (k - 1) - 1) + 6) ∧
      HasAncestorPropertyAt (blockRStart k + 12 * 2 ^ (k - 1) + 12 * (2 ^ (k - 1) - 1) + 6) := by
  obtain ⟨h1, h2⟩ := isValidRBlock hk
  obtain ⟨_, _, _, _, _, _, _, _, _, hxu₁, _, _⟩ := h1.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, hxu₂, _, _⟩ := h2.2.2.2.2
  exact ⟨(isXUInputBlockAt_iff.mp hxu₁).2.2.2.2.2.2.2.2.2.2.2.2,
    (isXUInputBlockAt_iff.mp hxu₂).2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Coherent infinite atom stream of `binaryTwoUp`: for every atom index `i : ℕ`, `atomType i` is
the `i`-th atom type in `lim_{k → ∞} S R(1) ... R(k)`, and `atomStart i` is its starting index. -/
noncomputable def atomType (i : ℕ) : AtomType :=
  (wordPrefix (i + 1)).getD i .T

/-- Starting index of the `i`-th atom in `binaryTwoUp` (`atomStart 0 = 1`). -/
noncomputable def atomStart : ℕ → ℕ
  | 0 => 1
  | i + 1 => atomStart i + (atomType i).termLength

private theorem length_rep_vw :
    ∀ m : ℕ, (List.replicate m [AtomType.V, .W]).flatten.length = 2 * m
  | 0 => by simp
  | m + 1 => by
    simp [List.replicate_succ, length_rep_vw m]; omega

private theorem length_wordPrefix_ge (k : ℕ) : k + 5 ≤ (wordPrefix k).length := by
  induction k with
  | zero => simp [wordPrefix_zero, wordS_def]
  | succ k ih =>
    rw [wordPrefix_succ, List.length_append, wordR_def, wordRHalf_def, List.length_append,
      List.length_append, length_rep_vw]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp at ih ⊢
    omega

private theorem getElem_wordPrefix_stable {k₁ k₂ i : ℕ} (hk : k₁ ≤ k₂)
    (hi : i < (wordPrefix k₁).length) :
    (wordPrefix k₂)[i]'(lt_of_lt_of_le hi (by
      induction hk with
      | refl => exact le_rfl
      | @step m _ ih =>
        exact le_trans ih (by rw [wordPrefix_succ, List.length_append]; omega))) =
      (wordPrefix k₁)[i]'hi := by
  induction hk with
  | refl => rfl
  | @step m _ ih =>
    simp only [wordPrefix_succ]
    rw [List.getElem_append_left]
    exact ih

private theorem atomType_eq_getElem {k i : ℕ} (_hk : 1 ≤ k) (hi : i < (wordPrefix k).length) :
    atomType i = (wordPrefix k)[i]'hi := by
  have hi1 : i < (wordPrefix (i + 1)).length := by
    have := length_wordPrefix_ge (i + 1); omega
  simp only [atomType, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
  by_cases hle : i + 1 ≤ k
  · exact (getElem_wordPrefix_stable hle hi1).symm
  · exact getElem_wordPrefix_stable (by omega : k ≤ i + 1) hi

private theorem matchesAtomWordAt_getElem {s : ℕ} :
    ∀ {W : List AtomType} (_ : MatchesAtomWordAt s W) {i : ℕ} (hi : i < W.length),
      IsAtomAt (W[i]'hi) (s + wordTermLength (W.take i))
  | [], _, i, hi => by simp at hi
  | α :: W, h, 0, _ => by
    rw [matchesAtomWordAt_cons] at h
    simpa using h.1
  | α :: W, h, i + 1, hi => by
    rw [matchesAtomWordAt_cons] at h
    simp only [List.length_cons] at hi
    simpa [wordTermLength_cons, ← add_assoc] using
      matchesAtomWordAt_getElem h.2 (by omega : i < W.length)

/-- Every atom in the infinite stream `atomType` / `atomStart` holds at its starting index in
`binaryTwoUp` (`Theorem 4.1 \label{MainTh}`). -/
theorem isAtomAt_atomStart : ∀ i : ℕ, IsAtomAt (atomType i) (atomStart i) := by
  suffices h : ∀ k i, (hi : i < (wordPrefix k).length) →
      1 ≤ k → IsAtomAt ((wordPrefix k)[i]'hi) (atomStart i) by
    intro i
    have hi : i < (wordPrefix (i + 1)).length := by
      have := length_wordPrefix_ge (i + 1); omega
    rw [atomType_eq_getElem (by omega : 1 ≤ i + 1) hi]
    exact h (i + 1) i hi (by omega)
  intro k i hi hk
  have hm := matchesAtomWord_wordPrefix hk
  rw [matchesAtomWord_def] at hm
  have hatom := matchesAtomWordAt_getElem hm hi
  suffices hstart : 1 + wordTermLength ((wordPrefix k).take i) = atomStart i by
    rwa [hstart] at hatom
  clear hm hatom
  induction i with
  | zero => simp [atomStart]
  | succ i ih =>
    have hi' : i < (wordPrefix k).length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, wordTermLength_append,
      wordTermLength_cons, wordTermLength_nil, add_zero, ← add_assoc, ih hi', atomStart,
      atomType_eq_getElem hk hi']

/-- `atomStart` is strictly increasing (`atomStart i + 4 ≤ atomStart (i + 1)`). -/
theorem atomStart_lt_succ (i : ℕ) : atomStart i < atomStart (i + 1) := by
  rw [atomStart]
  cases atomType i <;> simp

/-- `atomStart` is strictly monotone (`StrictMono atomStart`). -/
theorem strictMono_atomStart : StrictMono atomStart :=
  strictMono_nat_of_lt_succ atomStart_lt_succ

/-- Every index `n ≥ 1` belongs to a unique atom `[atomStart i, atomStart (i + 1))`. -/
theorem existsUnique_atom_covering {n : ℕ} (hn : 1 ≤ n) :
    ∃! i : ℕ, atomStart i ≤ n ∧ n < atomStart (i + 1) := by
  have hex : ∃ i, n < atomStart (i + 1) := ⟨n, by
    have hle : ∀ m : ℕ, m + 1 ≤ atomStart m := by
      intro m
      induction m with
      | zero => simp [atomStart]
      | succ m ih =>
        have hlt : atomStart m < atomStart (m + 1) := atomStart_lt_succ m
        omega
    have := hle n
    have := atomStart_lt_succ n
    omega⟩
  classical
  let i := Nat.find hex
  have hi_lt : n < atomStart (i + 1) := Nat.find_spec hex
  have hi_ge : atomStart i ≤ n := by
    rcases hi_eq : i with _ | j
    · simpa [atomStart] using hn
    · have hlt_i : j < i := by omega
      exact Nat.not_lt.mp (Nat.find_min hex hlt_i)
  refine ⟨i, ⟨hi_ge, hi_lt⟩, fun j hj ↦ ?_⟩
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have hle := strictMono_atomStart.monotone (Nat.add_one_le_iff.mpr hlt)
    omega
  · rfl
  · have hle := strictMono_atomStart.monotone (Nat.add_one_le_iff.mpr hgt)
    omega

/-! ### Corollary 4.2 (`\label{Cor1}`): Hamming weights of `binaryTwoUp` -/

private theorem getElem?_listIcc :
    ∀ (k s m : ℕ) (_hk : k ≤ m), (listIcc s (s + m))[k]? = some (s + k)
  | 0, s, m, _ => by
    rw [listIcc_eq_cons (by omega)]; simp
  | k + 1, s, m, hk => by
    rw [listIcc_eq_cons (by omega), List.getElem?_cons_succ,
      show s + (k + 1) = (s + 1) + k by omega,
      show s + m = (s + 1) + (m - 1) by omega]
    exact getElem?_listIcc k (s + 1) (m - 1) (by omega)

private theorem popcount_add_eq_of_isAtomAt {α : AtomType} {s k : ℕ} (h : IsAtomAt α s)
    (hk : k < α.termLength) :
    (binaryTwoUp (s + k)).popcount = α.weights[k]'(by simp [AtomType.length_weights]; omega) := by
  have hmap := popcount_eq_of_isAtomAt h
  have hget := congrArg (fun l : List ℕ ↦ l[k]?) hmap
  have hidx := getElem?_listIcc k s (α.termLength - 1) (by omega)
  rw [show s + (α.termLength - 1) = s + α.termLength - 1 by omega] at hidx
  rw [List.getElem?_map, hidx,
    List.getElem?_eq_getElem (by simp [AtomType.length_weights]; omega)] at hget
  simpa using Option.some_injective _ hget

/-- **Corollary 4.2 (`\label{Cor1}`, Part 1)**: every term `binaryTwoUp n` (`n ≥ 1`) has Hamming
weight `1` or `2`. -/
theorem cor1_weight_one_or_two {n : ℕ} (hn : 1 ≤ n) :
    (binaryTwoUp n).popcount = 1 ∨ (binaryTwoUp n).popcount = 2 := by
  obtain ⟨i, ⟨hge, hlt⟩, _⟩ := existsUnique_atom_covering hn
  have hatom := isAtomAt_atomStart i
  rw [atomStart] at hlt
  have hmem : n - atomStart i < (atomType i).weights.length := by
    simp only [AtomType.length_weights]; omega
  have hw := popcount_add_eq_of_isAtomAt hatom (k := n - atomStart i) (by omega)
  rw [show atomStart i + (n - atomStart i) = n by omega] at hw
  have hmem_w : (binaryTwoUp n).popcount ∈ (atomType i).weights := hw ▸ List.getElem_mem hmem
  cases hty : atomType i <;> simp [hty] at hmem_w <;> omega

/-- **Corollary 4.2 (`\label{Cor1}`, Part 2)**: weight-`2` terms occur only at odd indices. -/
theorem cor1_weight_two_odd {n : ℕ} (h : (binaryTwoUp n).popcount = 2) : Odd n := by
  have hn : 1 ≤ n := by
    by_contra! h0
    obtain rfl : n = 0 := by omega
    simp at h
  obtain ⟨i, ⟨hge, hlt⟩, _⟩ := existsUnique_atom_covering hn
  have hatom := isAtomAt_atomStart i
  have hodd_start : Odd (atomStart i) := (isAtomAt_iff.mp hatom).2.1
  rw [atomStart] at hlt
  have hlt' : n - atomStart i < (atomType i).termLength := by omega
  have hw := popcount_add_eq_of_isAtomAt hatom hlt'
  rw [show atomStart i + (n - atomStart i) = n by omega] at hw
  rw [hw] at h
  have hk_even : Even (n - atomStart i) := by
    rcases hty : atomType i with _ | _ | _ | _ | _ <;>
      simp [hty] at hlt' h <;>
      rcases (by omega : n - atomStart i = 0 ∨ n - atomStart i = 1 ∨ n - atomStart i = 2 ∨
        n - atomStart i = 3 ∨ n - atomStart i = 4 ∨ n - atomStart i = 5 ∨
        n - atomStart i = 6 ∨ n - atomStart i = 7) with hk | hk | hk | hk | hk | hk | hk | hk <;>
      · simp [hk] at hlt' h
        first | done | (rw [hk]; decide)
  obtain ⟨a, ha⟩ := hodd_start
  obtain ⟨b, hb⟩ := hk_even
  exact ⟨a + b, by omega⟩

/-- **Corollary 4.2 (`\label{Cor1}`, Part 3)**: there are never two weight-`2` terms in
succession. -/
theorem cor1_no_consecutive_weight_two {n : ℕ} (h : (binaryTwoUp n).popcount = 2) :
    (binaryTwoUp (n + 1)).popcount = 1 := by
  have hodd := cor1_weight_two_odd h
  rcases cor1_weight_one_or_two (by omega : 1 ≤ n + 1) with h1 | h2
  · exact h1
  · have hodd' := cor1_weight_two_odd h2
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨b, hb⟩ := hodd'
    omega

private theorem atomType_ne_T {i : ℕ} (hi : 1 ≤ i) : atomType i ≠ .T := by
  have hi1 : i < (wordPrefix (i + 1)).length := by
    have := length_wordPrefix_ge (i + 1); omega
  rw [atomType_eq_getElem (by omega : 1 ≤ i + 1) hi1]
  by_cases hltS : i < wordS.length
  · have hgetS : (wordPrefix (i + 1))[i]'hi1 = wordS[i]'hltS := by
      simp only [wordPrefix_def, List.getElem_append_left hltS]
    rw [hgetS]
    simp only [wordS_def] at hltS ⊢
    rcases i with _ | _ | _ | _ | _ | n <;> simp at hi hltS ⊢; omega
  · have hgetR : (wordPrefix (i + 1))[i]'hi1 =
        ((listIcc 1 (i + 1)).flatMap wordR)[i - wordS.length]'(by
          rw [wordPrefix_def, List.length_append] at hi1; omega) := by
      simp only [wordPrefix_def, List.getElem_append_right (by omega : wordS.length ≤ i)]
    rw [hgetR]
    have hmemR : ((listIcc 1 (i + 1)).flatMap wordR)[i - wordS.length]'(by
        rw [wordPrefix_def, List.length_append] at hi1; omega) ∈
        (listIcc 1 (i + 1)).flatMap wordR := List.getElem_mem _
    rw [List.mem_flatMap] at hmemR
    obtain ⟨k, _, hkR⟩ := hmemR
    rw [wordR_def, List.mem_append] at hkR
    rcases hkR with hH | hH <;>
    · rw [wordRHalf_def, List.mem_append, List.mem_flatten] at hH
      rcases hH with ⟨l, hl, hmem_l⟩ | hXU
      · obtain ⟨_, hEq⟩ := List.mem_replicate.mp hl
        rw [hEq] at hmem_l
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_l
        rcases hmem_l with hEq' | hEq' <;> simp [hEq']
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hXU
        rcases hXU with hEq' | hEq' <;> simp [hEq']

private theorem popcount_atomStart_eq_two {i : ℕ} (hi : 1 ≤ i) :
    (binaryTwoUp (atomStart i)).popcount = 2 := by
  have hatom := isAtomAt_atomStart i
  have hw := popcount_add_eq_of_isAtomAt hatom (k := 0) (by cases atomType i <;> simp)
  simp only [add_zero] at hw
  rw [hw]
  have hne := atomType_ne_T hi
  cases hty : atomType i <;> simp [hty] at hne ⊢

private theorem cor1_six_wt2_at_0_4 {s r : ℕ} (hr : r < 6)
    (hw0 : (binaryTwoUp s).popcount = 2) (hw4 : (binaryTwoUp (s + 4)).popcount = 2)
    (hw6 : (binaryTwoUp (s + 6)).popcount = 2) :
    (binaryTwoUp (s + r)).popcount = 2 ∨ (binaryTwoUp (s + r + 1)).popcount = 2 ∨
      (binaryTwoUp (s + r + 2)).popcount = 2 ∨ (binaryTwoUp (s + r + 3)).popcount = 2 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · left; simpa using hw0
  · right; right; right; simpa [show s + 1 + 3 = s + 4 by omega] using hw4
  · right; right; left; simpa [show s + 2 + 2 = s + 4 by omega] using hw4
  · right; left; simpa [show s + 3 + 1 = s + 4 by omega] using hw4
  · left; exact hw4
  · right; left; simpa [show s + 5 + 1 = s + 6 by omega] using hw6

/-- **Corollary 4.2 (`\label{Cor1}`, Part 4)**: for `n ≥ 5`, there are never more than three
weight-`1` terms in succession (`∃ m ∈ {n, n + 1, n + 2, n + 3}` with popcount `2`). -/
theorem cor1_at_most_three_consecutive_weight_one {n : ℕ} (hn : 5 ≤ n) :
    (binaryTwoUp n).popcount = 2 ∨ (binaryTwoUp (n + 1)).popcount = 2 ∨
      (binaryTwoUp (n + 2)).popcount = 2 ∨ (binaryTwoUp (n + 3)).popcount = 2 := by
  obtain ⟨i, ⟨hge, hlt⟩, _⟩ := existsUnique_atom_covering (by omega : 1 ≤ n)
  have hi : 1 ≤ i := by
    by_contra! h0
    obtain rfl : i = 0 := by omega
    have ht0 : atomType 0 = .T := by simp [atomType, wordPrefix_succ, wordPrefix_zero, wordS_def]
    rw [atomStart, ht0] at hlt
    simp [atomStart] at hlt
    omega
  have hatom := isAtomAt_atomStart i
  have hnext2 : (binaryTwoUp (atomStart i + (atomType i).termLength)).popcount = 2 := by
    rw [← atomStart]; exact popcount_atomStart_eq_two (by omega)
  have hwt (k : ℕ) (hk : k < (atomType i).termLength) :
      (binaryTwoUp (atomStart i + k)).popcount = (atomType i).weights[k]'(by
        simp [AtomType.length_weights]; omega) :=
    popcount_add_eq_of_isAtomAt hatom hk
  rw [atomStart] at hlt
  set r := n - atomStart i
  have hnr : n = atomStart i + r := by omega
  rcases hty : atomType i with _ | _ | _ | _ | _
  · exact absurd hty (atomType_ne_T hi)
  · simp [hty] at hlt
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with hr | hr | hr | hr
    · left; rw [hnr, hr]; simpa [hty] using hwt 0 (by simp [hty])
    · right; right; right
      have h3 : n + 3 = atomStart i + (atomType i).termLength := by simp [hty]; omega
      rwa [h3]
    · right; right; left
      have h2 : n + 2 = atomStart i + (atomType i).termLength := by simp [hty]; omega
      rwa [h2]
    · right; left
      have h1 : n + 1 = atomStart i + (atomType i).termLength := by simp [hty]; omega
      rwa [h1]
  · simp [hty] at hlt
    rw [hnr]
    exact cor1_six_wt2_at_0_4 (by omega)
      (by simpa [hty] using hwt 0 (by simp [hty]))
      (by simpa [hty] using hwt 4 (by simp [hty]))
      (by simpa [hty] using hnext2)
  · simp [hty] at hlt
    rw [hnr]
    exact cor1_six_wt2_at_0_4 (by omega)
      (by simpa [hty] using hwt 0 (by simp [hty]))
      (by simpa [hty] using hwt 4 (by simp [hty]))
      (by simpa [hty] using hnext2)
  · simp [hty] at hlt
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      hr | hr | hr | hr | hr | hr | hr | hr
    · left; rw [hnr, hr]; simpa [hty] using hwt 0 (by simp [hty])
    · right; right; right
      rw [show n + 3 = atomStart i + 4 by omega]
      simpa [hty] using hwt 4 (by simp [hty])
    · right; right; left
      rw [show n + 2 = atomStart i + 4 by omega]
      simpa [hty] using hwt 4 (by simp [hty])
    · right; left
      rw [show n + 1 = atomStart i + 4 by omega]
      simpa [hty] using hwt 4 (by simp [hty])
    · left; rw [hnr, hr]; simpa [hty] using hwt 4 (by simp [hty])
    · right; left
      rw [show n + 1 = atomStart i + 6 by omega]
      simpa [hty] using hwt 6 (by simp [hty])
    · left; rw [hnr, hr]; simpa [hty] using hwt 6 (by simp [hty])
    · right; left
      have h1 : n + 1 = atomStart i + (atomType i).termLength := by simp [hty]; omega
      rwa [h1]

end Papers.arxiv_2209_04108.BinaryTwoUp
