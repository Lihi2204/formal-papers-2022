module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Euchner, Christian Senger, "PERIDOT
   Codes: Replacing Identifiers, Sequence Numbers and Nonces with Permutations",
   arXiv:2204.00301 (v1), https://arxiv.org/abs/2204.00301. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00301.Basic
public import Mathlib.GroupTheory.Perm.List

/-!
# PERIDOT Codes: Cardinality Upper Bound and Concrete Examples

Cardinality upper bound for `(q, l)`-proper sets of cyclic permutations on `ZMod q`, together with
the three introductory examples and the quantifier-order counterexample (`arXiv:2204.00301v1`,
Sections I–II).

## Main declarations

- `Papers.arxiv_2204_00301.card_biUnion_followerSet`,
  `Papers.arxiv_2204_00301.mul_card_le_pred`,
  `Papers.arxiv_2204_00301.card_le_of_isProperSet`: follower-set union cardinality `P.card * l`
  and the upper bound `P.card ≤ (q - 1) / l` for `1 ≤ l`.
- `Papers.arxiv_2204_00301.incDecSet`, `Papers.arxiv_2204_00301.isProperSet_incDecSet`,
  `Papers.arxiv_2204_00301.isPerfect_incDecSet_seven`: the `(q, (q - 1) / 2)`-proper pair
  `{incPerm q, decPerm q}` (`3 ≤ q`), which is perfect for `(q, l) = (7, 3)`.
- `Papers.arxiv_2204_00301.nonzeroArithSet`,
  `Papers.arxiv_2204_00301.isPerfect_nonzeroArithSet`,
  `Papers.arxiv_2204_00301.isProperSet_one_iff_pairwise_ne`: the perfect `(q, 1)`-proper set
  of `q - 1` nonzero modular translations for prime `q`, and the directed edge-disjoint
  Hamiltonian-cycle characterization for `l = 1`.
- `Papers.arxiv_2204_00301.ex8ProperSet`, `Papers.arxiv_2204_00301.isQuasiperfect_ex8ProperSet`,
  `Papers.arxiv_2204_00301.ex8_transition_four_seven`: the quasiperfect `(8, 2)`-proper set of
  size `3` and its transition step counts from `4` to `7`.
- `Papers.arxiv_2204_00301.errata73Set`,
  `Papers.arxiv_2204_00301.isSameStepProperSet_errata73Set`: the `(7, 3)` counterexample
  showing that `IsSameStepProperSet` allows cardinality `3 > (7 - 1) / 3`.

## Source correspondence

- `arXiv:2204.00301v1`, Section I: ,
  , , , .
- `arXiv:2204.00301v1`, Section II: ,
  , Equation (2), and
  Theorem 1.
-/

public section

namespace Papers.arxiv_2204_00301

/-! ### Cardinality Upper Bound -/

/-- For a `(q, l)`-proper set `P` and any `u : ZMod q`, the union of the `l`-follower sets
`followerSet l σ u` over `σ ∈ P` has cardinality `P.card * l`. -/
theorem card_biUnion_followerSet {q l : ℕ} {P : Finset (Equiv.Perm (ZMod q))}
    (hP : IsProperSet q l P) (u : ZMod q) :
    (P.biUnion (fun σ ↦ followerSet l σ u)).card = P.card * l := by
  obtain ⟨hlq, hcyc, hdisj⟩ := (isProperSet_iff_pairwiseDisjoint_followerSet P).mp hP
  have : NeZero q := ⟨by omega⟩
  rw [Finset.card_biUnion (hdisj u)]
  calc
    ∑ σ ∈ P, (followerSet l σ u).card = ∑ _σ ∈ P, l :=
      Finset.sum_congr rfl fun σ hσ ↦ card_followerSet (hcyc σ hσ) hlq u
    _ = P.card * l := by simp

/-- For any `(q, l)`-proper set `P`, `P.card * l ≤ q - 1`. -/
theorem mul_card_le_pred {q l : ℕ} {P : Finset (Equiv.Perm (ZMod q))}
    (hP : IsProperSet q l P) :
    P.card * l ≤ q - 1 := by
  obtain ⟨hlq, hcyc, _⟩ := (isProperSet_iff_pairwiseDisjoint_followerSet P).mp hP
  have : NeZero q := ⟨by omega⟩
  have hsub : P.biUnion (fun σ ↦ followerSet l σ 0) ⊆ Finset.univ.erase (0 : ZMod q) := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨σ, hσ, hvσ⟩
    exact followerSet_subset_univ_erase (hcyc σ hσ) hlq 0 hvσ
  calc
    P.card * l = (P.biUnion (fun σ ↦ followerSet l σ 0)).card :=
      (card_biUnion_followerSet hP 0).symm
    _ ≤ (Finset.univ.erase (0 : ZMod q)).card := Finset.card_le_card hsub
    _ = q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- Equivalent form `l * P.card + 1 ≤ q` of the follower-set packing inequality. -/
theorem mul_card_add_one_le {q l : ℕ} {P : Finset (Equiv.Perm (ZMod q))}
    (hP : IsProperSet q l P) :
    l * P.card + 1 ≤ q := by
  have hlq : l < q := ((isProperSet_def q l P).mp hP).1
  have hmul : P.card * l ≤ q - 1 := mul_card_le_pred hP
  rw [Nat.mul_comm] at hmul
  omega

/-- Cardinality upper bound: for any `(q, l)`-proper set `P` with `1 ≤ l`,
`P.card ≤ (q - 1) / l`. -/
theorem card_le_of_isProperSet {q l : ℕ} {P : Finset (Equiv.Perm (ZMod q))}
    (hP : IsProperSet q l P) (hl : 1 ≤ l) :
    P.card ≤ (q - 1) / l :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (mul_card_le_pred hP)

/-! ### Incrementing and Decrementing Permutations -/

/-- The two-element set `{incPerm q, decPerm q}` of incrementing and decrementing
permutations on `ZMod q`. -/
@[expose] def incDecSet (q : ℕ) [NeZero q] : Finset (Equiv.Perm (ZMod q)) :=
  {incPerm q, decPerm q}

theorem incDecSet_def (q : ℕ) [NeZero q] :
    incDecSet q = {incPerm q, decPerm q} :=
  rfl

@[simp]
theorem mem_incDecSet {q : ℕ} [NeZero q] {σ : Equiv.Perm (ZMod q)} :
    σ ∈ incDecSet q ↔ σ = incPerm q ∨ σ = decPerm q := by
  simp [incDecSet]

/-- For `3 ≤ q`, the incrementing and decrementing permutations on `ZMod q` are distinct. -/
theorem incPerm_ne_decPerm {q : ℕ} (hq : 3 ≤ q) :
    incPerm q ≠ decPerm q := by
  intro h
  have h1 : (1 : ZMod q) = -1 := arithPerm_injective q h
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by
    calc
      ((2 : ℕ) : ZMod q) = (1 : ZMod q) + 1 := by norm_num
      _ = (1 : ZMod q) + (-1) := by rw [← h1]
      _ = 0 := add_neg_cancel 1
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd

/-- For `3 ≤ q`, `incDecSet q` has cardinality `2`. -/
theorem card_incDecSet {q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    (incDecSet q).card = 2 :=
  Finset.card_pair (incPerm_ne_decPerm hq)

private lemma not_incPerm_pow_eq_decPerm_pow {q β₁ β₂ : ℕ} (hq : 3 ≤ q)
    (hβ₁1 : 1 ≤ β₁) (hβ₁l : β₁ ≤ (q - 1) / 2)
    (hβ₂1 : 1 ≤ β₂) (hβ₂l : β₂ ≤ (q - 1) / 2) (u : ZMod q) :
    (incPerm q ^ β₁) u ≠ (decPerm q ^ β₂) u := by
  intro heq
  rw [incPerm_def, decPerm_def, arithPerm_pow_apply, arithPerm_pow_apply, mul_one, mul_neg_one]
    at heq
  have hβ : (β₁ : ZMod q) = -(β₂ : ZMod q) := add_left_cancel heq
  have hsum : ((β₁ + β₂ : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_add, hβ, neg_add_cancel]
  have hdvd : q ∣ β₁ + β₂ := (ZMod.natCast_eq_zero_iff (β₁ + β₂) q).mp hsum
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd

/-- For every `3 ≤ q`, `{incPerm q, decPerm q}` is a `(q, (q - 1) / 2)`-proper set. -/
theorem isProperSet_incDecSet {q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    IsProperSet q ((q - 1) / 2) (incDecSet q) := by
  rw [isProperSet_def]
  refine ⟨by omega, fun σ hσ ↦ ?_,
    fun u v σ hσ π hπ ⟨β₁, hβ₁1, hβ₁l, hσv⟩ ⟨β₂, hβ₂1, hβ₂l, hπv⟩ ↦ ?_⟩
  · rcases mem_incDecSet.mp hσ with rfl | rfl
    · exact isCycleOn_incPerm q
    · exact isCycleOn_decPerm q
  · rcases mem_incDecSet.mp hσ with rfl | rfl <;> rcases mem_incDecSet.mp hπ with rfl | rfl
    · rfl
    · exact False.elim
        (not_incPerm_pow_eq_decPerm_pow hq hβ₁1 hβ₁l hβ₂1 hβ₂l u (hσv.trans hπv.symm))
    · exact False.elim
        (not_incPerm_pow_eq_decPerm_pow hq hβ₂1 hβ₂l hβ₁1 hβ₁l u (hπv.trans hσv.symm))
    · rfl

/-- For `q = 7` and `l = 3`, `{incPerm 7, decPerm 7}` is a perfect `(7, 3)`-proper set. -/
theorem isPerfect_incDecSet_seven :
    IsPerfect 7 3 (incDecSet 7) := by
  rw [isPerfect_def, isQuasiperfect_def]
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · simpa using isProperSet_incDecSet (by decide : 3 ≤ 7)
  · rw [card_incDecSet (by decide : 3 ≤ 7)]

/-- Without erasures, `incPerm q u` uniquely identifies `incPerm q` within `incDecSet q` for
`3 ≤ q`. -/
theorem incDecSet_step_unique {q : ℕ} [NeZero q] (hq : 3 ≤ q) (u : ZMod q)
    {σ : Equiv.Perm (ZMod q)} (hσ : σ ∈ incDecSet q) :
    σ u = incPerm q u ↔ σ = incPerm q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rcases mem_incDecSet.mp hσ with rfl | rfl
  · rfl
  · exfalso
    apply incPerm_ne_decPerm hq
    rw [incPerm_def, decPerm_def]
    congr 1
    simpa [decPerm_apply, incPerm_apply, sub_eq_add_neg] using h.symm

/-! ### Nonzero Modular Translations for Prime Alphabet Size -/

/-- The set of all nonzero modular translations `arithPerm q Δ` (`Δ ≠ 0`) on `ZMod q`. -/
@[expose] def nonzeroArithSet (q : ℕ) [NeZero q] : Finset (Equiv.Perm (ZMod q)) :=
  (Finset.univ.erase (0 : ZMod q)).image (arithPerm q)

theorem nonzeroArithSet_def (q : ℕ) [NeZero q] :
    nonzeroArithSet q = (Finset.univ.erase (0 : ZMod q)).image (arithPerm q) :=
  rfl

@[simp]
theorem mem_nonzeroArithSet {q : ℕ} [NeZero q] {σ : Equiv.Perm (ZMod q)} :
    σ ∈ nonzeroArithSet q ↔ ∃ Δ : ZMod q, Δ ≠ 0 ∧ arithPerm q Δ = σ := by
  simp [nonzeroArithSet]

/-- For every `[NeZero q]`, `nonzeroArithSet q` has cardinality `q - 1`. -/
theorem card_nonzeroArithSet (q : ℕ) [NeZero q] :
    (nonzeroArithSet q).card = q - 1 := by
  rw [nonzeroArithSet, Finset.card_image_of_injective _ (arithPerm_injective q),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- For prime `q`, the `q - 1` nonzero modular translations form a perfect `(q, 1)`-proper
set. -/
theorem isPerfect_nonzeroArithSet {q : ℕ} [NeZero q] (hq : Nat.Prime q) :
    IsPerfect q 1 (nonzeroArithSet q) := by
  have h1q : 1 < q := hq.one_lt
  rw [isPerfect_def, isQuasiperfect_def, isProperSet_def]
  refine ⟨⟨⟨h1q, fun σ hσ ↦ ?_,
    fun u v σ hσ π hπ ⟨β₁, hβ₁1, hβ₁l, hσv⟩ ⟨β₂, hβ₂1, hβ₂l, hπv⟩ ↦ ?_⟩, ?_⟩, one_dvd _⟩
  · obtain ⟨Δ, hΔ0, rfl⟩ := mem_nonzeroArithSet.mp hσ
    have hval_ne : Δ.val ≠ 0 := by
      intro h0
      apply hΔ0
      rw [← ZMod.natCast_zmod_val Δ, h0, Nat.cast_zero]
    have hndvd : ¬ q ∣ Δ.val := Nat.not_dvd_of_pos_of_lt (by omega) (ZMod.val_lt Δ)
    exact isCycleOn_arithPerm_of_coprime ((hq.coprime_iff_not_dvd.mpr hndvd).symm)
  · obtain ⟨Δ₁, _, rfl⟩ := mem_nonzeroArithSet.mp hσ
    obtain ⟨Δ₂, _, rfl⟩ := mem_nonzeroArithSet.mp hπ
    have hβ₁ : β₁ = 1 := by omega
    have hβ₂ : β₂ = 1 := by omega
    subst hβ₁ hβ₂
    rw [pow_one, arithPerm_apply] at hσv hπv
    have hΔeq : Δ₁ = Δ₂ := add_left_cancel (hσv.trans hπv.symm)
    rw [hΔeq]
  · rw [card_nonzeroArithSet, Nat.div_one]

/-- For prime `q = 7`, `nonzeroArithSet 7` is a perfect `(7, 1)`-proper set. -/
theorem isPerfect_nonzeroArithSet_seven :
    IsPerfect 7 1 (nonzeroArithSet 7) :=
  isPerfect_nonzeroArithSet (by decide : Nat.Prime 7)

/-- Two consecutive code numbers `u` and `v = arithPerm q Δ u` recover the increment `Δ` via
`v - u = Δ`. -/
theorem recoverIncrement_eq_sub (q : ℕ) (Δ u : ZMod q) :
    arithPerm q Δ u - u = Δ := by
  simp [arithPerm_apply]

/-- For `l = 1`, `P` is a `(q, 1)`-proper set if and only if `1 < q`, every `σ ∈ P` is a
single cycle on `ZMod q`, and distinct `σ, π ∈ P` have disjoint directed transitions `σ u ≠ π u`
at every vertex `u : ZMod q` (edge-disjoint directed Hamiltonian cycles in `K^*_q`). -/
theorem isProperSet_one_iff_pairwise_ne {q : ℕ} (P : Finset (Equiv.Perm (ZMod q))) :
    IsProperSet q 1 P ↔
      1 < q ∧ (∀ σ ∈ P, σ.IsCycleOn Set.univ) ∧
        ∀ σ ∈ P, ∀ π ∈ P, σ ≠ π → ∀ u : ZMod q, σ u ≠ π u := by
  rw [isProperSet_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h σ hσ π hπ hne u heq ↦ ?_,
      fun h u v σ hσ π hπ ⟨β₁, hβ₁1, hβ₁l, hσv⟩ ⟨β₂, hβ₂1, hβ₂l, hπv⟩ ↦ ?_⟩
  · exact hne (h u (σ u) σ hσ π hπ ⟨1, le_rfl, le_rfl, by simp⟩ ⟨1, le_rfl, le_rfl, by simp [heq]⟩)
  · have hβ₁ : β₁ = 1 := by omega
    have hβ₂ : β₂ = 1 := by omega
    subst hβ₁ hβ₂
    rw [pow_one] at hσv hπv
    by_contra hne
    exact h σ hσ π hπ hne u (hσv.trans hπv.symm)

/-- For composite `q = 4` and increment `Δ = 2` (`gcd(2, 4) = 2 ≠ 1`), `arithPerm 4 2` is not
a single cycle on `ZMod 4`. -/
theorem not_isCycleOn_arithPerm_four_two :
    ¬ (arithPerm 4 2).IsCycleOn Set.univ := by
  rw [isCycleOn_arithPerm_iff (by decide : 2 ≤ 4)]
  decide

/-! ### Quasiperfect `(8, 2)`-Proper Set -/

/-- First cycle `(0, 1, 2, 3, 4, 5, 6, 7)` on `ZMod 8`. -/
@[expose] def ex8Perm1 : Equiv.Perm (ZMod 8) :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List (ZMod 8)).formPerm

/-- Second cycle `(0, 3, 7, 6, 2, 5, 1, 4)` on `ZMod 8`. -/
@[expose] def ex8Perm2 : Equiv.Perm (ZMod 8) :=
  ([0, 3, 7, 6, 2, 5, 1, 4] : List (ZMod 8)).formPerm

/-- Third cycle `(0, 6, 4, 1, 7, 5, 3, 2)` on `ZMod 8`. -/
@[expose] def ex8Perm3 : Equiv.Perm (ZMod 8) :=
  ([0, 6, 4, 1, 7, 5, 3, 2] : List (ZMod 8)).formPerm

theorem ex8Perm1_def :
    ex8Perm1 = ([0, 1, 2, 3, 4, 5, 6, 7] : List (ZMod 8)).formPerm :=
  rfl

theorem ex8Perm2_def :
    ex8Perm2 = ([0, 3, 7, 6, 2, 5, 1, 4] : List (ZMod 8)).formPerm :=
  rfl

theorem ex8Perm3_def :
    ex8Perm3 = ([0, 6, 4, 1, 7, 5, 3, 2] : List (ZMod 8)).formPerm :=
  rfl

/-- The three-element permutation set `{ex8Perm1, ex8Perm2, ex8Perm3}` on `ZMod 8`. -/
@[expose] def ex8ProperSet : Finset (Equiv.Perm (ZMod 8)) :=
  {ex8Perm1, ex8Perm2, ex8Perm3}

theorem ex8ProperSet_def :
    ex8ProperSet = {ex8Perm1, ex8Perm2, ex8Perm3} :=
  rfl

@[simp]
theorem mem_ex8ProperSet {σ : Equiv.Perm (ZMod 8)} :
    σ ∈ ex8ProperSet ↔ σ = ex8Perm1 ∨ σ = ex8Perm2 ∨ σ = ex8Perm3 := by
  simp [ex8ProperSet]

/-- `ex8ProperSet` consists of `3` distinct permutations. -/
theorem card_ex8ProperSet :
    ex8ProperSet.card = 3 := by
  rw [ex8ProperSet_def, Finset.card_insert_of_notMem, Finset.card_pair]
  · decide
  · decide

private lemma setOf_mem_eq_univ_of_toFinset {l : List (ZMod 8)}
    (h : ∀ x : ZMod 8, x ∈ l.toFinset) :
    ({a : ZMod 8 | a ∈ l} : Set (ZMod 8)) = Set.univ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact List.mem_toFinset.mp (h x)

private lemma isCycleOn_ex8Perm1 : ex8Perm1.IsCycleOn Set.univ := by
  have hcyc := List.Nodup.isCycleOn_formPerm
    (by decide : ([0, 1, 2, 3, 4, 5, 6, 7] : List (ZMod 8)).Nodup)
  rwa [setOf_mem_eq_univ_of_toFinset (by decide)] at hcyc

private lemma isCycleOn_ex8Perm2 : ex8Perm2.IsCycleOn Set.univ := by
  have hcyc := List.Nodup.isCycleOn_formPerm
    (by decide : ([0, 3, 7, 6, 2, 5, 1, 4] : List (ZMod 8)).Nodup)
  rwa [setOf_mem_eq_univ_of_toFinset (by decide)] at hcyc

private lemma isCycleOn_ex8Perm3 : ex8Perm3.IsCycleOn Set.univ := by
  have hcyc := List.Nodup.isCycleOn_formPerm
    (by decide : ([0, 6, 4, 1, 7, 5, 3, 2] : List (ZMod 8)).Nodup)
  rwa [setOf_mem_eq_univ_of_toFinset (by decide)] at hcyc

private lemma ex8_two_step_disjoint {σ π : Equiv.Perm (ZMod 8)}
    (h : ∀ u : ZMod 8, ¬ (σ u = π u ∨ σ u = π (π u) ∨ σ (σ u) = π u ∨ σ (σ u) = π (π u)))
    (u : ZMod 8)
    (hdisj : σ u = π u ∨ σ u = π (π u) ∨ σ (σ u) = π u ∨ σ (σ u) = π (π u)) :
    σ = π :=
  False.elim (h u hdisj)

/-- `ex8ProperSet` is an `(8, 2)`-proper set. -/
theorem isProperSet_ex8ProperSet :
    IsProperSet 8 2 ex8ProperSet := by
  rw [isProperSet_def]
  refine ⟨by decide, fun σ hσ ↦ ?_,
    fun u v σ hσ π hπ ⟨β₁, hβ₁1, hβ₁l, hσv⟩ ⟨β₂, hβ₂1, hβ₂l, hπv⟩ ↦ ?_⟩
  · rcases mem_ex8ProperSet.mp hσ with rfl | rfl | rfl
    · exact isCycleOn_ex8Perm1
    · exact isCycleOn_ex8Perm2
    · exact isCycleOn_ex8Perm3
  · have hσ' : σ u = v ∨ σ (σ u) = v := by
      have : β₁ = 1 ∨ β₁ = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inl (pow_one σ ▸ hσv)
      · exact Or.inr (by simpa [sq] using hσv)
    have hπ' : π u = v ∨ π (π u) = v := by
      have : β₂ = 1 ∨ β₂ = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inl (pow_one π ▸ hπv)
      · exact Or.inr (by simpa [sq] using hπv)
    have hdisj : σ u = π u ∨ σ u = π (π u) ∨ σ (σ u) = π u ∨ σ (σ u) = π (π u) := by
      rcases hσ' with h1 | h1 <;> rcases hπ' with h2 | h2
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr (Or.inl (h1.trans h2.symm))
      · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
      · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
    rcases mem_ex8ProperSet.mp hσ with rfl | rfl | rfl <;>
      rcases mem_ex8ProperSet.mp hπ with rfl | rfl | rfl
    · rfl
    · exact ex8_two_step_disjoint (by decide) u hdisj
    · exact ex8_two_step_disjoint (by decide) u hdisj
    · exact ex8_two_step_disjoint (by decide) u hdisj
    · rfl
    · exact ex8_two_step_disjoint (by decide) u hdisj
    · exact ex8_two_step_disjoint (by decide) u hdisj
    · exact ex8_two_step_disjoint (by decide) u hdisj
    · rfl

/-- `ex8ProperSet` is quasiperfect for `(q, l) = (8, 2)`. -/
theorem isQuasiperfect_ex8ProperSet :
    IsQuasiperfect 8 2 ex8ProperSet := by
  rw [isQuasiperfect_def]
  exact ⟨isProperSet_ex8ProperSet, by rw [card_ex8ProperSet]⟩

/-- No `(8, 2)`-proper set contains more than `3` permutations. -/
theorem card_le_three_of_isProperSet_eight_two (P : Finset (Equiv.Perm (ZMod 8)))
    (hP : IsProperSet 8 2 P) :
    P.card ≤ 3 :=
  card_le_of_isProperSet hP (by decide : 1 ≤ 2)

/-- Transition step counts from `u = 4` to `v = 7` for the three permutations in `ex8ProperSet`:
`3` steps for `ex8Perm1` and `ex8Perm2`, and `2` steps (shortest path) for `ex8Perm3`. -/
theorem ex8_transition_four_seven :
    (ex8Perm1 ^ 3) 4 = 7 ∧ (ex8Perm2 ^ 3) 4 = 7 ∧ (ex8Perm3 ^ 2) 4 = 7 := by
  decide

/-! ### Errata Counterexample for Single-Step-Count Properness -/

/-- The three-element set `{arithPerm 7 1, arithPerm 7 2, arithPerm 7 3}` on `ZMod 7`,
witnessing that `IsSameStepProperSet 7 3` allows cardinality `3 > (7 - 1) / 3 = 2`. -/
@[expose] def errata73Set : Finset (Equiv.Perm (ZMod 7)) :=
  {arithPerm 7 1, arithPerm 7 2, arithPerm 7 3}

theorem errata73Set_def :
    errata73Set = {arithPerm 7 1, arithPerm 7 2, arithPerm 7 3} :=
  rfl

@[simp]
theorem mem_errata73Set {σ : Equiv.Perm (ZMod 7)} :
    σ ∈ errata73Set ↔ σ = arithPerm 7 1 ∨ σ = arithPerm 7 2 ∨ σ = arithPerm 7 3 := by
  simp [errata73Set]

/-- `errata73Set` has cardinality `3`. -/
theorem card_errata73Set :
    errata73Set.card = 3 := by
  decide

private lemma errata73_same_step_arith :
    ∀ u v : ZMod 7, ∀ β ∈ (Finset.Icc 1 3 : Finset ℕ),
      ∀ Δ₁ ∈ ({1, 2, 3} : Finset (ZMod 7)), ∀ Δ₂ ∈ ({1, 2, 3} : Finset (ZMod 7)),
        u + (β : ZMod 7) * Δ₁ = v → u + (β : ZMod 7) * Δ₂ = v → Δ₁ = Δ₂ := by
  decide

/-- `errata73Set` satisfies the literal single-`β` condition `IsSameStepProperSet 7 3`. -/
theorem isSameStepProperSet_errata73Set :
    IsSameStepProperSet 7 3 errata73Set := by
  rw [isSameStepProperSet_def]
  refine ⟨by decide, fun σ hσ ↦ ?_, fun u v β hβ1 hβ3 σ hσ π hπ hσv hπv ↦ ?_⟩
  · rcases mem_errata73Set.mp hσ with rfl | rfl | rfl
    · exact isCycleOn_arithPerm_of_coprime (by decide)
    · exact isCycleOn_arithPerm_of_coprime (by decide)
    · exact isCycleOn_arithPerm_of_coprime (by decide)
  · have hβ : β ∈ (Finset.Icc 1 3 : Finset ℕ) := Finset.mem_Icc.mpr ⟨hβ1, hβ3⟩
    rcases mem_errata73Set.mp hσ with rfl | rfl | rfl <;>
      rcases mem_errata73Set.mp hπ with rfl | rfl | rfl
    all_goals rw [arithPerm_pow_apply] at hσv hπv
    all_goals
      exact congrArg (arithPerm 7)
        (errata73_same_step_arith u v β hβ _ (by decide) _ (by decide) hσv hπv)

/-- `errata73Set` is not `(7, 3)`-proper, because `3 > (7 - 1) / 3 = 2`. -/
theorem not_isProperSet_errata73Set :
    ¬ IsProperSet 7 3 errata73Set := by
  intro hP
  have hle : errata73Set.card ≤ (7 - 1) / 3 := card_le_of_isProperSet hP (by decide : 1 ≤ 3)
  rw [card_errata73Set] at hle
  omega

end Papers.arxiv_2204_00301
