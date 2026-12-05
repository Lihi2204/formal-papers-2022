module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "Bijective Approaches for
   Schmidt-Type Theorems", arXiv:2207.14586, https://arxiv.org/abs/2207.14586. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14586.MorkBessenrodt

/-!
# Mork's Modulo-4 Sum Identities via Durfee Square Decomposition

Formalization of the bivariate generating function identities for strict partitions with parts
summed at indices $i \equiv 1 \pmod{4}$ and length restricted modulo $4$ (Theorem 1.5 of Hunter
Waldron, *Bijective Approaches for Schmidt-Type Theorems*, `arXiv:2207.14586v1`), proved via Mork's
bijection and Durfee square / Frobenius hook decomposition under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.14586».schmidtWeight_four_one_morkMap`,
  `Papers.«arxiv-2207.14586».morkEvenDurfeeEquiv`,
  `Papers.«arxiv-2207.14586».morkOddDurfeeEquiv`: transport of `(4, 1)`-Schmidt weight to
  every-other diagonal hook lengths and equivalences between even/odd Durfee-length diagrams and
  strict partitions with length congruent to `0, 3` or `1, 2` modulo `4`.
- `Papers.«arxiv-2207.14586».durfeeLen_eq_durfee`,
  `Papers.«arxiv-2207.14586».hookLength_zero_eq_durfeeRightArm_add_durfeeBottomLeg`,
  `Papers.«arxiv-2207.14586».sum_even_diag_hookLength_eq_durfeeRightArm_add_durfeeBottomLeg`:
  bridge to `YoungDiagram.durfee` / `YoungDiagram.durfeeDecompEquiv`, together with principal-hook
  and alternating diagonal hook-sum identities in terms of `durfeeRightArm.transpose` and
  `durfeeBottomLeg.transpose`.
- `Papers.«arxiv-2207.14586».tsum_colLen_le_two_mul_schmidtWeight`,
  `Papers.«arxiv-2207.14586».tsum_durfeeLen_eq`: bounded-row `(2, 1)`-Schmidt generating function
  and fixed-Durfee-length generating function slice.
- `Papers.«arxiv-2207.14586».mork_sum_identity_1`,
  `Papers.«arxiv-2207.14586».mork_sum_identity_2`,
  `Papers.«arxiv-2207.14586».mork_sum_identity_1_field`,
  `Papers.«arxiv-2207.14586».mork_sum_identity_2_field`: Mork's modulo-`4` sum identities over
  commutative topological rings and fields.

## Source correspondence

- `arXiv:2207.14586v1`, Section 1 (`Introduction`, Theorem 1.5, `\label{theorem:mork_sum_identity}`,
  `\label{theorem:mork_sum_identity_1}`, `\label{theorem:mork_sum_identity_2}`) & Section 3
  (`Mork's bijection`, Proof of Theorem 1.5): Durfee-parity transport across Mork's bijection,
  triangular-number Durfee hook contribution, and bounded-row generating function factorization.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset

/-! ### Transport of `(4, 1)`-Schmidt Weight and Length Modulo `4` Across Mork's Bijection -/

section MorkTransport

open _root_.YoungDiagram

/-- Under Mork's map, the `(4, 1)`-Schmidt weight `λ₁ + λ₅ + λ₉ + ⋯` equals the sum of every other
diagonal hook length `h₁^μ + h₃^μ + h₅^μ + ⋯`. -/
theorem schmidtWeight_four_one_morkMap (μ : _root_.YoungDiagram) :
    YoungDiagram.schmidtWeight 4 1 (morkMap μ) =
      ∑ k ∈ Finset.range ((μ.durfeeLen + 1) / 2), μ.hookLength (2 * k, 2 * k) := by
  have hcol : (morkMap μ).colLen 0 ≤ (μ.durfeeLen + 1) / 2 * 4 + (1 - 1) := by
    have := colLen_zero_morkMap_le μ; omega
  rw [YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) (morkMap μ) hcol]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : 2 * k < μ.durfeeLen := by rw [Finset.mem_range] at hk; omega
  have hmem : (2 * k, 2 * k) ∈ μ := diag_mem_iff_lt_durfeeLen.mpr hk_lt
  rw [rowLen_morkMap, show k * 4 + (1 - 1) = 2 * (2 * k) from by omega, morkRowLen_two_mul,
    ite_eq_left_iff.mpr fun h ↦ absurd hmem h]

/-- When `μ` has positive Durfee length, the largest part of `morkMap μ` is the principal diagonal
hook length `μ.hookLength (0, 0)`. -/
theorem rowLen_zero_morkMap_of_durfeeLen_pos {μ : _root_.YoungDiagram} (hd : 0 < μ.durfeeLen) :
    (morkMap μ).rowLen 0 = μ.hookLength (0, 0) := by
  have hmem : (0, 0) ∈ μ := diag_mem_iff_lt_durfeeLen.mpr hd
  rw [rowLen_morkMap, morkRowLen_zero, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]

/-- Restriction of Mork's bijection to Young diagrams of even Durfee length, corresponding to strict
partitions whose length is congruent to `0` or `3` modulo `4`. -/
def morkEvenDurfeeEquiv :
    { μ : _root_.YoungDiagram // Even μ.durfeeLen } ≃
      { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 0 ∨ lam.colLen 0 % 4 = 3) } where
  toFun μ := ⟨morkMap μ.1, isStrictPartition_morkMap μ.1,
    (colLen_zero_morkMap_mod_four_zero_or_three_iff μ.1).mpr μ.2⟩
  invFun lam := ⟨morkInv lam.1, (colLen_zero_morkMap_mod_four_zero_or_three_iff _).mp
    (by rw [morkMap_morkInv lam.2.1]; exact lam.2.2)⟩
  left_inv μ := Subtype.ext (morkInv_morkMap μ.1)
  right_inv lam := Subtype.ext (morkMap_morkInv lam.2.1)

@[simp] theorem morkEvenDurfeeEquiv_apply_coe
    (μ : { μ : _root_.YoungDiagram // Even μ.durfeeLen }) :
    (morkEvenDurfeeEquiv μ).1 = morkMap μ.1 := rfl

@[simp] theorem morkEvenDurfeeEquiv_symm_apply_coe
    (lam : { lam : _root_.YoungDiagram //
      lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 0 ∨ lam.colLen 0 % 4 = 3) }) :
    (morkEvenDurfeeEquiv.symm lam).1 = morkInv lam.1 := rfl

/-- Restriction of Mork's bijection to Young diagrams of odd Durfee length, corresponding to strict
partitions whose length is congruent to `1` or `2` modulo `4`. -/
def morkOddDurfeeEquiv :
    { μ : _root_.YoungDiagram // Odd μ.durfeeLen } ≃
      { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 1 ∨ lam.colLen 0 % 4 = 2) } where
  toFun μ := ⟨morkMap μ.1, isStrictPartition_morkMap μ.1,
    (colLen_zero_morkMap_mod_four_one_or_two_iff μ.1).mpr μ.2⟩
  invFun lam := ⟨morkInv lam.1, (colLen_zero_morkMap_mod_four_one_or_two_iff _).mp
    (by rw [morkMap_morkInv lam.2.1]; exact lam.2.2)⟩
  left_inv μ := Subtype.ext (morkInv_morkMap μ.1)
  right_inv lam := Subtype.ext (morkMap_morkInv lam.2.1)

@[simp] theorem morkOddDurfeeEquiv_apply_coe
    (μ : { μ : _root_.YoungDiagram // Odd μ.durfeeLen }) :
    (morkOddDurfeeEquiv μ).1 = morkMap μ.1 := rfl

@[simp] theorem morkOddDurfeeEquiv_symm_apply_coe
    (lam : { lam : _root_.YoungDiagram //
      lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 1 ∨ lam.colLen 0 % 4 = 2) }) :
    (morkOddDurfeeEquiv.symm lam).1 = morkInv lam.1 := rfl

end MorkTransport

/-! ### Durfee Square Hook-Length Decomposition -/

section DurfeeHooks

open _root_.YoungDiagram

/-- `μ.durfeeLen` agrees with `μ.durfee`. -/
theorem durfeeLen_eq_durfee (μ : _root_.YoungDiagram) : μ.durfeeLen = μ.durfee :=
  eq_of_forall_lt_iff fun k ↦ by rw [← diag_mem_iff_lt_durfeeLen, lt_durfee_iff]

private lemma rowLen_transpose_durfeeRightArm (μ : _root_.YoungDiagram) (i : ℕ) :
    μ.durfeeRightArm.transpose.rowLen i = if i < μ.durfee then μ.rowLen i - μ.durfee else 0 :=
  eq_of_forall_lt_iff fun j ↦ by
    rw [← mem_iff_lt_rowLen, mem_transpose, mem_durfeeRightArm]
    change (i, μ.durfee + j) ∈ μ ↔ _
    rw [mem_iff_lt_rowLen]
    split_ifs with hi
    · omega
    · simp only [Nat.not_lt_zero, iff_false, not_lt]; by_contra! hlt
      exact absurd (lt_durfee_iff.mpr (μ.up_left_mem (not_lt.mp hi) (Nat.le_add_right _ _)
        (mem_iff_lt_rowLen.mpr hlt))) (lt_irrefl _)

private lemma rowLen_transpose_durfeeBottomLeg (μ : _root_.YoungDiagram) (j : ℕ) :
    μ.durfeeBottomLeg.transpose.rowLen j = if j < μ.durfee then μ.colLen j - μ.durfee else 0 :=
  eq_of_forall_lt_iff fun i ↦ by
    rw [← mem_iff_lt_rowLen, mem_transpose, mem_durfeeBottomLeg]
    change (μ.durfee + i, j) ∈ μ ↔ _
    rw [mem_iff_lt_colLen]
    split_ifs with hj
    · omega
    · simp only [Nat.not_lt_zero, iff_false, not_lt]; by_contra! hlt
      exact absurd (lt_durfee_iff.mpr (μ.up_left_mem (Nat.le_add_right _ _) (not_lt.mp hj)
        (mem_iff_lt_colLen.mpr hlt))) (lt_irrefl _)

private lemma durfee_le_rowLen_of_lt {μ : _root_.YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.durfee ≤ μ.rowLen i := by
  have hmem : (μ.durfee - 1, μ.durfee - 1) ∈ μ := lt_durfee_iff.mp (by omega)
  have hmem' : (i, μ.durfee - 1) ∈ μ := μ.up_left_mem (by omega) le_rfl hmem
  have := mem_iff_lt_rowLen.mp hmem'
  omega

private lemma durfee_le_colLen_of_lt {μ : _root_.YoungDiagram} {j : ℕ} (hj : j < μ.durfee) :
    μ.durfee ≤ μ.colLen j := by
  have hmem : (μ.durfee - 1, μ.durfee - 1) ∈ μ := lt_durfee_iff.mp (by omega)
  have hmem' : (μ.durfee - 1, j) ∈ μ := μ.up_left_mem le_rfl (by omega) hmem
  have := mem_iff_lt_colLen.mp hmem'
  omega

/-- Diagonal hook length `(i, i)` (`i < μ.durfee`) decomposed into its Durfee-square contribution
`2 * μ.durfee - 1 - 2 * i` plus row `i` of `μ.durfeeRightArm.transpose` and
`μ.durfeeBottomLeg.transpose`. -/
theorem hookLength_diag_eq_durfeeRightArm_add_durfeeBottomLeg {μ : _root_.YoungDiagram} {i : ℕ}
    (hi : i < μ.durfee) :
    μ.hookLength (i, i) =
      (2 * μ.durfee - 1 - 2 * i) + μ.durfeeRightArm.transpose.rowLen i +
        μ.durfeeBottomLeg.transpose.rowLen i := by
  have hr := durfee_le_rowLen_of_lt hi
  have hc := durfee_le_colLen_of_lt hi
  rw [rowLen_transpose_durfeeRightArm, rowLen_transpose_durfeeBottomLeg,
    ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  simp only [hookLength_def, armLength_def, legLength_def]
  omega

/-- Principal diagonal hook length `(0, 0)` when `1 ≤ μ.durfee` in terms of
`μ.durfeeRightArm.transpose` and `μ.durfeeBottomLeg.transpose`. -/
theorem hookLength_zero_eq_durfeeRightArm_add_durfeeBottomLeg {μ : _root_.YoungDiagram}
    (hd : 1 ≤ μ.durfee) :
    μ.hookLength (0, 0) =
      (2 * μ.durfee - 1) + μ.durfeeRightArm.transpose.rowLen 0 +
        μ.durfeeBottomLeg.transpose.rowLen 0 := by
  simpa using hookLength_diag_eq_durfeeRightArm_add_durfeeBottomLeg
    (μ := μ) (by omega : 0 < μ.durfee)

/-- The alternating diagonal hooks inside a `d × d` Durfee square contain `(d + 1).choose 2` cells
in total. -/
theorem sum_durfee_odd_hooks (d : ℕ) :
    (∑ k ∈ Finset.range ((d + 1) / 2), (2 * d - 1 - 4 * k)) = (d + 1).choose 2 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d with
    | 0 => simp
    | 1 => simp
    | d + 2 =>
      have hdiv : (d + 2 + 1) / 2 = (d + 1) / 2 + 1 := by omega
      rw [hdiv, Finset.sum_range_succ']
      have hcongr : (∑ k ∈ Finset.range ((d + 1) / 2), (2 * (d + 2) - 1 - 4 * (k + 1))) =
          ∑ k ∈ Finset.range ((d + 1) / 2), (2 * d - 1 - 4 * k) :=
        Finset.sum_congr rfl fun k _ ↦ by omega
      rw [hcongr, ih d (by omega)]
      simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
      omega

/-- Alternating diagonal hook-length sum decomposed into `(μ.durfee + 1).choose 2` plus the
`(2, 1)`-Schmidt weights of `μ.durfeeRightArm.transpose` and `μ.durfeeBottomLeg.transpose`. -/
theorem sum_even_diag_hookLength_eq_durfeeRightArm_add_durfeeBottomLeg (μ : _root_.YoungDiagram) :
    (∑ k ∈ Finset.range ((μ.durfee + 1) / 2), μ.hookLength (2 * k, 2 * k)) =
      (μ.durfee + 1).choose 2 + YoungDiagram.schmidtWeight 2 1 μ.durfeeRightArm.transpose +
        YoungDiagram.schmidtWeight 2 1 μ.durfeeBottomLeg.transpose := by
  let d := μ.durfee
  let α := μ.durfeeRightArm.transpose
  let β := μ.durfeeBottomLeg.transpose
  have hterm : ∀ k ∈ Finset.range ((d + 1) / 2),
      μ.hookLength (2 * k, 2 * k) =
        (2 * d - 1 - 4 * k) + α.rowLen (2 * k) + β.rowLen (2 * k) := fun k hk ↦ by
    have hk_lt : 2 * k < μ.durfee := by rw [Finset.mem_range] at hk; dsimp [d] at hk; omega
    have heq := hookLength_diag_eq_durfeeRightArm_add_durfeeBottomLeg hk_lt
    dsimp only [d, α, β] at heq ⊢
    omega
  have hα_col : α.colLen 0 ≤ (d + 1) / 2 * 2 + (1 - 1) := by
    have : α.colLen 0 ≤ d := by simpa [α, d] using μ.durfeeRightArm_rowLen_zero_le
    omega
  have hβ_col : β.colLen 0 ≤ (d + 1) / 2 * 2 + (1 - 1) := by
    have : β.colLen 0 ≤ d := by simpa [β, d] using μ.durfeeBottomLeg_rowLen_zero_le
    omega
  have hα_sum : (∑ k ∈ Finset.range ((d + 1) / 2), α.rowLen (2 * k)) =
      ∑ k ∈ Finset.range ((d + 1) / 2), α.rowLen (k * 2 + (1 - 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [show 2 * k = k * 2 + (1 - 1) from by omega]
  have hβ_sum : (∑ k ∈ Finset.range ((d + 1) / 2), β.rowLen (2 * k)) =
      ∑ k ∈ Finset.range ((d + 1) / 2), β.rowLen (k * 2 + (1 - 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [show 2 * k = k * 2 + (1 - 1) from by omega]
  change (∑ k ∈ Finset.range ((d + 1) / 2), μ.hookLength (2 * k, 2 * k)) =
    (d + 1).choose 2 + YoungDiagram.schmidtWeight 2 1 α + YoungDiagram.schmidtWeight 2 1 β
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_durfee_odd_hooks d, hα_sum, hβ_sum,
    ← YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) α hα_col,
    ← YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) β hβ_col]

private def transposeRowLeColLeEquiv (d : ℕ) :
    { α : _root_.YoungDiagram // α.rowLen 0 ≤ d } ≃
      { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ d } where
  toFun α := ⟨α.1.transpose, by simpa using α.2⟩
  invFun ρ := ⟨ρ.1.transpose, by simpa using ρ.2⟩
  left_inv α := Subtype.ext α.1.transpose_transpose
  right_inv ρ := Subtype.ext ρ.1.transpose_transpose

private def durfeeLenColLeEquiv (d : ℕ) :
    { μ : _root_.YoungDiagram // μ.durfeeLen = d } ≃
      { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ d } ×
        { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ d } :=
  ((Equiv.subtypeEquivRight fun μ : _root_.YoungDiagram ↦
      by rw [durfeeLen_eq_durfee]).trans (durfeeDecompEquiv d)).trans
    (Equiv.prodCongr (transposeRowLeColLeEquiv d) (transposeRowLeColLeEquiv d))

private lemma durfeeLenColLeEquiv_fst_coe (d : ℕ)
    (μ : { μ : _root_.YoungDiagram // μ.durfeeLen = d }) :
    (durfeeLenColLeEquiv d μ).1.1 = μ.1.durfeeRightArm.transpose := rfl

private lemma durfeeLenColLeEquiv_snd_coe (d : ℕ)
    (μ : { μ : _root_.YoungDiagram // μ.durfeeLen = d }) :
    (durfeeLenColLeEquiv d μ).2.1 = μ.1.durfeeBottomLeg.transpose := rfl

end DurfeeHooks

/-! ### Generating Function Evaluation and Modulo-`4` Sum Identities -/

section MorkSumIdentities

open _root_.YoungDiagram
open _root_.MvPowerSeries WithPiTopology

private lemma constantCoeff_qPochhammer_X_mul_X {R : Type*} [CommRing R] (n : ℕ) :
    constantCoeff
      (QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 2) R) * X 0) (X 1) n) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun k _ ↦ by simp

/-- Inverse form of `MvPowerSeries.hasSum_colLen_le_schmidtWeight_mul_qPochhammer` in
`MvPowerSeries (Fin 2) R`. -/
theorem tsum_colLen_le_schmidtWeight_eq_invOfUnit {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] (m : ℕ) :
    (∑' ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ m },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ρ.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 2 1 ρ.1) =
      invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) ((m + 1) / 2)) 1 *
        invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) (m / 2)) 1 := by
  let S : _root_.MvPowerSeries (Fin 2) R :=
    ∑' ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ m },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ρ.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 2 1 ρ.1
  let P₁ := QAnalogue.qPochhammer ((X 1 : _root_.MvPowerSeries (Fin 2) R) * X 0) (X 1) ((m + 1) / 2)
  let P₂ := QAnalogue.qPochhammer ((X 1 : _root_.MvPowerSeries (Fin 2) R) * X 0) (X 1) (m / 2)
  have hmul : S * P₁ * P₂ = 1 := MvPowerSeries.hasSum_colLen_le_schmidtWeight_mul_qPochhammer m
  have hP₁ : P₁ * invOfUnit P₁ 1 = 1 :=
    _root_.MvPowerSeries.mul_invOfUnit P₁ 1 (constantCoeff_qPochhammer_X_mul_X _)
  have hP₂ : P₂ * invOfUnit P₂ 1 = 1 :=
    _root_.MvPowerSeries.mul_invOfUnit P₂ 1 (constantCoeff_qPochhammer_X_mul_X _)
  change S = invOfUnit P₁ 1 * invOfUnit P₂ 1
  calc S = S * (P₁ * invOfUnit P₁ 1) * (P₂ * invOfUnit P₂ 1) := by rw [hP₁, hP₂, mul_one, mul_one]
    _ = (S * P₁ * P₂) * (invOfUnit P₁ 1 * invOfUnit P₂ 1) := by ring
    _ = invOfUnit P₁ 1 * invOfUnit P₂ 1 := by rw [hmul, one_mul]

/-- Bounded-row `(2, 1)`-Schmidt generating function for even row bound `2 * n`:
`∑_{ℓ(ρ) ≤ 2n} z^{ρ₁} q^{ρ₁ + ρ₃ + ⋯} = 1 / (qz; q)_n²`. -/
theorem tsum_colLen_le_two_mul_schmidtWeight {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] (n : ℕ) :
    (∑' ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ 2 * n },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ρ.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 2 1 ρ.1) =
      invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) n) 1 ^ 2 := by
  rw [tsum_colLen_le_schmidtWeight_eq_invOfUnit (2 * n),
    show (2 * n + 1) / 2 = n from by omega, show 2 * n / 2 = n from by omega, sq]

/-- Bounded-row `(2, 1)`-Schmidt generating function for odd row bound `2 * n + 1`:
`∑_{ℓ(ρ) ≤ 2n + 1} z^{ρ₁} q^{ρ₁ + ρ₃ + ⋯} = 1 / ((qz; q)_{n+1} (qz; q)_n)`. -/
theorem tsum_colLen_le_two_mul_add_one_schmidtWeight {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] (n : ℕ) :
    (∑' ρ : { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ 2 * n + 1 },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ρ.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 2 1 ρ.1) =
      invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) (n + 1)) 1 *
        invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) n) 1 := by
  rw [tsum_colLen_le_schmidtWeight_eq_invOfUnit (2 * n + 1),
    show (2 * n + 1 + 1) / 2 = n + 1 from by omega, show (2 * n + 1) / 2 = n from by omega]

private lemma summable_rowLen_schmidtWeight_subtype {R : Type*} [CommRing R] [TopologicalSpace R]
    {t : ℕ} (ht : 1 ≤ t) (P : _root_.YoungDiagram → Prop) :
    Summable fun lam : { lam : _root_.YoungDiagram // P lam } ↦
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight t 1 lam.1 := by
  let e : { lam : _root_.YoungDiagram // P lam } → Fin 2 →₀ ℕ := fun lam ↦
    Finsupp.single 0 (lam.1.rowLen 0) + Finsupp.single 1 (YoungDiagram.schmidtWeight t 1 lam.1)
  have hfin : ∀ d : Fin 2 →₀ ℕ,
      Finite { lam : { lam : _root_.YoungDiagram // P lam } // e lam = d } := fun d ↦ by
    have := YoungDiagram.finite_rowLen_zero_and_schmidtWeight ht le_rfl (d 0) (d 1)
    refine Finite.of_injective
      (fun x ↦ (⟨x.1.1, ?_, ?_⟩ :
        { μ : _root_.YoungDiagram // μ.rowLen 0 = d 0 ∧ YoungDiagram.schmidtWeight t 1 μ = d 1 }))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) h)))
    · have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) x.2
      dsimp only [e] at h0
      rw [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide), add_zero] at h0
      exact h0
    · have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2
      dsimp only [e] at h1
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide),
        Finsupp.single_eq_same, zero_add] at h1
      exact h1
  exact (MvPowerSeries.summable_monomial_of_finite_fiber hfin (fun _ ↦ (1 : R))).congr fun lam ↦ by
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]

private lemma summable_mork_four_one_subtype {R : Type*} [CommRing R] [TopologicalSpace R]
    (P : _root_.YoungDiagram → Prop) :
    Summable fun μ : { μ : _root_.YoungDiagram // P μ } ↦
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (morkMap μ.1).rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 4 1 (morkMap μ.1) := by
  let e : { μ : _root_.YoungDiagram // P μ } → Fin 2 →₀ ℕ := fun μ ↦
    Finsupp.single 0 ((morkMap μ.1).rowLen 0) +
      Finsupp.single 1 (YoungDiagram.schmidtWeight 4 1 (morkMap μ.1))
  have hfin : ∀ d : Fin 2 →₀ ℕ,
      Finite { μ : { μ : _root_.YoungDiagram // P μ } // e μ = d } := fun d ↦ by
    have := YoungDiagram.finite_rowLen_zero_and_schmidtWeight (by decide : 1 ≤ 4) le_rfl (d 0) (d 1)
    refine Finite.of_injective
      (fun x ↦ (⟨morkMap x.1.1, ?_, ?_⟩ :
        { lam : _root_.YoungDiagram //
          lam.rowLen 0 = d 0 ∧ YoungDiagram.schmidtWeight 4 1 lam = d 1 }))
      (fun x y h ↦ Subtype.ext (Subtype.ext <| by
        have hm : morkMap x.1.1 = morkMap y.1.1 := congrArg (fun z ↦ z.1) h
        have := congrArg morkInv hm
        rwa [morkInv_morkMap, morkInv_morkMap] at this))
    · have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) x.2
      dsimp only [e] at h0
      rw [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide), add_zero] at h0
      exact h0
    · have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2
      dsimp only [e] at h1
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide),
        Finsupp.single_eq_same, zero_add] at h1
      exact h1
  exact (MvPowerSeries.summable_monomial_of_finite_fiber hfin (fun _ ↦ (1 : R))).congr fun μ ↦ by
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]

private lemma card_le_two_mul_schmidtWeight_two_one (ρ : _root_.YoungDiagram) :
    ρ.card ≤ 2 * YoungDiagram.schmidtWeight 2 1 ρ := by
  let K := ρ.colLen 0
  have hK : ρ.colLen 0 ≤ K * 2 + (1 - 1) := by dsimp only [K]; omega
  rw [card_eq_sum_range_rowLen ρ (by dsimp only [K]; omega : ρ.colLen 0 ≤ K * 2),
    YoungDiagram.schmidtWeight_eq_sum_range_of_le (by decide) ρ hK, Finset.mul_sum]
  clear hK; generalize K = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Finset.sum_range_succ]
    have hanti := ρ.rowLen_anti (m * 2) (m * 2 + 1) (by omega)
    simp only [Nat.sub_self, add_zero] at ih ⊢
    omega

private lemma tsum_prod_sq_of_summable {α R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {g : α → _root_.MvPowerSeries (Fin 2) R}
    (hg : Summable g) (hprod : Summable fun p : α × α ↦ g p.1 * g p.2) :
    (∑' p : α × α, g p.1 * g p.2) = (∑' a : α, g a) ^ 2 := by
  let sigEquiv := Equiv.sigmaEquivProd α α
  have hsig : Summable (fun s : Σ _ : α, α ↦ g s.1 * g s.2) :=
    sigEquiv.summable_iff.mpr hprod
  have hfib : ∀ a : α, Summable (fun b : α ↦ g a * g b) := fun a ↦ hg.mul_left (g a)
  rw [← sigEquiv.tsum_eq,
    show (fun s : Σ _ : α, α ↦ g (sigEquiv s).1 * g (sigEquiv s).2) =
      (fun s : Σ _ : α, α ↦ g s.1 * g s.2) from rfl,
    Summable.tsum_sigma' hfib hsig]
  have hinner : ∀ a : α, (∑' b : α, g a * g b) = (∑' b : α, g b) * g a := fun a ↦ by
    rw [hg.tsum_mul_left (g a), mul_comm]
  rw [tsum_congr hinner, hg.tsum_mul_left (∑' b : α, g b), sq]

/-- Generating function over Young diagrams of fixed positive Durfee length `d`:
`∑_{durfeeLen(μ) = d} z^{h₁^μ} q^{h₁^μ + h₃^μ + ⋯} =
  q^{(d + 1).choose 2} z^{2d - 1} / ((qz; q)_{⌊(d+1)/2⌋}² (qz; q)_{⌊d/2⌋}²)`. -/
theorem tsum_durfeeLen_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {d : ℕ} (hd : 1 ≤ d) :
    (∑' μ : { μ : _root_.YoungDiagram // μ.durfeeLen = d },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (morkMap μ.1).rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^
          YoungDiagram.schmidtWeight 4 1 (morkMap μ.1)) =
      (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ ((d + 1).choose 2) * (X 0) ^ (2 * d - 1) *
        (invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) ((d + 1) / 2)) 1 *
          invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) (d / 2)) 1) ^ 2 := by
  let z : _root_.MvPowerSeries (Fin 2) R := X 0
  let q : _root_.MvPowerSeries (Fin 2) R := X 1
  let A := { ρ : _root_.YoungDiagram // ρ.colLen 0 ≤ d }
  let g : A → _root_.MvPowerSeries (Fin 2) R := fun ρ ↦
    z ^ ρ.1.rowLen 0 * q ^ YoungDiagram.schmidtWeight 2 1 ρ.1
  let c : _root_.MvPowerSeries (Fin 2) R := q ^ ((d + 1).choose 2) * z ^ (2 * d - 1)
  have hterm : ∀ μ : { μ : _root_.YoungDiagram // μ.durfeeLen = d },
      z ^ (morkMap μ.1).rowLen 0 * q ^ YoungDiagram.schmidtWeight 4 1 (morkMap μ.1) =
        c * (g (durfeeLenColLeEquiv d μ).1 * g (durfeeLenColLeEquiv d μ).2) := by
    rintro ⟨μ, hμ⟩
    have hdur : μ.durfeeLen = μ.durfee := durfeeLen_eq_durfee μ
    have hd_pos : 0 < μ.durfeeLen := by omega
    have hd_dur : 1 ≤ μ.durfee := by omega
    rw [rowLen_zero_morkMap_of_durfeeLen_pos hd_pos, schmidtWeight_four_one_morkMap,
      hookLength_zero_eq_durfeeRightArm_add_durfeeBottomLeg hd_dur,
      show μ.durfeeLen = μ.durfee from hdur,
      sum_even_diag_hookLength_eq_durfeeRightArm_add_durfeeBottomLeg μ, ← hdur, hμ]
    dsimp only [c, g, z, q]
    rw [durfeeLenColLeEquiv_fst_coe, durfeeLenColLeEquiv_snd_coe]
    simp only [pow_add]
    ring
  have hg_summ : Summable g := summable_rowLen_schmidtWeight_subtype (by decide : 1 ≤ 2) _
  have hprod_summ : Summable fun p : A × A ↦ g p.1 * g p.2 := by
    let e : A × A → Fin 2 →₀ ℕ := fun p ↦
      Finsupp.single 0 (p.1.1.rowLen 0 + p.2.1.rowLen 0) +
        Finsupp.single 1
          (YoungDiagram.schmidtWeight 2 1 p.1.1 + YoungDiagram.schmidtWeight 2 1 p.2.1)
    have hfin : ∀ m : Fin 2 →₀ ℕ, Finite { p : A × A // e p = m } := fun m ↦ by
      let B := { ρ : _root_.YoungDiagram // ρ.card ≤ 2 * m 1 }
      have : Finite B := YoungDiagram.finite_card_le (2 * m 1)
      refine Finite.of_injective (fun x : { p : A × A // e p = m } ↦
        ((⟨x.1.1.1, ?_⟩, ⟨x.1.2.1, ?_⟩) : B × B))
        (fun x y h ↦ Subtype.ext <| Prod.ext
          (Subtype.ext (congrArg (fun z : B × B ↦ z.1.1) h))
          (Subtype.ext (congrArg (fun z : B × B ↦ z.2.1) h)))
      · have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2
        dsimp only [e] at h1
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide),
          Finsupp.single_eq_same, zero_add] at h1
        have := card_le_two_mul_schmidtWeight_two_one x.1.1.1
        omega
      · have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2
        dsimp only [e] at h1
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide),
          Finsupp.single_eq_same, zero_add] at h1
        have := card_le_two_mul_schmidtWeight_two_one x.1.2.1
        omega
    refine (MvPowerSeries.summable_monomial_of_finite_fiber hfin (fun _ ↦ (1 : R))).congr fun p ↦ ?_
    dsimp only [g, z, q]
    rw [X_pow_eq, X_pow_eq, X_pow_eq, X_pow_eq, monomial_mul_monomial, monomial_mul_monomial,
      one_mul, monomial_mul_monomial, one_mul]
    refine congrArg (fun m ↦ monomial m (1 : R)) ?_
    simp only [e, Finsupp.single_add]
    abel
  calc (∑' μ : { μ : _root_.YoungDiagram // μ.durfeeLen = d },
          z ^ (morkMap μ.1).rowLen 0 * q ^ YoungDiagram.schmidtWeight 4 1 (morkMap μ.1))
      = ∑' μ : { μ : _root_.YoungDiagram // μ.durfeeLen = d },
          c * (g (durfeeLenColLeEquiv d μ).1 * g (durfeeLenColLeEquiv d μ).2) := tsum_congr hterm
    _ = ∑' p : A × A, c * (g p.1 * g p.2) := by
          rw [← (durfeeLenColLeEquiv d).symm.tsum_eq]
          exact tsum_congr fun p ↦ by simp
    _ = c * ∑' p : A × A, g p.1 * g p.2 := hprod_summ.tsum_mul_left c
    _ = c * (∑' ρ : A, g ρ) ^ 2 := by rw [tsum_prod_sq_of_summable hg_summ hprod_summ]
    _ = c * (invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) ((d + 1) / 2)) 1 *
          invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) (d / 2)) 1) ^ 2 := by
          rw [tsum_colLen_le_schmidtWeight_eq_invOfUnit d]

private def evenDurfeeSigmaEquiv :
    { μ : _root_.YoungDiagram // Even μ.durfeeLen } ≃
      Σ m : ℕ, { μ : _root_.YoungDiagram // μ.durfeeLen = 2 * m } where
  toFun μ := ⟨μ.1.durfeeLen / 2, ⟨μ.1, by obtain ⟨m, hm⟩ := μ.2; omega⟩⟩
  invFun s := ⟨s.2.1, ⟨s.1, by rw [s.2.2]; ring⟩⟩
  left_inv μ := Subtype.ext rfl
  right_inv s := by
    rcases s with ⟨m, ⟨μ, hμ⟩⟩
    have hm : μ.durfeeLen / 2 = m := by omega
    subst hm; rfl

private def oddDurfeeSigmaEquiv :
    { μ : _root_.YoungDiagram // Odd μ.durfeeLen } ≃
      Σ n : ℕ, { μ : _root_.YoungDiagram // μ.durfeeLen = 2 * n + 1 } where
  toFun μ := ⟨μ.1.durfeeLen / 2, ⟨μ.1, by obtain ⟨n, hn⟩ := μ.2; omega⟩⟩
  invFun s := ⟨s.2.1, ⟨s.1, s.2.2⟩⟩
  left_inv μ := Subtype.ext rfl
  right_inv s := by
    rcases s with ⟨n, ⟨μ, hμ⟩⟩
    have hn : μ.durfeeLen / 2 = n := by omega
    subst hn; rfl

private lemma summable_of_le_order {σ R : Type*} [CommRing R] [TopologicalSpace R]
    {G : ℕ → _root_.MvPowerSeries σ R} (hord : ∀ n : ℕ, (n : ℕ∞) ≤ (G n).order) :
    Summable G := by
  classical
  rw [summable_iff_summable_coeff]; intro d
  refine summable_of_hasFiniteSupport <| (Set.finite_Iio (d.degree + 1)).subset fun n hn ↦ ?_
  rw [Set.mem_Iio]; by_contra! hge
  rw [Function.mem_support] at hn; apply hn
  exact coeff_of_lt_order
    ((ENat.natCast_lt_natCast.mpr (by omega : d.degree < n)).trans_le (hord n))

private lemma le_order_X_zero_pow_mul {R : Type*} [CommRing R] (k : ℕ)
    (a b : _root_.MvPowerSeries (Fin 2) R) :
    (k : ℕ∞) ≤ (a * (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ k * b).order := by
  have hx0 : (1 : ℕ∞) ≤ (X 0 : _root_.MvPowerSeries (Fin 2) R).order :=
    one_le_order_iff_constCoeff_eq_zero.mpr (by simp)
  calc (k : ℕ∞) = k • (1 : ℕ∞) := by simp [nsmul_eq_mul]
    _ ≤ k • (X 0 : _root_.MvPowerSeries (Fin 2) R).order := by gcongr
    _ ≤ ((X 0 : _root_.MvPowerSeries (Fin 2) R) ^ k).order := le_order_pow _
    _ ≤ a.order + ((X 0 : _root_.MvPowerSeries (Fin 2) R) ^ k).order := le_add_self
    _ ≤ (a * (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ k).order := le_order_mul
    _ ≤ (a * (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ k).order + b.order := le_self_add
    _ ≤ (a * (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ k * b).order := le_order_mul

/-- Transport of the strict-partition sum with `ℓ(λ) ≡ 0` or `3 (mod 4)` to the diagonal hook sum
over partitions of even Durfee length. -/
theorem tsum_strict_mod_four_zero_or_three_eq_even_durfee {R : Type*} [CommRing R]
    [TopologicalSpace R] :
    (∑' lam : { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 0 ∨ lam.colLen 0 % 4 = 3) },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 4 1 lam.1) =
      ∑' μ : { μ : _root_.YoungDiagram // Even μ.durfeeLen },
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (morkMap μ.1).rowLen 0 *
          (X 1 : _root_.MvPowerSeries (Fin 2) R) ^
            (∑ k ∈ Finset.range ((μ.1.durfeeLen + 1) / 2), μ.1.hookLength (2 * k, 2 * k)) := by
  rw [← morkEvenDurfeeEquiv.tsum_eq]
  exact tsum_congr fun μ ↦ by rw [morkEvenDurfeeEquiv_apply_coe, schmidtWeight_four_one_morkMap]

/-- Transport of the strict-partition sum with `ℓ(λ) ≡ 1` or `2 (mod 4)` to the diagonal hook sum
over partitions of odd Durfee length. -/
theorem tsum_strict_mod_four_one_or_two_eq_odd_durfee {R : Type*} [CommRing R]
    [TopologicalSpace R] :
    (∑' lam : { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 1 ∨ lam.colLen 0 % 4 = 2) },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 4 1 lam.1) =
      ∑' μ : { μ : _root_.YoungDiagram // Odd μ.durfeeLen },
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ μ.1.hookLength (0, 0) *
          (X 1 : _root_.MvPowerSeries (Fin 2) R) ^
            (∑ k ∈ Finset.range ((μ.1.durfeeLen + 1) / 2), μ.1.hookLength (2 * k, 2 * k)) := by
  rw [← morkOddDurfeeEquiv.tsum_eq]
  refine tsum_congr fun μ ↦ ?_
  have hd_pos : 0 < μ.1.durfeeLen := by obtain ⟨n, hn⟩ := μ.2; omega
  rw [morkOddDurfeeEquiv_apply_coe, rowLen_zero_morkMap_of_durfeeLen_pos hd_pos,
    schmidtWeight_four_one_morkMap]

/-- **Mork's first modulo-`4` sum identity**: generating function for strict partitions of length
congruent to `0` or `3` modulo `4` weighted by `z^{λ₁} q^{λ₁ + λ₅ + λ₉ + ⋯}`. -/
theorem mork_sum_identity_1 {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 0 ∨ lam.colLen 0 % 4 = 3) },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 4 1 lam.1) =
      1 + ∑' n : ℕ,
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ ((2 * (n + 1) + 1).choose 2) *
          (X 0) ^ (4 * (n + 1) - 1) *
          invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) (n + 1)) 1 ^ 4 := by
  let F : _root_.YoungDiagram → _root_.MvPowerSeries (Fin 2) R := fun μ ↦
    (X 0) ^ (morkMap μ).rowLen 0 * (X 1) ^ YoungDiagram.schmidtWeight 4 1 (morkMap μ)
  have hbij : (∑' lam : { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 0 ∨ lam.colLen 0 % 4 = 3) },
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
          (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 4 1 lam.1) =
      ∑' μ : { μ : _root_.YoungDiagram // Even μ.durfeeLen }, F μ.1 := by
    rw [← morkEvenDurfeeEquiv.tsum_eq]; exact tsum_congr fun _ ↦ rfl
  have hsumm_even : Summable (fun μ : { μ : _root_.YoungDiagram // Even μ.durfeeLen } ↦ F μ.1) :=
    summable_mork_four_one_subtype _
  have hsumm_sig : Summable
      (fun s : Σ m : ℕ, { μ : _root_.YoungDiagram // μ.durfeeLen = 2 * m } ↦ F s.2.1) :=
    evenDurfeeSigmaEquiv.symm.summable_iff.mpr hsumm_even
  have hfib : ∀ m : ℕ, Summable
      (fun μ : { μ : _root_.YoungDiagram // μ.durfeeLen = 2 * m } ↦ F μ.1) :=
    fun _ ↦ summable_mork_four_one_subtype _
  let G : ℕ → _root_.MvPowerSeries (Fin 2) R := fun m ↦
    ∑' μ : { μ : _root_.YoungDiagram // μ.durfeeLen = 2 * m }, F μ.1
  have hG0 : G 0 = 1 := by
    dsimp only [G, F]
    rw [tsum_eq_single ⟨⊥, durfeeLen_bot⟩ fun ⟨μ, hμ⟩ hne ↦
      absurd (Subtype.ext (durfeeLen_eq_zero_iff.mp (by simpa using hμ))) hne]
    simp
  have hG_succ : ∀ n : ℕ, G (n + 1) =
      (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ ((2 * (n + 1) + 1).choose 2) *
        (X 0) ^ (4 * (n + 1) - 1) *
        invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) (n + 1)) 1 ^ 4 := fun n ↦ by
    dsimp only [G, F]
    rw [tsum_durfeeLen_eq (by omega : 1 ≤ 2 * (n + 1)),
      show 2 * (2 * (n + 1)) - 1 = 4 * (n + 1) - 1 from by omega,
      show (2 * (n + 1) + 1) / 2 = n + 1 from by omega,
      show 2 * (n + 1) / 2 = n + 1 from by omega]
    ring
  have hG_summ : Summable G := summable_of_le_order fun m ↦ by
    rcases m with _ | n
    · simp
    · rw [hG_succ n]
      exact (Nat.cast_le.mpr (by omega : n + 1 ≤ 4 * (n + 1) - 1)).trans
        (le_order_X_zero_pow_mul _ _ _)
  rw [hbij, ← evenDurfeeSigmaEquiv.symm.tsum_eq,
    show (fun s : Σ m : ℕ, { μ : _root_.YoungDiagram // μ.durfeeLen = 2 * m } ↦
      F (evenDurfeeSigmaEquiv.symm s).1) = (fun s ↦ F s.2.1) from rfl,
    Summable.tsum_sigma' hfib hsumm_sig]
  change (∑' m : ℕ, G m) = _
  rw [hG_summ.tsum_eq_zero_add, hG0, tsum_congr hG_succ]

/-- **Mork's second modulo-`4` sum identity**: generating function for strict partitions of length
congruent to `1` or `2` modulo `4` weighted by `z^{λ₁} q^{λ₁ + λ₅ + λ₉ + ⋯}`. -/
theorem mork_sum_identity_2 {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 1 ∨ lam.colLen 0 % 4 = 2) },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 4 1 lam.1) =
      ∑' n : ℕ,
        (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ ((2 * (n + 1)).choose 2) *
          (X 0) ^ (4 * (n + 1) - 3) *
          (invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) (n + 1)) 1 ^ 2 *
            invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) n) 1 ^ 2) := by
  let F : _root_.YoungDiagram → _root_.MvPowerSeries (Fin 2) R := fun μ ↦
    (X 0) ^ (morkMap μ).rowLen 0 * (X 1) ^ YoungDiagram.schmidtWeight 4 1 (morkMap μ)
  have hbij : (∑' lam : { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 1 ∨ lam.colLen 0 % 4 = 2) },
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.rowLen 0 *
          (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ YoungDiagram.schmidtWeight 4 1 lam.1) =
      ∑' μ : { μ : _root_.YoungDiagram // Odd μ.durfeeLen }, F μ.1 := by
    rw [← morkOddDurfeeEquiv.tsum_eq]; exact tsum_congr fun _ ↦ rfl
  have hsumm_odd : Summable (fun μ : { μ : _root_.YoungDiagram // Odd μ.durfeeLen } ↦ F μ.1) :=
    summable_mork_four_one_subtype _
  have hsumm_sig : Summable
      (fun s : Σ n : ℕ, { μ : _root_.YoungDiagram // μ.durfeeLen = 2 * n + 1 } ↦ F s.2.1) :=
    oddDurfeeSigmaEquiv.symm.summable_iff.mpr hsumm_odd
  have hfib : ∀ n : ℕ, Summable
      (fun μ : { μ : _root_.YoungDiagram // μ.durfeeLen = 2 * n + 1 } ↦ F μ.1) :=
    fun _ ↦ summable_mork_four_one_subtype _
  rw [hbij, ← oddDurfeeSigmaEquiv.symm.tsum_eq,
    show (fun s : Σ n : ℕ, { μ : _root_.YoungDiagram // μ.durfeeLen = 2 * n + 1 } ↦
      F (oddDurfeeSigmaEquiv.symm s).1) = (fun s ↦ F s.2.1) from rfl,
    Summable.tsum_sigma' hfib hsumm_sig]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rw [tsum_durfeeLen_eq (by omega : 1 ≤ 2 * n + 1),
    show 2 * n + 1 + 1 = 2 * (n + 1) from by omega,
    show 2 * (2 * n + 1) - 1 = 4 * (n + 1) - 3 from by omega,
    show 2 * (n + 1) / 2 = n + 1 from by omega,
    show (2 * n + 1) / 2 = n from by omega, mul_pow]

private lemma invOfUnit_qPochhammer_eq_inv {k : Type*} [Field k] (n : ℕ) :
    invOfUnit
      (QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 2) k) * X 0) (X 1) n) 1 =
      (QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 2) k) * X 0) (X 1) n)⁻¹ := by
  let P := QAnalogue.qPochhammer ((X 1 : _root_.MvPowerSeries (Fin 2) k) * X 0) (X 1) n
  have h1 : constantCoeff P = 1 := constantCoeff_qPochhammer_X_mul_X n
  refine MvPowerSeries.eq_inv_of_mul_eq_one ?_ (by rw [h1]; exact one_ne_zero)
  rw [mul_comm]
  exact _root_.MvPowerSeries.mul_invOfUnit P 1 h1

/-- Field specialization of `mork_sum_identity_1` written with `(⋯)⁻¹`. -/
theorem mork_sum_identity_1_field {k : Type*} [Field k] [TopologicalSpace k]
    [T2Space k] [IsTopologicalRing k] :
    (∑' lam : { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 0 ∨ lam.colLen 0 % 4 = 3) },
      (X 0 : _root_.MvPowerSeries (Fin 2) k) ^ lam.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) k) ^ YoungDiagram.schmidtWeight 4 1 lam.1) =
      1 + ∑' n : ℕ,
        (X 1 : _root_.MvPowerSeries (Fin 2) k) ^ ((2 * (n + 1) + 1).choose 2) *
          (X 0) ^ (4 * (n + 1) - 1) *
          (QAnalogue.qPochhammer (X 1 * X 0) (X 1) (n + 1))⁻¹ ^ 4 := by
  rw [mork_sum_identity_1]
  exact congrArg ((1 : _root_.MvPowerSeries (Fin 2) k) + ·)
    (tsum_congr fun n ↦ by rw [invOfUnit_qPochhammer_eq_inv])

/-- Field specialization of `mork_sum_identity_2` written with `(⋯)⁻¹`. -/
theorem mork_sum_identity_2_field {k : Type*} [Field k] [TopologicalSpace k]
    [T2Space k] [IsTopologicalRing k] :
    (∑' lam : { lam : _root_.YoungDiagram //
        lam.IsStrictPartition ∧ (lam.colLen 0 % 4 = 1 ∨ lam.colLen 0 % 4 = 2) },
      (X 0 : _root_.MvPowerSeries (Fin 2) k) ^ lam.1.rowLen 0 *
        (X 1 : _root_.MvPowerSeries (Fin 2) k) ^ YoungDiagram.schmidtWeight 4 1 lam.1) =
      ∑' n : ℕ,
        (X 1 : _root_.MvPowerSeries (Fin 2) k) ^ ((2 * (n + 1)).choose 2) *
          (X 0) ^ (4 * (n + 1) - 3) *
          ((QAnalogue.qPochhammer (X 1 * X 0) (X 1) (n + 1))⁻¹ ^ 2 *
            (QAnalogue.qPochhammer (X 1 * X 0) (X 1) n)⁻¹ ^ 2) := by
  rw [mork_sum_identity_2]
  exact tsum_congr fun n ↦ by
    rw [invOfUnit_qPochhammer_eq_inv, invOfUnit_qPochhammer_eq_inv]

end MorkSumIdentities

end Papers.arxiv_2207_14586
