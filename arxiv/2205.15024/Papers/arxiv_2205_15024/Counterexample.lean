module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Sachchidanand Prasad,
   "Counterexample to a conjecture about dihedral quandle", arXiv:2205.15024,
   https://arxiv.org/abs/2205.15024, DOI: https://doi.org/10.18514/MMN.2024.4383. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15024.DihedralStructure

/-!
# Counterexample to the Even Dihedral Augmentation Quotient Conjecture

Formalizes the main theorem of Saikat Panja and Sachchidanand Prasad, *Counterexample to a
conjecture about dihedral quandle* (`arXiv:2205.15024`, Section 2): for the dihedral quandle
`Quandle.Dihedral 8` of order `8`, the consecutive augmentation quotient
`Δ²(ℤ[R_8]) / Δ³(ℤ[R_8])` is isomorphic to `ZMod 4 × ZMod 4` and therefore has cardinality `16`
(`≠ 8`), refuting the even-order Bardakov--Passi--Singh conjecture
`DihedralAugmentationConjectureEven` (and hence `DihedralAugmentationConjecture`).

Specifically, we construct:
- **Generators and `ℤ`-bases of `Δ²(R_8)` and `Δ³(R_8)`** (`e8`, `e8_two_mul_e8_three`, `u8`,
  `u8_three_mul_e8_one`, `v8`, `augmentationIdealPow_dihedralEight_two_eq_span`,
  `linearIndependent_u8`, `delta2Basis`, `augmentationIdealPow_dihedralEight_three_eq_span`,
  `linearIndependent_v8`, `delta3Basis`): explicit six-element `ℤ`-bases `u8` (`u₁..u₆`) of
  `Δ²(R_8)` and `v8` (`v₁..v₆`) of `Δ³(R_8)` matching `mathcal{B}_2` and `mathcal{B}_3` in the
  source paper, together with explicit table-entry verifications `e8_two_mul_e8_three` and
  `u8_three_mul_e8_one`.
- **Presentation of `Δ³(R_8)` inside `Δ²(R_8)`** (`v8_zero_eq`, `v8_one_eq`, `v8_two_eq`,
  `v8_three_eq`, `v8_four_eq`, `v8_five_eq`): exact `u8`-coordinate expansions of `v₁..v₆`.
- **Quotient isomorphism, cardinality, and disproof** (`delta2QuotMap`,
  `delta2QuotMap_apply`, `surjective_delta2QuotMap`, `ker_delta2QuotMap_eq`,
  `augmentationIdealQuotientDihedralEightLinearEquiv`,
  `augmentationIdealQuotientDihedralEightEquiv`, `card_augmentationIdealQuotient_dihedralEight`,
  `not_dihedralAugmentationConjectureEven`, `not_dihedralAugmentationConjecture`): explicit
  isomorphism `augmentationIdealQuotient ℤ (Quandle.Dihedral 8) 2 ≃+ ZMod 4 × ZMod 4`, the order
  identity `Nat.card (augmentationIdealQuotient ℤ (Quandle.Dihedral 8) 2) = 16`, and the
  refutations `¬ DihedralAugmentationConjectureEven` and `¬ DihedralAugmentationConjecture`.

## Main declarations

- `Papers.arxiv_2205_15024.e8`
- `Papers.arxiv_2205_15024.e8_def`
- `Papers.arxiv_2205_15024.e8_zero`
- `Papers.arxiv_2205_15024.e8_mem_augmentationIdeal`
- `Papers.arxiv_2205_15024.e8_mul_e8`
- `Papers.arxiv_2205_15024.e8_two_mul_e8_three`
- `Papers.arxiv_2205_15024.u8`
- `Papers.arxiv_2205_15024.u8_three_mul_e8_one`
- `Papers.arxiv_2205_15024.u8_mem_augmentationIdealPow_two`
- `Papers.arxiv_2205_15024.augmentationIdealPow_dihedralEight_two_eq_span`
- `Papers.arxiv_2205_15024.linearIndependent_u8`
- `Papers.arxiv_2205_15024.delta2Basis`
- `Papers.arxiv_2205_15024.delta2Basis_apply`
- `Papers.arxiv_2205_15024.v8`
- `Papers.arxiv_2205_15024.v8_mem_augmentationIdealPow_three`
- `Papers.arxiv_2205_15024.augmentationIdealPow_dihedralEight_three_eq_span`
- `Papers.arxiv_2205_15024.linearIndependent_v8`
- `Papers.arxiv_2205_15024.delta3Basis`
- `Papers.arxiv_2205_15024.delta3Basis_apply`
- `Papers.arxiv_2205_15024.v8_zero_eq`
- `Papers.arxiv_2205_15024.v8_one_eq`
- `Papers.arxiv_2205_15024.v8_two_eq`
- `Papers.arxiv_2205_15024.v8_three_eq`
- `Papers.arxiv_2205_15024.v8_four_eq`
- `Papers.arxiv_2205_15024.v8_five_eq`
- `Papers.arxiv_2205_15024.delta2QuotMap`
- `Papers.arxiv_2205_15024.delta2QuotMap_apply`
- `Papers.arxiv_2205_15024.surjective_delta2QuotMap`
- `Papers.arxiv_2205_15024.ker_delta2QuotMap_eq`
- `Papers.arxiv_2205_15024.augmentationIdealQuotientDihedralEightLinearEquiv`
- `Papers.arxiv_2205_15024.augmentationIdealQuotientDihedralEightEquiv`
- `Papers.arxiv_2205_15024.card_augmentationIdealQuotient_dihedralEight`
- `Papers.arxiv_2205_15024.not_dihedralAugmentationConjectureEven`
- `Papers.arxiv_2205_15024.not_dihedralAugmentationConjecture`

## Source correspondence

- `sec_counterexample.tex`:
  - Theorem 2.1: `augmentationIdealQuotientDihedralEightEquiv`,
    `card_augmentationIdealQuotient_dihedralEight`.
- `sec_intro.tex`:
  - Refutation of Bardakov--Passi--Singh Conjecture 6.5:
    `not_dihedralAugmentationConjectureEven`, `not_dihedralAugmentationConjecture`.
-/

@[expose] public section

open scoped Quandles

namespace Papers.arxiv_2205_15024

open PaperLib QuandleRing

/-! ### Augmentation Generators and Coordinates in `ℤ[R₈]` -/

section GeneratorsAndCoordinates

/-- Canonical generator `e_i = a_i - a_0` in `QuandleRing ℤ (Quandle.Dihedral 8)`. -/
noncomputable def e8 (i : ZMod 8) : QuandleRing ℤ (Quandle.Dihedral 8) :=
  dihedralElem ℤ 8 i

/-- Definitional unfolding of `e8`. -/
theorem e8_def (i : ZMod 8) : e8 i = dihedralElem ℤ 8 i := rfl

/-- `e8 0 = 0`. -/
@[simp, grind =] theorem e8_zero : e8 0 = 0 :=
  dihedralElem_zero ℤ 8

/-- Every `e8 i` lies in `augmentationIdeal ℤ (Quandle.Dihedral 8)`. -/
theorem e8_mem_augmentationIdeal (i : ZMod 8) :
    e8 i ∈ augmentationIdeal ℤ (Quandle.Dihedral 8) :=
  dihedralElem_mem_augmentationIdeal ℤ 8 i

/-- Multiplication law in `ℤ[R₈]`: `e8 i * e8 j = e8 (2 * j - i) - e8 (-i) - e8 (2 * j)`. -/
theorem e8_mul_e8 (i j : ZMod 8) :
    e8 i * e8 j = e8 (2 * j - i) - e8 (-i) - e8 (2 * j) :=
  dihedralElem_mul_dihedralElem ℤ 8 i j

/-- Verification of Table 1 entry `(e_2, e_3)`: `e8 2 * e8 3 = e8 4 - (2 : ℤ) • e8 6`
(correcting the typo `-2e_6` in `sec_counterexample.tex:45`). -/
theorem e8_two_mul_e8_three : e8 2 * e8 3 = e8 4 - (2 : ℤ) • e8 6 := by
  rw [e8_mul_e8]
  have h1 : (2 : ZMod 8) * 3 - 2 = 4 := by decide
  have h2 : -(2 : ZMod 8) = 6 := by decide
  have h3 : (2 : ZMod 8) * 3 = 6 := by decide
  rw [h1, h2, h3]
  abel

private def z8 (k : Fin 7) : ZMod 8 := ((k.1 + 1 : ℕ) : ZMod 8)

private lemma z8_zero : z8 0 = 1 := rfl
private lemma z8_one : z8 1 = 2 := rfl
private lemma z8_two : z8 2 = 3 := rfl
private lemma z8_three : z8 3 = 4 := rfl
private lemma z8_four : z8 4 = 5 := rfl
private lemma z8_five : z8 5 = 6 := rfl
private lemma z8_six : z8 6 = 7 := rfl

private lemma z8_fin3_0 : z8 ⟨(0 : Fin 3).1, by omega⟩ = 1 := rfl
private lemma z8_fin3_1 : z8 ⟨(1 : Fin 3).1, by omega⟩ = 2 := rfl
private lemma z8_fin3_2 : z8 ⟨(2 : Fin 3).1, by omega⟩ = 3 := rfl

private lemma z8_inj : Function.Injective z8 := by
  intro a b h
  revert a b h
  decide

private lemma z8_ne_zero (k : Fin 7) : z8 k ≠ 0 := by
  revert k
  decide

private def deltaZ8 (a : ZMod 8) (k : Fin 7) : ℤ :=
  if a = z8 k then 1 else 0

private def deltaNat (a k : ℕ) : ℤ :=
  if a % 8 = (k + 1) % 8 then 1 else 0

private lemma deltaZ8_natCast (a : ℕ) (k : Fin 7) :
    deltaZ8 (a : ZMod 8) k = deltaNat a k.1 := by
  simp only [deltaZ8, deltaNat, z8]
  congr 1
  simp only [eq_iff_iff]
  exact ZMod.natCast_eq_natCast_iff' a (k.1 + 1) 8

private lemma neg_z8_eq (i : Fin 7) :
    -z8 i = ((8 - (i.1 + 1) : ℕ) : ZMod 8) := by
  rw [neg_eq_iff_add_eq_zero, add_comm, z8]
  norm_cast
  rw [Nat.sub_add_cancel (by omega)]
  exact ZMod.natCast_self 8

private lemma two_mul_z8_eq (j : Fin 7) :
    2 * z8 j = ((2 * (j.1 + 1) : ℕ) : ZMod 8) := by
  rw [z8]
  norm_cast

private lemma two_mul_z8_sub_z8_eq (i j : Fin 7) :
    2 * z8 j - z8 i = ((2 * (j.1 + 1) + (8 - (i.1 + 1)) : ℕ) : ZMod 8) := by
  rw [sub_eq_add_neg, two_mul_z8_eq, neg_z8_eq]
  norm_cast

private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allLt n p && p n

private lemma allLt_spec (n : ℕ) (p : ℕ → Bool) (h : allLt n p = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.1 k hlt
    · exact h.2

private noncomputable def e8Coord : QuandleRing ℤ (Quandle.Dihedral 8) →ₗ[ℤ] (Fin 7 → ℤ) where
  toFun w k := coeff w (Quandle.Dihedral.ofZMod (z8 k))
  map_add' u v := funext fun k ↦ coeff_add u v _
  map_smul' r u := funext fun k ↦ by simp [coeff_smul]

private lemma e8Coord_e8 (i : ZMod 8) (k : Fin 7) :
    e8Coord (e8 i) k = deltaZ8 i k :=
  coeff_dihedralElem_of_ne_zero ℤ i (z8_ne_zero k)

private lemma e8Coord_mul_z8 (i j k : Fin 7) :
    e8Coord (e8 (z8 i) * e8 (z8 j)) k =
      deltaNat (2 * (j.1 + 1) + (8 - (i.1 + 1))) k.1 -
        deltaNat (8 - (i.1 + 1)) k.1 -
        deltaNat (2 * (j.1 + 1)) k.1 := by
  rw [e8_mul_e8, map_sub, map_sub, two_mul_z8_sub_z8_eq, neg_z8_eq, two_mul_z8_eq]
  simp only [Pi.sub_apply, e8Coord_e8, deltaZ8_natCast]

private lemma e8Coord_sum_z8 (c : Fin 7 → ℤ) (k : Fin 7) :
    e8Coord (∑ i : Fin 7, c i • e8 (z8 i)) k = c k := by
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp [e8Coord_e8, deltaZ8]
  · intro i _ hik
    simp [e8Coord_e8, deltaZ8, z8_inj.ne hik]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma eq_of_mem_augmentationIdeal_of_e8Coord_eq
    {u v : QuandleRing ℤ (Quandle.Dihedral 8)}
    (hu : u ∈ augmentationIdeal ℤ (Quandle.Dihedral 8))
    (hv : v ∈ augmentationIdeal ℤ (Quandle.Dihedral 8))
    (h : e8Coord u = e8Coord v) : u = v := by
  have hrepr : (dihedralAugmentationBasis ℤ 8).repr ⟨u, hu⟩ =
      (dihedralAugmentationBasis ℤ 8).repr ⟨v, hv⟩ := by
    ext ⟨i, hi⟩
    rw [dihedralAugmentationBasis_repr_apply, dihedralAugmentationBasis_repr_apply]
    have hi_pos : 0 < i.val := by
      by_contra h0
      have hz : i.val = 0 := by omega
      exact hi ((ZMod.val_eq_zero i).mp hz)
    have hi_lt : i.val < 8 := ZMod.val_lt i
    have hcast : z8 ⟨i.val - 1, by omega⟩ = i := by
      change ((i.val - 1 + 1 : ℕ) : ZMod 8) = i
      rw [Nat.sub_add_cancel hi_pos, ZMod.natCast_zmod_val]
    simpa only [e8Coord, LinearMap.coe_mk, AddHom.coe_mk, hcast] using
      congrFun h ⟨i.val - 1, by omega⟩
  exact congrArg Subtype.val ((dihedralAugmentationBasis ℤ 8).repr.injective hrepr)

end GeneratorsAndCoordinates

/-! ### Explicit `ℤ`-Bases `B₂` of `Δ²(R₈)` and `B₃` of `Δ³(R₈)` -/

section BasesDelta2AndDelta3

/-- The six-element `ℤ`-basis `B₂` of `Δ²(ℤ[R₈])` (`u₁..u₆` indexed by `Fin 6`). -/
noncomputable def u8 : Fin 6 → QuandleRing ℤ (Quandle.Dihedral 8)
  | 0 => e8 1 - e8 2 - e8 7
  | 1 => e8 2 + e8 6
  | 2 => e8 3 - e8 4 - e8 7
  | 3 => e8 4 + (2 : ℤ) • e8 6
  | 4 => e8 5 - e8 6 - e8 7
  | 5 => (4 : ℤ) • e8 6

/-- The six-element `ℤ`-basis `B₃` of `Δ³(ℤ[R₈])` (`v₁..v₆` indexed by `Fin 6`). -/
noncomputable def v8 : Fin 6 → QuandleRing ℤ (Quandle.Dihedral 8)
  | 0 => e8 1 - e8 2 + e8 3 + e8 4 - e8 5 + e8 6 - e8 7
  | 1 => e8 2 - e8 3 - (2 : ℤ) • e8 4 + (2 : ℤ) • e8 5 + e8 6 - e8 7
  | 2 => -e8 3 - e8 4 + (2 : ℤ) • e8 5 - (2 : ℤ) • e8 6 - e8 7
  | 3 => -(2 : ℤ) • e8 4
  | 4 => -(4 : ℤ) • e8 5 - (4 : ℤ) • e8 6 + (4 : ℤ) • e8 7
  | 5 => (8 : ℤ) • e8 6

private def u8CoordNat : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, 1 => -1 | 0, 6 => -1 | 0, _ => 0
  | 1, 1 => 1 | 1, 5 => 1 | 1, _ => 0
  | 2, 2 => 1 | 2, 3 => -1 | 2, 6 => -1 | 2, _ => 0
  | 3, 3 => 1 | 3, 5 => 2 | 3, _ => 0
  | 4, 4 => 1 | 4, 5 => -1 | 4, 6 => -1 | 4, _ => 0
  | 5, 5 => 4 | 5, _ => 0
  | _, _ => 0

private def v8CoordNat : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => -1 | 0, 5 => 1 | 0, 6 => -1
  | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -2 | 1, 4 => 2 | 1, 5 => 1 | 1, 6 => -1 | 1, _ => 0
  | 2, 2 => -1 | 2, 3 => -1 | 2, 4 => 2 | 2, 5 => -2 | 2, 6 => -1 | 2, _ => 0
  | 3, 3 => -2 | 3, _ => 0
  | 4, 4 => -4 | 4, 5 => -4 | 4, 6 => 4 | 4, _ => 0
  | 5, 5 => 8 | 5, _ => 0
  | _, _ => 0

private lemma sum_fin7_z8 (c : ℕ → ℤ) :
    ∑ k : Fin 7, c k.1 • e8 (z8 k) =
      c 0 • e8 1 + c 1 • e8 2 + c 2 • e8 3 + c 3 • e8 4 +
        c 4 • e8 5 + c 5 • e8 6 + c 6 • e8 7 := by
  rw [Fin.sum_univ_seven, z8_zero, z8_one, z8_two, z8_three, z8_four, z8_five, z8_six]
  rfl

private lemma sum_fin6_smul (c : ℕ → ℤ) (w : Fin 6 → QuandleRing ℤ (Quandle.Dihedral 8)) :
    ∑ m : Fin 6, c m.1 • w m =
      c 0 • w 0 + c 1 • w 1 + c 2 • w 2 + c 3 • w 3 + c 4 • w 4 + c 5 • w 5 := by
  rw [Fin.sum_univ_six]
  rfl

private lemma u8_eq_sum_e8 (m : Fin 6) :
    u8 m = ∑ k : Fin 7, u8CoordNat m.1 k.1 • e8 (z8 k) := by
  rw [sum_fin7_z8]
  fin_cases m
  · simp only [u8, u8CoordNat, one_smul, neg_smul, zero_smul, add_zero]; abel
  · simp only [u8, u8CoordNat, one_smul, zero_smul, add_zero, zero_add]
  · simp only [u8, u8CoordNat, one_smul, neg_smul, zero_smul, add_zero, zero_add]; abel
  · simp only [u8, u8CoordNat, one_smul, zero_smul, add_zero, zero_add]
  · simp only [u8, u8CoordNat, one_smul, neg_smul, zero_smul, add_zero, zero_add]; abel
  · simp only [u8, u8CoordNat, zero_smul, add_zero, zero_add]

private lemma v8_eq_sum_e8 (l : Fin 6) :
    v8 l = ∑ k : Fin 7, v8CoordNat l.1 k.1 • e8 (z8 k) := by
  rw [sum_fin7_z8]
  fin_cases l
  · simp only [v8, v8CoordNat, one_smul, neg_smul]; abel
  · simp only [v8, v8CoordNat, one_smul, neg_smul, zero_smul, zero_add]; abel
  · simp only [v8, v8CoordNat, neg_smul, one_smul, zero_smul, zero_add]; abel
  · simp only [v8, v8CoordNat, zero_smul, add_zero, zero_add, neg_smul]
  · simp only [v8, v8CoordNat, zero_smul, add_zero, zero_add, neg_smul]; abel
  · simp only [v8, v8CoordNat, zero_smul, add_zero, zero_add]

private lemma u8_mem_augmentationIdeal (m : Fin 6) :
    u8 m ∈ augmentationIdeal ℤ (Quandle.Dihedral 8) := by
  rw [u8_eq_sum_e8]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (e8_mem_augmentationIdeal _)

private lemma v8_mem_augmentationIdeal (l : Fin 6) :
    v8 l ∈ augmentationIdeal ℤ (Quandle.Dihedral 8) := by
  rw [v8_eq_sum_e8]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (e8_mem_augmentationIdeal _)

private lemma e8Coord_u8 (m : Fin 6) (k : Fin 7) :
    e8Coord (u8 m) k = u8CoordNat m.1 k.1 := by
  rw [u8_eq_sum_e8, e8Coord_sum_z8]

private lemma e8Coord_v8 (l : Fin 6) (k : Fin 7) :
    e8Coord (v8 l) k = v8CoordNat l.1 k.1 := by
  rw [v8_eq_sum_e8, e8Coord_sum_z8]

private def eMulU : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 0 => 1
  | 0, 1, 2 => 1
  | 0, 2, 4 => 1
  | 1, 0, 1 => -1
  | 1, 1, 1 => 1 | 1, 1, 3 => -1
  | 1, 2, 3 => 1 | 1, 2, 5 => -1
  | 2, 0, 1 => -1 | 2, 0, 4 => -1
  | 2, 1, 0 => 1 | 2, 1, 1 => 1 | 2, 1, 3 => -1 | 2, 1, 4 => -1
  | 2, 2, 2 => 1 | 2, 2, 3 => 1 | 2, 2, 4 => -1 | 2, 2, 5 => -1
  | 3, 0, 1 => -1 | 3, 0, 3 => -1 | 3, 0, 5 => 1
  | 3, 1, 3 => -2 | 3, 1, 5 => 1
  | 3, 2, 1 => 1 | 3, 2, 3 => -1
  | 4, 0, 1 => -1 | 4, 0, 2 => -1 | 4, 0, 3 => -1 | 4, 0, 4 => 1 | 4, 0, 5 => 1
  | 4, 1, 2 => -1 | 4, 1, 3 => -2 | 4, 1, 5 => 1
  | 4, 2, 0 => 1 | 4, 2, 1 => 1 | 4, 2, 2 => -1 | 4, 2, 3 => -1
  | 5, 0, 1 => -2 | 5, 0, 3 => 1
  | 5, 1, 1 => -1 | 5, 1, 3 => -1 | 5, 1, 5 => 1
  | 5, 2, 1 => -1
  | 6, 0, 0 => -1 | 6, 0, 1 => -2 | 6, 0, 2 => 1 | 6, 0, 3 => 1
  | 6, 1, 0 => -1 | 6, 1, 1 => -1 | 6, 1, 3 => -1 | 6, 1, 4 => 1 | 6, 1, 5 => 1
  | 6, 2, 0 => -1 | 6, 2, 1 => -1
  | _, _, _ => 0

private def uMulV : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 0 => 2 | 0, 0, 1 => 3 | 0, 0, 3 => -2 | 0, 0, 4 => 1
  | 0, 1, 0 => 1
  | 0, 2, 0 => 1 | 0, 2, 1 => 1
  | 1, 0, 1 => -3 | 1, 0, 2 => 3 | 1, 0, 3 => 1 | 1, 0, 5 => 1
  | 1, 1, 3 => 1
  | 1, 2, 1 => -1 | 1, 2, 2 => 1
  | 2, 0, 0 => 1 | 2, 0, 1 => 2 | 2, 0, 3 => -2 | 2, 0, 4 => 1
  | 2, 1, 0 => 2 | 2, 1, 1 => 2 | 2, 1, 3 => -2 | 2, 1, 4 => 1
  | 2, 2, 0 => 1
  | 3, 0, 1 => -5 | 3, 0, 2 => 5 | 3, 0, 3 => 2 | 3, 0, 5 => 2
  | 3, 1, 1 => -2 | 3, 1, 2 => 2 | 3, 1, 3 => 3 | 3, 1, 5 => 1
  | 3, 2, 1 => -1 | 3, 2, 2 => 1 | 3, 2, 3 => 1
  | 4, 0, 0 => 1 | 4, 0, 1 => 3 | 4, 0, 3 => -2 | 4, 0, 4 => 1
  | 4, 1, 0 => 1 | 4, 1, 1 => 2 | 4, 1, 3 => -2 | 4, 1, 4 => 1
  | 4, 2, 0 => 2 | 4, 2, 1 => 3 | 4, 2, 3 => -2 | 4, 2, 4 => 1
  | 5, 0, 1 => -8 | 5, 0, 2 => 8 | 5, 0, 3 => 2 | 5, 0, 5 => 3
  | 5, 1, 1 => -4 | 5, 1, 2 => 4 | 5, 1, 3 => 4 | 5, 1, 5 => 2
  | 5, 2, 1 => -4 | 5, 2, 2 => 4 | 5, 2, 3 => 2 | 5, 2, 5 => 1
  | _, _, _ => 0

private def vInU : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => -1 | 0, 5 => -1
  | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -3 | 1, 4 => 2 | 1, 5 => 2
  | 2, 2 => -1 | 2, 3 => -2 | 2, 4 => 2 | 2, 5 => 1
  | 3, 3 => -2 | 3, 5 => 1
  | 4, 4 => -4 | 4, 5 => -2
  | 5, 5 => 2
  | _, _ => 0

private def sum6 (f : ℕ → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

private def sum7 (f : ℕ → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

private lemma sum_fin6_eq_sum6 (f : Fin 6 → ℤ) (g : ℕ → ℤ) (h : ∀ m : Fin 6, f m = g m.1) :
    ∑ m : Fin 6, f m = sum6 g := by
  rw [Fin.sum_univ_six, sum6, h 0, h 1, h 2, h 3, h 4, h 5]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rfl

private lemma sum_fin7_eq_sum7 (f : Fin 7 → ℤ) (g : ℕ → ℤ) (h : ∀ i : Fin 7, f i = g i.1) :
    ∑ i : Fin 7, f i = sum7 g := by
  rw [Fin.sum_univ_seven, sum7, h 0, h 1, h 2, h 3, h 4, h 5, h 6]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rfl

private lemma eMulU_check :
    allLt 7 (fun i ↦ allLt 3 (fun j ↦ allLt 7 (fun k ↦
      decide (deltaNat (2 * (j + 1) + (8 - (i + 1))) k - deltaNat (8 - (i + 1)) k -
        deltaNat (2 * (j + 1)) k = sum6 (fun m ↦ eMulU i j m * u8CoordNat m k))))) = true :=
  rfl

private lemma uMulV_check :
    allLt 6 (fun m ↦ allLt 3 (fun j ↦ allLt 7 (fun k ↦
      decide (sum7 (fun i ↦ u8CoordNat m i *
        (deltaNat (2 * (j + 1) + (8 - (i + 1))) k - deltaNat (8 - (i + 1)) k -
          deltaNat (2 * (j + 1)) k)) = sum6 (fun l ↦ uMulV m j l * v8CoordNat l k))))) = true :=
  rfl

private lemma vInU_check :
    allLt 6 (fun l ↦ allLt 7 (fun k ↦
      decide (v8CoordNat l k = sum6 (fun m ↦ vInU l m * u8CoordNat m k)))) = true :=
  rfl

private lemma e8_mul_e8_eq_sum_u8 (i : Fin 7) (j : Fin 3) :
    e8 (z8 i) * e8 (z8 ⟨j.1, by omega⟩) = ∑ m : Fin 6, eMulU i.1 j.1 m.1 • u8 m := by
  refine eq_of_mem_augmentationIdeal_of_e8Coord_eq
    (mul_mem_augmentationIdeal_left (e8_mem_augmentationIdeal _) _)
    (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (u8_mem_augmentationIdeal m))
    (funext fun k ↦ ?_)
  rw [e8Coord_mul_z8, map_sum]
  change _ = ∑ m : Fin 6, e8Coord (eMulU i.1 j.1 m.1 • u8 m) k
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, e8Coord_u8]
  rw [sum_fin6_eq_sum6 _ (fun m ↦ eMulU i.1 j.1 m * u8CoordNat m k.1) (fun _ ↦ rfl)]
  exact of_decide_eq_true (allLt_spec _ _ (allLt_spec _ _ (allLt_spec _ _ eMulU_check i.1 i.2)
    j.1 j.2) k.1 k.2)

private lemma u8_mul_e8_eq_sum_v8 (m : Fin 6) (j : Fin 3) :
    u8 m * e8 (z8 ⟨j.1, by omega⟩) = ∑ l : Fin 6, uMulV m.1 j.1 l.1 • v8 l := by
  refine eq_of_mem_augmentationIdeal_of_e8Coord_eq
    (mul_mem_augmentationIdeal_left (e8_mem_augmentationIdeal _) _)
    (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (v8_mem_augmentationIdeal l))
    (funext fun k ↦ ?_)
  conv_lhs => rw [u8_eq_sum_e8, Finset.sum_mul]
  rw [map_sum, map_sum]
  change (∑ i : Fin 7, e8Coord (u8CoordNat m.1 i.1 • e8 (z8 i) * e8 (z8 ⟨j.1, by omega⟩)) k) =
    ∑ l : Fin 6, e8Coord (uMulV m.1 j.1 l.1 • v8 l) k
  simp only [smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul, e8Coord_mul_z8, e8Coord_v8]
  rw [sum_fin7_eq_sum7 _ (fun i ↦ u8CoordNat m.1 i *
    (deltaNat (2 * (j.1 + 1) + (8 - (i + 1))) k.1 - deltaNat (8 - (i + 1)) k.1 -
      deltaNat (2 * (j.1 + 1)) k.1)) (fun _ ↦ rfl)]
  rw [sum_fin6_eq_sum6 _ (fun l ↦ uMulV m.1 j.1 l * v8CoordNat l k.1) (fun _ ↦ rfl)]
  exact of_decide_eq_true (allLt_spec _ _ (allLt_spec _ _ (allLt_spec _ _ uMulV_check m.1 m.2)
    j.1 j.2) k.1 k.2)

private lemma v8_eq_sum_u8 (l : Fin 6) :
    v8 l = ∑ m : Fin 6, vInU l.1 m.1 • u8 m := by
  refine eq_of_mem_augmentationIdeal_of_e8Coord_eq
    (v8_mem_augmentationIdeal l)
    (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (u8_mem_augmentationIdeal m))
    (funext fun k ↦ ?_)
  rw [e8Coord_v8, map_sum]
  change _ = ∑ m : Fin 6, e8Coord (vInU l.1 m.1 • u8 m) k
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, e8Coord_u8]
  rw [sum_fin6_eq_sum6 _ (fun m ↦ vInU l.1 m * u8CoordNat m k.1) (fun _ ↦ rfl)]
  exact of_decide_eq_true (allLt_spec _ _ (allLt_spec _ _ vInU_check l.1 l.2) k.1 k.2)

private lemma e8_mul_e8_eval (i : Fin 7) (j : Fin 3) (c0 c1 c2 c3 c4 c5 : ℤ)
    (h0 : eMulU i.1 j.1 0 = c0) (h1 : eMulU i.1 j.1 1 = c1) (h2 : eMulU i.1 j.1 2 = c2)
    (h3 : eMulU i.1 j.1 3 = c3) (h4 : eMulU i.1 j.1 4 = c4) (h5 : eMulU i.1 j.1 5 = c5) :
    e8 (z8 i) * e8 (z8 ⟨j.1, by omega⟩) =
      c0 • u8 0 + c1 • u8 1 + c2 • u8 2 + c3 • u8 3 + c4 • u8 4 + c5 • u8 5 := by
  rw [e8_mul_e8_eq_sum_u8, sum_fin6_smul, h0, h1, h2, h3, h4, h5]

private lemma u8_mul_e8_eval (m : Fin 6) (j : Fin 3) (c0 c1 c2 c3 c4 c5 : ℤ)
    (h0 : uMulV m.1 j.1 0 = c0) (h1 : uMulV m.1 j.1 1 = c1) (h2 : uMulV m.1 j.1 2 = c2)
    (h3 : uMulV m.1 j.1 3 = c3) (h4 : uMulV m.1 j.1 4 = c4) (h5 : uMulV m.1 j.1 5 = c5) :
    u8 m * e8 (z8 ⟨j.1, by omega⟩) =
      c0 • v8 0 + c1 • v8 1 + c2 • v8 2 + c3 • v8 3 + c4 • v8 4 + c5 • v8 5 := by
  rw [u8_mul_e8_eq_sum_v8, sum_fin6_smul, h0, h1, h2, h3, h4, h5]

private lemma v8_eval (l : Fin 6) (c0 c1 c2 c3 c4 c5 : ℤ)
    (h0 : vInU l.1 0 = c0) (h1 : vInU l.1 1 = c1) (h2 : vInU l.1 2 = c2)
    (h3 : vInU l.1 3 = c3) (h4 : vInU l.1 4 = c4) (h5 : vInU l.1 5 = c5) :
    v8 l = c0 • u8 0 + c1 • u8 1 + c2 • u8 2 + c3 • u8 3 + c4 • u8 4 + c5 • u8 5 := by
  rw [v8_eq_sum_u8, sum_fin6_smul, h0, h1, h2, h3, h4, h5]

private lemma e8Coord_sum6_apply {v : Fin 6 → QuandleRing ℤ (Quandle.Dihedral 8)}
    {c : Fin 6 → ℤ} (h : ∑ m : Fin 6, c m • v m = 0) (k : Fin 7) :
    c 0 * e8Coord (v 0) k + c 1 * e8Coord (v 1) k + c 2 * e8Coord (v 2) k +
      c 3 * e8Coord (v 3) k + c 4 * e8Coord (v 4) k + c 5 * e8Coord (v 5) k = 0 := by
  have hc := congrArg (fun w ↦ e8Coord w k) h
  rw [map_sum, map_zero] at hc
  change ∑ m : Fin 6, e8Coord (c m • v m) k = 0 at hc
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hc
  rw [Fin.sum_univ_six] at hc
  exact hc

/-- Every `u8 m` belongs to `augmentationIdealPow ℤ (Quandle.Dihedral 8) 2`. -/
theorem u8_mem_augmentationIdealPow_two (m : Fin 6) :
    u8 m ∈ augmentationIdealPow ℤ (Quandle.Dihedral 8) 2 := by
  have hemem : ∀ i j : ZMod 8, e8 i * e8 j ∈ augmentationIdealPow ℤ (Quandle.Dihedral 8) 2 :=
    fun i j ↦ by
      rw [augmentationIdealPow_two]
      exact mul_mem_mulSubmodule (e8_mem_augmentationIdeal i) (e8_mem_augmentationIdeal j)
  have h00 : e8 1 * e8 1 = u8 0 := by
    have h := e8_mul_e8_eval 0 0 1 0 0 0 0 0 rfl rfl rfl rfl rfl rfl
    simp only [z8_zero, z8_fin3_0, one_smul, zero_smul, add_zero] at h
    exact h
  have h10 : e8 2 * e8 1 = -u8 1 := by
    have h := e8_mul_e8_eval 1 0 0 (-1) 0 0 0 0 rfl rfl rfl rfl rfl rfl
    simp only [z8_one, z8_fin3_0, neg_smul, one_smul, zero_smul, zero_add, add_zero] at h
    exact h
  have h01 : e8 1 * e8 2 = u8 2 := by
    have h := e8_mul_e8_eval 0 1 0 0 1 0 0 0 rfl rfl rfl rfl rfl rfl
    simp only [z8_zero, z8_fin3_1, one_smul, zero_smul, zero_add, add_zero] at h
    exact h
  have h50 : e8 6 * e8 1 = -(2 : ℤ) • u8 1 + u8 3 := by
    have h := e8_mul_e8_eval 5 0 0 (-2) 0 1 0 0 rfl rfl rfl rfl rfl rfl
    simp only [z8_five, z8_fin3_0, neg_smul, one_smul, zero_smul, zero_add, add_zero] at h
    rw [h]
    abel
  have h02 : e8 1 * e8 3 = u8 4 := by
    have h := e8_mul_e8_eval 0 2 0 0 0 0 1 0 rfl rfl rfl rfl rfl rfl
    simp only [z8_zero, z8_fin3_2, one_smul, zero_smul, zero_add, add_zero] at h
    exact h
  have h12 : e8 2 * e8 3 = u8 3 - u8 5 := by
    have h := e8_mul_e8_eval 1 2 0 0 0 1 0 (-1) rfl rfl rfl rfl rfl rfl
    simp only [z8_one, z8_fin3_2, one_smul, neg_smul, zero_smul, zero_add, add_zero] at h
    exact h.trans (sub_eq_add_neg _ _).symm
  fin_cases m
  · change u8 0 ∈ _; rw [← h00]; exact hemem 1 1
  · change u8 1 ∈ _; rw [show u8 1 = -(e8 2 * e8 1) by rw [h10]; abel]
    exact Submodule.neg_mem _ (hemem 2 1)
  · change u8 2 ∈ _; rw [← h01]; exact hemem 1 2
  · change u8 3 ∈ _; rw [show u8 3 = e8 6 * e8 1 - (2 : ℤ) • (e8 2 * e8 1) by rw [h50, h10]; abel]
    exact Submodule.sub_mem _ (hemem 6 1) (Submodule.smul_mem _ 2 (hemem 2 1))
  · change u8 4 ∈ _; rw [← h02]; exact hemem 1 3
  · change u8 5 ∈ _; rw [show u8 5 = e8 6 * e8 1 - (2 : ℤ) • (e8 2 * e8 1) - e8 2 * e8 3 by
      rw [h50, h10, h12]; abel]
    exact Submodule.sub_mem _
      (Submodule.sub_mem _ (hemem 6 1) (Submodule.smul_mem _ 2 (hemem 2 1))) (hemem 2 3)

/-- Exact characterization of `Δ²(ℤ[R₈])` as the `ℤ`-span of `u8`. -/
theorem augmentationIdealPow_dihedralEight_two_eq_span :
    augmentationIdealPow ℤ (Quandle.Dihedral 8) 2 = Submodule.span ℤ (Set.range u8) := by
  have hpow := augmentationIdealPow_dihedral_two_mul_two ℤ (k := 4) (by decide)
  change augmentationIdealPow ℤ (Quandle.Dihedral 8) 2 = _ at hpow
  rw [hpow]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only
    have hij : dihedralElem ℤ 8 ((i.1 + 1 : ℕ) : ZMod 8) *
        dihedralElem ℤ 8 ((j.1 + 1 : ℕ) : ZMod 8) =
        e8 (z8 i) * e8 (z8 ⟨j.1, by omega⟩) := rfl
    rw [hij, e8_mul_e8_eq_sum_u8]
    exact Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hm := u8_mem_augmentationIdealPow_two m
    rwa [hpow] at hm

/-- The six generators `u8` (`u₁..u₆`) are `ℤ`-linearly independent. -/
theorem linearIndependent_u8 : LinearIndependent ℤ u8 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have h0 := e8Coord_sum6_apply hc 0
  have h1 := e8Coord_sum6_apply hc 1
  have h2 := e8Coord_sum6_apply hc 2
  have h3 := e8Coord_sum6_apply hc 3
  have h4 := e8Coord_sum6_apply hc 4
  have h5 := e8Coord_sum6_apply hc 5
  simp only [e8Coord_u8] at h0 h1 h2 h3 h4 h5
  change c 0 * 1 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 at h0
  change c 0 * (-1) + c 1 * 1 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 at h1
  change c 0 * 0 + c 1 * 0 + c 2 * 1 + c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 at h2
  change c 0 * 0 + c 1 * 0 + c 2 * (-1) + c 3 * 1 + c 4 * 0 + c 5 * 0 = 0 at h3
  change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 1 + c 5 * 0 = 0 at h4
  change c 0 * 0 + c 1 * 1 + c 2 * 0 + c 3 * 2 + c 4 * (-1) + c 5 * 4 = 0 at h5
  have hc0 : c 0 = 0 := by omega
  have hc1 : c 1 = 0 := by omega
  have hc2 : c 2 = 0 := by omega
  have hc3 : c 3 = 0 := by omega
  have hc4 : c 4 = 0 := by omega
  have hc5 : c 5 = 0 := by omega
  fin_cases m <;> assumption

/-- Explicit `ℤ`-basis `B₂` of `augmentationIdealPow ℤ (Quandle.Dihedral 8) 2`. -/
noncomputable def delta2Basis :
    Module.Basis (Fin 6) ℤ (augmentationIdealPow ℤ (Quandle.Dihedral 8) 2) :=
  (Module.Basis.span linearIndependent_u8).map
    (LinearEquiv.ofEq _ _ augmentationIdealPow_dihedralEight_two_eq_span.symm)

/-- Evaluating `delta2Basis` at `m : Fin 6` gives `u8 m`. -/
@[grind =] theorem delta2Basis_apply (m : Fin 6) :
    ((delta2Basis m : augmentationIdealPow ℤ (Quandle.Dihedral 8) 2) :
        QuandleRing ℤ (Quandle.Dihedral 8)) = u8 m := by
  rw [delta2Basis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply]

/-- Verification of Table 2 entry `(u_4, e_1)`: `u8 3 * e8 1 = -(5 : ℤ) • e8 2 + e8 4 + e8 6`
(correcting the sign typo `-5e_2 - e_4 + e_6` in `sec_counterexample.tex:78`). -/
theorem u8_three_mul_e8_one : u8 3 * e8 1 = -(5 : ℤ) • e8 2 + e8 4 + e8 6 := by
  refine eq_of_mem_augmentationIdeal_of_e8Coord_eq
    (mul_mem_augmentationIdeal_left (e8_mem_augmentationIdeal 1) (u8 3))
    (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (e8_mem_augmentationIdeal 2))
      (e8_mem_augmentationIdeal 4)) (e8_mem_augmentationIdeal 6))
    (funext fun k ↦ ?_)
  conv_lhs => rw [← z8_zero, u8_eq_sum_e8, Finset.sum_mul]
  rw [map_sum, Finset.sum_apply]
  simp only [smul_mul_assoc, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    e8Coord_mul_z8, e8Coord_e8, Fin.sum_univ_seven]
  fin_cases k <;> decide

/-- Every `v8 l` belongs to `augmentationIdealPow ℤ (Quandle.Dihedral 8) 3`. -/
theorem v8_mem_augmentationIdealPow_three (l : Fin 6) :
    v8 l ∈ augmentationIdealPow ℤ (Quandle.Dihedral 8) 3 := by
  have humem : ∀ (m : Fin 6) (j : ZMod 8),
      u8 m * e8 j ∈ augmentationIdealPow ℤ (Quandle.Dihedral 8) 3 := fun m j ↦ by
    rw [augmentationIdealPow_succ_succ]
    exact mul_mem_mulSubmodule (u8_mem_augmentationIdealPow_two m) (e8_mem_augmentationIdeal j)
  have hu01 : u8 0 * e8 2 = v8 0 := by
    have h := u8_mul_e8_eval 0 1 1 0 0 0 0 0 rfl rfl rfl rfl rfl rfl
    simp only [z8_fin3_1, one_smul, zero_smul, add_zero] at h
    exact h
  have hu02 : u8 0 * e8 3 = v8 0 + v8 1 := by
    have h := u8_mul_e8_eval 0 2 1 1 0 0 0 0 rfl rfl rfl rfl rfl rfl
    simp only [z8_fin3_2, one_smul, zero_smul, add_zero] at h
    exact h
  have hu10 : u8 1 * e8 1 = -(3 : ℤ) • v8 1 + (3 : ℤ) • v8 2 + v8 3 + v8 5 := by
    have h := u8_mul_e8_eval 1 0 0 (-3) 3 1 0 1 rfl rfl rfl rfl rfl rfl
    simp only [z8_fin3_0, neg_smul, one_smul, zero_smul, zero_add, add_zero] at h
    rw [h]
    abel
  have hu11 : u8 1 * e8 2 = v8 3 := by
    have h := u8_mul_e8_eval 1 1 0 0 0 1 0 0 rfl rfl rfl rfl rfl rfl
    simp only [z8_fin3_1, one_smul, zero_smul, zero_add, add_zero] at h
    exact h
  have hu12 : u8 1 * e8 3 = -v8 1 + v8 2 := by
    have h := u8_mul_e8_eval 1 2 0 (-1) 1 0 0 0 rfl rfl rfl rfl rfl rfl
    simp only [z8_fin3_2, neg_smul, one_smul, zero_smul, zero_add, add_zero] at h
    exact h
  have hu20 : u8 2 * e8 1 = v8 0 + (2 : ℤ) • v8 1 - (2 : ℤ) • v8 3 + v8 4 := by
    have h := u8_mul_e8_eval 2 0 1 2 0 (-2) 1 0 rfl rfl rfl rfl rfl rfl
    simp only [z8_fin3_0, one_smul, neg_smul, zero_smul, add_zero] at h
    rw [h]
    abel
  fin_cases l
  · change v8 0 ∈ _; rw [← hu01]; exact humem 0 2
  · change v8 1 ∈ _; rw [show v8 1 = u8 0 * e8 3 - u8 0 * e8 2 by rw [hu02, hu01]; abel]
    exact Submodule.sub_mem _ (humem 0 3) (humem 0 2)
  · change v8 2 ∈ _
    rw [show v8 2 = u8 1 * e8 3 + u8 0 * e8 3 - u8 0 * e8 2 by rw [hu12, hu02, hu01]; abel]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (humem 1 3) (humem 0 3)) (humem 0 2)
  · change v8 3 ∈ _; rw [← hu11]; exact humem 1 2
  · change v8 4 ∈ _
    rw [show v8 4 = u8 2 * e8 1 - u8 0 * e8 2 - (2 : ℤ) • (u8 0 * e8 3 - u8 0 * e8 2) +
        (2 : ℤ) • (u8 1 * e8 2) by rw [hu20, hu01, hu02, hu11]; abel]
    exact Submodule.add_mem _
      (Submodule.sub_mem _ (Submodule.sub_mem _ (humem 2 1) (humem 0 2))
        (Submodule.smul_mem _ 2 (Submodule.sub_mem _ (humem 0 3) (humem 0 2))))
      (Submodule.smul_mem _ 2 (humem 1 2))
  · change v8 5 ∈ _
    rw [show v8 5 = u8 1 * e8 1 - (3 : ℤ) • (u8 1 * e8 3) - u8 1 * e8 2 by
      rw [hu10, hu12, hu11]; abel]
    exact Submodule.sub_mem _
      (Submodule.sub_mem _ (humem 1 1) (Submodule.smul_mem _ 3 (humem 1 3))) (humem 1 2)

/-- Exact characterization of `Δ³(ℤ[R₈])` as the `ℤ`-span of `v8`. -/
theorem augmentationIdealPow_dihedralEight_three_eq_span :
    augmentationIdealPow ℤ (Quandle.Dihedral 8) 3 = Submodule.span ℤ (Set.range v8) := by
  have hpow3 :
      augmentationIdealPow ℤ (Quandle.Dihedral 8) 3 =
        Submodule.span ℤ
          (Set.range fun p : Fin 6 × Fin 3 ↦
            u8 p.1 * dihedralElem ℤ 8 ((p.2.1 + 1 : ℕ) : ZMod 8)) := by
    rw [augmentationIdealPow_succ_succ, augmentationIdealPow_dihedralEight_two_eq_span]
    exact mulSubmodule_augmentationIdeal_dihedral_two_mul (R := ℤ) (k := 4) (by decide)
      u8 u8_mem_augmentationIdeal
  rw [hpow3]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨m, j⟩, rfl⟩
    dsimp only
    have hmj : u8 m * dihedralElem ℤ 8 ((j.1 + 1 : ℕ) : ZMod 8) =
        u8 m * e8 (z8 ⟨j.1, by omega⟩) := rfl
    rw [hmj, u8_mul_e8_eq_sum_v8]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    have hl := v8_mem_augmentationIdealPow_three l
    rwa [hpow3] at hl

/-- The six generators `v8` (`v₁..v₆`) are `ℤ`-linearly independent. -/
theorem linearIndependent_v8 : LinearIndependent ℤ v8 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h0 := e8Coord_sum6_apply hc 0
  have h1 := e8Coord_sum6_apply hc 1
  have h2 := e8Coord_sum6_apply hc 2
  have h3 := e8Coord_sum6_apply hc 3
  have h4 := e8Coord_sum6_apply hc 4
  have h5 := e8Coord_sum6_apply hc 5
  simp only [e8Coord_v8] at h0 h1 h2 h3 h4 h5
  change c 0 * 1 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 at h0
  change c 0 * (-1) + c 1 * 1 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 at h1
  change c 0 * 1 + c 1 * (-1) + c 2 * (-1) + c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 at h2
  change c 0 * 1 + c 1 * (-2) + c 2 * (-1) + c 3 * (-2) + c 4 * 0 + c 5 * 0 = 0 at h3
  change c 0 * (-1) + c 1 * 2 + c 2 * 2 + c 3 * 0 + c 4 * (-4) + c 5 * 0 = 0 at h4
  change c 0 * 1 + c 1 * 1 + c 2 * (-2) + c 3 * 0 + c 4 * (-4) + c 5 * 8 = 0 at h5
  have hc0 : c 0 = 0 := by omega
  have hc1 : c 1 = 0 := by omega
  have hc2 : c 2 = 0 := by omega
  have hc3 : c 3 = 0 := by omega
  have hc4 : c 4 = 0 := by omega
  have hc5 : c 5 = 0 := by omega
  fin_cases l <;> assumption

/-- Explicit `ℤ`-basis `B₃` of `augmentationIdealPow ℤ (Quandle.Dihedral 8) 3`. -/
noncomputable def delta3Basis :
    Module.Basis (Fin 6) ℤ (augmentationIdealPow ℤ (Quandle.Dihedral 8) 3) :=
  (Module.Basis.span linearIndependent_v8).map
    (LinearEquiv.ofEq _ _ augmentationIdealPow_dihedralEight_three_eq_span.symm)

/-- Evaluating `delta3Basis` at `l : Fin 6` gives `v8 l`. -/
@[simp, grind =] theorem delta3Basis_apply (l : Fin 6) :
    ((delta3Basis l : augmentationIdealPow ℤ (Quandle.Dihedral 8) 3) :
        QuandleRing ℤ (Quandle.Dihedral 8)) = v8 l := by
  rw [delta3Basis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply]

/-- Exact presentation of `v₁ = v8 0` in terms of `u8`: `u₁ + u₃ + 2u₄ - u₅ - u₆`. -/
theorem v8_zero_eq :
    v8 0 = u8 0 + u8 2 + (2 : ℤ) • u8 3 - u8 4 - u8 5 := by
  have h := v8_eval 0 1 0 1 2 (-1) (-1) rfl rfl rfl rfl rfl rfl
  simp only [one_smul, zero_smul, neg_smul, add_zero] at h
  rw [h]
  abel

/-- Exact presentation of `v₂ = v8 1` in terms of `u8`: `u₂ - u₃ - 3u₄ + 2u₅ + 2u₆`. -/
theorem v8_one_eq :
    v8 1 = u8 1 - u8 2 - (3 : ℤ) • u8 3 + (2 : ℤ) • u8 4 + (2 : ℤ) • u8 5 := by
  have h := v8_eval 1 0 1 (-1) (-3) 2 2 rfl rfl rfl rfl rfl rfl
  simp only [one_smul, zero_smul, neg_smul, zero_add] at h
  rw [h]
  abel

/-- Exact presentation of `v₃ = v8 2` in terms of `u8`: `-u₃ - 2u₄ + 2u₅ + u₆`. -/
theorem v8_two_eq :
    v8 2 = -u8 2 - (2 : ℤ) • u8 3 + (2 : ℤ) • u8 4 + u8 5 := by
  have h := v8_eval 2 0 0 (-1) (-2) 2 1 rfl rfl rfl rfl rfl rfl
  simp only [one_smul, zero_smul, neg_smul, zero_add] at h
  rw [h]
  abel

/-- Exact presentation of `v₄ = v8 3` in terms of `u8`: `-2u₄ + u₆`. -/
theorem v8_three_eq :
    v8 3 = -(2 : ℤ) • u8 3 + u8 5 := by
  have h := v8_eval 3 0 0 0 (-2) 0 1 rfl rfl rfl rfl rfl rfl
  simp only [one_smul, zero_smul, neg_smul, zero_add, add_zero] at h
  rw [h]
  abel

/-- Exact presentation of `v₅ = v8 4` in terms of `u8`: `-4u₅ - 2u₆`. -/
theorem v8_four_eq :
    v8 4 = -(4 : ℤ) • u8 4 - (2 : ℤ) • u8 5 := by
  have h := v8_eval 4 0 0 0 0 (-4) (-2) rfl rfl rfl rfl rfl rfl
  simp only [zero_smul, neg_smul, zero_add] at h
  rw [h]
  abel

/-- Exact presentation of `v₆ = v8 5` in terms of `u8`: `2u₆`. -/
theorem v8_five_eq :
    v8 5 = (2 : ℤ) • u8 5 := by
  have h := v8_eval 5 0 0 0 0 0 2 rfl rfl rfl rfl rfl rfl
  simp only [zero_smul, zero_add] at h
  exact h

end BasesDelta2AndDelta3

/-! ### Quotient Isomorphism, Order `16`, and Counterexample -/

section QuotientAndCounterexample

/-- Explicit `ℤ`-linear quotient map `Δ²(ℤ[R₈]) →ₗ[ℤ] ZMod 4 × ZMod 4` sending an element with
`delta2Basis`-coordinates `(x₀, x₁, x₂, x₃, x₄, x₅)` to
`(-x₁ + x₃ + 2x₅, -x₀ + 2x₂ + x₄)` modulo `4`. -/
noncomputable def delta2QuotMap :
    augmentationIdealPow ℤ (Quandle.Dihedral 8) 2 →ₗ[ℤ] ZMod 4 × ZMod 4 :=
  LinearMap.comp
    { toFun := fun x : Fin 6 →₀ ℤ ↦
        ((-x 1 + x 3 + 2 * x 5 : ℤ), (-x 0 + 2 * x 2 + x 4 : ℤ))
      map_add' := fun x y ↦ by
        ext <;> simp only [Finsupp.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
          push_cast <;> ring
      map_smul' := fun r x ↦ by ext <;> simp [zsmul_eq_mul] <;> ring }
    delta2Basis.repr.toLinearMap

/-- Evaluation formula for `delta2QuotMap` in `delta2Basis` coordinates. -/
theorem delta2QuotMap_apply (w : augmentationIdealPow ℤ (Quandle.Dihedral 8) 2) :
    delta2QuotMap w =
      (((-(delta2Basis.repr w 1) + delta2Basis.repr w 3 + 2 * delta2Basis.repr w 5 : ℤ) : ZMod 4),
        ((-(delta2Basis.repr w 0) + 2 * delta2Basis.repr w 2 + delta2Basis.repr w 4 : ℤ) :
          ZMod 4)) :=
  rfl

private noncomputable def v8InDelta2 (l : Fin 6) :
    augmentationIdealPow ℤ (Quandle.Dihedral 8) 2 :=
  ∑ m : Fin 6, vInU l.1 m.1 • delta2Basis m

private lemma coe_v8InDelta2 (l : Fin 6) :
    ((v8InDelta2 l : augmentationIdealPow ℤ (Quandle.Dihedral 8) 2) :
        QuandleRing ℤ (Quandle.Dihedral 8)) = v8 l := by
  rw [v8InDelta2, v8_eq_sum_u8, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, delta2Basis_apply]

private lemma repr_v8InDelta2 (l m : Fin 6) :
    delta2Basis.repr (v8InDelta2 l) m = vInU l.1 m.1 := by
  rw [v8InDelta2, delta2Basis.repr_sum_self]

private lemma delta2QuotMap_v8InDelta2 (l : Fin 6) : delta2QuotMap (v8InDelta2 l) = 0 := by
  rw [delta2QuotMap_apply]
  simp only [repr_v8InDelta2]
  fin_cases l <;> decide

/-- `delta2QuotMap` is surjective onto `ZMod 4 × ZMod 4`. -/
theorem surjective_delta2QuotMap : Function.Surjective delta2QuotMap := by
  rintro ⟨a, b⟩
  refine ⟨(a.val : ℤ) • delta2Basis 3 + (b.val : ℤ) • delta2Basis 4, ?_⟩
  rw [delta2QuotMap_apply]
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
  ext <;> norm_num

private lemma repr_add_smul_v8 (x : augmentationIdealPow ℤ (Quandle.Dihedral 8) 2)
    (a : ℤ) (l m : Fin 6) :
    delta2Basis.repr (x + a • v8InDelta2 l) m =
      delta2Basis.repr x m + a * vInU l.1 m.1 := by
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, repr_v8InDelta2]

private lemma repr_sub_smul_v8 (x : augmentationIdealPow ℤ (Quandle.Dihedral 8) 2)
    (a : ℤ) (l m : Fin 6) :
    delta2Basis.repr (x - a • v8InDelta2 l) m =
      delta2Basis.repr x m - a * vInU l.1 m.1 := by
  simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, repr_v8InDelta2]

/-- The kernel of `delta2QuotMap` is `Δ³(ℤ[R₈])` pulled back to `Δ²(ℤ[R₈])`. -/
theorem ker_delta2QuotMap_eq :
    LinearMap.ker delta2QuotMap =
      (augmentationIdealPow ℤ (Quandle.Dihedral 8) 3).comap
        (augmentationIdealPow ℤ (Quandle.Dihedral 8) 2).subtype := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker] at hw
    rw [Submodule.mem_comap, Submodule.coe_subtype,
      augmentationIdealPow_dihedralEight_three_eq_span]
    let c := fun m ↦ delta2Basis.repr w m
    let z : augmentationIdealPow ℤ (Quandle.Dihedral 8) 2 :=
      w - c 0 • v8InDelta2 0 - c 1 • v8InDelta2 1
    let y2 : ℤ := delta2Basis.repr z 2
    let z' : augmentationIdealPow ℤ (Quandle.Dihedral 8) 2 := z + y2 • v8InDelta2 2
    have hz'_ker : delta2QuotMap z' = 0 := by
      simp only [z', z, map_add, map_sub, map_smul, hw, delta2QuotMap_v8InDelta2, smul_zero,
        sub_zero, add_zero]
    have hz'_0 : delta2Basis.repr z' 0 = 0 := by
      dsimp only [z', z, c]
      rw [repr_add_smul_v8, repr_sub_smul_v8, repr_sub_smul_v8]
      norm_num [vInU]
    have hz'_1 : delta2Basis.repr z' 1 = 0 := by
      dsimp only [z', z, c]
      rw [repr_add_smul_v8, repr_sub_smul_v8, repr_sub_smul_v8]
      norm_num [vInU]
    have hz'_2 : delta2Basis.repr z' 2 = 0 := by
      dsimp only [z', y2]
      rw [repr_add_smul_v8]
      norm_num [vInU]
    have h4dvd4 : (4 : ℤ) ∣ delta2Basis.repr z' 4 := by
      have hsnd := congrArg Prod.snd hz'_ker
      rw [delta2QuotMap_apply] at hsnd
      simp only [hz'_0, hz'_2, neg_zero, mul_zero, zero_add, Prod.snd_zero] at hsnd
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hsnd
    obtain ⟨k4, hk4⟩ := h4dvd4
    let z'' : augmentationIdealPow ℤ (Quandle.Dihedral 8) 2 := z' + k4 • v8InDelta2 4
    have hz''_ker : delta2QuotMap z'' = 0 := by
      simp only [z'', map_add, map_smul, hz'_ker, delta2QuotMap_v8InDelta2, smul_zero, add_zero]
    have hz''_0 : delta2Basis.repr z'' 0 = 0 := by
      dsimp only [z'']; rw [repr_add_smul_v8, hz'_0]; norm_num [vInU]
    have hz''_1 : delta2Basis.repr z'' 1 = 0 := by
      dsimp only [z'']; rw [repr_add_smul_v8, hz'_1]; norm_num [vInU]
    have hz''_2 : delta2Basis.repr z'' 2 = 0 := by
      dsimp only [z'']; rw [repr_add_smul_v8, hz'_2]; norm_num [vInU]
    have hz''_4 : delta2Basis.repr z'' 4 = 0 := by
      dsimp only [z'']; rw [repr_add_smul_v8, hk4]; norm_num [vInU]; omega
    have h4dvd35 : (4 : ℤ) ∣ delta2Basis.repr z'' 3 + 2 * delta2Basis.repr z'' 5 := by
      have hfst := congrArg Prod.fst hz''_ker
      rw [delta2QuotMap_apply] at hfst
      simp only [hz''_1, neg_zero, zero_add, Prod.fst_zero] at hfst
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hfst
    obtain ⟨k6, hk6⟩ := h4dvd35
    let a3 : ℤ := delta2Basis.repr z'' 5 - 2 * k6
    have hz''_eq : z'' = a3 • v8InDelta2 3 + k6 • v8InDelta2 5 := by
      apply delta2Basis.repr.injective
      ext m
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, repr_v8InDelta2]
      fin_cases m
      · change delta2Basis.repr z'' 0 = _; rw [hz''_0]; norm_num [vInU]
      · change delta2Basis.repr z'' 1 = _; rw [hz''_1]; norm_num [vInU]
      · change delta2Basis.repr z'' 2 = _; rw [hz''_2]; norm_num [vInU]
      · change delta2Basis.repr z'' 3 = _; norm_num [vInU]; dsimp only [a3]; omega
      · change delta2Basis.repr z'' 4 = _; rw [hz''_4]; norm_num [vInU]
      · change delta2Basis.repr z'' 5 = _; norm_num [vInU]; dsimp only [a3]; omega
    have hw_span : w ∈ Submodule.span ℤ (Set.range v8InDelta2) := by
      have hw_eq :
          w = c 0 • v8InDelta2 0 + c 1 • v8InDelta2 1 - y2 • v8InDelta2 2 - k4 • v8InDelta2 4 +
            (a3 • v8InDelta2 3 + k6 • v8InDelta2 5) := by
        have hsub : w = z'' + c 0 • v8InDelta2 0 + c 1 • v8InDelta2 1 - y2 • v8InDelta2 2 -
            k4 • v8InDelta2 4 := by
          dsimp only [z'', z', z]
          abel
        change w = _ at hsub
        rw [hsub]
        conv_lhs => rw [hz''_eq]
        abel
      rw [hw_eq]
      have hv : ∀ l : Fin 6, v8InDelta2 l ∈ Submodule.span ℤ (Set.range v8InDelta2) :=
        fun l ↦ Submodule.subset_span ⟨l, rfl⟩
      exact Submodule.add_mem _
        (Submodule.sub_mem _
          (Submodule.sub_mem _
            (Submodule.add_mem _
              (Submodule.smul_mem _ _ (hv 0))
              (Submodule.smul_mem _ _ (hv 1)))
            (Submodule.smul_mem _ _ (hv 2)))
          (Submodule.smul_mem _ _ (hv 4)))
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (hv 3))
          (Submodule.smul_mem _ _ (hv 5)))
    refine Submodule.span_induction (fun _ ⟨l, hl⟩ ↦ ?_) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ Submodule.smul_mem _ r ha) hw_span
    rw [← hl, coe_v8InDelta2]
    exact Submodule.subset_span ⟨l, rfl⟩
  · intro w hw
    rw [Submodule.mem_comap, Submodule.coe_subtype,
      augmentationIdealPow_dihedralEight_three_eq_span] at hw
    have hmap :
        (w : QuandleRing ℤ (Quandle.Dihedral 8)) ∈
          Submodule.map (augmentationIdealPow ℤ (Quandle.Dihedral 8) 2).subtype
            (Submodule.span ℤ (Set.range v8InDelta2)) := by
      rw [Submodule.map_span]
      have hrange :
          (augmentationIdealPow ℤ (Quandle.Dihedral 8) 2).subtype '' Set.range v8InDelta2 =
            Set.range v8 := by
        ext x
        simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype]
        constructor
        · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
          exact ⟨l, (coe_v8InDelta2 l).symm⟩
        · rintro ⟨l, rfl⟩
          exact ⟨v8InDelta2 l, ⟨l, rfl⟩, coe_v8InDelta2 l⟩
      rw [hrange]
      exact hw
    obtain ⟨w', hw', hweq⟩ := hmap
    have hw_eq : w = w' := Subtype.ext hweq.symm
    rw [hw_eq, LinearMap.mem_ker]
    refine Submodule.span_induction (fun _ ⟨l, hl⟩ ↦ hl ▸ delta2QuotMap_v8InDelta2 l)
      (map_zero delta2QuotMap)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hw'

/-- Explicit `ℤ`-linear equivalence `Δ²(ℤ[R₈]) / Δ³(ℤ[R₈]) ≃ₗ[ℤ] ZMod 4 × ZMod 4`. -/
noncomputable def augmentationIdealQuotientDihedralEightLinearEquiv :
    augmentationIdealQuotient ℤ (Quandle.Dihedral 8) 2 ≃ₗ[ℤ] ZMod 4 × ZMod 4 :=
  (Submodule.quotEquivOfEq _ _ ker_delta2QuotMap_eq.symm).trans
    (delta2QuotMap.quotKerEquivOfSurjective surjective_delta2QuotMap)

/-- Explicit additive group isomorphism `Δ²(ℤ[R₈]) / Δ³(ℤ[R₈]) ≃+ ZMod 4 × ZMod 4`. -/
noncomputable def augmentationIdealQuotientDihedralEightEquiv :
    augmentationIdealQuotient ℤ (Quandle.Dihedral 8) 2 ≃+ ZMod 4 × ZMod 4 :=
  augmentationIdealQuotientDihedralEightLinearEquiv.toAddEquiv

/-- The consecutive quotient `Δ²(ℤ[R₈]) / Δ³(ℤ[R₈])` has cardinality `16`. -/
theorem card_augmentationIdealQuotient_dihedralEight :
    Nat.card (augmentationIdealQuotient ℤ (Quandle.Dihedral 8) 2) = 16 := by
  rw [Nat.card_congr augmentationIdealQuotientDihedralEightEquiv.toEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card, ZMod.card]

/-- Refutation of the even-order Bardakov--Passi--Singh conjecture
(`DihedralAugmentationConjectureEven`) at `n = 8` and `k = 2`. -/
theorem not_dihedralAugmentationConjectureEven : ¬ DihedralAugmentationConjectureEven := by
  intro hconj
  have h16 := card_augmentationIdealQuotient_dihedralEight
  have h8 := hconj 8 (by decide) ⟨4, rfl⟩ 2 (by decide)
  omega

/-- Refutation of the Bardakov--Passi--Singh conjecture (`DihedralAugmentationConjecture`)
at `n = 8` and `k = 2`. -/
theorem not_dihedralAugmentationConjecture : ¬ DihedralAugmentationConjecture :=
  fun h ↦ not_dihedralAugmentationConjectureEven h.2

end QuotientAndCounterexample

end Papers.arxiv_2205_15024
