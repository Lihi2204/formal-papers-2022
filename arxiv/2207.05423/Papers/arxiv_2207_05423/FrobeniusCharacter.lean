module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Ikenmeyer, Igor Pak, and Greta Panova, "Positivity of the Symmetric Group Characters
Is as Hard as the Polynomial Time Hierarchy", arXiv:2207.05423 (IMRN 2023,
https://doi.org/10.1093/imrn/rnad273), https://arxiv.org/abs/2207.05423. Original paper copyright
(c) 2022-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_05423.OrderedSetPartition
public import Papers.arxiv_2207_05423.CharDiffComplexity
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Frobenius Character Formula via Ordered Set Partitions

This file formalizes the representation-theoretic bridge between symmetric group character values
`TauCeti.spechtCharValue` and counts of ordered set partitions `orderedSetPartitionCount`, via
the Jacobi--Trudi identity paired against power-sum symmetric polynomials under the Hall inner
product.

## Main declarations

* `shiftedBinSizes`: shifted bin sizes `λ_i + σ(i) - i`.
* `spechtCharValue_eq_sum_sign_orderedSetPartitionCount`: the Frobenius character formula
  expressing `TauCeti.spechtCharValue` as a signed sum of ordered set partition counts over
  shifted bin sizes.
* `spechtCharValue_scaled_eq_orderedSetPartitionCount`: scaling a positive pair `(a, b)` by
  `p = b.length + 1` realizes `orderedSetPartitionCount a (b.map Int.ofNat)` as a single
  character value.
* `spechtCharValue_scaled_shift` and `spechtCharValue_scaled_shift_of_sorted`: scaling by
  `p = b.length + 1` and shifting the first two items by `+1` and `-1` expresses
  `TauCeti.spechtCharValue` as a difference of sums of ordered set partition counts (using sorted
  `b`).
* `charDiffLists` (from `CharDiffComplexity.lean`) and `spechtCharValue_charDiffLists`: explicit
  polynomial-time construction realizing
  `orderedSetPartitionCount c (2 :: 4 :: d) - orderedSetPartitionCount c (1 :: 5 :: d)` as a
  single Specht character value of size `≤ 6 * (d.length + 3) * c.sum`, with TM2 polynomial-time
  complexity bounds in both unary and binary encodings.

## Source correspondence

Formalizes Section 2.1–2.2 (`\eqref{eq:char_jt}`), Section 4.1, and the unnumbered proposition
in Section 5.3
of `arXiv:2207.05423` (`main.tex`).

## Formalization notes

* In `\label{p:char-part2}` (lines 567 and 576 of `main.tex`), the second sum on the right-hand
  side depends on the ordering of `b`, so the claim "Without loss of generality, assume
  `b_1 ≥ b_2 ≥ ...`" does not hold for unsorted `b`. Here `spechtCharValue_scaled_shift` uses
  `bSorted := b.mergeSort (· ≥ ·)` on the right-hand side,
  `spechtCharValue_scaled_shift_of_sorted` specializes to sorted `b`, and
  `spechtCharValue_scaled_shift_unsorted_counterexample` proves that `a = [1, 2]`, `b = [1, 2]`
  gives character value `0` while the unsorted right-hand side evaluates to `-1`.
* In the proof of `\label{p:char-part3}` (line 593 of `main.tex`), taking `m = max(c, d) + 4`
  yields `m - 3 = 2` when `c = [1, 1, 1, 1, 1, 1]` and `d = []`, allowing the item `m - 3` to
  fit into the bin of size `2`. Using `m = max(c, dPos) + 5` ensures `m - 3 ≥ 3 > 2` in all cases
  (see `charDiffLists` and `spechtCharValue_charDiffLists`).
* Complexity of `charDiffLists` (`CharDiffComplexity.lean`):
  `computableInPolyTime_charDiffLists_unary` and `computableInPolyTime_charDiffLists_binary` prove
  that `charDiffLists` is computable in TM2 polynomial time under both unary and binary list
  encodings, whereas `not_computableInTime_linear_charDiffLists_unary` and
  `not_computableInTime_linear_charDiffLists_binary` show it is not computable in TM2 linear
  time due to the size blowup from scaling by `p = b.length + 1`. When `d` is weakly
  decreasing, `charDiffLists_eq_of_pairwise` equates `charDiffLists` to the single-pass sorted
  variant `charDiffListsOfSorted`.
-/

public section

namespace Papers.arxiv_2207_05423

open Equiv Finset

/-! ### The Frobenius character formula -/

/-- The shifted bin sizes `(lam_i + σ(i) - i)_{0 ≤ i < ℓ}` appearing in the Jacobi--Trudi /
Frobenius character formula for a partition `lam` and permutation `σ ∈ S_ℓ`. -/
def shiftedBinSizes {n : ℕ} (lam : n.Partition) (ℓ : ℕ) (σ : Equiv.Perm (Fin ℓ)) : List ℤ :=
  List.ofFn fun i : Fin ℓ ↦
    ((partitionPartsList lam).getD i.1 0 : ℤ) + (σ i : ℤ) - (i : ℤ)

theorem shiftedBinSizes_def {n : ℕ} (lam : n.Partition) (ℓ : ℕ) (σ : Equiv.Perm (Fin ℓ)) :
    shiftedBinSizes lam ℓ σ =
      List.ofFn fun i : Fin ℓ ↦
        ((partitionPartsList lam).getD i.1 0 : ℤ) + (σ i : ℤ) - (i : ℤ) := by rfl

@[simp, grind =]
theorem shiftedBinSizes_length {n : ℕ} (lam : n.Partition) (ℓ : ℕ) (σ : Equiv.Perm (Fin ℓ)) :
    (shiftedBinSizes lam ℓ σ).length = ℓ := by rw [shiftedBinSizes_def, List.length_ofFn]

@[simp, grind =]
theorem shiftedBinSizes_getElem {n : ℕ} (lam : n.Partition) (ℓ : ℕ) (σ : Equiv.Perm (Fin ℓ))
    (i : ℕ) (hi : i < (shiftedBinSizes lam ℓ σ).length) :
    (shiftedBinSizes lam ℓ σ)[i] =
      ((partitionPartsList lam).getD i 0 : ℤ) + (σ ⟨i, by simpa using hi⟩ : ℤ) - (i : ℤ) := by
  simp [shiftedBinSizes_def]

private theorem sum_getD_eq_sum {l : List ℕ} {ℓ : ℕ} (hℓ : l.length ≤ ℓ) :
    (∑ i : Fin ℓ, l.getD i.1 0) = l.sum := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ l.getD i 0) ℓ,
    ← Finset.sum_subset (Finset.range_subset_range.mpr hℓ)]
  · rw [← Fin.sum_univ_eq_sum_range (fun i ↦ l.getD i 0) l.length, ← Fin.sum_univ_getElem l]
    exact Finset.sum_congr rfl fun i _ ↦ List.getD_eq_getElem l 0 i.isLt
  · intro i _ hi
    exact List.getD_eq_default l 0 (by simpa [Finset.mem_range] using hi)

/-- **Frobenius character formula** (arbitrary cycle-type partition `μ` with cycle-length list `α`):
for `lam.parts.card ≤ ℓ`,
`χ^lam(μ) = ∑_{σ ∈ S_ℓ} sign(σ) · orderedSetPartitionCount α (lam + σ - id)`. -/
theorem spechtCharValue_eq_sum_sign_orderedSetPartitionCount_of_parts {n : ℕ}
    (lam μ : n.Partition) {ℓ : ℕ} (hℓ : lam.parts.card ≤ ℓ)
    {α : List ℕ} (hα : Multiset.ofList α = μ.parts) :
    TauCeti.spechtCharValue lam μ =
      ∑ σ : Equiv.Perm (Fin ℓ),
        (Equiv.Perm.sign σ : ℤ) * (orderedSetPartitionCount α (shiftedBinSizes lam ℓ σ) : ℤ) := by
  classical
  have hlam_n : lam.parts.card ≤ Fintype.card (Fin n) := by simpa using lam.card_parts_le
  let T : Equiv.Perm (Fin ℓ) → MvPolynomial (Fin n) ℤ := fun σ ↦
    ∏ i : Fin ℓ, TauCeti.hsymmInt (Fin n) ℤ
      (((partitionPartsList lam).getD i.1 0 : ℤ) + (σ i : ℤ) - (i : ℤ))
  obtain ⟨π, hπ⟩ := (TauCeti.partitionEquivConjClasses n μ).exists_rep
  have hπα : Multiset.ofList α = π.partition.parts := by
    have h1 := TauCeti.parts_partitionEquivConjClasses_symm_mk n π
    rw [hπ, Equiv.symm_apply_apply] at h1
    exact hα.trans h1
  have hT_mem_and_inner : ∀ σ : Equiv.Perm (Fin ℓ),
      ∃ hmem : T σ ∈ TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ n,
        TauCeti.hallInner (Fin n) ℤ n
          ⟨MvPolynomial.psumPart (Fin n) ℤ μ,
            TauCeti.psumPart_mem_symmetricHomogeneousSubmodule ℤ μ⟩
          ⟨T σ, hmem⟩ = (orderedSetPartitionCount α (shiftedBinSizes lam ℓ σ) : ℤ) := by
    intro σ
    by_cases hneg : ∃ i : Fin ℓ,
        ((partitionPartsList lam).getD i.1 0 : ℤ) + (σ i : ℤ) - (i : ℤ) < 0
    · obtain ⟨i₀, hi₀⟩ := hneg
      have hT0 : T σ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (TauCeti.hsymmInt_of_neg hi₀)
      refine ⟨hT0 ▸ Submodule.zero_mem _, ?_⟩
      have hsub0 : (⟨T σ, hT0 ▸ Submodule.zero_mem _⟩ :
          TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ n) = 0 := Subtype.ext hT0
      rw [hsub0, map_zero]
      symm; norm_cast
      refine orderedSetPartitionCount_eq_zero_of_neg
        ⟨((partitionPartsList lam).getD i₀.1 0 : ℤ) + (σ i₀ : ℤ) - (i₀ : ℤ), ?_, hi₀⟩
      rw [shiftedBinSizes_def, List.mem_ofFn]; exact ⟨i₀, rfl⟩
    · push Not at hneg
      let c : Fin ℓ → ℕ := fun i ↦
        (((partitionPartsList lam).getD i.1 0 : ℤ) + (σ i : ℤ) - (i : ℤ)).toNat
      have hc_cast : ∀ i : Fin ℓ, (c i : ℤ) =
          ((partitionPartsList lam).getD i.1 0 : ℤ) + (σ i : ℤ) - (i : ℤ) := fun i ↦
        Int.toNat_of_nonneg (hneg i)
      have hc_sum : (∑ i : Fin ℓ, c i) = n := by
        have hsum_z : ((∑ i : Fin ℓ, c i : ℕ) : ℤ) = (n : ℤ) := by
          rw [Nat.cast_sum]
          simp_rw [hc_cast, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [Equiv.sum_comp σ (fun i : Fin ℓ ↦ (i : ℤ)),
            ← Nat.cast_sum, sum_getD_eq_sum (by simpa using hℓ), partitionPartsList_sum,
            add_sub_cancel_right]
        exact Int.ofNat.inj hsum_z
      let cList : List ℕ := List.ofFn c
      have hcList_sum : cList.sum = n := by rw [List.sum_ofFn, hc_sum]
      let cPos : List ℕ := cList.filter (fun x ↦ decide (0 < x))
      have hcPos_pos : ∀ x ∈ cPos, 0 < x := fun x hx ↦ by
        simpa [cPos] using (List.mem_filter.mp hx).2
      have hcPos_sum : cPos.sum = n := (sum_filter_pos_nat cList).trans hcList_sum
      let ν : n.Partition := hcPos_sum ▸ partitionOfPosList cPos hcPos_pos
      have hν_parts : ν.parts = Multiset.ofList cPos := by
        have heq : ∀ (m : ℕ) (p : m.Partition) (hm : m = n), (hm ▸ p).parts = p.parts := by
          rintro m p rfl; rfl
        exact heq cPos.sum (partitionOfPosList cPos hcPos_pos) hcPos_sum
      have hT_eq : T σ = MvPolynomial.hsymmPart (Fin n) ℤ ν := by
        have h1 : T σ = ∏ i : Fin ℓ, MvPolynomial.hsymm (Fin n) ℤ (c i) :=
          Finset.prod_congr rfl fun i _ ↦ TauCeti.hsymmInt_of_nonneg (hneg i)
        rw [h1, MvPolynomial.hsymmPart, hν_parts, Multiset.map_coe, Multiset.prod_coe]
        have h2 : (∏ i : Fin ℓ, MvPolynomial.hsymm (Fin n) ℤ (c i)) =
            (cList.map (MvPolynomial.hsymm (Fin n) ℤ)).prod := by
          rw [← List.prod_ofFn]; simp [cList, List.map_ofFn, Function.comp_def]
        rw [h2]
        have hprod_filt : ∀ l : List ℕ,
            (l.map (MvPolynomial.hsymm (Fin n) ℤ)).prod =
              ((l.filter (fun x ↦ decide (0 < x))).map (MvPolynomial.hsymm (Fin n) ℤ)).prod := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih =>
            by_cases hx : 0 < x
            · simp [hx, ih]
            · have hx0 : x = 0 := by omega
              simp [hx0, ih]
        exact hprod_filt cList
      refine ⟨hT_eq ▸ TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule ν, ?_⟩
      have hsub : (⟨T σ, hT_eq ▸ TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule ν⟩ :
          TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ n) =
          ⟨MvPolynomial.hsymmPart (Fin n) ℤ ν,
            TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule ν⟩ := Subtype.ext hT_eq
      rw [hsub, TauCeti.hallInner_comm,
        TauCeti.hallInner_hsymmPart_left ν (by simpa using ν.card_parts_le)]
      change (MvPolynomial.psumPart (Fin n) ℤ μ).coeff (TauCeti.partWeight (Fin n) ν) = _
      rw [TauCeti.psumPart_eq_psumPart_partition ℤ hπ,
        TauCeti.coeff_partWeight_psumPart_partition ℤ π ν (by simpa using ν.card_parts_le)]
      norm_cast
      have hweak := card_fixedPoints_youngSubgroup_of_weakComp π hπα cList hcList_sum
      dsimp only at hweak
      rw [show (hcPos_sum ▸ partitionOfPosList cPos hcPos_pos) = ν from rfl] at hweak
      rw [hweak]; congr 1
      rw [shiftedBinSizes_def]; simp [cList, List.map_ofFn, Function.comp_def, hc_cast]
  have hjt : TauCeti.schurPoly (Fin n) ℤ lam =
      ∑ σ : Equiv.Perm (Fin ℓ), (Equiv.Perm.sign σ : ℤ) • T σ := by
    rw [TauCeti.schurPoly_eq_det_hsymmInt lam hℓ, ← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, YoungDiagram.rowLen_ofPartition,
      ← partitionPartsList_def]
    congr 1; ring
  have hsub_eq : TauCeti.schurPolyBasis (Fin n) ℤ n ⟨lam, hlam_n⟩ =
      ∑ σ : Equiv.Perm (Fin ℓ), (Equiv.Perm.sign σ : ℤ) •
        (⟨T σ, (hT_mem_and_inner σ).choose⟩ :
          TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ n) := by
    refine Subtype.ext ?_
    rw [TauCeti.coe_schurPolyBasis, hjt, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hinner := TauCeti.hallInner_psumPart_schurPolyBasis (σ := Fin n) (R := ℤ) μ ⟨lam, hlam_n⟩
  simp only [Int.cast_id] at hinner
  rw [← hinner, hsub_eq, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, smul_eq_mul, (hT_mem_and_inner σ).choose_spec]

/-- **Proposition `p:char-part`**: Frobenius character formula for a positive cycle-length list `α`
with `α.sum = n` and any `ℓ ≥ lam.parts.card`. -/
theorem spechtCharValue_eq_sum_sign_orderedSetPartitionCount {n : ℕ}
    (lam : n.Partition) {ℓ : ℕ} (hℓ : lam.parts.card ≤ ℓ)
    (α : List ℕ) (hα : ∀ x ∈ α, 0 < x) (hsum : α.sum = n) :
    TauCeti.spechtCharValue lam (hsum ▸ partitionOfPosList α hα) =
      ∑ σ : Equiv.Perm (Fin ℓ),
        (Equiv.Perm.sign σ : ℤ) * (orderedSetPartitionCount α (shiftedBinSizes lam ℓ σ) : ℤ) := by
  refine spechtCharValue_eq_sum_sign_orderedSetPartitionCount_of_parts lam _ hℓ ?_
  cases hsum; rfl

/-- **Frobenius character formula** specialized to `ℓ = lam.parts.card`. -/
theorem spechtCharValue_eq_sum_sign_orderedSetPartitionCount_card {n : ℕ}
    (lam : n.Partition) (α : List ℕ) (hα : ∀ x ∈ α, 0 < x) (hsum : α.sum = n) :
    TauCeti.spechtCharValue lam (hsum ▸ partitionOfPosList α hα) =
      ∑ σ : Equiv.Perm (Fin lam.parts.card),
        (Equiv.Perm.sign σ : ℤ) *
          (orderedSetPartitionCount α (shiftedBinSizes lam lam.parts.card σ) : ℤ) :=
  spechtCharValue_eq_sum_sign_orderedSetPartitionCount lam le_rfl α hα hsum

/-- **Frobenius character formula** evaluated directly at a permutation `π : Equiv.Perm (Fin n)`. -/
theorem spechtChar_eq_sum_sign_orderedSetPartitionCount {n : ℕ}
    (lam : n.Partition) (π : Equiv.Perm (Fin n)) {ℓ : ℕ} (hℓ : lam.parts.card ≤ ℓ)
    {α : List ℕ} (hα : Multiset.ofList α = π.partition.parts) :
    TauCeti.spechtChar lam π =
      ∑ σ : Equiv.Perm (Fin ℓ),
        (Equiv.Perm.sign σ : ℤ) * (orderedSetPartitionCount α (shiftedBinSizes lam ℓ σ) : ℤ) := by
  rw [TauCeti.spechtChar_eq_value]
  refine spechtCharValue_eq_sum_sign_orderedSetPartitionCount_of_parts lam _ hℓ ?_
  rw [TauCeti.parts_partitionEquivConjClasses_symm_mk]
  exact hα

/-! ### Scaling by `p = b.length + 1` (Section 5.3 proposition) -/

private theorem mergeSort_ge_pos {b : List ℕ} (hb : ∀ x ∈ b, 0 < x) :
    ∀ x ∈ b.mergeSort (· ≥ ·), 0 < x := fun x hx ↦
  hb x ((List.mergeSort_perm b _).mem_iff.mp hx)

private theorem map_mul_pairwise {b : List ℕ} {p : ℕ} (hb : b.Pairwise (· ≥ ·)) :
    (b.map (p * ·)).Pairwise (· ≥ ·) :=
  List.pairwise_map.mpr (hb.imp fun h ↦ Nat.mul_le_mul_left p h)

private theorem eq_zero_of_dvd_of_abs_lt {p z : ℤ} (hdvd : p ∣ z) (h1 : -p < z) (h2 : z < p) :
    z = 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hp : 0 < p := by omega
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : k ≤ -1 := by omega
    have hmul : p * k ≤ p * (-1) := Int.mul_le_mul_of_nonneg_left hk1 (le_of_lt hp)
    omega
  · simp
  · have hk1 : 1 ≤ k := by omega
    have hmul : p * 1 ≤ p * k := Int.mul_le_mul_of_nonneg_left hk1 (le_of_lt hp)
    omega

private theorem perm_eq_one_of_dvd_sub {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ))
    (hdvd : ∀ i : Fin ℓ, ((ℓ + 1 : ℕ) : ℤ) ∣ ((σ i : ℤ) - (i : ℤ))) : σ = 1 := by
  ext i
  have hlt1 : (σ i : ℤ) < ℓ := by exact_mod_cast (σ i).isLt
  have hlt2 : (i : ℤ) < ℓ := by exact_mod_cast i.isLt
  have h01 : (0 : ℤ) ≤ (σ i : ℤ) := Int.natCast_nonneg _
  have h02 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
  have h0 := eq_zero_of_dvd_of_abs_lt (hdvd i) (by push_cast; omega) (by push_cast; omega)
  have hval : (σ i : ℤ) = (i : ℤ) := by omega
  exact_mod_cast hval

private theorem orderedSetPartitionCount_eq_zero_of_not_dvd {a : List ℕ} {b : List ℤ} {p : ℕ}
    (ha : ∀ x ∈ a, p ∣ x) {k : ℕ} (hk : k < b.length) (hb : ¬(((p : ℕ) : ℤ) ∣ b[k])) :
    orderedSetPartitionCount a b = 0 := by
  rw [orderedSetPartitionCount_eq_card_assignments, Fintype.card_eq_zero_iff]
  refine ⟨fun f ↦ hb ?_⟩
  have hfk : (∑ j ∈ Finset.univ.filter (fun j ↦ f.1 j = ⟨k, hk⟩), (a[j] : ℤ)) = b[k] :=
    f.2 ⟨k, hk⟩
  rw [← hfk]
  exact Finset.dvd_sum fun j _ ↦ Int.natCast_dvd_natCast.mpr (ha _ (List.getElem_mem j.isLt))

private theorem sum_map_mul_nat (l : List ℕ) (p : ℕ) : (l.map (p * ·)).sum = p * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

/-- **Section 5.3 unnumbered proposition**: scaling positive equal-sum lists `a` and `b` by
`p = b.length + 1` realizes `orderedSetPartitionCount a (b.map Int.ofNat)` as a single Specht
character value `χ^{p · sort(b)}(p · a)`. -/
theorem spechtCharValue_scaled_eq_orderedSetPartitionCount
    (a b : List ℕ) (ha : ∀ x ∈ a, 0 < x) (hb : ∀ x ∈ b, 0 < x) (hsum : a.sum = b.sum) :
    let p := b.length + 1
    let bSorted := b.mergeSort (· ≥ ·)
    let lamList := bSorted.map (p * ·)
    let alphaList := a.map (p * ·)
    have hlamPos : ∀ x ∈ lamList, 0 < x := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Nat.mul_pos (Nat.succ_pos _) (mergeSort_ge_pos hb y hy)
    have halphaPos : ∀ x ∈ alphaList, 0 < x := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Nat.mul_pos (Nat.succ_pos _) (ha y hy)
    have hsumScaled : alphaList.sum = lamList.sum := by
      rw [sum_map_mul_nat, sum_map_mul_nat, hsum, (List.mergeSort_perm b _).sum_eq]
    TauCeti.spechtCharValue (partitionOfPosList lamList hlamPos)
        (hsumScaled ▸ partitionOfPosList alphaList halphaPos) =
      (orderedSetPartitionCount a (b.map Int.ofNat) : ℤ) := by
  intro p bSorted lamList alphaList hlamPos halphaPos hsumScaled
  let lam := partitionOfPosList lamList hlamPos
  have hlamParts : partitionPartsList lam = lamList :=
    partitionPartsList_partitionOfPosList_of_pairwise lamList hlamPos
      (map_mul_pairwise (mergeSort_ge_pairwise b))
  have hlen_b : bSorted.length = b.length := (List.mergeSort_perm b _).length_eq
  have hcard : lam.parts.card = b.length := by
    rw [← partitionPartsList_length, hlamParts]; simpa [lamList] using hlen_b
  rw [spechtCharValue_eq_sum_sign_orderedSetPartitionCount lam (le_of_eq hcard) alphaList
    halphaPos hsumScaled, Finset.sum_eq_single (1 : Equiv.Perm (Fin b.length))]
  · simp only [map_one, Units.val_one, one_mul]; norm_cast
    have hbins : shiftedBinSizes lam b.length 1 =
        (bSorted.map Int.ofNat).map (fun y ↦ (p : ℤ) * y) := by
      refine List.ext_getElem (by simp [hlen_b]) fun i hi₁ hi₂ ↦ ?_
      rw [shiftedBinSizes_getElem, hlamParts]
      have hib : i < bSorted.length := by simpa [hlen_b] using hi₁
      have hil : i < lamList.length := by simpa [lamList] using hib
      rw [List.getD_eq_getElem _ 0 hil]; simp [lamList]
    rw [hbins, orderedSetPartitionCount_map_mul (Nat.succ_pos _)]
    exact orderedSetPartitionCount_perm_right ((List.mergeSort_perm b _).map Int.ofNat)
  · intro σ _ hσ
    suffices hzero : orderedSetPartitionCount alphaList (shiftedBinSizes lam b.length σ) = 0 by
      simp [hzero]
    have hex : ∃ i : Fin b.length, ¬(((p : ℕ) : ℤ) ∣ ((σ i : ℤ) - (i : ℤ))) := by
      by_contra hall; push Not at hall; exact hσ (perm_eq_one_of_dvd_sub σ hall)
    obtain ⟨i, hi⟩ := hex
    refine orderedSetPartitionCount_eq_zero_of_not_dvd (p := p) (k := i.1)
      (fun x hx ↦ by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact dvd_mul_right p y)
      (by simp) ?_
    rw [shiftedBinSizes_getElem, hlamParts]
    have hil : i.1 < lamList.length := by simp [lamList, hlen_b]
    rw [List.getD_eq_getElem _ 0 hil]
    intro hdvd
    refine hi ?_
    have h1 : ((p : ℕ) : ℤ) ∣ (lamList[i.1] : ℤ) := by
      simp only [lamList, List.getElem_map, Nat.cast_mul]; exact dvd_mul_right _ _
    have h2 : ((σ i : ℤ) - (i : ℤ)) =
        ((lamList[i.1] : ℤ) + (σ i : ℤ) - (i : ℤ)) - (lamList[i.1] : ℤ) := by ring
    rw [h2]; exact dvd_sub hdvd h1
  · intro h1; exact absurd (Finset.mem_univ _) h1

/-! ### Lemma `p:char-part2`: scaled shift and difference of ordered set partition counts -/

private theorem perm_eq_swap_succ_of_mod {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ))
    {t r : Fin ℓ} (htr : t ≠ r)
    (ht : ((ℓ + 1 : ℕ) : ℤ) ∣ ((σ t : ℤ) - (t : ℤ) - 1))
    (hother : ∀ i : Fin ℓ, i ≠ t → i ≠ r → ((ℓ + 1 : ℕ) : ℤ) ∣ ((σ i : ℤ) - (i : ℤ))) :
    r.1 = t.1 + 1 ∧ σ = Equiv.swap t r := by
  have hfix : ∀ i : Fin ℓ, i ≠ t → i ≠ r → σ i = i := fun i hit hir ↦ by
    have hlt1 : (σ i : ℤ) < ℓ := by exact_mod_cast (σ i).isLt
    have hlt2 : (i : ℤ) < ℓ := by exact_mod_cast i.isLt
    have h01 : (0 : ℤ) ≤ (σ i : ℤ) := Int.natCast_nonneg _
    have h02 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
    have h0 := eq_zero_of_dvd_of_abs_lt (hother i hit hir) (by push_cast; omega)
      (by push_cast; omega)
    exact Fin.ext (by omega)
  have hσt_or : σ t = t ∨ σ t = r := by
    by_contra h; push Not at h
    exact h.1 (σ.injective (hfix (σ t) h.1 h.2))
  have hσt_ne_t : σ t ≠ t := by
    intro heq
    rw [heq, sub_self, zero_sub] at ht
    have hℓ2 : 2 ≤ ℓ := by
      have h1 := t.isLt; have h2 := r.isLt
      have hne : t.1 ≠ r.1 := fun h ↦ htr (Fin.ext h); omega
    have h0 := eq_zero_of_dvd_of_abs_lt ht (by push_cast; omega) (by push_cast; omega)
    omega
  have hσt : σ t = r := hσt_or.resolve_left hσt_ne_t
  have hσr : σ r = t := by
    by_contra hne
    have hσr_ne_r : σ r ≠ r := fun h ↦ htr (σ.injective (hσt.trans h.symm))
    exact hσr_ne_r (σ.injective (hfix (σ r) hne hσr_ne_r))
  have hrt : r.1 = t.1 + 1 := by
    rw [hσt] at ht
    have hlt1 : (r : ℤ) < ℓ := by exact_mod_cast r.isLt
    have hlt2 : (t : ℤ) < ℓ := by exact_mod_cast t.isLt
    have h01 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg _
    have h02 : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg _
    have h0 := eq_zero_of_dvd_of_abs_lt ht (by push_cast; omega) (by push_cast; omega)
    omega
  refine ⟨hrt, ?_⟩
  ext i
  by_cases hit : i = t
  · subst hit; simp [hσt]
  · by_cases hir : i = r
    · subst hir; simp [hσr]
    · simp [hfix i hit hir, Equiv.swap_apply_of_ne_of_ne hit hir]

/-- Positivity of the shifted item list `(p * a[0] + 1) :: (p * a[1] - 1) :: (a.drop 2).map (p * ·)`
when `2 ≤ a.length`, `a` is positive, and `a.sum = b.sum`. -/
theorem shiftAlpha_pos {a b : List ℕ} (ha2 : 2 ≤ a.length) (ha : ∀ x ∈ a, 0 < x)
    (hsum : a.sum = b.sum) :
    ∀ x ∈ ((b.length + 1) * a[0] + 1) :: ((b.length + 1) * a[1] - 1) ::
      (a.drop 2).map ((b.length + 1) * ·), 0 < x := by
  have ha_split : a = a[0] :: a[1] :: a.drop 2 := by
    cases a with
    | nil => simp at ha2
    | cons x xs => cases xs with | nil => simp at ha2 | cons y ys => simp
  have ha0 : 0 < a[0] := ha _ (List.getElem_mem (by omega))
  have ha1 : 0 < a[1] := ha _ (List.getElem_mem (by omega))
  have hb_len : 1 ≤ b.length := by
    cases b with
    | nil =>
      have : 0 < a.sum := by rw [ha_split]; simp; omega
      simp at hsum; omega
    | cons _ _ => simp
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx1
  · exact Nat.succ_pos _
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · have hmul : 2 * 1 ≤ (b.length + 1) * a[1] := Nat.mul_le_mul (by omega) ha1
      omega
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
      exact Nat.mul_pos (Nat.succ_pos _) (ha y (List.mem_of_mem_drop hy))

/-- Sum of the shifted item list `(p * a[0] + 1) :: (p * a[1] - 1) :: (a.drop 2).map (p * ·)`
equals `p * a.sum`. -/
theorem shiftAlpha_sum {a : List ℕ} (ha2 : 2 ≤ a.length) (ha : ∀ x ∈ a, 0 < x)
    (p : ℕ) (hp : 0 < p) :
    ((p * a[0] + 1) :: (p * a[1] - 1) :: (a.drop 2).map (p * ·)).sum = p * a.sum := by
  have ha_split : a = a[0] :: a[1] :: a.drop 2 := by
    cases a with
    | nil => simp at ha2
    | cons x xs => cases xs with | nil => simp at ha2 | cons y ys => simp
  have ha1 : 1 ≤ p * a[1] := Nat.mul_pos hp (ha _ (List.getElem_mem (by omega)))
  conv_rhs => rw [ha_split]
  simp only [List.sum_cons, sum_map_mul_nat, Nat.mul_add]
  omega

/-- Equality of `TauCeti.spechtCharValue` when underlying lists of `partitionOfPosList` agree. -/
private theorem spechtCharValue_partitionOfPosList_congr
    {l₁ l₂ a₁ a₂ : List ℕ} (hl : l₁ = l₂) (ha : a₁ = a₂)
    (hl₁ : ∀ x ∈ l₁, 0 < x) (hl₂ : ∀ x ∈ l₂, 0 < x)
    (ha₁ : ∀ x ∈ a₁, 0 < x) (ha₂ : ∀ x ∈ a₂, 0 < x)
    (hs₁ : a₁.sum = l₁.sum) (hs₂ : a₂.sum = l₂.sum) :
    TauCeti.spechtCharValue (partitionOfPosList l₁ hl₁) (hs₁ ▸ partitionOfPosList a₁ ha₁) =
      TauCeti.spechtCharValue (partitionOfPosList l₂ hl₂) (hs₂ ▸ partitionOfPosList a₂ ha₂) := by
  subst hl; subst ha; rfl

private theorem orderedSetPartitionCount_shift_id (a₀ a₁ : ℕ) (rest b : List ℕ)
    (ha₁ : 0 < a₁) :
    orderedSetPartitionCount
        (((b.length + 1) * a₀ + 1) :: ((b.length + 1) * a₁ - 1) ::
          rest.map ((b.length + 1) * ·))
        ((b.map Int.ofNat).map (fun y ↦ ((b.length + 1 : ℕ) : ℤ) * y)) =
      ∑ i : Fin b.length,
        orderedSetPartitionCount rest
          ((b.map Int.ofNat).set i.1 ((b[i] : ℤ) - ((a₀ : ℤ) + (a₁ : ℤ)))) := by
  set p := b.length + 1
  have hp_pos : 0 < p := Nat.succ_pos _
  have ha1_pos : 1 ≤ p * a₁ := Nat.mul_pos hp_pos ha₁
  have hCastA1 : ((p * a₁ - 1 : ℕ) : ℤ) = (p : ℤ) * (a₁ : ℤ) - 1 := by
    rw [Nat.cast_sub ha1_pos, Nat.cast_mul, Nat.cast_one]
  have hdrop_dvd : ∀ x ∈ rest.map (p * ·), p ∣ x := fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact dvd_mul_right p y
  rw [orderedSetPartitionCount_cons_left]
  have hlen_map : ((b.map Int.ofNat).map (fun y ↦ (p : ℤ) * y)).length = b.length := by simp
  rw [← Equiv.sum_comp (finCongr hlen_map.symm)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orderedSetPartitionCount_cons_left]
  let B₁ := ((b.map Int.ofNat).map (fun y ↦ (p : ℤ) * y)).set i.1
    (((b.map Int.ofNat).map (fun y ↦ (p : ℤ) * y))[i.1]'(by simp) - ((p * a₀ + 1 : ℕ) : ℤ))
  have hlen_B₁ : B₁.length = b.length := by simp [B₁]
  change (∑ j : Fin B₁.length, orderedSetPartitionCount (rest.map (p * ·))
      (B₁.set j.1 (B₁[j] - ((p * a₁ - 1 : ℕ) : ℤ)))) = _
  rw [Finset.sum_eq_single (⟨i.1, by simp [B₁]⟩ : Fin B₁.length)]
  · have hbget : B₁[i.1]'(by simp [B₁]) =
        (p : ℤ) * (b[i.1] : ℤ) - ((p * a₀ + 1 : ℕ) : ℤ) := by simp [B₁]
    have hlist_eq : B₁.set i.1 (B₁[i.1]'(by simp [B₁]) - ((p * a₁ - 1 : ℕ) : ℤ)) =
        ((b.map Int.ofNat).set i.1 ((b[i] : ℤ) - ((a₀ : ℤ) + (a₁ : ℤ)))).map
          (fun y ↦ (p : ℤ) * y) := by
      refine List.ext_getElem (by simp [B₁]) fun k hk₁ hk₂ ↦ ?_
      by_cases hki : k = i.1
      · subst hki
        simp only [List.getElem_set_self, List.getElem_map, hbget,
          Nat.cast_add, Nat.cast_mul, Nat.cast_one, hCastA1]
        have hbi : b[i.1] = b[i] := rfl
        rw [hbi]; ring
      · simp only [B₁, List.getElem_set_of_ne (Ne.symm hki), List.getElem_map,
          Int.ofNat_eq_natCast]
    have hidx : B₁[(⟨i.1, by simp [B₁]⟩ : Fin B₁.length)] = B₁[i.1]'(by simp [B₁]) := rfl
    change orderedSetPartitionCount (rest.map (p * ·))
        (B₁.set i.1 (B₁[(⟨i.1, by simp [B₁]⟩ : Fin B₁.length)] - ((p * a₁ - 1 : ℕ) : ℤ))) = _
    rw [hidx, hlist_eq]
    exact orderedSetPartitionCount_map_mul hp_pos
  · intro j _ hji
    have hne_val : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
    refine orderedSetPartitionCount_eq_zero_of_not_dvd hdrop_dvd (k := i.1) (by simp [B₁]) ?_
    have hval_i : (B₁.set j.1 (B₁[j] - ((p * a₁ - 1 : ℕ) : ℤ)))[i.1]'(by simp [B₁]) =
        (p : ℤ) * ((b[i] : ℤ) - (a₀ : ℤ)) - 1 := by
      simp only [List.getElem_set_of_ne hne_val, B₁, List.getElem_set_self, List.getElem_map,
        Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hbi : b[i.1] = b[i] := rfl
      rw [hbi]; ring
    rw [hval_i]; intro hdvd
    have hdvd_one : ((p : ℕ) : ℤ) ∣ (-1 : ℤ) := by
      have hsub : (-1 : ℤ) =
          ((p : ℤ) * ((b[i] : ℤ) - (a₀ : ℤ)) - 1) - (p : ℤ) * ((b[i] : ℤ) - (a₀ : ℤ)) := by ring
      rw [hsub]; exact dvd_sub hdvd (dvd_mul_right _ _)
    have h0 := eq_zero_of_dvd_of_abs_lt hdvd_one (by omega) (by omega)
    omega
  · intro hi; exact absurd (Finset.mem_univ _) hi

private theorem orderedSetPartitionCount_shift_swap (a₀ a₁ : ℕ) (rest b : List ℕ)
    (B : List ℤ) (hB_len : B.length = b.length) (ha₁ : 0 < a₁)
    (i : Fin (b.length - 1))
    (hB_i : B[i.1]'(by have := i.isLt; omega) =
      ((b.length + 1 : ℕ) : ℤ) * (b[i.1]'(by have := i.isLt; omega) : ℤ) + 1)
    (hB_i1 : B[i.1 + 1]'(by have := i.isLt; omega) =
      ((b.length + 1 : ℕ) : ℤ) * (b[i.1 + 1]'(by have := i.isLt; omega) : ℤ) - 1)
    (hB_other : ∀ k : ℕ, (hk : k < b.length) → k ≠ i.1 → k ≠ i.1 + 1 →
      B[k]'(by omega) = ((b.length + 1 : ℕ) : ℤ) * (b[k] : ℤ)) :
    orderedSetPartitionCount
        (((b.length + 1) * a₀ + 1) :: ((b.length + 1) * a₁ - 1) ::
          rest.map ((b.length + 1) * ·)) B =
      orderedSetPartitionCount rest
        (((b.map Int.ofNat).set i.1 ((b[i.1]'(by have := i.isLt; omega) : ℤ) - (a₀ : ℤ))).set
          (i.1 + 1) ((b[i.1 + 1]'(by have := i.isLt; omega) : ℤ) - (a₁ : ℤ))) := by
  set p := b.length + 1
  have hi_lt : i.1 + 1 < b.length := by have := i.isLt; omega
  have hp_pos : 0 < p := Nat.succ_pos _
  have hp3 : (3 : ℤ) ≤ ((p : ℕ) : ℤ) := by omega
  have ha1_pos : 1 ≤ p * a₁ := Nat.mul_pos hp_pos ha₁
  have hCastA1 : ((p * a₁ - 1 : ℕ) : ℤ) = (p : ℤ) * (a₁ : ℤ) - 1 := by
    rw [Nat.cast_sub ha1_pos, Nat.cast_mul, Nat.cast_one]
  have hdrop_dvd : ∀ x ∈ rest.map (p * ·), p ∣ x := fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact dvd_mul_right p y
  rw [orderedSetPartitionCount_cons_left, Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin B.length)]
  · rw [orderedSetPartitionCount_cons_left]
    let B₁ := B.set i.1 (B[i.1]'(by omega) - ((p * a₀ + 1 : ℕ) : ℤ))
    change (∑ j : Fin B₁.length, orderedSetPartitionCount (rest.map (p * ·))
        (B₁.set j.1 (B₁[j] - ((p * a₁ - 1 : ℕ) : ℤ)))) = _
    rw [Finset.sum_eq_single (⟨i.1 + 1, by simp [B₁, hB_len]; omega⟩ : Fin B₁.length)]
    · have hlist_eq : B₁.set (i.1 + 1)
          (B₁[i.1 + 1]'(by simp [B₁, hB_len]; omega) - ((p * a₁ - 1 : ℕ) : ℤ)) =
          (((b.map Int.ofNat).set i.1 ((b[i.1]'(by omega) : ℤ) - (a₀ : ℤ))).set
            (i.1 + 1) ((b[i.1 + 1]'(by omega) : ℤ) - (a₁ : ℤ))).map (fun y ↦ (p : ℤ) * y) := by
        refine List.ext_getElem (by simp [B₁, hB_len]) fun k hk₁ hk₂ ↦ ?_
        have hk : k < b.length := by simpa [B₁, hB_len] using hk₁
        by_cases hki1 : k = i.1 + 1
        · subst hki1
          have hne : i.1 ≠ i.1 + 1 := by omega
          simp only [List.getElem_set_self, List.getElem_map, B₁,
            List.getElem_set_of_ne hne, hB_i1, hCastA1, Nat.cast_add, Nat.cast_mul,
            Nat.cast_one]; ring
        · by_cases hki : k = i.1
          · subst hki
            have hne : i.1 + 1 ≠ i.1 := by omega
            simp only [List.getElem_set_of_ne hne, List.getElem_map, B₁, List.getElem_set_self,
              hB_i, Nat.cast_add, Nat.cast_mul, Nat.cast_one]; ring
          · simp only [List.getElem_set_of_ne (Ne.symm hki1),
              List.getElem_set_of_ne (Ne.symm hki), List.getElem_map, B₁,
              hB_other k hk hki hki1, Int.ofNat_eq_natCast]
      change orderedSetPartitionCount (rest.map (p * ·))
          (B₁.set (i.1 + 1)
            (B₁[i.1 + 1]'(by simp [B₁, hB_len]; omega) - ((p * a₁ - 1 : ℕ) : ℤ))) = _
      rw [hlist_eq]
      exact orderedSetPartitionCount_map_mul hp_pos
    · intro j _ hji1
      have hne_val : j.1 ≠ i.1 + 1 := fun h ↦ hji1 (Fin.ext h)
      refine orderedSetPartitionCount_eq_zero_of_not_dvd hdrop_dvd (k := i.1 + 1)
        (by simp [B₁, hB_len]; omega) ?_
      have hne2 : i.1 ≠ i.1 + 1 := by omega
      have hval : (B₁.set j.1 (B₁[j] - ((p * a₁ - 1 : ℕ) : ℤ)))[i.1 + 1]'(by
          simp [B₁, hB_len]; omega) = (p : ℤ) * (b[i.1 + 1] : ℤ) - 1 := by
        simp only [List.getElem_set_of_ne hne_val, B₁, List.getElem_set_of_ne hne2, hB_i1]
      rw [hval]; intro hdvd
      have hdvd_one : ((p : ℕ) : ℤ) ∣ (-1 : ℤ) := by
        have hsub : (-1 : ℤ) =
            ((p : ℤ) * (b[i.1 + 1] : ℤ) - 1) - (p : ℤ) * (b[i.1 + 1] : ℤ) := by ring
        rw [hsub]; exact dvd_sub hdvd (dvd_mul_right _ _)
      have h0 := eq_zero_of_dvd_of_abs_lt hdvd_one (by omega) (by omega)
      omega
    · intro hi1; exact absurd (Finset.mem_univ _) hi1
  · intro k _ hki
    rw [orderedSetPartitionCount_cons_left]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    let B_k := B.set k.1 (B[k] - ((p * a₀ + 1 : ℕ) : ℤ))
    have hk_ne : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
    refine orderedSetPartitionCount_eq_zero_of_not_dvd hdrop_dvd (k := i.1)
      (by simp [hB_len]; omega) ?_
    by_cases hji : j.1 = i.1
    · have hval : (B_k.set j.1 (B_k[j] - ((p * a₁ - 1 : ℕ) : ℤ)))[i.1]'(by
          simp [B_k, hB_len]; omega) =
          (p : ℤ) * ((b[i.1] : ℤ) - (a₁ : ℤ)) + 2 := by
        have hj_get : B_k[j] = B[i.1]'(by omega) := by
          have hj_eq : B_k[j] = B_k[i.1]'(by simp [B_k, hB_len]; omega) := by
            obtain ⟨jv, hjv⟩ := j
            dsimp only at hji
            subst hji
            rfl
          rw [hj_eq]
          exact List.getElem_set_of_ne hk_ne ..
        simp only [hji, List.getElem_set_self, hj_get, hB_i, hCastA1]; ring
      rw [hval]; intro hdvd
      have hdvd_two : ((p : ℕ) : ℤ) ∣ (2 : ℤ) := by
        have hsub : (2 : ℤ) =
            ((p : ℤ) * ((b[i.1] : ℤ) - (a₁ : ℤ)) + 2) -
            (p : ℤ) * ((b[i.1] : ℤ) - (a₁ : ℤ)) := by ring
        rw [hsub]; exact dvd_sub hdvd (dvd_mul_right _ _)
      have h0 := eq_zero_of_dvd_of_abs_lt hdvd_two (by omega) (by omega)
      omega
    · have hval : (B_k.set j.1 (B_k[j] - ((p * a₁ - 1 : ℕ) : ℤ)))[i.1]'(by
          simp [B_k, hB_len]; omega) = (p : ℤ) * (b[i.1] : ℤ) + 1 := by
        simp only [List.getElem_set_of_ne hji, B_k, List.getElem_set_of_ne hk_ne, hB_i]
      rw [hval]; intro hdvd
      have hdvd_one : ((p : ℕ) : ℤ) ∣ (1 : ℤ) := by
        have hsub : (1 : ℤ) =
            ((p : ℤ) * (b[i.1] : ℤ) + 1) - (p : ℤ) * (b[i.1] : ℤ) := by ring
        rw [hsub]; exact dvd_sub hdvd (dvd_mul_right _ _)
      have h0 := eq_zero_of_dvd_of_abs_lt hdvd_one (by omega) (by omega)
      omega
  · intro hi; exact absurd (Finset.mem_univ _) hi

private theorem orderedSetPartitionCount_shift_eq_zero_of_ne (a₀ a₁ : ℕ) (rest b : List ℕ)
    (ha₁ : 0 < a₁) {ℓ : ℕ} (hlen : b.length = ℓ)
    (B : List ℤ) (hB_len : B.length = ℓ) (σ : Equiv.Perm (Fin ℓ))
    (hB_val : ∀ k : Fin ℓ, B[k.1]'(by omega) =
      ((ℓ + 1 : ℕ) : ℤ) * (b[k.1]'(by omega) : ℤ) + (σ k : ℤ) - (k : ℤ))
    (hσ1 : σ ≠ 1)
    (hστ : ∀ i : Fin (ℓ - 1), σ ≠ Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) :
    orderedSetPartitionCount (((ℓ + 1) * a₀ + 1) :: ((ℓ + 1) * a₁ - 1) :: rest.map ((ℓ + 1) * ·))
      B = 0 := by
  set p := ℓ + 1
  set alpha := (p * a₀ + 1) :: (p * a₁ - 1) :: rest.map (p * ·)
  have ha1_pos : 1 ≤ p * a₁ := Nat.mul_pos (Nat.succ_pos _) ha₁
  have hCastA1 : ((p * a₁ - 1 : ℕ) : ℤ) = (p : ℤ) * (a₁ : ℤ) - 1 := by
    rw [Nat.cast_sub ha1_pos, Nat.cast_mul, Nat.cast_one]
  rw [orderedSetPartitionCount_eq_card_assignments, Fintype.card_eq_zero_iff]
  refine ⟨fun f ↦ ?_⟩
  let j0 : Fin alpha.length := ⟨0, by simp [alpha]⟩
  let j1 : Fin alpha.length := ⟨1, by simp [alpha]⟩
  let t : Fin ℓ := (f.1 j0).cast hB_len
  let r : Fin ℓ := (f.1 j1).cast hB_len
  have hmod_bin : ∀ k : Fin ℓ,
      ((p : ℕ) : ℤ) ∣
        ((σ k : ℤ) - (k : ℤ) - ((if t = k then (1 : ℤ) else 0) +
          (if r = k then (-1 : ℤ) else 0))) := by
    intro k
    let k' : Fin B.length := k.cast hB_len.symm
    have hfk := f.2 k'
    rw [show B[k'] = (p : ℤ) * (b[k.1]'(by omega) : ℤ) + (σ k : ℤ) - (k : ℤ) from hB_val k] at hfk
    have hsum_mod : ((p : ℕ) : ℤ) ∣
        ((∑ j ∈ Finset.univ.filter (fun j ↦ f.1 j = k'), (alpha[j] : ℤ)) -
          ((if t = k then (1 : ℤ) else 0) + (if r = k then (-1 : ℤ) else 0))) := by
      rw [Finset.sum_filter]
      have hlen_alpha : alpha.length = rest.length + 2 := by simp [alpha]
      let eA : Fin (rest.length + 2) ≃ Fin alpha.length := finCongr hlen_alpha.symm
      have hsplit : (∑ j : Fin alpha.length,
          if f.1 j = k' then (alpha[j] : ℤ) else 0) =
          (if f.1 j0 = k' then (alpha[j0] : ℤ) else 0) +
          (if f.1 j1 = k' then (alpha[j1] : ℤ) else 0) +
          ∑ j : Fin rest.length,
            if f.1 ⟨j.1 + 2, by simp [alpha]⟩ = k' then ((p * rest[j] : ℕ) : ℤ) else 0 := by
        rw [← Equiv.sum_comp eA, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
        have h0 : eA 0 = j0 := Fin.ext rfl
        have h1 : eA (Fin.succ 0) = j1 := Fin.ext rfl
        rw [h0, h1]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_eq : eA j.succ.succ = ⟨j.1 + 2, by simp [alpha]⟩ := Fin.ext rfl
        rw [hj_eq]
        have hget : alpha[j.1 + 2]'(by simp [alpha]) = p * rest[j] := by simp [alpha]
        exact ite_congr rfl (fun _ ↦ congrArg Int.ofNat hget) (fun _ ↦ rfl)
      rw [hsplit]
      have htk : (f.1 j0 = k') ↔ t = k := by simp [t, k', Fin.ext_iff]
      have hrk : (f.1 j1 = k') ↔ r = k := by simp [r, k', Fin.ext_iff]
      have h0_val : (alpha[j0] : ℤ) = (p : ℤ) * (a₀ : ℤ) + 1 := by simp [alpha, j0]
      have h1_val : (alpha[j1] : ℤ) = (p : ℤ) * (a₁ : ℤ) - 1 := by simpa [alpha, j1] using hCastA1
      have h0_dvd : ((p : ℕ) : ℤ) ∣
          ((if f.1 j0 = k' then (alpha[j0] : ℤ) else 0) - (if t = k then (1 : ℤ) else 0)) := by
        by_cases h : t = k
        · rw [ite_eq_left (htk.mpr h), ite_eq_left h, h0_val]; exact ⟨(a₀ : ℤ), by ring⟩
        · rw [ite_eq_right (mt htk.mp h), ite_eq_right h, sub_self]; exact dvd_zero _
      have h1_dvd : ((p : ℕ) : ℤ) ∣
          ((if f.1 j1 = k' then (alpha[j1] : ℤ) else 0) - (if r = k then (-1 : ℤ) else 0)) := by
        by_cases h : r = k
        · rw [ite_eq_left (hrk.mpr h), ite_eq_left h, h1_val]; exact ⟨(a₁ : ℤ), by ring⟩
        · rw [ite_eq_right (mt hrk.mp h), ite_eq_right h, sub_self]; exact dvd_zero _
      have hrest_dvd : ((p : ℕ) : ℤ) ∣
          ∑ j : Fin rest.length,
            if f.1 ⟨j.1 + 2, by simp [alpha]⟩ = k' then ((p * rest[j] : ℕ) : ℤ) else 0 := by
        refine Finset.dvd_sum fun j _ ↦ ?_
        split_ifs
        · rw [Nat.cast_mul]; exact dvd_mul_right _ _
        · exact dvd_zero _
      have hrew : ((if f.1 j0 = k' then (alpha[j0] : ℤ) else 0) +
            (if f.1 j1 = k' then (alpha[j1] : ℤ) else 0) +
            ∑ j : Fin rest.length,
              if f.1 ⟨j.1 + 2, by simp [alpha]⟩ = k' then ((p * rest[j] : ℕ) : ℤ) else 0) -
            ((if t = k then (1 : ℤ) else 0) + (if r = k then (-1 : ℤ) else 0)) =
          ((if f.1 j0 = k' then (alpha[j0] : ℤ) else 0) - (if t = k then (1 : ℤ) else 0)) +
          ((if f.1 j1 = k' then (alpha[j1] : ℤ) else 0) - (if r = k then (-1 : ℤ) else 0)) +
          ∑ j : Fin rest.length,
            if f.1 ⟨j.1 + 2, by simp [alpha]⟩ = k' then ((p * rest[j] : ℕ) : ℤ) else 0 := by ring
      rw [hrew]; exact dvd_add (dvd_add h0_dvd h1_dvd) hrest_dvd
    rw [hfk] at hsum_mod
    have hrew2 : (σ k : ℤ) - (k : ℤ) -
        ((if t = k then (1 : ℤ) else 0) + (if r = k then (-1 : ℤ) else 0)) =
        ((p : ℤ) * (b[k.1]'(by omega) : ℤ) + (σ k : ℤ) - (k : ℤ) -
          ((if t = k then (1 : ℤ) else 0) + (if r = k then (-1 : ℤ) else 0))) -
        (p : ℤ) * (b[k.1]'(by omega) : ℤ) := by ring
    rw [hrew2]; exact dvd_sub hsum_mod (dvd_mul_right _ _)
  by_cases htr : t = r
  · refine hσ1 (perm_eq_one_of_dvd_sub σ fun k ↦ ?_)
    have hmk := hmod_bin k
    rw [htr] at hmk
    have hcancel : (if r = k then (1 : ℤ) else 0) + (if r = k then (-1 : ℤ) else 0) = 0 := by
      split_ifs <;> ring
    rwa [hcancel, sub_zero] at hmk
  · have hmt : ((ℓ + 1 : ℕ) : ℤ) ∣ ((σ t : ℤ) - (t : ℤ) - 1) := by
      have h := hmod_bin t; rwa [ite_eq_left rfl, ite_eq_right (Ne.symm htr), add_zero] at h
    have hmo : ∀ i : Fin ℓ, i ≠ t → i ≠ r → ((ℓ + 1 : ℕ) : ℤ) ∣ ((σ i : ℤ) - (i : ℤ)) := by
      intro i hit hir
      have h := hmod_bin i
      rwa [ite_eq_right hit.symm, ite_eq_right hir.symm, add_zero, sub_zero] at h
    obtain ⟨hrt, hσswap⟩ := perm_eq_swap_succ_of_mod σ htr hmt hmo
    have ht_lt : t.1 < ℓ - 1 := by have := r.isLt; omega
    refine hστ ⟨t.1, ht_lt⟩ ?_
    rw [hσswap]; congr 1; exact Fin.ext hrt

/-- Helper: `shiftedBinSizes` at the identity permutation for
`partitionOfPosList (b.map (p * ·))`. -/
private theorem shiftedBinSizes_map_mul_one (b : List ℕ) (hb : ∀ x ∈ b, 0 < x)
    (hsort : b.Pairwise (· ≥ ·)) :
    let p := b.length + 1
    let lamList := b.map (p * ·)
    have hlamPos : ∀ x ∈ lamList, 0 < x := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Nat.mul_pos (Nat.succ_pos _) (hb y hy)
    shiftedBinSizes (partitionOfPosList lamList hlamPos) b.length 1 =
      (b.map Int.ofNat).map (fun y ↦ ((p : ℕ) : ℤ) * y) := by
  intro p lamList hlamPos
  have hlamParts : partitionPartsList (partitionOfPosList lamList hlamPos) = lamList :=
    partitionPartsList_partitionOfPosList_of_pairwise lamList hlamPos (map_mul_pairwise hsort)
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [shiftedBinSizes_getElem, hlamParts]
  have hi : i < b.length := by simpa using hi₁
  have hil : i < lamList.length := by simp [lamList, hi]
  rw [List.getD_eq_getElem _ 0 hil]
  simp [lamList]

/-- **Lemma `p:char-part2`** (for sorted `b`): scaling positive equal-sum lists `a`
(`2 ≤ a.length`) and weakly decreasing `b` by `p = b.length + 1` and shifting `a[0]` by `+1` and
`a[1]` by `-1` expresses `χ^{p · b}(p · a + e_0 - e_1)` as the difference of two sums of ordered
set partition counts over `a.drop 2` and `b`. -/
theorem spechtCharValue_scaled_shift_of_sorted
    (a b : List ℕ) (ha2 : 2 ≤ a.length) (ha : ∀ x ∈ a, 0 < x) (hb : ∀ x ∈ b, 0 < x)
    (hsort : b.Pairwise (· ≥ ·)) (hsum : a.sum = b.sum) :
    let ℓ := b.length
    let p := ℓ + 1
    let lamList := b.map (p * ·)
    let alphaList := (p * a[0] + 1) :: (p * a[1] - 1) :: (a.drop 2).map (p * ·)
    have hlamPos : ∀ x ∈ lamList, 0 < x := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Nat.mul_pos (Nat.succ_pos _) (hb y hy)
    have halphaPos : ∀ x ∈ alphaList, 0 < x := shiftAlpha_pos ha2 ha hsum
    have hsumScaled : alphaList.sum = lamList.sum := by
      dsimp only [alphaList, lamList]
      rw [shiftAlpha_sum ha2 ha p (Nat.succ_pos _), sum_map_mul_nat, hsum]
    TauCeti.spechtCharValue (partitionOfPosList lamList hlamPos)
        (hsumScaled ▸ partitionOfPosList alphaList halphaPos) =
      (∑ i : Fin ℓ,
        (orderedSetPartitionCount (a.drop 2)
          ((b.map Int.ofNat).set i.1 ((b[i] : ℤ) - ((a[0] : ℤ) + (a[1] : ℤ)))) : ℤ)) -
      (∑ i : Fin (ℓ - 1),
        (orderedSetPartitionCount (a.drop 2)
          (((b.map Int.ofNat).set i.1
            ((b[i.1]'(by have := i.isLt; omega) : ℤ) - (a[0] : ℤ))).set
            (i.1 + 1)
            ((b[i.1 + 1]'(by have := i.isLt; omega) : ℤ) - (a[1] : ℤ))) : ℤ)) := by
  intro ℓ p lamList alphaList hlamPos halphaPos hsumScaled
  let lam := partitionOfPosList lamList hlamPos
  have hlamParts : partitionPartsList lam = lamList :=
    partitionPartsList_partitionOfPosList_of_pairwise lamList hlamPos (map_mul_pairwise hsort)
  have hcard : lam.parts.card = b.length := by
    rw [← partitionPartsList_length, hlamParts]; simp [lamList]
  have ha1 : 0 < a[1] := ha _ (List.getElem_mem (by omega))
  rw [spechtCharValue_eq_sum_sign_orderedSetPartitionCount lam (le_of_eq hcard) alphaList
    halphaPos hsumScaled]
  let τ : Fin (b.length - 1) → Equiv.Perm (Fin b.length) := fun i ↦
    Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
  have hτ_ne_one : ∀ i : Fin (b.length - 1), τ i ≠ 1 := fun i h ↦ by
    have := congrFun (congrArg DFunLike.coe h) ⟨i.1, by omega⟩
    simp [τ, Fin.ext_iff] at this
  have hτ_inj : Function.Injective τ := by
    intro i j hij
    have hval := congrFun (congrArg DFunLike.coe hij) ⟨i.1, by omega⟩
    simp only [τ, Equiv.swap_apply_left] at hval
    by_cases h1 : (⟨i.1, by omega⟩ : Fin b.length) = ⟨j.1, by omega⟩
    · exact Fin.ext (by simpa [Fin.ext_iff] using h1)
    · by_cases h2 : (⟨i.1, by omega⟩ : Fin b.length) = ⟨j.1 + 1, by omega⟩
      · rw [h2, Equiv.swap_apply_right] at hval; simp [Fin.ext_iff] at hval h2; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hval; simp [Fin.ext_iff] at hval
  have hshift_val : ∀ (σ : Equiv.Perm (Fin b.length)) (k : Fin b.length),
      (shiftedBinSizes lam b.length σ)[k.1]'(by simp) =
        ((b.length + 1 : ℕ) : ℤ) * (b[k.1] : ℤ) + (σ k : ℤ) - (k : ℤ) := by
    intro σ k
    rw [shiftedBinSizes_getElem, hlamParts]
    have hk_lam : k.1 < lamList.length := by simp [lamList]
    rw [List.getD_eq_getElem _ 0 hk_lam]; simp [lamList, p, ℓ]
  let fTerm : Equiv.Perm (Fin b.length) → ℤ := fun σ ↦
    (Equiv.Perm.sign σ : ℤ) *
      (orderedSetPartitionCount alphaList (shiftedBinSizes lam b.length σ) : ℤ)
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin b.length))),
      σ ∉ insert (1 : Equiv.Perm (Fin b.length)) (Finset.univ.image τ) → fTerm σ = 0 := by
    intro σ _ hσS
    have h1 : σ ≠ 1 := fun h ↦ hσS (Finset.mem_insert.mpr (Or.inl h))
    have h2 : ∀ i : Fin (b.length - 1), σ ≠ τ i := fun i h ↦
      hσS (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)))
    have h0 := orderedSetPartitionCount_shift_eq_zero_of_ne a[0] a[1] (a.drop 2) b ha1 rfl
      (shiftedBinSizes lam b.length σ) (shiftedBinSizes_length lam b.length σ) σ (hshift_val σ)
      h1 h2
    change (Equiv.Perm.sign σ : ℤ) * (orderedSetPartitionCount
      (((b.length + 1) * a[0] + 1) :: ((b.length + 1) * a[1] - 1) ::
        (a.drop 2).map ((b.length + 1) * ·)) (shiftedBinSizes lam b.length σ) : ℤ) = 0
    rw [h0, Nat.cast_zero, mul_zero]
  have hterm1 : fTerm 1 =
      ∑ i : Fin b.length,
        (orderedSetPartitionCount (a.drop 2)
          ((b.map Int.ofNat).set i.1 ((b[i] : ℤ) - ((a[0] : ℤ) + (a[1] : ℤ)))) : ℤ) := by
    dsimp only [fTerm]
    rw [map_one, Units.val_one, one_mul]
    have hbin1 : shiftedBinSizes lam b.length 1 =
        (b.map Int.ofNat).map (fun y ↦ ((b.length + 1 : ℕ) : ℤ) * y) :=
      shiftedBinSizes_map_mul_one b hb hsort
    have hid := congrArg (Nat.cast : ℕ → ℤ)
      (orderedSetPartitionCount_shift_id a[0] a[1] (a.drop 2) b ha1)
    have halpha : alphaList = ((b.length + 1) * a[0] + 1) :: ((b.length + 1) * a[1] - 1) ::
        (a.drop 2).map ((b.length + 1) * ·) := rfl
    rw [halpha, hbin1]
    simpa only [Nat.cast_sum] using hid
  have hterm_swap : ∀ i : Fin (b.length - 1),
      fTerm (τ i) =
      -(orderedSetPartitionCount (a.drop 2)
        (((b.map Int.ofNat).set i.1
          ((b[i.1]'(by have := i.isLt; omega) : ℤ) - (a[0] : ℤ))).set
          (i.1 + 1) ((b[i.1 + 1]'(by have := i.isLt; omega) : ℤ) - (a[1] : ℤ))) : ℤ) := by
    intro i
    dsimp only [fTerm]
    have hsign : Equiv.Perm.sign (τ i) = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
    rw [hsign, Units.val_neg, Units.val_one, neg_one_mul]
    congr 1
    have halpha : alphaList = ((b.length + 1) * a[0] + 1) :: ((b.length + 1) * a[1] - 1) ::
        (a.drop 2).map ((b.length + 1) * ·) := rfl
    have hsw := congrArg (Nat.cast : ℕ → ℤ)
      (orderedSetPartitionCount_shift_swap a[0] a[1] (a.drop 2) b
        (shiftedBinSizes lam b.length (τ i)) (shiftedBinSizes_length lam b.length (τ i)) ha1 i
        (by
          have h := hshift_val (τ i) ⟨i.1, by omega⟩
          have hτ : (τ i) ⟨i.1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by simp [τ]
          rw [hτ] at h; exact h.trans (by push_cast; ring))
        (by
          have h := hshift_val (τ i) ⟨i.1 + 1, by omega⟩
          have hτ : (τ i) ⟨i.1 + 1, by omega⟩ = ⟨i.1, by omega⟩ := by simp [τ]
          rw [hτ] at h; exact h.trans (by push_cast; ring))
        (fun k hk hki hki1 ↦ by
          have h := hshift_val (τ i) ⟨k, hk⟩
          have hτ : (τ i) ⟨k, hk⟩ = ⟨k, hk⟩ :=
            Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, hki]) (by simp [Fin.ext_iff, hki1])
          rw [hτ] at h; exact h.trans (by ring)))
    rw [halpha]
    exact hsw
  change (∑ σ : Equiv.Perm (Fin b.length), fTerm σ) = _
  calc (∑ σ : Equiv.Perm (Fin b.length), fTerm σ)
      = ∑ σ ∈ insert (1 : Equiv.Perm (Fin b.length)) (Finset.univ.image τ), fTerm σ :=
        (Finset.sum_subset (Finset.subset_univ _) hzero).symm
    _ = fTerm 1 + ∑ σ ∈ Finset.univ.image τ, fTerm σ :=
        Finset.sum_insert (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          exact fun i h ↦ hτ_ne_one i h)
    _ = fTerm 1 + ∑ i : Fin (b.length - 1), fTerm (τ i) := by
        rw [Finset.sum_image (fun i _ j _ h ↦ hτ_inj h)]
    _ = _ := by
        rw [hterm1, Finset.sum_congr rfl fun i _ ↦ hterm_swap i, Finset.sum_neg_distrib,
          sub_eq_add_neg]

/-- **Lemma `p:char-part2`** (repaired with `bSorted := b.mergeSort (· ≥ ·)` on the RHS):
scaling positive equal-sum lists `a` (`2 ≤ a.length`) and `b` by `p = b.length + 1` and shifting
`a[0]` by `+1` and `a[1]` by `-1` expresses `χ^{p · sort(b)}(p · a + e_0 - e_1)` as the
difference of two sums of ordered set partition counts over `a.drop 2` and `bSorted`. -/
theorem spechtCharValue_scaled_shift
    (a b : List ℕ) (ha2 : 2 ≤ a.length) (ha : ∀ x ∈ a, 0 < x) (hb : ∀ x ∈ b, 0 < x)
    (hsum : a.sum = b.sum) :
    let ℓ := b.length
    let p := ℓ + 1
    let bSorted := b.mergeSort (· ≥ ·)
    let lamList := bSorted.map (p * ·)
    let alphaList := (p * a[0] + 1) :: (p * a[1] - 1) :: (a.drop 2).map (p * ·)
    have hlamPos : ∀ x ∈ lamList, 0 < x := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Nat.mul_pos (Nat.succ_pos _) (mergeSort_ge_pos hb y hy)
    have halphaPos : ∀ x ∈ alphaList, 0 < x := shiftAlpha_pos ha2 ha hsum
    have hsumScaled : alphaList.sum = lamList.sum := by
      dsimp only [alphaList, lamList, bSorted]
      rw [shiftAlpha_sum ha2 ha p (Nat.succ_pos _), sum_map_mul_nat,
        (List.mergeSort_perm b _).sum_eq, hsum]
    have hlen_b : bSorted.length = ℓ := (List.mergeSort_perm b _).length_eq
    TauCeti.spechtCharValue (partitionOfPosList lamList hlamPos)
        (hsumScaled ▸ partitionOfPosList alphaList halphaPos) =
      (∑ i : Fin ℓ,
        (orderedSetPartitionCount (a.drop 2)
          ((bSorted.map Int.ofNat).set i.1
            ((bSorted[i.1]'(by rw [hlen_b]; exact i.isLt) : ℤ) -
              ((a[0] : ℤ) + (a[1] : ℤ)))) : ℤ)) -
      (∑ i : Fin (ℓ - 1),
        (orderedSetPartitionCount (a.drop 2)
          (((bSorted.map Int.ofNat).set i.1
            ((bSorted[i.1]'(by have := i.isLt; omega) : ℤ) - (a[0] : ℤ))).set
            (i.1 + 1)
            ((bSorted[i.1 + 1]'(by have := i.isLt; omega) : ℤ) - (a[1] : ℤ))) : ℤ)) := by
  intro ℓ p bSorted lamList alphaList hlamPos halphaPos hsumScaled hlen_b
  have hsum_sorted : a.sum = bSorted.sum := hsum.trans (List.mergeSort_perm b _).sum_eq.symm
  have hlamPos₂ : ∀ x ∈ bSorted.map ((bSorted.length + 1) * ·), 0 < x := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_pos (Nat.succ_pos _) (mergeSort_ge_pos hb y hy)
  have halphaPos₂ : ∀ x ∈ ((bSorted.length + 1) * a[0] + 1) :: ((bSorted.length + 1) * a[1] - 1) ::
      (a.drop 2).map ((bSorted.length + 1) * ·), 0 < x := shiftAlpha_pos ha2 ha hsum_sorted
  have hsum₂ : (((bSorted.length + 1) * a[0] + 1) :: ((bSorted.length + 1) * a[1] - 1) ::
      (a.drop 2).map ((bSorted.length + 1) * ·)).sum =
      (bSorted.map ((bSorted.length + 1) * ·)).sum := by
    rw [shiftAlpha_sum ha2 ha _ (Nat.succ_pos _), sum_map_mul_nat, hsum_sorted]
  have hmain := spechtCharValue_scaled_shift_of_sorted a bSorted ha2 ha (mergeSort_ge_pos hb)
    (mergeSort_ge_pairwise b) hsum_sorted
  dsimp only at hmain
  have hcongr := spechtCharValue_partitionOfPosList_congr
    (by simp [lamList, p, hlen_b]) (by simp [alphaList, p, hlen_b])
    hlamPos hlamPos₂ halphaPos halphaPos₂ hsumScaled hsum₂
  rw [hcongr, hmain]
  congr 1
  · rw [← Equiv.sum_comp (finCongr hlen_b.symm)]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  · rw [← Equiv.sum_comp (finCongr (congrArg (· - 1) hlen_b.symm))]
    exact Finset.sum_congr rfl fun i _ ↦ rfl

/-! ### Proposition `p:char-part3`: realizing a difference of ordered set partition counts -/

private theorem le_foldl_max (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hinit, hmem⟩ := ih (max init y)
    refine ⟨le_trans (le_max_left _ _) hinit, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact le_trans (le_max_right _ _) hinit
    · exact hmem x hxs

private theorem foldl_max_le_sum (l : List ℕ) : l.foldl max 0 ≤ l.sum := by
  have h : ∀ init : ℕ, l.foldl max init ≤ max init l.sum := by
    induction l with
    | nil => intro init; simp
    | cons y ys ih =>
      intro init
      refine (ih (max init y)).trans ?_
      simp only [List.sum_cons, max_le_iff]
      exact ⟨⟨le_max_left _ _, le_trans (Nat.le_add_right y _) (le_max_right _ _)⟩,
        le_trans (Nat.le_add_left _ y) (le_max_right _ _)⟩
  simpa using h 0

private theorem orderedSetPartitionCount_eq_zero_of_getElem_neg {a : List ℕ} {b : List ℤ}
    {k : ℕ} (hk : k < b.length) (hneg : b[k] < 0) : orderedSetPartitionCount a b = 0 :=
  orderedSetPartitionCount_eq_zero_of_neg ⟨b[k], List.getElem_mem hk, hneg⟩

/-- **Proposition `p:char-part3`**: for any positive list `c` and nonnegative list `d` with
`c.sum = d.sum + 6`, `(lamList, alphaList) := charDiffLists c d` are positive lists with equal sum
`N ≤ 6 * (d.length + 3) * c.sum`, `lamList` is weakly decreasing, `charDiffLists` is computable in
TM2 polynomial time under both unary and binary encodings, and
`χ^{lamList}(alphaList) = P(c, 2 :: 4 :: d) - P(c, 1 :: 5 :: d)`. -/
theorem spechtCharValue_charDiffLists (c d : List ℕ) (hc : ∀ x ∈ c, 0 < x)
    (hsum : c.sum = d.sum + 6) :
    let res := charDiffLists c d
    ∃ (hlamPos : ∀ x ∈ res.1, 0 < x) (halphaPos : ∀ x ∈ res.2, 0 < x)
      (hsumEq : res.2.sum = res.1.sum),
      res.1.Pairwise (· ≥ ·) ∧
      res.1.sum ≤ 6 * (d.length + 3) * c.sum ∧
      Computability.ComputableInPolyTime
        (Computability.encodeProdList encodeNatListUnary encodeNatListUnary)
        (Computability.encodeProdList encodeNatListUnary encodeNatListUnary)
        (fun p ↦ charDiffLists p.1 p.2) ∧
      Computability.ComputableInPolyTime
        (Computability.encodeProdList Computability.encodeBinaryNatList
          Computability.encodeBinaryNatList)
        (Computability.encodeProdList Computability.encodeBinaryNatList
          Computability.encodeBinaryNatList)
        (fun p ↦ charDiffLists p.1 p.2) ∧
      TauCeti.spechtCharValue (partitionOfPosList res.1 hlamPos)
          (hsumEq ▸ partitionOfPosList res.2 halphaPos) =
        (orderedSetPartitionCount c (2 :: 4 :: d.map Int.ofNat) : ℤ) -
          (orderedSetPartitionCount c (1 :: 5 :: d.map Int.ofNat) : ℤ) := by
  dsimp only
  let dFilt := d.filter (fun x ↦ decide (0 < x))
  let dPos := dFilt.mergeSort (· ≥ ·)
  let m := max (c.foldl max 0) (dPos.foldl max 0) + 5
  let a := 2 :: m :: (m - 3) :: c
  let b := (m + 4) :: (m + 1) :: dPos
  let p := b.length + 1
  have hm5 : 5 ≤ m := by omega
  have hm6 : 6 ≤ m := by
    have hc_ne : c ≠ [] := fun h ↦ by simp [h] at hsum
    obtain ⟨x₀, xs, rfl⟩ := List.exists_cons_of_ne_nil hc_ne
    have hx₀ : 1 ≤ x₀ := hc x₀ (List.mem_cons_self ..)
    have hcm : x₀ ≤ (x₀ :: xs).foldl max 0 :=
      (le_foldl_max (x₀ :: xs) 0).2 x₀ (List.mem_cons_self ..)
    have hmax : (x₀ :: xs).foldl max 0 ≤ max ((x₀ :: xs).foldl max 0) (dPos.foldl max 0) :=
      le_max_left _ _
    omega
  have ha2 : 2 ≤ a.length := by simp [a]
  have ha0 : a[0] = 2 := rfl
  have ha1 : a[1] = m := rfl
  have hadrop : a.drop 2 = (m - 3) :: c := rfl
  have hres1 : (charDiffLists c d).1 = b.map (p * ·) := rfl
  have hres2 : (charDiffLists c d).2 = (p * a[0] + 1) :: (p * a[1] - 1) :: (a.drop 2).map (p * ·) :=
    rfl
  have hdPos_perm : dPos.Perm dFilt := List.mergeSort_perm dFilt _
  have hdPos_pos : ∀ x ∈ dPos, 0 < x := fun x hx ↦ by
    simpa [dFilt] using (List.mem_filter.mp (hdPos_perm.mem_iff.mp hx)).2
  have hdPos_sum : dPos.sum = d.sum := hdPos_perm.sum_eq.trans (sum_filter_pos_nat d)
  have hdPos_le_m : ∀ x ∈ dPos, x + 5 ≤ m := fun x hx ↦ by
    have h1 := (le_foldl_max dPos 0).2 x hx
    have h2 : dPos.foldl max 0 ≤ max (c.foldl max 0) (dPos.foldl max 0) := le_max_right _ _
    omega
  have haPos : ∀ x ∈ a, 0 < x := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx1
    · omega
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · omega
      · rcases List.mem_cons.mp hx2 with rfl | hx3
        · omega
        · exact hc x hx3
  have hbPos : ∀ x ∈ b, 0 < x := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx1
    · omega
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · omega
      · exact hdPos_pos x hx2
  have hbSort : b.Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
      List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, mergeSort_ge_pairwise dFilt⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := hdPos_le_m x hx'; omega
    · have := hdPos_le_m x hx; omega
  have hab_sum : a.sum = b.sum := by simp only [a, b, List.sum_cons, hdPos_sum]; omega
  have hlamPos' : ∀ x ∈ b.map (p * ·), 0 < x := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_pos (Nat.succ_pos _) (hbPos y hy)
  have halphaPos' : ∀ x ∈ (p * a[0] + 1) :: (p * a[1] - 1) :: (a.drop 2).map (p * ·), 0 < x :=
    shiftAlpha_pos ha2 haPos hab_sum
  have hsumEq' : ((p * a[0] + 1) :: (p * a[1] - 1) :: (a.drop 2).map (p * ·)).sum =
      (b.map (p * ·)).sum := by
    rw [shiftAlpha_sum ha2 haPos p (Nat.succ_pos _), sum_map_mul_nat, hab_sum]
  have hlamPos : ∀ x ∈ (charDiffLists c d).1, 0 < x := hres1 ▸ hlamPos'
  have halphaPos : ∀ x ∈ (charDiffLists c d).2, 0 < x := hres2 ▸ halphaPos'
  have hsumEq : (charDiffLists c d).2.sum = (charDiffLists c d).1.sum := by
    rw [hres1, hres2]; exact hsumEq'
  refine ⟨hlamPos, halphaPos, hsumEq, ?_, ?_, computableInPolyTime_charDiffLists_unary,
    computableInPolyTime_charDiffLists_binary, ?_⟩
  · rw [hres1]; exact map_mul_pairwise hbSort
  · rw [hres1, sum_map_mul_nat]
    have hp_le : p ≤ d.length + 3 := by
      have hlen_d : dPos.length ≤ d.length :=
        hdPos_perm.length_eq ▸ List.length_filter_le _ _
      simp only [p, b, List.length_cons]; omega
    have hm_le : m ≤ c.sum + 5 := by
      have h3 : max (c.foldl max 0) (dPos.foldl max 0) ≤ c.sum :=
        max_le (foldl_max_le_sum c) (by have := foldl_max_le_sum dPos; omega)
      omega
    have hb_sum_le : b.sum ≤ 6 * c.sum := by simp only [b, List.sum_cons, hdPos_sum]; omega
    calc p * b.sum ≤ (d.length + 3) * (6 * c.sum) := Nat.mul_le_mul hp_le hb_sum_le
      _ = 6 * (d.length + 3) * c.sum := by ring
  · have hshift := spechtCharValue_scaled_shift_of_sorted a b ha2 haPos hbPos hbSort hab_sum
    dsimp only at hshift
    have hlhs := spechtCharValue_partitionOfPosList_congr hres1 hres2 hlamPos hlamPos'
      halphaPos halphaPos' hsumEq hsumEq'
    rw [hlhs, hshift]
    simp only [ha0, ha1, hadrop, Nat.cast_ofNat]
    have hnonneg_tail : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → ∀ z ∈ x :: y :: d.map Int.ofNat, 0 ≤ z := by
      intro x y hx hy z hz
      rcases List.mem_cons.mp hz with rfl | hz1
      · exact hx
      · rcases List.mem_cons.mp hz1 with rfl | hz2
        · exact hy
        · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hz2; exact Int.natCast_nonneg u
    have hsum1 : (∑ i : Fin b.length,
        (orderedSetPartitionCount ((m - 3) :: c)
          ((b.map Int.ofNat).set i.1 ((b[i] : ℤ) - ((2 : ℤ) + (m : ℤ)))) : ℤ)) =
        (orderedSetPartitionCount c (2 :: 4 :: d.map Int.ofNat) : ℤ) := by
      rw [Finset.sum_eq_single (⟨0, by simp [b]⟩ : Fin b.length)]
      · norm_cast
        have hbin0 : (b.map Int.ofNat).set 0 ((b[0]'(by simp [b]) : ℤ) - ((2 : ℤ) + (m : ℤ))) =
            2 :: ((m + 1 : ℕ) : ℤ) :: dPos.map Int.ofNat := by
          simp only [b, List.map_cons, List.set_cons_zero, List.getElem_cons_zero,
            Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_ofNat]
          congr 1; ring
        change orderedSetPartitionCount ((m - 3) :: c)
            ((b.map Int.ofNat).set 0 ((b[0]'(by simp [b]) : ℤ) - ((2 : ℤ) + (m : ℤ)))) = _
        rw [hbin0, orderedSetPartitionCount_cons_left]
        let B1 : List ℤ := 2 :: ((m + 1 : ℕ) : ℤ) :: dPos.map Int.ofNat
        rw [Finset.sum_eq_single (⟨1, by simp [B1]⟩ : Fin B1.length)]
        · have hset1 : B1.set 1 (B1[1]'(by simp [B1]) - ((m - 3 : ℕ) : ℤ)) =
              2 :: 4 :: dPos.map Int.ofNat := by
            simp only [B1, List.set_cons_succ, List.set_cons_zero, List.getElem_cons_succ,
              List.getElem_cons_zero, Nat.cast_add, Nat.cast_one]
            congr 2; omega
          change orderedSetPartitionCount c
              (B1.set 1 (B1[1]'(by simp [B1]) - ((m - 3 : ℕ) : ℤ))) = _
          rw [hset1,
            orderedSetPartitionCount_perm_right (((hdPos_perm.map Int.ofNat).cons 4).cons 2)]
          have hfilt_eq : (2 :: 4 :: d.map Int.ofNat).filter (fun y ↦ decide (0 < y)) =
              2 :: 4 :: dFilt.map Int.ofNat := by simp [dFilt, filter_pos_map_ofNat]
          rw [← hfilt_eq]
          exact orderedSetPartitionCount_filter_pos_right hc
            (hnonneg_tail 2 4 (by omega) (by omega))
        · intro j _ hj1
          rcases j with ⟨k, hk⟩
          refine orderedSetPartitionCount_eq_zero_of_getElem_neg (k := k)
            (by rw [List.length_set]; exact hk) ?_
          rw [List.getElem_set_self]
          rcases k with _ | _ | k'
          · have h0 : B1[(⟨0, hk⟩ : Fin B1.length)] = (2 : ℤ) := rfl
            rw [h0]; omega
          · exact absurd rfl hj1
          · have hk'' : k' < dPos.length := by simpa [B1] using hk
            have hle := hdPos_le_m dPos[k'] (List.getElem_mem hk'')
            have helem : B1[(⟨k' + 2, hk⟩ : Fin B1.length)] = (dPos[k'] : ℤ) := by simp [B1]
            rw [helem]; omega
        · intro h1; exact absurd (Finset.mem_univ _) h1
      · intro i _ hi0
        norm_cast
        have hilen :
            i.1 < ((b.map Int.ofNat).set i.1 ((b[i] : ℤ) - ((2 : ℤ) + (m : ℤ)))).length := by
          simp
        refine orderedSetPartitionCount_eq_zero_of_neg
          ⟨((b.map Int.ofNat).set i.1 ((b[i] : ℤ) - ((2 : ℤ) + (m : ℤ))))[i.1]'hilen,
            List.getElem_mem hilen, ?_⟩
        rw [List.getElem_set_self]
        rcases i with ⟨k, hk⟩
        rcases k with _ | _ | k'
        · exact absurd rfl hi0
        · have h1 : b[1]'(by simp [b]) = m + 1 := rfl
          change (b[1]'(by simp [b]) : ℤ) - ((2 : ℤ) + (m : ℤ)) < 0
          rw [h1]; omega
        · have hk'' : k' < dPos.length := by simpa [b] using hk
          have hle := hdPos_le_m dPos[k'] (List.getElem_mem hk'')
          have helem : b[k' + 2]'(by simp [b]; omega) = dPos[k'] := rfl
          change (b[k' + 2]'(by simp [b]; omega) : ℤ) - ((2 : ℤ) + (m : ℤ)) < 0
          rw [helem]; omega
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hsum2 : (∑ i : Fin (b.length - 1),
        (orderedSetPartitionCount ((m - 3) :: c)
          (((b.map Int.ofNat).set i.1 ((b[i.1]'(by have := i.isLt; omega) : ℤ) - (2 : ℤ))).set
            (i.1 + 1) ((b[i.1 + 1]'(by have := i.isLt; omega) : ℤ) - (m : ℤ))) : ℤ)) =
        (orderedSetPartitionCount c (1 :: 5 :: d.map Int.ofNat) : ℤ) := by
      rw [Finset.sum_eq_single (⟨0, by simp [b]⟩ : Fin (b.length - 1))]
      · norm_cast
        have hbin0 : ((b.map Int.ofNat).set 0 ((b[0]'(by simp [b]) : ℤ) - (2 : ℤ))).set 1
            ((b[1]'(by simp [b]) : ℤ) - (m : ℤ)) =
            ((m + 2 : ℕ) : ℤ) :: 1 :: dPos.map Int.ofNat := by
          simp only [b, List.map_cons, List.set_cons_zero, List.set_cons_succ,
            List.getElem_cons_zero, List.getElem_cons_succ, Int.ofNat_eq_natCast,
            Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
          exact congrArg₂ List.cons (by ring) (congrArg₂ List.cons (by ring) rfl)
        change orderedSetPartitionCount ((m - 3) :: c)
            (((b.map Int.ofNat).set 0 ((b[0]'(by simp [b]) : ℤ) - (2 : ℤ))).set 1
              ((b[1]'(by simp [b]) : ℤ) - (m : ℤ))) = _
        rw [hbin0, orderedSetPartitionCount_cons_left]
        let B2 : List ℤ := ((m + 2 : ℕ) : ℤ) :: 1 :: dPos.map Int.ofNat
        rw [Finset.sum_eq_single (⟨0, by simp [B2]⟩ : Fin B2.length)]
        · have hset0 : B2.set 0 (B2[0]'(by simp [B2]) - ((m - 3 : ℕ) : ℤ)) =
              5 :: 1 :: dPos.map Int.ofNat := by
            simp only [B2, List.set_cons_zero, List.getElem_cons_zero, Nat.cast_add,
              Nat.cast_ofNat]; congr 1; omega
          change orderedSetPartitionCount c
              (B2.set 0 (B2[0]'(by simp [B2]) - ((m - 3 : ℕ) : ℤ))) = _
          rw [hset0, orderedSetPartitionCount_perm_right
            ((List.Perm.swap 1 5 (dPos.map Int.ofNat)).trans
              (((hdPos_perm.map Int.ofNat).cons 5).cons 1))]
          have hfilt_eq : (1 :: 5 :: d.map Int.ofNat).filter (fun y ↦ decide (0 < y)) =
              1 :: 5 :: dFilt.map Int.ofNat := by simp [dFilt, filter_pos_map_ofNat]
          rw [← hfilt_eq]
          exact orderedSetPartitionCount_filter_pos_right hc
            (hnonneg_tail 1 5 (by omega) (by omega))
        · intro j _ hj0
          have hjlen : j.1 < (B2.set j.1 (B2[j] - ((m - 3 : ℕ) : ℤ))).length := by simp
          refine orderedSetPartitionCount_eq_zero_of_neg
            ⟨(B2.set j.1 (B2[j] - ((m - 3 : ℕ) : ℤ)))[j.1]'hjlen, List.getElem_mem hjlen, ?_⟩
          rw [List.getElem_set_self]
          rcases j with ⟨k, hk⟩
          rcases k with _ | _ | k'
          · exact absurd rfl hj0
          · have h1 : B2[1]'(by simp [B2]) = (1 : ℤ) := rfl
            change B2[1]'(by simp [B2]) - ((m - 3 : ℕ) : ℤ) < 0
            rw [h1]; omega
          · have hk'' : k' < dPos.length := by simpa [B2] using hk
            have hle := hdPos_le_m dPos[k'] (List.getElem_mem hk'')
            have helem : B2[k' + 2]'(by simp [B2]; omega) = (dPos[k'] : ℤ) := by simp [B2]
            change B2[k' + 2]'(by simp [B2]; omega) - ((m - 3 : ℕ) : ℤ) < 0
            rw [helem]; omega
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro i _ hi0
        norm_cast
        have hleni : i.1 + 1 < (((b.map Int.ofNat).set i.1
            ((b[i.1]'(by have := i.isLt; omega) : ℤ) - 2)).set (i.1 + 1)
            ((b[i.1 + 1]'(by have := i.isLt; omega) : ℤ) - (m : ℤ))).length := by
          rw [List.length_set, List.length_set, List.length_map]; have := i.isLt; omega
        refine orderedSetPartitionCount_eq_zero_of_neg
          ⟨(((b.map Int.ofNat).set i.1
              ((b[i.1]'(by have := i.isLt; omega) : ℤ) - 2)).set (i.1 + 1)
              ((b[i.1 + 1]'(by have := i.isLt; omega) : ℤ) - (m : ℤ)))[i.1 + 1]'hleni,
            List.getElem_mem hleni, ?_⟩
        rw [List.getElem_set_self]
        rcases i with ⟨k, hk⟩
        rcases k with _ | k'
        · exact absurd rfl hi0
        · have hk'' : k' < dPos.length := by simp only [b, List.length_cons] at hk; omega
          have hle := hdPos_le_m dPos[k'] (List.getElem_mem hk'')
          have helem : b[k' + 2]'(by simp [b]; omega) = dPos[k'] := rfl
          change (b[k' + 2]'(by simp [b]; omega) : ℤ) - (m : ℤ) < 0
          rw [helem]; omega
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hsum1, hsum2]

/-! ### Concrete non-vacuity checks and unsorted counterexample -/

/-- Explicit counterexample showing that the unsorted statement of Lemma `p:char-part2` fails:
for `a = [1, 2]` and `b = [1, 2]` (`p = 3`), `lam = [6, 3]` and `alpha = [4, 5]`, the Specht
character value `χ^{(6,3)}(5, 4)` equals `0` (matching `bSorted = [2, 1]`), whereas the unsorted
right-hand side evaluates to `0 - 1 = -1`. -/
theorem spechtCharValue_scaled_shift_unsorted_counterexample :
    let a : List ℕ := [1, 2]
    let b : List ℕ := [1, 2]
    let lamList : List ℕ := [6, 3]
    let alphaList : List ℕ := [4, 5]
    have hlamPos : ∀ x ∈ lamList, 0 < x := by decide
    have halphaPos : ∀ x ∈ alphaList, 0 < x := by decide
    have hsum : alphaList.sum = lamList.sum := rfl
    TauCeti.spechtCharValue (partitionOfPosList lamList hlamPos)
        (hsum ▸ partitionOfPosList alphaList halphaPos) = 0 ∧
      ((∑ i : Fin b.length,
        (orderedSetPartitionCount (a.drop 2)
          ((b.map Int.ofNat).set i.1 ((b[i] : ℤ) - ((a[0] : ℤ) + (a[1] : ℤ)))) : ℤ)) -
       (∑ i : Fin (b.length - 1),
        (orderedSetPartitionCount (a.drop 2)
          (((b.map Int.ofNat).set i.1
            ((b[i.1]'(by have := i.isLt; omega) : ℤ) - (a[0] : ℤ))).set
            (i.1 + 1)
            ((b[i.1 + 1]'(by have := i.isLt; omega) : ℤ) - (a[1] : ℤ))) : ℤ))) = -1 := by
  refine ⟨?_, ?_⟩
  · have h := spechtCharValue_scaled_shift_of_sorted [1, 2] [2, 1] (by decide) (by decide)
      (by decide) (by decide) rfl
    dsimp only at h
    have hcongr := spechtCharValue_partitionOfPosList_congr
      (l₁ := [6, 3]) (l₂ := ([2, 1] : List ℕ).map (([2, 1].length + 1) * ·))
      (a₁ := [4, 5])
      (a₂ := (([2, 1].length + 1) * [1, 2][0] + 1) ::
        (([2, 1].length + 1) * [1, 2][1] - 1) :: ([1, 2].drop 2).map (([2, 1].length + 1) * ·))
      rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
    rw [hcongr, h]
    have hs1 : (∑ i : Fin ([2, 1] : List ℕ).length,
        (orderedSetPartitionCount ([1, 2].drop 2)
          (([2, 1].map Int.ofNat).set i.1
            ((([2, 1] : List ℕ)[i] : ℤ) - ((([1, 2] : List ℕ)[0] : ℤ) +
              (([1, 2] : List ℕ)[1] : ℤ)))) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      fin_cases i <;> simp [orderedSetPartitionCount_nil_left]
    have hs2 : (∑ i : Fin (([2, 1] : List ℕ).length - 1),
        (orderedSetPartitionCount ([1, 2].drop 2)
          ((([2, 1].map Int.ofNat).set i.1 ((([2, 1] : List ℕ)[i.1] : ℤ) -
            (([1, 2] : List ℕ)[0] : ℤ))).set
            (i.1 + 1)
            ((([2, 1] : List ℕ)[i.1 + 1] : ℤ) - (([1, 2] : List ℕ)[1] : ℤ))) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      fin_cases i; simp [orderedSetPartitionCount_nil_left]
    rw [hs1, hs2]; rfl
  · have hu1 : (∑ i : Fin ([1, 2] : List ℕ).length,
        (orderedSetPartitionCount ([1, 2].drop 2)
          (([1, 2].map Int.ofNat).set i.1
            ((([1, 2] : List ℕ)[i] : ℤ) - ((([1, 2] : List ℕ)[0] : ℤ) +
              (([1, 2] : List ℕ)[1] : ℤ)))) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      fin_cases i <;> simp [orderedSetPartitionCount_nil_left]
    have hu2 : (∑ i : Fin (([1, 2] : List ℕ).length - 1),
        (orderedSetPartitionCount ([1, 2].drop 2)
          ((([1, 2].map Int.ofNat).set i.1 ((([1, 2] : List ℕ)[i.1] : ℤ) -
            (([1, 2] : List ℕ)[0] : ℤ))).set
            (i.1 + 1) ((([1, 2] : List ℕ)[i.1 + 1] : ℤ) - (([1, 2] : List ℕ)[1] : ℤ))) : ℤ)) =
        1 := by
      rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin (([1, 2] : List ℕ).length - 1))]
      · simp [orderedSetPartitionCount_nil_left]
      · intro i _ hi
        have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
        exact absurd (Fin.ext hi0) hi
      · intro h0; exact absurd (Finset.mem_univ _) h0
    change (∑ i : Fin ([1, 2] : List ℕ).length, _) -
      (∑ i : Fin (([1, 2] : List ℕ).length - 1), _) = -1
    rw [hu1, hu2]; rfl

/-- Concrete evaluation check: for `S_3`, `χ^{(2,1)}(1, 1, 1) = 2` (the degree of the standard
representation of `S_3`), verified directly via
`spechtCharValue_eq_sum_sign_orderedSetPartitionCount`. -/
theorem spechtCharValue_two_one_ones :
    TauCeti.spechtCharValue (partitionOfPosList [2, 1] (by decide))
      ((rfl : [1, 1, 1].sum = [2, 1].sum) ▸ partitionOfPosList [1, 1, 1] (by decide)) = 2 := by
  rw [spechtCharValue_eq_sum_sign_orderedSetPartitionCount
    (partitionOfPosList [2, 1] (by decide)) (ℓ := 2) (by decide) [1, 1, 1] (by decide) rfl]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
  have hparts : partitionPartsList (partitionOfPosList [2, 1] (by decide)) = [2, 1] :=
    partitionPartsList_partitionOfPosList_of_pairwise [2, 1] (by decide) (by decide)
  have hbin1 : shiftedBinSizes (partitionOfPosList [2, 1] (by decide)) 2 1 = [2, 1] := by
    rw [shiftedBinSizes_def, hparts]; decide
  have hbin2 : shiftedBinSizes (partitionOfPosList [2, 1] (by decide)) 2 (Equiv.swap 0 1) =
      [3, 0] := by
    rw [shiftedBinSizes_def, hparts]; decide
  rw [map_one, hsign, Units.val_one, Units.val_neg, Units.val_one, one_mul, neg_one_mul,
    hbin1, hbin2, orderedSetPartitionCount_eq_card_filter,
    orderedSetPartitionCount_eq_card_filter]
  decide

end Papers.arxiv_2207_05423
