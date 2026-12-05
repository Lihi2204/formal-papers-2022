module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Miller, "The $\mathcal{R}$-height of
   semigroups and their bi-ideals", arXiv:2204.03377, https://arxiv.org/abs/2204.03377v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03377.AttainingBoundsBiIdeal

/-!
# Attainability of Bi-Ideal and Brandt Extension $\mathcal{R}$-Height Bounds

Completes Section 3's introductory subsemigroup remark and Section 4 (`sec:attainbounds`) through
Question (3) of Craig Miller, *"The $\mathcal{R}$-height of semigroups and their bi-ideals"*
(`arXiv:2204.03377v1`, lines 191 and 415–594):

1. Subsemigroup contrast (`main.tex:191`): `rHeight_multiplicative_int`, `nonnegIntSubsemigroup`,
   `rHeight_multiplicative_nat`, `rHeight_nonnegIntSubsemigroup`.
2. Theorem `\label{thm:bi-ideal}` and Question (2) (`main.tex:415, 429–470`):
   `ofElem_zero_mem_biIdealWitness`, `mul_biIdealWitness_ofElem_zero_one`,
   `mul_biIdealWitness_ofElem_zero_two`, `thm_biIdeal`,
   `exists_biIdeal_rHeight_eq_three_mul_sub_two`.
3. Figure `\label{fig:bi-ideal,n=2}` (`main.tex:509–534`): `fig_biIdeal_n2`.
4. Brandt subsemigroup remark (`main.tex:549`): `subsemigroupYztEquivBrandt`,
   `subsemigroupYzt_card`.
5. Eq. `\label{eqtn:Brandt}`, Theorem `\label{thm:Brandt}`, and Question (3) (`main.tex:552–593`):
   `eqtn_brandt`, `thm_brandt`, `exists_finite_rightIdeal_rHeight_eq_two_mul_sub_one`.

## Source correspondence

- `main.tex` (`arXiv:2204.03377v1`):
  - `main.tex:191` → `rHeight_multiplicative_int`, `rHeight_multiplicative_nat`,
    `rHeight_nonnegIntSubsemigroup`.
  - `\label{thm:bi-ideal}`, Question (2) (`main.tex:415, 429–470`) → `thm_biIdeal`,
    `exists_biIdeal_rHeight_eq_three_mul_sub_two`.
  - `\label{fig:bi-ideal,n=2}` (`main.tex:509–534`) → `fig_biIdeal_n2`.
  - Brandt remark (`main.tex:549`) → `subsemigroupYztEquivBrandt`, `subsemigroupYzt_card`.
  - `\label{eqtn:Brandt}`, Question (3) (`main.tex:552–593`) →
    `eqtn_brandt`, `thm_brandt`, `exists_finite_rightIdeal_rHeight_eq_two_mul_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03377

open Semigroup

/-! ### 1. Subsemigroups Do Not Inherit Finite $\mathcal{R}$-Height (`main.tex:191`) -/

section IntegerSubsemigroupRemark

/-- The group of integers `Multiplicative ℤ` has $\mathcal{R}$-height $1$. -/
theorem rHeight_multiplicative_int : rHeight (Multiplicative ℤ) = 1 :=
  (isRightSimple_iff_forall_exists_mul.mpr fun a b ↦
    ⟨a⁻¹ * b, mul_inv_cancel_left a b⟩).rHeight_eq_one

/-- The subsemigroup of nonnegative integers inside `Multiplicative ℤ`. -/
def nonnegIntSubsemigroup : Subsemigroup (Multiplicative ℤ) where
  carrier := {x : Multiplicative ℤ | 0 ≤ x.toAdd}
  mul_mem' {a b} ha hb := by
    change (0 : ℤ) ≤ (a * b).toAdd; rw [toAdd_mul]; exact add_nonneg ha hb

/-- Definitional characterization of the carrier of `nonnegIntSubsemigroup`. -/
lemma nonnegIntSubsemigroup_def :
    (nonnegIntSubsemigroup : Set (Multiplicative ℤ)) =
      {x : Multiplicative ℤ | 0 ≤ x.toAdd} := by rfl

/-- Membership characterization for `nonnegIntSubsemigroup`. -/
@[simp]
theorem mem_nonnegIntSubsemigroup_iff {x : Multiplicative ℤ} :
    x ∈ nonnegIntSubsemigroup ↔ 0 ≤ x.toAdd := by rfl

/-- The additive semigroup of natural numbers `Multiplicative ℕ` has infinite
$\mathcal{R}$-height. -/
theorem rHeight_multiplicative_nat : rHeight (Multiplicative ℕ) = ⊤ := by
  rw [rHeight_def, Set.chainHeight_eq_top_iff]; intro n
  refine Set.exists_isChain_of_le_chainHeight n (rHeight_def (S := Multiplicative ℕ) ▸
    le_rHeight_iff.mpr ⟨fun i : Fin n ↦ Multiplicative.ofAdd (n - 1 - i.1), fun i j hij ↦ ⟨?_, ?_⟩⟩)
  · have hij' : i.1 < j.1 := hij
    refine greenRLE_iff.mpr
      ⟨(Multiplicative.ofAdd ((n - 1 - i.1) - (n - 1 - j.1)) : Multiplicative ℕ), ?_⟩
    rw [← WithOne.coe_mul, WithOne.coe_inj, ← ofAdd_add]; congr 1; omega
  · intro hback; obtain ⟨u, hu⟩ := greenRLE_iff.mp hback; have hij' : i.1 < j.1 := hij
    cases u with
    | one =>
      rw [mul_one, WithOne.coe_inj] at hu
      have hEq := congrArg Multiplicative.toAdd hu; simp only [toAdd_ofAdd] at hEq; omega
    | coe c =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      have hEq := congrArg Multiplicative.toAdd hu
      simp only [toAdd_mul, toAdd_ofAdd] at hEq; omega

private def nonnegIntMulEquivNat : nonnegIntSubsemigroup ≃* Multiplicative ℕ where
  toFun x := Multiplicative.ofAdd x.1.toAdd.toNat
  invFun k := ⟨Multiplicative.ofAdd (k.toAdd : ℤ), Int.natCast_nonneg _⟩
  left_inv x := Subtype.ext (Multiplicative.toAdd.injective (by
    simp only [toAdd_ofAdd]; exact Int.toNat_of_nonneg (mem_nonnegIntSubsemigroup_iff.mp x.2)))
  right_inv k := Multiplicative.toAdd.injective (by simp only [toAdd_ofAdd, Int.toNat_natCast])
  map_mul' x y := by
    apply Multiplicative.toAdd.injective; simp only [toAdd_mul, toAdd_ofAdd]
    have hx : (0 : ℤ) ≤ x.1.toAdd := mem_nonnegIntSubsemigroup_iff.mp x.2
    have hy : (0 : ℤ) ≤ y.1.toAdd := mem_nonnegIntSubsemigroup_iff.mp y.2
    change (x.1.toAdd + y.1.toAdd).toNat = x.1.toAdd.toNat + y.1.toAdd.toNat; omega

/-- The subsemigroup `nonnegIntSubsemigroup` of `Multiplicative ℤ` has infinite
$\mathcal{R}$-height. -/
theorem rHeight_nonnegIntSubsemigroup : rHeight nonnegIntSubsemigroup = ⊤ :=
  nonnegIntMulEquivNat.rHeight_eq.trans rHeight_multiplicative_nat

end IntegerSubsemigroupRemark

/-! ### 2. Theorem `\label{thm:bi-ideal}` and Question (2) (`main.tex:415, 429–470`) -/

section TheoremBiIdeal

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
private lemma fin4_cases (r : Fin 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp

private lemma rel_quad {n : ℕ} (a b c d : BiIdealGen)
    (h : (↑(FreeSemigroup.of a * FreeSemigroup.of b * FreeSemigroup.of c * FreeSemigroup.of d),
      ↑(FreeSemigroup.of a)) ∈ biIdealRels n) :
    biIdealOf n a * biIdealOf n b * biIdealOf n c * biIdealOf n d = biIdealOf n a := by
  simpa only [biIdealOf_def, PresentedSemigroupWithZero.of_def, WithZero.coe_mul, map_mul] using
    PresentedSemigroupWithZero.mk_eq_mk_of_mem h

private lemma rel_pair_zero {n : ℕ} (a b : BiIdealGen)
    (h : (↑(FreeSemigroup.of a * FreeSemigroup.of b),
      (0 : WithZero (FreeSemigroup BiIdealGen))) ∈ biIdealRels n) :
    biIdealOf n a * biIdealOf n b = 0 := by
  have hm := (PresentedSemigroupWithZero.mk_eq_mk_of_mem h).trans
    (PresentedSemigroupWithZero.mk_zero (R := biIdealRels n))
  simpa only [biIdealOf_def, PresentedSemigroupWithZero.of_def, WithZero.coe_mul, map_mul] using hm

private lemma rel_yzty (n : ℕ) :
    biIdealOf n .y * biIdealOf n .z * biIdealOf n .t * biIdealOf n .y = biIdealOf n .y :=
  rel_quad .y .z .t .y (by rw [biIdealRels_def]; simp)
private lemma rel_ztyz (n : ℕ) :
    biIdealOf n .z * biIdealOf n .t * biIdealOf n .y * biIdealOf n .z = biIdealOf n .z :=
  rel_quad .z .t .y .z (by rw [biIdealRels_def]; simp)
private lemma rel_yy (n : ℕ) : biIdealOf n .y * biIdealOf n .y = 0 :=
  rel_pair_zero .y .y (by rw [biIdealRels_def]; simp)
private lemma rel_zx (n : ℕ) : biIdealOf n .z * biIdealOf n .x = 0 :=
  rel_pair_zero .z .x (by rw [biIdealRels_def]; simp)
private lemma rel_zy (n : ℕ) : biIdealOf n .z * biIdealOf n .y = 0 :=
  rel_pair_zero .z .y (by rw [biIdealRels_def]; simp)
private lemma rel_zz (n : ℕ) : biIdealOf n .z * biIdealOf n .z = 0 :=
  rel_pair_zero .z .z (by rw [biIdealRels_def]; simp)

private lemma x_mem_B (n : ℕ) : biIdealOf n .x ∈ biIdealWitness n :=
  mem_biIdealWitness_iff.mpr (Or.inl (by rw [biIdealGenSet_def]; simp))
private lemma y_mem_B (n : ℕ) : biIdealOf n .y ∈ biIdealWitness n :=
  mem_biIdealWitness_iff.mpr (Or.inl (by rw [biIdealGenSet_def]; simp))
private lemma z_mem_B (n : ℕ) : biIdealOf n .z ∈ biIdealWitness n :=
  mem_biIdealWitness_iff.mpr (Or.inl (by rw [biIdealGenSet_def]; simp))
private lemma tx_mem_B (n : ℕ) : biIdealOf n .t * biIdealOf n .x ∈ biIdealWitness n :=
  mem_biIdealWitness_iff.mpr (Or.inl (by rw [biIdealGenSet_def]; simp))

private lemma ofElem_mem_biIdealWitness_iff {n : ℕ} (hn : 2 ≤ n)
    (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3) :
    ofElem n r k c ∈ biIdealWitness n ↔
      ¬ ((r = 1 ∧ k.1 = 0 ∧ c = 2) ∨ (r = 2 ∧ k.1 = 0 ∧ c = 1) ∨ (r = 3 ∧ k.1 = 0)) := by
  have h0n : 0 < n - 1 := by omega
  obtain ⟨_, _, _, _, _, hyzt, _, hzt, _, ht, hty, htyz⟩ := ofElem_k0_eq (n := n) h0n
  rw [mem_biIdealWitness_iff_not_mem_excluded hn, biIdealExcluded_def]
  constructor
  · intro hnot hbad; apply hnot
    rcases hbad with ⟨rfl, hk, rfl⟩ | ⟨rfl, hk, rfl⟩ | ⟨rfl, hk⟩
    all_goals obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk
    · simp [hyzt]
    · simp [hzt]
    · rcases fin3_cases c with rfl | rfl | rfl <;> simp [ht, hty, htyz]
  · intro hok hex; apply hok
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hex
    rcases hex with h | h | h | h | h
    · rw [← ht, ofElem_inj hn] at h; exact Or.inr (Or.inr ⟨h.1, by simp [h.2.1]⟩)
    · rw [← hzt, ofElem_inj hn] at h; exact Or.inr (Or.inl ⟨h.1, by simp [h.2.1], h.2.2⟩)
    · rw [← hty, ofElem_inj hn] at h; exact Or.inr (Or.inr ⟨h.1, by simp [h.2.1]⟩)
    · rw [← hyzt, ofElem_inj hn] at h; exact Or.inl ⟨h.1, by simp [h.2.1], h.2.2⟩
    · rw [← htyz, ofElem_inj hn] at h; exact Or.inr (Or.inr ⟨h.1, by simp [h.2.1]⟩)

/-- Every normal-form element in row `0` belongs to `biIdealWitness n` ($n \ge 2$). -/
theorem ofElem_zero_mem_biIdealWitness {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) (c : Fin 3) :
    ofElem n 0 k c ∈ biIdealWitness n :=
  (ofElem_mem_biIdealWitness_iff hn 0 k c).mpr (by simp)

private def powX' (n m : ℕ) : BiIdealSemigroup n :=
  PresentedSemigroupWithZero.mk (biIdealRels n) (fsPowSucc .x m)

private lemma powX'_succ (n m : ℕ) : powX' n (m + 1) = powX' n m * biIdealOf n .x := by
  unfold powX'
  rw [fsPowSucc_succ, WithZero.coe_mul, map_mul, biIdealOf_def,
    PresentedSemigroupWithZero.of_def]

private lemma powX'_mul_yzt_right (n m : ℕ) :
    powX' n m * (biIdealOf n .y * (biIdealOf n .z * biIdealOf n .t)) = powX' n m := by
  have hxyzt : biIdealOf n .x * (biIdealOf n .y * (biIdealOf n .z * biIdealOf n .t)) =
      biIdealOf n .x := by
    simpa only [mul_assoc] using rel_quad .x .y .z .t (by rw [biIdealRels_def]; simp)
  induction m with
  | zero =>
    simpa only [powX', fsPowSucc_zero, biIdealOf_def, PresentedSemigroupWithZero.of_def]
      using hxyzt
  | succ m _ =>
    rw [powX'_succ, mul_assoc, hxyzt]

private lemma ofElem_zero_zero_eq_powX' {n : ℕ} (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m < n - 1), ofElem n 0 ⟨m, hm⟩ 0 = powX' n m := by
  intro m; induction m with
  | zero =>
    intro hm
    exact (ofElem_k0_eq hm).1.trans
      (by rw [powX', fsPowSucc_zero, biIdealOf_def, PresentedSemigroupWithZero.of_def])
  | succ m ih =>
    intro hm; have hm' : m < n - 1 := by omega
    calc ofElem n 0 ⟨m + 1, hm⟩ 0
        = ofElem n 0 ⟨m, hm'⟩ 2 * (biIdealOf n .t * biIdealOf n .x) :=
          (ofElem_zero_two_mul_tx hn (k := ⟨m, hm'⟩) hm).symm
      _ = (powX' n m * (biIdealOf n .y * (biIdealOf n .z * biIdealOf n .t))) *
            biIdealOf n .x := by
          rw [← ofElem_zero_mul_z, ← ofElem_zero_mul_y, ih hm']; simp only [mul_assoc]
      _ = powX' n (m + 1) := by
          rw [powX'_mul_yzt_right, ← powX'_succ]

private lemma ofElem_zero_two_mul_tx_zero {n : ℕ} (hn : 2 ≤ n) {k : Fin (n - 1)}
    (hk : ¬ k.1 + 1 < n - 1) :
    ofElem n 0 k 2 * (biIdealOf n .t * biIdealOf n .x) = 0 := by
  have hkEq : k.1 + 1 = n - 1 := by have := k.isLt; omega
  have heq : ofElem n 0 k 0 = powX' n k.1 := by
    simpa only [Fin.eta] using ofElem_zero_zero_eq_powX' hn k.1 k.isLt
  have hrel : powX' n (n - 1) = 0 :=
    (PresentedSemigroupWithZero.mk_eq_mk_of_mem (by rw [biIdealRels_def]; simp)).trans
      (PresentedSemigroupWithZero.mk_zero (R := biIdealRels n))
  calc ofElem n 0 k 2 * (biIdealOf n .t * biIdealOf n .x)
      = (powX' n k.1 * (biIdealOf n .y * (biIdealOf n .z * biIdealOf n .t))) *
          biIdealOf n .x := by
        rw [← ofElem_zero_mul_z, ← ofElem_zero_mul_y, heq]; simp only [mul_assoc]
    _ = 0 := by
        rw [powX'_mul_yzt_right, ← powX'_succ, hkEq, hrel]

private lemma ofElem_zero_two_mul_genSet {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    {x₁ : BiIdealSemigroup n} (hx₁ : x₁ ∈ biIdealGenSet n) :
    ofElem n 0 k 2 * x₁ = 0 ∨
      ∃ hk : k.1 + 1 < n - 1, ofElem n 0 k 2 * x₁ = ofElem n 0 ⟨k.1 + 1, hk⟩ 0 := by
  rw [biIdealGenSet_def] at hx₁
  rcases hx₁ with rfl | rfl | rfl | rfl
  · left; rw [← ofElem_zero_mul_z, mul_assoc, rel_zx, mul_zero]
  · left; rw [← ofElem_zero_mul_z, mul_assoc, rel_zy, mul_zero]
  · left; rw [← ofElem_zero_mul_z, mul_assoc, rel_zz, mul_zero]
  · by_cases hk : k.1 + 1 < n - 1
    · exact Or.inr ⟨hk, ofElem_zero_two_mul_tx hn hk⟩
    · left; exact ofElem_zero_two_mul_tx_zero hn hk

private lemma ofElem_zero_two_mul_biIdeal_ne_self {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    {b : BiIdealSemigroup n} (hb : b ∈ biIdealWitness n) :
    ofElem n 0 k 2 * b ≠ ofElem n 0 k 2 := by
  intro heq
  have hne : ∀ {x₁ : BiIdealSemigroup n} (_ : x₁ ∈ biIdealGenSet n)
      (u : WithOne (BiIdealSemigroup n)),
      ((ofElem n 0 k 2 * x₁ : BiIdealSemigroup n) : WithOne (BiIdealSemigroup n)) * u ≠
        (ofElem n 0 k 2 : BiIdealSemigroup n) := fun hx₁ u hmul ↦ by
    rcases ofElem_zero_two_mul_genSet hn k hx₁ with h0 | ⟨hk, hstep⟩
    · rw [h0] at hmul
      cases u with
      | one => rw [mul_one, WithOne.coe_inj] at hmul; exact ofElem_ne_zero hn 0 k 2 hmul.symm
      | coe w =>
        rw [← WithOne.coe_mul, WithOne.coe_inj, zero_mul] at hmul
        exact ofElem_ne_zero hn 0 k 2 hmul.symm
    · rw [hstep] at hmul
      have hk_le := ((greenRLE_ofElem_iff hn).mp (greenRLE_iff.mpr ⟨u, hmul⟩)).2
      dsimp at hk_le; omega
  rcases mem_biIdealWitness_iff.mp hb with hbX | ⟨x₁, hx₁, u, x₂, _, hxb⟩
  · exact hne hbX 1 (by simpa only [mul_one, WithOne.coe_inj] using heq)
  · apply hne hx₁ (u * x₂)
    have h := congrArg (fun t : WithOne (BiIdealSemigroup n) ↦ (ofElem n 0 k 2 : WithOne _) * t)
      hxb
    rw [← WithOne.coe_mul, heq] at h; simpa only [WithOne.coe_mul, mul_assoc] using h

private lemma exists_biIdeal_mul_reach_zero {n : ℕ} (hn : 2 ≤ n) :
    ∀ (d : ℕ) (k j : Fin (n - 1)), j.1 = k.1 + 1 + d →
      ∃ b ∈ biIdealWitness n, ofElem n 0 k 2 * b = ofElem n 0 j 0 := by
  intro d; induction d with
  | zero =>
    intro k j hjk; refine ⟨biIdealOf n .t * biIdealOf n .x, tx_mem_B n, ?_⟩
    have hj : j = ⟨k.1 + 1, by omega⟩ := Fin.ext hjk
    rw [hj]; exact ofElem_zero_two_mul_tx hn (by omega)
  | succ d ih =>
    intro k j hjk; have hj' : k.1 + 1 + d < n - 1 := by have := j.isLt; omega
    obtain ⟨b, hbB, hbmul⟩ := ih k ⟨k.1 + 1 + d, hj'⟩ rfl
    refine ⟨b * (biIdealOf n .y * biIdealOf n .z * (biIdealOf n .t * biIdealOf n .x)),
      (biIdealWitness n).mul_mem hbB ((biIdealWitness n).mul_mem
        ((biIdealWitness n).mul_mem (y_mem_B n) (z_mem_B n)) (tx_mem_B n)), ?_⟩
    have hj : j = ⟨(k.1 + 1 + d) + 1, by omega⟩ := Fin.ext (by omega)
    rw [hj]; simp only [← mul_assoc]; rw [hbmul, ofElem_zero_mul_y, ofElem_zero_mul_z, mul_assoc]
    exact ofElem_zero_two_mul_tx hn (by have := j.isLt; dsimp; omega)

private lemma exists_biIdeal_mul_reach {n : ℕ} (hn : 2 ≤ n) {k j : Fin (n - 1)}
    (hkj : k.1 < j.1) (c : Fin 3) :
    ∃ b ∈ biIdealWitness n, ofElem n 0 k 2 * b = ofElem n 0 j c := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkj)
  obtain ⟨b, hbB, hbmul⟩ := exists_biIdeal_mul_reach_zero hn d k j (by omega)
  rcases fin3_cases c with rfl | rfl | rfl
  · exact ⟨b, hbB, hbmul⟩
  · exact ⟨b * biIdealOf n .y, (biIdealWitness n).mul_mem hbB (y_mem_B n),
      by rw [← mul_assoc, hbmul, ofElem_zero_mul_y]⟩
  · exact ⟨b * (biIdealOf n .y * biIdealOf n .z),
      (biIdealWitness n).mul_mem hbB ((biIdealWitness n).mul_mem (y_mem_B n) (z_mem_B n)),
      by rw [← mul_assoc, hbmul, ← mul_assoc, ofElem_zero_mul_y, ofElem_zero_mul_z]⟩

private lemma mul_biIdealWitness_ofElem_zero_forward {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (c₀ : Fin 3) {b s : BiIdealSemigroup n} (hb : b ∈ biIdealWitness n)
    (hmul : ofElem n 0 k c₀ * b = s) :
    s = 0 ∨ (∃ c' : Fin 3, c₀.1 ≤ c'.1 ∧ s = ofElem n 0 k c') ∨
      ∃ (j : Fin (n - 1)) (c : Fin 3), k.1 < j.1 ∧ s = ofElem n 0 j c := by
  subst hmul
  rcases exists_ofElem_or_zero hn (ofElem n 0 k c₀ * b) with h0 | ⟨r', k', c', heq⟩
  · exact Or.inl h0
  · rw [heq]
    obtain ⟨rfl, hk_le⟩ := (greenRLE_ofElem_iff hn).mp
      (greenRLE_iff.mpr ⟨(b : BiIdealSemigroup n), by rw [← WithOne.coe_mul, heq]⟩)
    rcases lt_or_eq_of_le hk_le with hlt | hk_eq
    · exact Or.inr (Or.inr ⟨k', c', hlt, rfl⟩)
    · have hk_eq' : k' = k := Fin.ext hk_eq.symm; rw [hk_eq'] at heq ⊢
      by_cases hltc : c'.1 < c₀.1
      · exact False.elim (ofElem_act_elem0_col12 hn hb hltc heq)
      · exact Or.inr (Or.inl ⟨c', Nat.le_of_not_lt hltc, rfl⟩)

/-- **Equation (`main.tex:462`)**: For $n \ge 2$ and $k \in \mathrm{Fin}(n - 1)$ (representing
$x^{k+1} y z$), $x^{k+1} y z B = \{0\} \cup \{x^{j+1}, x^{j+1} y, x^{j+1} y z : k < j < n - 1\}$. -/
theorem mul_biIdealWitness_ofElem_zero_two {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (s : BiIdealSemigroup n) :
    (∃ b ∈ biIdealWitness n, ofElem n 0 k 2 * b = s) ↔
      s = 0 ∨ ∃ (j : Fin (n - 1)) (c : Fin 3), k.1 < j.1 ∧ s = ofElem n 0 j c := by
  constructor
  · rintro ⟨b, hbB, hmul⟩
    rcases mul_biIdealWitness_ofElem_zero_forward hn k 2 hbB hmul with
      rfl | ⟨c', hc', rfl⟩ | ⟨j, c, hkj, rfl⟩
    · exact Or.inl rfl
    · obtain rfl : c' = 2 := Fin.ext (by have := c'.isLt; dsimp at hc'; omega)
      exact False.elim (ofElem_zero_two_mul_biIdeal_ne_self hn k hbB hmul)
    · exact Or.inr ⟨j, c, hkj, rfl⟩
  · rintro (rfl | ⟨j, c, hkj, rfl⟩)
    · exact ⟨0, zero_mem_biIdealWitness n, mul_zero _⟩
    · exact exists_biIdeal_mul_reach hn hkj c

/-- **Equation (`main.tex:460`)**: For $n \ge 2$ and $k \in \mathrm{Fin}(n - 1)$ (representing
$x^{k+1} y$), $x^{k+1} y B = \{0, x^{k+1} y, x^{k+1} y z\} \cup
\{x^{j+1}, x^{j+1} y, x^{j+1} y z : k < j < n - 1\}$. -/
theorem mul_biIdealWitness_ofElem_zero_one {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1))
    (s : BiIdealSemigroup n) :
    (∃ b ∈ biIdealWitness n, ofElem n 0 k 1 * b = s) ↔
      s = 0 ∨ s = ofElem n 0 k 1 ∨ s = ofElem n 0 k 2 ∨
        ∃ (j : Fin (n - 1)) (c : Fin 3), k.1 < j.1 ∧ s = ofElem n 0 j c := by
  constructor
  · rintro ⟨b, hbB, hmul⟩
    rcases mul_biIdealWitness_ofElem_zero_forward hn k 1 hbB hmul with
      rfl | ⟨c', hc', rfl⟩ | ⟨j, c, hkj, rfl⟩
    · exact Or.inl rfl
    · rcases fin3_cases c' with rfl | rfl | rfl
      · exact absurd hc' (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨j, c, hkj, rfl⟩))
  · rintro (rfl | rfl | rfl | ⟨j, c, hkj, rfl⟩)
    · exact ⟨0, zero_mem_biIdealWitness n, mul_zero _⟩
    · refine ⟨biIdealOf n .z * biIdealOf n .t * biIdealOf n .y,
        (biIdealWitness n).mul_mul_mem (biIdealOf n .t) (z_mem_B n) (y_mem_B n), ?_⟩
      have h0 : ofElem n 0 k 0 = powX' n k.1 := by
        simpa only [Fin.eta] using ofElem_zero_zero_eq_powX' hn k.1 k.isLt
      have hyzty : biIdealOf n .y * (biIdealOf n .z * (biIdealOf n .t * biIdealOf n .y)) =
          biIdealOf n .y := by simpa only [mul_assoc] using rel_yzty n
      rw [← ofElem_zero_mul_y, h0]; simp only [mul_assoc]; rw [hyzty]
    · exact ⟨biIdealOf n .z, z_mem_B n, ofElem_zero_mul_z n k⟩
    · obtain ⟨b, hbB, hbmul⟩ := exists_biIdeal_mul_reach hn hkj c
      exact ⟨biIdealOf n .z * b, (biIdealWitness n).mul_mem (z_mem_B n) hbB,
        by rw [← mul_assoc, ofElem_zero_mul_z, hbmul]⟩

private noncomputable def biIdealChainElem {n : ℕ} (hn : 2 ≤ n) (i : Fin (3 * n - 2)) :
    biIdealWitness n :=
  if _ : i.1 = 0 then ⟨0, zero_mem_biIdealWitness n⟩
  else
    let idx := (3 * n - 3) - i.1
    ⟨ofElem n 0 ⟨idx / 3, by have := i.isLt; omega⟩ ⟨idx % 3, Nat.mod_lt _ (by decide)⟩,
      ofElem_zero_mem_biIdealWitness hn _ _⟩

private lemma biIdealChainElem_succ_le {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : m + 1 < 3 * (n - 1)) :
    let mkB : ∀ t, t < 3 * (n - 1) → biIdealWitness n := fun t _ ↦
      ⟨ofElem n 0 ⟨t / 3, by omega⟩ ⟨t % 3, Nat.mod_lt _ (by decide)⟩,
        ofElem_zero_mem_biIdealWitness hn _ _⟩
    GreenRLE (mkB (m + 1) hm) (mkB m (by omega)) := by
  intro mkB; have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · refine greenRLE_iff.mpr ⟨(⟨biIdealOf n .y, y_mem_B n⟩ : biIdealWitness n), ?_⟩
    rw [← WithOne.coe_mul, WithOne.coe_inj]; apply Subtype.ext
    simpa [mkB, Fin.ext_iff, h0, show (m + 1) / 3 = m / 3 by omega,
      show (m + 1) % 3 = 1 by omega] using ofElem_zero_mul_y n ⟨m / 3, by omega⟩
  · refine greenRLE_iff.mpr ⟨(⟨biIdealOf n .z, z_mem_B n⟩ : biIdealWitness n), ?_⟩
    rw [← WithOne.coe_mul, WithOne.coe_inj]; apply Subtype.ext
    simpa [mkB, Fin.ext_iff, h1, show (m + 1) / 3 = m / 3 by omega,
      show (m + 1) % 3 = 2 by omega] using ofElem_zero_mul_z n ⟨m / 3, by omega⟩
  · refine greenRLE_iff.mpr
      ⟨(⟨biIdealOf n .t * biIdealOf n .x, tx_mem_B n⟩ : biIdealWitness n), ?_⟩
    rw [← WithOne.coe_mul, WithOne.coe_inj]; apply Subtype.ext
    have hstep := ofElem_zero_two_mul_tx hn (k := ⟨m / 3, by omega⟩) (by dsimp; omega)
    simpa [mkB, Fin.ext_iff, h2, show (m + 1) / 3 = m / 3 + 1 by omega,
      show (m + 1) % 3 = 0 by omega] using hstep

private lemma biIdealChainElem_idx_le {n : ℕ} (hn : 2 ≤ n) :
    ∀ (d m₁ : ℕ) (hm₁ : m₁ + d < 3 * (n - 1)),
      let mkB : ∀ t, t < 3 * (n - 1) → biIdealWitness n := fun t _ ↦
        ⟨ofElem n 0 ⟨t / 3, by omega⟩ ⟨t % 3, Nat.mod_lt _ (by decide)⟩,
          ofElem_zero_mem_biIdealWitness hn _ _⟩
      GreenRLE (mkB (m₁ + d) hm₁) (mkB m₁ (by omega)) := by
  intro d; induction d with
  | zero => intro _ _ _; exact GreenRLE.refl _
  | succ d ih =>
    intro m₁ hm₁ _
    exact (biIdealChainElem_succ_le hn (m := m₁ + d) hm₁).trans (ih m₁ (by omega))

/-- **Theorem**: For $n \ge 2$, the presentation semigroup
$S = \mathrm{BiIdealSemigroup}\ n$ satisfies $\HR(S) = n$ and its bi-ideal
$B = \mathrm{biIdealWitness}\ n$ attains $\HR(B) = 3n - 2$. -/
theorem thm_biIdeal {n : ℕ} (hn : 2 ≤ n) :
    rHeight (BiIdealSemigroup n) = n ∧ rHeight (biIdealWitness n) = 3 * n - 2 := by
  have hS : rHeight (BiIdealSemigroup n) = n := rHeight_biIdealSemigroup hn
  have hcast : ((3 * n - 2 : ℕ) : ℕ∞) = 3 * (n : ℕ∞) - 2 := by
    rw [ENat.natCast_sub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  refine ⟨hS, le_antisymm ?_ ?_⟩
  · have hfin : rHeight (BiIdealSemigroup n) ≠ ⊤ := hS ▸ ENat.natCast_ne_top n
    have hupper := (biIdeal_rHeight_le_three_mul_rHeight_sub_two_of_isCompletelySimple
      hfin (isCompletelySimple_zeroIdeal n) (biIdealWitness n)).1
    rwa [hS] at hupper
  · rw [← hcast]
    refine le_rHeight_iff.mpr ⟨biIdealChainElem hn, fun i j hij ↦ ⟨?_, ?_⟩⟩
    · by_cases hi : i.1 = 0
      · refine greenRLE_iff.mpr ⟨(⟨0, zero_mem_biIdealWitness n⟩ : biIdealWitness n), ?_⟩
        rw [← WithOne.coe_mul, WithOne.coe_inj]
        exact Subtype.ext (by
          change (biIdealChainElem hn j).1 * 0 = (biIdealChainElem hn i).1
          simp [biIdealChainElem, hi])
      · have hj : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
        simp only [biIdealChainElem, hi, hj, ↓reduceDIte]
        have hij' : i.1 < j.1 := hij; have hj_lt := j.isLt
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (3 * n - 3) - j.1 ≤ (3 * n - 3) - i.1 by
          omega)
        have hreach := biIdealChainElem_idx_le hn d ((3 * n - 3) - j.1) (by omega)
        simpa only [← hd] using hreach
    · intro hback; have hbackS := biIdeal_greenRLE_val hback
      by_cases hi : i.1 = 0
      · have hj : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
        simp only [biIdealChainElem, hi, hj, ↓reduceDIte] at hbackS
        exact ((fig_biIdeal_poset_order hn).1 0 _ _).2 hbackS
      · have hj : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
        simp only [biIdealChainElem, hi, hj, ↓reduceDIte] at hbackS
        have hij' : i.1 < j.1 := hij; have hj_lt := j.isLt
        let idx_i := (3 * n - 3) - i.1; let idx_j := (3 * n - 3) - j.1
        have hk_le := ((greenRLE_ofElem_iff hn).mp hbackS).2; dsimp [idx_i, idx_j] at hk_le
        have hdiv_eq : idx_j / 3 = idx_i / 3 := by omega
        have hrem_lt : idx_j % 3 < idx_i % 3 := by omega
        obtain ⟨u, hu⟩ := greenRLE_iff.mp hback
        cases u with
        | one =>
          rw [mul_one, WithOne.coe_inj] at hu
          have hEq := congrArg Subtype.val hu
          simp only [biIdealChainElem, hi, hj, ↓reduceDIte] at hEq
          have hc := congrArg Fin.val ((ofElem_inj hn).mp hEq).2.2; dsimp at hc; omega
        | coe b =>
          rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
          have hEq := congrArg Subtype.val hu
          simp only [biIdealChainElem, hi, hj, ↓reduceDIte] at hEq
          have hk_fin : (⟨idx_j / 3, by omega⟩ : Fin (n - 1)) = ⟨idx_i / 3, by omega⟩ :=
            Fin.ext hdiv_eq
          rw [hk_fin] at hEq; exact ofElem_act_elem0_col12 hn b.2 hrem_lt hEq

/-- **Question (2) (`main.tex:415, 429`)**: For every $n \ge 1$, there exists a semigroup $S$
with a completely simple kernel $K$ and a bi-ideal $B$ such that $\HR(S) = n$ and
$\HR(B) = 3n - 2$. -/
theorem exists_biIdeal_rHeight_eq_three_mul_sub_two :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (S : Type) (_ : Semigroup S) (K : TwoSidedIdeal S) (B : BiIdeal S),
        IsKernel S K ∧ IsCompletelySimple K ∧ rHeight S = n ∧ rHeight B = 3 * (n : ℕ∞) - 2 := by
  intro n hn; rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa only [Nat.cast_one] using question2_case_one
  · obtain ⟨hS, hB⟩ := thm_biIdeal hn2
    exact ⟨BiIdealSemigroup n, inferInstance, zeroIdeal n, biIdealWitness n,
      isKernel_zeroIdeal n, isCompletelySimple_zeroIdeal n, hS, hB⟩

end TheoremBiIdeal

/-! ### 3. Figure `\label{fig:bi-ideal,n=2}` (`main.tex:509–534`) -/

section FigureN2

private def biIdealTwoCoord : Fin 8 → Option (Fin 4 × Fin 3)
  | 0 => none | 1 => some (0, 0) | 2 => some (0, 1) | 3 => some (0, 2)
  | 4 => some (1, 0) | 5 => some (1, 1) | 6 => some (2, 0) | 7 => some (2, 2)

private lemma biIdealTwoCoord_inj : Function.Injective biIdealTwoCoord := fun i j h ↦
  (by decide : ∀ i j : Fin 8, biIdealTwoCoord i = biIdealTwoCoord j → i = j) i j h

private lemma biIdealTwoCoord_none {i : Fin 8} (h : biIdealTwoCoord i = none) : i = 0 :=
  (by decide : ∀ i : Fin 8, biIdealTwoCoord i = none → i = 0) i h

private lemma biIdealTwoCoord_same_row {i j : Fin 8}
    (hsome : (biIdealTwoCoord i).isSome = true)
    (hrow : (biIdealTwoCoord i).map Prod.fst = (biIdealTwoCoord j).map Prod.fst) :
    i = j ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
      (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) :=
  (by decide : ∀ i j : Fin 8, (biIdealTwoCoord i).isSome = true →
    (biIdealTwoCoord i).map Prod.fst = (biIdealTwoCoord j).map Prod.fst →
    i = j ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
      (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6)) i j hsome hrow

private lemma biIdealTwo_mem_iff (s : BiIdealSemigroup 2) :
    let x := biIdealOf 2 .x; let y := biIdealOf 2 .y
    let z := biIdealOf 2 .z; let t := biIdealOf 2 .t
    s ∈ biIdealWitness 2 ↔
      s = 0 ∨ s = x ∨ s = x * y ∨ s = x * y * z ∨ s = y ∨ s = y * z ∨ s = z ∨ s = z * t * y := by
  have h01 : 0 < 2 - 1 := by decide
  have hk0 := ofElem_k0_eq (n := 2) h01; simp only [Fin.mk_zero] at hk0
  obtain ⟨hx, hxy, hxyz, hy, hyz, _, hz, _, hzty, _, _, _⟩ := hk0
  constructor
  · intro hs
    rcases exists_ofElem_or_zero (by decide : 2 ≤ 2) s with rfl | ⟨r, k, c, rfl⟩
    · exact Or.inl rfl
    · have hk : k = 0 := Fin.ext (by have := k.isLt; omega); subst hk
      have hok := (ofElem_mem_biIdealWitness_iff (by decide : 2 ≤ 2) r 0 c).mp hs
      rcases fin4_cases r with rfl | rfl | rfl | rfl <;> rcases fin3_cases c with rfl | rfl | rfl
      all_goals first
        | exact False.elim (hok (by decide))
        | exact Or.inr (Or.inl hx)
        | exact Or.inr (Or.inr (Or.inl hxy))
        | exact Or.inr (Or.inr (Or.inr (Or.inl hxyz)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyz)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hzty))))))
  · intro hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zero_mem_biIdealWitness 2
    · exact x_mem_B 2
    · exact (biIdealWitness 2).mul_mem (x_mem_B 2) (y_mem_B 2)
    · exact (biIdealWitness 2).mul_mem
        ((biIdealWitness 2).mul_mem (x_mem_B 2) (y_mem_B 2)) (z_mem_B 2)
    · exact y_mem_B 2
    · exact (biIdealWitness 2).mul_mem (y_mem_B 2) (z_mem_B 2)
    · exact z_mem_B 2
    · exact (biIdealWitness 2).mul_mul_mem (biIdealOf 2 .t) (z_mem_B 2) (y_mem_B 2)

private lemma biIdealTwo_greenRClass_gen (r : Fin 4) :
    let k0 : Fin (2 - 1) := ⟨0, by decide⟩
    greenRClass (ofElem 2 r k0 0) = {ofElem 2 r k0 0, ofElem 2 r k0 1, ofElem 2 r k0 2} := by
  intro k0; ext s; rw [mem_greenRClass_iff]; constructor
  · intro hs
    rcases exists_ofElem_or_zero (by decide : 2 ≤ 2) s with rfl | ⟨r', k', c', rfl⟩
    · exact False.elim (ofElem_ne_zero (by decide) r k0 0 (greenRLE_zero_iff_biIdeal.mp hs.2))
    · have hk' : k' = k0 := Fin.ext (by have := k'.isLt; omega); subst hk'
      obtain rfl : r' = r := ((greenRLE_ofElem_iff (by decide : 2 ≤ 2)).mp hs.1).1
      rcases fin3_cases c' with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact GreenR.refl _
    · exact ⟨(greenRLE_ofElem_iff (by decide)).mpr ⟨rfl, le_rfl⟩,
        (greenRLE_ofElem_iff (by decide)).mpr ⟨rfl, le_rfl⟩⟩
    · exact ⟨(greenRLE_ofElem_iff (by decide)).mpr ⟨rfl, le_rfl⟩,
        (greenRLE_ofElem_iff (by decide)).mpr ⟨rfl, le_rfl⟩⟩

private lemma biIdealTwo_mul_right_zero_of_z {b : BiIdealSemigroup 2} (hb : b ∈ biIdealWitness 2) :
    biIdealOf 2 .z * b = 0 := by
  rcases (biIdealTwo_mem_iff b).mp hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mul_zero _
  · exact rel_zx 2
  · rw [← mul_assoc, rel_zx 2, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, rel_zx 2, zero_mul, zero_mul]
  · exact rel_zy 2
  · rw [← mul_assoc, rel_zy 2, zero_mul]
  · exact rel_zz 2
  · rw [← mul_assoc, ← mul_assoc, rel_zz 2, zero_mul, zero_mul]

private lemma biIdealTwo_not_greenRLE_of_mul_zero {a b : biIdealWitness 2}
    (hne : a.1 ≠ b.1) (hmul : ∀ c : biIdealWitness 2, a.1 * c.1 = 0) (hb0 : b.1 ≠ 0) :
    ¬ GreenRLE b a := by
  rintro ⟨u, hu⟩; cases u with
  | one => rw [mul_one, WithOne.coe_inj] at hu; exact hne (congrArg Subtype.val hu)
  | coe c =>
    rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
    have hEq := congrArg Subtype.val hu
    change a.1 * c.1 = b.1 at hEq; rw [hmul c] at hEq; exact hb0 hEq.symm

private lemma biIdealTwo_incomp {a b : biIdealWitness 2} {r₁ r₂ : Fin 4} {c₁ c₂ : Fin 3}
    (h01 : 0 < 2 - 1) (ha : a.1 = ofElem 2 r₁ ⟨0, h01⟩ c₁)
    (hb : b.1 = ofElem 2 r₂ ⟨0, h01⟩ c₂) (hne : r₁ ≠ r₂) :
    ¬ GreenRLE a b ∧ ¬ GreenRLE b a :=
  ⟨fun h ↦ (fig_biIdeal_poset_order (by decide : 2 ≤ 2)).2.2 ⟨0, h01⟩ ⟨0, h01⟩ c₁ c₂ hne
      (by simpa only [ha, hb] using biIdeal_greenRLE_val h),
   fun h ↦ (fig_biIdeal_poset_order (by decide : 2 ≤ 2)).2.2 ⟨0, h01⟩ ⟨0, h01⟩ c₂ c₁ hne.symm
      (by simpa only [ha, hb] using biIdeal_greenRLE_val h)⟩

/-- **Figure (`main.tex:509–534`)**: For $n = 2$,
$S = \mathrm{BiIdealSemigroup}\ 2$ has $\HR(S) = 2$ with five $\mathcal{R}_S$-classes
$\{0\}, \{x, xy, xyz\}, \{y, yz, yzt\}, \{z, zt, zty\}, \{t, ty, tyz\}$, while
$B = \mathrm{biIdealWitness}\ 2$ has exact $8$-element carrier $\{0, x, xy, xyz, y, yz, z, zty\}$,
singleton $\mathcal{R}_B$-classes, three incomparable branches above $\{0\}$
($\{x\} >_B \{xy\} >_B \{xyz\} >_B \{0\}$, $\{y\} >_B \{yz\} >_B \{0\}$,
$\{zty\} >_B \{z\} >_B \{0\}$), and $\HR(B) = 4$. -/
theorem fig_biIdeal_n2 :
    let S := BiIdealSemigroup 2; let B := biIdealWitness 2
    let x := biIdealOf 2 .x; let y := biIdealOf 2 .y
    let z := biIdealOf 2 .z; let t := biIdealOf 2 .t
    (Nat.card B = 8 ∧
      (∀ s : S, s ∈ B ↔
        s = 0 ∨ s = x ∨ s = x * y ∨ s = x * y * z ∨ s = y ∨ s = y * z ∨ s = z ∨ s = z * t * y) ∧
      ([0, x, x * y, x * y * z, y, y * z, z, z * t * y] : List S).Nodup) ∧
    (rHeight S = 2 ∧ greenRClass (0 : S) = {0} ∧
      greenRClass x = {x, x * y, x * y * z} ∧ greenRClass y = {y, y * z, y * z * t} ∧
      greenRClass z = {z, z * t, z * t * y} ∧ greenRClass t = {t, t * y, t * y * z} ∧
      (∀ a ∈ ({x, y, z, t} : Set S), GreenRLE 0 a ∧ ¬ GreenRLE a 0) ∧
      ([x, y, z, t] : List S).Pairwise (fun a b ↦ ¬ GreenRLE a b ∧ ¬ GreenRLE b a)) ∧
    (rHeight B = 4 ∧ (∀ b : B, greenRClass b = {b}) ∧
      ∃ b0 bxyz bxy bx byz by_ bz bzty : B,
        b0.1 = 0 ∧ bxyz.1 = x * y * z ∧ bxy.1 = x * y ∧ bx.1 = x ∧
        byz.1 = y * z ∧ by_.1 = y ∧ bz.1 = z ∧ bzty.1 = z * t * y ∧
        (GreenRLE b0 bxyz ∧ ¬ GreenRLE bxyz b0) ∧
        (GreenRLE bxyz bxy ∧ ¬ GreenRLE bxy bxyz) ∧
        (GreenRLE bxy bx ∧ ¬ GreenRLE bx bxy) ∧
        (GreenRLE b0 byz ∧ ¬ GreenRLE byz b0) ∧
        (GreenRLE byz by_ ∧ ¬ GreenRLE by_ byz) ∧
        (GreenRLE b0 bz ∧ ¬ GreenRLE bz b0) ∧
        (GreenRLE bz bzty ∧ ¬ GreenRLE bzty bz) ∧
        (∀ a ∈ ([bx, bxy, bxyz] : List B), ∀ b ∈ ([by_, byz, bz, bzty] : List B),
          ¬ GreenRLE a b ∧ ¬ GreenRLE b a) ∧
        (∀ a ∈ ([by_, byz] : List B), ∀ b ∈ ([bz, bzty] : List B),
          ¬ GreenRLE a b ∧ ¬ GreenRLE b a)) := by
  intro S B x y z t
  have h01 : 0 < 2 - 1 := by decide
  obtain ⟨hx, hxy, hxyz, hy, hyz, hyzt, hz, hzt, hzty, ht, hty, htyz⟩ := ofElem_k0_eq (n := 2) h01
  let b0 : B := ⟨0, zero_mem_biIdealWitness 2⟩
  let bx : B := ⟨x, x_mem_B 2⟩
  let bxy : B := ⟨x * y, B.mul_mem (x_mem_B 2) (y_mem_B 2)⟩
  let bxyz : B := ⟨x * y * z, B.mul_mem bxy.2 (z_mem_B 2)⟩
  let by_ : B := ⟨y, y_mem_B 2⟩
  let byz : B := ⟨y * z, B.mul_mem (y_mem_B 2) (z_mem_B 2)⟩
  let bz : B := ⟨z, z_mem_B 2⟩
  let bzty : B := ⟨z * t * y, B.mul_mul_mem t (z_mem_B 2) (y_mem_B 2)⟩
  let enum : Fin 8 → B
    | 0 => b0 | 1 => bx | 2 => bxy | 3 => bxyz
    | 4 => by_ | 5 => byz | 6 => bz | 7 => bzty
  have hcoord : ∀ i : Fin 8, (enum i).1 = match biIdealTwoCoord i with
      | none => 0
      | some p => ofElem 2 p.1 ⟨0, h01⟩ p.2 := fun i ↦ by
    fin_cases i
    · rfl
    · exact hx.symm
    · exact hxy.symm
    · exact hxyz.symm
    · exact hy.symm
    · exact hyz.symm
    · exact hz.symm
    · exact hzty.symm
  have henum_inj : Function.Injective enum := fun i j hij ↦ by
    have hij' : (enum i).1 = (enum j).1 := congrArg Subtype.val hij
    rw [hcoord i, hcoord j] at hij'
    apply biIdealTwoCoord_inj
    rcases hci : biIdealTwoCoord i with _ | p <;> rcases hcj : biIdealTwoCoord j with _ | q
    · rfl
    · rw [hci, hcj] at hij'
      exact False.elim (ofElem_ne_zero (by decide) q.1 ⟨0, h01⟩ q.2 hij'.symm)
    · rw [hci, hcj] at hij'
      exact False.elim (ofElem_ne_zero (by decide) p.1 ⟨0, h01⟩ p.2 hij')
    · rw [hci, hcj, ofElem_inj (by decide)] at hij'
      exact congrArg some (Prod.ext hij'.1 hij'.2.2)
  have henum_surj : Function.Surjective enum := fun b ↦ by
    rcases (biIdealTwo_mem_iff b.1).mp b.2 with h | h | h | h | h | h | h | h <;> first
      | exact ⟨0, Subtype.ext h.symm⟩ | exact ⟨1, Subtype.ext h.symm⟩
      | exact ⟨2, Subtype.ext h.symm⟩ | exact ⟨3, Subtype.ext h.symm⟩
      | exact ⟨4, Subtype.ext h.symm⟩ | exact ⟨5, Subtype.ext h.symm⟩
      | exact ⟨6, Subtype.ext h.symm⟩ | exact ⟨7, Subtype.ext h.symm⟩
  have hcard : Nat.card B = 8 := by
    rw [Nat.card_congr (Equiv.ofBijective enum ⟨henum_inj, henum_surj⟩).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hnodup : ([0, x, x * y, x * y * z, y, y * z, z, z * t * y] : List S).Nodup := by
    have hlist : ([0, x, x * y, x * y * z, y, y * z, z, z * t * y] : List S) =
        (List.finRange 8).map (fun i : Fin 8 ↦ (enum i).1) := by
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]; rfl
    rw [hlist]; exact (List.nodup_finRange 8).map fun i j h ↦ henum_inj (Subtype.ext h)
  have hS_poset : rHeight S = 2 ∧ greenRClass (0 : S) = {0} ∧
      greenRClass x = {x, x * y, x * y * z} ∧ greenRClass y = {y, y * z, y * z * t} ∧
      greenRClass z = {z, z * t, z * t * y} ∧ greenRClass t = {t, t * y, t * y * z} ∧
      (∀ a ∈ ({x, y, z, t} : Set S), GreenRLE 0 a ∧ ¬ GreenRLE a 0) ∧
      ([x, y, z, t] : List S).Pairwise (fun a b ↦ ¬ GreenRLE a b ∧ ¬ GreenRLE b a) := by
    have hord := fig_biIdeal_poset_order (by decide : 2 ≤ 2)
    refine ⟨by simpa using (thm_biIdeal (by decide : 2 ≤ 2)).1,
      (fig_biIdeal_rClasses (by decide : 2 ≤ 2)).2.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hx, hxy, hxyz] using biIdealTwo_greenRClass_gen 0
    · simpa only [hy, hyz, hyzt] using biIdealTwo_greenRClass_gen 1
    · simpa only [hz, hzt, hzty] using biIdealTwo_greenRClass_gen 2
    · simpa only [ht, hty, htyz] using biIdealTwo_greenRClass_gen 3
    · rintro a (rfl | rfl | rfl | rfl)
      · simpa only [hx] using hord.1 0 ⟨0, h01⟩ 0
      · simpa only [hy] using hord.1 1 ⟨0, h01⟩ 0
      · simpa only [hz] using hord.1 2 ⟨0, h01⟩ 0
      · simpa only [ht] using hord.1 3 ⟨0, h01⟩ 0
    · have hp : ∀ {r₁ r₂ : Fin 4}, r₁ ≠ r₂ →
          ¬ GreenRLE (ofElem 2 r₁ ⟨0, h01⟩ 0) (ofElem 2 r₂ ⟨0, h01⟩ 0) ∧
          ¬ GreenRLE (ofElem 2 r₂ ⟨0, h01⟩ 0) (ofElem 2 r₁ ⟨0, h01⟩ 0) :=
        fun hne ↦ ⟨fun h ↦ hne ((greenRLE_ofElem_iff (by decide)).mp h).1,
          fun h ↦ hne.symm ((greenRLE_ofElem_iff (by decide)).mp h).1⟩
      dsimp only [x, y, z, t]
      rw [← hx, ← hy, ← hz, ← ht]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, false_implies, forall_const, and_true]
      exact ⟨⟨hp (by decide), hp (by decide), hp (by decide)⟩,
        ⟨hp (by decide), hp (by decide)⟩, hp (by decide)⟩
  have hne : ∀ {i j : Fin 8}, i ≠ j → (enum i).1 ≠ (enum j).1 :=
    fun hij h ↦ hij (henum_inj (Subtype.ext h))
  have h0_lt : ∀ {i : Fin 8}, i ≠ 0 → GreenRLE b0 (enum i) ∧ ¬ GreenRLE (enum i) b0 :=
    fun {i} hi ↦
      ⟨greenRLE_iff.mpr ⟨b0, by
          rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext (mul_zero _)⟩,
        fun h ↦ hne hi (greenRLE_zero_iff_biIdeal.mp (biIdeal_greenRLE_val h))⟩
  have hxyz_xy : GreenRLE bxyz bxy ∧ ¬ GreenRLE bxy bxyz :=
    ⟨greenRLE_iff.mpr ⟨bz, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩,
      biIdealTwo_not_greenRLE_of_mul_zero (hne (by decide : (3 : Fin 8) ≠ 2))
        (fun c ↦ by rw [show bxyz.1 * c.1 = (x * y) * (z * c.1) by simp [bxyz, mul_assoc],
          biIdealTwo_mul_right_zero_of_z c.2, mul_zero]) (hne (by decide : (2 : Fin 8) ≠ 0))⟩
  have hxy_x : GreenRLE bxy bx ∧ ¬ GreenRLE bx bxy :=
    ⟨greenRLE_iff.mpr ⟨by_, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩, by
      rintro ⟨u, hu⟩; cases u with
      | one =>
        rw [mul_one, WithOne.coe_inj] at hu
        exact hne (by decide : (2 : Fin 8) ≠ 1) (congrArg Subtype.val hu)
      | coe b =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; have hEq := congrArg Subtype.val hu
        change x * y * b.1 = x at hEq; dsimp only [x, y] at hEq; rw [← hxy, ← hx] at hEq
        exact ofElem_act_elem0_col12 (by decide) b.2 (by decide : (0 : Fin 3).1 < 1) hEq⟩
  have hyz_y : GreenRLE byz by_ ∧ ¬ GreenRLE by_ byz :=
    ⟨greenRLE_iff.mpr ⟨bz, by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩,
      biIdealTwo_not_greenRLE_of_mul_zero (hne (by decide : (5 : Fin 8) ≠ 4))
        (fun c ↦ by rw [show byz.1 * c.1 = y * (z * c.1) by simp [byz, mul_assoc],
          biIdealTwo_mul_right_zero_of_z c.2, mul_zero]) (hne (by decide : (4 : Fin 8) ≠ 0))⟩
  have hz_zty : GreenRLE bz bzty ∧ ¬ GreenRLE bzty bz :=
    ⟨greenRLE_iff.mpr ⟨bz, by
        rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext (rel_ztyz 2)⟩,
      biIdealTwo_not_greenRLE_of_mul_zero (hne (by decide : (6 : Fin 8) ≠ 7))
        (fun c ↦ biIdealTwo_mul_right_zero_of_z c.2) (hne (by decide : (7 : Fin 8) ≠ 0))⟩
  have hincomp0 : ∀ a ∈ ([bx, bxy, bxyz] : List B), ∀ b ∈ ([by_, byz, bz, bzty] : List B),
      ¬ GreenRLE a b ∧ ¬ GreenRLE b a := by
    intro a ha b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      exact biIdealTwo_incomp h01
        (by first | exact hx.symm | exact hxy.symm | exact hxyz.symm)
        (by first | exact hy.symm | exact hyz.symm | exact hz.symm | exact hzty.symm)
        (by decide)
  have hincomp1 : ∀ a ∈ ([by_, byz] : List B), ∀ b ∈ ([bz, bzty] : List B),
      ¬ GreenRLE a b ∧ ¬ GreenRLE b a := by
    intro a ha b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      exact biIdealTwo_incomp h01
        (by first | exact hy.symm | exact hyz.symm)
        (by first | exact hz.symm | exact hzty.symm)
        (by decide)
  have hsing : ∀ b : B, greenRClass b = {b} := fun b ↦ by
    ext a; rw [mem_greenRClass_iff, Set.mem_singleton_iff]
    refine ⟨fun hab ↦ ?_, by rintro rfl; exact GreenR.refl _⟩
    obtain ⟨ia, rfl⟩ := henum_surj a; obtain ⟨ib, rfl⟩ := henum_surj b
    have hbranch_of : ∀ {i j : Fin 8}, GreenR (enum i) (enum j) →
        (i = 0 ∧ j = 0) ∨
          ((biIdealTwoCoord i).isSome = true ∧
            (biIdealTwoCoord i).map Prod.fst = (biIdealTwoCoord j).map Prod.fst) := by
      intro i j hij
      rcases hci : biIdealTwoCoord i with _ | ⟨r₁, c₁⟩ <;>
        rcases hcj : biIdealTwoCoord j with _ | ⟨r₂, c₂⟩
      · exact Or.inl ⟨biIdealTwoCoord_none hci, biIdealTwoCoord_none hcj⟩
      · exfalso; have h0 : (enum i).1 = 0 := by rw [hcoord i, hci]
        have hj0 := greenRLE_zero_iff_biIdeal.mp (h0 ▸ biIdeal_greenRLE_val hij.2)
        rw [hcoord j, hcj] at hj0; exact ofElem_ne_zero (by decide) r₂ ⟨0, h01⟩ c₂ hj0
      · exfalso; have h0 : (enum j).1 = 0 := by rw [hcoord j, hcj]
        have hi0 := greenRLE_zero_iff_biIdeal.mp (h0 ▸ biIdeal_greenRLE_val hij.1)
        rw [hcoord i, hci] at hi0; exact ofElem_ne_zero (by decide) r₁ ⟨0, h01⟩ c₁ hi0
      · right; have hS := biIdeal_greenRLE_val hij.1; rw [hcoord i, hci, hcoord j, hcj] at hS
        exact ⟨rfl, congrArg some ((greenRLE_ofElem_iff (by decide)).mp hS).1⟩
    rcases hbranch_of hab with ⟨rfl, rfl⟩ | ⟨hsome, hrow⟩
    · rfl
    · rcases biIdealTwoCoord_same_row hsome hrow with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only [enum] at hab
      · rfl
      · exact False.elim (hxy_x.2 hab.1)
      · exact False.elim (hxy_x.2 hab.2)
      · exact False.elim ((greenRLT_trans hxyz_xy hxy_x).2 hab.1)
      · exact False.elim ((greenRLT_trans hxyz_xy hxy_x).2 hab.2)
      · exact False.elim (hxyz_xy.2 hab.1)
      · exact False.elim (hxyz_xy.2 hab.2)
      · exact False.elim (hyz_y.2 hab.1)
      · exact False.elim (hyz_y.2 hab.2)
      · exact False.elim (hz_zty.2 hab.2)
      · exact False.elim (hz_zty.2 hab.1)
  have hB4 : rHeight B = 4 := by
    have h := (thm_biIdeal (by decide : 2 ≤ 2)).2; norm_num at h; exact h
  refine ⟨⟨hcard, biIdealTwo_mem_iff, hnodup⟩, hS_poset, hB4, hsing,
    b0, bxyz, bxy, bx, byz, by_, bz, bzty,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    h0_lt (by decide : (3 : Fin 8) ≠ 0), hxyz_xy, hxy_x,
    h0_lt (by decide : (5 : Fin 8) ≠ 0), hyz_y,
    h0_lt (by decide : (6 : Fin 8) ≠ 0), hz_zty, hincomp0, hincomp1⟩

end FigureN2

/-! ### 4. Brandt Subsemigroup Remark (`main.tex:549`) -/

section BrandtSubsemigroupRemark

private def yztBrandtVal (n : ℕ) : BrandtSemigroup Unit (Fin 3) → BiIdealSemigroup n
  | .zero => 0
  | .mk i _ j =>
    let y := biIdealOf n .y; let z := biIdealOf n .z; let t := biIdealOf n .t
    if i = 0 then if j = 0 then y * z * t else if j = 1 then y else y * z
    else if i = 1 then if j = 0 then z * t else if j = 1 then z * t * y else z
    else if j = 0 then t else if j = 1 then t * y else t * y * z

private lemma yztBrandtVal_inj {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (yztBrandtVal n) := by
  have h0n : 0 < n - 1 := by omega
  obtain ⟨_, _, _, hy, hyz, hyzt, hz, hzt, hzty, ht, hty, htyz⟩ := ofElem_k0_eq (n := n) h0n
  let coord : BrandtSemigroup Unit (Fin 3) → Option (Fin 4 × Fin 3)
    | .zero => none
    | .mk i _ j =>
      if i = 0 then if j = 0 then some (1, 2) else if j = 1 then some (1, 0) else some (1, 1)
      else if i = 1 then if j = 0 then some (2, 1) else if j = 1 then some (2, 2) else some (2, 0)
      else if j = 0 then some (3, 0) else if j = 1 then some (3, 1) else some (3, 2)
  let uncoord : Option (Fin 4 × Fin 3) → BrandtSemigroup Unit (Fin 3)
    | none => .zero
    | some (1, 0) => .mk 0 () 1 | some (1, 1) => .mk 0 () 2 | some (1, 2) => .mk 0 () 0
    | some (2, 0) => .mk 1 () 2 | some (2, 1) => .mk 1 () 0 | some (2, 2) => .mk 1 () 1
    | some (3, 0) => .mk 2 () 0 | some (3, 1) => .mk 2 () 1 | some _ => .mk 2 () 2
  have huncoord : ∀ a, uncoord (coord a) = a := fun a ↦ by
    cases a with
    | zero => rfl
    | mk i u j =>
      cases u
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [coord, uncoord]
  have hval : ∀ a, yztBrandtVal n a = match coord a with
      | none => 0
      | some p => ofElem n p.1 ⟨0, h0n⟩ p.2 := fun a ↦ by
    cases a with
    | zero => rfl
    | mk i u j =>
      cases u
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [yztBrandtVal, coord, hy, hyz, hyzt, hz, hzt, hzty, ht, hty, htyz]
  intro a b hab; rw [← huncoord a, ← huncoord b]; congr 1
  rw [hval a, hval b] at hab
  rcases hca : coord a with _ | p <;> rcases hcb : coord b with _ | q
  · rfl
  · rw [hca, hcb] at hab; exact False.elim (ofElem_ne_zero hn q.1 ⟨0, h0n⟩ q.2 hab.symm)
  · rw [hca, hcb] at hab; exact False.elim (ofElem_ne_zero hn p.1 ⟨0, h0n⟩ p.2 hab)
  · rw [hca, hcb, ofElem_inj hn] at hab; exact congrArg some (Prod.ext hab.1 hab.2.2)

private lemma yztBrandtVal_mul_y (n : ℕ) (a : BrandtSemigroup Unit (Fin 3)) :
    yztBrandtVal n (a * BrandtSemigroup.mk 0 () 1) = yztBrandtVal n a * biIdealOf n .y := by
  have hyzty : biIdealOf n .y * (biIdealOf n .z * (biIdealOf n .t * biIdealOf n .y)) =
      biIdealOf n .y := by simpa only [mul_assoc] using rel_yzty n
  cases a with
  | zero => rw [← BrandtSemigroup.zero_def, BrandtSemigroup.zero_mul]; simp [yztBrandtVal]
  | mk i u j =>
    cases u
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [yztBrandtVal, mul_assoc, hyzty, rel_yy, rel_zy]

private lemma yztBrandtVal_mul_z (n : ℕ) (a : BrandtSemigroup Unit (Fin 3)) :
    yztBrandtVal n (a * BrandtSemigroup.mk 1 () 2) = yztBrandtVal n a * biIdealOf n .z := by
  have hztyz : biIdealOf n .z * (biIdealOf n .t * (biIdealOf n .y * biIdealOf n .z)) =
      biIdealOf n .z := by simpa only [mul_assoc] using rel_ztyz n
  have htz : biIdealOf n .t * biIdealOf n .z = 0 :=
    rel_pair_zero .t .z (by rw [biIdealRels_def]; simp)
  cases a with
  | zero => rw [← BrandtSemigroup.zero_def, BrandtSemigroup.zero_mul]; simp [yztBrandtVal]
  | mk i u j =>
    cases u
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [yztBrandtVal, mul_assoc, hztyz, rel_zz, htz]

private lemma yztBrandtVal_mul_t (n : ℕ) (a : BrandtSemigroup Unit (Fin 3)) :
    yztBrandtVal n (a * BrandtSemigroup.mk 2 () 0) = yztBrandtVal n a * biIdealOf n .t := by
  have htyzt : biIdealOf n .t * (biIdealOf n .y * (biIdealOf n .z * biIdealOf n .t)) =
      biIdealOf n .t := by
    simpa only [mul_assoc] using rel_quad .t .y .z .t (by rw [biIdealRels_def]; simp)
  have hyt : biIdealOf n .y * biIdealOf n .t = 0 :=
    rel_pair_zero .y .t (by rw [biIdealRels_def]; simp)
  have htt : biIdealOf n .t * biIdealOf n .t = 0 :=
    rel_pair_zero .t .t (by rw [biIdealRels_def]; simp)
  cases a with
  | zero => rw [← BrandtSemigroup.zero_def, BrandtSemigroup.zero_mul]; simp [yztBrandtVal]
  | mk i u j =>
    cases u
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [yztBrandtVal, mul_assoc, htyzt, hyt, htt]

private lemma yztBrandtVal_map_mul (n : ℕ) (a b : BrandtSemigroup Unit (Fin 3)) :
    yztBrandtVal n (a * b) = yztBrandtVal n a * yztBrandtVal n b := by
  cases b with
  | zero => rw [← BrandtSemigroup.zero_def, BrandtSemigroup.mul_zero]; simp [yztBrandtVal]
  | mk i u j =>
    cases u; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · rw [show (BrandtSemigroup.mk (0 : Fin 3) () 0) =
          (BrandtSemigroup.mk 0 () 1 * BrandtSemigroup.mk 1 () 2) * BrandtSemigroup.mk 2 () 0 by
        simp, ← mul_assoc, ← mul_assoc, yztBrandtVal_mul_t, yztBrandtVal_mul_z,
        yztBrandtVal_mul_y, mul_assoc, mul_assoc]; simp [yztBrandtVal, mul_assoc]
    · exact yztBrandtVal_mul_y n a
    · rw [show (BrandtSemigroup.mk (0 : Fin 3) () 2) =
          BrandtSemigroup.mk 0 () 1 * BrandtSemigroup.mk 1 () 2 by simp,
        ← mul_assoc, yztBrandtVal_mul_z, yztBrandtVal_mul_y, mul_assoc]; simp [yztBrandtVal]
    · rw [show (BrandtSemigroup.mk (1 : Fin 3) () 0) =
          BrandtSemigroup.mk 1 () 2 * BrandtSemigroup.mk 2 () 0 by simp,
        ← mul_assoc, yztBrandtVal_mul_t, yztBrandtVal_mul_z, mul_assoc]; simp [yztBrandtVal]
    · rw [show (BrandtSemigroup.mk (1 : Fin 3) () 1) =
          (BrandtSemigroup.mk 1 () 2 * BrandtSemigroup.mk 2 () 0) * BrandtSemigroup.mk 0 () 1 by
        simp, ← mul_assoc, ← mul_assoc, yztBrandtVal_mul_y, yztBrandtVal_mul_t,
        yztBrandtVal_mul_z, mul_assoc, mul_assoc]; simp [yztBrandtVal, mul_assoc]
    · exact yztBrandtVal_mul_z n a
    · exact yztBrandtVal_mul_t n a
    · rw [show (BrandtSemigroup.mk (2 : Fin 3) () 1) =
          BrandtSemigroup.mk 2 () 0 * BrandtSemigroup.mk 0 () 1 by simp,
        ← mul_assoc, yztBrandtVal_mul_y, yztBrandtVal_mul_t, mul_assoc]; simp [yztBrandtVal]
    · rw [show (BrandtSemigroup.mk (2 : Fin 3) () 2) =
          (BrandtSemigroup.mk 2 () 0 * BrandtSemigroup.mk 0 () 1) * BrandtSemigroup.mk 1 () 2 by
        simp, ← mul_assoc, ← mul_assoc, yztBrandtVal_mul_z, yztBrandtVal_mul_y,
        yztBrandtVal_mul_t, mul_assoc, mul_assoc]; simp [yztBrandtVal, mul_assoc]

private lemma yztBrandtVal_mem (n : ℕ) (a : BrandtSemigroup Unit (Fin 3)) :
    yztBrandtVal n a ∈
      Subsemigroup.closure ({biIdealOf n .y, biIdealOf n .z, biIdealOf n .t} :
        Set (BiIdealSemigroup n)) := by
  let C := Subsemigroup.closure ({biIdealOf n .y, biIdealOf n .z, biIdealOf n .t} :
    Set (BiIdealSemigroup n))
  have hy : biIdealOf n .y ∈ C := Subsemigroup.subset_closure (by simp)
  have hz : biIdealOf n .z ∈ C := Subsemigroup.subset_closure (by simp)
  have ht : biIdealOf n .t ∈ C := Subsemigroup.subset_closure (by simp)
  cases a with
  | zero => change (0 : BiIdealSemigroup n) ∈ C; simpa only [rel_yy] using C.mul_mem hy hy
  | mk i u j =>
    cases u
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [yztBrandtVal, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    · exact C.mul_mem (C.mul_mem hy hz) ht
    · exact hy
    · exact C.mul_mem hy hz
    · exact C.mul_mem hz ht
    · exact C.mul_mem (C.mul_mem hz ht) hy
    · exact hz
    · exact ht
    · exact C.mul_mem ht hy
    · exact C.mul_mem (C.mul_mem ht hy) hz

private def yztBrandtToSub (n : ℕ) :
    BrandtSemigroup Unit (Fin 3) →ₙ*
      Subsemigroup.closure ({biIdealOf n .y, biIdealOf n .z, biIdealOf n .t} :
        Set (BiIdealSemigroup n)) where
  toFun a := ⟨yztBrandtVal n a, yztBrandtVal_mem n a⟩
  map_mul' a b := Subtype.ext (yztBrandtVal_map_mul n a b)

private lemma yztBrandtToSub_bijective {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (yztBrandtToSub n) := by
  refine ⟨fun a b h ↦ yztBrandtVal_inj hn (congrArg Subtype.val h), fun ⟨s, hs⟩ ↦ ?_⟩
  refine Subsemigroup.closure_induction
    (s := {biIdealOf n .y, biIdealOf n .z, biIdealOf n .t})
    (p := fun x hx ↦ ∃ a, yztBrandtToSub n a = ⟨x, hx⟩) ?_ ?_ hs
  · rintro x (rfl | rfl | rfl)
    · exact ⟨BrandtSemigroup.mk 0 () 1, Subtype.ext rfl⟩
    · exact ⟨BrandtSemigroup.mk 1 () 2, Subtype.ext rfl⟩
    · exact ⟨BrandtSemigroup.mk 2 () 0, Subtype.ext rfl⟩
  · rintro x y hx hy ⟨a, ha⟩ ⟨b, hb⟩
    have hax : yztBrandtVal n a = x := congrArg Subtype.val ha
    have hby : yztBrandtVal n b = y := congrArg Subtype.val hb
    exact ⟨a * b, Subtype.ext (by
      change yztBrandtVal n (a * b) = x * y; rw [yztBrandtVal_map_mul, hax, hby])⟩

/-- **Brandt Subsemigroup Remark (`main.tex:549`)**: For every $n \ge 2$, the subsemigroup
$\langle y, z, t \rangle \le \mathrm{BiIdealSemigroup}\ n$ is multiplicatively isomorphic to the
$10$-element Brandt semigroup $\mathcal{B}^0(1, 3)$. -/
noncomputable def subsemigroupYztEquivBrandt {n : ℕ} (hn : 2 ≤ n) :
    Subsemigroup.closure ({biIdealOf n .y, biIdealOf n .z, biIdealOf n .t} :
      Set (BiIdealSemigroup n)) ≃* BrandtSemigroup Unit (Fin 3) :=
  (MulEquiv.ofBijective (yztBrandtToSub n) (yztBrandtToSub_bijective hn)).symm

private lemma subsemigroupYztEquivBrandt_symm_val {n : ℕ} (hn : 2 ≤ n)
    (a : BrandtSemigroup Unit (Fin 3)) :
    ((subsemigroupYztEquivBrandt hn).symm a : BiIdealSemigroup n) = yztBrandtVal n a :=
  congrArg Subtype.val
    (MulEquiv.ofBijective_apply (yztBrandtToSub n) (yztBrandtToSub_bijective hn) a)

/-- Inverse image of `0` under `subsemigroupYztEquivBrandt`. -/
@[simp]
theorem subsemigroupYztEquivBrandt_symm_zero {n : ℕ} (hn : 2 ≤ n) :
    ((subsemigroupYztEquivBrandt hn).symm 0 : BiIdealSemigroup n) = 0 :=
  subsemigroupYztEquivBrandt_symm_val hn 0

/-- Inverse image of `(0, (), 1)` under `subsemigroupYztEquivBrandt` is `y`. -/
@[simp]
theorem subsemigroupYztEquivBrandt_symm_y {n : ℕ} (hn : 2 ≤ n) :
    ((subsemigroupYztEquivBrandt hn).symm (BrandtSemigroup.mk 0 () 1) : BiIdealSemigroup n) =
      biIdealOf n .y :=
  subsemigroupYztEquivBrandt_symm_val hn (BrandtSemigroup.mk 0 () 1)

/-- Inverse image of `(1, (), 2)` under `subsemigroupYztEquivBrandt` is `z`. -/
@[simp]
theorem subsemigroupYztEquivBrandt_symm_z {n : ℕ} (hn : 2 ≤ n) :
    ((subsemigroupYztEquivBrandt hn).symm (BrandtSemigroup.mk 1 () 2) : BiIdealSemigroup n) =
      biIdealOf n .z :=
  subsemigroupYztEquivBrandt_symm_val hn (BrandtSemigroup.mk 1 () 2)

/-- Inverse image of `(2, (), 0)` under `subsemigroupYztEquivBrandt` is `t`. -/
@[simp]
theorem subsemigroupYztEquivBrandt_symm_t {n : ℕ} (hn : 2 ≤ n) :
    ((subsemigroupYztEquivBrandt hn).symm (BrandtSemigroup.mk 2 () 0) : BiIdealSemigroup n) =
      biIdealOf n .t :=
  subsemigroupYztEquivBrandt_symm_val hn (BrandtSemigroup.mk 2 () 0)

/-- The Brandt subsemigroup $\langle y, z, t \rangle \le \mathrm{BiIdealSemigroup}\ n$ ($n \ge 2$)
has cardinality $10$. -/
theorem subsemigroupYzt_card {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Subsemigroup.closure ({biIdealOf n .y, biIdealOf n .z, biIdealOf n .t} :
      Set (BiIdealSemigroup n))) = 10 := by
  let e : BrandtSemigroup Unit (Fin 3) ≃ Unit ⊕ (Fin 3 × Fin 3) :=
    { toFun | .zero => Sum.inl () | .mk i _ j => Sum.inr (i, j)
      invFun | Sum.inl () => .zero | Sum.inr (i, j) => .mk i () j
      left_inv a := by cases a with | zero => rfl | mk i u j => cases u; rfl
      right_inv a := by rcases a with ⟨⟩ | ⟨i, j⟩ <;> rfl }
  rw [Nat.card_congr (subsemigroupYztEquivBrandt hn).toEquiv, Nat.card_congr e, Nat.card_sum,
    Nat.card_eq_fintype_card, Fintype.card_unit, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin]

end BrandtSubsemigroupRemark

/-! ### 5. Theorem `\label{thm:Brandt}`, Eq. `\label{eqtn:Brandt}`, and Question (3) -/

section TheoremBrandtAndQuestion3

/-- **Equation (`main.tex:560`)**: For any semigroup $S$ and index set
$I$, $(i, s, j) <_{\mathcal{R}} (k, t, \ell)$ in $\mathcal{B}^0(S, I)$ holds if and only if
$i = k$ and $s <_{\mathcal{R}} t$ in $S$. -/
theorem eqtn_brandt {S I : Type*} [Semigroup S] (i j k l : I) (s t : S) :
    (GreenRLE (BrandtSemigroup.mk i s j : BrandtSemigroup S I) (BrandtSemigroup.mk k t l) ∧
      ¬ GreenRLE (BrandtSemigroup.mk k t l : BrandtSemigroup S I) (BrandtSemigroup.mk i s j)) ↔
      i = k ∧ (GreenRLE s t ∧ ¬ GreenRLE t s) :=
  BrandtSemigroup.greenRLT_mk_iff

/-- **Theorem (`main.tex:552–584`)**: If $S$ is a semigroup, $I$ has
$|I| \ge 2$, $i_0 \in I$, and $a \in S$, then $\HR(\mathcal{B}^0(S, I)) = \HR(S) + 1$ and
$\HR((i_0, a, i_0) \mathcal{B}^0(S, I)^1) = \HR(a S^1) + 2$ (generalizing the paper's
finite-$\mathcal{R}$-height assumption on $S$). -/
theorem thm_brandt {S I : Type*} [Semigroup S] [Nontrivial I] (i₀ : I) (a : S) :
    rHeight (BrandtSemigroup S I) = rHeight S + 1 ∧
      rHeight (RightIdeal.principal (BrandtSemigroup.mk i₀ a i₀ : BrandtSemigroup S I)) =
        rHeight (RightIdeal.principal a) + 2 :=
  ⟨BrandtSemigroup.rHeight_eq S I, BrandtSemigroup.rHeight_principal_mk i₀ a⟩

private lemma finite_brandtSemigroup {S I : Type*} [Finite S] [Finite I] :
    Finite (BrandtSemigroup S I) := by
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite I
  let e : BrandtSemigroup S I ≃ Unit ⊕ (I × S × I) :=
    { toFun | .zero => Sum.inl () | .mk i s j => Sum.inr (i, s, j)
      invFun | Sum.inl () => .zero | Sum.inr (i, s, j) => .mk i s j
      left_inv a := by cases a <;> rfl
      right_inv a := by rcases a with ⟨⟩ | ⟨i, s, j⟩ <;> rfl }
  exact Finite.of_equiv (Unit ⊕ (I × S × I)) e.symm

/-- **Question (3) Corollary (`main.tex:586–593`)**: For every $n \ge 1$, there exists a finite
semigroup $S$ with a principal right ideal $A$ such that $\HR(S) = n$ and $\HR(A) = 2n - 1$. -/
theorem exists_finite_rightIdeal_rHeight_eq_two_mul_sub_one :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (S : Type) (_ : Semigroup S) (_ : Finite S) (a : S),
        rHeight S = n ∧ rHeight (RightIdeal.principal a) = 2 * (n : ℕ∞) - 1 := by
  intro n hn; induction n with
  | zero => exact absurd hn (by decide)
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with hm0 | hm1
    · obtain rfl : m = 0 := hm0.symm
      have hS1 : rHeight Unit = 1 :=
        (isRightSimple_iff_forall_exists_mul.mpr fun _ _ ↦ ⟨(), rfl⟩).rHeight_eq_one
      have hA1 : rHeight (RightIdeal.principal (() : Unit)) = 1 := by
        have : Nonempty (RightIdeal.principal (() : Unit)) :=
          ⟨⟨(), RightIdeal.mem_principal_iff.mpr (GreenRLE.refl _)⟩⟩
        exact (isRightSimple_iff_forall_exists_mul.mpr fun _ b ↦
          ⟨b, Subtype.ext rfl⟩).rHeight_eq_one
      refine ⟨Unit, inferInstance, inferInstance, (), by simpa using hS1, ?_⟩
      rw [hA1]; decide
    · obtain ⟨S, _, _, a, hS, hA⟩ := ih hm1
      have hB := thm_brandt (S := S) (I := Fin 2) (0 : Fin 2) a
      refine ⟨BrandtSemigroup S (Fin 2), inferInstance, finite_brandtSemigroup,
        BrandtSemigroup.mk (0 : Fin 2) a 0, ?_, ?_⟩
      · rw [hB.1, hS]; norm_cast
      · rw [hB.2, hA]
        have hcast : ((2 * m - 1 : ℕ) : ℕ∞) + 2 = ((2 * (m + 1) - 1 : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : (2 * m - 1) + 2 = 2 * (m + 1) - 1)
        simpa only [ENat.natCast_sub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast

end TheoremBrandtAndQuestion3

end Papers.arxiv_2204_03377
