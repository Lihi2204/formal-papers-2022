module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yee Ern Tan, "Counting rotational subsets
   of the circle $\mathbb{R}/\mathbb{Z}$ under the angle multiplying map $t\mapsto dt$",
   arXiv:2207.03594, https://arxiv.org/abs/2207.03594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03594.Interlacing
public import PaperLib.Combinatorics.Enumerative.BinomialInversion

import Mathlib.Data.Fintype.BigOperators

/-!
# Enumeration of Rotational Subsets and Binomial Inversion

Formalizes the enumeration results and binomial inversion appendix from Section 3 of
Yee Ern Tan, *Counting rotational subsets of the circle $\mathbb{R}/\mathbb{Z}$ under the
angle-multiplying map $t \mapsto dt$*, arXiv:2207.03594
(`main.tex`, `\date{June 24, 2023}`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2207_03594.isRotationalWith_iff_mul_gcd`,
  `Papers.arxiv_2207_03594.rotationalSetCount`,
  `Papers.arxiv_2207_03594.rotationalSetCount_def`,
  `Papers.arxiv_2207_03594.rotationalSetCount_eq_card_interlacedStrictChain`,
  `Papers.arxiv_2207_03594.rotationalSetCount_eq_natCard_rotationNumber`: lowest-terms
  characterization and counting function $N_k$ for $k$-orbit $\sigma_d$-rotational sets of
  rotation number $p / q$.
- `Papers.arxiv_2207_03594.corollary_3_3_card_rotationalOrbits`,
  `Papers.arxiv_2207_03594.rotationalSetCount_one`: exact count
  $N_1 = \binom{d - 2 + q}{d - 2}$ of single $\sigma_d$-rotational orbits with lowest-terms
  rotation number $p / q$.
- `Papers.arxiv_2207_03594.corollary_3_4_gcd_le`,
  `Papers.arxiv_2207_03594.corollary_3_4_rotationalSetCount_eq_zero`: every
  $\sigma_d$-rotational set contains at most $d - 1$ orbits, so $N_k = 0$ for $k \ge d$.
- `Papers.arxiv_2207_03594.rSequenceMulEquivSigmaInterlacedStrictChain`,
  `Papers.arxiv_2207_03594.sum_choose_mul_rotationalSetCount`,
  `Papers.arxiv_2207_03594.theorem_3_5_recursive_all`,
  `Papers.arxiv_2207_03594.theorem_3_5_recursive`,
  `Papers.arxiv_2207_03594.theorem_3_5_nonrecursive`: unlacing decomposition of length-$kq$
  $(d - 1)$-sequences, recursive formula, and closed alternating binomial sum for $N_k$.
- `Papers.arxiv_2207_03594.proposition_3_6_pascal_pow`,
  `Papers.arxiv_2207_03594.proposition_3_6_binomial_inversion_fin`,
  `Papers.arxiv_2207_03594.proposition_3_6_binomial_inversion_Icc`: Pascal-matrix monomial
  identities and finite / $1$-based binomial inversion equivalences over $\mathbb{R}$.

## Source correspondence

- `main.tex` (Section 3, lines 303–367):
  - Corollary 3.3 (`\label{cor}`, lines 303–309): `corollary_3_3_card_rotationalOrbits`,
    `rotationalSetCount_one`.
  - Corollary 3.4 (lines 311–321): `corollary_3_4_gcd_le`,
    `corollary_3_4_rotationalSetCount_eq_zero`.
  - Theorem 3.5 (`\label{main}`, Eq. `\label{form}`, lines 324–346):
    `rSequenceMulEquivSigmaInterlacedStrictChain`, `sum_choose_mul_rotationalSetCount`,
    `theorem_3_5_recursive_all`, `theorem_3_5_recursive`, `theorem_3_5_nonrecursive`.
  - Proposition 3.6 (`\label{app}`, Eqs. `\label{f1}`, lines 348–367):
    `proposition_3_6_pascal_pow`, `proposition_3_6_binomial_inversion_fin`,
    `proposition_3_6_binomial_inversion_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03594

open Dynamics Function Set
open scoped Combinatorics

/-! ### Counting definition and lowest-terms characterization -/

section CountingDefinition

/-- Lowest-terms characterization of rotational parameters: for coprime `1 ≤ p < q` and `1 ≤ k`,
a finite set `A` is $\sigma_d$-rotational with some parameters `(P, Q)` having rotation number
`p / q` and `gcd P Q = k` if and only if `IsRotationalWith d (k * p) (k * q) A`. -/
theorem isRotationalWith_iff_mul_gcd {d p q k : ℕ}
    (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hk : 1 ≤ k)
    {A : Finset UnitAddCircle} :
    (∃ P Q : ℕ, IsRotationalWith d P Q A ∧
        rotationNumber P Q = rotationNumber p q ∧ Nat.gcd P Q = k) ↔
      IsRotationalWith d (k * p) (k * q) A := by
  constructor
  · rintro ⟨P, Q, hrot, hnum, hgcd⟩
    have hQ_pos : 0 < Q := by have := hrot.two_le_q; omega
    have hq_pos : 0 < q := by omega
    have hQ_ne : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    rw [rotationNumber_apply, rotationNumber_apply, div_eq_div_iff hQ_ne hq_ne] at hnum
    have hcross : P * q = p * Q := by exact_mod_cast hnum
    have hdP : k ∣ P := hgcd ▸ Nat.gcd_dvd_left P Q
    have hdQ : k ∣ Q := hgcd ▸ Nat.gcd_dvd_right P Q
    have hP_eq : k * (P / k) = P := Nat.mul_div_cancel' hdP
    have hQ_eq : k * (Q / k) = Q := Nat.mul_div_cancel' hdQ
    have hcop' : Nat.Coprime (P / k) (Q / k) := by
      have hpos : 0 < Nat.gcd P Q := by omega
      simpa only [hgcd] using Nat.coprime_div_gcd_div_gcd hpos
    have hcross' : (P / k) * q = p * (Q / k) := by
      have hk_pos : 0 < k := by omega
      apply Nat.eq_of_mul_eq_mul_left hk_pos
      calc k * ((P / k) * q)
          = (k * (P / k)) * q := by ring
        _ = P * q := by rw [hP_eq]
        _ = p * Q := hcross
        _ = p * (k * (Q / k)) := by rw [hQ_eq]
        _ = k * (p * (Q / k)) := by ring
    have hP'_dvd_p : (P / k) ∣ p := by
      have h1 : (P / k) ∣ p * (Q / k) := ⟨q, hcross'.symm⟩
      exact hcop'.dvd_of_dvd_mul_right h1
    have hp_dvd_P' : p ∣ (P / k) := by
      have h1 : p ∣ (P / k) * q := ⟨Q / k, hcross'⟩
      exact hpq.dvd_of_dvd_mul_right h1
    have hP'_eq : P / k = p := Nat.dvd_antisymm hP'_dvd_p hp_dvd_P'
    have hQ'_eq : Q / k = q := by
      have hp_pos : 0 < p := by omega
      rw [hP'_eq] at hcross'
      exact (Nat.eq_of_mul_eq_mul_left hp_pos hcross').symm
    rw [← hP'_eq, hP_eq, ← hQ'_eq, hQ_eq]
    exact hrot
  · intro hrot
    refine ⟨k * p, k * q, hrot, ?_, ?_⟩
    · have hk_pos : 0 < k := by omega
      have hq_pos : 0 < q := by omega
      have hkq_ne : ((k * q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hk_pos hq_pos).ne'
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      rw [rotationNumber_apply, rotationNumber_apply, div_eq_div_iff hkq_ne hq_ne]
      push_cast
      ring
    · rw [Nat.gcd_mul_left, hpq.gcd_eq_one, mul_one]

/-- Number $N_k$ of $\sigma_d$-rotational subsets with parameters `(k * p, k * q)`, representing
$k$-orbit rotational sets of lowest-terms rotation number `p / q`. -/
noncomputable def rotationalSetCount (d p q k : ℕ) : ℕ :=
  Nat.card { A : Finset UnitAddCircle // IsRotationalWith d (k * p) (k * q) A }

/-- Definitional equality for `rotationalSetCount`. -/
lemma rotationalSetCount_def (d p q k : ℕ) :
    rotationalSetCount d p q k =
      Nat.card { A : Finset UnitAddCircle // IsRotationalWith d (k * p) (k * q) A } := by
  rfl

/-- `rotationalSetCount d p q k` equals the cardinality of `InterlacedStrictChain (d - 1) q k hk`
under the canonical bijection `rotationalSetEquivInterlacedStrictChain`. -/
theorem rotationalSetCount_eq_card_interlacedStrictChain {d p q k : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hk : 1 ≤ k)
    [Fintype (InterlacedStrictChain (d - 1) q k hk)] :
    rotationalSetCount d p q k = Fintype.card (InterlacedStrictChain (d - 1) q k hk) := by
  rw [rotationalSetCount_def,
    Nat.card_congr (rotationalSetEquivInterlacedStrictChain d p q k hd hp hpq_lt hpq hk),
    Nat.card_eq_fintype_card]

/-- `rotationalSetCount d p q k` counts all $\sigma_d$-rotational sets whose rotation number equals
`rotationNumber p q` and whose orbit count `Nat.gcd P Q` equals `k`. -/
theorem rotationalSetCount_eq_natCard_rotationNumber {d p q k : ℕ}
    (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hk : 1 ≤ k) :
    rotationalSetCount d p q k =
      Nat.card { A : Finset UnitAddCircle //
        ∃ P Q : ℕ, IsRotationalWith d P Q A ∧
          rotationNumber P Q = rotationNumber p q ∧ Nat.gcd P Q = k } := by
  rw [rotationalSetCount_def]
  exact Nat.card_congr
    (Equiv.subtypeEquivRight fun _ ↦ (isRotationalWith_iff_mul_gcd hp hpq_lt hpq hk).symm)

end CountingDefinition

/-! ### Single-orbit count and upper bound on orbit multiplicity -/

section OrbitCountAndBound

/-- There are exactly $\binom{d - 2 + q}{d - 2}$ $\sigma_d$-rotational orbits with lowest-terms
rotation number `p / q`. -/
theorem corollary_3_3_card_rotationalOrbits {d p q : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) :
    Nat.card { O : Finset UnitAddCircle // IsRotationalOrbitWith d p q O } =
      (d - 2 + q).choose (d - 2) := by
  rw [Nat.card_congr (rotationalOrbitEquivRepSeq d p q hd hp hpq_lt hpq),
    Nat.card_eq_fintype_card, card_rSequence (d - 1) q (by omega)]
  have hsub : d - 1 - 1 = d - 2 := by omega
  rw [hsub]

/-- Single-orbit rotational set count: $N_1 = \binom{d - 2 + q}{d - 2}$ for `2 ≤ d` and coprime
`1 ≤ p < q`. -/
theorem rotationalSetCount_one {d p q : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) :
    rotationalSetCount d p q 1 = (d - 2 + q).choose (d - 2) := by
  rw [rotationalSetCount_def]
  have hEq : { A : Finset UnitAddCircle // IsRotationalWith d (1 * p) (1 * q) A } ≃
      { O : Finset UnitAddCircle // IsRotationalOrbitWith d p q O } :=
    Equiv.subtypeEquivRight fun _ ↦ by
      rw [one_mul, one_mul, isRotationalOrbitWith_iff_coprime]
      exact ⟨fun h ↦ ⟨h, hpq⟩, fun h ↦ h.1⟩
  rw [Nat.card_congr hEq, corollary_3_3_card_rotationalOrbits hd hp hpq_lt hpq]

/-- Every $\sigma_d$-rotational set contains at most `d - 1` orbits: if `IsRotationalWith d p q A`,
then `Nat.gcd p q ≤ d - 1`. -/
theorem corollary_3_4_gcd_le {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) : Nat.gcd p q ≤ d - 1 := by
  have hd : 2 ≤ d := h.two_le_d
  have hp1 : 1 ≤ p := h.one_le_p
  have hpq_lt : p < q := h.p_lt_q
  set k := Nat.gcd p q
  set p' := p / k
  set q' := q / k
  have hk : 1 ≤ k := Nat.gcd_pos_of_pos_left q (by omega)
  have hp_eq : k * p' = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hq_eq : k * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hp' : 1 ≤ p' := Nat.pos_of_ne_zero fun hz ↦ by
    rw [hz, mul_zero] at hp_eq
    omega
  have hp'q'_lt : p' < q' := by
    by_contra hle
    have hmul : k * q' ≤ k * p' := Nat.mul_le_mul_left k (Nat.not_lt.mp hle)
    rw [hp_eq, hq_eq] at hmul
    omega
  have hp'q' : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hk
  have h' : IsRotationalWith d (k * p') (k * q') A := by
    rw [hp_eq, hq_eq]
    exact h
  let u : InterlacedStrictChain (d - 1) q' k hk :=
    rotationalSetEquivInterlacedStrictChain d p' q' k hd hp' hp'q'_lt hp'q' hk ⟨A, h'⟩
  let s' : Fin (k * q') →o Fin (d - 1) :=
    ⟨interlaceRepSeq (fun i ↦ u.1 i), (isInterlacedOrder_iff_monotone _).mp u.isInterlacedOrder⟩
  let J : Finset (Fin (k * q' - 1)) :=
    Finset.univ.filter fun t : Fin (k * q' - 1) ↦
      s' ⟨t.val, by omega⟩ < s' ⟨t.val + 1, by omega⟩
  have hJ_le : J.card ≤ (d - 1) - 1 :=
    Combinatorics.card_jumpIndices_le (by omega : 1 ≤ d - 1) s'
  have hex_diff : ∀ i : Fin (k - 1),
      ∃ m : Fin q', u.1 ⟨i.val, by omega⟩ m < u.1 ⟨i.val + 1, by omega⟩ m := by
    intro i
    have hlt_seq : u.1 ⟨i.val, by omega⟩ < u.1 ⟨i.val + 1, by omega⟩ :=
      u.1.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
    have hne_seq : u.1 ⟨i.val, by omega⟩ ≠ u.1 ⟨i.val + 1, by omega⟩ := ne_of_lt hlt_seq
    have hex_ne : ∃ m : Fin q', u.1 ⟨i.val, by omega⟩ m ≠ u.1 ⟨i.val + 1, by omega⟩ m := by
      by_contra hall
      push Not at hall
      exact hne_seq (DFunLike.ext _ _ hall)
    obtain ⟨m, hm⟩ := hex_ne
    exact ⟨m, lt_of_le_of_ne (hlt_seq.le m) hm⟩
  choose m_of hm_of using hex_diff
  have hjump_lt : ∀ i : Fin (k - 1), (m_of i).val * k + i.val < k * q' - 1 := fun i ↦ by
    have h1 := block_row_lt_mul (m_of i) (⟨i.val + 1, by omega⟩ : Fin k)
    dsimp only at h1
    omega
  let jumpOf : Fin (k - 1) → Fin (k * q' - 1) := fun i ↦ ⟨(m_of i).val * k + i.val, hjump_lt i⟩
  have hjump_mem : ∀ i : Fin (k - 1), jumpOf i ∈ J := fun i ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hL : s' ⟨(jumpOf i).val, by omega⟩ = u.1 ⟨i.val, by omega⟩ (m_of i) := by
      have hidx : (⟨(jumpOf i).val, by omega⟩ : Fin (k * q')) =
          ⟨(m_of i).val * k + i.val, block_row_lt_mul (m_of i) (⟨i.val, by omega⟩ : Fin k)⟩ :=
        Fin.ext rfl
      change interlaceRepSeq (fun r ↦ u.1 r) ⟨(jumpOf i).val, by omega⟩ =
        u.1 ⟨i.val, by omega⟩ (m_of i)
      rw [hidx]
      exact interlaceRepSeq_mk (fun r ↦ u.1 r) (m_of i) ⟨i.val, by omega⟩
    have hR : s' ⟨(jumpOf i).val + 1, by omega⟩ = u.1 ⟨i.val + 1, by omega⟩ (m_of i) := by
      have hidx : (⟨(jumpOf i).val + 1, by omega⟩ : Fin (k * q')) =
          ⟨(m_of i).val * k + (i.val + 1),
            block_row_lt_mul (m_of i) (⟨i.val + 1, by omega⟩ : Fin k)⟩ :=
        Fin.ext (by dsimp only [jumpOf]; omega)
      change interlaceRepSeq (fun r ↦ u.1 r) ⟨(jumpOf i).val + 1, by omega⟩ =
        u.1 ⟨i.val + 1, by omega⟩ (m_of i)
      rw [hidx]
      exact interlaceRepSeq_mk (fun r ↦ u.1 r) (m_of i) ⟨i.val + 1, by omega⟩
    rw [hL, hR]
    exact hm_of i
  have hjump_inj : Function.Injective jumpOf := fun i₁ i₂ heq ↦ by
    have hval : (m_of i₁).val * k + i₁.val = (m_of i₂).val * k + i₂.val :=
      congrArg Fin.val heq
    have hmod := congrArg (· % k) hval
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega : i₁.val < k),
      Nat.mod_eq_of_lt (by omega : i₂.val < k)] at hmod
    exact Fin.ext hmod
  have hcard_le : k - 1 ≤ J.card := by
    have hsub : Finset.univ.image jumpOf ⊆ J := by
      intro t ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      exact hjump_mem i
    calc k - 1
        = (Finset.univ : Finset (Fin (k - 1))).card := (Fintype.card_fin (k - 1)).symm
      _ = (Finset.univ.image jumpOf).card :=
          (Finset.card_image_of_injective Finset.univ hjump_inj).symm
      _ ≤ J.card := Finset.card_le_card hsub
  omega

/-- There are no $\sigma_d$-rotational sets containing `k ≥ d` orbits of rotation number `p / q`
in lowest terms (`Nat.Coprime p q`), so `rotationalSetCount d p q k = 0`. -/
theorem corollary_3_4_rotationalSetCount_eq_zero {d p q k : ℕ}
    (hpq : Nat.Coprime p q) (hk : d ≤ k) :
    rotationalSetCount d p q k = 0 := by
  rw [rotationalSetCount_def]
  have : IsEmpty { A : Finset UnitAddCircle // IsRotationalWith d (k * p) (k * q) A } :=
    ⟨fun ⟨_, hA⟩ ↦ by
      have hd : 2 ≤ d := hA.two_le_d
      have hle := corollary_3_4_gcd_le hA
      rw [Nat.gcd_mul_left, hpq.gcd_eq_one, mul_one] at hle
      omega⟩
  have : Fintype { A : Finset UnitAddCircle // IsRotationalWith d (k * p) (k * q) A } :=
    Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

end OrbitCountAndBound

/-! ### Unlacing bijection and recursive / closed-form enumeration -/

section EnumerationTheorem

private def unlaceRSequence {r q k : ℕ} (s' : RSequence r (k * q)) : Fin k →o RSequence r q where
  toFun i :=
    { toFun := fun m ↦ s' ⟨m.val * k + i.val, block_row_lt_mul m i⟩
      monotone' := fun _ _ hm ↦
        s'.monotone (Fin.mk_le_mk.mpr (Nat.add_le_add_right
          (Nat.mul_le_mul_right k (Fin.le_iff_val_le_val.mp hm)) i.val)) }
  monotone' _ _ hi _ :=
    s'.monotone (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Fin.le_iff_val_le_val.mp hi) _))

private lemma unlaceRSequence_wrap {r q k : ℕ} (hk : 1 ≤ k) (s' : RSequence r (k * q))
    (m : Fin q) (hm : m.val + 1 < q) :
    unlaceRSequence s' ⟨k - 1, by omega⟩ m ≤
      unlaceRSequence s' ⟨0, hk⟩ ⟨m.val + 1, hm⟩ := by
  refine s'.monotone (Fin.mk_le_mk.mpr ?_)
  dsimp only
  rw [add_mul, one_mul]
  omega

private def rSequenceMulEquivWrappedMonotone (r q k : ℕ) (hk : 1 ≤ k) :
    RSequence r (k * q) ≃
      { f : Fin k →o RSequence r q //
        ∀ m : Fin q, (hm : m.val + 1 < q) →
          f ⟨k - 1, by omega⟩ m ≤ f ⟨0, hk⟩ ⟨m.val + 1, hm⟩ } where
  toFun s' := ⟨unlaceRSequence s', unlaceRSequence_wrap hk s'⟩
  invFun f :=
    ⟨interlaceRepSeq (fun i ↦ f.1 i),
      (isInterlacedOrder_iff_monotone _).mp
        ((isInterlacedOrder_iff hk (fun i ↦ f.1 i)).mpr ⟨f.1.monotone, f.2⟩)⟩
  left_inv s' := by
    refine DFunLike.ext _ _ fun t ↦ ?_
    let m : Fin q := ⟨t.val / k, Nat.div_lt_of_lt_mul t.isLt⟩
    let i : Fin k := ⟨t.val % k, Nat.mod_lt _ hk⟩
    have ht : (⟨m.val * k + i.val, block_row_lt_mul m i⟩ : Fin (k * q)) = t :=
      Fin.ext (by dsimp only [m, i]; rw [mul_comm]; exact Nat.div_add_mod t.val k)
    change interlaceRepSeq (fun r ↦ unlaceRSequence s' r) t = s' t
    rw [← ht, interlaceRepSeq_mk]
    rfl
  right_inv f := by
    refine Subtype.ext (DFunLike.ext _ _ fun i ↦ DFunLike.ext _ _ fun m ↦ ?_)
    exact interlaceRepSeq_mk (fun r ↦ f.1 r) m i

/-- Canonical bijection decomposing each length-`k * q` $r$-sequence into the number of distinct
unlaced rows `j + 1`, the choice of `j` divider positions among `k - 1` adjacent gaps, and an
`InterlacedStrictChain` of length `j + 1`. -/
noncomputable def rSequenceMulEquivSigmaInterlacedStrictChain (r q k : ℕ) (hk : 1 ≤ k) :
    RSequence r (k * q) ≃
      Σ j : Fin k,
        { D : Finset (Fin (k - 1)) // D.card = j.val } ×
          InterlacedStrictChain r q (j.val + 1) (Nat.succ_pos _) := by
  let e := Combinatorics.monotoneEquivJumpStrictChain (α := RSequence r q) k hk
  let eWrap :
      { f : Fin k →o RSequence r q //
        ∀ m : Fin q, (hm : m.val + 1 < q) →
          f ⟨k - 1, by omega⟩ m ≤ f ⟨0, hk⟩ ⟨m.val + 1, hm⟩ } ≃
      { x : Σ j : Fin k,
          { D : Finset (Fin (k - 1)) // D.card = j.val } ×
            (Fin (j.val + 1) ↪o RSequence r q) //
        ∀ m : Fin q, (hm : m.val + 1 < q) →
          x.2.2 ⟨x.1.val + 1 - 1, by omega⟩ m ≤ x.2.2 ⟨0, Nat.succ_pos _⟩ ⟨m.val + 1, hm⟩ } :=
    Equiv.subtypeEquiv e fun f ↦ by
      have hinv : e.symm (e f) = f := e.left_inv f
      have hf0 : f ⟨0, hk⟩ = (e f).2.2 ⟨0, Nat.succ_pos _⟩ := by
        have h0 := Combinatorics.monotoneEquivJumpStrictChain_symm_zero k hk
          (j := (e f).1) (D := (e f).2.1) (r := (e f).2.2)
        have hstep := congrArg (fun g : Fin k →o RSequence r q ↦ g ⟨0, hk⟩) hinv
        exact hstep.symm.trans h0
      have hflast : f ⟨k - 1, by omega⟩ = (e f).2.2 ⟨(e f).1.val + 1 - 1, by omega⟩ := by
        have hl := Combinatorics.monotoneEquivJumpStrictChain_symm_last k hk
          (j := (e f).1) (D := (e f).2.1) (r := (e f).2.2)
        have hstep := congrArg (fun g : Fin k →o RSequence r q ↦ g ⟨k - 1, by omega⟩) hinv
        have hlast_eq : Fin.last (e f).1.val = (⟨(e f).1.val + 1 - 1, by omega⟩ :
            Fin ((e f).1.val + 1)) :=
          Fin.ext (by dsimp only [Fin.last]; omega)
        exact hstep.symm.trans (hl.trans (congrArg (e f).2.2 hlast_eq))
      refine forall₂_congr fun m hm ↦ ?_
      rw [hf0, hflast]
  let eSigma :
      { x : Σ j : Fin k,
          { D : Finset (Fin (k - 1)) // D.card = j.val } ×
            (Fin (j.val + 1) ↪o RSequence r q) //
        ∀ m : Fin q, (hm : m.val + 1 < q) →
          x.2.2 ⟨x.1.val + 1 - 1, by omega⟩ m ≤ x.2.2 ⟨0, Nat.succ_pos _⟩ ⟨m.val + 1, hm⟩ } ≃
      Σ j : Fin k,
        { D : Finset (Fin (k - 1)) // D.card = j.val } ×
          InterlacedStrictChain r q (j.val + 1) (Nat.succ_pos _) :=
    { toFun := fun ⟨⟨j, D, u⟩, hu⟩ ↦ ⟨j, D, ⟨u, hu⟩⟩
      invFun := fun ⟨j, D, ⟨u, hu⟩⟩ ↦ ⟨⟨j, D, u⟩, hu⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl }
  exact ((rSequenceMulEquivWrappedMonotone r q k hk).trans eWrap).trans eSigma

private lemma card_subtype_finset_card_eq (n m : ℕ) :
    Fintype.card { D : Finset (Fin n) // D.card = m } = n.choose m := by
  let e : { D : Finset (Fin n) // D.card = m } ≃
      { D : Finset (Fin n) // D ∈ (Finset.univ : Finset (Fin n)).powersetCard m } :=
    Equiv.subtypeEquivRight fun D ↦ by
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma sum_Icc_one_eq_sum_fin {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 1 ≤ k)
    (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 k, f j = ∑ j : Fin k, f (j.val + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show k + 1 - 1 = k by omega, Fin.sum_univ_eq_sum_range (fun j ↦ f (j + 1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm]

/-- Counting identity decomposing all length-`k * q` `(d - 1)`-sequences by the number `j` of
distinct unlaced representative sequences:
$\binom{d - 2 + k q}{d - 2} = \sum_{j = 1}^{k} \binom{k - 1}{j - 1} N_j$. -/
theorem sum_choose_mul_rotationalSetCount {d p q k : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hk : 1 ≤ k) :
    (d - 2 + k * q).choose (d - 2) =
      ∑ j ∈ Finset.Icc 1 k, (k - 1).choose (j - 1) * rotationalSetCount d p q j := by
  have : ∀ j : Fin k, Fintype (InterlacedStrictChain (d - 1) q (j.val + 1) (Nat.succ_pos _)) :=
    fun j ↦ by
      classical
      have : Fintype (Fin (j.val + 1) ↪o RSequence (d - 1) q) :=
        Fintype.ofInjective (fun f : Fin (j.val + 1) ↪o RSequence (d - 1) q ↦
          (f : Fin (j.val + 1) → RSequence (d - 1) q)) DFunLike.coe_injective
      exact Subtype.fintype _
  have hL : (d - 2 + k * q).choose (d - 2) = Nat.card (RSequence (d - 1) (k * q)) := by
    rw [Nat.card_eq_fintype_card, card_rSequence (d - 1) (k * q) (by omega),
      show d - 1 - 1 = d - 2 by omega]
  rw [hL,
    Nat.card_congr (rSequenceMulEquivSigmaInterlacedStrictChain (d - 1) q k hk),
    Nat.card_eq_fintype_card, Fintype.card_sigma, sum_Icc_one_eq_sum_fin hk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_prod, card_subtype_finset_card_eq, Nat.add_one_sub_one,
    rotationalSetCount_eq_card_interlacedStrictChain hd hp hpq_lt hpq (Nat.succ_pos j.val)]

/-- Unrestricted recursive formula for $N_k$ for all $k \ge 2$:
$N_k = \binom{d - 2 + k q}{d - 2} - \sum_{j = 1}^{k - 1} \binom{k - 1}{j - 1} N_j$. -/
theorem theorem_3_5_recursive_all {d p q k : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hk : 2 ≤ k) :
    rotationalSetCount d p q k =
      (d - 2 + k * q).choose (d - 2) -
        ∑ j ∈ Finset.Icc 1 (k - 1), (k - 1).choose (j - 1) * rotationalSetCount d p q j := by
  have hsum := sum_choose_mul_rotationalSetCount hd hp hpq_lt hpq (by omega : 1 ≤ k)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k' + 1)] at hsum
  simp only [Nat.add_one_sub_one, Nat.choose_self, one_mul] at hsum ⊢
  omega

/-- Recursive enumeration of $k$-orbit $\sigma_d$-rotational sets of lowest-terms rotation number
`p / q`: $N_1 = \binom{d - 2 + q}{d - 2}$ and
$N_k = \binom{d - 2 + k q}{d - 2} - \sum_{j = 1}^{k - 1} \binom{k - 1}{j - 1} N_j$ for
`2 ≤ k ≤ d - 1`. -/
theorem theorem_3_5_recursive {d p q : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) :
    rotationalSetCount d p q 1 = (d - 2 + q).choose (d - 2) ∧
      ∀ k, 2 ≤ k → k ≤ d - 1 →
        rotationalSetCount d p q k =
          (d - 2 + k * q).choose (d - 2) -
            ∑ j ∈ Finset.Icc 1 (k - 1),
              (k - 1).choose (j - 1) * rotationalSetCount d p q j :=
  ⟨rotationalSetCount_one hd hp hpq_lt hpq,
    fun _ hk _ ↦ theorem_3_5_recursive_all hd hp hpq_lt hpq hk⟩

/-- Closed-form alternating binomial formula for the number of $k$-orbit $\sigma_d$-rotational sets
with lowest-terms rotation number `p / q`:
$N_k = \sum_{j = 1}^{k} (-1)^{k + j} \binom{k - 1}{j - 1} \binom{d - 2 + j q}{d - 2}$. -/
theorem theorem_3_5_nonrecursive {d p q k : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hk : 1 ≤ k) :
    (rotationalSetCount d p q k : ℤ) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (k + j) * ((k - 1).choose (j - 1) : ℤ) *
          ((d - 2 + j * q).choose (d - 2) : ℤ) := by
  let b : ℕ → ℤ := fun m ↦ ((d - 2 + m * q).choose (d - 2) : ℤ)
  let n : ℕ → ℤ := fun m ↦ (rotationalSetCount d p q m : ℤ)
  have hb : ∀ m ∈ Finset.Icc 1 k,
      b m = ∑ j ∈ Finset.Icc 1 m, ((m - 1).choose (j - 1) : ℤ) • n j := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hnat := sum_choose_mul_rotationalSetCount hd hp hpq_lt hpq hm1
    have hcast : ((d - 2 + m * q).choose (d - 2) : ℤ) =
        ((∑ j ∈ Finset.Icc 1 m, (m - 1).choose (j - 1) * rotationalSetCount d p q j : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    simpa [b, n, zsmul_eq_mul, Nat.cast_sum, Nat.cast_mul] using hcast
  have hinv := (Combinatorics.binomialInversion_Icc_one_iff b n k).mp hb k
    (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  simpa [b, n, zsmul_eq_mul] using hinv

end EnumerationTheorem

/-! ### Pascal matrix and binomial inversion over `ℝ` -/

section BinomialInversionReal

/-- Action of the lower-triangular Pascal matrix and its alternating inverse on real monomial
vectors `(1, x, …, x^(m - 1))^T`, together with the matrix inverse identity $L L' = I$. -/
theorem proposition_3_6_pascal_pow (m : ℕ) :
    (∀ x : ℝ, (Combinatorics.pascalMatrix ℝ m).mulVec (fun j ↦ x ^ j.val) =
        fun i ↦ (x + 1) ^ i.val) ∧
      (∀ x : ℝ, (Combinatorics.pascalInvMatrix ℝ m).mulVec (fun j ↦ x ^ j.val) =
        fun i ↦ (x - 1) ^ i.val) ∧
      Combinatorics.pascalMatrix ℝ m * Combinatorics.pascalInvMatrix ℝ m = 1 :=
  ⟨Combinatorics.pascalMatrix_mulVec_pow m,
    Combinatorics.pascalInvMatrix_mulVec_pow m,
    Combinatorics.pascalMatrix_mul_pascalInvMatrix ℝ m⟩

/-- Finite-vector binomial inversion over $\mathbb{R}$: the forward-substitution triangular
recurrence and the alternating binomial sum define the same vector `n : Fin m → ℝ`. -/
theorem proposition_3_6_binomial_inversion_fin (m : ℕ) (b n : Fin m → ℝ) :
    (∀ k : Fin m, n k = b k - ∑ j ∈ Finset.Iio k, (k.val.choose j.val : ℝ) * n j) ↔
      (∀ k : Fin m, n k = ∑ j ∈ Finset.Iic k,
        (-1 : ℝ) ^ (k.val + j.val) * (k.val.choose j.val : ℝ) * b j) :=
  Combinatorics.binomialInversion_fin_Iio_iff b n

/-- $1$-based binomial inversion over $\mathbb{R}$ for `1 ≤ m`: the triangular recurrence
$n_1 = b_1$, $n_k = b_k - \sum_{j = 1}^{k - 1} \binom{k - 1}{j - 1} n_j$ ($2 \le k \le m$) holds
if and only if $n_k = \sum_{j = 1}^{k} (-1)^{k + j} \binom{k - 1}{j - 1} b_j$ for all
$1 \le k \le m$. -/
theorem proposition_3_6_binomial_inversion_Icc {m : ℕ} (hm : 1 ≤ m) (b n : ℕ → ℝ) :
    (n 1 = b 1 ∧ ∀ k ∈ Finset.Icc 2 m,
        n k = b k - ∑ j ∈ Finset.Icc 1 (k - 1),
          ((k - 1).choose (j - 1) : ℝ) * n j) ↔
      (∀ k ∈ Finset.Icc 1 m,
        n k = ∑ j ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (k + j) * ((k - 1).choose (j - 1) : ℝ) * b j) := by
  simpa [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    using Combinatorics.binomialInversion_rec_Icc_one_split_iff b n hm

end BinomialInversionReal

end Papers.arxiv_2207_03594
