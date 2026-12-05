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

public import Papers.arxiv_2207_03594.OrbitCharacterization
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Representative Sequences and Interlacing Characterization (Definition 3.1 and Corollary 3.2)

Formalizes the bijection between $\sigma_d$-rotational orbits of lowest-terms rotation number
$p / q$ and $(d - 1)$-sequences of length $q$ (Definition 3.1, Eq. `\label{rep}`), the
interlacing predicate on families of representative sequences, Corollary 3.2 characterizing
rotational unions of orbits via interlacing, and the canonical equivalence between $k$-orbit
rotational sets and strictly increasing interlaced chains of representative sequences from
Section 3 of Yee Ern Tan, *Counting rotational subsets of the circle $\mathbb{R}/\mathbb{Z}$
under the angle-multiplying map $t \mapsto dt$*, arXiv:2207.03594
(`main.tex`, `\date{June 24, 2023}`).

## Main declarations

- `Papers.arxiv_2207_03594.repSeqToTuple`,
  `Papers.arxiv_2207_03594.orbitOfRepSeq`,
  `Papers.arxiv_2207_03594.rotationalOrbitEquivRepSeq`: explicit bijection between
  $\sigma_d$-rotational orbits of rotation number $p / q$ (lowest terms) and
  `RSequence (d - 1) q`.
- `Papers.arxiv_2207_03594.interlaceRepSeq`,
  `Papers.arxiv_2207_03594.IsInterlacedOrder`,
  `Papers.arxiv_2207_03594.CanBeInterlaced`,
  `Papers.arxiv_2207_03594.isInterlacedOrder_iff`: interlacing of representative sequences
  and its pointwise-order + wrap-around characterization.
- `Papers.arxiv_2207_03594.corollary_3_2_union_rotational_iff`,
  `Papers.arxiv_2207_03594.corollary_3_2_union_rotational_iff_general`: Corollary 3.2,
  a union of $\sigma_d$-rotational orbits with rotation number $p / q$ is $\sigma_d$-rotational
  with rotation number $p / q$ if and only if their representative sequences can be interlaced.
- `Papers.arxiv_2207_03594.InterlacedStrictChain`,
  `Papers.arxiv_2207_03594.rotationalSetEquivInterlacedStrictChain`: bijection between
  $k$-orbit $\sigma_d$-rotational sets and strictly increasing interlaced chains of length $k$.

## Source correspondence

- `main.tex` (Section 3, lines 179–197):
  - Eq. and Definition 3.1 (lines 179–191): `repSeqToTuple`, `orbitOfRepSeq`,
    `rotationalOrbitEquivRepSeq`, `interlaceRepSeq`, `IsInterlacedOrder`, `CanBeInterlaced`.
  - Corollary 3.2 (lines 192–197): `corollary_3_2_union_rotational_iff`,
    `corollary_3_2_union_rotational_iff_general`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03594

open Dynamics Function Set
open scoped Combinatorics

/-! ### Representative sequences and orbit bijection (Definition 3.1, Eq. `\label{rep}`) -/

section RepresentativeSequences

private lemma zmod_mul_inv_eq_one' {p q : ℕ} (hpq : Nat.Coprime p q) :
    (p : ZMod q) * (p : ZMod q)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one p hpq

private lemma zmod_inv_mul_eq_one' {p q : ℕ} (hpq : Nat.Coprime p q) :
    (p : ZMod q)⁻¹ * (p : ZMod q) = 1 := by
  rw [mul_comm]
  exact zmod_mul_inv_eq_one' hpq

private lemma zmod_sub_natCast_mul_inv' {p q : ℕ} (hpq_le : p ≤ q) :
    ((q - p : ℕ) : ZMod q) * (p : ZMod q)⁻¹ = -((p : ZMod q) * (p : ZMod q)⁻¹) := by
  have hsub : ((q - p : ℕ) : ZMod q) = -(p : ZMod q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, Nat.sub_add_cancel hpq_le, ZMod.natCast_self]
  rw [hsub, neg_mul]

private lemma zmod_sub_sub_one_natCast_mul_inv' {p q : ℕ} (hpq_lt : p < q) :
    ((q - p - 1 : ℕ) : ZMod q) * (p : ZMod q)⁻¹ =
      -(((p : ZMod q) + 1) * (p : ZMod q)⁻¹) := by
  have hsub : ((q - p - 1 : ℕ) : ZMod q) = -((p : ZMod q) + 1) := by
    apply eq_neg_of_add_eq_zero_left
    have hadd : q - p - 1 + (p + 1) = q := by omega
    calc ((q - p - 1 : ℕ) : ZMod q) + ((p : ZMod q) + 1)
        = ((q - p - 1 + (p + 1) : ℕ) : ZMod q) := by push_cast; ring
      _ = (q : ZMod q) := by rw [hadd]
      _ = 0 := ZMod.natCast_self q
  rw [hsub, neg_mul]

/-- Recover the periodic base-$d$ $q$-tuple `a : ZMod q → Fin d` of the least element of a
$\sigma_d$-rotational orbit with lowest-terms rotation number `p / q` from its representative
sequence `b : RSequence (d - 1) q` by adding `1` to the last `p` entries and re-indexing via
`r ↦ r * p (mod q)`. -/
def repSeqToTuple (d p q : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q)
    (b : RSequence (d - 1) q) : ZMod q → Fin d :=
  fun r ↦
    have : NeZero q := ⟨by omega⟩
    let k : Fin q := ⟨(r * (p : ZMod q)).val, ZMod.val_lt _⟩
    ((rSequenceJumpEquiv d q (by omega) ⟨q - p - 1, by omega⟩
      (by dsimp only; omega)).symm b).1 k

/-- Definitional equality for `repSeqToTuple`. -/
lemma repSeqToTuple_def (d p q : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q)
    (b : RSequence (d - 1) q) (r : ZMod q) :
    have : NeZero q := ⟨by omega⟩
    repSeqToTuple d p q hd hp hpq_lt b r =
      ((rSequenceJumpEquiv d q (by omega) ⟨q - p - 1, by omega⟩
        (by dsimp only; omega)).symm b).1
        ⟨(r * (p : ZMod q)).val, ZMod.val_lt _⟩ := by
  rfl

/-- Evaluating `repSeqToTuple` at `k * p⁻¹` recovers the `k`-th entry of the shifted $d$-sequence
`(rSequenceJumpEquiv ...).symm b`. -/
theorem repSeqToTuple_mul_inv {d p q : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q)
    (hpq : Nat.Coprime p q) (b : RSequence (d - 1) q) (k : Fin q) :
    repSeqToTuple d p q hd hp hpq_lt b ((k.val : ZMod q) * (p : ZMod q)⁻¹) =
      ((rSequenceJumpEquiv d q (by omega) ⟨q - p - 1, by omega⟩
        (by dsimp only; omega)).symm b).1 k := by
  have hne : NeZero q := ⟨by omega⟩
  rw [repSeqToTuple_def]
  congr 1
  refine Fin.ext ?_
  dsimp only
  rw [mul_assoc, zmod_inv_mul_eq_one' hpq, mul_one, ZMod.val_natCast_of_lt k.isLt]

/-- Explicit digit value of `repSeqToTuple` at `k * p⁻¹`: equals `(b k).val` for `k < q - p` and
`(b k).val + 1` for `k ≥ q - p`. -/
theorem repSeqToTuple_mul_inv_val {d p q : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q)
    (hpq : Nat.Coprime p q) (b : RSequence (d - 1) q) (k : Fin q) :
    (repSeqToTuple d p q hd hp hpq_lt b ((k.val : ZMod q) * (p : ZMod q)⁻¹) : ℕ) =
      if k.val ≤ q - p - 1 then (b k).val else (b k).val + 1 := by
  rw [repSeqToTuple_mul_inv hd hp hpq_lt hpq b k, rSequenceJumpEquiv_symm_apply_val]
  rfl

/-- `repSeqToTuple` is injective on `RSequence (d - 1) q` when `Nat.Coprime p q`. -/
theorem repSeqToTuple_injective {d p q : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q)
    (hpq : Nat.Coprime p q) :
    Function.Injective (repSeqToTuple d p q hd hp hpq_lt) := by
  intro b₁ b₂ h
  refine DFunLike.ext _ _ fun k ↦ Fin.ext ?_
  have hk := congrArg (fun f ↦ (f ((k.val : ZMod q) * (p : ZMod q)⁻¹) : ℕ)) h
  rw [repSeqToTuple_mul_inv_val hd hp hpq_lt hpq b₁ k,
    repSeqToTuple_mul_inv_val hd hp hpq_lt hpq b₂ k] at hk
  split_ifs at hk <;> omega

/-- Every tuple `repSeqToTuple ... b` has a digit strictly less than `d - 1`. -/
theorem exists_digit_lt_repSeqToTuple {d p q : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q)
    (hpq : Nat.Coprime p q) (b : RSequence (d - 1) q) :
    ∃ r : ZMod q, (repSeqToTuple d p q hd hp hpq_lt b r : ℕ) < d - 1 := by
  refine ⟨((⟨0, by omega⟩ : Fin q).val : ZMod q) * (p : ZMod q)⁻¹, ?_⟩
  rw [repSeqToTuple_mul_inv_val hd hp hpq_lt hpq b ⟨0, by omega⟩]
  simp only [Nat.zero_le, ↓reduceIte]
  exact (b ⟨0, by omega⟩).isLt

/-- The $\sigma_d$-rotational orbit constructed from a representative sequence
`b : RSequence (d - 1) q`. -/
noncomputable def orbitOfRepSeq (d p q : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q)
    (b : RSequence (d - 1) q) : Finset UnitAddCircle :=
  circleMulOrbitFinset d q (periodicTuple d q (repSeqToTuple d p q hd hp hpq_lt b))

/-- Definitional equality for `orbitOfRepSeq`. -/
lemma orbitOfRepSeq_def (d p q : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q)
    (b : RSequence (d - 1) q) :
    orbitOfRepSeq d p q hd hp hpq_lt b =
      circleMulOrbitFinset d q (periodicTuple d q (repSeqToTuple d p q hd hp hpq_lt b)) := by
  rfl

/-- `orbitOfRepSeq` produces a $\sigma_d$-rotational orbit with lowest-terms rotation number
`p / q`, and `periodicTuple d q (repSeqToTuple ... b)` is its least element in `[0, 1)` order. -/
theorem isRotationalOrbitWith_orbitOfRepSeq {d p q : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q)
    (b : RSequence (d - 1) q) :
    IsRotationalOrbitWith d p q (orbitOfRepSeq d p q hd hp hpq_lt b) ∧
      ∀ x ∈ orbitOfRepSeq d p q hd hp hpq_lt b,
        unitCircleRep (periodicTuple d q (repSeqToTuple d p q hd hp hpq_lt b)) ≤
          unitCircleRep x := by
  rw [orbitOfRepSeq_def, corollary_3_1_single_orbit_iff hd hp hpq_lt hpq]
  have hne : NeZero q := ⟨by omega⟩
  refine ⟨fun k₁ k₂ hk ↦ ?_, ?_⟩
  · dsimp only
    rw [repSeqToTuple_mul_inv hd hp hpq_lt hpq b k₁,
      repSeqToTuple_mul_inv hd hp hpq_lt hpq b k₂]
    exact ((rSequenceJumpEquiv d q (by omega) ⟨q - p - 1, by omega⟩
      (by dsimp only; omega)).symm b).1.monotone hk
  · rw [← zmod_sub_sub_one_natCast_mul_inv' hpq_lt, ← zmod_sub_natCast_mul_inv' hpq_lt.le]
    have h1 := repSeqToTuple_mul_inv hd hp hpq_lt hpq b ⟨q - p - 1, by omega⟩
    have h2 := repSeqToTuple_mul_inv hd hp hpq_lt hpq b ⟨q - p, by omega⟩
    dsimp only at h1 h2
    rw [h1, h2]
    have hjump := ((rSequenceJumpEquiv d q (by omega) ⟨q - p - 1, by omega⟩
      (by dsimp only; omega)).symm b).2
    simpa only [show q - p - 1 + 1 = q - p by omega] using hjump

/-- Pointwise order on `RSequence (d - 1) q` strictly preserves the `[0, 1)` order of the least
elements `periodicTuple d q (repSeqToTuple ... b)`. -/
theorem unitCircleLt_periodicTuple_repSeqToTuple {d p q : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q)
    {b₁ b₂ : RSequence (d - 1) q} (h : b₁ < b₂) :
    unitCircleLt (periodicTuple d q (repSeqToTuple d p q hd hp hpq_lt b₁))
      (periodicTuple d q (repSeqToTuple d p q hd hp hpq_lt b₂)) := by
  have hne : NeZero q := ⟨by omega⟩
  have hle : ∀ r : ZMod q,
      repSeqToTuple d p q hd hp hpq_lt b₁ r ≤ repSeqToTuple d p q hd hp hpq_lt b₂ r := by
    intro r
    let k : Fin q := ⟨(r * (p : ZMod q)).val, ZMod.val_lt _⟩
    have hk_eq : (k.val : ZMod q) * (p : ZMod q)⁻¹ = r := by
      dsimp only [k]
      rw [ZMod.natCast_zmod_val, mul_assoc, zmod_mul_inv_eq_one' hpq, mul_one]
    rw [← hk_eq, Fin.le_iff_val_le_val,
      repSeqToTuple_mul_inv_val hd hp hpq_lt hpq b₁ k,
      repSeqToTuple_mul_inv_val hd hp hpq_lt hpq b₂ k]
    have hbk : (b₁ k).val ≤ (b₂ k).val := h.le k
    split_ifs <;> omega
  have hne_fn : repSeqToTuple d p q hd hp hpq_lt b₁ ≠ repSeqToTuple d p q hd hp hpq_lt b₂ :=
    fun heq ↦ h.ne (repSeqToTuple_injective hd hp hpq_lt hpq heq)
  have hex : ∃ j : Fin q,
      repSeqToTuple d p q hd hp hpq_lt b₁ j.val < repSeqToTuple d p q hd hp hpq_lt b₂ j.val := by
    by_contra hno
    push Not at hno
    apply hne_fn
    funext r
    have h1 := hle r
    have h2 := hno ⟨r.val, ZMod.val_lt r⟩
    rw [ZMod.natCast_zmod_val] at h2
    exact le_antisymm h1 h2
  let S : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦
    repSeqToTuple d p q hd hp hpq_lt b₁ j.val < repSeqToTuple d p q hd hp hpq_lt b₂ j.val
  obtain ⟨j₀, hj₀⟩ := hex
  have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  let j : Fin q := S.min' hS_ne
  have hj_lt := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  refine unitCircleLt_periodicTuple_of_lex hd (exists_digit_lt_repSeqToTuple hd hp hpq_lt hpq b₂)
    ⟨j, fun i hi ↦ ?_, hj_lt⟩
  have hnot_lt : ¬ repSeqToTuple d p q hd hp hpq_lt b₁ i.val <
      repSeqToTuple d p q hd hp hpq_lt b₂ i.val := fun hlt ↦
    (not_le_of_gt hi) (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  exact le_antisymm (hle i.val) (not_lt.mp hnot_lt)

/-- Extract the representative sequence `(d - 1)`-sequence of a $\sigma_d$-rotational orbit `O`
with rotation number `p / q` in lowest terms (Definition 3.1, Eq. `\label{rep}`). -/
noncomputable def repSeqOfOrbit (d p q : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q)
    (hpq : Nat.Coprime p q) (O : { O : Finset UnitAddCircle // IsRotationalOrbitWith d p q O }) :
    RSequence (d - 1) q :=
  have hne : NeZero q := ⟨by omega⟩
  have hrot : IsRotationalWith d p q O.1 := ((isRotationalOrbitWith_iff).mp O.2).1
  have hpos : 0 < O.1.card := by rw [hrot.card_eq]; omega
  let t : UnitAddCircle := circleFinsetSorted O.1 ⟨0, hpos⟩
  have ht_mem : t ∈ O.1 := circleFinsetSorted_mem O.1 ⟨0, hpos⟩
  have ht_per : (circleMulMap d)^[q] t = t := hrot.iterate_q_eq_self ht_mem
  let a : ZMod q → Fin d := (periodicPtsEquivPeriodicTuple d q hd ⟨t, ht_per⟩).1
  have hta : periodicTuple d q a = t :=
    periodicTuple_periodicPtsEquivPeriodicTuple d q hd ⟨t, ht_per⟩
  have hO_eq : circleMulOrbitFinset d q (periodicTuple d q a) = O.1 := by
    rw [hta]
    obtain ⟨-, s, hs, hs_orb⟩ := (isRotationalOrbitWith_iff).mp O.2
    have ht_in : t ∈ circleMulOrbitSet d s := by rw [← hs_orb]; exact Finset.mem_coe.mpr ht_mem
    have hset : circleMulOrbitSet d t = (O.1 : Set UnitAddCircle) := by
      rw [hs_orb]
      exact circleMulOrbitSet_eq_of_mem_of_iterate_eq (by omega) (hrot.iterate_q_eq_self hs) ht_in
    exact Finset.coe_injective (by
      rw [coe_circleMulOrbitFinset_eq_circleMulOrbitSet ht_per, hset])
  have hleast : ∀ x ∈ circleMulOrbitFinset d q (periodicTuple d q a),
      unitCircleRep (periodicTuple d q a) ≤ unitCircleRep x := by
    intro x hx
    rw [hta]
    exact circleFinsetSorted_zero_le hpos (hO_eq ▸ hx)
  have hcor := (corollary_3_1_single_orbit_iff hd hp hpq_lt hpq a).mp ⟨hO_eq.symm ▸ O.2, hleast⟩
  have hjump : a (((⟨q - p - 1, by omega⟩ : Fin q).val : ZMod q) * (p : ZMod q)⁻¹) <
      a (((⟨q - p - 1 + 1, by omega⟩ : Fin q).val : ZMod q) * (p : ZMod q)⁻¹) := by
    dsimp only
    rw [show q - p - 1 + 1 = q - p by omega,
      zmod_sub_sub_one_natCast_mul_inv' hpq_lt, zmod_sub_natCast_mul_inv' hpq_lt.le]
    exact hcor.2
  rSequenceJumpEquiv d q (by omega) ⟨q - p - 1, by omega⟩ (by dsimp only; omega)
    ⟨⟨fun k : Fin q ↦ a ((k.val : ZMod q) * (p : ZMod q)⁻¹), hcor.1⟩, hjump⟩

/-- Bijection between $\sigma_d$-rotational orbits with rotation number `p / q` (in lowest terms)
and representative sequences `RSequence (d - 1) q` (Definition 3.1, Eq. `\label{rep}`). -/
noncomputable def rotationalOrbitEquivRepSeq (d p q : ℕ)
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) :
    { O : Finset UnitAddCircle // IsRotationalOrbitWith d p q O } ≃ RSequence (d - 1) q where
  toFun := repSeqOfOrbit d p q hd hp hpq_lt hpq
  invFun b := ⟨orbitOfRepSeq d p q hd hp hpq_lt b,
    (isRotationalOrbitWith_orbitOfRepSeq hd hp hpq_lt hpq b).1⟩
  left_inv O := by
    refine Subtype.ext ?_
    have hne : NeZero q := ⟨by omega⟩
    have hrot : IsRotationalWith d p q O.1 := ((isRotationalOrbitWith_iff).mp O.2).1
    have hpos : 0 < O.1.card := by rw [hrot.card_eq]; omega
    let t : UnitAddCircle := circleFinsetSorted O.1 ⟨0, hpos⟩
    have ht_mem : t ∈ O.1 := circleFinsetSorted_mem O.1 ⟨0, hpos⟩
    have ht_per : (circleMulMap d)^[q] t = t := hrot.iterate_q_eq_self ht_mem
    let a : ZMod q → Fin d := (periodicPtsEquivPeriodicTuple d q hd ⟨t, ht_per⟩).1
    have hta : periodicTuple d q a = t :=
      periodicTuple_periodicPtsEquivPeriodicTuple d q hd ⟨t, ht_per⟩
    have hO_eq : circleMulOrbitFinset d q (periodicTuple d q a) = O.1 := by
      rw [hta]
      obtain ⟨-, s, hs, hs_orb⟩ := (isRotationalOrbitWith_iff).mp O.2
      have ht_in : t ∈ circleMulOrbitSet d s := by rw [← hs_orb]; exact Finset.mem_coe.mpr ht_mem
      have hset : circleMulOrbitSet d t = (O.1 : Set UnitAddCircle) := by
        rw [hs_orb]
        exact circleMulOrbitSet_eq_of_mem_of_iterate_eq (by omega) (hrot.iterate_q_eq_self hs) ht_in
      exact Finset.coe_injective (by
        rw [coe_circleMulOrbitFinset_eq_circleMulOrbitSet ht_per, hset])
    have ha_eq : repSeqToTuple d p q hd hp hpq_lt (repSeqOfOrbit d p q hd hp hpq_lt hpq O) = a := by
      funext r
      rw [repSeqToTuple_def]
      dsimp only [repSeqOfOrbit]
      rw [Equiv.symm_apply_apply]
      change a (((r * (p : ZMod q)).val : ZMod q) * (p : ZMod q)⁻¹) = a r
      rw [ZMod.natCast_zmod_val, mul_assoc, zmod_mul_inv_eq_one' hpq, mul_one]
    dsimp only
    rw [orbitOfRepSeq_def, ha_eq, hO_eq]
  right_inv b := by
    have hne : NeZero q := ⟨by omega⟩
    let O : { O : Finset UnitAddCircle // IsRotationalOrbitWith d p q O } :=
      ⟨orbitOfRepSeq d p q hd hp hpq_lt b,
        (isRotationalOrbitWith_orbitOfRepSeq hd hp hpq_lt hpq b).1⟩
    have hrot : IsRotationalWith d p q O.1 := ((isRotationalOrbitWith_iff).mp O.2).1
    have hpos : 0 < O.1.card := by rw [hrot.card_eq]; omega
    let t : UnitAddCircle := circleFinsetSorted O.1 ⟨0, hpos⟩
    have ht_mem : t ∈ O.1 := circleFinsetSorted_mem O.1 ⟨0, hpos⟩
    have ht_per : (circleMulMap d)^[q] t = t := hrot.iterate_q_eq_self ht_mem
    have ht_eq : t = periodicTuple d q (repSeqToTuple d p q hd hp hpq_lt b) := by
      have h1 : unitCircleRep (periodicTuple d q (repSeqToTuple d p q hd hp hpq_lt b)) ≤
          unitCircleRep t :=
        (isRotationalOrbitWith_orbitOfRepSeq hd hp hpq_lt hpq b).2 t ht_mem
      have h2 : unitCircleRep t ≤
          unitCircleRep (periodicTuple d q (repSeqToTuple d p q hd hp hpq_lt b)) :=
        circleFinsetSorted_zero_le hpos ((mem_circleMulOrbitFinset_iff).mpr ⟨0, by omega, rfl⟩)
      exact unitCircleRep_injective (le_antisymm h2 h1)
    have ha_eq : (periodicPtsEquivPeriodicTuple d q hd ⟨t, ht_per⟩).1 =
        repSeqToTuple d p q hd hp hpq_lt b := by
      apply periodicTuple_injOn d q hd
      · exact (periodicPtsEquivPeriodicTuple d q hd ⟨t, ht_per⟩).2
      · exact exists_digit_lt_repSeqToTuple hd hp hpq_lt hpq b
      · exact (periodicTuple_periodicPtsEquivPeriodicTuple d q hd ⟨t, ht_per⟩).trans ht_eq
    refine DFunLike.ext _ _ fun k ↦ Fin.ext ?_
    change (repSeqOfOrbit d p q hd hp hpq_lt hpq O k).val = (b k).val
    dsimp only [repSeqOfOrbit]
    rw [rSequenceJumpEquiv_apply_val]
    have ha_val : ((periodicPtsEquivPeriodicTuple d q hd ⟨t, ht_per⟩).1
        ((k.val : ZMod q) * (p : ZMod q)⁻¹) : ℕ) =
        if k.val ≤ q - p - 1 then (b k).val else (b k).val + 1 := by
      rw [ha_eq]
      exact repSeqToTuple_mul_inv_val hd hp hpq_lt hpq b k
    change (if k ≤ ⟨q - p - 1, by omega⟩ then
        ((periodicPtsEquivPeriodicTuple d q hd ⟨t, ht_per⟩).1
          ((k.val : ZMod q) * (p : ZMod q)⁻¹) : ℕ)
      else
        ((periodicPtsEquivPeriodicTuple d q hd ⟨t, ht_per⟩).1
          ((k.val : ZMod q) * (p : ZMod q)⁻¹) : ℕ) - 1) = (b k).val
    rw [ha_val]
    by_cases hk : k.val ≤ q - p - 1 <;> simp [Fin.le_iff_val_le_val, hk]

/-- Underlying `Finset` of `(rotationalOrbitEquivRepSeq ...).symm b` is `orbitOfRepSeq`. -/
@[simp, grind =]
theorem rotationalOrbitEquivRepSeq_symm_coe {d p q : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q)
    (b : RSequence (d - 1) q) :
    ((rotationalOrbitEquivRepSeq d p q hd hp hpq_lt hpq).symm b).1 =
      orbitOfRepSeq d p q hd hp hpq_lt b := by
  rfl

end RepresentativeSequences

/-! ### Interlacing of representative sequences and Corollary 3.2 -/

section Interlacing

/-- Interlace `n` representative sequences `s : Fin n → RSequence r q` into a single length-`n * q`
sequence $b_0^{(1)}, \dots, b_0^{(n)}, b_1^{(1)}, \dots, b_{q-1}^{(n)}$. -/
def interlaceRepSeq {r q n : ℕ} (s : Fin n → RSequence r q) : Fin (n * q) → Fin r :=
  fun m ↦
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, zero_mul] at m
      exact Fin.elim0 m
    s ⟨m.val % n, Nat.mod_lt _ hn⟩ ⟨m.val / n, Nat.div_lt_of_lt_mul m.isLt⟩

/-- Definitional equality for `interlaceRepSeq`. -/
lemma interlaceRepSeq_def {r q n : ℕ} (s : Fin n → RSequence r q) (m : Fin (n * q)) :
    interlaceRepSeq s m =
      s ⟨m.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by
          rw [h, zero_mul] at m; exact Fin.elim0 m)⟩
        ⟨m.val / n, Nat.div_lt_of_lt_mul m.isLt⟩ := by
  rfl

/-- Evaluation of `interlaceRepSeq` at block `k : Fin q` and row `i : Fin n`. -/
@[simp, grind =]
theorem interlaceRepSeq_mk {r q n : ℕ} (s : Fin n → RSequence r q) (k : Fin q) (i : Fin n) :
    interlaceRepSeq s ⟨k.val * n + i.val, block_row_lt_mul k i⟩ = s i k := by
  have hn : 0 < n := i.pos
  rw [interlaceRepSeq_def]
  have hmod : (k.val * n + i.val) % n = i.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hdiv : (k.val * n + i.val) / n = k.val := by
    rw [mul_comm k.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
  simp only [hmod, hdiv, Fin.eta]

/-- A family `s : Fin n → RSequence r q` is interlaced in its given order when
`interlaceRepSeq s` is nondecreasing. -/
def IsInterlacedOrder {r q n : ℕ} (s : Fin n → RSequence r q) : Prop :=
  Monotone (interlaceRepSeq s)

/-- Definitional equality for `IsInterlacedOrder`. -/
lemma isInterlacedOrder_def {r q n : ℕ} (s : Fin n → RSequence r q) :
    IsInterlacedOrder s = Monotone (interlaceRepSeq s) := by
  rfl

/-- Characterization of `IsInterlacedOrder` as monotonicity of `interlaceRepSeq`. -/
@[simp, grind =]
lemma isInterlacedOrder_iff_monotone {r q n : ℕ} (s : Fin n → RSequence r q) :
    IsInterlacedOrder s ↔ Monotone (interlaceRepSeq s) :=
  Iff.rfl

/-- A family `s : Fin n → RSequence r q` can be interlaced if some permutation of `Fin n` puts
it in interlaced order (Definition 3.1, lines 186–190). -/
def CanBeInterlaced {r q n : ℕ} (s : Fin n → RSequence r q) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), IsInterlacedOrder (s ∘ σ)

/-- Definitional equality for `CanBeInterlaced`. -/
lemma canBeInterlaced_def {r q n : ℕ} (s : Fin n → RSequence r q) :
    CanBeInterlaced s = ∃ σ : Equiv.Perm (Fin n), IsInterlacedOrder (s ∘ σ) := by
  rfl

/-- Characterization of `CanBeInterlaced`. -/
@[simp, grind =]
lemma canBeInterlaced_iff {r q n : ℕ} (s : Fin n → RSequence r q) :
    CanBeInterlaced s ↔ ∃ σ : Equiv.Perm (Fin n), IsInterlacedOrder (s ∘ σ) :=
  Iff.rfl

/-- Characterization of `IsInterlacedOrder s` (for `1 ≤ n`): `s` is monotone in the pointwise order
on `RSequence r q` and satisfies the wrap-around bound `s (n - 1) k ≤ s 0 (k + 1)` for all
`k + 1 < q`. -/
theorem isInterlacedOrder_iff {r q n : ℕ} (hn : 1 ≤ n) (s : Fin n → RSequence r q) :
    IsInterlacedOrder s ↔
      Monotone s ∧
        ∀ k : Fin q, (hk : k.val + 1 < q) →
          s ⟨n - 1, by omega⟩ k ≤ s ⟨0, hn⟩ ⟨k.val + 1, hk⟩ := by
  constructor
  · intro h
    refine ⟨fun i j hij k ↦ ?_, fun k hk ↦ ?_⟩
    · have hstep := h (show (⟨k.val * n + i.val, block_row_lt_mul k i⟩ : Fin (n * q)) ≤
        ⟨k.val * n + j.val, block_row_lt_mul k j⟩ from
          Fin.mk_le_mk.mpr (Nat.add_le_add_left (Fin.le_iff_val_le_val.mp hij) _))
      simpa only [interlaceRepSeq_mk] using hstep
    · let i_last : Fin n := ⟨n - 1, by omega⟩
      let i_first : Fin n := ⟨0, hn⟩
      let k' : Fin q := ⟨k.val + 1, hk⟩
      have hidx : k.val * n + i_last.val ≤ k'.val * n + i_first.val := by
        dsimp only [i_last, i_first, k']; rw [add_mul, one_mul]; omega
      have hstep := h (show (⟨k.val * n + i_last.val, block_row_lt_mul k i_last⟩ : Fin (n * q)) ≤
        ⟨k'.val * n + i_first.val, block_row_lt_mul k' i_first⟩ from Fin.mk_le_mk.mpr hidx)
      simpa only [interlaceRepSeq_mk] using hstep
  · rintro ⟨hmono, hwrap⟩ m₁ m₂ hm
    let k₁ : Fin q := ⟨m₁.val / n, Nat.div_lt_of_lt_mul m₁.isLt⟩
    let i₁ : Fin n := ⟨m₁.val % n, Nat.mod_lt _ hn⟩
    let k₂ : Fin q := ⟨m₂.val / n, Nat.div_lt_of_lt_mul m₂.isLt⟩
    let i₂ : Fin n := ⟨m₂.val % n, Nat.mod_lt _ hn⟩
    have hm₁ : (⟨k₁.val * n + i₁.val, block_row_lt_mul k₁ i₁⟩ : Fin (n * q)) = m₁ :=
      Fin.ext (by dsimp only [k₁, i₁]; rw [mul_comm]; exact Nat.div_add_mod m₁.val n)
    have hm₂ : (⟨k₂.val * n + i₂.val, block_row_lt_mul k₂ i₂⟩ : Fin (n * q)) = m₂ :=
      Fin.ext (by dsimp only [k₂, i₂]; rw [mul_comm]; exact Nat.div_add_mod m₂.val n)
    rw [← hm₁, ← hm₂, interlaceRepSeq_mk, interlaceRepSeq_mk]
    have hk_le : k₁.val ≤ k₂.val := Nat.div_le_div_right hm
    rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
    · have hi_le : i₁ ≤ i₂ := by
        have h1 : k₁.val * n + i₁.val = m₁.val := congrArg Fin.val hm₁
        have h2 : k₂.val * n + i₂.val = m₂.val := congrArg Fin.val hm₂
        have hm_val : m₁.val ≤ m₂.val := hm
        rw [hk_eq] at h1
        exact Fin.le_iff_val_le_val.mpr (by omega)
      have hk_fin : k₁ = k₂ := Fin.ext hk_eq
      rw [hk_fin]
      exact hmono hi_le k₂
    · have hk1_lt : k₁.val + 1 < q := lt_of_le_of_lt hk_lt k₂.isLt
      have hi1_le : i₁ ≤ ⟨n - 1, by omega⟩ :=
        Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i₁.isLt)
      calc s i₁ k₁
          ≤ s ⟨n - 1, by omega⟩ k₁ := hmono hi1_le k₁
        _ ≤ s ⟨0, hn⟩ ⟨k₁.val + 1, hk1_lt⟩ := hwrap k₁ hk1_lt
        _ ≤ s i₂ ⟨k₁.val + 1, hk1_lt⟩ := hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) _
        _ ≤ s i₂ k₂ := (s i₂).monotone (Fin.le_iff_val_le_val.mpr hk_lt)

/-- Equivalence between `IsInterlacedOrder s` on representative sequences and the $d$-sequence +
strict-jump condition of Theorem 3.1 on the corresponding `repSeqToTuple` tuples. -/
theorem isInterlacedOrder_iff_interlacedTupleSeq {d p q n : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hn : 1 ≤ n)
    (s : Fin n → RSequence (d - 1) q) :
    IsInterlacedOrder s ↔
      (Monotone (interlacedTupleSeq d p q n (fun i ↦ repSeqToTuple d p q hd hp hpq_lt (s i))) ∧
        repSeqToTuple d p q hd hp hpq_lt (s ⟨n - 1, by omega⟩)
            (-(((p : ZMod q) + 1) * (p : ZMod q)⁻¹)) <
          repSeqToTuple d p q hd hp hpq_lt (s ⟨0, hn⟩)
            (-((p : ZMod q) * (p : ZMod q)⁻¹))) := by
  have hne : NeZero q := ⟨by omega⟩
  rw [isInterlacedOrder_iff hn]
  constructor
  · rintro ⟨hmono, hwrap⟩
    refine ⟨fun m₁ m₂ hm ↦ ?_, ?_⟩
    · let k₁ : Fin q := ⟨m₁.val / n, Nat.div_lt_of_lt_mul m₁.isLt⟩
      let i₁ : Fin n := ⟨m₁.val % n, Nat.mod_lt _ hn⟩
      let k₂ : Fin q := ⟨m₂.val / n, Nat.div_lt_of_lt_mul m₂.isLt⟩
      let i₂ : Fin n := ⟨m₂.val % n, Nat.mod_lt _ hn⟩
      have hm₁ : (⟨k₁.val * n + i₁.val, block_row_lt_mul k₁ i₁⟩ : Fin (n * q)) = m₁ :=
        Fin.ext (by dsimp only [k₁, i₁]; rw [mul_comm]; exact Nat.div_add_mod m₁.val n)
      have hm₂ : (⟨k₂.val * n + i₂.val, block_row_lt_mul k₂ i₂⟩ : Fin (n * q)) = m₂ :=
        Fin.ext (by dsimp only [k₂, i₂]; rw [mul_comm]; exact Nat.div_add_mod m₂.val n)
      rw [← hm₁, ← hm₂, interlacedTupleSeq_mk, interlacedTupleSeq_mk, Fin.le_iff_val_le_val,
        repSeqToTuple_mul_inv_val hd hp hpq_lt hpq, repSeqToTuple_mul_inv_val hd hp hpq_lt hpq]
      have hle_b : (s i₁ k₁).val ≤ (s i₂ k₂).val := by
        have hI := (isInterlacedOrder_iff hn s).mpr ⟨hmono, hwrap⟩ hm
        rw [← hm₁, ← hm₂, interlaceRepSeq_mk, interlaceRepSeq_mk] at hI
        exact hI
      have hk_le : k₁.val ≤ k₂.val := Nat.div_le_div_right hm
      split_ifs <;> omega
    · rw [← zmod_sub_sub_one_natCast_mul_inv' hpq_lt, ← zmod_sub_natCast_mul_inv' hpq_lt.le,
        Fin.lt_def]
      have h1 := repSeqToTuple_mul_inv_val hd hp hpq_lt hpq (s ⟨n - 1, by omega⟩)
        ⟨q - p - 1, by omega⟩
      have h2 := repSeqToTuple_mul_inv_val hd hp hpq_lt hpq (s ⟨0, hn⟩) ⟨q - p, by omega⟩
      dsimp only at h1 h2
      rw [h1, h2]
      have hw : (s ⟨n - 1, by omega⟩ ⟨q - p - 1, by omega⟩).val ≤
          (s ⟨0, hn⟩ ⟨q - p, by omega⟩).val := by
        have hstep := hwrap ⟨q - p - 1, by omega⟩ (by dsimp only; omega)
        simpa only [show q - p - 1 + 1 = q - p by omega] using Fin.le_iff_val_le_val.mp hstep
      simp only [le_refl, ↓reduceIte, show ¬ (q - p ≤ q - p - 1) by omega]
      omega
  · rintro ⟨hmono_t, hjump⟩
    refine ⟨fun i j hij k ↦ ?_, fun k hk ↦ ?_⟩
    · have hstep := hmono_t (show (⟨k.val * n + i.val, block_row_lt_mul k i⟩ : Fin (n * q)) ≤
        ⟨k.val * n + j.val, block_row_lt_mul k j⟩ from
          Fin.mk_le_mk.mpr (Nat.add_le_add_left (Fin.le_iff_val_le_val.mp hij) _))
      rw [interlacedTupleSeq_mk, interlacedTupleSeq_mk, Fin.le_iff_val_le_val,
        repSeqToTuple_mul_inv_val hd hp hpq_lt hpq, repSeqToTuple_mul_inv_val hd hp hpq_lt hpq]
        at hstep
      exact Fin.le_iff_val_le_val.mpr (by split_ifs at hstep <;> omega)
    · by_cases hk_jump : k.val = q - p - 1
      · rw [← zmod_sub_sub_one_natCast_mul_inv' hpq_lt, ← zmod_sub_natCast_mul_inv' hpq_lt.le,
          Fin.lt_def] at hjump
        have h1 := repSeqToTuple_mul_inv_val hd hp hpq_lt hpq (s ⟨n - 1, by omega⟩)
          ⟨q - p - 1, by omega⟩
        have h2 := repSeqToTuple_mul_inv_val hd hp hpq_lt hpq (s ⟨0, hn⟩) ⟨q - p, by omega⟩
        dsimp only at h1 h2
        rw [h1, h2] at hjump
        simp only [le_refl, ↓reduceIte, show ¬ (q - p ≤ q - p - 1) by omega] at hjump
        have hle_nat : (s ⟨n - 1, by omega⟩ ⟨q - p - 1, by omega⟩).val ≤
            (s ⟨0, hn⟩ ⟨q - p, by omega⟩).val := by omega
        have hk2 : (⟨k.val + 1, hk⟩ : Fin q) = ⟨q - p, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hk1 : k = ⟨q - p - 1, by omega⟩ := Fin.ext hk_jump
        have hs_eq : (s ⟨n - 1, by omega⟩) k = (s ⟨n - 1, by omega⟩) ⟨q - p - 1, by omega⟩ :=
          congrArg (s ⟨n - 1, by omega⟩) hk1
        rw [hk2, hs_eq]
        exact Fin.le_iff_val_le_val.mpr hle_nat
      · let i_last : Fin n := ⟨n - 1, by omega⟩
        let i_first : Fin n := ⟨0, hn⟩
        let k' : Fin q := ⟨k.val + 1, hk⟩
        have hidx : k.val * n + i_last.val ≤ k'.val * n + i_first.val := by
          dsimp only [i_last, i_first, k']; rw [add_mul, one_mul]; omega
        have hstep := hmono_t (show (⟨k.val * n + i_last.val,
            block_row_lt_mul k i_last⟩ : Fin (n * q)) ≤
          ⟨k'.val * n + i_first.val, block_row_lt_mul k' i_first⟩ from
            Fin.mk_le_mk.mpr hidx)
        rw [interlacedTupleSeq_mk, interlacedTupleSeq_mk, Fin.le_iff_val_le_val,
          repSeqToTuple_mul_inv_val hd hp hpq_lt hpq, repSeqToTuple_mul_inv_val hd hp hpq_lt hpq]
          at hstep
        dsimp only [i_last, i_first, k'] at hstep ⊢
        exact Fin.le_iff_val_le_val.mpr (by split_ifs at hstep <;> omega)

/-- Strictly increasing interlaced chains of `k` representative sequences of length `q` over
`Fin r` (for `1 ≤ k`): strictly increasing `u : Fin k ↪o RSequence r q` satisfying the
wrap-around inequality `u (k - 1) j ≤ u 0 (j + 1)` for all `j + 1 < q`. -/
abbrev InterlacedStrictChain (r q k : ℕ) (hk : 1 ≤ k) : Type :=
  { u : Fin k ↪o RSequence r q //
    ∀ j : Fin q, (hj : j.val + 1 < q) →
      u ⟨k - 1, by omega⟩ j ≤ u ⟨0, hk⟩ ⟨j.val + 1, hj⟩ }

/-- Any `InterlacedStrictChain` is interlaced in its given order. -/
theorem InterlacedStrictChain.isInterlacedOrder {r q k : ℕ} {hk : 1 ≤ k}
    (u : InterlacedStrictChain r q k hk) : IsInterlacedOrder (fun i ↦ u.1 i) :=
  (isInterlacedOrder_iff hk _).mpr ⟨u.1.monotone, u.2⟩

/-- Canonical equivalence between `k`-orbit $\sigma_d$-rotational sets with lowest-terms rotation
number `p / q` (`IsRotationalWith d (k * p) (k * q) A`) and strictly increasing interlaced chains
`InterlacedStrictChain (d - 1) q k hk`. -/
noncomputable def rotationalSetEquivInterlacedStrictChain (d p q k : ℕ)
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hk : 1 ≤ k) :
    { A : Finset UnitAddCircle // IsRotationalWith d (k * p) (k * q) A } ≃
      InterlacedStrictChain (d - 1) q k hk := by
  have hne : NeZero q := ⟨by omega⟩
  have hgcd : Nat.gcd (k * p) (k * q) = k := by
    rw [Nat.gcd_mul_left, hpq.gcd_eq_one, mul_one]
  have hdiv_p : (k * p) / Nat.gcd (k * p) (k * q) = p := by
    rw [hgcd, Nat.mul_div_cancel_left p hk]
  have hdiv_q : (k * q) / Nat.gcd (k * p) (k * q) = q := by
    rw [hgcd, Nat.mul_div_cancel_left q hk]
  let e := rotationalOrbitEquivRepSeq d p q hd hp hpq_lt hpq
  let toFun : { A : Finset UnitAddCircle // IsRotationalWith d (k * p) (k * q) A } →
      InterlacedStrictChain (d - 1) q k hk := fun A ↦ by
    let sub : Fin k → { O : Finset UnitAddCircle // IsRotationalOrbitWith d p q O } := fun i ↦
      let r : Fin (Nat.gcd (k * p) (k * q)) := ⟨i.val, lt_of_lt_of_eq i.isLt hgcd.symm⟩
      ⟨rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq r, by
        simpa only [hdiv_p, hdiv_q] using (isRotationalOrbitWith_rotationalSuborbit A.2 r).1⟩
    let s : Fin k → RSequence (d - 1) q := fun i ↦ e (sub i)
    let a : Fin k → ZMod q → Fin d := fun i ↦ repSeqToTuple d p q hd hp hpq_lt (s i)
    have hsub_eq : ∀ i : Fin k,
        circleMulOrbitFinset d q (periodicTuple d q (a i)) = (sub i).1 := fun i ↦ by
      have hsymm := e.left_inv (sub i)
      exact congrArg Subtype.val hsymm
    have hcard : ∀ i : Fin k, (circleMulOrbitFinset d q (periodicTuple d q (a i))).card = q := by
      intro i
      rw [hsub_eq i]
      exact ((isRotationalOrbitWith_iff).mp (sub i).2).1.card_eq
    have hhead : ∀ i : Fin k, periodicTuple d q (a i) =
        circleFinsetSorted A.1 ⟨i.val, lt_of_lt_of_eq (lt_of_lt_of_le i.isLt
          (Nat.le_mul_of_pos_right k (by omega))) A.2.card_eq.symm⟩ := by
      intro i
      let r : Fin (Nat.gcd (k * p) (k * q)) := ⟨i.val, lt_of_lt_of_eq i.isLt hgcd.symm⟩
      have hleast1 : ∀ x ∈ (sub i).1,
          unitCircleRep (periodicTuple d q (a i)) ≤ unitCircleRep x := fun x hx ↦
        (isRotationalOrbitWith_orbitOfRepSeq hd hp hpq_lt hpq (s i)).2 x
          (by rw [orbitOfRepSeq_def, hsub_eq i]; exact hx)
      have h0_mem : circleFinsetSorted A.1 ⟨r.val, rotationalSuborbit_head_lt A.2 r⟩ ∈ (sub i).1 :=
        (mem_rotationalSuborbit_iff A.2.card_eq r).mpr
          ⟨⟨0, by rw [hdiv_q]; omega⟩, by simp⟩
      have ha_mem : periodicTuple d q (a i) ∈ (sub i).1 := by
        rw [← hsub_eq i]
        exact (mem_circleMulOrbitFinset_iff).mpr ⟨0, by omega, rfl⟩
      have hle1 : unitCircleRep (periodicTuple d q (a i)) ≤
          unitCircleRep (circleFinsetSorted A.1 ⟨r.val, rotationalSuborbit_head_lt A.2 r⟩) :=
        hleast1 _ h0_mem
      have hle2 : unitCircleRep (circleFinsetSorted A.1 ⟨r.val, rotationalSuborbit_head_lt A.2 r⟩) ≤
          unitCircleRep (periodicTuple d q (a i)) := by
        obtain ⟨j, hj⟩ := (mem_rotationalSuborbit_iff A.2.card_eq r).mp ha_mem
        rw [← hj]
        exact (unitCircleRep_circleFinsetSorted_strictMono A.1).monotone
          (Fin.mk_le_mk.mpr (Nat.le_add_left _ _))
      exact unitCircleRep_injective (le_antisymm hle1 hle2)
    have hmono_t : StrictMono (fun i : Fin k ↦ unitCircleRep (periodicTuple d q (a i))) := by
      intro i j hij
      dsimp only
      rw [hhead i, hhead j]
      exact unitCircleRep_circleFinsetSorted_strictMono A.1 (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hij))
    have hdist : Pairwise fun i j : Fin k ↦
        circleMulOrbitFinset d q (periodicTuple d q (a i)) ≠
          circleMulOrbitFinset d q (periodicTuple d q (a j)) := by
      intro i j hij
      rw [hsub_eq i, hsub_eq j]
      let ri : Fin (Nat.gcd (k * p) (k * q)) := ⟨i.val, lt_of_lt_of_eq i.isLt hgcd.symm⟩
      let rj : Fin (Nat.gcd (k * p) (k * q)) := ⟨j.val, lt_of_lt_of_eq j.isLt hgcd.symm⟩
      have hne_r : ri ≠ rj := fun h ↦
        hij (Fin.ext (congrArg (fun x : Fin (Nat.gcd (k * p) (k * q)) ↦ x.val) h))
      have hdisj := disjoint_rotationalSuborbit A.2.card_eq hne_r
      intro heq
      have hne_nonempty : (rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq ri).Nonempty := by
        rw [← Finset.card_pos, card_rotationalSuborbit, hdiv_q]
        omega
      obtain ⟨x, hx⟩ := hne_nonempty
      have hx2 : x ∈ rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq rj := by
        change (rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq ri) =
          (rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq rj) at heq
        exact heq ▸ hx
      exact Finset.disjoint_left.mp hdisj hx hx2
    have hbiUnion : (Finset.univ.biUnion fun i : Fin k ↦
        circleMulOrbitFinset d q (periodicTuple d q (a i))) = A.1 := by
      have hbi := biUnion_rotationalSuborbit_eq (p := k * p) (Nat.mul_pos hk (by omega)) A.2.card_eq
      rw [← hbi]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hsub_eq]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, lt_of_lt_of_eq i.isLt hgcd.symm⟩, hi⟩,
        fun ⟨r, hr⟩ ↦ ⟨⟨r.val, lt_of_lt_of_eq r.isLt hgcd⟩, hr⟩⟩
    have hleast : ∀ i : Fin k, ∀ x ∈ circleMulOrbitFinset d q (periodicTuple d q (a i)),
        unitCircleRep (periodicTuple d q (a i)) ≤ unitCircleRep x := fun i ↦
      (isRotationalOrbitWith_orbitOfRepSeq hd hp hpq_lt hpq (s i)).2
    have hthm := (theorem_3_1_interlaced_orbits_iff hd hp hpq_lt hpq hk a hcard hmono_t hdist).mp
      ⟨hleast, hbiUnion.symm ▸ A.2⟩
    have hI := (isInterlacedOrder_iff_interlacedTupleSeq hd hp hpq_lt hpq hk s).mpr hthm
    have ⟨hs_mono, hs_wrap⟩ := (isInterlacedOrder_iff hk s).mp hI
    have hs_inj : Function.Injective s := fun i j hij ↦ by
      by_contra hne_ij
      have hsub_ij : sub i = sub j := e.injective hij
      exact hdist hne_ij (by rw [hsub_eq i, hsub_eq j, hsub_ij])
    have hs_strict : StrictMono s := hs_mono.strictMono_of_injective hs_inj
    exact ⟨OrderEmbedding.ofStrictMono s hs_strict, hs_wrap⟩
  let invFun : InterlacedStrictChain (d - 1) q k hk →
      { A : Finset UnitAddCircle // IsRotationalWith d (k * p) (k * q) A } := fun u ↦
    ⟨Finset.univ.biUnion fun i : Fin k ↦ orbitOfRepSeq d p q hd hp hpq_lt (u.1 i), by
      let a : Fin k → ZMod q → Fin d := fun i ↦ repSeqToTuple d p q hd hp hpq_lt (u.1 i)
      have hinj : Function.Injective a :=
        (repSeqToTuple_injective hd hp hpq_lt hpq).comp u.1.injective
      have hthm := (isInterlacedOrder_iff_interlacedTupleSeq hd hp hpq_lt hpq hk (fun i ↦ u.1 i)).mp
        u.isInterlacedOrder
      obtain ⟨-, -, -, -, hrot⟩ :=
        theorem_3_1_converse_core hd hp hpq_lt hpq hk a hinj hthm.1 hthm.2
      exact hrot⟩
  refine ⟨toFun, invFun, fun A ↦ Subtype.ext ?_,
    fun u ↦ Subtype.ext (DFunLike.ext _ _ fun i ↦ ?_)⟩
  · dsimp only [toFun, invFun]
    have hbi := biUnion_rotationalSuborbit_eq (p := k * p) (Nat.mul_pos hk (by omega)) A.2.card_eq
    refine Eq.trans ?_ hbi
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      let r : Fin (Nat.gcd (k * p) (k * q)) := ⟨i.val, lt_of_lt_of_eq i.isLt hgcd.symm⟩
      refine ⟨r, ?_⟩
      have hsymm : orbitOfRepSeq d p q hd hp hpq_lt
          (e ⟨rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq r, by
            simpa only [hdiv_p, hdiv_q] using (isRotationalOrbitWith_rotationalSuborbit A.2 r).1⟩) =
          rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq r :=
        congrArg Subtype.val (e.left_inv _)
      exact hsymm ▸ hi
    · rintro ⟨r, hr⟩
      let i : Fin k := ⟨r.val, lt_of_lt_of_eq r.isLt hgcd⟩
      refine ⟨i, ?_⟩
      have hsymm : orbitOfRepSeq d p q hd hp hpq_lt
          (e ⟨rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq r, by
            simpa only [hdiv_p, hdiv_q] using (isRotationalOrbitWith_rotationalSuborbit A.2 r).1⟩) =
          rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq r :=
        congrArg Subtype.val (e.left_inv _)
      exact hsymm.symm ▸ hr
  · let A := invFun u
    let r : Fin (Nat.gcd (k * p) (k * q)) := ⟨i.val, lt_of_lt_of_eq i.isLt hgcd.symm⟩
    have hsub_eq_orb : rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq r =
        orbitOfRepSeq d p q hd hp hpq_lt (u.1 i) := by
      let a : Fin k → ZMod q → Fin d := fun j ↦ repSeqToTuple d p q hd hp hpq_lt (u.1 j)
      have hinj : Function.Injective a :=
        (repSeqToTuple_injective hd hp hpq_lt hpq).comp u.1.injective
      have hthm := (isInterlacedOrder_iff_interlacedTupleSeq hd hp hpq_lt hpq hk
        (fun j ↦ u.1 j)).mp u.isInterlacedOrder
      obtain ⟨-, hmono_t, -, hleast, -⟩ :=
        theorem_3_1_converse_core hd hp hpq_lt hpq hk a hinj hthm.1 hthm.2
      -- Match each `orbitOfRepSeq (u.1 j)` with a unique `rotationalSuborbit A r_j`
      have hmatch : ∀ j : Fin k, ∃ rj : Fin (Nat.gcd (k * p) (k * q)),
          orbitOfRepSeq d p q hd hp hpq_lt (u.1 j) =
            rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq rj ∧
          periodicTuple d q (a j) =
            circleFinsetSorted A.1 ⟨rj.val, rotationalSuborbit_head_lt A.2 rj⟩ := by
        intro j
        have ht_mem : periodicTuple d q (a j) ∈ A.1 :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            (mem_circleMulOrbitFinset_iff).mpr ⟨0, by omega, rfl⟩⟩
        have hbi := biUnion_rotationalSuborbit_eq (p := k * p) (Nat.mul_pos hk (by omega))
          A.2.card_eq
        rw [← hbi, Finset.mem_biUnion] at ht_mem
        obtain ⟨rj, -, ht_in_rj⟩ := ht_mem
        have hsub_orb := coe_rotationalSuborbit_eq_circleMulOrbitSet A.2 rj
        have ht_in_set : periodicTuple d q (a j) ∈ circleMulOrbitSet d
            (circleFinsetSorted A.1 ⟨rj.val, rotationalSuborbit_head_lt A.2 rj⟩) := by
          rw [← hsub_orb]; exact Finset.mem_coe.mpr ht_in_rj
        have hhead_per := A.2.iterate_q_eq_self
          (circleFinsetSorted_mem A.1 ⟨rj.val, rotationalSuborbit_head_lt A.2 rj⟩)
        have hset_eq : circleMulOrbitSet d (periodicTuple d q (a j)) =
            (rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq rj : Set UnitAddCircle) := by
          rw [hsub_orb]
          exact circleMulOrbitSet_eq_of_mem_of_iterate_eq (Nat.mul_pos hk (by omega))
            hhead_per ht_in_set
        have hfin_eq : orbitOfRepSeq d p q hd hp hpq_lt (u.1 j) =
            rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq rj :=
          Finset.coe_injective (by
            rw [orbitOfRepSeq_def, coe_circleMulOrbitFinset_eq_circleMulOrbitSet
              (iterate_q_circleMulMap_periodicTuple hd (a j)), hset_eq])
        have hhead_mem : circleFinsetSorted A.1 ⟨rj.val, rotationalSuborbit_head_lt A.2 rj⟩ ∈
            rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq rj :=
          (mem_rotationalSuborbit_iff A.2.card_eq rj).mpr ⟨⟨0, by rw [hdiv_q]; omega⟩, by simp⟩
        have hle1 : unitCircleRep (periodicTuple d q (a j)) ≤
            unitCircleRep (circleFinsetSorted A.1 ⟨rj.val, rotationalSuborbit_head_lt A.2 rj⟩) :=
          hleast j _ (by rw [← orbitOfRepSeq_def, hfin_eq]; exact hhead_mem)
        have hle2 :
            unitCircleRep (circleFinsetSorted A.1 ⟨rj.val, rotationalSuborbit_head_lt A.2 rj⟩) ≤
              unitCircleRep (periodicTuple d q (a j)) := by
          obtain ⟨m, hm⟩ := (mem_rotationalSuborbit_iff A.2.card_eq rj).mp ht_in_rj
          rw [← hm]
          exact (unitCircleRep_circleFinsetSorted_strictMono A.1).monotone
            (Fin.mk_le_mk.mpr (Nat.le_add_left _ _))
        exact ⟨rj, hfin_eq, unitCircleRep_injective (le_antisymm hle1 hle2)⟩
      choose rj hrj_eq hrj_head using hmatch
      let g : Fin k → Fin k := fun j ↦ ⟨(rj j).val, lt_of_lt_of_eq (rj j).isLt hgcd⟩
      have hg_mono : StrictMono g := by
        intro j₁ j₂ hj
        have hlt : unitCircleRep (circleFinsetSorted A.1 ⟨(rj j₁).val,
              rotationalSuborbit_head_lt A.2 (rj j₁)⟩) <
            unitCircleRep (circleFinsetSorted A.1 ⟨(rj j₂).val,
              rotationalSuborbit_head_lt A.2 (rj j₂)⟩) := by
          rw [← hrj_head j₁, ← hrj_head j₂]
          exact hmono_t hj
        exact Fin.mk_lt_mk.mpr ((unitCircleRep_circleFinsetSorted_strictMono A.1).lt_iff_lt.mp hlt)
      have hge : ∀ m : ℕ, ∀ hm : m < k, m ≤ (g ⟨m, hm⟩).val := by
        intro m
        induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m ih =>
          intro hm
          have hlt : (g ⟨m, Nat.lt_of_succ_lt hm⟩).val < (g ⟨m + 1, hm⟩).val :=
            hg_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
          have hm_le := ih (Nat.lt_of_succ_lt hm)
          omega
      have hle_g : ∀ step : ℕ, ∀ (j : Fin k), k - 1 - j.val = step → (g j).val ≤ j.val := by
        intro step
        induction step with
        | zero =>
          intro j hj
          have h1 : j.val = k - 1 := by omega
          have h2 : (g j).val < k := (g j).isLt
          omega
        | succ step ih =>
          intro j hj
          have hj1 : j.val + 1 < k := by omega
          have hlt : (g j).val < (g ⟨j.val + 1, hj1⟩).val :=
            hg_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
          have hnext : (g ⟨j.val + 1, hj1⟩).val ≤ j.val + 1 :=
            ih ⟨j.val + 1, hj1⟩ (by dsimp only; omega)
          omega
      have hrj_i : rj i = r :=
        Fin.ext (le_antisymm (hle_g (k - 1 - i.val) i rfl) (hge i.val i.isLt))
      rw [← hrj_i]
      exact (hrj_eq i).symm
    have hsub_val : (⟨rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq r, by
        simpa only [hdiv_p, hdiv_q] using (isRotationalOrbitWith_rotationalSuborbit A.2 r).1⟩ :
        { O : Finset UnitAddCircle // IsRotationalOrbitWith d p q O }) =
        e.symm (u.1 i) :=
      Subtype.ext hsub_eq_orb
    change e ⟨rotationalSuborbit (k * p) (k * q) A.1 A.2.card_eq r, _⟩ = u.1 i
    rw [hsub_val, e.apply_symm_apply]

/-- Underlying `Finset` of `(rotationalSetEquivInterlacedStrictChain ...).symm u` is the union of
the orbits `orbitOfRepSeq ... (u.1 i)`. -/
@[simp, grind =]
theorem rotationalSetEquivInterlacedStrictChain_symm_coe {d p q k : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hk : 1 ≤ k)
    (u : InterlacedStrictChain (d - 1) q k hk) :
    ((rotationalSetEquivInterlacedStrictChain d p q k hd hp hpq_lt hpq hk).symm u).1 =
      Finset.univ.biUnion fun i : Fin k ↦ orbitOfRepSeq d p q hd hp hpq_lt (u.1 i) := by
  rfl

/-- Corollary 3.2 (pairwise-distinct form, lines 192–197): for `n ≥ 1` pairwise distinct
$\sigma_d$-rotational orbits `O i` with lowest-terms rotation number `p / q`, their union is
$\sigma_d$-rotational with parameters `(n * p, n * q)` (rotation number `p / q`) if and only if
their representative sequences can be interlaced. -/
theorem corollary_3_2_union_rotational_iff {d p q n : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hn : 1 ≤ n)
    (O : Fin n → { O : Finset UnitAddCircle // IsRotationalOrbitWith d p q O })
    (hinj : Function.Injective O) :
    IsRotationalWith d (n * p) (n * q) (Finset.univ.biUnion fun i : Fin n ↦ (O i).1) ↔
      CanBeInterlaced (fun i : Fin n ↦
        rotationalOrbitEquivRepSeq d p q hd hp hpq_lt hpq (O i)) := by
  let e := rotationalOrbitEquivRepSeq d p q hd hp hpq_lt hpq
  let s : Fin n → RSequence (d - 1) q := fun i ↦ e (O i)
  have hs_inj : Function.Injective s := e.injective.comp hinj
  constructor
  · intro hrot
    let u := rotationalSetEquivInterlacedStrictChain d p q n hd hp hpq_lt hpq hn ⟨_, hrot⟩
    -- Every `s i` occurs in the range of `u.1`, yielding a permutation `σ` with `s ∘ σ = u.1`
    have hrange_eq : Set.range (fun i : Fin n ↦ (O i).1) =
        Set.range (fun j : Fin n ↦ orbitOfRepSeq d p q hd hp hpq_lt (u.1 j)) := by
      have hbi : (Finset.univ.biUnion fun j : Fin n ↦ orbitOfRepSeq d p q hd hp hpq_lt (u.1 j)) =
          (Finset.univ.biUnion fun i : Fin n ↦ (O i).1) :=
        congrArg Subtype.val ((rotationalSetEquivInterlacedStrictChain d p q n hd hp hpq_lt hpq
          hn).left_inv ⟨_, hrot⟩)
      ext B
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        have hpos : 0 < (O i).1.card := by
          rw [((isRotationalOrbitWith_iff).mp (O i).2).1.card_eq]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hx_A : x ∈ Finset.univ.biUnion fun j : Fin n ↦
            orbitOfRepSeq d p q hd hp hpq_lt (u.1 j) := by
          rw [hbi]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
        obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx_A
        refine ⟨j, ?_⟩
        obtain ⟨hOi_rot, t₁, ht₁, hOi_orb⟩ := (isRotationalOrbitWith_iff).mp (O i).2
        obtain ⟨hOj_rot, t₂, ht₂, hOj_orb⟩ :=
          (isRotationalOrbitWith_iff).mp (isRotationalOrbitWith_orbitOfRepSeq hd hp hpq_lt hpq
            (u.1 j)).1
        have h1 : circleMulOrbitSet d x = ((O i).1 : Set UnitAddCircle) := by
          rw [hOi_orb]
          exact circleMulOrbitSet_eq_of_mem_of_iterate_eq (by omega)
            (hOi_rot.iterate_q_eq_self ht₁) (hOi_orb ▸ Finset.mem_coe.mpr hx)
        have h2 : circleMulOrbitSet d x =
            (orbitOfRepSeq d p q hd hp hpq_lt (u.1 j) : Set UnitAddCircle) := by
          rw [hOj_orb]
          exact circleMulOrbitSet_eq_of_mem_of_iterate_eq (by omega)
            (hOj_rot.iterate_q_eq_self ht₂) (hOj_orb ▸ Finset.mem_coe.mpr hxj)
        exact Finset.coe_injective (h2.symm.trans h1)
      · rintro ⟨j, rfl⟩
        have hpos : 0 < (orbitOfRepSeq d p q hd hp hpq_lt (u.1 j)).card := by
          rw [((isRotationalOrbitWith_iff).mp (isRotationalOrbitWith_orbitOfRepSeq hd hp hpq_lt
            hpq (u.1 j)).1).1.card_eq]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hx_A : x ∈ Finset.univ.biUnion fun i : Fin n ↦ (O i).1 := by
          rw [← hbi]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩
        obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx_A
        refine ⟨i, ?_⟩
        obtain ⟨hOi_rot, t₁, ht₁, hOi_orb⟩ := (isRotationalOrbitWith_iff).mp (O i).2
        obtain ⟨hOj_rot, t₂, ht₂, hOj_orb⟩ :=
          (isRotationalOrbitWith_iff).mp (isRotationalOrbitWith_orbitOfRepSeq hd hp hpq_lt hpq
            (u.1 j)).1
        have h1 : circleMulOrbitSet d x = ((O i).1 : Set UnitAddCircle) := by
          rw [hOi_orb]
          exact circleMulOrbitSet_eq_of_mem_of_iterate_eq (by omega)
            (hOi_rot.iterate_q_eq_self ht₁) (hOi_orb ▸ Finset.mem_coe.mpr hxi)
        have h2 : circleMulOrbitSet d x =
            (orbitOfRepSeq d p q hd hp hpq_lt (u.1 j) : Set UnitAddCircle) := by
          rw [hOj_orb]
          exact circleMulOrbitSet_eq_of_mem_of_iterate_eq (by omega)
            (hOj_rot.iterate_q_eq_self ht₂) (hOj_orb ▸ Finset.mem_coe.mpr hx)
        exact Finset.coe_injective (h1.symm.trans h2)
    have hex_i : ∀ j : Fin n, ∃ i : Fin n, s i = u.1 j := by
      intro j
      have hmem : orbitOfRepSeq d p q hd hp hpq_lt (u.1 j) ∈
          Set.range (fun i : Fin n ↦ (O i).1) := hrange_eq.symm ▸ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hmem
      refine ⟨i, ?_⟩
      have hO_eq : O i = e.symm (u.1 j) := Subtype.ext hi
      rw [show s i = e (O i) from rfl, hO_eq, e.apply_symm_apply]
    choose f hf using hex_i
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ u.1.injective (by rw [← hf j₁, ← hf j₂, h])
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, ?_⟩
    have hcomp : s ∘ σ = fun j ↦ u.1 j := funext hf
    rw [hcomp]
    exact u.isInterlacedOrder
  · rintro ⟨σ, hI⟩
    let s' : Fin n → RSequence (d - 1) q := s ∘ σ
    let a' : Fin n → ZMod q → Fin d := fun i ↦ repSeqToTuple d p q hd hp hpq_lt (s' i)
    have hinj_a' : Function.Injective a' :=
      (repSeqToTuple_injective hd hp hpq_lt hpq).comp (hs_inj.comp σ.injective)
    have hthm := (isInterlacedOrder_iff_interlacedTupleSeq hd hp hpq_lt hpq hn s').mp hI
    obtain ⟨-, -, -, -, hrot⟩ :=
      theorem_3_1_converse_core hd hp hpq_lt hpq hn a' hinj_a' hthm.1 hthm.2
    have hbi_eq : (Finset.univ.biUnion fun i : Fin n ↦
        circleMulOrbitFinset d q (periodicTuple d q (a' i))) =
        Finset.univ.biUnion fun i : Fin n ↦ (O i).1 := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨σ i, ?_⟩
        have hsymm : circleMulOrbitFinset d q (periodicTuple d q (a' i)) = (O (σ i)).1 :=
          congrArg Subtype.val (e.left_inv (O (σ i)))
        exact hsymm ▸ hi
      · rintro ⟨i, hi⟩
        refine ⟨σ.symm i, ?_⟩
        have hsymm : circleMulOrbitFinset d q (periodicTuple d q (a' (σ.symm i))) = (O i).1 := by
          have h1 : orbitOfRepSeq d p q hd hp hpq_lt (e (O i)) = (O i).1 :=
            congrArg Subtype.val (e.left_inv (O i))
          simpa only [a', s', Function.comp_apply, Equiv.apply_symm_apply, ← orbitOfRepSeq_def]
            using h1
        exact hsymm.symm ▸ hi
    exact hbi_eq ▸ hrot

/-- Corollary 3.2 (general form allowing repeated orbits, lines 192–197): for any `n ≥ 1`
$\sigma_d$-rotational orbits `O i` with lowest-terms rotation number `p / q` (not necessarily
distinct), their union `A = ⋃ i, O i` is $\sigma_d$-rotational with rotation number `p / q`
(i.e. `IsRotationalWith d (m * p) (m * q) A` for some `m ≥ 1`) if and only if their
representative sequences can be interlaced. -/
theorem corollary_3_2_union_rotational_iff_general {d p q n : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hn : 1 ≤ n)
    (O : Fin n → { O : Finset UnitAddCircle // IsRotationalOrbitWith d p q O }) :
    (∃ m : ℕ, 1 ≤ m ∧
        IsRotationalWith d (m * p) (m * q) (Finset.univ.biUnion fun i : Fin n ↦ (O i).1)) ↔
      CanBeInterlaced (fun i : Fin n ↦
        rotationalOrbitEquivRepSeq d p q hd hp hpq_lt hpq (O i)) := by
  let e := rotationalOrbitEquivRepSeq d p q hd hp hpq_lt hpq
  let s : Fin n → RSequence (d - 1) q := fun i ↦ e (O i)
  constructor
  · rintro ⟨m, hm, hrot⟩
    let u := rotationalSetEquivInterlacedStrictChain d p q m hd hp hpq_lt hpq hm ⟨_, hrot⟩
    have hbi : (Finset.univ.biUnion fun j : Fin m ↦ orbitOfRepSeq d p q hd hp hpq_lt (u.1 j)) =
        Finset.univ.biUnion fun i : Fin n ↦ (O i).1 :=
      congrArg Subtype.val ((rotationalSetEquivInterlacedStrictChain d p q m hd hp hpq_lt hpq
        hm).left_inv ⟨_, hrot⟩)
    -- Every `s i` equals `u.1 (idx i)` for a unique `idx i : Fin m`
    have hex_idx : ∀ i : Fin n, ∃ j : Fin m, s i = u.1 j := by
      intro i
      have hpos : 0 < (O i).1.card := by
        rw [((isRotationalOrbitWith_iff).mp (O i).2).1.card_eq]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have hx_A : x ∈ Finset.univ.biUnion fun j : Fin m ↦
          orbitOfRepSeq d p q hd hp hpq_lt (u.1 j) := by
        rw [hbi]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
      obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx_A
      refine ⟨j, ?_⟩
      obtain ⟨hOi_rot, t₁, ht₁, hOi_orb⟩ := (isRotationalOrbitWith_iff).mp (O i).2
      obtain ⟨hOj_rot, t₂, ht₂, hOj_orb⟩ :=
        (isRotationalOrbitWith_iff).mp (isRotationalOrbitWith_orbitOfRepSeq hd hp hpq_lt hpq
          (u.1 j)).1
      have h1 : circleMulOrbitSet d x = ((O i).1 : Set UnitAddCircle) := by
        rw [hOi_orb]
        exact circleMulOrbitSet_eq_of_mem_of_iterate_eq (by omega)
          (hOi_rot.iterate_q_eq_self ht₁) (hOi_orb ▸ Finset.mem_coe.mpr hx)
      have h2 : circleMulOrbitSet d x =
          (orbitOfRepSeq d p q hd hp hpq_lt (u.1 j) : Set UnitAddCircle) := by
        rw [hOj_orb]
        exact circleMulOrbitSet_eq_of_mem_of_iterate_eq (by omega)
          (hOj_rot.iterate_q_eq_self ht₂) (hOj_orb ▸ Finset.mem_coe.mpr hxj)
      have hO_eq : O i = e.symm (u.1 j) := Subtype.ext (Finset.coe_injective (h1.symm.trans h2))
      rw [show s i = e (O i) from rfl, hO_eq, e.apply_symm_apply]
    choose idx hidx using hex_idx
    -- Sort `Fin n` by `idx` via `Tuple.sort idx`
    let σ : Equiv.Perm (Fin n) := Tuple.sort idx
    refine ⟨σ, (isInterlacedOrder_iff hn _).mpr ⟨fun i₁ i₂ hi ↦ ?_, fun k hk ↦ ?_⟩⟩
    · change s (σ i₁) ≤ s (σ i₂)
      rw [hidx (σ i₁), hidx (σ i₂)]
      exact u.1.monotone (Tuple.monotone_sort idx hi)
    · change s (σ ⟨n - 1, by omega⟩) k ≤ s (σ ⟨0, hn⟩) ⟨k.val + 1, hk⟩
      rw [hidx (σ ⟨n - 1, by omega⟩), hidx (σ ⟨0, hn⟩)]
      calc u.1 (idx (σ ⟨n - 1, by omega⟩)) k
          ≤ u.1 ⟨m - 1, by omega⟩ k :=
            u.1.monotone (Fin.le_iff_val_le_val.mpr
              (Nat.le_sub_one_of_lt (idx (σ ⟨n - 1, by omega⟩)).isLt)) k
        _ ≤ u.1 ⟨0, hm⟩ ⟨k.val + 1, hk⟩ := u.2 k hk
        _ ≤ u.1 (idx (σ ⟨0, hn⟩)) ⟨k.val + 1, hk⟩ :=
            u.1.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) _
  · rintro ⟨σ, hI⟩
    have ⟨hmono_σ, hwrap_σ⟩ := (isInterlacedOrder_iff hn (s ∘ σ)).mp hI
    let f : Fin n →o RSequence (d - 1) q := ⟨s ∘ σ, hmono_σ⟩
    let dec := Combinatorics.monotoneEquivJumpStrictChain n hn f
    let m : ℕ := dec.1.val + 1
    let u : Fin m ↪o RSequence (d - 1) q := dec.2.2
    have hinv : (Combinatorics.monotoneEquivJumpStrictChain n hn).symm dec = f :=
      (Combinatorics.monotoneEquivJumpStrictChain n hn).left_inv f
    have hu0 : u ⟨0, Nat.succ_pos _⟩ = s (σ ⟨0, hn⟩) := by
      have h := Combinatorics.monotoneEquivJumpStrictChain_symm_zero n hn (j := dec.1)
        (D := dec.2.1) (r := dec.2.2)
      have hf0 := congrArg (fun g : Fin n →o RSequence (d - 1) q ↦ g ⟨0, hn⟩) hinv
      exact h.symm.trans hf0
    have hulast : u ⟨m - 1, by omega⟩ = s (σ ⟨n - 1, by omega⟩) := by
      have h := Combinatorics.monotoneEquivJumpStrictChain_symm_last n hn (j := dec.1)
        (D := dec.2.1) (r := dec.2.2)
      have hfl := congrArg (fun g : Fin n →o RSequence (d - 1) q ↦ g ⟨n - 1, by omega⟩) hinv
      have hlast_eq : (⟨m - 1, by omega⟩ : Fin m) = Fin.last dec.1.val :=
        Fin.ext (by dsimp only [m, Fin.last]; omega)
      rw [hlast_eq]
      exact h.symm.trans hfl
    let hu_chain : InterlacedStrictChain (d - 1) q m (Nat.succ_pos _) :=
      ⟨u, fun k hk ↦ by rw [hu0, hulast]; exact hwrap_σ k hk⟩
    let B := (rotationalSetEquivInterlacedStrictChain d p q m hd hp hpq_lt hpq
      (Nat.succ_pos _)).symm hu_chain
    -- Show `B.1 = Finset.univ.biUnion fun i ↦ (O i).1`
    have hrange_u : Set.range (fun j : Fin m ↦ u j) = Set.range s := by
      ext b
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        have hex : ∃ i : Fin n, f i = u j := by
          by_contra hno
          push Not at hno
          let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
            (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < i.val).card = j.val
          have hS_ne : S.Nonempty := by
            have hstep : ∀ c : ℕ, c ≤ dec.1.val →
                ∃ i : Fin n,
                  (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < i.val).card = c := by
              intro c
              induction c with
              | zero =>
                intro _
                refine ⟨⟨0, hn⟩, ?_⟩
                simp
              | succ c ih =>
                intro hc
                obtain ⟨i₀, hi₀⟩ := ih (Nat.le_of_succ_le hc)
                let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
                  c < (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < i.val).card
                have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ T := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have hall : (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < n - 1) =
                      dec.2.1.1 := Finset.filter_true_of_mem fun t _ ↦ t.isLt
                  rw [hall, dec.2.1.2]
                  exact hc
                have hT_ne : T.Nonempty := ⟨⟨n - 1, by omega⟩, hlast_mem⟩
                let i₁ : Fin n := T.min' hT_ne
                have hi₁_gt : c < (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < i₁.val).card :=
                  (Finset.mem_filter.mp (Finset.min'_mem T hT_ne)).2
                have hi₁_pos : 0 < i₁.val := by
                  by_contra h0
                  have hz : i₁.val = 0 := by omega
                  simp [hz] at hi₁_gt
                let i_prev : Fin n := ⟨i₁.val - 1, by omega⟩
                have hi_prev_not : i_prev ∉ T := by
                  intro hmem
                  have hle_min : i₁ ≤ i_prev := Finset.min'_le T i_prev hmem
                  have hi_prev_val : i_prev.val = i₁.val - 1 := rfl
                  have hlt_prev : i_prev < i₁ := Fin.lt_def.mpr (by rw [hi_prev_val]; omega)
                  exact not_lt_of_ge hle_min hlt_prev
                have hi_prev_le :
                    (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < i_prev.val).card ≤ c := by
                  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_prev_not
                  exact hi_prev_not
                have hdiff : (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < i₁.val).card ≤
                    (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < i_prev.val).card + 1 := by
                  let prev_idx : Fin (n - 1) := ⟨i₁.val - 1, by omega⟩
                  have hsub : (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < i₁.val) ⊆
                      insert prev_idx
                        (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < i_prev.val) := by
                    intro t ht
                    rw [Finset.mem_filter] at ht
                    rw [Finset.mem_insert, Finset.mem_filter]
                    by_cases hteq : t.val = i₁.val - 1
                    · exact Or.inl (Fin.ext hteq)
                    · exact Or.inr ⟨ht.1, by dsimp only [i_prev]; omega⟩
                  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
                exact ⟨i₁, by omega⟩
            obtain ⟨i, hi⟩ := hstep j.val (Nat.lt_succ_iff.mp j.isLt)
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
          obtain ⟨i, hi⟩ := hS_ne
          have hcnt : (dec.2.1.1.filter fun t : Fin (n - 1) ↦ t.val < i.val).card = j.val :=
            (Finset.mem_filter.mp hi).2
          have hfi := congrArg (fun g : Fin n →o RSequence (d - 1) q ↦ g i) hinv
          rw [Combinatorics.monotoneEquivJumpStrictChain_symm_apply] at hfi
          apply hno i
          rw [← hfi]
          congr 1
          exact Fin.ext hcnt
        obtain ⟨i, hi⟩ := hex
        exact ⟨σ i, hi⟩
      · rintro ⟨i, rfl⟩
        have hfi := congrArg (fun g : Fin n →o RSequence (d - 1) q ↦ g (σ.symm i)) hinv
        rw [Combinatorics.monotoneEquivJumpStrictChain_symm_apply] at hfi
        have hcomp : f (σ.symm i) = s i := by
          change s (σ (σ.symm i)) = s i
          rw [Equiv.apply_symm_apply]
        exact ⟨_, hfi.trans hcomp⟩
    have hB_eq : B.1 = Finset.univ.biUnion fun i : Fin n ↦ (O i).1 := by
      ext x
      dsimp only [B]
      rw [rotationalSetEquivInterlacedStrictChain_symm_coe]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        change x ∈ orbitOfRepSeq d p q hd hp hpq_lt (u j) at hj
        have hmem : u j ∈ Set.range s := hrange_u ▸ ⟨j, rfl⟩
        obtain ⟨i, hi⟩ := hmem
        refine ⟨i, ?_⟩
        have hsymm : orbitOfRepSeq d p q hd hp hpq_lt (s i) = (O i).1 :=
          congrArg Subtype.val (e.left_inv (O i))
        rw [← hi, hsymm] at hj
        exact hj
      · rintro ⟨i, hi⟩
        have hmem : s i ∈ Set.range (fun j : Fin m ↦ u j) := hrange_u.symm ▸ ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hmem
        refine ⟨j, ?_⟩
        change x ∈ orbitOfRepSeq d p q hd hp hpq_lt (u j)
        have hsymm : orbitOfRepSeq d p q hd hp hpq_lt (s i) = (O i).1 :=
          congrArg Subtype.val (e.left_inv (O i))
        dsimp only at hj
        rw [hj, hsymm]
        exact hi
    exact ⟨m, Nat.succ_pos _, hB_eq ▸ B.2⟩

end Interlacing

end Papers.arxiv_2207_03594
