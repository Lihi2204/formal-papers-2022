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
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# PERIDOT Codes: Multi-Transmitter Recovery and Viterbi Path Selection

Formalization of Section IV (`arXiv:2204.00301v1`): modular step recovery for arithmetic
progression permutations, packet erasure channel (PEC) step probabilities, multi-transmitter
state spaces and unique transmitter/step identification from `(q, l)`-proper sets, and
Examples 4, 5, and 6 (including the Viterbi HMM collision resolution).

## Main declarations

- `Papers.arxiv_2204_00301.recoverModularStep`: modular step count `Δ⁻¹ * (v - u)`
  in `ZMod q` from Equation (7).
- `Papers.arxiv_2204_00301.arithPerm_pow_eq_iff_recoverModularStep` and
  `Papers.arxiv_2204_00301.recoverModularStep_val_eq`: equivalence with
  `(arithPerm q Δ ^ β) u = v` and exact integer recovery for `β < q`.
- `Papers.arxiv_2204_00301.pecStepProb`, `Papers.arxiv_2204_00301.hasSum_pecStepProb`,
  `Papers.arxiv_2204_00301.tsum_pecStepProb`, and
  `Papers.arxiv_2204_00301.pecStepProb_strictAnti`: PEC step probability
  `P_β = (1 - ε) ε^(β - 1)` and monotonicity in `β`.
- `Papers.arxiv_2204_00301.card_multiTxState`,
  `Papers.arxiv_2204_00301.IsSingleTxTransition`,
  `Papers.arxiv_2204_00301.unique_transmitter_and_step_of_isProperSet`, and
  `Papers.arxiv_2204_00301.unique_transmitter_of_followerSet`: multi-transmitter HMM state space
  cardinality `q ^ d` and unique transmitter/erasure-count identification.
- `Papers.arxiv_2204_00301.exampleKnown_step`,
  `Papers.arxiv_2204_00301.exampleKnown_unique_in_increments`,
  `Papers.arxiv_2204_00301.exampleUnknown_steps`,
  `Papers.arxiv_2204_00301.exampleUnknown_unique_in_unidentified`, and
  `Papers.arxiv_2204_00301.exampleCollision_viterbi`: verified computations for Examples 4–6.

## Source correspondence

- `arXiv:2204.00301v1`, Section IV:
  - Equation (7): `recoverModularStep`, `arithPerm_pow_eq_iff_recoverModularStep`,
    `recoverModularStep_val_eq`.
  - PEC probability `P_β`: `pecStepProb`, `hasSum_pecStepProb`, `tsum_pecStepProb`,
    `pecStepProb_strictAnti`.
  - HMM state space and single-packet transitions: `card_multiTxState`,
    `IsSingleTxTransition`, `unique_transmitter_and_step_of_isProperSet`.
  - Example 4: `exampleKnown_step`, `exampleKnown_unique_in_increments`.
  - Example 5: `exampleUnknown_steps`, `exampleUnknown_unique_in_unidentified`.
  - Example 6 & Figure 7: `exampleCollision_viterbi`.
-/

public section

namespace Papers.arxiv_2204_00301

/-! ### Modular Step Recovery (Equation 7) -/

/-- Equation (7): the candidate modular step count `Δ⁻¹ * (v - u)` in `ZMod q` between previous
code number `u` and received code number `v` for increment `Δ`. -/
@[expose] def recoverModularStep {q : ℕ} (Δ u v : ZMod q) : ZMod q :=
  Δ⁻¹ * (v - u)

theorem recoverModularStep_def {q : ℕ} (Δ u v : ZMod q) :
    recoverModularStep Δ u v = Δ⁻¹ * (v - u) :=
  rfl

@[simp]
theorem recoverModularStep_apply {q : ℕ} (Δ u v : ZMod q) :
    recoverModularStep Δ u v = Δ⁻¹ * (v - u) :=
  rfl

/-- For a unit increment `Δ : ZMod q`, `(arithPerm q Δ ^ β) u = v` holds if and only if
`β ≡ Δ⁻¹ * (v - u) (mod q)`. -/
theorem arithPerm_pow_eq_iff_recoverModularStep {q : ℕ} {Δ u v : ZMod q}
    (hΔ : IsUnit Δ) (β : ℕ) :
    (arithPerm q Δ ^ β) u = v ↔ (β : ZMod q) = recoverModularStep Δ u v := by
  rw [arithPerm_pow_apply, recoverModularStep_def]
  constructor
  · intro h
    have hsub : (β : ZMod q) * Δ = v - u := eq_sub_of_add_eq' h
    calc
      (β : ZMod q) = (β : ZMod q) * (Δ * Δ⁻¹) := by
        rw [ZMod.mul_inv_of_unit Δ hΔ, mul_one]
      _ = ((β : ZMod q) * Δ) * Δ⁻¹ := (mul_assoc _ _ _).symm
      _ = (v - u) * Δ⁻¹ := by rw [hsub]
      _ = Δ⁻¹ * (v - u) := mul_comm _ _
  · intro h
    calc
      u + (β : ZMod q) * Δ = u + (Δ⁻¹ * (v - u)) * Δ := by rw [h]
      _ = u + (v - u) * (Δ * Δ⁻¹) := by ring
      _ = u + (v - u) := by rw [ZMod.mul_inv_of_unit Δ hΔ, mul_one]
      _ = v := add_sub_cancel u v

/-- When `Δ` is a unit in `ZMod q`, `β < q`, and `(arithPerm q Δ ^ β) u = v`, the canonical
representative `(recoverModularStep Δ u v).val` recovers `β` exactly. -/
theorem recoverModularStep_val_eq {q : ℕ} {Δ u v : ZMod q} (hΔ : IsUnit Δ)
    {β : ℕ} (hβq : β < q) (hpow : (arithPerm q Δ ^ β) u = v) :
    (recoverModularStep Δ u v).val = β := by
  rw [← (arithPerm_pow_eq_iff_recoverModularStep hΔ β).mp hpow, ZMod.val_natCast_of_lt hβq]

/-! ### Packet Erasure Channel Step Probabilities -/

/-- The probability `P_β = (1 - ε) * ε ^ (β - 1)` of observing a packet after `β - 1` erasures
(`β ≥ 1` transmissions) over a memoryless packet erasure channel with erasure probability `ε`. -/
@[expose] def pecStepProb (ε : ℝ) (β : ℕ) : ℝ :=
  (1 - ε) * ε ^ (β - 1)

theorem pecStepProb_def (ε : ℝ) (β : ℕ) :
    pecStepProb ε β = (1 - ε) * ε ^ (β - 1) :=
  rfl

@[simp]
theorem pecStepProb_apply (ε : ℝ) (β : ℕ) :
    pecStepProb ε β = (1 - ε) * ε ^ (β - 1) :=
  rfl

/-- `pecStepProb ε β` is nonnegative whenever `0 ≤ ε ≤ 1`. -/
theorem pecStepProb_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℕ) :
    0 ≤ pecStepProb ε β := by
  rw [pecStepProb_def]
  exact mul_nonneg (sub_nonneg.mpr hε1) (pow_nonneg hε0 _)

/-- Over `β = k + 1` (`k : ℕ`), the PEC step probabilities form a geometric distribution summing
to `1` whenever `0 ≤ ε < 1`. -/
theorem hasSum_pecStepProb {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    HasSum (fun k : ℕ ↦ pecStepProb ε (k + 1)) 1 := by
  have hgeom : HasSum (fun k : ℕ ↦ ε ^ k) (1 - ε)⁻¹ :=
    hasSum_geometric_of_lt_one hε0 hε1
  have hmul : HasSum (fun k : ℕ ↦ (1 - ε) * ε ^ k) ((1 - ε) * (1 - ε)⁻¹) :=
    hgeom.mul_left (1 - ε)
  have hne : 1 - ε ≠ 0 := sub_ne_zero.mpr (ne_of_gt hε1)
  simpa [pecStepProb_def, mul_inv_cancel₀ hne] using hmul

/-- Total probability `∑' k : ℕ, pecStepProb ε (k + 1) = 1` for `0 ≤ ε < 1`. -/
theorem tsum_pecStepProb {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (∑' k : ℕ, pecStepProb ε (k + 1)) = 1 :=
  (hasSum_pecStepProb hε0 hε1).tsum_eq

/-- For `0 < ε < 1`, fewer erasures strictly increase the step probability:
`pecStepProb ε β₂ < pecStepProb ε β₁` whenever `1 ≤ β₁ < β₂`. -/
theorem pecStepProb_strictAnti {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {β₁ β₂ : ℕ} (hβ1 : 1 ≤ β₁) (hβ : β₁ < β₂) :
    pecStepProb ε β₂ < pecStepProb ε β₁ := by
  rw [pecStepProb_def, pecStepProb_def]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hε0 hε1 (by omega)) (sub_pos.mpr hε1)

/-! ### Multi-Transmitter State Space and Unique Identification -/

/-- The joint hidden state space `(Fin d → ZMod q)` of `d` unidentified transmitters has
cardinality `q ^ d`. -/
theorem card_multiTxState (d q : ℕ) [NeZero q] :
    Fintype.card (Fin d → ZMod q) = q ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- A single-transmitter transition from state `u` to state `v` with at most `l - 1` erasures:
some transmitter `j : Fin d` advances into its `l`-follower set `followerSet l (σ j) (u j)`
while all other transmitters `k ≠ j` keep their previous code numbers. -/
def IsSingleTxTransition {d q : ℕ} (σ : Fin d → Equiv.Perm (ZMod q)) (l : ℕ)
    (u v : Fin d → ZMod q) : Prop :=
  ∃ j : Fin d, v j ∈ followerSet l (σ j) (u j) ∧ ∀ k : Fin d, k ≠ j → v k = u k

theorem isSingleTxTransition_def {d q : ℕ} (σ : Fin d → Equiv.Perm (ZMod q)) (l : ℕ)
    (u v : Fin d → ZMod q) :
    IsSingleTxTransition σ l u v ↔
      ∃ j : Fin d, v j ∈ followerSet l (σ j) (u j) ∧ ∀ k : Fin d, k ≠ j → v k = u k :=
  Iff.rfl

/-- If `P` is a `(q, l)`-proper set and `σ : Fin d → Equiv.Perm (ZMod q)` assigns permutations in
`P` to `d` transmitters, then any nontrivial single-transmitter transition `u ≠ v` uniquely
determines both the active transmitter `p.1` and the step count `p.2 ∈ {1, …, l}`. -/
theorem unique_transmitter_and_step_of_isProperSet {d q l : ℕ} [NeZero q]
    {P : Finset (Equiv.Perm (ZMod q))} (hP : IsProperSet q l P)
    {σ : Fin d → Equiv.Perm (ZMod q)} (hσP : ∀ j, σ j ∈ P)
    {u v : Fin d → ZMod q} (huv : u ≠ v) (htrans : IsSingleTxTransition σ l u v) :
    ∃! p : Fin d × ℕ,
      1 ≤ p.2 ∧ p.2 ≤ l ∧ ((σ p.1) ^ p.2) (u p.1) = v p.1 ∧ ∀ k : Fin d, k ≠ p.1 → v k = u k := by
  obtain ⟨hlq, hcyc_all, _⟩ := (isProperSet_def q l P).mp hP
  obtain ⟨j, hvj, hrest⟩ := htrans
  obtain ⟨β, hβ1, hβl, hpow⟩ := mem_followerSet.mp hvj
  refine ⟨(j, β), ⟨hβ1, hβl, hpow, hrest⟩, ?_⟩
  rintro ⟨j', β'⟩ ⟨hβ'1, hβ'l, hpow', hrest'⟩
  have hj_eq : j' = j := by
    by_contra hj_ne
    apply huv
    funext k
    by_cases hkj : k = j
    · subst hkj
      exact (hrest' k (Ne.symm hj_ne)).symm
    · exact (hrest k hkj).symm
  subst hj_eq
  have hcyc : (σ j').IsCycleOn (Finset.univ : Finset (ZMod q)) := by
    simpa using hcyc_all (σ j') (hσP j')
  have hinj := hcyc.injOn_pow_apply (Finset.mem_univ (u j'))
  rw [Finset.card_univ, ZMod.card q] at hinj
  have hβ_eq : β' = β :=
    hinj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (hpow'.trans hpow.symm)
  subst hβ_eq
  rfl

/-- Receiver-side transmitter identification from `(q, l)`-properness: if `σ` injects `Fin d` into a
`(q, l)`-proper set `P`, then at most one transmitter `j : Fin d` can advance a common previous
code number `u` to `v` within `l` steps. -/
theorem unique_transmitter_of_followerSet {d q l : ℕ}
    {P : Finset (Equiv.Perm (ZMod q))} (hP : IsProperSet q l P)
    {σ : Fin d → Equiv.Perm (ZMod q)} (hσP : ∀ j, σ j ∈ P)
    (hσ_inj : Function.Injective σ) {u v : ZMod q} {j₁ j₂ : Fin d}
    (hv₁ : v ∈ followerSet l (σ j₁) u) (hv₂ : v ∈ followerSet l (σ j₂) u) :
    j₁ = j₂ := by
  obtain ⟨_, _, huniq⟩ := (isProperSet_def q l P).mp hP
  have hperm : σ j₁ = σ j₂ :=
    huniq u v (σ j₁) (hσP j₁) (σ j₂) (hσP j₂) (mem_followerSet.mp hv₁) (mem_followerSet.mp hv₂)
  exact hσ_inj hperm

/-! ### Examples 4, 5, and 6 -/

private lemma mem_followerSet_arithPerm_iff {q l : ℕ} {Δ u v : ZMod q} :
    v ∈ followerSet l (arithPerm q Δ) u ↔ ∃ β ∈ Finset.Icc 1 l, u + (β : ZMod q) * Δ = v := by
  simp [mem_followerSet, and_assoc]

/-- Example 4: for `q = 110`, increment `Δ_T = 31`, previous CN `u = 12`, and received CN `v = 43`,
Equation (7) gives `β = 1` (`0` erasures). -/
theorem exampleKnown_step :
    recoverModularStep (31 : ZMod 110) 12 43 = 1 := by
  have hunit : IsUnit (31 : ZMod 110) := (ZMod.isUnit_iff_coprime 31 110).mpr (by decide)
  exact ((arithPerm_pow_eq_iff_recoverModularStep hunit 1).mp (by decide)).symm

/-- Example 4: among the ten increments `{1, 21, ..., 101}` for `p = 11`, `l = 10`, `q = 110`,
`Δ = 31` is the unique increment for which `v = 43` lies in the `10`-follower set of `u = 12`. -/
theorem exampleKnown_unique_in_increments :
    ∀ Δ ∈ ({1, 21, 31, 41, 51, 61, 71, 81, 91, 101} : Finset (ZMod 110)),
      (43 : ZMod 110) ∈ followerSet 10 (arithPerm 110 Δ) 12 ↔ Δ = 31 := by
  simp only [mem_followerSet_arithPerm_iff]
  decide

/-- Example 5: for `q = 110`, `u = 77`, and `v = 9`, Equation (7) yields `β = 2` for `Δ = 21`
(`1` erasure), `β = 42` for `Δ = 1` (`41` erasures), and `β = 102` for `Δ = 91`
(`101` erasures). -/
theorem exampleUnknown_steps :
    recoverModularStep (21 : ZMod 110) 77 9 = 2 ∧
      recoverModularStep (1 : ZMod 110) 77 9 = 42 ∧
      recoverModularStep (91 : ZMod 110) 77 9 = 102 := by
  have hu21 : IsUnit (21 : ZMod 110) := (ZMod.isUnit_iff_coprime 21 110).mpr (by decide)
  have hu1 : IsUnit (1 : ZMod 110) := isUnit_one
  have hu91 : IsUnit (91 : ZMod 110) := (ZMod.isUnit_iff_coprime 91 110).mpr (by decide)
  have hpow91 : (arithPerm 110 91 ^ 102) 77 = 9 := by
    calc
      (arithPerm 110 91 ^ 102) 77 = (77 : ZMod 110) + (102 : ZMod 110) * 91 :=
        arithPerm_pow_apply 110 91 102 77
      _ = (77 : ZMod 110) + (-8) * (-19) := by
        rw [(by decide : (102 : ZMod 110) = -8), (by decide : (91 : ZMod 110) = -19)]
      _ = 9 := by decide
  exact ⟨((arithPerm_pow_eq_iff_recoverModularStep hu21 2).mp (by decide)).symm,
    ((arithPerm_pow_eq_iff_recoverModularStep hu1 42).mp (by decide)).symm,
    ((arithPerm_pow_eq_iff_recoverModularStep hu91 102).mp hpow91).symm⟩

/-- Example 5: among the unidentified increments `{1, 21, 91}` in `ZMod 110` with `l = 10`, only
`Δ = 21` places `v = 9` in the `10`-follower set of `u = 77`. -/
theorem exampleUnknown_unique_in_unidentified :
    ∀ Δ ∈ ({1, 21, 91} : Finset (ZMod 110)),
      (9 : ZMod 110) ∈ followerSet 10 (arithPerm 110 Δ) 77 ↔ Δ = 21 := by
  obtain ⟨_, hs1, hs91⟩ := exampleUnknown_steps
  have hu1 : IsUnit (1 : ZMod 110) := isUnit_one
  have hu91 : IsUnit (91 : ZMod 110) := (ZMod.isUnit_iff_coprime 91 110).mpr (by decide)
  intro Δ hΔ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl
  · constructor
    · intro hmem
      obtain ⟨β, _, hβ10, hpow⟩ := mem_followerSet.mp hmem
      have hval := recoverModularStep_val_eq hu1 (by omega : β < 110) hpow
      rw [hs1] at hval
      have : (42 : ZMod 110).val = 42 := by decide
      omega
    · intro h; cases h
  · constructor
    · intro _; rfl
    · intro _
      exact mem_followerSet.mpr ⟨2, by omega, by omega, by decide⟩
  · constructor
    · intro hmem
      obtain ⟨β, _, hβ10, hpow⟩ := mem_followerSet.mp hmem
      have hval := recoverModularStep_val_eq hu91 (by omega : β < 110) hpow
      rw [hs91] at hval
      have : (102 : ZMod 110).val = 102 := by decide
      omega
    · intro h; cases h

/-- Example 6 and Figure 7: in `ZMod 20` with `incPerm 20` and `decPerm 20`:
1. The initial prefix `1 → 2 → 10 → 9 → 3 → 7` reaches hidden state `(3, 7)`.
2. Upon receiving `v₁ = 5`, transitioning to `(5, 7)` via `incPerm 20` and to `(3, 5)` via
   `decPerm 20` both require `β = 2` steps and have equal transition probabilities
   `pecStepProb ε 2`.
3. Upon receiving `v₂ = 3`, `(5, 7) → (5, 3)` via `decPerm 20` requires `β = 4` steps whereas
   `(3, 5) → (3, 3)` via `decPerm 20` requires `β = 2` steps, so for `0 < ε < 1` the lower
   Viterbi path `(3, 7) → (3, 5) → (3, 3)` has strictly higher probability, and the subsequent CN
   `4` advances `(3, 3) → (4, 3)` via `(incPerm 20 ^ 1) 3 = 4`. -/
theorem exampleCollision_viterbi (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (incPerm 20 ^ 1) 1 = 2 ∧
      (decPerm 20 ^ 1) 10 = 9 ∧
      (incPerm 20 ^ 1) 2 = 3 ∧
      (decPerm 20 ^ 2) 9 = 7 ∧
      (incPerm 20 ^ 2) 3 = 5 ∧
      (decPerm 20 ^ 2) 7 = 5 ∧
      pecStepProb ε 2 = pecStepProb ε 2 ∧
      (decPerm 20 ^ 4) 7 = 3 ∧
      (decPerm 20 ^ 2) 5 = 3 ∧
      pecStepProb ε 4 < pecStepProb ε 2 ∧
      pecStepProb ε 2 * pecStepProb ε 4 < pecStepProb ε 2 * pecStepProb ε 2 ∧
      (incPerm 20 ^ 1) 3 = 4 := by
  have h1 : (incPerm 20 ^ 1) 1 = 2 := by decide
  have h2 : (decPerm 20 ^ 1) 10 = 9 := by decide
  have h3 : (incPerm 20 ^ 1) 2 = 3 := by decide
  have h4 : (decPerm 20 ^ 2) 9 = 7 := by decide
  have h5 : (incPerm 20 ^ 2) 3 = 5 := by decide
  have h6 : (decPerm 20 ^ 2) 7 = 5 := by decide
  have h7 : (decPerm 20 ^ 4) 7 = 3 := by decide
  have h8 : (decPerm 20 ^ 2) 5 = 3 := by decide
  have h9 : (incPerm 20 ^ 1) 3 = 4 := by decide
  have hlt : pecStepProb ε 4 < pecStepProb ε 2 :=
    pecStepProb_strictAnti hε0 hε1 (by omega) (by omega)
  have hpos : 0 < pecStepProb ε 2 := by
    rw [pecStepProb_def]
    exact mul_pos (sub_pos.mpr hε1) (pow_pos hε0 _)
  exact ⟨h1, h2, h3, h4, h5, h6, rfl, h7, h8, hlt, mul_lt_mul_of_pos_left hlt hpos, h9⟩

end Papers.arxiv_2204_00301
