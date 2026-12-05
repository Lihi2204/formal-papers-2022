module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Arithmetic functions
   and fixed points of powers of permutations", arXiv:2206.04021,
   https://arxiv.org/abs/2206.04021, DOI: https://doi.org/10.1007/s00013-023-01855-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.GroupTheory.Perm.CycleCount.FixedPoint

/-!
# Concrete Finite and Infinite Cycles on `ℕ+`

This module defines concrete finite cycles and concrete infinite cycles on `ℕ+`, together with
invariant-set orbit transfer lemmas and complete evaluation, period, and cycle-relation APIs,
for Melvyn B. Nathanson, *Arithmetic functions and fixed points of powers of permutations*
(`arXiv:2206.04021`, `main.tex`). All results in this module rely
only on standard Lean axioms.

## Main declarations

- Invariant-set orbit transfer: `Papers.arxiv_2206_04021.zpow_mem_and_eq_of_invariant`,
  `Papers.arxiv_2206_04021.minimalPeriod_eq_of_invariant`,
  `Papers.arxiv_2206_04021.sameCycle_iff_of_invariant`,
  `Papers.arxiv_2206_04021.natFinCycle_block_minimalPeriod`,
  `Papers.arxiv_2206_04021.natFinCycle_block_sameCycle`.
- Concrete finite cycles: `Papers.arxiv_2206_04021.natFinCycle`,
  `Papers.arxiv_2206_04021.natFinCycle_def`, `Papers.arxiv_2206_04021.natFinCycle_one`,
  `Papers.arxiv_2206_04021.natFinCycle_apply_of_mem`,
  `Papers.arxiv_2206_04021.natFinCycle_apply_of_notMem`,
  `Papers.arxiv_2206_04021.natFinCycle_pow_apply_of_mem`,
  `Papers.arxiv_2206_04021.minimalPeriod_natFinCycle_of_mem`,
  `Papers.arxiv_2206_04021.minimalPeriod_natFinCycle_of_notMem`,
  `Papers.arxiv_2206_04021.sameCycle_natFinCycle_iff`.
- Concrete infinite cycles: `Papers.arxiv_2206_04021.natInfCycleSeq`,
  `Papers.arxiv_2206_04021.natInfCycleSeq_def`,
  `Papers.arxiv_2206_04021.natInfCycleSeq_zero`,
  `Papers.arxiv_2206_04021.natInfCycleSeq_pos`,
  `Papers.arxiv_2206_04021.natInfCycleSeq_nonpos`,
  `Papers.arxiv_2206_04021.natInfCycleSeq_injective`,
  `Papers.arxiv_2206_04021.mem_range_natInfCycleSeq_iff`,
  `Papers.arxiv_2206_04021.natInfCycle`, `Papers.arxiv_2206_04021.natInfCycle_def`,
  `Papers.arxiv_2206_04021.natInfCycle_apply_seq`,
  `Papers.arxiv_2206_04021.natInfCycle_zpow_apply_seq`,
  `Papers.arxiv_2206_04021.natInfCycle_apply_of_notMem`,
  `Papers.arxiv_2206_04021.minimalPeriod_natInfCycle_of_mem`,
  `Papers.arxiv_2206_04021.minimalPeriod_natInfCycle_of_notMem`,
  `Papers.arxiv_2206_04021.sameCycle_natInfCycle_of_mem`.

## Source correspondence

- `main.tex` (Section 1, lines 343–362):
  `Papers.arxiv_2206_04021.natFinCycle` ($\gamma_{i,\ell}$),
  `Papers.arxiv_2206_04021.natInfCycleSeq` ($(x_i)_{i \in \mathbb{Z}}$), and
  `Papers.arxiv_2206_04021.natInfCycle` ($\Gamma_{a,d}$).
-/

public section

namespace Papers.arxiv_2206_04021

open Equiv Equiv.Perm

section InvariantOrbits

/-- If `σ` agrees with `τ` on a `τ`-invariant set `S`, then all `ℤ`-powers of `σ` preserve `S`
and agree with the corresponding `ℤ`-powers of `τ` on `S`. -/
lemma zpow_mem_and_eq_of_invariant {α : Type*} (σ τ : Perm α) (S : Set α)
    (hfwd : ∀ y ∈ S, τ y ∈ S) (hbwd : ∀ y ∈ S, τ⁻¹ y ∈ S) (heq : ∀ y ∈ S, σ y = τ y)
    {x : α} (hx : x ∈ S) (k : ℤ) : (σ ^ k) x ∈ S ∧ (σ ^ k) x = (τ ^ k) x := by
  have hinv_eq : ∀ y ∈ S, σ⁻¹ y = τ⁻¹ y := fun y hy ↦ by
    rw [inv_eq_iff_eq, heq _ (hbwd y hy)]; exact (τ.apply_symm_apply y).symm
  induction k using Int.induction_on with
  | zero => exact ⟨hx, rfl⟩
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add, mul_apply, zpow_one_add, mul_apply, ih.2]
    have hτn : (τ ^ (n : ℤ)) x ∈ S := ih.2 ▸ ih.1
    exact ⟨(heq _ hτn).symm ▸ hfwd _ hτn, heq _ hτn⟩
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, mul_apply,
      zpow_add, zpow_neg_one, mul_apply, ih.2]
    have hτn : (τ ^ (-(n : ℤ))) x ∈ S := ih.2 ▸ ih.1
    exact ⟨(hinv_eq _ hτn).symm ▸ hbwd _ hτn, hinv_eq _ hτn⟩

/-- If `σ` agrees with `τ` on a `τ`-invariant set `S`, then every `x ∈ S` has the same minimal
period under `σ` and `τ`. -/
lemma minimalPeriod_eq_of_invariant {α : Type*} (σ τ : Perm α) (S : Set α)
    (hfwd : ∀ y ∈ S, τ y ∈ S) (hbwd : ∀ y ∈ S, τ⁻¹ y ∈ S) (heq : ∀ y ∈ S, σ y = τ y)
    {x : α} (hx : x ∈ S) : Function.minimalPeriod σ x = Function.minimalPeriod τ x := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, ← zpow_natCast]
  rw [(zpow_mem_and_eq_of_invariant σ τ S hfwd hbwd heq hx (n : ℤ)).2]

/-- If `σ` agrees with `τ` on a `τ`-invariant set `S` and `x ∈ S`, then `σ.SameCycle x y` holds
iff `y ∈ S` and `τ.SameCycle x y`. -/
lemma sameCycle_iff_of_invariant {α : Type*} (σ τ : Perm α) (S : Set α)
    (hfwd : ∀ y ∈ S, τ y ∈ S) (hbwd : ∀ y ∈ S, τ⁻¹ y ∈ S) (heq : ∀ y ∈ S, σ y = τ y)
    {x y : α} (hx : x ∈ S) : σ.SameCycle x y ↔ y ∈ S ∧ τ.SameCycle x y :=
  ⟨fun ⟨k, hk⟩ ↦ let h := zpow_mem_and_eq_of_invariant σ τ S hfwd hbwd heq hx k
    ⟨hk ▸ h.1, k, hk ▸ h.2.symm⟩,
   fun ⟨_, k, hk⟩ ↦ ⟨k, (zpow_mem_and_eq_of_invariant σ τ S hfwd hbwd heq hx k).2.trans hk⟩⟩

end InvariantOrbits

section ConcreteCycles

/-- The finite cycle $\gamma_{i,\ell} = (i, i+1, \dots, i+\ell-1)$ in `Perm ℕ+`, acting cyclically
on `{n : ℕ+ | (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ}` and fixing all other points. -/
def natFinCycle (i ℓ : ℕ+) : Perm ℕ+ where
  toFun n :=
    if (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ then
      if (n : ℕ) + 1 < (i : ℕ) + ℓ then n + 1 else i
    else n
  invFun n :=
    if (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ then
      if (i : ℕ) < n then ((n : ℕ) - 1).toPNat' else ((i : ℕ) + ℓ - 1).toPNat'
    else n
  left_inv n := by
    dsimp only; have hi := i.pos; have hℓ := ℓ.pos
    by_cases h : (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ
    · rw [ite_eq_left h]
      by_cases hlt : (n : ℕ) + 1 < (i : ℕ) + ℓ
      · have h1 : (i : ℕ) ≤ ((n + 1 : ℕ+) : ℕ) ∧ ((n + 1 : ℕ+) : ℕ) < (i : ℕ) + ℓ := by
          rw [PNat.add_coe, PNat.one_coe]; omega
        have h2 : (i : ℕ) < ((n + 1 : ℕ+) : ℕ) := by rw [PNat.add_coe, PNat.one_coe]; omega
        rw [ite_eq_left hlt, ite_eq_left h1, ite_eq_left h2]
        exact PNat.coe_inj.mp (by rw [Nat.toPNat'_coe, PNat.add_coe, PNat.one_coe,
          ite_eq_left (by omega)]; omega)
      · rw [ite_eq_right hlt, ite_eq_left ⟨le_rfl, by omega⟩, ite_eq_right (lt_irrefl _)]
        exact PNat.coe_inj.mp (by rw [Nat.toPNat'_coe, ite_eq_left (by omega)]; omega)
    · rw [ite_eq_right h, ite_eq_right h]
  right_inv n := by
    dsimp only; have hi := i.pos; have hℓ := ℓ.pos
    by_cases h : (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ
    · rw [ite_eq_left h]
      by_cases hlt : (i : ℕ) < n
      · have hm : (((n : ℕ) - 1).toPNat' : ℕ) = (n : ℕ) - 1 := by
          rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
        rw [ite_eq_left hlt, ite_eq_left (by rw [hm]; omega : (i : ℕ) ≤ _ ∧ _ < (i : ℕ) + ℓ),
          ite_eq_left (by rw [hm]; omega : (_ : ℕ) + 1 < (i : ℕ) + ℓ)]
        exact PNat.coe_inj.mp (by rw [PNat.add_coe, PNat.one_coe, hm]; omega)
      · have hm : (((i : ℕ) + ℓ - 1).toPNat' : ℕ) = (i : ℕ) + ℓ - 1 := by
          rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
        rw [ite_eq_right hlt, ite_eq_left (by rw [hm]; omega : (i : ℕ) ≤ _ ∧ _ < (i : ℕ) + ℓ),
          ite_eq_right (by rw [hm]; omega : ¬ ((_ : ℕ) + 1 < (i : ℕ) + ℓ))]
        exact PNat.coe_inj.mp (by omega)
    · rw [ite_eq_right h, ite_eq_right h]

/-- Definitional unfolding of `Papers.arxiv_2206_04021.natFinCycle`. -/
lemma natFinCycle_def (i ℓ n : ℕ+) : natFinCycle i ℓ n =
    if (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ then
      if (n : ℕ) + 1 < (i : ℕ) + ℓ then n + 1 else i
    else n := by rfl

/-- A concrete cycle of length `1` is the identity permutation. -/
@[simp] theorem natFinCycle_one (i : ℕ+) : natFinCycle i 1 = 1 := by
  ext n; rw [natFinCycle_def, one_apply]
  by_cases h : (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + (1 : ℕ+)
  · obtain rfl : n = i := PNat.coe_inj.mp (by rw [PNat.one_coe] at h; omega)
    rw [ite_eq_left h, ite_eq_right (by rw [PNat.one_coe]; omega)]
  · rw [ite_eq_right h]

/-- Cyclic shift evaluation of `Papers.arxiv_2206_04021.natFinCycle i ℓ` on `[i, i + ℓ)`. -/
theorem natFinCycle_apply_of_mem {i ℓ n : ℕ+}
    (hi : (i : ℕ) ≤ n) (hlt : (n : ℕ) < (i : ℕ) + ℓ) :
    natFinCycle i ℓ n = if (n : ℕ) + 1 < (i : ℕ) + ℓ then n + 1 else i := by
  rw [natFinCycle_def, ite_eq_left ⟨hi, hlt⟩]

/-- `Papers.arxiv_2206_04021.natFinCycle i ℓ` fixes points outside `[i, i + ℓ)`. -/
theorem natFinCycle_apply_of_notMem {i ℓ n : ℕ+}
    (h : ¬ ((i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ)) : natFinCycle i ℓ n = n := by
  rw [natFinCycle_def, ite_eq_right h]

/-- Inverse cyclic shift evaluation of `Papers.arxiv_2206_04021.natFinCycle i ℓ` on
`[i, i + ℓ)`. -/
theorem natFinCycle_symm_apply_of_mem {i ℓ n : ℕ+}
    (hi : (i : ℕ) ≤ n) (hlt : (n : ℕ) < (i : ℕ) + ℓ) :
    ((natFinCycle i ℓ)⁻¹ n : ℕ) = if (i : ℕ) < n then (n : ℕ) - 1 else (i : ℕ) + ℓ - 1 := by
  have hi0 := i.pos; have hℓ0 := ℓ.pos
  by_cases hlti : (i : ℕ) < n
  · rw [ite_eq_left hlti]
    have hm : (((n : ℕ) - 1).toPNat' : ℕ) = (n : ℕ) - 1 := by
      rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
    have hs : (natFinCycle i ℓ)⁻¹ n = ((n : ℕ) - 1).toPNat' := by
      rw [Perm.inv_def, Equiv.symm_apply_eq, natFinCycle_apply_of_mem (by omega) (by omega),
        ite_eq_left (by rw [hm]; omega)]
      exact PNat.coe_inj.mp (by rw [PNat.add_coe, PNat.one_coe, hm]; omega)
    rw [hs, hm]
  · rw [ite_eq_right hlti]
    have hm : (((i : ℕ) + ℓ - 1).toPNat' : ℕ) = (i : ℕ) + ℓ - 1 := by
      rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
    have hs : (natFinCycle i ℓ)⁻¹ n = ((i : ℕ) + ℓ - 1).toPNat' := by
      rw [Perm.inv_def, Equiv.symm_apply_eq, natFinCycle_apply_of_mem (by omega) (by omega),
        ite_eq_right (by rw [hm]; omega)]
      exact PNat.coe_inj.mp (by omega)
    rw [hs, hm]

/-- The inverse of `Papers.arxiv_2206_04021.natFinCycle i ℓ` fixes points outside
`[i, i + ℓ)`. -/
theorem natFinCycle_symm_apply_of_notMem {i ℓ n : ℕ+}
    (h : ¬ ((i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ)) : (natFinCycle i ℓ)⁻¹ n = n := by
  rw [Perm.inv_def, Equiv.symm_apply_eq, natFinCycle_apply_of_notMem h]

/-- `Papers.arxiv_2206_04021.natFinCycle i ℓ` preserves membership in `[i, i + ℓ)`. -/
lemma natFinCycle_mem_iff {i ℓ n : ℕ+} :
    ((i : ℕ) ≤ natFinCycle i ℓ n ∧ (natFinCycle i ℓ n : ℕ) < (i : ℕ) + ℓ) ↔
      ((i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ) := by
  by_cases h : (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ
  · rw [iff_true_right h, natFinCycle_apply_of_mem h.1 h.2]
    split_ifs <;> [rw [PNat.add_coe, PNat.one_coe]; skip] <;>
      [omega; exact ⟨le_rfl, by have := ℓ.pos; omega⟩]
  · rw [natFinCycle_apply_of_notMem h]

/-- The inverse of `Papers.arxiv_2206_04021.natFinCycle i ℓ` preserves membership in
`[i, i + ℓ)`. -/
lemma natFinCycle_symm_mem_iff {i ℓ n : ℕ+} :
    ((i : ℕ) ≤ (natFinCycle i ℓ)⁻¹ n ∧ ((natFinCycle i ℓ)⁻¹ n : ℕ) < (i : ℕ) + ℓ) ↔
      ((i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ) := by
  conv_rhs => rw [← (natFinCycle i ℓ).apply_symm_apply n]
  exact (natFinCycle_mem_iff (n := (natFinCycle i ℓ)⁻¹ n)).symm

/-- Exact power evaluation `(natFinCycle i ℓ ^ k) n = i + (n - i + k) % ℓ` on `[i, i + ℓ)` for
`Papers.arxiv_2206_04021.natFinCycle`. -/
theorem natFinCycle_pow_apply_of_mem (i ℓ : ℕ+) (k : ℕ) {n : ℕ+}
    (hi : (i : ℕ) ≤ n) (hlt : (n : ℕ) < (i : ℕ) + ℓ) :
    ((natFinCycle i ℓ ^ k) n : ℕ) = (i : ℕ) + (((n : ℕ) - i + k) % ℓ) := by
  induction k with
  | zero => rw [pow_zero, one_apply, add_zero, Nat.mod_eq_of_lt (by omega)]; omega
  | succ k ih =>
    have hmod_lt : ((n : ℕ) - i + k) % ℓ < ℓ := Nat.mod_lt _ ℓ.pos
    have hmem : (i : ℕ) ≤ (natFinCycle i ℓ ^ k) n ∧
        ((natFinCycle i ℓ ^ k) n : ℕ) < (i : ℕ) + ℓ := by rw [ih]; omega
    rw [pow_succ', mul_apply, natFinCycle_apply_of_mem hmem.1 hmem.2]
    have hadd_mod : ((n : ℕ) - i + (k + 1)) % ℓ = (((n : ℕ) - i + k) % ℓ + 1) % ℓ := by
      rw [← add_assoc, ← Nat.mod_add_mod]
    by_cases hlt' : ((natFinCycle i ℓ ^ k) n : ℕ) + 1 < (i : ℕ) + ℓ
    · rw [ite_eq_left hlt', PNat.add_coe, PNat.one_coe, ih]; rw [ih] at hlt'
      rw [hadd_mod, Nat.mod_eq_of_lt (by omega : ((n : ℕ) - i + k) % ℓ + 1 < ℓ)]; omega
    · rw [ite_eq_right hlt']; rw [ih] at hlt'
      rw [hadd_mod, show ((n : ℕ) - i + k) % ℓ + 1 = ℓ by omega, Nat.mod_self, add_zero]

/-- Natural powers of `Papers.arxiv_2206_04021.natFinCycle i ℓ` fix points outside
`[i, i + ℓ)`. -/
theorem natFinCycle_pow_apply_of_notMem (i ℓ : ℕ+) (k : ℕ) {n : ℕ+}
    (h : ¬ ((i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ)) : (natFinCycle i ℓ ^ k) n = n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, ih, natFinCycle_apply_of_notMem h]

/-- Integer powers of `Papers.arxiv_2206_04021.natFinCycle i ℓ` fix points outside
`[i, i + ℓ)`. -/
theorem natFinCycle_zpow_apply_of_notMem (i ℓ : ℕ+) (k : ℤ) {n : ℕ+}
    (h : ¬ ((i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ)) : (natFinCycle i ℓ ^ k) n = n := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm (k : ℤ) 1, zpow_one_add, mul_apply, ih, natFinCycle_apply_of_notMem h]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, mul_apply, ih,
      natFinCycle_symm_apply_of_notMem h]

/-- `(Papers.arxiv_2206_04021.natFinCycle i ℓ) ^ (ℓ : ℕ) = 1`. -/
theorem natFinCycle_pow_eq_one (i ℓ : ℕ+) : natFinCycle i ℓ ^ (ℓ : ℕ) = 1 := by
  ext n; rw [one_apply]
  by_cases h : (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ
  · exact PNat.coe_inj.mp (by rw [natFinCycle_pow_apply_of_mem i ℓ ℓ h.1 h.2, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega)
  · exact natFinCycle_pow_apply_of_notMem i ℓ (ℓ : ℕ) h

/-- Minimal period of a point inside `[i, i + ℓ)` under `Papers.arxiv_2206_04021.natFinCycle i ℓ`
equals `ℓ`. -/
theorem minimalPeriod_natFinCycle_of_mem {i ℓ n : ℕ+}
    (hi : (i : ℕ) ≤ n) (hlt : (n : ℕ) < (i : ℕ) + ℓ) :
    Function.minimalPeriod (natFinCycle i ℓ) n = ℓ := by
  have hp : Function.IsPeriodicPt (natFinCycle i ℓ) (ℓ : ℕ) n := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, natFinCycle_pow_eq_one, one_apply]
  refine le_antisymm (hp.minimalPeriod_le ℓ.pos) ?_
  have hpos := hp.minimalPeriod_pos ℓ.pos
  by_contra hlt_m; push Not at hlt_m
  have hval := congrArg PNat.val (pow_minimalPeriod (natFinCycle i ℓ) n)
  rw [natFinCycle_pow_apply_of_mem i ℓ _ hi hlt] at hval
  set m := Function.minimalPeriod (natFinCycle i ℓ) n
  have hmod : ((n : ℕ) - i + m) % ℓ = (n : ℕ) - i := by omega
  by_cases hsum : (n : ℕ) - i + m < ℓ
  · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Minimal period of a point outside `[i, i + ℓ)` under
`Papers.arxiv_2206_04021.natFinCycle i ℓ` equals `1`. -/
theorem minimalPeriod_natFinCycle_of_notMem {i ℓ n : ℕ+}
    (h : ¬ ((i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ)) :
    Function.minimalPeriod (natFinCycle i ℓ) n = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (natFinCycle_apply_of_notMem h)

/-- Two points `m, n : ℕ+` lie in the same cycle of `Papers.arxiv_2206_04021.natFinCycle i ℓ`
iff `m = n` or both lie in `[i, i + ℓ)`. -/
theorem sameCycle_natFinCycle_iff (i ℓ m n : ℕ+) :
    (natFinCycle i ℓ).SameCycle m n ↔
      m = n ∨ ((i : ℕ) ≤ m ∧ (m : ℕ) < (i : ℕ) + ℓ ∧ (i : ℕ) ≤ n ∧ (n : ℕ) < (i : ℕ) + ℓ) := by
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hm : (i : ℕ) ≤ m ∧ (m : ℕ) < (i : ℕ) + ℓ
    · right; refine ⟨hm.1, hm.2, ?_⟩
      induction k using Int.induction_on with
      | zero => simpa using hm
      | succ k ih => rw [add_comm (k : ℤ) 1, zpow_one_add, mul_apply, natFinCycle_mem_iff]; exact ih
      | pred k ih =>
        rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, mul_apply,
          natFinCycle_symm_mem_iff]
        exact ih
    · left; exact (natFinCycle_zpow_apply_of_notMem i ℓ k hm).symm
  · rintro (rfl | ⟨hm1, hm2, hn1, hn2⟩)
    · exact SameCycle.refl _ _
    · let k : ℕ := (ℓ : ℕ) - ((m : ℕ) - i) + ((n : ℕ) - i)
      refine ⟨(k : ℤ), PNat.coe_inj.mp ?_⟩
      rw [zpow_natCast, natFinCycle_pow_apply_of_mem i ℓ k hm1 hm2,
        show (m : ℕ) - i + k = (ℓ : ℕ) + ((n : ℕ) - i) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- If `σ` agrees with `Papers.arxiv_2206_04021.natFinCycle a ℓ` on the block `[a, a + ℓ)`,
then every point in the block has minimal period `ℓ` under `σ`. -/
lemma natFinCycle_block_minimalPeriod {σ : Perm ℕ+} {a ℓ n : ℕ+}
    (hmem_n : (a : ℕ) ≤ n ∧ (n : ℕ) < (a : ℕ) + ℓ)
    (heq : ∀ y : ℕ+, (a : ℕ) ≤ y → (y : ℕ) < (a : ℕ) + ℓ → σ y = natFinCycle a ℓ y) :
    Function.minimalPeriod σ n = ℓ := by
  let S : Set ℕ+ := {y | (a : ℕ) ≤ y ∧ (y : ℕ) < (a : ℕ) + ℓ}
  rw [minimalPeriod_eq_of_invariant σ (natFinCycle a ℓ) S
    (fun _ hy ↦ natFinCycle_mem_iff.mpr hy) (fun _ hy ↦ natFinCycle_symm_mem_iff.mpr hy)
    (fun y hy ↦ heq y hy.1 hy.2) hmem_n]
  exact minimalPeriod_natFinCycle_of_mem hmem_n.1 hmem_n.2

/-- If `σ` agrees with `Papers.arxiv_2206_04021.natFinCycle a ℓ` on the block `[a, a + ℓ)` and
`m` lies in that block, then `σ.SameCycle m n` holds iff `n` also lies in `[a, a + ℓ)`. -/
lemma natFinCycle_block_sameCycle {σ : Perm ℕ+} {a ℓ m n : ℕ+}
    (hmem_m : (a : ℕ) ≤ m ∧ (m : ℕ) < (a : ℕ) + ℓ)
    (heq : ∀ y : ℕ+, (a : ℕ) ≤ y → (y : ℕ) < (a : ℕ) + ℓ → σ y = natFinCycle a ℓ y) :
    σ.SameCycle m n ↔ ((a : ℕ) ≤ n ∧ (n : ℕ) < (a : ℕ) + ℓ) := by
  let S : Set ℕ+ := {y | (a : ℕ) ≤ y ∧ (y : ℕ) < (a : ℕ) + ℓ}
  rw [sameCycle_iff_of_invariant σ (natFinCycle a ℓ) S
    (fun _ hy ↦ natFinCycle_mem_iff.mpr hy) (fun _ hy ↦ natFinCycle_symm_mem_iff.mpr hy)
    (fun y hy ↦ heq y hy.1 hy.2) hmem_m, sameCycle_natFinCycle_iff]
  exact ⟨fun ⟨hn, _⟩ ↦ hn, fun hn ↦ ⟨hn, Or.inr ⟨hmem_m.1, hmem_m.2, hn.1, hn.2⟩⟩⟩

/-- Two-sided integer sequence $(x_i)_{i \in \mathbb{Z}}$ generating the infinite cycle
$\Gamma_{a,d}$: $x_i = a + (2i - 1)d$ for $i \ge 1$ and $x_i = a - 2id$ for $i \le 0$. -/
def natInfCycleSeq (a d : ℕ+) (i : ℤ) : ℕ+ :=
  if 1 ≤ i then ((a : ℕ) + (2 * i.toNat - 1) * d).toPNat'
  else ((a : ℕ) + 2 * (-i).toNat * d).toPNat'

/-- Definitional unfolding of `Papers.arxiv_2206_04021.natInfCycleSeq`. -/
lemma natInfCycleSeq_def (a d : ℕ+) (i : ℤ) :
    natInfCycleSeq a d i =
      if 1 ≤ i then ((a : ℕ) + (2 * i.toNat - 1) * d).toPNat'
      else ((a : ℕ) + 2 * (-i).toNat * d).toPNat' := by rfl

/-- Evaluation of `Papers.arxiv_2206_04021.natInfCycleSeq a d` at `0`. -/
@[simp] theorem natInfCycleSeq_zero (a d : ℕ+) : natInfCycleSeq a d 0 = a := by
  apply PNat.coe_inj.mp; have ha := a.pos
  rw [natInfCycleSeq_def, ite_eq_right (by omega), Nat.toPNat'_coe, ite_eq_left (by omega)]
  simp

/-- Evaluation of `Papers.arxiv_2206_04021.natInfCycleSeq a d` at `1`. -/
@[simp] theorem natInfCycleSeq_one (a d : ℕ+) : natInfCycleSeq a d 1 = a + d := by
  apply PNat.coe_inj.mp; have ha := a.pos
  rw [natInfCycleSeq_def, ite_eq_left (le_refl 1), Nat.toPNat'_coe, ite_eq_left (by omega),
    PNat.add_coe]
  simp

/-- Evaluation of `Papers.arxiv_2206_04021.natInfCycleSeq a d i` for `i ≥ 1`:
`a + (2i - 1)d`. -/
theorem natInfCycleSeq_pos {a d : ℕ+} {i : ℤ} (hi : 1 ≤ i) :
    (natInfCycleSeq a d i : ℤ) = (a : ℤ) + (2 * i - 1) * (d : ℤ) := by
  have ha := a.pos
  rw [natInfCycleSeq_def, ite_eq_left hi, Nat.toPNat'_coe, ite_eq_left (by omega), Nat.cast_add,
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * i.toNat), Nat.cast_mul]
  have hi_nat : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
  simp only [Nat.cast_ofNat, Nat.cast_one, hi_nat]

/-- Evaluation of `Papers.arxiv_2206_04021.natInfCycleSeq a d i` for `i ≤ 0`: `a - 2id`. -/
theorem natInfCycleSeq_nonpos {a d : ℕ+} {i : ℤ} (hi : i ≤ 0) :
    (natInfCycleSeq a d i : ℤ) = (a : ℤ) - 2 * i * (d : ℤ) := by
  have ha := a.pos
  rw [natInfCycleSeq_def, ite_eq_right (by omega : ¬ 1 ≤ i), Nat.toPNat'_coe,
    ite_eq_left (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  have hi_nat : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
  rw [hi_nat]; simp only [Nat.cast_ofNat]; ring

/-- The indexing sequence `Papers.arxiv_2206_04021.natInfCycleSeq a d : ℤ → ℕ+` is injective. -/
theorem natInfCycleSeq_injective (a d : ℕ+) : Function.Injective (natInfCycleSeq a d) := by
  intro i j hij
  have hval : (natInfCycleSeq a d i : ℤ) = (natInfCycleSeq a d j : ℤ) :=
    congrArg (fun x : ℕ+ ↦ ((x : ℕ) : ℤ)) hij
  have hd_pos : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr d.ne_zero
  rcases le_or_gt 1 i with hi | hi <;> rcases le_or_gt 1 j with hj | hj
  · rw [natInfCycleSeq_pos hi, natInfCycleSeq_pos hj] at hval
    have := mul_right_cancel₀ hd_pos (by linarith : (2 * i - 1) * (d : ℤ) = (2 * j - 1) * d)
    omega
  · rw [natInfCycleSeq_pos hi, natInfCycleSeq_nonpos (by omega)] at hval
    have := mul_right_cancel₀ hd_pos (by linarith : (2 * i - 1) * (d : ℤ) = (-2 * j) * d)
    omega
  · rw [natInfCycleSeq_nonpos (by omega), natInfCycleSeq_pos hj] at hval
    have := mul_right_cancel₀ hd_pos (by linarith : (-2 * i) * (d : ℤ) = (2 * j - 1) * d)
    omega
  · rw [natInfCycleSeq_nonpos (by omega), natInfCycleSeq_nonpos (by omega)] at hval
    have := mul_right_cancel₀ hd_pos (by linarith : (-2 * i) * (d : ℤ) = (-2 * j) * d)
    omega

/-- Range characterization of `Papers.arxiv_2206_04021.natInfCycleSeq a d`: `n` appears iff
`a ≤ n` and `d ∣ n - a`. -/
theorem mem_range_natInfCycleSeq_iff (a d n : ℕ+) :
    n ∈ Set.range (natInfCycleSeq a d) ↔ (a : ℕ) ≤ n ∧ (d : ℕ) ∣ ((n : ℕ) - a) := by
  constructor
  · rintro ⟨i, rfl⟩; have ha := a.pos
    by_cases hi : 1 ≤ i
    · rw [natInfCycleSeq_def, ite_eq_left hi, Nat.toPNat'_coe, ite_eq_left (by omega)]
      exact ⟨Nat.le_add_right _ _, ⟨2 * i.toNat - 1, by rw [mul_comm]; omega⟩⟩
    · rw [natInfCycleSeq_def, ite_eq_right hi, Nat.toPNat'_coe, ite_eq_left (by omega)]
      exact ⟨Nat.le_add_right _ _, ⟨2 * (-i).toNat, by rw [mul_comm]; omega⟩⟩
  · rintro ⟨hle, hdvd⟩
    set q : ℕ := ((n : ℕ) - a) / d; have hm : q * d = (n : ℕ) - a := Nat.div_mul_cancel hdvd
    have hqZ : ((n : ℕ) : ℤ) = (a : ℤ) + (q : ℤ) * (d : ℤ) := by
      exact_mod_cast (by omega : (n : ℕ) = (a : ℕ) + q * d)
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨-((k : ℕ) : ℤ), PNat.coe_inj.mp (Int.ofNat.inj ?_)⟩
      simp only [Int.ofNat_eq_natCast]
      rw [natInfCycleSeq_nonpos (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))]
      have h2k : (2 : ℤ) * (k : ℤ) = (q : ℤ) := by exact_mod_cast (by omega : 2 * k = q)
      rw [show (a : ℤ) - 2 * (-((k : ℕ) : ℤ)) * (d : ℤ) = (a : ℤ) + (2 * (k : ℤ)) * (d : ℤ)
        from by ring, h2k, ← hqZ]
    · refine ⟨((k + 1 : ℕ) : ℤ), PNat.coe_inj.mp (Int.ofNat.inj ?_)⟩
      simp only [Int.ofNat_eq_natCast]
      rw [natInfCycleSeq_pos (by exact_mod_cast Nat.succ_pos k)]
      have h2k : 2 * ((k + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by
        have hkZ : (2 : ℤ) * (k : ℤ) + 1 = (q : ℤ) := by
          exact_mod_cast (by omega : 2 * k + 1 = q)
        rw [Nat.cast_add, Nat.cast_one]; linarith
      rw [h2k, ← hqZ]

/-- The infinite cycle $\Gamma_{a,d} = (x_i)_{i \in \mathbb{Z}}$ in `Perm ℕ+`, acting by
`x_i ↦ x_{i+1}` on `Set.range (Papers.arxiv_2206_04021.natInfCycleSeq a d)` and fixing all other
elements of `ℕ+`, constructed explicitly via the parity of `(n - a) / d`. -/
def natInfCycle (a d : ℕ+) : Perm ℕ+ where
  toFun n :=
    if (a : ℕ) ≤ n ∧ (d : ℕ) ∣ ((n : ℕ) - a) then
      let q := ((n : ℕ) - a) / d
      if q = 0 then n + d else if q % 2 = 0 then ((n : ℕ) - 2 * d).toPNat' else n + 2 * d
    else n
  invFun n :=
    if (a : ℕ) ≤ n ∧ (d : ℕ) ∣ ((n : ℕ) - a) then
      let q := ((n : ℕ) - a) / d
      if q = 1 then ((n : ℕ) - d).toPNat'
      else if q % 2 = 0 then n + 2 * d
      else ((n : ℕ) - 2 * d).toPNat'
    else n
  left_inv n := by
    dsimp only; have h2c : ((2 : ℕ+) : ℕ) = 2 := rfl
    have hquot : ∀ (q' : ℕ) (m : ℕ+), (m : ℕ) = (a : ℕ) + q' * d →
        ((a : ℕ) ≤ m ∧ (d : ℕ) ∣ ((m : ℕ) - a)) ∧ ((m : ℕ) - a) / d = q' := fun q' m hm' ↦
      ⟨⟨by omega, ⟨q', by rw [mul_comm]; omega⟩⟩,
        by rw [show (m : ℕ) - a = q' * d by omega, Nat.mul_div_cancel _ d.pos]⟩
    by_cases h : (a : ℕ) ≤ n ∧ (d : ℕ) ∣ ((n : ℕ) - a)
    · have hm := Nat.div_mul_cancel h.2; generalize ((n : ℕ) - a) / d = q at *
      have ha := a.pos; rw [ite_eq_left h]
      by_cases hq0 : q = 0
      · have hna : (n : ℕ) = a := by rw [hq0, zero_mul] at hm; omega
        obtain ⟨h1, hq'⟩ := hquot 1 (n + d) (by rw [PNat.add_coe]; omega)
        rw [ite_eq_left hq0, ite_eq_left h1, ite_eq_left hq']
        exact PNat.coe_inj.mp (by rw [Nat.toPNat'_coe, PNat.add_coe, ite_eq_left (by omega)]; omega)
      · by_cases hpar : q % 2 = 0
        · have h2d : 2 * (d : ℕ) ≤ q * d := Nat.mul_le_mul_right _ (by omega : 2 ≤ q)
          have hsub : (((n : ℕ) - 2 * d).toPNat' : ℕ) = (n : ℕ) - 2 * d := by
            rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
          obtain ⟨h1, hq'⟩ :=
            hquot (q - 2) ((n : ℕ) - 2 * d).toPNat' (by rw [hsub, Nat.sub_mul]; omega)
          rw [ite_eq_right hq0, ite_eq_left hpar, ite_eq_left h1,
            ite_eq_right (by rw [hq']; omega), ite_eq_left (by rw [hq']; omega)]
          exact PNat.coe_inj.mp (by rw [PNat.add_coe, PNat.mul_coe, h2c, hsub]; omega)
        · obtain ⟨h1, hq'⟩ := hquot (q + 2) (n + 2 * d)
            (by rw [PNat.add_coe, PNat.mul_coe, h2c, Nat.add_mul]; omega)
          rw [ite_eq_right hq0, ite_eq_right hpar, ite_eq_left h1,
            ite_eq_right (by rw [hq']; omega), ite_eq_right (by rw [hq']; omega)]
          exact PNat.coe_inj.mp (by
            rw [Nat.toPNat'_coe, ite_eq_left (by rw [PNat.add_coe, PNat.mul_coe, h2c]; omega),
              PNat.add_coe, PNat.mul_coe, h2c]; omega)
    · rw [ite_eq_right h, ite_eq_right h]
  right_inv n := by
    dsimp only; have h2c : ((2 : ℕ+) : ℕ) = 2 := rfl
    have hquot : ∀ (q' : ℕ) (m : ℕ+), (m : ℕ) = (a : ℕ) + q' * d →
        ((a : ℕ) ≤ m ∧ (d : ℕ) ∣ ((m : ℕ) - a)) ∧ ((m : ℕ) - a) / d = q' := fun q' m hm' ↦
      ⟨⟨by omega, ⟨q', by rw [mul_comm]; omega⟩⟩,
        by rw [show (m : ℕ) - a = q' * d by omega, Nat.mul_div_cancel _ d.pos]⟩
    by_cases h : (a : ℕ) ≤ n ∧ (d : ℕ) ∣ ((n : ℕ) - a)
    · have hm := Nat.div_mul_cancel h.2; generalize ((n : ℕ) - a) / d = q at *
      have ha := a.pos; rw [ite_eq_left h]
      by_cases hq1 : q = 1
      · have hnd : (n : ℕ) = a + d := by rw [hq1, one_mul] at hm; omega
        have hsub : (((n : ℕ) - d).toPNat' : ℕ) = (n : ℕ) - d := by
          rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
        obtain ⟨h1, hq0'⟩ := hquot 0 ((n : ℕ) - d).toPNat' (by rw [hsub]; omega)
        rw [ite_eq_left hq1, ite_eq_left h1, ite_eq_left hq0']
        exact PNat.coe_inj.mp (by rw [PNat.add_coe, hsub]; omega)
      · by_cases hpar : q % 2 = 0
        · obtain ⟨h1, hq'⟩ := hquot (q + 2) (n + 2 * d)
            (by rw [PNat.add_coe, PNat.mul_coe, h2c, Nat.add_mul]; omega)
          rw [ite_eq_right hq1, ite_eq_left hpar, ite_eq_left h1,
            ite_eq_right (by rw [hq']; omega), ite_eq_left (by rw [hq']; omega)]
          exact PNat.coe_inj.mp (by
            rw [Nat.toPNat'_coe, ite_eq_left (by rw [PNat.add_coe, PNat.mul_coe, h2c]; omega),
              PNat.add_coe, PNat.mul_coe, h2c]; omega)
        · have h2d : 2 * (d : ℕ) ≤ q * d := Nat.mul_le_mul_right _ (by omega : 2 ≤ q)
          have hsub : (((n : ℕ) - 2 * d).toPNat' : ℕ) = (n : ℕ) - 2 * d := by
            rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
          obtain ⟨h1, hq'⟩ :=
            hquot (q - 2) ((n : ℕ) - 2 * d).toPNat' (by rw [hsub, Nat.sub_mul]; omega)
          rw [ite_eq_right hq1, ite_eq_right hpar, ite_eq_left h1,
            ite_eq_right (by rw [hq']; omega), ite_eq_right (by rw [hq']; omega)]
          exact PNat.coe_inj.mp (by rw [PNat.add_coe, PNat.mul_coe, h2c, hsub]; omega)
    · rw [ite_eq_right h, ite_eq_right h]

/-- Definitional unfolding of `Papers.arxiv_2206_04021.natInfCycle`. -/
lemma natInfCycle_def (a d n : ℕ+) :
    natInfCycle a d n =
      if (a : ℕ) ≤ n ∧ (d : ℕ) ∣ ((n : ℕ) - a) then
        let q := ((n : ℕ) - a) / d
        if q = 0 then n + d else if q % 2 = 0 then ((n : ℕ) - 2 * d).toPNat' else n + 2 * d
      else n := by rfl

/-- `Papers.arxiv_2206_04021.natInfCycle a d` shifts `natInfCycleSeq a d i` to index `i + 1`. -/
@[simp] theorem natInfCycle_apply_seq (a d : ℕ+) (i : ℤ) :
    natInfCycle a d (natInfCycleSeq a d i) = natInfCycleSeq a d (i + 1) := by
  have hmem := (mem_range_natInfCycleSeq_iff a d (natInfCycleSeq a d i)).mp ⟨i, rfl⟩
  rw [natInfCycle_def, ite_eq_left hmem]
  apply PNat.coe_inj.mp; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
  have hm := Nat.div_mul_cancel hmem.2
  have hqZ : (((((natInfCycleSeq a d i : ℕ) - a) / d : ℕ) : ℤ) * d) =
      ((natInfCycleSeq a d i : ℕ) : ℤ) - a := by have hle := hmem.1; omega
  have hd_pos : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr d.ne_zero
  rcases lt_trichotomy i 0 with hneg | rfl | hpos
  · have hq : ((natInfCycleSeq a d i : ℕ) - a) / d = 2 * (-i).toNat := by
      have hmul : (((((natInfCycleSeq a d i : ℕ) - a) / d : ℕ) : ℤ) * d) =
          ((2 * (-i).toNat : ℕ) : ℤ) * d := by
        rw [hqZ, natInfCycleSeq_nonpos hneg.le]
        have : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
        push_cast; rw [this]; ring
      exact Int.ofNat.inj (mul_right_cancel₀ hd_pos hmul)
    have hi1 : 1 ≤ (-i).toNat := by omega
    have hle2 : 2 * (d : ℕ) ≤ (((natInfCycleSeq a d i : ℕ) - a) / d) * d :=
      Nat.mul_le_mul_right _ (by rw [hq]; exact Nat.mul_le_mul_left 2 hi1)
    rw [hm] at hle2; have hle := hmem.1; have ha := a.pos
    have h2d : 2 * (d : ℕ) ≤ natInfCycleSeq a d i := by omega
    have hi0 : (-i).toNat ≠ 0 := by omega
    rw [ite_eq_right (by rw [hq]; exact Nat.mul_ne_zero (by decide) hi0),
      ite_eq_left (by rw [hq]; exact Nat.mul_mod_right 2 _), Nat.toPNat'_coe,
      ite_eq_left (by omega : 0 < (natInfCycleSeq a d i : ℕ) - 2 * d), Nat.cast_sub h2d,
      natInfCycleSeq_nonpos hneg.le, natInfCycleSeq_nonpos (by omega)]
    push_cast; ring
  · have hq0 : ((natInfCycleSeq a d 0 : ℕ) - a) / d = 0 := by
      rw [natInfCycleSeq_zero, Nat.sub_self, Nat.zero_div]
    rw [ite_eq_left hq0, zero_add, natInfCycleSeq_zero, natInfCycleSeq_one]
  · have hq : ((natInfCycleSeq a d i : ℕ) - a) / d = 2 * i.toNat - 1 := by
      have hmul : (((((natInfCycleSeq a d i : ℕ) - a) / d : ℕ) : ℤ) * d) =
          ((2 * i.toNat - 1 : ℕ) : ℤ) * d := by
        rw [hqZ, natInfCycleSeq_pos hpos]
        have hi_nat : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * i.toNat)]; push_cast; rw [hi_nat]; ring
      exact Int.ofNat.inj (mul_right_cancel₀ hd_pos hmul)
    have h2c : ((2 : ℕ+) : ℕ) = 2 := rfl
    rw [ite_eq_right (by rw [hq]; omega), ite_eq_right (by rw [hq]; omega), PNat.add_coe,
      PNat.mul_coe, h2c, Nat.cast_add, Nat.cast_mul, natInfCycleSeq_pos hpos,
      natInfCycleSeq_pos (by omega)]
    push_cast; ring

/-- The inverse of `Papers.arxiv_2206_04021.natInfCycle a d` shifts `natInfCycleSeq a d i` to
index `i - 1`. -/
@[simp] theorem natInfCycle_symm_apply_seq (a d : ℕ+) (i : ℤ) :
    (natInfCycle a d)⁻¹ (natInfCycleSeq a d i) = natInfCycleSeq a d (i - 1) := by
  rw [Perm.inv_def, Equiv.symm_apply_eq]; simp [sub_add_cancel]

/-- Integer powers of `Papers.arxiv_2206_04021.natInfCycle a d` shift `natInfCycleSeq a d i` by
`k`. -/
@[simp] theorem natInfCycle_zpow_apply_seq (a d : ℕ+) (k i : ℤ) :
    (natInfCycle a d ^ k) (natInfCycleSeq a d i) = natInfCycleSeq a d (i + k) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_one_add, mul_apply, ih, natInfCycle_apply_seq]; ring_nf
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, mul_apply, ih,
      natInfCycle_symm_apply_seq]; ring_nf

/-- `Papers.arxiv_2206_04021.natInfCycle a d` fixes elements outside
`Set.range (Papers.arxiv_2206_04021.natInfCycleSeq a d)`. -/
theorem natInfCycle_apply_of_notMem {a d n : ℕ+}
    (hn : n ∉ Set.range (natInfCycleSeq a d)) : natInfCycle a d n = n := by
  rw [mem_range_natInfCycleSeq_iff] at hn; rw [natInfCycle_def, ite_eq_right hn]

/-- The inverse of `Papers.arxiv_2206_04021.natInfCycle a d` fixes elements outside
`Set.range (Papers.arxiv_2206_04021.natInfCycleSeq a d)`. -/
theorem natInfCycle_symm_apply_of_notMem {a d n : ℕ+}
    (hn : n ∉ Set.range (natInfCycleSeq a d)) : (natInfCycle a d)⁻¹ n = n := by
  rw [Perm.inv_def, Equiv.symm_apply_eq, natInfCycle_apply_of_notMem hn]

/-- Integer powers of `Papers.arxiv_2206_04021.natInfCycle a d` fix elements outside
`Set.range (Papers.arxiv_2206_04021.natInfCycleSeq a d)`. -/
theorem natInfCycle_zpow_apply_of_notMem {a d n : ℕ+} (k : ℤ)
    (hn : n ∉ Set.range (natInfCycleSeq a d)) : (natInfCycle a d ^ k) n = n := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_one_add, mul_apply, ih, natInfCycle_apply_of_notMem hn]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, mul_apply, ih,
      natInfCycle_symm_apply_of_notMem hn]

/-- Every point on `Papers.arxiv_2206_04021.natInfCycleSeq a d` has minimal period `0` under
`Papers.arxiv_2206_04021.natInfCycle a d`. -/
theorem minimalPeriod_natInfCycle_of_mem {a d n : ℕ+} (hn : n ∈ Set.range (natInfCycleSeq a d)) :
    Function.minimalPeriod (natInfCycle a d) n = 0 := by
  obtain ⟨i, rfl⟩ := hn; rw [orbitMinPeriod_eq_zero_iff]; intro k hk
  rw [← zpow_natCast, natInfCycle_zpow_apply_seq] at hk
  exact k.ne_zero (by have := natInfCycleSeq_injective a d hk; omega)

/-- Every point outside `Set.range (Papers.arxiv_2206_04021.natInfCycleSeq a d)` has minimal
period `1` under `Papers.arxiv_2206_04021.natInfCycle a d`. -/
theorem minimalPeriod_natInfCycle_of_notMem {a d n : ℕ+}
    (hn : n ∉ Set.range (natInfCycleSeq a d)) :
    Function.minimalPeriod (natInfCycle a d) n = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (natInfCycle_apply_of_notMem hn)

/-- Any two points in `Set.range (Papers.arxiv_2206_04021.natInfCycleSeq a d)` lie in the same
`Papers.arxiv_2206_04021.natInfCycle` orbit. -/
theorem sameCycle_natInfCycle_of_mem {a d m n : ℕ+}
    (hm : m ∈ Set.range (natInfCycleSeq a d)) (hn : n ∈ Set.range (natInfCycleSeq a d)) :
    (natInfCycle a d).SameCycle m n := by
  obtain ⟨i, rfl⟩ := hm; obtain ⟨j, rfl⟩ := hn
  exact ⟨j - i, by rw [natInfCycle_zpow_apply_seq, add_sub_cancel]⟩

/-- Two points `m, n : ℕ+` lie in the same cycle of `Papers.arxiv_2206_04021.natInfCycle a d`
iff `m = n` or both lie in `Set.range (Papers.arxiv_2206_04021.natInfCycleSeq a d)`. -/
theorem sameCycle_natInfCycle_iff (a d m n : ℕ+) :
    (natInfCycle a d).SameCycle m n ↔
      m = n ∨ (m ∈ Set.range (natInfCycleSeq a d) ∧ n ∈ Set.range (natInfCycleSeq a d)) :=
  ⟨fun ⟨k, hk⟩ ↦ by
    by_cases hm : m ∈ Set.range (natInfCycleSeq a d)
    · right; obtain ⟨i, rfl⟩ := hm
      exact ⟨⟨i, rfl⟩, ⟨i + k, hk ▸ (natInfCycle_zpow_apply_seq a d k i).symm⟩⟩
    · left; exact hk ▸ (natInfCycle_zpow_apply_of_notMem k hm).symm,
   by rintro (rfl | ⟨hm, hn⟩); exacts [SameCycle.refl _ _, sameCycle_natInfCycle_of_mem hm hn]⟩

end ConcreteCycles

end Papers.arxiv_2206_04021
