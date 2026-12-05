module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "On Higher Partial Derivatives
   of Implicit Functions and their Combinatorics", arXiv:2212.10172,
   https://arxiv.org/abs/2212.10172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10172.BuildingBlocks
public import Papers.arxiv_2212_10172.PartitionIndex
public import Papers.arxiv_2212_10172.MultinomialIdentity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Expansion for Higher Partial Derivatives of Implicit Functions

This module formalizes the multinomial expansion and reduction to the classical partial-derivative
formula from Section 4 of Shaul Zemel, "On Higher Partial Derivatives of Implicit Functions and
their Combinatorics" (`arXiv:2212.10172v1`):

- **Public RHS definitions**: `coeffvalRhs` (Theorem 14), `fiZeroRhs` (Equation (8)),
  `expDeltaJfyrRhs` (Lemma 18), and `claseltsRhs` (Theorem 17), each with a `_def` lemma.
- **Lemma 18 (`lemma_expDeltaJfyr_rhs`)**: multinomial expansion of `coeffvalRhs f p I` into
  `expDeltaJfyrRhs f p I` via the involution `(J, r, K) ↦ (J - K, r + |K|, K)`.
- **Theorem 17 (`coeffvalRhs_eq_claseltsRhs`)**: reduction of `coeffvalRhs f p I` to
  `claseltsRhs f p I` via Proposition 19 (`prop_sumZgamma_partMult`).
- **Degree-1 and vanishing-gradient specializations**: `claseltsRhs_single_one`,
  `coeffvalRhs_eq_fiZeroRhs`, and `claseltsRhs_eq_fiZeroRhs`.

## Axiom profile

All proofs in this module use only standard Lean axioms.
-/

namespace Papers.arxiv_2212_10172

open scoped BigOperators ContDiff Nat
open Finset MultiIndex

public section

/-! ### 1. Public RHS Definitions -/

/-- Right-hand side of the general `Δ`-expansion formula for `y_I` (Theorem 14). -/
noncomputable def coeffvalRhs {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (I : MultiIndex N) : ℝ :=
  ∑ α : ASet I,
    ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
      (∏ q ∈ α.1.support, deltaOp f (MultiIndex.mixedPartialDeriv 0 q.2 f) q.1 p ^ α.1 q) /
      MultiIndex.partialCoordY f p ^ (I.degree + totalParts α.1)

/-- Unfolding formula for `coeffvalRhs`. -/
theorem coeffvalRhs_def {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (I : MultiIndex N) :
    coeffvalRhs f p I =
      ∑ α : ASet I,
        ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
          (∏ q ∈ α.1.support,
            deltaOp f (MultiIndex.mixedPartialDeriv 0 q.2 f) q.1 p ^ α.1 q) /
          MultiIndex.partialCoordY f p ^ (I.degree + totalParts α.1) := by
  rfl

/-- Right-hand side of the simplified formula for `y_I` when `f_i = 0` for all `i`
(Equation (8)). -/
noncomputable def fiZeroRhs {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (I : MultiIndex N) : ℝ :=
  ∑ α : ASet I,
    ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
      (∏ q ∈ α.1.support, MultiIndex.mixedPartialDeriv q.1 q.2 f p ^ α.1 q) /
      MultiIndex.partialCoordY f p ^ totalParts α.1

/-- Unfolding formula for `fiZeroRhs`. -/
theorem fiZeroRhs_def {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (I : MultiIndex N) :
    fiZeroRhs f p I =
      ∑ α : ASet I,
        ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
          (∏ q ∈ α.1.support, MultiIndex.mixedPartialDeriv q.1 q.2 f p ^ α.1 q) /
          MultiIndex.partialCoordY f p ^ totalParts α.1 := by
  rfl

/-- Right-hand side of the expanded multinomial sum over `B_{I,g}` and `Z_γ` (Lemma 18). -/
noncomputable def expDeltaJfyrRhs {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (I : MultiIndex N) : ℝ :=
  ∑ g ∈ Finset.Icc 1 (2 * I.degree - 1),
    ∑ γ : BgSet I g,
      (((-1 : ℝ) ^ g *
          (((g - (∑ i : Fin N, γ.1 (Pi.single i 1, 0)) - 1).factorial : ℝ) *
            (I.factorial : ℝ)) /
          (∏ q ∈ γ.1.support,
            (((q.2.factorial : ℝ) * (q.1.factorial : ℝ)) ^ γ.1 q))) *
        (∑ q : ZSet γ.1,
          ∏ t ∈ q.1.support,
            ((multinomialMulti t.2.1 t.2.2 : ℝ) ^ q.1 t) / ((q.1 t).factorial : ℝ))) *
      ((∏ q ∈ γ.1.support, MultiIndex.mixedPartialDeriv q.1 q.2 f p ^ γ.1 q) /
        MultiIndex.partialCoordY f p ^ g)

/-- Unfolding formula for `expDeltaJfyrRhs`. -/
theorem expDeltaJfyrRhs_def {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (I : MultiIndex N) :
    expDeltaJfyrRhs f p I =
      ∑ g ∈ Finset.Icc 1 (2 * I.degree - 1),
        ∑ γ : BgSet I g,
          (((-1 : ℝ) ^ g *
              (((g - (∑ i : Fin N, γ.1 (Pi.single i 1, 0)) - 1).factorial : ℝ) *
                (I.factorial : ℝ)) /
              (∏ q ∈ γ.1.support,
                (((q.2.factorial : ℝ) * (q.1.factorial : ℝ)) ^ γ.1 q))) *
            (∑ q : ZSet γ.1,
              ∏ t ∈ q.1.support,
                ((multinomialMulti t.2.1 t.2.2 : ℝ) ^ q.1 t) / ((q.1 t).factorial : ℝ))) *
          ((∏ q ∈ γ.1.support, MultiIndex.mixedPartialDeriv q.1 q.2 f p ^ γ.1 q) /
            MultiIndex.partialCoordY f p ^ g) := by
  rfl

/-- Right-hand side of the classical partial-derivative formula for `y_I` (Theorem 17). -/
noncomputable def claseltsRhs {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (I : MultiIndex N) : ℝ :=
  ∑ g ∈ Finset.Icc 1 (2 * I.degree - 1),
    ∑ γ : BgSet I g,
      ((-1 : ℝ) ^ g * clasCoeff γ.1 / MultiIndex.partialCoordY f p ^ g) *
        (∏ q ∈ γ.1.support, MultiIndex.mixedPartialDeriv q.1 q.2 f p ^ γ.1 q)

/-- Unfolding formula for `claseltsRhs`. -/
theorem claseltsRhs_def {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (I : MultiIndex N) :
    claseltsRhs f p I =
      ∑ g ∈ Finset.Icc 1 (2 * I.degree - 1),
        ∑ γ : BgSet I g,
          ((-1 : ℝ) ^ g * clasCoeff γ.1 / MultiIndex.partialCoordY f p ^ g) *
            (∏ q ∈ γ.1.support, MultiIndex.mixedPartialDeriv q.1 q.2 f p ^ γ.1 q) := by
  rfl

/-! ### 2. Private Combinatorial and Multinomial Expansion Helpers -/

private theorem isA_support_degree_add_le {N : ℕ} {I : MultiIndex N} {m : PartMult N}
    (hm : IsA I m) {q : PartPair N} (hq : q ∈ m.support) :
    q.1.degree + q.2 ≤ I.degree := by
  have ⟨hvan, hmulti, hbal⟩ := (isA_iff I m).mp hm
  let m' : PartMult N := m - Finsupp.single q 1
  have hmq : 1 ≤ m q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
  have hm_eq : m' + Finsupp.single q 1 = m := Finsupp.ext fun x ↦ by
    by_cases hxq : x = q
    · subst hxq; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_eq_same]; omega
    · simp [m', hxq]
  have h2le : 2 * totalParts m' ≤ totalDegree m' + totalYOrder m' := by
    rw [totalParts_def, totalDegree_eq_sum, totalYOrder_def]
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hxm' : m' x ≠ 0 := Finsupp.mem_support_iff.mp hx
    have hle_m : m' x ≤ m x := by simp only [m', Finsupp.tsub_apply]; exact Nat.sub_le _ _
    have hx2 : 2 ≤ x.1.degree + x.2 := by
      by_contra hlt; exact (by omega : m x ≠ 0) (hvan x (by omega))
    simpa [Nat.add_mul] using Nat.mul_le_mul_right (m' x) hx2
  have hparts : totalParts m' + 1 = totalParts m := by simpa using congrArg totalParts hm_eq
  have hdeg : totalDegree m' + q.1.degree = I.degree := by
    have := congrArg totalDegree hm_eq
    rw [totalDegree_add, totalDegree_single, mul_one] at this
    rw [this, totalDegree_def, hmulti]
  have hy : totalYOrder m' + q.2 = totalYOrder m := by simpa using congrArg totalYOrder hm_eq
  omega

private theorem finite_hist_bounded {α : Type*} (S : Finset α) (c : ℕ) :
    Finite {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c} := by
  let f : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c} → (S → Fin (c + 1)) :=
    fun q x ↦ ⟨q.1 x.1, by
      by_cases hx : x.1 ∈ q.1.support
      · have hle : q.1 x.1 ≤ q.1.sum fun _ v ↦ v := by
          rw [Finsupp.sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
        rw [q.2.2] at hle; omega
      · rw [Finsupp.notMem_support_iff.mp hx]; omega⟩
  exact Finite.of_injective f fun q₁ q₂ h ↦ Subtype.ext <| Finsupp.ext fun a ↦ by
    by_cases ha : a ∈ S
    · exact congrArg Fin.val (congrFun h ⟨a, ha⟩)
    · rw [Finsupp.notMem_support_iff.mp fun hm ↦ ha (q₁.2.1 hm),
          Finsupp.notMem_support_iff.mp fun hm ↦ ha (q₂.2.1 hm)]

private theorem finset_sum_pow_eq_sum_finsupp {α : Type*} (S : Finset α) (c : ℕ) (w : α → ℝ)
    [Fintype {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c}] :
    (∑ a ∈ S, w a) ^ c =
      ∑ q : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c},
        (c.factorial : ℝ) * ∏ a ∈ q.1.support, (w a ^ (q.1 a) / ((q.1 a).factorial : ℝ)) := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.sum_empty]
    cases c with
    | zero =>
      rw [Finset.sum_eq_single (⟨0, by simp, by simp⟩ :
        {q : α →₀ ℕ // q.support ⊆ ∅ ∧ (q.sum fun _ v ↦ v) = 0})]
      · simp
      · intro q _ hne
        exfalso; apply hne
        exact Subtype.ext <| Finsupp.ext fun a ↦ by
          by_contra ha
          exact Finset.notMem_empty a (q.2.1 (Finsupp.mem_support_iff.mpr ha))
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    | succ c =>
      have _ : IsEmpty {q : α →₀ ℕ // q.support ⊆ ∅ ∧ (q.sum fun _ v ↦ v) = c + 1} :=
        ⟨fun q ↦ by
          have h0 : q.1 = 0 := Finsupp.ext fun a ↦ by
            by_contra ha
            exact Finset.notMem_empty a (q.2.1 (Finsupp.mem_support_iff.mpr ha))
          have hsum := q.2.2; rw [h0] at hsum; simp at hsum⟩
      simp
  | insert a S ha ih =>
    have _ : ∀ k : Fin (c + 1),
        Fintype {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c - k.1} := fun k ↦
      have _ := finite_hist_bounded S (c - k.1); Fintype.ofFinite _
    let e : {q : α →₀ ℕ // q.support ⊆ insert a S ∧ (q.sum fun _ v ↦ v) = c} ≃
        Σ k : Fin (c + 1),
          {q' : α →₀ ℕ // q'.support ⊆ S ∧ (q'.sum fun _ v ↦ v) = c - k.1} :=
      { toFun := fun q ↦
          have hle : q.1 a ≤ c := by
            by_cases hmem : a ∈ q.1.support
            · have h1 : q.1 a ≤ q.1.sum fun _ v ↦ v := by
                rw [Finsupp.sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
              have h2 := q.2.2; omega
            · rw [Finsupp.notMem_support_iff.mp hmem]; exact Nat.zero_le c
          ⟨⟨q.1 a, Nat.lt_succ_of_le hle⟩,
           ⟨q.1.erase a,
            fun b hb ↦ by
              have hne : b ≠ a := (Finsupp.mem_support_iff.mp hb) ∘ fun h ↦ by simp [h]
              have hmem : b ∈ q.1.support := by
                have := Finsupp.mem_support_iff.mp hb
                rw [Finsupp.erase_ne hne] at this; exact Finsupp.mem_support_iff.mpr this
              exact (Finset.mem_insert.mp (q.2.1 hmem)).resolve_left hne,
            by
              have hsum := congrArg (fun m : α →₀ ℕ ↦ m.sum fun _ v ↦ v)
                (Finsupp.erase_add_single a q.1)
              rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                Finsupp.sum_single_index rfl, q.2.2] at hsum
              dsimp only; omega⟩⟩
        invFun := fun p ↦
          ⟨Finsupp.single a p.1.1 + p.2.1,
           fun b hb ↦ by
             by_cases hba : b = a
             · rw [hba]; exact Finset.mem_insert_self a S
             · have hne : p.2.1 b ≠ 0 := by
                 simpa [Finsupp.single_eq_of_ne hba] using Finsupp.mem_support_iff.mp hb
               exact Finset.mem_insert_of_mem (p.2.2.1 (Finsupp.mem_support_iff.mpr hne)),
           by
             rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
               Finsupp.sum_single_index rfl, p.2.2.2]
             have := p.1.2; omega⟩
        left_inv := fun q ↦ Subtype.ext <| by
          dsimp only; rw [add_comm]; exact Finsupp.erase_add_single a q.1
        right_inv := fun p ↦ by
          rcases p with ⟨⟨k, hk⟩, ⟨q', hq'S, hq'sum⟩⟩
          have hq'a : q' a = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ ha (hq'S hm)
          have hk' : (Finsupp.single a k + q') a = k := by simp [hq'a]
          have heq_erase : (Finsupp.single a k + q').erase a = q' := Finsupp.ext fun b ↦ by
            by_cases hba : b = a
            · rw [hba]; simp [hq'a]
            · simp [hba]
          refine Sigma.ext (Fin.ext hk')
            ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hk']).mpr heq_erase) }
    rw [Finset.sum_insert ha, add_pow, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ w a ^ k * (∑ b ∈ S, w b) ^ (c - k) * (c.choose k : ℝ)) (c + 1)]
    have hRHS :
        (∑ q : {q : α →₀ ℕ // q.support ⊆ insert a S ∧ (q.sum fun _ v ↦ v) = c},
          (c.factorial : ℝ) * ∏ b ∈ q.1.support, (w b ^ q.1 b / ((q.1 b).factorial : ℝ))) =
        ∑ k : Fin (c + 1),
          ∑ q' : {q' : α →₀ ℕ // q'.support ⊆ S ∧ (q'.sum fun _ v ↦ v) = c - k.1},
            (c.factorial : ℝ) * (w a ^ k.1 / (k.1.factorial : ℝ)) *
              ∏ b ∈ q'.1.support, (w b ^ q'.1 b / ((q'.1 b).factorial : ℝ)) := by
      rw [Fintype.sum_equiv e _
        (fun p ↦ (c.factorial : ℝ) * (w a ^ p.1.1 / (p.1.1.factorial : ℝ)) *
          ∏ b ∈ p.2.1.support, (w b ^ p.2.1 b / ((p.2.1 b).factorial : ℝ)))
        (fun q ↦ ?_), Fintype.sum_sigma]
      have hprod :
          (∏ b ∈ q.1.support, (w b ^ q.1 b / ((q.1 b).factorial : ℝ))) =
            (w a ^ q.1 a / ((q.1 a).factorial : ℝ)) *
              ∏ b ∈ (q.1.erase a).support,
                (w b ^ (q.1.erase a b) / (((q.1.erase a) b).factorial : ℝ)) := by
        by_cases hmem : a ∈ q.1.support
        · rw [← Finset.mul_prod_erase q.1.support _ hmem, Finsupp.support_erase]
          congr 1
          exact Finset.prod_congr rfl fun b hb ↦ by
            rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hb)]
        · simp [Finsupp.notMem_support_iff.mp hmem]
      rw [hprod]; dsimp only [e, Equiv.coe_fn_mk]; ring
    rw [hRHS]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih (c - k.1), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    have hch : (c.choose k.1 : ℝ) * (k.1.factorial : ℝ) * ((c - k.1).factorial : ℝ) =
        (c.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp k.2)
    have hkf : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hkf]
    linear_combination (w a ^ k.1 *
      ∏ b ∈ q'.1.support, (w b ^ q'.1 b / ((q'.1 b).factorial : ℝ))) * hch

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

private theorem finsupp_sum_finset_sum {ι α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (s : Finset ι) (f : ι → α →₀ M) (g : α → M → N)
    (hg0 : ∀ a, g a 0 = 0) (hgadd : ∀ a x y, g a (x + y) = g a x + g a y) :
    (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finsupp.sum_add_index' hg0 hgadd, ih, Finset.sum_insert hi]

private theorem mapDomain_congr_on_support {α β M : Type*} [AddCommMonoid M]
    (q : α →₀ M) {f₁ f₂ : α → β} (h : ∀ x ∈ q.support, f₁ x = f₂ x) :
    q.mapDomain f₁ = q.mapDomain f₂ := by
  classical
  simp only [Finsupp.mapDomain, Finsupp.sum]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]

private theorem mapDomain_apply_eq_sum_ite {α β : Type*} [DecidableEq β]
    (q : α →₀ ℕ) (f : α → β) (b : β) :
    q.mapDomain f b = q.sum fun x c ↦ if f x = b then c else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum, finsupp_finset_sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hfx : f x = b
  · subst hfx; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm hfx), ite_eq_right_iff.mpr fun h ↦ absurd h hfx]

private theorem mapDomain_support_of_injOn {α β : Type*} [DecidableEq β]
    (q : α →₀ ℕ) {f : α → β} (hinj : Set.InjOn f q.support) :
    (q.mapDomain f).support = q.support.image f := by
  ext y
  rw [Finsupp.mem_support_iff, mapDomain_apply_eq_sum_ite, Finsupp.sum, Finset.mem_image]
  constructor
  · intro hne
    obtain ⟨x, hx, hfx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    by_cases hxy : f x = y
    · exact ⟨x, hx, hxy⟩
    · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hxy) hfx
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.sum_eq_single x]
    · simp [Finsupp.mem_support_iff.mp hx]
    · intro x' hx' hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd (hinj hx' hx h) hne
    · intro hx'; exact absurd hx hx'

private theorem mapDomain_prod_of_injOn {α β : Type*}
    (q : α →₀ ℕ) {f : α → β} (hinj : Set.InjOn f q.support) (G : β → ℕ → ℝ) :
    ∏ y ∈ (q.mapDomain f).support, G y (q.mapDomain f y) = ∏ x ∈ q.support, G (f x) (q x) := by
  classical
  rw [mapDomain_support_of_injOn q hinj,
    Finset.prod_image (fun x₁ hx₁ x₂ hx₂ h ↦ hinj hx₁ hx₂ h)]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have happ : q.mapDomain f (f x) = q x := by
    rw [mapDomain_apply_eq_sum_ite, Finsupp.sum, Finset.sum_eq_single x]
    · simp
    · intro x' hx' hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (hinj hx' hx h) hne
    · intro hx'; exact absurd hx hx'
  rw [happ]

private theorem mapDomain_prod_pow {α β : Type*} (q : α →₀ ℕ) (f : α → β) (F : β → ℝ) :
    ∏ y ∈ q.support, F (f y) ^ q y = ∏ a ∈ (q.mapDomain f).support, F a ^ (q.mapDomain f a) := by
  change (q.prod fun y c ↦ F (f y) ^ c) = (q.mapDomain f).prod fun a c ↦ F a ^ c
  exact (Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)).symm

private theorem single_pair_inj {N : ℕ} :
    Function.Injective (fun i : Fin N ↦ ((Pi.single i 1 : MultiIndex N), (0 : ℕ))) := by
  intro i j hij
  have h1 := congrArg (fun p : PartPair N ↦ p.1 i) hij
  by_contra hne; simp [Pi.single_eq_of_ne hne] at h1

private theorem sum_single_pair_apply_single {N : ℕ} (s1 : MultiIndex N) (i : Fin N) :
    (∑ j : Fin N, Finsupp.single ((Pi.single j 1 : MultiIndex N), (0 : ℕ)) (s1 j))
      (Pi.single i 1, 0) = s1 i := by
  rw [finsupp_finset_sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; exact Finsupp.single_eq_of_ne fun h ↦ hji (single_pair_inj h.symm)
  · intro hi; exact absurd (mem_univ i) hi

private theorem sum_single_pair_apply_ge_two {N : ℕ} (s1 : MultiIndex N) {p : PartPair N}
    (hp : 2 ≤ p.1.degree + p.2) :
    (∑ j : Fin N, Finsupp.single ((Pi.single j 1 : MultiIndex N), (0 : ℕ)) (s1 j)) p = 0 := by
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne fun h ↦ ?_
  rw [h, MultiIndex.degree_single] at hp; omega

private theorem sum_single_pair_apply_zero {N : ℕ} (s1 : MultiIndex N) (r : ℕ) :
    (∑ j : Fin N, Finsupp.single ((Pi.single j 1 : MultiIndex N), (0 : ℕ)) (s1 j)) (0, r) = 0 := by
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne fun h ↦ ?_
  have h1 := congrArg (fun p : PartPair N ↦ p.1 j) h; simp at h1

private theorem totalParts_sum_single_pair {N : ℕ} (s1 : MultiIndex N) :
    totalParts (∑ j : Fin N, Finsupp.single ((Pi.single j 1 : MultiIndex N), (0 : ℕ)) (s1 j)) =
      ∑ j : Fin N, s1 j := by
  rw [totalParts_def, finsupp_sum_finset_sum _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  exact Finset.sum_congr rfl fun j _ ↦ Finsupp.sum_single_index rfl

private theorem totalYOrder_sum_single_pair {N : ℕ} (s1 : MultiIndex N) :
    totalYOrder (∑ j : Fin N, Finsupp.single ((Pi.single j 1 : MultiIndex N), (0 : ℕ)) (s1 j)) =
      0 := by
  rw [totalYOrder_def, finsupp_sum_finset_sum _ _ _ (fun _ ↦ Nat.mul_zero _)
    (fun _ _ _ ↦ Nat.mul_add _ _ _)]
  exact Finset.sum_eq_zero fun j _ ↦ by simp

private theorem totalMultiIndex_sum_single_pair {N : ℕ} (s1 : MultiIndex N) (i : Fin N) :
    totalMultiIndex
      (∑ j : Fin N, Finsupp.single ((Pi.single j 1 : MultiIndex N), (0 : ℕ)) (s1 j)) i = s1 i := by
  rw [totalMultiIndex_apply,
    finsupp_sum_finset_sum Finset.univ _ (fun (p : PartPair N) c ↦ c * p.1 i)
      (fun (p : PartPair N) ↦ Nat.zero_mul (p.1 i))
      (fun (p : PartPair N) x y ↦ Nat.add_mul x y (p.1 i)),
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Finsupp.sum_single_index, Pi.single_eq_of_ne (Ne.symm hji)]
  · intro hi; exact absurd (mem_univ i) hi

private theorem prod_pow_sum_single_pair {N : ℕ} (s1 : MultiIndex N) (F : PartPair N → ℝ) :
    (∑ j : Fin N, Finsupp.single ((Pi.single j 1 : MultiIndex N), (0 : ℕ)) (s1 j)).prod
      (fun a c ↦ F a ^ c) =
      ∏ j : Fin N, F (Pi.single j 1, 0) ^ s1 j := by
  have h : ∀ U : Finset (Fin N),
      (∑ j ∈ U, Finsupp.single ((Pi.single j 1 : MultiIndex N), (0 : ℕ)) (s1 j)).prod
        (fun a c ↦ F a ^ c) = ∏ j ∈ U, F (Pi.single j 1, 0) ^ s1 j := fun U ↦ by
    classical
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih =>
      rw [Finset.sum_insert ha,
        Finsupp.prod_add_index' (h := fun a c ↦ F a ^ c) (fun _ ↦ pow_zero _)
          (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun a c ↦ F a ^ c) (pow_zero _), ih,
        Finset.prod_insert ha]
  exact h Finset.univ

/-! ### 3. Intermediate `qt`-Expansion and Involution Bijection (Lemma 18) -/

private def IsQTilde {N : ℕ} (α : PartMult N) (q : ZMult N) : Prop :=
  (∀ x, q x ≠ 0 → 2 ≤ x.1.degree + x.2.1 ∧ x.2.2 ≤ x.1) ∧
    (∀ J r, 2 ≤ J.degree + r →
      (q.sum fun x c ↦ if x.1 = J ∧ x.2.1 = r then c else 0) = α (J, r))

private def fwdTriple {N : ℕ} (x : ZTriple N) : ZTriple N :=
  (x.1 - x.2.2, x.2.1 + x.2.2.degree, x.2.2)

private def invTriple {N : ℕ} (y : ZTriple N) : ZTriple N :=
  (y.1 + y.2.2, y.2.1 - y.2.2.degree, y.2.2)

private theorem inv_fwdTriple {N : ℕ} {x : ZTriple N} (hx : x.2.2 ≤ x.1) :
    invTriple (fwdTriple x) = x := by
  rcases x with ⟨J, r, K⟩
  exact Prod.ext (MultiIndex.sub_add_cancel hx)
    (Prod.ext (by dsimp only [fwdTriple, invTriple]; omega) rfl)

private theorem fwd_invTriple {N : ℕ} {y : ZTriple N} (hy : y.2.2.degree ≤ y.2.1) :
    fwdTriple (invTriple y) = y := by
  rcases y with ⟨H, t, K⟩
  dsimp only at hy
  exact Prod.ext (funext fun i ↦ by simp [fwdTriple, invTriple])
    (Prod.ext (by dsimp only [fwdTriple, invTriple]; omega) rfl)

private theorem fwdTriple_deg_add {N : ℕ} {x : ZTriple N} (hx : x.2.2 ≤ x.1) :
    (fwdTriple x).1.degree + (fwdTriple x).2.1 = x.1.degree + x.2.1 := by
  dsimp only [fwdTriple]
  rw [MultiIndex.degree_sub hx]
  have hle : x.2.2.degree ≤ x.1.degree := by
    simpa [MultiIndex.degree_def] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hx i
  omega

private theorem invTriple_deg_add {N : ℕ} {y : ZTriple N} (hy : y.2.2.degree ≤ y.2.1) :
    (invTriple y).1.degree + (invTriple y).2.1 = y.1.degree + y.2.1 := by
  dsimp only [invTriple]; rw [MultiIndex.degree_add]; omega

private theorem finite_qTilde {N : ℕ} (α : PartMult N) :
    Finite {q : ZMult N // IsQTilde α q} := by
  classical
  let S : Finset (ZTriple N) :=
    α.support.biUnion fun p ↦ (MultiIndex.iicFinset p.1).image fun K ↦ (p.1, p.2, K)
  let B : ℕ := totalParts α
  let f : {q : ZMult N // IsQTilde α q} → (S → Fin (B + 1)) := fun q x ↦
    ⟨q.1 x.1, by
      by_cases hx : x.1 ∈ q.1.support
      · have hge := (q.2.1 x.1 (Finsupp.mem_support_iff.mp hx)).1
        have h1 : q.1 x.1 ≤ α (x.1.1, x.1.2.1) := by
          rw [← q.2.2 x.1.1 x.1.2.1 hge, Finsupp.sum]
          simpa using Finset.single_le_sum
            (f := fun y ↦ if y.1 = x.1.1 ∧ y.2.1 = x.1.2.1 then q.1 y else 0)
            (fun _ _ ↦ Nat.zero_le _) hx
        have h2 : α (x.1.1, x.1.2.1) ≤ B := by
          by_cases hm : (x.1.1, x.1.2.1) ∈ α.support
          · dsimp only [B]; rw [totalParts_def, Finsupp.sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
          · rw [Finsupp.notMem_support_iff.mp hm]; exact Nat.zero_le B
        omega
      · rw [Finsupp.notMem_support_iff.mp hx]; omega⟩
  refine Finite.of_injective f fun q₁ q₂ h ↦ Subtype.ext <| Finsupp.ext fun x ↦ ?_
  have hsupp : ∀ q : {q : ZMult N // IsQTilde α q}, q.1.support ⊆ S := fun q y hy ↦ by
    have ⟨hge, hle⟩ := q.2.1 y (Finsupp.mem_support_iff.mp hy)
    have hpos : 0 < α (y.1, y.2.1) := by
      rw [← q.2.2 y.1 y.2.1 hge, Finsupp.sum]
      have h1 : q.1 y ≤ ∑ z ∈ q.1.support, if z.1 = y.1 ∧ z.2.1 = y.2.1 then q.1 z else 0 := by
        simpa using Finset.single_le_sum
          (f := fun z ↦ if z.1 = y.1 ∧ z.2.1 = y.2.1 then q.1 z else 0)
          (fun _ _ ↦ Nat.zero_le _) hy
      have := Finsupp.mem_support_iff.mp hy; omega
    exact Finset.mem_biUnion.mpr ⟨(y.1, y.2.1), Finsupp.mem_support_iff.mpr (by omega),
      Finset.mem_image.mpr ⟨y.2.2, MultiIndex.mem_iicFinset_iff.mpr hle, rfl⟩⟩
  by_cases hx : x ∈ S
  · exact congrArg Fin.val (congrFun h ⟨x, hx⟩)
  · rw [Finsupp.notMem_support_iff.mp fun hm ↦ hx (hsupp q₁ hm),
        Finsupp.notMem_support_iff.mp fun hm ↦ hx (hsupp q₂ hm)]

private noncomputable instance instFintypeQTilde {N : ℕ} (α : PartMult N) :
    Fintype {q : ZMult N // IsQTilde α q} :=
  have _ := finite_qTilde α
  Fintype.ofFinite _

private theorem qTilde_mapDomain_eq {N : ℕ} {I : MultiIndex N} {α : ASet I}
    {q : ZMult N} (hq : IsQTilde α.1 q) :
    q.mapDomain (fun x ↦ (x.1, x.2.1)) = α.1 := by
  classical
  have ⟨hvan, _, _⟩ := (isA_iff I α.1).mp α.2
  ext ⟨J, r⟩
  rw [mapDomain_apply_eq_sum_ite]
  by_cases hge : 2 ≤ J.degree + r
  · rw [← hq.2 J r hge, Finsupp.sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [Prod.ext_iff]
  · rw [hvan (J, r) (by dsimp only; omega), Finsupp.sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hge_x := (hq.1 x (Finsupp.mem_support_iff.mp hx)).1
    exact ite_eq_right_iff.mpr fun h ↦ by
      have ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2] at hge_x; omega

private theorem isB_decomp_of_isZGamma {N : ℕ} {I : MultiIndex N} {γ : PartMult N}
    (hγ : IsB I γ) {q : ZMult N} (hq : IsZGamma γ q) :
    γ = q.mapDomain (fun y ↦ (y.1, y.2.1)) +
      ∑ i : Fin N, Finsupp.single (Pi.single i 1, 0) (γ (Pi.single i 1, 0)) := by
  classical
  have ⟨hγ00, hγ01, _, _⟩ := (isB_iff I γ).mp hγ
  have ⟨hq1, hq2, _⟩ := (isZGamma_iff γ q).mp hq
  ext ⟨H, t⟩
  rw [Finsupp.add_apply, mapDomain_apply_eq_sum_ite]
  by_cases hge : 2 ≤ H.degree + t
  · rw [sum_single_pair_apply_ge_two (fun i ↦ γ (Pi.single i 1, 0)) (p := (H, t)) hge, add_zero,
      ← hq2 H t hge, Finsupp.sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [Prod.ext_iff]
  · have hzero : (q.sum fun y c ↦ if (y.1, y.2.1) = (H, t) then c else 0) = 0 := by
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hge_y := (hq1 y (Finsupp.mem_support_iff.mp hy)).1
      exact ite_eq_right_iff.mpr fun h ↦ by
        have ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2] at hge_y; omega
    rw [hzero, zero_add]
    by_cases hγp : γ (H, t) = 0
    · rw [hγp, finsupp_finset_sum_apply]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h : (H, t) = (Pi.single j 1, 0)
      · rw [h]; simp [← h, hγp]
      · exact Finsupp.single_eq_of_ne h
    · have hvalid : isValidBEntry (H, t) :=
        (isValidBEntry_iff (H, t)).mpr ⟨fun h ↦ hγp (h ▸ hγ00), fun h ↦ hγp (h ▸ hγ01)⟩
      rcases (isValidBEntry_iff_degree (H, t)).mp hvalid with h2 | ⟨h1, h0⟩
      · exact absurd h2 hge
      · obtain ⟨i, hi⟩ := degree_eq_one_iff.mp h1
        rw [show (H, t) = (Pi.single i 1, 0) from Prod.ext hi h0, sum_single_pair_apply_single]

private theorem sum_q_degree_eq_sum_single {N : ℕ} (q : ZMult N) :
    (q.sum fun y c ↦ y.2.2.degree * c) = ∑ i : Fin N, q.sum fun y c ↦ y.2.2 i * c := by
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [MultiIndex.degree_def, Finset.sum_mul]

private noncomputable def sigmaQTildeEquivSigmaZSet {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) :
    (Σ α : ASet I, {q : ZMult N // IsQTilde α.1 q}) ≃
      Σ g : Finset.Icc 1 (2 * I.degree - 1), Σ γ : BgSet I g.1, ZSet γ.1 := by
  classical
  refine
    { toFun := fun x ↦ ?_
      invFun := fun y ↦ ?_
      left_inv := fun x ↦ ?_
      right_inv := fun y ↦ ?_ }
  · rcases x with ⟨α, qt⟩
    have ⟨_, hα_multi, hα_bal⟩ := (isA_iff I α.1).mp α.2
    let q : ZMult N := qt.1.mapDomain fwdTriple
    let γ_ge2 : PartMult N := q.mapDomain (fun y ↦ (y.1, y.2.1))
    let s1 : MultiIndex N := fun i ↦ q.sum fun y c ↦ y.2.2 i * c
    let γ : PartMult N := γ_ge2 + ∑ i : Fin N, Finsupp.single (Pi.single i 1, 0) (s1 i)
    have hqt_inj : Set.InjOn fwdTriple (qt.1.support : Set (ZTriple N)) := fun x₁ hx₁ x₂ hx₂ h ↦ by
      rw [← inv_fwdTriple (qt.2.1 x₁ (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hx₁))).2,
        ← inv_fwdTriple (qt.2.1 x₂ (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hx₂))).2, h]
    have hq_valid : ∀ y, q y ≠ 0 → 2 ≤ y.1.degree + y.2.1 ∧ y.2.2.degree ≤ y.2.1 := fun y hy ↦ by
      have hmem : y ∈ (qt.1.mapDomain fwdTriple).support := Finsupp.mem_support_iff.mpr hy
      rw [mapDomain_support_of_injOn qt.1 hqt_inj] at hmem
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmem
      have ⟨hge, hle⟩ := qt.2.1 x (Finsupp.mem_support_iff.mp hx)
      exact ⟨by rw [fwdTriple_deg_add hle]; exact hge, by dsimp only [fwdTriple]; omega⟩
    have hα_map : qt.1.mapDomain (fun x ↦ (x.1, x.2.1)) = α.1 := qTilde_mapDomain_eq qt.2
    have hγ_ge2_lt : ∀ p : PartPair N, p.1.degree + p.2 < 2 → γ_ge2 p = 0 := fun p hp ↦ by
      rw [mapDomain_apply_eq_sum_ite, Finsupp.sum]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hge := (hq_valid y (Finsupp.mem_support_iff.mp hy)).1
      exact ite_eq_right_iff.mpr fun h ↦ by rw [← h] at hp; dsimp only at hp; omega
    have hγ_isB : IsB I γ := (isB_iff I γ).mpr <| by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [γ, Finsupp.add_apply, hγ_ge2_lt (0, 0) (by simp),
          sum_single_pair_apply_zero s1 0, add_zero]
      · simp only [γ, Finsupp.add_apply, hγ_ge2_lt (0, 1) (by simp),
          sum_single_pair_apply_zero s1 1, add_zero]
      · ext i
        simp only [γ, totalMultiIndex_add, Pi.add_apply, totalMultiIndex_sum_single_pair]
        have h1 : totalMultiIndex γ_ge2 i = qt.1.sum fun x c ↦ c * (fwdTriple x).1 i := by
          dsimp only [γ_ge2, q]
          rw [totalMultiIndex_apply,
            Finsupp.sum_mapDomain_index (h := fun (p : PartPair N) c ↦ c * p.1 i)
              (fun p ↦ Nat.zero_mul (p.1 i)) (fun p u v ↦ Nat.add_mul u v (p.1 i)),
            Finsupp.sum_mapDomain_index (h := fun (y : ZTriple N) c ↦ c * y.1 i)
              (fun y ↦ Nat.zero_mul (y.1 i)) (fun y u v ↦ Nat.add_mul u v (y.1 i))]
        have h2 : s1 i = qt.1.sum fun x c ↦ c * x.2.2 i := by
          dsimp only [s1, q]
          rw [Finsupp.sum_mapDomain_index (h := fun (y : ZTriple N) c ↦ y.2.2 i * c)
            (fun y ↦ Nat.mul_zero _) (fun y u v ↦ Nat.mul_add _ u v), Finsupp.sum, Finsupp.sum]
          exact Finset.sum_congr rfl fun x _ ↦ Nat.mul_comm _ _
        have hαi : I i = qt.1.sum fun x c ↦ c * x.1 i := by
          rw [← congrFun hα_multi i, ← congrArg (fun m ↦ totalMultiIndex m i) hα_map,
            totalMultiIndex_apply,
            Finsupp.sum_mapDomain_index (h := fun (p : PartPair N) c ↦ c * p.1 i)
              (fun p ↦ Nat.zero_mul (p.1 i)) (fun p u v ↦ Nat.add_mul u v (p.1 i))]
        rw [h1, h2, hαi, Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hle := (qt.2.1 x (Finsupp.mem_support_iff.mp hx)).2 i
        dsimp only [fwdTriple]; simp only [Pi.sub_apply]
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      · have hy_ge2 : totalYOrder γ_ge2 = qt.1.sum fun x c ↦ (fwdTriple x).2.1 * c := by
          dsimp only [γ_ge2, q]
          rw [totalYOrder_def,
            Finsupp.sum_mapDomain_index (h := fun (p : PartPair N) c ↦ p.2 * c)
              (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _),
            Finsupp.sum_mapDomain_index (h := fun (y : ZTriple N) c ↦ y.2.1 * c)
              (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
        have hp_ge2 : totalParts γ_ge2 = qt.1.sum fun _ c ↦ c := by
          dsimp only [γ_ge2, q]
          rw [totalParts_def,
            Finsupp.sum_mapDomain_index (h := fun (_ : PartPair N) c ↦ c)
              (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_mapDomain_index (h := fun (_ : ZTriple N) c ↦ c)
              (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        have hs1_sum : ∑ i : Fin N, s1 i = qt.1.sum fun x c ↦ x.2.2.degree * c := by
          dsimp only [s1]
          rw [← sum_q_degree_eq_sum_single]
          dsimp only [q]
          rw [Finsupp.sum_mapDomain_index (h := fun (y : ZTriple N) c ↦ y.2.2.degree * c)
              (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
          rfl
        have hα_parts : totalParts α.1 = qt.1.sum fun _ c ↦ c := by
          rw [← congrArg totalParts hα_map, totalParts_def,
            Finsupp.sum_mapDomain_index (h := fun (_ : PartPair N) c ↦ c)
              (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        have hα_y : totalYOrder α.1 = qt.1.sum fun x c ↦ x.2.1 * c := by
          rw [← congrArg totalYOrder hα_map, totalYOrder_def,
            Finsupp.sum_mapDomain_index (h := fun (p : PartPair N) c ↦ p.2 * c)
              (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
        have hsplit : (qt.1.sum fun x c ↦ (fwdTriple x).2.1 * c) =
            (qt.1.sum fun x c ↦ x.2.1 * c) + (qt.1.sum fun x c ↦ x.2.2.degree * c) := by
          simp only [fwdTriple, Finsupp.sum, Nat.add_mul, Finset.sum_add_distrib]
        rw [totalYOrder_add, totalParts_add, totalYOrder_sum_single_pair, add_zero,
          totalParts_sum_single_pair, hy_ge2, hp_ge2, hsplit, hs1_sum, ← hα_parts, ← hα_y]
        omega
    have hq_z : IsZGamma γ q := (isZGamma_iff γ q).mpr <| by
      refine ⟨hq_valid, fun H t hge ↦ ?_, fun i ↦ ?_⟩
      · simp only [γ, Finsupp.add_apply,
          sum_single_pair_apply_ge_two s1 (p := (H, t)) hge, add_zero]
        dsimp only [γ_ge2]
        rw [mapDomain_apply_eq_sum_ite, Finsupp.sum, Finsupp.sum]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [Prod.ext_iff]
      · simp only [γ, Finsupp.add_apply, hγ_ge2_lt (Pi.single i 1, 0) (by simp), zero_add,
          sum_single_pair_apply_single]; rfl
    exact ⟨⟨totalParts γ, Finset.mem_Icc.mpr (isB_bounds (by omega) hγ_isB)⟩,
      ⟨γ, (isBg_iff I (totalParts γ) γ).mpr ⟨hγ_isB, rfl⟩⟩, ⟨q, hq_z⟩⟩
  · rcases y with ⟨⟨g, hg⟩, ⟨γ, hγ_bg⟩, ⟨q, hq_z⟩⟩
    have ⟨hγ_isB, hγ_parts⟩ := (isBg_iff I g γ).mp hγ_bg
    have ⟨_, _, hγ_multi, hγ_bal⟩ := (isB_iff I γ).mp hγ_isB
    have ⟨hq1, _, hq3⟩ := (isZGamma_iff γ q).mp hq_z
    let qt : ZMult N := q.mapDomain invTriple
    let α : PartMult N := qt.mapDomain (fun x ↦ (x.1, x.2.1))
    have hq_inj : Set.InjOn invTriple (q.support : Set (ZTriple N)) := fun y₁ hy₁ y₂ hy₂ h ↦ by
      rw [← fwd_invTriple (hq1 y₁ (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hy₁))).2,
        ← fwd_invTriple (hq1 y₂ (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hy₂))).2, h]
    have hqt_valid : ∀ x, qt x ≠ 0 → 2 ≤ x.1.degree + x.2.1 ∧ x.2.2 ≤ x.1 := fun x hx ↦ by
      have hmem : x ∈ (q.mapDomain invTriple).support := Finsupp.mem_support_iff.mpr hx
      rw [mapDomain_support_of_injOn q hq_inj] at hmem
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
      have ⟨hge, hle⟩ := hq1 y (Finsupp.mem_support_iff.mp hy)
      exact ⟨by rw [invTriple_deg_add hle]; exact hge, fun i ↦ by simp [invTriple]⟩
    have hγ_decomp := isB_decomp_of_isZGamma hγ_isB hq_z
    let s1 : MultiIndex N := fun i ↦ γ (Pi.single i 1, 0)
    have hα_isA : IsA I α := (isA_iff I α).mpr <| by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rw [mapDomain_apply_eq_sum_ite, Finsupp.sum]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hge := (hqt_valid x (Finsupp.mem_support_iff.mp hx)).1
        exact ite_eq_right_iff.mpr fun h ↦ by rw [← h] at hp; dsimp only at hp; omega
      · ext i
        have hαi : totalMultiIndex α i = q.sum fun y c ↦ c * (invTriple y).1 i := by
          dsimp only [α, qt]
          rw [totalMultiIndex_apply,
            Finsupp.sum_mapDomain_index (h := fun (p : PartPair N) c ↦ c * p.1 i)
              (fun p ↦ Nat.zero_mul (p.1 i)) (fun p u v ↦ Nat.add_mul u v (p.1 i)),
            Finsupp.sum_mapDomain_index (h := fun (x : ZTriple N) c ↦ c * x.1 i)
              (fun x ↦ Nat.zero_mul (x.1 i)) (fun x u v ↦ Nat.add_mul u v (x.1 i))]
        have hIi : I i = (q.sum fun y c ↦ c * y.1 i) + (q.sum fun y c ↦ y.2.2 i * c) := by
          rw [← congrFun hγ_multi i, hγ_decomp, totalMultiIndex_add, Pi.add_apply,
            totalMultiIndex_sum_single_pair, totalMultiIndex_apply,
            Finsupp.sum_mapDomain_index (h := fun (p : PartPair N) c ↦ c * p.1 i)
              (fun p ↦ Nat.zero_mul (p.1 i)) (fun p u v ↦ Nat.add_mul u v (p.1 i)),
            ← hq3 i]
        rw [hαi, hIi]
        simp only [invTriple, Pi.add_apply, Finsupp.sum, Nat.mul_add, Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun y _ ↦ Nat.mul_comm _ _
      · have hα_parts : totalParts α = q.sum fun _ c ↦ c := by
          dsimp only [α, qt]
          rw [totalParts_def,
            Finsupp.sum_mapDomain_index (h := fun (_ : PartPair N) c ↦ c)
              (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_mapDomain_index (h := fun (_ : ZTriple N) c ↦ c)
              (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        have hα_y : totalYOrder α + (q.sum fun y c ↦ y.2.2.degree * c) =
            q.sum fun y c ↦ y.2.1 * c := by
          dsimp only [α, qt]
          rw [totalYOrder_def,
            Finsupp.sum_mapDomain_index (h := fun (p : PartPair N) c ↦ p.2 * c)
              (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _),
            Finsupp.sum_mapDomain_index (h := fun (x : ZTriple N) c ↦ x.2.1 * c)
              (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
          simp only [invTriple, Finsupp.sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [← Nat.add_mul, Nat.sub_add_cancel (hq1 y (Finsupp.mem_support_iff.mp hy)).2]
        have hγ_parts_eq : totalParts γ = (q.sum fun _ c ↦ c) + ∑ i : Fin N, s1 i := by
          conv_lhs => rw [hγ_decomp]
          rw [totalParts_add, totalParts_sum_single_pair, totalParts_def,
            Finsupp.sum_mapDomain_index (h := fun (_ : PartPair N) c ↦ c)
              (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        have hγ_y_eq : totalYOrder γ = q.sum fun y c ↦ y.2.1 * c := by
          conv_lhs => rw [hγ_decomp]
          rw [totalYOrder_add, totalYOrder_sum_single_pair, add_zero, totalYOrder_def,
            Finsupp.sum_mapDomain_index (h := fun (p : PartPair N) c ↦ p.2 * c)
              (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
        have hs1_sum : (q.sum fun y c ↦ y.2.2.degree * c) = ∑ i : Fin N, s1 i := by
          rw [sum_q_degree_eq_sum_single]; exact Finset.sum_congr rfl fun i _ ↦ hq3 i
        omega
    have hqt_is : IsQTilde α qt :=
      ⟨hqt_valid, fun J r _ ↦ by
        rw [mapDomain_apply_eq_sum_ite, Finsupp.sum, Finsupp.sum]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [Prod.ext_iff]⟩
    exact ⟨⟨α, hα_isA⟩, ⟨qt, hqt_is⟩⟩
  · rcases x with ⟨α, qt⟩
    have hqt_rt : (qt.1.mapDomain fwdTriple).mapDomain invTriple = qt.1 := by
      rw [← Finsupp.mapDomain_comp]
      simpa using mapDomain_congr_on_support qt.1 (f₁ := invTriple ∘ fwdTriple) (f₂ := id)
        fun z hz ↦ inv_fwdTriple (qt.2.1 z (Finsupp.mem_support_iff.mp hz)).2
    have hα_rt : ((qt.1.mapDomain fwdTriple).mapDomain invTriple).mapDomain (fun z ↦ (z.1, z.2.1)) =
        α.1 := by rw [hqt_rt]; exact qTilde_mapDomain_eq qt.2
    refine Sigma.ext (Subtype.ext hα_rt)
      ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hα_rt]).mpr hqt_rt)
  · rcases y with ⟨⟨g, hg⟩, ⟨γ, hγ_bg⟩, ⟨q, hq_z⟩⟩
    have ⟨hγ_isB, hγ_parts⟩ := (isBg_iff I g γ).mp hγ_bg
    have ⟨hq1, _, hq3⟩ := (isZGamma_iff γ q).mp hq_z
    have hq_rt : (q.mapDomain invTriple).mapDomain fwdTriple = q := by
      rw [← Finsupp.mapDomain_comp]
      simpa using mapDomain_congr_on_support q (f₁ := fwdTriple ∘ invTriple) (f₂ := id)
        fun z hz ↦ fwd_invTriple (hq1 z (Finsupp.mem_support_iff.mp hz)).2
    have hγ_rt :
        ((q.mapDomain invTriple).mapDomain fwdTriple).mapDomain (fun y ↦ (y.1, y.2.1)) +
          ∑ i : Fin N, Finsupp.single (Pi.single i 1, 0)
            (((q.mapDomain invTriple).mapDomain fwdTriple).sum fun y c ↦ y.2.2 i * c) = γ := by
      rw [hq_rt, show (∑ i : Fin N, Finsupp.single ((Pi.single i 1 : MultiIndex N), (0 : ℕ))
          (q.sum fun y c ↦ y.2.2 i * c)) =
          ∑ i : Fin N, Finsupp.single ((Pi.single i 1 : MultiIndex N), (0 : ℕ))
            (γ (Pi.single i 1, 0)) from
          Finset.sum_congr rfl fun i _ ↦ by rw [hq3 i]]
      exact (isB_decomp_of_isZGamma hγ_isB hq_z).symm
    have hg_rt : totalParts
        (((q.mapDomain invTriple).mapDomain fwdTriple).mapDomain (fun y ↦ (y.1, y.2.1)) +
          ∑ i : Fin N, Finsupp.single (Pi.single i 1, 0)
            (((q.mapDomain invTriple).mapDomain fwdTriple).sum fun y c ↦ y.2.2 i * c)) = g := by
      rw [hγ_rt]; exact hγ_parts
    refine Sigma.ext (Subtype.ext hg_rt) ?_
    dsimp only
    have hinner : ∀ (g' : ℕ) (hg' : g' = g) (h1 : IsBg I g' (
        ((q.mapDomain invTriple).mapDomain fwdTriple).mapDomain (fun y ↦ (y.1, y.2.1)) +
          ∑ i : Fin N, Finsupp.single (Pi.single i 1, 0)
            (((q.mapDomain invTriple).mapDomain fwdTriple).sum fun y c ↦ y.2.2 i * c)))
        (h2 : IsZGamma (
        ((q.mapDomain invTriple).mapDomain fwdTriple).mapDomain (fun y ↦ (y.1, y.2.1)) +
          ∑ i : Fin N, Finsupp.single (Pi.single i 1, 0)
            (((q.mapDomain invTriple).mapDomain fwdTriple).sum fun y c ↦ y.2.2 i * c))
          ((q.mapDomain invTriple).mapDomain fwdTriple)),
        HEq (⟨⟨_, h1⟩, ⟨_, h2⟩⟩ : Σ γ' : BgSet I g', ZSet γ'.1)
          (⟨⟨γ, hγ_bg⟩, ⟨q, hq_z⟩⟩ : Σ γ' : BgSet I g, ZSet γ'.1) := by
      rintro _ rfl h1 h2
      rw [heq_eq_eq]
      exact Sigma.ext (Subtype.ext hγ_rt)
        ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hγ_rt]).mpr hq_rt)
    exact hinner _ hg_rt _ _

private theorem alpha_term_eq_sum_qTilde {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} {I : MultiIndex N}
    (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p) (hfy : MultiIndex.partialCoordY f p ≠ 0)
    (α : ASet I) :
    let w' : MultiIndex N → ℕ → MultiIndex N → ℝ := fun J r K ↦
      ((-1 : ℝ) ^ K.degree * MultiIndex.mixedPartialDeriv (J - K) (r + K.degree) f p *
          MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) K) /
        (((r.factorial : ℝ) * (K.factorial : ℝ) * ((J - K).factorial : ℝ)) *
          MultiIndex.partialCoordY f p ^ K.degree)
    ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
        (∏ a ∈ α.1.support, deltaOp f (MultiIndex.mixedPartialDeriv 0 a.2 f) a.1 p ^ α.1 a) /
        MultiIndex.partialCoordY f p ^ (I.degree + totalParts α.1) =
      ∑ qt : {q : ZMult N // IsQTilde α.1 q},
        ((-1 : ℝ) ^ totalParts α.1 * ((totalYOrder α.1).factorial : ℝ) * (I.factorial : ℝ) /
            MultiIndex.partialCoordY f p ^ totalParts α.1) *
          ∏ x ∈ qt.1.support, (w' x.1 x.2.1 x.2.2) ^ (qt.1 x) / ((qt.1 x).factorial : ℝ) := by
  classical
  intro w'
  have ⟨hα_van, hα_multi, _⟩ := (isA_iff I α.1).mp α.2
  have hdelta : ∀ a ∈ α.1.support,
      deltaOp f (MultiIndex.mixedPartialDeriv 0 a.2 f) a.1 p =
        ((a.2.factorial : ℝ) * (a.1.factorial : ℝ) *
          MultiIndex.partialCoordY f p ^ a.1.degree) *
          ∑ K ∈ MultiIndex.iicFinset a.1, w' a.1 a.2 K := by
    intro a ha
    rw [deltaOp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hKa : K ≤ a.1 := MultiIndex.mem_iicFinset_iff.mp hK
    have hKdeg : K.degree ≤ a.1.degree := by
      simpa [MultiIndex.degree_def] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hKa i
    have hdeg_le : a.1.degree + a.2 ≤ I.degree := isA_support_degree_add_le α.2 ha
    have hmix : MultiIndex.mixedPartialDeriv (a.1 - K) K.degree
        (MultiIndex.mixedPartialDeriv 0 a.2 f) p =
        MultiIndex.mixedPartialDeriv (a.1 - K) (a.2 + K.degree) f p := by
      rw [MultiIndex.mixedPartialDeriv_add hf]
      · rw [add_zero, Nat.add_comm]
      · have hsub : (a.1 - K).degree = a.1.degree - K.degree := MultiIndex.degree_sub hKa
        simp only [minSmoothness_of_isRCLikeNormedField, MultiIndex.degree_zero]; norm_cast; omega
    have hpow_fy : MultiIndex.partialCoordY f p ^ a.1.degree =
        MultiIndex.partialCoordY f p ^ (a.1.degree - K.degree) *
          MultiIndex.partialCoordY f p ^ K.degree := by rw [← pow_add, Nat.sub_add_cancel hKdeg]
    have hrf : (a.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hKf : (K.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero K
    have hJKf : ((a.1 - K).factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero (a.1 - K)
    have hfyK : MultiIndex.partialCoordY f p ^ K.degree ≠ 0 := pow_ne_zero _ hfy
    rw [hmix, MultiIndex.cast_choose_eq_div hKa]
    dsimp only [w']; rw [hpow_fy]
    field_simp [hrf, hKf, hJKf, hfyK]
  have hprod_delta :
      (∏ a ∈ α.1.support, deltaOp f (MultiIndex.mixedPartialDeriv 0 a.2 f) a.1 p ^ α.1 a) =
        (∏ a ∈ α.1.support,
          ((a.2.factorial : ℝ) ^ α.1 a * (a.1.factorial : ℝ) ^ α.1 a)) *
        MultiIndex.partialCoordY f p ^ I.degree *
        (∏ a ∈ α.1.support, (∑ K ∈ MultiIndex.iicFinset a.1, w' a.1 a.2 K) ^ α.1 a) := by
    have h1 :
        (∏ a ∈ α.1.support, deltaOp f (MultiIndex.mixedPartialDeriv 0 a.2 f) a.1 p ^ α.1 a) =
          ∏ a ∈ α.1.support,
            (((a.2.factorial : ℝ) ^ α.1 a * (a.1.factorial : ℝ) ^ α.1 a) *
              MultiIndex.partialCoordY f p ^ (a.1.degree * α.1 a) *
              (∑ K ∈ MultiIndex.iicFinset a.1, w' a.1 a.2 K) ^ α.1 a) :=
      Finset.prod_congr rfl fun a ha ↦ by rw [hdelta a ha, mul_pow, mul_pow, mul_pow, ← pow_mul]
    rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have htd := totalDegree_eq_sum α.1
    rw [totalDegree_def, hα_multi, Finsupp.sum] at htd
    rw [← htd]
  have hcancel :
      ((-1 : ℝ) ^ totalParts α.1 * combCoeff α.1) *
          (∏ a ∈ α.1.support, deltaOp f (MultiIndex.mixedPartialDeriv 0 a.2 f) a.1 p ^ α.1 a) /
          MultiIndex.partialCoordY f p ^ (I.degree + totalParts α.1) =
        ((-1 : ℝ) ^ totalParts α.1 * ((totalYOrder α.1).factorial : ℝ) * (I.factorial : ℝ) /
            MultiIndex.partialCoordY f p ^ totalParts α.1) *
          ∏ a ∈ α.1.support,
            (((α.1 a).factorial : ℝ)⁻¹ *
              (∑ K ∈ MultiIndex.iicFinset a.1, w' a.1 a.2 K) ^ α.1 a) := by
    rw [hprod_delta, combCoeff_def, hα_multi, combCoeffDenom_def, Finsupp.prod, Nat.cast_prod]
    simp only [Nat.cast_mul, Nat.cast_pow, Finset.prod_mul_distrib, pow_add]
    have hA : (∏ a ∈ α.1.support, ((a.2.factorial : ℝ) ^ α.1 a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hB : (∏ a ∈ α.1.support, ((a.1.factorial : ℝ) ^ α.1 a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (MultiIndex.cast_factorial_ne_zero _)
    have hC : (∏ a ∈ α.1.support, ((α.1 a).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Finset.prod_inv_distrib]
    field_simp [hA, hB, hC, pow_ne_zero I.degree hfy, pow_ne_zero (totalParts α.1) hfy]
  rw [hcancel, ← Finset.mul_sum]
  congr 1
  let Slice : α.1.support → Type := fun a ↦
    {c : MultiIndex N →₀ ℕ // c.support ⊆ MultiIndex.iicFinset a.1.1 ∧
      (c.sum fun _ v ↦ v) = α.1 a.1}
  have _ : ∀ a : α.1.support, Fintype (Slice a) := fun a ↦
    have _ := finite_hist_bounded (MultiIndex.iicFinset a.1.1) (α.1 a.1); Fintype.ofFinite _
  have hfactor : ∀ a : α.1.support,
      ((α.1 a.1).factorial : ℝ)⁻¹ *
          (∑ K ∈ MultiIndex.iicFinset a.1.1, w' a.1.1 a.1.2 K) ^ α.1 a.1 =
        ∑ c : Slice a,
          ∏ K ∈ c.1.support, (w' a.1.1 a.1.2 K) ^ c.1 K / ((c.1 K).factorial : ℝ) := fun a ↦ by
    rw [finset_sum_pow_eq_sum_finsupp (MultiIndex.iicFinset a.1.1) (α.1 a.1) (w' a.1.1 a.1.2),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
  rw [← Finset.prod_attach α.1.support, ← Finset.univ_eq_attach,
    Finset.prod_congr rfl fun a _ ↦ hfactor a, Fintype.prod_sum]
  let mergeOf : ((a : α.1.support) → Slice a) → ZMult N := fun g ↦
    ∑ a : α.1.support, (g a).1.mapDomain (fun K ↦ (a.1.1, a.1.2, K))
  have hinjK : ∀ a : PartPair N, Function.Injective (fun K : MultiIndex N ↦ (a.1, a.2, K)) :=
    fun _ _ _ h ↦ congrArg (fun z : ZTriple N ↦ z.2.2) h
  let sliceOf : ZMult N → (a : α.1.support) → (MultiIndex N →₀ ℕ) := fun q a ↦
    q.comapDomain (fun K ↦ (a.1.1, a.1.2, K)) (hinjK a.1).injOn
  have hmerge_apply : ∀ g (x : ZTriple N),
      mergeOf g x =
        if h : (x.1, x.2.1) ∈ α.1.support then (g ⟨(x.1, x.2.1), h⟩).1 x.2.2 else 0 := by
    intro g x
    rw [show mergeOf g x =
        ∑ a : α.1.support, ((g a).1.mapDomain (fun K ↦ (a.1.1, a.1.2, K))) x from
      finsupp_finset_sum_apply _ _ x]
    by_cases hmem : (x.1, x.2.1) ∈ α.1.support
    · simp only [hmem, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨(x.1, x.2.1), hmem⟩ : α.1.support)]
      · exact Finsupp.mapDomain_apply_of_injective (hinjK (x.1, x.2.1)) _ x.2.2
      · intro a _ hne
        refine Finsupp.mapDomain_of_notMem_range _ x ?_
        rintro ⟨K, hK⟩
        exact hne (Subtype.ext (Prod.ext (congrArg (fun z : ZTriple N ↦ z.1) hK)
          (congrArg (fun z : ZTriple N ↦ z.2.1) hK)))
      · intro hnot; exact absurd (mem_univ _) hnot
    · simp only [hmem, ↓reduceDIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finsupp.mapDomain_of_notMem_range _ x ?_
      rintro ⟨K, hK⟩
      exact hmem ((Prod.ext (congrArg (fun z : ZTriple N ↦ z.1) hK)
        (congrArg (fun z : ZTriple N ↦ z.2.1) hK) : a.1 = (x.1, x.2.1)) ▸ a.2)
  have hmerge_sum : ∀ (g : (a : α.1.support) → Slice a) (G : ZTriple N → ℕ → ℕ),
      (∀ x, G x 0 = 0) → (∀ x u v, G x (u + v) = G x u + G x v) →
      (mergeOf g).sum G = ∑ a : α.1.support, (g a).1.sum fun K v ↦ G (a.1.1, a.1.2, K) v :=
    fun g G h0 hadd ↦ by
      rw [finsupp_sum_finset_sum Finset.univ _ _ h0 hadd]
      exact Finset.sum_congr rfl fun a _ ↦ Finsupp.sum_mapDomain_index h0 hadd
  have hq_mem : ∀ (q : {q : ZMult N // IsQTilde α.1 q}) (x : ZTriple N),
      q.1 x ≠ 0 → (x.1, x.2.1) ∈ α.1.support := fun q x hqx ↦ by
    have hge := (q.2.1 x hqx).1
    have hpos : 0 < α.1 (x.1, x.2.1) := by
      rw [← q.2.2 x.1 x.2.1 hge, Finsupp.sum]
      have h1 : q.1 x ≤ ∑ y ∈ q.1.support, if y.1 = x.1 ∧ y.2.1 = x.2.1 then q.1 y else 0 := by
        simpa using Finset.single_le_sum
          (f := fun y ↦ if y.1 = x.1 ∧ y.2.1 = x.2.1 then q.1 y else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hqx)
      omega
    exact Finsupp.mem_support_iff.mpr (by omega)
  let e : ((a : α.1.support) → Slice a) ≃ {q : ZMult N // IsQTilde α.1 q} :=
    { toFun := fun g ↦
        ⟨mergeOf g,
         fun x hqx ↦ by
           rw [hmerge_apply] at hqx
           split_ifs at hqx with hmem
           · refine ⟨by by_contra hlt
                        exact (Finsupp.mem_support_iff.mp hmem)
                          (hα_van (x.1, x.2.1) (by dsimp only; omega)),
               MultiIndex.mem_iicFinset_iff.mp
                 ((g ⟨(x.1, x.2.1), hmem⟩).2.1 (Finsupp.mem_support_iff.mpr hqx))⟩
           · exact absurd rfl hqx,
         fun J r _ ↦ by
           rw [hmerge_sum g (fun x c ↦ if x.1 = J ∧ x.2.1 = r then c else 0)
             (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)]
           by_cases hmem : (J, r) ∈ α.1.support
           · rw [Finset.sum_eq_single (⟨(J, r), hmem⟩ : α.1.support)]
             · simpa using (g ⟨(J, r), hmem⟩).2.2
             · intro a _ hne
               have hnot : ¬ (a.1.1 = J ∧ a.1.2 = r) := fun ⟨h1, h2⟩ ↦
                 hne (Subtype.ext (Prod.ext h1 h2))
               simp [hnot]
             · intro hnot; exact absurd (mem_univ _) hnot
           · rw [Finsupp.notMem_support_iff.mp hmem]
             refine Finset.sum_eq_zero fun a _ ↦ ?_
             have hnot : ¬ (a.1.1 = J ∧ a.1.2 = r) := fun ⟨h1, h2⟩ ↦
               hmem ((Prod.ext h1 h2 : a.1 = (J, r)) ▸ a.2)
             simp [hnot]⟩
      invFun := fun q a ↦
        ⟨sliceOf q.1 a,
         fun K hK ↦ MultiIndex.mem_iicFinset_iff.mpr
           (q.2.1 (a.1.1, a.1.2, K) (by simpa [sliceOf] using Finsupp.mem_support_iff.mp hK)).2,
         by
           have hge : 2 ≤ a.1.1.degree + a.1.2 := by
             by_contra hlt; exact (Finsupp.mem_support_iff.mp a.2) (hα_van a.1 (by omega))
           rw [← q.2.2 a.1.1 a.1.2 hge, Finsupp.sum, Finsupp.sum, ← Finset.sum_filter]
           refine Finset.sum_nbij' (fun K ↦ (a.1.1, a.1.2, K)) (fun y ↦ y.2.2) ?_ ?_ ?_ ?_ ?_
           · intro K hK
             exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr
               (by simpa [sliceOf] using Finsupp.mem_support_iff.mp hK), rfl, rfl⟩
           · intro y hy
             rw [Finset.mem_filter] at hy
             have hyeq : y = (a.1.1, a.1.2, y.2.2) := Prod.ext hy.2.1 (Prod.ext hy.2.2 rfl)
             rw [Finsupp.mem_support_iff]
             simpa [sliceOf, ← hyeq] using Finsupp.mem_support_iff.mp hy.1
           · intro _ _; rfl
           · intro y hy; rw [Finset.mem_filter] at hy
             exact (Prod.ext hy.2.1 (Prod.ext hy.2.2 rfl) : y = (a.1.1, a.1.2, y.2.2)).symm
           · intro K _; simp [sliceOf]⟩
      left_inv := fun g ↦ funext fun a ↦ Subtype.ext <| Finsupp.ext fun K ↦ by
        simp [sliceOf, hmerge_apply, a.2]
      right_inv := fun q ↦ Subtype.ext <| Finsupp.ext fun x ↦ by
        rw [hmerge_apply]
        by_cases hmem : (x.1, x.2.1) ∈ α.1.support
        · simp [hmem, sliceOf]
        · simp only [hmem, ↓reduceDIte]; symm
          by_contra hne; exact hmem (hq_mem q x hne) }
  refine Fintype.sum_equiv e _ _ fun g ↦ ?_
  have hsupp : (mergeOf g).support =
      Finset.univ.biUnion fun a : α.1.support ↦
        (g a).1.support.image fun K ↦ (a.1.1, a.1.2, K) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      have hne := Finsupp.mem_support_iff.mp hx
      rw [hmerge_apply] at hne
      split_ifs at hne with hmem
      · exact ⟨⟨(x.1, x.2.1), hmem⟩, x.2.2, Finsupp.mem_support_iff.mpr hne, rfl⟩
      · exact absurd rfl hne
    · rintro ⟨a, K, hK, rfl⟩
      rw [Finsupp.mem_support_iff, hmerge_apply]
      dsimp only
      simp only [a.2, ↓reduceDIte]
      exact Finsupp.mem_support_iff.mp hK
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset α.1.support) : Set α.1.support)
      (fun a : α.1.support ↦ (g a).1.support.image fun K ↦ (a.1.1, a.1.2, K)) := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨K₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨K₂, _, h2⟩ := Finset.mem_image.mp hx₂
    exact hne (Subtype.ext (Prod.ext (congrArg (fun z : ZTriple N ↦ z.1) h2).symm
      (congrArg (fun z : ZTriple N ↦ z.2.1) h2).symm))
  change (∏ a : α.1.support, ∏ K ∈ (g a).1.support,
      w' a.1.1 a.1.2 K ^ (g a).1 K / (((g a).1 K).factorial : ℝ)) =
    ∏ x ∈ (mergeOf g).support,
      w' x.1 x.2.1 x.2.2 ^ (mergeOf g x) / ((mergeOf g x).factorial : ℝ)
  rw [hsupp, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_image (fun _ _ _ _ h ↦ hinjK a.1 h)]
  refine Finset.prod_congr rfl fun K _ ↦ ?_
  rw [hmerge_apply]
  dsimp only
  simp only [a.2, ↓reduceDIte]

/-! ### 4. Core Theorems: Lemma 18 and Theorem 17 -/

/-- **Lemma 18 (multinomial expansion of `coeffvalRhs`)**: for `|I| ≥ 2`, `f` `C^{|I|}` at `p`,
and `f_y(p) ≠ 0`, expanding the `Δ`-expressions in `coeffvalRhs f p I` yields
`expDeltaJfyrRhs f p I`. -/
theorem lemma_expDeltaJfyr_rhs {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    {I : MultiIndex N} (hI : 2 ≤ I.degree) (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    coeffvalRhs f p I = expDeltaJfyrRhs f p I := by
  classical
  let w' : MultiIndex N → ℕ → MultiIndex N → ℝ := fun J r K ↦
    ((-1 : ℝ) ^ K.degree * MultiIndex.mixedPartialDeriv (J - K) (r + K.degree) f p *
        MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) K) /
      (((r.factorial : ℝ) * (K.factorial : ℝ) * ((J - K).factorial : ℝ)) *
        MultiIndex.partialCoordY f p ^ K.degree)
  rw [coeffvalRhs_def,
    Finset.sum_congr rfl fun α _ ↦ alpha_term_eq_sum_qTilde hf hfy α]
  rw [← Fintype.sum_sigma (f := fun x : Σ α : ASet I, {q : ZMult N // IsQTilde α.1 q} ↦
    ((-1 : ℝ) ^ totalParts x.1.1 * ((totalYOrder x.1.1).factorial : ℝ) * (I.factorial : ℝ) /
        MultiIndex.partialCoordY f p ^ totalParts x.1.1) *
      ∏ z ∈ x.2.1.support, (w' z.1 z.2.1 z.2.2) ^ (x.2.1 z) / ((x.2.1 z).factorial : ℝ))]
  let e := sigmaQTildeEquivSigmaZSet (I := I) hI
  rw [Fintype.sum_equiv e _ (fun y ↦
      (((-1 : ℝ) ^ y.1.1 *
          (((y.1.1 - (∑ i : Fin N, y.2.1.1 (Pi.single i 1, 0)) - 1).factorial : ℝ) *
            (I.factorial : ℝ)) /
          (∏ a ∈ y.2.1.1.support,
            (((a.2.factorial : ℝ) * (a.1.factorial : ℝ)) ^ y.2.1.1 a))) *
        (∏ t ∈ y.2.2.1.support,
          ((multinomialMulti t.2.1 t.2.2 : ℝ) ^ y.2.2.1 t) / ((y.2.2.1 t).factorial : ℝ))) *
      ((∏ a ∈ y.2.1.1.support, MultiIndex.mixedPartialDeriv a.1 a.2 f p ^ y.2.1.1 a) /
        MultiIndex.partialCoordY f p ^ y.1.1)) (fun x ↦ ?_)]
  · rw [Fintype.sum_sigma, expDeltaJfyrRhs_def, Finset.univ_eq_attach]
    dsimp only
    rw [Finset.sum_attach (Finset.Icc 1 (2 * I.degree - 1)) (fun g ↦
      ∑ y : (γ : BgSet I g) × ZSet γ.1,
        (((-1 : ℝ) ^ g *
            (((g - (∑ i : Fin N, y.1.1 (Pi.single i 1, 0)) - 1).factorial : ℝ) *
              (I.factorial : ℝ)) /
            (∏ a ∈ y.1.1.support,
              (((a.2.factorial : ℝ) * (a.1.factorial : ℝ)) ^ y.1.1 a))) *
          (∏ t ∈ y.2.1.support,
            ((multinomialMulti t.2.1 t.2.2 : ℝ) ^ y.2.1 t) / ((y.2.1 t).factorial : ℝ))) *
        ((∏ a ∈ y.1.1.support, MultiIndex.mixedPartialDeriv a.1 a.2 f p ^ y.1.1 a) /
          MultiIndex.partialCoordY f p ^ g))]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    dsimp only
    rw [Finset.mul_sum, Finset.sum_mul]
  · rcases x with ⟨α, qt⟩
    set y := e ⟨α, qt⟩
    set g : ℕ := y.1.1
    set γ : PartMult N := y.2.1.1
    set q : ZMult N := y.2.2.1
    have ⟨_, _, hα_bal⟩ := (isA_iff I α.1).mp α.2
    have ⟨hγ_isB, hγ_parts⟩ := (isBg_iff I g γ).mp y.2.1.2
    have ⟨hq1, _, hq3⟩ := (isZGamma_iff γ q).mp y.2.2.2
    have hq_def : q = qt.1.mapDomain fwdTriple := rfl
    have hq_inj : Set.InjOn invTriple (q.support : Set (ZTriple N)) := fun y₁ hy₁ y₂ hy₂ h ↦ by
      rw [← fwd_invTriple (hq1 y₁ (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hy₁))).2,
        ← fwd_invTriple (hq1 y₂ (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hy₂))).2, h]
    have hq_inv : q.mapDomain invTriple = qt.1 := by
      rw [hq_def, ← Finsupp.mapDomain_comp]
      simpa using mapDomain_congr_on_support qt.1 (f₁ := invTriple ∘ fwdTriple) (f₂ := id)
        fun z hz ↦ inv_fwdTriple (qt.2.1 z (Finsupp.mem_support_iff.mp hz)).2
    have hα_map : qt.1.mapDomain (fun z ↦ (z.1, z.2.1)) = α.1 := qTilde_mapDomain_eq qt.2
    let γ_ge2 : PartMult N := q.mapDomain (fun z ↦ (z.1, z.2.1))
    let s1 : MultiIndex N := fun i ↦ γ (Pi.single i 1, 0)
    have hγ_decomp : γ = γ_ge2 + ∑ i : Fin N, Finsupp.single (Pi.single i 1, 0) (s1 i) :=
      isB_decomp_of_isZGamma hγ_isB y.2.2.2
    have hsum_deg : (∑ z ∈ q.support, z.2.2.degree * q z) = ∑ i : Fin N, s1 i := by
      have h1 := sum_q_degree_eq_sum_single q
      rw [Finsupp.sum] at h1; rw [h1]
      exact Finset.sum_congr rfl fun i _ ↦ hq3 i
    have hα_parts : totalParts α.1 = qt.1.sum fun _ c ↦ c := by
      rw [← congrArg totalParts hα_map, totalParts_def,
        Finsupp.sum_mapDomain_index (h := fun (_ : PartPair N) c ↦ c)
          (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have hg_eq : g = totalParts α.1 + ∑ i : Fin N, s1 i := by
      rw [← hγ_parts, hγ_decomp, totalParts_add, totalParts_sum_single_pair, hα_parts]
      congr 1
      dsimp only [γ_ge2]
      rw [totalParts_def,
        Finsupp.sum_mapDomain_index (h := fun (_ : PartPair N) c ↦ c)
          (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        hq_def,
        Finsupp.sum_mapDomain_index (h := fun (_ : ZTriple N) c ↦ c)
          (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have hy_ord : totalYOrder α.1 = g - (∑ i : Fin N, s1 i) - 1 := by omega
    have hprod_reidx :
        (∏ z ∈ qt.1.support, (w' z.1 z.2.1 z.2.2) ^ (qt.1 z) / ((qt.1 z).factorial : ℝ)) =
          ∏ t ∈ q.support,
            (((-1 : ℝ) ^ t.2.2.degree / MultiIndex.partialCoordY f p ^ t.2.2.degree) ^ q t *
              (MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) t.2.2) ^ q t *
              ((MultiIndex.mixedPartialDeriv t.1 t.2.1 f p /
                ((t.2.1.factorial : ℝ) * (t.1.factorial : ℝ))) ^ q t) *
              (((multinomialMulti t.2.1 t.2.2 : ℝ) ^ q t) / ((q t).factorial : ℝ))) := by
      rw [← hq_inv, mapDomain_prod_of_injOn q hq_inj
        (fun z c ↦ (w' z.1 z.2.1 z.2.2) ^ c / (c.factorial : ℝ))]
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have hle : t.2.2.degree ≤ t.2.1 := (hq1 t (Finsupp.mem_support_iff.mp ht)).2
      have hsub_add : (t.1 + t.2.2) - t.2.2 = t.1 := by ext i; simp
      have hw_eq : w' (invTriple t).1 (invTriple t).2.1 (invTriple t).2.2 =
          ((-1 : ℝ) ^ t.2.2.degree / MultiIndex.partialCoordY f p ^ t.2.2.degree) *
            MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) t.2.2 *
            (MultiIndex.mixedPartialDeriv t.1 t.2.1 f p /
              ((t.2.1.factorial : ℝ) * (t.1.factorial : ℝ))) *
            (multinomialMulti t.2.1 t.2.2 : ℝ) := by
        dsimp only [w', invTriple]
        rw [hsub_add, Nat.sub_add_cancel hle, cast_multinomialMulti_eq_div hle]
        have h1 : ((t.2.1 - t.2.2.degree).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : (t.2.2.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero _
        have h3 : (t.1.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero _
        have h4 : (t.2.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [h1, h2, h3, h4, pow_ne_zero t.2.2.degree hfy]
      rw [hw_eq, mul_pow, mul_pow, mul_pow]; ring
    have hprod_sign_fy :
        (∏ t ∈ q.support,
          ((-1 : ℝ) ^ t.2.2.degree / MultiIndex.partialCoordY f p ^ t.2.2.degree) ^ q t) =
          (-1 : ℝ) ^ (∑ i : Fin N, s1 i) / MultiIndex.partialCoordY f p ^ (∑ i : Fin N, s1 i) := by
      simp only [div_pow, ← pow_mul, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum_deg]
    have hprod_fx :
        (∏ t ∈ q.support,
          (MultiIndex.monomial (fun i ↦ MultiIndex.partialCoordX i f p) t.2.2) ^ q t) =
          ∏ i : Fin N, MultiIndex.mixedPartialDeriv (Pi.single i 1) 0 f p ^ s1 i := by
      simp only [MultiIndex.monomial_def, ← Finset.prod_pow, ← pow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_pow_eq_pow_sum, MultiIndex.mixedPartialDeriv_single_one_zero]
      congr 1; simpa [Finsupp.sum] using hq3 i
    have hprod_deriv_γ :
        (∏ a ∈ γ.support, MultiIndex.mixedPartialDeriv a.1 a.2 f p ^ γ a) =
          (∏ t ∈ q.support, MultiIndex.mixedPartialDeriv t.1 t.2.1 f p ^ q t) *
            (∏ i : Fin N, MultiIndex.mixedPartialDeriv (Pi.single i 1) 0 f p ^ s1 i) := by
      change (γ.prod fun a c ↦ MultiIndex.mixedPartialDeriv a.1 a.2 f p ^ c) = _
      rw [hγ_decomp, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        prod_pow_sum_single_pair s1 (fun a ↦ MultiIndex.mixedPartialDeriv a.1 a.2 f p)]
      congr 1
      exact (mapDomain_prod_pow q (fun z ↦ (z.1, z.2.1))
        (fun a ↦ MultiIndex.mixedPartialDeriv a.1 a.2 f p)).symm
    have hprod_fac_γ :
        (∏ a ∈ γ.support, (((a.2.factorial : ℝ) * (a.1.factorial : ℝ)) ^ γ a)) =
          ∏ t ∈ q.support, (((t.2.1.factorial : ℝ) * (t.1.factorial : ℝ)) ^ q t) := by
      change (γ.prod fun a c ↦ ((a.2.factorial : ℝ) * (a.1.factorial : ℝ)) ^ c) = _
      rw [hγ_decomp, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        prod_pow_sum_single_pair s1 (fun a ↦ (a.2.factorial : ℝ) * (a.1.factorial : ℝ)),
        Finset.prod_eq_one fun j _ ↦ by simp, mul_one]
      exact (mapDomain_prod_pow q (fun z ↦ (z.1, z.2.1))
        (fun a ↦ (a.2.factorial : ℝ) * (a.1.factorial : ℝ))).symm
    have hprod_quot :
        (∏ t ∈ q.support,
          (MultiIndex.mixedPartialDeriv t.1 t.2.1 f p /
            ((t.2.1.factorial : ℝ) * (t.1.factorial : ℝ))) ^ q t) =
          (∏ t ∈ q.support, MultiIndex.mixedPartialDeriv t.1 t.2.1 f p ^ q t) /
            (∏ a ∈ γ.support, (((a.2.factorial : ℝ) * (a.1.factorial : ℝ)) ^ γ a)) := by
      simp only [div_pow, Finset.prod_div_distrib, hprod_fac_γ]
    change ((-1 : ℝ) ^ totalParts α.1 * ((totalYOrder α.1).factorial : ℝ) * (I.factorial : ℝ) /
        MultiIndex.partialCoordY f p ^ totalParts α.1) *
      (∏ z ∈ qt.1.support, (w' z.1 z.2.1 z.2.2) ^ (qt.1 z) / ((qt.1 z).factorial : ℝ)) =
      (((-1 : ℝ) ^ g *
          (((g - (∑ i : Fin N, s1 i) - 1).factorial : ℝ) * (I.factorial : ℝ)) /
          (∏ a ∈ γ.support, (((a.2.factorial : ℝ) * (a.1.factorial : ℝ)) ^ γ a))) *
        (∏ t ∈ q.support,
          ((multinomialMulti t.2.1 t.2.2 : ℝ) ^ q t) / ((q t).factorial : ℝ))) *
      ((∏ a ∈ γ.support, MultiIndex.mixedPartialDeriv a.1 a.2 f p ^ γ a) /
        MultiIndex.partialCoordY f p ^ g)
    rw [hprod_reidx, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      hprod_sign_fy, hprod_fx, hprod_quot, hprod_deriv_γ, hy_ord, hg_eq, pow_add, pow_add]
    have hfac_ne : (∏ a ∈ γ.support, (((a.2.factorial : ℝ) * (a.1.factorial : ℝ)) ^ γ a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦
        pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (MultiIndex.cast_factorial_ne_zero _))
    field_simp [pow_ne_zero (totalParts α.1) hfy, pow_ne_zero (∑ i : Fin N, s1 i) hfy, hfac_ne]

/-- **Theorem 17 (reduction to the classical formula)**: for `|I| ≥ 2`, `f` `C^{|I|}` at `p`, and
`f_y(p) ≠ 0`, `coeffvalRhs f p I` equals `claseltsRhs f p I`. -/
theorem coeffvalRhs_eq_claseltsRhs {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    {I : MultiIndex N} (hI : 2 ≤ I.degree) (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    coeffvalRhs f p I = claseltsRhs f p I := by
  classical
  rw [lemma_expDeltaJfyr_rhs hI hf hfy, expDeltaJfyrRhs_def, claseltsRhs_def]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  have ⟨hγB, hγg⟩ := (isBg_iff I g γ.1).mp γ.2
  have ⟨hγ00, hγ01, hγ_multi, hγ_bal⟩ := (isB_iff I γ.1).mp hγB
  have hlt : ∑ i : Fin N, γ.1 (Pi.single i 1, 0) < g := by
    have := isB_ge_two_sum_single_lt hI hγB; omega
  have hy_eq : totalYOrder γ.1 + 1 = g := by omega
  let s1 : MultiIndex N := fun i ↦ γ.1 (Pi.single i 1, 0)
  have hs1_le : (∑ i : Fin N, s1 i) ≤ g - 1 := by dsimp only [s1]; omega
  have hprop := prop_sumZgamma_partMult γ.1 hγ00 hγ01 g hy_eq hs1_le
  rw [← Finset.mul_sum] at hprop
  have hs1_deg : s1.degree ≤ g - 1 := by rw [MultiIndex.degree_def]; exact hs1_le
  have hmult : (multinomialMulti (g - 1) s1 : ℝ) =
      ((g - 1).factorial : ℝ) /
        ((s1.factorial : ℝ) * ((g - (∑ i : Fin N, γ.1 (Pi.single i 1, 0)) - 1).factorial : ℝ)) := by
    rw [cast_multinomialMulti_eq_div hs1_deg]
    have hsub : g - 1 - s1.degree = g - (∑ i : Fin N, γ.1 (Pi.single i 1, 0)) - 1 := by
      rw [MultiIndex.degree_def]; dsimp only [s1]; omega
    rw [hsub]
  have hs1_fac :
      (s1.factorial : ℝ) =
        ∏ a ∈ γ.1.support.filter (fun a ↦ ¬ (2 ≤ a.1.degree + a.2)), ((γ.1 a).factorial : ℝ) := by
    rw [MultiIndex.factorial_def, Nat.cast_prod]
    let S : Finset (PartPair N) := Finset.univ.image (fun i : Fin N ↦ (Pi.single i 1, 0))
    have h1 : (∏ i : Fin N, ((s1 i).factorial : ℝ)) = ∏ a ∈ S, ((γ.1 a).factorial : ℝ) := by
      rw [Finset.prod_image (fun a _ b _ h ↦ single_pair_inj h)]
    have hsub : γ.1.support.filter (fun a ↦ ¬ (2 ≤ a.1.degree + a.2)) ⊆ S := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have hne := Finsupp.mem_support_iff.mp ha.1
      have hvalid : isValidBEntry a :=
        (isValidBEntry_iff a).mpr ⟨fun h ↦ hne (h ▸ hγ00), fun h ↦ hne (h ▸ hγ01)⟩
      rcases (isValidBEntry_iff_degree a).mp hvalid with h2 | ⟨h1, h0⟩
      · exact absurd h2 ha.2
      · obtain ⟨i, hi⟩ := degree_eq_one_iff.mp h1
        exact Finset.mem_image.mpr ⟨i, mem_univ i, (Prod.ext hi h0).symm⟩
    rw [h1]; symm
    refine Finset.prod_subset hsub fun a ha hnot ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    have hnot_supp : (Pi.single i 1, 0) ∉ γ.1.support := fun hm ↦
      hnot (Finset.mem_filter.mpr ⟨hm, by simp⟩)
    rw [Finsupp.notMem_support_iff.mp hnot_supp, Nat.factorial_zero, Nat.cast_one]
  have hfac_all :
      (∏ a ∈ γ.1.support.filter (fun a ↦ 2 ≤ a.1.degree + a.2), ((γ.1 a).factorial : ℝ)) *
          (s1.factorial : ℝ) =
        ∏ a ∈ γ.1.support, ((γ.1 a).factorial : ℝ) := by
    rw [hs1_fac, Finset.prod_filter_mul_prod_filter_not]
  have hge2_ne :
      (∏ a ∈ γ.1.support.filter (fun a ↦ 2 ≤ a.1.degree + a.2), ((γ.1 a).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsumZ :
      (∑ q : ZSet γ.1,
        ∏ t ∈ q.1.support,
          ((multinomialMulti t.2.1 t.2.2 : ℝ) ^ q.1 t) / ((q.1 t).factorial : ℝ)) =
        ((g - 1).factorial : ℝ) /
          ((∏ a ∈ γ.1.support, ((γ.1 a).factorial : ℝ)) *
            ((g - (∑ i : Fin N, γ.1 (Pi.single i 1, 0)) - 1).factorial : ℝ)) := by
    have h1 :
        (∑ q : ZSet γ.1,
          ∏ t ∈ q.1.support,
            ((multinomialMulti t.2.1 t.2.2 : ℝ) ^ q.1 t) / ((q.1 t).factorial : ℝ)) =
          (multinomialMulti (g - 1) s1 : ℝ) /
            (∏ a ∈ γ.1.support.filter (fun a ↦ 2 ≤ a.1.degree + a.2), ((γ.1 a).factorial : ℝ)) :=
      (eq_div_iff_mul_eq hge2_ne).mpr (by rw [mul_comm]; exact hprop)
    rw [h1, hmult, div_div, ← hfac_all]
    have hA : (s1.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero s1
    have hB : ((g - (∑ i : Fin N, γ.1 (Pi.single i 1, 0)) - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hge2_ne, hA, hB]
  rw [hsumZ, clasCoeff_eq_combCoeff, combCoeff_def, hγ_multi,
    show totalYOrder γ.1 = g - 1 by omega, combCoeffDenom_def, Finsupp.prod, Nat.cast_prod]
  simp only [Nat.cast_mul, Nat.cast_pow, Finset.prod_mul_distrib, mul_pow]
  have h1 : (∏ a ∈ γ.1.support, ((a.2.factorial : ℝ) ^ γ.1 a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have h2 : (∏ a ∈ γ.1.support, ((a.1.factorial : ℝ) ^ γ.1 a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (MultiIndex.cast_factorial_ne_zero _)
  have h3 : (∏ a ∈ γ.1.support, ((γ.1 a).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : ((g - (∑ i : Fin N, γ.1 (Pi.single i 1, 0)) - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2, h3, h4, pow_ne_zero g hfy]

/-! ### 5. Degree-1 Case and `f_i = 0` Specializations -/

/-- Degree-1 case of `claseltsRhs`: for `I = e_i`, `claseltsRhs f p (Pi.single i 1)` reduces to
`-f_i(p) / f_y(p)`. -/
theorem claseltsRhs_single_one {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (i : Fin N) :
    claseltsRhs f p (Pi.single i 1) =
      -MultiIndex.partialCoordX i f p / MultiIndex.partialCoordY f p := by
  rw [claseltsRhs_def, MultiIndex.degree_single]
  have hIcc : Finset.Icc 1 (2 * 1 - 1) = {1} := by decide
  rw [hIcc, Finset.sum_singleton]
  let _ : Unique (BgSet (Pi.single i 1) 1) :=
    { default := ⟨Finsupp.single (Pi.single i 1, 0) 1,
        (isBg_iff _ _ _).mpr ⟨(isB_singleton i _).mpr rfl, by simp⟩⟩
      uniq := fun γ ↦ Subtype.ext ((isB_singleton i γ.1).mp ((isBg_iff _ _ _).mp γ.2).1) }
  rw [Fintype.sum_unique]
  change ((-1 : ℝ) ^ 1 * clasCoeff (Finsupp.single (Pi.single i 1, 0) 1) /
      MultiIndex.partialCoordY f p ^ 1) *
    (∏ q ∈ (Finsupp.single (Pi.single i 1, 0) 1 : PartMult N).support,
      MultiIndex.mixedPartialDeriv q.1 q.2 f p ^ (Finsupp.single (Pi.single i 1, 0) 1 q)) = _
  rw [clasCoeff_eq_combCoeff, combCoeff_single_one,
    Finsupp.support_single _ one_ne_zero, Finset.prod_singleton,
    Finsupp.single_eq_same, pow_one, pow_one, pow_one,
    MultiIndex.mixedPartialDeriv_single_one_zero]
  ring

/-- Vanishing-gradient specialization of `coeffvalRhs` (Equation (8)): when `f_i(p) = 0` for all
`i`, `f` is `C^{|I|}` at `p`, and `f_y(p) ≠ 0`, `coeffvalRhs f p I` simplifies to
`fiZeroRhs f p I`. -/
theorem coeffvalRhs_eq_fiZeroRhs {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    {I : MultiIndex N} (_hI : 2 ≤ I.degree) (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p)
    (hfx : ∀ i : Fin N, MultiIndex.partialCoordX i f p = 0)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    coeffvalRhs f p I = fiZeroRhs f p I := by
  rw [coeffvalRhs_def, fiZeroRhs_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have ⟨_, hα_multi, _⟩ := (isA_iff I α.1).mp α.2
  have hprod :
      (∏ q ∈ α.1.support, deltaOp f (MultiIndex.mixedPartialDeriv 0 q.2 f) q.1 p ^ α.1 q) =
        (∏ q ∈ α.1.support, MultiIndex.mixedPartialDeriv q.1 q.2 f p ^ α.1 q) *
          MultiIndex.partialCoordY f p ^ I.degree := by
    have h1 :
        (∏ q ∈ α.1.support, deltaOp f (MultiIndex.mixedPartialDeriv 0 q.2 f) q.1 p ^ α.1 q) =
          ∏ q ∈ α.1.support,
            (MultiIndex.mixedPartialDeriv q.1 q.2 f p ^ α.1 q *
              MultiIndex.partialCoordY f p ^ (q.1.degree * α.1 q)) := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hdeg : ((q.1.degree + q.2 : ℕ) : ℕ∞ω) ≤ (I.degree : ℕ∞ω) := by
        exact_mod_cast isA_support_degree_add_le α.2 hq
      rw [deltaOp_mixedPartialDeriv_eq_of_partialCoordX_zero hf hdeg hfx, mul_pow, ← pow_mul]
    rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have htd := totalDegree_eq_sum α.1
    rw [totalDegree_def, hα_multi, Finsupp.sum] at htd
    rw [← htd]
  rw [hprod, pow_add]
  field_simp [pow_ne_zero I.degree hfy, pow_ne_zero (totalParts α.1) hfy]

/-- Vanishing-gradient specialization of `claseltsRhs`: when `f_i(p) = 0` for all `i`, `f` is
`C^{|I|}` at `p`, and `f_y(p) ≠ 0`, `claseltsRhs f p I` equals `fiZeroRhs f p I`. -/
theorem claseltsRhs_eq_fiZeroRhs {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    {I : MultiIndex N} (hI : 2 ≤ I.degree) (hf : ContDiffAt ℝ (I.degree : ℕ∞ω) f p)
    (hfx : ∀ i : Fin N, MultiIndex.partialCoordX i f p = 0)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    claseltsRhs f p I = fiZeroRhs f p I := by
  rw [← coeffvalRhs_eq_claseltsRhs hI hf hfy, coeffvalRhs_eq_fiZeroRhs hI hf hfx hfy]

end

end Papers.arxiv_2212_10172
