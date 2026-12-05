module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, and Nikita Slezkin, "CNF Encodings of Parity", lipics-mfcs-2022-47, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.47. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_47.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.lipics_mfcs_2022_47.ClauseSetOps
import Papers.lipics_mfcs_2022_47.LimitedNondeterminism
import CslibFrontier.Logics.Propositional.ClauseSet.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi

/-!
# Linear Size Lower Bound (`3n - 9`) for CNF Encodings of Parity

This module formalizes Section 3.3 of *CNF Encodings of Parity*
(`doi:10.4230/LIPIcs.MFCS.2022.47`), proving Theorem 1 (3): every CNF encoding of `PARₙ`, with
arbitrarily many non-deterministic (auxiliary) variables, contains at least `3n - 9` clauses
(`3 * n ≤ F.length + 9`). Combining this bound with Section 3.1 also yields the `(s + 1)`-factor
variant of Theorem 1 (1) for all `s + 1 ≤ n ^ 2`.

## Main results

* `Papers.lipics_mfcs_2022_47.theorem1_part3`: Theorem 1 (3) in natural-number form —
  `3 * n ≤ F.length + 9` for every CNF encoding `F` of `PARₙ` with any `s : ℕ` auxiliary variables.
* `Papers.lipics_mfcs_2022_47.theorem1_part3_int`: Theorem 1 (3) in integer form —
  `3 * (n : ℤ) - 9 ≤ F.length`.
* `Papers.lipics_mfcs_2022_47.theorem1_part1_le_sq`: Theorem 1 (1) with the `(s + 1)` numerator
  factor for all `n ≥ 1` and `s + 1 ≤ n ^ 2` —
  `((s + 1) / (32 * n)) * 2 ^ (n / (s + 1)) ≤ F.length`.
-/

public section

namespace Papers.lipics_mfcs_2022_47

open Cslib Cslib.Logic.PL Finset

/-! ### Boolean helper lemmas -/

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem bool_eq_of_ne_not {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem bool_eq_of_not_eq_not {a b : Bool} (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem bool_if_beq_eq {x v q : Bool} (h : x = v) :
    (!q) = (if q then (x == !v) else !(x == !v)) := by
  subst h; cases x <;> cases q <;> rfl

private theorem bool_if_beq_ne {x v q : Bool} (h : x ≠ v) :
    q = (if q then (x == !v) else !(x == !v)) := by
  cases x <;> cases v <;> cases q <;> simp_all

/-! ### Case 3(a) reduction helper -/

/-- Case 3(a) helper: `C₁, C₂` share `(Sum.inl i, vi)`, `C₁` also contains `(Sum.inl j, vj)`,
`C₂` has deterministic literals only among `{(Sum.inl i, vi), (Sum.inl j, !vj)}`, and
`auxLits C₂ = {q}`. Restricting `(Sum.inl j, vj)` and substituting `q ↦ ¬ l_i` drops `≥ 3`
clauses while eliminating variable `j`. -/
private theorem case3a_reduce {m s : ℕ} (hm : 3 ≤ m) {b : Bool} {ψ : ParityCS (m + 1) s}
    (hψ : EncodesParity (m + 1) s b ψ)
    {i j : Fin (m + 1)} (hij : i ≠ j) (vi vj : Bool)
    (hi2 : litCount ψ (Sum.inl i, vi) = 2)
    (hj2 : litCount ψ (Sum.inl j, vj) = 2)
    {C₁ C₂ : Finset (Literal (Fin (m + 1) ⊕ Fin s))}
    (hC₁ψ : C₁ ∈ ψ) (hC₂ψ : C₂ ∈ ψ) (hC₁₂ : C₁ ≠ C₂)
    (hC₁i : (Sum.inl i, vi) ∈ C₁) (hC₁j : (Sum.inl j, vj) ∈ C₁)
    (hC₂i : (Sum.inl i, vi) ∈ C₂) (hC₂nj : (Sum.inl j, vj) ∉ C₂)
    (hC₂det : ∀ (k : Fin (m + 1)) (pol : Bool), (Sum.inl k, pol) ∈ C₂ →
      (k = i ∧ pol = vi) ∨ (k = j ∧ pol = !vj))
    (q : Literal (Fin s)) (hC₂aux : auxLits C₂ = {q}) :
    ∃ ψ' : ParityCS m s, EncodesParity m s (b ^^ vj) ψ' ∧ ψ'.card + 3 ≤ ψ.card := by
  have hC₂q : (Sum.inr q.1, q.2) ∈ C₂ := mem_auxLits.mp (hC₂aux ▸ Finset.mem_singleton_self q)
  refine reduce_restrict_and_subst (by omega) hψ hij vi vj (by omega) q hC₂ψ hC₂nj hC₂i hC₂q ?_
  intro x y hsat hxj
  by_cases hxi : x i = vi
  · obtain ⟨D, hDψ, hDi, hDother⟩ := exists_critical_det hψ hsat i
    rw [hxi] at hDi hDother
    have hD_or : D = C₁ ∨ D = C₂ := by
      have hpair : ψ.filter (fun C ↦ (Sum.inl i, vi) ∈ C) = {C₁, C₂} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC
          · exact Finset.mem_filter.mpr ⟨hC₁ψ, hC₁i⟩
          · rw [Finset.mem_singleton.mp hC]
            exact Finset.mem_filter.mpr ⟨hC₂ψ, hC₂i⟩
        · rw [Finset.card_pair hC₁₂, ← litCount_eq]; exact hi2.le
      have hmem : D ∈ ({C₁, C₂} : Finset _) := hpair ▸ Finset.mem_filter.mpr ⟨hDψ, hDi⟩
      simpa using hmem
    have hDne1 : D ≠ C₁ := by
      rintro rfl
      exact hDother (Sum.inl j, vj) hC₁j (by simp [hij.symm]) hxj
    have hDeq : D = C₂ := hD_or.resolve_left hDne1
    subst hDeq
    have hqfalse : y q.1 ≠ q.2 := hDother (Sum.inr q.1, q.2) hC₂q (by simp)
    rw [hxi]
    cases hvi : vi <;> cases hq2 : q.2 <;> cases hyq : y q.1 <;> simp_all
  · obtain ⟨l, hlC₂, hval⟩ := hsat C₂ hC₂ψ
    have hl_eq : l = (Sum.inr q.1, q.2) := by
      rcases l with ⟨k | r, pol⟩
      · rcases hC₂det k pol hlC₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hval hxi
        · have : vj ≠ !vj := by cases vj <;> decide
          exact absurd (hxj.symm.trans hval) this
      · have hq' : (r, pol) ∈ ({q} : Finset _) := hC₂aux ▸ mem_auxLits.mpr hlC₂
        have : (r, pol) = q := Finset.mem_singleton.mp hq'
        rw [← this]
    rw [hl_eq] at hval
    have hval' : y q.1 = q.2 := hval
    cases hxi' : x i <;> cases hvi : vi <;> cases hq2 : q.2 <;> simp_all

/-! ### Main strong induction (Section 3.3): `3 * n ≤ ψ.card + 9` -/

/-- Core strong induction theorem: every parity-encoding clause set over `Fin n ⊕ Fin s` has at
least `3 * n - 9` clauses (`3 * n ≤ ψ.card + 9`). -/
private theorem three_mul_le_card_add_nine :
    ∀ n : ℕ, ∀ {s : ℕ} {b : Bool} {ψ : ParityCS n s},
      EncodesParity n s b ψ → 3 * n ≤ ψ.card + 9 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s₀ b ψ₀ hψ₀
    by_cases hn4 : n < 4
    · omega
    have hn : 4 ≤ n := by omega
    obtain ⟨s, ψ, hmin, hcard_le⟩ := exists_minimal_encoding hψ₀
    suffices hgoal : 3 * n ≤ ψ.card + 9 by omega
    have hψ : EncodesParity n s b ψ := hmin.encodes
    have hnt : ∀ C ∈ ψ, ¬ IsTaut C := no_taut_of_minimal hmin
    have haux2 : ∀ r : Fin s, ∀ pol : Bool, 2 ≤ litCount ψ (Sum.inr r, pol) :=
      two_le_litCount_aux_of_minimal hmin
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm3 : 3 ≤ m := by omega
    -- Case 1: Some deterministic literal appears at least 3 times.
    by_cases hcase1 : ∃ (i : Fin (m + 1)) (pol : Bool), 3 ≤ litCount ψ (Sum.inl i, pol)
    · obtain ⟨i, pol, hge3⟩ := hcase1
      let L : Finset (Literal (Fin (m + 1) ⊕ Fin s)) := {(Sum.inl i, pol)}
      have hL : Consistent L := consistent_iff.mpr fun l hl hnl ↦ by
        simp only [L, Finset.mem_singleton] at hl hnl
        subst hl; exact negLit_ne_self _ hnl
      let ψ' := dropDetCoord (by omega) i (restrictLits ψ L)
      have henc : EncodesParity m s (b ^^ pol) ψ' :=
        encodesParity_dropDet1_restrictLits (by omega) hψ i pol L hL (Finset.mem_singleton_self _)
          (fun l hl ↦ Or.inl (Finset.mem_singleton.mp hl))
          (fun x y _ hxi l hl ↦ by rw [Finset.mem_singleton.mp hl]; exact hxi)
      have hdrop : ψ'.card + 3 ≤ ψ.card := by
        have h1 := card_dropDetCoord_le (by omega : 1 ≤ m) i (restrictLits ψ L)
        have h2 := card_restrictLits ψ L
        have hcnt : (ψ.filter fun C ↦ ∃ l ∈ L, l ∈ C).card = litCount ψ (Sum.inl i, pol) := by
          rw [litCount_eq]; congr 1; ext C; simp [L]
        dsimp only [ψ']
        omega
      have hih := ih m (by omega) henc
      omega
    -- Case 2: Some deterministic literal appears exactly once.
    by_cases hcase2 : ∃ (i : Fin (m + 1)) (pol : Bool), litCount ψ (Sum.inl i, pol) = 1
    · obtain ⟨i, pol, h1⟩ := hcase2
      obtain ⟨C, hCeq⟩ := Finset.card_eq_one.mp (litCount_eq ψ (Sum.inl i, pol) ▸ h1)
      have hCmem : C ∈ ψ.filter fun D ↦ (Sum.inl i, pol) ∈ D := by
        rw [hCeq]; exact Finset.mem_singleton_self C
      obtain ⟨hCψ, hCi⟩ := Finset.mem_filter.mp hCmem
      have hCuniq : ∀ D ∈ ψ, (Sum.inl i, pol) ∈ D → D = C := fun D hD hm ↦ by
        have : D ∈ ({C} : Finset _) := hCeq ▸ Finset.mem_filter.mpr ⟨hD, hm⟩
        exact Finset.mem_singleton.mp this
      have hC_nodet : ∀ (k : Fin (m + 1)) (p : Bool), (Sum.inl k, p) ∈ C → k = i := by
        intro k p hkC
        by_contra hne
        obtain ⟨x, hx, hxi, hxk⟩ := exists_parity_fix2 (by omega) b (Ne.symm hne) pol p
        obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ x).1 hx
        obtain ⟨D, hDψ, hDi, hDother⟩ := exists_critical_det hψ hy i
        rw [hxi] at hDi hDother
        have hDeq : D = C := hCuniq D hDψ hDi
        subst hDeq
        exact hDother (Sum.inl k, p) hkC (by simp [hne]) hxk
      have hC_hasaux : ∃ q : Literal (Fin s), (Sum.inr q.1, q.2) ∈ C := by
        by_contra hno
        push Not at hno
        obtain ⟨x, hx, hxi⟩ := exists_parity_fix1 (by omega) b i (!pol)
        obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ x).1 hx
        obtain ⟨⟨k | r, p⟩, hlC, hval⟩ := hy C hCψ
        · have hki : k = i := hC_nodet k p hlC
          subst hki
          have hp : p = pol := by
            by_contra hne
            have hneg : negLit (Sum.inl k, pol) ∈ C := by
              have : p = !pol := bool_eq_not_of_ne hne
              simpa [negLit_mk, this] using hlC
            exact hnt C hCψ (isTaut_iff.mpr ⟨(Sum.inl k, pol), hCi, hneg⟩)
          rw [hp] at hval
          have : (!pol) ≠ pol := by cases pol <;> decide
          exact this (hxi.symm.trans hval)
        · exact hno (r, p) hlC
      obtain ⟨q, hCq⟩ := hC_hasaux
      have hC_nnegq : (Sum.inr q.1, !q.2) ∉ C := fun hneg ↦
        hnt C hCψ (isTaut_iff.mpr ⟨(Sum.inr q.1, q.2), hCq, hneg⟩)
      have hforced : ∀ x : BitString (m + 1), ∀ y : BitString s,
          ψ.Sat (Sum.elim x y) → x i = pol → y q.1 = !q.2 := by
        intro x y hsat hxi
        obtain ⟨D, hDψ, hDi, hDother⟩ := exists_critical_det hψ hsat i
        rw [hxi] at hDi hDother
        have hDeq : D = C := hCuniq D hDψ hDi
        subst hDeq
        exact bool_eq_not_of_ne (hDother (Sum.inr q.1, q.2) hCq (by simp))
      let L : Finset (Literal (Fin (m + 1) ⊕ Fin s)) := {(Sum.inl i, pol), (Sum.inr q.1, !q.2)}
      have hL : Consistent L := consistent_iff.mpr fun l hl hnl ↦ by
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl hnl
        rcases hl with rfl | rfl <;> rcases hnl with h | h <;> simp [negLit_mk] at h
      let ψ' := dropDetCoord (by omega) i (restrictLits ψ L)
      have henc : EncodesParity m s (b ^^ pol) ψ' :=
        encodesParity_dropDet1_restrictLits (by omega) hψ i pol L hL
          (Finset.mem_insert_self _ _)
          (fun l hl ↦ by
            rcases Finset.mem_insert.mp hl with rfl | hl
            · exact Or.inl rfl
            · exact Or.inr ⟨q.1, by rw [Finset.mem_singleton.mp hl]⟩)
          (fun x y hsat hxi l hl ↦ by
            rcases Finset.mem_insert.mp hl with rfl | hl
            · exact hxi
            · rw [Finset.mem_singleton.mp hl]; exact hforced x y hsat hxi)
      have hhit : 3 ≤ (ψ.filter fun D ↦ ∃ l ∈ L, l ∈ D).card := by
        have hsub : insert C (ψ.filter fun D ↦ (Sum.inr q.1, !q.2) ∈ D) ⊆
            ψ.filter fun D ↦ ∃ l ∈ L, l ∈ D := by
          intro D hD
          rcases Finset.mem_insert.mp hD with rfl | hD
          · exact Finset.mem_filter.mpr ⟨hCψ, (Sum.inl i, pol), Finset.mem_insert_self _ _, hCi⟩
          · obtain ⟨hDψ, hDq⟩ := Finset.mem_filter.mp hD
            exact Finset.mem_filter.mpr ⟨hDψ, (Sum.inr q.1, !q.2),
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hDq⟩
        have hCnot : C ∉ ψ.filter fun D ↦ (Sum.inr q.1, !q.2) ∈ D := fun hm ↦
          hC_nnegq (Finset.mem_filter.mp hm).2
        have hcard_ins : (insert C (ψ.filter fun D ↦ (Sum.inr q.1, !q.2) ∈ D)).card =
            litCount ψ (Sum.inr q.1, !q.2) + 1 := by
          rw [litCount_eq]; exact Finset.card_insert_of_notMem hCnot
        have h2 := haux2 q.1 (!q.2)
        have := Finset.card_le_card hsub
        omega
      have hdrop : ψ'.card + 3 ≤ ψ.card := by
        have h1 := card_dropDetCoord_le (by omega : 1 ≤ m) i (restrictLits ψ L)
        have h2 := card_restrictLits ψ L
        dsimp only [ψ']
        omega
      have hih := ih m (by omega) henc
      omega
    -- Case 3: Every deterministic literal appears exactly twice.
    have hall2 : ∀ (i : Fin (m + 1)) (pol : Bool), litCount ψ (Sum.inl i, pol) = 2 := by
      intro i pol
      have hge1 := one_le_litCount_det (by omega) hψ i pol
      have hnot3 : ¬ 3 ≤ litCount ψ (Sum.inl i, pol) := fun h ↦ hcase1 ⟨i, pol, h⟩
      have hnot1 : litCount ψ (Sum.inl i, pol) ≠ 1 := fun h ↦ hcase2 ⟨i, pol, h⟩
      omega
    by_cases hpair_det : ∃ C ∈ ψ, ∃ (i j : Fin (m + 1)) (vi vj : Bool),
        i ≠ j ∧ (Sum.inl i, vi) ∈ C ∧ (Sum.inl j, vj) ∈ C
    · obtain ⟨C₁, hC₁ψ, i, j, vi, vj, hij, hC₁i, hC₁j⟩ := hpair_det
      have hexC₂ : ∃ C₂ ∈ ψ, C₂ ≠ C₁ ∧ (Sum.inl i, vi) ∈ C₂ := by
        have hcard : 1 < (ψ.filter fun C ↦ (Sum.inl i, vi) ∈ C).card := by
          rw [← litCount_eq, hall2 i vi]; omega
        obtain ⟨C₂, hC₂, hne⟩ := Finset.exists_mem_ne hcard C₁
        exact ⟨C₂, (Finset.mem_filter.mp hC₂).1, hne, (Finset.mem_filter.mp hC₂).2⟩
      have hexC₃ : ∃ C₃ ∈ ψ, C₃ ≠ C₁ ∧ (Sum.inl j, vj) ∈ C₃ := by
        have hcard : 1 < (ψ.filter fun C ↦ (Sum.inl j, vj) ∈ C).card := by
          rw [← litCount_eq, hall2 j vj]; omega
        obtain ⟨C₃, hC₃, hne⟩ := Finset.exists_mem_ne hcard C₁
        exact ⟨C₃, (Finset.mem_filter.mp hC₃).1, hne, (Finset.mem_filter.mp hC₃).2⟩
      obtain ⟨C₂, hC₂ψ, hC₂ne1, hC₂i⟩ := hexC₂
      obtain ⟨C₃, hC₃ψ, hC₃ne1, hC₃j⟩ := hexC₃
      have hC_of_i : ∀ D ∈ ψ, (Sum.inl i, vi) ∈ D → D = C₁ ∨ D = C₂ := by
        intro D hD hDi
        have hpair : ψ.filter (fun C ↦ (Sum.inl i, vi) ∈ C) = {C₁, C₂} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro C hC
            rcases Finset.mem_insert.mp hC with rfl | hC
            · exact Finset.mem_filter.mpr ⟨hC₁ψ, hC₁i⟩
            · rw [Finset.mem_singleton.mp hC]; exact Finset.mem_filter.mpr ⟨hC₂ψ, hC₂i⟩
          · rw [Finset.card_pair hC₂ne1.symm, ← litCount_eq]; exact (hall2 i vi).le
        have hmem : D ∈ ({C₁, C₂} : Finset _) := hpair ▸ Finset.mem_filter.mpr ⟨hD, hDi⟩
        simpa using hmem
      have hC_of_j : ∀ D ∈ ψ, (Sum.inl j, vj) ∈ D → D = C₁ ∨ D = C₃ := by
        intro D hD hDj
        have hpair : ψ.filter (fun C ↦ (Sum.inl j, vj) ∈ C) = {C₁, C₃} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro C hC
            rcases Finset.mem_insert.mp hC with rfl | hC
            · exact Finset.mem_filter.mpr ⟨hC₁ψ, hC₁j⟩
            · rw [Finset.mem_singleton.mp hC]; exact Finset.mem_filter.mpr ⟨hC₃ψ, hC₃j⟩
          · rw [Finset.card_pair hC₃ne1.symm, ← litCount_eq]; exact (hall2 j vj).le
        have hmem : D ∈ ({C₁, C₃} : Finset _) := hpair ▸ Finset.mem_filter.mpr ⟨hD, hDj⟩
        simpa using hmem
      have hC₂det : ∀ (k : Fin (m + 1)) (p : Bool), (Sum.inl k, p) ∈ C₂ →
          (k = i ∧ p = vi) ∨ (k = j ∧ p = !vj) := by
        intro k p hkC₂
        by_cases hki : k = i
        · subst hki
          by_cases hp : p = vi
          · exact Or.inl ⟨rfl, hp⟩
          · exfalso
            have hneg : negLit (Sum.inl k, vi) ∈ C₂ := by
              have : p = !vi := bool_eq_not_of_ne hp
              simpa [negLit_mk, this] using hkC₂
            exact hnt C₂ hC₂ψ (isTaut_iff.mpr ⟨(Sum.inl k, vi), hC₂i, hneg⟩)
        · by_cases hkj : k = j
          · subst hkj
            by_cases hp : p = !vj
            · exact Or.inr ⟨rfl, hp⟩
            · exfalso
              have hpv : p = vj := bool_eq_of_ne_not hp
              subst hpv
              obtain ⟨x, hx, hxi, hxj⟩ := exists_parity_fix2 (by omega) b hij vi p
              obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ x).1 hx
              obtain ⟨D, hDψ, hDi, hDother⟩ := exists_critical_det hψ hy i
              rw [hxi] at hDi hDother
              rcases hC_of_i D hDψ hDi with rfl | rfl
              · exact hDother (Sum.inl k, p) hC₁j (by simp [hki]) hxj
              · exact hDother (Sum.inl k, p) hkC₂ (by simp [hki]) hxj
          · exfalso
            obtain ⟨x, hx, hxi, hxj, hxk⟩ :=
              exists_parity_fix3 (by omega) b hij (Ne.symm hki) (Ne.symm hkj) vi vj p
            obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ x).1 hx
            obtain ⟨D, hDψ, hDi, hDother⟩ := exists_critical_det hψ hy i
            rw [hxi] at hDi hDother
            rcases hC_of_i D hDψ hDi with rfl | rfl
            · exact hDother (Sum.inl j, vj) hC₁j (by simp [hij.symm]) hxj
            · exact hDother (Sum.inl k, p) hkC₂ (by simp [hki]) hxk
      have hC₃det : ∀ (k : Fin (m + 1)) (p : Bool), (Sum.inl k, p) ∈ C₃ →
          (k = j ∧ p = vj) ∨ (k = i ∧ p = !vi) := by
        intro k p hkC₃
        by_cases hkj : k = j
        · subst hkj
          by_cases hp : p = vj
          · exact Or.inl ⟨rfl, hp⟩
          · exfalso
            have hneg : negLit (Sum.inl k, vj) ∈ C₃ := by
              have : p = !vj := bool_eq_not_of_ne hp
              simpa [negLit_mk, this] using hkC₃
            exact hnt C₃ hC₃ψ (isTaut_iff.mpr ⟨(Sum.inl k, vj), hC₃j, hneg⟩)
        · by_cases hki : k = i
          · subst hki
            by_cases hp : p = !vi
            · exact Or.inr ⟨rfl, hp⟩
            · exfalso
              have hpv : p = vi := bool_eq_of_ne_not hp
              subst hpv
              obtain ⟨x, hx, hxi, hxj⟩ := exists_parity_fix2 (by omega) b hij p vj
              obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ x).1 hx
              obtain ⟨D, hDψ, hDj, hDother⟩ := exists_critical_det hψ hy j
              rw [hxj] at hDj hDother
              rcases hC_of_j D hDψ hDj with rfl | rfl
              · exact hDother (Sum.inl k, p) hC₁i (by simp [hkj]) hxi
              · exact hDother (Sum.inl k, p) hkC₃ (by simp [hkj]) hxi
          · exfalso
            obtain ⟨x, hx, hxi, hxj, hxk⟩ :=
              exists_parity_fix3 (by omega) b hij (Ne.symm hki) (Ne.symm hkj) vi vj p
            obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ x).1 hx
            obtain ⟨D, hDψ, hDj, hDother⟩ := exists_critical_det hψ hy j
            rw [hxj] at hDj hDother
            rcases hC_of_j D hDψ hDj with rfl | rfl
            · exact hDother (Sum.inl i, vi) hC₁i (by simp [hij]) hxi
            · exact hDother (Sum.inl k, p) hkC₃ (by simp [hkj]) hxk
      have hC₂nj : (Sum.inl j, vj) ∉ C₂ := fun hm ↦ by
        rcases hC₂det j vj hm with ⟨h, _⟩ | ⟨_, h⟩
        · exact hij h.symm
        · cases vj <;> simp at h
      have hC₃ni : (Sum.inl i, vi) ∉ C₃ := fun hm ↦ by
        rcases hC₃det i vi hm with ⟨h, _⟩ | ⟨_, h⟩
        · exact hij h
        · cases vi <;> simp at h
      have hC₂ne3 : C₂ ≠ C₃ := fun heq ↦ hC₂nj (heq ▸ hC₃j)
      have hC₂aux_pos : 1 ≤ (auxLits C₂).card := by
        obtain ⟨x, hx, hxi, hxj⟩ := exists_parity_fix2 (by omega) b hij (!vi) vj
        obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ x).1 hx
        obtain ⟨⟨k | r, p⟩, hlC₂, hval⟩ := hy C₂ hC₂ψ
        · exfalso
          rcases hC₂det k p hlC₂ with ⟨hk, hp⟩ | ⟨hk, hp⟩
          · rw [hk, hp] at hval
            have : (!vi) ≠ vi := by cases vi <;> decide
            exact this (hxi.symm.trans hval)
          · rw [hk, hp] at hval
            have : vj ≠ !vj := by cases vj <;> decide
            exact this (hxj.symm.trans hval)
        · exact Finset.card_pos.mpr ⟨(r, p), mem_auxLits.mpr hlC₂⟩
      have hC₃aux_pos : 1 ≤ (auxLits C₃).card := by
        obtain ⟨x, hx, hxi, hxj⟩ := exists_parity_fix2 (by omega) b hij vi (!vj)
        obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ x).1 hx
        obtain ⟨⟨k | r, p⟩, hlC₃, hval⟩ := hy C₃ hC₃ψ
        · exfalso
          rcases hC₃det k p hlC₃ with ⟨hk, hp⟩ | ⟨hk, hp⟩
          · rw [hk, hp] at hval
            have : (!vj) ≠ vj := by cases vj <;> decide
            exact this (hxj.symm.trans hval)
          · rw [hk, hp] at hval
            have : vi ≠ !vi := by cases vi <;> decide
            exact this (hxi.symm.trans hval)
        · exact Finset.card_pos.mpr ⟨(r, p), mem_auxLits.mpr hlC₃⟩
      -- Case 3(a): Either `C₂` or `C₃` has exactly 1 auxiliary literal.
      by_cases h3a2 : (auxLits C₂).card = 1
      · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h3a2
        obtain ⟨ψ', henc, hdrop⟩ := case3a_reduce hm3 hψ hij vi vj (hall2 i vi) (hall2 j vj)
          hC₁ψ hC₂ψ hC₂ne1.symm hC₁i hC₁j hC₂i hC₂nj hC₂det q hq
        have hih := ih m (by omega) henc
        omega
      by_cases h3a3 : (auxLits C₃).card = 1
      · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h3a3
        obtain ⟨ψ', henc, hdrop⟩ := case3a_reduce hm3 hψ hij.symm vj vi (hall2 j vj) (hall2 i vi)
          hC₁ψ hC₃ψ hC₃ne1.symm hC₁j hC₁i hC₃j hC₃ni hC₃det q hq
        have hih := ih m (by omega) henc
        omega
      -- Case 3(b): Both `C₂` and `C₃` have at least 2 auxiliary literals.
      have hC₂aux_ge2 : 2 ≤ (auxLits C₂).card := by omega
      have hC₃aux_ge2 : 2 ≤ (auxLits C₃).card := by omega
      let Q : Finset (Literal (Fin s)) := auxLits C₂ ∪ auxLits C₃
      have hQ_false : ∀ (x : BitString (m + 1)) (y : BitString s),
          ψ.Sat (Sum.elim x y) → x i = vi → x j = vj →
            ∀ q ∈ Q, y q.1 = !q.2 := by
        intro x y hsat hxi hxj q hq
        rcases Finset.mem_union.mp hq with hq2 | hq3
        · obtain ⟨D, hDψ, hDi, hDother⟩ := exists_critical_det hψ hsat i
          rw [hxi] at hDi hDother
          have hDeq : D = C₂ := (hC_of_i D hDψ hDi).resolve_left fun h ↦
            hDother (Sum.inl j, vj) (h ▸ hC₁j) (by simp [hij.symm]) hxj
          subst hDeq
          exact bool_eq_not_of_ne (hDother (Sum.inr q.1, q.2) (mem_auxLits.mp hq2) (by simp))
        · obtain ⟨D, hDψ, hDj, hDother⟩ := exists_critical_det hψ hsat j
          rw [hxj] at hDj hDother
          have hDeq : D = C₃ := (hC_of_j D hDψ hDj).resolve_left fun h ↦
            hDother (Sum.inl i, vi) (h ▸ hC₁i) (by simp [hij]) hxi
          subst hDeq
          exact bool_eq_not_of_ne (hDother (Sum.inr q.1, q.2) (mem_auxLits.mp hq3) (by simp))
      obtain ⟨x₀, hx₀, hx₀i, hx₀j⟩ := exists_parity_fix2 (by omega) b hij vi vj
      obtain ⟨y₀, hy₀⟩ := (encodesParity_iff.mp hψ x₀).1 hx₀
      have hQ_var_inj : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁.1 = q₂.1 → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ hv
        have h1 := hQ_false x₀ y₀ hy₀ hx₀i hx₀j q₁ hq₁
        have h2 := hQ_false x₀ y₀ hy₀ hx₀i hx₀j q₂ hq₂
        rw [hv] at h1
        exact Prod.ext hv (bool_eq_of_not_eq_not (h1.symm.trans h2))
      have hQ_ge2 : 2 ≤ Q.card := hC₂aux_ge2.trans (Finset.card_le_card Finset.subset_union_left)
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hm'2 : 2 ≤ m' := by omega
      -- Subcase 3(b)(i): `Q.card = 2`.
      by_cases hQ2 : Q.card = 2
      · have hC₂eqQ : auxLits C₂ = Q :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        have hC₃eqQ : auxLits C₃ = Q :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
        obtain ⟨q₁, q₂, hq12, hQpair⟩ := Finset.card_eq_two.mp hQ2
        have hq1Q : q₁ ∈ Q := hQpair ▸ Finset.mem_insert_self q₁ {q₂}
        have hq2Q : q₂ ∈ Q := hQpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
        have hq12_var : q₁.1 ≠ q₂.1 := fun hv ↦ hq12 (hQ_var_inj q₁ hq1Q q₂ hq2Q hv)
        have hq1_C₂ : (Sum.inr q₁.1, q₁.2) ∈ C₂ := mem_auxLits.mp (hC₂eqQ ▸ hq1Q)
        have hq2_C₂ : (Sum.inr q₂.1, q₂.2) ∈ C₂ := mem_auxLits.mp (hC₂eqQ ▸ hq2Q)
        have hq1_C₃ : (Sum.inr q₁.1, q₁.2) ∈ C₃ := mem_auxLits.mp (hC₃eqQ ▸ hq1Q)
        have hsubA : ∀ {qa qb : Literal (Fin s)},
            qa ∈ Q → qb ∈ Q → qa.1 ≠ qb.1 →
            (Sum.inr qa.1, !qa.2) ∉ C₁ → 3 * (m + 1) ≤ ψ.card + 9 := by
          intro qa qb hqaQ hqbQ hqab hnaC₁
          have hqaC₂ : (Sum.inr qa.1, qa.2) ∈ C₂ := mem_auxLits.mp (hC₂eqQ ▸ hqaQ)
          have hqaC₃ : (Sum.inr qa.1, qa.2) ∈ C₃ := mem_auxLits.mp (hC₃eqQ ▸ hqaQ)
          have h2a : 1 < (ψ.filter fun D ↦ (Sum.inr qa.1, !qa.2) ∈ D).card := by
            rw [← litCount_eq]; have := haux2 qa.1 (!qa.2); omega
          obtain ⟨D₁, hD₁, D₂, hD₂, hD12⟩ := Finset.one_lt_card.mp h2a
          obtain ⟨hD₁ψ, hD₁a⟩ := Finset.mem_filter.mp hD₁
          obtain ⟨hD₂ψ, hD₂a⟩ := Finset.mem_filter.mp hD₂
          have hnotC123 : ∀ D ∈ ψ, (Sum.inr qa.1, !qa.2) ∈ D →
              D ≠ C₁ ∧ D ≠ C₂ ∧ D ≠ C₃ := fun D hDψ hDa ↦
            ⟨fun h ↦ hnaC₁ (h ▸ hDa),
              fun h ↦ hnt C₂ hC₂ψ (isTaut_iff.mpr ⟨(Sum.inr qa.1, qa.2), hqaC₂, h ▸ hDa⟩),
              fun h ↦ hnt C₃ hC₃ψ (isTaut_iff.mpr ⟨(Sum.inr qa.1, qa.2), hqaC₃, h ▸ hDa⟩)⟩
          let L₁ : Finset (Literal (Fin (m + 1) ⊕ Fin s)) :=
            {(Sum.inl i, vi), (Sum.inl j, vj), (Sum.inr qa.1, !qa.2)}
          have hL₁ : Consistent L₁ := consistent_iff.mpr fun l hl hnl ↦ by
            simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hl hnl
            rcases hl with rfl | rfl | rfl <;> rcases hnl with h | h | h <;>
              simp [negLit_mk, hij, hij.symm] at h
          have hD₃_ex : ∃ D₃ ∈ ψ, Disjoint D₃ L₁ ∧ (Sum.inr qb.1, !qb.2) ∈ D₃ := by
            refine exists_clause_disjoint_mem_negLit hL₁
              (by simp [L₁, hqab.symm]) hy₀ ?_ ?_
            · intro l hl
              simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl
              · exact hx₀i
              · exact hx₀j
              · exact hQ_false x₀ y₀ hy₀ hx₀i hx₀j qa hqaQ
            · intro hsat'
              have hfb := hQ_false x₀ (Function.update y₀ qb.1 qb.2) hsat' hx₀i hx₀j qb hqbQ
              simp only [Function.update_self] at hfb
              cases qb.2 <;> simp at hfb
          obtain ⟨D₃, hD₃ψ, hD₃disj, hD₃b⟩ := hD₃_ex
          let L : Finset (Literal (Fin (m + 1) ⊕ Fin s)) :=
            {(Sum.inl i, vi), (Sum.inl j, vj), (Sum.inr qa.1, !qa.2), (Sum.inr qb.1, !qb.2)}
          have hL : Consistent L := consistent_iff.mpr fun l hl hnl ↦ by
            simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl hnl
            rcases hl with rfl | rfl | rfl | rfl <;> rcases hnl with h | h | h | h <;>
              simp [negLit_mk, hij, hij.symm, hqab, hqab.symm] at h
          have hhit6 : 6 ≤ (ψ.filter fun D ↦ ∃ l ∈ L, l ∈ D).card := by
            let S6 : Finset (Finset (Literal (Fin (m + 1) ⊕ Fin s))) :=
              {C₁, C₂, C₃, D₁, D₂, D₃}
            have hD1_ne := hnotC123 D₁ hD₁ψ hD₁a
            have hD2_ne := hnotC123 D₂ hD₂ψ hD₂a
            have hD3_ne1 : D₃ ≠ C₁ := fun h ↦
              Finset.disjoint_left.mp hD₃disj (h ▸ hC₁i) (by simp [L₁])
            have hD3_ne2 : D₃ ≠ C₂ := fun h ↦
              Finset.disjoint_left.mp hD₃disj (h ▸ hC₂i) (by simp [L₁])
            have hD3_ne3 : D₃ ≠ C₃ := fun h ↦
              Finset.disjoint_left.mp hD₃disj (h ▸ hC₃j) (by simp [L₁])
            have hD3_neD1 : D₃ ≠ D₁ := fun h ↦
              Finset.disjoint_left.mp hD₃disj (h ▸ hD₁a) (by simp [L₁])
            have hD3_neD2 : D₃ ≠ D₂ := fun h ↦
              Finset.disjoint_left.mp hD₃disj (h ▸ hD₂a) (by simp [L₁])
            have hS6_card : S6.card = 6 := by
              simp only [S6]
              rw [Finset.card_insert_of_notMem (by simp [hC₂ne1.symm, hC₃ne1.symm, hD1_ne.1.symm,
                hD2_ne.1.symm, hD3_ne1.symm])]
              rw [Finset.card_insert_of_notMem (by simp [hC₂ne3, hD1_ne.2.1.symm,
                hD2_ne.2.1.symm, hD3_ne2.symm])]
              rw [Finset.card_insert_of_notMem (by simp [hD1_ne.2.2.symm, hD2_ne.2.2.symm,
                hD3_ne3.symm])]
              rw [Finset.card_insert_of_notMem (by simp [hD12, hD3_neD1.symm])]
              rw [Finset.card_insert_of_notMem (by simp [hD3_neD2.symm])]
              simp
            have hS6_sub : S6 ⊆ ψ.filter fun D ↦ ∃ l ∈ L, l ∈ D := by
              intro D hD
              simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hD
              rcases hD with rfl | rfl | rfl | rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hC₁ψ, (Sum.inl i, vi), by simp [L], hC₁i⟩
              · exact Finset.mem_filter.mpr ⟨hC₂ψ, (Sum.inl i, vi), by simp [L], hC₂i⟩
              · exact Finset.mem_filter.mpr ⟨hC₃ψ, (Sum.inl j, vj), by simp [L], hC₃j⟩
              · exact Finset.mem_filter.mpr ⟨hD₁ψ, (Sum.inr qa.1, !qa.2), by simp [L], hD₁a⟩
              · exact Finset.mem_filter.mpr ⟨hD₂ψ, (Sum.inr qa.1, !qa.2), by simp [L], hD₂a⟩
              · exact Finset.mem_filter.mpr ⟨hD₃ψ, (Sum.inr qb.1, !qb.2), by simp [L], hD₃b⟩
            rw [← hS6_card]
            exact Finset.card_le_card hS6_sub
          subst hm'
          obtain ⟨b', ψ', henc, hcard'⟩ := encodesParity_dropDet2_restrictLits (by omega) hψ hij
            vi vj L hL (by simp [L]) (by simp [L])
            (fun l hl ↦ by
              simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨qa.1, rfl⟩)
              · exact Or.inr (Or.inr ⟨qb.1, rfl⟩))
            (fun x y hsat hxi hxj l hl ↦ by
              simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl | rfl
              · exact hxi
              · exact hxj
              · exact hQ_false x y hsat hxi hxj qa hqaQ
              · exact hQ_false x y hsat hxi hxj qb hqbQ)
          have hcard_res := card_restrictLits ψ L
          have hih := ih m' (by omega) henc
          omega
        by_cases hna1 : (Sum.inr q₁.1, !q₁.2) ∉ C₁
        · exact hsubA hq1Q hq2Q hq12_var hna1
        by_cases hna2 : (Sum.inr q₂.1, !q₂.2) ∉ C₁
        · exact hsubA hq2Q hq1Q hq12_var.symm hna2
        -- Subcase 3(b)(i)-B: Both `negLit q₁ ∈ C₁` and `negLit q₂ ∈ C₁`.
        have hq1_C₁ : (Sum.inr q₁.1, !q₁.2) ∈ C₁ := not_not.mp hna1
        by_cases hniC₃ : (Sum.inl i, !vi) ∈ C₃
        · have hforced : ∀ x : BitString (m + 1), ∀ y : BitString s,
              ψ.Sat (Sum.elim x y) → x j = vj →
                y q₁.1 = (if q₁.2 then (x i == !vi) else !(x i == !vi)) := by
            intro x y hsat hxj
            by_cases hxi : x i = vi
            · exact (hQ_false x y hsat hxi hxj q₁ hq1Q).trans (bool_if_beq_eq hxi)
            · obtain ⟨D, hDψ, hDj, hDother⟩ := exists_critical_det hψ hsat j
              rw [hxj] at hDj hDother
              have hDne3 : D ≠ C₃ := by
                rintro rfl
                exact hDother (Sum.inl i, !vi) hniC₃ (by simp [hij]) (bool_eq_not_of_ne hxi)
              have hDeq : D = C₁ := (hC_of_j D hDψ hDj).resolve_right hDne3
              subst hDeq
              have hq1t : y q₁.1 = q₁.2 :=
                bool_eq_of_ne_not (hDother (Sum.inr q₁.1, !q₁.2) hq1_C₁ (by simp))
              exact hq1t.trans (bool_if_beq_ne hxi)
          obtain ⟨ψ', henc, hdrop⟩ := reduce_restrict_and_subst (by omega) hψ hij vi vj
            (by rw [hall2 j vj]) q₁ hC₂ψ hC₂nj hC₂i hq1_C₂ hforced
          have hih := ih m (by omega) henc
          omega
        · have hforced : ∀ x : BitString (m + 1), ∀ y : BitString s,
              ψ.Sat (Sum.elim x y) → x i = vi →
                y q₁.1 = (if q₁.2 then (x j == !vj) else !(x j == !vj)) := by
            intro x y hsat hxi
            by_cases hxj : x j = vj
            · exact (hQ_false x y hsat hxi hxj q₁ hq1Q).trans (bool_if_beq_eq hxj)
            · have hq_or : y q₁.1 = q₁.2 ∨ y q₂.1 = q₂.2 := by
                obtain ⟨⟨k | r, p⟩, hlC₃, hval⟩ := hsat C₃ hC₃ψ
                · exfalso
                  rcases hC₃det k p hlC₃ with ⟨hk, hp⟩ | ⟨hk, hp⟩
                  · rw [hk, hp] at hval
                    exact hxj hval
                  · rw [hk, hp] at hlC₃
                    exact hniC₃ hlC₃
                · have hrQ : (r, p) ∈ ({q₁, q₂} : Finset _) :=
                    hQpair ▸ hC₃eqQ ▸ mem_auxLits.mpr hlC₃
                  rcases Finset.mem_insert.mp hrQ with h1 | h2
                  · exact Or.inl (by rw [← h1]; exact hval)
                  · exact Or.inr (by rw [← Finset.mem_singleton.mp h2]; exact hval)
              obtain ⟨D, hDψ, hDi, hDother⟩ := exists_critical_det hψ hsat i
              rw [hxi] at hDi hDother
              have hDne2 : D ≠ C₂ := by
                rintro rfl
                rcases hq_or with h1 | h2
                · exact hDother (Sum.inr q₁.1, q₁.2) hq1_C₂ (by simp) h1
                · exact hDother (Sum.inr q₂.1, q₂.2) hq2_C₂ (by simp) h2
              have hDeq : D = C₁ := (hC_of_i D hDψ hDi).resolve_right hDne2
              subst hDeq
              have hq1t : y q₁.1 = q₁.2 :=
                bool_eq_of_ne_not (hDother (Sum.inr q₁.1, !q₁.2) hq1_C₁ (by simp))
              exact hq1t.trans (bool_if_beq_ne hxj)
          obtain ⟨ψ', henc, hdrop⟩ := reduce_restrict_and_subst (by omega) hψ hij.symm vj vi
            (by rw [hall2 i vi]) q₁ hC₃ψ hC₃ni hC₃j hq1_C₃ hforced
          have hih := ih m (by omega) henc
          omega
      · -- Subcase 3(b)(ii): `3 ≤ Q.card`. Pick 3 distinct `q₁, q₂, q₃ ∈ Q`.
        have hQ3 : 3 ≤ Q.card := by omega
        obtain ⟨q₁, hq1Q⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        obtain ⟨q₂, hq2Q, hq21⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) q₁
        have hQ_er : 0 < ((Q.erase q₁).erase q₂).card := by
          have h1 : (Q.erase q₁).card = Q.card - 1 := Finset.card_erase_of_mem hq1Q
          have h2 : ((Q.erase q₁).erase q₂).card = (Q.erase q₁).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq21, hq2Q⟩)
          omega
        obtain ⟨q₃, hq3_er⟩ := Finset.card_pos.mp hQ_er
        have hq32 : q₃ ≠ q₂ := (Finset.mem_erase.mp hq3_er).1
        have hq31 : q₃ ≠ q₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq3_er).2).1
        have hq3Q : q₃ ∈ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp hq3_er).2).2
        have h12 : q₁.1 ≠ q₂.1 := fun hv ↦ hq21.symm (hQ_var_inj q₁ hq1Q q₂ hq2Q hv)
        have h13 : q₁.1 ≠ q₃.1 := fun hv ↦ hq31.symm (hQ_var_inj q₁ hq1Q q₃ hq3Q hv)
        have h23 : q₂.1 ≠ q₃.1 := fun hv ↦ hq32.symm (hQ_var_inj q₂ hq2Q q₃ hq3Q hv)
        let L₀ : Finset (Literal (Fin (m + 1) ⊕ Fin s)) := {(Sum.inl i, vi), (Sum.inl j, vj)}
        have hL₀ : Consistent L₀ := consistent_iff.mpr fun l hl hnl ↦ by
          simp only [L₀, Finset.mem_insert, Finset.mem_singleton] at hl hnl
          rcases hl with rfl | rfl <;> rcases hnl with h | h <;>
            simp [negLit_mk, hij, hij.symm] at h
        obtain ⟨D₁, hD₁ψ, hD₁disj, hD₁q⟩ :=
          exists_clause_disjoint_mem_negLit hL₀ (by simp [L₀]) hy₀
            (fun l hl ↦ by
              simp only [L₀, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl <;> assumption)
            (fun hsat' ↦ by
              have h := hQ_false x₀ (Function.update y₀ q₁.1 q₁.2) hsat' hx₀i hx₀j q₁ hq1Q
              simp only [Function.update_self] at h
              cases q₁.2 <;> simp at h)
        let L₁ : Finset (Literal (Fin (m + 1) ⊕ Fin s)) := insert (Sum.inr q₁.1, !q₁.2) L₀
        have hL₁ : Consistent L₁ := consistent_iff.mpr fun l hl hnl ↦ by
          simp only [L₁, L₀, Finset.mem_insert, Finset.mem_singleton] at hl hnl
          rcases hl with rfl | rfl | rfl <;> rcases hnl with h | h | h <;>
            simp [negLit_mk, hij, hij.symm] at h
        obtain ⟨D₂, hD₂ψ, hD₂disj, hD₂q⟩ :=
          exists_clause_disjoint_mem_negLit (q := q₂) hL₁ (by simp [L₁, L₀, h12.symm]) hy₀
            (fun l hl ↦ by
              simp only [L₁, L₀, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl
              · exact hQ_false x₀ y₀ hy₀ hx₀i hx₀j q₁ hq1Q
              · exact hx₀i
              · exact hx₀j)
            (fun hsat' ↦ by
              have h := hQ_false x₀ (Function.update y₀ q₂.1 q₂.2) hsat' hx₀i hx₀j q₂ hq2Q
              simp only [Function.update_self] at h
              cases q₂.2 <;> simp at h)
        let L₂ : Finset (Literal (Fin (m + 1) ⊕ Fin s)) := insert (Sum.inr q₂.1, !q₂.2) L₁
        have hL₂ : Consistent L₂ := consistent_iff.mpr fun l hl hnl ↦ by
          simp only [L₂, L₁, L₀, Finset.mem_insert, Finset.mem_singleton] at hl hnl
          rcases hl with rfl | rfl | rfl | rfl <;> rcases hnl with h | h | h | h <;>
            simp [negLit_mk, hij, hij.symm, h12, h12.symm] at h
        obtain ⟨D₃, hD₃ψ, hD₃disj, hD₃q⟩ :=
          exists_clause_disjoint_mem_negLit (q := q₃) hL₂
            (by simp [L₂, L₁, L₀, h13.symm, h23.symm]) hy₀
            (fun l hl ↦ by
              simp only [L₂, L₁, L₀, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl | rfl
              · exact hQ_false x₀ y₀ hy₀ hx₀i hx₀j q₂ hq2Q
              · exact hQ_false x₀ y₀ hy₀ hx₀i hx₀j q₁ hq1Q
              · exact hx₀i
              · exact hx₀j)
            (fun hsat' ↦ by
              have h := hQ_false x₀ (Function.update y₀ q₃.1 q₃.2) hsat' hx₀i hx₀j q₃ hq3Q
              simp only [Function.update_self] at h
              cases q₃.2 <;> simp at h)
        let L : Finset (Literal (Fin (m + 1) ⊕ Fin s)) := insert (Sum.inr q₃.1, !q₃.2) L₂
        have hL : Consistent L := consistent_iff.mpr fun l hl hnl ↦ by
          simp only [L, L₂, L₁, L₀, Finset.mem_insert, Finset.mem_singleton] at hl hnl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;>
            rcases hnl with h | h | h | h | h <;>
              simp [negLit_mk, hij, hij.symm, h12, h12.symm, h13, h13.symm, h23, h23.symm] at h
        have hhit6 : 6 ≤ (ψ.filter fun D ↦ ∃ l ∈ L, l ∈ D).card := by
          let S6 : Finset (Finset (Literal (Fin (m + 1) ⊕ Fin s))) := {C₁, C₂, C₃, D₁, D₂, D₃}
          have hD1_ne1 : D₁ ≠ C₁ := fun h ↦
            Finset.disjoint_left.mp hD₁disj (h ▸ hC₁i) (by simp [L₀])
          have hD1_ne2 : D₁ ≠ C₂ := fun h ↦
            Finset.disjoint_left.mp hD₁disj (h ▸ hC₂i) (by simp [L₀])
          have hD1_ne3 : D₁ ≠ C₃ := fun h ↦
            Finset.disjoint_left.mp hD₁disj (h ▸ hC₃j) (by simp [L₀])
          have hD2_ne1 : D₂ ≠ C₁ := fun h ↦
            Finset.disjoint_left.mp hD₂disj (h ▸ hC₁i) (by simp [L₁, L₀])
          have hD2_ne2 : D₂ ≠ C₂ := fun h ↦
            Finset.disjoint_left.mp hD₂disj (h ▸ hC₂i) (by simp [L₁, L₀])
          have hD2_ne3 : D₂ ≠ C₃ := fun h ↦
            Finset.disjoint_left.mp hD₂disj (h ▸ hC₃j) (by simp [L₁, L₀])
          have hD2_neD1 : D₂ ≠ D₁ := fun h ↦
            Finset.disjoint_left.mp hD₂disj (h ▸ hD₁q) (by simp [L₁])
          have hD3_ne1 : D₃ ≠ C₁ := fun h ↦
            Finset.disjoint_left.mp hD₃disj (h ▸ hC₁i) (by simp [L₂, L₁, L₀])
          have hD3_ne2 : D₃ ≠ C₂ := fun h ↦
            Finset.disjoint_left.mp hD₃disj (h ▸ hC₂i) (by simp [L₂, L₁, L₀])
          have hD3_ne3 : D₃ ≠ C₃ := fun h ↦
            Finset.disjoint_left.mp hD₃disj (h ▸ hC₃j) (by simp [L₂, L₁, L₀])
          have hD3_neD1 : D₃ ≠ D₁ := fun h ↦
            Finset.disjoint_left.mp hD₃disj (h ▸ hD₁q) (by simp [L₂, L₁])
          have hD3_neD2 : D₃ ≠ D₂ := fun h ↦
            Finset.disjoint_left.mp hD₃disj (h ▸ hD₂q) (by simp [L₂])
          have hS6_card : S6.card = 6 := by
            simp only [S6]
            rw [Finset.card_insert_of_notMem (by simp [hC₂ne1.symm, hC₃ne1.symm, hD1_ne1.symm,
              hD2_ne1.symm, hD3_ne1.symm])]
            rw [Finset.card_insert_of_notMem (by simp [hC₂ne3, hD1_ne2.symm, hD2_ne2.symm,
              hD3_ne2.symm])]
            rw [Finset.card_insert_of_notMem (by simp [hD1_ne3.symm, hD2_ne3.symm, hD3_ne3.symm])]
            rw [Finset.card_insert_of_notMem (by simp [hD2_neD1.symm, hD3_neD1.symm])]
            rw [Finset.card_insert_of_notMem (by simp [hD3_neD2.symm])]
            simp
          have hS6_sub : S6 ⊆ ψ.filter fun D ↦ ∃ l ∈ L, l ∈ D := by
            intro D hD
            simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hD
            rcases hD with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hC₁ψ, (Sum.inl i, vi), by simp [L, L₂, L₁, L₀], hC₁i⟩
            · exact Finset.mem_filter.mpr ⟨hC₂ψ, (Sum.inl i, vi), by simp [L, L₂, L₁, L₀], hC₂i⟩
            · exact Finset.mem_filter.mpr ⟨hC₃ψ, (Sum.inl j, vj), by simp [L, L₂, L₁, L₀], hC₃j⟩
            · exact Finset.mem_filter.mpr ⟨hD₁ψ, (Sum.inr q₁.1, !q₁.2),
                by simp [L, L₂, L₁], hD₁q⟩
            · exact Finset.mem_filter.mpr ⟨hD₂ψ, (Sum.inr q₂.1, !q₂.2),
                by simp [L, L₂], hD₂q⟩
            · exact Finset.mem_filter.mpr ⟨hD₃ψ, (Sum.inr q₃.1, !q₃.2), by simp [L], hD₃q⟩
          rw [← hS6_card]
          exact Finset.card_le_card hS6_sub
        subst hm'
        obtain ⟨b', ψ', henc, hcard'⟩ := encodesParity_dropDet2_restrictLits (by omega) hψ hij
          vi vj L hL (by simp [L, L₂, L₁, L₀]) (by simp [L, L₂, L₁, L₀])
          (fun l hl ↦ by
            simp only [L, L₂, L₁, L₀, Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inr ⟨q₃.1, rfl⟩)
            · exact Or.inr (Or.inr ⟨q₂.1, rfl⟩)
            · exact Or.inr (Or.inr ⟨q₁.1, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl))
          (fun x y hsat hxi hxj l hl ↦ by
            simp only [L, L₂, L₁, L₀, Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl | rfl | rfl
            · exact hQ_false x y hsat hxi hxj q₃ hq3Q
            · exact hQ_false x y hsat hxi hxj q₂ hq2Q
            · exact hQ_false x y hsat hxi hxj q₁ hq1Q
            · exact hxi
            · exact hxj)
        have hcard_res := card_restrictLits ψ L
        have hih := ih m' (by omega) henc
        omega
    · -- Subcase 3.0: Every clause has at most 1 deterministic literal; double counting gives
      -- `4 * (m + 1) ≤ ψ.card`.
      have hdet_le1 : ∀ C ∈ ψ,
          ((Finset.univ : Finset (Fin (m + 1) × Bool)).filter
            fun p ↦ (Sum.inl p.1, p.2) ∈ C).card ≤ 1 := by
        intro C hC
        refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
        have h1 : (Sum.inl p₁.1, p₁.2) ∈ C := (Finset.mem_filter.mp hp₁).2
        have h2 : (Sum.inl p₂.1, p₂.2) ∈ C := (Finset.mem_filter.mp hp₂).2
        by_cases heq : p₁.1 = p₂.1
        · by_cases hp : p₁.2 = p₂.2
          · exact Prod.ext heq hp
          · exfalso
            have hneg : negLit (Sum.inl p₁.1, p₁.2) ∈ C := by
              have : p₂.2 = !p₁.2 := bool_eq_not_of_ne (Ne.symm hp)
              simpa [negLit_mk, heq, this] using h2
            exact hnt C hC (isTaut_iff.mpr ⟨(Sum.inl p₁.1, p₁.2), h1, hneg⟩)
        · exact absurd ⟨C, hC, p₁.1, p₂.1, p₁.2, p₂.2, heq, h1, h2⟩ hpair_det
      have hdouble :
          (∑ p : Fin (m + 1) × Bool, litCount ψ (Sum.inl p.1, p.2)) =
            ∑ C ∈ ψ, ((Finset.univ : Finset (Fin (m + 1) × Bool)).filter
              fun p ↦ (Sum.inl p.1, p.2) ∈ C).card := by
        simp only [litCount_eq, Finset.card_filter]
        exact Finset.sum_comm
      have hlhs : (∑ p : Fin (m + 1) × Bool, litCount ψ (Sum.inl p.1, p.2)) = 4 * (m + 1) := by
        calc (∑ p : Fin (m + 1) × Bool, litCount ψ (Sum.inl p.1, p.2))
            = ∑ _p : Fin (m + 1) × Bool, 2 := Finset.sum_congr rfl fun p _ ↦ hall2 p.1 p.2
          _ = 4 * (m + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                Fintype.card_bool, smul_eq_mul]
              ring
      have hrhs : (∑ C ∈ ψ, ((Finset.univ : Finset (Fin (m + 1) × Bool)).filter
            fun p ↦ (Sum.inl p.1, p.2) ∈ C).card) ≤ ψ.card := by
        calc (∑ C ∈ ψ, ((Finset.univ : Finset (Fin (m + 1) × Bool)).filter
                fun p ↦ (Sum.inl p.1, p.2) ∈ C).card)
            ≤ ∑ _C ∈ ψ, 1 := Finset.sum_le_sum hdet_le1
          _ = ψ.card := by simp
      omega

/-! ### Theorem 1 (3) and the `s + 1 ≤ n ^ 2` variant of Theorem 1 (1) -/

/-- **Theorem 1 (3)** (Section 3.3, natural-number form): Every CNF encoding `F` of `PARₙ`, with
arbitrarily many non-deterministic variables `s`, satisfies `3 * n ≤ F.length + 9`. -/
theorem theorem1_part3 {n s : ℕ} {F : CNF (Fin n ⊕ Fin s)}
    (hF : IsCNFEncoding (parity n) F) : 3 * n ≤ F.length + 9 := by
  have henc : EncodesParity n s true F.toClauseSet := encodesParity_iff.mpr fun x ↦ by
    rw [isCNFEncoding_iff.mp hF x]
    exact exists_congr fun y ↦ (CNF.sat_toClauseSet_iff F (Sum.elim x y)).symm
  have hcard : F.toClauseSet.card ≤ F.length :=
    (List.toFinset_card_le _).trans (List.length_map _).le
  have h3 := three_mul_le_card_add_nine n henc
  omega

/-- **Theorem 1 (3)** (Section 3.3, integer form): Every CNF encoding `F` of `PARₙ`, with
arbitrarily many non-deterministic variables `s`, satisfies `3 * n - 9 ≤ F.length`. -/
theorem theorem1_part3_int {n s : ℕ} {F : CNF (Fin n ⊕ Fin s)}
    (hF : IsCNFEncoding (parity n) F) : 3 * (n : ℤ) - 9 ≤ (F.length : ℤ) := by
  have h := theorem1_part3 hF
  omega

/-- **Theorem 1 (1)** (sharp `(s + 1)` form for `s + 1 ≤ n ^ 2`): Combining Section 3.1 with
Theorem 1 (3), for every `n ≥ 1`, every `s` with `s + 1 ≤ n ^ 2`, and every CNF encoding `F` of
`PARₙ` with `s` auxiliary variables,
`((s + 1) / (32 * n)) * 2 ^ (n / (s + 1)) ≤ F.length`. -/
theorem theorem1_part1_le_sq {n s : ℕ} (hn : 1 ≤ n) (hs_sq : s + 1 ≤ n ^ 2)
    {F : CNF (Fin n ⊕ Fin s)} (hF : IsCNFEncoding (parity n) F) :
    (((s + 1 : ℕ) : ℝ) / (32 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
      (F.length : ℝ) := by
  by_cases hs : ((s + 1 : ℕ) : ℝ) + 1 / (n : ℝ) ≤ (n : ℝ) * Real.log 2
  · have hlim := theorem1_part1_limited hn hF hs
    have hhalf : (((s + 1 : ℕ) : ℝ) / (32 * (n : ℝ))) *
        (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
        (((s + 1 : ℕ) : ℝ) / (16 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
      gcongr
      norm_num
    exact hhalf.trans hlim
  · have hs' : (n : ℝ) * Real.log 2 < ((s + 1 : ℕ) : ℝ) + 1 / (n : ℝ) := lt_of_not_ge hs
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    have hexp : (n : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hspos]
      by_cases hn1 : n = 1
      · subst hn1
        have : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
        push_cast; linarith
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
          have : 2 ≤ n := by omega
          exact_mod_cast this
        have hinv : 1 / (n : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hnpos (by norm_num)]
          linarith
        have hlog : (69 / 100 : ℝ) < Real.log 2 := by
          linarith [Real.log_two_gt_d9]
        nlinarith
    have h8 : (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤ 8 := by
      calc (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ))
          ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 8 := by norm_num
    have hbound : (((s + 1 : ℕ) : ℝ) / (32 * (n : ℝ))) *
        (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤ (n : ℝ) / 4 := by
      have h1 : (((s + 1 : ℕ) : ℝ) / (32 * (n : ℝ))) *
          (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
          (((s + 1 : ℕ) : ℝ) / (32 * (n : ℝ))) * 8 :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
      have hsqR : ((s + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hs_sq
      have h2 : (((s + 1 : ℕ) : ℝ) / (32 * (n : ℝ))) * 8 ≤ (n : ℝ) / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact h1.trans h2
    by_cases hn4 : 4 ≤ n
    · have h3 : (3 * (n : ℝ)) ≤ (F.length : ℝ) + 9 := by
        exact_mod_cast theorem1_part3 hF
      have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    · have hlen1 : (1 : ℝ) ≤ (F.length : ℝ) := by
        exact_mod_cast one_le_length_of_isCNFEncoding_parity hF
      have hn3R : (n : ℝ) ≤ 3 := by
        have : n ≤ 3 := by omega
        exact_mod_cast this
      linarith

end Papers.lipics_mfcs_2022_47

end
