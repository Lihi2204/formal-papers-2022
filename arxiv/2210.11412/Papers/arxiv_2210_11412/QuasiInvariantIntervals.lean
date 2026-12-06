module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Samir Kabbaj,
   "Functions with a maximal number of finite invariant or internally-1-quasi-invariant sets or
   supersets", arXiv:2210.11412v2, https://arxiv.org/abs/2210.11412 (2023). Original paper
   copyright (c) 2023 Nizar El Idrissi and Samir Kabbaj, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2210_11412.Basic

/-!
# Preservation of All Finite Intervals in `ℕ` Up to One Element

This module classifies self-maps `β : ℕ → ℕ` and witness selectors `w : NatInterval → ℕ` for
which every finite closed interval `[a, c] ⊆ ℕ` is internally `1`-quasi-invariant under `β`,
together with the strict variant requiring `β (w [a, c]) ∉ [a, c]`. All results are proved under
standard Lean axioms.

1. **Descending propagation**: enumerating `{x | β x ≠ x}` uniformly in the empty, finite, and
   infinite regimes via `Nat.nth (fun x ↦ β x ≠ x)` and `ENat.card {x | β x ≠ x}`, both
   `β (b n) < b n` and `b (n + 1) < β (b n)` force `b (m - 1) ≤ β (b m) < b m` for every valid
   `m > n` (`nonFixed_descend_of_lt`, `nonFixed_descend_of_gt_next`).
2. **Three-case classification**: `(β, w)` satisfies
   `∀ s : NatInterval, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set ℕ) \ {w s}) s.1` if and only if it
   satisfies `IsNatIntervalQuasiInvariantCase1`, `IsNatIntervalQuasiInvariantCase2`, or repaired
   `IsNatIntervalQuasiInvariantCase3` (`forall_intOneQuasiInvariant_natInterval_iff`), with
   explicit uniqueness and branch disjointness for forced witness indices.
3. **Counterexample and witnesses**: `case3JumpMap` and `case3BadWitness` refute the sufficiency
   of the unamended Case 3 witness formula (`prop5_2_case3_sufficiency_counterexample`), while
   `case3GoodWitness` witnesses repaired Case 3, alongside concrete witnesses for Case 1 (both
   infinite and finite non-fixed-point sets) and Case 2.
4. **Strict escape corollary**: adding `β (w s) ∉ s.1` for every `s : NatInterval` uniquely
   characterizes `β = Nat.succ` and `w s = s.1.max' s.nonempty`
   (`forall_strict_intOneQuasiInvariant_natInterval_iff`), while every candidate map from the
   source corollary's second case leaves `[0, max (nStar + 1) u]` invariant
   (`not_forall_strict_intOneQuasiInvariant_of_corollary_case2`).

## Main declarations

- `nonFixed_descend_of_lt`, `nonFixed_descend_of_gt_next`: descending propagation for non-fixed
  points beyond a downward jump or an overshoot past the next non-fixed point.
- `IsNatIntervalQuasiInvariantCase1`, `IsNatIntervalQuasiInvariantCase2`,
  `IsNatIntervalQuasiInvariantCase3`: the three structural cases characterizing `(β, w)`.
- `unique_rightEscape_case1`, `unique_rightEscape_case2`, `unique_leftEscape_case2`,
  `disjoint_rightEscape_leftEscape_case2`, `unique_rightEscape_case3`,
  `unique_leftEscape_case3`, `disjoint_rightEscape_leftEscape_case3`: uniqueness and branch
  disjointness for forced witness indices.
- `forall_intOneQuasiInvariant_natInterval_iff`: full classification for all `NatInterval`.
- `case3JumpMap`, `case3BadWitness`, `prop5_2_case3_sufficiency_counterexample`,
  `case3GoodWitness`, `isNatIntervalQuasiInvariantCase3_case3JumpMap`,
  `isNatIntervalQuasiInvariantCase1_succ`, `case2WitnessMap`,
  `isNatIntervalQuasiInvariantCase2_case2WitnessMap`, `finiteCase1Map`,
  `isNatIntervalQuasiInvariantCase1_finiteCase1Map`: counterexample and witnesses.
- `forall_strict_intOneQuasiInvariant_natInterval_iff`,
  `not_forall_strict_intOneQuasiInvariant_of_corollary_case2`: strict-escape characterization.

## Source correspondence

Corresponds to `article.tex`, Section 5.2 (lines 524–607):

- Equation (3) (`article.tex:545–555`): `nonFixed_descend_of_lt`.
- Equation (4) (`article.tex:550–557`): `nonFixed_descend_of_gt_next`.
- Proposition 5.2 (`article.tex:530–590`): `IsNatIntervalQuasiInvariantCase1`,
  `IsNatIntervalQuasiInvariantCase2`, `IsNatIntervalQuasiInvariantCase3`, the uniqueness and
  disjointness lemmas, `forall_intOneQuasiInvariant_natInterval_iff`, and
  `prop5_2_case3_sufficiency_counterexample`.
- Corollary 5.1 (`article.tex:594–607`): `forall_strict_intOneQuasiInvariant_natInterval_iff` and
  `not_forall_strict_intOneQuasiInvariant_of_corollary_case2`.
-/

public section

namespace Papers.arxiv_2210_11412

open Dynamics

section NonFixedEnumeration

private lemma lt_enatCard_iff_forall_finite (p : ℕ → Prop) (n : ℕ) :
    (n : ℕ∞) < ENat.card {x : ℕ | p x} ↔
      ∀ hf : (Set.ofPred p).Finite, n < hf.toFinset.card := by
  rw [ENat.card_coe_set_eq]
  change (n : ℕ∞) < (Set.ofPred p).encard ↔ _
  rcases (Set.ofPred p).finite_or_infinite with hfin | hinf
  · rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_lt]
    exact ⟨fun h _ ↦ h, fun h ↦ h hfin⟩
  · rw [hinf.encard_eq]
    exact ⟨fun _ hf ↦ (hinf hf).elim, fun _ ↦ ENat.natCast_lt_top n⟩

private lemma nth_mem_of_lt_enatCard {p : ℕ → Prop} {n : ℕ}
    (hn : (n : ℕ∞) < ENat.card {x : ℕ | p x}) : p (Nat.nth p n) :=
  Nat.nth_mem n ((lt_enatCard_iff_forall_finite p n).mp hn)

private lemma nth_lt_nth_of_lt_enatCard {p : ℕ → Prop} {m n : ℕ} (hmn : m < n)
    (hn : (n : ℕ∞) < ENat.card {x : ℕ | p x}) : Nat.nth p m < Nat.nth p n :=
  Nat.nth_lt_nth' hmn ((lt_enatCard_iff_forall_finite p n).mp hn)

private lemma nth_le_nth_of_lt_enatCard {p : ℕ → Prop} {m n : ℕ} (hmn : m ≤ n)
    (hn : (n : ℕ∞) < ENat.card {x : ℕ | p x}) : Nat.nth p m ≤ Nat.nth p n :=
  Nat.nth_le_nth' hmn ((lt_enatCard_iff_forall_finite p n).mp hn)

private lemma exists_lt_enatCard_nth_eq {p : ℕ → Prop} {x : ℕ} (hx : p x) :
    ∃ n : ℕ, (n : ℕ∞) < ENat.card {y : ℕ | p y} ∧ Nat.nth p n = x := by
  obtain ⟨n, hn, hnx⟩ := Nat.exists_lt_card_nth_eq hx
  exact ⟨n, (lt_enatCard_iff_forall_finite p n).mpr hn, hnx⟩

private lemma not_pred_of_nth_lt_of_lt_nth_succ {p : ℕ → Prop} {n x : ℕ}
    (hlo : Nat.nth p n < x) (hhi : x < Nat.nth p (n + 1)) : ¬ p x :=
  fun hpx ↦ (not_le_of_gt hlo) (Nat.le_nth_of_lt_nth_succ hhi hpx)

private lemma not_pred_of_lt_nth_zero {p : ℕ → Prop} {x : ℕ} (hlt : x < Nat.nth p 0) : ¬ p x := by
  intro hpx
  rw [Nat.nth_zero] at hlt
  exact (not_le_of_gt hlt) (Nat.sInf_le hpx)

private lemma not_pred_of_nth_lt_of_succ_eq_enatCard {p : ℕ → Prop} {n x : ℕ}
    (hcard : ((n + 1 : ℕ) : ℕ∞) = ENat.card {y : ℕ | p y}) (hlo : Nat.nth p n < x) : ¬ p x := by
  intro hpx
  obtain ⟨m, hm, hmx⟩ := exists_lt_enatCard_nth_eq hpx
  rw [← hcard, Nat.cast_lt] at hm
  have hn_lt : (n : ℕ∞) < ENat.card {y : ℕ | p y} := by
    rw [← hcard, Nat.cast_lt]; exact Nat.lt_succ_self n
  have hle : Nat.nth p m ≤ Nat.nth p n := nth_le_nth_of_lt_enatCard (Nat.le_of_lt_succ hm) hn_lt
  rw [hmx] at hle
  exact (not_le_of_gt hlo) hle

private lemma enatCard_eq_top_of_forall {p : ℕ → Prop} (hp : ∀ x : ℕ, p x) :
    ENat.card {x : ℕ | p x} = ⊤ := by
  rw [ENat.card_coe_set_eq, Set.eq_univ_iff_forall.mpr hp]
  exact Set.infinite_univ.encard_eq

private lemma nth_eq_id_of_forall {p : ℕ → Prop} (hp : ∀ x : ℕ, p x) (n : ℕ) :
    Nat.nth p n = n :=
  Nat.nth_of_forall fun k _ ↦ hp k

end NonFixedEnumeration

section DescendingPropagation

private lemma witness_eq_of_not_mem_icc {β : ℕ → ℕ} {w : NatInterval → ℕ}
    (h : ∀ s : NatInterval, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set ℕ) \ {w s}) s.1)
    {a c x : ℕ} (hac : a ≤ c) (hx : x ∈ Finset.Icc a c) (hβx : β x ∉ Finset.Icc a c) :
    w (NatInterval.icc a c hac) = x := by
  by_contra hne
  have hx_diff : x ∈ ((NatInterval.icc a c hac).1 : Set ℕ) \ {w (NatInterval.icc a c hac)} := by
    rw [NatInterval.icc_val, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    exact ⟨hx, fun hxeq ↦ hne hxeq.symm⟩
  have hmem := (h (NatInterval.icc a c hac)).2 hx_diff
  rw [NatInterval.icc_val, Finset.mem_coe] at hmem
  exact hβx hmem

private lemma nonFixed_step_descend {β : ℕ → ℕ} {w : NatInterval → ℕ}
    (h : ∀ s : NatInterval, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set ℕ) \ {w s}) s.1)
    {k : ℕ} (hk1 : ((k + 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hnot : β (Nat.nth (fun x ↦ β x ≠ x) k) ∉
      Finset.Icc (Nat.nth (fun x ↦ β x ≠ x) k) (Nat.nth (fun x ↦ β x ≠ x) (k + 1))) :
    Nat.nth (fun x ↦ β x ≠ x) k ≤ β (Nat.nth (fun x ↦ β x ≠ x) (k + 1)) ∧
      β (Nat.nth (fun x ↦ β x ≠ x) (k + 1)) < Nat.nth (fun x ↦ β x ≠ x) (k + 1) := by
  let b : ℕ → ℕ := Nat.nth (fun x ↦ β x ≠ x)
  have hb_lt : b k < b (k + 1) := nth_lt_nth_of_lt_enatCard (Nat.lt_succ_self k) hk1
  have hab : b k ≤ b (k + 1) := hb_lt.le
  have hwk : w (NatInterval.icc (b k) (b (k + 1)) hab) = b k :=
    witness_eq_of_not_mem_icc h hab (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩) hnot
  have hmem_diff : b (k + 1) ∈
      ((NatInterval.icc (b k) (b (k + 1)) hab).1 : Set ℕ) \
        {w (NatInterval.icc (b k) (b (k + 1)) hab)} := by
    rw [NatInterval.icc_val, hwk, Set.mem_sdiff, Finset.mem_coe, Finset.mem_Icc,
      Set.mem_singleton_iff]
    exact ⟨⟨hab, le_rfl⟩, ne_of_gt hb_lt⟩
  have hβ_mem := (h (NatInterval.icc (b k) (b (k + 1)) hab)).2 hmem_diff
  rw [NatInterval.icc_val, Finset.mem_coe, Finset.mem_Icc] at hβ_mem
  exact ⟨hβ_mem.1, lt_of_le_of_ne hβ_mem.2 (nth_mem_of_lt_enatCard hk1)⟩

/-- If every finite closed interval in `ℕ` is internally `1`-quasi-invariant under `β` with
selector `w`, and a non-fixed point `b n` satisfies `β (b n) < b n`, then every subsequent
non-fixed point `b m` (`n < m`) satisfies `b (m - 1) ≤ β (b m) < b m`. -/
theorem nonFixed_descend_of_lt {β : ℕ → ℕ} {w : NatInterval → ℕ}
    (h : ∀ s : NatInterval, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set ℕ) \ {w s}) s.1)
    {n : ℕ} (hlt : β (Nat.nth (fun x ↦ β x ≠ x) n) < Nat.nth (fun x ↦ β x ≠ x) n) :
    ∀ m : ℕ, n < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
        β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m := by
  let b : ℕ → ℕ := Nat.nth (fun x ↦ β x ≠ x)
  have hdesc : ∀ d : ℕ, ((n + d : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      β (b (n + d)) < b (n + d) := by
    intro d
    induction d with
    | zero => exact fun _ ↦ by simpa using hlt
    | succ d ih =>
      intro hnd1
      have hnd : ((n + d : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} :=
        lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self (n + d))) hnd1
      have hnot : β (b (n + d)) ∉ Finset.Icc (b (n + d)) (b (n + d + 1)) := by
        rw [Finset.mem_Icc]; exact fun hmem ↦ not_le_of_gt (ih hnd) hmem.1
      exact (nonFixed_step_descend h hnd1 hnot).2
  intro m hnm hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk_lt : (k : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} :=
    lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hm
  have hβk_lt : β (b k) < b k := by
    have heq : n + (k - n) = k := Nat.add_sub_cancel' (Nat.le_of_lt_succ hnm)
    have hlt_k := hdesc (k - n) (heq.symm ▸ hk_lt)
    rwa [heq] at hlt_k
  have hnot : β (b k) ∉ Finset.Icc (b k) (b (k + 1)) := by
    rw [Finset.mem_Icc]; exact fun hmem ↦ not_le_of_gt hβk_lt hmem.1
  simpa only [Nat.add_sub_cancel] using nonFixed_step_descend h hm hnot

/-- If every finite closed interval in `ℕ` is internally `1`-quasi-invariant under `β` with
selector `w`, and a non-fixed point `b n` overshoots the next non-fixed point
(`b (n + 1) < β (b n)`), then every subsequent non-fixed point `b m` (`n < m`) satisfies
`b (m - 1) ≤ β (b m) < b m`. -/
theorem nonFixed_descend_of_gt_next {β : ℕ → ℕ} {w : NatInterval → ℕ}
    (h : ∀ s : NatInterval, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set ℕ) \ {w s}) s.1)
    {n : ℕ} (hn1 : ((n + 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hgt : Nat.nth (fun x ↦ β x ≠ x) (n + 1) < β (Nat.nth (fun x ↦ β x ≠ x) n)) :
    ∀ m : ℕ, n < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
        β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m := by
  have hnot : β (Nat.nth (fun x ↦ β x ≠ x) n) ∉
      Finset.Icc (Nat.nth (fun x ↦ β x ≠ x) n) (Nat.nth (fun x ↦ β x ≠ x) (n + 1)) := by
    rw [Finset.mem_Icc]; exact fun hmem ↦ not_le_of_gt hgt hmem.2
  have hstep := nonFixed_step_descend h hn1 hnot
  intro m hnm hm
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hnm) with rfl | hm_gt
  · simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hstep
  · exact nonFixed_descend_of_lt h hstep.2 m hm_gt hm

end DescendingPropagation

section ThreeCaseClassification

/-- First case of the interval internal `1`-quasi-invariance classification: every non-fixed point
`b n` moves strictly upward without overshooting `b (n + 1)` (when `b (n + 1)` exists), and `w`
selects the unique right-escaping non-fixed point of `[a, c]` whenever one exists. -/
def IsNatIntervalQuasiInvariantCase1 (β : ℕ → ℕ) (w : NatInterval → ℕ) : Prop :=
  (∀ n : ℕ, (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
    Nat.nth (fun x ↦ β x ≠ x) n < β (Nat.nth (fun x ↦ β x ≠ x) n) ∧
      (((n + 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
        β (Nat.nth (fun x ↦ β x ≠ x) n) ≤ Nat.nth (fun x ↦ β x ≠ x) (n + 1))) ∧
  ∀ a c : ℕ, ∀ hac : a ≤ c, w (NatInterval.icc a c hac) ∈ Finset.Icc a c ∧
    ∀ n : ℕ, (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c → c < β (Nat.nth (fun x ↦ β x ≠ x) n) →
      w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n

/-- Definitional unfolding of `IsNatIntervalQuasiInvariantCase1`. -/
lemma isNatIntervalQuasiInvariantCase1_def (β : ℕ → ℕ) (w : NatInterval → ℕ) :
    IsNatIntervalQuasiInvariantCase1 β w =
      ((∀ n : ℕ, (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
        Nat.nth (fun x ↦ β x ≠ x) n < β (Nat.nth (fun x ↦ β x ≠ x) n) ∧
          (((n + 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
            β (Nat.nth (fun x ↦ β x ≠ x) n) ≤ Nat.nth (fun x ↦ β x ≠ x) (n + 1))) ∧
      ∀ a c : ℕ, ∀ hac : a ≤ c, w (NatInterval.icc a c hac) ∈ Finset.Icc a c ∧
        ∀ n : ℕ, (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
          Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c → c < β (Nat.nth (fun x ↦ β x ≠ x) n) →
          w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n) := by rfl

/-- Characterization of `IsNatIntervalQuasiInvariantCase1`. -/
@[simp, grind =]
lemma isNatIntervalQuasiInvariantCase1_iff {β : ℕ → ℕ} {w : NatInterval → ℕ} :
    IsNatIntervalQuasiInvariantCase1 β w ↔
      (∀ n : ℕ, (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
        Nat.nth (fun x ↦ β x ≠ x) n < β (Nat.nth (fun x ↦ β x ≠ x) n) ∧
          (((n + 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
            β (Nat.nth (fun x ↦ β x ≠ x) n) ≤ Nat.nth (fun x ↦ β x ≠ x) (n + 1))) ∧
      ∀ a c : ℕ, ∀ hac : a ≤ c, w (NatInterval.icc a c hac) ∈ Finset.Icc a c ∧
        ∀ n : ℕ, (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
          Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c → c < β (Nat.nth (fun x ↦ β x ≠ x) n) →
          w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n := by rfl

/-- Second case of the interval internal `1`-quasi-invariance classification: there is a turning
index `k` with `b m < β (b m) ≤ b (m + 1)` for `m < k`, `β (b k) < b k`, and
`b (m - 1) ≤ β (b m) < b m` for `m > k`, and `w` selects the unique right-escaping point (`n < k`)
or left-escaping point (`k ≤ n`) of `[a, c]` whenever one exists. -/
def IsNatIntervalQuasiInvariantCase2 (β : ℕ → ℕ) (w : NatInterval → ℕ) : Prop :=
  ∃ k : ℕ, (k : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} ∧
    (∀ m < k, Nat.nth (fun x ↦ β x ≠ x) m < β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
      β (Nat.nth (fun x ↦ β x ≠ x) m) ≤ Nat.nth (fun x ↦ β x ≠ x) (m + 1)) ∧
    β (Nat.nth (fun x ↦ β x ≠ x) k) < Nat.nth (fun x ↦ β x ≠ x) k ∧
    (∀ m : ℕ, k < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
        β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m) ∧
    ∀ a c : ℕ, ∀ hac : a ≤ c, w (NatInterval.icc a c hac) ∈ Finset.Icc a c ∧
      (∀ n < k, Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c →
        c < β (Nat.nth (fun x ↦ β x ≠ x) n) →
        w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n) ∧
      (∀ n : ℕ, k ≤ n → (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
        Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c → β (Nat.nth (fun x ↦ β x ≠ x) n) < a →
        w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n)

/-- Definitional unfolding of `IsNatIntervalQuasiInvariantCase2`. -/
lemma isNatIntervalQuasiInvariantCase2_def (β : ℕ → ℕ) (w : NatInterval → ℕ) :
    IsNatIntervalQuasiInvariantCase2 β w =
      (∃ k : ℕ, (k : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} ∧
        (∀ m < k, Nat.nth (fun x ↦ β x ≠ x) m < β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
          β (Nat.nth (fun x ↦ β x ≠ x) m) ≤ Nat.nth (fun x ↦ β x ≠ x) (m + 1)) ∧
        β (Nat.nth (fun x ↦ β x ≠ x) k) < Nat.nth (fun x ↦ β x ≠ x) k ∧
        (∀ m : ℕ, k < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
          Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
            β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m) ∧
        ∀ a c : ℕ, ∀ hac : a ≤ c, w (NatInterval.icc a c hac) ∈ Finset.Icc a c ∧
          (∀ n < k, Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c →
            c < β (Nat.nth (fun x ↦ β x ≠ x) n) →
            w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n) ∧
          (∀ n : ℕ, k ≤ n → (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
            Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c → β (Nat.nth (fun x ↦ β x ≠ x) n) < a →
            w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n)) := by rfl

/-- Characterization of `IsNatIntervalQuasiInvariantCase2`. -/
@[simp, grind =]
lemma isNatIntervalQuasiInvariantCase2_iff {β : ℕ → ℕ} {w : NatInterval → ℕ} :
    IsNatIntervalQuasiInvariantCase2 β w ↔
      ∃ k : ℕ, (k : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} ∧
        (∀ m < k, Nat.nth (fun x ↦ β x ≠ x) m < β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
          β (Nat.nth (fun x ↦ β x ≠ x) m) ≤ Nat.nth (fun x ↦ β x ≠ x) (m + 1)) ∧
        β (Nat.nth (fun x ↦ β x ≠ x) k) < Nat.nth (fun x ↦ β x ≠ x) k ∧
        (∀ m : ℕ, k < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
          Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
            β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m) ∧
        ∀ a c : ℕ, ∀ hac : a ≤ c, w (NatInterval.icc a c hac) ∈ Finset.Icc a c ∧
          (∀ n < k, Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c →
            c < β (Nat.nth (fun x ↦ β x ≠ x) n) →
            w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n) ∧
          (∀ n : ℕ, k ≤ n → (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
            Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c → β (Nat.nth (fun x ↦ β x ≠ x) n) < a →
            w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n) := by rfl

/-- Third case (repaired) of the interval internal `1`-quasi-invariance classification: there is a
turning index `k` with `k + 1` in range, `b m < β (b m) ≤ b (m + 1)` for `m < k`,
`b (k + 1) < β (b k)`, and `b (m - 1) ≤ β (b m) < b m` for `m > k`, and `w` selects the unique
right-escaping point (`n ≤ k`) or left-escaping point (`k < n`) of `[a, c]` when one exists. -/
def IsNatIntervalQuasiInvariantCase3 (β : ℕ → ℕ) (w : NatInterval → ℕ) : Prop :=
  ∃ k : ℕ, ((k + 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} ∧
    (∀ m < k, Nat.nth (fun x ↦ β x ≠ x) m < β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
      β (Nat.nth (fun x ↦ β x ≠ x) m) ≤ Nat.nth (fun x ↦ β x ≠ x) (m + 1)) ∧
    Nat.nth (fun x ↦ β x ≠ x) (k + 1) < β (Nat.nth (fun x ↦ β x ≠ x) k) ∧
    (∀ m : ℕ, k < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
        β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m) ∧
    ∀ a c : ℕ, ∀ hac : a ≤ c, w (NatInterval.icc a c hac) ∈ Finset.Icc a c ∧
      (∀ n ≤ k, Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c →
        c < β (Nat.nth (fun x ↦ β x ≠ x) n) →
        w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n) ∧
      (∀ n : ℕ, k < n → (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
        Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c → β (Nat.nth (fun x ↦ β x ≠ x) n) < a →
        w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n)

/-- Definitional unfolding of `IsNatIntervalQuasiInvariantCase3`. -/
lemma isNatIntervalQuasiInvariantCase3_def (β : ℕ → ℕ) (w : NatInterval → ℕ) :
    IsNatIntervalQuasiInvariantCase3 β w =
      (∃ k : ℕ, ((k + 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} ∧
        (∀ m < k, Nat.nth (fun x ↦ β x ≠ x) m < β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
          β (Nat.nth (fun x ↦ β x ≠ x) m) ≤ Nat.nth (fun x ↦ β x ≠ x) (m + 1)) ∧
        Nat.nth (fun x ↦ β x ≠ x) (k + 1) < β (Nat.nth (fun x ↦ β x ≠ x) k) ∧
        (∀ m : ℕ, k < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
          Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
            β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m) ∧
        ∀ a c : ℕ, ∀ hac : a ≤ c, w (NatInterval.icc a c hac) ∈ Finset.Icc a c ∧
          (∀ n ≤ k, Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c →
            c < β (Nat.nth (fun x ↦ β x ≠ x) n) →
            w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n) ∧
          (∀ n : ℕ, k < n → (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
            Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c → β (Nat.nth (fun x ↦ β x ≠ x) n) < a →
            w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n)) := by rfl

/-- Characterization of `IsNatIntervalQuasiInvariantCase3`. -/
@[simp, grind =]
lemma isNatIntervalQuasiInvariantCase3_iff {β : ℕ → ℕ} {w : NatInterval → ℕ} :
    IsNatIntervalQuasiInvariantCase3 β w ↔
      ∃ k : ℕ, ((k + 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} ∧
        (∀ m < k, Nat.nth (fun x ↦ β x ≠ x) m < β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
          β (Nat.nth (fun x ↦ β x ≠ x) m) ≤ Nat.nth (fun x ↦ β x ≠ x) (m + 1)) ∧
        Nat.nth (fun x ↦ β x ≠ x) (k + 1) < β (Nat.nth (fun x ↦ β x ≠ x) k) ∧
        (∀ m : ℕ, k < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
          Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
            β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m) ∧
        ∀ a c : ℕ, ∀ hac : a ≤ c, w (NatInterval.icc a c hac) ∈ Finset.Icc a c ∧
          (∀ n ≤ k, Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c →
            c < β (Nat.nth (fun x ↦ β x ≠ x) n) →
            w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n) ∧
          (∀ n : ℕ, k < n → (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
            Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c → β (Nat.nth (fun x ↦ β x ≠ x) n) < a →
            w (NatInterval.icc a c hac) = Nat.nth (fun x ↦ β x ≠ x) n) := by rfl

private lemma false_of_lt_rightEscape {β : ℕ → ℕ} {c n₁ n₂ : ℕ} (hlt : n₁ < n₂)
    (hn₂ : (n₂ : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hstep : β (Nat.nth (fun x ↦ β x ≠ x) n₁) ≤ Nat.nth (fun x ↦ β x ≠ x) (n₁ + 1))
    (hmem₂ : Nat.nth (fun x ↦ β x ≠ x) n₂ ≤ c)
    (hesc₁ : c < β (Nat.nth (fun x ↦ β x ≠ x) n₁)) : False :=
  not_le_of_gt hesc₁
    (hstep.trans ((nth_le_nth_of_lt_enatCard (Nat.succ_le_of_lt hlt) hn₂).trans hmem₂))

private lemma false_of_lt_leftEscape {β : ℕ → ℕ} {a n₁ n₂ : ℕ} (hlt : n₁ < n₂)
    (hn₂ : (n₂ : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hpost : Nat.nth (fun x ↦ β x ≠ x) (n₂ - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) n₂))
    (hmem₁ : a ≤ Nat.nth (fun x ↦ β x ≠ x) n₁)
    (hesc₂ : β (Nat.nth (fun x ↦ β x ≠ x) n₂) < a) : False := by
  have hn₂_pred : ((n₂ - 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le n₂ 1)) hn₂
  exact not_le_of_gt hesc₂
    (hmem₁.trans ((nth_le_nth_of_lt_enatCard (Nat.le_sub_one_of_lt hlt) hn₂_pred).trans hpost))

/-- In Case 1, at most one valid non-fixed point `b n ∈ [a, c]` escapes above `c`. -/
theorem unique_rightEscape_case1 {β : ℕ → ℕ}
    (hstep : ∀ n : ℕ, (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      Nat.nth (fun x ↦ β x ≠ x) n < β (Nat.nth (fun x ↦ β x ≠ x) n) ∧
        (((n + 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
          β (Nat.nth (fun x ↦ β x ≠ x) n) ≤ Nat.nth (fun x ↦ β x ≠ x) (n + 1)))
    {a c n₁ n₂ : ℕ} (hn₁ : (n₁ : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hn₂ : (n₂ : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hmem₁ : Nat.nth (fun x ↦ β x ≠ x) n₁ ∈ Finset.Icc a c)
    (hmem₂ : Nat.nth (fun x ↦ β x ≠ x) n₂ ∈ Finset.Icc a c)
    (hesc₁ : c < β (Nat.nth (fun x ↦ β x ≠ x) n₁))
    (hesc₂ : c < β (Nat.nth (fun x ↦ β x ≠ x) n₂)) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact (false_of_lt_rightEscape hlt hn₂
      ((hstep n₁ hn₁).2 (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)) hn₂))
      (Finset.mem_Icc.mp hmem₂).2 hesc₁).elim
  · rfl
  · exact (false_of_lt_rightEscape hgt hn₁
      ((hstep n₂ hn₂).2 (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)) hn₁))
      (Finset.mem_Icc.mp hmem₁).2 hesc₂).elim

/-- In Case 2, at most one index `n < k` satisfies `b n ∈ [a, c]` and `c < β (b n)`. -/
theorem unique_rightEscape_case2 {β : ℕ → ℕ} {k : ℕ}
    (hk : (k : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hpre : ∀ m < k, Nat.nth (fun x ↦ β x ≠ x) m < β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
      β (Nat.nth (fun x ↦ β x ≠ x) m) ≤ Nat.nth (fun x ↦ β x ≠ x) (m + 1))
    {a c n₁ n₂ : ℕ} (hn₁ : n₁ < k) (hn₂ : n₂ < k)
    (hmem₁ : Nat.nth (fun x ↦ β x ≠ x) n₁ ∈ Finset.Icc a c)
    (hmem₂ : Nat.nth (fun x ↦ β x ≠ x) n₂ ∈ Finset.Icc a c)
    (hesc₁ : c < β (Nat.nth (fun x ↦ β x ≠ x) n₁))
    (hesc₂ : c < β (Nat.nth (fun x ↦ β x ≠ x) n₂)) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact (false_of_lt_rightEscape hlt (lt_trans (Nat.cast_lt.mpr hn₂) hk) (hpre n₁ hn₁).2
      (Finset.mem_Icc.mp hmem₂).2 hesc₁).elim
  · rfl
  · exact (false_of_lt_rightEscape hgt (lt_trans (Nat.cast_lt.mpr hn₁) hk) (hpre n₂ hn₂).2
      (Finset.mem_Icc.mp hmem₁).2 hesc₂).elim

/-- In Case 2, at most one valid index `n ≥ k` satisfies `b n ∈ [a, c]` and `β (b n) < a`. -/
theorem unique_leftEscape_case2 {β : ℕ → ℕ} {k : ℕ}
    (hpost : ∀ m : ℕ, k < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
        β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m)
    {a c n₁ n₂ : ℕ} (hn₁_ge : k ≤ n₁) (hn₂_ge : k ≤ n₂)
    (hn₁ : (n₁ : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hn₂ : (n₂ : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hmem₁ : Nat.nth (fun x ↦ β x ≠ x) n₁ ∈ Finset.Icc a c)
    (hmem₂ : Nat.nth (fun x ↦ β x ≠ x) n₂ ∈ Finset.Icc a c)
    (hesc₁ : β (Nat.nth (fun x ↦ β x ≠ x) n₁) < a)
    (hesc₂ : β (Nat.nth (fun x ↦ β x ≠ x) n₂) < a) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact (false_of_lt_leftEscape hlt hn₂ (hpost n₂ (lt_of_le_of_lt hn₁_ge hlt) hn₂).1
      (Finset.mem_Icc.mp hmem₁).1 hesc₂).elim
  · rfl
  · exact (false_of_lt_leftEscape hgt hn₁ (hpost n₁ (lt_of_le_of_lt hn₂_ge hgt) hn₁).1
      (Finset.mem_Icc.mp hmem₂).1 hesc₁).elim

/-- In Case 2, the right-escape branch (`n₁ < k`) and the left-escape branch (`k ≤ n₂`) are
mutually exclusive on any interval `[a, c]`. -/
theorem disjoint_rightEscape_leftEscape_case2 {β : ℕ → ℕ} {k : ℕ}
    (hpre : ∀ m < k, Nat.nth (fun x ↦ β x ≠ x) m < β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
      β (Nat.nth (fun x ↦ β x ≠ x) m) ≤ Nat.nth (fun x ↦ β x ≠ x) (m + 1))
    {a c n₁ n₂ : ℕ} (hn₁ : n₁ < k) (hn₂_ge : k ≤ n₂)
    (hn₂ : (n₂ : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hmem₂ : Nat.nth (fun x ↦ β x ≠ x) n₂ ∈ Finset.Icc a c)
    (hesc₁ : c < β (Nat.nth (fun x ↦ β x ≠ x) n₁)) : False :=
  false_of_lt_rightEscape (lt_of_lt_of_le hn₁ hn₂_ge) hn₂ (hpre n₁ hn₁).2
    (Finset.mem_Icc.mp hmem₂).2 hesc₁

/-- In repaired Case 3, at most one index `n ≤ k` satisfies `b n ∈ [a, c]` and `c < β (b n)`. -/
theorem unique_rightEscape_case3 {β : ℕ → ℕ} {k : ℕ}
    (hk1 : ((k + 1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hpre : ∀ m < k, Nat.nth (fun x ↦ β x ≠ x) m < β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
      β (Nat.nth (fun x ↦ β x ≠ x) m) ≤ Nat.nth (fun x ↦ β x ≠ x) (m + 1))
    {a c n₁ n₂ : ℕ} (hn₁ : n₁ ≤ k) (hn₂ : n₂ ≤ k)
    (hmem₁ : Nat.nth (fun x ↦ β x ≠ x) n₁ ∈ Finset.Icc a c)
    (hmem₂ : Nat.nth (fun x ↦ β x ≠ x) n₂ ∈ Finset.Icc a c)
    (hesc₁ : c < β (Nat.nth (fun x ↦ β x ≠ x) n₁))
    (hesc₂ : c < β (Nat.nth (fun x ↦ β x ≠ x) n₂)) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact (false_of_lt_rightEscape hlt (lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_of_le hn₂)) hk1)
      (hpre n₁ (lt_of_lt_of_le hlt hn₂)).2 (Finset.mem_Icc.mp hmem₂).2 hesc₁).elim
  · rfl
  · exact (false_of_lt_rightEscape hgt (lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_of_le hn₁)) hk1)
      (hpre n₂ (lt_of_lt_of_le hgt hn₁)).2 (Finset.mem_Icc.mp hmem₁).2 hesc₂).elim

/-- In repaired Case 3, at most one valid index `n > k` satisfies `b n ∈ [a, c]` and
`β (b n) < a`. -/
theorem unique_leftEscape_case3 {β : ℕ → ℕ} {k : ℕ}
    (hpost : ∀ m : ℕ, k < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
        β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m)
    {a c n₁ n₂ : ℕ} (hn₁_gt : k < n₁) (hn₂_gt : k < n₂)
    (hn₁ : (n₁ : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hn₂ : (n₂ : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hmem₁ : Nat.nth (fun x ↦ β x ≠ x) n₁ ∈ Finset.Icc a c)
    (hmem₂ : Nat.nth (fun x ↦ β x ≠ x) n₂ ∈ Finset.Icc a c)
    (hesc₁ : β (Nat.nth (fun x ↦ β x ≠ x) n₁) < a)
    (hesc₂ : β (Nat.nth (fun x ↦ β x ≠ x) n₂) < a) : n₁ = n₂ :=
  unique_leftEscape_case2 hpost (le_of_lt hn₁_gt) (le_of_lt hn₂_gt) hn₁ hn₂ hmem₁ hmem₂
    hesc₁ hesc₂

/-- In repaired Case 3, the right-escape branch (`n₁ ≤ k`) and the left-escape branch (`k < n₂`)
are mutually exclusive on any interval `[a, c]`. -/
theorem disjoint_rightEscape_leftEscape_case3 {β : ℕ → ℕ} {k : ℕ}
    (hpost : ∀ m : ℕ, k < m → (m : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      Nat.nth (fun x ↦ β x ≠ x) (m - 1) ≤ β (Nat.nth (fun x ↦ β x ≠ x) m) ∧
        β (Nat.nth (fun x ↦ β x ≠ x) m) < Nat.nth (fun x ↦ β x ≠ x) m)
    {a c n₁ n₂ : ℕ} (hn₁ : n₁ ≤ k) (hn₂_gt : k < n₂)
    (hn₂ : (n₂ : ℕ∞) < ENat.card {x : ℕ | β x ≠ x})
    (hmem₁ : Nat.nth (fun x ↦ β x ≠ x) n₁ ∈ Finset.Icc a c)
    (hesc₂ : β (Nat.nth (fun x ↦ β x ≠ x) n₂) < a) : False :=
  false_of_lt_leftEscape (lt_of_le_of_lt hn₁ hn₂_gt) hn₂ (hpost n₂ hn₂_gt hn₂).1
    (Finset.mem_Icc.mp hmem₁).1 hesc₂

private lemma mapsTo_icc_of_nonFixed_cases {β : ℕ → ℕ} {w : NatInterval → ℕ}
    {a c : ℕ} (hac : a ≤ c)
    (hstep : ∀ n : ℕ, (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} →
      Nat.nth (fun x ↦ β x ≠ x) n ∈ Finset.Icc a c →
      Nat.nth (fun x ↦ β x ≠ x) n ≠ w (NatInterval.icc a c hac) →
      β (Nat.nth (fun x ↦ β x ≠ x) n) ∈ Finset.Icc a c) :
    Set.MapsTo β (((NatInterval.icc a c hac).1 : Set ℕ) \ {w (NatInterval.icc a c hac)})
      (NatInterval.icc a c hac).1 := by
  rintro x ⟨hx_mem, hx_ne⟩
  rw [NatInterval.icc_val, Finset.mem_coe] at hx_mem ⊢
  rw [Set.mem_singleton_iff] at hx_ne
  by_cases hfix : β x = x
  · rwa [hfix]
  · obtain ⟨n, hn, rfl⟩ := exists_lt_enatCard_nth_eq (p := fun y ↦ β y ≠ y) hfix
    exact hstep n hn hx_mem hx_ne

/-- Complete classification of pairs `(β, w)` for which every finite closed interval `s ⊆ ℕ`
satisfies `w s ∈ s.1` and `Set.MapsTo β ((s.1 : Set ℕ) \ {w s}) s.1`: these are precisely the
pairs satisfying `IsNatIntervalQuasiInvariantCase1`, `IsNatIntervalQuasiInvariantCase2`, or the
repaired `IsNatIntervalQuasiInvariantCase3`. -/
theorem forall_intOneQuasiInvariant_natInterval_iff (β : ℕ → ℕ) (w : NatInterval → ℕ) :
    (∀ s : NatInterval, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set ℕ) \ {w s}) s.1) ↔
      IsNatIntervalQuasiInvariantCase1 β w ∨
        IsNatIntervalQuasiInvariantCase2 β w ∨
        IsNatIntervalQuasiInvariantCase3 β w := by
  classical
  let b : ℕ → ℕ := Nat.nth (fun x ↦ β x ≠ x)
  let N : ℕ∞ := ENat.card {x : ℕ | β x ≠ x}
  constructor
  · intro h
    by_cases hcase1 : ∀ n : ℕ, (n : ℕ∞) < N →
        b n < β (b n) ∧ (((n + 1 : ℕ) : ℕ∞) < N → β (b n) ≤ b (n + 1))
    · left
      refine ⟨hcase1, fun a c hac ↦ ⟨(h (NatInterval.icc a c hac)).1, fun n _ hmem hc ↦ ?_⟩⟩
      exact witness_eq_of_not_mem_icc h hac hmem (by rw [Finset.mem_Icc]; omega)
    · right
      have hex : ∃ n : ℕ, (n : ℕ∞) < N ∧
          ¬ (b n < β (b n) ∧ (((n + 1 : ℕ) : ℕ∞) < N → β (b n) ≤ b (n + 1))) := by
        push Not at hcase1
        rcases hcase1 with ⟨n, hn, hfail⟩
        exact ⟨n, hn, fun hok ↦ by
          rcases hfail hok.1 with ⟨hn1, hgt⟩; exact not_le_of_gt hgt (hok.2 hn1)⟩
      let k : ℕ := Nat.find hex
      have hk_spec := Nat.find_spec hex
      have hk_lt : (k : ℕ∞) < N := hk_spec.1
      have hpre : ∀ m < k, b m < β (b m) ∧ β (b m) ≤ b (m + 1) := by
        intro m hmk
        have hnot := Nat.find_min hex hmk
        have hm_lt : (m : ℕ∞) < N := lt_trans (Nat.cast_lt.mpr hmk) hk_lt
        have hm1_lt : ((m + 1 : ℕ) : ℕ∞) < N :=
          lt_of_le_of_lt (Nat.cast_le.mpr (Nat.succ_le_of_lt hmk)) hk_lt
        push Not at hnot
        exact ⟨(hnot hm_lt).1, (hnot hm_lt).2 hm1_lt⟩
      rcases lt_or_gt_of_ne (nth_mem_of_lt_enatCard (p := fun x ↦ β x ≠ x) hk_lt) with
        hlt_k | hgt_k
      · left
        refine ⟨k, hk_lt, hpre, hlt_k, nonFixed_descend_of_lt h hlt_k, fun a c hac ↦ ?_⟩
        exact ⟨(h (NatInterval.icc a c hac)).1,
          fun n _ hmem hc ↦ witness_eq_of_not_mem_icc h hac hmem (by rw [Finset.mem_Icc]; omega),
          fun n _ _ hmem ha ↦
            witness_eq_of_not_mem_icc h hac hmem (by rw [Finset.mem_Icc]; omega)⟩
      · right
        have hnot_imp : ¬ (((k + 1 : ℕ) : ℕ∞) < N → β (b k) ≤ b (k + 1)) := fun himp ↦
          hk_spec.2 ⟨hgt_k, himp⟩
        push Not at hnot_imp
        rcases hnot_imp with ⟨hk1_lt, hgt_next⟩
        refine ⟨k, hk1_lt, hpre, hgt_next, nonFixed_descend_of_gt_next h hk1_lt hgt_next,
          fun a c hac ↦ ?_⟩
        exact ⟨(h (NatInterval.icc a c hac)).1,
          fun n _ hmem hc ↦ witness_eq_of_not_mem_icc h hac hmem (by rw [Finset.mem_Icc]; omega),
          fun n _ _ hmem ha ↦
            witness_eq_of_not_mem_icc h hac hmem (by rw [Finset.mem_Icc]; omega)⟩
  · intro h s
    rw [NatInterval.eq_icc_min_max s]
    let a := s.1.min' s.nonempty
    let c := s.1.max' s.nonempty
    have hac : a ≤ c := Finset.min'_le _ _ (s.1.max'_mem s.nonempty)
    rcases h with
      ⟨hstep, hw⟩ | ⟨k, _, hpre, hlt_k, hpost, hw⟩ | ⟨k, hk1, hpre, hgt_next, hpost, hw⟩
    · refine ⟨(hw a c hac).1, mapsTo_icc_of_nonFixed_cases hac fun n hn hmem hne ↦ ?_⟩
      rw [Finset.mem_Icc]
      refine ⟨le_trans (Finset.mem_Icc.mp hmem).1 (hstep n hn).1.le, ?_⟩
      by_contra hgt; push Not at hgt
      exact hne ((hw a c hac).2 n hn hmem hgt).symm
    · refine ⟨(hw a c hac).1, mapsTo_icc_of_nonFixed_cases hac fun n hn hmem hne ↦ ?_⟩
      rw [Finset.mem_Icc]
      by_cases hnk : n < k
      · refine ⟨le_trans (Finset.mem_Icc.mp hmem).1 (hpre n hnk).1.le, ?_⟩
        by_contra hgt; push Not at hgt
        exact hne ((hw a c hac).2.1 n hnk hmem hgt).symm
      · push Not at hnk
        have hβ_lt : β (b n) < b n := by
          rcases eq_or_lt_of_le hnk with rfl | hkn
          · exact hlt_k
          · exact (hpost n hkn hn).2
        refine ⟨?_, le_trans hβ_lt.le (Finset.mem_Icc.mp hmem).2⟩
        by_contra hlt; push Not at hlt
        exact hne ((hw a c hac).2.2 n hnk hn hmem hlt).symm
    · refine ⟨(hw a c hac).1, mapsTo_icc_of_nonFixed_cases hac fun n hn hmem hne ↦ ?_⟩
      rw [Finset.mem_Icc]
      by_cases hnk : n ≤ k
      · have hβ_gt : b n < β (b n) := by
          rcases lt_or_eq_of_le hnk with hlt | rfl
          · exact (hpre n hlt).1
          · exact lt_trans (nth_lt_nth_of_lt_enatCard (Nat.lt_succ_self n) hk1) hgt_next
        refine ⟨le_trans (Finset.mem_Icc.mp hmem).1 hβ_gt.le, ?_⟩
        by_contra hgt; push Not at hgt
        exact hne ((hw a c hac).2.1 n hnk hmem hgt).symm
      · push Not at hnk
        refine ⟨?_, le_trans (hpost n hnk hn).2.le (Finset.mem_Icc.mp hmem).2⟩
        by_contra hlt; push Not at hlt
        exact hne ((hw a c hac).2.2 n hnk hn hmem hlt).symm

end ThreeCaseClassification

section CounterexampleAndWitnesses

/-- The Case 3 jump map on `ℕ` sending `0 ↦ 2` and `n + 1 ↦ n`. -/
def case3JumpMap : ℕ → ℕ
  | 0 => 2
  | n + 1 => n

/-- Definitional unfolding of `case3JumpMap`. -/
lemma case3JumpMap_def (n : ℕ) :
    case3JumpMap n = match n with | 0 => 2 | k + 1 => k := by rfl

/-- Value of `case3JumpMap` at `0`. -/
@[simp, grind =] lemma case3JumpMap_zero : case3JumpMap 0 = 2 := by rfl

/-- Value of `case3JumpMap` at `n + 1`. -/
@[simp, grind =] lemma case3JumpMap_succ (n : ℕ) : case3JumpMap (n + 1) = n := by rfl

private lemma case3JumpMap_ne_self (n : ℕ) : case3JumpMap n ≠ n := by cases n <;> simp

/-- Witness selector sending `[0, 1]` to `1` and every other finite closed interval in `ℕ` to its
minimum element. -/
def case3BadWitness (s : NatInterval) : ℕ :=
  if s.1 = Finset.Icc 0 1 then 1 else s.1.min' s.nonempty

/-- Definitional unfolding of `case3BadWitness`. -/
lemma case3BadWitness_def :
    case3BadWitness = fun s : NatInterval ↦
      if s.1 = Finset.Icc 0 1 then 1 else s.1.min' s.nonempty := by rfl

/-- Evaluation of `case3BadWitness`. -/
@[simp, grind =]
lemma case3BadWitness_apply (s : NatInterval) :
    case3BadWitness s = if s.1 = Finset.Icc 0 1 then 1 else s.1.min' s.nonempty := by rfl

/-- Counterexample to the sufficiency of the unamended Case 3 witness formula: `case3JumpMap` has
all of `ℕ` as non-fixed points (`b n = n`) and satisfies the Case 3 map conditions at `k = 0`,
while `case3BadWitness` satisfies the unamended Case 3 witness conditions (empty right-escape
branch `n < 0` and left-escape branch `0 ≤ n`), yet `[0, 1] \ {case3BadWitness [0, 1]}` is not
mapped into `[0, 1]` by `case3JumpMap`. -/
theorem prop5_2_case3_sufficiency_counterexample :
    ENat.card {x : ℕ | case3JumpMap x ≠ x} = ⊤ ∧
    (∀ n : ℕ, Nat.nth (fun x ↦ case3JumpMap x ≠ x) n = n) ∧
    Nat.nth (fun x ↦ case3JumpMap x ≠ x) 1 <
      case3JumpMap (Nat.nth (fun x ↦ case3JumpMap x ≠ x) 0) ∧
    (∀ m : ℕ, 0 < m →
      Nat.nth (fun x ↦ case3JumpMap x ≠ x) (m - 1) ≤
        case3JumpMap (Nat.nth (fun x ↦ case3JumpMap x ≠ x) m) ∧
      case3JumpMap (Nat.nth (fun x ↦ case3JumpMap x ≠ x) m) <
        Nat.nth (fun x ↦ case3JumpMap x ≠ x) m) ∧
    (∀ a c : ℕ, ∀ hac : a ≤ c,
      case3BadWitness (NatInterval.icc a c hac) ∈ Finset.Icc a c ∧
      (∀ n < 0, Nat.nth (fun x ↦ case3JumpMap x ≠ x) n ∈ Finset.Icc a c →
        c < case3JumpMap (Nat.nth (fun x ↦ case3JumpMap x ≠ x) n) →
        case3BadWitness (NatInterval.icc a c hac) = Nat.nth (fun x ↦ case3JumpMap x ≠ x) n) ∧
      (∀ n : ℕ, 0 ≤ n → Nat.nth (fun x ↦ case3JumpMap x ≠ x) n ∈ Finset.Icc a c →
        case3JumpMap (Nat.nth (fun x ↦ case3JumpMap x ≠ x) n) < a →
        case3BadWitness (NatInterval.icc a c hac) = Nat.nth (fun x ↦ case3JumpMap x ≠ x) n)) ∧
    ¬ Set.MapsTo case3JumpMap
        ((Finset.Icc 0 1 : Set ℕ) \ {case3BadWitness (NatInterval.icc 0 1 (by omega))})
        (Finset.Icc 0 1 : Set ℕ) := by
  have hcard : ENat.card {x : ℕ | case3JumpMap x ≠ x} = ⊤ :=
    enatCard_eq_top_of_forall case3JumpMap_ne_self
  have hnth : ∀ n : ℕ, Nat.nth (fun x ↦ case3JumpMap x ≠ x) n = n :=
    nth_eq_id_of_forall case3JumpMap_ne_self
  refine ⟨hcard, hnth, ?_, ?_, ?_, ?_⟩
  · rw [hnth 1, hnth 0, case3JumpMap_zero]; omega
  · intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [hnth (r + 1 - 1), hnth (r + 1), Nat.add_sub_cancel, case3JumpMap_succ]
    exact ⟨le_rfl, Nat.lt_succ_self r⟩
  · intro a c hac
    refine ⟨?_, fun n hn _ _ ↦ (Nat.not_lt_zero n hn).elim, ?_⟩
    · rw [case3BadWitness_apply]
      split_ifs with heq
      · rw [NatInterval.icc_val] at heq; rw [heq, Finset.mem_Icc]; omega
      · rw [NatInterval.min'_icc hac, Finset.mem_Icc]; exact ⟨le_rfl, hac⟩
    · intro n _ hmem hlt
      rw [hnth n, Finset.mem_Icc] at hmem; rw [hnth n] at hlt ⊢
      cases n with
      | zero => rw [case3JumpMap_zero] at hlt; omega
      | succ r =>
        rw [case3JumpMap_succ] at hlt
        have hne_01 : (NatInterval.icc a c hac).1 ≠ Finset.Icc 0 1 := by
          intro heq
          have h0 : (0 : ℕ) ∈ Finset.Icc a c := by
            rw [← NatInterval.icc_val a c hac, heq, Finset.mem_Icc]; omega
          rw [Finset.mem_Icc] at h0; omega
        rw [case3BadWitness_apply, ite_eq_right_iff.mpr fun h01 ↦ (hne_01 h01).elim,
          NatInterval.min'_icc hac]
        omega
  · intro hmaps
    have hw01 : case3BadWitness (NatInterval.icc 0 1 (by omega)) = 1 := by
      rw [case3BadWitness_apply]; exact ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim
    have h0_mem : (0 : ℕ) ∈
        (Finset.Icc 0 1 : Set ℕ) \ {case3BadWitness (NatInterval.icc 0 1 (by omega))} := by
      rw [hw01, Set.mem_sdiff, Finset.mem_coe, Finset.mem_Icc, Set.mem_singleton_iff]; omega
    have h2_mem := hmaps h0_mem
    rw [case3JumpMap_zero, Finset.mem_coe, Finset.mem_Icc] at h2_mem; omega

/-- Valid repaired Case 3 witness selector for `case3JumpMap`, sending every interval `s` to its
minimum element. -/
def case3GoodWitness (s : NatInterval) : ℕ := s.1.min' s.nonempty

/-- Definitional unfolding of `case3GoodWitness`. -/
lemma case3GoodWitness_def :
    case3GoodWitness = fun s : NatInterval ↦ s.1.min' s.nonempty := by rfl

/-- Evaluation of `case3GoodWitness`. -/
@[simp, grind =]
lemma case3GoodWitness_apply (s : NatInterval) :
    case3GoodWitness s = s.1.min' s.nonempty := by rfl

/-- The pair `(case3JumpMap, case3GoodWitness)` witnesses repaired Case 3. -/
theorem isNatIntervalQuasiInvariantCase3_case3JumpMap :
    IsNatIntervalQuasiInvariantCase3 case3JumpMap case3GoodWitness := by
  have hcard : ENat.card {x : ℕ | case3JumpMap x ≠ x} = ⊤ :=
    enatCard_eq_top_of_forall case3JumpMap_ne_self
  have hnth : ∀ n : ℕ, Nat.nth (fun x ↦ case3JumpMap x ≠ x) n = n :=
    nth_eq_id_of_forall case3JumpMap_ne_self
  refine ⟨0, by rw [hcard]; exact ENat.natCast_lt_top 1,
    fun m hm ↦ (Nat.not_lt_zero m hm).elim, ?_, ?_, ?_⟩
  · rw [hnth 1, hnth 0, case3JumpMap_zero]; omega
  · intro m hm _
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [hnth (r + 1 - 1), hnth (r + 1), Nat.add_sub_cancel, case3JumpMap_succ]
    exact ⟨le_rfl, Nat.lt_succ_self r⟩
  · intro a c hac
    refine ⟨?_, ?_, ?_⟩
    · rw [case3GoodWitness_apply, NatInterval.min'_icc hac, Finset.mem_Icc]
      exact ⟨le_rfl, hac⟩
    · intro n hn hmem _
      obtain rfl : n = 0 := Nat.le_zero.mp hn
      rw [hnth 0, Finset.mem_Icc] at hmem
      rw [case3GoodWitness_apply, NatInterval.min'_icc hac, hnth 0]; omega
    · intro n hn _ hmem hlt
      obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
      rw [hnth (r + 1), Finset.mem_Icc] at hmem
      rw [hnth (r + 1), case3JumpMap_succ] at hlt
      rw [case3GoodWitness_apply, NatInterval.min'_icc hac, hnth (r + 1)]; omega

/-- The successor map `Nat.succ` with maximum-element selector witnesses Case 1 with infinitely
many non-fixed points. -/
theorem isNatIntervalQuasiInvariantCase1_succ :
    IsNatIntervalQuasiInvariantCase1 Nat.succ (fun s : NatInterval ↦ s.1.max' s.nonempty) := by
  have hnth : ∀ n : ℕ, Nat.nth (fun x ↦ Nat.succ x ≠ x) n = n :=
    nth_eq_id_of_forall fun x ↦ Nat.succ_ne_self x
  refine ⟨fun n _ ↦ ?_, fun a c hac ↦ ?_⟩
  · rw [hnth n, hnth (n + 1)]; exact ⟨Nat.lt_succ_self n, fun _ ↦ le_rfl⟩
  · refine ⟨by dsimp only; rw [NatInterval.max'_icc hac, Finset.mem_Icc]; exact ⟨hac, le_rfl⟩,
      fun n _ hmem hc ↦ ?_⟩
    dsimp only
    rw [hnth n, Finset.mem_Icc] at hmem; rw [hnth n, Nat.succ_eq_add_one] at hc
    rw [NatInterval.max'_icc hac, hnth n]; omega

/-- Concrete Case 2 map on `ℕ` sending `0 ↦ 1`, `1 ↦ 0`, and `n + 2 ↦ n + 1`. -/
def case2WitnessMap : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 1

/-- Definitional unfolding of `case2WitnessMap`. -/
lemma case2WitnessMap_def (n : ℕ) :
    case2WitnessMap n = match n with | 0 => 1 | 1 => 0 | k + 2 => k + 1 := by rfl

/-- Value of `case2WitnessMap` at `0`. -/
@[simp, grind =] lemma case2WitnessMap_zero : case2WitnessMap 0 = 1 := by rfl

/-- Value of `case2WitnessMap` at `1`. -/
@[simp, grind =] lemma case2WitnessMap_one : case2WitnessMap 1 = 0 := by rfl

/-- Value of `case2WitnessMap` at `n + 2`. -/
@[simp, grind =] lemma case2WitnessMap_add_two (n : ℕ) : case2WitnessMap (n + 2) = n + 1 := by rfl

private lemma case2WitnessMap_ne_self (n : ℕ) : case2WitnessMap n ≠ n := by
  match n with
  | 0 => simp
  | 1 => simp
  | k + 2 => rw [case2WitnessMap_add_two]; omega

/-- The map `case2WitnessMap` with minimum-element selector witnesses Case 2 at turning index
`k = 1`. -/
theorem isNatIntervalQuasiInvariantCase2_case2WitnessMap :
    IsNatIntervalQuasiInvariantCase2 case2WitnessMap
      (fun s : NatInterval ↦ s.1.min' s.nonempty) := by
  have hcard : ENat.card {x : ℕ | case2WitnessMap x ≠ x} = ⊤ :=
    enatCard_eq_top_of_forall case2WitnessMap_ne_self
  have hnth : ∀ n : ℕ, Nat.nth (fun x ↦ case2WitnessMap x ≠ x) n = n :=
    nth_eq_id_of_forall case2WitnessMap_ne_self
  refine ⟨1, by rw [hcard]; exact ENat.natCast_lt_top 1, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    rw [hnth 0, hnth 1, case2WitnessMap_zero]; exact ⟨Nat.zero_lt_one, le_rfl⟩
  · rw [hnth 1, case2WitnessMap_one]; exact Nat.zero_lt_one
  · intro m hm _
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    rw [hnth (r + 2 - 1), hnth (r + 2), case2WitnessMap_add_two]; omega
  · intro a c hac
    refine ⟨by dsimp only; rw [NatInterval.min'_icc hac, Finset.mem_Icc]; exact ⟨le_rfl, hac⟩,
      ?_, ?_⟩
    · intro n hn hmem hc
      dsimp only
      obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
      rw [hnth 0, Finset.mem_Icc] at hmem; rw [hnth 0, case2WitnessMap_zero] at hc
      rw [NatInterval.min'_icc hac, hnth 0]; omega
    · intro n hn _ hmem ha
      dsimp only
      rw [hnth n, Finset.mem_Icc] at hmem; rw [hnth n] at ha ⊢; rw [NatInterval.min'_icc hac]
      match n with
      | 0 => omega
      | 1 => rw [case2WitnessMap_one] at ha; omega
      | r + 2 => rw [case2WitnessMap_add_two] at ha; omega

/-- Concrete Case 1 map on `ℕ` with finitely many non-fixed points (`{0, 1}`): `0 ↦ 1`, `1 ↦ 2`,
and `n + 2 ↦ n + 2`. -/
def finiteCase1Map : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => n + 2

/-- Definitional unfolding of `finiteCase1Map`. -/
lemma finiteCase1Map_def (n : ℕ) :
    finiteCase1Map n = match n with | 0 => 1 | 1 => 2 | k + 2 => k + 2 := by rfl

/-- Value of `finiteCase1Map` at `0`. -/
@[simp, grind =] lemma finiteCase1Map_zero : finiteCase1Map 0 = 1 := by rfl

/-- Value of `finiteCase1Map` at `1`. -/
@[simp, grind =] lemma finiteCase1Map_one : finiteCase1Map 1 = 2 := by rfl

/-- Value of `finiteCase1Map` at `n + 2`. -/
@[simp, grind =] lemma finiteCase1Map_add_two (n : ℕ) : finiteCase1Map (n + 2) = n + 2 := by rfl

/-- The map `finiteCase1Map` has exactly `2` non-fixed points (`0` and `1`) and witnesses Case 1
with the maximum-element selector. -/
theorem isNatIntervalQuasiInvariantCase1_finiteCase1Map :
    ENat.card {x : ℕ | finiteCase1Map x ≠ x} = 2 ∧
      IsNatIntervalQuasiInvariantCase1 finiteCase1Map
        (fun s : NatInterval ↦ s.1.max' s.nonempty) := by
  have hset : {x : ℕ | finiteCase1Map x ≠ x} = ((Finset.Icc 0 1 : Finset ℕ) : Set ℕ) := by
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
    match x with
    | 0 => simp
    | 1 => simp
    | k + 2 => rw [finiteCase1Map_add_two]; simp
  have hcard : ENat.card {x : ℕ | finiteCase1Map x ≠ x} = 2 := by
    rw [hset, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]; decide
  have hnth0 : Nat.nth (fun x ↦ finiteCase1Map x ≠ x) 0 = 0 := Nat.nth_zero_of_zero (by simp)
  have hnth1 : Nat.nth (fun x ↦ finiteCase1Map x ≠ x) 1 = 1 := by
    have h1lt : ((1 : ℕ) : ℕ∞) < ENat.card {x : ℕ | finiteCase1Map x ≠ x} := by
      rw [hcard]; exact Nat.cast_lt.mpr (by decide)
    have hgt0 : 0 < Nat.nth (fun x ↦ finiteCase1Map x ≠ x) 1 := by
      rw [← hnth0]; exact nth_lt_nth_of_lt_enatCard Nat.zero_lt_one h1lt
    have hmem1 : Nat.nth (fun x ↦ finiteCase1Map x ≠ x) 1 ∈
        ((Finset.Icc 0 1 : Finset ℕ) : Set ℕ) := by
      rw [← hset]; exact nth_mem_of_lt_enatCard h1lt
    rw [Finset.mem_coe, Finset.mem_Icc] at hmem1; omega
  refine ⟨hcard, fun n hn ↦ ?_, fun a c hac ↦ ?_⟩
  · rw [hcard] at hn; have hn_lt : n < 2 := Nat.cast_lt.mp hn
    match n with
    | 0 => rw [hnth0, hnth1, finiteCase1Map_zero]; exact ⟨Nat.zero_lt_one, fun _ ↦ le_rfl⟩
    | 1 =>
      rw [hnth1, finiteCase1Map_one]
      refine ⟨by omega, fun h2 ↦ ?_⟩
      rw [hcard] at h2; exact (lt_irrefl (2 : ℕ∞) h2).elim
    | k + 2 => omega
  · refine ⟨by dsimp only; rw [NatInterval.max'_icc hac, Finset.mem_Icc]; exact ⟨hac, le_rfl⟩,
      fun n hn hmem hc ↦ ?_⟩
    dsimp only; rw [hcard] at hn; have hn_lt : n < 2 := Nat.cast_lt.mp hn
    match n with
    | 0 =>
      rw [hnth0, Finset.mem_Icc] at hmem; rw [hnth0, finiteCase1Map_zero] at hc
      rw [NatInterval.max'_icc hac, hnth0]; omega
    | 1 =>
      rw [hnth1, Finset.mem_Icc] at hmem; rw [hnth1, finiteCase1Map_one] at hc
      rw [NatInterval.max'_icc hac, hnth1]; omega
    | k + 2 => omega

end CounterexampleAndWitnesses

section StrictEscapeCorollary

/-- Sharp characterization of pairs `(β, w)` for which every finite closed interval `s ⊆ ℕ`
satisfies `w s ∈ s.1`, `Set.MapsTo β ((s.1 : Set ℕ) \ {w s}) s.1`, and `β (w s) ∉ s.1`: the
unique solution is `β = Nat.succ` and `w s = s.1.max' s.nonempty`. -/
theorem forall_strict_intOneQuasiInvariant_natInterval_iff (β : ℕ → ℕ) (w : NatInterval → ℕ) :
    (∀ s : NatInterval,
      w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set ℕ) \ {w s}) s.1 ∧ β (w s) ∉ s.1) ↔
      β = Nat.succ ∧ ∀ s : NatInterval, w s = s.1.max' s.nonempty := by
  constructor
  · intro h
    have hne : ∀ a : ℕ, β a ≠ a := by
      intro a
      let s := NatInterval.icc a a le_rfl
      have hw_mem : w s ∈ Finset.Icc a a := (h s).1
      have hw_eq : w s = a := by rw [Finset.mem_Icc] at hw_mem; omega
      have hnot : β (w s) ∉ Finset.Icc a a := (h s).2.2
      rw [hw_eq, Finset.mem_Icc] at hnot; omega
    have hcard : ENat.card {x : ℕ | β x ≠ x} = ⊤ := enatCard_eq_top_of_forall hne
    have hnth : ∀ n : ℕ, Nat.nth (fun x ↦ β x ≠ x) n = n := nth_eq_id_of_forall hne
    have hlt_top : ∀ n : ℕ, (n : ℕ∞) < ENat.card {x : ℕ | β x ≠ x} :=
      fun n ↦ hcard ▸ ENat.natCast_lt_top n
    have hclass :=
      (forall_intOneQuasiInvariant_natInterval_iff β w).mp fun s ↦ ⟨(h s).1, (h s).2.1⟩
    rcases hclass with h1 | ⟨k, _, hpre, hlt_k, _, _⟩ | ⟨k, _, hpre, hgt_next, hpost, _⟩
    · have hβ_eq : β = Nat.succ := by
        funext n
        have hstep := h1.1 n (hlt_top n)
        have hlo : n < β n := by simpa only [hnth n] using hstep.1
        have hhi : β n ≤ n + 1 := by simpa only [hnth n, hnth (n + 1)] using hstep.2 (hlt_top _)
        omega
      refine ⟨hβ_eq, fun s ↦ ?_⟩
      rw [NatInterval.eq_icc_min_max s]
      let a := s.1.min' s.nonempty; let c := s.1.max' s.nonempty
      have hac : a ≤ c := Finset.min'_le _ _ (s.1.max'_mem s.nonempty)
      have hwc : w (NatInterval.icc a c hac) = c := by
        have hmem : Nat.nth (fun x ↦ β x ≠ x) c ∈ Finset.Icc a c := by
          rw [hnth c, Finset.mem_Icc]; exact ⟨hac, le_rfl⟩
        have hgt : c < β (Nat.nth (fun x ↦ β x ≠ x) c) := by
          rw [hnth c, hβ_eq]; exact Nat.lt_succ_self c
        simpa only [hnth c] using (h1.2 a c hac).2 c (hlt_top c) hmem hgt
      rw [hwc, NatInterval.max'_icc hac]
    · exfalso
      let s := NatInterval.icc 0 k (Nat.zero_le k)
      have hw_mem : w s ∈ Finset.Icc 0 k := (h s).1
      rw [Finset.mem_Icc] at hw_mem
      refine (h s).2.2 (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩)
      rcases lt_or_eq_of_le hw_mem.2 with hlt | heq
      · have hle : β (w s) ≤ w s + 1 := by
          simpa only [hnth (w s), hnth (w s + 1)] using (hpre (w s) hlt).2
        omega
      · rw [heq]; have hlt' : β k < k := by simpa only [hnth k] using hlt_k
        omega
    · exfalso
      let s := NatInterval.icc 0 (β k) (Nat.zero_le (β k))
      have hlt_M : k + 1 < β k := by simpa only [hnth (k + 1), hnth k] using hgt_next
      have hw_mem : w s ∈ Finset.Icc 0 (β k) := (h s).1
      rw [Finset.mem_Icc] at hw_mem
      refine (h s).2.2 (Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩)
      rcases lt_trichotomy (w s) k with hlt | heq | hgt
      · have hle : β (w s) ≤ w s + 1 := by
          simpa only [hnth (w s), hnth (w s + 1)] using (hpre (w s) hlt).2
        omega
      · rw [heq]
      · have hβ_lt : β (w s) < w s := by
          simpa only [hnth (w s)] using (hpost (w s) hgt (hlt_top (w s))).2
        omega
  · rintro ⟨rfl, hw⟩ s
    rw [hw s]
    refine ⟨Finset.max'_mem s.1 s.nonempty, ?_, ?_⟩
    · rintro x ⟨hx_mem, hx_ne⟩
      have hs_eq : s.1 = Finset.Icc (s.1.min' s.nonempty) (s.1.max' s.nonempty) := by
        have heq := congrArg Subtype.val (NatInterval.eq_icc_min_max s)
        rwa [NatInterval.icc_val] at heq
      rw [Finset.mem_coe, hs_eq, Finset.mem_Icc] at hx_mem ⊢
      rw [Set.mem_singleton_iff] at hx_ne; simp only [Nat.succ_eq_add_one]; omega
    · intro hmem
      have hle : Nat.succ (s.1.max' s.nonempty) ≤ s.1.max' s.nonempty :=
        Finset.le_max' s.1 _ hmem
      omega

/-- Every candidate map `β` from the second case of the strict-escape corollary (for any
`nStar ≠ u`) has no fixed points, maps `[0, max (nStar + 1) u]` into itself, and therefore admits
no selector `w : NatInterval → ℕ` satisfying the strict-escape hypothesis on all intervals. -/
theorem not_forall_strict_intOneQuasiInvariant_of_corollary_case2 {nStar u : ℕ}
    (hne : nStar ≠ u) :
    let β : ℕ → ℕ := fun n ↦ if n < nStar then n + 1 else if n = nStar then u else n - 1
    (∀ n : ℕ, β n ≠ n) ∧
    Set.MapsTo β (Finset.Icc 0 (max (nStar + 1) u) : Set ℕ)
      (Finset.Icc 0 (max (nStar + 1) u) : Set ℕ) ∧
    ¬ ∃ w : NatInterval → ℕ, ∀ s : NatInterval,
      w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set ℕ) \ {w s}) s.1 ∧ β (w s) ∉ s.1 := by
  let β : ℕ → ℕ := fun n ↦ if n < nStar then n + 1 else if n = nStar then u else n - 1
  have hmaps : Set.MapsTo β (Finset.Icc 0 (max (nStar + 1) u) : Set ℕ)
      (Finset.Icc 0 (max (nStar + 1) u) : Set ℕ) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_Icc] at hx ⊢
    refine ⟨Nat.zero_le _, ?_⟩
    dsimp only [β]; split_ifs <;> omega
  refine ⟨fun n ↦ by dsimp only [β]; split_ifs <;> omega, hmaps, ?_⟩
  rintro ⟨w, hw⟩
  let s := NatInterval.icc 0 (max (nStar + 1) u) (Nat.zero_le _)
  exact (hw s).2.2 (Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr (hw s).1)))

end StrictEscapeCorollary

end Papers.arxiv_2210_11412
