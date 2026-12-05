module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Klíma, Jonatan Kolegar, "Well
   quasi-orders arising from finite ordered semigroups", arXiv:2203.06535,
   https://arxiv.org/abs/2203.06535. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Papers.arxiv_2203_06535.Conditions
public import Papers.arxiv_2203_06535.Defs

import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Papers.arxiv_2203_06535.Bucher

/-!
# Sufficient Conditions and Classes of Congenial Ordered Semigroups

This module formalizes Section 3 (`prop:silnejis-nez-1`, `prop:nulajed`, `prop:inverse`) and the
Appendix material (`th:polstar`, chains of simple semigroups, proofs of `prop:nulajed` and
`prop:inverse`) from Ondřej Klíma and Jonatan Kolegar, *Well Quasi-Orders Arising from Finite
Ordered Semigroups* (`arXiv:2203.06535`).

## Main definitions

* `SatisfiesPolstar`: sufficient condition `(polstar)` (`main.tex:942`).
* `IsChainOfSimple`: semigroups that are chains of simple semigroups (`main.tex:959-968`).
* `IsZeroSimple`, `IsZeroSimpleTopOrder`: `0`-simple semigroups and the class `0-CS^-`
  (`main.tex:876-881`).
* `InverseSemigroup`, `AntiNatural`: inverse semigroups and their anti-natural partial order
  (`main.tex:897-916`).

## Main results

* `isCongenial_of_satisfiesPolstar`: Theorem `th:polstar` (`main.tex:937-956`).
* `isCongenial_of_le_mul_omegaPow`: Proposition `prop:silnejis-nez-1` (`main.tex:435-446`).
* `satisfiesPolstar_iff_isChainOfSimple_of_eq_order`: equivalence of `(polstar)` with chains of
  simple semigroups for equality-ordered finite semigroups (`main.tex:959-968`).
* `isCongenial_of_zeroSimpleTopOrder`: Proposition `prop:nulajed` (`main.tex:883-895`).
* `isCongenial_of_inverseSemigroup_antiNatural`: Proposition `prop:inverse` (`main.tex:914-916`).
-/

public section

namespace Papers.arxiv_2203_06535

universe u

/-! ### Theorem `th:polstar`, Chains of Simple Semigroups, and Proposition `prop:silnejis-nez-1` -/

/-- Condition `(polstar)` from Appendix Theorem `th:polstar` (`main.tex:942`):
every nonempty subset `F ⊆ S` contains `s ∈ F` such that `e ≤_L s → s ≤ s * e` for every
idempotent `e ∈ ⟨F⟩`. -/
def SatisfiesPolstar (S : Type*) [Semigroup S] [PartialOrder S] : Prop :=
  ∀ F : Set S, F.Nonempty →
    ∃ s ∈ F, ∀ e ∈ Subsemigroup.closure F, IsIdempotentElem e → GreenLLe e s → s ≤ s * e

/-- Characterization of `SatisfiesPolstar`. -/
theorem satisfiesPolstar_iff (S : Type*) [Semigroup S] [PartialOrder S] :
    SatisfiesPolstar S ↔
      ∀ F : Set S, F.Nonempty →
        ∃ s ∈ F, ∀ e ∈ Subsemigroup.closure F, IsIdempotentElem e → GreenLLe e s → s ≤ s * e := by
  rfl

section PolstarAndSufficient

variable {S : Type u} [Semigroup S] [PartialOrder S]

omit [PartialOrder S] in
private theorem evalHom_mem_closure_of_forall {F : Set S} {w : FreeSemigroup S}
    (hw : ∀ s ∈ toList w, s ∈ F) : evalHom S w ∈ Subsemigroup.closure F := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    exact Subsemigroup.subset_closure (hw a (by simp))
  | ih2 a u _ ih =>
    rw [map_mul, evalHom_of]
    exact Subsemigroup.mul_mem _
      (Subsemigroup.subset_closure (hw a (by simp)))
      (ih fun x hx ↦ hw x (by simp [hx]))

omit [PartialOrder S] in
private theorem greenLLe_evalHom_lastLetter (w : FreeSemigroup S) :
    GreenLLe (evalHom S w) (lastLetter w) := by
  have hsplit : toList w = (toList w).dropLast ++ [lastLetter w] :=
    (List.dropLast_append_getLast (toList_ne_nil w)).symm
  cases hdl : (toList w).dropLast with
  | nil =>
    have hw1 : w = FreeSemigroup.of (lastLetter w) := by
      apply toList_injective
      simpa [hdl] using hsplit
    rw [hw1, evalHom_of]
    exact greenLLe_refl _
  | cons a tl =>
    let p : FreeSemigroup S := ofList (a :: tl) (List.cons_ne_nil a tl)
    have hw_mul : w = p * FreeSemigroup.of (lastLetter w) := by
      apply toList_injective
      simpa [p, hdl] using hsplit
    have hlast : lastLetter (p * FreeSemigroup.of (lastLetter w)) = lastLetter w := by simp
    rw [hw_mul, map_mul, evalHom_of, hlast]
    exact greenLLe_mul_left (evalHom S p) (lastLetter w)

omit [PartialOrder S] in
private theorem evalHom_subprod_mem_closure {F : Set S} {m : ℕ}
    (bfin : Fin m → FreeSemigroup S)
    (hmem : ∀ t : Fin m, evalHom S (bfin t) ∈ Subsemigroup.closure F)
    (i j : ℕ) (hij : i ≤ j) (hjm : j < m) :
    evalHom S (subprod bfin i j hij hjm) ∈ Subsemigroup.closure F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simp only [Nat.add_zero, subprod_self]
    exact hmem ⟨i, hjm⟩
  | succ d ihd =>
    have h1 : i + (d + 1) = (i + d) + 1 := by omega
    rw [subprod_congr bfin rfl h1 hij (by omega) hjm (by omega),
      subprod_succ bfin i (i + d) (by omega) (by omega), map_mul]
    exact Subsemigroup.mul_mem _ (ihd (by omega) (by omega)) (hmem ⟨i + d + 1, by omega⟩)

omit [Semigroup S] [PartialOrder S] in
private theorem lastLetter_subprod_eq {m : ℕ} {a : S}
    (bfin : Fin m → FreeSemigroup S) (hlast : ∀ t : Fin m, lastLetter (bfin t) = a)
    (i j : ℕ) (hij : i ≤ j) (hjm : j < m) :
    lastLetter (subprod bfin i j hij hjm) = a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simp only [Nat.add_zero, subprod_self]
    exact hlast ⟨i, hjm⟩
  | succ d _ =>
    have h1 : i + (d + 1) = (i + d) + 1 := by omega
    rw [subprod_congr bfin rfl h1 hij (by omega) hjm (by omega),
      subprod_succ bfin i (i + d) (by omega) (by omega), lastLetter_mul]
    exact hlast ⟨i + d + 1, by omega⟩

omit [Semigroup S] [PartialOrder S] in
private theorem toList_subprod_extract {m : ℕ} (v : Cslib.ωSequence S) (idx : ℕ → ℕ)
    (hidx_strict : ∀ n, idx n < idx (n + 1)) (bfin : Fin m → FreeSemigroup S)
    (hbl : ∀ t : Fin m, toList (bfin t) = v.extract (idx t.val + 1) (idx (t.val + 1) + 1))
    (i j : ℕ) (hij : i ≤ j) (hjm : j < m) :
    toList (subprod bfin i j hij hjm) = v.extract (idx i + 1) (idx (j + 1) + 1) := by
  have hmono : ∀ x y : ℕ, x ≤ y → idx x ≤ idx y := by
    intro x y hxy
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxy
    clear hxy
    induction t with
    | zero => exact le_rfl
    | succ t iht => exact le_trans iht (le_of_lt (hidx_strict (x + t)))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simp only [Nat.add_zero, subprod_self]
    exact hbl ⟨i, hjm⟩
  | succ d ihd =>
    have h1 : i + (d + 1) = (i + d) + 1 := by omega
    rw [subprod_congr bfin rfl h1 hij (by omega) hjm (by omega),
      subprod_succ bfin i (i + d) (by omega) (by omega), toList_mul,
      ihd (by omega) (by omega), hbl ⟨i + d + 1, by omega⟩]
    change v.extract (idx i + 1) (idx (i + d + 1) + 1) ++
        v.extract (idx (i + d + 1) + 1) (idx (i + d + 2) + 1) =
      v.extract (idx i + 1) (idx (i + d + 2) + 1)
    have hle1 : idx i + 1 ≤ idx (i + d + 1) + 1 := by
      have := hmono i (i + d + 1) (by omega); omega
    have hle2 : idx (i + d + 1) + 1 ≤ idx (i + d + 2) + 1 := by
      have : idx (i + d + 1) < idx (i + d + 2) := hidx_strict (i + d + 1)
      omega
    apply List.ext_getElem
    · simp [Cslib.ωSequence.extract_eq_drop_take]; omega
    · intro t ht₁ ht₂
      have hlen1 : (v.extract (idx i + 1) (idx (i + d + 1) + 1)).length =
          idx (i + d + 1) - idx i := by simp [Cslib.ωSequence.extract_eq_drop_take]
      have hgetR : (v.extract (idx i + 1) (idx (i + d + 2) + 1))[t]'ht₂ =
          v (idx i + 1 + t) := by
        have hq : (v.extract (idx i + 1) (idx (i + d + 2) + 1))[t]? =
            some (v (idx i + 1 + t)) := by
          simp only [Cslib.ωSequence.extract_eq_drop_take]
          have ht' : t < idx (i + d + 2) + 1 - (idx i + 1) := by
            simpa [Cslib.ωSequence.extract_eq_drop_take] using ht₂
          rw [Cslib.ωSequence.getElem?_take (k := t) ht']
          change some (v (t + (idx i + 1))) = some (v (idx i + 1 + t))
          rw [Nat.add_comm]
        rw [List.getElem?_eq_getElem ht₂, Option.some.injEq] at hq
        exact hq
      rw [hgetR]
      by_cases hlt : t < idx (i + d + 1) - idx i
      · rw [List.getElem_append_left (by omega)]
        have hq : (v.extract (idx i + 1) (idx (i + d + 1) + 1))[t]? =
            some (v (idx i + 1 + t)) := by
          simp only [Cslib.ωSequence.extract_eq_drop_take]
          rw [Cslib.ωSequence.getElem?_take (k := t) (by omega)]
          change some (v (t + (idx i + 1))) = some (v (idx i + 1 + t))
          rw [Nat.add_comm]
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hq
        exact hq
      · rw [List.getElem_append_right (by omega)]
        have hq : (v.extract (idx (i + d + 1) + 1) (idx (i + d + 2) + 1))[
            t - (v.extract (idx i + 1) (idx (i + d + 1) + 1)).length]? =
            some (v (idx i + 1 + t)) := by
          rw [hlen1]
          simp only [Cslib.ωSequence.extract_eq_drop_take]
          have ht' : t - (idx (i + d + 1) - idx i) <
              idx (i + d + 2) + 1 - (idx (i + d + 1) + 1) := by
            simp only [Cslib.ωSequence.extract_eq_drop_take,
              Cslib.ωSequence.length_take] at ht₂
            omega
          rw [Cslib.ωSequence.getElem?_take (k := t - (idx (i + d + 1) - idx i)) ht']
          change some (v ((t - (idx (i + d + 1) - idx i)) + (idx (i + d + 1) + 1))) = _
          congr 2
          omega
        rw [List.getElem?_eq_getElem (by
          rw [hlen1]
          simp only [Cslib.ωSequence.extract_eq_drop_take, Cslib.ωSequence.length_take] at ht₂ ⊢
          omega), Option.some.injEq] at hq
        exact hq

/-- **Theorem `th:polstar`** (`main.tex:937-956`): Every finite ordered semigroup satisfying
condition `(polstar)` is congenial. -/
theorem isCongenial_of_satisfiesPolstar [MulLeftMono S] [MulRightMono S] [Finite S]
    (hpol : SatisfiesPolstar S) : IsCongenial S := by
  classical
  have : Fintype S := Fintype.ofFinite S
  rw [isCongenial_iff_eval, wellQuasiOrdered_leSigma_iff_isUnavoidable_twoSidedLang,
    isUnavoidable_iff]
  intro v
  let F : Set S := { s : S | ∀ N : ℕ, ∃ k ≥ N, v k = s }
  have hF_ne : F.Nonempty := by
    have hv_univ : ∃ᶠ k in Filter.atTop, v k ∈ (Set.univ : Set S) :=
      Filter.Frequently.of_forall fun _ ↦ Set.mem_univ _
    obtain ⟨s, _, hs⟩ := (Cslib.ωSequence.frequently_in_finite_type).mp hv_univ
    refine ⟨s, fun N ↦ ?_⟩
    rw [Filter.frequently_atTop] at hs
    exact hs N
  have hN0_ex : ∃ N₀ : ℕ, ∀ k ≥ N₀, v k ∈ F := by
    have hnotF : ∀ s : S, s ∉ F → ∃ N : ℕ, ∀ k ≥ N, v k ≠ s := by
      intro s hs
      simp only [F, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hs
      exact hs
    let bound : S → ℕ := fun s ↦
      if h : s ∉ F then Classical.choose (hnotF s h) else 0
    refine ⟨Finset.univ.sup bound, fun k hk ↦ ?_⟩
    by_contra hvk
    have hle_sup : bound (v k) ≤ Finset.univ.sup bound :=
      Finset.le_sup (f := bound) (Finset.mem_univ (v k))
    have hspec := Classical.choose_spec (hnotF (v k) hvk)
    have hbd : bound (v k) = Classical.choose (hnotF (v k) hvk) :=
      dite_eq_left_of_eq_true (eq_true hvk)
    exact hspec k (by omega) rfl
  obtain ⟨N₀, hN0⟩ := hN0_ex
  obtain ⟨a, haF, ha_pol⟩ := hpol F hF_ne
  let nextIdx : ℕ → ℕ := fun m ↦ Classical.choose (haF (m + 1))
  have hnext_ge : ∀ m, m + 1 ≤ nextIdx m := fun m ↦ (Classical.choose_spec (haF (m + 1))).1
  have hnext_eq : ∀ m, v (nextIdx m) = a := fun m ↦ (Classical.choose_spec (haF (m + 1))).2
  let idx : ℕ → ℕ := fun n ↦ Nat.rec (Classical.choose (haF N₀)) (fun _ prev ↦ nextIdx prev) n
  have hidx_ge_N0 : ∀ n, N₀ ≤ idx n := by
    intro n
    induction n with
    | zero => exact (Classical.choose_spec (haF N₀)).1
    | succ n ih =>
      change N₀ ≤ nextIdx (idx n)
      have := hnext_ge (idx n)
      omega
  have hidx_strict : ∀ n, idx n < idx (n + 1) := fun n ↦ by
    change idx n < nextIdx (idx n)
    have := hnext_ge (idx n)
    omega
  have hidx_eq : ∀ n, v (idx n) = a := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (haF N₀)).2
    | succ n => exact hnext_eq (idx n)
  obtain ⟨m, hm_pos, hfolk⟩ := exists_idempotent_subprod S
  let block : ℕ → FreeSemigroup S := fun n ↦
    ofList (v.extract (idx n + 1) (idx (n + 1) + 1)) (by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [Cslib.ωSequence.extract_eq_drop_take, Cslib.ωSequence.length_take,
        List.length_nil] at hlen
      have := hidx_strict n
      omega)
  have hblock_mem : ∀ n, evalHom S (block n) ∈ Subsemigroup.closure F := by
    intro n
    apply evalHom_mem_closure_of_forall
    intro s hs
    simp only [block, toList_ofList] at hs
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hs
    have hlt : t < idx (n + 1) - idx n := by
      simp only [Cslib.ωSequence.extract_eq_drop_take, Cslib.ωSequence.length_take] at ht; omega
    have hget : (v.extract (idx n + 1) (idx (n + 1) + 1))[t]'ht = v (idx n + 1 + t) := by
      have hq : (v.extract (idx n + 1) (idx (n + 1) + 1))[t]? = some (v (idx n + 1 + t)) := by
        simp only [Cslib.ωSequence.extract_eq_drop_take]
        have hsub : idx (n + 1) + 1 - (idx n + 1) = idx (n + 1) - idx n := by omega
        rw [hsub, Cslib.ωSequence.getElem?_take (k := t) hlt]
        change some (v (t + (idx n + 1))) = some (v (idx n + 1 + t))
        rw [Nat.add_comm]
      rw [List.getElem?_eq_getElem ht, Option.some.injEq] at hq
      exact hq
    rw [hget]
    exact hN0 _ (by have := hidx_ge_N0 n; omega)
  have hblock_last : ∀ n, lastLetter (block n) = a := by
    intro n
    simp only [lastLetter_eq_getLast, List.getLast_eq_getElem]
    have hlen : (toList (block n)).length = idx (n + 1) - idx n := by
      simp only [block, toList_ofList, Cslib.ωSequence.extract_eq_drop_take,
        Cslib.ωSequence.length_take]
      have := hidx_strict n; omega
    have hpos : 0 < idx (n + 1) - idx n := by have := hidx_strict n; omega
    have hq : (v.extract (idx n + 1) (idx (n + 1) + 1))[idx (n + 1) - idx n - 1]? =
        some (v (idx (n + 1))) := by
      simp only [Cslib.ωSequence.extract_eq_drop_take]
      have hsub : idx (n + 1) + 1 - (idx n + 1) = idx (n + 1) - idx n := by omega
      rw [hsub, Cslib.ωSequence.getElem?_take (k := idx (n + 1) - idx n - 1) (by omega)]
      change some (v ((idx (n + 1) - idx n - 1) + (idx n + 1))) = some (v (idx (n + 1)))
      congr 2
      have := hidx_strict n; omega
    have htl : toList (block n) = v.extract (idx n + 1) (idx (n + 1) + 1) := toList_ofList _ _
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, hlen, htl, hq, hidx_eq (n + 1)]
  let bfin : Fin m → FreeSemigroup S := fun t ↦ block t.val
  obtain ⟨i, j, hij, hjm, hidem⟩ := hfolk (fun t : Fin m ↦ evalHom S (bfin t))
  let W_mid : FreeSemigroup S := subprod bfin i j hij hjm
  have he_eq : evalHom S W_mid = subprod (fun t : Fin m ↦ evalHom S (bfin t)) i j hij hjm :=
    map_subprod (evalHom S) bfin i j hij hjm
  have he_idem : IsIdempotentElem (evalHom S W_mid) := he_eq ▸ hidem
  have he_clos : evalHom S W_mid ∈ Subsemigroup.closure F :=
    evalHom_subprod_mem_closure bfin (fun t ↦ hblock_mem t.val) i j hij hjm
  have he_last : lastLetter W_mid = a :=
    lastLetter_subprod_eq bfin (fun t ↦ hblock_last t.val) i j hij hjm
  have he_L : GreenLLe (evalHom S W_mid) a := he_last ▸ greenLLe_evalHom_lastLetter W_mid
  have hale : a ≤ a * evalHom S W_mid := ha_pol (evalHom S W_mid) he_clos he_idem he_L
  let W : FreeSemigroup S := FreeSemigroup.of a * W_mid
  have hW_mid_extract : toList W_mid = v.extract (idx i + 1) (idx (j + 1) + 1) :=
    toList_subprod_extract v idx hidx_strict bfin (fun t ↦ toList_ofList _ _) i j hij hjm
  have hW_extract : v.extract (idx i) (idx i + (toList W).length) = toList W := by
    have hW_len : (toList W).length = idx (j + 1) + 1 - idx i := by
      simp only [W, toList_mul, toList_of, List.length_append, List.length_singleton,
        hW_mid_extract, Cslib.ωSequence.extract_eq_drop_take, Cslib.ωSequence.length_take]
      have hmono : ∀ a b : ℕ, a ≤ b → idx a ≤ idx b := by
        intro x y hxy
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxy
        clear hxy
        induction t with
        | zero => exact le_rfl
        | succ t iht => exact le_trans iht (le_of_lt (hidx_strict (x + t)))
      have : idx i < idx (j + 1) := lt_of_le_of_lt (hmono i j hij) (hidx_strict j)
      omega
    rw [hW_len]
    apply List.ext_getElem
    · simp only [Cslib.ωSequence.extract_eq_drop_take, Cslib.ωSequence.length_take, hW_len]
      omega
    · intro t ht₁ ht₂
      have ht' : t < idx (j + 1) + 1 - idx i := by
        simp only [Cslib.ωSequence.extract_eq_drop_take, Cslib.ωSequence.length_take] at ht₁; omega
      have hgetL : (v.extract (idx i) (idx i + (idx (j + 1) + 1 - idx i)))[t]'ht₁ =
          v (idx i + t) := by
        have hq : (v.extract (idx i) (idx i + (idx (j + 1) + 1 - idx i)))[t]? =
            some (v (idx i + t)) := by
          simp only [Cslib.ωSequence.extract_eq_drop_take, Nat.add_sub_cancel_left]
          rw [Cslib.ωSequence.getElem?_take (k := t) ht']
          change some (v (t + idx i)) = some (v (idx i + t))
          rw [Nat.add_comm]
        rw [List.getElem?_eq_getElem ht₁, Option.some.injEq] at hq
        exact hq
      rw [hgetL]
      have hW_eq : toList W = a :: v.extract (idx i + 1) (idx (j + 1) + 1) := by
        simp [W, hW_mid_extract]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem ht₂, hW_eq]
      cases t with
      | zero =>
        simp [hidx_eq i]
      | succ t =>
        simp only [List.getElem?_cons_succ, Cslib.ωSequence.extract_eq_drop_take]
        rw [Cslib.ωSequence.getElem?_take (k := t) (by omega)]
        change some (v (idx i + (t + 1))) = some (v (t + (idx i + 1)))
        congr 2
        omega
  refine ⟨toList W, ?_, (isFactorOfOmega_iff _ _).mpr ⟨idx i, hW_extract⟩⟩
  rw [mem_twoSidedLang_iff]
  refine ⟨W, ?_, rfl, ?_, ?_⟩
  · simp only [W, FreeSemigroup.length_mul, FreeSemigroup.length_of]
    have : 1 ≤ W_mid.length := Nat.succ_le_succ (Nat.zero_le _)
    omega
  · simp [W, he_last]
  · simp only [W, firstLetter_mul, firstLetter_of, map_mul, evalHom_of]
    exact hale

/-- **Proposition `prop:silnejis-nez-1`** (`main.tex:435-446`): Every finite ordered semigroup
satisfying `x ≤ x * (y * x)^ω` for all `x, y ∈ S` is congenial. -/
theorem isCongenial_of_le_mul_omegaPow [MulLeftMono S] [MulRightMono S] [Finite S]
    (h : ∀ x y : S, x ≤ x * omegaPow (y * x)) : IsCongenial S := by
  apply isCongenial_of_satisfiesPolstar
  rintro F ⟨s, hs⟩
  refine ⟨s, hs, fun e _ he hL ↦ ?_⟩
  obtain ⟨y, hy⟩ := (greenLLe_iff e s).mp hL
  cases y using WithOne.recOneCoe with
  | one =>
    simp only [one_mul, WithOne.coe_inj] at hy
    rw [hy, he.eq]
  | coe t =>
    simp only [← WithOne.coe_mul, WithOne.coe_inj] at hy
    have h1 := h s t
    rw [hy, omegaPow_eq_self_of_isIdempotentElem he] at h1
    exact h1

end PolstarAndSufficient

/-- A semigroup is a *chain of simple semigroups* (`main.tex:959-968`) if for all `s, t ∈ S`,
`s * t` is `J`-equivalent to either `s` or `t` (equivalently, `S` is a semilattice of simple
semigroups whose semilattice is a chain). -/
def IsChainOfSimple (S : Type*) [Semigroup S] : Prop :=
  ∀ s t : S, GreenJ (s * t) s ∨ GreenJ (s * t) t

/-- Characterization of `IsChainOfSimple`. -/
theorem isChainOfSimple_iff (S : Type*) [Semigroup S] :
    IsChainOfSimple S ↔ ∀ s t : S, GreenJ (s * t) s ∨ GreenJ (s * t) t := by rfl

section PolstarAndSufficient

variable {S : Type u} [Semigroup S] [PartialOrder S]

/-- Equivalence from Appendix (`main.tex:959-968`): a finite semigroup ordered by equality
satisfies condition `(polstar)` if and only if it is a chain of simple semigroups. -/
theorem satisfiesPolstar_iff_isChainOfSimple_of_eq_order [Finite S]
    (heq : ∀ x y : S, x ≤ y → x = y) :
    SatisfiesPolstar S ↔ IsChainOfSimple S := by
  classical
  have : Fintype S := Fintype.ofFinite S
  constructor
  · intro hpol t t'
    obtain ⟨s, hs, hs_pol⟩ := hpol {t, t'} ⟨t, Set.mem_insert t {t'}⟩
    rcases hs with hst | hst'
    · rw [hst] at hs_pol
      left
      have he_mem : omegaPow (t' * t) ∈ Subsemigroup.closure ({t, t'} : Set S) := by
        obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow (t' * t)
        rw [← hk]
        have hpair : t' * t ∈ Subsemigroup.closure ({t, t'} : Set S) :=
          Subsemigroup.mul_mem _
            (Subsemigroup.subset_closure (Or.inr rfl))
            (Subsemigroup.subset_closure (Or.inl rfl))
        have hpow : ∀ m : ℕ, powSucc (t' * t) m ∈ Subsemigroup.closure ({t, t'} : Set S) := by
          intro m
          induction m with
          | zero => exact hpair
          | succ m ihm => exact Subsemigroup.mul_mem _ ihm hpair
        exact hpow (k.val - 1)
      have he_L : GreenLLe (omegaPow (t' * t)) t := by
        obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow (t' * t)
        rw [← hk, powPNat_eq_powSucc]
        cases h : k.val - 1 with
        | zero => exact greenLLe_mul_left t' t
        | succ m =>
          rw [powSucc_succ, ← mul_assoc]
          exact greenLLe_mul_left _ t
      have hle := hs_pol (omegaPow (t' * t)) he_mem (omegaPow_isIdempotentElem _) he_L
      have hteq : t = t * omegaPow (t' * t) := heq _ _ hle
      rw [greenJ_iff]
      refine ⟨greenJLe_mul_right t t', ?_⟩
      rw [← mul_omegaPow_assoc] at hteq
      obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow (t * t')
      rw [← hk] at hteq
      rw [greenJLe_iff]
      cases h : k.val - 1 with
      | zero =>
        rw [powPNat_eq_powSucc, h, powSucc_zero] at hteq
        exact ⟨1, (t : WithOne S), by simp [← WithOne.coe_mul, ← hteq]⟩
      | succ m =>
        rw [powPNat_eq_powSucc, h, powSucc_succ_left] at hteq
        exact ⟨1, (powSucc (t * t') m * t : S), by
          simp [← WithOne.coe_mul, ← mul_assoc, ← hteq]⟩
    · have hst : s = t' := hst'
      rw [hst] at hs_pol
      right
      have he_mem : omegaPow (t * t') ∈ Subsemigroup.closure ({t, t'} : Set S) := by
        obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow (t * t')
        rw [← hk]
        have hpair : t * t' ∈ Subsemigroup.closure ({t, t'} : Set S) :=
          Subsemigroup.mul_mem _
            (Subsemigroup.subset_closure (Or.inl rfl))
            (Subsemigroup.subset_closure (Or.inr rfl))
        have hpow : ∀ m : ℕ, powSucc (t * t') m ∈ Subsemigroup.closure ({t, t'} : Set S) := by
          intro m
          induction m with
          | zero => exact hpair
          | succ m ihm => exact Subsemigroup.mul_mem _ ihm hpair
        exact hpow (k.val - 1)
      have he_L : GreenLLe (omegaPow (t * t')) t' := by
        obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow (t * t')
        rw [← hk, powPNat_eq_powSucc]
        cases h : k.val - 1 with
        | zero => exact greenLLe_mul_left t t'
        | succ m =>
          rw [powSucc_succ, ← mul_assoc]
          exact greenLLe_mul_left _ t'
      have hle := hs_pol (omegaPow (t * t')) he_mem (omegaPow_isIdempotentElem _) he_L
      have hteq : t' = t' * omegaPow (t * t') := heq _ _ hle
      rw [greenJ_iff]
      refine ⟨greenJLe_mul_left t t', ?_⟩
      obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow (t * t')
      rw [← hk] at hteq
      rw [greenJLe_iff]
      cases h : k.val - 1 with
      | zero =>
        rw [powPNat_eq_powSucc, h, powSucc_zero] at hteq
        exact ⟨(t' : WithOne S), 1, by simp [← WithOne.coe_mul, ← hteq]⟩
      | succ m =>
        rw [powPNat_eq_powSucc, h, powSucc_succ_left] at hteq
        refine ⟨(t' : WithOne S), (powSucc (t * t') m : S), ?_⟩
        rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj]
        simp only [← mul_assoc] at hteq ⊢
        exact hteq.symm
  · intro hchain F hF_ne
    have hJ_total : ∀ x y : S, GreenJLe x y ∨ GreenJLe y x := by
      intro x y
      rcases hchain x y with h1 | h2
      · exact Or.inl (greenJLe_trans ((greenJ_iff _ _).mp h1).2 (greenJLe_mul_left x y))
      · exact Or.inr (greenJLe_trans ((greenJ_iff _ _).mp h2).2 (greenJLe_mul_right x y))
    let Ffin : Finset S := Finset.univ.filter (· ∈ F)
    have hFfin_ne : Ffin.Nonempty := by
      obtain ⟨x, hx⟩ := hF_ne
      exact ⟨x, by simp [Ffin, hx]⟩
    let cardJ : S → ℕ := fun x ↦ (Finset.univ.filter fun t : S ↦ GreenJLe t x).card
    obtain ⟨s, hs_fin, hs_min⟩ := Finset.exists_min_image Ffin cardJ hFfin_ne
    have hsF : s ∈ F := by simpa [Ffin] using hs_fin
    have hs_le_all : ∀ x ∈ F, GreenJLe s x := by
      intro x hx
      rcases hJ_total s x with h1 | h2
      · exact h1
      · have hsub : Finset.univ.filter (fun t : S ↦ GreenJLe t x) ⊆
            Finset.univ.filter (fun t : S ↦ GreenJLe t s) := by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact greenJLe_trans ht h2
        have hcard_le : cardJ s ≤ cardJ x := hs_min x (by simp [Ffin, hx])
        have hfin_eq : Finset.univ.filter (fun t : S ↦ GreenJLe t x) =
            Finset.univ.filter (fun t : S ↦ GreenJLe t s) :=
          Finset.eq_of_subset_of_card_le hsub hcard_le
        have hs_in : s ∈ Finset.univ.filter (fun t : S ↦ GreenJLe t s) := by
          simp [greenJLe_refl]
        rw [← hfin_eq] at hs_in
        simpa using hs_in
    have hs_le_clos : ∀ u ∈ Subsemigroup.closure F, GreenJLe s u := by
      intro u hu
      induction hu using Subsemigroup.closure_induction with
      | mem x hx => exact hs_le_all x hx
      | mul x y _ _ ihx ihy =>
        rcases hchain x y with h1 | h2
        · exact greenJLe_trans ihx ((greenJ_iff _ _).mp h1).2
        · exact greenJLe_trans ihy ((greenJ_iff _ _).mp h2).2
    refine ⟨s, hsF, fun e he_clos he_idem he_L ↦ ?_⟩
    have hJs : GreenJLe s e := hs_le_clos e he_clos
    have hsL : GreenLLe s e := greenLLe_of_greenJLe_of_greenLLe he_L hJs
    rw [mul_idempotent_of_greenLLe he_idem hsL]

end PolstarAndSufficient

/-! ### Appendix: `0`-Simple Semigroups (`prop:nulajed`) and Inverse Semigroups (`prop:inverse`) -/

section ZeroSimpleAndInverse

/-- A semigroup with zero `S` is `0`-simple (`main.tex:876-877`) if it is nontrivial and its
only two-sided ideals are `{0}` and `S`. -/
def IsZeroSimple (S : Type*) [SemigroupWithZero S] : Prop :=
  Nontrivial S ∧ ∀ I : Set S, IsSemigroupIdeal I → I = {0} ∨ I = Set.univ

/-- Characterization of `IsZeroSimple`. -/
theorem isZeroSimple_iff (S : Type*) [SemigroupWithZero S] :
    IsZeroSimple S ↔ Nontrivial S ∧ ∀ I : Set S, IsSemigroupIdeal I → I = {0} ∨ I = Set.univ := by
  rfl

/-- The class `0-CS^-` (`main.tex:878-881`): finite `0`-simple ordered semigroups where `0` is
the top element covering the antichain of all nonzero elements. -/
def IsZeroSimpleTopOrder (S : Type*) [SemigroupWithZero S] [PartialOrder S] : Prop :=
  IsZeroSimple S ∧ (∀ x : S, x ≤ 0) ∧ (∀ x y : S, x ≤ y → x = y ∨ y = 0)

/-- Characterization of `IsZeroSimpleTopOrder`. -/
theorem isZeroSimpleTopOrder_iff (S : Type*) [SemigroupWithZero S] [PartialOrder S] :
    IsZeroSimpleTopOrder S ↔
      IsZeroSimple S ∧ (∀ x : S, x ≤ 0) ∧ (∀ x y : S, x ≤ y → x = y ∨ y = 0) := by rfl

/-- **Proposition `prop:nulajed`** (`main.tex:883-895`): Every finite ordered semigroup in
`0-CS^-` is congenial. -/
theorem isCongenial_of_zeroSimpleTopOrder {S : Type u} [SemigroupWithZero S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] [Finite S] (hS : IsZeroSimpleTopOrder S) :
    IsCongenial S := by
  obtain ⟨⟨_, hIdeals⟩, htop, _⟩ := hS
  apply isCongenial_of_le_mul_omegaPow
  intro x y
  by_cases h0 : x * omegaPow (y * x) = 0
  · rw [h0]; exact htop x
  · set e := omegaPow (y * x)
    have he_idem : IsIdempotentElem e := omegaPow_isIdempotentElem (y * x)
    have he_ne0 : e ≠ 0 := fun h ↦ h0 (by simp [e, h])
    have hgreenJLe_all : ∀ u : S, u ≠ 0 → ∀ t : S, GreenJLe t u := by
      intro u hu t
      let I : Set S := { w : S | GreenJLe w u }
      have hI : IsSemigroupIdeal I := by
        rw [isSemigroupIdeal_iff]
        refine ⟨⟨u, greenJLe_refl u⟩, ?_, ?_⟩
        · intro w hw s
          exact greenJLe_trans (greenJLe_mul_right w s) hw
        · intro w hw s
          exact greenJLe_trans (greenJLe_mul_left s w) hw
      rcases hIdeals I hI with hzero | huniv
      · exfalso
        have hum : u ∈ I := greenJLe_refl u
        rw [hzero, Set.mem_singleton_iff] at hum
        exact hu hum
      · have htm : t ∈ I := by rw [huniv]; exact Set.mem_univ t
        exact htm
    have he_zx : ∃ z : S, z * x = e := by
      obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow (y * x)
      change ∃ z : S, z * x = omegaPow (y * x)
      rw [← hk, powPNat_eq_powSucc]
      cases h : k.val - 1 with
      | zero => exact ⟨y, rfl⟩
      | succ m =>
        rw [powSucc_succ, ← mul_assoc]
        exact ⟨powSucc (y * x) m * y, rfl⟩
    obtain ⟨z, hzx⟩ := he_zx
    have hJxe : GreenJLe x e := hgreenJLe_all e he_ne0 x
    obtain ⟨a, b, hab⟩ := (greenJLe_iff x e).mp hJxe
    have ha'_ex : ∃ a' : S, (a' : WithOne S) = a * (e : WithOne S) := by
      cases a using WithOne.recOneCoe with
      | one => exact ⟨e, by simp⟩
      | coe a₀ => exact ⟨a₀ * e, (WithOne.coe_mul a₀ e).symm⟩
    have hd_ex : ∃ d : S, (d : WithOne S) = (e : WithOne S) * b := by
      cases b using WithOne.recOneCoe with
      | one => exact ⟨e, by simp⟩
      | coe b₀ => exact ⟨e * b₀, (WithOne.coe_mul e b₀).symm⟩
    obtain ⟨a', ha'⟩ := ha'_ex
    obtain ⟨d, hd⟩ := hd_ex
    have hx_eq : a' * d = x := by
      apply WithOne.coe_injective
      calc
        ((a' * d : S) : WithOne S) = (a * (e : WithOne S)) * ((e : WithOne S) * b) := by
          rw [WithOne.coe_mul, ha', hd]
        _ = a * ((e * e : S) : WithOne S) * b := by rw [WithOne.coe_mul]; simp only [mul_assoc]
        _ = a * (e : WithOne S) * b := by rw [he_idem.eq]
        _ = (x : WithOne S) := hab
    have hed : e * d = d := by
      apply WithOne.coe_injective
      calc
        ((e * d : S) : WithOne S) = (e : WithOne S) * ((e : WithOne S) * b) := by
          rw [WithOne.coe_mul, hd]
        _ = ((e * e : S) : WithOne S) * b := by rw [← mul_assoc, WithOne.coe_mul]
        _ = (e : WithOne S) * b := by rw [he_idem.eq]
        _ = (d : WithOne S) := hd.symm
    let c : S := z * a'
    have hcd : c * d = e := by
      calc
        c * d = z * (a' * d) := mul_assoc z a' d
        _ = z * x := by rw [hx_eq]
        _ = e := hzx
    have hce : c * e = c := by
      apply WithOne.coe_injective
      calc
        ((c * e : S) : WithOne S) = (z : WithOne S) * (a * (e : WithOne S)) * (e : WithOne S) := by
          simp only [c, WithOne.coe_mul, ha']
        _ = (z : WithOne S) * (a * ((e * e : S) : WithOne S)) := by
          rw [WithOne.coe_mul]; simp only [mul_assoc]
        _ = (z : WithOne S) * (a * (e : WithOne S)) := by rw [he_idem.eq]
        _ = (c : WithOne S) := by simp only [c, WithOne.coe_mul, ha']
    let m : S := d * c
    have hcmd : ∀ k : ℕ, c * powSucc m k * d = e := by
      intro k
      induction k with
      | zero =>
        calc
          c * (d * c) * d = (c * d) * (c * d) := by simp only [mul_assoc]
          _ = e * e := by rw [hcd]
          _ = e := he_idem.eq
      | succ k ih =>
        calc
          c * (powSucc m k * (d * c)) * d = (c * powSucc m k * d) * (c * d) := by
            simp only [mul_assoc]
          _ = e * e := by rw [ih, hcd]
          _ = e := he_idem.eq
    set f := omegaPow m
    have hf_def : f = omegaPow m := rfl
    have hf_idem : IsIdempotentElem f := omegaPow_isIdempotentElem m
    have hcfd : c * f * d = e := by
      obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow m
      rw [hf_def, ← hk, powPNat_eq_powSucc]
      exact hcmd (k.val - 1)
    have hf_ne0 : f ≠ 0 := by
      intro hf0
      rw [hf0, mul_zero, zero_mul] at hcfd
      exact he_ne0 hcfd.symm
    have hef : e * f = f := by
      obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow m
      rw [hf_def, ← hk, powPNat_eq_powSucc]
      cases h : k.val - 1 with
      | zero => simp [m, ← mul_assoc, hed]
      | succ r => rw [powSucc_succ_left]; simp [m, ← mul_assoc, hed]
    have hfe : f * e = f := by
      obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow m
      rw [hf_def, ← hk, powPNat_eq_powSucc]
      cases h : k.val - 1 with
      | zero => simp [m, mul_assoc, hce]
      | succ r => rw [powSucc_succ]; simp [m, mul_assoc, hce]
    have hRfe : GreenRLe f e :=
      (greenRLe_iff f e).mpr ⟨(f : WithOne S), by rw [← WithOne.coe_mul, hef]⟩
    have hJef : GreenJLe e f := hgreenJLe_all f hf_ne0 e
    obtain ⟨r, hr⟩ := (greenRLe_iff e f).mp (greenRLe_of_greenJLe_of_greenRLe hRfe hJef)
    have hfe_eq_e : f * e = e := by
      apply WithOne.coe_injective
      calc
        ((f * e : S) : WithOne S) = (f : WithOne S) * ((f : WithOne S) * r) := by
          rw [WithOne.coe_mul, hr]
        _ = ((f * f : S) : WithOne S) * r := by rw [← mul_assoc, WithOne.coe_mul]
        _ = (f : WithOne S) * r := by rw [hf_idem.eq]
        _ = (e : WithOne S) := hr
    have hf_eq_e : f = e := hfe.symm.trans hfe_eq_e
    have hde : d * e = d := by
      obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow m
      calc
        d * e = d * powPNat e k := by rw [powPNat_eq_of_isIdempotentElem he_idem]
        _ = d * powPNat (c * d) k := by rw [hcd]
        _ = powPNat (d * c) k * d := (powSucc_mul_comm d c (k.val - 1)).symm
        _ = f * d := by rw [hk]
        _ = e * d := by rw [hf_eq_e]
        _ = d := hed
    have hxe : x * e = x := by
      calc
        x * e = (a' * d) * e := by rw [hx_eq]
        _ = a' * (d * e) := mul_assoc a' d e
        _ = a' * d := by rw [hde]
        _ = x := hx_eq
    rw [hxe]

/-- An *inverse semigroup* (`main.tex:897-916`): a semigroup in which every element `x` has a
unique inverse `inv x` satisfying `x * inv x * x = x` and `inv x * x * inv x = inv x`. -/
class InverseSemigroup (S : Type*) extends Semigroup S where
  /-- The unique semigroup inverse `x⁻¹`. -/
  inv : S → S
  /-- Defining identity `x * x⁻¹ * x = x`. -/
  mul_inv_mul (x : S) : x * inv x * x = x
  /-- Defining identity `x⁻¹ * x * x⁻¹ = x⁻¹`. -/
  inv_mul_inv (x : S) : inv x * x * inv x = inv x
  /-- Uniqueness of the inverse. -/
  inv_unique {x y : S} : x * y * x = x → y * x * y = y → y = inv x

/-- Type wrapper equipping an inverse semigroup `S` with its *anti-natural* partial order
(`main.tex:908`): `x ≤ y ↔ ∃ e, e^2 = e ∧ y = e * x` (dual to the natural order). -/
@[expose] def AntiNatural (S : Type*) := S

/-- Map from `S` into `AntiNatural S`. -/
@[expose] def toAntiNatural {S : Type*} (x : S) : AntiNatural S := x

/-- Map from `AntiNatural S` back to `S`. -/
@[expose] def ofAntiNatural {S : Type*} (x : AntiNatural S) : S := x

instance instSemigroupAntiNatural {S : Type*} [Semigroup S] : Semigroup (AntiNatural S) :=
  ‹Semigroup S›

instance instFiniteAntiNatural {S : Type*} [Finite S] : Finite (AntiNatural S) :=
  ‹Finite S›

section InverseSemigroupAPI

variable {S : Type*} [InverseSemigroup S]

/-- Semigroup inversion is an involution. -/
theorem inv_inv (x : S) : InverseSemigroup.inv (InverseSemigroup.inv x) = x :=
  (InverseSemigroup.inv_unique (InverseSemigroup.inv_mul_inv x)
    (InverseSemigroup.mul_inv_mul x)).symm

/-- Every idempotent in an inverse semigroup is its own inverse. -/
theorem inv_eq_self_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) :
    InverseSemigroup.inv e = e :=
  (InverseSemigroup.inv_unique (by rw [he.eq, he.eq]) (by rw [he.eq, he.eq])).symm

/-- `x * x⁻¹` is idempotent. -/
theorem isIdempotentElem_mul_inv (x : S) :
    IsIdempotentElem (x * InverseSemigroup.inv x) := by
  rw [IsIdempotentElem]
  calc
    x * InverseSemigroup.inv x * (x * InverseSemigroup.inv x)
        = (x * InverseSemigroup.inv x * x) * InverseSemigroup.inv x := by simp only [mul_assoc]
    _ = x * InverseSemigroup.inv x := by rw [InverseSemigroup.mul_inv_mul]

/-- `x⁻¹ * x` is idempotent. -/
theorem isIdempotentElem_inv_mul (x : S) :
    IsIdempotentElem (InverseSemigroup.inv x * x) := by
  rw [IsIdempotentElem]
  calc
    InverseSemigroup.inv x * x * (InverseSemigroup.inv x * x)
        = (InverseSemigroup.inv x * x * InverseSemigroup.inv x) * x := by simp only [mul_assoc]
    _ = InverseSemigroup.inv x * x := by rw [InverseSemigroup.inv_mul_inv]

/-- Idempotents commute in any inverse semigroup. -/
theorem idem_comm {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    e * f = f * e := by
  have hprod_idem : ∀ a b : S, IsIdempotentElem a → IsIdempotentElem b →
      IsIdempotentElem (a * b) := by
    intro a b ha hb
    set z := InverseSemigroup.inv (a * b)
    have hz1 : a * b * z * (a * b) = a * b := InverseSemigroup.mul_inv_mul (a * b)
    have hz2 : z * (a * b) * z = z := InverseSemigroup.inv_mul_inv (a * b)
    have hbza_eq : b * z * a = z := by
      apply InverseSemigroup.inv_unique
      · calc
          a * b * (b * z * a) * (a * b)
              = a * (b * b) * z * (a * a) * b := by simp only [mul_assoc]
          _ = a * b * z * a * b := by rw [ha.eq, hb.eq]
          _ = a * b * z * (a * b) := by simp only [mul_assoc]
          _ = a * b := hz1
      · calc
          b * z * a * (a * b) * (b * z * a)
              = b * z * (a * a) * (b * b) * z * a := by simp only [mul_assoc]
          _ = b * (z * (a * b) * z) * a := by rw [ha.eq, hb.eq]; simp only [mul_assoc]
          _ = b * z * a := by rw [hz2]
    have hz_idem : IsIdempotentElem z := by
      rw [IsIdempotentElem]
      calc
        z * z = (b * z * a) * (b * z * a) := by rw [hbza_eq]
        _ = b * (z * (a * b) * z) * a := by simp only [mul_assoc]
        _ = b * z * a := by rw [hz2]
        _ = z := hbza_eq
    have hab_eq_z : a * b = z := by
      have h1 : InverseSemigroup.inv z = z := inv_eq_self_of_isIdempotentElem hz_idem
      have h2 : a * b = InverseSemigroup.inv z := InverseSemigroup.inv_unique hz2 hz1
      exact h2.trans h1
    rwa [hab_eq_z]
  have hef_idem : IsIdempotentElem (e * f) := hprod_idem e f he hf
  have hfe_idem : IsIdempotentElem (f * e) := hprod_idem f e hf he
  have h1 : f * e = InverseSemigroup.inv (e * f) := by
    apply InverseSemigroup.inv_unique
    · calc
        e * f * (f * e) * (e * f) = e * (f * f) * (e * e) * f := by simp only [mul_assoc]
        _ = (e * f) * (e * f) := by rw [he.eq, hf.eq]; simp only [mul_assoc]
        _ = e * f := hef_idem.eq
    · calc
        f * e * (e * f) * (f * e) = f * (e * e) * (f * f) * e := by simp only [mul_assoc]
        _ = (f * e) * (f * e) := by rw [he.eq, hf.eq]; simp only [mul_assoc]
        _ = f * e := hfe_idem.eq
  exact (h1.trans (inv_eq_self_of_isIdempotentElem hef_idem)).symm

/-- Conjugating an idempotent `e` by `x` yields an idempotent `x * e * x⁻¹`. -/
theorem isIdempotentElem_conj {e : S} (he : IsIdempotentElem e) (x : S) :
    IsIdempotentElem (x * e * InverseSemigroup.inv x) := by
  rw [IsIdempotentElem]
  calc
    x * e * InverseSemigroup.inv x * (x * e * InverseSemigroup.inv x)
        = x * (e * (InverseSemigroup.inv x * x)) * e * InverseSemigroup.inv x := by
          simp only [mul_assoc]
    _ = x * ((InverseSemigroup.inv x * x) * e) * e * InverseSemigroup.inv x := by
          rw [idem_comm he (isIdempotentElem_inv_mul x)]
    _ = (x * InverseSemigroup.inv x * x) * (e * e) * InverseSemigroup.inv x := by
          simp only [mul_assoc]
    _ = x * e * InverseSemigroup.inv x := by rw [InverseSemigroup.mul_inv_mul, he.eq]

/-- The anti-natural partial order on an inverse semigroup `S` (`main.tex:908`), dual to the
natural partial order `y ≤_nat x ↔ ∃ e ∈ E(S), y = e * x`. -/
instance instPartialOrderAntiNatural : PartialOrder (AntiNatural S) where
  le x y := ∃ e : S, IsIdempotentElem e ∧ ofAntiNatural y = e * ofAntiNatural x
  le_refl x := ⟨ofAntiNatural x * InverseSemigroup.inv (ofAntiNatural x),
    isIdempotentElem_mul_inv (ofAntiNatural x), (InverseSemigroup.mul_inv_mul _).symm⟩
  le_trans := by
    rintro x y z ⟨e₁, he₁, h₁⟩ ⟨e₂, he₂, h₂⟩
    have he21 : IsIdempotentElem (e₂ * e₁) := by
      rw [IsIdempotentElem]
      calc
        e₂ * e₁ * (e₂ * e₁) = e₂ * (e₁ * e₂) * e₁ := by simp only [mul_assoc]
        _ = e₂ * (e₂ * e₁) * e₁ := by rw [idem_comm he₁ he₂]
        _ = (e₂ * e₂) * (e₁ * e₁) := by simp only [mul_assoc]
        _ = e₂ * e₁ := by rw [he₁.eq, he₂.eq]
    refine ⟨e₂ * e₁, he21, ?_⟩
    rw [h₂, h₁, mul_assoc]
  le_antisymm := by
    rintro x y ⟨e₁, he₁, h₁⟩ ⟨e₂, he₂, h₂⟩
    have hxy : ofAntiNatural y = e₁ * ofAntiNatural x := h₁
    have hyx : ofAntiNatural x = e₂ * ofAntiNatural y := h₂
    calc
      ofAntiNatural x = e₂ * ofAntiNatural y := hyx
      _ = e₂ * (e₁ * ofAntiNatural x) := by rw [hxy]
      _ = (e₂ * e₁) * ofAntiNatural x := (mul_assoc _ _ _).symm
      _ = (e₁ * e₂) * ofAntiNatural x := by rw [idem_comm he₂ he₁]
      _ = e₁ * (e₂ * (e₂ * ofAntiNatural y)) := by rw [mul_assoc, ← hyx]
      _ = e₁ * ((e₂ * e₂) * ofAntiNatural y) := by rw [mul_assoc]
      _ = e₁ * (e₂ * ofAntiNatural y) := by rw [he₂.eq]
      _ = e₁ * ofAntiNatural x := by rw [← hyx]
      _ = ofAntiNatural y := hxy.symm

instance instMulLeftMonoAntiNatural : MulLeftMono (AntiNatural S) where
  elim := by
    rintro a b c ⟨e, he, hbc⟩
    refine ⟨ofAntiNatural a * e * InverseSemigroup.inv (ofAntiNatural a),
      isIdempotentElem_conj he (ofAntiNatural a), ?_⟩
    change ofAntiNatural a * ofAntiNatural c =
      ofAntiNatural a * e * InverseSemigroup.inv (ofAntiNatural a) *
        (ofAntiNatural a * ofAntiNatural b)
    calc
      ofAntiNatural a * ofAntiNatural c = ofAntiNatural a * (e * ofAntiNatural b) := by rw [hbc]
      _ = (ofAntiNatural a * InverseSemigroup.inv (ofAntiNatural a) * ofAntiNatural a) *
            (e * ofAntiNatural b) := by rw [InverseSemigroup.mul_inv_mul]
      _ = ofAntiNatural a * ((InverseSemigroup.inv (ofAntiNatural a) * ofAntiNatural a) * e) *
            ofAntiNatural b := by simp only [mul_assoc]
      _ = ofAntiNatural a * (e * (InverseSemigroup.inv (ofAntiNatural a) * ofAntiNatural a)) *
            ofAntiNatural b := by rw [idem_comm (isIdempotentElem_inv_mul _) he]
      _ = ofAntiNatural a * e * InverseSemigroup.inv (ofAntiNatural a) *
            (ofAntiNatural a * ofAntiNatural b) := by simp only [mul_assoc]

instance instMulRightMonoAntiNatural : MulRightMono (AntiNatural S) where
  elim := by
    rintro a b c ⟨e, he, hbc⟩
    refine ⟨e, he, ?_⟩
    change ofAntiNatural c * ofAntiNatural a = e * (ofAntiNatural b * ofAntiNatural a)
    rw [hbc, mul_assoc]

/-- **Proposition `prop:inverse`** (`main.tex:914-916`): Every finite inverse semigroup ordered
anti-naturally is congenial. -/
theorem isCongenial_of_inverseSemigroup_antiNatural [Finite S] :
    IsCongenial (AntiNatural S) := by
  apply isCongenial_of_le_mul_omegaPow
  intro x y
  set e : S := ofAntiNatural (omegaPow (y * x))
  have he : IsIdempotentElem e := omegaPow_isIdempotentElem (y * x)
  refine ⟨ofAntiNatural x * e * InverseSemigroup.inv (ofAntiNatural x),
    isIdempotentElem_conj he (ofAntiNatural x), ?_⟩
  change ofAntiNatural x * e =
    ofAntiNatural x * e * InverseSemigroup.inv (ofAntiNatural x) * ofAntiNatural x
  calc
    ofAntiNatural x * e
        = (ofAntiNatural x * InverseSemigroup.inv (ofAntiNatural x) * ofAntiNatural x) * e := by
          rw [InverseSemigroup.mul_inv_mul]
    _ = ofAntiNatural x * ((InverseSemigroup.inv (ofAntiNatural x) * ofAntiNatural x) * e) := by
          simp only [mul_assoc]
    _ = ofAntiNatural x * (e * (InverseSemigroup.inv (ofAntiNatural x) * ofAntiNatural x)) := by
          rw [idem_comm (isIdempotentElem_inv_mul _) he]
    _ = ofAntiNatural x * e * InverseSemigroup.inv (ofAntiNatural x) * ofAntiNatural x := by
          simp only [mul_assoc]

end InverseSemigroupAPI

end ZeroSimpleAndInverse

end Papers.arxiv_2203_06535
