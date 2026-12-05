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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2203_06535.Bucher
public import Papers.arxiv_2203_06535.Defs

import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.TFAE

/-!
# Necessary and Equivalent Conditions for Congeniality

This module formalizes Section 3 (`p:(1)`), Section 5 (`p:quasiCR`, `th:ekvivalentni-podminky`,
`cor:nezavislost`, `cor:pologrupove`), and the Appendix proof of `cor:pologrupove` from
Ondřej Klíma and Jonatan Kolegar, *Well Quasi-Orders Arising from Finite Ordered Semigroups*
(`arXiv:2203.06535`).

## Main definitions

* `cyclicProd`: the cyclic product `s_{i+1} * ... * s_n * s_0 * ... * s_i` of a nonempty tuple.
* `SatisfiesCond1`: necessary condition `(1)` (`main.tex:354`).

## Main results

* `exists_pow_gt_one_leSigma`: Proposition `p:quasiCR` (`main.tex:588-634`).
* `congenial_tfae`: Theorem `th:ekvivalentni-podminky` (equivalence of `(i)`–`(vi)`,
  `main.tex:662-680`).
* `wellQuasiOrdered_leSigma_iff_isCongenial_of_surjective`: Corollary `cor:nezavislost`
  (`main.tex:732-737`).
* `isCongenial_iff_forall_cyclic_omegaPow`: Corollary `cor:pologrupove`
  (`main.tex:742-748`, Appendix `main.tex:1038-1056`).
* `satisfiesCond1_of_isCongenial`: Proposition `p:(1)` (`main.tex:359-361`, Appendix
  `main.tex:831-869`).
-/

public section

namespace Papers.arxiv_2203_06535

universe u v

/-! ### Cyclic Products -/

section CyclicProd

variable {S : Type*} [Semigroup S]

/-- Congruence lemma for `subprod` endpoints. -/
theorem subprod_congr {n : ℕ} (s : Fin n → S)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂) (hn₁ : j₁ < n) (hn₂ : j₂ < n) :
    subprod s i₁ j₁ h₁ hn₁ = subprod s i₂ j₂ h₂ hn₂ := by
  subst hi; subst hj; rfl

/-- Cyclic product `s_{i+1} * ... * s_n * s_0 * ... * s_i` for `s : Fin (n + 1) → S` and
`i : Fin (n + 1)`. -/
def cyclicProd {n : ℕ} (s : Fin (n + 1) → S) (i : Fin (n + 1)) : S :=
  subprod (fun t : Fin (n + 1) ↦ s ⟨(i.val + 1 + t.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
    0 n (Nat.zero_le n) (Nat.lt_succ_self n)

/-- Unfolding identity for `cyclicProd` as a `subprod`. -/
theorem cyclicProd_eq_subprod {n : ℕ} (s : Fin (n + 1) → S) (i : Fin (n + 1)) :
    cyclicProd s i =
      subprod
        (fun t : Fin (n + 1) ↦ s ⟨(i.val + 1 + t.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
        0 n (Nat.zero_le n) (Nat.lt_succ_self n) := by rfl

/-- Semigroup homomorphisms commute with `subprod`. -/
theorem map_subprod {T : Type*} [Semigroup T] (f : S →ₙ* T) {n : ℕ} (s : Fin n → S)
    (i j : ℕ) (hij : i ≤ j) (hjn : j < n) :
    f (subprod s i j hij hjn) = subprod (f ∘ s) i j hij hjn := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simp [subprod_self]
  | succ d ih =>
    have h1 : i + (d + 1) = (i + d) + 1 := by omega
    rw [subprod_congr s rfl h1 hij (by omega) hjn (by omega),
      subprod_congr (f ∘ s) rfl h1 hij (by omega) hjn (by omega),
      subprod_succ s i (i + d) (by omega) (by omega),
      subprod_succ (f ∘ s) i (i + d) (by omega) (by omega), map_mul,
      ih (by omega) (by omega)]
    rfl

/-- Semigroup homomorphisms commute with `cyclicProd`. -/
theorem map_cyclicProd {T : Type*} [Semigroup T] (f : S →ₙ* T) {n : ℕ}
    (s : Fin (n + 1) → S) (i : Fin (n + 1)) :
    f (cyclicProd s i) = cyclicProd (f ∘ s) i :=
  map_subprod f _ 0 n (Nat.zero_le n) (Nat.lt_succ_self n)

/-- Cyclic product of a singleton tuple is its unique element. -/
theorem cyclicProd_zero_eq_self (s : Fin 1 → S) (i : Fin 1) :
    cyclicProd s i = s i := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [cyclicProd, subprod_self]

/-- Cyclic product of a 2-tuple at index `0` is `s 1 * s 0`. -/
theorem cyclicProd_two_zero (s : Fin 2 → S) : cyclicProd s 0 = s 1 * s 0 := by
  unfold cyclicProd
  rw [subprod_succ _ 0 0 le_rfl (by decide), subprod_self]
  rfl

/-- Cyclic product of a 2-tuple at index `1` is `s 0 * s 1`. -/
theorem cyclicProd_two_one (s : Fin 2 → S) : cyclicProd s 1 = s 0 * s 1 := by
  unfold cyclicProd
  rw [subprod_succ _ 0 0 le_rfl (by decide), subprod_self]
  rfl

/-- Underlying list of a subproduct of single-letter generators. -/
theorem toList_subprod_of {A : Type*} {n : ℕ} (a : Fin n → A) (i j : ℕ)
    (hij : i ≤ j) (hjn : j < n) :
    toList (subprod (fun t ↦ FreeSemigroup.of (a t)) i j hij hjn) =
      (List.finRange (j - i + 1)).map fun t ↦ a ⟨i + t.val, by omega⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simp [subprod_self, List.finRange_succ]
  | succ d ih =>
    have h1 : i + (d + 1) = (i + d) + 1 := by omega
    rw [subprod_congr _ rfl h1 hij (by omega) hjn (by omega),
      subprod_succ _ i (i + d) (by omega) (by omega), toList_mul, toList_of,
      ih (by omega) (by omega)]
    apply List.ext_getElem
    · simp
    · intro k hk₁ hk₂
      simp only [List.length_map, List.length_finRange] at hk₂
      by_cases hlt : k < d + 1
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · have hkeq : k = d + 1 := by omega
        subst hkeq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left,
          List.getElem_singleton, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        exact congrArg a (Fin.ext (by dsimp only; omega))

/-- For a nonempty tuple of letters `a : Fin (n + 1) → A`, the word `w = a_0 ... a_n` satisfies
`periodicSeg w i (p * (n + 1)) = of (a i) * (cyclicProd (of ∘ a) i)^p`. -/
theorem periodicSeg_tuple_eq {A : Type*} {n : ℕ} (a : Fin (n + 1) → A)
    (i : Fin (n + 1)) (p : ℕ+) :
    let w : FreeSemigroup A :=
      subprod (fun t ↦ FreeSemigroup.of (a t)) 0 n (Nat.zero_le n) (Nat.lt_succ_self n)
    periodicSeg w i.val (p.val * (n + 1)) =
      FreeSemigroup.of (a i) * powPNat (cyclicProd (FreeSemigroup.of ∘ a) i) p := by
  intro w
  have hw_list : toList w = (List.finRange (n + 1)).map a := by
    simpa [w] using toList_subprod_of a 0 n (Nat.zero_le n) (Nat.lt_succ_self n)
  have hw_len : w.length = n + 1 := by
    rw [← length_toList, hw_list]
    simp
  have hw_per : ∀ k : ℕ,
      periodicOmega w k = a ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩ := by
    intro k
    have hmod : k % (n + 1) < (toList w).length := by
      rw [length_toList, hw_len]
      exact Nat.mod_lt k (Nat.succ_pos n)
    have h1 : (toList w)[k % w.length]? = some (periodicOmega w k) := by
      rw [periodicOmega_apply,
        List.getElem?_eq_getElem (by rw [length_toList]; exact Nat.mod_lt k (Nat.succ_pos _))]
      rfl
    rw [hw_len, List.getElem?_eq_getElem hmod] at h1
    have hget : (toList w)[k % (n + 1)]'hmod =
        a ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩ := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, hw_list,
        List.getElem?_eq_getElem (by
          simp only [List.length_map, List.length_finRange]
          exact Nat.mod_lt k (Nat.succ_pos n))]
      simp
    rw [hget, Option.some.injEq] at h1
    exact h1.symm
  let c : FreeSemigroup A := cyclicProd (FreeSemigroup.of ∘ a) i
  have hc_list : toList c =
      (List.finRange (n + 1)).map fun t ↦
        a ⟨(i.val + 1 + t.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    simpa [c, cyclicProd] using
      toList_subprod_of
        (fun t : Fin (n + 1) ↦ a ⟨(i.val + 1 + t.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
        0 n (Nat.zero_le n) (Nat.lt_succ_self n)
  have hc_len : c.length = n + 1 := by
    rw [← length_toList, hc_list]
    simp
  have hrep_len : ∀ m : ℕ, (List.flatten (List.replicate m (toList c))).length = m * (n + 1) := by
    intro m
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, Nat.nsmul_eq_mul,
      length_toList, hc_len]
  have hrep_get : ∀ (m idx : ℕ) (hidx : idx < m * (n + 1)),
      (List.flatten (List.replicate m (toList c)))[idx]'(by rw [hrep_len]; exact hidx) =
        a ⟨(i.val + 1 + idx) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    intro m
    induction m with
    | zero => intro idx hidx; simp at hidx
    | succ m ihm =>
      intro idx hidx
      have hrep_eq : List.flatten (List.replicate (m + 1) (toList c)) =
          List.flatten (List.replicate m (toList c)) ++ toList c := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, hrep_eq]
      by_cases hlt : idx < m * (n + 1)
      · rw [List.getElem?_append_left (by rw [hrep_len]; exact hlt),
          List.getElem?_eq_getElem (by rw [hrep_len]; exact hlt), ihm idx hlt]
      · rw [List.getElem?_append_right (by rw [hrep_len]; omega), hrep_len]
        have hsub : idx - m * (n + 1) < n + 1 := by
          rw [Nat.add_mul, one_mul] at hidx; omega
        rw [List.getElem?_eq_getElem (by rw [length_toList, hc_len]; exact hsub)]
        congr 1
        have hget : (toList c)[idx - m * (n + 1)]'(by rw [length_toList, hc_len]; exact hsub) =
            a ⟨(i.val + 1 + (idx - m * (n + 1))) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem, hc_list,
            List.getElem?_eq_getElem (by simp [hsub])]
          simp
        rw [hget]
        congr 1
        apply Fin.ext
        dsimp only
        have hsum : i.val + 1 + idx = (i.val + 1 + (idx - m * (n + 1))) + m * (n + 1) := by omega
        rw [hsum, Nat.add_mul_mod_self_right]
  apply toList_injective
  rw [toList_mul, toList_of, powPNat_eq_powSucc, toList_powSucc]
  have hp1 : p.val - 1 + 1 = p.val := Nat.sub_add_cancel p.pos
  rw [hp1]
  have hrep_len_p :
      (List.flatten (List.replicate p.val (toList (cyclicProd (FreeSemigroup.of ∘ a) i)))).length =
        p.val * (n + 1) :=
    hrep_len p.val
  apply List.ext_getElem
  · simp only [length_toList, length_periodicSeg, List.length_append, List.length_singleton,
      hrep_len_p]
    omega
  · intro t ht₁ ht₂
    rw [getElem_toList_periodicSeg, hw_per]
    cases t with
    | zero =>
      simp [Nat.mod_eq_of_lt i.isLt]
    | succ t =>
      have ht_lt : t < p.val * (n + 1) := by
        rw [length_toList, length_periodicSeg] at ht₁
        omega
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_singleton, Nat.add_sub_cancel]
      change a ⟨(i.val + (t + 1)) % (n + 1), _⟩ =
        (List.flatten (List.replicate p.val (toList c)))[t]'(by rw [hrep_len]; exact ht_lt)
      rw [hrep_get p.val t ht_lt]
      congr 1
      apply Fin.ext
      dsimp only
      congr 1
      omega

/-- Underlying list of a subproduct of words in `FreeSemigroup A`. -/
theorem toList_subprod_words {A : Type*} {n : ℕ} (u : Fin n → FreeSemigroup A)
    (i j : ℕ) (hij : i ≤ j) (hjn : j < n) :
    toList (subprod u i j hij hjn) =
      ((List.finRange (j - i + 1)).map fun t ↦ toList (u ⟨i + t.val, by omega⟩)).flatten := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simp [subprod_self, List.finRange_succ]
  | succ d ih =>
    have h1 : i + (d + 1) = (i + d) + 1 := by omega
    rw [subprod_congr u rfl h1 hij (by omega) hjn (by omega),
      subprod_succ u i (i + d) (by omega) (by omega), toList_mul,
      ih (by omega) (by omega)]
    have hrhs :
        ((List.finRange (i + (d + 1) - i + 1)).map fun t ↦ toList (u ⟨i + t.val, by omega⟩)) =
        ((List.finRange (i + d - i + 1)).map fun t ↦ toList (u ⟨i + t.val, by omega⟩)) ++
          [toList (u ⟨i + d + 1, by omega⟩)] := by
      apply List.ext_getElem
      · simp
      · intro k hk₁ hk₂
        simp only [List.length_map, List.length_finRange] at hk₁
        by_cases hlt : k < d + 1
        · rw [List.getElem_append_left (by simp; omega)]
          simp
        · have hkeq : k = d + 1 := by omega
          subst hkeq
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left,
            List.getElem_singleton, List.getElem_map, List.getElem_finRange, Fin.val_cast]
          exact congrArg (fun x ↦ toList (u x)) (Fin.ext (by dsimp only; omega))
    rw [hrhs, List.flatten_append, List.flatten_singleton]

end CyclicProd

/-! ### Proposition `p:quasiCR` (`main.tex:588-634`) -/

section QuasiCR

variable {A S : Type*} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

private def repList (l : List A) (m : ℕ) : List A :=
  List.flatten (List.replicate m l)

private theorem repList_zero (l : List A) : repList l 0 = [] := rfl

private theorem repList_add (l : List A) (m n : ℕ) :
    repList l (m + n) = repList l m ++ repList l n := by
  rw [repList, repList, repList, List.replicate_add, List.flatten_append]

private theorem repList_succ (l : List A) (m : ℕ) :
    repList l (m + 1) = repList l m ++ l := by
  rw [repList_add]
  simp [repList]

private theorem repList_succ_left (l : List A) (m : ℕ) :
    repList l (m + 1) = l ++ repList l m := by
  simp [repList, List.replicate_succ]

private theorem length_repList (l : List A) (m : ℕ) :
    (repList l m).length = m * l.length := by
  simp [repList, List.length_flatten, List.map_replicate, List.sum_replicate]

omit [MulLeftMono S] [MulRightMono S] in
private theorem leSigma_repList {σ : FreeSemigroup A →ₙ* S} {u v : List A}
    (h : leSigma σ u v) (m : ℕ) : leSigma σ (repList u m) (repList v m) := by
  induction m with
  | zero => exact leSigma.nil
  | succ m ih =>
    rw [repList_succ, repList_succ]
    exact leSigma_append ih h

private theorem prefix_of_repList_decomp {u x y : List A} {k : ℕ}
    (hu : u ≠ []) (heq : repList u k = x ++ y) :
    ∃ (j : ℕ) (w : List A), w.length < u.length ∧ List.IsPrefix w u ∧
      x = repList u j ++ w := by
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  set j := x.length / u.length
  set r := x.length % u.length
  have hr_lt : r < u.length := Nat.mod_lt x.length hu_pos
  have hx_len : x.length = j * u.length + r := by
    have := (Nat.div_add_mod x.length u.length).symm
    rw [Nat.mul_comm] at this
    exact this
  have hle_k : j * u.length + r ≤ k * u.length := by
    have hlen := congrArg List.length heq
    rw [length_repList, List.length_append] at hlen
    omega
  refine ⟨j, u.take r, by simp [le_of_lt hr_lt, hr_lt], List.take_prefix r u, ?_⟩
  have hj_lt_k : j < k ∨ (j = k ∧ r = 0) := by
    by_cases hjk : j < k
    · exact Or.inl hjk
    · right
      have hge : k * u.length ≤ j * u.length := Nat.mul_le_mul_right u.length (by omega)
      have hr0 : r = 0 := by omega
      have hjk' : j * u.length = k * u.length := by omega
      exact ⟨Nat.eq_of_mul_eq_mul_right hu_pos hjk', hr0⟩
  rcases hj_lt_k with hjk | ⟨rfl, hr0⟩
  · have hrep_split :
        repList u k = repList u j ++ u.take r ++ (u.drop r ++ repList u (k - j - 1)) := by
      have hk_eq : k = j + 1 + (k - j - 1) := by omega
      calc
        repList u k = repList u (j + 1 + (k - j - 1)) := congrArg (repList u) hk_eq
        _ = repList u j ++ u ++ repList u (k - j - 1) := by rw [repList_add, repList_succ]
        _ = repList u j ++ (u.take r ++ u.drop r) ++ repList u (k - j - 1) := by
              rw [List.take_append_drop]
        _ = repList u j ++ u.take r ++ (u.drop r ++ repList u (k - j - 1)) := by
              simp only [List.append_assoc]
    rw [hrep_split] at heq
    have hlen_l : (repList u j ++ u.take r).length = x.length := by
      simp [length_repList, le_of_lt hr_lt, hx_len]
    exact (List.append_inj_left heq hlen_l).symm
  · have hlen_l : (repList u j).length = x.length := by
      rw [length_repList, hx_len, hr0, Nat.add_zero]
    have heq' : repList u j ++ [] = x ++ y := by simpa using heq
    have hx_eq : x = repList u j := (List.append_inj_left heq' hlen_l).symm
    simp [hx_eq, hr0]

/-- **Proposition `p:quasiCR`** (`main.tex:588-634`): If `≤_σ` is a well quasi-order on `A^*`,
then for every nonempty word `u ∈ A^+` there exists `p > 1` such that `u ≤_σ u^p`. -/
theorem exists_pow_gt_one_leSigma (σ : FreeSemigroup A →ₙ* S)
    (hwqo : WellQuasiOrdered (leSigma σ)) (u : FreeSemigroup A) :
    ∃ p : ℕ, 1 < p ∧ leSigma σ (toList u) (toList (powSucc u (p - 1))) := by
  suffices h : ∀ n : ℕ, ∀ u : FreeSemigroup A, u.length = n →
      ∃ p : ℕ, 1 < p ∧ leSigma σ (toList u) (repList (toList u) p) by
    obtain ⟨p, hp, hle⟩ := h u.length u rfl
    refine ⟨p, hp, ?_⟩
    rw [toList_powSucc]
    have hp1 : p - 1 + 1 = p := by omega
    rwa [hp1]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu_len
    set ul := toList u
    have hul_ne : ul ≠ [] := toList_ne_nil u
    have hul_len : ul.length = n := by rw [length_toList, hu_len]
    have hn_pos : 0 < n := by rw [← hu_len]; exact Nat.succ_pos _
    let PrefRel : List A → List A → Prop := fun v w ↦
      List.IsPrefix v ul ∧ List.IsPrefix w ul ∧
      ∃ j : ℕ, leSigma σ v (repList ul j ++ w) ∧ v.length < (repList ul j ++ w).length
    have hPref_trans : ∀ {v w z}, PrefRel v w → PrefRel w z → PrefRel v z := by
      rintro v w z ⟨hv, hw, j₁, hle₁, hlt₁⟩ ⟨_, hz, j₂, hle₂, hlt₂⟩
      refine ⟨hv, hz, j₁ + j₂, ?_, ?_⟩
      · rw [repList_add, List.append_assoc]
        exact leSigma_trans hle₁ (leSigma_append (leSigma_refl σ _) hle₂)
      · rw [List.length_append, length_repList] at hlt₁ hlt₂ ⊢
        rw [Nat.add_mul]
        omega
    -- Step 1: find a proper prefix `v₀` of `ul` with `PrefRel ul v₀`
    have hex_v0 : ∃ v₀ : List A, v₀.length < n ∧ PrefRel ul v₀ := by
      obtain ⟨k, l, hkl, hle_kl⟩ := hwqo (fun m ↦ repList ul (m + 1))
      have hdecomp : ∀ (m : ℕ) (L : List A), leSigma σ (repList ul m) L →
          ∃ bs : List (List A), bs.length = m ∧ L = bs.flatten ∧
            ∀ b ∈ bs, leSigma σ ul b := by
        intro m
        induction m with
        | zero =>
          intro L hL
          rw [repList_zero, leSigma_nil_left] at hL
          subst hL
          exact ⟨[], rfl, rfl, fun _ h ↦ by cases h⟩
        | succ m ihm =>
          intro L hL
          rw [repList_succ_left, leSigma_append_left_iff] at hL
          obtain ⟨b₁, L', rfl, hb₁, hL'⟩ := hL
          obtain ⟨bs, hbs_len, rfl, hbs⟩ := ihm L' hL'
          refine ⟨b₁ :: bs, by simp [hbs_len], rfl, ?_⟩
          intro b hb
          rw [List.mem_cons] at hb
          rcases hb with rfl | hmem
          · exact hb₁
          · exact hbs b hmem
      obtain ⟨bs, hbs_len, hflat, hbs_le⟩ := hdecomp (k + 1) (repList ul (l + 1)) hle_kl
      have hex_gt : ∃ idx : ℕ, ∃ hidx : idx < bs.length, n < bs[idx].length := by
        by_contra hall
        push Not at hall
        have hsum_le : ∀ ls : List (List A), (∀ b ∈ ls, b.length ≤ n) →
            ls.flatten.length ≤ ls.length * n := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons b bs' ihb =>
            simp only [List.flatten_cons, List.length_append, List.length_cons,
              Nat.add_mul, one_mul]
            have h1 := hls b List.mem_cons_self
            have h2 := ihb (fun x hx ↦ hls x (List.mem_cons_of_mem b hx))
            omega
        have h1 := hsum_le bs (fun b hb ↦ by
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb
          exact hall idx hidx)
        have h2 := congrArg List.length hflat
        rw [length_repList, hul_len] at h2
        rw [← h2, hbs_len] at h1
        have h3 : (k + 1) * n < (l + 1) * n := Nat.mul_lt_mul_of_pos_right (by omega) hn_pos
        omega
      classical
      set idx := Nat.find hex_gt
      obtain ⟨hidx_lt, hidx_gt⟩ : ∃ hidx : idx < bs.length, n < bs[idx].length :=
        Nat.find_spec hex_gt
      have hprev_eq : ∀ r < idx, ∀ hr : r < bs.length, bs[r].length = n := by
        intro r hr_lt hr
        have hle_n : bs[r].length ≤ n := by
          have hnot := Nat.find_min hex_gt hr_lt
          push Not at hnot
          exact hnot hr
        have hge_n : n ≤ bs[r].length :=
          hul_len ▸ leSigma_length_le (hbs_le bs[r] (List.getElem_mem hr))
        omega
      have htake_len : (bs.take idx).flatten.length = idx * n := by
        have h1 : ∀ ls : List (List A), (∀ b ∈ ls, b.length = n) →
            ls.flatten.length = ls.length * n := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons b bs' ihb =>
            simp only [List.flatten_cons, List.length_append, List.length_cons,
              Nat.add_mul, one_mul]
            rw [hls b List.mem_cons_self, ihb (fun x hx ↦ hls x (List.mem_cons_of_mem b hx))]
            omega
        rw [h1 (bs.take idx)]
        · simp only [List.length_take]
          exact congrArg (· * n) (Nat.min_eq_left (le_of_lt hidx_lt))
        · intro b hb
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hb
          have hr_idx : r < idx := by simp only [List.length_take] at hr; omega
          rw [List.getElem_take]
          exact hprev_eq r hr_idx (by omega)
      have hsplit_bs : bs = bs.take idx ++ bs[idx] :: bs.drop (idx + 1) := by
        have h1 := List.take_append_drop idx bs
        have h2 : bs.drop idx = bs[idx] :: bs.drop (idx + 1) := List.drop_eq_getElem_cons hidx_lt
        rw [h2] at h1
        exact h1.symm
      have hrep_split : repList ul (l + 1) =
          (bs.take idx).flatten ++ (bs[idx] ++ (bs.drop (idx + 1)).flatten) := by
        rw [hflat]
        conv_lhs => rw [hsplit_bs]
        simp only [List.flatten_append, List.flatten_cons]
      have hidx_le_l : idx ≤ l + 1 := by
        have : idx < k + 1 := by omega
        omega
      have hrep_rem : repList ul (l + 1) = repList ul idx ++ repList ul (l + 1 - idx) := by
        rw [← repList_add]
        congr 1
        omega
      rw [hrep_rem] at hrep_split
      have hlen_eq : (repList ul idx).length = (bs.take idx).flatten.length := by
        rw [length_repList, hul_len, htake_len]
      have hrem_eq : repList ul (l + 1 - idx) = bs[idx] ++ (bs.drop (idx + 1)).flatten :=
        List.append_inj_right hrep_split hlen_eq
      obtain ⟨j, w, hw_lt, hw_pref, hbs_eq⟩ := prefix_of_repList_decomp hul_ne hrem_eq
      refine ⟨w, by omega, List.prefix_refl ul, hw_pref, j, ?_, ?_⟩
      · rw [← hbs_eq]
        exact hbs_le bs[idx] (List.getElem_mem hidx_lt)
      · rw [← hbs_eq, hul_len]
        exact hidx_gt
    -- Step 2: 3-case analysis from finite walk on proper prefixes of `ul`
    have hcases :
        PrefRel ul [] ∨
        (∃ v : List A, v ≠ [] ∧ v.length < n ∧ PrefRel ul v ∧ ¬∃ w, PrefRel v w) ∨
        (∃ v : List A, v ≠ [] ∧ v.length < n ∧ PrefRel ul v ∧ PrefRel v v) := by
      by_contra hnone
      push Not at hnone
      obtain ⟨hno1, hno2, hno3⟩ := hnone
      have hstep : ∀ v : List A, v ≠ [] → v.length < n → PrefRel ul v →
          ∃ w : List A, w ≠ [] ∧ w.length < n ∧ PrefRel ul w ∧ PrefRel v w := by
        intro v hv_ne hv_lt huv
        obtain ⟨w, hvw⟩ := hno2 v hv_ne hv_lt huv
        have huw : PrefRel ul w := hPref_trans huv hvw
        have hw_ne : w ≠ [] := fun hnil ↦ hno1 (hnil ▸ huw)
        by_cases hw_full : w.length = n
        · have hw_eq : w = ul := List.IsPrefix.eq_of_length hvw.2.1 (by omega)
          exact absurd (hPref_trans (hw_eq ▸ hvw) huv) (hno3 v hv_ne hv_lt huv)
        · have hw_le : w.length ≤ n := hul_len ▸ hvw.2.1.length_le
          exact ⟨w, hw_ne, by omega, huw, hvw⟩
      obtain ⟨v₀, hv₀_lt, huv₀⟩ := hex_v0
      have hv₀_ne : v₀ ≠ [] := fun hnil ↦ hno1 (hnil ▸ huv₀)
      let State := { v : List A // v ≠ [] ∧ v.length < n ∧ PrefRel ul v }
      let next : State → State := fun ⟨v, hv_ne, hv_lt, huv⟩ ↦
        let h := hstep v hv_ne hv_lt huv
        ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1,
          (Classical.choose_spec h).2.2.1⟩
      have hnext_rel : ∀ s : State, PrefRel s.val (next s).val := fun ⟨v, hv_ne, hv_lt, huv⟩ ↦
        (Classical.choose_spec (hstep v hv_ne hv_lt huv)).2.2.2
      let chain : ℕ → State := fun k ↦ Nat.iterate next k ⟨v₀, hv₀_ne, hv₀_lt, huv₀⟩
      have hchain_rel : ∀ a b : ℕ, a < b → PrefRel (chain a).val (chain b).val := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
        induction d with
        | zero =>
          simpa [chain, Function.iterate_succ_apply'] using hnext_rel (chain a)
        | succ d ihd =>
          have h1 : a + 1 + (d + 1) = (a + 1 + d) + 1 := by omega
          rw [h1]
          have hstep' : PrefRel (chain (a + 1 + d)).val (chain ((a + 1 + d) + 1)).val := by
            simpa [chain, Function.iterate_succ_apply'] using hnext_rel (chain (a + 1 + d))
          exact hPref_trans (ihd (by omega)) hstep'
      let lenMap : Fin (n + 1) → Fin n :=
        fun k ↦ ⟨(chain k.val).val.length, (chain k.val).property.2.1⟩
      have hlt_card : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
      obtain ⟨a, b, hab_ne, hlen_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt lenMap hlt_card
      wlog hab : a.val < b.val generalizing a b
      · exact this b a hab_ne.symm hlen_eq.symm
          (lt_of_le_of_ne (not_lt.mp hab) (fun h ↦ hab_ne (Fin.ext h.symm)))
      have hval_eq : (chain a.val).val = (chain b.val).val := by
        have hlen' : (chain a.val).val.length = (chain b.val).val.length :=
          congrArg Fin.val hlen_eq
        obtain ⟨ta, hta⟩ := (chain a.val).property.2.2.2.1
        obtain ⟨tb, htb⟩ := (chain b.val).property.2.2.2.1
        exact List.append_inj_left (hta.trans htb.symm) hlen'
      have hself : PrefRel (chain a.val).val (chain a.val).val :=
        hval_eq ▸ hchain_rel a.val b.val hab
      exact hno3 (chain a.val).val (chain a.val).property.1 (chain a.val).property.2.1
        (chain a.val).property.2.2 hself
    rcases hcases with hCase1 | ⟨v, hv_ne, hv_lt, huv, hsink⟩ | ⟨v, hv_ne, hv_lt, huv, hvv⟩
    · -- Case I: `ul → []`
      obtain ⟨_, _, j, hle, hlt⟩ := hCase1
      simp only [List.append_nil, length_repList, hul_len] at hle hlt
      have hj_gt1 : 1 < j := by
        by_contra hj
        have hle1 : j ≤ 1 := by omega
        have : j * n ≤ 1 * n := Nat.mul_le_mul_right n hle1
        omega
      exact ⟨j, hj_gt1, hle⟩
    · -- Case II: `ul → v ≠ []` and `v` is a sink
      obtain ⟨_, hv_pref, j, hle_uv, hlt_uv⟩ := huv
      obtain ⟨v_bar, hv_split⟩ := hv_pref
      have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
      have hvbar_len : v_bar.length = n - v.length := by
        have hlen := congrArg List.length hv_split
        rw [List.length_append, hul_len] at hlen
        omega
      have hvbar_ne : v_bar ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        rw [hvbar_len, List.length_nil] at this
        omega
      have hvbar_lt : v_bar.length < n := by omega
      let w_bar : FreeSemigroup A := ofList v_bar hvbar_ne
      have hwbar_len : w_bar.length = v_bar.length := by rw [← length_toList, toList_ofList]
      obtain ⟨p, hp_gt1, hp_le⟩ := ih v_bar.length hvbar_lt w_bar hwbar_len
      rw [toList_ofList] at hp_le
      have hj_pos : 1 ≤ j := by
        rw [List.length_append, length_repList, hul_len] at hlt_uv
        by_contra hj0
        have hj' : j = 0 := by omega
        rw [hj', zero_mul, Nat.zero_add] at hlt_uv
        omega
      rw [← hv_split, leSigma_append_left_iff] at hle_uv
      obtain ⟨x, y, hxy_eq, hle_vx, hle_vy⟩ := hle_uv
      rw [hv_split] at hxy_eq
      have hx_len_ge : v.length ≤ x.length := leSigma_length_le hle_vx
      have hx_len_eq : x.length = v.length := by
        by_contra hne_len
        have hx_gt : v.length < x.length := lt_of_le_of_ne hx_len_ge (Ne.symm hne_len)
        have hrep_ext : repList ul (j + 1) = x ++ (y ++ v_bar) := by
          rw [repList_succ, ← hv_split, ← List.append_assoc, hv_split, hxy_eq, List.append_assoc]
        obtain ⟨j', w, hw_lt, hw_pref, hx_eq⟩ := prefix_of_repList_decomp hul_ne hrep_ext
        exact hsink ⟨w, ⟨v_bar, hv_split⟩, hw_pref, j', hx_eq ▸ hle_vx, hx_eq ▸ hx_gt⟩
      have hrep_j_split : repList ul j ++ v = v ++ (v_bar ++ repList ul (j - 1) ++ v) := by
        have hj1 : j = 1 + (j - 1) := by omega
        conv_lhs => rw [hj1]
        rw [repList_add]
        simp only [repList, List.replicate_one, List.flatten_singleton, ← hv_split,
          List.append_assoc]
      rw [hrep_j_split] at hxy_eq
      have hy_eq : y = v_bar ++ repList ul (j - 1) ++ v :=
        (List.append_inj_right hxy_eq hx_len_eq.symm).symm
      rw [hy_eq] at hle_vy
      have hiter : ∀ r : ℕ, 1 ≤ r →
          leSigma σ (repList v_bar r) (v_bar ++ repList ul (r * j - 1) ++ v) := by
        intro r
        induction r with
        | zero => intro h0; omega
        | succ r ihr =>
          intro _
          cases r with
          | zero =>
            simpa [repList] using hle_vy
          | succ r =>
            have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
            have hstep := leSigma_append (ihr hr1) hle_vy
            rw [← repList_succ] at hstep
            have hmerge : (v_bar ++ repList ul ((r + 1) * j - 1) ++ v) ++
                (v_bar ++ repList ul (j - 1) ++ v) =
                v_bar ++ repList ul ((r + 2) * j - 1) ++ v := by
              have h1 : (r + 1) * j - 1 + 1 + (j - 1) = (r + 2) * j - 1 := by
                have hge1 : 1 ≤ (r + 1) * j := Nat.mul_pos hr1 hj_pos
                have hmul : (r + 2) * j = (r + 1) * j + j := by
                  rw [show r + 2 = (r + 1) + 1 by rfl, Nat.add_mul, one_mul]
                omega
              calc
                (v_bar ++ repList ul ((r + 1) * j - 1) ++ v) ++ (v_bar ++ repList ul (j - 1) ++ v)
                    = v_bar ++ (repList ul ((r + 1) * j - 1) ++ (v ++ v_bar) ++
                        repList ul (j - 1)) ++ v := by simp only [List.append_assoc]
                _ = v_bar ++ (repList ul ((r + 1) * j - 1 + 1) ++ repList ul (j - 1)) ++ v := by
                      rw [hv_split, repList_succ]
                _ = v_bar ++ repList ul ((r + 2) * j - 1) ++ v := by
                      rw [← repList_add, h1]
            rwa [hmerge] at hstep
      have h1 := leSigma_append (hiter (p - 1) (by omega)) (leSigma_refl σ v_bar)
      have hp_split : repList v_bar (p - 1) ++ v_bar = repList v_bar p := by
        rw [← repList_succ]
        congr 1
        omega
      have hrhs_merge : (v_bar ++ repList ul ((p - 1) * j - 1) ++ v) ++ v_bar =
          v_bar ++ repList ul ((p - 1) * j) := by
        have hge : 1 ≤ (p - 1) * j := Nat.mul_pos (by omega) hj_pos
        calc
          (v_bar ++ repList ul ((p - 1) * j - 1) ++ v) ++ v_bar
              = v_bar ++ (repList ul ((p - 1) * j - 1) ++ ul) := by
                simp only [List.append_assoc, hv_split]
          _ = v_bar ++ repList ul ((p - 1) * j) := by
                rw [← repList_succ]
                congr 2
                omega
      rw [hp_split, hrhs_merge] at h1
      have hvbar_big : leSigma σ v_bar (v_bar ++ repList ul ((p - 1) * j)) :=
        leSigma_trans hp_le h1
      have hfinal := leSigma_append (leSigma_refl σ v) hvbar_big
      have hfinal_r : v ++ (v_bar ++ repList ul ((p - 1) * j)) = repList ul ((p - 1) * j + 1) := by
        rw [← List.append_assoc, hv_split, repList_succ_left]
      rw [hv_split, hfinal_r] at hfinal
      refine ⟨(p - 1) * j + 1, ?_, hfinal⟩
      have : 1 ≤ (p - 1) * j := Nat.mul_pos (by omega) hj_pos
      omega
    · -- Case III: `v → v` with `v ≠ []`
      obtain ⟨hv_pref, _, j, hle_vv, hlt_vv⟩ := hvv
      obtain ⟨v_bar, hv_split⟩ := hv_pref
      have hj_pos : 1 ≤ j := by
        rw [List.length_append, length_repList] at hlt_vv
        by_contra hj0
        have hj' : j = 0 := by omega
        rw [hj', zero_mul, Nat.zero_add] at hlt_vv
        omega
      have hfinal := leSigma_append hle_vv (leSigma_refl σ v_bar)
      rw [hv_split, List.append_assoc, hv_split, ← repList_succ] at hfinal
      exact ⟨j + 1, by omega, hfinal⟩

end QuasiCR

/-! ### Theorem `th:ekvivalentni-podminky` and Corollaries `cor:nezavislost`, `cor:pologrupove` -/

section EquivalentConditions

variable {S : Type u} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

omit [MulLeftMono S] [MulRightMono S] in
private theorem pow_cycle_of_leSigma_letter {A : Type*} (σ : FreeSemigroup A →ₙ* S)
    {n : ℕ} (u : Fin (n + 1) → FreeSemigroup A)
    (hii : ∀ (m : ℕ) (a : Fin (m + 1) → A),
      ∃ (i : Fin (m + 1)) (p : ℕ+),
        leSigma σ [a i]
          (toList (FreeSemigroup.of (a i) * powPNat (cyclicProd (FreeSemigroup.of ∘ a) i) p))) :
    ∃ (i : Fin (n + 1)) (p : ℕ+),
      leSigma σ (toList (u i)) (toList (u i * powPNat (cyclicProd u i) p)) := by
  let W : FreeSemigroup A := subprod u 0 n (Nat.zero_le n) (Nat.lt_succ_self n)
  let N := W.length
  have hN_pos : 0 < N := Nat.succ_pos _
  let a : Fin N → A := fun t ↦ (toList W)[t.val]'(by rw [length_toList]; exact t.isLt)
  have hN_eq : N = (N - 1) + 1 := by omega
  let a' : Fin ((N - 1) + 1) → A := fun t ↦ a ⟨t.val, by omega⟩
  obtain ⟨idx', p, hle_idx⟩ := hii (N - 1) a'
  have hW_list : toList W =
      ((List.finRange (n + 1)).map fun k ↦ toList (u k)).flatten := by
    simpa [W] using toList_subprod_words u 0 n (Nat.zero_le n) (Nat.lt_succ_self n)
  have hlocate : ∀ (ls : List (List A)) (pos : ℕ) (hpos : pos < ls.flatten.length),
      ∃ (i : Fin ls.length) (off : ℕ) (hoff : off < ls[i.val].length),
        pos = (ls.take i.val).flatten.length + off ∧
        ls.flatten[pos]'hpos = (ls[i.val]'i.isLt)[off]'hoff := by
    intro ls
    induction ls with
    | nil => intro pos hpos; simp at hpos
    | cons l ls ih =>
      intro pos hpos
      by_cases hlt : pos < l.length
      · refine ⟨⟨0, Nat.succ_pos _⟩, pos, hlt, by simp, ?_⟩
        simp only [List.flatten_cons]
        rw [List.getElem_append_left hlt]
        rfl
      · have hpos' : pos - l.length < ls.flatten.length := by
          simp only [List.flatten_cons, List.length_append] at hpos; omega
        obtain ⟨i, off, hoff, hsum, hget⟩ := ih (pos - l.length) hpos'
        refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, off, hoff, ?_, ?_⟩
        · simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
          omega
        · simp only [List.flatten_cons]
          rw [List.getElem_append_right (by omega)]
          exact hget
  have hidx_lt :
      idx'.val < ((List.finRange (n + 1)).map fun k ↦ toList (u k)).flatten.length := by
    rw [← hW_list, length_toList]
    omega
  obtain ⟨i_raw, off, hoff_lt, hpos_sum, hget_pos⟩ :=
    hlocate ((List.finRange (n + 1)).map fun k ↦ toList (u k)) idx'.val hidx_lt
  have hi_lt : i_raw.val < n + 1 := by simpa using i_raw.isLt
  let i : Fin (n + 1) := ⟨i_raw.val, hi_lt⟩
  have hls_i : ((List.finRange (n + 1)).map fun k ↦ toList (u k))[i_raw.val]'i_raw.isLt =
      toList (u i) := by simp [i]
  have hoff_lt' : off < (toList (u i)).length := hls_i ▸ hoff_lt
  let pre : List A := (toList (u i)).take off
  let ch : A := (toList (u i))[off]'hoff_lt'
  let suf : List A := (toList (u i)).drop (off + 1)
  have hui_split : toList (u i) = pre ++ [ch] ++ suf := by
    have h1 := List.take_append_drop off (toList (u i))
    have h2 := List.drop_eq_getElem_cons hoff_lt'
    rw [h2] at h1
    exact h1.symm.trans (by simp only [pre, ch, suf, List.append_assoc, List.singleton_append])
  have hch_eq : a' idx' = ch := by
    have h1 : a' idx' = (toList W)[idx'.val]'(by rw [length_toList]; omega) := rfl
    rw [h1]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, hW_list, List.getElem?_eq_getElem hidx_lt, hget_pos]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hls_i]
  let ls := (List.finRange (n + 1)).map fun k ↦ toList (u k)
  let W_left := (ls.take i.val).flatten
  let W_right := (ls.drop (i.val + 1)).flatten
  have hi_ls : i.val < ls.length := by
    simp only [ls, List.length_map, List.length_finRange]
    exact hi_lt
  have hW_decomp : toList W = W_left ++ pre ++ [ch] ++ suf ++ W_right := by
    have hsplit_ls : ls = ls.take i.val ++ ls[i.val]'hi_ls :: ls.drop (i.val + 1) := by
      have h1 := List.take_append_drop i.val ls
      have h2 := List.drop_eq_getElem_cons hi_ls
      rw [h2] at h1
      exact h1.symm
    have hls_eq : ls[i.val]'hi_ls = toList (u i) := by simp [ls, i]
    rw [hW_list]
    change ls.flatten = _
    conv_lhs => rw [hsplit_ls]
    simp only [List.flatten_append, List.flatten_cons, hls_eq, hui_split, W_left, W_right,
      List.append_assoc]
  have hcyc_u_list : toList (cyclicProd u i) = W_right ++ W_left ++ toList (u i) := by
    unfold cyclicProd
    rw [toList_subprod_words]
    have hmap_eq :
        ((List.finRange (n - 0 + 1)).map fun t ↦
          toList (u ⟨(i.val + 1 + (0 + t.val)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)) =
        (ls.drop (i.val + 1)) ++ (ls.take i.val) ++ [toList (u i)] := by
      apply List.ext_getElem
      · simp [ls]; omega
      · intro k hk₁ hk₂
        simp only [List.length_map, List.length_finRange] at hk₁
        have hk_lt : k < n + 1 := by omega
        by_cases h1 : k < n - i.val
        · rw [List.getElem_append_left (by simp [ls]; omega),
            List.getElem_append_left (by simp [ls]; omega)]
          simp only [ls, List.getElem_map, List.getElem_finRange, List.getElem_drop]
          congr 2
          apply Fin.ext
          simp only [Fin.val_cast, Nat.zero_add]
          rw [Nat.mod_eq_of_lt (by omega)]
        · by_cases h2 : k < n
          · rw [List.getElem_append_left (by simp [ls]; omega),
              List.getElem_append_right (by simp [ls]; omega)]
            simp only [ls, List.getElem_map, List.getElem_finRange, List.getElem_take,
              List.length_drop, List.length_map, List.length_finRange]
            congr 2
            apply Fin.ext
            simp only [Fin.val_cast, Nat.zero_add]
            have hsum : i.val + 1 + k = (k - (n + 1 - (i.val + 1))) + 1 * (n + 1) := by omega
            rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          · have hkeq : k = n := by omega
            subst k
            rw [List.getElem_append_right (by simp [ls]; omega)]
            simp only [ls, List.length_append, List.length_drop, List.length_take, List.length_map,
              List.length_finRange, List.getElem_map, List.getElem_finRange, List.getElem_singleton]
            congr 2
            apply Fin.ext
            simp only [Fin.val_cast, Nat.zero_add]
            have hsum : i.val + 1 + n = i.val + 1 * (n + 1) := by omega
            rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi_lt]
    rw [hmap_eq]
    simp only [List.flatten_append, List.flatten_singleton, W_right, W_left, List.append_assoc]
  have hcyc_a_list : toList (cyclicProd (FreeSemigroup.of ∘ a') idx') =
      suf ++ W_right ++ W_left ++ pre ++ [ch] := by
    have hpre_len : pre.length = off := by simp only [pre, List.length_take]; omega
    have hidx_eq : idx'.val = W_left.length + off := hpos_sum
    have hW_len_sum : N = W_left.length + pre.length + 1 + suf.length + W_right.length := by
      have hlen := congrArg List.length hW_decomp
      simp only [length_toList, List.length_append, List.length_singleton] at hlen
      exact hlen
    have hW_get : ∀ k (hk : k < N),
        (toList W)[k]'(by rw [length_toList]; exact hk) =
          (W_left ++ pre ++ [ch] ++ suf ++ W_right)[k]'(by
            simp only [List.length_append, List.length_singleton]; omega) := by
      intro k hk
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hW_decomp]
    unfold cyclicProd
    change toList (subprod
      (fun t : Fin ((N - 1) + 1) ↦ FreeSemigroup.of (a' ⟨(idx'.val + 1 + t.val) % ((N - 1) + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩)) 0 (N - 1) _ _) = _
    rw [toList_subprod_of]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_append, List.length_singleton]
      omega
    · intro k hk₁ hk₂
      simp only [List.length_map, List.length_finRange] at hk₁
      simp only [List.getElem_map, List.getElem_finRange]
      have hk_lt : k < N := by omega
      change (toList W)[(idx'.val + 1 + (0 + k)) % ((N - 1) + 1)]'_ = _
      have hmod_eq : (idx'.val + 1 + (0 + k)) % ((N - 1) + 1) = (idx'.val + 1 + k) % N := by
        have hadd : idx'.val + 1 + (0 + k) = idx'.val + 1 + k := by omega
        rw [hadd]
        exact congrArg ((idx'.val + 1 + k) % ·) hN_eq.symm
      have hget1 : (toList W)[(idx'.val + 1 + (0 + k)) % ((N - 1) + 1)]'(by
          rw [length_toList, hmod_eq]; exact Nat.mod_lt _ hN_pos) =
          (W_left ++ pre ++ [ch] ++ suf ++ W_right)[(idx'.val + 1 + k) % N]'(by
            simp only [List.length_append, List.length_singleton]
            have := Nat.mod_lt (idx'.val + 1 + k) hN_pos; omega) := by
        have h1 := hW_get ((idx'.val + 1 + k) % N) (Nat.mod_lt _ hN_pos)
        rw [← h1]
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hmod_eq]
      rw [hget1]
      by_cases h1 : k < suf.length
      · have hmod' : (idx'.val + 1 + k) % N = W_left.length + pre.length + 1 + k := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        conv_rhs =>
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
        have h2 : (W_left ++ pre ++ [ch] ++ suf ++ W_right)[W_left.length + pre.length + 1 + k]'(by
            simp; omega) = suf[k] := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_singleton]
          congr 1; omega
        rw [← h2]
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hmod']
      · by_cases h2 : k < suf.length + W_right.length
        · have hmod' : (idx'.val + 1 + k) % N = W_left.length + pre.length + 1 + k := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          conv_rhs =>
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
          have h3 :
              (W_left ++ pre ++ [ch] ++ suf ++ W_right)[W_left.length + pre.length + 1 + k]'(by
                simp; omega) = W_right[k - suf.length]'(by omega) := by
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_singleton]
            congr 1; omega
          rw [← h3]
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hmod']
        · by_cases h3 : k < suf.length + W_right.length + W_left.length
          · have hmod' : (idx'.val + 1 + k) % N = k - (suf.length + W_right.length) := by
              have hsum : idx'.val + 1 + k = (k - (suf.length + W_right.length)) + 1 * N := by omega
              rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            conv_rhs =>
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
            have h4 :
                (W_left ++ pre ++ [ch] ++ suf ++ W_right)[k - (suf.length + W_right.length)]'(by
                  simp; omega) = W_left[k - (suf.length + W_right.length)]'(by omega) := by
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by omega)]
            simp only [List.length_append]
            rw [← h4]
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hmod']
          · by_cases h4 : k < suf.length + W_right.length + W_left.length + pre.length
            · have hmod' : (idx'.val + 1 + k) % N = k - (suf.length + W_right.length) := by
                have hsum : idx'.val + 1 + k = (k - (suf.length + W_right.length)) + 1 * N := by
                  omega
                rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              conv_rhs =>
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
              have h5 :
                  (W_left ++ pre ++ [ch] ++ suf ++ W_right)[k - (suf.length + W_right.length)]'(by
                    simp; omega) =
                  pre[k - (suf.length + W_right.length + W_left.length)]'(by omega) := by
                rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by omega)]
                congr 1; omega
              simp only [List.length_append]
              rw [← h5]
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hmod']
            · have hkend : k = suf.length + W_right.length + W_left.length + pre.length := by omega
              have hmod' : (idx'.val + 1 + k) % N = W_left.length + pre.length := by
                have hsum : idx'.val + 1 + k = (W_left.length + pre.length) + 1 * N := by omega
                rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              conv_rhs =>
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.getElem_singleton]
              have h5 : (W_left ++ pre ++ [ch] ++ suf ++ W_right)[W_left.length + pre.length]'(by
                  simp) = ch := by
                rw [List.getElem_append_left (by simp),
                  List.getElem_append_left (by simp),
                  List.getElem_append_right (by simp)]
                simp
              conv_rhs => rw [← h5]
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hmod']
  have hwrap : pre ++ toList (FreeSemigroup.of ch *
        powPNat (cyclicProd (FreeSemigroup.of ∘ a') idx') p) ++ suf =
      toList (u i * powPNat (cyclicProd u i) p) := by
    rw [toList_mul, toList_of, powPNat_eq_powSucc, toList_powSucc, toList_mul, powPNat_eq_powSucc,
      toList_powSucc, hcyc_a_list, hcyc_u_list]
    have hp1 : p.val - 1 + 1 = p.val := Nat.sub_add_cancel p.pos
    rw [hp1]
    have hrot_id : ∀ m : ℕ,
        pre ++ ([ch] ++ List.flatten
          (List.replicate m (suf ++ W_right ++ W_left ++ pre ++ [ch]))) ++ suf =
        (pre ++ [ch] ++ suf) ++
          List.flatten (List.replicate m (W_right ++ W_left ++ (pre ++ [ch] ++ suf))) := by
      intro m
      induction m with
      | zero => simp [List.append_assoc]
      | succ m ihm =>
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
          List.replicate_succ', List.flatten_append, List.flatten_singleton]
        have h1 : pre ++ ([ch] ++ (List.flatten
            (List.replicate m (suf ++ W_right ++ W_left ++ pre ++ [ch])) ++
            (suf ++ W_right ++ W_left ++ pre ++ [ch]))) ++ suf =
          (pre ++ ([ch] ++ List.flatten
            (List.replicate m (suf ++ W_right ++ W_left ++ pre ++ [ch]))) ++ suf) ++
            (W_right ++ W_left ++ (pre ++ [ch] ++ suf)) := by
          simp only [List.append_assoc]
        rw [h1, ihm]
        simp only [List.append_assoc]
    rw [hui_split]
    exact hrot_id p.val
  refine ⟨i, p, ?_⟩
  rw [hch_eq] at hle_idx
  have hfin := leSigma_append (leSigma_append (leSigma_refl σ pre) hle_idx) (leSigma_refl σ suf)
  rwa [← hui_split, hwrap] at hfin

private theorem letter_cyclic_of_wqo {A : Type v}
    (σ : FreeSemigroup A →ₙ* S) (hwqo : WellQuasiOrdered (leSigma σ)) :
    ∀ (m : ℕ) (a : Fin (m + 1) → A),
      ∃ (i : Fin (m + 1)) (p : ℕ+),
        leSigma σ [a i]
          (toList (FreeSemigroup.of (a i) * powPNat (cyclicProd (FreeSemigroup.of ∘ a) i) p)) := by
  intro m a
  let φ : FreeSemigroup (Fin (m + 1)) →ₙ* S := σ.comp (FreeSemigroup.map a)
  have hφ_unav : IsUnavoidable (oneSidedLang φ) :=
    isUnavoidable_oneSidedLang_of_wellQuasiOrdered φ (wellQuasiOrdered_leSigma_comp_map σ a hwqo)
  let w : FreeSemigroup (Fin (m + 1)) :=
    subprod (fun x : Fin (m + 1) ↦ FreeSemigroup.of x) 0 m (Nat.zero_le m) (Nat.lt_succ_self m)
  obtain ⟨pos, p, hp_pos, hmatch⟩ :=
    exists_full_period_match_of_unavoidable_oneSidedLang φ hφ_unav w
  have hw_len : w.length = m + 1 := by
    rw [← length_toList]
    simpa [w] using congrArg List.length
      (toList_subprod_of (fun x : Fin (m + 1) ↦ x) 0 m (Nat.zero_le m) (Nat.lt_succ_self m))
  let i : Fin (m + 1) := ⟨pos % (m + 1), Nat.mod_lt pos (Nat.succ_pos m)⟩
  have hper_i : periodicOmega w pos = i := by
    have hw_list : toList w = List.finRange (m + 1) := by
      simpa [w] using
        toList_subprod_of (fun x : Fin (m + 1) ↦ x) 0 m (Nat.zero_le m) (Nat.lt_succ_self m)
    have h1 : (toList w)[pos % w.length]? = some (periodicOmega w pos) := by
      rw [periodicOmega_apply,
        List.getElem?_eq_getElem (by rw [length_toList]; exact Nat.mod_lt pos (Nat.succ_pos _))]
      rfl
    rw [hw_len, hw_list,
      List.getElem?_eq_getElem (by
        simp only [List.length_finRange]; exact Nat.mod_lt pos (Nat.succ_pos m))] at h1
    simp only [List.getElem_finRange, Option.some.injEq] at h1
    exact h1.symm
  have hseg_mod : periodicSeg w pos (p * w.length) = periodicSeg w i.val (p * (m + 1)) := by
    rw [hw_len, ← periodicSeg_mod w pos (p * (m + 1)), hw_len]
  rw [hper_i, hseg_mod] at hmatch
  let p' : ℕ+ := ⟨p, hp_pos⟩
  have hseg_eq := periodicSeg_tuple_eq (fun x : Fin (m + 1) ↦ x) i p'
  dsimp only at hseg_eq
  change φ (FreeSemigroup.of i) ≤ φ (periodicSeg w i.val (p'.val * (m + 1))) at hmatch
  rw [hseg_eq] at hmatch
  refine ⟨i, p', ?_⟩
  rw [leSigma_singleton_toList]
  have hmap_cyc : FreeSemigroup.map a (cyclicProd (FreeSemigroup.of ∘ fun x ↦ x) i) =
      cyclicProd (FreeSemigroup.of ∘ a) i := by
    rw [map_cyclicProd]
    rfl
  change σ (FreeSemigroup.map a (FreeSemigroup.of i)) ≤
    σ (FreeSemigroup.map a
      (FreeSemigroup.of i * powPNat (cyclicProd (FreeSemigroup.of ∘ fun x ↦ x) i) p')) at hmatch
  simpa [map_mul, map_powPNat, hmap_cyc] using hmatch

/-- Universe-polymorphic helper: if ANY surjective homomorphism `σ : A^+ → S` from an alphabet `A`
induces a WQO `≤_σ`, then `S` satisfies condition `(v)` of Theorem `th:ekvivalentni-podminky`. -/
theorem cyclic_pow_of_surjective_wqo {A : Type v}
    (σ : FreeSemigroup A →ₙ* S) (hsurj : Function.Surjective σ)
    (hwqo : WellQuasiOrdered (leSigma σ)) :
    ∀ (n : ℕ) (s : Fin (n + 1) → S),
      ∃ (i : Fin (n + 1)) (p : ℕ+), s i ≤ s i * powPNat (cyclicProd s i) p := by
  have hii := letter_cyclic_of_wqo σ hwqo
  intro n s
  choose u hu using fun k ↦ hsurj (s k)
  obtain ⟨i, p, hle⟩ := pow_cycle_of_leSigma_letter σ u hii
  refine ⟨i, p, ?_⟩
  have h1 := leSigma_map_le hle
  rw [map_mul, map_powPNat, map_cyclicProd] at h1
  have hcomp : σ ∘ u = s := funext hu
  rwa [hu i, hcomp] at h1

end EquivalentConditions

/-- **Theorem `th:ekvivalentni-podminky`** (`main.tex:662-680`): Equivalence of conditions
`(i)`–`(vi)` characterizing congeniality of a finite ordered semigroup `S`. -/
theorem congenial_tfae (S : Type u) [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] [Finite S] :
    List.TFAE
      [∃ (A : Type u) (_ : Finite A) (σ : FreeSemigroup A →ₙ* S),
          Function.Surjective σ ∧ WellQuasiOrdered (leSigma σ),
       ∃ (A : Type u) (_ : Finite A) (σ : FreeSemigroup A →ₙ* S),
          Function.Surjective σ ∧
          ∀ (n : ℕ) (a : Fin (n + 1) → A), ∃ (i : Fin (n + 1)) (p : ℕ+),
            leSigma σ [a i]
              (toList (FreeSemigroup.of (a i) * powPNat (cyclicProd (FreeSemigroup.of ∘ a) i) p)),
       ∃ (A : Type u) (_ : Finite A) (σ : FreeSemigroup A →ₙ* S),
          Function.Surjective σ ∧
          ∀ (n : ℕ) (u : Fin (n + 1) → FreeSemigroup A), ∃ (i : Fin (n + 1)) (p : ℕ+),
            leSigma σ (toList (u i)) (toList (u i * powPNat (cyclicProd u i) p)),
       ∃ (A : Type u) (_ : Finite A) (σ : FreeSemigroup A →ₙ* S),
          Function.Surjective σ ∧
          ∀ (n : ℕ) (u : Fin (n + 1) → FreeSemigroup A), ∃ (i : Fin (n + 1)) (p : ℕ+),
            σ (u i) ≤ σ (u i * powPNat (cyclicProd u i) p),
       ∀ (n : ℕ) (s : Fin (n + 1) → S), ∃ (i : Fin (n + 1)) (p : ℕ+),
          s i ≤ s i * powPNat (cyclicProd s i) p,
       IsCongenial S] := by
  tfae_have 1 → 2 := by
    rintro ⟨A, _, σ, hsurj, hwqo⟩
    exact ⟨A, inferInstance, σ, hsurj, letter_cyclic_of_wqo σ hwqo⟩
  tfae_have 2 → 3 := by
    rintro ⟨A, _, σ, hsurj, hii⟩
    exact ⟨A, inferInstance, σ, hsurj, fun n u ↦ pow_cycle_of_leSigma_letter σ u hii⟩
  tfae_have 3 → 4 := by
    rintro ⟨A, _, σ, hsurj, hiii⟩
    refine ⟨A, inferInstance, σ, hsurj, fun n u ↦ ?_⟩
    obtain ⟨i, p, hle⟩ := hiii n u
    exact ⟨i, p, leSigma_map_le hle⟩
  tfae_have 4 → 5 := by
    rintro ⟨A, _, σ, hsurj, hiv⟩ n s
    choose u hu using fun k ↦ hsurj (s k)
    obtain ⟨i, p, hle⟩ := hiv n u
    refine ⟨i, p, ?_⟩
    rw [map_mul, map_powPNat, map_cyclicProd] at hle
    have hcomp : σ ∘ u = s := funext hu
    rwa [hu i, hcomp] at hle
  tfae_have 5 → 6 := by
    intro hv
    rw [isCongenial_iff_eval, wellQuasiOrdered_leSigma_iff_isUnavoidable_twoSidedLang]
    by_contra hnot
    obtain ⟨u, hu⟩ := (exists_avoiding_twoSidedLang_iff_periodic (evalHom S)).mp hnot
    let n := u.length - 1
    have hu_len : u.length = n + 1 := by
      have : 1 ≤ u.length := Nat.succ_le_succ (Nat.zero_le _)
      omega
    let s : Fin (n + 1) → S :=
      fun t ↦ (toList u)[t.val]'(by rw [length_toList, hu_len]; exact t.isLt)
    have hu_eq : u =
        subprod (fun t ↦ FreeSemigroup.of (s t)) 0 n (Nat.zero_le n) (Nat.lt_succ_self n) := by
      apply toList_injective
      rw [toList_subprod_of]
      apply List.ext_getElem
      · simp [length_toList, hu_len]
      · intro k hk₁ hk₂
        simp [s]
    obtain ⟨i, p, hle⟩ := hv n s
    let w := periodicSeg u i.val (p.val * (n + 1))
    have hw_eq : w = FreeSemigroup.of (s i) * powPNat (cyclicProd (FreeSemigroup.of ∘ s) i) p := by
      have h1 := periodicSeg_tuple_eq s i p
      dsimp only at h1
      rwa [← hu_eq] at h1
    have hw_eval : evalHom S w = s i * powPNat (cyclicProd s i) p := by
      rw [hw_eq, map_mul, evalHom_of, map_powPNat, map_cyclicProd]
      rfl
    have hw_len : 2 ≤ w.length := by
      rw [length_periodicSeg]
      have : 1 ≤ p.val * (n + 1) := Nat.mul_pos p.pos (Nat.succ_pos n)
      omega
    have hw_fl : firstLetter w = s i := by
      rw [firstLetter_periodicSeg, periodicOmega_apply]
      simp only [s]
      congr 1
      rw [hu_len, Nat.mod_eq_of_lt i.isLt]
    have hw_ll : lastLetter w = s i := by
      rw [lastLetter_periodicSeg]
      have hper_eq : i.val + p.val * (n + 1) = i.val + p.val * u.length := by rw [hu_len]
      rw [hper_eq, periodicOmega_add_mul_length, periodicOmega_apply]
      simp only [s]
      congr 1
      rw [hu_len, Nat.mod_eq_of_lt i.isLt]
    have hw_mem : toList w ∈ twoSidedLang (evalHom S) := by
      rw [mem_twoSidedLang_iff]
      refine ⟨w, hw_len, rfl, hw_fl.trans hw_ll.symm, ?_⟩
      rw [hw_fl, evalHom_of, hw_eval]
      exact hle
    have hw_fac : IsFactorOfOmega (toList w) (periodicOmega u) := by
      rw [isFactorOfOmega_iff]
      refine ⟨i.val, ?_⟩
      have hlen_w : (toList w).length = p.val * (n + 1) + 1 := by
        rw [length_toList, length_periodicSeg]
      rw [hlen_w, toList_periodicSeg, Nat.add_assoc]
    exact hu (toList w) hw_mem hw_fac
  tfae_have 6 → 1 := by
    intro hcong
    exact ⟨S, inferInstance, evalHom S, evalHom_surjective S, (isCongenial_iff_eval S).mp hcong⟩
  tfae_finish

section EquivalentConditions

variable {S : Type u} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- **Corollary `cor:nezavislost`** (`main.tex:732-737`): For any alphabet `A` (in any
universe) and any surjective homomorphism `σ : A^+ → S` onto a finite ordered semigroup `S`,
`≤_σ` is a WQO if and only if `S` is congenial. -/
theorem wellQuasiOrdered_leSigma_iff_isCongenial_of_surjective [Finite S]
    {A : Type v} (σ : FreeSemigroup A →ₙ* S) (hsurj : Function.Surjective σ) :
    WellQuasiOrdered (leSigma σ) ↔ IsCongenial S := by
  constructor
  · intro hwqo
    exact ((congenial_tfae S).out 5 6).mp (cyclic_pow_of_surjective_wqo σ hsurj hwqo)
  · intro hcong
    exact hcong.wellQuasiOrdered_leSigma σ

/-- Helper for Corollary `cor:pologrupove` (`main.tex:1046-1055`): in a finite ordered semigroup,
`∃ p : ℕ+, s ≤ s * x^p` is equivalent to `s ≤ s * x^ω`. -/
theorem exists_le_mul_powPNat_iff_le_mul_omegaPow [Finite S] (s x : S) :
    (∃ p : ℕ+, s ≤ s * powPNat x p) ↔ s ≤ s * omegaPow x := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow x
    have hiter : ∀ m : ℕ, s ≤ s * powSucc (powPNat x p) m := by
      intro m
      induction m with
      | zero => exact hp
      | succ m ih =>
        rw [powSucc_succ, ← mul_assoc]
        exact le_trans hp (mul_le_mul' ih (le_refl (powPNat x p)))
    have hkp := hiter (k.val - 1)
    have heq : powSucc (powPNat x p) (k.val - 1) = omegaPow x := by
      change powPNat (powPNat x p) k = omegaPow x
      rw [powPNat_mul, mul_comm, ← powPNat_mul, hk,
        powPNat_eq_of_isIdempotentElem (omegaPow_isIdempotentElem x)]
    rwa [heq] at hkp
  · intro h
    obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow x
    exact ⟨k, hk.symm ▸ h⟩

/-- **Corollary `cor:pologrupove`** (`main.tex:742-748`, Appendix `main.tex:1038-1056`):
A finite ordered semigroup `S` is congenial if and only if for every `n ≥ 1` and
`s_1, ..., s_n ∈ S`, there exists `i` with `s_i ≤ s_i * (s_{i+1} ... s_n s_1 ... s_i)^ω`. -/
theorem isCongenial_iff_forall_cyclic_omegaPow [Finite S] :
    IsCongenial S ↔
      ∀ (n : ℕ) (s : Fin (n + 1) → S),
        ∃ i : Fin (n + 1), s i ≤ s i * omegaPow (cyclicProd s i) := by
  have h56 : (∀ (n : ℕ) (s : Fin (n + 1) → S),
      ∃ (i : Fin (n + 1)) (p : ℕ+), s i ≤ s i * powPNat (cyclicProd s i) p) ↔ IsCongenial S :=
    (congenial_tfae S).out 5 6
  rw [← h56]
  constructor
  · intro h n s
    obtain ⟨i, p, hle⟩ := h n s
    exact ⟨i, (exists_le_mul_powPNat_iff_le_mul_omegaPow (s i) (cyclicProd s i)).mp ⟨p, hle⟩⟩
  · intro h n s
    obtain ⟨i, hle⟩ := h n s
    obtain ⟨p, hp⟩ := (exists_le_mul_powPNat_iff_le_mul_omegaPow (s i) (cyclicProd s i)).mpr hle
    exact ⟨i, p, hp⟩

end EquivalentConditions

/-- Condition `(1)` from Section 3 (`main.tex:354`):
`∀ s t ∈ S, s ≤ (s * t)^ω * s ∨ t ≤ t * (s * t)^ω`. -/
def SatisfiesCond1 (S : Type*) [Semigroup S] [PartialOrder S] [Finite S] : Prop :=
  ∀ s t : S, s ≤ omegaPow (s * t) * s ∨ t ≤ t * omegaPow (s * t)

/-- Characterization of `SatisfiesCond1`. -/
theorem satisfiesCond1_iff (S : Type*) [Semigroup S] [PartialOrder S] [Finite S] :
    SatisfiesCond1 S ↔ ∀ s t : S, s ≤ omegaPow (s * t) * s ∨ t ≤ t * omegaPow (s * t) := by rfl

section EquivalentConditions

variable {S : Type u} [Semigroup S] [PartialOrder S] [MulLeftMono S] [MulRightMono S]

/-- **Proposition `p:(1)`** (`main.tex:359-361`, Appendix `main.tex:831-869`):
Every finite congenial ordered semigroup satisfies condition `(1)`. -/
theorem satisfiesCond1_of_isCongenial [Finite S] (hS : IsCongenial S) : SatisfiesCond1 S := by
  intro s t
  let pair : Fin 2 → S := fun k ↦ if k.val = 0 then s else t
  obtain ⟨i, hi⟩ := (isCongenial_iff_forall_cyclic_omegaPow (S := S)).mp hS 1 pair
  match i with
  | ⟨0, _⟩ =>
    left
    have hc : cyclicProd pair 0 = t * s := cyclicProd_two_zero pair
    change s ≤ s * omegaPow (cyclicProd pair 0) at hi
    rw [hc, ← mul_omegaPow_assoc] at hi
    exact hi
  | ⟨1, _⟩ =>
    right
    have hc : cyclicProd pair 1 = s * t := cyclicProd_two_one pair
    change t ≤ t * omegaPow (cyclicProd pair 1) at hi
    rw [hc] at hi
    exact hi

omit [MulLeftMono S] [MulRightMono S] in
/-- Consequence noted at `main.tex:357`: every semigroup satisfying condition `(1)` also satisfies
`s ≤ s^ω * s` (i.e. `s ≤ s^(ω + 1)`). -/
theorem le_omegaPow_mul_self_of_satisfiesCond1 [Finite S] (h : SatisfiesCond1 S) (s : S) :
    s ≤ omegaPow s * s := by
  have hss := h s s
  have h2 : omegaPow (s * s) = omegaPow s := by
    have : s * s = powPNat s 2 := rfl
    rw [this, omegaPow_powPNat]
  rw [h2, omegaPow_mul_comm] at hss
  rcases hss with h1 | h1
  · rwa [omegaPow_mul_comm]
  · rwa [omegaPow_mul_comm]

end EquivalentConditions

end Papers.arxiv_2203_06535
