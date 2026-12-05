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
import CslibFrontier.Logics.Propositional.CNF.Parity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-!
# Upper Bounds on CNF Encodings of Parity

This module formalizes the block-partition CNF encoding of `PARₙ` with `s` non-deterministic
variables from Section 1.1 (Equation (1)) of *CNF Encodings of Parity*
(`doi:10.4230/LIPIcs.MFCS.2022.47`).

## Main definitions

* `Papers.lipics_mfcs_2022_47.parityBlockEncoding`: the Equation (1) CNF encoding of `PARₙ`
  using `s` non-deterministic variables by partitioning `Fin n` into `s + 1` balanced blocks.

## Main results

* `Papers.lipics_mfcs_2022_47.isCNFEncoding_parityBlockEncoding`: `parityBlockEncoding n s`
  encodes `PARₙ` for every `n ≥ 1` and `s : ℕ`.
* `Papers.lipics_mfcs_2022_47.length_parityBlockEncoding_le`: the clause-count upper bound
  `m ≤ (s + 1) * 2 ^ (⌈n / (s + 1)⌉ + 1)` and `m ≤ 4 * (s + 1) * 2 ^ (n / (s + 1))`.
* `Papers.lipics_mfcs_2022_47.width_parityBlockEncoding_le`: the clause-width upper bound
  `k ≤ 2 + ⌈n / (s + 1)⌉` and `k ≤ 3 + n / (s + 1)`.
* `Papers.lipics_mfcs_2022_47.exists_cnfEncoding_parity_linear`: unlimited non-determinism
  upper bound `m ≤ 4 * n` (with `s = n - 1` auxiliary variables and width at most `3`).
-/

public section

namespace Papers.lipics_mfcs_2022_47

open Cslib Cslib.Logic.PL Finset

/-! ### Helper bound for `CNF.parityOnEq` -/

/-- Exact clause count of `CNF.parityOnEq B c` when `B` is nonempty: `2 ^ (#B - 1)`. -/
private theorem length_parityOnEq_eq_of_nonempty {V : Type*} [DecidableEq V] {B : Finset V}
    (hB : B.Nonempty) (c : Bool) : (CNF.parityOnEq B c).length = 2 ^ (#B - 1) := by
  rw [CNF.parityOnEq, List.length_map, Finset.length_toList]
  have hbij :
      #{A ∈ B.powerset | parityOn B (fun i ↦ decide (i ∈ A)) ≠ c} =
        #{x : B → Bool | parityOn (Finset.univ : Finset B) x = !c} := by
    refine Finset.card_bij (fun A _ ↦ fun i : B ↦ decide (i.1 ∈ A)) ?_ ?_ ?_
    · intro A hA
      have hne : parityOn B (fun i ↦ decide (i ∈ A)) ≠ c := (Finset.mem_filter.mp hA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsum : parityOn (Finset.univ : Finset B) (fun i : B ↦ decide (i.1 ∈ A)) =
          parityOn B (fun i ↦ decide (i ∈ A)) := by
        simp only [parityOn_eq_sum]
        exact Finset.sum_attach B (fun i ↦ decide (i ∈ A))
      rw [hsum]
      cases h : parityOn B (fun i ↦ decide (i ∈ A)) <;> cases c <;> simp_all
    · intro A₁ hA₁ A₂ hA₂ heq
      have hsub₁ : A₁ ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
      have hsub₂ : A₂ ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
      ext a
      constructor
      · intro ha
        have := congrFun heq ⟨a, hsub₁ ha⟩
        simpa [ha] using this
      · intro ha
        have := congrFun heq ⟨a, hsub₂ ha⟩
        simpa [ha] using this
    · intro x hx
      have hxp : parityOn (Finset.univ : Finset B) x = !c := (Finset.mem_filter.mp hx).2
      refine ⟨(B.attach.filter fun j ↦ x j = true).image Subtype.val, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ ?_, ?_⟩
        · obtain ⟨⟨a', ha'⟩, -, rfl⟩ := Finset.mem_image.mp ha
          exact ha'
        · have hsum : parityOn B (fun i ↦
              decide (i ∈ (B.attach.filter fun j ↦ x j = true).image Subtype.val)) =
              parityOn (Finset.univ : Finset B) x := by
            simp only [parityOn_eq_sum]
            rw [← Finset.sum_attach B]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            cases hi : x i <;> simp [hi]
          rw [hsum, hxp]
          cases c <;> decide
      · funext ⟨a, ha⟩
        cases hx' : x ⟨a, ha⟩ <;> simp [hx', ha]
  rw [hbij]
  have hnonempty : (Finset.univ : Finset B).Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨⟨b, hb⟩, Finset.mem_univ _⟩
  rw [card_filter_parityOn_eq hnonempty (!c), Fintype.card_coe]

/-- For every finite set `B`, `CNF.parityOnEq B c` has at most `2 ^ (#B - 1)` clauses. -/
private theorem length_parityOnEq_le_two_pow_pred {V : Type*} [DecidableEq V] (B : Finset V)
    (c : Bool) : (CNF.parityOnEq B c).length ≤ 2 ^ (#B - 1) := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · cases c <;> simp [CNF.parityOnEq, parityOn_eq_sum]
  · exact (length_parityOnEq_eq_of_nonempty hB c).le

/-! ### Balanced block partition of `Fin n` into `s + 1` blocks -/

/-- The `j`-th block of the modulo partition of `Fin n` into `s + 1` balanced blocks. -/
private def parityBlock (n s : ℕ) (j : Fin (s + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val % (s + 1) = j.val

private theorem pairwiseDisjoint_parityBlock (n s : ℕ) :
    ((Finset.univ : Finset (Fin (s + 1))) : Set (Fin (s + 1))).PairwiseDisjoint
      (parityBlock n s) := by
  intro j _ j' _ hne
  refine Finset.disjoint_left.mpr fun i hi hi' ↦ hne (Fin.ext ?_)
  exact ((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hi').2

private theorem biUnion_parityBlock (n s : ℕ) :
    Finset.univ.biUnion (parityBlock n s) = (Finset.univ : Finset (Fin n)) := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, parityBlock, Finset.mem_filter,
    iff_true]
  exact ⟨⟨i.val % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩, rfl⟩

private theorem card_parityBlock_le (n s : ℕ) (j : Fin (s + 1)) :
    #(parityBlock n s j) ≤ (n + s) / (s + 1) := by
  let q := (n + s) / (s + 1)
  have hlt : ∀ i ∈ parityBlock n s j, i.val / (s + 1) < q := by
    intro i _
    have hi : i.val < n := i.isLt
    have hmul : (i.val / (s + 1) + 1) * (s + 1) ≤ n + s := by
      have hdiv : i.val / (s + 1) * (s + 1) ≤ i.val := Nat.div_mul_le_self i.val (s + 1)
      rw [Nat.add_mul, one_mul]
      omega
    exact (Nat.lt_iff_add_one_le).mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos s)).mpr hmul)
  have hinj : Set.InjOn (fun i : Fin n ↦ i.val / (s + 1)) (parityBlock n s j) := by
    intro i hi i' hi' heq
    dsimp only at heq
    apply Fin.ext
    rw [← Nat.div_add_mod i.val (s + 1), ← Nat.div_add_mod i'.val (s + 1),
      heq, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hi').2]
  have hmaps : Set.MapsTo (fun i : Fin n ↦ i.val / (s + 1)) (parityBlock n s j)
      (Finset.range q) := fun i hi ↦ Finset.mem_range.mpr (hlt i hi)
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range q)

/-- The variable set for the `j`-th parity constraint in Equation (1). -/
private def blockConstraintVars (n s : ℕ) (j : Fin (s + 1)) : Finset (Fin n ⊕ Fin s) :=
  let detPart : Finset (Fin n ⊕ Fin s) := (parityBlock n s j).image Sum.inl
  let auxPart : Finset (Fin n ⊕ Fin s) :=
    (Finset.univ.filter fun r : Fin s ↦ r.val = j.val ∨ r.val + 1 = j.val).image Sum.inr
  detPart ∪ auxPart

private theorem card_blockConstraintVars_le (n s : ℕ) (j : Fin (s + 1)) :
    #(blockConstraintVars n s j) ≤ (n + s) / (s + 1) + 2 := by
  have hdet : #((parityBlock n s j).image (Sum.inl : Fin n → Fin n ⊕ Fin s)) ≤
      (n + s) / (s + 1) :=
    Finset.card_image_le.trans (card_parityBlock_le n s j)
  have haux :
      #((Finset.univ.filter fun r : Fin s ↦ r.val = j.val ∨ r.val + 1 = j.val).image
          (Sum.inr : Fin s → Fin n ⊕ Fin s)) ≤ 2 := by
    refine Finset.card_image_le.trans ?_
    have hsub : (Finset.univ.filter fun r : Fin s ↦ r.val = j.val ∨ r.val + 1 = j.val) ⊆
        (Finset.univ.filter fun r : Fin s ↦ r.val = j.val) ∪
          (Finset.univ.filter fun r : Fin s ↦ r.val + 1 = j.val) := by
      intro r hr
      rcases (Finset.mem_filter.mp hr).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have h1 : #(Finset.univ.filter fun r : Fin s ↦ r.val = j.val) ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦
        Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have h2 : #(Finset.univ.filter fun r : Fin s ↦ r.val + 1 = j.val) ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hdet haux)

/-- The target Boolean constant for the `j`-th parity constraint in Equation (1): `true` on the
last block (`j = s`) and `false` on all earlier blocks. -/
private def blockConstraintTarget (s : ℕ) (j : Fin (s + 1)) : Bool :=
  decide (j.val = s)

/-- The Equation (1) block-partition CNF encoding of `PARₙ` with `s` non-deterministic variables. -/
noncomputable def parityBlockEncoding (n s : ℕ) : CNF (Fin n ⊕ Fin s) :=
  (List.finRange (s + 1)).flatMap fun j ↦
    CNF.parityOnEq (blockConstraintVars n s j) (blockConstraintTarget s j)

private theorem parityOn_blockConstraintVars (n s : ℕ) (j : Fin (s + 1))
    (x : BitString n) (y : BitString s) :
    parityOn (blockConstraintVars n s j) (Sum.elim x y) =
      (parityOn (parityBlock n s j) x ^^
        parityOn (Finset.univ.filter fun r : Fin s ↦ r.val = j.val ∨ r.val + 1 = j.val) y) := by
  have hdisj : Disjoint ((parityBlock n s j).image (Sum.inl : Fin n → Fin n ⊕ Fin s))
      ((Finset.univ.filter fun r : Fin s ↦ r.val = j.val ∨ r.val + 1 = j.val).image
        (Sum.inr : Fin s → Fin n ⊕ Fin s)) := by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨_, -, h⟩ := Finset.mem_image.mp hv2
    cases h
  rw [blockConstraintVars, parityOn_union hdisj]
  congr 1
  · simp only [parityOn_eq_sum]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    rfl
  · simp only [parityOn_eq_sum]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    rfl

private theorem sum_aux_blocks_eq_zero (s : ℕ) (y : BitString s) :
    (∑ j : Fin (s + 1),
      parityOn (Finset.univ.filter fun r : Fin s ↦ r.val = j.val ∨ r.val + 1 = j.val) y) =
      false := by
  simp only [parityOn_eq_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [← Finset.sum_filter]
  have hpair :
      (Finset.univ.filter fun j : Fin (s + 1) ↦ r.val = j.val ∨ r.val + 1 = j.val) =
        {r.castSucc, r.succ} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  rw [hpair, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  exact BooleanRing.add_self (y r)

/-- **Equation (1) correctness**: `parityBlockEncoding n s` is a CNF encoding of `PARₙ` with `s`
non-deterministic variables. -/
theorem isCNFEncoding_parityBlockEncoding (n s : ℕ) :
    IsCNFEncoding (parity n) (parityBlockEncoding n s) := by
  rw [isCNFEncoding_iff]
  intro x
  have heval (y : BitString s) :
      (parityBlockEncoding n s).eval (Sum.elim x y) = true ↔
        ∀ j : Fin (s + 1),
          parityOn (blockConstraintVars n s j) (Sum.elim x y) = blockConstraintTarget s j := by
    simp [parityBlockEncoding, CNF.eval_flatMap_eq_true_iff, CNF.eval_parityOnEq_eq_true_iff]
  constructor
  · intro hx
    -- Set `y r` to the cumulative parity of the first `r + 1` blocks `0, ..., r`.
    let y : BitString s := fun r ↦
      ∑ k ∈ Finset.univ.filter (fun k : Fin (s + 1) ↦ k.val ≤ r.val),
        parityOn (parityBlock n s k) x
    refine ⟨y, (heval y).2 fun j ↦ ?_⟩
    rw [parityOn_blockConstraintVars]
    have haux_val :
        parityOn (Finset.univ.filter fun r : Fin s ↦ r.val = j.val ∨ r.val + 1 = j.val) y =
          ((if h : j.val < s then y ⟨j.val, h⟩ else false) ^^
            (if h : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false)) := by
      simp only [parityOn_eq_sum, ← Bool.add_eq_xor]
      have hdisj : Disjoint (Finset.univ.filter fun r : Fin s ↦ r.val = j.val)
          (Finset.univ.filter fun r : Fin s ↦ r.val + 1 = j.val) := by
        refine Finset.disjoint_left.mpr fun r h1 h2 ↦ ?_
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hunion :
          (Finset.univ.filter fun r : Fin s ↦ r.val = j.val ∨ r.val + 1 = j.val) =
            (Finset.univ.filter fun r : Fin s ↦ r.val = j.val) ∪
              (Finset.univ.filter fun r : Fin s ↦ r.val + 1 = j.val) := by
        ext r; simp
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · split_ifs with h
        · have heq : (Finset.univ.filter fun r : Fin s ↦ r.val = j.val) = {⟨j.val, h⟩} := by
            ext r; simp [Fin.ext_iff]
          rw [heq, Finset.sum_singleton]
        · have hempty : (Finset.univ.filter fun r : Fin s ↦ r.val = j.val) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [hempty, Finset.sum_empty]; rfl
      · split_ifs with h
        · have heq :
              (Finset.univ.filter fun r : Fin s ↦ r.val + 1 = j.val) =
                {⟨j.val - 1, by omega⟩} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [heq, Finset.sum_singleton]
        · have hempty : (Finset.univ.filter fun r : Fin s ↦ r.val + 1 = j.val) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [hempty, Finset.sum_empty]; rfl
    rw [haux_val]
    have hsplit (j : Fin (s + 1)) (hpos : 0 < j.val) :
        (Finset.univ.filter fun k : Fin (s + 1) ↦ k.val ≤ j.val) =
          insert j (Finset.univ.filter fun k : Fin (s + 1) ↦ k.val ≤ j.val - 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem (j : Fin (s + 1)) (hpos : 0 < j.val) :
        j ∉ (Finset.univ.filter fun k : Fin (s + 1) ↦ k.val ≤ j.val - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      omega
    by_cases hlt : j.val < s
    · have htarget : blockConstraintTarget s j = false := by
        simp [blockConstraintTarget, Nat.ne_of_lt hlt]
      rw [htarget]
      simp only [hlt, ↓reduceDIte]
      by_cases hpos : 0 < j.val
      · simp only [hpos, ↓reduceDIte]
        dsimp only [y]
        rw [hsplit j hpos, Finset.sum_insert (hnotmem j hpos)]
        simp only [← Bool.add_eq_xor]
        rw [← add_assoc, ← add_assoc, BooleanRing.add_self, zero_add, BooleanRing.add_self]
        rfl
      · have hj0 : j.val = 0 := by omega
        simp only [hpos, ↓reduceDIte]
        dsimp only [y]
        have hsing : (Finset.univ.filter fun k : Fin (s + 1) ↦ k.val ≤ j.val) = {j} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hsing, Finset.sum_singleton, Bool.xor_false, Bool.xor_self]
    · have hjs : j.val = s := by omega
      have htarget : blockConstraintTarget s j = true := by
        simp [blockConstraintTarget, hjs]
      rw [htarget]
      simp only [hlt, ↓reduceDIte, Bool.false_xor]
      have hall : parity n x = ∑ k : Fin (s + 1), parityOn (parityBlock n s k) x := by
        change parityOn Finset.univ x = _
        rw [← biUnion_parityBlock n s, parityOn_biUnion (pairwiseDisjoint_parityBlock n s),
          parityOn_eq_sum]
      by_cases hpos : 0 < j.val
      · simp only [hpos, ↓reduceDIte]
        dsimp only [y]
        have huniv : (Finset.univ : Finset (Fin (s + 1))) =
            insert j (Finset.univ.filter fun k : Fin (s + 1) ↦ k.val ≤ j.val - 1) := by
          ext k
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
            true_iff]
          omega
        rw [huniv, Finset.sum_insert (hnotmem j hpos)] at hall
        rw [← Bool.add_eq_xor, ← hall, hx]
      · have hs0 : s = 0 := by omega
        simp only [hpos, ↓reduceDIte, Bool.xor_false]
        have hsing : (Finset.univ : Finset (Fin (s + 1))) = {j} := by
          ext k
          simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, true_iff]
          omega
        rw [hsing, Finset.sum_singleton] at hall
        rw [← hall, hx]
  · rintro ⟨y, hy⟩
    have hall := (heval y).1 hy
    have hsum : (∑ j : Fin (s + 1), parityOn (blockConstraintVars n s j) (Sum.elim x y)) =
        ∑ j : Fin (s + 1), blockConstraintTarget s j :=
      Finset.sum_congr rfl fun j _ ↦ hall j
    have hrhs : (∑ j : Fin (s + 1), blockConstraintTarget s j) = true := by
      rw [Finset.sum_eq_single (Fin.last s)]
      · simp [blockConstraintTarget]
      · intro j _ hne
        have : j.val ≠ s := fun h ↦ hne (Fin.ext h)
        simp [blockConstraintTarget, this]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlhs : (∑ j : Fin (s + 1), parityOn (blockConstraintVars n s j) (Sum.elim x y)) =
        parity n x := by
      have h1 : ∀ j : Fin (s + 1), parityOn (blockConstraintVars n s j) (Sum.elim x y) =
          parityOn (parityBlock n s j) x +
            parityOn (Finset.univ.filter fun r : Fin s ↦ r.val = j.val ∨ r.val + 1 = j.val) y :=
        fun j ↦ (parityOn_blockConstraintVars n s j x y).trans (Bool.add_eq_xor _ _).symm
      rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib, sum_aux_blocks_eq_zero,
        show false = (0 : Bool) from rfl, add_zero]
      change _ = parityOn Finset.univ x
      rw [← biUnion_parityBlock n s, parityOn_biUnion (pairwiseDisjoint_parityBlock n s),
        parityOn_eq_sum]
    rw [hlhs, hrhs] at hsum
    exact hsum

/-- **Clause-count upper bound** (Section 1.1): `parityBlockEncoding n s` has at most
`(s + 1) * 2 ^ ((n + s) / (s + 1) + 1)` clauses (where `(n + s) / (s + 1) = ⌈n / (s + 1)⌉`). -/
theorem length_parityBlockEncoding_le_nat (n s : ℕ) :
    (parityBlockEncoding n s).length ≤ (s + 1) * 2 ^ ((n + s) / (s + 1) + 1) := by
  rw [parityBlockEncoding, List.length_flatMap]
  have hle : ∀ j ∈ List.finRange (s + 1),
      (CNF.parityOnEq (blockConstraintVars n s j) (blockConstraintTarget s j)).length ≤
        2 ^ ((n + s) / (s + 1) + 1) := by
    intro j _
    refine (length_parityOnEq_le_two_pow_pred _ _).trans ?_
    refine Nat.pow_le_pow_right (by omega) ?_
    exact Nat.sub_le_iff_le_add.mpr (by have := card_blockConstraintVars_le n s j; omega)
  have hsum :
      ((List.finRange (s + 1)).map fun j ↦
          (CNF.parityOnEq (blockConstraintVars n s j) (blockConstraintTarget s j)).length).sum ≤
        ((List.finRange (s + 1)).map fun _ ↦ 2 ^ ((n + s) / (s + 1) + 1)).sum := by
    have hfor : ∀ l : List (Fin (s + 1)),
        (l.map fun j ↦
            (CNF.parityOnEq (blockConstraintVars n s j) (blockConstraintTarget s j)).length).sum ≤
          (l.map fun _ ↦ 2 ^ ((n + s) / (s + 1) + 1)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons j rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hle j (List.mem_finRange j)) ih
    exact hfor (List.finRange (s + 1))
  refine hsum.trans_eq ?_
  simp [List.map_const', List.sum_replicate, smul_eq_mul]

/-- **Real-valued clause-count upper bound** (Section 1.1):
`m ≤ 4 * (s + 1) * 2 ^ (n / (s + 1))`. -/
theorem length_parityBlockEncoding_le (n s : ℕ) :
    ((parityBlockEncoding n s).length : ℝ) ≤
      4 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
  have hnat : ((parityBlockEncoding n s).length : ℝ) ≤
      ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((n + s) / (s + 1) + 1) := by
    exact_mod_cast length_parityBlockEncoding_le_nat n s
  refine hnat.trans ?_
  have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hdiv : (((n + s) / (s + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((s + 1 : ℕ) : ℝ) + 1 := by
    have hmul : ((n + s) / (s + 1)) * (s + 1) ≤ n + s := Nat.div_mul_le_self _ _
    have hmulR : (((n + s) / (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ (n : ℝ) + s := by
      exact_mod_cast hmul
    have : (((n + s) / (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) ≤
        ((n : ℝ) / ((s + 1 : ℕ) : ℝ) + 1) * ((s + 1 : ℕ) : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hspos.ne', one_mul]
      push_cast at hmulR ⊢
      linarith
    exact le_of_mul_le_mul_right this hspos
  have hexp : (((n + s) / (s + 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ) / ((s + 1 : ℕ) : ℝ) + 2 := by
    push_cast at hdiv ⊢
    linarith
  have hpow : (2 : ℝ) ^ ((n + s) / (s + 1) + 1) ≤
      4 * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (((n + s) / (s + 1) + 1 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ) + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_add two_pos _ _
      _ = 4 * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) := by norm_num; ring
  calc ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((n + s) / (s + 1) + 1)
      ≤ ((s + 1 : ℕ) : ℝ) * (4 * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow hspos.le
    _ = 4 * ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℕ) : ℝ)) := by ring

/-- **Clause-width upper bound** (Section 1.1): every clause of `parityBlockEncoding n s` has
width at most `2 + ⌈n / (s + 1)⌉`. -/
theorem width_parityBlockEncoding_le_nat (n s : ℕ) :
    ∀ c ∈ parityBlockEncoding n s, c.length ≤ 2 + (n + s) / (s + 1) := by
  intro c hc
  obtain ⟨j, -, hc⟩ := List.mem_flatMap.mp hc
  rw [CNF.length_of_mem_parityOnEq hc]
  have := card_blockConstraintVars_le n s j
  omega

/-- **Real-valued clause-width upper bound** (Section 1.1): every clause of
`parityBlockEncoding n s` has width at most `3 + n / (s + 1)`. -/
theorem width_parityBlockEncoding_le (n s : ℕ) :
    ∀ c ∈ parityBlockEncoding n s, (c.length : ℝ) ≤ 3 + (n : ℝ) / ((s + 1 : ℕ) : ℝ) := by
  intro c hc
  have hnat : (c.length : ℝ) ≤ 2 + (((n + s) / (s + 1) : ℕ) : ℝ) := by
    exact_mod_cast width_parityBlockEncoding_le_nat n s c hc
  have hspos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hmulR : (((n + s) / (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ (n : ℝ) + s := by
    exact_mod_cast Nat.div_mul_le_self (n + s) (s + 1)
  have hdiv : (((n + s) / (s + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((s + 1 : ℕ) : ℝ) + 1 := by
    have : (((n + s) / (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) ≤
        ((n : ℝ) / ((s + 1 : ℕ) : ℝ) + 1) * ((s + 1 : ℕ) : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hspos.ne', one_mul]
      push_cast at hmulR ⊢
      linarith
    exact le_of_mul_le_mul_right this hspos
  linarith

/-- **Unlimited non-determinism upper bound** (Section 1.1): for every `n ≥ 1`, `PARₙ` has a CNF
encoding with `n - 1` auxiliary variables, at most `4 * n` clauses, and clause width at most
`3`. -/
theorem exists_cnfEncoding_parity_linear {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : CNF (Fin n ⊕ Fin (n - 1)),
      IsCNFEncoding (parity n) F ∧ F.length ≤ 4 * n ∧ ∀ c ∈ F, c.length ≤ 3 := by
  have hq : (n + (n - 1)) / (n - 1 + 1) = 1 := by
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [h1]
    exact Nat.le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  refine ⟨parityBlockEncoding n (n - 1), isCNFEncoding_parityBlockEncoding n (n - 1), ?_, ?_⟩
  · have hlen := length_parityBlockEncoding_le_nat n (n - 1)
    rw [hq, Nat.sub_add_cancel hn] at hlen
    omega
  · intro c hc
    have hw := width_parityBlockEncoding_le_nat n (n - 1) c hc
    rw [hq] at hw
    omega

end Papers.lipics_mfcs_2022_47

end
