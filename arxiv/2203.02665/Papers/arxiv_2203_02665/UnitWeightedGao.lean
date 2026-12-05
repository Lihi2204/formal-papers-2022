module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "On unit-weighted zero-sum constants of $\mathbb Z_n$", arXiv:2203.02665v2,
   https://arxiv.org/abs/2203.02665v2. Original paper copyright © 2022 Santanu Mondal, Krishnendu
   Paul, Shameek Paul, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02665.BinaryZeroSumSubsequences
public import Papers.arxiv_2203_02665.CExtremalPowerOfTwo

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Sequence Equivalence and Unit-Weighted Gao Constant (`arXiv:2203.02665`, Section 6)

This module formalizes the $A$-equivalence relation on sequences in $\mathbb Z_n$, invariance of
$E$- and $D$-extremality under $A$-equivalence, and the exact formula
$E_{U(n)}(n) = n + \Omega(n)$ for every positive integer $n$, from Section 6 of Santanu Mondal,
Krishnendu Paul, and Shameek Paul, *On unit-weighted zero-sum constants of $\mathbb Z_n$*
(`arXiv:2203.02665`), under standard Lean axioms.

## Main declarations

- **$A$-equivalence of sequences (Definition 6.1 & Remark 6.2)**:
  `AreEquiv` (`areEquiv_def`, `areEquiv_iff`, `AreEquiv.length_eq`, `areEquiv_refl`,
  `AreEquiv.symm`, `AreEquiv.trans`, `AreEquiv.of_perm`), `AreEquiv.isWeightedZeroSum_iff`,
  `AreEquiv.hasWeightedZeroSumSubseq_iff`, `AreEquiv.hasWeightedZeroSumSubseqOfLength_iff`,
  `AreEquiv.isEExtremal_iff`, `AreEquiv.isDExtremal_iff`.
- **Unit-weighted Gao constant (Theorem 6.3)**:
  `weightedGao_unitPowSet_one` ($E_{U(n)}(n) = n + \Omega(n)$ for every $n \ge 1$),
  `weightedGao_unitPowSet_one_pow_two`.

## Source correspondence

Corresponds to `main.tex`, Section 6 (lines 448–471):
- Definition 6.1 (lines 450–452): `AreEquiv`.
- Remark 6.2 (lines 454–456): `AreEquiv.isEExtremal_iff`, `AreEquiv.isDExtremal_iff`.
- Theorem 6.3 (`\label{en}`, lines 468–470): `weightedGao_unitPowSet_one`.
-/

public section

open scoped BigOperators ArithmeticFunction.Omega List

namespace Papers.arxiv_2203_02665

/-! ### 1. $A$-Equivalence of Sequences -/

section SequenceEquivalence

/-- Let `A` be a subgroup of `(ZMod n)ˣ`. Two sequences `S` and `T` in `ZMod n` are
**`A`-equivalent** if they have the same length and there exist a unit `c : (ZMod n)ˣ`,
a permutation `σ : Equiv.Perm (Fin S.length)`, and weights `a : Fin S.length → A` such that
`c * T[σ i] = a i * S[i]` for every `i : Fin S.length`. -/
def AreEquiv (n : ℕ) (A : Subgroup (ZMod n)ˣ) (S T : List (ZMod n)) : Prop :=
  ∃ hlen : S.length = T.length,
    ∃ (c : (ZMod n)ˣ) (σ : Equiv.Perm (Fin S.length)) (a : Fin S.length → A),
      ∀ i : Fin S.length,
        (c : ZMod n) * T[(σ i).cast hlen] = ((a i : (ZMod n)ˣ) : ZMod n) * S[i]

theorem areEquiv_def (n : ℕ) (A : Subgroup (ZMod n)ˣ) (S T : List (ZMod n)) :
    AreEquiv n A S T =
      (∃ hlen : S.length = T.length,
        ∃ (c : (ZMod n)ˣ) (σ : Equiv.Perm (Fin S.length)) (a : Fin S.length → A),
          ∀ i : Fin S.length,
            (c : ZMod n) * T[(σ i).cast hlen] = ((a i : (ZMod n)ˣ) : ZMod n) * S[i]) := by
  rw [AreEquiv]

@[grind =]
theorem areEquiv_iff {n : ℕ} {A : Subgroup (ZMod n)ˣ} {S T : List (ZMod n)} :
    AreEquiv n A S T ↔
      ∃ hlen : S.length = T.length,
        ∃ (c : (ZMod n)ˣ) (σ : Equiv.Perm (Fin S.length)) (a : Fin S.length → A),
          ∀ i : Fin S.length,
            (c : ZMod n) * T[(σ i).cast hlen] = ((a i : (ZMod n)ˣ) : ZMod n) * S[i] := by
  rw [areEquiv_def]

theorem AreEquiv.length_eq {n : ℕ} {A : Subgroup (ZMod n)ˣ} {S T : List (ZMod n)}
    (h : AreEquiv n A S T) : S.length = T.length :=
  (areEquiv_iff.mp h).1

theorem areEquiv_refl (n : ℕ) (A : Subgroup (ZMod n)ˣ) (S : List (ZMod n)) :
    AreEquiv n A S S :=
  areEquiv_iff.mpr ⟨rfl, 1, Equiv.refl _, fun _ ↦ 1, fun _ ↦ by simp⟩

theorem AreEquiv.symm {n : ℕ} {A : Subgroup (ZMod n)ˣ} {S T : List (ZMod n)}
    (h : AreEquiv n A S T) : AreEquiv n A T S := by
  rcases areEquiv_iff.mp h with ⟨hlen, c, σ, a, hrel⟩
  let τ : Equiv.Perm (Fin T.length) :=
    (finCongr hlen.symm).trans (σ.symm.trans (finCongr hlen))
  refine areEquiv_iff.mpr
    ⟨hlen.symm, c⁻¹, τ, fun j ↦ (a (σ.symm (j.cast hlen.symm)))⁻¹, fun j ↦ ?_⟩
  let i : Fin S.length := σ.symm (j.cast hlen.symm)
  have hi_eq : (σ i).cast hlen = j := by ext; simp [i]
  have hτj : (τ j).cast hlen.symm = i := by ext; simp [τ, i]
  have h1 := hrel i
  have hT_eq : T[(σ i).cast hlen] = T[j] := congrArg (fun k : Fin T.length ↦ T[k]) hi_eq
  have hS_eq : S[(τ j).cast hlen.symm] = S[i] := congrArg (fun k : Fin S.length ↦ S[k]) hτj
  rw [hT_eq] at h1
  rw [hS_eq]
  have ha_mul : (((a i)⁻¹ : A) : (ZMod n)ˣ) * (a i : (ZMod n)ˣ) = 1 := inv_mul_cancel _
  have ha_mul_val : (((((a i)⁻¹ : A) : (ZMod n)ˣ) : ZMod n) *
      (((a i : (ZMod n)ˣ) : ZMod n))) = 1 := by
    rw [← Units.val_mul, ha_mul, Units.val_one]
  calc
    ((c⁻¹ : (ZMod n)ˣ) : ZMod n) * S[i]
        = ((c⁻¹ : (ZMod n)ˣ) : ZMod n) *
            (((((a i)⁻¹ : A) : (ZMod n)ˣ) : ZMod n) *
              (((a i : (ZMod n)ˣ) : ZMod n) * S[i])) := by
          congr 1; rw [← mul_assoc, ha_mul_val, one_mul]
    _ = ((c⁻¹ : (ZMod n)ˣ) : ZMod n) *
          (((((a i)⁻¹ : A) : (ZMod n)ˣ) : ZMod n) * ((c : ZMod n) * T[j])) := by
          rw [← h1]
    _ = ((((c⁻¹ : (ZMod n)ˣ) : ZMod n) * (c : ZMod n)) *
          (((((a i)⁻¹ : A) : (ZMod n)ˣ) : ZMod n) * T[j])) := by ring
    _ = ((((a i)⁻¹ : A) : (ZMod n)ˣ) : ZMod n) * T[j] := by
          rw [Units.inv_mul, one_mul]

theorem AreEquiv.trans {n : ℕ} {A : Subgroup (ZMod n)ˣ} {S T U : List (ZMod n)}
    (h1 : AreEquiv n A S T) (h2 : AreEquiv n A T U) : AreEquiv n A S U := by
  rcases areEquiv_iff.mp h1 with ⟨hlen1, c1, σ1, a1, hrel1⟩
  rcases areEquiv_iff.mp h2 with ⟨hlen2, c2, σ2, a2, hrel2⟩
  let σ : Equiv.Perm (Fin S.length) :=
    σ1.trans ((finCongr hlen1).trans (σ2.trans (finCongr hlen1.symm)))
  refine areEquiv_iff.mpr ⟨hlen1.trans hlen2, c2 * c1, σ,
    fun i ↦ a2 ((σ1 i).cast hlen1) * a1 i, fun i ↦ ?_⟩
  have hσ_eq : (σ i).cast (hlen1.trans hlen2) = (σ2 ((σ1 i).cast hlen1)).cast hlen2 := by
    ext; simp [σ]
  have hU_eq : U[(σ i).cast (hlen1.trans hlen2)] = U[(σ2 ((σ1 i).cast hlen1)).cast hlen2] :=
    congrArg (fun k : Fin U.length ↦ U[k]) hσ_eq
  rw [hU_eq, Units.val_mul, Subgroup.coe_mul, Units.val_mul]
  calc
    (c2 : ZMod n) * (c1 : ZMod n) * U[(σ2 ((σ1 i).cast hlen1)).cast hlen2]
        = (c1 : ZMod n) * ((c2 : ZMod n) * U[(σ2 ((σ1 i).cast hlen1)).cast hlen2]) := by ring
    _ = (c1 : ZMod n) * (((a2 ((σ1 i).cast hlen1) : (ZMod n)ˣ) : ZMod n) *
          T[(σ1 i).cast hlen1]) := by rw [hrel2]
    _ = (((a2 ((σ1 i).cast hlen1) : (ZMod n)ˣ) : ZMod n) *
          ((c1 : ZMod n) * T[(σ1 i).cast hlen1])) := by ring
    _ = (((a2 ((σ1 i).cast hlen1) : (ZMod n)ˣ) : ZMod n) *
          (((a1 i : (ZMod n)ˣ) : ZMod n) * S[i])) := by rw [hrel1]
    _ = (((a2 ((σ1 i).cast hlen1) : (ZMod n)ˣ) : ZMod n) *
          ((a1 i : (ZMod n)ˣ) : ZMod n)) * S[i] := by ring

private lemma perm_exists_equiv_getElem {α : Type*} {S T : List α} (h : S.Perm T) :
    ∃ (hlen : S.length = T.length) (σ : Equiv.Perm (Fin S.length)),
      ∀ i : Fin S.length, T[(σ i).cast hlen] = S[i] := by
  induction h with
  | nil => exact ⟨rfl, Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨hlen, σ, hrel⟩
    have hlen' : (x :: l₁).length = (x :: l₂).length := by simp [hlen]
    let toF : Fin (x :: l₁).length → Fin (x :: l₁).length := fun i ↦
      if h0 : i.1 = 0 then ⟨0, by simp⟩
      else ⟨(σ ⟨i.1 - 1, by have := i.2; simp at *; omega⟩).1 + 1, by simp⟩
    let invF : Fin (x :: l₁).length → Fin (x :: l₁).length := fun i ↦
      if h0 : i.1 = 0 then ⟨0, by simp⟩
      else ⟨(σ.symm ⟨i.1 - 1, by have := i.2; simp at *; omega⟩).1 + 1, by simp⟩
    let σ' : Equiv.Perm (Fin (x :: l₁).length) :=
      { toFun := toF
        invFun := invF
        left_inv := fun i ↦ by
          dsimp only [toF, invF]
          split_ifs with h1 h2
          · exact Fin.ext h1.symm
          · exfalso; simp at h2
          · exfalso; omega
          · ext
            simp only [Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]
            omega
        right_inv := fun i ↦ by
          dsimp only [toF, invF]
          split_ifs with h1 h2
          · exact Fin.ext h1.symm
          · exfalso; simp at h2
          · exfalso; omega
          · ext
            simp only [Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]
            omega }
    refine ⟨hlen', σ', fun i ↦ ?_⟩
    rcases i with ⟨k, hk⟩
    rcases k with _ | k
    · simp [σ', toF]
    · have hk1 : k < l₁.length := by simpa using hk
      have h1 : (σ' ⟨k + 1, hk⟩).1 = (σ ⟨k, hk1⟩).1 + 1 := by simp [σ', toF]
      have hget : (x :: l₂)[((σ' ⟨k + 1, hk⟩).cast hlen').1] =
          l₂[(σ ⟨k, hk1⟩).1]'(by omega) := by
        simp [h1]
      exact hget.trans (hrel ⟨k, hk1⟩)
  | @swap x y l =>
    let f0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
    let f1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
    let σ : Equiv.Perm (Fin (y :: x :: l).length) := Equiv.swap f0 f1
    refine ⟨by simp, σ, fun i ↦ ?_⟩
    rcases i with ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp [σ, f0, f1]
    · simp [σ, f0, f1]
    · have hne0 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ f0 := by
        intro h; have h1 : k + 2 = 0 := congrArg Fin.val h; omega
      have hne1 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ f1 := by
        intro h; have h1 : k + 2 = 1 := congrArg Fin.val h; omega
      have hfix : σ ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      have hval : (σ ⟨k + 2, hk⟩).1 = k + 2 := congrArg Fin.val hfix
      simp [hval]
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨hlen1, σ1, hrel1⟩
    rcases ih₂ with ⟨hlen2, σ2, hrel2⟩
    let σ : Equiv.Perm (Fin l₁.length) :=
      σ1.trans ((finCongr hlen1).trans (σ2.trans (finCongr hlen1.symm)))
    refine ⟨hlen1.trans hlen2, σ, fun i ↦ ?_⟩
    have hσ_eq : (σ i).cast (hlen1.trans hlen2) = (σ2 ((σ1 i).cast hlen1)).cast hlen2 := by
      ext; simp [σ]
    have hget : l₃[(σ i).cast (hlen1.trans hlen2)] = l₃[(σ2 ((σ1 i).cast hlen1)).cast hlen2] :=
      congrArg (fun k : Fin l₃.length ↦ l₃[k]) hσ_eq
    rw [hget, hrel2, hrel1]

theorem AreEquiv.of_perm {n : ℕ} (A : Subgroup (ZMod n)ˣ) {S T : List (ZMod n)}
    (h : S.Perm T) : AreEquiv n A S T := by
  rcases perm_exists_equiv_getElem h with ⟨hlen, σ, hrel⟩
  refine areEquiv_iff.mpr ⟨hlen, 1, σ, fun _ ↦ 1, fun i ↦ ?_⟩
  simp [hrel i]

private lemma sublist_iff_exists_strictMono {α : Type*} {T S : List α} :
    T <+ S ↔ ∃ f : Fin T.length → Fin S.length, StrictMono f ∧ ∀ i, T[i] = S[f i] := by
  induction S generalizing T with
  | nil =>
    constructor
    · intro h
      obtain rfl := List.sublist_nil.mp h
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · rintro ⟨f, _, _⟩
      cases T with
      | nil => exact List.Sublist.refl []
      | cons x xs => exact Fin.elim0 (f ⟨0, by simp⟩)
  | cons a S ih =>
    constructor
    · intro h
      cases h with
      | cons _ hsub =>
        obtain ⟨f, hf, heq⟩ := ih.mp hsub
        refine ⟨fun i ↦ (f i).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hf hij), fun i ↦ ?_⟩
        simpa using heq i
      | @cons_cons l₁ _ _ hsub =>
        obtain ⟨f, hf, heq⟩ := ih.mp hsub
        let g : Fin (a :: l₁).length → Fin (a :: S).length := fun i ↦
          if h0 : i.1 = 0 then ⟨0, by simp⟩
          else (f ⟨i.1 - 1, by have := i.2; simp at *; omega⟩).succ
        refine ⟨g, fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · dsimp only [g]
          split_ifs with hi hj hj
          · exfalso; exact (Nat.ne_of_lt hij) (hi.trans hj.symm)
          · exact Fin.succ_pos _
          · exfalso; have : i.1 < j.1 := hij; omega
          · refine Fin.succ_lt_succ_iff.mpr (hf ?_)
            change i.1 - 1 < j.1 - 1
            have : i.1 < j.1 := hij; omega
        · dsimp only [g]
          split_ifs with hi
          · cases i with
            | mk k hk =>
              dsimp at hi; subst hi; rfl
          · cases i with
            | mk k hk =>
              dsimp at hi
              rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨k', rfl⟩
              simpa using heq ⟨k', by simp at hk; omega⟩
    · rintro ⟨f, hf, heq⟩
      cases T with
      | nil => exact List.nil_sublist _
      | cons x xs =>
        by_cases h0 : (f ⟨0, by simp⟩).1 = 0
        · have hx : x = a := by
            have h1 := heq ⟨0, by simp⟩
            have hf0 : f ⟨0, by simp⟩ = ⟨0, by simp⟩ := Fin.ext h0
            have h2 : (a :: S)[f ⟨0, by simp⟩] = (a :: S)[(⟨0, by simp⟩ : Fin (a :: S).length)] :=
              congrArg (fun k : Fin (a :: S).length ↦ (a :: S)[k]) hf0
            exact h1.trans h2
          subst hx
          refine List.Sublist.cons_cons x (ih.mpr ?_)
          have hpos : ∀ i : Fin xs.length, 0 < (f i.succ).1 := fun i ↦ by
            have hlt := hf (show (⟨0, by simp⟩ : Fin (x :: xs).length) < i.succ from Fin.succ_pos i)
            omega
          refine ⟨fun i ↦ ⟨(f i.succ).1 - 1,
              by have := (f i.succ).2; have := hpos i; simp at *; omega⟩,
            fun i j hij ↦ ?_, fun i ↦ ?_⟩
          · have hlt := hf (Fin.succ_lt_succ_iff.mpr hij)
            have hi := hpos i; have hj := hpos j
            change (f i.succ).1 - 1 < (f j.succ).1 - 1; omega
          · have h1 := heq i.succ; have hi := hpos i
            cases hfi : f i.succ with
            | mk k hk =>
              have hkpos : 0 < k := by rw [hfi] at hi; exact hi
              rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
              simpa [hfi] using h1
        · refine List.Sublist.cons a (ih.mpr ?_)
          have hpos : ∀ i : Fin (x :: xs).length, 0 < (f i).1 := fun i ↦ by
            rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
            · have hi : i = ⟨0, by simp⟩ := Fin.ext hi0; rw [hi]; omega
            · have hlt := hf (show (⟨0, by simp⟩ : Fin (x :: xs).length) < i from hipos); omega
          refine ⟨fun i ↦ ⟨(f i).1 - 1, by have := (f i).2; have := hpos i; simp at *; omega⟩,
            fun i j hij ↦ ?_, fun i ↦ ?_⟩
          · have hlt := hf hij; have hi := hpos i; have hj := hpos j
            change (f i).1 - 1 < (f j).1 - 1; omega
          · have h1 := heq i; have hi := hpos i
            cases hfi : f i with
            | mk k hk =>
              have hkpos : 0 < k := by rw [hfi] at hi; exact hi
              rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
              simpa [hfi] using h1

private lemma hasWeightedZeroSumSubseqOfLength_of_areEquiv {n m : ℕ} {A : Subgroup (ZMod n)ˣ}
    {S T : List (ZMod n)} (h : AreEquiv n A S T)
    (hS : HasWeightedZeroSumSubseqOfLength (Units.val '' (A : Set (ZMod n)ˣ)) m S) :
    HasWeightedZeroSumSubseqOfLength (Units.val '' (A : Set (ZMod n)ˣ)) m T := by
  classical
  rcases areEquiv_iff.mp h with ⟨hlen, c, σ, a, hrel⟩
  rcases hS with ⟨U, hUlen, hUsub, w, hw, hsum⟩
  obtain ⟨f, hf_mono, hf_eq⟩ := sublist_iff_exists_strictMono.mp hUsub
  let I : Finset (Fin T.length) := Finset.univ.image fun j : Fin U.length ↦ (σ (f j)).cast hlen
  have hinj : Function.Injective (fun j : Fin U.length ↦ (σ (f j)).cast hlen) := fun j₁ j₂ hjeq ↦ by
    have hval : (σ (f j₁)).1 = (σ (f j₂)).1 := by simpa using congrArg Fin.val hjeq
    exact hf_mono.injective (σ.injective (Fin.ext hval))
  have hIcard : I.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hUlen]
  let idxList : List (Fin T.length) := (List.finRange T.length).filter (fun j ↦ decide (j ∈ I))
  let V : List (ZMod n) := idxList.map fun j ↦ T[j]
  have hVsub : V <+ T := by
    have h1 : idxList <+ List.finRange T.length := List.filter_sublist
    have h2 : (List.finRange T.length).map (fun j ↦ T[j]) = T :=
      List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
    exact h2 ▸ h1.map _
  have hnd : idxList.Nodup := (List.nodup_finRange T.length).filter _
  have hVlen : V.length = m := by
    have hto : idxList.toFinset = I := by ext j; simp [idxList]
    rw [List.length_map, ← List.toFinset_card_of_nodup hnd, hto, hIcard]
  have hidx_mem : ∀ k : Fin V.length, idxList[k.1]'(by simpa [V] using k.2) ∈ I := by
    intro k
    have hk : idxList[k.1]'(by simpa [V] using k.2) ∈ idxList := List.getElem_mem _
    exact of_decide_eq_true (List.mem_filter.mp hk).2
  choose g hg using fun k : Fin V.length ↦ Finset.mem_image.mp (hidx_mem k)
  have hg_inj : Function.Injective g := fun k₁ k₂ hgk ↦ by
    have h1 : idxList[k₁.1]'(by simpa [V] using k₁.2) =
        idxList[k₂.1]'(by simpa [V] using k₂.2) := by
      rw [← (hg k₁).2, ← (hg k₂).2, hgk]
    have hfin := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨k₁.1, by simpa [V] using k₁.2⟩) (a₂ := ⟨k₂.1, by simpa [V] using k₂.2⟩) h1
    exact Fin.ext (congrArg (fun x : Fin idxList.length ↦ x.1) hfin)
  have hcard_eq : Fintype.card (Fin V.length) = Fintype.card (Fin U.length) := by
    rw [Fintype.card_fin, Fintype.card_fin, hVlen, hUlen]
  let eg : Fin V.length ≃ Fin U.length :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩)
  choose wu hwu hwu_eq using fun j : Fin U.length ↦ hw j
  let w' : Fin V.length → ZMod n := fun k ↦
    (((⟨wu (eg k), hwu (eg k)⟩ * (a (f (eg k)))⁻¹ : A) : (ZMod n)ˣ) : ZMod n)
  refine ⟨V, hVlen, hVsub, w', fun k ↦ ⟨_, Subtype.prop _, rfl⟩, ?_⟩
  have hmulc : (c : ZMod n) * (∑ k : Fin V.length, w' k • V[k]) = 0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ k : Fin V.length,
        (c : ZMod n) * (w' k • V[k]) = w (eg k) • U[eg k] := by
      intro k
      have hVk : V[k] = T[(σ (f (eg k))).cast hlen] := by
        simp only [V, List.getElem_map, Fin.getElem_fin]
        have hidx_eq : idxList[k.1]'(by simpa [V] using k.2) = (σ (f (eg k))).cast hlen :=
          (hg k).2.symm
        exact congrArg (fun j : Fin T.length ↦ T[j]) hidx_eq
      rw [hVk, smul_eq_mul, smul_eq_mul, ← hwu_eq (eg k), hf_eq (eg k)]
      dsimp only [w']
      rw [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv]
      have ha_inv : ((((a (f (eg k)))⁻¹ : (ZMod n)ˣ) : ZMod n) *
          ((a (f (eg k)) : (ZMod n)ˣ) : ZMod n)) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc
        (c : ZMod n) * ((wu (eg k) : ZMod n) * ((((a (f (eg k)))⁻¹ : (ZMod n)ˣ) : ZMod n)) *
            T[(σ (f (eg k))).cast hlen])
            = (wu (eg k) : ZMod n) * ((((a (f (eg k)))⁻¹ : (ZMod n)ˣ) : ZMod n) *
                ((c : ZMod n) * T[(σ (f (eg k))).cast hlen])) := by ring
        _ = (wu (eg k) : ZMod n) * ((((a (f (eg k)))⁻¹ : (ZMod n)ˣ) : ZMod n) *
              (((a (f (eg k)) : (ZMod n)ˣ) : ZMod n) * S[f (eg k)])) := by rw [hrel]
        _ = (wu (eg k) : ZMod n) * ((((((a (f (eg k)))⁻¹ : (ZMod n)ˣ) : ZMod n) *
              ((a (f (eg k)) : (ZMod n)ˣ) : ZMod n)) * S[f (eg k)])) := by ring
        _ = (wu (eg k) : ZMod n) * S[f (eg k)] := by rw [ha_inv, one_mul]
    simp_rw [hterm]
    exact (Fintype.sum_equiv eg _ (fun j ↦ w j • U[j]) fun _ ↦ rfl).trans hsum
  calc
    ∑ k : Fin V.length, w' k • V[k]
        = ((c⁻¹ : (ZMod n)ˣ) : ZMod n) * ((c : ZMod n) * ∑ k : Fin V.length, w' k • V[k]) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = 0 := by rw [hmulc, mul_zero]

/-- `A`-equivalent sequences in `ZMod n` have the same fixed-length `A`-weighted zero-sum
subsequences. -/
theorem AreEquiv.hasWeightedZeroSumSubseqOfLength_iff {n m : ℕ} {A : Subgroup (ZMod n)ˣ}
    {S T : List (ZMod n)} (h : AreEquiv n A S T) :
    HasWeightedZeroSumSubseqOfLength (Units.val '' (A : Set (ZMod n)ˣ)) m S ↔
      HasWeightedZeroSumSubseqOfLength (Units.val '' (A : Set (ZMod n)ˣ)) m T :=
  ⟨hasWeightedZeroSumSubseqOfLength_of_areEquiv h,
   hasWeightedZeroSumSubseqOfLength_of_areEquiv h.symm⟩

/-- `A`-equivalent sequences are simultaneously `A`-weighted zero-sum. -/
theorem AreEquiv.isWeightedZeroSum_iff {n : ℕ} {A : Subgroup (ZMod n)ˣ}
    {S T : List (ZMod n)} (h : AreEquiv n A S T) :
    S.IsWeightedZeroSum (Units.val '' (A : Set (ZMod n)ˣ)) ↔
      T.IsWeightedZeroSum (Units.val '' (A : Set (ZMod n)ˣ)) := by
  have hlen : S.length = T.length := h.length_eq
  have hiff := h.hasWeightedZeroSumSubseqOfLength_iff (m := S.length)
  have hS : HasWeightedZeroSumSubseqOfLength (Units.val '' (A : Set (ZMod n)ˣ)) S.length S ↔
      S.IsWeightedZeroSum (Units.val '' (A : Set (ZMod n)ˣ)) := by
    refine ⟨fun ⟨U, hUlen, hUsub, hUwzs⟩ ↦ ?_, fun hSwzs ↦ ⟨S, rfl, List.Sublist.refl S, hSwzs⟩⟩
    rwa [List.Sublist.eq_of_length hUsub hUlen] at hUwzs
  have hT : HasWeightedZeroSumSubseqOfLength (Units.val '' (A : Set (ZMod n)ˣ)) S.length T ↔
      T.IsWeightedZeroSum (Units.val '' (A : Set (ZMod n)ˣ)) := by
    refine ⟨fun ⟨U, hUlen, hUsub, hUwzs⟩ ↦ ?_,
      fun hTwzs ↦ ⟨T, hlen.symm, List.Sublist.refl T, hTwzs⟩⟩
    rwa [List.Sublist.eq_of_length hUsub (hUlen.trans hlen)] at hUwzs
  exact hS.symm.trans (hiff.trans hT)

/-- `A`-equivalent sequences simultaneously possess non-empty `A`-weighted zero-sum subsequences. -/
theorem AreEquiv.hasWeightedZeroSumSubseq_iff {n : ℕ} {A : Subgroup (ZMod n)ˣ}
    {S T : List (ZMod n)} (h : AreEquiv n A S T) :
    S.HasWeightedZeroSumSubseq (Units.val '' (A : Set (ZMod n)ˣ)) ↔
      T.HasWeightedZeroSumSubseq (Units.val '' (A : Set (ZMod n)ˣ)) := by
  have haux : ∀ L : List (ZMod n),
      L.HasWeightedZeroSumSubseq (Units.val '' (A : Set (ZMod n)ˣ)) ↔
        ∃ m, 0 < m ∧ HasWeightedZeroSumSubseqOfLength (Units.val '' (A : Set (ZMod n)ˣ)) m L := by
    intro L
    constructor
    · rintro ⟨U, hUne, hUsub, hUwzs⟩
      exact ⟨U.length, List.length_pos_iff.mpr hUne, U, rfl, hUsub, hUwzs⟩
    · rintro ⟨m, hm, U, hUlen, hUsub, hUwzs⟩
      exact ⟨U, List.length_pos_iff.mp (hUlen.symm ▸ hm), hUsub, hUwzs⟩
  rw [haux S, haux T]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦ h.hasWeightedZeroSumSubseqOfLength_iff

/-- If `A ≤ (ZMod n)ˣ` and `S` and `T` are `A`-equivalent, then `S` is `E`-extremal for `A` if
and only if `T` is `E`-extremal for `A`. -/
theorem AreEquiv.isEExtremal_iff {n : ℕ} {A : Subgroup (ZMod n)ˣ}
    {S T : List (ZMod n)} (h : AreEquiv n A S T) :
    IsEExtremal n (Units.val '' (A : Set (ZMod n)ˣ)) S ↔
      IsEExtremal n (Units.val '' (A : Set (ZMod n)ˣ)) T := by
  rw [isEExtremal_def, isEExtremal_def, h.length_eq,
    h.hasWeightedZeroSumSubseqOfLength_iff (m := n)]

/-- If `A ≤ (ZMod n)ˣ` and `S` and `T` are `A`-equivalent, then `S` is `D`-extremal for `A` if
and only if `T` is `D`-extremal for `A`. -/
theorem AreEquiv.isDExtremal_iff {n : ℕ} {A : Subgroup (ZMod n)ˣ}
    {S T : List (ZMod n)} (h : AreEquiv n A S T) :
    IsDExtremal n (Units.val '' (A : Set (ZMod n)ˣ)) S ↔
      IsDExtremal n (Units.val '' (A : Set (ZMod n)ˣ)) T := by
  rw [isDExtremal_def, isDExtremal_def, h.length_eq, h.hasWeightedZeroSumSubseq_iff]

end SequenceEquivalence

/-! ### 2. The Unit-Weighted Gao Constant $E_{U(n)}(n) = n + \Omega(n)$ -/

section UnitWeightedGao

private lemma two_pow_cardFactors_le : ∀ {n : ℕ}, n ≠ 0 → 2 ^ Ω n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hn) with rfl | h1
    · simp
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd h1.ne'
      obtain ⟨m, rfl⟩ := hdvd
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hΩ : Ω (p * m) = 1 + Ω m := by
        rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hm0,
          ArithmeticFunction.cardFactors_apply_prime hp]
      rw [hΩ, pow_add, pow_one]
      exact Nat.mul_le_mul hp.two_le (ih m hmlt hm0)

private lemma three_pow_cardFactors_le_of_odd : ∀ {n : ℕ}, n ≠ 0 → Odd n → 3 ^ Ω n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hodd
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hn) with rfl | h1
    · simp
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd h1.ne'
      obtain ⟨m, rfl⟩ := hdvd
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hp3 : 3 ≤ p := by
        have hp2 : p ≠ 2 := by
          intro h2; subst h2
          exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_mul_right 2 m))
        have := hp.two_le; omega
      have hmodd : Odd m := (Nat.odd_mul.mp hodd).2
      have hΩ : Ω (p * m) = 1 + Ω m := by
        rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hm0,
          ArithmeticFunction.cardFactors_apply_prime hp]
      rw [hΩ, pow_add, pow_one]
      exact Nat.mul_le_mul hp3 (ih m hmlt hm0 hmodd)

private lemma two_mul_lt_three_pow : ∀ a : ℕ, 2 * a < 3 ^ a
  | 0 => by decide
  | a + 1 => by
    have ih := two_mul_lt_three_pow a
    have : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
    omega

private lemma exists_sublist_of_finset {α : Type*} (S : List α) (I : Finset (Fin S.length)) :
    ∃ T : List α, T.length = I.card ∧ T <+ S ∧
      ∃ e : Fin T.length ≃ I, ∀ k : Fin T.length, T[k] = S[(e k).1] := by
  classical
  let L : List (Fin S.length) := (List.finRange S.length).filter (fun i ↦ decide (i ∈ I))
  have hnd : L.Nodup := (List.nodup_finRange S.length).filter _
  have hto : L.toFinset = I := by ext i; simp [L]
  have hLlen : L.length = I.card := by rw [← List.toFinset_card_of_nodup hnd, hto]
  let T : List α := L.map fun i ↦ S[i]
  have hTlen : T.length = I.card := by rw [List.length_map, hLlen]
  have hTsub : T <+ S := by
    have h1 : L <+ List.finRange S.length := List.filter_sublist
    have h2 : (List.finRange S.length).map (fun i ↦ S[i]) = S :=
      List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
    exact h2 ▸ h1.map _
  let f : Fin T.length → I := fun k ↦
    ⟨L[k.1]'(by simpa [T] using k.2), by
      have hm : L[k.1]'(by simpa [T] using k.2) ∈ L := List.getElem_mem _
      exact of_decide_eq_true (List.mem_filter.mp hm).2⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have h1 : L[k₁.1]'(by simpa [T] using k₁.2) = L[k₂.1]'(by simpa [T] using k₂.2) :=
      congrArg Subtype.val h
    have hfin := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨k₁.1, by simpa [T] using k₁.2⟩) (a₂ := ⟨k₂.1, by simpa [T] using k₂.2⟩) h1
    exact Fin.ext (congrArg (fun x : Fin L.length ↦ x.1) hfin)
  have hcard : Fintype.card (Fin T.length) = Fintype.card I := by
    rw [Fintype.card_fin, Fintype.card_coe, hTlen]
  let e : Fin T.length ≃ I :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)
  refine ⟨T, hTlen, hTsub, e, fun k ↦ ?_⟩
  simp [T, e, f]

private lemma isUnit_zmod_prime_pow_iff {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (x : ZMod (p ^ r)) : IsUnit x ↔ ¬ p ∣ x.val := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have h1 : IsUnit x ↔ Nat.Coprime x.val (p ^ r) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact ZMod.isUnit_iff_coprime x.val (p ^ r)
  rw [h1, Nat.coprime_pow_right_iff (by omega : 0 < r), Nat.coprime_comm,
    hp.coprime_iff_not_dvd]

private lemma not_prime_dvd_zmod_nat {p r c : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hc : ¬ p ∣ c) :
    ¬ (p : ZMod (p ^ r)) ∣ (c : ZMod (p ^ r)) := by
  have hne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hdvd : p ∣ p ^ r := dvd_pow_self p (by omega)
  rw [← ZMod.dvd_val_iff_prime_dvd hne hdvd, ZMod.val_natCast, Nat.dvd_mod_iff hdvd]
  exact hc

private lemma isUnit_neg_nat_sub_of_prime_dvd {p r c : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hc : ¬ p ∣ c) {y : ZMod (p ^ r)} (hy : (p : ZMod (p ^ r)) ∣ y) :
    IsUnit (-(c : ZMod (p ^ r)) - y) := by
  have hne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have hdvd : p ∣ p ^ r := dvd_pow_self p (by omega)
  rw [isUnit_zmod_prime_pow_iff hp hr, ZMod.dvd_val_iff_prime_dvd hne hdvd]
  intro hsub
  have hneg : (p : ZMod (p ^ r)) ∣ (-(c : ZMod (p ^ r))) := by
    have hsum : (-(c : ZMod (p ^ r)) - y) + y = -(c : ZMod (p ^ r)) := by ring
    rw [← hsum]
    exact dvd_add hsub hy
  exact not_prime_dvd_zmod_nat hp hr hc (dvd_neg.mp hneg)

private lemma even_pair_cancel {R : Type*} [CommRing R] {t : ℕ} (f : Fin (2 * t) → R)
    (hpair : ∀ q : Fin t, f ⟨2 * q.1, by omega⟩ + f ⟨2 * q.1 + 1, by omega⟩ = 0) :
    ∑ m : Fin (2 * t), f m = 0 := by
  induction t with
  | zero => exact Fin.sum_univ_zero _
  | succ t ih =>
    have heq : 2 * (t + 1) = 2 * t + 2 := by omega
    refine (Fintype.sum_equiv (finCongr heq) _
      (fun m : Fin (2 * t + 2) ↦ f (m.cast heq.symm)) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    have h1 := ih (fun m ↦ f ⟨m.1, by omega⟩) (fun q ↦ hpair ⟨q.1, by omega⟩)
    have hleft :
        ∑ i : Fin (2 * t), f ((Fin.castAdd 2 i).cast heq.symm) =
          ∑ m : Fin (2 * t), f ⟨m.1, by omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hleft, h1, zero_add]
    exact hpair ⟨t, Nat.lt_succ_self t⟩

private lemma sum_eq_zero_of_even_units_finset' {R α : Type*} [CommRing R] [Finite α]
    {Y : Finset α} (hY : Even Y.card) (u : Y → Rˣ) :
    ∃ a : Y → Rˣ, ∑ j : Y, (a j : R) * (u j : R) = 0 := by
  classical
  have instF : Fintype α := Fintype.ofFinite α
  rcases hY with ⟨t, ht⟩
  have hcard : Fintype.card Y = 2 * t := by rw [Fintype.card_coe, ht, two_mul]
  let eqv : Y ≃ Fin (2 * t) := Fintype.equivFinOfCardEq hcard
  let a : Y → Rˣ := fun j ↦
    if (eqv j).1 % 2 = 0 then (u j)⁻¹ else -((u j)⁻¹)
  refine ⟨a, ?_⟩
  rw [← Equiv.sum_comp eqv.symm]
  refine even_pair_cancel _ fun q ↦ ?_
  let j0 := eqv.symm ⟨2 * q.1, by omega⟩
  let j1 := eqv.symm ⟨2 * q.1 + 1, by omega⟩
  have hj0 : (eqv j0).1 = 2 * q.1 := by simp [j0]
  have hj1 : (eqv j1).1 = 2 * q.1 + 1 := by simp [j1]
  have ha0 : a j0 = (u j0)⁻¹ := by dsimp [a]; simp [hj0]
  have ha1 : a j1 = -((u j1)⁻¹) := by
    dsimp [a]
    have hmod : ¬ (eqv j1).1 % 2 = 0 := by omega
    simp [hmod]
  rw [ha0, ha1, Units.val_neg, neg_mul, Units.inv_mul, Units.inv_mul, add_neg_cancel]

private lemma isWeightedZeroSum_unitPowSet_one_of_two_le_units_odd {p r : ℕ} (hp : p.Prime)
    (hp_odd : p ≠ 2) {S : List (ZMod (p ^ r))}
    (hge : 2 ≤ (Finset.univ.filter fun j : Fin S.length ↦ ¬ p ∣ S[j].val).card) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (p ^ r) 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨fun _ ↦ 1, fun _ ↦ ZMod.one_mem_unitPowSet 1 1, ?_⟩
    have : Subsingleton (ZMod (p ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
    exact Subsingleton.elim _ _
  · have hne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
    have hdvd : p ∣ p ^ r := dvd_pow_self p (by omega)
    let U : Finset (Fin S.length) := Finset.univ.filter fun j : Fin S.length ↦ ¬ p ∣ S[j].val
    have hmem_unit : ∀ {j : Fin S.length}, j ∈ U → IsUnit S[j] := fun {j} hj ↦
      (isUnit_zmod_prime_pow_iff hp hr S[j]).mpr (Finset.mem_filter.mp hj).2
    have hgeU : 2 ≤ U.card := hge
    let y : ZMod (p ^ r) := ∑ j ∈ Finset.univ \ U, S[j]
    have hy_dvd : (p : ZMod (p ^ r)) ∣ y := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hjnot : j ∉ U := (Finset.mem_sdiff.mp hj).2
      have hp_dvd : p ∣ S[j].val := by
        by_contra hnot
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
      exact (ZMod.dvd_val_iff_prime_dvd hne hdvd S[j]).mp hp_dvd
    rcases Nat.even_or_odd U.card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      set t := k - 1
      have hUcard : Fintype.card U = 2 * t + 2 := by rw [Fintype.card_coe]; omega
      let eqv : U ≃ Fin (2 * t + 2) := Fintype.equivFinOfCardEq hUcard
      let j0_sub : U := eqv.symm ⟨0, by omega⟩
      let j1_sub : U := eqv.symm ⟨1, by omega⟩
      let j0 : Fin S.length := j0_sub.1
      let j1 : Fin S.length := j1_sub.1
      have hj01 : j0 ≠ j1 := fun h ↦
        Nat.zero_ne_one (congrArg Fin.val (eqv.symm.injective (Subtype.ext h)))
      let u0 : (ZMod (p ^ r))ˣ := (hmem_unit j0_sub.2).unit
      let u1 : (ZMod (p ^ r))ˣ := (hmem_unit j1_sub.2).unit
      let U' : Finset (Fin S.length) := U \ {j0, j1}
      have hpair_sub : ({j0, j1} : Finset (Fin S.length)) ⊆ U := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact j0_sub.2
        · exact j1_sub.2
      have hU'_even : Even U'.card := by
        have hsdiff : U'.card = U.card - ({j0, j1} : Finset (Fin S.length)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub]
        have hcp : ({j0, j1} : Finset (Fin S.length)).card = 2 := Finset.card_pair hj01
        exact ⟨t, by omega⟩
      let u_rest : U' → (ZMod (p ^ r))ˣ := fun j ↦ (hmem_unit (Finset.sdiff_subset j.2)).unit
      obtain ⟨a_rest, ha_rest⟩ := sum_eq_zero_of_even_units_finset' hU'_even u_rest
      have hv_is : IsUnit (-(1 : ZMod (p ^ r)) - y) := by
        simpa using isUnit_neg_nat_sub_of_prime_dvd hp hr (c := 1) hp.not_dvd_one hy_dvd
      let v : (ZMod (p ^ r))ˣ := hv_is.unit
      classical
      let w : Fin S.length → (ZMod (p ^ r))ˣ := fun j ↦
        if j = j0 then u0⁻¹
        else if j = j1 then v * u1⁻¹
        else if hj : j ∈ U' then a_rest ⟨j, hj⟩
        else 1
      refine ⟨fun j ↦ (w j : ZMod (p ^ r)), fun j ↦ ⟨w j, pow_one _⟩, ?_⟩
      have hsplit1 : ∑ j : Fin S.length, (w j : ZMod (p ^ r)) • S[j] =
          (∑ j ∈ Finset.univ \ U, (w j : ZMod (p ^ r)) • S[j]) +
            ∑ j ∈ U, (w j : ZMod (p ^ r)) • S[j] := (Finset.sum_sdiff (Finset.subset_univ U)).symm
      have hcomp : ∑ j ∈ Finset.univ \ U, (w j : ZMod (p ^ r)) • S[j] = y := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjnot : j ∉ U := (Finset.mem_sdiff.mp hj).2
        have hne0 : j ≠ j0 := fun h ↦ hjnot (h ▸ j0_sub.2)
        have hne1 : j ≠ j1 := fun h ↦ hjnot (h ▸ j1_sub.2)
        have hnotU' : j ∉ U' := fun h ↦ hjnot (Finset.sdiff_subset h)
        simp [w, hne0, hne1, hnotU']
      have hsplit2 : ∑ j ∈ U, (w j : ZMod (p ^ r)) • S[j] =
          (∑ j ∈ U', (w j : ZMod (p ^ r)) • S[j]) +
            ∑ j ∈ ({j0, j1} : Finset (Fin S.length)), (w j : ZMod (p ^ r)) • S[j] :=
        (Finset.sum_sdiff hpair_sub).symm
      have hU'_sum : ∑ j ∈ U', (w j : ZMod (p ^ r)) • S[j] = 0 := by
        have heq : ∑ j ∈ U', (w j : ZMod (p ^ r)) • S[j] =
            ∑ j : U', (a_rest j : ZMod (p ^ r)) * (u_rest j : ZMod (p ^ r)) := by
          rw [← Finset.sum_coe_sort U']
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjp : j.1 ∉ ({j0, j1} : Finset (Fin S.length)) := (Finset.mem_sdiff.mp j.2).2
          have hne0 : j.1 ≠ j0 := fun h ↦ hjp (by simp [h])
          have hne1 : j.1 ≠ j1 := fun h ↦ hjp (by simp [h])
          simp only [w, hne0, hne1, j.2, ↓reduceIte, ↓reduceDIte, smul_eq_mul, u_rest,
            IsUnit.unit_spec]
        exact heq.trans ha_rest
      have hpair_sum :
          ∑ j ∈ ({j0, j1} : Finset (Fin S.length)), (w j : ZMod (p ^ r)) • S[j] = -y := by
        rw [Finset.sum_pair hj01]
        have hw0 : (w j0 : ZMod (p ^ r)) • S[j0] = 1 := by
          simp only [w, ↓reduceIte, smul_eq_mul]
          rw [← (hmem_unit j0_sub.2).unit_spec]; exact u0.inv_mul
        have hw1 : (w j1 : ZMod (p ^ r)) • S[j1] = -1 - y := by
          simp only [w, hj01.symm, ↓reduceIte, smul_eq_mul, Units.val_mul]
          rw [← (hmem_unit j1_sub.2).unit_spec, mul_assoc, u1.inv_mul, mul_one]
          exact hv_is.unit_spec
        rw [hw0, hw1]; ring
      rw [hsplit1, hcomp, hsplit2, hU'_sum, hpair_sum]; ring
    · have hk1 : 1 ≤ k := by omega
      set t := k - 1
      have hUcard : Fintype.card U = 2 * t + 3 := by rw [Fintype.card_coe]; omega
      let eqv : U ≃ Fin (2 * t + 3) := Fintype.equivFinOfCardEq hUcard
      let j0_sub : U := eqv.symm ⟨0, by omega⟩
      let j1_sub : U := eqv.symm ⟨1, by omega⟩
      let j2_sub : U := eqv.symm ⟨2, by omega⟩
      let j0 : Fin S.length := j0_sub.1
      let j1 : Fin S.length := j1_sub.1
      let j2 : Fin S.length := j2_sub.1
      have hj01 : j0 ≠ j1 := fun h ↦
        Nat.zero_ne_one (congrArg Fin.val (eqv.symm.injective (Subtype.ext h)))
      have hj02 : j0 ≠ j2 := fun h ↦
        (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val (eqv.symm.injective (Subtype.ext h)))
      have hj12 : j1 ≠ j2 := fun h ↦
        (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val (eqv.symm.injective (Subtype.ext h)))
      let u0 : (ZMod (p ^ r))ˣ := (hmem_unit j0_sub.2).unit
      let u1 : (ZMod (p ^ r))ˣ := (hmem_unit j1_sub.2).unit
      let u2 : (ZMod (p ^ r))ˣ := (hmem_unit j2_sub.2).unit
      let T3 : Finset (Fin S.length) := {j0, j1, j2}
      let U' : Finset (Fin S.length) := U \ T3
      have hT3_sub : T3 ⊆ U := by
        intro j hj; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact j0_sub.2
        · exact j1_sub.2
        · exact j2_sub.2
      have hT3_card : T3.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hj01, hj02]), Finset.card_pair hj12]
      have hU'_even : Even U'.card := by
        have hsdiff : U'.card = U.card - T3.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT3_sub]
        exact ⟨t, by omega⟩
      let u_rest : U' → (ZMod (p ^ r))ˣ := fun j ↦ (hmem_unit (Finset.sdiff_subset j.2)).unit
      obtain ⟨a_rest, ha_rest⟩ := sum_eq_zero_of_even_units_finset' hU'_even u_rest
      have hnot2 : ¬ p ∣ 2 := fun h ↦ hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      have hv_is : IsUnit (-(2 : ZMod (p ^ r)) - y) := by
        simpa using isUnit_neg_nat_sub_of_prime_dvd hp hr (c := 2) hnot2 hy_dvd
      let v : (ZMod (p ^ r))ˣ := hv_is.unit
      classical
      let w : Fin S.length → (ZMod (p ^ r))ˣ := fun j ↦
        if j = j0 then u0⁻¹
        else if j = j1 then u1⁻¹
        else if j = j2 then v * u2⁻¹
        else if hj : j ∈ U' then a_rest ⟨j, hj⟩
        else 1
      refine ⟨fun j ↦ (w j : ZMod (p ^ r)), fun j ↦ ⟨w j, pow_one _⟩, ?_⟩
      have hsplit1 : ∑ j : Fin S.length, (w j : ZMod (p ^ r)) • S[j] =
          (∑ j ∈ Finset.univ \ U, (w j : ZMod (p ^ r)) • S[j]) +
            ∑ j ∈ U, (w j : ZMod (p ^ r)) • S[j] := (Finset.sum_sdiff (Finset.subset_univ U)).symm
      have hcomp : ∑ j ∈ Finset.univ \ U, (w j : ZMod (p ^ r)) • S[j] = y := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjnot : j ∉ U := (Finset.mem_sdiff.mp hj).2
        have hne0 : j ≠ j0 := fun h ↦ hjnot (h ▸ j0_sub.2)
        have hne1 : j ≠ j1 := fun h ↦ hjnot (h ▸ j1_sub.2)
        have hne2 : j ≠ j2 := fun h ↦ hjnot (h ▸ j2_sub.2)
        have hnotU' : j ∉ U' := fun h ↦ hjnot (Finset.sdiff_subset h)
        simp [w, hne0, hne1, hne2, hnotU']
      have hsplit2 : ∑ j ∈ U, (w j : ZMod (p ^ r)) • S[j] =
          (∑ j ∈ U', (w j : ZMod (p ^ r)) • S[j]) +
            ∑ j ∈ T3, (w j : ZMod (p ^ r)) • S[j] := (Finset.sum_sdiff hT3_sub).symm
      have hU'_sum : ∑ j ∈ U', (w j : ZMod (p ^ r)) • S[j] = 0 := by
        have heq : ∑ j ∈ U', (w j : ZMod (p ^ r)) • S[j] =
            ∑ j : U', (a_rest j : ZMod (p ^ r)) * (u_rest j : ZMod (p ^ r)) := by
          rw [← Finset.sum_coe_sort U']
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjp : j.1 ∉ T3 := (Finset.mem_sdiff.mp j.2).2
          have hne0 : j.1 ≠ j0 := fun h ↦ hjp (by simp [T3, h])
          have hne1 : j.1 ≠ j1 := fun h ↦ hjp (by simp [T3, h])
          have hne2 : j.1 ≠ j2 := fun h ↦ hjp (by simp [T3, h])
          simp only [w, hne0, hne1, hne2, j.2, ↓reduceIte, ↓reduceDIte, smul_eq_mul, u_rest,
            IsUnit.unit_spec]
        exact heq.trans ha_rest
      have hT3_sum : ∑ j ∈ T3, (w j : ZMod (p ^ r)) • S[j] = -y := by
        rw [Finset.sum_insert (by simp [hj01, hj02]), Finset.sum_pair hj12]
        have hw0 : (w j0 : ZMod (p ^ r)) • S[j0] = 1 := by
          simp only [w, ↓reduceIte, smul_eq_mul]
          rw [← (hmem_unit j0_sub.2).unit_spec]; exact u0.inv_mul
        have hw1 : (w j1 : ZMod (p ^ r)) • S[j1] = 1 := by
          simp only [w, hj01.symm, ↓reduceIte, smul_eq_mul]
          rw [← (hmem_unit j1_sub.2).unit_spec]; exact u1.inv_mul
        have hw2 : (w j2 : ZMod (p ^ r)) • S[j2] = -2 - y := by
          simp only [w, hj02.symm, hj12.symm, ↓reduceIte, smul_eq_mul, Units.val_mul]
          rw [← (hmem_unit j2_sub.2).unit_spec, mul_assoc, u2.inv_mul, mul_one]
          exact hv_is.unit_spec
        rw [hw0, hw1, hw2]; ring
      rw [hsplit1, hcomp, hsplit2, hU'_sum, hT3_sum]; ring

private lemma isWeightedZeroSum_unitPowSet_one_of_ne_one_not_dvd_odd {p r : ℕ} (hp : p.Prime)
    (hp_odd : p ≠ 2) {S : List (ZMod (p ^ r))}
    (hne1 : ∀ i ∈ Finset.Icc 1 r,
      (Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ i ∣ S[j].val).card ≠ 1) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (p ^ r) 1) := by
  have hne : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  have : NeZero (p ^ r) := ⟨hne⟩
  by_cases hall0 : ∀ j : Fin S.length, p ^ r ∣ S[j].val
  · refine ⟨fun _ ↦ 1, fun _ ↦ ZMod.one_mem_unitPowSet _ 1, ?_⟩
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hSj : S[j] = 0 := by
      rw [← ZMod.natCast_zmod_val S[j], ZMod.natCast_eq_zero_iff]; exact hall0 j
    simp [hSj]
  · push Not at hall0
    have hex : ∃ s < r, ∃ j : Fin S.length, ¬ p ^ (s + 1) ∣ S[j].val := by
      rcases hall0 with ⟨j, hj⟩
      have hrpos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | h
        · exact (hj (one_dvd _)).elim
        · exact h
      exact ⟨r - 1, by omega, j, by rwa [Nat.sub_add_cancel hrpos]⟩
    let s := Nat.find hex
    have hs_spec : s < r ∧ ∃ j : Fin S.length, ¬ p ^ (s + 1) ∣ S[j].val := Nat.find_spec hex
    have hs_lt : s < r := hs_spec.1
    have hdiv : ∀ x ∈ S, p ^ s ∣ x.val := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · rw [hs0, pow_zero]; exact one_dvd _
      · by_contra hnot
        have hlt : s - 1 < s := by omega
        exact Nat.find_min hex hlt ⟨by omega, ⟨j, hj⟩, by rwa [Nat.sub_add_cancel hspos]⟩
    have hpow_dvd : p ^ s ∣ p ^ r := pow_dvd_pow p hs_lt.le
    have hpow_div : p ^ r / p ^ s = p ^ (r - s) := Nat.pow_div hs_lt.le hp.pos
    let f : ZMod (p ^ r) → ZMod (p ^ (r - s)) := fun x ↦ ((x.val / p ^ s : ℕ) : ZMod (p ^ (r - s)))
    let S' : List (ZMod (p ^ (r - s))) := S.map f
    have hlen : S'.length = S.length := List.length_map f
    have hnotp_iff : ∀ j : Fin S.length,
        ¬ p ∣ S'[j.cast hlen.symm].val ↔ ¬ p ^ (s + 1) ∣ S[j].val := by
      intro j
      have hjs : p ^ s ∣ S[j].val := hdiv S[j] (List.getElem_mem j.2)
      have hlt : S[j].val / p ^ s < p ^ (r - s) := by
        have hmul : p ^ s * p ^ (r - s) = p ^ r := by rw [← pow_add, Nat.add_sub_of_le hs_lt.le]
        exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos s)).mpr
          (by rw [mul_comm, hmul]; exact S[j].val_lt)
      have hget : S'[j.cast hlen.symm] = ((S[j].val / p ^ s : ℕ) : ZMod (p ^ (r - s))) := by
        simp [S', f]
      rw [hget, ZMod.val_natCast_of_lt hlt]
      constructor
      · intro hnotp hdvd'
        apply hnotp
        rw [pow_succ, ← Nat.mul_div_cancel' hjs] at hdvd'
        exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos s)).mp hdvd'
      · intro hnot' hp_dvd
        apply hnot'
        rw [pow_succ, ← Nat.mul_div_cancel' hjs]
        exact Nat.mul_dvd_mul_left (p ^ s) hp_dvd
    have hcard_eq :
        (Finset.univ.filter fun j : Fin S'.length ↦ ¬ p ∣ S'[j].val).card =
          (Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ (s + 1) ∣ S[j].val).card := by
      refine Finset.card_nbij' (fun j ↦ j.cast hlen) (fun j ↦ j.cast hlen.symm)
        ?_ ?_ (fun _ _ ↦ by ext; rfl) (fun _ _ ↦ by ext; rfl)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hnotp_iff (j.cast hlen)).mp (by simpa using hj)
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hnotp_iff j).mpr hj
    have hpos : 0 < (Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ (s + 1) ∣ S[j].val).card := by
      rcases hs_spec.2 with ⟨j, hj⟩
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hne1_s : (Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ (s + 1) ∣ S[j].val).card ≠ 1 :=
      hne1 (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hge2 : 2 ≤ (Finset.univ.filter fun j : Fin S'.length ↦ ¬ p ∣ S'[j].val).card := by omega
    have hS'_wzs : S'.IsWeightedZeroSum (ZMod.unitPowSet (p ^ (r - s)) 1) :=
      isWeightedZeroSum_unitPowSet_one_of_two_le_units_odd hp hp_odd hge2
    refine ZMod.isWeightedZeroSum_unitPowSet_of_dvd_val hne hpow_dvd hdiv ?_
    have htr : ∀ (m : ℕ) (hm : m = p ^ (r - s)),
        S'.IsWeightedZeroSum (ZMod.unitPowSet (p ^ (r - s)) 1) →
        (S.map fun x ↦ ((x.val / p ^ s : ℕ) : ZMod m)).IsWeightedZeroSum (ZMod.unitPowSet m 1) := by
      rintro m rfl h; exact h
    exact htr (p ^ r / p ^ s) hpow_div hS'_wzs

private lemma isWeightedZeroSum_unitPowSet_one_of_ge_two_not_dvd_odd {n : ℕ} (hn : n ≠ 0)
    (hodd : Odd n) {S : List (ZMod n)}
    (hne1 : ∀ p ∈ n.primeFactors, ∀ i ∈ Finset.Icc 1 (n.factorization p),
      (Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ i ∣ S[j].val).card ≠ 1) :
    S.IsWeightedZeroSum (ZMod.unitPowSet n 1) := by
  have : NeZero n := ⟨hn⟩
  rw [isWeightedZeroSum_unitPowSet_one_iff_primeFactors hn]
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : p ≠ 2 := by
    intro h2; subst h2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hproj_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have : NeZero (p ^ n.factorization p) := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
  let f := ZMod.castHom hproj_dvd (ZMod (p ^ n.factorization p))
  refine isWeightedZeroSum_unitPowSet_one_of_ne_one_not_dvd_odd hp_prime hp_odd ?_
  intro i hi
  have hi_le : i ≤ n.factorization p := (Finset.mem_Icc.mp hi).2
  have hlen : (S.map f).length = S.length := List.length_map f
  have hcard :
      (Finset.univ.filter fun j : Fin (S.map f).length ↦ ¬ p ^ i ∣ (S.map f)[j].val).card =
        (Finset.univ.filter fun j : Fin S.length ↦ ¬ p ^ i ∣ S[j].val).card := by
    refine Finset.card_nbij' (fun j ↦ j.cast hlen) (fun j ↦ j.cast hlen.symm)
      ?_ ?_ (fun _ _ ↦ by ext; rfl) (fun _ _ ↦ by ext; rfl)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hget : (S.map f)[j] = f S[j.cast hlen] := by simp
      rw [hget] at hj
      have hval : (f S[j.cast hlen]).val = S[j.cast hlen].val % p ^ n.factorization p := by
        conv_lhs => rw [← ZMod.natCast_zmod_val S[j.cast hlen]]
        rw [map_natCast, ZMod.val_natCast]
      rwa [hval, Nat.dvd_mod_iff (pow_dvd_pow p hi_le)] at hj
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hget : (S.map f)[j.cast hlen.symm] = f S[j] := by simp
      rw [hget]
      have hval : (f S[j]).val = S[j].val % p ^ n.factorization p := by
        conv_lhs => rw [← ZMod.natCast_zmod_val S[j]]
        rw [map_natCast, ZMod.val_natCast]
      rwa [hval, Nat.dvd_mod_iff (pow_dvd_pow p hi_le)]
  rw [hcard]
  exact hne1 p hp i hi

private lemma exists_good_sublist_of_odd {n : ℕ} (hn : n ≠ 0) (hodd : Odd n)
    {S : List (ZMod n)} (hS : S.length = n + Ω n) :
    HasWeightedZeroSumSubseqOfLength (ZMod.unitPowSet n 1) n S := by
  classical
  have : NeZero n := ⟨hn⟩
  let ι := Σ p : n.primeFactors, Fin (n.factorization p.1)
  have hι_card : Fintype.card ι = Ω n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort n.primeFactors (fun p ↦ n.factorization p),
      ArithmeticFunction.cardFactors_eq_sum_factorization]
    simp [Finsupp.sum, Nat.support_factorization]
  let P : ι → Fin S.length → Prop := fun x j ↦ ¬ x.1.1 ^ (x.2.1 + 1) ∣ S[j].val
  have hprune : ∀ (r : ℕ) (U : Finset (Fin S.length)),
      (Finset.univ.filter fun x : ι ↦ (U.filter fun j ↦ P x j).Nonempty).card ≤ r →
      ∃ V ⊆ U, U.card - V.card ≤ r ∧
        ∀ x : ι, (V.filter fun j ↦ P x j).card ≠ 1 := by
    intro r
    induction r with
    | zero =>
      intro U hU
      have hemp : ∀ x : ι, ¬ (U.filter fun j ↦ P x j).Nonempty := by
        intro x hx
        have hpos : 0 < (Finset.univ.filter fun y : ι ↦ (U.filter fun j ↦ P y j).Nonempty).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
        omega
      refine ⟨U, Finset.Subset.rfl, by omega, fun x hcard1 ↦ ?_⟩
      exact hemp x (Finset.card_pos.mp (by omega))
    | succ r ih =>
      intro U hU
      by_cases hgood : ∀ x : ι, (U.filter fun j ↦ P x j).card ≠ 1
      · exact ⟨U, Finset.Subset.rfl, by omega, hgood⟩
      · push Not at hgood
        rcases hgood with ⟨x0, hx0⟩
        obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp hx0
        have hj0_mem : j0 ∈ U.filter (fun j ↦ P x0 j) := hj0_eq ▸ Finset.mem_singleton_self j0
        have hj0U : j0 ∈ U := (Finset.mem_filter.mp hj0_mem).1
        let U' : Finset (Fin S.length) := U.erase j0
        have hsub_act :
            (Finset.univ.filter fun x : ι ↦ (U'.filter fun j ↦ P x j).Nonempty) ⊆
              (Finset.univ.filter fun x : ι ↦ (U.filter fun j ↦ P x j).Nonempty).erase x0 := by
          intro x hx
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          refine ⟨?_, hx.mono (Finset.filter_subset_filter _ (Finset.erase_subset j0 U))⟩
          intro hxeq
          rcases hx with ⟨j, hj⟩
          have hjU : j ∈ U.filter (fun j ↦ P x0 j) := by
            rw [← hxeq]
            exact Finset.filter_subset_filter _ (Finset.erase_subset j0 U) hj
          have hjeq : j = j0 := Finset.mem_singleton.mp (hj0_eq ▸ hjU)
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1 hjeq
        have hx0_act : x0 ∈ Finset.univ.filter fun x : ι ↦ (U.filter fun j ↦ P x j).Nonempty :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x0, ⟨j0, hj0_mem⟩⟩
        have hcard' :
            (Finset.univ.filter fun x : ι ↦ (U'.filter fun j ↦ P x j).Nonempty).card ≤ r := by
          have h1 := Finset.card_le_card hsub_act
          rw [Finset.card_erase_of_mem hx0_act] at h1
          omega
        obtain ⟨V, hVU', hdiff, hVgood⟩ := ih U' hcard'
        have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem hj0U
        have hVle : V.card ≤ U'.card := Finset.card_le_card hVU'
        have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨j0, hj0U⟩
        exact ⟨V, hVU'.trans (Finset.erase_subset j0 U), by omega, hVgood⟩
  have hact_le :
      (Finset.univ.filter fun x : ι ↦
        ((Finset.univ : Finset (Fin S.length)).filter fun j ↦ P x j).Nonempty).card ≤ Ω n := by
    calc
      (Finset.univ.filter fun x : ι ↦
          ((Finset.univ : Finset (Fin S.length)).filter fun j ↦ P x j).Nonempty).card
          ≤ (Finset.univ : Finset ι).card := Finset.card_filter_le _ _
      _ = Ω n := by rw [Finset.card_univ, hι_card]
  obtain ⟨V0, _, hV0diff, hV0good⟩ := hprune (Ω n) Finset.univ hact_le
  have hV0ge : n ≤ V0.card := by
    have huniv : (Finset.univ : Finset (Fin S.length)).card = n + Ω n := by
      rw [Finset.card_univ, Fintype.card_fin, hS]
    omega
  have htwo_lt : 2 * Ω n < n :=
    lt_of_lt_of_le (two_mul_lt_three_pow (Ω n)) (three_pow_cardFactors_le_of_odd hn hodd)
  have hshrink : ∀ (d : ℕ) (V : Finset (Fin S.length)),
      V.card = n + d → (∀ x : ι, (V.filter fun j ↦ P x j).card ≠ 1) →
      ∃ W ⊆ V, W.card = n ∧ ∀ x : ι, (W.filter fun j ↦ P x j).card ≠ 1 := by
    intro d
    induction d with
    | zero =>
      intro V hV hgood
      exact ⟨V, Finset.Subset.rfl, by omega, hgood⟩
    | succ d ih =>
      intro V hV hgood
      let twoLayers : Finset ι := Finset.univ.filter fun x : ι ↦ (V.filter fun j ↦ P x j).card = 2
      let badElems : Finset (Fin S.length) := twoLayers.biUnion fun x ↦ V.filter fun j ↦ P x j
      have hbad_le : badElems.card ≤ 2 * Ω n := by
        calc
          badElems.card ≤ ∑ x ∈ twoLayers, (V.filter fun j ↦ P x j).card := Finset.card_biUnion_le
          _ = ∑ _x ∈ twoLayers, 2 := Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
          _ = twoLayers.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (Finset.univ : Finset ι).card * 2 :=
            Nat.mul_le_mul_right 2 (Finset.card_filter_le _ _)
          _ = 2 * Ω n := by rw [Finset.card_univ, hι_card, mul_comm]
      have hsdiff_pos : 0 < (V \ badElems).card := by
        have h1 : V.card ≤ (V \ badElems).card + badElems.card := by
          have := Finset.card_sdiff_add_card_inter V badElems
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := V) (s₂ := badElems))
          omega
        omega
      obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hsdiff_pos
      have hj0V : j0 ∈ V := (Finset.mem_sdiff.mp hj0).1
      have hj0_not_bad : j0 ∉ badElems := (Finset.mem_sdiff.mp hj0).2
      let V' : Finset (Fin S.length) := V.erase j0
      have hV'card : V'.card = n + d := by rw [Finset.card_erase_of_mem hj0V]; omega
      have hV'good : ∀ x : ι, (V'.filter fun j ↦ P x j).card ≠ 1 := by
        intro x
        by_cases hj0x : P x j0
        · have hmem : j0 ∈ V.filter fun j ↦ P x j := Finset.mem_filter.mpr ⟨hj0V, hj0x⟩
          have hne2 : (V.filter fun j ↦ P x j).card ≠ 2 := by
            intro h2
            exact hj0_not_bad (Finset.mem_biUnion.mpr
              ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩, hmem⟩)
          have hpos : 1 ≤ (V.filter fun j ↦ P x j).card := Finset.card_pos.mpr ⟨j0, hmem⟩
          have hne1 := hgood x
          have hge3 : 3 ≤ (V.filter fun j ↦ P x j).card := by omega
          have heq : V'.filter (fun j ↦ P x j) = (V.filter fun j ↦ P x j).erase j0 := by
            ext j; simp only [V', Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hmem]
          omega
        · have heq : V'.filter (fun j ↦ P x j) = V.filter (fun j ↦ P x j) := by
            ext j
            simp only [V', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hjV⟩, hjP⟩; exact ⟨hjV, hjP⟩
            · rintro ⟨hjV, hjP⟩; exact ⟨⟨fun h ↦ hj0x (h ▸ hjP), hjV⟩, hjP⟩
          rw [heq]
          exact hgood x
      obtain ⟨W, hWV', hWcard, hWgood⟩ := ih V' hV'card hV'good
      exact ⟨W, hWV'.trans (Finset.erase_subset j0 V), hWcard, hWgood⟩
  obtain ⟨W, _, hWcard, hWgood⟩ := hshrink (V0.card - n) V0 (by omega) hV0good
  obtain ⟨T, hTlen, hTsub, e, he⟩ := exists_sublist_of_finset S W
  refine ⟨T, hTlen.trans hWcard, hTsub, ?_⟩
  refine isWeightedZeroSum_unitPowSet_one_of_ge_two_not_dvd_odd hn hodd ?_
  intro p hp i hi
  rw [Finset.mem_Icc] at hi
  have hi_lt : i - 1 < n.factorization (⟨p, hp⟩ : n.primeFactors).1 := by dsimp; omega
  let x : ι := ⟨⟨p, hp⟩, ⟨i - 1, hi_lt⟩⟩
  have hcard_eq :
      (Finset.univ.filter fun k : Fin T.length ↦ ¬ p ^ i ∣ T[k].val).card =
        (W.filter fun j ↦ P x j).card := by
    refine Finset.card_nbij' (fun k ↦ (e k).1)
      (fun j ↦ if hj : j ∈ W then e.symm ⟨j, hj⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨(e k).2, ?_⟩
      simpa [P, x, Nat.sub_add_cancel hi.1, he k] using hk
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simp only [hj.1, ↓reduceDIte]
      have hget : T[e.symm ⟨j, hj.1⟩] = S[j] := by
        rw [he]; exact congrArg (fun a : W ↦ S[a.1]) (e.apply_symm_apply ⟨j, hj.1⟩)
      rw [hget]
      simpa [P, x, Nat.sub_add_cancel hi.1] using hj.2
    · intro k _
      simp only [(e k).2, ↓reduceDIte]
      exact e.symm_apply_apply k
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter] at hj
      simp only [hj.1, ↓reduceDIte]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj.1⟩)
  rw [hcard_eq]
  exact hWgood x

/-- For every positive integer `n`, the unit-weighted Gao constant of `ZMod n` satisfies
`E_{U(n)}(n) = n + Ω(n)`. -/
theorem weightedGao_unitPowSet_one {n : ℕ} (hn : n ≠ 0) :
    weightedGao (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) = n + Ω n := by
  have : NeZero n := ⟨hn⟩
  apply le_antisymm
  · rw [weightedGao_le_iff (ZMod.unitPowSet_nonempty n 1)]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    rw [Nat.card_zmod]
    rcases Nat.even_or_odd n with heven | hodd
    · exact hasWeightedZeroSumSubseqOfLength_unitPowSet_one hn heven (two_pow_cardFactors_le hn) hS
    · exact exists_good_sublist_of_odd hn hodd hS
  · have hlb := weightedDavenport_add_card_sub_one_le_weightedGao (ZMod n) (ZMod n)
      (ZMod.unitPowSet_nonempty n 1)
    rw [weightedDavenport_unitPowSet_one hn, Nat.card_zmod] at hlb
    omega

/-- For every `r : ℕ`, the unit-weighted Gao constant of `ZMod (2 ^ r)` equals `2 ^ r + r`. -/
theorem weightedGao_unitPowSet_one_pow_two (r : ℕ) :
    weightedGao (ZMod (2 ^ r)) (ZMod (2 ^ r)) (ZMod.unitPowSet (2 ^ r) 1) = 2 ^ r + r := by
  rw [weightedGao_unitPowSet_one (pow_ne_zero r (by decide)),
    ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]

end UnitWeightedGao

end Papers.arxiv_2203_02665
