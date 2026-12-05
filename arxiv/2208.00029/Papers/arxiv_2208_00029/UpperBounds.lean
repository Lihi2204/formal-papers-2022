module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Siddhartha Jain, "Communication
   Complexity of Collision", arXiv:2208.00029, https://arxiv.org/abs/2208.00029. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00029.Defs
public import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic and randomized upper bounds for `BiCol_N`

This module formalizes the two communication upper bounds from Section 1 (`collision.tex:163-167`)
for the bipartite Collision problem `BiCol_N` (`N = 2 ^ (2 * m)`):

1. A deterministic protocol of cost `O(√N log N)` (`biCol_det_upper_bound`): Alice inspects
   `I := {i | x i = 0^m}`. If `|I| ≠ 2^m`, the input cannot be 1-to-1 and she outputs `true`;
   otherwise she sends `I` to Bob (`2^m · 2m` bits), who checks for a collision among
   `{y i | i ∈ I}`.
2. A public-coin randomized protocol of cost `O(N^{1/4} log N)` (`biCol_rand_upper_bound`): when
   `|I| = 2^m`, Alice samples `k = Θ(N^{1/4})` distinct indices from `I` uniformly at random via
   shared randomness and sends them to Bob, who checks for a collision. By the birthday bound for
   2-to-1 functions, the failure probability on 2-to-1 inputs is at most `1 / 3` (and `0` on 1-to-1
   inputs).

## Main results

* `Papers.arxiv_2208_00029.biCol_det_upper_bound`: deterministic `O(√N log N)` upper bound.
* `Papers.arxiv_2208_00029.biCol_rand_upper_bound`: public-coin randomized `O(N^{1/4} log N)`
  upper bound at error `1 / 3`.
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Cslib.Communication Cslib.Probability Finset

/-! ### Zero-half fiber of `BiCol_N` -/

/-- Indices where Alice's half-number equals the all-zero string `0^m` (`collision.tex:164`). -/
@[expose] def zeroHalfIndices {m : ℕ} (x : Fin (2 ^ (2 * m)) → BitString m) :
    Finset (Fin (2 ^ (2 * m))) :=
  Finset.univ.filter fun i => x i = fun _ => false

/-- For a 1-to-1 `BiCol_N` input, Alice's zero half-number appears exactly `2 ^ m` times. -/
theorem card_zeroHalfIndices_of_isOneToOne {m : ℕ} {x y : Fin (2 ^ (2 * m)) → BitString m}
    (h1 : IsOneToOne (concatHalf x y)) :
    (zeroHalfIndices x).card = 2 ^ m := by
  have hinj : Function.Injective (concatHalf x y) := isOneToOne_iff_injective.mp h1
  have hbij : Function.Bijective (concatHalf x y) :=
    (Fintype.bijective_iff_injective_and_card (concatHalf x y)).mpr
      ⟨hinj, by rw [Fintype.card_fin, BitString.card, two_mul]⟩
  let e : Fin (2 ^ (2 * m)) ≃ BitString (m + m) := Equiv.ofBijective (concatHalf x y) hbij
  let splitEquiv : BitString (m + m) ≃ BitString m × BitString m :=
    { toFun := fun z => (BitString.fstBits z, BitString.sndBits z)
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun z => BitString.append_fstBits_sndBits z
      right_inv := fun p => Prod.ext (BitString.fstBits_append p.1 p.2)
        (BitString.sndBits_append p.1 p.2) }
  let e' : Fin (2 ^ (2 * m)) ≃ BitString m × BitString m := e.trans splitEquiv
  have he' : ∀ i, e' i = (x i, y i) := by
    intro i
    simp [e', e, splitEquiv, concatHalf_apply]
  have hcard : (zeroHalfIndices x).card =
      (Finset.univ.filter fun p : BitString m × BitString m => p.1 = fun _ => false).card := by
    refine Finset.card_bij (fun i _ => e' i) ?_ ?_ ?_
    · intro i hi
      simp only [zeroHalfIndices, mem_filter, mem_univ, true_and] at hi ⊢
      simpa [he' i] using hi
    · intro i₁ _ i₂ _ h
      exact e'.injective h
    · intro p hp
      refine ⟨e'.symm p, ?_, e'.apply_symm_apply p⟩
      simp only [zeroHalfIndices, mem_filter, mem_univ, true_and] at hp ⊢
      have := he' (e'.symm p)
      rw [e'.apply_symm_apply] at this
      exact (congrArg Prod.fst this).symm.trans hp
  rw [hcard]
  have hbij2 :
      (Finset.univ.filter fun p : BitString m × BitString m => p.1 = fun _ => false).card =
        Fintype.card (BitString m) := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.trans hp₂.symm) h
    · intro b _
      exact ⟨(fun _ => false, b), by simp, rfl⟩
  rw [hbij2, BitString.card]

/-- On a 1-to-1 `BiCol_N` input, Bob's half-numbers are injective on `zeroHalfIndices x`. -/
theorem injOn_of_isOneToOne {m : ℕ} {x y : Fin (2 ^ (2 * m)) → BitString m}
    (h1 : IsOneToOne (concatHalf x y)) :
    ∀ i ∈ zeroHalfIndices x, ∀ j ∈ zeroHalfIndices x, y i = y j → i = j := by
  intro i hi j hj hy
  simp only [zeroHalfIndices, mem_filter, mem_univ, true_and] at hi hj
  apply isOneToOne_iff_injective.mp h1
  simp only [concatHalf_apply, hi, hj, hy]

/-- On a 2-to-1 `BiCol_N` input, Bob's half-numbers restricted to `zeroHalfIndices x` are 2-to-1:
every value taken on `zeroHalfIndices x` appears at exactly two indices in `zeroHalfIndices x`. -/
theorem twoToOne_on_zeroHalfIndices {m : ℕ} {x y : Fin (2 ^ (2 * m)) → BitString m}
    (h2 : IsTwoToOne (concatHalf x y)) :
    ∀ i ∈ zeroHalfIndices x,
      ((zeroHalfIndices x).filter fun j => y j = y i).card = 2 := by
  intro i hi
  simp only [zeroHalfIndices, mem_filter, mem_univ, true_and] at hi
  have hset : (zeroHalfIndices x).filter (fun j => y j = y i) =
      Finset.univ.filter (fun j => concatHalf x y j = concatHalf x y i) := by
    ext j
    simp only [zeroHalfIndices, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hxj, hyj⟩
      simp only [concatHalf_apply, hxj, hi, hyj]
    · intro hcat
      have hfst : BitString.fstBits (concatHalf x y j) = BitString.fstBits (concatHalf x y i) :=
        congrArg BitString.fstBits hcat
      have hsnd : BitString.sndBits (concatHalf x y j) = BitString.sndBits (concatHalf x y i) :=
        congrArg BitString.sndBits hcat
      simp only [concatHalf_apply, BitString.fstBits_append, BitString.sndBits_append] at hfst hsnd
      exact ⟨hfst.trans hi, hsnd⟩
  rw [hset]
  exact h2 i

/-- On a 2-to-1 `BiCol_N` input with `|zeroHalfIndices x| = 2 ^ m`, there are two
distinct indices in `zeroHalfIndices x` with the same Bob half-number. -/
theorem exists_collision_in_zeroHalfIndices {m : ℕ}
    {x y : Fin (2 ^ (2 * m)) → BitString m}
    (h2 : IsTwoToOne (concatHalf x y)) (hcard : (zeroHalfIndices x).card = 2 ^ m) :
    ∃ i ∈ zeroHalfIndices x, ∃ j ∈ zeroHalfIndices x, i ≠ j ∧ y i = y j := by
  have hpos : 0 < (zeroHalfIndices x).card := by
    rw [hcard]
    positivity
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have h2i := twoToOne_on_zeroHalfIndices h2 i hi
  have hgt : 1 < ((zeroHalfIndices x).filter fun j => y j = y i).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  simp only [mem_filter] at ha hb
  exact ⟨a, ha.1, b, hb.1, hab, ha.2.trans hb.2.symm⟩

/-! ### Sending tuples of indices in `Protocol` -/

private noncomputable def aliceSendFinTuple {X Y Z : Type*} (k n : ℕ)
    (msg : X → Fin k → Fin (2 ^ n)) (cont : (Fin k → Fin (2 ^ n)) → Protocol X Y Z) :
    Protocol X Y Z :=
  Protocol.aliceSend (k * n)
    (fun x (p : Fin (k * n)) =>
      let q := finProdFinEquiv.symm p
      (BitString.equivFin n).symm (msg x q.1) q.2)
    (fun bits =>
      cont fun a =>
        BitString.equivFin n fun b => bits (finProdFinEquiv (a, b)))

private theorem run_aliceSendFinTuple {X Y Z : Type*} (k n : ℕ)
    (msg : X → Fin k → Fin (2 ^ n)) (cont : (Fin k → Fin (2 ^ n)) → Protocol X Y Z)
    (x : X) (y : Y) :
    (aliceSendFinTuple k n msg cont).run x y = (cont (msg x)).run x y := by
  unfold aliceSendFinTuple
  rw [Protocol.run_aliceSend]
  congr 1
  congr 1
  funext a
  have h : (fun b => (BitString.equivFin n).symm (msg x (finProdFinEquiv.symm
      (finProdFinEquiv (a, b))).1) (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2) =
      (BitString.equivFin n).symm (msg x a) := by
    funext b
    simp
  rw [h, Equiv.apply_symm_apply]

private theorem depth_aliceSendFinTuple_le {X Y Z : Type*} (k n d : ℕ)
    (msg : X → Fin k → Fin (2 ^ n)) (cont : (Fin k → Fin (2 ^ n)) → Protocol X Y Z)
    (hcont : ∀ v, (cont v).depth ≤ d) :
    (aliceSendFinTuple k n msg cont).depth ≤ k * n + d := by
  unfold aliceSendFinTuple
  exact (Protocol.depth_aliceSend_le (h := fun _ => hcont _))

/-- Canonical enumeration of `zeroHalfIndices x` when its cardinality is `2 ^ m` (and a dummy
map otherwise). -/
private noncomputable def enumZeroHalf {m : ℕ} (x : Fin (2 ^ (2 * m)) → BitString m) :
    Fin (2 ^ m) → Fin (2 ^ (2 * m)) :=
  if h : (zeroHalfIndices x).card = 2 ^ m then
    fun i => ((zeroHalfIndices x).orderEmbOfFin h) i
  else
    fun _ => ⟨0, by positivity⟩

private theorem enumZeroHalf_mem {m : ℕ} {x : Fin (2 ^ (2 * m)) → BitString m}
    (h : (zeroHalfIndices x).card = 2 ^ m) (i : Fin (2 ^ m)) :
    enumZeroHalf x i ∈ zeroHalfIndices x := by
  simp only [enumZeroHalf, h, ↓reduceDIte]
  exact Finset.orderEmbOfFin_mem _ h i

private theorem enumZeroHalf_injective {m : ℕ} {x : Fin (2 ^ (2 * m)) → BitString m}
    (h : (zeroHalfIndices x).card = 2 ^ m) :
    Function.Injective (enumZeroHalf x) := by
  simp only [enumZeroHalf, h, ↓reduceDIte]
  exact (Finset.orderEmbOfFin (zeroHalfIndices x) h).injective

private theorem enumZeroHalf_surjective {m : ℕ} {x : Fin (2 ^ (2 * m)) → BitString m}
    (h : (zeroHalfIndices x).card = 2 ^ m) {j : Fin (2 ^ (2 * m))} (hj : j ∈ zeroHalfIndices x) :
    ∃ i : Fin (2 ^ m), enumZeroHalf x i = j := by
  have hmem : j ∈ Set.range ((zeroHalfIndices x).orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]
    exact hj
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, by simp only [enumZeroHalf, h, ↓reduceDIte, hi]⟩

/-! ### Deterministic `O(√N log N)` upper bound -/

/-- Deterministic protocol solving `BiCol_N` (`N = 2 ^ (2 * m)`) in `2 * m * 2 ^ m + 2` bits
(`collision.tex:164`). -/
private noncomputable def biColDetProtocol (m : ℕ) :
    Protocol (Fin (2 ^ (2 * m)) → BitString m) (Fin (2 ^ (2 * m)) → BitString m) Bool :=
  if m = 0 then
    Protocol.output false
  else
    Protocol.alice
      (fun x => decide ((zeroHalfIndices x).card ≠ 2 ^ m))
      (aliceSendFinTuple (2 ^ m) (2 * m) enumZeroHalf fun idxs =>
        Protocol.bob
          (fun y => decide (∃ a b : Fin (2 ^ m), idxs a ≠ idxs b ∧ y (idxs a) = y (idxs b)))
          (Protocol.output false)
          (Protocol.output true))
      (Protocol.output true)

/-- **Deterministic upper bound for `BiCol_N`** (`collision.tex:164`): for `N = 2 ^ (2 * m)`,
`BiCol_N` has a deterministic protocol sending at most `2 * m * 2 ^ m + 2 = O(√N log N)` bits. -/
theorem biCol_det_upper_bound (m : ℕ) :
    Protocol.ecomplexity (biColRel m) Set.univ Set.univ ≤ (2 * m * 2 ^ m + 2 : ℕ) := by
  refine Protocol.ecomplexity_le_iff.mpr ⟨biColDetProtocol m, ?_, ?_⟩
  · intro x _ y _
    by_cases hm : m = 0
    · subst hm
      have : Nonempty (Fin (2 ^ (2 * 0))) := ⟨⟨0, by simp⟩⟩
      simp only [biColDetProtocol, ↓reduceIte, Protocol.run_output]
      cases hf : biColFn 0 x y with
      | none => exact biColRel_of_eq_none hf _
      | some b =>
        rw [biColRel_of_eq_some_iff hf]
        cases b
        · rfl
        · exfalso
          have h2 : IsTwoToOne (concatHalf x y) := by
            rwa [biColFn_apply, colFn_eq_some_true_iff] at hf
          have h20 := h2 ⟨0, by simp⟩
          have hle : (Finset.univ.filter fun j : Fin (2 ^ (2 * 0)) =>
              concatHalf x y j = concatHalf x y ⟨0, by simp⟩).card ≤ 1 :=
            (Finset.card_filter_le _ _).trans (by simp)
          omega
    · have : Nonempty (Fin (2 ^ (2 * m))) := ⟨⟨0, by positivity⟩⟩
      simp only [biColDetProtocol, hm, ↓reduceIte, Protocol.run_alice]
      cases hf : biColFn m x y with
      | none => exact biColRel_of_eq_none hf _
      | some b =>
        rw [biColRel_of_eq_some_iff hf]
        cases b
        · have h1 : IsOneToOne (concatHalf x y) := by
            rwa [biColFn_apply, colFn_eq_some_false_iff] at hf
          have hcard : (zeroHalfIndices x).card = 2 ^ m := card_zeroHalfIndices_of_isOneToOne h1
          simp only [hcard, ne_eq, not_true_eq_false, decide_false, Bool.cond_false,
            run_aliceSendFinTuple, Protocol.run_bob, Protocol.run_output]
          have hno : ¬∃ a b : Fin (2 ^ m), enumZeroHalf x a ≠ enumZeroHalf x b ∧
              y (enumZeroHalf x a) = y (enumZeroHalf x b) := by
            rintro ⟨a, b, hne, hy⟩
            exact hne (injOn_of_isOneToOne h1 _ (enumZeroHalf_mem hcard a)
              _ (enumZeroHalf_mem hcard b) hy)
          simp [hno]
        · have h2 : IsTwoToOne (concatHalf x y) := by
            rwa [biColFn_apply, colFn_eq_some_true_iff] at hf
          by_cases hcard : (zeroHalfIndices x).card = 2 ^ m
          · simp only [hcard, ne_eq, not_true_eq_false, decide_false, Bool.cond_false,
              run_aliceSendFinTuple, Protocol.run_bob, Protocol.run_output]
            obtain ⟨i, hi, j, hj, hij, hyij⟩ :=
              exists_collision_in_zeroHalfIndices h2 hcard
            obtain ⟨a, rfl⟩ := enumZeroHalf_surjective hcard hi
            obtain ⟨b, rfl⟩ := enumZeroHalf_surjective hcard hj
            have hex : ∃ a b : Fin (2 ^ m), enumZeroHalf x a ≠ enumZeroHalf x b ∧
                y (enumZeroHalf x a) = y (enumZeroHalf x b) := ⟨a, b, hij, hyij⟩
            simp [hex]
          · simp [hcard]
  · by_cases hm : m = 0
    · simp [biColDetProtocol, hm]
    · simp only [biColDetProtocol, hm, ↓reduceIte, Protocol.depth_alice, Protocol.depth_output]
      have hsend : (aliceSendFinTuple (2 ^ m) (2 * m) enumZeroHalf fun idxs =>
          Protocol.bob
            (fun y : Fin (2 ^ (2 * m)) → BitString m =>
              decide (∃ a b : Fin (2 ^ m), idxs a ≠ idxs b ∧ y (idxs a) = y (idxs b)))
            (Protocol.output false) (Protocol.output true)).depth ≤ 2 ^ m * (2 * m) + 1 :=
        depth_aliceSendFinTuple_le (2 ^ m) (2 * m) 1 _ _ (fun _ => by simp)
      have hmul : 2 ^ m * (2 * m) = 2 * m * 2 ^ m := mul_comm _ _
      omega

/-! ### Birthday bound for 2-to-1 functions -/

/-- Exact count of injections `r : Fin k ↪ Fin M` whose composition with a 2-to-1 map `f`
remains injective: `∏ t ∈ range k, (M - 2 * t)`. -/
private theorem card_injective_comp_emb_of_twoToOne {M : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin M → α) (hf : ∀ i : Fin M, (Finset.univ.filter fun j => f j = f i).card = 2)
    (k : ℕ) :
    (Finset.univ.filter fun r : Fin k ↪ Fin M => Function.Injective (f ∘ r)).card =
      ∏ t ∈ Finset.range k, (M - 2 * t) := by
  induction k with
  | zero =>
    have hcard : Fintype.card (Fin 0 ↪ Fin M) = 1 := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_zero]
    rw [Finset.prod_range_zero]
    have hfilt : (Finset.univ.filter fun r : Fin 0 ↪ Fin M => Function.Injective (f ∘ r)) =
        Finset.univ := by
      ext r
      simp [Function.Injective]
    rw [hfilt, Finset.card_univ, hcard]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    let S := Finset.univ.filter fun r : Fin k ↪ Fin M => Function.Injective (f ∘ r)
    let T := Finset.univ.filter fun r : Fin (k + 1) ↪ Fin M => Function.Injective (f ∘ r)
    let proj : (Fin (k + 1) ↪ Fin M) → (Fin k ↪ Fin M) := fun r =>
      ⟨fun i => r i.castSucc, r.injective.comp (Fin.castSucc_injective k)⟩
    have hmaps : ∀ r ∈ T, proj r ∈ S := by
      intro r hr
      simp only [T, S, mem_filter, mem_univ, true_and] at hr ⊢
      exact hr.comp (Fin.castSucc_injective k)
    rw [show T.card = ∑ r ∈ S, (T.filter fun r' => proj r' = r).card by
      rw [← Finset.card_biUnion]
      · congr 1
        ext r'
        simp only [mem_biUnion, mem_filter]
        exact ⟨fun h => ⟨proj r', hmaps r' h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_left.mpr fun r' hr₁ hr₂ =>
          hne ((mem_filter.mp hr₁).2.symm.trans (mem_filter.mp hr₂).2)]
    rw [show S.card * (M - 2 * k) = ∑ _r ∈ S, (M - 2 * k) by
      rw [Finset.sum_const, smul_eq_mul]]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [S, mem_filter, mem_univ, true_and] at hr
    let avail : Finset (Fin M) :=
      Finset.univ.filter fun v => f v ∉ Finset.univ.image (f ∘ r)
    have hfiber : (T.filter fun r' => proj r' = r).card = avail.card := by
      refine Finset.card_bij (fun r' _ => r' (Fin.last k)) ?_ ?_ ?_
      · intro r' hr'
        simp only [mem_filter, T, mem_univ, true_and] at hr'
        simp only [avail, mem_filter, mem_univ, true_and, mem_image, Function.comp_apply,
          not_exists]
        intro i hi
        have hlast : Fin.last k = i.castSucc := by
          apply hr'.1
          have hri : r i = r' i.castSucc := by
            have := congrArg (fun g : Fin k ↪ Fin M => g i) hr'.2
            exact this.symm
          simpa [Function.comp_apply, hri] using hi.symm
        exact (Fin.castSucc_ne_last i).symm hlast
      · intro r₁ hr₁ r₂ hr₂ hlast
        simp only [mem_filter] at hr₁ hr₂
        refine DFunLike.ext _ _ fun i => ?_
        refine Fin.lastCases hlast (fun j => ?_) i
        have h1 : r₁ j.castSucc = r j := congrArg (fun g : Fin k ↪ Fin M => g j) hr₁.2
        have h2 : r₂ j.castSucc = r j := congrArg (fun g : Fin k ↪ Fin M => g j) hr₂.2
        exact h1.trans h2.symm
      · intro v hv
        simp only [avail, mem_filter, mem_univ, true_and, mem_image, Function.comp_apply,
          not_exists] at hv
        let fn : Fin (k + 1) → Fin M := Fin.snoc r v
        have hfinj : Function.Injective (f ∘ fn) := by
          intro a b hab
          revert hab
          refine Fin.lastCases ?_ (fun a' => ?_) a
          · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b
            exfalso
            simp only [fn, Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact hv b' hab.symm
          · refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
            · exfalso
              simp only [fn, Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact hv a' hab
            · simp only [fn, Function.comp_apply, Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hr hab)
        have hinj : Function.Injective fn := Function.Injective.of_comp hfinj
        refine ⟨⟨fn, hinj⟩, ?_, by simp [fn]⟩
        simp only [mem_filter, T, mem_univ, true_and]
        refine ⟨hfinj, ?_⟩
        refine DFunLike.ext _ _ fun j => ?_
        simp [proj, fn]
    rw [hfiber]
    let bad : Finset (Fin M) := Finset.univ.filter fun v => f v ∈ Finset.univ.image (f ∘ r)
    have hdisj : Disjoint avail bad := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2
      exact h1 h2
    have hunion : avail ∪ bad = Finset.univ := by
      ext v
      simp only [avail, bad, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact (em _).symm
    have hsum : avail.card + bad.card = M := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hbad : bad.card = 2 * k := by
      have hdecomp : bad = Finset.univ.biUnion fun i : Fin k =>
          Finset.univ.filter fun v : Fin M => f v = f (r i) := by
        ext v
        simp only [bad, mem_filter, mem_univ, true_and, mem_biUnion, mem_image,
          Function.comp_apply]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
      rw [hdecomp, Finset.card_biUnion]
      · simp only [hf (r _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm]
      · intro i _ j _ hij
        exact Finset.disjoint_filter.mpr fun v _ hvi hvj =>
          hij (hr (hvi.symm.trans hvj))
    omega

/-- Birthday-paradox ratio bound: for `2 * k ≤ M` and `M > 0`, the ratio
`(∏ t < k, (M - 2 t)) / (∏ t < k, (M - t))` is at most `exp(-k * (k - 1) / (2 * M))`. -/
private theorem birthday_ratio_le_exp {M k : ℕ} (hM : 0 < M) (hk : 2 * k ≤ M) :
    ((∏ t ∈ Finset.range k, (M - 2 * t) : ℕ) : ℝ) /
      ((∏ t ∈ Finset.range k, (M - t) : ℕ) : ℝ) ≤
      Real.exp (-((k * (k - 1) : ℕ) : ℝ) / (2 * (M : ℝ))) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hden_pos : ∀ t ∈ Finset.range k, (0 : ℝ) < ((M - t : ℕ) : ℝ) := by
    intro t ht
    rw [Finset.mem_range] at ht
    exact Nat.cast_pos.mpr (by omega)
  have hprod_div :
      ((∏ t ∈ Finset.range k, (M - 2 * t) : ℕ) : ℝ) /
        ((∏ t ∈ Finset.range k, (M - t) : ℕ) : ℝ) =
        ∏ t ∈ Finset.range k, (((M - 2 * t : ℕ) : ℝ) / ((M - t : ℕ) : ℝ)) := by
    rw [Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
  rw [hprod_div]
  have hstep : ∀ t ∈ Finset.range k,
      ((M - 2 * t : ℕ) : ℝ) / ((M - t : ℕ) : ℝ) ≤ Real.exp (-(t : ℝ) / (M : ℝ)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hMt : (0 : ℝ) < (M - t : ℕ) := hden_pos t (Finset.mem_range.mpr ht)
    have h1 : ((M - 2 * t : ℕ) : ℝ) / ((M - t : ℕ) : ℝ) ≤ 1 - (t : ℝ) / (M : ℝ) := by
      rw [div_le_iff₀ hMt]
      have hsub1 : ((M - 2 * t : ℕ) : ℝ) = (M : ℝ) - 2 * (t : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have hsub2 : ((M - t : ℕ) : ℝ) = (M : ℝ) - (t : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub1, hsub2]
      have htsq : (0 : ℝ) ≤ (t : ℝ) ^ 2 / (M : ℝ) := by positivity
      have halg : (1 - (t : ℝ) / (M : ℝ)) * ((M : ℝ) - (t : ℝ)) - ((M : ℝ) - 2 * (t : ℝ)) =
          (t : ℝ) ^ 2 / (M : ℝ) := by
        field_simp
        ring
      linarith
    have h2 : 1 - (t : ℝ) / (M : ℝ) ≤ Real.exp (-(t : ℝ) / (M : ℝ)) := by
      have hexp := Real.add_one_le_exp (-(t : ℝ) / (M : ℝ))
      have hsub : -(t : ℝ) / (M : ℝ) + 1 = 1 - (t : ℝ) / (M : ℝ) := by ring
      linarith
    exact h1.trans h2
  have hprod_le :
      ∏ t ∈ Finset.range k, (((M - 2 * t : ℕ) : ℝ) / ((M - t : ℕ) : ℝ)) ≤
        ∏ t ∈ Finset.range k, Real.exp (-(t : ℝ) / (M : ℝ)) := by
    gcongr with t ht
    exact hstep t ht
  refine hprod_le.trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  have hsum : ∑ t ∈ Finset.range k, (-(t : ℝ) / (M : ℝ)) =
      -(∑ t ∈ Finset.range k, (t : ℝ)) / (M : ℝ) := by
    simp_rw [neg_div]
    rw [Finset.sum_neg_distrib, Finset.sum_div]
  rw [hsum]
  have htri : 2 * ∑ t ∈ Finset.range k, (t : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
    have hnat : 2 * ∑ t ∈ Finset.range k, t = k * (k - 1) := by
      have := Finset.sum_range_id_mul_two k
      omega
    have hcast : ((2 * ∑ t ∈ Finset.range k, t : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using hcast
  field_simp
  linarith

/-- Sampled deterministic protocol for `BiCol_N` given a chosen `k`-tuple injection
`r : Fin k ↪ Fin (2 ^ m)` (`collision.tex:166`). -/
private noncomputable def biColSampleProtocol (m k : ℕ) (r : Fin k ↪ Fin (2 ^ m)) :
    Protocol (Fin (2 ^ (2 * m)) → BitString m) (Fin (2 ^ (2 * m)) → BitString m) Bool :=
  Protocol.alice
    (fun x => decide ((zeroHalfIndices x).card ≠ 2 ^ m))
    (aliceSendFinTuple k (2 * m) (fun x i => enumZeroHalf x (r i)) fun idxs =>
      Protocol.bob
        (fun y => decide (∃ a b : Fin k, idxs a ≠ idxs b ∧ y (idxs a) = y (idxs b)))
        (Protocol.output false)
        (Protocol.output true))
    (Protocol.output true)

private theorem depth_biColSampleProtocol_le (m k : ℕ) (r : Fin k ↪ Fin (2 ^ m)) :
    (biColSampleProtocol m k r).depth ≤ k * (2 * m) + 2 := by
  unfold biColSampleProtocol
  simp only [Protocol.depth_alice, Protocol.depth_output]
  have hsend := depth_aliceSendFinTuple_le k (2 * m) 1 (fun x i => enumZeroHalf x (r i))
    (fun idxs => Protocol.bob
      (fun y : Fin (2 ^ (2 * m)) → BitString m =>
        decide (∃ a b : Fin k, idxs a ≠ idxs b ∧ y (idxs a) = y (idxs b)))
      (Protocol.output false) (Protocol.output true))
    (fun _ => by simp)
  omega

/-- **Randomized upper bound for `BiCol_N`** (`collision.tex:166`): for `N = 2 ^ (2 * m)`,
`BiCol_N` has a public-coin randomized protocol with error at most `1 / 3` and communication cost
at most `16 * m * 2 ^ ((m + 1) / 2) + 2 = O(N^{1/4} log N)`. -/
theorem biCol_rand_upper_bound (m : ℕ) :
    PublicCoin.ecomplexity (1 / 3) (biColRel m) Set.univ Set.univ ≤
      (16 * m * 2 ^ ((m + 1) / 2) + 2 : ℕ) := by
  classical
  by_cases hm5 : m < 5
  · refine (PublicCoin.ecomplexity_le_protocol (by norm_num)).trans ?_
    refine (biCol_det_upper_bound m).trans ?_
    norm_cast
    interval_cases m <;> norm_num
  · push Not at hm5
    let M : ℕ := 2 ^ m
    let k : ℕ := 2 * 2 ^ ((m + 1) / 2)
    have h2k_le : 2 * k ≤ M := by
      have hexp : (m + 1) / 2 + 2 ≤ m := by omega
      calc 2 * k = 2 ^ ((m + 1) / 2 + 2) := by
            simp only [k, pow_add, pow_two]; ring
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hexp
    have hk_le : k ≤ M := by omega
    have hne : Nonempty (Fin k ↪ Fin M) :=
      Function.Embedding.nonempty_of_card_le (by simp [hk_le])
    let μ : PublicCoin (Fin (2 ^ (2 * m)) → BitString m)
        (Fin (2 ^ (2 * m)) → BitString m) Bool :=
      (PMF.uniformOfFintype (Fin k ↪ Fin M)).map (biColSampleProtocol m k)
    refine PublicCoin.ecomplexity_le_iff.mpr ⟨μ, ?_, ?_⟩
    · intro x _ y _
      have herr_eq : μ.errorProb (biColRel m) x y =
          ((Finset.univ.filter fun r : Fin k ↪ Fin M =>
            ¬biColRel m x y ((biColSampleProtocol m k r).run x y)).card : ℝ) /
            (Fintype.card (Fin k ↪ Fin M) : ℝ) := by
        simp only [μ, PublicCoin.errorProb, Probability.PMF.errorProb,
          PMF.toOuterMeasure_map_apply]
        have hpre : biColSampleProtocol m k ⁻¹'
            {p | ¬biColRel m x y (p.run x y)} =
            {r | ¬biColRel m x y ((biColSampleProtocol m k r).run x y)} := rfl
        rw [hpre, PMF.toOuterMeasure_uniformOfFintype_toReal]
        simp only [Set.mem_ofPred, M]
      rw [herr_eq]
      have hline :
          ((Finset.univ.filter fun r : Fin k ↪ Fin M =>
            ¬biColRel m x y ((biColSampleProtocol m k r).run x y)).card : ℝ) /
              (Fintype.card (Fin k ↪ Fin M) : ℝ) ≤ 1 / 3 := by
        have : Nonempty (Fin (2 ^ (2 * m))) := ⟨⟨0, by positivity⟩⟩
        cases hf : biColFn m x y with
        | none =>
          -- Off-promise (`none`): error probability is 0.
          have hempty : (Finset.univ.filter fun r : Fin k ↪ Fin M =>
              ¬biColRel m x y ((biColSampleProtocol m k r).run x y)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro r _
            simp [biColRel_of_eq_none hf]
          rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
          norm_num
        | some b =>
          cases b
          · -- 1-to-1 case: error probability is 0.
            have h1 : IsOneToOne (concatHalf x y) := by
              rwa [biColFn_apply, colFn_eq_some_false_iff] at hf
            have hcard : (zeroHalfIndices x).card = M := card_zeroHalfIndices_of_isOneToOne h1
            have hempty : (Finset.univ.filter fun r : Fin k ↪ Fin M =>
                ¬biColRel m x y ((biColSampleProtocol m k r).run x y)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro r _
              simp only [not_not, biColRel_of_eq_some_iff hf, biColSampleProtocol,
                Protocol.run_alice, M, hcard, ne_eq, not_true_eq_false, decide_false,
                Bool.cond_false, run_aliceSendFinTuple, Protocol.run_bob, Protocol.run_output]
              have hno : ¬∃ a b : Fin k, enumZeroHalf x (r a) ≠ enumZeroHalf x (r b) ∧
                  y (enumZeroHalf x (r a)) = y (enumZeroHalf x (r b)) := by
                rintro ⟨a, b, hne', hy⟩
                exact hne' (injOn_of_isOneToOne h1 _ (enumZeroHalf_mem hcard (r a))
                  _ (enumZeroHalf_mem hcard (r b)) hy)
              simp [hno]
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
            norm_num
          · -- 2-to-1 case: either `|I| ≠ M` (error 0) or birthday bound `≤ 1 / 3`.
            have h2 : IsTwoToOne (concatHalf x y) := by
              rwa [biColFn_apply, colFn_eq_some_true_iff] at hf
            by_cases hcard : (zeroHalfIndices x).card = M
            · have hsub : (Finset.univ.filter fun r : Fin k ↪ Fin M =>
                  ¬biColRel m x y ((biColSampleProtocol m k r).run x y)) =
                  Finset.univ.filter fun r : Fin k ↪ Fin M =>
                    Function.Injective ((fun i => y (enumZeroHalf x i)) ∘ r) := by
                ext r
                simp only [mem_filter, mem_univ, true_and, biColRel_of_eq_some_iff hf,
                  biColSampleProtocol, Protocol.run_alice, M, hcard, ne_eq, not_true_eq_false,
                  decide_false, Bool.cond_false, run_aliceSendFinTuple, Protocol.run_bob,
                  Protocol.run_output]
                constructor
                · intro hrun a b hab
                  by_contra hne_ab
                  have hex : ∃ a b : Fin k, enumZeroHalf x (r a) ≠ enumZeroHalf x (r b) ∧
                      y (enumZeroHalf x (r a)) = y (enumZeroHalf x (r b)) :=
                    ⟨a, b, fun h => hne_ab (r.injective (enumZeroHalf_injective hcard h)), hab⟩
                  simp [hex] at hrun
                · intro hinj
                  have hno : ¬∃ a b : Fin k, enumZeroHalf x (r a) ≠ enumZeroHalf x (r b) ∧
                      y (enumZeroHalf x (r a)) = y (enumZeroHalf x (r b)) := by
                    rintro ⟨a, b, hne', hy⟩
                    exact hne' (congrArg (fun j => enumZeroHalf x (r j)) (hinj hy))
                  simp [hno]
              have hf2 : ∀ i : Fin M,
                  (Finset.univ.filter fun j : Fin M =>
                    y (enumZeroHalf x j) = y (enumZeroHalf x i)).card = 2 := by
                intro i
                have hbi := twoToOne_on_zeroHalfIndices h2 (enumZeroHalf x i)
                  (enumZeroHalf_mem hcard i)
                rw [← hbi]
                refine Finset.card_bij (fun j _ => enumZeroHalf x j) ?_ ?_ ?_
                · intro j hj
                  simp only [mem_filter, mem_univ, true_and] at hj ⊢
                  exact ⟨enumZeroHalf_mem hcard j, hj⟩
                · intro j₁ _ j₂ _ h
                  exact enumZeroHalf_injective hcard h
                · intro v hv
                  simp only [mem_filter] at hv
                  obtain ⟨j, rfl⟩ := enumZeroHalf_surjective hcard hv.1
                  exact ⟨j, by simp [hv.2], rfl⟩
              have hnum := card_injective_comp_emb_of_twoToOne (fun i => y (enumZeroHalf x i)) hf2 k
              have hden : Fintype.card (Fin k ↪ Fin M) = ∏ t ∈ Finset.range k, (M - t) := by
                rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
                  Nat.descFactorial_eq_prod_range]
              rw [hsub, hnum, hden]
              refine (birthday_ratio_le_exp (by positivity) h2k_le).trans ?_
              have hk16 : 16 ≤ k := by
                have : 3 ≤ (m + 1) / 2 := by omega
                have hpow : 2 ^ 3 ≤ 2 ^ ((m + 1) / 2) := Nat.pow_le_pow_right (by norm_num) this
                simp only [k]
                omega
              have hksq : 4 * M ≤ k * k := by
                have hexp : m ≤ 2 * ((m + 1) / 2) := by omega
                calc 4 * M = 4 * 2 ^ m := rfl
                  _ ≤ 4 * 2 ^ (2 * ((m + 1) / 2)) :=
                    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) hexp)
                  _ = 4 * (2 ^ ((m + 1) / 2)) ^ 2 := by rw [pow_mul']
                  _ = k * k := by simp only [k]; ring
              have hexp_ge : (15 : ℝ) / 8 ≤ ((k * (k - 1) : ℕ) : ℝ) / (2 * (M : ℝ)) := by
                have hMpos : (0 : ℝ) < M := by positivity
                rw [div_le_div_iff₀ (by norm_num) (by positivity)]
                have h16k : 15 * (k * k) ≤ 16 * (k * (k - 1)) := by
                  have hk1 : 1 ≤ k := by omega
                  zify [hk1]
                  nlinarith
                have hnat : 15 * (2 * M) ≤ (k * (k - 1)) * 8 := by nlinarith
                exact_mod_cast hnat
              have hexp_bound : Real.exp (-((k * (k - 1) : ℕ) : ℝ) / (2 * (M : ℝ))) ≤
                  Real.exp (-((15 : ℝ) / 8)) := by
                rw [Real.exp_le_exp, neg_div]
                linarith
              refine hexp_bound.trans ?_
              rw [Real.exp_neg]
              have h3 : (3 : ℝ) ≤ Real.exp ((15 : ℝ) / 8) := by
                have hsum := Real.sum_le_exp_of_nonneg (x := (15 : ℝ) / 8) (by norm_num) 3
                simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
                norm_num at hsum
                linarith
              rw [inv_eq_one_div]
              exact one_div_le_one_div_of_le (by norm_num) h3
            · have hempty : (Finset.univ.filter fun r : Fin k ↪ Fin M =>
                  ¬biColRel m x y ((biColSampleProtocol m k r).run x y)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro r _
                simp [biColRel_of_eq_some_iff hf, biColSampleProtocol, M, hcard]
              rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
              norm_num
      exact hline
    · rw [PublicCoin.depth_le_iff]
      intro p hp
      simp only [μ, PMF.mem_support_map_iff] at hp
      obtain ⟨r, _, rfl⟩ := hp
      norm_cast
      refine (depth_biColSampleProtocol_le m k r).trans ?_
      simp only [k]
      have hmul : 2 * 2 ^ ((m + 1) / 2) * (2 * m) = 4 * m * 2 ^ ((m + 1) / 2) := by ring
      have hle : 4 * m * 2 ^ ((m + 1) / 2) ≤ 16 * m * 2 ^ ((m + 1) / 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

end Papers.arxiv_2208_00029
