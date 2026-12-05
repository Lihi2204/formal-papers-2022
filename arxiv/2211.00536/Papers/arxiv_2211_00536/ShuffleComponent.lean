module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Durmić, Alex Han, Pamela E. Harris,
   Rodrigo Ribeiro, Mei Yin, "Probabilistic Parking Functions", arXiv:2211.00536
   (arXiv:2211.00536v1), arXiv math.CO, https://arxiv.org/abs/2211.00536v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.BorelMarginal
public import Papers.arxiv_2211_00536.Invariance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parking Function Shuffles and Last-Car Conditional Distribution

This module formalizes parking function shuffles (`concatShiftedWord`, `IsWordShuffle`,
`IsParkingShuffle`, `isParkingShuffle_example_fin8`), the operational no-jump shuffle decomposition
for `n - 1` cars leaving spot `k : Fin n` vacant, and the conditional law `Q_{n, p}`
(`lastCarCondMeasure`, `lastCarCondPMF`) of the last car's preference given `OneWayAllPark`,
including its closed-form polynomial formula, street-reversal symmetry, convex-combination form,
and `p = 1` reduction to `parkingMarginal`.

## Source correspondence

* `ms.tex` (`arXiv:2211.00536v1`):
  `\label{sec:impactppin}`,
  `\eqref{eq:kk}`, `\eqref{eq:ss}`, `\eqref{eq: abel}`, `\label{sec:rate}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2211_00536

open scoped ENNReal ProbabilityTheory
open Combinatorics MeasureTheory ProbabilityTheory

public section

/-! ### Parking function shuffles -/

/-- Concatenation of `α : Fin k.1 → Fin k.1` and the `(k.1 + 1)`-shifted word of
`β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1)` into a preference word `Fin (n - 1) → Fin n`. -/
def concatShiftedWord {n : ℕ} (k : Fin n) (α : Fin k.1 → Fin k.1)
    (β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1)) (i : Fin (n - 1)) : Fin n :=
  if hi : i.1 < k.1 then ⟨(α ⟨i.1, hi⟩).1, (α ⟨i.1, hi⟩).2.trans k.2⟩
  else ⟨(β ⟨i.1 - k.1, by omega⟩).1 + k.1 + 1, by have := (β ⟨i.1 - k.1, by omega⟩).2; omega⟩

/-- Definitional unfolding of `concatShiftedWord`. -/
theorem concatShiftedWord_def {n : ℕ} (k : Fin n) (α : Fin k.1 → Fin k.1)
    (β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1)) (i : Fin (n - 1)) :
    concatShiftedWord k α β i = if hi : i.1 < k.1 then ⟨(α ⟨i.1, hi⟩).1, (α ⟨i.1, hi⟩).2.trans k.2⟩
      else ⟨(β ⟨i.1 - k.1, by omega⟩).1 + k.1 + 1,
        by have := (β ⟨i.1 - k.1, by omega⟩).2; omega⟩ := by rfl

/-- Predicate asserting that `γ : Fin (n - 1) → Fin n` is a permutation (shuffle) of
`concatShiftedWord k α β`. -/
def IsWordShuffle {n : ℕ} (k : Fin n) (γ : Fin (n - 1) → Fin n)
    (α : Fin k.1 → Fin k.1) (β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1)) : Prop :=
  ∃ σ : Equiv.Perm (Fin (n - 1)), γ = concatShiftedWord k α β ∘ σ

/-- Definitional equality for `IsWordShuffle`. -/
theorem isWordShuffle_def {n : ℕ} (k : Fin n) (γ : Fin (n - 1) → Fin n)
    (α : Fin k.1 → Fin k.1) (β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1)) :
    IsWordShuffle k γ α β = ∃ σ : Equiv.Perm (Fin (n - 1)), γ = concatShiftedWord k α β ∘ σ := by
  rfl

/-- Equivalence characterization of `IsWordShuffle`. -/
theorem isWordShuffle_iff {n : ℕ} {k : Fin n} {γ : Fin (n - 1) → Fin n}
    {α : Fin k.1 → Fin k.1} {β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1)} :
    IsWordShuffle k γ α β ↔ ∃ σ : Equiv.Perm (Fin (n - 1)), γ = concatShiftedWord k α β ∘ σ := by
  rfl

/-- Predicate asserting that `γ : Fin (n - 1) → Fin n` is a parking function shuffle of classical
parking functions `α` on `Fin k.1` and `β` on `Fin (n - 1 - k.1)`. -/
def IsParkingShuffle {n : ℕ} (k : Fin n) (γ : Fin (n - 1) → Fin n)
    (α : Fin k.1 → Fin k.1) (β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1)) : Prop :=
  IsParkingFunction α ∧ IsParkingFunction β ∧ IsWordShuffle k γ α β

/-- Definitional equality for `IsParkingShuffle`. -/
theorem isParkingShuffle_def {n : ℕ} (k : Fin n) (γ : Fin (n - 1) → Fin n)
    (α : Fin k.1 → Fin k.1) (β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1)) :
    IsParkingShuffle k γ α β =
      (IsParkingFunction α ∧ IsParkingFunction β ∧ IsWordShuffle k γ α β) := by rfl

/-- Equivalence characterization of `IsParkingShuffle`. -/
theorem isParkingShuffle_iff {n : ℕ} {k : Fin n} {γ : Fin (n - 1) → Fin n}
    {α : Fin k.1 → Fin k.1} {β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1)} :
    IsParkingShuffle k γ α β ↔
      IsParkingFunction α ∧ IsParkingFunction β ∧ IsWordShuffle k γ α β := by rfl

/-- Explicit `Fin 8` parking function shuffle witness: for zero-indexed `k = 3`,
`α = ![1, 0, 1]`, and `β = ![0, 1, 3, 2]`, the word `![1, 4, 1, 7, 6, 0, 5]` is a parking
function shuffle of `α` and `β`. -/
theorem isParkingShuffle_example_fin8 :
    IsParkingShuffle (3 : Fin 8) (![1, 4, 1, 7, 6, 0, 5] : Fin 7 → Fin 8)
      (![1, 0, 1] : Fin 3 → Fin 3) (![0, 1, 3, 2] : Fin 4 → Fin 4) :=
  let σ : Equiv.Perm (Fin 7) := ⟨![0, 3, 2, 5, 6, 1, 4], ![0, 5, 2, 1, 6, 3, 4],
    fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  ⟨by decide, by decide, σ, funext fun i ↦ by fin_cases i <;> decide⟩

/-! ### Operational no-jump shuffle decomposition for `n - 1` cars -/

private def embLeft {n : ℕ} (k : Fin n) (x : Fin k.1) : Fin n := ⟨x.1, x.2.trans k.2⟩
private def embRight {n : ℕ} (k : Fin n) (y : Fin (n - 1 - k.1)) : Fin n :=
  ⟨y.1 + k.1 + 1, by have := y.2; omega⟩
private def glueOcc {n : ℕ} (k : Fin n) (occL : Finset (Fin k.1))
    (occR : Finset (Fin (n - 1 - k.1))) : Finset (Fin n) :=
  occL.image (embLeft k) ∪ occR.image (embRight k)

private theorem notMem_glueOcc_self {n : ℕ} (k : Fin n) (occL : Finset (Fin k.1))
    (occR : Finset (Fin (n - 1 - k.1))) : k ∉ glueOcc k occL occR := by
  simp only [glueOcc, Finset.mem_union, Finset.mem_image, embLeft, embRight, Fin.ext_iff]
  rintro (⟨x, _, _⟩ | ⟨y, _, _⟩) <;> [have := x.2; skip] <;> omega

private theorem embLeft_mem_glueOcc {n : ℕ} (k : Fin n) (occL : Finset (Fin k.1))
    (occR : Finset (Fin (n - 1 - k.1))) (x : Fin k.1) :
    embLeft k x ∈ glueOcc k occL occR ↔ x ∈ occL := by
  simp only [glueOcc, Finset.mem_union, Finset.mem_image, embLeft, embRight, Fin.ext_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hx', e⟩ ↦ Fin.ext e ▸ hx') fun ⟨_, _, _⟩ ↦ by have := x.2; omega,
    fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩

private theorem oneWayStep_glueOcc_embLeft {n : ℕ} (k : Fin n) (occL : Finset (Fin k.1))
    (occR : Finset (Fin (n - 1 - k.1))) (x : Fin k.1) (dir : Bool) :
    oneWayStep (glueOcc k occL occR) (embLeft k x) dir = match oneWayStep occL x dir with
      | some s => some (embLeft k s) | none => if dir then some k else none := by
  by_cases hx : x ∈ occL; swap
  · rw [oneWayStep_of_notMem dir hx,
      oneWayStep_of_notMem dir (mt (embLeft_mem_glueOcc k _ _ x).mp hx)]
  have hxG := (embLeft_mem_glueOcc k occL occR x).mpr hx
  rw [oneWayStep_def, oneWayStep_def]; simp only [hx, hxG, not_true_eq_false, ↓reduceIte]
  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · set AL := Finset.univ.filter fun z : Fin k.1 ↦ z < x ∧ z ∉ occL
    set AG := Finset.univ.filter fun j : Fin n ↦ j < embLeft k x ∧ j ∉ glueOcc k occL occR
    have hm z : z ∈ AL ↔ embLeft k z ∈ AG := by
      simp only [AL, AG, Finset.mem_filter, Finset.mem_univ, true_and, embLeft_mem_glueOcc]; rfl
    by_cases hL : AL.Nonempty
    · have hG : AG.Nonempty := let ⟨z, hz⟩ := hL; ⟨embLeft k z, (hm z).mp hz⟩
      simp only [hL, hG, ↓reduceDIte, Option.some.injEq]
      exact le_antisymm (Finset.max'_le AG hG _ fun j hj ↦ Finset.le_max' AL
        ⟨j.1, (Finset.mem_filter.mp hj).2.1.trans x.2⟩ ((hm _).mpr hj))
        (Finset.le_max' AG _ ((hm _).mp (Finset.max'_mem AL hL)))
    · have hG : ¬ AG.Nonempty := fun ⟨j, hj⟩ ↦
        hL ⟨⟨j.1, (Finset.mem_filter.mp hj).2.1.trans x.2⟩, (hm _).mpr hj⟩
      simp only [hL, hG, ↓reduceDIte]
  · set AL := Finset.univ.filter fun z : Fin k.1 ↦ x < z ∧ z ∉ occL
    set AG := Finset.univ.filter fun j : Fin n ↦ embLeft k x < j ∧ j ∉ glueOcc k occL occR
    have hkG : k ∈ AG := Finset.mem_filter.mpr ⟨Finset.mem_univ k, x.2, notMem_glueOcc_self k _ _⟩
    have hm z : z ∈ AL ↔ embLeft k z ∈ AG := by
      simp only [AL, AG, Finset.mem_filter, Finset.mem_univ, true_and, embLeft_mem_glueOcc]; rfl
    by_cases hL : AL.Nonempty <;> simp only [hL, show AG.Nonempty from ⟨k, hkG⟩, ↓reduceDIte,
      Option.some.injEq]
    · exact le_antisymm (Finset.min'_le AG _ ((hm _).mp (Finset.min'_mem AL hL)))
        (Finset.le_min' AG ⟨k, hkG⟩ _ fun j hj ↦ if hjk : j < k then Finset.min'_le AL ⟨j.1, hjk⟩
          ((hm _).mpr hj) else le_trans (AL.min' hL).2.le (not_lt.mp hjk))
    · exact le_antisymm (Finset.min'_le AG k hkG) (Finset.le_min' AG ⟨k, hkG⟩ k fun j hj ↦
        not_lt.mp fun hjk ↦ hL ⟨⟨j.1, hjk⟩, (hm _).mpr hj⟩)

private theorem oneWayStep_glueOcc_embRight {n : ℕ} (k : Fin n) (occL : Finset (Fin k.1))
    (occR : Finset (Fin (n - 1 - k.1))) (y : Fin (n - 1 - k.1)) (dir : Bool) :
    oneWayStep (glueOcc k occL occR) (embRight k y) dir = match oneWayStep occR y dir with
      | some s => some (embRight k s) | none => if dir then none else some k := by
  have h1 : n - 1 - k.1 = k.rev.1 := by simp [Fin.val_rev]; omega
  have h2 : k.1 = n - 1 - k.rev.1 := by simp [Fin.val_rev]; omega
  let fR : Fin (n - 1 - k.1) ↪ Fin k.rev.1 :=
    ⟨Fin.cast h1 ∘ Fin.rev, (Fin.cast_injective h1).comp Fin.rev_injective⟩
  let fL : Fin k.1 ↪ Fin (n - 1 - k.rev.1) :=
    ⟨Fin.cast h2 ∘ Fin.rev, (Fin.cast_injective h2).comp Fin.rev_injective⟩
  have heR z : embLeft k.rev (fR z) = (embRight k z).rev := by
    ext; simp [embLeft, embRight, fR, Fin.val_rev]; have := z.2; omega
  have heL z : embRight k.rev (fL z) = (embLeft k z).rev := by
    ext; simp [embLeft, embRight, fL, Fin.val_rev]; have := z.2; have := k.2; omega
  have hglue : glueOcc k.rev (occR.map fR) (occL.map fL) =
      (glueOcc k occL occR).map ⟨Fin.rev, Fin.rev_injective⟩ := by
    simp only [glueOcc, Finset.map_eq_image, Finset.image_union, Finset.image_image,
      Function.Embedding.coeFn_mk, Function.comp_def, heR, heL]; exact Finset.union_comm _ _
  have hcast : oneWayStep (occR.map fR) (fR y) (!dir) = (oneWayStep occR y dir).map fR := by
    have hmap : occR.map fR = (occR.map ⟨Fin.rev, Fin.rev_injective⟩).map
        ⟨Fin.cast h1, Fin.cast_injective h1⟩ := by ext x; simp [fR]
    have hcast' : ∀ (a b : ℕ) (h : a = b) (occ : Finset (Fin a)) (pref : Fin a),
        oneWayStep (occ.map ⟨Fin.cast h, Fin.cast_injective h⟩) (Fin.cast h pref) (!dir) =
          (oneWayStep occ pref (!dir)).map (Fin.cast h) := fun _ _ h _ _ ↦ by subst h; simp
    change oneWayStep (occR.map fR) (Fin.cast h1 y.rev) (!dir) = _
    rw [hmap, hcast' _ _ h1, oneWayStep_rev, Option.map_map]; rfl
  have hstep := oneWayStep_glueOcc_embLeft k.rev (occR.map fR) (occL.map fL) (fR y) (!dir)
  rw [hglue, heR y, oneWayStep_rev, hcast] at hstep
  have hres := congrArg (Option.map Fin.rev) hstep
  simp only [Option.map_map, show Fin.rev ∘ Fin.rev = id from funext Fin.rev_rev,
    Option.map_id, id_eq] at hres
  rw [hres]; cases oneWayStep occR y dir <;> [cases dir <;> simp; simp [heR _]]

private theorem card_filter_lt_eq_orderIso_symm {M m : ℕ} (S : Finset (Fin M)) (hS : S.card = m)
    {i : Fin M} (hi : i ∈ S) :
    (S.filter fun j : Fin M ↦ j.1 < i.1).card = ((S.orderIsoOfFin hS).symm ⟨i, hi⟩).1 := by
  let e := S.orderIsoOfFin hS; let a₀ : Fin m := e.symm ⟨i, hi⟩; rw [← Finset.card_fin a₀.1]
  exact (Finset.card_bij (fun (a : Fin a₀.1) _ ↦ (e ⟨a.1, a.2.trans a₀.2⟩).1)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨(e _).2, show e ⟨a.1, a.2.trans a₀.2⟩ < ⟨i, hi⟩ by
      simpa [a₀] using e.lt_iff_lt.mpr (show (⟨a.1, a.2.trans a₀.2⟩ : Fin m) < a₀ from a.2)⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp (e.injective (Subtype.ext h)))) fun j hj ↦
      ⟨⟨(e.symm ⟨j, (Finset.mem_filter.mp hj).1⟩).1,
        e.symm.lt_iff_lt.mpr (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by simp⟩).symm

private theorem card_filter_lt_succ {M : ℕ} (S : Finset (Fin M)) (i : Fin M) :
    (S.filter fun j : Fin M ↦ j.1 < i.1 + 1).card =
      (S.filter fun j : Fin M ↦ j.1 < i.1).card + if i ∈ S then 1 else 0 := by
  by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte, add_zero]
  · rw [show S.filter (fun j : Fin M ↦ j.1 < i.1 + 1) =
        insert i (S.filter fun j : Fin M ↦ j.1 < i.1) from by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp h2).elim (fun h ↦ Or.inr ⟨h1, h⟩) Or.inl,
        fun h ↦ h.elim (fun h' ↦ ⟨Fin.ext h' ▸ hi, by omega⟩) fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩,
      Finset.card_insert_of_notMem (by simp)]
  · congr 1; ext j; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne (Nat.lt_succ_iff.mp h2)
      fun he ↦ hi (Fin.ext he ▸ h1)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_succ_of_lt h2⟩⟩

private theorem card_sdiff_fin_sub_one {n k₁ : ℕ} {S : Finset (Fin (n - 1))} (hS : S.card = k₁) :
    (Finset.univ \ S).card = n - 1 - k₁ := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]

private def glueFun {n k₁ : ℕ} (S : Finset (Fin (n - 1))) (hS : S.card = k₁) {T : Type*}
    (fL : Fin k₁ → T) (fR : Fin (n - 1 - k₁) → T) (i : Fin (n - 1)) : T :=
  if hi : i ∈ S then fL ((S.orderIsoOfFin hS).symm ⟨i, hi⟩)
  else fR (((Finset.univ \ S).orderIsoOfFin (card_sdiff_fin_sub_one hS)).symm
    ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)

private abbrev glueShuffleWord {n : ℕ} (k : Fin n) (S : Finset (Fin (n - 1))) (hS : S.card = k.1)
    (α : Fin k.1 → Fin k.1) (β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1)) : Fin (n - 1) → Fin n :=
  glueFun S hS (embLeft k ∘ α) (embRight k ∘ β)

private abbrev glueShuffleCoins {n : ℕ} (k : Fin n) (S : Finset (Fin (n - 1))) (hS : S.card = k.1)
    (ωL : Fin k.1 → Bool) (ωR : Fin (n - 1 - k.1) → Bool) : Fin (n - 1) → Bool :=
  glueFun S hS ωL ωR

private theorem glueFun_left {n k₁ : ℕ} (S : Finset (Fin (n - 1))) (hS : S.card = k₁) {T : Type*}
    (fL : Fin k₁ → T) (fR : Fin (n - 1 - k₁) → T) (a : Fin k₁) :
    glueFun S hS fL fR (S.orderIsoOfFin hS a).1 = fL a := by
  simp only [glueFun, (S.orderIsoOfFin hS a).2, ↓reduceDIte, Subtype.coe_eta,
    OrderIso.symm_apply_apply]

private theorem glueFun_right {n k₁ : ℕ} (S : Finset (Fin (n - 1))) (hS : S.card = k₁) {T : Type*}
    (fL : Fin k₁ → T) (fR : Fin (n - 1 - k₁) → T) (b : Fin (n - 1 - k₁)) :
    glueFun S hS fL fR (((Finset.univ \ S).orderIsoOfFin (card_sdiff_fin_sub_one hS)) b).1 =
      fR b := by
  have hi := (Finset.mem_sdiff.mp
    (((Finset.univ \ S).orderIsoOfFin (card_sdiff_fin_sub_one hS)) b).2).2
  simp only [glueFun, hi, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply]

private theorem eq_glueShuffleWord_of {n : ℕ} (k : Fin n) (γ : Fin (n - 1) → Fin n)
    (hS : (Finset.univ.filter fun i : Fin (n - 1) ↦ γ i < k).card = k.1) (hne : ∀ i, γ i ≠ k) :
    let S := Finset.univ.filter fun i : Fin (n - 1) ↦ γ i < k
    let eL := S.orderIsoOfFin hS
    let eR := (Finset.univ \ S).orderIsoOfFin (card_sdiff_fin_sub_one hS)
    γ = glueShuffleWord k S hS
      (fun a ↦ ⟨(γ (eL a).1).1, (Finset.mem_filter.mp (eL a).2).2⟩)
      (fun b ↦ ⟨(γ (eR b).1).1 - (k.1 + 1), by have := (γ (eR b).1).2; have := b.2; omega⟩) :=
  funext fun i ↦ by
    dsimp only [glueShuffleWord, glueFun, Function.comp_apply]; split_ifs with hi
    · ext; simp [embLeft]
    · have hgt : k.1 < (γ i).1 := lt_of_le_of_ne (not_lt.mp fun h ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (Fin.val_ne_of_ne (hne i)).symm
      ext; simp [embRight]; omega

private theorem eq_glueShuffleCoins {n : ℕ} (k : Fin n) (S : Finset (Fin (n - 1)))
    (hS : S.card = k.1) (ω' : Fin (n - 1) → Bool) :
    ω' = glueShuffleCoins k S hS (fun a ↦ ω' (S.orderIsoOfFin hS a).1)
      (fun b ↦ ω' (((Finset.univ \ S).orderIsoOfFin (card_sdiff_fin_sub_one hS)) b).1) :=
  funext fun i ↦ by dsimp only [glueShuffleCoins, glueFun]; split_ifs <;> simp

section GlueShuffle
variable {n : ℕ} (k : Fin n) (S : Finset (Fin (n - 1))) (hS : S.card = k.1)
  (α : Fin k.1 → Fin k.1) (β : Fin (n - 1 - k.1) → Fin (n - 1 - k.1))
  (ωL : Fin k.1 → Bool) (ωR : Fin (n - 1 - k.1) → Bool)

private theorem glueShuffle_forward : ∀ t : ℕ, t ≤ n - 1 →
    (∀ a : Fin k.1, a.1 < (S.filter fun i ↦ i.1 < t).card → (oneWayParkAt α ωL a).isSome) →
    (∀ b : Fin (n - 1 - k.1), b.1 < ((Finset.univ \ S).filter fun i ↦ i.1 < t).card →
      (oneWayParkAt β ωR b).isSome) →
    (∀ i : Fin (n - 1), i.1 < t →
      (oneWayParkAt (glueShuffleWord k S hS α β) (glueShuffleCoins k S hS ωL ωR) i).isSome) ∧
    oneWayOccupiedBefore (glueShuffleWord k S hS α β) (glueShuffleCoins k S hS ωL ωR) t =
      glueOcc k (oneWayOccupiedBefore α ωL (S.filter fun i ↦ i.1 < t).card)
        (oneWayOccupiedBefore β ωR ((Finset.univ \ S).filter fun i ↦ i.1 < t).card)
  | 0, _, _, _ => by simp [glueOcc]
  | t + 1, ht, hL, hR => by
    have htm : t < n - 1 := Nat.lt_of_succ_le ht; let i₀ : Fin (n - 1) := ⟨t, htm⟩
    have hcL_s := card_filter_lt_succ S i₀; have hcR_s := card_filter_lt_succ (Finset.univ \ S) i₀
    obtain ⟨ih_some, ih_occ⟩ := glueShuffle_forward t (le_of_lt htm)
      (fun a ha ↦ hL a (ha.trans_le (Finset.card_le_card
        (Finset.monotone_filter_right S fun _ _ ↦ Nat.lt_succ_of_lt))))
      (fun b hb ↦ hR b (hb.trans_le (Finset.card_le_card
        (Finset.monotone_filter_right (Finset.univ \ S) fun _ _ ↦ Nat.lt_succ_of_lt))))
    by_cases hi₀ : i₀ ∈ S
    · let a₀ := (S.orderIsoOfFin hS).symm ⟨i₀, hi₀⟩
      have hcL : (S.filter fun i ↦ i.1 < t).card = a₀.1 := card_filter_lt_eq_orderIso_symm S hS hi₀
      have hi₀C : i₀ ∉ Finset.univ \ S := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hi₀
      simp only [hi₀, hi₀C, ↓reduceIte, add_zero] at hcL_s hcR_s
      obtain ⟨sL, hsL⟩ := Option.isSome_iff_exists.mp (hL a₀ (by dsimp only [i₀] at hcL_s; omega))
      have hstep : oneWayParkAt (glueShuffleWord k S hS α β) (glueShuffleCoins k S hS ωL ωR) i₀ =
          some (embLeft k sL) := by
        rw [oneWayParkAt_def, ih_occ, hcL]; simp only [glueShuffleWord, glueShuffleCoins, glueFun,
          hi₀, ↓reduceDIte, Function.comp_apply, oneWayStep_glueOcc_embLeft]
        change (match oneWayParkAt α ωL a₀ with
          | some s => some (embLeft k s) | none => if ωL a₀ then some k else none) = _; rw [hsL]
      refine ⟨fun i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (ih_some i)
        fun heq ↦ by rw [show i = i₀ from Fin.ext heq, hstep]; rfl, ?_⟩
      rw [hcL_s, hcR_s, show t + 1 = i₀.1 + 1 from rfl, oneWayOccupiedBefore_succ_fin, hstep]
      dsimp only [i₀] at hcL ⊢; rw [ih_occ, hcL, oneWayOccupiedBefore_succ_fin, hsL]
      ext x; simp only [glueOcc, Finset.image_insert, Finset.mem_union, Finset.mem_insert]; tauto
    · have hi₀C : i₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀⟩
      let b₀ := ((Finset.univ \ S).orderIsoOfFin (card_sdiff_fin_sub_one hS)).symm ⟨i₀, hi₀C⟩
      have hcR : ((Finset.univ \ S).filter fun i ↦ i.1 < t).card = b₀.1 :=
        card_filter_lt_eq_orderIso_symm (Finset.univ \ S) (card_sdiff_fin_sub_one hS) hi₀C
      simp only [hi₀, hi₀C, ↓reduceIte, add_zero] at hcL_s hcR_s
      obtain ⟨sR, hsR⟩ := Option.isSome_iff_exists.mp (hR b₀ (by dsimp only [i₀] at hcR_s; omega))
      have hstep : oneWayParkAt (glueShuffleWord k S hS α β) (glueShuffleCoins k S hS ωL ωR) i₀ =
          some (embRight k sR) := by
        rw [oneWayParkAt_def, ih_occ, hcR]; simp only [glueShuffleWord, glueShuffleCoins, glueFun,
          hi₀, ↓reduceDIte, Function.comp_apply, oneWayStep_glueOcc_embRight]
        change (match oneWayParkAt β ωR b₀ with
          | some s => some (embRight k s) | none => if ωR b₀ then none else some k) = _; rw [hsR]
      refine ⟨fun i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (ih_some i)
        fun heq ↦ by rw [show i = i₀ from Fin.ext heq, hstep]; rfl, ?_⟩
      rw [hcL_s, hcR_s, show t + 1 = i₀.1 + 1 from rfl, oneWayOccupiedBefore_succ_fin, hstep]
      dsimp only [i₀] at hcR ⊢; rw [ih_occ, hcR, oneWayOccupiedBefore_succ_fin, hsR]
      ext x; simp only [glueOcc, Finset.image_insert, Finset.mem_union, Finset.mem_insert]; tauto

private theorem glueShuffle_backward : ∀ t : ℕ, t ≤ n - 1 →
    (∀ i : Fin (n - 1), i.1 < t →
      (oneWayParkAt (glueShuffleWord k S hS α β) (glueShuffleCoins k S hS ωL ωR) i).isSome) →
    k ∉ oneWayOccupiedBefore (glueShuffleWord k S hS α β) (glueShuffleCoins k S hS ωL ωR) t →
    (∀ a : Fin k.1, a.1 < (S.filter fun i ↦ i.1 < t).card → (oneWayParkAt α ωL a).isSome) ∧
    (∀ b : Fin (n - 1 - k.1), b.1 < ((Finset.univ \ S).filter fun i ↦ i.1 < t).card →
      (oneWayParkAt β ωR b).isSome)
  | 0, _, _, _ => by simp
  | t + 1, ht, hall, hk_not => by
    have htm : t < n - 1 := Nat.lt_of_succ_le ht; let i₀ : Fin (n - 1) := ⟨t, htm⟩
    have hcL_s := card_filter_lt_succ S i₀; have hcR_s := card_filter_lt_succ (Finset.univ \ S) i₀
    obtain ⟨ihL, ihR⟩ := glueShuffle_backward t (le_of_lt htm)
      (fun i hi ↦ hall i (Nat.lt_succ_of_lt hi))
      (fun hm ↦ hk_not (oneWayOccupiedBefore_mono _ _ (Nat.le_succ t) hm))
    obtain ⟨_, ih_occ⟩ := glueShuffle_forward k S hS α β ωL ωR t (le_of_lt htm) ihL ihR
    by_cases hi₀ : i₀ ∈ S
    · let a₀ := (S.orderIsoOfFin hS).symm ⟨i₀, hi₀⟩
      have hcL : (S.filter fun i ↦ i.1 < t).card = a₀.1 := card_filter_lt_eq_orderIso_symm S hS hi₀
      have hi₀C : i₀ ∉ Finset.univ \ S := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hi₀
      simp only [i₀, hi₀, hi₀C, ↓reduceIte, add_zero, hcL] at hcL_s hcR_s
      have ha₀ : (oneWayParkAt α ωL a₀).isSome := Option.isSome_iff_ne_none.mpr fun hpL ↦ by
        have hs : oneWayParkAt (glueShuffleWord k S hS α β) (glueShuffleCoins k S hS ωL ωR) i₀ =
            if ωL a₀ then some k else none := by
          rw [oneWayParkAt_def, ih_occ, hcL]; simp only [glueShuffleWord, glueShuffleCoins, glueFun,
            hi₀, ↓reduceDIte, Function.comp_apply, oneWayStep_glueOcc_embLeft]
          change (match oneWayParkAt α ωL a₀ with
            | some s => some (embLeft k s) | none => if ωL a₀ then some k else none) = _; rw [hpL]
        cases hd : ωL a₀
        · have hi := hall i₀ (Nat.lt_succ_self t); simp [hs, hd] at hi
        · rw [show t + 1 = i₀.1 + 1 from rfl, oneWayOccupiedBefore_succ_fin, hs, hd] at hk_not
          exact hk_not (Finset.mem_insert_self k _)
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ihR b (by rwa [← hcR_s])⟩; rw [hcL_s] at ha
      exact (Nat.lt_succ_iff_lt_or_eq.mp ha).elim (fun h ↦ ihL a (hcL.symm ▸ h)) (Fin.ext · ▸ ha₀)
    · have hi₀C : i₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀⟩
      let b₀ := ((Finset.univ \ S).orderIsoOfFin (card_sdiff_fin_sub_one hS)).symm ⟨i₀, hi₀C⟩
      have hcR : ((Finset.univ \ S).filter fun i ↦ i.1 < t).card = b₀.1 :=
        card_filter_lt_eq_orderIso_symm (Finset.univ \ S) (card_sdiff_fin_sub_one hS) hi₀C
      simp only [i₀, hi₀, hi₀C, ↓reduceIte, add_zero, hcR] at hcL_s hcR_s
      have hb₀ : (oneWayParkAt β ωR b₀).isSome := Option.isSome_iff_ne_none.mpr fun hpR ↦ by
        have hs : oneWayParkAt (glueShuffleWord k S hS α β) (glueShuffleCoins k S hS ωL ωR) i₀ =
            if ωR b₀ then none else some k := by
          rw [oneWayParkAt_def, ih_occ, hcR]; simp only [glueShuffleWord, glueShuffleCoins, glueFun,
            hi₀, ↓reduceDIte, Function.comp_apply, oneWayStep_glueOcc_embRight]
          change (match oneWayParkAt β ωR b₀ with
            | some s => some (embRight k s) | none => if ωR b₀ then none else some k) = _; rw [hpR]
        cases hd : ωR b₀
        · rw [show t + 1 = i₀.1 + 1 from rfl, oneWayOccupiedBefore_succ_fin, hs, hd] at hk_not
          exact hk_not (Finset.mem_insert_self k _)
        · have hi := hall i₀ (Nat.lt_succ_self t); simp [hs, hd] at hi
      refine ⟨fun a ha ↦ ihL a (by rwa [← hcL_s]), fun b hb ↦ ?_⟩; rw [hcR_s] at hb
      exact (Nat.lt_succ_iff_lt_or_eq.mp hb).elim (fun h ↦ ihR b (hcR.symm ▸ h)) (Fin.ext · ▸ hb₀)

private theorem occupiedFinal_eq_erase_iff (γ : Fin (n - 1) → Fin n) (ω' : Fin (n - 1) → Bool) :
    oneWayOccupiedFinal γ ω' = Finset.univ.erase k ↔
      OneWayAllPark γ ω' ∧ k ∉ oneWayOccupiedFinal γ ω' := by
  rw [oneWayAllPark_iff_card_occupiedFinal]
  have hc : (Finset.univ.erase k).card = n - 1 := by simp [Finset.card_erase_of_mem]
  exact ⟨fun h ↦ ⟨h ▸ hc, h ▸ Finset.notMem_erase k _⟩, fun ⟨hcard, hnot⟩ ↦
    Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnot⟩) (by omega)⟩

private theorem glueShuffle_allPark_iff :
    ((∀ i : Fin (n - 1),
        (oneWayParkAt (glueShuffleWord k S hS α β) (glueShuffleCoins k S hS ωL ωR) i).isSome) ∧
      oneWayOccupiedFinal (glueShuffleWord k S hS α β) (glueShuffleCoins k S hS ωL ωR) =
        Finset.univ.erase k) ↔ OneWayAllPark α ωL ∧ OneWayAllPark β ωR := by
  have hcL : (S.filter fun i : Fin (n - 1) ↦ i.1 < n - 1).card = k.1 := by
    rw [Finset.filter_true_of_mem fun i _ ↦ i.2]; exact hS
  have hcR : ((Finset.univ \ S).filter fun i : Fin (n - 1) ↦ i.1 < n - 1).card = n - 1 - k.1 := by
    rw [Finset.filter_true_of_mem fun i _ ↦ i.2, card_sdiff_fin_sub_one hS]
  refine ⟨fun ⟨hall, hfin⟩ ↦ ?_, fun ⟨hL, hR⟩ ↦ ?_⟩
  · obtain ⟨hL, hR⟩ := glueShuffle_backward k S hS α β ωL ωR (n - 1) le_rfl (fun i _ ↦ hall i)
      (by rw [← oneWayOccupiedFinal_def, hfin]; exact Finset.notMem_erase k _)
    exact ⟨oneWayAllPark_iff.mpr fun a ↦ hL a (hcL.symm ▸ a.2),
      oneWayAllPark_iff.mpr fun b ↦ hR b (hcR.symm ▸ b.2)⟩
  · obtain ⟨hsome, hocc⟩ := glueShuffle_forward k S hS α β ωL ωR (n - 1) le_rfl
      (fun a _ ↦ hL a) (fun b _ ↦ hR b)
    have hall : OneWayAllPark _ _ := oneWayAllPark_iff.mpr fun i ↦ hsome i i.2
    exact ⟨hall, (occupiedFinal_eq_erase_iff k _ _).mpr ⟨hall,
      by rw [oneWayOccupiedFinal_def, hocc]; exact notMem_glueOcc_self k _ _⟩⟩

end GlueShuffle

private theorem card_and_ne_of_occupiedFinal_eq_erase {n : ℕ} (k : Fin n)
    (γ : Fin (n - 1) → Fin n) (ω' : Fin (n - 1) → Bool)
    (hall : ∀ i : Fin (n - 1), (oneWayParkAt γ ω' i).isSome)
    (hfin : oneWayOccupiedFinal γ ω' = Finset.univ.erase k) :
    (Finset.univ.filter fun i : Fin (n - 1) ↦ γ i < k).card = k.1 ∧ ∀ i, γ i ≠ k := by
  have hk_not : k ∉ oneWayOccupiedFinal γ ω' := hfin ▸ Finset.notMem_erase k _
  have hk_bef (r : Fin (n - 1)) : k ∉ oneWayOccupiedBefore γ ω' r.1 := fun hm ↦
    hk_not (oneWayOccupiedBefore_mono γ ω' (le_of_lt r.2) hm)
  let f : Fin (n - 1) → Fin n := fun i ↦ (oneWayParkAt γ ω' i).get (hall i)
  have hf_eq i : oneWayParkAt γ ω' i = some (f i) := (Option.some_get (hall i)).symm
  have hf_mem i : f i ∈ oneWayOccupiedFinal γ ω' := oneWayOccupiedBefore_mono γ ω' i.2
    (oneWayOccupiedBefore_succ_fin γ ω' i ▸ hf_eq i ▸ Finset.mem_insert_self (f i) _)
  have hf_ne i : f i ≠ k := fun hfk ↦ hk_not (hfk ▸ hf_mem i)
  have hinj : Function.Injective f := fun _ _ hfi ↦ by
    by_contra hne_i; exact oneWayParkAt_ne_of_ne hne_i (hf_eq _) (hf_eq _) hfi
  have himg : Finset.univ.image f = Finset.univ.erase k := Finset.eq_of_subset_of_card_le
    (fun _ hs ↦ let ⟨_, _, h⟩ := Finset.mem_image.mp hs; h ▸ hfin ▸ hf_mem _)
    (by simp [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem])
  have hno i : γ i < k ↔ f i < k := (oneWayStep_no_jump (hf_eq i) (hk_bef i) (hf_ne i)).1
  refine ⟨?_, fun i hγk ↦ hf_ne i (Option.some.inj ((hf_eq i).symm.trans
    (by rw [oneWayParkAt_def, hγk, oneWayStep_of_notMem _ (hk_bef i)])))⟩
  rw [← Finset.card_image_of_injective _ hinj, show (Finset.univ.filter fun i ↦ γ i < k).image f =
      Finset.univ.filter (fun s : Fin n ↦ s < k) from by
    ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hik, hfi⟩ ↦ hfi ▸ (hno i).mp hik, fun hsk ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp
        (himg.symm ▸ Finset.mem_erase.mpr ⟨ne_of_lt hsk, Finset.mem_univ s⟩)
      exact ⟨i, (hno i).mpr hsk, rfl⟩⟩, ← Finset.card_range k.1]
  exact Finset.card_bij (fun (s : Fin n) _ ↦ s.1)
    (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans k.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩

/-- **Operational no-jump shuffle decomposition**: when `n - 1` cars act on `Fin n` under
preference word `γ : Fin (n - 1) → Fin n` and coin sequence `ω' : Fin (n - 1) → Bool`, all `n - 1`
cars park leaving spot `k : Fin n` vacant if and only if exact count `k.1` of cars prefer spots
`< k`, no car prefers `k`, and along the order isomorphisms onto `{i | γ i < k}` and its complement
both restricted sub-protocols satisfy `OneWayAllPark`. -/
theorem oneWayAllPark_occupiedFinal_eq_erase_iff {n : ℕ} (k : Fin n)
    (γ : Fin (n - 1) → Fin n) (ω' : Fin (n - 1) → Bool) :
    ((∀ i : Fin (n - 1), (oneWayParkAt γ ω' i).isSome) ∧
        oneWayOccupiedFinal γ ω' = Finset.univ.erase k) ↔
      ∃ hS : (Finset.univ.filter fun i : Fin (n - 1) ↦ γ i < k).card = k.1,
        (∀ i : Fin (n - 1), γ i ≠ k) ∧
        (let S := Finset.univ.filter fun i : Fin (n - 1) ↦ γ i < k
         let eL : Fin k.1 ≃o S := S.orderIsoOfFin hS
         let hC : (Finset.univ \ S).card = n - 1 - k.1 := by
           rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
             Fintype.card_fin, hS]
         let eR : Fin (n - 1 - k.1) ≃o ↥(Finset.univ \ S) := (Finset.univ \ S).orderIsoOfFin hC
         OneWayAllPark (fun a : Fin k.1 ↦
             (⟨(γ (eL a).1).1, (Finset.mem_filter.mp (eL a).2).2⟩ : Fin k.1))
           (fun a : Fin k.1 ↦ ω' (eL a).1) ∧
         OneWayAllPark (fun b : Fin (n - 1 - k.1) ↦
             (⟨(γ (eR b).1).1 - (k.1 + 1),
               by have := (γ (eR b).1).2; have := b.2; omega⟩ : Fin (n - 1 - k.1)))
           (fun b : Fin (n - 1 - k.1) ↦ ω' (eR b).1)) := by
  let S := Finset.univ.filter fun i : Fin (n - 1) ↦ γ i < k
  refine ⟨fun ⟨hall, hfin⟩ ↦ ?_, fun ⟨hS, hne, hLR⟩ ↦ ?_⟩
  · obtain ⟨hS, hne⟩ := card_and_ne_of_occupiedFinal_eq_erase k γ ω' hall hfin
    refine ⟨hS, hne, (glueShuffle_allPark_iff k S hS _ _ _ _).mp ?_⟩
    rwa [← eq_glueShuffleWord_of k γ hS hne, ← eq_glueShuffleCoins k S hS ω']
  · rw [eq_glueShuffleWord_of k γ hS hne, eq_glueShuffleCoins k S hS ω']
    exact (glueShuffle_allPark_iff k S hS _ _ _ _).mpr hLR

/-! ### Weighted Pollak shuffle counts and last-car decomposition -/

private noncomputable def shuffleTerm (n s : ℕ) : ℝ :=
  ((n - 1).choose s : ℝ) * ((n - s : ℕ) : ℝ) ^ ((n : ℤ) - (s : ℤ) - 2) *
    ((s : ℝ) + 1) ^ ((s : ℤ) - 1)

private theorem shuffleTerm_symm {n : ℕ} (k : Fin n) :
    shuffleTerm n (n - 1 - k.1) = ((n - 1).choose (n - 1 - k.1) : ℝ) *
      ((k.1 + 1 : ℝ) ^ ((k.1 : ℤ) - 1)) *
      ((n - k.1 : ℝ) ^ (((n - 1 - k.1 : ℕ) : ℤ) - 1)) := by
  dsimp only [shuffleTerm]
  rw [show (n - (n - 1 - k.1) : ℕ) = k.1 + 1 by have := k.2; omega,
    show (n : ℤ) - ((n - 1 - k.1 : ℕ) : ℤ) - 2 = (k.1 : ℤ) - 1 by have := k.2; omega,
    show (((n - 1 - k.1 : ℕ) : ℝ) + 1) = (n : ℝ) - (k.1 : ℝ) by
      rw [Nat.cast_sub (Nat.le_sub_one_of_lt k.2), Nat.cast_sub k.pos]; ring]
  push_cast; rfl

/-- Total `coinWeight p` summed over all `(γ, ω')` on `Fin (n - 1) → Fin n` leaving spot `k : Fin n`
vacant after all `n - 1` cars park equals
`((n - 1).choose (n - 1 - k.1)) * (k.1 + 1) ^ (k.1 - 1) * (n - k.1) ^ (n - 1 - k.1 - 1)`. -/
theorem sum_coinWeight_oneWayOccupiedFinal_eq_erase {n : ℕ} (k : Fin n) (p : ℝ) :
    (∑ γ : Fin (n - 1) → Fin n,
      ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin (n - 1) → Bool ↦
          (∀ i : Fin (n - 1), (oneWayParkAt γ ω' i).isSome) ∧
            oneWayOccupiedFinal γ ω' = Finset.univ.erase k),
        coinWeight p ω') =
      ((n - 1).choose (n - 1 - k.1) : ℝ) * ((k.1 + 1 : ℝ) ^ ((k.1 : ℤ) - 1)) *
        ((n - k.1 : ℝ) ^ (((n - 1 - k.1 : ℕ) : ℤ) - 1)) := by
  classical
  let innerSum (γ : Fin (n - 1) → Fin n) : ℝ :=
    ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin (n - 1) → Bool ↦
        (∀ i : Fin (n - 1), (oneWayParkAt γ ω' i).isSome) ∧
          oneWayOccupiedFinal γ ω' = Finset.univ.erase k), coinWeight p ω'
  have hpart (γ : Fin (n - 1) → Fin n) : innerSum γ =
      ∑ S ∈ (Finset.univ : Finset (Fin (n - 1))).powersetCard k.1,
        if (∀ i, γ i ≠ k) ∧ (Finset.univ.filter fun i ↦ γ i < k) = S then innerSum γ else 0 := by
    by_cases hv : (∀ i, γ i ≠ k) ∧ (Finset.univ.filter fun i ↦ γ i < k).card = k.1
    · symm; refine (Finset.sum_eq_single (Finset.univ.filter fun i ↦ γ i < k)
        (fun S _ hne ↦ by simp only [ite_eq_right_iff]; exact fun h ↦ absurd h.2.symm hne)
        (fun hm ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv.2⟩) hm)).trans ?_
      simp [hv.1]
    · have h0 : innerSum γ = 0 := Finset.sum_eq_zero fun ω' hω' ↦
        let ⟨hall, hfin⟩ := (Finset.mem_filter.mp hω').2
        let ⟨hS, hne⟩ := card_and_ne_of_occupiedFinal_eq_erase k γ ω' hall hfin; absurd ⟨hne, hS⟩ hv
      symm; rw [h0]; exact Finset.sum_eq_zero fun S hS ↦ by
        simp only [ite_eq_right_iff]; exact fun h ↦ absurd ⟨h.1, h.2 ▸
          (Finset.mem_powersetCard.mp hS).2⟩ hv
  have hpow (m : ℕ) : ((m + 1 : ℝ) ^ (m - 1)) = ((m + 1 : ℝ) ^ ((m : ℤ) - 1)) := by
    rcases m with _ | m
    · norm_num
    · rw [Nat.add_sub_cancel]; push_cast; rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by ring, zpow_natCast]
  change ∑ γ ∈ Finset.univ, innerSum γ = _
  rw [Finset.sum_congr rfl fun γ _ ↦ hpart γ, Finset.sum_comm]
  have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin (n - 1))).powersetCard k.1,
      (∑ γ : Fin (n - 1) → Fin n,
        if (∀ i, γ i ≠ k) ∧ (Finset.univ.filter fun i ↦ γ i < k) = S then innerSum γ else 0) =
        ((k.1 + 1 : ℝ) ^ ((k.1 : ℤ) - 1)) *
          ((n - k.1 : ℝ) ^ (((n - 1 - k.1 : ℕ) : ℤ) - 1)) := fun S hSm ↦ by
    have hS : S.card = k.1 := (Finset.mem_powersetCard.mp hSm).2
    let eL := S.orderIsoOfFin hS
    let eR := (Finset.univ \ S).orderIsoOfFin (card_sdiff_fin_sub_one hS)
    have hcw ωL ωR : coinWeight p (glueShuffleCoins k S hS ωL ωR) =
        coinWeight p ωL * coinWeight p ωR := by
      rw [coinWeight_def, coinWeight_def, coinWeight_def,
        ← Finset.union_sdiff_of_subset (Finset.subset_univ S),
        Finset.prod_union Finset.disjoint_sdiff]
      refine congrArg₂ (· * ·)
        ((Finset.prod_bij (fun a _ ↦ (eL a).1) (fun a _ ↦ (eL a).2)
          (fun _ _ _ _ h ↦ eL.injective (Subtype.ext h))
          (fun i hi ↦ ⟨eL.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
          fun a _ ↦ by dsimp only [eL, glueShuffleCoins]; simp only [glueFun_left]).symm)
        ((Finset.prod_bij (fun b _ ↦ (eR b).1) (fun b _ ↦ (eR b).2)
          (fun _ _ _ _ h ↦ eR.injective (Subtype.ext h))
          (fun i hi ↦ ⟨eR.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
          fun b _ ↦ by dsimp only [eR, glueShuffleCoins]; simp only [glueFun_right]).symm)
    have hinner α β :
        innerSum (glueShuffleWord k S hS α β) = oneWayParkProb p α * oneWayParkProb p β := by
      rw [oneWayParkProb_def, oneWayParkProb_def, Finset.sum_mul_sum, ← Finset.sum_product']
      refine (Finset.sum_bij' (fun q _ ↦ glueShuffleCoins k S hS q.1 q.2)
        (fun ω' _ ↦ (fun a ↦ ω' (eL a).1, fun b ↦ ω' (eR b).1))
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (glueShuffle_allPark_iff k S hS α β q.1 q.2).mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2,
             (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2⟩⟩)
        (fun ω' hω' ↦ by
          have hLR := (glueShuffle_allPark_iff k S hS α β _ _).mp
            (eq_glueShuffleCoins k S hS ω' ▸ (Finset.mem_filter.mp hω').2)
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLR.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLR.2⟩⟩)
        (fun q _ ↦ Prod.ext
          (funext fun a ↦ by dsimp only [eL, glueShuffleCoins]; exact glueFun_left S hS _ _ a)
          (funext fun b ↦ by dsimp only [eR, glueShuffleCoins]; exact glueFun_right S hS _ _ b))
        (fun ω' _ ↦ (eq_glueShuffleCoins k S hS ω').symm)
        fun q _ ↦ (hcw q.1 q.2).symm).symm
    rw [← Finset.sum_filter, show (∑ γ ∈ Finset.univ.filter (fun γ : Fin (n - 1) → Fin n ↦
          (∀ i, γ i ≠ k) ∧ (Finset.univ.filter fun i ↦ γ i < k) = S), innerSum γ) =
        ∑ pAB : (Fin k.1 → Fin k.1) × (Fin (n - 1 - k.1) → Fin (n - 1 - k.1)),
          oneWayParkProb p pAB.1 * oneWayParkProb p pAB.2 from
      (Finset.sum_bij (fun pAB _ ↦ glueShuffleWord k S hS pAB.1 pAB.2)
        (fun pAB _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i hv ↦ by
            have hv' := congrArg Fin.val hv
            dsimp only [glueShuffleWord, glueFun, Function.comp_apply] at hv'
            split_ifs at hv' with hi
            · change (pAB.1 _).1 = k.1 at hv'; have := (pAB.1 (eL.symm ⟨i, hi⟩)).2; omega
            · change (pAB.2 _).1 + k.1 + 1 = k.1 at hv'; omega,
          by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
             dsimp only [glueShuffleWord, glueFun, Function.comp_apply]; split_ifs with hi
             · exact ⟨fun _ ↦ hi, fun _ ↦ (pAB.1 _).2⟩
             · exact ⟨fun hlt ↦ by change _ + k.1 + 1 < k.1 at hlt; omega, (absurd · hi)⟩⟩)
        (fun _ _ _ _ h ↦ Prod.ext
          (funext fun a ↦ Fin.ext (by
            have hv := congrArg Fin.val (congrFun h (eL a).1)
            dsimp only [eL, glueShuffleWord] at hv; rwa [glueFun_left, glueFun_left] at hv))
          (funext fun b ↦ Fin.ext (by
            have hv := congrArg Fin.val (congrFun h (eR b).1)
            dsimp only [eR, glueShuffleWord] at hv; rw [glueFun_right, glueFun_right] at hv
            dsimp only [Function.comp_apply, embRight] at hv; omega)))
        (fun γ hγ ↦ by
          obtain ⟨hne, hγS⟩ := (Finset.mem_filter.mp hγ).2
          have heq := (eq_glueShuffleWord_of k γ (hγS ▸ hS) hne).symm; subst hγS
          exact ⟨(_, _), Finset.mem_univ _, heq⟩)
        fun pAB _ ↦ (hinner pAB.1 pAB.2).symm).symm,
      Fintype.sum_prod_type, ← Finset.sum_mul_sum, sum_oneWayParkProb p, sum_oneWayParkProb p,
      hpow k.1, hpow (n - 1 - k.1)]
    congr 2; rw [show ((n - 1 - k.1 : ℕ) : ℝ) + 1 = ((n - 1 - k.1 + 1 : ℕ) : ℝ) by norm_cast,
      show n - 1 - k.1 + 1 = n - k.1 by have := k.2; omega, Nat.cast_sub (le_of_lt k.2)]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.choose_symm (by have := k.2; omega)]

private theorem oneWayOccupiedBefore_snoc_of_le {m n : ℕ} (γ : Fin m → Fin n) (j : Fin n)
    (ω' : Fin m → Bool) (b : Bool) :
    ∀ r : ℕ, r ≤ m → oneWayOccupiedBefore (Fin.snoc γ j) (Fin.snoc ω' b) r =
      oneWayOccupiedBefore γ ω' r
  | 0, _ => rfl
  | r + 1, hr => by
    have hrm : r < m := Nat.lt_of_succ_le hr; have hrm1 : r < m + 1 := Nat.lt_succ_of_lt hrm
    rw [oneWayOccupiedBefore_succ, oneWayOccupiedBefore_succ]
    simp only [hrm1, hrm, ↓reduceDIte, oneWayOccupiedBefore_snoc_of_le γ j ω' b r (le_of_lt hrm)]
    rw [show (⟨r, hrm1⟩ : Fin (m + 1)) = (⟨r, hrm⟩ : Fin m).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Total `oneWayParkProb p α` over all preference vectors `α : Fin n → Fin n` with last entry `j`
decomposes into weighted Pollak shuffle terms across the unique vacant spot `k : Fin n` left by the
first `n - 1` cars. -/
theorem sum_oneWayParkProb_filter_last_eq {n : ℕ} (p : ℝ) (j : Fin n) :
    (∑ α ∈ Finset.univ.filter
        (fun α : Fin n → Fin n ↦ α ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j),
      oneWayParkProb p α) =
      (1 - p) * (∑ k ∈ Finset.univ.filter (· < j),
          ((n - 1).choose (n - 1 - k.1) : ℝ) * ((k.1 + 1 : ℝ) ^ ((k.1 : ℤ) - 1)) *
            ((n - k.1 : ℝ) ^ (((n - 1 - k.1 : ℕ) : ℤ) - 1))) +
        ((n - 1).choose (n - 1 - j.1) : ℝ) * ((j.1 + 1 : ℝ) ^ ((j.1 : ℤ) - 1)) *
          ((n - j.1 : ℝ) ^ (((n - 1 - j.1 : ℕ) : ℤ) - 1)) +
        p * (∑ k ∈ Finset.univ.filter (j < ·),
          ((n - 1).choose (n - 1 - k.1) : ℝ) * ((k.1 + 1 : ℝ) ^ ((k.1 : ℤ) - 1)) *
            ((n - k.1 : ℝ) ^ (((n - 1 - k.1 : ℕ) : ℤ) - 1))) := by
  classical
  rcases n with _ | m; · exact Fin.elim0 j
  rw [show (⟨m + 1 - 1, Nat.sub_lt j.pos Nat.one_pos⟩ : Fin (m + 1)) = Fin.last m from
    Fin.ext (Nat.succ_sub_one m)]
  let snocEquiv : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
    ⟨fun q ↦ Fin.snoc q.1 q.2, fun ω ↦ (Fin.init ω, ω (Fin.last m)),
      fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp), Fin.snoc_init_self⟩
  have hcw (ω' : Fin m → Bool) (b : Bool) :
      coinWeight p (Fin.snoc ω' b) = coinWeight p ω' * (if b then p else 1 - p) := by
    rw [coinWeight_def, coinWeight_def, Fin.prod_univ_castSucc]; simp
  have hall_snoc γ (ω' : Fin m → Bool) (b : Bool) :
      OneWayAllPark (Fin.snoc γ j) (Fin.snoc ω' b) ↔
        (∀ i : Fin m, (oneWayParkAt γ ω' i).isSome) ∧
          (oneWayStep (oneWayOccupiedFinal γ ω') j b).isSome := by
    rw [oneWayAllPark_iff, Fin.forall_fin_succ']
    exact and_congr (forall_congr' fun i ↦ by
      simp [oneWayParkAt_def, oneWayOccupiedBefore_snoc_of_le γ j ω' b i.1 (le_of_lt i.2)])
      (by simp [oneWayParkAt_def, oneWayOccupiedBefore_snoc_of_le γ j ω' b m le_rfl,
        oneWayOccupiedFinal_def])
  have hstep_wt (k : Fin (m + 1)) (ω' : Fin m → Bool) :
      (∑ b : Bool, if (oneWayStep (Finset.univ.erase k) j b).isSome then
          coinWeight p (Fin.snoc ω' b) else 0) =
        coinWeight p ω' * (if k < j then 1 - p else if k = j then 1 else p) := by
    simp_rw [hcw, Fintype.sum_bool]
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · have ht : ¬ (Finset.univ.filter fun x ↦ j < x ∧ x = k).Nonempty := fun ⟨x, hx⟩ ↦
        nomatch lt_asymm hlt ((Finset.mem_filter.mp hx).2.2 ▸ (Finset.mem_filter.mp hx).2.1)
      have hf : (Finset.univ.filter fun x ↦ x < j ∧ x = k).Nonempty := ⟨k, by simp [hlt]⟩
      simp [oneWayStep_def, Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ j⟩, ht, hf, hlt]
    · rw [oneWayStep_of_notMem true (Finset.notMem_erase k _),
        oneWayStep_of_notMem false (Finset.notMem_erase k _)]; simp; ring
    · have ht : (Finset.univ.filter fun x ↦ j < x ∧ x = k).Nonempty := ⟨k, by simp [hgt]⟩
      have hf : ¬ (Finset.univ.filter fun x ↦ x < j ∧ x = k).Nonempty := fun ⟨x, hx⟩ ↦
        nomatch lt_asymm hgt ((Finset.mem_filter.mp hx).2.2 ▸ (Finset.mem_filter.mp hx).2.1)
      simp [oneWayStep_def, Finset.mem_erase.mpr ⟨hgt.ne, Finset.mem_univ j⟩, ht, hf,
        not_lt_of_gt hgt, hgt.ne']
  have hprob_snoc γ : oneWayParkProb p (Fin.snoc γ j) =
      ∑ k : Fin (m + 1), (∑ ω' ∈ Finset.univ.filter (fun ω' : Fin m → Bool ↦
          (∀ i : Fin m, (oneWayParkAt γ ω' i).isSome) ∧
            oneWayOccupiedFinal γ ω' = Finset.univ.erase k), coinWeight p ω') *
        (if k < j then 1 - p else if k = j then 1 else p) := by
    rw [oneWayParkProb_def, Finset.sum_filter, ← snocEquiv.sum_comp, Fintype.sum_prod_type]
    have hrow ω' : (∑ b : Bool, if OneWayAllPark (Fin.snoc γ j) (snocEquiv (ω', b)) then
            coinWeight p (snocEquiv (ω', b)) else 0) =
          ∑ k : Fin (m + 1), (if (∀ i : Fin m, (oneWayParkAt γ ω' i).isSome) ∧
              oneWayOccupiedFinal γ ω' = Finset.univ.erase k then coinWeight p ω' else 0) *
            (if k < j then 1 - p else if k = j then 1 else p) := by
      dsimp only [snocEquiv, Equiv.coe_fn_mk]; simp_rw [hall_snoc]
      by_cases hall' : ∀ i : Fin m, (oneWayParkAt γ ω' i).isSome
      · have hcard := (oneWayAllPark_iff_card_occupiedFinal γ ω').mp (oneWayAllPark_iff.mpr hall')
        obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (show
          (Finset.univ \ oneWayOccupiedFinal γ ω').card = 1 by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, hcard]; omega)
        have hfin_eq : oneWayOccupiedFinal γ ω' = Finset.univ.erase k₀ :=
          (occupiedFinal_eq_erase_iff k₀ γ ω').mpr ⟨oneWayAllPark_iff.mpr hall',
            (Finset.mem_sdiff.mp (hk₀ ▸ Finset.mem_singleton_self k₀)).2⟩
        have huniq k (hne : k ≠ k₀) : Finset.univ.erase k₀ ≠ Finset.univ.erase k := fun heq ↦
          Finset.notMem_erase k₀ _ (heq ▸ Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
        simp_rw [show ∀ b : Bool, ((∀ i : Fin m, (oneWayParkAt γ ω' i).isSome) ∧
            (oneWayStep (oneWayOccupiedFinal γ ω') j b).isSome) ↔
            (oneWayStep (Finset.univ.erase k₀) j b).isSome from fun b ↦ by simp [hall', hfin_eq]]
        rw [hstep_wt k₀ ω']; symm
        rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [hall', hfin_eq, huniq k hne])
          (fun hnot ↦ absurd (Finset.mem_univ k₀) hnot)]
        simp [hall', hfin_eq]
      · simp [hall']
    simp_rw [hrow]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, Finset.sum_filter]
  rw [(Finset.sum_bij' (fun γ _ ↦ Fin.snoc γ j) (fun α _ ↦ Fin.init α)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun γ _ ↦ Fin.init_snoc j γ)
      (fun α hα ↦ by simpa [(Finset.mem_filter.mp hα).2] using Fin.snoc_init_self α)
      fun _ _ ↦ rfl).symm]
  simp_rw [hprob_snoc]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
  let W := fun k : Fin (m + 1) ↦ shuffleTerm (m + 1) (m + 1 - 1 - k.1)
  have hterm k : (∑ γ : Fin m → Fin (m + 1), ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin m → Bool ↦
        (∀ i : Fin m, (oneWayParkAt γ ω' i).isSome) ∧
          oneWayOccupiedFinal γ ω' = Finset.univ.erase k), coinWeight p ω') = W k :=
    (sum_coinWeight_oneWayOccupiedFinal_eq_erase k p).trans (shuffleTerm_symm k).symm
  simp_rw [hterm, ← shuffleTerm_symm (n := m + 1)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
    show shuffleTerm (m + 1) (m + 1 - 1 - j.1) =
      ∑ k : Fin (m + 1), if k = j then shuffleTerm (m + 1) (m + 1 - 1 - k.1) else 0 from by simp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases lt_trichotomy k j with hlt | rfl | hgt <;>
    [simp [W, hlt, hlt.ne, not_lt_of_gt hlt, mul_comm]; simp [W];
     simp [W, not_lt_of_gt hgt, hgt.ne', hgt, mul_comm]]

/-! ### Conditional law `Q_{n, p}`, explicit closed form, and symmetries -/

/-- Conditional distribution `Q_{n, p}` on `Fin n` of the last car's preference under
`oneWayParkingMeasure n n p` given `OneWayAllPark` (and `0` when `n = 0`). -/
noncomputable def lastCarCondMeasure (n : ℕ) (p : ℝ) : Measure (Fin n) :=
  if hn : 1 ≤ n then
    ((oneWayParkingMeasure n n p)[|{x | OneWayAllPark x.1 x.2}]).map
      (fun x ↦ x.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
  else 0

/-- Definitional unfolding of `lastCarCondMeasure`. -/
theorem lastCarCondMeasure_def (n : ℕ) (p : ℝ) :
    lastCarCondMeasure n p =
      if hn : 1 ≤ n then
        ((oneWayParkingMeasure n n p)[|{x | OneWayAllPark x.1 x.2}]).map
          (fun x ↦ x.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      else 0 := by rfl

/-- Probability mass function `Q_{n, p}(j)` of the last car's preference `j : Fin n` given that all
`n` cars park on the one-way street `Fin n` under forward probability `p`. -/
noncomputable def lastCarCondPMF (n : ℕ) (p : ℝ) (j : Fin n) : ℝ :=
  (∑ α ∈ Finset.univ.filter
      (fun α : Fin n → Fin n ↦ α ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j),
    oneWayParkProb p α) / ((n + 1 : ℝ) ^ (n - 1))

/-- Definitional unfolding of `lastCarCondPMF`. -/
theorem lastCarCondPMF_def (n : ℕ) (p : ℝ) (j : Fin n) :
    lastCarCondPMF n p j =
      (∑ α ∈ Finset.univ.filter
          (fun α : Fin n → Fin n ↦ α ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j),
        oneWayParkProb p α) / ((n + 1 : ℝ) ^ (n - 1)) := by rfl

/-- When `1 ≤ n` and `p ∈ Set.Icc 0 1`, `lastCarCondMeasure n p` is a probability measure on
`Fin n`. -/
theorem isProbabilityMeasure_lastCarCondMeasure {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) : IsProbabilityMeasure (lastCarCondMeasure n p) := by
  have := isProbabilityMeasure_oneWayParkingMeasure hn n hp
  have hE_pos : 0 < (oneWayParkingMeasure n n p).real {x | OneWayAllPark x.1 x.2} := by
    rw [oneWayParkingMeasure_allPark_eq hn hp]; positivity
  have : IsProbabilityMeasure ((oneWayParkingMeasure n n p)[|{x | OneWayAllPark x.1 x.2}]) :=
    cond_isProbabilityMeasure fun h0 ↦ by simp [measureReal_def, h0] at hE_pos
  simp only [lastCarCondMeasure_def, hn, ↓reduceDIte]
  exact ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- Conditional probability under `oneWayParkingMeasure n n p` given `OneWayAllPark` that the last
car's preference equals `j` coincides with `lastCarCondPMF n p j` for `p ∈ Set.Icc 0 1`. -/
theorem oneWayParkingMeasure_cond_real_lastCar {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (j : Fin n) :
    ((oneWayParkingMeasure n n p)[|{x | OneWayAllPark x.1 x.2}]).real
        {x | x.1 ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j} =
      lastCarCondPMF n p j := by
  classical
  have hn : 1 ≤ n := j.pos; let μ := oneWayParkingMeasure n n p
  let E : Set ((Fin n → Fin n) × (Fin n → Bool)) := {x | OneWayAllPark x.1 x.2}
  let A : Set ((Fin n → Fin n) × (Fin n → Bool)) :=
    {x | x.1 ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j}
  have : Nonempty (Fin n → Fin n) := ⟨fun _ ↦ j⟩
  have := isProbabilityMeasure_unifFinMeasure (Fin n → Fin n)
  have := isProbabilityMeasure_coinVecMeasure n hp
  have := isProbabilityMeasure_oneWayParkingMeasure hn n hp
  have hsing x : μ.real {x} = ((n : ℝ) ^ n)⁻¹ * coinWeight p x.2 := by
    dsimp only [μ]; rw [oneWayParkingMeasure_def, ← Set.singleton_prod_singleton,
      measureReal_prod_prod, coinVecMeasure_real_singleton n hp x.2]
    congr 1; rw [measureReal_def, unifFinMeasure_singleton, Fintype.card_fun, Fintype.card_fin,
      ENNReal.toReal_inv]; simp
  have hEA : μ.real (E ∩ A) =
      (∑ α ∈ Finset.univ.filter
        (fun α : Fin n → Fin n ↦ α ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j),
        oneWayParkProb p α) / ((n : ℝ) ^ n) := by
    rw [show E ∩ A = (Finset.univ.filter (· ∈ E ∩ A) : Finset _) by ext x; simp,
      ← sum_measureReal_singleton, Finset.sum_filter, Fintype.sum_prod_type]
    have hrow α : (∑ ω : Fin n → Bool, if (α, ω) ∈ E ∩ A then μ.real {(α, ω)} else 0) =
        if α ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j then
          ((n : ℝ) ^ n)⁻¹ * oneWayParkProb p α else 0 := by
      by_cases hα : α ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j
      · simp only [hα, ↓reduceIte, oneWayParkProb_def, Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by
          by_cases hw : OneWayAllPark α ω <;> simp [E, A, hα, hw, hsing (α, ω)]
      · simp [E, A, hα]
    simp_rw [hrow, ← Finset.sum_filter, ← Finset.mul_sum, div_eq_inv_mul]
  change (μ[|E]).real A = lastCarCondPMF n p j
  rw [measureReal_def, cond_apply (MeasurableSet.of_discrete : MeasurableSet E), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, oneWayParkingMeasure_allPark_eq hn hp,
    hEA, lastCarCondPMF_def]
  have hn_ne : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast Nat.pos_iff_ne_zero.mp hn)
  have hn1_ne : ((n + 1 : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (by positivity)
  field_simp [hn_ne, hn1_ne]

/-- Singleton mass of `lastCarCondMeasure n p` at `j : Fin n` equals `lastCarCondPMF n p j` for
`p ∈ Set.Icc 0 1`. -/
theorem lastCarCondMeasure_real_singleton {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (j : Fin n) :
    (lastCarCondMeasure n p).real {j} = lastCarCondPMF n p j := by
  have hn : 1 ≤ n := j.pos; simp only [lastCarCondMeasure_def, hn, ↓reduceDIte]
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton j)]
  exact oneWayParkingMeasure_cond_real_lastCar hp j

/-- At forward probability `p = 1`, `lastCarCondPMF n 1 j` reduces to the classical parking
function coordinate marginal `parkingMarginal n j`. -/
theorem lastCarCondPMF_one_eq_parkingMarginal {n : ℕ} (j : Fin n) :
    lastCarCondPMF n 1 j = parkingMarginal n j := by
  classical
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩
  rw [lastCarCondPMF_def, parkingMarginal_def, card_parkingFunctions]; congr 1
  · simp_rw [oneWayParkProb_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [show (Finset.univ.filter (fun α : Fin n → Fin n ↦ α lastIdx = j)).filter IsParkingFunction =
        (parkingFunctions n).filter (fun α ↦ α lastIdx = j) by
      ext α; simp [parkingFunctions_def, and_comm], card_filter_parkingFunctions_apply_eq]
  · norm_cast

private theorem sum_shuffleTerm_reindexed {n : ℕ} (j : Fin n) (p : ℝ) :
    (∑ α ∈ Finset.univ.filter
        (fun α : Fin n → Fin n ↦ α ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j),
      oneWayParkProb p α) =
      (∑ s ∈ Finset.range n, shuffleTerm n s) -
        (p * ∑ s ∈ Finset.Icc (n - j.1) (n - 1), shuffleTerm n s +
          (1 - p) * ∑ s ∈ Finset.range (n - 1 - j.1), shuffleTerm n s) := by
  let W : Fin n → ℝ := fun k ↦ shuffleTerm n (n - 1 - k.1)
  rw [sum_oneWayParkProb_filter_last_eq]; simp_rw [← shuffleTerm_symm]
  have huniv : (∑ k : Fin n, W k) =
      (∑ k ∈ Finset.univ.filter (· < j), W k) + W j + (∑ k ∈ Finset.univ.filter (j < ·), W k) := by
    rw [Finset.sum_filter, Finset.sum_filter,
      show W j = ∑ k : Fin n, if k = j then W k else 0 from by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy k j with hlt | rfl | hgt <;> [simp [hlt, hlt.ne, not_lt_of_gt hlt]; simp;
      simp [not_lt_of_gt hgt, hgt.ne', hgt]]
  rw [show (1 - p) * (∑ k ∈ Finset.univ.filter (· < j), W k) + W j +
        p * (∑ k ∈ Finset.univ.filter (j < ·), W k) =
      (∑ k : Fin n, W k) - (p * (∑ k ∈ Finset.univ.filter (· < j), W k) +
        (1 - p) * (∑ k ∈ Finset.univ.filter (j < ·), W k)) by rw [huniv]; ring]
  have hbij (K : Finset (Fin n)) (T : Finset ℕ) (hKT : ∀ k : Fin n, k ∈ K ↔ n - 1 - k.1 ∈ T)
      (hTn : ∀ s ∈ T, s < n) : (∑ k ∈ K, W k) = ∑ s ∈ T, shuffleTerm n s :=
    Finset.sum_bij' (fun k _ ↦ n - 1 - k.1) (fun s hs ↦ ⟨n - 1 - s, by have := hTn s hs; omega⟩)
      (fun k hk ↦ (hKT k).mp hk) (fun s hs ↦ (hKT _).mpr (by
        have := hTn s hs; dsimp only; rwa [show n - 1 - (n - 1 - s) = s by omega]))
      (fun k _ ↦ Fin.ext (by dsimp only; have := k.2; omega))
      (fun s hs ↦ by have := hTn s hs; dsimp only; omega) fun _ _ ↦ rfl
  rw [hbij Finset.univ (Finset.range n)
      (fun k ↦ by simp only [Finset.mem_univ, Finset.mem_range, true_iff]; have := k.2; omega)
      (fun _ hs ↦ Finset.mem_range.mp hs),
    hbij (Finset.univ.filter (· < j)) (Finset.Icc (n - j.1) (n - 1))
      (fun k ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
        Fin.lt_def]; have := k.2; have := j.2; omega)
      (fun _ hs ↦ by have := (Finset.mem_Icc.mp hs).2; have := j.2; omega),
    hbij (Finset.univ.filter (j < ·)) (Finset.range (n - 1 - j.1))
      (fun k ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        Fin.lt_def]; have := k.2; omega)
      (fun _ hs ↦ by have := Finset.mem_range.mp hs; omega)]

/-- Explicit closed-form polynomial formula for `lastCarCondPMF n p j` (`Q_{n, p}(j)`) for every
`p : ℝ` and `j : Fin n`. -/
theorem lastCarCondPMF_eq {n : ℕ} (p : ℝ) (j : Fin n) :
    lastCarCondPMF n p j =
      2 / ((n : ℝ) + 1) -
        (1 / ((n : ℝ) + 1) ^ (n - 1)) *
          (p * ∑ s ∈ Finset.Icc (n - j.1) (n - 1),
              ((n - 1).choose s : ℝ) * ((n - s : ℕ) : ℝ) ^ ((n : ℤ) - (s : ℤ) - 2) *
                ((s : ℝ) + 1) ^ ((s : ℤ) - 1) +
            (1 - p) * ∑ s ∈ Finset.range (n - 1 - j.1),
              ((n - 1).choose s : ℝ) * ((n - s : ℕ) : ℝ) ^ ((n : ℤ) - (s : ℤ) - 2) *
                ((s : ℝ) + 1) ^ ((s : ℤ) - 1)) := by
  have hn : 1 ≤ n := j.pos; let j₀ : Fin n := ⟨0, hn⟩
  have hfull : (∑ s ∈ Finset.range n, shuffleTerm n s) / ((n + 1 : ℝ) ^ (n - 1)) =
      2 / ((n : ℝ) + 1) := by
    have h0 := sum_shuffleTerm_reindexed j₀ 1
    have hicc : Finset.Icc (n - j₀.1) (n - 1) = ∅ := by
      simp only [j₀, Nat.sub_zero, Finset.Icc_eq_empty_iff]; omega
    simp only [hicc, Finset.sum_empty, mul_zero, sub_self, zero_mul, add_zero, sub_zero] at h0
    rw [← h0, ← lastCarCondPMF_def, lastCarCondPMF_one_eq_parkingMarginal, parkingMarginal_def,
      card_parkingFunctions]
    have hmul : (((n + 1) * parkingFirstCount n j₀ : ℕ) : ℝ) =
        ((2 * (n + 1) ^ (n - 1) : ℕ) : ℝ) := by exact_mod_cast mul_parkingFirstCount_zero hn
    push_cast at hmul ⊢
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [div_eq_div_iff (pow_ne_zero _ hn1_ne) hn1_ne, mul_comm (parkingFirstCount n j₀ : ℝ),
      hmul, mul_comm]
  rw [lastCarCondPMF_def, sum_shuffleTerm_reindexed, sub_div, hfull]; dsimp only [shuffleTerm]; ring

/-- Explicit closed-form formula for the conditional probability under `oneWayParkingMeasure n n p`
(`p ∈ Set.Icc 0 1`) that the last car's preference equals `j : Fin n` given `OneWayAllPark`. -/
theorem oneWayParkingMeasure_cond_lastCar_eq {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (j : Fin n) :
    ((oneWayParkingMeasure n n p)[|{x | OneWayAllPark x.1 x.2}]).real
        {x | x.1 ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j} =
      2 / ((n : ℝ) + 1) -
        (1 / ((n : ℝ) + 1) ^ (n - 1)) *
          (p * ∑ s ∈ Finset.Icc (n - j.1) (n - 1),
              ((n - 1).choose s : ℝ) * ((n - s : ℕ) : ℝ) ^ ((n : ℤ) - (s : ℤ) - 2) *
                ((s : ℝ) + 1) ^ ((s : ℤ) - 1) +
            (1 - p) * ∑ s ∈ Finset.range (n - 1 - j.1),
              ((n - 1).choose s : ℝ) * ((n - s : ℕ) : ℝ) ^ ((n : ℤ) - (s : ℤ) - 2) *
                ((s : ℝ) + 1) ^ ((s : ℤ) - 1)) := by
  rw [oneWayParkingMeasure_cond_real_lastCar hp j, lastCarCondPMF_eq]

/-- Street-reversal symmetry of `lastCarCondPMF`: under forward probability `p`, the last-car
conditional mass at `j` equals the last-car conditional mass at `j.rev` under `1 - p`. -/
theorem lastCarCondPMF_rev {n : ℕ} (p : ℝ) (j : Fin n) :
    lastCarCondPMF n p j = lastCarCondPMF n (1 - p) j.rev := by
  classical
  rw [lastCarCondPMF_def, lastCarCondPMF_def]; congr 1
  exact Finset.sum_bij' (fun α _ ↦ Fin.rev ∘ α) (fun β _ ↦ Fin.rev ∘ β)
    (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [Function.comp_apply] using congrArg Fin.rev (Finset.mem_filter.mp hα).2⟩)
    (fun β hβ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [Function.comp_apply] using congrArg Fin.rev (Finset.mem_filter.mp hβ).2⟩)
    (fun α _ ↦ funext fun r ↦ Fin.rev_rev (α r))
    (fun β _ ↦ funext fun r ↦ Fin.rev_rev (β r)) fun α _ ↦ (oneWayParkProb_rev p α).symm

/-- Street-reversal symmetry for the conditional last-car probability under `oneWayParkingMeasure`
for `p ∈ Set.Icc 0 1`. -/
theorem oneWayParkingMeasure_cond_lastCar_rev {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (j : Fin n) :
    ((oneWayParkingMeasure n n p)[|{x | OneWayAllPark x.1 x.2}]).real
        {x | x.1 ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩ = j} =
      ((oneWayParkingMeasure n n (1 - p))[|{x | OneWayAllPark x.1 x.2}]).real
        {x | x.1 ⟨n - 1, Nat.sub_lt j.rev.pos Nat.one_pos⟩ = j.rev} := by
  have hp' : 1 - p ∈ Set.Icc 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [oneWayParkingMeasure_cond_real_lastCar hp j,
    oneWayParkingMeasure_cond_real_lastCar hp' j.rev, lastCarCondPMF_rev]

/-- Pushforward of `lastCarCondMeasure n p` under `Fin.rev` equals `lastCarCondMeasure n (1 - p)`
for `p ∈ Set.Icc 0 1`. -/
theorem lastCarCondMeasure_map_rev {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (lastCarCondMeasure n p).map Fin.rev = lastCarCondMeasure n (1 - p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lastCarCondMeasure_def]
  · have hp' : 1 - p ∈ Set.Icc 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have := isProbabilityMeasure_lastCarCondMeasure hn hp
    have := isProbabilityMeasure_lastCarCondMeasure hn hp'
    have : IsProbabilityMeasure ((lastCarCondMeasure n p).map Fin.rev) :=
      ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [← ofReal_measureReal, ← ofReal_measureReal,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton k),
      show Fin.rev ⁻¹' ({k} : Set (Fin n)) = {k.rev} by ext x; simp [Fin.rev_eq_iff],
      lastCarCondMeasure_real_singleton hp k.rev, lastCarCondMeasure_real_singleton hp' k,
      lastCarCondPMF_rev p k.rev, Fin.rev_rev]

/-- Convex-combination identity expressing `lastCarCondPMF n p j` as a `p`-weighted combination of
its deterministic forward (`p = 1`) and backward (`p = 0`) endpoints. -/
theorem lastCarCondPMF_eq_convex {n : ℕ} (p : ℝ) (j : Fin n) :
    lastCarCondPMF n p j = p * lastCarCondPMF n 1 j + (1 - p) * lastCarCondPMF n 0 j := by
  rw [lastCarCondPMF_eq p j, lastCarCondPMF_eq 1 j, lastCarCondPMF_eq 0 j]; ring

end

end Papers.arxiv_2211_00536
