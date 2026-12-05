module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane A. Hemaspaandra, Mandar Juvekar, Arian
   Nadjimzadah, and Patrick A. Phillips, "Gaps, Ambiguity, and Establishing Complexity-Class
   Containments via Iterative Constant-Setting", lipics-mfcs-2022-57, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.57. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_57.Defs
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary

/-!
# `#P` Range-Sum and Binomial-Selection Closures

This module formalizes two uniform `#P` closure lemmas used by iterative constant-setting in
Section 4 of Hemaspaandra, Juvekar, Nadjimzadah, and Phillips, *"Gaps, Ambiguity, and
Establishing Complexity-Class Containments via Iterative Constant-Setting"* (MFCS 2022).

## Main results

* `Papers.lipics_mfcs_2022_57.sharpP_sum_range_mem`: `#P` is closed under summing over
  `Finset.range (r a)` for unary polynomial-time `r`.
* `Papers.lipics_mfcs_2022_57.sharpP_choose_mem`: if `f ∈ #P` and `m` is unary
  polynomial-time, `(a, ℓ) ↦ (if 1 ≤ ℓ ∧ ℓ ≤ m a then (f a).choose ℓ else 0)` is in `#P`.
-/

public section

namespace Papers.lipics_mfcs_2022_57

open Cslib.Complexity Turing.MultiTapeTM

/-- Summing a `#P` function over `Finset.range (r a)` preserves `#P` when `r` is unary
polynomial-time. -/
theorem sharpP_sum_range_mem {α : Type} {enc : α ↪ List Bool}
    {f : α × ℕ → ℕ} {r : α → ℕ}
    (hf : f ∈ SharpP (encPair enc encUnary))
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => ∑ i ∈ Finset.range (r a), f (a, i)) ∈ SharpP enc := by
  let val : α × List Bool → ℕ := fun p => Cslib.BitString.boundedBinaryValue (r p.1) p.2
  let g : α × List Bool → ℕ := fun p => if decide (val p < r p.1) then f (p.1, val p) else 0
  have hr' : ComputableInPolyTime (fun p : α × List Bool => r p.1)
      (encPair enc encBits) encUnary :=
    hr.comp (ComputableInPolyTime.fst enc encBits)
  have hval : ComputableInPolyTime val (encPair enc encBits) encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput hr'
      (ComputableInPolyTime.snd enc encBits)
  have hcond : ComputableInPolyTime (fun p : α × List Bool => decide (val p < r p.1))
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.unary_lt' hval hr'
  have hf_comp : (fun p : α × List Bool => f (p.1, val p)) ∈ SharpP (encPair enc encBits) :=
    SharpP.comp_mem hf ((ComputableInPolyTime.fst enc encBits).prod hval)
  have hg : g ∈ SharpP (encPair enc encBits) :=
    SharpP.ite_mem hcond hf_comp SharpP.zero_mem
  have hsum := SharpP.sum_bits_mem hg hr
  convert hsum using 1
  funext a
  let S : Finset (Fin (r a) → Bool) := Finset.univ.filter fun w => val (a, List.ofFn w) < r a
  have hsum_filter :
      ∑ w : Fin (r a) → Bool, g (a, List.ofFn w) = ∑ w ∈ S, f (a, val (a, List.ofFn w)) := by
    rw [← Finset.sum_filter (s := Finset.univ)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp [S]
  rw [hsum_filter]
  symm
  refine Finset.sum_bij (fun w _ => val (a, List.ofFn w))
    (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun i hi => ?_) (fun w _ => rfl)
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_range.2 hw
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, val,
      Cslib.BitString.boundedBinaryValue_eq] at hw₁ hw₂
    have hle1 : Cslib.BitString.binaryValue (List.ofFn w₁) ≤ r a := by omega
    have hle2 : Cslib.BitString.binaryValue (List.ofFn w₂) ≤ r a := by omega
    have hbv1 : val (a, List.ofFn w₁) = Cslib.BitString.binaryValue (List.ofFn w₁) := by
      simp [val, Cslib.BitString.boundedBinaryValue_eq, Nat.min_eq_right hle1]
    have hbv2 : val (a, List.ofFn w₂) = Cslib.BitString.binaryValue (List.ofFn w₂) := by
      simp [val, Cslib.BitString.boundedBinaryValue_eq, Nat.min_eq_right hle2]
    rw [hbv1, hbv2] at heq
    have hlist : List.ofFn w₁ = List.ofFn w₂ :=
      Cslib.BitString.binaryValue_injective_of_length_eq (by simp) heq
    exact List.ofFn_injective hlist
  · have hi_lt : i < r a := Finset.mem_range.1 hi
    have hi_pow : i < 2 ^ (r a) := hi_lt.trans Nat.lt_two_pow_self
    obtain ⟨w, hw⟩ := Cslib.BitString.exists_binaryValue_eq hi_pow
    have hval_w : val (a, List.ofFn w) = i := by
      simp [val, Cslib.BitString.boundedBinaryValue_eq, hw, Nat.min_eq_right hi_lt.le]
    refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, by omega⟩, hval_w⟩

private lemma listRow_ofFn_fin {ℓ B m : ℕ} (hle : ℓ ≤ m) (z : Fin (m * B) → Bool)
    (r : Fin ℓ) :
    Cslib.BitString.listRow B r.val (List.ofFn z) =
      List.ofFn (fun c : Fin B => z ⟨r.val * B + c.val, by
        have hr : r.val < ℓ := r.isLt
        have hc : c.val < B := c.isLt
        nlinarith⟩) := by
  apply List.ext_getElem (by simp)
  intro c hc1 hc2
  have hcB : c < B := by simpa using hc1
  have hlt : r.val * B + c < (List.ofFn z).length := by
    simp only [List.length_ofFn]
    have hr : r.val < ℓ := r.isLt
    nlinarith
  rw [Cslib.BitString.getElem_listRow hcB, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_ofFn, List.getElem_ofFn]

/-- Binomial counting closure in `#P`: if `f ∈ #P` and `m` is unary polynomial-time, then
`(a, ℓ) ↦ (if 1 ≤ ℓ ∧ ℓ ≤ m a then (f a).choose ℓ else 0)` belongs to `#P`. -/
theorem sharpP_choose_mem {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} {m : α → ℕ}
    (hf : f ∈ SharpP enc)
    (hm : ComputableInPolyTime m enc encUnary) :
    (fun x : α × ℕ => if 1 ≤ x.2 ∧ x.2 ≤ m x.1 then (f x.1).choose x.2 else 0) ∈
      SharpP (encPair enc encUnary) := by
  obtain ⟨p, V, hV, hf_acc⟩ := mem_SharpP.mp hf
  let W : α × ℕ → ℕ := fun x => p.eval (enc x.1).length
  let lenFn : α × ℕ → ℕ := fun x => m x.1 * W x
  let V' : (α × ℕ) × List Bool → Bool := fun q =>
    let x := q.1
    let z := q.2
    let a := x.1
    let ℓ := x.2
    let B := W x
    decide (1 ≤ ℓ) && decide (ℓ ≤ m a) &&
      ((List.range ℓ).all (fun i => V (a, Cslib.BitString.listRow B i z))) &&
      ((List.range (ℓ - 1)).all (fun i =>
        decide (Cslib.BitString.binaryValue (Cslib.BitString.listRow B i z) <
          Cslib.BitString.binaryValue (Cslib.BitString.listRow B (i + 1) z)))) &&
      ((z.drop (ℓ * B)).all (fun b => !b))
  have ha : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => q.1.1)
      (encPair (encPair enc encUnary) encBits) enc :=
    (ComputableInPolyTime.fst enc encUnary).comp (ComputableInPolyTime.fst _ _)
  have hℓ : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => q.1.2)
      (encPair (encPair enc encUnary) encBits) encUnary :=
    (ComputableInPolyTime.snd enc encUnary).comp (ComputableInPolyTime.fst _ _)
  have hz : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => q.2)
      (encPair (encPair enc encUnary) encBits) encBits :=
    ComputableInPolyTime.snd _ _
  have hm_x : ComputableInPolyTime (fun x : α × ℕ => m x.1)
      (encPair enc encUnary) encUnary :=
    hm.comp (ComputableInPolyTime.fst enc encUnary)
  have hW_x : ComputableInPolyTime W (encPair enc encUnary) encUnary :=
    (ComputableInPolyTime.unary_eval p).comp
      ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encUnary))
  have hlenFn : ComputableInPolyTime lenFn (encPair enc encUnary) encUnary :=
    ComputableInPolyTime.unary_mul.comp (hm_x.prod hW_x)
  have hm_q : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => m q.1.1)
      (encPair (encPair enc encUnary) encBits) encUnary :=
    hm.comp ha
  have hB_q : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => W q.1)
      (encPair (encPair enc encUnary) encBits) encUnary :=
    hW_x.comp (ComputableInPolyTime.fst _ _)
  have hc1 : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => decide (1 ≤ q.1.2))
      (encPair (encPair enc encUnary) encBits) encBool :=
    ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hℓ
  have hc2 : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => decide (q.1.2 ≤ m q.1.1))
      (encPair (encPair enc encUnary) encBits) encBool :=
    ComputableInPolyTime.unary_le' hℓ hm_q
  have htest_row : ComputableInPolyTime
      (fun u : ((α × ℕ) × List Bool) × ℕ =>
        V (u.1.1.1, Cslib.BitString.listRow (W u.1.1) u.2 u.1.2))
      (encPair (encPair (encPair enc encUnary) encBits) encUnary) encBool := by
    have hq0 := ComputableInPolyTime.fst (encPair (encPair enc encUnary) encBits) encUnary
    have hu_a := ha.comp hq0
    have hu_B := hB_q.comp hq0
    have hu_z := hz.comp hq0
    have hu_i := ComputableInPolyTime.snd (encPair (encPair enc encUnary) encBits) encUnary
    exact hV.comp (hu_a.prod (ComputableInPolyTime.bitsRowWithInput hu_B hu_i hu_z))
  have hc3 : ComputableInPolyTime
      (fun q : (α × ℕ) × List Bool =>
        (List.range q.1.2).all (fun i => V (q.1.1, Cslib.BitString.listRow (W q.1) i q.2)))
      (encPair (encPair enc encUnary) encBits) encBool :=
    ComputableInPolyTime.allWith htest_row ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hℓ)
  have htest_lt : ComputableInPolyTime
      (fun u : ((α × ℕ) × List Bool) × ℕ =>
        decide (Cslib.BitString.binaryValue (Cslib.BitString.listRow (W u.1.1) u.2 u.1.2) <
          Cslib.BitString.binaryValue (Cslib.BitString.listRow (W u.1.1) (u.2 + 1) u.1.2)))
      (encPair (encPair (encPair enc encUnary) encBits) encUnary) encBool := by
    have hq0 := ComputableInPolyTime.fst (encPair (encPair enc encUnary) encBits) encUnary
    have hu_B := hB_q.comp hq0
    have hu_z := hz.comp hq0
    have hu_i := ComputableInPolyTime.snd (encPair (encPair enc encUnary) encBits) encUnary
    have hu_i1 := ComputableInPolyTime.unary_add.comp (hu_i.prod (ComputableInPolyTime.const 1))
    have hv1 := ComputableInPolyTime.bitsBinaryValue.comp
      (ComputableInPolyTime.bitsRowWithInput hu_B hu_i hu_z)
    have hv2 := ComputableInPolyTime.bitsBinaryValue.comp
      (ComputableInPolyTime.bitsRowWithInput hu_B hu_i1 hu_z)
    exact ComputableInPolyTime.binary_lt' hv1 hv2
  have hc4 : ComputableInPolyTime
      (fun q : (α × ℕ) × List Bool =>
        (List.range (q.1.2 - 1)).all (fun i =>
          decide (Cslib.BitString.binaryValue (Cslib.BitString.listRow (W q.1) i q.2) <
            Cslib.BitString.binaryValue (Cslib.BitString.listRow (W q.1) (i + 1) q.2))))
      (encPair (encPair enc encUnary) encBits) encBool :=
    ComputableInPolyTime.allWith htest_lt ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub.comp (hℓ.prod (ComputableInPolyTime.const 1))))
  have hdrop : ComputableInPolyTime
      (fun q : (α × ℕ) × List Bool => q.2.drop (q.1.2 * W q.1))
      (encPair (encPair enc encUnary) encBits) encBits :=
    ComputableInPolyTime.bitsDropWithInput hz
      (ComputableInPolyTime.unary_mul.comp (hℓ.prod hB_q))
  have hc5 : ComputableInPolyTime
      (fun q : (α × ℕ) × List Bool => (q.2.drop (q.1.2 * W q.1)).all (fun b => !b))
      (encPair (encPair enc encUnary) encBits) encBool :=
    ComputableInPolyTime.bitsAllWithInput hdrop
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd _ _))
  have hV' : ComputableInPolyTime V' (encPair (encPair enc encUnary) encBits) encBool := by
    have h12 := ComputableInPolyTime.bool_and.comp (hc1.prod hc2)
    have h123 := ComputableInPolyTime.bool_and.comp (h12.prod hc3)
    have h1234 := ComputableInPolyTime.bool_and.comp (h123.prod hc4)
    exact ComputableInPolyTime.bool_and.comp (h1234.prod hc5)
  have hmem := mem_SharpP_of_polyTime_length hV' hlenFn
  convert hmem using 1
  funext ⟨a, ℓ⟩
  dsimp [acceptCount]
  by_cases hcond : 1 ≤ ℓ ∧ ℓ ≤ m a
  · simp only [hcond, and_self, ↓reduceIte]
    rw [hf_acc a, acceptCount]
    set B := W (a, ℓ)
    let A : Finset (Fin B → Bool) := Finset.univ.filter fun w => V (a, List.ofFn w) = true
    rw [← Finset.card_powersetCard ℓ A]
    symm
    let toSet : (Fin (lenFn (a, ℓ)) → Bool) → Finset (Fin B → Bool) := fun z =>
      Finset.univ.image fun r : Fin ℓ => fun c : Fin B =>
        z ⟨r.val * B + c.val, by
          have hr : r.val < ℓ := r.isLt
          have hc : c.val < B := c.isLt
          dsimp [lenFn]
          nlinarith [hcond.2]⟩
    refine Finset.card_bij (fun z _ => toSet z) ?_ ?_ ?_
    · intro z hz_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V',
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hz_mem
      rcases hz_mem with ⟨⟨⟨⟨_, _⟩, hV_rows⟩, hlt_rows⟩, _⟩
      refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
      · intro w hw
        simp only [toSet, Finset.mem_image, Finset.mem_univ, true_and] at hw
        rcases hw with ⟨r, rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hrow := hV_rows r.val r.isLt
        rwa [listRow_ofFn_fin hcond.2 z r] at hrow
      · rw [Finset.card_image_of_injective]
        · exact Fintype.card_fin ℓ
        · intro r₁ r₂ hr_eq
          by_contra hne
          have hbv_strict : ∀ ⦃i j : Fin ℓ⦄, i < j →
              Cslib.BitString.binaryValue
                (Cslib.BitString.listRow B i.val (List.ofFn z)) <
              Cslib.BitString.binaryValue
                (Cslib.BitString.listRow B j.val (List.ofFn z)) := by
            intro i j hij
            have hstep : ∀ d (r : ℕ), r + d < ℓ → d ≥ 1 →
                Cslib.BitString.binaryValue
                  (Cslib.BitString.listRow B r (List.ofFn z)) <
                Cslib.BitString.binaryValue
                  (Cslib.BitString.listRow B (r + d) (List.ofFn z)) := by
              intro d
              induction d with
              | zero => intro _ _ hd; omega
              | succ d ih =>
                intro r hrd hd
                rcases eq_or_ne d 0 with rfl | hd0
                · simpa using hlt_rows r (by omega)
                · have hprev := ih r (by omega) (Nat.pos_of_ne_zero hd0)
                  have hnext := hlt_rows (r + d) (by omega)
                  exact hprev.trans (by simpa [Nat.add_assoc] using hnext)
            obtain ⟨d, hd_eq⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
            have hd1 : d ≥ 1 := by omega
            have hres := hstep d i.val (by omega) hd1
            simpa [← hd_eq] using hres
          have hfun :
              (fun c : Fin B => z ⟨r₁.val * B + c.val, by
                have := r₁.isLt; have := c.isLt; dsimp [lenFn]; nlinarith [hcond.2]⟩) =
              (fun c : Fin B => z ⟨r₂.val * B + c.val, by
                have := r₂.isLt; have := c.isLt; dsimp [lenFn]; nlinarith [hcond.2]⟩) :=
            hr_eq
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hbv := hbv_strict hlt
            rw [listRow_ofFn_fin hcond.2 z r₁, listRow_ofFn_fin hcond.2 z r₂] at hbv
            change Cslib.BitString.binaryValue (List.ofFn _) <
              Cslib.BitString.binaryValue (List.ofFn _) at hbv
            rw [hfun] at hbv
            exact lt_irrefl _ hbv
          · have hbv := hbv_strict hlt
            rw [listRow_ofFn_fin hcond.2 z r₁, listRow_ofFn_fin hcond.2 z r₂] at hbv
            change Cslib.BitString.binaryValue (List.ofFn _) <
              Cslib.BitString.binaryValue (List.ofFn _) at hbv
            rw [hfun] at hbv
            exact lt_irrefl _ hbv
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V',
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hz₁ hz₂
      rcases hz₁ with ⟨⟨_, hlt₁⟩, hpad₁⟩
      rcases hz₂ with ⟨⟨_, hlt₂⟩, hpad₂⟩
      have hbv_strict : ∀ z : Fin (lenFn (a, ℓ)) → Bool,
          (∀ i, i < ℓ - 1 →
            Cslib.BitString.binaryValue (Cslib.BitString.listRow B i (List.ofFn z)) <
            Cslib.BitString.binaryValue (Cslib.BitString.listRow B (i + 1) (List.ofFn z))) →
          StrictMono (fun r : Fin ℓ =>
            Cslib.BitString.binaryValue (Cslib.BitString.listRow B r.val (List.ofFn z))) := by
        intro z hz r₁ r₂ hr12
        have hd : r₂.val - r₁.val ≥ 1 := by omega
        have hstep : ∀ d (r : ℕ), r + d < ℓ → d ≥ 1 →
            Cslib.BitString.binaryValue (Cslib.BitString.listRow B r (List.ofFn z)) <
            Cslib.BitString.binaryValue (Cslib.BitString.listRow B (r + d) (List.ofFn z)) := by
          intro d
          induction d with
          | zero => intro _ _ hd0; omega
          | succ d ih =>
            intro r hrd hd1
            rcases eq_or_ne d 0 with rfl | hd0
            · simpa using hz r (by omega)
            · exact (ih r (by omega) (Nat.pos_of_ne_zero hd0)).trans
                (by simpa [Nat.add_assoc] using hz (r + d) (by omega))
        simpa [show r₁.val + (r₂.val - r₁.val) = r₂.val by omega] using
          hstep (r₂.val - r₁.val) r₁.val (by omega) hd
      have hs1 := hbv_strict z₁ hlt₁
      have hs2 := hbv_strict z₂ hlt₂
      have hval_eq : ∀ r : Fin ℓ,
          Cslib.BitString.binaryValue (Cslib.BitString.listRow B r.val (List.ofFn z₁)) =
          Cslib.BitString.binaryValue (Cslib.BitString.listRow B r.val (List.ofFn z₂)) := by
        let f₁ : Fin ℓ → ℕ := fun r =>
          Cslib.BitString.binaryValue (Cslib.BitString.listRow B r.val (List.ofFn z₁))
        let f₂ : Fin ℓ → ℕ := fun r =>
          Cslib.BitString.binaryValue (Cslib.BitString.listRow B r.val (List.ofFn z₂))
        have hset : (Finset.univ.image f₁) = (Finset.univ.image f₂) := by
          have himg : ∀ z : Fin (lenFn (a, ℓ)) → Bool,
              (Finset.univ.image fun r : Fin ℓ =>
                Cslib.BitString.binaryValue (Cslib.BitString.listRow B r.val (List.ofFn z))) =
              (toSet z).image (fun w => Cslib.BitString.binaryValue (List.ofFn w)) := by
            intro z
            ext v
            simp only [Finset.mem_image, Finset.mem_univ, true_and, toSet]
            constructor
            · rintro ⟨r, rfl⟩
              refine ⟨_, ⟨r, rfl⟩, ?_⟩
              rw [listRow_ofFn_fin hcond.2 z r]
            · rintro ⟨w, ⟨r, rfl⟩, rfl⟩
              refine ⟨r, ?_⟩
              rw [listRow_ofFn_fin hcond.2 z r]
          rw [himg z₁, himg z₂, heq]
        let s := Finset.univ.image f₁
        have hs_card : s.card = ℓ := by
          rw [Finset.card_image_of_injective _ hs1.injective, Finset.card_univ, Fintype.card_fin]
        have hemb1 : f₁ = s.orderEmbOfFin hs_card :=
          Finset.orderEmbOfFin_unique hs_card
            (fun x => Finset.mem_image_of_mem f₁ (Finset.mem_univ x)) hs1
        have hemb2 : f₂ = s.orderEmbOfFin hs_card :=
          Finset.orderEmbOfFin_unique hs_card (fun x => by
            have : f₂ x ∈ Finset.univ.image f₂ := Finset.mem_image_of_mem f₂ (Finset.mem_univ x)
            rwa [← hset] at this) hs2
        have hemb : f₁ = f₂ := hemb1.trans hemb2.symm
        intro r
        exact congrArg (fun g : Fin ℓ → ℕ => g r) hemb
      have hrow_eq : ∀ r : Fin ℓ, ∀ c : Fin B,
          z₁ ⟨r.val * B + c.val, by
              have := r.isLt; have := c.isLt; dsimp [lenFn]; nlinarith [hcond.2]⟩ =
          z₂ ⟨r.val * B + c.val, by
              have := r.isLt; have := c.isLt; dsimp [lenFn]; nlinarith [hcond.2]⟩ := by
        intro r c
        have hlist := Cslib.BitString.binaryValue_injective_of_length_eq (by simp) (hval_eq r)
        rw [listRow_ofFn_fin hcond.2 z₁ r, listRow_ofFn_fin hcond.2 z₂ r] at hlist
        have hfun := List.ofFn_injective hlist
        exact congrArg (fun f : Fin B → Bool => f c) hfun
      funext idx
      by_cases hidx : idx.val < ℓ * B
      · have hBpos : 0 < B := by
          by_contra h0
          have hB0 : B = 0 := by omega
          rw [hB0, Nat.mul_zero] at hidx
          omega
        have hr_lt : idx.val / B < ℓ := (Nat.div_lt_iff_lt_mul hBpos).2 hidx
        have hc_lt : idx.val % B < B := Nat.mod_lt _ hBpos
        have hidx_eq : idx = ⟨(idx.val / B) * B + (idx.val % B), by
            dsimp [lenFn]; nlinarith [hcond.2]⟩ := by
          ext
          simpa [Nat.mul_comm] using (Nat.div_add_mod idx.val B).symm
        conv_lhs => rw [hidx_eq]
        conv_rhs => rw [hidx_eq]
        exact hrow_eq ⟨idx.val / B, hr_lt⟩ ⟨idx.val % B, hc_lt⟩
      · have hdrop_all : ∀ (z : Fin (lenFn (a, ℓ)) → Bool),
            (∀ b ∈ (List.ofFn z).drop (ℓ * B), !b = true) →
            z idx = false := by
          intro z hpad
          have hmem : z idx ∈ (List.ofFn z).drop (ℓ * B) := by
            have hj : ℓ * B ≤ idx.val := by omega
            have hlt : idx.val - ℓ * B < ((List.ofFn z).drop (ℓ * B)).length := by
              simp only [List.length_drop, List.length_ofFn]
              omega
            have hget : ((List.ofFn z).drop (ℓ * B))[idx.val - ℓ * B]'hlt = z idx := by
              rw [List.getElem_drop, List.getElem_ofFn]
              congr 1
              ext
              dsimp only
              omega
            rw [← hget]
            exact List.getElem_mem hlt
          simpa using hpad (z idx) hmem
        have h1 : z₁ idx = false := hdrop_all z₁ (by simpa using hpad₁)
        have h2 : z₂ idx = false := hdrop_all z₂ (by simpa using hpad₂)
        rw [h1, h2]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      rcases hT with ⟨hTA, hcard⟩
      have hinj : Function.Injective (fun w : Fin B → Bool =>
          Cslib.BitString.binaryValue (List.ofFn w)) := by
        intro w₁ w₂ hw
        exact List.ofFn_injective
          (Cslib.BitString.binaryValue_injective_of_length_eq (by simp) hw)
      let U : Finset ℕ := T.image (fun w => Cslib.BitString.binaryValue (List.ofFn w))
      have hUcard : U.card = ℓ := by
        rw [Finset.card_image_of_injective T hinj, hcard]
      let emb : Fin ℓ ↪o ℕ := U.orderEmbOfFin hUcard
      let pref : List Bool :=
        (List.finRange ℓ).flatMap fun r => Cslib.BitString.binaryWord B (emb r)
      let rest : List Bool := List.replicate ((m a - ℓ) * B) false
      have hword_len : ∀ r : Fin ℓ, (Cslib.BitString.binaryWord B (emb r)).length = B := by
        intro r
        have hmem : emb r ∈ U := U.orderEmbOfFin_mem hUcard r
        rcases Finset.mem_image.1 hmem with ⟨w, _, hw⟩
        rw [← hw]
        exact Cslib.BitString.length_binaryWord
          (by simpa [List.length_ofFn] using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn w))
      have hpref_len : pref.length = ℓ * B := by
        dsimp [pref]
        rw [List.length_flatMap, List.map_congr_left (fun r _ => hword_len r)]
        simp [List.sum_replicate, List.length_finRange]
      have htot_len : (pref ++ rest).length = lenFn (a, ℓ) := by
        rw [List.length_append, hpref_len]
        simp only [rest, List.length_replicate, lenFn]
        rw [← Nat.add_mul, Nat.add_sub_cancel' hcond.2]
      let z : Fin (lenFn (a, ℓ)) → Bool := fun idx => (pref ++ rest)[idx.val]'(by omega)
      have hz_ofFn : List.ofFn z = pref ++ rest := by
        apply List.ext_getElem (by simp [htot_len])
        intro i hi1 hi2
        simp [z]
      have hrow_z : ∀ i (hi : i < ℓ),
          Cslib.BitString.listRow B i (List.ofFn z) =
            Cslib.BitString.binaryWord B (emb ⟨i, hi⟩) := by
        intro i hi
        rw [hz_ofFn]
        dsimp [pref]
        have h := Cslib.BitString.listRow_flatMap_append
          (fun r : Fin ℓ => Cslib.BitString.binaryWord B (emb r))
          (List.finRange ℓ) (fun r _ => hword_len r) rest i (by simpa using hi)
        simpa using h
      refine ⟨z, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, V',
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨⟨⟨hcond.1, hcond.2⟩, fun i hi => ?_⟩, fun i hi => ?_⟩, fun b hb => ?_⟩
        · rw [hrow_z i hi]
          have hmem : emb ⟨i, hi⟩ ∈ U := U.orderEmbOfFin_mem hUcard ⟨i, hi⟩
          rcases Finset.mem_image.1 hmem with ⟨w, hwT, hwv⟩
          have hwA : w ∈ A := hTA hwT
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hwA
          have hweq : Cslib.BitString.binaryWord B (emb ⟨i, hi⟩) = List.ofFn w := by
            apply Cslib.BitString.binaryValue_injective_of_length_eq
            · rw [hword_len ⟨i, hi⟩, List.length_ofFn]
            · rw [Cslib.BitString.binaryValue_binaryWord, ← hwv]
          rwa [hweq]
        · rw [hrow_z i (by omega), hrow_z (i + 1) (by omega),
            Cslib.BitString.binaryValue_binaryWord, Cslib.BitString.binaryValue_binaryWord]
          exact emb.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
        · rw [hz_ofFn, show ℓ * W (a, ℓ) = pref.length from hpref_len.symm, List.drop_left] at hb
          rcases List.mem_replicate.1 hb with ⟨_, rfl⟩
          rfl
      · ext w
        simp only [toSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩
          have hlist_row : List.ofFn (fun c : Fin B =>
              z ⟨r.val * B + c.val, by
                have := r.isLt; have := c.isLt; dsimp [lenFn]; nlinarith [hcond.2]⟩) =
              Cslib.BitString.binaryWord B (emb r) := by
            rw [← listRow_ofFn_fin hcond.2 z r, hrow_z r.val r.isLt]
          have hmem : emb r ∈ U := U.orderEmbOfFin_mem hUcard r
          rcases Finset.mem_image.1 hmem with ⟨w₀, hw₀T, hw₀v⟩
          have hweq : (fun c : Fin B => z ⟨r.val * B + c.val, by
              have := r.isLt; have := c.isLt; dsimp [lenFn]; nlinarith [hcond.2]⟩) = w₀ := by
            apply List.ofFn_injective
            apply Cslib.BitString.binaryValue_injective_of_length_eq (by simp)
            rw [hlist_row, Cslib.BitString.binaryValue_binaryWord, ← hw₀v]
          rwa [hweq]
        · intro hwT
          have hmem : Cslib.BitString.binaryValue (List.ofFn w) ∈ U :=
            Finset.mem_image.2 ⟨w, hwT, rfl⟩
          have hr_ex : ∃ r : Fin ℓ, emb r = Cslib.BitString.binaryValue (List.ofFn w) := by
            have hmem' : Cslib.BitString.binaryValue (List.ofFn w) ∈
                Finset.image emb Finset.univ := by
              rwa [Finset.image_orderEmbOfFin_univ]
            rcases Finset.mem_image.1 hmem' with ⟨r, _, hr⟩
            exact ⟨r, hr⟩
          rcases hr_ex with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          apply List.ofFn_injective
          apply Cslib.BitString.binaryValue_injective_of_length_eq (by simp)
          rw [← listRow_ofFn_fin hcond.2 z r, hrow_z r.val r.isLt,
            Cslib.BitString.binaryValue_binaryWord, hr]
  · simp only [hcond, ↓reduceIte]
    rw [Finset.card_eq_zero.2]
    rw [Finset.filter_eq_empty_iff]
    intro z _
    simp only [V', Bool.and_eq_true, decide_eq_true_eq]
    intro h
    exact hcond ⟨h.1.1.1.1, h.1.1.1.2⟩

end Papers.lipics_mfcs_2022_57
