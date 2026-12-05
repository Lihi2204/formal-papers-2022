module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, "Zeta Functions for
   Tensor Codes", arXiv:2212.06249 (v1), https://arxiv.org/abs/2212.06249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2212_06249.RefinedClosure
public import Papers.arxiv_2212_06249.ZetaRavagnani

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Section 7 (Part 1): Ravagnani $\log_q$ Bound and Delsarte Singleton Bound

Formalizes Sections 7.1–7.2 (`sec:bounds`) of Giuseppe Cotardo, *Zeta Functions for Tensor Codes*
(`arXiv:2212.06249v1`), under standard Lean axioms: `thm:boundR`, `cor:boundR1`, Proposition
L1809, and `counterexample_prop_1809_inactive_slot`. See `RefinedBounds.lean` for `thm:boundD`,
`cor:boundR`, Remark L1885, `counterexample_thm_boundD_cor_boundR_zero_denom`, and joint
non-vacuity witnesses.
-/

public section
namespace Papers.arxiv_2212_06249
open scoped BigOperators TensorProduct
open Module (finrank finrank_fin_fun)
open Submodule (finrank_mono)

local instance instFiniteDimensionalTensorSpaceWB (Fq : Type*) [Field Fq] {r : ℕ}
    (dims : Fin r → ℕ) : FiniteDimensional Fq (TensorSpace Fq dims) :=
  Module.Finite.equiv (PiTensorProduct.piFunEquiv (R := Fq) (fun i ↦ Fin (dims i))).symm

section PrivateCommon
variable {r : ℕ} {dims : Fin r → ℕ}
private lemma hr0_of_dims (h : IsTensorDims dims) : 0 < r :=
  lt_of_lt_of_le (by decide) (isTensorDims_iff.mp h).1
private lemma dims_pos (h : IsTensorDims dims) (i : Fin r) : 0 < dims i :=
  lt_of_lt_of_le (by decide) ((isTensorDims_iff.mp h).2.1.trans ((isTensorDims_iff.mp h).2.2.1 i))
private lemma totalDim_pos (h : IsTensorDims dims) : 0 < totalDim dims :=
  totalDim_def dims ▸ Finset.prod_pos fun i _ ↦ dims_pos h i
private lemma totalDim_div_mul (dims : Fin r → ℕ) (i : Fin r) :
    (totalDim dims / dims i) * dims i = totalDim dims :=
  Nat.div_mul_cancel (totalDim_def dims ▸ Finset.dvd_prod_of_mem dims (Finset.mem_univ i))
private lemma totalDim_div_pos (h : IsTensorDims dims) (i : Fin r) : 0 < totalDim dims / dims i :=
  Nat.pos_of_ne_zero fun h0 ↦ (totalDim_pos h).ne
    (by have hm := totalDim_div_mul dims i; rwa [h0, zero_mul] at hm)
private lemma firstDim_mul_step (h : IsTensorDims dims) :
    firstDim dims * ravagnaniStep dims = totalDim dims := by
  have hr := hr0_of_dims h; rw [ravagnaniStep_def, firstDim_of_pos dims hr, totalDim_def]
  exact Nat.mul_div_cancel' (Finset.dvd_prod_of_mem dims (Finset.mem_univ (⟨0, hr⟩ : Fin r)))
private lemma step_pos (h : IsTensorDims dims) : 0 < ravagnaniStep dims :=
  Nat.pos_of_ne_zero fun h0 ↦ (totalDim_pos h).ne
    (by have hm := firstDim_mul_step h; rwa [h0, mul_zero] at hm)
private lemma one_lt_card_rat (Fq : Type*) [Field Fq] [Fintype Fq] :
    (1 : ℚ) < (Fintype.card Fq : ℚ) := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card Fq)
private lemma qBinom_nat_eq_rat (Fq : Type*) [Fintype Fq] (n k : ℕ) :
    ((qBinom (Fintype.card Fq) n k : ℕ) : ℚ) = qBinom (Fintype.card Fq : ℚ) n k :=
  (Nat.castRingHom ℚ).map_qBinom (Fintype.card Fq) n k
private lemma tensorWeight_le_of_mem {Fq : Type*} [Field Fq] {A : Finset (TensorCode Fq dims)}
    {C B : TensorCode Fq dims} {j : ℕ} (hBA : B ∈ A) (hjB : j ≤ finrank Fq ↥(C ⊓ B)) :
    tensorWeight A C j ≤ finrank Fq ↥B := by
  rw [tensorWeight_def, ite_eq_left ⟨B, hBA, hjB⟩]; exact Nat.sInf_le ⟨B, hBA, hjB, rfl⟩
private lemma exists_witness_of_tensorWeight_lt {Fq : Type*} [Field Fq]
    {A : Finset (TensorCode Fq dims)} {C : TensorCode Fq dims} {j : ℕ}
    (hlt : tensorWeight A C j < totalDim dims) :
    ∃ B ∈ A, j ≤ finrank Fq ↥(C ⊓ B) ∧ finrank Fq ↥B = tensorWeight A C j := by
  have hne : ∃ B ∈ A, j ≤ finrank Fq ↥(C ⊓ B) :=
    by_contra fun hno ↦ by rw [tensorWeight_def, ite_eq_right hno] at hlt; omega
  rw [tensorWeight_def, ite_eq_left hne]; rcases hne with ⟨B₀, hB₀, hj₀⟩
  exact Nat.sInf_mem (s := { d | ∃ B ∈ A, j ≤ finrank Fq ↥(C ⊓ B) ∧ finrank Fq ↥B = d })
    ⟨_, B₀, hB₀, hj₀, rfl⟩
private lemma step_le_ravagnaniWeight {Fq : Type*} [Field Fq] [Fintype Fq]
    (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ finrank Fq ↥C) : ravagnaniStep dims ≤ ravagnaniWeight C j := by
  obtain ⟨q, hq⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims C j
  have h1 := hj.trans (le_ravagnaniWeight C hjk)
  exact hq ▸ Nat.le_mul_of_pos_right _
    (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq; omega)
private lemma slotTuple_map_self {Fq : Type*} [Field Fq] (i : Fin r) (h : dims i = dims i)
    (W : Submodule Fq (Fin (dims i) → Fq)) :
    W.map (LinearEquiv.funCongrLeft Fq Fq (finCongr h)).toLinearMap = W := by
  rw [show (LinearEquiv.funCongrLeft Fq Fq (finCongr h)).toLinearMap = LinearMap.id from by
    ext _ _; simp, Submodule.map_id]
private lemma slotAnticode_bot_eq {Fq : Type*} [Field Fq] (i : Fin r) :
    slotAnticode (Fq := Fq) (dims := dims) i ⊥ = ⊥ := (slotAnticode_def i _).trans
  (closureSubspace_eq_bot_iff.mpr ⟨i, by rw [dite_eq_left rfl, Submodule.map_bot]⟩)
private lemma dimDist_slotAnticode_of_ne_bot {Fq : Type*} [Field Fq] [Fintype Fq] (i : Fin r)
    {W : Submodule Fq (Fin (dims i) → Fq)} (hne : slotAnticode i W ≠ ⊥) :
    dimDist (slotAnticode i W) = ravagnaniTupleAt dims i (finrank Fq ↥W) := by
  rw [slotAnticode_def] at hne ⊢; rw [dimDist_closureSubspace_of_ne_bot hne]; funext ℓ
  rcases eq_or_ne ℓ i with rfl | hℓ
  · rw [ravagnaniTupleAt_self, dite_eq_left rfl, slotTuple_map_self _ rfl]
  · rw [ravagnaniTupleAt_of_ne dims hℓ, dite_eq_right hℓ, finrank_top, finrank_fin_fun]
private lemma tensorDot_tprod_single (Fq : Type*) [CommRing Fq] (dims : Fin r → ℕ)
    (idx : ∀ ℓ : Fin r, Fin (dims ℓ)) (g : ∀ ℓ : Fin r, Fin (dims ℓ) → Fq) :
    tensorDot Fq dims (⨂ₜ[Fq] ℓ, Pi.single (idx ℓ) (1 : Fq)) (⨂ₜ[Fq] ℓ, g ℓ) =
      ∏ ℓ : Fin r, g ℓ (idx ℓ) := by
  rw [tensorDot_tprod]; exact Finset.prod_congr rfl fun ℓ _ ↦ single_one_dotProduct _ _

private def activeSlot (dims : Fin r → ℕ) (P : RefinedKind) (i : Fin r) : Prop :=
  match P with
  | .cl => True | .R => i ∈ firstDeltaSet dims
  | .D => i.1 + 1 < r ∨ 1 < (Finset.univ.filter fun s ↦ lastDim dims = dims s).card
private noncomputable def nLatAt (dims : Fin r → ℕ) (P : RefinedKind) (i : Fin r) :
    Finset (ZTuple r) := match P with | .cl => ∅ | .D => nLatDAt dims i | .R => nLatRAt dims i
private noncomputable def minTupleAt (Fq : Type*) [Field Fq] [Fintype Fq] (P : RefinedKind)
    (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) : ZTuple r := match P with
  | .cl => fullTuple dims | .D => minDelsarteTuple C j i | .R => minRavagnaniTuple C j i
private lemma activeSlot_mem {Fq : Type*} [Field Fq] [Fintype Fq] (hdims : IsTensorDims dims)
    {P : RefinedKind} (hP : P = .D ∨ P = .R) {i : Fin r} (hi : activeSlot dims P i)
    (W : Submodule Fq (Fin (dims i) → Fq)) :
    slotAnticode i W ∈ anticodeFamily Fq dims P.toAnticodeKind := by
  have hr0 := hr0_of_dims hdims; rcases hP with rfl | rfl
  · rw [RefinedKind.toAnticodeKind_D, anticodeFamily_D, mem_delsarteAnticodes_iff]
    rcases hi with hlt | hcard
    · exact ⟨⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩, (lastDim_of_pos dims hr0).symm, i,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, W, rfl⟩
    · obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp hcard
      rw [Finset.mem_filter] at hp₁ hp₂; by_cases hpi : p₁ = i
      exacts [⟨p₂, hp₂.2.symm, i, hpi ▸ hpne, W, rfl⟩, ⟨p₁, hp₁.2.symm, i, Ne.symm hpi, W, rfl⟩]
  · exact RefinedKind.toAnticodeKind_R ▸ anticodeFamily_R Fq dims ▸
      mem_ravagnaniAnticodes_iff.mpr ⟨i, (mem_firstDeltaSet_iff.mp hi).symm, W, rfl⟩
private lemma mem_nLatAt_iff {P : RefinedKind} (hP : P = .D ∨ P = .R) {i : Fin r} {a : ZTuple r} :
    a ∈ nLatAt dims P i ↔
      a ∈ nLatCl dims ∧ activeSlot dims P i ∧ ∀ ℓ ≠ i, a ℓ = (dims ℓ : ℤ) := by
  rcases hP with rfl | rfl <;> simp [nLatAt, activeSlot, mem_nLatDAt_iff, inZLatDAt_iff,
    mem_nLatRAt_iff, inZLatRAt_iff]
private lemma ravagnaniTupleAt_mem (hdims : IsTensorDims dims) {P : RefinedKind}
    (hP : P = .D ∨ P = .R) {i : Fin r} (hi : activeSlot dims P i) {d : ℕ}
    (hd1 : 1 ≤ d) (hdi : d ≤ dims i) :
    ravagnaniTupleAt dims i (d : ℤ) ∈ nLatAt dims P i ∧
      ravagnaniTupleAt dims i (d : ℤ) ∈ nLat dims P := by
  have hat : ravagnaniTupleAt dims i (d : ℤ) ∈ nLatAt dims P i := (mem_nLatAt_iff hP).mpr
    ⟨mem_nLatCl_iff.mpr fun ℓ ↦ (eq_or_ne ℓ i).elim
      (fun h ↦ by subst h; rw [ravagnaniTupleAt_self]; exact ⟨by omega, by omega⟩)
      (fun hℓ ↦ by rw [ravagnaniTupleAt_of_ne dims hℓ]; have := dims_pos hdims ℓ; omega),
      hi, fun ℓ hℓ ↦ ravagnaniTupleAt_of_ne dims hℓ _⟩
  have hm := (mem_nLatAt_iff hP).mp hat; refine ⟨hat, ?_⟩
  rcases hP with rfl | rfl
  · exact nLat_D dims ▸ mem_nLatD_iff.mpr ⟨hm.1, inZLatD_iff.mpr ⟨i, inZLatDAt_iff.mpr hm.2⟩⟩
  · exact nLat_R dims ▸ mem_nLatR_iff.mpr ⟨hm.1, inZLatR_iff.mpr ⟨i, inZLatRAt_iff.mpr hm.2⟩⟩
private lemma tupleProd_ravagnaniTupleAt (hdims : IsTensorDims dims) (i : Fin r) (x : ℤ) :
    tupleProd (ravagnaniTupleAt dims i x) = ((totalDim dims / dims i : ℕ) : ℤ) * x := by
  have hd : (∏ ℓ ∈ Finset.univ.erase i, dims ℓ) = totalDim dims / dims i := by
    rw [totalDim_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Nat.mul_div_cancel_left _ (dims_pos hdims i)]
  rw [tupleProd_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ravagnaniTupleAt_self,
    Finset.prod_congr rfl fun ℓ hℓ ↦ ravagnaniTupleAt_of_ne dims (Finset.ne_of_mem_erase hℓ) x,
    ← Nat.cast_prod, hd, mul_comm]
private lemma refinedZetaPred_ravagnaniTupleAt (hdims : IsTensorDims dims) {P : RefinedKind}
    (hP : P = .D ∨ P = .R) {i : Fin r} (hi : activeSlot dims P i) (x : ℤ) :
    InZLat dims P (ravagnaniTupleAt dims i x) ∧
      RefinedZetaPred dims P (ravagnaniTupleAt dims i x) := by
  have hdiv : tupleProd (ravagnaniTupleAt dims i x) * (dims i : ℤ) = (totalDim dims : ℤ) * x := by
    have hz : ((totalDim dims / dims i : ℕ) : ℤ) * (dims i : ℤ) = (totalDim dims : ℤ) := by
      exact_mod_cast totalDim_div_mul dims i
    rw [tupleProd_ravagnaniTupleAt hdims i x, mul_assoc, mul_comm x _, ← mul_assoc, hz]
  rcases hP with rfl | rfl
  · refine ⟨(inZLat_D dims _).mpr (inZLatD_iff.mpr ⟨i, inZLatDAt_iff.mpr
        ⟨hi, fun ℓ hℓ ↦ ravagnaniTupleAt_of_ne dims hℓ x⟩⟩), ?_⟩
    rw [refinedZetaPred_D, deltaDimSet_def]; refine ⟨dims i, ?_, x, hdiv⟩
    split_ifs with hcard
    · exact Finset.mem_image_of_mem dims (Finset.mem_univ i)
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hi.resolve_right hcard⟩, rfl⟩
  · exact ⟨(inZLat_R dims _).mpr (inZLatR_iff.mpr ⟨i, inZLatRAt_iff.mpr
        ⟨hi, fun ℓ hℓ ↦ ravagnaniTupleAt_of_ne dims hℓ x⟩⟩),
      by rw [refinedZetaPred_R, mem_firstDeltaSet_iff.mp hi]; exact ⟨x, hdiv⟩⟩
private lemma prod_qBinom_ravagnaniTupleAt (Fq : Type*) [Fintype Fq] (i : Fin r)
    (d : ℕ) : (∏ ℓ : Fin r, qBinom (Fintype.card Fq : ℚ) (dims ℓ)
      (ravagnaniTupleAt dims i (d : ℤ) ℓ).toNat) = qBinom (Fintype.card Fq : ℚ) (dims i) d := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ravagnaniTupleAt_self,
    Int.toNat_natCast, Finset.prod_eq_one fun ℓ hℓ ↦ by
      simp [ravagnaniTupleAt_of_ne dims (Finset.ne_of_mem_erase hℓ), qBinom_self], mul_one]

section PrivateField
variable {Fq : Type*} [Field Fq] [Fintype Fq]
private lemma refinedBinomMoment_ravagnaniTupleAt_eq_sum (hdims : IsTensorDims dims)
    (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) {i : Fin r} {d : ℕ} (hd1 : 1 ≤ d)
    (hmem : ravagnaniTupleAt dims i (d : ℤ) ∈ nLat dims P) :
    refinedBinomMoment P C j (ravagnaniTupleAt dims i (d : ℤ)) =
      ∑ U ∈ Finset.univ.filter (fun U : Submodule Fq (Fin (dims i) → Fq) ↦ finrank Fq ↥U = d),
        binomMomentAt C (slotAnticode i U) j := by
  classical
  have hpos := dims_pos hdims
  have himg : refinedAnticodesOfDist Fq dims P (ravagnaniTupleAt dims i (d : ℤ)) =
      (Finset.univ.filter fun U : Submodule Fq (Fin (dims i) → Fq) ↦ finrank Fq ↥U = d).image
        (slotAnticode i) := by
    rw [refinedAnticodesOfDist_eq_cl hdims (Finset.mem_insert_of_mem hmem)]
    ext B; simp only [mem_refinedAnticodesOfDist_iff, RefinedKind.toAnticodeKind_cl,
      anticodeFamily_cl, mem_closureAnticodes_iff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]; constructor
    · rintro ⟨⟨V, rfl⟩, hdd⟩
      have hne : closureSubspace V ≠ ⊥ := fun hbot ↦ by
        have h0 := congrFun hdd i
        rw [hbot, dimDist_bot, zeroTuple_apply, ravagnaniTupleAt_self] at h0; omega
      have hdd' := (dimDist_closureSubspace_of_ne_bot hne).symm.trans hdd
      refine ⟨V i, by have := congrFun hdd' i; rw [ravagnaniTupleAt_self] at this; omega, ?_⟩
      rw [slotAnticode_def]; congr 1; funext ℓ; rcases eq_or_ne ℓ i with rfl | hℓ
      · rw [dite_eq_left rfl, slotTuple_map_self _ rfl]
      · rw [dite_eq_right hℓ]; exact (Submodule.eq_top_of_finrank_eq (by
          have hℓ' := congrFun hdd' ℓ
          rw [ravagnaniTupleAt_of_ne dims hℓ] at hℓ'; rw [finrank_fin_fun]; omega)).symm
    · rintro ⟨U, hU, rfl⟩
      have hne : slotAnticode (Fq := Fq) (dims := dims) i U ≠ ⊥ :=
        mt (slotAnticode_eq_bot_iff hpos).mp fun hbot ↦ by rw [hbot, finrank_bot] at hU; omega
      exact ⟨⟨_, (slotAnticode_def i U).symm⟩,
        (dimDist_slotAnticode_of_ne_bot i hne).trans (by rw [hU])⟩
  rw [refinedBinomMoment_def, himg, Finset.sum_image fun _ _ _ _ h ↦ le_antisymm
    ((slotAnticode_le_slotAnticode_same_iff hpos).mp h.le)
    ((slotAnticode_le_slotAnticode_same_iff hpos).mp h.ge)]

private lemma slotwise_hyperplane_ineq (hdims : IsTensorDims dims) (P : RefinedKind)
    (C : TensorCode Fq dims) {j : ℕ} (i : Fin r) {d₀ : ℕ} (hd₀1 : 1 ≤ d₀)
    (hmem₀ : ravagnaniTupleAt dims i (d₀ : ℤ) ∈ nLat dims P)
    (hmem₁ : ravagnaniTupleAt dims i ((d₀ + 1 : ℕ) : ℤ) ∈ nLat dims P)
    (hmin : ∀ U' : Submodule Fq (Fin (dims i) → Fq),
      finrank Fq ↥U' < d₀ → finrank Fq ↥(C ⊓ slotAnticode i U') < j) :
    refinedBinomMoment P C j (ravagnaniTupleAt dims i (d₀ : ℤ)) *
        qBinom (Fintype.card Fq : ℚ) (dims i - d₀) 1 ≤
      refinedBinomMoment P C j (ravagnaniTupleAt dims i ((d₀ + 1 : ℕ) : ℤ)) := by
  classical
  have _ : Finite (TensorSpace Fq dims) := Module.finite_of_finite Fq
  let _ : Fintype (TensorSpace Fq dims) := Fintype.ofFinite _
  let _ : Fintype (TensorCode Fq dims) := inferInstance
  have hpos := dims_pos hdims
  let S (d : ℕ) := Finset.univ.filter fun U : Submodule Fq (Fin (dims i) → Fq) ↦ finrank Fq ↥U = d
  let sub := Finset.univ.filter fun D : TensorCode Fq dims ↦ D ≤ C ∧ finrank Fq ↥D = j
  let cnt (U : Submodule Fq (Fin (dims i) → Fq)) := (sub.filter (· ≤ slotAnticode i U)).card
  have hmom (U) : binomMomentAt C (slotAnticode i U) j = (cnt U : ℚ) := by
    have hq := (Nat.castRingHom ℚ).map_qBinom (Fintype.card Fq)
      (finrank Fq ↥(C ⊓ slotAnticode i U)) j
    rw [← Submodule.card_le_and_finrank_eq (C ⊓ slotAnticode i U) j, show Finset.univ.filter
      (fun D : TensorCode Fq dims ↦ D ≤ C ⊓ slotAnticode i U ∧ finrank Fq ↥D = j) =
      sub.filter (· ≤ slotAnticode i U) from by
        ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub, le_inf_iff]; tauto] at hq
    simpa [binomMomentAt_apply] using hq.symm
  have hfib : ∀ U ∈ S d₀, ((S (d₀ + 1)).filter (U ≤ ·)).card =
      qBinom (Fintype.card Fq) (dims i - d₀) 1 := fun U hU ↦ by
    have hUd : finrank Fq ↥U = d₀ := (Finset.mem_filter.mp hU).2
    rw [show (S (d₀ + 1)).filter (U ≤ ·) = Finset.univ.filter (fun W ↦ U ≤ W ∧ W ≤ ⊤ ∧
        finrank Fq ↥W = finrank Fq ↥U + 1) from by
        ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, le_top, hUd]; tauto,
      Submodule.card_le_and_le_and_finrank_eq (le_top : U ≤ ⊤) 1, finrank_top, finrank_fin_fun, hUd]
  have hnat : (∑ U ∈ S d₀, cnt U) * qBinom (Fintype.card Fq) (dims i - d₀) 1 ≤
      ∑ W ∈ S (d₀ + 1), cnt W := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun U hU ↦ by
      rw [← hfib U hU, mul_comm, ← smul_eq_mul, ← Finset.sum_const]]
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun W _ ↦ ?_
    rw [← Finset.sum_filter (p := (· ≤ W))]
    simp_rw [cnt, Finset.card_eq_sum_ones]; rw [Finset.sum_congr rfl fun U hU ↦ by
      rw [show sub.filter (· ≤ slotAnticode i U) = (sub.filter (· ≤ slotAnticode i W)).filter
        (· ≤ slotAnticode i U) from by ext D; simp only [Finset.mem_filter]; exact
          ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans ((slotAnticode_le_slotAnticode_same_iff hpos).mpr
            (Finset.mem_filter.mp hU).2)⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩,
        Finset.sum_filter], Finset.sum_comm]
    simp only [Finset.sum_filter]
    refine Finset.sum_le_sum fun D hD ↦ ?_
    by_cases hDW : D ≤ slotAnticode i W
    · simp only [ite_eq_left hDW]
      rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      exact Finset.card_le_one.mpr fun U₁ hU₁ U₂ hU₂ ↦
        by_contra fun hne ↦ by
          rcases Finset.mem_filter.mp hD with ⟨_, hDC, hDj⟩
          have hU₁S := Finset.mem_filter.mp (Finset.mem_filter.mp hU₁).1
          have hU₂S := Finset.mem_filter.mp (Finset.mem_filter.mp hU₂).1
          have hU₁d := (Finset.mem_filter.mp hU₁S.1).2
          have hU₂d := (Finset.mem_filter.mp hU₂S.1).2
          have hlt : U₁ ⊓ U₂ < U₁ := lt_of_le_of_ne inf_le_left fun heq ↦ hne
            (Submodule.eq_of_le_of_finrank_eq (heq.symm.trans_le inf_le_right)
              (hU₁d.trans hU₂d.symm))
          exact absurd (hDj ▸ finrank_mono (le_inf hDC ((slotAnticode_inf_same i U₁ U₂).symm ▸
            le_inf (Finset.mem_filter.mp hU₁).2 (Finset.mem_filter.mp hU₂).2)))
            (not_le.mpr (hmin (U₁ ⊓ U₂) (hU₁d ▸ Submodule.finrank_lt_finrank_of_lt hlt)))
    · simp [hDW]
  rw [refinedBinomMoment_ravagnaniTupleAt_eq_sum hdims P C j hd₀1 hmem₀,
    refinedBinomMoment_ravagnaniTupleAt_eq_sum hdims P C j (by omega) hmem₁, ← qBinom_nat_eq_rat]
  simp_rw [hmom]; exact_mod_cast hnat

private lemma logb_bound_of_qBinom_ineq {n₀ d₀ : ℕ} (m : ℕ)
    (hd₀ : d₀ < n₀) {b₀ b₁ : ℚ} (hb₀ : 0 < b₀)
    (hle : b₀ * qBinom (Fintype.card Fq : ℚ) n₀ d₀ * qBinom (Fintype.card Fq : ℚ) (n₀ - d₀) 1 ≤
      b₁ * qBinom (Fintype.card Fq : ℚ) n₀ (d₀ + 1)) :
    ((d₀ * m : ℕ) : ℝ) ≤ (m : ℝ) * Real.logb (Fintype.card Fq : ℝ)
      ((b₁ : ℝ) / (b₀ : ℝ) * ((Fintype.card Fq : ℝ) - 1) + 1) - (m : ℝ) := by
  let q : ℚ := (Fintype.card Fq : ℚ); have hq1 := one_lt_card_rat Fq
  have h1q : 1 ≤ Fintype.card Fq := Nat.one_le_of_lt Fintype.one_lt_card
  have h1_mul : qBinom q (n₀ - d₀) 1 * (q - 1) = q ^ (n₀ - d₀) - 1 := by
    have hc := congrArg (Nat.cast : ℕ → ℚ)
      (qBinom_one_right_mul_sub_one (Fintype.card Fq) (n₀ - d₀))
    rw [Nat.cast_mul, qBinom_nat_eq_rat] at hc
    push_cast [Nat.cast_sub h1q, Nat.cast_sub (Nat.one_le_pow _ _ h1q)] at hc; exact hc
  have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr
    (one_lt_pow₀ hq1 (Nat.add_one_ne_zero d₀))).le
  change b₀ * qBinom q n₀ d₀ * qBinom q (n₀ - d₀) 1 * (q ^ (d₀ + 1) - 1) ≤
    b₁ * qBinom q n₀ (d₀ + 1) * (q ^ (d₀ + 1) - 1) at hmul
  rw [mul_assoc b₁, qBinom_mul_pow_sub_one_ring q n₀ d₀] at hmul
  have hcancel := le_of_mul_le_mul_right (by
    calc b₀ * (q ^ (d₀ + 1) - 1) * (qBinom q n₀ d₀ * qBinom q (n₀ - d₀) 1)
        = b₀ * qBinom q n₀ d₀ * qBinom q (n₀ - d₀) 1 * (q ^ (d₀ + 1) - 1) := by ring
      _ ≤ b₁ * (qBinom q n₀ d₀ * (q ^ (n₀ - d₀) - 1)) := hmul
      _ = b₁ * (q - 1) * (qBinom q n₀ d₀ * qBinom q (n₀ - d₀) 1) := by rw [← h1_mul]; ring)
    (mul_pos (qBinom_rat_pos hq1 hd₀.le) (qBinom_rat_pos hq1 (by omega : 1 ≤ n₀ - d₀)))
  have hqpow_le : q ^ (d₀ + 1) ≤ b₁ / b₀ * (q - 1) + 1 := by
    have := (div_le_div_iff_of_pos_right hb₀).mpr hcancel
    rw [mul_div_cancel_left₀ _ hb₀.ne', mul_div_right_comm] at this; linarith
  have hreal_pow : (Fintype.card Fq : ℝ) ^ ((d₀ + 1 : ℕ) : ℝ) ≤
      (b₁ : ℝ) / (b₀ : ℝ) * ((Fintype.card Fq : ℝ) - 1) + 1 := by
    have hr := Rat.cast_le (K := ℝ).mpr hqpow_le
    push_cast [q] at hr; rwa [← Real.rpow_natCast] at hr
  have hlog := (Real.le_logb_iff_rpow_le
    (by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card Fq))
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hreal_pow)).mpr hreal_pow
  have hm_le := mul_le_mul_of_nonneg_left (by push_cast at hlog; linarith : (d₀ : ℝ) ≤
    Real.logb (Fintype.card Fq : ℝ) ((b₁ : ℝ) / (b₀ : ℝ) * ((Fintype.card Fq : ℝ) - 1) + 1) - 1)
    (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))
  push_cast; linarith

private lemma normBinomMoment_ravagnani_eq_div (hdims : IsTensorDims dims)
    (C : TensorCode Fq dims) {j a : ℕ} (ha_le : a + ravagnaniWeight C j ≤ totalDim dims)
    (hdvd : ravagnaniStep dims ∣ a) :
    normBinomMoment .R C j (a : ℤ) =
      binomMoment (ravagnaniAnticodes Fq dims) C j (a + ravagnaniWeight C j) /
        ((anticodesOfDim (ravagnaniAnticodes Fq dims) (a + ravagnaniWeight C j)).card : ℚ) := by
  have hm_pos := step_pos hdims; have hr := hr0_of_dims hdims
  have hcard_pos : (0 : ℚ) < ((anticodesOfDim (ravagnaniAnticodes Fq dims)
      (a + ravagnaniWeight C j)).card : ℚ) := by
    have hsum := dvd_add hdvd (ravagnaniStep_dvd_ravagnaniWeight hdims C j)
    have hn : dims ⟨0, hr⟩ * ravagnaniStep dims = totalDim dims :=
      (firstDim_of_pos dims hr).symm ▸ firstDim_mul_step hdims
    have hd_le : (a + ravagnaniWeight C j) / ravagnaniStep dims ≤ dims ⟨0, hr⟩ :=
      Nat.le_of_mul_le_mul_right ((Nat.div_mul_cancel hsum).symm ▸ ha_le.trans_eq hn.symm) hm_pos
    obtain ⟨W, _, hW⟩ := Submodule.exists_le_and_finrank_eq
      (⊤ : Submodule Fq (Fin (dims ⟨0, hr⟩) → Fq)) (by simpa [finrank_fin_fun] using hd_le)
    refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨slotAnticode ⟨0, hr⟩ W,
      mem_anticodesOfDim_iff.mpr ⟨mem_ravagnaniAnticodes_iff.mpr
        ⟨⟨0, hr⟩, (firstDim_of_pos dims hr).symm, W, rfl⟩, ?_⟩⟩)
    rw [finrank_slotAnticode (dims_pos hdims), hW, ← firstDim_of_pos dims hr,
      ← ravagnaniStep_def, mul_comm, Nat.div_mul_cancel hsum]
  by_cases hle : (a : ℤ) ≤ (totalDim dims : ℤ) -
      (tensorWeight (anticodeFamily Fq dims .R) C j : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims .R) (dualCode C) 1 : ℤ)
  · rw [normBinomMoment_of_le .R C j (Nat.cast_nonneg a) hle, Int.toNat_natCast,
      anticodeFamily_R, ← ravagnaniWeight_def]
  · have hgt := lt_of_not_ge hle
    rw [normBinomMoment_of_gt_of_pred .R C j (Nat.cast_nonneg a) hgt
        ((anticodeZetaPred_R_iff_ravagnaniStep_dvd hdims C j (a : ℤ)).mpr (Int.ofNat_dvd.mpr hdvd)),
      anticodeFamily_R, ← ravagnaniWeight_def, binomMoment_eq_of_gt_sub_dualTensorWeight
        (ravagnaniAnticodes Fq dims) C j ha_le (by
          simp only [anticodeFamily_R, ← ravagnaniWeight_def,
            dualTensorWeight_ravagnani_eq] at hgt ⊢; omega),
      mul_div_cancel_right₀ _ hcard_pos.ne']
    simp only [Nat.cast_add, add_assoc]
end PrivateField
end PrivateCommon

/-! ### 1. Ravagnani $\log_q$ Bound and Zeta-Coefficient Corollary (`thm:boundR`, `cor:boundR1`) -/

/-- Under `ravagnaniWeight C j < totalDim dims`, $b_0^{(\mathrm{R}, j)}(\mathcal{C}) > 0$. -/
theorem normBinomMoment_ravagnani_zero_pos {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hlt : ravagnaniWeight C j < totalDim dims) : 0 < normBinomMoment .R C j 0 := by
  obtain ⟨B₀, hB₀, hjB₀, hB₀dim⟩ := exists_witness_of_tensorWeight_lt (by
    simpa [ravagnaniWeight_def] using hlt)
  rw [← ravagnaniWeight_def] at hB₀dim
  have h0 : 0 < binomMomentAt C B₀ j := by
    rw [binomMomentAt_apply]; exact qBinom_rat_pos (one_lt_card_rat Fq) hjB₀
  have hmom_pos : 0 < binomMoment (ravagnaniAnticodes Fq dims) C j (ravagnaniWeight C j) := by
    rw [binomMoment_def]
    exact h0.trans_le (Finset.single_le_sum (f := fun B ↦ binomMomentAt C B j) (fun B _ ↦ by
      rw [binomMomentAt_apply, ← qBinom_nat_eq_rat]; exact Nat.cast_nonneg _)
      (mem_anticodesOfDim_iff.mpr ⟨hB₀, hB₀dim⟩))
  have hdiv := normBinomMoment_ravagnani_eq_div hdims C (j := j) (a := 0) (by omega) (dvd_zero _)
  rw [Nat.cast_zero, zero_add] at hdiv
  exact hdiv ▸ div_pos hmom_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨B₀, mem_anticodesOfDim_iff.mpr ⟨hB₀, hB₀dim⟩⟩))

private lemma ravagnaniWeight_div_bounds {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) (hlt : ravagnaniWeight C j < totalDim dims) :
    (ravagnaniWeight C j / ravagnaniStep dims) * ravagnaniStep dims = ravagnaniWeight C j ∧
      1 ≤ ravagnaniWeight C j / ravagnaniStep dims ∧
      ravagnaniWeight C j / ravagnaniStep dims < firstDim dims := by
  have ht_eq := Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims C j)
  obtain ⟨B₀, _, hjB₀, hB₀dim⟩ := exists_witness_of_tensorWeight_lt (by
    simpa [ravagnaniWeight_def] using hlt)
  rw [← ravagnaniWeight_def] at hB₀dim
  have ht_pos : 1 ≤ ravagnaniWeight C j :=
    hj.trans (hjB₀.trans (hB₀dim ▸ finrank_mono inf_le_right))
  exact ⟨ht_eq, Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at ht_eq; omega,
    Nat.lt_of_mul_lt_mul_right (ht_eq.symm ▸ hlt.trans_eq (firstDim_mul_step hdims).symm)⟩

private lemma sum_refinedBinomMoment_ravagnaniTupleAt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) {d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ firstDim dims) (hle : ravagnaniWeight C j ≤ d * ravagnaniStep dims) :
    (∑ i ∈ firstDeltaSet dims, refinedBinomMoment .R C j (ravagnaniTupleAt dims i (d : ℤ))) =
      ((firstDeltaSet dims).card : ℚ) *
        normBinomMoment .R C j ((d * ravagnaniStep dims - ravagnaniWeight C j : ℕ) : ℤ) *
        qBinom (Fintype.card Fq : ℚ) (firstDim dims) d := by
  have hm_pos := step_pos hdims; have hr := hr0_of_dims hdims
  have hb_eq := normBinomMoment_ravagnani_eq_div hdims C ((Nat.sub_add_cancel hle).symm ▸
    firstDim_mul_step hdims ▸ Nat.mul_le_mul_right _ hdn)
    (Nat.dvd_sub (dvd_mul_left _ d) (ravagnaniStep_dvd_ravagnaniWeight hdims C j))
  rw [Nat.sub_add_cancel hle] at hb_eq
  rcases lt_or_eq_of_le hdn with hlt | rfl
  · have hfilt : ((nLat dims .R).filter fun x ↦ tupleProd x = ((d * ravagnaniStep dims : ℕ) : ℤ))
        = (firstDeltaSet dims).image fun i ↦ ravagnaniTupleAt dims i (d : ℤ) := by
      ext x; simp only [Finset.mem_filter, nLat_R, mem_nLatR_iff, mem_nLatCl_iff,
        inZLatR_iff, inZLatRAt_iff, Finset.mem_image]; constructor
      · rintro ⟨⟨_, i, hi, hall⟩, hprod⟩
        have hx : ravagnaniTupleAt dims i (x i) = x := funext fun s ↦ (eq_or_ne s i).elim
          (· ▸ ravagnaniTupleAt_self dims i _)
          fun hs ↦ (ravagnaniTupleAt_of_ne dims hs _).trans (hall s hs).symm
        have hp := tupleProd_ravagnaniTupleAt_eq_mul hdims hi (x i); rw [hx, hprod] at hp
        have hxi : x i = (d : ℤ) := mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hm_pos.ne')
          (by push_cast at hp ⊢; linarith)
        exact ⟨i, hi, by rw [← hxi, hx]⟩
      · rintro ⟨i, hi, rfl⟩
        have hm := (mem_nLatAt_iff (Or.inr rfl)).mp (ravagnaniTupleAt_mem hdims
          (Or.inr rfl) hi hd1 (mem_firstDeltaSet_iff.mp hi ▸ hlt.le)).1
        exact ⟨⟨mem_nLatCl_iff.mp hm.1, i, hm.2⟩, by
          rw [tupleProd_ravagnaniTupleAt_eq_mul hdims hi]; push_cast; ring⟩
    have hinj : Set.InjOn (fun i : Fin r ↦ ravagnaniTupleAt dims i (d : ℤ)) (firstDeltaSet dims) :=
      fun i₁ hi₁ i₂ _ heq ↦ by_contra fun hne ↦ by
        have h1 := congrFun heq i₁; dsimp only at h1
        rw [ravagnaniTupleAt_self, ravagnaniTupleAt_of_ne dims hne,
          ← mem_firstDeltaSet_iff.mp hi₁] at h1; omega
    have hsum : (∑ i ∈ firstDeltaSet dims,
          refinedBinomMoment .R C j (ravagnaniTupleAt dims i (d : ℤ))) =
        binomMoment (ravagnaniAnticodes Fq dims) C j (d * ravagnaniStep dims) := by
      rw [← anticodeFamily_R, ← RefinedKind.toAnticodeKind_R,
        binomMoment_eq_sum_refinedBinomMoment hdims .R C j (Nat.mul_pos hd1 hm_pos),
        hfilt, Finset.sum_image fun i₁ hi₁ i₂ hi₂ h ↦ hinj hi₁ hi₂ h]
    have hmn : 0 < ravagnaniStep dims * firstDim dims := Nat.mul_pos hm_pos
      (firstDim_of_pos dims hr ▸ dims_pos hdims ⟨0, hr⟩)
    have hcard : (anticodesOfDim (ravagnaniAnticodes Fq dims) (d * ravagnaniStep dims)).card =
        (firstDeltaSet dims).card * qBinom (Fintype.card Fq) (firstDim dims) d := by
      have hdm_lt := firstDim_mul_step hdims ▸ Nat.mul_lt_mul_of_pos_right hlt hm_pos
      have hdm_pos := Nat.mul_pos hd1 hm_pos
      rw [card_anticodesOfDim_ravagnani hdims, ite_eq_right (by omega),
        ite_eq_left (by rw [← firstDim_mul_step hdims]; exact ⟨d, by ring⟩),
        ← firstDim_mul_step hdims, mul_comm (firstDim dims), mul_assoc, Nat.mul_div_cancel _ hmn]
    have hc1 : ((firstDeltaSet dims).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (lt_of_lt_of_le Nat.zero_lt_one (card_firstDeltaSet_pos dims hr)).ne'
    have hq1 := (qBinom_rat_pos (one_lt_card_rat Fq) (n := firstDim dims) hlt.le).ne'
    rw [hsum, hb_eq, hcard, Nat.cast_mul, qBinom_nat_eq_rat]; field_simp [hc1, hq1]
  · have hmom_top : refinedBinomMoment .R C j (fullTuple dims) =
        binomMoment (ravagnaniAnticodes Fq dims) C j (totalDim dims) := by
      rw [refinedBinomMoment_def, binomMoment_def]; congr 1; ext B
      rw [mem_refinedAnticodesOfDist_iff, mem_anticodesOfDim_iff, RefinedKind.toAnticodeKind_R,
        anticodeFamily_R]; refine and_congr_right fun hBR ↦ ⟨fun hdd ↦ ?_, fun hdim ↦ ?_⟩
      · obtain ⟨k, _, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hBR
        have hp := tupleProd_dimDist_of_mem_closureAnticodes
          (mem_closureAnticodes_iff.mpr ⟨_, (slotAnticode_def k W).symm⟩)
        have hft : tupleProd (fullTuple dims) = (totalDim dims : ℤ) := by
          rw [tupleProd_def, totalDim_def, Nat.cast_prod]
          exact Finset.prod_congr rfl fun s _ ↦ fullTuple_apply dims s
        rw [hdd, hft] at hp; omega
      · have hU : (⊤ : TensorCode Fq dims) =
            closureSubspace (fun _ : Fin r ↦ (⊤ : Submodule Fq _)) :=
          ((closureSubspace_eq_top_iff (dims_pos hdims)).mpr fun _ ↦ rfl).symm
        have hne : (⊤ : TensorCode Fq dims) ≠ ⊥ := fun hbot ↦ (totalDim_pos hdims).ne' <| by
          simpa [finrank_tensorSpace] using
            congrArg (fun S : TensorCode Fq dims ↦ finrank Fq ↥S) hbot
        rw [Submodule.eq_top_of_finrank_eq (hdim.trans (finrank_tensorSpace _ _).symm), hU,
          dimDist_closureSubspace_of_ne_bot (hU ▸ hne)]; funext s; simp [fullTuple_apply]
    have hfull : ∀ i ∈ firstDeltaSet dims,
        ravagnaniTupleAt dims i (firstDim dims : ℤ) = fullTuple dims := fun i hi ↦ funext fun ℓ ↦
      (eq_or_ne ℓ i).elim (fun h ↦ by
        subst h; rw [ravagnaniTupleAt_self, fullTuple_apply, mem_firstDeltaSet_iff.mp hi])
        fun h ↦ (ravagnaniTupleAt_of_ne dims h _).trans (fullTuple_apply dims ℓ).symm
    have hcard_top : (anticodesOfDim (ravagnaniAnticodes Fq dims) (totalDim dims)).card = 1 := by
      rw [card_anticodesOfDim_ravagnani hdims, ite_eq_left (Or.inr rfl)]
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hfull i hi, hmom_top], Finset.sum_const,
      nsmul_eq_mul, hb_eq, firstDim_mul_step hdims, hcard_top, qBinom_self]; simp

/-- Ravagnani $\log_q$ upper bound from normalized binomial moments (`thm:boundR`, valid for all
$|\delta_1| \ge 1$). -/
theorem ravagnaniWeight_le_logb_normBinomMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) (hlt : ravagnaniWeight C j < totalDim dims) :
    (ravagnaniWeight C j : ℝ) ≤
      (ravagnaniStep dims : ℝ) * Real.logb (Fintype.card Fq : ℝ)
        ((normBinomMoment .R C j (ravagnaniStep dims : ℤ) : ℝ) /
          (normBinomMoment .R C j 0 : ℝ) * ((Fintype.card Fq : ℝ) - 1) + 1) -
        (ravagnaniStep dims : ℝ) := by
  have hm_pos := step_pos hdims; have hr := hr0_of_dims hdims
  have hδ1_pos : (0 : ℚ) < ((firstDeltaSet dims).card : ℚ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (card_firstDeltaSet_pos dims hr))
  obtain ⟨ht_eq, hd₀1, hd₀_lt⟩ := ravagnaniWeight_div_bounds hdims C hj hlt
  have hb₀_pos := normBinomMoment_ravagnani_zero_pos hdims C hlt
  have hmin : ∀ i ∈ firstDeltaSet dims, ∀ U' : Submodule Fq (Fin (dims i) → Fq),
      finrank Fq ↥U' < ravagnaniWeight C j / ravagnaniStep dims →
        finrank Fq ↥(C ⊓ slotAnticode i U') < j := fun i hi U' hU' ↦ by
    by_contra! hjU'
    have hle := tensorWeight_le_of_mem (mem_ravagnaniAnticodes_iff.mpr
      ⟨i, (mem_firstDeltaSet_iff.mp hi).symm, U', rfl⟩) hjU'
    have hdiv : totalDim dims / dims i = ravagnaniStep dims := by
      rw [← mem_firstDeltaSet_iff.mp hi, ← ravagnaniStep_def]
    rw [finrank_slotAnticode (dims_pos hdims), hdiv, ← ravagnaniWeight_def, ← ht_eq,
      mul_comm] at hle
    exact absurd (Nat.le_of_mul_le_mul_left hle hm_pos) (not_le.mpr hU')
  have hsum : (∑ i ∈ firstDeltaSet dims, refinedBinomMoment .R C j
        (ravagnaniTupleAt dims i ((ravagnaniWeight C j / ravagnaniStep dims : ℕ) : ℤ))) *
      qBinom (Fintype.card Fq : ℚ) (firstDim dims - ravagnaniWeight C j / ravagnaniStep dims) 1 ≤
      ∑ i ∈ firstDeltaSet dims, refinedBinomMoment .R C j
        (ravagnaniTupleAt dims i ((ravagnaniWeight C j / ravagnaniStep dims + 1 : ℕ) : ℤ)) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hdi : dims i = firstDim dims := (mem_firstDeltaSet_iff.mp hi).symm
    have hs := slotwise_hyperplane_ineq hdims .R C i hd₀1
      (ravagnaniTupleAt_mem hdims (Or.inr rfl) hi hd₀1 (hdi ▸ hd₀_lt.le)).2
      (ravagnaniTupleAt_mem hdims (Or.inr rfl) hi (Nat.le_add_left _ _) (hdi ▸ hd₀_lt)).2
      (hmin i hi)
    rwa [hdi] at hs
  rw [sum_refinedBinomMoment_ravagnaniTupleAt hdims C j hd₀1 hd₀_lt.le ht_eq.ge,
    sum_refinedBinomMoment_ravagnaniTupleAt hdims C j (Nat.le_add_left 1 _) hd₀_lt
      (by rw [add_one_mul, ht_eq]; omega), ht_eq, Nat.sub_self, Nat.cast_zero,
    show (ravagnaniWeight C j / ravagnaniStep dims + 1) * ravagnaniStep dims -
      ravagnaniWeight C j = ravagnaniStep dims by rw [add_one_mul, ht_eq]; omega] at hsum
  exact ht_eq ▸ logb_bound_of_qBinom_ineq (Fq := Fq) (ravagnaniStep dims) hd₀_lt hb₀_pos
    (le_of_mul_le_mul_left (by linarith) hδ1_pos)

/-- Constant coefficient of the Ravagnani $j$-th tensor zeta polynomial (`cor:boundR1`). -/
theorem zetaPolyCoeff_zero_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) :
    zetaPolyCoeff C j 0 = normBinomMoment .R C j 0 := by
  have hm_pos := step_pos hdims; rw [zetaPolyCoeff_def, Finset.sum_range_succ']
  simp only [Nat.cast_zero, sub_zero, mul_zero, qBinom_zero_right, pow_zero, one_mul,
    show Nat.choose 0 2 = 0 by decide]
  rw [Finset.sum_eq_zero fun x _ ↦ by
    rw [normBinomMoment_of_neg .R C j (mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hm_pos)
      (by omega : (0 - ((x + 1 : ℕ) : ℤ)) < 0)), mul_zero], zero_add]

/-- Linear coefficient of the Ravagnani $j$-th tensor zeta polynomial (`cor:boundR1`). -/
theorem zetaPolyCoeff_one_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) :
    zetaPolyCoeff C j 1 = normBinomMoment .R C j (ravagnaniStep dims : ℤ) -
      qBinom ((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) (j + 1) 1 *
        normBinomMoment .R C j 0 := by
  have hm_pos := step_pos hdims
  rw [zetaPolyCoeff_def, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, sub_zero, mul_one, qBinom_zero_right, pow_zero, one_mul,
    show Nat.choose 0 2 = 0 by decide, show Nat.choose 1 2 = 0 by decide,
    show (1 : ℤ) - ((0 + 1 : ℕ) : ℤ) = 0 by omega, mul_zero]
  rw [Finset.sum_eq_zero fun x _ ↦ by
    rw [normBinomMoment_of_neg .R C j (mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hm_pos)
      (by omega : (1 - ((x + 1 + 1 : ℕ) : ℤ)) < 0)), mul_zero], zero_add]; ring

/-- Ravagnani $\log_q$ upper bound in terms of zeta-polynomial coefficients (`cor:boundR1`). -/
theorem ravagnaniWeight_le_logb_zetaPolyCoeff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) (hlt : ravagnaniWeight C j < totalDim dims) :
    let α : ℚ := zetaPolyCoeff C j 1 / zetaPolyCoeff C j 0
    (ravagnaniWeight C j : ℝ) ≤
      (ravagnaniStep dims : ℝ) * Real.logb (Fintype.card Fq : ℝ)
        (((α : ℝ) + ((qBinom ((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) (j + 1) 1 : ℚ) : ℝ)) *
          ((Fintype.card Fq : ℝ) - 1) + 1) -
        (ravagnaniStep dims : ℝ) := by
  have hb₀ := normBinomMoment_ravagnani_zero_pos hdims C hlt
  have hreal : (normBinomMoment .R C j (ravagnaniStep dims : ℤ) : ℝ) /
      (normBinomMoment .R C j 0 : ℝ) = ((zetaPolyCoeff C j 1 / zetaPolyCoeff C j 0 : ℚ) : ℝ) +
        ((qBinom ((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) (j + 1) 1 : ℚ) : ℝ) := by
    exact_mod_cast (by
      rw [zetaPolyCoeff_zero_eq hdims, zetaPolyCoeff_one_eq hdims]; field_simp [hb₀.ne']; ring :
      normBinomMoment .R C j (ravagnaniStep dims : ℤ) / normBinomMoment .R C j 0 =
        zetaPolyCoeff C j 1 / zetaPolyCoeff C j 0 +
          qBinom ((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) (j + 1) 1)
  simpa only [hreal] using ravagnaniWeight_le_logb_normBinomMoment hdims C hj hlt

private lemma prod_one_sub_C_mul_X_coeff_zero_one (roots : Multiset ℂ) :
    ((roots.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod).coeff 0 = 1 ∧
      ((roots.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod).coeff 1 = -roots.sum := by
  induction roots using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, sub_mul, one_mul, mul_assoc]
    have hc0 : (Polynomial.C a * (Polynomial.X *
        (s.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod)).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul, mul_comm Polynomial.X, Polynomial.coeff_mul_X_zero, mul_zero]
    have hc1 : (Polynomial.C a * (Polynomial.X *
        (s.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod)).coeff 1 = a := by
      rw [Polynomial.coeff_C_mul, mul_comm Polynomial.X, Polynomial.coeff_mul_X, ih.1, mul_one]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hc0, hc1, ih.1, ih.2, sub_zero]
    exact ⟨rfl, by ring⟩

private lemma prod_X_sub_C_eq_prod_one_sub_inv (m : Multiset ℂ) (hm : ∀ z ∈ m, z ≠ 0) :
    (m.map fun z ↦ Polynomial.X - Polynomial.C z).prod =
      Polynomial.C (m.map (- ·)).prod *
        ((m.map (·⁻¹)).map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hlin : Polynomial.X - Polynomial.C z =
        Polynomial.C (-z) * (1 - Polynomial.C z⁻¹ * Polynomial.X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul,
        mul_inv_cancel₀ (hm z (Multiset.mem_cons_self z s)), map_neg, map_neg, map_one]; ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
      ih fun w hw ↦ hm w (Multiset.mem_cons_of_mem hw), hlin, map_mul]; ring

private lemma zetaPoly_neg_sum_roots_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hlt : ravagnaniWeight C j < totalDim dims) {c₀ : ℂ} {roots : Multiset ℂ}
    (hsplit : (zetaPoly C j).map (algebraMap ℚ ℂ) =
      Polynomial.C c₀ * (roots.map fun ρ ↦ 1 - Polynomial.C ρ * Polynomial.X).prod) :
    -roots.sum = ((zetaPolyCoeff C j 1 / zetaPolyCoeff C j 0 : ℚ) : ℂ) := by
  obtain ⟨B₀, _, hjB₀, _⟩ := exists_witness_of_tensorWeight_lt (by
    simpa [ravagnaniWeight_def] using hlt)
  have hjk := hjB₀.trans (finrank_mono inf_le_left)
  have hb₀_pos : 0 < zetaPolyCoeff C j 0 :=
    zetaPolyCoeff_zero_eq hdims C j ▸ normBinomMoment_ravagnani_zero_pos hdims C hlt
  have hprod := prod_one_sub_C_mul_X_coeff_zero_one roots
  have hc₀ := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff 0) hsplit
  have hc₁ := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff 1) hsplit
  rw [Polynomial.coeff_map, coeff_zetaPoly hdims C hjk 0, Nat.cast_zero, eq_ratCast,
    Polynomial.coeff_C_mul, hprod.1, mul_one] at hc₀
  rw [Polynomial.coeff_map, coeff_zetaPoly hdims C hjk 1, Nat.cast_one, eq_ratCast,
    Polynomial.coeff_C_mul, hprod.2, ← hc₀] at hc₁
  have hne : (zetaPolyCoeff C j 0 : ℂ) ≠ 0 := by exact_mod_cast hb₀_pos.ne'
  push_cast; rw [eq_div_iff hne, hc₁]; ring

/-- Existence of a reciprocal-root factorization of
$(P_{\mathcal{C}}^{(\mathrm{R}, j)})_{\mathbb{C}}$ over $\mathbb{C}$ when
$t_j^{\mathrm{R}}(\mathcal{C}) < n$. -/
theorem exists_reciprocal_roots_zetaPoly {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hlt : ravagnaniWeight C j < totalDim dims) :
    ∃ (c₀ : ℂ) (roots : Multiset ℂ), c₀ ≠ 0 ∧ (∀ ρ ∈ roots, ρ ≠ 0) ∧
      (zetaPoly C j).map (algebraMap ℚ ℂ) =
        Polynomial.C c₀ * (roots.map fun ρ ↦ 1 - Polynomial.C ρ * Polynomial.X).prod ∧
      -roots.sum = ((zetaPolyCoeff C j 1 / zetaPolyCoeff C j 0 : ℚ) : ℂ) := by
  obtain ⟨B₀, _, hjB₀, _⟩ := exists_witness_of_tensorWeight_lt (by
    simpa [ravagnaniWeight_def] using hlt)
  let P : Polynomial ℂ := (zetaPoly C j).map (algebraMap ℚ ℂ)
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map, coeff_zetaPoly hdims C (hjB₀.trans (finrank_mono inf_le_left)) 0,
      Nat.cast_zero, eq_ratCast]
    exact_mod_cast (zetaPolyCoeff_zero_eq hdims C j ▸
      normBinomMoment_ravagnani_zero_pos hdims C hlt).ne'
  have hroots_ne0 : ∀ z ∈ P.roots, z ≠ 0 := fun z hz h0 ↦ by
    subst h0
    have hev := (Polynomial.mem_roots fun e ↦ hP0 (by rw [e, Polynomial.coeff_zero])).mp hz
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at hev; exact hP0 hev
  have hsplit := (IsAlgClosed.splits P).eq_prod_roots
  rw [prod_X_sub_C_eq_prod_one_sub_inv P.roots hroots_ne0, ← mul_assoc, ← map_mul] at hsplit
  refine ⟨P.leadingCoeff * (P.roots.map (- ·)).prod, P.roots.map (·⁻¹), fun hc₀ ↦ ?_,
    fun ρ hρ ↦ ?_, hsplit, zetaPoly_neg_sum_roots_eq hdims C hlt hsplit⟩
  · have hc := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff 0) hsplit
    rw [hc₀, Polynomial.C_0, zero_mul, Polynomial.coeff_zero] at hc; exact hP0 hc
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hρ; exact inv_ne_zero (hroots_ne0 z hz)

/-- Reciprocal-root form of `cor:boundR1`. -/
theorem ravagnaniWeight_le_logb_reciprocal_roots {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) (hlt : ravagnaniWeight C j < totalDim dims) {c₀ : ℂ} {roots : Multiset ℂ}
    (hsplit : (zetaPoly C j).map (algebraMap ℚ ℂ) =
      Polynomial.C c₀ * (roots.map fun ρ ↦ 1 - Polynomial.C ρ * Polynomial.X).prod)
    {α : ℝ} (hα : (α : ℂ) = -roots.sum) :
    (ravagnaniWeight C j : ℝ) ≤
      (ravagnaniStep dims : ℝ) * Real.logb (Fintype.card Fq : ℝ)
        ((α + ((qBinom ((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) (j + 1) 1 : ℚ) : ℝ)) *
          ((Fintype.card Fq : ℝ) - 1) + 1) -
        (ravagnaniStep dims : ℝ) := by
  rw [Complex.ofReal_inj.mp (hα.trans (zetaPoly_neg_sum_roots_eq hdims C hlt hsplit))]
  exact ravagnaniWeight_le_logb_zetaPolyCoeff hdims C hj hlt

/-! ### 2. General Lower Bound and Delsarte Singleton Bound (Proposition L1809) -/

/-- Whenever $B \in \mathcal{A}$ satisfies $j \le \dim(\mathcal{C} \cap B)$,
$j \le t_j^{\mathcal{A}}(\mathcal{C})$ (Proposition L1809(1)). -/
theorem le_tensorWeight_of_exists {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A : Finset (TensorCode Fq dims)} {C : TensorCode Fq dims} {j : ℕ}
    (hex : ∃ B ∈ A, j ≤ Module.finrank Fq ↥(C ⊓ B)) : j ≤ tensorWeight A C j := by
  rw [tensorWeight_def, ite_eq_left hex]; rcases hex with ⟨B₀, hB₀, hj₀⟩
  rcases Nat.sInf_mem (s := { d | ∃ B ∈ A, j ≤ finrank Fq ↥(C ⊓ B) ∧ finrank Fq ↥B = d })
    ⟨_, B₀, hB₀, hj₀, rfl⟩ with ⟨_, _, hjB, hBdim⟩
  exact hBdim ▸ hjB.trans (finrank_mono inf_le_right)

/-- For any anticode family $\mathcal{A}$ and $j \le n$, $j \le t_j^{\mathcal{A}}(\mathcal{C})$
(Proposition L1809(1)). -/
theorem le_tensorWeight {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) {j : ℕ} (hj : j ≤ totalDim dims) :
    j ≤ tensorWeight A C j := by
  by_cases hex : ∃ B ∈ A, j ≤ finrank Fq ↥(C ⊓ B)
  · exact le_tensorWeight_of_exists hex
  · rw [tensorWeight_def, ite_eq_right hex]; exact hj.trans (Nat.le_add_right _ _)

/-- Delsarte Singleton-type upper bound on every active Delsarte coordinate $i$ (Proposition
L1809(2)). -/
theorem delsarte_singleton_bound {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) (i : Fin r)
    (hi : i.1 + 1 < r ∨ 1 < (Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s).card) :
    (tensorWeight (delsarteAnticodes Fq dims) C j : ℤ) ≤ (totalDim dims : ℤ) -
      ((totalDim dims / dims i : ℕ) : ℤ) *
        Int.ediv ((Module.finrank Fq ↥C : ℤ) - (j : ℤ)) ((totalDim dims / dims i : ℕ) : ℤ) := by
  have hmul := totalDim_div_mul dims i; have hmᵢ_pos := totalDim_div_pos hdims i
  have hCk : finrank Fq ↥C ≤ totalDim dims := by
    simpa [finrank_tensorSpace] using Submodule.finrank_le C
  have hdiv_le : (totalDim dims / dims i) * ((finrank Fq ↥C - j) / (totalDim dims / dims i)) ≤
      finrank Fq ↥C - j := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hq_le : (finrank Fq ↥C - j) / (totalDim dims / dims i) ≤ dims i :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans
      ((Nat.sub_le _ _).trans (hCk.trans_eq ((mul_comm _ _).trans hmul).symm))) hmᵢ_pos
  have hle_fin : dims i - (finrank Fq ↥C - j) / (totalDim dims / dims i) ≤
      finrank Fq ↥(⊤ : Submodule Fq (Fin (dims i) → Fq)) := by
    rw [finrank_top, finrank_fin_fun]; exact Nat.sub_le _ _
  obtain ⟨W, _, hWdim⟩ := Submodule.exists_le_and_finrank_eq
    (⊤ : Submodule Fq (Fin (dims i) → Fq)) hle_fin
  have hBdim : finrank Fq ↥(slotAnticode i W) = totalDim dims -
      (totalDim dims / dims i) * ((finrank Fq ↥C - j) / (totalDim dims / dims i)) := by
    rw [finrank_slotAnticode (dims_pos hdims) i W, hWdim, Nat.mul_sub, hmul]
  have hsup_le : finrank Fq ↥(C ⊔ slotAnticode i W) ≤ totalDim dims := by
    simpa [finrank_tensorSpace] using Submodule.finrank_le (C ⊔ slotAnticode i W)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq C (slotAnticode i W); rw [hBdim] at hmod
  have hmq_le := (Nat.mul_le_mul_left (totalDim dims / dims i) hq_le).trans_eq hmul
  have hmem := activeSlot_mem hdims (Or.inl rfl) hi W
  rw [RefinedKind.toAnticodeKind_D, anticodeFamily_D] at hmem
  have hwt := (tensorWeight_le_of_mem (C := C) (j := j) hmem (by omega)).trans_eq hBdim
  have hed : Int.ediv ((finrank Fq ↥C : ℤ) - (j : ℤ)) ((totalDim dims / dims i : ℕ) : ℤ) =
      (((finrank Fq ↥C - j) / (totalDim dims / dims i) : ℕ) : ℤ) := by
    change ((finrank Fq ↥C : ℤ) - (j : ℤ)) / ((totalDim dims / dims i : ℕ) : ℤ) = _
    rw [show (finrank Fq ↥C : ℤ) - (j : ℤ) = ((finrank Fq ↥C - j : ℕ) : ℤ) by omega,
      Int.ofNat_ediv_ofNat]
  rw [hed]; omega

/-- Counterexample showing Proposition L1809(2) fails at an inactive last coordinate (`L1814`). -/
theorem counterexample_prop_1809_inactive_slot :
    let dims : Fin 2 → ℕ := ![2, 3]
    ∃ C : TensorCode (ZMod 2) dims, IsTensorDims dims ∧ Module.finrank (ZMod 2) ↥C = 5 ∧
      tensorWeight (delsarteAnticodes (ZMod 2) dims) C 1 = 3 ∧
      (totalDim dims : ℤ) - ((totalDim dims / dims 1 : ℕ) : ℤ) *
        Int.ediv ((Module.finrank (ZMod 2) ↥C : ℤ) - 1) ((totalDim dims / dims 1 : ℕ) : ℤ) <
        (tensorWeight (delsarteAnticodes (ZMod 2) dims) C 1 : ℤ) := by
  let dims : Fin 2 → ℕ := ![2, 3]
  have hdims : IsTensorDims dims := by
    rw [isTensorDims_iff, firstDim_of_pos _ (by decide), lastDim_of_pos _ (by decide)]
    exact ⟨le_rfl, by decide, fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩
  have htot : totalDim dims = 6 := by rw [totalDim_def]; decide
  let x₀ : TensorSpace (ZMod 2) dims :=
    ⨂ₜ[ZMod 2] i : Fin 2, Pi.single (⟨0, dims_pos hdims i⟩ : Fin (dims i)) (1 : ZMod 2)
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by
    have hd : tensorDot (ZMod 2) dims x₀ x₀ = 1 :=
      (tensorDot_tprod_single _ dims _ _).trans (Finset.prod_eq_one fun i _ ↦ by simp)
    rw [h0, map_zero] at hd; simp at hd
  let C : TensorCode (ZMod 2) dims := dualCode (Submodule.span (ZMod 2) {x₀})
  have hCdim : finrank (ZMod 2) ↥C = 5 := by rw [finrank_dualCode, htot, finrank_span_singleton hx₀]
  have hle3 : tensorWeight (delsarteAnticodes (ZMod 2) dims) C 1 ≤ 3 := by
    have hsb := delsarte_singleton_bound hdims C (j := 1) (by omega) 0 (Or.inl (by decide))
    rw [show totalDim dims / dims 0 = 3 by rw [htot]; decide, hCdim, htot] at hsb
    norm_num at hsb; omega
  have hge3 : 3 ≤ tensorWeight (delsarteAnticodes (ZMod 2) dims) C 1 := by
    rw [delsarteAnticodes_eq_ravagnaniAnticodes_of_dim_two dims, ← ravagnaniWeight_def,
      ← show ravagnaniStep dims = 3 by
        rw [ravagnaniStep_def, htot, firstDim_of_pos _ (by decide)]; decide]
    exact step_le_ravagnaniWeight hdims C le_rfl (by omega)
  refine ⟨C, hdims, hCdim, le_antisymm hle3 hge3, ?_⟩
  rw [show totalDim dims / dims 1 = 2 by rw [htot]; decide, hCdim, htot, le_antisymm hle3 hge3]
  decide

end Papers.arxiv_2212_06249
