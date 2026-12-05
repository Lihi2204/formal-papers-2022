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
public import Papers.arxiv_2212_06249.WeightBounds

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Section 7 (Continued): Refined $\log_q$ Bounds and Non-Vacuity Witnesses

Formalizes the refined Delsarte and Ravagnani $\log_q$ bounds (`thm:boundD`, `cor:boundR`),
single-slot reduction (`Remark L1885`), zero-denominator counterexample
(`counterexample_thm_boundD_cor_boundR_zero_denom`), and joint intended-domain non-vacuity
witnesses (`nonvacuity_three_tensor_code_222`, `nonvacuity_three_tensor_code_233`) from Section 7
(`sec:bounds`) of Giuseppe Cotardo, *Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`),
under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2212_06249
open scoped BigOperators TensorProduct
open Module (finrank finrank_fin_fun)
open Submodule (finrank_mono)

local instance instFiniteDimensionalTensorSpaceRB (Fq : Type*) [Field Fq] {r : ℕ}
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

private lemma ravagnaniWeight_div_bounds (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    {j : ℕ} (hj : 1 ≤ j) (hlt : ravagnaniWeight C j < totalDim dims) :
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

private lemma sum_refinedBinomMoment_ravagnaniTupleAt (hdims : IsTensorDims dims)
    (C : TensorCode Fq dims) (j : ℕ) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ firstDim dims)
    (hle : ravagnaniWeight C j ≤ d * ravagnaniStep dims) :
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
end PrivateField
end PrivateCommon

/-! ### 1. Refined $\log_q$ Bounds (`thm:boundD`, `cor:boundR`) & Remark L1885 -/

section PrivateRefined
variable {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
private lemma inf'_mem_of_slot (dims : Fin r → ℕ) (i : Fin r) (s : Finset (ZTuple r))
    (hs : s.Nonempty) (hall : ∀ a ∈ s, ∀ ℓ : Fin r, ℓ ≠ i → a ℓ = (dims ℓ : ℤ)) :
    s.inf' hs id ∈ s := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.inf'_cons ht]; change a ⊓ t.inf' ht id ∈ _
    have ht_m := ih fun b hb ↦ hall b (Finset.mem_cons_of_mem hb)
    have ha_o := hall a (Finset.mem_cons_self a t)
    have hb_o := hall _ (Finset.mem_cons_of_mem ht_m)
    rcases le_total (a i) ((t.inf' ht id) i) with hle | hle
    · rw [inf_eq_left.mpr fun ℓ ↦ (eq_or_ne ℓ i).elim (· ▸ hle)
        fun hℓ ↦ by rw [ha_o ℓ hℓ, hb_o ℓ hℓ]]; exact Finset.mem_cons_self a t
    · rw [inf_eq_right.mpr fun ℓ ↦ (eq_or_ne ℓ i).elim (· ▸ hle)
        fun hℓ ↦ by rw [hb_o ℓ hℓ, ha_o ℓ hℓ]]; exact Finset.mem_cons_of_mem ht_m

private lemma minTupleAt_def {P : RefinedKind} (hP : P = .D ∨ P = .R) (C : TensorCode Fq dims)
    (j : ℕ) (i : Fin r) :
    minTupleAt Fq P C j i =
      let s := (nLatAt dims P i).filter fun a ↦
        (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a
      if h : s.Nonempty then s.inf' h id else fullTuple dims := by
  classical
  rcases hP with rfl | rfl
  · simp [minTupleAt, nLatAt, RefinedKind.toAnticodeKind_D, anticodeFamily_D, minDelsarteTuple_def]
  · simp [minTupleAt, nLatAt, RefinedKind.toAnticodeKind_R, anticodeFamily_R,
      ← ravagnaniWeight_def, minRavagnaniTuple_def]

private lemma minTupleAt_props {P : RefinedKind} (hP : P = .D ∨ P = .R) (C : TensorCode Fq dims)
    (j : ℕ) (i : Fin r) (hlt : minTupleAt Fq P C j i < fullTuple dims) :
    let s := (nLatAt dims P i).filter fun a ↦
      (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a
    minTupleAt Fq P C j i ∈ s ∧ ∀ a ∈ nLatAt dims P i,
      (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a →
        minTupleAt Fq P C j i ≤ a := by
  classical
  let s := (nLatAt dims P i).filter fun a ↦
    (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a
  have hdef := minTupleAt_def hP C j i
  have hs : s.Nonempty := by
    by_contra hno; rw [hdef, dite_eq_right hno] at hlt; exact lt_irrefl _ hlt
  rw [hdef, dite_eq_left hs]
  exact ⟨inf'_mem_of_slot dims i s hs fun a ha ↦ ((mem_nLatAt_iff hP).mp
      (Finset.mem_filter.mp ha).1).2.2,
    fun a ha hle ↦ Finset.inf'_le id (Finset.mem_filter.mpr ⟨ha, hle⟩)⟩

private lemma minTupleAt_ravagnani_slot (hdims : IsTensorDims dims) {P : RefinedKind}
    (hP : P = .D ∨ P = .R) (C : TensorCode Fq dims) {j : ℕ} {i : Fin r} {d : ℕ}
    (hi : activeSlot dims P i) (hd1 : 1 ≤ d) (hd_lt : d < dims i)
    (hge : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤
      tupleProd (ravagnaniTupleAt dims i (d : ℤ)))
    (hmin_wt : ∀ d' : ℕ, 1 ≤ d' → d' ≤ dims i →
      (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤
        ((totalDim dims / dims i : ℕ) : ℤ) * (d' : ℤ) → d ≤ d') :
    minTupleAt Fq P C j i = ravagnaniTupleAt dims i (d : ℤ) ∧
      minTupleAt Fq P C j i < fullTuple dims := by
  classical
  let s := (nLatAt dims P i).filter fun a ↦
    (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a
  have ha_s : ravagnaniTupleAt dims i (d : ℤ) ∈ s :=
    Finset.mem_filter.mpr ⟨(ravagnaniTupleAt_mem hdims hP hi hd1 hd_lt.le).1, hge⟩
  have heq : minTupleAt Fq P C j i = ravagnaniTupleAt dims i (d : ℤ) := by
    rw [minTupleAt_def hP C j i, dite_eq_left ⟨_, ha_s⟩]
    refine le_antisymm (Finset.inf'_le id ha_s) (Finset.le_inf' _ _ fun a ha ↦ ?_)
    rcases Finset.mem_filter.mp ha with ⟨haP, hawt⟩; dsimp only [id_eq]
    have ha_cl := (mem_nLatAt_iff hP).mp haP
    have hdi := (mem_nLatCl_iff.mp ha_cl.1 i).1; have hle := (mem_nLatCl_iff.mp ha_cl.1 i).2
    obtain ⟨d', hd'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a i)
    have ha_at : a = ravagnaniTupleAt dims i (a i) := funext fun ℓ ↦ (eq_or_ne ℓ i).elim
      (fun h ↦ by subst h; exact (ravagnaniTupleAt_self dims _ _).symm)
      fun hℓ ↦ (ha_cl.2.2 ℓ hℓ).trans (ravagnaniTupleAt_of_ne dims hℓ _).symm
    rw [ha_at, hd', tupleProd_ravagnaniTupleAt hdims i] at hawt
    intro ℓ; rcases eq_or_ne ℓ i with rfl | hℓ
    · rw [ravagnaniTupleAt_self, hd']; exact_mod_cast hmin_wt d' (by omega) (by omega) hawt
    · rw [ravagnaniTupleAt_of_ne dims hℓ]; exact (ha_cl.2.2 ℓ hℓ).ge
  exact ⟨heq, heq ▸ Pi.lt_def.mpr ⟨fun ℓ ↦ (eq_or_ne ℓ i).elim
    (fun h ↦ by subst h; rw [ravagnaniTupleAt_self, fullTuple_apply]; exact_mod_cast hd_lt.le)
    fun hℓ ↦ by rw [ravagnaniTupleAt_of_ne dims hℓ, fullTuple_apply],
    ⟨i, by rw [ravagnaniTupleAt_self, fullTuple_apply]; exact_mod_cast hd_lt⟩⟩⟩

private lemma refinedNormMoment_of_mem_nLat (hdims : IsTensorDims dims) (P : RefinedKind)
    (C : TensorCode Fq dims) (j : ℕ) {a : ZTuple r} (ha : a ∈ nLat dims P) (hZ : InZLat dims P a)
    (hQ : RefinedZetaPred dims P a)
    (hge : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a) :
    refinedBinomMoment P C j a /
        ∏ ℓ : Fin r, qBinom (Fintype.card Fq : ℚ) (dims ℓ) (a ℓ).toNat =
      refinedNormMoment P C j a := by
  have hprod_ne : (∏ ℓ : Fin r, qBinom (Fintype.card Fq : ℚ) (dims ℓ) (a ℓ).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ qBinom_rat_ne_zero (one_lt_card_rat Fq)
      (by have := mem_nLatCl_iff.mp (nLat_subset_nLatCl dims P ha) ℓ; omega)
  by_cases hle : tupleProd a ≤ (totalDim dims : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims P.toAnticodeKind) (dualCode C) 1 : ℤ)
  · exact (refinedNormMoment_of_le_of_mem P C j hZ hge hle ha hQ).symm
  · have hgt := lt_of_not_ge hle
    rw [refinedNormMoment_of_gt_of_pred P C j hZ hge hgt hQ,
      refinedBinomMoment_eq_of_gt hdims P C j (Finset.mem_insert_of_mem ha) hgt,
      mul_div_cancel_right₀ _ hprod_ne]

private lemma refinedNormMoment_pos_of_witness (hdims : IsTensorDims dims) {P : RefinedKind}
    (hP : P = .D ∨ P = .R) (C : TensorCode Fq dims) {j : ℕ} {i : Fin r}
    (W : Submodule Fq (Fin (dims i) → Fq)) (hi : activeSlot dims P i) (hW1 : 1 ≤ finrank Fq ↥W)
    (hW_lt : finrank Fq ↥W < dims i)
    (hB : slotAnticode i W ∈ anticodeFamily Fq dims P.toAnticodeKind)
    (hjB : j ≤ finrank Fq ↥(C ⊓ slotAnticode i W))
    (hge : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤
      tupleProd (ravagnaniTupleAt dims i (finrank Fq ↥W : ℤ))) :
    0 < refinedNormMoment P C j (ravagnaniTupleAt dims i (finrank Fq ↥W : ℤ)) := by
  have hB_ne : slotAnticode (Fq := Fq) (dims := dims) i W ≠ ⊥ := mt (slotAnticode_eq_bot_iff
    (dims_pos hdims)).mp fun hbot ↦ by rw [hbot, finrank_bot] at hW1; omega
  have hmem := (ravagnaniTupleAt_mem hdims hP hi hW1 hW_lt.le).2
  have hpred := refinedZetaPred_ravagnaniTupleAt hdims hP hi (finrank Fq ↥W : ℤ)
  have h0 : 0 < binomMomentAt C (slotAnticode i W) j := by
    rw [binomMomentAt_apply]; exact qBinom_rat_pos (one_lt_card_rat Fq) hjB
  have hbm_pos : 0 < refinedBinomMoment P C j (ravagnaniTupleAt dims i (finrank Fq ↥W : ℤ)) := by
    rw [refinedBinomMoment_def]
    exact h0.trans_le (Finset.single_le_sum (f := fun B ↦ binomMomentAt C B j) (fun _ _ ↦ by
      rw [binomMomentAt_apply, ← qBinom_nat_eq_rat]; exact Nat.cast_nonneg _)
      (mem_refinedAnticodesOfDist_iff.mpr ⟨hB, dimDist_slotAnticode_of_ne_bot i hB_ne⟩))
  rw [← refinedNormMoment_of_mem_nLat hdims P C j hmem hpred.1 hpred.2 hge,
    prod_qBinom_ravagnaniTupleAt]
  exact div_pos hbm_pos (qBinom_rat_pos (one_lt_card_rat Fq) hW_lt.le)

private lemma weight_le_logb_of_minTuple (hdims : IsTensorDims dims) {P : RefinedKind}
    (hP : P = .D ∨ P = .R) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j) (i : Fin r)
    (hlt : minTupleAt Fq P C j i < fullTuple dims)
    (hpos : 0 < refinedNormMoment P C j (minTupleAt Fq P C j i)) :
    (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℝ) ≤
      ((totalDim dims / dims i : ℕ) : ℝ) * Real.logb (Fintype.card Fq : ℝ)
        ((refinedNormMoment P C j (minTupleAt Fq P C j i + unitTuple i) : ℝ) /
          (refinedNormMoment P C j (minTupleAt Fq P C j i) : ℝ) *
            ((Fintype.card Fq : ℝ) - 1) + 1) - ((totalDim dims / dims i : ℕ) : ℝ) := by
  obtain ⟨hc_mem, hc_min⟩ := minTupleAt_props hP C j i hlt
  have hc_filt := Finset.mem_filter.mp hc_mem
  obtain ⟨hcl_c, hi, hall_c⟩ := (mem_nLatAt_iff hP).mp hc_filt.1
  have hci_ge := (mem_nLatCl_iff.mp hcl_c i).1; have hci_le := (mem_nLatCl_iff.mp hcl_c i).2
  obtain ⟨d₀, hd₀_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ minTupleAt Fq P C j i i)
  have hd₀_lt : d₀ < dims i := lt_of_le_of_ne (by omega) fun heq ↦ hlt.ne (funext fun ℓ ↦
    (eq_or_ne ℓ i).elim (fun h ↦ by subst h; rw [hd₀_eq, fullTuple_apply]; exact_mod_cast heq)
      fun hℓ ↦ (hall_c ℓ hℓ).trans (fullTuple_apply dims ℓ).symm)
  have hd₀1 : 1 ≤ d₀ := by omega
  have hc_nat : ravagnaniTupleAt dims i (d₀ : ℤ) = minTupleAt Fq P C j i := funext fun ℓ ↦
    (eq_or_ne ℓ i).elim (fun h ↦ by subst h; rw [ravagnaniTupleAt_self, hd₀_eq])
      fun hℓ ↦ (ravagnaniTupleAt_of_ne dims hℓ _).trans (hall_c ℓ hℓ).symm
  have hc1_nat : ravagnaniTupleAt dims i ((d₀ + 1 : ℕ) : ℤ) =
      minTupleAt Fq P C j i + unitTuple i := funext fun ℓ ↦ (eq_or_ne ℓ i).elim
    (fun h ↦ by subst h; simp [ravagnaniTupleAt_self, unitTuple_self, hd₀_eq])
    fun hℓ ↦ by rw [ravagnaniTupleAt_of_ne dims hℓ, Pi.add_apply, unitTuple_of_ne hℓ, add_zero,
      hall_c ℓ hℓ]
  have hmin_U : ∀ U' : Submodule Fq (Fin (dims i) → Fq),
      finrank Fq ↥U' < d₀ → finrank Fq ↥(C ⊓ slotAnticode i U') < j := fun U' hU' ↦ by
    by_cases hbot : U' = ⊥
    · rw [hbot, slotAnticode_bot_eq, inf_bot_eq, finrank_bot]; exact hj
    · have hU'1 := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hbot)
      have hlt_wt : tupleProd (ravagnaniTupleAt dims i (finrank Fq ↥U' : ℤ)) <
          (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) := by
        by_contra! hge
        have hca' := hc_min _ (ravagnaniTupleAt_mem hdims hP hi hU'1 (by omega)).1 hge i
        rw [ravagnaniTupleAt_self, hd₀_eq] at hca'; have : d₀ ≤ _ := Int.ofNat_le.mp hca'; omega
      by_contra! hjU'
      have hwt := tensorWeight_le_of_mem (activeSlot_mem hdims hP hi U') hjU'
      rw [finrank_slotAnticode (dims_pos hdims) i U', tupleProd_ravagnaniTupleAt hdims i] at *
      omega
  have hmem₀ := (ravagnaniTupleAt_mem hdims hP hi hd₀1 hd₀_lt.le).2
  have hmem₁ := (ravagnaniTupleAt_mem hdims hP hi (by omega) hd₀_lt).2
  have hslot := slotwise_hyperplane_ineq hdims P C i hd₀1 hmem₀ hmem₁ hmin_U
  have hpred₀ := refinedZetaPred_ravagnaniTupleAt hdims hP hi (d₀ : ℤ)
  have hpred₁ := refinedZetaPred_ravagnaniTupleAt hdims hP hi ((d₀ + 1 : ℕ) : ℤ)
  have hc_ge : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤
      tupleProd (ravagnaniTupleAt dims i (d₀ : ℤ)) := hc_nat ▸ hc_filt.2
  have hprod_le : tupleProd (ravagnaniTupleAt dims i (d₀ : ℤ)) ≤
      tupleProd (ravagnaniTupleAt dims i ((d₀ + 1 : ℕ) : ℤ)) := by
    rw [tupleProd_ravagnaniTupleAt hdims i, tupleProd_ravagnaniTupleAt hdims i]
    have := totalDim_div_pos hdims i; push_cast; nlinarith
  have hnm₀ := refinedNormMoment_of_mem_nLat hdims P C j hmem₀ hpred₀.1 hpred₀.2 hc_ge
  have hnm₁ := refinedNormMoment_of_mem_nLat hdims P C j hmem₁ hpred₁.1 hpred₁.2
    (hc_ge.trans hprod_le)
  rw [prod_qBinom_ravagnaniTupleAt, hc_nat] at hnm₀
  rw [prod_qBinom_ravagnaniTupleAt, hc1_nat] at hnm₁; rw [hc_nat, hc1_nat] at hslot
  have hq₀ := (qBinom_rat_pos (one_lt_card_rat Fq) (n := dims i) hd₀_lt.le).ne'
  have hq₁ := (qBinom_rat_pos (one_lt_card_rat Fq) (n := dims i) (k := d₀ + 1) hd₀_lt).ne'
  rw [show refinedBinomMoment P C j (minTupleAt Fq P C j i) =
      refinedNormMoment P C j (minTupleAt Fq P C j i) * qBinom (Fintype.card Fq : ℚ) (dims i) d₀
      from by rw [← hnm₀, div_mul_cancel₀ _ hq₀],
    show refinedBinomMoment P C j (minTupleAt Fq P C j i + unitTuple i) =
      refinedNormMoment P C j (minTupleAt Fq P C j i + unitTuple i) *
        qBinom (Fintype.card Fq : ℚ) (dims i) (d₀ + 1) from by rw [← hnm₁, div_mul_cancel₀ _ hq₁]]
    at hslot
  have hwt_le : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℝ) ≤
      ((d₀ * (totalDim dims / dims i) : ℕ) : ℝ) := by
    have : ((d₀ * (totalDim dims / dims i) : ℕ) : ℤ) = tupleProd (minTupleAt Fq P C j i) := by
      rw [← hc_nat, tupleProd_ravagnaniTupleAt hdims i]; push_cast; ring
    exact_mod_cast hc_filt.2.trans_eq this.symm
  exact hwt_le.trans
    (logb_bound_of_qBinom_ineq (Fq := Fq) (totalDim dims / dims i) hd₀_lt hpos hslot)

private lemma exists_minTupleAt_pos (hdims : IsTensorDims dims) {P : RefinedKind}
    (hP : P = .D ∨ P = .R) (C : TensorCode Fq dims) {j : ℕ}
    (hlt : tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j < totalDim dims) :
    ∃ i : Fin r, activeSlot dims P i ∧ minTupleAt Fq P C j i < fullTuple dims ∧
      0 < refinedNormMoment P C j (minTupleAt Fq P C j i) := by
  classical
  have hr := hr0_of_dims hdims
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · let i₀ : Fin r := ⟨0, hr⟩
    have hi₀ : activeSlot dims P i₀ := by
      rcases hP with rfl | rfl
      · exact Or.inl (lt_of_lt_of_le Nat.one_lt_two (isTensorDims_iff.mp hdims).1)
      · exact mem_firstDeltaSet_iff.mpr (firstDim_of_pos dims hr)
    let W : Submodule Fq (Fin (dims i₀) → Fq) :=
      Submodule.span Fq {Pi.single (⟨0, dims_pos hdims i₀⟩ : Fin (dims i₀)) (1 : Fq)}
    have hW1 : finrank Fq ↥W = 1 :=
      finrank_span_singleton fun h ↦ by have := congrFun h ⟨0, dims_pos hdims i₀⟩; simp at this
    have hW_lt : finrank Fq ↥W < dims i₀ := hW1 ▸ lt_of_lt_of_le (by decide)
      ((isTensorDims_iff.mp hdims).2.1.trans ((isTensorDims_iff.mp hdims).2.2.1 i₀))
    have hB := activeSlot_mem hdims hP hi₀ W
    have hge : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C 0 : ℤ) ≤
        tupleProd (ravagnaniTupleAt dims i₀ (finrank Fq ↥W : ℤ)) := by
      have hwt := tensorWeight_le_of_mem hB (Nat.zero_le (finrank Fq ↥(C ⊓ slotAnticode i₀ W)))
      rw [finrank_slotAnticode (dims_pos hdims) i₀ W] at hwt
      rw [tupleProd_ravagnaniTupleAt hdims i₀]; exact_mod_cast hwt
    obtain ⟨hc_eq, hc_lt⟩ := minTupleAt_ravagnani_slot hdims hP C hi₀
      (by rw [hW1]) hW_lt hge fun d hd1 _ _ ↦ by omega
    exact ⟨i₀, hi₀, hc_lt, hc_eq ▸ refinedNormMoment_pos_of_witness hdims hP C W hi₀
      (by rw [hW1]) hW_lt hB (Nat.zero_le _) hge⟩
  · obtain ⟨B₀, hB₀, hjB₀, hB₀dim⟩ := exists_witness_of_tensorWeight_lt hlt
    have hB₀_ne : B₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, inf_bot_eq, finrank_bot] at hjB₀; omega
    have hslot : ∃ (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)),
        B₀ = slotAnticode i W ∧ activeSlot dims P i := by
      rcases hP with rfl | rfl
      · rw [RefinedKind.toAnticodeKind_D, anticodeFamily_D, mem_delsarteAnticodes_iff] at hB₀
        obtain ⟨p, hp, i, hip, W, rfl⟩ := hB₀; refine ⟨i, W, rfl, ?_⟩
        by_cases hlt_r : i.1 + 1 < r
        · exact Or.inl hlt_r
        · right; have hi_eq : i = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
          exact Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [lastDim_of_pos dims hr, hi_eq]⟩,
            p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.symm⟩, hip⟩
      · rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R, mem_ravagnaniAnticodes_iff] at hB₀
        obtain ⟨i, hi, W, rfl⟩ := hB₀; exact ⟨i, W, rfl, mem_firstDeltaSet_iff.mpr hi.symm⟩
    obtain ⟨i, W, rfl, hi⟩ := hslot
    have hW_pos : 1 ≤ finrank Fq ↥W := Nat.pos_of_ne_zero fun h0 ↦
      hB₀_ne ((slotAnticode_eq_bot_iff (dims_pos hdims)).mpr (Submodule.finrank_eq_zero.mp h0))
    have hW_lt : finrank Fq ↥W < dims i := Nat.lt_of_mul_lt_mul_left (by
      rw [← finrank_slotAnticode (dims_pos hdims) i W, hB₀dim, totalDim_div_mul dims i]; exact hlt)
    have ha₀_prod : tupleProd (ravagnaniTupleAt dims i (finrank Fq ↥W : ℤ)) =
        (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) := by
      rw [tupleProd_ravagnaniTupleAt hdims i, ← hB₀dim, finrank_slotAnticode (dims_pos hdims) i W]
      push_cast; rfl
    obtain ⟨hc_eq, hc_lt⟩ := minTupleAt_ravagnani_slot hdims hP C hi hW_pos hW_lt
      ha₀_prod.ge fun d _ _ hle ↦ by
        rw [← hB₀dim, finrank_slotAnticode (dims_pos hdims) i W] at hle
        exact Nat.le_of_mul_le_mul_left (Int.ofNat_le.mp (by exact_mod_cast hle))
          (totalDim_div_pos hdims i)
    exact ⟨i, hi, hc_lt, hc_eq ▸ refinedNormMoment_pos_of_witness hdims hP C W hi hW_pos hW_lt
      hB₀ hjB₀ ha₀_prod.ge⟩
end PrivateRefined

/-- Refined Delsarte $\log_q$ upper bound at a single active slot $i$ (`thm:boundD`, guarded by
$b_{\mathfrak{c}^{(j, i)}}^{(\mathrm{D}, j)}(\mathcal{C}) > 0$). -/
theorem delsarteWeight_le_logb_refinedNormMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) {i : Fin r} (hlt : minDelsarteTuple C j i < fullTuple dims)
    (hpos : 0 < refinedNormMoment .D C j (minDelsarteTuple C j i)) :
    (tensorWeight (delsarteAnticodes Fq dims) C j : ℝ) ≤
      ((totalDim dims / dims i : ℕ) : ℝ) * Real.logb (Fintype.card Fq : ℝ)
        ((refinedNormMoment .D C j (minDelsarteTuple C j i + unitTuple i) : ℝ) /
          (refinedNormMoment .D C j (minDelsarteTuple C j i) : ℝ) *
            ((Fintype.card Fq : ℝ) - 1) + 1) -
        ((totalDim dims / dims i : ℕ) : ℝ) := by
  simpa [minTupleAt, RefinedKind.toAnticodeKind_D, anticodeFamily_D] using
    weight_le_logb_of_minTuple hdims (Or.inl rfl) C hj i hlt hpos

/-- Whenever $t_j^{\mathrm{D}}(\mathcal{C}) < n$, at least one active coordinate $i$ satisfies
$\mathfrak{c}^{(j, i)} < \mathfrak{n}$ and $b_{\mathfrak{c}^{(j, i)}}^{(\mathrm{D}, j)}
(\mathcal{C}) > 0$. -/
theorem nonempty_minDelsarteTuple_filter {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hlt : tensorWeight (delsarteAnticodes Fq dims) C j < totalDim dims)
    [DecidablePred fun i : Fin r ↦
      minDelsarteTuple C j i < fullTuple dims ∧
        0 < refinedNormMoment .D C j (minDelsarteTuple C j i)] :
    (Finset.univ.filter fun i : Fin r ↦
      minDelsarteTuple C j i < fullTuple dims ∧
        0 < refinedNormMoment .D C j (minDelsarteTuple C j i)).Nonempty := by
  obtain ⟨i, _, hi⟩ := exists_minTupleAt_pos hdims (Or.inl rfl) C
    (by simpa [RefinedKind.toAnticodeKind_D, anticodeFamily_D] using hlt)
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- Refined Delsarte $\log_q$ minimum bound over active coordinates (`thm:boundD`). -/
theorem delsarteWeight_le_inf_logb_refinedNormMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j)
    [DecidablePred fun i : Fin r ↦
      minDelsarteTuple C j i < fullTuple dims ∧
        0 < refinedNormMoment .D C j (minDelsarteTuple C j i)]
    (hS : (Finset.univ.filter fun i : Fin r ↦
      minDelsarteTuple C j i < fullTuple dims ∧
        0 < refinedNormMoment .D C j (minDelsarteTuple C j i)).Nonempty) :
    (tensorWeight (delsarteAnticodes Fq dims) C j : ℝ) ≤
      (Finset.univ.filter fun i : Fin r ↦
        minDelsarteTuple C j i < fullTuple dims ∧
          0 < refinedNormMoment .D C j (minDelsarteTuple C j i)).inf' hS fun i ↦
        ((totalDim dims / dims i : ℕ) : ℝ) * Real.logb (Fintype.card Fq : ℝ)
          ((refinedNormMoment .D C j (minDelsarteTuple C j i + unitTuple i) : ℝ) /
            (refinedNormMoment .D C j (minDelsarteTuple C j i) : ℝ) *
              ((Fintype.card Fq : ℝ) - 1) + 1) -
          ((totalDim dims / dims i : ℕ) : ℝ) :=
  Finset.le_inf' _ _ fun _ hi ↦ delsarteWeight_le_logb_refinedNormMoment hdims C hj
    (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2

/-- Refined Ravagnani $\log_q$ upper bound at a single slot $i \in \delta_1$ (`cor:boundR`,
guarded by $b_{\mathfrak{c}^{(j, i)}}^{(\mathrm{R}, j)}(\mathcal{C}) > 0$). -/
theorem ravagnaniWeight_le_logb_refinedNormMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) {i : Fin r} (hlt : minRavagnaniTuple C j i < fullTuple dims)
    (hpos : 0 < refinedNormMoment .R C j (minRavagnaniTuple C j i)) :
    (ravagnaniWeight C j : ℝ) ≤
      (ravagnaniStep dims : ℝ) * Real.logb (Fintype.card Fq : ℝ)
        ((refinedNormMoment .R C j (minRavagnaniTuple C j i + unitTuple i) : ℝ) /
          (refinedNormMoment .R C j (minRavagnaniTuple C j i) : ℝ) *
            ((Fintype.card Fq : ℝ) - 1) + 1) -
        (ravagnaniStep dims : ℝ) := by
  have hp := minTupleAt_props (Or.inr rfl) C j i hlt
  have hi := ((mem_nLatAt_iff (Or.inr rfl)).mp (Finset.mem_filter.mp hp.1).1).2.1
  have hdiv : totalDim dims / dims i = ravagnaniStep dims := by
    rw [← mem_firstDeltaSet_iff.mp hi, ← ravagnaniStep_def]
  simpa [minTupleAt, RefinedKind.toAnticodeKind_R, anticodeFamily_R, ← ravagnaniWeight_def,
    hdiv] using weight_le_logb_of_minTuple hdims (Or.inr rfl) C hj i hlt hpos

/-- Whenever $t_j^{\mathrm{R}}(\mathcal{C}) < n$, at least one slot $i \in \delta_1$ satisfies
$\mathfrak{c}^{(j, i)} < \mathfrak{n}$ and $b_{\mathfrak{c}^{(j, i)}}^{(\mathrm{R}, j)}
(\mathcal{C}) > 0$. -/
theorem nonempty_minRavagnaniTuple_filter {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hlt : ravagnaniWeight C j < totalDim dims)
    [DecidablePred fun i : Fin r ↦
      minRavagnaniTuple C j i < fullTuple dims ∧
        0 < refinedNormMoment .R C j (minRavagnaniTuple C j i)] :
    ((firstDeltaSet dims).filter fun i : Fin r ↦
      minRavagnaniTuple C j i < fullTuple dims ∧
        0 < refinedNormMoment .R C j (minRavagnaniTuple C j i)).Nonempty := by
  obtain ⟨i, hiδ, hi⟩ := exists_minTupleAt_pos hdims (Or.inr rfl) C
    (by simpa [RefinedKind.toAnticodeKind_R, anticodeFamily_R, ← ravagnaniWeight_def] using hlt)
  exact ⟨i, Finset.mem_filter.mpr ⟨hiδ, hi⟩⟩

/-- Refined Ravagnani $\log_q$ minimum bound over $\delta_1$ (`cor:boundR`). -/
theorem ravagnaniWeight_le_inf_logb_refinedNormMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j)
    [DecidablePred fun i : Fin r ↦
      minRavagnaniTuple C j i < fullTuple dims ∧
        0 < refinedNormMoment .R C j (minRavagnaniTuple C j i)]
    (hS : ((firstDeltaSet dims).filter fun i : Fin r ↦
      minRavagnaniTuple C j i < fullTuple dims ∧
        0 < refinedNormMoment .R C j (minRavagnaniTuple C j i)).Nonempty) :
    (ravagnaniWeight C j : ℝ) ≤
      ((firstDeltaSet dims).filter fun i : Fin r ↦
        minRavagnaniTuple C j i < fullTuple dims ∧
          0 < refinedNormMoment .R C j (minRavagnaniTuple C j i)).inf' hS fun i ↦
        (ravagnaniStep dims : ℝ) * Real.logb (Fintype.card Fq : ℝ)
          ((refinedNormMoment .R C j (minRavagnaniTuple C j i + unitTuple i) : ℝ) /
            (refinedNormMoment .R C j (minRavagnaniTuple C j i) : ℝ) *
              ((Fintype.card Fq : ℝ) - 1) + 1) -
          (ravagnaniStep dims : ℝ) :=
  Finset.le_inf' _ _ fun _ hi ↦ ravagnaniWeight_le_logb_refinedNormMoment hdims C hj
    (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2

/-- Single-slot reduction (`Remark L1885`): when $|\delta_1| = 1$ and $t_j^{\mathrm{R}}(\mathcal{C})
< n$, `cor:boundR` reduces at $i_0 = 0$ directly to `thm:boundR`. -/
theorem cor_boundR_reduces_to_thm_boundR_of_card_firstDeltaSet_eq_one {Fq : Type*} [Field Fq]
    [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (hδ1 : (firstDeltaSet dims).card = 1) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) (hlt : ravagnaniWeight C j < totalDim dims) :
    let i₀ : Fin r := ⟨0, lt_of_lt_of_le (by decide) (isTensorDims_iff.mp hdims).1⟩
    let c := minRavagnaniTuple C j i₀
    firstDeltaSet dims = {i₀} ∧ c < fullTuple dims ∧ 0 < refinedNormMoment .R C j c ∧
      refinedNormMoment .R C j c = normBinomMoment .R C j 0 ∧
      refinedNormMoment .R C j (c + unitTuple i₀) =
        normBinomMoment .R C j (ravagnaniStep dims : ℤ) ∧
      refinedNormMoment .R C j (c + unitTuple i₀) / refinedNormMoment .R C j c =
        normBinomMoment .R C j (ravagnaniStep dims : ℤ) / normBinomMoment .R C j 0 := by
  have hr := hr0_of_dims hdims; let i₀ : Fin r := ⟨0, hr⟩
  have hi₀ : i₀ ∈ firstDeltaSet dims := mem_firstDeltaSet_iff.mpr (firstDim_of_pos dims hr)
  have hset : firstDeltaSet dims = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hi₀, fun x hx ↦ Finset.card_le_one.mp hδ1.le x hx i₀ hi₀⟩
  have hm_pos := step_pos hdims
  obtain ⟨ht_eq, hd₀1, hd₀_lt⟩ := ravagnaniWeight_div_bounds hdims C hj hlt
  have hdim₀ : dims i₀ = firstDim dims := (firstDim_of_pos dims hr).symm
  have hdiv₀ : totalDim dims / dims i₀ = ravagnaniStep dims := by rw [hdim₀, ← ravagnaniStep_def]
  have ha_prod : tupleProd (ravagnaniTupleAt dims i₀
      ((ravagnaniWeight C j / ravagnaniStep dims : ℕ) : ℤ)) = (ravagnaniWeight C j : ℤ) := by
    rw [tupleProd_ravagnaniTupleAt_eq_mul hdims hi₀]; exact_mod_cast (mul_comm _ _).trans ht_eq
  obtain ⟨hc_eq, hc_lt⟩ := minTupleAt_ravagnani_slot hdims (Or.inr rfl) C hi₀ hd₀1
    (hdim₀ ▸ hd₀_lt) (by simpa [RefinedKind.toAnticodeKind_R, anticodeFamily_R,
      ← ravagnaniWeight_def] using ha_prod.ge) fun d' _ _ hle ↦ by
    rw [hdiv₀, RefinedKind.toAnticodeKind_R, anticodeFamily_R, ← ravagnaniWeight_def,
      ← ht_eq, mul_comm] at hle
    exact Nat.le_of_mul_le_mul_left (Int.ofNat_le.mp (by exact_mod_cast hle)) hm_pos
  change minRavagnaniTuple C j i₀ = _ at hc_eq; change minRavagnaniTuple C j i₀ < _ at hc_lt
  have hsingle : ∀ {d : ℕ}, ravagnaniWeight C j / ravagnaniStep dims ≤ d → d ≤ firstDim dims →
      refinedNormMoment .R C j (ravagnaniTupleAt dims i₀ (d : ℤ)) = normBinomMoment .R C j
        (((d - ravagnaniWeight C j / ravagnaniStep dims) * ravagnaniStep dims : ℕ) : ℤ) :=
    fun {d} hdd hdn ↦ by
      have hd1 := hd₀1.trans hdd
      have hmem := (ravagnaniTupleAt_mem hdims (Or.inr rfl) hi₀ hd1 (hdim₀ ▸ hdn)).2
      have hpred := refinedZetaPred_ravagnaniTupleAt hdims (Or.inr rfl) hi₀ (d : ℤ)
      have hle_d : ravagnaniWeight C j ≤ d * ravagnaniStep dims :=
        ht_eq ▸ Nat.mul_le_mul_right _ hdd
      have hprod_ge : (ravagnaniWeight C j : ℤ) ≤ tupleProd (ravagnaniTupleAt dims i₀ (d : ℤ)) := by
        rw [tupleProd_ravagnaniTupleAt_eq_mul hdims hi₀]
        exact_mod_cast (by rw [mul_comm]; exact hle_d :
          ravagnaniWeight C j ≤ ravagnaniStep dims * d)
      have hsum := sum_refinedBinomMoment_ravagnaniTupleAt hdims C j hd1 hdn hle_d
      rw [hδ1, Nat.cast_one, one_mul, hset, Finset.sum_singleton, ← ht_eq, ← Nat.sub_mul] at hsum
      have hq_ne := (qBinom_rat_pos (one_lt_card_rat Fq) (n := firstDim dims) hdn).ne'
      rw [← refinedNormMoment_of_mem_nLat hdims .R C j hmem hpred.1 hpred.2
          (by simpa [RefinedKind.toAnticodeKind_R, anticodeFamily_R,
            ← ravagnaniWeight_def] using hprod_ge),
        prod_qBinom_ravagnaniTupleAt, hdim₀, hsum, mul_div_cancel_right₀ _ hq_ne]
  have heq₀ : refinedNormMoment .R C j (minRavagnaniTuple C j i₀) = normBinomMoment .R C j 0 := by
    rw [hc_eq, hsingle le_rfl hd₀_lt.le, Nat.sub_self, zero_mul, Nat.cast_zero]
  have heq₁ : refinedNormMoment .R C j (minRavagnaniTuple C j i₀ + unitTuple i₀) =
      normBinomMoment .R C j (ravagnaniStep dims : ℤ) := by
    have hc1 : minRavagnaniTuple C j i₀ + unitTuple i₀ =
        ravagnaniTupleAt dims i₀ ((ravagnaniWeight C j / ravagnaniStep dims + 1 : ℕ) : ℤ) := by
      rw [hc_eq]; funext ℓ; rcases eq_or_ne ℓ i₀ with rfl | hℓ
      · simp [ravagnaniTupleAt_self, unitTuple_self]
      · simp [ravagnaniTupleAt_of_ne dims hℓ, unitTuple_of_ne hℓ]
    rw [hc1, hsingle (Nat.le_add_right _ 1) hd₀_lt, Nat.add_sub_cancel_left, one_mul]
  exact ⟨hset, hc_lt, heq₀ ▸ normBinomMoment_ravagnani_zero_pos hdims C hlt, heq₀, heq₁, by
    rw [heq₀, heq₁]⟩

private lemma isTensorDims_three {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    IsTensorDims ![a, b, c] := by
  rw [isTensorDims_iff, firstDim_of_pos _ (by decide), lastDim_of_pos _ (by decide)]
  exact ⟨by decide, ha, fun i ↦ by fin_cases i <;> simp [hab, hab.trans hbc],
    fun i ↦ by fin_cases i <;> simp [hbc, hab.trans hbc]⟩

/-- Zero-denominator counterexample (`L1840`, `L1881`): on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^2
\otimes \mathbb{F}_2^3$ with $\mathcal{C} = \mathbb{F}_2 \langle e_0 \rangle \otimes
\mathbb{F}_2^2 \otimes \mathbb{F}_2^3$ ($k = 6$), $j = 4$, and active slot $i = 1$,
$\mathfrak{c}^{(4, 1)} = (2, 1, 3) < (2, 2, 3)$ yet
$b_{(2, 1, 3)}^{(\mathrm{R}, 4)}(\mathcal{C}) = b_{(2, 1, 3)}^{(\mathrm{D}, 4)}(\mathcal{C}) = 0$,
making the unguarded `logb` bound $-6 < 6 = t_4^{\mathrm{R}}(\mathcal{C})$. -/
theorem counterexample_thm_boundD_cor_boundR_zero_denom :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let C : TensorCode (ZMod 2) dims := slotAnticode 0 (Submodule.span (ZMod 2) {![1, 0]})
    IsTensorDims dims ∧ 1 ≤ Module.finrank (ZMod 2) ↥C ∧ 4 ≤ Module.finrank (ZMod 2) ↥C ∧
      Module.finrank (ZMod 2) ↥C = 6 ∧ ravagnaniWeight C 4 = 6 ∧
      tensorWeight (delsarteAnticodes (ZMod 2) dims) C 4 = 6 ∧
      minRavagnaniTuple C 4 1 = ![2, 1, 3] ∧ minDelsarteTuple C 4 1 = ![2, 1, 3] ∧
      minRavagnaniTuple C 4 1 < fullTuple dims ∧ minDelsarteTuple C 4 1 < fullTuple dims ∧
      refinedNormMoment .R C 4 (minRavagnaniTuple C 4 1) = 0 ∧
      refinedNormMoment .D C 4 (minDelsarteTuple C 4 1) = 0 ∧
      ((totalDim dims / dims 1 : ℕ) : ℝ) * Real.logb (Fintype.card (ZMod 2) : ℝ)
        ((refinedNormMoment .R C 4 (minRavagnaniTuple C 4 1 + unitTuple 1) : ℝ) /
          (refinedNormMoment .R C 4 (minRavagnaniTuple C 4 1) : ℝ) *
            ((Fintype.card (ZMod 2) : ℝ) - 1) + 1) -
        ((totalDim dims / dims 1 : ℕ) : ℝ) < (ravagnaniWeight C 4 : ℝ) := by
  classical
  let dims : Fin 3 → ℕ := ![2, 2, 3]
  let L : Submodule (ZMod 2) (Fin (dims 0) → ZMod 2) := Submodule.span (ZMod 2) {![1, 0]}
  let C : TensorCode (ZMod 2) dims := slotAnticode 0 L
  have hdims := isTensorDims_three (by decide : 2 ≤ 2) le_rfl (by decide : 2 ≤ 3)
  have htot : totalDim dims = 12 := by rw [totalDim_def]; decide
  have hm : ravagnaniStep dims = 6 := by
    rw [ravagnaniStep_def, htot, firstDim_of_pos _ (by decide)]; decide
  have hL : finrank (ZMod 2) ↥L = 1 :=
    finrank_span_singleton fun h ↦ by have h0 := congrFun h 0; revert h0; decide
  have hCdim : finrank (ZMod 2) ↥C = 6 := by
    rw [finrank_slotAnticode (dims_pos hdims) 0 L, show totalDim dims / dims 0 = 6 by
      rw [htot]; decide, hL]
  have hwt_slot : ∀ (S : TensorCode (ZMod 2) dims) (s : ℕ), 1 ≤ s → s ≤ 6 →
      S ∈ ravagnaniAnticodes (ZMod 2) dims → finrank (ZMod 2) ↥S = 6 → ravagnaniWeight S s = 6 :=
    fun S s hs1 hs6 hSR hSdim ↦ le_antisymm (hSdim ▸ (ravagnaniWeight_def S s).symm ▸
      tensorWeight_le_of_mem hSR (by rw [inf_idem, hSdim]; exact hs6))
      (hm ▸ step_le_ravagnaniWeight hdims S hs1 (hSdim ▸ hs6))
  have hwtR : ravagnaniWeight C 4 = 6 := hwt_slot C 4 (by decide) (by decide)
    (mem_ravagnaniAnticodes_iff.mpr ⟨0, by rw [firstDim_of_pos _ (by decide)]; rfl, L, rfl⟩) hCdim
  have hfam_eq : delsarteAnticodes (ZMod 2) dims = ravagnaniAnticodes (ZMod 2) dims := by
    ext B; rw [mem_delsarteAnticodes_iff, mem_ravagnaniAnticodes_iff]; constructor
    · rintro ⟨p, hp, i, hip, W, rfl⟩
      have hp2 : p = 2 := by fin_cases p <;> simp_all [dims, lastDim_of_pos]
      subst hp2; exact ⟨i, by fin_cases i <;>
        [simp [dims, firstDim_of_pos]; simp [dims, firstDim_of_pos]; exact absurd rfl hip], W, rfl⟩
    · rintro ⟨i, hi, W, rfl⟩; exact ⟨2, by simp [dims, lastDim_of_pos], i,
        fun h ↦ by subst h; simp [dims, firstDim_of_pos] at hi, W, rfl⟩
  have hwtD : tensorWeight (delsarteAnticodes (ZMod 2) dims) C 4 = 6 := by
    rw [hfam_eq, ← ravagnaniWeight_def, hwtR]
  have hdual_s1 : ravagnaniWeight (dualCode C) 1 = 6 :=
    hwt_slot (dualCode C) 1 le_rfl (by decide) (by
      rw [show C = slotAnticode 0 L from rfl, dualCode_slotAnticode]
      exact mem_ravagnaniAnticodes_iff.mpr ⟨0, by rw [firstDim_of_pos _ (by decide)]; rfl, _, rfl⟩)
      (by rw [finrank_dualCode, htot, hCdim])
  let a₀ : ZTuple 3 := ravagnaniTupleAt dims 1 ((1 : ℕ) : ℤ)
  have ha₀_213 : a₀ = ![2, 1, 3] := by
    funext s; fin_cases s <;> [exact ravagnaniTupleAt_of_ne dims (by decide) 1;
      exact ravagnaniTupleAt_self dims 1 1; exact ravagnaniTupleAt_of_ne dims (by decide) 1]
  have ha₀_prod : tupleProd a₀ = 6 := by
    rw [tupleProd_ravagnaniTupleAt hdims 1, show totalDim dims / dims 1 = 6 by rw [htot]; decide]
    decide
  have hboth : ∀ P : RefinedKind, P = .D ∨ P = .R →
      minTupleAt (ZMod 2) P C 4 1 = a₀ ∧ minTupleAt (ZMod 2) P C 4 1 < fullTuple dims ∧
        refinedNormMoment P C 4 (minTupleAt (ZMod 2) P C 4 1) = 0 := fun P hP ↦ by
    have hi : activeSlot dims P (1 : Fin 3) := by
      rcases hP with rfl | rfl
      · exact Or.inl (by decide)
      · rw [activeSlot, mem_firstDeltaSet_iff, firstDim_of_pos _ (by decide)]; rfl
    have hwtP : tensorWeight (anticodeFamily (ZMod 2) dims P.toAnticodeKind) C 4 = 6 := by
      rcases hP with rfl | rfl
      · rw [RefinedKind.toAnticodeKind_D, anticodeFamily_D]; exact hwtD
      · rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R, ← ravagnaniWeight_def]; exact hwtR
    have hdualP : dualTensorWeight (anticodeFamily (ZMod 2) dims P.toAnticodeKind)
        (dualCode C) 1 = 6 := by
      rcases hP with rfl | rfl
      · rw [RefinedKind.toAnticodeKind_D, anticodeFamily_D, dualTensorWeight_delsarte_eq,
          hfam_eq, ← ravagnaniWeight_def]; exact hdual_s1
      · rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R, dualTensorWeight_ravagnani_eq]
        exact hdual_s1
    obtain ⟨hmin, hlt⟩ := minTupleAt_ravagnani_slot hdims hP C hi le_rfl (by decide)
      (by rw [hwtP]; exact ha₀_prod.ge) fun d' hd' _ _ ↦ hd'
    have hbm0 : refinedBinomMoment P C 4 a₀ = 0 := by
      rw [show a₀ = ravagnaniTupleAt dims 1 ((1 : ℕ) : ℤ) from rfl,
        refinedBinomMoment_ravagnaniTupleAt_eq_sum hdims P C 4 le_rfl
          (ravagnaniTupleAt_mem hdims hP hi le_rfl (by decide)).2]
      exact Finset.sum_eq_zero fun W hW ↦ by
        have hinf : finrank (ZMod 2) ↥(C ⊓ slotAnticode 1 W) = 3 := by
          rw [show C = slotAnticode 0 L from rfl, slotAnticode_def, slotAnticode_def,
            closureSubspace_inf, finrank_closureSubspace, Fin.prod_univ_three, dite_eq_left rfl,
            dite_eq_right (by decide), inf_top_eq, slotTuple_map_self _ rfl,
            dite_eq_right (by decide), dite_eq_left rfl, top_inf_eq, slotTuple_map_self _ rfl,
            dite_eq_right (by decide), dite_eq_right (by decide), inf_idem, finrank_top,
            finrank_fin_fun, hL, (Finset.mem_filter.mp hW).2]; decide
        rw [binomMomentAt_apply, hinf, qBinom_eq_zero_of_lt _ (by decide)]
    have hpred := refinedZetaPred_ravagnaniTupleAt hdims hP hi ((1 : ℕ) : ℤ)
    refine ⟨hmin, hlt, ?_⟩
    rw [hmin, refinedNormMoment_of_le_of_mem P C 4 hpred.1 (by rw [hwtP]; exact ha₀_prod.ge)
      (by rw [hdualP, htot]; exact ha₀_prod ▸ by decide)
      (ravagnaniTupleAt_mem hdims hP hi le_rfl (by decide)).2 hpred.2, hbm0, zero_div]
  obtain ⟨hminR, hltR, hnmR0⟩ := hboth .R (Or.inr rfl)
  obtain ⟨hminD, hltD, hnmD0⟩ := hboth .D (Or.inl rfl)
  refine ⟨hdims, by rw [hCdim]; decide, by rw [hCdim]; decide, hCdim, hwtR, hwtD,
    hminR.trans ha₀_213, hminD.trans ha₀_213, hltR, hltD, hnmR0, hnmD0, ?_⟩
  rw [show minRavagnaniTuple C 4 1 = minTupleAt (ZMod 2) .R C 4 1 from rfl, hnmR0,
    Rat.cast_zero, div_zero, zero_mul, zero_add, Real.logb_one, mul_zero, zero_sub,
    show totalDim dims / dims 1 = 6 by rw [htot]; decide, hwtR]; norm_num

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma dual_rank2_three_tensor_witness (dims : Fin 3 → ℕ) (hdims : IsTensorDims dims)
    (hfirst : firstDim dims = 2) :
    ∃ C : TensorCode (ZMod 2) dims,
      finrank (ZMod 2) ↥C = totalDim dims - 1 ∧ ravagnaniWeight C 1 = ravagnaniStep dims ∧
      ravagnaniWeight (dualCode C) 1 = totalDim dims ∧
      IsJTBMD (ravagnaniAnticodes (ZMod 2) dims) C 1 ∧ IsJTMRD C 1 ∧
      0 < normBinomMoment .R C 1 0 ∧
      ∀ i ∈ firstDeltaSet dims, minRavagnaniTuple C 1 i < fullTuple dims ∧
        0 < refinedNormMoment .R C 1 (minRavagnaniTuple C 1 i) := by
  have h2 : ∀ ℓ : Fin 3, 2 ≤ dims ℓ := fun ℓ ↦
    (isTensorDims_iff.mp hdims).2.1.trans ((isTensorDims_iff.mp hdims).2.2.1 ℓ)
  let idx0 (ℓ : Fin 3) : Fin (dims ℓ) := ⟨0, by have := h2 ℓ; omega⟩
  let idx1 (ℓ : Fin 3) : Fin (dims ℓ) := ⟨1, by have := h2 ℓ; omega⟩
  have h01 : ∀ ℓ : Fin 3, idx0 ℓ ≠ idx1 ℓ := fun ℓ h ↦ by
    have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
  let t₀ : TensorSpace (ZMod 2) dims := ⨂ₜ[ZMod 2] ℓ : Fin 3, Pi.single (idx0 ℓ) (1 : ZMod 2)
  let t₁ : TensorSpace (ZMod 2) dims := ⨂ₜ[ZMod 2] ℓ : Fin 3, Pi.single (idx1 ℓ) (1 : ZMod 2)
  let v₀ := t₀ + t₁; let C : TensorCode (ZMod 2) dims := dualCode (Submodule.span (ZMod 2) {v₀})
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by
    have hd : tensorDot (ZMod 2) dims t₀ v₀ = 1 := by
      dsimp only [v₀]; rw [map_add, (tensorDot_tprod_single _ dims idx0 _).trans
        (Finset.prod_eq_one fun ℓ _ ↦ by simp), (tensorDot_tprod_single _ dims idx0 _).trans
        (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3))
          (Pi.single_eq_of_ne (h01 0) (1 : ZMod 2))), add_zero]
    rw [h0, map_zero] at hd; exact one_ne_zero hd.symm
  have hCdim : finrank (ZMod 2) ↥C = totalDim dims - 1 := by
    rw [finrank_dualCode, finrank_span_singleton hv₀]
  have hdualC : dualCode C = Submodule.span (ZMod 2) {v₀} := dualCode_dualCode _
  have hv₀_not_slot : ∀ (i : Fin 3) (W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2)),
      finrank (ZMod 2) ↥W ≤ 1 → v₀ ∉ slotAnticode i W := fun i W hW1 hvmem ↦ by
    have hy0 : ∀ y : Fin (dims i) → ZMod 2, (∀ w ∈ W, w ⬝ᵥ y = 0) →
        y (idx0 i) = 0 ∧ y (idx1 i) = 0 := fun y hy ↦ by
      obtain ⟨ℓ₁, hℓ₁⟩ : ∃ ℓ₁ : Fin 3, ℓ₁ ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
      let upd (idx : ∀ ℓ : Fin 3, Fin (dims ℓ)) (ℓ : Fin 3) : Fin (dims ℓ) → ZMod 2 :=
        if h : ℓ = i then h ▸ y else Pi.single (idx ℓ) 1
      have hdot (idx) : tensorDot (ZMod 2) dims v₀ (⨂ₜ[ZMod 2] ℓ, upd idx ℓ) = 0 := by
        rw [tensorDot_symm]; refine mem_dualCode_iff.mp
          ((dualCode_dualCode (slotAnticode i W)).symm ▸ hvmem) _ ?_
        rw [dualCode_slotAnticode i W, slotAnticode_def]
        refine tprod_mem_closureSubspace fun ℓ ↦ ?_
        rcases eq_or_ne ℓ i with rfl | hℓ
        · simpa [upd, slotTuple_map_self] using hy
        · simp [hℓ]
      have hpair (a b : ∀ ℓ, Fin (dims ℓ)) (hab : a ℓ₁ ≠ b ℓ₁) : tensorDot (ZMod 2) dims
          (⨂ₜ[ZMod 2] ℓ, Pi.single (a ℓ) 1) (⨂ₜ[ZMod 2] ℓ, upd b ℓ) = 0 :=
        (tensorDot_tprod_single _ dims a _).trans (Finset.prod_eq_zero (Finset.mem_univ ℓ₁)
          (by dsimp only [upd]; rw [dite_eq_right hℓ₁]; exact Pi.single_eq_of_ne hab _))
      have hself (a : ∀ ℓ, Fin (dims ℓ)) : tensorDot (ZMod 2) dims
          (⨂ₜ[ZMod 2] ℓ, Pi.single (a ℓ) 1) (⨂ₜ[ZMod 2] ℓ, upd a ℓ) = y (a i) := by
        rw [tensorDot_tprod_single, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          show upd a i = y by dsimp only [upd]; rw [dite_eq_left rfl], Finset.prod_eq_one
            fun ℓ hℓ ↦ by dsimp only [upd]; rw [dite_eq_right (Finset.ne_of_mem_erase hℓ)]; simp,
          mul_one]
      have h0 := hdot idx0; have h1 := hdot idx1
      dsimp only [v₀] at h0 h1; rw [map_add, LinearMap.add_apply] at h0 h1
      rw [hself idx0, hpair idx1 idx0 (h01 ℓ₁).symm, add_zero] at h0
      rw [hpair idx0 idx1 (h01 ℓ₁), hself idx1, zero_add] at h1; exact ⟨h0, h1⟩
    rcases Nat.eq_zero_or_pos (finrank (ZMod 2) ↥W) with hW0 | hWp
    · rw [Submodule.finrank_eq_zero.mp hW0, slotAnticode_bot_eq] at hvmem; exact hv₀ hvmem
    · obtain ⟨w₀, hw₀⟩ := finrank_eq_one_iff'.mp (by omega : finrank (ZMod 2) ↥W = 1)
      have hmem : ∀ w ∈ W, ∃ c : ZMod 2, c • w₀.1 = w := fun w hw ↦
        (hw₀.2 ⟨w, hw⟩).imp fun c hc ↦ congrArg Subtype.val hc
      have hZ2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      have hdot : ∀ y : Fin (dims i) → ZMod 2, w₀.1 ⬝ᵥ y = 0 →
          y (idx0 i) = 0 ∧ y (idx1 i) = 0 := fun y hy ↦ hy0 y fun w hw ↦ by
        obtain ⟨c, rfl⟩ := hmem w hw; simp [hy]
      by_cases h0 : w₀.1 (idx0 i) = 0
      · have := (hdot (Pi.single (idx0 i) 1) (by rw [dotProduct_single_one, h0])).1; simp at this
      · by_cases h1 : w₀.1 (idx1 i) = 0
        · have := (hdot (Pi.single (idx1 i) 1) (by rw [dotProduct_single_one, h1])).2; simp at this
        · have := (hdot (Pi.single (idx0 i) 1 + Pi.single (idx1 i) 1) (by
            rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one, hZ2 _ h0, hZ2 _ h1]
            decide)).1
          simp [Pi.single_eq_of_ne (h01 i)] at this
  have htot_eq := firstDim_mul_step hdims; rw [hfirst] at htot_eq
  have hdual_wt : ravagnaniWeight (dualCode C) 1 = totalDim dims := by
    refine le_antisymm (ravagnaniWeight_le_totalDim_of_le_finrank hdims (dualCode C)
      (by rw [hdualC, finrank_span_singleton hv₀])) ?_
    by_contra! hlt
    obtain ⟨B, hBR, hjB, hBdim⟩ := exists_witness_of_tensorWeight_lt (by
      simpa [ravagnaniWeight_def] using hlt)
    rw [← ravagnaniWeight_def] at hBdim; obtain ⟨i, hi, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hBR
    have hdiv : totalDim dims / dims i = ravagnaniStep dims := by rw [hi, ← ravagnaniStep_def]
    have hW_lt : finrank (ZMod 2) ↥W < 2 := by
      rw [finrank_slotAnticode (dims_pos hdims) i W, hdiv] at hBdim
      exact Nat.lt_of_mul_lt_mul_left ((hBdim.symm ▸ hlt).trans_eq (by rw [← htot_eq, mul_comm]))
    have h1 : finrank (ZMod 2) ↥(dualCode C ⊓ slotAnticode i W) ≤ 1 :=
      (finrank_mono inf_le_left).trans_eq (hdualC ▸ finrank_span_singleton hv₀)
    have heq := Submodule.eq_of_le_of_finrank_eq (inf_le_left : dualCode C ⊓ slotAnticode i W ≤
      dualCode C) ((le_antisymm h1 hjB).trans (hdualC ▸ finrank_span_singleton hv₀).symm)
    exact hv₀_not_slot i W (by omega)
      ((hdualC ▸ heq.symm.trans_le inf_le_right) (Submodule.subset_span (Set.mem_singleton v₀)))
  have hwitness_at : ∀ i ∈ firstDeltaSet dims,
      ∃ W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2), finrank (ZMod 2) ↥W = 1 ∧
        1 ≤ finrank (ZMod 2) ↥(C ⊓ slotAnticode i W) := fun i _ ↦ by
    let w : TensorSpace (ZMod 2) dims := ⨂ₜ[ZMod 2] ℓ : Fin 3,
      if ℓ = i then Pi.single (idx0 ℓ) (1 : ZMod 2) else Pi.single (idx1 ℓ) (1 : ZMod 2)
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hd : tensorDot (ZMod 2) dims w w = 1 := by
        dsimp only [w]; rw [tensorDot_tprod]; exact Finset.prod_eq_one fun ℓ _ ↦ by
          by_cases h : ℓ = i <;> [rw [ite_eq_left h]; rw [ite_eq_right h]] <;>
            rw [dotProduct_single_one, Pi.single_eq_same]
      rw [h0, map_zero] at hd; exact one_ne_zero hd.symm
    obtain ⟨ℓ₁, hℓ₁⟩ : ∃ ℓ₁ : Fin 3, ℓ₁ ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
    have hw_C : w ∈ C := by
      rw [show C = dualCode (Submodule.span (ZMod 2) {v₀}) from rfl, mem_dualCode_iff]
      rintro y hy; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hd0 : tensorDot (ZMod 2) dims t₀ w = 0 := (tensorDot_tprod_single _ dims idx0 _).trans
        (Finset.prod_eq_zero (Finset.mem_univ ℓ₁)
          (by rw [ite_eq_right hℓ₁]; exact Pi.single_eq_of_ne (h01 ℓ₁) _))
      have hd1 : tensorDot (ZMod 2) dims t₁ w = 0 := (tensorDot_tprod_single _ dims idx1 _).trans
        (Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [ite_eq_left rfl]; exact Pi.single_eq_of_ne (h01 i).symm _))
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, show v₀ = t₀ + t₁ from rfl, map_add,
        LinearMap.add_apply, hd0, hd1, add_zero, mul_zero]
    let W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2) :=
      Submodule.span (ZMod 2) {Pi.single (idx0 i) (1 : ZMod 2)}
    have hW1 : finrank (ZMod 2) ↥W = 1 :=
      finrank_span_singleton fun h ↦ by have := congrFun h (idx0 i); simp at this
    have hw_slot : w ∈ slotAnticode i W := by
      rw [slotAnticode_def]; refine tprod_mem_closureSubspace fun ℓ ↦ ?_
      rcases eq_or_ne ℓ i with rfl | hℓ
      · rw [dite_eq_left rfl, slotTuple_map_self _ rfl, ite_eq_left rfl]
        exact Submodule.subset_span (Set.mem_singleton _)
      · rw [dite_eq_right hℓ]; exact trivial
    exact ⟨W, hW1, Nat.pos_of_ne_zero fun h0 ↦ hw_ne ((Submodule.mem_bot (ZMod 2)).mp
      (Submodule.finrank_eq_zero.mp h0 ▸ Submodule.mem_inf.mpr ⟨hw_C, hw_slot⟩))⟩
  have hwt_C : ravagnaniWeight C 1 = ravagnaniStep dims := by
    have hr := hr0_of_dims hdims
    obtain ⟨W, hW1, hjW⟩ :=
      hwitness_at ⟨0, hr⟩ (mem_firstDeltaSet_iff.mpr (firstDim_of_pos dims hr))
    have hle := (ravagnaniWeight_def C 1).symm ▸ tensorWeight_le_of_mem
      (mem_ravagnaniAnticodes_iff.mpr ⟨⟨0, hr⟩, (firstDim_of_pos dims hr).symm, W, rfl⟩) hjW
    rw [finrank_slotAnticode (dims_pos hdims) ⟨0, hr⟩ W, hW1, mul_one,
      ← firstDim_of_pos dims hr, ← ravagnaniStep_def] at hle
    exact le_antisymm hle (step_le_ravagnaniWeight hdims C le_rfl
      (by rw [hCdim, ← htot_eq]; have := step_pos hdims; omega))
  have hm_pos := step_pos hdims
  have htbmd : IsJTBMD (ravagnaniAnticodes (ZMod 2) dims) C 1 := by
    rw [isJTBMD_iff, dualTensorWeight_ravagnani_eq, ← ravagnaniWeight_def, hwt_C, hdual_wt]; omega
  refine ⟨C, hCdim, hwt_C, hdual_wt, htbmd, htbmd.isJTMRD hdims le_rfl (Or.inl (by omega)),
    normBinomMoment_ravagnani_zero_pos hdims C (by omega), fun i hi ↦ ?_⟩
  obtain ⟨W, hW1, hjW⟩ := hwitness_at i hi
  have hW_lt : finrank (ZMod 2) ↥W < dims i := by
    rw [hW1, ← mem_firstDeltaSet_iff.mp hi, hfirst]; decide
  have ha₀_prod : tupleProd (ravagnaniTupleAt dims i (finrank (ZMod 2) ↥W : ℤ)) =
      (ravagnaniWeight C 1 : ℤ) := by
    rw [tupleProd_ravagnaniTupleAt_eq_mul hdims hi, hW1, hwt_C]; push_cast; ring
  obtain ⟨hc_eq, hc_lt⟩ := minTupleAt_ravagnani_slot hdims (Or.inr rfl) C hi (by rw [hW1]) hW_lt
    (by simpa [RefinedKind.toAnticodeKind_R, anticodeFamily_R, ← ravagnaniWeight_def] using
      ha₀_prod.ge) fun d' hd' _ _ ↦ by omega
  change minRavagnaniTuple C 1 i = _ at hc_eq
  exact ⟨hc_lt, hc_eq ▸ refinedNormMoment_pos_of_witness hdims (Or.inr rfl) C W hi
    (by rw [hW1]) hW_lt (RefinedKind.toAnticodeKind_R ▸ anticodeFamily_R (ZMod 2) dims ▸
      mem_ravagnaniAnticodes_iff.mpr ⟨i, (mem_firstDeltaSet_iff.mp hi).symm, W, rfl⟩) hjW
    (by simpa [RefinedKind.toAnticodeKind_R, anticodeFamily_R, ← ravagnaniWeight_def] using
      ha₀_prod.ge)⟩

/-- Joint intended-domain non-vacuity witness on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^2 \otimes
\mathbb{F}_2^2$ ($|\delta_1| = 3 > 1$): $1$-TBMD, $1$-TMRD, $t_1^{\mathrm{R}} = 4 < 8$,
$b_0^{(\mathrm{R}, 1)} > 0$, and positive refined denominators at every slot. -/
theorem nonvacuity_three_tensor_code_222 :
    let dims : Fin 3 → ℕ := ![2, 2, 2]
    ∃ C : TensorCode (ZMod 2) dims, IsTensorDims dims ∧ 1 ≤ Module.finrank (ZMod 2) ↥C ∧
      Module.finrank (ZMod 2) ↥C = 7 ∧ Module.finrank (ZMod 2) ↥C < totalDim dims ∧
      (firstDeltaSet dims).card = 3 ∧ ravagnaniWeight C 1 = 4 ∧
      ravagnaniWeight C 1 < totalDim dims ∧ ravagnaniWeight (dualCode C) 1 = 8 ∧
      IsJTBMD (ravagnaniAnticodes (ZMod 2) dims) C 1 ∧ IsJTMRD C 1 ∧
      0 < normBinomMoment .R C 1 0 ∧
      (∀ i ∈ firstDeltaSet dims, minRavagnaniTuple C 1 i < fullTuple dims ∧
        0 < refinedNormMoment .R C 1 (minRavagnaniTuple C 1 i)) ∧
      ∃ i : Fin 3, minDelsarteTuple C 1 i < fullTuple dims ∧
        0 < refinedNormMoment .D C 1 (minDelsarteTuple C 1 i) := by
  let dims : Fin 3 → ℕ := ![2, 2, 2]
  have hdims := isTensorDims_three (by decide : 2 ≤ 2) le_rfl le_rfl
  have htot : totalDim dims = 8 := by rw [totalDim_def]; decide
  have hfirst : firstDim dims = 2 := by rw [firstDim_of_pos _ (by decide)]; decide
  have hm : ravagnaniStep dims = 4 := by rw [ravagnaniStep_def, htot, hfirst]
  have hδ1 : (firstDeltaSet dims).card = 3 := by
    rw [show firstDeltaSet dims = Finset.univ from by ext i; fin_cases i <;> simp [dims],
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨C, hCdim, hwtC, hwtDual, htbmd, htmrd, hnm0, href⟩ :=
    dual_rank2_three_tensor_witness dims hdims hfirst
  rw [htot] at hCdim hwtDual; rw [hm] at hwtC
  have hD_lt : tensorWeight (delsarteAnticodes (ZMod 2) dims) C 1 < totalDim dims :=
    (tensorWeight_D_le_R hdims C 1).trans_lt (by rw [← ravagnaniWeight_def, hwtC, htot]; decide)
  let _ := Classical.decPred fun i : Fin 3 ↦
    minDelsarteTuple C 1 i < fullTuple dims ∧ 0 < refinedNormMoment .D C 1 (minDelsarteTuple C 1 i)
  obtain ⟨iD, hiD⟩ := nonempty_minDelsarteTuple_filter hdims C hD_lt
  exact ⟨C, hdims, by rw [hCdim]; decide, hCdim, by rw [hCdim, htot]; decide, hδ1, hwtC,
    by rw [hwtC, htot]; decide, hwtDual, htbmd, htmrd, hnm0, href,
    ⟨iD, (Finset.mem_filter.mp hiD).2⟩⟩

/-- Joint intended-domain non-vacuity witness on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^3 \otimes
\mathbb{F}_2^3$ ($|\delta_1| = 1$): $1$-TBMD, $1$-TMRD, $t_1^{\mathrm{R}} = 9 < 18$,
$b_0^{(\mathrm{R}, 1)} > 0$, and positive refined denominator at $i_0 = 0$. -/
theorem nonvacuity_three_tensor_code_233 :
    let dims : Fin 3 → ℕ := ![2, 3, 3]
    ∃ C : TensorCode (ZMod 2) dims, IsTensorDims dims ∧ 1 ≤ Module.finrank (ZMod 2) ↥C ∧
      Module.finrank (ZMod 2) ↥C = 17 ∧ Module.finrank (ZMod 2) ↥C < totalDim dims ∧
      (firstDeltaSet dims).card = 1 ∧ ravagnaniWeight C 1 = 9 ∧
      ravagnaniWeight C 1 < totalDim dims ∧ ravagnaniWeight (dualCode C) 1 = 18 ∧
      IsJTBMD (ravagnaniAnticodes (ZMod 2) dims) C 1 ∧ IsJTMRD C 1 ∧
      0 < normBinomMoment .R C 1 0 ∧ minRavagnaniTuple C 1 0 < fullTuple dims ∧
      0 < refinedNormMoment .R C 1 (minRavagnaniTuple C 1 0) := by
  let dims : Fin 3 → ℕ := ![2, 3, 3]
  have hdims := isTensorDims_three (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) le_rfl
  have htot : totalDim dims = 18 := by rw [totalDim_def]; decide
  have hfirst : firstDim dims = 2 := by rw [firstDim_of_pos _ (by decide)]; decide
  have hm : ravagnaniStep dims = 9 := by rw [ravagnaniStep_def, htot, hfirst]
  have hδ1 : (firstDeltaSet dims).card = 1 := by
    rw [show firstDeltaSet dims = {0} from by ext i; fin_cases i <;> simp [dims],
      Finset.card_singleton]
  obtain ⟨C, hCdim, hwtC, hwtDual, htbmd, htmrd, hnm0, href⟩ :=
    dual_rank2_three_tensor_witness dims hdims hfirst
  rw [htot] at hCdim hwtDual; rw [hm] at hwtC
  have h0_mem : (0 : Fin 3) ∈ firstDeltaSet dims := mem_firstDeltaSet_iff.mpr (by rw [hfirst]; rfl)
  exact ⟨C, hdims, by rw [hCdim]; decide, hCdim, by rw [hCdim, htot]; decide, hδ1, hwtC,
    by rw [hwtC, htot]; decide, hwtDual, htbmd, htmrd, hnm0, (href 0 h0_mem).1, (href 0 h0_mem).2⟩

end Papers.arxiv_2212_06249
