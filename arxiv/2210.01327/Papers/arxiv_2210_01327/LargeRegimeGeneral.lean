/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v2),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import Papers.arxiv_2210_01327.BadColorEvents
public import Papers.arxiv_2210_01327.ExpansionSmall

import Papers.arxiv_2210_01327.Expansion
import Papers.arxiv_2210_01327.OutGraphProb
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Generalized Large Bad-Colour Regime for $G_{k,q}(n)$ ($k \ge 3$)

Formalizes the generalized large bad-colour regime for fixed $k \ge 3$ uniformly over
$n - 1 \le q < k n$ and $n - m_0(n, k) + 1 \le \ell' \le n - 2$ (equivalently
$1 \le m := q - \ell \le m_0(n, k) - 2$) from Deepak Bal, Alan Frieze, and Paweł Prałat,
*Rainbow spanning trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v2`), establishing
`directedOutCutCount`, `directedOutCutCount_def`, `directedOutCutCount_ge_k_add_one_whp`,
`large_regime_general_tendsto_zero`, and `not_mem_badColorEvent_large_general_whp`.

## Source correspondence

- `Rkout.tex` (Section 3.3 and generalized $k \ge 3$ large regime).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

private abbrev colorTokensGen (N q : ℕ) (hq : 0 < q) (S : Finset (Fin q)) : Finset (Fin N) :=
  univ.filter fun i ↦ equitableColor N q hq i ∈ S

section DirectedOutCut

/-- Number of directed out-edges of `S : OutChoice n k` originating in `U` and targeting `Uᶜ`. -/
def directedOutCutCount {n k : ℕ} (S : OutChoice n k) (U : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ U ∧ outNeighbor S e.1 e.2 ∉ U).card

/-- Unfolding characterization of `directedOutCutCount`. -/
theorem directedOutCutCount_def {n k : ℕ} (S : OutChoice n k) (U : Finset (Fin n)) :
    directedOutCutCount S U =
      (Finset.univ.filter fun e : Fin n × Fin k ↦
        e.1 ∈ U ∧ outNeighbor S e.1 e.2 ∉ U).card := by
  rfl

private def outInjDirCutCount {n k : ℕ} (f : OutInjChoice n k) (U : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ U ∧ (f e.1 e.2).1 ∉ U).card

private lemma directedOutCutCount_forgetOrder_eq {n k : ℕ} (f : OutInjChoice n k)
    (U : Finset (Fin n)) :
    directedOutCutCount (forgetOrder f) U = outInjDirCutCount f U := by
  classical
  rw [directedOutCutCount_def, outInjDirCutCount]
  refine Finset.card_bij (fun e _ ↦ (e.1, (injOrderPerm f e.1).symm e.2))
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h := (Finset.mem_filter.mp he).2
      have hnb : outNeighbor (forgetOrder f) e.1 e.2 =
          (f e.1 ((injOrderPerm f e.1).symm e.2)).1 := by
        simpa using outNeighbor_forgetOrder_injOrderPerm f e.1 ((injOrderPerm f e.1).symm e.2)
      simpa [hnb] using h⟩)
    (fun e₁ _ e₂ _ h ↦ by
      have h1 : e₁.1 = e₂.1 := (Prod.ext_iff.mp h).1
      have h2 := (Prod.ext_iff.mp h).2; dsimp at h2; rw [h1] at h2
      exact Prod.ext h1 ((injOrderPerm f e₂.1).symm.injective h2))
    (fun e he ↦ ⟨(e.1, injOrderPerm f e.1 e.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [outNeighbor_forgetOrder_injOrderPerm] using (Finset.mem_filter.mp he).2⟩, by simp⟩)

private lemma directedOutCutCount_singleton {n k : ℕ} (S : OutChoice n k) (v : Fin n) :
    directedOutCutCount S {v} = k := by
  classical
  rw [directedOutCutCount_def]
  exact (Finset.card_bij (fun e _ ↦ e.2) (fun _ _ ↦ Finset.mem_univ _)
    (fun e₁ h₁ e₂ h₂ h ↦ Prod.ext ((Finset.mem_singleton.mp (Finset.mem_filter.mp h₁).2.1).trans
      (Finset.mem_singleton.mp (Finset.mem_filter.mp h₂).2.1).symm) h)
    (fun j _ ↦ ⟨(v, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self v,
      fun h ↦ outNeighbor_ne S v j (Finset.mem_singleton.mp h)⟩, rfl⟩)).trans
    (by rw [Finset.card_univ, Fintype.card_fin])

private lemma directedOutCutCount_pair {n k : ℕ} (hk : 3 ≤ k) (S : OutChoice n k)
    {U : Finset (Fin n)} (hU : U.card = 2) : k + 1 ≤ directedOutCutCount S U := by
  classical
  let cutV (v : Fin n) : Finset (Fin k) := Finset.univ.filter fun j ↦ outNeighbor S v j ∉ U
  have hv_ge : ∀ v ∈ U, k - 1 ≤ (cutV v).card := fun v hv ↦ by
    let inV : Finset (Fin k) := Finset.univ.filter fun j ↦ outNeighbor S v j ∈ U
    have hinj : inV.card ≤ (U.erase v).card := Finset.card_le_card_of_injOn (outNeighbor S v)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨outNeighbor_ne S v j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ outNeighbor_injective S v h)
    rw [Finset.card_erase_of_mem hv, hU] at hinj
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun j ↦ outNeighbor S v j ∈ U)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    change inV.card + (cutV v).card = k at hsum; omega
  have hcard : directedOutCutCount S U = ∑ v ∈ U, (cutV v).card := by
    rw [directedOutCutCount_def, Finset.card_filter, Fintype.sum_prod_type,
      ← Finset.sum_subset (Finset.subset_univ U) fun v _ hv ↦ by simp [hv]]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [hv, cutV, Finset.card_filter]
  have hsum_ge := Finset.sum_le_sum hv_ge
  rw [Finset.sum_const, hU, smul_eq_mul, ← hcard] at hsum_ge; omega

private lemma card_filter_emb_subset_le_gen {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (T : Finset β) :
    (univ.filter fun g : α ↪ β ↦ ∀ a ∈ A, g a ∈ T).card ≤ T.card.descFactorial A.card *
      (Fintype.card β - A.card).descFactorial (Fintype.card α - A.card) := by
  classical
  let X := {g : α ↪ β // ∀ a ∈ A, g a ∈ T}
  let res (g : X) : ↥A ↪ ↥T := ⟨fun x ↦ ⟨g.1 x.1, g.2 x.1 x.2⟩,
    fun _ _ h ↦ Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩
  rw [← Fintype.card_subtype, ← card_univ, card_eq_sum_card_fiberwise (f := res)
    (fun _ _ ↦ mem_univ _)]
  have hfib (g₁ : ↥A ↪ ↥T) : (univ.filter fun g : X ↦ res g = g₁).card ≤
      (Fintype.card β - A.card).descFactorial (Fintype.card α - A.card) := by
    let compA : Finset α := univ \ A; let remB : Finset β := univ \ univ.image fun x : ↥A ↦ (g₁ x).1
    let ψ (g : {g : X // res g = g₁}) : ↥compA ↪ ↥remB := ⟨fun y ↦ ⟨g.1.1 y.1,
      mem_sdiff.mpr ⟨mem_univ _, fun hm ↦ by
        obtain ⟨x, _, hx⟩ := mem_image.mp hm
        exact (mem_sdiff.mp y.2).2 (g.1.1.injective
          ((congrArg Subtype.val (DFunLike.congr_fun g.2 x)).trans hx) ▸ x.2)⟩⟩,
      fun _ _ h ↦ Subtype.ext (g.1.1.injective (congrArg Subtype.val h))⟩
    have hψ : Function.Injective ψ := fun g_a g_b h ↦ Subtype.ext (Subtype.ext (DFunLike.ext'
      (funext fun a ↦ if ha : a ∈ A then (congrArg Subtype.val
          (DFunLike.congr_fun g_a.2 ⟨a, ha⟩)).trans
            (congrArg Subtype.val (DFunLike.congr_fun g_b.2 ⟨a, ha⟩)).symm
        else congrArg Subtype.val (DFunLike.congr_fun h ⟨a, mem_sdiff.mpr ⟨mem_univ _, ha⟩⟩))))
    have him : (Finset.univ.image fun x : ↥A ↦ (g₁ x).1).card = A.card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ g₁.injective (Subtype.ext h)), card_univ,
        Fintype.card_coe]
    rw [← Fintype.card_subtype]; refine (Fintype.card_le_of_injective ψ hψ).trans_eq ?_
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      card_sdiff_of_subset (Finset.subset_univ _), card_sdiff_of_subset (Finset.subset_univ _),
      card_univ, card_univ, him]
  refine (sum_le_sum fun g₁ _ ↦ hfib g₁).trans_eq ?_
  rw [sum_const, card_univ, smul_eq_mul, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_coe]

private lemma kOutInjProb_slots_in_le_gen {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n - 1)
    (T : Finset (Fin n)) (hT1 : 1 ≤ T.card) (U : Finset (Fin n × Fin k))
    (hUT : ∀ e ∈ U, e.1 ∈ T) :
    (kOutInjProb n k).real {f : OutInjChoice n k | ∀ e ∈ U, (f e.1 e.2).1 ∈ T} ≤
      ((T.card : ℝ) / (n : ℝ)) ^ U.card := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let Uv (v : Fin n) : Finset (Fin k) := univ.filter fun j ↦ (v, j) ∈ U
  let P (v : Fin n) (g : Fin k ↪ {u : Fin n // u ≠ v}) : Prop := ∀ j ∈ Uv v, (g j).1 ∈ T
  let b (v : Fin n) : ℝ := ((T.card : ℝ) / (n : ℝ)) ^ (Uv v).card
  rw [show {f : OutInjChoice n k | ∀ e ∈ U, (f e.1 e.2).1 ∈ T} =
      {f : OutInjChoice n k | ∀ v : Fin n, P v (f v)} from by
    ext f; simp only [Set.mem_ofPred_eq, P, Uv, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h v j hj ↦ h (v, j) hj, fun h ⟨v, j⟩ hj ↦ h v j hj⟩]
  have hb (v : Fin n) :
      ((univ.filter (P v)).card : ℝ) / (((n - 1).descFactorial k : ℕ) : ℝ) ≤ b v := by
    by_cases hv : v ∈ T
    · let Tv : Finset {u : Fin n // u ≠ v} := T.subtype (· ≠ v)
      have hTv : Tv.card = T.card - 1 := by
        rw [card_subtype, show T.filter (· ≠ v) = T.erase v from by
          ext u; simp [mem_erase, and_comm], card_erase_of_mem hv]
      have hcard_emb : (univ.filter (P v)).card ≤ (T.card - 1).descFactorial (Uv v).card *
          (n - 1 - (Uv v).card).descFactorial (k - (Uv v).card) := by
        have hc0 := card_filter_emb_subset_le_gen (Uv v) Tv
        rw [hTv, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_subtype_eq] at hc0
        exact (congrArg card (by ext g; simp [P, Tv])).trans_le hc0
      have ha_le : (Uv v).card ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin k)
      have htn : T.card ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin n)
      have hsplit : (n - 1).descFactorial k = (n - 1).descFactorial (Uv v).card *
          (n - 1 - (Uv v).card).descFactorial (k - (Uv v).card) := by
        rw [← descFactorial_split, Nat.add_sub_cancel' ha_le]
      have hpos_rem : (0 : ℝ) <
          (((n - 1 - (Uv v).card).descFactorial (k - (Uv v).card) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
      rw [hsplit, Nat.cast_mul]
      refine ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_emb)
        (by positivity)).trans_eq (by rw [Nat.cast_mul, mul_div_mul_right _ _ hpos_rem.ne'])).trans
        ((descFactorial_div_le_pow (by omega) (ha_le.trans hnk)).trans
          (pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ hn1_pos hn_pos).mpr ?_) _))
      exact_mod_cast (by zify [hT1, show 1 ≤ n by omega]; nlinarith : (T.card - 1) * n ≤
        T.card * (n - 1))
    · have hem : Uv v = ∅ := filter_eq_empty_iff.mpr fun j _ hj ↦ hv (hUT (v, j) hj)
      have hle1 : (univ.filter (P v)).card ≤ (n - 1).descFactorial k := (card_le_univ _).trans_eq
        (by rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_subtype_eq])
      simpa [b, hem] using (div_le_one (Nat.cast_pos.mpr
        (Nat.descFactorial_pos.mpr hnk))).mpr (Nat.cast_le.mpr hle1)
  have hsum_Uv : ∑ v : Fin n, (Uv v).card = U.card := by
    simp_rw [Uv, card_filter, ← Fintype.sum_prod_type', ← card_filter]
    exact congrArg card (by ext; simp)
  exact (kOutInjProb_pi_le hnk P b hb).trans_eq (by dsimp [b]; rw [prod_pow_eq_pow_sum, hsum_Uv])

private lemma directedOutCutCount_s_le {n k s : ℕ} (hk : 3 ≤ k) (hnk : k ≤ n - 1)
    (hs3 : 3 ≤ s) (hsn : s ≤ n) :
    (kOutProb n k).real (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        {S : OutChoice n k | directedOutCutCount S U ≤ k}) ≤
      (Real.exp 1) ^ (s + k) * (n : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ ((k - 1) * s) := by
  classical
  have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb hnk
  have : IsProbabilityMeasure (kOutInjProb n k) := isProbabilityMeasure_kOutInjProb hnk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let r := k * (s - 1)
  have hr_eq : r + k = k * s := by rw [show s = (s - 1) + 1 by omega, mul_add, mul_one]
  have hU_prob (U : Finset (Fin n)) (hUc : U.card = s) :
      (kOutInjProb n k).real {f : OutInjChoice n k | outInjDirCutCount f U ≤ k} ≤
        (Real.exp 1 * (s : ℝ)) ^ k * ((s : ℝ) / (n : ℝ)) ^ r := by
    let slots := U ×ˢ (univ : Finset (Fin k))
    have hslots : slots.card = k * s := by
      rw [card_product, hUc, card_univ, Fintype.card_fin, mul_comm]
    have hsub : {f : OutInjChoice n k | outInjDirCutCount f U ≤ k} ⊆
        ⋃ A ∈ slots.powersetCard r, {f : OutInjChoice n k | ∀ e ∈ A, (f e.1 e.2).1 ∈ U} := by
      intro f hf
      let Sin : Finset (Fin n × Fin k) := slots.filter fun e ↦ (f e.1 e.2).1 ∈ U
      have hcut : (slots.filter fun e ↦ (f e.1 e.2).1 ∉ U).card ≤ k := by
        have hEq : slots.filter (fun e ↦ (f e.1 e.2).1 ∉ U) =
            univ.filter (fun e : Fin n × Fin k ↦ e.1 ∈ U ∧ (f e.1 e.2).1 ∉ U) := by
          ext e; simp [slots]
        simpa [hEq, outInjDirCutCount] using hf
      have hadd := card_filter_add_card_filter_not (s := slots) (fun e ↦ (f e.1 e.2).1 ∈ U)
      rw [hslots] at hadd
      have hSin_ge : r ≤ Sin.card := by
        change r ≤ (slots.filter fun e ↦ (f e.1 e.2).1 ∈ U).card; omega
      obtain ⟨A, hASin, hAr⟩ := Finset.exists_subset_card_eq hSin_ge
      exact Set.mem_biUnion (mem_powersetCard.mpr ⟨hASin.trans (filter_subset _ _), hAr⟩)
        fun e he ↦ (mem_filter.mp (hASin he)).2
    have hchoose_le : ((k * s).choose r : ℝ) ≤ (Real.exp 1 * (s : ℝ)) ^ k := by
      rw [← Nat.choose_symm (by rw [← hr_eq]; omega), show k * s - r = k by omega]
      refine (nat_choose_le_exp_pow (k * s) k (by omega)).trans_eq ?_
      rw [Nat.cast_mul]; field_simp [hk_pos.ne']
    calc (kOutInjProb n k).real {f | outInjDirCutCount f U ≤ k}
        ≤ ∑ A ∈ slots.powersetCard r,
            (kOutInjProb n k).real {f | ∀ e ∈ A, (f e.1 e.2).1 ∈ U} :=
          (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
            (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ _A ∈ slots.powersetCard r, ((s : ℝ) / (n : ℝ)) ^ r := by
          refine sum_le_sum fun A hA ↦ ?_
          have hmem := mem_powersetCard.mp hA
          rw [← hUc, ← hmem.2]
          exact kOutInjProb_slots_in_le_gen (by omega) hnk U (by omega) A fun e he ↦
            (mem_product.mp (hmem.1 he)).1
      _ = ((k * s).choose r : ℝ) * ((s : ℝ) / (n : ℝ)) ^ r := by
          rw [sum_const, card_powersetCard, hslots, nsmul_eq_mul]
      _ ≤ (Real.exp 1 * (s : ℝ)) ^ k * ((s : ℝ) / (n : ℝ)) ^ r := by gcongr
  have hpre : forgetOrder ⁻¹' (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      {S : OutChoice n k | directedOutCutCount S U ≤ k}) =
      ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        {f : OutInjChoice n k | outInjDirCutCount f U ≤ k} := by
    ext f; simp [directedOutCutCount_forgetOrder_eq]
  rw [kOutProb_real_eq_kOutInjProb hnk, hpre]
  have hsum_le : (kOutInjProb n k).real (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      {f : OutInjChoice n k | outInjDirCutCount f U ≤ k}) ≤
      (n.choose s : ℝ) * ((Real.exp 1 * (s : ℝ)) ^ k * ((s : ℝ) / (n : ℝ)) ^ r) := by
    calc _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (kOutInjProb n k).real {f | outInjDirCutCount f U ≤ k} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ((Real.exp 1 * (s : ℝ)) ^ k * ((s : ℝ) / (n : ℝ)) ^ r) := by
          refine sum_le_sum fun U hU ↦ hU_prob U (mem_powersetCard.mp hU).2
      _ = (n.choose s : ℝ) * ((Real.exp 1 * (s : ℝ)) ^ k * ((s : ℝ) / (n : ℝ)) ^ r) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine hsum_le.trans ?_
  have hns_ch := nat_choose_le_exp_pow n s (by omega)
  have hks_le : s ≤ r + k := by rw [hr_eq]; exact Nat.le_mul_of_pos_left s (by omega)
  have hexp_split : (k - 1) * s = r + k - s := by
    have h1 : r + k = k * s := hr_eq
    zify [show 1 ≤ k by omega, hks_le]; nlinarith
  calc (n.choose s : ℝ) * ((Real.exp 1 * (s : ℝ)) ^ k * ((s : ℝ) / (n : ℝ)) ^ r)
      ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
          ((Real.exp 1 * (s : ℝ)) ^ k * ((s : ℝ) / (n : ℝ)) ^ r) := by gcongr
    _ = (Real.exp 1) ^ (s + k) * (n : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ (r + k - s) := by
        have hpow_sub : ((s : ℝ) / (n : ℝ)) ^ r =
            ((s : ℝ) / (n : ℝ)) ^ s * ((s : ℝ) / (n : ℝ)) ^ (r + k - s) *
              ((n : ℝ) / (s : ℝ)) ^ k := by
          have h_add : s + (r + k - s) = r + k := Nat.add_sub_cancel' hks_le
          rw [← pow_add, h_add, pow_add, mul_assoc]
          simp only [div_pow]
          field_simp [hs_pos.ne', hn_pos.ne']
        rw [hpow_sub, pow_add (Real.exp 1)]
        simp only [div_pow, mul_pow]
        field_simp [hs_pos.ne', hn_pos.ne']
    _ = (Real.exp 1) ^ (s + k) * (n : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ ((k - 1) * s) := by
        rw [hexp_split]

private lemma pow_le_four_thirds_pow (M : ℕ) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, T ≤ t → (t : ℝ) ^ M ≤ (4 / 3 : ℝ) ^ t := by
  refine ⟨4 ^ (M + 1) * (M + 1).factorial, Nat.mul_pos (by positivity) (Nat.factorial_pos _), ?_⟩
  intro t ht
  have hexp_14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 < (4 / 3 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
      linarith [Real.exp_one_lt_d9]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4.le
  have h1 : ((t : ℝ) / 4) ^ (M + 1) / ((M + 1).factorial : ℝ) ≤ (4 / 3 : ℝ) ^ t := by
    have h_tay := Real.pow_div_factorial_le_exp ((t : ℝ) / 4) (by positivity) (M + 1)
    have h_exp : Real.exp ((t : ℝ) / 4) ≤ (4 / 3 : ℝ) ^ t := by
      rw [show (t : ℝ) / 4 = (t : ℕ) * (1 / 4 : ℝ) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_14 t
    exact h_tay.trans h_exp
  have ht_r : ((4 ^ (M + 1) * (M + 1).factorial : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  push_cast at ht_r
  have h2 : (t : ℝ) ^ M ≤ ((t : ℝ) / 4) ^ (M + 1) / ((M + 1).factorial : ℝ) := by
    rw [div_pow, div_div, pow_succ (t : ℝ) M, le_div_iff₀ (by positivity)]
    have hmul : (t : ℝ) ^ M * ((4 : ℝ) ^ (M + 1) * ((M + 1).factorial : ℝ)) ≤
        (t : ℝ) ^ M * (t : ℝ) := mul_le_mul_of_nonneg_left ht_r (by positivity)
    linarith
  exact h2.trans h1

/-- For every fixed $k \ge 3$, w.h.p. in $G_{k\text{-out}}(n)$, every vertex subset $U$ with
$2 \le |U| \le n / 2$ has `directedOutCutCount S U ≥ k + 1`. -/
theorem directedOutCutCount_ge_k_add_one_whp (k : ℕ) (hk : 3 ≤ k) :
    Whp fun n ↦ (kOutProb n k).real
      {S : OutChoice n k | ∀ U : Finset (Fin n),
        2 ≤ U.card → U.card ≤ n / 2 → k + 1 ≤ directedOutCutCount S U} := by
  classical
  apply Whp.of_one_sub_tendsto_zero
  obtain ⟨T0, hT0_pos, hT0⟩ := pow_le_four_thirds_pow (2 * k + 4)
  let C1 : ℝ := (2 * (k : ℝ) + 12) * (Real.exp 1) ^ (3 * k + 12) * (2 * (k : ℝ) + 12) ^ (k + 3)
  let C_tot : ℝ := C1 + 2 * (Real.exp 1) ^ k
  have htend : Filter.Tendsto (fun n : ℕ ↦ C_tot / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb (by omega)
    exact sub_nonneg.mpr measureReal_le_one
  · filter_upwards [eventually_ge_atTop (max (max (2 * k + 15) 100) (T0 ^ 2))] with n hn
    have hn1 : 2 * k + 15 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn100 : 100 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnT : T0 ^ 2 ≤ n := le_trans (le_max_right _ _) hn
    have hnk : k ≤ n - 1 := by omega
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb hnk
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show {S : OutChoice n k | ∀ U : Finset (Fin n),
          2 ≤ U.card → U.card ≤ n / 2 → k + 1 ≤ directedOutCutCount S U} =
        ({S : OutChoice n k | ∃ U : Finset (Fin n),
          2 ≤ U.card ∧ U.card ≤ n / 2 ∧ directedOutCutCount S U ≤ k})ᶜ from by
        ext S; simp [not_le],
      measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one, sub_sub_cancel]
    have hsub : {S : OutChoice n k | ∃ U : Finset (Fin n),
          2 ≤ U.card ∧ U.card ≤ n / 2 ∧ directedOutCutCount S U ≤ k} ⊆
        ⋃ s ∈ Finset.Icc 3 (n / 2), ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          {S : OutChoice n k | directedOutCutCount S U ≤ k} := by
      intro S ⟨U, hU2, hUn, hcut⟩
      by_cases hUeq : U.card = 2
      · exact absurd (directedOutCutCount_pair hk S hUeq) (by omega)
      · exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hUn⟩)
          (Set.mem_biUnion (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩) hcut)
    have hs_bound : ∀ s ∈ Finset.Icc 3 (n / 2),
        (kOutProb n k).real (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          {S : OutChoice n k | directedOutCutCount S U ≤ k}) ≤
        (if s ≤ 2 * k + 12 then
            (Real.exp 1) ^ (3 * k + 12) * (2 * (k : ℝ) + 12) ^ (k + 3) / (n : ℝ) ^ 3
          else (Real.exp 1) ^ k / (n : ℝ) ^ 2) := fun s hs ↦ by
      rcases Finset.mem_Icc.mp hs with ⟨hs3, hsn2⟩
      have hsn : s ≤ n := hsn2.trans (Nat.div_le_self _ _)
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsn_le1 : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hsn)
      have hsn_half : (s : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]; exact_mod_cast (by omega : s * 2 ≤ 1 * n)
      refine (directedOutCutCount_s_le hk hnk hs3 hsn).trans ?_
      by_cases hs_small : s ≤ 2 * k + 12
      · simp only [hs_small, ↓reduceIte]
        have hexp_ge : 3 ≤ (k - 1) * s - k := by
          have hk3 : 1 ≤ k - 3 + 1 := by omega
          have h1 : 2 * s - 3 ≤ (k - 1) * s - k := by
            have h2 : (k - 1) * s = 2 * s + (k - 3) * s := by
              zify [show 1 ≤ k by omega, show 3 ≤ k by omega]; ring
            have h3 : k ≤ (k - 3) * s + 3 := by
              have := Nat.mul_le_mul_left (k - 3) hs3
              omega
            omega
          omega
        have hk_le_exp : k ≤ (k - 1) * s := by
          have := Nat.mul_le_mul_right s (by omega : 2 ≤ k - 1); omega
        have h1 : (Real.exp 1) ^ (s + k) ≤ (Real.exp 1) ^ (3 * k + 12) :=
          pow_le_pow_right₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by omega)
        have h2 : (n : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ ((k - 1) * s) =
            (s : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ ((k - 1) * s - k) := by
          conv_lhs => rw [show (k - 1) * s = k + ((k - 1) * s - k) by omega, pow_add, div_pow]
          field_simp [hn_pos.ne']
        have h3 : (s : ℝ) ^ k ≤ (2 * (k : ℝ) + 12) ^ k :=
          pow_le_pow_left₀ hs_pos.le (by exact_mod_cast hs_small) k
        have h4 : ((s : ℝ) / (n : ℝ)) ^ ((k - 1) * s - k) ≤
            ((2 * (k : ℝ) + 12) / (n : ℝ)) ^ 3 := by
          refine (pow_le_pow_of_le_one (by positivity) hsn_le1 hexp_ge).trans ?_
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (by exact_mod_cast hs_small) hn_pos.le) 3
        calc (Real.exp 1) ^ (s + k) * (n : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ ((k - 1) * s)
            = (Real.exp 1) ^ (s + k) *
                ((s : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ ((k - 1) * s - k)) := by
              rw [mul_assoc, h2]
          _ ≤ (Real.exp 1) ^ (3 * k + 12) *
                ((2 * (k : ℝ) + 12) ^ k * ((2 * (k : ℝ) + 12) / (n : ℝ)) ^ 3) := by gcongr
          _ = (Real.exp 1) ^ (3 * k + 12) * (2 * (k : ℝ) + 12) ^ (k + 3) / (n : ℝ) ^ 3 := by
              rw [div_pow, pow_add]; ring
      · simp only [hs_small, ↓reduceIte]
        have hs_big : 2 * k + 13 ≤ s := by omega
        by_cases hsq : s * s ≤ n
        · have hsn_10 : (s : ℝ) / (n : ℝ) ≤ 1 / 10 := by
            have h10s : 10 * s ≤ n :=
              le_trans (Nat.mul_le_mul_right s (by omega : 10 ≤ s)) hsq
            rw [div_le_div_iff₀ hn_pos (by norm_num)]; exact_mod_cast (by omega : s * 10 ≤ 1 * n)
          have hes : Real.exp 1 * ((s : ℝ) / (n : ℝ)) ≤ 1 := by
            have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            calc Real.exp 1 * ((s : ℝ) / (n : ℝ))
                ≤ 3 * (1 / 10 : ℝ) := mul_le_mul he3 hsn_10 (by positivity) (by positivity)
              _ ≤ 1 := by norm_num
          have hexp_ge : s + 2 * k + 6 ≤ (k - 1) * s := by
            have h2s : 2 * s ≤ (k - 1) * s := Nat.mul_le_mul_right s (by omega)
            omega
          have hsplit : ((s : ℝ) / (n : ℝ)) ^ (s + 2 * k + 6) =
              ((s : ℝ) / (n : ℝ)) ^ s * ((s : ℝ) / (n : ℝ)) ^ (2 * k) *
                ((s : ℝ) / (n : ℝ)) ^ 6 := by
            rw [← pow_add, ← pow_add]
          have hsn6 : ((s : ℝ) / (n : ℝ)) ^ 6 ≤ 1 / (n : ℝ) ^ 3 := by
            have hs2_n : (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by simpa [sq] using hsq)
            rw [div_pow, show (s : ℝ) ^ 6 = ((s : ℝ) ^ 2) ^ 3 by ring]
            calc ((s : ℝ) ^ 2) ^ 3 / (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 3 / (n : ℝ) ^ 6 := by gcongr
              _ = 1 / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']
          have hs2n : ((s : ℝ) ^ 2 / (n : ℝ)) ^ k ≤ 1 := by
            refine pow_le_one₀ (by positivity) ?_
            rw [div_le_one hn_pos]; exact_mod_cast (by simpa [sq] using hsq : s ^ 2 ≤ n)
          have hn_le1 : 1 / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by decide : 2 ≤ 3))
          calc (Real.exp 1) ^ (s + k) * (n : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ ((k - 1) * s)
              ≤ (Real.exp 1) ^ (s + k) * (n : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ (s + 2 * k + 6) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one (by positivity) hsn_le1 hexp_ge) (by positivity)
            _ = (Real.exp 1) ^ k * (Real.exp 1 * ((s : ℝ) / (n : ℝ))) ^ s *
                  ((s : ℝ) ^ 2 / (n : ℝ)) ^ k * ((s : ℝ) / (n : ℝ)) ^ 6 := by
                rw [hsplit, pow_add (Real.exp 1), pow_mul ((s : ℝ) / (n : ℝ)) 2 k]
                simp only [div_pow, mul_pow]
                field_simp [hn_pos.ne', hs_pos.ne']; ring
            _ ≤ (Real.exp 1) ^ k * 1 * 1 * (1 / (n : ℝ) ^ 3) := by
                gcongr
                exact pow_le_one₀ (by positivity) hes
            _ ≤ (Real.exp 1) ^ k / (n : ℝ) ^ 2 := by
                rw [mul_one, mul_one, mul_one_div]
                exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by decide : 2 ≤ 3))
        · have hs_gt_T0 : T0 ≤ s := by
            by_contra hlt
            have hlt' : s < T0 := Nat.lt_of_not_ge hlt
            have hsq_lt : s * s < T0 * T0 := Nat.mul_lt_mul_of_lt_of_le' hlt' hlt'.le (by omega)
            have : s * s ≤ n := le_trans hsq_lt.le (by simpa [sq] using hnT); omega
          have hn_s2 : (n : ℝ) ^ (k + 2) ≤ (s : ℝ) ^ (2 * k + 4) := by
            exact_mod_cast (show n ^ (k + 2) ≤ s ^ (2 * k + 4) by
              have hlt : n < s * s := by omega
              calc n ^ (k + 2) ≤ (s * s) ^ (k + 2) := Nat.pow_le_pow_left hlt.le _
                _ = s ^ (2 * k + 4) := by rw [← sq, ← pow_mul]; ring_nf)
          have h_n43 : (n : ℝ) ^ (k + 2) * (3 / 4 : ℝ) ^ s ≤ 1 := by
            have h1 := hn_s2.trans (hT0 s hs_gt_T0)
            calc (n : ℝ) ^ (k + 2) * (3 / 4 : ℝ) ^ s ≤ (4 / 3 : ℝ) ^ s * (3 / 4 : ℝ) ^ s := by
                  gcongr
              _ = ((4 / 3 : ℝ) * (3 / 4 : ℝ)) ^ s := (mul_pow _ _ _).symm
              _ = 1 := by norm_num
          have he4 : Real.exp 1 * ((s : ℝ) / (n : ℝ)) ^ 2 ≤ 3 / 4 := by
            have he3 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
            have hsq4 : ((s : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / 4 := by
              calc ((s : ℝ) / (n : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hsn_half 2
                _ = 1 / 4 := by norm_num
            nlinarith
          have h2s_le : 2 * s ≤ (k - 1) * s := Nat.mul_le_mul_right s (by omega)
          calc (Real.exp 1) ^ (s + k) * (n : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ ((k - 1) * s)
              ≤ (Real.exp 1) ^ (s + k) * (n : ℝ) ^ k * ((s : ℝ) / (n : ℝ)) ^ (2 * s) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one (by positivity) hsn_le1 h2s_le) (by positivity)
            _ = (Real.exp 1) ^ k * (n : ℝ) ^ k * (Real.exp 1 * ((s : ℝ) / (n : ℝ)) ^ 2) ^ s := by
                rw [pow_add (Real.exp 1), mul_pow, pow_mul ((s : ℝ) / (n : ℝ)) 2 s]; ring
            _ ≤ (Real.exp 1) ^ k * (n : ℝ) ^ k * (3 / 4 : ℝ) ^ s := by gcongr
            _ = (Real.exp 1) ^ k * ((n : ℝ) ^ (k + 2) * (3 / 4 : ℝ) ^ s) / (n : ℝ) ^ 2 := by
                rw [pow_add]; field_simp [hn_pos.ne']
            _ ≤ (Real.exp 1) ^ k * 1 / (n : ℝ) ^ 2 := by gcongr
            _ = (Real.exp 1) ^ k / (n : ℝ) ^ 2 := by ring
    have hlow_card : ((Finset.Icc 3 (n / 2)).filter (· ≤ 2 * k + 12)).card ≤ 2 * k + 12 :=
      (card_le_card (t := Finset.Icc 1 (2 * k + 12)) fun x hx ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1; omega,
          (Finset.mem_filter.mp hx).2⟩).trans (by rw [Nat.card_Icc]; omega)
    have hhigh_card : ((Finset.Icc 3 (n / 2)).filter fun s ↦ ¬ s ≤ 2 * k + 12).card ≤ n :=
      (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    calc (kOutProb n k).real {S | ∃ U : Finset (Fin n),
            2 ≤ U.card ∧ U.card ≤ n / 2 ∧ directedOutCutCount S U ≤ k}
        ≤ ∑ s ∈ Finset.Icc 3 (n / 2),
            (kOutProb n k).real (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              {S : OutChoice n k | directedOutCutCount S U ≤ k}) :=
          (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
            (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ s ∈ Finset.Icc 3 (n / 2),
            (if s ≤ 2 * k + 12 then
              (Real.exp 1) ^ (3 * k + 12) * (2 * (k : ℝ) + 12) ^ (k + 3) / (n : ℝ) ^ 3
            else (Real.exp 1) ^ k / (n : ℝ) ^ 2) := sum_le_sum hs_bound
      _ ≤ ((2 * (k : ℝ) + 12) *
              ((Real.exp 1) ^ (3 * k + 12) * (2 * (k : ℝ) + 12) ^ (k + 3) / (n : ℝ) ^ 3)) +
            ((n : ℝ) * ((Real.exp 1) ^ k / (n : ℝ) ^ 2)) := by
          rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hlow_card) (by positivity))
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hhigh_card) (by positivity))
      _ = C1 / (n : ℝ) ^ 3 + (Real.exp 1) ^ k / (n : ℝ) := by
          dsimp [C1]; field_simp [hn_pos.ne']
      _ ≤ C1 / (n : ℝ) + 2 * (Real.exp 1) ^ k / (n : ℝ) := by
          gcongr
          · exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
          · linarith [show (0 : ℝ) ≤ (Real.exp 1) ^ k by positivity]
      _ = C_tot / (n : ℝ) := by dsimp [C_tot]; ring

end DirectedOutCut

/-! ### Generalized Large Bad-Colour Regime ($k \ge 3$) -/

section LargeGeneral

private lemma mZero_div_tendsto_zero (k : ℕ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ (mZero n k : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog) :
      Filter.Tendsto (fun n : ℕ ↦ 10002 / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop 3] with n hlog1 _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hloglog : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos; rw [Real.log_sqrt hlog_pos.le] at h1; linarith
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hm_le : (mZero n k : ℝ) ≤
      5001 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    rw [mZero_def]; have := Real.log_nonneg hlog1
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [show 10002 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / ((k : ℝ) * Real.log (n : ℝ)) =
      (10002 / (k : ℝ)) * ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) by ring]
    have h1 : (10002 : ℝ) / (k : ℝ) ≤ 5001 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  exact ((div_le_div_of_nonneg_right hm_le hn_pos.le).trans_eq
    (by field_simp [hn_pos.ne', hlog_pos.ne'] :
      _ = 5001 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))).trans
    ((by gcongr : _ ≤ 5001 * (2 * Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ))).trans_eq (by
      rw [← mul_div_assoc, div_eq_div_iff hlog_pos.ne' hsqrt_pos.ne']
      nlinarith [Real.mul_self_sqrt hlog_pos.le]))

private lemma card_colorTokensGen_le {n k q : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ n)
    (hq : 0 < q) (hnq : n - 1 ≤ q) (J : Finset (Fin q)) :
    (colorTokensGen (k * n) q hq J).card ≤ k * J.card + (if n ≤ q then 0 else k) := by
  classical
  have hsum : (colorTokensGen (k * n) q hq J).card =
      ∑ c ∈ J, (univ.filter fun i : Fin (k * n) ↦ equitableColor (k * n) q hq i = c).card := by
    refine (card_eq_sum_card_fiberwise (f := equitableColor (k * n) q hq) fun i hi ↦
      (mem_filter.mp hi).2).trans (sum_congr rfl fun c hc ↦ congrArg card ?_)
    ext i; simp only [mem_filter]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨mem_univ _, h⟩, fun ⟨_, h⟩ ↦ ⟨⟨mem_univ _, h ▸ hc⟩, h⟩⟩
  rw [hsum]
  by_cases hqn : n ≤ q
  · simp only [hqn, ↓reduceIte, add_zero]
    refine (sum_le_sum (g := fun _ ↦ k) fun c _ ↦ ?_).trans_eq
      (by rw [sum_const, smul_eq_mul, mul_comm])
    rw [card_filter_equitableColor]
    by_cases hq_eq : q = n
    · subst q; rw [Nat.mul_mod_left, Nat.mul_div_left k hq]; simp
    · have : (k * n) / q < k := Nat.div_lt_of_lt_mul
        ((Nat.mul_lt_mul_of_pos_left (by omega : n < q) hk).trans_eq (mul_comm k q))
      split_ifs <;> omega
  · have hq1 : q = n - 1 := by omega
    subst q
    simp only [hqn, ↓reduceIte]
    have hk_lt : k < n - 1 := by omega
    have hkn : k * n = (n - 1) * k + k := by zify [show 1 ≤ n by omega]; ring
    have hdiv : (k * n) / (n - 1) = k := by
      rw [hkn, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk_lt, add_zero]
    have hmod : (k * n) % (n - 1) = k := by rw [hkn, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
    have hpop : (J.filter fun c : Fin (n - 1) ↦ c.1 < k).card ≤ k :=
      (Finset.card_le_card (filter_subset_filter _ (subset_univ _))).trans
        ((card_le_card_of_injOn (fun c : Fin (n - 1) ↦ c.1)
          (fun _ hc ↦ mem_range.mpr (mem_filter.mp hc).2)
          (fun _ _ _ _ h ↦ Fin.ext h)).trans (card_range k).le)
    calc ∑ c ∈ J, (univ.filter fun i : Fin (k * n) ↦
            equitableColor (k * n) (n - 1) hq i = c).card
        = ∑ c ∈ J, (k + if c.1 < k then 1 else 0) :=
          sum_congr rfl fun c _ ↦ by
            rw [card_filter_equitableColor, hdiv, hmod]; split_ifs <;> omega
      _ = k * J.card + (J.filter fun c : Fin (n - 1) ↦ c.1 < k).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm J.card k, ← card_filter]
      _ ≤ k * J.card + k := Nat.add_le_add_left hpop _

private lemma colorAssign_exact_prob_le {n k r : ℕ} (hr : r ≤ k * n)
    (T : Finset (Fin (k * n))) (W : Finset (Fin n × Fin k)) (hW : W.card = r)
    (hT : T.card ≤ r) :
    (colorAssignProb n k).real {π : ColorAssign n k | W ⊆ T.image π} ≤
      1 / (((k * n).choose r : ℕ) : ℝ) := by
  classical
  have : IsProbabilityMeasure (colorAssignProb n k) := isProbabilityMeasure_colorAssignProb n k
  by_cases hT_lt : T.card < r
  · have hemp : {π : ColorAssign n k | W ⊆ T.image π} = ∅ := by
      ext π; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hsub
      have := (Finset.card_le_card hsub).trans (card_image_le (f := π))
      omega
    rw [hemp, measureReal_empty]; positivity
  · have hT_eq : T.card = r := by omega
    rw [show {π : ColorAssign n k | W ⊆ T.image π} =
        ((univ.filter fun π : ColorAssign n k ↦ W ⊆ T.image π : Finset _) : Set _) from by
          ext π; simp, colorAssignProb_real_finset]
    have hsub_eq : (univ.filter fun π : ColorAssign n k ↦ W ⊆ T.image π).card ≤
        (univ.filter fun g : Fin (k * n) ↪ Fin n × Fin k ↦
          (∀ a ∈ T, g a ∈ W) ∧ (∀ a ∉ T, g a ∉ W)).card :=
      card_le_card_of_injOn Equiv.toEmbedding (fun π hπ ↦ by
        have hWsub := (mem_filter.mp hπ).2
        have himg_eq : T.image π = W := Finset.eq_of_subset_of_card_le
          (fun x hx ↦ by
            by_contra hxW
            have hpos : 0 < (T.image π).card := card_pos.mpr ⟨x, hx⟩
            have h1 := Finset.card_le_card (subset_erase.mpr ⟨hWsub, hxW⟩)
            have h2 : (T.image π).card ≤ T.card := card_image_le
            rw [card_erase_of_mem hx] at h1
            omega)
          (by rw [Finset.card_image_of_injective _ π.injective, hT_eq, hW])
        have himg_eq' := himg_eq
        refine mem_filter.mpr ⟨Finset.mem_univ _, fun a ha ↦ himg_eq' ▸ mem_image_of_mem _ ha,
          fun a ha hm ↦ ?_⟩
        rw [← himg_eq'] at hm
        obtain ⟨b, hb, heq⟩ := mem_image.mp hm
        exact ha (π.injective heq ▸ hb))
        (fun _ _ _ _ h ↦ Equiv.toEmbedding_injective h)
    have hnum : (univ.filter fun π : ColorAssign n k ↦ W ⊆ T.image π).card ≤
        r.factorial * (k * n - r).factorial := by
      have hsp := card_filter_emb_split_le T W
      simp only [hT_eq, hW, Fintype.card_prod, Fintype.card_fin, mul_comm n k,
        Nat.descFactorial_self] at hsp
      exact hsub_eq.trans (by convert hsp)
    have hden : Fintype.card (ColorAssign n k) =
        (k * n).choose r * (r.factorial * (k * n - r).factorial) := by
      let e₀ : Fin n × Fin k ≃ Fin (k * n) := Fintype.equivOfCardEq (by simp [mul_comm])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e₀), Fintype.card_perm,
        Fintype.card_fin, ← Nat.choose_mul_factorial_mul_factorial hr, mul_assoc]
    have hfac_pos : (0 : ℝ) < ((r.factorial * (k * n - r).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    rw [hden, Nat.cast_mul]
    calc ((univ.filter fun π : ColorAssign n k ↦ W ⊆ T.image π).card : ℝ) /
          (((k * n).choose r : ℝ) * ((r.factorial * (k * n - r).factorial : ℕ) : ℝ))
        ≤ (((r.factorial * (k * n - r).factorial : ℕ) : ℝ)) /
            (((k * n).choose r : ℝ) * ((r.factorial * (k * n - r).factorial : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
      _ = 1 / (((k * n).choose r : ℕ) : ℝ) := by
          rw [mul_comm (((k * n).choose r : ℕ) : ℝ), ← div_div, div_self hfac_pos.ne']

private lemma nat_pow_le_choose_gen {N r : ℕ} (hr : r ≤ N) :
    N ^ r ≤ N.choose r * r ^ r := by
  have hfac : r.factorial = ∏ i ∈ range r, (r - i) := by
    induction r with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, ih (by omega), prod_range_succ', Nat.sub_zero, mul_comm]
      exact congrArg (· * (m + 1)) (prod_congr rfl fun _ _ ↦ by omega)
  have hr1 : N ^ r = ∏ _i ∈ range r, N := by simp
  have hr2 : r ^ r = ∏ _i ∈ range r, r := by simp
  have hprod : N ^ r * r.factorial ≤ r ^ r * N.descFactorial r := by
    rw [hfac, hr1, hr2, Nat.descFactorial_eq_prod_range, ← prod_mul_distrib, ← prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hi_lt : i < r := mem_range.mp hi
    zify [hi_lt.le, hi_lt.le.trans hr]; nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
  exact Nat.le_of_mul_le_mul_right (hprod.trans_eq (by ring)) (Nat.factorial_pos r)

private lemma large_general_extract {n k q ℓ' : ℕ} (hk : 3 ≤ k) (hn : k + 2 ≤ n) (hq : 0 < q)
    (hnq : n - 1 ≤ q) (h36 : 36 * (mZero n k + 1) ≤ n)
    (hℓ' : ℓ' ∈ Finset.Icc (n - mZero n k + 1) (n - 2)) {ω : ColouredOutConfig n k}
    (hexp : ∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n k →
      9 * m ≤ U.card → U.card ≤ n / 2 → k * m + k < outEdgeCutCount ω.1 U)
    (hdir : ∀ (U : Finset (Fin n)), 2 ≤ U.card → U.card ≤ n / 2 →
      k + 1 ≤ directedOutCutCount ω.1 U)
    (hbad : ω ∈ badColorEvent n k q (q + ℓ' - (n - 1)) hq) :
    q = n - 1 ∧ ∃ m ∈ Finset.Icc 1 (mZero n k), ∃ U ∈ (univ : Finset (Fin n)).powersetCard (m + 1),
      ∃ J ∈ (univ : Finset (Fin q)).powersetCard m,
      U ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokensGen (k * n) q hq J).image ω.2 := by
  classical
  rcases Finset.mem_Icc.mp hℓ' with ⟨hℓ'_lb, hℓ'_ub⟩
  have hℓ'_pos : 1 ≤ ℓ' := by omega
  have hm0_ge3 : 3 ≤ mZero n k := by omega
  let m := n - 1 - ℓ'
  have hm1 : 1 ≤ m := by omega
  have hmm0 : m ≤ mZero n k := by omega
  have hℓ_eq : q + ℓ' - (n - 1) = q - m := by omega
  obtain ⟨I, hIc, hcomp⟩ := hbad
  let H := (outGraph ω.1).restrict
    ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)))
  have hV_H : V(H) = Set.univ := by rw [vertexSet_restrict, vertexSet_outGraph]
  have _ : Finite V(H) := by rw [hV_H]; infer_instance
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcomp_lb : m + 2 ≤ H.componentCount := by
    change q - I.card + 2 ≤ H.componentCount at hcomp; rw [hIc, hℓ_eq] at hcomp; omega
  let J : Finset (Fin q) := Iᶜ
  have hJc : J.card = m := by rw [card_compl, Fintype.card_fin, hIc]; omega
  have hKJ_ub := card_colorTokensGen_le (by omega) hn hq hnq J
  rw [hJc] at hKJ_ub
  have hKJ_le : (colorTokensGen (k * n) q hq J).card ≤ k * m + k :=
    hKJ_ub.trans (Nat.add_le_add_left (by split_ifs <;> omega) _)
  let V_C (C : H.ConnectedComponent) : Finset (Fin n) := univ.filter fun v ↦ v ∈ V(C.1)
  have hVC_disj : ∀ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ → Disjoint (V_C C₁) (V_C C₂) :=
    fun C₁ C₂ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦ hne
      ((C₁.eq_connectedComponentOf (mem_filter.mp h1).2).trans
        (C₂.eq_connectedComponentOf (mem_filter.mp h2).2).symm)
  have hVC_ne : ∀ C : H.ConnectedComponent, 1 ≤ (V_C C).card := fun C ↦ by
    obtain ⟨v, hv⟩ := C.property.nonempty
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hVC_sum : ∑ C : H.ConnectedComponent, (V_C C).card = n := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun v : Fin n ↦ H.connectedComponentOf v (hV_H ▸ Set.mem_univ v))
      (s := (univ : Finset (Fin n))) (t := (univ : Finset H.ConnectedComponent))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [card_univ, Fintype.card_fin] at hpart
    calc ∑ C : H.ConnectedComponent, (V_C C).card
        = ∑ C : H.ConnectedComponent, (univ.filter fun v : Fin n ↦
            H.connectedComponentOf v (hV_H ▸ Set.mem_univ v) = C).card := by
          refine sum_congr rfl fun C _ ↦ congrArg card ?_
          ext v; simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hv ↦ (C.eq_connectedComponentOf hv).symm,
            fun hv ↦ hv ▸ mem_vertexSet_connectedComponentOf_self _⟩
      _ = n := hpart.symm
  have hbi_card (A : Finset H.ConnectedComponent) :
      (A.biUnion V_C).card = ∑ C ∈ A, (V_C C).card :=
    card_biUnion fun C₁ _ C₂ _ hne ↦ hVC_disj C₁ C₂ hne
  have hcut_A (A : Finset H.ConnectedComponent) :
      outEdgeCutCount ω.1 (A.biUnion V_C) ≤ (colorTokensGen (k * n) q hq J).card := by
    let W := A.biUnion V_C
    let Ecut := univ.filter fun e : Fin n × Fin k ↦
      (e.1 ∈ W ∧ outNeighbor ω.1 e.1 e.2 ∉ W) ∨ (e.1 ∉ W ∧ outNeighbor ω.1 e.1 e.2 ∈ W)
    have hsub : Ecut.image ω.2.symm ⊆ colorTokensGen (k * n) q hq J := by
      rintro i hi; obtain ⟨e, he, rfl⟩ := mem_image.mp hi
      refine mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr fun hcolI ↦ ?_⟩
      have he_H : H.IsLink e e.1 (outNeighbor ω.1 e.1 e.2) := by
        rw [restrict_isLink]
        exact ⟨mem_colorEdges_iff.mpr ⟨by simp [edgeSet_outGraph], by
          simpa [colouredOutColoring_def] using hcolI⟩,
          (outGraph_isLink ω.1 e e.1 _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      have hreach : H.Reachable e.1 (outNeighbor ω.1 e.1 e.2) := he_H.reachable
      have hmem_same : ∀ C : H.ConnectedComponent,
          e.1 ∈ V_C C ↔ outNeighbor ω.1 e.1 e.2 ∈ V_C C := fun C ↦ by
        simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h1 ↦ (C.eq_connectedComponentOf h1 ▸
            (mem_vertexSet_connectedComponentOf_iff (hV_H ▸ Set.mem_univ _)).mpr hreach),
          fun h2 ↦ (C.eq_connectedComponentOf h2 ▸
            (mem_vertexSet_connectedComponentOf_iff (hV_H ▸ Set.mem_univ _)).mpr hreach.symm)⟩
      have hW_iff : e.1 ∈ W ↔ outNeighbor ω.1 e.1 e.2 ∈ W := by
        simp only [W, Finset.mem_biUnion]
        exact ⟨fun ⟨C, hCA, hC1⟩ ↦ ⟨C, hCA, (hmem_same C).mp hC1⟩,
          fun ⟨C, hCA, hC2⟩ ↦ ⟨C, hCA, (hmem_same C).mpr hC2⟩⟩
      rcases (mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hW_iff.mp h1)
      · exact h1 (hW_iff.mpr h2)
    rw [outEdgeCutCount_def]
    calc Ecut.card = (Ecut.image ω.2.symm).card :=
          (Finset.card_image_of_injective _ ω.2.symm.injective).symm
      _ ≤ (colorTokensGen (k * n) q hq J).card := Finset.card_le_card hsub
  have hexists_big : ∃ C₁ : H.ConnectedComponent, n / 2 < (V_C C₁).card := by
    by_contra hno; push Not at hno
    have hlt9 : ∀ C : H.ConnectedComponent, (V_C C).card < 9 * m := fun C ↦ by
      by_contra hge; push Not at hge
      have hcut : outEdgeCutCount ω.1 (V_C C) ≤ (colorTokensGen (k * n) q hq J).card := by
        simpa [Finset.biUnion_singleton] using hcut_A {C}
      have hexpC := hexp m (V_C C) hm1 hmm0 hge (hno C)
      omega
    let S_A : Finset (Finset H.ConnectedComponent) :=
      (Finset.univ : Finset H.ConnectedComponent).powerset.filter
        fun A ↦ (A.biUnion V_C).card < 9 * m
    have hSA_ne : S_A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
      simp only [Finset.biUnion_empty, Finset.card_empty]; omega⟩⟩
    obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := exists_max_image S_A Finset.card hSA_ne
    have hA₀_card : (A₀.biUnion V_C).card < 9 * m := (mem_filter.mp hA₀_mem).2
    have hA₀_ne_univ : A₀ ≠ Finset.univ := fun h ↦ by
      rw [h, hbi_card, hVC_sum] at hA₀_card; omega
    obtain ⟨C₀, hC₀⟩ : ∃ C₀ : H.ConnectedComponent, C₀ ∉ A₀ := by
      by_contra hall; push Not at hall; exact hA₀_ne_univ (eq_univ_of_forall hall)
    have hnot_ins : insert C₀ A₀ ∉ S_A := fun hmem ↦ by
      have := hA₀_max _ hmem; rw [card_insert_of_notMem hC₀] at this; omega
    have hge9 : 9 * m ≤ ((insert C₀ A₀).biUnion V_C).card := by
      by_contra hlt
      exact hnot_ins (mem_filter.mpr ⟨mem_powerset.mpr (Finset.subset_univ _), not_le.mp hlt⟩)
    have hle_half : ((insert C₀ A₀).biUnion V_C).card ≤ n / 2 := by
      rw [Finset.biUnion_insert, card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
        obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv2
        exact Finset.disjoint_left.mp (hVC_disj C₀ C fun h ↦ hC₀ (h ▸ hC)) hv1 hvC)]
      have := hlt9 C₀; omega
    have hexp_ins := hexp m ((insert C₀ A₀).biUnion V_C) hm1 hmm0 hge9 hle_half
    have hcut_ins := hcut_A (insert C₀ A₀)
    omega
  obtain ⟨C₁, hC₁_big⟩ := hexists_big
  let Cs_rem : Finset H.ConnectedComponent := Finset.univ.erase C₁
  let U : Finset (Fin n) := Cs_rem.biUnion V_C
  have hU_compl : U = (V_C C₁)ᶜ := by
    ext v; simp only [U, Cs_rem, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_compl, V_C, Finset.mem_filter, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨C, hne, hvC⟩ hC1
      exact hne ((C.eq_connectedComponentOf hvC).trans (C₁.eq_connectedComponentOf hC1).symm)
    · intro hvC1
      exact ⟨H.connectedComponentOf v (hV_H ▸ Set.mem_univ v),
        fun heq ↦ hvC1 (heq ▸ mem_vertexSet_connectedComponentOf_self _),
        mem_vertexSet_connectedComponentOf_self _⟩
  have hU_card_half : U.card ≤ n / 2 := by
    rw [hU_compl, card_compl, Fintype.card_fin]; omega
  have hU_lt9 : U.card < 9 * m := by
    by_contra hge; push Not at hge
    have hexpU := hexp m U hm1 hmm0 hge hU_card_half
    have hcutU : outEdgeCutCount ω.1 U ≤ (colorTokensGen (k * n) q hq J).card := hcut_A Cs_rem
    omega
  have hCs_rem_card : m + 1 ≤ Cs_rem.card := by
    rw [card_erase_of_mem (Finset.mem_univ C₁), card_univ, ← Nat.card_eq_fintype_card,
      ← componentCount_def]; omega
  let cutSlots (C : H.ConnectedComponent) : Finset (Fin n × Fin k) :=
    univ.filter fun e : Fin n × Fin k ↦ e.1 ∈ V_C C ∧ outNeighbor ω.1 e.1 e.2 ∉ V_C C
  have hcut_disj : ∀ C_a ∈ Cs_rem, ∀ C_b ∈ Cs_rem, C_a ≠ C_b →
      Disjoint (cutSlots C_a) (cutSlots C_b) := fun C_a _ C_b _ hne ↦
    Finset.disjoint_left.mpr fun e ha hb ↦ hVC_disj C_a C_b hne |> fun hd ↦
      Finset.disjoint_left.mp hd (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
  have hcut_all_sub : (Cs_rem.biUnion cutSlots).image ω.2.symm ⊆ colorTokensGen (k * n) q hq J := by
    rintro i hi; obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
    obtain ⟨he1, he2⟩ := (mem_filter.mp heC).2
    refine mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr fun hcolI ↦ ?_⟩
    have he_H : H.IsLink e e.1 (outNeighbor ω.1 e.1 e.2) := by
      rw [restrict_isLink]
      exact ⟨mem_colorEdges_iff.mpr ⟨by simp [edgeSet_outGraph], by
        simpa [colouredOutColoring_def] using hcolI⟩,
        (outGraph_isLink ω.1 e e.1 _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    have hC_eq : C = H.connectedComponentOf e.1 (hV_H ▸ Set.mem_univ _) :=
      C.eq_connectedComponentOf (mem_filter.mp he1).2
    exact he2 (mem_filter.mpr ⟨Finset.mem_univ _, hC_eq ▸
      (mem_vertexSet_connectedComponentOf_iff _).mpr he_H.reachable⟩)
  have hsum_dir : ∑ C ∈ Cs_rem, directedOutCutCount ω.1 (V_C C) ≤
      (colorTokensGen (k * n) q hq J).card := by
    have h1 : ∑ C ∈ Cs_rem, directedOutCutCount ω.1 (V_C C) = (Cs_rem.biUnion cutSlots).card := by
      rw [card_biUnion fun C_a ha C_b hb hne ↦ hcut_disj C_a ha C_b hb hne]
      exact sum_congr rfl fun C _ ↦ (directedOutCutCount_def ω.1 (V_C C)).symm
    rw [h1, ← Finset.card_image_of_injective (Cs_rem.biUnion cutSlots) ω.2.symm.injective]
    exact Finset.card_le_card hcut_all_sub
  let Singles := Cs_rem.filter fun C ↦ (V_C C).card = 1
  let NonSingles := Cs_rem.filter fun C ↦ 2 ≤ (V_C C).card
  have hpart_rem : Cs_rem.card = Singles.card + NonSingles.card := by
    rw [← card_filter_add_card_filter_not (s := Cs_rem) (p := fun C ↦ (V_C C).card = 1)]
    congr 2; ext C; simp only [NonSingles, mem_filter]
    exact ⟨fun ⟨hC, hne⟩ ↦ ⟨hC, by have := hVC_ne C; omega⟩,
      fun ⟨hC, hge2⟩ ↦ ⟨hC, by omega⟩⟩
  have hdir_sum_lb : k * Cs_rem.card + NonSingles.card ≤
      ∑ C ∈ Cs_rem, directedOutCutCount ω.1 (V_C C) := by
    have hsplit : ∑ C ∈ Cs_rem, directedOutCutCount ω.1 (V_C C) =
        ∑ C ∈ Singles, directedOutCutCount ω.1 (V_C C) +
        ∑ C ∈ NonSingles, directedOutCutCount ω.1 (V_C C) := by
      rw [← sum_filter_add_sum_filter_not (s := Cs_rem) (p := fun C ↦ (V_C C).card = 1)]
      congr 1
      refine sum_congr ?_ (fun _ _ ↦ rfl)
      ext C; simp only [NonSingles, mem_filter]
      exact ⟨fun ⟨hC, hne⟩ ↦ ⟨hC, by have := hVC_ne C; omega⟩,
        fun ⟨hC, h2⟩ ↦ ⟨hC, by omega⟩⟩
    have hs_eq : ∑ C ∈ Singles, directedOutCutCount ω.1 (V_C C) = k * Singles.card := by
      calc ∑ C ∈ Singles, directedOutCutCount ω.1 (V_C C)
          = ∑ _C ∈ Singles, k := sum_congr rfl fun C hC ↦ by
            obtain ⟨v, hv⟩ := card_eq_one.mp (mem_filter.mp hC).2
            rw [hv]; exact directedOutCutCount_singleton ω.1 v
        _ = k * Singles.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hns_ge :
        (k + 1) * NonSingles.card ≤ ∑ C ∈ NonSingles, directedOutCutCount ω.1 (V_C C) := by
      calc (k + 1) * NonSingles.card = ∑ _C ∈ NonSingles, (k + 1) := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ NonSingles, directedOutCutCount ω.1 (V_C C) := sum_le_sum fun C hC ↦ by
            have hsubU : V_C C ⊆ U := subset_biUnion_of_mem V_C (mem_filter.mp hC).1
            exact hdir (V_C C) (mem_filter.mp hC).2
              ((Finset.card_le_card hsubU).trans hU_card_half)
    rw [hsplit, hs_eq, hpart_rem]; nlinarith
  have hkm_eq : k * (m + 1) ≤ (colorTokensGen (k * n) q hq J).card :=
    (Nat.mul_le_mul_left k hCs_rem_card).trans
      ((Nat.le_add_right _ _).trans (hdir_sum_lb.trans hsum_dir))
  have hns_zero : NonSingles.card = 0 := by
    have h1 : k * (m + 1) + NonSingles.card ≤ k * m + k :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left k hCs_rem_card) _).trans
        (hdir_sum_lb.trans (hsum_dir.trans hKJ_le))
    rw [mul_add, mul_one] at h1; omega
  have hCs_rem_eq : Cs_rem.card = m + 1 := by
    have h1 : k * Cs_rem.card ≤ k * m + k := (Nat.le_add_right _ _).trans
      (hdir_sum_lb.trans (hsum_dir.trans hKJ_le))
    have h2 : Cs_rem.card ≤ m + 1 := Nat.le_of_mul_le_mul_left
      (h1.trans_eq (by ring : k * m + k = k * (m + 1))) (by omega)
    omega
  have hall_single : ∀ C ∈ Cs_rem, (V_C C).card = 1 := fun C hC ↦ by
    have hnot : C ∉ NonSingles := fun hm ↦ by
      have := card_pos.mpr ⟨C, hm⟩; omega
    have hnot2 : ¬ 2 ≤ (V_C C).card := fun h2 ↦ hnot (mem_filter.mpr ⟨hC, h2⟩)
    have := hVC_ne C; omega
  have hU_card : U.card = m + 1 := by
    rw [hbi_card]
    calc ∑ C ∈ Cs_rem, (V_C C).card = ∑ _C ∈ Cs_rem, 1 := sum_congr rfl hall_single
      _ = Cs_rem.card := by simp
      _ = m + 1 := hCs_rem_eq
  have hq_eq : q = n - 1 := by
    by_contra hne
    have hnq_le : n ≤ q := by omega
    simp only [hnq_le, ↓reduceIte, add_zero] at hKJ_ub
    have h1 : k * (m + 1) ≤ k * m := hkm_eq.trans hKJ_ub
    rw [mul_add, mul_one] at h1; omega
  refine ⟨hq_eq, m, Finset.mem_Icc.mpr ⟨hm1, hmm0⟩, U,
    mem_powersetCard.mpr ⟨Finset.subset_univ _, hU_card⟩,
    J, mem_powersetCard.mpr ⟨Finset.subset_univ _, hJc⟩, fun ⟨v, j⟩ hvj ↦ ?_⟩
  obtain ⟨C, hC_rem, hvC⟩ := Finset.mem_biUnion.mp (mem_product.mp hvj).1
  have hC_card1 := hall_single C hC_rem
  obtain ⟨u, hu⟩ := card_eq_one.mp hC_card1
  have hvu : v = u := by simpa [hu] using hvC
  have hv_cut : (v, j) ∈ cutSlots C := mem_filter.mpr ⟨Finset.mem_univ _, hvC, fun hmem ↦ by
    have : outNeighbor ω.1 v j = v := by simpa [hu, hvu] using hmem
    exact outNeighbor_ne ω.1 v j this⟩
  have hi_mem := hcut_all_sub (mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨C, hC_rem, hv_cut⟩))
  exact mem_image.mpr ⟨ω.2.symm (v, j), hi_mem, by simp⟩

private lemma large_general_prob_le {n k q : ℕ} (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    (hq : 0 < q) (hnq : n - 1 ≤ q) (h36 : 36 * (mZero n k + 1) ≤ n) :
    (colouredOutProb n k).real (⋃ ℓ' ∈ Finset.Icc (n - mZero n k + 1) (n - 2),
        badColorEvent n k q (q + ℓ' - (n - 1)) hq \
          badColorEvent n k q (q + ℓ' - (n - 1) - 1) hq) ≤
      (1 - (kOutProb n k).real {S : OutChoice n k |
          (∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n k →
            9 * m ≤ U.card → U.card ≤ n / 2 → k * m + k < outEdgeCutCount S U) ∧
          (∀ U : Finset (Fin n), 2 ≤ U.card → U.card ≤ n / 2 →
            k + 1 ≤ directedOutCutCount S U)}) +
        Real.exp 2 * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
  classical
  have hnk : k ≤ n - 1 := by omega
  have : IsProbabilityMeasure (colouredOutProb n k) := isProbabilityMeasure_colouredOutProb hnk
  have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb hnk
  have : IsProbabilityMeasure (colorAssignProb n k) := isProbabilityMeasure_colorAssignProb n k
  let Bad := ⋃ ℓ' ∈ Finset.Icc (n - mZero n k + 1) (n - 2),
    badColorEvent n k q (q + ℓ' - (n - 1)) hq \ badColorEvent n k q (q + ℓ' - (n - 1) - 1) hq
  let GoodG : Set (OutChoice n k) := {S |
    (∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n k →
      9 * m ≤ U.card → U.card ≤ n / 2 → k * m + k < outEdgeCutCount S U) ∧
    (∀ U : Finset (Fin n), 2 ≤ U.card → U.card ≤ n / 2 → k + 1 ≤ directedOutCutCount S U)}
  have h1_cyc : (colouredOutProb n k).real {ω : ColouredOutConfig n k | ω.1 ∉ GoodG} =
      1 - (kOutProb n k).real GoodG := by
    rw [colouredOutProb_real_fst hnk (fun S ↦ S ∉ GoodG),
      show {S : OutChoice n k | S ∉ GoodG} = GoodGᶜ from rfl,
      measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  by_cases hq_eq : q = n - 1
  · let ColBad : Set (ColorAssign n k) :=
      ⋃ m ∈ Finset.Icc 1 (mZero n k),
      ⋃ U ∈ (univ : Finset (Fin n)).powersetCard (m + 1),
      ⋃ J ∈ (univ : Finset (Fin q)).powersetCard m,
        {π : ColorAssign n k |
          U ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokensGen (k * n) q hq J).image π}
    have hsub : Bad ⊆ {ω : ColouredOutConfig n k | ω.1 ∉ GoodG} ∪
        {ω : ColouredOutConfig n k | ω.2 ∈ ColBad} := fun ω hω ↦ by
      by_cases hg : ω.1 ∈ GoodG
      · right; obtain ⟨ℓ', hℓ', hbad_ℓ, _⟩ := Set.mem_iUnion₂.mp hω
        obtain ⟨-, m, hm, U, hU, J, hJ, hW⟩ :=
          large_general_extract hk hn hq hnq h36 hℓ' hg.1 hg.2 hbad_ℓ
        exact Set.mem_biUnion hm (Set.mem_biUnion hU (Set.mem_biUnion hJ hW))
      · exact Or.inl hg
    have h2_snd : (colouredOutProb n k).real {ω : ColouredOutConfig n k | ω.2 ∈ ColBad} =
        (colorAssignProb n k).real ColBad := by
      have hCol_rhs : (colorAssignProb n k).real ColBad =
          ((univ.filter fun π : ColorAssign n k ↦ π ∈ ColBad).card : ℝ) /
            (Fintype.card (ColorAssign n k) : ℝ) := by
        convert colorAssignProb_real_finset n k (univ.filter fun π : ColorAssign n k ↦ π ∈ ColBad)
        ext π; simp
      rw [colouredOutProb_real_setOf hnk, hCol_rhs,
        show (univ.filter fun ω : ColouredOutConfig n k ↦ ω.2 ∈ ColBad) =
          (univ : Finset (OutChoice n k)) ×ˢ (univ.filter fun π : ColorAssign n k ↦ π ∈ ColBad)
          from by ext ⟨_, _⟩; simp,
        card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, card_univ]
      exact mul_div_mul_left _ _
        (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr (nonempty_outChoice hnk)).ne')
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hCol_le : (colorAssignProb n k).real ColBad ≤
        Real.exp 2 * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
      have hm_term : ∀ m ∈ Finset.Icc 1 (mZero n k),
          ∑ U ∈ (univ : Finset (Fin n)).powersetCard (m + 1),
          ∑ J ∈ (univ : Finset (Fin q)).powersetCard m,
          (colorAssignProb n k).real {π : ColorAssign n k |
            U ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokensGen (k * n) q hq J).image π} ≤
          Real.exp 2 * (1 / 4 : ℝ) ^ m * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
        intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmm0⟩
        have hm1_le_n : m + 1 ≤ n := by omega
        have hkm1_le : k * (m + 1) ≤ k * n := Nat.mul_le_mul_left k hm1_le_n
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h_each : ∀ U ∈ (univ : Finset (Fin n)).powersetCard (m + 1),
            ∀ J ∈ (univ : Finset (Fin q)).powersetCard m,
            (colorAssignProb n k).real {π : ColorAssign n k |
              U ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokensGen (k * n) q hq J).image π} ≤
              1 / (((k * n).choose (k * (m + 1)) : ℕ) : ℝ) := fun U hU J hJ ↦ by
          have hUc : (U ×ˢ (univ : Finset (Fin k))).card = k * (m + 1) := by
            rw [card_product, (mem_powersetCard.mp hU).2, card_univ, Fintype.card_fin, mul_comm]
          have hTc := card_colorTokensGen_le (by omega) hn hq hnq J
          rw [(mem_powersetCard.mp hJ).2] at hTc
          have hnq_not : ¬ n ≤ q := by omega
          simp only [hnq_not, ↓reduceIte] at hTc
          exact colorAssign_exact_prob_le hkm1_le _ _ hUc hTc
        have hsum_UJ : ∑ U ∈ (univ : Finset (Fin n)).powersetCard (m + 1),
              ∑ J ∈ (univ : Finset (Fin q)).powersetCard m,
              (colorAssignProb n k).real {π : ColorAssign n k |
                U ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokensGen (k * n) q hq J).image π} ≤
            (n.choose (m + 1) : ℝ) * (n.choose m : ℝ) /
              (((k * n).choose (k * (m + 1)) : ℕ) : ℝ) := by
          calc _ ≤ ∑ _U ∈ (univ : Finset (Fin n)).powersetCard (m + 1),
                  ∑ _J ∈ (univ : Finset (Fin q)).powersetCard m,
                  (1 / (((k * n).choose (k * (m + 1)) : ℕ) : ℝ)) :=
                sum_le_sum fun U hU ↦ sum_le_sum fun J hJ ↦ h_each U hU J hJ
            _ = (n.choose (m + 1) : ℝ) * (q.choose m : ℝ) /
                  (((k * n).choose (k * (m + 1)) : ℕ) : ℝ) := by
                rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, card_powersetCard,
                  card_powersetCard, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
                ring
            _ ≤ (n.choose (m + 1) : ℝ) * (n.choose m : ℝ) /
                  (((k * n).choose (k * (m + 1)) : ℕ) : ℝ) := by
                gcongr; omega
        have hc1 : (n.choose (m + 1) : ℝ) ≤ (Real.exp 1 * (n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) :=
          nat_choose_le_exp_pow n (m + 1) (by omega)
        have hc2 : (n.choose m : ℝ) ≤
            Real.exp 1 * (Real.exp 1 * (n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m := by
          have h0 := nat_choose_le_exp_pow n m hm1
          have hrat : (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m =
              (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m *
                (Real.exp 1 * (n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m := by
            rw [← mul_pow]; congr 1; field_simp [hm_pos.ne', hm1_pos.ne']
          have hm1m : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
            have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
              push_cast; field_simp [hm_pos.ne']
            rw [h1]
            refine (pow_le_pow_left₀ (by positivity)
              (add_comm (1 : ℝ) _ ▸ Real.add_one_le_exp (1 / (m : ℝ))) m).trans_eq ?_
            rw [← Real.exp_nat_mul]; congr 1; field_simp [hm_pos.ne']
          calc (n.choose m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := h0
            _ = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m *
                  (Real.exp 1 * (n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m := hrat
            _ ≤ Real.exp 1 * (Real.exp 1 * (n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m := by gcongr
        have hc3 : (((n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (k * (m + 1))) ≤
            ((k * n).choose (k * (m + 1)) : ℝ) := by
          have hnat := nat_pow_le_choose_gen hkm1_le
          have hcast : ((k * n : ℕ) : ℝ) ^ (k * (m + 1)) ≤
              ((k * n).choose (k * (m + 1)) : ℝ) * ((k * (m + 1) : ℕ) : ℝ) ^ (k * (m + 1)) := by
            exact_mod_cast hnat
          rw [div_pow, div_le_iff₀ (pow_pos hm1_pos _)]
          have hdivk : ((k * n : ℕ) : ℝ) ^ (k * (m + 1)) =
              ((k : ℝ) ^ (k * (m + 1))) * (n : ℝ) ^ (k * (m + 1)) := by
            rw [Nat.cast_mul, mul_pow]
          have hdivk2 : ((k * (m + 1) : ℕ) : ℝ) ^ (k * (m + 1)) =
              ((k : ℝ) ^ (k * (m + 1))) * ((m + 1 : ℕ) : ℝ) ^ (k * (m + 1)) := by
            rw [Nat.cast_mul, mul_pow]
          rw [hdivk, hdivk2] at hcast
          have hkpow_pos : (0 : ℝ) < (k : ℝ) ^ (k * (m + 1)) := by positivity
          have hcast2 : (k : ℝ) ^ (k * (m + 1)) * (n : ℝ) ^ (k * (m + 1)) ≤
              (k : ℝ) ^ (k * (m + 1)) * (((k * n).choose (k * (m + 1)) : ℝ) *
                ((m + 1 : ℕ) : ℝ) ^ (k * (m + 1))) := by linarith
          exact le_of_mul_le_mul_left hcast2 hkpow_pos
        have hpow_m_le : (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k * (m + 1) - (2 * m + 1)) ≤
            (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (m + 2) := by
          refine pow_le_pow_of_le_one (by positivity)
            ((div_le_one hn_pos).mpr (by exact_mod_cast hm1_le_n)) ?_
          have h3 : 3 * (m + 1) ≤ k * (m + 1) := Nat.mul_le_mul_right _ hk
          omega
        have hexp_36 : Real.exp 1 ^ 2 * (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / 4 := by
          have he2 : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
          have h32 : 32 * ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : 32 * (m + 1) ≤ n)
          rw [← mul_div_assoc, div_le_div_iff₀ hn_pos (by norm_num)]; nlinarith
        have hm0_cmp : ((m + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ) := by
          gcongr
        refine hsum_UJ.trans ?_
        calc (n.choose (m + 1) : ℝ) * (n.choose m : ℝ) / (((k * n).choose (k * (m + 1)) : ℕ) : ℝ)
            ≤ ((Real.exp 1 * (n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) *
                (Real.exp 1 * (Real.exp 1 * (n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m)) /
                (((n : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (k * (m + 1))) := by gcongr
          _ = Real.exp 1 ^ 2 * (Real.exp 1 ^ 2) ^ m *
                (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k * (m + 1) - (2 * m + 1)) := by
              have h3 : 3 * (m + 1) ≤ k * (m + 1) := Nat.mul_le_mul_right _ hk
              have h_add : (2 * m + 1) + (k * (m + 1) - (2 * m + 1)) = k * (m + 1) :=
                Nat.add_sub_cancel' (by omega)
              let x : ℝ := (n : ℝ) / ((m + 1 : ℕ) : ℝ)
              have hx_pos : 0 < x := div_pos hn_pos hm1_pos
              have hx_inv : 1 / x ^ (k * (m + 1) - (2 * m + 1)) =
                  (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k * (m + 1) - (2 * m + 1)) := by
                dsimp [x]; rw [one_div, ← inv_pow, inv_div]
              have h_exp : Real.exp 1 ^ (m + 1) * (Real.exp 1 * Real.exp 1 ^ m) =
                  Real.exp 1 ^ 2 * (Real.exp 1 ^ 2) ^ m := by
                rw [← pow_mul]; ring
              rw [show Real.exp 1 * (n : ℝ) / ((m + 1 : ℕ) : ℝ) = Real.exp 1 * x by
                dsimp [x]; ring]
              change (Real.exp 1 * x) ^ (m + 1) * (Real.exp 1 * (Real.exp 1 * x) ^ m) /
                  x ^ (k * (m + 1)) = _
              rw [mul_pow, mul_pow]
              conv_lhs => rw [← h_add, pow_add x (2 * m + 1)]
              have hx2m1 : x ^ (m + 1) * x ^ m = x ^ (2 * m + 1) := by
                rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring]
              calc Real.exp 1 ^ (m + 1) * x ^ (m + 1) * (Real.exp 1 * (Real.exp 1 ^ m * x ^ m)) /
                    (x ^ (2 * m + 1) * x ^ (k * (m + 1) - (2 * m + 1)))
                  = ((Real.exp 1 ^ (m + 1) * (Real.exp 1 * Real.exp 1 ^ m)) *
                      (1 / x ^ (k * (m + 1) - (2 * m + 1)))) * x ^ (2 * m + 1) /
                      x ^ (2 * m + 1) := by
                    rw [← hx2m1]; ring
                _ = (Real.exp 1 ^ 2 * (Real.exp 1 ^ 2) ^ m) *
                      (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k * (m + 1) - (2 * m + 1)) := by
                    rw [h_exp, hx_inv, mul_div_cancel_right₀ _ (pow_pos hx_pos _).ne']
          _ ≤ Real.exp 1 ^ 2 * (Real.exp 1 ^ 2) ^ m *
                (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (m + 2) := by gcongr
          _ = Real.exp 1 ^ 2 * (Real.exp 1 ^ 2 * (((m + 1 : ℕ) : ℝ) / (n : ℝ))) ^ m *
                (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
              rw [pow_add (((m + 1 : ℕ) : ℝ) / (n : ℝ)) m 2, mul_pow]; ring
          _ ≤ Real.exp 2 * (1 / 4 : ℝ) ^ m * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
              have hexp2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
              rw [← hexp2]; gcongr
      have hgeom : ∑ m ∈ Finset.Icc 1 (mZero n k), (1 / 4 : ℝ) ^ m ≤ 1 := by
        have hsub : ∀ N : ℕ, (3 / 4 : ℝ) * ∑ m ∈ Finset.range N, (1 / 4 : ℝ) ^ m =
            1 - (1 / 4 : ℝ) ^ N := fun N ↦ by
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
        have hstep := hsub (mZero n k + 1)
        have hsplit : 1 + ∑ m ∈ Finset.Icc 1 (mZero n k), (1 / 4 : ℝ) ^ m =
            ∑ m ∈ Finset.range (mZero n k + 1), (1 / 4 : ℝ) ^ m := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _)]
          simp only [pow_zero]; congr 1
        rw [← hsplit] at hstep
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (mZero n k + 1)]
      calc (colorAssignProb n k).real ColBad
          ≤ ∑ m ∈ Finset.Icc 1 (mZero n k),
              ∑ U ∈ (univ : Finset (Fin n)).powersetCard (m + 1),
              ∑ J ∈ (univ : Finset (Fin q)).powersetCard m,
              (colorAssignProb n k).real {π : ColorAssign n k |
                U ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokensGen (k * n) q hq J).image π} := by
            refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
            exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun U _ ↦
              measureReal_biUnion_finset_le _ _)
        _ ≤ ∑ m ∈ Finset.Icc 1 (mZero n k),
              Real.exp 2 * (1 / 4 : ℝ) ^ m * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 :=
            sum_le_sum hm_term
        _ = (Real.exp 2 * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2) *
              ∑ m ∈ Finset.Icc 1 (mZero n k), (1 / 4 : ℝ) ^ m := by rw [Finset.mul_sum]; ring_nf
        _ ≤ (Real.exp 2 * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2) * 1 := by gcongr
        _ = Real.exp 2 * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := mul_one _
    have hunion :=
      (measureReal_mono (μ := colouredOutProb n k) hsub (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
    rw [h1_cyc, h2_snd] at hunion; linarith [hCol_le]
  · have hsub : Bad ⊆ {ω : ColouredOutConfig n k | ω.1 ∉ GoodG} := fun ω hω hg ↦ by
      obtain ⟨ℓ', hℓ', hbad_ℓ, _⟩ := Set.mem_iUnion₂.mp hω
      exact hq_eq (large_general_extract hk hn hq hnq h36 hℓ' hg.1 hg.2 hbad_ℓ).1
    have hle := (measureReal_mono hsub (measure_ne_top _ _)).trans_eq h1_cyc
    linarith [show 0 ≤ Real.exp 2 * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 by positivity]

/-- Uniformly over all $q$ with $n - 1 \le q < k n$ (for fixed $k \ge 3$), the probability in
$G_{k, q}(n)$ of the union of minimal bad-colour events $\mathcal{A}_{q + \ell' - (n - 1)} \setminus
\mathcal{A}_{q + \ell' - (n - 1) - 1}$ across the generalized large regime
$n - m_0(n, k) + 1 \le \ell' \le n - 2$ tends to $0$ as $n \to \infty$. -/
theorem large_regime_general_tendsto_zero (k : ℕ) (hk : 3 ≤ k) : Filter.Tendsto
    (fun n : ℕ ↦ sSup {p : ℝ | ∃ (q : ℕ) (hq : 0 < q), n - 1 ≤ q ∧ q < k * n ∧
      p = (colouredOutProb n k).real
        (⋃ ℓ' ∈ Finset.Icc (n - mZero n k + 1) (n - 2),
          badColorEvent n k q (q + ℓ' - (n - 1)) hq \
            badColorEvent n k q (q + ℓ' - (n - 1) - 1) hq)})
    Filter.atTop (nhds 0) := by
  have hexp_good : Whp fun n ↦ (kOutProb n k).real {S : OutChoice n k |
      (∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n k →
        9 * m ≤ U.card → U.card ≤ n / 2 → k * m + k < outEdgeCutCount S U) ∧
      (∀ U : Finset (Fin n), 2 ≤ U.card → U.card ≤ n / 2 →
        k + 1 ≤ directedOutCutCount S U)} := by
    have hprob : ∀ᶠ n : ℕ in Filter.atTop, IsProbabilityMeasure (kOutProb n k) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      exact isProbabilityMeasure_kOutProb (by omega)
    have hboth := Whp.and_prob (fun n ↦ kOutProb n k) hprob
      (Filter.Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete)
      (expansion_small_sets_whp k (by omega)) (directedOutCutCount_ge_k_add_one_whp k hk)
    refine hboth.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    congr 1
  have h1_good : Tendsto (fun n : ℕ ↦ 1 - (kOutProb n k).real {S : OutChoice n k |
      (∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n k →
        9 * m ≤ U.card → U.card ≤ n / 2 → k * m + k < outEdgeCutCount S U) ∧
      (∀ U : Finset (Fin n), 2 ≤ U.card → U.card ≤ n / 2 →
        k + 1 ≤ directedOutCutCount S U)}) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hexp_good
  have hm0_div : Tendsto (fun n : ℕ ↦ ((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := (mZero_div_tendsto_zero k (by omega)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    push_cast; rw [add_div]
  have hcol_tend : Tendsto (fun n : ℕ ↦
      Real.exp 2 * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (hm0_div.pow 2)
  have hsum0 : Tendsto (fun n : ℕ ↦ (1 - (kOutProb n k).real {S : OutChoice n k |
      (∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n k →
        9 * m ≤ U.card → U.card ≤ n / 2 → k * m + k < outEdgeCutCount S U) ∧
      (∀ U : Finset (Fin n), 2 ≤ U.card → U.card ≤ n / 2 →
        k + 1 ≤ directedOutCutCount S U)}) +
      Real.exp 2 * (((mZero n k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    simpa only [add_zero] using h1_good.add hcol_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0 ?_ ?_
  · filter_upwards [eventually_ge_atTop (k + 2)] with n hn
    have : IsProbabilityMeasure (colouredOutProb n k) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    refine le_trans measureReal_nonneg (le_csSup ⟨1, ?_⟩ ⟨n, by omega, by omega, by nlinarith, rfl⟩)
    rintro p ⟨q, hq, -, -, rfl⟩; exact measureReal_le_one
  · filter_upwards [eventually_ge_atTop (k + 2),
      hm0_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 36))]
      with n hn hm0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h36 : 36 * (mZero n k + 1) ≤ n := by
      have : ((mZero n k + 1 : ℕ) : ℝ) < (1 / 36 : ℝ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hm0
      exact_mod_cast (by linarith : 36 * ((mZero n k + 1 : ℕ) : ℝ) ≤ (n : ℝ))
    have : IsProbabilityMeasure (colouredOutProb n k) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    refine csSup_le ⟨_, ⟨n, by omega, by omega, by nlinarith, rfl⟩⟩ ?_
    rintro p ⟨q, hq, hnq, -, rfl⟩
    exact large_general_prob_le hk hn hq hnq h36

/-- For every fixed $k \ge 3$ and colour sequence $q(n)$ satisfying $n - 1 \le q(n) < k n$
eventually, w.h.p. $G_{k, q(n)}(n)$ avoids $\bigcup_{\ell' = n - m_0(n, k) + 1}^{n - 2}
(\mathcal{A}_{q(n) + \ell' - (n - 1)} \setminus \mathcal{A}_{q(n) + \ell' - (n - 1) - 1})$. -/
theorem not_mem_badColorEvent_large_general_whp (k : ℕ) (hk : 3 ≤ k) (qn : ℕ → ℕ)
    (hqn : ∀ n, 0 < qn n) (hq_range : ∀ᶠ n in Filter.atTop, n - 1 ≤ qn n ∧ qn n < k * n) :
    Whp fun n ↦ (colouredOutProb n k).real
      (⋃ ℓ' ∈ Finset.Icc (n - mZero n k + 1) (n - 2),
        badColorEvent n k (qn n) (qn n + ℓ' - (n - 1)) (hqn n) \
          badColorEvent n k (qn n) (qn n + ℓ' - (n - 1) - 1) (hqn n))ᶜ := by
  apply Whp.of_one_sub_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (large_regime_general_tendsto_zero k hk) ?_ ?_
  · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (colouredOutProb n k) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    exact sub_nonneg.mpr measureReal_le_one
  · filter_upwards [eventually_ge_atTop (k + 1), hq_range] with n hn ⟨hnq, hqk⟩
    have : IsProbabilityMeasure (colouredOutProb n k) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    rw [measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one, sub_sub_cancel]
    refine le_csSup ⟨1, ?_⟩ ⟨qn n, hqn n, hnq, hqk, rfl⟩
    rintro p ⟨q, hq, -, -, rfl⟩; exact measureReal_le_one

end LargeGeneral

end Papers.arxiv_2210_01327
