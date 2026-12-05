/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v1),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import Papers.arxiv_2210_01327.BadColorEvents
public import Papers.arxiv_2210_01327.SmallBadColors
import Papers.arxiv_2210_01327.OutGraphProb
import Papers.arxiv_2210_01327.ExpansionSmall
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small Bad-Colour Regimes for $G_{2,q}(n)$ and $G_{k,q}(n)$ ($k \ge 3$)

Formalizes the small bad-colour regime for $k = 2$, $q \in \{n - 1, n\}$ over $4 \le \ell \le n/20$
and the generalized small regime for fixed $k \ge 3$ over $n - 1 \le q < k n$ and
$1 \le \ell' \le n / (200 k^2)$ from Deepak Bal, Alan Frieze, and Paweł Prałat, *Rainbow spanning
trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v1`).

## Source correspondence
- `Rkout.tex` (Section 3.1, lines 372–413; $k \ge 3$ small regime).

## Formalization Notes
- Section 3.1 (`Rkout.tex`, lines 377–413) assumes $|T| \le \frac{3}{2}(\ell - 1)$ on bridgeless
  components; parallel-edge $2$-cycles in $G_{2\text{-out}}(n)$ are handled via $(t / n)^{2u}$ with
  $|T| \le 2(\ell - 1)$ for $\ell \le (\log n)^2$ and $2|T| \le 3(\ell - 1) +
  \mathrm{parallelPairCount}$ for $(\log n)^2 < \ell \le n / 20$.
-/

public section

namespace Papers.arxiv_2210_01327

open Finset Graph MeasureTheory ProbabilityTheory
open scoped BigOperators Graph Papers.arxiv_2210_01327

private abbrev colorTokens (N q : ℕ) (hq : 0 < q) (S : Finset (Fin q)) : Finset (Fin N) :=
  univ.filter fun i ↦ equitableColor N q hq i ∈ S
private abbrev colorSubgraph {n k q : ℕ} (hq : 0 < q) (ω : ColouredOutConfig n k)
    (I : Finset (Fin q)) :=
  (outGraph ω.1).restrict ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)))

/-! ### Core Slot-Containment Probability Bound -/

private lemma card_filter_emb_subset_le {α β : Type*} [Fintype α] [Fintype β]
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
    have him : (univ.image fun x : ↥A ↦ (g₁ x).1).card = A.card := by
      rw [card_image_of_injective _ (fun _ _ h ↦ g₁.injective (Subtype.ext h)), card_univ,
        Fintype.card_coe]
    rw [← Fintype.card_subtype]; refine (Fintype.card_le_of_injective ψ hψ).trans_eq ?_
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_univ, card_univ, him]
  refine (sum_le_sum fun g₁ _ ↦ hfib g₁).trans_eq ?_
  rw [sum_const, card_univ, smul_eq_mul, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_coe]
private lemma kOutInjProb_slots_in_le {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n - 1) (T : Finset (Fin n))
    (hT1 : 1 ≤ T.card) (U : Finset (Fin n × Fin k)) (hUT : ∀ e ∈ U, e.1 ∈ T) :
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
    ext f; simp only [Set.mem_ofPred_eq, P, Uv, mem_filter, mem_univ, true_and]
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
        have hc0 := card_filter_emb_subset_le (Uv v) Tv
        rw [hTv, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_subtype_eq] at hc0
        exact (congrArg card (by ext g; simp [P, Tv])).trans_le hc0
      have ha_le : (Uv v).card ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin k)
      have htn : T.card ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin n)
      have hsplit : (n - 1).descFactorial k = (n - 1).descFactorial (Uv v).card *
          (n - 1 - (Uv v).card).descFactorial (k - (Uv v).card) := by
        rw [← descFactorial_split, Nat.add_sub_cancel' ha_le]
      have hpos_rem : (0 : ℝ) < (((n - 1 - (Uv v).card).descFactorial (k - (Uv v).card) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
      rw [hsplit, Nat.cast_mul]; refine ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_emb)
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
private lemma colorAssign_image_prob_le {n k u : ℕ} (K : Finset (Fin (k * n))) (hK : K.card = u)
    (U : Finset (Fin n × Fin k)) (hU : U.card = u) :
    ((univ.filter fun π : ColorAssign n k ↦ K.image π = U).card : ℝ) /
      (Fintype.card (ColorAssign n k) : ℝ) ≤ 1 / (((k * n).choose u : ℕ) : ℝ) := by
  classical
  let F := univ.filter fun π : ColorAssign n k ↦ K.image π = U
  have hinj : F.card ≤ (univ.filter fun g : Fin (k * n) ↪ Fin n × Fin k ↦
      (∀ a ∈ K, g a ∈ U) ∧ (∀ a ∉ K, g a ∉ U)).card :=
    card_le_card_of_injOn Equiv.toEmbedding (fun π hπ ↦ mem_filter.mpr
      ⟨mem_univ _, fun a ha ↦ (mem_filter.mp hπ).2 ▸ mem_image_of_mem _ ha, fun a ha hm ↦ by
        obtain ⟨b, hb, heq⟩ := mem_image.mp ((mem_filter.mp hπ).2 ▸ hm)
        exact ha (π.injective heq ▸ hb)⟩) (fun _ _ _ _ h ↦ Equiv.toEmbedding_injective h)
  have hnum : F.card ≤ u.factorial * (k * n - u).factorial :=
    (hinj.trans (by convert card_filter_emb_split_le K U)).trans_eq
      (by simp [Fintype.card_prod, Fintype.card_fin, mul_comm n k, hK, hU, Nat.descFactorial_self])
  have hu_le : u ≤ k * n := hK ▸ (card_le_univ K).trans_eq (Fintype.card_fin _)
  have hden : Fintype.card (ColorAssign n k) =
      (k * n).choose u * (u.factorial * (k * n - u).factorial) := by
    let e₀ : Fin n × Fin k ≃ Fin (k * n) := Fintype.equivOfCardEq (by simp [mul_comm])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e₀), Fintype.card_perm,
      Fintype.card_fin, ← Nat.choose_mul_factorial_mul_factorial hu_le, mul_assoc]
  have hch_pos : (0 : ℝ) < (((k * n).choose u : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hu_le)
  have hfac_pos : (0 : ℝ) < ((u.factorial * (k * n - u).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  change (F.card : ℝ) / _ ≤ _; rw [hden, Nat.cast_mul, div_le_div_iff₀ (mul_pos hch_pos hfac_pos)
    hch_pos, one_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnum) hch_pos.le).trans_eq (mul_comm _ _)
private lemma colouredOutInjProb_slots_contained_le {n k : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n - 1)
    (K : Finset (Fin (k * n))) (T : Finset (Fin n)) (hT1 : 1 ≤ T.card) :
    (colouredOutInjProb n k).real {ω' : ColouredOutInjConfig n k | ∀ i ∈ K,
      (ω'.2 i).1 ∈ T ∧ (ω'.1 (ω'.2 i).1 (ω'.2 i).2).1 ∈ T} ≤
      ((T.card : ℝ) / (n : ℝ)) ^ (2 * K.card) := by
  classical
  let u := K.card; let t := T.card; let slotsT := T ×ˢ (univ : Finset (Fin k))
  let S_ev : Set (ColouredOutInjConfig n k) :=
    {ω' | ∀ i ∈ K, (ω'.2 i).1 ∈ T ∧ (ω'.1 (ω'.2 i).1 (ω'.2 i).2).1 ∈ T}
  change (colouredOutInjProb n k).real S_ev ≤ _; have := isProbabilityMeasure_colouredOutInjProb hnk
  have htn : t ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin n)
  have hslots_card : slotsT.card = k * t := by
    rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  have hsub : S_ev ⊆ ⋃ U ∈ slotsT.powersetCard u, {ω' : ColouredOutInjConfig n k |
      (∀ e ∈ U, (ω'.1 e.1 e.2).1 ∈ T) ∧ K.image ω'.2 = U} := fun ⟨f, π⟩ h ↦
    Set.mem_biUnion (mem_powersetCard.mpr ⟨fun e he ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he; exact mem_product.mpr ⟨(h i hi).1, mem_univ _⟩,
      by rw [card_image_of_injective _ π.injective]⟩)
      ⟨fun e he ↦ by obtain ⟨i, hi, rfl⟩ := mem_image.mp he; exact (h i hi).2, rfl⟩
  have hprod_prob (U : Finset (Fin n × Fin k)) (hU : U ∈ slotsT.powersetCard u) :
      (colouredOutInjProb n k).real {ω' : ColouredOutInjConfig n k |
        (∀ e ∈ U, (ω'.1 e.1 e.2).1 ∈ T) ∧ K.image ω'.2 = U} ≤
      ((t : ℝ) / (n : ℝ)) ^ u * (1 / (((k * n).choose u : ℕ) : ℝ)) := by
    rcases mem_powersetCard.mp hU with ⟨hUsub, hUc⟩
    have h1 := kOutInjProb_slots_in_le hk hnk T hT1 U fun e he ↦ (mem_product.mp (hUsub he)).1
    rw [colouredOutInjProb_real_setOf hnk, show (univ.filter fun ω' : ColouredOutInjConfig n k ↦
        (∀ e ∈ U, (ω'.1 e.1 e.2).1 ∈ T) ∧ K.image ω'.2 = U) =
      (univ.filter fun f : OutInjChoice n k ↦ ∀ e ∈ U, (f e.1 e.2).1 ∈ T) ×ˢ
        (univ.filter fun π : ColorAssign n k ↦ K.image π = U) from by ext ⟨f, π⟩; simp,
      card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
      ← kOutInjProb_real_setOf hnk]
    exact mul_le_mul (by simpa [hUc, t] using h1) (colorAssign_image_prob_le K rfl U hUc)
      (by positivity) (by positivity)
  by_cases hukt : u ≤ k * t
  · have hchoose_rat :
        (((k * t).choose u : ℕ) : ℝ) / (((k * n).choose u : ℕ) : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ u := by
      have hfac : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos u).ne'
      have hdesc (m : ℕ) :
          ((m.choose u : ℕ) : ℝ) * (u.factorial : ℝ) = (m.descFactorial u : ℝ) := by
        exact_mod_cast (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      rw [← mul_div_mul_right _ _ hfac, hdesc (k * t), hdesc (k * n)]
      refine (descFactorial_div_le_pow (Nat.mul_le_mul_left k htn)
        (hukt.trans (Nat.mul_le_mul_left k htn))).trans_eq ?_
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))]
    calc (colouredOutInjProb n k).real S_ev ≤ ∑ _U ∈ slotsT.powersetCard u,
            (((t : ℝ) / (n : ℝ)) ^ u * (1 / (((k * n).choose u : ℕ) : ℝ))) :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans
            ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum hprod_prob))
      _ = ((((k * t).choose u : ℕ) : ℝ) / (((k * n).choose u : ℕ) : ℝ)) * ((t : ℝ) / (n : ℝ)) ^ u :=
          by rw [sum_const, card_powersetCard, hslots_card, nsmul_eq_mul]; ring
      _ ≤ ((t : ℝ) / (n : ℝ)) ^ (2 * u) := by
          rw [two_mul, pow_add]; exact mul_le_mul_of_nonneg_right hchoose_rat (by positivity)
  · have hsub0 : S_ev ⊆ ∅ := by
      simpa [powersetCard_eq_empty.mpr (by omega : slotsT.card < u)] using hsub
    rw [Set.eq_empty_of_subset hsub0 rfl, measureReal_empty]; positivity
private lemma colouredOutProb_colorEdges_contained_le {n k q : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n - 1)
    (hq : 0 < q) (I : Finset (Fin q)) (T : Finset (Fin n)) (hT1 : 1 ≤ T.card) :
    (colouredOutProb n k).real {ω : ColouredOutConfig n k |
      ∀ e ∈ E(colorSubgraph hq ω I), e.1 ∈ T ∧ outNeighbor ω.1 e.1 e.2 ∈ T} ≤
      ((T.card : ℝ) / (n : ℝ)) ^ (2 * (colorTokens (k * n) q hq I).card) := by
  classical
  let K_I := colorTokens (k * n) q hq I; have := isProbabilityMeasure_colouredOutInjProb hnk
  let A : Set (ColouredOutConfig n k) :=
    {ω | ∀ e ∈ E(colorSubgraph hq ω I), e.1 ∈ T ∧ outNeighbor ω.1 e.1 e.2 ∈ T}
  rw [show (colouredOutProb n k).real A = (colouredOutInjProb n k).real (forgetOrderConfig ⁻¹' A)
    from by rw [← map_forgetOrderConfig_colouredOutInjProb hnk, measureReal_def,
      Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete, measureReal_def]]
  have hsub : forgetOrderConfig ⁻¹' A ⊆ {ω' | ∀ i ∈ K_I,
      (ω'.2 i).1 ∈ T ∧ (ω'.1 (ω'.2 i).1 (ω'.2 i).2).1 ∈ T} := fun ⟨f, π⟩ hA i hi ↦ by
    have he_mem : injEdgePerm f (π i) ∈ E(colorSubgraph hq (forgetOrderConfig (f, π)) I) := by
      rw [edgeSet_restrict, Set.inter_eq_right.mpr (colorEdges_subset_edgeSet _ _ _),
        mem_colorEdges_iff]; refine ⟨by simp, ?_⟩
      change colouredOutColoring hq (forgetOrderConfig (f, π)) (injEdgePerm f (π i)) ∈ I
      rw [colouredOutColoring_forgetOrderConfig, colouredOutInjColoring_def, Equiv.symm_apply_apply]
      exact (mem_filter.mp hi).2
    exact ⟨(hA _ he_mem).1,
      (outNeighbor_forgetOrder_injOrderPerm f (π i).1 (π i).2) ▸ (hA _ he_mem).2⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (colouredOutInjProb_slots_contained_le hk hnk K_I T hT1)

/-! ### Minimal-Violation Reduction and Analytic Helpers -/

private lemma ncard_edgeSet_colorSubgraph {n k q : ℕ} (hq : 0 < q) (ω : ColouredOutConfig n k)
    (I : Finset (Fin q)) : E(colorSubgraph hq ω I).ncard = (colorTokens (k * n) q hq I).card := by
  classical
  have heq : E(colorSubgraph hq ω I) =
      (((colorTokens (k * n) q hq I).image ω.2 : Finset (Fin n × Fin k)) : Set _) := by
    ext e; rw [edgeSet_restrict, Set.inter_eq_right.mpr (colorEdges_subset_edgeSet _ _ _),
      mem_colorEdges_iff]; simp only [edgeSet_outGraph, Set.mem_univ, true_and, mem_coe, mem_image,
      colorTokens, mem_filter, mem_univ, colouredOutColoring_def]
    exact ⟨fun h ↦ ⟨ω.2.symm e, h, by simp⟩, fun ⟨i, hi, he⟩ ↦ by subst he; simpa using hi⟩
  rw [heq, Set.ncard_coe_finset, card_image_of_injective _ ω.2.injective]
private lemma card_colorTokens_eq_sum {N q : ℕ} (hq : 0 < q) (S : Finset (Fin q)) :
    (colorTokens N q hq S).card =
      ∑ c ∈ S, (univ.filter fun i : Fin N ↦ equitableColor N q hq i = c).card := by
  classical
  refine (card_eq_sum_card_fiberwise (f := equitableColor N q hq) fun i hi ↦
    (mem_filter.mp hi).2).trans (sum_congr rfl fun c hc ↦ congrArg card ?_)
  ext i; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hc, h⟩⟩
private lemma card_colorTokens_ge {N q : ℕ} (hq : 0 < q) (I : Finset (Fin q)) :
    I.card * (N / q) ≤ (colorTokens N q hq I).card := by
  rw [card_colorTokens_eq_sum, show I.card * (N / q) = ∑ _c ∈ I, (N / q) by
    rw [sum_const, smul_eq_mul]]
  exact sum_le_sum fun c _ ↦ card_filter_equitableColor_ge N q hq c
private lemma card_colorTokens_add_compl {N q : ℕ} (hq : 0 < q) (I : Finset (Fin q)) :
    (colorTokens N q hq I).card + (colorTokens N q hq Iᶜ).card = N := by
  simpa [colorTokens] using card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
    (fun i ↦ equitableColor N q hq i ∈ I)
private lemma min_violation_prob_le {n k q ℓ T_max u_min M : ℕ} (hk : 1 ≤ k) (hnk : k ≤ n - 1)
    (hq : 0 < q) (hℓ1 : 1 ≤ ℓ) (hTn : T_max ≤ n) (hu_pos : 1 ≤ u_min) (P : OutChoice n k → Prop)
    (hu : ∀ I : Finset (Fin q), I.card = ℓ → u_min ≤ (colorTokens (k * n) q hq I).card)
    (hM : ∀ I : Finset (Fin q), I.card = ℓ → M ≤ 2 * (colorTokens (k * n) q hq I).card)
    (hT_le : ∀ S : OutChoice n k, P S → ∀ c_cnt t_cnt : ℕ, q - ℓ + 2 ≤ c_cnt →
      t_cnt ≤ 2 * (n - c_cnt) → 2 * t_cnt ≤ 3 * (n - c_cnt) + parallelPairCount S → t_cnt ≤ T_max) :
    (colouredOutProb n k).real
      ((badColorEvent n k q ℓ hq \ badColorEvent n k q (ℓ - 1) hq) ∩ {ω | P ω.1}) ≤
      (q.choose ℓ : ℝ) * ∑ t ∈ (Icc 1 T_max).filter (fun t ↦ u_min ≤ k * t),
        (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ M := by
  classical
  have := isProbabilityMeasure_colouredOutProb hnk
  let tSet := (Icc 1 T_max).filter fun t ↦ u_min ≤ k * t
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((badColorEvent n k q ℓ hq \ badColorEvent n k q (ℓ - 1) hq) ∩ {ω | P ω.1}) ⊆
      ⋃ I ∈ (univ : Finset (Fin q)).powersetCard ℓ, ⋃ t ∈ tSet,
        ⋃ T ∈ (univ : Finset (Fin n)).powersetCard t, {ω : ColouredOutConfig n k |
          ∀ e ∈ E(colorSubgraph hq ω I), e.1 ∈ T ∧ outNeighbor ω.1 e.1 e.2 ∈ T} := by
    rintro ω ⟨⟨⟨I, hIc, hcomp⟩, hprev⟩, hP⟩
    have hstr := ncard_nonTrivialVerts_le_of_bridgeless ω.1 restrict_le
      (by rw [vertexSet_restrict, vertexSet_outGraph])
      (no_bridges_of_min_badColorEvent hq hℓ1 ω hprev hIc hcomp)
    let Tfin := (nonTrivialVerts (colorSubgraph hq ω I)).toFinset
    have hT_nc : (nonTrivialVerts (colorSubgraph hq ω I)).ncard = Tfin.card :=
      Set.ncard_eq_toFinset_card' _
    have ht_max : Tfin.card ≤ T_max :=
      hT_nc ▸ hT_le ω.1 hP _ _ (hIc ▸ hcomp) hstr.2.2.1 hstr.2.2.2.1
    have hukt : u_min ≤ k * Tfin.card :=
      (hu I hIc).trans ((ncard_edgeSet_colorSubgraph hq ω I).symm.trans_le (hT_nc ▸ hstr.2.1))
    have ht1 : 1 ≤ Tfin.card := by
      by_contra h0; rw [show Tfin.card = 0 by omega, mul_zero] at hukt; omega
    exact Set.mem_biUnion (mem_powersetCard.mpr ⟨subset_univ _, hIc⟩)
      (Set.mem_biUnion (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht1, ht_max⟩, hukt⟩)
        (Set.mem_biUnion (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩) fun e he ↦
          ⟨Set.mem_toFinset.mpr (hstr.2.2.2.2 e he).1, Set.mem_toFinset.mpr (hstr.2.2.2.2 e he).2⟩))
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun _ _ ↦
      (measureReal_biUnion_finset_le _ _).trans
        (sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)))).trans ?_
  refine (sum_le_sum (g := fun _ ↦ ∑ t ∈ tSet, (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ M)
    fun I hI ↦ sum_le_sum fun t ht ↦ ?_).trans_eq ?_
  · have ht_icc := mem_Icc.mp (mem_filter.mp ht).1
    have htn1 : (t : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (ht_icc.2.trans hTn))
    refine (sum_le_sum (g := fun _ ↦ ((t : ℝ) / (n : ℝ)) ^ M) fun T hT ↦ ?_).trans_eq ?_
    · have hTc : T.card = t := (mem_powersetCard.mp hT).2
      exact (colouredOutProb_colorEdges_contained_le hk hnk hq I T (hTc ▸ ht_icc.1)).trans
        (hTc ▸ pow_le_pow_of_le_one (by positivity) htn1 (hM I (mem_powersetCard.mp hI).2))
    · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
private lemma sum_choose_mul_div_pow_le {n T_max M : ℕ} (hT1 : 1 ≤ T_max) (hTn : T_max ≤ n)
    (hTM : T_max ≤ M) (P : ℕ → Prop) [DecidablePred P] :
    ∑ t ∈ (Icc 1 T_max).filter P, (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ M ≤
      (T_max : ℝ) * ((Real.exp 1) ^ T_max * ((T_max : ℝ) / (n : ℝ)) ^ (M - T_max)) := by
  let e := Real.exp 1; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm (t : ℕ) (ht : t ∈ Icc 1 T_max) : (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ M ≤
      e ^ T_max * ((T_max : ℝ) / (n : ℝ)) ^ (M - T_max) := by
    rcases mem_Icc.mp ht with ⟨ht1, htT⟩; have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have htn1 : (t : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (htT.trans hTn))
    calc (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ M
        ≤ (e * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (t + (T_max - t) + (M - T_max)) := by
          rw [show t + (T_max - t) + (M - T_max) = M by omega]
          exact mul_le_mul_of_nonneg_right (nat_choose_le_exp_pow n t ht1) (by positivity)
      _ = (e ^ t * ((t : ℝ) / (n : ℝ)) ^ (T_max - t)) * ((t : ℝ) / (n : ℝ)) ^ (M - T_max) := by
          rw [pow_add, pow_add, div_pow, div_pow, mul_pow]; field_simp [ht_pos.ne', hn_pos.ne']
      _ ≤ (e ^ T_max * 1) * ((T_max : ℝ) / (n : ℝ)) ^ (M - T_max) :=
          mul_le_mul (mul_le_mul (pow_le_pow_right₀ (Real.one_le_exp zero_le_one) htT)
            (pow_le_one₀ (by positivity) htn1) (by positivity) (by positivity))
            (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by positivity) (by positivity)
      _ = _ := by ring
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans
    ((sum_le_sum hterm).trans_eq (by
      rw [sum_const, Nat.card_Icc, show T_max + 1 - 1 = T_max by omega, nsmul_eq_mul]))
private lemma two_sub_two_pow_le {n m a : ℕ} (hm : 1 ≤ m) :
    ((2 * m - 2 : ℕ) : ℝ) * ((Real.exp 1) ^ (2 * m - 2) *
      (((2 * m - 2 : ℕ) : ℝ) / (n : ℝ)) ^ (a + 2)) ≤ (8 * (m : ℝ) ^ 3 / (n : ℝ) ^ 2) *
      ((Real.exp 1) ^ (2 * m) * ((2 * (m : ℝ)) / (n : ℝ)) ^ a) := by
  have hle : ((2 * m - 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 2 * m - 2 ≤ 2 * m)
  refine (mul_le_mul hle (mul_le_mul
    (pow_le_pow_right₀ (Real.one_le_exp zero_le_one) (by omega : 2 * m - 2 ≤ 2 * m))
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hle (by positivity)) _)
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add _ a 2, div_pow]; ring
private lemma sum_pow_half_Icc_le_one (L : ℕ) : ∑ j ∈ Icc 1 L, (1 / 2 : ℝ) ^ j ≤ 1 := by
  have hgeom (m : ℕ) : ∑ j ∈ Icc 1 m, (1 / 2 : ℝ) ^ j = 1 - (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (Nat.le_add_left 1 m), ih, pow_succ]; ring
  rw [hgeom L]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L]
private lemma exp_one_le_272 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]

/-! ### Part A: Small Regime for $k = 2$, $q \in \{n - 1, n\}$ ($4 \le \ell \le n / 20$) -/

private lemma thirteen_lt_log_of_ge {n : ℕ} (hn : 500000 ≤ n) : 13 < Real.log (n : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (by omega)),
    show Real.exp 13 = (Real.exp 1) ^ 13 by rw [← Real.exp_nat_mul]; norm_num]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_272 13).trans_lt
    ((by norm_num : (272 / 100 : ℝ) ^ 13 < 500000).trans_le (Nat.cast_le.mpr hn))
private lemma small_two_low_ell_le {n ℓ : ℕ} (hn : 500000 ≤ n) (hℓ4 : 4 ≤ ℓ)
    (hℓ_log : ℓ ≤ Nat.floor (Real.log (n : ℝ) ^ 2)) :
    ((2 * ℓ - 2 : ℕ) : ℝ) * ((Real.exp 1) ^ (2 * ℓ - 2) *
      (((2 * ℓ - 2 : ℕ) : ℝ) / (n : ℝ)) ^ (4 * ℓ - (2 * ℓ - 2)) *
      (Real.exp 1 * (n : ℝ) / (ℓ : ℝ)) ^ ℓ) ≤ 8 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) ^ 2 := by
  let e := Real.exp 1; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog13 := thirteen_lt_log_of_ge hn
  have hℓ_le_sq : (ℓ : ℝ) ≤ Real.log (n : ℝ) ^ 2 :=
    (Nat.cast_le.mpr hℓ_log).trans (Nat.floor_le (sq_nonneg _))
  have hbase1 : 4 * e ^ 3 * ((ℓ : ℝ) / (n : ℝ)) ≤ 1 := by
    have hf := Real.pow_div_factorial_le_exp (Real.log (n : ℝ)) (by linarith) 10
    rw [Real.exp_log hn_pos, show (Nat.factorial 10 : ℝ) = 3628800 by norm_num,
      div_le_iff₀ (by norm_num)] at hf
    have h13_8 : (13 : ℝ) ^ 8 * Real.log (n : ℝ) ^ 2 ≤ Real.log (n : ℝ) ^ 10 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hlog13.le 8)
        (sq_nonneg _)).trans_eq (by ring)
    have he3 : 4 * e ^ 3 ≤ 81 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) exp_one_le_272 3) (by norm_num)).trans (by norm_num)
    rw [mul_div_assoc', div_le_one hn_pos]
    exact (mul_le_mul he3 hℓ_le_sq (by positivity) (by norm_num)).trans (by nlinarith)
  rw [show 4 * ℓ - (2 * ℓ - 2) = 2 * ℓ + 2 by omega, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (two_sub_two_pow_le (n := n) (a := 2 * ℓ) (by omega))
    (by positivity)).trans ?_
  rw [show ((8 * (ℓ : ℝ) ^ 3 / (n : ℝ) ^ 2) * (e ^ (2 * ℓ) * ((2 * (ℓ : ℝ)) / (n : ℝ)) ^ (2 * ℓ))) *
      (e * (n : ℝ) / (ℓ : ℝ)) ^ ℓ = (8 * (ℓ : ℝ) ^ 3 / (n : ℝ) ^ 2) *
      (4 * e ^ 3 * ((ℓ : ℝ) / (n : ℝ))) ^ ℓ by
    rw [mul_assoc, pow_mul e 2 ℓ, pow_mul _ 2 ℓ, ← mul_pow, ← mul_pow]
    congr 2; field_simp [hℓ_pos.ne', hn_pos.ne']; ring]
  refine (mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hbase1) (by positivity)).trans ?_
  rw [mul_one]; exact (by gcongr : 8 * (ℓ : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤
    8 * (Real.log (n : ℝ) ^ 2) ^ 3 / (n : ℝ) ^ 2).trans_eq (by ring)
private lemma small_two_high_ell_le {n ℓ : ℕ} (hn : 500000 ≤ n)
    (hℓ_gt : Nat.floor (Real.log (n : ℝ) ^ 2) + 1 ≤ ℓ) (hℓ_n20 : ℓ ≤ n / 20) :
    (((8 * ℓ) / 5 : ℕ) : ℝ) * ((Real.exp 1) ^ ((8 * ℓ) / 5) *
      ((((8 * ℓ) / 5 : ℕ) : ℝ) / (n : ℝ)) ^ (4 * ℓ - (8 * ℓ) / 5) *
      (Real.exp 1 * (n : ℝ) / (ℓ : ℝ)) ^ ℓ) ≤ 1 / (n : ℝ) ^ 2 := by
  let T_max := (8 * ℓ) / 5; let e := Real.exp 1; have hlog13 := thirteen_lt_log_of_ge hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h20l : ℓ * 20 ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hℓ_n20
  have hTn : T_max ≤ n := (by omega); have h5T : 5 * T_max ≤ 8 * ℓ := Nat.mul_div_le (8 * ℓ) 5
  have hT_div : (T_max : ℝ) / (n : ℝ) ≤ (8 * (ℓ : ℝ)) / (5 * (n : ℝ)) := by
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    nlinarith [show (5 : ℝ) * (T_max : ℝ) ≤ 8 * (ℓ : ℝ) by exact_mod_cast h5T]
  have h85_le1 : (8 * (ℓ : ℝ)) / (5 * (n : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [show (ℓ : ℝ) * 20 ≤ (n : ℝ) by exact_mod_cast h20l]
  let X := e ^ T_max * ((T_max : ℝ) / (n : ℝ)) ^ (4 * ℓ - T_max) * (e * (n : ℝ) / (ℓ : ℝ)) ^ ℓ
  have hX_le : X ≤ (3 / 4 : ℝ) ^ ℓ := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity)
    have hp1 : (e ^ T_max) ^ 5 ≤ e ^ (8 * ℓ) := by
      rw [← pow_mul, mul_comm T_max 5]; exact pow_le_pow_right₀ (Real.one_le_exp zero_le_one) h5T
    have hp2 : (((T_max : ℝ) / (n : ℝ)) ^ (4 * ℓ - T_max)) ^ 5 ≤
        ((8 * (ℓ : ℝ)) / (5 * (n : ℝ))) ^ (12 * ℓ) := by
      rw [← pow_mul]; exact (pow_le_pow_of_le_one (by positivity) (hT_div.trans h85_le1)
        (by omega)).trans (pow_le_pow_left₀ (by positivity) hT_div _)
    have he11 : e ≤ 11 / 4 := (by linarith [Real.exp_one_lt_d9])
    have hln20 : (ℓ : ℝ) / (n : ℝ) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; exact_mod_cast (by omega : ℓ * 20 ≤ 1 * n)
    have hbase : e ^ 13 * (8 / 5 : ℝ) ^ 12 * ((ℓ : ℝ) / (n : ℝ)) ^ 7 ≤ (3 / 4 : ℝ) ^ 5 :=
      (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he11 13)
        (by positivity)) (pow_le_pow_left₀ (by positivity) hln20 7) (by positivity)
        (by positivity)).trans (by norm_num)
    calc X ^ 5 ≤ e ^ (8 * ℓ) * ((8 * (ℓ : ℝ)) / (5 * (n : ℝ))) ^ (12 * ℓ) *
            (e * (n : ℝ) / (ℓ : ℝ)) ^ (5 * ℓ) := by
          dsimp [X]; rw [mul_pow, mul_pow, ← pow_mul _ ℓ 5, mul_comm ℓ 5]
          exact mul_le_mul_of_nonneg_right (mul_le_mul hp1 hp2 (by positivity) (by positivity))
            (by positivity)
      _ = (e ^ 13 * (8 / 5 : ℝ) ^ 12 * ((ℓ : ℝ) / (n : ℝ)) ^ 7) ^ ℓ := by
          rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]; congr 1
          field_simp [hℓ_pos.ne', hn_pos.ne']
      _ ≤ ((3 / 4 : ℝ) ^ ℓ) ^ 5 := by
          rw [← pow_mul, mul_comm ℓ 5, pow_mul]; exact pow_le_pow_left₀ (by positivity) hbase ℓ
  have hsq_lt : Real.log (n : ℝ) ^ 2 < (ℓ : ℝ) :=
    (Nat.lt_floor_add_one (Real.log (n : ℝ) ^ 2)).trans_le (by exact_mod_cast hℓ_gt)
  have h34_exp : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have h34_le : (3 / 4 : ℝ) ^ ℓ ≤ 1 / (n : ℝ) ^ 3 := by
    calc (3 / 4 : ℝ) ^ ℓ ≤ (Real.exp (-1 / 4)) ^ ℓ := pow_le_pow_left₀ (by norm_num) h34_exp ℓ
      _ = Real.exp (-(ℓ : ℝ) / 4) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-((3 : ℕ) * Real.log (n : ℝ))) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith [hlog13, hsq_lt])
      _ = 1 / (n : ℝ) ^ 3 := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
  exact (mul_le_mul (Nat.cast_le.mpr hTn) (hX_le.trans h34_le) (by positivity)
    hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
private lemma small_regime_two_cond_prob_le {n q : ℕ} (hn : 500000 ≤ n) (hq : 0 < q)
    (hq_cases : q = n - 1 ∨ q = n) :
    (colouredOutProb n 2).real ((⋃ ℓ ∈ Icc 4 (n / 20),
        badColorEvent n 2 q ℓ hq \ badColorEvent n 2 q (ℓ - 1) hq) ∩
      {ω | (parallelPairCount ω.1 : ℝ) ≤ Real.log (n : ℝ)}) ≤ 322561 / (n : ℝ) := by
  classical
  have hk2 : 2 ≤ n - 1 := (by omega); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqn : q ≤ n := (by rcases hq_cases with rfl | rfl <;> omega)
  have := isProbabilityMeasure_colouredOutProb hk2; have hlog13 := thirteen_lt_log_of_ge hn
  have hu_ge {ℓ : ℕ} (I : Finset (Fin q)) (hIc : I.card = ℓ) :
      2 * ℓ ≤ (colorTokens (2 * n) q hq I).card := by
    calc 2 * ℓ = I.card * 2 := by rw [hIc, mul_comm]
      _ ≤ I.card * (2 * n / q) := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hq).mpr (by omega))
      _ ≤ _ := card_colorTokens_ge hq I
  let L0 := Nat.floor (Real.log (n : ℝ) ^ 2); let e := Real.exp 1
  let TmaxOf (ℓ : ℕ) : ℕ := if ℓ ≤ L0 then 2 * ℓ - 2 else (8 * ℓ) / 5
  let Ev (ℓ : ℕ) : Set (ColouredOutConfig n 2) := (badColorEvent n 2 q ℓ hq \
    badColorEvent n 2 q (ℓ - 1) hq) ∩ {ω | (parallelPairCount ω.1 : ℝ) ≤ Real.log (n : ℝ)}
  have hEv_le (ℓ : ℕ) (hℓ : ℓ ∈ Icc 4 (n / 20)) : (colouredOutProb n 2).real (Ev ℓ) ≤
      if ℓ ≤ L0 then 8 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) ^ 2 else 1 / (n : ℝ) ^ 2 := by
    rw [mem_Icc] at hℓ; have h20l : ℓ * 20 ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hℓ.2
    rcases (by dsimp [TmaxOf]; split_ifs <;> refine ⟨by omega, by omega, by omega⟩ :
      1 ≤ TmaxOf ℓ ∧ TmaxOf ℓ ≤ n ∧ TmaxOf ℓ ≤ 4 * ℓ) with ⟨hT1, hTn, hT4⟩
    have hmv := min_violation_prob_le (n := n) (k := 2) (q := q) (ℓ := ℓ) (T_max := TmaxOf ℓ)
      (u_min := 2 * ℓ) (M := 4 * ℓ) (by omega) hk2 hq (by omega) hTn (by omega)
      (fun S ↦ (parallelPairCount S : ℝ) ≤ Real.log (n : ℝ)) hu_ge
      (fun I hIc ↦ by have := hu_ge I hIc; omega) (fun S hpar c_cnt t_cnt hc ht1 ht2 ↦ by
        have hn_sub : n - c_cnt ≤ ℓ - 1 := by omega
        dsimp [TmaxOf]; split_ifs with hle
        · omega
        · have hsq_lt : Real.log (n : ℝ) ^ 2 < (ℓ : ℝ) :=
            (Nat.lt_floor_add_one (Real.log (n : ℝ) ^ 2)).trans_le
              (by exact_mod_cast (by omega : L0 + 1 ≤ ℓ))
          have h1 : 2 * (t_cnt : ℝ) ≤ 3 * ((ℓ - 1 : ℕ) : ℝ) + (parallelPairCount S : ℝ) := by
            exact_mod_cast ht2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn_sub) _)
          rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at h1
          have : 5 * t_cnt < 8 * ℓ := by
            exact_mod_cast (by nlinarith [hlog13, hsq_lt, h1, hpar] : 5 * (t_cnt : ℝ) < 8 * (ℓ : ℝ))
          omega)
    have hq_ch : (q.choose ℓ : ℝ) ≤ (e * (n : ℝ) / (ℓ : ℝ)) ^ ℓ :=
      (Nat.cast_le.mpr (Nat.choose_le_choose ℓ hqn)).trans (nat_choose_le_exp_pow n ℓ (by omega))
    refine (hmv.trans (mul_le_mul hq_ch (sum_choose_mul_div_pow_le hT1 hTn hT4 _)
      (sum_nonneg fun _ _ ↦ by positivity) (by positivity))).trans ?_
    rw [show (e * (n : ℝ) / (ℓ : ℝ)) ^ ℓ * ((TmaxOf ℓ : ℝ) * (e ^ TmaxOf ℓ *
        ((TmaxOf ℓ : ℝ) / (n : ℝ)) ^ (4 * ℓ - TmaxOf ℓ))) = (TmaxOf ℓ : ℝ) *
        (e ^ TmaxOf ℓ * ((TmaxOf ℓ : ℝ) / (n : ℝ)) ^ (4 * ℓ - TmaxOf ℓ) *
          (e * (n : ℝ) / (ℓ : ℝ)) ^ ℓ) by ring]
    dsimp [TmaxOf]; split_ifs with hle
    · exact small_two_low_ell_le hn hℓ.1 hle
    · exact small_two_high_ell_le hn (by omega) hℓ.2
  rw [Set.iUnion₂_inter]
  have hlog8 : Real.log (n : ℝ) ^ 8 ≤ 40320 * (n : ℝ) := by
    have hf := Real.pow_div_factorial_le_exp (Real.log (n : ℝ)) (by linarith) 8
    rw [Real.exp_log hn_pos, show (Nat.factorial 8 : ℝ) = 40320 by norm_num,
      div_le_iff₀ (by norm_num)] at hf; linarith
  have hlow_card : ((Icc 4 (n / 20)).filter (· ≤ L0)).card ≤ L0 :=
    (card_le_card (t := Icc 1 L0) fun x hx ↦ mem_Icc.mpr
      ⟨by have := (mem_Icc.mp (mem_filter.mp hx).1).1; omega,
        (mem_filter.mp hx).2⟩).trans (by rw [Nat.card_Icc]; omega)
  have hhigh_card : ((Icc 4 (n / 20)).filter (fun x ↦ ¬ x ≤ L0)).card ≤ n :=
    (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  calc (colouredOutProb n 2).real (⋃ ℓ ∈ Icc 4 (n / 20), Ev ℓ)
      ≤ ∑ ℓ ∈ Icc 4 (n / 20),
          (if ℓ ≤ L0 then 8 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) ^ 2 else 1 / (n : ℝ) ^ 2) :=
        (measureReal_biUnion_finset_le _ _).trans (sum_le_sum hEv_le)
    _ ≤ (Real.log (n : ℝ) ^ 2) * (8 * (Real.log (n : ℝ)) ^ 6 / (n : ℝ) ^ 2) +
          (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
        rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr hlow_card).trans (Nat.floor_le (sq_nonneg _))) (by positivity))
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhigh_card) (by positivity))
    _ = 8 * Real.log (n : ℝ) ^ 8 / (n : ℝ) ^ 2 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    _ ≤ 8 * (40320 * (n : ℝ)) / (n : ℝ) ^ 2 + 1 / (n : ℝ) := by gcongr
    _ = 322561 / (n : ℝ) := by field_simp [hn_pos.ne']; norm_num

/-- Uniform asymptotic vanishing over $q \in \{n - 1, n\}$ of minimal bad-colour violations in the
small regime $4 \le \ell \le n / 20$ intersected with $\mathrm{parallelPairCount} \le \log n$. -/
theorem small_regime_two_cond_tendsto_zero :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (q : ℕ) (hq : 0 < q), q = n - 1 ∨ q = n →
      (colouredOutProb n 2).real ((⋃ ℓ ∈ Finset.Icc 4 (n / 20),
          badColorEvent n 2 q ℓ hq \ badColorEvent n 2 q (ℓ - 1) hq) ∩
        {ω | (parallelPairCount ω.1 : ℝ) ≤ Real.log (n : ℝ)}) < ε := by
  intro ε hε; refine ⟨max 500000 (Nat.ceil (322561 / ε) + 1), fun n hn q hq hq_cases ↦ ?_⟩
  have hn5 : 500000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : (Nat.ceil (322561 / ε) : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) hn
  have hn_gt : 322561 / ε < (n : ℝ) := by linarith [Nat.le_ceil (322561 / ε)]
  exact (small_regime_two_cond_prob_le hn5 hq hq_cases).trans_lt
    ((div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hε).mp hn_gt |>.trans_eq (mul_comm _ _)))

/-- For $k = 2$ and any colour sequence $q(n)$ satisfying $q(n) \in \{n - 1, n\}$ eventually, w.h.p.
no minimal bad-colour violation occurs in the small regime $4 \le \ell \le n / 20$. -/
theorem not_mem_badColorEvent_small_two_whp (qn : ℕ → ℕ) (hqn : ∀ n, 0 < qn n)
    (hq_cases : ∀ᶠ n in Filter.atTop, qn n = n - 1 ∨ qn n = n) :
    Whp fun n ↦ (colouredOutProb n 2).real (⋃ ℓ ∈ Finset.Icc 4 (n / 20),
      badColorEvent n 2 (qn n) ℓ (hqn n) \ badColorEvent n 2 (qn n) (ℓ - 1) (hqn n))ᶜ := by
  classical
  let Bad (n : ℕ) : Set (ColouredOutConfig n 2) := ⋃ ℓ ∈ Icc 4 (n / 20),
    badColorEvent n 2 (qn n) ℓ (hqn n) \ badColorEvent n 2 (qn n) (ℓ - 1) (hqn n)
  let Par (n : ℕ) : Set (ColouredOutConfig n 2) :=
    {ω | (parallelPairCount ω.1 : ℝ) ≤ Real.log (n : ℝ)}
  have hpr {n : ℕ} (hn : 3 ≤ n) : IsProbabilityMeasure (colouredOutProb n 2) :=
    isProbabilityMeasure_colouredOutProb (by omega)
  have hle1 : ∀ᶠ n in Filter.atTop, ∀ s : Set (ColouredOutConfig n 2),
      (colouredOutProb n 2).real s ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn _; have := hpr hn
    exact measureReal_le_one
  have hPar_whp : Whp fun n ↦ (colouredOutProb n 2).real (Par n) := by
    refine Whp.mono (parallelPairCount_le_log_whp 2 (by omega)) ?_ (hle1.mono fun _ h ↦ h _)
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact (colouredOutProb_real_fst (by omega : 2 ≤ n - 1) _).symm.le
  have hNoBadPar : Whp fun n ↦ (colouredOutProb n 2).real (Bad n ∩ Par n)ᶜ := by
    apply Whp.of_one_sub_tendsto_zero; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := small_regime_two_cond_tendsto_zero ε hε
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hq_cases
    refine ⟨max (max 3 N₁) N₂, fun n hn ↦ ?_⟩
    have := hpr (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    rw [Real.dist_eq, sub_zero, measureReal_compl MeasurableSet.of_discrete, measureReal_def,
      measure_univ, ENNReal.toReal_one, sub_sub_cancel, abs_of_nonneg measureReal_nonneg]
    exact hN₁ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
      (qn n) (hqn n) (hN₂ n (le_trans (le_max_right _ _) hn))
  refine Whp.mono (Whp.and_prob (fun n ↦ colouredOutProb n 2)
    (by filter_upwards [Filter.eventually_ge_atTop 3] with n hn; exact hpr hn)
    (B := Par) (by filter_upwards with n; exact MeasurableSet.of_discrete)
    hNoBadPar hPar_whp) ?_ (hle1.mono fun _ h ↦ h _)
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn; have := hpr hn
  exact measureReal_mono (fun ω ⟨hnot, hpar⟩ hbad ↦ hnot ⟨hbad, hpar⟩) (measure_ne_top _ _)

/-! ### Part B: Generalized Small Regime for $k \ge 3$, $n - 1 \le q < k n$ -/

private lemma card_tokens_compl_le {n k q : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ n)
    (hq : 0 < q) (hnq : n - 1 ≤ q) (J : Finset (Fin q)) :
    (colorTokens (k * n) q hq J).card ≤ k * J.card + k := by
  rw [card_colorTokens_eq_sum]; by_cases hqn : q = n - 1
  · subst hqn; have hk_lt : k < n - 1 := by omega
    have hk_eq : k * n = (n - 1) * k + k := by zify [show 1 ≤ n by omega]; ring
    have hdiv : (k * n) / (n - 1) = k := by
      rw [hk_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk_lt, add_zero]
    have hmod : (k * n) % (n - 1) = k := by rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
    have hpop : (J.filter fun c : Fin (n - 1) ↦ c.1 < k).card ≤ k :=
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans
        ((card_le_card_of_injOn (fun c : Fin (n - 1) ↦ c.1)
          (fun c hc ↦ mem_range.mpr (mem_filter.mp hc).2)
          (fun _ _ _ _ h ↦ Fin.ext h)).trans (card_range k).le)
    calc ∑ c ∈ J, (univ.filter fun i : Fin (k * n) ↦ equitableColor (k * n) (n - 1) hq i = c).card
        = ∑ c ∈ J, (k + if c.1 < k then 1 else 0) := sum_congr rfl fun c _ ↦ by
          rw [card_filter_equitableColor, hdiv, hmod]; split_ifs <;> omega
      _ = k * J.card + (J.filter fun c : Fin (n - 1) ↦ c.1 < k).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm J.card k, ← card_filter]
      _ ≤ k * J.card + k := Nat.add_le_add_left hpop _
  · refine (sum_le_sum (g := fun _ ↦ k) fun c _ ↦ ?_).trans ?_
    · rw [card_filter_equitableColor]; by_cases hqn' : q = n
      · subst hqn'; rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hq]; simp
      · have : (k * n) / q < k := Nat.div_lt_of_lt_mul ((Nat.mul_lt_mul_of_pos_left
          (by omega : n < q) (by omega : 0 < k)).trans_eq (mul_comm k q))
        split_ifs <;> omega
    · rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.le_add_right _ _
private lemma small_general_tsum_le {n ℓ' : ℕ} (hn1800 : 1800 ≤ n) (hℓ'2 : 2 ≤ ℓ')
    (h1800l : 1800 * ℓ' ≤ n) (P : ℕ → Prop) [DecidablePred P] :
    ∑ t ∈ (Icc 1 (2 * ℓ' - 2)).filter P, ((n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * ℓ')) ≤
      48 / (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ℓ' := by
  let e := Real.exp 1; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3_exp : (ℓ' : ℝ) ^ 3 ≤ 6 * e ^ ℓ' := by
    have hf := Real.pow_div_factorial_le_exp (ℓ' : ℝ) (Nat.cast_nonneg _) 3
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num, div_le_iff₀ (by norm_num),
      show Real.exp (ℓ' : ℝ) = e ^ ℓ' by rw [← Real.exp_nat_mul, mul_one]] at hf; linarith
  have h2e3 : 2 * e ^ 3 * ((ℓ' : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    have he3 : 2 * e ^ 3 ≤ 42 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) exp_one_le_272 3) (by norm_num)).trans (by norm_num)
    rw [mul_div_assoc', div_le_div_iff₀ hn_pos (by norm_num)]
    nlinarith [show (1800 : ℝ) * (ℓ' : ℝ) ≤ (n : ℝ) by exact_mod_cast h1800l]
  have h0 := sum_choose_mul_div_pow_le (n := n) (T_max := 2 * ℓ' - 2) (M := 3 * ℓ')
    (by omega) (by omega) (by omega) P
  rw [show 3 * ℓ' - (2 * ℓ' - 2) = ℓ' + 2 by omega] at h0
  refine (h0.trans (two_sub_two_pow_le (n := n) (a := ℓ') (by omega))).trans
    ((by gcongr : _ ≤ (8 * (6 * e ^ ℓ') / (n : ℝ) ^ 2) *
      (e ^ (2 * ℓ') * ((2 * (ℓ' : ℝ)) / (n : ℝ)) ^ ℓ')).trans ?_)
  have hcomb : (8 * (6 * e ^ ℓ') / (n : ℝ) ^ 2) *
      (e ^ (2 * ℓ') * ((2 * (ℓ' : ℝ)) / (n : ℝ)) ^ ℓ') =
      48 / (n : ℝ) ^ 2 * (2 * e ^ 3 * ((ℓ' : ℝ) / (n : ℝ))) ^ ℓ' := by
    rw [pow_mul e 2 ℓ', ← mul_pow]
    have hmul : e ^ ℓ' * ((e ^ 2 * (2 * (ℓ' : ℝ) / (n : ℝ))) ^ ℓ') =
        (2 * e ^ 3 * ((ℓ' : ℝ) / (n : ℝ))) ^ ℓ' := by rw [← mul_pow]; congr 1; ring
    calc _ = 48 / (n : ℝ) ^ 2 * (e ^ ℓ' * ((e ^ 2 * (2 * (ℓ' : ℝ) / (n : ℝ))) ^ ℓ')) := by ring
      _ = _ := by rw [hmul]
  rw [hcomb]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2e3 ℓ')
    (by positivity)
private lemma small_general_single_prob_le {n k q ℓ' : ℕ} (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    (hq : 0 < q) (hnq : n - 1 ≤ q) (hqk : q < k * n) (hℓ'1 : 1 ≤ ℓ')
    (hℓ'_max : ℓ' ≤ n / (200 * k ^ 2)) :
    (colouredOutProb n k).real
      (badColorEvent n k q (q + ℓ' - (n - 1)) hq \ badColorEvent n k q (q + ℓ' - (n - 1) - 1) hq) ≤
      if ℓ' = 1 then 0 else 48 / (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ℓ' := by
  classical
  have h200 : 200 * k ^ 2 * ℓ' ≤ n := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by positivity)).mp hℓ'_max
  have h1800l : 1800 * ℓ' ≤ n := (by nlinarith); have hn1800 : 1800 ≤ n := (by omega)
  have hnk : k ≤ n - 1 := (by omega); let ℓ := q + ℓ' - (n - 1); let T_max := 2 * ℓ' - 2
  have hℓ_ge : ℓ' ≤ ℓ := (by dsimp [ℓ]; omega)
  have hT_le_n : T_max ≤ n := (by dsimp [T_max]; omega)
  have hu_compl (I : Finset (Fin q)) (hIc : I.card = ℓ) :
      k * ℓ' ≤ (colorTokens (k * n) q hq I).card := by
    have hsum := card_colorTokens_add_compl (N := k * n) hq I
    have hc := card_tokens_compl_le (by omega) hn hq hnq Iᶜ
    rw [card_compl, Fintype.card_fin, hIc, show q - ℓ = n - 1 - ℓ' by dsimp [ℓ]; omega] at hc
    have hk_eq : k * (n - 1 - ℓ') + k = k * (n - ℓ') := by
      rw [← mul_add_one, show n - 1 - ℓ' + 1 = n - ℓ' by omega]
    have hkn_eq : k * ℓ' + k * (n - ℓ') = k * n := by rw [← mul_add, Nat.add_sub_cancel' (by omega)]
    omega
  let Ev := badColorEvent n k q ℓ hq \ badColorEvent n k q (ℓ - 1) hq
  change (colouredOutProb n k).real Ev ≤ _
  have hEv_inter : Ev = Ev ∩ {ω | True} := (Set.inter_univ _).symm
  have hT_cb : ∀ S : OutChoice n k, True → ∀ c_cnt t_cnt : ℕ, q - ℓ + 2 ≤ c_cnt →
      t_cnt ≤ 2 * (n - c_cnt) → 2 * t_cnt ≤ 3 * (n - c_cnt) + parallelPairCount S →
      t_cnt ≤ T_max := fun _ _ c_cnt t_cnt hc ht1 _ ↦ by dsimp [ℓ, T_max] at hc ⊢; omega
  have hzero (u_min : ℕ) (hu0 : 1 ≤ u_min)
      (hu : ∀ I : Finset (Fin q), I.card = ℓ → u_min ≤ (colorTokens (k * n) q hq I).card)
      (hem : ∀ t ∈ Icc 1 T_max, ¬ u_min ≤ k * t) : (colouredOutProb n k).real Ev ≤ 0 := by
    have hmv := min_violation_prob_le (n := n) (k := k) (q := q) (ℓ := ℓ) (T_max := T_max)
      (u_min := u_min) (M := 0) (by omega) hnk hq (by omega) hT_le_n hu0
      (fun _ ↦ True) hu (fun _ _ ↦ Nat.zero_le _) hT_cb
    rwa [filter_eq_empty_iff.mpr hem, sum_empty, mul_zero, ← hEv_inter] at hmv
  by_cases hℓ'eq1 : ℓ' = 1
  · simp only [hℓ'eq1, ↓reduceIte]; exact hzero (k * ℓ') (by nlinarith) hu_compl fun t ht ↦ by
      have := (mem_Icc.mp ht).1; have : t ≤ 2 * ℓ' - 2 := (mem_Icc.mp ht).2; omega
  · simp only [hℓ'eq1, ↓reduceIte]; have hℓ'2 : 2 ≤ ℓ' := (by omega); let ρ := (k * n) / q
    by_cases hρ1 : ρ ≤ 1
    · have hρ_eq1 : ρ = 1 := by have : 1 ≤ ρ := Nat.div_pos hqk.le hq; omega
      let u_min := k * n - 2 * (n - 1 - ℓ'); have h3n : 3 * n ≤ k * n := Nat.mul_le_mul_right n hk
      refine (hzero u_min (by dsimp [u_min]; omega) (fun I hIc ↦ ?_)
        (fun t ht ↦ ?_)).trans (by positivity)
      · have hsum := card_colorTokens_add_compl (N := k * n) hq I
        have hKJ_le : (colorTokens (k * n) q hq Iᶜ).card ≤ 2 * (n - 1 - ℓ') := by
          rw [card_colorTokens_eq_sum]; refine (sum_le_sum (g := fun _ ↦ 2) fun c _ ↦
            (card_filter_equitableColor_le (k * n) q hq c).trans
              (by dsimp [ρ] at hρ_eq1; omega)).trans_eq ?_
          rw [sum_const, card_compl, Fintype.card_fin, hIc, smul_eq_mul, mul_comm]
          congr 1; dsimp [ℓ]; omega
        dsimp [u_min]; omega
      · have hkt : k * t ≤ 2 * k * ℓ' := (Nat.mul_le_mul_left k
          ((mem_Icc.mp ht).2.trans (by dsimp [T_max]; omega : T_max ≤ 2 * ℓ'))).trans_eq (by ring)
        have h2kn : 2 * k * ℓ' < n := (by nlinarith); dsimp [u_min]; omega
    · have hρ2 : 2 ≤ ρ := (by omega)
      have h2q_kn : 2 * q ≤ k * n := (Nat.mul_le_mul_right q hρ2).trans (Nat.div_mul_le_self _ _)
      have hmv := min_violation_prob_le (n := n) (k := k) (q := q) (ℓ := ℓ) (T_max := T_max)
        (u_min := k * ℓ') (M := ρ * ℓ + 3 * ℓ') (by omega) hnk hq (by omega) hT_le_n (by nlinarith)
        (fun _ ↦ True) hu_compl (fun I hIc ↦ by
          have hu1 : ρ * ℓ ≤ (colorTokens (k * n) q hq I).card := by
            rw [mul_comm, ← hIc]; exact card_colorTokens_ge hq I
          have hu2 := hu_compl I hIc; nlinarith) hT_cb
      rw [← hEv_inter] at hmv; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hℓ'_pos : (0 : ℝ) < (ℓ' : ℝ) := Nat.cast_pos.mpr hℓ'1
      have hq_t_le1 (t : ℕ) (ht : t ≤ T_max) :
          (q.choose ℓ : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (ρ * ℓ) ≤ 1 := by
        have htn1 : (t : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (Nat.cast_le.mpr (ht.trans hT_le_n))
        have hbase_le : (Real.exp 1 * (q : ℝ) / (ℓ : ℝ)) * ((t : ℝ) / (n : ℝ)) ^ 2 ≤ 1 := by
          have ht2 : (t : ℝ) ≤ 2 * (ℓ' : ℝ) := by exact_mod_cast (by dsimp [T_max] at ht; omega)
          have hq_le : 2 * (q : ℝ) ≤ (k : ℝ) * (n : ℝ) := by exact_mod_cast h2q_kn
          have hℓ_ge_r : (ℓ' : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ_ge
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have hprod : (Real.exp 1 * (q : ℝ) / (ℓ : ℝ)) * ((t : ℝ) / (n : ℝ)) ^ 2 ≤
              (2 * Real.exp 1 * (k : ℝ) * (ℓ' : ℝ)) / (n : ℝ) := by
            calc (Real.exp 1 * (q : ℝ) / (ℓ : ℝ)) * ((t : ℝ) / (n : ℝ)) ^ 2
                ≤ (Real.exp 1 * ((k : ℝ) * (n : ℝ) / 2) / (ℓ' : ℝ)) *
                    ((2 * (ℓ' : ℝ)) / (n : ℝ)) ^ 2 :=
                  mul_le_mul (div_le_div₀ (by positivity) (by nlinarith [Real.exp_pos 1, hq_le])
                    hℓ'_pos hℓ_ge_r) (pow_le_pow_left₀ (by positivity) (by gcongr) 2)
                    (by positivity) (by positivity)
              _ = _ := by field_simp [hℓ'_pos.ne', hn_pos.ne']
          refine hprod.trans ((div_le_one hn_pos).mpr ?_)
          have h200r : (200 : ℝ) * (k : ℝ) ^ 2 * (ℓ' : ℝ) ≤ (n : ℝ) := by exact_mod_cast h200
          have hk3r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          nlinarith [mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ (k : ℝ) ^ 2 by nlinarith)
            (by positivity : (0 : ℝ) ≤ ℓ')]
        refine (mul_le_mul (nat_choose_le_exp_pow q ℓ (by omega))
          (pow_le_pow_of_le_one (by positivity) htn1 (Nat.mul_le_mul_right ℓ hρ2))
          (by positivity) (by positivity)).trans ?_
        rw [pow_mul, ← mul_pow]; exact pow_le_one₀ (by positivity) hbase_le
      refine hmv.trans ?_; rw [mul_sum]
      refine ((sum_congr rfl fun t _ ↦ by rw [pow_add]; ring).trans_le
        (sum_le_sum fun t ht ↦ mul_le_of_le_one_left (by positivity)
          (hq_t_le1 t (mem_Icc.mp (mem_filter.mp ht).1).2))).trans
        (small_general_tsum_le hn1800 hℓ'2 h1800l _)

/-- For every $k \ge 3$, $n \ge k + 2$, and $n - 1 \le q < k n$, the probability of a minimal
bad-colour violation at $\ell(\ell') = q + \ell' - (n - 1)$ across the generalized small regime
$1 \le \ell' \le n / (200 k^2)$ is at most $48 / n^2$, uniformly in $q$. -/
theorem small_regime_general_prob_le {n k q : ℕ} (hk : 3 ≤ k) (hn : k + 2 ≤ n) (hq : 0 < q)
    (hnq : n - 1 ≤ q) (hqk : q < k * n) :
    (colouredOutProb n k).real (⋃ ℓ' ∈ Finset.Icc 1 (n / (200 * k ^ 2)),
      badColorEvent n k q (q + ℓ' - (n - 1)) hq \
        badColorEvent n k q (q + ℓ' - (n - 1) - 1) hq) ≤ 48 / (n : ℝ) ^ 2 := by
  have := isProbabilityMeasure_colouredOutProb (n := n) (k := k) (by omega)
  let L := n / (200 * k ^ 2)
  calc (colouredOutProb n k).real _
      ≤ ∑ ℓ' ∈ Icc 1 L, (if ℓ' = 1 then 0 else 48 / (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ℓ') :=
        (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun ℓ' hℓ' ↦
          small_general_single_prob_le hk hn hq hnq hqk (mem_Icc.mp hℓ').1 (mem_Icc.mp hℓ').2)
    _ ≤ ∑ ℓ' ∈ Icc 1 L, (48 / (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ℓ') :=
        sum_le_sum fun ℓ' _ ↦ by split_ifs <;> [positivity; exact le_rfl]
    _ = 48 / (n : ℝ) ^ 2 * ∑ ℓ' ∈ Icc 1 L, (1 / 2 : ℝ) ^ ℓ' := by rw [← mul_sum]
    _ ≤ 48 / (n : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_left (sum_pow_half_Icc_le_one L) (by positivity)).trans_eq (mul_one _)

/-- For every fixed $k \ge 3$ and colour sequence $q(n)$ satisfying $n - 1 \le q(n) < k n$
eventually, w.h.p. no minimal bad-colour violation occurs in the generalized small regime
$1 \le \ell' \le n / (200 k^2)$. -/
theorem not_mem_badColorEvent_small_general_whp (k : ℕ) (hk : 3 ≤ k) (qn : ℕ → ℕ)
    (hqn : ∀ n, 0 < qn n) (hq_range : ∀ᶠ n in Filter.atTop, n - 1 ≤ qn n ∧ qn n < k * n) :
    Whp fun n ↦ (colouredOutProb n k).real (⋃ ℓ' ∈ Finset.Icc 1 (n / (200 * k ^ 2)),
      badColorEvent n k (qn n) (qn n + ℓ' - (n - 1)) (hqn n) \
        badColorEvent n k (qn n) (qn n + ℓ' - (n - 1) - 1) (hqn n))ᶜ := by
  apply Whp.of_one_sub_tendsto_zero
  have htend : Filter.Tendsto (fun n : ℕ ↦ (48 : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hpr {n : ℕ} (hn : k + 2 ≤ n) : IsProbabilityMeasure (colouredOutProb n k) :=
    isProbabilityMeasure_colouredOutProb (by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (k + 2)] with n hn
    have := hpr hn; exact sub_nonneg.mpr measureReal_le_one
  · filter_upwards [Filter.eventually_ge_atTop (k + 2), hq_range] with n hn ⟨hnq, hqk⟩
    have := hpr hn; rw [measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one, sub_sub_cancel]
    exact small_regime_general_prob_le hk hn (hqn n) hnq hqk

end Papers.arxiv_2210_01327
