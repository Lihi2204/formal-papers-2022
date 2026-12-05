module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.KruskalTree
public import Papers.toc_v018a016.MatMulUpperBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for the Kruskal Operator (§5.7: Lemmas 5.11 and 5.12)

This module proves the Section 5.7 upper bounds for the uniform `ℓ`-linear Kruskal operator
`kruskalMap F ℓ n r` via zero-padded lifted matrix multiplication realizations:

* `paddedKruskalOfLift`: embeds `kruskalMap F ℓ n r` into `kruskalLiftMap F ℓ c b q k tb` whenever
  `n ≤ c ^ q` and `r ≤ b ^ k * c ^ tb`.
* **Lemma 5.11 (`lemma_5_11_kruskal_ge`, `lemma_5_11_kruskal_le`)**: for `ℓ ≥ 1` and `ε > 0`,
  `O(n^{⌈ℓ/2⌉(ω + ε - 1)} r)` when `r ≥ n^{⌈ℓ/2⌉}`, and
  `O(n^{2⌈ℓ/2⌉} r^{ω + ε - 2})` when `r ≤ n^{⌈ℓ/2⌉}`.
* **Lemma 5.12 (`lemma_5_12_kruskal_rect`)**: for `ℓ ≥ 1`, `ρ > 0`, `ε > 0`, and `r = ⌊n^ρ⌋`,
  `O(n^{⌈ℓ/2⌉ · ω(ρ / ⌈ℓ/2⌉) + ε})`.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Zero-padding `kruskalMap` into `kruskalLiftMap` -/

/-- Zero-padded realization of `kruskalMap F ℓ n r` obtained from any `Realization` of
`kruskalLiftMap F ℓ c b q k tb` when `n ≤ c ^ q` and `r ≤ b ^ k * c ^ tb`. -/
@[expose] noncomputable def paddedKruskalOfLift {F : Type*} [CommSemiring F]
    {ℓ c b q k tb n r : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q)
    (hn : 0 < n) (hr : 0 < r)
    (hn_le : n ≤ c ^ q) (hr_le : r ≤ b ^ k * c ^ tb)
    (R : Realization (kruskalLiftMap F ℓ c b q k tb hℓ hc hb hq)) :
    PaddedRealization (kruskalMap F ℓ n r hℓ hn hr) :=
  let h : ℕ := (ℓ + 1) / 2
  let _ := instFintypeKruskalInnerIdx b c k tb
  let en : Fin n ↪ (Fin q → Fin c) :=
    embedFinOfLeCard (by simpa [Fintype.card_pi, Fintype.card_fin] using hn_le)
  have hcard_inner :
      Fintype.card (Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb)) =
        b ^ k * c ^ tb := by
    rw [Fintype.card_pi, Fintype.prod_sum_type]
    change (∏ _ : ULift (Fin k), Fintype.card (Fin b)) * (∏ _ : Fin tb, Fintype.card (Fin c)) = _
    simp [Fintype.card_fin]
  let er : Fin r ↪ Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb) :=
    embedFinOfLeCard (hcard_inner.symm ▸ hr_le)
  let inEmbed (s : Fin ℓ) :
      Position Bool (kruskalInIdx n r ℓ s) ↪
        Position (Fin q ⊕ KruskalInnerMode k tb) (kruskalLiftInIdx b c q k tb) :=
    { toFun := fun pos e =>
        match e with
        | .inl i => en (pos true) i
        | .inr m => er (pos false) m
      inj' := fun p₁ p₂ hEq => by
        funext x
        cases x with
        | true => exact en.injective (funext fun i => congrFun hEq (.inl i))
        | false => exact er.injective (funext fun m => congrFun hEq (.inr m)) }
  let outEmbed :
      Position (Fin ℓ) (fun _ => Fin n) ↪
        Position ((Fin h ⊕ Fin h) × Fin q) (fun _ => Fin c) :=
    { toFun := fun pos ⟨slot, i⟩ =>
        match slot with
        | .inl s => en (pos ⟨s.1, by omega⟩) i
        | .inr s => if hs : h + s.1 < ℓ then en (pos ⟨h + s.1, hs⟩) i else ⟨0, hc⟩
      inj' := fun p₁ p₂ hEq => by
        funext s
        apply en.injective
        funext i
        by_cases hs : s.1 < h
        · exact congrFun hEq (.inl ⟨s.1, hs⟩, i)
        · have hadd : h + (s.1 - h) < ℓ := by omega
          have h1 := congrFun hEq (.inr ⟨s.1 - h, by omega⟩, i)
          dsimp only at h1
          rw [dite_eq_left hadd, dite_eq_left hadd] at h1
          have hseq : (⟨h + (s.1 - h), hadd⟩ : Fin ℓ) = s := Fin.ext (by dsimp; omega)
          rwa [hseq] at h1 }
  { padded := kruskalLiftMap F ℓ c b q k tb hℓ hc hb hq
    arity_eq := rfl
    inEmbed := inEmbed
    outEmbed := outEmbed
    real := R
    hatTensor_eq := fun j j' => by
      classical
      let AL := kruskalLiftMap F ℓ c b q k tb hℓ hc hb hq
      let AK := kruskalMap F ℓ n r hℓ hn hr
      have hout_slot : ∀ (s : Fin ℓ) (i : Fin q),
          outEmbed j' (kruskalSlot ℓ s, i) = en (j' s) i := fun s i => by
        by_cases hs : s.1 < h
        · rw [kruskalSlot_of_lt hs]; rfl
        · rw [kruskalSlot_of_ge hs]
          have hadd : h + (s.1 - h) < ℓ := by omega
          change (if hs' : h + (s.1 - h) < ℓ then en (j' ⟨h + (s.1 - h), hs'⟩) i else ⟨0, hc⟩) = _
          rw [dite_eq_left hadd]
          have hseq : (⟨h + (s.1 - h), hadd⟩ : Fin ℓ) = s := Fin.ext (by dsimp only; omega)
          rw [hseq]
      let jK : ∀ s : Fin ℓ, Position Bool (kruskalInIdx n r ℓ s) := fun s => j s
      let jK' : Position (Fin ℓ) (fun _ => Fin n) := j'
      let jL : ∀ s : Fin AL.arity, Position (AL.inModes s) (AL.inIdx s) :=
        fun s => inEmbed s (jK s)
      let jL' : Position AL.outModes AL.outIdx := outEmbed jK'
      have hite_pos : ∀ {Q : Prop} {dQ : Decidable Q} {a b : F} (hQ : Q),
          @ite F Q dQ a b = a := by
        intro Q dQ a b hQ; cases dQ with | isTrue _ => rfl | isFalse hf => exact absurd hQ hf
      have hite_neg : ∀ {Q : Prop} {dQ : Decidable Q} {a b : F} (hQ : ¬Q),
          @ite F Q dQ a b = b := by
        intro Q dQ a b hQ; cases dQ with | isTrue ht => exact absurd ht hQ | isFalse _ => rfl
      change AL.hatTensor (AL.combinePos jL jL') = AK.hatTensor (AK.combinePos j j')
      rw [hatTensor_kruskalLiftMap hℓ hc hb hq jL jL', hatTensor_kruskalMap hℓ hn hr j j']
      have hequiv :
          ((∀ s : Fin ℓ, ∀ i : Fin q,
              (jL s (.inl i) : Fin c) = jL' (kruskalSlot ℓ s, i)) ∧
            (∀ s : Fin ℓ, ∀ m : KruskalInnerMode k tb,
              jL s (.inr m) = jL ⟨0, hℓ⟩ (.inr m))) ↔
          ((∀ s : Fin ℓ, jK s true = jK' s) ∧
            (∀ s : Fin ℓ, jK s false = jK ⟨0, hℓ⟩ false)) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun s => en.injective (funext fun i => (h1 s i).trans (hout_slot s i)),
            fun s => er.injective (funext fun m => h2 s m)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun s i => (congrFun (congrArg en (h1 s)) i).trans (hout_slot s i).symm,
            fun s m => congrFun (congrArg er (h2 s)) m⟩
      by_cases hp : (∀ s : Fin ℓ, jK s true = jK' s) ∧ (∀ s : Fin ℓ, jK s false = jK ⟨0, hℓ⟩ false)
      · exact (hite_pos (hequiv.mpr hp)).trans (hite_pos hp).symm
      · exact (hite_neg (fun h' => hp (hequiv.mp h'))).trans (hite_neg hp).symm }

/-! ### Lemma 5.11: Kruskal operator via square fast matrix multiplication -/

/-- **Lemma 5.11 (Part 1, `r ≥ n ^ ⌈ℓ/2⌉`)**: For `ℓ ≥ 1` and `ε > 0`, the uniform `ℓ`-linear
Kruskal operator `⟨n, ..., n | r⟩` with `r ≥ n^{⌈ℓ/2⌉}` admits a zero-padded tensor network
execution of cost and arithmetic operation count `O(n^{⌈ℓ/2⌉(ω + ε - 1)} r)`. -/
theorem lemma_5_11_kruskal_ge (F : Type*) [Field F] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, (hn : 1 ≤ n) → (hr : n ^ ((ℓ + 1) / 2) ≤ r) →
      ∃ (P : PaddedRealization (kruskalMap F ℓ n r (by omega) (by omega)
            (lt_of_lt_of_le (pow_pos (by omega) _) hr)))
        (t : BinTree (P.real.attach 0).V),
        (P.real.attach 0).IsLoopless ∧
        (P.real.attach 0).IsExecTree t ∧
        (P.real.cost : ℝ) ≤
          C * (n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * (omegaRank F + ε - 1)) * (r : ℝ) ∧
        ((P.real.attach 0).execTreeCost t : ℝ) ≤
          C * (n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * (omegaRank F + ε - 1)) * (r : ℝ) ∧
        ((P.real.attach 0).execTreeArithOpCount t : ℝ) ≤
          C * (n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * (omegaRank F + ε - 1)) * (r : ℝ) := by
  let h : ℕ := (ℓ + 1) / 2
  have hh_pos : 0 < h := by dsimp only [h]; omega
  have hh_rpos : (0 : ℝ) < h := by exact_mod_cast hh_pos
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨c, d, hc2, hd_ge, hd_hi, hrank0⟩ :=
    exists_base_mm_rank_of_gt_omegaTriple_nat F (a := 1) (b := 1) (e := 1) hδ
  simp only [pow_one] at hd_ge hd_hi
  have hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm c c c : Cslib.Tensor F _ _ _) :=
    rank_mm_of_le_triple (by simp) (by simp) (by simp) hrank0
  have hω_eq : omegaTriple F (1 : ℕ) (1 : ℕ) (1 : ℕ) = omegaRank F := by
    have ⟨hlo, hhi⟩ := omega_clique_bounds F (v := 3) (le_refl 3)
    norm_num at hlo hhi ⊢; linarith
  rw [hω_eq] at hd_hi
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc2)
  have hd_pos : 0 < d := lt_of_lt_of_le (Nat.mul_pos hc1 hc1) ((le_max_left _ _).trans hd_ge)
  have hd_rpos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hω_ge2 : 2 ≤ omegaRank F := (omegaRank_bounds F).1
  let α_log : ℝ := 1 / Real.log (c : ℝ)
  let C_log : ℝ := (3 * (h : ℝ) * α_log + 3 * (h : ℝ) + 4) * (1 / ((h : ℝ) * (ε / 2)) + 1)
  let C_main : ℝ := (c : ℝ) ^ (h + 2) * C_log * (d : ℝ) ^ h
  let C_side : ℝ := ((2 * h + 1 : ℕ) : ℝ) * (c : ℝ) ^ (2 * h + 1)
  let C_const : ℝ := C_main + C_side
  have hC_pos : 0 < C_const := by
    dsimp only [C_const, C_main, C_side, C_log, α_log]; positivity
  refine ⟨C_const, hC_pos, fun n r hn hnr => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (pow_pos (by omega) _) hnr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr_pos
  obtain ⟨q, hq1, hn_le_cq, hcq1_le_n, hq_log⟩ := exists_pow_bracket hc2 hn
  obtain ⟨t_r, htr1, hr_le_ctr, hctr1_le_r, _⟩ := exists_pow_bracket hc2 hr_pos
  let k : ℕ := h * q
  have hk1 : 1 ≤ k := Nat.mul_pos hh_pos hq1
  let t' : ℕ := max k t_r
  let tb : ℕ := t' - k
  have hRow : (ℓ + 1) / 2 * q = k + 0 := by dsimp only [k, h]; omega
  have hktb : k + tb = t' := by dsimp only [tb, t']; omega
  have hr_le_prod : r ≤ c ^ k * c ^ tb := by
    rw [← pow_add, hktb]
    exact hr_le_ctr.trans (Nat.pow_le_pow_right hc1 (le_max_right _ _))
  -- Build `Rk → Rspec → Rkrusk → P`.
  obtain ⟨hll_att, _, tk, htk, htk_cost, htk_op⟩ :=
    exists_mm_kronPow_execTree F c c c d hc1 hc1 hc1 hd_pos hrank hd_ge k hk1
  let Rk := (mmStarRealization F c c c d hc1 hc1 hc1 hd_pos hrank).kronPow k hk1
  have hll_k : Rk.core.IsLoopless := Realization.core_isLoopless_of_attach hll_att
  obtain ⟨hll_s, tspec, htspec, hcost_s, harith_s⟩ :=
    exists_matMulSpec_execTree hc1 hc1 hc1 hc1 hk1 (ta := 0) (tb := tb) (tc := 0) Rk hll_k tk htk
  let Rspec := matMulSpecRealization hc1 hc1 hc1 hc1 hk1 (ta := 0) (tb := tb) (tc := 0) Rk
  obtain ⟨hll_L, tL, htL, hcost_L, harith_L⟩ :=
    exists_kruskalLift_execTree (by omega : 0 < ℓ) hc1 hc1 hq1 hk1 hRow Rspec hll_s tspec htspec
  let Rkrusk := kruskalLiftRealization (by omega : 0 < ℓ) hc1 hc1 hq1 hk1 hRow Rspec
  let P := paddedKruskalOfLift (by omega : 0 < ℓ) hc1 hc1 hq1 (by omega : 0 < n) hr_pos
    hn_le_cq hr_le_prod Rkrusk
  -- Key natural-number and real inequalities.
  have hcq_le : c ^ q ≤ c * n := by
    have hq_eq : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq_eq, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left c hcq1_le_n
  have hchq_le : c ^ (h * q) ≤ c ^ h * n ^ h := by
    rw [mul_comm, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hcq_le h
  have hct'_le : c ^ t' ≤ c ^ h * r := by
    by_cases hle : k ≤ t_r
    · have ht'_eq : t' = t_r := max_eq_right hle
      rw [ht'_eq]
      have ht_eq : t_r = (t_r - 1) + 1 := by omega
      have h1 : c ^ t_r ≤ c * r := by
        conv_lhs => rw [ht_eq, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left c hctr1_le_r
      exact h1.trans (Nat.mul_le_mul_right r (by simpa using Nat.pow_le_pow_right hc1 hh_pos))
    · have ht'_eq : t' = k := max_eq_left (by omega)
      rw [ht'_eq]
      exact hchq_le.trans (Nat.mul_le_mul_left (c ^ h) hnr)
  have hnh_le_ck : n ^ h ≤ c ^ k := by
    dsimp only [k]
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hn_le_cq h
  have hctb_le : ((c ^ tb : ℕ) : ℝ) ≤ (c : ℝ) ^ h * (r : ℝ) / (n : ℝ) ^ h := by
    rw [le_div_iff₀ (pow_pos hn0 h)]
    calc ((c ^ tb : ℕ) : ℝ) * (n : ℝ) ^ h
        ≤ ((c ^ tb : ℕ) : ℝ) * ((c ^ k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hnh_le_ck) (Nat.cast_nonneg _)
      _ = ((c ^ (k + tb) : ℕ) : ℝ) := by push_cast; rw [pow_add]; ring
      _ = ((c ^ t' : ℕ) : ℝ) := by rw [hktb]
      _ ≤ (c : ℝ) ^ h * (r : ℝ) := by exact_mod_cast hct'_le
  have hdk_le : ((d ^ k : ℕ) : ℝ) ≤
      (d : ℝ) ^ h * (n : ℝ) ^ ((h : ℝ) * (omegaRank F + ε / 2)) := by
    have hpow1 : (d : ℝ) ^ (q - 1) ≤ (n : ℝ) ^ (omegaRank F + ε / 2) := by
      have hcq1_r : (c : ℝ) ^ (q - 1) ≤ (n : ℝ) := by exact_mod_cast hcq1_le_n
      calc (d : ℝ) ^ (q - 1)
          = (d : ℝ) ^ ((q - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((c : ℝ) ^ (omegaRank F + ε / 2)) ^ ((q - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow hd_rpos.le hd_hi (Nat.cast_nonneg _)
        _ = ((c : ℝ) ^ ((q - 1 : ℕ) : ℝ)) ^ (omegaRank F + ε / 2) := by
            rw [← Real.rpow_mul hc0.le, ← Real.rpow_mul hc0.le, mul_comm]
        _ = ((c : ℝ) ^ (q - 1)) ^ (omegaRank F + ε / 2) := by rw [Real.rpow_natCast]
        _ ≤ (n : ℝ) ^ (omegaRank F + ε / 2) :=
            Real.rpow_le_rpow (by positivity) hcq1_r (by linarith)
    have hq_eq : q = (q - 1) + 1 := by omega
    have hdq : (d : ℝ) ^ q ≤ (d : ℝ) * (n : ℝ) ^ (omegaRank F + ε / 2) := by
      calc (d : ℝ) ^ q = (d : ℝ) ^ (q - 1) * (d : ℝ) := by conv_lhs => rw [hq_eq, pow_succ]
        _ ≤ (n : ℝ) ^ (omegaRank F + ε / 2) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hpow1 hd_rpos.le
        _ = (d : ℝ) * (n : ℝ) ^ (omegaRank F + ε / 2) := mul_comm _ _
    push_cast
    dsimp only [k]
    rw [mul_comm h q, pow_mul]
    calc ((d : ℝ) ^ q) ^ h
        ≤ ((d : ℝ) * (n : ℝ) ^ (omegaRank F + ε / 2)) ^ h :=
          pow_le_pow_left₀ (by positivity) hdq h
      _ = (d : ℝ) ^ h * ((n : ℝ) ^ (omegaRank F + ε / 2)) ^ (h : ℝ) := by
          rw [mul_pow, Real.rpow_natCast]
      _ = (d : ℝ) ^ h * (n : ℝ) ^ ((h : ℝ) * (omegaRank F + ε / 2)) := by
          rw [← Real.rpow_mul hn0.le, mul_comm (omegaRank F + ε / 2)]
  have h3k_le : ((3 * k + 1 : ℕ) : ℝ) ≤ C_log * (n : ℝ) ^ ((h : ℝ) * (ε / 2)) := by
    have hlog := log_add_one_le_rpow (mul_pos hh_rpos hδ) hn
    have hq_r : (q : ℝ) ≤ α_log * Real.log (n : ℝ) + 1 := by
      simpa only [α_log, one_div_mul_eq_div] using hq_log
    have hlin : ((3 * k + 1 : ℕ) : ℝ) ≤
        (3 * (h : ℝ) * α_log + 3 * (h : ℝ) + 4) * (Real.log (n : ℝ) + 1) := by
      have hk_r : (k : ℝ) = (h : ℝ) * (q : ℝ) := by dsimp only [k]; push_cast; rfl
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have hα_nn : 0 ≤ α_log := by dsimp only [α_log]; positivity
      have hk_le : (k : ℝ) ≤ (h : ℝ) * α_log * Real.log (n : ℝ) + (h : ℝ) := by
        rw [hk_r]
        have := mul_le_mul_of_nonneg_left hq_r hh_rpos.le
        linarith
      have hnn1 : 0 ≤ (h : ℝ) * α_log := mul_nonneg hh_rpos.le hα_nn
      have hnn2 : 0 ≤ (h : ℝ) * Real.log (n : ℝ) := mul_nonneg hh_rpos.le hlog_nn
      have hcast_k : ((3 * k + 1 : ℕ) : ℝ) = 3 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast_k]; linarith
    calc ((3 * k + 1 : ℕ) : ℝ)
        ≤ (3 * (h : ℝ) * α_log + 3 * (h : ℝ) + 4) * (Real.log (n : ℝ) + 1) := hlin
      _ ≤ (3 * (h : ℝ) * α_log + 3 * (h : ℝ) + 4) *
            ((1 / ((h : ℝ) * (ε / 2)) + 1) * (n : ℝ) ^ ((h : ℝ) * (ε / 2))) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C_log * (n : ℝ) ^ ((h : ℝ) * (ε / 2)) := by dsimp only [C_log]; ring
  set exp : ℝ := (h : ℝ) * (omegaRank F + ε - 1)
  have hnh_le_exp : (n : ℝ) ^ h ≤ (n : ℝ) ^ exp := by
    rw [← Real.rpow_natCast (n : ℝ) h]
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    dsimp only [exp]; nlinarith
  have hmain_real : ((c ^ tb * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) ≤
      C_main * (n : ℝ) ^ exp * (r : ℝ) := by
    have hcast : ((c ^ tb * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) =
        ((c ^ tb : ℕ) : ℝ) * (((3 * k + 1 : ℕ) : ℝ) * (((d ^ k : ℕ) : ℝ) * (c : ℝ) ^ 2)) := by
      push_cast; ring
    rw [hcast]
    have hprod := mul_le_mul hctb_le
      (mul_le_mul h3k_le
        (mul_le_mul_of_nonneg_right hdk_le (show (0 : ℝ) ≤ (c : ℝ) ^ 2 by positivity))
        (by positivity) (by positivity))
      (by positivity) (by positivity)
    have hrpow_id : (n : ℝ) ^ ((h : ℝ) * (ε / 2)) *
        (n : ℝ) ^ ((h : ℝ) * (omegaRank F + ε / 2)) / (n : ℝ) ^ h = (n : ℝ) ^ exp := by
      rw [← Real.rpow_add hn0, ← Real.rpow_natCast (n : ℝ) h, ← Real.rpow_sub hn0]
      congr 1; dsimp only [exp]; ring
    calc _ ≤ ((c : ℝ) ^ h * (r : ℝ) / (n : ℝ) ^ h) *
          ((C_log * (n : ℝ) ^ ((h : ℝ) * (ε / 2))) *
            (((d : ℝ) ^ h * (n : ℝ) ^ ((h : ℝ) * (omegaRank F + ε / 2))) * (c : ℝ) ^ 2)) := hprod
      _ = ((c : ℝ) ^ h * (c : ℝ) ^ 2) * C_log * (d : ℝ) ^ h *
            ((n : ℝ) ^ ((h : ℝ) * (ε / 2)) *
              (n : ℝ) ^ ((h : ℝ) * (omegaRank F + ε / 2)) / (n : ℝ) ^ h) * (r : ℝ) := by ring
      _ = C_main * (n : ℝ) ^ exp * (r : ℝ) := by rw [hrpow_id, ← pow_add]
  have hside_prod : ((c ^ (h * q) * (c ^ k * c ^ tb) : ℕ) : ℝ) ≤
      (c : ℝ) ^ (2 * h) * (n : ℝ) ^ exp * (r : ℝ) := by
    have hnat : c ^ (h * q) * (c ^ k * c ^ tb) ≤ c ^ (2 * h) * n ^ h * r := by
      rw [← pow_add, hktb]
      calc c ^ (h * q) * c ^ t'
          ≤ (c ^ h * n ^ h) * (c ^ h * r) := Nat.mul_le_mul hchq_le hct'_le
        _ = c ^ (2 * h) * n ^ h * r := by rw [two_mul, pow_add]; ring
    calc ((c ^ (h * q) * (c ^ k * c ^ tb) : ℕ) : ℝ)
        ≤ (c : ℝ) ^ (2 * h) * (n : ℝ) ^ h * (r : ℝ) := by exact_mod_cast hnat
      _ ≤ (c : ℝ) ^ (2 * h) * (n : ℝ) ^ exp * (r : ℝ) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnh_le_exp (by positivity)) hr0.le
  have hM_cc : max (c * c) (max (c * c) (c * c)) = c * c := by omega
  have hmax_cc : max c c = c := max_self c
  have hspec_op_nat : (Rspec.attach 0).execTreeArithOpCount tspec ≤
      c ^ tb * ((3 * k + 1) * (d ^ k * (c * c))) := by
    rw [hM_cc] at htk_op
    simpa [Nat.zero_add, Nat.add_zero] using harith_s.trans (Nat.mul_le_mul_left _ htk_op)
  have hspec_cost_nat : (Rspec.attach 0).execTreeCost tspec ≤
      max (c * (c ^ (h * q) * (c ^ k * c ^ tb)))
        (c ^ tb * ((3 * k + 1) * (d ^ k * (c * c)))) := by
    rw [hM_cc] at htk_cost
    have h2 : c ^ tb * (Rk.attach 0).execTreeCost tk ≤
        c ^ tb * ((3 * k + 1) * (d ^ k * (c * c))) :=
      Nat.mul_le_mul_left (c ^ tb) (htk_cost.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have hfold_eq : c * (c ^ k * c ^ k * c ^ tb) = c * (c ^ (h * q) * (c ^ k * c ^ tb)) := by
      dsimp only [k]; ring
    refine hcost_s.trans ?_
    simp only [Nat.zero_add, Nat.add_zero, hfold_eq]
    exact max_le (le_max_left _ _) (max_le (le_max_left _ _) (h2.trans (le_max_right _ _)))
  have hCmain_nn : 0 ≤ C_main := by dsimp only [C_main, C_log, α_log]; positivity
  have hCside_nn : 0 ≤ C_side := by dsimp only [C_side]; positivity
  have hside_c : ((c * (c ^ (h * q) * (c ^ k * c ^ tb)) : ℕ) : ℝ) ≤
      C_side * (n : ℝ) ^ exp * (r : ℝ) := by
    have h1 : ((c * (c ^ (h * q) * (c ^ k * c ^ tb)) : ℕ) : ℝ) ≤
        (c : ℝ) * ((c : ℝ) ^ (2 * h) * (n : ℝ) ^ exp * (r : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hside_prod hc0.le
    have h2 : (c : ℝ) ^ (2 * h + 1) ≤ C_side := by
      dsimp only [C_side]
      have hge1 : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
      exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hge1 (pow_nonneg hc0.le _))
    calc _ ≤ (c : ℝ) ^ (2 * h + 1) * (n : ℝ) ^ exp * (r : ℝ) := by
          simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h1
      _ ≤ C_side * (n : ℝ) ^ exp * (r : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn0.le _)) hr0.le
  have hside_2h : ((2 * (h - 1) * (c ^ (h * q) * (c ^ k * c ^ tb)) : ℕ) : ℝ) ≤
      C_side * (n : ℝ) ^ exp * (r : ℝ) := by
    have h1 : ((2 * (h - 1) * (c ^ (h * q) * (c ^ k * c ^ tb)) : ℕ) : ℝ) ≤
        ((2 * (h - 1) : ℕ) : ℝ) * ((c : ℝ) ^ (2 * h) * (n : ℝ) ^ exp * (r : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hside_prod (Nat.cast_nonneg _)
    have h2 : ((2 * (h - 1) : ℕ) : ℝ) * (c : ℝ) ^ (2 * h) ≤ C_side := by
      dsimp only [C_side]
      have hle_coef : ((2 * (h - 1) : ℕ) : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (h - 1) ≤ 2 * h + 1)
      have hle_pow : (c : ℝ) ^ (2 * h) ≤ (c : ℝ) ^ (2 * h + 1) := by
        have hc_ge1 : (1 : ℝ) ≤ c := by exact_mod_cast hc1
        rw [pow_succ]
        exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hc_ge1 (pow_nonneg hc0.le _))
      exact mul_le_mul hle_coef hle_pow (by positivity) (by positivity)
    calc _ ≤ (((2 * (h - 1) : ℕ) : ℝ) * (c : ℝ) ^ (2 * h)) * (n : ℝ) ^ exp * (r : ℝ) := by
          simpa [mul_assoc] using h1
      _ ≤ C_side * (n : ℝ) ^ exp * (r : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn0.le _)) hr0.le
  have harith_real : ((P.real.attach 0).execTreeArithOpCount tL : ℝ) ≤
      C_const * (n : ℝ) ^ exp * (r : ℝ) := by
    have hnat : (P.real.attach 0).execTreeArithOpCount tL ≤
        c ^ tb * ((3 * k + 1) * (d ^ k * (c * c))) +
          2 * (h - 1) * (c ^ (h * q) * (c ^ k * c ^ tb)) :=
      harith_L.trans (Nat.add_le_add_right hspec_op_nat _)
    have hcast : ((P.real.attach 0).execTreeArithOpCount tL : ℝ) ≤
        ((c ^ tb * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) +
          ((2 * (h - 1) * (c ^ (h * q) * (c ^ k * c ^ tb)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    dsimp only [C_const]; linarith
  have hcost_real : ((P.real.attach 0).execTreeCost tL : ℝ) ≤
      C_const * (n : ℝ) ^ exp * (r : ℝ) := by
    have hnat : (P.real.attach 0).execTreeCost tL ≤
        max (c * (c ^ (h * q) * (c ^ k * c ^ tb)))
          (c ^ tb * ((3 * k + 1) * (d ^ k * (c * c)))) := by
      rw [hmax_cc] at hcost_L
      exact hcost_L.trans (max_le hspec_cost_nat (le_max_left _ _))
    have hcast : ((P.real.attach 0).execTreeCost tL : ℝ) ≤
        max ((c * (c ^ (h * q) * (c ^ k * c ^ tb)) : ℕ) : ℝ)
          ((c ^ tb * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) := by
      rw [← Nat.cast_max]; exact_mod_cast hnat
    refine hcast.trans (max_le ?_ ?_)
    · have h1 : C_side ≤ C_const := by dsimp only [C_const]; linarith
      exact hside_c.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le _)) hr0.le)
    · have h1 : C_main ≤ C_const := by dsimp only [C_const]; linarith
      exact hmain_real.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le _)) hr0.le)
  have hreal_cost : (P.real.cost : ℝ) ≤ C_const * (n : ℝ) ^ exp * (r : ℝ) :=
    (by exact_mod_cast HyperTensorNetwork.netCost_le_execTreeCost hll_L htL :
      (P.real.cost : ℝ) ≤ _).trans hcost_real
  exact ⟨P, tL, hll_L, htL, hreal_cost, hcost_real, harith_real⟩

/-- **Lemma 5.11 (Part 2, `r ≤ n ^ ⌈ℓ/2⌉`)**: For `ℓ ≥ 1` and `ε > 0`, the uniform `ℓ`-linear
Kruskal operator `⟨n, ..., n | r⟩` with `1 ≤ r ≤ n^{⌈ℓ/2⌉}` admits a zero-padded tensor network
execution of cost and arithmetic operation count `O(n^{2⌈ℓ/2⌉} r^{ω + ε - 2})`. -/
theorem lemma_5_11_kruskal_le (F : Type*) [Field F] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, (hn : 1 ≤ n) → (hr1 : 1 ≤ r) → r ≤ n ^ ((ℓ + 1) / 2) →
      ∃ (P : PaddedRealization (kruskalMap F ℓ n r (by omega) (by omega) (by omega)))
        (t : BinTree (P.real.attach 0).V),
        (P.real.attach 0).IsLoopless ∧
        (P.real.attach 0).IsExecTree t ∧
        (P.real.cost : ℝ) ≤
          C * (n : ℝ) ^ (2 * ((ℓ + 1) / 2)) * (r : ℝ) ^ (omegaRank F + ε - 2) ∧
        ((P.real.attach 0).execTreeCost t : ℝ) ≤
          C * (n : ℝ) ^ (2 * ((ℓ + 1) / 2)) * (r : ℝ) ^ (omegaRank F + ε - 2) ∧
        ((P.real.attach 0).execTreeArithOpCount t : ℝ) ≤
          C * (n : ℝ) ^ (2 * ((ℓ + 1) / 2)) * (r : ℝ) ^ (omegaRank F + ε - 2) := by
  let h : ℕ := (ℓ + 1) / 2
  have hh_pos : 0 < h := by dsimp only [h]; omega
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨c, d, hc2, hd_ge, hd_hi, hrank0⟩ :=
    exists_base_mm_rank_of_gt_omegaTriple_nat F (a := 1) (b := 1) (e := 1) hδ
  simp only [pow_one] at hd_ge hd_hi
  have hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm c c c : Cslib.Tensor F _ _ _) :=
    rank_mm_of_le_triple (by simp) (by simp) (by simp) hrank0
  have hω_eq : omegaTriple F (1 : ℕ) (1 : ℕ) (1 : ℕ) = omegaRank F := by
    have ⟨hlo, hhi⟩ := omega_clique_bounds F (v := 3) (le_refl 3)
    norm_num at hlo hhi ⊢; linarith
  rw [hω_eq] at hd_hi
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc2)
  have hd_pos : 0 < d := lt_of_lt_of_le (Nat.mul_pos hc1 hc1) ((le_max_left _ _).trans hd_ge)
  have hd_rpos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hω_ge2 : 2 ≤ omegaRank F := (omegaRank_bounds F).1
  let α_log : ℝ := 1 / Real.log (c : ℝ)
  let C_log : ℝ := (3 * α_log + 7) * (1 / (ε / 2) + 1)
  let C_main : ℝ := (c : ℝ) ^ (4 * h + 2) * C_log * (d : ℝ)
  let C_side : ℝ := ((2 * h + 1 : ℕ) : ℝ) * (c : ℝ) ^ (2 * h + 2)
  let C_const : ℝ := C_main + C_side
  have hC_pos : 0 < C_const := by
    dsimp only [C_const, C_main, C_side, C_log, α_log]; positivity
  refine ⟨C_const, hC_pos, fun n r hn hr1 hr_le => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr1_r : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨q_n, hqn1, hn_le_cqn, hcqn1_le_n, _⟩ := exists_pow_bracket hc2 hn
  obtain ⟨k, hk1, hr_le_ck, hck1_le_r, hk_log⟩ := exists_pow_bracket hc2 hr1
  have hk_le_hq : k ≤ h * (q_n + 1) := by
    have hpow : c ^ (k - 1) ≤ c ^ (h * q_n) := by
      calc c ^ (k - 1) ≤ r := hck1_le_r
        _ ≤ n ^ h := hr_le
        _ ≤ (c ^ q_n) ^ h := Nat.pow_le_pow_left hn_le_cqn h
        _ = c ^ (h * q_n) := by rw [← pow_mul, mul_comm]
    have hsub : k - 1 ≤ h * q_n := (Nat.pow_le_pow_iff_right (by omega : 1 < c)).mp hpow
    have : h * (q_n + 1) = h * q_n + h := by ring
    omega
  let q : ℕ := q_n + 1
  have hq1 : 1 ≤ q := by dsimp only [q]; omega
  let ta : ℕ := h * q - k
  have hRow : (ℓ + 1) / 2 * q = k + ta := by
    change h * (q_n + 1) = k + (h * (q_n + 1) - k); omega
  have hn_le_cq : n ≤ c ^ q :=
    hn_le_cqn.trans (Nat.pow_le_pow_right hc1 (by dsimp only [q]; omega))
  have hr_le_prod : r ≤ c ^ k * c ^ 0 := by simpa using hr_le_ck
  -- Build `Rk → Rspec → Rkrusk → P`.
  obtain ⟨hll_att, _, tk, htk, htk_cost, htk_op⟩ :=
    exists_mm_kronPow_execTree F c c c d hc1 hc1 hc1 hd_pos hrank hd_ge k hk1
  let Rk := (mmStarRealization F c c c d hc1 hc1 hc1 hd_pos hrank).kronPow k hk1
  have hll_k : Rk.core.IsLoopless := Realization.core_isLoopless_of_attach hll_att
  obtain ⟨hll_s, tspec, htspec, hcost_s, harith_s⟩ :=
    exists_matMulSpec_execTree hc1 hc1 hc1 hc1 hk1 (ta := ta) (tb := 0) (tc := ta) Rk hll_k tk htk
  let Rspec := matMulSpecRealization hc1 hc1 hc1 hc1 hk1 (ta := ta) (tb := 0) (tc := ta) Rk
  obtain ⟨hll_L, tL, htL, hcost_L, harith_L⟩ :=
    exists_kruskalLift_execTree (by omega : 0 < ℓ) hc1 hc1 hq1 hk1 hRow Rspec hll_s tspec htspec
  let Rkrusk := kruskalLiftRealization (by omega : 0 < ℓ) hc1 hc1 hq1 hk1 hRow Rspec
  let P := paddedKruskalOfLift (by omega : 0 < ℓ) hc1 hc1 hq1 (by omega : 0 < n) (by omega : 0 < r)
    hn_le_cq hr_le_prod Rkrusk
  -- Bounds on `c ^ q`, `c ^ k`, `c ^ ta`, `d ^ k`, and `3 * k + 1`.
  have hcq_le : c ^ q ≤ c ^ 2 * n := by
    have hq_eq : q = (q_n - 1) + 2 := by dsimp only [q]; omega
    conv_lhs => rw [hq_eq, pow_add, mul_comm]
    exact Nat.mul_le_mul_left (c ^ 2) hcqn1_le_n
  have hchq_le : c ^ (h * q) ≤ c ^ (2 * h) * n ^ h := by
    rw [mul_comm h q, pow_mul, show c ^ (2 * h) = (c ^ 2) ^ h by rw [← pow_mul], ← mul_pow]
    exact Nat.pow_le_pow_left hcq_le h
  have hck_le : c ^ k ≤ c * r := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left c hck1_le_r
  have hcta_le : ((c ^ ta : ℕ) : ℝ) ≤ (c : ℝ) ^ (2 * h) * (n : ℝ) ^ h / (r : ℝ) := by
    rw [le_div_iff₀ hr0]
    calc ((c ^ ta : ℕ) : ℝ) * (r : ℝ)
        ≤ ((c ^ ta : ℕ) : ℝ) * ((c ^ k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hr_le_ck) (Nat.cast_nonneg _)
      _ = ((c ^ (k + ta) : ℕ) : ℝ) := by push_cast; rw [pow_add]; ring
      _ = ((c ^ (h * q) : ℕ) : ℝ) := by rw [← hRow]
      _ ≤ (c : ℝ) ^ (2 * h) * (n : ℝ) ^ h := by exact_mod_cast hchq_le
  have hdk_le : ((d ^ k : ℕ) : ℝ) ≤ (d : ℝ) * (r : ℝ) ^ (omegaRank F + ε / 2) := by
    have hpow : (d : ℝ) ^ (k - 1) ≤ (r : ℝ) ^ (omegaRank F + ε / 2) := by
      have hck1_r : (c : ℝ) ^ (k - 1) ≤ (r : ℝ) := by exact_mod_cast hck1_le_r
      calc (d : ℝ) ^ (k - 1)
          = (d : ℝ) ^ ((k - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((c : ℝ) ^ (omegaRank F + ε / 2)) ^ ((k - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow hd_rpos.le hd_hi (Nat.cast_nonneg _)
        _ = ((c : ℝ) ^ ((k - 1 : ℕ) : ℝ)) ^ (omegaRank F + ε / 2) := by
            rw [← Real.rpow_mul hc0.le, ← Real.rpow_mul hc0.le, mul_comm]
        _ = ((c : ℝ) ^ (k - 1)) ^ (omegaRank F + ε / 2) := by rw [Real.rpow_natCast]
        _ ≤ (r : ℝ) ^ (omegaRank F + ε / 2) :=
            Real.rpow_le_rpow (by positivity) hck1_r (by linarith)
    have hk_eq : k = (k - 1) + 1 := by omega
    push_cast
    calc (d : ℝ) ^ k = (d : ℝ) ^ (k - 1) * (d : ℝ) := by conv_lhs => rw [hk_eq, pow_succ]
      _ ≤ (r : ℝ) ^ (omegaRank F + ε / 2) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hpow hd_rpos.le
      _ = (d : ℝ) * (r : ℝ) ^ (omegaRank F + ε / 2) := mul_comm _ _
  have h3k_le : ((3 * k + 1 : ℕ) : ℝ) ≤ C_log * (r : ℝ) ^ (ε / 2) := by
    have hlog := log_add_one_le_rpow hδ hr1
    have hlin : ((3 * k + 1 : ℕ) : ℝ) ≤ (3 * α_log + 7) * (Real.log (r : ℝ) + 1) := by
      have h1 : (k : ℝ) ≤ α_log * Real.log (r : ℝ) + 1 := by
        simpa only [α_log, one_div_mul_eq_div] using hk_log
      have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr1_r
      have hα_nn : 0 ≤ α_log := by dsimp only [α_log]; positivity
      have hcast_k : ((3 * k + 1 : ℕ) : ℝ) = 3 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast_k]; linarith
    calc ((3 * k + 1 : ℕ) : ℝ)
        ≤ (3 * α_log + 7) * (Real.log (r : ℝ) + 1) := hlin
      _ ≤ (3 * α_log + 7) * ((1 / (ε / 2) + 1) * (r : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C_log * (r : ℝ) ^ (ε / 2) := by dsimp only [C_log]; ring
  set rexp : ℝ := omegaRank F + ε - 2
  have hrexp_nn : 0 ≤ rexp := by dsimp only [rexp]; linarith
  have h1_le_rpow : (1 : ℝ) ≤ (r : ℝ) ^ rexp := Real.one_le_rpow hr1_r hrexp_nn
  have hnhr_le : (n : ℝ) ^ h * (r : ℝ) ≤ (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by
    have hr_le_r : (r : ℝ) ≤ (n : ℝ) ^ h := by exact_mod_cast hr_le
    calc (n : ℝ) ^ h * (r : ℝ)
        ≤ (n : ℝ) ^ h * (n : ℝ) ^ h := mul_le_mul_of_nonneg_left hr_le_r (by positivity)
      _ = (n : ℝ) ^ (2 * h) * 1 := by rw [two_mul, pow_add, mul_one]
      _ ≤ (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp :=
          mul_le_mul_of_nonneg_left h1_le_rpow (by positivity)
  have hmain_real : ((c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) ≤
      C_main * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by
    have hcast : ((c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) =
        (((c ^ ta : ℕ) : ℝ) * ((c ^ ta : ℕ) : ℝ)) *
          (((3 * k + 1 : ℕ) : ℝ) * (((d ^ k : ℕ) : ℝ) * (c : ℝ) ^ 2)) := by
      rw [Nat.add_zero, pow_add]; push_cast; ring
    rw [hcast]
    have hc2ta : ((c ^ ta : ℕ) : ℝ) * ((c ^ ta : ℕ) : ℝ) ≤
        ((c : ℝ) ^ (2 * h) * (n : ℝ) ^ h / (r : ℝ)) *
          ((c : ℝ) ^ (2 * h) * (n : ℝ) ^ h / (r : ℝ)) :=
      mul_le_mul hcta_le hcta_le (by positivity) (by positivity)
    have hprod := mul_le_mul hc2ta
      (mul_le_mul h3k_le
        (mul_le_mul_of_nonneg_right hdk_le (show (0 : ℝ) ≤ (c : ℝ) ^ 2 by positivity))
        (by positivity) (by positivity))
      (by positivity) (by positivity)
    have hrpow_id : (r : ℝ) ^ (ε / 2) * (r : ℝ) ^ (omegaRank F + ε / 2) / ((r : ℝ) * (r : ℝ)) =
        (r : ℝ) ^ rexp := by
      have hsq : (r : ℝ) * (r : ℝ) = (r : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [← Real.rpow_add hr0, hsq, ← Real.rpow_sub hr0]
      congr 1; dsimp only [rexp]; ring
    have hpow_c : (c : ℝ) ^ (2 * h) * (c : ℝ) ^ (2 * h) * (c : ℝ) ^ 2 =
        (c : ℝ) ^ (4 * h + 2) := by
      rw [← pow_add, ← pow_add, show 2 * h + 2 * h + 2 = 4 * h + 2 by omega]
    have hpow_n : (n : ℝ) ^ h * (n : ℝ) ^ h = (n : ℝ) ^ (2 * h) := by
      rw [← pow_add, two_mul]
    calc _ ≤ (((c : ℝ) ^ (2 * h) * (n : ℝ) ^ h / (r : ℝ)) *
            ((c : ℝ) ^ (2 * h) * (n : ℝ) ^ h / (r : ℝ))) *
          ((C_log * (r : ℝ) ^ (ε / 2)) *
            (((d : ℝ) * (r : ℝ) ^ (omegaRank F + ε / 2)) * (c : ℝ) ^ 2)) := hprod
      _ = ((c : ℝ) ^ (2 * h) * (c : ℝ) ^ (2 * h) * (c : ℝ) ^ 2) * C_log * (d : ℝ) *
            ((n : ℝ) ^ h * (n : ℝ) ^ h) *
            ((r : ℝ) ^ (ε / 2) * (r : ℝ) ^ (omegaRank F + ε / 2) / ((r : ℝ) * (r : ℝ))) := by
          field_simp
      _ = C_main * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by rw [hpow_c, hpow_n, hrpow_id]
  have hside_prod : ((c ^ (h * q) * (c ^ k * c ^ 0) : ℕ) : ℝ) ≤
      (c : ℝ) ^ (2 * h + 1) * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by
    have hnat : c ^ (h * q) * (c ^ k * c ^ 0) ≤ c ^ (2 * h + 1) * (n ^ h * r) := by
      rw [pow_zero, mul_one]
      calc c ^ (h * q) * c ^ k
          ≤ (c ^ (2 * h) * n ^ h) * (c * r) := Nat.mul_le_mul hchq_le hck_le
        _ = c ^ (2 * h + 1) * (n ^ h * r) := by rw [pow_succ]; ring
    calc ((c ^ (h * q) * (c ^ k * c ^ 0) : ℕ) : ℝ)
        ≤ (c : ℝ) ^ (2 * h + 1) * ((n : ℝ) ^ h * (r : ℝ)) := by exact_mod_cast hnat
      _ ≤ (c : ℝ) ^ (2 * h + 1) * ((n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp) :=
          mul_le_mul_of_nonneg_left hnhr_le (by positivity)
      _ = (c : ℝ) ^ (2 * h + 1) * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by ring
  have hM_cc : max (c * c) (max (c * c) (c * c)) = c * c := by omega
  have hmax_cc : max c c = c := max_self c
  have hfold_eq : c * (c ^ k * c ^ k * c ^ (ta + 0)) =
      c * (c ^ (h * q) * (c ^ k * c ^ 0)) := by
    rw [Nat.add_zero, pow_zero, mul_one,
      show c ^ k * c ^ k * c ^ ta = c ^ (k + ta) * c ^ k by rw [pow_add]; ring, ← hRow]
  have hfold_eq2 : c * (c ^ k * c ^ k * c ^ (0 + ta)) =
      c * (c ^ (h * q) * (c ^ k * c ^ 0)) := by
    simpa [Nat.zero_add, Nat.add_zero] using hfold_eq
  have hspec_op_nat : (Rspec.attach 0).execTreeArithOpCount tspec ≤
      c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c))) := by
    rw [hM_cc] at htk_op
    exact harith_s.trans (Nat.mul_le_mul_left _ htk_op)
  have hspec_cost_nat : (Rspec.attach 0).execTreeCost tspec ≤
      max (c * (c ^ (h * q) * (c ^ k * c ^ 0)))
        (c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c)))) := by
    rw [hM_cc] at htk_cost
    have h2 : c ^ (ta + 0 + ta) * (Rk.attach 0).execTreeCost tk ≤
        c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c))) :=
      Nat.mul_le_mul_left _ (htk_cost.trans (Nat.le_mul_of_pos_left _ (by omega)))
    refine hcost_s.trans ?_
    rw [hfold_eq, hfold_eq2]
    exact max_le (le_max_left _ _) (max_le (le_max_left _ _) (h2.trans (le_max_right _ _)))
  have hCmain_nn : 0 ≤ C_main := by dsimp only [C_main, C_log, α_log]; positivity
  have hCside_nn : 0 ≤ C_side := by dsimp only [C_side]; positivity
  have hside_c : ((c * (c ^ (h * q) * (c ^ k * c ^ 0)) : ℕ) : ℝ) ≤
      C_side * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by
    have h1 : ((c * (c ^ (h * q) * (c ^ k * c ^ 0)) : ℕ) : ℝ) ≤
        (c : ℝ) * ((c : ℝ) ^ (2 * h + 1) * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hside_prod hc0.le
    have h2 : (c : ℝ) ^ (2 * h + 2) ≤ C_side := by
      dsimp only [C_side]
      have hge1 : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
      exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hge1 (pow_nonneg hc0.le _))
    calc _ ≤ (c : ℝ) ^ (2 * h + 2) * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by
          simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h1
      _ ≤ C_side * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (by positivity)) (Real.rpow_nonneg hr0.le _)
  have hside_2h : ((2 * (h - 1) * (c ^ (h * q) * (c ^ k * c ^ 0)) : ℕ) : ℝ) ≤
      C_side * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by
    have h1 : ((2 * (h - 1) * (c ^ (h * q) * (c ^ k * c ^ 0)) : ℕ) : ℝ) ≤
        ((2 * (h - 1) : ℕ) : ℝ) *
          ((c : ℝ) ^ (2 * h + 1) * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hside_prod (Nat.cast_nonneg _)
    have h2 : ((2 * (h - 1) : ℕ) : ℝ) * (c : ℝ) ^ (2 * h + 1) ≤ C_side := by
      dsimp only [C_side]
      have hle_coef : ((2 * (h - 1) : ℕ) : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (h - 1) ≤ 2 * h + 1)
      have hle_pow : (c : ℝ) ^ (2 * h + 1) ≤ (c : ℝ) ^ (2 * h + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast hc1) (by omega)
      exact mul_le_mul hle_coef hle_pow (by positivity) (by positivity)
    calc _ ≤ (((2 * (h - 1) : ℕ) : ℝ) * (c : ℝ) ^ (2 * h + 1)) *
            (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by
          simpa [mul_assoc] using h1
      _ ≤ C_side * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (by positivity)) (Real.rpow_nonneg hr0.le _)
  have harith_real : ((P.real.attach 0).execTreeArithOpCount tL : ℝ) ≤
      C_const * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by
    have hnat : (P.real.attach 0).execTreeArithOpCount tL ≤
        c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c))) +
          2 * (h - 1) * (c ^ (h * q) * (c ^ k * c ^ 0)) :=
      harith_L.trans (Nat.add_le_add_right hspec_op_nat _)
    have hcast : ((P.real.attach 0).execTreeArithOpCount tL : ℝ) ≤
        ((c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) +
          ((2 * (h - 1) * (c ^ (h * q) * (c ^ k * c ^ 0)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    dsimp only [C_const]; linarith
  have hcost_real : ((P.real.attach 0).execTreeCost tL : ℝ) ≤
      C_const * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp := by
    have hnat : (P.real.attach 0).execTreeCost tL ≤
        max (c * (c ^ (h * q) * (c ^ k * c ^ 0)))
          (c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c)))) := by
      rw [hmax_cc] at hcost_L
      exact hcost_L.trans (max_le hspec_cost_nat (le_max_left _ _))
    have hcast : ((P.real.attach 0).execTreeCost tL : ℝ) ≤
        max ((c * (c ^ (h * q) * (c ^ k * c ^ 0)) : ℕ) : ℝ)
          ((c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) := by
      rw [← Nat.cast_max]; exact_mod_cast hnat
    refine hcast.trans (max_le ?_ ?_)
    · have h1 : C_side ≤ C_const := by dsimp only [C_const]; linarith
      exact hside_c.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.rpow_nonneg hr0.le _))
    · have h1 : C_main ≤ C_const := by dsimp only [C_const]; linarith
      exact hmain_real.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.rpow_nonneg hr0.le _))
  have hreal_cost : (P.real.cost : ℝ) ≤ C_const * (n : ℝ) ^ (2 * h) * (r : ℝ) ^ rexp :=
    (by exact_mod_cast HyperTensorNetwork.netCost_le_execTreeCost hll_L htL :
      (P.real.cost : ℝ) ≤ _).trans hcost_real
  exact ⟨P, tL, hll_L, htL, hreal_cost, hcost_real, harith_real⟩

/-! ### Lemma 5.12: Kruskal operator via rectangular fast matrix multiplication -/

/-- **Lemma 5.12**: For every integer `ℓ ≥ 1` and real numbers `ρ > 0`, `ε > 0`, the uniform
`ℓ`-linear Kruskal operator `⟨n, ..., n | ⌊n^ρ⌋⟩` admits a zero-padded tensor network execution of
cost and arithmetic operation count `O(n^{⌈ℓ/2⌉ · ω(ρ / ⌈ℓ/2⌉) + ε})`. -/
theorem lemma_5_12_kruskal_rect (F : Type*) [Field F] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (hn : 1 ≤ n) →
      ∃ (P : PaddedRealization (kruskalMap F ℓ n (Nat.floor ((n : ℝ) ^ ρ))
            (by omega) (by omega)
            (Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast hn) hρ.le))))
        (t : BinTree (P.real.attach 0).V),
        (P.real.attach 0).IsLoopless ∧
        (P.real.attach 0).IsExecTree t ∧
        (P.real.cost : ℝ) ≤
          C * (n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * omegaRect F (ρ / ((ℓ + 1) / 2 : ℕ)) + ε) ∧
        ((P.real.attach 0).execTreeCost t : ℝ) ≤
          C * (n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * omegaRect F (ρ / ((ℓ + 1) / 2 : ℕ)) + ε) ∧
        ((P.real.attach 0).execTreeArithOpCount t : ℝ) ≤
          C * (n : ℝ) ^ ((((ℓ + 1) / 2 : ℕ) : ℝ) * omegaRect F (ρ / ((ℓ + 1) / 2 : ℕ)) + ε) := by
  let h : ℕ := (ℓ + 1) / 2
  have hh_pos : 0 < h := by dsimp only [h]; omega
  have hh_rpos : (0 : ℝ) < h := by exact_mod_cast hh_pos
  let h_rect : ℝ := ρ / (h : ℝ)
  have hh_rect : 0 < h_rect := div_pos hρ hh_rpos
  let ε' : ℝ := ε / (h : ℝ)
  have hε' : 0 < ε' := div_pos hε hh_rpos
  let δ₁ : ℝ := ε' / 4
  let δ₂ : ℝ := min (h_rect / 2) (h_rect * ε' / (8 * (h_rect + 2 + ε')))
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := lt_min (by positivity) (by positivity)
  have hδ₂_lt : δ₂ < h_rect := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨c, b, d, hc2, hb1, hb_lo, _, hd_ge, hd_hi, hrank⟩ :=
    exists_base_mm_rank_of_gt_omegaRect F hh_rect hδ₁ hδ₂ hδ₂_lt
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hlogc_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc2)
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) ((le_max_left (c * c) (c * b)).trans hd_ge)
  have hd_rpos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hω_le : omegaRect F h_rect ≤ h_rect + 2 := (omegaRect_bounds F hh_rect.le).2
  have hω_ge : 2 ≤ omegaRect F h_rect :=
    (le_max_left 2 (h_rect + 1)).trans (omegaRect_bounds F hh_rect.le).1
  have hexp_le : (omegaRect F h_rect + δ₁) * (h_rect / (h_rect - δ₂)) ≤
      omegaRect F h_rect + ε' / 2 := by
    have hhm : h_rect / 2 ≤ h_rect - δ₂ := by
      linarith [min_le_left (h_rect / 2) (h_rect * ε' / (8 * (h_rect + 2 + ε')))]
    have hhm_pos : 0 < h_rect - δ₂ := by linarith
    have hδ₂_le : δ₂ ≤ h_rect * ε' / (8 * (h_rect + 2 + ε')) := min_le_right _ _
    have hfrac : δ₂ / (h_rect - δ₂) ≤ ε' / (4 * (h_rect + 2 + ε')) := by
      rw [div_le_div_iff₀ hhm_pos (by positivity : (0 : ℝ) < 4 * (h_rect + 2 + ε'))]
      have h1 : δ₂ * (8 * (h_rect + 2 + ε')) ≤ h_rect * ε' :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (h_rect + 2 + ε'))).mp hδ₂_le
      nlinarith
    have hstep : (omegaRect F h_rect + δ₁) * (δ₂ / (h_rect - δ₂)) ≤ ε' / 4 := by
      have hsum_le : omegaRect F h_rect + δ₁ ≤ h_rect + 2 + ε' := by
        linarith [show δ₁ = ε' / 4 from rfl]
      calc (omegaRect F h_rect + δ₁) * (δ₂ / (h_rect - δ₂))
          ≤ (h_rect + 2 + ε') * (ε' / (4 * (h_rect + 2 + ε'))) :=
            mul_le_mul hsum_le hfrac (by positivity) (by positivity)
        _ = ε' / 4 := by field_simp
    have hid : (omegaRect F h_rect + δ₁) * (h_rect / (h_rect - δ₂)) =
        omegaRect F h_rect + δ₁ + (omegaRect F h_rect + δ₁) * (δ₂ / (h_rect - δ₂)) := by
      field_simp; ring
    linarith [show δ₁ = ε' / 4 from rfl]
  let M_base : ℕ := max (c * b) (max (b * c) (c * c))
  have hM_eq : M_base = max (c * c) (c * b) := by
    have hbc : b * c = c * b := mul_comm b c
    dsimp only [M_base]; rw [hbc]; omega
  let α_log : ℝ := h_rect / ((h_rect - δ₂) * Real.log (c : ℝ))
  have hα_pos : 0 < α_log := by
    have : 0 < h_rect - δ₂ := by linarith
    positivity
  let C_log : ℝ := (3 * (h : ℝ) * α_log + 3 * (h : ℝ) + 4) * (1 / (ε / 2) + 1)
  let C_const : ℝ := (C_log * (M_base : ℝ) + ((2 * h + max b c : ℕ) : ℝ)) * (d : ℝ) ^ h
  have hC_pos : 0 < C_const := by
    have hM_pos : (0 : ℝ) < M_base := by
      rw [hM_eq]; exact_mod_cast lt_of_lt_of_le (Nat.mul_pos hc1 hc1) (le_max_left _ _)
    dsimp only [C_const, C_log]; positivity
  refine ⟨C_const, hC_pos, fun n hn => ?_⟩
  let r : ℕ := Nat.floor ((n : ℝ) ^ ρ)
  have hr_pos : 0 < r :=
    Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast hn) hρ.le)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let q : ℕ := max 1 (Nat.ceil (α_log * Real.log (n : ℝ)))
  have hq1 : 1 ≤ q := le_max_left 1 _
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hq_ge_real : α_log * Real.log (n : ℝ) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hq_le_real : (q : ℝ) ≤ α_log * Real.log (n : ℝ) + 1 := by
    by_cases h0 : Nat.ceil (α_log * Real.log (n : ℝ)) = 0
    · have hq_eq : q = 1 := by simp [q, h0]
      rw [hq_eq]; push_cast; linarith [mul_nonneg hα_pos.le hlogn_nn]
    · have hq_eq : q = Nat.ceil (α_log * Real.log (n : ℝ)) := by simp only [q]; omega
      rw [hq_eq]
      exact (Nat.ceil_lt_add_one (mul_nonneg hα_pos.le hlogn_nn)).le
  let k : ℕ := h * q
  have hk1 : 1 ≤ k := Nat.mul_pos hh_pos hq1
  have hRow : (ℓ + 1) / 2 * q = k + 0 := by dsimp only [k, h]; omega
  -- Verify `n ≤ c ^ q` and `r ≤ b ^ k * c ^ 0`.
  have hn_le_cq : n ≤ c ^ q := by
    have hlog_ineq : Real.log (n : ℝ) ≤ (q : ℝ) * Real.log (c : ℝ) := by
      have hhm_pos : 0 < h_rect - δ₂ := by linarith
      have hge1 : 1 ≤ h_rect / (h_rect - δ₂) := (one_le_div hhm_pos).mpr (by linarith)
      have h1 : Real.log (n : ℝ) / Real.log (c : ℝ) ≤ α_log * Real.log (n : ℝ) := by
        have hmul : (1 : ℝ) * (Real.log (n : ℝ) / Real.log (c : ℝ)) ≤
            (h_rect / (h_rect - δ₂)) * (Real.log (n : ℝ) / Real.log (c : ℝ)) :=
          mul_le_mul_of_nonneg_right hge1 (div_nonneg hlogn_nn hlogc_pos.le)
        dsimp only [α_log]
        linarith [show h_rect / ((h_rect - δ₂) * Real.log (c : ℝ)) * Real.log (n : ℝ) =
            (h_rect / (h_rect - δ₂)) * (Real.log (n : ℝ) / Real.log (c : ℝ)) by field_simp]
      exact (div_le_iff₀ hlogc_pos).mp (h1.trans hq_ge_real)
    have h1 : (n : ℝ) ≤ (c : ℝ) ^ q := by
      rw [← Real.rpow_natCast (c : ℝ) q]
      calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn0).symm
        _ ≤ Real.exp ((q : ℝ) * Real.log (c : ℝ)) := Real.exp_le_exp.mpr hlog_ineq
        _ = (c : ℝ) ^ (q : ℝ) := by rw [Real.rpow_def_of_pos hc0]; ring_nf
    exact_mod_cast h1
  have hr_le_bk : r ≤ b ^ k := by
    have h1 : (n : ℝ) ^ h_rect ≤ (c : ℝ) ^ ((h_rect - δ₂) * (q : ℝ)) := by
      have hhm_pos : 0 < h_rect - δ₂ := by linarith
      have hlog_ineq : h_rect * Real.log (n : ℝ) ≤
          (h_rect - δ₂) * (q : ℝ) * Real.log (c : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hq_ge_real
          (mul_nonneg hhm_pos.le hlogc_pos.le)
        have hsimp : (h_rect - δ₂) * Real.log (c : ℝ) * (α_log * Real.log (n : ℝ)) =
            h_rect * Real.log (n : ℝ) := by
          dsimp only [α_log]; field_simp
        linarith
      calc (n : ℝ) ^ h_rect = Real.exp (h_rect * Real.log (n : ℝ)) := by
            rw [Real.rpow_def_of_pos hn0]; ring_nf
        _ ≤ Real.exp ((h_rect - δ₂) * (q : ℝ) * Real.log (c : ℝ)) :=
            Real.exp_le_exp.mpr hlog_ineq
        _ = (c : ℝ) ^ ((h_rect - δ₂) * (q : ℝ)) := by
            rw [Real.rpow_def_of_pos hc0]; ring_nf
    have h2 : (c : ℝ) ^ ((h_rect - δ₂) * (q : ℝ)) ≤ (b : ℝ) ^ q := by
      rw [← Real.rpow_natCast (b : ℝ) q]
      calc (c : ℝ) ^ ((h_rect - δ₂) * (q : ℝ))
          = ((c : ℝ) ^ (h_rect - δ₂)) ^ (q : ℝ) := by rw [Real.rpow_mul hc0.le]
        _ ≤ (b : ℝ) ^ (q : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hc0.le _) hb_lo (Nat.cast_nonneg q)
    have h3 : (n : ℝ) ^ ρ ≤ (b : ℝ) ^ k := by
      have hρ_eq : ρ = h_rect * (h : ℝ) := by dsimp only [h_rect]; field_simp
      dsimp only [k]
      rw [hρ_eq, Real.rpow_mul hn0.le, Real.rpow_natCast, mul_comm h q, pow_mul]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) (h1.trans h2) h
    have hr_le : (r : ℝ) ≤ (n : ℝ) ^ ρ := Nat.floor_le (Real.rpow_nonneg hn0.le ρ)
    exact_mod_cast hr_le.trans h3
  have hr_le_prod : r ≤ b ^ k * c ^ 0 := by simpa using hr_le_bk
  have hd_ge' : max (c * b) (max (b * c) (c * c)) ≤ d := by
    have hbc : b * c = c * b := mul_comm b c
    rw [hbc]; omega
  -- Build `Rk → Rspec → Rkrusk → P`.
  obtain ⟨hll_att, _, tk, htk, htk_cost, htk_op⟩ :=
    exists_mm_kronPow_execTree F c b c d hc1 hb1 hc1 hd_pos hrank hd_ge' k hk1
  let Rk := (mmStarRealization F c b c d hc1 hb1 hc1 hd_pos hrank).kronPow k hk1
  have hll_k : Rk.core.IsLoopless := Realization.core_isLoopless_of_attach hll_att
  obtain ⟨hll_s, tspec, htspec, hcost_s, harith_s⟩ :=
    exists_matMulSpec_execTree hc1 hb1 hc1 hc1 hk1 (ta := 0) (tb := 0) (tc := 0) Rk hll_k tk htk
  let Rspec := matMulSpecRealization hc1 hb1 hc1 hc1 hk1 (ta := 0) (tb := 0) (tc := 0) Rk
  obtain ⟨hll_L, tL, htL, hcost_L, harith_L⟩ :=
    exists_kruskalLift_execTree (by omega : 0 < ℓ) hc1 hb1 hq1 hk1 hRow Rspec hll_s tspec htspec
  let Rkrusk := kruskalLiftRealization (by omega : 0 < ℓ) hc1 hb1 hq1 hk1 hRow Rspec
  let P := paddedKruskalOfLift (by omega : 0 < ℓ) hc1 hb1 hq1 (by omega : 0 < n) hr_pos
    hn_le_cq hr_le_prod Rkrusk
  -- Bound `d ^ k ≤ d ^ h * n ^ (h * omegaRect F h_rect + ε / 2)`.
  have hdk_le : ((d ^ k : ℕ) : ℝ) ≤
      (d : ℝ) ^ h * (n : ℝ) ^ ((h : ℝ) * omegaRect F h_rect + ε / 2) := by
    have hpow_step : (d : ℝ) ^ (q - 1) ≤ (n : ℝ) ^ (omegaRect F h_rect + ε' / 2) := by
      have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ α_log * Real.log (n : ℝ) := by
        rw [Nat.cast_sub hq1, Nat.cast_one]; linarith
      calc (d : ℝ) ^ (q - 1)
          = (d : ℝ) ^ ((q - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((c : ℝ) ^ (omegaRect F h_rect + δ₁)) ^ ((q - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow hd_rpos.le hd_hi (Nat.cast_nonneg _)
        _ = (c : ℝ) ^ ((omegaRect F h_rect + δ₁) * ((q - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul hc0.le]
        _ ≤ (c : ℝ) ^ ((omegaRect F h_rect + δ₁) * (α_log * Real.log (n : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc1)
              (mul_le_mul_of_nonneg_left hq1_le (by linarith))
        _ = (n : ℝ) ^ ((omegaRect F h_rect + δ₁) * (h_rect / (h_rect - δ₂))) := by
            rw [Real.rpow_def_of_pos hc0, Real.rpow_def_of_pos hn0]
            congr 1; dsimp only [α_log]; field_simp
        _ ≤ (n : ℝ) ^ (omegaRect F h_rect + ε' / 2) :=
            Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    have hq_eq : q = (q - 1) + 1 := by omega
    have hdq : (d : ℝ) ^ q ≤ (d : ℝ) * (n : ℝ) ^ (omegaRect F h_rect + ε' / 2) := by
      calc (d : ℝ) ^ q = (d : ℝ) ^ (q - 1) * (d : ℝ) := by conv_lhs => rw [hq_eq, pow_succ]
        _ ≤ (n : ℝ) ^ (omegaRect F h_rect + ε' / 2) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_step hd_rpos.le
        _ = (d : ℝ) * (n : ℝ) ^ (omegaRect F h_rect + ε' / 2) := mul_comm _ _
    have hexp_eq : (omegaRect F h_rect + ε' / 2) * (h : ℝ) =
        (h : ℝ) * omegaRect F h_rect + ε / 2 := by
      dsimp only [ε']; field_simp
    push_cast
    dsimp only [k]
    rw [mul_comm h q, pow_mul]
    calc ((d : ℝ) ^ q) ^ h
        ≤ ((d : ℝ) * (n : ℝ) ^ (omegaRect F h_rect + ε' / 2)) ^ h :=
          pow_le_pow_left₀ (by positivity) hdq h
      _ = (d : ℝ) ^ h * ((n : ℝ) ^ (omegaRect F h_rect + ε' / 2)) ^ (h : ℝ) := by
          rw [mul_pow, Real.rpow_natCast]
      _ = (d : ℝ) ^ h * (n : ℝ) ^ ((h : ℝ) * omegaRect F h_rect + ε / 2) := by
          rw [← Real.rpow_mul hn0.le, hexp_eq]
  have h3k_le : ((3 * k + 1 : ℕ) : ℝ) ≤ C_log * (n : ℝ) ^ (ε / 2) := by
    have hlog := log_add_one_le_rpow (by linarith : (0 : ℝ) < ε / 2) hn
    have hlin : ((3 * k + 1 : ℕ) : ℝ) ≤
        (3 * (h : ℝ) * α_log + 3 * (h : ℝ) + 4) * (Real.log (n : ℝ) + 1) := by
      have hk_r : (k : ℝ) = (h : ℝ) * (q : ℝ) := by dsimp only [k]; push_cast; rfl
      have hk_le : (k : ℝ) ≤ (h : ℝ) * α_log * Real.log (n : ℝ) + (h : ℝ) := by
        rw [hk_r]
        have := mul_le_mul_of_nonneg_left hq_le_real hh_rpos.le
        linarith
      have hnn1 : 0 ≤ (h : ℝ) * α_log := mul_nonneg hh_rpos.le hα_pos.le
      have hnn2 : 0 ≤ (h : ℝ) * Real.log (n : ℝ) := mul_nonneg hh_rpos.le hlogn_nn
      have hcast_k : ((3 * k + 1 : ℕ) : ℝ) = 3 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast_k]; linarith
    calc ((3 * k + 1 : ℕ) : ℝ)
        ≤ (3 * (h : ℝ) * α_log + 3 * (h : ℝ) + 4) * (Real.log (n : ℝ) + 1) := hlin
      _ ≤ (3 * (h : ℝ) * α_log + 3 * (h : ℝ) + 4) *
            ((1 / (ε / 2) + 1) * (n : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C_log * (n : ℝ) ^ (ε / 2) := by dsimp only [C_log]; ring
  -- Because `c * b ≤ d`, every side-tree and fold term is `≤ const * d ^ k`!
  have hcb_le_d : c * b ≤ d := (le_max_right (c * c) (c * b)).trans hd_ge
  have hprod_le_dk : c ^ (h * q) * (b ^ k * c ^ 0) ≤ d ^ k := by
    rw [pow_zero, mul_one, show h * q = k from rfl, ← mul_pow]
    exact Nat.pow_le_pow_left hcb_le_d k
  have hfold_le_dk : c ^ k * b ^ k * c ^ (0 + 0) ≤ d ^ k := by
    rw [Nat.add_zero, pow_zero, mul_one, ← mul_pow]
    exact Nat.pow_le_pow_left hcb_le_d k
  have hfold2_le_dk : b ^ k * c ^ k * c ^ (0 + 0) ≤ d ^ k := by
    rw [mul_comm (b ^ k) (c ^ k)]
    exact hfold_le_dk
  have hspec_op_nat : (Rspec.attach 0).execTreeArithOpCount tspec ≤
      (3 * k + 1) * (d ^ k * M_base) := by
    simpa [M_base] using harith_s.trans (Nat.mul_le_mul_left _ htk_op)
  have hspec_cost_nat : (Rspec.attach 0).execTreeCost tspec ≤
      max (max b c * d ^ k) ((3 * k + 1) * (d ^ k * M_base)) := by
    have h1 : c * (c ^ k * b ^ k * c ^ (0 + 0)) ≤ max b c * d ^ k :=
      Nat.mul_le_mul (le_max_right b c) hfold_le_dk
    have h2 : c * (b ^ k * c ^ k * c ^ (0 + 0)) ≤ max b c * d ^ k :=
      Nat.mul_le_mul (le_max_right b c) hfold2_le_dk
    have h3 : c ^ (0 + 0 + 0) * (Rk.attach 0).execTreeCost tk ≤
        (3 * k + 1) * (d ^ k * M_base) := by
      simpa [M_base] using htk_cost.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 3 * k + 1))
    exact hcost_s.trans (max_le (h1.trans (le_max_left _ _))
      (max_le (h2.trans (le_max_left _ _)) (h3.trans (le_max_right _ _))))
  set exp : ℝ := (h : ℝ) * omegaRect F h_rect + ε
  have h1_le_neps : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow hn1 (by linarith)
  have hcomb_real : (((3 * k + 1) * (d ^ k * M_base) + (2 * h + max b c) * d ^ k : ℕ) : ℝ) ≤
      C_const * (n : ℝ) ^ exp := by
    have hcast : (((3 * k + 1) * (d ^ k * M_base) + (2 * h + max b c) * d ^ k : ℕ) : ℝ) =
        (((3 * k + 1 : ℕ) : ℝ) * (M_base : ℝ) + ((2 * h + max b c : ℕ) : ℝ)) *
          ((d ^ k : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    have hcoef : ((3 * k + 1 : ℕ) : ℝ) * (M_base : ℝ) + ((2 * h + max b c : ℕ) : ℝ) ≤
        (C_log * (M_base : ℝ) + ((2 * h + max b c : ℕ) : ℝ)) * (n : ℝ) ^ (ε / 2) := by
      have h1 := mul_le_mul_of_nonneg_right h3k_le (Nat.cast_nonneg M_base)
      have h2 : ((2 * h + max b c : ℕ) : ℝ) ≤
          ((2 * h + max b c : ℕ) : ℝ) * (n : ℝ) ^ (ε / 2) := by
        simpa using mul_le_mul_of_nonneg_left h1_le_neps (Nat.cast_nonneg (2 * h + max b c))
      linarith
    have hprod := mul_le_mul hcoef hdk_le (Nat.cast_nonneg _) (by positivity)
    have hrpow_id : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ ((h : ℝ) * omegaRect F h_rect + ε / 2) =
        (n : ℝ) ^ exp := by
      rw [← Real.rpow_add hn0]; congr 1; dsimp only [exp]; ring
    calc _ ≤ ((C_log * (M_base : ℝ) + ((2 * h + max b c : ℕ) : ℝ)) * (n : ℝ) ^ (ε / 2)) *
          ((d : ℝ) ^ h * (n : ℝ) ^ ((h : ℝ) * omegaRect F h_rect + ε / 2)) := hprod
      _ = C_const * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ ((h : ℝ) * omegaRect F h_rect + ε / 2)) := by
          dsimp only [C_const]; ring
      _ = C_const * (n : ℝ) ^ exp := by rw [hrpow_id]
  have harith_nat : (P.real.attach 0).execTreeArithOpCount tL ≤
      (3 * k + 1) * (d ^ k * M_base) + (2 * h + max b c) * d ^ k := by
    have h2 : 2 * (h - 1) * (c ^ (h * q) * (b ^ k * c ^ 0)) ≤ (2 * h + max b c) * d ^ k :=
      Nat.mul_le_mul (by omega) hprod_le_dk
    exact harith_L.trans (Nat.add_le_add hspec_op_nat h2)
  have hcost_nat : (P.real.attach 0).execTreeCost tL ≤
      (3 * k + 1) * (d ^ k * M_base) + (2 * h + max b c) * d ^ k := by
    have h1 : max b c * (c ^ (h * q) * (b ^ k * c ^ 0)) ≤ (2 * h + max b c) * d ^ k :=
      Nat.mul_le_mul (by omega) hprod_le_dk
    have h2 : max b c * d ^ k ≤ (2 * h + max b c) * d ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    exact hcost_L.trans (max_le
      (hspec_cost_nat.trans (max_le (h2.trans (Nat.le_add_left _ _)) (Nat.le_add_right _ _)))
      (h1.trans (Nat.le_add_left _ _)))
  have harith_real : ((P.real.attach 0).execTreeArithOpCount tL : ℝ) ≤ C_const * (n : ℝ) ^ exp :=
    (by exact_mod_cast harith_nat : ((P.real.attach 0).execTreeArithOpCount tL : ℝ) ≤ _).trans
      hcomb_real
  have hcost_real : ((P.real.attach 0).execTreeCost tL : ℝ) ≤ C_const * (n : ℝ) ^ exp :=
    (by exact_mod_cast hcost_nat : ((P.real.attach 0).execTreeCost tL : ℝ) ≤ _).trans
      hcomb_real
  have hreal_cost : (P.real.cost : ℝ) ≤ C_const * (n : ℝ) ^ exp :=
    (by exact_mod_cast HyperTensorNetwork.netCost_le_execTreeCost hll_L htL :
      (P.real.cost : ℝ) ≤ _).trans hcost_real
  exact ⟨P, tL, hll_L, htL, hreal_cost, hcost_real, harith_real⟩

end Papers.toc_v018a016
