module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darlison Nyirenda, Molatelo Rapudi, "Some
   consequences of Glaisher's map and a generalization of Sylvester's theorem",
   arXiv:2209.10274 (v1), https://arxiv.org/abs/2209.10274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10274.SymmetricPartitions
public import Papers.arxiv_2209_10274.GeneratingSeries

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Order-Stratified Generating Series for $(\mu, \gamma)$-Symmetric Partitions

Order-stratified bijection, fixed-order series, formal and analytic series for $g$, $g_e$, and
$g_o$, series proof of Theorem 3.1, and `(2, 1)`-symmetric partitions of `10` for Nyirenda and
Rapudi, *Some consequences of Glaisher's map and a generalization of Sylvester's theorem*
(`arXiv:2209.10274v1`). All declarations hold under standard Lean axioms.

## Source correspondence

* Section 3 (`main.tex`, L229–253, L305–320, L330–340): Examples 3.1–3.2, Table 1, Eq. (3.1),
  Theorem 3.1 via `\eqref{q1}`, and Eqs. (3.4)–(3.5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_10274

open scoped Finset PowerSeries PowerSeries.WithPiTopology
open PowerSeries (X)

/-! ### Order- and Length-Refined Sets and Bijection -/

/-- The finset of `(μ, γ)`-symmetric partitions of `n` having order `s`. -/
def muGammaSymmetricsOfOrder (n μ γ s : ℕ) : Finset n.Partition :=
  (muGammaSymmetrics n μ γ).filter fun lam ↦ order lam = s

theorem muGammaSymmetricsOfOrder_def (n μ γ s : ℕ) :
    muGammaSymmetricsOfOrder n μ γ s =
      (muGammaSymmetrics n μ γ).filter fun lam ↦ order lam = s := by rfl

@[simp] theorem mem_muGammaSymmetricsOfOrder {n μ γ s : ℕ} {lam : n.Partition} :
    lam ∈ muGammaSymmetricsOfOrder n μ γ s ↔ IsMuGammaSymmetric μ γ lam ∧ order lam = s := by
  simp [muGammaSymmetricsOfOrder_def]

/-- The finset of partitions in `DistinctCongrSet n μ γ` having `s` parts. -/
def distinctCongrOfCard (n μ γ s : ℕ) : Finset n.Partition :=
  (DistinctCongrSet n μ γ).filter fun lam ↦ lam.parts.card = s

theorem distinctCongrOfCard_def (n μ γ s : ℕ) :
    distinctCongrOfCard n μ γ s =
      (DistinctCongrSet n μ γ).filter fun lam ↦ lam.parts.card = s := by rfl

theorem mem_distinctCongrOfCard {n μ γ s : ℕ} {lam : n.Partition} :
    lam ∈ distinctCongrOfCard n μ γ s ↔ lam ∈ DistinctCongrSet n μ γ ∧ lam.parts.card = s := by
  simp [distinctCongrOfCard_def]

/-- Order- and length-preserving equivalence between `muGammaSymmetricsOfOrder n μ γ s` and
`distinctCongrOfCard n μ γ s` for `2 ≤ μ`. -/
def muGammaSymmetricOrderEquiv (n : ℕ) {μ : ℕ} (hμ : 2 ≤ μ) (γ s : ℕ) :
    muGammaSymmetricsOfOrder n μ γ s ≃ distinctCongrOfCard n μ γ s where
  toFun x :=
    ⟨(muGammaSymmetricEquiv n hμ γ
        ⟨x.1, mem_muGammaSymmetrics.mpr (mem_muGammaSymmetricsOfOrder.mp x.2).1⟩).1,
      mem_distinctCongrOfCard.mpr ⟨(muGammaSymmetricEquiv n hμ γ _).2, by
        rw [card_parts_muGammaSymmetricEquiv]; exact (mem_muGammaSymmetricsOfOrder.mp x.2).2⟩⟩
  invFun y :=
    ⟨((muGammaSymmetricEquiv n hμ γ).symm ⟨y.1, (mem_distinctCongrOfCard.mp y.2).1⟩).1,
      mem_muGammaSymmetricsOfOrder.mpr ⟨mem_muGammaSymmetrics.mp
        ((muGammaSymmetricEquiv n hμ γ).symm _).2, by
          rw [order_muGammaSymmetricEquiv_symm]; exact (mem_distinctCongrOfCard.mp y.2).2⟩⟩
  left_inv x := Subtype.ext <| by
    change ((muGammaSymmetricEquiv n hμ γ).symm (muGammaSymmetricEquiv n hμ γ
      ⟨x.1, mem_muGammaSymmetrics.mpr (mem_muGammaSymmetricsOfOrder.mp x.2).1⟩)).1 = x.1
    rw [Equiv.symm_apply_apply]
  right_inv y := Subtype.ext <| by
    change (muGammaSymmetricEquiv n hμ γ ((muGammaSymmetricEquiv n hμ γ).symm
      ⟨y.1, (mem_distinctCongrOfCard.mp y.2).1⟩)).1 = y.1
    rw [Equiv.apply_symm_apply]

@[simp] theorem muGammaSymmetricOrderEquiv_apply (n : ℕ) {μ : ℕ} (hμ : 2 ≤ μ) (γ s : ℕ)
    (x : muGammaSymmetricsOfOrder n μ γ s) :
    (muGammaSymmetricOrderEquiv n hμ γ s x).1 = (muGammaSymmetricEquiv n hμ γ
      ⟨x.1, mem_muGammaSymmetrics.mpr (mem_muGammaSymmetricsOfOrder.mp x.2).1⟩).1 := by rfl

@[simp] theorem muGammaSymmetricOrderEquiv_symm_apply (n : ℕ) {μ : ℕ} (hμ : 2 ≤ μ) (γ s : ℕ)
    (y : distinctCongrOfCard n μ γ s) :
    ((muGammaSymmetricOrderEquiv n hμ γ s).symm y).1 = ((muGammaSymmetricEquiv n hμ γ).symm
      ⟨y.1, (mem_distinctCongrOfCard.mp y.2).1⟩).1 := by rfl

theorem card_muGammaSymmetricsOfOrder_eq (n : ℕ) {μ : ℕ} (hμ : 2 ≤ μ) (γ s : ℕ) :
    #(muGammaSymmetricsOfOrder n μ γ s) = #(distinctCongrOfCard n μ γ s) :=
  Finset.card_eq_of_equiv (muGammaSymmetricOrderEquiv n hμ γ s)

/-! ### Fixed-Order Generating Series (`2 ≤ μ`) -/

private theorem multiset_sum_map_add (t : Multiset ℕ) (c : ℕ) :
    (t.map (· + c)).sum = t.sum + t.card * c := by
  induction t using Multiset.induction_on <;> [simp; (next ih => simp [ih]; ring)]

private theorem le_of_mem_notMin {μ γ m : ℕ} (h : ∃ k, m = μ * k + γ + 1) (hne : m ≠ γ + 1) :
    μ + γ + 1 ≤ m := by
  obtain ⟨k, rfl⟩ := h; have hk0 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])
  have : μ * 1 ≤ μ * k := Nat.mul_le_mul_left μ hk0; omega

private theorem exists_sub_mu {μ γ m : ℕ} (h : ∃ k, m = μ * k + γ + 1) (hne : m ≠ γ + 1) :
    ∃ k, m - μ = μ * k + γ + 1 := by
  obtain ⟨_ | k, rfl⟩ := h; · exact absurd (by simp) hne
  exact ⟨k, by rw [Nat.mul_succ]; omega⟩

private theorem map_sub_add_cancel {t : Multiset ℕ} {μ : ℕ} (h : ∀ m ∈ t, μ ≤ m) :
    (t.map (· - μ)).map (· + μ) = t := by
  rw [Multiset.map_map]; exact (Multiset.map_congr rfl fun m hm ↦ by
    dsimp; exact Nat.sub_add_cancel (h m hm)).trans (Multiset.map_id t)

private theorem map_add_sub_cancel (t : Multiset ℕ) (μ : ℕ) : (t.map (· + μ)).map (· - μ) = t := by
  rw [Multiset.map_map]; exact (Multiset.map_congr rfl fun m _ ↦ by
    dsimp; exact Nat.add_sub_cancel m μ).trans (Multiset.map_id t)

private theorem card_distinctCongrOfCard_zero (n μ γ : ℕ) :
    #(distinctCongrOfCard n μ γ 0) = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show distinctCongrOfCard 0 μ γ 0 = {default} from Finset.ext fun lam ↦ by
      simp [distinctCongrOfCard_def, eq_iff_true_of_subsingleton]]
  · simp [hn.ne', show distinctCongrOfCard n μ γ 0 = ∅ from
      Finset.eq_empty_iff_forall_notMem.mpr fun lam hl ↦ by
        have hs := lam.parts_sum
        rw [Multiset.card_eq_zero.mp (mem_distinctCongrOfCard.mp hl).2,
          Multiset.sum_zero] at hs; omega]

private theorem card_distinctCongrOfCard_filter_mem (n μ γ s : ℕ) :
    #((distinctCongrOfCard n μ γ (s + 1)).filter fun β ↦ γ + 1 ∈ β.parts) =
      if γ + 1 ≤ n then
        #((distinctCongrOfCard (n - (γ + 1)) μ γ s).filter fun α ↦ γ + 1 ∉ α.parts)
      else 0 := by
  by_cases hle : γ + 1 ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    let e := Nat.Partition.partitionWithPartEquiv (Nat.succ_pos γ) hle
    refine Finset.card_bij (fun β hβ ↦ e ⟨β, (Finset.mem_filter.mp hβ).2⟩) ?_ ?_ ?_
    · intro β hβ; obtain ⟨hβm, hm⟩ := Finset.mem_filter.mp hβ
      have hβd := mem_DistinctCongrSet.mp (mem_distinctCongrOfCard.mp hβm).1
      have hner := Multiset.nodup_cons.mp ((Multiset.cons_erase hm).symm ▸ hβd.1)
      simp only [Finset.mem_filter, mem_distinctCongrOfCard, mem_DistinctCongrSet,
        e, Nat.Partition.partitionWithPartEquiv_apply_parts]
      exact ⟨⟨⟨hner.2, fun m h ↦ hβd.2 m (Multiset.erase_subset _ _ h)⟩,
        by simp [Multiset.card_erase_of_mem hm, (mem_distinctCongrOfCard.mp hβm).2]⟩, hner.1⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val (e.injective h)
    · intro α hα; obtain ⟨hαm', hm⟩ := Finset.mem_filter.mp hα
      have hαm := mem_distinctCongrOfCard.mp hαm'; have hαd := mem_DistinctCongrSet.mp hαm.1
      refine ⟨(e.symm α).1, Finset.mem_filter.mpr ⟨mem_distinctCongrOfCard.mpr
        ⟨mem_DistinctCongrSet.mpr ⟨by simp [e, hαd.1, hm], fun m h ↦ by
          rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons] at h
          rcases h with rfl | h' <;> [exact ⟨by push_cast; ring, le_rfl⟩; exact hαd.2 m h']⟩,
        by simp [e, hαm.2]⟩, by simp [e]⟩, e.apply_symm_apply α⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro β hβ; have := β.le_of_mem_parts (Finset.mem_filter.mp hβ).2; omega

private theorem card_distinctCongrOfCard_filter_notMem {n μ : ℕ} (hμ : 1 ≤ μ) (γ k : ℕ) :
    #((distinctCongrOfCard n μ γ k).filter fun β ↦ γ + 1 ∉ β.parts) =
      if μ * k ≤ n then #(distinctCongrOfCard (n - μ * k) μ γ k) else 0 := by
  have hge_of : ∀ {β : n.Partition}, β ∈ distinctCongrOfCard n μ γ k → γ + 1 ∉ β.parts →
      ∀ m ∈ β.parts, μ + γ + 1 ≤ m := fun hβ hnot m hm ↦ le_of_mem_notMin
    ((mem_distinctCongrSet_iff_exists.mp (mem_distinctCongrOfCard.mp hβ).1).2 m hm)
    fun he ↦ hnot (he ▸ hm)
  by_cases hle : μ * k ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    refine Finset.card_bij (fun β hβ ↦ ⟨β.parts.map (· - μ), ?_, ?_⟩) ?_ ?_ ?_
    · intro p hp; rcases Multiset.mem_map.mp hp with ⟨m, hm, rfl⟩
      have hf := Finset.mem_filter.mp hβ; have := hge_of hf.1 hf.2 m hm; omega
    · have hm := Finset.mem_filter.mp hβ; have hβm := mem_distinctCongrOfCard.mp hm.1
      have hs := congrArg Multiset.sum
        (map_sub_add_cancel (μ := μ) fun m h ↦ by have := hge_of hm.1 hm.2 m h; omega)
      rw [multiset_sum_map_add, Multiset.card_map, hβm.2, β.parts_sum, mul_comm k μ] at hs; omega
    · intro β hβ; have hm := Finset.mem_filter.mp hβ; have hβm := mem_distinctCongrOfCard.mp hm.1
      have hge := hge_of hm.1 hm.2
      refine mem_distinctCongrOfCard.mpr ⟨mem_distinctCongrSet_iff_exists.mpr
        ⟨(Multiset.nodup_map_iff_inj_on (mem_DistinctCongrSet.mp hβm.1).1).mpr
          fun x hx y hy hxy ↦ by have := hge x hx; have := hge y hy; omega, fun p hp ↦ by
          rcases Multiset.mem_map.mp hp with ⟨m, hm', rfl⟩
          exact exists_sub_mu ((mem_distinctCongrSet_iff_exists.mp hβm.1).2 m hm')
            fun he ↦ hm.2 (he ▸ hm')⟩, by simp [hβm.2]⟩
    · intro β₁ hβ₁ β₂ hβ₂ h
      have h1 := Finset.mem_filter.mp hβ₁; have h2 := Finset.mem_filter.mp hβ₂
      have hp := congrArg (fun p : (n - μ * k).Partition ↦ p.parts.map (· + μ)) h; dsimp only at hp
      rw [map_sub_add_cancel (μ := μ) fun m hm ↦ by have := hge_of h1.1 h1.2 m hm; omega,
        map_sub_add_cancel (μ := μ) fun m hm ↦ by have := hge_of h2.1 h2.2 m hm; omega] at hp
      exact Nat.Partition.ext hp
    · intro α hα; have hαm := mem_distinctCongrOfCard.mp hα
      have hαd := mem_DistinctCongrSet.mp hαm.1
      have hs : (α.parts.map (· + μ)).sum = n := by
        rw [multiset_sum_map_add, α.parts_sum, hαm.2, mul_comm k μ]; omega
      refine ⟨⟨α.parts.map (· + μ), fun hp ↦ by
          rcases Multiset.mem_map.mp hp with ⟨m, hm, rfl⟩; have := α.parts_pos hm; omega, hs⟩,
        Finset.mem_filter.mpr ⟨mem_distinctCongrOfCard.mpr ⟨mem_distinctCongrSet_iff_exists.mpr
          ⟨(Multiset.nodup_map_iff_inj_on hαd.1).mpr fun _ _ _ _ he ↦ by omega, fun p hp ↦ by
            rcases Multiset.mem_map.mp hp with ⟨m, hm, rfl⟩
            obtain ⟨j, hj⟩ := (mem_distinctCongrSet_iff_exists.mp hαm.1).2 m hm
            exact ⟨j + 1, by rw [hj]; ring⟩⟩, by simp [hαm.2]⟩, fun hc ↦ by
          rcases Multiset.mem_map.mp hc with ⟨m, hm, hm_eq⟩; have := (hαd.2 m hm).2; omega⟩,
        Nat.Partition.ext (map_add_sub_cancel _ _)⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro β hβ; have hm := Finset.mem_filter.mp hβ; have hβm := mem_distinctCongrOfCard.mp hm.1
    have hle_sum : β.parts.card * μ ≤ β.parts.sum := by
      simpa using Multiset.sum_map_le_sum_map (fun _ ↦ μ) (fun m ↦ m) fun m hm' ↦ by
        have := hge_of hm.1 hm.2 m hm'; omega
    rw [hβm.2, β.parts_sum, mul_comm] at hle_sum; exact hle hle_sum

private theorem card_distinctCongrOfCard_succ {n μ : ℕ} (hμ : 1 ≤ μ) (γ s : ℕ) :
    #(distinctCongrOfCard n μ γ (s + 1)) =
      (if γ + 1 + μ * s ≤ n then #(distinctCongrOfCard (n - (γ + 1 + μ * s)) μ γ s) else 0) +
      (if μ * (s + 1) ≤ n then #(distinctCongrOfCard (n - μ * (s + 1)) μ γ (s + 1)) else 0) := by
  rw [← Finset.card_filter_add_card_filter_not (p := fun β : n.Partition ↦ γ + 1 ∈ β.parts),
    card_distinctCongrOfCard_filter_mem, card_distinctCongrOfCard_filter_notMem hμ,
    card_distinctCongrOfCard_filter_notMem hμ]
  congr 1; split_ifs <;> first | omega | rw [Nat.sub_sub]

private theorem exp_succ_eq (μ γ s : ℕ) :
    μ * (s + 1) * (s + 1 - 1) / 2 + (s + 1) * (γ + 1) =
      (γ + 1 + μ * s) + (μ * s * (s - 1) / 2 + s * (γ + 1)) := by
  rw [Nat.add_sub_cancel, show μ * (s + 1) * s = 2 * (μ * s) + μ * s * (s - 1) by
      rcases s with _ | s <;> [simp; (rw [Nat.add_sub_cancel]; ring)], Nat.mul_add_div (by omega)]
  ring

private theorem powerSeriesMk_distinctCongrOfCard_step (R : Type*) [CommRing R] {μ : ℕ}
    (hμ : 1 ≤ μ) (γ s : ℕ) :
    (PowerSeries.mk fun n ↦ (#(distinctCongrOfCard n μ γ (s + 1)) : R)) *
        (1 - (X : R⟦X⟧) ^ (μ * (s + 1))) =
      (X : R⟦X⟧) ^ (γ + 1 + μ * s) *
        PowerSeries.mk fun n ↦ (#(distinctCongrOfCard n μ γ s) : R) := by
  ext n; rw [mul_sub, mul_one, mul_comm _ ((X : R⟦X⟧) ^ (μ * (s + 1))), map_sub,
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, card_distinctCongrOfCard_succ hμ]
  push_cast; split_ifs <;> ring

private theorem powerSeriesMk_distinctCongrOfCard_eq (R : Type*) [CommRing R] {μ : ℕ}
    (hμ : 1 ≤ μ) (γ s : ℕ) :
    (PowerSeries.mk fun n ↦ (#(distinctCongrOfCard n μ γ s) : R)) =
      (X : R⟦X⟧) ^ (μ * s * (s - 1) / 2 + s * (γ + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) s) 1 := by
  have hmul : ∀ t : ℕ, (PowerSeries.mk fun n ↦ (#(distinctCongrOfCard n μ γ t) : R)) *
      QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) t =
      (X : R⟦X⟧) ^ (μ * t * (t - 1) / 2 + t * (γ + 1)) := by
    intro t; induction t with
    | zero =>
      simp only [QAnalogue.qPochhammer_zero, mul_one, mul_zero, zero_mul, Nat.zero_div, add_zero,
        pow_zero]
      ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, card_distinctCongrOfCard_zero]
      split_ifs <;> simp
    | succ t ih =>
      rw [QAnalogue.qPochhammer_def, Finset.prod_range_succ, ← QAnalogue.qPochhammer_def,
        ← pow_succ', ← pow_mul, mul_comm (QAnalogue.qPochhammer _ _ t), ← mul_assoc,
        powerSeriesMk_distinctCongrOfCard_step R hμ γ t, mul_assoc, ih, ← pow_add, ← exp_succ_eq]
  have hu : PowerSeries.constantCoeff (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) s) = 1 := by
    rw [QAnalogue.qPochhammer_self_eq_prod_range, map_prod]
    exact Finset.prod_eq_one fun i _ ↦ by simp [show μ ≠ 0 by omega]
  rw [← mul_one (PowerSeries.mk fun n ↦ (#(distinctCongrOfCard n μ γ s) : R)),
    ← PowerSeries.mul_invOfUnit _ 1 hu, ← mul_assoc, hmul s]

/-- Fixed-order generating series for `(μ, γ)`-symmetric partitions of order `s` (`2 ≤ μ`) in
`R⟦X⟧`. -/
theorem powerSeriesMk_card_muGammaSymmetricsOfOrder_eq (R : Type*) [CommRing R] {μ : ℕ}
    (hμ : 2 ≤ μ) (γ s : ℕ) :
    (PowerSeries.mk fun n ↦ (#(muGammaSymmetricsOfOrder n μ γ s) : R)) =
      (X : R⟦X⟧) ^ (μ * s * (s - 1) / 2 + s * (γ + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) s) 1 := by
  simp_rw [card_muGammaSymmetricsOfOrder_eq _ hμ γ s]
  exact powerSeriesMk_distinctCongrOfCard_eq R (by omega) γ s

/-! ### Formal Power Series for `g`, `g_e`, `g_o`, and Series Proof of the Main Identity -/

private theorem mul_mul_pred_div_two (μ s : ℕ) : μ * s * (s - 1) / 2 = μ * (s * (s - 1) / 2) := by
  rw [mul_assoc]; exact Nat.mul_div_assoc μ (even_iff_two_dvd.mp (Nat.even_mul_pred_self s))

private theorem order_le_weight {n : ℕ} (lam : n.Partition) : order lam ≤ n :=
  (Nat.le_self_pow two_ne_zero (order lam)).trans (order_sq_le lam)

private theorem muGammaSymmetricsOfOrder_eq_empty_of_lt {n μ γ s : ℕ} (h : n < s) :
    muGammaSymmetricsOfOrder n μ γ s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro lam hlam
  have := (mem_muGammaSymmetricsOfOrder.mp hlam).2; have := order_le_weight lam; omega

private theorem gCount_eq_sum_range (n μ γ : ℕ) :
    gCount n μ γ = ∑ s ∈ Finset.range (n + 1), #(muGammaSymmetricsOfOrder n μ γ s) := by
  rw [gCount_def, Finset.card_eq_sum_card_fiberwise (f := order) (t := Finset.range (n + 1))
    fun lam _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (order_le_weight lam))]
  rfl

private theorem gParity_eq_sum_range (n μ γ : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℕ) (hiff : ∀ s j, (P s ∧ s / 2 = j) ↔ s = f j) :
    #((muGammaSymmetrics n μ γ).filter fun lam ↦ P (order lam)) =
      ∑ j ∈ Finset.range (n + 1), #(muGammaSymmetricsOfOrder n μ γ (f j)) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun lam : n.Partition ↦ order lam / 2)
    (t := Finset.range (n + 1)) fun lam _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.div_le_self _ 2).trans (order_le_weight lam)))]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card (Finset.ext fun lam ↦ ?_)
  simp only [Finset.mem_filter, mem_muGammaSymmetricsOfOrder, mem_muGammaSymmetrics]
  exact ⟨fun ⟨⟨h1, hP⟩, hd⟩ ↦ ⟨h1, (hiff _ j).mp ⟨hP, hd⟩⟩,
    fun ⟨h1, ho⟩ ↦ ⟨⟨h1, ((hiff _ j).mpr ho).1⟩, ((hiff _ j).mpr ho).2⟩⟩

private theorem gEven_eq_sum_range (n μ γ : ℕ) :
    gEven n μ γ = ∑ j ∈ Finset.range (n + 1), #(muGammaSymmetricsOfOrder n μ γ (2 * j)) :=
  (gEven_def n μ γ).symm ▸ gParity_eq_sum_range n μ γ Even (2 * ·) fun s j ↦
    ⟨fun ⟨⟨k, hk⟩, hd⟩ ↦ by omega, fun h ↦ ⟨h ▸ even_two_mul j, by omega⟩⟩

private theorem gOdd_eq_sum_range (n μ γ : ℕ) :
    gOdd n μ γ = ∑ j ∈ Finset.range (n + 1), #(muGammaSymmetricsOfOrder n μ γ (2 * j + 1)) :=
  (gOdd_def n μ γ).symm ▸ gParity_eq_sum_range n μ γ Odd (fun j ↦ 2 * j + 1) fun s j ↦
    ⟨fun ⟨⟨k, hk⟩, hd⟩ ↦ by omega, fun h ↦ ⟨h ▸ odd_two_mul_add_one j, by omega⟩⟩

private theorem hasSum_powerSeriesMk_subseq (R : Type*) [CommRing R] [TopologicalSpace R]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) (S : ℕ → ℕ) (f : ℕ → ℕ) (hf_le : ∀ j, j ≤ f j)
    (hS : ∀ n, S n = ∑ j ∈ Finset.range (n + 1), #(muGammaSymmetricsOfOrder n μ γ (f j))) :
    HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ (μ * f j * (f j - 1) / 2 + f j * (γ + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) (f j)) 1)
      (PowerSeries.mk fun n ↦ (S n : R)) := by
  simp_rw [← powerSeriesMk_card_muGammaSymmetricsOfOrder_eq R hμ γ]
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  simp only [PowerSeries.coeff_mk, hS n, Nat.cast_sum]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦ by
    simp [muGammaSymmetricsOfOrder_eq_empty_of_lt
      (lt_of_lt_of_le (Nat.not_lt.mp (Finset.mem_range.not.mp hj)) (hf_le j))]

/-- `HasSum` decomposition of `∑ g(n, μ, γ) X^n` by order `s` in `R⟦X⟧`. -/
theorem hasSum_powerSeriesMk_gCount (R : Type*) [CommRing R] [TopologicalSpace R]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) :
    HasSum (fun s : ℕ ↦ (X : R⟦X⟧) ^ (μ * s * (s - 1) / 2 + s * (γ + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) s) 1)
      (PowerSeries.mk fun n ↦ (gCount n μ γ : R)) :=
  hasSum_powerSeriesMk_subseq R hμ γ (fun n ↦ gCount n μ γ) id (fun _ ↦ le_rfl)
    fun n ↦ gCount_eq_sum_range n μ γ

/-- Formal `tsum` formula for `∑ g(n, μ, γ) X^n` in `R⟦X⟧`. -/
theorem powerSeriesMk_gCount_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) :
    (PowerSeries.mk fun n ↦ (gCount n μ γ : R)) =
      ∑' s : ℕ, (X : R⟦X⟧) ^ (μ * s * (s - 1) / 2 + s * (γ + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) s) 1 :=
  (hasSum_powerSeriesMk_gCount R hμ γ).tsum_eq.symm

/-- Formal infinite-product identity `∑ g(n, μ, γ) X^n = ∏' k, (1 + X^(μ k + γ + 1))` in `R⟦X⟧`
via Euler's distinct-parts $q$-series identity. -/
theorem powerSeriesMk_gCount_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) :
    (PowerSeries.mk fun n ↦ (gCount n μ γ : R)) =
      ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (μ * k + γ + 1)) := by
  rw [powerSeriesMk_gCount_eq_tsum R hμ γ,
    show (fun s : ℕ ↦ (X : R⟦X⟧) ^ (μ * s * (s - 1) / 2 + s * (γ + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) s) 1) =
      fun s ↦ ((X : R⟦X⟧) ^ (γ + 1)) ^ s * ((X : R⟦X⟧) ^ μ) ^ (s * (s - 1) / 2) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) s) 1 from
      funext fun s ↦ by rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (γ + 1) s,
        add_comm (s * (γ + 1)), mul_mul_pred_div_two],
    (hasSum_euler_distinct_series ((X : R⟦X⟧) ^ (γ + 1)) (q := (X : R⟦X⟧) ^ μ)
      (by simp [show μ ≠ 0 by omega])).tsum_eq]
  exact tprod_congr fun k ↦ by rw [← pow_mul, ← pow_add, add_comm (γ + 1), ← add_assoc]

/-- Series proof that `gCount n μ γ = distinctCongrCount n μ γ` for all `n ≥ 0` and `μ ≥ 2`. -/
theorem gCount_eq_distinctCongrCount_via_series (n : ℕ) {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) :
    gCount n μ γ = distinctCongrCount n μ γ := by
  let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hser : (PowerSeries.mk fun m ↦ (gCount m μ γ : ℤ)) =
      PowerSeries.mk fun m ↦ (distinctCongrCount m μ γ : ℤ) := by
    rw [powerSeriesMk_gCount_eq_tprod ℤ hμ γ,
      powerSeriesMk_distinctCongrCount_eq_tprod ℤ (by omega) γ]
  exact Int.ofNat.inj (by simpa using PowerSeries.ext_iff.mp hser n)

private theorem mul_even_pred_div_two (μ j : ℕ) :
    μ * (2 * j) * (2 * j - 1) / 2 = μ * j * (2 * j - 1) := by
  rw [show μ * (2 * j) * (2 * j - 1) = 2 * (μ * j * (2 * j - 1)) by ring,
    Nat.mul_div_right _ (by omega)]

private theorem mul_odd_pred_div_two (μ j : ℕ) :
    μ * (2 * j + 1) * (2 * j + 1 - 1) / 2 = μ * (2 * j + 1) * j := by
  rw [Nat.add_sub_cancel, show μ * (2 * j + 1) * (2 * j) = 2 * (μ * (2 * j + 1) * j) by ring,
    Nat.mul_div_right _ (by omega)]

/-- `HasSum` generating series for even-order `(μ, γ)`-symmetric partitions in `R⟦X⟧`. -/
theorem hasSum_powerSeriesMk_gEven (R : Type*) [CommRing R] [TopologicalSpace R]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) :
    HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ (μ * j * (2 * j - 1) + 2 * j * (γ + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) (2 * j)) 1)
      (PowerSeries.mk fun n ↦ (gEven n μ γ : R)) :=
  (hasSum_powerSeriesMk_subseq R hμ γ (fun n ↦ gEven n μ γ) (2 * ·) (fun j ↦ by omega)
    fun n ↦ gEven_eq_sum_range n μ γ).congr_fun fun j ↦ by rw [mul_even_pred_div_two]

/-- Formal `tsum` generating series for even-order `(μ, γ)`-symmetric partitions in `R⟦X⟧`. -/
theorem powerSeriesMk_gEven_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) :
    (PowerSeries.mk fun n ↦ (gEven n μ γ : R)) =
      ∑' j : ℕ, (X : R⟦X⟧) ^ (μ * j * (2 * j - 1) + 2 * j * (γ + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) (2 * j)) 1 :=
  (hasSum_powerSeriesMk_gEven R hμ γ).tsum_eq.symm

/-- `HasSum` generating series for odd-order `(μ, γ)`-symmetric partitions in `R⟦X⟧`. -/
theorem hasSum_powerSeriesMk_gOdd (R : Type*) [CommRing R] [TopologicalSpace R]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) :
    HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ (μ * (2 * j + 1) * j + (2 * j + 1) * (γ + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) (2 * j + 1)) 1)
      (PowerSeries.mk fun n ↦ (gOdd n μ γ : R)) :=
  (hasSum_powerSeriesMk_subseq R hμ γ (gOdd · μ γ) (2 * · + 1) (fun j ↦ by omega)
    (gOdd_eq_sum_range · μ γ)).congr_fun fun j ↦ by rw [mul_odd_pred_div_two]

/-- Formal `tsum` generating series for odd-order `(μ, γ)`-symmetric partitions in `R⟦X⟧`. -/
theorem powerSeriesMk_gOdd_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) :
    (PowerSeries.mk fun n ↦ (gOdd n μ γ : R)) =
      ∑' j : ℕ, (X : R⟦X⟧) ^ (μ * (2 * j + 1) * j + (2 * j + 1) * (γ + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ μ) (X ^ μ) (2 * j + 1)) 1 :=
  (hasSum_powerSeriesMk_gOdd R hμ γ).tsum_eq.symm

/-! ### Analytic Generating Series for `‖q‖ < 1` -/

private theorem card_distinctCongrOfCard_step_antidiag {μ : ℕ} (hμ : 1 ≤ μ) (γ s m : ℕ) :
    #(distinctCongrOfCard m μ γ (s + 1)) =
      ∑ ab ∈ Finset.antidiagonal m,
        (if γ + 1 + μ * s ≤ ab.1 then #(distinctCongrOfCard (ab.1 - (γ + 1 + μ * s)) μ γ s)
          else 0) * (if μ * (s + 1) ∣ ab.2 then 1 else 0) := by
  set d := μ * (s + 1); have hd0 : 0 < d := Nat.mul_pos hμ (Nat.succ_pos s)
  have hgeom : (1 - (X : ℤ⟦X⟧) ^ d) * PowerSeries.mk (fun k ↦ if d ∣ k then (1 : ℤ) else 0) =
      1 := by
    ext k; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [hd0.ne']
    · by_cases hk : d ≤ k
      · have hd : (d ∣ k - d) ↔ d ∣ k := Nat.dvd_sub_self_right.trans
          ⟨fun h ↦ h.elim id fun h' ↦ by rw [le_antisymm hk h'], Or.inl⟩
        simp only [hk, ↓reduceIte, PowerSeries.coeff_mk, hk0.ne', hd]; split_ifs <;> ring
      · simp [hk, hk0.ne', Nat.not_dvd_of_pos_of_lt hk0 (Nat.lt_of_not_ge hk)]
  have hm := PowerSeries.ext_iff.mp (show (PowerSeries.mk fun k ↦
      (#(distinctCongrOfCard k μ γ (s + 1)) : ℤ)) = ((X : ℤ⟦X⟧) ^ (γ + 1 + μ * s) *
        PowerSeries.mk fun k ↦ (#(distinctCongrOfCard k μ γ s) : ℤ)) *
          PowerSeries.mk (fun k ↦ if d ∣ k then (1 : ℤ) else 0) by
    rw [← mul_one (PowerSeries.mk _), ← hgeom, ← mul_assoc,
      powerSeriesMk_distinctCongrOfCard_step ℤ hμ γ s]) m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hm
  simp_rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk] at hm
  exact Nat.cast_inj (R := ℤ).mp (by push_cast; exact hm)

private theorem norm_natCast_le_coe {𝕜 : Type*} [NormedField 𝕜] (k : ℕ) : ‖(k : 𝕜)‖ ≤ (k : ℝ) := by
  induction k <;> [simp; (next ih =>
    rw [Nat.cast_succ, Nat.cast_succ]; exact (norm_add_le _ 1).trans (by simp [ih]))]

private theorem hasSum_and_summable_muGammaSymmetricsOfOrder {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {μ : ℕ} (hμ : 2 ≤ μ) (γ s : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖(#(muGammaSymmetricsOfOrder n μ γ s) : 𝕜) * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (#(muGammaSymmetricsOfOrder n μ γ s) : 𝕜) * q ^ n)
        (q ^ (μ * s * (s - 1) / 2 + s * (γ + 1)) / TauCeti.qPochhammer (q ^ μ) (q ^ μ) s) := by
  simp_rw [card_muGammaSymmetricsOfOrder_eq _ hμ γ s]
  induction s with
  | zero =>
    have ht : ∀ n, (#(distinctCongrOfCard n μ γ 0) : 𝕜) * q ^ n = if n = 0 then 1 else 0 :=
      fun n ↦ by rw [card_distinctCongrOfCard_zero]; split_ifs <;> simp [*]
    simp_rw [ht, apply_ite norm, norm_one, norm_zero]
    exact ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable, by simpa using hasSum_ite_eq 0 (1 : 𝕜)⟩
  | succ s ih =>
    set c := γ + 1 + μ * s; set d := μ * (s + 1)
    have hd0 : 0 < d := Nat.mul_pos (by omega) (Nat.succ_pos s)
    have hqd : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hd0.ne'
    let f : ℕ → 𝕜 := fun a ↦
      (if c ≤ a then (#(distinctCongrOfCard (a - c) μ γ s) : 𝕜) else 0) * q ^ a
    have hfc : f ∘ (· + c) = fun a ↦ q ^ c * ((#(distinctCongrOfCard a μ γ s) : 𝕜) * q ^ a) := by
      ext1 a; simp only [Function.comp_apply, f, le_add_self, ↓reduceIte, pow_add]
      rw [congrArg (fun k ↦ (#(distinctCongrOfCard k μ γ s) : 𝕜)) (Nat.add_sub_cancel a c)]; ring
    have hfv : ∀ a ∉ Set.range (· + c), f a = 0 := fun a ha ↦ by
      simp [f, show ¬ c ≤ a from fun h ↦ ha ⟨a - c, Nat.sub_add_cancel h⟩]
    have hf_sum : HasSum f (q ^ c * (q ^ (μ * s * (s - 1) / 2 + s * (γ + 1)) /
        TauCeti.qPochhammer (q ^ μ) (q ^ μ) s)) :=
      ((add_left_injective c).hasSum_iff hfv).mp (hfc ▸ ih.2.mul_left (q ^ c))
    have hf_norm : Summable fun a ↦ ‖f a‖ :=
      ((add_left_injective c).summable_iff fun a ha ↦ by simp [hfv a ha]).mp
        ((ih.1.mul_left ‖q ^ c‖).congr fun a ↦ by
          simp only [Function.comp_apply, ← norm_mul, ← congrFun hfc a])
    let g : ℕ → 𝕜 := fun b ↦ (if d ∣ b then (1 : 𝕜) else 0) * q ^ b
    have hinj : Function.Injective (d * ·) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd0 h
    have hgv : ∀ b ∉ Set.range (d * ·), g b = 0 := fun b hb ↦ by
      simp [g, show ¬ d ∣ b from fun ⟨k, hk⟩ ↦ hb ⟨k, hk.symm⟩]
    have hgc : g ∘ (d * ·) = fun k ↦ (q ^ d) ^ k := by ext1 k; simp [g, pow_mul]
    have hg_sum : HasSum g ((1 - q ^ d)⁻¹) :=
      (hinj.hasSum_iff hgv).mp (hgc ▸ hasSum_geometric_of_norm_lt_one hqd)
    have hg_norm : Summable fun b ↦ ‖g b‖ :=
      (hinj.summable_iff fun b hb ↦ by simp [hgv b hb]).mp
        ((summable_geometric_of_lt_one (norm_nonneg _) hqd).congr fun k ↦ by
          rw [← norm_pow, ← congrFun hgc k]; rfl)
    have hanti : (fun m : ℕ ↦ (#(distinctCongrOfCard m μ γ (s + 1)) : 𝕜) * q ^ m) =
        fun m : ℕ ↦ ∑ ab ∈ Finset.antidiagonal m, f ab.1 * g ab.2 := funext fun m ↦ by
      rw [card_distinctCongrOfCard_step_antidiag (by omega) γ s m, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hpow : q ^ ab.1 * q ^ ab.2 = q ^ m := by rw [← pow_add, Finset.mem_antidiagonal.mp hab]
      dsimp [f, g, c, d]; push_cast; rw [← hpow]; ring
    have hnorm := summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm
    refine ⟨hnorm.congr fun m ↦ by rw [congrFun hanti m],
      ((hanti ▸ hnorm.of_norm).hasSum_iff).mpr ?_⟩
    rw [hanti, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm,
      hf_sum.tsum_eq, hg_sum.tsum_eq, TauCeti.qPochhammer_succ]
    dsimp only [c, d]; rw [exp_succ_eq μ γ s, pow_add q (γ + 1 + μ * s), ← pow_succ',
      ← pow_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

private theorem summable_prod_muGammaSymmetricsOfOrder {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ (#(muGammaSymmetricsOfOrder p.1 μ γ p.2) : 𝕜) * q ^ p.1 := by
  set r : ℝ := ‖q‖; have hr0 : 0 ≤ r := norm_nonneg q
  have hr1 : ‖r‖ < 1 := by simpa [r, Real.norm_of_nonneg hr0] using hq
  have hswap : Summable fun p : ℕ × ℕ ↦
      (#(muGammaSymmetricsOfOrder p.2 μ γ p.1) : ℝ) * r ^ p.2 := by
    rw [summable_prod_of_nonneg fun p ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 p.2)]
    exact ⟨fun s ↦ (hasSum_and_summable_muGammaSymmetricsOfOrder hμ γ s hr1).2.summable,
      ((hasSum_euler_distinct_analytic (r ^ (γ + 1)) (q := r ^ μ) (by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr1 (by omega))).summable.congr
          fun s ↦ by rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (γ + 1) s,
            add_comm (s * (γ + 1)), mul_mul_pred_div_two]).congr fun s ↦
        ((hasSum_and_summable_muGammaSymmetricsOfOrder hμ γ s hr1).2.tsum_eq).symm⟩
  refine ((Equiv.prodComm ℕ ℕ).summable_iff.mp hswap : Summable fun p : ℕ × ℕ ↦
      (#(muGammaSymmetricsOfOrder p.1 μ γ p.2) : ℝ) * r ^ p.1).of_norm_bounded fun p ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_natCast_le_coe _) (pow_nonneg hr0 _)

private theorem tsum_subseq_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) (S : ℕ → ℕ) (f : ℕ → ℕ)
    (hf_inj : Function.Injective f) (hf_le : ∀ j, j ≤ f j)
    (hS : ∀ n, S n = ∑ j ∈ Finset.range (n + 1), #(muGammaSymmetricsOfOrder n μ γ (f j))) :
    (∑' n : ℕ, (S n : 𝕜) * q ^ n) =
      ∑' j : ℕ, q ^ (μ * f j * (f j - 1) / 2 + f j * (γ + 1)) /
        TauCeti.qPochhammer (q ^ μ) (q ^ μ) (f j) := by
  have hvanish : ∀ n, ∀ j ∉ Finset.range (n + 1),
      (#(muGammaSymmetricsOfOrder n μ γ (f j)) : 𝕜) * q ^ n = 0 := fun n j hj ↦ by
    simp [muGammaSymmetricsOfOrder_eq_empty_of_lt
      (lt_of_lt_of_le (Nat.not_lt.mp (Finset.mem_range.not.mp hj)) (hf_le j))]
  have hcomp : Summable (Function.uncurry fun n j ↦
      (#(muGammaSymmetricsOfOrder n μ γ (f j)) : 𝕜) * q ^ n) :=
    (summable_prod_muGammaSymmetricsOfOrder hμ γ hq).comp_injective
      (i := fun p : ℕ × ℕ ↦ (p.1, f p.2)) fun p₁ p₂ h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (hf_inj h.2)
  rw [show (fun n : ℕ ↦ (S n : 𝕜) * q ^ n) =
      fun n ↦ ∑' j : ℕ, (#(muGammaSymmetricsOfOrder n μ γ (f j)) : 𝕜) * q ^ n from
      funext fun n ↦ by rw [tsum_eq_sum (hvanish n), ← Finset.sum_mul, hS n, Nat.cast_sum],
    ← hcomp.tsum_comm' (fun n ↦ summable_of_ne_finset_zero (hvanish n))
      fun j ↦ (hasSum_and_summable_muGammaSymmetricsOfOrder hμ γ (f j) hq).2.summable]
  exact tsum_congr fun j ↦ (hasSum_and_summable_muGammaSymmetricsOfOrder hμ γ (f j) hq).2.tsum_eq

private theorem euler_analytic_pow_congr {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    (μ γ : ℕ) (q : 𝕜) :
    (∑' s : ℕ, (q ^ (γ + 1)) ^ s * (q ^ μ) ^ (s * (s - 1) / 2) /
        TauCeti.qPochhammer (q ^ μ) (q ^ μ) s) =
      ∑' s : ℕ, q ^ (μ * s * (s - 1) / 2 + s * (γ + 1)) /
        TauCeti.qPochhammer (q ^ μ) (q ^ μ) s := tsum_congr fun s ↦ by
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (γ + 1) s, add_comm (s * (γ + 1)),
    mul_mul_pred_div_two]

/-- Analytic generating series identity for `g(n, μ, γ)` on `‖q‖ < 1`. -/
theorem tsum_gCount_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gCount n μ γ : 𝕜) * q ^ n) =
      ∑' s : ℕ, q ^ (μ * s * (s - 1) / 2 + s * (γ + 1)) /
        TauCeti.qPochhammer (q ^ μ) (q ^ μ) s :=
  tsum_subseq_analytic hμ γ hq (fun n ↦ gCount n μ γ) id Function.injective_id
    (fun _ ↦ le_rfl) fun n ↦ gCount_eq_sum_range n μ γ

/-- Analytic `qPochhammerInf` form of the generating series for `g(n, μ, γ)` on `‖q‖ < 1`. -/
theorem tsum_gCount_analytic_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gCount n μ γ : 𝕜) * q ^ n) = TauCeti.qPochhammerInf (-q ^ (γ + 1)) (q ^ μ) := by
  rw [tsum_gCount_analytic hμ γ hq, ← euler_analytic_pow_congr,
    tsum_euler_distinct_eq_qPochhammerInf (q ^ (γ + 1))
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega))]

/-- Analytic infinite-product form of the generating series for `g(n, μ, γ)` on `‖q‖ < 1`. -/
theorem tsum_gCount_analytic_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gCount n μ γ : 𝕜) * q ^ n) = ∏' n : ℕ, (1 + q ^ (μ * n + γ + 1)) := by
  rw [tsum_gCount_analytic hμ γ hq, ← euler_analytic_pow_congr,
    tsum_euler_distinct_analytic_eq_tprod (q ^ (γ + 1))
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega))]
  exact tprod_congr fun n ↦ by rw [← pow_mul, ← pow_add, add_comm (γ + 1), ← add_assoc]

/-- Analytic generating series for even-order `(μ, γ)`-symmetric partitions on `‖q‖ < 1`. -/
theorem tsum_gEven_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gEven n μ γ : 𝕜) * q ^ n) =
      ∑' j : ℕ, q ^ (μ * j * (2 * j - 1) + 2 * j * (γ + 1)) /
        TauCeti.qPochhammer (q ^ μ) (q ^ μ) (2 * j) := by
  rw [tsum_subseq_analytic hμ γ hq (fun n ↦ gEven n μ γ) (2 * ·) (fun a b h ↦ by dsimp at h; omega)
    (fun j ↦ by omega) fun n ↦ gEven_eq_sum_range n μ γ]
  exact tsum_congr fun j ↦ by rw [mul_even_pred_div_two]

/-- Analytic generating series for odd-order `(μ, γ)`-symmetric partitions on `‖q‖ < 1`. -/
theorem tsum_gOdd_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {μ : ℕ} (hμ : 2 ≤ μ) (γ : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gOdd n μ γ : 𝕜) * q ^ n) =
      ∑' j : ℕ, q ^ (μ * (2 * j + 1) * j + (2 * j + 1) * (γ + 1)) /
        TauCeti.qPochhammer (q ^ μ) (q ^ μ) (2 * j + 1) := by
  rw [tsum_subseq_analytic hμ γ hq (fun n ↦ gOdd n μ γ) (fun j ↦ 2 * j + 1)
    (fun a b h ↦ by dsimp at h; omega) (fun j ↦ by omega) fun n ↦ gOdd_eq_sum_range n μ γ]
  exact tsum_congr fun j ↦ by rw [mul_odd_pred_div_two]

/-! ### Explicit Verification of `(2, 1)`-Symmetric Partitions of `10` -/

private def exDist10 : (10 : ℕ).Partition := ⟨{10}, by intro i hi; simp at hi; omega, by decide⟩
private def exDist82 : (10 : ℕ).Partition := ⟨{8, 2}, by intro i hi; simp at hi; omega, by decide⟩
private def exDist64 : (10 : ℕ).Partition := ⟨{6, 4}, by intro i hi; simp at hi; omega, by decide⟩

private theorem sort_parts_eq_of_sortedGE {n : ℕ} (p : n.Partition) (l : List ℕ)
    (hl : l.SortedGE) (hp : p.parts = l) : p.parts.sort (· ≥ ·) = l :=
  hp ▸ List.Perm.eq_of_sortedGE (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE hl
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≥ ·)))

private theorem mem_distinctCongrSet_ten_two_one_iff (β : (10 : ℕ).Partition) :
    β ∈ DistinctCongrSet 10 2 1 ↔ β.parts = {10} ∨ β.parts = {8, 2} ∨ β.parts = {6, 4} := by
  rw [mem_distinctCongrSet_iff_exists]
  refine ⟨fun ⟨hnod, hex⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hval : β.parts.toFinset.val = β.parts := Multiset.dedup_eq_self.mpr hnod
    have hfilt : β.parts.toFinset ∈ ({{10}, {8, 2}, {6, 4}} : Finset (Finset ℕ)) := by
      rw [← show (({2, 4, 6, 8, 10} : Finset ℕ).powerset.filter fun s ↦ s.sum id = 10) =
          {{10}, {8, 2}, {6, 4}} by decide]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun m hm ↦ ?_,
        by rw [Finset.sum, hval, Multiset.map_id]; exact β.parts_sum⟩
      obtain ⟨_, _⟩ := hex m (Multiset.mem_toFinset.mp hm)
      have := β.le_of_mem_parts (Multiset.mem_toFinset.mp hm); simp; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfilt
    rcases hfilt with h | h | h <;> [left; (right; left); (right; right)] <;>
      (rw [← hval, h]; decide)
  · rcases h with h | h | h <;> exact ⟨by rw [h]; decide, fun m hm ↦ by
      rw [h] at hm; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hm; exact ⟨(m - 2) / 2, by omega⟩⟩

private theorem mem_exDist : exDist10 ∈ DistinctCongrSet 10 2 1 ∧
    exDist82 ∈ DistinctCongrSet 10 2 1 ∧ exDist64 ∈ DistinctCongrSet 10 2 1 := by
  simp only [mem_distinctCongrSet_ten_two_one_iff]
  exact ⟨.inl rfl, .inr (.inl rfl), .inr (.inr rfl)⟩

private theorem symm_parts_ten {β : (10 : ℕ).Partition} (hβ : β ∈ DistinctCongrSet 10 2 1)
    (hp : β.parts = {10}) :
    ((muGammaSymmetricEquiv 10 (by omega) 1).symm ⟨β, hβ⟩).1.parts = {5, 1, 1, 1, 1, 1} := by
  rw [muGammaSymmetricEquiv_symm_apply, distinctCongrToMuGamma_def]; dsimp only
  have hp1 : partAt β 1 = 10 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, partAt_succ,
      sort_parts_eq_of_sortedGE β [10] (by decide) hp]; rfl
  rw [show β.parts.card = 1 by rw [hp]; rfl, show List.range 1 = [0] by decide,
    List.map_singleton, zero_add, expectedTail_one, hp1]; decide

private theorem symm_parts_pair (l : List ℕ) {a b : ℕ} {β : (10 : ℕ).Partition}
    (hp : β.parts = {a, b}) (hβ : β ∈ DistinctCongrSet 10 2 1)
    (hs : [a, b].SortedGE := by decide)
    (hl : [1 + (a - 1 - 1) / 2, 2 + (b - 1 - 1) / 2] ++
      (List.replicate ((2 - 1) * (2 + (b - 1 - 1) / 2 - 2) + 1) 2 ++
        List.replicate ((2 - 1) * (1 + (a - 1 - 1) / 2 - (2 + (b - 1 - 1) / 2) + 1) - 1) 1) =
        l := by decide) :
    ((muGammaSymmetricEquiv 10 (by omega) 1).symm ⟨β, hβ⟩).1.parts = l := by
  rw [muGammaSymmetricEquiv_symm_apply, distinctCongrToMuGamma_def]; dsimp only
  have hsort := sort_parts_eq_of_sortedGE β [a, b] hs hp
  have hp1 : partAt β 1 = a := by rw [show (1 : ℕ) = 0 + 1 by rfl, partAt_succ, hsort]; rfl
  have hp2 : partAt β 2 = b := by rw [show (2 : ℕ) = 1 + 1 by rfl, partAt_succ, hsort]; rfl
  rw [show β.parts.card = 2 by rw [hp]; simp, show List.range 2 = [0, 1] by decide, List.map_cons,
    List.map_singleton, zero_add, expectedTail_pos 2 1 (by omega),
    show (List.range' 1 (2 - 1)).reverse = [1] by decide, List.flatMap_singleton, hp1, hp2, hl]

/-- The `(2, 1)`-symmetric partitions of `10` are precisely `(5, 1^5)`, `(4, 2^2, 1^2)`,
and `(3^2, 2^2)`. -/
theorem mem_muGammaSymmetrics_ten_two_one_iff (lam : (10 : ℕ).Partition) :
    lam ∈ muGammaSymmetrics 10 2 1 ↔
      lam.parts = {5, 1, 1, 1, 1, 1} ∨ lam.parts = {4, 2, 2, 1, 1} ∨
        lam.parts = {3, 3, 2, 2} := by
  let e : muGammaSymmetrics 10 2 1 ≃ DistinctCongrSet 10 2 1 :=
    muGammaSymmetricEquiv 10 (by omega) 1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlam : lam.parts = (e.symm (e ⟨lam, h⟩)).1.parts :=
      congrArg (fun x ↦ x.1.parts) (e.symm_apply_apply ⟨lam, h⟩).symm
    rcases (mem_distinctCongrSet_ten_two_one_iff (e ⟨lam, h⟩).1).mp
        (e ⟨lam, h⟩).2 with hy | hy | hy
    · exact Or.inl (hlam.trans (symm_parts_ten _ hy))
    · exact Or.inr (Or.inl (hlam.trans (symm_parts_pair [4, 2, 2, 1, 1] hy _)))
    · exact Or.inr (Or.inr (hlam.trans (symm_parts_pair [3, 3, 2, 2] hy _)))
  · rcases h with h | h | h
    · rw [Nat.Partition.ext (h.trans (symm_parts_ten mem_exDist.1 rfl).symm)]; exact (e.symm _).2
    · rw [Nat.Partition.ext (h.trans (symm_parts_pair [4, 2, 2, 1, 1] rfl mem_exDist.2.1).symm)]
      exact (e.symm _).2
    · rw [Nat.Partition.ext (h.trans (symm_parts_pair [3, 3, 2, 2] rfl mem_exDist.2.2).symm)]
      exact (e.symm _).2

/-- Explicit finset enumeration of `muGammaSymmetrics 10 2 1`. -/
theorem muGammaSymmetrics_ten_two_one_eq :
    muGammaSymmetrics 10 2 1 =
      { ⟨{5, 1, 1, 1, 1, 1}, by intro i hi; simp at hi; omega, by decide⟩,
        ⟨{4, 2, 2, 1, 1}, by intro i hi; simp at hi; omega, by decide⟩,
        ⟨{3, 3, 2, 2}, by intro i hi; simp at hi; omega, by decide⟩ } := by
  ext lam; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff]
  exact mem_muGammaSymmetrics_ten_two_one_iff lam

/-- Explicit count `g(10, 2, 1) = 3`. -/
theorem gCount_ten_two_one : gCount 10 2 1 = 3 := by
  rw [gCount_def, muGammaSymmetrics_ten_two_one_eq, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff]; decide

private theorem fwd_parts_of_symm {a b : (10 : ℕ).Partition} {ha : a ∈ muGammaSymmetrics 10 2 1}
    {hb : b ∈ DistinctCongrSet 10 2 1}
    (hp : ((muGammaSymmetricEquiv 10 (by omega) 1).symm ⟨b, hb⟩).1.parts = a.parts) :
    (muGammaSymmetricEquiv 10 (by omega) 1 ⟨a, ha⟩).1.parts = b.parts := by
  rw [show (⟨a, ha⟩ : muGammaSymmetrics 10 2 1) = (muGammaSymmetricEquiv 10 (by omega) 1).symm
      ⟨b, hb⟩ from Subtype.ext (Nat.Partition.ext hp.symm),
    (muGammaSymmetricEquiv 10 (by omega) 1).apply_symm_apply]

/-- Forward evaluation of `muGammaSymmetricEquiv 10 (by omega) 1` on `(5, 1^5)`, `(4, 2^2, 1^2)`,
and `(3^2, 2^2)`. -/
theorem muGammaSymmetricEquiv_ten_two_one_apply :
    (∀ h : (⟨{5, 1, 1, 1, 1, 1}, by intro i hi; simp at hi; omega, by decide⟩ :
          (10 : ℕ).Partition) ∈ muGammaSymmetrics 10 2 1,
        (muGammaSymmetricEquiv 10 (by omega) 1 ⟨_, h⟩).1.parts = {10}) ∧
      (∀ h : (⟨{4, 2, 2, 1, 1}, by intro i hi; simp at hi; omega, by decide⟩ :
          (10 : ℕ).Partition) ∈ muGammaSymmetrics 10 2 1,
        (muGammaSymmetricEquiv 10 (by omega) 1 ⟨_, h⟩).1.parts = {8, 2}) ∧
      (∀ h : (⟨{3, 3, 2, 2}, by intro i hi; simp at hi; omega, by decide⟩ :
          (10 : ℕ).Partition) ∈ muGammaSymmetrics 10 2 1,
        (muGammaSymmetricEquiv 10 (by omega) 1 ⟨_, h⟩).1.parts = {6, 4}) :=
  ⟨fun _ ↦ fwd_parts_of_symm (hb := mem_exDist.1) (symm_parts_ten _ rfl),
   fun _ ↦ fwd_parts_of_symm (hb := mem_exDist.2.1) (symm_parts_pair [4, 2, 2, 1, 1] rfl _),
   fun _ ↦ fwd_parts_of_symm (hb := mem_exDist.2.2) (symm_parts_pair [3, 3, 2, 2] rfl _)⟩

/-- Inverse evaluation of `(muGammaSymmetricEquiv 10 (by omega) 1).symm` on `(10)`, `(8, 2)`,
and `(6, 4)`. -/
theorem muGammaSymmetricEquiv_ten_two_one_symm_apply :
    (∀ h : (⟨{10}, by intro i hi; simp at hi; omega, by decide⟩ :
          (10 : ℕ).Partition) ∈ DistinctCongrSet 10 2 1,
        ((muGammaSymmetricEquiv 10 (by omega) 1).symm ⟨_, h⟩).1.parts = {5, 1, 1, 1, 1, 1}) ∧
      (∀ h : (⟨{8, 2}, by intro i hi; simp at hi; omega, by decide⟩ :
          (10 : ℕ).Partition) ∈ DistinctCongrSet 10 2 1,
        ((muGammaSymmetricEquiv 10 (by omega) 1).symm ⟨_, h⟩).1.parts = {4, 2, 2, 1, 1}) ∧
      (∀ h : (⟨{6, 4}, by intro i hi; simp at hi; omega, by decide⟩ :
          (10 : ℕ).Partition) ∈ DistinctCongrSet 10 2 1,
        ((muGammaSymmetricEquiv 10 (by omega) 1).symm ⟨_, h⟩).1.parts = {3, 3, 2, 2}) :=
  ⟨fun _ ↦ symm_parts_ten _ rfl,
   fun _ ↦ symm_parts_pair [4, 2, 2, 1, 1] rfl _,
   fun _ ↦ symm_parts_pair [3, 3, 2, 2] rfl _⟩

end Papers.arxiv_2209_10274
