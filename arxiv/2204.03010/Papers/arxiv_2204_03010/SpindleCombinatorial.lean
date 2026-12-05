module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Winter, "Poset Ramsey number
   $R(P,Q_n)$. I. Complete multipartite posets", arXiv:2204.03010,
   https://arxiv.org/abs/2204.03010. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.PosetGluing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2204_03010.SpindleDefs

import PaperLib.Order.UpperLower.Dilworth
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Perm

/-!
# Combinatorial Spindle Bounds and Uniform Antitone Diamond Multiplier

Combinatorial Pigeonhole–Dilworth spindle bounds, quantitative factorial thresholds, and the
uniform antitone diamond multiplier API for Christian Winter, *Poset Ramsey number $R(P, Q_n)$.
I. Complete multipartite posets* (`arXiv:2204.03010v1`, Sections 3–4).

## Main declarations

- `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_one`,
  `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_zero_two_zero`,
  `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_zero_le_add_two_mul_clog`,
  `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le_add_of_lt_factorial`.
- `Papers.arxiv_2204_03010.pow_div_exp_lt_factorial`,
  `Papers.arxiv_2204_03010.spindleDeltaAux`, `Papers.arxiv_2204_03010.spindleCoeffAux`,
  `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le_add_ceil`,
  `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le_coeffAux_add_one`.
- `Papers.arxiv_2204_03010.diamondRamseyDelta`, `Papers.arxiv_2204_03010.diamondRamseyCoeff`,
  `Papers.arxiv_2204_03010.diamondRamseyMul`,
  `Papers.arxiv_2204_03010.posetRamsey₂_diamondPoset_le_diamondRamseyMul`,
  `Papers.arxiv_2204_03010.diamondRamseyDelta_antitone`,
  `Papers.arxiv_2204_03010.diamondRamseyMul_antitone`,
  `Papers.arxiv_2204_03010.tendsto_diamondRamseyDelta_zero`,
  `Papers.arxiv_2204_03010.tendsto_diamondRamseyMul_excess`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_03010

open Order

/-! ### 1. Boundary Spindle Evaluations and Combinatorial Pigeonhole–Dilworth Criterion -/

section CombinatorialSpindle

/-- Exact off-diagonal poset Ramsey number $R(S_{r, 1, t}, Q_n) = n + r + t$. -/
theorem posetRamsey₂_spindlePoset_one (r t n : ℕ) :
    posetRamsey₂ (SpindlePoset r 1 t) (Finset (Fin n)) = n + r + t := by
  rw [posetRamsey₂_congr (SpindlePoset.orderIsoFin r t) (OrderIso.refl _),
    posetRamsey₂_fin_finset_fin (by omega : 1 ≤ r + 1 + t)]; omega
/-- Exact off-diagonal poset Ramsey number $R(S_{0, 2, 0}, Q_n) = n + 2$. -/
theorem posetRamsey₂_spindlePoset_zero_two_zero (n : ℕ) :
    posetRamsey₂ (SpindlePoset 0 2 0) (Finset (Fin n)) = n + 2 := by
  rw [posetRamsey₂_congr (SpindlePoset.orderIsoAntichainPoset 2) (OrderIso.refl _),
    posetRamsey₂_antichainPoset_two_finset_fin]
/-- Antichain ceiling bound $R(S_{0, s, 0}, Q_n) \le n + 2 \lceil \log_2 s \rceil$. -/
theorem posetRamsey₂_spindlePoset_zero_le_add_two_mul_clog (s n : ℕ) :
    posetRamsey₂ (SpindlePoset 0 s 0) (Finset (Fin n)) ≤ n + 2 * Nat.clog 2 s := by
  rw [posetRamsey₂_congr (SpindlePoset.orderIsoAntichainPoset s) (OrderIso.refl _)]
  exact posetRamsey₂_antichainPoset_le_add_two_mul_clog s n
private lemma finDisjointCastAddNatAdd (n k : ℕ) :
    Disjoint (Finset.univ.map (Fin.castAddEmb k) : Finset (Fin (n + k)))
      (Finset.univ.map (Fin.natAddEmb n)) := by
  rw [Finset.disjoint_left]; intro z hzX hzY
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hzX; obtain ⟨j, -, heq⟩ := Finset.mem_map.mp hzY
  have hv := congrArg Fin.val heq
  simp only [Fin.natAddEmb_apply, Fin.castAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
  have := i.isLt; omega
private def natAddEquivSubtype (n k : ℕ) :
    Fin k ≃
      {y : Fin (n + k) // y ∈ (Finset.univ.map (Fin.natAddEmb n) : Finset (Fin (n + k)))} where
  toFun j := ⟨Fin.natAdd n j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  invFun y := ⟨y.1.val - n, by
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp y.2; have hv := congrArg Fin.val hj
    simp only [Fin.natAddEmb_apply, Fin.val_natAdd] at hv; omega⟩
  left_inv j := by apply Fin.ext; simp
  right_inv y := by
    apply Subtype.ext; apply Fin.ext; obtain ⟨j, -, hj⟩ := Finset.mem_map.mp y.2
    have hv := congrArg Fin.val hj; simp only [Fin.natAddEmb_apply, Fin.val_natAdd] at hv ⊢; omega
private lemma card_boundary_prod (r t n k : ℕ) :
    Fintype.card ((Fin r → Finset (Fin (n + k))) × (Fin t → Finset (Fin (n + k)))) =
      2 ^ ((r + t) * (n + k)) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← Nat.pow_mul, ← Nat.pow_mul,
    ← Nat.pow_add, ← Nat.left_distrib, Nat.mul_comm]

/-- Combinatorial Pigeonhole–Dilworth criterion for spindles: if $2 \le s$, $r + t \le k$, and
$2^{(r + t)(n + k)} (s - 1)^{k + 1} < k!$, then $R(S_{r, s, t}, Q_n) \le n + k$. -/
theorem posetRamsey₂_spindlePoset_le_add_of_lt_factorial {r s t n k : ℕ}
    (hs : 2 ≤ s) (hrtk : r + t ≤ k)
    (hfact : 2 ^ ((r + t) * (n + k)) * (s - 1) ^ (k + 1) < k.factorial) :
    posetRamsey₂ (SpindlePoset r s t) (Finset (Fin n)) ≤ n + k := by
  rw [posetRamsey₂_le_iff, isPosetRamsey₂_iff]; intro χ
  by_cases hred : HasMonoPosetCopy (Finset (Fin n)) χ true
  · exact Or.inr hred
  left
  let X : Finset (Fin (n + k)) := Finset.univ.map (Fin.castAddEmb k)
  let Y : Finset (Fin (n + k)) := Finset.univ.map (Fin.natAddEmb n)
  have hXY : Disjoint X Y := finDisjointCastAddNatAdd n k; let eY := natAddEquivSubtype n k
  choose Xs hXs_mono hXs_sub hXs_blue using fun σ : Equiv.Perm (Fin k) ↦
    (exists_red_finset_or_blue_prefixChain_finset hXY (by simp [X] : X.card = n)
      (σ.trans eY) χ).resolve_left hred
  let Z (σ : Equiv.Perm (Fin k)) (i : Fin (k + 1)) := Xs σ i ∪ prefixFinset (σ.trans eY) i
  have hZ_inter (σ : Equiv.Perm (Fin k)) (i : Fin (k + 1)) :
      Z σ i ∩ Y = prefixFinset (σ.trans eY) i := by
    dsimp only [Z]; rw [Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp (hXY.mono_left (hXs_sub σ i)),
      Finset.inter_eq_left.mpr (prefixFinset_subset (σ.trans eY) i), Finset.empty_union]
  have hZ_strict (σ : Equiv.Perm (Fin k)) : StrictMono (Z σ) := fun i₁ i₂ hlt ↦
    ssubset_of_subset_of_ne (Finset.union_subset_union (hXs_mono σ hlt.le)
      ((prefixFinset_strictMono (σ.trans eY)) hlt).le)
      fun heq ↦ ((prefixFinset_strictMono (σ.trans eY)) hlt).ne
        (by rw [← hZ_inter σ i₁, ← hZ_inter σ i₂, heq])
  let B := (Fin r → Finset (Fin (n + k))) × (Fin t → Finset (Fin (n + k)))
  let bdry (σ : Equiv.Perm (Fin k)) : B :=
    (fun a ↦ Z σ ⟨a.val, by omega⟩, fun b ↦ Z σ ⟨k + 1 - t + b.val, by omega⟩)
  have hpig : (Finset.univ : Finset B).card * (s - 1) ^ (k + 1) <
      (Finset.univ : Finset (Equiv.Perm (Fin k))).card := by
    rwa [Finset.card_univ, Finset.card_univ, card_boundary_prod, Fintype.card_perm,
      Fintype.card_fin]
  obtain ⟨p, -, hp_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun σ _ ↦ Finset.mem_univ (bdry σ)) hpig
  let F₀ : Finset (Equiv.Perm (Fin k)) := Finset.univ.filter (fun σ ↦ bdry σ = p)
  have hF₀_gt : (s - 1) ^ (k + 1) < F₀.card := hp_card
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hF₀_gt)
  have hbot_eq {σ : Equiv.Perm (Fin k)} (hσ : σ ∈ F₀) (a : Fin r) :
      Z σ ⟨a.val, by omega⟩ = p.1 a := congrFun (congrArg Prod.fst (Finset.mem_filter.mp hσ).2) a
  have htop_eq {σ : Equiv.Perm (Fin k)} (hσ : σ ∈ F₀) (b : Fin t) :
      Z σ ⟨k + 1 - t + b.val, by omega⟩ = p.2 b :=
    congrFun (congrArg Prod.snd (Finset.mem_filter.mp hσ).2) b
  let P : Finset (Finset (Fin (n + k))) := F₀.biUnion (fun σ ↦ Finset.univ.image (Z σ))
  have hP_blue {U : Finset (Fin (n + k))} (hU : U ∈ P) : χ U = false := by
    obtain ⟨σ, -, himg⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp himg; exact hXs_blue σ i
  by_cases hanti : ∃ A : Finset (Finset (Fin (n + k))),
      A ⊆ P ∧ A.card = s ∧ IsAntichain (· ≤ ·) (A : Set (Finset (Fin (n + k))))
  · obtain ⟨A, hAP, hA_card, hA_anti⟩ := hanti
    have hA_mid {u : Finset (Fin (n + k))} (hu : u ∈ A) :
        (∀ a : Fin r, p.1 a < u) ∧ (∀ b : Fin t, u < p.2 b) := by
      have hex_other : ∃ v ∈ A, v ≠ u := by
        by_contra hall; push Not at hall
        have hle1 : A.card ≤ 1 :=
          (Finset.card_le_card fun v hv ↦ Finset.mem_singleton.mpr (hall v hv)).trans (by simp)
        omega
      obtain ⟨v, hvA, hvu⟩ := hex_other
      obtain ⟨σ₁, hσ₁, himg₁⟩ := Finset.mem_biUnion.mp (hAP hu)
      obtain ⟨ℓ₁, -, rfl⟩ := Finset.mem_image.mp himg₁
      obtain ⟨σ₂, hσ₂, himg₂⟩ := Finset.mem_biUnion.mp (hAP hvA)
      obtain ⟨ℓ₂, -, rfl⟩ := Finset.mem_image.mp himg₂
      have hnot_eq (heq_z : Z σ₁ ℓ₁ = Z σ₂ ℓ₁) : False := (le_total ℓ₁ ℓ₂).elim
        (fun hle ↦ hA_anti hu hvA hvu.symm (heq_z.trans_le ((hZ_strict σ₂).monotone hle)))
        (fun hle ↦ hA_anti hvA hu hvu (((hZ_strict σ₂).monotone hle).trans_eq heq_z.symm))
      have hr_le : r ≤ ℓ₁.val := by
        by_contra hlt_r
        exact hnot_eq ((hbot_eq hσ₁ ⟨ℓ₁.val, by omega⟩).trans (hbot_eq hσ₂ ⟨ℓ₁.val, by omega⟩).symm)
      have hℓ_lt : ℓ₁.val < k + 1 - t := by
        by_contra hge_t
        let b₀ : Fin t := ⟨ℓ₁.val - (k + 1 - t), by have := ℓ₁.isLt; omega⟩
        have hb₀ : (⟨k + 1 - t + b₀.val, by omega⟩ : Fin (k + 1)) = ℓ₁ :=
          Fin.ext (by dsimp only [b₀]; omega)
        exact hnot_eq ((hb₀ ▸ htop_eq hσ₁ b₀).trans (hb₀ ▸ htop_eq hσ₂ b₀).symm)
      exact ⟨fun a ↦ hbot_eq hσ₁ a ▸ hZ_strict σ₁ (Fin.lt_def.mpr (by dsimp; omega)),
        fun b ↦ htop_eq hσ₁ b ▸ hZ_strict σ₁ (Fin.lt_def.mpr (by dsimp; omega))⟩
    let BlueSub := {U : Finset (Fin (n + k)) // χ U = false}
    let botC : Fin r ↪o BlueSub := OrderEmbedding.ofStrictMono
      (fun a ↦ ⟨p.1 a, hbot_eq hσ₀ a ▸ hXs_blue σ₀ ⟨a.val, by omega⟩⟩) fun a₁ a₂ hab ↦ by
        change p.1 a₁ < p.1 a₂; rw [← hbot_eq hσ₀ a₁, ← hbot_eq hσ₀ a₂]
        exact hZ_strict σ₀ (Fin.lt_def.mpr hab)
    let topC : Fin t ↪o BlueSub := OrderEmbedding.ofStrictMono
      (fun b ↦ ⟨p.2 b, htop_eq hσ₀ b ▸ hXs_blue σ₀ ⟨k + 1 - t + b.val, by omega⟩⟩)
      fun b₁ b₂ hbb ↦ by
        change p.2 b₁ < p.2 b₂; rw [← htop_eq hσ₀ b₁, ← htop_eq hσ₀ b₂]
        exact hZ_strict σ₀ (Fin.lt_def.mpr (by have := Fin.lt_def.mp hbb; dsimp; omega))
    let toBlueSub : {u : Finset (Fin (n + k)) // u ∈ A} ↪ BlueSub :=
      ⟨fun u ↦ ⟨u.1, hP_blue (hAP u.2)⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : BlueSub ↦ z.1) h)⟩
    obtain ⟨f⟩ : Nonempty (SpindlePoset r s t ↪o BlueSub) := by
      rw [SpindlePoset.nonempty_orderEmbedding_iff]
      refine ⟨botC, A.attach.map toBlueSub, topC, by simp [hA_card], ?_, ?_, ?_, ?_⟩
      · intro x hx y hy hne hle
        obtain ⟨u₁, -, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨u₂, -, rfl⟩ := Finset.mem_map.mp hy
        exact hA_anti u₁.2 u₂.2 (fun h ↦ hne (Subtype.ext h)) hle
      · intro a x hx; obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx; exact (hA_mid u.2).1 a
      · intro x hx b; obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx; exact (hA_mid u.2).2 b
      · intro a b; change p.1 a < p.2 b; rw [← hbot_eq hσ₀ a, ← htop_eq hσ₀ b]
        exact hZ_strict σ₀ (Fin.lt_def.mpr (by dsimp; omega))
    exact hasMonoPosetCopy_iff.mpr ⟨f.trans (OrderEmbedding.subtype _), fun x ↦ (f x).2⟩
  · obtain ⟨𝒞, h𝒞_card, h𝒞_mem, -, h𝒞_union⟩ :=
      Finset.exists_chain_partition_of_forall_antichain_le P (w := s - 1) fun B hBP hB_anti ↦ by
        by_contra hgt
        obtain ⟨A, hAB, hA_card⟩ := Finset.exists_subset_card_eq (by omega : s ≤ B.card)
        exact hanti ⟨A, hAB.trans hBP, hA_card, hB_anti.subset (Finset.coe_subset.mpr hAB)⟩
    have hcov (u : {σ // σ ∈ F₀}) (ℓ : Fin (k + 1)) : ∃ C ∈ 𝒞, Z u.1 ℓ ∈ C := by
      have hmemP : Z u.1 ℓ ∈ P :=
        Finset.mem_biUnion.mpr ⟨u.1, u.2, Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)⟩
      rwa [← h𝒞_union, Finset.mem_biUnion] at hmemP
    choose chainOf hchainOf_mem hchainOf_in using hcov
    have hcard_lt : Fintype.card (Fin (k + 1) → {C // C ∈ 𝒞}) < Fintype.card {σ // σ ∈ F₀} := by
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left h𝒞_card (k + 1)) hF₀_gt
    obtain ⟨u₁, u₂, hne, hvec⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun (u : {σ // σ ∈ F₀}) (ℓ : Fin (k + 1)) ↦ (⟨chainOf u ℓ, hchainOf_mem u ℓ⟩ : {C // C ∈ 𝒞}))
      hcard_lt
    have hpref_eq (ℓ : Fin (k + 1)) :
        prefixFinset (u₁.1.trans eY) ℓ = prefixFinset (u₂.1.trans eY) ℓ := by
      have hC_eq : chainOf u₁ ℓ = chainOf u₂ ℓ := congrArg Subtype.val (congrFun hvec ℓ)
      rcases ((h𝒞_mem _ (hchainOf_mem u₁ ℓ)).2.2).total
          (hchainOf_in u₁ ℓ) (hC_eq.symm ▸ hchainOf_in u₂ ℓ) with hle | hle
      · refine Finset.eq_of_subset_of_card_le ?_ (by simp)
        rw [← hZ_inter u₁.1 ℓ, ← hZ_inter u₂.1 ℓ]; exact Finset.inter_subset_inter_right hle
      · refine (Finset.eq_of_subset_of_card_le ?_ (by simp)).symm
        rw [← hZ_inter u₁.1 ℓ, ← hZ_inter u₂.1 ℓ]; exact Finset.inter_subset_inter_right hle
    have htrans_eq : u₁.1.trans eY = u₂.1.trans eY := prefixFinset_injective hpref_eq
    exact (hne (Subtype.ext (by ext j : 1; exact eY.injective (Equiv.congr_fun htrans_eq j)))).elim

end CombinatorialSpindle

/-! ### 2. Quantitative Factorial Threshold and Uniform Antitone Diamond Multiplier -/

section QuantitativeThresholdAndDiamondMultiplier

/-- Elementary lower bound $(k / e)^k < k!$ for every positive integer $1 \le k$. -/
theorem pow_div_exp_lt_factorial {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) / Real.exp 1) ^ k < (k.factorial : ℝ) := by
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hi']; exact Finset.mem_range.mpr (by omega)
  have hsum_le : ∑ i ∈ ({0, k} : Finset ℕ), (k : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
  rw [Finset.sum_pair (by omega : 0 ≠ k), pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hsum_le
  have hexp_pow : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    simpa only [mul_one] using Real.exp_nat_mul 1 k
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  rw [div_pow, div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ hfact_pos).mp
    (by linarith : (k : ℝ) ^ k / (k.factorial : ℝ) < Real.exp 1 ^ k)]
private lemma logb_two_nonneg_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Real.logb 2 (n : ℝ) :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
private lemma logb_two_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.logb 2 (n : ℝ) :=
  Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
/-- Lower bound `6 ≤ Real.logb 2 m` for `64 ≤ m`. -/
theorem six_le_logb_two_of_sixty_four_le {m : ℕ} (hm : 64 ≤ m) : 6 ≤ Real.logb 2 (m : ℝ) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  have hm' : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith [show (2 : ℝ) ^ (6 : ℝ) = 64 by norm_num]
private lemma nat_sq_succ_le_two_pow {q : ℕ} (hq : 6 ≤ q) : (q + 1) ^ 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih => change (q + 2) ^ 2 ≤ 2 ^ q * 2; nlinarith
private lemma sq_logb_two_le_self {m : ℕ} (hm : 64 ≤ m) : Real.logb 2 (m : ℝ) ^ 2 ≤ (m : ℝ) := by
  let q := Nat.log 2 m; have hq6 : 6 ≤ q := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) := logb_two_nonneg_of_one_le (by omega)
  have hlog_le : Real.logb 2 (m : ℝ) ≤ ((q + 1 : ℕ) : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
      (by rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) m).le)
  have hsq_real : ((q + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by
    exact_mod_cast (nat_sq_succ_le_two_pow hq6).trans (Nat.pow_log_le_self 2 (by omega))
  nlinarith
/-- Upper bound `Real.logb 2 (Real.exp 1) ≤ 2`. -/
theorem logb_two_exp_one_le_two : Real.logb 2 (Real.exp 1) ≤ 2 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hmul := mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul; norm_num at hmul ⊢; exact hmul
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)] at hquarter
  rw [Real.logb_le_iff_le_rpow (by norm_num) (Real.exp_pos 1)]; norm_num; linarith
/-- Auxiliary excess parameter $\delta(r, t, m) = \frac{4(r + t + 1)(\log_2 \log_2 m + r + t + 4)}
{\log_2 m}$ for spindle Ramsey upper bounds. -/
noncomputable def spindleDeltaAux (r t m : ℕ) : ℝ :=
  4 * ((r + t + 1 : ℕ) : ℝ) *
    (Real.logb 2 (Real.logb 2 (m : ℝ)) + ((r + t : ℕ) : ℝ) + 4) / Real.logb 2 (m : ℝ)
theorem spindleDeltaAux_def (r t m : ℕ) : spindleDeltaAux r t m =
    4 * ((r + t + 1 : ℕ) : ℝ) *
      (Real.logb 2 (Real.logb 2 (m : ℝ)) + ((r + t : ℕ) : ℝ) + 4) / Real.logb 2 (m : ℝ) := by rfl
/-- Auxiliary leading coefficient $c(r, s, t, m) = \frac{r + t + \delta(r, t, m)}
{1 - \log_2 s / \log_2 m}$ for spindle Ramsey upper bounds. -/
noncomputable def spindleCoeffAux (r s t m : ℕ) : ℝ :=
  (((r + t : ℕ) : ℝ) + spindleDeltaAux r t m) / (1 - Real.logb 2 (s : ℝ) / Real.logb 2 (m : ℝ))
theorem spindleCoeffAux_def (r s t m : ℕ) : spindleCoeffAux r s t m =
    (((r + t : ℕ) : ℝ) + spindleDeltaAux r t m) /
      (1 - Real.logb 2 (s : ℝ) / Real.logb 2 (m : ℝ)) := by rfl
/-- Quantitative factorial threshold and spindle Ramsey upper bound under explicit logarithmic
bounds on $r + t$, $s$, and $m$. -/
theorem posetRamsey₂_spindlePoset_le_add_ceil {r s t m : ℕ}
    (hrt : 1 ≤ r + t) (hs : 2 ≤ s) (hm : 64 ≤ m)
    (hε : Real.logb 2 (s : ℝ) / Real.logb 2 (m : ℝ) ≤ 1 / 2)
    (hsmall : 4 * (Real.logb 2 (Real.logb 2 (m : ℝ)) + ((r + t : ℕ) : ℝ) + 4) ≤
      Real.logb 2 (m : ℝ)) :
    let δ := 4 * ((r + t + 1 : ℕ) : ℝ) *
      (Real.logb 2 (Real.logb 2 (m : ℝ)) + ((r + t : ℕ) : ℝ) + 4) / Real.logb 2 (m : ℝ)
    let c := (((r + t : ℕ) : ℝ) + δ) / (1 - Real.logb 2 (s : ℝ) / Real.logb 2 (m : ℝ))
    let k := Nat.ceil (c * (m : ℝ) / Real.logb 2 (m : ℝ))
    r + t ≤ k ∧ 2 ^ ((r + t) * (m + k)) * (s - 1) ^ (k + 1) < k.factorial ∧
      posetRamsey₂ (SpindlePoset r s t) (Finset (Fin m)) ≤ m + k := by
  intro δ c k; let L : ℝ := Real.logb 2 (m : ℝ); let ε : ℝ := Real.logb 2 (s : ℝ) / L
  have hL6 : 6 ≤ L := six_le_logb_two_of_sixty_four_le hm; have hL_pos : 0 < L := (by linarith)
  have hL_le_div : L ≤ (m : ℝ) / L :=
    (le_div_iff₀ hL_pos).mpr (by nlinarith [sq_logb_two_le_self hm])
  have hlogL_pos : 0 < Real.logb 2 L := Real.logb_pos (by norm_num) (by linarith)
  have hε_nn : 0 ≤ ε := div_nonneg (logb_two_nonneg_of_one_le (by omega)) hL_pos.le
  have hε_half : ε ≤ 1 / 2 := hε; have h1ε_pos : 0 < 1 - ε := (by linarith)
  have hδ_pos : 0 < δ := (by dsimp only [δ]; positivity)
  have hδ_le : δ ≤ ((r + t + 1 : ℕ) : ℝ) := by
    dsimp only [δ]; rw [div_le_iff₀ hL_pos]; nlinarith [hsmall]
  have hrt_real : (1 : ℝ) ≤ ((r + t : ℕ) : ℝ) := (by exact_mod_cast hrt)
  have hrt_le_c : ((r + t : ℕ) : ℝ) ≤ c := by
    dsimp only [c]; rw [le_div_iff₀ h1ε_pos]; nlinarith [hε_nn, hδ_pos]
  have hc_pos : 0 < c := (by linarith)
  have hc_upper : c ≤ 4 * ((r + t + 1 : ℕ) : ℝ) := by
    dsimp only [c]; rw [div_le_iff₀ h1ε_pos]
    have hcast : ((r + t + 1 : ℕ) : ℝ) = ((r + t : ℕ) : ℝ) + 1 := by push_cast; ring
    nlinarith [hε_half, hδ_le, hcast]
  let x : ℝ := c * (m : ℝ) / L
  have hrt_le_x : ((r + t : ℕ) : ℝ) ≤ x := by
    rw [show x = c * ((m : ℝ) / L) from mul_div_assoc c (m : ℝ) L]; nlinarith [hrt_le_c, hL_le_div,
      hc_pos]
  have hx_le_k : x ≤ (k : ℝ) := Nat.le_ceil x
  have hrt_le_k : r + t ≤ k := (by exact_mod_cast hrt_le_x.trans hx_le_k)
  have hk1 : 1 ≤ k := hrt.trans hrt_le_k; have hk_pos : (0 : ℝ) < k := (by positivity)
  have hlogk : L - Real.logb 2 L ≤ Real.logb 2 (k : ℝ) := by
    have hlogc_nn : 0 ≤ Real.logb 2 c := Real.logb_nonneg (by norm_num) (hrt_real.trans hrt_le_c)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hdiv : Real.logb 2 x = Real.logb 2 c + Real.logb 2 (m : ℝ) - Real.logb 2 L := by
      dsimp only [x]; rw [Real.logb_div (mul_ne_zero hc_pos.ne' hm_pos.ne') hL_pos.ne',
        Real.logb_mul hc_pos.ne' hm_pos.ne']
    exact (by linarith : L - Real.logb 2 L ≤ Real.logb 2 x).trans
      (Real.logb_le_logb_of_le (by norm_num) (by linarith) hx_le_k)
  have hexp_le : Real.logb 2 (Real.exp 1) ≤ 2 := logb_two_exp_one_le_two
  let M_coeff : ℝ := (1 - ε) * L - (Real.logb 2 L + ((r + t : ℕ) : ℝ) + Real.logb 2 (Real.exp 1))
  have hM_nn : 0 ≤ M_coeff := by
    have h2 : L / 2 ≤ (1 - ε) * L := by nlinarith [hε_half, hL_pos]
    dsimp only [M_coeff]; change 4 * (Real.logb 2 L + ((r + t : ℕ) : ℝ) + 4) ≤ L at hsmall; linarith
  have hprod_le : x * M_coeff ≤
      (k : ℝ) * (Real.logb 2 (k : ℝ) - ε * L - ((r + t : ℕ) : ℝ) - Real.logb 2 (Real.exp 1)) :=
    (mul_le_mul_of_nonneg_right hx_le_k hM_nn).trans
      (mul_le_mul_of_nonneg_left (by dsimp only [M_coeff]; linarith) hk_pos.le)
  have hxM_expand : x * M_coeff = ((r + t : ℕ) : ℝ) * (m : ℝ) + δ * (m : ℝ) -
      (c * ((m : ℝ) / L)) * (Real.logb 2 L + ((r + t : ℕ) : ℝ) + Real.logb 2 (Real.exp 1)) := by
    have h1 : x * M_coeff = (c * (1 - ε)) * (m : ℝ) -
        (c * ((m : ℝ) / L)) * (Real.logb 2 L + ((r + t : ℕ) : ℝ) + Real.logb 2 (Real.exp 1)) := by
      dsimp only [x, M_coeff]; field_simp [hL_pos.ne']
    rw [h1, div_mul_cancel₀ _ h1ε_pos.ne']; ring
  have hterm1 : (c * ((m : ℝ) / L)) *
      (Real.logb 2 L + ((r + t : ℕ) : ℝ) + Real.logb 2 (Real.exp 1)) ≤
      4 * ((r + t + 1 : ℕ) : ℝ) * ((m : ℝ) / L) * (Real.logb 2 L + ((r + t : ℕ) : ℝ) + 2) := by
    have hnn : 0 ≤ Real.logb 2 L + ((r + t : ℕ) : ℝ) + Real.logb 2 (Real.exp 1) := by
      have := Real.logb_nonneg (b := 2) (by norm_num) (Real.one_le_exp zero_le_one); positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc_upper (by positivity))
      (by linarith) hnn (by positivity)
  have hδm_eq : δ * (m : ℝ) =
      4 * ((r + t + 1 : ℕ) : ℝ) * ((m : ℝ) / L) * (Real.logb 2 L + ((r + t : ℕ) : ℝ) + 2) +
        8 * ((r + t + 1 : ℕ) : ℝ) * ((m : ℝ) / L) := by
    dsimp only [δ, L]; field_simp [hL_pos.ne']; ring
  have hεL_le : ε * L ≤ 8 * ((r + t + 1 : ℕ) : ℝ) * ((m : ℝ) / L) := by
    have hrt1 : (1 : ℝ) ≤ ((r + t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + t + 1)
    exact ((mul_le_mul_of_nonneg_right hε_half hL_pos.le).trans
      (mul_le_mul_of_nonneg_left hL_le_div (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hexp_ineq : ((r + t : ℕ) : ℝ) * ((m : ℝ) + (k : ℝ)) + ((k : ℝ) + 1) * Real.logb 2 (s : ℝ) ≤
      (k : ℝ) * (Real.logb 2 (k : ℝ) - Real.logb 2 (Real.exp 1)) := by
    have hεL_eq : ε * L = Real.logb 2 (s : ℝ) := div_mul_cancel₀ _ hL_pos.ne'
    linarith [hprod_le, hxM_expand, hterm1, hδm_eq, hεL_le, hεL_eq,
      show (k : ℝ) * (ε * L) = (k : ℝ) * Real.logb 2 (s : ℝ) by rw [hεL_eq]]
  have hrpow_le := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp_ineq
  have hlhs_eq : (2 : ℝ) ^ (((r + t : ℕ) : ℝ) * ((m : ℝ) + (k : ℝ)) +
      ((k : ℝ) + 1) * Real.logb 2 (s : ℝ)) =
      (2 : ℝ) ^ ((r + t) * (m + k)) * (s : ℝ) ^ (k + 1) := by
    rw [Real.rpow_add (by norm_num)]; congr 1
    · rw [← show (((r + t) * (m + k) : ℕ) : ℝ) = ((r + t : ℕ) : ℝ) * ((m : ℝ) + (k : ℝ)) by
        push_cast; ring, Real.rpow_natCast]
    · rw [← show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        Real.rpow_natCast]
  have hrhs_eq : (2 : ℝ) ^ ((k : ℝ) * (Real.logb 2 (k : ℝ) - Real.logb 2 (Real.exp 1))) =
      ((k : ℝ) / Real.exp 1) ^ k := by
    rw [← Real.logb_div hk_pos.ne' (Real.exp_pos 1).ne', mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (div_pos hk_pos (Real.exp_pos 1)),
        Real.rpow_natCast]
  rw [hlhs_eq, hrhs_eq] at hrpow_le
  have hs_sub_le : ((s - 1 : ℕ) : ℝ) ^ (k + 1) ≤ (s : ℝ) ^ (k + 1) := by
    gcongr; exact_mod_cast Nat.sub_le s 1
  have hfact : 2 ^ ((r + t) * (m + k)) * (s - 1) ^ (k + 1) < k.factorial := by
    exact_mod_cast show ((2 ^ ((r + t) * (m + k)) * (s - 1) ^ (k + 1) : ℕ) : ℝ) <
        (k.factorial : ℝ) from by
      push_cast; exact ((mul_le_mul_of_nonneg_left hs_sub_le (by positivity)).trans
        hrpow_le).trans_lt (pow_div_exp_lt_factorial hk1)
  exact ⟨hrt_le_k, hfact, posetRamsey₂_spindlePoset_le_add_of_lt_factorial hs hrt_le_k hfact⟩
/-- Real-valued spindle Ramsey upper bound in terms of `spindleCoeffAux`. -/
theorem posetRamsey₂_spindlePoset_le_coeffAux_add_one {r s t m : ℕ}
    (hrt : 1 ≤ r + t) (hs : 1 ≤ s) (hm : 64 ≤ m)
    (hε : Real.logb 2 (s : ℝ) / Real.logb 2 (m : ℝ) ≤ 1 / 2)
    (hsmall : 4 * (Real.logb 2 (Real.logb 2 (m : ℝ)) + ((r + t : ℕ) : ℝ) + 4) ≤
      Real.logb 2 (m : ℝ)) :
    (posetRamsey₂ (SpindlePoset r s t) (Finset (Fin m)) : ℝ) ≤
      (m : ℝ) + spindleCoeffAux r s t m * (m : ℝ) / Real.logb 2 (m : ℝ) + 1 := by
  have hL6 := six_le_logb_two_of_sixty_four_le hm; have hL_pos : 0 < Real.logb 2 (m : ℝ) :=
    (by linarith)
  have hδ_nn : 0 ≤ spindleDeltaAux r t m := by
    have : 0 < Real.logb 2 (Real.logb 2 (m : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
    rw [spindleDeltaAux_def]; positivity
  have h1η_pos : 0 < 1 - Real.logb 2 (s : ℝ) / Real.logb 2 (m : ℝ) := (by linarith)
  have hc_ge_M : ((r + t : ℕ) : ℝ) ≤ spindleCoeffAux r s t m := by
    have := div_nonneg (logb_two_nonneg_of_one_le hs) hL_pos.le
    rw [spindleCoeffAux_def, le_div_iff₀ h1η_pos]; nlinarith
  rcases eq_or_lt_of_le hs with rfl | hs2
  · rw [posetRamsey₂_spindlePoset_one, mul_div_assoc]
    have hone_le_div : 1 ≤ (m : ℝ) / Real.logb 2 (m : ℝ) :=
      (le_div_iff₀ hL_pos).mpr (by nlinarith [sq_logb_two_le_self hm])
    have hprod : ((r + t : ℕ) : ℝ) ≤ spindleCoeffAux r 1 t m * ((m : ℝ) / Real.logb 2 (m : ℝ)) :=
      (by nlinarith)
    push_cast at hprod ⊢; linarith
  · have hbound : posetRamsey₂ (SpindlePoset r s t) (Finset (Fin m)) ≤
        m + Nat.ceil (spindleCoeffAux r s t m * (m : ℝ) / Real.logb 2 (m : ℝ)) :=
      (posetRamsey₂_spindlePoset_le_add_ceil hrt hs2 hm hε hsmall).2.2
    have hx_nn : 0 ≤ spindleCoeffAux r s t m * (m : ℝ) / Real.logb 2 (m : ℝ) := by
      have : 0 ≤ spindleCoeffAux r s t m := (by linarith); positivity
    have hcast := (Nat.cast_le (α := ℝ).mpr hbound).trans_eq (Nat.cast_add _ _)
    linarith [(Nat.ceil_lt_add_one hx_nn).le]
/-- Excess parameter $\delta_{\mathrm{diam}}(m) = \frac{12 (\log_2 \log_2 m + 6)}{\log_2 m}$ for
the $s$-diamond poset $D_T \simeq_o S_{1, T, 1}$. -/
noncomputable def diamondRamseyDelta (m : ℕ) : ℝ :=
  12 * (Real.logb 2 (Real.logb 2 (m : ℝ)) + 6) / Real.logb 2 (m : ℝ)
theorem diamondRamseyDelta_def (m : ℕ) : diamondRamseyDelta m =
    12 * (Real.logb 2 (Real.logb 2 (m : ℝ)) + 6) / Real.logb 2 (m : ℝ) := by rfl
/-- Leading coefficient $c_{\mathrm{diam}}(T, m) = \frac{2 + \delta_{\mathrm{diam}}(m)}{1 -
\log_2 T / \log_2 m}$ for $R(D_T, Q_m)$. -/
noncomputable def diamondRamseyCoeff (T m : ℕ) : ℝ :=
  (2 + diamondRamseyDelta m) / (1 - Real.logb 2 (T : ℝ) / Real.logb 2 (m : ℝ))
theorem diamondRamseyCoeff_def (T m : ℕ) : diamondRamseyCoeff T m =
    (2 + diamondRamseyDelta m) / (1 - Real.logb 2 (T : ℝ) / Real.logb 2 (m : ℝ)) := by rfl
/-- Uniform multiplicative factor
$f_{\mathrm{diam}}(T, m) = 1 + \frac{c_{\mathrm{diam}}(T, m)}{\log_2 m} + \frac{1}{m}$ satisfying
$R(D_T, Q_m) \le f_{\mathrm{diam}}(T, m) \cdot m$. -/
noncomputable def diamondRamseyMul (T m : ℕ) : ℝ :=
  1 + diamondRamseyCoeff T m / Real.logb 2 (m : ℝ) + 1 / (m : ℝ)
theorem diamondRamseyMul_def (T m : ℕ) : diamondRamseyMul T m =
    1 + diamondRamseyCoeff T m / Real.logb 2 (m : ℝ) + 1 / (m : ℝ) := by rfl
/-- Quantitative diamond Ramsey upper bound: for $1 \le T$, $64 \le m$,
$\log_2 T / \log_2 m \le 1 / 2$, and $\delta_{\mathrm{diam}}(m) \le 3$, one has
$R(D_T, Q_m) \le \mathrm{diamondRamseyMul}(T, m) \cdot m$. -/
theorem posetRamsey₂_diamondPoset_le_diamondRamseyMul {T m : ℕ} (hT : 1 ≤ T) (hm : 64 ≤ m)
    (hε : Real.logb 2 (T : ℝ) / Real.logb 2 (m : ℝ) ≤ 1 / 2) (hδ : diamondRamseyDelta m ≤ 3) :
    (posetRamsey₂ (DiamondPoset T) (Finset (Fin m)) : ℝ) ≤ diamondRamseyMul T m * (m : ℝ) := by
  have hL_pos := logb_two_pos_of_two_le (by omega : 2 ≤ m); have hm_pos : (0 : ℝ) < m :=
    (by positivity)
  have hsmall :
      4 * (Real.logb 2 (Real.logb 2 (m : ℝ)) + ((1 + 1 : ℕ) : ℝ) + 4) ≤ Real.logb 2 (m : ℝ) := by
    rw [diamondRamseyDelta_def, div_le_iff₀ hL_pos] at hδ; push_cast; linarith
  rw [← posetRamsey₂_congr (SpindlePoset.orderIsoDiamondPoset T) (OrderIso.refl _)]
  refine (posetRamsey₂_spindlePoset_le_coeffAux_add_one (by omega) hT hm hε hsmall).trans_eq ?_
  have hcoeff : spindleCoeffAux 1 T 1 m = diamondRamseyCoeff T m := by
    rw [spindleCoeffAux_def, spindleDeltaAux_def, diamondRamseyCoeff_def, diamondRamseyDelta_def]
    push_cast; ring
  rw [hcoeff, diamondRamseyMul_def]; field_simp [hm_pos.ne', hL_pos.ne']
private lemma logb_add_six_div_antitone {u₁ u₂ : ℝ} (hu₁ : 1 ≤ u₁) (h12 : u₁ ≤ u₂) :
    (Real.logb 2 u₂ + 6) / u₂ ≤ (Real.logb 2 u₁ + 6) / u₁ := by
  have hu₁_pos : 0 < u₁ := (by linarith); have hu₂_pos : 0 < u₂ := (by linarith)
  have hlogu₁_nn : 0 ≤ Real.logb 2 u₁ := Real.logb_nonneg (by norm_num) hu₁
  have hsub_nn : 0 ≤ u₂ / u₁ - 1 := sub_nonneg.mpr ((one_le_div hu₁_pos).mpr h12)
  have hinv_log2 : 1 / Real.log 2 ≤ 2 := by
    have h := logb_two_exp_one_le_two; rwa [Real.logb, Real.log_exp] at h
  have hdiff : Real.logb 2 u₂ - Real.logb 2 u₁ ≤ (Real.logb 2 u₁ + 6) * (u₂ / u₁ - 1) :=
    calc
      Real.logb 2 u₂ - Real.logb 2 u₁ = (1 / Real.log 2) * Real.log (u₂ / u₁) := by
        rw [← Real.logb_div hu₂_pos.ne' hu₁_pos.ne', Real.logb, one_div_mul_eq_div]
      _ ≤ (1 / Real.log 2) * (u₂ / u₁ - 1) := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu₂_pos hu₁_pos))
          (by positivity)
      _ ≤ (Real.logb 2 u₁ + 6) * (u₂ / u₁ - 1) := mul_le_mul_of_nonneg_right (by linarith) hsub_nn
  rw [div_le_div_iff₀ hu₂_pos hu₁_pos]
  have hmul := mul_le_mul_of_nonneg_right hdiff hu₁_pos.le
  have hcancel : (u₂ / u₁ - 1) * u₁ = u₂ - u₁ := by field_simp [hu₁_pos.ne']
  nlinarith
/-- Antitonicity of `diamondRamseyDelta` on `Set.Ici 2`. -/
theorem diamondRamseyDelta_antitone {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm : m₁ ≤ m₂) :
    diamondRamseyDelta m₂ ≤ diamondRamseyDelta m₁ := by
  have hu₁ : 1 ≤ Real.logb 2 (m₁ : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num; exact_mod_cast hm₁
  have hu12 : Real.logb 2 (m₁ : ℝ) ≤ Real.logb 2 (m₂ : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hm)
  rw [diamondRamseyDelta_def, diamondRamseyDelta_def, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (logb_add_six_div_antitone hu₁ hu12) (by norm_num)
/-- Antitonicity of `diamondRamseyMul T` above $n$ whenever $1 \le T$, $64 \le n$, and
$\log_2 T / \log_2 n \le 1 / 2$. -/
theorem diamondRamseyMul_antitone {T n : ℕ} (hT : 1 ≤ T) (hn : 64 ≤ n)
    (hlog : Real.logb 2 (T : ℝ) / Real.logb 2 (n : ℝ) ≤ 1 / 2) :
    ∀ ⦃m₁ m₂ : ℕ⦄, n ≤ m₁ → m₁ ≤ m₂ → diamondRamseyMul T m₂ ≤ diamondRamseyMul T m₁ := by
  intro m₁ m₂ hnm₁ hm₁₂; have hm₁64 : 64 ≤ m₁ := hn.trans hnm₁
  let u₀ := Real.logb 2 (n : ℝ); let u₁ := Real.logb 2 (m₁ : ℝ); let u₂ := Real.logb 2 (m₂ : ℝ)
  have hu₀6 : 6 ≤ u₀ := six_le_logb_two_of_sixty_four_le hn
  have hu₀₁ : u₀ ≤ u₁ :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hnm₁)
  have hu₁₂ : u₁ ≤ u₂ :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hm₁₂)
  have hu₀_pos : 0 < u₀ := (by linarith); have hu₁_pos : 0 < u₁ := (by linarith)
  have hq₂₁ := div_le_div_of_nonneg_left (logb_two_nonneg_of_one_le hT) hu₁_pos hu₁₂
  have hq₁₀ := div_le_div_of_nonneg_left (logb_two_nonneg_of_one_le hT) hu₀_pos hu₀₁
  have hδ₂_nn : 0 ≤ diamondRamseyDelta m₂ := by
    rw [diamondRamseyDelta_def]
    have : 0 < Real.logb 2 (m₂ : ℝ) := by change 0 < u₂; linarith
    have : 0 < Real.logb 2 (Real.logb 2 (m₂ : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
    positivity
  have hδ₂₁ := diamondRamseyDelta_antitone (by omega) hm₁₂
  have hcoeff₂_nn : 0 ≤ diamondRamseyCoeff T m₂ := by
    rw [diamondRamseyCoeff_def]
    have : 0 < 1 - Real.logb 2 (T : ℝ) / Real.logb 2 (m₂ : ℝ) := by
      change 0 < 1 - Real.logb 2 (T : ℝ) / u₂; linarith
    positivity
  have hcoeff₂₁ : diamondRamseyCoeff T m₂ ≤ diamondRamseyCoeff T m₁ := by
    rw [diamondRamseyCoeff_def, diamondRamseyCoeff_def]
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  rw [diamondRamseyMul_def, diamondRamseyMul_def]
  exact add_le_add (add_le_add_right (div_le_div₀ (hcoeff₂_nn.trans hcoeff₂₁) hcoeff₂₁ hu₁_pos
    hu₁₂) 1) (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm₁₂))
private lemma tendsto_zero_add {f g : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ f n + g n) Filter.atTop (nhds 0) := by simpa using hf.add hg
private lemma tendsto_zero_mul {f g : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ f n * g n) Filter.atTop (nhds 0) := by simpa using hf.mul hg
private lemma tendsto_const_mul_zero (c : ℝ) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ c * f n) Filter.atTop (nhds 0) := by simpa using hf.const_mul c
/-- Divergence of `Real.logb 2 n` to `atTop`. -/
theorem tendsto_logb_two_nat_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
/-- Decay of `(log₂ n)^p / n` to `0`. -/
theorem tendsto_pow_logb_div_nat_zero (p : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) ^ p / (n : ℝ)) Filter.atTop (nhds 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 p
    one_ne_zero).comp tendsto_natCast_atTop_atTop
/-- Decay of `log₂(log₂ m) / log₂ m` to `0`. -/
theorem tendsto_logb_logb_div_logb_zero :
    Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 (Real.logb 2 (m : ℝ)) / Real.logb 2 (m : ℝ))
      Filter.atTop (nhds 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1
    one_ne_zero).comp tendsto_logb_two_nat_atTop
/-- The diamond excess parameter $\delta_{\mathrm{diam}}(m)$ tends to $0$ as $m \to \infty$. -/
theorem tendsto_diamondRamseyDelta_zero :
    Filter.Tendsto diamondRamseyDelta Filter.atTop (nhds 0) :=
  (tendsto_const_mul_zero 12 (tendsto_zero_add tendsto_logb_logb_div_logb_zero
    ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop tendsto_logb_two_nat_atTop))).congr
    fun m ↦ by rw [diamondRamseyDelta_def]; ring
/-- Whenever $\log_2(T_n) = o(\log_2 n)$, the normalized diamond multiplier excess
$(\mathrm{diamondRamseyMul}(T_n, n) - 1) \log_2 n - 2$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_diamondRamseyMul_excess {T : ℕ → ℕ}
    (hT : (fun n : ℕ ↦ Real.logb 2 (T n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ))) :
    Filter.Tendsto (fun n : ℕ ↦ (diamondRamseyMul (T n) n - 1) * Real.logb 2 (n : ℝ) - 2)
      Filter.atTop (nhds 0) := by
  have hnum : Filter.Tendsto (fun n : ℕ ↦ 2 + diamondRamseyDelta n) Filter.atTop (nhds 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_diamondRamseyDelta_zero
  have hden : Filter.Tendsto (fun n ↦ 1 - Real.logb 2 (T n : ℝ) / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hT.tendsto_div_nhds_zero
  have hcoeff := (div_one (2 : ℝ) ▸ hnum.div hden one_ne_zero).congr
    fun n ↦ (diamondRamseyCoeff_def _ _).symm
  have hsub : Filter.Tendsto (fun n ↦ diamondRamseyCoeff (T n) n - 2) Filter.atTop (nhds 0) := by
    simpa using hcoeff.sub (tendsto_const_nhds (x := (2 : ℝ)))
  refine (tendsto_zero_add hsub (by simpa using tendsto_pow_logb_div_nat_zero 1)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [diamondRamseyMul_def]; field_simp [(logb_two_pos_of_two_le hn).ne']; ring

end QuantitativeThresholdAndDiamondMultiplier

end Papers.arxiv_2204_03010
