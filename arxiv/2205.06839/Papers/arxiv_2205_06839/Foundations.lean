module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "On Weighted Greedy-type
   Bases", arXiv:2205.06839 (v3), https://arxiv.org/abs/2205.06839. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06839.Defs
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Truncation Operators, Abel Coefficient Bounds, and `c₀`-Equivalence Criteria

Shared Banach-space and Schauder-basis foundations used across Sections 2–7 of
`arXiv:2205.06839v3`, proved directly under standard Lean axioms.

## Main declarations

- Truncation operator `T_α`: `truncScalar`, `levelGreedySet`, `truncOp`, `coord_truncOp`,
  `norm_truncOp_le` (Theorem 7.1 / `\label{bto}`), and
  `min_coord_mul_signedIndicator_le` (Lemma 7.2 / `\label{e16}`).
- Abel summation & extreme-point bounds: `norm_sum_le_sup_signedIndicator` and
  `norm_signedIndicator_le_eight_mul_quasiGreedy`.
- `c₀`-equivalence criteria & greedy transfer: `isEquivalentToC0_of_bounded_signedIndicator`,
  `c0Basis_isGreedyWith_one`, `IsEquivalentToC0.isGreedy`.

## Source correspondence

Corresponds to `main.tex`:
- Appendix Theorem 7.1 (`\label{bto}`, lines 688–696): `truncScalar`, `levelGreedySet`, `truncOp`,
  `norm_truncOp_le`.
- Appendix Lemma 7.2 (`\label{e16}`, lines 716–720): `min_coord_mul_signedIndicator_le`.
- Section 3 (`\label{m0}`, lines 350–376): `isEquivalentToC0_of_bounded_signedIndicator`,
  `c0Basis_isGreedyWith_one`, `IsEquivalentToC0.isGreedy`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Papers.arxiv_2205_06839

/-! ### Section 1: Truncation operator `T_α`, Theorem 7.1 (`bto`), and Lemma 7.2 (`e16`) -/

section Truncation

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Scalar truncation `T_α(c)` at level `α > 0`. -/
def truncScalar (α : ℝ) (c : 𝕜) : 𝕜 :=
  if α < ‖c‖ then ((α : ℝ) : 𝕜) * scalarSign c else c

theorem truncScalar_def (α : ℝ) (c : 𝕜) :
    truncScalar α c = if α < ‖c‖ then ((α : ℝ) : 𝕜) * scalarSign c else c := (rfl)

@[simp, grind =]
theorem truncScalar_zero (α : ℝ) (hα : 0 ≤ α) : truncScalar α (0 : 𝕜) = 0 := by
  simp [truncScalar_def, not_lt.mpr hα]

theorem truncScalar_of_norm_le {α : ℝ} {c : 𝕜} (hc : ‖c‖ ≤ α) :
    truncScalar α c = c := by
  simp [truncScalar_def, not_lt.mpr hc]

theorem truncScalar_of_lt_norm {α : ℝ} {c : 𝕜} (hc : α < ‖c‖) :
    truncScalar α c = ((α : ℝ) : 𝕜) * scalarSign c := by
  simp [truncScalar_def, hc]

theorem norm_truncScalar_le {α : ℝ} (hα : 0 ≤ α) (c : 𝕜) :
    ‖truncScalar α c‖ ≤ α := by
  rw [truncScalar_def]
  split_ifs with h
  · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hα, norm_scalarSign, mul_one]
  · exact le_of_not_gt h

theorem norm_sub_truncScalar_le {α : ℝ} (hα : 0 ≤ α) (c : 𝕜) :
    ‖c - truncScalar α c‖ ≤ ‖c‖ := by
  rw [truncScalar_def]
  split_ifs with h
  · have hdecomp : c - ((α : ℝ) : 𝕜) * scalarSign c =
        (((‖c‖ - α : ℝ) : 𝕜)) * scalarSign c := by
      rw [RCLike.ofReal_sub, sub_mul, mul_comm ((‖c‖ : ℝ) : 𝕜), scalarSign_mul_norm]
    rw [hdecomp, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.mpr h.le),
      norm_scalarSign, mul_one]
    linarith
  · simp

theorem norm_sub_truncScalar_le_two_mul {α : ℝ} (hα : 0 ≤ α) {c d : 𝕜}
    (hc : ‖c‖ ≤ α) (_hd : ‖d‖ ≤ α) :
    ‖c - truncScalar α d‖ ≤ 2 * α := by
  calc ‖c - truncScalar α d‖ ≤ ‖c‖ + ‖truncScalar α d‖ := norm_sub_le _ _
    _ ≤ α + α := add_le_add hc (norm_truncScalar_le hα d)
    _ = 2 * α := by ring

private lemma exists_coord_norm_lt (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (x : X) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, ∀ n ≥ N, ‖b.coord n x‖ < α := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hlim : Tendsto (fun n ↦ ‖b.coord n x‖) atTop (𝓝 0) := by
    have h0 := ((toMarkushevich b hb).tendsto_coord_zero hX x).norm
    simpa only [toMarkushevich_coord, norm_zero] using h0
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim α hα
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1

/-- Finite upper-level greedy set `Γ_α(x) = {n : ℕ | α < ‖b.coord n x‖}` for `α > 0`. -/
def levelGreedySet (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    (α : ℝ) (hα : 0 < α) (x : X) : Finset ℕ :=
  let N := Classical.choose (exists_coord_norm_lt b hb x hα)
  (Finset.range N).filter (fun n ↦ α < ‖b.coord n x‖)

@[simp, grind =]
theorem mem_levelGreedySet_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {α : ℝ} (hα : 0 < α) (x : X) (n : ℕ) :
    n ∈ levelGreedySet b hb α hα x ↔ α < ‖b.coord n x‖ := by
  dsimp only [levelGreedySet]
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hge
  have hlt := Classical.choose_spec (exists_coord_norm_lt b hb x hα) n (not_lt.mp hge)
  linarith

theorem isGreedySet_levelGreedySet (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {α : ℝ} (hα : 0 < α) (x : X) :
    IsGreedySet b x (levelGreedySet b hb α hα x).card (levelGreedySet b hb α hα x) := by
  rw [isGreedySet_iff]
  refine ⟨rfl, fun n hn k hk ↦ ?_⟩
  rw [mem_levelGreedySet_iff] at hn hk
  exact (le_of_not_gt hk).trans hn.le

/-- Truncation operator `T_α(x) = α • 1_{ε Γ_α(x)} + (x - P_{Γ_α(x)}(x))` for `α > 0`. -/
def truncOp (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    (α : ℝ) (hα : 0 < α) (x : X) : X :=
  let Γ := levelGreedySet b hb α hα x
  ((α : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) Γ +
    (x - finsetProj b Γ x)

theorem truncOp_def (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    (α : ℝ) (hα : 0 < α) (x : X) :
    truncOp b hb α hα x =
      let Γ := levelGreedySet b hb α hα x
      ((α : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) Γ +
        (x - finsetProj b Γ x) := (rfl)

@[simp, grind =]
theorem coord_truncOp (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {α : ℝ} (hα : 0 < α) (x : X) (n : ℕ) :
    b.coord n (truncOp b hb α hα x) = truncScalar α (b.coord n x) := by
  classical
  rw [truncOp_def, truncScalar_def]
  simp only [map_add, map_sub, map_smul, signedIndicatorVec_def, finsetProj_apply, smul_eq_mul]
  have h1 : b.coord n (∑ i ∈ levelGreedySet b hb α hα x, scalarSign (b.coord i x) • b i) =
      if α < ‖b.coord n x‖ then scalarSign (b.coord n x) else 0 := by
    rw [map_sum]
    simp [map_smul, b.ortho, Pi.single_apply, mem_levelGreedySet_iff]
  have h2 : b.coord n (∑ i ∈ levelGreedySet b hb α hα x, b.coord i x • b i) =
      if α < ‖b.coord n x‖ then b.coord n x else 0 := by
    rw [map_sum]
    simp [map_smul, b.ortho, Pi.single_apply, mem_levelGreedySet_iff]
  rw [h1, h2]
  split_ifs with h <;> ring

theorem truncOp_eq_sum_of_supp_subset (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {α : ℝ} (hα : 0 < α) {x : X} {F : Finset ℕ}
    (hsupp : supp b x ⊆ (F : Set ℕ)) :
    truncOp b hb α hα x = ∑ n ∈ F, truncScalar α (b.coord n x) • b n := by
  classical
  have hxF : finsetProj b F x = x := (supp_subset_iff_eq_finsetProj b x F).mp hsupp
  have hΓsub : levelGreedySet b hb α hα x ⊆ F := by
    intro n hn
    rw [mem_levelGreedySet_iff] at hn
    have hne : b.coord n x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      linarith
    exact Finset.mem_coe.mp (hsupp ((mem_supp b).mpr hne))
  rw [truncOp_def]
  dsimp only
  have hdiff : x - finsetProj b (levelGreedySet b hb α hα x) x =
      ∑ n ∈ F \ levelGreedySet b hb α hα x, b.coord n x • b n := by
    conv_lhs => arg 1; rw [← hxF]
    simp only [finsetProj_apply, ← Finset.sum_sdiff hΓsub, add_sub_cancel_right]
  rw [hdiff, signedIndicatorVec_def, Finset.smul_sum, ← Finset.sum_sdiff hΓsub, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnΓ : ¬ (α < ‖b.coord n x‖) := by
      rw [← mem_levelGreedySet_iff b hb hα x n]
      exact (Finset.mem_sdiff.mp hn).2
    rw [truncScalar_of_norm_le (le_of_not_gt hnΓ)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnΓ : α < ‖b.coord n x‖ := (mem_levelGreedySet_iff b hb hα x n).mp hn
    rw [truncScalar_of_lt_norm hnΓ, mul_smul]

/-- **Theorem 7.1** (`\label{bto}`, `[BBG, Lemma 2.5]`): if `b` is `C_ℓ`-suppression quasi-greedy,
then `‖T_α(x)‖ ≤ C_ℓ * ‖x‖` for every `α > 0` and `x : X`. -/
theorem norm_truncOp_le (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {C_ℓ : ℝ} (hq : IsSuppressionQuasiGreedyWith b C_ℓ) {α : ℝ} (hα : 0 < α) (x : X) :
    ‖truncOp b hb α hα x‖ ≤ C_ℓ * ‖x‖ := by
  classical
  let Γ := levelGreedySet b hb α hα x
  let m := Γ.card
  let fFin : Fin m → ℝ := fun j ↦ -‖b.coord (Γ.equivFin.symm j).1 x‖
  let e : Fin m ≃ Γ := (Tuple.sort fFin).trans Γ.equivFin.symm
  have he_anti : ∀ {j₁ j₂ : Fin m}, j₁ ≤ j₂ → ‖b.coord (e j₂).1 x‖ ≤ ‖b.coord (e j₁).1 x‖ :=
    fun hle ↦ neg_le_neg_iff.mp (Tuple.monotone_sort fFin hle)
  let idx : ℕ → ℕ := fun j ↦ if hj : j < m then (e ⟨j, hj⟩).1 else 0
  have hidx_eq : ∀ {j : ℕ} (hj : j < m), idx j = (e ⟨j, hj⟩).1 := fun hj ↦ by
    simp only [idx, dite_eq_left hj]
  have hidx_mem : ∀ {j : ℕ} (hj : j < m), idx j ∈ Γ := fun {j} hj ↦ by
    rw [hidx_eq hj]; exact (e ⟨j, hj⟩).2
  have hidx_inj : ∀ {j₁ j₂ : ℕ} (h₁ : j₁ < m) (h₂ : j₂ < m), idx j₁ = idx j₂ → j₁ = j₂ := by
    intro j₁ j₂ h₁ h₂ heq
    rw [hidx_eq h₁, hidx_eq h₂] at heq
    exact Fin.ext_iff.mp (e.injective (Subtype.ext heq))
  have hidx_anti : ∀ {j₁ j₂ : ℕ} (h₁ : j₁ < m) (h₂ : j₂ < m), j₁ ≤ j₂ →
      ‖b.coord (idx j₂) x‖ ≤ ‖b.coord (idx j₁) x‖ := by
    intro j₁ j₂ h₁ h₂ hle
    rw [hidx_eq h₁, hidx_eq h₂]
    exact he_anti (Fin.mk_le_mk.mpr hle)
  let G : ℕ → Finset ℕ := fun k ↦ (Finset.range k).image idx
  have hG_sub : ∀ {k : ℕ}, k ≤ m → G k ⊆ Γ := by
    intro k hk n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact hidx_mem (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
  have hG_greedy : ∀ {k : ℕ}, k ≤ m → IsGreedySet b x (G k).card (G k) := by
    intro k hk
    rw [isGreedySet_iff]
    refine ⟨rfl, fun n hn r hr ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hjm : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    by_cases hrΓ : r ∈ Γ
    · obtain ⟨t, ht⟩ := e.surjective ⟨r, hrΓ⟩
      have hrt_eq : idx t.1 = r := by
        rw [hidx_eq t.2]; exact congrArg Subtype.val ht
      have hkt : k ≤ t.1 := by
        by_contra hlt
        apply hr
        rw [← hrt_eq]
        exact Finset.mem_image_of_mem idx (Finset.mem_range.mpr (not_le.mp hlt))
      rw [← hrt_eq]
      exact hidx_anti hjm t.2 ((Finset.mem_range.mp hj).le.trans hkt)
    · have h1 : ‖b.coord r x‖ ≤ α :=
        le_of_not_gt ((mem_levelGreedySet_iff b hb hα x r).not.mp hrΓ)
      have h2 : α < ‖b.coord (idx j) x‖ :=
        (mem_levelGreedySet_iff b hb hα x (idx j)).mp (hidx_mem hjm)
      exact h1.trans h2.le
  have hGm : G m = Γ := by
    apply Finset.eq_of_subset_of_card_le (hG_sub le_rfl)
    rw [Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ heq ↦
      hidx_inj (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) heq), Finset.card_range]
  let a : ℕ → ℝ := fun j ↦ ‖b.coord (idx j) x‖
  have ha_gt : ∀ {j : ℕ}, j < m → α < a j := fun {j} hj ↦
    (mem_levelGreedySet_iff b hb hα x (idx j)).mp (hidx_mem hj)
  let lam : ℕ → ℝ := fun k ↦
    if hm0 : m = 0 then 1
    else if k = 0 then α / a 0
    else if k < m then α / a k - α / a (k - 1)
    else 1 - α / a (m - 1)
  have hlam_nonneg : ∀ k ∈ Finset.range (m + 1), 0 ≤ lam k := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [lam]
    split_ifs with hm0 hk0 hlt
    · exact zero_le_one
    · exact div_nonneg hα.le (norm_nonneg _)
    · have h1 : 0 < a k := hα.trans (ha_gt hlt)
      have h2 : a k ≤ a (k - 1) := hidx_anti (by omega) hlt (by omega)
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left hα.le h1 h2)
    · have h1 : α ≤ a (m - 1) := (ha_gt (by omega)).le
      have h2 : 0 < a (m - 1) := hα.trans (ha_gt (by omega))
      exact sub_nonneg.mpr ((div_le_one h2).mpr h1)
  have hlam_sum : ∑ k ∈ Finset.range (m + 1), lam k = 1 := by
    by_cases hm0 : m = 0
    · simp [lam, hm0]
    · have hsub : ∀ N ≤ m, ∑ k ∈ Finset.range (N + 1), lam k =
          if N < m then α / a N else 1 := by
        intro N
        induction N with
        | zero =>
          intro _
          have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          simp [lam, hm0, hmpos]
        | succ n ih =>
          intro hnm
          rw [Finset.sum_range_succ, ih (by omega), ite_eq_left (by omega)]
          dsimp only [lam]
          rw [dite_eq_right hm0, ite_eq_right (Nat.succ_ne_zero n)]
          by_cases hlt : n + 1 < m
          · rw [ite_eq_left hlt, ite_eq_left hlt]; simp only [Nat.add_sub_cancel]; ring
          · have hm1 : m - 1 = n := by omega
            rw [ite_eq_right hlt, ite_eq_right hlt, hm1]; ring
      simpa using hsub m le_rfl
  have hlam_prefix : ∀ {j : ℕ}, j < m → ∑ k ∈ Finset.range (j + 1), lam k = α / a j := by
    intro j hj
    have hm0 : m ≠ 0 := by omega
    induction j with
    | zero => simp [lam, hm0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      dsimp only [lam]
      rw [dite_eq_right hm0, ite_eq_right (Nat.succ_ne_zero n), ite_eq_left hj]
      simp only [Nat.add_sub_cancel]
      ring
  have hdecomp : truncOp b hb α hα x =
      ∑ k ∈ Finset.range (m + 1), ((lam k : ℝ) : 𝕜) • (x - finsetProj b (G k) x) := by
    have hsplit : ∀ k ≤ m, x - finsetProj b (G k) x =
        (x - finsetProj b Γ x) + ∑ n ∈ Γ \ G k, b.coord n x • b n := by
      intro k hk
      have h1 : finsetProj b Γ x = finsetProj b (G k) x + ∑ n ∈ Γ \ G k, b.coord n x • b n := by
        simp only [finsetProj_apply, ← Finset.sum_sdiff (hG_sub hk), add_comm]
      rw [h1]; abel
    have hsum1 : ∑ k ∈ Finset.range (m + 1), ((lam k : ℝ) : 𝕜) • (x - finsetProj b (G k) x) =
        (((∑ k ∈ Finset.range (m + 1), lam k : ℝ) : 𝕜)) • (x - finsetProj b Γ x) +
          ∑ k ∈ Finset.range (m + 1), ((lam k : ℝ) : 𝕜) • ∑ n ∈ Γ \ G k, b.coord n x • b n := by
      rw [RCLike.ofReal_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hsplit k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_add]
    rw [hsum1, hlam_sum, RCLike.ofReal_one, one_smul, truncOp_def, add_comm]
    congr 1
    have hswap : ∑ k ∈ Finset.range (m + 1), ((lam k : ℝ) : 𝕜) • ∑ n ∈ Γ \ G k, b.coord n x • b n =
        ∑ n ∈ Γ, ((∑ k ∈ Finset.range (m + 1), if n ∈ Γ \ G k then lam k else 0 : ℝ) : 𝕜) •
          (b.coord n x • b n) := by
      have h1 : ∀ k ∈ Finset.range (m + 1),
          ((lam k : ℝ) : 𝕜) • ∑ n ∈ Γ \ G k, b.coord n x • b n =
            ∑ n ∈ Γ, ((if n ∈ Γ \ G k then lam k else 0 : ℝ) : 𝕜) • (b.coord n x • b n) := by
        intro k _
        rw [Finset.smul_sum]
        refine (Finset.sum_congr rfl fun n hn ↦ ?_).trans
          (Finset.sum_subset
            (f := fun n ↦ ((if n ∈ Γ \ G k then lam k else 0 : ℝ) : 𝕜) • (b.coord n x • b n))
            (s₁ := Γ \ G k) (s₂ := Γ) Finset.sdiff_subset fun n _ hnot ↦ by simp [hnot])
        simp [hn]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [RCLike.ofReal_sum, Finset.sum_smul]
    rw [hswap, signedIndicatorVec_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨j, hj, rfl⟩ : ∃ j < m, idx j = n := by
      rw [← hGm] at hn
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      exact ⟨j, Finset.mem_range.mp hj, rfl⟩
    have hiff : ∀ k ∈ Finset.range (m + 1), (idx j ∈ Γ \ G k ↔ k ∈ Finset.range (j + 1)) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Finset.mem_sdiff, Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun hkj ↦ ⟨hidx_mem hj, fun hmem ↦ ?_⟩⟩
      · by_contra hgt
        apply hnot
        exact Finset.mem_image_of_mem idx (Finset.mem_range.mpr (by omega))
      · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hmem
        have hrk : r < k := Finset.mem_range.mp hr
        have hrm : r < m := lt_of_lt_of_le hrk hkm
        have hjr : j = r := hidx_inj hj hrm heq.symm
        omega
    have hcoeff : ∑ k ∈ Finset.range (m + 1), (if idx j ∈ Γ \ G k then lam k else 0) =
        α / a j := by
      rw [← hlam_prefix hj, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter]
      refine ⟨fun h ↦ (hiff k h.1).mp h.2, fun h ↦ ?_⟩
      have hkj : k < j + 1 := Finset.mem_range.mp h
      have hkm1 : k < m + 1 := by omega
      exact ⟨Finset.mem_range.mpr hkm1, (hiff k (Finset.mem_range.mpr hkm1)).mpr h⟩
    rw [hcoeff, smul_smul]
    have ha_pos : 0 < a j := hα.trans (ha_gt hj)
    have hcoord : b.coord (idx j) x = ((a j : ℝ) : 𝕜) * scalarSign (b.coord (idx j) x) := by
      dsimp only [a]; rw [mul_comm, scalarSign_mul_norm]
    rw [← mul_smul]
    congr 1
    conv_rhs => arg 2; rw [hcoord]
    rw [← mul_assoc, ← RCLike.ofReal_mul, div_mul_cancel₀ _ ha_pos.ne']
  rw [hdecomp]
  calc ‖∑ k ∈ Finset.range (m + 1), ((lam k : ℝ) : 𝕜) • (x - finsetProj b (G k) x)‖
      ≤ ∑ k ∈ Finset.range (m + 1), ‖((lam k : ℝ) : 𝕜) • (x - finsetProj b (G k) x)‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (m + 1), lam k * ‖x - finsetProj b (G k) x‖ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hlam_nonneg k hk)]
    _ ≤ ∑ k ∈ Finset.range (m + 1), lam k * (C_ℓ * ‖x‖) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_left
          (((isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hq).2 x (G k).card (G k) (hG_greedy hkm))
          (hlam_nonneg k hk)
    _ = (∑ k ∈ Finset.range (m + 1), lam k) * (C_ℓ * ‖x‖) := (Finset.sum_mul _ _ _).symm
    _ = C_ℓ * ‖x‖ := by rw [hlam_sum, one_mul]

/-- **Lemma 7.2** (`\label{e16}`, `[BBG, Lemma 2.3]`): if `b` is `C_ℓ`-suppression quasi-greedy
and `A` is a nonempty greedy set of `x`, then
`(min_{n ∈ A} ‖b.coord n x‖) * ‖1_{ε A}‖ ≤ 2 * C_ℓ * ‖x‖` where `ε n = scalarSign (b.coord n x)`.
-/
theorem min_coord_mul_signedIndicator_le (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {C_ℓ : ℝ} (hq : IsSuppressionQuasiGreedyWith b C_ℓ)
    (x : X) {m : ℕ} {A : Finset ℕ} (hA : IsGreedySet b x m A) (hAne : A.Nonempty) :
    A.inf' hAne (fun n ↦ ‖b.coord n x‖) *
      ‖signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) A‖ ≤ 2 * C_ℓ * ‖x‖ := by
  classical
  have hq' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hq
  have hA' := (isGreedySet_iff b x m A).mp hA
  let α := A.inf' hAne (fun n ↦ ‖b.coord n x‖)
  by_cases hα : α ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hα (norm_nonneg _)).trans
      (by have := hq'.1; positivity)
  · rw [not_le] at hα
    let Γ := levelGreedySet b hb α hα x
    have hΓsub : Γ ⊆ A := by
      intro n hn
      rw [mem_levelGreedySet_iff] at hn
      by_contra hnA
      have hle : ‖b.coord n x‖ ≤ α :=
        (Finset.le_inf'_iff hAne _).mpr fun k hk ↦ hA'.2 k hk n hnA
      linarith
    have hdecomp : ((α : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) A =
        truncOp b hb α hα x - (x - finsetProj b A x) := by
      rw [truncOp_def]
      have hproj : finsetProj b A x - finsetProj b Γ x =
          ∑ n ∈ A \ Γ, b.coord n x • b n := by
        rw [finsetProj_apply, finsetProj_apply, ← Finset.sum_sdiff hΓsub, add_sub_cancel_right]
      have hsign : signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) A =
          signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) Γ +
            signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) (A \ Γ) := by
        rw [signedIndicatorVec_def, signedIndicatorVec_def, signedIndicatorVec_def]
        exact (Finset.sum_sdiff hΓsub).symm.trans (add_comm _ _)
      have hdiff_eq : ((α : ℝ) : 𝕜) •
          signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) (A \ Γ) =
          ∑ n ∈ A \ Γ, b.coord n x • b n := by
        rw [signedIndicatorVec_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        obtain ⟨hnA, hnΓ⟩ := Finset.mem_sdiff.mp hn
        have hle1 : α ≤ ‖b.coord n x‖ := Finset.inf'_le _ hnA
        have hle2 : ‖b.coord n x‖ ≤ α :=
          le_of_not_gt ((mem_levelGreedySet_iff b hb hα x n).not.mp hnΓ)
        have heq : ‖b.coord n x‖ = α := le_antisymm hle2 hle1
        rw [smul_smul, ← heq, mul_comm, scalarSign_mul_norm]
      rw [hsign, smul_add, hdiff_eq]
      calc ((α : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) Γ +
            ∑ n ∈ A \ Γ, b.coord n x • b n
          = ((α : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) Γ +
              (finsetProj b A x - finsetProj b Γ x) := by rw [hproj]
        _ = (((α : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) Γ +
              (x - finsetProj b Γ x)) - (x - finsetProj b A x) := by abel
    have hnorm_lhs : ‖((α : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) A‖ =
        α * ‖signedIndicatorVec b (fun n ↦ scalarSign (b.coord n x)) A‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hα]
    rw [← hnorm_lhs, hdecomp]
    calc ‖truncOp b hb α hα x - (x - finsetProj b A x)‖
        ≤ ‖truncOp b hb α hα x‖ + ‖x - finsetProj b A x‖ := norm_sub_le _ _
      _ ≤ C_ℓ * ‖x‖ + C_ℓ * ‖x‖ :=
          add_le_add (norm_truncOp_le b hb hq hα x) (hq'.2 x m A hA)
      _ = 2 * C_ℓ * ‖x‖ := by ring

end Truncation

/-! ### Section 2: Abel coefficient domination and quasi-greedy sign-indicator bound -/

section AbelBounds

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Extreme-point / Abel summation bound: if `‖a n‖ ≤ M` (`0 ≤ M`) on `F` and
`‖signedIndicatorVec b (fun n ↦ scalarSign (a n)) G‖ ≤ C` for all `G ⊆ F`, then
`‖∑ n ∈ F, a n • b n‖ ≤ M * C`. -/
theorem norm_sum_le_sup_signedIndicator (b : SchauderBasis 𝕜 X) (F : Finset ℕ) (a : ℕ → 𝕜)
    {M C : ℝ} (hM : ∀ n ∈ F, ‖a n‖ ≤ M) (hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hC : ∀ G ⊆ F, ‖signedIndicatorVec b (fun n ↦ scalarSign (a n)) G‖ ≤ C) :
    ‖∑ n ∈ F, a n • b n‖ ≤ M * C := by
  classical
  let m := F.card
  let fFin : Fin m → ℝ := fun j ↦ ‖a (F.equivFin.symm j).1‖
  let e : Fin m ≃ F := (Tuple.sort fFin).trans F.equivFin.symm
  have he_mono : ∀ {j₁ j₂ : Fin m}, j₁ ≤ j₂ → ‖a (e j₁).1‖ ≤ ‖a (e j₂).1‖ := fun hle ↦
    Tuple.monotone_sort fFin hle
  let idx : ℕ → ℕ := fun j ↦ if hj : j < m then (e ⟨j, hj⟩).1 else 0
  have hidx_eq : ∀ {j : ℕ} (hj : j < m), idx j = (e ⟨j, hj⟩).1 := fun hj ↦ by
    simp only [idx, dite_eq_left hj]
  have hidx_mem : ∀ {j : ℕ} (hj : j < m), idx j ∈ F := fun {j} hj ↦ by
    rw [hidx_eq hj]; exact (e ⟨j, hj⟩).2
  have hidx_inj : ∀ {j₁ j₂ : ℕ} (h₁ : j₁ < m) (h₂ : j₂ < m), idx j₁ = idx j₂ → j₁ = j₂ := by
    intro j₁ j₂ h₁ h₂ heq
    rw [hidx_eq h₁, hidx_eq h₂] at heq
    exact Fin.ext_iff.mp (e.injective (Subtype.ext heq))
  have hidx_mono : ∀ {j₁ j₂ : ℕ} (h₁ : j₁ < m) (h₂ : j₂ < m), j₁ ≤ j₂ →
      ‖a (idx j₁)‖ ≤ ‖a (idx j₂)‖ := by
    intro j₁ j₂ h₁ h₂ hle
    rw [hidx_eq h₁, hidx_eq h₂]
    exact he_mono (Fin.mk_le_mk.mpr hle)
  let G : ℕ → Finset ℕ := fun k ↦ (Finset.Ico k m).image idx
  have hG_sub : ∀ k, G k ⊆ F := by
    intro k n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact hidx_mem (Finset.mem_Ico.mp hj).2
  have hG0 : G 0 = F := by
    apply Finset.eq_of_subset_of_card_le (hG_sub 0)
    rw [Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ heq ↦
      hidx_inj (Finset.mem_Ico.mp hj₁).2 (Finset.mem_Ico.mp hj₂).2 heq), Nat.card_Ico,
      Nat.sub_zero]
  let d : ℕ → ℝ := fun k ↦
    if hk : k < m then
      if hk0 : k = 0 then ‖a (idx 0)‖ else ‖a (idx k)‖ - ‖a (idx (k - 1))‖
    else 0
  have hd_nonneg : ∀ k ∈ Finset.range m, 0 ≤ d k := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    dsimp only [d]
    rw [dite_eq_left hkm]
    split_ifs with hk0
    · exact norm_nonneg _
    · exact sub_nonneg.mpr (hidx_mono (by omega) hkm (by omega))
  have hd_sum : ∀ {j : ℕ}, j < m → ∑ k ∈ Finset.range (j + 1), d k = ‖a (idx j)‖ := by
    intro j hj
    induction j with
    | zero => simp [d, hj]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      dsimp only [d]
      rw [dite_eq_left hj, dite_eq_right (Nat.succ_ne_zero n)]
      simp only [Nat.add_sub_cancel]
      ring
  have hd_total : ∑ k ∈ Finset.range m, d k ≤ M := by
    by_cases hm0 : m = 0
    · simp [hm0, hM0]
    · have hm1 : m - 1 < m := by omega
      have h1 : Finset.range m = Finset.range ((m - 1) + 1) := by congr 1; omega
      rw [h1, hd_sum hm1]
      exact hM (idx (m - 1)) (hidx_mem hm1)
  have hdecomp : ∑ n ∈ F, a n • b n =
      ∑ k ∈ Finset.range m,
        ((d k : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (a n)) (G k) := by
    rw [← hG0, Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq ↦
      hidx_inj (Finset.mem_Ico.mp hj₁).2 (Finset.mem_Ico.mp hj₂).2 heq)]
    have hswap : ∑ k ∈ Finset.range m,
          ((d k : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (a n)) (G k) =
        ∑ j ∈ Finset.Ico 0 m, (((∑ k ∈ Finset.range (j + 1), d k : ℝ) : 𝕜)) •
          (scalarSign (a (idx j)) • b (idx j)) := by
      have hGsum : ∀ k ∈ Finset.range m,
          signedIndicatorVec b (fun n ↦ scalarSign (a n)) (G k) =
            ∑ j ∈ Finset.Ico k m, scalarSign (a (idx j)) • b (idx j) := by
        intro k _
        rw [signedIndicatorVec_def, Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq ↦
          hidx_inj (Finset.mem_Ico.mp hj₁).2 (Finset.mem_Ico.mp hj₂).2 heq)]
      have h1 : ∀ k ∈ Finset.range m,
          ((d k : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (a n)) (G k) =
            ∑ j ∈ Finset.Ico 0 m,
              ((if j ∈ Finset.Ico k m then d k else 0 : ℝ) : 𝕜) •
                (scalarSign (a (idx j)) • b (idx j)) := by
        intro k hk
        rw [hGsum k hk, Finset.smul_sum]
        refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
          (Finset.sum_subset
            (f := fun j ↦ ((if j ∈ Finset.Ico k m then d k else 0 : ℝ) : 𝕜) •
              (scalarSign (a (idx j)) • b (idx j)))
            (s₁ := Finset.Ico k m) (s₂ := Finset.Ico 0 m)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hj).2⟩)
            fun j _ hnot ↦ by simp [hnot])
        simp [hj]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := (Finset.mem_Ico.mp hj).2
      rw [RCLike.ofReal_sum, Finset.sum_smul]
      have hfilter : (Finset.range m).filter (fun k ↦ j ∈ Finset.Ico k m) =
          Finset.range (j + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.lt_succ_iff]
        omega
      rw [← hfilter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hswap]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := (Finset.mem_Ico.mp hj).2
    rw [hd_sum hjm, smul_smul]
    congr 1
    rw [scalarSign_def]
    exact (GreedyBasis.norm_mul_unitSign (a (idx j))).symm
  rw [hdecomp]
  calc ‖∑ k ∈ Finset.range m,
          ((d k : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (a n)) (G k)‖
      ≤ ∑ k ∈ Finset.range m,
          ‖((d k : ℝ) : 𝕜) • signedIndicatorVec b (fun n ↦ scalarSign (a n)) (G k)‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.range m, d k * ‖signedIndicatorVec b (fun n ↦ scalarSign (a n)) (G k)‖ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hd_nonneg k hk)]
    _ ≤ ∑ k ∈ Finset.range m, d k * C :=
        Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (hC (G k) (hG_sub k)) (hd_nonneg k hk)
    _ = (∑ k ∈ Finset.range m, d k) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ M * C := mul_le_mul_of_nonneg_right hd_total hC0

/-- For a `C_ℓ`-suppression quasi-greedy basis, `‖1_{ε A}‖ ≤ 8 * C_ℓ * ‖1_{δ A}‖` for any finite
set `A` and sign sequences `ε, δ`. -/
theorem norm_signedIndicator_le_eight_mul_quasiGreedy (b : SchauderBasis 𝕜 X)
    {C_ℓ : ℝ} (hq : IsSuppressionQuasiGreedyWith b C_ℓ)
    (A : Finset ℕ) {ε δ : ℕ → 𝕜} (hε : IsSignSeq ε) (hδ : IsSignSeq δ) :
    ‖signedIndicatorVec b ε A‖ ≤ 8 * C_ℓ * ‖signedIndicatorVec b δ A‖ := by
  classical
  have hq' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hq
  let y := signedIndicatorVec b δ A
  have hy_coord : ∀ n : ℕ, b.coord n y = if n ∈ A then δ n else 0 := by
    intro n
    simp [y, signedIndicatorVec_def, b.ortho, Pi.single_apply]
  have hG_bound : ∀ G ⊆ A, ‖signedIndicatorVec b δ G‖ ≤ (1 + C_ℓ) * ‖y‖ := by
    intro G hG
    have hGg : IsGreedySet b y G.card G := by
      refine (isGreedySet_iff b y G.card G).mpr ⟨rfl, fun n hn k hk ↦ ?_⟩
      simp only [hy_coord, hG hn, ↓reduceIte, (isSignSeq_iff δ).mp hδ n]
      split_ifs
      · exact ((isSignSeq_iff δ).mp hδ k).le
      · simp
    have hprojG : finsetProj b G y = signedIndicatorVec b δ G := by
      rw [finsetProj_apply, signedIndicatorVec_def]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [hy_coord, hG hn, ↓reduceIte]
    have hsub := hq'.2 y G.card G hGg
    rw [hprojG] at hsub
    have htri : ‖signedIndicatorVec b δ G‖ - ‖y‖ ≤ ‖y - signedIndicatorVec b δ G‖ := by
      simpa only [norm_sub_rev] using norm_sub_norm_le (signedIndicatorVec b δ G) y
    linarith
  have hreal_bound : ∀ r : ℕ → ℝ, (∀ n ∈ A, 0 ≤ r n ∧ r n ≤ 1) →
      ‖∑ n ∈ A, ((r n : ℝ) : 𝕜) • (δ n • b n)‖ ≤ (1 + C_ℓ) * ‖y‖ := by
    intro r hr
    let Apos := A.filter (fun n ↦ r n ≠ 0)
    have hsumA : ∑ n ∈ A, ((r n : ℝ) : 𝕜) • (δ n • b n) =
        ∑ n ∈ Apos, (((r n : ℝ) : 𝕜) * δ n) • b n := by
      rw [← Finset.sum_filter_of_ne (p := fun n ↦ r n ≠ 0)]
      · refine Finset.sum_congr rfl fun n _ ↦ by rw [mul_smul]
      · intro n _ hne hr0
        exact hne (by simp [hr0])
    rw [hsumA]
    have h1_le : (0 : ℝ) ≤ 1 := zero_le_one
    have hC_nonneg : 0 ≤ (1 + C_ℓ) * ‖y‖ := mul_nonneg (by linarith [hq'.1]) (norm_nonneg y)
    calc ‖∑ n ∈ Apos, (((r n : ℝ) : 𝕜) * δ n) • b n‖
        ≤ 1 * ((1 + C_ℓ) * ‖y‖) := by
          refine norm_sum_le_sup_signedIndicator b Apos (fun n ↦ ((r n : ℝ) : 𝕜) * δ n)
            (fun n hn ↦ ?_) h1_le hC_nonneg fun G hG ↦ ?_
          · have hnA : n ∈ A := (Finset.mem_filter.mp hn).1
            rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hr n hnA).1,
              (isSignSeq_iff δ).mp hδ n, mul_one]
            exact (hr n hnA).2
          · have hsignG : signedIndicatorVec b (fun n ↦ scalarSign (((r n : ℝ) : 𝕜) * δ n)) G =
                signedIndicatorVec b δ G := by
              rw [signedIndicatorVec_def, signedIndicatorVec_def]
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              obtain ⟨hnA, hrne⟩ := Finset.mem_filter.mp (hG hn)
              have hrpos : 0 < r n := lt_of_le_of_ne (hr n hnA).1 (Ne.symm hrne)
              have hδne : δ n ≠ 0 := by
                intro h0
                have := (isSignSeq_iff δ).mp hδ n
                simp [h0] at this
              have hsignδ : scalarSign (δ n) = δ n := by
                rw [scalarSign_def, GreedyBasis.unitSign_def, ite_eq_right hδne,
                  (isSignSeq_iff δ).mp hδ n, RCLike.ofReal_one, inv_one, one_mul]
              rw [scalarSign_def, GreedyBasis.unitSign_ofReal_mul hrpos, ← scalarSign_def, hsignδ]
            rw [hsignG]
            exact hG_bound G (hG.trans (Finset.filter_subset _ _))
      _ = (1 + C_ℓ) * ‖y‖ := one_mul _
  have hsigned_real : ∀ r : ℕ → ℝ, (∀ n ∈ A, |r n| ≤ 1) →
      ‖∑ n ∈ A, ((r n : ℝ) : 𝕜) • (δ n • b n)‖ ≤ 2 * (1 + C_ℓ) * ‖y‖ := by
    intro r hr
    let p : ℕ → ℝ := fun n ↦ (1 + r n) / 2
    let q : ℕ → ℝ := fun n ↦ (1 - r n) / 2
    have hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1 := fun n hn ↦ by
      have := abs_le.mp (hr n hn); dsimp only [p]; constructor <;> linarith
    have hq'' : ∀ n ∈ A, 0 ≤ q n ∧ q n ≤ 1 := fun n hn ↦ by
      have := abs_le.mp (hr n hn); dsimp only [q]; constructor <;> linarith
    have hsplit : ∑ n ∈ A, ((r n : ℝ) : 𝕜) • (δ n • b n) =
        (∑ n ∈ A, ((p n : ℝ) : 𝕜) • (δ n • b n)) -
          (∑ n ∈ A, ((q n : ℝ) : 𝕜) • (δ n • b n)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hrpq : r n = p n - q n := by dsimp only [p, q]; ring
      rw [hrpq, RCLike.ofReal_sub, sub_smul]
    rw [hsplit]
    calc ‖(∑ n ∈ A, ((p n : ℝ) : 𝕜) • (δ n • b n)) -
            (∑ n ∈ A, ((q n : ℝ) : 𝕜) • (δ n • b n))‖
        ≤ ‖∑ n ∈ A, ((p n : ℝ) : 𝕜) • (δ n • b n)‖ +
            ‖∑ n ∈ A, ((q n : ℝ) : 𝕜) • (δ n • b n)‖ := norm_sub_le _ _
      _ ≤ (1 + C_ℓ) * ‖y‖ + (1 + C_ℓ) * ‖y‖ :=
          add_le_add (hreal_bound p hp) (hreal_bound q hq'')
      _ = 2 * (1 + C_ℓ) * ‖y‖ := by ring
  let c : ℕ → 𝕜 := fun n ↦ ε n * (δ n)⁻¹
  have hc_norm : ∀ n : ℕ, ‖c n‖ = 1 := fun n ↦ by
    simp [c, (isSignSeq_iff ε).mp hε n, (isSignSeq_iff δ).mp hδ n]
  have hdecomp : signedIndicatorVec b ε A =
      (∑ n ∈ A, ((RCLike.re (c n) : ℝ) : 𝕜) • (δ n • b n)) +
        (RCLike.I : 𝕜) • (∑ n ∈ A, ((RCLike.im (c n) : ℝ) : 𝕜) • (δ n • b n)) := by
    rw [signedIndicatorVec_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hδne : δ n ≠ 0 := by
      intro h0
      have := (isSignSeq_iff δ).mp hδ n
      simp [h0] at this
    have hεc : ε n = c n * δ n := by
      dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hδne, mul_one]
    rw [hεc]
    conv_lhs => rw [← RCLike.re_add_im (c n)]
    rw [add_mul, add_smul, mul_assoc, mul_left_comm ((RCLike.im (c n) : ℝ) : 𝕜) (RCLike.I : 𝕜),
      mul_smul, mul_smul, mul_smul]
  rw [hdecomp]
  have hre_le := hsigned_real (fun n ↦ RCLike.re (c n)) fun n _ ↦
    (RCLike.abs_re_le_norm (c n)).trans (hc_norm n).le
  have him_le := hsigned_real (fun n ↦ RCLike.im (c n)) fun n _ ↦
    (RCLike.abs_im_le_norm (c n)).trans (hc_norm n).le
  have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    by_cases hI : (RCLike.I : 𝕜) = 0
    · simp [hI]
    · simp [RCLike.norm_I_of_ne_zero hI]
  calc ‖(∑ n ∈ A, ((RCLike.re (c n) : ℝ) : 𝕜) • (δ n • b n)) +
          (RCLike.I : 𝕜) • (∑ n ∈ A, ((RCLike.im (c n) : ℝ) : 𝕜) • (δ n • b n))‖
      ≤ ‖∑ n ∈ A, ((RCLike.re (c n) : ℝ) : 𝕜) • (δ n • b n)‖ +
          ‖(RCLike.I : 𝕜) • (∑ n ∈ A, ((RCLike.im (c n) : ℝ) : 𝕜) • (δ n • b n))‖ :=
        norm_add_le _ _
    _ ≤ 2 * (1 + C_ℓ) * ‖y‖ + 1 * (2 * (1 + C_ℓ) * ‖y‖) := by
        refine add_le_add hre_le ?_
        rw [norm_smul]
        exact mul_le_mul hI_le him_le (norm_nonneg _) zero_le_one
    _ = 4 * (1 + C_ℓ) * ‖y‖ := by ring
    _ ≤ 8 * C_ℓ * ‖y‖ := by
        have := hq'.1
        nlinarith [norm_nonneg y]

end AbelBounds

/-! ### Section 3: `c₀`-equivalence criterion, properties, and sequence-weight trichotomy -/

section C0Criterion

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Norm bound in `c₀`: `‖∑ n ∈ F, a n • c0Basis 𝕜 n‖ ≤ M` when `0 ≤ M` and `‖a n‖ ≤ M` on `F`. -/
theorem norm_sum_c0Basis_le (F : Finset ℕ) (a : ℕ → 𝕜) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ n ∈ F, ‖a n‖ ≤ M) :
    ‖∑ n ∈ F, a n • c0Basis 𝕜 n‖ ≤ M := by
  classical
  refine (ZeroAtInftyContinuousMap.norm_le hM0).mpr fun k ↦ ?_
  simp only [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, c0Basis_apply, ZeroAtInftyContinuousMap.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hk
  · exact hM k hk
  · simpa using hM0

/-- If `b` is semi-normalized in a Banach space and `sup_{F, ε} ‖1_{ε F}‖ ≤ C`, then `b` is
equivalent to the canonical unit basis of `c₀`. -/
theorem isEquivalentToC0_of_bounded_signedIndicator (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (F : Finset ℕ) (ε : ℕ → 𝕜), IsSignSeq ε → ‖signedIndicatorVec b ε F‖ ≤ C) :
    IsEquivalentToC0 b := by
  classical
  have hed2 := ed2_bounds hb
  let M_coord := coordUpperConst b
  have hMc0 : 0 ≤ M_coord := hed2.1.le.trans ((hed2.2.1 0).1.trans (hed2.2.1 0).2)
  have hsum_le_b : ∀ (F : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ n ∈ F, a n • b n‖ ≤ C * ‖∑ n ∈ F, a n • c0Basis 𝕜 n‖ := by
    intro F a
    refine (norm_sum_le_sup_signedIndicator b F a (fun n hn ↦ ?_) (norm_nonneg _) hC0
      fun G _ ↦ hC G (fun n ↦ scalarSign (a n))
        ((isSignSeq_iff _).mpr fun n ↦ norm_scalarSign (a n))).trans
      (by ring_nf; exact le_rfl)
    have heval : (∑ k ∈ F, a k • c0Basis 𝕜 k) n = a n := by
      simp [c0Basis_apply, ZeroAtInftyContinuousMap.single_apply, Finset.sum_ite_eq, hn]
    calc ‖a n‖ = ‖(∑ k ∈ F, a k • c0Basis 𝕜 k) n‖ := by rw [heval]
      _ ≤ ‖∑ k ∈ F, a k • c0Basis 𝕜 k‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm (∑ k ∈ F, a k • c0Basis 𝕜 k) n
  have hsum_le_c0 : ∀ (F : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ n ∈ F, a n • c0Basis 𝕜 n‖ ≤ M_coord * ‖∑ n ∈ F, a n • b n‖ := by
    intro F a
    refine norm_sum_c0Basis_le F a (mul_nonneg hMc0 (norm_nonneg _)) fun n hn ↦ ?_
    have hcoord : b.coord n (∑ k ∈ F, a k • b k) = a n := by
      rw [map_sum]
      simp [map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq, hn]
    rw [← hcoord]
    exact ((b.coord n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hed2.2.1 n).2 (norm_nonneg _))
  have hT_cauchy : ∀ x : X,
      CauchySeq (fun m ↦ ∑ n ∈ Finset.range m, b.coord n x • c0Basis 𝕜 n) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hb_cauchy : CauchySeq (fun m ↦ b.proj m x) := (b.tendsto_proj x).cauchySeq
    rw [Metric.cauchySeq_iff] at hb_cauchy
    obtain ⟨N, hN⟩ := hb_cauchy (ε / (M_coord + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
    · rw [dist_comm]; exact this m₂ hm₂ m₁ hm₁ (le_of_not_ge hle)
    have hdiff_c0 : (∑ n ∈ Finset.range m₂, b.coord n x • c0Basis 𝕜 n) -
        (∑ n ∈ Finset.range m₁, b.coord n x • c0Basis 𝕜 n) =
        ∑ n ∈ Finset.Ico m₁ m₂, b.coord n x • c0Basis 𝕜 n := by
      rw [← Finset.sum_range_add_sum_Ico (f := fun n ↦ b.coord n x • c0Basis 𝕜 n) hle,
        add_sub_cancel_left]
    have hdiff_b : b.proj m₂ x - b.proj m₁ x = ∑ n ∈ Finset.Ico m₁ m₂, b.coord n x • b n := by
      rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply,
        ← Finset.sum_range_add_sum_Ico (f := fun n ↦ b.coord n x • b n) hle,
        add_sub_cancel_left]
    rw [dist_eq_norm, norm_sub_rev, hdiff_c0]
    have hdist_b : ‖b.proj m₂ x - b.proj m₁ x‖ < ε / (M_coord + 1) := by
      simpa only [dist_eq_norm] using hN m₂ hm₂ m₁ hm₁
    calc ‖∑ n ∈ Finset.Ico m₁ m₂, b.coord n x • c0Basis 𝕜 n‖
        ≤ M_coord * ‖∑ n ∈ Finset.Ico m₁ m₂, b.coord n x • b n‖ :=
          hsum_le_c0 (Finset.Ico m₁ m₂) (fun n ↦ b.coord n x)
      _ = M_coord * ‖b.proj m₂ x - b.proj m₁ x‖ := by rw [hdiff_b]
      _ ≤ (M_coord + 1) * ‖b.proj m₂ x - b.proj m₁ x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (M_coord + 1) * (ε / (M_coord + 1)) :=
          mul_lt_mul_of_pos_left hdist_b (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith)
  let T_fn : X → C₀(ℕ, 𝕜) :=
    fun x ↦ limUnder atTop (fun m ↦ ∑ n ∈ Finset.range m, b.coord n x • c0Basis 𝕜 n)
  have hT_lim : ∀ x : X, Tendsto (fun m ↦ ∑ n ∈ Finset.range m, b.coord n x • c0Basis 𝕜 n)
      atTop (𝓝 (T_fn x)) := fun x ↦ (hT_cauchy x).tendsto_limUnder
  have hT_norm' : ∀ x : X, ‖T_fn x‖ ≤ (M_coord * basisConst b) * ‖x‖ := by
    intro x
    refine le_of_tendsto (hT_lim x).norm ?_
    refine eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩
    calc ‖∑ n ∈ Finset.range m, b.coord n x • c0Basis 𝕜 n‖
        ≤ M_coord * ‖b.proj m x‖ := by
          simpa only [SchauderBasis.proj_apply] using
            hsum_le_c0 (Finset.range m) (fun n ↦ b.coord n x)
      _ ≤ M_coord * (basisConst b * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_proj_le_basisConst b m x) hMc0
      _ = (M_coord * basisConst b) * ‖x‖ := by ring
  let T_add : X →+ C₀(ℕ, 𝕜) :=
    { toFun := T_fn
      map_zero' := tendsto_nhds_unique (hT_lim 0) (by simp)
      map_add' := fun x y ↦ tendsto_nhds_unique (hT_lim (x + y))
        (by simpa [map_add, add_smul, Finset.sum_add_distrib] using (hT_lim x).add (hT_lim y)) }
  let T : X →L[𝕜] C₀(ℕ, 𝕜) :=
    { toAddHom := T_add
      map_smul' := fun r x ↦ by
        change T_fn (r • x) = r • T_fn x
        exact tendsto_nhds_unique (hT_lim (r • x))
          (by simpa [map_smul, smul_smul, Finset.smul_sum] using (hT_lim x).const_smul r)
      cont := AddMonoidHomClass.continuous_of_bound T_add (M_coord * basisConst b) hT_norm' }
  have hT_basis : ∀ k : ℕ, T (b k) = c0Basis 𝕜 k := by
    intro k
    refine tendsto_nhds_unique (hT_lim (b k)) ?_
    have hev : ∀ᶠ m : ℕ in atTop,
        (∑ n ∈ Finset.range m, b.coord n (b k) • c0Basis 𝕜 n) = c0Basis 𝕜 k :=
      eventually_atTop.mpr ⟨k + 1, fun m hm ↦ by
        simp [b.ortho, Pi.single_apply, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm]⟩
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
  have hS_cauchy : ∀ y : C₀(ℕ, 𝕜),
      CauchySeq (fun m ↦ ∑ n ∈ Finset.range m, (c0Basis 𝕜).coord n y • b n) := by
    intro y
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc0_cauchy : CauchySeq (fun m ↦ (c0Basis 𝕜).proj m y) :=
      ((c0Basis 𝕜).tendsto_proj y).cauchySeq
    rw [Metric.cauchySeq_iff] at hc0_cauchy
    obtain ⟨N, hN⟩ := hc0_cauchy (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
    · rw [dist_comm]; exact this m₂ hm₂ m₁ hm₁ (le_of_not_ge hle)
    have hdiff_b : (∑ n ∈ Finset.range m₂, (c0Basis 𝕜).coord n y • b n) -
        (∑ n ∈ Finset.range m₁, (c0Basis 𝕜).coord n y • b n) =
        ∑ n ∈ Finset.Ico m₁ m₂, (c0Basis 𝕜).coord n y • b n := by
      rw [← Finset.sum_range_add_sum_Ico (f := fun n ↦ (c0Basis 𝕜).coord n y • b n) hle,
        add_sub_cancel_left]
    have hdiff_c0 : (c0Basis 𝕜).proj m₂ y - (c0Basis 𝕜).proj m₁ y =
        ∑ n ∈ Finset.Ico m₁ m₂, (c0Basis 𝕜).coord n y • c0Basis 𝕜 n := by
      rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply,
        ← Finset.sum_range_add_sum_Ico (f := fun n ↦ (c0Basis 𝕜).coord n y • c0Basis 𝕜 n) hle,
        add_sub_cancel_left]
    rw [dist_eq_norm, norm_sub_rev, hdiff_b]
    have hdist_c0 : ‖(c0Basis 𝕜).proj m₂ y - (c0Basis 𝕜).proj m₁ y‖ < ε / (C + 1) := by
      simpa only [dist_eq_norm] using hN m₂ hm₂ m₁ hm₁
    calc ‖∑ n ∈ Finset.Ico m₁ m₂, (c0Basis 𝕜).coord n y • b n‖
        ≤ C * ‖∑ n ∈ Finset.Ico m₁ m₂, (c0Basis 𝕜).coord n y • c0Basis 𝕜 n‖ :=
          hsum_le_b (Finset.Ico m₁ m₂) (fun n ↦ (c0Basis 𝕜).coord n y)
      _ = C * ‖(c0Basis 𝕜).proj m₂ y - (c0Basis 𝕜).proj m₁ y‖ := by rw [hdiff_c0]
      _ ≤ (C + 1) * ‖(c0Basis 𝕜).proj m₂ y - (c0Basis 𝕜).proj m₁ y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist_c0 (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith)
  let S_fn : C₀(ℕ, 𝕜) → X := fun y ↦
    limUnder atTop (fun m ↦ ∑ n ∈ Finset.range m, (c0Basis 𝕜).coord n y • b n)
  have hS_lim : ∀ y : C₀(ℕ, 𝕜),
      Tendsto (fun m ↦ ∑ n ∈ Finset.range m, (c0Basis 𝕜).coord n y • b n) atTop (𝓝 (S_fn y)) :=
    fun y ↦ (hS_cauchy y).tendsto_limUnder
  have hS_norm : ∀ y : C₀(ℕ, 𝕜), ‖S_fn y‖ ≤ (C * basisConst (c0Basis 𝕜)) * ‖y‖ := by
    intro y
    refine le_of_tendsto (hS_lim y).norm ?_
    refine eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩
    calc ‖∑ n ∈ Finset.range m, (c0Basis 𝕜).coord n y • b n‖
        ≤ C * ‖(c0Basis 𝕜).proj m y‖ := by
          simpa only [SchauderBasis.proj_apply] using
            hsum_le_b (Finset.range m) (fun n ↦ (c0Basis 𝕜).coord n y)
      _ ≤ C * (basisConst (c0Basis 𝕜) * ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_proj_le_basisConst (c0Basis 𝕜) m y) hC0
      _ = (C * basisConst (c0Basis 𝕜)) * ‖y‖ := by ring
  let S_add : C₀(ℕ, 𝕜) →+ X :=
    { toFun := S_fn
      map_zero' := tendsto_nhds_unique (hS_lim 0) (by simp)
      map_add' := fun x y ↦ tendsto_nhds_unique (hS_lim (x + y))
        (by simpa [map_add, add_smul, Finset.sum_add_distrib] using (hS_lim x).add (hS_lim y)) }
  let S : C₀(ℕ, 𝕜) →L[𝕜] X :=
    { toAddHom := S_add
      map_smul' := fun r x ↦ by
        change S_fn (r • x) = r • S_fn x
        exact tendsto_nhds_unique (hS_lim (r • x))
          (by simpa [map_smul, smul_smul, Finset.smul_sum] using (hS_lim x).const_smul r)
      cont := AddMonoidHomClass.continuous_of_bound S_add (C * basisConst (c0Basis 𝕜)) hS_norm }
  have hS_basis : ∀ k : ℕ, S (c0Basis 𝕜 k) = b k := by
    intro k
    refine tendsto_nhds_unique (hS_lim (c0Basis 𝕜 k)) ?_
    have hev : ∀ᶠ m : ℕ in atTop,
        (∑ n ∈ Finset.range m, (c0Basis 𝕜).coord n (c0Basis 𝕜 k) • b n) = b k :=
      eventually_atTop.mpr ⟨k + 1, fun m hm ↦ by
        simp [Pi.single_apply, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm]⟩
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
  have hST : ∀ x : X, S (T x) = x := by
    intro x
    have hlim : Tendsto (fun m ↦ S (T (b.proj m x))) atTop (𝓝 (S (T x))) :=
      (S.continuous.comp T.continuous).continuousAt.tendsto.comp (b.tendsto_proj x)
    have heq : ∀ m : ℕ, S (T (b.proj m x)) = b.proj m x := by
      intro m
      rw [SchauderBasis.proj_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, hT_basis, hS_basis]
    simp_rw [heq] at hlim
    exact tendsto_nhds_unique hlim (b.tendsto_proj x)
  have hTS : ∀ y : C₀(ℕ, 𝕜), T (S y) = y := by
    intro y
    have hlim : Tendsto (fun m ↦ T (S ((c0Basis 𝕜).proj m y))) atTop (𝓝 (T (S y))) :=
      (T.continuous.comp S.continuous).continuousAt.tendsto.comp ((c0Basis 𝕜).tendsto_proj y)
    have heq : ∀ m : ℕ, T (S ((c0Basis 𝕜).proj m y)) = (c0Basis 𝕜).proj m y := by
      intro m
      rw [SchauderBasis.proj_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, hS_basis, hT_basis]
    simp_rw [heq] at hlim
    exact tendsto_nhds_unique hlim ((c0Basis 𝕜).tendsto_proj y)
  rw [isEquivalentToC0_iff, GeneralSchauderBasis.isEquivalent_def]
  exact ⟨ContinuousLinearEquiv.equivOfInverse T S hST hTS, hT_basis⟩

end C0Criterion

section C0BasisGreedy

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The canonical basis of `c₀` is `1`-greedy. -/
theorem c0Basis_isGreedyWith_one :
    IsGreedyWith (c0Basis 𝕜) 1 := by
  classical
  refine (isGreedyWith_iff (c0Basis 𝕜) 1).mpr ⟨le_rfl, fun x m A hA ↦ ?_⟩
  have hA' := (isGreedySet_iff (c0Basis 𝕜) x m A).mp hA
  rw [one_mul, sigmaError_def]
  refine le_csInf ⟨‖x‖, Finset.range m, fun _ ↦ 0, Finset.card_range m, by simp⟩
    fun _ ⟨B, a, hBcard, hr⟩ ↦ ?_
  rw [hr]
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun k ↦ ?_
  have hdiff : (x - finsetProj (c0Basis 𝕜) A x) k = if k ∈ A then 0 else x k := by
    simp only [FunLike.coe_sub, Pi.sub_apply, finsetProj_apply,
      ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      c0Basis_apply, c0Basis_coord, ZeroAtInftyContinuousMap.evalCLM_apply,
      ZeroAtInftyContinuousMap.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
    split_ifs <;> simp
  rw [hdiff]
  split_ifs with hkA
  · simp
  · by_cases hAB : A = B
    · subst hAB
      have hBeval : (x - ∑ n ∈ A, a n • c0Basis 𝕜 n) k = x k := by
        simp [c0Basis_apply, ZeroAtInftyContinuousMap.single_apply, Finset.sum_ite_eq, hkA]
      rw [← hBeval]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm _ k
    · have hne : (A \ B).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hAB (Finset.eq_of_subset_of_card_le hempty (by omega))
      obtain ⟨n₀, hn₀⟩ := hne
      obtain ⟨hn₀A, hn₀B⟩ := Finset.mem_sdiff.mp hn₀
      have hcoord_le : ‖x k‖ ≤ ‖x n₀‖ := by
        simpa [c0Basis_coord, ZeroAtInftyContinuousMap.evalCLM_apply] using hA'.2 n₀ hn₀A k hkA
      have hBeval : (x - ∑ n ∈ B, a n • c0Basis 𝕜 n) n₀ = x n₀ := by
        simp [c0Basis_apply, ZeroAtInftyContinuousMap.single_apply, Finset.sum_ite_eq, hn₀B]
      exact hcoord_le.trans (hBeval ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm _ n₀)

end C0BasisGreedy

section C0Criterion

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If `b` is equivalent to `c₀`, then `b` is greedy (hence almost greedy and partially greedy). -/
theorem IsEquivalentToC0.isGreedy {b : SchauderBasis 𝕜 X} (h : IsEquivalentToC0 b) :
    IsGreedy b := by
  have heq : b.IsEquivalent (c0Basis 𝕜) := (isEquivalentToC0_iff b).mp h
  let T := heq.equiv
  have hT : ∀ i : ℕ, T (b i) = c0Basis 𝕜 i := heq.equiv_apply_basis
  let C := max 1 (‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖)
  refine (isGreedy_iff b).mpr ⟨C, (isGreedyWith_iff b C).mpr ⟨le_max_left 1 _, fun x m A hA ↦ ?_⟩⟩
  have hA' := (isGreedySet_iff b x m A).mp hA
  have hTA : IsGreedySet (c0Basis 𝕜) (T x) m A := by
    refine (isGreedySet_iff (c0Basis 𝕜) (T x) m A).mpr ⟨hA'.1, fun n hn k hk ↦ ?_⟩
    rw [heq.coord_equiv n x, heq.coord_equiv k x]
    exact hA'.2 n hn k hk
  have hTproj : T (finsetProj b A x) = finsetProj (c0Basis 𝕜) A (T x) := by
    rw [finsetProj_apply, finsetProj_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hT, heq.coord_equiv]
  have h1 : ‖x - finsetProj b A x‖ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ *
      ‖T x - finsetProj (c0Basis 𝕜) A (T x)‖ := by
    have hsub : x - finsetProj b A x = T.symm (T x - finsetProj (c0Basis 𝕜) A (T x)) := by
      rw [← hTproj, ← map_sub, ContinuousLinearEquiv.symm_apply_apply]
    rw [hsub]
    exact (T.symm : C₀(ℕ, 𝕜) →L[𝕜] X).le_opNorm _
  have h2 := ((isGreedyWith_iff (c0Basis 𝕜) 1).mp (c0Basis_isGreedyWith_one 𝕜)).2 (T x) m A hTA
  rw [one_mul] at h2
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left 1 _)
  rw [sigmaError_def, mul_comm C, ← div_le_iff₀ hC_pos]
  refine le_csInf ⟨‖x‖, Finset.range m, fun _ ↦ 0, Finset.card_range m, by simp⟩
    fun _ ⟨B, a, hBcard, hr⟩ ↦ ?_
  rw [hr, div_le_iff₀ hC_pos, mul_comm _ C]
  have hsig : sigmaError (c0Basis 𝕜) m (T x) ≤ ‖T x - ∑ n ∈ B, a n • c0Basis 𝕜 n‖ := by
    rw [sigmaError_def]
    exact csInf_le ⟨0, fun _ ⟨_, _, _, hr'⟩ ↦ hr' ▸ norm_nonneg _⟩ ⟨B, a, hBcard, rfl⟩
  have hTdiff : T x - ∑ n ∈ B, a n • c0Basis 𝕜 n = T (x - ∑ n ∈ B, a n • b n) := by
    simp [map_sub, map_sum, map_smul, hT]
  have hnormT : ‖T x - ∑ n ∈ B, a n • c0Basis 𝕜 n‖ ≤
      ‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖ * ‖x - ∑ n ∈ B, a n • b n‖ := by
    rw [hTdiff]; exact (T : X →L[𝕜] C₀(ℕ, 𝕜)).le_opNorm _
  calc ‖x - finsetProj b A x‖
      ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖T x - finsetProj (c0Basis 𝕜) A (T x)‖ := h1
    _ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * sigmaError (c0Basis 𝕜) m (T x) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ *
          (‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖ * ‖x - ∑ n ∈ B, a n • b n‖) :=
        mul_le_mul_of_nonneg_left (hsig.trans hnormT) (norm_nonneg _)
    _ = (‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖) * ‖x - ∑ n ∈ B, a n • b n‖ :=
        by ring
    _ ≤ C * ‖x - ∑ n ∈ B, a n • b n‖ :=
        mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)

end C0Criterion

end Papers.arxiv_2205_06839
