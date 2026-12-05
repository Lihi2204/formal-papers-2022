module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, "Optimal General Factor
   Problem and Jump System Intersection", arXiv:2209.00779, https://arxiv.org/abs/2209.00779.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00779.LocalImprove

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.PiLex
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reachable Chains, Update Ratios, and Local-to-Global Optimality

Proves Section 3 (`lem:reachable`, `lem:updateratio`, `cor:optimality`) and Section 5
(`lem:updateratioweighted`, `cor:weightlocalopt`) of Yusuke Kobayashi,
*Optimal General Factor Problem and Jump System Intersection* (`arXiv:2209.00779`).

## Main results

- `exists_reachable_chain`: **Lemma 3.3 (`lem:reachable`, `main.tex:433-482`)**.
- `update_ratio_valuated`: **Lemma 5.2 (`lem:updateratioweighted`, `main.tex:1096-1113`)**.
- `update_ratio_linear`: **Lemma 3.4 (`lem:updateratio`, `main.tex:489-547`)**.
- `optimal_iff_local_optimal_valuated`: **Corollary 5.3 (`cor:weightlocalopt`,
  `main.tex:1119-1124`)**.
- `optimal_iff_local_optimal_linear`: **Corollary 3.5 (`cor:optimality`, `main.tex:554-559`)**.
-/

public section

namespace Papers.arxiv_2209_00779

section ReachableChain

variable {V : Type*} [Fintype V]

/-- Restricting a `2`-step decomposition `p` to `J \ I` (for `I ⊆ J`) yields a `2`-step
decomposition from `x + ∑_{i ∈ I} p_i` to `x + ∑_{i ∈ J} p_i`. -/
theorem isTwoStepDecomp_sub_diff {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) {I J : Finset (Fin ℓ)} (hIJ : I ⊆ J)
    (e : Fin (J \ I).card ≃ ↥(J \ I)) :
    IsTwoStepDecomp (x + ∑ i ∈ I, p i) (x + ∑ i ∈ J, p i) (fun r ↦ p (e r).val) := by
  have hsum : (x + ∑ i ∈ J, p i) - (x + ∑ i ∈ I, p i) = ∑ r : Fin (J \ I).card, p (e r).val := by
    have hsplit : ∑ i ∈ J \ I, p i + ∑ i ∈ I, p i = ∑ i ∈ J, p i := Finset.sum_sdiff hIJ
    have hbij : ∑ r : Fin (J \ I).card, p (e r).val = ∑ i ∈ J \ I, p i := by
      rw [Equiv.sum_comp e (fun s : ↥(J \ I) ↦ p s.val)]
      exact Finset.sum_coe_sort (J \ I) p
    rw [hbij]
    ext v
    have hv := congrFun hsplit v
    simp only [Pi.add_apply, Pi.sub_apply] at hv ⊢
    omega
  have hnorm : ∀ r, l1Norm (p (e r).val) = 2 := fun r ↦ hp.norm_eq (e r).val
  have hl1_le : l1Norm ((x + ∑ i ∈ J, p i) - (x + ∑ i ∈ I, p i)) ≤ 2 * (J \ I).card := by
    rw [hsum]
    calc
      l1Norm (∑ r : Fin (J \ I).card, p (e r).val) ≤
          ∑ r : Fin (J \ I).card, l1Norm (p (e r).val) := l1Norm_sum_le _ _
      _ = ∑ _r : Fin (J \ I).card, 2 := Finset.sum_congr rfl fun r _ ↦ hnorm r
      _ = 2 * (J \ I).card := by simp [Nat.mul_comm]
  have hl1_tri : l1Norm (∑ i ∈ J, p i) ≤
      l1Norm (∑ i ∈ I, p i) + l1Norm ((x + ∑ i ∈ J, p i) - (x + ∑ i ∈ I, p i)) := by
    have heq : ∑ i ∈ J, p i = ∑ i ∈ I, p i + ((x + ∑ i ∈ J, p i) - (x + ∑ i ∈ I, p i)) := by
      ext v; simp only [Pi.add_apply, Pi.sub_apply]; omega
    conv_lhs => rw [heq]
    exact l1Norm_add_le _ _
  have hJ_l1 := hp.l1Norm_partial J
  have hI_l1 := hp.l1Norm_partial I
  have hcard_sdiff : (J \ I).card = J.card - I.card := Finset.card_sdiff_of_subset hIJ
  have hcard_le : I.card ≤ J.card := Finset.card_le_card hIJ
  rw [isTwoStepDecomp_iff]
  refine ⟨hnorm, by omega, hsum⟩

/-- Single step of Lemma 3.3: when `dist_B(x, y) ≥ 2`, there is `I₁ ⊆ [ℓ]` with
`z₁ = x + ∑_{i ∈ I₁} p_i ∈ B` and `dist_B(x, z₁) = 2`. -/
private theorem exists_first_step_two {B : JumpBox V} {x y : V → ℤ} {ℓ : ℕ}
    {p : Fin ℓ → (V → ℤ)} (hx : B.mem x) (hy : B.mem y) (hdist : 2 ≤ B.dist x y)
    (hp : IsTwoStepDecomp x y p) :
    ∃ I₁ : Finset (Fin ℓ),
      B.mem (x + ∑ i ∈ I₁, p i) ∧ B.dist x (x + ∑ i ∈ I₁, p i) = 2 := by
  let s : V → Bool := JumpBox.orientSign x y
  have hgood0 : IsGoodPhi ((B.flip s).dist (JumpBox.flipVec s x)
      (JumpBox.flipVec s x + ∑ i ∈ (∅ : Finset (Fin ℓ)), JumpBox.flipVec s (p i)))
      ((B.flip s).defectCount
        (JumpBox.flipVec s x + ∑ i ∈ (∅ : Finset (Fin ℓ)), JumpBox.flipVec s (p i))) := by
    rw [Finset.sum_empty, add_zero, isGoodPhi_iff]
    left
    refine ⟨JumpBox.dist_self _ _, ((B.flip s).defectCount_eq_zero_iff _).mpr ?_⟩
    exact (B.mem_flip_iff s x).mpr hx
  obtain ⟨I₁, _, hmem', hdist'⟩ := claim_reachable_from_good
    ((B.mem_flip_iff s x).mpr hx) ((B.mem_flip_iff s y).mpr hy)
    (JumpBox.flipVec_orientSign_le x y) (by rw [B.dist_flip]; exact hdist)
    (JumpBox.isTwoStepDecomp_flipVec s hp) ∅ hgood0
  rw [← JumpBox.flipVec_sum, ← JumpBox.flipVec_add] at hmem' hdist'
  rw [B.mem_flip_iff] at hmem'
  rw [B.dist_flip] at hdist'
  exact ⟨I₁, hmem', hdist'⟩

/-- **Lemma 3.3 (`lem:reachable`, `main.tex:433-482`)**: Let `k ≥ 1`, `x, y ∈ B` with
`dist_B(x, y) = 2k`, and let `{p_1, …, p_ℓ}` be a `2`-step decomposition of `y - x`. Then there
exists a strictly increasing chain `∅ = I_0 ⊂ I_1 ⊂ ⋯ ⊂ I_k = [ℓ]` such that
`z_j := x + ∑_{i ∈ I_j} p_i ∈ B` and `dist_B(z_{j-1}, z_j) = 2` for every `j ∈ {1, …, k}`. -/
theorem exists_reachable_chain {B : JumpBox V} {x y : V → ℤ} {k ℓ : ℕ}
    {p : Fin ℓ → (V → ℤ)} (hk : 1 ≤ k) (hx : B.mem x) (hy : B.mem y)
    (hdist : B.dist x y = 2 * k) (hp : IsTwoStepDecomp x y p) :
    ∃ I : Fin (k + 1) → Finset (Fin ℓ),
      I 0 = ∅ ∧ I (Fin.last k) = Finset.univ ∧
      (∀ j : Fin k, I j.castSucc ⊂ I j.succ) ∧
      (∀ j : Fin k,
        B.mem (x + ∑ i ∈ I j.succ, p i) ∧
        B.dist (x + ∑ i ∈ I j.castSucc, p i) (x + ∑ i ∈ I j.succ, p i) = 2) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m generalizing x ℓ with
  | zero =>
    have hℓpos : 0 < ℓ := by
      by_contra h0
      have hℓ0 : ℓ = 0 := by omega
      have hxy : y = x := by
        have h1 := hp.l1Norm_eq
        rw [hℓ0, Nat.mul_zero] at h1
        have hsub : y - x = 0 := l1Norm_eq_zero_iff.mp h1
        ext v; have hv := congrFun hsub v; simp only [Pi.sub_apply, Pi.zero_apply] at hv; omega
      rw [hxy, B.dist_self] at hdist; omega
    let I : Fin 2 → Finset (Fin ℓ) := fun j ↦ if j = 0 then ∅ else Finset.univ
    refine ⟨I, by simp [I], by simp [I], fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      simp only [I, Fin.castSucc_zero, ↓reduceIte, Fin.succ_zero_eq_one,
        show (1 : Fin 2) ≠ 0 by decide]
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.empty_subset _, fun hemp ↦ ?_⟩
      have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓpos⟩, Finset.mem_univ _⟩
      exact hne.ne_empty hemp.symm
    · have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      simp only [I, Fin.castSucc_zero, ↓reduceIte, Fin.succ_zero_eq_one,
        show (1 : Fin 2) ≠ 0 by decide, Finset.sum_empty, add_zero]
      have hzy : x + ∑ i : Fin ℓ, p i = y := by
        ext v; have hv := congrFun hp.sum_eq v; simp only [Pi.add_apply, Pi.sub_apply] at hv ⊢
        omega
      rw [hzy]
      exact ⟨hy, hdist⟩
  | succ m ih =>
    obtain ⟨I₁, hmem₁, hdist₁⟩ := exists_first_step_two hx hy (by omega) hp
    set z₁ := x + ∑ i ∈ I₁, p i
    have hbet₁ : ∀ v, (x v ≤ z₁ v ∧ z₁ v ≤ y v) ∨ (y v ≤ z₁ v ∧ z₁ v ≤ x v) := fun v ↦ by
      have hb := hp.partial_between I₁ v
      rcases le_total (x v) (y v) with hle | hle
      · left; rwa [min_eq_left hle, max_eq_right hle] at hb
      · right; rwa [min_eq_right hle, max_eq_left hle] at hb
    have hdist_rem : B.dist z₁ y = 2 * (m + 1) := by
      have hadd := B.dist_add_of_between hbet₁
      omega
    have hI₁_ne : I₁ ≠ ∅ := by
      intro hemp
      have hzx : z₁ = x := by simp [z₁, hemp]
      rw [hzx, B.dist_self] at hdist₁; omega
    have hcompl_eq : (Finset.univ : Finset (Fin ℓ)) \ I₁ = I₁ᶜ := by ext i; simp
    let e : Fin (Finset.univ \ I₁).card ≃ ↥(Finset.univ \ I₁) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (Finset.univ \ I₁))).symm
    have hp' : IsTwoStepDecomp z₁ y (fun r ↦ p (e r).val) := by
      have h := isTwoStepDecomp_sub_diff hp (Finset.subset_univ I₁) e
      have hy_eq : x + ∑ i ∈ (Finset.univ : Finset (Fin ℓ)), p i = y := by
        ext v; have hv := congrFun hp.sum_eq v; simp only [Pi.add_apply, Pi.sub_apply] at hv ⊢
        omega
      rwa [hy_eq] at h
    obtain ⟨J, hJ0, hJlast, hJstrict, hJstep⟩ := ih hmem₁ hp' hdist_rem
    let emb : Fin (Finset.univ \ I₁).card ↪ Fin ℓ :=
      ⟨fun r ↦ (e r).val, fun r₁ r₂ h ↦ e.injective (Subtype.ext h)⟩
    have hemb : ∀ r, emb r = (e r).val := fun _ ↦ rfl
    let I : Fin (m + 3) → Finset (Fin ℓ) := Fin.cases ∅ (fun r ↦ I₁ ∪ (J r).map emb)
    have hdisj : ∀ r : Fin (m + 2), Disjoint I₁ ((J r).map emb) := fun r ↦ by
      rw [Finset.disjoint_right]
      intro i hi
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_sdiff.mp (e t).2).2
    have hsum_succ : ∀ r : Fin (m + 2),
        x + ∑ i ∈ I r.succ, p i = z₁ + ∑ t ∈ J r, p (e t).val := fun r ↦ by
      simp only [I, Fin.cases_succ]
      rw [Finset.sum_union (hdisj r), Finset.sum_map]
      ext v; simp only [z₁, hemb, Pi.add_apply, Finset.sum_apply]; omega
    refine ⟨I, rfl, ?_, ?_, ?_⟩
    · have hlast : (Fin.last (m + 2) : Fin (m + 3)) = (Fin.last (m + 1)).succ := rfl
      rw [hlast]
      simp only [I, Fin.cases_succ, hJlast]
      ext i
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
      by_cases hi : i ∈ I₁
      · exact Or.inl hi
      · right
        have hi_sd : i ∈ (Finset.univ : Finset (Fin ℓ)) \ I₁ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        exact ⟨e.symm ⟨i, hi_sd⟩, by rw [hemb]; simp⟩
    · intro j
      refine Fin.cases ?_ (fun r ↦ ?_) j
      · change ∅ ⊂ I₁ ∪ (J 0).map emb
        rw [hJ0, Finset.map_empty, Finset.union_empty]
        exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, hI₁_ne.symm⟩
      · have h1 : (r.succ : Fin (m + 2)).castSucc = (r.castSucc).succ := rfl
        rw [h1]
        simp only [I, Fin.cases_succ]
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.union_subset_union_right (Finset.map_subset_map.mpr (hJstrict r).subset),
          fun heq ↦ ?_⟩
        obtain ⟨t, ht_succ, ht_not⟩ := Finset.exists_of_ssubset (hJstrict r)
        have hmem_rhs : emb t ∈ I₁ ∪ (J r.succ).map emb :=
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨t, ht_succ, rfl⟩)
        rw [← heq] at hmem_rhs
        rcases Finset.mem_union.mp hmem_rhs with h_in | h_map
        · exact (Finset.mem_sdiff.mp (e t).2).2 h_in
        · obtain ⟨t', ht', heqt⟩ := Finset.mem_map.mp h_map
          exact ht_not (emb.injective heqt ▸ ht')
    · intro j
      refine Fin.cases ?_ (fun r ↦ ?_) j
      · have h1 : (0 : Fin (m + 2)).succ = (0 : Fin (m + 2)).succ := rfl
        rw [Fin.castSucc_zero, show (0 : Fin (m + 2)).succ = (0 : Fin (m + 2)).succ from rfl]
        rw [hsum_succ 0, hJ0, Finset.sum_empty, add_zero]
        simp only [I, Fin.cases_zero, Finset.sum_empty, add_zero]
        exact ⟨hmem₁, hdist₁⟩
      · have h1 : (r.succ : Fin (m + 2)).castSucc = (r.castSucc).succ := rfl
        rw [h1, hsum_succ r.castSucc, hsum_succ r.succ]
        exact hJstep r

end ReachableChain

section UpdateRatioAndLocalOptimality

variable {V : Type*} [Fintype V]

/-- Existence of a small positive tie-breaking perturbation `ε > 0` (`main.tex:502-503`, `1110`):
`ε * ℓ² < 1` and `∑_{i ∈ I} (g₀ i + ε) ≠ ∑_{i ∈ I'} (g₀ i + ε)` whenever `|I| ≠ |I'|`. -/
private theorem exists_tie_breaking_eps {ℓ : ℕ} (g₀ : Fin ℓ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε * (ℓ : ℝ) * (ℓ : ℝ) < 1 ∧
      ∀ I I' : Finset (Fin ℓ), I.card ≠ I'.card →
        ∑ i ∈ I, (g₀ i + ε) ≠ ∑ i ∈ I', (g₀ i + ε) := by
  classical
  let pairs : Finset (Finset (Fin ℓ) × Finset (Fin ℓ)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun q ↦ q.1.card ≠ q.2.card
  let rootOf : Finset (Fin ℓ) × Finset (Fin ℓ) → ℝ := fun q ↦
    (∑ i ∈ q.2, g₀ i - ∑ i ∈ q.1, g₀ i) / ((q.1.card : ℝ) - (q.2.card : ℝ))
  let bad : Finset ℝ :=
    insert (1 / ((ℓ : ℝ) * (ℓ : ℝ) + 1)) ((pairs.image rootOf).filter fun r ↦ 0 < r)
  have hbad_ne : bad.Nonempty := Finset.insert_nonempty _ _
  have hbad_pos : ∀ r ∈ bad, 0 < r := fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · positivity
    · exact (Finset.mem_filter.mp hr').2
  let m : ℝ := bad.min' hbad_ne
  have hm_pos : 0 < m := hbad_pos m (Finset.min'_mem bad hbad_ne)
  have hm_le_bound : m ≤ 1 / ((ℓ : ℝ) * (ℓ : ℝ) + 1) :=
    Finset.min'_le bad _ (Finset.mem_insert_self _ _)
  refine ⟨m / 2, by linarith, ?_, ?_⟩
  · have hpos_den : (0 : ℝ) < (ℓ : ℝ) * (ℓ : ℝ) + 1 := by positivity
    have hlt : m / 2 < 1 / ((ℓ : ℝ) * (ℓ : ℝ) + 1) := by linarith
    have hmul : (m / 2) * ((ℓ : ℝ) * (ℓ : ℝ) + 1) < 1 := by
      calc
        (m / 2) * ((ℓ : ℝ) * (ℓ : ℝ) + 1) <
            (1 / ((ℓ : ℝ) * (ℓ : ℝ) + 1)) * ((ℓ : ℝ) * (ℓ : ℝ) + 1) :=
          mul_lt_mul_of_pos_right hlt hpos_den
        _ = 1 := one_div_mul_cancel (ne_of_gt hpos_den)
    nlinarith
  · intro I I' hcard heq
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at heq
    have hdiff_ne : (I.card : ℝ) - (I'.card : ℝ) ≠ 0 := by
      intro h0
      have hcast : (I.card : ℝ) = (I'.card : ℝ) := sub_eq_zero.mp h0
      exact hcard (Nat.cast_injective hcast)
    have hroot : rootOf (I, I') = m / 2 := by
      dsimp only [rootOf]
      rw [div_eq_iff hdiff_ne]
      linarith
    have hmem_pairs : (I, I') ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hcard⟩
    have hmem_bad : m / 2 ∈ bad := by
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, by linarith⟩)
      exact Finset.mem_image.mpr ⟨(I, I'), hmem_pairs, hroot⟩
    have hle := Finset.min'_le bad (m / 2) hmem_bad
    linarith

/-- **Lemma 5.2 (`lem:updateratioweighted`, `main.tex:1096-1113`)**: Let `f : J → ℤ` satisfy
`(SBO-M-JUMP)`, let `x* ∈ J ∩ B` be an optimal solution, let `x ∈ J ∩ B` with `x ≠ x*`, and let
`x'` satisfy `f(z) ≤ f(x')` for all `z ∈ J ∩ B` with `dist_B(x, z) ≤ 2` (in particular, any
maximizer `x' ∈ J ∩ B` within `dist_B(x, x') ≤ 2`). Then
`f(x') - f(x) ≥ (2 / ‖x* - x‖₁) (f(x*) - f(x))`. -/
theorem update_ratio_valuated {B : JumpBox V} {J : Set (V → ℤ)} {f : (V → ℤ) → ℤ}
    (hf : IsSBOMJump J f) {xstar x x' : V → ℤ}
    (hxstar_J : xstar ∈ J) (hxstar_B : B.mem xstar)
    (hopt : ∀ z ∈ J, B.mem z → f z ≤ f xstar)
    (hx_J : x ∈ J) (hx_B : B.mem x) (hne : x ≠ xstar)
    (hx'_max : ∀ z ∈ J, B.mem z → B.dist x z ≤ 2 → f z ≤ f x') :
    (2 : ℝ) / (l1Norm (xstar - x) : ℝ) * ((f xstar : ℝ) - (f x : ℝ)) ≤
      (f x' : ℝ) - (f x : ℝ) := by
  classical
  have hopt_x : f x ≤ f xstar := hopt x hx_J hx_B
  have hSBO : IsSBOJumpSystem J := hf.isSBOJumpSystem
  obtain ⟨ℓ, p, g, hp, hI_bound, hfy⟩ := (isSBOMJump_iff.mp hf).2 x hx_J xstar hxstar_J
  have hl1_pos : 0 < l1Norm (xstar - x) := by
    by_contra h0
    have hz : l1Norm (xstar - x) = 0 := by omega
    have hsub : xstar - x = 0 := l1Norm_eq_zero_iff.mp hz
    apply hne
    ext v; have hv := congrFun hsub v; simp only [Pi.sub_apply, Pi.zero_apply] at hv; omega
  have hℓ_eq : l1Norm (xstar - x) = 2 * ℓ := hp.l1Norm_eq
  have hℓ_pos : 1 ≤ ℓ := by omega
  by_cases hdist_le : B.dist x xstar ≤ 2
  · -- Edge case `dist_B(x, x*) ≤ 2` (covers both `0` and `2`).
    have hfxstar_le : f xstar ≤ f x' := hx'_max xstar hxstar_J hxstar_B hdist_le
    have hratio_le : (2 : ℝ) / (l1Norm (xstar - x) : ℝ) ≤ 1 := by
      have h2le : (2 : ℝ) ≤ (l1Norm (xstar - x) : ℝ) := by
        exact_mod_cast (show 2 ≤ l1Norm (xstar - x) by omega)
      rw [div_le_one (by positivity)]
      exact h2le
    have hgap_nn : (0 : ℝ) ≤ (f xstar : ℝ) - (f x : ℝ) := by
      have : (f x : ℝ) ≤ (f xstar : ℝ) := by exact_mod_cast hopt_x
      linarith
    have h1 : (2 : ℝ) / (l1Norm (xstar - x) : ℝ) * ((f xstar : ℝ) - (f x : ℝ)) ≤
        1 * ((f xstar : ℝ) - (f x : ℝ)) := mul_le_mul_of_nonneg_right hratio_le hgap_nn
    have h2 : (f xstar : ℝ) ≤ (f x' : ℝ) := by exact_mod_cast hfxstar_le
    linarith
  · -- Main case `dist_B(x, x*) ≥ 4` (even by Lemma 2.1).
    have hev_dist : Even (B.dist x xstar) := by
      have hpar := B.parity_lemma (JumpBox.InBounds.of_mem hx_B) (JumpBox.InBounds.of_mem hxstar_B)
      have hqx : B.defectCount x = 0 := (B.defectCount_eq_zero_iff x).mpr hx_B
      have hqy : B.defectCount xstar = 0 := (B.defectCount_eq_zero_iff xstar).mpr hxstar_B
      rw [hqx, hqy, add_zero, add_zero, l1Norm_sub_comm, hℓ_eq] at hpar
      obtain ⟨r, hr⟩ := hpar
      exact ⟨r - ℓ, by omega⟩
    obtain ⟨k, hk_eq⟩ := hev_dist
    have hk_eq' : B.dist x xstar = 2 * k := by omega
    have hk_ge2 : 2 ≤ k := by omega
    let g₀ : Fin ℓ → ℝ := fun i ↦ g i - ((f xstar : ℝ) - (f x : ℝ)) / (ℓ : ℝ)
    obtain ⟨ε, hε_pos, hε_small, hε_tie⟩ := exists_tie_breaking_eps g₀
    let w : Fin ℓ → ℝ := fun i ↦ g₀ i + ε
    let IsValidChain : (Fin (k + 1) → Finset (Fin ℓ)) → Prop := fun I ↦
      I 0 = ∅ ∧ I (Fin.last k) = Finset.univ ∧
      (∀ j : Fin k, I j.castSucc ⊂ I j.succ) ∧
      (∀ j : Fin k, B.mem (x + ∑ i ∈ I j.succ, p i) ∧
        B.dist (x + ∑ i ∈ I j.castSucc, p i) (x + ∑ i ∈ I j.succ, p i) = 2)
    let chains : Finset (Fin (k + 1) → Finset (Fin ℓ)) := Finset.univ.filter IsValidChain
    have hchains_ne : chains.Nonempty := by
      obtain ⟨I, hI⟩ := exists_reachable_chain (by omega) hx_B hxstar_B hk_eq' hp
      exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩⟩
    let score : (Fin (k + 1) → Finset (Fin ℓ)) → Lex (Fin (k + 1) → ℝ) :=
      fun I ↦ toLex (fun j ↦ ∑ i ∈ I j, w i)
    obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image chains score hchains_ne
    obtain ⟨hI0, hIlast, hIstrict, hIstep⟩ := (Finset.mem_filter.mp hI_mem).2
    have hsum_w_univ : ∑ i : Fin ℓ, w i = (ℓ : ℝ) * ε := by
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
      calc
        ∑ i : Fin ℓ, w i = ∑ i : Fin ℓ, g i -
            ∑ _i : Fin ℓ, ((f xstar : ℝ) - (f x : ℝ)) / (ℓ : ℝ) + ∑ _i : Fin ℓ, ε := by
          simp only [w, g₀, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = ((f xstar : ℝ) - (f x : ℝ)) -
            (ℓ : ℝ) * (((f xstar : ℝ) - (f x : ℝ)) / (ℓ : ℝ)) + (ℓ : ℝ) * ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith
        _ = (ℓ : ℝ) * ε := by rw [mul_div_cancel₀ _ hℓ_ne]; ring
    have hw_last_pos : 0 < ∑ i ∈ I (Fin.last k), w i := by
      rw [hIlast, hsum_w_univ]; positivity
    have hw_zero : ∑ i ∈ I 0, w i = 0 := by rw [hI0, Finset.sum_empty]
    -- Find minimum `j < k` with `w(I j) < w(I (j+1))`.
    have hex_inc : ∃ j : ℕ, ∃ hj : j < k,
        ∑ i ∈ I ⟨j, by omega⟩, w i < ∑ i ∈ I ⟨j + 1, by omega⟩, w i := by
      by_contra hall
      push Not at hall
      have hdec : ∀ m (hm : m ≤ k), ∑ i ∈ I ⟨m, by omega⟩, w i ≤ ∑ i ∈ I 0, w i := by
        intro m
        induction m with
        | zero => intro _; exact le_rfl
        | succ m ihm =>
          intro hm
          exact (hall m (by omega)).trans (ihm (by omega))
      have hle := hdec k le_rfl
      have hlast_eq : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast_eq, hw_zero] at hle
      linarith
    let j₀ : ℕ := Nat.find hex_inc
    obtain ⟨hj₀_lt, hj₀_inc⟩ := Nat.find_spec hex_inc
    have hj₀_zero : j₀ = 0 := by
      by_contra hj₀_ne
      have hj₀_pos : 1 ≤ j₀ := by omega
      have hprev_ge : ∑ i ∈ I ⟨j₀, by omega⟩, w i ≤ ∑ i ∈ I ⟨j₀ - 1, by omega⟩, w i := by
        by_contra hlt
        push Not at hlt
        have hprev_eq : j₀ - 1 + 1 = j₀ := by omega
        exact Nat.find_min hex_inc (show j₀ - 1 < j₀ by omega)
          ⟨by omega, by simpa [hprev_eq] using hlt⟩
      let jm1 : Fin k := ⟨j₀ - 1, by omega⟩
      let jcur : Fin k := ⟨j₀, hj₀_lt⟩
      have hjm1_succ : jm1.succ = ⟨j₀, by omega⟩ := Fin.ext (by simp [jm1]; omega)
      have hjm1_cast : jm1.castSucc = ⟨j₀ - 1, by omega⟩ := rfl
      have hjcur_cast : jcur.castSucc = ⟨j₀, by omega⟩ := rfl
      have hjcur_succ : jcur.succ = ⟨j₀ + 1, by omega⟩ := rfl
      have hsub1 : I jm1.castSucc ⊂ I jm1.succ := hIstrict jm1
      have hsub2 : I jcur.castSucc ⊂ I jcur.succ := hIstrict jcur
      have hprev_ne : ∑ i ∈ I jm1.castSucc, w i ≠ ∑ i ∈ I jm1.succ, w i :=
        hε_tie _ _ (ne_of_lt (Finset.card_lt_card hsub1))
      have hprev_gt : ∑ i ∈ I ⟨j₀, by omega⟩, w i < ∑ i ∈ I ⟨j₀ - 1, by omega⟩, w i := by
        rw [hjm1_cast, hjm1_succ] at hprev_ne
        exact lt_of_le_of_ne hprev_ge hprev_ne.symm
      -- Apply Lemma 3.1 on `I (j₀ + 1) \ I (j₀ - 1)` from `z_{j₀ - 1}` to `z_{j₀ + 1}`.
      set z_lo := x + ∑ i ∈ I ⟨j₀ - 1, by omega⟩, p i
      set z_mid := x + ∑ i ∈ I ⟨j₀, by omega⟩, p i
      set z_hi := x + ∑ i ∈ I ⟨j₀ + 1, by omega⟩, p i
      have hmem_lo : B.mem z_lo := by
        by_cases hj1 : j₀ - 1 = 0
        · have heq0 : (⟨j₀ - 1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hj1
          rw [show z_lo = x by simp [z_lo, heq0, hI0]]
          exact hx_B
        · let jm2 : Fin k := ⟨j₀ - 2, by omega⟩
          have heq : jm2.succ = ⟨j₀ - 1, by omega⟩ := Fin.ext (by simp [jm2]; omega)
          dsimp only [z_lo]; rw [← heq]; exact (hIstep jm2).1
      have hmem_hi : B.mem z_hi := (hIstep jcur).1
      have hsub_lo_hi : I ⟨j₀ - 1, by omega⟩ ⊆ I ⟨j₀ + 1, by omega⟩ :=
        (hjm1_cast ▸ hsub1.subset).trans (hjm1_succ.symm ▸ hjcur_cast ▸ hsub2.subset)
      let Sdiff := I ⟨j₀ + 1, by omega⟩ \ I ⟨j₀ - 1, by omega⟩
      let e : Fin Sdiff.card ≃ ↥Sdiff := (Fintype.equivFinOfCardEq (by simp)).symm
      have hp_sub : IsTwoStepDecomp z_lo z_hi (fun r ↦ p (e r).val) :=
        isTwoStepDecomp_sub_diff hp hsub_lo_hi e
      have hmid_between : ∀ v, (z_lo v ≤ z_mid v ∧ z_mid v ≤ z_hi v) ∨
          (z_hi v ≤ z_mid v ∧ z_mid v ≤ z_lo v) := fun v ↦ by
        let M : Finset (Fin Sdiff.card) :=
          Finset.univ.filter fun r ↦ (e r).val ∈ I ⟨j₀, by omega⟩
        have hmid_eq : z_mid = z_lo + ∑ r ∈ M, p (e r).val := by
          have hsub_a : I ⟨j₀ - 1, by omega⟩ ⊆ I ⟨j₀, by omega⟩ := by
            simpa [hjm1_cast, hjm1_succ] using hsub1.subset
          have hsplit := Finset.sum_sdiff hsub_a (f := p)
          have hbij : ∑ r ∈ M, p (e r).val =
              ∑ i ∈ I ⟨j₀, by omega⟩ \ I ⟨j₀ - 1, by omega⟩, p i := by
            refine Finset.sum_bij (fun r _ ↦ (e r).val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro r hr
              exact Finset.mem_sdiff.mpr
                ⟨(Finset.mem_filter.mp hr).2, (Finset.mem_sdiff.mp (e r).2).2⟩
            · intro r₁ _ r₂ _ h; exact e.injective (Subtype.ext h)
            · intro i hi
              have hi_sd : i ∈ Sdiff := Finset.mem_sdiff.mpr
                ⟨(hjcur_cast ▸ hsub2.subset) (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
              exact ⟨e.symm ⟨i, hi_sd⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simpa using (Finset.mem_sdiff.mp hi).1⟩, by simp⟩
          rw [hbij]
          ext u
          have hu := congrFun hsplit u
          simp only [z_mid, z_lo, Pi.add_apply] at hu ⊢; omega
        rw [hmid_eq]
        have hb := hp_sub.partial_between M v
        rcases le_total (z_lo v) (z_hi v) with hle | hle
        · left; rwa [min_eq_left hle, max_eq_right hle] at hb
        · right; rwa [min_eq_right hle, max_eq_left hle] at hb
      have hdist_lo_hi : B.dist z_lo z_hi = 4 := by
        have hadd := B.dist_add_of_between hmid_between
        have hd1 : B.dist z_lo z_mid = 2 := by
          simpa [z_lo, z_mid, hjm1_cast, hjm1_succ] using (hIstep jm1).2
        have hd2 : B.dist z_mid z_hi = 2 := by
          simpa [z_mid, z_hi, hjcur_cast, hjcur_succ] using (hIstep jcur).2
        omega
      obtain ⟨K, hK_mem, hK_dist, hK_w⟩ :=
        local_improve hmem_lo hmem_hi hdist_lo_hi hp_sub (fun r ↦ w (e r).val)
      let emb : Fin Sdiff.card ↪ Fin ℓ :=
        ⟨fun r ↦ (e r).val, fun r₁ r₂ h ↦ e.injective (Subtype.ext h)⟩
      have hemb : ∀ r, emb r = (e r).val := fun _ ↦ rfl
      let K_set : Finset (Fin ℓ) := K.map emb
      have hK_sub_sd : K_set ⊆ Sdiff := fun i hi ↦ by
        obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi; exact (e r).2
      have hdisj_K : Disjoint (I ⟨j₀ - 1, by omega⟩) K_set :=
        Finset.disjoint_of_subset_right hK_sub_sd Finset.disjoint_sdiff
      let I'_mid : Finset (Fin ℓ) := I ⟨j₀ - 1, by omega⟩ ∪ K_set
      have hvec_mid : x + ∑ i ∈ I'_mid, p i = z_lo + ∑ r ∈ K, p (e r).val := by
        rw [Finset.sum_union hdisj_K, Finset.sum_map]
        ext v; simp only [z_lo, hemb, Pi.add_apply, Finset.sum_apply]
        omega
      have hmid'_between : ∀ v, (z_lo v ≤ (x + ∑ i ∈ I'_mid, p i) v ∧
            (x + ∑ i ∈ I'_mid, p i) v ≤ z_hi v) ∨
          (z_hi v ≤ (x + ∑ i ∈ I'_mid, p i) v ∧ (x + ∑ i ∈ I'_mid, p i) v ≤ z_lo v) := fun v ↦ by
        rw [hvec_mid]
        have hb := hp_sub.partial_between K v
        rcases le_total (z_lo v) (z_hi v) with hle | hle
        · left; rwa [min_eq_left hle, max_eq_right hle] at hb
        · right; rwa [min_eq_right hle, max_eq_left hle] at hb
      have hdist_mid'_hi : B.dist (x + ∑ i ∈ I'_mid, p i) z_hi = 2 := by
        have hadd := B.dist_add_of_between hmid'_between
        rw [hvec_mid] at hadd
        have h1 : B.dist z_lo (z_lo + ∑ r ∈ K, p (e r).val) = 2 := hK_dist
        have h2 : B.dist (z_lo + ∑ r ∈ K, p (e r).val) z_hi = 2 := by omega
        rwa [← hvec_mid] at h2
      have hss1 : I ⟨j₀ - 1, by omega⟩ ⊂ I'_mid := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
        have : x + ∑ i ∈ I'_mid, p i = z_lo := by rw [← heq]
        rw [hvec_mid] at this
        rw [this, B.dist_self] at hK_dist; omega
      have hss2 : I'_mid ⊂ I ⟨j₀ + 1, by omega⟩ := by
        have hsub : I'_mid ⊆ I ⟨j₀ + 1, by omega⟩ :=
          Finset.union_subset hsub_lo_hi (hK_sub_sd.trans Finset.sdiff_subset)
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
        have : x + ∑ i ∈ I'_mid, p i = z_hi := by rw [heq]
        rw [this, B.dist_self] at hdist_mid'_hi; omega
      let I' : Fin (k + 1) → Finset (Fin ℓ) :=
        fun r ↦ if r = ⟨j₀, by omega⟩ then I'_mid else I r
      have hI'_valid : I' ∈ chains := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · have h0ne : (0 : Fin (k + 1)) ≠ ⟨j₀, by omega⟩ := fun h ↦ hj₀_ne (congrArg Fin.val h).symm
          simp [I', h0ne, hI0]
        · have hlastne : (Fin.last k : Fin (k + 1)) ≠ ⟨j₀, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [I', hlastne, hIlast]
        · intro j
          dsimp only [I']
          by_cases h1 : j.castSucc = ⟨j₀, by omega⟩
          · have h2 : j.succ ≠ ⟨j₀, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h1; have := congrArg Fin.val h; simp at *; omega
            have h3 : j.succ = ⟨j₀ + 1, by omega⟩ := Fin.ext (by
              have := congrArg Fin.val h1; simp at *; omega)
            simp only [h1, h2, ↓reduceIte]; rw [h3]; exact hss2
          · by_cases h2 : j.succ = ⟨j₀, by omega⟩
            · have h3 : j.castSucc = ⟨j₀ - 1, by omega⟩ := Fin.ext (by
                have := congrArg Fin.val h2; simp at *; omega)
              simp only [h1, h2, ↓reduceIte]; rw [h3]; exact hss1
            · simp only [h1, h2, ↓reduceIte]; exact hIstrict j
        · intro j
          dsimp only [I']
          by_cases h1 : j.castSucc = ⟨j₀, by omega⟩
          · have h2 : j.succ ≠ ⟨j₀, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h1; have := congrArg Fin.val h; simp at *; omega
            have h3 : j.succ = ⟨j₀ + 1, by omega⟩ := Fin.ext (by
              have := congrArg Fin.val h1; simp at *; omega)
            simp only [h1, h2, ↓reduceIte]; rw [h3]
            exact ⟨hmem_hi, hdist_mid'_hi⟩
          · by_cases h2 : j.succ = ⟨j₀, by omega⟩
            · have h3 : j.castSucc = ⟨j₀ - 1, by omega⟩ := Fin.ext (by
                have := congrArg Fin.val h2; simp at *; omega)
              simp only [h1, h2, ↓reduceIte]; rw [h3]
              exact ⟨by rw [hvec_mid]; exact hK_mem, by rw [hvec_mid]; exact hK_dist⟩
            · simp only [h1, h2, ↓reduceIte]; exact hIstep j
      -- Compute `w(I'_mid) > w(I j₀)`, contradicting lexicographic maximality of `I`.
      have hw_K_eq : ∑ i ∈ K_set, w i = ∑ r ∈ K, w (e r).val := by simp [K_set, hemb]
      have hw_sd_eq : ∑ r : Fin Sdiff.card, w (e r).val =
          ∑ i ∈ I ⟨j₀ + 1, by omega⟩, w i - ∑ i ∈ I ⟨j₀ - 1, by omega⟩, w i := by
        have hbij : ∑ r : Fin Sdiff.card, w (e r).val = ∑ i ∈ Sdiff, w i := by
          rw [Equiv.sum_comp e (fun s : ↥Sdiff ↦ w s.val)]; exact Finset.sum_coe_sort Sdiff w
        have hsplit := Finset.sum_sdiff hsub_lo_hi (f := w)
        linarith
      have hw_mid'_gt : ∑ i ∈ I ⟨j₀, by omega⟩, w i < ∑ i ∈ I'_mid, w i := by
        rw [Finset.sum_union hdisj_K, hw_K_eq]
        rw [hw_sd_eq] at hK_w
        rcases le_total 0 (∑ i ∈ I ⟨j₀ + 1, by omega⟩, w i - ∑ i ∈ I ⟨j₀ - 1, by omega⟩, w i)
            with h0 | h0
        · rw [min_eq_left h0] at hK_w; linarith
        · rw [min_eq_right h0] at hK_w; linarith
      have hlex_lt : score I < score I' := by
        refine ⟨⟨j₀, by omega⟩, fun r hr ↦ ?_, ?_⟩
        · have hne_r : r ≠ ⟨j₀, by omega⟩ := ne_of_lt hr
          simp [score, I', hne_r]
        · simp [score, I', hw_mid'_gt]
      exact not_le_of_gt hlex_lt (hI_max I' hI'_valid)
    -- Thus `j₀ = 0`, so `0 = w(I 0) < w(I 1)`.
    have hI1_w_pos : 0 < ∑ i ∈ I ⟨1, by omega⟩, w i := by
      have h1 : (⟨j₀, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hj₀_zero
      have h2 : (⟨j₀ + 1, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ := Fin.ext (by
        simp [hj₀_zero])
      rw [h1, h2, hw_zero] at hj₀_inc
      exact hj₀_inc
    let I₁ : Finset (Fin ℓ) := I ⟨1, by omega⟩
    have hI1_card_ge1 : 1 ≤ I₁.card := by
      have hss : I 0 ⊂ I₁ := by
        have := hIstrict ⟨0, by omega⟩
        simpa [I₁] using this
      rw [hI0] at hss
      have hlt := Finset.card_lt_card hss
      rw [Finset.card_empty] at hlt
      exact hlt
    have hI1_card_le : I₁.card ≤ ℓ := by
      calc
        I₁.card ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ I₁
        _ = ℓ := Fintype.card_fin ℓ
    set z₁ := x + ∑ i ∈ I₁, p i
    obtain ⟨hz1_J, hz1_f⟩ := hI_bound I₁
    have hz1_B_dist : B.mem z₁ ∧ B.dist x z₁ = 2 := by
      have h := hIstep ⟨0, by omega⟩
      simpa [z₁, I₁, hI0] using h
    have hz1_le_x' : f z₁ ≤ f x' := hx'_max z₁ hz1_J hz1_B_dist.1 (by omega)
    -- Convert `0 < w(I₁)` into integer inequality `ℓ * (f z₁ - f x) ≥ (f x* - f x) * |I₁|`.
    have hw_expand : ∑ i ∈ I₁, w i =
        ∑ i ∈ I₁, g i - (((f xstar : ℝ) - (f x : ℝ)) / (ℓ : ℝ)) * (I₁.card : ℝ) +
          (I₁.card : ℝ) * ε := by
      simp only [w, g₀, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul]
      ring
    have hreal_ineq : ((f xstar : ℝ) - (f x : ℝ)) * (I₁.card : ℝ) - (ℓ : ℝ) * ((I₁.card : ℝ) * ε) <
        (ℓ : ℝ) * ((f z₁ : ℝ) - (f x : ℝ)) := by
      have hℓ_pos_r : (0 : ℝ) < (ℓ : ℝ) := by positivity
      have h1 : 0 < ((f z₁ : ℝ) - (f x : ℝ)) -
          (((f xstar : ℝ) - (f x : ℝ)) / (ℓ : ℝ)) * (I₁.card : ℝ) + (I₁.card : ℝ) * ε := by
        linarith
      have h2 := mul_lt_mul_of_pos_left h1 hℓ_pos_r
      rw [mul_zero] at h2
      have hcancel : (ℓ : ℝ) * ((((f xstar : ℝ) - (f x : ℝ)) / (ℓ : ℝ)) * (I₁.card : ℝ)) =
          ((f xstar : ℝ) - (f x : ℝ)) * (I₁.card : ℝ) := by
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hℓ_pos_r)]
      linarith
    have hpert_lt_one : (ℓ : ℝ) * ((I₁.card : ℝ) * ε) < 1 := by
      have hcle : (I₁.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hI1_card_le
      have hle : (ℓ : ℝ) * ((I₁.card : ℝ) * ε) ≤ ε * (ℓ : ℝ) * (ℓ : ℝ) := by
        have h1 : (I₁.card : ℝ) * ε ≤ (ℓ : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hcle (le_of_lt hε_pos)
        have h2 : (ℓ : ℝ) * ((I₁.card : ℝ) * ε) ≤ (ℓ : ℝ) * ((ℓ : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      linarith
    have hint_gt :
        (-1 : ℝ) < (((ℓ : ℤ) * (f z₁ - f x) - (f xstar - f x) * (I₁.card : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    have hint_ge_zero : (0 : ℤ) ≤ (ℓ : ℤ) * (f z₁ - f x) - (f xstar - f x) * (I₁.card : ℤ) := by
      have hlt_int : (-1 : ℤ) < (ℓ : ℤ) * (f z₁ - f x) - (f xstar - f x) * (I₁.card : ℤ) := by
        exact_mod_cast hint_gt
      omega
    have hint_real : ((f xstar : ℝ) - (f x : ℝ)) * (I₁.card : ℝ) ≤
        (ℓ : ℝ) * ((f z₁ : ℝ) - (f x : ℝ)) := by
      have h0 : (0 : ℝ) ≤ (((ℓ : ℤ) * (f z₁ - f x) - (f xstar - f x) * (I₁.card : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hint_ge_zero
      push_cast at h0; linarith
    have hcard_ge : (1 : ℝ) ≤ (I₁.card : ℝ) := by exact_mod_cast hI1_card_ge1
    have hgap_nn : (0 : ℝ) ≤ (f xstar : ℝ) - (f x : ℝ) := by
      have : (f x : ℝ) ≤ (f xstar : ℝ) := by exact_mod_cast hopt_x
      linarith
    have hstep1 : (f xstar : ℝ) - (f x : ℝ) ≤ (ℓ : ℝ) * ((f z₁ : ℝ) - (f x : ℝ)) := by
      calc
        (f xstar : ℝ) - (f x : ℝ) = ((f xstar : ℝ) - (f x : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((f xstar : ℝ) - (f x : ℝ)) * (I₁.card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_ge hgap_nn
        _ ≤ (ℓ : ℝ) * ((f z₁ : ℝ) - (f x : ℝ)) := hint_real
    have hfx_le : (f z₁ : ℝ) ≤ (f x' : ℝ) := by exact_mod_cast hz1_le_x'
    have hstep2 : (f xstar : ℝ) - (f x : ℝ) ≤ (ℓ : ℝ) * ((f x' : ℝ) - (f x : ℝ)) := by
      have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
      calc
        (f xstar : ℝ) - (f x : ℝ) ≤ (ℓ : ℝ) * ((f z₁ : ℝ) - (f x : ℝ)) := hstep1
        _ ≤ (ℓ : ℝ) * ((f x' : ℝ) - (f x : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hℓ_nn
    have hl1_cast : (l1Norm (xstar - x) : ℝ) = 2 * (ℓ : ℝ) := by exact_mod_cast hℓ_eq
    rw [hl1_cast]
    have hℓ_pos_r : (0 : ℝ) < (ℓ : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ))]
    linarith

/-- **Lemma 3.4 (`lem:updateratio`, `main.tex:489-547`)**: Linear objective specialization of
Lemma 5.2 for a jump system `J` with `(SBO-JUMP)`. -/
theorem update_ratio_linear {B : JumpBox V} {J : Set (V → ℤ)} (hJ : IsSBOJumpSystem J)
    (c : V → ℤ) {xstar x x' : V → ℤ}
    (hxstar_J : xstar ∈ J) (hxstar_B : B.mem xstar)
    (hopt : ∀ z ∈ J, B.mem z → dotInt c z ≤ dotInt c xstar)
    (hx_J : x ∈ J) (hx_B : B.mem x) (hne : x ≠ xstar)
    (hx'_max : ∀ z ∈ J, B.mem z → B.dist x z ≤ 2 → dotInt c z ≤ dotInt c x') :
    (2 : ℝ) / (l1Norm (xstar - x) : ℝ) * ((dotInt c xstar : ℝ) - (dotInt c x : ℝ)) ≤
      (dotInt c x' : ℝ) - (dotInt c x : ℝ) :=
  update_ratio_valuated (hJ.isSBOMJump_dotInt c) hxstar_J hxstar_B hopt hx_J hx_B hne hx'_max

omit [Fintype V] in
/-- The set of lattice points inside a finite `JumpBox` is finite. -/
theorem JumpBox.finite_carrier [Finite V] (B : JumpBox V) : {z : V → ℤ | B.mem z}.Finite := by
  have heq : {z : V → ℤ | B.mem z} = Set.univ.pi fun v ↦ (B.sets v : Set ℤ) := by
    ext z; simp [JumpBox.mem_iff]
  rw [heq]
  exact Set.Finite.pi fun v ↦ (B.sets v).finite_toSet

/-- **Corollary 5.3 (`cor:weightlocalopt`, `main.tex:1119-1124`)**: Under `(SBO-M-JUMP)`, a feasible
solution `x ∈ J ∩ B` maximizes `f` globally on `J ∩ B` if and only if it maximizes `f` locally
within `dist_B(x, x') ≤ 2`. -/
theorem optimal_iff_local_optimal_valuated {B : JumpBox V} {J : Set (V → ℤ)}
    {f : (V → ℤ) → ℤ} (hf : IsSBOMJump J f) {x : V → ℤ} (hx_J : x ∈ J) (hx_B : B.mem x) :
    (∀ z ∈ J, B.mem z → f z ≤ f x) ↔
      (∀ x' ∈ J, B.mem x' → B.dist x x' ≤ 2 → f x' ≤ f x) := by
  constructor
  · intro hglob x' hx'_J hx'_B _; exact hglob x' hx'_J hx'_B
  · intro hloc
    let S : Set (V → ℤ) := J ∩ {z : V → ℤ | B.mem z}
    have hS_fin : S.Finite := B.finite_carrier.subset Set.inter_subset_right
    have hS_ne : S.Nonempty := ⟨x, hx_J, hx_B⟩
    obtain ⟨xstar, hxstar_S, hxstar_opt⟩ :=
      Finset.exists_max_image hS_fin.toFinset f ⟨x, hS_fin.mem_toFinset.mpr ⟨hx_J, hx_B⟩⟩
    have hxstar_mem : xstar ∈ S := hS_fin.mem_toFinset.mp hxstar_S
    have hopt : ∀ z ∈ J, B.mem z → f z ≤ f xstar := fun z hzJ hzB ↦
      hxstar_opt z (hS_fin.mem_toFinset.mpr ⟨hzJ, hzB⟩)
    intro z hzJ hzB
    by_cases hxeq : x = xstar
    · rw [hxeq]; exact hopt z hzJ hzB
    · have hratio := update_ratio_valuated hf hxstar_mem.1 hxstar_mem.2 hopt hx_J hx_B hxeq hloc
      have hl1_pos : (0 : ℝ) < (l1Norm (xstar - x) : ℝ) := by
        have hpos : 0 < l1Norm (xstar - x) := by
          by_contra h0
          have hz : l1Norm (xstar - x) = 0 := by omega
          have hsub : xstar - x = 0 := l1Norm_eq_zero_iff.mp hz
          apply hxeq; ext v; have hv := congrFun hsub v
          simp only [Pi.sub_apply, Pi.zero_apply] at hv; omega
        exact_mod_cast hpos
      have hdiv_pos : (0 : ℝ) < (2 : ℝ) / (l1Norm (xstar - x) : ℝ) := by positivity
      have hle_r : (f xstar : ℝ) ≤ (f x : ℝ) := by
        have hmul : (2 : ℝ) / (l1Norm (xstar - x) : ℝ) * ((f xstar : ℝ) - (f x : ℝ)) ≤ 0 := by
          linarith
        have hsub : (f xstar : ℝ) - (f x : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hmul hdiv_pos
        linarith
      have hle_z : f xstar ≤ f x := by exact_mod_cast hle_r
      exact (hopt z hzJ hzB).trans hle_z

/-- **Corollary 3.5 (`cor:optimality`, `main.tex:554-559`)**: Under `(SBO-JUMP)`, a feasible
solution `x ∈ J ∩ B` maximizes `cᵀ x` globally on `J ∩ B` if and only if it maximizes `cᵀ x`
locally within `dist_B(x, x') ≤ 2`. -/
theorem optimal_iff_local_optimal_linear {B : JumpBox V} {J : Set (V → ℤ)}
    (hJ : IsSBOJumpSystem J) (c : V → ℤ) {x : V → ℤ} (hx_J : x ∈ J) (hx_B : B.mem x) :
    (∀ z ∈ J, B.mem z → dotInt c z ≤ dotInt c x) ↔
      (∀ x' ∈ J, B.mem x' → B.dist x x' ≤ 2 → dotInt c x' ≤ dotInt c x) :=
  optimal_iff_local_optimal_valuated (hJ.isSBOMJump_dotInt c) hx_J hx_B

end UpdateRatioAndLocalOptimality

end Papers.arxiv_2209_00779
