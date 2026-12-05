module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Hájek, Andrés Quilis, "A complete
   metric space without non-trivial separable Lipschitz retracts", arXiv:2206.10279,
   https://arxiv.org/abs/2206.10279, DOI: https://doi.org/10.1016/j.jfa.2023.109941. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10279.Skein.Threads

/-!
# First Reduction: Subspaces of `Sk(ω₁)` with Isolated Points

This module formalizes Section 4.2 of Petr Hájek and Andrés Quilis, *A complete metric space
without non-trivial separable Lipschitz retracts* (`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`).

We prove that any two points of $\mathrm{Sk}(\omega_1)$ can be joined by a finite chain with step
length at most $1 / 2$ (Lemma `\label{chaininmainspace}`), and deduce that no closed subset
$S \subseteq \mathrm{Sk}(\omega_1)$ with at least two points and an isolated point can be a
Lipschitz retract of $\mathrm{Sk}(\omega_1)$ (Proposition `\label{firstreduction}`). Consequently,
every non-trivial closed Lipschitz retract of $\mathrm{Sk}(\omega_1)$ has no isolated points.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `exists_chain_dist_le_half`: any two points of `SkOmega1` are joined by a finite chain with
  consecutive distances at most `1 / 2` (Lemma `\label{chaininmainspace}`).
- `not_exists_lipschitz_retraction_of_isolated`: a closed subset `S ⊆ SkOmega1` with at least two
  points and an isolated point is not a Lipschitz retract of `SkOmega1`
  (Proposition `\label{firstreduction}`).
- `exists_ne_mem_ball_of_lipschitz_retraction`: every non-trivial closed Lipschitz retract of
  `SkOmega1` has no isolated points.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 4.2 (`\label{chaininmainspace}`, lines 903–912): `exists_chain_dist_le_half`.
  - Section 4.2 (`\label{firstreduction}`, lines 916–928):
    `not_exists_lipschitz_retraction_of_isolated`, `exists_ne_mem_ball_of_lipschitz_retraction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_10279

open Metric Set
open scoped NNReal Ordinal

/-! ### Finite `1 / 2`-Chains in `Sk(ω₁)` -/

private theorem exists_lt_skOrd_dist_le_half {u : SkOmega1} (hu : 0 < skOrd u) :
    ∃ v : SkOmega1, skOrd v < skOrd u ∧ dist u v ≤ 1 / 2 := by
  by_cases hs : ∃ lam : Ordinal.{0}, skOrd u = Order.succ lam
  · obtain ⟨lam, hlam_eq⟩ := hs
    have hlam : lam < omega1 := (Order.lt_succ lam).trans (hlam_eq ▸ skOrd_lt_omega1 u)
    have hu_gen : u ∈ skGen (Order.succ lam) := hlam_eq ▸ mem_skGen_skOrd u
    obtain ⟨i, γ, hu_int⟩ := exists_pairThread_of_mem_skGen hlam hu_gen
    obtain ⟨t, -, -, ht_eq⟩ := (mem_pairThreadInterior_iff hlam i γ).mp hu_int
    have hmin := min_dist_pairAnchors_le_one_half hlam i γ t
    rw [ht_eq] at hmin
    rcases min_le_iff.mp hmin with hA | hB
    · refine ⟨skPairA hlam i, ?_, hA⟩
      exact (skOrd_le_iff.mpr (skPairA_mem_skSub hlam i)).trans_lt (hlam_eq ▸ Order.lt_succ lam)
    · refine ⟨skPairB hlam i, ?_, hB⟩
      exact (skOrd_le_iff.mpr (skPairB_mem_skSub hlam i)).trans_lt (hlam_eq ▸ Order.lt_succ lam)
  · have hlim : Order.IsSuccLimit (skOrd u) :=
      Order.isSuccLimit_iff_of_orderBot.mpr ⟨hu.ne',
        Order.isSuccPrelimit_of_succ_ne fun α hα ↦ hs ⟨α, hα.symm⟩⟩
    have hu_cl : u ∈ closure (⋃ α : Set.Iio (skOrd u), skSub α.1) := by
      rw [← skSub_eq_closure_iUnion_of_isSuccLimit hlim (skOrd_lt_omega1 u).le]
      exact mem_skSub_skOrd u
    obtain ⟨v, hv_union, hv_dist⟩ := Metric.mem_closure_iff.mp hu_cl (1 / 2) (by norm_num)
    obtain ⟨⟨α, hα⟩, hvα⟩ := mem_iUnion.mp hv_union
    exact ⟨v, (skOrd_le_iff.mpr hvα).trans_lt hα, hv_dist.le⟩

/-- Any two points `p, q ∈ Sk(ω₁)` can be joined by a finite chain `x : Fin (n + 1) → Sk(ω₁)`
with `x 0 = p`, `x (Fin.last n) = q`, and `dist (x k) (x (k + 1)) ≤ 1 / 2` for every step
(Lemma `\label{chaininmainspace}`). -/
theorem exists_chain_dist_le_half (p q : SkOmega1) :
    ∃ (n : ℕ) (x : Fin (n + 1) → SkOmega1),
      x 0 = p ∧ x (Fin.last n) = q ∧
      ∀ k : Fin n, dist (x k.castSucc) (x k.succ) ≤ 1 / 2 := by
  suffices h : ∀ β : Ordinal.{0}, ∀ a b : SkOmega1, max (skOrd a) (skOrd b) = β →
      ∃ (n : ℕ) (x : Fin (n + 1) → SkOmega1),
        x 0 = a ∧ x (Fin.last n) = b ∧
        ∀ k : Fin n, dist (x k.castSucc) (x k.succ) ≤ 1 / 2 by
    exact h (max (skOrd p) (skOrd q)) p q rfl
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
  intro a b hβ
  by_cases hβ0 : β = 0
  · subst hβ0
    have ha0 : a ∈ skSub 0 := skOrd_le_iff.mp (hβ ▸ le_max_left (skOrd a) (skOrd b))
    have hb0 : b ∈ skSub 0 := skOrd_le_iff.mp (hβ ▸ le_max_right (skOrd a) (skOrd b))
    rw [skSub_zero] at ha0 hb0
    have hab : dist a b ≤ 1 / 2 := by
      rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl
      · simp
      · exact dist_anchorA_sk_anchorB_sk.le
      · rw [dist_comm]; exact dist_anchorA_sk_anchorB_sk.le
      · simp
    refine ⟨1, fun j ↦ if j.1 = 0 then a else b, by simp, by simp, fun k ↦ ?_⟩
    have hk0 : k.1 = 0 := Nat.lt_one_iff.mp k.2
    simpa [hk0] using hab
  · have hβ_pos : 0 < β := pos_iff_ne_zero.mpr hβ0
    have hstep : ∀ u : SkOmega1, skOrd u ≤ β →
        ∃ u' : SkOmega1, skOrd u' < β ∧ dist u u' ≤ 1 / 2 := fun u hu ↦ by
      rcases eq_or_lt_of_le hu with rfl | hlt
      · exact exists_lt_skOrd_dist_le_half hβ_pos
      · exact ⟨u, hlt, by simp⟩
    obtain ⟨a', ha'_ord, ha'_dist⟩ := hstep a (hβ ▸ le_max_left (skOrd a) (skOrd b))
    obtain ⟨b', hb'_ord, hb'_dist⟩ := hstep b (hβ ▸ le_max_right (skOrd a) (skOrd b))
    obtain ⟨n, y, hy0, hyn, hydist⟩ :=
      ih (max (skOrd a') (skOrd b')) (max_lt ha'_ord hb'_ord) a' b' rfl
    let x : Fin (n + 2 + 1) → SkOmega1 := fun j ↦
      if j.1 = 0 then a
      else if j.1 = n + 2 then b
      else y ⟨min (j.1 - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    refine ⟨n + 2, x, by simp [x], by simp [x], fun k ↦ ?_⟩
    by_cases hk0 : k.1 = 0
    · have hx1 : x k.castSucc = a := by simp only [x, Fin.val_castSucc, hk0, ↓reduceIte]
      have hx2 : x k.succ = a' := by
        have h1 : k.succ.1 = 1 := by simp [hk0]
        simp only [x, h1, Nat.one_ne_zero, ↓reduceIte, show (1 : ℕ) ≠ n + 2 by omega]
        exact hy0
      rw [hx1, hx2]
      exact ha'_dist
    · by_cases hklast : k.1 = n + 1
      · have hx1 : x k.castSucc = b' := by
          have h1 : k.castSucc.1 = n + 1 := by simp [hklast]
          simp only [x, h1, show n + 1 ≠ 0 by omega, ↓reduceIte, show n + 1 ≠ n + 2 by omega]
          have hfin : (⟨min (n + 1 - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) =
              Fin.last n := by
            ext; simp
          rw [hfin, hyn]
        have hx2 : x k.succ = b := by
          have h2 : k.succ.1 = n + 2 := by simp [hklast]
          simp only [x, h2, show n + 2 ≠ 0 by omega, ↓reduceIte]
        rw [hx1, hx2, dist_comm]
        exact hb'_dist
      · have hk_lt : k.1 - 1 < n := by omega
        let j : Fin n := ⟨k.1 - 1, hk_lt⟩
        have hx1 : x k.castSucc = y j.castSucc := by
          have h1 : k.castSucc.1 = k.1 := rfl
          simp only [x, h1, hk0, ↓reduceIte, show k.1 ≠ n + 2 by omega]
          congr 1
          ext
          simp only [j, Fin.val_castSucc]
          exact min_eq_left (by omega)
        have hx2 : x k.succ = y j.succ := by
          have h2 : k.succ.1 = k.1 + 1 := rfl
          simp only [x, h2, show k.1 + 1 ≠ 0 by omega, ↓reduceIte,
            show k.1 + 1 ≠ n + 2 by omega]
          congr 1
          ext
          simp only [j, Fin.val_succ]
          have hmin : min (k.1 + 1 - 1) n = k.1 := min_eq_left (by omega)
          omega
        rw [hx1, hx2]
        exact hydist j

/-! ### Non-Existence of Lipschitz Retractions with Isolated Points -/

/-- A closed subset `S ⊆ Sk(ω₁)` with at least two points and an isolated point `p ∈ S` cannot
be a Lipschitz retract of `Sk(ω₁)` (Proposition `\label{firstreduction}`). -/
theorem not_exists_lipschitz_retraction_of_isolated {S : Set SkOmega1}
    (hS_closed : IsClosed S) {p : SkOmega1} (hp : p ∈ S)
    (hS_nontriv : ∃ q ∈ S, q ≠ p)
    (hp_iso : IsOpen ({⟨p, hp⟩} : Set S)) :
    ¬ ∃ (K : ℝ≥0) (R : SkOmega1 → SkOmega1),
      LipschitzWith K R ∧ (∀ x, R x ∈ S) ∧ (∀ x ∈ S, R x = x) := by
  rintro ⟨K, R, hR_lip, hR_mem, hR_fix⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hp_iso ⟨p, hp⟩ rfl
  have hsep_p : ∀ y ∈ S, y ≠ p → ε ≤ dist p y := fun y hy hy_ne ↦ by
    by_contra! hlt
    have hmem : (⟨y, hy⟩ : S) ∈ Metric.ball (⟨p, hp⟩ : S) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]
      exact hlt
    exact hy_ne (congrArg Subtype.val (hball hmem))
  have hS₂_eq : S \ {p} = S ∩ (Metric.ball p ε)ᶜ := by
    ext y
    constructor
    · rintro ⟨hyS, hy_ne⟩
      refine ⟨hyS, fun hy_ball ↦ ?_⟩
      rw [Metric.mem_ball, dist_comm] at hy_ball
      exact not_lt_of_ge (hsep_p y hyS hy_ne) hy_ball
    · rintro ⟨hyS, hy_not_ball⟩
      refine ⟨hyS, fun hy_eq ↦ ?_⟩
      rw [mem_singleton_iff.mp hy_eq] at hy_not_ball
      exact hy_not_ball (Metric.mem_ball_self hε)
  have hS₂_closed : IsClosed (S \ {p}) := by
    rw [hS₂_eq]
    exact hS_closed.inter Metric.isOpen_ball.isClosed_compl
  obtain ⟨q, hqS, hqp⟩ := hS_nontriv
  have hK_pos : (0 : ℝ) < K := by
    have hdpq : 0 < dist p q := dist_pos.mpr hqp.symm
    have hlip := hR_lip.dist_le_mul p q
    rw [hR_fix p hp, hR_fix q hqS] at hlip
    by_contra! hK
    nlinarith [K.coe_nonneg]
  obtain ⟨n, x, hx0, hxn, hx_dist⟩ := exists_chain_dist_le_half p q
  have hn_pos : 0 < n := by
    by_contra! hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_le_zero hn0
    subst hn_eq
    exact hqp (hxn.symm.trans hx0)
  have hex : ∃ k : ℕ, ∃ hk : k < n, R (x ⟨k + 1, Nat.succ_lt_succ hk⟩) ≠ p := by
    refine ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one, ?_⟩
    have hlast : (⟨n - 1 + 1, Nat.succ_lt_succ (Nat.sub_lt hn_pos Nat.zero_lt_one)⟩ :
        Fin (n + 1)) = Fin.last n := by
      ext
      simp only [Fin.val_last]
      omega
    rw [hlast, hxn, hR_fix q hqS]
    exact hqp
  classical
  let k : ℕ := Nat.find hex
  obtain ⟨hk, hk_ne⟩ := Nat.find_spec hex
  let a : SkOmega1 := x ⟨k, Nat.lt_succ_of_lt hk⟩
  let b : SkOmega1 := x ⟨k + 1, Nat.succ_lt_succ hk⟩
  have hRa : R a = p := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have h0 : (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (n + 1)) = 0 := by ext; exact hk0
      change R (x ⟨k, Nat.lt_succ_of_lt hk⟩) = p
      rw [h0, hx0, hR_fix p hp]
    · by_contra hne
      have hm_lt : k - 1 < k := Nat.sub_lt hk_pos Nat.zero_lt_one
      have hm_n : k - 1 < n := hm_lt.trans hk
      refine Nat.find_min hex hm_lt ⟨hm_n, ?_⟩
      have hidx : (⟨k - 1 + 1, Nat.succ_lt_succ hm_n⟩ : Fin (n + 1)) =
          ⟨k, Nat.lt_succ_of_lt hk⟩ := by
        ext; dsimp only; omega
      rw [hidx]
      exact hne
  have hRb : R b ≠ p := hk_ne
  have hab_ne : a ≠ b := fun hab ↦ hRb (hab ▸ hRa)
  have hab_pos : 0 < dist a b := dist_pos.mpr hab_ne
  have hab_le : dist a b ≤ 1 / 2 := hx_dist ⟨k, hk⟩
  obtain ⟨γ, hγ⟩ := DeltaSeq.exists_lt (div_pos hε hK_pos)
  let T : RThread := skeinThread a b hab_pos hab_le γ
  let F : T.Point → SkOmega1 := R ∘ inclSkeinThread a b hab_pos hab_le γ
  refine not_exists_lipschitzWith_separated hK_pos hε isClosed_singleton hS₂_closed
    (fun u hu v hv ↦ by
      rw [mem_singleton_iff.mp hu]
      exact hsep_p v hv.1 hv.2)
    (fun _ _ hgap ↦ gapLength_lt_of_skeinThread (hγ 0) hgap)
    ⟨F, ?_, ?_, ?_, T.endpoint, ?_⟩
  · simpa only [mul_one] using
      hR_lip.comp (isometry_inclSkeinThread a b hab_pos hab_le γ).lipschitzWith
  · intro t
    by_cases ht : F t = p
    · exact Or.inl ht
    · exact Or.inr ⟨hR_mem _, ht⟩
  · change R (inclSkeinThread a b hab_pos hab_le γ T.zero) = p
    rw [inclSkeinThread_zero, hRa]
  · refine ⟨hR_mem _, ?_⟩
    change R (inclSkeinThread a b hab_pos hab_le γ T.endpoint) ≠ p
    rw [inclSkeinThread_endpoint]
    exact hRb

/-- Every closed subset `S ⊆ Sk(ω₁)` with at least two points that admits a Lipschitz retraction
from `Sk(ω₁)` has no isolated points. -/
theorem exists_ne_mem_ball_of_lipschitz_retraction {S : Set SkOmega1}
    (hS_closed : IsClosed S) (hS_nontriv : ∃ x ∈ S, ∃ y ∈ S, x ≠ y)
    {K : ℝ≥0} {R : SkOmega1 → SkOmega1}
    (hR_lip : LipschitzWith K R) (hR_mem : ∀ x, R x ∈ S) (hR_fix : ∀ x ∈ S, R x = x) :
    ∀ p ∈ S, ∀ r > 0, ∃ q ∈ S, q ≠ p ∧ dist p q < r := by
  intro p hp r hr
  have hp_nontriv : ∃ q ∈ S, q ≠ p := by
    obtain ⟨x, hxS, y, hyS, hxy⟩ := hS_nontriv
    by_cases hxp : x = p
    · exact ⟨y, hyS, hxp ▸ hxy.symm⟩
    · exact ⟨x, hxS, hxp⟩
  by_contra hno
  push Not at hno
  have hp_iso : IsOpen ({⟨p, hp⟩} : Set S) := by
    rw [Metric.isOpen_iff]
    intro z hz
    rw [mem_singleton_iff.mp hz]
    refine ⟨r, hr, fun w hw ↦ ?_⟩
    rw [mem_singleton_iff]
    by_contra hw_ne
    have hw_val : w.1 ≠ p := fun h ↦ hw_ne (Subtype.ext h)
    rw [Metric.mem_ball, Subtype.dist_eq, dist_comm] at hw
    exact not_lt_of_ge (hno w.1 w.2 hw_val) hw
  exact not_exists_lipschitz_retraction_of_isolated hS_closed hp hp_nontriv hp_iso
    ⟨K, R, hR_lip, hR_mem, hR_fix⟩

end Papers.arxiv_2206_10279
