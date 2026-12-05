module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01077.RayBoundary

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Brillouin Zones, Chambers, Widths, and Perturbations (`arXiv:2204.01077`, §§2–3)

Core definitions module re-exporting Sections 2.1–2.2 and 2.6 (`PointSets`, `RayBoundary`)
together with the closure/frontier characterizations of Brillouin zones, bisector chambers
(Section 2.3), zone widths (Section 3), and integer-lattice perturbations (Section 2.5).

## Main declarations

- `brillouinZone_eq_closure_diff_brillouinDom`, `frontier_brillouinZone_eq_union`
- `openChamberOfCloserSet`, `IsBrillouinChamber`, `brillouinChambers`,
  `brillouinZone_eq_sUnion_brillouinChambers`
- `zoneMinDist`, `zoneMaxDist`, `zoneWidth`, `IsPerturbation`, `IsBoundedPerturbation`,
  `perturbationMagnitude`, `HasPerturbationStrength`

## Source correspondence

- `Brillouin_20240318.tex` (Sections 2.1–2.6 and Section 3).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Nat NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2204_01077

section BrillouinZoneBoundary

variable {d : ℕ}

private lemma exists_notMem_biUnion_ker_inner {ι : Type*}
    (S : Finset ι) (v : ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i ∈ S, v i ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin d), ∀ i ∈ S, inner ℝ w (v i) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨w₀, hw₀⟩ := ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    by_cases hwa : inner ℝ w₀ (v a) = 0
    · have hva : v a ≠ 0 := hv a (Finset.mem_insert_self a S)
      let G := S.filter fun i ↦ inner ℝ (v a) (v i) ≠ 0
      let t : ℝ := if hG : G.Nonempty then
        (G.inf' hG fun i ↦ |inner ℝ w₀ (v i)| / |inner ℝ (v a) (v i)|) / 2 else 1
      have ht_pos : 0 < t := by
        dsimp [t]; split_ifs with hG
        · exact half_pos ((Finset.lt_inf'_iff hG).2 fun i hi ↦ div_pos
            (abs_pos.2 (hw₀ i (Finset.mem_filter.1 hi).1))
            (abs_pos.2 (Finset.mem_filter.1 hi).2))
        · exact one_pos
      refine ⟨w₀ + t • v a, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hiS
      · rw [inner_add_left, real_inner_smul_left, hwa, zero_add]
        exact mul_ne_zero ht_pos.ne' (real_inner_self_pos.2 hva).ne'
      · rw [inner_add_left, real_inner_smul_left]
        by_cases hqi : inner ℝ (v a) (v i) = 0
        · rw [hqi, mul_zero, add_zero]; exact hw₀ i hiS
        · have hiG : i ∈ G := Finset.mem_filter.2 ⟨hiS, hqi⟩
          have hle : t ≤ (|inner ℝ w₀ (v i)| / |inner ℝ (v a) (v i)|) / 2 := by
            dsimp [t]; rw [dite_eq_left ⟨i, hiG⟩]
            exact div_le_div_of_nonneg_right (Finset.inf'_le _ hiG) zero_le_two
          have hmul : |t * inner ℝ (v a) (v i)| < |inner ℝ w₀ (v i)| := by
            rw [abs_mul, abs_of_pos ht_pos]
            calc t * |inner ℝ (v a) (v i)|
                ≤ ((|inner ℝ w₀ (v i)| / |inner ℝ (v a) (v i)|) / 2) *
                    |inner ℝ (v a) (v i)| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
              _ = |inner ℝ w₀ (v i)| / 2 := by field_simp [abs_ne_zero.2 hqi]
              _ < |inner ℝ w₀ (v i)| := half_lt_self (abs_pos.2 (hw₀ i hiS))
          intro heq
          have : |inner ℝ w₀ (v i)| = |t * inner ℝ (v a) (v i)| := by
            rw [eq_neg_of_add_eq_zero_left heq, abs_neg]
          linarith
    · exact ⟨w₀, fun i hi ↦ (Finset.mem_insert.1 hi).elim (fun h ↦ h ▸ hwa) (hw₀ i)⟩

private lemma invUnit_injective {a b : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : (‖a‖ ^ 2)⁻¹ • a = (‖b‖ ^ 2)⁻¹ • b) : a = b := by
  have hnorm : ‖(‖a‖ ^ 2)⁻¹ • a‖ = ‖(‖b‖ ^ 2)⁻¹ • b‖ := congrArg norm heq
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)),
    Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _))] at hnorm
  have hna := norm_pos_iff.2 ha; have hnb := norm_pos_iff.2 hb
  have hnorm_eq : ‖a‖ = ‖b‖ := inv_injective (by
    calc ‖a‖⁻¹ = (‖a‖ ^ 2)⁻¹ * ‖a‖ := by field_simp
      _ = (‖b‖ ^ 2)⁻¹ * ‖b‖ := hnorm
      _ = ‖b‖⁻¹ := by field_simp)
  rw [hnorm_eq] at heq
  exact smul_right_injective (EuclideanSpace ℝ (Fin d)) (inv_ne_zero (pow_ne_zero 2 hnb.ne')) heq

private lemma dist_lt_iff_two_mul_inner_gt {y c : EuclideanSpace ℝ (Fin d)} :
    dist y c < dist y (0 : EuclideanSpace ℝ (Fin d)) ↔ ‖c‖ ^ 2 < 2 * inner ℝ y c := by
  rw [dist_zero_right, dist_eq_norm]
  have hsq : ‖y - c‖ < ‖y‖ ↔ ‖y - c‖ ^ 2 < ‖y‖ ^ 2 :=
    ⟨fun h ↦ by nlinarith [norm_nonneg (y - c), norm_nonneg y],
     fun h ↦ by nlinarith [norm_nonneg (y - c), norm_nonneg y]⟩
  rw [hsq, norm_sub_sq_real]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma dist_le_iff_two_mul_inner_ge {y c : EuclideanSpace ℝ (Fin d)} :
    dist y c ≤ dist y (0 : EuclideanSpace ℝ (Fin d)) ↔ ‖c‖ ^ 2 ≤ 2 * inner ℝ y c := by
  rw [dist_zero_right, dist_eq_norm]
  have hsq : ‖y - c‖ ≤ ‖y‖ ↔ ‖y - c‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    ⟨fun h ↦ by nlinarith [norm_nonneg (y - c), norm_nonneg y],
     fun h ↦ by nlinarith [norm_nonneg (y - c), norm_nonneg y]⟩
  rw [hsq, norm_sub_sq_real]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma two_mul_inner_eq_norm_sq_of_dist_eq {x c : EuclideanSpace ℝ (Fin d)}
    (hd : dist x c = dist x 0) : 2 * inner ℝ x c = ‖c‖ ^ 2 := by
  have h1 := dist_le_iff_two_mul_inner_ge.1 hd.le
  have hnot : ¬ (dist x c < dist x 0) := hd ▸ lt_irrefl _
  rw [dist_lt_iff_two_mul_inner_gt] at hnot; linarith

/-- Perturbation helper: given `x` in `Zone_k(0, A)`, produces `y ∈ B(x, ε)` strictly separating
a `(k - 1)`-element closer set `S ⊆ A \ {0}` from all other points of `A \ {0}`. -/
private lemma exists_mem_strictChamber_near_of_brillouinZone
    {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} (hk : 1 ≤ k)
    (hA : IsLocallyFinitePointSet A) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ brillouinZone k 0 A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)),
      (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ A \ {0} ∧ S.card = k - 1 ∧
      (∀ a ∈ S, dist y a < dist y 0) ∧
      (∀ b ∈ (A \ {0}) \ (S : Set (EuclideanSpace ℝ (Fin d))), dist y 0 < dist y b) ∧
      dist x y < ε := by
  classical
  have hfin_ball : ((A \ {0}) ∩ Metric.closedBall 0 (2 * (‖x‖ + 1) + 1)).Finite :=
    (hA 0 (2 * (‖x‖ + 1) + 1)).subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  let F := hfin_ball.toFinset
  have hF_mem : ∀ {a}, a ∈ F ↔ a ∈ A \ {0} ∧ ‖a‖ ≤ 2 * (‖x‖ + 1) + 1 := fun {a} ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  let S_lt := F.filter fun a ↦ dist x a < ‖x‖
  have hS_lt_card : S_lt.card ≤ k - 1 := hx.1 S_lt fun a ha ↦
    ⟨(hF_mem.1 (Finset.mem_filter.1 ha).1).1,
      by simpa [dist_zero_right] using (Finset.mem_filter.1 ha).2⟩
  let S_eq := F.filter fun a ↦ dist x a = ‖x‖
  have hS_lt_sub_A : (S_lt : Set (EuclideanSpace ℝ (Fin d))) ⊆ A \ {0} := fun a ha ↦
    (hF_mem.1 (Finset.mem_filter.1 ha).1).1
  have hS_eq_prop : ∀ c ∈ S_eq, c ∈ A \ {0} ∧ dist x c = ‖x‖ := fun c hc ↦
    ⟨(hF_mem.1 (Finset.mem_filter.1 hc).1).1, (Finset.mem_filter.1 hc).2⟩
  have hle_sum : k - 1 ≤ S_lt.card + S_eq.card := by
    obtain ⟨S_le, hS_le_sub, hS_le_card⟩ := hx.2
    have hsub : S_le ⊆ S_lt ∪ S_eq := fun b hb ↦ by
      have hb' := hS_le_sub hb; rw [dist_zero_right] at hb'
      have hbF : b ∈ F := hF_mem.2 ⟨hb'.1, by
        have htri : dist b 0 ≤ dist b x + dist x 0 := dist_triangle b x 0
        rw [dist_comm b x, dist_zero_right, dist_zero_right] at htri
        have hb1 : ‖b‖ ≤ dist x b + ‖x‖ := htri
        linarith [hb'.2]⟩
      exact Finset.mem_union.2 (hb'.2.lt_or_eq.elim
        (fun h ↦ Or.inl (Finset.mem_filter.2 ⟨hbF, h⟩))
        (fun h ↦ Or.inr (Finset.mem_filter.2 ⟨hbF, h⟩)))
    exact hS_le_card.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le S_lt S_eq))
  let S_gt := F.filter fun c ↦ ‖x‖ < dist x c
  let j := k - 1 - S_lt.card
  have h_open_of_v : ∀ (S_pos : Finset (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)),
      S_pos ⊆ S_eq → S_pos.card = j →
      (∀ c ∈ S_pos, 0 < inner ℝ v c) → (∀ c ∈ S_eq \ S_pos, inner ℝ v c < 0) →
      ∃ y : EuclideanSpace ℝ (Fin d),
        (∀ a ∈ S_lt ∪ S_pos, dist y a < dist y 0) ∧
        (∀ b ∈ (A \ {0}) \ (S_lt ∪ S_pos : Finset (EuclideanSpace ℝ (Fin d))),
          dist y 0 < dist y b) ∧
        dist x y < ε := by
    intro S_pos v hS_pos_sub _ hv_pos hv_neg
    let t₁ : ℝ := min (1 / (2 * (‖v‖ + 1))) (ε / (2 * (‖v‖ + 1)))
    let t₂ : ℝ := if h : S_lt.Nonempty then
      S_lt.inf' h fun c ↦ (2 * inner ℝ x c - ‖c‖ ^ 2) / (2 * (‖v‖ * ‖c‖ + 1)) else 1
    let t₃ : ℝ := if h : S_gt.Nonempty then
      S_gt.inf' h fun c ↦ (‖c‖ ^ 2 - 2 * inner ℝ x c) / (2 * (‖v‖ * ‖c‖ + 1)) else 1
    have ht₁ : 0 < t₁ := lt_min (by positivity) (div_pos hε (by positivity))
    have ht₂ : 0 < t₂ := by
      dsimp [t₂]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).2 fun c hc ↦ div_pos (sub_pos.2 (dist_lt_iff_two_mul_inner_gt.1
          (by simpa [dist_zero_right] using (Finset.mem_filter.1 hc).2))) (by positivity)
      · exact one_pos
    have ht₃ : 0 < t₃ := by
      dsimp [t₃]; split_ifs with h
      · refine (Finset.lt_inf'_iff h).2 fun c hc ↦ div_pos (sub_pos.2 ?_) (by positivity)
        have hnot : ¬ (dist x c ≤ dist x 0) := by
          rw [dist_zero_right]; exact not_le.2 (Finset.mem_filter.1 hc).2
        rw [dist_le_iff_two_mul_inner_ge] at hnot; exact not_le.1 hnot
      · exact one_pos
    let t := min t₁ (min t₂ t₃) / 2
    have ht : 0 < t := half_pos (lt_min ht₁ (lt_min ht₂ ht₃))
    let y := x + t • v
    have hy_dist : dist x y < ε := by
      rw [dist_eq_norm, show x - (x + t • v) = (-t) • v by simp [sub_eq_add_neg],
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
      have h1 : t ≤ ε / (2 * (‖v‖ + 1)) / 2 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two
      have hdiv : (ε / (2 * (‖v‖ + 1)) / 2) * ‖v‖ = ε * (‖v‖ / (4 * (‖v‖ + 1))) := by
        field_simp; ring
      calc t * ‖v‖ ≤ (ε / (2 * (‖v‖ + 1)) / 2) * ‖v‖ := by gcongr
        _ = ε * (‖v‖ / (4 * (‖v‖ + 1))) := hdiv
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2
            (by linarith [norm_nonneg v])) hε
        _ = ε := mul_one ε
    have hy_step : t * ‖v‖ < 1 / 2 := by
      have h1 : t ≤ 1 / (2 * (‖v‖ + 1)) / 2 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two
      have hdiv : (1 / (2 * (‖v‖ + 1)) / 2) * ‖v‖ = (1 / 2) * (‖v‖ / (2 * (‖v‖ + 1))) := by
        field_simp
      calc t * ‖v‖ ≤ (1 / (2 * (‖v‖ + 1)) / 2) * ‖v‖ := by gcongr
        _ = (1 / 2) * (‖v‖ / (2 * (‖v‖ + 1))) := hdiv
        _ < (1 / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2
            (by linarith [norm_nonneg v])) (by norm_num)
        _ = 1 / 2 := mul_one _
    have ht_lt₂ : t < t₂ := (half_lt_self (lt_min ht₁ (lt_min ht₂ ht₃))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
    have ht_lt₃ : t < t₃ := (half_lt_self (lt_min ht₁ (lt_min ht₂ ht₃))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨y, fun c hc ↦ ?_, fun b hb ↦ ?_, hy_dist⟩
    · rw [Finset.mem_union] at hc
      rcases hc with hc | hc
      · have hle : t < (2 * inner ℝ x c - ‖c‖ ^ 2) / (2 * (‖v‖ * ‖c‖ + 1)) := by
          refine ht_lt₂.trans_le ?_
          dsimp [t₂]; rw [dite_eq_left ⟨c, hc⟩]; exact Finset.inf'_le _ hc
        rw [lt_div_iff₀ (by positivity)] at hle
        have hvc := neg_le_of_abs_le (abs_real_inner_le_norm v c)
        rw [dist_lt_iff_two_mul_inner_gt]; dsimp [y]; rw [inner_add_left, real_inner_smul_left]
        nlinarith
      · have hc' := hS_eq_prop c (hS_pos_sub hc)
        have h2xc := two_mul_inner_eq_norm_sq_of_dist_eq (by simpa [dist_zero_right] using hc'.2)
        rw [dist_lt_iff_two_mul_inner_gt]; dsimp [y]; rw [inner_add_left, real_inner_smul_left]
        nlinarith [hv_pos c hc]
    · have hb_not : b ∉ S_lt ∧ b ∉ S_pos := by simpa [Finset.mem_union] using hb.2
      have hxb_ge : ‖x‖ ≤ dist x b := not_lt.1 fun hlt ↦ by
        have hbF : b ∈ F := hF_mem.2 ⟨hb.1, by
          have htri := dist_triangle b x 0
          rw [dist_comm b x, dist_zero_right, dist_zero_right] at htri; linarith⟩
        exact hb_not.1 (Finset.mem_filter.2 ⟨hbF, hlt⟩)
      by_cases hbF : b ∈ F
      · rcases hxb_ge.eq_or_lt with heq | hgt
        · have hb_eq : b ∈ S_eq := Finset.mem_filter.2 ⟨hbF, heq.symm⟩
          have hb_neg := hv_neg b (Finset.mem_sdiff.2 ⟨hb_eq, hb_not.2⟩)
          have h2xb := two_mul_inner_eq_norm_sq_of_dist_eq
            (by simpa [dist_zero_right] using heq.symm)
          by_contra hle; push Not at hle
          rw [dist_le_iff_two_mul_inner_ge] at hle; dsimp [y] at hle
          rw [inner_add_left, real_inner_smul_left] at hle; nlinarith
        · have hbG : b ∈ S_gt := Finset.mem_filter.2 ⟨hbF, hgt⟩
          have hle : t < (‖b‖ ^ 2 - 2 * inner ℝ x b) / (2 * (‖v‖ * ‖b‖ + 1)) := by
            refine ht_lt₃.trans_le ?_
            dsimp [t₃]; rw [dite_eq_left ⟨b, hbG⟩]; exact Finset.inf'_le _ hbG
          rw [lt_div_iff₀ (by positivity)] at hle
          have hvc := (le_abs_self _).trans (abs_real_inner_le_norm v b)
          by_contra hle2; push Not at hle2
          rw [dist_le_iff_two_mul_inner_ge] at hle2; dsimp [y] at hle2
          rw [inner_add_left, real_inner_smul_left] at hle2; nlinarith
      · have hnorm_gt : 2 * (‖x‖ + 1) + 1 < ‖b‖ := not_le.1 fun h ↦ hbF (hF_mem.2 ⟨hb.1, h⟩)
        have hy_norm : ‖y‖ ≤ ‖x‖ + 1 / 2 := by
          have := norm_add_le x (t • v); rw [norm_smul, Real.norm_of_nonneg ht.le] at this; linarith
        have htri : dist b 0 ≤ dist y b + dist y 0 := by
          rw [dist_comm y b]; exact dist_triangle _ _ _
        have htri' : ‖b‖ ≤ dist y b + ‖y‖ := by simpa [dist_zero_right] using htri
        rw [dist_zero_right]
        linarith
  by_cases hj0 : j = 0
  · refine ⟨S_lt, ?_⟩
    obtain ⟨y, hy1, hy2, hyd⟩ := h_open_of_v ∅ (-x) (Finset.empty_subset _) (by simp [hj0])
      (by simp) (fun c hc ↦ by
        have hc' := hS_eq_prop c (Finset.mem_sdiff.1 hc).1
        have h2xc := two_mul_inner_eq_norm_sq_of_dist_eq (by simpa [dist_zero_right] using hc'.2)
        rw [inner_neg_left]; linarith [sq_pos_of_pos (norm_pos_iff.2 hc'.1.2)])
    exact ⟨y, hS_lt_sub_A, by omega, by simpa using hy1, by simpa using hy2, hyd⟩
  · by_cases hjm : j = S_eq.card
    · refine ⟨S_lt ∪ S_eq, ?_⟩
      have hdisj : Disjoint S_lt S_eq := Finset.disjoint_left.2 fun c h1 h2 ↦
        (Finset.mem_filter.1 h1).2.ne (Finset.mem_filter.1 h2).2
      obtain ⟨y, hy1, hy2, hyd⟩ := h_open_of_v S_eq x Finset.Subset.rfl hjm.symm
        (fun c hc ↦ by
          have hc' := hS_eq_prop c hc
          have h2xc := two_mul_inner_eq_norm_sq_of_dist_eq (by simpa [dist_zero_right] using hc'.2)
          linarith [sq_pos_of_pos (norm_pos_iff.2 hc'.1.2)])
        (by simp)
      refine ⟨y, ?_, by rw [Finset.card_union_of_disjoint hdisj]; omega, ?_, ?_, hyd⟩
      · rw [Finset.coe_union]; exact Set.union_subset hS_lt_sub_A fun c hc ↦ (hS_eq_prop c hc).1
      · intro a ha; exact hy1 a ha
      · intro b hb; exact hy2 b hb
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_lt : j < S_eq.card := lt_of_le_of_ne (by omega) hjm
      let pairs := (S_eq ×ˢ S_eq).filter fun p ↦ p.1 ≠ p.2
      let diffVec : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) := fun p ↦ (‖p.1‖ ^ 2)⁻¹ • p.1 - (‖p.2‖ ^ 2)⁻¹ • p.2
      obtain ⟨w, hw⟩ := exists_notMem_biUnion_ker_inner pairs diffVec fun p hp heq ↦ by
        have hp' := Finset.mem_filter.1 hp; have hp1 := Finset.mem_product.1 hp'.1
        exact hp'.2 (invUnit_injective (hS_eq_prop p.1 hp1.1).1.2 (hS_eq_prop p.2 hp1.2).1.2
          (sub_eq_zero.1 heq))
      let q : EuclideanSpace ℝ (Fin d) → ℝ := fun c ↦ 2 * inner ℝ w c / ‖c‖ ^ 2
      have hq_inj : Set.InjOn q (S_eq : Set (EuclideanSpace ℝ (Fin d))) := fun c₁ hc₁ c₂ hc₂ hq ↦ by
        by_contra hne
        have hw_ne := hw (c₁, c₂) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc₁, hc₂⟩, hne⟩)
        have hn₁ : ‖c₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hS_eq_prop c₁ hc₁).1.2)
        have hn₂ : ‖c₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hS_eq_prop c₂ hc₂).1.2)
        apply hw_ne; dsimp [diffVec]
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
        dsimp [q] at hq
        have hq' : inner ℝ w c₁ / ‖c₁‖ ^ 2 = inner ℝ w c₂ / ‖c₂‖ ^ 2 := by
          have hq2 : 2 * (inner ℝ w c₁ / ‖c₁‖ ^ 2) = 2 * (inner ℝ w c₂ / ‖c₂‖ ^ 2) := by
            simpa only [mul_div_assoc] using hq
          linarith
        rw [inv_eq_one_div, inv_eq_one_div, div_mul_eq_mul_div, one_mul,
          div_mul_eq_mul_div, one_mul, hq', sub_self]
      let m := S_eq.card; let e : Fin m ≃ S_eq := (Finset.equivFin S_eq).symm
      let f : Fin m → ℝ := fun i ↦ q (e i).1; let σ := Tuple.sortDesc f; let g : Fin m → ℝ := f ∘ σ
      have hf_inj : Function.Injective f := fun i j hij ↦ e.injective (Subtype.ext
        (hq_inj (e i).2 (e j).2 hij))
      have hg_strict : StrictAnti g :=
        (Tuple.antitone_sortDesc f).strictAnti_of_injective (hf_inj.comp σ.injective)
      let i₁ : Fin m := ⟨j - 1, by omega⟩; let i₂ : Fin m := ⟨j, hj_lt⟩
      let lam := (g i₂ + g i₁) / 2; let v := w - lam • x
      have hv_iff : ∀ c ∈ S_eq, (∃ i : Fin m, i < i₂ ∧ c = (e (σ i)).1) ↔ 0 < inner ℝ v c := by
        intro c hc
        have h2xc := two_mul_inner_eq_norm_sq_of_dist_eq
          (by simpa [dist_zero_right] using (hS_eq_prop c hc).2)
        have hn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hS_eq_prop c hc).1.2)
        have hvc : inner ℝ v c = (‖c‖ ^ 2 / 2) * (q c - lam) := by
          dsimp [v, q]; rw [inner_sub_left, real_inner_smul_left]
          have hcn : ‖c‖ ≠ 0 := fun h ↦ hn (by rw [h]; norm_num)
          rw [show inner ℝ x c = ‖c‖ ^ 2 / 2 by linarith]; field_simp [hcn]
        rw [hvc, mul_pos_iff_of_pos_left (div_pos (sq_pos_of_pos (norm_pos_iff.2
          (hS_eq_prop c hc).1.2)) zero_lt_two)]
        obtain ⟨i₀, hi₀⟩ := (σ.trans e).surjective ⟨c, hc⟩
        have hc_eq : c = (e (σ i₀)).1 := (congrArg Subtype.val
          (by simpa [Equiv.trans_apply] using hi₀ : e (σ i₀) = ⟨c, hc⟩)).symm
        have hq_eq : q c = g i₀ := by dsimp [g, f]; rw [hc_eq]
        have hlt_g : g i₂ < g i₁ := hg_strict (by change j - 1 < j; omega)
        constructor
        · rintro ⟨i, hi, hic⟩
          have hii : i₀ = i := (σ.injective (e.injective (Subtype.ext (hic.symm.trans hc_eq)))).symm
          subst hii
          have hle : i₀ ≤ i₁ := by change (i₀ : ℕ) ≤ j - 1; change (i₀ : ℕ) < j at hi; omega
          have hge_g : g i₁ ≤ g i₀ := hg_strict.antitone hle
          dsimp [lam]; linarith
        · intro hlt; refine ⟨i₀, ?_, hc_eq⟩; by_contra hge; push Not at hge
          have hle_g : g i₀ ≤ g i₂ := hg_strict.antitone hge
          dsimp [lam] at hlt; linarith
      let S_pos := S_eq.filter fun c ↦ 0 < inner ℝ v c
      have hS_pos_card : S_pos.card = j := by
        let fb : Fin j → EuclideanSpace ℝ (Fin d) := fun r ↦ (e (σ ⟨r.1, r.2.trans hj_lt⟩)).1
        have hfb_inj : Function.Injective fb := fun r₁ r₂ h ↦ Fin.ext (Fin.mk.inj
          (σ.injective (e.injective (Subtype.ext h))))
        have himg : Finset.univ.image fb = S_pos := by
          ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, S_pos]
          exact ⟨fun ⟨r, hr⟩ ↦ ⟨hr ▸ (e _).2, (hv_iff _ (hr ▸ (e _).2)).1 ⟨_, r.2, hr.symm⟩⟩,
            fun ⟨hc, hp⟩ ↦ let ⟨i, hi, hic⟩ := (hv_iff c hc).2 hp; ⟨⟨i.1, hi⟩, hic.symm⟩⟩
        rw [← himg, Finset.card_image_of_injective _ hfb_inj, Finset.card_fin]
      have hdisj : Disjoint S_lt S_pos := Finset.disjoint_left.2 fun c h1 h2 ↦
        (Finset.mem_filter.1 h1).2.ne (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2
      obtain ⟨y, hy1, hy2, hyd⟩ := h_open_of_v S_pos v (Finset.filter_subset _ _) hS_pos_card
        (fun c hc ↦ (Finset.mem_filter.1 hc).2)
        (fun c hc ↦ by
          have hc' := Finset.mem_sdiff.1 hc
          have hle : inner ℝ v c ≤ 0 := not_lt.1 fun h ↦ hc'.2 (Finset.mem_filter.2 ⟨hc'.1, h⟩)
          refine hle.lt_of_ne fun heq ↦ ?_
          have hc1 := hc'.1
          have h2xc := two_mul_inner_eq_norm_sq_of_dist_eq
            (by simpa [dist_zero_right] using (hS_eq_prop c hc1).2)
          have hn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hS_eq_prop c hc1).1.2)
          have hvc : inner ℝ v c = (‖c‖ ^ 2 / 2) * (q c - lam) := by
            dsimp [v, q]; rw [inner_sub_left, real_inner_smul_left]
            have hcn : ‖c‖ ≠ 0 := fun h ↦ hn (by rw [h]; norm_num)
            rw [show inner ℝ x c = ‖c‖ ^ 2 / 2 by linarith]; field_simp [hcn]
          rw [hvc, mul_eq_zero] at heq
          have hc_pos : 0 < ‖c‖ ^ 2 / 2 :=
            div_pos (sq_pos_of_pos (norm_pos_iff.2 (hS_eq_prop c hc1).1.2)) zero_lt_two
          have hql : q c = lam := sub_eq_zero.1 (heq.resolve_left hc_pos.ne')
          obtain ⟨i₀, hi₀⟩ := (σ.trans e).surjective ⟨c, hc1⟩
          have hc_eq : c = (e (σ i₀)).1 := (congrArg Subtype.val
            (by simpa [Equiv.trans_apply] using hi₀ : e (σ i₀) = ⟨c, hc1⟩)).symm
          have hq_eq : q c = g i₀ := by dsimp [g, f]; rw [hc_eq]
          have hlt_g : g i₂ < g i₁ := hg_strict (by change j - 1 < j; omega)
          dsimp [lam] at hql
          rcases lt_or_ge i₀ i₂ with hlt | hge
          · have hle1 : i₀ ≤ i₁ := by change (i₀ : ℕ) ≤ j - 1; change (i₀ : ℕ) < j at hlt; omega
            have hge_g : g i₁ ≤ g i₀ := hg_strict.antitone hle1
            linarith
          · have hle_g : g i₀ ≤ g i₂ := hg_strict.antitone hge
            linarith)
      refine ⟨S_lt ∪ S_pos, y, ?_, by rw [Finset.card_union_of_disjoint hdisj, hS_pos_card]; omega,
        ?_, ?_, hyd⟩
      · rw [Finset.coe_union]; exact Set.union_subset hS_lt_sub_A fun c hc ↦
          (hS_eq_prop c (Finset.mem_filter.1 hc).1).1
      · intro a ha; exact hy1 a ha
      · intro b hb; exact hy2 b hb

private lemma eq_domRayRadius_of_mem_frontier {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hcd : IsCoarselyDense A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht_fr : t • u ∈ frontier (brillouinDom k 0 A)) :
    t = domRayRadius k A u :=
  (existsUnique_mem_frontier_brillouinDom hlf hcd h0 hk hu).unique ⟨ht0, ht_fr⟩
    ⟨(domRayRadius_pos hlf hcd h0 hk hu).le, by
      have hr := domRayRadius_pos hlf hcd h0 hk hu
      have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      rw [(isClosed_brillouinDom (k := k) (a₀ := 0) (A := A)).frontier_eq]
      refine ⟨(mem_brillouinDom_smul_iff hcd hk hu hr.le).2 le_rfl, fun hint ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
      have hmem := hball (Metric.mem_ball.2 (by
        rw [dist_eq_norm, ← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
          show domRayRadius k A u + δ / 2 - domRayRadius k A u = δ / 2 by ring,
          abs_of_pos (half_pos hδ)]; linarith))
      linarith [(mem_brillouinDom_smul_iff hcd hk hu (by linarith)).1 hmem]⟩

/-- For $k \ge 2$, the $k$-th Brillouin zone of $0$ equals the closure of
$\mathrm{dom}_k(0, A) \setminus \mathrm{dom}_{k-1}(0, A)$. -/
theorem brillouinZone_eq_closure_diff_brillouinDom {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hk : 2 ≤ k) :
    brillouinZone k 0 A = closure (brillouinDom k 0 A \ brillouinDom (k - 1) 0 A) := by
  apply Set.Subset.antisymm
  · intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨S, y, hSA, hScard, hy1, hy2, hyd⟩ :=
      exists_mem_strictChamber_near_of_brillouinZone (by omega) hlf hx hε
    refine ⟨y, ⟨fun T hT ↦ ?_, fun hmem ↦ ?_⟩, hyd⟩
    · have hTS : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) := by
        intro a ha
        by_contra haS
        exact (hT ha).2.not_gt (hy2 a ⟨(hT ha).1, haS⟩)
      exact (Finset.card_le_card (Finset.coe_subset.1 hTS)).trans_lt (by omega)
    · have := hmem S fun a ha ↦ ⟨hSA ha, hy1 a ha⟩; omega
  · exact (isClosed_brillouinZone hlf).closure_subset_iff.2
      (brillouinDom_sdiff_subset_brillouinZone (by omega) hlf)

/-- For $k \ge 1$, $\partial \mathrm{Zone}_k(0, A) = \partial \mathrm{dom}_k(0, A) \cup
\partial \mathrm{dom}_{k-1}(0, A)$. -/
theorem frontier_brillouinZone_eq_union {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hcd : IsCoarselyDense A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) (hk : 1 ≤ k) :
    frontier (brillouinZone k 0 A) =
      frontier (brillouinDom k 0 A) ∪ frontier (brillouinDom (k - 1) 0 A) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, brillouinDom_zero, frontier_empty, Set.union_empty,
      brillouinZone_one_eq_voronoiCell h0]
    have hdom1 : brillouinDom 1 (0 : EuclideanSpace ℝ (Fin d)) A = Metric.voronoiCell A 0 := by
      ext x; rw [mem_brillouinDom_iff, Metric.mem_voronoiCell_iff]
      simp only [Nat.lt_one_iff, Finset.card_eq_zero]
      constructor
      · intro h a ha
        by_cases ha0 : a = 0
        · subst ha0; exact le_rfl
        · by_contra hlt; push Not at hlt
          refine Finset.singleton_ne_empty a (h {a} fun b hb ↦ ?_)
          rw [Finset.mem_coe, Finset.mem_singleton] at hb
          subst hb; exact ⟨⟨ha, ha0⟩, hlt⟩
      · intro h S hS
        exact Finset.eq_empty_of_forall_notMem fun a haS ↦ (h a (hS haS).1.1).not_gt (hS haS).2
    rw [hdom1]
  · have hz_cl : IsClosed (brillouinZone k 0 A) := isClosed_brillouinZone hlf
    have hk_cl : IsClosed (brillouinDom k 0 A) := isClosed_brillouinDom
    have hk1_cl : IsClosed (brillouinDom (k - 1) 0 A) := isClosed_brillouinDom
    have hsub_k : brillouinZone k 0 A ⊆ brillouinDom k 0 A :=
      brillouinZone_subset_brillouinDom (by omega)
    have hinter : interior (brillouinZone k 0 A) =
        interior (brillouinDom k 0 A) \ brillouinDom (k - 1) 0 A := by
      ext x; refine ⟨fun hx ↦ ⟨interior_mono hsub_k hx, fun hx1 ↦ ?_⟩, fun ⟨hxk, hxk1⟩ ↦ ?_⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
        rcases eq_or_ne x 0 with rfl | hx0
        · exact zero_notMem_brillouinZone hk2 A (hball (Metric.mem_ball_self hε))
        · have hxn := norm_pos_iff.2 hx0; let u := ‖x‖⁻¹ • x
          have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne']
          have hx_eq : x = ‖x‖ • u := by
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
          have heq1 : ‖x‖ = domRayRadius (k - 1) A u := le_antisymm
            ((mem_brillouinDom_smul_iff hcd (by omega) hu hxn.le).1 (hx_eq ▸ hx1))
            ((mem_brillouinZone_smul_iff hlf hcd h0 hk2 hu hxn.le).1
              (hx_eq ▸ interior_subset hx)).1
          let s := max (‖x‖ / 2) (‖x‖ - ε / 2)
          have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hxn) (le_max_left _ _)
          have hs_lt : s < domRayRadius (k - 1) A u := by
            rw [← heq1]; exact max_lt (half_lt_self hxn) (by linarith)
          have hs_ball : s • u ∈ Metric.ball x ε := by
            have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
            rw [Metric.mem_ball, hx_eq, dist_eq_norm, ← sub_smul, norm_smul, hu_norm, mul_one,
              Real.norm_eq_abs, abs_of_nonpos (by linarith [show s < ‖x‖ from heq1.symm ▸ hs_lt])]
            linarith [le_max_right (‖x‖ / 2) (‖x‖ - ε / 2)]
          linarith [((mem_brillouinZone_smul_iff hlf hcd h0 hk2 hu hs_pos.le).1
            (hball hs_ball)).1]
      · rw [mem_interior_iff_mem_nhds] at hxk ⊢
        exact Filter.mem_of_superset (Filter.inter_mem hxk (hk1_cl.isOpen_compl.mem_nhds hxk1))
          fun y ⟨hyk, hyk1⟩ ↦ brillouinDom_sdiff_subset_brillouinZone (by omega) hlf ⟨hyk, hyk1⟩
    rw [hz_cl.frontier_eq, hk_cl.frontier_eq, hk1_cl.frontier_eq]; ext x; constructor
    · rintro ⟨hxz, hxn⟩; rw [hinter, Set.mem_sdiff, not_and_or, not_not] at hxn
      rcases hxn with h | h
      · exact Or.inl ⟨hsub_k hxz, h⟩
      · refine Or.inr ⟨h, fun hint1 ↦ ?_⟩
        have hcl : x ∈ closure (brillouinDom k 0 A \ brillouinDom (k - 1) 0 A) := by
          rwa [← brillouinZone_eq_closure_diff_brillouinDom hlf hk2]
        obtain ⟨_, hy1, hy2⟩ := mem_closure_iff_nhds.1 hcl _ (mem_interior_iff_mem_nhds.1 hint1)
        exact hy2.2 hy1
    · rintro (⟨hxk, hxn⟩ | ⟨hxk1, hxn1⟩)
      · refine ⟨?_, fun hint ↦ hxn (interior_mono hsub_k hint)⟩
        rcases eq_or_ne x 0 with rfl | hx0
        · obtain ⟨δ, hδ, hball⟩ := zero_nhds_brillouinDom hlf h0 hk
          exact absurd (mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨δ, hδ, hball⟩)) hxn
        · have hxn_pos := norm_pos_iff.2 hx0; let u := ‖x‖⁻¹ • x
          have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.2 hxn_pos.le), inv_mul_cancel₀ hxn_pos.ne']
          have hx_eq : x = ‖x‖ • u := by
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hxn_pos.ne', one_smul]
          have heq := eq_domRayRadius_of_mem_frontier hlf hcd h0 hk hu hxn_pos.le (by
            rw [hk_cl.frontier_eq]; exact ⟨hx_eq ▸ hxk, fun h ↦ hxn (hx_eq ▸ h)⟩)
          rw [hx_eq, mem_brillouinZone_smul_iff hlf hcd h0 hk2 hu hxn_pos.le]
          exact ⟨(domRayRadius_mono (Nat.sub_le k 1) hlf hcd h0 (by omega) hu).trans_eq heq.symm,
            heq.le⟩
      · refine ⟨?_, fun hint ↦ (hinter ▸ hint).2 hxk1⟩
        rcases eq_or_ne x 0 with rfl | hx0
        · obtain ⟨δ, hδ, hball⟩ := zero_nhds_brillouinDom hlf h0 (by omega : 1 ≤ k - 1)
          exact absurd (mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨δ, hδ, hball⟩)) hxn1
        · have hxn_pos := norm_pos_iff.2 hx0; let u := ‖x‖⁻¹ • x
          have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.2 hxn_pos.le), inv_mul_cancel₀ hxn_pos.ne']
          have hx_eq : x = ‖x‖ • u := by
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hxn_pos.ne', one_smul]
          have heq := eq_domRayRadius_of_mem_frontier hlf hcd h0 (by omega : 1 ≤ k - 1) hu
            hxn_pos.le (by
              rw [hk1_cl.frontier_eq]; exact ⟨hx_eq ▸ hxk1, fun h ↦ hxn1 (hx_eq ▸ h)⟩)
          rw [hx_eq, mem_brillouinZone_smul_iff hlf hcd h0 hk2 hu hxn_pos.le]
          exact ⟨heq.ge,
            heq.le.trans (domRayRadius_mono (Nat.sub_le k 1) hlf hcd h0 (by omega) hu)⟩

end BrillouinZoneBoundary

/-! ### Section 2.3: Bisector Arrangements and Brillouin Chambers -/

section Chambers

variable {d : ℕ}

/-- The open chamber of points closer to every $a \in S$ than to $a_0$ and farther from $a_0$ than
every $b \in (A \setminus \{a_0\}) \setminus S$. -/
def openChamberOfCloserSet (a₀ : EuclideanSpace ℝ (Fin d))
    (A S : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ a ∈ S, dist x a < dist x a₀) ∧ (∀ b ∈ (A \ {a₀}) \ S, dist x a₀ < dist x b)}

lemma openChamberOfCloserSet_def (a₀ : EuclideanSpace ℝ (Fin d))
    (A S : Set (EuclideanSpace ℝ (Fin d))) :
    openChamberOfCloserSet a₀ A S =
      {x | (∀ a ∈ S, dist x a < dist x a₀) ∧ (∀ b ∈ (A \ {a₀}) \ S, dist x a₀ < dist x b)} := rfl

@[simp, grind =]
theorem mem_openChamberOfCloserSet_iff {a₀ : EuclideanSpace ℝ (Fin d)}
    {A S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openChamberOfCloserSet a₀ A S ↔
      (∀ a ∈ S, dist x a < dist x a₀) ∧ (∀ b ∈ (A \ {a₀}) \ S, dist x a₀ < dist x b) := Iff.rfl

/-- Predicate asserting $C$ is a chamber of $\mathrm{Zone}_k(a_0, A)$. -/
def IsBrillouinChamber (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A C : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
    (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ A \ {a₀} ∧ S.card = k - 1 ∧
      (openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧
      C = closure (openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d))))

lemma isBrillouinChamber_def (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A C : Set (EuclideanSpace ℝ (Fin d))) :
    IsBrillouinChamber k a₀ A C = ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ A \ {a₀} ∧ S.card = k - 1 ∧
        (openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧
        C = closure (openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d)))) := rfl

@[simp, grind =]
theorem isBrillouinChamber_iff {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A C : Set (EuclideanSpace ℝ (Fin d))} :
    IsBrillouinChamber k a₀ A C ↔ ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ A \ {a₀} ∧ S.card = k - 1 ∧
        (openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧
        C = closure (openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d)))) := Iff.rfl

/-- Set of all chambers of $\mathrm{Zone}_k(a_0, A)$. -/
def brillouinChambers (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {C | IsBrillouinChamber k a₀ A C}

lemma brillouinChambers_def (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    brillouinChambers k a₀ A = {C | IsBrillouinChamber k a₀ A C} := rfl

@[simp, grind =]
theorem mem_brillouinChambers_iff {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A C : Set (EuclideanSpace ℝ (Fin d))} :
    C ∈ brillouinChambers k a₀ A ↔ IsBrillouinChamber k a₀ A C := Iff.rfl

theorem isOpen_openChamberOfCloserSet {a₀ : EuclideanSpace ℝ (Fin d)}
    {A S : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinitePointSet A) (hS : S.Finite) :
    IsOpen (openChamberOfCloserSet a₀ A S) := by
  classical
  rw [Metric.isOpen_iff]
  intro x hx
  let F := ((hA x (dist x a₀ + 1)).sdiff (t := {a₀})).toFinset
  let G₁ := hS.toFinset; let G₂ := F.filter fun b ↦ b ∉ S
  let δ₁ : ℝ := if h₁ : G₁.Nonempty then G₁.inf' h₁ (fun a ↦ (dist x a₀ - dist x a) / 2) else 1
  let δ₂ : ℝ := if h₂ : G₂.Nonempty then G₂.inf' h₂ (fun b ↦ (dist x b - dist x a₀) / 2) else 1
  have hδ₁ : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with h₁
    · exact (Finset.lt_inf'_iff h₁).2 fun a ha ↦ by linarith [hx.1 a (hS.mem_toFinset.1 ha)]
    · exact one_pos
  have hδ₂ : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with h₂
    · refine (Finset.lt_inf'_iff h₂).2 fun b hb ↦ ?_
      have hb' := Finset.mem_filter.1 hb
      rw [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_inter_iff] at hb'
      linarith [hx.2 b ⟨⟨hb'.1.1.1, hb'.1.2⟩, hb'.2⟩]
    · exact one_pos
  let δ := min (1 / 2) (min δ₁ δ₂)
  refine ⟨δ, lt_min (by norm_num) (lt_min hδ₁ hδ₂), fun y hy ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · have haG := hS.mem_toFinset.2 ha
    have hle : δ ≤ (dist x a₀ - dist x a) / 2 := (min_le_right _ _).trans
      ((min_le_left _ _).trans (by
        dsimp [δ₁]; rw [dite_eq_left ⟨a, haG⟩]; exact Finset.inf'_le _ haG))
    exact dist_lt_ball_preserve ((Metric.mem_ball.1 hy).trans_le hle)
  · by_cases hbx : dist x b ≤ dist x a₀ + 1
    · have hbG : b ∈ G₂ := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
        ⟨⟨hb.1.1, Metric.mem_closedBall.2 (dist_comm x b ▸ hbx)⟩, hb.1.2⟩, hb.2⟩
      have hle : δ ≤ (dist x b - dist x a₀) / 2 := (min_le_right _ _).trans
        ((min_le_right _ _).trans (by
          dsimp [δ₂]; rw [dite_eq_left ⟨b, hbG⟩]; exact Finset.inf'_le _ hbG))
      exact dist_gt_ball_preserve ((Metric.mem_ball.1 hy).trans_le hle)
    · push Not at hbx
      have hle : δ ≤ (dist x b - dist x a₀) / 2 := (min_le_left _ _).trans (by linarith)
      exact dist_gt_ball_preserve ((Metric.mem_ball.1 hy).trans_le hle)

theorem convex_openChamberOfCloserSet (a₀ : EuclideanSpace ℝ (Fin d))
    (A S : Set (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (openChamberOfCloserSet a₀ A S) := by
  have heq : openChamberOfCloserSet a₀ A S =
      (⋂ a ∈ S, Metric.openBisectorHalfSpace a a₀) ∩
      (⋂ b ∈ (A \ {a₀}) \ S, Metric.openBisectorHalfSpace a₀ b) := by
    ext x; simp only [mem_openChamberOfCloserSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      ← Metric.dist_lt_dist_iff_mem_openBisectorHalfSpace]
  rw [heq]
  exact (convex_iInter₂ fun _ _ ↦ Metric.convex_openBisectorHalfSpace _ _).inter
    (convex_iInter₂ fun _ _ ↦ Metric.convex_openBisectorHalfSpace _ _)

theorem interior_closure_openChamberOfCloserSet {a₀ : EuclideanSpace ℝ (Fin d)}
    {A S : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinitePointSet A) (hS : S.Finite)
    (hne : (openChamberOfCloserSet a₀ A S).Nonempty) :
    interior (closure (openChamberOfCloserSet a₀ A S)) = openChamberOfCloserSet a₀ A S := by
  have hopen := isOpen_openChamberOfCloserSet (a₀ := a₀) hA hS
  rw [(convex_openChamberOfCloserSet a₀ A S).interior_closure_eq_interior_of_nonempty_interior
    (by rwa [hopen.interior_eq]), hopen.interior_eq]

theorem IsBrillouinChamber.subset_brillouinZone {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A C : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinitePointSet A)
    (hC : IsBrillouinChamber k a₀ A C) : C ⊆ brillouinZone k a₀ A := by
  obtain ⟨S, hSA, hScard, -, rfl⟩ := hC
  refine (isClosed_brillouinZone hA).closure_subset_iff.2 fun x hx ↦ ⟨fun T hT ↦ ?_,
    ⟨S, fun b hb ↦ ⟨hSA hb, (hx.1 b hb).le⟩, hScard.ge⟩⟩
  have hTS : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    intro a ha; by_contra haS; exact (hT ha).2.not_gt (hx.2 a ⟨(hT ha).1, haS⟩)
  exact (Finset.card_le_card (Finset.coe_subset.1 hTS)).trans hScard.le

private lemma openChamberOfCloserSet_vadd (v a₀ : EuclideanSpace ℝ (Fin d))
    (A S : Set (EuclideanSpace ℝ (Fin d))) :
    openChamberOfCloserSet (v +ᵥ a₀) (v +ᵥ A) (v +ᵥ S) = v +ᵥ openChamberOfCloserSet a₀ A S := by
  ext y; simp only [Set.mem_vadd_set, vadd_eq_add, mem_openChamberOfCloserSet_iff]
  have hv_tr : ∀ u z : EuclideanSpace ℝ (Fin d), dist (v + u) (v + z) = dist u z := fun u z ↦ by
    simp [dist_eq_norm]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨y - v, ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, add_sub_cancel v y⟩
    · simpa [dist_eq_norm, show (y - v) - a = y - (v + a) by abel,
        show (y - v) - a₀ = y - (v + a₀) by abel] using h1 (v + a) ⟨a, ha, rfl⟩
    · have hvb : v + b ∈ (v +ᵥ A) \ {v + a₀} ∧ v + b ∉ v +ᵥ S :=
        ⟨⟨⟨b, hb.1.1, rfl⟩, fun h ↦ hb.1.2 (add_left_cancel h)⟩,
          fun ⟨c, hc, hvc⟩ ↦ hb.2 (add_left_cancel hvc ▸ hc)⟩
      simpa [dist_eq_norm, show (y - v) - a₀ = y - (v + a₀) by abel,
        show (y - v) - b = y - (v + b) by abel] using h2 (v + b) hvb
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rcases ha with ⟨a', ha', rfl⟩; simpa [hv_tr] using h1 a' ha'
    · rcases hb.1.1 with ⟨b', hb', rfl⟩
      have hb0 : b' ≠ a₀ := fun h ↦ hb.1.2 (by rw [h]; rfl)
      have hbS : b' ∉ S := fun h ↦ hb.2 ⟨b', h, rfl⟩
      simpa [hv_tr] using h2 b' ⟨⟨hb', hb0⟩, hbS⟩

/-- For $1 \le k$ and locally finite $A$, $\mathrm{Zone}_k(a_0, A)$ is
the union of its chambers. -/
theorem brillouinZone_eq_sUnion_brillouinChambers {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hk : 1 ≤ k)
    (hA : IsLocallyFinitePointSet A) :
    brillouinZone k a₀ A = ⋃₀ brillouinChambers k a₀ A := by
  classical
  apply Set.Subset.antisymm
  · intro x hx; rw [Set.mem_sUnion]
    let A' := (-a₀) +ᵥ A
    have hA' : IsLocallyFinitePointSet A' := hA.vadd (-a₀)
    have hx' : x - a₀ ∈ brillouinZone k 0 A' := by
      have hz := brillouinZone_vadd k (-a₀) a₀ A
      rw [vadd_eq_add, neg_add_cancel] at hz
      have hx_mem : -a₀ +ᵥ x ∈ (-a₀) +ᵥ brillouinZone k a₀ A := Set.vadd_mem_vadd_set hx
      rw [← hz] at hx_mem; simpa [vadd_eq_add, sub_eq_add_neg, add_comm] using hx_mem
    have hnear : ∀ ε > 0, ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ A \ {a₀} ∧ S.card = k - 1 ∧
        (openChamberOfCloserSet a₀ A (S : Set _)).Nonempty ∧
        ∃ z ∈ closure (openChamberOfCloserSet a₀ A (S : Set _)), dist x z < ε := fun ε hε ↦ by
      obtain ⟨S', y', hS'A', hS'c, hy1', hy2', hyd⟩ :=
        exists_mem_strictChamber_near_of_brillouinZone hk hA' hx' hε
      let S := S'.map ⟨(a₀ + ·), add_right_injective a₀⟩
      have hS_coe : (S : Set (EuclideanSpace ℝ (Fin d))) = a₀ +ᵥ (S' : Set _) := by
        ext z
        simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk, Set.mem_vadd_set,
          vadd_eq_add, S]
      have hSA : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ A \ {a₀} := by
        intro z hz; rw [hS_coe] at hz; rcases hz with ⟨w, hw, rfl⟩
        have hw' := hS'A' hw; rcases hw'.1 with ⟨u, huA, hwu⟩
        have huw : a₀ + w = u := by
          change -a₀ + u = w at hwu; rw [← hwu]; abel
        have hmem_A : a₀ + w ∈ A := by rw [huw]; exact huA
        refine ⟨hmem_A, fun h ↦ hw'.2 ?_⟩
        rw [Set.mem_singleton_iff] at h ⊢
        have heq : a₀ + w = a₀ + 0 := by rw [add_zero]; exact h
        exact add_left_cancel heq
      have hoc : openChamberOfCloserSet a₀ A (S : Set _) =
          a₀ +ᵥ openChamberOfCloserSet 0 A' (S' : Set _) := by
        have h := openChamberOfCloserSet_vadd a₀ 0 A' (S' : Set _)
        rw [vadd_eq_add, add_zero] at h
        have hAeq : a₀ +ᵥ A' = A := by ext z; simp [A']
        rw [hAeq, ← hS_coe] at h; exact h
      have hy_mem : a₀ + y' ∈ openChamberOfCloserSet a₀ A (S : Set _) := by
        rw [hoc]; exact ⟨y', ⟨hy1', hy2'⟩, rfl⟩
      refine ⟨S, hSA, by simpa [S] using hS'c, ⟨a₀ + y', hy_mem⟩,
        a₀ + y', subset_closure hy_mem, ?_⟩
      simpa [dist_eq_norm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hyd
    let F₁ := ((hA x (dist x a₀ + 2)).sdiff (t := {a₀})).toFinset
    have hS_sub_F₁ : ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set _) ⊆ A \ {a₀} →
        (openChamberOfCloserSet a₀ A (S : Set _) ∩ Metric.ball x 1).Nonempty →
        S ⊆ F₁ := fun S hSA ⟨z, hz, hzx⟩ a ha ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_inter_iff, Metric.mem_closedBall,
        dist_comm, Set.mem_singleton_iff]
      have h1 : dist x a ≤ dist x z + dist z a := dist_triangle x z a
      have h2 : dist z a < dist z a₀ := hz.1 a ha
      have h3 : dist z a₀ ≤ dist z x + dist x a₀ := dist_triangle z x a₀
      rw [Metric.mem_ball] at hzx; rw [dist_comm z x] at hzx h3
      exact ⟨⟨(hSA ha).1, by linarith⟩, (hSA ha).2⟩
    let valid : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
      (F₁.powersetCard (k - 1)).filter fun S ↦
        (openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d)))).Nonempty
    have hmem_valid : ∀ n : ℕ, ∃ S ∈ valid,
        ∃ z ∈ closure (openChamberOfCloserSet a₀ A (S : Set _)),
          dist x z < 1 / ((n : ℝ) + 2) := fun n ↦ by
      obtain ⟨S, hSA, hSc, hne, z, hzcl, hdz⟩ :=
        hnear (1 / ((n : ℝ) + 2)) (by positivity)
      have hball1 : (openChamberOfCloserSet a₀ A (S : Set _) ∩ Metric.ball x 1).Nonempty := by
        obtain ⟨z', hz'cl, hz'd⟩ : ∃ z' ∈ openChamberOfCloserSet a₀ A (S : Set _),
            dist z z' < 1 / 4 :=
          Metric.mem_closure_iff.1 hzcl (1 / 4) (by norm_num)
        have hdxz' : dist x z' < 1 := by
          have h1 := dist_triangle x z z'
          have h2 : (1 / ((n : ℝ) + 2) : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith
        exact ⟨z', hz'cl, Metric.mem_ball.2 (dist_comm x z' ▸ hdxz')⟩
      have hSF₁ : S ∈ valid := Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
        ⟨hS_sub_F₁ S hSA hball1, hSc⟩, hne⟩
      exact ⟨S, hSF₁, z, hzcl, hdz⟩
    choose Sn hSn_mem zn hzn_cl hzn_dist using hmem_valid
    obtain ⟨S₀, hS₀_inf⟩ :=
      Finite.exists_infinite_fiber (fun n ↦ (⟨Sn n, hSn_mem n⟩ : valid))
    have hS₀_val := Finset.mem_filter.1 S₀.2
    have hS₀_pow := Finset.mem_powersetCard.1 hS₀_val.1
    refine ⟨closure (openChamberOfCloserSet a₀ A (S₀.1 : Set _)),
      ⟨S₀.1, fun a ha ↦ ?_, hS₀_pow.2, hS₀_val.2, rfl⟩,
      isClosed_closure.mem_of_frequently_of_tendsto (f := zn) (b := Filter.atTop) ?_ ?_⟩
    · have haF := hS₀_pow.1 ha; rw [Set.Finite.mem_toFinset] at haF; exact ⟨haF.1.1, haF.2⟩
    · rw [Filter.frequently_atTop]; intro N
      have hinf_set : ((fun n ↦ (⟨Sn n, hSn_mem n⟩ : valid)) ⁻¹' {S₀}).Infinite :=
        Set.infinite_coe_iff.1 hS₀_inf
      obtain ⟨n, hn_ge, hn_eq⟩ := Filter.frequently_atTop.1
        (Nat.cofinite_eq_atTop ▸ hinf_set.frequently_cofinite) N
      have hn_eq' : Sn n = S₀.1 := congrArg Subtype.val (Set.mem_preimage.1 hn_eq)
      exact ⟨n, hn_ge, hn_eq' ▸ hzn_cl n⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith)
      exact (hzn_dist n).trans_le (h1.trans hN.le)
  · rintro _ ⟨C, hC, hxC⟩; exact hC.subset_brillouinZone hA hxC

end Chambers

/-! ### Section 2.5: Perturbations of the Integer Lattice -/

section Perturbations

variable {d : ℕ}


/-- A map $\psi : (\mathrm{Fin}\, d \to \mathbb{Z}) \to \mathbb{R}^d$ is a perturbation if it is
injective and fixes $0$. -/
def IsPerturbation (ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Function.Injective ψ ∧ ψ 0 = 0

lemma isPerturbation_def (ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    IsPerturbation ψ = (Function.Injective ψ ∧ ψ 0 = 0) := rfl

@[simp, grind =]
theorem isPerturbation_iff {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} :
    IsPerturbation ψ ↔ Function.Injective ψ ∧ ψ 0 = 0 := Iff.rfl

/-- A perturbation is bounded if the displacements $d(a, \psi(a))$ are uniformly bounded above. -/
def IsBoundedPerturbation (ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsPerturbation ψ ∧ BddAbove (Set.range fun a ↦ dist (intVec a) (ψ a))

lemma isBoundedPerturbation_def (ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    IsBoundedPerturbation ψ =
      (IsPerturbation ψ ∧ BddAbove (Set.range fun a ↦ dist (intVec a) (ψ a))) := rfl

@[simp, grind =]
theorem isBoundedPerturbation_iff {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} :
    IsBoundedPerturbation ψ ↔
      IsPerturbation ψ ∧ BddAbove (Set.range fun a ↦ dist (intVec a) (ψ a)) := Iff.rfl

/-- The magnitude $\sup_{a \in \mathbb{Z}^d} d(a, \psi(a))$ of a perturbation $\psi$. -/
noncomputable def perturbationMagnitude (ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (Set.range fun a ↦ dist (intVec a) (ψ a))

lemma perturbationMagnitude_def (ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) :
    perturbationMagnitude ψ = sSup (Set.range fun a ↦ dist (intVec a) (ψ a)) := rfl

theorem perturbationMagnitude_nonneg {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)}
    (hψ : IsBoundedPerturbation ψ) : 0 ≤ perturbationMagnitude ψ := by
  have h0 : (0 : ℝ) = dist (intVec 0) (ψ 0) := by simp [hψ.1.2]
  rw [h0]
  exact le_csSup hψ.2 ⟨0, rfl⟩

theorem dist_intVec_le_perturbationMagnitude {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)}
    (hψ : IsBoundedPerturbation ψ) (a : Fin d → ℤ) :
    dist (intVec a) (ψ a) ≤ perturbationMagnitude ψ :=
  le_csSup hψ.2 ⟨a, rfl⟩

/-- A perturbation $\psi$ has strength $\tau \ge 0$ if $|\psi(a)_i - a_i| \le \tau$ for all
$a \ne 0$ and all coordinates $i$. -/
def HasPerturbationStrength (ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : Prop :=
  IsPerturbation ψ ∧ 0 ≤ τ ∧ ∀ a ≠ 0, ∀ i : Fin d, |ψ a i - (a i : ℝ)| ≤ τ

lemma hasPerturbationStrength_def (ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    HasPerturbationStrength ψ τ =
      (IsPerturbation ψ ∧ 0 ≤ τ ∧ ∀ a ≠ 0, ∀ i : Fin d, |ψ a i - (a i : ℝ)| ≤ τ) := rfl

@[simp, grind =]
theorem hasPerturbationStrength_iff {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} {τ : ℝ} :
    HasPerturbationStrength ψ τ ↔
      IsPerturbation ψ ∧ 0 ≤ τ ∧ ∀ a ≠ 0, ∀ i : Fin d, |ψ a i - (a i : ℝ)| ≤ τ := Iff.rfl

theorem HasPerturbationStrength.isBoundedPerturbation
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hψ : HasPerturbationStrength ψ τ) : IsBoundedPerturbation ψ := by
  refine ⟨hψ.1, ⟨Real.sqrt d * τ, ?_⟩⟩
  rintro _ ⟨a, rfl⟩
  by_cases ha : a = 0
  · subst ha; change dist (intVec 0) (ψ 0) ≤ Real.sqrt d * τ
    rw [intVec_zero, hψ.1.2, dist_self]; exact mul_nonneg (Real.sqrt_nonneg d) hψ.2.1
  · have hsq : dist (intVec a) (ψ a) ^ 2 ≤ (Real.sqrt d * τ) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖(intVec a - ψ a) i‖ ^ 2
          = ∑ i : Fin d, |ψ a i - (a i : ℝ)| ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            simp only [PiLp.sub_apply, intVec_apply, Real.norm_eq_abs, sq_abs, abs_sub_comm]
        _ ≤ ∑ _i : Fin d, τ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have := hψ.2.2 a ha i; gcongr
        _ = (d : ℝ) * τ ^ 2 := by simp
    nlinarith [dist_nonneg (x := intVec a) (y := ψ a), mul_nonneg (Real.sqrt_nonneg d) hψ.2.1]

theorem IsPerturbation.zero_mem_range {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)}
    (hψ : IsPerturbation ψ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ Set.range ψ := ⟨0, hψ.2⟩

theorem IsBoundedPerturbation.isLocallyFinitePointSet
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    IsLocallyFinitePointSet (Set.range ψ) := fun x r ↦ by
  let τ := perturbationMagnitude ψ
  have hpre : (ψ ⁻¹' Metric.closedBall x r).Finite :=
    ((isLocallyFinitePointSet_intLattice x (r + τ)).preimage intVec_injective.injOn).subset
      fun a ha ↦ ⟨intVec_mem_intLattice a, Metric.mem_closedBall.2 (by
        have ha' := Metric.mem_closedBall.1 ha
        calc dist (intVec a) x ≤ dist (intVec a) (ψ a) + dist (ψ a) x := dist_triangle _ _ _
          _ ≤ τ + r := add_le_add (dist_intVec_le_perturbationMagnitude hψ a) ha'
          _ = r + τ := add_comm _ _)⟩
  have himg : Set.range ψ ∩ Metric.closedBall x r = ψ '' (ψ ⁻¹' Metric.closedBall x r) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨⟨a, ha⟩, hy⟩ ↦ ⟨a, ha ▸ hy, ha⟩, fun ⟨a, ha, ha'⟩ ↦ ⟨⟨a, ha'⟩, ha' ▸ ha⟩⟩
  rw [himg]; exact hpre.image ψ

theorem IsBoundedPerturbation.isCoarselyDense
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    IsCoarselyDense (Set.range ψ) := fun u hu c ↦ by
  let τ := perturbationMagnitude ψ
  have hinf := isCoarselyDense_intLattice u hu (c + ‖u‖ * τ)
  have hpre : (intVec ⁻¹' (intLattice d ∩ {x | c + ‖u‖ * τ < inner ℝ u x})).Infinite :=
    hinf.preimage fun x hx ↦ range_intVec ▸ hx.1
  refine ((Set.infinite_image_iff hψ.1.1.injOn).2 hpre).mono ?_
  rintro _ ⟨a, ⟨_, hac⟩, rfl⟩
  refine ⟨⟨a, rfl⟩, ?_⟩
  rw [Set.mem_ofPred_eq] at hac ⊢
  have hdiff : |inner ℝ u (ψ a) - inner ℝ u (intVec a)| ≤ ‖u‖ * τ := by
    rw [← inner_sub_right]
    calc |inner ℝ u (ψ a - intVec a)|
        ≤ ‖u‖ * ‖ψ a - intVec a‖ := abs_real_inner_le_norm _ _
      _ = ‖u‖ * dist (intVec a) (ψ a) := by rw [dist_comm, dist_eq_norm]
      _ ≤ ‖u‖ * τ := mul_le_mul_of_nonneg_left (dist_intVec_le_perturbationMagnitude hψ a)
          (norm_nonneg u)
  linarith [(abs_le.1 hdiff).1]

theorem IsBoundedPerturbation.isCompact_brillouinZone {k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    IsCompact (brillouinZone k 0 (Set.range ψ)) := by
  have hlf := hψ.isLocallyFinitePointSet; have hcd := hψ.isCoarselyDense
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by
    simp [S, PiLp.norm_single]⟩
  obtain ⟨u₀, _, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn hS_ne
    (continuousOn_domRayRadius hlf hcd hψ.1.zero_mem_range hk)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_brillouinZone hlf)
    ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨max (domRayRadius k (Set.range ψ) u₀) 0 + 1,
      fun x hx ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [norm_zero]; positivity
  · have hxn := norm_pos_iff.2 hx0; let u := ‖x‖⁻¹ • x
    have hu : u ∈ S := by
      simp [S, u, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne']
    have hx_eq : x = ‖x‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    have hle := (mem_brillouinDom_smul_iff hcd hk hu hxn.le).1
      (hx_eq ▸ brillouinZone_subset_brillouinDom hk hx)
    have hmax_u : domRayRadius k (Set.range ψ) u ≤ domRayRadius k (Set.range ψ) u₀ := hmax hu
    linarith [le_max_left (domRayRadius k (Set.range ψ) u₀) 0]

theorem IsBoundedPerturbation.nonempty_brillouinZone {k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ) :
    (brillouinZone k 0 (Set.range ψ)).Nonempty := by
  have hlf := hψ.isLocallyFinitePointSet; have hcd := hψ.isCoarselyDense
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact ⟨0, by
      rw [brillouinZone_one_eq_voronoiCell hψ.1.zero_mem_range]
      exact Metric.self_mem_voronoiCell _ _⟩
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [e₀, PiLp.norm_single]
    have hk1 : 1 ≤ k - 1 := by omega
    have hr := domRayRadius_pos hlf hcd hψ.1.zero_mem_range hk1 he₀
    refine ⟨domRayRadius (k - 1) (Set.range ψ) e₀ • e₀, ?_⟩
    rw [mem_brillouinZone_smul_iff hlf hcd hψ.1.zero_mem_range hk2 he₀ hr.le]
    exact ⟨le_rfl, domRayRadius_mono (Nat.sub_le k 1) hlf hcd hψ.1.zero_mem_range hk1 he₀⟩

end Perturbations

end Papers.arxiv_2204_01077

end
