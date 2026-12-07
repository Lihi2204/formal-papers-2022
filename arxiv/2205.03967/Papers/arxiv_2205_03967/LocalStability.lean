module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Flint, Nick Golding, Peter Vesk, Yan
   Wang, Aihua Xia, "The saturated pairwise interaction Gibbs point process as a joint species
   distribution model", arXiv:2205.03967 (v2), https://arxiv.org/abs/2205.03967, DOI:
   https://doi.org/10.1111/rssc.12596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03967.Potentials

/-!
# Local Stability Lemma and Pentagon Sharpness Witness (`arXiv:2205.03967v2`)

Formalizes Lemma 1 of the supplementary material (`lem:AihuaLemma`), including both the universal
planar $5N$ upper bound on the marginal short-range interaction gain and its exact attainment via a
rational five-cluster unit-circle configuration (`fig:ConfigurationAttainingBound`).

## Main declarations

- `Papers.«arxiv-2205.03967».plane_norm_sq`, `plane_mk_apply_zero`, `plane_mk_apply_one`,
  `not_exists_six_unit_circle_dot_lt_half`, `not_exists_six_plane_vectors_dist_gt`: planar
  geometric kissing-number bound proving that no six nonzero vectors $v_0, \dots, v_5 \in
  \mathbb{R}^2$ satisfy $\|v_i - v_j\| > \|v_i\| \ge \|v_j\| > 0$ for all $i < j$ (i.e. pairwise
  angles strictly exceeding $60^\circ$).
- `Papers.«arxiv-2205.03967».aihua_local_stability_card_le`,
  `aihua_local_stability_bounds`: Lemma 1 of the supplementary material (`lem:AihuaLemma`, Part 1),
  proving $0 \le \sum_{z \in \omega} [u(z, (\omega \setminus \{z\}) \cup \{z_0\}) -
  u(z, \omega \setminus \{z\})] \le 5N$ for every $N \in \mathbb{N}$, every weakly decreasing
  $[0, 1]$-valued potential $\varphi$, every $z_0 \in \mathbb{S}$, and every finite configuration
  $\omega \in \mathcal{N}$.
- `Papers.«arxiv-2205.03967».pentagonClusterConfig`,
  `aihua_local_stability_bound_attained`: Lemma 1 of the supplementary material (`lem:AihuaLemma`,
  Part 2 and Figure 1 `fig:ConfigurationAttainingBound`), constructing for every $N \ge 1$ an
  explicit $5N$-point configuration of distinct spatial locations within $0.01$ of five vertices on
  the unit circle around $x$ that attains the upper bound $5N$ for $\varphi = \mathbf{1}_{[0, 1]}$.

## Source correspondence

- `supplementary_material.tex`:
  - §4, `\label{lem:AihuaLemma}`, `\label{eq:BoundToProve}`,
    `\label{fig:ConfigurationAttainingBound}` (lines 225–366):
    `not_exists_six_unit_circle_dot_lt_half`, `not_exists_six_plane_vectors_dist_gt`,
    `aihua_local_stability_card_le`, `aihua_local_stability_bounds`,
    `pentagonClusterConfig`, `aihua_local_stability_bound_attained`.
-/

public section

namespace Papers.arxiv_2205_03967

open Finset Real

/-! ### Planar 6-point kissing and angular separation geometry -/

theorem plane_norm_sq (v : Plane) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

theorem plane_mk_apply_zero (x y : ℝ) :
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] 0 = x := rfl

theorem plane_mk_apply_one (x y : ℝ) :
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] 1 = y := rfl

/-- Two unit vectors $(A_1, B_1)$ and $(A_2, B_2)$ in the central sector
$-1/2 \le A_i \le 1/2$ with $B_1 B_2 \ge 0$ have inner product $A_1 A_2 + B_1 B_2 \ge 1/2$. -/
private theorem dot_ge_half_of_abs_le_half {A₁ B₁ A₂ B₂ : ℝ}
    (h₁ : A₁ ^ 2 + B₁ ^ 2 = 1) (h₂ : A₂ ^ 2 + B₂ ^ 2 = 1)
    (hA₁_lo : -1 / 2 ≤ A₁) (hA₁_hi : A₁ ≤ 1 / 2)
    (hA₂_lo : -1 / 2 ≤ A₂) (hA₂_hi : A₂ ≤ 1 / 2)
    (hB : 0 ≤ B₁ * B₂) :
    1 / 2 ≤ A₁ * A₂ + B₁ * B₂ := by
  have hB₁_sq : 3 / 4 ≤ B₁ ^ 2 := by
    have hA₁_sq : A₁ ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hB₂_sq : 3 / 4 ≤ B₂ ^ 2 := by
    have hA₂_sq : A₂ ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hB_prod_sq : (3 / 4 : ℝ) ^ 2 ≤ (B₁ * B₂) ^ 2 := by
    calc (3 / 4 : ℝ) ^ 2 = (3 / 4) * (3 / 4) := by ring
      _ ≤ B₁ ^ 2 * B₂ ^ 2 := mul_le_mul hB₁_sq hB₂_sq (by norm_num) (by positivity)
      _ = (B₁ * B₂) ^ 2 := by ring
  have hB_prod : 3 / 4 ≤ B₁ * B₂ := by nlinarith
  have hA_prod : -1 / 4 ≤ A₁ * A₂ := by nlinarith
  linarith

/-- Two unit vectors $(A_1, B_1)$ and $(A_2, B_2)$ in the left sector $A_i \le -1/2$ with
$B_1 B_2 \ge 0$ have inner product $A_1 A_2 + B_1 B_2 \ge 1/2$. -/
private theorem dot_ge_half_of_le_neg_half {A₁ B₁ A₂ B₂ : ℝ}
    (h₁ : A₁ ^ 2 + B₁ ^ 2 = 1) (h₂ : A₂ ^ 2 + B₂ ^ 2 = 1)
    (hA₁ : A₁ ≤ -1 / 2) (hA₂ : A₂ ≤ -1 / 2)
    (hB : 0 ≤ B₁ * B₂) :
    1 / 2 ≤ A₁ * A₂ + B₁ * B₂ := by
  have hA₁_sq : 1 / 4 ≤ A₁ ^ 2 := by nlinarith
  have hA₂_sq : 1 / 4 ≤ A₂ ^ 2 := by nlinarith
  have hB₁_sq : B₁ ^ 2 ≤ 3 / 4 := by linarith
  have hB₂_sq : B₂ ^ 2 ≤ 3 / 4 := by linarith
  have hA₁_le_one : A₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg B₁]
  have hA₂_le_one : A₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg B₂]
  have hX_sq : (A₁ * B₂) ^ 2 ≤ 3 / 4 := by
    calc (A₁ * B₂) ^ 2 = A₁ ^ 2 * B₂ ^ 2 := by ring
      _ ≤ 1 * (3 / 4) := mul_le_mul hA₁_le_one hB₂_sq (sq_nonneg B₂) zero_le_one
      _ = 3 / 4 := one_mul _
  have hY_sq : (A₂ * B₁) ^ 2 ≤ 3 / 4 := by
    calc (A₂ * B₁) ^ 2 = A₂ ^ 2 * B₁ ^ 2 := by ring
      _ ≤ 1 * (3 / 4) := mul_le_mul hA₂_le_one hB₁_sq (sq_nonneg B₁) zero_le_one
      _ = 3 / 4 := one_mul _
  have hXY : 0 ≤ (A₁ * B₂) * (A₂ * B₁) := by
    have hA_pos : 0 ≤ A₁ * A₂ := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    calc (0 : ℝ) ≤ (A₁ * A₂) * (B₁ * B₂) := mul_nonneg hA_pos hB
      _ = (A₁ * B₂) * (A₂ * B₁) := by ring
  have hdiff_sq : (A₁ * B₂ - A₂ * B₁) ^ 2 ≤ 3 / 4 := by
    rcases le_total (A₁ * B₂) (A₂ * B₁) with hle | hle
    · by_cases h0 : 0 ≤ A₁ * B₂
      · nlinarith
      · have hY0 : A₂ * B₁ ≤ 0 := by nlinarith
        nlinarith
    · by_cases h0 : 0 ≤ A₂ * B₁
      · nlinarith
      · have hX0 : A₁ * B₂ ≤ 0 := by nlinarith
        nlinarith
  have hdot_sq : 1 / 4 ≤ (A₁ * A₂ + B₁ * B₂) ^ 2 := by
    have hid : (A₁ * A₂ + B₁ * B₂) ^ 2 + (A₁ * B₂ - A₂ * B₁) ^ 2 = 1 := by
      calc (A₁ * A₂ + B₁ * B₂) ^ 2 + (A₁ * B₂ - A₂ * B₁) ^ 2
          = (A₁ ^ 2 + B₁ ^ 2) * (A₂ ^ 2 + B₂ ^ 2) := by ring
        _ = 1 := by rw [h₁, h₂, mul_one]
    linarith
  have hdot_pos : 0 ≤ A₁ * A₂ + B₁ * B₂ := by
    have hA_pos : 0 ≤ A₁ * A₂ := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  nlinarith

/-- There do not exist six unit vectors in $\mathbb{R}^2$ whose pairwise inner products are all
strictly less than $1/2 = \cos(60^\circ)$ (`supplementary_material.tex` §4, line 303). -/
theorem not_exists_six_unit_circle_dot_lt_half
    (a b : Fin 6 → ℝ)
    (h_unit : ∀ i : Fin 6, (a i) ^ 2 + (b i) ^ 2 = 1)
    (h_dot : ∀ i j : Fin 6, i ≠ j → a i * a j + b i * b j < 1 / 2) :
    False := by
  let A : Fin 5 → ℝ := fun k ↦ a 0 * a k.succ + b 0 * b k.succ
  let B : Fin 5 → ℝ := fun k ↦ a 0 * b k.succ - b 0 * a k.succ
  have hAB_unit : ∀ k : Fin 5, (A k) ^ 2 + (B k) ^ 2 = 1 := by
    intro k
    calc (A k) ^ 2 + (B k) ^ 2
        = ((a 0) ^ 2 + (b 0) ^ 2) * ((a k.succ) ^ 2 + (b k.succ) ^ 2) := by
          dsimp [A, B]; ring
      _ = 1 := by rw [h_unit 0, h_unit k.succ, mul_one]
  have hAB_dot : ∀ k l : Fin 5, k ≠ l → A k * A l + B k * B l < 1 / 2 := by
    intro k l hkl
    have h_eq : A k * A l + B k * B l =
        ((a 0) ^ 2 + (b 0) ^ 2) * (a k.succ * a l.succ + b k.succ * b l.succ) := by
      dsimp [A, B]; ring
    rw [h_eq, h_unit 0, one_mul]
    exact h_dot k.succ l.succ (Fin.succ_injective _ |>.ne hkl)
  have hA_lt : ∀ k : Fin 5, A k < 1 / 2 := by
    intro k
    exact h_dot 0 k.succ (Fin.succ_ne_zero k).symm
  classical
  let sector : Fin 5 → Fin 4 := fun k ↦
    if -1 / 2 ≤ A k then
      if 0 ≤ B k then 0 else 1
    else
      if 0 ≤ B k then 2 else 3
  obtain ⟨k, l, hkl, hsec⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt sector
      (by decide : Fintype.card (Fin 4) < Fintype.card (Fin 5))
  have hlt := hAB_dot k l hkl
  dsimp [sector] at hsec
  by_cases hAk : -1 / 2 ≤ A k <;> by_cases hAl : -1 / 2 ≤ A l <;>
    by_cases hBk : 0 ≤ B k <;> by_cases hBl : 0 ≤ B l <;>
    simp only [hAk, hAl, hBk, hBl, ↓reduceIte] at hsec
  · have hge := dot_ge_half_of_abs_le_half (hAB_unit k) (hAB_unit l)
      hAk (hA_lt k).le hAl (hA_lt l).le (mul_nonneg hBk hBl)
    linarith
  · exact False.elim ( by revert hsec; decide )
  · exact False.elim ( by revert hsec; decide )
  · have hge := dot_ge_half_of_abs_le_half (hAB_unit k) (hAB_unit l)
      hAk (hA_lt k).le hAl (hA_lt l).le
      (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hBk) (le_of_not_ge hBl))
    linarith
  · exact False.elim ( by revert hsec; decide )
  · exact False.elim ( by revert hsec; decide )
  · exact False.elim ( by revert hsec; decide )
  · exact False.elim ( by revert hsec; decide )
  · exact False.elim ( by revert hsec; decide )
  · exact False.elim ( by revert hsec; decide )
  · exact False.elim ( by revert hsec; decide )
  · exact False.elim ( by revert hsec; decide )
  · have hge := dot_ge_half_of_le_neg_half (hAB_unit k) (hAB_unit l)
      (le_of_not_ge hAk) (le_of_not_ge hAl) (mul_nonneg hBk hBl)
    linarith
  · exact False.elim ( by revert hsec; decide )
  · exact False.elim ( by revert hsec; decide )
  · have hge := dot_ge_half_of_le_neg_half (hAB_unit k) (hAB_unit l)
      (le_of_not_ge hAk) (le_of_not_ge hAl)
      (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hBk) (le_of_not_ge hBl))
    linarith

/-- There do not exist six planar points $x_0, \dots, x_5 \in \mathbb{R}^2$ around a center $x$
satisfying $\|x_i - x_j\| > \|x_i - x\| \ge \|x_j - x\|$ for all $i < j$
(`supplementary_material.tex` §4, lines 289–304). -/
theorem not_exists_six_plane_vectors_dist_gt
    (x : Plane) (pts : Fin 6 → Plane)
    (h_mono : ∀ i j : Fin 6, i < j → ‖pts j - x‖ ≤ ‖pts i - x‖)
    (h_dist : ∀ i j : Fin 6, i < j → ‖pts i - x‖ < ‖pts i - pts j‖) :
    False := by
  have h_pos : ∀ i : Fin 6, 0 < ‖pts i - x‖ := by
    intro i
    by_cases hi5 : i < 5
    · have h1 := h_mono i 5 hi5
      have h2 := h_dist i 5 hi5
      by_contra hnot
      have hzero : ‖pts i - x‖ = 0 := le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
      have hzero5 : ‖pts 5 - x‖ = 0 := le_antisymm (h1.trans_eq hzero) (norm_nonneg _)
      rw [norm_eq_zero, sub_eq_zero] at hzero hzero5
      rw [hzero, hzero5, sub_self, norm_zero] at h2
      exact lt_irrefl 0 h2
    · have hi_eq : i = 5 := Fin.ext (by omega)
      subst hi_eq
      have h1 := h_mono 0 5 (by decide)
      have h2 := h_dist 0 5 (by decide)
      by_contra hnot
      have hzero5 : ‖pts 5 - x‖ = 0 := le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
      rw [norm_eq_zero, sub_eq_zero] at hzero5
      rw [hzero5] at h2
      exact lt_irrefl _ h2
  let v : Fin 6 → Plane := fun i ↦ pts i - x
  let a : Fin 6 → ℝ := fun i ↦ v i 0 / ‖v i‖
  let b : Fin 6 → ℝ := fun i ↦ v i 1 / ‖v i‖
  have h_unit : ∀ i : Fin 6, (a i) ^ 2 + (b i) ^ 2 = 1 := by
    intro i
    have hne : ‖v i‖ ≠ 0 := (h_pos i).ne'
    dsimp [a, b]
    rw [div_pow, div_pow, ← add_div, ← plane_norm_sq (v i),
      div_self (pow_ne_zero 2 hne)]
  have h_dot_lt : ∀ i j : Fin 6, i < j → a i * a j + b i * b j < 1 / 2 := by
    intro i j hij
    have h1 : ‖v i‖ ^ 2 < ‖pts i - pts j‖ ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_pos (h_pos i), abs_of_pos (lt_trans (h_pos i) (h_dist i j hij))]
        exact h_dist i j hij)
    have hsub : pts i - pts j = v i - v j := by dsimp [v]; abel
    rw [hsub, plane_norm_sq (v i), plane_norm_sq (v i - v j)] at h1
    have hj_sq := plane_norm_sq (v j)
    have h2 : 2 * (v i 0 * v j 0 + v i 1 * v j 1) < ‖v j‖ ^ 2 := by
      have hdiff0 : (v i - v j) 0 = v i 0 - v j 0 := rfl
      have hdiff1 : (v i - v j) 1 = v i 1 - v j 1 := rfl
      rw [hdiff0, hdiff1] at h1
      linarith
    have h3 : ‖v j‖ ^ 2 ≤ ‖v i‖ * ‖v j‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h_mono i j hij) (h_pos j).le
    have h4 : 2 * (v i 0 * v j 0 + v i 1 * v j 1) < ‖v i‖ * ‖v j‖ :=
      lt_of_lt_of_le h2 h3
    have hprod_pos : 0 < ‖v i‖ * ‖v j‖ := mul_pos (h_pos i) (h_pos j)
    dsimp [a, b]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_lt_iff₀ hprod_pos]
    linarith
  apply not_exists_six_unit_circle_dot_lt_half a b h_unit
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h_dot_lt i j hlt
  · have h := h_dot_lt j i hgt
    linarith

/-! ### Supplementary §4: Lemma 1 (`lem:AihuaLemma`) — Local stability upper bound and attainment -/

/-- The support set $S_N := \{z \in \omega : u(z, (\omega \setminus \{z\}) \cup \{z_0\}) \ne
u(z, \omega \setminus \{z\})\}$ from the proof of Lemma 1 (`supplementary_material.tex` §4,
line 245). -/
noncomputable def activeInsertionSet {p : ℕ} [DecidableEq (Individual p)]
    (φ : ℝ → ℝ) (N : ℕ) (z₀ : Individual p) (ω : Finset (Individual p)) :
    Finset (Individual p) :=
  by
    classical
    exact ω.filter (fun z ↦
      saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω.erase z)) (N : ℕ∞) ≠
        saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω.erase z) (N : ℕ∞))

/-- For every $z \in S_N$, at most $N$ points $w \in \omega$ satisfy
$\varphi(\|x_z - x_0\|) \le \varphi(\|x_z - x_w\|)$ (`supplementary_material.tex` §4,
lines 273–288). -/
theorem card_filter_le_of_mem_activeInsertionSet {p : ℕ} [DecidableEq (Individual p)]
    (φ : ℝ → ℝ) (N : ℕ) (z₀ : Individual p) (ω : Finset (Individual p))
    (hφ_zero : ∀ r ≥ 0, φ r ≤ φ 0)
    {z : Individual p} (hz : z ∈ activeInsertionSet φ N z₀ ω) :
    (ω.filter (fun w ↦ φ ‖indLoc z - indLoc z₀‖ ≤ φ ‖indLoc z - indLoc w‖)).card ≤ N := by
  classical
  unfold activeInsertionSet at hz
  rw [mem_filter] at hz
  rcases hz with ⟨hz_ω, hz_ne⟩
  let B := (ω.erase z).filter (fun w ↦ φ ‖indLoc z - indLoc z₀‖ ≤ φ ‖indLoc z - indLoc w‖)
  have hB_card_lt : B.card < N := by
    by_contra hnot
    push Not at hnot
    apply hz_ne
    apply le_antisymm
    · rw [saturatedSum_le_iff]
      intro η hη hcard
      have hcard' : η.card ≤ N := Nat.cast_le.mp hcard
      by_cases hz₀ : z₀ ∈ η
      · have hη_erase_sub : η.erase z₀ ⊆ ω.erase z := by
          intro w hw
          have hw' := hη (mem_of_mem_erase hw)
          rcases mem_insert.mp hw' with rfl | hw_ω
          · exact False.elim ((notMem_erase w η) hw)
          · exact hw_ω
        have hη_erase_lt : (η.erase z₀).card < B.card := by
          have h1 : (η.erase z₀).card < η.card := card_erase_lt_of_mem hz₀
          omega
        have hnot_sub : ¬(B ⊆ η.erase z₀) := fun hsub ↦
          not_le_of_gt hη_erase_lt (card_le_card hsub)
        rw [not_subset] at hnot_sub
        rcases hnot_sub with ⟨w₀, hw₀_B, hw₀_notMem⟩
        have hw₀_erase : w₀ ∈ ω.erase z := (mem_filter.mp hw₀_B).1
        have hw₀_φ : φ ‖indLoc z - indLoc z₀‖ ≤ φ ‖indLoc z - indLoc w₀‖ :=
          (mem_filter.mp hw₀_B).2
        let η' := insert w₀ (η.erase z₀)
        have hη'_sub : η' ⊆ ω.erase z :=
          insert_subset_iff.mpr ⟨hw₀_erase, hη_erase_sub⟩
        have hη'_card : (η'.card : ℕ∞) ≤ (N : ℕ∞) := by
          rw [Nat.cast_le, card_insert_of_notMem hw₀_notMem, card_erase_of_mem hz₀,
            Nat.sub_add_cancel (card_pos.mpr ⟨z₀, hz₀⟩)]
          exact hcard'
        have hsum_le :
            (∑ w ∈ η, φ ‖indLoc z - indLoc w‖) ≤ ∑ w ∈ η', φ ‖indLoc z - indLoc w‖ := by
          rw [← sum_erase_add _ _ hz₀, sum_insert hw₀_notMem]
          linarith
        exact hsum_le.trans (sum_le_saturatedSum _ hη'_sub hη'_card)
      · have hη_sub : η ⊆ ω.erase z := by
          intro w hw
          rcases mem_insert.mp (hη hw) with rfl | hw_ω
          · exact False.elim (hz₀ hw)
          · exact hw_ω
        exact sum_le_saturatedSum _ hη_sub hcard
    · exact saturatedSum_mono_set _ (subset_insert z₀ (ω.erase z)) (N : ℕ∞)
  have hz_mem_filter :
      z ∈ ω.filter (fun w ↦ φ ‖indLoc z - indLoc z₀‖ ≤ φ ‖indLoc z - indLoc w‖) := by
    rw [mem_filter]
    refine ⟨hz_ω, ?_⟩
    rw [sub_self, norm_zero]
    exact hφ_zero _ (norm_nonneg _)
  have hB_eq :
      B = (ω.filter (fun w ↦ φ ‖indLoc z - indLoc z₀‖ ≤ φ ‖indLoc z - indLoc w‖)).erase z :=
    filter_erase _ _ _
  rw [hB_eq, card_erase_of_mem hz_mem_filter] at hB_card_lt
  omega

/-- Inductive greedy extraction of an $(m + 1)$-element decreasing-distance chain from any subset
$A \subseteq S_N$ with $|A| > m \cdot N$ (`supplementary_material.tex` §4, lines 253–288). -/
private theorem exists_chain_of_mul_lt_card {p : ℕ} [DecidableEq (Individual p)]
    (φ : ℝ → ℝ) (N : ℕ) (z₀ : Individual p) (ω : Finset (Individual p))
    (hφ_zero : ∀ r ≥ 0, φ r ≤ φ 0) :
    ∀ (m : ℕ) (A : Finset (Individual p)),
      A ⊆ activeInsertionSet φ N z₀ ω →
      m * N < A.card →
      ∃ f : Fin (m + 1) → Individual p,
        (∀ i : Fin (m + 1), f i ∈ A) ∧
        (∀ i j : Fin (m + 1), i < j →
          ‖indLoc (f j) - indLoc z₀‖ ≤ ‖indLoc (f i) - indLoc z₀‖ ∧
          φ ‖indLoc (f i) - indLoc (f j)‖ < φ ‖indLoc (f i) - indLoc z₀‖) := by
  intro m
  induction m with
  | zero =>
    intro A _ hcard
    rw [zero_mul, card_pos] at hcard
    rcases hcard with ⟨z₁, hz₁⟩
    refine ⟨fun _ ↦ z₁, fun _ ↦ hz₁, fun i j hij ↦ ?_⟩
    exact False.elim (by omega)
  | succ m ih =>
    intro A hA_sub hcard
    have hA_ne : A.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
    obtain ⟨z₁, hz₁_A, hz₁_max⟩ :=
      exists_max_image A (fun z ↦ ‖indLoc z - indLoc z₀‖) hA_ne
    classical
    let V := A.filter (fun w ↦ φ ‖indLoc z₁ - indLoc z₀‖ ≤ φ ‖indLoc z₁ - indLoc w‖)
    let A' := A.filter (fun w ↦ ¬(φ ‖indLoc z₁ - indLoc z₀‖ ≤ φ ‖indLoc z₁ - indLoc w‖))
    have hV_add_A' : V.card + A'.card = A.card :=
      card_filter_add_card_filter_not _
    have hV_le : V.card ≤ N := by
      have hV_sub : V ⊆
          ω.filter (fun w ↦ φ ‖indLoc z₁ - indLoc z₀‖ ≤ φ ‖indLoc z₁ - indLoc w‖) :=
        filter_subset_filter _ (hA_sub.trans (filter_subset _ ω))
      exact (card_le_card hV_sub).trans
        (card_filter_le_of_mem_activeInsertionSet φ N z₀ ω hφ_zero (hA_sub hz₁_A))
    have hA'_card : m * N < A'.card := by
      have hmul : (m + 1) * N = m * N + N := Nat.succ_mul m N
      omega
    have hA'_sub : A' ⊆ activeInsertionSet φ N z₀ ω :=
      (filter_subset _ A).trans hA_sub
    obtain ⟨g, hg_mem, hg_chain⟩ := ih A' hA'_sub hA'_card
    refine ⟨Fin.cons z₁ g, ?_, ?_⟩
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact hz₁_A
      · exact (mem_filter.mp (hg_mem i')).1
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact False.elim (lt_irrefl 0 hij)
      · simp only [Fin.cons_zero, Fin.cons_succ]
        have hgj' := mem_filter.mp (hg_mem j')
        exact ⟨hz₁_max (g j') hgj'.1, lt_of_not_ge hgj'.2⟩
      · exact False.elim (not_lt_of_ge (Fin.zero_le _) hij)
      · simp only [Fin.cons_succ]
        exact hg_chain i' j' (Fin.succ_lt_succ_iff.mp hij)

/-- Cardinality bound $|S_N| \le 5N$ from the proof of Lemma 1 (`supplementary_material.tex` §4,
lines 244–304). -/
theorem aihua_local_stability_card_le {p : ℕ} [DecidableEq (Individual p)]
    (φ : ℝ → ℝ) (N : ℕ) (z₀ : Individual p) (ω : Finset (Individual p))
    (hφ_anti : AntitoneOn φ (Set.Ici 0)) :
    (activeInsertionSet φ N z₀ ω).card ≤ 5 * N := by
  have hφ_zero : ∀ r ≥ 0, φ r ≤ φ 0 := fun r hr ↦
    hφ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  by_contra hgt
  push Not at hgt
  obtain ⟨f, _, hf_chain⟩ :=
    exists_chain_of_mul_lt_card φ N z₀ ω hφ_zero 5
      (activeInsertionSet φ N z₀ ω) Subset.rfl hgt
  apply not_exists_six_plane_vectors_dist_gt (indLoc z₀) (fun i ↦ indLoc (f i))
  · intro i j hij
    exact (hf_chain i j hij).1
  · intro i j hij
    have hlt_φ := (hf_chain i j hij).2
    by_contra hnot
    push Not at hnot
    have hle_φ : φ ‖indLoc (f i) - indLoc z₀‖ ≤ φ ‖indLoc (f i) - indLoc (f j)‖ :=
      hφ_anti (Set.mem_Ici.mpr (norm_nonneg _)) (Set.mem_Ici.mpr (norm_nonneg _)) hnot
    exact not_le_of_gt hlt_φ hle_φ

/-- **Lemma 1 of the supplementary material** (`\label{lem:AihuaLemma}`, Part 1,
`\label{eq:BoundToProve}`): for any saturation parameter $N \in \mathbb{N}$ and any $[0, 1]$-valued
weakly decreasing potential function $\varphi$ on $[0, \infty)$, letting
$$u((x, i, m), \omega) := \max_{\eta \subseteq \omega : |\eta| \le N}
  \sum_{(x_1, i_1, m_1) \in \eta} \varphi(\|x - x_1\|),$$
we have
$$0 \le \sum_{z \in \omega}
  \bigl[u(z, (\omega \setminus \{z\}) \cup \{(x, i, m)\}) - u(z, \omega \setminus \{z\})\bigr]
  \le 5N$$
for every $z_0 = (x, i, m) \in \mathbb{S}$ and $\omega \in \mathcal{N}$. -/
theorem aihua_local_stability_bounds {p : ℕ} [DecidableEq (Individual p)]
    (φ : ℝ → ℝ) (N : ℕ) (z₀ : Individual p) (ω : Finset (Individual p))
    (hφ_Icc : ∀ r ≥ 0, φ r ∈ Set.Icc (0 : ℝ) 1)
    (hφ_anti : AntitoneOn φ (Set.Ici 0)) :
    0 ≤ (∑ z ∈ ω,
      (saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω.erase z)) (N : ℕ∞) -
        saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω.erase z) (N : ℕ∞))) ∧
    (∑ z ∈ ω,
      (saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω.erase z)) (N : ℕ∞) -
        saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω.erase z) (N : ℕ∞))) ≤ 5 * (N : ℝ) := by
  have hterm_nonneg : ∀ z ∈ ω,
      0 ≤ saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω.erase z)) (N : ℕ∞) -
        saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω.erase z) (N : ℕ∞) := by
    intro z _
    exact sub_nonneg.mpr (saturatedSum_mono_set _ (subset_insert z₀ (ω.erase z)) (N : ℕ∞))
  have hterm_le_one : ∀ z ∈ ω,
      saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω.erase z)) (N : ℕ∞) -
        saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω.erase z) (N : ℕ∞) ≤ 1 := by
    intro z _
    have h1 := saturatedSum_insert_le_add (fun w ↦ φ ‖indLoc z - indLoc w‖)
      (ω.erase z) z₀ (N : ℕ∞) (hφ_Icc _ (norm_nonneg _)).1
    have h2 : φ ‖indLoc z - indLoc z₀‖ ≤ 1 := (hφ_Icc _ (norm_nonneg _)).2
    linarith
  refine ⟨sum_nonneg hterm_nonneg, ?_⟩
  classical
  have hsum_active :
      (∑ z ∈ ω,
        (saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω.erase z)) (N : ℕ∞) -
          saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω.erase z) (N : ℕ∞))) =
      ∑ z ∈ activeInsertionSet φ N z₀ ω,
        (saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω.erase z)) (N : ℕ∞) -
          saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω.erase z) (N : ℕ∞)) := by
    symm
    apply sum_subset (filter_subset _ ω)
    intro z hz_ω hz_not
    rw [mem_filter, not_and_or] at hz_not
    rcases hz_not with h1 | h2
    · exact False.elim (h1 hz_ω)
    · push Not at h2
      rw [h2, sub_self]
  rw [hsum_active]
  calc (∑ z ∈ activeInsertionSet φ N z₀ ω,
        (saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω.erase z)) (N : ℕ∞) -
          saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω.erase z) (N : ℕ∞)))
      ≤ ∑ _z ∈ activeInsertionSet φ N z₀ ω, (1 : ℝ) :=
        sum_le_sum (fun z hz ↦ hterm_le_one z (filter_subset _ ω hz))
    _ = ((activeInsertionSet φ N z₀ ω).card : ℝ) := by simp
    _ ≤ ((5 * N : ℕ) : ℝ) :=
        Nat.cast_le.mpr (aihua_local_stability_card_le φ N z₀ ω hφ_anti)
    _ = 5 * (N : ℝ) := by push_cast; ring

/-! ### Pentagon cluster configuration attaining the $5N$ bound (`lem:AihuaLemma` Part 2) -/

/-- Horizontal coordinates of the five unit-circle vertices in `pentagonVertex`. -/
noncomputable def pentagonX : Fin 5 → ℝ := ![1, 7 / 25, -4 / 5, -4 / 5, 7 / 25]

/-- Vertical coordinates of the five unit-circle vertices in `pentagonVertex`. -/
noncomputable def pentagonY : Fin 5 → ℝ := ![0, 24 / 25, 3 / 5, -3 / 5, -24 / 25]

/-- Five vertices on the unit circle around the origin in $\mathbb{R}^2$ whose pairwise Euclidean
distances are all at least $\sqrt{162/125} > 1.138 > 1$ (`supplementary_material.tex` §4,
lines 306–310 and Figure 1 `fig:ConfigurationAttainingBound`). -/
noncomputable def pentagonVertex (r : Fin 5) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![pentagonX r, pentagonY r]

private theorem pentagonVertex_apply_zero (r : Fin 5) :
    pentagonVertex r 0 = pentagonX r := rfl

private theorem pentagonVertex_apply_one (r : Fin 5) :
    pentagonVertex r 1 = pentagonY r := rfl

private theorem pentagonVertex_sub_apply_zero (r s : Fin 5) :
    (pentagonVertex r - pentagonVertex s) 0 = pentagonX r - pentagonX s := rfl

private theorem pentagonVertex_sub_apply_one (r s : Fin 5) :
    (pentagonVertex r - pentagonVertex s) 1 = pentagonY r - pentagonY s := rfl

private theorem pentagonVertex_norm_sq (r : Fin 5) : ‖pentagonVertex r‖ ^ 2 = 1 := by
  rw [plane_norm_sq, pentagonVertex_apply_zero, pentagonVertex_apply_one]
  fin_cases r <;> norm_num [pentagonX, pentagonY]

private theorem pentagonVertex_norm (r : Fin 5) : ‖pentagonVertex r‖ = 1 := by
  have h := pentagonVertex_norm_sq r
  have h0 : 0 ≤ ‖pentagonVertex r‖ := norm_nonneg _
  nlinarith

private theorem pentagonVertex_dist_sq_ge {r s : Fin 5} (hrs : r ≠ s) :
    (162 / 125 : ℝ) ≤ ‖pentagonVertex r - pentagonVertex s‖ ^ 2 := by
  rw [plane_norm_sq, pentagonVertex_sub_apply_zero, pentagonVertex_sub_apply_one]
  fin_cases r <;> fin_cases s <;>
    first | exact False.elim (hrs rfl) | norm_num [pentagonX, pentagonY]

private theorem pentagonVertex_dist_gt {r s : Fin 5} (hrs : r ≠ s) :
    (11 / 10 : ℝ) < ‖pentagonVertex r - pentagonVertex s‖ := by
  have hsq := pentagonVertex_dist_sq_ge hrs
  have h0 : 0 ≤ ‖pentagonVertex r - pentagonVertex s‖ := norm_nonneg _
  nlinarith

/-- Perturbed location $x_{r, j} := \bigl(1 - \frac{j + 1}{200 N}\bigr) v_r \in \mathbb{R}^2$
within $0.005 < 0.01$ of vertex $v_r$ inside the unit disk (`supplementary_material.tex` §4,
lines 307–308). -/
noncomputable def pentagonClusterPoint (N : ℕ) (r : Fin 5) (j : Fin N) : Plane :=
  (1 - ((j.1 : ℝ) + 1) / (200 * (N : ℝ))) • pentagonVertex r

private theorem pentagonClusterCoeff_bounds {N : ℕ} (j : Fin N) :
    (199 / 200 : ℝ) ≤ 1 - ((j.1 : ℝ) + 1) / (200 * (N : ℝ)) ∧
    1 - ((j.1 : ℝ) + 1) / (200 * (N : ℝ)) < 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos j)
  have hj_le : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt j.2
  have hj_pos : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
  constructor
  · have hdiv : ((j.1 : ℝ) + 1) / (200 * (N : ℝ)) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · have hdiv : 0 < ((j.1 : ℝ) + 1) / (200 * (N : ℝ)) :=
      div_pos hj_pos (by positivity)
    linarith

private theorem pentagonClusterPoint_norm {N : ℕ} (r : Fin 5) (j : Fin N) :
    ‖pentagonClusterPoint N r j‖ ≤ 1 := by
  rcases pentagonClusterCoeff_bounds j with ⟨hlo, hhi⟩
  unfold pentagonClusterPoint
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), pentagonVertex_norm, mul_one]
  exact hhi.le

private theorem pentagonClusterPoint_dist_vertex_le {N : ℕ} (r : Fin 5) (j : Fin N) :
    ‖pentagonClusterPoint N r j - pentagonVertex r‖ ≤ (1 / 200 : ℝ) := by
  rcases pentagonClusterCoeff_bounds j with ⟨hlo, hhi⟩
  have hsub : pentagonClusterPoint N r j - pentagonVertex r =
      (-(((j.1 : ℝ) + 1) / (200 * (N : ℝ)))) • pentagonVertex r := by
    unfold pentagonClusterPoint
    rw [sub_smul, one_smul, sub_sub_cancel_left, ← neg_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, pentagonVertex_norm, mul_one, abs_neg,
    abs_of_nonneg (by linarith)]
  linarith

private theorem pentagonClusterPoint_same_dist_le {N : ℕ} (r : Fin 5) (j₁ j₂ : Fin N) :
    ‖pentagonClusterPoint N r j₁ - pentagonClusterPoint N r j₂‖ ≤ 1 := by
  calc ‖pentagonClusterPoint N r j₁ - pentagonClusterPoint N r j₂‖
      = ‖(pentagonClusterPoint N r j₁ - pentagonVertex r) -
          (pentagonClusterPoint N r j₂ - pentagonVertex r)‖ := by abel_nf
    _ ≤ ‖pentagonClusterPoint N r j₁ - pentagonVertex r‖ +
          ‖pentagonClusterPoint N r j₂ - pentagonVertex r‖ := norm_sub_le _ _
    _ ≤ (1 / 200 : ℝ) + (1 / 200 : ℝ) :=
        add_le_add (pentagonClusterPoint_dist_vertex_le r j₁)
          (pentagonClusterPoint_dist_vertex_le r j₂)
    _ ≤ 1 := by norm_num

private theorem pentagonClusterPoint_diff_dist_gt {N : ℕ} {r s : Fin 5} (hrs : r ≠ s)
    (j₁ j₂ : Fin N) :
    1 < ‖pentagonClusterPoint N r j₁ - pentagonClusterPoint N s j₂‖ := by
  have htri :
      ‖pentagonVertex r - pentagonVertex s‖ ≤
        ‖pentagonClusterPoint N r j₁ - pentagonClusterPoint N s j₂‖ +
        ‖pentagonClusterPoint N r j₁ - pentagonVertex r‖ +
        ‖pentagonClusterPoint N s j₂ - pentagonVertex s‖ := by
    have h1 :
        pentagonVertex r - pentagonVertex s =
          (pentagonClusterPoint N r j₁ - pentagonClusterPoint N s j₂) -
          (pentagonClusterPoint N r j₁ - pentagonVertex r) +
          (pentagonClusterPoint N s j₂ - pentagonVertex s) := by abel
    calc ‖pentagonVertex r - pentagonVertex s‖
        = ‖(pentagonClusterPoint N r j₁ - pentagonClusterPoint N s j₂) -
            (pentagonClusterPoint N r j₁ - pentagonVertex r) +
            (pentagonClusterPoint N s j₂ - pentagonVertex s)‖ := by rw [← h1]
      _ ≤ ‖(pentagonClusterPoint N r j₁ - pentagonClusterPoint N s j₂) -
            (pentagonClusterPoint N r j₁ - pentagonVertex r)‖ +
            ‖pentagonClusterPoint N s j₂ - pentagonVertex s‖ := norm_add_le _ _
      _ ≤ ‖pentagonClusterPoint N r j₁ - pentagonClusterPoint N s j₂‖ +
            ‖pentagonClusterPoint N r j₁ - pentagonVertex r‖ +
            ‖pentagonClusterPoint N s j₂ - pentagonVertex s‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
  have hgt := pentagonVertex_dist_gt hrs
  have hd1 := pentagonClusterPoint_dist_vertex_le r j₁
  have hd2 := pentagonClusterPoint_dist_vertex_le s j₂
  linarith

private theorem pentagonClusterPoint_injective (N : ℕ) :
    Function.Injective (fun p : Fin 5 × Fin N ↦ pentagonClusterPoint N p.1 p.2) := by
  intro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
  dsimp at heq
  by_cases hrs : r₁ = r₂
  · subst hrs
    have hnorm : ‖pentagonClusterPoint N r₁ j₁‖ = ‖pentagonClusterPoint N r₁ j₂‖ := by
      rw [heq]
    rcases pentagonClusterCoeff_bounds j₁ with ⟨hlo₁, _⟩
    rcases pentagonClusterCoeff_bounds j₂ with ⟨hlo₂, _⟩
    unfold pentagonClusterPoint at hnorm
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith), abs_of_pos (by linarith),
      pentagonVertex_norm, mul_one, mul_one] at hnorm
    have hN_ne : (200 * (N : ℝ)) ≠ 0 := by
      have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos j₁)
      positivity
    have hj_eq : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by
      have hdiv : ((j₁.1 : ℝ) + 1) / (200 * (N : ℝ)) =
          ((j₂.1 : ℝ) + 1) / (200 * (N : ℝ)) := by linarith
      have hnum := (div_left_inj₀ hN_ne).mp hdiv
      linarith
    have hj : j₁ = j₂ := Fin.ext (Nat.cast_injective (R := ℝ) hj_eq)
    subst hj
    rfl
  · exfalso
    have hdist := pentagonClusterPoint_diff_dist_gt hrs j₁ j₂
    rw [heq, sub_self, norm_zero] at hdist
    linarith

/-- The $5N$-point rational five-cluster unit-circle configuration $\omega_0 \in \mathcal{N}$
around the origin $z_0 = (0, i_0, 0)$ from Figure 1 (`fig:ConfigurationAttainingBound`,
`supplementary_material.tex` §4, lines 306–310). -/
noncomputable def pentagonClusterConfig {p : ℕ} (i₀ : Fin p) (N : ℕ) :
    Finset (Individual p) := by
  classical
  exact (univ : Finset (Fin 5 × Fin N)).image
    (fun q ↦ (pentagonClusterPoint N q.1 q.2, i₀, (q.2.1 : ℝ)))

theorem pentagonClusterConfig_def {p : ℕ} [DecidableEq (Individual p)] (i₀ : Fin p) (N : ℕ) :
    pentagonClusterConfig i₀ N =
      (univ : Finset (Fin 5 × Fin N)).image
        (fun q ↦ (pentagonClusterPoint N q.1 q.2, i₀, (q.2.1 : ℝ))) := by
  unfold pentagonClusterConfig
  convert rfl

theorem card_pentagonClusterConfig {p : ℕ} (i₀ : Fin p) (N : ℕ) :
    (pentagonClusterConfig i₀ N).card = 5 * N := by
  classical
  rw [pentagonClusterConfig_def, card_image_of_injective]
  · simp
  · intro q₁ q₂ hq
    exact pentagonClusterPoint_injective N (congrArg Prod.fst hq)

/-- **Lemma 1 of the supplementary material** (`\label{lem:AihuaLemma}`, Part 2 — attainment of
the $5N$ bound): for every $N \ge 1$ and species $i_0 \in \mathrm{Fin}\ p$, with
$z_0 = (0, i_0, 0)$ and the step potential $\varphi = \mathbf{1}_{[0, 1]}$ (`stepPotential 1`),
every point $z \in \omega_0$ in `pentagonClusterConfig i₀ N` satisfies
$u(z, \omega_0 \setminus \{z\}) = N - 1$ and
$u(z, (\omega_0 \setminus \{z\}) \cup \{z_0\}) = N$, so the sum in `\label{eq:BoundToProve}`
attains $5N$ (`supplementary_material.tex` §4, lines 306–310). -/
theorem aihua_local_stability_bound_attained {p : ℕ} [DecidableEq (Individual p)]
    (i₀ : Fin p) {N : ℕ} (hN : 1 ≤ N) :
    let z₀ : Individual p := (0, i₀, 0)
    let ω₀ := pentagonClusterConfig i₀ N
    let φ := stepPotential 1
    (∀ z ∈ ω₀,
      saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω₀.erase z) (N : ℕ∞) = (N : ℝ) - 1 ∧
      saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω₀.erase z)) (N : ℕ∞) =
        (N : ℝ)) ∧
    (∑ z ∈ ω₀,
      (saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω₀.erase z)) (N : ℕ∞) -
        saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω₀.erase z) (N : ℕ∞))) = 5 * (N : ℝ) := by
  classical
  intro z₀ ω₀ φ
  let mkInd : Fin 5 × Fin N → Individual p :=
    fun q ↦ (pentagonClusterPoint N q.1 q.2, i₀, (q.2.1 : ℝ))
  have hω₀ : ω₀ = (univ : Finset (Fin 5 × Fin N)).image mkInd :=
    pentagonClusterConfig_def i₀ N
  have hmk_inj : Function.Injective mkInd := by
    intro q₁ q₂ hq
    exact pentagonClusterPoint_injective N (congrArg Prod.fst hq)
  have h_each : ∀ z ∈ ω₀,
      saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω₀.erase z) (N : ℕ∞) = (N : ℝ) - 1 ∧
      saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω₀.erase z)) (N : ℕ∞) =
        (N : ℝ) := by
    intro z hz
    rw [hω₀, mem_image] at hz
    rcases hz with ⟨⟨r, j⟩, _, rfl⟩
    have hcongr :
        (fun w : Individual p ↦ φ ‖indLoc (mkInd (r, j)) - indLoc w‖) =
        (fun w : Individual p ↦
          if ‖indLoc (mkInd (r, j)) - indLoc w‖ ≤ 1 then (1 : ℝ) else 0) := by
      funext w
      dsimp [φ]
      rw [stepPotential_def]
      simp [Set.mem_Icc, norm_nonneg]
    rw [hcongr, saturatedSum_boole_eq_min, saturatedSum_boole_eq_min]
    let cluster_r : Finset (Individual p) :=
      ((univ : Finset (Fin N)).erase j).image (fun j' ↦ mkInd (r, j'))
    have hfilter_erase :
        (ω₀.erase (mkInd (r, j))).filter
          (fun w ↦ ‖indLoc (mkInd (r, j)) - indLoc w‖ ≤ 1) = cluster_r := by
      ext w
      simp only [mem_filter, mem_erase, hω₀, mem_image, mem_univ,
        true_and, and_true, cluster_r]
      constructor
      · rintro ⟨⟨hne, ⟨r', j'⟩, rfl⟩, hdist⟩
        by_cases hrr' : r = r'
        · subst hrr'
          have hjj' : j' ≠ j := fun h ↦ hne (by rw [h])
          exact ⟨j', hjj', rfl⟩
        · exfalso
          have hgt := pentagonClusterPoint_diff_dist_gt hrr' j j'
          dsimp [mkInd] at hdist
          rw [indLoc_mk, indLoc_mk] at hdist
          linarith
      · rintro ⟨j', hjj', rfl⟩
        refine ⟨⟨?_, ⟨r, j'⟩, rfl⟩, ?_⟩
        · intro heq
          exact hjj' (Prod.mk.inj (hmk_inj heq)).2
        · simp only [mkInd, indLoc_mk]
          exact pentagonClusterPoint_same_dist_le r j j'
    have hcard_cluster : cluster_r.card = N - 1 := by
      dsimp [cluster_r]
      rw [card_image_of_injective]
      · rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
      · intro j₁ j₂ hj
        exact (Prod.mk.inj (hmk_inj hj)).2
    have hz₀_dist : ‖indLoc (mkInd (r, j)) - indLoc z₀‖ ≤ 1 := by
      dsimp [mkInd, z₀]
      rw [indLoc_mk, indLoc_mk, sub_zero]
      exact pentagonClusterPoint_norm r j
    have hz₀_notMem : z₀ ∉ ω₀.erase (mkInd (r, j)) := by
      intro hmem
      have hmem' := mem_of_mem_erase hmem
      rw [hω₀, mem_image] at hmem'
      rcases hmem' with ⟨⟨r', j'⟩, _, hEq⟩
      have hloc : pentagonClusterPoint N r' j' = 0 := congrArg Prod.fst hEq
      have hnorm : ‖pentagonClusterPoint N r' j'‖ = 0 := by rw [hloc, norm_zero]
      rcases pentagonClusterCoeff_bounds j' with ⟨hlo, _⟩
      unfold pentagonClusterPoint at hnorm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        pentagonVertex_norm, mul_one] at hnorm
      linarith
    have hfilter_insert :
        (insert z₀ (ω₀.erase (mkInd (r, j)))).filter
          (fun w ↦ ‖indLoc (mkInd (r, j)) - indLoc w‖ ≤ 1) =
        insert z₀ cluster_r := by
      rw [filter_insert]
      simp only [hz₀_dist, ↓reduceIte, hfilter_erase]
    have hz₀_not_cluster : z₀ ∉ cluster_r := by
      intro h
      rw [← hfilter_erase, mem_filter] at h
      exact hz₀_notMem h.1
    rw [hfilter_erase, hfilter_insert, card_insert_of_notMem hz₀_not_cluster, hcard_cluster]
    have hmin1 : min N (N - 1) = N - 1 := Nat.min_eq_right (Nat.sub_le N 1)
    have hmin2 : min N (N - 1 + 1) = N := by
      rw [Nat.sub_add_cancel hN, min_self]
    rw [hmin1, hmin2, Nat.cast_sub hN, Nat.cast_one]
    exact ⟨rfl, rfl⟩
  refine ⟨h_each, ?_⟩
  have hdiff : ∀ z ∈ ω₀,
      saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (insert z₀ (ω₀.erase z)) (N : ℕ∞) -
        saturatedSum (fun w ↦ φ ‖indLoc z - indLoc w‖) (ω₀.erase z) (N : ℕ∞) = 1 := by
    intro z hz
    rw [(h_each z hz).1, (h_each z hz).2]
    ring
  rw [sum_congr rfl hdiff, sum_const, nsmul_eq_mul, mul_one,
    card_pentagonClusterConfig i₀ N]
  push_cast
  ring

end Papers.arxiv_2205_03967
