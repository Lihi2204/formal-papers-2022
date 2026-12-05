module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shusen Ding, Dylan Helliwell, Gavin Pandya,
   Arya Yae, "Further Study on Domains and Quasihyperbolic Distances", arXiv:2207.08039v1,
   https://arxiv.org/abs/2207.08039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08039.EssentialTubesCore

import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Example 1: The Planar Rooms-and-Halls Domain

Formalization of Section 3.3, Example 1 of Ding, Helliwell, Pandya, and Yae (*Further Study on
Domains and Quasihyperbolic Distances*, `arXiv:2207.08039v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.roomsAndHalls`,
  `Papers.arxiv_2207_08039.isOpen_roomsAndHalls`,
  `Papers.arxiv_2207_08039.isBounded_roomsAndHalls`,
  `Papers.arxiv_2207_08039.isConnected_roomsAndHalls`,
  `Papers.arxiv_2207_08039.roomsAndHalls_compl_nonempty`: definition and topological
  properties of the bounded connected open planar rooms-and-halls domain.
* `Papers.arxiv_2207_08039.not_isPoincareDomain_roomsAndHalls`: proof that `roomsAndHalls` is not
  a $p$-Poincaré domain for any $1 \le p < \infty$.
* `Papers.arxiv_2207_08039.not_isLsAveraging_roomsAndHalls`: proof via
  `not_isLsAveraging_of_essentialTubes` that `roomsAndHalls` is not $L^s$-averaging for any
  $1 \le s$.

## Source correspondence

* Section 3.3, Example 1 of `domains.tex`: `roomsAndHalls`,
  `not_isPoincareDomain_roomsAndHalls`, `not_isLsAveraging_roomsAndHalls`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2207_08039

section RoomsAndHalls

private noncomputable def rhX (j : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ j

private noncomputable def rhX' (j : ℕ) : ℝ := if j = 0 then 0 else rhX j + (1 / 2 : ℝ) ^ (j + 2)

private lemma rhX'_zero : rhX' 0 = 0 := by simp [rhX']

private lemma rhX_one : rhX 1 = 1 / 2 := by norm_num [rhX]

private lemma rhX_nonneg (j : ℕ) : 0 ≤ rhX j := by
  dsimp [rhX]
  have hle : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  linarith

private lemma rhX_lt_one (j : ℕ) : rhX j < 1 := by
  dsimp [rhX]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j]

private lemma rhX_lt_rhX' {j : ℕ} (hj : 1 ≤ j) : rhX j < rhX' j := by
  dsimp [rhX']
  rw [ite_eq_right (by omega)]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 2)]

private lemma rhX'_sub_rhX {j : ℕ} (hj : 1 ≤ j) : rhX' j - rhX j = (1 / 2 : ℝ) ^ (j + 2) := by
  dsimp [rhX']
  rw [ite_eq_right (by omega)]
  ring

private lemma rhX'_lt_rhX_succ (j : ℕ) : rhX' j < rhX (j + 1) := by
  by_cases hj : j = 0
  · subst hj; norm_num [rhX', rhX]
  · dsimp [rhX', rhX]
    rw [ite_eq_right hj]
    have hpow : (1 / 2 : ℝ) ^ j = 4 * (1 / 2 : ℝ) ^ (j + 2) := by ring
    have hpow1 : (1 / 2 : ℝ) ^ (j + 1) = 2 * (1 / 2 : ℝ) ^ (j + 2) := by ring
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 2)]

private lemma rhX_succ_sub_rhX' {j : ℕ} (hj : 1 ≤ j) :
    rhX (j + 1) - rhX' j = (1 / 2 : ℝ) ^ (j + 2) := by
  dsimp [rhX', rhX]
  rw [ite_eq_right (by omega)]
  ring

private lemma rhX'_nonneg (j : ℕ) : 0 ≤ rhX' j := by
  by_cases hj : j = 0
  · simp [rhX', hj]
  · exact (rhX_nonneg j).trans (rhX_lt_rhX' (Nat.pos_of_ne_zero hj)).le

private lemma rhX'_lt_one (j : ℕ) : rhX' j < 1 :=
  (rhX'_lt_rhX_succ j).trans (rhX_lt_one (j + 1))

private lemma rhX_strictMono : StrictMono rhX := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  dsimp [rhX]
  have hlt : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n := by
    rw [pow_succ]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  linarith

private lemma rhX'_le_rhX_of_lt {i j : ℕ} (hij : i < j) : rhX' i < rhX j :=
  (rhX'_lt_rhX_succ i).trans_le (rhX_strictMono.monotone hij)

private lemma rhX_one_le {j : ℕ} (hj : 1 ≤ j) : 1 / 2 ≤ rhX j := by
  rw [← rhX_one]
  exact rhX_strictMono.monotone hj

private noncomputable def rhRoom (j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBox ![rhX' j, 0] ![rhX (j + 1), 1]

private noncomputable def rhHall (j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBox ![rhX j, 0] ![rhX' j, 1 / ((j + 1).factorial : ℝ)]

private noncomputable def rhReflect :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun z ↦ !₂[-z 0, z 1]
    invFun := fun z ↦ !₂[-z 0, z 1]
    left_inv := fun z ↦ by ext i; fin_cases i <;> simp
    right_inv := fun z ↦ by ext i; fin_cases i <;> simp
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
    norm_map' := fun x ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp }

@[simp]
private lemma rhReflect_apply_zero (z : EuclideanSpace ℝ (Fin 2)) : rhReflect z 0 = -z 0 := by
  simp [rhReflect]

@[simp]
private lemma rhReflect_apply_one (z : EuclideanSpace ℝ (Fin 2)) : rhReflect z 1 = z 1 := by
  simp [rhReflect]

@[simp]
private lemma rhReflect_rhReflect (z : EuclideanSpace ℝ (Fin 2)) :
    rhReflect (rhReflect z) = z := by
  ext i; fin_cases i <;> simp

private noncomputable def rhHalfSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  rhRoom 0 ∪ ⋃ j ≥ 1, (rhRoom j ∪ rhHall j)

/-- The planar **rooms-and-halls domain** `Ω = int(A ∪ f(A))`, a bounded connected open planar
domain failing both the $p$-Poincaré and $L^s$-averaging properties. -/
noncomputable def roomsAndHalls : Set (EuclideanSpace ℝ (Fin 2)) :=
  interior (rhHalfSet ∪ rhReflect '' rhHalfSet)

private noncomputable def rhOpenCenter : Set (EuclideanSpace ℝ (Fin 2)) :=
  openBox ![-(1 / 2 : ℝ), 0] ![1 / 2, 1]

private noncomputable def rhOpenRoom (j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  openBox ![rhX' j, 0] ![rhX (j + 1), 1]

private noncomputable def rhOpenHall (j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  openBox ![rhX' (j - 1), 0] ![rhX (j + 1), 1 / ((j + 1).factorial : ℝ)]

private lemma convex_openBox {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (openBox a b) := by
  intro x hx y hy c d hc hd hcd
  rw [mem_openBox] at hx hy ⊢
  intro i
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_add] at hcd; subst hcd; simpa using hy i
  · rcases eq_or_lt_of_le hd with rfl | hd_pos
    · simp only [add_zero] at hcd; subst hcd; simpa using hx i
    · have ha_eq : a i = c * a i + d * a i := by linear_combination -(a i) * hcd
      have hb_eq : b i = c * b i + d * b i := by linear_combination -(b i) * hcd
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [mul_lt_mul_of_pos_left (hx i).1 hc_pos,
          mul_lt_mul_of_pos_left (hy i).1 hd_pos],
        by linarith [mul_lt_mul_of_pos_left (hx i).2 hc_pos,
          mul_lt_mul_of_pos_left (hy i).2 hd_pos]⟩

private lemma mem_closedBox_two {a b c d : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ closedBox ![a, b] ![c, d] ↔ (a ≤ z 0 ∧ z 0 ≤ c) ∧ (b ≤ z 1 ∧ z 1 ≤ d) := by
  rw [mem_closedBox, Fin.forall_fin_two]
  simp

private lemma mem_openBox_two {a b c d : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ openBox ![a, b] ![c, d] ↔ (a < z 0 ∧ z 0 < c) ∧ (b < z 1 ∧ z 1 < d) := by
  rw [mem_openBox, Fin.forall_fin_two]
  simp

private lemma rhHalfSet_bounds {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ rhHalfSet) :
    0 ≤ z 0 ∧ z 0 < 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 := by
  rcases hz with h0 | hU
  · rw [rhRoom, mem_closedBox_two] at h0
    rw [rhX'_zero, rhX_one] at h0
    exact ⟨h0.1.1, h0.1.2.trans_lt (by norm_num), h0.2.1, h0.2.2⟩
  · simp only [mem_iUnion, exists_prop] at hU
    obtain ⟨j, hj, hR | hH⟩ := hU
    · rw [rhRoom, mem_closedBox_two] at hR
      exact ⟨(rhX'_nonneg j).trans hR.1.1, hR.1.2.trans_lt (rhX_lt_one (j + 1)), hR.2.1, hR.2.2⟩
    · rw [rhHall, mem_closedBox_two] at hH
      have hfac : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (j + 1)
      have hdiv_le : 1 / ((j + 1).factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hfac (by positivity)
      exact ⟨(rhX_nonneg j).trans hH.1.1, hH.1.2.trans_lt (rhX'_lt_one j),
        hH.2.1, hH.2.2.trans hdiv_le⟩

private lemma rhUnion_bounds {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ rhHalfSet ∪ rhReflect '' rhHalfSet) :
    -1 < z 0 ∧ z 0 < 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 := by
  rcases hz with h | ⟨w, hw, rfl⟩
  · obtain ⟨h0, h1, h2, h3⟩ := rhHalfSet_bounds h
    exact ⟨by linarith, h1, h2, h3⟩
  · obtain ⟨h0, h1, h2, h3⟩ := rhHalfSet_bounds hw
    simp only [rhReflect_apply_zero, rhReflect_apply_one]
    exact ⟨by linarith, by linarith, h2, h3⟩

private lemma rhOpenCenter_subset : rhOpenCenter ⊆ roomsAndHalls := by
  refine interior_maximal (fun z hz ↦ ?_) (isOpen_openBox _ _)
  rw [rhOpenCenter, mem_openBox_two] at hz
  by_cases hx : 0 ≤ z 0
  · left; left
    rw [rhRoom, mem_closedBox_two, rhX'_zero, rhX_one]
    exact ⟨⟨hx, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  · right
    refine ⟨rhReflect z, Or.inl ?_, by simp⟩
    rw [rhRoom, mem_closedBox_two, rhX'_zero, rhX_one]
    simp only [rhReflect_apply_zero, rhReflect_apply_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩

private lemma rhOpenRoom_subset {j : ℕ} (hj : 1 ≤ j) : rhOpenRoom j ⊆ roomsAndHalls := by
  refine interior_maximal (fun z hz ↦ Or.inl (Or.inr ?_)) (isOpen_openBox _ _)
  rw [rhOpenRoom, mem_openBox_two] at hz
  refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, Or.inl ?_⟩⟩
  rw [rhRoom, mem_closedBox_two]
  exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩

private lemma rhOpenHall_subset {j : ℕ} (hj : 1 ≤ j) : rhOpenHall j ⊆ roomsAndHalls := by
  refine interior_maximal (fun z hz ↦ Or.inl ?_) (isOpen_openBox _ _)
  rw [rhOpenHall, mem_openBox_two] at hz
  have hfac : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (j + 1)
  have hdiv_le : 1 / ((j + 1).factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hfac (by positivity)
  have hy1 : z 1 ≤ 1 := hz.2.2.le.trans hdiv_le
  rcases le_or_gt (z 0) (rhX j) with hx1 | hx1
  · rcases eq_or_lt_of_le hj with rfl | hj2
    · left
      rw [rhRoom, mem_closedBox_two, rhX'_zero]
      exact ⟨⟨by simpa [rhX'_zero] using hz.1.1.le, hx1⟩, ⟨hz.2.1.le, hy1⟩⟩
    · right
      refine mem_iUnion.mpr ⟨j - 1, mem_iUnion.mpr ⟨by omega, Or.inl ?_⟩⟩
      rw [rhRoom, mem_closedBox_two, show j - 1 + 1 = j by omega]
      exact ⟨⟨hz.1.1.le, hx1⟩, ⟨hz.2.1.le, hy1⟩⟩
  · right
    rcases le_or_gt (z 0) (rhX' j) with hx2 | hx2
    · exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, Or.inr
        (mem_closedBox_two.mpr ⟨⟨hx1.le, hx2⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩)⟩⟩
    · exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, Or.inl
        (mem_closedBox_two.mpr ⟨⟨hx2.le, hz.1.2.le⟩, ⟨hz.2.1.le, hy1⟩⟩)⟩⟩

private lemma rhReflect_mem_roomsAndHalls_iff {z : EuclideanSpace ℝ (Fin 2)} :
    rhReflect z ∈ roomsAndHalls ↔ z ∈ roomsAndHalls := by
  have himg : rhReflect '' (rhHalfSet ∪ rhReflect '' rhHalfSet) =
      rhHalfSet ∪ rhReflect '' rhHalfSet := by
    ext w
    simp only [mem_image, mem_union]
    constructor
    · rintro ⟨u, hu | ⟨v, hv, rfl⟩, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
      · simpa using Or.inl hv
    · rintro (hw | ⟨v, hv, rfl⟩)
      · exact ⟨rhReflect w, Or.inr ⟨w, hw, rfl⟩, by simp⟩
      · exact ⟨v, Or.inl hv, rfl⟩
  have hpre : rhReflect ⁻¹' (rhHalfSet ∪ rhReflect '' rhHalfSet) =
      rhHalfSet ∪ rhReflect '' rhHalfSet := by
    ext w
    rw [mem_preimage]
    constructor
    · intro hw
      rw [← himg] at hw
      obtain ⟨u, hu, huw⟩ := hw
      rwa [← rhReflect.injective huw]
    · intro hw
      rw [← himg]
      exact ⟨w, hw, rfl⟩
  have hint := rhReflect.toHomeomorph.preimage_interior (rhHalfSet ∪ rhReflect '' rhHalfSet)
  change rhReflect ⁻¹' roomsAndHalls = interior (rhReflect ⁻¹' (rhHalfSet ∪ rhReflect '' rhHalfSet))
    at hint
  rw [hpre] at hint
  exact Set.ext_iff.mp hint z

private lemma rhReflect_openRoom_subset {j : ℕ} (hj : 1 ≤ j) :
    rhReflect '' rhOpenRoom j ⊆ roomsAndHalls := by
  rintro z ⟨w, hw, rfl⟩
  exact rhReflect_mem_roomsAndHalls_iff.mpr (rhOpenRoom_subset hj hw)

private lemma rhReflect_openHall_subset {j : ℕ} (hj : 1 ≤ j) :
    rhReflect '' rhOpenHall j ⊆ roomsAndHalls := by
  rintro z ⟨w, hw, rfl⟩
  exact rhReflect_mem_roomsAndHalls_iff.mpr (rhOpenHall_subset hj hw)

private lemma rhHalfSet_piece_of_Ioo {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rhHalfSet)
    {j : ℕ} (hj : 1 ≤ j) (hp0 : p 0 ∈ Ioo (rhX j) (rhX' j)) :
    p ∈ rhHall j := by
  rcases hp with h0 | hU
  · rw [rhRoom, mem_closedBox_two, rhX_one] at h0
    linarith [rhX_one_le hj, hp0.1]
  · simp only [mem_iUnion, exists_prop] at hU
    obtain ⟨k, hk, hR | hH⟩ := hU
    · rw [rhRoom, mem_closedBox_two] at hR
      rcases lt_or_ge k j with hkj | hjk
      · have hle : rhX (k + 1) ≤ rhX j := rhX_strictMono.monotone hkj
        linarith [hR.1.2, hp0.1]
      · have hle : rhX' j ≤ rhX' k := by
          rcases eq_or_lt_of_le hjk with rfl | hlt
          · exact le_rfl
          · exact (rhX'_lt_rhX_succ j).le.trans
              ((rhX_strictMono.monotone hlt).trans (rhX_lt_rhX' hk).le)
        linarith [hR.1.1, hp0.2]
    · rw [rhHall, mem_closedBox_two] at hH
      rcases lt_trichotomy k j with hkj | rfl | hjk
      · linarith [hH.1.2, rhX'_le_rhX_of_lt hkj, hp0.1]
      · exact mem_closedBox_two.mpr hH
      · linarith [hH.1.1, rhX'_le_rhX_of_lt hjk, hp0.2]

private lemma mem_roomsAndHalls_of_nonneg {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ roomsAndHalls) (hx : 0 ≤ z 0) :
    z ∈ rhOpenCenter ∨ ∃ j ≥ 1, z ∈ rhOpenRoom j ∨ z ∈ rhOpenHall j := by
  rw [roomsAndHalls, mem_interior] at hz
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
  have hy_pos : 0 < z 1 := by
    have hp : !₂[z 0, z 1 - ε / 2] ∈ ball z ε := by
      rw [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_self, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [show z 1 - ε / 2 - z 1 = -(ε / 2) by ring, neg_sq,
        Real.sqrt_sq (half_pos hε).le]
      linarith
    have hp_bd := rhUnion_bounds (hU_sub (hball hp))
    have hp1 : (!₂[z 0, z 1 - ε / 2] : EuclideanSpace ℝ (Fin 2)) 1 = z 1 - ε / 2 := rfl
    linarith [hp_bd.2.2.1]
  have hy_lt1 : z 1 < 1 := by
    have hp : !₂[z 0, z 1 + ε / 2] ∈ ball z ε := by
      rw [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_self, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [show z 1 + ε / 2 - z 1 = ε / 2 by ring, Real.sqrt_sq (half_pos hε).le]
      linarith
    have hp_bd := rhUnion_bounds (hU_sub (hball hp))
    have hp1 : (!₂[z 0, z 1 + ε / 2] : EuclideanSpace ℝ (Fin 2)) 1 = z 1 + ε / 2 := rfl
    linarith [hp_bd.2.2.2]
  have hz_lt1 : z 0 < 1 := (rhUnion_bounds (hU_sub hzU)).2.1
  by_cases hx_half : z 0 < 1 / 2
  · left
    rw [rhOpenCenter, mem_openBox_two]
    exact ⟨⟨by linarith, hx_half⟩, ⟨hy_pos, hy_lt1⟩⟩
  · right
    have hx_ge : 1 / 2 ≤ z 0 := le_of_not_gt hx_half
    have hex_k : ∃ k : ℕ, z 0 < rhX (k + 1) := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hz_lt1) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨k, ?_⟩
      dsimp [rhX]
      have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
      linarith
    classical
    let j := Nat.find hex_k
    have hj_lt : z 0 < rhX (j + 1) := Nat.find_spec hex_k
    have hj_ge1 : 1 ≤ j := by
      by_contra! hj0
      have hj_eq : j = 0 := by omega
      rw [hj_eq, zero_add, rhX_one] at hj_lt
      linarith
    have hj_ge : rhX j ≤ z 0 := by
      by_contra! hlt
      have := Nat.find_min hex_k (m := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      exact this hlt
    by_cases hx' : rhX' j < z 0
    · exact ⟨j, hj_ge1, Or.inl (mem_openBox_two.mpr ⟨⟨hx', hj_lt⟩, ⟨hy_pos, hy_lt1⟩⟩)⟩
    · have hx'_le : z 0 ≤ rhX' j := le_of_not_gt hx'
      refine ⟨j, hj_ge1, Or.inr (mem_openBox_two.mpr ⟨⟨?_, hj_lt⟩, ⟨hy_pos, ?_⟩⟩)⟩
      · exact (rhX'_le_rhX_of_lt (by omega : j - 1 < j)).trans_le hj_ge
      · let η : ℝ := min (ε / 3) ((rhX' j - rhX j) / 4)
        have hη_pos : 0 < η := lt_min (by positivity) (div_pos (sub_pos.mpr (rhX_lt_rhX' hj_ge1))
          (by norm_num))
        let x_in : ℝ := if z 0 ≤ (rhX j + rhX' j) / 2 then z 0 + η else z 0 - η
        have hx_in_ioo : x_in ∈ Ioo (rhX j) (rhX' j) := by
          dsimp [x_in]
          split_ifs with hmid
          · exact ⟨by linarith, by linarith [min_le_right (ε / 3) ((rhX' j - rhX j) / 4)]⟩
          · exact ⟨by linarith [min_le_right (ε / 3) ((rhX' j - rhX j) / 4)], by linarith⟩
        have hx_in_dist : |x_in - z 0| ≤ ε / 3 := by
          dsimp [x_in]
          split_ifs
          · rw [add_sub_cancel_left, abs_of_pos hη_pos]; exact min_le_left _ _
          · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]; exact min_le_left _ _
        let p : EuclideanSpace ℝ (Fin 2) := !₂[x_in, z 1 + ε / 3]
        have hp_ball : p ∈ ball z ε := by
          rw [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
          simp only [p, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, sq_abs]
          have h1 : (x_in - z 0) ^ 2 ≤ (ε / 3) ^ 2 := by
            rw [← sq_abs (x_in - z 0)]
            exact pow_le_pow_left₀ (abs_nonneg _) hx_in_dist 2
          have h2 : (z 1 + ε / 3 - z 1) ^ 2 = (ε / 3) ^ 2 := by ring
          have hlt2 : (x_in - z 0) ^ 2 + (z 1 + ε / 3 - z 1) ^ 2 < ε ^ 2 := by nlinarith
          calc √((x_in - z 0) ^ 2 + (z 1 + ε / 3 - z 1) ^ 2)
              < √(ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt2
            _ = ε := Real.sqrt_sq hε.le
        have hp_union : p ∈ rhHalfSet ∪ rhReflect '' rhHalfSet := hU_sub (hball hp_ball)
        have hp_half : p ∈ rhHalfSet := by
          rcases hp_union with hp | ⟨w, hw, hwp⟩
          · exact hp
          · exfalso
            have hw0 : 0 ≤ w 0 := (rhHalfSet_bounds hw).1
            have hp0 : p 0 = -w 0 := by rw [← hwp, rhReflect_apply_zero]
            have hp_pos : 0 < p 0 := by
              have : 0 < x_in := (rhX_nonneg j).trans_lt hx_in_ioo.1
              simpa [p] using this
            linarith
        have hp_hall := rhHalfSet_piece_of_Ioo hp_half hj_ge1 (by simpa [p] using hx_in_ioo)
        rw [rhHall, mem_closedBox_two] at hp_hall
        have hp1 : p 1 = z 1 + ε / 3 := by simp [p]
        linarith [hp_hall.2.2]

private lemma mem_roomsAndHalls_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ roomsAndHalls ↔
      z ∈ rhOpenCenter ∨
        ∃ j ≥ 1, z ∈ rhOpenRoom j ∨ z ∈ rhOpenHall j ∨
          z ∈ rhReflect '' rhOpenRoom j ∨ z ∈ rhReflect '' rhOpenHall j := by
  constructor
  · intro hz
    by_cases hx : 0 ≤ z 0
    · rcases mem_roomsAndHalls_of_nonneg hz hx with hc | ⟨j, hj, hR | hH⟩
      · exact Or.inl hc
      · exact Or.inr ⟨j, hj, Or.inl hR⟩
      · exact Or.inr ⟨j, hj, Or.inr (Or.inl hH)⟩
    · have hz' := rhReflect_mem_roomsAndHalls_iff.mpr hz
      have hx' : 0 ≤ (rhReflect z) 0 := by simp; linarith
      rcases mem_roomsAndHalls_of_nonneg hz' hx' with hc | ⟨j, hj, hR | hH⟩
      · left
        rw [rhOpenCenter, mem_openBox_two] at hc ⊢
        simp only [rhReflect_apply_zero, rhReflect_apply_one] at hc
        exact ⟨⟨by linarith, by linarith⟩, hc.2⟩
      · exact Or.inr ⟨j, hj, Or.inr (Or.inr (Or.inl ⟨rhReflect z, hR, by simp⟩))⟩
      · exact Or.inr ⟨j, hj, Or.inr (Or.inr (Or.inr ⟨rhReflect z, hH, by simp⟩))⟩
  · rintro (hc | ⟨j, hj, hR | hH | hrR | hrH⟩)
    · exact rhOpenCenter_subset hc
    · exact rhOpenRoom_subset hj hR
    · exact rhOpenHall_subset hj hH
    · exact rhReflect_openRoom_subset hj hrR
    · exact rhReflect_openHall_subset hj hrH

/-- `roomsAndHalls` is open. -/
theorem isOpen_roomsAndHalls : IsOpen roomsAndHalls :=
  isOpen_interior

/-- `roomsAndHalls` is bounded. -/
theorem isBounded_roomsAndHalls : Bornology.IsBounded roomsAndHalls := by
  refine isBounded_iff_forall_norm_le.2 ⟨2, fun z hz ↦ ?_⟩
  have hb := rhUnion_bounds (interior_subset hz)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have hz0 : z 0 ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2.1]
  have hz1 : z 1 ^ 2 ≤ 1 := by nlinarith [hb.2.2.1, hb.2.2.2]
  calc √(z 0 ^ 2 + z 1 ^ 2) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- The complement of `roomsAndHalls` is nonempty. -/
theorem roomsAndHalls_compl_nonempty : roomsAndHallsᶜ.Nonempty := by
  refine ⟨!₂[2, 0], fun h ↦ ?_⟩
  have hb := rhUnion_bounds (interior_subset h)
  simp only [Matrix.cons_val_zero] at hb
  linarith [hb.2.1]

private noncomputable def rhCright : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => rhOpenCenter
  | j + 1 => rhCright j ∪ rhOpenHall (j + 1) ∪ rhOpenRoom (j + 1)

/-- `roomsAndHalls` is connected. -/
theorem isConnected_roomsAndHalls : IsConnected roomsAndHalls := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 4]
  have hp₀ : p₀ ∈ rhOpenCenter := by
    rw [rhOpenCenter, mem_openBox_two]
    norm_num [p₀]
  have hCright_conn : ∀ n, IsConnected (rhCright n) ∧ p₀ ∈ rhCright n := by
    intro n
    induction n with
    | zero =>
      exact ⟨⟨⟨p₀, hp₀⟩, (convex_openBox _ _).isPreconnected⟩, hp₀⟩
    | succ n ih =>
      rcases ih with ⟨ih_conn, ih_p₀⟩
      have hH_conn : IsConnected (rhOpenHall (n + 1)) := by
        let q : EuclideanSpace ℝ (Fin 2) :=
          !₂[(rhX' n + rhX (n + 2)) / 2, 1 / (2 * ((n + 2).factorial : ℝ))]
        have hfac : (0 : ℝ) < ((n + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (n + 2)
        have hq : q ∈ rhOpenHall (n + 1) := by
          rw [rhOpenHall, mem_openBox_two]
          simp only [q, Nat.add_sub_cancel, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          have hlt := (rhX'_lt_rhX_succ n).trans (rhX_strictMono (Nat.lt_succ_self (n + 1)))
          exact ⟨⟨by linarith, by linarith⟩, ⟨by positivity,
            by rw [div_lt_div_iff₀ (by positivity) hfac]; linarith⟩⟩
        exact ⟨⟨q, hq⟩, (convex_openBox _ _).isPreconnected⟩
      have hR_conn : IsConnected (rhOpenRoom (n + 1)) := by
        let q : EuclideanSpace ℝ (Fin 2) := !₂[(rhX' (n + 1) + rhX (n + 2)) / 2, 1 / 2]
        have hq : q ∈ rhOpenRoom (n + 1) := by
          rw [rhOpenRoom, mem_openBox_two]
          simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hlt := rhX'_lt_rhX_succ (n + 1)
          exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩
        exact ⟨⟨q, hq⟩, (convex_openBox _ _).isPreconnected⟩
      have hinter1 : ∃ w, w ∈ rhCright n ∧ w ∈ rhOpenHall (n + 1) := by
        by_cases hn0 : n = 0
        · subst hn0
          refine ⟨!₂[1 / 4, 1 / 4], ?_, ?_⟩
          · rw [rhCright, rhOpenCenter, mem_openBox_two]; norm_num
          · rw [rhOpenHall, mem_openBox_two]; norm_num [rhX'_zero, rhX]
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
          let w : EuclideanSpace ℝ (Fin 2) :=
            !₂[(rhX' n + rhX (n + 1)) / 2, 1 / (2 * ((n + 2).factorial : ℝ))]
          have hfac : (0 : ℝ) < ((n + 2).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (n + 2)
          have hfac_ge : (2 : ℝ) ≤ 2 * ((n + 2).factorial : ℝ) := by
            have : (1 : ℝ) ≤ ((n + 2).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_pos (n + 2)
            linarith
          have hwR : w ∈ rhOpenRoom n := by
            rw [rhOpenRoom, mem_openBox_two]
            simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            have hlt := rhX'_lt_rhX_succ n
            exact ⟨⟨by linarith, by linarith⟩, ⟨by positivity,
              (div_le_div_of_nonneg_left zero_le_one (by norm_num) hfac_ge).trans_lt
                (by norm_num)⟩⟩
          have hwC : w ∈ rhCright n := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
            exact Or.inr hwR
          have hwH : w ∈ rhOpenHall (n + 1) := by
            rw [rhOpenHall, mem_openBox_two]
            simp only [w, Nat.add_sub_cancel, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            have hlt1 := rhX'_lt_rhX_succ n
            have hlt2 := rhX_strictMono (Nat.lt_succ_self (n + 1))
            exact ⟨⟨by linarith, by linarith⟩, ⟨by positivity,
              by rw [div_lt_div_iff₀ (by positivity) hfac]; linarith⟩⟩
          exact ⟨w, hwC, hwH⟩
      have hinter2 : ∃ w, w ∈ rhOpenHall (n + 1) ∧ w ∈ rhOpenRoom (n + 1) := by
        let w : EuclideanSpace ℝ (Fin 2) :=
          !₂[(rhX' (n + 1) + rhX (n + 2)) / 2, 1 / (2 * ((n + 2).factorial : ℝ))]
        have hfac : (0 : ℝ) < ((n + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (n + 2)
        have hfac_ge : (2 : ℝ) ≤ 2 * ((n + 2).factorial : ℝ) := by
          have : (1 : ℝ) ≤ ((n + 2).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (n + 2)
          linarith
        have hlt1 := rhX'_lt_rhX_succ (n + 1)
        have hlt2 : rhX' n < rhX' (n + 1) :=
          (rhX'_lt_rhX_succ n).trans (rhX_lt_rhX' (by omega))
        refine ⟨w, ?_, ?_⟩
        · rw [rhOpenHall, mem_openBox_two]
          simp only [w, Nat.add_sub_cancel, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by positivity,
            by rw [div_lt_div_iff₀ (by positivity) hfac]; linarith⟩⟩
        · rw [rhOpenRoom, mem_openBox_two]
          simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by positivity,
            (div_le_div_of_nonneg_left zero_le_one (by norm_num) hfac_ge).trans_lt
              (by norm_num)⟩⟩
      obtain ⟨w1, hw1C, hw1H⟩ := hinter1
      obtain ⟨w2, hw2H, hw2R⟩ := hinter2
      have h1_pre : IsPreconnected (rhCright n ∪ rhOpenHall (n + 1)) :=
        ih_conn.isPreconnected.union w1 hw1C hw1H hH_conn.isPreconnected
      have h2_pre : IsPreconnected (rhCright n ∪ rhOpenHall (n + 1) ∪ rhOpenRoom (n + 1)) :=
        h1_pre.union w2 (Or.inr hw2H) hw2R hR_conn.isPreconnected
      exact ⟨⟨⟨p₀, Or.inl (Or.inl ih_p₀)⟩, h2_pre⟩, Or.inl (Or.inl ih_p₀)⟩
  have hCright_sub : ∀ n, rhCright n ⊆ roomsAndHalls := by
    intro n
    induction n with
    | zero => exact rhOpenCenter_subset
    | succ n ih =>
      exact union_subset (union_subset ih (rhOpenHall_subset (by omega)))
        (rhOpenRoom_subset (by omega))
  have hmem_Cright : ∀ j ≥ 1, rhOpenRoom j ⊆ rhCright j ∧ rhOpenHall j ⊆ rhCright j := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact ⟨subset_union_right, subset_union_right.trans subset_union_left⟩
  have hunion_eq : roomsAndHalls = ⋃ n : ℕ, (rhCright n ∪ rhReflect '' rhCright n) := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion_subset fun n ↦ union_subset (hCright_sub n)
      (by rintro z ⟨w, hw, rfl⟩; exact rhReflect_mem_roomsAndHalls_iff.mpr (hCright_sub n hw)))
    rcases mem_roomsAndHalls_iff.mp hz with hc | ⟨j, hj, hR | hH | hrR | hrH⟩
    · exact mem_iUnion.mpr ⟨0, Or.inl hc⟩
    · exact mem_iUnion.mpr ⟨j, Or.inl ((hmem_Cright j hj).1 hR)⟩
    · exact mem_iUnion.mpr ⟨j, Or.inl ((hmem_Cright j hj).2 hH)⟩
    · obtain ⟨w, hw, rfl⟩ := hrR
      exact mem_iUnion.mpr ⟨j, Or.inr ⟨w, (hmem_Cright j hj).1 hw, rfl⟩⟩
    · obtain ⟨w, hw, rfl⟩ := hrH
      exact mem_iUnion.mpr ⟨j, Or.inr ⟨w, (hmem_Cright j hj).2 hw, rfl⟩⟩
  rw [hunion_eq]
  have hp₀_eq : rhReflect p₀ = p₀ := by ext i; fin_cases i <;> simp [p₀]
  have hpiece_conn : ∀ n, IsPreconnected (rhCright n ∪ rhReflect '' rhCright n) := fun n ↦ by
    have hc1 := (hCright_conn n).1
    have hc2 := hc1.image rhReflect rhReflect.continuous.continuousOn
    exact hc1.isPreconnected.union p₀ (hCright_conn n).2 ⟨p₀, (hCright_conn n).2, hp₀_eq⟩
      hc2.isPreconnected
  refine ⟨⟨p₀, mem_iUnion.mpr ⟨0, Or.inl (hCright_conn 0).2⟩⟩, ?_⟩
  rw [← sUnion_range]
  exact isPreconnected_sUnion p₀ (Set.range fun n ↦ rhCright n ∪ rhReflect '' rhCright n)
    (by rintro _ ⟨n, rfl⟩; exact Or.inl (hCright_conn n).2)
    (by rintro _ ⟨n, rfl⟩; exact hpiece_conn n)

private def clamp01 (t : ℝ) : ℝ := min 1 (max 0 t)

private lemma lipschitzWith_one_clamp01 : LipschitzWith 1 clamp01 := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clamp01]
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; exact abs_le.mp le_rfl
    · rw [max_eq_right ha, max_eq_left hb]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [max_eq_left ha, max_eq_right hb]
      exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
    · rw [max_eq_left ha, max_eq_left hb, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · rw [min_eq_right ha, min_eq_right hb]; exact abs_le.mp le_rfl
    · rw [min_eq_right ha, min_eq_left hb]
      exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
    · rw [min_eq_left ha, min_eq_right hb]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [min_eq_left ha, min_eq_left hb, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  exact (hmin _ _).trans (hmax x y)

private noncomputable def rhTestFn (j : ℕ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  clamp01 ((2 : ℝ) ^ (j + 2) * (z 0 - rhX j)) -
    clamp01 ((2 : ℝ) ^ (j + 2) * (-z 0 - rhX j))

private noncomputable def rhTestDeriv (j : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  if (rhX j < z 0 ∧ z 0 < rhX' j) ∨ (-rhX' j < z 0 ∧ z 0 < -rhX j) then
    ((2 : ℝ) ^ (j + 2)) • EuclideanSpace.proj (𝕜 := ℝ) 0
  else 0

private lemma rhTestFn_reflect (j : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    rhTestFn j (rhReflect z) = -rhTestFn j z := by
  simp only [rhTestFn, rhReflect_apply_zero, neg_neg]
  ring

private lemma rhTestFn_lipschitz {j : ℕ} :
    ∃ C : ℝ≥0, LipschitzWith C (rhTestFn j) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hL : LipschitzWith 1 L := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change |x 0 - y 0| ≤ 1 * ‖x - y‖
    have hnorm := PiLp.norm_apply_le (x - y) 0
    rw [PiLp.sub_apply, Real.norm_eq_abs] at hnorm
    linarith
  let s : ℝ≥0 := ⟨(2 : ℝ) ^ (j + 2), by positivity⟩
  have h1 : LipschitzWith s
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ clamp01 ((2 : ℝ) ^ (j + 2) * (z 0 - rhX j))) := by
    have haff : LipschitzWith s
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) ^ (j + 2) * (z 0 - rhX j)) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      have hLxy : |x 0 - y 0| ≤ dist x y := by
        simpa [L, Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] using hL.dist_le_mul x y
      rw [Real.dist_eq,
        show (2 : ℝ) ^ (j + 2) * (x 0 - rhX j) - (2 : ℝ) ^ (j + 2) * (y 0 - rhX j) =
          (2 : ℝ) ^ (j + 2) * (x 0 - y 0) by ring, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hLxy (by positivity)
    exact one_mul s ▸ lipschitzWith_one_clamp01.comp haff
  have h2 : LipschitzWith s
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ clamp01 ((2 : ℝ) ^ (j + 2) * (-z 0 - rhX j))) := by
    have haff : LipschitzWith s
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) ^ (j + 2) * (-z 0 - rhX j)) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      have hLxy : |x 0 - y 0| ≤ dist x y := by
        simpa [L, Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] using hL.dist_le_mul x y
      rw [Real.dist_eq,
        show (2 : ℝ) ^ (j + 2) * (-x 0 - rhX j) - (2 : ℝ) ^ (j + 2) * (-y 0 - rhX j) =
          -((2 : ℝ) ^ (j + 2) * (x 0 - y 0)) by ring, abs_neg, abs_mul,
        abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hLxy (by positivity)
    exact one_mul s ▸ lipschitzWith_one_clamp01.comp haff
  exact ⟨s + s, h1.sub h2⟩

private lemma rhTestFn_hasFDerivAt {j : ℕ} (hj : 1 ≤ j) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z 0 ∉ ({rhX j, rhX' j, -rhX j, -rhX' j} : Set ℝ)) :
    HasFDerivAt (rhTestFn j) (rhTestDeriv j z) z := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  obtain ⟨hne1, hne2, hne3, hne4⟩ := hz
  have hpos_x : 0 < rhX j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (rhX_one_le hj)
  have hxx' : rhX j < rhX' j := rhX_lt_rhX' hj
  have hpos_x' : 0 < rhX' j := hpos_x.trans hxx'
  have hpow_eq : (2 : ℝ) ^ (j + 2) * (rhX' j - rhX j) = 1 := by
    rw [rhX'_sub_rhX hj, one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hL_fderiv : ∀ w, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) L w :=
    fun w ↦ L.hasFDerivAt
  have hc : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) := L.continuous
  rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
  · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · rcases lt_or_gt_of_ne hne3 with hlt3 | hgt3
      · rcases lt_or_gt_of_ne hne4 with hlt4 | hgt4
        · have hev : rhTestFn j =ᶠ[𝓝 z] fun _ ↦ (-1 : ℝ) := by
            filter_upwards [(isOpen_Iio.preimage hc).mem_nhds hlt4] with w hw
            have hw0 : w 0 < -rhX' j := hw
            have hw1 : (2 : ℝ) ^ (j + 2) * (w 0 - rhX j) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
            have hw2 : 1 ≤ (2 : ℝ) ^ (j + 2) * (-w 0 - rhX j) := by
              rw [← hpow_eq]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have hw2_nn : 0 ≤ (2 : ℝ) ^ (j + 2) * (-w 0 - rhX j) := zero_le_one.trans hw2
            simp [rhTestFn, clamp01, max_eq_left hw1, max_eq_right hw2_nn, min_eq_left hw2]
          have hd : rhTestDeriv j z = 0 := by
            dsimp [rhTestDeriv]; rw [ite_eq_right]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
          rw [hd]
          exact (hasFDerivAt_const (-1 : ℝ) z).congr_of_eventuallyEq hev
        · have hev : rhTestFn j =ᶠ[𝓝 z] fun w ↦ (2 : ℝ) ^ (j + 2) * (w 0 + rhX j) := by
            filter_upwards [((isOpen_Ioo (a := -rhX' j) (b := -rhX j)).preimage hc).mem_nhds
              ⟨hgt4, hlt3⟩] with w hw
            have hw0 : -rhX' j < w 0 ∧ w 0 < -rhX j := hw
            have hw1 : (2 : ℝ) ^ (j + 2) * (w 0 - rhX j) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
            have hw2_nn : 0 ≤ (2 : ℝ) ^ (j + 2) * (-w 0 - rhX j) :=
              mul_nonneg (by positivity) (by linarith)
            have hw2_le : (2 : ℝ) ^ (j + 2) * (-w 0 - rhX j) ≤ 1 := by
              rw [← hpow_eq]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            simp [rhTestFn, clamp01, max_eq_left hw1, max_eq_right hw2_nn, min_eq_right hw2_le]
            ring
          have hd : rhTestDeriv j z = ((2 : ℝ) ^ (j + 2)) • L := by
            dsimp [rhTestDeriv]; rw [ite_eq_left]; exact Or.inr ⟨hgt4, hlt3⟩
          rw [hd]
          have hmain : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
              (2 : ℝ) ^ (j + 2) * (w 0 + rhX j)) (((2 : ℝ) ^ (j + 2)) • L) z := by
            simpa only [smul_eq_mul] using
              ((hL_fderiv z).add_const (rhX j)).const_mul ((2 : ℝ) ^ (j + 2))
          exact hmain.congr_of_eventuallyEq hev
      · have hev : rhTestFn j =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [((isOpen_Ioo (a := -rhX j) (b := rhX j)).preimage hc).mem_nhds
            ⟨hgt3, hlt1⟩] with w hw
          have hw0 : -rhX j < w 0 ∧ w 0 < rhX j := hw
          have hw1 : (2 : ℝ) ^ (j + 2) * (w 0 - rhX j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          have hw2 : (2 : ℝ) ^ (j + 2) * (-w 0 - rhX j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          simp [rhTestFn, clamp01, max_eq_left hw1, max_eq_left hw2]
        have hd : rhTestDeriv j z = 0 := by
          dsimp [rhTestDeriv]; rw [ite_eq_right]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith
        rw [hd]
        exact (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
    · have hev : rhTestFn j =ᶠ[𝓝 z] fun w ↦ (2 : ℝ) ^ (j + 2) * (w 0 - rhX j) := by
        filter_upwards [((isOpen_Ioo (a := rhX j) (b := rhX' j)).preimage hc).mem_nhds
          ⟨hgt1, hlt2⟩] with w hw
        have hw0 : rhX j < w 0 ∧ w 0 < rhX' j := hw
        have hw1_nn : 0 ≤ (2 : ℝ) ^ (j + 2) * (w 0 - rhX j) :=
          mul_nonneg (by positivity) (by linarith)
        have hw1_le : (2 : ℝ) ^ (j + 2) * (w 0 - rhX j) ≤ 1 := by
          rw [← hpow_eq]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hw2 : (2 : ℝ) ^ (j + 2) * (-w 0 - rhX j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        simp [rhTestFn, clamp01, max_eq_right hw1_nn, min_eq_right hw1_le, max_eq_left hw2]
      have hd : rhTestDeriv j z = ((2 : ℝ) ^ (j + 2)) • L := by
        dsimp [rhTestDeriv]; rw [ite_eq_left]; exact Or.inl ⟨hgt1, hlt2⟩
      rw [hd]
      have hmain : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
          (2 : ℝ) ^ (j + 2) * (w 0 - rhX j)) (((2 : ℝ) ^ (j + 2)) • L) z := by
        simpa only [smul_eq_mul] using
          ((hL_fderiv z).sub_const (rhX j)).const_mul ((2 : ℝ) ^ (j + 2))
      exact hmain.congr_of_eventuallyEq hev
  · have hev : rhTestFn j =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds hgt2] with w hw
      have hw0 : rhX' j < w 0 := hw
      have hw1 : 1 ≤ (2 : ℝ) ^ (j + 2) * (w 0 - rhX j) := by
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hw1_nn : 0 ≤ (2 : ℝ) ^ (j + 2) * (w 0 - rhX j) := zero_le_one.trans hw1
      have hw2 : (2 : ℝ) ^ (j + 2) * (-w 0 - rhX j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      simp [rhTestFn, clamp01, max_eq_right hw1_nn, min_eq_left hw1, max_eq_left hw2]
    have hd : rhTestDeriv j z = 0 := by
      dsimp [rhTestDeriv]; rw [ite_eq_right]; rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith
    rw [hd]
    exact (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq hev

private lemma volume_coord_zero_eq_zero (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {z | z 0 = c} = 0 := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := {c} ×ˢ univ
  have heq : {z : EuclideanSpace ℝ (Fin 2) | z 0 = c} = (splitFirstEquiv 1).symm ⁻¹' S := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, S, mem_prod, mem_singleton_iff, mem_univ, and_true]
    change z 0 = c ↔ ((splitFirstEquiv 1).symm z).1 = c
    simp
  rw [heq, (measurePreserving_splitFirstEquiv 1).symm.measure_preimage
    ((MeasurableSet.singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

private lemma roomsAndHalls_strip_subset {j : ℕ} (hj : 1 ≤ j) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ roomsAndHalls) (hx : rhX j < z 0 ∧ z 0 < rhX' j) :
    z ∈ openBox ![rhX j, 0] ![rhX' j, 1 / ((j + 1).factorial : ℝ)] := by
  have h1 : 0 < rhX j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (rhX_one_le hj)
  rcases mem_roomsAndHalls_iff.mp hz with hc | ⟨k, hk, hR | hH | hrR | hrH⟩
  · rw [rhOpenCenter, mem_openBox_two] at hc
    linarith [rhX_one_le hj, hc.1.2, hx.1]
  · rw [rhOpenRoom, mem_openBox_two] at hR
    rcases lt_or_ge k j with hkj | hjk
    · linarith [rhX_strictMono.monotone hkj, hR.1.2, hx.1]
    · have hle : rhX' j ≤ rhX' k := by
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact le_rfl
        · exact (rhX'_lt_rhX_succ j).le.trans
            ((rhX_strictMono.monotone hlt).trans (rhX_lt_rhX' hk).le)
      linarith [hR.1.1, hx.2]
  · rw [rhOpenHall, mem_openBox_two] at hH
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · have hle : rhX (k + 1) ≤ rhX j := rhX_strictMono.monotone hkj
      linarith [hH.1.2, hx.1]
    · exact mem_openBox_two.mpr ⟨hx, hH.2⟩
    · have hle : rhX' j ≤ rhX' (k - 1) := by
        rcases eq_or_lt_of_le (by omega : j ≤ k - 1) with heq | hlt
        · rw [heq]
        · exact (rhX'_le_rhX_of_lt hlt).le.trans (rhX_lt_rhX' (by omega)).le
      linarith [hH.1.1, hx.2]
  · obtain ⟨w, hw, rfl⟩ := hrR
    rw [rhOpenRoom, mem_openBox_two] at hw
    have : 0 ≤ rhX' k := rhX'_nonneg k
    simp only [rhReflect_apply_zero] at hx
    linarith [hw.1.1]
  · obtain ⟨w, hw, rfl⟩ := hrH
    rw [rhOpenHall, mem_openBox_two] at hw
    have : 0 ≤ rhX' (k - 1) := rhX'_nonneg (k - 1)
    simp only [rhReflect_apply_zero] at hx
    linarith [hw.1.1]

/-- **Poincaré failure**: `roomsAndHalls` is not a $p$-Poincaré domain for any
$1 \le p < \infty$. -/
theorem not_isPoincareDomain_roomsAndHalls {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ MeasureTheory.IsPoincareDomain volume ⟨roomsAndHalls, isOpen_roomsAndHalls⟩ p := by
  rintro ⟨C, hC0, hC⟩
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨roomsAndHalls, isOpen_roomsAndHalls⟩
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  let q : ℝ := p.toReal
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp hp1
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
    isBounded_roomsAndHalls.measure_lt_top
  have hfin_meas : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 hΩ_fin.ne
  have hbound_j : ∀ j ≥ 1,
      ((j + 1).factorial : ℝ) ≤ (C * (2 : ℝ) ^ (j + 2)) ^ q := by
    intro j hj
    obtain ⟨Llip, hLlip⟩ := rhTestFn_lipschitz (j := j)
    have hloc : LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ (Fin 2))) (rhTestFn j) :=
      hLlip.locallyLipschitz.locallyLipschitzOn
    have hae_fd : ∀ᵐ z ∂volume, z ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        HasFDerivAt (rhTestFn j) (rhTestDeriv j z) z := by
      have hbad : volume {z : EuclideanSpace ℝ (Fin 2) |
          z 0 ∈ ({rhX j, rhX' j, -rhX j, -rhX' j} : Set ℝ)} = 0 := by
        have hsub : {z : EuclideanSpace ℝ (Fin 2) |
            z 0 ∈ ({rhX j, rhX' j, -rhX j, -rhX' j} : Set ℝ)} ⊆
            {z | z 0 = rhX j} ∪ {z | z 0 = rhX' j} ∪
              {z | z 0 = -rhX j} ∪ {z | z 0 = -rhX' j} := by
          intro z hz
          simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_union] at hz ⊢
          tauto
        refine measure_mono_null hsub ?_
        simp [measure_union_null, volume_coord_zero_eq_zero]
      have hnot_bad : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) ∂volume,
          z 0 ∉ ({rhX j, rhX' j, -rhX j, -rhX' j} : Set ℝ) := by
        rw [ae_iff]
        simpa only [not_not] using hbad
      filter_upwards [hnot_bad] with z hz _
      exact rhTestFn_hasFDerivAt hj hz
    have hweak : HasWeakFDerivOn volume Ω (rhTestFn j) (rhTestDeriv j) :=
      hloc.hasWeakFDerivOn hae_fd
    have hu_meas : AEStronglyMeasurable (rhTestFn j) (volume.restrict (Ω : Set _)) :=
      hLlip.continuous.aestronglyMeasurable
    have hu_bd : ∀ z, ‖rhTestFn j z‖ ≤ 2 := fun z ↦ by
      have h01 : ∀ t, 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := fun t ↦ by
        dsimp [clamp01]
        exact ⟨le_min zero_le_one (le_max_left 0 t), min_le_left 1 _⟩
      have ha := h01 ((2 : ℝ) ^ (j + 2) * (z 0 - rhX j))
      have hb := h01 ((2 : ℝ) ^ (j + 2) * (-z 0 - rhX j))
      dsimp only [rhTestFn]
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hu_mem : MemLp (rhTestFn j) p (volume.restrict (Ω : Set _)) :=
      MemLp.of_bound hu_meas 2 (Eventually.of_forall hu_bd)
    have hD_meas : AEStronglyMeasurable (rhTestDeriv j) (volume.restrict (Ω : Set _)) := by
      have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) |
          (rhX j < z 0 ∧ z 0 < rhX' j) ∨ (-rhX' j < z 0 ∧ z 0 < -rhX j)} :=
        ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).union
          (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).measurableSet
      exact (measurable_const.indicator hset).aestronglyMeasurable.congr
        (Eventually.of_forall fun z ↦ by
          dsimp [rhTestDeriv, indicator]
          split_ifs <;> rfl)
    have hD_bd : ∀ z, ‖rhTestDeriv j z‖ ≤ (2 : ℝ) ^ (j + 2) := fun z ↦ by
      dsimp [rhTestDeriv]
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hproj : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0‖ ≤ 1 := by
          rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
          intro v
          simpa using PiLp.norm_apply_le v 0
        exact mul_le_of_le_one_right (by positivity) hproj
      · simp
    have hD_mem : MemLp (rhTestDeriv j) p (volume.restrict (Ω : Set _)) :=
      MemLp.of_bound hD_meas ((2 : ℝ) ^ (j + 2)) (Eventually.of_forall hD_bd)
    obtain ⟨v, hv_val, hv_grad⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_mem hD_mem hweak
    have hint0 : ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin 2))), rhTestFn j z ∂volume = 0 := by
      have hmp : MeasurePreserving rhReflect volume volume := rhReflect.measurePreserving
      have hpre : rhReflect ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))) = Ω := by
        ext z; exact rhReflect_mem_roomsAndHalls_iff
      have heq : ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin 2))), rhTestFn j z ∂volume =
          ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin 2))), rhTestFn j (rhReflect z) ∂volume := by
        conv_rhs => rw [← hpre]
        exact (hmp.setIntegral_preimage_emb rhReflect.toHomeomorph.measurableEmbedding
          (rhTestFn j) (Ω : Set _)).symm
      have hneg : ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin 2))), rhTestFn j (rhReflect z) ∂volume =
          -∫ z in (Ω : Set (EuclideanSpace ℝ (Fin 2))), rhTestFn j z ∂volume := by
        simp_rw [rhTestFn_reflect]
        exact integral_neg _
      linarith
    have havg0 : ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin 2))), W1p.value v y ∂volume = 0 := by
      rw [average_congr hv_val, setAverage_eq, hint0, smul_zero]
    have hineq := hC v
    rw [havg0] at hineq
    simp_rw [sub_zero] at hineq
    have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have hrhs : ‖W1p.gradient v‖ₑ ^ q ≤
        ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ q *
          (2 / ((2 : ℝ) ^ (j + 2) * ((j + 1).factorial : ℝ)))) := by
      have heLp_g : eLpNorm (W1p.gradient v) p (volume.restrict (Ω : Set _)) =
          (∫⁻ z in (Ω : Set _), ‖W1p.gradient v z‖ₑ ^ q ∂volume) ^ (1 / q) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp]
        exact Lp.aestronglyMeasurable _
      rw [Lp.eNorm_def, heLp_g, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      have heq_grad : ∫⁻ z in (Ω : Set _), ‖W1p.gradient v z‖ₑ ^ q ∂volume =
          ∫⁻ z in (Ω : Set _), ‖rhTestDeriv j z‖ₑ ^ q ∂volume := by
        refine lintegral_congr_ae (hv_grad.mono fun z hz ↦ ?_)
        dsimp only
        rw [hz, ← ofReal_norm, ← ofReal_norm,
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.norm_map _]
      rw [heq_grad]
      let B1 : Set (EuclideanSpace ℝ (Fin 2)) :=
        openBox ![rhX j, 0] ![rhX' j, 1 / ((j + 1).factorial : ℝ)]
      let B2 : Set (EuclideanSpace ℝ (Fin 2)) :=
        openBox ![-rhX' j, 0] ![-rhX j, 1 / ((j + 1).factorial : ℝ)]
      have hB_meas : MeasurableSet (B1 ∪ B2) :=
        (isOpen_openBox ![rhX j, 0] ![rhX' j, 1 / ((j + 1).factorial : ℝ)]).measurableSet.union
          (isOpen_openBox ![-rhX' j, 0] ![-rhX j, 1 / ((j + 1).factorial : ℝ)]).measurableSet
      have hpt_grad : ∀ z ∈ (Ω : Set _), ‖rhTestDeriv j z‖ₑ ^ q ≤
          (B1 ∪ B2).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ q)) z := by
        intro z hz
        by_cases hmem : z ∈ B1 ∪ B2
        · rw [indicator_of_mem hmem]
          have hnb : ‖rhTestDeriv j z‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 2)) := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hD_bd z)
          exact (ENNReal.rpow_le_rpow hnb hq_pos.le).trans_eq
            (ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le)
        · rw [indicator_of_notMem hmem]
          have hdz0 : rhTestDeriv j z = 0 := by
            dsimp [rhTestDeriv]
            rw [ite_eq_right]
            rintro (hx | hx)
            · exact hmem (Or.inl (roomsAndHalls_strip_subset hj hz hx))
            · have hz' : rhReflect z ∈ roomsAndHalls := rhReflect_mem_roomsAndHalls_iff.mpr hz
              have hx' : rhX j < (rhReflect z) 0 ∧ (rhReflect z) 0 < rhX' j := by
                simp only [rhReflect_apply_zero]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
              have hB1 := roomsAndHalls_strip_subset hj hz' hx'
              rw [mem_openBox_two] at hB1
              refine hmem (Or.inr (mem_openBox_two.mpr ⟨⟨?_, ?_⟩, hB1.2⟩)) <;>
                · simp only [rhReflect_apply_zero] at hB1; linarith [hB1.1]
          simp [hdz0, ENNReal.zero_rpow_of_pos hq_pos]
      calc ∫⁻ z in (Ω : Set _), ‖rhTestDeriv j z‖ₑ ^ q ∂volume
          ≤ ∫⁻ z in (Ω : Set _), (B1 ∪ B2).indicator
              (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ q)) z ∂volume :=
            setLIntegral_mono_ae' Ω.isOpen.measurableSet (.of_forall hpt_grad)
        _ ≤ ∫⁻ z, (B1 ∪ B2).indicator
              (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ q)) z ∂volume :=
            lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ q) * volume (B1 ∪ B2) := by
            rw [lintegral_indicator hB_meas, setLIntegral_const]
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ q) * (volume B1 + volume B2) := by
            gcongr; exact measure_union_le _ _
        _ = ENNReal.ofReal (((2 : ℝ) ^ (j + 2)) ^ q *
              (2 / ((2 : ℝ) ^ (j + 2) * ((j + 1).factorial : ℝ)))) := by
            have hB1_vol : volume B1 =
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 2) * (1 / ((j + 1).factorial : ℝ))) := by
              dsimp only [B1]
              rw [volume_openBox, Fin.prod_univ_two]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                sub_zero]
              rw [rhX'_sub_rhX hj, ENNReal.ofReal_mul (by positivity)]
            have hB2_vol : volume B2 =
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 2) * (1 / ((j + 1).factorial : ℝ))) := by
              dsimp only [B2]
              rw [volume_openBox, Fin.prod_univ_two]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                sub_zero]
              rw [show -rhX j - -rhX' j = rhX' j - rhX j by ring, rhX'_sub_rhX hj,
                ENNReal.ofReal_mul (by positivity)]
            rw [hB1_vol, hB2_vol, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hinv : ((1 / 2 : ℝ) ^ (j + 2)) = ((2 : ℝ) ^ (j + 2))⁻¹ := by
              rw [one_div, inv_pow]
            rw [hinv]
            have h2_ne : (2 : ℝ) ^ (j + 2) ≠ 0 := by positivity
            have hfac_ne : ((j + 1).factorial : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.factorial_pos (j + 1)).ne'
            field_simp
            ring
    have hpow_ineq : ∫⁻ z in (Ω : Set _), ‖rhTestFn j z‖ₑ ^ q ∂volume ≤
        ENNReal.ofReal (C ^ q) * ‖W1p.gradient v‖ₑ ^ q := by
      have hpow := ENNReal.rpow_le_rpow hineq hq_pos.le
      have hCq : ENNReal.ofReal C ^ q = ENNReal.ofReal (C ^ q) :=
        ENNReal.ofReal_rpow_of_nonneg hC0 hq_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, hCq] at hpow
      have hlhs' : ∫⁻ z in (Ω : Set _), ‖rhTestFn j z‖ₑ ^ q ∂volume ≤
          eLpNorm (fun x ↦ W1p.value v x) p (volume.restrict Ω) ^ q := by
        have heLp_v : eLpNorm (fun x ↦ W1p.value v x) p (volume.restrict (Ω : Set _)) =
            (∫⁻ z in (Ω : Set _), ‖W1p.value v z‖ₑ ^ q ∂volume) ^ (1 / q) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp]
          exact Lp.aestronglyMeasurable (W1p.value v)
        have heq : ∫⁻ z in (Ω : Set _), ‖W1p.value v z‖ₑ ^ q ∂volume =
            ∫⁻ z in (Ω : Set _), ‖rhTestFn j z‖ₑ ^ q ∂volume := by
          refine lintegral_congr_ae (hv_val.mono fun z hz ↦ ?_)
          dsimp only
          rw [hz]
        rw [heLp_v, heq, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      exact hlhs'.trans hpow
    have hval_lb : ENNReal.ofReal (2 / (2 : ℝ) ^ (j + 2)) ≤
        ∫⁻ z in (Ω : Set _), ‖rhTestFn j z‖ₑ ^ q ∂volume := by
      have hdisj_R : Disjoint (rhOpenRoom j) (rhReflect '' rhOpenRoom j) := by
        rw [Set.disjoint_left]
        rintro z hz ⟨w, hw, rfl⟩
        rw [rhOpenRoom, mem_openBox_two] at hz hw
        simp only [rhReflect_apply_zero] at hz
        linarith [rhX'_nonneg j, hz.1.1, hw.1.1]
      have hsub_union : rhOpenRoom j ∪ rhReflect '' rhOpenRoom j ⊆ (Ω : Set _) :=
        union_subset (rhOpenRoom_subset hj) (rhReflect_openRoom_subset hj)
      have hR_open : IsOpen (rhOpenRoom j) :=
        isOpen_openBox ![rhX' j, 0] ![rhX (j + 1), 1]
      have hR_meas : MeasurableSet (rhOpenRoom j) := hR_open.measurableSet
      have hRR_meas : MeasurableSet (rhReflect '' rhOpenRoom j) :=
        (rhReflect.toHomeomorph.isOpenMap _ hR_open).measurableSet
      have hval_R : ∀ z ∈ rhOpenRoom j, ‖rhTestFn j z‖ₑ ^ q = 1 := fun z hz ↦ by
        rw [rhOpenRoom, mem_openBox_two] at hz
        have hz_gt : rhX' j < z 0 := hz.1.1
        have hz_val : rhTestFn j z = 1 := by
          have hpow_eq : (2 : ℝ) ^ (j + 2) * (rhX' j - rhX j) = 1 := by
            rw [rhX'_sub_rhX hj, one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
          have hw1 : 1 ≤ (2 : ℝ) ^ (j + 2) * (z 0 - rhX j) := by
            rw [← hpow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hw1_nn : 0 ≤ (2 : ℝ) ^ (j + 2) * (z 0 - rhX j) := zero_le_one.trans hw1
          have hw2 : (2 : ℝ) ^ (j + 2) * (-z 0 - rhX j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (by linarith [rhX_nonneg j, rhX'_nonneg j])
          simp [rhTestFn, clamp01, max_eq_right hw1_nn, min_eq_left hw1, max_eq_left hw2]
        simp [hz_val]
      have hval_RR : ∀ z ∈ rhReflect '' rhOpenRoom j, ‖rhTestFn j z‖ₑ ^ q = 1 := by
        rintro z ⟨w, hw, rfl⟩
        rw [rhTestFn_reflect, eNorm_neg]
        exact hval_R w hw
      have hvol_R : volume (rhOpenRoom j) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 2)) := by
        rw [rhOpenRoom, volume_openBox, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
          ENNReal.ofReal_one, mul_one]
        rw [rhX_succ_sub_rhX' hj]
      have hvol_RR : volume (rhReflect '' rhOpenRoom j) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 2)) := by
        have hpre : rhReflect ⁻¹' rhOpenRoom j = rhReflect '' rhOpenRoom j := by
          ext z
          constructor
          · intro hz; exact ⟨rhReflect z, hz, rhReflect_rhReflect z⟩
          · rintro ⟨w, hw, rfl⟩; simpa using hw
        rw [← hpre, rhReflect.measurePreserving.measure_preimage hR_meas.nullMeasurableSet, hvol_R]
      calc ENNReal.ofReal (2 / (2 : ℝ) ^ (j + 2))
          = volume (rhOpenRoom j) + volume (rhReflect '' rhOpenRoom j) := by
            rw [hvol_R, hvol_RR, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            rw [one_div, inv_pow, div_eq_mul_inv]
            ring
        _ = ∫⁻ z in rhOpenRoom j, ‖rhTestFn j z‖ₑ ^ q ∂volume +
              ∫⁻ z in rhReflect '' rhOpenRoom j, ‖rhTestFn j z‖ₑ ^ q ∂volume := by
            rw [setLIntegral_congr_fun hR_meas hval_R, setLIntegral_congr_fun hRR_meas hval_RR,
              setLIntegral_one, setLIntegral_one]
        _ = ∫⁻ z in rhOpenRoom j ∪ rhReflect '' rhOpenRoom j, ‖rhTestFn j z‖ₑ ^ q ∂volume :=
            (lintegral_union hRR_meas hdisj_R).symm
        _ ≤ ∫⁻ z in (Ω : Set _), ‖rhTestFn j z‖ₑ ^ q ∂volume := lintegral_mono_set hsub_union
    have hcomb := hval_lb.trans (hpow_ineq.trans (mul_le_mul_right hrhs _))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC0 q), ENNReal.ofReal_le_ofReal_iff (by positivity)]
      at hcomb
    have h2pos : (0 : ℝ) < 2 / (2 : ℝ) ^ (j + 2) := by positivity
    have hfac_pos : (0 : ℝ) < ((j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (j + 1)
    have hsimp : C ^ q * (((2 : ℝ) ^ (j + 2)) ^ q *
        (2 / ((2 : ℝ) ^ (j + 2) * ((j + 1).factorial : ℝ)))) =
        ((C * (2 : ℝ) ^ (j + 2)) ^ q / ((j + 1).factorial : ℝ)) * (2 / (2 : ℝ) ^ (j + 2)) := by
      rw [Real.mul_rpow hC0 (by positivity)]
      ring
    rw [hsimp] at hcomb
    have hdiv1 : 1 ≤ (C * (2 : ℝ) ^ (j + 2)) ^ q / ((j + 1).factorial : ℝ) :=
      (le_mul_iff_one_le_left h2pos).mp hcomb
    exact (one_le_div hfac_pos).mp hdiv1
  let K : ℝ := (max C 1 * 4) ^ q
  let A : ℝ := (2 : ℝ) ^ q
  have hK1 : 1 ≤ K := Real.one_le_rpow (by linarith [le_max_right C 1]) hq_pos.le
  have hA1 : 1 ≤ A := Real.one_le_rpow (by norm_num) hq_pos.le
  have hbound2 : ∀ j ≥ 1, ((j + 1).factorial : ℝ) ≤ K * A ^ j := by
    intro j hj
    have h1 := hbound_j j hj
    have hCmax : (C * (2 : ℝ) ^ (j + 2)) ^ q ≤ K * A ^ j := by
      have hbase : C * (2 : ℝ) ^ (j + 2) ≤ (max C 1 * 4) * (2 : ℝ) ^ j := by
        calc C * (2 : ℝ) ^ (j + 2)
            = C * 4 * (2 : ℝ) ^ j := by ring
          _ ≤ max C 1 * 4 * (2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)) (by positivity)
      calc (C * (2 : ℝ) ^ (j + 2)) ^ q
          ≤ ((max C 1 * 4) * (2 : ℝ) ^ j) ^ q :=
            Real.rpow_le_rpow (mul_nonneg hC0 (by positivity)) hbase hq_pos.le
        _ = K * ((2 : ℝ) ^ j) ^ q := Real.mul_rpow (by positivity) (by positivity)
        _ = K * A ^ j := by
            congr 1
            rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
              mul_comm (j : ℝ) q, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    exact h1.trans hCmax
  let M : ℕ := Nat.ceil (2 * A) + 1
  have hM1 : 1 ≤ M := by omega
  have hMA : 2 * A ≤ (M : ℝ) := by
    have := Nat.le_ceil (2 * A)
    exact this.trans (by exact_mod_cast Nat.le_succ _)
  have hind : ∀ k : ℕ, K * A ^ (M + k) * ((2 : ℝ) ^ k * (M.factorial : ℝ)) ≤
      (((M + k).factorial : ℝ)) * (K * A ^ M) := by
    intro k
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hfac_succ : (((M + (k + 1)).factorial : ℝ)) =
          ((M + k + 1 : ℕ) : ℝ) * (((M + k).factorial : ℝ)) := by
        rw [show M + (k + 1) = M + k + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      have h2A_le : 2 * A ≤ ((M + k + 1 : ℕ) : ℝ) := by
        refine hMA.trans ?_
        exact_mod_cast (by omega : M ≤ M + k + 1)
      calc K * A ^ (M + (k + 1)) * ((2 : ℝ) ^ (k + 1) * (M.factorial : ℝ))
          = (K * A ^ (M + k) * ((2 : ℝ) ^ k * (M.factorial : ℝ))) * (2 * A) := by ring
        _ ≤ (((M + k).factorial : ℝ) * (K * A ^ M)) * ((M + k + 1 : ℕ) : ℝ) :=
            mul_le_mul ih h2A_le (by positivity) (by positivity)
        _ = ((M + (k + 1)).factorial : ℝ) * (K * A ^ M) := by rw [hfac_succ]; ring
  let k : ℕ := Nat.ceil (K * A ^ M) + 1
  have hk_lt : K * A ^ M < (2 : ℝ) ^ k * (M.factorial : ℝ) := by
    have hk1 : K * A ^ M < (k : ℝ) := by
      have := Nat.le_ceil (K * A ^ M)
      have : (Nat.ceil (K * A ^ M) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self _
      linarith
    have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
    have hMfac : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    calc K * A ^ M < (2 : ℝ) ^ k := hk1.trans hk2
      _ ≤ (2 : ℝ) ^ k * (M.factorial : ℝ) := le_mul_of_one_le_right (by positivity) hMfac
  have hstep := hind k
  have hbig : K * A ^ (M + k) < ((M + k).factorial : ℝ) := by
    have hX_pos : 0 < K * A ^ (M + k) := by positivity
    by_contra! hle
    have hlt1 := mul_lt_mul_of_pos_left hk_lt hX_pos
    have hle2 := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ K * A ^ M)
    linarith
  have hcontra := hbound2 (M + k - 1) (by omega)
  rw [show M + k - 1 + 1 = M + k by omega] at hcontra
  have hA_mono : A ^ (M + k - 1) ≤ A ^ (M + k) := pow_le_pow_right₀ hA1 (by omega)
  have hmul := mul_le_mul_of_nonneg_left hA_mono (by positivity : 0 ≤ K)
  linarith

/-- **$L^s$-averaging failure**: `roomsAndHalls` fails to be an $L^s$-averaging domain for every
$1 \le s$. -/
theorem not_isLsAveraging_roomsAndHalls {s : ℝ} (hs : 1 ≤ s) :
    ¬ MeasureTheory.IsLsAveraging volume roomsAndHalls s := by
  let swapXY : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ !₂[z 1, z 0]
      invFun := fun z ↦ !₂[z 1, z 0]
      left_inv := fun z ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [add_comm] }
  let T : ℕ → Tube 1 := fun i ↦
    { l := 1 / 4
      r := (1 / 2 : ℝ) ^ (i + 4)
      hl := by norm_num
      hr := by positivity
      origin := !₂[(rhX' (i + 1) + rhX (i + 2)) / 2, 1 / 2]
      orient := swapXY }
  let ΩT : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    {z | rhX' (i + 1) < z 0 ∧ z 0 < rhX (i + 2) ∧ 1 / 2 ≤ z 1 ∧ z 1 ≤ 3 / 4}
  have hswap : ∀ w : EuclideanSpace ℝ (Fin 2), swapXY.symm w = !₂[w 1, w 0] := fun _ ↦ rfl
  have hcoord : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      (T i).localCoord z =
        (z 1 - 1 / 2, WithLp.toLp 2 (fun _ : Fin 1 ↦ z 0 - (rhX' (i + 1) + rhX (i + 2)) / 2)) := by
    intro i z
    refine Prod.ext ?_ ?_
    · rw [Tube.localCoord_apply]
      dsimp only [T]
      rw [hswap]
      simp
    · ext k
      fin_cases k
      rw [Tube.localCoord_apply]
      dsimp only [T]
      rw [hswap]
      simp
  have hmid : ∀ i : ℕ,
      (rhX (i + 2) - rhX' (i + 1)) / 2 = (1 / 2 : ℝ) ^ (i + 4) := fun i ↦ by
    rw [rhX_succ_sub_rhX' (by omega)]
    ring
  have hEss : ∀ i : ℕ, IsEssentialTube roomsAndHalls (T i) (ΩT i) 1 := by
    intro i
    have htoSet : ∀ z, z ∈ (T i).toSet ↔
        rhX' (i + 1) ≤ z 0 ∧ z 0 ≤ rhX (i + 2) ∧ 1 / 2 ≤ z 1 ∧ z 1 ≤ 3 / 4 := by
      intro z
      rw [Tube.mem_toSet, hcoord i z]
      simp only [mem_Icc, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, T]
      have hm := hmid i
      constructor
      · rintro ⟨⟨ht1, ht2⟩, hy⟩
        rw [abs_le] at hy
        exact ⟨by linarith [hy.1], by linarith [hy.2], by linarith, by linarith⟩
      · rintro ⟨hx1, hx2, hy1, hy2⟩
        refine ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hwall : ∀ z, z ∈ (T i).wall ↔
        (z 0 = rhX' (i + 1) ∨ z 0 = rhX (i + 2)) ∧ 1 / 2 ≤ z 1 ∧ z 1 ≤ 3 / 4 := by
      intro z
      rw [Tube.mem_wall, hcoord i z]
      simp only [mem_Icc, mem_sphere, dist_zero_right, EuclideanSpace.norm_eq,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, T]
      have hm := hmid i
      constructor
      · rintro ⟨⟨ht1, ht2⟩, hy⟩
        rw [abs_eq (by positivity)] at hy
        exact ⟨by rcases hy with hy | hy <;> [right; left] <;> linarith,
          by linarith, by linarith⟩
      · rintro ⟨hx | hx, hy1, hy2⟩
        · exact ⟨⟨by linarith, by linarith⟩, abs_eq (by positivity) |>.mpr (Or.inr (by linarith))⟩
        · exact ⟨⟨by linarith, by linarith⟩, abs_eq (by positivity) |>.mpr (Or.inl (by linarith))⟩
    have hinter_eq : (T i).toSet ∩ roomsAndHalls = ΩT i := by
      refine Subset.antisymm (fun z ⟨hzT, hzΩ⟩ ↦ ?_) (fun z hz ↦ ⟨?_, ?_⟩)
      · rw [htoSet] at hzT
        refine ⟨lt_of_le_of_ne hzT.1 ?_, lt_of_le_of_ne hzT.2.1 ?_, hzT.2.2⟩
        · intro heq
          have hx0 : z 0 = rhX' (i + 1) := heq.symm
          have hmem : ∀ w ∈ roomsAndHalls, w 0 = rhX' (i + 1) → w 1 < 1 / 2 := by
            intro w hw hw0
            have hfac_ge : ∀ m ≥ 1, 1 / ((m + 1).factorial : ℝ) ≤ 1 / 2 := fun m hm ↦ by
              have : (2 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
                exact_mod_cast Nat.factorial_le (by omega : 2 ≤ m + 1)
              exact div_le_div_of_nonneg_left zero_le_one zero_lt_two this
            rcases mem_roomsAndHalls_iff.mp hw with hc | ⟨k, hk, hR | hH | hrR | hrH⟩
            · rw [rhOpenCenter, mem_openBox_two] at hc
              linarith [rhX_one_le (by omega : 1 ≤ i + 1), rhX_lt_rhX' (by omega : 1 ≤ i + 1),
                hc.1.2]
            · rw [rhOpenRoom, mem_openBox_two] at hR
              rcases lt_or_ge k (i + 1) with hki | hik
              · linarith [rhX_strictMono.monotone hki, rhX_lt_rhX' (by omega : 1 ≤ i + 1),
                  hR.1.2]
              · have : rhX' (i + 1) ≤ rhX' k := by
                  rcases eq_or_lt_of_le hik with rfl | hlt
                  · exact le_rfl
                  · exact (rhX'_lt_rhX_succ (i + 1)).le.trans
                      ((rhX_strictMono.monotone hlt).trans (rhX_lt_rhX' hk).le)
                linarith [hR.1.1]
            · rw [rhOpenHall, mem_openBox_two] at hH
              exact hH.2.2.trans_le (hfac_ge k hk)
            · obtain ⟨u, hu, rfl⟩ := hrR
              rw [rhOpenRoom, mem_openBox_two] at hu
              simp only [rhReflect_apply_zero] at hw0
              linarith [rhX'_nonneg k, rhX'_nonneg (i + 1), hu.1.1]
            · obtain ⟨u, hu, rfl⟩ := hrH
              rw [rhOpenHall, mem_openBox_two] at hu
              simp only [rhReflect_apply_zero] at hw0
              linarith [rhX'_nonneg (k - 1), rhX'_nonneg (i + 1), hu.1.1]
          linarith [hmem z hzΩ hx0, hzT.2.2.1]
        · intro heq
          have hmem : ∀ w ∈ roomsAndHalls, w 0 = rhX (i + 2) → w 1 < 1 / 2 := by
            intro w hw hw0
            have hfac_ge : ∀ m ≥ 1, 1 / ((m + 1).factorial : ℝ) ≤ 1 / 2 := fun m hm ↦ by
              have : (2 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
                exact_mod_cast Nat.factorial_le (by omega : 2 ≤ m + 1)
              exact div_le_div_of_nonneg_left zero_le_one zero_lt_two this
            rcases mem_roomsAndHalls_iff.mp hw with hc | ⟨k, hk, hR | hH | hrR | hrH⟩
            · rw [rhOpenCenter, mem_openBox_two] at hc
              linarith [rhX_one_le (by omega : 1 ≤ i + 2), hc.1.2]
            · rw [rhOpenRoom, mem_openBox_two] at hR
              rcases le_or_gt k (i + 1) with hki | hik
              · linarith [rhX_strictMono.monotone (by omega : k + 1 ≤ i + 2), hR.1.2]
              · have : rhX (i + 2) ≤ rhX' k :=
                  (rhX_strictMono.monotone (by omega : i + 2 ≤ k)).trans (rhX_lt_rhX' hk).le
                linarith [hR.1.1]
            · rw [rhOpenHall, mem_openBox_two] at hH
              exact hH.2.2.trans_le (hfac_ge k hk)
            · obtain ⟨u, hu, rfl⟩ := hrR
              rw [rhOpenRoom, mem_openBox_two] at hu
              simp only [rhReflect_apply_zero] at hw0
              linarith [rhX'_nonneg k, rhX_nonneg (i + 2), hu.1.1]
            · obtain ⟨u, hu, rfl⟩ := hrH
              rw [rhOpenHall, mem_openBox_two] at hu
              simp only [rhReflect_apply_zero] at hw0
              linarith [rhX'_nonneg (k - 1), rhX_nonneg (i + 2), hu.1.1]
          linarith [hmem z hzΩ heq, hzT.2.2.1]
      · exact (htoSet z).mpr ⟨hz.1.le, hz.2.1.le, hz.2.2⟩
      · refine rhOpenRoom_subset (by omega : 1 ≤ i + 1) ?_
        rw [rhOpenRoom, mem_openBox_two]
        exact ⟨⟨hz.1, hz.2.1⟩, ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩⟩
    refine ⟨hinter_eq.symm.subset, ?_, ?_, ?_, one_pos, fun t ht ↦ ?_⟩
    · have hconv : Convex ℝ (ΩT i) := by
        intro x hx y hy a b ha hb hab
        simp only [ΩT, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_add] at hab; subst hab; simpa using hy
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · simp only [add_zero] at hab; subst hab; simpa using hx
          · have h1 : rhX' (i + 1) = a * rhX' (i + 1) + b * rhX' (i + 1) := by
              linear_combination -(rhX' (i + 1)) * hab
            have h2 : rhX (i + 2) = a * rhX (i + 2) + b * rhX (i + 2) := by
              linear_combination -(rhX (i + 2)) * hab
            refine ⟨by linarith [mul_lt_mul_of_pos_left hx.1 ha_pos,
                mul_lt_mul_of_pos_left hy.1 hb_pos],
              by linarith [mul_lt_mul_of_pos_left hx.2.1 ha_pos,
                mul_lt_mul_of_pos_left hy.2.1 hb_pos],
              by nlinarith [hx.2.2.1, hy.2.2.1], by nlinarith [hx.2.2.2, hy.2.2.2]⟩
      let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(rhX' (i + 1) + rhX (i + 2)) / 2, 1 / 2]
      have hx₀ : x₀ ∈ ΩT i := by
        have hlt := rhX'_lt_rhX_succ (i + 1)
        simp only [ΩT, x₀, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
      exact ⟨⟨x₀, hx₀⟩, hconv.isPreconnected⟩
    · intro C hC _ hsub
      exact Subset.antisymm (hC.trans hinter_eq.subset) hsub
    · rw [Set.disjoint_left]
      intro z hzΩ hzw
      rw [hwall] at hzw
      rcases hzw.1 with h | h <;> linarith [hzΩ.1, hzΩ.2.1]
    · have hslice_eq : (T i).slice (ΩT i) t = ball (0 : EuclideanSpace ℝ (Fin 1)) ((T i).r) := by
        ext y
        rw [Tube.mem_slice, ← (T i).localCoord.symm_apply_apply ((T i).localCoord.symm (t, y))]
        simp only [MeasurableEquiv.apply_symm_apply, ΩT, mem_ofPred_eq, mem_ball, dist_zero_right,
          EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
          Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
        have heq_0 : ((T i).localCoord.symm (t, y)) 0 =
            (rhX' (i + 1) + rhX (i + 2)) / 2 + y 0 := by
          rw [Tube.localCoord_symm_apply]
          change !₂[(rhX' (i + 1) + rhX (i + 2)) / 2, 1 / 2] 0 +
            swapXY (splitFirstEquiv 1 (t, y)) 0 = _
          simp [swapXY]
        have heq_1 : ((T i).localCoord.symm (t, y)) 1 = 1 / 2 + t := by
          rw [Tube.localCoord_symm_apply]
          change !₂[(rhX' (i + 1) + rhX (i + 2)) / 2, 1 / 2] 1 +
            swapXY (splitFirstEquiv 1 (t, y)) 1 = _
          simp [swapXY]
        rw [heq_0, heq_1]
        have hm := hmid i
        have ht_icc : 0 ≤ t ∧ t ≤ 1 / 4 := by simpa [T] using ht
        constructor
        · rintro ⟨hx1, hx2, _, _⟩
          exact abs_lt.mpr ⟨by dsimp [T]; linarith, by dsimp [T]; linarith⟩
        · intro hy
          rw [abs_lt] at hy
          exact ⟨by dsimp [T] at hy; linarith, by dsimp [T] at hy; linarith,
            by linarith, by linarith⟩
      rw [hslice_eq, Measure.addHaar_ball volume 0 (T i).hr.le]
      have hvol1 : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball 0 1) =
          ENNReal.ofReal (unitBallVol 1) := by
        rw [unitBallVol_def, measureReal_def,
          ENNReal.ofReal_toReal (isBounded_ball.measure_lt_top).ne]
      rw [hvol1, finrank_euclideanSpace_fin, ← ENNReal.ofReal_mul (by positivity), one_mul]
      simp [mul_comm]
  have hdisj : Pairwise fun i j ↦ Disjoint (ΩT i) (ΩT j) := by
    have hdisj_lt : ∀ {a b : ℕ}, a < b → Disjoint (ΩT a) (ΩT b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro z hza hzb
      have hle : rhX (a + 2) ≤ rhX' (b + 1) :=
        (rhX_strictMono.monotone (by omega : a + 2 ≤ b + 1)).trans (rhX_lt_rhX' (by omega)).le
      linarith [hza.2.1, hzb.1]
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hlt).symm
  have hdiv : ¬ Summable fun i ↦ (1 : ℝ) * (T i).r ^ (1 + 1) * ((T i).l / (T i).r) ^ (s + 1) := by
    intro hsum
    have hlim := hsum.tendsto_atTop_zero
    have hlb : ∀ i : ℕ, (1 / 4 : ℝ) ^ (s + 1) ≤
        (1 : ℝ) * (T i).r ^ (1 + 1) * ((T i).l / (T i).r) ^ (s + 1) := fun i ↦ by
      have hr : 0 < (T i).r := (T i).hr
      have hr_le : (T i).r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hl_eq : (T i).l = 1 / 4 := rfl
      rw [one_mul, hl_eq, Real.div_rpow (by norm_num) hr.le (s + 1)]
      have hpow_eq : (T i).r ^ (1 + 1) * ((1 / 4 : ℝ) ^ (s + 1) / (T i).r ^ (s + 1)) =
          (1 / 4 : ℝ) ^ (s + 1) * (T i).r ^ (1 - s) := by
        rw [Real.rpow_sub hr 1 s, Real.rpow_one, Real.rpow_add hr s 1, Real.rpow_one, pow_two]
        have hrs : (T i).r ^ s ≠ 0 := (Real.rpow_pos_of_pos hr s).ne'
        have hr0 : (T i).r ≠ 0 := hr.ne'
        field_simp
      rw [hpow_eq]
      have hr_ge : 1 ≤ (T i).r ^ (1 - s) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr_le (by linarith)
      exact le_mul_of_one_le_right (by positivity) hr_ge
    have hc : (1 / 4 : ℝ) ^ (s + 1) ≤ 0 := ge_of_tendsto hlim (.of_forall hlb)
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (s + 1) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  exact not_isLsAveraging_of_essentialTubes (by omega) isOpen_roomsAndHalls
    isConnected_roomsAndHalls isBounded_roomsAndHalls roomsAndHalls_compl_nonempty hs
    T ΩT (fun _ ↦ 1) hEss hdisj hdiv

end RoomsAndHalls

end Papers.arxiv_2207_08039

end
