module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.Centers
public import Papers.arxiv_2209_05520.KarpPatching
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Cell Polar Voronoi Karp Patching (`lem:W` geometric bridge)

Proves `polarGrid_karp_patching_sum`: for any `PolarGrid`, any finite list of depot-based tours,
and per-cell terminal subsets `Q idx` inside the Voronoi trapezoids `G.inTrapezoid Dmin Dmax idx`,
the sum of optimal intra-cell TSP tour costs is at most
`(∑ t ∈ tours, tourCostPoints G.depot t) + (3 / 2) * ∑ idx, G.trapPerim Dmin Dmax idx`.

The proof clips tours against the pairwise disjoint open interiors of the 4-sided Voronoi
trapezoids, handles boundary points at zero cost, and invokes `karp_patching_of_boundary_param`
per cell.
-/

public section

namespace Papers.arxiv_2209_05520

namespace PolarGrid

/-! ### Open Voronoi Trapezoids and Pairwise Disjointness -/

/-- Open interior of the 4-sided Voronoi trapezoid `G.inTrapezoid Dmin Dmax idx`. -/
def inTrapezoidOpen (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) (p : Plane) :
    Prop :=
  G.xLo Dmin idx < G.xCoord idx.2 p ∧
  G.xCoord idx.2 p < G.xHi Dmax idx ∧
  -G.xCoord idx.2 p * Real.tan (G.angMinus idx.2 / 2) < G.yCoord idx.2 p ∧
  G.yCoord idx.2 p < G.xCoord idx.2 p * Real.tan (G.angPlus idx.2 / 2)

theorem inTrapezoidOpen_iff (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    (p : Plane) :
    G.inTrapezoidOpen Dmin Dmax idx p ↔
      G.xLo Dmin idx < G.xCoord idx.2 p ∧
      G.xCoord idx.2 p < G.xHi Dmax idx ∧
      -G.xCoord idx.2 p * Real.tan (G.angMinus idx.2 / 2) < G.yCoord idx.2 p ∧
      G.yCoord idx.2 p < G.xCoord idx.2 p * Real.tan (G.angPlus idx.2 / 2) := by
  unfold inTrapezoidOpen; rfl

theorem xLo_pos (G : PolarGrid) {Dmin : ℝ} (hDmin : 0 < Dmin) (idx : Fin G.N1 × Fin G.N2) :
    0 < G.xLo Dmin idx := by
  rw [G.xLo_eq]
  split_ifs with hi
  · linarith [G.rad_pos ⟨idx.1.1 - 1, by omega⟩, G.rad_pos idx.1]
  · have hmax_lt : max (G.angPlus idx.2) (G.angMinus idx.2) / 2 < Real.pi / 2 := by
      have := max_lt (G.angPlus_lt_pi idx.2) (G.angMinus_lt_pi idx.2); linarith
    have hmax_pos : 0 < max (G.angPlus idx.2) (G.angMinus idx.2) / 2 := by
      have h1 := G.angPlus_pos idx.2
      have h2 := le_max_left (G.angPlus idx.2) (G.angMinus idx.2)
      linarith
    exact mul_pos hDmin (Real.cos_pos_of_mem_Ioo ⟨by linarith, hmax_lt⟩)

theorem depot_not_inTrapezoidOpen (G : PolarGrid) (Dmin Dmax : ℝ)
    (idx : Fin G.N1 × Fin G.N2) : ¬ G.inTrapezoidOpen Dmin Dmax idx G.depot := by
  intro h
  rw [G.inTrapezoidOpen_iff, G.xCoord_depot] at h
  linarith [h.2.2.1, h.2.2.2]

private noncomputable def wedgeLo (G : PolarGrid) (j : Fin G.N2) : ℝ :=
  G.ang j - G.angMinus j / 2

private noncomputable def wedgeHi (G : PolarGrid) (j : Fin G.N2) : ℝ :=
  G.ang j + G.angPlus j / 2

private theorem wedgeHi_eq_wedgeLo_succ (G : PolarGrid) (j : Fin G.N2) (h : j.1 + 1 < G.N2) :
    G.wedgeHi j = G.wedgeLo ⟨j.1 + 1, h⟩ := by
  unfold wedgeHi wedgeLo
  rw [G.angPlus_eq, G.angMinus_eq]
  have hpos : 0 < j.1 + 1 := by omega
  simp only [h, hpos, ↓reduceDIte]
  have hfin : (⟨j.1 + 1 - 1, by omega⟩ : Fin G.N2) = j := Fin.ext (by simp)
  rw [hfin]; ring

private theorem wedgeLo_lt_wedgeHi (G : PolarGrid) (j : Fin G.N2) :
    G.wedgeLo j < G.wedgeHi j := by
  unfold wedgeLo wedgeHi
  linarith [G.angPlus_pos j, G.angMinus_pos j]

private theorem wedgeHi_le_wedgeLo_of_lt (G : PolarGrid) {j₁ j₂ : Fin G.N2} (hlt : j₁ < j₂) :
    G.wedgeHi j₁ ≤ G.wedgeLo j₂ := by
  have hstep : ∀ d : ℕ, ∀ (a : Fin G.N2) (ha : a.1 + d + 1 < G.N2),
      G.wedgeHi a ≤ G.wedgeLo ⟨a.1 + d + 1, ha⟩ := by
    intro d
    induction d with
    | zero =>
      intro a ha
      exact le_of_eq (G.wedgeHi_eq_wedgeLo_succ a ha)
    | succ d ih =>
      intro a ha
      have ha1 : a.1 + d + 1 < G.N2 := by omega
      have h1 := ih a ha1
      have h2 := (G.wedgeLo_lt_wedgeHi ⟨a.1 + d + 1, ha1⟩).le
      have h3 := G.wedgeHi_eq_wedgeLo_succ ⟨a.1 + d + 1, ha1⟩ (by dsimp; omega)
      have hfin : (⟨a.1 + d + 1 + 1, by omega⟩ : Fin G.N2) = ⟨a.1 + (d + 1) + 1, ha⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at h3
      linarith
  have hd : j₁.1 + (j₂.1 - j₁.1 - 1) + 1 = j₂.1 := by
    have : j₁.1 < j₂.1 := hlt; omega
  have h := hstep (j₂.1 - j₁.1 - 1) j₁ (by omega)
  have hfin : (⟨j₁.1 + (j₂.1 - j₁.1 - 1) + 1, by omega⟩ : Fin G.N2) = j₂ := Fin.ext hd
  rwa [hfin] at h

private theorem wedgeHi_last_eq (G : PolarGrid) :
    G.wedgeHi ⟨G.N2 - 1, by have := G.hN2; omega⟩ =
      G.wedgeLo ⟨0, by have := G.hN2; omega⟩ + 2 * Real.pi := by
  have hN2 := G.hN2
  unfold wedgeHi wedgeLo
  rw [G.angPlus_eq, G.angMinus_eq]
  have h1 : ¬ (G.N2 - 1 + 1 < G.N2) := by omega
  have h2 : ¬ (0 < (0 : ℕ)) := by omega
  simp only [h1, h2, ↓reduceDIte]
  ring

private theorem wedgeLo_zero_le (G : PolarGrid) (j : Fin G.N2) :
    G.wedgeLo ⟨0, by have := G.hN2; omega⟩ ≤ G.wedgeLo j := by
  by_cases hj : j.1 = 0
  · have : j = ⟨0, by have := G.hN2; omega⟩ := Fin.ext hj
    rw [this]
  · have hlt : (⟨0, by have := G.hN2; omega⟩ : Fin G.N2) < j := by
      simp [Fin.lt_def]; omega
    exact le_trans (G.wedgeLo_lt_wedgeHi _).le (G.wedgeHi_le_wedgeLo_of_lt hlt)

private theorem wedgeHi_le_last (G : PolarGrid) (j : Fin G.N2) :
    G.wedgeHi j ≤ G.wedgeHi ⟨G.N2 - 1, by have := G.hN2; omega⟩ := by
  by_cases hj : j.1 = G.N2 - 1
  · have : j = ⟨G.N2 - 1, by have := G.hN2; omega⟩ := Fin.ext hj
    rw [this]
  · have hlt : j < ⟨G.N2 - 1, by have := G.hN2; omega⟩ := by
      simp [Fin.lt_def]; have := j.2; omega
    exact le_trans (G.wedgeHi_le_wedgeLo_of_lt hlt) (G.wedgeLo_lt_wedgeHi _).le

private theorem wedge_angle_mem (G : PolarGrid) (j : Fin G.N2) {r θ : ℝ}
    (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * Real.pi)
    (hx : 0 < G.xCoord j (polarPoint G.depot r θ))
    (hlo : -G.xCoord j (polarPoint G.depot r θ) * Real.tan (G.angMinus j / 2) <
      G.yCoord j (polarPoint G.depot r θ))
    (hhi : G.yCoord j (polarPoint G.depot r θ) <
      G.xCoord j (polarPoint G.depot r θ) * Real.tan (G.angPlus j / 2)) :
    ∃ k : ℤ, G.wedgeLo j < θ + 2 * Real.pi * (k : ℝ) ∧
      θ + 2 * Real.pi * (k : ℝ) < G.wedgeHi j := by
  rw [G.xCoord_polarPoint] at hx hlo hhi
  rw [G.yCoord_polarPoint] at hlo hhi
  have hcos_pos : 0 < Real.cos (θ - G.ang j) := by nlinarith
  set δ := θ - G.ang j
  have hδ_lo : -(2 * Real.pi) < δ := by linarith [G.ang_lt_two_pi j]
  have hδ_hi : δ < 2 * Real.pi := by linarith [G.ang_nonneg j]
  -- Shift `δ` by `2π * k` into `(-π, π]`.
  let k : ℤ := if Real.pi < δ then -1 else if δ ≤ -Real.pi then 1 else 0
  set δ' := δ + 2 * Real.pi * (k : ℝ)
  have hδ'_lo : -Real.pi < δ' := by
    dsimp only [δ', k]; split_ifs with h1 h2 <;> push_cast <;> linarith
  have hδ'_hi : δ' ≤ Real.pi := by
    dsimp only [δ', k]; split_ifs with h1 h2 <;> push_cast <;> linarith
  have hcos_eq : Real.cos δ' = Real.cos δ := by
    dsimp only [δ', k]; split_ifs <;> push_cast
    · simpa [sub_eq_add_neg, mul_neg, mul_one] using Real.cos_sub_two_pi δ
    · simp [mul_one]
    · simp
  have hsin_eq : Real.sin δ' = Real.sin δ := by
    dsimp only [δ', k]; split_ifs <;> push_cast
    · simpa [sub_eq_add_neg, mul_neg, mul_one] using Real.sin_sub_two_pi δ
    · simp [mul_one]
    · simp
  have hcos'_pos : 0 < Real.cos δ' := hcos_eq.symm ▸ hcos_pos
  have hδ'_lt_pi2 : δ' < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hle0 : Real.cos δ' ≤ 0 := by
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
      exact this
    linarith
  have hδ'_gt_neg_pi2 : -(Real.pi / 2) < δ' := by
    by_contra hle; push Not at hle
    have hle0 : Real.cos δ' ≤ 0 := by
      have h1 : Real.cos (-δ') ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
      rwa [Real.cos_neg] at h1
    linarith
  have htan_lt : Real.tan δ' < Real.tan (G.angPlus j / 2) := by
    rw [Real.tan_eq_sin_div_cos δ', div_lt_iff₀ hcos'_pos, hsin_eq, hcos_eq]
    have hmul : r * Real.sin δ < r * (Real.tan (G.angPlus j / 2) * Real.cos δ) := by
      nlinarith
    exact lt_of_mul_lt_mul_left hmul hr.le
  have htan_gt : Real.tan (-(G.angMinus j / 2)) < Real.tan δ' := by
    rw [Real.tan_neg, Real.tan_eq_sin_div_cos δ', lt_div_iff₀ hcos'_pos, hsin_eq, hcos_eq]
    have hmul : r * (-Real.tan (G.angMinus j / 2) * Real.cos δ) < r * Real.sin δ := by
      nlinarith
    exact lt_of_mul_lt_mul_left hmul hr.le
  have hαp_mem : G.angPlus j / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [G.angPlus_pos j, Real.pi_pos], by linarith [G.angPlus_lt_pi j]⟩
  have hαm_mem : -(G.angMinus j / 2) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [G.angMinus_lt_pi j], by linarith [G.angMinus_pos j, Real.pi_pos]⟩
  have hδ'_mem : δ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hδ'_gt_neg_pi2, hδ'_lt_pi2⟩
  have hlt1 : δ' < G.angPlus j / 2 := by
    by_contra hge; push Not at hge
    have := Real.strictMonoOn_tan.monotoneOn hαp_mem hδ'_mem hge
    linarith
  have hgt1 : -(G.angMinus j / 2) < δ' := by
    by_contra hle; push Not at hle
    have := Real.strictMonoOn_tan.monotoneOn hδ'_mem hαm_mem hle
    linarith
  refine ⟨k, ?_, ?_⟩
  · unfold wedgeLo; dsimp only [δ', δ] at hgt1; linarith
  · unfold wedgeHi; dsimp only [δ', δ] at hlt1; linarith

/-- Distinct Voronoi trapezoids have **pairwise disjoint** open interiors. -/
theorem inTrapezoidOpen_disjoint (G : PolarGrid) {Dmin Dmax : ℝ} (hDmin : 0 < Dmin)
    {idx₁ idx₂ : Fin G.N1 × Fin G.N2} {p : Plane}
    (h1 : G.inTrapezoidOpen Dmin Dmax idx₁ p)
    (h2 : G.inTrapezoidOpen Dmin Dmax idx₂ p) : idx₁ = idx₂ := by
  rw [G.inTrapezoidOpen_iff] at h1 h2
  have hx1_pos : 0 < G.xCoord idx₁.2 p := lt_trans (G.xLo_pos hDmin idx₁) h1.1
  have hx2_pos : 0 < G.xCoord idx₂.2 p := lt_trans (G.xLo_pos hDmin idx₂) h2.1
  have hp_ne : p ≠ G.depot := by
    intro heq; rw [heq, G.xCoord_depot] at hx1_pos; linarith
  obtain ⟨θ, hθ0, hθ2, hp_eq⟩ := exists_polar_coords G.depot p
  have hr_pos : 0 < dist p G.depot := dist_pos.mpr hp_ne
  have hj_eq : idx₁.2 = idx₂.2 := by
    rw [hp_eq] at hx1_pos hx2_pos h1 h2
    obtain ⟨k₁, hk1_lo, hk1_hi⟩ := G.wedge_angle_mem idx₁.2 hr_pos hθ0 hθ2 hx1_pos h1.2.2.1 h1.2.2.2
    obtain ⟨k₂, hk2_lo, hk2_hi⟩ := G.wedge_angle_mem idx₂.2 hr_pos hθ0 hθ2 hx2_pos h2.2.2.1 h2.2.2.2
    have hL0_1 := G.wedgeLo_zero_le idx₁.2
    have hL0_2 := G.wedgeLo_zero_le idx₂.2
    have hR1_le := (G.wedgeHi_le_last idx₁.2).trans (le_of_eq G.wedgeHi_last_eq)
    have hR2_le := (G.wedgeHi_le_last idx₂.2).trans (le_of_eq G.wedgeHi_last_eq)
    have hdiff_hi : 2 * Real.pi * ((k₁ - k₂ : ℤ) : ℝ) < 2 * Real.pi := by
      push_cast; linarith
    have hdiff_lo : -(2 * Real.pi) < 2 * Real.pi * ((k₁ - k₂ : ℤ) : ℝ) := by
      push_cast; linarith
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hk_lt : ((k₁ - k₂ : ℤ) : ℝ) < 1 := by nlinarith
    have hk_gt : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by nlinarith
    have hk_lt_int : k₁ - k₂ < 1 := by exact_mod_cast hk_lt
    have hk_gt_int : -1 < k₁ - k₂ := by exact_mod_cast hk_gt
    have hk_eq : k₁ = k₂ := by omega
    subst hk_eq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := G.wedgeHi_le_wedgeLo_of_lt hlt; linarith
    · have := G.wedgeHi_le_wedgeLo_of_lt hgt; linarith
  have hi_eq : idx₁.1 = idx₂.1 := by
    rw [← hj_eq] at h2
    by_contra hne
    have hcontra : ∀ (a b : Fin G.N1), a < b → G.xHi Dmax (a, idx₁.2) ≤ G.xLo Dmin (b, idx₁.2) := by
      intro a b hab
      have ha1 : a.1 + 1 < G.N1 := by have := b.2; have : a.1 < b.1 := hab; omega
      have hb0 : 0 < b.1 := by have : a.1 < b.1 := hab; omega
      have hxh : G.xHi Dmax (a, idx₁.2) ≤ (G.rad a + G.rad ⟨a.1 + 1, ha1⟩) / 2 := by
        rw [G.xHi_eq]; simp only [ha1, ↓reduceDIte]; exact min_le_right _ _
      have hxl : G.xLo Dmin (b, idx₁.2) = (G.rad ⟨b.1 - 1, by omega⟩ + G.rad b) / 2 := by
        rw [G.xLo_eq]; simp only [hb0, ↓reduceDIte]
      have hle1 : G.rad a ≤ G.rad ⟨b.1 - 1, by omega⟩ :=
        G.rad_strictMono.monotone (by simp [Fin.le_def]; have : a.1 < b.1 := hab; omega)
      have hle2 : G.rad ⟨a.1 + 1, ha1⟩ ≤ G.rad b :=
        G.rad_strictMono.monotone (by simp [Fin.le_def]; have : a.1 < b.1 := hab; omega)
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hcontra idx₁.1 idx₂.1 hlt
      have h1' : G.xCoord idx₁.2 p < G.xHi Dmax (idx₁.1, idx₁.2) := h1.2.1
      have h2' : G.xLo Dmin (idx₂.1, idx₁.2) < G.xCoord idx₁.2 p := by
        simpa [hj_eq] using h2.1
      linarith
    · have h := hcontra idx₂.1 idx₁.1 hgt
      have h2' : G.xCoord idx₁.2 p < G.xHi Dmax (idx₂.1, idx₁.2) := by
        simpa [hj_eq] using h2.2.1
      have h1' : G.xLo Dmin (idx₁.1, idx₁.2) < G.xCoord idx₁.2 p := h1.1
      linarith
  exact Prod.ext hi_eq hj_eq

/-! ### Boundary Points Lie on `trapBoundaryParam` -/

/-- Every point in `inTrapezoid \ inTrapezoidOpen` lies on `G.trapBoundaryParam Dmin Dmax idx`. -/
theorem mem_trapBoundaryParam_of_boundary (G : PolarGrid) {Dmin Dmax : ℝ} (hDmin : 0 < Dmin)
    (idx : Fin G.N1 × Fin G.N2) {p : Plane}
    (hin : G.inTrapezoid Dmin Dmax idx p) (hnot : ¬ G.inTrapezoidOpen Dmin Dmax idx p) :
    ∃ s ∈ Set.Icc (0 : ℝ) (G.trapPerim Dmin Dmax idx),
      G.trapBoundaryParam Dmin Dmax idx s = p := by
  rw [G.inTrapezoid_iff] at hin
  rw [G.inTrapezoidOpen_iff] at hnot
  set xl := G.xLo Dmin idx
  set xh := G.xHi Dmax idx
  set tm := Real.tan (G.angMinus idx.2 / 2)
  set tp := Real.tan (G.angPlus idx.2 / 2)
  set x := G.xCoord idx.2 p
  set y := G.yCoord idx.2 p
  have hxl_pos : 0 < xl := G.xLo_pos hDmin idx
  have hle : xl ≤ xh := le_trans hin.1 hin.2.1
  have hxh_pos : 0 < xh := lt_of_lt_of_le hxl_pos hle
  have htp_pos : 0 < tp := by
    have h1 : 0 < G.angPlus idx.2 / 2 := by have := G.angPlus_pos idx.2; linarith
    have h2 : G.angPlus idx.2 / 2 < Real.pi / 2 := by have := G.angPlus_lt_pi idx.2; linarith
    exact Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2
  have htm_pos : 0 < tm := by
    have h1 : 0 < G.angMinus idx.2 / 2 := by have := G.angMinus_pos idx.2; linarith
    have h2 : G.angMinus idx.2 / 2 < Real.pi / 2 := by have := G.angMinus_lt_pi idx.2; linarith
    exact Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2
  set A := G.fromLocal idx.2 xl (-xl * tm)
  set B := G.fromLocal idx.2 xh (-xh * tm)
  set C := G.fromLocal idx.2 xh (xh * tp)
  set D := G.fromLocal idx.2 xl (xl * tp)
  have hcorners : G.trapCorners Dmin Dmax idx = (A, B, C, D) := by
    have hle' : G.xLo Dmin idx ≤ G.xHi Dmax idx := hle
    rw [G.trapCorners_eq]; simp only [hle', ↓reduceIte]; rfl
  rw [G.trapPerim_eq, G.trapBoundaryParam_eq, hcorners]
  dsimp only
  apply mem_poly4Param_edges A B C D p
  have hbd : x = xl ∨ x = xh ∨ y = -x * tm ∨ y = x * tp := by
    by_contra hall; push Not at hall
    exact hnot ⟨lt_of_le_of_ne hin.1 (Ne.symm hall.1), lt_of_le_of_ne hin.2.1 hall.2.1,
      lt_of_le_of_ne hin.2.2.1 (Ne.symm hall.2.2.1), lt_of_le_of_ne hin.2.2.2 hall.2.2.2⟩
  have hp_loc : G.fromLocal idx.2 x y = p := G.fromLocal_xCoord_yCoord idx.2 p
  rcases hbd with hxeq | hxeq | hyeq | hyeq
  · -- Edge D → A (`x = xl`)
    right; right; right
    set den := xl * (tp + tm)
    have hden : 0 < den := mul_pos hxl_pos (by linarith)
    refine ⟨(xl * tp - y) / den, ⟨div_nonneg (by rw [← hxeq]; linarith [hin.2.2.2]) hden.le,
      (div_le_one hden).mpr (by dsimp only [den]; rw [← hxeq]; linarith [hin.2.2.1])⟩, ?_⟩
    rw [G.fromLocal_convex, ← hp_loc]
    congr 1
    · rw [hxeq]; ring
    · dsimp only [den]; field_simp [hden.ne']; ring
  · -- Edge B → C (`x = xh`)
    right; left
    set den := xh * (tp + tm)
    have hden : 0 < den := mul_pos hxh_pos (by linarith)
    refine ⟨(y + xh * tm) / den, ⟨div_nonneg (by rw [← hxeq]; linarith [hin.2.2.1]) hden.le,
      (div_le_one hden).mpr (by dsimp only [den]; rw [← hxeq]; linarith [hin.2.2.2])⟩, ?_⟩
    rw [G.fromLocal_convex, ← hp_loc]
    congr 1
    · rw [hxeq]; ring
    · dsimp only [den]; field_simp [hden.ne']; ring
  · -- Edge A → B (`y = -x * tm`)
    left
    by_cases hlen : xl = xh
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [G.fromLocal_convex, ← hp_loc]
      have hx_eq : x = xl := le_antisymm (hlen ▸ hin.2.1) hin.1
      congr 1 <;> [ (rw [hx_eq]; ring); (rw [hyeq, hx_eq]; ring) ]
    · have hden : 0 < xh - xl := lt_of_le_of_ne (by linarith) (by intro h; exact hlen (by linarith))
      refine ⟨(x - xl) / (xh - xl), ⟨div_nonneg (by linarith [hin.1]) hden.le,
        (div_le_one hden).mpr (by linarith [hin.2.1])⟩, ?_⟩
      rw [G.fromLocal_convex, ← hp_loc]
      congr 1
      · field_simp [hden.ne']; ring
      · rw [hyeq]; field_simp [hden.ne']; ring
  · -- Edge C → D (`y = x * tp`)
    right; right; left
    by_cases hlen : xl = xh
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [G.fromLocal_convex, ← hp_loc]
      have hx_eq : x = xh := le_antisymm hin.2.1 (hlen ▸ hin.1)
      congr 1 <;> [ (rw [hx_eq]; ring); (rw [hyeq, hx_eq]; ring) ]
    · have hden : 0 < xh - xl := lt_of_le_of_ne (by linarith) (by intro h; exact hlen (by linarith))
      refine ⟨(xh - x) / (xh - xl), ⟨div_nonneg (by linarith [hin.2.1]) hden.le,
        (div_le_one hden).mpr (by linarith [hin.1])⟩, ?_⟩
      rw [G.fromLocal_convex, ← hp_loc]
      congr 1
      · field_simp [hden.ne']; ring
      · rw [hyeq]; field_simp [hden.ne']; ring

/-! ### Exact 4-Halfplane Segment Exit Clipping -/

/-- The 4 affine constraint functionals `f_m(p) ≤ 0` defining `G.inTrapezoid Dmin Dmax idx`. -/
private noncomputable def trapFunc (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    (m : Fin 4) (p : Plane) : ℝ :=
  match m with
  | ⟨0, _⟩ => G.xLo Dmin idx - G.xCoord idx.2 p
  | ⟨1, _⟩ => G.xCoord idx.2 p - G.xHi Dmax idx
  | ⟨2, _⟩ => -G.xCoord idx.2 p * Real.tan (G.angMinus idx.2 / 2) - G.yCoord idx.2 p
  | ⟨3, _⟩ => G.yCoord idx.2 p - G.xCoord idx.2 p * Real.tan (G.angPlus idx.2 / 2)

private theorem trapFunc_convex (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    (m : Fin 4) (u v : Plane) (t : ℝ) :
    G.trapFunc Dmin Dmax idx m ((1 - t) • u + t • v) =
      (1 - t) * G.trapFunc Dmin Dmax idx m u + t * G.trapFunc Dmin Dmax idx m v := by
  fin_cases m <;> dsimp [trapFunc] <;> rw [G.xCoord_convex] <;>
    (try rw [G.yCoord_convex]) <;> ring

private theorem inTrapezoid_iff_trapFunc (G : PolarGrid) (Dmin Dmax : ℝ)
    (idx : Fin G.N1 × Fin G.N2) (p : Plane) :
    G.inTrapezoid Dmin Dmax idx p ↔ ∀ m : Fin 4, G.trapFunc Dmin Dmax idx m p ≤ 0 := by
  rw [G.inTrapezoid_iff]
  constructor
  · intro h m; fin_cases m <;> dsimp [trapFunc] <;> linarith
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    dsimp [trapFunc] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem inTrapezoidOpen_iff_trapFunc (G : PolarGrid) (Dmin Dmax : ℝ)
    (idx : Fin G.N1 × Fin G.N2) (p : Plane) :
    G.inTrapezoidOpen Dmin Dmax idx p ↔ ∀ m : Fin 4, G.trapFunc Dmin Dmax idx m p < 0 := by
  rw [G.inTrapezoidOpen_iff]
  constructor
  · intro h m; fin_cases m <;> dsimp [trapFunc] <;> linarith
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    dsimp [trapFunc] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def hitParam (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    (u v : Plane) (m : Fin 4) : ℝ :=
  if 0 ≤ G.trapFunc Dmin Dmax idx m v then
    (-G.trapFunc Dmin Dmax idx m u) /
      (G.trapFunc Dmin Dmax idx m v - G.trapFunc Dmin Dmax idx m u)
  else 1

/-- Exact exit parameter `t ∈ (0, 1]` where the segment `(1 - t) • u + t • v` from `u ∈ int(T)`
to `v ∉ int(T)` first hits `∂T`. -/
private noncomputable def exitParam (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    (u v : Plane) : ℝ :=
  min (min (G.hitParam Dmin Dmax idx u v 0) (G.hitParam Dmin Dmax idx u v 1))
      (min (G.hitParam Dmin Dmax idx u v 2) (G.hitParam Dmin Dmax idx u v 3))

private noncomputable def exitPoint (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    (u v : Plane) : Plane :=
  (1 - G.exitParam Dmin Dmax idx u v) • u + G.exitParam Dmin Dmax idx u v • v

private theorem hitParam_pos_le_one (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    {u v : Plane} (hu : G.inTrapezoidOpen Dmin Dmax idx u) (m : Fin 4) :
    0 < G.hitParam Dmin Dmax idx u v m ∧ G.hitParam Dmin Dmax idx u v m ≤ 1 := by
  have hfu : G.trapFunc Dmin Dmax idx m u < 0 :=
    (G.inTrapezoidOpen_iff_trapFunc Dmin Dmax idx u).mp hu m
  unfold hitParam
  split_ifs with hfv
  · have hden : 0 < G.trapFunc Dmin Dmax idx m v - G.trapFunc Dmin Dmax idx m u := by linarith
    exact ⟨div_pos (by linarith) hden, (div_le_one hden).mpr (by linarith)⟩
  · exact ⟨zero_lt_one, le_rfl⟩

private theorem exitParam_pos_le_one (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    {u v : Plane} (hu : G.inTrapezoidOpen Dmin Dmax idx u) :
    0 < G.exitParam Dmin Dmax idx u v ∧ G.exitParam Dmin Dmax idx u v ≤ 1 := by
  unfold exitParam
  have h0 := G.hitParam_pos_le_one Dmin Dmax idx (v := v) hu 0
  have h1 := G.hitParam_pos_le_one Dmin Dmax idx (v := v) hu 1
  have h2 := G.hitParam_pos_le_one Dmin Dmax idx (v := v) hu 2
  have h3 := G.hitParam_pos_le_one Dmin Dmax idx (v := v) hu 3
  exact ⟨lt_min (lt_min h0.1 h1.1) (lt_min h2.1 h3.1),
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) h0.2)⟩

private theorem exitParam_le_hitParam (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    (u v : Plane) (m : Fin 4) :
    G.exitParam Dmin Dmax idx u v ≤ G.hitParam Dmin Dmax idx u v m := by
  unfold exitParam
  fin_cases m
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

private theorem seg_inTrapezoidOpen_of_lt_exitParam (G : PolarGrid) (Dmin Dmax : ℝ)
    (idx : Fin G.N1 × Fin G.N2) {u v : Plane} (hu : G.inTrapezoidOpen Dmin Dmax idx u)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < G.exitParam Dmin Dmax idx u v) :
    G.inTrapezoidOpen Dmin Dmax idx ((1 - t) • u + t • v) := by
  rw [G.inTrapezoidOpen_iff_trapFunc]
  intro m
  rw [G.trapFunc_convex]
  have hfu : G.trapFunc Dmin Dmax idx m u < 0 :=
    (G.inTrapezoidOpen_iff_trapFunc Dmin Dmax idx u).mp hu m
  have htm : t < G.hitParam Dmin Dmax idx u v m :=
    lt_of_lt_of_le ht1 (G.exitParam_le_hitParam Dmin Dmax idx u v m)
  unfold hitParam at htm
  split_ifs at htm with hfv
  · have hden : 0 < G.trapFunc Dmin Dmax idx m v - G.trapFunc Dmin Dmax idx m u := by linarith
    have hmul : t * (G.trapFunc Dmin Dmax idx m v - G.trapFunc Dmin Dmax idx m u) <
        -G.trapFunc Dmin Dmax idx m u := (lt_div_iff₀ hden).mp htm
    linarith
  · push Not at hfv
    nlinarith

private theorem exitPoint_boundary (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    {u v : Plane} (hu : G.inTrapezoidOpen Dmin Dmax idx u)
    (hv : ¬ G.inTrapezoidOpen Dmin Dmax idx v) :
    G.inTrapezoid Dmin Dmax idx (G.exitPoint Dmin Dmax idx u v) ∧
      ¬ G.inTrapezoidOpen Dmin Dmax idx (G.exitPoint Dmin Dmax idx u v) := by
  set t := G.exitParam Dmin Dmax idx u v
  have ht := G.exitParam_pos_le_one Dmin Dmax idx (v := v) hu
  constructor
  · rw [G.inTrapezoid_iff_trapFunc]
    intro m
    dsimp only [exitPoint]
    rw [G.trapFunc_convex]
    have hfu : G.trapFunc Dmin Dmax idx m u < 0 :=
      (G.inTrapezoidOpen_iff_trapFunc Dmin Dmax idx u).mp hu m
    have htm : t ≤ G.hitParam Dmin Dmax idx u v m := G.exitParam_le_hitParam Dmin Dmax idx u v m
    unfold hitParam at htm
    split_ifs at htm with hfv
    · have hden : 0 < G.trapFunc Dmin Dmax idx m v - G.trapFunc Dmin Dmax idx m u := by linarith
      have hmul : t * (G.trapFunc Dmin Dmax idx m v - G.trapFunc Dmin Dmax idx m u) ≤
          -G.trapFunc Dmin Dmax idx m u := (le_div_iff₀ hden).mp htm
      linarith
    · push Not at hfv; nlinarith
  · intro hopen
    rw [G.inTrapezoidOpen_iff_trapFunc] at hv hopen
    push Not at hv
    obtain ⟨m₀, hm₀⟩ := hv
    have hfu₀ : G.trapFunc Dmin Dmax idx m₀ u < 0 :=
      (G.inTrapezoidOpen_iff_trapFunc Dmin Dmax idx u).mp hu m₀
    -- Either `t = hitParam m` for some `m` with `0 ≤ f_m(v)` (so `f_m(exitPoint) = 0`), or
    -- `t = 1` (so `exitPoint = v`, contradicting `¬ open v`).
    have hex_min : ∃ m : Fin 4, t = G.hitParam Dmin Dmax idx u v m := by
      dsimp only [t, exitParam]
      rcases min_choice (min (G.hitParam Dmin Dmax idx u v 0) (G.hitParam Dmin Dmax idx u v 1))
          (min (G.hitParam Dmin Dmax idx u v 2) (G.hitParam Dmin Dmax idx u v 3)) with hL | hR
      · rw [hL]
        rcases min_choice (G.hitParam Dmin Dmax idx u v 0) (G.hitParam Dmin Dmax idx u v 1) with
          h0 | h1
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
      · rw [hR]
        rcases min_choice (G.hitParam Dmin Dmax idx u v 2) (G.hitParam Dmin Dmax idx u v 3) with
          h2 | h3
        · exact ⟨2, h2⟩
        · exact ⟨3, h3⟩
    obtain ⟨m, hm_eq⟩ := hex_min
    have hfm := hopen m
    dsimp only [exitPoint] at hfm
    rw [G.trapFunc_convex] at hfm
    unfold hitParam at hm_eq
    split_ifs at hm_eq with hfv
    · have hfu : G.trapFunc Dmin Dmax idx m u < 0 :=
        (G.inTrapezoidOpen_iff_trapFunc Dmin Dmax idx u).mp hu m
      have hden : 0 < G.trapFunc Dmin Dmax idx m v - G.trapFunc Dmin Dmax idx m u := by linarith
      have hzero :
          (1 - t) * G.trapFunc Dmin Dmax idx m u + t * G.trapFunc Dmin Dmax idx m v = 0 := by
        rw [hm_eq]; field_simp [hden.ne']; ring
      linarith
    · -- `t = 1`, so `exitPoint = v`, contradicting `0 ≤ f_{m₀}(v)`.
      have hm_eq' : G.exitParam Dmin Dmax idx u v = 1 := hm_eq
      have hfm₀ := hopen m₀
      dsimp only [exitPoint] at hfm₀
      rw [G.trapFunc_convex, hm_eq'] at hfm₀
      linarith

private theorem dist_u_exitPoint (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    {u v : Plane} (hu : G.inTrapezoidOpen Dmin Dmax idx u) :
    dist u (G.exitPoint Dmin Dmax idx u v) = G.exitParam Dmin Dmax idx u v * dist u v := by
  have ht := (G.exitParam_pos_le_one Dmin Dmax idx (v := v) hu).1.le
  dsimp only [exitPoint]
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : u - ((1 - G.exitParam Dmin Dmax idx u v) • u + G.exitParam Dmin Dmax idx u v • v) =
      G.exitParam Dmin Dmax idx u v • (u - v) := by
    ext k; fin_cases k <;> simp <;> ring
  rw [hsub, norm_smul, Real.norm_of_nonneg ht]

/-! ### Per-Edge Charge and Sum Bound Across All Cells -/

/-- Per-edge cost charged to cell `idx` when clipping segment `(u, v)` to `int(T(idx))`. -/
private noncomputable def edgeCharge (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    (u v : Plane) : ℝ := by
  classical
  exact if G.inTrapezoidOpen Dmin Dmax idx u then
    if G.inTrapezoidOpen Dmin Dmax idx v then dist u v
    else G.exitParam Dmin Dmax idx u v * dist u v
  else
    if G.inTrapezoidOpen Dmin Dmax idx v then G.exitParam Dmin Dmax idx v u * dist u v
    else 0

private theorem sum_edgeCharge_le (G : PolarGrid) {Dmin Dmax : ℝ} (hDmin : 0 < Dmin)
    (u v : Plane) :
    ∑ idx : Fin G.N1 × Fin G.N2, G.edgeCharge Dmin Dmax idx u v ≤ dist u v := by
  classical
  -- At most one `idx` has `u ∈ int(T(idx))` and at most one has `v ∈ int(T(idx))`.
  by_cases hu : ∃ idx₁, G.inTrapezoidOpen Dmin Dmax idx₁ u
  · obtain ⟨idx₁, h1⟩ := hu
    by_cases hv : ∃ idx₂, G.inTrapezoidOpen Dmin Dmax idx₂ v
    · obtain ⟨idx₂, h2⟩ := hv
      by_cases heq : idx₁ = idx₂
      · subst heq
        have hsum : ∑ idx : Fin G.N1 × Fin G.N2, G.edgeCharge Dmin Dmax idx u v =
            G.edgeCharge Dmin Dmax idx₁ u v := by
          refine Finset.sum_eq_single idx₁ ?_ (fun h => absurd (Finset.mem_univ _) h)
          intro idx _ hne
          have hu' : ¬ G.inTrapezoidOpen Dmin Dmax idx u := fun h =>
            hne (G.inTrapezoidOpen_disjoint hDmin h h1)
          have hv' : ¬ G.inTrapezoidOpen Dmin Dmax idx v := fun h =>
            hne (G.inTrapezoidOpen_disjoint hDmin h h2)
          unfold edgeCharge; simp only [hu', hv', ↓reduceIte]
        rw [hsum]; unfold edgeCharge; simp only [h1, h2, ↓reduceIte]; exact le_rfl
      · -- Two distinct open trapezoids: `t₁ + t₂ ≤ 1` since `(0, t₁)` and `(1 - t₂, 1)` are
        -- disjoint!
        have hsum : ∑ idx : Fin G.N1 × Fin G.N2, G.edgeCharge Dmin Dmax idx u v =
            G.edgeCharge Dmin Dmax idx₁ u v + G.edgeCharge Dmin Dmax idx₂ u v := by
          have hpair : ({idx₁, idx₂} : Finset (Fin G.N1 × Fin G.N2)) ⊆ Finset.univ :=
            Finset.subset_univ _
          rw [← Finset.sum_subset hpair]
          · exact Finset.sum_pair heq
          · intro idx _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hu' : ¬ G.inTrapezoidOpen Dmin Dmax idx u := fun h =>
              hnot.1 (G.inTrapezoidOpen_disjoint hDmin h h1)
            have hv' : ¬ G.inTrapezoidOpen Dmin Dmax idx v := fun h =>
              hnot.2 (G.inTrapezoidOpen_disjoint hDmin h h2)
            unfold edgeCharge; simp only [hu', hv', ↓reduceIte]
        rw [hsum]
        have h1v : ¬ G.inTrapezoidOpen Dmin Dmax idx₁ v := fun h =>
          heq (G.inTrapezoidOpen_disjoint hDmin h h2)
        have h2u : ¬ G.inTrapezoidOpen Dmin Dmax idx₂ u := fun h =>
          heq (G.inTrapezoidOpen_disjoint hDmin h1 h)
        unfold edgeCharge
        simp only [h1, h1v, h2u, h2, ↓reduceIte]
        set t₁ := G.exitParam Dmin Dmax idx₁ u v
        set t₂ := G.exitParam Dmin Dmax idx₂ v u
        have ht1 : 0 < t₁ ∧ t₁ ≤ 1 := G.exitParam_pos_le_one Dmin Dmax idx₁ (v := v) h1
        have ht2 : 0 < t₂ ∧ t₂ ≤ 1 := G.exitParam_pos_le_one Dmin Dmax idx₂ (v := u) h2
        have hsum_t : t₁ + t₂ ≤ 1 := by
          by_contra hgt; push Not at hgt
          -- Midpoint `s = (1 - t₂ + t₁) / 2` satisfies `0 ≤ s < t₁` and `0 ≤ 1 - s < t₂`!
          set s := (1 - t₂ + t₁) / 2
          have hs0 : 0 ≤ s := by dsimp only [s]; linarith
          have hs1 : s < t₁ := by dsimp only [s]; linarith
          have h1s0 : 0 ≤ 1 - s := by dsimp only [s]; linarith
          have h1s1 : 1 - s < t₂ := by dsimp only [s]; linarith
          have hp1 := G.seg_inTrapezoidOpen_of_lt_exitParam Dmin Dmax idx₁ h1 hs0 hs1
          have hp2 := G.seg_inTrapezoidOpen_of_lt_exitParam Dmin Dmax idx₂ h2 h1s0 h1s1
          have hpt_eq : (1 - (1 - s)) • v + (1 - s) • u = (1 - s) • u + s • v := by
            ext k; fin_cases k <;> simp <;> ring
          rw [hpt_eq] at hp2
          exact heq (G.inTrapezoidOpen_disjoint hDmin hp1 hp2)
        have hd : 0 ≤ dist u v := dist_nonneg
        nlinarith
    · push Not at hv
      have hsum : ∑ idx : Fin G.N1 × Fin G.N2, G.edgeCharge Dmin Dmax idx u v =
          G.edgeCharge Dmin Dmax idx₁ u v := by
        refine Finset.sum_eq_single idx₁ ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro idx _ hne
        have hu' : ¬ G.inTrapezoidOpen Dmin Dmax idx u := fun h =>
          hne (G.inTrapezoidOpen_disjoint hDmin h h1)
        unfold edgeCharge; simp only [hu', hv idx, ↓reduceIte]
      rw [hsum]; unfold edgeCharge; simp only [h1, hv idx₁, ↓reduceIte]
      have ht1 := (G.exitParam_pos_le_one Dmin Dmax idx₁ (v := v) h1).2
      have hd : 0 ≤ dist u v := dist_nonneg
      nlinarith
  · push Not at hu
    by_cases hv : ∃ idx₂, G.inTrapezoidOpen Dmin Dmax idx₂ v
    · obtain ⟨idx₂, h2⟩ := hv
      have hsum : ∑ idx : Fin G.N1 × Fin G.N2, G.edgeCharge Dmin Dmax idx u v =
          G.edgeCharge Dmin Dmax idx₂ u v := by
        refine Finset.sum_eq_single idx₂ ?_ (fun h => absurd (Finset.mem_univ _) h)
        intro idx _ hne
        have hv' : ¬ G.inTrapezoidOpen Dmin Dmax idx v := fun h =>
          hne (G.inTrapezoidOpen_disjoint hDmin h h2)
        unfold edgeCharge; simp only [hu idx, hv', ↓reduceIte]
      rw [hsum]; unfold edgeCharge; simp only [hu idx₂, h2, ↓reduceIte]
      have ht2 := (G.exitParam_pos_le_one Dmin Dmax idx₂ (v := u) h2).2
      have hd : 0 ≤ dist u v := dist_nonneg
      nlinarith
    · push Not at hv
      have hzero : ∑ idx : Fin G.N1 × Fin G.N2, G.edgeCharge Dmin Dmax idx u v = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        unfold edgeCharge; simp only [hu idx, hv idx, ↓reduceIte]
      rw [hzero]; exact dist_nonneg

/-! ### Maximal Open-Interior Runs Along a Walk -/

/-- Sum of an arbitrary edge weight function `f` along a walk `a → l → b`. -/
private noncomputable def edgeWalkCharge (f : Plane → Plane → ℝ) :
    Plane → List Plane → Plane → ℝ
  | a, [], b => f a b
  | a, x :: xs, b => f a x + edgeWalkCharge f x xs b

private theorem sum_edgeWalkCharge_le (G : PolarGrid) {Dmin Dmax : ℝ} (hDmin : 0 < Dmin)
    (a : Plane) (l : List Plane) (b : Plane) :
    ∑ idx : Fin G.N1 × Fin G.N2, edgeWalkCharge (G.edgeCharge Dmin Dmax idx) a l b ≤
      walkCostPoints a l b := by
  induction l generalizing a with
  | nil =>
    simp only [edgeWalkCharge, walkCostPoints_nil]
    exact G.sum_edgeCharge_le hDmin a b
  | cons x xs ih =>
    simp only [edgeWalkCharge, walkCostPoints_cons, Finset.sum_add_distrib]
    exact add_le_add (G.sum_edgeCharge_le hDmin a x) (ih x)

/-- Consume a maximal contiguous run of `P`-vertices starting at `cur` (which satisfies `P`).
Returns `(tail_in_P, last_in_P, first_outside_P, remaining_after_exit)`. -/
private noncomputable def takeRun (P : Plane → Prop) [DecidablePred P]
    (cur : Plane) : List Plane → Plane → List Plane × Plane × Plane × List Plane
  | [], b => ([], cur, b, [])
  | y :: ys, b =>
    if P y then
      let (rt, lastV, ex, rest) := takeRun P y ys b
      (y :: rt, lastV, ex, rest)
    else
      ([], cur, y, ys)

private theorem takeRun_spec (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    [DecidablePred (G.inTrapezoidOpen Dmin Dmax idx)]
    (cur : Plane) (xs : List Plane) (b : Plane)
    (hcur : G.inTrapezoidOpen Dmin Dmax idx cur)
    (hb : ¬ G.inTrapezoidOpen Dmin Dmax idx b) :
    let r := takeRun (G.inTrapezoidOpen Dmin Dmax idx) cur xs b
    G.inTrapezoidOpen Dmin Dmax idx r.2.1 ∧
    ¬ G.inTrapezoidOpen Dmin Dmax idx r.2.2.1 ∧
    r.2.2.2.length ≤ xs.length ∧
    (∀ v ∈ xs, G.inTrapezoidOpen Dmin Dmax idx v → v ∈ r.1 ∨ v ∈ r.2.2.2) ∧
    walkCostPoints cur r.1 (G.exitPoint Dmin Dmax idx r.2.1 r.2.2.1) +
        edgeWalkCharge (G.edgeCharge Dmin Dmax idx) r.2.2.1 r.2.2.2 b =
      edgeWalkCharge (G.edgeCharge Dmin Dmax idx) cur xs b := by
  induction xs generalizing cur with
  | nil =>
    dsimp [takeRun, edgeWalkCharge]
    refine ⟨hcur, hb, le_rfl, (fun _ h _ => nomatch h), ?_⟩
    rw [walkCostPoints_nil, G.dist_u_exitPoint Dmin Dmax idx hcur]
    unfold edgeCharge
    simp only [hcur, hb, ↓reduceIte, add_zero]
  | cons y ys ih =>
    dsimp [takeRun]
    split_ifs with hy
    · have hih := ih y hy
      rcases htr : takeRun (G.inTrapezoidOpen Dmin Dmax idx) y ys b with ⟨rt, lastV, ex, rest⟩
      rw [htr] at hih
      dsimp only at hih ⊢
      refine ⟨hih.1, hih.2.1, Nat.le_succ_of_le hih.2.2.1, ?_, ?_⟩
      · intro v hv hPv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Or.inl List.mem_cons_self
        · rcases hih.2.2.2.1 v hv' hPv with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
      · simp only [walkCostPoints_cons, edgeWalkCharge]
        have hch : G.edgeCharge Dmin Dmax idx cur y = dist cur y := by
          unfold edgeCharge; simp only [hcur, hy, ↓reduceIte]
        rw [hch, add_assoc, hih.2.2.2.2]
    · dsimp only
      refine ⟨hcur, hy, Nat.le_succ _, ?_, ?_⟩
      · intro v hv hPv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd hPv hy
        · exact Or.inr hv'
      · simp only [walkCostPoints_nil, edgeWalkCharge]
        rw [G.dist_u_exitPoint Dmin Dmax idx hcur]
        have hch : G.edgeCharge Dmin Dmax idx cur y =
            G.exitParam Dmin Dmax idx cur y * dist cur y := by
          unfold edgeCharge; simp only [hcur, hy, ↓reduceIte]
        rw [hch]

private theorem takeRun_rest_length_le (P : Plane → Prop) [DecidablePred P]
    (cur : Plane) (xs : List Plane) (b : Plane) :
    (takeRun P cur xs b).2.2.2.length ≤ xs.length := by
  induction xs generalizing cur with
  | nil => simp [takeRun]
  | cons y ys ih =>
    dsimp [takeRun]
    split_ifs
    · exact Nat.le_succ_of_le (ih y)
    · exact Nat.le_succ _

/-- Extract all maximal `int(T(idx))`-runs from walk `a → l → b` (with `a, b ∉ int(T)`).
Each run `(p_in, block, p_out)` has `p_in, p_out ∈ ∂T(idx)`. -/
private noncomputable def extractRuns (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    [DecidablePred (G.inTrapezoidOpen Dmin Dmax idx)]
    (a : Plane) (l : List Plane) (b : Plane) : List (Plane × List Plane × Plane) :=
  match l with
  | [] => []
  | x :: xs =>
    if G.inTrapezoidOpen Dmin Dmax idx x then
      let r := takeRun (G.inTrapezoidOpen Dmin Dmax idx) x xs b
      (G.exitPoint Dmin Dmax idx x a, x :: r.1, G.exitPoint Dmin Dmax idx r.2.1 r.2.2.1) ::
        extractRuns G Dmin Dmax idx r.2.2.1 r.2.2.2 b
    else
      extractRuns G Dmin Dmax idx x xs b
termination_by l.length
decreasing_by
  · have hle := takeRun_rest_length_le (G.inTrapezoidOpen Dmin Dmax idx) x xs b
    simp only [List.length_cons]
    omega
  · simp

private theorem extractRuns_spec (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2)
    [DecidablePred (G.inTrapezoidOpen Dmin Dmax idx)]
    (a : Plane) (l : List Plane) (b : Plane)
    (ha : ¬ G.inTrapezoidOpen Dmin Dmax idx a)
    (hb : ¬ G.inTrapezoidOpen Dmin Dmax idx b) :
    let runs := G.extractRuns Dmin Dmax idx a l b
    (∀ r ∈ runs,
      G.inTrapezoid Dmin Dmax idx r.1 ∧ ¬ G.inTrapezoidOpen Dmin Dmax idx r.1 ∧
      G.inTrapezoid Dmin Dmax idx r.2.2 ∧ ¬ G.inTrapezoidOpen Dmin Dmax idx r.2.2) ∧
    (∀ v ∈ l, G.inTrapezoidOpen Dmin Dmax idx v → ∃ r ∈ runs, v ∈ r.2.1) ∧
    (runs.map fun r => walkCostPoints r.1 r.2.1 r.2.2).sum =
      edgeWalkCharge (G.edgeCharge Dmin Dmax idx) a l b := by
  induction hn : l.length using Nat.strong_induction_on generalizing a l with
  | ind n ih =>
    cases l with
    | nil =>
      rw [extractRuns]
      refine ⟨(fun _ h => nomatch h), (fun _ h _ => nomatch h), ?_⟩
      simp only [List.map_nil, List.sum_nil, edgeWalkCharge]
      unfold edgeCharge; simp only [ha, hb, ↓reduceIte]
    | cons x xs =>
      rw [extractRuns]
      split_ifs with hx
      · have htr := G.takeRun_spec Dmin Dmax idx x xs b hx hb
        set r := takeRun (G.inTrapezoidOpen Dmin Dmax idx) x xs b
        have hlen_lt : r.2.2.2.length < n := by
          have := htr.2.2.1; simp only [List.length_cons] at hn; omega
        have hrec := ih r.2.2.2.length hlen_lt r.2.2.1 r.2.2.2 htr.2.1 rfl
        have hpin := G.exitPoint_boundary Dmin Dmax idx hx ha
        have hpout := G.exitPoint_boundary Dmin Dmax idx htr.1 htr.2.1
        refine ⟨?_, ?_, ?_⟩
        · intro run hrun
          rcases List.mem_cons.mp hrun with rfl | hrun'
          · exact ⟨hpin.1, hpin.2, hpout.1, hpout.2⟩
          · exact hrec.1 run hrun'
        · intro v hv hPv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨_, List.mem_cons_self, List.mem_cons_self⟩
          · rcases htr.2.2.2.1 v hv' hPv with h1 | h2
            · exact ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ h1⟩
            · obtain ⟨run, hrun, hvrun⟩ := hrec.2.1 v h2 hPv
              exact ⟨run, List.mem_cons_of_mem _ hrun, hvrun⟩
        · simp only [List.map_cons, List.sum_cons, walkCostPoints_cons, edgeWalkCharge]
          rw [hrec.2.2, add_assoc, htr.2.2.2.2]
          rw [dist_comm, G.dist_u_exitPoint Dmin Dmax idx hx, dist_comm x a]
          have hch : G.edgeCharge Dmin Dmax idx a x =
              G.exitParam Dmin Dmax idx x a * dist a x := by
            unfold edgeCharge; simp only [ha, hx, ↓reduceIte]
          rw [hch]
      · have hlen_lt : xs.length < n := by simp only [List.length_cons] at hn; omega
        have hrec := ih xs.length hlen_lt x xs hx rfl
        refine ⟨hrec.1, ?_, ?_⟩
        · intro v hv hPv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd hPv hx
          · exact hrec.2.1 v hv' hPv
        · simp only [edgeWalkCharge]
          rw [hrec.2.2]
          have hch : G.edgeCharge Dmin Dmax idx a x = 0 := by
            unfold edgeCharge; simp only [ha, hx, ↓reduceIte]
          rw [hch, zero_add]

private theorem walkCostPoints_depot_eq_tourCostPoints (O : Plane) (t : List Plane) :
    walkCostPoints O t O = tourCostPoints O t := by
  cases t with
  | nil => simp [walkCostPoints_nil, tourCostPoints_nil]
  | cons p ps => rw [tourCostPoints_cons]

/-! ### Main Multi-Cell Polar Voronoi Karp Patching Theorem -/

/-- **Multi-Cell Polar Voronoi Karp Patching Theorem** (geometric backbone of `lem:W`,
`main.tex:512`):
Given any `PolarGrid`, any finite list of depot-based tours `tours`, and per-cell nodup terminal
lists `Q idx` contained in the closed Voronoi trapezoids `G.inTrapezoid Dmin Dmax idx` and covered
by `tours`, there exist per-cell TSP tours `cyc idx` permuting `Q idx` such that
`∑ idx, cycleCostPoints (cyc idx) ≤ ∑ t ∈ tours, tourCostPoints G.depot t + (3/2) * ∑ idx, bd`. -/
theorem polarGrid_karp_patching_sum (G : PolarGrid) {Dmin Dmax : ℝ}
    (hDmin : 0 < Dmin)
    (tours : List (List Plane))
    (Q : Fin G.N1 × Fin G.N2 → List Plane)
    (hQnd : ∀ idx, (Q idx).Nodup)
    (hQtrap : ∀ idx, ∀ q ∈ Q idx, G.inTrapezoid Dmin Dmax idx q)
    (hQcov : ∀ idx, ∀ q ∈ Q idx, ∃ t ∈ tours, q ∈ t) :
    ∃ cyc : Fin G.N1 × Fin G.N2 → List Plane,
      (∀ idx, (cyc idx).Perm (Q idx)) ∧
      ∑ idx : Fin G.N1 × Fin G.N2, cycleCostPoints (cyc idx) ≤
        (tours.map (tourCostPoints G.depot)).sum +
          (3 / 2 : ℝ) * ∑ idx : Fin G.N1 × Fin G.N2, G.trapPerim Dmin Dmax idx := by
  classical
  -- For each cell `idx`, build a TSP tour `cyc idx` of cost at most
  -- `∑ t ∈ tours, edgeWalkCharge (edgeCharge idx) depot t depot + (3/2) * trapPerim idx`.
  have hcell : ∀ idx : Fin G.N1 × Fin G.N2,
      ∃ c : List Plane, c.Perm (Q idx) ∧
        cycleCostPoints c ≤
          (tours.map fun t =>
            edgeWalkCharge (G.edgeCharge Dmin Dmax idx) G.depot t G.depot).sum +
            (3 / 2 : ℝ) * G.trapPerim Dmin Dmax idx := by
    intro idx
    set L := G.trapPerim Dmin Dmax idx
    set γ := G.trapBoundaryParam Dmin Dmax idx
    have hL : 0 ≤ L := G.trapPerim_nonneg Dmin Dmax idx
    have hdep : ¬ G.inTrapezoidOpen Dmin Dmax idx G.depot :=
      G.depot_not_inTrapezoidOpen Dmin Dmax idx
    -- Parameter lookup for any point on `∂T(idx)`
    let paramOf (p : Plane) : ℝ :=
      if h : G.inTrapezoid Dmin Dmax idx p ∧ ¬ G.inTrapezoidOpen Dmin Dmax idx p then
        Classical.choose (G.mem_trapBoundaryParam_of_boundary hDmin idx h.1 h.2)
      else 0
    have hparam_spec : ∀ p, G.inTrapezoid Dmin Dmax idx p →
        ¬ G.inTrapezoidOpen Dmin Dmax idx p →
        0 ≤ paramOf p ∧ paramOf p ≤ L ∧ γ (paramOf p) = p := by
      intro p hin hnot
      have hcond : G.inTrapezoid Dmin Dmax idx p ∧ ¬ G.inTrapezoidOpen Dmin Dmax idx p :=
        ⟨hin, hnot⟩
      dsimp only [paramOf]
      simp only [hcond]
      have hspec := Classical.choose_spec
        (G.mem_trapBoundaryParam_of_boundary hDmin idx hin hnot)
      exact ⟨hspec.1.1, hspec.1.2, hspec.2⟩
    let rawRuns : List (Plane × List Plane × Plane) :=
      tours.flatMap fun t => G.extractRuns Dmin Dmax idx G.depot t G.depot
    let runPaths : List (ℝ × List Plane × ℝ) :=
      rawRuns.map fun r => (paramOf r.1, r.2.1, paramOf r.2.2)
    let bdPts : List Plane := (Q idx).filter fun q => decide (¬ G.inTrapezoidOpen Dmin Dmax idx q)
    let bdPaths : List (ℝ × List Plane × ℝ) :=
      bdPts.map fun q => (paramOf q, [q], paramOf q)
    let paths : List (ℝ × List Plane × ℝ) := runPaths ++ bdPaths
    have hraw_bd : ∀ r ∈ rawRuns,
        G.inTrapezoid Dmin Dmax idx r.1 ∧ ¬ G.inTrapezoidOpen Dmin Dmax idx r.1 ∧
        G.inTrapezoid Dmin Dmax idx r.2.2 ∧ ¬ G.inTrapezoidOpen Dmin Dmax idx r.2.2 := by
      intro r hr
      obtain ⟨t, _, hrt⟩ := List.mem_flatMap.mp hr
      exact (G.extractRuns_spec Dmin Dmax idx G.depot t G.depot hdep hdep).1 r hrt
    have hpaths_param : ∀ p ∈ paths, 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ L := by
      intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp1
        have hbd := hraw_bd r hr
        have hs1 := hparam_spec r.1 hbd.1 hbd.2.1
        have hs2 := hparam_spec r.2.2 hbd.2.2.1 hbd.2.2.2
        exact ⟨hs1.1, hs1.2.1, hs2.1, hs2.2.1⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
        have hq' := List.mem_filter.mp hq
        have hnot : ¬ G.inTrapezoidOpen Dmin Dmax idx q := of_decide_eq_true hq'.2
        have hs := hparam_spec q (hQtrap idx q hq'.1) hnot
        exact ⟨hs.1, hs.2.1, hs.1, hs.2.1⟩
    have hQcov_paths : ∀ q ∈ Q idx, ∃ p ∈ paths, q ∈ p.2.1 := by
      intro q hq
      by_cases hopen : G.inTrapezoidOpen Dmin Dmax idx q
      · obtain ⟨t, ht, hqt⟩ := hQcov idx q hq
        obtain ⟨r, hr, hqr⟩ :=
          (G.extractRuns_spec Dmin Dmax idx G.depot t G.depot hdep hdep).2.1 q hqt hopen
        refine ⟨(paramOf r.1, r.2.1, paramOf r.2.2), ?_, hqr⟩
        exact List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_flatMap.mpr ⟨t, ht, hr⟩, rfl⟩)
      · refine ⟨(paramOf q, [q], paramOf q), ?_, List.mem_singleton_self q⟩
        refine List.mem_append_right _ (List.mem_map.mpr ⟨q, ?_, rfl⟩)
        exact List.mem_filter.mpr ⟨hq, decide_eq_true hopen⟩
    obtain ⟨c, hc_perm, hc_cost⟩ := karp_patching_of_boundary_param hL γ
      (G.trapBoundaryParam_closed Dmin Dmax idx)
      (G.trapBoundaryParam_lip Dmin Dmax idx)
      paths hpaths_param (Q idx) (hQnd idx) hQcov_paths
    have hbd_zero : (bdPaths.map fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)).sum = 0 := by
      have hzero_all : ∀ p ∈ bdPaths, walkCostPoints (γ p.1) p.2.1 (γ p.2.2) = 0 := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hq' := List.mem_filter.mp hq
        have hnot : ¬ G.inTrapezoidOpen Dmin Dmax idx q := of_decide_eq_true hq'.2
        have hs := hparam_spec q (hQtrap idx q hq'.1) hnot
        simp only [walkCostPoints_cons, walkCostPoints_nil, hs.2.2, dist_self, add_zero]
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hzero_all p hp
    have hrun_sum : (runPaths.map fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)).sum =
        (tours.map fun t =>
          edgeWalkCharge (G.edgeCharge Dmin Dmax idx) G.depot t G.depot).sum := by
      have hmap_eq : runPaths.map (fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)) =
          rawRuns.map (fun r => walkCostPoints r.1 r.2.1 r.2.2) := by
        dsimp only [runPaths]
        rw [List.map_map]
        refine List.map_congr_left fun r hr => ?_
        have hbd := hraw_bd r hr
        have hs1 := hparam_spec r.1 hbd.1 hbd.2.1
        have hs2 := hparam_spec r.2.2 hbd.2.2.1 hbd.2.2.2
        simp only [Function.comp_apply, hs1.2.2, hs2.2.2]
      rw [hmap_eq]
      dsimp only [rawRuns]
      have hflat : ∀ L : List (List Plane),
          ((L.flatMap fun t => G.extractRuns Dmin Dmax idx G.depot t G.depot).map
            fun r => walkCostPoints r.1 r.2.1 r.2.2).sum =
          (L.map fun t => edgeWalkCharge (G.edgeCharge Dmin Dmax idx) G.depot t G.depot).sum := by
        intro L
        induction L with
        | nil => simp
        | cons t ts ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, ih]
          rw [(G.extractRuns_spec Dmin Dmax idx G.depot t G.depot hdep hdep).2.2]
      exact hflat tours
    have hpaths_sum : (paths.map fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)).sum =
        (tours.map fun t =>
          edgeWalkCharge (G.edgeCharge Dmin Dmax idx) G.depot t G.depot).sum := by
      dsimp only [paths]
      rw [List.map_append, List.sum_append, hrun_sum, hbd_zero, add_zero]
    rw [hpaths_sum] at hc_cost
    exact ⟨c, hc_perm, hc_cost⟩
  choose cyc hperm hcost using hcell
  refine ⟨cyc, hperm, ?_⟩
  have hsum_cells :
      ∑ idx : Fin G.N1 × Fin G.N2, cycleCostPoints (cyc idx) ≤
        ∑ idx : Fin G.N1 × Fin G.N2,
          (tours.map fun t =>
            edgeWalkCharge (G.edgeCharge Dmin Dmax idx) G.depot t G.depot).sum +
        (3 / 2 : ℝ) * ∑ idx : Fin G.N1 × Fin G.N2, G.trapPerim Dmin Dmax idx := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun idx _ => hcost idx
  have hswap :
      ∑ idx : Fin G.N1 × Fin G.N2,
        (tours.map fun t =>
          edgeWalkCharge (G.edgeCharge Dmin Dmax idx) G.depot t G.depot).sum ≤
        (tours.map (tourCostPoints G.depot)).sum := by
    have hcomm : ∀ L : List (List Plane),
        ∑ idx : Fin G.N1 × Fin G.N2,
          (L.map fun t => edgeWalkCharge (G.edgeCharge Dmin Dmax idx) G.depot t G.depot).sum =
        (L.map fun t =>
          ∑ idx : Fin G.N1 × Fin G.N2,
            edgeWalkCharge (G.edgeCharge Dmin Dmax idx) G.depot t G.depot).sum := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih => simp [Finset.sum_add_distrib, ih]
    rw [hcomm]
    clear hcomm hsum_cells hcost hperm cyc hQcov hQtrap hQnd
    induction tours with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := G.sum_edgeWalkCharge_le (Dmax := Dmax) hDmin G.depot t G.depot
      rw [walkCostPoints_depot_eq_tourCostPoints] at h1
      linarith
  linarith

end PolarGrid

end Papers.arxiv_2209_05520
