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

public import Papers.arxiv_2209_05520.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Polar Product Grids and Exact Voronoi Trapezoids

General polar product grid `PolarGrid`, local rotated coordinates, exact 4-sided Voronoi
trapezoid enclosure `inTrapezoid_of_min_dist`, and nearest-center distance bound `exists_close_pt`.
Shared between the exact polar grid of `def:center`/`fact:centers` (`Centers.lean`) and the
rational Pythagorean polar grid used in polynomial-time algorithms.
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Polar Coordinates and Basic Trigonometric Helpers -/

/-- Point in `Plane` at polar coordinates `(r, θ)` centered at `depot`. -/
noncomputable def polarPoint (depot : Plane) (r θ : ℝ) : Plane :=
  mkPlane (depot 0 + r * Real.cos θ) (depot 1 + r * Real.sin θ)

theorem polarPoint_zero (depot : Plane) (r θ : ℝ) :
    polarPoint depot r θ 0 = depot 0 + r * Real.cos θ := by
  unfold polarPoint; exact mkPlane_zero _ _

theorem polarPoint_one (depot : Plane) (r θ : ℝ) :
    polarPoint depot r θ 1 = depot 1 + r * Real.sin θ := by
  unfold polarPoint; exact mkPlane_one _ _

theorem dist_polarPoint_depot (depot : Plane) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    dist (polarPoint depot r θ) depot = r := by
  rw [dist_eq_sqrt_plane, polarPoint_zero, polarPoint_one]
  have hsq :
      (depot 0 + r * Real.cos θ - depot 0) ^ 2 + (depot 1 + r * Real.sin θ - depot 1) ^ 2 =
        r ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    calc
      (depot 0 + r * Real.cos θ - depot 0) ^ 2 + (depot 1 + r * Real.sin θ - depot 1) ^ 2
        = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r ^ 2 := by rw [hsc, mul_one]
  rw [hsq, Real.sqrt_sq hr]

theorem dist_polarPoint_sq (depot : Plane) (r₁ θ₁ r₂ θ₂ : ℝ) :
    dist (polarPoint depot r₁ θ₁) (polarPoint depot r₂ θ₂) ^ 2 =
      (r₁ - r₂) ^ 2 + 2 * r₁ * r₂ * (1 - Real.cos (θ₁ - θ₂)) := by
  rw [dist_sq_eq_plane, polarPoint_zero, polarPoint_zero, polarPoint_one, polarPoint_one]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  have hsub := Real.cos_sub θ₁ θ₂
  calc
    (depot 0 + r₁ * Real.cos θ₁ - (depot 0 + r₂ * Real.cos θ₂)) ^ 2 +
        (depot 1 + r₁ * Real.sin θ₁ - (depot 1 + r₂ * Real.sin θ₂)) ^ 2
      = r₁ ^ 2 * (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) +
        r₂ ^ 2 * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) -
        2 * r₁ * r₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) := by ring
    _ = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) := by
        rw [h1, h2, ← hsub]; ring
    _ = (r₁ - r₂) ^ 2 + 2 * r₁ * r₂ * (1 - Real.cos (θ₁ - θ₂)) := by ring

theorem polarPoint_eq_iff (depot : Plane) {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hθ₁ : 0 ≤ θ₁) (hθ₁' : θ₁ < 2 * Real.pi)
    (hθ₂ : 0 ≤ θ₂) (hθ₂' : θ₂ < 2 * Real.pi) :
    polarPoint depot r₁ θ₁ = polarPoint depot r₂ θ₂ ↔ r₁ = r₂ ∧ θ₁ = θ₂ := by
  constructor
  · intro heq
    have hr : r₁ = r₂ := by
      have h1 := dist_polarPoint_depot depot hr₁.le θ₁
      have h2 := dist_polarPoint_depot depot hr₂.le θ₂
      rw [heq] at h1
      linarith
    subst hr
    refine ⟨rfl, ?_⟩
    have h0 := congrArg (fun p : Plane => p 0) heq
    have h1 := congrArg (fun p : Plane => p 1) heq
    rw [polarPoint_zero, polarPoint_zero] at h0
    rw [polarPoint_one, polarPoint_one] at h1
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      have : r₁ * Real.cos θ₁ = r₁ * Real.cos θ₂ := by linarith
      exact mul_left_cancel₀ hr₁.ne' this
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by
      have : r₁ * Real.sin θ₁ = r₁ * Real.sin θ₂ := by linarith
      exact mul_left_cancel₀ hr₁.ne' this
    have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
      rw [Real.cos_sub, hcos, hsin]
      linarith [Real.sin_sq_add_cos_sq θ₂]
    by_contra hne
    have hlt : |θ₁ - θ₂| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith
    have hpos : 0 < |θ₁ - θ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hcos_abs : Real.cos |θ₁ - θ₂| = 1 := by
      rcases le_or_gt 0 (θ₁ - θ₂) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg, hcos_sub]
    have hhalf : Real.sin (|θ₁ - θ₂| / 2) = 0 := by
      have h2 := Real.cos_two_mul (|θ₁ - θ₂| / 2)
      have hmul : 2 * (|θ₁ - θ₂| / 2) = |θ₁ - θ₂| := by ring
      rw [hmul, hcos_abs] at h2
      have hsq : Real.sin (|θ₁ - θ₂| / 2) ^ 2 = 0 := by
        nlinarith [Real.sin_sq_add_cos_sq (|θ₁ - θ₂| / 2)]
      exact sq_eq_zero_iff.mp hsq
    have hsin_pos : 0 < Real.sin (|θ₁ - θ₂| / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  · rintro ⟨rfl, rfl⟩; rfl

/-- Every point in `Plane` has polar coordinates `(dist p depot, θ)` with `θ ∈ [0, 2π)`. -/
theorem exists_polar_coords (depot p : Plane) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ p = polarPoint depot (dist p depot) θ := by
  let z : ℂ := ⟨p 0 - depot 0, p 1 - depot 1⟩
  have hnorm : ‖z‖ = dist p depot := by
    rw [dist_eq_sqrt_plane, Complex.norm_def, Complex.normSq_apply]
    congr 1; simp [z]; ring
  by_cases hz : z = 0
  · refine ⟨0, le_rfl, by positivity, ?_⟩
    have h0 : p 0 = depot 0 := by
      have := congrArg Complex.re hz; simp [z] at this; linarith
    have h1 : p 1 = depot 1 := by
      have := congrArg Complex.im hz; simp [z] at this; linarith
    have hd : dist p depot = 0 := by rw [← hnorm, hz, norm_zero]
    ext i
    fin_cases i
    · simp [polarPoint_zero, h0, hd]
    · simp [polarPoint_one, h1, hd]
  · let θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have hmem := Complex.arg_mem_Ioc z
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]; split_ifs with h
      · exact h
      · linarith [hmem.1]
    have hθ2 : θ < 2 * Real.pi := by
      dsimp only [θ]; split_ifs with h
      · linarith [hmem.2, Real.pi_pos]
      · linarith [not_le.mp h]
    have hcos : Real.cos θ = Real.cos z.arg := by
      dsimp only [θ]; split_ifs
      · rfl
      · exact Real.cos_add_two_pi z.arg
    have hsin : Real.sin θ = Real.sin z.arg := by
      dsimp only [θ]; split_ifs
      · rfl
      · exact Real.sin_add_two_pi z.arg
    refine ⟨θ, hθ0, hθ2, ?_⟩
    ext i
    fin_cases i
    · change p 0 = polarPoint depot (dist p depot) θ 0
      rw [polarPoint_zero, ← hnorm, hcos, Complex.norm_mul_cos_arg]
      simp [z]
    · change p 1 = polarPoint depot (dist p depot) θ 1
      rw [polarPoint_one, ← hnorm, hsin, Complex.norm_mul_sin_arg]
      simp [z]

/-- Elementary perimeter key inequality: for `0 < φ ≤ 1/2`,
`(1 - sin φ) / cos φ + sin φ / (φ * cos φ) ≤ 2`. -/
theorem trig_perim_key {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 1 / 2) :
    (1 - Real.sin φ) / Real.cos φ + Real.sin φ / (φ * Real.cos φ) ≤ 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_le : Real.sin φ ≤ φ := Real.sin_le hφ0.le
  have hsin_ge : φ / 2 ≤ Real.sin φ := by
    have hm := Real.mul_le_sin hφ0.le (by linarith)
    have h2pi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    nlinarith
  have hcos_ge : 1 - φ ^ 2 / 2 ≤ Real.cos φ := Real.one_sub_sq_div_two_le_cos
  have hden : 0 < φ * Real.cos φ := mul_pos hφ0 hcos_pos
  have hcomb :
      (1 - Real.sin φ) / Real.cos φ + Real.sin φ / (φ * Real.cos φ) =
        (φ * (1 - Real.sin φ) + Real.sin φ) / (φ * Real.cos φ) := by
    field_simp
  rw [hcomb, div_le_iff₀ hden]
  nlinarith [sq_nonneg φ]

/-- Upper bound `1 - cos θ ≤ θ² / 2` for all `θ : ℝ`. -/
private theorem one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]


/-! ### General Polar Product Grid & Exact 4-Sided Voronoi Trapezoids -/

/-- A general polar product grid `{depot + rad(i) * (cos(ang j), sin(ang j))}` with strictly
increasing positive radii and strictly increasing angles in `[0, 2π)` whose consecutive angular
gaps (including wrap-around) are all strictly less than `π`. -/
structure PolarGrid where
  /-- Origin / depot point of the polar grid. -/
  depot : Plane
  /-- Number of concentric radial rings (`N1 > 0`). -/
  N1 : ℕ
  /-- Number of angular rays (`N2 ≥ 2`). -/
  N2 : ℕ
  hN1 : 0 < N1
  hN2 : 2 ≤ N2
  /-- Strictly increasing positive radii indexed by `Fin N1`. -/
  rad : Fin N1 → ℝ
  /-- Strictly increasing ray angles in `[0, 2π)` indexed by `Fin N2`. -/
  ang : Fin N2 → ℝ
  rad_pos : ∀ i, 0 < rad i
  rad_strictMono : StrictMono rad
  ang_nonneg : ∀ j, 0 ≤ ang j
  ang_lt_two_pi : ∀ j, ang j < 2 * Real.pi
  ang_strictMono : StrictMono ang
  ang_gap_lt_pi : ∀ j : Fin N2,
    (if h : j.1 + 1 < N2 then ang ⟨j.1 + 1, h⟩ - ang j
     else 2 * Real.pi - ang j + ang ⟨0, by omega⟩) < Real.pi

namespace PolarGrid

/-- Center point at index `(i, j)`. -/
noncomputable def pt (G : PolarGrid) (idx : Fin G.N1 × Fin G.N2) : Plane :=
  polarPoint G.depot (G.rad idx.1) (G.ang idx.2)

theorem pt_eq (G : PolarGrid) (idx : Fin G.N1 × Fin G.N2) :
    G.pt idx = polarPoint G.depot (G.rad idx.1) (G.ang idx.2) := by
  unfold pt; rfl

/-- Forward angular gap `α_+(j) ∈ (0, π)` from ray `j` to its cyclic successor. -/
noncomputable def angPlus (G : PolarGrid) (j : Fin G.N2) : ℝ :=
  if h : j.1 + 1 < G.N2 then G.ang ⟨j.1 + 1, h⟩ - G.ang j
  else 2 * Real.pi - G.ang j + G.ang ⟨0, by have := G.hN2; omega⟩

theorem angPlus_eq (G : PolarGrid) (j : Fin G.N2) :
    G.angPlus j =
      if h : j.1 + 1 < G.N2 then G.ang ⟨j.1 + 1, h⟩ - G.ang j
      else 2 * Real.pi - G.ang j + G.ang ⟨0, by have := G.hN2; omega⟩ := by
  unfold angPlus; rfl

/-- Backward angular gap `α_-(j) ∈ (0, π)` from ray `j` to its cyclic predecessor. -/
noncomputable def angMinus (G : PolarGrid) (j : Fin G.N2) : ℝ :=
  if h : 0 < j.1 then G.ang j - G.ang ⟨j.1 - 1, by omega⟩
  else 2 * Real.pi - G.ang ⟨G.N2 - 1, by have := G.hN2; omega⟩ + G.ang j

theorem angMinus_eq (G : PolarGrid) (j : Fin G.N2) :
    G.angMinus j =
      if h : 0 < j.1 then G.ang j - G.ang ⟨j.1 - 1, by omega⟩
      else 2 * Real.pi - G.ang ⟨G.N2 - 1, by have := G.hN2; omega⟩ + G.ang j := by
  unfold angMinus; rfl

/-- Cyclic successor of ray `j`. -/
def nextRay (G : PolarGrid) (j : Fin G.N2) : Fin G.N2 :=
  ⟨(j.1 + 1) % G.N2, Nat.mod_lt _ (by have := G.hN2; omega)⟩

/-- Cyclic predecessor of ray `j`. -/
def prevRay (G : PolarGrid) (j : Fin G.N2) : Fin G.N2 :=
  ⟨(j.1 + G.N2 - 1) % G.N2, Nat.mod_lt _ (by have := G.hN2; omega)⟩

theorem angPlus_pos (G : PolarGrid) (j : Fin G.N2) : 0 < G.angPlus j := by
  have hN2 := G.hN2
  unfold angPlus
  split_ifs with h
  · have hlt : j < ⟨j.1 + 1, h⟩ := by simp [Fin.lt_def]
    linarith [G.ang_strictMono hlt]
  · linarith [G.ang_lt_two_pi j, G.ang_nonneg ⟨0, by omega⟩]

theorem angPlus_lt_pi (G : PolarGrid) (j : Fin G.N2) : G.angPlus j < Real.pi :=
  G.ang_gap_lt_pi j

theorem angMinus_eq_angPlus_prev (G : PolarGrid) (j : Fin G.N2) :
    G.angMinus j = G.angPlus (G.prevRay j) := by
  have hN2 := G.hN2
  unfold angMinus angPlus prevRay
  by_cases hj : 0 < j.1
  · have hmod : (j.1 + G.N2 - 1) % G.N2 = j.1 - 1 := by
      have h1 : j.1 + G.N2 - 1 = (j.1 - 1) + G.N2 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt : (j.1 + G.N2 - 1) % G.N2 + 1 < G.N2 := by omega
    simp only [hj, hlt, ↓reduceDIte]
    have hidx1 : (⟨(j.1 + G.N2 - 1) % G.N2 + 1, hlt⟩ : Fin G.N2) = j := by
      ext; dsimp; omega
    have hidx2 : (⟨(j.1 + G.N2 - 1) % G.N2, Nat.mod_lt _ (by omega)⟩ : Fin G.N2) =
        ⟨j.1 - 1, by omega⟩ := by
      ext; exact hmod
    rw [hidx1, hidx2]
  · have hj0 : j.1 = 0 := by omega
    have hmod : (j.1 + G.N2 - 1) % G.N2 = G.N2 - 1 := by
      have h1 : j.1 + G.N2 - 1 = G.N2 - 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hnlt : ¬ (j.1 + G.N2 - 1) % G.N2 + 1 < G.N2 := by omega
    simp only [hj, hnlt, ↓reduceDIte]
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    have hprev_eq : (⟨(j.1 + G.N2 - 1) % G.N2, Nat.mod_lt _ (by omega)⟩ : Fin G.N2) =
        ⟨G.N2 - 1, by omega⟩ := Fin.ext hmod
    rw [hprev_eq, ← hj_eq]

theorem angMinus_pos (G : PolarGrid) (j : Fin G.N2) : 0 < G.angMinus j := by
  rw [angMinus_eq_angPlus_prev]; exact G.angPlus_pos _

theorem angMinus_lt_pi (G : PolarGrid) (j : Fin G.N2) : G.angMinus j < Real.pi := by
  rw [angMinus_eq_angPlus_prev]; exact G.angPlus_lt_pi _

theorem ang_nextRay_cos (G : PolarGrid) (j : Fin G.N2) :
    Real.cos (G.ang (G.nextRay j)) = Real.cos (G.ang j + G.angPlus j) := by
  have hN2 := G.hN2
  unfold nextRay angPlus
  by_cases h : j.1 + 1 < G.N2
  · have hmod : (j.1 + 1) % G.N2 = j.1 + 1 := Nat.mod_eq_of_lt h
    simp only [h, ↓reduceDIte]
    have hfin : (⟨(j.1 + 1) % G.N2, Nat.mod_lt _ (by omega)⟩ : Fin G.N2) = ⟨j.1 + 1, h⟩ :=
      Fin.ext hmod
    rw [hfin]; congr 1; ring
  · have h1 : j.1 + 1 = G.N2 := by omega
    have hmod : (j.1 + 1) % G.N2 = 0 := by rw [h1, Nat.mod_self]
    simp only [h, ↓reduceDIte]
    have hfin : (⟨(j.1 + 1) % G.N2, Nat.mod_lt _ (by omega)⟩ : Fin G.N2) = ⟨0, by omega⟩ :=
      Fin.ext hmod
    rw [hfin]
    have hadd : G.ang j + (2 * Real.pi - G.ang j + G.ang ⟨0, by omega⟩) =
        G.ang ⟨0, by omega⟩ + 2 * Real.pi := by ring
    rw [hadd, Real.cos_add_two_pi]

theorem ang_nextRay_sin (G : PolarGrid) (j : Fin G.N2) :
    Real.sin (G.ang (G.nextRay j)) = Real.sin (G.ang j + G.angPlus j) := by
  have hN2 := G.hN2
  unfold nextRay angPlus
  by_cases h : j.1 + 1 < G.N2
  · have hmod : (j.1 + 1) % G.N2 = j.1 + 1 := Nat.mod_eq_of_lt h
    simp only [h, ↓reduceDIte]
    have hfin : (⟨(j.1 + 1) % G.N2, Nat.mod_lt _ (by omega)⟩ : Fin G.N2) = ⟨j.1 + 1, h⟩ :=
      Fin.ext hmod
    rw [hfin]; congr 1; ring
  · have h1 : j.1 + 1 = G.N2 := by omega
    have hmod : (j.1 + 1) % G.N2 = 0 := by rw [h1, Nat.mod_self]
    simp only [h, ↓reduceDIte]
    have hfin : (⟨(j.1 + 1) % G.N2, Nat.mod_lt _ (by omega)⟩ : Fin G.N2) = ⟨0, by omega⟩ :=
      Fin.ext hmod
    rw [hfin]
    have hadd : G.ang j + (2 * Real.pi - G.ang j + G.ang ⟨0, by omega⟩) =
        G.ang ⟨0, by omega⟩ + 2 * Real.pi := by ring
    rw [hadd, Real.sin_add_two_pi]

theorem ang_prevRay_cos (G : PolarGrid) (j : Fin G.N2) :
    Real.cos (G.ang (G.prevRay j)) = Real.cos (G.ang j - G.angMinus j) := by
  have hN2 := G.hN2
  unfold prevRay angMinus
  by_cases h : 0 < j.1
  · have hmod : (j.1 + G.N2 - 1) % G.N2 = j.1 - 1 := by
      have h1 : j.1 + G.N2 - 1 = (j.1 - 1) + G.N2 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [h, ↓reduceDIte]
    have hfin : (⟨(j.1 + G.N2 - 1) % G.N2, Nat.mod_lt _ (by omega)⟩ : Fin G.N2) =
        ⟨j.1 - 1, by omega⟩ := Fin.ext hmod
    rw [hfin]; congr 1; ring
  · have hj0 : j.1 = 0 := by omega
    have hmod : (j.1 + G.N2 - 1) % G.N2 = G.N2 - 1 := by
      have h1 : j.1 + G.N2 - 1 = G.N2 - 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    simp only [h, ↓reduceDIte]
    have hfin : (⟨(j.1 + G.N2 - 1) % G.N2, Nat.mod_lt _ (by omega)⟩ : Fin G.N2) =
        ⟨G.N2 - 1, by omega⟩ := Fin.ext hmod
    rw [hfin]
    have hsub : G.ang j - (2 * Real.pi - G.ang ⟨G.N2 - 1, by omega⟩ + G.ang j) =
        G.ang ⟨G.N2 - 1, by omega⟩ - 2 * Real.pi := by ring
    rw [hsub, Real.cos_sub_two_pi]

theorem ang_prevRay_sin (G : PolarGrid) (j : Fin G.N2) :
    Real.sin (G.ang (G.prevRay j)) = Real.sin (G.ang j - G.angMinus j) := by
  have hN2 := G.hN2
  unfold prevRay angMinus
  by_cases h : 0 < j.1
  · have hmod : (j.1 + G.N2 - 1) % G.N2 = j.1 - 1 := by
      have h1 : j.1 + G.N2 - 1 = (j.1 - 1) + G.N2 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [h, ↓reduceDIte]
    have hfin : (⟨(j.1 + G.N2 - 1) % G.N2, Nat.mod_lt _ (by omega)⟩ : Fin G.N2) =
        ⟨j.1 - 1, by omega⟩ := Fin.ext hmod
    rw [hfin]; congr 1; ring
  · have hj0 : j.1 = 0 := by omega
    have hmod : (j.1 + G.N2 - 1) % G.N2 = G.N2 - 1 := by
      have h1 : j.1 + G.N2 - 1 = G.N2 - 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    simp only [h, ↓reduceDIte]
    have hfin : (⟨(j.1 + G.N2 - 1) % G.N2, Nat.mod_lt _ (by omega)⟩ : Fin G.N2) =
        ⟨G.N2 - 1, by omega⟩ := Fin.ext hmod
    rw [hfin]
    have hsub : G.ang j - (2 * Real.pi - G.ang ⟨G.N2 - 1, by omega⟩ + G.ang j) =
        G.ang ⟨G.N2 - 1, by omega⟩ - 2 * Real.pi := by ring
    rw [hsub, Real.sin_sub_two_pi]

/-- Radial coordinate `⟨p - depot, u_j⟩` along ray `j`. -/
noncomputable def xCoord (G : PolarGrid) (j : Fin G.N2) (p : Plane) : ℝ :=
  (p 0 - G.depot 0) * Real.cos (G.ang j) + (p 1 - G.depot 1) * Real.sin (G.ang j)

/-- Tangential coordinate `⟨p - depot, v_j⟩` perpendicular to ray `j`. -/
noncomputable def yCoord (G : PolarGrid) (j : Fin G.N2) (p : Plane) : ℝ :=
  -(p 0 - G.depot 0) * Real.sin (G.ang j) + (p 1 - G.depot 1) * Real.cos (G.ang j)

/-- Inverse rotated-frame map from local `(x, y)` coordinates of ray `j` to `Plane`. -/
noncomputable def fromLocal (G : PolarGrid) (j : Fin G.N2) (x y : ℝ) : Plane :=
  mkPlane
    (G.depot 0 + x * Real.cos (G.ang j) - y * Real.sin (G.ang j))
    (G.depot 1 + x * Real.sin (G.ang j) + y * Real.cos (G.ang j))

theorem xCoord_sq_add_yCoord_sq (G : PolarGrid) (j : Fin G.N2) (p : Plane) :
    G.xCoord j p ^ 2 + G.yCoord j p ^ 2 = dist p G.depot ^ 2 := by
  rw [dist_sq_eq_plane]
  unfold xCoord yCoord
  have hsc := Real.sin_sq_add_cos_sq (G.ang j)
  calc
    ((p 0 - G.depot 0) * Real.cos (G.ang j) + (p 1 - G.depot 1) * Real.sin (G.ang j)) ^ 2 +
        (-(p 0 - G.depot 0) * Real.sin (G.ang j) + (p 1 - G.depot 1) * Real.cos (G.ang j)) ^ 2
      = ((p 0 - G.depot 0) ^ 2 + (p 1 - G.depot 1) ^ 2) *
          (Real.sin (G.ang j) ^ 2 + Real.cos (G.ang j) ^ 2) := by ring
    _ = (p 0 - G.depot 0) ^ 2 + (p 1 - G.depot 1) ^ 2 := by rw [hsc, mul_one]

theorem dist_pt_sq_eq (G : PolarGrid) (idx : Fin G.N1 × Fin G.N2) (p : Plane) :
    dist p (G.pt idx) ^ 2 =
      dist p G.depot ^ 2 - 2 * G.rad idx.1 * G.xCoord idx.2 p + G.rad idx.1 ^ 2 := by
  rw [dist_sq_eq_plane, dist_sq_eq_plane]
  unfold pt xCoord
  rw [polarPoint_zero, polarPoint_one]
  have hsc := Real.sin_sq_add_cos_sq (G.ang idx.2)
  calc
    (p 0 - (G.depot 0 + G.rad idx.1 * Real.cos (G.ang idx.2))) ^ 2 +
        (p 1 - (G.depot 1 + G.rad idx.1 * Real.sin (G.ang idx.2))) ^ 2
      = (p 0 - G.depot 0) ^ 2 + (p 1 - G.depot 1) ^ 2 -
        2 * G.rad idx.1 *
          ((p 0 - G.depot 0) * Real.cos (G.ang idx.2) +
            (p 1 - G.depot 1) * Real.sin (G.ang idx.2)) +
        G.rad idx.1 ^ 2 * (Real.sin (G.ang idx.2) ^ 2 + Real.cos (G.ang idx.2) ^ 2) := by ring
    _ = (p 0 - G.depot 0) ^ 2 + (p 1 - G.depot 1) ^ 2 -
        2 * G.rad idx.1 *
          ((p 0 - G.depot 0) * Real.cos (G.ang idx.2) +
            (p 1 - G.depot 1) * Real.sin (G.ang idx.2)) +
        G.rad idx.1 ^ 2 := by rw [hsc, mul_one]

theorem dist_fromLocal_eq (G : PolarGrid) (j : Fin G.N2) (x₁ y₁ x₂ y₂ : ℝ) :
    dist (G.fromLocal j x₁ y₁) (G.fromLocal j x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_sqrt_plane]
  unfold fromLocal
  simp only [mkPlane_zero, mkPlane_one]
  congr 1
  have hsc := Real.sin_sq_add_cos_sq (G.ang j)
  calc
    (G.depot 0 + x₁ * Real.cos (G.ang j) - y₁ * Real.sin (G.ang j) -
        (G.depot 0 + x₂ * Real.cos (G.ang j) - y₂ * Real.sin (G.ang j))) ^ 2 +
      (G.depot 1 + x₁ * Real.sin (G.ang j) + y₁ * Real.cos (G.ang j) -
        (G.depot 1 + x₂ * Real.sin (G.ang j) + y₂ * Real.cos (G.ang j))) ^ 2
      = ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) *
          (Real.sin (G.ang j) ^ 2 + Real.cos (G.ang j) ^ 2) := by ring
    _ = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by rw [hsc, mul_one]

theorem fromLocal_xCoord_yCoord (G : PolarGrid) (j : Fin G.N2) (p : Plane) :
    G.fromLocal j (G.xCoord j p) (G.yCoord j p) = p := by
  have hsc := Real.sin_sq_add_cos_sq (G.ang j)
  ext k
  fin_cases k
  · change G.fromLocal j (G.xCoord j p) (G.yCoord j p) 0 = p 0
    unfold fromLocal xCoord yCoord
    simp only [mkPlane_zero]
    calc
      G.depot 0 +
          ((p 0 - G.depot 0) * Real.cos (G.ang j) + (p 1 - G.depot 1) * Real.sin (G.ang j)) *
            Real.cos (G.ang j) -
          (-(p 0 - G.depot 0) * Real.sin (G.ang j) + (p 1 - G.depot 1) * Real.cos (G.ang j)) *
            Real.sin (G.ang j)
        = G.depot 0 + (p 0 - G.depot 0) *
            (Real.sin (G.ang j) ^ 2 + Real.cos (G.ang j) ^ 2) := by ring
      _ = p 0 := by rw [hsc]; ring
  · change G.fromLocal j (G.xCoord j p) (G.yCoord j p) 1 = p 1
    unfold fromLocal xCoord yCoord
    simp only [mkPlane_one]
    calc
      G.depot 1 +
          ((p 0 - G.depot 0) * Real.cos (G.ang j) + (p 1 - G.depot 1) * Real.sin (G.ang j)) *
            Real.sin (G.ang j) +
          (-(p 0 - G.depot 0) * Real.sin (G.ang j) + (p 1 - G.depot 1) * Real.cos (G.ang j)) *
            Real.cos (G.ang j)
        = G.depot 1 + (p 1 - G.depot 1) *
            (Real.sin (G.ang j) ^ 2 + Real.cos (G.ang j) ^ 2) := by ring
      _ = p 1 := by rw [hsc]; ring

theorem xCoord_fromLocal (G : PolarGrid) (j : Fin G.N2) (x y : ℝ) :
    G.xCoord j (G.fromLocal j x y) = x := by
  unfold xCoord fromLocal
  simp only [mkPlane_zero, mkPlane_one]
  have hsc := Real.sin_sq_add_cos_sq (G.ang j)
  calc
    (G.depot 0 + x * Real.cos (G.ang j) - y * Real.sin (G.ang j) - G.depot 0) *
        Real.cos (G.ang j) +
      (G.depot 1 + x * Real.sin (G.ang j) + y * Real.cos (G.ang j) - G.depot 1) *
        Real.sin (G.ang j)
      = x * (Real.sin (G.ang j) ^ 2 + Real.cos (G.ang j) ^ 2) := by ring
    _ = x := by rw [hsc, mul_one]

theorem yCoord_fromLocal (G : PolarGrid) (j : Fin G.N2) (x y : ℝ) :
    G.yCoord j (G.fromLocal j x y) = y := by
  unfold yCoord fromLocal
  simp only [mkPlane_zero, mkPlane_one]
  have hsc := Real.sin_sq_add_cos_sq (G.ang j)
  calc
    -(G.depot 0 + x * Real.cos (G.ang j) - y * Real.sin (G.ang j) - G.depot 0) *
        Real.sin (G.ang j) +
      (G.depot 1 + x * Real.sin (G.ang j) + y * Real.cos (G.ang j) - G.depot 1) *
        Real.cos (G.ang j)
      = y * (Real.sin (G.ang j) ^ 2 + Real.cos (G.ang j) ^ 2) := by ring
    _ = y := by rw [hsc, mul_one]

theorem xCoord_nextRay (G : PolarGrid) (j : Fin G.N2) (p : Plane) :
    G.xCoord (G.nextRay j) p =
      G.xCoord j p * Real.cos (G.angPlus j) + G.yCoord j p * Real.sin (G.angPlus j) := by
  unfold xCoord yCoord
  rw [G.ang_nextRay_cos j, G.ang_nextRay_sin j, Real.cos_add, Real.sin_add]
  ring

theorem xCoord_prevRay (G : PolarGrid) (j : Fin G.N2) (p : Plane) :
    G.xCoord (G.prevRay j) p =
      G.xCoord j p * Real.cos (G.angMinus j) - G.yCoord j p * Real.sin (G.angMinus j) := by
  unfold xCoord yCoord
  rw [G.ang_prevRay_cos j, G.ang_prevRay_sin j, Real.cos_sub, Real.sin_sub]
  ring

theorem xCoord_polarPoint (G : PolarGrid) (j : Fin G.N2) (r θ : ℝ) :
    G.xCoord j (polarPoint G.depot r θ) = r * Real.cos (θ - G.ang j) := by
  unfold xCoord
  rw [polarPoint_zero, polarPoint_one, Real.cos_sub]
  ring

theorem yCoord_polarPoint (G : PolarGrid) (j : Fin G.N2) (r θ : ℝ) :
    G.yCoord j (polarPoint G.depot r θ) = r * Real.sin (θ - G.ang j) := by
  unfold yCoord
  rw [polarPoint_zero, polarPoint_one, Real.sin_sub]
  ring

theorem xCoord_depot (G : PolarGrid) (j : Fin G.N2) : G.xCoord j G.depot = 0 := by
  unfold xCoord; ring

theorem yCoord_depot (G : PolarGrid) (j : Fin G.N2) : G.yCoord j G.depot = 0 := by
  unfold yCoord; ring

theorem xCoord_convex (G : PolarGrid) (j : Fin G.N2) (u v : Plane) (t : ℝ) :
    G.xCoord j ((1 - t) • u + t • v) = (1 - t) * G.xCoord j u + t * G.xCoord j v := by
  unfold xCoord
  change ((1 - t) * u 0 + t * v 0 - G.depot 0) * Real.cos (G.ang j) +
    ((1 - t) * u 1 + t * v 1 - G.depot 1) * Real.sin (G.ang j) = _
  ring

theorem yCoord_convex (G : PolarGrid) (j : Fin G.N2) (u v : Plane) (t : ℝ) :
    G.yCoord j ((1 - t) • u + t • v) = (1 - t) * G.yCoord j u + t * G.yCoord j v := by
  unfold yCoord
  change -((1 - t) * u 0 + t * v 0 - G.depot 0) * Real.sin (G.ang j) +
    ((1 - t) * u 1 + t * v 1 - G.depot 1) * Real.cos (G.ang j) = _
  ring

theorem fromLocal_convex (G : PolarGrid) (j : Fin G.N2) (x₁ y₁ x₂ y₂ t : ℝ) :
    (1 - t) • G.fromLocal j x₁ y₁ + t • G.fromLocal j x₂ y₂ =
      G.fromLocal j ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂) := by
  ext k
  fin_cases k
  · change (1 - t) * G.fromLocal j x₁ y₁ 0 + t * G.fromLocal j x₂ y₂ 0 =
      G.fromLocal j ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂) 0
    unfold fromLocal; simp only [mkPlane_zero]; ring
  · change (1 - t) * G.fromLocal j x₁ y₁ 1 + t * G.fromLocal j x₂ y₂ 1 =
      G.fromLocal j ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂) 1
    unfold fromLocal; simp only [mkPlane_one]; ring

/-- Every nonzero vector has strictly positive dot product with at least one ray of `G`. -/
theorem exists_xCoord_pos (G : PolarGrid) {p : Plane} (hp : p ≠ G.depot) :
    ∃ j : Fin G.N2, 0 < G.xCoord j p := by
  have hN2 := G.hN2
  obtain ⟨θ, hθ0, hθ2, hp_eq⟩ := exists_polar_coords G.depot p
  have hr : 0 < dist p G.depot := dist_pos.mpr hp
  -- Pick the ray immediately below/above `θ` on the circle; its angular distance is `< π/2`.
  have hex_gap : ∃ j : Fin G.N2, Real.cos (θ - G.ang j) > 0 := by
    by_cases hlt0 : θ < G.ang ⟨0, by omega⟩
    · let jlast : Fin G.N2 := ⟨G.N2 - 1, by omega⟩
      have hgap := G.ang_gap_lt_pi jlast
      have hgap' : 2 * Real.pi - G.ang jlast + G.ang ⟨0, by omega⟩ < Real.pi := by
        have hn : ¬ G.N2 - 1 + 1 < G.N2 := by omega
        simpa [jlast, hn] using hgap
      by_cases hhalf : G.ang ⟨0, by omega⟩ - θ < Real.pi / 2
      · refine ⟨⟨0, by omega⟩, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
      · refine ⟨jlast, ?_⟩
        have h1 : θ - G.ang jlast + 2 * Real.pi =
            (2 * Real.pi - G.ang jlast + G.ang ⟨0, by omega⟩) - (G.ang ⟨0, by omega⟩ - θ) := by
          ring
        rw [← Real.cos_add_two_pi (θ - G.ang jlast), h1]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [G.ang_lt_two_pi jlast], by linarith⟩
    · push Not at hlt0
      let S : Finset (Fin G.N2) := Finset.univ.filter fun j => G.ang j ≤ θ
      have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
      let j₀ : Fin G.N2 := S.max' hSne
      have hj₀_le : G.ang j₀ ≤ θ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      by_cases hclose : θ - G.ang j₀ < Real.pi / 2
      · exact ⟨j₀, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
      · refine ⟨G.nextRay j₀, ?_⟩
        by_cases hlast : j₀.1 + 1 < G.N2
        · have hj1_gt : θ < G.ang ⟨j₀.1 + 1, hlast⟩ := by
            by_contra hle; push Not at hle
            have hmem : (⟨j₀.1 + 1, hlast⟩ : Fin G.N2) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            have hmax := Finset.le_max' S _ hmem
            have : j₀.1 + 1 ≤ j₀.1 := hmax
            omega
          have hgap := G.ang_gap_lt_pi j₀
          simp only [hlast, ↓reduceDIte] at hgap
          have hnxt : G.nextRay j₀ = ⟨j₀.1 + 1, hlast⟩ := by
            ext; dsimp [nextRay]; exact Nat.mod_eq_of_lt hlast
          rw [hnxt]
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        · have hgap := G.ang_gap_lt_pi j₀
          simp only [hlast, ↓reduceDIte] at hgap
          have hnxt : G.nextRay j₀ = ⟨0, by omega⟩ := by
            ext; dsimp [nextRay]
            have : j₀.1 + 1 = G.N2 := by omega
            rw [this, Nat.mod_self]
          rw [hnxt, ← Real.cos_sub_two_pi]
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [G.ang_nonneg ⟨0, by omega⟩]⟩
  obtain ⟨j, hcos⟩ := hex_gap
  refine ⟨j, ?_⟩
  rw [hp_eq, G.xCoord_polarPoint]
  exact mul_pos hr hcos

/-- Lower radial bound `x_lo` of the exact Voronoi trapezoid of cell `(i, j)`. -/
noncomputable def xLo (G : PolarGrid) (Dmin : ℝ) (idx : Fin G.N1 × Fin G.N2) : ℝ :=
  if h : 0 < idx.1.1 then (G.rad ⟨idx.1.1 - 1, by omega⟩ + G.rad idx.1) / 2
  else Dmin * Real.cos (max (G.angPlus idx.2) (G.angMinus idx.2) / 2)

theorem xLo_eq (G : PolarGrid) (Dmin : ℝ) (idx : Fin G.N1 × Fin G.N2) :
    G.xLo Dmin idx =
      if h : 0 < idx.1.1 then (G.rad ⟨idx.1.1 - 1, by omega⟩ + G.rad idx.1) / 2
      else Dmin * Real.cos (max (G.angPlus idx.2) (G.angMinus idx.2) / 2) := by
  unfold xLo; rfl

/-- Upper radial bound `x_hi` of the exact Voronoi trapezoid of cell `(i, j)`. -/
noncomputable def xHi (G : PolarGrid) (Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) : ℝ :=
  min Dmax (if h : idx.1.1 + 1 < G.N1 then (G.rad idx.1 + G.rad ⟨idx.1.1 + 1, h⟩) / 2 else Dmax)

theorem xHi_eq (G : PolarGrid) (Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) :
    G.xHi Dmax idx =
      min Dmax (if h : idx.1.1 + 1 < G.N1 then (G.rad idx.1 + G.rad ⟨idx.1.1 + 1, h⟩) / 2
        else Dmax) := by
  unfold xHi; rfl

/-- Exact 4-sided closed Voronoi trapezoid enclosing cell `c(idx)`. -/
def inTrapezoid (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) (p : Plane) : Prop :=
  G.xLo Dmin idx ≤ G.xCoord idx.2 p ∧
  G.xCoord idx.2 p ≤ G.xHi Dmax idx ∧
  -G.xCoord idx.2 p * Real.tan (G.angMinus idx.2 / 2) ≤ G.yCoord idx.2 p ∧
  G.yCoord idx.2 p ≤ G.xCoord idx.2 p * Real.tan (G.angPlus idx.2 / 2)

theorem inTrapezoid_iff (G : PolarGrid) (Dmin Dmax : ℝ) (idx : Fin G.N1 × Fin G.N2) (p : Plane) :
    G.inTrapezoid Dmin Dmax idx p ↔
      G.xLo Dmin idx ≤ G.xCoord idx.2 p ∧
      G.xCoord idx.2 p ≤ G.xHi Dmax idx ∧
      -G.xCoord idx.2 p * Real.tan (G.angMinus idx.2 / 2) ≤ G.yCoord idx.2 p ∧
      G.yCoord idx.2 p ≤ G.xCoord idx.2 p * Real.tan (G.angPlus idx.2 / 2) := by
  unfold inTrapezoid; rfl

/-- Every point in the annulus `[Dmin, Dmax]` whose closest grid center is `idx` lies in
`G.inTrapezoid Dmin Dmax idx`. -/
theorem inTrapezoid_of_min_dist (G : PolarGrid) {Dmin Dmax : ℝ} (hDmin : 0 < Dmin)
    {idx : Fin G.N1 × Fin G.N2} {p : Plane}
    (hp_min : Dmin ≤ dist p G.depot) (hp_max : dist p G.depot ≤ Dmax)
    (hclosest : ∀ idx', dist p (G.pt idx) ≤ dist p (G.pt idx')) :
    G.inTrapezoid Dmin Dmax idx p := by
  have hx_max : ∀ j' : Fin G.N2, G.xCoord j' p ≤ G.xCoord idx.2 p := by
    intro j'
    have hle := hclosest (idx.1, j')
    have hsq : dist p (G.pt idx) ^ 2 ≤ dist p (G.pt (idx.1, j')) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hle 2
    rw [G.dist_pt_sq_eq idx p, G.dist_pt_sq_eq (idx.1, j') p] at hsq
    have hr := G.rad_pos idx.1
    nlinarith
  have hp_ne : p ≠ G.depot := by
    intro heq; rw [heq, dist_self] at hp_min; linarith
  have hx_pos : 0 < G.xCoord idx.2 p := by
    obtain ⟨j', hj'⟩ := G.exists_xCoord_pos hp_ne
    exact lt_of_lt_of_le hj' (hx_max j')
  have hy_hi : G.yCoord idx.2 p ≤ G.xCoord idx.2 p * Real.tan (G.angPlus idx.2 / 2) := by
    have hle := hx_max (G.nextRay idx.2)
    rw [G.xCoord_nextRay] at hle
    set α := G.angPlus idx.2
    have hα0 : 0 < α / 2 := by have := G.angPlus_pos idx.2; linarith
    have hα1 : α / 2 < Real.pi / 2 := by have := G.angPlus_lt_pi idx.2; linarith
    have hsin_pos : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
    have hcos_pos : 0 < Real.cos (α / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
    have hsin2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      have h := Real.sin_two_mul (α / 2); rwa [show 2 * (α / 2) = α by ring] at h
    have hcos2 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have h := Real.cos_two_mul (α / 2); rw [show 2 * (α / 2) = α by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (α / 2)]
    rw [hsin2, hcos2] at hle
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', le_div_iff₀ hcos_pos]
    have hmul : 2 * Real.sin (α / 2) * (G.yCoord idx.2 p * Real.cos (α / 2)) ≤
        2 * Real.sin (α / 2) * (G.xCoord idx.2 p * Real.sin (α / 2)) := by
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hy_lo : -G.xCoord idx.2 p * Real.tan (G.angMinus idx.2 / 2) ≤ G.yCoord idx.2 p := by
    have hle := hx_max (G.prevRay idx.2)
    rw [G.xCoord_prevRay] at hle
    set α := G.angMinus idx.2
    have hα0 : 0 < α / 2 := by have := G.angMinus_pos idx.2; linarith
    have hα1 : α / 2 < Real.pi / 2 := by have := G.angMinus_lt_pi idx.2; linarith
    have hsin_pos : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
    have hcos_pos : 0 < Real.cos (α / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
    have hsin2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      have h := Real.sin_two_mul (α / 2); rwa [show 2 * (α / 2) = α by ring] at h
    have hcos2 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have h := Real.cos_two_mul (α / 2); rw [show 2 * (α / 2) = α by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (α / 2)]
    rw [hsin2, hcos2] at hle
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', div_le_iff₀ hcos_pos]
    have hmul : 2 * Real.sin (α / 2) * (-G.xCoord idx.2 p * Real.sin (α / 2)) ≤
        2 * Real.sin (α / 2) * (G.yCoord idx.2 p * Real.cos (α / 2)) := by
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hx_lo : G.xLo Dmin idx ≤ G.xCoord idx.2 p := by
    unfold xLo
    split_ifs with hi
    · let i' : Fin G.N1 := ⟨idx.1.1 - 1, by omega⟩
      have hle := hclosest (i', idx.2)
      have hsq : dist p (G.pt idx) ^ 2 ≤ dist p (G.pt (i', idx.2)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hle 2
      rw [G.dist_pt_sq_eq idx p, G.dist_pt_sq_eq (i', idx.2) p] at hsq
      have hrad_lt : G.rad i' < G.rad idx.1 :=
        G.rad_strictMono (show i' < idx.1 by simp [i', Fin.lt_def]; omega)
      nlinarith
    · set φ := max (G.angPlus idx.2) (G.angMinus idx.2) / 2
      have hφ0 : 0 < φ := by
        have := G.angPlus_pos idx.2; exact div_pos (lt_of_lt_of_le this (le_max_left _ _)) two_pos
      have hφ1 : φ < Real.pi / 2 := by
        have h1 := G.angPlus_lt_pi idx.2
        have h2 := G.angMinus_lt_pi idx.2
        have : max (G.angPlus idx.2) (G.angMinus idx.2) < Real.pi := max_lt h1 h2
        dsimp only [φ]; linarith
      have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
      have htan_mono1 : Real.tan (G.angPlus idx.2 / 2) ≤ Real.tan φ := by
        refine Real.strictMonoOn_tan.monotoneOn ?_ ?_ ?_
        · exact ⟨by have := G.angPlus_pos idx.2; linarith,
            by have := G.angPlus_lt_pi idx.2; linarith⟩
        · exact ⟨by linarith, hφ1⟩
        · exact div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
      have htan_mono2 : Real.tan (G.angMinus idx.2 / 2) ≤ Real.tan φ := by
        refine Real.strictMonoOn_tan.monotoneOn ?_ ?_ ?_
        · exact ⟨by have := G.angMinus_pos idx.2; linarith,
            by have := G.angMinus_lt_pi idx.2; linarith⟩
        · exact ⟨by linarith, hφ1⟩
        · exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
      have hy_abs : |G.yCoord idx.2 p| ≤ G.xCoord idx.2 p * Real.tan φ := by
        rw [abs_le]
        exact ⟨by nlinarith, by nlinarith⟩
      have hsq_xy := G.xCoord_sq_add_yCoord_sq idx.2 p
      have hy_sq : G.yCoord idx.2 p ^ 2 ≤ (G.xCoord idx.2 p * Real.tan φ) ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (mul_nonneg hx_pos.le
          (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hφ0.le hφ1.le))]
        exact hy_abs
      have hcos_sq : (Dmin * Real.cos φ) ^ 2 ≤ G.xCoord idx.2 p ^ 2 := by
        have h1 : Dmin ^ 2 ≤ G.xCoord idx.2 p ^ 2 + G.yCoord idx.2 p ^ 2 := by
          rw [hsq_xy]; exact pow_le_pow_left₀ hDmin.le hp_min 2
        have h2 : (G.xCoord idx.2 p ^ 2 + (G.xCoord idx.2 p * Real.tan φ) ^ 2) *
            Real.cos φ ^ 2 = G.xCoord idx.2 p ^ 2 := by
          rw [Real.tan_eq_sin_div_cos]
          have hsc := Real.sin_sq_add_cos_sq φ
          field_simp [hcos_pos.ne']
          nlinarith
        nlinarith [sq_nonneg (Real.cos φ)]
      nlinarith [mul_pos hDmin hcos_pos]
  have hx_hi : G.xCoord idx.2 p ≤ G.xHi Dmax idx := by
    unfold xHi
    refine le_min ?_ ?_
    · have hsq := G.xCoord_sq_add_yCoord_sq idx.2 p
      have hle : G.xCoord idx.2 p ^ 2 ≤ Dmax ^ 2 := by
        nlinarith [sq_nonneg (G.yCoord idx.2 p),
          pow_le_pow_left₀ dist_nonneg hp_max 2]
      nlinarith [le_trans hDmin.le (hp_min.trans hp_max)]
    · split_ifs with hi
      · let i' : Fin G.N1 := ⟨idx.1.1 + 1, hi⟩
        have hle := hclosest (i', idx.2)
        have hsq : dist p (G.pt idx) ^ 2 ≤ dist p (G.pt (i', idx.2)) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hle 2
        rw [G.dist_pt_sq_eq idx p, G.dist_pt_sq_eq (i', idx.2) p] at hsq
        have hrad_lt : G.rad idx.1 < G.rad i' :=
          G.rad_strictMono (show idx.1 < i' by simp [i', Fin.lt_def])
        nlinarith
      · have hsq := G.xCoord_sq_add_yCoord_sq idx.2 p
        have hle : G.xCoord idx.2 p ^ 2 ≤ Dmax ^ 2 := by
          nlinarith [sq_nonneg (G.yCoord idx.2 p),
            pow_le_pow_left₀ dist_nonneg hp_max 2]
        nlinarith [le_trans hDmin.le (hp_min.trans hp_max)]
  exact ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩


theorem exists_close_pt (G : PolarGrid) {Dmin Dmax ε C : ℝ}
    (hDmin : 0 < Dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hC : 1 ≤ C)
    (hDmax : Dmax ≤ C * Dmin)
    (hrad0 : G.rad ⟨0, G.hN1⟩ ≤ Dmin)
    (hrad_last : Dmax ≤ G.rad ⟨G.N1 - 1, by have := G.hN1; omega⟩)
    (hrad_step : ∀ (i : Fin G.N1) (hi : i.1 + 1 < G.N1),
      G.rad ⟨i.1 + 1, hi⟩ - G.rad i ≤ ε ^ 2 / 4 * Dmin)
    (hang_step : ∀ j : Fin G.N2, G.angPlus j ≤ ε ^ 2 / (4 * C))
    {p : Plane} (hp_min : Dmin ≤ dist p G.depot) (hp_max : dist p G.depot ≤ Dmax) :
    ∃ idx : Fin G.N1 × Fin G.N2, dist p (G.pt idx) ≤ ε ^ 2 * Dmin / 4 := by
  have hN1 := G.hN1
  have hN2 := G.hN2
  obtain ⟨θ, hθ0, hθ2, hp_eq⟩ := exists_polar_coords G.depot p
  set r := dist p G.depot
  -- 1. Closest radius `i` with `|r - G.rad i| ≤ (ε²/8) * Dmin`.
  have hex_i : ∃ i : Fin G.N1, |r - G.rad i| ≤ ε ^ 2 / 8 * Dmin := by
    let S : Finset (Fin G.N1) := Finset.univ.filter fun i => G.rad i ≤ r
    have hSne : S.Nonempty :=
      ⟨⟨0, G.hN1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrad0.trans hp_min⟩⟩
    let i₀ : Fin G.N1 := S.max' hSne
    have hi₀_le : G.rad i₀ ≤ r := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    by_cases hlast : i₀.1 + 1 < G.N1
    · have hi1_gt : r < G.rad ⟨i₀.1 + 1, hlast⟩ := by
        by_contra hle; push Not at hle
        have hmem : (⟨i₀.1 + 1, hlast⟩ : Fin G.N1) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hmax := Finset.le_max' S _ hmem
        have : i₀.1 + 1 ≤ i₀.1 := hmax
        omega
      have hstep := hrad_step i₀ hlast
      by_cases hmid : r - G.rad i₀ ≤ ε ^ 2 / 8 * Dmin
      · exact ⟨i₀, by rw [abs_of_nonneg (by linarith)]; exact hmid⟩
      · refine ⟨⟨i₀.1 + 1, hlast⟩, ?_⟩
        rw [abs_of_neg (by linarith)]
        linarith
    · have hi_eq : i₀ = ⟨G.N1 - 1, by omega⟩ := Fin.ext (by dsimp; have := i₀.2; omega)
      have hr_le : r ≤ G.rad i₀ := hp_max.trans (hi_eq ▸ hrad_last)
      exact ⟨i₀, by rw [show r - G.rad i₀ = 0 by linarith, abs_zero]; positivity⟩
  -- 2. Closest ray `j` with `1 - cos(θ - G.ang j) ≤ (ε² / (8C))² / 2`.
  have h2gap : ε ^ 2 / (4 * C) = 2 * (ε ^ 2 / (8 * C)) := by ring
  have hex_j : ∃ j : Fin G.N2, 1 - Real.cos (θ - G.ang j) ≤ (ε ^ 2 / (8 * C)) ^ 2 / 2 := by
    by_cases hlt0 : θ < G.ang ⟨0, by omega⟩
    · let jlast : Fin G.N2 := ⟨G.N2 - 1, by omega⟩
      have hgap : 2 * Real.pi - G.ang jlast + G.ang ⟨0, by omega⟩ ≤ ε ^ 2 / (4 * C) := by
        have h := hang_step jlast
        unfold angPlus at h
        have hnot : ¬ jlast.1 + 1 < G.N2 := by dsimp [jlast]; omega
        simpa [hnot] using h
      by_cases hhalf : G.ang ⟨0, by omega⟩ - θ ≤ ε ^ 2 / (8 * C)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have h1 := one_sub_cos_le_sq_div_two (θ - G.ang ⟨0, by omega⟩)
        have hsq : (θ - G.ang ⟨0, by omega⟩) ^ 2 ≤ (ε ^ 2 / (8 * C)) ^ 2 := by
          have ha : -(ε ^ 2 / (8 * C)) ≤ θ - G.ang ⟨0, by omega⟩ := by linarith
          have hb : θ - G.ang ⟨0, by omega⟩ ≤ 0 := by linarith
          nlinarith
        linarith
      · refine ⟨jlast, ?_⟩
        rw [← Real.cos_add_two_pi (θ - G.ang jlast)]
        have h1 := one_sub_cos_le_sq_div_two (θ - G.ang jlast + 2 * Real.pi)
        have hval : 0 ≤ θ - G.ang jlast + 2 * Real.pi ∧
            θ - G.ang jlast + 2 * Real.pi ≤ ε ^ 2 / (8 * C) := by
          constructor <;> linarith [G.ang_lt_two_pi jlast]
        have hsq : (θ - G.ang jlast + 2 * Real.pi) ^ 2 ≤ (ε ^ 2 / (8 * C)) ^ 2 := by nlinarith
        linarith
    · push Not at hlt0
      let S : Finset (Fin G.N2) := Finset.univ.filter fun j => G.ang j ≤ θ
      have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
      let j₀ : Fin G.N2 := S.max' hSne
      have hj₀_le : G.ang j₀ ≤ θ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hgap := hang_step j₀
      by_cases hclose : θ - G.ang j₀ ≤ ε ^ 2 / (8 * C)
      · refine ⟨j₀, ?_⟩
        have h1 := one_sub_cos_le_sq_div_two (θ - G.ang j₀)
        have hsq : (θ - G.ang j₀) ^ 2 ≤ (ε ^ 2 / (8 * C)) ^ 2 := by nlinarith
        linarith
      · refine ⟨G.nextRay j₀, ?_⟩
        by_cases hlast : j₀.1 + 1 < G.N2
        · have hj1_gt : θ < G.ang ⟨j₀.1 + 1, hlast⟩ := by
            by_contra hle; push Not at hle
            have hmem : (⟨j₀.1 + 1, hlast⟩ : Fin G.N2) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            have hmax := Finset.le_max' S _ hmem
            have : j₀.1 + 1 ≤ j₀.1 := hmax
            omega
          unfold angPlus at hgap
          simp only [hlast, ↓reduceDIte] at hgap
          have hnxt : G.nextRay j₀ = ⟨j₀.1 + 1, hlast⟩ :=
            Fin.ext (by dsimp [nextRay]; exact Nat.mod_eq_of_lt hlast)
          rw [hnxt]
          have h1 := one_sub_cos_le_sq_div_two (θ - G.ang ⟨j₀.1 + 1, hlast⟩)
          have hsq : (θ - G.ang ⟨j₀.1 + 1, hlast⟩) ^ 2 ≤ (ε ^ 2 / (8 * C)) ^ 2 := by
            have ha : -(ε ^ 2 / (8 * C)) ≤ θ - G.ang ⟨j₀.1 + 1, hlast⟩ := by linarith
            have hb : θ - G.ang ⟨j₀.1 + 1, hlast⟩ ≤ 0 := by linarith
            nlinarith
          linarith
        · unfold angPlus at hgap
          simp only [hlast, ↓reduceDIte] at hgap
          have hnxt : G.nextRay j₀ = ⟨0, by omega⟩ := Fin.ext (by
            dsimp [nextRay]
            have : j₀.1 + 1 = G.N2 := by omega
            rw [this, Nat.mod_self])
          rw [hnxt, ← Real.cos_sub_two_pi (θ - G.ang ⟨0, by omega⟩)]
          have h1 := one_sub_cos_le_sq_div_two (θ - G.ang ⟨0, by omega⟩ - 2 * Real.pi)
          have hsq : (θ - G.ang ⟨0, by omega⟩ - 2 * Real.pi) ^ 2 ≤ (ε ^ 2 / (8 * C)) ^ 2 := by
            have ha : -(ε ^ 2 / (8 * C)) ≤ θ - G.ang ⟨0, by omega⟩ - 2 * Real.pi := by linarith
            have hb : θ - G.ang ⟨0, by omega⟩ - 2 * Real.pi ≤ 0 := by
              linarith [G.ang_nonneg ⟨0, by omega⟩]
            nlinarith
          linarith
  obtain ⟨i, hi⟩ := hex_i
  obtain ⟨j, hj⟩ := hex_j
  refine ⟨(i, j), ?_⟩
  have hsq : dist p (G.pt (i, j)) ^ 2 ≤ (ε ^ 2 * Dmin / 4) ^ 2 := by
    rw [hp_eq, pt, dist_polarPoint_sq]
    have hrad_le : G.rad i ≤ (C + 1 / 8) * Dmin := by
      have h1 : G.rad i - r ≤ ε ^ 2 / 8 * Dmin := by linarith [(abs_le.mp hi).1]
      have h2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have hr_le : r ≤ C * Dmin := hp_max.trans hDmax
    have hprod_le : r * G.rad i ≤ (9 / 8) * C ^ 2 * Dmin ^ 2 := by
      have h1 : r * G.rad i ≤ (C * Dmin) * ((C + 1 / 8) * Dmin) :=
        mul_le_mul hr_le hrad_le (G.rad_pos i).le (by positivity)
      have h2 : C + 1 / 8 ≤ (9 / 8) * C := by linarith
      nlinarith [sq_nonneg Dmin]
    have hterm1 : (r - G.rad i) ^ 2 ≤ (ε ^ 2 / 8 * Dmin) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 / 8 * Dmin)]
      exact hi
    have hterm2 : 2 * r * G.rad i * (1 - Real.cos (θ - G.ang j)) ≤
        (9 / 8) * (ε ^ 2 / 8 * Dmin) ^ 2 := by
      have hr_nn : 0 ≤ r := dist_nonneg
      have hrad_nn : 0 ≤ G.rad i := (G.rad_pos i).le
      have hpos_r : 0 ≤ 2 * r * G.rad i := by positivity
      have h1 : 2 * r * G.rad i * (1 - Real.cos (θ - G.ang j)) ≤
          2 * ((9 / 8) * C ^ 2 * Dmin ^ 2) * ((ε ^ 2 / (8 * C)) ^ 2 / 2) := by
        have hstep1 := mul_le_mul_of_nonneg_left hj hpos_r
        have hstep2 : 2 * r * G.rad i * ((ε ^ 2 / (8 * C)) ^ 2 / 2) ≤
            2 * ((9 / 8) * C ^ 2 * Dmin ^ 2) * ((ε ^ 2 / (8 * C)) ^ 2 / 2) := by
          have : 0 ≤ (ε ^ 2 / (8 * C)) ^ 2 / 2 := by positivity
          nlinarith
        exact hstep1.trans hstep2
      have h2 : 2 * ((9 / 8) * C ^ 2 * Dmin ^ 2) * ((ε ^ 2 / (8 * C)) ^ 2 / 2) =
          (9 / 8) * (ε ^ 2 / 8 * Dmin) ^ 2 := by
        have hCne : C ≠ 0 := by linarith
        field_simp [hCne]
      linarith
    have hsum : (ε ^ 2 / 8 * Dmin) ^ 2 + (9 / 8) * (ε ^ 2 / 8 * Dmin) ^ 2 ≤
        (ε ^ 2 * Dmin / 4) ^ 2 := by
      have hnn : 0 ≤ (ε ^ 2 * Dmin) ^ 2 := by positivity
      nlinarith
    linarith
  nlinarith [dist_nonneg (x := p) (y := G.pt (i, j)),
    show (0 : ℝ) ≤ ε ^ 2 * Dmin / 4 by positivity]

/-- Lexicographic closest center index in `G` for any point `p : Plane`. -/
noncomputable def closestIdx (G : PolarGrid) (p : Plane) : Fin G.N1 × Fin G.N2 :=
  have hne : (Finset.univ : Finset (Fin G.N1 × Fin G.N2)).Nonempty :=
    ⟨(⟨0, G.hN1⟩, ⟨0, by have := G.hN2; omega⟩), Finset.mem_univ _⟩
  (Finset.exists_min_image Finset.univ (fun idx => dist p (G.pt idx)) hne).choose

theorem dist_closestIdx_le (G : PolarGrid) (p : Plane) (idx : Fin G.N1 × Fin G.N2) :
    dist p (G.pt (G.closestIdx p)) ≤ dist p (G.pt idx) := by
  have hne : (Finset.univ : Finset (Fin G.N1 × Fin G.N2)).Nonempty :=
    ⟨(⟨0, G.hN1⟩, ⟨0, by have := G.hN2; omega⟩), Finset.mem_univ _⟩
  exact (Finset.exists_min_image Finset.univ (fun idx => dist p (G.pt idx)) hne).choose_spec.2
    idx (Finset.mem_univ idx)

end PolarGrid


end Papers.arxiv_2209_05520
