module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Quadratic PML Damping Profile (Sections 3.1, 4.1 & Appendix A.1)

Formalization of the quadratic Perfectly Matching Layer (PML) damping profile $\beta_z(z)$ from
Sections 3.1, 4.1, and Appendix A.1 of Ravelo, Peixoto, and
Schreiber (`arXiv:2211.00084`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_00084.pmlDamping1D`, `Papers.arxiv_2211_00084.pmlDamping1D_def`:
  quadratic PML damping function $\beta_z$ clamped to $\beta_0$ outside $[a, b]$ and vanishing
  on the physical interior $[a + \delta, b - \delta]$.
* `Papers.arxiv_2211_00084.pmlDamping1D_eq_clamped`,
  `Papers.arxiv_2211_00084.continuous_pmlDamping1D`,
  `Papers.arxiv_2211_00084.pmlDamping1D_nonneg`,
  `Papers.arxiv_2211_00084.pmlDamping1D_le`.
* `Papers.arxiv_2211_00084.pmlDamping1D_le_sub_div`,
  `Papers.arxiv_2211_00084.pmlDamping1D_at_left_grid`,
  `Papers.arxiv_2211_00084.pmlDamping1D_at_right_grid`:
  inset bound and exact values at half-cell grid offset $h = \Delta x / 2$ matching Section 4.1.
* `Papers.arxiv_2211_00084.pmlDamping1D_eq_infDist`:
  geometric equivalence with the distance-function formula in Appendix A.1 via `Metric.infDist`.

## Source correspondence

* `manuscript_Faber_polynomials.tex`:
  - Section 3.1 (ll. 404–408): `pmlDamping1D`, `pmlDamping1D_eq_clamped`,
    `continuous_pmlDamping1D`, `pmlDamping1D_nonneg`, `pmlDamping1D_le`.
  - Section 4.1 (`\label{eq_bound_eigen_real}`, ll. 657–661): `pmlDamping1D_le_sub_div`,
    `pmlDamping1D_at_left_grid`, `pmlDamping1D_at_right_grid`.
  - Appendix A.1 (ll. 1172–1180): `pmlDamping1D_eq_infDist`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_00084

/-! ### Quadratic PML damping profile -/

section PMLDamping

/-- Quadratic PML damping profile `β_z(z)` on an interval `[a, b]` with PML thickness `δ` and
absorption magnitude `β₀`, clamped to `β₀` outside `[a, b]` and vanishing on the physical
interior `[a + δ, b - δ]`. -/
def pmlDamping1D (a b δ β₀ z : ℝ) : ℝ :=
  if z ≤ a then β₀
  else if z < a + δ then β₀ * ((a + δ - z) / δ) ^ 2
  else if z ≤ b - δ then 0
  else if z < b then β₀ * ((z - (b - δ)) / δ) ^ 2
  else β₀

/-- Definitional expansion of `pmlDamping1D`. -/
theorem pmlDamping1D_def (a b δ β₀ z : ℝ) :
    pmlDamping1D a b δ β₀ z =
      if z ≤ a then β₀
      else if z < a + δ then β₀ * ((a + δ - z) / δ) ^ 2
      else if z ≤ b - δ then 0
      else if z < b then β₀ * ((z - (b - δ)) / δ) ^ 2
      else β₀ := rfl

/-- Evaluation of `pmlDamping1D` on or to the left of `a`. -/
theorem pmlDamping1D_of_le_left {a b δ β₀ z : ℝ} (hz : z ≤ a) :
    pmlDamping1D a b δ β₀ z = β₀ := by
  simp [pmlDamping1D, hz]

/-- Evaluation of `pmlDamping1D` in the left absorbing layer `(a, a + δ)`. -/
theorem pmlDamping1D_of_mem_leftLayer {a b δ β₀ z : ℝ} (ha : a < z) (had : z < a + δ) :
    pmlDamping1D a b δ β₀ z = β₀ * ((a + δ - z) / δ) ^ 2 := by
  simp [pmlDamping1D, not_le.mpr ha, had]

/-- `pmlDamping1D` vanishes on the physical interior `[a + δ, b - δ]`. -/
theorem pmlDamping1D_of_mem_interior {a b δ β₀ z : ℝ} (hδ : 0 < δ)
    (h1 : a + δ ≤ z) (h2 : z ≤ b - δ) :
    pmlDamping1D a b δ β₀ z = 0 := by
  have ha : ¬ z ≤ a := by linarith
  have had : ¬ z < a + δ := not_lt.mpr h1
  simp [pmlDamping1D, ha, had, h2]

/-- Evaluation of `pmlDamping1D` in the right absorbing layer `(b - δ, b)`. -/
theorem pmlDamping1D_of_mem_rightLayer {a b δ β₀ z : ℝ}
    (had : a + δ ≤ b - δ) (hbd : b - δ < z) (hb : z < b) :
    pmlDamping1D a b δ β₀ z = β₀ * ((z - (b - δ)) / δ) ^ 2 := by
  have ha : ¬ z ≤ a := by linarith
  have h1 : ¬ z < a + δ := by linarith
  have h2 : ¬ z ≤ b - δ := not_le.mpr hbd
  simp [pmlDamping1D, ha, h1, h2, hb]

/-- Evaluation of `pmlDamping1D` on or to the right of `b`. -/
theorem pmlDamping1D_of_right_le {a b δ β₀ z : ℝ} (hδ : 0 < δ)
    (had : a + δ ≤ b - δ) (hb : b ≤ z) :
    pmlDamping1D a b δ β₀ z = β₀ := by
  have ha : ¬ z ≤ a := by linarith
  have h1 : ¬ z < a + δ := by linarith
  have h2 : ¬ z ≤ b - δ := by linarith
  have hb' : ¬ z < b := not_lt.mpr hb
  simp [pmlDamping1D, ha, h1, h2, hb']

/-- At the left outer boundary `z = a`, `pmlDamping1D` equals `β₀`. -/
theorem pmlDamping1D_left (a b δ β₀ : ℝ) : pmlDamping1D a b δ β₀ a = β₀ :=
  pmlDamping1D_of_le_left le_rfl

/-- At the right outer boundary `z = b`, `pmlDamping1D` equals `β₀`. -/
theorem pmlDamping1D_right {a b δ β₀ : ℝ} (hδ : 0 < δ) (had : a + δ ≤ b - δ) :
    pmlDamping1D a b δ β₀ b = β₀ :=
  pmlDamping1D_of_right_le hδ had le_rfl

/-- Clamped `min`/`max` representation of `pmlDamping1D`. -/
theorem pmlDamping1D_eq_clamped {a b δ β₀ : ℝ} (hδ : 0 < δ) (had : a + δ ≤ b - δ) (z : ℝ) :
    pmlDamping1D a b δ β₀ z =
      β₀ * (min δ (max (a + δ - z) (max 0 (z - (b - δ)))) / δ) ^ 2 := by
  by_cases hza : z ≤ a
  · rw [pmlDamping1D_of_le_left hza]
    have hmax1 : max (0 : ℝ) (z - (b - δ)) = 0 := max_eq_left (by linarith)
    have hmax2 : max (a + δ - z) 0 = a + δ - z := max_eq_left (by linarith)
    have hmin : min δ (a + δ - z) = δ := min_eq_left (by linarith)
    rw [hmax1, hmax2, hmin, div_self hδ.ne', one_pow, mul_one]
  · push Not at hza
    by_cases hzad : z < a + δ
    · rw [pmlDamping1D_of_mem_leftLayer hza hzad]
      have hmax1 : max (0 : ℝ) (z - (b - δ)) = 0 := max_eq_left (by linarith)
      have hmax2 : max (a + δ - z) 0 = a + δ - z := max_eq_left (by linarith)
      have hmin : min δ (a + δ - z) = a + δ - z := min_eq_right (by linarith)
      rw [hmax1, hmax2, hmin]
    · push Not at hzad
      by_cases hzbd : z ≤ b - δ
      · rw [pmlDamping1D_of_mem_interior hδ hzad hzbd]
        have hmax1 : max (0 : ℝ) (z - (b - δ)) = 0 := max_eq_left (by linarith)
        have hmax2 : max (a + δ - z) 0 = 0 := max_eq_right (by linarith)
        have hmin : min δ (0 : ℝ) = 0 := min_eq_right hδ.le
        rw [hmax1, hmax2, hmin, zero_div, sq, mul_zero, mul_zero]
      · push Not at hzbd
        by_cases hzb : z < b
        · rw [pmlDamping1D_of_mem_rightLayer had hzbd hzb]
          have hmax1 : max (0 : ℝ) (z - (b - δ)) = z - (b - δ) := max_eq_right (by linarith)
          have hmax2 : max (a + δ - z) (z - (b - δ)) = z - (b - δ) := max_eq_right (by linarith)
          have hmin : min δ (z - (b - δ)) = z - (b - δ) := min_eq_right (by linarith)
          rw [hmax1, hmax2, hmin]
        · push Not at hzb
          rw [pmlDamping1D_of_right_le hδ had hzb]
          have hmax1 : max (0 : ℝ) (z - (b - δ)) = z - (b - δ) := max_eq_right (by linarith)
          have hmax2 : max (a + δ - z) (z - (b - δ)) = z - (b - δ) := max_eq_right (by linarith)
          have hmin : min δ (z - (b - δ)) = δ := min_eq_left (by linarith)
          rw [hmax1, hmax2, hmin, div_self hδ.ne', one_pow, mul_one]

/-- `pmlDamping1D` is continuous on `ℝ` whenever `0 < δ` and `a + δ ≤ b - δ`. -/
theorem continuous_pmlDamping1D {a b δ β₀ : ℝ} (hδ : 0 < δ) (had : a + δ ≤ b - δ) :
    Continuous (pmlDamping1D a b δ β₀) := by
  have hfn : pmlDamping1D a b δ β₀ =
      fun z ↦ β₀ * (min δ (max (a + δ - z) (max 0 (z - (b - δ)))) / δ) ^ 2 :=
    funext (pmlDamping1D_eq_clamped hδ had)
  rw [hfn]
  fun_prop

/-- `pmlDamping1D` is nonnegative whenever `0 ≤ β₀`. -/
theorem pmlDamping1D_nonneg {a b δ β₀ : ℝ} (hβ : 0 ≤ β₀) (z : ℝ) :
    0 ≤ pmlDamping1D a b δ β₀ z := by
  rw [pmlDamping1D_def]
  split_ifs <;> positivity

/-- `pmlDamping1D` is bounded above by `β₀` when `0 ≤ β₀`, `0 < δ`, and `a + δ ≤ b - δ`. -/
theorem pmlDamping1D_le {a b δ β₀ : ℝ} (hβ : 0 ≤ β₀) (hδ : 0 < δ)
    (had : a + δ ≤ b - δ) (z : ℝ) :
    pmlDamping1D a b δ β₀ z ≤ β₀ := by
  rw [pmlDamping1D_eq_clamped hδ had]
  have hnum_nonneg : 0 ≤ min δ (max (a + δ - z) (max 0 (z - (b - δ)))) :=
    le_min hδ.le (le_max_of_le_right (le_max_left _ _))
  have hnum_le : min δ (max (a + δ - z) (max 0 (z - (b - δ)))) ≤ δ := min_le_left _ _
  have hdiv : min δ (max (a + δ - z) (max 0 (z - (b - δ)))) / δ ≤ 1 :=
    (div_le_one hδ).mpr hnum_le
  have hsq : (min δ (max (a + δ - z) (max 0 (z - (b - δ)))) / δ) ^ 2 ≤ 1 := by
    nlinarith [div_nonneg hnum_nonneg hδ.le]
  nlinarith

/-- On the inset interval `[a + h, b - h]` (`h ≤ δ`), `pmlDamping1D` is bounded above by
`β₀ * ((δ - h) / δ) ^ 2` (in particular at half-cell offset `h = Δx / 2`). -/
theorem pmlDamping1D_le_sub_div {a b δ β₀ h : ℝ} (hβ : 0 ≤ β₀) (hδ : 0 < δ)
    (had : a + δ ≤ b - δ) (hhδ : h ≤ δ)
    {z : ℝ} (hz : z ∈ Set.Icc (a + h) (b - h)) :
    pmlDamping1D a b δ β₀ z ≤ β₀ * ((δ - h) / δ) ^ 2 := by
  rw [pmlDamping1D_eq_clamped hδ had]
  have h1 : a + δ - z ≤ δ - h := by linarith [hz.1]
  have h2 : z - (b - δ) ≤ δ - h := by linarith [hz.2]
  have h0 : (0 : ℝ) ≤ δ - h := sub_nonneg.mpr hhδ
  have hmax : max (a + δ - z) (max 0 (z - (b - δ))) ≤ δ - h :=
    max_le h1 (max_le h0 h2)
  have hmin_nonneg : 0 ≤ min δ (max (a + δ - z) (max 0 (z - (b - δ)))) :=
    le_min hδ.le (le_max_of_le_right (le_max_left _ _))
  have hmin_le : min δ (max (a + δ - z) (max 0 (z - (b - δ)))) ≤ δ - h :=
    (min_le_right _ _).trans hmax
  have hdiv_nonneg : 0 ≤ min δ (max (a + δ - z) (max 0 (z - (b - δ)))) / δ :=
    div_nonneg hmin_nonneg hδ.le
  have hdiv_le : min δ (max (a + δ - z) (max 0 (z - (b - δ)))) / δ ≤ (δ - h) / δ :=
    div_le_div_of_nonneg_right hmin_le hδ.le
  have hsq : (min δ (max (a + δ - z) (max 0 (z - (b - δ)))) / δ) ^ 2 ≤ ((δ - h) / δ) ^ 2 := by
    nlinarith
  exact mul_le_mul_of_nonneg_left hsq hβ

/-- Exact value of `pmlDamping1D` at the left interior grid point `a + h` (`0 < h < δ`). -/
theorem pmlDamping1D_at_left_grid {a b δ β₀ h : ℝ} (hh0 : 0 < h) (hhδ : h < δ) :
    pmlDamping1D a b δ β₀ (a + h) = β₀ * ((δ - h) / δ) ^ 2 := by
  rw [pmlDamping1D_of_mem_leftLayer (by linarith) (by linarith)]
  ring_nf

/-- Exact value of `pmlDamping1D` at the right interior grid point `b - h` (`0 < h < δ`). -/
theorem pmlDamping1D_at_right_grid {a b δ β₀ h : ℝ} (had : a + δ ≤ b - δ)
    (hh0 : 0 < h) (hhδ : h < δ) :
    pmlDamping1D a b δ β₀ (b - h) = β₀ * ((δ - h) / δ) ^ 2 := by
  rw [pmlDamping1D_of_mem_rightLayer had (by linarith) (by linarith)]
  ring_nf

private theorem infDist_frontier_Icc_eq {a b z : ℝ} (hab : a ≤ b) :
    Metric.infDist z (frontier (Set.Icc a b)) = min |z - a| |z - b| := by
  rw [frontier_Icc hab]
  have hne : ({a, b} : Set ℝ).Nonempty := ⟨a, Set.mem_insert a {b}⟩
  apply le_antisymm
  · exact le_min (Metric.infDist_le_dist_of_mem (Set.mem_insert a {b}))
      (Metric.infDist_le_dist_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton b)))
  · rw [Metric.le_infDist hne]
    intro y hy
    rcases hy with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem infDist_Icc_eq {c d z : ℝ} (hcd : c ≤ d) :
    Metric.infDist z (Set.Icc c d) = max 0 (max (c - z) (z - d)) := by
  have hne : (Set.Icc c d).Nonempty := ⟨c, Set.left_mem_Icc.mpr hcd⟩
  by_cases hzc : z ≤ c
  · have hmax1 : max (c - z) (z - d) = c - z := max_eq_left (by linarith)
    have hmax2 : max 0 (c - z) = c - z := max_eq_right (by linarith)
    rw [hmax1, hmax2]
    apply le_antisymm
    · have hd : dist z c = c - z := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hzc), neg_sub]
      calc
        Metric.infDist z (Set.Icc c d) ≤ dist z c :=
          Metric.infDist_le_dist_of_mem (Set.left_mem_Icc.mpr hcd)
        _ = c - z := hd
    · rw [Metric.le_infDist hne]
      intro y hy
      rw [Real.dist_eq]
      exact le_trans (by linarith [hy.1]) (le_abs_self (y - z) |>.trans (by rw [abs_sub_comm]))
  · push Not at hzc
    by_cases hzd : z ≤ d
    · have hmem : z ∈ Set.Icc c d := ⟨hzc.le, hzd⟩
      have hmax1 : max (c - z) (z - d) ≤ 0 := max_le (by linarith) (by linarith)
      have hmax2 : max 0 (max (c - z) (z - d)) = 0 := max_eq_left hmax1
      rw [hmax2, Metric.infDist_zero_of_mem hmem]
    · push Not at hzd
      have hmax1 : max (c - z) (z - d) = z - d := max_eq_right (by linarith)
      have hmax2 : max 0 (z - d) = z - d := max_eq_right (by linarith)
      rw [hmax1, hmax2]
      apply le_antisymm
      · have hd : dist z d = z - d := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hzd)]
        calc
          Metric.infDist z (Set.Icc c d) ≤ dist z d :=
            Metric.infDist_le_dist_of_mem (Set.right_mem_Icc.mpr hcd)
          _ = z - d := hd
      · rw [Metric.le_infDist hne]
        intro y hy
        rw [Real.dist_eq]
        exact le_trans (by linarith [hy.2]) (le_abs_self (z - y))

/-- Geometric distance representation of `pmlDamping1D` on `[a, b]` in terms of the boundary
distance `Metric.infDist z (frontier (Set.Icc a b))` and interior distance
`Metric.infDist z (Set.Icc (a + δ) (b - δ))`. -/
theorem pmlDamping1D_eq_infDist {a b δ β₀ z : ℝ} (hδ : 0 < δ) (had : a + δ ≤ b - δ)
    (hz : z ∈ Set.Icc a b) :
    pmlDamping1D a b δ β₀ z =
      if δ < Metric.infDist z (frontier (Set.Icc a b)) then 0
      else β₀ * (Metric.infDist z (Set.Icc (a + δ) (b - δ)) / δ) ^ 2 := by
  have hab : a ≤ b := by linarith
  rw [infDist_frontier_Icc_eq hab, infDist_Icc_eq had,
    abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonpos (sub_nonpos.mpr hz.2), neg_sub]
  by_cases hlt : δ < min (z - a) (b - z)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hlt).elim)]
    rw [lt_min_iff] at hlt
    exact pmlDamping1D_of_mem_interior hδ (by linarith [hlt.1]) (by linarith [hlt.2])
  · rw [ite_eq_right_iff.mpr (fun hy ↦ (hlt hy).elim)]
    rw [not_lt, min_le_iff] at hlt
    rw [pmlDamping1D_eq_clamped hδ had]
    rcases hlt with h1 | h2
    · have hle : max (a + δ - z) (max 0 (z - (b - δ))) ≤ δ :=
        max_le (by linarith [hz.1]) (max_le hδ.le (by linarith))
      have hmax0 : max (0 : ℝ) (z - (b - δ)) = 0 := max_eq_left (by linarith)
      have hmax1 : max (a + δ - z) (0 : ℝ) = a + δ - z := max_eq_left (by linarith)
      have hmax2 : max (0 : ℝ) (a + δ - z) = a + δ - z := max_eq_right (by linarith)
      have hmax3 : max (a + δ - z) (z - (b - δ)) = a + δ - z := max_eq_left (by linarith)
      rw [min_eq_right hle, hmax0, hmax1, hmax3, hmax2]
    · have hle : max (a + δ - z) (max 0 (z - (b - δ))) ≤ δ :=
        max_le (by linarith) (max_le hδ.le (by linarith [hz.2]))
      have hmax0 : max (0 : ℝ) (z - (b - δ)) = z - (b - δ) := max_eq_right (by linarith)
      have hmax1 : max (a + δ - z) (z - (b - δ)) = z - (b - δ) := max_eq_right (by linarith)
      have hmax2 : max (0 : ℝ) (z - (b - δ)) = z - (b - δ) := max_eq_right (by linarith)
      rw [min_eq_right hle, hmax0, hmax1, hmax2]

end PMLDamping

end Papers.arxiv_2211_00084
