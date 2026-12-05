module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.RectanglePeeling
public import Papers.arxiv_2212_02700.RationalIdentityDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Grid-Family Generating Series and Cone-Parameter Telescoping Helpers

This module bridges the rectangular chain grids (`RectChainGrid 5 n`) of Sections 2–3 with the
formal generating series (`segSeries`, `coneSeries`) and closed rational forms (`coneRat`,
`openSegRat`, `closedSegRat`) of Section 4 of `arXiv:2212.02700`.

## Main declarations

- `Papers.arxiv_2212_02700.gridFamilySeries`, `Papers.arxiv_2212_02700.coeff_gridFamilySeries`,
  `Papers.arxiv_2212_02700.gridFamilySeries_eq_segSeries`.
- `Papers.arxiv_2212_02700.segSeries_congr_bij`, `Papers.arxiv_2212_02700.paramIdx`,
  `Papers.arxiv_2212_02700.segSeries_param_shift`.
- `Papers.arxiv_2212_02700.toK6_segSeries_param_open`,
  `Papers.arxiv_2212_02700.toK6_segSeries_param_closed`,
  `Papers.arxiv_2212_02700.toK6_gapSeries_param`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Section 4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02700

/-! ### Generating series of a graded family of `RectChainGrid 5 n` grids -/

/-- Index finset of all grid entries `(g, (r, s))` across a finite collection `P n` of grids. -/
def gridFamilyIdx {α : ℕ → Type*}
    (P : ∀ n, Finset (α n)) (H M : ∀ n, α n → ℕ) (n : ℕ) :
    Finset (Σ g : {x // x ∈ P n}, Fin (H n g.1) × Fin (M n g.1)) :=
  (P n).attach.sigma fun _ ↦ Finset.univ

/-- Formal generating series of a graded family of `RectChainGrid 5 n` grids. -/
noncomputable def gridFamilySeries {α : ℕ → Type*}
    (P : ∀ n, Finset (α n)) (H M : ∀ n, α n → ℕ)
    (G : ∀ n (g : α n), g ∈ P n → RectChainGrid 5 n (H n g) (M n g)) : PS6 :=
  gradedSeries (gridFamilyIdx P H M) fun n x ↦ (G n x.1.1 x.1.2).grid x.2.1 x.2.2

/-- The coefficient of `a.gapTuple` in `gridFamilySeries P H M G` counts how many grids in `P n`
contain `a` in their support. -/
theorem coeff_gridFamilySeries {α : ℕ → Type*}
    (P : ∀ n, Finset (α n)) (H M : ∀ n, α n → ℕ)
    (G : ∀ n (g : α n), g ∈ P n → RectChainGrid 5 n (H n g) (M n g))
    (n : ℕ) (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp a.gapTuple) (gridFamilySeries P H M G) =
      (((P n).attach.filter fun g ↦ a ∈ (G n g.1 g.2).support).card : ℤ) := by
  rw [gridFamilySeries, coeff_gradedSeries_gapTuple]
  congr 1
  apply Finset.card_bij (fun x _ ↦ x.1)
  · intro x hx
    simp only [Finset.mem_filter, gridFamilyIdx, Finset.mem_sigma, Finset.mem_attach,
      Finset.mem_univ, and_self, true_and] at hx ⊢
    exact Finset.mem_map.mpr ⟨x.2, Finset.mem_univ _, hx⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    simp only [Finset.mem_filter] at hx₁ hx₂
    cases x₁ with
    | mk g₁ p₁ =>
      cases x₂ with
      | mk g₂ p₂ =>
        dsimp only at hEq
        subst hEq
        congr 1
        exact (G n g₁.1 g₁.2).injective (hx₁.2.trans hx₂.2.symm)
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hg
    rw [RectChainGrid.mem_support] at hg
    rcases hg with ⟨p, hp⟩
    refine ⟨⟨g, p⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, gridFamilyIdx, Finset.mem_sigma, Finset.mem_attach,
      Finset.mem_univ, and_self, true_and]
    exact hp

/-- Rewrite `gridFamilySeries` as a `segSeries` over `(grid, row)` pairs with range `M n g`. -/
theorem gridFamilySeries_eq_segSeries {α : ℕ → Type*}
    (P : ∀ n, Finset (α n)) (H M : ∀ n, α n → ℕ)
    (G : ∀ n (g : α n), g ∈ P n → RectChainGrid 5 n (H n g) (M n g)) :
    gridFamilySeries P H M G =
      segSeries
        (fun n ↦ (P n).attach.sigma fun g ↦ (Finset.univ : Finset (Fin (H n g.1))))
        (fun n x ↦ M n x.1.1)
        (fun n x s ↦
          if hs : s < M n x.1.1 then ((G n x.1.1 x.1.2).grid x.2 ⟨s, hs⟩).gapTuple else 0) := by
  ext e
  let n := ∑ c : Fin 6, e c
  change MvPowerSeries.coeff e
      (∑ x ∈ gridFamilyIdx P H M n,
        monPS ((G n x.1.1 x.1.2).grid x.2.1 x.2.2).gapTuple) =
    MvPowerSeries.coeff e
      (∑ x ∈ (P n).attach.sigma fun g ↦ (Finset.univ : Finset (Fin (H n g.1))),
        ∑ s ∈ Finset.range (M n x.1.1),
          monPS (if hs : s < M n x.1.1 then
            ((G n x.1.1 x.1.2).grid x.2 ⟨s, hs⟩).gapTuple else 0))
  congr 1
  simp only [gridFamilyIdx, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro r _
  have hEq : (∑ y : Fin (M n g.1), monPS ((G n g.1 g.2).grid (r, y).1 (r, y).2).gapTuple) =
      ∑ y : Fin (M n g.1),
        (if hs : y.val < M n g.1 then
          monPS ((G n g.1 g.2).grid r ⟨y.val, hs⟩).gapTuple else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    simp [y.isLt]
  rw [hEq, Fin.sum_univ_eq_sum_range (fun s ↦
    if hs : s < M n g.1 then monPS ((G n g.1 g.2).grid r ⟨s, hs⟩).gapTuple else 0)]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  simp only [hs, ↓reduceDIte]

/-! ### Bijective reindexing and coordinate shifting for `segSeries` -/

/-- Reindexing `segSeries` along a degree-preserving bijection of parameter sets. -/
theorem segSeries_congr_bij {α β : ℕ → Type*}
    (P : ∀ n, Finset (α n)) (Q : ∀ n, Finset (β n))
    (ℓ₁ : ∀ n, α n → ℕ) (ℓ₂ : ∀ n, β n → ℕ)
    (g₁ : ∀ n, α n → ℕ → Fin 6 → ℕ) (g₂ : ∀ n, β n → ℕ → Fin 6 → ℕ)
    (φ : ∀ n, (x : α n) → x ∈ P n → β n)
    (hmem : ∀ n x hx, φ n x hx ∈ Q n)
    (hinj : ∀ n x₁ hx₁ x₂ hx₂, φ n x₁ hx₁ = φ n x₂ hx₂ → x₁ = x₂)
    (hsurj : ∀ n, ∀ y ∈ Q n, ∃ x hx, φ n x hx = y)
    (hℓ : ∀ n x hx, ℓ₁ n x = ℓ₂ n (φ n x hx))
    (hg : ∀ n x hx, ∀ s < ℓ₁ n x, g₁ n x s = g₂ n (φ n x hx) s) :
    segSeries P ℓ₁ g₁ = segSeries Q ℓ₂ g₂ := by
  ext e
  let n := ∑ c : Fin 6, e c
  change MvPowerSeries.coeff e (∑ x ∈ P n, ∑ s ∈ Finset.range (ℓ₁ n x), monPS (g₁ n x s)) =
    MvPowerSeries.coeff e (∑ y ∈ Q n, ∑ s ∈ Finset.range (ℓ₂ n y), monPS (g₂ n y s))
  congr 1
  refine Finset.sum_bij (φ n) (hmem n) (hinj n) (hsurj n) ?_
  intro x hx
  rw [hℓ n x hx]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range, ← hℓ n x hx] at hs
  rw [hg n x hx s hs]

/-- Congruence of `segSeries` when `ℓ` and `g` agree on all in-range indices. -/
theorem segSeries_congr {α : ℕ → Type*} (P : ∀ n, Finset (α n))
    (ℓ₁ ℓ₂ : ∀ n, α n → ℕ)
    (g₁ g₂ : ∀ n, α n → ℕ → Fin 6 → ℕ)
    (hℓ : ∀ n, ∀ x ∈ P n, ℓ₁ n x = ℓ₂ n x)
    (hg : ∀ n, ∀ x ∈ P n, ∀ s < ℓ₁ n x, g₁ n x s = g₂ n x s) :
    segSeries P ℓ₁ g₁ = segSeries P ℓ₂ g₂ :=
  segSeries_congr_bij P P ℓ₁ ℓ₂ g₁ g₂ (fun _ x _ ↦ x) (fun _ _ hx ↦ hx)
    (fun _ _ _ _ _ h ↦ h) (fun _ y hy ↦ ⟨y, hy, rfl⟩) hℓ hg

/-! ### Free weighted-cone parameter finsets and direct rational evaluation -/

/-- The finite set of parameter tuples `t : Fin d → Fin (n + 1)` with weighted sum
`c₀ + ∑ j, t j * w j = n`. -/
def paramIdx {d : ℕ} (c₀ : ℕ) (w : Fin d → ℕ) (n : ℕ) : Finset (Fin d → Fin (n + 1)) :=
  Finset.univ.filter fun t ↦ c₀ + ∑ j : Fin d, (t j).val * w j = n

/-- Membership characterization of `paramIdx c₀ w n`. -/
theorem mem_paramIdx {d : ℕ} {c₀ : ℕ} {w : Fin d → ℕ} {n : ℕ} {t : Fin d → Fin (n + 1)} :
    t ∈ paramIdx c₀ w n ↔ c₀ + ∑ j : Fin d, (t j).val * w j = n := by
  simp [paramIdx]

/-- Whenever `∑ c, g₀ c = c₀` and `∀ j, ∑ c, v j c = w j`, `paramIdx c₀ w n` coincides with
`coneIdx g₀ v n`. -/
theorem paramIdx_eq_coneIdx {d : ℕ} (c₀ : ℕ) (w : Fin d → ℕ)
    (g₀ : Fin 6 → ℕ) (v : Fin d → Fin 6 → ℕ)
    (hb : ∑ c : Fin 6, g₀ c = c₀) (hv : ∀ j : Fin d, ∑ c : Fin 6, v j c = w j) (n : ℕ) :
    paramIdx c₀ w n = coneIdx g₀ v n := by
  ext t
  simp only [paramIdx, coneIdx_def, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum : ∑ c : Fin 6, coneGap g₀ v (fun j ↦ (t j).val) c =
      c₀ + ∑ j : Fin d, (t j).val * w j := by
    simp only [coneGap_apply, Finset.sum_add_distrib, hb]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, hv j]
  rw [hsum]

/-- Evaluate `gapSeries` on `paramIdx c₀ w` directly as `coneRat X6 b v` in `K6`. -/
theorem toK6_gapSeries_param {d : ℕ} (c₀ : ℕ) (w : Fin d → ℕ) (hw : ∀ j, 0 < w j)
    (g : (Fin d → ℕ) → Fin 6 → ℕ) (b : Fin 6 → ℕ) (v : Fin d → Fin 6 → ℕ)
    (hb : ∑ c : Fin 6, b c = c₀) (hv : ∀ j, ∑ c : Fin 6, v j c = w j)
    (hg : ∀ t : Fin d → ℕ, g t = coneGap b v t) :
    toK6 (gapSeries (paramIdx c₀ w) (fun _ t ↦ g (fun j ↦ (t j).val))) =
      coneRat X6 b v := by
  have hser : gapSeries (paramIdx c₀ w) (fun _ t ↦ g (fun j ↦ (t j).val)) = coneSeries b v := by
    ext e
    change MvPowerSeries.coeff e
        (∑ t ∈ paramIdx c₀ w (∑ c, e c), monPS (g (fun j ↦ (t j).val))) =
      MvPowerSeries.coeff e
        (∑ t ∈ coneIdx b v (∑ c, e c), monPS (coneGap b v (fun j ↦ (t j).val)))
    rw [paramIdx_eq_coneIdx c₀ w b v hb hv]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [hg]
  rw [hser]
  exact toK6_coneSeries_eq_coneRat b v (fun j ↦ by rw [hv j]; exact hw j)

/-- Evaluate an open segment `segSeries` on `paramIdx c₀ w` directly as `openSegRat X6` in `K6`. -/
theorem toK6_segSeries_param_open {d : ℕ} (c₀ : ℕ) (w : Fin d → ℕ) (hw : ∀ j, 0 < w j)
    (ℓ : (Fin d → ℕ) → ℕ) (g : (Fin d → ℕ) → ℕ → Fin 6 → ℕ)
    (δm δp b₀ b₁ : Fin 6 → ℕ) (v₀ v₁ : Fin d → Fin 6 → ℕ)
    (hδ : ∑ c : Fin 6, δm c = ∑ c : Fin 6, δp c) (hne : δm ≠ δp)
    (hb₀ : ∑ c : Fin 6, b₀ c = c₀) (hv₀ : ∀ j, ∑ c : Fin 6, v₀ j c = w j)
    (hb₁ : ∑ c : Fin 6, b₁ c = c₀) (hv₁ : ∀ j, ∑ c : Fin 6, v₁ j c = w j)
    (hstep : ∀ t : Fin d → ℕ, ∀ r < ℓ t, g t r + δp = g t (r + 1) + δm)
    (h0 : ∀ t : Fin d → ℕ, g t 0 = coneGap b₀ v₀ t)
    (h1 : ∀ t : Fin d → ℕ, g t (ℓ t) = coneGap b₁ v₁ t) :
    toK6 (segSeries (paramIdx c₀ w)
        (fun _ t ↦ ℓ (fun j ↦ (t j).val))
        (fun _ t s ↦ g (fun j ↦ (t j).val) s)) =
      openSegRat X6 δm δp b₀ b₁ v₀ v₁ := by
  rw [toK6_segSeries (paramIdx c₀ w) (fun _ t ↦ ℓ (fun j ↦ (t j).val))
    (fun _ t s ↦ g (fun j ↦ (t j).val) s) δm δp hδ hne (fun _ t _ r hr ↦ hstep _ r hr)]
  rw [toK6_gapSeries_param c₀ w hw (fun t ↦ g t 0) b₀ v₀ hb₀ hv₀ h0,
      toK6_gapSeries_param c₀ w hw (fun t ↦ g t (ℓ t)) b₁ v₁ hb₁ hv₁ h1,
      openSegRat_def]

/-- Evaluate a nonempty closed segment `segSeries` on `paramIdx c₀ w` directly as
`closedSegRat X6` in `K6`. -/
theorem toK6_segSeries_param_closed {d : ℕ} (c₀ : ℕ) (w : Fin d → ℕ) (hw : ∀ j, 0 < w j)
    (M : (Fin d → ℕ) → ℕ) (g : (Fin d → ℕ) → ℕ → Fin 6 → ℕ)
    (δm δp b₀ b₁ : Fin 6 → ℕ) (v₀ v₁ : Fin d → Fin 6 → ℕ)
    (hδ : ∑ c : Fin 6, δm c = ∑ c : Fin 6, δp c) (hne : δm ≠ δp)
    (hb₀ : ∑ c : Fin 6, b₀ c = c₀) (hv₀ : ∀ j, ∑ c : Fin 6, v₀ j c = w j)
    (hb₁ : ∑ c : Fin 6, b₁ c = c₀) (hv₁ : ∀ j, ∑ c : Fin 6, v₁ j c = w j)
    (hstep : ∀ t : Fin d → ℕ, ∀ r < M t, g t r + δp = g t (r + 1) + δm)
    (h0 : ∀ t : Fin d → ℕ, g t 0 = coneGap b₀ v₀ t)
    (h1 : ∀ t : Fin d → ℕ, g t (M t) = coneGap b₁ v₁ t) :
    toK6 (segSeries (paramIdx c₀ w)
        (fun _ t ↦ M (fun j ↦ (t j).val) + 1)
        (fun _ t s ↦ g (fun j ↦ (t j).val) s)) =
      closedSegRat X6 δm δp b₀ b₁ v₀ v₁ := by
  rw [toK6_segSeries_closed (paramIdx c₀ w) (fun _ t ↦ M (fun j ↦ (t j).val))
    (fun _ t s ↦ g (fun j ↦ (t j).val) s) δm δp hδ hne (fun _ t _ r hr ↦ hstep _ r hr)]
  rw [toK6_gapSeries_param c₀ w hw (fun t ↦ g t 0) b₀ v₀ hb₀ hv₀ h0,
      toK6_gapSeries_param c₀ w hw (fun t ↦ g t (M t)) b₁ v₁ hb₁ hv₁ h1,
      closedSegRat_def]

/-- Shift a coordinate `j₀` by `+ 1` inside `segSeries (paramIdx c₀ w)` whenever the segment
length vanishes at `t j₀ = 0`. -/
theorem segSeries_param_shift {d : ℕ} (c₀ : ℕ) (w : Fin d → ℕ) (hw : ∀ j, 0 < w j)
    (j₀ : Fin d) (ℓ : (Fin d → ℕ) → ℕ) (g : (Fin d → ℕ) → ℕ → Fin 6 → ℕ)
    (hzero : ∀ t : Fin d → ℕ, t j₀ = 0 → ℓ t = 0) :
    segSeries (paramIdx c₀ w)
        (fun _ t ↦ ℓ (fun j ↦ (t j).val))
        (fun _ t s ↦ g (fun j ↦ (t j).val) s) =
      segSeries (paramIdx (c₀ + w j₀) w)
        (fun _ t ↦ ℓ (Function.update (fun j ↦ (t j).val) j₀ ((t j₀).val + 1)))
        (fun _ t s ↦ g (Function.update (fun j ↦ (t j).val) j₀ ((t j₀).val + 1)) s) := by
  ext e
  let n := ∑ c : Fin 6, e c
  change MvPowerSeries.coeff e
      (∑ t ∈ paramIdx c₀ w n,
        ∑ s ∈ Finset.range (ℓ (fun j ↦ (t j).val)), monPS (g (fun j ↦ (t j).val) s)) =
    MvPowerSeries.coeff e
      (∑ t ∈ paramIdx (c₀ + w j₀) w n,
        ∑ s ∈ Finset.range (ℓ (Function.update (fun j ↦ (t j).val) j₀ ((t j₀).val + 1))),
          monPS (g (Function.update (fun j ↦ (t j).val) j₀ ((t j₀).val + 1)) s))
  congr 1
  have hfilt :
      ∑ t ∈ paramIdx c₀ w n,
          ∑ s ∈ Finset.range (ℓ (fun j ↦ (t j).val)), monPS (g (fun j ↦ (t j).val) s) =
        ∑ t ∈ (paramIdx c₀ w n).filter (fun t ↦ (t j₀).val ≠ 0),
          ∑ s ∈ Finset.range (ℓ (fun j ↦ (t j).val)), monPS (g (fun j ↦ (t j).val) s) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs with h0
    · rfl
    · rw [hzero _ (not_ne_iff.mp h0), Finset.range_zero, Finset.sum_empty]
  rw [hfilt]
  refine Finset.sum_bij
    (fun t _ j ↦ if j = j₀ then ⟨(t j₀).val - 1, by have := (t j₀).isLt; omega⟩ else t j)
    ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, paramIdx, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with ⟨hsum, hne⟩
    have hsplit : ∑ j : Fin d,
        (if j = j₀ then (⟨(t j₀).val - 1, by have := (t j₀).isLt; omega⟩ : Fin (n + 1))
          else t j).val * w j + w j₀ = ∑ j : Fin d, (t j).val * w j := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun j ↦ (if j = j₀ then (⟨(t j₀).val - 1, by have := (t j₀).isLt; omega⟩ : Fin (n + 1))
          else t j).val * w j) (Finset.mem_univ j₀)
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun j ↦ (t j).val * w j) (Finset.mem_univ j₀)
      have herase : ∑ j ∈ Finset.univ.erase j₀,
          (if j = j₀ then (⟨(t j₀).val - 1, by have := (t j₀).isLt; omega⟩ : Fin (n + 1))
            else t j).val * w j =
          ∑ j ∈ Finset.univ.erase j₀, (t j).val * w j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [(Finset.mem_erase.mp hj).1]
      rw [← h1, ← h2, herase]
      simp only [↓reduceIte]
      cases hval : (t j₀).val with
      | zero => exact absurd hval hne
      | succ m => simp [Nat.succ_mul]; omega
    omega
  · intro t₁ ht₁ t₂ ht₂ hEq
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    ext j
    by_cases hj : j = j₀
    · subst hj
      have h0 := congrArg Fin.val (congrFun hEq j)
      simp only [↓reduceIte] at h0
      omega
    · have h0 := congrArg Fin.val (congrFun hEq j)
      simp only [hj, ↓reduceIte] at h0
      exact h0
  · intro u hu
    simp only [paramIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hu_lt : (u j₀).val + 1 < n + 1 := by
      have hterm : (u j₀).val * w j₀ ≤ ∑ j : Fin d, (u j).val * w j :=
        Finset.single_le_sum (f := fun j ↦ (u j).val * w j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j₀)
      have hw0 : 1 ≤ w j₀ := hw j₀
      have hmul : (u j₀).val ≤ (u j₀).val * w j₀ := Nat.le_mul_of_pos_right _ hw0
      omega
    let t : Fin d → Fin (n + 1) := fun j ↦ if j = j₀ then ⟨(u j₀).val + 1, hu_lt⟩ else u j
    refine ⟨t, ?_, ?_⟩
    · simp only [Finset.mem_filter, paramIdx, Finset.mem_univ, true_and]
      refine ⟨?_, by simp [t]⟩
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun j ↦ (t j).val * w j) (Finset.mem_univ j₀)
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun j ↦ (u j).val * w j) (Finset.mem_univ j₀)
      have herase : ∑ j ∈ Finset.univ.erase j₀, (t j).val * w j =
          ∑ j ∈ Finset.univ.erase j₀, (u j).val * w j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [t, (Finset.mem_erase.mp hj).1]
      rw [← h1, herase]
      simp only [t, ↓reduceIte, Nat.add_mul, one_mul]
      omega
    · ext j
      by_cases hj : j = j₀
      · subst hj; simp [t]
      · simp [t, hj]
  · intro t ht
    have hne := (Finset.mem_filter.mp ht).2
    have hfun : (fun j ↦ (t j).val) =
        Function.update
          (fun j ↦ (if j = j₀ then (⟨(t j₀).val - 1, by have := (t j₀).isLt; omega⟩ : Fin (n + 1))
            else t j).val)
          j₀ ((if j₀ = j₀ then (⟨(t j₀).val - 1, by have := (t j₀).isLt; omega⟩ : Fin (n + 1))
            else t j₀).val + 1) := by
      ext j
      by_cases hj : j = j₀
      · subst hj; simp; omega
      · simp [hj]
    rw [← hfun]

/-! ### Bijection between `l2Scd k` chain coordinates and `(a, b, c)` triples -/

/-- Every `(q, p)` with `q ≤ p ≤ k` arises from a unique `(t, l)` in `l2Scd k`. -/
theorem existsUnique_l2ChainElem (k q p : ℕ) (hqp : q ≤ p) (hpk : p ≤ k) :
    ∃! x : Σ t : Fin (k / 2 + 1), Fin (2 * (k - 2 * t.val) + 1),
      (l2ChainElem k x.1.val (by omega) x.2).val 0 = q ∧
      (l2ChainElem k x.1.val (by omega) x.2).val 1 = p := by
  let y : YoungLattice 2 k :=
    { val := fun i ↦ if i.val = 0 then q else p
      monotone := fun i₁ i₂ hij ↦ by
        fin_cases i₁ <;> fin_cases i₂ <;> simp only [Fin.le_iff_val_le_val] at hij
        all_goals dsimp only; split_ifs <;> omega
      le_top := fun i ↦ by fin_cases i <;> simp <;> omega }
  obtain ⟨C, ⟨hC, hyC⟩, hCuniq⟩ := (isSymmetricChainDecomp_l2Scd k).existsUnique_mem y
  rw [l2Scd_def, Finset.mem_image] at hC
  rcases hC with ⟨t, _, rfl⟩
  rw [l2Chain_def, Finset.mem_image] at hyC
  rcases hyC with ⟨l, _, hyl⟩
  refine ⟨⟨t, l⟩, ⟨?_, ?_⟩, ?_⟩
  · have h0 := congrArg (fun z : YoungLattice 2 k ↦ z.val 0) hyl
    exact h0
  · have h1 := congrArg (fun z : YoungLattice 2 k ↦ z.val 1) hyl
    exact h1
  · rintro ⟨t', l'⟩ ⟨h0', h1'⟩
    have hy' : l2ChainElem k t'.val (by omega) l' = y := by
      ext i
      fin_cases i
      · exact h0'
      · exact h1'
    have hC' : l2Chain k t'.val (by omega) ∈ l2Scd k :=
      Finset.mem_image.mpr ⟨t', Finset.mem_univ _, rfl⟩
    have hyC' : y ∈ l2Chain k t'.val (by omega) :=
      Finset.mem_image.mpr ⟨l', Finset.mem_univ _, hy'⟩
    have hCeq : l2Chain k t'.val (by omega) = l2Chain k t.val (by omega) :=
      hCuniq _ ⟨hC', hyC'⟩
    have ht_eq : t' = t := by
      have h0l : (l2ChainElem k t'.val (by omega) l').val 0 =
          (l2ChainElem k t.val (by omega) l).val 0 := by rw [hy', hyl]
      have h1l : (l2ChainElem k t'.val (by omega) l').val 1 =
          (l2ChainElem k t.val (by omega) l).val 1 := by rw [hy', hyl]
      simp only [l2ChainElem_val_zero, l2ChainElem_val_one] at h0l h1l
      exact Fin.ext (by split_ifs at h0l h1l <;> omega)
    subst ht_eq
    congr 1
    exact l2ChainElem_injective k t'.val (by omega) (hy'.trans hyl.symm)

end Papers.arxiv_2212_02700
