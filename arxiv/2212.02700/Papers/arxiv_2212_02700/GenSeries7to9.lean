module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.GenSeriesCore
public import Papers.arxiv_2212_02700.ParallelChains7to9
public import Papers.arxiv_2212_02700.RationalIdentityDefs2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Closed-Form Generating Series for Parallel Chain Families $C_7, C_8, C_9$

This module defines the grid-family generating series `fam7Series`, `fam8Series`, `fam9Series` for
the parallel chain families $C_7, C_8, C_9$ of `arXiv:2212.02700` (Tables 7–9, Figure 3, and
Section 4) and proves that their images in the fraction field `K6` equal `fam7Rat X6`,
`fam8Rat X6`, and `fam9Rat X6` respectively.

## Main declarations

- `Papers.arxiv_2212_02700.fam7GridSet`, `Papers.arxiv_2212_02700.fam7GridOf`,
  `Papers.arxiv_2212_02700.fam7Series`, `Papers.arxiv_2212_02700.coeff_fam7Series`,
  `Papers.arxiv_2212_02700.toK6_fam7Series`.
- `Papers.arxiv_2212_02700.fam8GridSet`, `Papers.arxiv_2212_02700.fam8GridOf`,
  `Papers.arxiv_2212_02700.fam8Series`, `Papers.arxiv_2212_02700.coeff_fam8Series`,
  `Papers.arxiv_2212_02700.toK6_fam8Series`.
- `Papers.arxiv_2212_02700.fam9GridSet`, `Papers.arxiv_2212_02700.fam9GridOf`,
  `Papers.arxiv_2212_02700.fam9Series`, `Papers.arxiv_2212_02700.coeff_fam9Series`,
  `Papers.arxiv_2212_02700.toK6_fam9Series`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Sections 2–4,
Tables 7–9 and Section 4 generating functions).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_02700

/-! ### Shared gap-tuple, `l2ChainElem`, and telescoping helpers -/

private def mkGap5 (n y0 y1 y2 y3 y4 : ℕ) : Fin 6 → ℕ :=
  ![n - y4, y4 - y3, y3 - y2, y2 - y1, y1 - y0, y0]

private lemma gapTuple_eq_mkGap5 {n : ℕ} (a : YoungLattice 5 n) :
    a.gapTuple = mkGap5 n (a.val 0) (a.val 1) (a.val 2) (a.val 3) (a.val 4) := by
  have h := YoungLattice.gapTuple_five_eq a
  ext c
  fin_cases c <;> simp [mkGap5, h]

private lemma mkGap5_congr {n n' y0 y0' y1 y1' y2 y2' y3 y3' y4 y4' : ℕ}
    (hn : n = n') (h0 : y0 = y0') (h1 : y1 = y1') (h2 : y2 = y2') (h3 : y3 = y3') (h4 : y4 = y4') :
    mkGap5 n y0 y1 y2 y3 y4 = mkGap5 n' y0' y1' y2' y3' y4' := by
  subst hn h0 h1 h2 h3 h4
  rfl

private lemma mkGap5_step0 {n y0 y1 y2 y3 y4 : ℕ} (h : y0 + 1 ≤ y1) :
    mkGap5 n y0 y1 y2 y3 y4 + ![0, 0, 0, 0, 0, 1] =
      mkGap5 n (y0 + 1) y1 y2 y3 y4 + ![0, 0, 0, 0, 1, 0] := by
  ext c
  fin_cases c <;> simp [mkGap5]
  omega

private lemma mkGap5_step2 {n y0 y1 y2 y3 y4 : ℕ} (h1 : y1 ≤ y2) (h2 : y2 + 1 ≤ y3) :
    mkGap5 n y0 y1 y2 y3 y4 + ![0, 0, 0, 1, 0, 0] =
      mkGap5 n y0 y1 (y2 + 1) y3 y4 + ![0, 0, 1, 0, 0, 0] := by
  ext c
  fin_cases c <;> simp [mkGap5] <;> omega

private lemma mkGap5_step4 {n y0 y1 y2 y3 y4 : ℕ} (h1 : y3 ≤ y4) (h2 : y4 + 1 ≤ n) :
    mkGap5 n y0 y1 y2 y3 y4 + ![0, 1, 0, 0, 0, 0] =
      mkGap5 n y0 y1 y2 y3 (y4 + 1) + ![1, 0, 0, 0, 0, 0] := by
  ext c
  fin_cases c <;> simp [mkGap5] <;> omega

private lemma l2ChainElem_pair_eq {k t₁ t₂ : ℕ} (ht₁ : 2 * t₁ ≤ k) (ht₂ : 2 * t₂ ≤ k)
    (r₁ : Fin (2 * (k - 2 * t₁) + 1)) (r₂ : Fin (2 * (k - 2 * t₂) + 1))
    (h0 : (l2ChainElem k t₁ ht₁ r₁).val 0 = (l2ChainElem k t₂ ht₂ r₂).val 0)
    (h1 : (l2ChainElem k t₁ ht₁ r₁).val 1 = (l2ChainElem k t₂ ht₂ r₂).val 1) :
    t₁ = t₂ ∧ r₁.val = r₂.val := by
  simp only [l2ChainElem_val_zero, l2ChainElem_val_one] at h0 h1
  split_ifs at h0 h1 <;> omega

private lemma l2ChainElem_pair_eq_of_gaps {k₁ k₂ t₁ t₂ : ℕ}
    (ht₁ : 2 * t₁ ≤ k₁) (ht₂ : 2 * t₂ ≤ k₂)
    (r₁ : Fin (2 * (k₁ - 2 * t₁) + 1)) (r₂ : Fin (2 * (k₂ - 2 * t₂) + 1))
    (ha : (l2ChainElem k₁ t₁ ht₁ r₁).val 0 = (l2ChainElem k₂ t₂ ht₂ r₂).val 0)
    (hb : (l2ChainElem k₁ t₁ ht₁ r₁).val 1 - (l2ChainElem k₁ t₁ ht₁ r₁).val 0 =
      (l2ChainElem k₂ t₂ ht₂ r₂).val 1 - (l2ChainElem k₂ t₂ ht₂ r₂).val 0)
    (hc : k₁ - (l2ChainElem k₁ t₁ ht₁ r₁).val 1 = k₂ - (l2ChainElem k₂ t₂ ht₂ r₂).val 1) :
    k₁ = k₂ ∧ t₁ = t₂ ∧ r₁.val = r₂.val := by
  have hqp1 : (l2ChainElem k₁ t₁ ht₁ r₁).val 0 ≤ (l2ChainElem k₁ t₁ ht₁ r₁).val 1 :=
    (l2ChainElem _ _ _ _).monotone (by decide)
  have hpk1 : (l2ChainElem k₁ t₁ ht₁ r₁).val 1 ≤ k₁ := (l2ChainElem _ _ _ _).le_top 1
  have hqp2 : (l2ChainElem k₂ t₂ ht₂ r₂).val 0 ≤ (l2ChainElem k₂ t₂ ht₂ r₂).val 1 :=
    (l2ChainElem _ _ _ _).monotone (by decide)
  have hpk2 : (l2ChainElem k₂ t₂ ht₂ r₂).val 1 ≤ k₂ := (l2ChainElem _ _ _ _).le_top 1
  have hk : k₁ = k₂ := by omega
  subst hk
  exact ⟨rfl, l2ChainElem_pair_eq ht₁ ht₂ r₁ r₂ ha (by omega)⟩

private lemma segSeries_split_right {α : ℕ → Type*} (P : ∀ n, Finset (α n))
    (ℓ₁ ℓ₂ ℓ : ∀ n, α n → ℕ) (g : ∀ n, α n → ℕ → Fin 6 → ℕ)
    (h : ∀ n x, ℓ n x = ℓ₁ n x + ℓ₂ n x) :
    segSeries P ℓ g =
      segSeries P ℓ₁ g + segSeries P ℓ₂ (fun n x r ↦ g n x (ℓ₁ n x + r)) := by
  have hℓ : ℓ = fun n x ↦ ℓ₁ n x + ℓ₂ n x := funext fun n ↦ funext fun x ↦ h n x
  rw [hℓ, segSeries_add]

private lemma eval_open {d : ℕ} {c₀ : ℕ} {w : Fin d → ℕ}
    (ℓ : (Fin d → ℕ) → ℕ) (g : (Fin d → ℕ) → ℕ → Fin 6 → ℕ)
    {δm δp b₀ b₁ : Fin 6 → ℕ} {v₀ v₁ : Fin d → Fin 6 → ℕ}
    (hstep : ∀ t : Fin d → ℕ, ∀ r < ℓ t, g t r + δp = g t (r + 1) + δm)
    (h0 : ∀ t : Fin d → ℕ, g t 0 = coneGap b₀ v₀ t)
    (h1 : ∀ t : Fin d → ℕ, g t (ℓ t) = coneGap b₁ v₁ t)
    (hw : ∀ j, 0 < w j := by decide)
    (hδ : ∑ c : Fin 6, δm c = ∑ c : Fin 6, δp c := by decide) (hne : δm ≠ δp := by decide)
    (hb₀ : ∑ c : Fin 6, b₀ c = c₀ := by decide)
    (hv₀ : ∀ j, ∑ c : Fin 6, v₀ j c = w j := by decide)
    (hb₁ : ∑ c : Fin 6, b₁ c = c₀ := by decide)
    (hv₁ : ∀ j, ∑ c : Fin 6, v₁ j c = w j := by decide) :
    toK6 (segSeries (paramIdx c₀ w)
        (fun _ t ↦ ℓ (fun j ↦ (t j).val))
        (fun _ t s ↦ g (fun j ↦ (t j).val) s)) =
      openSegRat X6 δm δp b₀ b₁ v₀ v₁ :=
  toK6_segSeries_param_open c₀ w hw ℓ g δm δp b₀ b₁ v₀ v₁ hδ hne hb₀ hv₀ hb₁ hv₁ hstep h0 h1

private lemma eval_open_step0 {d : ℕ} {c₀ : ℕ} {w : Fin d → ℕ}
    (ℓ : (Fin d → ℕ) → ℕ) (g : (Fin d → ℕ) → ℕ → Fin 6 → ℕ)
    (N Y0 Y1 Y2 Y3 Y4 : (Fin d → ℕ) → ℕ)
    {b₀ b₁ : Fin 6 → ℕ} {v₀ v₁ : Fin d → Fin 6 → ℕ}
    (hseg : ∀ t r, r ≤ ℓ t → g t r = mkGap5 (N t) (Y0 t + r) (Y1 t) (Y2 t) (Y3 t) (Y4 t))
    (hle : ∀ t, Y0 t + ℓ t ≤ Y1 t)
    (h0 : ∀ t, mkGap5 (N t) (Y0 t) (Y1 t) (Y2 t) (Y3 t) (Y4 t) = coneGap b₀ v₀ t)
    (h1 : ∀ t, mkGap5 (N t) (Y0 t + ℓ t) (Y1 t) (Y2 t) (Y3 t) (Y4 t) = coneGap b₁ v₁ t)
    (hw : ∀ j, 0 < w j := by decide)
    (hb₀ : ∑ c : Fin 6, b₀ c = c₀ := by decide)
    (hv₀ : ∀ j, ∑ c : Fin 6, v₀ j c = w j := by decide)
    (hb₁ : ∑ c : Fin 6, b₁ c = c₀ := by decide)
    (hv₁ : ∀ j, ∑ c : Fin 6, v₁ j c = w j := by decide) :
    toK6 (segSeries (paramIdx c₀ w)
        (fun _ t ↦ ℓ (fun j ↦ (t j).val))
        (fun _ t s ↦ g (fun j ↦ (t j).val) s)) =
      openSegRat X6 ![0, 0, 0, 0, 1, 0] ![0, 0, 0, 0, 0, 1] b₀ b₁ v₀ v₁ :=
  eval_open ℓ g
    (fun t r hr ↦ by
      rw [hseg t r (by omega), hseg t (r + 1) (by omega), ← add_assoc]
      exact mkGap5_step0 (by have := hle t; omega))
    (fun t ↦ by rw [hseg t 0 (Nat.zero_le _), add_zero]; exact h0 t)
    (fun t ↦ by rw [hseg t (ℓ t) le_rfl]; exact h1 t)
    hw (by decide) (by decide) hb₀ hv₀ hb₁ hv₁

private lemma eval_open_step2 {d : ℕ} {c₀ : ℕ} {w : Fin d → ℕ}
    (ℓ : (Fin d → ℕ) → ℕ) (g : (Fin d → ℕ) → ℕ → Fin 6 → ℕ)
    (N Y0 Y1 Y2 Y3 Y4 : (Fin d → ℕ) → ℕ)
    {b₀ b₁ : Fin 6 → ℕ} {v₀ v₁ : Fin d → Fin 6 → ℕ}
    (hseg : ∀ t r, r ≤ ℓ t → g t r = mkGap5 (N t) (Y0 t) (Y1 t) (Y2 t + r) (Y3 t) (Y4 t))
    (hle1 : ∀ t, Y1 t ≤ Y2 t) (hle2 : ∀ t, Y2 t + ℓ t ≤ Y3 t)
    (h0 : ∀ t, mkGap5 (N t) (Y0 t) (Y1 t) (Y2 t) (Y3 t) (Y4 t) = coneGap b₀ v₀ t)
    (h1 : ∀ t, mkGap5 (N t) (Y0 t) (Y1 t) (Y2 t + ℓ t) (Y3 t) (Y4 t) = coneGap b₁ v₁ t)
    (hw : ∀ j, 0 < w j := by decide)
    (hb₀ : ∑ c : Fin 6, b₀ c = c₀ := by decide)
    (hv₀ : ∀ j, ∑ c : Fin 6, v₀ j c = w j := by decide)
    (hb₁ : ∑ c : Fin 6, b₁ c = c₀ := by decide)
    (hv₁ : ∀ j, ∑ c : Fin 6, v₁ j c = w j := by decide) :
    toK6 (segSeries (paramIdx c₀ w)
        (fun _ t ↦ ℓ (fun j ↦ (t j).val))
        (fun _ t s ↦ g (fun j ↦ (t j).val) s)) =
      openSegRat X6 ![0, 0, 1, 0, 0, 0] ![0, 0, 0, 1, 0, 0] b₀ b₁ v₀ v₁ :=
  eval_open ℓ g
    (fun t r hr ↦ by
      rw [hseg t r (by omega), hseg t (r + 1) (by omega), ← add_assoc]
      exact mkGap5_step2 (by have := hle1 t; omega) (by have := hle2 t; omega))
    (fun t ↦ by rw [hseg t 0 (Nat.zero_le _), add_zero]; exact h0 t)
    (fun t ↦ by rw [hseg t (ℓ t) le_rfl]; exact h1 t)
    hw (by decide) (by decide) hb₀ hv₀ hb₁ hv₁

private lemma eval_open_step4 {d : ℕ} {c₀ : ℕ} {w : Fin d → ℕ}
    (ℓ : (Fin d → ℕ) → ℕ) (g : (Fin d → ℕ) → ℕ → Fin 6 → ℕ)
    (N Y0 Y1 Y2 Y3 Y4 : (Fin d → ℕ) → ℕ)
    {b₀ b₁ : Fin 6 → ℕ} {v₀ v₁ : Fin d → Fin 6 → ℕ}
    (hseg : ∀ t r, r ≤ ℓ t → g t r = mkGap5 (N t) (Y0 t) (Y1 t) (Y2 t) (Y3 t) (Y4 t + r))
    (hle1 : ∀ t, Y3 t ≤ Y4 t) (hle2 : ∀ t, Y4 t + ℓ t ≤ N t)
    (h0 : ∀ t, mkGap5 (N t) (Y0 t) (Y1 t) (Y2 t) (Y3 t) (Y4 t) = coneGap b₀ v₀ t)
    (h1 : ∀ t, mkGap5 (N t) (Y0 t) (Y1 t) (Y2 t) (Y3 t) (Y4 t + ℓ t) = coneGap b₁ v₁ t)
    (hw : ∀ j, 0 < w j := by decide)
    (hb₀ : ∑ c : Fin 6, b₀ c = c₀ := by decide)
    (hv₀ : ∀ j, ∑ c : Fin 6, v₀ j c = w j := by decide)
    (hb₁ : ∑ c : Fin 6, b₁ c = c₀ := by decide)
    (hv₁ : ∀ j, ∑ c : Fin 6, v₁ j c = w j := by decide) :
    toK6 (segSeries (paramIdx c₀ w)
        (fun _ t ↦ ℓ (fun j ↦ (t j).val))
        (fun _ t s ↦ g (fun j ↦ (t j).val) s)) =
      openSegRat X6 ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0] b₀ b₁ v₀ v₁ :=
  eval_open ℓ g
    (fun t r hr ↦ by
      rw [hseg t r (by omega), hseg t (r + 1) (by omega), ← add_assoc]
      exact mkGap5_step4 (by have := hle1 t; omega) (by have := hle2 t; omega))
    (fun t ↦ by rw [hseg t 0 (Nat.zero_le _), add_zero]; exact h0 t)
    (fun t ↦ by rw [hseg t (ℓ t) le_rfl]; exact h1 t)
    hw (by decide) (by decide) hb₀ hv₀ hb₁ hv₁

private lemma eval_gap {d : ℕ} {c₀ : ℕ} {w : Fin d → ℕ}
    (g : (Fin d → ℕ) → Fin 6 → ℕ) {b : Fin 6 → ℕ} {v : Fin d → Fin 6 → ℕ}
    (hg : ∀ t : Fin d → ℕ, g t = coneGap b v t)
    (hw : ∀ j, 0 < w j := by decide)
    (hb : ∑ c : Fin 6, b c = c₀ := by decide)
    (hv : ∀ j, ∑ c : Fin 6, v j c = w j := by decide) :
    toK6 (gapSeries (paramIdx c₀ w) (fun _ t ↦ g (fun j ↦ (t j).val))) =
      coneRat X6 b v :=
  toK6_gapSeries_param c₀ w hw g b v hb hv hg

private lemma add3_congr {α : Type*} [Add α] {a₁ a₂ b₁ b₂ c₁ c₂ : α}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    a₁ + b₁ + c₁ = a₂ + b₂ + c₂ := by rw [ha, hb, hc]

private lemma add4_congr {α : Type*} [Add α] {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : α}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    a₁ + b₁ + c₁ + d₁ = a₂ + b₂ + c₂ + d₂ := by rw [ha, hb, hc, hd]

/-! ### Family $C_7$ -/

section Family7

/-- Finite index set of `(w, i, k, t)` grid parameters for parallel chain family $C_7$. -/
def fam7GridSet (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun g ↦
    6 + 3 * (n % 2) + 6 * g.1.val + 6 * g.2.1.val + 2 * g.2.2.1.val = n ∧
      2 * g.2.2.2.val ≤ g.2.2.1.val

/-- Membership characterization of `fam7GridSet n`. -/
theorem mem_fam7GridSet {n : ℕ}
    {g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)} :
    g ∈ fam7GridSet n ↔
      6 + 3 * (n % 2) + 6 * g.1.val + 6 * g.2.1.val + 2 * g.2.2.1.val = n ∧
        2 * g.2.2.2.val ≤ g.2.2.1.val := by
  simp [fam7GridSet]

/-- Rectangular chain grid attached to each `(w, i, k, t) ∈ fam7GridSet n`. -/
def fam7GridOf (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam7GridSet n) :
    RectChainGrid 5 n (2 * (g.2.2.1.val - 2 * g.2.2.2.val) + 1) (chain7Len n g.1.val g.2.1.val) :=
  chain7Grid n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
    (mem_fam7GridSet.mp hg).1 (mem_fam7GridSet.mp hg).2

/-- Unfolding lemma for `fam7GridOf`. -/
theorem fam7GridOf_def (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam7GridSet n) :
    fam7GridOf n g hg =
      chain7Grid n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
        (mem_fam7GridSet.mp hg).1 (mem_fam7GridSet.mp hg).2 := by rfl

/-- Formal generating series of parallel chain family $C_7$. -/
noncomputable def fam7Series : PS6 :=
  gridFamilySeries fam7GridSet
    (fun _ g ↦ 2 * (g.2.2.1.val - 2 * g.2.2.2.val) + 1)
    (fun n g ↦ chain7Len n g.1.val g.2.1.val)
    fam7GridOf

/-- Unfolding lemma for `fam7Series`. -/
theorem fam7Series_def :
    fam7Series =
      gridFamilySeries fam7GridSet
        (fun _ g ↦ 2 * (g.2.2.1.val - 2 * g.2.2.2.val) + 1)
        (fun n g ↦ chain7Len n g.1.val g.2.1.val)
        fam7GridOf := by rfl

/-- Coefficient of `a.gapTuple` in `fam7Series` counts grids in `fam7GridSet n` containing `a`. -/
theorem coeff_fam7Series (n : ℕ) (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp a.gapTuple) fam7Series =
      (((fam7GridSet n).attach.filter fun g ↦ a ∈ (fam7GridOf n g.1 g.2).support).card : ℤ) :=
  coeff_gridFamilySeries fam7GridSet _ _ fam7GridOf n a

private def fam7Gap (t : Fin 5 → ℕ) (s : ℕ) : Fin 6 → ℕ :=
  let W := t 0; let i := t 1; let a := t 2; let b := t 3; let c := t 4
  let s₁ := W; let s₂ := 2 * W; let s₃ := 2 * W + 1
  let s₄ := 2 * W + 1 + i; let s₅ := 3 * W + 2 * i + 1
  mkGap5 (6 + 3 * W + 6 * i + 2 * (a + b + c))
    (if s ≤ s₁ then 1 + i + s
     else if s ≤ s₃ then 1 + i + W
     else if s ≤ s₄ then 1 + i + W + (s - s₃)
     else if s ≤ s₅ then 1 + 2 * i + W
     else 2 + 2 * i + W)
    (2 + 2 * i + a + b + W)
    (if s ≤ s₁ then 3 + 3 * i + a + b + c + W
     else if s ≤ s₂ then 3 + 3 * i + a + b + c + W + (s - s₁)
     else 3 + 3 * i + a + b + c + 2 * W)
    (4 + 4 * i + 2 * a + b + c + 2 * W)
    (if s ≤ s₂ then 4 + 4 * i + 2 * (a + b + c) + 2 * W
     else if s ≤ s₃ then 4 + 4 * i + 2 * (a + b + c) + 2 * W + (s - s₂)
     else if s ≤ s₄ then 5 + 4 * i + 2 * (a + b + c) + 2 * W
     else if s ≤ s₅ then 5 + 4 * i + 2 * (a + b + c) + 2 * W + (s - s₄)
     else 5 + 5 * i + 2 * (a + b + c) + 3 * W)

private lemma chain7Elem_gapTuple_eq (n w i k : ℕ)
    (h : 6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n)
    (qp : YoungLattice 2 k) (s : Fin (chain7Len n w i))
    (t : Fin 5 → ℕ) (ht0 : t 0 = 2 * w + n % 2) (ht1 : t 1 = i) (ht2 : t 2 = qp.val 0)
    (ht3 : t 3 = qp.val 1 - qp.val 0) (ht4 : t 4 = k - qp.val 1) :
    (chain7Elem n w i k h qp s).gapTuple = fam7Gap t s.val := by
  have hqp : qp.val 0 ≤ qp.val 1 := qp.monotone (by decide)
  have hpk : qp.val 1 ≤ k := qp.le_top 1
  rw [gapTuple_eq_mkGap5, chain7Elem_val_zero, chain7Elem_val_one, chain7Elem_val_two,
    chain7Elem_val_three, chain7Elem_val_four, chain7Coord0_def, chain7Coord1_def,
    chain7Coord2_def, chain7Coord3_def, chain7Coord4_def]
  dsimp only [fam7Gap]
  apply mkGap5_congr
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

private lemma fam7Series_eq_segSeries_param :
    fam7Series =
      segSeries (paramIdx 6 ![3, 6, 2, 2, 2])
        (fun _ t ↦ 3 * (t 0).val + 2 * (t 1).val + 3)
        (fun _ t s ↦ fam7Gap (fun j ↦ (t j).val) s) := by
  rw [fam7Series_def, gridFamilySeries_eq_segSeries]
  refine segSeries_congr_bij _ _ _ _ _ _
    (fun n x _ ↦
      have hg := mem_fam7GridSet.mp x.1.2
      have hqp : (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 0 ≤
          (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1 :=
        (l2ChainElem _ _ _ _).monotone (by decide)
      have hpk : (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1 ≤
          x.1.1.2.2.1.val := (l2ChainElem _ _ _ _).le_top 1
      ![⟨2 * x.1.1.1.val + n % 2, by omega⟩, x.1.1.2.1,
        ⟨(l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 0, by omega⟩,
        ⟨(l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1 -
          (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 0, by omega⟩,
        ⟨x.1.1.2.2.1.val -
          (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1, by omega⟩])
    ?_ ?_ ?_ ?_ ?_
  · intro n x _
    have hg := mem_fam7GridSet.mp x.1.2
    have hqp : (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 0 ≤
        (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1 :=
      (l2ChainElem _ _ _ _).monotone (by decide)
    have hpk : (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1 ≤
        x.1.1.2.2.1.val := (l2ChainElem _ _ _ _).le_top 1
    rw [mem_paramIdx, Fin.sum_univ_five]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro n x₁ _ x₂ _ hEq
    rcases x₁ with ⟨⟨⟨w₁, i₁, k₁, t₁⟩, hg₁⟩, r₁⟩
    rcases x₂ with ⟨⟨⟨w₂, i₂, k₂, t₂⟩, hg₂⟩, r₂⟩
    have h1 := mem_fam7GridSet.mp hg₁; have h2 := mem_fam7GridSet.mp hg₂
    have hc0 := congrArg Fin.val (congrFun hEq 0); have hc1 := congrArg Fin.val (congrFun hEq 1)
    have hc2 := congrArg Fin.val (congrFun hEq 2); have hc3 := congrArg Fin.val (congrFun hEq 3)
    have hc4 := congrArg Fin.val (congrFun hEq 4)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h1 h2 hc0 hc1 hc2 hc3 hc4
    obtain ⟨hk, ht, hr⟩ := l2ChainElem_pair_eq_of_gaps h1.2 h2.2 r₁ r₂ hc2 hc3 hc4
    have hw : w₁ = w₂ := Fin.ext (by omega)
    have hi : i₁ = i₂ := Fin.ext (by omega)
    have hk' : k₁ = k₂ := Fin.ext hk
    have ht' : t₁ = t₂ := Fin.ext ht
    subst hw hi hk' ht'
    cases Fin.ext hr
    rfl
  · intro n y hy
    rw [mem_paramIdx, Fin.sum_univ_five] at hy
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hy
    let kVal := (y 2).val + (y 3).val + (y 4).val
    obtain ⟨⟨tL, r⟩, ⟨hq, hp⟩, _⟩ :=
      existsUnique_l2ChainElem kVal (y 2).val ((y 2).val + (y 3).val) (by omega) (by omega)
    let g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
      (⟨(y 0).val / 2, by omega⟩, y 1, ⟨kVal, by omega⟩, ⟨tL.val, by omega⟩)
    have hg : g ∈ fam7GridSet n := by
      rw [mem_fam7GridSet]
      dsimp only [g, kVal]
      omega
    refine ⟨⟨⟨g, hg⟩, r⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
    ext j
    fin_cases j <;> simp [g, kVal, hq, hp]
    omega
  · intro n x _
    rw [chain7Len_def]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro n x _ s hs
    rw [dite_eq_left hs, fam7GridOf_def, chain7Grid_grid]
    exact chain7Elem_gapTuple_eq _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl

private lemma fam7Gap_s0 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ t 0) :
    fam7Gap t r =
      mkGap5 (6 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (1 + t 1 + r)
        (2 + 2 * t 1 + t 2 + t 3 + t 0) (3 + 3 * t 1 + t 2 + t 3 + t 4 + t 0)
        (4 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (4 + 4 * t 1 + 2 * (t 2 + t 3 + t 4) + 2 * t 0) := by
  dsimp only [fam7Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam7Gap_s1 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ t 0) :
    fam7Gap t (t 0 + r) =
      mkGap5 (6 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (1 + t 1 + t 0)
        (2 + 2 * t 1 + t 2 + t 3 + t 0) (3 + 3 * t 1 + t 2 + t 3 + t 4 + t 0 + r)
        (4 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (4 + 4 * t 1 + 2 * (t 2 + t 3 + t 4) + 2 * t 0) := by
  dsimp only [fam7Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam7Gap_s2 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ 1) :
    fam7Gap t (2 * t 0 + r) =
      mkGap5 (6 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (1 + t 1 + t 0)
        (2 + 2 * t 1 + t 2 + t 3 + t 0) (3 + 3 * t 1 + t 2 + t 3 + t 4 + 2 * t 0)
        (4 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (4 + 4 * t 1 + 2 * (t 2 + t 3 + t 4) + 2 * t 0 + r) := by
  dsimp only [fam7Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam7Gap_s3 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ t 1) :
    fam7Gap t (2 * t 0 + 1 + r) =
      mkGap5 (6 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (1 + t 1 + t 0 + r)
        (2 + 2 * t 1 + t 2 + t 3 + t 0) (3 + 3 * t 1 + t 2 + t 3 + t 4 + 2 * t 0)
        (4 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (5 + 4 * t 1 + 2 * (t 2 + t 3 + t 4) + 2 * t 0) := by
  dsimp only [fam7Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam7Gap_s4 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ t 0 + t 1) :
    fam7Gap t (2 * t 0 + 1 + t 1 + r) =
      mkGap5 (6 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (1 + 2 * t 1 + t 0)
        (2 + 2 * t 1 + t 2 + t 3 + t 0) (3 + 3 * t 1 + t 2 + t 3 + t 4 + 2 * t 0)
        (4 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (5 + 4 * t 1 + 2 * (t 2 + t 3 + t 4) + 2 * t 0 + r) := by
  dsimp only [fam7Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam7Gap_s5 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ 1) :
    fam7Gap t (3 * t 0 + 2 * t 1 + 1 + r) =
      mkGap5 (6 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (1 + 2 * t 1 + t 0 + r)
        (2 + 2 * t 1 + t 2 + t 3 + t 0) (3 + 3 * t 1 + t 2 + t 3 + t 4 + 2 * t 0)
        (4 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (5 + 5 * t 1 + 2 * (t 2 + t 3 + t 4) + 3 * t 0) := by
  dsimp only [fam7Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma toK6_fam7_part1 :
    toK6 (segSeries (paramIdx 6 ![3, 6, 2, 2, 2])
      (fun _ t ↦ 2 * (t 0).val + 1) (fun _ t s ↦ fam7Gap (fun j ↦ (t j).val) s)) =
    openSegRat X6 ![0, 0, 0, 0, 1, 0] ![0, 0, 0, 0, 0, 1]
      ![2, 0, 1, 1, 1, 1] ![2, 0, 1, 1, 1, 1]
      ![![1, 0, 1, 0, 1, 0], ![2, 0, 1, 1, 1, 1], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![1, 0, 1, 0, 0, 1], ![2, 0, 1, 1, 1, 1], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] +
    openSegRat X6 ![0, 0, 1, 0, 0, 0] ![0, 0, 0, 1, 0, 0]
      ![2, 0, 1, 1, 1, 1] ![2, 0, 1, 1, 1, 1]
      ![![1, 0, 1, 0, 0, 1], ![2, 0, 1, 1, 1, 1], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![1, 0, 0, 1, 0, 1], ![2, 0, 1, 1, 1, 1], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] +
    openSegRat X6 ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]
      ![2, 0, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1]
      ![![1, 0, 0, 1, 0, 1], ![2, 0, 1, 1, 1, 1], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![1, 0, 0, 1, 0, 1], ![2, 0, 1, 1, 1, 1], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] := by
  let P := paramIdx 6 ![3, 6, 2, 2, 2]
  let g : ∀ n, (Fin 5 → Fin (n + 1)) → ℕ → Fin 6 → ℕ :=
    fun _ t s ↦ fam7Gap (fun j ↦ (t j).val) s
  have hsplit :
      segSeries P (fun _ t ↦ 2 * (t 0).val + 1) g =
        segSeries P (fun _ t ↦ (t 0).val) g +
        segSeries P (fun _ t ↦ (t 0).val) (fun n t r ↦ g n t ((t 0).val + r)) +
        segSeries P (fun _ _ ↦ 1) (fun n t r ↦ g n t (2 * (t 0).val + r)) := by
    rw [segSeries_split_right P (fun _ t ↦ 2 * (t 0).val) (fun _ _ ↦ 1) _ g (fun _ _ ↦ by omega)]
    rw [segSeries_split_right P (fun _ t ↦ (t 0).val) (fun _ t ↦ (t 0).val) _ g
        (fun _ _ ↦ by omega)]
  change toK6 (segSeries P (fun _ t ↦ 2 * (t 0).val + 1) g) = _
  rw [hsplit]
  simp only [map_add]
  exact add3_congr
    (eval_open_step0 (fun t ↦ t 0) fam7Gap _ _ _ _ _ _
      (fun t _ hr ↦ fam7Gap_s0 t hr) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))
    (eval_open_step2 (fun t ↦ t 0) (fun t r ↦ fam7Gap t (t 0 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam7Gap_s1 t hr) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))
    (eval_open_step4 (fun _ ↦ 1) (fun t r ↦ fam7Gap t (2 * t 0 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam7Gap_s2 t hr) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))

private lemma toK6_fam7_part2 :
    toK6 (segSeries (paramIdx 6 ![3, 6, 2, 2, 2])
      (fun _ t ↦ (t 0).val + 2 * (t 1).val + 2)
      (fun _ t r ↦ fam7Gap (fun j ↦ (t j).val) (2 * (t 0).val + 1 + r))) =
    openSegRat X6 ![0, 0, 0, 0, 1, 0] ![0, 0, 0, 0, 0, 1]
      ![1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1]
      ![![1, 0, 0, 1, 0, 1], ![2, 0, 1, 1, 1, 1], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![1, 0, 0, 1, 0, 1], ![2, 0, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] +
    openSegRat X6 ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]
      ![1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1]
      ![![1, 0, 0, 1, 0, 1], ![2, 0, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![0, 1, 0, 1, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] +
    openSegRat X6 ![0, 0, 0, 0, 1, 0] ![0, 0, 0, 0, 0, 1]
      ![1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 0, 2]
      ![![0, 1, 0, 1, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![0, 1, 0, 1, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] +
    coneRat X6 ![1, 1, 1, 1, 0, 2]
      ![![0, 1, 0, 1, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] := by
  let P := paramIdx 6 ![3, 6, 2, 2, 2]
  let g : ∀ n, (Fin 5 → Fin (n + 1)) → ℕ → Fin 6 → ℕ :=
    fun _ t r ↦ fam7Gap (fun j ↦ (t j).val) (2 * (t 0).val + 1 + r)
  have hsplit :
      segSeries P (fun _ t ↦ (t 0).val + 2 * (t 1).val + 2) g =
        segSeries P (fun _ t ↦ (t 1).val) g +
        segSeries P (fun _ t ↦ (t 0).val + (t 1).val)
          (fun n t r ↦ fam7Gap (fun j ↦ (t j).val) (2 * (t 0).val + 1 + (t 1).val + r)) +
        segSeries P (fun _ _ ↦ 1)
          (fun n t r ↦ fam7Gap (fun j ↦ (t j).val) (3 * (t 0).val + 2 * (t 1).val + 1 + r)) +
        gapSeries P
          (fun n t ↦ fam7Gap (fun j ↦ (t j).val) (3 * (t 0).val + 2 * (t 1).val + 2)) := by
    rw [segSeries_split_right P (fun _ t ↦ (t 0).val + 2 * (t 1).val + 1) (fun _ _ ↦ 1) _ g
        (fun _ _ ↦ by omega), segSeries_one]
    rw [segSeries_split_right P (fun _ t ↦ (t 0).val + 2 * (t 1).val) (fun _ _ ↦ 1) _ g
        (fun _ _ ↦ by omega)]
    rw [segSeries_split_right P (fun _ t ↦ (t 1).val) (fun _ t ↦ (t 0).val + (t 1).val) _ g
        (fun _ _ ↦ by omega)]
    refine add4_congr rfl ?_ ?_ ?_
    · refine segSeries_congr P _ _ _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ ?_)
      dsimp only [g]; congr 1; omega
    · refine segSeries_congr P _ _ _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ ?_)
      dsimp only [g]; congr 1; omega
    · refine gapSeries_congr_bij P _ P _ (fun _ ↦ ⟨fun x _ ↦ x, fun _ hx ↦ hx,
        fun _ _ _ _ h ↦ h, fun y hy ↦ ⟨y, hy, rfl⟩, fun _ _ ↦ ?_⟩)
      dsimp only [g]; congr 1; omega
  change toK6 (segSeries P (fun _ t ↦ (t 0).val + 2 * (t 1).val + 2) g) = _
  rw [hsplit]
  simp only [map_add]
  exact add4_congr
    (eval_open_step0 (fun t ↦ t 1) (fun t r ↦ fam7Gap t (2 * t 0 + 1 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam7Gap_s3 t hr) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))
    (eval_open_step4 (fun t ↦ t 0 + t 1) (fun t r ↦ fam7Gap t (2 * t 0 + 1 + t 1 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam7Gap_s4 t hr) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))
    (eval_open_step0 (fun _ ↦ 1) (fun t r ↦ fam7Gap t (3 * t 0 + 2 * t 1 + 1 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam7Gap_s5 t hr) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))
    (eval_gap (fun t ↦ fam7Gap t (3 * t 0 + 2 * t 1 + 2)) fun t ↦ by
      have h := fam7Gap_s5 t (r := 1) (by omega)
      rw [show 3 * t 0 + 2 * t 1 + 1 + 1 = 3 * t 0 + 2 * t 1 + 2 by omega] at h
      rw [h]; ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)

/-- Closed-form rational generating function of parallel chain family $C_7$ in `K6`. -/
theorem toK6_fam7Series : toK6 fam7Series = fam7Rat X6 := by
  rw [fam7Series_eq_segSeries_param,
    segSeries_split_right (paramIdx 6 ![3, 6, 2, 2, 2])
      (fun _ t ↦ 2 * (t 0).val + 1) (fun _ t ↦ (t 0).val + 2 * (t 1).val + 2) _ _
      (fun _ _ ↦ by omega),
    map_add, toK6_fam7_part1, toK6_fam7_part2, fam7Rat_def]
  simp only [add_assoc]

end Family7

/-! ### Family $C_8$ -/

section Family8

/-- Finite index set of `(w, i, k, t)` grid parameters for parallel chain family $C_8$. -/
def fam8GridSet (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun g ↦
    12 + 6 * g.1.val + 6 * g.2.1.val + 2 * g.2.2.1.val = n + 3 * (n % 2) ∧
      2 * g.2.2.2.val ≤ g.2.2.1.val

/-- Membership characterization of `fam8GridSet n`. -/
theorem mem_fam8GridSet {n : ℕ}
    {g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)} :
    g ∈ fam8GridSet n ↔
      12 + 6 * g.1.val + 6 * g.2.1.val + 2 * g.2.2.1.val = n + 3 * (n % 2) ∧
        2 * g.2.2.2.val ≤ g.2.2.1.val := by
  simp [fam8GridSet]

/-- Rectangular chain grid attached to each `(w, i, k, t) ∈ fam8GridSet n`. -/
def fam8GridOf (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam8GridSet n) :
    RectChainGrid 5 n (2 * (g.2.2.1.val - 2 * g.2.2.2.val) + 1) (chain8Len n g.1.val g.2.1.val) :=
  chain8Grid n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
    (mem_fam8GridSet.mp hg).1 (mem_fam8GridSet.mp hg).2

/-- Unfolding lemma for `fam8GridOf`. -/
theorem fam8GridOf_def (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam8GridSet n) :
    fam8GridOf n g hg =
      chain8Grid n g.1.val g.2.1.val g.2.2.1.val g.2.2.2.val
        (mem_fam8GridSet.mp hg).1 (mem_fam8GridSet.mp hg).2 := by rfl

/-- Formal generating series of parallel chain family $C_8$. -/
noncomputable def fam8Series : PS6 :=
  gridFamilySeries fam8GridSet
    (fun _ g ↦ 2 * (g.2.2.1.val - 2 * g.2.2.2.val) + 1)
    (fun n g ↦ chain8Len n g.1.val g.2.1.val)
    fam8GridOf

/-- Unfolding lemma for `fam8Series`. -/
theorem fam8Series_def :
    fam8Series =
      gridFamilySeries fam8GridSet
        (fun _ g ↦ 2 * (g.2.2.1.val - 2 * g.2.2.2.val) + 1)
        (fun n g ↦ chain8Len n g.1.val g.2.1.val)
        fam8GridOf := by rfl

/-- Coefficient of `a.gapTuple` in `fam8Series` counts grids in `fam8GridSet n` containing `a`. -/
theorem coeff_fam8Series (n : ℕ) (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp a.gapTuple) fam8Series =
      (((fam8GridSet n).attach.filter fun g ↦ a ∈ (fam8GridOf n g.1 g.2).support).card : ℤ) :=
  coeff_gridFamilySeries fam8GridSet _ _ fam8GridOf n a

private def fam8Gap (t : Fin 5 → ℕ) (s : ℕ) : Fin 6 → ℕ :=
  let W := t 0; let i := t 1; let a := t 2; let b := t 3; let c := t 4
  let s₁ := 1 + i + W; let s₂ := 1 + 2 * i + W
  let s₃ := 2 + 2 * i + W; let s₄ := 3 + 2 * i + 2 * W
  mkGap5 (9 + 3 * W + 6 * i + 2 * (a + b + c))
    (if s ≤ s₁ then 1 + i + s
     else if s ≤ s₂ then 2 + 2 * i + W
     else if s ≤ s₃ then 2 + 2 * i + W + (s - s₂)
     else 3 + 2 * i + W)
    (3 + 2 * i + a + b + W)
    (if s ≤ s₃ then 4 + 3 * i + a + b + c + W
     else if s ≤ s₄ then 4 + 3 * i + a + b + c + W + (s - s₃)
     else 5 + 3 * i + a + b + c + 2 * W)
    (6 + 4 * i + 2 * a + b + c + 2 * W)
    (if s ≤ s₁ then 7 + 4 * i + 2 * (a + b + c) + 2 * W
     else if s ≤ s₂ then 7 + 4 * i + 2 * (a + b + c) + 2 * W + (s - s₁)
     else if s ≤ s₄ then 7 + 5 * i + 2 * (a + b + c) + 2 * W
     else 7 + 5 * i + 2 * (a + b + c) + 2 * W + (s - s₄))

private lemma chain8Elem_gapTuple_eq (n w i k : ℕ)
    (h : 12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2))
    (qp : YoungLattice 2 k) (s : Fin (chain8Len n w i))
    (t : Fin 5 → ℕ) (ht0 : t 0 = 2 * w + (1 - n % 2)) (ht1 : t 1 = i) (ht2 : t 2 = qp.val 0)
    (ht3 : t 3 = qp.val 1 - qp.val 0) (ht4 : t 4 = k - qp.val 1) :
    (chain8Elem n w i k h qp s).gapTuple = fam8Gap t s.val := by
  have hqp : qp.val 0 ≤ qp.val 1 := qp.monotone (by decide)
  have hpk : qp.val 1 ≤ k := qp.le_top 1
  rw [gapTuple_eq_mkGap5, chain8Elem_val_zero, chain8Elem_val_one, chain8Elem_val_two,
    chain8Elem_val_three, chain8Elem_val_four, chain8Coord0_def, chain8Coord1_def,
    chain8Coord2_def, chain8Coord3_def, chain8Coord4_def]
  dsimp only [fam8Gap]
  apply mkGap5_congr
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

private lemma fam8Series_eq_segSeries_param :
    fam8Series =
      segSeries (paramIdx 9 ![3, 6, 2, 2, 2])
        (fun _ t ↦ 3 * (t 0).val + 2 * (t 1).val + 4)
        (fun _ t s ↦ fam8Gap (fun j ↦ (t j).val) s) := by
  rw [fam8Series_def, gridFamilySeries_eq_segSeries]
  refine segSeries_congr_bij _ _ _ _ _ _
    (fun n x _ ↦
      have hg := mem_fam8GridSet.mp x.1.2
      have hqp : (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 0 ≤
          (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1 :=
        (l2ChainElem _ _ _ _).monotone (by decide)
      have hpk : (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1 ≤
          x.1.1.2.2.1.val := (l2ChainElem _ _ _ _).le_top 1
      ![⟨2 * x.1.1.1.val + (1 - n % 2), by omega⟩, x.1.1.2.1,
        ⟨(l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 0, by omega⟩,
        ⟨(l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1 -
          (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 0, by omega⟩,
        ⟨x.1.1.2.2.1.val -
          (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1, by omega⟩])
    ?_ ?_ ?_ ?_ ?_
  · intro n x _
    have hg := mem_fam8GridSet.mp x.1.2
    have hqp : (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 0 ≤
        (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1 :=
      (l2ChainElem _ _ _ _).monotone (by decide)
    have hpk : (l2ChainElem x.1.1.2.2.1.val x.1.1.2.2.2.val hg.2 x.2).val 1 ≤
        x.1.1.2.2.1.val := (l2ChainElem _ _ _ _).le_top 1
    rw [mem_paramIdx, Fin.sum_univ_five]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro n x₁ _ x₂ _ hEq
    rcases x₁ with ⟨⟨⟨w₁, i₁, k₁, t₁⟩, hg₁⟩, r₁⟩
    rcases x₂ with ⟨⟨⟨w₂, i₂, k₂, t₂⟩, hg₂⟩, r₂⟩
    have h1 := mem_fam8GridSet.mp hg₁; have h2 := mem_fam8GridSet.mp hg₂
    have hc0 := congrArg Fin.val (congrFun hEq 0); have hc1 := congrArg Fin.val (congrFun hEq 1)
    have hc2 := congrArg Fin.val (congrFun hEq 2); have hc3 := congrArg Fin.val (congrFun hEq 3)
    have hc4 := congrArg Fin.val (congrFun hEq 4)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h1 h2 hc0 hc1 hc2 hc3 hc4
    obtain ⟨hk, ht, hr⟩ := l2ChainElem_pair_eq_of_gaps h1.2 h2.2 r₁ r₂ hc2 hc3 hc4
    have hw : w₁ = w₂ := Fin.ext (by omega)
    have hi : i₁ = i₂ := Fin.ext (by omega)
    have hk' : k₁ = k₂ := Fin.ext hk
    have ht' : t₁ = t₂ := Fin.ext ht
    subst hw hi hk' ht'
    cases Fin.ext hr
    rfl
  · intro n y hy
    rw [mem_paramIdx, Fin.sum_univ_five] at hy
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hy
    let kVal := (y 2).val + (y 3).val + (y 4).val
    obtain ⟨⟨tL, r⟩, ⟨hq, hp⟩, _⟩ :=
      existsUnique_l2ChainElem kVal (y 2).val ((y 2).val + (y 3).val) (by omega) (by omega)
    let g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
      (⟨(y 0).val / 2, by omega⟩, y 1, ⟨kVal, by omega⟩, ⟨tL.val, by omega⟩)
    have hg : g ∈ fam8GridSet n := by
      rw [mem_fam8GridSet]
      dsimp only [g, kVal]
      omega
    refine ⟨⟨⟨g, hg⟩, r⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
    ext j
    fin_cases j <;> simp [g, kVal, hq, hp]
    omega
  · intro n x _
    rw [chain8Len_def]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro n x _ s hs
    rw [dite_eq_left hs, fam8GridOf_def, chain8Grid_grid]
    exact chain8Elem_gapTuple_eq _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl

private lemma fam8Gap_s0 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ 1 + t 1 + t 0) :
    fam8Gap t r =
      mkGap5 (9 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (1 + t 1 + r)
        (3 + 2 * t 1 + t 2 + t 3 + t 0) (4 + 3 * t 1 + t 2 + t 3 + t 4 + t 0)
        (6 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (7 + 4 * t 1 + 2 * (t 2 + t 3 + t 4) + 2 * t 0) := by
  dsimp only [fam8Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam8Gap_s1 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ t 1) :
    fam8Gap t (1 + t 1 + t 0 + r) =
      mkGap5 (9 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (2 + 2 * t 1 + t 0)
        (3 + 2 * t 1 + t 2 + t 3 + t 0) (4 + 3 * t 1 + t 2 + t 3 + t 4 + t 0)
        (6 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (7 + 4 * t 1 + 2 * (t 2 + t 3 + t 4) + 2 * t 0 + r) := by
  dsimp only [fam8Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam8Gap_s2 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ 1) :
    fam8Gap t (1 + 2 * t 1 + t 0 + r) =
      mkGap5 (9 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (2 + 2 * t 1 + t 0 + r)
        (3 + 2 * t 1 + t 2 + t 3 + t 0) (4 + 3 * t 1 + t 2 + t 3 + t 4 + t 0)
        (6 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (7 + 5 * t 1 + 2 * (t 2 + t 3 + t 4) + 2 * t 0) := by
  dsimp only [fam8Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam8Gap_s3 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ 1 + t 0) :
    fam8Gap t (2 + 2 * t 1 + t 0 + r) =
      mkGap5 (9 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (3 + 2 * t 1 + t 0)
        (3 + 2 * t 1 + t 2 + t 3 + t 0) (4 + 3 * t 1 + t 2 + t 3 + t 4 + t 0 + r)
        (6 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (7 + 5 * t 1 + 2 * (t 2 + t 3 + t 4) + 2 * t 0) := by
  dsimp only [fam8Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam8Gap_s4 (t : Fin 5 → ℕ) {r : ℕ} (hr : r ≤ t 0) :
    fam8Gap t (3 + 2 * t 1 + 2 * t 0 + r) =
      mkGap5 (9 + 3 * t 0 + 6 * t 1 + 2 * (t 2 + t 3 + t 4)) (3 + 2 * t 1 + t 0)
        (3 + 2 * t 1 + t 2 + t 3 + t 0) (5 + 3 * t 1 + t 2 + t 3 + t 4 + 2 * t 0)
        (6 + 4 * t 1 + 2 * t 2 + t 3 + t 4 + 2 * t 0)
        (7 + 5 * t 1 + 2 * (t 2 + t 3 + t 4) + 2 * t 0 + r) := by
  dsimp only [fam8Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma toK6_fam8_part1 :
    toK6 (segSeries (paramIdx 9 ![3, 6, 2, 2, 2])
      (fun _ t ↦ 2 + 2 * (t 1).val + (t 0).val)
      (fun _ t s ↦ fam8Gap (fun j ↦ (t j).val) s)) =
    openSegRat X6 ![0, 0, 0, 0, 1, 0] ![0, 0, 0, 0, 0, 1]
      ![2, 1, 2, 1, 2, 1] ![2, 1, 2, 1, 1, 2]
      ![![1, 0, 1, 0, 1, 0], ![2, 0, 1, 1, 1, 1], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![1, 0, 1, 0, 0, 1], ![2, 0, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] +
    openSegRat X6 ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]
      ![2, 1, 2, 1, 1, 2] ![2, 1, 2, 1, 1, 2]
      ![![1, 0, 1, 0, 0, 1], ![2, 0, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![1, 0, 1, 0, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] +
    openSegRat X6 ![0, 0, 0, 0, 1, 0] ![0, 0, 0, 0, 0, 1]
      ![2, 1, 2, 1, 1, 2] ![2, 1, 2, 1, 0, 3]
      ![![1, 0, 1, 0, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![1, 0, 1, 0, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] := by
  let P := paramIdx 9 ![3, 6, 2, 2, 2]
  let g : ∀ n, (Fin 5 → Fin (n + 1)) → ℕ → Fin 6 → ℕ :=
    fun _ t s ↦ fam8Gap (fun j ↦ (t j).val) s
  have hsplit :
      segSeries P (fun _ t ↦ 2 + 2 * (t 1).val + (t 0).val) g =
        segSeries P (fun _ t ↦ 1 + (t 1).val + (t 0).val) g +
        segSeries P (fun _ t ↦ (t 1).val) (fun n t r ↦ g n t (1 + (t 1).val + (t 0).val + r)) +
        segSeries P (fun _ _ ↦ 1) (fun n t r ↦ g n t (1 + 2 * (t 1).val + (t 0).val + r)) := by
    rw [segSeries_split_right P (fun _ t ↦ 1 + 2 * (t 1).val + (t 0).val) (fun _ _ ↦ 1) _ g
        (fun _ _ ↦ by omega)]
    rw [segSeries_split_right P (fun _ t ↦ 1 + (t 1).val + (t 0).val) (fun _ t ↦ (t 1).val) _ g
        (fun _ _ ↦ by omega)]
  change toK6 (segSeries P (fun _ t ↦ 2 + 2 * (t 1).val + (t 0).val) g) = _
  rw [hsplit]
  simp only [map_add]
  exact add3_congr
    (eval_open_step0 (fun t ↦ 1 + t 1 + t 0) fam8Gap _ _ _ _ _ _
      (fun t _ hr ↦ fam8Gap_s0 t hr) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))
    (eval_open_step4 (fun t ↦ t 1) (fun t r ↦ fam8Gap t (1 + t 1 + t 0 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam8Gap_s1 t hr) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))
    (eval_open_step0 (fun _ ↦ 1) (fun t r ↦ fam8Gap t (1 + 2 * t 1 + t 0 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam8Gap_s2 t hr) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))

private lemma toK6_fam8_part2 :
    toK6 (segSeries (paramIdx 9 ![3, 6, 2, 2, 2])
      (fun _ t ↦ 2 * (t 0).val + 2)
      (fun _ t r ↦ fam8Gap (fun j ↦ (t j).val) (2 + 2 * (t 1).val + (t 0).val + r))) =
    openSegRat X6 ![0, 0, 1, 0, 0, 0] ![0, 0, 0, 1, 0, 0]
      ![2, 1, 2, 1, 0, 3] ![2, 1, 1, 2, 0, 3]
      ![![1, 0, 1, 0, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![1, 0, 0, 1, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] +
    openSegRat X6 ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]
      ![2, 1, 1, 2, 0, 3] ![2, 1, 1, 2, 0, 3]
      ![![1, 0, 0, 1, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]]
      ![![0, 1, 0, 1, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] +
    coneRat X6 ![2, 1, 1, 2, 0, 3]
      ![![0, 1, 0, 1, 0, 1], ![1, 1, 1, 1, 0, 2], ![0, 0, 1, 0, 1, 0],
        ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0]] := by
  let P := paramIdx 9 ![3, 6, 2, 2, 2]
  let g : ∀ n, (Fin 5 → Fin (n + 1)) → ℕ → Fin 6 → ℕ :=
    fun _ t r ↦ fam8Gap (fun j ↦ (t j).val) (2 + 2 * (t 1).val + (t 0).val + r)
  have hsplit :
      segSeries P (fun _ t ↦ 2 * (t 0).val + 2) g =
        segSeries P (fun _ t ↦ 1 + (t 0).val) g +
        segSeries P (fun _ t ↦ (t 0).val)
          (fun n t r ↦ fam8Gap (fun j ↦ (t j).val) (3 + 2 * (t 1).val + 2 * (t 0).val + r)) +
        gapSeries P
          (fun n t ↦ fam8Gap (fun j ↦ (t j).val) (3 + 2 * (t 1).val + 3 * (t 0).val)) := by
    rw [segSeries_split_right P (fun _ t ↦ 2 * (t 0).val + 1) (fun _ _ ↦ 1) _ g
        (fun _ _ ↦ by omega), segSeries_one]
    rw [segSeries_split_right P (fun _ t ↦ 1 + (t 0).val) (fun _ t ↦ (t 0).val) _ g
        (fun _ _ ↦ by omega)]
    refine add3_congr rfl ?_ ?_
    · refine segSeries_congr P _ _ _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ ?_)
      dsimp only [g]; congr 1; omega
    · refine gapSeries_congr_bij P _ P _ (fun _ ↦ ⟨fun x _ ↦ x, fun _ hx ↦ hx,
        fun _ _ _ _ h ↦ h, fun y hy ↦ ⟨y, hy, rfl⟩, fun _ _ ↦ ?_⟩)
      dsimp only [g]; congr 1; omega
  change toK6 (segSeries P (fun _ t ↦ 2 * (t 0).val + 2) g) = _
  rw [hsplit]
  simp only [map_add]
  exact add3_congr
    (eval_open_step2 (fun t ↦ 1 + t 0) (fun t r ↦ fam8Gap t (2 + 2 * t 1 + t 0 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam8Gap_s3 t hr) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))
    (eval_open_step4 (fun t ↦ t 0) (fun t r ↦ fam8Gap t (3 + 2 * t 1 + 2 * t 0 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam8Gap_s4 t hr) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega))
    (eval_gap (fun t ↦ fam8Gap t (3 + 2 * t 1 + 3 * t 0)) fun t ↦ by
      have h := fam8Gap_s4 t (r := t 0) (by omega)
      rw [show 3 + 2 * t 1 + 2 * t 0 + t 0 = 3 + 2 * t 1 + 3 * t 0 by omega] at h
      rw [h]; ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_five] <;> omega)

/-- Closed-form rational generating function of parallel chain family $C_8$ in `K6`. -/
theorem toK6_fam8Series : toK6 fam8Series = fam8Rat X6 := by
  rw [fam8Series_eq_segSeries_param,
    segSeries_split_right (paramIdx 9 ![3, 6, 2, 2, 2])
      (fun _ t ↦ 2 + 2 * (t 1).val + (t 0).val) (fun _ t ↦ 2 * (t 0).val + 2) _ _
      (fun _ _ ↦ by omega),
    map_add, toK6_fam8_part1, toK6_fam8_part2, fam8Rat_def]
  simp only [add_assoc]

end Family8

/-! ### Family $C_9$ -/

section Family9

/-- Finite index set of `(w, k, t)` grid parameters for parallel chain family $C_9$. -/
def fam9GridSet (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun g ↦
    2 * g.2.1.val + 3 * (n % 2) + 6 * g.1.val = n ∧ 2 * g.2.2.val ≤ g.2.1.val

/-- Membership characterization of `fam9GridSet n`. -/
theorem mem_fam9GridSet {n : ℕ} {g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)} :
    g ∈ fam9GridSet n ↔
      2 * g.2.1.val + 3 * (n % 2) + 6 * g.1.val = n ∧ 2 * g.2.2.val ≤ g.2.1.val := by
  simp [fam9GridSet]

/-- Rectangular chain grid attached to each `(w, k, t) ∈ fam9GridSet n`. -/
def fam9GridOf (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (hg : g ∈ fam9GridSet n) :
    RectChainGrid 5 n (2 * (g.2.1.val - 2 * g.2.2.val) + 1) (chain9Len n g.1.val) :=
  chain9Grid n g.1.val g.2.1.val g.2.2.val (mem_fam9GridSet.mp hg).1 (mem_fam9GridSet.mp hg).2

/-- Unfolding lemma for `fam9GridOf`. -/
theorem fam9GridOf_def (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (hg : g ∈ fam9GridSet n) :
    fam9GridOf n g hg =
      chain9Grid n g.1.val g.2.1.val g.2.2.val
        (mem_fam9GridSet.mp hg).1 (mem_fam9GridSet.mp hg).2 := by rfl

/-- Formal generating series of parallel chain family $C_9$. -/
noncomputable def fam9Series : PS6 :=
  gridFamilySeries fam9GridSet
    (fun _ g ↦ 2 * (g.2.1.val - 2 * g.2.2.val) + 1)
    (fun n g ↦ chain9Len n g.1.val)
    fam9GridOf

/-- Unfolding lemma for `fam9Series`. -/
theorem fam9Series_def :
    fam9Series =
      gridFamilySeries fam9GridSet
        (fun _ g ↦ 2 * (g.2.1.val - 2 * g.2.2.val) + 1)
        (fun n g ↦ chain9Len n g.1.val)
        fam9GridOf := by rfl

/-- Coefficient of `a.gapTuple` in `fam9Series` counts grids in `fam9GridSet n` containing `a`. -/
theorem coeff_fam9Series (n : ℕ) (a : YoungLattice 5 n) :
    MvPowerSeries.coeff (toExp a.gapTuple) fam9Series =
      (((fam9GridSet n).attach.filter fun g ↦ a ∈ (fam9GridOf n g.1 g.2).support).card : ℤ) :=
  coeff_gridFamilySeries fam9GridSet _ _ fam9GridOf n a

private def fam9Gap (t : Fin 4 → ℕ) (s : ℕ) : Fin 6 → ℕ :=
  let W := t 0; let a := t 1; let b := t 2; let c := t 3
  mkGap5 (3 * W + 2 * (a + b + c))
    (if s ≤ W then s else W)
    (a + b + W)
    (if s ≤ W then a + b + c + W
     else if s ≤ 2 * W then a + b + c + W + (s - W)
     else a + b + c + 2 * W)
    (2 * a + b + c + 2 * W)
    (if s ≤ 2 * W then 2 * (a + b + c) + 2 * W else 2 * (a + b + c) + 2 * W + (s - 2 * W))

private lemma chain9Elem_gapTuple_eq (n w k : ℕ)
    (h : 2 * k + 3 * (n % 2) + 6 * w = n)
    (qp : YoungLattice 2 k) (s : Fin (chain9Len n w))
    (t : Fin 4 → ℕ) (ht0 : t 0 = 2 * w + n % 2) (ht1 : t 1 = qp.val 0)
    (ht2 : t 2 = qp.val 1 - qp.val 0) (ht3 : t 3 = k - qp.val 1) :
    (chain9Elem n w k h qp s).gapTuple = fam9Gap t s.val := by
  have hqp : qp.val 0 ≤ qp.val 1 := qp.monotone (by decide)
  have hpk : qp.val 1 ≤ k := qp.le_top 1
  rw [gapTuple_eq_mkGap5, chain9Elem_val_zero, chain9Elem_val_one, chain9Elem_val_two,
    chain9Elem_val_three, chain9Elem_val_four, chain9Coord0_def, chain9Coord1_def,
    chain9Coord2_def, chain9Coord3_def, chain9Coord4_def]
  dsimp only [fam9Gap]
  apply mkGap5_congr
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

private lemma fam9Series_eq_segSeries_param :
    fam9Series =
      segSeries (paramIdx 0 ![3, 2, 2, 2])
        (fun _ t ↦ 3 * (t 0).val + 1)
        (fun _ t s ↦ fam9Gap (fun j ↦ (t j).val) s) := by
  rw [fam9Series_def, gridFamilySeries_eq_segSeries]
  refine segSeries_congr_bij _ _ _ _ _ _
    (fun n x _ ↦
      have hg := mem_fam9GridSet.mp x.1.2
      have hqp : (l2ChainElem x.1.1.2.1.val x.1.1.2.2.val hg.2 x.2).val 0 ≤
          (l2ChainElem x.1.1.2.1.val x.1.1.2.2.val hg.2 x.2).val 1 :=
        (l2ChainElem _ _ _ _).monotone (by decide)
      have hpk : (l2ChainElem x.1.1.2.1.val x.1.1.2.2.val hg.2 x.2).val 1 ≤
          x.1.1.2.1.val := (l2ChainElem _ _ _ _).le_top 1
      ![⟨2 * x.1.1.1.val + n % 2, by omega⟩,
        ⟨(l2ChainElem x.1.1.2.1.val x.1.1.2.2.val hg.2 x.2).val 0, by omega⟩,
        ⟨(l2ChainElem x.1.1.2.1.val x.1.1.2.2.val hg.2 x.2).val 1 -
          (l2ChainElem x.1.1.2.1.val x.1.1.2.2.val hg.2 x.2).val 0, by omega⟩,
        ⟨x.1.1.2.1.val -
          (l2ChainElem x.1.1.2.1.val x.1.1.2.2.val hg.2 x.2).val 1, by omega⟩])
    ?_ ?_ ?_ ?_ ?_
  · intro n x _
    have hg := mem_fam9GridSet.mp x.1.2
    have hqp : (l2ChainElem x.1.1.2.1.val x.1.1.2.2.val hg.2 x.2).val 0 ≤
        (l2ChainElem x.1.1.2.1.val x.1.1.2.2.val hg.2 x.2).val 1 :=
      (l2ChainElem _ _ _ _).monotone (by decide)
    have hpk : (l2ChainElem x.1.1.2.1.val x.1.1.2.2.val hg.2 x.2).val 1 ≤
        x.1.1.2.1.val := (l2ChainElem _ _ _ _).le_top 1
    rw [mem_paramIdx, Fin.sum_univ_four]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro n x₁ _ x₂ _ hEq
    rcases x₁ with ⟨⟨⟨w₁, k₁, t₁⟩, hg₁⟩, r₁⟩
    rcases x₂ with ⟨⟨⟨w₂, k₂, t₂⟩, hg₂⟩, r₂⟩
    have h1 := mem_fam9GridSet.mp hg₁; have h2 := mem_fam9GridSet.mp hg₂
    have hc0 := congrArg Fin.val (congrFun hEq 0); have hc1 := congrArg Fin.val (congrFun hEq 1)
    have hc2 := congrArg Fin.val (congrFun hEq 2); have hc3 := congrArg Fin.val (congrFun hEq 3)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 hc0 hc1 hc2 hc3
    obtain ⟨hk, ht, hr⟩ := l2ChainElem_pair_eq_of_gaps h1.2 h2.2 r₁ r₂ hc1 hc2 hc3
    have hw : w₁ = w₂ := Fin.ext (by omega)
    have hk' : k₁ = k₂ := Fin.ext hk
    have ht' : t₁ = t₂ := Fin.ext ht
    subst hw hk' ht'
    cases Fin.ext hr
    rfl
  · intro n y hy
    rw [mem_paramIdx, Fin.sum_univ_four] at hy
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hy
    let kVal := (y 1).val + (y 2).val + (y 3).val
    obtain ⟨⟨tL, r⟩, ⟨hq, hp⟩, _⟩ :=
      existsUnique_l2ChainElem kVal (y 1).val ((y 1).val + (y 2).val) (by omega) (by omega)
    let g : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
      (⟨(y 0).val / 2, by omega⟩, ⟨kVal, by omega⟩, ⟨tL.val, by omega⟩)
    have hg : g ∈ fam9GridSet n := by
      rw [mem_fam9GridSet]
      dsimp only [g, kVal]
      omega
    refine ⟨⟨⟨g, hg⟩, r⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
    ext j
    fin_cases j <;> simp [g, kVal, hq, hp]
    omega
  · intro n x _
    rw [chain9Len_def]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro n x _ s hs
    rw [dite_eq_left hs, fam9GridOf_def, chain9Grid_grid]
    exact chain9Elem_gapTuple_eq _ _ _ _ _ _ _ rfl rfl rfl rfl

private lemma fam9Gap_s0 (t : Fin 4 → ℕ) {r : ℕ} (hr : r ≤ t 0) :
    fam9Gap t r =
      mkGap5 (3 * t 0 + 2 * (t 1 + t 2 + t 3)) r (t 1 + t 2 + t 0)
        (t 1 + t 2 + t 3 + t 0) (2 * t 1 + t 2 + t 3 + 2 * t 0)
        (2 * (t 1 + t 2 + t 3) + 2 * t 0) := by
  dsimp only [fam9Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam9Gap_s1 (t : Fin 4 → ℕ) {r : ℕ} (hr : r ≤ t 0) :
    fam9Gap t (t 0 + r) =
      mkGap5 (3 * t 0 + 2 * (t 1 + t 2 + t 3)) (t 0) (t 1 + t 2 + t 0)
        (t 1 + t 2 + t 3 + t 0 + r) (2 * t 1 + t 2 + t 3 + 2 * t 0)
        (2 * (t 1 + t 2 + t 3) + 2 * t 0) := by
  dsimp only [fam9Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

private lemma fam9Gap_s2 (t : Fin 4 → ℕ) {r : ℕ} (hr : r ≤ t 0) :
    fam9Gap t (2 * t 0 + r) =
      mkGap5 (3 * t 0 + 2 * (t 1 + t 2 + t 3)) (t 0) (t 1 + t 2 + t 0)
        (t 1 + t 2 + t 3 + 2 * t 0) (2 * t 1 + t 2 + t 3 + 2 * t 0)
        (2 * (t 1 + t 2 + t 3) + 2 * t 0 + r) := by
  dsimp only [fam9Gap]; apply mkGap5_congr <;> (try split_ifs) <;> omega

/-- Closed-form rational generating function of parallel chain family $C_9$ in `K6`. -/
theorem toK6_fam9Series : toK6 fam9Series = fam9Rat X6 := by
  rw [fam9Series_eq_segSeries_param]
  let P := paramIdx 0 ![3, 2, 2, 2]
  let g : ∀ n, (Fin 4 → Fin (n + 1)) → ℕ → Fin 6 → ℕ :=
    fun _ t s ↦ fam9Gap (fun j ↦ (t j).val) s
  have hsplit :
      segSeries P (fun _ t ↦ 3 * (t 0).val + 1) g =
        segSeries P (fun _ t ↦ (t 0).val) g +
        segSeries P (fun _ t ↦ (t 0).val) (fun n t r ↦ g n t ((t 0).val + r)) +
        segSeries P (fun _ t ↦ (t 0).val) (fun n t r ↦ g n t (2 * (t 0).val + r)) +
        gapSeries P (fun n t ↦ g n t (3 * (t 0).val)) := by
    rw [segSeries_split_right P (fun _ t ↦ 3 * (t 0).val) (fun _ _ ↦ 1) _ g (fun _ _ ↦ by omega),
        segSeries_one]
    rw [segSeries_split_right P (fun _ t ↦ 2 * (t 0).val) (fun _ t ↦ (t 0).val) _ g
        (fun _ _ ↦ by omega)]
    rw [segSeries_split_right P (fun _ t ↦ (t 0).val) (fun _ t ↦ (t 0).val) _ g
        (fun _ _ ↦ by omega)]
    simp only [add_zero]
  change toK6 (segSeries P (fun _ t ↦ 3 * (t 0).val + 1) g) = fam9Rat X6
  rw [hsplit, fam9Rat_def]
  simp only [map_add]
  exact add4_congr
    (eval_open_step0 (fun t ↦ t 0) fam9Gap _ _ _ _ _ _
      (fun t _ hr ↦ by rw [zero_add]; exact fam9Gap_s0 t hr) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_four] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_four] <;> omega))
    (eval_open_step2 (fun t ↦ t 0) (fun t r ↦ fam9Gap t (t 0 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam9Gap_s1 t hr) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_four] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_four] <;> omega))
    (eval_open_step4 (fun t ↦ t 0) (fun t r ↦ fam9Gap t (2 * t 0 + r)) _ _ _ _ _ _
      (fun t _ hr ↦ fam9Gap_s2 t hr) (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_four] <;> omega)
      (fun _ ↦ by ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_four] <;> omega))
    (eval_gap (fun t ↦ fam9Gap t (3 * t 0)) fun t ↦ by
      have h := fam9Gap_s2 t (r := t 0) (by omega)
      rw [show 2 * t 0 + t 0 = 3 * t 0 by omega] at h
      rw [h]; ext c; fin_cases c <;> simp [mkGap5, coneGap_apply, Fin.sum_univ_four] <;> omega)

end Family9

end Papers.arxiv_2212_02700
