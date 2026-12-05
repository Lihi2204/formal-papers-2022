module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Amigó, Angel Giménez, "A simplified
   algorithm for the topological entropy of multimodal maps", arXiv:2204.05722 (v1),
   https://arxiv.org/abs/2204.05722, DOI: https://doi.org/10.3390/e16020627. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05722.ExamplesBase
public import Papers.arxiv_2204_05722.LapCounting
public import PaperLib.Dynamics.TopologicalEntropy.LapEntropy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Section 6.4 Piecewise Linear Maps and Section 3 Transversal Errata

Re-exports `Papers.arxiv_2204_05722.ExamplesBase` (Sections 6.1–6.3) and formalizes Section 6.4
and the Section 3 literal transversal-crossing counterexamples of Amigó and Giménez, *"A simplified
algorithm for the topological entropy of multimodal maps"*, `arXiv:2204.05722v1`:

- `Papers.arxiv_2204_05722.fourModalEx`, `Papers.arxiv_2204_05722.fiveModalEx`:
  the non-smooth, boundary-anchored piecewise linear 4-modal and 5-modal maps of constant slope
  $\pm 3/2$ on $[0, 1]$ with exact Bowen–Dinaburg topological entropy $\log(3/2)$.
- `Papers.arxiv_2204_05722.refute_literal_transversal_single_index`,
  `Papers.arxiv_2204_05722.refute_literal_transversal_deriv`:
  Section 3 counterexamples refuting the literal single-index and nonzero-derivative clauses of
  $s_\nu^i$ (`SIMPLIFIEDALGOarXiv2022.tex:436-439`).

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:436-439`: `refute_literal_transversal_single_index`,
  `refute_literal_transversal_deriv`.
- `SIMPLIFIEDALGOarXiv2022.tex:764-775, 841-862, 913-938`: re-exported from `ExamplesBase`.
- `SIMPLIFIEDALGOarXiv2022.tex:992-1026`: `fourModalEx`, `fourModalEx_crit_vals`,
  `fourModalEx_endpoints`, `fourModalEx_isMultimodal`, `fourModalEx_isBoundaryAnchored`,
  `fourModalEx_coverEntropy`, `fiveModalEx`, `fiveModalEx_crit_vals`, `fiveModalEx_endpoints`,
  `fiveModalEx_isMultimodal`, `fiveModalEx_isBoundaryAnchored`, `fiveModalEx_coverEntropy`.

## Formalization Notes

- `SIMPLIFIEDALGOarXiv2022.tex:436-439` ($s_\nu^i$): literal clauses fail for pre-critical
  hits (`refute_literal_transversal_single_index`) and horizontal inflections
  (`refute_literal_transversal_deriv`).
- `SIMPLIFIEDALGOarXiv2022.tex:766-771, 915-929` (§6.1, §6.3): see `ExamplesBase`.
- None for Sections 6.2 and 6.4.
-/

public section

namespace Papers.arxiv_2204_05722

open Set

/-! ### Private Piecewise-Affine Helpers -/

private lemma continuousOn_of_piecewiseAffine {f : ℝ → ℝ} {a b s : ℝ} {M : ℕ}
    {t : Fin (M + 1) → ℝ} (ht : Order.IsIntervalSubdivision t a b)
    (haff : ∀ i : Fin M, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), ∀ y ∈ Icc (t i.castSucc) (t i.succ),
        f y - f x = σ * s * (y - x)) :
    ContinuousOn f (Icc a b) := by
  have hcell : ∀ i : Fin M, ContinuousOn f (Icc (t i.castSucc) (t i.succ)) := fun i ↦ by
    obtain ⟨σ, _, hi⟩ := haff i
    have h0 : t i.castSucc ∈ Icc (t i.castSucc) (t i.succ) :=
      ⟨le_rfl, ht.apply_castSucc_le_succ i⟩
    have heq : EqOn f (fun y ↦ f (t i.castSucc) + σ * s * (y - t i.castSucc))
        (Icc (t i.castSucc) (t i.succ)) := fun y hy ↦ by
      linarith [hi (t i.castSucc) h0 y hy]
    have hcont : Continuous (fun y : ℝ ↦ f (t i.castSucc) + σ * s * (y - t i.castSucc)) := by
      fun_prop
    exact hcont.continuousOn.congr heq
  have hprefix : ∀ (k : ℕ) (hk : k ≤ M),
      ContinuousOn f (Icc (t 0) (t ⟨k, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (continuous_const (y := f (t 0))).continuousOn.congr fun y hy ↦ by
        simp only [show (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)) = 0 from rfl, mem_Icc] at hy
        rw [le_antisymm hy.2 hy.1]
    | succ k ih =>
      intro hk
      have hle1 : t 0 ≤ t ⟨k, by omega⟩ := ht.monotone (Fin.zero_le _)
      have hle2 : t ⟨k, by omega⟩ ≤ t ⟨k + 1, by omega⟩ :=
        ht.apply_castSucc_le_succ ⟨k, by omega⟩
      have hunion : Icc (t 0) (t ⟨k, by omega⟩) ∪
          Icc (t ⟨k, by omega⟩) (t ⟨k + 1, by omega⟩) =
          Icc (t 0) (t ⟨k + 1, by omega⟩) :=
        Icc_union_Icc_eq_Icc hle1 hle2
      rw [← hunion]
      exact (ih (by omega)).union_of_isClosed (hcell ⟨k, by omega⟩) isClosed_Icc isClosed_Icc
  have hM := hprefix M le_rfl
  rwa [ht.apply_zero, show (⟨M, by omega⟩ : Fin (M + 1)) = Fin.last M from rfl,
    ht.apply_last] at hM

private lemma mapsTo_of_piecewiseAffine {f : ℝ → ℝ} {a b s : ℝ} {M : ℕ} (hM : 0 < M)
    {t : Fin (M + 1) → ℝ} (ht : Order.IsIntervalSubdivision t a b)
    (hnodes : ∀ k : Fin (M + 1), f (t k) ∈ Icc a b)
    (haff : ∀ i : Fin M, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), ∀ y ∈ Icc (t i.castSucc) (t i.succ),
        f y - f x = σ * s * (y - x)) :
    MapsTo f (Icc a b) (Icc a b) := fun x hx ↦ by
  obtain ⟨i, hx_mem⟩ := mem_iUnion.mp ((ht.iUnion_Icc_castSucc_succ hM) ▸ hx)
  obtain ⟨σ, _, hi⟩ := haff i
  have hlo : t i.castSucc ∈ Icc (t i.castSucc) (t i.succ) :=
    ⟨le_rfl, ht.apply_castSucc_le_succ i⟩
  have hhi : t i.succ ∈ Icc (t i.castSucc) (t i.succ) :=
    ⟨ht.apply_castSucc_le_succ i, le_rfl⟩
  have h1 := hi (t i.castSucc) hlo x hx_mem
  have h2 := hi x hx_mem (t i.succ) hhi
  have hml := hnodes i.castSucc
  have hmr := hnodes i.succ
  rcases le_total 0 (σ * s) with hpos | hneg
  · have d1 : 0 ≤ σ * s * (x - t i.castSucc) := mul_nonneg hpos (sub_nonneg.mpr hx_mem.1)
    have d2 : 0 ≤ σ * s * (t i.succ - x) := mul_nonneg hpos (sub_nonneg.mpr hx_mem.2)
    exact ⟨by linarith [hml.1], by linarith [hmr.2]⟩
  · have d1 : σ * s * (x - t i.castSucc) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hx_mem.1)
    have d2 : σ * s * (t i.succ - x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hx_mem.2)
    exact ⟨by linarith [hmr.1], by linarith [hml.2]⟩

private lemma isMultimodal_of_piecewiseSlope {f : ℝ → ℝ} {l : ℕ} (hl : 0 < l)
    {c : Fin l → ℝ} (hc_strict : StrictMono c) (hc_mem : ∀ k : Fin l, c k ∈ Ioo (0 : ℝ) 1)
    (hnodes : ∀ k : Fin (l + 2), f (bp 0 1 c k) ∈ Icc (0 : ℝ) 1)
    (haff : ∀ j : Fin (l + 1),
      ∀ x ∈ Icc (bp 0 1 c j.castSucc) (bp 0 1 c j.succ),
      ∀ y ∈ Icc (bp 0 1 c j.castSucc) (bp 0 1 c j.succ),
        f y - f x = (if Even j.1 then (1 : ℝ) else -1) * (3 / 2) * (y - x)) :
    IsMultimodal f 0 1 l c true := by
  have hbp_strict : StrictMono (bp 0 1 c) := by
    intro i₁ i₂ hi
    have hi_lt : i₁.1 < i₂.1 := hi
    simp only [bp_def]
    split_ifs with h10 h1l h20 h2l h20' h2l'
    · omega
    · exact zero_lt_one
    · exact (hc_mem ⟨i₂.1 - 1, by omega⟩).1
    · omega
    · omega
    · omega
    · omega
    · exact (hc_mem ⟨i₁.1 - 1, by omega⟩).2
    · exact hc_strict (Fin.mk_lt_mk.mpr (by omega))
  have ht : Order.IsIntervalSubdivision (bp 0 1 c) 0 1 :=
    Order.isIntervalSubdivision_iff.mpr ⟨hbp_strict.monotone, bp_zero 0 1 c, bp_last 0 1 c⟩
  have haff' : ∀ j : Fin (l + 1), ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ Icc (bp 0 1 c j.castSucc) (bp 0 1 c j.succ),
      ∀ y ∈ Icc (bp 0 1 c j.castSucc) (bp 0 1 c j.succ),
        f y - f x = σ * (3 / 2) * (y - x) := fun j ↦ by
    refine ⟨if Even j.1 then 1 else -1, ?_, haff j⟩
    split_ifs <;> simp
  refine ⟨hl, zero_lt_one, hc_strict, hc_mem,
    continuousOn_of_piecewiseAffine ht haff',
    mapsTo_of_piecewiseAffine (Nat.succ_pos l) ht hnodes haff', fun j ↦ ?_⟩
  split_ifs with hj
  · have hev : Even j.1 := by simpa using hj
    intro x hx y hy hxy
    have hdiff := haff j x hx y hy
    simp only [hev, ↓reduceIte, one_mul] at hdiff
    nlinarith [sub_pos.mpr hxy]
  · have hodd : ¬ Even j.1 := by simpa using hj
    intro x hx y hy hxy
    have hdiff := haff j x hx y hy
    simp only [hodd, ↓reduceIte] at hdiff
    nlinarith [sub_pos.mpr hxy]

/-! ### Section 6.4: Piecewise Linear 4-Modal and 5-Modal Maps -/

/-- Piecewise linear 4-modal boundary-anchored map of constant slope $\pm 3/2$ on $[0, 1]$ with
critical points $3/10, 23/60, 7/15, 11/20$. -/
noncomputable def fourModalEx (x : ℝ) : ℝ :=
  if x ≤ 3 / 10 then (3 / 2) * x
  else if x ≤ 23 / 60 then 9 / 10 - (3 / 2) * x
  else if x ≤ 7 / 15 then (3 / 2) * x - 1 / 4
  else if x ≤ 11 / 20 then 23 / 20 - (3 / 2) * x
  else (3 / 2) * x - 1 / 2

/-- Definitional expansion of `fourModalEx`. -/
lemma fourModalEx_def :
    fourModalEx = fun x : ℝ ↦
      if x ≤ 3 / 10 then (3 / 2) * x
      else if x ≤ 23 / 60 then 9 / 10 - (3 / 2) * x
      else if x ≤ 7 / 15 then (3 / 2) * x - 1 / 4
      else if x ≤ 11 / 20 then 23 / 20 - (3 / 2) * x
      else (3 / 2) * x - 1 / 2 := by
  unfold fourModalEx; rfl

/-- Evaluation of `fourModalEx` at `x`. -/
@[simp]
lemma fourModalEx_apply (x : ℝ) :
    fourModalEx x =
      if x ≤ 3 / 10 then (3 / 2) * x
      else if x ≤ 23 / 60 then 9 / 10 - (3 / 2) * x
      else if x ≤ 7 / 15 then (3 / 2) * x - 1 / 4
      else if x ≤ 11 / 20 then 23 / 20 - (3 / 2) * x
      else (3 / 2) * x - 1 / 2 := by
  unfold fourModalEx; rfl

/-- Critical values of `fourModalEx` at $3/10, 23/60, 7/15, 11/20$. -/
lemma fourModalEx_crit_vals :
    fourModalEx (3 / 10) = 9 / 20 ∧ fourModalEx (23 / 60) = 13 / 40 ∧
      fourModalEx (7 / 15) = 9 / 20 ∧ fourModalEx (11 / 20) = 13 / 40 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [fourModalEx_apply]

/-- Endpoint values of `fourModalEx` at $0$ and $1$. -/
lemma fourModalEx_endpoints : fourModalEx 0 = 0 ∧ fourModalEx 1 = 1 := by
  refine ⟨?_, ?_⟩ <;> norm_num [fourModalEx_apply]

private lemma fourModalEx_eq_0 {x : ℝ} (hx : x ≤ 3 / 10) :
    fourModalEx x = (3 / 2) * x := by
  simp only [fourModalEx_apply, hx, ↓reduceIte]

private lemma fourModalEx_eq_1 {x : ℝ} (hx1 : 3 / 10 ≤ x) (hx2 : x ≤ 23 / 60) :
    fourModalEx x = 9 / 10 - (3 / 2) * x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · norm_num [fourModalEx_apply]
  · have h1 : ¬ x ≤ 3 / 10 := not_le.mpr hlt
    simp only [fourModalEx_apply, h1, hx2, ↓reduceIte]

private lemma fourModalEx_eq_2 {x : ℝ} (hx1 : 23 / 60 ≤ x) (hx2 : x ≤ 7 / 15) :
    fourModalEx x = (3 / 2) * x - 1 / 4 := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · norm_num [fourModalEx_apply]
  · have h1 : ¬ x ≤ 3 / 10 := by linarith
    have h2 : ¬ x ≤ 23 / 60 := not_le.mpr hlt
    simp only [fourModalEx_apply, h1, h2, hx2, ↓reduceIte]

private lemma fourModalEx_eq_3 {x : ℝ} (hx1 : 7 / 15 ≤ x) (hx2 : x ≤ 11 / 20) :
    fourModalEx x = 23 / 20 - (3 / 2) * x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · norm_num [fourModalEx_apply]
  · have h1 : ¬ x ≤ 3 / 10 := by linarith
    have h2 : ¬ x ≤ 23 / 60 := by linarith
    have h3 : ¬ x ≤ 7 / 15 := not_le.mpr hlt
    simp only [fourModalEx_apply, h1, h2, h3, hx2, ↓reduceIte]

private lemma fourModalEx_eq_4 {x : ℝ} (hx1 : 11 / 20 ≤ x) :
    fourModalEx x = (3 / 2) * x - 1 / 2 := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · norm_num [fourModalEx_apply]
  · have h1 : ¬ x ≤ 3 / 10 := by linarith
    have h2 : ¬ x ≤ 23 / 60 := by linarith
    have h3 : ¬ x ≤ 7 / 15 := by linarith
    have h4 : ¬ x ≤ 11 / 20 := not_le.mpr hlt
    simp only [fourModalEx_apply, h1, h2, h3, h4, ↓reduceIte]

private lemma fourModalEx_aff (j : Fin 5) :
    ∀ x ∈ Icc (bp 0 1 (![3 / 10, 23 / 60, 7 / 15, 11 / 20] : Fin 4 → ℝ) j.castSucc)
        (bp 0 1 (![3 / 10, 23 / 60, 7 / 15, 11 / 20] : Fin 4 → ℝ) j.succ),
      ∀ y ∈ Icc (bp 0 1 (![3 / 10, 23 / 60, 7 / 15, 11 / 20] : Fin 4 → ℝ) j.castSucc)
        (bp 0 1 (![3 / 10, 23 / 60, 7 / 15, 11 / 20] : Fin 4 → ℝ) j.succ),
        fourModalEx y - fourModalEx x =
          (if Even j.1 then (1 : ℝ) else -1) * (3 / 2) * (y - x) := by
  let c : Fin 4 → ℝ := ![3 / 10, 23 / 60, 7 / 15, 11 / 20]
  have h0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
  have h1 : bp (0 : ℝ) 1 c 1 = 3 / 10 := by
    rw [show (1 : Fin 6) = (0 : Fin 4).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have h2 : bp (0 : ℝ) 1 c 2 = 23 / 60 := by
    rw [show (2 : Fin 6) = (1 : Fin 4).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have h3 : bp (0 : ℝ) 1 c 3 = 7 / 15 := by
    rw [show (3 : Fin 6) = (2 : Fin 4).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have h4 : bp (0 : ℝ) 1 c 4 = 11 / 20 := by
    rw [show (4 : Fin 6) = (3 : Fin 4).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have h5 : bp (0 : ℝ) 1 c 5 = 1 := bp_last 0 1 c
  fin_cases j
  · change ∀ x ∈ Icc (bp 0 1 c 0) (bp 0 1 c 1), ∀ y ∈ Icc (bp 0 1 c 0) (bp 0 1 c 1), _
    rw [h0, h1]; intro x hx y hy
    rw [fourModalEx_eq_0 hx.2, fourModalEx_eq_0 hy.2]
    simp only [show Even 0 by decide, ↓reduceIte]; ring
  · change ∀ x ∈ Icc (bp 0 1 c 1) (bp 0 1 c 2), ∀ y ∈ Icc (bp 0 1 c 1) (bp 0 1 c 2), _
    rw [h1, h2]; intro x hx y hy
    rw [fourModalEx_eq_1 hx.1 hx.2, fourModalEx_eq_1 hy.1 hy.2]
    simp only [Nat.not_even_one, ↓reduceIte]; ring
  · change ∀ x ∈ Icc (bp 0 1 c 2) (bp 0 1 c 3), ∀ y ∈ Icc (bp 0 1 c 2) (bp 0 1 c 3), _
    rw [h2, h3]; intro x hx y hy
    rw [fourModalEx_eq_2 hx.1 hx.2, fourModalEx_eq_2 hy.1 hy.2]
    simp only [show Even 2 by decide, ↓reduceIte]; ring
  · change ∀ x ∈ Icc (bp 0 1 c 3) (bp 0 1 c 4), ∀ y ∈ Icc (bp 0 1 c 3) (bp 0 1 c 4), _
    rw [h3, h4]; intro x hx y hy
    rw [fourModalEx_eq_3 hx.1 hx.2, fourModalEx_eq_3 hy.1 hy.2]
    simp only [show ¬ Even 3 by decide, ↓reduceIte]; ring
  · change ∀ x ∈ Icc (bp 0 1 c 4) (bp 0 1 c 5), ∀ y ∈ Icc (bp 0 1 c 4) (bp 0 1 c 5), _
    rw [h4, h5]; intro x hx y hy
    rw [fourModalEx_eq_4 hx.1, fourModalEx_eq_4 hy.1]
    simp only [show Even 4 by decide, ↓reduceIte]; ring

/-- `fourModalEx` is a positive-shape 4-modal map on $[0, 1]$ with turning points
`![3 / 10, 23 / 60, 7 / 15, 11 / 20]`. -/
theorem fourModalEx_isMultimodal :
    IsMultimodal fourModalEx 0 1 4 ![3 / 10, 23 / 60, 7 / 15, 11 / 20] true := by
  refine isMultimodal_of_piecewiseSlope (by norm_num) ?_ ?_ ?_ fourModalEx_aff
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
  · intro k
    fin_cases k <;> exact ⟨by norm_num, by norm_num⟩
  · intro k
    let c : Fin 4 → ℝ := ![3 / 10, 23 / 60, 7 / 15, 11 / 20]
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _, hk⟩
    · change fourModalEx (bp 0 1 c 0) ∈ Icc (0 : ℝ) 1
      rw [bp_zero, fourModalEx_endpoints.1]; exact ⟨by norm_num, by norm_num⟩
    · change fourModalEx (bp 0 1 c (0 : Fin 4).succ.castSucc) ∈ Icc (0 : ℝ) 1
      rw [bp_succ_castSucc]; norm_num [c, fourModalEx_apply]
    · change fourModalEx (bp 0 1 c (1 : Fin 4).succ.castSucc) ∈ Icc (0 : ℝ) 1
      rw [bp_succ_castSucc]; norm_num [c, fourModalEx_apply]
    · change fourModalEx (bp 0 1 c (2 : Fin 4).succ.castSucc) ∈ Icc (0 : ℝ) 1
      rw [bp_succ_castSucc]; norm_num [c, fourModalEx_apply]
    · change fourModalEx (bp 0 1 c (3 : Fin 4).succ.castSucc) ∈ Icc (0 : ℝ) 1
      rw [bp_succ_castSucc]; norm_num [c, fourModalEx_apply]
    · change fourModalEx (bp 0 1 c (Fin.last 5)) ∈ Icc (0 : ℝ) 1
      rw [bp_last, fourModalEx_endpoints.2]; exact ⟨by norm_num, by norm_num⟩
    · omega

/-- `fourModalEx` is boundary-anchored on $[0, 1]$. -/
theorem fourModalEx_isBoundaryAnchored : IsBoundaryAnchored fourModalEx 0 1 := by
  rw [isBoundaryAnchored_def]
  obtain ⟨h0, h1⟩ := fourModalEx_endpoints
  rw [h0, h1]
  exact ⟨Or.inl rfl, Or.inr rfl⟩

/-- The topological entropy of `fourModalEx` on $[0, 1]$ is $\log(3/2)$. -/
theorem fourModalEx_coverEntropy :
    Dynamics.coverEntropy fourModalEx (Icc 0 1) = ((Real.log (3 / 2) : ℝ) : EReal) := by
  have hf := fourModalEx_isMultimodal
  have hent := Dynamics.coverEntropy_Icc_eq_log_abs_slope_of_piecewiseAffine
    (s := (3 / 2 : ℝ)) (M := 5) zero_lt_one (by norm_num : (3 / 2 : ℝ) ≠ 0) (by norm_num)
    hf.bp_isIntervalSubdivision hf.hf_maps
    fun j ↦ ⟨if Even j.1 then 1 else -1, by split_ifs <;> simp, fourModalEx_aff j⟩
  have hmax : max (0 : ℝ) (Real.log |(3 / 2 : ℝ)|) = Real.log (3 / 2) := by
    rw [abs_of_pos (by norm_num)]
    exact max_eq_right (Real.log_nonneg (by norm_num))
  rwa [hmax] at hent

/-- Piecewise linear 5-modal boundary-anchored map of constant slope $\pm 3/2$ on $[0, 1]$ with
critical points $3/10, 2/5, 1/2, 3/5, 7/10$. -/
noncomputable def fiveModalEx (x : ℝ) : ℝ :=
  if x ≤ 3 / 10 then (3 / 2) * x
  else if x ≤ 2 / 5 then 9 / 10 - (3 / 2) * x
  else if x ≤ 1 / 2 then (3 / 2) * x - 3 / 10
  else if x ≤ 3 / 5 then 6 / 5 - (3 / 2) * x
  else if x ≤ 7 / 10 then (3 / 2) * x - 3 / 5
  else 3 / 2 - (3 / 2) * x

/-- Definitional expansion of `fiveModalEx`. -/
lemma fiveModalEx_def :
    fiveModalEx = fun x : ℝ ↦
      if x ≤ 3 / 10 then (3 / 2) * x
      else if x ≤ 2 / 5 then 9 / 10 - (3 / 2) * x
      else if x ≤ 1 / 2 then (3 / 2) * x - 3 / 10
      else if x ≤ 3 / 5 then 6 / 5 - (3 / 2) * x
      else if x ≤ 7 / 10 then (3 / 2) * x - 3 / 5
      else 3 / 2 - (3 / 2) * x := by
  unfold fiveModalEx; rfl

/-- Evaluation of `fiveModalEx` at `x`. -/
@[simp]
lemma fiveModalEx_apply (x : ℝ) :
    fiveModalEx x =
      if x ≤ 3 / 10 then (3 / 2) * x
      else if x ≤ 2 / 5 then 9 / 10 - (3 / 2) * x
      else if x ≤ 1 / 2 then (3 / 2) * x - 3 / 10
      else if x ≤ 3 / 5 then 6 / 5 - (3 / 2) * x
      else if x ≤ 7 / 10 then (3 / 2) * x - 3 / 5
      else 3 / 2 - (3 / 2) * x := by
  unfold fiveModalEx; rfl

/-- Critical values of `fiveModalEx` at $3/10, 2/5, 1/2, 3/5, 7/10$. -/
lemma fiveModalEx_crit_vals :
    fiveModalEx (3 / 10) = 9 / 20 ∧ fiveModalEx (2 / 5) = 3 / 10 ∧
      fiveModalEx (1 / 2) = 9 / 20 ∧ fiveModalEx (3 / 5) = 3 / 10 ∧
      fiveModalEx (7 / 10) = 9 / 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [fiveModalEx_apply]

/-- Endpoint values of `fiveModalEx` at $0$ and $1$. -/
lemma fiveModalEx_endpoints : fiveModalEx 0 = 0 ∧ fiveModalEx 1 = 0 := by
  refine ⟨?_, ?_⟩ <;> norm_num [fiveModalEx_apply]

private lemma fiveModalEx_eq_0 {x : ℝ} (hx : x ≤ 3 / 10) :
    fiveModalEx x = (3 / 2) * x := by
  simp only [fiveModalEx_apply, hx, ↓reduceIte]

private lemma fiveModalEx_eq_1 {x : ℝ} (hx1 : 3 / 10 ≤ x) (hx2 : x ≤ 2 / 5) :
    fiveModalEx x = 9 / 10 - (3 / 2) * x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · norm_num [fiveModalEx_apply]
  · have h1 : ¬ x ≤ 3 / 10 := not_le.mpr hlt
    simp only [fiveModalEx_apply, h1, hx2, ↓reduceIte]

private lemma fiveModalEx_eq_2 {x : ℝ} (hx1 : 2 / 5 ≤ x) (hx2 : x ≤ 1 / 2) :
    fiveModalEx x = (3 / 2) * x - 3 / 10 := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · norm_num [fiveModalEx_apply]
  · have h1 : ¬ x ≤ 3 / 10 := by linarith
    have h2 : ¬ x ≤ 2 / 5 := not_le.mpr hlt
    simp only [fiveModalEx_apply, h1, h2, hx2, ↓reduceIte]

private lemma fiveModalEx_eq_3 {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 3 / 5) :
    fiveModalEx x = 6 / 5 - (3 / 2) * x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · norm_num [fiveModalEx_apply]
  · have h1 : ¬ x ≤ 3 / 10 := by linarith
    have h2 : ¬ x ≤ 2 / 5 := by linarith
    have h3 : ¬ x ≤ 1 / 2 := not_le.mpr hlt
    simp only [fiveModalEx_apply, h1, h2, h3, hx2, ↓reduceIte]

private lemma fiveModalEx_eq_4 {x : ℝ} (hx1 : 3 / 5 ≤ x) (hx2 : x ≤ 7 / 10) :
    fiveModalEx x = (3 / 2) * x - 3 / 5 := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · norm_num [fiveModalEx_apply]
  · have h1 : ¬ x ≤ 3 / 10 := by linarith
    have h2 : ¬ x ≤ 2 / 5 := by linarith
    have h3 : ¬ x ≤ 1 / 2 := by linarith
    have h4 : ¬ x ≤ 3 / 5 := not_le.mpr hlt
    simp only [fiveModalEx_apply, h1, h2, h3, h4, hx2, ↓reduceIte]

private lemma fiveModalEx_eq_5 {x : ℝ} (hx1 : 7 / 10 ≤ x) :
    fiveModalEx x = 3 / 2 - (3 / 2) * x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · norm_num [fiveModalEx_apply]
  · have h1 : ¬ x ≤ 3 / 10 := by linarith
    have h2 : ¬ x ≤ 2 / 5 := by linarith
    have h3 : ¬ x ≤ 1 / 2 := by linarith
    have h4 : ¬ x ≤ 3 / 5 := by linarith
    have h5 : ¬ x ≤ 7 / 10 := not_le.mpr hlt
    simp only [fiveModalEx_apply, h1, h2, h3, h4, h5, ↓reduceIte]

private lemma fiveModalEx_aff (j : Fin 6) :
    ∀ x ∈ Icc (bp 0 1 (![3 / 10, 2 / 5, 1 / 2, 3 / 5, 7 / 10] : Fin 5 → ℝ) j.castSucc)
        (bp 0 1 (![3 / 10, 2 / 5, 1 / 2, 3 / 5, 7 / 10] : Fin 5 → ℝ) j.succ),
      ∀ y ∈ Icc (bp 0 1 (![3 / 10, 2 / 5, 1 / 2, 3 / 5, 7 / 10] : Fin 5 → ℝ) j.castSucc)
        (bp 0 1 (![3 / 10, 2 / 5, 1 / 2, 3 / 5, 7 / 10] : Fin 5 → ℝ) j.succ),
        fiveModalEx y - fiveModalEx x =
          (if Even j.1 then (1 : ℝ) else -1) * (3 / 2) * (y - x) := by
  let c : Fin 5 → ℝ := ![3 / 10, 2 / 5, 1 / 2, 3 / 5, 7 / 10]
  have h0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
  have h1 : bp (0 : ℝ) 1 c 1 = 3 / 10 := by
    rw [show (1 : Fin 7) = (0 : Fin 5).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have h2 : bp (0 : ℝ) 1 c 2 = 2 / 5 := by
    rw [show (2 : Fin 7) = (1 : Fin 5).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have h3 : bp (0 : ℝ) 1 c 3 = 1 / 2 := by
    rw [show (3 : Fin 7) = (2 : Fin 5).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have h4 : bp (0 : ℝ) 1 c 4 = 3 / 5 := by
    rw [show (4 : Fin 7) = (3 : Fin 5).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have h5 : bp (0 : ℝ) 1 c 5 = 7 / 10 := by
    rw [show (5 : Fin 7) = (4 : Fin 5).succ.castSucc from rfl, bp_succ_castSucc]; rfl
  have h6 : bp (0 : ℝ) 1 c 6 = 1 := bp_last 0 1 c
  fin_cases j
  · change ∀ x ∈ Icc (bp 0 1 c 0) (bp 0 1 c 1), ∀ y ∈ Icc (bp 0 1 c 0) (bp 0 1 c 1), _
    rw [h0, h1]; intro x hx y hy
    rw [fiveModalEx_eq_0 hx.2, fiveModalEx_eq_0 hy.2]
    simp only [show Even 0 by decide, ↓reduceIte]; ring
  · change ∀ x ∈ Icc (bp 0 1 c 1) (bp 0 1 c 2), ∀ y ∈ Icc (bp 0 1 c 1) (bp 0 1 c 2), _
    rw [h1, h2]; intro x hx y hy
    rw [fiveModalEx_eq_1 hx.1 hx.2, fiveModalEx_eq_1 hy.1 hy.2]
    simp only [Nat.not_even_one, ↓reduceIte]; ring
  · change ∀ x ∈ Icc (bp 0 1 c 2) (bp 0 1 c 3), ∀ y ∈ Icc (bp 0 1 c 2) (bp 0 1 c 3), _
    rw [h2, h3]; intro x hx y hy
    rw [fiveModalEx_eq_2 hx.1 hx.2, fiveModalEx_eq_2 hy.1 hy.2]
    simp only [show Even 2 by decide, ↓reduceIte]; ring
  · change ∀ x ∈ Icc (bp 0 1 c 3) (bp 0 1 c 4), ∀ y ∈ Icc (bp 0 1 c 3) (bp 0 1 c 4), _
    rw [h3, h4]; intro x hx y hy
    rw [fiveModalEx_eq_3 hx.1 hx.2, fiveModalEx_eq_3 hy.1 hy.2]
    simp only [show ¬ Even 3 by decide, ↓reduceIte]; ring
  · change ∀ x ∈ Icc (bp 0 1 c 4) (bp 0 1 c 5), ∀ y ∈ Icc (bp 0 1 c 4) (bp 0 1 c 5), _
    rw [h4, h5]; intro x hx y hy
    rw [fiveModalEx_eq_4 hx.1 hx.2, fiveModalEx_eq_4 hy.1 hy.2]
    simp only [show Even 4 by decide, ↓reduceIte]; ring
  · change ∀ x ∈ Icc (bp 0 1 c 5) (bp 0 1 c 6), ∀ y ∈ Icc (bp 0 1 c 5) (bp 0 1 c 6), _
    rw [h5, h6]; intro x hx y hy
    rw [fiveModalEx_eq_5 hx.1, fiveModalEx_eq_5 hy.1]
    simp only [show ¬ Even 5 by decide, ↓reduceIte]; ring

/-- `fiveModalEx` is a positive-shape 5-modal map on $[0, 1]$ with turning points
`![3 / 10, 2 / 5, 1 / 2, 3 / 5, 7 / 10]`. -/
theorem fiveModalEx_isMultimodal :
    IsMultimodal fiveModalEx 0 1 5 ![3 / 10, 2 / 5, 1 / 2, 3 / 5, 7 / 10] true := by
  refine isMultimodal_of_piecewiseSlope (by norm_num) ?_ ?_ ?_ fiveModalEx_aff
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
  · intro k
    fin_cases k <;> exact ⟨by norm_num, by norm_num⟩
  · intro k
    let c : Fin 5 → ℝ := ![3 / 10, 2 / 5, 1 / 2, 3 / 5, 7 / 10]
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _, hk⟩
    · change fiveModalEx (bp 0 1 c 0) ∈ Icc (0 : ℝ) 1
      rw [bp_zero, fiveModalEx_endpoints.1]; exact ⟨by norm_num, by norm_num⟩
    · change fiveModalEx (bp 0 1 c (0 : Fin 5).succ.castSucc) ∈ Icc (0 : ℝ) 1
      rw [bp_succ_castSucc]; norm_num [c, fiveModalEx_apply]
    · change fiveModalEx (bp 0 1 c (1 : Fin 5).succ.castSucc) ∈ Icc (0 : ℝ) 1
      rw [bp_succ_castSucc]; norm_num [c, fiveModalEx_apply]
    · change fiveModalEx (bp 0 1 c (2 : Fin 5).succ.castSucc) ∈ Icc (0 : ℝ) 1
      rw [bp_succ_castSucc]; norm_num [c, fiveModalEx_apply]
    · change fiveModalEx (bp 0 1 c (3 : Fin 5).succ.castSucc) ∈ Icc (0 : ℝ) 1
      rw [bp_succ_castSucc]; norm_num [c, fiveModalEx_apply]
    · change fiveModalEx (bp 0 1 c (4 : Fin 5).succ.castSucc) ∈ Icc (0 : ℝ) 1
      rw [bp_succ_castSucc]; norm_num [c, fiveModalEx_apply]
    · change fiveModalEx (bp 0 1 c (Fin.last 6)) ∈ Icc (0 : ℝ) 1
      rw [bp_last, fiveModalEx_endpoints.2]; exact ⟨by norm_num, by norm_num⟩
    · omega

/-- `fiveModalEx` is boundary-anchored on $[0, 1]$. -/
theorem fiveModalEx_isBoundaryAnchored : IsBoundaryAnchored fiveModalEx 0 1 := by
  rw [isBoundaryAnchored_def]
  obtain ⟨h0, h1⟩ := fiveModalEx_endpoints
  rw [h0, h1]
  exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- The topological entropy of `fiveModalEx` on $[0, 1]$ is $\log(3/2)$. -/
theorem fiveModalEx_coverEntropy :
    Dynamics.coverEntropy fiveModalEx (Icc 0 1) = ((Real.log (3 / 2) : ℝ) : EReal) := by
  have hf := fiveModalEx_isMultimodal
  have hent := Dynamics.coverEntropy_Icc_eq_log_abs_slope_of_piecewiseAffine
    (s := (3 / 2 : ℝ)) (M := 6) zero_lt_one (by norm_num : (3 / 2 : ℝ) ≠ 0) (by norm_num)
    hf.bp_isIntervalSubdivision hf.hf_maps
    fun j ↦ ⟨if Even j.1 then 1 else -1, by split_ifs <;> simp, fiveModalEx_aff j⟩
  have hmax : max (0 : ℝ) (Real.log |(3 / 2 : ℝ)|) = Real.log (3 / 2) := by
    rw [abs_of_pos (by norm_num)]
    exact max_eq_right (Real.log_nonneg (by norm_num))
  rwa [hmax] at hent

/-! ### Section 3 Transversal-Crossing Errata Counterexamples -/

/-- **Counterexample to literal single-index $s_\nu^i$ definition**
(`SIMPLIFIEDALGOarXiv2022.tex:436-439`): for the smooth 2-modal cubic map
`f = cubicBimodal (3 / 4) (1 / 4)` on $[0, 1]$ with `c = ![1 / 4, 3 / 4]`, we have $f(c_0) = c_1$
and $f(c_1) = c_0$. Thus `transversalPts` at $\nu = 1$ is empty ($s_1 = 0$, giving
$\ell_2 = 1 + s_0 + s_1 = 3$), whereas checking only the single-index condition
$\forall \mu < \nu,\ f^\mu(x) \ne c_i$ retains `1 / 4` (for $i = 1$) and `3 / 4` (for $i = 0$)
and yields $1 + s_0 + s_1^{\mathrm{single}} = 5 \ne 3$. -/
theorem refute_literal_transversal_single_index :
    let f := cubicBimodal (3 / 4) (1 / 4)
    let c : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 1 / 4 else 3 / 4
    let S_single (i : Fin 2) (ν : ℕ) : Set ℝ :=
      {x ∈ Ioo 0 1 | f^[ν] x = c i ∧ ∀ μ < ν, f^[μ] x ≠ c i}
    IsMultimodal f 0 1 2 c true ∧
      ((1 / 4 : ℝ) ∈ S_single 1 1 ∧ (1 / 4 : ℝ) ∉ transversalPts f 0 1 c 1 1) ∧
      ((3 / 4 : ℝ) ∈ S_single 0 1 ∧ (3 / 4 : ℝ) ∉ transversalPts f 0 1 c 0 1) ∧
      Dynamics.lapNumber (f^[2]) 0 1 = 3 ∧
      1 + (∑ i : Fin 2, (S_single i 0).ncard) + (∑ i : Fin 2, (S_single i 1).ncard) = 5 := by
  let f := cubicBimodal (3 / 4) (1 / 4)
  let c : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 1 / 4 else 3 / 4
  let S_single (i : Fin 2) (ν : ℕ) : Set ℝ :=
    {x ∈ Ioo 0 1 | f^[ν] x = c i ∧ ∀ μ < ν, f^[μ] x ≠ c i}
  have hf : IsMultimodal f 0 1 2 c true :=
    cubicBimodal_isMultimodal (by norm_num) (by norm_num) (by norm_num)
  have hval0 : ∀ x ∈ Ioo (0 : ℝ) 1, f x = 1 / 4 ↔ x = 3 / 4 := by
    intro x hx
    have hsub : f x - 1 / 4 = 1 / 2 * x * (4 * x - 3) ^ 2 := by
      dsimp [f]; simp only [cubicBimodal_apply]; ring
    rw [← sub_eq_zero, hsub, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by norm_num)]
    constructor
    · rintro ((h0 | hx0) | hsq)
      · exfalso; norm_num at h0
      · exfalso; linarith [hx.1]
      · linarith
    · intro hxeq; right; rw [hxeq]; norm_num
  have hval1 : ∀ x ∈ Ioo (0 : ℝ) 1, f x = 3 / 4 ↔ x = 1 / 4 := by
    intro x hx
    have hsub : f x - 3 / 4 = 1 / 2 * (x - 1) * (4 * x - 1) ^ 2 := by
      dsimp [f]; simp only [cubicBimodal_apply]; ring
    rw [← sub_eq_zero, hsub, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by norm_num)]
    constructor
    · rintro ((h0 | hx1) | hsq)
      · exfalso; norm_num at h0
      · exfalso; linarith [hx.2]
      · linarith
    · intro hxeq; right; rw [hxeq]; norm_num
  have ht0 : transversalPts f 0 1 c 0 1 = ∅ := by
    ext x
    simp only [mem_transversalPts_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hx, hfx, hpre⟩
    have hx3 : x = 3 / 4 := (hval0 x hx).mp (by simpa [Function.iterate_one, c] using hfx)
    exact hpre 0 Nat.one_pos 1 (by simpa [Function.iterate_zero, id_eq, c] using hx3)
  have ht1 : transversalPts f 0 1 c 1 1 = ∅ := by
    ext x
    simp only [mem_transversalPts_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hx, hfx, hpre⟩
    have hx1 : x = 1 / 4 := (hval1 x hx).mp (by simpa [Function.iterate_one, c] using hfx)
    exact hpre 0 Nat.one_pos 0 (by simpa [Function.iterate_zero, id_eq, c] using hx1)
  have hlap : Dynamics.lapNumber (f^[2]) 0 1 = 3 := by
    rw [lapNumber_iterate_eq hf 2, Finset.sum_range_succ, Finset.sum_range_one,
      sumTransversal_zero hf, sumTransversal_def, Fin.sum_univ_two, transversalCount_def,
      transversalCount_def, ht0, ht1, Set.ncard_empty]
    norm_num
  have hS00 : S_single 0 0 = {1 / 4} := by
    ext x
    simp only [S_single, Function.iterate_zero, id_eq, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨_, hx, _⟩ ↦ by simpa [c] using hx, fun hx ↦ ?_⟩
    subst hx
    exact ⟨⟨by norm_num, by norm_num⟩, rfl, fun μ hμ ↦ by omega⟩
  have hS10 : S_single 1 0 = {3 / 4} := by
    ext x
    simp only [S_single, Function.iterate_zero, id_eq, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨_, hx, _⟩ ↦ by simpa [c] using hx, fun hx ↦ ?_⟩
    subst hx
    exact ⟨⟨by norm_num, by norm_num⟩, rfl, fun μ hμ ↦ by omega⟩
  have hS01 : S_single 0 1 = {3 / 4} := by
    ext x
    simp only [S_single, Function.iterate_one, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hx, hfx, _⟩
      exact (hval0 x hx).mp (by simpa [c] using hfx)
    · intro hx; subst hx
      refine ⟨⟨by norm_num, by norm_num⟩, ?_, fun μ hμ ↦ ?_⟩
      · change f (3 / 4) = 1 / 4
        exact (cubicBimodal_crit_vals (3 / 4) (1 / 4)).2
      · obtain rfl : μ = 0 := by omega
        change (3 / 4 : ℝ) ≠ 1 / 4; norm_num
  have hS11 : S_single 1 1 = {1 / 4} := by
    ext x
    simp only [S_single, Function.iterate_one, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hx, hfx, _⟩
      exact (hval1 x hx).mp (by simpa [c] using hfx)
    · intro hx; subst hx
      refine ⟨⟨by norm_num, by norm_num⟩, ?_, fun μ hμ ↦ ?_⟩
      · change f (1 / 4) = 3 / 4
        exact (cubicBimodal_crit_vals (3 / 4) (1 / 4)).1
      · obtain rfl : μ = 0 := by omega
        change (1 / 4 : ℝ) ≠ 3 / 4; norm_num
  have h14_mem : (1 / 4 : ℝ) ∈ S_single 1 1 := by rw [hS11]; exact rfl
  have h34_mem : (3 / 4 : ℝ) ∈ S_single 0 1 := by rw [hS01]; exact rfl
  have hsum_card :
      1 + (∑ i : Fin 2, (S_single i 0).ncard) + (∑ i : Fin 2, (S_single i 1).ncard) = 5 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hS00, hS10, hS01, hS11]
    simp only [Set.ncard_singleton]
    norm_num
  exact ⟨hf, ⟨h14_mem, by rw [ht1]; exact Set.notMem_empty _⟩,
    ⟨h34_mem, by rw [ht0]; exact Set.notMem_empty _⟩, hlap, hsum_card⟩

/-- **Counterexample to literal nonzero-derivative $s_\nu^i$ clause**
(`SIMPLIFIEDALGOarXiv2022.tex:436-439`): on $[0, 1]$ with $c_0 = 3/4$, the $C^\infty$ 1-modal map
$f(x) = 3/4 + 2(x - 1/2)^3 - 6(x - 1/2)^4$ is strictly increasing on $[0, 3/4]$ and strictly
decreasing on $[3/4, 1]$ with $f(1/2) = c_0$ and $f'(1/2) = 0$. The horizontal inflection
$x = 1/2$ is a genuine transversal crossing (`transversalPts f 0 1 c 0 1 = {1/2, 5/6}`, giving
$\ell_2 = 4$), whereas imposing $f^{\nu\prime}(x) \ne 0$ keeps only `{5 / 6}` and yields
$1 + s_0 + s_1^{\mathrm{deriv}} = 3 < 4 = \ell_2$. -/
theorem refute_literal_transversal_deriv :
    let f : ℝ → ℝ := fun x ↦ 3 / 4 + 2 * (x - 1 / 2) ^ 3 - 6 * (x - 1 / 2) ^ 4
    let c : Fin 1 → ℝ := fun _ ↦ 3 / 4
    let S_deriv : Set ℝ :=
      {x ∈ Ioo 0 1 | f^[1] x = c 0 ∧ (∀ μ < 1, ∀ k : Fin 1, f^[μ] x ≠ c k) ∧
        deriv (f^[1]) x ≠ 0}
    IsMultimodal f 0 1 1 c true ∧
      ((1 / 2 : ℝ) ∈ transversalPts f 0 1 c 0 1 ∧ deriv (f^[1]) (1 / 2) = 0 ∧
        (1 / 2 : ℝ) ∉ S_deriv) ∧
      Dynamics.lapNumber (f^[2]) 0 1 = 4 ∧
      1 + sumTransversal f 0 1 c 0 + S_deriv.ncard = 3 := by
  let f : ℝ → ℝ := fun x ↦ 3 / 4 + 2 * (x - 1 / 2) ^ 3 - 6 * (x - 1 / 2) ^ 4
  let c : Fin 1 → ℝ := fun _ ↦ 3 / 4
  let S_deriv : Set ℝ :=
    {x ∈ Ioo 0 1 | f^[1] x = c 0 ∧ (∀ μ < 1, ∀ k : Fin 1, f^[μ] x ≠ c k) ∧
      deriv (f^[1]) x ≠ 0}
  have hderiv : ∀ x : ℝ, HasDerivAt f (24 * (x - 1 / 2) ^ 2 * (3 / 4 - x)) x := by
    intro x
    have hu : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := (hasDerivAt_id' x).sub_const (1 / 2)
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1 / 2) ^ 3)
        (2 * (3 * (x - 1 / 2) ^ 2 * 1)) x := (hu.pow 3).const_mul 2
    have h4 : HasDerivAt (fun t : ℝ ↦ 6 * (t - 1 / 2) ^ 4)
        (6 * (4 * (x - 1 / 2) ^ 3 * 1)) x := (hu.pow 4).const_mul 6
    exact ((h3.const_add (3 / 4)).sub h4).congr_deriv (by ring)
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hmono01 : StrictMonoOn f (Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont.continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hsq : 0 < (x - 1 / 2) ^ 2 := sq_pos_of_ne_zero (by linarith [hx.2])
    have hlt : 0 < 3 / 4 - x := by linarith [hx.2]
    exact mul_pos (mul_pos (by norm_num) hsq) hlt
  have hmono12 : StrictMonoOn f (Icc (1 / 2) (3 / 4)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont.continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hsq : 0 < (x - 1 / 2) ^ 2 := sq_pos_of_ne_zero (by linarith [hx.1])
    have hlt : 0 < 3 / 4 - x := by linarith [hx.2]
    exact mul_pos (mul_pos (by norm_num) hsq) hlt
  have hmono : StrictMonoOn f (Icc 0 (3 / 4)) := by
    intro x hx y hy hxy
    rcases le_or_gt y (1 / 2) with hy1 | hy1
    · exact hmono01 ⟨hx.1, hxy.le.trans hy1⟩ ⟨hy.1, hy1⟩ hxy
    · rcases lt_or_ge x (1 / 2) with hx1 | hx1
      · calc f x < f (1 / 2) := hmono01 ⟨hx.1, hx1.le⟩ ⟨by norm_num, le_rfl⟩ hx1
          _ < f y := hmono12 ⟨le_rfl, by norm_num⟩ ⟨hy1.le, hy.2⟩ hy1
      · exact hmono12 ⟨hx1, hx.2⟩ ⟨hy1.le, hy.2⟩ hxy
  have hanti : StrictAntiOn f (Icc (3 / 4) 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont.continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hsq : 0 < (x - 1 / 2) ^ 2 := sq_pos_of_ne_zero (by linarith [hx.1])
    have hneg : 3 / 4 - x < 0 := by linarith [hx.1]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hsq) hneg
  have hf0 : f 0 = 1 / 8 := by dsimp [f]; norm_num
  have hf34 : f (3 / 4) = 97 / 128 := by dsimp [f]; norm_num
  have hf1 : f 1 = 5 / 8 := by dsimp [f]; norm_num
  have hmaps : MapsTo f (Icc 0 1) (Icc 0 1) := fun x hx ↦ by
    rcases le_or_gt x (3 / 4) with hx34 | hx34
    · have hlo := hmono.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hx.1, hx34⟩ hx.1
      have hhi := hmono.monotoneOn ⟨hx.1, hx34⟩ ⟨by norm_num, le_rfl⟩ hx34
      rw [hf0] at hlo; rw [hf34] at hhi
      exact ⟨by linarith, by linarith⟩
    · have hhi := hanti.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hx34.le, hx.2⟩ hx34.le
      have hlo := hanti.antitoneOn ⟨hx34.le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
      rw [hf34] at hhi; rw [hf1] at hlo
      exact ⟨by linarith, by linarith⟩
  have hbp0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
  have hbp1 : bp (0 : ℝ) 1 c 1 = 3 / 4 := bp_succ_eq_c 0 1 c (j := 0) Nat.one_pos
  have hbp2 : bp (0 : ℝ) 1 c 2 = 1 := bp_last 0 1 c
  have hf : IsMultimodal f 0 1 1 c true := by
    refine ⟨Nat.one_pos, zero_lt_one, fun _ _ _ ↦ by omega,
      fun _ ↦ ⟨by norm_num, by norm_num⟩, hcont.continuousOn, hmaps, fun j ↦ ?_⟩
    fin_cases j
    · split_ifs with hcond
      · change StrictMonoOn f (Icc (bp 0 1 c 0) (bp 0 1 c 1))
        rwa [hbp0, hbp1]
      · exfalso; revert hcond; decide
    · split_ifs with hcond
      · exfalso; revert hcond; decide
      · change StrictAntiOn f (Icc (bp 0 1 c 1) (bp 0 1 c 2))
        rwa [hbp1, hbp2]
  have hsol : ∀ x : ℝ, f x = 3 / 4 ↔ x = 1 / 2 ∨ x = 5 / 6 := by
    intro x
    have hsub : f x - 3 / 4 = 2 * (x - 1 / 2) ^ 3 * (5 / 2 - 3 * x) := by dsimp [f]; ring
    rw [← sub_eq_zero, hsub, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by norm_num)]
    constructor
    · rintro ((h0 | hx12) | hx56)
      · exfalso; norm_num at h0
      · exact Or.inl (by linarith)
      · right; linarith
    · rintro (rfl | rfl)
      · left; right; norm_num
      · right; norm_num
  have htrans : transversalPts f 0 1 c 0 1 = {1 / 2, 5 / 6} := by
    ext x
    simp only [mem_transversalPts_iff, Function.iterate_one, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, hfx, _⟩
      exact (hsol x).mp (by simpa [c] using hfx)
    · rintro (rfl | rfl)
      · refine ⟨⟨by norm_num, by norm_num⟩, (hsol (1 / 2)).mpr (Or.inl rfl), fun μ hμ k ↦ ?_⟩
        obtain rfl : μ = 0 := by omega
        change (1 / 2 : ℝ) ≠ 3 / 4; norm_num
      · refine ⟨⟨by norm_num, by norm_num⟩, (hsol (5 / 6)).mpr (Or.inr rfl), fun μ hμ k ↦ ?_⟩
        obtain rfl : μ = 0 := by omega
        change (5 / 6 : ℝ) ≠ 3 / 4; norm_num
  have h12_mem : (1 / 2 : ℝ) ∈ transversalPts f 0 1 c 0 1 := by
    rw [htrans]; exact Or.inl rfl
  have hderiv_12 : deriv (f^[1]) (1 / 2) = 0 := by
    rw [Function.iterate_one, (hderiv (1 / 2)).deriv]; norm_num
  have hderiv_56 : deriv (f^[1]) (5 / 6) ≠ 0 := by
    rw [Function.iterate_one, (hderiv (5 / 6)).deriv]; norm_num
  have hS_set : S_deriv = {5 / 6} := by
    ext x
    simp only [S_deriv, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hx, hfx, hpre, hdx⟩
      have hx_mem : x ∈ transversalPts f 0 1 c 0 1 := mem_transversalPts_iff.mpr ⟨hx, hfx, hpre⟩
      rw [htrans, mem_insert_iff, mem_singleton_iff] at hx_mem
      rcases hx_mem with rfl | rfl
      · exact absurd hderiv_12 hdx
      · rfl
    · intro hx; subst hx
      have h56 : (5 / 6 : ℝ) ∈ transversalPts f 0 1 c 0 1 := by
        rw [htrans]; exact Or.inr rfl
      have h56' := mem_transversalPts_iff.mp h56
      exact ⟨h56'.1, h56'.2.1, h56'.2.2, hderiv_56⟩
  have hlap : Dynamics.lapNumber (f^[2]) 0 1 = 4 := by
    rw [lapNumber_iterate_eq hf 2, Finset.sum_range_succ, Finset.sum_range_one,
      sumTransversal_zero hf, sumTransversal_def, Fin.sum_univ_one, transversalCount_def,
      htrans, Set.ncard_pair (by norm_num)]
    norm_num
  have hsum_deriv : 1 + sumTransversal f 0 1 c 0 + S_deriv.ncard = 3 := by
    rw [sumTransversal_zero hf, hS_set, Set.ncard_singleton]
  have h12_not_mem : (1 / 2 : ℝ) ∉ S_deriv := by
    intro h
    change (1 / 2 : ℝ) ∈ S_deriv at h
    rw [hS_set] at h
    norm_num at h
  exact ⟨hf, ⟨h12_mem, hderiv_12, h12_not_mem⟩, hlap, hsum_deriv⟩

end Papers.arxiv_2204_05722
