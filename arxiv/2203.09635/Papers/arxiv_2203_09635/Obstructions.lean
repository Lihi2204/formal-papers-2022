module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Kravitz, M. Brio, J. -G. Caputo,
   "Localized eigenvectors on metric graphs", arXiv:2203.09635 (v1),
   https://arxiv.org/abs/2203.09635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2203_09635.ExactConfigurations
public import Mathlib.Data.Matrix.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Non-Existence of Localized Eigenvectors on Elementary Subgraphs

This module formalizes all four obstruction theorems from Section 3.3, Table 5 (`\label{tnoexact}`),
and Appendix B of `arXiv:2203.09635v1`:
1. **No single-arc localized eigenvector (Section 3.3, Theorem 3.5, Fig. 12 `arc.eps`)**:
   `no_single_arc_localized_eigenvector`.
2. **No single-leaf localized eigenvector (Appendix B.1, Theorem B.1, Fig. 17 `leaf.eps`)**:
   `no_leaf_localized_eigenvector`.
3. **No two-connected-arcs localized eigenvector (Appendix B.2, Theorem B.2, Fig. 18
   `twoarcs.eps`)**: `no_two_connected_arcs_localized_eigenvector`.
4. **No degree-3 vertex localized eigenvector (Appendix B.3, Theorem B.3, Fig. 19 `deg3.eps`)**:
   `deg3Submatrix`, `deg3Submatrix_det`, and `no_deg3_vertex_localized_eigenvector`.

## Main declarations

- `Papers.«arxiv-2203.09635».no_single_arc_localized_eigenvector`
- `Papers.«arxiv-2203.09635».no_leaf_localized_eigenvector`
- `Papers.«arxiv-2203.09635».no_two_connected_arcs_localized_eigenvector`
- `Papers.«arxiv-2203.09635».deg3Submatrix`
- `Papers.«arxiv-2203.09635».deg3Submatrix_det`
- `Papers.«arxiv-2203.09635».no_deg3_vertex_localized_eigenvector`

## Source correspondence

Corresponds to Section 3.3, Table `\label{tnoexact}`, and Appendix B of
`loca.tex` (`arXiv:2203.09635v1`):
- Section 3.3 (`\label{arc}`): `no_single_arc_localized_eigenvector`.
- Appendix B.1 (`\label{leaf}`): `no_leaf_localized_eigenvector`.
- Appendix B.2 (`\label{twoarcs}`): `no_two_connected_arcs_localized_eigenvector`.
- Appendix B.3 (`\label{deg3}`): `deg3Submatrix`, `deg3Submatrix_det`,
  `no_deg3_vertex_localized_eigenvector`.
-/

@[expose] public section

namespace Papers.arxiv_2203_09635

noncomputable section

open Set

section ElementaryObstructions

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Helper: if `e'` is an external edge outside `S` incident to vertex `v`, and `X` vanishes
outside `S` and is continuous with vertex trace `Φ`, then `Φ v = 0`. -/
private lemma trace_eq_zero_of_external {S : Set BEdge} {k : ℝ} {X : HarmonicState BEdge}
    {Φ : V → ℝ} (hΦ : IsContinuousWith G k X Φ)
    (hsupp : ∀ e ∉ S, X.A e = 0 ∧ X.B e = 0)
    {v : V} (hext : ∃ e' ∉ S, G.src e' = v ∨ G.tgt e' = v) :
    Φ v = 0 := by
  obtain ⟨e', he', hinc⟩ := hext
  obtain ⟨hA0, hB0⟩ := hsupp e' he'
  rcases hinc with hs | ht
  · have := hΦ.1 e'; rw [hs] at this; simp [edgeWave, hA0, hB0] at this; exact this.symm
  · have := hΦ.2 e'; rw [ht] at this; simp [edgeWave, hA0, hB0] at this; exact this.symm

/-- Helper: `a * sin θ = 0` and `a * cos θ = 0` imply `a = 0`. -/
private lemma eq_zero_of_mul_sin_cos_eq_zero {a θ : ℝ}
    (hs : a * Real.sin θ = 0) (hc : a * Real.cos θ = 0) : a = 0 := by
  have hsq : a ^ 2 = 0 := by
    calc a ^ 2 = a ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = (a * Real.sin θ) ^ 2 + (a * Real.cos θ) ^ 2 := by ring
      _ = 0 := by rw [hs, hc]; ring
  exact sq_eq_zero_iff.mp hsq

/-- **Section 3.3 Theorem 3.5 (`\label{arc}`, Fig. 12)**: a localized harmonic eigenvector at
wavenumber `k ≠ 0` cannot exist on a single embedded arc `e : v₁ → v₂` (`v₁ ≠ v₂`) whose
endpoints `v₁, v₂` each have an external incident edge outside `{e}`. -/
theorem no_single_arc_localized_eigenvector [Finite BEdge]
    {e : BEdge} {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂)
    (hsrc : G.src e = v₁) (htgt : G.tgt e = v₂)
    (hext₁ : ∃ e' ≠ e, G.src e' = v₁ ∨ G.tgt e' = v₁)
    (hext₂ : ∃ e' ≠ e, G.src e' = v₂ ∨ G.tgt e' = v₂)
    {k : ℝ} (hk : k ≠ 0) :
    ¬ ∃ X : HarmonicState BEdge, IsHarmonicEigenvector G k X ∧ IsSupportedOn {e} X := by
  classical
  let _ := Fintype.ofFinite BEdge
  rintro ⟨X, ⟨hne, ⟨Φ, hΦ⟩, hkirch⟩, hsupp⟩
  have hext₁' : ∃ e' ∉ ({e} : Set BEdge), G.src e' = v₁ ∨ G.tgt e' = v₁ := by
    simpa only [mem_singleton_iff] using hext₁
  have hext₂' : ∃ e' ∉ ({e} : Set BEdge), G.src e' = v₂ ∨ G.tgt e' = v₂ := by
    simpa only [mem_singleton_iff] using hext₂
  have hΦ₁ : Φ v₁ = 0 := trace_eq_zero_of_external G hΦ hsupp.2 hext₁'
  have hΦ₂ : Φ v₂ = 0 := trace_eq_zero_of_external G hΦ hsupp.2 hext₂'
  have hB : X.B e = 0 := by
    have := hΦ.1 e; rw [hsrc, hΦ₁] at this; simpa [edgeWave] using this
  have hflux : outgoingFluxAt G k X v₁ = k * X.A e := by
    rw [outgoingFluxAt_eq_sum, Finset.sum_filter, Finset.sum_filter]
    have h1 : (∑ e' : BEdge, if G.src e' = v₁ then edgeWaveDeriv k X e' 0 else 0) =
        ∑ e' : BEdge, if e' = e then k * X.A e else 0 := by
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      by_cases he' : e' = e
      · subst he'; simp [hsrc]
      · have h0 := hsupp.2 e' (by simp [he']); simp [he', h0.1]
    have h2 : (∑ e' : BEdge,
        if G.tgt e' = v₁ then edgeWaveDeriv k X e' (G.edgeLen e') else 0) = 0 := by
      refine Finset.sum_eq_zero fun e' _ ↦ ite_eq_right_iff.mpr fun ht ↦ ?_
      have he' : e' ≠ e := fun h ↦ hv₁₂ ((h ▸ ht).symm.trans htgt)
      have h0 := hsupp.2 e' (by simp [he'])
      simp [edgeWaveDeriv, h0.1, h0.2]
    rw [h1, h2, Finset.sum_ite_eq']
    simp
  have hA : X.A e = 0 := by
    have h0 := hkirch v₁
    rw [SatisfiesKirchhoffAt, hflux] at h0
    exact (mul_eq_zero.mp h0).resolve_left hk
  apply hne
  ext e'
  · by_cases he' : e' = e
    · subst he'; exact hA
    · exact (hsupp.2 e' (by simp [he'])).1
  · by_cases he' : e' = e
    · subst he'; exact hB
    · exact (hsupp.2 e' (by simp [he'])).2

/-- **Appendix B.1 Theorem B.1 (`\label{leaf}`, Fig. 17)**: a localized harmonic eigenvector at
wavenumber `k ≠ 0` cannot exist on a single leaf edge `e : v₀ → v₁` (`v₀ ≠ v₁`) whose attachment
vertex `v₀` has an external incident edge outside `{e}` and whose leaf endpoint `v₁` has
degree 1. -/
theorem no_leaf_localized_eigenvector [Finite BEdge]
    {e : BEdge} {v₀ v₁ : V} (hv₀₁ : v₀ ≠ v₁)
    (hsrc : G.src e = v₀) (htgt : G.tgt e = v₁)
    (hext₀ : ∃ e' ≠ e, G.src e' = v₀ ∨ G.tgt e' = v₀)
    {k : ℝ} (hk : k ≠ 0) :
    ¬ ∃ X : HarmonicState BEdge, IsHarmonicEigenvector G k X ∧ IsSupportedOn {e} X := by
  classical
  let _ := Fintype.ofFinite BEdge
  rintro ⟨X, ⟨hne, ⟨Φ, hΦ⟩, hkirch⟩, hsupp⟩
  have hext₀' : ∃ e' ∉ ({e} : Set BEdge), G.src e' = v₀ ∨ G.tgt e' = v₀ := by
    simpa only [mem_singleton_iff] using hext₀
  have hΦ₀ : Φ v₀ = 0 := trace_eq_zero_of_external G hΦ hsupp.2 hext₀'
  have hB : X.B e = 0 := by
    have := hΦ.1 e; rw [hsrc, hΦ₀] at this; simpa [edgeWave] using this
  have hflux : outgoingFluxAt G k X v₀ = k * X.A e := by
    rw [outgoingFluxAt_eq_sum, Finset.sum_filter, Finset.sum_filter]
    have h1 : (∑ e' : BEdge, if G.src e' = v₀ then edgeWaveDeriv k X e' 0 else 0) =
        ∑ e' : BEdge, if e' = e then k * X.A e else 0 := by
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      by_cases he' : e' = e
      · subst he'; simp [hsrc]
      · have h0 := hsupp.2 e' (by simp [he']); simp [he', h0.1]
    have h2 : (∑ e' : BEdge,
        if G.tgt e' = v₀ then edgeWaveDeriv k X e' (G.edgeLen e') else 0) = 0 := by
      refine Finset.sum_eq_zero fun e' _ ↦ ite_eq_right_iff.mpr fun ht ↦ ?_
      have he' : e' ≠ e := fun h ↦ hv₀₁ ((h ▸ ht).symm.trans htgt)
      have h0 := hsupp.2 e' (by simp [he'])
      simp [edgeWaveDeriv, h0.1, h0.2]
    rw [h1, h2, Finset.sum_ite_eq']
    simp
  have hA : X.A e = 0 := by
    have h0 := hkirch v₀
    rw [SatisfiesKirchhoffAt, hflux] at h0
    exact (mul_eq_zero.mp h0).resolve_left hk
  apply hne
  ext e'
  · by_cases he' : e' = e
    · subst he'; exact hA
    · exact (hsupp.2 e' (by simp [he'])).1
  · by_cases he' : e' = e
    · subst he'; exact hB
    · exact (hsupp.2 e' (by simp [he'])).2

/-- **Appendix B.2 Theorem B.2 (`\label{twoarcs}`, Fig. 18)**: a localized harmonic eigenvector at
wavenumber `k ≠ 0` cannot exist on two distinct arcs `e₁, e₂` sharing attachment vertex `v₀`
and terminating at distinct vertices `v₁, v₂` when `v₀, v₁, v₂` each have external incident
edges outside `{e₁, e₂}`. -/
theorem no_two_connected_arcs_localized_eigenvector [Finite BEdge]
    {e₁ e₂ : BEdge} {v₀ v₁ v₂ : V}
    (he₁₂ : e₁ ≠ e₂) (hv₀₁ : v₀ ≠ v₁) (hv₀₂ : v₀ ≠ v₂) (hv₁₂ : v₁ ≠ v₂)
    (hsrc₁ : G.src e₁ = v₀) (htgt₁ : G.tgt e₁ = v₁)
    (hsrc₂ : G.src e₂ = v₀) (htgt₂ : G.tgt e₂ = v₂)
    (hext₀ : ∃ e' ∉ ({e₁, e₂} : Set BEdge), G.src e' = v₀ ∨ G.tgt e' = v₀)
    (hext₁ : ∃ e' ∉ ({e₁, e₂} : Set BEdge), G.src e' = v₁ ∨ G.tgt e' = v₁)
    (hext₂ : ∃ e' ∉ ({e₁, e₂} : Set BEdge), G.src e' = v₂ ∨ G.tgt e' = v₂)
    {k : ℝ} (hk : k ≠ 0) :
    ¬ ∃ X : HarmonicState BEdge, IsHarmonicEigenvector G k X ∧ IsSupportedOn {e₁, e₂} X := by
  classical
  let _ := Fintype.ofFinite BEdge
  rintro ⟨X, ⟨hne, ⟨Φ, hΦ⟩, hkirch⟩, hsupp⟩
  have hΦ₀ : Φ v₀ = 0 := trace_eq_zero_of_external G hΦ hsupp.2 hext₀
  have hΦ₁ : Φ v₁ = 0 := trace_eq_zero_of_external G hΦ hsupp.2 hext₁
  have hΦ₂ : Φ v₂ = 0 := trace_eq_zero_of_external G hΦ hsupp.2 hext₂
  have hB₁ : X.B e₁ = 0 := by
    have := hΦ.1 e₁; rw [hsrc₁, hΦ₀] at this; simpa [edgeWave] using this
  have hB₂ : X.B e₂ = 0 := by
    have := hΦ.1 e₂; rw [hsrc₂, hΦ₀] at this; simpa [edgeWave] using this
  have hsin₁ : X.A e₁ * Real.sin (k * G.edgeLen e₁) = 0 := by
    have := hΦ.2 e₁; rw [htgt₁, hΦ₁] at this; simpa [edgeWave, hB₁] using this
  have hsin₂ : X.A e₂ * Real.sin (k * G.edgeLen e₂) = 0 := by
    have := hΦ.2 e₂; rw [htgt₂, hΦ₂] at this; simpa [edgeWave, hB₂] using this
  have hflux₁ : outgoingFluxAt G k X v₁ = -(k * X.A e₁ * Real.cos (k * G.edgeLen e₁)) := by
    rw [outgoingFluxAt_eq_sum, Finset.sum_filter, Finset.sum_filter]
    have h1 : (∑ e' : BEdge, if G.src e' = v₁ then edgeWaveDeriv k X e' 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun e' _ ↦ ite_eq_right_iff.mpr fun hs ↦ ?_
      have h1' : e' ≠ e₁ := fun h ↦ hv₀₁ (hsrc₁.symm.trans (h ▸ hs))
      have h2' : e' ≠ e₂ := fun h ↦ hv₀₁ (hsrc₂.symm.trans (h ▸ hs))
      have h0 := hsupp.2 e' (by simp [h1', h2'])
      simp [h0.1]
    have h2 : (∑ e' : BEdge,
        if G.tgt e' = v₁ then edgeWaveDeriv k X e' (G.edgeLen e') else 0) =
        ∑ e' : BEdge, if e' = e₁ then k * X.A e₁ * Real.cos (k * G.edgeLen e₁) else 0 := by
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      by_cases h1' : e' = e₁
      · subst h1'; simp [htgt₁, edgeWaveDeriv, hB₁]; ring
      · by_cases h2' : e' = e₂
        · subst h2'; simp [h1', htgt₂, hv₁₂.symm]
        · have h0 := hsupp.2 e' (by simp [h1', h2'])
          simp [h1', edgeWaveDeriv, h0.1, h0.2]
    rw [h1, h2, Finset.sum_ite_eq']
    simp
  have hcos₁ : X.A e₁ * Real.cos (k * G.edgeLen e₁) = 0 := by
    have h0 := hkirch v₁
    rw [SatisfiesKirchhoffAt, hflux₁] at h0
    have hmul : k * (X.A e₁ * Real.cos (k * G.edgeLen e₁)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hk
  have hflux₂ : outgoingFluxAt G k X v₂ = -(k * X.A e₂ * Real.cos (k * G.edgeLen e₂)) := by
    rw [outgoingFluxAt_eq_sum, Finset.sum_filter, Finset.sum_filter]
    have h1 : (∑ e' : BEdge, if G.src e' = v₂ then edgeWaveDeriv k X e' 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun e' _ ↦ ite_eq_right_iff.mpr fun hs ↦ ?_
      have h1' : e' ≠ e₁ := fun h ↦ hv₀₂ (hsrc₁.symm.trans (h ▸ hs))
      have h2' : e' ≠ e₂ := fun h ↦ hv₀₂ (hsrc₂.symm.trans (h ▸ hs))
      have h0 := hsupp.2 e' (by simp [h1', h2'])
      simp [h0.1]
    have h2 : (∑ e' : BEdge,
        if G.tgt e' = v₂ then edgeWaveDeriv k X e' (G.edgeLen e') else 0) =
        ∑ e' : BEdge, if e' = e₂ then k * X.A e₂ * Real.cos (k * G.edgeLen e₂) else 0 := by
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      by_cases h2' : e' = e₂
      · subst h2'; simp [htgt₂, edgeWaveDeriv, hB₂]; ring
      · by_cases h1' : e' = e₁
        · subst h1'; simp [h2', htgt₁, hv₁₂]
        · have h0 := hsupp.2 e' (by simp [h1', h2'])
          simp [h2', edgeWaveDeriv, h0.1, h0.2]
    rw [h1, h2, Finset.sum_ite_eq']
    simp
  have hcos₂ : X.A e₂ * Real.cos (k * G.edgeLen e₂) = 0 := by
    have h0 := hkirch v₂
    rw [SatisfiesKirchhoffAt, hflux₂] at h0
    have hmul : k * (X.A e₂ * Real.cos (k * G.edgeLen e₂)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hk
  have hA₁ : X.A e₁ = 0 := eq_zero_of_mul_sin_cos_eq_zero hsin₁ hcos₁
  have hA₂ : X.A e₂ = 0 := eq_zero_of_mul_sin_cos_eq_zero hsin₂ hcos₂
  apply hne
  ext e'
  · by_cases h1' : e' = e₁
    · subst h1'; exact hA₁
    · by_cases h2' : e' = e₂
      · subst h2'; exact hA₂
      · exact (hsupp.2 e' (by simp [h1', h2'])).1
  · by_cases h1' : e' = e₁
    · subst h1'; exact hB₁
    · by_cases h2' : e' = e₂
      · subst h2'; exact hB₂
      · exact (hsupp.2 e' (by simp [h1', h2'])).2

/-- The `6 × 6` block-diagonal rotation submatrix obtained by removing the first row from the
`7 × 6` linear system in Appendix B.3 (lines 1312–1340). -/
def deg3Submatrix (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => Real.cos θ₁
    | 0, 1 => -Real.sin θ₁
    | 1, 0 => Real.sin θ₁
    | 1, 1 => Real.cos θ₁
    | 2, 2 => Real.cos θ₂
    | 2, 3 => -Real.sin θ₂
    | 3, 2 => Real.sin θ₂
    | 3, 3 => Real.cos θ₂
    | 4, 4 => Real.cos θ₃
    | 4, 5 => -Real.sin θ₃
    | 5, 4 => Real.sin θ₃
    | 5, 5 => Real.cos θ₃
    | _, _ => 0

private def rotBlock2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

private lemma rotBlock2_det (θ : ℝ) : (rotBlock2 θ).det = 1 := by
  simp only [rotBlock2, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, sub_neg_eq_add]
  rw [← sq, ← sq, Real.cos_sq_add_sin_sq]

/-- **Appendix B.3 determinant identity (line 1339)**: the `6 × 6` submatrix `deg3Submatrix`
has determinant equal to `1`. -/
theorem deg3Submatrix_det (θ₁ θ₂ θ₃ : ℝ) : (deg3Submatrix θ₁ θ₂ θ₃).det = 1 := by
  let e : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 ≃ Fin 6 :=
    (finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv
  let B := Matrix.fromBlocks
    (Matrix.fromBlocks (rotBlock2 θ₁) 0 0 (rotBlock2 θ₂)) 0 0 (rotBlock2 θ₃)
  have hB : Matrix.reindex e e B = deg3Submatrix θ₁ θ₂ θ₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, B, deg3Submatrix, rotBlock2, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks]
  rw [← hB, Matrix.det_reindex_self]
  simp [B, Matrix.det_fromBlocks_zero₂₁, rotBlock2_det]

/-- Helper: `a * sin θ + b * cos θ = 0` and `a * cos θ - b * sin θ = 0` imply `a = 0 ∧ b = 0`. -/
private lemma eq_zero_of_rot_eq_zero {a b θ : ℝ}
    (h1 : a * Real.sin θ + b * Real.cos θ = 0)
    (h2 : a * Real.cos θ - b * Real.sin θ = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    have hmul : a * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = 0 := by
      linear_combination Real.sin θ * h1 + Real.cos θ * h2
    simpa [Real.sin_sq_add_cos_sq] using hmul
  have hb : b = 0 := by
    have hmul : b * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = 0 := by
      linear_combination Real.cos θ * h1 - Real.sin θ * h2
    simpa [Real.sin_sq_add_cos_sq] using hmul
  exact ⟨ha, hb⟩

/-- **Appendix B.3 Theorem B.3 (`\label{deg3}`, Fig. 19)**: a localized harmonic eigenvector at
wavenumber `k ≠ 0` cannot exist on three distinct arcs `e₁, e₂, e₃` meeting at a single vertex
`v₀` and terminating at pairwise distinct vertices `v₁, v₂, v₃` (`v_j ≠ v₀`) when each `v_j`
has an external incident edge outside `{e₁, e₂, e₃}`. -/
theorem no_deg3_vertex_localized_eigenvector [Finite BEdge]
    {e₁ e₂ e₃ : BEdge} {v₀ v₁ v₂ v₃ : V}
    (he₁₂ : e₁ ≠ e₂) (he₁₃ : e₁ ≠ e₃) (he₂₃ : e₂ ≠ e₃)
    (hv₀₁ : v₀ ≠ v₁) (hv₀₂ : v₀ ≠ v₂) (hv₀₃ : v₀ ≠ v₃)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hsrc₁ : G.src e₁ = v₀) (htgt₁ : G.tgt e₁ = v₁)
    (hsrc₂ : G.src e₂ = v₀) (htgt₂ : G.tgt e₂ = v₂)
    (hsrc₃ : G.src e₃ = v₀) (htgt₃ : G.tgt e₃ = v₃)
    (hext₁ : ∃ e' ∉ ({e₁, e₂, e₃} : Set BEdge), G.src e' = v₁ ∨ G.tgt e' = v₁)
    (hext₂ : ∃ e' ∉ ({e₁, e₂, e₃} : Set BEdge), G.src e' = v₂ ∨ G.tgt e' = v₂)
    (hext₃ : ∃ e' ∉ ({e₁, e₂, e₃} : Set BEdge), G.src e' = v₃ ∨ G.tgt e' = v₃)
    {k : ℝ} (hk : k ≠ 0) :
    ¬ ∃ X : HarmonicState BEdge, IsHarmonicEigenvector G k X ∧ IsSupportedOn {e₁, e₂, e₃} X := by
  classical
  let _ := Fintype.ofFinite BEdge
  rintro ⟨X, ⟨hne, ⟨Φ, hΦ⟩, hkirch⟩, hsupp⟩
  have hΦ₁ : Φ v₁ = 0 := trace_eq_zero_of_external G hΦ hsupp.2 hext₁
  have hΦ₂ : Φ v₂ = 0 := trace_eq_zero_of_external G hΦ hsupp.2 hext₂
  have hΦ₃ : Φ v₃ = 0 := trace_eq_zero_of_external G hΦ hsupp.2 hext₃
  have hw₁ : X.A e₁ * Real.sin (k * G.edgeLen e₁) + X.B e₁ * Real.cos (k * G.edgeLen e₁) = 0 := by
    have := hΦ.2 e₁; rw [htgt₁, hΦ₁] at this; simpa [edgeWave] using this
  have hw₂ : X.A e₂ * Real.sin (k * G.edgeLen e₂) + X.B e₂ * Real.cos (k * G.edgeLen e₂) = 0 := by
    have := hΦ.2 e₂; rw [htgt₂, hΦ₂] at this; simpa [edgeWave] using this
  have hw₃ : X.A e₃ * Real.sin (k * G.edgeLen e₃) + X.B e₃ * Real.cos (k * G.edgeLen e₃) = 0 := by
    have := hΦ.2 e₃; rw [htgt₃, hΦ₃] at this; simpa [edgeWave] using this
  have hflux_tgt (e₀ : BEdge) (v : V)
      (h1 : e₀ = e₁ → v = v₁) (h2 : e₀ = e₂ → v = v₂) (h3 : e₀ = e₃ → v = v₃)
      (hv₀ : v₀ ≠ v) (htgt₀ : G.tgt e₀ = v)
      (hne_other : ∀ e' ∈ ({e₁, e₂, e₃} : Set BEdge), e' ≠ e₀ → G.tgt e' ≠ v) :
      outgoingFluxAt G k X v = -edgeWaveDeriv k X e₀ (G.edgeLen e₀) := by
    rw [outgoingFluxAt_eq_sum, Finset.sum_filter, Finset.sum_filter]
    have hsrc_zero : (∑ e' : BEdge, if G.src e' = v then edgeWaveDeriv k X e' 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun e' _ ↦ ite_eq_right_iff.mpr fun hs ↦ ?_
      have h1' : e' ≠ e₁ := fun h ↦ hv₀ (hsrc₁.symm.trans (h ▸ hs))
      have h2' : e' ≠ e₂ := fun h ↦ hv₀ (hsrc₂.symm.trans (h ▸ hs))
      have h3' : e' ≠ e₃ := fun h ↦ hv₀ (hsrc₃.symm.trans (h ▸ hs))
      have h0 := hsupp.2 e' (by simp [h1', h2', h3'])
      simp [h0.1]
    have htgt_single : (∑ e' : BEdge,
        if G.tgt e' = v then edgeWaveDeriv k X e' (G.edgeLen e') else 0) =
        ∑ e' : BEdge, if e' = e₀ then edgeWaveDeriv k X e₀ (G.edgeLen e₀) else 0 := by
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      by_cases he' : e' = e₀
      · subst he'; simp [htgt₀]
      · by_cases hm : e' ∈ ({e₁, e₂, e₃} : Set BEdge)
        · simp [he', hne_other e' hm he']
        · have h0 := hsupp.2 e' hm
          simp [he', edgeWaveDeriv, h0.1, h0.2]
    rw [hsrc_zero, htgt_single, Finset.sum_ite_eq']
    simp
  have hd₁ : X.A e₁ * Real.cos (k * G.edgeLen e₁) - X.B e₁ * Real.sin (k * G.edgeLen e₁) = 0 := by
    have h0 := hkirch v₁
    rw [SatisfiesKirchhoffAt, hflux_tgt e₁ v₁ (fun _ ↦ rfl) (fun h ↦ False.elim (he₁₂ h))
      (fun h ↦ False.elim (he₁₃ h)) hv₀₁ htgt₁] at h0
    · simp only [edgeWaveDeriv] at h0
      have hmul : k * (X.A e₁ * Real.cos (k * G.edgeLen e₁) -
          X.B e₁ * Real.sin (k * G.edgeLen e₁)) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hk
    · intro e' hm he'
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl
      · exact False.elim (he' rfl)
      · rw [htgt₂]; exact hv₁₂.symm
      · rw [htgt₃]; exact hv₁₃.symm
  have hd₂ : X.A e₂ * Real.cos (k * G.edgeLen e₂) - X.B e₂ * Real.sin (k * G.edgeLen e₂) = 0 := by
    have h0 := hkirch v₂
    rw [SatisfiesKirchhoffAt, hflux_tgt e₂ v₂ (fun h ↦ False.elim (he₁₂ h.symm)) (fun _ ↦ rfl)
      (fun h ↦ False.elim (he₂₃ h)) hv₀₂ htgt₂] at h0
    · simp only [edgeWaveDeriv] at h0
      have hmul : k * (X.A e₂ * Real.cos (k * G.edgeLen e₂) -
          X.B e₂ * Real.sin (k * G.edgeLen e₂)) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hk
    · intro e' hm he'
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl
      · rw [htgt₁]; exact hv₁₂
      · exact False.elim (he' rfl)
      · rw [htgt₃]; exact hv₂₃.symm
  have hd₃ : X.A e₃ * Real.cos (k * G.edgeLen e₃) - X.B e₃ * Real.sin (k * G.edgeLen e₃) = 0 := by
    have h0 := hkirch v₃
    rw [SatisfiesKirchhoffAt, hflux_tgt e₃ v₃ (fun h ↦ False.elim (he₁₃ h.symm))
      (fun h ↦ False.elim (he₂₃ h.symm)) (fun _ ↦ rfl) hv₀₃ htgt₃] at h0
    · simp only [edgeWaveDeriv] at h0
      have hmul : k * (X.A e₃ * Real.cos (k * G.edgeLen e₃) -
          X.B e₃ * Real.sin (k * G.edgeLen e₃)) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hk
    · intro e' hm he'
      simp only [mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl
      · rw [htgt₁]; exact hv₁₃
      · rw [htgt₂]; exact hv₂₃
      · exact False.elim (he' rfl)
  obtain ⟨hA₁, hB₁⟩ := eq_zero_of_rot_eq_zero hw₁ hd₁
  obtain ⟨hA₂, hB₂⟩ := eq_zero_of_rot_eq_zero hw₂ hd₂
  obtain ⟨hA₃, hB₃⟩ := eq_zero_of_rot_eq_zero hw₃ hd₃
  apply hne
  ext e'
  · by_cases h1' : e' = e₁
    · subst h1'; exact hA₁
    · by_cases h2' : e' = e₂
      · subst h2'; exact hA₂
      · by_cases h3' : e' = e₃
        · subst h3'; exact hA₃
        · exact (hsupp.2 e' (by simp [h1', h2', h3'])).1
  · by_cases h1' : e' = e₁
    · subst h1'; exact hB₁
    · by_cases h2' : e' = e₂
      · subst h2'; exact hB₂
      · by_cases h3' : e' = e₃
        · subst h3'; exact hB₃
        · exact (hsupp.2 e' (by simp [h1', h2', h3'])).2

end ElementaryObstructions

end

end Papers.arxiv_2203_09635
