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

public import PaperLib.Analysis.MetricGraph.Gluing
public import «Papers».arxiv_2203_09635.Spectral

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact Localized Eigenvectors on Metric Graph Configurations

This module formalizes Definition 2.1 (localized eigenvectors) and all positive exact-localization
results from Section 3, Table 4, and Appendix A of `arXiv:2203.09635v1`:
1. **Localized eigenvectors**: `IsSupportedOn` (nontrivial mode vanishing outside a subgraph edge
   set `S`) and `IsLocalized` (supported on a proper subset `S ≠ Set.univ`).
2. **Triangle 1-2-3 (`\label{tria123}`)**: `IsEmbeddedTriangle`, `triangleState`, sufficiency
   `triangle_exists_localized_eigenvector` (`l₁/n₁ = l₂/n₂ = l₃/n₃` with `n₁ + n₂ + n₃` even),
   and necessity `triangle_localized_imp_resonance`.
3. **Pumpkin subgraphs (`\label{pump12}`)**: `IsEmbeddedPumpkin2`, `pumpkin2State`, sufficiency
   `pumpkin2_exists_localized_eigenvector` (`l₁/n₁ = l₂/n₂` with `n₁, n₂` of the same parity),
   and the 2-parameter 3-pumpkin family `pumpkin3_exists_localized_eigenmode`.
4. **Quadrilateral 1-2-3-4 and two / $L$ connected leaves (`\label{texact}`, Appendix A.1)**:
   `IsEmbeddedQuadrilateral`, `quadrilateral_exists_localized_eigenvector`,
   `IsTwoConnectedLeaves`, `two_leaves_exists_localized_eigenvector` (`(2p+1) l₁ - (2q+1) l₂ = 0`),
   and `n_leaves_exists_localized_eigenmode`.
5. **Connecting localized eigenvectors (Section 3.2)**: `wedgeHarmonicState`,
   `pointedWedge_eigenmode`, and `pointedWedge_localized_eigenvector` on
   `MetricGraph.pointedWedgeRayless`.

## Main declarations

- `Papers.«arxiv-2203.09635».IsSupportedOn`, `Papers.«arxiv-2203.09635».IsLocalized`
- `Papers.«arxiv-2203.09635».IsEmbeddedTriangle`, `Papers.«arxiv-2203.09635».triangleState`,
  `Papers.«arxiv-2203.09635».triangle_exists_localized_eigenvector`,
  `Papers.«arxiv-2203.09635».triangle_localized_imp_resonance`
- `Papers.«arxiv-2203.09635».IsEmbeddedPumpkin2`, `Papers.«arxiv-2203.09635».pumpkin2State`,
  `Papers.«arxiv-2203.09635».pumpkin2_exists_localized_eigenvector`,
  `Papers.«arxiv-2203.09635».pumpkin3_exists_localized_eigenmode`
- `Papers.«arxiv-2203.09635».IsEmbeddedQuadrilateral`,
  `Papers.«arxiv-2203.09635».quadrilateral_exists_localized_eigenvector`,
  `Papers.«arxiv-2203.09635».IsTwoConnectedLeaves`,
  `Papers.«arxiv-2203.09635».two_leaves_exists_localized_eigenvector`,
  `Papers.«arxiv-2203.09635».n_leaves_exists_localized_eigenmode`
- `Papers.«arxiv-2203.09635».wedgeHarmonicState`,
  `Papers.«arxiv-2203.09635».pointedWedge_eigenmode`,
  `Papers.«arxiv-2203.09635».pointedWedge_localized_eigenvector`

## Source correspondence

Corresponds to Definition 2.1, Section 3, Table 4, and Appendix A of
`loca.tex` (`arXiv:2203.09635v1`):
- Definition `\label{localevector}`: `IsSupportedOn`, `IsLocalized`.
- Theorem `\label{tria123}`: `triangle_exists_localized_eigenvector`,
  `triangle_localized_imp_resonance`.
- Theorem `\label{pump12}` and 3-pumpkin remark: `pumpkin2_exists_localized_eigenvector`,
  `pumpkin3_exists_localized_eigenmode`.
- Table `\label{texact}` and Appendix A.1: `quadrilateral_exists_localized_eigenvector`,
  `two_leaves_exists_localized_eigenvector`, `n_leaves_exists_localized_eigenmode`.
- Section 3.2 connecting theorem (Theorem 3.4): `pointedWedge_eigenmode`,
  `pointedWedge_localized_eigenvector`.
-/

@[expose] public section

namespace Papers.arxiv_2203_09635

noncomputable section

open Set

/-! ### 1. Definition 2.1: Localized Eigenvectors and Resonance Helpers -/

section LocalizationDef

variable {V BEdge : Type*}

/-- A harmonic state `X` is *supported on* the edge subset `S : Set BEdge` if `X ≠ 0` and all
amplitudes `X.A e`, `X.B e` vanish for `e ∉ S`. -/
def IsSupportedOn (S : Set BEdge) (X : HarmonicState BEdge) : Prop :=
  X ≠ 0 ∧ ∀ e ∉ S, X.A e = 0 ∧ X.B e = 0

/-- Definition 2.1 (`\label{localevector}`): a harmonic state `X` is *localized* if it is
nontrivial and vanishes on all edges outside some proper subset `S ≠ Set.univ`. -/
def IsLocalized (X : HarmonicState BEdge) : Prop :=
  ∃ S : Set BEdge, S ≠ Set.univ ∧ IsSupportedOn S X

lemma isLocalized_of_isSupportedOn {S : Set BEdge} {X : HarmonicState BEdge}
    (hsupp : IsSupportedOn S X) (hne : ∃ e : BEdge, e ∉ S) :
    IsLocalized X := by
  refine ⟨S, fun hU ↦ ?_, hsupp⟩
  obtain ⟨e, he⟩ := hne
  exact he (hU ▸ mem_univ e)

/-- At nonzero wavenumber `k ≠ 0`, `IsSupportedOn S X` is equivalent to `X ≠ 0` together with
the pointwise vanishing of `edgeWave k X e` on `[0, ℓ_e]` for every `e ∉ S`. -/
theorem isSupportedOn_iff_edgeWave_zero (G : MetricGraph V BEdge Empty) {k : ℝ} (hk : k ≠ 0)
    (S : Set BEdge) (X : HarmonicState BEdge) :
    IsSupportedOn S X ↔
      X ≠ 0 ∧ ∀ e ∉ S, ∀ x ∈ Icc 0 (G.edgeLen e), edgeWave k X e x = 0 := by
  refine ⟨fun ⟨hne, h0⟩ ↦ ⟨hne, fun e he ↦
      (edgeWave_eq_zero_on_Icc_iff hk (G.edgeLen_pos e) X e).mpr (h0 e he)⟩,
    fun ⟨hne, hw⟩ ↦ ⟨hne, fun e he ↦
      (edgeWave_eq_zero_on_Icc_iff hk (G.edgeLen_pos e) X e).mp (hw e he)⟩⟩

/-- Any harmonic state vanishing outside `S` and vanishing at the endpoints of every edge in `S`
is continuous on `G` with zero vertex trace `Φ = 0`. -/
theorem isContinuousWith_zero_of_supported (G : MetricGraph V BEdge Empty) {S : Set BEdge}
    {k : ℝ} {X : HarmonicState BEdge}
    (h0 : ∀ e ∉ S, X.A e = 0 ∧ X.B e = 0)
    (hS0 : ∀ e ∈ S, edgeWave k X e 0 = 0)
    (hSl : ∀ e ∈ S, edgeWave k X e (G.edgeLen e) = 0) :
    IsContinuousWith G k X (fun _ ↦ 0) := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · by_cases he : e ∈ S
    · exact hS0 e he
    · simp [edgeWave, (h0 e he).1, (h0 e he).2]
  · by_cases he : e ∈ S
    · exact hSl e he
    · simp [edgeWave, (h0 e he).1, (h0 e he).2]

private lemma wavenumber_mul_len_eq {l₁ l₂ : ℝ} (hl₁ : l₁ ≠ 0) {n₁ n₂ : ℤ} (hn₁ : n₁ ≠ 0)
    (h12 : l₁ / (n₁ : ℝ) = l₂ / (n₂ : ℝ)) :
    ((n₁ : ℝ) * Real.pi / l₁) * l₂ = (n₂ : ℝ) * Real.pi := by
  have hn₁R : (n₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₁
  have hn₂R : (n₂ : ℝ) ≠ 0 := by
    intro h0; rw [h0, div_zero] at h12; exact div_ne_zero hl₁ hn₁R h12
  have heq : l₂ * (n₁ : ℝ) = l₁ * (n₂ : ℝ) := by
    have := (div_eq_div_iff hn₁R hn₂R).mp h12; linarith
  calc ((n₁ : ℝ) * Real.pi / l₁) * l₂
      = (l₂ * (n₁ : ℝ)) * Real.pi / l₁ := by ring
    _ = (l₁ * (n₂ : ℝ)) * Real.pi / l₁ := by rw [heq]
    _ = (n₂ : ℝ) * Real.pi := by field_simp

private lemma neg_one_zpow_eq_of_even_sub {n₁ n₂ : ℤ} (hpar : Even (n₁ - n₂)) :
    (-1 : ℝ) ^ n₁ = (-1 : ℝ) ^ n₂ := by
  obtain ⟨m, hm⟩ := hpar
  have hn1_eq : n₁ = n₂ + (m + m) := by linarith
  rw [hn1_eq, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), Even.neg_one_zpow ⟨m, rfl⟩, mul_one]

private lemma cos_odd_mul_pi_div_two (m : ℤ) :
    Real.cos ((2 * (m : ℝ) + 1) * (Real.pi / 2)) = 0 := by
  have h1 : (2 * (m : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + (m : ℝ) * Real.pi := by ring
  simp [h1, Real.cos_add_int_mul_pi]

private lemma sum_filter_ite2 {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (v : β) (e₁ e₂ : α) (h12 : e₁ ≠ e₂) (c₁ c₂ : ℝ) :
    (∑ e ∈ Finset.univ.filter (fun e ↦ f e = v),
      if e = e₁ then c₁ else if e = e₂ then c₂ else 0) =
    (if f e₁ = v then c₁ else 0) + (if f e₂ = v then c₂ else 0) := by
  rw [Finset.sum_filter]
  have h : ∀ e : α,
      (if f e = v then (if e = e₁ then c₁ else if e = e₂ then c₂ else 0) else 0) =
      (if e = e₁ then (if f e₁ = v then c₁ else 0) else 0) +
      (if e = e₂ then (if f e₂ = v then c₂ else 0) else 0) := by
    intro e
    by_cases h1 : e = e₁
    · subst h1; simp [h12]
    · by_cases h2 : e = e₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private lemma sum_filter_ite3 {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (v : β) (e₁ e₂ e₃ : α) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (c₁ c₂ c₃ : ℝ) :
    (∑ e ∈ Finset.univ.filter (fun e ↦ f e = v),
      if e = e₁ then c₁ else if e = e₂ then c₂ else if e = e₃ then c₃ else 0) =
    (if f e₁ = v then c₁ else 0) + (if f e₂ = v then c₂ else 0) + (if f e₃ = v then c₃ else 0) := by
  rw [Finset.sum_filter]
  have h : ∀ e : α,
      (if f e = v then
        (if e = e₁ then c₁ else if e = e₂ then c₂ else if e = e₃ then c₃ else 0) else 0) =
      (if e = e₁ then (if f e₁ = v then c₁ else 0) else 0) +
      (if e = e₂ then (if f e₂ = v then c₂ else 0) else 0) +
      (if e = e₃ then (if f e₃ = v then c₃ else 0) else 0) := by
    intro e
    by_cases h1 : e = e₁
    · subst h1; simp [h12, h13]
    · by_cases h2 : e = e₂
      · subst h2; simp [h1, h23]
      · by_cases h3 : e = e₃
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private lemma sum_filter_ite4 {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (v : β) (e₁ e₂ e₃ e₄ : α)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄)
    (c₁ c₂ c₃ c₄ : ℝ) :
    (∑ e ∈ Finset.univ.filter (fun e ↦ f e = v),
      if e = e₁ then c₁ else if e = e₂ then c₂ else if e = e₃ then c₃
      else if e = e₄ then c₄ else 0) =
    (if f e₁ = v then c₁ else 0) + (if f e₂ = v then c₂ else 0) +
    (if f e₃ = v then c₃ else 0) + (if f e₄ = v then c₄ else 0) := by
  rw [Finset.sum_filter]
  have h : ∀ e : α,
      (if f e = v then
        (if e = e₁ then c₁ else if e = e₂ then c₂ else if e = e₃ then c₃
         else if e = e₄ then c₄ else 0) else 0) =
      (if e = e₁ then (if f e₁ = v then c₁ else 0) else 0) +
      (if e = e₂ then (if f e₂ = v then c₂ else 0) else 0) +
      (if e = e₃ then (if f e₃ = v then c₃ else 0) else 0) +
      (if e = e₄ then (if f e₄ = v then c₄ else 0) else 0) := by
    intro e
    by_cases h1 : e = e₁
    · subst h1; simp [h12, h13, h14]
    · by_cases h2 : e = e₂
      · subst h2; simp [h1, h23, h24]
      · by_cases h3 : e = e₃
        · subst h3; simp [h1, h2, h34]
        · by_cases h4 : e = e₄
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

end LocalizationDef

/-! ### 2. Triangle 1-2-3 Localized Eigenvectors (Theorem 3.1) -/

section Triangle123

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Configuration of Fig. 8 (`tri123`): three distinct edges `e₁, e₂, e₃` forming a directed
triangle `v₁ → v₂ → v₃` and `v₁ → v₃` on three distinct vertices `v₁, v₂, v₃`. -/
structure IsEmbeddedTriangle (e₁ e₂ e₃ : BEdge) (v₁ v₂ v₃ : V) : Prop where
  e₁_ne_e₂ : e₁ ≠ e₂
  e₁_ne_e₃ : e₁ ≠ e₃
  e₂_ne_e₃ : e₂ ≠ e₃
  v₁_ne_v₂ : v₁ ≠ v₂
  v₁_ne_v₃ : v₁ ≠ v₃
  v₂_ne_v₃ : v₂ ≠ v₃
  src_e₁ : G.src e₁ = v₁
  tgt_e₁ : G.tgt e₁ = v₂
  src_e₂ : G.src e₂ = v₂
  tgt_e₂ : G.tgt e₂ = v₃
  src_e₃ : G.src e₃ = v₁
  tgt_e₃ : G.tgt e₃ = v₃

/-- Explicit standing-wave eigenvector `V = sin(k x) (1, (-1)^{n₁}, -1)^T` supported on the
triangle `{e₁, e₂, e₃}` (`\eqref{tria123}`). -/
def triangleState [DecidableEq BEdge] (e₁ e₂ e₃ : BEdge) (n₁ : ℤ) : HarmonicState BEdge where
  A e := if e = e₁ then 1 else if e = e₂ then (-1 : ℝ) ^ n₁ else if e = e₃ then -1 else 0
  B := 0

/-- **Theorem 3.1 (`\label{tria123}`, sufficiency)**: if `l₁/n₁ = l₂/n₂ = l₃/n₃` for integers
`n₁, n₂, n₃` (`n₁ ≠ 0`) with `n₁ + n₂ + n₃` even, then `triangleState e₁ e₂ e₃ n₁` is an exact
localized harmonic eigenvector with eigenvalue `-(n₁ π / l₁)^2` supported on `{e₁, e₂, e₃}`. -/
theorem triangle_exists_localized_eigenvector [Finite BEdge] [DecidableEq BEdge]
    {e₁ e₂ e₃ : BEdge} {v₁ v₂ v₃ : V} (hTri : IsEmbeddedTriangle G e₁ e₂ e₃ v₁ v₂ v₃)
    {n₁ n₂ n₃ : ℤ} (hn₁ : n₁ ≠ 0) (heven : Even (n₁ + n₂ + n₃))
    (h12 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₂ / (n₂ : ℝ))
    (h13 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₃ / (n₃ : ℝ)) :
    let k := (n₁ : ℝ) * Real.pi / G.edgeLen e₁
    let X := triangleState e₁ e₂ e₃ n₁
    IsHarmonicEigenvector G k X ∧ IsSupportedOn {e₁, e₂, e₃} X := by
  classical
  let _ := Fintype.ofFinite BEdge
  intro k X
  have hl₁ : G.edgeLen e₁ ≠ 0 := G.edgeLen_ne_zero e₁
  have hkl₁ : k * G.edgeLen e₁ = (n₁ : ℝ) * Real.pi := by dsimp only [k]; field_simp
  have hkl₂ : k * G.edgeLen e₂ = (n₂ : ℝ) * Real.pi := wavenumber_mul_len_eq hl₁ hn₁ h12
  have hkl₃ : k * G.edgeLen e₃ = (n₃ : ℝ) * Real.pi := wavenumber_mul_len_eq hl₁ hn₁ h13
  have hA₁ : X.A e₁ = 1 := by simp [X, triangleState]
  have hA₂ : X.A e₂ = (-1 : ℝ) ^ n₁ := by simp [X, triangleState, hTri.e₁_ne_e₂.symm]
  have hA₃ : X.A e₃ = -1 := by
    simp [X, triangleState, hTri.e₁_ne_e₃.symm, hTri.e₂_ne_e₃.symm]
  have hB_all : ∀ e, X.B e = 0 := fun _ ↦ rfl
  have hsupp : IsSupportedOn {e₁, e₂, e₃} X := by
    refine ⟨fun hX ↦ ?_, fun e he ↦ ?_⟩
    · have : X.A e₁ = 0 := congrFun (congrArg HarmonicState.A hX) e₁
      linarith
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
      exact ⟨by simp [X, triangleState, he.1, he.2.1, he.2.2], rfl⟩
  have hcont : IsContinuousWith G k X (fun _ ↦ 0) := by
    refine isContinuousWith_zero_of_supported G (S := {e₁, e₂, e₃}) hsupp.2
      (fun e _ ↦ by simp [edgeWave, hB_all]) (fun e he ↦ ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · simp [edgeWave, hB_all, hkl₁, Real.sin_int_mul_pi]
    · simp [edgeWave, hB_all, hkl₂, Real.sin_int_mul_pi]
    · simp [edgeWave, hB_all, hkl₃, Real.sin_int_mul_pi]
  have hkirch : SatisfiesKirchhoff G k X := by
    intro v
    rw [SatisfiesKirchhoffAt, outgoingFluxAt_eq_sum]
    have hsrc : ∀ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
        edgeWaveDeriv k X e 0 =
          if e = e₁ then k
          else if e = e₂ then k * (-1 : ℝ) ^ n₁ else if e = e₃ then -k else 0 := by
      intro e _
      rw [edgeWaveDeriv_zero_coord]
      by_cases h1 : e = e₁
      · subst h1; simp [hA₁]
      · by_cases h2 : e = e₂
        · subst h2; simp [h1, hA₂]
        · by_cases h3 : e = e₃
          · subst h3; simp [h1, h2, hA₃]
          · have h0 := hsupp.2 e (by simp [h1, h2, h3]); simp [h1, h2, h3, h0.1]
    have htgt : ∀ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
        edgeWaveDeriv k X e (G.edgeLen e) =
          if e = e₁ then k * (-1 : ℝ) ^ n₁
          else if e = e₂ then k * (-1 : ℝ) ^ (n₁ + n₂)
          else if e = e₃ then -k * (-1 : ℝ) ^ n₃ else 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp [edgeWaveDeriv, hA₁, hB_all, hkl₁, Real.cos_int_mul_pi]
      · by_cases h2 : e = e₂
        · subst h2
          simp only [h1, ↓reduceIte, edgeWaveDeriv, hA₂, hB_all, zero_mul, sub_zero,
            hkl₂, Real.cos_int_mul_pi]
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        · by_cases h3 : e = e₃
          · subst h3
            simp only [h1, h2, ↓reduceIte, edgeWaveDeriv, hA₃, hB_all, zero_mul,
              sub_zero, hkl₃, Real.cos_int_mul_pi]
            ring
          · have h0 := hsupp.2 e (by simp [h1, h2, h3])
            simp [h1, h2, h3, edgeWaveDeriv, h0.1, h0.2]
    rw [Finset.sum_congr rfl hsrc, Finset.sum_congr rfl htgt,
      sum_filter_ite3 G.src v e₁ e₂ e₃ hTri.e₁_ne_e₂ hTri.e₁_ne_e₃ hTri.e₂_ne_e₃,
      sum_filter_ite3 G.tgt v e₁ e₂ e₃ hTri.e₁_ne_e₂ hTri.e₁_ne_e₃ hTri.e₂_ne_e₃,
      hTri.src_e₁, hTri.src_e₂, hTri.src_e₃, hTri.tgt_e₁, hTri.tgt_e₂, hTri.tgt_e₃]
    have hpow : (-1 : ℝ) ^ (n₁ + n₂) = (-1 : ℝ) ^ n₃ := by
      have h1 : (-1 : ℝ) ^ (n₁ + n₂ + n₃) = 1 := heven.neg_one_zpow
      have h2 : (-1 : ℝ) ^ (n₁ + n₂) * (-1 : ℝ) ^ n₃ = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), h1]
      have h3 : (-1 : ℝ) ^ n₃ * (-1 : ℝ) ^ n₃ = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        exact Even.neg_one_zpow ⟨n₃, rfl⟩
      rcases mul_self_eq_one_iff.mp h3 with h | h <;> rw [h] at h2 <;> linarith
    by_cases hv1 : v₁ = v <;> by_cases hv2 : v₂ = v <;> by_cases hv3 : v₃ = v
    · exact absurd (hv1.trans hv2.symm) hTri.v₁_ne_v₂
    · exact absurd (hv1.trans hv2.symm) hTri.v₁_ne_v₂
    · exact absurd (hv1.trans hv3.symm) hTri.v₁_ne_v₃
    · simp [hv1, hv2, hv3]
    · exact absurd (hv2.trans hv3.symm) hTri.v₂_ne_v₃
    · simp [hv1, hv2, hv3]
    · simp [hv1, hv2, hv3, hpow]
    · simp [hv1, hv2, hv3]
  exact ⟨⟨hsupp.1, ⟨_, hcont⟩, hkirch⟩, hsupp⟩

/-- **Theorem 3.1 (`\label{tria123}`, necessity)**: if `v₁, v₂, v₃` each have at least one
external incident edge outside `{e₁, e₂, e₃}`, then any nontrivial harmonic eigenvector at
wavenumber `k ≠ 0` supported on `{e₁, e₂, e₃}` satisfies `B = 0`, `A₂ = (-1)^{n₁} A₁`,
`A₃ = -A₁ ≠ 0`, `l₁/n₁ = l₂/n₂ = l₃/n₃`, and `n₁ + n₂ + n₃` even. -/
theorem triangle_localized_imp_resonance [Finite BEdge]
    {e₁ e₂ e₃ : BEdge} {v₁ v₂ v₃ : V} (hTri : IsEmbeddedTriangle G e₁ e₂ e₃ v₁ v₂ v₃)
    (hext₁ : ∃ e ∉ ({e₁, e₂, e₃} : Set BEdge), G.src e = v₁ ∨ G.tgt e = v₁)
    (hext₂ : ∃ e ∉ ({e₁, e₂, e₃} : Set BEdge), G.src e = v₂ ∨ G.tgt e = v₂)
    (hext₃ : ∃ e ∉ ({e₁, e₂, e₃} : Set BEdge), G.src e = v₃ ∨ G.tgt e = v₃)
    {k : ℝ} (hk : k ≠ 0) {X : HarmonicState BEdge}
    (heig : IsHarmonicEigenvector G k X) (hsupp : IsSupportedOn {e₁, e₂, e₃} X) :
    X.B e₁ = 0 ∧ X.B e₂ = 0 ∧ X.B e₃ = 0 ∧ X.A e₁ ≠ 0 ∧
      ∃ n₁ n₂ n₃ : ℤ, n₁ ≠ 0 ∧ Even (n₁ + n₂ + n₃) ∧
        G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₂ / (n₂ : ℝ) ∧
        G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₃ / (n₃ : ℝ) ∧
        X.A e₂ = (-1 : ℝ) ^ n₁ * X.A e₁ ∧ X.A e₃ = -X.A e₁ := by
  classical
  let _ := Fintype.ofFinite BEdge
  obtain ⟨⟨Φ, hΦ⟩, hkirch⟩ := heig.2
  have hΦ_zero : ∀ v ∈ ({v₁, v₂, v₃} : Set V), Φ v = 0 := by
    intro v hv
    have hext : ∃ e ∉ ({e₁, e₂, e₃} : Set BEdge), G.src e = v ∨ G.tgt e = v := by
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      exacts [hext₁, hext₂, hext₃]
    obtain ⟨e, he, hinc⟩ := hext
    obtain ⟨hA0, hB0⟩ := hsupp.2 e he
    rcases hinc with hs | ht
    · have := hΦ.1 e; rw [hs] at this; simp [edgeWave, hA0, hB0] at this; exact this.symm
    · have := hΦ.2 e; rw [ht] at this; simp [edgeWave, hA0, hB0] at this; exact this.symm
  have hB₁ : X.B e₁ = 0 := by
    have := hΦ.1 e₁; rw [hTri.src_e₁, hΦ_zero v₁ (by simp)] at this
    simpa [edgeWave] using this
  have hB₂ : X.B e₂ = 0 := by
    have := hΦ.1 e₂; rw [hTri.src_e₂, hΦ_zero v₂ (by simp)] at this
    simpa [edgeWave] using this
  have hB₃ : X.B e₃ = 0 := by
    have := hΦ.1 e₃; rw [hTri.src_e₃, hΦ_zero v₁ (by simp)] at this
    simpa [edgeWave] using this
  have hsin₁ : X.A e₁ * Real.sin (k * G.edgeLen e₁) = 0 := by
    have := hΦ.2 e₁; rw [hTri.tgt_e₁, hΦ_zero v₂ (by simp)] at this
    simpa [edgeWave, hB₁] using this
  have hsin₂ : X.A e₂ * Real.sin (k * G.edgeLen e₂) = 0 := by
    have := hΦ.2 e₂; rw [hTri.tgt_e₂, hΦ_zero v₃ (by simp)] at this
    simpa [edgeWave, hB₂] using this
  have hsin₃ : X.A e₃ * Real.sin (k * G.edgeLen e₃) = 0 := by
    have := hΦ.2 e₃; rw [hTri.tgt_e₃, hΦ_zero v₃ (by simp)] at this
    simpa [edgeWave, hB₃] using this
  have hflux_eval (v : V) :
      outgoingFluxAt G k X v =
        (if v₁ = v then k * X.A e₁ else 0) +
        (if v₂ = v then k * X.A e₂ else 0) +
        (if v₁ = v then k * X.A e₃ else 0) -
        ((if v₂ = v then k * (X.A e₁ * Real.cos (k * G.edgeLen e₁)) else 0) +
         (if v₃ = v then k * (X.A e₂ * Real.cos (k * G.edgeLen e₂)) else 0) +
         (if v₃ = v then k * (X.A e₃ * Real.cos (k * G.edgeLen e₃)) else 0)) := by
    rw [outgoingFluxAt_eq_sum]
    have hsrc : ∀ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
        edgeWaveDeriv k X e 0 =
          if e = e₁ then k * X.A e₁
          else if e = e₂ then k * X.A e₂
          else if e = e₃ then k * X.A e₃ else 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp
      · by_cases h2 : e = e₂
        · subst h2; simp [h1]
        · by_cases h3 : e = e₃
          · subst h3; simp [h1, h2]
          · have h0 := hsupp.2 e (by simp [h1, h2, h3]); simp [h1, h2, h3, h0.1]
    have htgt : ∀ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
        edgeWaveDeriv k X e (G.edgeLen e) =
          if e = e₁ then k * (X.A e₁ * Real.cos (k * G.edgeLen e₁))
          else if e = e₂ then k * (X.A e₂ * Real.cos (k * G.edgeLen e₂))
          else if e = e₃ then k * (X.A e₃ * Real.cos (k * G.edgeLen e₃)) else 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp [edgeWaveDeriv, hB₁]
      · by_cases h2 : e = e₂
        · subst h2; simp [h1, edgeWaveDeriv, hB₂]
        · by_cases h3 : e = e₃
          · subst h3; simp [h1, h2, edgeWaveDeriv, hB₃]
          · have h0 := hsupp.2 e (by simp [h1, h2, h3])
            simp [h1, h2, h3, edgeWaveDeriv, h0.1, h0.2]
    rw [Finset.sum_congr rfl hsrc, Finset.sum_congr rfl htgt,
      sum_filter_ite3 G.src v e₁ e₂ e₃ hTri.e₁_ne_e₂ hTri.e₁_ne_e₃ hTri.e₂_ne_e₃,
      sum_filter_ite3 G.tgt v e₁ e₂ e₃ hTri.e₁_ne_e₂ hTri.e₁_ne_e₃ hTri.e₂_ne_e₃,
      hTri.src_e₁, hTri.src_e₂, hTri.src_e₃, hTri.tgt_e₁, hTri.tgt_e₂, hTri.tgt_e₃]
  have hf1 : X.A e₁ + X.A e₃ = 0 := by
    have h0 := hkirch v₁
    rw [SatisfiesKirchhoffAt, hflux_eval] at h0
    simp only [↓reduceIte, hTri.v₁_ne_v₂.symm, hTri.v₁_ne_v₃.symm] at h0
    have hmul : k * (X.A e₁ + X.A e₃) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hk
  have hf2 : X.A e₂ - X.A e₁ * Real.cos (k * G.edgeLen e₁) = 0 := by
    have h0 := hkirch v₂
    rw [SatisfiesKirchhoffAt, hflux_eval] at h0
    simp only [↓reduceIte, hTri.v₁_ne_v₂, hTri.v₂_ne_v₃.symm] at h0
    have hmul : k * (X.A e₂ - X.A e₁ * Real.cos (k * G.edgeLen e₁)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hk
  have hf3 : X.A e₂ * Real.cos (k * G.edgeLen e₂) + X.A e₃ * Real.cos (k * G.edgeLen e₃) = 0 := by
    have h0 := hkirch v₃
    rw [SatisfiesKirchhoffAt, hflux_eval] at h0
    simp only [↓reduceIte, hTri.v₁_ne_v₃, hTri.v₂_ne_v₃] at h0
    have hmul : k * (X.A e₂ * Real.cos (k * G.edgeLen e₂) +
        X.A e₃ * Real.cos (k * G.edgeLen e₃)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hk
  have hA₃ : X.A e₃ = -X.A e₁ := by linarith
  have hA₂_cos : X.A e₂ = X.A e₁ * Real.cos (k * G.edgeLen e₁) := by linarith
  have hA₁_ne : X.A e₁ ≠ 0 := by
    intro h0
    apply heig.1
    ext e
    · by_cases h1 : e = e₁
      · subst h1; exact h0
      · by_cases h2 : e = e₂
        · subst h2; rw [hA₂_cos, h0, zero_mul]; rfl
        · by_cases h3 : e = e₃
          · subst h3; rw [hA₃, h0, neg_zero]; rfl
          · exact (hsupp.2 e (by simp [h1, h2, h3])).1
    · by_cases h1 : e = e₁
      · subst h1; exact hB₁
      · by_cases h2 : e = e₂
        · subst h2; exact hB₂
        · by_cases h3 : e = e₃
          · subst h3; exact hB₃
          · exact (hsupp.2 e (by simp [h1, h2, h3])).2
  have hs₁ : Real.sin (k * G.edgeLen e₁) = 0 := (mul_eq_zero.mp hsin₁).resolve_left hA₁_ne
  obtain ⟨n₁, hn₁_eq⟩ := Real.sin_eq_zero_iff.mp hs₁
  have hcos₁ : Real.cos (k * G.edgeLen e₁) = (-1 : ℝ) ^ n₁ := by
    rw [← hn₁_eq, Real.cos_int_mul_pi]
  have hA₂ : X.A e₂ = (-1 : ℝ) ^ n₁ * X.A e₁ := by rw [hA₂_cos, hcos₁]; ring
  have hA₂_ne : X.A e₂ ≠ 0 := by
    rw [hA₂]; exact mul_ne_zero (zpow_ne_zero n₁ (by norm_num)) hA₁_ne
  have hs₂ : Real.sin (k * G.edgeLen e₂) = 0 := (mul_eq_zero.mp hsin₂).resolve_left hA₂_ne
  obtain ⟨n₂, hn₂_eq⟩ := Real.sin_eq_zero_iff.mp hs₂
  have hA₃_ne : X.A e₃ ≠ 0 := by rw [hA₃]; exact neg_ne_zero.mpr hA₁_ne
  have hs₃ : Real.sin (k * G.edgeLen e₃) = 0 := (mul_eq_zero.mp hsin₃).resolve_left hA₃_ne
  obtain ⟨n₃, hn₃_eq⟩ := Real.sin_eq_zero_iff.mp hs₃
  have hn₁_ne : n₁ ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, zero_mul] at hn₁_eq
    exact mul_ne_zero hk (G.edgeLen_ne_zero e₁) hn₁_eq.symm
  have hn₂_ne : n₂ ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, zero_mul] at hn₂_eq
    exact mul_ne_zero hk (G.edgeLen_ne_zero e₂) hn₂_eq.symm
  have hn₃_ne : n₃ ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, zero_mul] at hn₃_eq
    exact mul_ne_zero hk (G.edgeLen_ne_zero e₃) hn₃_eq.symm
  have hres12 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₂ / (n₂ : ℝ) := by
    have hn₁R : (n₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₁_ne
    have hn₂R : (n₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₂_ne
    rw [div_eq_div_iff hn₁R hn₂R]
    apply mul_left_cancel₀ hk
    apply mul_left_cancel₀ Real.pi_ne_zero
    calc Real.pi * (k * (G.edgeLen e₁ * (n₂ : ℝ)))
        = (k * G.edgeLen e₁) * ((n₂ : ℝ) * Real.pi) := by ring
      _ = ((n₁ : ℝ) * Real.pi) * (k * G.edgeLen e₂) := by rw [← hn₁_eq, ← hn₂_eq]
      _ = Real.pi * (k * (G.edgeLen e₂ * (n₁ : ℝ))) := by ring
  have hres13 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₃ / (n₃ : ℝ) := by
    have hn₁R : (n₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₁_ne
    have hn₃R : (n₃ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₃_ne
    rw [div_eq_div_iff hn₁R hn₃R]
    apply mul_left_cancel₀ hk
    apply mul_left_cancel₀ Real.pi_ne_zero
    calc Real.pi * (k * (G.edgeLen e₁ * (n₃ : ℝ)))
        = (k * G.edgeLen e₁) * ((n₃ : ℝ) * Real.pi) := by ring
      _ = ((n₁ : ℝ) * Real.pi) * (k * G.edgeLen e₃) := by rw [← hn₁_eq, ← hn₃_eq]
      _ = Real.pi * (k * (G.edgeLen e₃ * (n₁ : ℝ))) := by ring
  have hparity : Even (n₁ + n₂ + n₃) := by
    rw [hA₂, hA₃, ← hn₂_eq, ← hn₃_eq, Real.cos_int_mul_pi, Real.cos_int_mul_pi] at hf3
    have hmul : X.A e₁ * ((-1 : ℝ) ^ (n₁ + n₂) - (-1 : ℝ) ^ n₃) = 0 := by
      have hz : (-1 : ℝ) ^ (n₁ + n₂) = (-1 : ℝ) ^ n₁ * (-1 : ℝ) ^ n₂ :=
        zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) n₁ n₂
      linear_combination X.A e₁ * hz + hf3
    have hp : (-1 : ℝ) ^ (n₁ + n₂) = (-1 : ℝ) ^ n₃ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA₁_ne)
    have htot : (-1 : ℝ) ^ (n₁ + n₂ + n₃) = 1 := by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hp,
        ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]
      exact Even.neg_one_zpow ⟨n₃, two_mul n₃⟩
    by_contra hodd
    have hneg : (-1 : ℝ) ^ (n₁ + n₂ + n₃) = -1 := (Int.not_even_iff_odd.mp hodd).neg_one_zpow
    linarith
  exact ⟨hB₁, hB₂, hB₃, hA₁_ne, n₁, n₂, n₃, hn₁_ne, hparity, hres12, hres13, hA₂, hA₃⟩

end Triangle123

/-! ### 3. Pumpkin Subgraph Localized Eigenvectors (Theorem 3.3 and 3-Pumpkin) -/

section Pumpkin

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Configuration of Fig. 11 (`pum12`): two distinct parallel edges `e₁, e₂` running from
vertex `v₁` to vertex `v₂` (`v₁ ≠ v₂`). -/
structure IsEmbeddedPumpkin2 (e₁ e₂ : BEdge) (v₁ v₂ : V) : Prop where
  e₁_ne_e₂ : e₁ ≠ e₂
  v₁_ne_v₂ : v₁ ≠ v₂
  src_e₁ : G.src e₁ = v₁
  tgt_e₁ : G.tgt e₁ = v₂
  src_e₂ : G.src e₂ = v₁
  tgt_e₂ : G.tgt e₂ = v₂

/-- Explicit 1-2 standing-wave eigenvector `V = sin(k x) (1, -1)^T` supported on `{e₁, e₂}`
(`\eqref{pump12}`). -/
def pumpkin2State [DecidableEq BEdge] (e₁ e₂ : BEdge) : HarmonicState BEdge where
  A e := if e = e₁ then 1 else if e = e₂ then -1 else 0
  B := 0

/-- **Theorem 3.3 (`\label{pump12}`)**: if two parallel edges `e₁, e₂` between `v₁ ≠ v₂` satisfy
`l₁ / n₁ = l₂ / n₂` for integers `n₁, n₂` (`n₁ ≠ 0`) of the same parity (`Even (n₁ - n₂)`),
then `pumpkin2State e₁ e₂` is an exact localized harmonic eigenvector at wavenumber
`k = n₁ π / l₁` supported on `{e₁, e₂}`. -/
theorem pumpkin2_exists_localized_eigenvector [Finite BEdge] [DecidableEq BEdge]
    {e₁ e₂ : BEdge} {v₁ v₂ : V} (hP : IsEmbeddedPumpkin2 G e₁ e₂ v₁ v₂)
    {n₁ n₂ : ℤ} (hn₁ : n₁ ≠ 0) (hpar : Even (n₁ - n₂))
    (h12 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₂ / (n₂ : ℝ)) :
    let k := (n₁ : ℝ) * Real.pi / G.edgeLen e₁
    let X := pumpkin2State e₁ e₂
    IsHarmonicEigenvector G k X ∧ IsSupportedOn {e₁, e₂} X := by
  let _ := Fintype.ofFinite BEdge
  let _ : DecidableEq V := Classical.decEq V
  intro k X
  have hkl₁ : k * G.edgeLen e₁ = (n₁ : ℝ) * Real.pi := by
    have := G.edgeLen_ne_zero e₁; dsimp only [k]; field_simp
  have hkl₂ : k * G.edgeLen e₂ = (n₂ : ℝ) * Real.pi :=
    wavenumber_mul_len_eq (G.edgeLen_ne_zero e₁) hn₁ h12
  have hsupp : IsSupportedOn {e₁, e₂} X := by
    refine ⟨fun hX ↦ ?_, fun e he ↦ ?_⟩
    · have : X.A e₁ = 0 := congrFun (congrArg HarmonicState.A hX) e₁
      simp [X, pumpkin2State] at this
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
      exact ⟨by simp [X, pumpkin2State, he.1, he.2], rfl⟩
  have hcont : IsContinuousWith G k X (fun _ ↦ 0) := by
    refine isContinuousWith_zero_of_supported G (S := {e₁, e₂}) hsupp.2
      (fun e _ ↦ by simp [edgeWave, X, pumpkin2State]) (fun e he ↦ ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · simp [edgeWave, X, pumpkin2State, hkl₁, Real.sin_int_mul_pi]
    · simp [edgeWave, X, pumpkin2State, hkl₂, Real.sin_int_mul_pi]
  have hkirch : SatisfiesKirchhoff G k X := by
    intro v
    rw [SatisfiesKirchhoffAt, outgoingFluxAt_eq_sum]
    have hsrc : ∀ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
        edgeWaveDeriv k X e 0 = if e = e₁ then k else if e = e₂ then -k else 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp [X, pumpkin2State]
      · by_cases h2 : e = e₂
        · subst h2; simp [h1, X, pumpkin2State]
        · have h0 := hsupp.2 e (by simp [h1, h2]); simp [h1, h2, h0.1]
    have htgt : ∀ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
        edgeWaveDeriv k X e (G.edgeLen e) =
          if e = e₁ then k * (-1 : ℝ) ^ n₁
          else if e = e₂ then -k * (-1 : ℝ) ^ n₂ else 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp [edgeWaveDeriv, X, pumpkin2State, hkl₁, Real.cos_int_mul_pi]
      · by_cases h2 : e = e₂
        · subst h2
          simp only [h1, ↓reduceIte, edgeWaveDeriv, X, pumpkin2State, Pi.zero_apply, zero_mul,
            sub_zero, hkl₂, Real.cos_int_mul_pi]
          ring
        · have h0 := hsupp.2 e (by simp [h1, h2]); simp [h1, h2, edgeWaveDeriv, h0.1, h0.2]
    rw [Finset.sum_congr rfl hsrc, Finset.sum_congr rfl htgt,
      sum_filter_ite2 G.src v e₁ e₂ hP.e₁_ne_e₂,
      sum_filter_ite2 G.tgt v e₁ e₂ hP.e₁_ne_e₂,
      hP.src_e₁, hP.src_e₂, hP.tgt_e₁, hP.tgt_e₂]
    have hpow := neg_one_zpow_eq_of_even_sub hpar
    by_cases hv1 : v₁ = v <;> by_cases hv2 : v₂ = v
    · exact absurd (hv1.trans hv2.symm) hP.v₁_ne_v₂
    · simp [hv1, hv2]
    · simp [hv1, hv2, hpow]
    · simp [hv1, hv2]
  exact ⟨⟨hsupp.1, ⟨_, hcont⟩, hkirch⟩, hsupp⟩

/-- **3-Pumpkin 2-parameter family (Section 3.2, lines 737–744)**: for three distinct parallel
edges `e₁, e₂, e₃` from `v₁` to `v₂` (`v₁ ≠ v₂`) with `l₁/n₁ = l₂/n₂ = l₃/n₃` (`n₁ ≠ 0`) and
`n₁, n₂, n₃` of the same parity, every triple `(a₁, a₂, a₃)` satisfying `a₁ + a₂ + a₃ = 0`
yields a harmonic eigenmode `V_j(x) = a_j sin(k x)` supported on `{e₁, e₂, e₃}`. -/
theorem pumpkin3_exists_localized_eigenmode [Finite BEdge] [DecidableEq BEdge]
    {e₁ e₂ e₃ : BEdge} {v₁ v₂ : V}
    (he₁₂ : e₁ ≠ e₂) (he₁₃ : e₁ ≠ e₃) (he₂₃ : e₂ ≠ e₃) (hv₁₂ : v₁ ≠ v₂)
    (hs₁ : G.src e₁ = v₁) (ht₁ : G.tgt e₁ = v₂)
    (hs₂ : G.src e₂ = v₁) (ht₂ : G.tgt e₂ = v₂)
    (hs₃ : G.src e₃ = v₁) (ht₃ : G.tgt e₃ = v₂)
    {n₁ n₂ n₃ : ℤ} (hn₁ : n₁ ≠ 0) (hpar₁₂ : Even (n₁ - n₂)) (hpar₁₃ : Even (n₁ - n₃))
    (h12 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₂ / (n₂ : ℝ))
    (h13 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₃ / (n₃ : ℝ))
    {a₁ a₂ a₃ : ℝ} (hsum : a₁ + a₂ + a₃ = 0) :
    let k := (n₁ : ℝ) * Real.pi / G.edgeLen e₁
    let X : HarmonicState BEdge :=
      { A := fun e ↦ if e = e₁ then a₁ else if e = e₂ then a₂ else if e = e₃ then a₃ else 0
        B := 0 }
    IsHarmonicEigenmode G k X ∧ ∀ e ∉ ({e₁, e₂, e₃} : Set BEdge), X.A e = 0 ∧ X.B e = 0 := by
  let _ := Fintype.ofFinite BEdge
  let _ : DecidableEq V := Classical.decEq V
  intro k X
  have hkl₁ : k * G.edgeLen e₁ = (n₁ : ℝ) * Real.pi := by
    have := G.edgeLen_ne_zero e₁; dsimp only [k]; field_simp
  have hkl₂ : k * G.edgeLen e₂ = (n₂ : ℝ) * Real.pi :=
    wavenumber_mul_len_eq (G.edgeLen_ne_zero e₁) hn₁ h12
  have hkl₃ : k * G.edgeLen e₃ = (n₃ : ℝ) * Real.pi :=
    wavenumber_mul_len_eq (G.edgeLen_ne_zero e₁) hn₁ h13
  have hsupp0 : ∀ e ∉ ({e₁, e₂, e₃} : Set BEdge), X.A e = 0 ∧ X.B e = 0 := by
    intro e he
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
    exact ⟨by simp [X, he.1, he.2.1, he.2.2], rfl⟩
  have hcont : IsContinuousWith G k X (fun _ ↦ 0) := by
    refine isContinuousWith_zero_of_supported G (S := {e₁, e₂, e₃}) hsupp0
      (fun e _ ↦ by simp [edgeWave, X]) (fun e he ↦ ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · simp [edgeWave, X, hkl₁, Real.sin_int_mul_pi]
    · simp [edgeWave, X, hkl₂, Real.sin_int_mul_pi]
    · simp [edgeWave, X, hkl₃, Real.sin_int_mul_pi]
  have hkirch : SatisfiesKirchhoff G k X := by
    intro v
    rw [SatisfiesKirchhoffAt, outgoingFluxAt_eq_sum]
    have hsrc : ∀ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
        edgeWaveDeriv k X e 0 =
          if e = e₁ then k * a₁ else if e = e₂ then k * a₂ else if e = e₃ then k * a₃ else 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp [X]
      · by_cases h2 : e = e₂
        · subst h2; simp [h1, X]
        · by_cases h3 : e = e₃
          · subst h3; simp [h1, h2, X]
          · have h0 := hsupp0 e (by simp [h1, h2, h3]); simp [h1, h2, h3, h0.1]
    have htgt : ∀ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
        edgeWaveDeriv k X e (G.edgeLen e) =
          if e = e₁ then k * a₁ * (-1 : ℝ) ^ n₁
          else if e = e₂ then k * a₂ * (-1 : ℝ) ^ n₂
          else if e = e₃ then k * a₃ * (-1 : ℝ) ^ n₃ else 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp [edgeWaveDeriv, X, hkl₁, Real.cos_int_mul_pi]; ring
      · by_cases h2 : e = e₂
        · subst h2; simp [h1, edgeWaveDeriv, X, hkl₂, Real.cos_int_mul_pi]; ring
        · by_cases h3 : e = e₃
          · subst h3; simp [h1, h2, edgeWaveDeriv, X, hkl₃, Real.cos_int_mul_pi]; ring
          · have h0 := hsupp0 e (by simp [h1, h2, h3]); simp [h1, h2, h3, edgeWaveDeriv, h0.1, h0.2]
    rw [Finset.sum_congr rfl hsrc, Finset.sum_congr rfl htgt,
      sum_filter_ite3 G.src v e₁ e₂ e₃ he₁₂ he₁₃ he₂₃,
      sum_filter_ite3 G.tgt v e₁ e₂ e₃ he₁₂ he₁₃ he₂₃,
      hs₁, hs₂, hs₃, ht₁, ht₂, ht₃]
    have hp₂ : (-1 : ℝ) ^ n₂ = (-1 : ℝ) ^ n₁ := (neg_one_zpow_eq_of_even_sub hpar₁₂).symm
    have hp₃ : (-1 : ℝ) ^ n₃ = (-1 : ℝ) ^ n₁ := (neg_one_zpow_eq_of_even_sub hpar₁₃).symm
    by_cases hv1 : v₁ = v <;> by_cases hv2 : v₂ = v
    · exact absurd (hv1.trans hv2.symm) hv₁₂
    · simp [hv1, hv2]; linear_combination k * hsum
    · simp [hv1, hv2, hp₂, hp₃]; linear_combination -k * (-1 : ℝ) ^ n₁ * hsum
    · simp [hv1, hv2]
  exact ⟨⟨⟨_, hcont⟩, hkirch⟩, hsupp0⟩

end Pumpkin

/-! ### 4. Quadrilateral 1-2-3-4 and Two / $L$ Connected Leaves (Table 4 & Appendix A.1) -/

section QuadrilateralAndLeaves

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Directed 4-cycle `v₁ → v₂ → v₃ → v₄ → v₁` on four distinct edges and vertices (Table 4). -/
structure IsEmbeddedQuadrilateral (e₁ e₂ e₃ e₄ : BEdge) (v₁ v₂ v₃ v₄ : V) : Prop where
  e₁_ne_e₂ : e₁ ≠ e₂
  e₁_ne_e₃ : e₁ ≠ e₃
  e₁_ne_e₄ : e₁ ≠ e₄
  e₂_ne_e₃ : e₂ ≠ e₃
  e₂_ne_e₄ : e₂ ≠ e₄
  e₃_ne_e₄ : e₃ ≠ e₄
  v₁_ne_v₂ : v₁ ≠ v₂
  v₁_ne_v₃ : v₁ ≠ v₃
  v₁_ne_v₄ : v₁ ≠ v₄
  v₂_ne_v₃ : v₂ ≠ v₃
  v₂_ne_v₄ : v₂ ≠ v₄
  v₃_ne_v₄ : v₃ ≠ v₄
  src_e₁ : G.src e₁ = v₁
  tgt_e₁ : G.tgt e₁ = v₂
  src_e₂ : G.src e₂ = v₂
  tgt_e₂ : G.tgt e₂ = v₃
  src_e₃ : G.src e₃ = v₃
  tgt_e₃ : G.tgt e₃ = v₄
  src_e₄ : G.src e₄ = v₄
  tgt_e₄ : G.tgt e₄ = v₁

/-- Explicit quadrilateral standing-wave eigenvector
`V = sin(k x) (1, (-1)^{n₁}, (-1)^{n₁+n₂}, (-1)^{n₁+n₂+n₃})^T` (Table 4 `\label{texact}`). -/
def quadrilateralState [DecidableEq BEdge] (e₁ e₂ e₃ e₄ : BEdge) (n₁ n₂ n₃ : ℤ) :
    HarmonicState BEdge where
  A e :=
    if e = e₁ then 1
    else if e = e₂ then (-1 : ℝ) ^ n₁
    else if e = e₃ then (-1 : ℝ) ^ (n₁ + n₂)
    else if e = e₄ then (-1 : ℝ) ^ (n₁ + n₂ + n₃)
    else 0
  B := 0

/-- **Table 4 (`\label{texact}`) Quadrilateral 1-2-3-4**: if `l₁/n₁ = l₂/n₂ = l₃/n₃ = l₄/n₄`
(`n₁ ≠ 0`) with `n₁ + n₂ + n₃ + n₄` even, then `quadrilateralState e₁ e₂ e₃ e₄ n₁ n₂ n₃` is an
exact localized harmonic eigenvector at `k = n₁ π / l₁` supported on `{e₁, e₂, e₃, e₄}`. -/
theorem quadrilateral_exists_localized_eigenvector [Finite BEdge] [DecidableEq BEdge]
    {e₁ e₂ e₃ e₄ : BEdge} {v₁ v₂ v₃ v₄ : V}
    (hQ : IsEmbeddedQuadrilateral G e₁ e₂ e₃ e₄ v₁ v₂ v₃ v₄)
    {n₁ n₂ n₃ n₄ : ℤ} (hn₁ : n₁ ≠ 0) (heven : Even (n₁ + n₂ + n₃ + n₄))
    (h12 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₂ / (n₂ : ℝ))
    (h13 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₃ / (n₃ : ℝ))
    (h14 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₄ / (n₄ : ℝ)) :
    let k := (n₁ : ℝ) * Real.pi / G.edgeLen e₁
    let X := quadrilateralState e₁ e₂ e₃ e₄ n₁ n₂ n₃
    IsHarmonicEigenvector G k X ∧ IsSupportedOn {e₁, e₂, e₃, e₄} X := by
  let _ := Fintype.ofFinite BEdge
  let _ : DecidableEq V := Classical.decEq V
  intro k X
  have hl₁ : G.edgeLen e₁ ≠ 0 := G.edgeLen_ne_zero e₁
  have hkl₁ : k * G.edgeLen e₁ = (n₁ : ℝ) * Real.pi := by dsimp only [k]; field_simp
  have hkl₂ : k * G.edgeLen e₂ = (n₂ : ℝ) * Real.pi := wavenumber_mul_len_eq hl₁ hn₁ h12
  have hkl₃ : k * G.edgeLen e₃ = (n₃ : ℝ) * Real.pi := wavenumber_mul_len_eq hl₁ hn₁ h13
  have hkl₄ : k * G.edgeLen e₄ = (n₄ : ℝ) * Real.pi := wavenumber_mul_len_eq hl₁ hn₁ h14
  have hsupp : IsSupportedOn {e₁, e₂, e₃, e₄} X := by
    refine ⟨fun hX ↦ ?_, fun e he ↦ ?_⟩
    · have : X.A e₁ = 0 := congrFun (congrArg HarmonicState.A hX) e₁
      simp [X, quadrilateralState] at this
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
      exact ⟨by simp [X, quadrilateralState, he.1, he.2.1, he.2.2.1, he.2.2.2], rfl⟩
  have hcont : IsContinuousWith G k X (fun _ ↦ 0) := by
    refine isContinuousWith_zero_of_supported G (S := {e₁, e₂, e₃, e₄}) hsupp.2
      (fun e _ ↦ by simp [edgeWave, X, quadrilateralState]) (fun e he ↦ ?_)
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl
    · simp [edgeWave, X, quadrilateralState, hkl₁, Real.sin_int_mul_pi]
    · simp [edgeWave, X, quadrilateralState, hkl₂, Real.sin_int_mul_pi]
    · simp [edgeWave, X, quadrilateralState, hkl₃, Real.sin_int_mul_pi]
    · simp [edgeWave, X, quadrilateralState, hkl₄, Real.sin_int_mul_pi]
  have hkirch : SatisfiesKirchhoff G k X := by
    intro v
    rw [SatisfiesKirchhoffAt, outgoingFluxAt_eq_sum]
    have hsrc : ∀ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
        edgeWaveDeriv k X e 0 =
          if e = e₁ then k
          else if e = e₂ then k * (-1 : ℝ) ^ n₁
          else if e = e₃ then k * (-1 : ℝ) ^ (n₁ + n₂)
          else if e = e₄ then k * (-1 : ℝ) ^ (n₁ + n₂ + n₃) else 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp [X, quadrilateralState]
      · by_cases h2 : e = e₂
        · subst h2; simp [h1, X, quadrilateralState]
        · by_cases h3 : e = e₃
          · subst h3; simp [h1, h2, X, quadrilateralState]
          · by_cases h4 : e = e₄
            · subst h4; simp [h1, h2, h3, X, quadrilateralState]
            · have h0 := hsupp.2 e (by simp [h1, h2, h3, h4]); simp [h1, h2, h3, h4, h0.1]
    have htgt : ∀ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
        edgeWaveDeriv k X e (G.edgeLen e) =
          if e = e₁ then k * (-1 : ℝ) ^ n₁
          else if e = e₂ then k * (-1 : ℝ) ^ (n₁ + n₂)
          else if e = e₃ then k * (-1 : ℝ) ^ (n₁ + n₂ + n₃)
          else if e = e₄ then k * (-1 : ℝ) ^ (n₁ + n₂ + n₃ + n₄) else 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp [edgeWaveDeriv, X, quadrilateralState, hkl₁, Real.cos_int_mul_pi]
      · by_cases h2 : e = e₂
        · subst h2
          simp only [h1, ↓reduceIte, edgeWaveDeriv, X, quadrilateralState,
            Pi.zero_apply, zero_mul, sub_zero, hkl₂, Real.cos_int_mul_pi]
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        · by_cases h3 : e = e₃
          · subst h3
            simp only [h1, h2, ↓reduceIte, edgeWaveDeriv, X, quadrilateralState,
              Pi.zero_apply, zero_mul, sub_zero, hkl₃, Real.cos_int_mul_pi]
            rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
          · by_cases h4 : e = e₄
            · subst h4
              simp only [h1, h2, h3, ↓reduceIte, edgeWaveDeriv, X, quadrilateralState,
                Pi.zero_apply, zero_mul, sub_zero, hkl₄, Real.cos_int_mul_pi]
              rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
            · have h0 := hsupp.2 e (by simp [h1, h2, h3, h4])
              simp [h1, h2, h3, h4, edgeWaveDeriv, h0.1, h0.2]
    rw [Finset.sum_congr rfl hsrc, Finset.sum_congr rfl htgt,
      sum_filter_ite4 G.src v e₁ e₂ e₃ e₄ hQ.e₁_ne_e₂ hQ.e₁_ne_e₃ hQ.e₁_ne_e₄
        hQ.e₂_ne_e₃ hQ.e₂_ne_e₄ hQ.e₃_ne_e₄,
      sum_filter_ite4 G.tgt v e₁ e₂ e₃ e₄ hQ.e₁_ne_e₂ hQ.e₁_ne_e₃ hQ.e₁_ne_e₄
        hQ.e₂_ne_e₃ hQ.e₂_ne_e₄ hQ.e₃_ne_e₄,
      hQ.src_e₁, hQ.src_e₂, hQ.src_e₃, hQ.src_e₄, hQ.tgt_e₁, hQ.tgt_e₂, hQ.tgt_e₃, hQ.tgt_e₄]
    have hpow : (-1 : ℝ) ^ (n₁ + n₂ + n₃ + n₄) = 1 := heven.neg_one_zpow
    by_cases hv1 : v₁ = v <;> by_cases hv2 : v₂ = v <;>
      by_cases hv3 : v₃ = v <;> by_cases hv4 : v₄ = v
    all_goals
      first
      | exact absurd (hv1.trans hv2.symm) hQ.v₁_ne_v₂
      | exact absurd (hv1.trans hv3.symm) hQ.v₁_ne_v₃
      | exact absurd (hv1.trans hv4.symm) hQ.v₁_ne_v₄
      | exact absurd (hv2.trans hv3.symm) hQ.v₂_ne_v₃
      | exact absurd (hv2.trans hv4.symm) hQ.v₂_ne_v₄
      | exact absurd (hv3.trans hv4.symm) hQ.v₃_ne_v₄
      | simp [hv1, hv2, hv3, hv4, hpow]
  exact ⟨⟨hsupp.1, ⟨_, hcont⟩, hkirch⟩, hsupp⟩

/-- Configuration of Fig. 16 (`twoleaf`): two distinct edges `e₁, e₂` sharing attachment vertex
`v₀` and terminating at distinct degree-1 leaf vertices `v₁, v₂`. -/
structure IsTwoConnectedLeaves (e₁ e₂ : BEdge) (v₀ v₁ v₂ : V) : Prop where
  e₁_ne_e₂ : e₁ ≠ e₂
  v₀_ne_v₁ : v₀ ≠ v₁
  v₀_ne_v₂ : v₀ ≠ v₂
  v₁_ne_v₂ : v₁ ≠ v₂
  src_e₁ : G.src e₁ = v₀
  tgt_e₁ : G.tgt e₁ = v₁
  src_e₂ : G.src e₂ = v₀
  tgt_e₂ : G.tgt e₂ = v₂
  deg_one_v₁ : ∀ e : BEdge, G.src e ≠ v₁ ∧ (G.tgt e = v₁ → e = e₁)
  deg_one_v₂ : ∀ e : BEdge, G.src e ≠ v₂ ∧ (G.tgt e = v₂ → e = e₂)

/-- **Appendix A.1 Theorem (`twoleaf`) & Table 4**: if two connected leaves `e₁, e₂` satisfy
`(2 p + 1) l₁ - (2 q + 1) l₂ = 0` for integers `p, q`, then `pumpkin2State e₁ e₂` (`A₁ = 1,
A₂ = -1, B = 0`) is an exact localized harmonic eigenvector at wavenumber
`k = (2 q + 1) π / (2 l₁)` supported on `{e₁, e₂}`. -/
theorem two_leaves_exists_localized_eigenvector [Finite BEdge] [DecidableEq BEdge]
    {e₁ e₂ : BEdge} {v₀ v₁ v₂ : V} (hL : IsTwoConnectedLeaves G e₁ e₂ v₀ v₁ v₂)
    {p q : ℤ} (hpq : (2 * (p : ℝ) + 1) * G.edgeLen e₁ - (2 * (q : ℝ) + 1) * G.edgeLen e₂ = 0) :
    let k := (2 * (q : ℝ) + 1) * Real.pi / (2 * G.edgeLen e₁)
    let X := pumpkin2State e₁ e₂
    IsHarmonicEigenvector G k X ∧ IsSupportedOn {e₁, e₂} X := by
  let _ := Fintype.ofFinite BEdge
  let _ : DecidableEq V := Classical.decEq V
  intro k X
  have hl₁ : G.edgeLen e₁ ≠ 0 := G.edgeLen_ne_zero e₁
  have hkl₁ : k * G.edgeLen e₁ = (2 * (q : ℝ) + 1) * (Real.pi / 2) := by
    dsimp only [k]; field_simp
  have hkl₂ : k * G.edgeLen e₂ = (2 * (p : ℝ) + 1) * (Real.pi / 2) := by
    have heq : (2 * (q : ℝ) + 1) * G.edgeLen e₂ = (2 * (p : ℝ) + 1) * G.edgeLen e₁ := by linarith
    dsimp only [k]
    calc (2 * (q : ℝ) + 1) * Real.pi / (2 * G.edgeLen e₁) * G.edgeLen e₂
        = ((2 * (q : ℝ) + 1) * G.edgeLen e₂) * Real.pi / (2 * G.edgeLen e₁) := by ring
      _ = ((2 * (p : ℝ) + 1) * G.edgeLen e₁) * Real.pi / (2 * G.edgeLen e₁) := by rw [heq]
      _ = (2 * (p : ℝ) + 1) * (Real.pi / 2) := by field_simp
  have hsupp : IsSupportedOn {e₁, e₂} X := by
    refine ⟨fun hX ↦ ?_, fun e he ↦ ?_⟩
    · have : X.A e₁ = 0 := congrFun (congrArg HarmonicState.A hX) e₁
      simp [X, pumpkin2State] at this
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
      exact ⟨by simp [X, pumpkin2State, he.1, he.2], rfl⟩
  let Φ : V → ℝ := fun v ↦
    if v = v₁ then edgeWave k X e₁ (G.edgeLen e₁)
    else if v = v₂ then edgeWave k X e₂ (G.edgeLen e₂)
    else 0
  have hcont : IsContinuousWith G k X Φ := by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · have hne1 : G.src e ≠ v₁ := (hL.deg_one_v₁ e).1
      have hne2 : G.src e ≠ v₂ := (hL.deg_one_v₂ e).1
      simp [edgeWave, X, pumpkin2State, Φ, hne1, hne2]
    · by_cases h1 : e = e₁
      · subst h1; simp [Φ, hL.tgt_e₁]
      · by_cases h2 : e = e₂
        · subst h2; simp [Φ, hL.tgt_e₂, hL.v₁_ne_v₂.symm]
        · have hne1 : G.tgt e ≠ v₁ := fun ht ↦ h1 ((hL.deg_one_v₁ e).2 ht)
          have hne2 : G.tgt e ≠ v₂ := fun ht ↦ h2 ((hL.deg_one_v₂ e).2 ht)
          have h0 := hsupp.2 e (by simp [h1, h2])
          simp [edgeWave, h0.1, h0.2, Φ, hne1, hne2]
  have hkirch : SatisfiesKirchhoff G k X := by
    intro v
    rw [SatisfiesKirchhoffAt, outgoingFluxAt_eq_sum]
    have hsrc : ∀ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
        edgeWaveDeriv k X e 0 = if e = e₁ then k else if e = e₂ then -k else 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp [X, pumpkin2State]
      · by_cases h2 : e = e₂
        · subst h2; simp [h1, X, pumpkin2State]
        · have h0 := hsupp.2 e (by simp [h1, h2]); simp [h1, h2, h0.1]
    have htgt : ∀ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
        edgeWaveDeriv k X e (G.edgeLen e) = 0 := by
      intro e _
      by_cases h1 : e = e₁
      · subst h1; simp [edgeWaveDeriv, X, pumpkin2State, hkl₁, cos_odd_mul_pi_div_two]
      · by_cases h2 : e = e₂
        · subst h2; simp [edgeWaveDeriv, X, pumpkin2State, hkl₂, cos_odd_mul_pi_div_two]
        · have h0 := hsupp.2 e (by simp [h1, h2]); simp [edgeWaveDeriv, h0.1, h0.2]
    rw [Finset.sum_congr rfl hsrc, Finset.sum_congr rfl htgt,
      sum_filter_ite2 G.src v e₁ e₂ hL.e₁_ne_e₂]
    simp only [Finset.sum_const_zero, sub_zero, hL.src_e₁, hL.src_e₂]
    by_cases hv0 : v₀ = v
    · simp [hv0]
    · simp [hv0]
  exact ⟨⟨hsupp.1, ⟨Φ, hcont⟩, hkirch⟩, hsupp⟩

/-- **Appendix A.1 ($L$ connected leaves, lines 1145–1165)**: for `L` distinct leaf edges
`e : Fin L → BEdge` sharing attachment vertex `v₀` and ending at distinct degree-1 vertices
`v : Fin L → V`, if `(2 q 0 + 1) l_j = (2 q j + 1) l_0` (`[NeZero L]`), then any zero-sum
coefficient vector `∑ j, a j = 0` gives a harmonic eigenmode at `k = (2 q 0 + 1) π / (2 l_0)`
supported on `Set.range e`. -/
theorem n_leaves_exists_localized_eigenmode [Finite BEdge] [DecidableEq BEdge]
    {L : ℕ} [NeZero L] {e : Fin L → BEdge} {v₀ : V} {v : Fin L → V}
    (he_inj : Function.Injective e) (hv_inj : Function.Injective v)
    (hsrc : ∀ j, G.src (e j) = v₀) (htgt : ∀ j, G.tgt (e j) = v j)
    (hdeg : ∀ j (e' : BEdge), G.src e' ≠ v j ∧ (G.tgt e' = v j → e' = e j))
    {q : Fin L → ℤ}
    (hq : ∀ j : Fin L, (2 * (q 0 : ℝ) + 1) * G.edgeLen (e j) =
      (2 * (q j : ℝ) + 1) * G.edgeLen (e 0))
    {a : Fin L → ℝ} (hsum : ∑ j : Fin L, a j = 0) :
    let k := (2 * (q 0 : ℝ) + 1) * Real.pi / (2 * G.edgeLen (e 0))
    let X : HarmonicState BEdge :=
      { A := fun e' ↦ ∑ j : Fin L, if e' = e j then a j else 0
        B := 0 }
    IsHarmonicEigenmode G k X ∧ ∀ e' ∉ Set.range e, X.A e' = 0 ∧ X.B e' = 0 := by
  let _ := Fintype.ofFinite BEdge
  let _ : DecidableEq V := Classical.decEq V
  intro k X
  have hl₀ : G.edgeLen (e 0) ≠ 0 := G.edgeLen_ne_zero (e 0)
  have hkl : ∀ j : Fin L, k * G.edgeLen (e j) = (2 * (q j : ℝ) + 1) * (Real.pi / 2) := by
    intro j
    dsimp only [k]
    calc (2 * (q 0 : ℝ) + 1) * Real.pi / (2 * G.edgeLen (e 0)) * G.edgeLen (e j)
        = ((2 * (q 0 : ℝ) + 1) * G.edgeLen (e j)) * Real.pi / (2 * G.edgeLen (e 0)) := by ring
      _ = ((2 * (q j : ℝ) + 1) * G.edgeLen (e 0)) * Real.pi / (2 * G.edgeLen (e 0)) := by
          rw [hq j]
      _ = (2 * (q j : ℝ) + 1) * (Real.pi / 2) := by field_simp
  have hA_ej : ∀ j : Fin L, X.A (e j) = a j := by
    intro j
    simp [X, he_inj.eq_iff]
  have hsupp0 : ∀ e' ∉ Set.range e, X.A e' = 0 ∧ X.B e' = 0 := by
    intro e' he'
    refine ⟨by
      dsimp only [X]
      exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun hj ↦ False.elim (he' ⟨j, hj.symm⟩), rfl⟩
  let Φ : V → ℝ := fun u ↦ ∑ j : Fin L, if u = v j then edgeWave k X (e j) (G.edgeLen (e j)) else 0
  have hΦ_vj : ∀ j : Fin L, Φ (v j) = edgeWave k X (e j) (G.edgeLen (e j)) := by
    intro j
    simp [Φ, hv_inj.eq_iff]
  have hcont : IsContinuousWith G k X Φ := by
    refine ⟨fun e' ↦ ?_, fun e' ↦ ?_⟩
    · have hnot : ∀ j : Fin L, G.src e' ≠ v j := fun j ↦ (hdeg j e').1
      simp [edgeWave, X, Φ, hnot]
    · by_cases hr : e' ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hr
        rw [htgt j, hΦ_vj j]
      · have hnot : ∀ j : Fin L, G.tgt e' ≠ v j := fun j ht ↦ hr ⟨j, ((hdeg j e').2 ht).symm⟩
        have h0 := hsupp0 e' hr
        simp [edgeWave, h0.1, h0.2, Φ, hnot]
  have hkirch : SatisfiesKirchhoff G k X := by
    intro u
    rw [SatisfiesKirchhoffAt, outgoingFluxAt_eq_sum]
    have hsrc_sum : (∑ e' ∈ Finset.univ.filter (fun e' ↦ G.src e' = u), edgeWaveDeriv k X e' 0) =
        if u = v₀ then k * ∑ j : Fin L, a j else 0 := by
      rw [Finset.sum_filter]
      have hterm : ∀ e' : BEdge,
          (if G.src e' = u then edgeWaveDeriv k X e' 0 else 0) =
            ∑ j : Fin L, if e' = e j then (if u = v₀ then k * a j else 0) else 0 := by
        intro e'
        by_cases hr : e' ∈ Set.range e
        · obtain ⟨j, rfl⟩ := hr
          simp only [edgeWaveDeriv_zero_coord, hA_ej j, hsrc j, he_inj.eq_iff]
          by_cases hu : v₀ = u <;> simp [hu, eq_comm]
        · have h0 := hsupp0 e' hr
          have hne : ∀ j : Fin L, e' ≠ e j := fun j hj ↦ hr ⟨j, hj.symm⟩
          simp [edgeWaveDeriv_zero_coord, h0.1, hne]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    have htgt_sum :
        (∑ e' ∈ Finset.univ.filter (fun e' ↦ G.tgt e' = u), edgeWaveDeriv k X e' (G.edgeLen e')) =
          0 := by
      refine Finset.sum_eq_zero fun e' _ ↦ ?_
      by_cases hr : e' ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hr
        simp [edgeWaveDeriv, X, hkl j, cos_odd_mul_pi_div_two]
      · have h0 := hsupp0 e' hr
        simp [edgeWaveDeriv, h0.1, h0.2]
    rw [hsrc_sum, htgt_sum, hsum, mul_zero, ite_self, sub_zero]
  exact ⟨⟨⟨Φ, hcont⟩, hkirch⟩, hsupp0⟩

end QuadrilateralAndLeaves

/-! ### 5. Connecting Localized Eigenvectors (Section 3.2, Theorem 3.4) -/

section ConnectingEigenvectors

universe u₁ u₂ v₁ v₂

variable {V₁ : Type u₁} {BEdge₁ : Type v₁} {V₂ : Type u₂} {BEdge₂ : Type v₂}

/-- Disjoint union of two harmonic amplitude vectors `X₁` on `G₁` and `X₂` on `G₂` on the
pointed wedge sum `G₁.pointedWedgeRayless G₂ v₁ v₂`. -/
def wedgeHarmonicState (X₁ : HarmonicState BEdge₁) (X₂ : HarmonicState BEdge₂) :
    HarmonicState (BEdge₁ ⊕ BEdge₂) where
  A := Sum.elim X₁.A X₂.A
  B := Sum.elim X₁.B X₂.B

@[simp, grind =] lemma wedgeHarmonicState_A_inl (X₁ : HarmonicState BEdge₁)
    (X₂ : HarmonicState BEdge₂) (e : BEdge₁) :
    (wedgeHarmonicState X₁ X₂).A (.inl e) = X₁.A e := rfl

@[simp, grind =] lemma wedgeHarmonicState_A_inr (X₁ : HarmonicState BEdge₁)
    (X₂ : HarmonicState BEdge₂) (e : BEdge₂) :
    (wedgeHarmonicState X₁ X₂).A (.inr e) = X₂.A e := rfl

@[simp, grind =] lemma wedgeHarmonicState_B_inl (X₁ : HarmonicState BEdge₁)
    (X₂ : HarmonicState BEdge₂) (e : BEdge₁) :
    (wedgeHarmonicState X₁ X₂).B (.inl e) = X₁.B e := rfl

@[simp, grind =] lemma wedgeHarmonicState_B_inr (X₁ : HarmonicState BEdge₁)
    (X₂ : HarmonicState BEdge₂) (e : BEdge₂) :
    (wedgeHarmonicState X₁ X₂).B (.inr e) = X₂.B e := rfl

/-- **Section 3.2 Connecting Theorem (Theorem 3.4, lines 772–789)**: if `X₁` on `G₁` and `X₂` on
`G₂` are
harmonic eigenmodes at the same wavenumber `k` (eigenvalue `-k^2`) whose vertex traces agree at
the joined vertices (`Φ₁ v₁ = Φ₂ v₂`, in particular when both vanish at all vertices), then
`wedgeHarmonicState X₁ X₂` is an exact harmonic eigenmode on `G₁.pointedWedgeRayless G₂ v₁ v₂`
for the same eigenvalue `-k^2`. -/
theorem pointedWedge_eigenmode [Finite BEdge₁] [Finite BEdge₂]
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂) {k : ℝ}
    {X₁ : HarmonicState BEdge₁} {X₂ : HarmonicState BEdge₂}
    {Φ₁ : V₁ → ℝ} {Φ₂ : V₂ → ℝ}
    (hΦ₁ : IsContinuousWith G₁ k X₁ Φ₁) (hK₁ : SatisfiesKirchhoff G₁ k X₁)
    (hΦ₂ : IsContinuousWith G₂ k X₂ Φ₂) (hK₂ : SatisfiesKirchhoff G₂ k X₂)
    (hjoin : Φ₁ v₁ = Φ₂ v₂) :
    IsHarmonicEigenmode (G₁.pointedWedgeRayless G₂ v₁ v₂) k (wedgeHarmonicState X₁ X₂) := by
  classical
  let _ := Fintype.ofFinite BEdge₁
  let _ := Fintype.ofFinite BEdge₂
  let W := G₁.pointedWedgeRayless G₂ v₁ v₂
  let X := wedgeHarmonicState X₁ X₂
  let Φ : MetricGraph.WedgeVertex V₁ V₂ v₂ → ℝ := Sum.elim Φ₁ (fun w ↦ Φ₂ w.1)
  have hΦ_inr : ∀ u : V₂, Φ (MetricGraph.wedgeVertexInr v₁ v₂ u) = Φ₂ u := by
    intro u
    by_cases hu : u = v₂
    · subst hu; simp [Φ, hjoin]
    · simp [Φ, hu]
  have hcont : IsContinuousWith W k X Φ := by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · rcases e with e₁ | e₂
      · simpa [W, X, Φ, edgeWave] using hΦ₁.1 e₁
      · rw [MetricGraph.pointedWedgeRayless_src_inr, hΦ_inr]
        simpa [W, X, edgeWave] using hΦ₂.1 e₂
    · rcases e with e₁ | e₂
      · simpa [W, X, Φ, edgeWave] using hΦ₁.2 e₁
      · rw [MetricGraph.pointedWedgeRayless_tgt_inr, hΦ_inr]
        simpa [W, X, edgeWave] using hΦ₂.2 e₂
  have hkirch : SatisfiesKirchhoff W k X := by
    intro z
    rw [SatisfiesKirchhoffAt, outgoingFluxAt_eq_sum, Finset.sum_filter, Finset.sum_filter,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    cases z with
    | inl u =>
      rcases eq_or_ne v₁ u with rfl | hu
      · have h1 := hK₁ v₁
        have h2 := hK₂ v₂
        rw [SatisfiesKirchhoffAt, outgoingFluxAt_eq_sum, Finset.sum_filter, Finset.sum_filter]
          at h1 h2
        have hsrc_inr :
            (∑ e : BEdge₂, if W.src (.inr e) = .inl v₁ then edgeWaveDeriv k X (.inr e) 0 else 0) =
            ∑ e : BEdge₂, if G₂.src e = v₂ then edgeWaveDeriv k X₂ e 0 else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hiff : W.src (.inr e) = .inl v₁ ↔ G₂.src e = v₂ := by
            rw [MetricGraph.pointedWedgeRayless_src_inr]
            change MetricGraph.wedgeVertexInr v₁ v₂ (G₂.src e) = MetricGraph.wedgeVertexInl v₁ ↔
              G₂.src e = v₂
            rw [eq_comm, MetricGraph.wedgeVertexInl_eq_wedgeVertexInr_iff]
            simp
          by_cases h : G₂.src e = v₂
          · simp [hiff.mpr h, h, X, edgeWaveDeriv]
          · simp [mt hiff.mp h, h]
        have htgt_inr :
            (∑ e : BEdge₂,
              if W.tgt (.inr e) = .inl v₁ then edgeWaveDeriv k X (.inr e) (W.edgeLen (.inr e))
              else 0) =
            ∑ e : BEdge₂, if G₂.tgt e = v₂ then edgeWaveDeriv k X₂ e (G₂.edgeLen e) else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hiff : W.tgt (.inr e) = .inl v₁ ↔ G₂.tgt e = v₂ := by
            rw [MetricGraph.pointedWedgeRayless_tgt_inr]
            change MetricGraph.wedgeVertexInr v₁ v₂ (G₂.tgt e) = MetricGraph.wedgeVertexInl v₁ ↔
              G₂.tgt e = v₂
            rw [eq_comm, MetricGraph.wedgeVertexInl_eq_wedgeVertexInr_iff]
            simp
          by_cases h : G₂.tgt e = v₂
          · simp [hiff.mpr h, h, W, X, edgeWaveDeriv]
          · simp [mt hiff.mp h, h]
        rw [hsrc_inr, htgt_inr]
        simp only [W, X, MetricGraph.pointedWedgeRayless_src_inl,
          MetricGraph.pointedWedgeRayless_tgt_inl, MetricGraph.pointedWedgeRayless_edgeLen_inl,
          Sum.inl.injEq, edgeWaveDeriv, wedgeHarmonicState_A_inl, wedgeHarmonicState_B_inl] at *
        linarith
      · have hu1 := hK₁ u
        rw [SatisfiesKirchhoffAt, outgoingFluxAt_eq_sum, Finset.sum_filter, Finset.sum_filter]
          at hu1
        have hsrc_inr :
            (∑ e : BEdge₂, if W.src (.inr e) = .inl u then edgeWaveDeriv k X (.inr e) 0 else 0) =
              0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun he ↦ ?_
          rw [MetricGraph.pointedWedgeRayless_src_inr] at he
          change MetricGraph.wedgeVertexInr v₁ v₂ (G₂.src e) =
            MetricGraph.wedgeVertexInl u at he
          rw [eq_comm, MetricGraph.wedgeVertexInl_eq_wedgeVertexInr_iff] at he
          exact False.elim (hu he.1.symm)
        have htgt_inr :
            (∑ e : BEdge₂,
              if W.tgt (.inr e) = .inl u then edgeWaveDeriv k X (.inr e) (W.edgeLen (.inr e))
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun he ↦ ?_
          rw [MetricGraph.pointedWedgeRayless_tgt_inr] at he
          change MetricGraph.wedgeVertexInr v₁ v₂ (G₂.tgt e) =
            MetricGraph.wedgeVertexInl u at he
          rw [eq_comm, MetricGraph.wedgeVertexInl_eq_wedgeVertexInr_iff] at he
          exact False.elim (hu he.1.symm)
        rw [hsrc_inr, htgt_inr]
        simp only [W, X, MetricGraph.pointedWedgeRayless_src_inl,
          MetricGraph.pointedWedgeRayless_tgt_inl, MetricGraph.pointedWedgeRayless_edgeLen_inl,
          Sum.inl.injEq, edgeWaveDeriv, wedgeHarmonicState_A_inl, wedgeHarmonicState_B_inl] at *
        linarith
    | inr w =>
      have hw2 := hK₂ w.1
      rw [SatisfiesKirchhoffAt, outgoingFluxAt_eq_sum, Finset.sum_filter, Finset.sum_filter] at hw2
      have hsrc_inl :
          (∑ e : BEdge₁, if W.src (.inl e) = .inr w then edgeWaveDeriv k X (.inl e) 0 else 0) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp [W] at h
      have htgt_inl :
          (∑ e : BEdge₁,
            if W.tgt (.inl e) = .inr w then edgeWaveDeriv k X (.inl e) (W.edgeLen (.inl e))
            else 0) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp [W] at h
      have hsrc_inr :
          (∑ e : BEdge₂, if W.src (.inr e) = .inr w then edgeWaveDeriv k X (.inr e) 0 else 0) =
          ∑ e : BEdge₂, if G₂.src e = w.1 then edgeWaveDeriv k X₂ e 0 else 0 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hiff : W.src (.inr e) = .inr w ↔ G₂.src e = w.1 := by
          simp only [W, MetricGraph.pointedWedgeRayless_src_inr,
            ← MetricGraph.wedgeVertexInr_of_ne v₁ w.2]
          exact (MetricGraph.wedgeVertexInr_injective v₁ v₂).eq_iff
        by_cases h : G₂.src e = w.1
        · simp [hiff.mpr h, h, X, edgeWaveDeriv]
        · simp [mt hiff.mp h, h]
      have htgt_inr :
          (∑ e : BEdge₂,
            if W.tgt (.inr e) = .inr w then edgeWaveDeriv k X (.inr e) (W.edgeLen (.inr e))
            else 0) =
          ∑ e : BEdge₂, if G₂.tgt e = w.1 then edgeWaveDeriv k X₂ e (G₂.edgeLen e) else 0 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hiff : W.tgt (.inr e) = .inr w ↔ G₂.tgt e = w.1 := by
          simp only [W, MetricGraph.pointedWedgeRayless_tgt_inr,
            ← MetricGraph.wedgeVertexInr_of_ne v₁ w.2]
          exact (MetricGraph.wedgeVertexInr_injective v₁ v₂).eq_iff
        by_cases h : G₂.tgt e = w.1
        · simp [hiff.mpr h, h, W, X, edgeWaveDeriv]
        · simp [mt hiff.mp h, h]
      rw [hsrc_inl, htgt_inl, hsrc_inr, htgt_inr]
      linarith
  exact ⟨⟨Φ, hcont⟩, hkirch⟩

/-- **Section 3.2 Connecting Corollary**: when `X₁` on `G₁` and `X₂` on `G₂` are localized
eigenvectors for the same eigenvalue `-k^2` vanishing at all vertices (`Φ₁ = 0`, `Φ₂ = 0`),
their union `wedgeHarmonicState X₁ X₂` is a localized harmonic eigenvector on
`G₁.pointedWedgeRayless G₂ v₁ v₂`. -/
theorem pointedWedge_localized_eigenvector [Finite BEdge₁] [Finite BEdge₂]
    (G₁ : MetricGraph V₁ BEdge₁ Empty) (G₂ : MetricGraph V₂ BEdge₂ Empty)
    (v₁ : V₁) (v₂ : V₂) {k : ℝ}
    {X₁ : HarmonicState BEdge₁} {X₂ : HarmonicState BEdge₂}
    (hΦ₁ : IsContinuousWith G₁ k X₁ (fun _ ↦ 0)) (hK₁ : SatisfiesKirchhoff G₁ k X₁)
    (hΦ₂ : IsContinuousWith G₂ k X₂ (fun _ ↦ 0)) (hK₂ : SatisfiesKirchhoff G₂ k X₂)
    (hloc₁ : IsLocalized X₁) :
    IsHarmonicEigenvector (G₁.pointedWedgeRayless G₂ v₁ v₂) k (wedgeHarmonicState X₁ X₂) ∧
      IsLocalized (wedgeHarmonicState X₁ X₂) := by
  obtain ⟨S₁, hS₁_ne, hX₁_ne, hS₁_supp⟩ := hloc₁
  have hne : wedgeHarmonicState X₁ X₂ ≠ 0 := by
    intro h0
    apply hX₁_ne
    ext e
    · exact congrFun (congrArg HarmonicState.A h0) (.inl e)
    · exact congrFun (congrArg HarmonicState.B h0) (.inl e)
  have heig :
      IsHarmonicEigenvector (G₁.pointedWedgeRayless G₂ v₁ v₂) k (wedgeHarmonicState X₁ X₂) :=
    ⟨hne, pointedWedge_eigenmode G₁ G₂ v₁ v₂ hΦ₁ hK₁ hΦ₂ hK₂ rfl⟩
  let S : Set (BEdge₁ ⊕ BEdge₂) := Sum.inl '' S₁ ∪ Set.range Sum.inr
  have hS_ne : S ≠ Set.univ := by
    intro hU
    apply hS₁_ne
    ext e₁
    simp only [mem_univ, iff_true]
    have hm : (.inl e₁ : BEdge₁ ⊕ BEdge₂) ∈ S := hU ▸ mem_univ _
    rcases hm with ⟨x, hx, hxeq⟩ | ⟨y, hy⟩
    · exact Sum.inl.inj hxeq ▸ hx
    · cases hy
  refine ⟨heig, S, hS_ne, hne, fun e he ↦ ?_⟩
  rcases e with e₁ | e₂
  · have he₁ : e₁ ∉ S₁ := fun h ↦ he (Or.inl ⟨e₁, h, rfl⟩)
    exact hS₁_supp e₁ he₁
  · exact False.elim (he (Or.inr ⟨e₂, rfl⟩))

end ConnectingEigenvectors

end

end Papers.arxiv_2203_09635
