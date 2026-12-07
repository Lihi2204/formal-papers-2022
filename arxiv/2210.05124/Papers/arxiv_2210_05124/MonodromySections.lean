module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Convex.Contractible
public import Papers.arxiv_2210_05124.Monodromy

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.OrderClosed


/-!
# Monodromy Global-Section Obstruction and Singularity Analysis

Formalization of Section 5 and Section 6.1 of Hickok (`arXiv:2210.05124v2`), proved under
standard Lean axioms.

## Main declarations
- Circle tracking: `monodromyCirclePath`,
  `monodromyBasePoint`, `monodromyCirclePath_track_ac`, `monodromyCirclePath_track_bd`,
  `monodromyCirclePath_endpoints_ne`.
- Section obstructions:
  `monodromyPullbackFiltration`, `no_nontrivialGlobalSection_of_isMonodromyFiltration`,
  `no_vineDecomposition_of_isMonodromyFiltration`,
  `no_multisetVineDecomposition_of_isMonodromyFiltration`, `prop_monodromy`,
  `monodromyS1Filtration`, `finrank_circle_model_eq_one`,
  `no_nontrivialGlobalSection_monodromyS1Filtration`,
  `no_vineDecomposition_monodromyS1Filtration`,
  `no_multisetVineDecomposition_monodromyS1Filtration`.
- Singularity & local triviality:
  `homologicalMultiplicity_monodromy_origin`,
  `homologicalMultiplicity_monodromy_le_one_of_ne_zero`,
  `localTrivialization_rightHalfPlane`, `localTrivialization_leftHalfPlane`,
  `localTrivialization_upperHalfPlane`, `localTrivialization_lowerHalfPlane`,
  `monodromyPuncturedFiltration`, `not_trivial_monodromyPuncturedFiltration`.

## Source correspondence
- `theory.tex` (`arXiv:2210.05124v2`), Sections 5 and 6.1.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2210_05124

open Set Topology
open scoped ContDiff Manifold

private lemma mem_pd_monodromyOf {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    {hf : IsMonodromyFiltration f} {p : ℝ × ℝ} {q : ℕ} {z : EReal × EReal} :
    z ∈ persistenceDiagramSet ((monodromyOfFiltration hf).finite_faces p)
      ((monodromyOfFiltration hf).isFaceMonotone p) q ↔
      z ∈ persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone p) q :=
  Iff.rfl

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  obtain ⟨k, hk⟩ := i; interval_cases k <;> [left; right] <;> rfl

/-! ### 1. Circle Parameterization and Three-Quadrant Path Tracking -/

section CirclePathTracking

/-- Unit circle loop starting at `(√2 / 2, √2 / 2)` in the first quadrant. -/
@[expose] noncomputable def monodromyCirclePath (u : ℝ) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * u + Real.pi / 4), Real.sin (2 * Real.pi * u + Real.pi / 4))

lemma monodromyCirclePath_def (u : ℝ) : monodromyCirclePath u =
    (Real.cos (2 * Real.pi * u + Real.pi / 4), Real.sin (2 * Real.pi * u + Real.pi / 4)) := rfl
@[simp] lemma monodromyCirclePath_fst (u : ℝ) :
    (monodromyCirclePath u).1 = Real.cos (2 * Real.pi * u + Real.pi / 4) := rfl
@[simp] lemma monodromyCirclePath_snd (u : ℝ) :
    (monodromyCirclePath u).2 = Real.sin (2 * Real.pi * u + Real.pi / 4) := rfl

theorem continuous_monodromyCirclePath : Continuous monodromyCirclePath :=
  (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).prodMk
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const))

/-- Initial basepoint `p₀ = (√2 / 2, √2 / 2)` on `monodromyCirclePath`. -/
@[expose] noncomputable def monodromyBasePoint : ℝ × ℝ := (Real.sqrt 2 / 2, Real.sqrt 2 / 2)

@[simp] theorem monodromyCirclePath_zero : monodromyCirclePath 0 = monodromyBasePoint := by
  simp [monodromyCirclePath, monodromyBasePoint, Real.cos_pi_div_four, Real.sin_pi_div_four]

@[simp] theorem monodromyCirclePath_one : monodromyCirclePath 1 = monodromyBasePoint := by
  have hc : 2 * Real.pi * (1 : ℝ) + Real.pi / 4 = Real.pi / 4 + 2 * Real.pi := by ring
  simp only [monodromyCirclePath, hc, Real.cos_add_two_pi, Real.sin_add_two_pi,
    Real.cos_pi_div_four, Real.sin_pi_div_four, monodromyBasePoint]

@[simp] theorem monodromyCirclePath_three_eighths : monodromyCirclePath (3 / 8) = (-1, 0) := by
  have hc : 2 * Real.pi * (3 / 8 : ℝ) + Real.pi / 4 = Real.pi := by ring
  simp [monodromyCirclePath, hc, Real.cos_pi, Real.sin_pi]

@[simp] theorem monodromyCirclePath_five_eighths : monodromyCirclePath (5 / 8) = (0, -1) := by
  have hc : 2 * Real.pi * (5 / 8 : ℝ) + Real.pi / 4 = -(Real.pi / 2) + 2 * Real.pi := by ring
  simp [monodromyCirclePath, hc, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg,
    Real.sin_neg]

theorem monodromyCirclePath_sq_sum (u : ℝ) :
    (monodromyCirclePath u).1 ^ 2 + (monodromyCirclePath u).2 ^ 2 = 1 := by
  rw [monodromyCirclePath_fst, monodromyCirclePath_snd, Real.cos_sq_add_sin_sq]

theorem monodromyCirclePath_ne_zero (u : ℝ) : monodromyCirclePath u ≠ (0, 0) := fun h ↦ by
  have h1 := monodromyCirclePath_sq_sum u; rw [h] at h1; norm_num at h1

theorem monodromyCirclePath_snd_nonneg_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (3 / 8)) :
    0 ≤ (monodromyCirclePath u).2 :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hu.1])
    (by nlinarith [Real.pi_pos, hu.2])

theorem monodromyCirclePath_pos_or_neg_of_mem_Icc1 {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (3 / 8)) :
    0 < (monodromyCirclePath u).2 ∨ (monodromyCirclePath u).1 < 0 := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · right; simp
  · left; exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu.1])
      (by nlinarith [Real.pi_pos, hlt])

theorem monodromyCirclePath_nonpos_of_mem_Icc2 {u : ℝ} (hu : u ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)) :
    (monodromyCirclePath u).1 ≤ 0 ∧ (monodromyCirclePath u).2 ≤ 0 := by
  refine ⟨Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos, hu.1])
      (by nlinarith [Real.pi_pos, hu.2]), ?_⟩
  rw [monodromyCirclePath_snd, ← Real.sin_sub_two_pi (2 * Real.pi * u + Real.pi / 4)]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, hu.2])
    (by nlinarith [Real.pi_pos, hu.1])

theorem monodromyCirclePath_neg_of_mem_Icc2 {u : ℝ} (hu : u ∈ Set.Icc (3 / 8 : ℝ) (5 / 8)) :
    (monodromyCirclePath u).1 < 0 ∨ (monodromyCirclePath u).2 < 0 := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · right; simp
  · left; exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos, hu.1])
      (by nlinarith [Real.pi_pos, hlt])

theorem monodromyCirclePath_fst_nonneg_of_mem_Icc3 {u : ℝ} (hu : u ∈ Set.Icc (5 / 8 : ℝ) 1) :
    0 ≤ (monodromyCirclePath u).1 := by
  rw [monodromyCirclePath_fst, ← Real.cos_sub_two_pi (2 * Real.pi * u + Real.pi / 4)]
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos, hu.1])
    (by nlinarith [Real.pi_pos, hu.2])

theorem monodromyCirclePath_pos_or_neg_of_mem_Icc3 {u : ℝ} (hu : u ∈ Set.Icc (5 / 8 : ℝ) 1) :
    0 < (monodromyCirclePath u).1 ∨ (monodromyCirclePath u).2 < 0 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hlt
  · right; simp
  · left; rw [monodromyCirclePath_fst, ← Real.cos_sub_two_pi (2 * Real.pi * u + Real.pi / 4)]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos, hlt], by nlinarith [Real.pi_pos, hu.2]⟩

private lemma continuous_branch_of_connected {I : Type*} [TopologicalSpace I] [ConnectedSpace I]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {φ s₁ s₂ : I → Y}
    (hφ : Continuous φ) (hs₁ : Continuous s₁) (hs₂ : Continuous s₂)
    (hmem : ∀ t, φ t = s₁ t ∨ φ t = s₂ t) (hne : ∀ t, s₁ t ≠ s₂ t)
    {t₀ : I} (ht₀ : φ t₀ = s₁ t₀) (t : I) : φ t = s₁ t := by
  let S : Set I := {u | φ u = s₁ u}
  have hSc : Sᶜ = {u | φ u = s₂ u} :=
    Set.ext fun u ↦ ⟨fun h ↦ (hmem u).resolve_left h, fun h heq ↦ hne u (heq.symm.trans h)⟩
  have hSo : IsOpen S := by rw [← isClosed_compl_iff, hSc]; exact isClosed_eq hφ hs₂
  exact (Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨isClosed_eq hφ hs₁, hSo⟩ ⟨t₀, ht₀⟩)) t

/-- Evaluation of a pair of simplices `(σ, τ)` along `monodromyCirclePath u`. -/
noncomputable def circlePair (f : Finset (Fin 4) → (ℝ × ℝ) → ℝ)
    (σ τ : TauCeti.SetLike.Face monodromyComplex) (u : ℝ) : EReal × EReal :=
  ((f σ.1 (monodromyCirclePath u) : EReal), (f τ.1 (monodromyCirclePath u) : EReal))

private lemma continuous_evalPair_circle {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {a b : ℝ} (σ τ : TauCeti.SetLike.Face monodromyComplex) :
    Continuous fun u : Set.Icc a b ↦ circlePair f σ τ u.1 :=
  (continuous_coe_real_ereal.comp ((hf.continuous σ.1 σ.2).comp
    (continuous_monodromyCirclePath.comp continuous_subtype_val))).prodMk
    (continuous_coe_real_ereal.comp ((hf.continuous τ.1 τ.2).comp
      (continuous_monodromyCirclePath.comp continuous_subtype_val)))

private lemma offDiag_pair_nonneg_mem {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∨ 0 ≤ p.2) {z : EReal × EReal}
    (hz : z ∈ persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone p) 1)
    (hnot : z ∉ diagramDiagonal) :
    z = ((f monoA.1 p : EReal), (f monoC.1 p : EReal)) ∨
      z = ((f monoB.1 p : EReal), (f monoD.1 p : EReal)) := by
  rw [persistenceDiagramSet_monodromy_of_nonneg hf hp] at hz
  exact hz.elim (fun hd ↦ (hnot hd).elim)
    (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using id)

private lemma offDiag_pair_nonpos_mem {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : p.1 ≤ 0) (hy : p.2 ≤ 0) {z : EReal × EReal}
    (hz : z ∈ persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone p) 1)
    (hnot : z ∉ diagramDiagonal) :
    z = ((f monoA.1 p : EReal), (f monoD.1 p : EReal)) ∨
      z = ((f monoB.1 p : EReal), (f monoC.1 p : EReal)) := by
  rw [persistenceDiagramSet_monodromy_of_nonpos hf hx hy] at hz
  exact hz.elim (fun hd ↦ (hnot hd).elim)
    (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using id)

private lemma pair_ne_of_real_ne {a b c d : ℝ} (h : a ≠ b ∨ c ≠ d) :
    ((a : EReal), (c : EReal)) ≠ ((b : EReal), (d : EReal)) := fun heq ↦ by
  rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩; rw [EReal.coe_eq_coe_iff] at h1 h2
  exact h.elim (· h1) (· h2)

private lemma offDiag_ac_ne_bd_of_pos_or_neg {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hp : 0 < p.2 ∨ p.1 < 0) :
    ((f monoA.1 p : EReal), (f monoC.1 p : EReal)) ≠
      ((f monoB.1 p : EReal), (f monoD.1 p : EReal)) :=
  pair_ne_of_real_ne <| hp.elim (fun hy ↦ Or.inl (ne_of_gt (hf.b_lt_a_of_pos hy)))
    (fun hx ↦ Or.inr (ne_of_lt (hf.c_lt_d_of_neg hx)))

private lemma offDiag_ac_ne_bd_of_pos_or_neg' {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hp : 0 < p.1 ∨ p.2 < 0) :
    ((f monoA.1 p : EReal), (f monoC.1 p : EReal)) ≠
      ((f monoB.1 p : EReal), (f monoD.1 p : EReal)) :=
  pair_ne_of_real_ne <| hp.elim (fun hx ↦ Or.inr (ne_of_gt (hf.d_lt_c_of_pos hx)))
    (fun hy ↦ Or.inl (ne_of_lt (hf.a_lt_b_of_neg hy)))

private lemma offDiag_ad_ne_bc_of_neg {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hp : p.1 < 0 ∨ p.2 < 0) :
    ((f monoA.1 p : EReal), (f monoD.1 p : EReal)) ≠
      ((f monoB.1 p : EReal), (f monoC.1 p : EReal)) :=
  pair_ne_of_real_ne <| hp.elim (fun hx ↦ Or.inr (ne_of_gt (hf.c_lt_d_of_neg hx)))
    (fun hy ↦ Or.inl (ne_of_lt (hf.a_lt_b_of_neg hy)))

private lemma gamma_sub_eq_of_Icc {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    {hf : IsMonodromyFiltration f}
    {γ : Set.Icc (0 : ℝ) 1 → TotalSpace (monodromyOfFiltration hf) 1}
    (hγ_cont : Continuous γ) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (σ₁ τ₁ σ₂ τ₂ : TauCeti.SetLike.Face monodromyComplex)
    (hmem : ∀ u ∈ Set.Icc a b, ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f σ₁ τ₁ u ∨ (γ ⟨u, hu⟩).1.2 = circlePair f σ₂ τ₂ u)
    (hne : ∀ u ∈ Set.Icc a b, circlePair f σ₁ τ₁ u ≠ circlePair f σ₂ τ₂ u)
    (u₀ : ℝ) (hu₀ : u₀ ∈ Set.Icc a b)
    (hstart : (γ ⟨u₀, ha.trans hu₀.1, hu₀.2.trans hb⟩).1.2 = circlePair f σ₁ τ₁ u₀) :
    ∀ u ∈ Set.Icc a b, ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f σ₁ τ₁ u := fun u hu _ ↦ by
  let _ : ConnectedSpace (Set.Icc a b) :=
    Subtype.connectedSpace ⟨⟨a, left_mem_Icc.mpr hab⟩, isPreconnected_Icc⟩
  have hφ : Continuous fun t : Set.Icc a b ↦
      (γ ⟨t.1, ha.trans t.2.1, t.2.2.trans hb⟩).1.2 :=
    continuous_snd.comp
      (continuous_subtype_val.comp (hγ_cont.comp (continuous_subtype_val.subtype_mk _)))
  exact continuous_branch_of_connected hφ (continuous_evalPair_circle hf σ₁ τ₁)
    (continuous_evalPair_circle hf σ₂ τ₂)
    (fun t ↦ hmem t.1 t.2 ⟨ha.trans t.2.1, t.2.2.trans hb⟩) (fun t ↦ hne t.1 t.2)
    (t₀ := ⟨u₀, hu₀⟩) hstart ⟨u, hu⟩

private lemma gamma_circle_mem {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} {hf : IsMonodromyFiltration f}
    {γ : Set.Icc (0 : ℝ) 1 → TotalSpace (monodromyOfFiltration hf) 1}
    (hγ_proj : ∀ u, (γ u).1.1 = monodromyCirclePath u.1) (u : Set.Icc (0 : ℝ) 1) :
    (γ u).1.2 ∈ persistenceDiagramSet finite_faces_monodromyComplex
      (hf.faceMonotone (monodromyCirclePath u.1)) 1 := by
  have h2 := mem_pd_monodromyOf.mp (γ u).2; rwa [hγ_proj u] at h2

private lemma track_circle_three_segments {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    {hf : IsMonodromyFiltration f}
    {γ : Set.Icc (0 : ℝ) 1 → TotalSpace (monodromyOfFiltration hf) 1} (hγ_cont : Continuous γ)
    (a₁ d₁ a₂ d₂ b₁ e₁ b₂ e₂ c₁ f₁ c₂ f₂ : TauCeti.SetLike.Face monodromyComplex)
    (h0 : (γ ⟨0, by norm_num, by norm_num⟩).1.2 =
      ((f a₁.1 monodromyBasePoint : EReal), (f d₁.1 monodromyBasePoint : EReal)))
    (hm1 : ∀ u ∈ Set.Icc (0 : ℝ) (3 / 8), ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f a₁ d₁ u ∨ (γ ⟨u, hu⟩).1.2 = circlePair f a₂ d₂ u)
    (hn1 : ∀ u ∈ Set.Icc (0 : ℝ) (3 / 8), circlePair f a₁ d₁ u ≠ circlePair f a₂ d₂ u)
    (hj1 : f a₁.1 (monodromyCirclePath (3 / 8)) = f b₁.1 (monodromyCirclePath (3 / 8)) ∧ d₁ = e₁)
    (hm2 : ∀ u ∈ Set.Icc (3 / 8 : ℝ) (5 / 8), ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f b₁ e₁ u ∨ (γ ⟨u, hu⟩).1.2 = circlePair f b₂ e₂ u)
    (hn2 : ∀ u ∈ Set.Icc (3 / 8 : ℝ) (5 / 8), circlePair f b₁ e₁ u ≠ circlePair f b₂ e₂ u)
    (hj2 : b₁ = c₁ ∧ f e₁.1 (monodromyCirclePath (5 / 8)) = f f₁.1 (monodromyCirclePath (5 / 8)))
    (hm3 : ∀ u ∈ Set.Icc (5 / 8 : ℝ) 1, ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f c₁ f₁ u ∨ (γ ⟨u, hu⟩).1.2 = circlePair f c₂ f₂ u)
    (hn3 : ∀ u ∈ Set.Icc (5 / 8 : ℝ) 1, circlePair f c₁ f₁ u ≠ circlePair f c₂ f₂ u) :
    (∀ u ∈ Set.Icc (0 : ℝ) (3 / 8), ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f a₁ d₁ u) ∧
    (∀ u ∈ Set.Icc (3 / 8 : ℝ) (5 / 8), ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f b₁ e₁ u) ∧
    (∀ u ∈ Set.Icc (5 / 8 : ℝ) 1, ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f c₁ f₁ u) ∧
    (γ ⟨1, by norm_num, by norm_num⟩).1.2 =
      ((f c₁.1 monodromyBasePoint : EReal), (f f₁.1 monodromyBasePoint : EReal)) := by
  have seg1 := gamma_sub_eq_of_Icc hγ_cont (by norm_num) le_rfl (by norm_num) a₁ d₁ a₂ d₂ hm1 hn1
    0 ⟨le_rfl, by norm_num⟩ (by simpa only [circlePair, monodromyCirclePath_zero] using h0)
  have h38 := seg1 (3 / 8) ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩
  simp only [circlePair] at h38; rw [hj1.1, hj1.2] at h38
  have seg2 := gamma_sub_eq_of_Icc hγ_cont (by norm_num) (by norm_num) (by norm_num)
    b₁ e₁ b₂ e₂ hm2 hn2 (3 / 8) ⟨le_rfl, by norm_num⟩ h38
  have h58 := seg2 (5 / 8) ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩
  simp only [circlePair] at h58; rw [hj2.1, hj2.2] at h58
  have seg3 := gamma_sub_eq_of_Icc hγ_cont (by norm_num) (by norm_num) le_rfl
    c₁ f₁ c₂ f₂ hm3 hn3 (5 / 8) ⟨le_rfl, by norm_num⟩ h58
  have h1 := seg3 1 ⟨by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl⟩
  simp only [circlePair, monodromyCirclePath_one] at h1
  exact ⟨seg1, seg2, seg3, h1⟩

private lemma seg_pair_ne {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f)
    {γ : Set.Icc (0 : ℝ) 1 → TotalSpace (monodromyOfFiltration hf) 1}
    (hγ_proj : ∀ u, (γ u).1.1 = monodromyCirclePath u.1)
    (hγ_off : ∀ u, (γ u).1.2 ∉ diagramDiagonal) :
    (∀ u ∈ Set.Icc (0 : ℝ) (3 / 8), ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f monoA monoC u ∨
        (γ ⟨u, hu⟩).1.2 = circlePair f monoB monoD u) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (3 / 8), circlePair f monoA monoC u ≠ circlePair f monoB monoD u) ∧
    (∀ u ∈ Set.Icc (3 / 8 : ℝ) (5 / 8), ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f monoA monoD u ∨
        (γ ⟨u, hu⟩).1.2 = circlePair f monoB monoC u) ∧
    (∀ u ∈ Set.Icc (3 / 8 : ℝ) (5 / 8),
      circlePair f monoA monoD u ≠ circlePair f monoB monoC u) ∧
    (∀ u ∈ Set.Icc (5 / 8 : ℝ) 1, ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f monoA monoC u ∨
        (γ ⟨u, hu⟩).1.2 = circlePair f monoB monoD u) ∧
    (∀ u ∈ Set.Icc (5 / 8 : ℝ) 1, circlePair f monoA monoC u ≠ circlePair f monoB monoD u) :=
  ⟨fun _ ht hu ↦ offDiag_pair_nonneg_mem hf
      (Or.inr (monodromyCirclePath_snd_nonneg_of_mem_Icc ht)) (gamma_circle_mem hγ_proj ⟨_, hu⟩)
      (hγ_off _),
   fun _ ht ↦ offDiag_ac_ne_bd_of_pos_or_neg hf (monodromyCirclePath_pos_or_neg_of_mem_Icc1 ht),
   fun _ ht hu ↦ offDiag_pair_nonpos_mem hf (monodromyCirclePath_nonpos_of_mem_Icc2 ht).1
      (monodromyCirclePath_nonpos_of_mem_Icc2 ht).2 (gamma_circle_mem hγ_proj ⟨_, hu⟩) (hγ_off _),
   fun _ ht ↦ offDiag_ad_ne_bc_of_neg hf (monodromyCirclePath_neg_of_mem_Icc2 ht),
   fun _ ht hu ↦ offDiag_pair_nonneg_mem hf
      (Or.inl (monodromyCirclePath_fst_nonneg_of_mem_Icc3 ht)) (gamma_circle_mem hγ_proj ⟨_, hu⟩)
      (hγ_off _),
   fun _ ht ↦ offDiag_ac_ne_bd_of_pos_or_neg' hf (monodromyCirclePath_pos_or_neg_of_mem_Icc3 ht)⟩

/-- Path tracking along `monodromyCirclePath` starting at `(f a p₀, f c p₀)` through
`[0, 3/8]`, `[3/8, 5/8]`, and `[5/8, 1]`, arriving at `(f b p₀, f d p₀)` at `u = 1`. -/
theorem monodromyCirclePath_track_ac {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f)
    {γ : Set.Icc (0 : ℝ) 1 → TotalSpace (monodromyOfFiltration hf) 1}
    (hγ_cont : Continuous γ) (hγ_proj : ∀ u, (γ u).1.1 = monodromyCirclePath u.1)
    (hγ_off : ∀ u, (γ u).1.2 ∉ diagramDiagonal)
    (h0 : (γ ⟨0, by norm_num, by norm_num⟩).1.2 =
      ((f monoA.1 monodromyBasePoint : EReal), (f monoC.1 monodromyBasePoint : EReal))) :
    (∀ u ∈ Set.Icc (0 : ℝ) (3 / 8), ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f monoA monoC u) ∧
    (∀ u ∈ Set.Icc (3 / 8 : ℝ) (5 / 8), ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f monoB monoC u) ∧
    (∀ u ∈ Set.Icc (5 / 8 : ℝ) 1, ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f monoB monoD u) ∧
    (γ ⟨1, by norm_num, by norm_num⟩).1.2 =
      ((f monoB.1 monodromyBasePoint : EReal), (f monoD.1 monodromyBasePoint : EReal)) := by
  obtain ⟨m1, n1, m2, n2, m3, n3⟩ := seg_pair_ne hf hγ_proj hγ_off
  exact track_circle_three_segments hγ_cont
    monoA monoC monoB monoD monoB monoC monoA monoD monoB monoD monoA monoC h0 m1 n1
    ⟨by rw [monodromyCirclePath_three_eighths]; exact hf.a_eq_b_of_snd_zero (-1), rfl⟩
    (fun u ht hu ↦ (m2 u ht hu).symm) (fun u ht ↦ (n2 u ht).symm)
    ⟨rfl, by rw [monodromyCirclePath_five_eighths]; exact hf.c_eq_d_of_fst_zero (-1)⟩
    (fun u ht hu ↦ (m3 u ht hu).symm) (fun u ht ↦ (n3 u ht).symm)

/-- Path tracking along `monodromyCirclePath` starting at `(f b p₀, f d p₀)` through
`[0, 3/8]`, `[3/8, 5/8]`, and `[5/8, 1]`, arriving at `(f a p₀, f c p₀)` at `u = 1`. -/
theorem monodromyCirclePath_track_bd {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f)
    {γ : Set.Icc (0 : ℝ) 1 → TotalSpace (monodromyOfFiltration hf) 1}
    (hγ_cont : Continuous γ) (hγ_proj : ∀ u, (γ u).1.1 = monodromyCirclePath u.1)
    (hγ_off : ∀ u, (γ u).1.2 ∉ diagramDiagonal)
    (h0 : (γ ⟨0, by norm_num, by norm_num⟩).1.2 =
      ((f monoB.1 monodromyBasePoint : EReal), (f monoD.1 monodromyBasePoint : EReal))) :
    (∀ u ∈ Set.Icc (0 : ℝ) (3 / 8), ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f monoB monoD u) ∧
    (∀ u ∈ Set.Icc (3 / 8 : ℝ) (5 / 8), ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f monoA monoD u) ∧
    (∀ u ∈ Set.Icc (5 / 8 : ℝ) 1, ∀ hu : u ∈ Set.Icc (0 : ℝ) 1,
      (γ ⟨u, hu⟩).1.2 = circlePair f monoA monoC u) ∧
    (γ ⟨1, by norm_num, by norm_num⟩).1.2 =
      ((f monoA.1 monodromyBasePoint : EReal), (f monoC.1 monodromyBasePoint : EReal)) := by
  obtain ⟨m1, n1, m2, n2, m3, n3⟩ := seg_pair_ne hf hγ_proj hγ_off
  exact track_circle_three_segments hγ_cont
    monoB monoD monoA monoC monoA monoD monoB monoC monoA monoC monoB monoD h0
    (fun u ht hu ↦ (m1 u ht hu).symm) (fun u ht ↦ (n1 u ht).symm)
    ⟨by rw [monodromyCirclePath_three_eighths]; exact (hf.a_eq_b_of_snd_zero (-1)).symm, rfl⟩ m2 n2
    ⟨rfl, by rw [monodromyCirclePath_five_eighths]; exact (hf.c_eq_d_of_fst_zero (-1)).symm⟩
    m3 n3

/-- Any continuous off-diagonal lift of `monodromyCirclePath` has distinct endpoints. -/
theorem monodromyCirclePath_endpoints_ne {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f)
    {γ : Set.Icc (0 : ℝ) 1 → TotalSpace (monodromyOfFiltration hf) 1}
    (hγ_cont : Continuous γ) (hγ_proj : ∀ u, (γ u).1.1 = monodromyCirclePath u.1)
    (hγ_off : ∀ u, (γ u).1.2 ∉ diagramDiagonal) :
    γ ⟨0, by norm_num, by norm_num⟩ ≠ γ ⟨1, by norm_num, by norm_num⟩ := by
  intro heq
  have hz0 := gamma_circle_mem hγ_proj ⟨0, by norm_num, by norm_num⟩
  rw [monodromyCirclePath_zero] at hz0
  have hbp_pos : 0 < monodromyBasePoint.2 := by dsimp [monodromyBasePoint]; positivity
  have hne_bp := offDiag_ac_ne_bd_of_pos_or_neg hf (Or.inl hbp_pos)
  have hval_eq : (γ ⟨0, by norm_num, by norm_num⟩).1.2 =
      (γ ⟨1, by norm_num, by norm_num⟩).1.2 := congrArg (fun x ↦ x.1.2) heq
  rcases offDiag_pair_nonneg_mem hf (Or.inr hbp_pos.le) hz0
      (hγ_off ⟨0, by norm_num, by norm_num⟩) with h0 | h0
  · exact hne_bp (h0.symm.trans (hval_eq.trans
      (monodromyCirclePath_track_ac hf hγ_cont hγ_proj hγ_off h0).2.2.2))
  · exact hne_bp.symm (h0.symm.trans (hval_eq.trans
      (monodromyCirclePath_track_bd hf hγ_cont hγ_proj hγ_off h0).2.2.2))

end CirclePathTracking

/-! ### 2. Global-Section Obstruction and S^1 Restriction -/

section GlobalObstruction

/-- Pullback of a monodromy filtration along a map `φ : X → ℝ × ℝ`. -/
@[expose] def monodromyPullbackFiltration {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {X : Type*} [TopologicalSpace X] (φ : X → ℝ × ℝ) :
    FiberedFiltration X (Fin 4) :=
  FiberedFiltration.ofConst monodromyComplex finite_faces_monodromyComplex
    (fun σ x ↦ f σ (φ x)) (fun x ↦ hf.faceMonotone (φ x))

@[simp] lemma monodromyPullbackFiltration_complex {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {X : Type*} [TopologicalSpace X] (φ : X → ℝ × ℝ) (x : X) :
    (monodromyPullbackFiltration hf φ).complex x = monodromyComplex := rfl

@[simp] lemma monodromyPullbackFiltration_val {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {X : Type*} [TopologicalSpace X] (φ : X → ℝ × ℝ)
    (x : X) (σ : Finset (Fin 4)) :
    (monodromyPullbackFiltration hf φ).val x σ = f σ (φ x) := rfl

private lemma mem_pd_pullback {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} {hf : IsMonodromyFiltration f}
    {X : Type*} [TopologicalSpace X] {φ : X → ℝ × ℝ} {x : X} {q : ℕ} {z : EReal × EReal} :
    z ∈ persistenceDiagramSet ((monodromyPullbackFiltration hf φ).finite_faces x)
      ((monodromyPullbackFiltration hf φ).isFaceMonotone x) q ↔
      z ∈ persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone (φ x)) q :=
  Iff.rfl

theorem isContinuous_monodromyPullbackFiltration {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {X : Type*} [TopologicalSpace X] {φ : X → ℝ × ℝ}
    (hφ : Continuous φ) : (monodromyPullbackFiltration hf φ).IsContinuous :=
  fun _ σ hσ ↦ (hf.continuous σ hσ).comp hφ

/-- The extended diagonal `Δ ⊆ EReal × EReal` is closed. -/
theorem isClosed_diagramDiagonal : IsClosed diagramDiagonal :=
  isClosed_eq continuous_fst continuous_snd

theorem offDiag_bounds_of_isMonodromyFiltration {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (p : ℝ × ℝ) {z : EReal × EReal}
    (hz : z ∈ persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone p) 1)
    (hnot : z ∉ diagramDiagonal) :
    z.1 ≤ (max (f monoA.1 p) (f monoB.1 p) : EReal) ∧
      (min (f monoC.1 p) (f monoD.1 p) : EReal) ≤ z.2 := by
  have hb : ∀ σ ∈ ({monoA, monoB} : Set (TauCeti.SetLike.Face monodromyComplex)),
      ∀ τ ∈ ({monoC, monoD} : Set (TauCeti.SetLike.Face monodromyComplex)),
        z = ((f σ.1 p : EReal), (f τ.1 p : EReal)) →
        z.1 ≤ (max (f monoA.1 p) (f monoB.1 p) : EReal) ∧
          (min (f monoC.1 p) (f monoD.1 p) : EReal) ≤ z.2 := by
    rintro σ (rfl | rfl) τ (rfl | rfl) rfl <;>
      exact ⟨EReal.coe_le_coe_iff.mpr (by first | exact le_max_left _ _ | exact le_max_right _ _),
        EReal.coe_le_coe_iff.mpr (by first | exact min_le_left _ _ | exact min_le_right _ _)⟩
  rcases le_total 0 p.1 with hx | hx
  · exact (offDiag_pair_nonneg_mem hf (Or.inl hx) hz hnot).elim
      (hb monoA (Or.inl rfl) monoC (Or.inl rfl)) (hb monoB (Or.inr rfl) monoD (Or.inr rfl))
  · rcases le_total 0 p.2 with hy | hy
    · exact (offDiag_pair_nonneg_mem hf (Or.inr hy) hz hnot).elim
        (hb monoA (Or.inl rfl) monoC (Or.inl rfl)) (hb monoB (Or.inr rfl) monoD (Or.inr rfl))
    · exact (offDiag_pair_nonpos_mem hf hx hy hz hnot).elim
        (hb monoA (Or.inl rfl) monoD (Or.inr rfl)) (hb monoB (Or.inr rfl) monoC (Or.inl rfl))

/-- On any connected base space mapped continuously to `ℝ × ℝ`, any nontrivial global section of
the pulled-back monodromy PD bundle remains off the diagonal everywhere. -/
theorem isNontrivialGlobalSection_forall_not_mem_diagramDiagonal
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f)
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {φ : X → ℝ × ℝ} (hφ : Continuous φ)
    {s : GlobalSection (monodromyPullbackFiltration hf φ) 1}
    (hs : IsNontrivialGlobalSection s) (x : X) : (s x).1.2 ∉ diagramDiagonal := by
  let L : X → EReal := fun y ↦ (max (f monoA.1 (φ y)) (f monoB.1 (φ y)) : EReal)
  let H : X → EReal := fun y ↦ (min (f monoC.1 (φ y)) (f monoD.1 (φ y)) : EReal)
  have hL_cont : Continuous L := continuous_coe_real_ereal.comp
    (((hf.continuous monoA.1 monoA.2).comp hφ).max ((hf.continuous monoB.1 monoB.2).comp hφ))
  have hH_cont : Continuous H := continuous_coe_real_ereal.comp
    (((hf.continuous monoC.1 monoC.2).comp hφ).min ((hf.continuous monoD.1 monoD.2).comp hφ))
  have hL_lt_H : ∀ y : X, L y < H y := fun y ↦ EReal.coe_lt_coe_iff.mpr <|
    max_lt (lt_min (hf.a_lt_c (φ y)) (hf.a_lt_d (φ y)))
      (lt_min (hf.b_lt_c (φ y)) (hf.b_lt_d (φ y)))
  let S : Set X := {y | (s y).1.2 ∉ diagramDiagonal}
  have hS_open : IsOpen S := by
    rw [← isClosed_compl_iff,
      show Sᶜ = (fun y ↦ (s y).1.2) ⁻¹' diagramDiagonal from by ext; simp [S]]
    exact isClosed_diagramDiagonal.preimage
      (continuous_snd.comp (continuous_subtype_val.comp s.continuous_toFun))
  have hS_eq : S = {y | (s y).1.2.1 ≤ L y ∧ H y ≤ (s y).1.2.2} := by
    ext y; change (s y).1.2 ∉ diagramDiagonal ↔ _
    refine ⟨fun hnot ↦ ?_, fun ⟨h1, h2⟩ hd ↦
      not_lt_of_ge (mem_diagramDiagonal_iff.mp hd ▸ h1) ((hL_lt_H y).trans_le h2)⟩
    have hy := mem_pd_pullback.mp (s y).2; rw [s.fst_val y] at hy
    exact offDiag_bounds_of_isMonodromyFiltration hf (φ y) hy hnot
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact (isClosed_le (continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp s.continuous_toFun))) hL_cont).inter
      (isClosed_le hH_cont (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp s.continuous_toFun))))
  exact (Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hs)) x

private lemma no_nontrivialGlobalSection_of_circleLift {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {φ : X → ℝ × ℝ} (hφ : Continuous φ) {ψ : ℝ → X} (hψ : Continuous ψ)
    (hcomp : ∀ u : ℝ, φ (ψ u) = monodromyCirclePath u) (hper : ψ 0 = ψ 1) :
    ¬ ∃ s : GlobalSection (monodromyPullbackFiltration hf φ) 1, IsNontrivialGlobalSection s := by
  rintro ⟨s, hs⟩
  have hoff := isNontrivialGlobalSection_forall_not_mem_diagramDiagonal hf hφ hs
  let γ : Set.Icc (0 : ℝ) 1 → TotalSpace (monodromyOfFiltration hf) 1 := fun u ↦
    ⟨(monodromyCirclePath u.1, (s (ψ u.1)).1.2), mem_pd_monodromyOf.mpr <| by
      have h2 := mem_pd_pullback.mp (s (ψ u.1)).2
      rw [s.fst_val (ψ u.1), hcomp u.1] at h2; exact h2⟩
  have hγ_cont : Continuous γ :=
    ((continuous_monodromyCirclePath.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp
        (s.continuous_toFun.comp (hψ.comp continuous_subtype_val))))).subtype_mk _
  apply monodromyCirclePath_endpoints_ne hf hγ_cont (fun _ ↦ rfl) (fun u ↦ hoff (ψ u.1))
  ext1; exact Prod.ext (monodromyCirclePath_zero.trans monodromyCirclePath_one.symm)
    (congrArg (fun x ↦ (s x).1.2) hper)

private lemma no_vineDecomposition_of_circleLift {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {φ : X → ℝ × ℝ} (hφ : Continuous φ) {ψ : ℝ → X} (hψ : Continuous ψ)
    (hcomp : ∀ u : ℝ, φ (ψ u) = monodromyCirclePath u) (hper : ψ 0 = ψ 1) :
    ¬ HasVineDecomposition (monodromyPullbackFiltration hf φ) 1 := fun hvine ↦
  no_nontrivialGlobalSection_of_circleLift hf hφ hψ hcomp hper <|
    exists_nontrivialGlobalSection_of_hasVineDecomposition hvine
      ⟨ψ 0, ((f monoA.1 monodromyBasePoint : EReal), (f monoC.1 monodromyBasePoint : EReal)),
        mem_pd_pullback.mpr <| by
          have hbp : φ (ψ 0) = monodromyBasePoint := (hcomp 0).trans monodromyCirclePath_zero
          have hbp_pos : 0 ≤ monodromyBasePoint.2 := by dsimp [monodromyBasePoint]; positivity
          rw [hbp, persistenceDiagramSet_monodromy_of_nonneg hf (Or.inr hbp_pos)]; simp,
        by rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]; exact ne_of_lt (hf.a_lt_c _)⟩

/-- Proposition 5.3: no monodromy filtration over `ℝ × ℝ` admits a
nontrivial global section in degree `1`. -/
theorem no_nontrivialGlobalSection_of_isMonodromyFiltration
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f) :
    ¬ ∃ s : GlobalSection (monodromyOfFiltration hf) 1, IsNontrivialGlobalSection s := by
  rintro ⟨s, p, hp⟩
  refine no_nontrivialGlobalSection_of_circleLift hf continuous_id continuous_monodromyCirclePath
    (fun _ ↦ rfl) (monodromyCirclePath_zero.trans monodromyCirclePath_one.symm)
    ⟨⟨fun q ↦ ⟨(s q).1, mem_pd_pullback.mpr (mem_pd_monodromyOf.mp (s q).2)⟩,
      (continuous_subtype_val.comp s.continuous_toFun).subtype_mk _, s.proj_apply⟩, p, hp⟩

/-- Corollary of Proposition 5.3: no monodromy filtration over `ℝ × ℝ`
admits a vine decomposition in degree `1`. -/
theorem no_vineDecomposition_of_isMonodromyFiltration
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f) :
    ¬ HasVineDecomposition (monodromyOfFiltration hf) 1 := fun hvine ↦
  no_nontrivialGlobalSection_of_isMonodromyFiltration hf <|
    exists_nontrivialGlobalSection_of_hasVineDecomposition hvine
      ⟨monodromyBasePoint,
        ((f monoA.1 monodromyBasePoint : EReal), (f monoC.1 monodromyBasePoint : EReal)),
        mem_pd_monodromyOf.mpr <| by
          have hbp_pos : 0 ≤ monodromyBasePoint.2 := by dsimp [monodromyBasePoint]; positivity
          rw [persistenceDiagramSet_monodromy_of_nonneg hf (Or.inr hbp_pos)]; simp,
        by rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]; exact ne_of_lt (hf.a_lt_c _)⟩

theorem no_nontrivialGlobalSection_monodromyFiberedFiltration {M : ℝ} (hM : 0 < M) :
    ¬ ∃ s : GlobalSection (monodromyFiberedFiltration M hM) 1, IsNontrivialGlobalSection s := by
  rw [monodromyFiberedFiltration_def]
  exact no_nontrivialGlobalSection_of_isMonodromyFiltration
    (isMonodromyFiltration_monodromyFiltration hM)

theorem no_vineDecomposition_monodromyFiberedFiltration {M : ℝ} (hM : 0 < M) :
    ¬ HasVineDecomposition (monodromyFiberedFiltration M hM) 1 := by
  rw [monodromyFiberedFiltration_def]
  exact no_vineDecomposition_of_isMonodromyFiltration
    (isMonodromyFiltration_monodromyFiltration hM)

/-- Multiset-level corollary of Proposition 5.3: no monodromy filtration over `ℝ × ℝ`
admits a multiset vine decomposition in degree `1`. -/
theorem no_multisetVineDecomposition_of_isMonodromyFiltration
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f) :
    ¬ HasMultisetVineDecomposition (monodromyOfFiltration hf) 1 := fun h ↦
  no_vineDecomposition_of_isMonodromyFiltration hf h.hasVineDecomposition

theorem no_multisetVineDecomposition_monodromyFiberedFiltration {M : ℝ} (hM : 0 < M) :
    ¬ HasMultisetVineDecomposition (monodromyFiberedFiltration M hM) 1 := fun h ↦
  no_vineDecomposition_monodromyFiberedFiltration hM h.hasVineDecomposition

/-- Explicit Proposition 5.3 witness: `monodromyFiberedFiltration 1 one_pos` is a continuous
fibered filtration in degree `1` with no nontrivial global section and no vine decomposition. -/
theorem prop_monodromy :
    ∃ (F : FiberedFiltration (ℝ × ℝ) (Fin 4)) (q : ℕ),
      F.IsContinuous ∧ (¬ ∃ s : GlobalSection F q, IsNontrivialGlobalSection s) ∧
        ¬ HasVineDecomposition F q := by
  refine ⟨monodromyFiberedFiltration 1 one_pos, 1, ?_,
    no_nontrivialGlobalSection_monodromyFiberedFiltration one_pos,
    no_vineDecomposition_monodromyFiberedFiltration one_pos⟩
  rw [monodromyFiberedFiltration_def]
  exact isContinuous_monodromyOfFiltration (isMonodromyFiltration_monodromyFiltration one_pos)

/-- Embedding of `Circle` into `ℝ × ℝ` via `(z.re, z.im)`. -/
@[expose] def circleToProd (z : Circle) : ℝ × ℝ := (z.1.re, z.1.im)
lemma circleToProd_apply (z : Circle) : circleToProd z = (z.1.re, z.1.im) := rfl
theorem continuous_circleToProd : Continuous circleToProd :=
  (Complex.continuous_re.comp continuous_subtype_val).prodMk
    (Complex.continuous_im.comp continuous_subtype_val)
@[simp] lemma circleToProd_exp (θ : ℝ) :
    circleToProd (Circle.exp θ) = (Real.cos θ, Real.sin θ) := by
  simp [circleToProd, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Restriction of a monodromy filtration to `S^1 ⊆ ℝ × ℝ`. -/
@[expose] noncomputable def monodromyS1Filtration {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : FiberedFiltration Circle (Fin 4) :=
  monodromyPullbackFiltration hf circleToProd

theorem isContinuous_monodromyS1Filtration {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : (monodromyS1Filtration hf).IsContinuous :=
  isContinuous_monodromyPullbackFiltration hf continuous_circleToProd

/-- Dimension witness for `Circle`: smooth `1`-manifold with `Module.finrank ℝ ℝ = 1`. -/
theorem finrank_circle_model_eq_one :
    IsManifold (𝓡 1) ω Circle ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 ∧ Module.finrank ℝ ℝ = 1 :=
  ⟨inferInstance, finrank_euclideanSpace_fin, Module.finrank_self ℝ⟩

private noncomputable def circlePathLift (u : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * u + Real.pi / 4)
private lemma continuous_circlePathLift : Continuous circlePathLift :=
  Circle.exp.continuous.comp ((continuous_const.mul continuous_id).add continuous_const)
private lemma circlePathLift_zero_eq_one : circlePathLift 0 = circlePathLift 1 := by
  simp only [circlePathLift, mul_zero, zero_add]
  rw [show 2 * Real.pi * (1 : ℝ) + Real.pi / 4 = Real.pi / 4 + 2 * Real.pi by ring,
    Circle.exp_add_two_pi]

/-- Remark: `monodromyS1Filtration hf` admits no nontrivial global section. -/
theorem no_nontrivialGlobalSection_monodromyS1Filtration
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f) :
    ¬ ∃ s : GlobalSection (monodromyS1Filtration hf) 1, IsNontrivialGlobalSection s :=
  no_nontrivialGlobalSection_of_circleLift hf continuous_circleToProd continuous_circlePathLift
    (fun u ↦ by simp only [circlePathLift, circleToProd_exp, monodromyCirclePath])
    circlePathLift_zero_eq_one

/-- Remark: `monodromyS1Filtration hf` admits no vine decomposition. -/
theorem no_vineDecomposition_monodromyS1Filtration
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f) :
    ¬ HasVineDecomposition (monodromyS1Filtration hf) 1 :=
  no_vineDecomposition_of_circleLift hf continuous_circleToProd continuous_circlePathLift
    (fun u ↦ by simp only [circlePathLift, circleToProd_exp, monodromyCirclePath])
    circlePathLift_zero_eq_one

/-- Remark: `monodromyS1Filtration hf` admits no multiset vine decomposition. -/
theorem no_multisetVineDecomposition_monodromyS1Filtration
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f) :
    ¬ HasMultisetVineDecomposition (monodromyS1Filtration hf) 1 := fun h ↦
  no_vineDecomposition_monodromyS1Filtration hf h.hasVineDecomposition

end GlobalObstruction

/-! ### 3. Origin Singularity, Half-Plane Trivializations, and Punctured-Plane Nontriviality -/

section SingularityAndLocalTriviality

private lemma count_monodromy_template {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (p : ℝ × ℝ) {e₁ e₂ : BirthDeathEntry monodromyComplex}
    (he : e₁ ≠ e₂)
    (ht : birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {e₁, e₂})
    (z : EReal × EReal) :
    (z ∉ diagramDiagonal →
      homologicalMultiplicity finite_faces_monodromyComplex (hf.faceMonotone p) 1 z =
        ({evalBirthDeathEntry (fun σ ↦ f σ p) e₁,
          evalBirthDeathEntry (fun σ ↦ f σ p) e₂} : Multiset (EReal × EReal)).count z) ∧
    homologicalMultiplicity finite_faces_monodromyComplex (hf.faceMonotone p) 1 z ≤
      ({evalBirthDeathEntry (fun σ ↦ f σ p) e₁,
        evalBirthDeathEntry (fun σ ↦ f σ p) e₂} : Multiset (EReal × EReal)).count z := by
  classical
  have hcnt :=
    count_offDiagPersistenceMultiset finite_faces_monodromyComplex (hf.faceMonotone p) 1 z
  have hfm := filter_map_evalBirthDeathEntry_eq_offDiagPersistenceMultiset
    finite_faces_monodromyComplex (hf.faceMonotone p)
    (isCompatibleSimplexIndexing_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1
  rw [ht, Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr he), Finset.singleton_val,
    Multiset.map_cons, Multiset.map_singleton] at hfm
  rw [← hcnt, ← hfm]
  refine ⟨fun hz ↦ ?_, Multiset.count_le_of_le z (Multiset.filter_le _ _)⟩
  rw [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]; rfl

private lemma pair_ne_self_monoA_monoB :
    ((monoA, some monoD) : BirthDeathEntry monodromyComplex) ≠ (monoB, some monoC) ∧
    ((monoA, some monoC) : BirthDeathEntry monodromyComplex) ≠ (monoB, some monoD) :=
  ⟨fun h ↦ monoA_ne_monoB (congrArg Prod.fst h), fun h ↦ monoA_ne_monoB (congrArg Prod.fst h)⟩

/-- At `(0, 0)`, `(f a (0, 0), f c (0, 0))` has homological multiplicity `2`. -/
theorem homologicalMultiplicity_monodromy_origin {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    homologicalMultiplicity finite_faces_monodromyComplex (hf.faceMonotone (0, 0)) 1
      ((f monoA.1 (0, 0) : EReal), (f monoC.1 (0, 0) : EReal)) = 2 := by
  have hnot : ((f monoA.1 (0, 0) : EReal), (f monoC.1 (0, 0) : EReal)) ∉ diagramDiagonal := by
    rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]; exact ne_of_lt (hf.a_lt_c (0, 0))
  have h := (count_monodromy_template hf (0, 0) pair_ne_self_monoA_monoB.1
    (birthDeathTemplate_monodromy_origin hf) _).1 hnot
  rw [evalBirthDeathEntry_some, evalBirthDeathEntry_some, ← hf.a_eq_b_of_snd_zero 0,
    ← hf.c_eq_d_of_fst_zero 0] at h
  simpa using h

/-- The origin `(0, 0)` lies in the intersection of the birth and death coincidence loci. -/
theorem singularity_coincidence_origin {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ((0 : ℝ), (0 : ℝ)) ∈ coincidenceLocus f monoA.1 monoB.1 ∩
      coincidenceLocus f monoC.1 monoD.1 := by
  simp only [Set.mem_inter_iff, mem_coincidenceLocus_iff]
  exact ⟨hf.a_eq_b_of_snd_zero 0, hf.c_eq_d_of_fst_zero 0⟩

private lemma ne_zero_cases {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    (0 < p.1 ∨ 0 < p.2) ∨ (p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ (p.1 < 0 ∨ p.2 < 0)) := by
  rcases lt_trichotomy p.1 0 with hx | hx | hx
  · rcases le_or_gt p.2 0 with hy | hy
    exacts [Or.inr ⟨hx.le, hy, Or.inl hx⟩, Or.inl (Or.inr hy)]
  · rcases lt_trichotomy p.2 0 with hy | hy | hy
    exacts [Or.inr ⟨hx.le, hy.le, Or.inr hy⟩, (hp (Prod.ext hx hy)).elim, Or.inl (Or.inr hy)]
  · exact Or.inl (Or.inl hx)

/-- Away from `(0, 0)`, the two off-diagonal points are distinct and off the diagonal. -/
theorem offDiag_distinct_of_ne_zero {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    ((0 < p.1 ∨ 0 < p.2) →
      ((f monoA.1 p : EReal), (f monoC.1 p : EReal)) ≠
        ((f monoB.1 p : EReal), (f monoD.1 p : EReal)) ∧
      ((f monoA.1 p : EReal), (f monoC.1 p : EReal)) ∉ diagramDiagonal ∧
      ((f monoB.1 p : EReal), (f monoD.1 p : EReal)) ∉ diagramDiagonal) ∧
    ((p.1 ≤ 0 ∧ p.2 ≤ 0) →
      ((f monoA.1 p : EReal), (f monoD.1 p : EReal)) ≠
        ((f monoB.1 p : EReal), (f monoC.1 p : EReal)) ∧
      ((f monoA.1 p : EReal), (f monoD.1 p : EReal)) ∉ diagramDiagonal ∧
      ((f monoB.1 p : EReal), (f monoC.1 p : EReal)) ∉ diagramDiagonal) := by
  refine ⟨fun hpos ↦ ⟨?_, ?_, ?_⟩, fun hnonpos ↦ ⟨?_, ?_, ?_⟩⟩
  · exact hpos.elim (fun hx ↦ offDiag_ac_ne_bd_of_pos_or_neg' hf (Or.inl hx))
      (fun hy ↦ offDiag_ac_ne_bd_of_pos_or_neg hf (Or.inl hy))
  · rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]; exact ne_of_lt (hf.a_lt_c p)
  · rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]; exact ne_of_lt (hf.b_lt_d p)
  · exact offDiag_ad_ne_bc_of_neg hf <| (lt_or_eq_of_le hnonpos.1).elim Or.inl fun hx ↦
      Or.inr <| (lt_or_eq_of_le hnonpos.2).elim id fun hy ↦ (hp (Prod.ext hx hy)).elim
  · rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]; exact ne_of_lt (hf.a_lt_d p)
  · rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]; exact ne_of_lt (hf.b_lt_c p)

private lemma birthDeathTemplate_of_nonneg_branch {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hpos : 0 < p.1 ∨ 0 < p.2) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoC), (monoB, some monoD)} := by
  rcases hpos with hx | hy
  · rcases lt_trichotomy p.2 0 with hy | hy | hy
    exacts [birthDeathTemplate_monodromy_q4 hf hx hy,
      birthDeathTemplate_monodromy_axis14 hf hx hy, birthDeathTemplate_monodromy_q1 hf hx hy]
  · rcases lt_trichotomy p.1 0 with hx | hx | hx
    exacts [birthDeathTemplate_monodromy_q2 hf hx hy,
      birthDeathTemplate_monodromy_axis12 hf hx hy, birthDeathTemplate_monodromy_q1 hf hx hy]

private lemma birthDeathTemplate_of_nonpos_branch {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hp : p ≠ (0, 0)) (hx : p.1 ≤ 0) (hy : p.2 ≤ 0) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoD), (monoB, some monoC)} := by
  rcases lt_or_eq_of_le hx with hx' | hx0
  · rcases lt_or_eq_of_le hy with hy' | hy0
    exacts [birthDeathTemplate_monodromy_q3 hf hx' hy',
      birthDeathTemplate_monodromy_axis23 hf hx' hy0]
  · rcases lt_or_eq_of_le hy with hy' | hy0
    exacts [birthDeathTemplate_monodromy_axis34 hf hx0 hy', (hp (Prod.ext hx0 hy0)).elim]

private lemma count_pair_le_one {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (z : α) :
    ({a, b} : Multiset α).count z ≤ 1 := by
  rw [show ({a, b} : Multiset α) = {a} + {b} from rfl, Multiset.count_add,
    Multiset.count_singleton, Multiset.count_singleton]
  rcases eq_or_ne z a with rfl | hza
  · simp [hab]
  · rcases eq_or_ne z b with rfl | hzb
    · simp [hab.symm]
    · simp [hza, hzb]

private lemma count_pair_eq_one {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ({a, b} : Multiset α).count a = 1 ∧ ({a, b} : Multiset α).count b = 1 := by
  rw [show ({a, b} : Multiset α) = {a} + {b} from rfl]; simp [hab, hab.symm]

/-- At every `p ≠ (0, 0)`, every extended-plane point has degree-1 multiplicity at most `1`. -/
theorem homologicalMultiplicity_monodromy_le_one_of_ne_zero
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f)
    {p : ℝ × ℝ} (hp : p ≠ (0, 0)) (z : EReal × EReal) :
    homologicalMultiplicity finite_faces_monodromyComplex (hf.faceMonotone p) 1 z ≤ 1 := by
  rcases ne_zero_cases hp with hpos | ⟨hx, hy, _⟩
  · have h := (count_monodromy_template hf p pair_ne_self_monoA_monoB.2
      (birthDeathTemplate_of_nonneg_branch hf hpos) z).2
    rw [evalBirthDeathEntry_some, evalBirthDeathEntry_some] at h
    exact h.trans (count_pair_le_one ((offDiag_distinct_of_ne_zero hf hp).1 hpos).1 z)
  · have h := (count_monodromy_template hf p pair_ne_self_monoA_monoB.1
      (birthDeathTemplate_of_nonpos_branch hf hp hx hy) z).2
    rw [evalBirthDeathEntry_some, evalBirthDeathEntry_some] at h
    exact h.trans (count_pair_le_one ((offDiag_distinct_of_ne_zero hf hp).2 ⟨hx, hy⟩).1 z)

/-- Exact multiplicity `1` at both off-diagonal points when `p ≠ (0, 0)`. -/
theorem homologicalMultiplicity_monodromy_eq_one_of_ne_zero
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f)
    {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    ((0 < p.1 ∨ 0 < p.2) →
      homologicalMultiplicity finite_faces_monodromyComplex (hf.faceMonotone p) 1
        ((f monoA.1 p : EReal), (f monoC.1 p : EReal)) = 1 ∧
      homologicalMultiplicity finite_faces_monodromyComplex (hf.faceMonotone p) 1
        ((f monoB.1 p : EReal), (f monoD.1 p : EReal)) = 1) ∧
    ((p.1 ≤ 0 ∧ p.2 ≤ 0) →
      homologicalMultiplicity finite_faces_monodromyComplex (hf.faceMonotone p) 1
        ((f monoA.1 p : EReal), (f monoD.1 p : EReal)) = 1 ∧
      homologicalMultiplicity finite_faces_monodromyComplex (hf.faceMonotone p) 1
        ((f monoB.1 p : EReal), (f monoC.1 p : EReal)) = 1) := by
  refine ⟨fun hpos ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
  · obtain ⟨hne, hna, hnb⟩ := (offDiag_distinct_of_ne_zero hf hp).1 hpos
    have ha := (count_monodromy_template hf p pair_ne_self_monoA_monoB.2
      (birthDeathTemplate_of_nonneg_branch hf hpos) _).1 hna
    have hb := (count_monodromy_template hf p pair_ne_self_monoA_monoB.2
      (birthDeathTemplate_of_nonneg_branch hf hpos) _).1 hnb
    rw [evalBirthDeathEntry_some, evalBirthDeathEntry_some] at ha hb
    exact ⟨ha.trans (count_pair_eq_one hne).1, hb.trans (count_pair_eq_one hne).2⟩
  · obtain ⟨hne, hna, hnb⟩ := (offDiag_distinct_of_ne_zero hf hp).2 ⟨hx, hy⟩
    have ha := (count_monodromy_template hf p pair_ne_self_monoA_monoB.1
      (birthDeathTemplate_of_nonpos_branch hf hp hx hy) _).1 hna
    have hb := (count_monodromy_template hf p pair_ne_self_monoA_monoB.1
      (birthDeathTemplate_of_nonpos_branch hf hp hx hy) _).1 hnb
    rw [evalBirthDeathEntry_some, evalBirthDeathEntry_some] at ha hb
    exact ⟨ha.trans (count_pair_eq_one hne).1, hb.trans (count_pair_eq_one hne).2⟩

/-- Right open half-plane `{p : ℝ × ℝ | 0 < p.1}`. -/
def rightHalfPlane : Set (ℝ × ℝ) := {p | 0 < p.1}
/-- Left open half-plane `{p : ℝ × ℝ | p.1 < 0}`. -/
def leftHalfPlane : Set (ℝ × ℝ) := {p | p.1 < 0}
/-- Upper open half-plane `{p : ℝ × ℝ | 0 < p.2}`. -/
def upperHalfPlane : Set (ℝ × ℝ) := {p | 0 < p.2}
/-- Lower open half-plane `{p : ℝ × ℝ | p.2 < 0}`. -/
def lowerHalfPlane : Set (ℝ × ℝ) := {p | p.2 < 0}

theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane := isOpen_lt continuous_const continuous_fst
theorem isOpen_leftHalfPlane : IsOpen leftHalfPlane := isOpen_lt continuous_fst continuous_const
theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane := isOpen_lt continuous_const continuous_snd
theorem isOpen_lowerHalfPlane : IsOpen lowerHalfPlane := isOpen_lt continuous_snd continuous_const

private lemma convex_linear_gt (g : (ℝ × ℝ) →ₗ[ℝ] ℝ) : Convex ℝ {p | 0 < g p} :=
  fun _ hx _ hy a b ha hb hab ↦ by
    dsimp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; rw [hab]; linarith
    · linarith [mul_pos ha' hx, mul_nonneg hb hy.le]

private lemma convex_linear_lt (g : (ℝ × ℝ) →ₗ[ℝ] ℝ) : Convex ℝ {p | g p < 0} := by
  simpa only [LinearMap.neg_apply, neg_pos] using convex_linear_gt (-g)

theorem convex_rightHalfPlane : Convex ℝ rightHalfPlane := convex_linear_gt (LinearMap.fst ℝ ℝ ℝ)
theorem convex_leftHalfPlane : Convex ℝ leftHalfPlane := convex_linear_lt (LinearMap.fst ℝ ℝ ℝ)
theorem convex_upperHalfPlane : Convex ℝ upperHalfPlane := convex_linear_gt (LinearMap.snd ℝ ℝ ℝ)
theorem convex_lowerHalfPlane : Convex ℝ lowerHalfPlane := convex_linear_lt (LinearMap.snd ℝ ℝ ℝ)

theorem contractibleSpace_rightHalfPlane : ContractibleSpace rightHalfPlane :=
  convex_rightHalfPlane.contractibleSpace ⟨(1, 0), by norm_num [rightHalfPlane]⟩
theorem contractibleSpace_leftHalfPlane : ContractibleSpace leftHalfPlane :=
  convex_leftHalfPlane.contractibleSpace ⟨(-1, 0), by norm_num [leftHalfPlane]⟩
theorem contractibleSpace_upperHalfPlane : ContractibleSpace upperHalfPlane :=
  convex_upperHalfPlane.contractibleSpace ⟨(0, 1), by norm_num [upperHalfPlane]⟩
theorem contractibleSpace_lowerHalfPlane : ContractibleSpace lowerHalfPlane :=
  convex_lowerHalfPlane.contractibleSpace ⟨(0, -1), by norm_num [lowerHalfPlane]⟩

theorem halfPlanes_cover_punctured :
    rightHalfPlane ∪ leftHalfPlane ∪ upperHalfPlane ∪ lowerHalfPlane =
      {p : ℝ × ℝ | p ≠ (0, 0)} := by
  ext p; simp only [Set.mem_union, Set.mem_ofPred_eq, rightHalfPlane, leftHalfPlane,
    upperHalfPlane, lowerHalfPlane, ne_eq, Prod.ext_iff, not_and]
  refine ⟨fun h h1 h2 ↦ by rcases h with (((h | h) | h) | h) <;> linarith, fun hp ↦ ?_⟩
  rcases lt_trichotomy p.1 0 with h1 | h1 | h1
  · exact Or.inl (Or.inl (Or.inr h1))
  · rcases lt_trichotomy p.2 0 with h2 | h2 | h2
    exacts [Or.inr h2, (hp h1 h2).elim, Or.inl (Or.inr h2)]
  · exact Or.inl (Or.inl (Or.inl h1))

/-- Model fiber `EReal ⊕ Fin 2` of the monodromy PD bundle over `ℝ × ℝ \ {(0, 0)}`. -/
abbrev MonodromyFiber : Type := EReal ⊕ Fin 2

/-- Extended diagonal `diagramDiagonal` is homeomorphic to `EReal`. -/
def diagramDiagonalHomeomorphEReal : diagramDiagonal ≃ₜ EReal where
  toFun z := z.1.1; invFun x := ⟨(x, x), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.2); right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_id).subtype_mk _

private noncomputable def localTrivializationOfSections {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {U : Set (ℝ × ℝ)}
    (s₀ s₁ : LocalSection (monodromyOfFiltration hf) 1 U)
    (hne : ∀ p : U, (s₀ p).1.2 ≠ (s₁ p).1.2)
    (hoff₀ : ∀ p : U, (s₀ p).1.2 ∉ diagramDiagonal)
    (hoff₁ : ∀ p : U, (s₁ p).1.2 ∉ diagramDiagonal)
    (hcov : ∀ p : U, persistenceDiagramSet finite_faces_monodromyComplex
        (hf.faceMonotone p.1) 1 = diagramDiagonal ∪ {(s₀ p).1.2, (s₁ p).1.2}) :
    {e : {pz : TotalSpace (monodromyOfFiltration hf) 1 // pz.1.1 ∈ U} ≃ₜ U × MonodromyFiber //
      ∀ w, (e w).1.1 = w.1.1.1} := by
  let _ : DecidablePred (· ∈ diagramDiagonal) := Classical.decPred _
  let _ : DecidableEq (EReal × EReal) := Classical.decEq _
  let E_U := {pz : TotalSpace (monodromyOfFiltration hf) 1 // pz.1.1 ∈ U}
  have hs_eq (s : LocalSection (monodromyOfFiltration hf) 1 U) (p : U) : (s p).1.1 = p.1 := by
    rw [← bundleProj_apply (monodromyOfFiltration hf) 1 (s p), s.proj_apply p]
  have hs_mem (s : LocalSection (monodromyOfFiltration hf) 1 U) (p : U) : (s p).1.1 ∈ U := by
    rw [hs_eq s p]; exact p.2
  let toFun : E_U → U × MonodromyFiber := fun w ↦
    let p : U := ⟨w.1.1.1, w.2⟩
    if w.1.1.2 ∈ diagramDiagonal then (p, Sum.inl w.1.1.2.1)
    else if w.1.1.2 = (s₀ p).1.2 then (p, Sum.inr 0) else (p, Sum.inr 1)
  let invFun : U × MonodromyFiber → E_U := fun q ↦ q.2.elim
    (fun x ↦ ⟨⟨(q.1.1, (x, x)), mem_pd_monodromyOf.mpr (Or.inl rfl)⟩, q.1.2⟩)
    (fun i ↦ if i = 0 then ⟨s₀ q.1, hs_mem s₀ q.1⟩ else ⟨s₁ q.1, hs_mem s₁ q.1⟩)
  have hmem : ∀ w : E_U, w.1.1.2 ∈ diagramDiagonal ∨
      w.1.1.2 = (s₀ ⟨w.1.1.1, w.2⟩).1.2 ∨ w.1.1.2 = (s₁ ⟨w.1.1.1, w.2⟩).1.2 := fun w ↦ by
    have hw := mem_pd_monodromyOf.mp w.1.2; rw [hcov ⟨w.1.1.1, w.2⟩] at hw
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hw; exact hw
  have hleft : Function.LeftInverse invFun toFun := fun w ↦ by
    rcases hmem w with hd | hs0 | hs1
    · dsimp only [toFun]; rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
      exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl hd)))
    · have hnd : w.1.1.2 ∉ diagramDiagonal := fun h ↦ hoff₀ _ (hs0 ▸ h)
      dsimp only [toFun]; rw [ite_eq_right_iff.mpr fun h ↦ (hnd h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hs0).elim]; dsimp only [invFun]
      simp only [Sum.elim_inr, ↓reduceIte]
      exact Subtype.ext (Subtype.ext (Prod.ext (hs_eq s₀ _) hs0.symm))
    · have hnd : w.1.1.2 ∉ diagramDiagonal := fun h ↦ hoff₁ _ (hs1 ▸ h)
      have hne0 : w.1.1.2 ≠ (s₀ ⟨w.1.1.1, w.2⟩).1.2 := fun h ↦ hne _ (h.symm.trans hs1)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      dsimp only [toFun]; rw [ite_eq_right_iff.mpr fun h ↦ (hnd h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim]; dsimp only [invFun]
      simp only [Sum.elim_inr, h10, ↓reduceIte]
      exact Subtype.ext (Subtype.ext (Prod.ext (hs_eq s₁ _) hs1.symm))
  have hright : Function.RightInverse invFun toFun := fun ⟨p, x⟩ ↦ by
    rcases x with r | i
    · dsimp only [invFun, toFun, Sum.elim_inl]
      rw [ite_eq_left_iff.mpr fun h ↦ (h (mem_diagramDiagonal_iff.mpr rfl)).elim]
    · rcases fin2_cases i with rfl | rfl
      · have hp : (⟨(s₀ p).1.1, hs_mem s₀ p⟩ : U) = p := Subtype.ext (hs_eq s₀ p)
        dsimp only [invFun, toFun]; simp only [Sum.elim_inr, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h ↦ (hoff₀ p h).elim, hp,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hp : (⟨(s₁ p).1.1, hs_mem s₁ p⟩ : U) = p := Subtype.ext (hs_eq s₁ p)
        dsimp only [invFun, toFun]; simp only [Sum.elim_inr, h10, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h ↦ (hoff₁ p h).elim, hp,
          ite_eq_right_iff.mpr fun h ↦ ((hne p).symm h).elim]
  have hcont_to : Continuous toFun := by
    let p_of : E_U → U := fun w ↦ ⟨w.1.1.1, w.2⟩
    have hp_c : Continuous p_of :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hz_c : Continuous (fun w : E_U ↦ w.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hAd := isClosed_diagramDiagonal.preimage hz_c
    have hA0 := isClosed_eq hz_c
      (continuous_snd.comp (continuous_subtype_val.comp (s₀.continuous_toFun.comp hp_c)))
    have hA1 := isClosed_eq hz_c
      (continuous_snd.comp (continuous_subtype_val.comp (s₁.continuous_toFun.comp hp_c)))
    rw [continuous_iff_continuousAt]; intro w
    rcases hmem w with hd | hs0 | hs1
    · refine ContinuousAt.congr_of_eventuallyEq
        ((hp_c.prodMk (continuous_inl.comp (continuous_fst.comp hz_c))).continuousAt) ?_
      filter_upwards [(hA0.union hA1).isOpen_compl.mem_nhds (by
        rintro (h | h)
        · have h' : w.1.1.2 = (s₀ (p_of w)).1.2 := h
          exact hoff₀ (p_of w) (h' ▸ hd)
        · have h' : w.1.1.2 = (s₁ (p_of w)).1.2 := h
          exact hoff₁ (p_of w) (h' ▸ hd))] with v hv
      have hvd : v.1.1.2 ∈ diagramDiagonal := (hmem v).elim id fun h ↦
        (h.elim (fun h0 ↦ hv (Or.inl h0)) (fun h1 ↦ hv (Or.inr h1))).elim
      dsimp only [toFun]; rw [ite_eq_left_iff.mpr fun h ↦ (h hvd).elim]; rfl
    · refine ContinuousAt.congr_of_eventuallyEq
        ((hp_c.prodMk (continuous_const (y := (Sum.inr (0 : Fin 2) :
          MonodromyFiber)))).continuousAt) ?_
      filter_upwards [(hAd.union hA1).isOpen_compl.mem_nhds (by
        rintro (h | h)
        · exact hoff₀ (p_of w) (hs0 ▸ h)
        · exact hne (p_of w) (hs0.symm.trans (h : w.1.1.2 = (s₁ (p_of w)).1.2)))] with v hv
      have hnd : v.1.1.2 ∉ diagramDiagonal := fun h ↦ hv (Or.inl h)
      have hv0 : v.1.1.2 = (s₀ (p_of v)).1.2 :=
        ((hmem v).resolve_left hnd).resolve_right fun h ↦ hv (Or.inr h)
      dsimp only [toFun]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnd h).elim, ite_eq_left_iff.mpr fun h ↦ (h hv0).elim]
    · refine ContinuousAt.congr_of_eventuallyEq
        ((hp_c.prodMk (continuous_const (y := (Sum.inr (1 : Fin 2) :
          MonodromyFiber)))).continuousAt) ?_
      filter_upwards [(hAd.union hA0).isOpen_compl.mem_nhds (by
        rintro (h | h)
        · exact hoff₁ (p_of w) (hs1 ▸ h)
        · exact hne (p_of w) ((h : w.1.1.2 = (s₀ (p_of w)).1.2).symm.trans hs1))] with v hv
      have hnd : v.1.1.2 ∉ diagramDiagonal := fun h ↦ hv (Or.inl h)
      have hne0 : v.1.1.2 ≠ (s₀ (p_of v)).1.2 := fun h ↦ hv (Or.inr h)
      dsimp only [toFun]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnd h).elim, ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim]
  have hcont_inv : Continuous invFun := by
    let eSum := Homeomorph.prodSumDistrib (X := U) (Y := EReal) (Z := Fin 2)
    have hclopen : IsClopen {q : U × Fin 2 | q.2 = 0} :=
      ⟨isClosed_eq continuous_snd continuous_const,
        (isOpen_discrete ({0} : Set (Fin 2))).preimage continuous_snd⟩
    have hcont_comp : Continuous (invFun ∘ eSum.symm) := continuous_sum_dom.mpr
      ⟨(((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_snd.prodMk continuous_snd)).subtype_mk _).subtype_mk _,
        Continuous.if (fun _ h ↦ (hclopen.frontier_eq ▸ h).elim)
          ((s₀.continuous_toFun.comp continuous_fst).subtype_mk _)
          ((s₁.continuous_toFun.comp continuous_fst).subtype_mk _)⟩
    simpa [Function.comp] using hcont_comp.comp eSum.continuous_toFun
  refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩, fun w ↦ ?_⟩
  change (toFun w).1.1 = w.1.1.1; dsimp only [toFun]; split_ifs <;> rfl

private lemma localTrivialization_of_coords {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (b₀ d₀ b₁ d₁ : U → ℝ)
    (hb₀ : Continuous b₀) (hd₀ : Continuous d₀) (hb₁ : Continuous b₁) (hd₁ : Continuous d₁)
    (hne : ∀ p : U, (b₀ p, d₀ p) ≠ (b₁ p, d₁ p))
    (hoff₀ : ∀ p : U, b₀ p ≠ d₀ p) (hoff₁ : ∀ p : U, b₁ p ≠ d₁ p)
    (hcov : ∀ p : U, persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone p.1) 1 =
      diagramDiagonal ∪ {((b₀ p : EReal), (d₀ p : EReal)), ((b₁ p : EReal), (d₁ p : EReal))}) :
    ∃ e : {pz : TotalSpace (monodromyOfFiltration hf) 1 // pz.1.1 ∈ U} ≃ₜ U × MonodromyFiber,
      ∀ w, (e w).1.1 = w.1.1.1 := by
  let mkS (b d : U → ℝ) (hb : Continuous b) (hd : Continuous d)
      (hm : ∀ p : U, ((b p : EReal), (d p : EReal)) ∈
        persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone p.1) 1) :
      LocalSection (monodromyOfFiltration hf) 1 U :=
    ⟨hU, fun p ↦ ⟨(p.1, ((b p : EReal), (d p : EReal))), mem_pd_monodromyOf.mpr (hm p)⟩,
      (continuous_subtype_val.prodMk ((continuous_coe_real_ereal.comp hb).prodMk
        (continuous_coe_real_ereal.comp hd))).subtype_mk _, fun _ ↦ rfl⟩
  let s₀ := mkS b₀ d₀ hb₀ hd₀ fun p ↦ by rw [hcov p]; simp
  let s₁ := mkS b₁ d₁ hb₁ hd₁ fun p ↦ by rw [hcov p]; simp
  obtain ⟨e, he⟩ := localTrivializationOfSections hf s₀ s₁
    (fun p h ↦ hne p (Prod.ext (EReal.coe_eq_coe_iff.mp (congrArg Prod.fst h))
      (EReal.coe_eq_coe_iff.mp (congrArg Prod.snd h))))
    (fun p h ↦ hoff₀ p (EReal.coe_eq_coe_iff.mp (mem_diagramDiagonal_iff.mp h)))
    (fun p h ↦ hoff₁ p (EReal.coe_eq_coe_iff.mp (mem_diagramDiagonal_iff.mp h))) hcov
  exact ⟨e, he⟩

private lemma localTrivialization_of_nonneg_halfPlane {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hpos : ∀ p : U, 0 < p.1.1 ∨ 0 < p.1.2) :
    ∃ e : {pz : TotalSpace (monodromyOfFiltration hf) 1 // pz.1.1 ∈ U} ≃ₜ U × MonodromyFiber,
      ∀ w, (e w).1.1 = w.1.1.1 := by
  have hp_ne (p : U) : p.1 ≠ (0, 0) := fun h ↦ by
    rcases hpos p with h1 | h2 <;> [rw [h] at h1; rw [h] at h2] <;> norm_num at *
  exact localTrivialization_of_coords hf hU
    (fun p ↦ f monoA.1 p.1) (fun p ↦ f monoC.1 p.1)
    (fun p ↦ f monoB.1 p.1) (fun p ↦ f monoD.1 p.1)
    ((hf.continuous monoA.1 monoA.2).comp continuous_subtype_val)
    ((hf.continuous monoC.1 monoC.2).comp continuous_subtype_val)
    ((hf.continuous monoB.1 monoB.2).comp continuous_subtype_val)
    ((hf.continuous monoD.1 monoD.2).comp continuous_subtype_val)
    (fun p h ↦ ((offDiag_distinct_of_ne_zero hf (hp_ne p)).1 (hpos p)).1
      (Prod.ext (congrArg ((↑) : ℝ → EReal) (congrArg Prod.fst h))
        (congrArg ((↑) : ℝ → EReal) (congrArg Prod.snd h))))
    (fun p ↦ ne_of_lt (hf.a_lt_c p.1)) (fun p ↦ ne_of_lt (hf.b_lt_d p.1))
    (fun p ↦ persistenceDiagramSet_monodromy_of_nonneg hf ((hpos p).imp le_of_lt le_of_lt))

private lemma continuous_if_coord {U : Set (ℝ × ℝ)} (c : U → ℝ) (hc : Continuous c)
    (g₁ g₂ : U → ℝ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq : ∀ p : U, c p = 0 → g₁ p = g₂ p) :
    Continuous fun p : U ↦ if 0 ≤ c p then g₁ p else g₂ p :=
  Continuous.if_le hg₁ hg₂ continuous_const hc fun p hp ↦ heq p hp.symm

/-- Local trivialization over the open contractible `rightHalfPlane`. -/
theorem localTrivialization_rightHalfPlane {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ∃ e : {pz : TotalSpace (monodromyOfFiltration hf) 1 // pz.1.1 ∈ rightHalfPlane} ≃ₜ
        rightHalfPlane × MonodromyFiber, ∀ w, (e w).1.1 = w.1.1.1 :=
  localTrivialization_of_nonneg_halfPlane hf isOpen_rightHalfPlane fun p ↦ Or.inl p.2

/-- Local trivialization over the open contractible `upperHalfPlane`. -/
theorem localTrivialization_upperHalfPlane {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ∃ e : {pz : TotalSpace (monodromyOfFiltration hf) 1 // pz.1.1 ∈ upperHalfPlane} ≃ₜ
        upperHalfPlane × MonodromyFiber, ∀ w, (e w).1.1 = w.1.1.1 :=
  localTrivialization_of_nonneg_halfPlane hf isOpen_upperHalfPlane fun p ↦ Or.inr p.2

/-- Local trivialization over the open contractible `leftHalfPlane`. -/
theorem localTrivialization_leftHalfPlane {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ∃ e : {pz : TotalSpace (monodromyOfFiltration hf) 1 // pz.1.1 ∈ leftHalfPlane} ≃ₜ
        leftHalfPlane × MonodromyFiber, ∀ w, (e w).1.1 = w.1.1.1 := by
  let b₀ : leftHalfPlane → ℝ := fun p ↦ if (0 : ℝ) ≤ p.1.2 then f monoA.1 p.1 else f monoB.1 p.1
  let b₁ : leftHalfPlane → ℝ := fun p ↦ if (0 : ℝ) ≤ p.1.2 then f monoB.1 p.1 else f monoA.1 p.1
  have hb₀ : Continuous b₀ := continuous_if_coord _ (continuous_snd.comp continuous_subtype_val) _ _
    ((hf.continuous monoA.1 monoA.2).comp continuous_subtype_val)
    ((hf.continuous monoB.1 monoB.2).comp continuous_subtype_val) fun p hp ↦ by
      rw [show p.1 = (p.1.1, 0) from Prod.ext rfl hp]; exact hf.a_eq_b_of_snd_zero p.1.1
  have hb₁ : Continuous b₁ := continuous_if_coord _ (continuous_snd.comp continuous_subtype_val) _ _
    ((hf.continuous monoB.1 monoB.2).comp continuous_subtype_val)
    ((hf.continuous monoA.1 monoA.2).comp continuous_subtype_val) fun p hp ↦ by
      rw [show p.1 = (p.1.1, 0) from Prod.ext rfl hp]; exact (hf.a_eq_b_of_snd_zero p.1.1).symm
  refine localTrivialization_of_coords hf isOpen_leftHalfPlane b₀ (fun p ↦ f monoC.1 p.1)
    b₁ (fun p ↦ f monoD.1 p.1) hb₀ ((hf.continuous monoC.1 monoC.2).comp continuous_subtype_val)
    hb₁ ((hf.continuous monoD.1 monoD.2).comp continuous_subtype_val)
    (fun p h ↦ ne_of_lt (hf.c_lt_d_of_neg p.2) (congrArg Prod.snd h))
    (fun p ↦ by dsimp only [b₀]; split_ifs <;> [exact ne_of_lt (hf.a_lt_c _);
      exact ne_of_lt (hf.b_lt_c _)])
    (fun p ↦ by dsimp only [b₁]; split_ifs <;> [exact ne_of_lt (hf.b_lt_d _);
      exact ne_of_lt (hf.a_lt_d _)]) fun p ↦ by
    dsimp only [b₀, b₁]; by_cases hy : (0 : ℝ) ≤ p.1.2
    · simp only [hy, ↓reduceIte]; exact persistenceDiagramSet_monodromy_of_nonneg hf (Or.inr hy)
    · simp only [hy, ↓reduceIte]
      rw [persistenceDiagramSet_monodromy_of_nonpos hf (le_of_lt p.2) (not_le.mp hy).le,
        Set.pair_comm]

/-- Local trivialization over the open contractible `lowerHalfPlane`. -/
theorem localTrivialization_lowerHalfPlane {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ∃ e : {pz : TotalSpace (monodromyOfFiltration hf) 1 // pz.1.1 ∈ lowerHalfPlane} ≃ₜ
        lowerHalfPlane × MonodromyFiber, ∀ w, (e w).1.1 = w.1.1.1 := by
  let d₀ : lowerHalfPlane → ℝ := fun p ↦ if (0 : ℝ) ≤ p.1.1 then f monoC.1 p.1 else f monoD.1 p.1
  let d₁ : lowerHalfPlane → ℝ := fun p ↦ if (0 : ℝ) ≤ p.1.1 then f monoD.1 p.1 else f monoC.1 p.1
  have hd₀ : Continuous d₀ := continuous_if_coord _ (continuous_fst.comp continuous_subtype_val) _ _
    ((hf.continuous monoC.1 monoC.2).comp continuous_subtype_val)
    ((hf.continuous monoD.1 monoD.2).comp continuous_subtype_val) fun p hp ↦ by
      rw [show p.1 = (0, p.1.2) from Prod.ext hp rfl]; exact hf.c_eq_d_of_fst_zero p.1.2
  have hd₁ : Continuous d₁ := continuous_if_coord _ (continuous_fst.comp continuous_subtype_val) _ _
    ((hf.continuous monoD.1 monoD.2).comp continuous_subtype_val)
    ((hf.continuous monoC.1 monoC.2).comp continuous_subtype_val) fun p hp ↦ by
      rw [show p.1 = (0, p.1.2) from Prod.ext hp rfl]; exact (hf.c_eq_d_of_fst_zero p.1.2).symm
  refine localTrivialization_of_coords hf isOpen_lowerHalfPlane (fun p ↦ f monoA.1 p.1) d₀
    (fun p ↦ f monoB.1 p.1) d₁ ((hf.continuous monoA.1 monoA.2).comp continuous_subtype_val) hd₀
    ((hf.continuous monoB.1 monoB.2).comp continuous_subtype_val) hd₁
    (fun p h ↦ ne_of_lt (hf.a_lt_b_of_neg p.2) (congrArg Prod.fst h))
    (fun p ↦ by dsimp only [d₀]; split_ifs <;> [exact ne_of_lt (hf.a_lt_c _);
      exact ne_of_lt (hf.a_lt_d _)])
    (fun p ↦ by dsimp only [d₁]; split_ifs <;> [exact ne_of_lt (hf.b_lt_d _);
      exact ne_of_lt (hf.b_lt_c _)]) fun p ↦ by
    dsimp only [d₀, d₁]; by_cases hx : (0 : ℝ) ≤ p.1.1
    · simp only [hx, ↓reduceIte]; exact persistenceDiagramSet_monodromy_of_nonneg hf (Or.inl hx)
    · simp only [hx, ↓reduceIte]
      exact persistenceDiagramSet_monodromy_of_nonpos hf (not_le.mp hx).le (le_of_lt p.2)

/-- Monodromy filtration restricted to the punctured plane `ℝ × ℝ \ {(0, 0)}`. -/
@[expose] def monodromyPuncturedFiltration {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : FiberedFiltration {p : ℝ × ℝ // p ≠ (0, 0)} (Fin 4) :=
  monodromyPullbackFiltration hf Subtype.val

theorem isConnected_puncturedPlane : IsConnected {p : ℝ × ℝ | p ≠ (0, 0)} := by
  have hR := convex_rightHalfPlane.isConnected ⟨(1, 0), by norm_num [rightHalfPlane]⟩
  have hU := convex_upperHalfPlane.isConnected ⟨(0, 1), by norm_num [upperHalfPlane]⟩
  have hL := convex_leftHalfPlane.isConnected ⟨(-1, 0), by norm_num [leftHalfPlane]⟩
  have hD := convex_lowerHalfPlane.isConnected ⟨(0, -1), by norm_num [lowerHalfPlane]⟩
  have hALL : IsPreconnected (rightHalfPlane ∪ upperHalfPlane ∪ leftHalfPlane ∪ lowerHalfPlane) :=
    ((hR.isPreconnected.union' ⟨(1, 1), by norm_num [rightHalfPlane],
        by norm_num [upperHalfPlane]⟩ hU.isPreconnected).union'
      ⟨(-1, 1), Or.inr (by norm_num [upperHalfPlane]), by norm_num [leftHalfPlane]⟩
      hL.isPreconnected).union'
      ⟨(-1, -1), Or.inr (by norm_num [leftHalfPlane]), by norm_num [lowerHalfPlane]⟩
      hD.isPreconnected
  have heq : rightHalfPlane ∪ upperHalfPlane ∪ leftHalfPlane ∪ lowerHalfPlane =
      {p : ℝ × ℝ | p ≠ (0, 0)} := by
    rw [← halfPlanes_cover_punctured]; ext p; simp only [Set.mem_union]; tauto
  rw [← heq]; exact ⟨⟨(1, 0), Or.inl (Or.inl (Or.inl (by norm_num [rightHalfPlane])))⟩, hALL⟩

theorem no_nontrivialGlobalSection_punctured {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ¬ ∃ s : GlobalSection (monodromyPuncturedFiltration hf) 1, IsNontrivialGlobalSection s := by
  let _ : ConnectedSpace {p : ℝ × ℝ // p ≠ (0, 0)} :=
    Subtype.connectedSpace isConnected_puncturedPlane
  exact no_nontrivialGlobalSection_of_circleLift hf continuous_subtype_val
    (continuous_monodromyCirclePath.subtype_mk monodromyCirclePath_ne_zero)
    (fun _ ↦ rfl) (Subtype.ext (monodromyCirclePath_zero.trans monodromyCirclePath_one.symm))

theorem no_vineDecomposition_punctured {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ¬ HasVineDecomposition (monodromyPuncturedFiltration hf) 1 := by
  let _ : ConnectedSpace {p : ℝ × ℝ // p ≠ (0, 0)} :=
    Subtype.connectedSpace isConnected_puncturedPlane
  exact no_vineDecomposition_of_circleLift hf continuous_subtype_val
    (continuous_monodromyCirclePath.subtype_mk monodromyCirclePath_ne_zero)
    (fun _ ↦ rfl) (Subtype.ext (monodromyCirclePath_zero.trans monodromyCirclePath_one.symm))

theorem no_multisetVineDecomposition_punctured {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ¬ HasMultisetVineDecomposition (monodromyPuncturedFiltration hf) 1 := fun h ↦
  no_vineDecomposition_punctured hf h.hasVineDecomposition

private lemma not_singleton_mem_nhds_ereal (x : EReal) : ({x} : Set EReal) ∉ 𝓝 x := by
  induction x using EReal.rec with
  | bot => intro h; obtain ⟨y, hy⟩ := EReal.mem_nhds_bot_iff.mp h
           exact EReal.coe_ne_bot (y - 1) (hy (EReal.coe_lt_coe_iff.mpr (by linarith)))
  | top => intro h; obtain ⟨y, hy⟩ := EReal.mem_nhds_top_iff.mp h
           exact EReal.coe_ne_top (y + 1) (hy (EReal.coe_lt_coe_iff.mpr (by linarith)))
  | coe r =>
    intro h
    have hpre : ((↑) : ℝ → EReal) ⁻¹' {(r : EReal)} ∈ 𝓝 r :=
      continuous_coe_real_ereal.continuousAt.preimage_mem_nhds h
    rw [show ((↑) : ℝ → EReal) ⁻¹' {(r : EReal)} = {r} from
      Set.ext fun t ↦ by simp [EReal.coe_eq_coe_iff]] at hpre
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have hmem : r + ε / 2 ∈ ({r} : Set ℝ) :=
      hball (by simp [Metric.mem_ball, abs_of_pos hε]; linarith)
    rw [Set.mem_singleton_iff] at hmem; linarith

/-- Remark: although locally trivial over half-planes, the
monodromy PD bundle restricted to `ℝ × ℝ \ {(0, 0)}` is not globally trivial. -/
theorem not_trivial_monodromyPuncturedFiltration {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ¬ ∃ e : TotalSpace (monodromyPuncturedFiltration hf) 1 ≃ₜ
        {p : ℝ × ℝ // p ≠ (0, 0)} × MonodromyFiber,
      ∀ w, (e w).1 = bundleProj (monodromyPuncturedFiltration hf) 1 w := by
  rintro ⟨e, he⟩
  let s : GlobalSection (monodromyPuncturedFiltration hf) 1 :=
    ⟨fun p ↦ e.symm (p, Sum.inr 0), e.symm.continuous.comp (continuous_id.prodMk continuous_const),
      fun p ↦ by have h := he (e.symm (p, Sum.inr 0)); rw [e.apply_symm_apply] at h; exact h.symm⟩
  apply no_nontrivialGlobalSection_punctured hf
  let p₀ : {p : ℝ × ℝ // p ≠ (0, 0)} := ⟨(1, 0), by norm_num⟩
  refine ⟨s, p₀, fun hdiag ↦ ?_⟩
  let x₀ : EReal := (s p₀).1.2.1
  have hs_eq : (s p₀).1.2 = (x₀, x₀) := Prod.ext rfl (mem_diagramDiagonal_iff.mp hdiag).symm
  let diagLift : EReal → TotalSpace (monodromyPuncturedFiltration hf) 1 := fun x ↦
    ⟨(p₀, (x, x)), mem_pd_pullback.mpr (Or.inl rfl)⟩
  have hdiag_cont : Continuous diagLift :=
    (continuous_const.prodMk (continuous_id.prodMk continuous_id)).subtype_mk _
  have hdiag_x0 : diagLift x₀ = s p₀ := Subtype.ext (Prod.ext (s.proj_apply p₀).symm hs_eq.symm)
  let V : Set ({p : ℝ × ℝ // p ≠ (0, 0)} × MonodromyFiber) :=
    Set.univ ×ˢ ({Sum.inr 0} : Set MonodromyFiber)
  have hV_open : IsOpen V := isOpen_univ.prod (isOpen_sum_iff.mpr
    ⟨by
        rw [show Sum.inl ⁻¹' ({Sum.inr 0} : Set MonodromyFiber) = ∅ from by ext; simp]
        exact isOpen_empty,
      isOpen_discrete _⟩)
  have hs0_apply : e (s p₀) = (p₀, Sum.inr 0) := by dsimp only [s]; rw [e.apply_symm_apply]
  have hV_mem : e (diagLift x₀) ∈ V := by rw [hdiag_x0, hs0_apply]; exact ⟨trivial, rfl⟩
  have hpre_sub : (e ∘ diagLift) ⁻¹' V ⊆ {x₀} := fun x hx ↦ by
    have he_eq : e (diagLift x) = e (diagLift x₀) := by
      rw [hdiag_x0, hs0_apply]; exact Prod.ext (he (diagLift x)) hx.2
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp (congrArg Subtype.val (e.injective he_eq))).2).1
  exact not_singleton_mem_nhds_ereal x₀
    (Filter.mem_of_superset ((hV_open.preimage (e.continuous.comp hdiag_cont)).mem_nhds hV_mem)
      hpre_sub)

end SingularityAndLocalTriviality

end Papers.arxiv_2210_05124

end
