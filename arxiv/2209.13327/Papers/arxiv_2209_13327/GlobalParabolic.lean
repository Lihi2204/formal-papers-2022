/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Lotka-Volterra
   competition models on finite graphs", arXiv:2209.13327, https://arxiv.org/abs/2209.13327.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13327.Defs

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Papers.arxiv_2209_13327.MonotoneMethods

/-!
# Global-in-Time Parabolic Comparison and Gluing on Finite Graphs

This module extends the finite-horizon coupled comparison and monotone iteration results of
Section 3 (`MonotoneMethods`) to global-in-time intervals `[t₀, ∞)` and `[0, ∞)` on finite graphs
with and without boundary.

## Main declarations

- `IsParabolicBoundarySolIci`, `IsParabolicWholeSolIci`: global-in-time (`[0, ∞)`) parabolic
  solution predicates for `\eqref{1}` and `\eqref{14}`.
- `comparison_coupled_boundary_Ici`, `comparison_coupled_whole_Ici`: time-shifted coupled
  comparison principles on `[t₀, ∞)`.
- `existsUnique_parabolic_boundary_global`, `existsUnique_parabolic_whole_global`: global
  existence and uniqueness in `⟨uUnder, uBar⟩` on `[0, ∞)`.

## Source correspondence

Supports Section 4 of `sy1019.tex` (`arXiv:2209.13327`) by gluing
the `[0, T]` monotone-iteration solutions of `Theorem \ref{sx}` and `Theorem \ref{sx2}` to
`[0, ∞)`.

## Formalization notes

In `existsUnique_parabolic_boundary_global` (extending `Theorem \ref{sx}`,
`sy1019.tex`, lines 584–590, `arXiv:2209.13327v4`), the `t = 0`
boundary compatibility condition `IsBoundaryCompatible D bk (fun k x ↦ g k x 0) φ` is explicitly
required.
-/

public section

namespace Papers.arxiv_2209_13327

open Filter Set
open scoped Topology

/-- Global-in-time (`[0, ∞)`) solution predicate for the boundary parabolic system `\eqref{1}`. -/
@[expose] def IsParabolicBoundarySolIci {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    (F : Fin m → W → ℝ → (Fin m → ℝ) → ℝ) (g : Fin m → W → ℝ → ℝ) (φ : Fin m → W → ℝ)
    (u : Fin m → W → ℝ → ℝ) : Prop :=
  (∀ k, IsTimeC1Ici (D.interior : Set W) (u k)) ∧
  (∀ k, ∀ x ∈ D.interior, ∀ t > 0, HasDerivAt (u k x)
    (D.diff k * interiorLaplacian D k (fun y ↦ u k y t) x + F k x t (fun l ↦ u l x t)) t) ∧
  (∀ k, ∀ x ∉ D.interior, ∀ t ≥ 0, boundaryOp D bk k (fun y ↦ u k y t) x = g k x t) ∧
  (∀ k, ∀ x : W, u k x 0 = φ k x)

theorem isParabolicBoundarySolIci_def {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    (F : Fin m → W → ℝ → (Fin m → ℝ) → ℝ) (g : Fin m → W → ℝ → ℝ) (φ : Fin m → W → ℝ)
    (u : Fin m → W → ℝ → ℝ) :
    IsParabolicBoundarySolIci D bk F g φ u =
      ((∀ k, IsTimeC1Ici (D.interior : Set W) (u k)) ∧
      (∀ k, ∀ x ∈ D.interior, ∀ t > 0, HasDerivAt (u k x)
        (D.diff k * interiorLaplacian D k (fun y ↦ u k y t) x + F k x t (fun l ↦ u l x t)) t) ∧
      (∀ k, ∀ x ∉ D.interior, ∀ t ≥ 0, boundaryOp D bk k (fun y ↦ u k y t) x = g k x t) ∧
      (∀ k, ∀ x : W, u k x 0 = φ k x)) := rfl

@[simp, grind =]
theorem isParabolicBoundarySolIci_iff {W : Type*} [Fintype W] {m : ℕ}
    {D : BoundaryGraphData W m} {bk : Fin m → BoundaryKind}
    {F : Fin m → W → ℝ → (Fin m → ℝ) → ℝ} {g : Fin m → W → ℝ → ℝ} {φ : Fin m → W → ℝ}
    {u : Fin m → W → ℝ → ℝ} :
    IsParabolicBoundarySolIci D bk F g φ u ↔
      (∀ k, IsTimeC1Ici (D.interior : Set W) (u k)) ∧
      (∀ k, ∀ x ∈ D.interior, ∀ t > 0, HasDerivAt (u k x)
        (D.diff k * interiorLaplacian D k (fun y ↦ u k y t) x + F k x t (fun l ↦ u l x t)) t) ∧
      (∀ k, ∀ x ∉ D.interior, ∀ t ≥ 0, boundaryOp D bk k (fun y ↦ u k y t) x = g k x t) ∧
      (∀ k, ∀ x : W, u k x 0 = φ k x) := Iff.rfl

/-- Global-in-time (`[0, ∞)`) solution predicate for the whole-graph system `\eqref{14}`. -/
@[expose] def IsParabolicWholeSolIci {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ)
    (φ : Fin m → V → ℝ) (u : Fin m → V → ℝ → ℝ) : Prop :=
  (∀ k, IsTimeC1Ici Set.univ (u k)) ∧
  (∀ k, ∀ x : V, ∀ t > 0, HasDerivAt (u k x)
    (D.diff k * wholeLaplacian D k (fun y ↦ u k y t) x + F k x t (fun l ↦ u l x t)) t) ∧
  (∀ k, ∀ x : V, u k x 0 = φ k x)

theorem isParabolicWholeSolIci_def {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ)
    (φ : Fin m → V → ℝ) (u : Fin m → V → ℝ → ℝ) :
    IsParabolicWholeSolIci D F φ u =
      ((∀ k, IsTimeC1Ici Set.univ (u k)) ∧
      (∀ k, ∀ x : V, ∀ t > 0, HasDerivAt (u k x)
        (D.diff k * wholeLaplacian D k (fun y ↦ u k y t) x + F k x t (fun l ↦ u l x t)) t) ∧
      (∀ k, ∀ x : V, u k x 0 = φ k x)) := rfl

@[simp, grind =]
theorem isParabolicWholeSolIci_iff {V : Type*} [Fintype V] {m : ℕ}
    {D : WholeGraphData V m} {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ}
    {φ : Fin m → V → ℝ} {u : Fin m → V → ℝ → ℝ} :
    IsParabolicWholeSolIci D F φ u ↔
      (∀ k, IsTimeC1Ici Set.univ (u k)) ∧
      (∀ k, ∀ x : V, ∀ t > 0, HasDerivAt (u k x)
        (D.diff k * wholeLaplacian D k (fun y ↦ u k y t) x + F k x t (fun l ↦ u l x t)) t) ∧
      (∀ k, ∀ x : V, u k x 0 = φ k x) := Iff.rfl

private lemma continuousOn_field_comp {m : ℕ} {I₀ I : Set ℝ} {F : ℝ → (Fin m → ℝ) → ℝ}
    (hF : ContinuousOn (fun p : ℝ × (Fin m → ℝ) ↦ F p.1 p.2) (I₀ ×ˢ Set.univ)) (hsub : I ⊆ I₀)
    {z : Fin m → ℝ → ℝ} (hz : ∀ l, ContinuousOn (z l) I) :
    ContinuousOn (fun t ↦ F t (fun l ↦ z l t)) I :=
  hF.comp (continuousOn_id.prodMk (continuousOn_pi.mpr hz)) fun _ h ↦ ⟨hsub h, trivial⟩

private lemma continuousOn_diff_lap_add {V : Type*} [Finite V] (w : V → V → ℝ) (μ : V → ℝ)
    (d : ℝ) {I : Set ℝ} {u : V → ℝ → ℝ} {g : ℝ → ℝ} (hu : ∀ y : V, ContinuousOn (u y) I)
    (hg : ContinuousOn g I) (x : V) :
    ContinuousOn (fun t ↦ d * -WeightedGraph.measureLaplacian w μ (fun y ↦ u y t) x + g t) I := by
  have : Fintype V := Fintype.ofFinite V
  have hlap : ContinuousOn (fun t ↦ WeightedGraph.measureLaplacian w μ (fun y ↦ u y t) x) I := by
    simp only [WeightedGraph.measureLaplacian_eq_inv_mul_sum]
    have hy (y : V) := hu y; have hx := hu x; fun_prop
  exact (continuousOn_const.mul hlap.neg).add hg

private lemma mem_Icc_floor {t : ℝ} (ht : 0 ≤ t) : t ∈ Icc 0 ((⌊t⌋₊ : ℝ) + 1) :=
  ⟨ht, (Nat.lt_floor_add_one t).le⟩

private lemma hasDerivWithinAt_shift {f : ℝ → ℝ} {d t₀ τ T : ℝ}
    (hd : HasDerivAt f d (t₀ + τ)) : HasDerivWithinAt (fun s ↦ f (t₀ + s)) d (Icc 0 T) τ := by
  simpa [Function.comp_def] using (hd.comp τ ((hasDerivAt_id τ).const_add t₀)).hasDerivWithinAt

private lemma isTimeC1On_shift {α : Type*} {S : Set α} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    {u : α → ℝ → ℝ} (h : IsTimeC1Ici S u) : IsTimeC1On S T (fun x t ↦ u x (t₀ + t)) :=
  let ⟨u', hc, hd⟩ := h.2
  ⟨fun x ↦ (h.1 x).comp (continuous_const.add continuous_id).continuousOn
    fun _ s ↦ mem_Ici.mpr (by linarith [s.1]), fun x t ↦ u' x (t₀ + t),
   fun x hx ↦ (hc x hx).comp (continuous_const.add continuous_id).continuousOn
    fun _ s ↦ mem_Ioi.mpr (by linarith [s.1]),
   fun x hx τ s ↦ hasDerivWithinAt_shift (hd x hx (t₀ + τ) (mem_Ioi.mpr (by linarith [s.1])))⟩

private lemma isTimeC1On_of_isTimeC1Ici {α : Type*} {S : Set α} {T : ℝ}
    {u : α → ℝ → ℝ} (h : IsTimeC1Ici S u) : IsTimeC1On S T u :=
  let ⟨u', hc, hd⟩ := h.2
  ⟨fun x ↦ (h.1 x).mono Icc_subset_Ici_self, u',
   fun x hx ↦ (hc x hx).mono Ioc_subset_Ioi_self, fun x hx t s ↦ (hd x hx t s.1).hasDerivWithinAt⟩

private lemma isTimeC1On_mono {α : Type*} {S : Set α} {T₁ T₂ : ℝ} (hle : T₁ ≤ T₂)
    {u : α → ℝ → ℝ} (h : IsTimeC1On S T₂ u) : IsTimeC1On S T₁ u :=
  let ⟨u', hc, hd⟩ := h.2
  ⟨fun x ↦ (h.1 x).mono (Icc_subset_Icc_right hle), u',
   fun x hx ↦ (hc x hx).mono (Ioc_subset_Ioc_right hle),
   fun x hx t s ↦ (hd x hx t (Ioc_subset_Ioc_right hle s)).mono (Icc_subset_Icc_right hle)⟩

private lemma isMixedQuasimonotone_shift {V : Type*} {m : ℕ} {S : Set V} {t₀ T : ℝ}
    {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ} {inc : Fin m → Finset (Fin m)}
    {W Z : Fin m → V → ℝ → ℝ} (h : IsMixedQuasimonotone S (Ioi t₀) F inc W Z) :
    IsMixedQuasimonotone S (Ioc 0 T) (fun j y τ ↦ F j y (t₀ + τ)) inc
      (fun j y τ ↦ W j y (t₀ + τ)) (fun j y τ ↦ Z j y (t₀ + τ)) :=
  ⟨h.1, fun j y hy τ s ↦ h.2 j y hy (t₀ + τ) (mem_Ioi.mpr (by linarith [s.1]))⟩

private lemma isFieldLipschitzOn_shift {V : Type*} {m : ℕ} {S : Set V} {t₀ T M : ℝ}
    {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ} {W Z : Fin m → V → ℝ → ℝ}
    (h : IsFieldLipschitzOn S (Ioc t₀ (t₀ + T)) F W Z M) :
    IsFieldLipschitzOn S (Ioc 0 T) (fun j y τ ↦ F j y (t₀ + τ))
      (fun j y τ ↦ W j y (t₀ + τ)) (fun j y τ ↦ Z j y (t₀ + τ)) M :=
  ⟨h.1, fun j y hy τ s ↦ h.2 j y hy (t₀ + τ) ⟨by linarith [s.1], by linarith [s.2]⟩⟩

/-- Global-in-time coupled comparison principle on `W × [t₀, ∞)` (`t₀ ≥ 0`). -/
theorem comparison_coupled_boundary_Ici {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    {F : Fin m → W → ℝ → (Fin m → ℝ) → ℝ} {inc : Fin m → Finset (Fin m)}
    {g : Fin m → W → ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {uBar uUnder : Fin m → W → ℝ → ℝ}
    (hqm : IsMixedQuasimonotone (D.interior : Set W) (Ioi t₀) F inc
      (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)))
    (hlip : ∀ T > t₀, ∃ M : ℝ, IsFieldLipschitzOn (D.interior : Set W) (Ioc t₀ T) F
      (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)) M)
    (hregB : ∀ k, IsTimeC1Ici (D.interior : Set W) (uBar k))
    (hregU : ∀ k, IsTimeC1Ici (D.interior : Set W) (uUnder k))
    (hpde : ∀ k, ∃ uBar' uUnder' : W → ℝ → ℝ, ∀ x ∈ D.interior, ∀ t > t₀,
      HasDerivAt (uBar k x) (uBar' x t) t ∧ HasDerivAt (uUnder k x) (uUnder' x t) t ∧
      F k x t (coupleVec inc k (fun l ↦ uBar l x t) (fun l ↦ uUnder l x t)) ≤
        parabolicBoundaryVal D k (uBar' x t) (fun y ↦ uBar k y t) x ∧
      parabolicBoundaryVal D k (uUnder' x t) (fun y ↦ uUnder k y t) x ≤
        F k x t (coupleVec inc k (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t)))
    (hbc : ∀ k, ∀ x ∉ D.interior, ∀ t ≥ t₀,
      boundaryOp D bk k (fun y ↦ uUnder k y t) x ≤ g k x t ∧
      g k x t ≤ boundaryOp D bk k (fun y ↦ uBar k y t) x)
    (hinit : ∀ k, ∀ x : W, uUnder k x t₀ ≤ uBar k x t₀) :
    ∀ k, ∀ x : W, ∀ t ≥ t₀, uUnder k x t ≤ uBar k x t := fun k x t ht ↦ by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hinit k x
  · let T := t - t₀; have hT : 0 < T := sub_pos.mpr hlt; obtain ⟨M, hM⟩ := hlip t hlt
    simpa [T] using comparison_coupled_boundary D bk (F := fun j y τ ↦ F j y (t₀ + τ))
      (g := fun j y τ ↦ g j y (t₀ + τ)) (φ := fun j y ↦ uUnder j y t₀)
      (uBar := fun j y τ ↦ uBar j y (t₀ + τ)) (uUnder := fun j y τ ↦ uUnder j y (t₀ + τ)) hT
      ⟨isMixedQuasimonotone_shift hqm, fun j ↦ isTimeC1On_shift ht₀ (hregB j),
       fun j ↦ isTimeC1On_shift ht₀ (hregU j), fun j ↦ let ⟨dB, dU, hj⟩ := hpde j
         ⟨fun y τ ↦ dB y (t₀ + τ), fun y τ ↦ dU y (t₀ + τ), fun y hy τ s ↦
           let ⟨a, b, c, d⟩ := hj y hy (t₀ + τ) (by linarith [s.1])
           ⟨hasDerivWithinAt_shift a, hasDerivWithinAt_shift b, c, d⟩⟩,
       fun j y hy τ s ↦ hbc j y hy (t₀ + τ) (by linarith [s.1]),
       fun j y ↦ ⟨by simp, by simp [hinit j y]⟩⟩
      (isFieldLipschitzOn_shift (t₀ := t₀) (T := T) (by simpa [T] using hM)) k x T ⟨hT.le, le_rfl⟩

/-- Global-in-time coupled comparison principle on whole graphs `V × [t₀, ∞)` (`t₀ ≥ 0`). -/
theorem comparison_coupled_whole_Ici {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ}
    {inc : Fin m → Finset (Fin m)} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {uBar uUnder : Fin m → V → ℝ → ℝ}
    (hqm : IsMixedQuasimonotone Set.univ (Ioi t₀) F inc
      (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)))
    (hlip : ∀ T > t₀, ∃ M : ℝ, IsFieldLipschitzOn Set.univ (Ioc t₀ T) F
      (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)) M)
    (hregB : ∀ k, IsTimeC1Ici Set.univ (uBar k)) (hregU : ∀ k, IsTimeC1Ici Set.univ (uUnder k))
    (hpde : ∀ k, ∃ uBar' uUnder' : V → ℝ → ℝ, ∀ x : V, ∀ t > t₀,
      HasDerivAt (uBar k x) (uBar' x t) t ∧ HasDerivAt (uUnder k x) (uUnder' x t) t ∧
      F k x t (coupleVec inc k (fun l ↦ uBar l x t) (fun l ↦ uUnder l x t)) ≤
        parabolicWholeVal D k (uBar' x t) (fun y ↦ uBar k y t) x ∧
      parabolicWholeVal D k (uUnder' x t) (fun y ↦ uUnder k y t) x ≤
        F k x t (coupleVec inc k (fun l ↦ uUnder l x t) (fun l ↦ uBar l x t)))
    (hinit : ∀ k, ∀ x : V, uUnder k x t₀ ≤ uBar k x t₀) :
    ∀ k, ∀ x : V, ∀ t ≥ t₀, uUnder k x t ≤ uBar k x t := fun k x t ht ↦ by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hinit k x
  · let T := t - t₀; have hT : 0 < T := sub_pos.mpr hlt; obtain ⟨M, hM⟩ := hlip t hlt
    simpa [T] using comparison_coupled_whole D (F := fun j y τ ↦ F j y (t₀ + τ))
      (φ := fun j y ↦ uUnder j y t₀) (uBar := fun j y τ ↦ uBar j y (t₀ + τ))
      (uUnder := fun j y τ ↦ uUnder j y (t₀ + τ)) hT ⟨isMixedQuasimonotone_shift hqm,
      fun j ↦ isTimeC1On_shift ht₀ (hregB j), fun j ↦ isTimeC1On_shift ht₀ (hregU j),
      fun j ↦ let ⟨dB, dU, hj⟩ := hpde j; ⟨fun y τ ↦ dB y (t₀ + τ), fun y τ ↦ dU y (t₀ + τ),
        fun y τ s ↦ let ⟨a, b, c, d⟩ := hj y (t₀ + τ) (by linarith [s.1])
          ⟨hasDerivWithinAt_shift a, hasDerivWithinAt_shift b, c, d⟩⟩,
      fun j y ↦ ⟨by simp, by simp [hinit j y]⟩⟩
      (isFieldLipschitzOn_shift (t₀ := t₀) (T := T) (by simpa [T] using hM)) k x T ⟨hT.le, le_rfl⟩

private lemma glue_parabolic_unique_Ici {V : Type*} {m : ℕ} {S : Set V}
    (G : Fin m → V → ℝ → (Fin m → V → ℝ) → ℝ) (Sol : ℝ → (Fin m → V → ℝ → ℝ) → Prop)
    (uBar uUnder : Fin m → V → ℝ → ℝ)
    (hG_cont : ∀ u : Fin m → V → ℝ → ℝ, (∀ l (y : V), ContinuousOn (u l y) (Ici 0)) →
      ∀ k, ∀ x ∈ S, ContinuousOn (fun t ↦ G k x t (fun l y ↦ u l y t)) (Ioi 0))
    (hsol : ∀ n : ℕ, ∃ u : Fin m → V → ℝ → ℝ, Sol ((n : ℝ) + 1) u ∧
      (∀ k (x : V), ∀ t ∈ Icc 0 ((n : ℝ) + 1), uUnder k x t ≤ u k x t ∧ u k x t ≤ uBar k x t) ∧
      ∀ w, Sol ((n : ℝ) + 1) w → (∀ k (x : V), ∀ t ∈ Icc 0 ((n : ℝ) + 1),
        uUnder k x t ≤ w k x t ∧ w k x t ≤ uBar k x t) →
        ∀ k (x : V), ∀ t ∈ Icc 0 ((n : ℝ) + 1), w k x t = u k x t)
    (hSol_reg : ∀ {T u}, Sol T u → ∀ k, IsTimeC1On S T (u k))
    (hSol_deriv : ∀ {T u}, Sol T u → ∀ k, ∀ x ∈ S, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u k x) (G k x t (fun l y ↦ u l y t)) (Icc 0 T) t)
    (hSol_mono : ∀ {T₁ T₂ u}, T₁ ≤ T₂ → Sol T₂ u → Sol T₁ u) :
    ∃ u : Fin m → V → ℝ → ℝ, (∀ n : ℕ, ∃ u_n, Sol ((n : ℝ) + 1) u_n ∧
        ∀ k (x : V), ∀ t ∈ Icc 0 ((n : ℝ) + 1), u k x t = u_n k x t) ∧
      (∀ k, IsTimeC1Ici S (u k)) ∧ (∀ k, ∀ x ∈ S, ∀ t > 0, HasDerivAt (u k x)
        (G k x t (fun l y ↦ u l y t)) t) ∧
      (∀ k (x : V), ∀ t ≥ 0, uUnder k x t ≤ u k x t ∧ u k x t ≤ uBar k x t) ∧
      ∀ w, (∀ n : ℕ, Sol ((n : ℝ) + 1) w) → (∀ k (x : V), ∀ t ≥ 0,
        uUnder k x t ≤ w k x t ∧ w k x t ≤ uBar k x t) →
        ∀ k (x : V), ∀ t ≥ 0, w k x t = u k x t := by
  choose uSeq hsol_n hord_n huniq_n using hsol
  have hagree : ∀ {a b : ℕ}, a ≤ b → ∀ k (x : V), ∀ t ∈ Icc 0 ((a : ℝ) + 1),
      uSeq b k x t = uSeq a k x t := fun {a b} hab ↦
    have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    huniq_n a (uSeq b) (hSol_mono hle (hsol_n b))
      (fun k x t ht ↦ hord_n b k x t (Icc_subset_Icc_right hle ht))
  let u : Fin m → V → ℝ → ℝ := fun k x t ↦ uSeq ⌊max t 0⌋₊ k x t
  have hu_eq : ∀ n : ℕ, ∀ k (x : V), ∀ t ∈ Icc 0 ((n : ℝ) + 1), u k x t = uSeq n k x t :=
    fun n k x t ht ↦ by
      dsimp only [u]; rw [max_eq_left ht.1]; rcases le_total ⌊t⌋₊ n with h | h
      · exact (hagree h k x t (mem_Icc_floor ht.1)).symm
      · exact hagree h k x t ht
  have hC : ∀ k (x : V), ContinuousOn (u k x) (Ici 0) := fun k x t (ht : 0 ≤ t) ↦
    let n := ⌊t⌋₊; have hlt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    (((hSol_reg (hsol_n n) k).1 x t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio ((n : ℝ) + 1), isOpen_Iio.mem_nhds hlt,
        fun _ h ↦ ⟨h.2, h.1.le⟩⟩)).congr_of_eventuallyEq
      (Eventually.mono (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        (isOpen_Iio.mem_nhds hlt))) fun s h ↦ hu_eq n k x s ⟨h.1, h.2.le⟩)
      (hu_eq n k x t ⟨ht, hlt.le⟩)
  have hD : ∀ k, ∀ x ∈ S, ∀ t > 0, HasDerivAt (u k x) (G k x t (fun l y ↦ u l y t)) t :=
    fun k x hx t ht ↦ by
      set n := ⌊t⌋₊; have hlt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
      have hd := (hSol_deriv (hsol_n n) k x hx t ⟨ht, hlt.le⟩).hasDerivAt (Icc_mem_nhds ht hlt)
      rw [show G k x t (fun l y ↦ uSeq n l y t) = G k x t (fun l y ↦ u l y t) from by
        congr 1; ext l y; exact (hu_eq n l y t ⟨ht.le, hlt.le⟩).symm] at hd
      exact hd.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds ht hlt)
        fun s h ↦ hu_eq n k x s ⟨h.1.le, h.2.le⟩)
  exact ⟨u, fun n ↦ ⟨uSeq n, hsol_n n, hu_eq n⟩, fun k ↦ ⟨hC k, _, hG_cont u hC k, hD k⟩, hD,
    fun k x t (ht : 0 ≤ t) ↦ (hu_eq ⌊t⌋₊ k x t (mem_Icc_floor ht)) ▸
      hord_n ⌊t⌋₊ k x t (mem_Icc_floor ht),
    fun w hw hwo k x t (ht : 0 ≤ t) ↦ (hu_eq ⌊t⌋₊ k x t (mem_Icc_floor ht)) ▸
      huniq_n ⌊t⌋₊ w (hw ⌊t⌋₊) (fun l y s hs ↦ hwo l y s hs.1) k x t (mem_Icc_floor ht)⟩

/-- Global existence and uniqueness in `⟨uUnder, uBar⟩` on `\bar{Ω} × [0, ∞)` for `\eqref{1}`
obtained by gluing `[0, n + 1]` solutions from `monotone_iterates_boundary`. -/
theorem existsUnique_parabolic_boundary_global {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    {F : Fin m → W → ℝ → (Fin m → ℝ) → ℝ} {inc : Fin m → Finset (Fin m)}
    {g : Fin m → W → ℝ → ℝ} {φ : Fin m → W → ℝ} {uBar uUnder : Fin m → W → ℝ → ℝ}
    (hc : ∀ T > 0, IsCoupledUpperLowerBoundary D bk F inc g φ T uBar uUnder)
    (hlip : ∀ T > 0, ∃ M : ℝ, IsFieldLipschitzOn (D.interior : Set W) (Ioc 0 T) F
      (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)) M)
    (hF_cont : ∀ k, ∀ x ∈ D.interior,
      ContinuousOn (fun p : ℝ × (Fin m → ℝ) ↦ F k x p.1 p.2) (Ici 0 ×ˢ Set.univ))
    (hg_cont : ∀ k, ∀ x : W, ContinuousOn (g k x) (Ici 0))
    (hcompat : IsBoundaryCompatible D bk (fun k x ↦ g k x 0) φ) :
    ∃ u : Fin m → W → ℝ → ℝ,
      IsParabolicBoundarySolIci D bk F g φ u ∧
      (∀ k, ∀ x : W, ∀ t ≥ 0, uUnder k x t ≤ u k x t ∧ u k x t ≤ uBar k x t) ∧
      ∀ w : Fin m → W → ℝ → ℝ, IsParabolicBoundarySolIci D bk F g φ w →
        (∀ k, ∀ x : W, ∀ t ≥ 0, uUnder k x t ≤ w k x t ∧ w k x t ≤ uBar k x t) →
        ∀ k, ∀ x : W, ∀ t ≥ 0, w k x t = u k x t := by
  let G : Fin m → W → ℝ → (Fin m → W → ℝ) → ℝ := fun k x t z ↦
    D.diff k * interiorLaplacian D k (z k) x + F k x t (fun l ↦ z l x)
  have hG_cont : ∀ u : Fin m → W → ℝ → ℝ, (∀ l (y : W), ContinuousOn (u l y) (Ici 0)) →
      ∀ k, ∀ x ∈ D.interior, ContinuousOn (fun t ↦ G k x t (fun l y ↦ u l y t)) (Ioi 0) := by
    intro u hu k x hx
    simpa only [G, interiorLaplacian_def] using
      continuousOn_diff_lap_add (D.weight k) (D.meas k) (D.diff k)
        (fun y ↦ (hu k y).mono Ioi_subset_Ici_self) (continuousOn_field_comp (hF_cont k x hx)
          Ioi_subset_Ici_self fun l ↦ (hu l x).mono Ioi_subset_Ici_self) x
  obtain ⟨u, hu_eq, hu_reg, hu_deriv, hord, huniq⟩ := glue_parabolic_unique_Ici G
    (IsParabolicBoundarySol D bk F g φ) uBar uUnder hG_cont
    (fun n ↦ let ⟨_, hM⟩ := hlip ((n : ℝ) + 1) (by positivity)
      let ⟨_, _, u, _, _, h1, h2, h3⟩ := monotone_iterates_boundary D bk
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) (hc ((n : ℝ) + 1) (by positivity)) hM
        (fun k x hx ↦ (hF_cont k x hx).mono (prod_mono Icc_subset_Ici_self Subset.rfl))
        (fun k x ↦ (hg_cont k x).mono Icc_subset_Ici_self) hcompat; ⟨u, h1, h2, h3⟩)
    (fun h ↦ h.1) (fun h k x hx t ht ↦ by
      obtain ⟨_, _, hd, _, _⟩ := h.2 k; obtain ⟨h1, h2⟩ := hd x hx t ht
      exact h1.congr_deriv (by rw [parabolicBoundaryVal_apply] at h2; dsimp only [G]; linarith))
    (fun hle h ↦ ⟨fun k ↦ isTimeC1On_mono hle (h.1 k), fun k ↦ let ⟨u', hc', hd', hbc, h0⟩ := h.2 k
      ⟨u', fun x hx ↦ (hc' x hx).mono (Ioc_subset_Ioc_right hle), fun x hx t ht ↦
        ⟨(hd' x hx t (Ioc_subset_Ioc_right hle ht)).1.mono (Icc_subset_Icc_right hle),
         (hd' x hx t (Ioc_subset_Ioc_right hle ht)).2⟩,
       fun x hx t ht ↦ hbc x hx t (Icc_subset_Icc_right hle ht), h0⟩⟩)
  exact ⟨u, ⟨hu_reg, hu_deriv, fun k x hx t (ht : 0 ≤ t) ↦ let ⟨un, hsn, heq⟩ := hu_eq ⌊t⌋₊
    (show (fun y ↦ u k y t) = (fun y ↦ un k y t) from funext fun y ↦ heq k y t
      (mem_Icc_floor ht)) ▸ (hsn.2 k).choose_spec.2.2.1 x hx t (mem_Icc_floor ht),
    fun k x ↦ let ⟨u₀, hs0, heq0⟩ := hu_eq 0
      (heq0 k x 0 ⟨le_rfl, by norm_num⟩).symm ▸ (hs0.2 k).choose_spec.2.2.2 x⟩, hord,
    fun w hw hwo ↦ huniq w (fun n ↦ ⟨fun l ↦ isTimeC1On_of_isTimeC1Ici (hw.1 l), fun l ↦
      ⟨_, fun y hy ↦ (hG_cont w (fun j z ↦ (hw.1 j).1 z) l y hy).mono Ioc_subset_Ioi_self,
       fun y hy s hs ↦ ⟨(hw.2.1 l y hy s hs.1).hasDerivWithinAt, by
         simp only [parabolicBoundaryVal_apply, G]; ring⟩,
        fun y hy s hs ↦ hw.2.2.1 l y hy s hs.1, hw.2.2.2 l⟩⟩) hwo⟩

/-- Global existence and uniqueness in `⟨uUnder, uBar⟩` on `V × [0, ∞)` for `\eqref{14}`
obtained by gluing `[0, n + 1]` solutions from `monotone_iterates_whole`. -/
theorem existsUnique_parabolic_whole_global {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) {F : Fin m → V → ℝ → (Fin m → ℝ) → ℝ}
    {inc : Fin m → Finset (Fin m)} {φ : Fin m → V → ℝ} {uBar uUnder : Fin m → V → ℝ → ℝ}
    (hc : ∀ T > 0, IsCoupledUpperLowerWhole D F inc φ T uBar uUnder)
    (hlip : ∀ T > 0, ∃ M : ℝ, IsFieldLipschitzOn Set.univ (Ioc 0 T) F
      (fun k x t ↦ min (uBar k x t) (uUnder k x t))
      (fun k x t ↦ max (uBar k x t) (uUnder k x t)) M)
    (hF_cont : ∀ k, ∀ x : V,
      ContinuousOn (fun p : ℝ × (Fin m → ℝ) ↦ F k x p.1 p.2) (Ici 0 ×ˢ Set.univ)) :
    ∃ u : Fin m → V → ℝ → ℝ,
      IsParabolicWholeSolIci D F φ u ∧
      (∀ k, ∀ x : V, ∀ t ≥ 0, uUnder k x t ≤ u k x t ∧ u k x t ≤ uBar k x t) ∧
      ∀ w : Fin m → V → ℝ → ℝ, IsParabolicWholeSolIci D F φ w →
        (∀ k, ∀ x : V, ∀ t ≥ 0, uUnder k x t ≤ w k x t ∧ w k x t ≤ uBar k x t) →
        ∀ k, ∀ x : V, ∀ t ≥ 0, w k x t = u k x t := by
  let G : Fin m → V → ℝ → (Fin m → V → ℝ) → ℝ := fun k x t z ↦
    D.diff k * wholeLaplacian D k (z k) x + F k x t (fun l ↦ z l x)
  have hG_cont : ∀ u : Fin m → V → ℝ → ℝ, (∀ l (y : V), ContinuousOn (u l y) (Ici 0)) →
      ∀ k, ∀ x ∈ (Set.univ : Set V),
        ContinuousOn (fun t ↦ G k x t (fun l y ↦ u l y t)) (Ioi 0) := by
    intro u hu k x _
    simpa only [G, wholeLaplacian_def] using
      continuousOn_diff_lap_add (D.weight k) (D.meas k) (D.diff k)
        (fun y ↦ (hu k y).mono Ioi_subset_Ici_self) (continuousOn_field_comp (hF_cont k x)
          Ioi_subset_Ici_self fun l ↦ (hu l x).mono Ioi_subset_Ici_self) x
  obtain ⟨u, hu_eq, hu_reg, hu_deriv, hord, huniq⟩ := glue_parabolic_unique_Ici G
    (IsParabolicWholeSol D F φ) uBar uUnder hG_cont
    (fun n ↦ let ⟨_, hM⟩ := hlip ((n : ℝ) + 1) (by positivity)
      let ⟨_, _, u, _, _, h1, h2, h3⟩ := monotone_iterates_whole D
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) (hc ((n : ℝ) + 1) (by positivity)) hM
        (fun k x ↦ (hF_cont k x).mono (prod_mono Icc_subset_Ici_self Subset.rfl)); ⟨u, h1, h2, h3⟩)
    (fun h ↦ h.1) (fun h k x _ t ht ↦ let ⟨_, _, hd, _⟩ := h.2 k; let ⟨h1, h2⟩ := hd x t ht
      h1.congr_deriv (by rw [parabolicWholeVal_apply] at h2; dsimp only [G]; linarith))
    (fun hle h ↦ ⟨fun k ↦ isTimeC1On_mono hle (h.1 k), fun k ↦ let ⟨u', hc', hd', h0⟩ := h.2 k
      ⟨u', fun x ↦ (hc' x).mono (Ioc_subset_Ioc_right hle), fun x t ht ↦
        ⟨(hd' x t (Ioc_subset_Ioc_right hle ht)).1.mono (Icc_subset_Icc_right hle),
         (hd' x t (Ioc_subset_Ioc_right hle ht)).2⟩, h0⟩⟩)
  exact ⟨u, ⟨hu_reg, fun k x ↦ hu_deriv k x (mem_univ x), fun k x ↦
    let ⟨u₀, hs0, heq0⟩ := hu_eq 0
    (heq0 k x 0 ⟨le_rfl, by norm_num⟩).symm ▸ (hs0.2 k).choose_spec.2.2 x⟩, hord,
    fun w hw hwo ↦ huniq w (fun n ↦ ⟨fun l ↦ isTimeC1On_of_isTimeC1Ici (hw.1 l), fun l ↦
      ⟨_, fun y ↦ (hG_cont w (fun j z ↦ (hw.1 j).1 z) l y (mem_univ y)).mono Ioc_subset_Ioi_self,
       fun y s hs ↦ ⟨(hw.2.1 l y s hs.1).hasDerivWithinAt, by
         simp only [parabolicWholeVal_apply, G]; ring⟩, hw.2.2 l⟩⟩) hwo⟩

end Papers.arxiv_2209_13327
