module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sema Kazan, Cumali Yıldırım, "Screen Almost
   Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds", arXiv:2210.04509,
   https://arxiv.org/abs/2210.04509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04509.ExampleAmbient

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Example 1 Lightlike Submanifold Model

Subspace definitions (`ex1RadSub`–`ex1ScreenTransvSub`), nondegeneracy/complement lemmas, and
the `LightlikeSubmanifold` instance `ex1Lightlike` for Example 1 (`arXiv:2210.04509v1`,
`main.tex:485-564`).

## Main declarations

- `Papers.arxiv_2210_04509.ex1Lightlike`: full `LightlikeSubmanifold` structure on
  `ex1LinearMap`.
-/

public section

open Bundle FiberBundle Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

/-- Radical subspace `Sp{F₁, F₂}` of `V7` in Example 1. -/
abbrev ex1RadSub : Submodule ℝ V7 := Submodule.span ℝ {e7 0, e7 1}
/-- Invariant screen subspace `D = Sp{F₅, F₆}` of `V7` in Example 1. -/
abbrev ex1DSub : Submodule ℝ V7 := Submodule.span ℝ {e7 4, e7 5}
/-- Anti-invariant screen subspace `D^* = Sp{F₇}` of `V7` in Example 1. -/
abbrev ex1DstarSub : Submodule ℝ V7 := Submodule.span ℝ {e7 6}
/-- First mixed screen subspace `D₀ = Sp{F₃}` of `V7` in Example 1. -/
abbrev ex1D0Sub : Submodule ℝ V7 := Submodule.span ℝ {e7 2}
/-- Second mixed screen subspace `D₁ = Sp{F₄}` of `V7` in Example 1. -/
abbrev ex1D1Sub : Submodule ℝ V7 := Submodule.span ℝ {e7 3}
/-- Screen subspace `S(TN) = D ⊕ D^* ⊕ (D₀ ⊕ D₁)` of `V7` in Example 1. -/
abbrev ex1ScreenSub : Submodule ℝ V7 := ex1DSub ⊔ ex1DstarSub ⊔ (ex1D0Sub ⊔ ex1D1Sub)
/-- Lightlike transversal subspace `ltr(TN) = Sp{N₁, N₂}` of `V12` in Example 1. -/
abbrev ex1LtrSub : Submodule ℝ V12 := Submodule.span ℝ {ex1N1 0, ex1N2 0}
/-- First mixed transversal subspace `D₂ = Sp{W₁}` of `V12` in Example 1. -/
abbrev ex1D2Sub : Submodule ℝ V12 := Submodule.span ℝ {ex1W1 (Real.pi / 2)}
/-- Second mixed transversal subspace `D₃ = Sp{W₃}` of `V12` in Example 1. -/
abbrev ex1D3Sub : Submodule ℝ V12 := Submodule.span ℝ {ex1W3 (Real.pi / 2) 0}
/-- Anti-invariant transversal subspace `\bar{J}D^* = Sp{W₂}` of `V12` in Example 1. -/
abbrev ex1JDstarSub : Submodule ℝ V12 := Submodule.span ℝ {ex1W2 0}
/-- Screen transversal subspace `S(TN^⊥) = \bar{J}D^* ⊕ (D₂ ⊕ D₃)` of `V12` in Example 1. -/
abbrev ex1ScreenTransvSub : Submodule ℝ V12 := ex1JDstarSub ⊔ (ex1D2Sub ⊔ ex1D3Sub)

theorem ex1_inducedMetric_eq (x : V7) (u v : TangentSpace 𝓘(ℝ, V7) x) :
    PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap x u v =
      indefR12Bilin (ex1LinearMap (tangentV7ToV7 u)) (ex1LinearMap (tangentV7ToV7 v)) := by
  simp only [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply, mfderiv_ex1LinearMap]
  rfl

theorem ex1_ambientMetric_eq (x : V7) (u v : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap x)) :
    indefR12Metric (ex1LinearMap x) u v =
      indefR12Bilin (tangentV12ToV12 u) (tangentV12ToV12 v) := rfl

private theorem tangentV7ToV7_v7ToTangentV7 (x y : V7) :
    tangentV7ToV7 (v7ToTangentV7 x y) = y := rfl

theorem ex1_rad_eq_aux (x : V7) (y : V7) :
    v7ToTangentV7 x y ∈
        PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap x ↔
      y ∈ ex1RadSub := by
  have hiff : v7ToTangentV7 x y ∈
      PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap x ↔
        ∀ v : TangentSpace 𝓘(ℝ, V7) x,
          PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap x
            (v7ToTangentV7 x y) v = 0 :=
    PseudoRiemannian.mem_radicalDistribution_iff _ _ _ _
  rw [hiff]
  constructor
  · intro hortho
    have h2 := hortho (v7ToTangentV7 x (e7 2))
    have h3 := hortho (v7ToTangentV7 x (e7 3))
    have h4 := hortho (v7ToTangentV7 x (e7 4))
    have h5 := hortho (v7ToTangentV7 x (e7 5))
    have h6 := hortho (v7ToTangentV7 x (e7 6))
    rw [ex1_inducedMetric_eq] at h2 h3 h4 h5 h6
    simp only [tangentV7ToV7_v7ToTangentV7] at h2 h3 h4 h5 h6
    rw [ex1LinearMap_apply] at h2 h3 h4 h5 h6
    have h2' : y 2 = 0 := by simpa using h2
    have h3' : y 3 = 0 := by simpa using h3
    have h4' : y 4 = 0 := by simpa using h4
    have h5' : y 5 = 0 := by simpa using h5
    have h6' : y 6 = 0 := by simpa using h6
    have hyeq : y = y 0 • e7 0 + y 1 • e7 1 := by
      ext i; fin_cases i <;> simp [h2', h3', h4', h5', h6']
    rw [hyeq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hy v
    rw [ex1_inducedMetric_eq]
    rw [Submodule.mem_span_pair] at hy
    rcases hy with ⟨a, b, rfl⟩
    change indefR12Bilin (ex1LinearMap (a • e7 0 + b • e7 1))
      (ex1LinearMap (tangentV7ToV7 v)) = 0
    rw [map_add, map_smul, map_smul, ex1LinearMap_e7_0, ex1LinearMap_e7_1, ex1LinearMap_apply]
    simp

theorem ex1_rad_eq :
    PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap =
      fun _ ↦ ex1RadSub := by
  funext x
  ext y
  exact ex1_rad_eq_aux x y

theorem ex1_isCompl_rad_screen : IsCompl ex1RadSub ex1ScreenSub := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro y hy
    rcases Submodule.mem_inf.mp hy with ⟨hr, hs⟩
    rw [Submodule.mem_span_pair] at hr
    rcases hr with ⟨a, b, rfl⟩
    simp only [ex1ScreenSub, ex1DSub, ex1DstarSub, ex1D0Sub, ex1D1Sub] at hs
    rcases Submodule.mem_sup.mp hs with ⟨u12, hu12, u34, hu34, heq⟩
    rcases Submodule.mem_sup.mp hu12 with ⟨ud, hud, uds, huds, rfl⟩
    rw [Submodule.mem_span_pair] at hud
    rcases hud with ⟨c, d, rfl⟩
    rw [Submodule.mem_span_singleton] at huds
    rcases huds with ⟨e, rfl⟩
    rcases Submodule.mem_sup.mp hu34 with ⟨u0, hu0, u1, hu1, rfl⟩
    rw [Submodule.mem_span_singleton] at hu0 hu1
    rcases hu0 with ⟨f, rfl⟩
    rcases hu1 with ⟨g0, rfl⟩
    have ha : (c • e7 4 + d • e7 5 + e • e7 6 + (f • e7 2 + g0 • e7 3)) 0 =
        (a • e7 0 + b • e7 1) 0 := congrFun (congrArg _ heq) 0
    have hb : (c • e7 4 + d • e7 5 + e • e7 6 + (f • e7 2 + g0 • e7 3)) 1 =
        (a • e7 0 + b • e7 1) 1 := congrFun (congrArg _ heq) 1
    simp at ha hb
    simp [← ha, ← hb]
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    have hy : y = (y 0 • e7 0 + y 1 • e7 1) +
        ((y 4 • e7 4 + y 5 • e7 5) + y 6 • e7 6 + (y 2 • e7 2 + y 3 • e7 3)) := by
      ext i; fin_cases i <;> simp
    rw [hy]
    refine Submodule.add_mem_sup
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) ?_
    refine Submodule.add_mem_sup
      (Submodule.add_mem_sup
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

theorem ex1_screen_orth_implies_zero (u : V7) (hu : u ∈ ex1ScreenSub)
    (hortho : ∀ w ∈ ex1ScreenSub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap w) = 0) :
    u = 0 := by
  suffices hcoords : u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0 ∧ u 6 = 0 by
    rcases hcoords with ⟨hu2, hu3, hu4, hu5, hu6⟩
    have hrad : u ∈ ex1RadSub := by
      have hueq : u = u 0 • e7 0 + u 1 • e7 1 := by
        ext i; fin_cases i <;> simp [hu2, hu3, hu4, hu5, hu6]
      rw [hueq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hbot : u ∈ ex1RadSub ⊓ ex1ScreenSub := ⟨hrad, hu⟩
    rw [ex1_isCompl_rad_screen.disjoint.eq_bot, Submodule.mem_bot] at hbot
    exact hbot
  have h2 := hortho (e7 2) (Submodule.mem_sup_right (Submodule.mem_sup_left
    (Submodule.subset_span (by simp))))
  have h3 := hortho (e7 3) (Submodule.mem_sup_right (Submodule.mem_sup_right
    (Submodule.subset_span (by simp))))
  have h4 := hortho (e7 4) (Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.subset_span (by simp))))
  have h5 := hortho (e7 5) (Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.subset_span (by simp))))
  have h6 := hortho (e7 6) (Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.subset_span (by simp))))
  rw [ex1LinearMap_apply, ex1LinearMap_apply] at h2 h3 h4 h5 h6
  have hu2 : u 2 = 0 := by simp at h2; linarith
  have hu3 : u 3 = 0 := by simpa using h3
  have hu4 : u 4 = 0 := by simpa using h4
  have hu5 : u 5 = 0 := by simpa using h5
  have hu6 : u 6 = 0 := by simpa using h6
  exact ⟨hu2, hu3, hu4, hu5, hu6⟩

/-- Helper decomposing any `z : V12` into `dι(T⁷) ⊕ ltr ⊕ S(TN^⊥)` for `ex1LinearMap`. -/
theorem ex1_ambient_decomp (z : V12) :
    z = ex1LinearMap ((WithLp.equiv 2 (Fin 7 → ℝ)).symm
          ![(z 0 + z 10) / 2, (z 1 + z 11) / 2, (z 2 - z 4) / 2,
            -(2 / Real.pi) * z 5, z 6, z 7, z 9]) +
        ((-z 0 + z 10) • ex1N1 0 + (-z 1 + z 11) • ex1N2 0) +
        ((-z 8) • ex1W2 0 + (z 3 • ex1W1 (Real.pi / 2) +
          ((z 2 + z 4) / 2) • ex1W3 (Real.pi / 2) 0)) := by
  ext i; fin_cases i
  all_goals
    rw [ex1LinearMap_apply]
    simp
  all_goals
    field_simp [Real.pi_ne_zero]
  all_goals
    linarith

theorem ex1_screenTransv_orth_implies_zero (u : V12) (hu : u ∈ ex1ScreenTransvSub)
    (hortho : ∀ w ∈ ex1ScreenTransvSub, indefR12Bilin u w = 0) : u = 0 := by
  have hw1 := hortho (ex1W1 (Real.pi / 2))
    (Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span (by simp))))
  have hw2 := hortho (ex1W2 0) (Submodule.mem_sup_left (Submodule.subset_span (by simp)))
  have hw3 := hortho (ex1W3 (Real.pi / 2) 0)
    (Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span (by simp))))
  rcases Submodule.mem_sup.mp hu with ⟨u2, hu2, u34, hu34, rfl⟩
  rw [Submodule.mem_span_singleton] at hu2
  rcases hu2 with ⟨a, rfl⟩
  rcases Submodule.mem_sup.mp hu34 with ⟨u3, hu3, u4, hu4, rfl⟩
  rw [Submodule.mem_span_singleton] at hu3 hu4
  rcases hu3 with ⟨b, rfl⟩
  rcases hu4 with ⟨c, rfl⟩
  simp at hw1 hw2 hw3
  simp [hw1, hw2, hw3]

theorem ex1_normal_eq (z : V12)
    (hz : ∀ v : V7, indefR12Bilin z (ex1LinearMap v) = 0) :
    z ∈ Submodule.map ex1LinearMap.toLinearMap ex1RadSub ⊔ ex1ScreenTransvSub := by
  have h0 : -z 0 + z 10 = 0 := by simpa using hz (e7 0)
  have h1 : -z 1 + z 11 = 0 := by simpa using hz (e7 1)
  have h2 : z 2 - z 4 = 0 := by
    have h : z 2 + -z 4 = 0 := by simpa using hz (e7 2)
    linarith
  have h3 : z 5 = 0 := by simpa using hz (e7 3)
  have h4 : z 6 = 0 := by simpa using hz (e7 4)
  have h5 : z 7 = 0 := by simpa using hz (e7 5)
  have h6 : z 9 = 0 := by simpa using hz (e7 6)
  have hzeq : z = ex1LinearMap (z 0 • e7 0 + z 1 • e7 1) +
      ((-z 8) • ex1W2 0 + (z 3 • ex1W1 (Real.pi / 2) + z 2 • ex1W3 (Real.pi / 2) 0)) := by
    ext i; fin_cases i <;>
      simp [h3, h4, h5, h6] <;>
      linarith
  rw [hzeq]
  refine Submodule.add_mem_sup
    ⟨z 0 • e7 0 + z 1 • e7 1,
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), rfl⟩ ?_
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

theorem ex1_disjoint_tangent_transversal :
    Disjoint (LinearMap.range ex1LinearMap.toLinearMap) (ex1LtrSub ⊔ ex1ScreenTransvSub) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro z hz
  rcases Submodule.mem_inf.mp hz with ⟨⟨y, rfl⟩, htr⟩
  rcases Submodule.mem_sup.mp htr with ⟨nl, hnl, ns, hns, heq⟩
  rw [Submodule.mem_span_pair] at hnl
  rcases hnl with ⟨a, b, rfl⟩
  rcases Submodule.mem_sup.mp hns with ⟨w2, hw2, w34, hw34, rfl⟩
  rw [Submodule.mem_span_singleton] at hw2
  rcases hw2 with ⟨c, rfl⟩
  rcases Submodule.mem_sup.mp hw34 with ⟨w3, hw3, w4, hw4, rfl⟩
  rw [Submodule.mem_span_singleton] at hw3 hw4
  rcases hw3 with ⟨d, rfl⟩
  rcases hw4 with ⟨e, rfl⟩
  have h0 : -(a * 2⁻¹) = y 0 := by
    have h := congrFun (congrArg WithLp.ofLp heq) 0
    change _ = (ex1LinearMap y).ofLp 0 at h; rw [ex1LinearMap_apply] at h
    simpa using h
  have h10 : a * 2⁻¹ = y 0 := by
    have h := congrFun (congrArg WithLp.ofLp heq) 10
    change _ = (ex1LinearMap y).ofLp 10 at h; rw [ex1LinearMap_apply] at h
    simpa using h
  have h1 : -(b * 2⁻¹) = y 1 := by
    have h := congrFun (congrArg WithLp.ofLp heq) 1
    change _ = (ex1LinearMap y).ofLp 1 at h; rw [ex1LinearMap_apply] at h
    simpa using h
  have h11 : b * 2⁻¹ = y 1 := by
    have h := congrFun (congrArg WithLp.ofLp heq) 11
    change _ = (ex1LinearMap y).ofLp 11 at h; rw [ex1LinearMap_apply] at h
    simpa using h
  have h2 : e = y 2 := by
    have h := congrFun (congrArg WithLp.ofLp heq) 2
    change _ = (ex1LinearMap y).ofLp 2 at h; rw [ex1LinearMap_apply] at h
    simpa using h
  have h4 : e = -y 2 := by
    have h := congrFun (congrArg WithLp.ofLp heq) 4
    change _ = (ex1LinearMap y).ofLp 4 at h; rw [ex1LinearMap_apply] at h
    simpa using h
  have h5 : y 3 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp heq) 5
    change _ = (ex1LinearMap y).ofLp 5 at h; rw [ex1LinearMap_apply] at h
    simpa using h
  have h6 : y 4 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp heq) 6
    change _ = (ex1LinearMap y).ofLp 6 at h; rw [ex1LinearMap_apply] at h
    simpa using h.symm
  have h7 : y 5 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp heq) 7
    change _ = (ex1LinearMap y).ofLp 7 at h; rw [ex1LinearMap_apply] at h
    simpa using h.symm
  have h9 : y 6 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp heq) 9
    change _ = (ex1LinearMap y).ofLp 9 at h; rw [ex1LinearMap_apply] at h
    simpa using h.symm
  have hy0 : y 0 = 0 := by linarith
  have hy1 : y 1 = 0 := by linarith
  have hy2 : y 2 = 0 := by linarith
  have hy : y = 0 := by
    ext i; fin_cases i <;> simp [hy0, hy1, hy2, h5, h6, h7, h9]
  rw [hy, map_zero]

/-- Standalone vector-space lemmas for `ex1Lightlike` and `ex1SASI` (avoiding `TangentSpace`
instance mismatches). -/
theorem ex1_screenTransv_le_normal_aux :
    ∀ w ∈ ex1ScreenTransvSub, ∀ v : V7, indefR12Bilin w (ex1LinearMap v) = 0 := by
  intro w hw v
  rcases Submodule.mem_sup.mp hw with ⟨w2, hw2, w34, hw34, rfl⟩
  rw [Submodule.mem_span_singleton] at hw2; rcases hw2 with ⟨a, rfl⟩
  rcases Submodule.mem_sup.mp hw34 with ⟨w3, hw3, w4, hw4, rfl⟩
  rw [Submodule.mem_span_singleton] at hw3 hw4
  rcases hw3 with ⟨b, rfl⟩; rcases hw4 with ⟨c, rfl⟩
  rw [ex1LinearMap_apply]
  simp

theorem ex1_disjoint_rad_screenTransv_aux :
    Disjoint (Submodule.map ex1LinearMap.toLinearMap ex1RadSub) ex1ScreenTransvSub := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro z hz
  rcases Submodule.mem_inf.mp hz with ⟨⟨u, hu, rfl⟩, hst⟩
  change u ∈ Submodule.span ℝ {e7 0, e7 1} at hu
  rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
  rcases Submodule.mem_sup.mp hst with ⟨w2, hw2, w34, hw34, heq⟩
  rw [Submodule.mem_span_singleton] at hw2; rcases hw2 with ⟨c, rfl⟩
  rcases Submodule.mem_sup.mp hw34 with ⟨w3, hw3, w4, hw4, rfl⟩
  rw [Submodule.mem_span_singleton] at hw3 hw4
  rcases hw3 with ⟨d, rfl⟩; rcases hw4 with ⟨e, rfl⟩
  have ha : (c • ex1W2 0 + (d • ex1W1 (Real.pi / 2) + e • ex1W3 (Real.pi / 2) 0)) 0 =
      (ex1LinearMap (a • e7 0 + b • e7 1)) 0 := congrFun (congrArg WithLp.ofLp heq) 0
  have hb : (c • ex1W2 0 + (d • ex1W1 (Real.pi / 2) + e • ex1W3 (Real.pi / 2) 0)) 1 =
      (ex1LinearMap (a • e7 0 + b • e7 1)) 1 := congrFun (congrArg WithLp.ofLp heq) 1
  simp at ha hb
  simp [← ha, ← hb]

theorem ex1_isotropic_ltr_aux :
    ∀ N₁ ∈ ex1LtrSub, ∀ N₂ ∈ ex1LtrSub, indefR12Bilin N₁ N₂ = 0 := by
  intro N₁ h1 N₂ h2
  rw [Submodule.mem_span_pair] at h1 h2
  rcases h1 with ⟨a, b, rfl⟩; rcases h2 with ⟨c, d, rfl⟩
  simp

theorem ex1_ortho_ltr_screen_aux :
    ∀ N₁ ∈ ex1LtrSub, ∀ v ∈ ex1ScreenSub, indefR12Bilin N₁ (ex1LinearMap v) = 0 := by
  intro N₁ h1 v h2
  rw [Submodule.mem_span_pair] at h1; rcases h1 with ⟨a, b, rfl⟩
  rcases Submodule.mem_sup.mp h2 with ⟨u12, hu12, u34, hu34, rfl⟩
  rcases Submodule.mem_sup.mp hu12 with ⟨ud, hud, uds, huds, rfl⟩
  rw [Submodule.mem_span_pair] at hud; rcases hud with ⟨c, d, rfl⟩
  rw [Submodule.mem_span_singleton] at huds; rcases huds with ⟨e, rfl⟩
  rcases Submodule.mem_sup.mp hu34 with ⟨u0, hu0, u1, hu1, rfl⟩
  rw [Submodule.mem_span_singleton] at hu0 hu1
  rcases hu0 with ⟨f, rfl⟩; rcases hu1 with ⟨g0, rfl⟩
  simp

theorem ex1_ortho_ltr_screenTransv_aux :
    ∀ N₁ ∈ ex1LtrSub, ∀ Z ∈ ex1ScreenTransvSub, indefR12Bilin N₁ Z = 0 := by
  intro N₁ h1 Z h2
  rw [Submodule.mem_span_pair] at h1; rcases h1 with ⟨a, b, rfl⟩
  rcases Submodule.mem_sup.mp h2 with ⟨w2, hw2, w34, hw34, rfl⟩
  rw [Submodule.mem_span_singleton] at hw2; rcases hw2 with ⟨c, rfl⟩
  rcases Submodule.mem_sup.mp hw34 with ⟨w3, hw3, w4, hw4, rfl⟩
  rw [Submodule.mem_span_singleton] at hw3 hw4
  rcases hw3 with ⟨d, rfl⟩; rcases hw4 with ⟨e, rfl⟩
  simp

theorem ex1_nondeg_rad_ltr_left_aux :
    ∀ ξ ∈ ex1RadSub, (∀ N₁ ∈ ex1LtrSub, indefR12Bilin (ex1LinearMap ξ) N₁ = 0) → ξ = 0 := by
  intro ξ hξ hortho
  rw [Submodule.mem_span_pair] at hξ; rcases hξ with ⟨a, b, rfl⟩
  have hn1 := hortho (ex1N1 0) (Submodule.subset_span (by simp))
  have hn2 := hortho (ex1N2 0) (Submodule.subset_span (by simp))
  rw [map_add, map_smul, map_smul, ex1LinearMap_e7_0, ex1LinearMap_e7_1] at hn1 hn2
  simp at hn1 hn2
  simp [hn1, hn2]

theorem ex1_nondeg_rad_ltr_right_aux :
    ∀ N₁ ∈ ex1LtrSub, (∀ ξ ∈ ex1RadSub, indefR12Bilin (ex1LinearMap ξ) N₁ = 0) → N₁ = 0 := by
  intro N₁ hN hortho
  rw [Submodule.mem_span_pair] at hN; rcases hN with ⟨a, b, rfl⟩
  have h0 := hortho (e7 0) (Submodule.subset_span (by simp))
  have h1 := hortho (e7 1) (Submodule.subset_span (by simp))
  rw [ex1LinearMap_e7_0] at h0
  rw [ex1LinearMap_e7_1] at h1
  simp at h0 h1
  simp [h0, h1]

theorem ex1_disjoint_ltr_screenTransv_aux :
    Disjoint ex1LtrSub ex1ScreenTransvSub := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro z hz
  rcases Submodule.mem_inf.mp hz with ⟨hl, hs⟩
  rw [Submodule.mem_span_pair] at hl; rcases hl with ⟨a, b, rfl⟩
  rcases Submodule.mem_sup.mp hs with ⟨w2, hw2, w34, hw34, heq⟩
  rw [Submodule.mem_span_singleton] at hw2; rcases hw2 with ⟨c, rfl⟩
  rcases Submodule.mem_sup.mp hw34 with ⟨w3, hw3, w4, hw4, rfl⟩
  rw [Submodule.mem_span_singleton] at hw3 hw4
  rcases hw3 with ⟨d, rfl⟩; rcases hw4 with ⟨e, rfl⟩
  have ha : (c • ex1W2 0 + (d • ex1W1 (Real.pi / 2) + e • ex1W3 (Real.pi / 2) 0)) 0 =
      (a • ex1N1 0 + b • ex1N2 0) 0 := congrFun (congrArg WithLp.ofLp heq) 0
  have hb : (c • ex1W2 0 + (d • ex1W1 (Real.pi / 2) + e • ex1W3 (Real.pi / 2) 0)) 1 =
      (a • ex1N1 0 + b • ex1N2 0) 1 := congrFun (congrArg WithLp.ofLp heq) 1
  simp at ha hb
  simp [ha, hb]

theorem ex1_isCompl_tan_transv_aux :
    IsCompl (LinearMap.range ex1LinearMap.toLinearMap) (ex1LtrSub ⊔ ex1ScreenTransvSub) := by
  refine ⟨ex1_disjoint_tangent_transversal, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro z _
  let y₀ : V7 := (WithLp.equiv 2 (Fin 7 → ℝ)).symm
    ![(z 0 + z 10) / 2, (z 1 + z 11) / 2, (z 2 - z 4) / 2,
      -(2 / Real.pi) * z 5, z 6, z 7, z 9]
  let n₀ : V12 := (-z 0 + z 10) • ex1N1 0 + (-z 1 + z 11) • ex1N2 0
  let s₀ : V12 := (-z 8) • ex1W2 0 + (z 3 • ex1W1 (Real.pi / 2) +
    ((z 2 + z 4) / 2) • ex1W3 (Real.pi / 2) 0)
  have hmem : ex1LinearMap y₀ + (n₀ + s₀) ∈
      LinearMap.range ex1LinearMap.toLinearMap ⊔ (ex1LtrSub ⊔ ex1ScreenTransvSub) := by
    have hy₀ : ex1LinearMap y₀ ∈ LinearMap.range ex1LinearMap.toLinearMap := ⟨y₀, rfl⟩
    refine Submodule.add_mem_sup hy₀ (Submodule.add_mem_sup ?_ ?_)
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have heq : z = ex1LinearMap y₀ + (n₀ + s₀) := by
    rw [ex1_ambient_decomp z, add_assoc]
  rwa [heq]

theorem ex1_nontrivial_rad_aux (x : V7) :
    Nontrivial
      (PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap x) := by
  have hrad :
      PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap x =
        ex1RadSub := congrFun ex1_rad_eq x
  have hmem0 : (e7 0 : V7) ∈ ex1RadSub := Submodule.subset_span (by simp)
  let v₀ : PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap x :=
    ⟨e7 0, hrad.symm ▸ hmem0⟩
  refine ⟨⟨v₀, 0, fun h ↦ ?_⟩⟩
  have hval : (e7 0 : V7) = (0 : V7) := congrArg
    (fun w : PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap x ↦
      (w.1 : V7)) h
  have h0 : (e7 0 : V7) 0 = (0 : V7) 0 := congrFun (congrArg WithLp.ofLp hval) 0
  simp at h0

/-- Full `LightlikeSubmanifold` structure on the Example 1 tangent immersion `ex1LinearMap`. -/
@[expose] def ex1Lightlike :
    PseudoRiemannian.LightlikeSubmanifold (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap where
  isImmersion := ex1LinearMap_isImmersion
  screen _ := ex1ScreenSub
  screenTransversal _ := ex1ScreenTransvSub
  lightlikeTransversal _ := ex1LtrSub
  nontrivial_rad x := ex1_nontrivial_rad_aux x
  isCompl_rad_screen x := (congrFun ex1_rad_eq x).symm ▸ ex1_isCompl_rad_screen
  nondegenerate_screen x :=
    ⟨fun u hortho ↦ Subtype.ext (ex1_screen_orth_implies_zero u.1 u.2 fun w hw ↦ by
        have h := hortho ⟨w, hw⟩
        change PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7))
          indefR12Metric ex1LinearMap x u.1 w = 0 at h
        rw [ex1_inducedMetric_eq x u.1 w] at h
        exact h),
      fun u hortho ↦ Subtype.ext (ex1_screen_orth_implies_zero u.1 u.2 fun w hw ↦ by
        have h := hortho ⟨w, hw⟩
        change PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7))
          indefR12Metric ex1LinearMap x w u.1 = 0 at h
        rw [ex1_inducedMetric_eq x w u.1] at h
        rwa [indefR12Bilin_symm] at h)⟩
  screenTransversal_le_normal x w hw v := by
    rw [ex1_ambientMetric_eq x w (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x v),
      mfderiv_ex1LinearMap]
    exact ex1_screenTransv_le_normal_aux w hw v
  disjoint_rad_screenTransversal x := by
    simp only [mfderiv_ex1LinearMap]
    exact (congrFun ex1_rad_eq x).symm ▸ ex1_disjoint_rad_screenTransv_aux
  sup_rad_screenTransversal_eq_normal x := by
    have hrad :
        PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap x =
          ex1RadSub := congrFun ex1_rad_eq x
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩ v
      have hu1 : (u : TangentSpace 𝓘(ℝ, V7) x) ∈
          PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric ex1LinearMap x := hu
      rw [hrad] at hu1
      let u₀ : V7 := u
      have hu' : u₀ ∈ ex1RadSub := hu1
      rw [ex1_ambientMetric_eq x _ (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x v),
        mfderiv_ex1LinearMap]
      obtain ⟨a, b, hEq⟩ := Submodule.mem_span_pair.mp hu'
      change indefR12Bilin (ex1LinearMap u₀) (ex1LinearMap (tangentV7ToV7 v)) = 0
      rw [← hEq, map_add, map_smul, map_smul, ex1LinearMap_e7_0, ex1LinearMap_e7_1,
        ex1LinearMap_apply]
      simp
    · intro w hw v
      rw [ex1_ambientMetric_eq x w (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x v),
        mfderiv_ex1LinearMap]
      exact ex1_screenTransv_le_normal_aux w hw v
    · intro z hz
      rw [PseudoRiemannian.mem_normalSubspace_iff] at hz
      have hmem := ex1_normal_eq z fun v ↦ by
        have hv := hz v
        rw [ex1_ambientMetric_eq x z (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x v),
          mfderiv_ex1LinearMap] at hv
        exact hv
      rw [mfderiv_ex1LinearMap, hrad]
      exact hmem
  nondegenerate_screenTransversal x :=
    ⟨fun u hortho ↦ Subtype.ext (ex1_screenTransv_orth_implies_zero u.1 u.2 fun w hw ↦ by
        have h := hortho ⟨w, hw⟩
        change indefR12Metric (ex1LinearMap x) u.1 w = 0 at h
        rw [ex1_ambientMetric_eq x u.1 w] at h
        exact h),
      fun u hortho ↦ Subtype.ext (ex1_screenTransv_orth_implies_zero u.1 u.2 fun w hw ↦ by
        have h := hortho ⟨w, hw⟩
        change indefR12Metric (ex1LinearMap x) w u.1 = 0 at h
        rw [ex1_ambientMetric_eq x w u.1] at h
        exact (indefR12Bilin_symm (u.1 : V12) w).trans h)⟩
  isotropic_ltr x {N₁ N₂} h1 h2 := by
    rw [ex1_ambientMetric_eq x N₁ N₂]
    exact ex1_isotropic_ltr_aux N₁ h1 N₂ h2
  ortho_ltr_screen x {N₁} h1 {v} h2 := by
    rw [ex1_ambientMetric_eq x N₁ (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x v),
      mfderiv_ex1LinearMap]
    exact ex1_ortho_ltr_screen_aux N₁ h1 v h2
  ortho_ltr_screenTransversal x {N₁ Z} h1 h2 := by
    rw [ex1_ambientMetric_eq x N₁ Z]
    exact ex1_ortho_ltr_screenTransv_aux N₁ h1 Z h2
  nondegenerate_rad_ltr_left x {ξ} hξ hortho :=
    ex1_nondeg_rad_ltr_left_aux ξ ((congrFun ex1_rad_eq x) ▸ hξ) fun N₁ hN₁ ↦ by
      have h := hortho N₁ hN₁
      rw [ex1_ambientMetric_eq x (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x ξ) N₁,
        mfderiv_ex1LinearMap] at h
      exact h
  nondegenerate_rad_ltr_right x {N₁} hN hortho :=
    ex1_nondeg_rad_ltr_right_aux N₁ hN fun ξ hξ ↦ by
      have h := hortho ξ ((congrFun ex1_rad_eq x).symm ▸ hξ)
      rw [ex1_ambientMetric_eq x (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x ξ) N₁,
        mfderiv_ex1LinearMap] at h
      exact h
  disjoint_ltr_screenTransversal _ := ex1_disjoint_ltr_screenTransv_aux
  isCompl_tangent_transversal _ := by
    simp only [mfderiv_ex1LinearMap]
    exact ex1_isCompl_tan_transv_aux

@[simp] theorem ex1Lightlike_screenTransversal (x : V7) :
    ex1Lightlike.screenTransversal x = ex1ScreenTransvSub := rfl

end Papers.arxiv_2210_04509
