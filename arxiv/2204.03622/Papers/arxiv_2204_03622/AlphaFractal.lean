module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import Papers.arxiv_2204_03622.GraphDimension

import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2204_03622.PeanoCurve

/-!
# Complex-Valued Fractal Interpolation, `α`-Fractal Functions, and Space-Filling Graphs

Formalizes complex-valued fractal interpolation functions (FIFs), Navascués-type complex-valued
`α`-fractal perturbations `f^α`, and both Peano's (imported from `PeanoCurve.lean`) and Hilbert's
`1/2`-Hölder space-filling curves witnessing the failure of the real `2 - σ` graph dimension upper
bound for complex-valued Hölder functions from Sections 2.2, 2.3, and 3 of Verma, Priyadarshi, and
Verma (`arXiv:2204.03622v1`).

## Main declarations

- `Dynamics.IsFIFCompatible`, `Dynamics.complexFIFSkewMap`, `Dynamics.complexFIF`,
  `Dynamics.continuous_complexFIF`, `Dynamics.complexFIF_node`,
  `Dynamics.complexFIF_eq_on_subinterval`, `Dynamics.complexFIF_subMap`,
  `Dynamics.eqOn_complexFIF_iff`, `Dynamics.iUnion_complexFIFSkewMap_graphOn`,
  `Dynamics.attractor_complexFIF_eq`, `Dynamics.affineComplexFIF`: general and affine
  complex-valued fractal interpolation functions and graph attractor invariance.
- `Dynamics.supNormOn`, `Dynamics.alphaSupNorm`, `Dynamics.IsAlphaFractalData`,
  `Dynamics.IsAlphaFractalData.alphaSupNorm_lt_one`, `Dynamics.alphaFractalVertical`,
  `Dynamics.alphaFractalIFSMap`, `Dynamics.alphaFractalSupBound`, `Dynamics.alphaFractal`,
  `Dynamics.alphaFractal_node`, `Dynamics.alphaFractal_fifSubMap`,
  `Dynamics.alphaFractal_eq_on_subinterval`, `Dynamics.re_alphaFractal_eq_on_subinterval`,
  `Dynamics.im_alphaFractal_eq_on_subinterval`, `Dynamics.eqOn_alphaFractal_iff`,
  `Dynamics.iUnion_alphaFractalIFSMap_graphOn`, `Dynamics.norm_alphaFractal_sub_germ_le`,
  `Dynamics.norm_alphaFractal_le_supBound`, `Dynamics.supNormOn_alphaFractal_le`,
  `Dynamics.exists_isAlphaFractalData_nontrivial`: complex-valued `α`-fractal functions,
  real/imaginary splittings, uniform norm bounds, and nontrivial witness.
- `Complex.hilbertQuadMap`, `Complex.hilbertPairCurve`, `Complex.image_hilbertPairCurve_Icc`,
  `Complex.holderOnWith_hilbertPairCurve`, `Complex.exists_holderOnWith_hilbertPairCurve`,
  `Complex.dimH_Icc_zero_one_prod`, `Complex.hilbertComplexCurve`,
  `Complex.holderOnWith_hilbertComplexCurve`, `Complex.two_le_dimH_graphOn_hilbertComplexCurve`,
  `Complex.exists_halfHolder_complex_dimH_graphOn_ge_two`,
  `Complex.exists_halfHolder_complex_two_sub_lt_dimH_graphOn`: Hilbert's `1/2`-Hölder space-filling
  curve together with Remark 3.6 witnesses proved via Peano's curve (`Complex.peanoComplexCurve`,
  `Complex.exists_peano_halfHolder_remark` in `PeanoCurve.lean`).

## Source correspondence

Formalizes `arXiv:2204.03622v1` (`main.tex`, lines 179–218, 336–340, and 478–484):
- Section 2.2 (lines 179–193): `Dynamics.IsFIFCompatible`, `Dynamics.complexFIF`,
  `Dynamics.complexFIF_node`, `Dynamics.complexFIF_eq_on_subinterval`,
  `Dynamics.eqOn_complexFIF_iff`, `Dynamics.iUnion_complexFIFSkewMap_graphOn`,
  `Dynamics.attractor_complexFIF_eq`, `Dynamics.affineComplexFIF`.
- Section 2.3 (lines 194–218) and Section 3 (lines 478–484): `Dynamics.supNormOn`,
  `Dynamics.alphaSupNorm`, `Dynamics.IsAlphaFractalData`, `Dynamics.alphaFractalVertical`,
  `Dynamics.alphaFractalIFSMap`, `Dynamics.alphaFractalSupBound`, `Dynamics.alphaFractal`,
  `Dynamics.alphaFractal_node`, `Dynamics.alphaFractal_fifSubMap`,
  `Dynamics.alphaFractal_eq_on_subinterval`, `Dynamics.re_alphaFractal_eq_on_subinterval`,
  `Dynamics.im_alphaFractal_eq_on_subinterval`, `Dynamics.eqOn_alphaFractal_iff`,
  `Dynamics.iUnion_alphaFractalIFSMap_graphOn`, `Dynamics.norm_alphaFractal_sub_germ_le`,
  `Dynamics.norm_alphaFractal_le_supBound`, `Dynamics.supNormOn_alphaFractal_le`,
  `Dynamics.exists_isAlphaFractalData_nontrivial`.
- Section 3, Remark 3.6 (lines 336–338): `Complex.peanoComplexCurve` and
  `Complex.exists_peano_halfHolder_remark` (from `PeanoCurve.lean`),
  `Complex.exists_halfHolder_complex_dimH_graphOn_ge_two`, and
  `Complex.exists_halfHolder_complex_two_sub_lt_dimH_graphOn` (alongside the Hilbert curve
  declarations `Complex.hilbertPairCurve`, `Complex.image_hilbertPairCurve_Icc`,
  `Complex.exists_holderOnWith_hilbertPairCurve`, `Complex.dimH_Icc_zero_one_prod`).

## Formalization Notes

- In Section 2.3, equation `(2.2)` (`arXiv:2204.03622v1`, `main.tex` line 214),
  the quantifier writes `∀ t ∈ J, k ∈ T` where `∀ t ∈ J_k, k ∈ T` is required so that `P_k⁻¹(t)`
  lies in `J` (matching `t ∈ J_k` on lines 191, 427, and 484); see
  `Dynamics.alphaFractal_eq_on_subinterval` and `Dynamics.alphaFractal_fifSubMap`.
-/

public section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2204_03622

/-! ### 1. Banach Fixed-Point Engine and Complex-Valued Fractal Interpolation Functions -/

namespace Dynamics

open _root_.Dynamics

section FIFCompatibilityAndEngine

variable {M : ℕ} {E : Type*}

/-- Compatibility and vertical-contractivity conditions for a normed-space fractal interpolation
system over nodes `x : Fin (M + 1) → ℝ`, values `y : Fin (M + 1) → E`, homeomorphic subinterval
maps `P Pinv : Fin M → ℝ → ℝ`, vertical couplings `Ψ : Fin M → ℝ × E → E`, and contraction
factors `τ : Fin M → ℝ`. -/
@[expose] def IsFIFCompatible [NormedAddCommGroup E] (x : Fin (M + 1) → ℝ) (y : Fin (M + 1) → E)
    (P Pinv : Fin M → ℝ → ℝ) (Ψ : Fin M → ℝ × E → E) (τ : Fin M → ℝ) : Prop :=
  StrictMono x ∧ (∀ k : Fin M, ContinuousOn (P k) (Icc (x 0) (x (Fin.last M)))) ∧
    (∀ k : Fin M, ContinuousOn (Pinv k) (Icc (x k.castSucc) (x k.succ))) ∧
    (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), Pinv k (P k t) = t) ∧
    (∀ k : Fin M, ∀ u ∈ Icc (x k.castSucc) (x k.succ), P k (Pinv k u) = u) ∧
    (∀ k : Fin M, P k (x 0) = x k.castSucc) ∧ (∀ k : Fin M, P k (x (Fin.last M)) = x k.succ) ∧
    (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), P k t ∈ Icc (x k.castSucc) (x k.succ)) ∧
    (∀ k : Fin M, ∀ u ∈ Icc (x k.castSucc) (x k.succ), Pinv k u ∈ Icc (x 0) (x (Fin.last M))) ∧
    (∀ k : Fin M, ContinuousOn (Ψ k) (Icc (x 0) (x (Fin.last M)) ×ˢ univ)) ∧
    (∀ k : Fin M, 0 ≤ τ k) ∧ (∀ k : Fin M, τ k < 1) ∧
    (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), ∀ z₁ z₂ : E,
      ‖Ψ k (t, z₁) - Ψ k (t, z₂)‖ ≤ τ k * ‖z₁ - z₂‖) ∧
    (∀ k : Fin M, Ψ k (x 0, y 0) = y k.castSucc) ∧
    (∀ k : Fin M, Ψ k (x (Fin.last M), y (Fin.last M)) = y k.succ)
theorem isFIFCompatible_def [NormedAddCommGroup E] (x : Fin (M + 1) → ℝ) (y : Fin (M + 1) → E)
    (P Pinv : Fin M → ℝ → ℝ) (Ψ : Fin M → ℝ × E → E) (τ : Fin M → ℝ) :
    IsFIFCompatible x y P Pinv Ψ τ =
      (StrictMono x ∧ (∀ k : Fin M, ContinuousOn (P k) (Icc (x 0) (x (Fin.last M)))) ∧
        (∀ k : Fin M, ContinuousOn (Pinv k) (Icc (x k.castSucc) (x k.succ))) ∧
        (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), Pinv k (P k t) = t) ∧
        (∀ k : Fin M, ∀ u ∈ Icc (x k.castSucc) (x k.succ), P k (Pinv k u) = u) ∧
        (∀ k : Fin M, P k (x 0) = x k.castSucc) ∧
        (∀ k : Fin M, P k (x (Fin.last M)) = x k.succ) ∧
        (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), P k t ∈ Icc (x k.castSucc) (x k.succ)) ∧
        (∀ k : Fin M, ∀ u ∈ Icc (x k.castSucc) (x k.succ),
          Pinv k u ∈ Icc (x 0) (x (Fin.last M))) ∧
        (∀ k : Fin M, ContinuousOn (Ψ k) (Icc (x 0) (x (Fin.last M)) ×ˢ univ)) ∧
        (∀ k : Fin M, 0 ≤ τ k) ∧ (∀ k : Fin M, τ k < 1) ∧
        (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), ∀ z₁ z₂ : E,
          ‖Ψ k (t, z₁) - Ψ k (t, z₂)‖ ≤ τ k * ‖z₁ - z₂‖) ∧
        (∀ k : Fin M, Ψ k (x 0, y 0) = y k.castSucc) ∧
        (∀ k : Fin M, Ψ k (x (Fin.last M), y (Fin.last M)) = y k.succ)) := rfl
@[simp, grind =] theorem isFIFCompatible_iff [NormedAddCommGroup E] {x : Fin (M + 1) → ℝ}
    {y : Fin (M + 1) → E} {P Pinv : Fin M → ℝ → ℝ} {Ψ : Fin M → ℝ × E → E} {τ : Fin M → ℝ} :
    IsFIFCompatible x y P Pinv Ψ τ ↔
      StrictMono x ∧ (∀ k : Fin M, ContinuousOn (P k) (Icc (x 0) (x (Fin.last M)))) ∧
        (∀ k : Fin M, ContinuousOn (Pinv k) (Icc (x k.castSucc) (x k.succ))) ∧
        (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), Pinv k (P k t) = t) ∧
        (∀ k : Fin M, ∀ u ∈ Icc (x k.castSucc) (x k.succ), P k (Pinv k u) = u) ∧
        (∀ k : Fin M, P k (x 0) = x k.castSucc) ∧
        (∀ k : Fin M, P k (x (Fin.last M)) = x k.succ) ∧
        (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), P k t ∈ Icc (x k.castSucc) (x k.succ)) ∧
        (∀ k : Fin M, ∀ u ∈ Icc (x k.castSucc) (x k.succ),
          Pinv k u ∈ Icc (x 0) (x (Fin.last M))) ∧
        (∀ k : Fin M, ContinuousOn (Ψ k) (Icc (x 0) (x (Fin.last M)) ×ˢ univ)) ∧
        (∀ k : Fin M, 0 ≤ τ k) ∧ (∀ k : Fin M, τ k < 1) ∧
        (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), ∀ z₁ z₂ : E,
          ‖Ψ k (t, z₁) - Ψ k (t, z₂)‖ ≤ τ k * ‖z₁ - z₂‖) ∧
        (∀ k : Fin M, Ψ k (x 0, y 0) = y k.castSucc) ∧
        (∀ k : Fin M, Ψ k (x (Fin.last M), y (Fin.last M)) = y k.succ) := Iff.rfl

private def clampNodeIcc (x : Fin (M + 1) → ℝ) (hx : StrictMono x) (t : ℝ) :
    Icc (x 0) (x (Fin.last M)) :=
  ⟨min (max t (x 0)) (x (Fin.last M)),
    le_min (le_max_right t (x 0)) (hx.monotone (Fin.zero_le _)), min_le_right _ _⟩
private lemma continuous_clampNodeIcc (x : Fin (M + 1) → ℝ) (hx : StrictMono x) :
    Continuous (clampNodeIcc x hx) :=
  ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
private lemma clampNodeIcc_of_mem {x : Fin (M + 1) → ℝ} (hx : StrictMono x) {t : ℝ}
    (ht : t ∈ Icc (x 0) (x (Fin.last M))) : clampNodeIcc x hx t = ⟨t, ht⟩ := by
  ext; simp [clampNodeIcc, max_eq_left ht.1, min_eq_left ht.2]
private def endpointInterpSet [TopologicalSpace E] (x : Fin (M + 1) → ℝ) (hx : StrictMono x)
    (y : Fin (M + 1) → E) : Set C(Icc (x 0) (x (Fin.last M)), E) :=
  {g | g ⟨x 0, left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))⟩ = y 0 ∧
    g ⟨x (Fin.last M), right_mem_Icc.mpr (hx.monotone (Fin.zero_le _))⟩ = y (Fin.last M)}
private lemma isClosed_endpointInterpSet [MetricSpace E] (x : Fin (M + 1) → ℝ) (hx : StrictMono x)
    (y : Fin (M + 1) → E) : IsClosed (endpointInterpSet x hx y) := by
  let p₀ : Icc (x 0) (x (Fin.last M)) := ⟨x 0, left_mem_Icc.mpr (hx.monotone (Fin.zero_le _))⟩
  let pM : Icc (x 0) (x (Fin.last M)) :=
    ⟨x (Fin.last M), right_mem_Icc.mpr (hx.monotone (Fin.zero_le _))⟩
  have heval (p : Icc (x 0) (x (Fin.last M))) :
      Continuous (fun g : C(Icc (x 0) (x (Fin.last M)), E) ↦ g p) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      simpa only [NNReal.coe_one, one_mul] using
        ContinuousMap.dist_apply_le_dist (f := f) (g := g) p).continuous
  have heq : endpointInterpSet x hx y =
      {g : C(Icc (x 0) (x (Fin.last M)), E) | g p₀ = y 0} ∩
        {g : C(Icc (x 0) (x (Fin.last M)), E) | g pM = y (Fin.last M)} := rfl
  rw [heq]
  exact (isClosed_eq (heval p₀) continuous_const).inter (isClosed_eq (heval pM) continuous_const)
private instance completeSpace_endpointInterpSet [MetricSpace E] [CompleteSpace E]
    (x : Fin (M + 1) → ℝ) (hx : StrictMono x) (y : Fin (M + 1) → E) :
    CompleteSpace (endpointInterpSet x hx y) :=
  (isClosed_endpointInterpSet x hx y).completeSpace_coe
private lemma nonempty_endpointInterpSet [NeZero M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin (M + 1) → ℝ) (hx : StrictMono x) (y : Fin (M + 1) → E) :
    Nonempty (endpointInterpSet x hx y) := by
  have hne : x (Fin.last M) - x 0 ≠ 0 := (sub_pos.mpr (hx (Fin.lt_def.mpr (NeZero.pos M)))).ne'
  let g₀ : C(Icc (x 0) (x (Fin.last M)), E) :=
    ⟨fun t ↦ y 0 + ((t.1 - x 0) / (x (Fin.last M) - x 0)) • (y (Fin.last M) - y 0), by fun_prop⟩
  exact ⟨⟨g₀, by simp [g₀], by simp [g₀, div_self hne]⟩⟩

section NormedEngine

variable [NormedAddCommGroup E] {x : Fin (M + 1) → ℝ} {y : Fin (M + 1) → E}
  {P Pinv : Fin M → ℝ → ℝ} {Ψ : Fin M → ℝ × E → E} {τ : Fin M → ℝ}

private lemma pinv_castSucc_eq (h : IsFIFCompatible x y P Pinv Ψ τ) (k : Fin M) :
    Pinv k (x k.castSucc) = x 0 := by
  rw [← h.2.2.2.2.2.1 k, h.2.2.2.1 k (x 0) (left_mem_Icc.mpr (h.1.monotone (Fin.zero_le _)))]
private lemma pinv_succ_eq (h : IsFIFCompatible x y P Pinv Ψ τ) (k : Fin M) :
    Pinv k (x k.succ) = x (Fin.last M) := by
  rw [← h.2.2.2.2.2.2.1 k,
    h.2.2.2.1 k (x (Fin.last M)) (right_mem_Icc.mpr (h.1.monotone (Fin.zero_le _)))]
private noncomputable def generalFIFBranch (h : IsFIFCompatible x y P Pinv Ψ τ)
    (g : endpointInterpSet x h.1 y) (k : Fin M) (u : ℝ) : E :=
  Ψ k (Pinv k u, g.1 (clampNodeIcc x h.1 (Pinv k u)))
private lemma generalFIFBranch_castSucc (h : IsFIFCompatible x y P Pinv Ψ τ)
    (g : endpointInterpSet x h.1 y) (k : Fin M) :
    generalFIFBranch h g k (x k.castSucc) = y k.castSucc := by
  have hx0 : x 0 ∈ Icc (x 0) (x (Fin.last M)) := left_mem_Icc.mpr (h.1.monotone (Fin.zero_le _))
  simp only [generalFIFBranch, pinv_castSucc_eq h k, clampNodeIcc_of_mem h.1 hx0, g.2.1]
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
private lemma generalFIFBranch_succ (h : IsFIFCompatible x y P Pinv Ψ τ)
    (g : endpointInterpSet x h.1 y) (k : Fin M) :
    generalFIFBranch h g k (x k.succ) = y k.succ := by
  have hxM : x (Fin.last M) ∈ Icc (x 0) (x (Fin.last M)) :=
    right_mem_Icc.mpr (h.1.monotone (Fin.zero_le _))
  simp only [generalFIFBranch, pinv_succ_eq h k, clampNodeIcc_of_mem h.1 hxM, g.2.2]
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k
private lemma generalFIFBranch_overlap (h : IsFIFCompatible x y P Pinv Ψ τ)
    (g : endpointInterpSet x h.1 y) {i j : Fin M} {u : ℝ}
    (hi : u ∈ Icc (x i.castSucc) (x i.succ)) (hj : u ∈ Icc (x j.castSucc) (x j.succ)) :
    generalFIFBranch h g i u = generalFIFBranch h g j u := by
  have hlt {a b : Fin M} (hab : a < b) (ha : u ∈ Icc (x a.castSucc) (x a.succ))
      (hb : u ∈ Icc (x b.castSucc) (x b.succ)) :
      generalFIFBranch h g a u = generalFIFBranch h g b u := by
    have hxa_le : x a.succ ≤ x b.castSucc := h.1.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hab
    have hua : u = x a.succ := le_antisymm ha.2 (hxa_le.trans hb.1)
    have hub : u = x b.castSucc := le_antisymm (ha.2.trans hxa_le) hb.1
    rw [hua, generalFIFBranch_succ h g a, h.1.injective (hua.symm.trans hub),
      ← generalFIFBranch_castSucc h g b, ← hub]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij hi hj
  · rfl
  · exact (hlt hji hj hi).symm
private lemma continuousOn_generalFIFBranch (h : IsFIFCompatible x y P Pinv Ψ τ)
    (g : endpointInterpSet x h.1 y) (k : Fin M) :
    ContinuousOn (generalFIFBranch h g k) (Icc (x k.castSucc) (x k.succ)) :=
  (h.2.2.2.2.2.2.2.2.2.1 k).comp
    ((h.2.2.1 k).prodMk
      ((g.1.continuous.comp (continuous_clampNodeIcc x h.1)).comp_continuousOn (h.2.2.1 k)))
    fun u hu ↦ ⟨h.2.2.2.2.2.2.2.2.1 k u hu, trivial⟩

section NeZeroEngine

variable [NeZero M] (h : IsFIFCompatible x y P Pinv Ψ τ)

private noncomputable def generalFIFOpr (g : endpointInterpSet x h.1 y) :
    endpointInterpSet x h.1 y := by
  let S : Fin M → Set ℝ := fun k ↦ Icc (x k.castSucc) (x k.succ)
  let glued : ℝ → E :=
    Set.piecewiseCover S (generalFIFBranch h g) (fun u ↦ g.1 (clampNodeIcc x h.1 u))
  have hcont : ContinuousOn glued (Icc (x 0) (x (Fin.last M))) := by
    rw [← iUnion_Icc_eq_Icc h.1.monotone]
    exact Set.continuousOn_piecewiseCover_iUnion (fun _ ↦ isClosed_Icc)
      (fun _ _ _ hi hj ↦ generalFIFBranch_overlap h g hi hj) (continuousOn_generalFIFBranch h g)
  let k₀ : Fin M := ⟨0, NeZero.pos M⟩
  have hk₀ : k₀.castSucc = 0 := rfl
  have hmem₀ : x 0 ∈ S k₀ := ⟨by rw [hk₀], (h.1 k₀.castSucc_lt_succ).le⟩
  have hgl0 : glued (x 0) = y 0 :=
    (Set.piecewiseCover_of_mem (S := S) (g := generalFIFBranch h g)
      (fun _ _ _ hi hj ↦ generalFIFBranch_overlap h g hi hj) hmem₀).trans
      (by rw [← hk₀, generalFIFBranch_castSucc h g k₀])
  let kL : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
  have hkL : kL.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
  have hmemL : x (Fin.last M) ∈ S kL := ⟨hkL ▸ (h.1 kL.castSucc_lt_succ).le, by rw [hkL]⟩
  have hglM : glued (x (Fin.last M)) = y (Fin.last M) :=
    (Set.piecewiseCover_of_mem (S := S) (g := generalFIFBranch h g)
      (fun _ _ _ hi hj ↦ generalFIFBranch_overlap h g hi hj) hmemL).trans
      (by rw [← hkL, generalFIFBranch_succ h g kL])
  exact ⟨⟨(Icc (x 0) (x (Fin.last M))).domRestrict glued,
    continuousOn_iff_continuous_domRestrict.mp hcont⟩, hgl0, hglM⟩
private lemma generalFIFOpr_apply_of_mem (g : endpointInterpSet x h.1 y) {k : Fin M} {u : ℝ}
    (hu : u ∈ Icc (x k.castSucc) (x k.succ)) (huJ : u ∈ Icc (x 0) (x (Fin.last M))) :
    (generalFIFOpr h g).1 ⟨u, huJ⟩ =
      Ψ k (Pinv k u, g.1 ⟨Pinv k u, h.2.2.2.2.2.2.2.2.1 k u hu⟩) := by
  let S : Fin M → Set ℝ := fun j ↦ Icc (x j.castSucc) (x j.succ)
  change Set.piecewiseCover S (generalFIFBranch h g) (fun v ↦ g.1 (clampNodeIcc x h.1 v)) u = _
  rw [Set.piecewiseCover_of_mem (S := S) (g := generalFIFBranch h g)
    (fun _ _ _ hi hj ↦ generalFIFBranch_overlap h g hi hj) hu]
  simp only [generalFIFBranch, clampNodeIcc_of_mem h.1 (h.2.2.2.2.2.2.2.2.1 k u hu)]
private lemma contractingWith_generalFIFOpr :
    ContractingWith (Finset.univ.sup fun k : Fin M ↦ Real.toNNReal (τ k)) (generalFIFOpr h) := by
  let τMax : ℝ≥0 := Finset.univ.sup fun k : Fin M ↦ Real.toNNReal (τ k)
  refine ⟨(Finset.sup_lt_iff zero_lt_one).mpr fun k _ ↦
      Real.toNNReal_lt_one.mpr (h.2.2.2.2.2.2.2.2.2.2.2.1 k),
    LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  refine (ContinuousMap.dist_le (mul_nonneg τMax.coe_nonneg dist_nonneg)).mpr fun u ↦ ?_
  have hu_cov : u.1 ∈ ⋃ k : Fin M, Icc (x k.castSucc) (x k.succ) := by
    rw [iUnion_Icc_eq_Icc h.1.monotone]; exact u.2
  obtain ⟨k, hk⟩ := mem_iUnion.mp hu_cov
  have ht : Pinv k u.1 ∈ Icc (x 0) (x (Fin.last M)) := h.2.2.2.2.2.2.2.2.1 k u.1 hk
  rw [generalFIFOpr_apply_of_mem h g₁ hk u.2, generalFIFOpr_apply_of_mem h g₂ hk u.2, dist_eq_norm]
  have hle : Real.toNNReal (τ k) ≤ τMax :=
    Finset.le_sup (f := fun j : Fin M ↦ Real.toNNReal (τ j)) (Finset.mem_univ k)
  have hτk_le : τ k ≤ (τMax : ℝ) :=
    (le_max_left (τ k) 0).trans
      ((Real.coe_toNNReal' (τ k)).symm.trans_le (NNReal.coe_le_coe.mpr hle))
  calc
    ‖Ψ k (Pinv k u.1, g₁.1 ⟨Pinv k u.1, ht⟩) - Ψ k (Pinv k u.1, g₂.1 ⟨Pinv k u.1, ht⟩)‖
        ≤ τ k * ‖g₁.1 ⟨Pinv k u.1, ht⟩ - g₂.1 ⟨Pinv k u.1, ht⟩‖ :=
      h.2.2.2.2.2.2.2.2.2.2.2.2.1 k (Pinv k u.1) ht _ _
    _ ≤ τ k * dist g₁.1 g₂.1 := by
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _)
        (h.2.2.2.2.2.2.2.2.2.2.1 k)
    _ ≤ (τMax : ℝ) * dist g₁.1 g₂.1 := mul_le_mul_of_nonneg_right hτk_le dist_nonneg

section CompleteEngine

variable [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable def generalFIFFixedPoint : endpointInterpSet x h.1 y :=
  let : Nonempty (endpointInterpSet x h.1 y) := nonempty_endpointInterpSet x h.1 y
  ContractingWith.fixedPoint (generalFIFOpr h) (contractingWith_generalFIFOpr h)
private noncomputable def generalFIF (t : ℝ) : E :=
  (generalFIFFixedPoint h).1 (clampNodeIcc x h.1 t)
private lemma continuous_generalFIF : Continuous (generalFIF h) :=
  (generalFIFFixedPoint h).1.continuous.comp (continuous_clampNodeIcc x h.1)
private lemma generalFIF_of_mem {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    generalFIF h t = (generalFIFFixedPoint h).1 ⟨t, ht⟩ := by
  simp only [generalFIF, clampNodeIcc_of_mem h.1 ht]
private lemma generalFIF_eq_on_subinterval (k : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x k.castSucc) (x k.succ)) :
    generalFIF h u = Ψ k (Pinv k u, generalFIF h (Pinv k u)) := by
  have huJ : u ∈ Icc (x 0) (x (Fin.last M)) :=
    ⟨(h.1.monotone (Fin.zero_le _)).trans hu.1, hu.2.trans (h.1.monotone (Fin.le_last _))⟩
  have hfix : generalFIFOpr h (generalFIFFixedPoint h) = generalFIFFixedPoint h :=
    let : Nonempty (endpointInterpSet x h.1 y) := nonempty_endpointInterpSet x h.1 y
    ContractingWith.fixedPoint_isFixedPt (contractingWith_generalFIFOpr h)
  have hfix_pt := congrArg (fun f ↦ f.1 ⟨u, huJ⟩) hfix
  rw [generalFIF_of_mem h huJ, generalFIF_of_mem h (h.2.2.2.2.2.2.2.2.1 k u hu), ← hfix_pt,
    generalFIFOpr_apply_of_mem h (generalFIFFixedPoint h) hu huJ]
private lemma generalFIF_subMap (k : Fin M) {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    generalFIF h (P k t) = Ψ k (t, generalFIF h t) := by
  rw [generalFIF_eq_on_subinterval h k (h.2.2.2.2.2.2.2.1 k t ht), h.2.2.2.1 k t ht]
private lemma generalFIF_node (n : Fin (M + 1)) : generalFIF h (x n) = y n := by
  have hx0 : x 0 ∈ Icc (x 0) (x (Fin.last M)) := left_mem_Icc.mpr (h.1.monotone (Fin.zero_le _))
  have hxM : x (Fin.last M) ∈ Icc (x 0) (x (Fin.last M)) :=
    right_mem_Icc.mpr (h.1.monotone (Fin.zero_le _))
  refine n.lastCases ?_ fun k ↦ ?_
  · rw [generalFIF_of_mem h hxM]; exact (generalFIFFixedPoint h).2.2
  · rw [← h.2.2.2.2.2.1 k, generalFIF_subMap h k hx0, generalFIF_of_mem h hx0,
      (generalFIFFixedPoint h).2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k]
private lemma eqOn_generalFIF_of_subMap_eq {g : ℝ → E}
    (hg : ContinuousOn g (Icc (x 0) (x (Fin.last M))))
    (hfunc : ∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), g (P k t) = Ψ k (t, g t)) :
    EqOn g (generalFIF h) (Icc (x 0) (x (Fin.last M))) := by
  have hx0 : x 0 ∈ Icc (x 0) (x (Fin.last M)) := left_mem_Icc.mpr (h.1.monotone (Fin.zero_le _))
  have hxM : x (Fin.last M) ∈ Icc (x 0) (x (Fin.last M)) :=
    right_mem_Icc.mpr (h.1.monotone (Fin.zero_le _))
  have hcontr_eq {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) {k : Fin M} {z₁ z₂ : E}
      (hz₁ : z₁ = Ψ k (t, z₁)) (hz₂ : z₂ = Ψ k (t, z₂)) : z₁ = z₂ := by
    have hnorm : ‖z₁ - z₂‖ ≤ τ k * ‖z₁ - z₂‖ :=
      (by rw [← hz₁, ← hz₂] : ‖z₁ - z₂‖ = ‖Ψ k (t, z₁) - Ψ k (t, z₂)‖).trans_le
        (h.2.2.2.2.2.2.2.2.2.2.2.2.1 k t ht z₁ z₂)
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (by nlinarith [h.2.2.2.2.2.2.2.2.2.2.2.1 k, norm_nonneg (z₁ - z₂)]))
  let k₀ : Fin M := ⟨0, NeZero.pos M⟩
  have hk₀ : k₀.castSucc = 0 := rfl
  have hg0 : g (x 0) = y 0 := hcontr_eq hx0
    (by simpa [h.2.2.2.2.2.1 k₀, hk₀] using hfunc k₀ (x 0) hx0)
    (by simpa [hk₀] using (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k₀).symm)
  let kL : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
  have hkL : kL.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
  have hgM : g (x (Fin.last M)) = y (Fin.last M) := hcontr_eq hxM
    (by simpa [h.2.2.2.2.2.2.1 kL, hkL] using hfunc kL (x (Fin.last M)) hxM)
    (by simpa [hkL] using (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 kL).symm)
  let gElt : endpointInterpSet x h.1 y :=
    ⟨⟨(Icc (x 0) (x (Fin.last M))).domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩,
      hg0, hgM⟩
  have hg_fix : generalFIFOpr h gElt = gElt := by
    ext u
    have hu_cov : u.1 ∈ ⋃ k : Fin M, Icc (x k.castSucc) (x k.succ) := by
      rw [iUnion_Icc_eq_Icc h.1.monotone]; exact u.2
    obtain ⟨k, hk⟩ := mem_iUnion.mp hu_cov
    rw [generalFIFOpr_apply_of_mem h gElt hk u.2]
    change Ψ k (Pinv k u.1, g (Pinv k u.1)) = g u.1
    rw [← hfunc k (Pinv k u.1) (h.2.2.2.2.2.2.2.2.1 k u.1 hk), h.2.2.2.2.1 k u.1 hk]
  have hg_eq : gElt = generalFIFFixedPoint h :=
    let : Nonempty (endpointInterpSet x h.1 y) := nonempty_endpointInterpSet x h.1 y
    ContractingWith.fixedPoint_unique (contractingWith_generalFIFOpr h) hg_fix
  intro t ht; rw [generalFIF_of_mem h ht, ← hg_eq]; rfl

end CompleteEngine

end NeZeroEngine

end NormedEngine

end FIFCompatibilityAndEngine

section ComplexFIF

variable {M : ℕ}

/-- Skew-product IFS map `W_k(t, z) = (P_k(t), Ψ_k(t, z))` on `ℝ × ℂ`. -/
@[expose] def complexFIFSkewMap (P : Fin M → ℝ → ℝ) (Ψ : Fin M → ℝ × ℂ → ℂ) (k : Fin M)
    (p : ℝ × ℂ) : ℝ × ℂ := (P k p.1, Ψ k p)
theorem complexFIFSkewMap_def (P : Fin M → ℝ → ℝ) (Ψ : Fin M → ℝ × ℂ → ℂ) (k : Fin M) :
    complexFIFSkewMap P Ψ k = fun p ↦ (P k p.1, Ψ k p) := rfl
@[simp, grind =] theorem complexFIFSkewMap_apply (P : Fin M → ℝ → ℝ) (Ψ : Fin M → ℝ × ℂ → ℂ)
    (k : Fin M) (p : ℝ × ℂ) : complexFIFSkewMap P Ψ k p = (P k p.1, Ψ k p) := rfl

section GeneralComplexFIF

variable [NeZero M] {x : Fin (M + 1) → ℝ} {y : Fin (M + 1) → ℂ}
  {P Pinv : Fin M → ℝ → ℝ} {Ψ : Fin M → ℝ × ℂ → ℂ} {τ : Fin M → ℝ}
  (h : IsFIFCompatible x y P Pinv Ψ τ)

/-- Complex-valued fractal interpolation function constructed via Banach's fixed-point theorem on
`C([x₀, x_M], ℂ)` and clamped outside `[x₀, x_M]`. -/
noncomputable def complexFIF (t : ℝ) : ℂ := generalFIF h t
/-- Global continuity of `Dynamics.complexFIF` on `ℝ`. -/
@[fun_prop] theorem continuous_complexFIF : Continuous (complexFIF h) := continuous_generalFIF h
/-- Continuity of `Dynamics.complexFIF` on `[x₀, x_M]`. -/
theorem continuousOn_complexFIF : ContinuousOn (complexFIF h) (Icc (x 0) (x (Fin.last M))) :=
  (continuous_complexFIF h).continuousOn
/-- Node interpolation: `complexFIF h (x n) = y n` for every `n : Fin (M + 1)`. -/
@[simp] theorem complexFIF_node (n : Fin (M + 1)) : complexFIF h (x n) = y n := generalFIF_node h n
/-- Subinterval self-referential equation on `[x_k, x_{k+1}]`. -/
theorem complexFIF_eq_on_subinterval (k : Fin M) {u : ℝ} (hu : u ∈ Icc (x k.castSucc) (x k.succ)) :
    complexFIF h u = Ψ k (Pinv k u, complexFIF h (Pinv k u)) :=
  generalFIF_eq_on_subinterval h k hu
/-- Domain self-referential equation on `[x₀, x_M]`. -/
theorem complexFIF_subMap (k : Fin M) {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    complexFIF h (P k t) = Ψ k (t, complexFIF h t) := generalFIF_subMap h k ht
/-- Uniqueness characterization of `Dynamics.complexFIF` on `[x₀, x_M]`. -/
theorem eqOn_complexFIF_iff {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (x 0) (x (Fin.last M)))) :
    EqOn g (complexFIF h) (Icc (x 0) (x (Fin.last M))) ↔
      ∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), g (P k t) = Ψ k (t, g t) := by
  refine ⟨fun heq k t ht ↦ ?_, eqOn_generalFIF_of_subMap_eq h hg⟩
  have hPt : P k t ∈ Icc (x 0) (x (Fin.last M)) :=
    ⟨(h.1.monotone (Fin.zero_le _)).trans (h.2.2.2.2.2.2.2.1 k t ht).1,
      (h.2.2.2.2.2.2.2.1 k t ht).2.trans (h.1.monotone (Fin.le_last _))⟩
  rw [heq hPt, heq ht, complexFIF_subMap h k ht]
/-- Graph invariance of `Set.graphOn (complexFIF h) [x₀, x_M]` under `p ↦ (P k p.1, Ψ k p)`. -/
theorem iUnion_complexFIFSkewMap_graphOn :
    (⋃ k : Fin M,
        (fun p : ℝ × ℂ ↦ (P k p.1, Ψ k p)) ''
          Set.graphOn (complexFIF h) (Icc (x 0) (x (Fin.last M)))) =
      Set.graphOn (complexFIF h) (Icc (x 0) (x (Fin.last M))) := by
  refine Subset.antisymm (iUnion_subset fun k ↦ ?_) ?_
  · rintro _ ⟨p, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨P k s, ⟨(h.1.monotone (Fin.zero_le _)).trans (h.2.2.2.2.2.2.2.1 k s hs).1,
      (h.2.2.2.2.2.2.2.1 k s hs).2.trans (h.1.monotone (Fin.le_last _))⟩,
      Prod.ext rfl (complexFIF_subMap h k hs)⟩
  · rintro p ⟨s, hs, rfl⟩
    have hs_cov : s ∈ ⋃ k : Fin M, Icc (x k.castSucc) (x k.succ) := by
      rw [iUnion_Icc_eq_Icc h.1.monotone]; exact hs
    obtain ⟨k, hk⟩ := mem_iUnion.mp hs_cov
    exact mem_iUnion.mpr ⟨k, (Pinv k s, complexFIF h (Pinv k s)),
      ⟨Pinv k s, h.2.2.2.2.2.2.2.2.1 k s hk, rfl⟩,
      Prod.ext (h.2.2.2.2.1 k s hk) (complexFIF_eq_on_subinterval h k hk).symm⟩
/-- Nonempty compact graph of `Dynamics.complexFIF` over `[x₀, x_M]` in `ℝ × ℂ`. -/
@[expose] noncomputable def complexFIFGraphCompacts : NonemptyCompacts (ℝ × ℂ) :=
  ⟨⟨Set.graphOn (complexFIF h) (Icc (x 0) (x (Fin.last M))),
      isCompact_Icc.image (continuous_id.prodMk (continuous_complexFIF h))⟩,
    (nonempty_Icc.mpr (h.1.monotone (Fin.zero_le _))).image fun t ↦ (t, complexFIF h t)⟩
@[simp, norm_cast, grind =] theorem coe_complexFIFGraphCompacts :
    (complexFIFGraphCompacts h : Set (ℝ × ℂ)) =
      Set.graphOn (complexFIF h) (Icc (x 0) (x (Fin.last M))) := rfl
/-- Whenever a hyperbolic IFS `w` on `ℝ × ℂ` agrees pointwise with `complexFIFSkewMap P Ψ`, its
unique compact attractor equals `complexFIFGraphCompacts h`. -/
theorem complexFIFGraphCompacts_eq_attractor {w : Fin M → ℝ × ℂ → ℝ × ℂ}
    (hw_eq : ∀ k p, w k p = complexFIFSkewMap P Ψ k p) (hw : IsHyperbolicIFS w) :
    complexFIFGraphCompacts h = hw.attractor := by
  let : Nonempty (Fin M) := ⟨⟨0, NeZero.pos M⟩⟩
  refine eq_attractor_of_iUnion_image_eq hw ?_
  have himg (k : Fin M) : w k '' Set.graphOn (complexFIF h) (Icc (x 0) (x (Fin.last M))) =
      (fun p : ℝ × ℂ ↦ (P k p.1, Ψ k p)) ''
        Set.graphOn (complexFIF h) (Icc (x 0) (x (Fin.last M))) :=
    image_congr fun p _ ↦ hw_eq k p
  simp_rw [coe_complexFIFGraphCompacts, himg]; exact iUnion_complexFIFSkewMap_graphOn h
/-- When `fun k p ↦ (P k p.1, Ψ k p)` forms a hyperbolic IFS on `ℝ × ℂ`, its Hutchinson attractor
coincides with `Set.graphOn (complexFIF h) [x₀, x_M]`. -/
theorem attractor_complexFIF_eq
    (hw : IsHyperbolicIFS (fun (k : Fin M) (p : ℝ × ℂ) ↦ (P k p.1, Ψ k p))) :
    (hw.attractor : Set (ℝ × ℂ)) = Set.graphOn (complexFIF h) (Icc (x 0) (x (Fin.last M))) :=
  congrArg SetLike.coe (complexFIFGraphCompacts_eq_attractor h (fun _ _ ↦ rfl) hw).symm

end GeneralComplexFIF

section AffineComplexFIF

variable {x : Fin (M + 1) → ℝ} {y : Fin (M + 1) → ℂ} {α : Fin M → ℂ} {q : Fin M → ℝ → ℂ}

private lemma fifSubInvMap_mem_node_Icc (hx : StrictMono x) (k : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x k.castSucc) (x k.succ)) :
    fifSubInvMap x k u ∈ Icc (x 0) (x (Fin.last M)) := by
  rw [← image_fifSubMap_Icc hx k] at hu
  rcases hu with ⟨t, ht, rfl⟩; rwa [fifSubInvMap_fifSubMap hx k t]
/-- Affine-vertical compatibility for `P_k = fifSubMap x k` and `Ψ_k(t, z) = α_k z + q_k(t)`. -/
theorem isFIFCompatible_affine (hx : StrictMono x) (hα : ∀ k : Fin M, ‖α k‖ < 1)
    (hq : ∀ k : Fin M, ContinuousOn (q k) (Icc (x 0) (x (Fin.last M))))
    (hq0 : ∀ k : Fin M, q k (x 0) = y k.castSucc - α k * y 0)
    (hqM : ∀ k : Fin M, q k (x (Fin.last M)) = y k.succ - α k * y (Fin.last M)) :
    IsFIFCompatible x y (fifSubMap x) (fifSubInvMap x)
      (fun k p ↦ α k * p.2 + q k p.1) (fun k ↦ ‖α k‖) := by
  refine ⟨hx, fun k ↦ (continuous_fifSubMap x k).continuousOn,
    fun k ↦ (continuous_fifSubInvMap x k).continuousOn,
    fun k t _ ↦ fifSubInvMap_fifSubMap hx k t, fun k u _ ↦ fifSubMap_fifSubInvMap hx k u,
    fifSubMap_zero x, fifSubMap_last hx,
    fun k t ht ↦ (image_fifSubMap_Icc hx k) ▸ mem_image_of_mem _ ht, fifSubInvMap_mem_node_Icc hx,
    fun k ↦ (continuousOn_const.mul continuousOn_snd).add
      ((hq k).comp continuousOn_fst fun _ hp ↦ hp.1),
    fun k ↦ norm_nonneg (α k), hα, fun k _ _ z₁ z₂ ↦ ?_,
    fun k ↦ by dsimp only; rw [hq0 k]; ring, fun k ↦ by dsimp only; rw [hqM k]; ring⟩
  dsimp only; rw [show (α k * z₁ + q k _) - (α k * z₂ + q k _) = α k * (z₁ - z₂) by ring, norm_mul]

section AffineDefs

variable [NeZero M] (hx : StrictMono x) (hα : ∀ k : Fin M, ‖α k‖ < 1)
  (hq : ∀ k : Fin M, ContinuousOn (q k) (Icc (x 0) (x (Fin.last M))))
  (hq0 : ∀ k : Fin M, q k (x 0) = y k.castSucc - α k * y 0)
  (hqM : ∀ k : Fin M, q k (x (Fin.last M)) = y k.succ - α k * y (Fin.last M))

/-- Affine-vertical complex fractal interpolation function. -/
@[expose] noncomputable def affineComplexFIF : ℝ → ℂ :=
  complexFIF (isFIFCompatible_affine hx hα hq hq0 hqM)
theorem affineComplexFIF_def :
    affineComplexFIF hx hα hq hq0 hqM = complexFIF (isFIFCompatible_affine hx hα hq hq0 hqM) := rfl
/-- Global continuity of `Dynamics.affineComplexFIF`. -/
@[fun_prop] theorem continuous_affineComplexFIF :
    Continuous (affineComplexFIF hx hα hq hq0 hqM) := continuous_complexFIF _
/-- Node interpolation for `Dynamics.affineComplexFIF`. -/
@[simp] theorem affineComplexFIF_node (n : Fin (M + 1)) :
    affineComplexFIF hx hα hq hq0 hqM (x n) = y n := complexFIF_node _ n
/-- Self-referential equation `h(u) = α_k h(P_k⁻¹(u)) + q_k(P_k⁻¹(u))` on `[x_k, x_{k+1}]`. -/
theorem affineComplexFIF_eq_on_subinterval (k : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x k.castSucc) (x k.succ)) :
    affineComplexFIF hx hα hq hq0 hqM u =
      α k * affineComplexFIF hx hα hq hq0 hqM (fifSubInvMap x k u) + q k (fifSubInvMap x k u) :=
  complexFIF_eq_on_subinterval _ k hu

end AffineDefs

end AffineComplexFIF

end ComplexFIF

/-! ### 2. Complex-Valued `α`-Fractal Functions -/

section AlphaFractal

/-- Supremum norm `‖g‖_∞ := sup {‖g t‖ : t ∈ s}` of `g : ℝ → ℂ` over `s ⊆ ℝ`. -/
@[expose] noncomputable def supNormOn (s : Set ℝ) (g : ℝ → ℂ) : ℝ := sSup ((fun t ↦ ‖g t‖) '' s)
theorem supNormOn_def (s : Set ℝ) (g : ℝ → ℂ) : supNormOn s g = sSup ((fun t ↦ ‖g t‖) '' s) := rfl
/-- Pointwise bound `‖g t‖ ≤ supNormOn s g` on a compact set `s` for continuous `g`. -/
theorem norm_le_supNormOn {s : Set ℝ} {g : ℝ → ℂ} {t : ℝ} (hs : IsCompact s)
    (hg : ContinuousOn g s) (ht : t ∈ s) : ‖g t‖ ≤ supNormOn s g :=
  le_csSup (hs.image_of_continuousOn hg.norm).bddAbove (mem_image_of_mem _ ht)
/-- Nonnegativity of `Dynamics.supNormOn` on a nonempty compact set `s` for continuous `g`. -/
theorem supNormOn_nonneg {s : Set ℝ} {g : ℝ → ℂ} (hs : IsCompact s) (hne : s.Nonempty)
    (hg : ContinuousOn g s) : 0 ≤ supNormOn s g :=
  let ⟨t, ht⟩ := hne; (norm_nonneg (g t)).trans (norm_le_supNormOn hs hg ht)
/-- Least-upper-bound characterization of `Dynamics.supNormOn` on a nonempty compact set `s`. -/
theorem supNormOn_le_iff {s : Set ℝ} {g : ℝ → ℂ} {C : ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    (hg : ContinuousOn g s) : supNormOn s g ≤ C ↔ ∀ t ∈ s, ‖g t‖ ≤ C := by
  rw [supNormOn_def, csSup_le_iff (hs.image_of_continuousOn hg.norm).bddAbove (hne.image _),
    forall_mem_image]
/-- Maximum scaling supremum norm `‖α‖_∞ := max_{k ∈ Fin M} ‖α_k‖_∞` over `[x₀, x_M]`. -/
@[expose] noncomputable def alphaSupNorm {M : ℕ} (x : Fin (M + 1) → ℝ) (α : Fin M → ℝ → ℂ) : ℝ :=
  ↑(Finset.univ.sup fun k : Fin M ↦ Real.toNNReal (supNormOn (Icc (x 0) (x (Fin.last M))) (α k)))
theorem alphaSupNorm_def {M : ℕ} (x : Fin (M + 1) → ℝ) (α : Fin M → ℝ → ℂ) :
    alphaSupNorm x α =
      ↑(Finset.univ.sup fun k : Fin M ↦
        Real.toNNReal (supNormOn (Icc (x 0) (x (Fin.last M))) (α k))) := rfl
/-- `Dynamics.alphaSupNorm` is always nonnegative. -/
theorem alphaSupNorm_nonneg {M : ℕ} (x : Fin (M + 1) → ℝ) (α : Fin M → ℝ → ℂ) :
    0 ≤ alphaSupNorm x α := NNReal.coe_nonneg _
/-- Each component supremum norm `supNormOn [x₀, x_M] (α k)` is bounded by `alphaSupNorm x α`. -/
theorem supNormOn_le_alphaSupNorm {M : ℕ} (x : Fin (M + 1) → ℝ) (α : Fin M → ℝ → ℂ) (k : Fin M) :
    supNormOn (Icc (x 0) (x (Fin.last M))) (α k) ≤ alphaSupNorm x α := by
  rw [alphaSupNorm_def]
  have hle := Finset.le_sup (f := fun j : Fin M ↦
    Real.toNNReal (supNormOn (Icc (x 0) (x (Fin.last M))) (α j))) (Finset.mem_univ k)
  exact (le_max_left _ 0).trans ((Real.coe_toNNReal' _).symm.trans_le (NNReal.coe_le_coe.mpr hle))
/-- Pointwise bound `‖α k t‖ ≤ alphaSupNorm x α` for continuous scaling functions on `[x₀, x_M]`. -/
theorem norm_alpha_le_alphaSupNorm {M : ℕ} {x : Fin (M + 1) → ℝ} {α : Fin M → ℝ → ℂ}
    (hα : ∀ k : Fin M, ContinuousOn (α k) (Icc (x 0) (x (Fin.last M)))) (k : Fin M) {t : ℝ}
    (ht : t ∈ Icc (x 0) (x (Fin.last M))) : ‖α k t‖ ≤ alphaSupNorm x α :=
  (norm_le_supNormOn isCompact_Icc (hα k) ht).trans (supNormOn_le_alphaSupNorm x α k)
/-- Standing assumptions for a complex-valued `α`-fractal function on `J = [x₀, x_M]`. -/
@[expose] def IsAlphaFractalData {M : ℕ} (x : Fin (M + 1) → ℝ) (f b : ℝ → ℂ)
    (α : Fin M → ℝ → ℂ) : Prop :=
  StrictMono x ∧ ContinuousOn f (Icc (x 0) (x (Fin.last M))) ∧
    ContinuousOn b (Icc (x 0) (x (Fin.last M))) ∧ b (x 0) = f (x 0) ∧
    b (x (Fin.last M)) = f (x (Fin.last M)) ∧
    (∀ k : Fin M, ContinuousOn (α k) (Icc (x 0) (x (Fin.last M)))) ∧
    (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), ‖α k t‖ < 1)
theorem isAlphaFractalData_def {M : ℕ} (x : Fin (M + 1) → ℝ) (f b : ℝ → ℂ) (α : Fin M → ℝ → ℂ) :
    IsAlphaFractalData x f b α =
      (StrictMono x ∧ ContinuousOn f (Icc (x 0) (x (Fin.last M))) ∧
        ContinuousOn b (Icc (x 0) (x (Fin.last M))) ∧ b (x 0) = f (x 0) ∧
        b (x (Fin.last M)) = f (x (Fin.last M)) ∧
        (∀ k : Fin M, ContinuousOn (α k) (Icc (x 0) (x (Fin.last M)))) ∧
        (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), ‖α k t‖ < 1)) := rfl
@[simp, grind =] theorem isAlphaFractalData_iff {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} :
    IsAlphaFractalData x f b α ↔
      StrictMono x ∧ ContinuousOn f (Icc (x 0) (x (Fin.last M))) ∧
        ContinuousOn b (Icc (x 0) (x (Fin.last M))) ∧ b (x 0) = f (x 0) ∧
        b (x (Fin.last M)) = f (x (Fin.last M)) ∧
        (∀ k : Fin M, ContinuousOn (α k) (Icc (x 0) (x (Fin.last M)))) ∧
        (∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), ‖α k t‖ < 1) := Iff.rfl

namespace IsAlphaFractalData

variable {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ}

theorem strictMono (h : IsAlphaFractalData x f b α) : StrictMono x := h.1
theorem continuousOn_germ (h : IsAlphaFractalData x f b α) :
    ContinuousOn f (Icc (x 0) (x (Fin.last M))) := h.2.1
theorem continuousOn_base (h : IsAlphaFractalData x f b α) :
    ContinuousOn b (Icc (x 0) (x (Fin.last M))) := h.2.2.1
theorem base_first (h : IsAlphaFractalData x f b α) : b (x 0) = f (x 0) := h.2.2.2.1
theorem base_last (h : IsAlphaFractalData x f b α) :
    b (x (Fin.last M)) = f (x (Fin.last M)) := h.2.2.2.2.1
theorem continuousOn_scale (h : IsAlphaFractalData x f b α) (k : Fin M) :
    ContinuousOn (α k) (Icc (x 0) (x (Fin.last M))) := h.2.2.2.2.2.1 k
theorem norm_scale_lt_one (h : IsAlphaFractalData x f b α) (k : Fin M) {t : ℝ}
    (ht : t ∈ Icc (x 0) (x (Fin.last M))) : ‖α k t‖ < 1 := h.2.2.2.2.2.2 k t ht
/-- Pointwise strict contractivity `‖α_k(t)‖ < 1` on `[x₀, x_M]` implies `alphaSupNorm x α < 1`. -/
theorem alphaSupNorm_lt_one (h : IsAlphaFractalData x f b α) : alphaSupNorm x α < 1 := by
  have hne : (Icc (x 0) (x (Fin.last M))).Nonempty :=
    nonempty_Icc.mpr (h.strictMono.monotone (Fin.zero_le _))
  rw [alphaSupNorm_def, ← NNReal.coe_one, NNReal.coe_lt_coe, Finset.sup_lt_iff zero_lt_one]
  intro k _
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (h.continuousOn_scale k).norm
  have hsup_le : supNormOn (Icc (x 0) (x (Fin.last M))) (α k) ≤ ‖α k t₀‖ :=
    (supNormOn_le_iff isCompact_Icc hne (h.continuousOn_scale k)).mpr fun _ ht ↦ hmax ht
  exact Real.toNNReal_lt_one.mpr (hsup_le.trans_lt (h.norm_scale_lt_one k ht₀))

end IsAlphaFractalData

/-- Vertical coupling `Ψ_k(t, z) = α_k(t) z + f(P_k(t)) - α_k(t) b(t)` of `f^α`. -/
@[expose] noncomputable def alphaFractalVertical {M : ℕ} (x : Fin (M + 1) → ℝ) (f b : ℝ → ℂ)
    (α : Fin M → ℝ → ℂ) (k : Fin M) (t : ℝ) (z : ℂ) : ℂ :=
  α k t * z + f (fifSubMap x k t) - α k t * b t
theorem alphaFractalVertical_def {M : ℕ} (x : Fin (M + 1) → ℝ) (f b : ℝ → ℂ)
    (α : Fin M → ℝ → ℂ) (k : Fin M) :
    alphaFractalVertical x f b α k = fun t z ↦ α k t * z + f (fifSubMap x k t) - α k t * b t := rfl
@[simp, grind =] theorem alphaFractalVertical_apply {M : ℕ} (x : Fin (M + 1) → ℝ) (f b : ℝ → ℂ)
    (α : Fin M → ℝ → ℂ) (k : Fin M) (t : ℝ) (z : ℂ) :
    alphaFractalVertical x f b α k t z = α k t * z + f (fifSubMap x k t) - α k t * b t := rfl
/-- Skew-product IFS map `W_k(t, z)` on `ℝ × ℂ` associated with `f^α`. -/
@[expose] noncomputable def alphaFractalIFSMap {M : ℕ} (x : Fin (M + 1) → ℝ) (f b : ℝ → ℂ)
    (α : Fin M → ℝ → ℂ) (k : Fin M) (p : ℝ × ℂ) : ℝ × ℂ :=
  (fifSubMap x k p.1, alphaFractalVertical x f b α k p.1 p.2)
theorem alphaFractalIFSMap_def {M : ℕ} (x : Fin (M + 1) → ℝ) (f b : ℝ → ℂ)
    (α : Fin M → ℝ → ℂ) (k : Fin M) :
    alphaFractalIFSMap x f b α k =
      fun p ↦ (fifSubMap x k p.1, alphaFractalVertical x f b α k p.1 p.2) := rfl
@[simp, grind =] theorem alphaFractalIFSMap_apply {M : ℕ} (x : Fin (M + 1) → ℝ) (f b : ℝ → ℂ)
    (α : Fin M → ℝ → ℂ) (k : Fin M) (p : ℝ × ℂ) :
    alphaFractalIFSMap x f b α k p =
      (fifSubMap x k p.1, alphaFractalVertical x f b α k p.1 p.2) := rfl
/-- Under `StrictMono x`, each `alphaFractalIFSMap x f b α k` maps `[x₀, x_M] × ℂ` into itself. -/
theorem mapsTo_alphaFractalIFSMap {M : ℕ} {x : Fin (M + 1) → ℝ} (hx : StrictMono x) (f b : ℝ → ℂ)
    (α : Fin M → ℝ → ℂ) (k : Fin M) :
    MapsTo (alphaFractalIFSMap x f b α k) (Icc (x 0) (x (Fin.last M)) ×ˢ univ)
      (Icc (x 0) (x (Fin.last M)) ×ˢ univ) := by
  rintro ⟨t, _⟩ ⟨ht, _⟩
  have hmem : fifSubMap x k t ∈ Icc (x k.castSucc) (x k.succ) :=
    (image_fifSubMap_Icc hx k) ▸ mem_image_of_mem _ ht
  exact ⟨⟨(hx.monotone (Fin.zero_le _)).trans hmem.1, hmem.2.trans (hx.monotone (Fin.le_last _))⟩,
    trivial⟩
/-- Uniform supremum norm upper bound `M := ‖f‖_∞ + (‖α‖_∞ / (1 - ‖α‖_∞)) ‖f - b‖_∞` for `f^α`. -/
@[expose] noncomputable def alphaFractalSupBound {M : ℕ} (x : Fin (M + 1) → ℝ) (f b : ℝ → ℂ)
    (α : Fin M → ℝ → ℂ) : ℝ :=
  supNormOn (Icc (x 0) (x (Fin.last M))) f +
    alphaSupNorm x α / (1 - alphaSupNorm x α) *
      supNormOn (Icc (x 0) (x (Fin.last M))) (f - b)
theorem alphaFractalSupBound_def {M : ℕ} (x : Fin (M + 1) → ℝ) (f b : ℝ → ℂ)
    (α : Fin M → ℝ → ℂ) :
    alphaFractalSupBound x f b α =
      supNormOn (Icc (x 0) (x (Fin.last M))) f +
        alphaSupNorm x α / (1 - alphaSupNorm x α) *
          supNormOn (Icc (x 0) (x (Fin.last M))) (f - b) := rfl
/-- Bridge from `Dynamics.IsAlphaFractalData` to `Dynamics.IsFIFCompatible`. -/
theorem IsAlphaFractalData.isFIFCompatible {M : ℕ} {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ}
    {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α) :
    IsFIFCompatible x (fun n ↦ f (x n)) (fifSubMap x) (fifSubInvMap x)
      (fun k p ↦ alphaFractalVertical x f b α k p.1 p.2) (fun _ ↦ alphaSupNorm x α) := by
  have hsub_mem (k : Fin M) {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
      fifSubMap x k t ∈ Icc (x 0) (x (Fin.last M)) := by
    have hm : fifSubMap x k t ∈ Icc (x k.castSucc) (x k.succ) :=
      (image_fifSubMap_Icc h.strictMono k) ▸ mem_image_of_mem _ ht
    exact ⟨(h.strictMono.monotone (Fin.zero_le _)).trans hm.1,
      hm.2.trans (h.strictMono.monotone (Fin.le_last _))⟩
  refine ⟨h.strictMono, fun k ↦ (continuous_fifSubMap x k).continuousOn,
    fun k ↦ (continuous_fifSubInvMap x k).continuousOn,
    fun k t _ ↦ fifSubInvMap_fifSubMap h.strictMono k t,
    fun k u _ ↦ fifSubMap_fifSubInvMap h.strictMono k u,
    fifSubMap_zero x, fifSubMap_last h.strictMono,
    fun k t ht ↦ (image_fifSubMap_Icc h.strictMono k) ▸ mem_image_of_mem _ ht,
    fifSubInvMap_mem_node_Icc h.strictMono,
    fun k ↦ ?_, fun _ ↦ alphaSupNorm_nonneg x α, fun _ ↦ h.alphaSupNorm_lt_one,
    fun k t ht z₁ z₂ ↦ ?_, fun k ↦ by simp [alphaFractalVertical_apply, h.base_first],
    fun k ↦ by simp [alphaFractalVertical_apply, h.base_last, fifSubMap_last h.strictMono]⟩
  · have hα_c : ContinuousOn (fun p : ℝ × ℂ ↦ α k p.1) (Icc (x 0) (x (Fin.last M)) ×ˢ univ) :=
      (h.continuousOn_scale k).comp continuousOn_fst fun _ hp ↦ hp.1
    have hf_c : ContinuousOn (fun p : ℝ × ℂ ↦ f (fifSubMap x k p.1))
        (Icc (x 0) (x (Fin.last M)) ×ˢ univ) :=
      h.continuousOn_germ.comp
        ((continuous_fifSubMap x k).continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1)
        fun _ hp ↦ hsub_mem k hp.1
    exact ((hα_c.mul continuousOn_snd).add hf_c).sub
      (hα_c.mul (h.continuousOn_base.comp continuousOn_fst fun _ hp ↦ hp.1))
  · dsimp only
    rw [show alphaFractalVertical x f b α k t z₁ - alphaFractalVertical x f b α k t z₂ =
        α k t * (z₁ - z₂) by rw [alphaFractalVertical_apply, alphaFractalVertical_apply]; ring,
      norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_alpha_le_alphaSupNorm h.continuousOn_scale k ht)
      (norm_nonneg _)

section AlphaFractalFunction

variable {M : ℕ} [NeZero M] {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ}
  (h : IsAlphaFractalData x f b α)

/-- The complex-valued `α`-fractal function `f^α : ℝ → ℂ`. -/
@[expose] noncomputable def alphaFractal : ℝ → ℂ := complexFIF h.isFIFCompatible
theorem alphaFractal_def : alphaFractal h = complexFIF h.isFIFCompatible := rfl
/-- Global continuity of `Dynamics.alphaFractal` on `ℝ`. -/
@[fun_prop] theorem continuous_alphaFractal : Continuous (alphaFractal h) :=
  continuous_complexFIF h.isFIFCompatible
/-- Continuity of `Dynamics.alphaFractal` on `[x₀, x_M]`. -/
theorem continuousOn_alphaFractal : ContinuousOn (alphaFractal h) (Icc (x 0) (x (Fin.last M))) :=
  continuousOn_complexFIF h.isFIFCompatible
/-- Node interpolation: `f^α(x_n) = f(x_n)` for all `n : Fin (M + 1)`. -/
@[simp] theorem alphaFractal_node (n : Fin (M + 1)) : alphaFractal h (x n) = f (x n) :=
  complexFIF_node h.isFIFCompatible n
/-- Domain self-referential equation `f^α(P_k(t)) = f(P_k(t)) + α_k(t) (f^α(t) - b(t))`. -/
theorem alphaFractal_fifSubMap (k : Fin M) {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    alphaFractal h (fifSubMap x k t) = f (fifSubMap x k t) + α k t * (alphaFractal h t - b t) := by
  rw [alphaFractal_def, complexFIF_subMap h.isFIFCompatible k ht, alphaFractalVertical_apply]; ring
/-- Subinterval self-referential equation on `[x_k, x_{k+1}]`. -/
theorem alphaFractal_eq_on_subinterval (k : Fin M) {t : ℝ}
    (ht : t ∈ Icc (x k.castSucc) (x k.succ)) :
    alphaFractal h t =
      f t + α k (fifSubInvMap x k t) *
        (alphaFractal h (fifSubInvMap x k t) - b (fifSubInvMap x k t)) := by
  rw [alphaFractal_def, complexFIF_eq_on_subinterval h.isFIFCompatible k ht,
    alphaFractalVertical_apply, fifSubMap_fifSubInvMap h.strictMono k t]; ring
/-- Real-part self-referential equation on `[x_k, x_{k+1}]` for `Dynamics.alphaFractal`. -/
theorem re_alphaFractal_eq_on_subinterval (k : Fin M) {t : ℝ}
    (ht : t ∈ Icc (x k.castSucc) (x k.succ)) :
    (alphaFractal h t).re = (f t).re +
      (α k (fifSubInvMap x k t)).re *
        ((alphaFractal h (fifSubInvMap x k t)).re - (b (fifSubInvMap x k t)).re) -
      (α k (fifSubInvMap x k t)).im *
        ((alphaFractal h (fifSubInvMap x k t)).im - (b (fifSubInvMap x k t)).im) := by
  have heq := congrArg Complex.re (alphaFractal_eq_on_subinterval h k ht)
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im] at heq; linarith
/-- Imaginary-part self-referential equation on `[x_k, x_{k+1}]` for `Dynamics.alphaFractal`. -/
theorem im_alphaFractal_eq_on_subinterval (k : Fin M) {t : ℝ}
    (ht : t ∈ Icc (x k.castSucc) (x k.succ)) :
    (alphaFractal h t).im = (f t).im +
      (α k (fifSubInvMap x k t)).re *
        ((alphaFractal h (fifSubInvMap x k t)).im - (b (fifSubInvMap x k t)).im) +
      (α k (fifSubInvMap x k t)).im *
        ((alphaFractal h (fifSubInvMap x k t)).re - (b (fifSubInvMap x k t)).re) := by
  have heq := congrArg Complex.im (alphaFractal_eq_on_subinterval h k ht)
  simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im] at heq; linarith
/-- Boundary-free uniqueness characterization of `Dynamics.alphaFractal` on `[x₀, x_M]`. -/
theorem eqOn_alphaFractal_iff {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (x 0) (x (Fin.last M)))) :
    EqOn g (alphaFractal h) (Icc (x 0) (x (Fin.last M))) ↔
      ∀ k : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)),
        g (fifSubMap x k t) = f (fifSubMap x k t) + α k t * (g t - b t) := by
  rw [alphaFractal_def, eqOn_complexFIF_iff h.isFIFCompatible hg]
  refine forall_congr' fun k ↦ forall₂_congr fun t _ ↦ ?_
  rw [alphaFractalVertical_apply]; exact eq_iff_eq_cancel_left.mpr (by ring)
/-- Self-referential graph invariance `⋃_k W_k(G(f^α)) = G(f^α)` over `[x₀, x_M]`. -/
theorem iUnion_alphaFractalIFSMap_graphOn :
    (⋃ k : Fin M,
        alphaFractalIFSMap x f b α k ''
          Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M)))) =
      Set.graphOn (alphaFractal h) (Icc (x 0) (x (Fin.last M))) :=
  iUnion_complexFIFSkewMap_graphOn h.isFIFCompatible
/-- Uniform perturbation bound `‖f^α - f‖_∞ ≤ (‖α‖_∞ / (1 - ‖α‖_∞)) ‖f - b‖_∞` on `[x₀, x_M]`. -/
theorem supNormOn_alphaFractal_sub_germ_le :
    supNormOn (Icc (x 0) (x (Fin.last M))) (alphaFractal h - f) ≤
      alphaSupNorm x α / (1 - alphaSupNorm x α) *
        supNormOn (Icc (x 0) (x (Fin.last M))) (f - b) := by
  let J := Icc (x 0) (x (Fin.last M))
  have hne : J.Nonempty := nonempty_Icc.mpr (h.strictMono.monotone (Fin.zero_le _))
  have hcont_af : ContinuousOn (alphaFractal h - f) J :=
    (continuousOn_alphaFractal h).sub h.continuousOn_germ
  have hcont_fb : ContinuousOn (f - b) J := h.continuousOn_germ.sub h.continuousOn_base
  have hstep : supNormOn J (alphaFractal h - f) ≤
      alphaSupNorm x α * (supNormOn J (alphaFractal h - f) + supNormOn J (f - b)) := by
    refine (supNormOn_le_iff isCompact_Icc hne hcont_af).mpr fun t ht ↦ ?_
    have ht_cov : t ∈ ⋃ k : Fin M, Icc (x k.castSucc) (x k.succ) := by
      rw [iUnion_Icc_eq_Icc h.strictMono.monotone]; exact ht
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht_cov
    let u := fifSubInvMap x k t
    have hu : u ∈ J := fifSubInvMap_mem_node_Icc h.strictMono k hk
    have hdiff : (alphaFractal h - f) t = α k u * ((alphaFractal h - f) u + (f - b) u) := by
      simp only [Pi.sub_apply, alphaFractal_eq_on_subinterval h k hk, u]; ring
    rw [hdiff, norm_mul]
    exact (mul_le_mul (norm_alpha_le_alphaSupNorm h.continuousOn_scale k hu) (norm_add_le _ _)
      (norm_nonneg _) (alphaSupNorm_nonneg x α)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (norm_le_supNormOn isCompact_Icc hcont_af hu)
        (norm_le_supNormOn isCompact_Icc hcont_fb hu)) (alphaSupNorm_nonneg x α))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h.alphaSupNorm_lt_one)]; linarith
/-- Pointwise perturbation bound `‖f^α(t) - f(t)‖ ≤ (‖α‖_∞ / (1 - ‖α‖_∞)) ‖f - b‖_∞`. -/
theorem norm_alphaFractal_sub_germ_le {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    ‖alphaFractal h t - f t‖ ≤
      alphaSupNorm x α / (1 - alphaSupNorm x α) *
        supNormOn (Icc (x 0) (x (Fin.last M))) (f - b) :=
  (norm_le_supNormOn isCompact_Icc ((continuousOn_alphaFractal h).sub h.continuousOn_germ) ht).trans
    (supNormOn_alphaFractal_sub_germ_le h)
/-- Pointwise norm bound `‖f^α(t)‖ ≤ alphaFractalSupBound x f b α` for all `t ∈ [x₀, x_M]`. -/
theorem norm_alphaFractal_le_supBound {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last M))) :
    ‖alphaFractal h t‖ ≤ alphaFractalSupBound x f b α := by
  rw [alphaFractalSupBound_def]
  calc
    ‖alphaFractal h t‖ = ‖f t + (alphaFractal h t - f t)‖ := by ring_nf
    _ ≤ ‖f t‖ + ‖alphaFractal h t - f t‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_le_supNormOn isCompact_Icc h.continuousOn_germ ht)
        (norm_alphaFractal_sub_germ_le h ht)
/-- Supremum norm bound `supNormOn [x₀, x_M] (alphaFractal h) ≤ alphaFractalSupBound x f b α`. -/
theorem supNormOn_alphaFractal_le :
    supNormOn (Icc (x 0) (x (Fin.last M))) (alphaFractal h) ≤ alphaFractalSupBound x f b α :=
  (supNormOn_le_iff isCompact_Icc (nonempty_Icc.mpr (h.strictMono.monotone (Fin.zero_le _)))
    (continuousOn_alphaFractal h)).mpr fun _ ht ↦ norm_alphaFractal_le_supBound h ht
/-- Nonnegativity of `Dynamics.alphaFractalSupBound` under `Dynamics.IsAlphaFractalData`. -/
theorem alphaFractalSupBound_nonneg (h : IsAlphaFractalData x f b α) :
    0 ≤ alphaFractalSupBound x f b α :=
  (norm_nonneg (alphaFractal h (x 0))).trans
    (norm_alphaFractal_le_supBound h (left_mem_Icc.mpr (h.strictMono.monotone (Fin.zero_le _))))

end AlphaFractalFunction

/-- Concrete nontrivial two-subinterval complex-valued `α`-fractal witness on `[0, 1]`. -/
theorem exists_isAlphaFractalData_nontrivial :
    ∃ (x : Fin 3 → ℝ) (f b : ℝ → ℂ) (α : Fin 2 → ℝ → ℂ) (h : IsAlphaFractalData x f b α),
      x 0 = 0 ∧ x (Fin.last 2) = 1 ∧
        ¬ EqOn b f (Icc 0 1) ∧ ¬ EqOn (alphaFractal h) f (Icc 0 1) ∧ alphaFractal h ≠ f := by
  let x : Fin 3 → ℝ := fun n ↦ (n : ℝ) / 2
  let f : ℝ → ℂ := fun t ↦ (t : ℂ)
  let b : ℝ → ℂ := fun t ↦ ((t ^ 2 : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I
  let α : Fin 2 → ℝ → ℂ := fun _ _ ↦ (1 / 2 : ℂ) * Complex.I
  have hx : StrictMono x := fun i j hij ↦ by
    dsimp [x]; linarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij]
  have hx0 : x 0 = 0 := by norm_num [x]
  have hx2 : x (Fin.last 2) = 1 := by norm_num [x, Fin.last]
  have hdata : IsAlphaFractalData x f b α := ⟨hx, by fun_prop, by fun_prop,
    by norm_num [f, b, x], by norm_num [f, b, x, Fin.last], fun _ ↦ continuousOn_const,
    fun _ _ _ ↦ by norm_num [α]⟩
  have hmem_half : (1 / 2 : ℝ) ∈ Icc (x 0) (x (Fin.last 2)) := by rw [hx0, hx2]; norm_num
  have hsub_quarter : fifSubMap x 0 (1 / 2) = 1 / 4 := by
    rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply]; norm_num [x, Fin.last]
  have hnode1 : alphaFractal hdata (1 / 2) = f (1 / 2) := by
    simpa [show x 1 = 1 / 2 by norm_num [x]] using alphaFractal_node hdata 1
  refine ⟨x, f, b, α, hdata, hx0, hx2, fun hbf ↦ ?_, fun haf ↦ ?_, fun heq ↦ ?_⟩
  · have hhalf := congrArg Complex.re (hbf (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num))
    norm_num [f, b] at hhalf
  · have heval := alphaFractal_fifSubMap hdata 0 hmem_half
    rw [hsub_quarter, hnode1, haf (show (1 / 4 : ℝ) ∈ Icc 0 1 by norm_num)] at heval
    have him := congrArg Complex.im heval; norm_num [f, b, α] at him
  · have heval := alphaFractal_fifSubMap hdata 0 hmem_half
    rw [heq, hsub_quarter] at heval
    have him := congrArg Complex.im heval; norm_num [f, b, α] at him

end AlphaFractal

end Dynamics

/-! ### 3. Hilbert's `1/2`-Hölder Space-Filling Curve and Complex Graph Dimension `≥ 2` -/

namespace Complex

open _root_.Complex

section HilbertSpaceFillingCurve

/-- Four planar similarities generating Hilbert's continuous space-filling curve on `[0, 1]²`. -/
@[expose] noncomputable def hilbertQuadMap : Fin 4 → ℝ × ℝ → ℝ × ℝ
  | ⟨0, _⟩, (u, v) => (v / 2, u / 2)
  | ⟨1, _⟩, (u, v) => (u / 2, (v + 1) / 2)
  | ⟨2, _⟩, (u, v) => ((u + 1) / 2, (v + 1) / 2)
  | ⟨3, _⟩, (u, v) => ((2 - v) / 2, (1 - u) / 2)
@[simp] theorem hilbertQuadMap_zero (u v : ℝ) : hilbertQuadMap 0 (u, v) = (v / 2, u / 2) := rfl
@[simp] theorem hilbertQuadMap_one (u v : ℝ) :
    hilbertQuadMap 1 (u, v) = (u / 2, (v + 1) / 2) := rfl
@[simp] theorem hilbertQuadMap_two (u v : ℝ) :
    hilbertQuadMap 2 (u, v) = ((u + 1) / 2, (v + 1) / 2) := rfl
@[simp] theorem hilbertQuadMap_three (u v : ℝ) :
    hilbertQuadMap 3 (u, v) = ((2 - v) / 2, (1 - u) / 2) := rfl
/-- Each quadrant map `hilbertQuadMap k` is an exact `1/2`-contracting similarity on `ℝ × ℝ`. -/
theorem isContractingSimilarity_hilbertQuadMap (k : Fin 4) :
    Dynamics.IsContractingSimilarity (1 / 2) (hilbertQuadMap k) := by
  rw [Dynamics.isContractingSimilarity_iff]
  refine ⟨by norm_num, by norm_num, fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ ?_⟩
  have hhalf (a b c : ℝ) : |(a + c) / 2 - (b + c) / 2| = |a - b| / 2 := by
    rw [show (a + c) / 2 - (b + c) / 2 = (a - b) / 2 by ring, abs_div]; norm_num
  have hrev (a b c : ℝ) : |(c - a) / 2 - (c - b) / 2| = |a - b| / 2 := by
    rw [show (c - a) / 2 - (c - b) / 2 = (b - a) / 2 by ring, abs_div, abs_sub_comm]; norm_num
  have hdiv (a b : ℝ) : max (|a| / 2) (|b| / 2) = 1 / 2 * max |a| |b| := by
    rcases le_total |a| |b| with h | h <;>
      [rw [max_eq_right h, max_eq_right (by linarith)];
        rw [max_eq_left h, max_eq_left (by linarith)]] <;> ring
  fin_cases k <;> dsimp [hilbertQuadMap] <;> simp only [Prod.dist_eq, Real.dist_eq]
  · simpa only [add_zero, max_comm] using
      (congrArg₂ max (hhalf v₁ v₂ 0) (hhalf u₁ u₂ 0)).trans (hdiv _ _)
  · simpa only [add_zero] using (congrArg₂ max (hhalf u₁ u₂ 0) (hhalf v₁ v₂ 1)).trans (hdiv _ _)
  · exact (congrArg₂ max (hhalf u₁ u₂ 1) (hhalf v₁ v₂ 1)).trans (hdiv _ _)
  · simpa only [max_comm] using (congrArg₂ max (hrev v₁ v₂ 2) (hrev u₁ u₂ 1)).trans (hdiv _ _)

private noncomputable def hilbertNode : Fin 5 → ℝ := fun n ↦ (n : ℝ) / 4
private noncomputable def hilbertNodeVal : Fin 5 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1 / 2)
  | ⟨2, _⟩ => (1 / 2, 1 / 2)
  | ⟨3, _⟩ => (1, 1 / 2)
  | ⟨4, _⟩ => (1, 0)
private lemma strictMono_hilbertNode : StrictMono hilbertNode := fun i j hij ↦ by
  dsimp [hilbertNode]; linarith [show (i : ℝ) < (j : ℝ) from Nat.cast_lt.mpr hij]
private lemma hilbertSubMap_eq (k : Fin 4) (t : ℝ) :
    Dynamics.fifSubMap hilbertNode k t = (t + (k : ℝ)) / 4 := by
  rw [Dynamics.fifSubMap_apply, Dynamics.fifShiftCoeff_apply, Dynamics.fifScaleCoeff_apply]
  dsimp [hilbertNode, Fin.last]; push_cast; ring
private lemma hilbertSubInvMap_eq (k : Fin 4) (u : ℝ) :
    Dynamics.fifSubInvMap hilbertNode k u = 4 * u - (k : ℝ) := by
  rw [Dynamics.fifSubInvMap_apply, Dynamics.fifScaleCoeff_apply]
  dsimp [hilbertNode, Fin.last]; push_cast; ring
private lemma isFIFCompatible_hilbert :
    Dynamics.IsFIFCompatible hilbertNode hilbertNodeVal
      (Dynamics.fifSubMap hilbertNode) (Dynamics.fifSubInvMap hilbertNode)
      (fun k p ↦ hilbertQuadMap k p.2) (fun _ ↦ 1 / 2) := by
  refine ⟨strictMono_hilbertNode,
    fun k ↦ (Dynamics.continuous_fifSubMap hilbertNode k).continuousOn,
    fun k ↦ (Dynamics.continuous_fifSubInvMap hilbertNode k).continuousOn,
    fun k t _ ↦ Dynamics.fifSubInvMap_fifSubMap strictMono_hilbertNode k t,
    fun k u _ ↦ Dynamics.fifSubMap_fifSubInvMap strictMono_hilbertNode k u,
    Dynamics.fifSubMap_zero hilbertNode, Dynamics.fifSubMap_last strictMono_hilbertNode,
    fun k t ht ↦ (Dynamics.image_fifSubMap_Icc strictMono_hilbertNode k) ▸ mem_image_of_mem _ ht,
    fun k u hu ↦ ?_,
    fun k ↦
      ((isContractingSimilarity_hilbertQuadMap k).continuous.comp continuous_snd).continuousOn,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun k _ _ z₁ z₂ ↦ ?_,
    fun k ↦ by fin_cases k <;> norm_num [hilbertNodeVal, hilbertQuadMap],
    fun k ↦ by fin_cases k <;> norm_num [hilbertNodeVal, hilbertQuadMap, Fin.last]⟩
  · rw [← Dynamics.image_fifSubMap_Icc strictMono_hilbertNode k] at hu
    rcases hu with ⟨t, ht, rfl⟩; rwa [Dynamics.fifSubInvMap_fifSubMap strictMono_hilbertNode k t]
  · dsimp only
    rw [← dist_eq_norm, ← dist_eq_norm, (isContractingSimilarity_hilbertQuadMap k).dist_eq z₁ z₂]

/-- Hilbert's continuous space-filling curve `H : ℝ → ℝ × ℝ` on `[0, 1]`, constructed via Banach's
fixed-point theorem on `{g : C([0, 1], ℝ × ℝ) // g 0 = (0, 0) ∧ g 1 = (1, 0)}` and clamped outside
`[0, 1]`. -/
noncomputable def hilbertPairCurve (t : ℝ) : ℝ × ℝ := Dynamics.generalFIF isFIFCompatible_hilbert t
/-- Global continuity of `Complex.hilbertPairCurve` on `ℝ`. -/
@[fun_prop] theorem continuous_hilbertPairCurve : Continuous hilbertPairCurve :=
  Dynamics.continuous_generalFIF isFIFCompatible_hilbert
/-- Left endpoint evaluation `hilbertPairCurve 0 = (0, 0)`. -/
@[simp] theorem hilbertPairCurve_zero : hilbertPairCurve 0 = (0, 0) := by
  have h0 := Dynamics.generalFIF_node isFIFCompatible_hilbert 0
  have hnode : hilbertNode 0 = 0 := by norm_num [hilbertNode]
  rw [hnode] at h0; exact h0
/-- Right endpoint evaluation `hilbertPairCurve 1 = (1, 0)`. -/
@[simp] theorem hilbertPairCurve_one : hilbertPairCurve 1 = (1, 0) := by
  have h4 := Dynamics.generalFIF_node isFIFCompatible_hilbert (Fin.last 4)
  have hnode : hilbertNode (Fin.last 4) = 1 := by norm_num [hilbertNode, Fin.last]
  have hval : hilbertNodeVal (Fin.last 4) = (1, 0) := rfl
  rw [hnode, hval] at h4; exact h4
/-- Quarter-interval self-similarity of `Complex.hilbertPairCurve` on `[0, 1]`. -/
theorem hilbertPairCurve_quarter (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hilbertPairCurve ((t + (k : ℝ)) / 4) = hilbertQuadMap k (hilbertPairCurve t) := by
  have ht' : t ∈ Icc (hilbertNode 0) (hilbertNode (Fin.last 4)) := by
    simpa [hilbertNode, Fin.last] using ht
  simpa only [hilbertPairCurve, hilbertSubMap_eq] using
    Dynamics.generalFIF_subMap isFIFCompatible_hilbert k ht'
/-- Subinterval self-referential equation on `[k / 4, (k + 1) / 4]`. -/
theorem hilbertPairCurve_subinterval (k : Fin 4) {u : ℝ}
    (hu : u ∈ Icc ((k : ℝ) / 4) (((k : ℝ) + 1) / 4)) :
    hilbertPairCurve u = hilbertQuadMap k (hilbertPairCurve (4 * u - (k : ℝ))) := by
  have hu' : u ∈ Icc (hilbertNode k.castSucc) (hilbertNode k.succ) := by
    simpa [hilbertNode, Fin.val_castSucc] using hu
  simpa only [hilbertPairCurve, hilbertSubInvMap_eq] using
    Dynamics.generalFIF_eq_on_subinterval isFIFCompatible_hilbert k hu'

private lemma iUnion_hilbertQuadMap_unitSquare :
    (⋃ k : Fin 4, hilbertQuadMap k '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) =
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset fun k ↦ ?_) ?_
  · rintro _ ⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, rfl⟩
    fin_cases k <;> dsimp [hilbertQuadMap] <;> simp only [mem_prod, mem_Icc] <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rcases le_total x (1 / 2) with hx_lo | hx_hi <;> rcases le_total y (1 / 2) with hy_lo | hy_hi
    · exact mem_iUnion.mpr ⟨0, (2 * y, 2 * x), ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩, by simp only [hilbertQuadMap_zero]; ext <;> ring⟩
    · exact mem_iUnion.mpr ⟨1, (2 * x, 2 * y - 1), ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩, by simp only [hilbertQuadMap_one]; ext <;> ring⟩
    · exact mem_iUnion.mpr ⟨3, (1 - 2 * y, 2 - 2 * x), ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩, by simp only [hilbertQuadMap_three]; ext <;> ring⟩
    · exact mem_iUnion.mpr ⟨2, (2 * x - 1, 2 * y - 1), ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩, by simp only [hilbertQuadMap_two]; ext <;> ring⟩
/-- Space-filling surjectivity: `hilbertPairCurve` maps `[0, 1]` onto `[0, 1] × [0, 1]`. -/
theorem image_hilbertPairCurve_Icc : hilbertPairCurve '' Icc 0 1 = Icc 0 1 ×ˢ Icc 0 1 := by
  have hw : Dynamics.IsHyperbolicIFS hilbertQuadMap :=
    Dynamics.isHyperbolicIFS_of_isContractingSimilarity isContractingSimilarity_hilbertQuadMap
  let Kcurve : NonemptyCompacts (ℝ × ℝ) :=
    ⟨⟨hilbertPairCurve '' Icc 0 1, isCompact_Icc.image continuous_hilbertPairCurve⟩,
      (nonempty_Icc.mpr zero_le_one).image hilbertPairCurve⟩
  let Ksq : NonemptyCompacts (ℝ × ℝ) :=
    ⟨⟨Icc 0 1 ×ˢ Icc 0 1, isCompact_Icc.prod isCompact_Icc⟩,
      ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  have hKcurve : Kcurve = hw.attractor := by
    refine Dynamics.eq_attractor_of_iUnion_image_eq hw ?_
    have hcov : Icc (0 : ℝ) 1 = ⋃ k : Fin 4, Dynamics.fifSubMap hilbertNode k '' Icc 0 1 := by
      have hi := Dynamics.iUnion_Icc_eq_Icc strictMono_hilbertNode.monotone
      simp_rw [← Dynamics.image_fifSubMap_Icc strictMono_hilbertNode] at hi
      simpa [hilbertNode, Fin.last] using hi.symm
    change (⋃ k : Fin 4, hilbertQuadMap k '' (hilbertPairCurve '' Icc 0 1)) =
      hilbertPairCurve '' Icc 0 1
    conv_rhs => rw [hcov, image_iUnion]
    refine iUnion_congr fun k ↦ ?_
    rw [← image_comp, ← image_comp]
    exact image_congr fun t ht ↦ by
      simp [Function.comp_apply, hilbertSubMap_eq, hilbertPairCurve_quarter k ht]
  have hKsq : Ksq = hw.attractor :=
    Dynamics.eq_attractor_of_iUnion_image_eq hw (B := Ksq) iUnion_hilbertQuadMap_unitSquare
  exact congrArg SetLike.coe (hKcurve.trans hKsq.symm)

private lemma dist_hilbertPairCurve_le_one {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (hilbertPairCurve s) (hilbertPairCurve t) ≤ 1 := by
  have hs_m : hilbertPairCurve s ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    image_hilbertPairCurve_Icc ▸ mem_image_of_mem _ hs
  have ht_m : hilbertPairCurve t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    image_hilbertPairCurve_Icc ▸ mem_image_of_mem _ ht
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le
    (abs_le.mpr ⟨by linarith [hs_m.1.1, ht_m.1.2], by linarith [hs_m.1.2, ht_m.1.1]⟩)
    (abs_le.mpr ⟨by linarith [hs_m.2.1, ht_m.2.2], by linarith [hs_m.2.2, ht_m.2.1]⟩)
private lemma quarter_pow_succ_le (n : ℕ) : (1 / 4 : ℝ) ^ (n + 1) ≤ 1 / 4 := by
  rw [pow_succ']
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by positivity) (by norm_num))
private lemma dist_hilbertPairCurve_zero_le :
    ∀ n : ℕ, ∀ u ∈ Icc (0 : ℝ) 1, u ≤ (1 / 4 : ℝ) ^ n →
      dist (hilbertPairCurve u) (hilbertPairCurve 0) ≤ (1 / 2 : ℝ) ^ n
  | 0, u, hu, _ => by simpa using dist_hilbertPairCurve_le_one hu ⟨le_rfl, zero_le_one⟩
  | n + 1, u, hu, hpow => by
      have hu4 : u ≤ 1 / 4 := hpow.trans (quarter_pow_succ_le n)
      have hsub := hilbertPairCurve_subinterval 0 (u := u) (by norm_num; exact ⟨hu.1, hu4⟩)
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hsub
      have h0 : hilbertPairCurve 0 = hilbertQuadMap 0 (hilbertPairCurve 0) := by simp
      rw [hsub, h0, (isContractingSimilarity_hilbertQuadMap 0).dist_eq, pow_succ']
      exact mul_le_mul_of_nonneg_left (dist_hilbertPairCurve_zero_le n (4 * u)
        ⟨by linarith [hu.1], by linarith⟩ (by rw [pow_succ'] at hpow; linarith)) (by norm_num)
private lemma dist_hilbertPairCurve_one_le :
    ∀ n : ℕ, ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ≤ (1 / 4 : ℝ) ^ n →
      dist (hilbertPairCurve u) (hilbertPairCurve 1) ≤ (1 / 2 : ℝ) ^ n
  | 0, u, hu, _ => by simpa using dist_hilbertPairCurve_le_one hu ⟨zero_le_one, le_rfl⟩
  | n + 1, u, hu, hpow => by
      have hu4 : 1 - u ≤ 1 / 4 := hpow.trans (quarter_pow_succ_le n)
      have hsub := hilbertPairCurve_subinterval 3 (u := u) (by norm_num; exact ⟨by linarith, hu.2⟩)
      norm_num at hsub
      have h1 : hilbertPairCurve 1 = hilbertQuadMap 3 (hilbertPairCurve 1) := by simp
      rw [hsub, h1, (isContractingSimilarity_hilbertQuadMap 3).dist_eq, pow_succ']
      exact mul_le_mul_of_nonneg_left (dist_hilbertPairCurve_one_le n (4 * u - 3)
        ⟨by linarith, by linarith [hu.2]⟩ (by rw [pow_succ'] at hpow; linarith)) (by norm_num)
private lemma dist_hilbertPairCurve_le_two_mul_pow :
    ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → t - s ≤ (1 / 4 : ℝ) ^ n →
      dist (hilbertPairCurve s) (hilbertPairCurve t) ≤ 2 * (1 / 2 : ℝ) ^ n
  | 0, s, hs, t, ht, _, _ => by linarith [dist_hilbertPairCurve_le_one hs ht]
  | n + 1, s, hs, t, ht, hst, hpow => by
      have hpow_le : t - s ≤ 1 / 4 := hpow.trans (quarter_pow_succ_le n)
      have hs_cov : s ∈ ⋃ k : Fin 4, Icc (hilbertNode k.castSucc) (hilbertNode k.succ) := by
        rw [Dynamics.iUnion_Icc_eq_Icc strictMono_hilbertNode.monotone]
        simpa [hilbertNode, Fin.last] using hs
      obtain ⟨k, hk_raw⟩ := mem_iUnion.mp hs_cov
      have hk : s ∈ Icc ((k : ℝ) / 4) (((k : ℝ) + 1) / 4) := by
        simpa [hilbertNode, Fin.val_castSucc] using hk_raw
      rcases le_or_gt t (((k : ℝ) + 1) / 4) with htk | hkt
      · have htk_mem : t ∈ Icc ((k : ℝ) / 4) (((k : ℝ) + 1) / 4) := ⟨hk.1.trans hst, htk⟩
        rw [hilbertPairCurve_subinterval k hk, hilbertPairCurve_subinterval k htk_mem,
          (isContractingSimilarity_hilbertQuadMap k).dist_eq, pow_succ']
        linarith [dist_hilbertPairCurve_le_two_mul_pow n (4 * s - (k : ℝ))
          ⟨by linarith [hk.1], by linarith [hk.2]⟩ (4 * t - (k : ℝ))
          ⟨by linarith [htk_mem.1], by linarith [htk]⟩ (by linarith)
          (by rw [pow_succ'] at hpow; linarith)]
      · let m : ℝ := ((k : ℝ) + 1) / 4
        have hk_lt_three : k.1 < 3 := by
          exact_mod_cast (show (k : ℝ) < 3 by linarith [hkt.trans_le ht.2])
        let k' : Fin 4 := ⟨k.1 + 1, by omega⟩
        have hk'_coe : (k' : ℝ) = (k : ℝ) + 1 := by dsimp [k']; push_cast; rfl
        have hm_k : m ∈ Icc ((k : ℝ) / 4) (((k : ℝ) + 1) / 4) := ⟨by dsimp [m]; linarith, le_rfl⟩
        have hm_k' : m ∈ Icc ((k' : ℝ) / 4) (((k' : ℝ) + 1) / 4) := by
          rw [hk'_coe]; exact ⟨le_rfl, by dsimp [m]; linarith⟩
        have ht_k' : t ∈ Icc ((k' : ℝ) / 4) (((k' : ℝ) + 1) / 4) := by
          rw [hk'_coe]; exact ⟨hkt.le, by linarith [hk.2]⟩
        have hdm1 : dist (hilbertPairCurve s) (hilbertPairCurve m) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
          rw [hilbertPairCurve_subinterval k hk, hilbertPairCurve_subinterval k hm_k,
            show 4 * m - (k : ℝ) = 1 by dsimp [m]; ring,
            (isContractingSimilarity_hilbertQuadMap k).dist_eq, pow_succ']
          exact mul_le_mul_of_nonneg_left (dist_hilbertPairCurve_one_le n (4 * s - (k : ℝ))
            ⟨by linarith [hk.1], by linarith [hk.2]⟩ (by rw [pow_succ'] at hpow; linarith))
            (by norm_num)
        have hdm2 : dist (hilbertPairCurve m) (hilbertPairCurve t) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
          rw [hilbertPairCurve_subinterval k' hm_k', hilbertPairCurve_subinterval k' ht_k',
            show 4 * m - (k' : ℝ) = 0 by rw [hk'_coe]; dsimp [m]; ring,
            (isContractingSimilarity_hilbertQuadMap k').dist_eq, dist_comm, pow_succ']
          exact mul_le_mul_of_nonneg_left (dist_hilbertPairCurve_zero_le n (4 * t - (k' : ℝ))
            (by rw [hk'_coe]; exact ⟨by linarith, by linarith [hk.2]⟩)
            (by rw [hk'_coe]; rw [pow_succ'] at hpow; linarith [hk.2])) (by norm_num)
        linarith [dist_triangle (hilbertPairCurve s) (hilbertPairCurve m) (hilbertPairCurve t)]
/-- Hilbert's space-filling curve `hilbertPairCurve` is `(4, 1/2)`-Hölder continuous on `[0, 1]`. -/
theorem holderOnWith_hilbertPairCurve :
    HolderOnWith 4 (1 / 2 : ℝ≥0) hilbertPairCurve (Icc 0 1) := by
  have hdist_bound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (hilbertPairCurve s) (hilbertPairCurve t) ≤ 4 * dist s t ^ (1 / 2 : ℝ) := by
    intro s hs t ht
    rcases eq_or_ne s t with rfl | hne
    · simp
    · classical
      let d := dist s t
      have hd_pos : 0 < d := dist_pos.mpr hne
      have hd_le_one : d ≤ 1 := by
        dsimp [d]; rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      have hex : ∃ N : ℕ, (1 / 4 : ℝ) ^ N < d := exists_pow_lt_of_lt_one hd_pos (by norm_num)
      have hN_lt : (1 / 4 : ℝ) ^ Nat.find hex < d := Nat.find_spec hex
      have hN_ne : Nat.find hex ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hN_lt; linarith
      let n := Nat.find hex - 1
      have hN_eq : Nat.find hex = n + 1 := (Nat.succ_pred_eq_of_ne_zero hN_ne).symm
      have hn_ge : d ≤ (1 / 4 : ℝ) ^ n := by
        by_contra hlt; push Not at hlt; exact Nat.find_min hex (by omega) hlt
      have hcurve_le : dist (hilbertPairCurve s) (hilbertPairCurve t) ≤ 2 * (1 / 2 : ℝ) ^ n := by
        rcases le_total s t with hst | hts
        · have habs : t - s = d := by
            dsimp [d]; rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
          exact dist_hilbertPairCurve_le_two_mul_pow n s hs t ht hst (habs.trans_le hn_ge)
        · rw [dist_comm]
          have habs : s - t = d := by
            dsimp [d]; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
          exact dist_hilbertPairCurve_le_two_mul_pow n t ht s hs hts (habs.trans_le hn_ge)
      have hrpow_eq : ((1 / 4 : ℝ) ^ (n + 1)) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (n + 1) := by
        have hsq : (1 / 4 : ℝ) ^ (n + 1) = ((1 / 2 : ℝ) ^ (n + 1)) ^ (2 : ℝ) := by
          norm_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hsq, ← Real.rpow_mul (by positivity)]; norm_num
      have hrpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ d ^ (1 / 2 : ℝ) :=
        hrpow_eq ▸ Real.rpow_le_rpow (by positivity) (hN_eq ▸ hN_lt.le) (by positivity)
      calc
        dist (hilbertPairCurve s) (hilbertPairCurve t) ≤ 2 * (1 / 2 : ℝ) ^ n := hcurve_le
        _ = 4 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ']; ring
        _ ≤ 4 * d ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
  intro s hs t ht
  calc
    edist (hilbertPairCurve s) (hilbertPairCurve t)
        = ENNReal.ofReal (dist (hilbertPairCurve s) (hilbertPairCurve t)) := edist_dist _ _
    _ ≤ ENNReal.ofReal (4 * dist s t ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_le_ofReal (hdist_bound s hs t ht)
    _ = ENNReal.ofReal 4 * ENNReal.ofReal (dist s t ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_mul (by norm_num)
    _ = (4 : ℝ≥0∞) * ENNReal.ofReal (dist s t) ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]; norm_num
    _ = (4 : ℝ≥0∞) * edist s t ^ ((1 / 2 : ℝ≥0) : ℝ) := by rw [edist_dist]
/-- Existential `1/2`-Hölder continuity of `Complex.hilbertPairCurve` on `[0, 1]`. -/
theorem exists_holderOnWith_hilbertPairCurve :
    ∃ C : ℝ≥0, HolderOnWith C (1 / 2 : ℝ≥0) hilbertPairCurve (Icc 0 1) :=
  ⟨4, holderOnWith_hilbertPairCurve⟩
/-- The unit square `[0, 1] × [0, 1] ⊆ ℝ × ℝ` has Hausdorff dimension `2`. -/
theorem dimH_Icc_zero_one_prod : dimH (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 2 := by
  have hint : (interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_prod_eq, interior_Icc]; exact ⟨(1 / 2, 1 / 2), by norm_num, by norm_num⟩
  rw [Real.dimH_of_nonempty_interior hint, Module.finrank_prod, Module.finrank_self]; norm_num
/-- Complex-valued Hilbert curve `t ↦ (hilbertPairCurve t).1 + (hilbertPairCurve t).2 * I`. -/
@[expose] noncomputable def hilbertComplexCurve (t : ℝ) : ℂ :=
  ((hilbertPairCurve t).1 : ℂ) + ((hilbertPairCurve t).2 : ℂ) * Complex.I
theorem hilbertComplexCurve_def (t : ℝ) :
    hilbertComplexCurve t =
      ((hilbertPairCurve t).1 : ℂ) + ((hilbertPairCurve t).2 : ℂ) * Complex.I := rfl
/-- `Complex.hilbertComplexCurve` is `(8, 1/2)`-Hölder continuous on `[0, 1]`. -/
theorem holderOnWith_hilbertComplexCurve :
    HolderOnWith 8 (1 / 2 : ℝ≥0) hilbertComplexCurve (Icc 0 1) := by
  have h1 : HolderOnWith 4 (1 / 2 : ℝ≥0) (fun t ↦ (hilbertPairCurve t).1) (Icc 0 1) := by
    simpa [Function.comp_def] using
      LipschitzWith.prod_fst.holderWith.comp_holderOnWith holderOnWith_hilbertPairCurve
  have h2 : HolderOnWith 4 (1 / 2 : ℝ≥0) (fun t ↦ (hilbertPairCurve t).2) (Icc 0 1) := by
    simpa [Function.comp_def] using
      LipschitzWith.prod_snd.holderWith.comp_holderOnWith holderOnWith_hilbertPairCurve
  rw [funext hilbertComplexCurve_def]
  simpa only [show (4 : ℝ≥0) + 4 = 8 by norm_num] using HolderOnWith.complex_add_mul_I h1 h2
/-- The graph of `Complex.hilbertComplexCurve` over `[0, 1]` has Hausdorff dimension `≥ 2`. -/
theorem two_le_dimH_graphOn_hilbertComplexCurve :
    2 ≤ dimH (Set.graphOn hilbertComplexCurve (Icc 0 1)) := by
  have hproj :
      Prod.snd '' Set.graphOn hilbertPairCurve (Icc 0 1) = hilbertPairCurve '' Icc 0 1 := by
    ext p; simp [Set.graphOn]
  calc
    (2 : ℝ≥0∞) = dimH (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := dimH_Icc_zero_one_prod.symm
    _ = dimH (Prod.snd '' Set.graphOn hilbertPairCurve (Icc 0 1)) := by
      rw [hproj, image_hilbertPairCurve_Icc]
    _ ≤ dimH (Set.graphOn hilbertPairCurve (Icc 0 1)) := LipschitzWith.prod_snd.dimH_image_le _
    _ = dimH (Set.graphOn hilbertComplexCurve (Icc 0 1)) :=
      (dimH_graphOn_eq_prod (fun t ↦ (hilbertPairCurve t).1)
        (fun t ↦ (hilbertPairCurve t).2)).symm
/-- There exists a `1/2`-Hölder complex-valued function `f : ℝ → ℂ` on `[0, 1]` whose graph over
`[0, 1]` has Hausdorff dimension at least `2` (witnessed by Peano's curve
`Complex.peanoComplexCurve`, matching Remark 3.6; see `Complex.exists_peano_halfHolder_remark` in
`PeanoCurve.lean` for the full Remark 3.6 statement including coordinate dimensions `3 / 2`). -/
theorem exists_halfHolder_complex_dimH_graphOn_ge_two :
    ∃ (f : ℝ → ℂ) (C : ℝ≥0),
      HolderOnWith C (1 / 2 : ℝ≥0) f (Icc 0 1) ∧ 2 ≤ dimH (Set.graphOn f (Icc 0 1)) :=
  ⟨peanoComplexCurve, 12, holderOnWith_peanoComplexCurve,
    two_le_dimH_graphOn_peanoComplexCurve⟩
/-- Failure of the real `2 - σ` graph dimension bound for complex-valued functions: there exists a
`1/2`-Hölder function `f : ℝ → ℂ` on `[0, 1]` with `ENNReal.ofReal (2 - 1 / 2) < dimH (G(f))`
(witnessed by Peano's curve `Complex.peanoComplexCurve` from Remark 3.6). -/
theorem exists_halfHolder_complex_two_sub_lt_dimH_graphOn :
    ∃ (f : ℝ → ℂ) (C : ℝ≥0),
      HolderOnWith C (1 / 2 : ℝ≥0) f (Icc 0 1) ∧
        ENNReal.ofReal (2 - (1 / 2 : ℝ)) < dimH (Set.graphOn f (Icc 0 1)) := by
  refine ⟨peanoComplexCurve, 12, holderOnWith_peanoComplexCurve, ?_⟩
  have hlt : ENNReal.ofReal (2 - (1 / 2 : ℝ)) < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr (by norm_num)
  exact hlt.trans_le two_le_dimH_graphOn_peanoComplexCurve

end HilbertSpaceFillingCurve

end Complex

end Papers.arxiv_2204_03622

end
