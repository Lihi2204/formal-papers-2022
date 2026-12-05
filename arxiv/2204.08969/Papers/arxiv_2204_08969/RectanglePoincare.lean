

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Voigt, "Couplings and primitives on
   topological spaces", arXiv:2204.08969 (v3), https://arxiv.org/abs/2204.08969. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.TopologicalSpace.Bases.BundledOpens
public import TauCeti.Analysis.Distribution.TensorProduct

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Open Rectangles and the Local Distributional Poincaré Lemma

This module develops open coordinate rectangles in `EuclideanSpace ℝ (Fin n)` together with the
local distributional Poincaré lemma on open rectangles, formalizing the first step in Section 4 of
Jürgen Voigt, *Couplings and primitives on topological spaces* (`arXiv:2204.08969v3`), following
Sorin Mardare, *On Poincaré and de Rham's theorems*, Rev. Roumaine Math. Pures Appl. **53** (2008),
523–541 (pp. 526–528).

On a product `U' ×ˢ (c₀, d₀)`, we construct:
1. the fiber-integration continuous linear map `Papers.arxiv_2204_08969.fiberIntegralCLM` via
   partial pairing with the constant distribution `1`;
2. the fiberwise mean-zero projection `Papers.arxiv_2204_08969.fiberMeanZeroCLM` subtracting a
   fixed smooth normalized bump in the last coordinate;
3. the fiber-primitive continuous linear map `Papers.arxiv_2204_08969.fiberPrimitiveCLM`
   integrating the fiberwise mean-zero part from `c₀`, which right-inverts `∂_{(0, 1)}` up to the
   rank-one fiber projection, left-inverts `∂_{(0, 1)}` on all test functions, and commutes with
   horizontal directional derivatives `∂_{(v, 0)}`.

Inducting on the dimension `n` along the coordinate splitting
`Papers.arxiv_2204_08969.splitLastCLE` yields
`Papers.arxiv_2204_08969.exists_lineDerivOp_single_eq_on_openRect` for normed-space-valued
distributions.

## Main declarations

* `Papers.arxiv_2204_08969.openRect`: bundled open rectangle `∏ i, Ioo (a i) (b i)` in
  `EuclideanSpace ℝ (Fin n)`, with `Papers.arxiv_2204_08969.openRect_def`,
  `Papers.arxiv_2204_08969.coe_openRect`, `Papers.arxiv_2204_08969.mem_openRect`,
  `Papers.arxiv_2204_08969.convex_openRect`, `Papers.arxiv_2204_08969.nonempty_openRect_iff`,
  `Papers.arxiv_2204_08969.openRect_eq_bot_of_not_forall_lt`,
  `Papers.arxiv_2204_08969.openRect_eq_bot_iff`,
  `Papers.arxiv_2204_08969.isPathConnected_openRect`,
  `Papers.arxiv_2204_08969.isConnected_openRect`,
  `Papers.arxiv_2204_08969.isConnected_openRect_inf`, `Papers.arxiv_2204_08969.openRect_inf`,
  and `Papers.arxiv_2204_08969.exists_openRect_mem_le`.
* `Papers.arxiv_2204_08969.splitLastCLE`: continuous linear equivalence splitting
  `EuclideanSpace ℝ (Fin (n + 1))` into `EuclideanSpace ℝ (Fin n) × ℝ`, with
  `Papers.arxiv_2204_08969.splitLastCLE_def`, `Papers.arxiv_2204_08969.splitLastCLE_apply`,
  `Papers.arxiv_2204_08969.splitLastCLE_symm_apply`,
  `Papers.arxiv_2204_08969.splitLastCLE_single_castSucc`,
  `Papers.arxiv_2204_08969.splitLastCLE_single_last`,
  `Papers.arxiv_2204_08969.mapsTo_splitLastCLE_openRect`, and
  `Papers.arxiv_2204_08969.mapsTo_splitLastCLE_symm_openRect`.
* `Papers.arxiv_2204_08969.fiberIntegralCLM`,
  `Papers.arxiv_2204_08969.intervalNormalizedBump`,
  `Papers.arxiv_2204_08969.fiberMeanZeroCLM`, `Papers.arxiv_2204_08969.fiberPrimitiveCLM`:
  continuous linear operators on `𝓓(U' ×ˢ ⟨Ioo c₀ d₀, isOpen_Ioo⟩, ℝ)` implementing Mardare's
  fiberwise primitive decomposition.
* `Papers.arxiv_2204_08969.exists_lineDerivOp_single_eq_on_openRect`: existence of a
  distributional potential `T ∈ 𝓓'(openRect a b, F)` solving `∂_{e_j} T = G j` under the
  symmetry condition `∂_{e_j} (G k) = ∂_{e_k} (G j)`.

## Source correspondence

* `thm-poinc-distr` (Step 1, open-rectangle case and open-rectangle neighborhood basis):
  `Papers.arxiv_2204_08969.openRect`, `Papers.arxiv_2204_08969.isPathConnected_openRect`,
  `Papers.arxiv_2204_08969.isConnected_openRect_inf`,
  `Papers.arxiv_2204_08969.exists_openRect_mem_le`,
  `Papers.arxiv_2204_08969.exists_lineDerivOp_single_eq_on_openRect`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08969

noncomputable section

open Set Filter MeasureTheory TopologicalSpace LineDeriv
open scoped ContDiff Distributions Topology CompactConvergenceCLM

section OpenRect

variable {n : ℕ}

/-- The bundled open coordinate rectangle
`{x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (a i) (b i)}` with lower and upper endpoint tuples
`a, b : Fin n → ℝ`. -/
def openRect (a b : Fin n → ℝ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨{x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}, by
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (a i) (b i)} =
        ⋂ i : Fin n, (EuclideanSpace.proj i) ⁻¹' Set.Ioo (a i) (b i) := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous⟩

/-- Explicit constructor characterization of `Papers.arxiv_2204_08969.openRect`. -/
theorem openRect_def (a b : Fin n → ℝ) :
    openRect a b =
      ⟨{x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}, by
        have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (a i) (b i)} =
            ⋂ i : Fin n, (EuclideanSpace.proj i) ⁻¹' Set.Ioo (a i) (b i) := by
          ext x
          simp
        rw [heq]
        exact isOpen_iInter_of_finite fun i ↦
          isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous⟩ := by
  ext x
  rfl

/-- Underlying set of the bundled open rectangle `Papers.arxiv_2204_08969.openRect a b`. -/
theorem coe_openRect (a b : Fin n → ℝ) :
    (openRect a b : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)} :=
  (rfl)

@[simp, grind =]
theorem mem_openRect {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openRect a b ↔ ∀ i, a i < x i ∧ x i < b i :=
  (Iff.rfl)

/-- Every open coordinate rectangle in `EuclideanSpace ℝ (Fin n)` is convex. -/
theorem convex_openRect (a b : Fin n → ℝ) :
    Convex ℝ (openRect a b : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx y hy u v hu hv huv i
  change u • x i + v • y i ∈ Set.Ioo (a i) (b i)
  exact convex_Ioo (a i) (b i) (hx i) (hy i) hu hv huv

@[simp, grind =]
theorem nonempty_openRect_iff {a b : Fin n → ℝ} :
    (openRect a b : Set (EuclideanSpace ℝ (Fin n))).Nonempty ↔ ∀ i, a i < b i := by
  refine ⟨fun ⟨x, hx⟩ i ↦ (hx i).1.trans (hx i).2, fun hab ↦ ?_⟩
  refine ⟨WithLp.toLp 2 (fun i ↦ (a i + b i) / 2), fun i ↦ ?_⟩
  have hi := hab i
  change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i
  constructor <;> linarith

/-- An open rectangle `openRect a b` is empty (`⊥`) when `a i < b i` fails for some coordinate. -/
theorem openRect_eq_bot_of_not_forall_lt {a b : Fin n → ℝ} (h : ¬ ∀ i, a i < b i) :
    openRect a b = ⊥ :=
  (Opens.not_nonempty_iff_eq_bot _).mp (mt nonempty_openRect_iff.mp h)

@[simp, grind =]
theorem openRect_eq_bot_iff {a b : Fin n → ℝ} :
    openRect a b = ⊥ ↔ ¬ ∀ i, a i < b i := by
  rw [← Opens.not_nonempty_iff_eq_bot, nonempty_openRect_iff]

/-- Every nonempty open coordinate rectangle in `EuclideanSpace ℝ (Fin n)` is path-connected. -/
theorem isPathConnected_openRect {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    IsPathConnected (openRect a b : Set (EuclideanSpace ℝ (Fin n))) :=
  (convex_openRect a b).isPathConnected (nonempty_openRect_iff.mpr hab)

/-- Every nonempty open coordinate rectangle in `EuclideanSpace ℝ (Fin n)` is connected. -/
theorem isConnected_openRect {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    IsConnected (openRect a b : Set (EuclideanSpace ℝ (Fin n))) :=
  (isPathConnected_openRect hab).isConnected

/-- Any nonempty intersection of two open coordinate rectangles in `EuclideanSpace ℝ (Fin n)` is
connected. -/
theorem isConnected_openRect_inf {a₁ b₁ a₂ b₂ : Fin n → ℝ}
    (hne : ((openRect a₁ b₁ : Set (EuclideanSpace ℝ (Fin n))) ∩
      (openRect a₂ b₂ : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    IsConnected ((openRect a₁ b₁ ⊓ openRect a₂ b₂ :
      Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨hne, ((convex_openRect a₁ b₁).inter (convex_openRect a₂ b₂)).isPreconnected⟩

/-- The intersection of two open coordinate rectangles is the open coordinate rectangle with
coordinatewise `⊔` lower bounds and `⊓` upper bounds. -/
theorem openRect_inf (a₁ b₁ a₂ b₂ : Fin n → ℝ) :
    openRect a₁ b₁ ⊓ openRect a₂ b₂ = openRect (a₁ ⊔ a₂) (b₁ ⊓ b₂) := by
  refine SetLike.ext fun x ↦ ?_
  simp only [Opens.mem_inf, mem_openRect, Pi.sup_apply, Pi.inf_apply, sup_lt_iff, lt_inf_iff]
  exact ⟨fun ⟨h₁, h₂⟩ i ↦ ⟨⟨(h₁ i).1, (h₂ i).1⟩, ⟨(h₁ i).2, (h₂ i).2⟩⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩⟩

/-- Every point `x` of an open set `Ω ⊆ EuclideanSpace ℝ (Fin n)` has a nonempty open-rectangle
neighborhood `openRect a b ≤ Ω`. -/
theorem exists_openRect_mem_le {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ x ∈ openRect a b ∧ openRect a b ≤ Ω := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  set δ : ℝ := r / ((n : ℝ) + 2)
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hδ : 0 < δ := div_pos hr hn2
  refine ⟨fun i ↦ x i - δ, fun i ↦ x i + δ, fun i ↦ by linarith,
    mem_openRect.mpr fun i ↦ ⟨by linarith, by linarith⟩, fun y hy ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hcoord : ∀ i : Fin n, ‖(y - x) i‖ ^ 2 ≤ δ ^ 2 := by
    intro i
    have hyi := mem_openRect.mp hy i
    have habs : |y i - x i| ≤ δ := abs_le.mpr ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
    have hnorm : ‖(y - x) i‖ ≤ δ := by simpa [Real.norm_eq_abs] using habs
    nlinarith [norm_nonneg ((y - x) i)]
  have hsum : ‖y - x‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(y - x) i‖ ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hr_eq : ((n : ℝ) + 2) * δ = r := mul_div_cancel₀ r hn2.ne'
  have hlt_sq : ‖y - x‖ ^ 2 < r ^ 2 := by
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hn_lt : (n : ℝ) < ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc ‖y - x‖ ^ 2
        ≤ (n : ℝ) * δ ^ 2 := hsum
      _ < ((n : ℝ) + 2) ^ 2 * δ ^ 2 := by nlinarith
      _ = (((n : ℝ) + 2) * δ) ^ 2 := by ring
      _ = r ^ 2 := by rw [hr_eq]
  nlinarith [norm_nonneg (y - x)]

end OpenRect

section SplitLast

/-- The linear equivalence splitting `EuclideanSpace ℝ (Fin (n + 1))` into its first `n`
coordinates in `EuclideanSpace ℝ (Fin n)` and its last coordinate in `ℝ`. -/
private def splitLastLinearEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) × ℝ where
  toFun x := (WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc), x (Fin.last n))
  invFun p := WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2)
  map_add' x y := Prod.ext (PiLp.ext fun _ ↦ rfl) rfl
  map_smul' c x := Prod.ext (PiLp.ext fun _ ↦ rfl) rfl
  left_inv x := PiLp.ext fun i ↦ by
    change Fin.snoc (Fin.init x.ofLp) (x.ofLp (Fin.last n)) i = x i
    rw [Fin.snoc_init_self]
  right_inv p := Prod.ext
    (PiLp.ext fun i ↦ by simp)
    (by simp)

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin (n + 1))` into
`EuclideanSpace ℝ (Fin n) × ℝ` by separating the last coordinate. -/
def splitLastCLE (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
  (splitLastLinearEquiv n).toContinuousLinearEquiv

/-- Explicit characterization of `Papers.arxiv_2204_08969.splitLastCLE` on elements. -/
theorem splitLastCLE_def (n : ℕ) :
    ⇑(splitLastCLE n) =
      fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc), x (Fin.last n)) :=
  (rfl)

@[simp, grind =]
theorem splitLastCLE_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    splitLastCLE n x = (WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc), x (Fin.last n)) :=
  (rfl)

@[simp, grind =]
theorem splitLastCLE_symm_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    (splitLastCLE n).symm p = WithLp.toLp 2 (Fin.snoc p.1.ofLp p.2) :=
  (rfl)

/-- `Papers.arxiv_2204_08969.splitLastCLE` sends the `j.castSucc`-th standard basis vector to
`(single j 1, 0)`. -/
theorem splitLastCLE_single_castSucc {n : ℕ} (j : Fin n) :
    splitLastCLE n (EuclideanSpace.single j.castSucc (1 : ℝ)) =
      (EuclideanSpace.single j (1 : ℝ), 0) := by
  rw [splitLastCLE_apply]
  refine Prod.ext (PiLp.ext fun i ↦ ?_) ?_
  · simp [EuclideanSpace.single, PiLp.single_apply, Fin.castSucc_inj]
  · simp [EuclideanSpace.single, (Fin.castSucc_lt_last j).ne]

/-- `Papers.arxiv_2204_08969.splitLastCLE` sends the last standard basis vector
`single (Fin.last n) 1` to
`(0, 1)`. -/
theorem splitLastCLE_single_last {n : ℕ} :
    splitLastCLE n (EuclideanSpace.single (Fin.last n) (1 : ℝ)) = (0, 1) := by
  rw [splitLastCLE_apply]
  refine Prod.ext (PiLp.ext fun i ↦ ?_) ?_
  · simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single]

/-- `Papers.arxiv_2204_08969.splitLastCLE` maps `openRect a b` into the product of
`openRect (Fin.init a) (Fin.init b)` with `Ioo (a (Fin.last n)) (b (Fin.last n))`. -/
theorem mapsTo_splitLastCLE_openRect {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    MapsTo (splitLastCLE n) (openRect a b)
      ((openRect (Fin.init a) (Fin.init b) : Opens (EuclideanSpace ℝ (Fin n))) ×ˢ
        (⟨Set.Ioo (a (Fin.last n)) (b (Fin.last n)), isOpen_Ioo⟩ : Opens ℝ)) := by
  intro x hx
  rw [splitLastCLE_apply]
  refine ⟨fun i ↦ ?_, hx (Fin.last n)⟩
  simpa [Fin.init_def] using hx i.castSucc

/-- The inverse of `Papers.arxiv_2204_08969.splitLastCLE` maps the product of
`openRect (Fin.init a) (Fin.init b)` and `Ioo (a (Fin.last n)) (b (Fin.last n))` into
`openRect a b`. -/
theorem mapsTo_splitLastCLE_symm_openRect {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    MapsTo (splitLastCLE n).symm
      ((openRect (Fin.init a) (Fin.init b) : Opens (EuclideanSpace ℝ (Fin n))) ×ˢ
        (⟨Set.Ioo (a (Fin.last n)) (b (Fin.last n)), isOpen_Ioo⟩ : Opens ℝ))
      (openRect a b) := by
  intro p hp i
  rw [splitLastCLE_symm_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2 (Fin.last n) ∈
      Set.Ioo (a (Fin.last n)) (b (Fin.last n))
    simpa only [Fin.snoc_last, Opens.coe_mk] using hp.2
  · change Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2 j.castSucc ∈
      Set.Ioo (a j.castSucc) (b j.castSucc)
    simpa only [Fin.snoc_castSucc, Fin.init_def] using hp.1 j

end SplitLast

section InducingHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- Continuous linear map taking a smooth test function `φ ∈ 𝓓(Ω, F)` to its `i`-th iterated
Fréchet derivative `iteratedFDeriv ℝ i φ ∈ 𝓓(Ω, E [×i]→L[ℝ] F)`. -/
private def iteratedFDerivTestCLM : (i : ℕ) → 𝓓(Ω, F) →L[ℝ] 𝓓(Ω, E [×i]→L[ℝ] F)
  | 0 =>
      TestFunction.postcompCLM
        (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | i + 1 =>
      TestFunction.postcompCLM
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ E)
          F).symm.toContinuousLinearEquiv.toContinuousLinearMap
        ∘L TestFunction.fderivCLM ℝ ⊤ ⊤ ∘L iteratedFDerivTestCLM i

private theorem coe_iteratedFDerivTestCLM (i : ℕ) (φ : 𝓓(Ω, F)) :
    ⇑(iteratedFDerivTestCLM i φ) = iteratedFDeriv ℝ i (φ : E → F) := by
  induction i with
  | zero =>
    ext x m
    simp [iteratedFDerivTestCLM, iteratedFDeriv_zero_apply]
  | succ i ih =>
    ext x m
    simp [iteratedFDerivTestCLM, iteratedFDeriv_succ_apply_left, ih]

/-- Any map into `𝓓_{K}(E, F)` (`K ⊆ Ω`) whose composition with `ofSupportedIn` into `𝓓(Ω, F)` is
continuous is itself continuous. -/
private theorem continuous_of_continuous_ofSupportedIn_comp {X : Type*} [TopologicalSpace X]
    {K : Compacts E} (hK : (K : Set E) ⊆ Ω) {Φ : X → 𝓓_{K}(E, F)}
    (hΦ : Continuous (fun x ↦ TestFunction.ofSupportedIn hK (Φ x))) :
    Continuous Φ := by
  rw [ContDiffMapSupportedIn.continuous_iff_comp]
  intro i
  have hcont : Continuous (fun x ↦
      TestFunction.toBoundedContinuousFunctionCLM ℝ
        (iteratedFDerivTestCLM i (TestFunction.ofSupportedIn hK (Φ x)))) :=
    (TestFunction.toBoundedContinuousFunctionCLM ℝ).continuous.comp
      ((iteratedFDerivTestCLM i).continuous.comp hΦ)
  refine hcont.congr fun x ↦ ?_
  ext y : 1
  dsimp only [Function.comp_apply]
  rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
  simp [coe_iteratedFDerivTestCLM]

end InducingHelpers

section PureFiberHelpers

/-- Pointwise vertical fiber integral `p ↦ ∫ s in c₀..p.2, g (p.1, s)` from the lower endpoint
`c₀`. -/
private def fiberPrimFun {α : Type*} (c₀ : ℝ) (g : α × ℝ → ℝ) (p : α × ℝ) : ℝ :=
  ∫ s in c₀..p.2, g (p.1, s)

private theorem fiberPrimFun_eq_zero_of_notMem {α : Type*} {S₁ : Set α} {c₀ c₁ d₁ c₁' d₁' : ℝ}
    (hc₀c₁' : c₀ < c₁') (hc₁'c₁ : c₁' < c₁) (hc₁d₁ : c₁ ≤ d₁) (hd₁d₁' : d₁ < d₁')
    {g : α × ℝ → ℝ} (hg_supp : ∀ p, p ∉ S₁ ×ˢ Set.Icc c₁ d₁ → g p = 0)
    (hg_zero : ∀ x', ∫ s, g (x', s) = 0) :
    (∀ p, p.2 ≤ c₁' → fiberPrimFun c₀ g p = 0) ∧
      (∀ p, d₁' ≤ p.2 → fiberPrimFun c₀ g p = 0) ∧
      (∀ p, p ∉ S₁ ×ˢ Set.Icc c₁' d₁' → fiberPrimFun c₀ g p = 0) := by
  have hleft : ∀ p : α × ℝ, p.2 ≤ c₁' → fiberPrimFun c₀ g p = 0 := by
    intro p hp
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans (by simp)
    have hs_le : s ≤ c₁' := (Set.mem_uIcc.mp hs).elim
      (fun h ↦ h.2.trans hp) (fun h ↦ h.2.trans hc₀c₁'.le)
    exact hg_supp (p.1, s) fun hmem ↦ (lt_of_le_of_lt hs_le hc₁'c₁).not_ge hmem.2.1
  have hright : ∀ p : α × ℝ, d₁' ≤ p.2 → fiberPrimFun c₀ g p = 0 := by
    intro p hp
    have hc₀p : c₀ ≤ p.2 := (hc₀c₁'.trans (hc₁'c₁.trans_le (hc₁d₁.trans (hd₁d₁'.le.trans hp)))).le
    rw [fiberPrimFun, intervalIntegral.integral_of_le hc₀p,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_]
    · exact hg_zero p.1
    · refine hg_supp (p.1, s) fun hmem ↦ hs ⟨?_, ?_⟩
      · exact hc₀c₁'.trans (hc₁'c₁.trans_le hmem.2.1)
      · exact hmem.2.2.trans (hd₁d₁'.le.trans hp)
  refine ⟨hleft, hright, fun p hp ↦ ?_⟩
  by_cases hp1 : p.1 ∈ S₁
  · have hp2 : p.2 ∉ Set.Icc c₁' d₁' := fun h2 ↦ hp ⟨hp1, h2⟩
    rcases not_and_or.mp hp2 with hlt | hgt
    · exact hleft p (not_le.mp hlt).le
    · exact hright p (not_le.mp hgt).le
  · refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ ?_).trans (by simp)
    exact hg_supp (p.1, s) fun hmem ↦ hp1 hmem.1

/-- A fixed nonnegative smooth test function on `Ioo c₀ d₀` (`c₀ < d₀`) with total integral `1`. -/
def intervalNormalizedBump {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀) :
    𝓓((⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
  (TestFunction.exists_nonneg_integral_eq_one (Ω := ⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩) (μ := volume)
    (n := ⊤) isOpen_Ioo (Set.nonempty_Ioo.mpr hc₀d₀) Subset.rfl).choose

/-- `Papers.arxiv_2204_08969.intervalNormalizedBump` is pointwise nonnegative. -/
theorem intervalNormalizedBump_nonneg {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀) (t : ℝ) :
    0 ≤ intervalNormalizedBump hc₀d₀ t :=
  (TestFunction.exists_nonneg_integral_eq_one (Ω := ⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩) (μ := volume)
    (n := ⊤) isOpen_Ioo (Set.nonempty_Ioo.mpr hc₀d₀) Subset.rfl).choose_spec.2.1 t

@[simp, grind =]
theorem integral_intervalNormalizedBump {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀) :
    ∫ t, intervalNormalizedBump hc₀d₀ t = 1 :=
  (TestFunction.exists_nonneg_integral_eq_one (Ω := ⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩) (μ := volume)
    (n := ⊤) isOpen_Ioo (Set.nonempty_Ioo.mpr hc₀d₀) Subset.rfl).choose_spec.2.2

/-- Given a compact `K ⊆ U' ×ˢ Ioo c₀ d₀`, extract strict interior bounds `c₀ < c₁ ≤ d₁ < d₀`
containing both `Prod.snd '' K` and `tsupport (intervalNormalizedBump hc₀d₀)`. -/
private theorem exists_compact_slab_bounds {X : Type*} [TopologicalSpace X] {U' : Opens X}
    {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀) {K : Set (X × ℝ)} (hK_compact : IsCompact K)
    (hK_sub : K ⊆ (U' : Set X) ×ˢ Set.Ioo c₀ d₀) :
    ∃ c₁ d₁ : ℝ, c₀ < c₁ ∧ c₁ ≤ d₁ ∧ d₁ < d₀ ∧
      Prod.snd '' K ⊆ Set.Icc c₁ d₁ ∧
      tsupport (intervalNormalizedBump hc₀d₀) ⊆ Set.Icc c₁ d₁ := by
  let χ := intervalNormalizedBump hc₀d₀
  set K₂ : Set ℝ := Prod.snd '' K ∪ tsupport χ ∪ {(c₀ + d₀) / 2}
  have hK₂_compact : IsCompact K₂ :=
    ((hK_compact.image continuous_snd).union χ.hasCompactSupport).union isCompact_singleton
  have hmid : (c₀ + d₀) / 2 ∈ K₂ := Or.inr (Set.mem_singleton _)
  have hK₂_ne : K₂.Nonempty := ⟨(c₀ + d₀) / 2, hmid⟩
  have hK₂_sub : K₂ ⊆ Set.Ioo c₀ d₀ := by
    rintro t ((⟨p, hp, rfl⟩ | htχ) | htsing)
    · exact (hK_sub hp).2
    · exact χ.tsupport_subset htχ
    · rw [Set.mem_singleton_iff.mp htsing]
      exact ⟨by linarith, by linarith⟩
  set c₁ := sInf K₂
  set d₁ := sSup K₂
  have hc₁_mem : c₁ ∈ Set.Ioo c₀ d₀ := hK₂_sub (hK₂_compact.sInf_mem hK₂_ne)
  have hd₁_mem : d₁ ∈ Set.Ioo c₀ d₀ := hK₂_sub (hK₂_compact.sSup_mem hK₂_ne)
  have hsub_Icc : K₂ ⊆ Set.Icc c₁ d₁ := fun t ht ↦
    ⟨csInf_le hK₂_compact.bddBelow ht, le_csSup hK₂_compact.bddAbove ht⟩
  exact ⟨c₁, d₁, hc₁_mem.1, (hsub_Icc hmid).1.trans (hsub_Icc hmid).2, hd₁_mem.2,
    (Set.subset_union_left.trans Set.subset_union_left).trans hsub_Icc,
    (Set.subset_union_right.trans Set.subset_union_left).trans hsub_Icc⟩

end PureFiberHelpers

section SmoothFiberHelpers

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Horizontal directional derivatives commute with tensoring by a fixed profile in the second
coordinate. -/
private theorem lineDerivOp_fst_prodSMulCLM {Ω : Opens E'} {O : Opens ℝ} {V : Opens (E' × ℝ)}
    (ψ : 𝓓(O, ℝ)) (hV : (Ω : Set E') ×ˢ (O : Set ℝ) ⊆ V) (φ : 𝓓(Ω, ℝ)) (v : E') :
    ∂_{((v, 0) : E' × ℝ)} (TestFunction.prodSMulCLM ψ hV φ) =
      TestFunction.prodSMulCLM ψ hV (∂_{v} φ) := by
  ext p
  rw [TestFunction.lineDerivOp_apply, TestFunction.prodSMulCLM_apply,
    TestFunction.lineDerivOp_apply, smul_eq_mul]
  have hd : HasDerivAt (fun r : ℝ ↦ φ (p.1 + r • v)) (lineDeriv ℝ (φ : E' → ℝ) p.1 v) 0 :=
    (φ.contDiff.differentiable (by simp) p.1).lineDifferentiableAt.hasLineDerivAt
  have hline : HasLineDerivAt ℝ (TestFunction.prodSMulCLM ψ hV φ)
      (ψ p.2 * lineDeriv ℝ (φ : E' → ℝ) p.1 v) p (v, 0) :=
    (hd.const_mul (ψ p.2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp [TestFunction.prodSMulCLM_apply, smul_eq_mul])
  exact hline.lineDeriv

/-- Shifted fixed-length interval integral `p ↦ ∫ u in 0..L, g (p - (0, u))`, which agrees with
`fiberPrimFun c₀ g` on `{p | p.2 < d₁' + 1}` when `g` vanishes below `c₁'` and
`L = d₁' + 1 - c₁'`. -/
private def shiftedFiberPrimFun (L : ℝ) (g : E' × ℝ → ℝ) (p : E' × ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..L, g (p - (0, u))

private theorem shiftedFiberPrimFun_smooth_and_bound {L : ℝ} (hL : 0 ≤ L) {g : E' × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (M : ℕ → ℝ)
    (hM : ∀ k q, ‖iteratedFDeriv ℝ k g q‖ ≤ M k) :
    ContDiff ℝ ∞ (shiftedFiberPrimFun L g) ∧
      ∀ i p, ‖iteratedFDeriv ℝ i (shiftedFiberPrimFun L g) p‖ ≤ L * M i := by
  set u : ℝ → (E' × ℝ) → ℝ := fun s q ↦ g (q - (0, s))
  have hu_smooth : ∀ s, ContDiff ℝ ∞ (u s) := fun s ↦
    hg.comp (contDiff_id.sub contDiff_const)
  have hu_fderiv : ∀ k s q, iteratedFDeriv ℝ k (u s) q = iteratedFDeriv ℝ k g (q - (0, s)) :=
    fun k s q ↦ iteratedFDeriv_comp_sub k ((0, s) : E' × ℝ) q
  have hmeas : ∀ (k : ℕ) (x : E' × ℝ),
      AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (u s) x)
        (volume.restrict (Set.uIoc 0 L)) := by
    intro k x
    have hc : Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ k (u s) x) := by
      simp_rw [hu_fderiv]
      exact (hg.continuous_iteratedFDeriv (by simp)).comp (by fun_prop)
    exact hc.aestronglyMeasurable
  have hub : ∀ k : ℕ, ∀ᵐ s ∂volume.restrict (Set.uIoc 0 L),
      ∀ x, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ M k :=
    fun k ↦ Filter.Eventually.of_forall fun s x ↦ by rw [hu_fderiv]; exact hM k _
  refine ⟨contDiff_infty.mpr fun N ↦ ?_, fun i p ↦ ?_⟩
  · exact TauCeti.contDiff_intervalIntegral
      (Filter.Eventually.of_forall fun s ↦ (hu_smooth s).of_le (by simp))
      (fun k _ x ↦ hmeas k x)
      (fun k _ ↦ intervalIntegrable_const)
      (fun k _ ↦ hub k)
  · have hiter := TauCeti.iteratedFDeriv_intervalIntegral (N := i)
      (Filter.Eventually.of_forall fun s ↦ (hu_smooth s).of_le (by simp))
      (fun k _ x ↦ hmeas k x)
      (fun k _ ↦ intervalIntegrable_const)
      (fun k _ ↦ hub k) le_rfl
    change ‖iteratedFDeriv ℝ i (fun x ↦ ∫ s in (0 : ℝ)..L, u s x) p‖ ≤ L * M i
    rw [hiter]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L)
      (C := M i) (f := fun s ↦ iteratedFDeriv ℝ i (u s) p) fun s _ ↦ by
        rw [hu_fderiv]
        exact hM i _
    simpa [sub_zero, abs_of_nonneg hL, mul_comm (M i) L] using hle

omit [NormedSpace ℝ E'] in
private theorem fiberPrimFun_eq_shiftedFiberPrimFun {S₁ : Set E'} {c₀ c₁ d₁ c₁' d₁' : ℝ}
    (hc₀c₁' : c₀ < c₁') (hc₁'c₁ : c₁' < c₁) {g : E' × ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : ∀ p, p ∉ S₁ ×ˢ Set.Icc c₁ d₁ → g p = 0) {p : E' × ℝ} (hp : p.2 < d₁' + 1) :
    fiberPrimFun c₀ g p = shiftedFiberPrimFun (d₁' + 1 - c₁') g p := by
  set L := d₁' + 1 - c₁' with hL_def
  have hslice_cont : Continuous (fun s : ℝ ↦ g (p.1, s)) :=
    hg_cont.comp (continuous_const.prodMk continuous_id)
  have hsub : shiftedFiberPrimFun L g p = ∫ s in (p.2 - L)..p.2, g (p.1, s) := by
    calc shiftedFiberPrimFun L g p
        = ∫ u in (0 : ℝ)..L, g (p.1, p.2 - u) :=
          intervalIntegral.integral_congr fun u _ ↦ by
            congr 1
            ext <;> simp
      _ = ∫ s in (p.2 - L)..(p.2 - 0), g (p.1, s) :=
          intervalIntegral.integral_comp_sub_left (fun s ↦ g (p.1, s)) p.2
      _ = ∫ s in (p.2 - L)..p.2, g (p.1, s) := by rw [sub_zero]
  rw [hsub, fiberPrimFun,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hslice_cont.intervalIntegrable c₀ c₁') (hslice_cont.intervalIntegrable c₁' p.2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hslice_cont.intervalIntegrable (p.2 - L) c₁') (hslice_cont.intervalIntegrable c₁' p.2)]
  have hz₁ : ∫ s in c₀..c₁', g (p.1, s) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans (by simp)
    rw [Set.uIcc_of_le hc₀c₁'.le] at hs
    exact hg_supp (p.1, s) fun hmem ↦ (lt_of_le_of_lt hs.2 hc₁'c₁).not_ge hmem.2.1
  have hz₂ : ∫ s in (p.2 - L)..c₁', g (p.1, s) = 0 := by
    have hlt : p.2 - L < c₁' := by linarith [hL_def]
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans (by simp)
    rw [Set.uIcc_of_le hlt.le] at hs
    exact hg_supp (p.1, s) fun hmem ↦ (lt_of_le_of_lt hs.2 hc₁'c₁).not_ge hmem.2.1
  rw [hz₁, hz₂]

private theorem fiberPrimFun_smooth_and_bound {S₁ : Set E'} {c₀ c₁ d₁ c₁' d₁' : ℝ}
    (hc₀c₁' : c₀ < c₁') (hc₁'c₁ : c₁' < c₁) (hc₁d₁ : c₁ ≤ d₁) (hd₁d₁' : d₁ < d₁')
    {g : E' × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg_supp : ∀ p, p ∉ S₁ ×ˢ Set.Icc c₁ d₁ → g p = 0)
    (hg_zero : ∀ x', ∫ s, g (x', s) = 0)
    (M : ℕ → ℝ) (hM_nn : ∀ k, 0 ≤ M k) (hM : ∀ k q, ‖iteratedFDeriv ℝ k g q‖ ≤ M k) :
    ContDiff ℝ ∞ (fiberPrimFun c₀ g) ∧
      ∀ i p, ‖iteratedFDeriv ℝ i (fiberPrimFun c₀ g) p‖ ≤ (d₁' + 1 - c₁') * M i := by
  set L := d₁' + 1 - c₁' with hL_def
  have hL : 0 ≤ L := by linarith [hL_def]
  obtain ⟨hH_smooth, hH_bound⟩ := shiftedFiberPrimFun_smooth_and_bound hL hg M hM
  obtain ⟨_, hright, _⟩ := fiberPrimFun_eq_zero_of_notMem hc₀c₁' hc₁'c₁ hc₁d₁ hd₁d₁' hg_supp hg_zero
  set U₁ : Set (E' × ℝ) := {p | p.2 < d₁' + 1}
  set U₂ : Set (E' × ℝ) := {p | d₁' < p.2}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_snd continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_snd
  have hcov : U₁ ∪ U₂ = Set.univ := Set.eq_univ_of_forall fun p ↦ by
    rcases lt_or_ge p.2 (d₁' + 1) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (show d₁' < p.2 by linarith)
  have heq₁ : EqOn (fiberPrimFun c₀ g) (shiftedFiberPrimFun L g) U₁ := fun p hp ↦
    fiberPrimFun_eq_shiftedFiberPrimFun hc₀c₁' hc₁'c₁ hg.continuous hg_supp hp
  have heq₂ : EqOn (fiberPrimFun c₀ g) 0 U₂ := fun p (hp : d₁' < p.2) ↦ hright p hp.le
  have hsmooth : ContDiff ℝ ∞ (fiberPrimFun c₀ g) :=
    contDiff_of_contDiffOn_union_of_isOpen (hH_smooth.contDiffOn.congr heq₁)
      ((contDiffOn_const (c := (0 : ℝ))).congr heq₂) hcov hU₁ hU₂
  refine ⟨hsmooth, fun i p ↦ ?_⟩
  rcases (hcov ▸ Set.mem_univ p : p ∈ U₁ ∪ U₂) with hp₁ | hp₂
  · have hev : fiberPrimFun c₀ g =ᶠ[𝓝 p] shiftedFiberPrimFun L g :=
      Filter.eventuallyEq_of_mem (hU₁.mem_nhds hp₁) fun q hq ↦ heq₁ hq
    rw [(hev.iteratedFDeriv ℝ i).self_of_nhds]
    exact hH_bound i p
  · have hev : fiberPrimFun c₀ g =ᶠ[𝓝 p] (0 : E' × ℝ → ℝ) :=
      Filter.eventuallyEq_of_mem (hU₂.mem_nhds hp₂) fun q hq ↦ heq₂ hq
    rw [(hev.iteratedFDeriv ℝ i).self_of_nhds]
    simpa using mul_nonneg hL (hM_nn i)

end SmoothFiberHelpers

section FiberOperators

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- Fiber integration `φ ↦ (x' ↦ ∫ s, φ (x', s))` on `U' ×ˢ Ioo c₀ d₀` as a continuous linear map
`𝓓(U' ×ˢ ⟨Ioo c₀ d₀, isOpen_Ioo⟩, ℝ) →L[ℝ] 𝓓(U', ℝ)`, realized via partial pairing with the
constant distribution `1` on `Ioo c₀ d₀`. -/
def fiberIntegralCLM (U' : Opens E') (c₀ d₀ : ℝ) :
    𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ) →L[ℝ] 𝓓(U', ℝ) :=
  Distribution.partialPairing
    (Distribution.ofFun ⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ (fun _ ↦ (1 : ℝ)) volume ⊤) subset_rfl

/-- Explicit definition of `Papers.arxiv_2204_08969.fiberIntegralCLM` in terms of
`Distribution.partialPairing`. -/
theorem fiberIntegralCLM_def (U' : Opens E') (c₀ d₀ : ℝ) :
    fiberIntegralCLM U' c₀ d₀ =
      Distribution.partialPairing
        (Distribution.ofFun ⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ (fun _ ↦ (1 : ℝ)) volume ⊤) subset_rfl :=
  (rfl)

@[simp, grind =]
theorem fiberIntegralCLM_apply (U' : Opens E') (c₀ d₀ : ℝ)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (x' : E') :
    fiberIntegralCLM U' c₀ d₀ φ x' = ∫ s, φ (x', s) := by
  rw [fiberIntegralCLM_def, Distribution.partialPairing_apply,
    Distribution.ofFun_apply (locallyIntegrableOn_const (1 : ℝ))]
  simp

/-- Horizontal directional derivatives commute with `Papers.arxiv_2204_08969.fiberIntegralCLM`. -/
theorem lineDerivOp_fiberIntegralCLM (U' : Opens E') (c₀ d₀ : ℝ)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (v : E') :
    ∂_{v} (fiberIntegralCLM U' c₀ d₀ φ) =
      fiberIntegralCLM U' c₀ d₀ (∂_{((v, 0) : E' × ℝ)} φ) :=
  Distribution.lineDerivOp_partialPairing _ φ v

@[simp]
theorem fiberIntegralCLM_lineDerivOp_zero_one (U' : Opens E') (c₀ d₀ : ℝ)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    fiberIntegralCLM U' c₀ d₀ (∂_{((0, 1) : E' × ℝ)} φ) = 0 := by
  rw [fiberIntegralCLM_def, Distribution.partialPairing_lineDerivOp_zero_prod,
    Distribution.lineDerivOp_ofFun_const volume (1 : ℝ) (1 : ℝ)]
  ext x'
  simp

/-- On a tensor product `prodSMulCLM χ subset_rfl ψ` with `∫ s, χ s = 1`, `fiberIntegralCLM`
recovers `ψ`. -/
theorem fiberIntegralCLM_prodSMulCLM (U' : Opens E') {c₀ d₀ : ℝ}
    {χ : 𝓓((⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)} (hχ : ∫ s, χ s = 1) (ψ : 𝓓(U', ℝ)) :
    fiberIntegralCLM U' c₀ d₀ (TestFunction.prodSMulCLM χ subset_rfl ψ) = ψ := by
  ext x'
  rw [fiberIntegralCLM_def, Distribution.partialPairing_prodSMulCLM_apply,
    Distribution.ofFun_apply (locallyIntegrableOn_const (1 : ℝ))]
  simp [hχ]

/-- Continuous linear projection `φ ↦ φ - (χ ⊗ fiberIntegralCLM φ)` onto test functions on
`U' ×ˢ Ioo c₀ d₀` with vanishing integral along every vertical fiber. -/
def fiberMeanZeroCLM (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀) :
    𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ) →L[ℝ]
      𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
  ContinuousLinearMap.id ℝ _ -
    TestFunction.prodSMulCLM (intervalNormalizedBump hc₀d₀) subset_rfl ∘L
      fiberIntegralCLM U' c₀ d₀

/-- Operator-level decomposition of `Papers.arxiv_2204_08969.fiberMeanZeroCLM`. -/
theorem fiberMeanZeroCLM_def (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀) :
    fiberMeanZeroCLM U' hc₀d₀ =
      ContinuousLinearMap.id ℝ _ -
        TestFunction.prodSMulCLM (intervalNormalizedBump hc₀d₀) subset_rfl ∘L
          fiberIntegralCLM U' c₀ d₀ :=
  (rfl)

/-- Evaluation of `Papers.arxiv_2204_08969.fiberMeanZeroCLM` on a test function `φ`. -/
theorem fiberMeanZeroCLM_apply (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    fiberMeanZeroCLM U' hc₀d₀ φ =
      φ - TestFunction.prodSMulCLM (intervalNormalizedBump hc₀d₀) subset_rfl
        (fiberIntegralCLM U' c₀ d₀ φ) :=
  (rfl)

@[simp, grind =]
theorem fiberMeanZeroCLM_apply_apply (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (p : E' × ℝ) :
    fiberMeanZeroCLM U' hc₀d₀ φ p =
      φ p - intervalNormalizedBump hc₀d₀ p.2 * ∫ s, φ (p.1, s) := by
  simp [fiberMeanZeroCLM_apply, smul_eq_mul]

@[simp]
theorem fiberIntegralCLM_fiberMeanZeroCLM (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    fiberIntegralCLM U' c₀ d₀ (fiberMeanZeroCLM U' hc₀d₀ φ) = 0 := by
  rw [fiberMeanZeroCLM_apply, map_sub,
    fiberIntegralCLM_prodSMulCLM U' (integral_intervalNormalizedBump hc₀d₀), sub_self]

/-- Every vertical slice of `Papers.arxiv_2204_08969.fiberMeanZeroCLM U' hc₀d₀ φ` has zero
total integral. -/
theorem integral_fiberMeanZeroCLM_slice (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (x' : E') :
    ∫ s, fiberMeanZeroCLM U' hc₀d₀ φ (x', s) = 0 := by
  simpa only [fiberIntegralCLM_apply, zero_apply] using
    DFunLike.congr_fun (fiberIntegralCLM_fiberMeanZeroCLM U' hc₀d₀ φ) x'

@[simp]
theorem fiberMeanZeroCLM_lineDerivOp_zero_one (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    fiberMeanZeroCLM U' hc₀d₀ (∂_{((0, 1) : E' × ℝ)} φ) = ∂_{((0, 1) : E' × ℝ)} φ := by
  rw [fiberMeanZeroCLM_apply, fiberIntegralCLM_lineDerivOp_zero_one, map_zero, sub_zero]

/-- Horizontal directional derivatives commute with `Papers.arxiv_2204_08969.fiberMeanZeroCLM`. -/
theorem lineDerivOp_fst_fiberMeanZeroCLM (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (v : E') :
    ∂_{((v, 0) : E' × ℝ)} (fiberMeanZeroCLM U' hc₀d₀ φ) =
      fiberMeanZeroCLM U' hc₀d₀ (∂_{((v, 0) : E' × ℝ)} φ) := by
  rw [fiberMeanZeroCLM_apply, fiberMeanZeroCLM_apply, TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
    map_sub, ← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
    ← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
    lineDerivOp_fst_prodSMulCLM, lineDerivOp_fiberIntegralCLM]

private theorem fiberMeanZero_eq_zero_outside_slab (U' : Opens E') {c₀ d₀ c₁ d₁ : ℝ}
    (hc₀d₀ : c₀ < d₀) {K : Set (E' × ℝ)}
    (hK_snd : Prod.snd '' K ⊆ Set.Icc c₁ d₁)
    (hχ_sub : tsupport (intervalNormalizedBump hc₀d₀) ⊆ Set.Icc c₁ d₁)
    {φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)}
    (hφ_supp : ∀ p, p ∉ K → φ p = 0) :
    ∀ p, p ∉ (Prod.fst '' K) ×ˢ Set.Icc c₁ d₁ → fiberMeanZeroCLM U' hc₀d₀ φ p = 0 := by
  intro p hp
  rw [fiberMeanZeroCLM_apply_apply]
  by_cases hp1 : p.1 ∈ Prod.fst '' K
  · have hp2 : p.2 ∉ Set.Icc c₁ d₁ := fun h2 ↦ hp ⟨hp1, h2⟩
    have hφp : φ p = 0 := hφ_supp p fun hpK ↦ hp2 (hK_snd ⟨p, hpK, rfl⟩)
    have hχp : intervalNormalizedBump hc₀d₀ p.2 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hp2 (hχ_sub hmem)
    simp [hφp, hχp]
  · have hφ_slice : ∀ s, φ (p.1, s) = 0 := fun s ↦
      hφ_supp (p.1, s) fun hpK ↦ hp1 ⟨(p.1, s), hpK, rfl⟩
    simp [show φ p = 0 from hφ_slice p.2, hφ_slice]

private theorem fiberPrimTestFun_props (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ContDiff ℝ ∞ (fiberPrimFun c₀ (fiberMeanZeroCLM U' hc₀d₀ φ)) ∧
      HasCompactSupport (fiberPrimFun c₀ (fiberMeanZeroCLM U' hc₀d₀ φ)) ∧
      tsupport (fiberPrimFun c₀ (fiberMeanZeroCLM U' hc₀d₀ φ)) ⊆
        (U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ)) := by
  let Qφ := fiberMeanZeroCLM U' hc₀d₀ φ
  obtain ⟨c₁, d₁, hc₀c₁, hc₁d₁, hd₁d₀, hK_snd, hχ_sub⟩ :=
    exists_compact_slab_bounds hc₀d₀ φ.hasCompactSupport φ.tsupport_subset
  set c₁' := (c₀ + c₁) / 2 with hc₁'_def
  set d₁' := (d₁ + d₀) / 2 with hd₁'_def
  have hc₀c₁' : c₀ < c₁' := by linarith [hc₁'_def]
  have hc₁'c₁ : c₁' < c₁ := by linarith [hc₁'_def]
  have hd₁d₁' : d₁ < d₁' := by linarith [hd₁'_def]
  have hd₁'d₀ : d₁' < d₀ := by linarith [hd₁'_def]
  have hQ_supp : ∀ p, p ∉ (Prod.fst '' tsupport φ) ×ˢ Set.Icc c₁ d₁ → Qφ p = 0 :=
    fiberMeanZero_eq_zero_outside_slab U' hc₀d₀ hK_snd hχ_sub fun p hp ↦
      image_eq_zero_of_notMem_tsupport hp
  choose M hM using fun k : ℕ ↦
    (Qφ.contDiff.continuous_iteratedFDeriv (m := k) (by simp)).norm
      |>.bddAbove_range_of_hasCompactSupport (Qφ.hasCompactSupport.iteratedFDeriv k).norm
  have hsmooth : ContDiff ℝ ∞ (fiberPrimFun c₀ Qφ) :=
    (fiberPrimFun_smooth_and_bound hc₀c₁' hc₁'c₁ hc₁d₁ hd₁d₁' Qφ.contDiff hQ_supp
      (integral_fiberMeanZeroCLM_slice U' hc₀d₀ φ) (fun k ↦ |M k|) (fun k ↦ abs_nonneg _)
      (fun k q ↦ (hM k ⟨q, rfl⟩).trans (le_abs_self _))).1
  have hzero_out : ∀ p, p ∉ (Prod.fst '' tsupport φ) ×ˢ Set.Icc c₁' d₁' →
      fiberPrimFun c₀ Qφ p = 0 :=
    (fiberPrimFun_eq_zero_of_notMem hc₀c₁' hc₁'c₁ hc₁d₁ hd₁d₁' hQ_supp
      (integral_fiberMeanZeroCLM_slice U' hc₀d₀ φ)).2.2
  have hK_out_compact : IsCompact ((Prod.fst '' tsupport φ) ×ˢ Set.Icc c₁' d₁') :=
    (φ.hasCompactSupport.image continuous_fst).prod isCompact_Icc
  have hK_out_sub : (Prod.fst '' tsupport φ) ×ˢ Set.Icc c₁' d₁' ⊆
      (U' : Set E') ×ˢ Set.Ioo c₀ d₀ :=
    Set.prod_mono (Set.image_subset_iff.mpr fun p hp ↦ (φ.tsupport_subset hp).1)
      (Set.Icc_subset_Ioo hc₀c₁' hd₁'d₀)
  have hsupp_sub : tsupport (fiberPrimFun c₀ Qφ) ⊆
      (Prod.fst '' tsupport φ) ×ˢ Set.Icc c₁' d₁' :=
    closure_minimal (fun p hp ↦ by_contra fun hnot ↦ hp (hzero_out p hnot))
      hK_out_compact.isClosed
  exact ⟨hsmooth, HasCompactSupport.intro hK_out_compact hzero_out, hsupp_sub.trans hK_out_sub⟩

/-- Bundled test function on `U' ×ˢ Ioo c₀ d₀` given by `p ↦ ∫ s in c₀..p.2, Q φ (p.1, s)`. -/
private def fiberPrimTestFun (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
  ⟨fiberPrimFun c₀ (fiberMeanZeroCLM U' hc₀d₀ φ),
    (fiberPrimTestFun_props U' hc₀d₀ φ).1,
    (fiberPrimTestFun_props U' hc₀d₀ φ).2.1,
    (fiberPrimTestFun_props U' hc₀d₀ φ).2.2⟩

/-- The fiber-primitive operator `J` on `U' ×ˢ Ioo c₀ d₀`, sending `φ` to the compactly supported
smooth function `p ↦ ∫ s in c₀..p.2, fiberMeanZeroCLM U' hc₀d₀ φ (p.1, s)` as a continuous linear
map on `𝓓(U' ×ˢ ⟨Ioo c₀ d₀, isOpen_Ioo⟩, ℝ)`. -/
def fiberPrimitiveCLM (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀) :
    𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ) →L[ℝ]
      𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
  TestFunction.mkCLM ℝ (fiberPrimTestFun U' hc₀d₀)
    (fun φ ψ ↦ by
      ext p
      change ∫ s in c₀..p.2, fiberMeanZeroCLM U' hc₀d₀ (φ + ψ) (p.1, s) =
        (∫ s in c₀..p.2, fiberMeanZeroCLM U' hc₀d₀ φ (p.1, s)) +
          ∫ s in c₀..p.2, fiberMeanZeroCLM U' hc₀d₀ ψ (p.1, s)
      rw [map_add]
      exact intervalIntegral.integral_add
        (((fiberMeanZeroCLM U' hc₀d₀ φ).continuous.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable c₀ p.2)
        (((fiberMeanZeroCLM U' hc₀d₀ ψ).continuous.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable c₀ p.2))
    (fun c φ ↦ by
      ext p
      change ∫ s in c₀..p.2, fiberMeanZeroCLM U' hc₀d₀ (c • φ) (p.1, s) =
        c * ∫ s in c₀..p.2, fiberMeanZeroCLM U' hc₀d₀ φ (p.1, s)
      rw [map_smul]
      simp [smul_eq_mul])
    (fun K hK ↦ by
      obtain ⟨c₁, d₁, hc₀c₁, hc₁d₁, hd₁d₀, hK_snd, hχ_sub⟩ :=
        exists_compact_slab_bounds hc₀d₀ K.isCompact hK
      set c₁' := (c₀ + c₁) / 2 with hc₁'_def
      set d₁' := (d₁ + d₀) / 2 with hd₁'_def
      have hc₀c₁' : c₀ < c₁' := by linarith [hc₁'_def]
      have hc₁'c₁ : c₁' < c₁ := by linarith [hc₁'_def]
      have hd₁d₁' : d₁ < d₁' := by linarith [hd₁'_def]
      have hd₁'d₀ : d₁' < d₀ := by linarith [hd₁'_def]
      let K₁ : Compacts E' := K.map Prod.fst continuous_fst
      have hK₁_sub : (K₁ : Set E') ⊆ U' := by
        rintro _ ⟨p, hp, rfl⟩
        exact (hK hp).1
      let K_mid : Compacts (E' × ℝ) :=
        ⟨(K₁ : Set E') ×ˢ Set.Icc c₁ d₁, K₁.isCompact.prod isCompact_Icc⟩
      let K_out : Compacts (E' × ℝ) :=
        ⟨(K₁ : Set E') ×ˢ Set.Icc c₁' d₁', K₁.isCompact.prod isCompact_Icc⟩
      have hK_mid_sub : (K_mid : Set (E' × ℝ)) ⊆
          (U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ)) :=
        Set.prod_mono hK₁_sub (Set.Icc_subset_Ioo hc₀c₁ hd₁d₀)
      have hK_out_sub : (K_out : Set (E' × ℝ)) ⊆
          (U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ)) :=
        Set.prod_mono hK₁_sub (Set.Icc_subset_Ioo hc₀c₁' hd₁'d₀)
      let Q_K (f : 𝓓_{K}(E' × ℝ, ℝ)) : 𝓓_{K_mid}(E' × ℝ, ℝ) :=
        ⟨fiberMeanZeroCLM U' hc₀d₀ (TestFunction.ofSupportedIn hK f),
          (fiberMeanZeroCLM U' hc₀d₀ (TestFunction.ofSupportedIn hK f)).contDiff,
          fiberMeanZero_eq_zero_outside_slab U' hc₀d₀ hK_snd hχ_sub fun p hp ↦ f.zero_on_compl hp⟩
      have hQ_K_cont : Continuous Q_K :=
        continuous_of_continuous_ofSupportedIn_comp hK_mid_sub
          ((fiberMeanZeroCLM U' hc₀d₀).continuous.comp (TestFunction.continuous_ofSupportedIn hK))
      have hQ_K_zero : Q_K 0 = 0 := by
        ext p
        change fiberMeanZeroCLM U' hc₀d₀ (TestFunction.ofSupportedIn hK 0) p = 0
        have h0 : TestFunction.ofSupportedIn hK (0 : 𝓓_{K}(E' × ℝ, ℝ)) = 0 := by ext q; rfl
        rw [h0, map_zero, zero_apply]
      have hΨ_aux (f : 𝓓_{K}(E' × ℝ, ℝ)) :
          ContDiff ℝ ∞ (fiberPrimFun c₀ (Q_K f)) ∧
            (∀ i p, ‖iteratedFDeriv ℝ i (fiberPrimFun c₀ (Q_K f)) p‖ ≤
              (d₁' + 1 - c₁') * N[ℝ]_{K_mid, i} (Q_K f)) ∧
            EqOn (fiberPrimFun c₀ (Q_K f)) 0 (K_out : Set (E' × ℝ))ᶜ := by
        have hsupp_mid : ∀ p, p ∉ (K₁ : Set E') ×ˢ Set.Icc c₁ d₁ → Q_K f p = 0 :=
          fun p hp ↦ (Q_K f).zero_on_compl hp
        have hmean : ∀ x', ∫ s, Q_K f (x', s) = 0 :=
          integral_fiberMeanZeroCLM_slice U' hc₀d₀ (TestFunction.ofSupportedIn hK f)
        have hsb := fiberPrimFun_smooth_and_bound hc₀c₁' hc₁'c₁ hc₁d₁ hd₁d₁' (Q_K f).contDiff
          hsupp_mid hmean (fun k ↦ N[ℝ]_{K_mid, k} (Q_K f)) (fun k ↦ apply_nonneg _ _)
          (fun k q ↦ ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
        exact ⟨hsb.1, hsb.2, (fiberPrimFun_eq_zero_of_notMem hc₀c₁' hc₁'c₁ hc₁d₁ hd₁d₁'
          hsupp_mid hmean).2.2⟩
      let Ψ : 𝓓_{K}(E' × ℝ, ℝ) →+ 𝓓_{K_out}(E' × ℝ, ℝ) :=
        { toFun f := ⟨fiberPrimFun c₀ (Q_K f), (hΨ_aux f).1, (hΨ_aux f).2.2⟩
          map_zero' := by
            ext p
            change ∫ s in c₀..p.2, Q_K 0 (p.1, s) = 0
            simp [hQ_K_zero]
          map_add' f₁ f₂ := by
            ext p
            change ∫ s in c₀..p.2, fiberMeanZeroCLM U' hc₀d₀
                (TestFunction.ofSupportedIn hK (f₁ + f₂)) (p.1, s) =
              (∫ s in c₀..p.2,
                fiberMeanZeroCLM U' hc₀d₀ (TestFunction.ofSupportedIn hK f₁) (p.1, s)) +
                ∫ s in c₀..p.2,
                  fiberMeanZeroCLM U' hc₀d₀ (TestFunction.ofSupportedIn hK f₂) (p.1, s)
            have hadd : TestFunction.ofSupportedIn hK (f₁ + f₂) =
                TestFunction.ofSupportedIn hK f₁ + TestFunction.ofSupportedIn hK f₂ := rfl
            rw [hadd, map_add]
            exact intervalIntegral.integral_add
              (((Q_K f₁).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
                c₀ p.2)
              (((Q_K f₂).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
                c₀ p.2) }
      have hΨ_cont : Continuous Ψ := by
        apply continuous_of_continuousAt_zero Ψ
        rw [ContinuousAt, map_zero,
          (ContDiffMapSupportedIn.withSeminorms ℝ (E' × ℝ) ℝ ⊤ K_out).tendsto_nhds]
        intro i ε hε
        set L := d₁' + 1 - c₁' with hL_def
        have hL_pos : 0 < L := by linarith [hL_def]
        have hsem_cont : Continuous (fun f : 𝓓_{K}(E' × ℝ, ℝ) ↦ N[ℝ]_{K_mid, i} (Q_K f)) :=
          ((ContDiffMapSupportedIn.withSeminorms ℝ (E' × ℝ) ℝ ⊤ K_mid).continuous_seminorm i).comp
            hQ_K_cont
        have hnhds : {f : 𝓓_{K}(E' × ℝ, ℝ) | N[ℝ]_{K_mid, i} (Q_K f) < ε / L} ∈ 𝓝 0 := by
          refine (isOpen_lt hsem_cont continuous_const).mem_nhds ?_
          change N[ℝ]_{K_mid, i} (Q_K 0) < ε / L
          rw [hQ_K_zero, map_zero]
          exact div_pos hε hL_pos
        filter_upwards [hnhds] with f hf
        simp only [sub_zero]
        have hle : N[ℝ]_{K_out, i} (Ψ f) ≤ L * N[ℝ]_{K_mid, i} (Q_K f) :=
          ((Ψ f).seminorm_top_le_iff ℝ (mul_nonneg hL_pos.le (apply_nonneg _ _)) i).mpr
            fun p _ ↦ (hΨ_aux f).2.1 i p
        exact lt_of_le_of_lt hle (by rwa [mul_comm, ← lt_div_iff₀ hL_pos])
      exact ((TestFunction.continuous_ofSupportedIn hK_out_sub).comp hΨ_cont).congr fun f ↦ by
        ext p
        rfl)

@[simp, grind =]
theorem fiberPrimitiveCLM_apply (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (p : E' × ℝ) :
    fiberPrimitiveCLM U' hc₀d₀ φ p = ∫ s in c₀..p.2, fiberMeanZeroCLM U' hc₀d₀ φ (p.1, s) :=
  (rfl)

/-- Differentiating `fiberPrimitiveCLM U' hc₀d₀ φ` in the vertical direction `(0, 1)` recovers
`fiberMeanZeroCLM U' hc₀d₀ φ`. -/
theorem lineDerivOp_zero_one_fiberPrimitiveCLM (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∂_{((0, 1) : E' × ℝ)} (fiberPrimitiveCLM U' hc₀d₀ φ) = fiberMeanZeroCLM U' hc₀d₀ φ := by
  ext p
  rw [TestFunction.lineDerivOp_apply]
  let g : ℝ → ℝ := fun s ↦ fiberMeanZeroCLM U' hc₀d₀ φ (p.1, s)
  have hg_cont : Continuous g :=
    (fiberMeanZeroCLM U' hc₀d₀ φ).continuous.comp (continuous_const.prodMk continuous_id)
  have hftc : HasDerivAt (fun τ ↦ ∫ s in c₀..τ, g s) (g (p.2 + 0)) (p.2 + 0) := by
    rw [add_zero]
    exact intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable c₀ p.2)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 p.2)) hg_cont.continuousAt
  have hadd : HasDerivAt (fun r : ℝ ↦ p.2 + r) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add p.2
  have hcomp := (hftc.comp (0 : ℝ) hadd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ by
      change fiberPrimitiveCLM U' hc₀d₀ φ (p + r • (0, 1)) = ∫ s in c₀..p.2 + r, g s
      rw [fiberPrimitiveCLM_apply]
      simp [g])
  rw [add_zero, mul_one] at hcomp
  exact HasLineDerivAt.lineDeriv hcomp

@[simp]
theorem fiberPrimitiveCLM_lineDerivOp_zero_one (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    fiberPrimitiveCLM U' hc₀d₀ (∂_{((0, 1) : E' × ℝ)} φ) = φ := by
  ext p
  rw [fiberPrimitiveCLM_apply, fiberMeanZeroCLM_lineDerivOp_zero_one]
  have hO : MapsTo Prod.snd
      ((U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ) : Opens (E' × ℝ)) : Set (E' × ℝ))
      (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ) :=
    fun _ hq ↦ hq.2
  let ψ : 𝓓((⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ) := TestFunction.sliceRight hO φ p.1
  have hderiv : ∀ s ∈ Set.uIcc c₀ p.2,
      HasDerivAt (fun τ ↦ φ (p.1, τ)) ((∂_{((0, 1) : E' × ℝ)} φ) (p.1, s)) s := by
    intro s _
    have hd : HasDerivAt (ψ : ℝ → ℝ) (deriv (ψ : ℝ → ℝ) s) s :=
      (ψ.contDiff.differentiable (by simp) s).hasDerivAt
    have hd_eq : deriv (ψ : ℝ → ℝ) s = (∂_{((0, 1) : E' × ℝ)} φ) (p.1, s) := by
      rw [← TestFunction.lineDerivOp_one_apply_eq_deriv ψ s,
        ← DFunLike.congr_fun
          (TestFunction.sliceRight_lineDerivOp_zero_prod (hO := hO) φ (1 : ℝ) p.1) s,
        TestFunction.sliceRight_apply (hO := hO)]
    exact (hd_eq ▸ hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦
        (TestFunction.sliceRight_apply (hO := hO) φ p.1 τ).symm)
  have hint : IntervalIntegrable (fun s ↦ (∂_{((0, 1) : E' × ℝ)} φ) (p.1, s)) volume c₀ p.2 :=
    ((∂_{((0, 1) : E' × ℝ)} φ).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable c₀ p.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hφc₀ : φ (p.1, c₀) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (φ.tsupport_subset hmem).2.1.ne rfl
  rw [hφc₀, sub_zero]

/-- Horizontal directional derivatives commute with
`Papers.arxiv_2204_08969.fiberPrimitiveCLM`. -/
theorem lineDerivOp_fst_fiberPrimitiveCLM (U' : Opens E') {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    (φ : 𝓓(U' ×ˢ (⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (v : E') :
    ∂_{((v, 0) : E' × ℝ)} (fiberPrimitiveCLM U' hc₀d₀ φ) =
      fiberPrimitiveCLM U' hc₀d₀ (∂_{((v, 0) : E' × ℝ)} φ) := by
  calc ∂_{((v, 0) : E' × ℝ)} (fiberPrimitiveCLM U' hc₀d₀ φ)
      = fiberPrimitiveCLM U' hc₀d₀
          (∂_{((0, 1) : E' × ℝ)} (∂_{((v, 0) : E' × ℝ)} (fiberPrimitiveCLM U' hc₀d₀ φ))) :=
        (fiberPrimitiveCLM_lineDerivOp_zero_one U' hc₀d₀ _).symm
    _ = fiberPrimitiveCLM U' hc₀d₀
          (∂_{((v, 0) : E' × ℝ)} (∂_{((0, 1) : E' × ℝ)} (fiberPrimitiveCLM U' hc₀d₀ φ))) := by
        rw [TestFunction.lineDerivOp_comm]
    _ = fiberPrimitiveCLM U' hc₀d₀ (∂_{((v, 0) : E' × ℝ)} (fiberMeanZeroCLM U' hc₀d₀ φ)) := by
        rw [lineDerivOp_zero_one_fiberPrimitiveCLM]
    _ = fiberPrimitiveCLM U' hc₀d₀ (fiberMeanZeroCLM U' hc₀d₀ (∂_{((v, 0) : E' × ℝ)} φ)) := by
        rw [lineDerivOp_fst_fiberMeanZeroCLM]
    _ = fiberPrimitiveCLM U' hc₀d₀
          (∂_{((0, 1) : E' × ℝ)} (fiberPrimitiveCLM U' hc₀d₀ (∂_{((v, 0) : E' × ℝ)} φ))) := by
        rw [lineDerivOp_zero_one_fiberPrimitiveCLM]
    _ = fiberPrimitiveCLM U' hc₀d₀ (∂_{((v, 0) : E' × ℝ)} φ) :=
        fiberPrimitiveCLM_lineDerivOp_zero_one U' hc₀d₀ _

end FiberOperators

section TransportDeriv

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Opens E} {Ω' : Opens E'}

/-- Transporting a directional derivative `∂_{v} φ` along a continuous linear equivalence `e`
equals differentiating the transported test function in direction `e v`. -/
private theorem transportTestFunction_lineDerivOp (e : E' ≃L[ℝ] E) (h : MapsTo e Ω' V)
    (φ : 𝓓(Ω', ℝ)) (v : E') :
    e.transportTestFunction h (∂_{v} φ) = ∂_{e v} (e.transportTestFunction h φ) := by
  ext y
  rw [ContinuousLinearEquiv.transportTestFunction_apply, TestFunction.lineDerivOp_apply_eq_fderiv,
    TestFunction.lineDerivOp_apply_eq_fderiv, ContinuousLinearEquiv.fderiv_transportTestFunction]
  simp

/-- Directional derivatives of `Distribution.transportCLM e h T` push the direction forward along
`e`. -/
private theorem lineDerivOp_transportCLM (e : E' ≃L[ℝ] E) (h : MapsTo e Ω' V) (T : 𝓓'(V, F))
    (v : E') :
    ∂_{v} (Distribution.transportCLM e h T) = Distribution.transportCLM e h (∂_{e v} T) := by
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, Distribution.transportCLM_apply, map_neg,
    transportTestFunction_lineDerivOp, Distribution.transportCLM_apply,
    Distribution.lineDerivOp_apply_apply, map_neg]

private theorem precompDist_apply {Ω₁ : Opens E'} {Ω₂ : Opens E}
    (L : 𝓓(Ω₁, ℝ) →L[ℝ] 𝓓(Ω₂, ℝ)) (S : 𝓓'(Ω₂, F)) (φ : 𝓓(Ω₁, ℝ)) :
    (L.precompCompactConvergenceCLM F S) φ = S (L φ) :=
  rfl

private theorem subDist_apply {Ω : Opens E} (S₁ S₂ : 𝓓'(Ω, F)) (φ : 𝓓(Ω, ℝ)) :
    (S₁ - S₂) φ = S₁ φ - S₂ φ :=
  rfl

/-- Every test function on the empty open set `⊥` vanishes. -/
private theorem testFunction_eq_zero_of_eq_bot {Ω : Opens E} (hΩ : Ω = ⊥) (φ : 𝓓(Ω, ℝ)) :
    φ = 0 := by
  ext x
  exact image_eq_zero_of_notMem_tsupport fun hx ↦ by
    have hmem : x ∈ (Ω : Set E) := φ.tsupport_subset hx
    simp [hΩ] at hmem

end TransportDeriv

/-- **Local distributional Poincaré lemma on open rectangles** (Mardare, 2008; Voigt, 2022): for
any endpoints `a, b : Fin n → ℝ` and any family `G : Fin n → 𝓓'(openRect a b, F)` of normed-space
distributions satisfying the symmetry condition `∂_{e_j} (G k) = ∂_{e_k} (G j)` for all `j, k`,
there exists a distribution `T ∈ 𝓓'(openRect a b, F)` such that `∂_{e_j} T = G j` for every
`j : Fin n`. -/
theorem exists_lineDerivOp_single_eq_on_openRect {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : Fin n → ℝ) (G : Fin n → 𝓓'(openRect a b, F))
    (hG : ∀ j k : Fin n,
      ∂_{EuclideanSpace.single j (1 : ℝ)} (G k) =
        ∂_{EuclideanSpace.single k (1 : ℝ)} (G j)) :
    ∃ T : 𝓓'(openRect a b, F),
      ∀ j : Fin n, ∂_{EuclideanSpace.single j (1 : ℝ)} T = G j := by
  induction n with
  | zero =>
    exact ⟨0, fun j ↦ Fin.elim0 j⟩
  | succ n ih =>
    by_cases hab : ∀ i : Fin (n + 1), a i < b i
    · let a' : Fin n → ℝ := Fin.init a
      let b' : Fin n → ℝ := Fin.init b
      let c₀ : ℝ := a (Fin.last n)
      let d₀ : ℝ := b (Fin.last n)
      have hc₀d₀ : c₀ < d₀ := hab (Fin.last n)
      let U' : Opens (EuclideanSpace ℝ (Fin n)) := openRect a' b'
      let I_open : Opens ℝ := ⟨Set.Ioo c₀ d₀, isOpen_Ioo⟩
      let V : Opens (EuclideanSpace ℝ (Fin n) × ℝ) := U' ×ˢ I_open
      let e := splitLastCLE n
      have h_to : MapsTo e (openRect a b) V := mapsTo_splitLastCLE_openRect a b
      have h_from : MapsTo e.symm V (openRect a b) := mapsTo_splitLastCLE_symm_openRect a b
      let G_prod : Fin (n + 1) → 𝓓'(V, F) := fun m ↦ Distribution.transportCLM e.symm h_from (G m)
      have h_esymm_cast (j : Fin n) :
          e.symm (EuclideanSpace.single j (1 : ℝ), 0) =
            EuclideanSpace.single j.castSucc (1 : ℝ) :=
        e.injective (by rw [e.apply_symm_apply, splitLastCLE_single_castSucc])
      have h_esymm_last :
          e.symm (0, 1) = EuclideanSpace.single (Fin.last n) (1 : ℝ) :=
        e.injective (by rw [e.apply_symm_apply, splitLastCLE_single_last])
      have hG_prod_horiz (j k : Fin n) :
          ∂_{(EuclideanSpace.single j (1 : ℝ), (0 : ℝ))} (G_prod k.castSucc) =
            ∂_{(EuclideanSpace.single k (1 : ℝ), (0 : ℝ))} (G_prod j.castSucc) := by
        simp only [G_prod, lineDerivOp_transportCLM, h_esymm_cast, hG j.castSucc k.castSucc]
      have hG_prod_last (j : Fin n) :
          ∂_{(EuclideanSpace.single j (1 : ℝ), (0 : ℝ))} (G_prod (Fin.last n)) =
            ∂_{((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))} (G_prod j.castSucc) := by
        simp only [G_prod, lineDerivOp_transportCLM, h_esymm_cast, h_esymm_last,
          hG j.castSucc (Fin.last n)]
      let χ : 𝓓(I_open, ℝ) := intervalNormalizedBump hc₀d₀
      let ι_χ : 𝓓(U', ℝ) →L[ℝ] 𝓓(V, ℝ) := TestFunction.prodSMulCLM χ subset_rfl
      let π : 𝓓(V, ℝ) →L[ℝ] 𝓓(U', ℝ) := fiberIntegralCLM U' c₀ d₀
      let J : 𝓓(V, ℝ) →L[ℝ] 𝓓(V, ℝ) := fiberPrimitiveCLM U' hc₀d₀
      let H : Fin n → 𝓓'(U', F) := fun j ↦ ι_χ.precompCompactConvergenceCLM F (G_prod j.castSucc)
      have hH (j k : Fin n) :
          ∂_{EuclideanSpace.single j (1 : ℝ)} (H k) =
            ∂_{EuclideanSpace.single k (1 : ℝ)} (H j) := by
        ext ψ
        have hcomm (m : Fin n) :
            ι_χ (∂_{EuclideanSpace.single m (1 : ℝ)} ψ) =
              ∂_{(EuclideanSpace.single m (1 : ℝ), (0 : ℝ))} (ι_χ ψ) :=
          (lineDerivOp_fst_prodSMulCLM χ subset_rfl ψ _).symm
        calc (∂_{EuclideanSpace.single j (1 : ℝ)} (H k)) ψ
            = G_prod k.castSucc (- ∂_{(EuclideanSpace.single j (1 : ℝ), (0 : ℝ))} (ι_χ ψ)) := by
              rw [Distribution.lineDerivOp_apply_apply, precompDist_apply, map_neg, hcomm j]
          _ = (∂_{(EuclideanSpace.single j (1 : ℝ), (0 : ℝ))} (G_prod k.castSucc)) (ι_χ ψ) :=
              (Distribution.lineDerivOp_apply_apply _ _ _).symm
          _ = (∂_{(EuclideanSpace.single k (1 : ℝ), (0 : ℝ))} (G_prod j.castSucc)) (ι_χ ψ) := by
              rw [hG_prod_horiz j k]
          _ = G_prod j.castSucc (- ∂_{(EuclideanSpace.single k (1 : ℝ), (0 : ℝ))} (ι_χ ψ)) :=
              Distribution.lineDerivOp_apply_apply _ _ _
          _ = (∂_{EuclideanSpace.single k (1 : ℝ)} (H j)) ψ := by
              symm
              rw [Distribution.lineDerivOp_apply_apply, precompDist_apply, map_neg, hcomm k]
      obtain ⟨T', hT'⟩ := ih a' b' H hH
      let T_prod : 𝓓'(V, F) :=
        π.precompCompactConvergenceCLM F T' -
          J.precompCompactConvergenceCLM F (G_prod (Fin.last n))
      have hT_prod_last :
          ∂_{((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))} T_prod = G_prod (Fin.last n) := by
        ext φ
        rw [Distribution.lineDerivOp_apply_apply, subDist_apply, precompDist_apply,
          precompDist_apply, map_neg, fiberIntegralCLM_lineDerivOp_zero_one, neg_zero, map_zero,
          zero_sub, map_neg, fiberPrimitiveCLM_lineDerivOp_zero_one, map_neg, neg_neg]
      have hT_prod_cast (j : Fin n) :
          ∂_{(EuclideanSpace.single j (1 : ℝ), (0 : ℝ))} T_prod = G_prod j.castSucc := by
        set v := EuclideanSpace.single j (1 : ℝ)
        ext φ
        have hterm1 : T' (π (- ∂_{(v, (0 : ℝ))} φ)) = G_prod j.castSucc (ι_χ (π φ)) := by
          rw [map_neg, ← lineDerivOp_fiberIntegralCLM,
            ← Distribution.lineDerivOp_apply_apply, hT' j, precompDist_apply]
        have hterm2 : - G_prod (Fin.last n) (J (- ∂_{(v, (0 : ℝ))} φ)) =
            G_prod j.castSucc φ - G_prod j.castSucc (ι_χ (π φ)) := by
          rw [map_neg, map_neg, neg_neg, ← lineDerivOp_fst_fiberPrimitiveCLM,
            ← neg_neg (G_prod (Fin.last n) _), ← map_neg (G_prod (Fin.last n)),
            ← Distribution.lineDerivOp_apply_apply, hG_prod_last j,
            Distribution.lineDerivOp_apply_apply, map_neg, neg_neg,
            lineDerivOp_zero_one_fiberPrimitiveCLM, fiberMeanZeroCLM_apply, map_sub]
        calc (∂_{(v, (0 : ℝ))} T_prod) φ
            = T' (π (- ∂_{(v, (0 : ℝ))} φ)) +
                (- G_prod (Fin.last n) (J (- ∂_{(v, (0 : ℝ))} φ))) := by
              rw [Distribution.lineDerivOp_apply_apply, subDist_apply, precompDist_apply,
                precompDist_apply, sub_eq_add_neg]
          _ = G_prod j.castSucc (ι_χ (π φ)) +
                (G_prod j.castSucc φ - G_prod j.castSucc (ι_χ (π φ))) := by
              rw [hterm1, hterm2]
          _ = G_prod j.castSucc φ := add_sub_cancel _ _
      refine ⟨Distribution.transportCLM e h_to T_prod, fun m ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) m
      · rw [lineDerivOp_transportCLM, splitLastCLE_single_last, hT_prod_last]
        exact Distribution.transportCLM_transportCLM_symm e h_to h_from (G (Fin.last n))
      · rw [lineDerivOp_transportCLM, splitLastCLE_single_castSucc, hT_prod_cast j]
        exact Distribution.transportCLM_transportCLM_symm e h_to h_from (G j.castSucc)
    · have hbot : openRect a b = ⊥ := openRect_eq_bot_of_not_forall_lt hab
      refine ⟨0, fun j ↦ ?_⟩
      ext φ
      rw [testFunction_eq_zero_of_eq_bot hbot φ, map_zero, map_zero]

end

end Papers.arxiv_2204_08969
