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

public import PaperLib.Analysis.MetricGraph.Sobolev
public import PaperLib.Probability.MetricGraphSkewDiffusion.KirchhoffOperator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spectral Theory, Kirchhoff Coupling, and Graph $L^2$ Norms on Metric Graphs

This module formalizes the spectral framework for the generalized Laplacian $-\tilde{\Delta}$ on
compact rayless metric multigraphs `G : MetricGraph V BEdge Empty` with standard continuity and
Kirchhoff flux vertex conditions:
1. **Fourier harmonic edge ansatz**: `HarmonicState`, `edgeWave`, `edgeWaveDeriv`,
   `edgeWaveSecondDeriv`, verification of the Helmholtz equation `-V'' = k^2 V` and the
   one-dimensional wave equation `U_tt - U_xx = 0` on each arc.
2. **Standard vertex coupling and linear system $M(k) X = 0$**: `IsContinuousWith`,
   `IsContinuous`, `halfEdgeOutgoingFlux`, `outgoingFluxAt`, `SatisfiesKirchhoffAt`,
   `SatisfiesKirchhoff`, `IsHarmonicEigenmode`, `IsHarmonicEigenvector`, the linear system
   `laplacianSystemMap` (`mem_ker_laplacianSystemMap_iff`), and the canonical point-function
   embedding `toPointFun` into `MetricGraph.InKirchhoffDomain`.
3. **Graph $L^2$ inner product and exact trigonometric norm formula**: `edgeInner`, `graphInner`,
   `edgeNormSq`, `graphNormSq`, equivalence with `MetricGraph.GraphL2` inner products, the
   exact trigonometric evaluation `edgeNormSq_eq_trig`, and half-length standing-wave formulas
   `edgeNormSq_sin_eq_half_len` and `edgeFourthIntegral_sin_eq`.

## Main declarations

- `Papers.arxiv_2203_09635.HarmonicState`, `Papers.arxiv_2203_09635.edgeWave`,
  `Papers.arxiv_2203_09635.edgeWaveDeriv`, `Papers.arxiv_2203_09635.helmholtz_edge`,
  `Papers.arxiv_2203_09635.wave_equation_edge`
- `Papers.arxiv_2203_09635.IsContinuousWith`, `Papers.arxiv_2203_09635.IsContinuous`,
  `Papers.arxiv_2203_09635.outgoingFluxAt`, `Papers.arxiv_2203_09635.SatisfiesKirchhoff`,
  `Papers.arxiv_2203_09635.IsHarmonicEigenmode`,
  `Papers.arxiv_2203_09635.IsHarmonicEigenvector`,
  `Papers.arxiv_2203_09635.laplacianSystemMap`,
  `Papers.arxiv_2203_09635.mem_ker_laplacianSystemMap_iff`,
  `Papers.arxiv_2203_09635.toPointFun`,
  `Papers.arxiv_2203_09635.inKirchhoffDomain_toPointFun`
- `Papers.arxiv_2203_09635.edgeInner`, `Papers.arxiv_2203_09635.graphInner`,
  `Papers.arxiv_2203_09635.edgeNormSq`, `Papers.arxiv_2203_09635.graphNormSq`,
  `Papers.arxiv_2203_09635.graphInner_eq_inner_graphL2`,
  `Papers.arxiv_2203_09635.edgeNormSq_eq_trig`,
  `Papers.arxiv_2203_09635.edgeNormSq_sin_eq_half_len`,
  `Papers.arxiv_2203_09635.edgeFourthIntegral_sin_eq`

## Source correspondence

Corresponds to Section 2 of `arXiv:2203.09635v1`:
- Eqs. (1)–(4): `helmholtz_edge`, `wave_equation_edge`.
- Eq. (3): `halfEdgeOutgoingFlux`, `outgoingFluxAt`, `SatisfiesKirchhoffAt`,
  `SatisfiesKirchhoff`.
- Eqs. (5), (9)–(11): `edgeInner`,
  `graphInner`, `edgeNormSq`, `graphNormSq`, `edgeNormSq_eq_trig`.
- Eqs. (6)–(8): `HarmonicState`, `edgeWave`,
  `laplacianSystemMap`, `mem_ker_laplacianSystemMap_iff`.
-/

public section

namespace Papers.arxiv_2203_09635

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Interval Topology

/-! ### 1. Fourier Harmonic Edge Ansatz and Wave / Helmholtz Equations -/

/-- Fourier harmonic amplitude vector `(A, B)` on the bounded edges of a metric graph,
representing `V_e(x) = A_e sin(k x) + B_e cos(k x)` on each arc `e`. -/
@[ext]
structure HarmonicState (BEdge : Type*) where
  /-- Sine amplitude coefficient `A_e` on each arc `e`. -/
  A : BEdge → ℝ
  /-- Cosine amplitude coefficient `B_e` on each arc `e`. -/
  B : BEdge → ℝ

namespace HarmonicState

variable {BEdge : Type*}

instance instZero : Zero (HarmonicState BEdge) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (HarmonicState BEdge) := ⟨fun X Y ↦ ⟨X.A + Y.A, X.B + Y.B⟩⟩
instance instNeg : Neg (HarmonicState BEdge) := ⟨fun X ↦ ⟨-X.A, -X.B⟩⟩
instance instSub : Sub (HarmonicState BEdge) := ⟨fun X Y ↦ ⟨X.A - Y.A, X.B - Y.B⟩⟩
instance instSMul : SMul ℝ (HarmonicState BEdge) := ⟨fun c X ↦ ⟨c • X.A, c • X.B⟩⟩

@[simp, grind =] lemma zero_A : (0 : HarmonicState BEdge).A = 0 := rfl
@[simp, grind =] lemma zero_B : (0 : HarmonicState BEdge).B = 0 := rfl
@[simp, grind =] lemma add_A (X Y : HarmonicState BEdge) : (X + Y).A = X.A + Y.A := rfl
@[simp, grind =] lemma add_B (X Y : HarmonicState BEdge) : (X + Y).B = X.B + Y.B := rfl
@[simp, grind =] lemma neg_A (X : HarmonicState BEdge) : (-X).A = -X.A := rfl
@[simp, grind =] lemma neg_B (X : HarmonicState BEdge) : (-X).B = -X.B := rfl
@[simp, grind =] lemma sub_A (X Y : HarmonicState BEdge) : (X - Y).A = X.A - Y.A := rfl
@[simp, grind =] lemma sub_B (X Y : HarmonicState BEdge) : (X - Y).B = X.B - Y.B := rfl
@[simp, grind =] lemma smul_A (c : ℝ) (X : HarmonicState BEdge) : (c • X).A = c • X.A := rfl
@[simp, grind =] lemma smul_B (c : ℝ) (X : HarmonicState BEdge) : (c • X).B = c • X.B := rfl

instance instAddCommGroup : AddCommGroup (HarmonicState BEdge) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]

instance instModule : Module ℝ (HarmonicState BEdge) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp

/-- A harmonic state vanishes iff both amplitude functions `A` and `B` are identically zero. -/
lemma eq_zero_iff (X : HarmonicState BEdge) : X = 0 ↔ X.A = 0 ∧ X.B = 0 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
   fun ⟨hA, hB⟩ ↦ HarmonicState.ext (x := X) (y := 0) hA hB⟩

end HarmonicState

section EdgeAnsatz

variable {BEdge : Type*}

/-- Edge wave profile `V_e(x) = A_e sin(k x) + B_e cos(k x)` at wavenumber `k`. -/
@[expose] def edgeWave (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) : ℝ :=
  X.A e * Real.sin (k * x) + X.B e * Real.cos (k * x)

/-- Definitional unfolding of `edgeWave`. -/
lemma edgeWave_def (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    edgeWave k X e x = X.A e * Real.sin (k * x) + X.B e * Real.cos (k * x) := rfl

/-- Spatial derivative `V_e'(x) = k (A_e cos(k x) - B_e sin(k x))` along arc `e`. -/
@[expose] def edgeWaveDeriv (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) : ℝ :=
  k * (X.A e * Real.cos (k * x) - X.B e * Real.sin (k * x))

/-- Definitional unfolding of `edgeWaveDeriv`. -/
lemma edgeWaveDeriv_def (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    edgeWaveDeriv k X e x = k * (X.A e * Real.cos (k * x) - X.B e * Real.sin (k * x)) := rfl

/-- Spatial second derivative `V_e''(x) = -k^2 V_e(x)` along arc `e`. -/
def edgeWaveSecondDeriv (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) : ℝ :=
  -(k ^ 2) * edgeWave k X e x

@[simp, grind =] lemma edgeWave_zero_coord (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) :
    edgeWave k X e 0 = X.B e := by simp [edgeWave]

@[simp, grind =] lemma edgeWaveDeriv_zero_coord (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) :
    edgeWaveDeriv k X e 0 = k * X.A e := by simp [edgeWaveDeriv]

@[simp, grind =] lemma edgeWave_zero_state (k : ℝ) (e : BEdge) (x : ℝ) :
    edgeWave k (0 : HarmonicState BEdge) e x = 0 := by simp [edgeWave]

@[simp, grind =] lemma edgeWaveDeriv_zero_state (k : ℝ) (e : BEdge) (x : ℝ) :
    edgeWaveDeriv k (0 : HarmonicState BEdge) e x = 0 := by simp [edgeWaveDeriv]

lemma edgeWave_add (k : ℝ) (X Y : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    edgeWave k (X + Y) e x = edgeWave k X e x + edgeWave k Y e x := by
  simp only [edgeWave, HarmonicState.add_A, HarmonicState.add_B, Pi.add_apply]; ring

lemma edgeWave_smul (k c : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    edgeWave k (c • X) e x = c * edgeWave k X e x := by
  dsimp only [edgeWave, HarmonicState.smul_A, HarmonicState.smul_B, Pi.smul_apply, smul_eq_mul]
  ring

lemma edgeWaveDeriv_add (k : ℝ) (X Y : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    edgeWaveDeriv k (X + Y) e x = edgeWaveDeriv k X e x + edgeWaveDeriv k Y e x := by
  dsimp only [edgeWaveDeriv, HarmonicState.add_A, HarmonicState.add_B, Pi.add_apply]; ring

lemma edgeWaveDeriv_smul (k c : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    edgeWaveDeriv k (c • X) e x = c * edgeWaveDeriv k X e x := by
  dsimp only [edgeWaveDeriv, HarmonicState.smul_A, HarmonicState.smul_B, Pi.smul_apply, smul_eq_mul]
  ring

/-- `edgeWave k X e` is differentiable everywhere with derivative `edgeWaveDeriv k X e`. -/
theorem hasDerivAt_edgeWave (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    HasDerivAt (edgeWave k X e) (edgeWaveDeriv k X e x) x := by
  have hk : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
    (Real.hasDerivAt_sin (k * x)).comp x hk
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
    (Real.hasDerivAt_cos (k * x)).comp x hk
  convert (hsin.const_mul (X.A e)).add (hcos.const_mul (X.B e)) using 1
  · rfl
  · dsimp only [edgeWaveDeriv]; ring

/-- `deriv (edgeWave k X e) x = edgeWaveDeriv k X e x`. -/
@[simp, grind =] theorem deriv_edgeWave (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    deriv (edgeWave k X e) x = edgeWaveDeriv k X e x :=
  (hasDerivAt_edgeWave k X e x).deriv

/-- `edgeWaveDeriv k X e` is differentiable everywhere with derivative
`-(k^2) * edgeWave k X e x`. -/
theorem hasDerivAt_edgeWaveDeriv (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    HasDerivAt (edgeWaveDeriv k X e) (edgeWaveSecondDeriv k X e x) x := by
  have hk : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
    (Real.hasDerivAt_cos (k * x)).comp x hk
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
    (Real.hasDerivAt_sin (k * x)).comp x hk
  convert ((hcos.const_mul (X.A e)).sub (hsin.const_mul (X.B e))).const_mul k using 1
  · rfl
  · dsimp only [edgeWaveSecondDeriv, edgeWave]; ring

/-- On every arc `e`, `V_e(x) = A_e sin(k x) + B_e cos(k x)` satisfies the Helmholtz equation
`-V_e''(x) = k^2 V_e(x)` (Eq. (4)). -/
theorem helmholtz_edge (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    -deriv (deriv (edgeWave k X e)) x = k ^ 2 * edgeWave k X e x := by
  have h1 : deriv (edgeWave k X e) = edgeWaveDeriv k X e :=
    funext (deriv_edgeWave k X e)
  rw [h1, (hasDerivAt_edgeWaveDeriv k X e x).deriv, edgeWaveSecondDeriv]
  ring

/-- The separated harmonic wave `U_e(x, t) = cos(k t) V_e(x)` satisfies the one-dimensional
wave equation `U_{e,tt} - U_{e,xx} = 0` (Eq. (2)). -/
theorem wave_equation_edge (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x t : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ Real.cos (k * r) * edgeWave k X e x) s) t -
      deriv (fun y ↦ deriv (fun z ↦ Real.cos (k * t) * edgeWave k X e z) y) x = 0 := by
  have hk_t : ∀ s, HasDerivAt (fun r : ℝ ↦ k * r) k s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul k
  have hd_t1 : ∀ s, HasDerivAt (fun r ↦ Real.cos (k * r) * edgeWave k X e x)
      ((-k * edgeWave k X e x) * Real.sin (k * s)) s := fun s ↦ by
    have h1 := ((Real.hasDerivAt_cos (k * s)).comp s (hk_t s)).mul_const (edgeWave k X e x)
    have h2 : (-Real.sin (k * s) * k) * edgeWave k X e x =
        (-k * edgeWave k X e x) * Real.sin (k * s) := by ring
    exact h2 ▸ h1
  have hd_t2 : HasDerivAt (fun s ↦ (-k * edgeWave k X e x) * Real.sin (k * s))
      (-(k ^ 2) * Real.cos (k * t) * edgeWave k X e x) t := by
    have h1 := ((Real.hasDerivAt_sin (k * t)).comp t (hk_t t)).const_mul (-k * edgeWave k X e x)
    have h2 : (-k * edgeWave k X e x) * (Real.cos (k * t) * k) =
        -(k ^ 2) * Real.cos (k * t) * edgeWave k X e x := by ring
    exact h2 ▸ h1
  have h_tt : deriv (fun s ↦ deriv (fun r ↦ Real.cos (k * r) * edgeWave k X e x) s) t =
      -(k ^ 2) * Real.cos (k * t) * edgeWave k X e x := by
    rw [show (fun s ↦ deriv (fun r ↦ Real.cos (k * r) * edgeWave k X e x) s) =
      fun s ↦ (-k * edgeWave k X e x) * Real.sin (k * s) from funext fun s ↦ (hd_t1 s).deriv]
    exact hd_t2.deriv
  have hd_x1 : ∀ y, HasDerivAt (fun z ↦ Real.cos (k * t) * edgeWave k X e z)
      (Real.cos (k * t) * edgeWaveDeriv k X e y) y := fun y ↦
    (hasDerivAt_edgeWave k X e y).const_mul (Real.cos (k * t))
  have hd_x2 : HasDerivAt (fun y ↦ Real.cos (k * t) * edgeWaveDeriv k X e y)
      (Real.cos (k * t) * edgeWaveSecondDeriv k X e x) x :=
    (hasDerivAt_edgeWaveDeriv k X e x).const_mul (Real.cos (k * t))
  have h_xx : deriv (fun y ↦ deriv (fun z ↦ Real.cos (k * t) * edgeWave k X e z) y) x =
      Real.cos (k * t) * edgeWaveSecondDeriv k X e x := by
    rw [show (fun y ↦ deriv (fun z ↦ Real.cos (k * t) * edgeWave k X e z) y) =
      fun y ↦ Real.cos (k * t) * edgeWaveDeriv k X e y from funext fun y ↦ (hd_x1 y).deriv]
    exact hd_x2.deriv
  rw [h_tt, h_xx, edgeWaveSecondDeriv]
  ring

/-- `edgeWave k X e` is smooth (`ContDiff ℝ 2`). -/
theorem contDiff_edgeWave (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) :
    ContDiff ℝ 2 (edgeWave k X e) := by
  change ContDiff ℝ 2 fun x ↦ X.A e * Real.sin (k * x) + X.B e * Real.cos (k * x)
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- `edgeWave k X e` is continuous everywhere. -/
theorem continuous_edgeWave (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) :
    Continuous (edgeWave k X e) :=
  (contDiff_edgeWave k X e).continuous

/-- If `k ≠ 0` and `0 < l`, then `edgeWave k X e` vanishes identically on `[0, l]` iff
`X.A e = 0` and `X.B e = 0`. -/
theorem edgeWave_eq_zero_on_Icc_iff {k l : ℝ} (hk : k ≠ 0) (hl : 0 < l)
    (X : HarmonicState BEdge) (e : BEdge) :
    (∀ x ∈ Icc 0 l, edgeWave k X e x = 0) ↔ X.A e = 0 ∧ X.B e = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ x _ ↦ by simp [edgeWave, hA, hB]⟩
  have hB : X.B e = 0 := by
    simpa [edgeWave] using h 0 ⟨le_rfl, hl.le⟩
  have hd : HasDerivWithinAt (edgeWave k X e) 0 (Ioi 0) 0 := by
    have hev : edgeWave k X e =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Icc_mem_nhdsGT hl] with x hx using h x hx
    exact (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (0 : ℝ)).congr_of_eventuallyEq hev
      (h 0 ⟨le_rfl, hl.le⟩)
  have hzero : edgeWaveDeriv k X e 0 = 0 :=
    (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ (hasDerivAt_edgeWave k X e 0).hasDerivWithinAt hd
  rw [edgeWaveDeriv_zero_coord] at hzero
  exact ⟨(mul_eq_zero.mp hzero).resolve_left hk, hB⟩

end EdgeAnsatz

/-! ### 2. Standard Vertex Coupling, Kirchhoff Flux Law, and Homogeneous Linear System -/

section VertexCoupling

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Vertex continuity of a harmonic state `X` with vertex trace potential `Φ : V → ℝ`:
every outgoing edge satisfies `V_e(0) = Φ(src e)` and every incoming edge satisfies
`V_e(ℓ_e) = Φ(tgt e)`. -/
@[expose] def IsContinuousWith (k : ℝ) (X : HarmonicState BEdge) (Φ : V → ℝ) : Prop :=
  (∀ e : BEdge, edgeWave k X e 0 = Φ (G.src e)) ∧
    (∀ e : BEdge, edgeWave k X e (G.edgeLen e) = Φ (G.tgt e))

/-- A harmonic state `X` is continuous across all vertices of `G`. -/
@[expose] def IsContinuous (k : ℝ) (X : HarmonicState BEdge) : Prop :=
  ∃ Φ : V → ℝ, IsContinuousWith G k X Φ

/-- Outgoing spatial flux of `edgeWave k X` along an incident half-edge at vertex `v`. -/
@[expose] def halfEdgeOutgoingFlux (k : ℝ) (X : HarmonicState BEdge) {v : V}
    (h : G.IncidHalfEdge v) : ℝ :=
  match h with
  | .outEdge e _ => edgeWaveDeriv k X e 0
  | .inEdge e _ => -edgeWaveDeriv k X e (G.edgeLen e)
  | .ray r _ => r.elim

@[simp, grind =] lemma halfEdgeOutgoingFlux_outEdge (k : ℝ) (X : HarmonicState BEdge) {v : V}
    (e : BEdge) (he : G.src e = v) :
    halfEdgeOutgoingFlux G k X (.outEdge e he) = edgeWaveDeriv k X e 0 := rfl

@[simp, grind =] lemma halfEdgeOutgoingFlux_inEdge (k : ℝ) (X : HarmonicState BEdge) {v : V}
    (e : BEdge) (he : G.tgt e = v) :
    halfEdgeOutgoingFlux G k X (.inEdge e he) = -edgeWaveDeriv k X e (G.edgeLen e) := rfl

/-- Total outgoing Kirchhoff flux `\sum_{h \in H(v)} \partial_h V(v)` at vertex `v`
(Eq. (3)). -/
def outgoingFluxAt (k : ℝ) (X : HarmonicState BEdge) (v : V) : ℝ :=
  ∑ᶠ h : G.IncidHalfEdge v, halfEdgeOutgoingFlux G k X h

lemma outgoingFluxAt_eq_sum_incid [Finite BEdge] (k : ℝ)
    (X : HarmonicState BEdge) (v : V) :
    let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
    outgoingFluxAt G k X v = ∑ h : G.IncidHalfEdge v, halfEdgeOutgoingFlux G k X h := by
  let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
  exact finsum_eq_sum_of_fintype _

/-- Finite-edge sum formula for the outgoing Kirchhoff flux at vertex `v`:
outgoing derivatives on edges leaving `v` minus incoming derivatives on edges entering `v`. -/
theorem outgoingFluxAt_eq_sum [Fintype BEdge] [DecidableEq V] (k : ℝ)
    (X : HarmonicState BEdge) (v : V) :
    outgoingFluxAt G k X v =
      (∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v), edgeWaveDeriv k X e 0) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v), edgeWaveDeriv k X e (G.edgeLen e)) := by
  classical
  let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
  rw [outgoingFluxAt_eq_sum_incid, ← Equiv.sum_comp (G.incidHalfEdgeEquivSum v).symm,
    Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun x : {r : Empty // G.rayOrigin r = v} ↦ fun _ ↦ x.1.elim), add_zero]
  have h1 : (∑ x : {e : BEdge // G.src e = v},
      halfEdgeOutgoingFlux G k X ((G.incidHalfEdgeEquivSum v).symm (.inl x))) =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v), edgeWaveDeriv k X e 0 := by
    simp only [MetricGraph.incidHalfEdgeEquivSum_symm_inl, halfEdgeOutgoingFlux_outEdge]
    exact (Finset.sum_subtype (Finset.univ.filter fun e ↦ G.src e = v)
      (fun _ ↦ by simp) (fun e ↦ edgeWaveDeriv k X e 0)).symm
  have h2 : (∑ x : {e : BEdge // G.tgt e = v},
      halfEdgeOutgoingFlux G k X ((G.incidHalfEdgeEquivSum v).symm (.inr (.inl x)))) =
      -∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v), edgeWaveDeriv k X e (G.edgeLen e) := by
    simp only [MetricGraph.incidHalfEdgeEquivSum_symm_inr_inl, halfEdgeOutgoingFlux_inEdge,
      Finset.sum_neg_distrib]
    exact neg_inj.mpr (Finset.sum_subtype (Finset.univ.filter fun e ↦ G.tgt e = v)
      (fun _ ↦ by simp) (fun e ↦ edgeWaveDeriv k X e (G.edgeLen e))).symm
  rw [h1, h2, sub_eq_add_neg]

lemma outgoingFluxAt_zero (k : ℝ) (v : V) :
    outgoingFluxAt G k (0 : HarmonicState BEdge) v = 0 := by
  have h0 : ∀ h : G.IncidHalfEdge v, halfEdgeOutgoingFlux G k 0 h = 0 := fun h ↦ by
    cases h with
    | outEdge _ _ => simp
    | inEdge _ _ => simp
    | ray r _ => exact r.elim
  simp [outgoingFluxAt, h0]

lemma outgoingFluxAt_add [Finite BEdge] (k : ℝ) (X Y : HarmonicState BEdge) (v : V) :
    outgoingFluxAt G k (X + Y) v = outgoingFluxAt G k X v + outgoingFluxAt G k Y v := by
  let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
  simp only [outgoingFluxAt_eq_sum_incid, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  cases h with
  | outEdge e _ => simp; ring
  | inEdge e _ => simp [edgeWaveDeriv_add]; ring
  | ray r _ => exact r.elim

lemma outgoingFluxAt_smul [Finite BEdge] (k c : ℝ) (X : HarmonicState BEdge) (v : V) :
    outgoingFluxAt G k (c • X) v = c * outgoingFluxAt G k X v := by
  let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
  simp only [outgoingFluxAt_eq_sum_incid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  cases h with
  | outEdge e _ => exact edgeWaveDeriv_smul k c X e 0
  | inEdge e _ => simp [edgeWaveDeriv_smul]
  | ray r _ => exact r.elim

/-- Kirchhoff flux balance at vertex `v` (Eq. (3)). -/
@[expose] def SatisfiesKirchhoffAt (k : ℝ) (X : HarmonicState BEdge) (v : V) : Prop :=
  outgoingFluxAt G k X v = 0

/-- Kirchhoff flux balance at all vertices of `G`. -/
@[expose] def SatisfiesKirchhoff (k : ℝ) (X : HarmonicState BEdge) : Prop :=
  ∀ v : V, SatisfiesKirchhoffAt G k X v

/-- A harmonic state `X` is a generalized Laplacian eigenmode at wavenumber `k` (eigenvalue
`-k^2`) if it is continuous across vertices and satisfies Kirchhoff's flux condition everywhere. -/
@[expose] def IsHarmonicEigenmode (k : ℝ) (X : HarmonicState BEdge) : Prop :=
  IsContinuous G k X ∧ SatisfiesKirchhoff G k X

/-- A nontrivial harmonic eigenmode `X ≠ 0` is an eigenvector of the generalized Laplacian with
eigenvalue `-k^2`. -/
@[expose] def IsHarmonicEigenvector (k : ℝ) (X : HarmonicState BEdge) : Prop :=
  X ≠ 0 ∧ IsHarmonicEigenmode G k X

/-- Homogeneous linear coupling operator `M(k) (X, Φ) = 0` (Eq. (7)) encoding vertex
continuity (`V_e(0) - Φ(src e) = 0`, `V_e(ℓ_e) - Φ(tgt e) = 0`) and Kirchhoff flux balance at
every vertex. -/
def laplacianSystemMap [Finite BEdge] (k : ℝ) :
    HarmonicState BEdge × (V → ℝ) →ₗ[ℝ] (BEdge → ℝ) × (BEdge → ℝ) × (V → ℝ) where
  toFun p :=
    (fun e ↦ edgeWave k p.1 e 0 - p.2 (G.src e),
     fun e ↦ edgeWave k p.1 e (G.edgeLen e) - p.2 (G.tgt e),
     fun v ↦ outgoingFluxAt G k p.1 v)
  map_add' p q := by
    ext e <;> simp [edgeWave_add, outgoingFluxAt_add] <;> ring
  map_smul' c p := by
    ext e <;> simp [edgeWave_smul, outgoingFluxAt_smul] <;> ring

/-- `(X, Φ)` lies in the kernel of `laplacianSystemMap G k` iff `X` is continuous with vertex
values `Φ` and satisfies Kirchhoff's flux condition at every vertex. -/
theorem mem_ker_laplacianSystemMap_iff [Finite BEdge] (k : ℝ)
    (p : HarmonicState BEdge × (V → ℝ)) :
    p ∈ LinearMap.ker (laplacianSystemMap G k) ↔
      IsContinuousWith G k p.1 p.2 ∧ SatisfiesKirchhoff G k p.1 := by
  simp only [LinearMap.mem_ker, laplacianSystemMap, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk_eq_zero, funext_iff, Pi.zero_apply, sub_eq_zero, IsContinuousWith, SatisfiesKirchhoff,
    SatisfiesKirchhoffAt]
  tauto

/-- Canonical piecewise-smooth point function on `G.Point` determined by vertex values `Φ` and
edge profiles `edgeWave k X`. -/
@[expose] def toPointFun (k : ℝ) (X : HarmonicState BEdge) (Φ : V → ℝ) : G.Point → ℝ :=
  G.mkFun Φ (edgeWave k X) (fun r _ ↦ r.elim)

@[simp, grind =] lemma toPointFun_vertex (k : ℝ) (X : HarmonicState BEdge) (Φ : V → ℝ) (v : V) :
    toPointFun G k X Φ (.vertex v) = Φ v := rfl

@[simp, grind =] lemma toPointFun_edge (k : ℝ) (X : HarmonicState BEdge) (Φ : V → ℝ) (e : BEdge)
    (t : Ioo (0 : ℝ) (G.edgeLen e)) :
    toPointFun G k X Φ (.edge e t) = edgeWave k X e t.1 := rfl

theorem toPointFun_edgeMap {k : ℝ} {X : HarmonicState BEdge} {Φ : V → ℝ}
    (hΦ : IsContinuousWith G k X Φ) (e : BEdge) {t : ℝ} (ht : t ∈ Icc 0 (G.edgeLen e)) :
    toPointFun G k X Φ (G.edgeMap e t) = edgeWave k X e t :=
  G.mkFun_edgeMap Φ (edgeWave k X) (fun r _ ↦ r.elim) e (hΦ.1 e) (hΦ.2 e) ht

/-- Along any incident half-edge, `G.outwardDeriv` of `toPointFun G k X Φ` coincides with
`halfEdgeOutgoingFlux G k X`. -/
theorem outwardDeriv_toPointFun_eq {k : ℝ} {X : HarmonicState BEdge} {Φ : V → ℝ}
    (hΦ : IsContinuousWith G k X Φ) {v : V} (h : G.IncidHalfEdge v) :
    G.outwardDeriv (toPointFun G k X Φ) h = halfEdgeOutgoingFlux G k X h := by
  cases h with
  | outEdge e he =>
    rw [G.outwardDeriv_outEdge_eq he (hasDerivAt_edgeWave k X e 0).differentiableAt
      (fun t ht ↦ toPointFun_edgeMap G hΦ e ht), deriv_edgeWave, halfEdgeOutgoingFlux_outEdge]
  | inEdge e he =>
    rw [G.outwardDeriv_inEdge_eq he (hasDerivAt_edgeWave k X e (G.edgeLen e)).differentiableAt
      (fun t ht ↦ toPointFun_edgeMap G hΦ e ht), deriv_edgeWave, halfEdgeOutgoingFlux_inEdge]
  | ray r _ => exact r.elim

/-- Any continuous Kirchhoff harmonic state `X` belongs to the classical $C^2$ Kirchhoff
operator domain `G.InKirchhoffDomain` for the Laplacian with unit half-edge weights. -/
theorem inKirchhoffDomain_toPointFun {k : ℝ} {X : HarmonicState BEdge} {Φ : V → ℝ}
    (hΦ : IsContinuousWith G k X Φ) (hK : SatisfiesKirchhoff G k X) :
    G.InKirchhoffDomain (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun r _ ↦ r.elim) (fun r _ ↦ r.elim)
      (fun _ _ ↦ 1) (toPointFun G k X Φ) := by
  refine ⟨⟨edgeWave k X, fun r _ ↦ r.elim, fun v ↦ -(k ^ 2) * Φ v,
    fun e ↦ ⟨contDiff_edgeWave k X e, fun t ht ↦ toPointFun_edgeMap G hΦ e ht⟩,
    fun r ↦ r.elim, fun e ↦ ?_, fun r ↦ r.elim⟩, fun v ↦ ?_⟩
  · constructor
    · rw [ProbabilityTheory.diffusionGenerator_apply, zero_mul, zero_add,
        show deriv (deriv (edgeWave k X e)) 0 = edgeWaveSecondDeriv k X e 0 from by
          rw [show deriv (edgeWave k X e) = edgeWaveDeriv k X e from
            funext (deriv_edgeWave k X e)]
          exact (hasDerivAt_edgeWaveDeriv k X e 0).deriv,
        edgeWaveSecondDeriv, hΦ.1 e]
      ring
    · rw [ProbabilityTheory.diffusionGenerator_apply, zero_mul, zero_add,
        show deriv (deriv (edgeWave k X e)) (G.edgeLen e) =
            edgeWaveSecondDeriv k X e (G.edgeLen e) from by
          rw [show deriv (edgeWave k X e) = edgeWaveDeriv k X e from
            funext (deriv_edgeWave k X e)]
          exact (hasDerivAt_edgeWaveDeriv k X e (G.edgeLen e)).deriv,
        edgeWaveSecondDeriv, hΦ.2 e]
      ring
  · simp only [MetricGraph.kirchhoffFlux_def, one_mul, outwardDeriv_toPointFun_eq G hΦ]
    exact hK v

end VertexCoupling

/-! ### 3. Graph $L^2$ Inner Product and Exact Trigonometric Norm Formula -/

section GraphL2Norms

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Edgewise $L^2(0, \ell_e)$ inner product
`\langle V_e, W_e \rangle = \int_0^{\ell_e} V_e(x) W_e(x) dx` (Eq. (5)). -/
@[expose] def edgeInner (k : ℝ) (X Y : HarmonicState BEdge) (e : BEdge) : ℝ :=
  ∫ x in (0 : ℝ)..G.edgeLen e, edgeWave k X e x * edgeWave k Y e x

/-- Graph $L^2$ inner product `\langle V, W \rangle = \sum_e \langle V_e, W_e \rangle`
(Eq. (5)). -/
@[expose] def graphInner [Fintype BEdge] (k : ℝ) (X Y : HarmonicState BEdge) : ℝ :=
  ∑ e : BEdge, edgeInner G k X Y e

/-- Edgewise squared $L^2$ norm `\langle V_e, V_e \rangle` (Eq. (10)). -/
@[expose] def edgeNormSq (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) : ℝ :=
  edgeInner G k X X e

/-- Graph squared $L^2$ norm `\|V\|^2 = \sum_e \langle V_e, V_e \rangle` (Eq. (9)). -/
@[expose] def graphNormSq [Fintype BEdge] (k : ℝ) (X : HarmonicState BEdge) : ℝ :=
  ∑ e : BEdge, edgeNormSq G k X e

lemma edgeNormSq_nonneg (k : ℝ) (X : HarmonicState BEdge) (e : BEdge) :
    0 ≤ edgeNormSq G k X e := by
  dsimp only [edgeNormSq, edgeInner]
  exact intervalIntegral.integral_nonneg (G.edgeLen_nonneg e) fun x _ ↦
    mul_self_nonneg (edgeWave k X e x)

lemma graphNormSq_nonneg [Fintype BEdge] (k : ℝ) (X : HarmonicState BEdge) :
    0 ≤ graphNormSq G k X :=
  Finset.sum_nonneg fun e _ ↦ edgeNormSq_nonneg G k X e

@[simp] lemma edgeNormSq_zero_state (k : ℝ) (e : BEdge) :
    edgeNormSq G k (0 : HarmonicState BEdge) e = 0 := by
  simp [edgeNormSq, edgeInner, edgeWave, HarmonicState.zero_A, HarmonicState.zero_B]

@[simp] lemma graphNormSq_zero_state [Fintype BEdge] (k : ℝ) :
    graphNormSq G k (0 : HarmonicState BEdge) = 0 := by
  simp [graphNormSq, edgeNormSq, edgeInner, edgeWave,
    HarmonicState.zero_A, HarmonicState.zero_B]

/-- Canonical embedding of `edgeWave k X` into the Hilbert space `G.GraphL2`. -/
def toGraphL2 (k : ℝ) (X : HarmonicState BEdge) : G.GraphL2 :=
  G.graphL2OfContinuousOn fun e ↦ (continuous_edgeWave k X e).continuousOn

/-- `graphInner G k X Y` equals the inner product `⟪toGraphL2 G k X, toGraphL2 G k Y⟫_ℝ` in the
canonical Hilbert space `G.GraphL2`. -/
theorem graphInner_eq_inner_graphL2 [Fintype BEdge] (k : ℝ) (X Y : HarmonicState BEdge) :
    graphInner G k X Y = ⟪toGraphL2 G k X, toGraphL2 G k Y⟫_ℝ := by
  rw [G.inner_graphL2_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold edgeInner toGraphL2
  rw [intervalIntegral.integral_of_le (G.edgeLen_nonneg e), integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards
    [G.graphL2OfContinuousOn_ae_eq (fun j ↦ (continuous_edgeWave k X j).continuousOn) e,
     G.graphL2OfContinuousOn_ae_eq (fun j ↦ (continuous_edgeWave k Y j).continuousOn) e]
    with x hx hy
  rw [hx, hy, mul_comm]

/-- `graphNormSq G k X` equals `‖toGraphL2 G k X‖ ^ 2`. -/
theorem graphNormSq_eq_norm_sq_graphL2 [Fintype BEdge] (k : ℝ) (X : HarmonicState BEdge) :
    graphNormSq G k X = ‖toGraphL2 G k X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← graphInner_eq_inner_graphL2 G k X X]
  rfl

private lemma integral_sin_mul_x_sq {k l : ℝ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..l, Real.sin (k * x) ^ 2 = l / 2 - Real.sin (2 * k * l) / (4 * k) := by
  have hcomp : (∫ x in (0 : ℝ)..l, Real.sin (k * x) ^ 2) =
      k⁻¹ * ∫ u in (0 : ℝ)..(k * l), Real.sin u ^ 2 := by
    simpa only [smul_eq_mul, mul_zero] using
      (intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u ^ 2) hk (a := 0) (b := l))
  have hsin := integral_sin_sq (a := (0 : ℝ)) (b := k * l)
  rw [hcomp, hsin]
  simp only [Real.sin_zero, Real.cos_zero, zero_mul, zero_sub, sub_zero]
  have h2 : Real.sin (2 * k * l) = 2 * Real.sin (k * l) * Real.cos (k * l) := by
    rw [show 2 * k * l = 2 * (k * l) by ring, Real.sin_two_mul]
  rw [h2]
  field_simp
  ring

private lemma integral_cos_mul_x_sq {k l : ℝ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..l, Real.cos (k * x) ^ 2 = l / 2 + Real.sin (2 * k * l) / (4 * k) := by
  have hcomp : (∫ x in (0 : ℝ)..l, Real.cos (k * x) ^ 2) =
      k⁻¹ * ∫ u in (0 : ℝ)..(k * l), Real.cos u ^ 2 := by
    simpa only [smul_eq_mul, mul_zero] using
      (intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ 2) hk (a := 0) (b := l))
  have hcos := integral_cos_sq (a := (0 : ℝ)) (b := k * l)
  rw [hcomp, hcos]
  simp only [Real.sin_zero, Real.cos_zero, mul_zero, sub_zero]
  have h2 : Real.sin (2 * k * l) = 2 * Real.sin (k * l) * Real.cos (k * l) := by
    rw [show 2 * k * l = 2 * (k * l) by ring, Real.sin_two_mul]
  rw [h2]
  field_simp
  ring

private lemma integral_sin_mul_cos_mul_x {k l : ℝ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..l, Real.sin (k * x) * Real.cos (k * x) =
      (1 - Real.cos (2 * k * l)) / (4 * k) := by
  have hcomp : (∫ x in (0 : ℝ)..l, Real.sin (k * x) * Real.cos (k * x)) =
      k⁻¹ * ∫ u in (0 : ℝ)..(k * l), Real.sin u * Real.cos u := by
    simpa only [smul_eq_mul, mul_zero] using
      (intervalIntegral.integral_comp_mul_left
        (fun u ↦ Real.sin u * Real.cos u) hk (a := 0) (b := l))
  have hsc := integral_sin_mul_cos₁ (a := (0 : ℝ)) (b := k * l)
  rw [hcomp, hsc]
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  have h2 : Real.cos (2 * k * l) = 1 - 2 * Real.sin (k * l) ^ 2 := by
    rw [show 2 * k * l = 2 * (k * l) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (k * l)]
  rw [h2]
  field_simp
  ring

/-- Closed-form trigonometric evaluation of `\langle V_e, V_e \rangle` (Eq. (11)) for
`V_e(x) = A_e sin(k x) + B_e cos(k x)` with `k ≠ 0`. -/
theorem edgeNormSq_eq_trig {k : ℝ} (hk : k ≠ 0) (X : HarmonicState BEdge) (e : BEdge) :
    edgeNormSq G k X e =
      (X.A e ^ 2 + X.B e ^ 2) * (G.edgeLen e / 2) +
        Real.sin (2 * k * G.edgeLen e) / (4 * k) * (-X.A e ^ 2 + X.B e ^ 2) +
        X.A e * X.B e * ((1 - Real.cos (2 * k * G.edgeLen e)) / (2 * k)) := by
  unfold edgeNormSq edgeInner edgeWave
  have hsin_cont : Continuous fun x ↦ Real.sin (k * x) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcos_cont : Continuous fun x ↦ Real.cos (k * x) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hi1 : IntervalIntegrable (fun x ↦ X.A e ^ 2 * Real.sin (k * x) ^ 2)
      volume 0 (G.edgeLen e) :=
    ((hsin_cont.pow 2).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ X.B e ^ 2 * Real.cos (k * x) ^ 2)
      volume 0 (G.edgeLen e) :=
    ((hcos_cont.pow 2).const_mul _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun x ↦ 2 * (X.A e * X.B e) * (Real.sin (k * x) * Real.cos (k * x)))
      volume 0 (G.edgeLen e) :=
    ((hsin_cont.mul hcos_cont).const_mul _).intervalIntegrable _ _
  have hcongr : (∫ x in (0 : ℝ)..G.edgeLen e,
      (X.A e * Real.sin (k * x) + X.B e * Real.cos (k * x)) *
        (X.A e * Real.sin (k * x) + X.B e * Real.cos (k * x))) =
      ∫ x in (0 : ℝ)..G.edgeLen e,
        ((X.A e ^ 2 * Real.sin (k * x) ^ 2 + X.B e ^ 2 * Real.cos (k * x) ^ 2) +
          2 * (X.A e * X.B e) * (Real.sin (k * x) * Real.cos (k * x))) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sin_mul_x_sq hk, integral_cos_mul_x_sq hk, integral_sin_mul_cos_mul_x hk]
  ring

/-- When `B_e = 0`, `k ≠ 0`, and `2 * k * ℓ_e = m * π` for an integer `m`, the edge squared
$L^2$ norm simplifies to `\frac{1}{2} A_e^2 ℓ_e`. -/
theorem edgeNormSq_sin_eq_half_len {k : ℝ} (hk : k ≠ 0) (X : HarmonicState BEdge) (e : BEdge)
    (hB : X.B e = 0) {m : ℤ} (hm : 2 * k * G.edgeLen e = m * Real.pi) :
    edgeNormSq G k X e = (1 / 2 : ℝ) * X.A e ^ 2 * G.edgeLen e := by
  rw [edgeNormSq_eq_trig G hk X e, hB, hm, Real.sin_int_mul_pi]
  ring

/-- When `B_e = 0`, `k ≠ 0`, and `2 * k * ℓ_e = m * π` for an integer `m`, the fourth-power
integral `\int_0^{\ell_e} |V_e(x)|^4 dx` equals `\frac{3}{8} A_e^4 ℓ_e`. -/
theorem edgeFourthIntegral_sin_eq {k : ℝ} (hk : k ≠ 0) (X : HarmonicState BEdge) (e : BEdge)
    (hB : X.B e = 0) {m : ℤ} (hm : 2 * k * G.edgeLen e = m * Real.pi) :
    ∫ x in (0 : ℝ)..G.edgeLen e, |edgeWave k X e x| ^ 4 =
      (3 / 8 : ℝ) * X.A e ^ 4 * G.edgeLen e := by
  have hcongr : (∫ x in (0 : ℝ)..G.edgeLen e, |edgeWave k X e x| ^ 4) =
      X.A e ^ 4 * ∫ x in (0 : ℝ)..G.edgeLen e, Real.sin (k * x) ^ 4 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [edgeWave_def, hB, zero_mul, add_zero]
    calc |X.A e * Real.sin (k * x)| ^ 4
        = (|X.A e * Real.sin (k * x)| ^ 2) ^ 2 := by ring
      _ = ((X.A e * Real.sin (k * x)) ^ 2) ^ 2 := by rw [sq_abs]
      _ = X.A e ^ 4 * Real.sin (k * x) ^ 4 := by ring
  have hcomp : (∫ x in (0 : ℝ)..G.edgeLen e, Real.sin (k * x) ^ 4) =
      k⁻¹ * ∫ u in (0 : ℝ)..(k * G.edgeLen e), Real.sin u ^ 4 := by
    simpa only [smul_eq_mul, mul_zero] using
      (intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u ^ 4) hk
        (a := 0) (b := G.edgeLen e))
  have hsin4 : ∫ u in (0 : ℝ)..(k * G.edgeLen e), Real.sin u ^ 4 =
      (3 / 8 : ℝ) * (k * G.edgeLen e) := by
    have hrec := integral_sin_pow (n := 2) (a := (0 : ℝ)) (b := k * G.edgeLen e)
    rw [integral_sin_sq] at hrec
    simp only [Nat.reduceAdd, Nat.cast_ofNat, Real.sin_zero, Real.cos_zero,
      zero_mul, sub_zero, zero_sub] at hrec
    have hs : Real.sin (k * G.edgeLen e) * Real.cos (k * G.edgeLen e) = 0 := by
      have h2 : 2 * (Real.sin (k * G.edgeLen e) * Real.cos (k * G.edgeLen e)) =
          Real.sin (2 * k * G.edgeLen e) := by
        rw [show 2 * k * G.edgeLen e = 2 * (k * G.edgeLen e) by ring, Real.sin_two_mul]
        ring
      rw [hm, Real.sin_int_mul_pi] at h2
      linarith
    have hsin3 : Real.sin (k * G.edgeLen e) ^ 3 * Real.cos (k * G.edgeLen e) = 0 := by
      calc Real.sin (k * G.edgeLen e) ^ 3 * Real.cos (k * G.edgeLen e)
          = Real.sin (k * G.edgeLen e) ^ 2 *
              (Real.sin (k * G.edgeLen e) * Real.cos (k * G.edgeLen e)) := by ring
        _ = 0 := by rw [hs, mul_zero]
    linarith
  rw [hcongr, hcomp, hsin4]
  field_simp

end GraphL2Norms

end

end Papers.arxiv_2203_09635
