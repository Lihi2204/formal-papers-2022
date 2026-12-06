module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Venkatesha, H. Aruna Kumara, "Quasi
   Yamabe Solitons on 3-Dimensional Contact Metric Manifolds with Q\varphi=\varphi Q",
   arXiv:2206.04898, https://arxiv.org/abs/2206.04898, DOI: https://doi.org/10.46298/cm.9695.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.Sasakian
public import Papers.arxiv_2206_04898.Definitions

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Contact Metric Curvature and Operator Preliminaries

Fundamental identities on contact metric manifolds and 3-dimensional contact metric manifolds
satisfying `Q φ = φ Q`, establishing Section 2 and Lemma 3.2 of Venkatesha and Aruna Kumara:

- Covariant derivative of the Reeb field `∇_u ξ = -φ u - φ(h u)` (`covDeriv_ξ_eq`), symmetry and
  skew-commutativity of `h` (`inner_hOp_symm`, `hOp_φ`), vanishing traces `tr h = tr(φ h) = 0`,
  Jacobi trace identity `tr l = Ric(ξ, ξ) = (dim M - 1) - tr(h²)` (`trace_lOp_eq_sub_trace_hOp_sq`),
  and Blair's divergence formula `div(φ h)(u) = 2 η(u) - ⟪Q ξ, u⟫` in dimension `3`.
- Equivalence of `K`-contact and Sasakian structures in dimension `3`.
- Explicit curvature and Ricci formulas on 3-dimensional contact metric manifolds with `Q φ = φ Q`
  and constancy of `tr l`, `ξ(r) = 0`, and flatness when `tr l = 0`.

## Main declarations
- `Papers.arxiv_2206_04898.covDeriv_ξ_eq`: `∇_u ξ = -φ u - φ(h u)`.
- `Papers.arxiv_2206_04898.hOp_φ`, `Papers.arxiv_2206_04898.inner_hOp_symm`,
  `Papers.arxiv_2206_04898.trace_hOp`, `Papers.arxiv_2206_04898.trace_φ_comp_hOp`.
- `Papers.arxiv_2206_04898.trace_lOp_eq_ricciTensor_ξ_ξ`.

## Source correspondence
- `484.tex` (`arXiv:2206.04898v1`):
  - Section 2 (Eqs. (4)–(7), `484.tex:73-84`): `covDeriv_ξ_eq`, `hOp_φ`, `inner_hOp_symm`,
    `trace_hOp`, `trace_φ_comp_hOp`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_04898

open Bundle CovariantDerivative FiberBundle Riemannian.Tensor TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

section GeneralContactMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
/-- The covariant derivative `∇_u ξ` is orthogonal to `ξ` since `⟪ξ, ξ⟫ = 1`. -/
theorem inner_covDeriv_ξ_ξ (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) :
    inner ℝ (leviCivitaConnection I M S.ξ x u) (S.ξ x) = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hξd : MDiffAt (T% S.ξ) x := S.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)
  have h1 : (fun y ↦ inner ℝ (S.ξ y) (S.ξ y)) = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ S.inner_ξ_ξ y
  have hd := hmc.mvfderiv_inner_eq (fun _ : M ↦ u) hξd hξd
  dsimp only at hd
  rw [h1, mvfderiv_const, show (0 : TangentSpace I x →L[ℝ] ℝ) u = 0 from rfl,
    real_inner_comm (S.ξ x)] at hd
  rw [real_inner_comm]
  linarith

omit [T2Space M] in
/-- Decomposition `∇_u ξ = -φ u - φ(h u)` on any almost contact metric manifold. -/
theorem covDeriv_ξ_eq (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = -S.φ x u - S.φ x (hOp S x u) := by
  rw [hOp_def, map_add, S.φ_apply_φ, S.φ_apply_φ, S.η_φ, zero_smul, add_zero, ← S.inner_ξ_right,
    inner_covDeriv_ξ_ξ S x u, zero_smul, add_zero]
  abel

omit [T2Space M] in
/-- On any contact metric manifold, `η(h u) = 0`. -/
@[simp]
theorem η_hOp (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    S.η x (hOp S x u) = 0 := by
  rw [hOp_def, map_add, S.η_φ, S.η_φ, add_zero]

/-- On any contact metric manifold, `∇_ξ ξ = 0`. -/
theorem covDeriv_ξ_ξ_eq_zero {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (x : M) : leviCivitaConnection I M S.ξ x (S.ξ x) = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hcm := hc S.contMDiff_ξ hV x
  rw [S.extDerivEta_eq_covDerivEta S.contMDiff_ξ hV x,
    S.covDerivEta_eq_inner_covDeriv_ξ V S.contMDiff_ξ x] at hcm
  change 1 / 2 * (S.covDerivEta S.ξ V x - inner ℝ (leviCivitaConnection I M S.ξ x (V x)) (S.ξ x)) =
    S.fundamentalForm x (S.ξ x) (V x) at hcm
  rw [S.covDerivEta_eq_inner_covDeriv_ξ S.ξ hV x,
    inner_covDeriv_ξ_ξ S x (V x), S.fundamentalForm_def, S.inner_φ_right, S.φ_ξ,
    inner_zero_left] at hcm
  simp only [inner_zero_left]
  linarith

/-- On any contact metric manifold, `h ξ = 0`. -/
@[simp]
theorem hOp_ξ {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric) (x : M) :
    hOp S x (S.ξ x) = 0 := by
  rw [hOp_def, covDeriv_ξ_ξ_eq_zero hc x, map_zero, S.φ_ξ, map_zero, add_zero]

/-- On any contact metric manifold, `φ ∘ h` is self-adjoint: `⟪φ(h u), v⟫ = ⟪φ(h v), u⟫`. -/
theorem inner_φ_hOp_symm {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric) (x : M)
    (u v : TangentSpace I x) :
    inner ℝ (S.φ x (hOp S x u)) v = inner ℝ (S.φ x (hOp S x v)) u := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hcm := hc hU hV x
  rw [S.extDerivEta_eq_covDerivEta hU hV x, S.covDerivEta_eq_inner_covDeriv_ξ U hV x,
    S.covDerivEta_eq_inner_covDeriv_ξ V hU x, covDeriv_ξ_eq, covDeriv_ξ_eq,
    S.fundamentalForm_def, inner_sub_left, inner_neg_left, inner_sub_left, inner_neg_left] at hcm
  simp only [S.inner_φ_right] at hcm
  rw [S.inner_φ_left x (V x), real_inner_comm (V x) (S.φ x (U x))] at hcm
  have hcomm : inner ℝ (U x) (S.φ x (hOp S x (V x))) = inner ℝ (S.φ x (hOp S x (V x))) (U x) :=
    real_inner_comm _ _
  linarith

/-- On any contact metric manifold, `∇_ξ φ = 0` on smooth vector fields. -/
theorem covDerivPhi_ξ_eq_zero {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi S.ξ Y x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
  refine ext_inner_right ℝ fun z ↦ ?_
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := S.contMDiff_φ_apply hZ
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have h2 := S.isContactMetric_iff_twoDEta.mp hc
  have hfun : ∀ {U V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
      (fun y ↦ 2 * S.fundamentalForm y (U y) (V y)) =
        fun y ↦ mvfderiv I (fun w ↦ S.η w (V w)) y (U y) -
          mvfderiv I (fun w ↦ S.η w (U w)) y (V y) - S.η y (mlieBracket I U V y) :=
    fun hU hV ↦ funext fun y ↦ by rw [← h2 hU hV y, S.twoDEta_def]
  have hderiv : ∀ {U V W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
      2 * mvfderiv I (fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) =
        mvfderiv I (fun y ↦ mvfderiv I (fun w ↦ S.η w (W w)) y (V y)) x (U x) -
          mvfderiv I (fun y ↦ mvfderiv I (fun w ↦ S.η w (V w)) y (W y)) x (U x) -
          mvfderiv I (fun y ↦ S.η y (mlieBracket I V W y)) x (U x) := by
    intro U V W _ hV hW
    have hmul : 2 * mvfderiv I (fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) =
        mvfderiv I (fun y ↦ 2 * S.fundamentalForm y (V y) (W y)) x (U x) := by
      change 2 * _ = mvfderiv I ((2 : ℝ) • fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x)
      rw [TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    have h1 := TauCeti.mdifferentiableAt_mvfderiv_apply
      ((S.contMDiff_η_apply hW).contMDiffAt (x := x)) (by simp) (hmd hV)
    have h2' := TauCeti.mdifferentiableAt_mvfderiv_apply
      ((S.contMDiff_η_apply hV).contMDiffAt (x := x)) (by simp) (hmd hW)
    have h3' := S.mdifferentiableAt_η_apply (contMDiff_mlieBracket hV hW) x
    rw [hmul, hfun hV hW]
    change mvfderiv I (((fun y ↦ mvfderiv I (fun w ↦ S.η w (W w)) y (V y)) -
      (fun y ↦ mvfderiv I (fun w ↦ S.η w (V w)) y (W y))) -
      (fun y ↦ S.η y (mlieBracket I V W y))) x (U x) = _
    rw [mvfderiv_sub (h1.sub h2') h3', mvfderiv_sub h1 h2', sub_apply, sub_apply]
  have hdΦ : ∀ {A B C : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% A) → CMDiff ∞ (T% B) → CMDiff ∞ (T% C) →
      mvfderiv I (fun y ↦ S.fundamentalForm y (B y) (C y)) x (A x) +
        mvfderiv I (fun y ↦ S.fundamentalForm y (C y) (A y)) x (B x) +
        mvfderiv I (fun y ↦ S.fundamentalForm y (A y) (B y)) x (C x) -
        S.fundamentalForm x (mlieBracket I A B x) (C x) -
        S.fundamentalForm x (mlieBracket I B C x) (A x) -
        S.fundamentalForm x (mlieBracket I C A x) (B x) = 0 := by
    intro A B C hA hB hC
    have hbrA := mvfderiv_mlieBracket (S.contMDiff_η_apply hA).contMDiffAt (by simp)
      (hmd hB) (hmd hC)
    have hbrB := mvfderiv_mlieBracket (S.contMDiff_η_apply hB).contMDiffAt (by simp)
      (hmd hC) (hmd hA)
    have hbrC := mvfderiv_mlieBracket (S.contMDiff_η_apply hC).contMDiffAt (by simp)
      (hmd hA) (hmd hB)
    have hjac : S.η x (mlieBracket I (mlieBracket I A B) C x) +
        S.η x (mlieBracket I (mlieBracket I B C) A x) +
        S.η x (mlieBracket I (mlieBracket I C A) B x) = 0 := by
      have hηj := congrArg (S.η x) (jacobi_identity_mlieBracket_apply (I := I)
        (hA.contMDiffAt.of_le (by simp)) (hB.contMDiffAt.of_le (by simp))
        (hC.contMDiffAt.of_le (by simp)))
      rw [mlieBracket_swap_apply (V := mlieBracket I A B) (W := C),
        mlieBracket_swap_apply (V := mlieBracket I B C) (W := A),
        mlieBracket_swap_apply (V := mlieBracket I C A) (W := B)]
      simp only [map_add, map_neg, map_zero] at hηj ⊢
      linarith
    have hAB := h2 (contMDiff_mlieBracket hA hB) hC x
    have hBC := h2 (contMDiff_mlieBracket hB hC) hA x
    have hCA := h2 (contMDiff_mlieBracket hC hA) hB x
    rw [S.twoDEta_def] at hAB hBC hCA
    have hd1 := hderiv hA hB hC
    have hd2 := hderiv hB hC hA
    have hd3 := hderiv hC hA hB
    linear_combination (1 / 2 : ℝ) * (hd1 + hd2 + hd3 + hAB + hBC + hCA - hbrA - hbrB - hbrC + hjac)
  have hdΦ1 := hdΦ hξ hφY hφZ
  have hdΦ2 := hdΦ hξ hY hZ
  have hΦ_φY_φZ : (fun y ↦ S.fundamentalForm y (S.φ y (Y y)) (S.φ y (Z y))) =
      fun y ↦ S.fundamentalForm y (Y y) (Z y) :=
    funext fun y ↦ S.fundamentalForm_φ_φ y (Y y) (Z y)
  have hΦ0 : ∀ W : Π y : M, TangentSpace I y,
      (fun y ↦ S.fundamentalForm y (W y) (S.ξ y)) = fun _ ↦ (0 : ℝ) :=
    fun W ↦ funext fun y ↦ S.fundamentalForm_ξ_right y (W y)
  have hΦ0' : ∀ W : Π y : M, TangentSpace I y,
      (fun y ↦ S.fundamentalForm y (S.ξ y) (W y)) = fun _ ↦ (0 : ℝ) :=
    fun W ↦ funext fun y ↦ S.fundamentalForm_ξ_left y (W y)
  rw [hΦ_φY_φZ, hΦ0, hΦ0', mvfderiv_const,
    show (0 : TangentSpace I x →L[ℝ] ℝ) (S.φ x (Y x)) = 0 from rfl,
    show (0 : TangentSpace I x →L[ℝ] ℝ) (S.φ x (Z x)) = 0 from rfl] at hdΦ1
  rw [hΦ0, hΦ0', mvfderiv_const,
    show (0 : TangentSpace I x →L[ℝ] ℝ) (Y x) = 0 from rfl,
    show (0 : TangentSpace I x →L[ℝ] ℝ) (Z x) = 0 from rfl] at hdΦ2
  have h0_φY_Z : (fun y ↦ inner ℝ (S.φ y (Y y)) (Z y)) + (fun y ↦ inner ℝ (Y y) (S.φ y (Z y))) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ by
    rw [Pi.add_apply, S.inner_φ_left]; ring
  have hmd1 : MDiffAt (fun y ↦ inner ℝ (S.φ y (Y y)) (Z y)) x :=
    (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hφY hZ :
      ContMDiff I 𝓘(ℝ) ∞ _).contMDiffAt.mdifferentiableAt (by simp)
  have hmd2 : MDiffAt (fun y ↦ inner ℝ (Y y) (S.φ y (Z y))) x :=
    (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hY hφZ :
      ContMDiff I 𝓘(ℝ) ∞ _).contMDiffAt.mdifferentiableAt (by simp)
  have hξ_sum := congrArg (fun f ↦ mvfderiv I f x (S.ξ x)) h0_φY_Z
  rw [mvfderiv_add hmd1 hmd2, mvfderiv_const, add_apply,
    show (0 : TangentSpace I x →L[ℝ] ℝ) (S.ξ x) = 0 from rfl] at hξ_sum
  have hη_br : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) →
      S.η x (mlieBracket I S.ξ (fun y ↦ S.φ y (W y)) x) = 0 := by
    intro W hW
    have hw := h2 hξ (S.contMDiff_φ_apply hW) x
    change ((d% fun y ↦ S.η y (S.φ y (W y))) x) (S.ξ x) -
      ((d% fun y ↦ S.η y (S.ξ y)) x) (S.φ x (W x)) -
      S.η x (mlieBracket I S.ξ (fun y ↦ S.φ y (W y)) x) =
      2 * S.fundamentalForm x (S.ξ x) (S.φ x (W x)) at hw
    simp only [S.η_φ, S.η_ξ, mvfderiv_const, zero_apply, S.fundamentalForm_def, S.inner_φ_right,
      S.φ_ξ, map_zero, inner_zero_left] at hw
    linarith
  have hc1 := h2 hφY hZ x
  have hc2 := h2 hY hφZ x
  simp only [S.twoDEta_def, S.η_φ, mvfderiv_const, zero_apply, S.fundamentalForm_def,
    S.inner_φ_φ', S.φ_apply_φ, inner_add_right, inner_neg_right, inner_smul_right,
    S.inner_ξ_right] at hc1 hc2
  rw [S.covDerivPhi_def, inner_sub_left, S.inner_φ_left, sub_neg_eq_add,
    show inner ℝ (leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x (S.ξ x)) (Z x) +
      inner ℝ (leviCivitaConnection I M Y x (S.ξ x)) (S.φ x (Z x)) =
      (1 / 2 : ℝ) * (koszul I S.ξ (fun y ↦ S.φ y (Y y)) Z x +
        koszul I S.ξ Y (fun y ↦ S.φ y (Z y)) x) by
      linarith [two_inner_leviCivitaConnection_eq_koszul (hmd hξ) (hmd hφY) (hmd hZ),
        two_inner_leviCivitaConnection_eq_koszul (hmd hξ) (hmd hY) (hmd hφZ)]]
  simp only [koszul_apply, S.inner_ξ_right, S.inner_ξ_left, S.η_φ]
  rw [mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := S.ξ)] at hdΦ1
  rw [mlieBracket_swap_apply (V := Z) (W := S.ξ)] at hdΦ2
  simp only [mvfderiv_const, zero_apply, S.fundamentalForm_def, S.φ_apply_φ, inner_add_right,
    inner_neg_left, inner_neg_right, inner_smul_right, S.inner_ξ_right, add_zero, S.inner_φ_left,
    inner_zero_left, inner_zero_right, S.φ_ξ, map_neg, hη_br hY, hη_br hZ, mul_zero, neg_zero]
    at hdΦ1 hdΦ2 hξ_sum ⊢
  linear_combination (1 / 2 : ℝ) * (hdΦ1 - hdΦ2 + hξ_sum + hc1 + hc2)

/-- On any contact metric manifold, `h` is self-adjoint: `⟪h u, v⟫ = ⟪u, h v⟫`. -/
theorem inner_hOp_symm {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric) (x : M)
    (u v : TangentSpace I x) :
    inner ℝ (hOp S x u) v = inner ℝ u (hOp S x v) := by
  have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := S.contMDiff_φ_apply hZ
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have htor : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) →
      mlieBracket I S.ξ W x =
        leviCivitaConnection I M W x (S.ξ x) - leviCivitaConnection I M S.ξ x (W x) :=
    fun hW ↦ ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion
        (hmd hξ) (hmd hW)).symm
  have h2 := S.isContactMetric_iff_twoDEta.mp hc
  have hηξ1 : (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext fun y ↦ S.η_ξ y
  have hη_br : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → ∀ y : M,
      S.η y (mlieBracket I S.ξ W y) = mvfderiv I (fun w ↦ S.η w (W w)) y (S.ξ y) := by
    intro W hW y
    have hW2 := h2 hξ hW y
    rw [S.twoDEta_def, S.fundamentalForm_def, S.inner_φ_right, S.φ_ξ, inner_zero_left, hηξ1,
      mvfderiv_const, zero_apply] at hW2
    linarith
  have hξ_dη : mvfderiv I (fun y ↦ inner ℝ (U y) (S.φ y (Z y))) x (S.ξ x) =
      inner ℝ (mlieBracket I S.ξ U x) (S.φ x (Z x)) +
        inner ℝ (U x) (S.φ x (mlieBracket I S.ξ Z x)) := by
    have hfun : (fun y ↦ inner ℝ (U y) (S.φ y (Z y))) =
        fun y ↦ (1 / 2 : ℝ) * (mvfderiv I (fun w ↦ S.η w (Z w)) y (U y) -
          mvfderiv I (fun w ↦ S.η w (U w)) y (Z y) - S.η y (mlieBracket I U Z y)) := by
      funext y
      have h' := h2 hU hZ y
      rw [S.twoDEta_def, S.fundamentalForm_def] at h'
      linarith
    have hmdA := TauCeti.mdifferentiableAt_mvfderiv_apply
      ((S.contMDiff_η_apply hZ).contMDiffAt (x := x)) (by simp) (hmd hU)
    have hmdB := TauCeti.mdifferentiableAt_mvfderiv_apply
      ((S.contMDiff_η_apply hU).contMDiffAt (x := x)) (by simp) (hmd hZ)
    have hmdC := S.mdifferentiableAt_η_apply (contMDiff_mlieBracket hU hZ) x
    have hbrU := mvfderiv_mlieBracket (S.contMDiff_η_apply hU).contMDiffAt (by simp)
      (hmd hZ) (hmd hξ)
    have hbrZ := mvfderiv_mlieBracket (S.contMDiff_η_apply hZ).contMDiffAt (by simp)
      (hmd hξ) (hmd hU)
    have hjac := congrArg (S.η x) (jacobi_identity_mlieBracket_apply (I := I)
      (hξ.contMDiffAt.of_le (by simp)) (hU.contMDiffAt.of_le (by simp))
      (hZ.contMDiffAt.of_le (by simp)))
    have hsw1 : mlieBracket I Z (mlieBracket I S.ξ U) x =
        -mlieBracket I (mlieBracket I S.ξ U) Z x := mlieBracket_swap_apply
    have hsw2 : mlieBracket I S.ξ (mlieBracket I U Z) x =
        -mlieBracket I (mlieBracket I U Z) S.ξ x := mlieBracket_swap_apply
    have hsw3 : mlieBracket I U (mlieBracket I Z S.ξ) x =
        -mlieBracket I (mlieBracket I Z S.ξ) U x := mlieBracket_swap_apply
    rw [hsw1, hsw2, hsw3] at hjac
    simp only [map_add, map_neg, map_zero] at hjac
    have h1 := h2 (contMDiff_mlieBracket hξ hU) hZ x
    have h2' := h2 hU (contMDiff_mlieBracket hZ hξ) x
    have hηU_fun : (fun y ↦ S.η y (mlieBracket I S.ξ U y)) =
        fun y ↦ mvfderiv I (fun w ↦ S.η w (U w)) y (S.ξ y) := funext fun y ↦ hη_br hU y
    have hηZ_fun : (fun y ↦ S.η y (mlieBracket I Z S.ξ y)) =
        fun y ↦ -mvfderiv I (fun w ↦ S.η w (Z w)) y (S.ξ y) := funext fun y ↦ by
      rw [mlieBracket_swap_apply, map_neg, hη_br hZ y]
    rw [S.twoDEta_def, S.fundamentalForm_def, hηU_fun] at h1
    rw [S.twoDEta_def, S.fundamentalForm_def, hηZ_fun] at h2'
    change mvfderiv I (-(fun y ↦ mvfderiv I (fun w ↦ S.η w (Z w)) y (S.ξ y))) x (U x) -
      mvfderiv I (fun y ↦ S.η y (U y)) x (mlieBracket I Z S.ξ x) -
      S.η x (mlieBracket I U (mlieBracket I Z S.ξ) x) =
      2 * inner ℝ (U x) (S.φ x (mlieBracket I Z S.ξ x)) at h2'
    rw [mvfderiv_neg, neg_apply, mlieBracket_swap_apply (V := Z) (W := S.ξ), map_neg, hsw3,
      map_neg, map_neg, inner_neg_right] at h2'
    rw [hfun]
    change mvfderiv I ((1 / 2 : ℝ) • ((fun y ↦ mvfderiv I (fun w ↦ S.η w (Z w)) y (U y)) -
      (fun y ↦ mvfderiv I (fun w ↦ S.η w (U w)) y (Z y)) -
      (fun y ↦ S.η y (mlieBracket I U Z y)))) x (S.ξ x) = _
    rw [TauCeti.mvfderiv_const_smul_field, smul_apply,
      smul_eq_mul, mvfderiv_sub (hmdA.sub hmdB) hmdC, mvfderiv_sub hmdA hmdB,
      sub_apply, sub_apply,
      ← hη_br (contMDiff_mlieBracket hU hZ) x, hsw2, map_neg]
    rw [mlieBracket_swap_apply (V := Z) (W := S.ξ), map_neg] at hbrU
    linear_combination (1 / 2 : ℝ) * (h1 - h2' - hbrZ - hbrU - hjac)
  have hcovZ := covDerivPhi_ξ_eq_zero hc hZ x
  rw [S.covDerivPhi_def, sub_eq_zero] at hcovZ
  have hmc_inner := hmc.mvfderiv_inner_eq S.ξ (hmd hU) (hmd hφZ)
  dsimp only at hmc_inner
  rw [hcovZ, hξ_dη, htor hU, htor hZ, covDeriv_ξ_eq, covDeriv_ξ_eq] at hmc_inner
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, map_sub, map_neg,
    S.inner_φ_φ', S.φ_apply_φ, η_hOp, inner_add_right, inner_smul_right, S.inner_ξ_right,
    zero_mul, sub_zero] at hmc_inner
  linarith

/-- On any contact metric manifold, `h` anticommutes with `φ`: `h (φ u) = -φ (h u)`. -/
theorem hOp_φ {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric) (x : M)
    (u : TangentSpace I x) :
    hOp S x (S.φ x u) = -S.φ x (hOp S x u) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_hOp_symm hc, S.inner_φ_left, inner_neg_left, real_inner_comm, inner_φ_hOp_symm hc]

/-- On any contact metric manifold, `tr h = 0`. -/
theorem trace_hOp {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (hOp S x) = 0 := by
  have heq : hOp S x = ((S.φ x).comp (hOp S x)).comp (S.φ x) := by
    ext u
    simp only [LinearMap.comp_apply, hOp_φ hc, map_neg, S.φ_apply_φ, η_hOp, zero_smul, add_zero,
      neg_neg]
  have hneg : ((hOp S x).comp ((S.φ x).comp (S.φ x))) = -hOp S x := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ, map_add, map_neg, map_smul,
      hOp_ξ hc, smul_zero, add_zero]
  have htr : LinearMap.trace ℝ (TangentSpace I x) (hOp S x) =
      -LinearMap.trace ℝ (TangentSpace I x) (hOp S x) := by
    calc LinearMap.trace ℝ (TangentSpace I x) (hOp S x)
        = LinearMap.trace ℝ (TangentSpace I x) (((S.φ x).comp (hOp S x)).comp (S.φ x)) := by
          rw [← heq]
      _ = LinearMap.trace ℝ (TangentSpace I x) ((S.φ x) * ((hOp S x).comp (S.φ x))) := rfl
      _ = LinearMap.trace ℝ (TangentSpace I x) (((hOp S x).comp (S.φ x)) * (S.φ x)) := by
          rw [LinearMap.trace_mul_comm]
      _ = LinearMap.trace ℝ (TangentSpace I x) (((hOp S x).comp (S.φ x)).comp (S.φ x)) := rfl
      _ = LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp ((S.φ x).comp (S.φ x))) := by
          rw [LinearMap.comp_assoc]
      _ = -LinearMap.trace ℝ (TangentSpace I x) (hOp S x) := by
          rw [hneg, map_neg]
  linarith

/-- On any contact metric manifold, `tr(φ ∘ h) = 0`. -/
theorem trace_φ_comp_hOp {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (hOp S x)) = 0 := by
  have heq : (S.φ x).comp (hOp S x) = ((S.φ x).comp ((S.φ x).comp (hOp S x))).comp (S.φ x) := by
    ext u
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      S.φ_apply_φ, η_hOp, zero_smul, add_zero, hOp_φ hc, neg_neg]
  have hneg : (((S.φ x).comp (hOp S x)).comp ((S.φ x).comp (S.φ x))) =
      -((S.φ x).comp (hOp S x)) := by
    ext u
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, S.φ_apply_φ, map_add, map_neg, map_smul, hOp_ξ hc, smul_zero,
      add_zero, map_neg]
  have htr : LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (hOp S x)) =
      -LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (hOp S x)) := by
    calc LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (hOp S x))
        = LinearMap.trace ℝ (TangentSpace I x)
            (((S.φ x).comp ((S.φ x).comp (hOp S x))).comp (S.φ x)) := by rw [← heq]
      _ = LinearMap.trace ℝ (TangentSpace I x)
            ((S.φ x) * (((S.φ x).comp (hOp S x)).comp (S.φ x))) := by
          rw [LinearMap.comp_assoc]; rfl
      _ = LinearMap.trace ℝ (TangentSpace I x)
            ((((S.φ x).comp (hOp S x)).comp (S.φ x)) * (S.φ x)) := by
          rw [LinearMap.trace_mul_comm]
      _ = LinearMap.trace ℝ (TangentSpace I x)
            ((((S.φ x).comp (hOp S x)).comp (S.φ x)).comp (S.φ x)) := rfl
      _ = LinearMap.trace ℝ (TangentSpace I x)
            (((S.φ x).comp (hOp S x)).comp ((S.φ x).comp (S.φ x))) := by
          rw [LinearMap.comp_assoc]
      _ = -LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (hOp S x)) := by
          rw [hneg, map_neg]
  linarith

/-- `l ξ = 0` on any almost contact metric manifold. -/
@[simp]
theorem lOp_ξ (S : AlmostContactMetricStructure I M) (x : M) : lOp S x (S.ξ x) = 0 := by
  rw [lOp_def, (leviCivitaConnection I M).curvatureTensor_self, LinearMap.zero_apply]

/-- `tr l = Ric(ξ, ξ)` on any almost contact metric manifold. -/
theorem trace_lOp_eq_ricciTensor_ξ_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (lOp S x) =
      (leviCivitaConnection I M).ricciTensor x (S.ξ x) (S.ξ x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_sum_inner _ b,
    (leviCivitaConnection I M).ricciTensor_eq_sum_inner x b (S.ξ x) (S.ξ x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lOp_def, real_inner_comm]

omit [T2Space M] in
/-- Smoothness of `x ↦ h_x(U_x)` for any smooth vector field `U`. -/
theorem contMDiff_hOp_apply (S : AlmostContactMetricStructure I M)
    {U : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) :
    CMDiff ∞ (T% fun x ↦ hOp S x (U x)) := by
  have heq : (T% fun x ↦ hOp S x (U x)) =
      T% ((fun x ↦ S.φ x (leviCivitaConnection I M S.ξ x (U x))) +
        (fun x ↦ S.φ x (S.φ x (U x)))) :=
    funext fun x ↦ TotalSpace.ext rfl (heq_of_eq (hOp_def S x (U x)))
  rw [heq]
  exact (S.contMDiff_φ_apply ((leviCivitaConnection I M).contMDiff_apply hU
    (S.contMDiff_ξ : CMDiff ∞ (T% S.ξ)))).add_section
    (S.contMDiff_φ_apply (S.contMDiff_φ_apply hU))

/-- On any contact metric manifold, `tr(h²) = ∑ᵢ ‖h(bᵢ)‖²` for any orthonormal basis `b`. -/
theorem trace_hOp_sq_eq_sum_norm_sq {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (hOp S x)) =
      ∑ i, ‖hOp S x (b i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, ← inner_hOp_symm hc, real_inner_self_eq_norm_sq]

/-- On any contact metric manifold, `tr(h²) ≥ 0`. -/
theorem trace_hOp_sq_nonneg {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (x : M) :
    0 ≤ LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (hOp S x)) := by
  rw [trace_hOp_sq_eq_sum_norm_sq hc x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- On any contact metric manifold, `tr(h²) = 0` implies `h = 0`. -/
theorem hOp_eq_zero_of_trace_hOp_sq_eq_zero {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) (x : M)
    (htr : LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (hOp S x)) = 0) :
    hOp S x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [trace_hOp_sq_eq_sum_norm_sq hc x b,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at htr
  ext u
  rw [← b.sum_repr' u, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : hOp S x (b i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (htr i (Finset.mem_univ i)))
  rw [map_smul, hi, smul_zero]

/-- Identity `l(U) = U - η(U) ξ - h²(U) + φ((∇_ξ h)(U))` on any contact metric manifold. -/
theorem lOp_eq_sub_hOp_sq_add_φ_covDeriv_hOp {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (x : M) :
    lOp S x (U x) =
      U x - S.η x (U x) • S.ξ x - (hOp S x).comp (hOp S x) (U x) +
        S.φ x (leviCivitaConnection I M (fun y ↦ hOp S y (U y)) x (S.ξ x) -
          hOp S x (leviCivitaConnection I M U x (S.ξ x))) := by
  let cov := leviCivitaConnection I M
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have htor : mlieBracket I U S.ξ x = cov S.ξ x (U x) - cov U x (S.ξ x) :=
    ((cov.torsion_eq_zero_iff.mp (isLeviCivitaConnection_leviCivitaConnection (I := I)
      (M := M)).torsion) (hmd hU) (hmd S.contMDiff_ξ)).symm
  have hcovξ_U : (fun y ↦ cov S.ξ y (U y)) =
      -(fun y ↦ S.φ y (U y)) - (fun y ↦ S.φ y (hOp S y (U y))) :=
    funext fun y ↦ by rw [Pi.sub_apply, Pi.neg_apply, covDeriv_ξ_eq]
  have hcovξ_ξ : (fun y ↦ cov S.ξ y (S.ξ y)) = (0 : Π y : M, TangentSpace I y) :=
    funext fun y ↦ covDeriv_ξ_ξ_eq_zero hc y
  have hcov1 : cov (fun y ↦ S.φ y (U y)) x (S.ξ x) = S.φ x (cov U x (S.ξ x)) := by
    have h0 := covDerivPhi_ξ_eq_zero hc hU x
    rw [S.covDerivPhi_def, sub_eq_zero] at h0; exact h0
  have hcov2 : cov (fun y ↦ S.φ y (hOp S y (U y))) x (S.ξ x) =
      S.φ x (cov (fun y ↦ hOp S y (U y)) x (S.ξ x)) := by
    have h0 := covDerivPhi_ξ_eq_zero hc (contMDiff_hOp_apply S hU) x
    rw [S.covDerivPhi_def, sub_eq_zero] at h0; exact h0
  have hξsm : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hmd_negφU : MDiffAt (T% (-(fun y ↦ S.φ y (U y)))) x :=
    (ContMDiff.neg_section (S.contMDiff_φ_apply hU)).contMDiffAt.mdifferentiableAt (by simp)
  have hmd_φhU : MDiffAt (T% (fun y ↦ S.φ y (hOp S y (U y)))) x :=
    (S.contMDiff_φ_apply (contMDiff_hOp_apply S hU)).contMDiffAt.mdifferentiableAt (by simp)
  have hmd_φU : MDiffAt (T% (fun y ↦ S.φ y (U y))) x :=
    (S.contMDiff_φ_apply hU).contMDiffAt.mdifferentiableAt (by simp)
  rw [lOp_def, cov.curvatureTensor_apply x hU hξsm hξsm,
    curvatureOperator_apply, hcovξ_ξ, cov.isCovariantDerivativeOnUniv.zero trivial,
    zero_apply, hcovξ_U,
    cov.isCovariantDerivativeOnUniv.sub hmd_negφU hmd_φhU trivial,
    sub_apply,
    cov.isCovariantDerivativeOnUniv.neg hmd_φU trivial,
    neg_apply,
    hcov1, hcov2, htor,
    map_sub (cov S.ξ x),
    covDeriv_ξ_eq S x (cov S.ξ x (U x)), covDeriv_ξ_eq S x (cov U x (S.ξ x)),
    covDeriv_ξ_eq S x (U x)]
  simp only [map_sub, map_neg, hOp_φ hc, S.φ_apply_φ, η_hOp, LinearMap.comp_apply,
    zero_smul, add_zero]
  abel

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mdifferentiableAt_sum_section {ι : Type*} (s : Finset ι)
    {W : ι → Π y : M, TangentSpace I y} {x : M}
    (hW : ∀ i ∈ s, MDifferentiableAt I I.tangent (T% (W i)) x) :
    MDifferentiableAt I I.tangent (T% (fun y ↦ ∑ i ∈ s, W i y)) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (contMDiff_zeroSection ℝ _).mdifferentiableAt one_ne_zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact mdifferentiableAt_add_section (hW a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi))

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mdifferentiableAt_endo_apply
    (T : ∀ y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y)
    (hT : ∀ {G : Π y : M, TangentSpace I y}, CMDiff ∞ (T% G) →
      CMDiff ∞ (T% fun y ↦ T y (G y)))
    (x : M) {U : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) :
    MDiffAt (T% fun y ↦ T y (U y)) x := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  let b0 := Module.finBasis ℝ E
  obtain ⟨G, hG, hGeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b0 hx
  let c : Fin (Module.finrank ℝ E) → M → ℝ :=
    fun i ↦ (LinearMap.piApply (e.localFrameCoeff I b0 i)) U
  have hGeq' : ∀ᶠ w in 𝓝 x, ∀ i, G i w = e.localFrame b0 i w := by
    rw [Filter.eventually_all]; exact hGeq
  have h_ev : (T% fun w ↦ T w (U w)) =ᶠ[𝓝 x]
      (T% fun w ↦ ∑ i, (c i • fun z ↦ T z (G i z)) w) := by
    filter_upwards [e.eventually_eq_localFrame_sum_coeff_smul (I := I) (s := U) b0 hx,
      hGeq'] with w hw hGw
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    rw [hw]
    simp only [Pi.smul_apply', c, LinearMap.piApply_apply, map_sum, map_smul, hGw]
  exact (mdifferentiableAt_sum_section Finset.univ fun i _ ↦
    MDifferentiableAt.smul_section (I := I)
      (mdifferentiableAt_localFrameCoeff b0 hx hU i)
      ((hT (hG i)).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq h_ev

omit [T2Space M] in
/-- Tensoriality of the covariant derivative of a smooth `(1, 1)`-tensor field `T` along `z`. -/
theorem tensorialAt_covDerivEndo
    (T : ∀ y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y)
    (x : M)
    (hT : ∀ {U : Π y : M, TangentSpace I y}, MDiffAt (T% U) x →
      MDiffAt (T% fun y ↦ T y (U y)) x)
    (z : TangentSpace I x) :
    TensorialAt I E
      (fun U : Π y : M, TangentSpace I y ↦
        leviCivitaConnection I M (fun y ↦ T y (U y)) x z -
          T x (leviCivitaConnection I M U x z)) x where
  smul {f U} hf hU := by
    let cov := leviCivitaConnection I M
    have heq : (fun y ↦ T y ((f • U) y)) = f • fun y ↦ T y (U y) :=
      funext fun y ↦ by simp
    rw [heq, cov.covariantDerivative_smul_section_apply hf (hT hU) z,
      cov.covariantDerivative_smul_section_apply hf hU z]
    simp only [map_add, map_smul, smul_sub]
    abel
  add {U V} hU hV := by
    let cov := leviCivitaConnection I M
    have heq : (fun y ↦ T y ((U + V) y)) = (fun y ↦ T y (U y)) + (fun y ↦ T y (V y)) :=
      funext fun y ↦ by simp [Pi.add_apply]
    rw [heq, cov.isCovariantDerivativeOnUniv.add (hT hU) (hT hV) trivial,
      cov.isCovariantDerivativeOnUniv.add hU hV trivial, add_apply, add_apply, map_add]
    abel

/-- Trace identity `tr l = Ric(ξ, ξ) = (dim M - 1) - tr(h²)` on any contact metric manifold
(Equation (7), `484.tex:83`). -/
theorem trace_lOp_eq_sub_trace_hOp_sq {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (lOp S x) =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) -
        LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (hOp S x)) := by
  let cov := leviCivitaConnection I M
  let hten := tensorialAt_covDerivEndo (I := I) (hOp S) x
    (mdifferentiableAt_endo_apply (hOp S) (contMDiff_hOp_apply S) x) (S.ξ x)
  let D : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (TensorialAt.mkHom _ x hten).toLinearMap
  have hD_apply : ∀ {U : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) →
      D (U x) = cov (fun y ↦ hOp S y (U y)) x (S.ξ x) - hOp S x (cov U x (S.ξ x)) :=
    fun hU ↦ TensorialAt.mkHom_apply hten (hU.contMDiffAt.mdifferentiableAt (by simp))
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.φ x).comp D
  have hA_ξ : A (S.ξ x) = 0 := by
    have hξsm : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
    rw [LinearMap.comp_apply, hD_apply hξsm]
    have hhξ : (fun y ↦ hOp S y (S.ξ y)) = (0 : Π y : M, TangentSpace I y) :=
      funext fun y ↦ hOp_ξ hc y
    rw [hhξ, cov.isCovariantDerivativeOnUniv.zero trivial, covDeriv_ξ_ξ_eq_zero hc x,
      zero_apply, map_zero, sub_self, map_zero]
  have hA_φ : ∀ u : TangentSpace I x, A (S.φ x u) = -S.φ x (A u) := by
    intro u
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    have hφU : CMDiff ∞ (T% fun y ↦ S.φ y (U y)) := S.contMDiff_φ_apply hU
    have hhU : CMDiff ∞ (T% fun y ↦ hOp S y (U y)) := contMDiff_hOp_apply S hU
    have hhφ : (fun y ↦ hOp S y (S.φ y (U y))) = -(fun y ↦ S.φ y (hOp S y (U y))) :=
      funext fun y ↦ by rw [Pi.neg_apply, hOp_φ hc]
    have hcov1 : cov (fun y ↦ S.φ y (U y)) x (S.ξ x) = S.φ x (cov U x (S.ξ x)) := by
      have h0 := covDerivPhi_ξ_eq_zero hc hU x
      rw [S.covDerivPhi_def, sub_eq_zero] at h0; exact h0
    have hcov2 : cov (fun y ↦ S.φ y (hOp S y (U y))) x (S.ξ x) =
        S.φ x (cov (fun y ↦ hOp S y (U y)) x (S.ξ x)) := by
      have h0 := covDerivPhi_ξ_eq_zero hc hhU x
      rw [S.covDerivPhi_def, sub_eq_zero] at h0; exact h0
    have hneg_cov : cov (-fun y ↦ S.φ y (hOp S y (U y))) x (S.ξ x) =
        -cov (fun y ↦ S.φ y (hOp S y (U y))) x (S.ξ x) := by
      have hmd_φh : MDiffAt (T% fun y ↦ S.φ y (hOp S y (U y))) x := by
        have h' := ((S.contMDiff_φ_apply hhU).contMDiffAt (x := x)).mdifferentiableAt (by simp)
        simpa only [← S.φ_def] using h'
      rw [cov.isCovariantDerivativeOnUniv.neg hmd_φh trivial, neg_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hD_apply hφU, hD_apply hU, hhφ, hneg_cov,
      hcov1, hcov2, hOp_φ hc]
    simp only [map_sub, map_neg]
    module
  have hA_eq : A = ((S.φ x).comp A).comp (S.φ x) := by
    ext u
    have hηA : S.η x (A u) = 0 := by dsimp only [A]; rw [LinearMap.comp_apply, S.η_φ]
    simp only [LinearMap.comp_apply, hA_φ, map_neg, S.φ_apply_φ, hηA, zero_smul, add_zero,
      neg_neg]
  have hA_neg : (A.comp ((S.φ x).comp (S.φ x))) = -A := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ, map_add, map_neg, map_smul,
      hA_ξ, smul_zero, add_zero]
  have htrA : LinearMap.trace ℝ (TangentSpace I x) A = 0 := by
    have htr2 : LinearMap.trace ℝ (TangentSpace I x) A =
        -LinearMap.trace ℝ (TangentSpace I x) A := by
      calc LinearMap.trace ℝ (TangentSpace I x) A
          = LinearMap.trace ℝ (TangentSpace I x) (((S.φ x).comp A).comp (S.φ x)) := by
            rw [← hA_eq]
        _ = LinearMap.trace ℝ (TangentSpace I x) ((S.φ x) * (A.comp (S.φ x))) := rfl
        _ = LinearMap.trace ℝ (TangentSpace I x) ((A.comp (S.φ x)) * (S.φ x)) := by
            rw [LinearMap.trace_mul_comm]
        _ = LinearMap.trace ℝ (TangentSpace I x) ((A.comp (S.φ x)).comp (S.φ x)) := rfl
        _ = LinearMap.trace ℝ (TangentSpace I x) (A.comp ((S.φ x).comp (S.φ x))) := by
            rw [LinearMap.comp_assoc]
        _ = -LinearMap.trace ℝ (TangentSpace I x) A := by rw [hA_neg, map_neg]
    linarith
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, inner ℝ (b i) (lOp S x (b i)) =
      1 - ‖inner ℝ (b i) (S.ξ x)‖ ^ 2 -
        inner ℝ (b i) ((hOp S x).comp (hOp S x) (b i)) + inner ℝ (b i) (A (b i)) := by
    intro i
    obtain ⟨Bi, hBi, hBix⟩ := exists_contMDiff_section_eq I E ∞ (b i)
    have hl := lOp_eq_sub_hOp_sq_add_φ_covDeriv_hOp hc hBi x
    rw [hBix, ← hD_apply hBi] at hl
    rw [hl]
    simp only [inner_add_right, inner_sub_right, inner_smul_right, b.inner_eq_one,
      S.inner_ξ_right, LinearMap.comp_apply, A, LinearMap.comp_apply, hBix,
      Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    b.sum_sq_norm_inner_right, S.norm_ξ, one_pow,
    ← LinearMap.trace_eq_sum_inner _ b, htrA, add_zero]

/-- Characterization of `K`-contact manifolds: a contact metric manifold is `K`-contact if and
only if `tr l = dim M - 1` everywhere. -/
theorem isKContact_iff_trace_lOp_eq {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) :
    S.IsKContact ↔
      ∀ x : M, LinearMap.trace ℝ (TangentSpace I x) (lOp S x) =
        (Module.finrank ℝ (TangentSpace I x) : ℝ) - 1 := by
  rw [hc.isKContact_iff_covDeriv_ξ]
  refine ⟨fun hk x ↦ ?_, fun htr x u ↦ ?_⟩
  · have hh0 : hOp S x = 0 := by
      ext u; rw [hOp_def, hk x u, LinearMap.zero_apply, map_neg, neg_add_cancel]
    rw [trace_lOp_eq_sub_trace_hOp_sq hc x, hh0, LinearMap.zero_comp, map_zero, sub_zero]
  · have h0 := htr x
    rw [trace_lOp_eq_sub_trace_hOp_sq hc x] at h0
    have hsq0 : LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (hOp S x)) = 0 := by linarith
    have hh0 : hOp S x u = 0 := by
      rw [hOp_eq_zero_of_trace_hOp_sq_eq_zero hc x hsq0, LinearMap.zero_apply]
    rw [covDeriv_ξ_eq, hh0, map_zero, sub_zero]

/-- Any `3`-dimensional `K`-contact manifold is Sasakian (Section 2). -/
theorem isSasakian_of_isKContact_of_finrank_eq_three
    {S : AlmostContactMetricStructure I M} (hdim : Module.finrank ℝ E = 3) (hk : S.IsKContact) :
    S.IsSasakian := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [S.isSasakian_iff_covDerivPhi]
  intro X Y hX hY x
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hξ_cov : ∀ (y : M) (u : TangentSpace I y),
      leviCivitaConnection I M S.ξ y u = -S.φ y u :=
    hk.1.isKContact_iff_covDeriv_ξ.mp hk
  have hcov_ξ : ∀ (U : Π y : M, TangentSpace I y),
      S.covDerivPhi U S.ξ x = -U x + S.η x (U x) • S.ξ x := by
    intro U
    rw [S.covDerivPhi_def]
    have hφξ : (fun y ↦ S.φ y (S.ξ y)) = (0 : Π y : M, TangentSpace I y) :=
      funext fun y ↦ S.φ_ξ y
    rw [hφξ, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero trivial,
      zero_apply, hξ_cov x (U x), map_neg, S.φ_apply_φ]
    abel
  have hskew : ∀ (U : Π y : M, TangentSpace I y) (V W : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
      inner ℝ (S.covDerivPhi U V x) (W x) = -inner ℝ (V x) (S.covDerivPhi U W x) := by
    intro U V W hU hV hW
    let f₁ : M → ℝ := fun y ↦ inner ℝ (S.φ y (V y)) (W y)
    let f₂ : M → ℝ := fun y ↦ inner ℝ (V y) (S.φ y (W y))
    have hfun : f₁ + f₂ = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by simp only [f₁, f₂, Pi.add_apply, S.inner_φ_left]; ring
    have h1 := hmc.mvfderiv_inner_eq U (hmd (S.contMDiff_φ_apply hV)) (hmd hW)
    have h2' := hmc.mvfderiv_inner_eq U (hmd hV) (hmd (S.contMDiff_φ_apply hW))
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x (U x)) hfun
    have hmd1 : MDiffAt f₁ x :=
      (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (S.contMDiff_φ_apply hV) hW : ContMDiff I 𝓘(ℝ) ∞ f₁).contMDiffAt.mdifferentiableAt
        (by simp)
    have hmd2 : MDiffAt f₂ x :=
      (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        hV (S.contMDiff_φ_apply hW) : ContMDiff I 𝓘(ℝ) ∞ f₂).contMDiffAt.mdifferentiableAt
        (by simp)
    rw [mvfderiv_add hmd1 hmd2, mvfderiv_const, add_apply, zero_apply] at hd
    change mvfderiv I f₁ x (U x) = _ at h1
    change mvfderiv I f₂ x (U x) = _ at h2'
    simp only [← S.φ_def] at h1 h2'
    rw [S.covDerivPhi_def, S.covDerivPhi_def, inner_sub_left, inner_sub_right,
      S.inner_φ_left x (leviCivitaConnection I M V x (U x)) (W x),
      S.inner_φ_right x (V x) (leviCivitaConnection I M W x (U x))]
    linarith
  have hleib : ∀ (U V : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
      S.covDerivPhi U (fun y ↦ S.φ y (V y)) x + S.φ x (S.covDerivPhi U V x) =
        inner ℝ (U x) (S.φ x (V x)) • S.ξ x - S.η x (V x) • S.φ x (U x) := by
    intro U V hU hV
    let cov := leviCivitaConnection I M
    have hφ2 : (fun y ↦ S.φ y (S.φ y (V y))) =
        (-V) + ((fun y ↦ S.η y (V y)) • S.ξ) :=
      funext fun y ↦ by rw [Pi.add_apply, Pi.neg_apply, Pi.smul_apply', S.φ_apply_φ]
    have hηV : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (V y)) := S.contMDiff_η_apply hV
    have hce := S.covDerivEta_eq_inner_covDeriv_ξ U hV x
    rw [S.covDerivEta_def, hξ_cov x (U x), inner_neg_left, S.inner_φ_left, neg_neg] at hce
    have hdη : mvfderiv I (fun y ↦ S.η y (V y)) x (U x) =
        inner ℝ (U x) (S.φ x (V x)) + S.η x (cov V x (U x)) := by linarith
    have hnegV : CMDiff ∞ (T% (-V)) := ContMDiff.neg_section hV
    have hηVξ : CMDiff ∞ (T% ((fun y ↦ S.η y (V y)) • S.ξ)) :=
      ContMDiff.smul_section hηV S.contMDiff_ξ
    have hsm := cov.covariantDerivative_smul_section_apply
      (hηV.contMDiffAt.mdifferentiableAt (by simp)) (hmd S.contMDiff_ξ) (U x)
    simp only [← S.ξ_def] at hsm
    rw [S.covDerivPhi_def, S.covDerivPhi_def, hφ2,
      cov.isCovariantDerivativeOnUniv.add
        (hnegV.contMDiffAt.mdifferentiableAt (by simp))
        (hηVξ.contMDiffAt.mdifferentiableAt (by simp)) trivial,
      add_apply,
      cov.isCovariantDerivativeOnUniv.neg (hmd hV) trivial,
      neg_apply, hsm,
      hξ_cov x (U x), hdη, map_sub, S.φ_apply_φ, smul_neg]
    module
  refine ext_inner_right ℝ fun z ↦ ?_
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  obtain ⟨b, hb2, hφ0, hφ1, _⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  obtain ⟨B0, hB0, hB0x⟩ := exists_contMDiff_section_eq I E ∞ (b 0)
  obtain ⟨B1, hB1, hB1x⟩ := exists_contMDiff_section_eq I E ∞ (b 1)
  have hten0 := tensorialAt_covDerivEndo (I := I) S.φ x
    (mdifferentiableAt_endo_apply S.φ (fun hG ↦ S.contMDiff_φ_apply hG) x) (b 0)
  have hten1 := tensorialAt_covDerivEndo (I := I) S.φ x
    (mdifferentiableAt_endo_apply S.φ (fun hG ↦ S.contMDiff_φ_apply hG) x) (b 1)
  have hmdφ : MDiffAt (T% fun y ↦ S.φ y (B0 y)) x :=
    (S.contMDiff_φ_apply hB0).contMDiffAt.mdifferentiableAt (by simp)
  have hφB0_x : (fun y ↦ S.φ y (B0 y)) x = b 1 := by simp [hB0x, hφ0]
  have h001 : inner ℝ (S.covDerivPhi B0 B0 x) (b 1) = 0 := by
    have hl := congrArg (fun w ↦ inner ℝ w (b 0)) (hleib B0 B0 hB0 hB0)
    have hB1_φ : S.covDerivPhi B0 (fun y ↦ S.φ y (B0 y)) x = S.covDerivPhi B0 B1 x := by
      have heq1 : S.covDerivPhi B0 (fun y ↦ S.φ y (B0 y)) x =
          TensorialAt.mkHom _ x hten0 ((fun y ↦ S.φ y (B0 y)) x) := by
        rw [S.covDerivPhi_def, hB0x]
        exact (TensorialAt.mkHom_apply hten0 hmdφ).symm
      have heq2 : S.covDerivPhi B0 B1 x = TensorialAt.mkHom _ x hten0 (B1 x) := by
        rw [S.covDerivPhi_def, hB0x]
        exact (TensorialAt.mkHom_apply hten0 (hB1.contMDiffAt.mdifferentiableAt (by simp))).symm
      rw [heq1, heq2, hφB0_x, hB1x]
    rw [hB1_φ] at hl
    simp only [inner_add_left, S.inner_φ_left, hB0x, hφ0, hη0,
      b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), zero_smul, sub_zero, inner_zero_left] at hl
    have hsk := hskew B0 B0 B1 hB0 hB0 hB1
    rw [hB0x, hB1x] at hsk
    have hsk' : inner ℝ (S.covDerivPhi B0 B1 x) (b 0) = -inner ℝ (S.covDerivPhi B0 B0 x) (b 1) := by
      rw [real_inner_comm]; linarith
    linarith
  have h101 : inner ℝ (S.covDerivPhi B1 B0 x) (b 1) = 0 := by
    have hl := congrArg (fun w ↦ inner ℝ w (b 0)) (hleib B1 B0 hB1 hB0)
    have hB1_φ : S.covDerivPhi B1 (fun y ↦ S.φ y (B0 y)) x = S.covDerivPhi B1 B1 x := by
      have heq1 : S.covDerivPhi B1 (fun y ↦ S.φ y (B0 y)) x =
          TensorialAt.mkHom _ x hten1 ((fun y ↦ S.φ y (B0 y)) x) := by
        rw [S.covDerivPhi_def, hB1x]
        exact (TensorialAt.mkHom_apply hten1 hmdφ).symm
      have heq2 : S.covDerivPhi B1 B1 x = TensorialAt.mkHom _ x hten1 (b 1) := by
        rw [S.covDerivPhi_def, hB1x]
        have h := (TensorialAt.mkHom_apply hten1 (hB1.contMDiffAt.mdifferentiableAt (by simp))).symm
        rwa [hB1x] at h
      rw [heq1, heq2, hφB0_x]
    rw [hB1_φ] at hl
    simp only [inner_add_left, S.inner_φ_left, hB0x, hB1x, hφ0, hφ1, hη0, b.inner_eq_one,
      one_smul, zero_smul, sub_zero, S.inner_ξ_left] at hl
    have hsk := hskew B1 B0 B1 hB1 hB0 hB1
    rw [hB0x, hB1x] at hsk
    have hsk' : inner ℝ (S.covDerivPhi B1 B1 x) (b 0) = -inner ℝ (S.covDerivPhi B1 B0 x) (b 1) := by
      rw [real_inner_comm]; linarith
    linarith
  let F : Fin 3 → Π y : M, TangentSpace I y := ![B0, B1, S.ξ]
  have hF : ∀ i : Fin 3, CMDiff ∞ (T% (F i)) := fun i ↦ by
    fin_cases i
    · exact hB0
    · exact hB1
    · exact S.contMDiff_ξ
  have hFx : ∀ i : Fin 3, F i x = b i := fun i ↦ by
    fin_cases i <;> simp [F, hB0x, hB1x, hb2]
  have hbasis : ∀ (i j k : Fin 3),
      inner ℝ (S.covDerivPhi (F i) (F j) x) (b k) =
        inner ℝ (b i) (b j) * inner ℝ (S.ξ x) (b k) - S.η x (b j) * inner ℝ (b i) (b k) := by
    intro i j k
    have h_i2 : ∀ (j' k' : Fin 3),
        inner ℝ (S.covDerivPhi (F 2) (F j') x) (b k') =
          inner ℝ (b 2) (b j') * inner ℝ (S.ξ x) (b k') - S.η x (b j') * inner ℝ (b 2) (b k') := by
      intro j' k'
      change inner ℝ (S.covDerivPhi S.ξ (F j') x) (b k') = _
      rw [covDerivPhi_ξ_eq_zero hk.1 (hF j') x, inner_zero_left, hb2, ← S.inner_ξ_left]
      ring
    have h_j2 : ∀ (i' k' : Fin 3),
        inner ℝ (S.covDerivPhi (F i') (F 2) x) (b k') =
          inner ℝ (b i') (b 2) * inner ℝ (S.ξ x) (b k') - S.η x (b 2) * inner ℝ (b i') (b k') := by
      intro i' k'
      change inner ℝ (S.covDerivPhi (F i') S.ξ x) (b k') = _
      rw [hcov_ξ (F i'), hFx i', inner_add_left, inner_neg_left, inner_smul_left,
        RCLike.conj_to_real, hb2, S.η_ξ, one_mul, ← S.inner_ξ_right]
      ring
    have h_k2 : ∀ (i' j' : Fin 3),
        inner ℝ (S.covDerivPhi (F i') (F j') x) (b 2) =
          inner ℝ (b i') (b j') * inner ℝ (S.ξ x) (b 2) - S.η x (b j') * inner ℝ (b i') (b 2) := by
      intro i' j'
      have hsk := hskew (F i') (F j') (F 2) (hF i') (hF j') (hF 2)
      rw [hFx j', hFx 2] at hsk
      have hj2 := h_j2 i' j'
      have hneg_hj2 : -inner ℝ (b j') (S.covDerivPhi (F i') (F 2) x) =
          -(inner ℝ (b i') (b 2) * inner ℝ (S.ξ x) (b j') -
            (S.η x) (b 2) * inner ℝ (b i') (b j')) :=
        congrArg Neg.neg ((real_inner_comm _ _).trans hj2)
      rw [hsk, hneg_hj2, hb2, S.η_ξ, S.inner_ξ_ξ, S.inner_ξ_left, real_inner_comm (b j') (b i')]
      ring
    have h_jj : ∀ (i' j' : Fin 3),
        inner ℝ (S.covDerivPhi (F i') (F j') x) (b j') =
          inner ℝ (b i') (b j') * inner ℝ (S.ξ x) (b j') -
            S.η x (b j') * inner ℝ (b i') (b j') := by
      intro i' j'
      have hsk := hskew (F i') (F j') (F j') (hF i') (hF j') (hF j')
      rw [hFx j', real_inner_comm] at hsk
      have h0 : inner ℝ (b j') (S.covDerivPhi (F i') (F j') x) = 0 := by linarith
      rw [real_inner_comm, h0, ← S.inner_ξ_left]
      ring
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals try exact h_i2 _ _
    all_goals try exact h_j2 _ _
    all_goals try exact h_k2 _ _
    all_goals try exact h_jj _ _
    · change inner ℝ (S.covDerivPhi (F 0) (F 0) x) (b 1) = _
      simpa [F, hη0, hη1, hb2, b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)] using h001
    · change inner ℝ (S.covDerivPhi (F 0) (F 1) x) (b 0) = _
      have hsk := hskew (F 0) (F 1) (F 0) (hF 0) (hF 1) (hF 0)
      simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, hB0x, hB1x] at hsk
      have h001' : inner ℝ (b 1) (S.covDerivPhi B0 B0 x) = 0 := by
        rw [real_inner_comm]; exact h001
      change inner ℝ (S.covDerivPhi B0 B1 x) (b 0) =
        inner ℝ (b 0) (b 1) * inner ℝ (S.ξ x) (b 0) - S.η x (b 1) * inner ℝ (b 0) (b 0)
      rw [hsk, h001', neg_zero, hη1, b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)]
      ring
    · change inner ℝ (S.covDerivPhi (F 1) (F 0) x) (b 1) = _
      simpa [F, hη0, hη1, hb2, b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)] using h101
    · change inner ℝ (S.covDerivPhi (F 1) (F 1) x) (b 0) = _
      have hsk := hskew (F 1) (F 0) (F 1) (hF 1) (hF 0) (hF 1)
      simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, hB0x, hB1x] at hsk
      rw [h101, eq_comm, neg_eq_zero, real_inner_comm] at hsk
      change inner ℝ (S.covDerivPhi B1 B1 x) (b 0) =
        inner ℝ (b 1) (b 1) * inner ℝ (S.ξ x) (b 0) - S.η x (b 1) * inner ℝ (b 1) (b 0)
      rw [hsk, hη1, ← hb2, b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), mul_zero,
        zero_mul, sub_zero]
  have hten_Y := tensorialAt_covDerivEndo (I := I) S.φ x
    (mdifferentiableAt_endo_apply S.φ (fun hG ↦ S.contMDiff_φ_apply hG) x) (X x)
  let DY : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (TensorialAt.mkHom _ x hten_Y).toLinearMap
  have hDY_apply : ∀ {U : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) →
      DY (U x) = S.covDerivPhi X U x :=
    fun hU ↦ TensorialAt.mkHom_apply hten_Y (hU.contMDiffAt.mdifferentiableAt (by simp))
  have hX_exp : X x = ∑ i : Fin 3, inner ℝ (b i) (X x) • b i := (b.sum_repr' (X x)).symm
  have hY_exp : Y x = ∑ j : Fin 3, inner ℝ (b j) (Y x) • b j := (b.sum_repr' (Y x)).symm
  have hZ_exp : Z x = ∑ k : Fin 3, inner ℝ (b k) (Z x) • b k := (b.sum_repr' (Z x)).symm
  have h_orth : ∀ (m : Fin 3) (v : TangentSpace I x),
      ∑ l : Fin 3, inner ℝ (b l) v * inner ℝ (b m) (b l) = inner ℝ (b m) v := by
    intro m v
    simp_rw [b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [← hDY_apply hY, hY_exp, map_sum]
  simp only [map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real]
  conv_lhs =>
    arg 2; ext j
    rw [← hFx j, hDY_apply (hF j), hFx j]
  have hX_lin : ∀ j : Fin 3,
      S.covDerivPhi X (F j) x = ∑ i : Fin 3, inner ℝ (b i) (X x) • S.covDerivPhi (F i) (F j) x := by
    intro j
    rw [S.covDerivPhi_def]
    conv_lhs => rw [hX_exp]
    simp only [map_sum, map_smul, S.covDerivPhi_def, hFx, smul_sub, Finset.sum_sub_distrib]
  simp_rw [hX_lin, sum_inner, inner_smul_left, RCLike.conj_to_real]
  conv_lhs =>
    arg 2; ext j; arg 2; arg 2; ext i
    rw [hZ_exp, inner_sum]
  simp_rw [inner_smul_right, hbasis, Finset.mul_sum]
  conv_rhs =>
    rw [hX_exp, hY_exp, hZ_exp]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    map_sum, map_smul, inner_sub_left]
  simp_rw [h_orth]
  simp only [smul_eq_mul, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  congr 1
  · simp only [Fin.sum_univ_three]
    rw [real_inner_comm (b 0) (b 1), real_inner_comm (b 0) (b 2), real_inner_comm (b 1) (b 2)]
    ring
  · simp only [Fin.sum_univ_three]
    rw [real_inner_comm (b 0) (b 1), real_inner_comm (b 0) (b 2), real_inner_comm (b 1) (b 2)]
    ring

/-- Differentiability of `y ↦ φ_y(h_y(U_y))` at `x` for a section `U` differentiable at `x`. -/
theorem mdifferentiableAt_φ_hOp_apply (S : AlmostContactMetricStructure I M)
    (x : M) {U : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) :
    MDiffAt (T% fun y ↦ S.φ y (hOp S y (U y))) x :=
  mdifferentiableAt_endo_apply (fun y ↦ (S.φ y).comp (hOp S y))
    (fun hG ↦ S.contMDiff_φ_apply (contMDiff_hOp_apply S hG)) x hU

/-- Covariant derivative `(∇_z (φ ∘ h))` as a linear endomorphism of `T_x M`. -/
@[nolint defsWithUnderscore]
def covDerivPhiHOp (S : AlmostContactMetricStructure I M) (x : M)
    (z : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (TensorialAt.mkHom
    (fun U : Π y : M, TangentSpace I y ↦
      leviCivitaConnection I M (fun y ↦ S.φ y (hOp S y (U y))) x z -
        S.φ x (hOp S x (leviCivitaConnection I M U x z)))
    x (tensorialAt_covDerivEndo (I := I) (fun y ↦ (S.φ y).comp (hOp S y)) x
      (mdifferentiableAt_φ_hOp_apply S x) z)).toLinearMap

/-- Evaluation of `covDerivPhiHOp` on a smooth vector field `U`. -/
theorem covDerivPhiHOp_apply (S : AlmostContactMetricStructure I M) (x : M)
    (z : TangentSpace I x) {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) :
    covDerivPhiHOp S x z (U x) =
      leviCivitaConnection I M (fun y ↦ S.φ y (hOp S y (U y))) x z -
        S.φ x (hOp S x (leviCivitaConnection I M U x z)) :=
  TensorialAt.mkHom_apply
    (tensorialAt_covDerivEndo (I := I) (fun y ↦ (S.φ y).comp (hOp S y)) x
      (mdifferentiableAt_φ_hOp_apply S x) z)
    (hU.contMDiffAt.mdifferentiableAt (by simp))

/-- Additivity of `covDerivPhiHOp` in the differentiation direction `z`. -/
theorem covDerivPhiHOp_add_left (S : AlmostContactMetricStructure I M) (x : M)
    (z₁ z₂ w : TangentSpace I x) :
    covDerivPhiHOp S x (z₁ + z₂) w = covDerivPhiHOp S x z₁ w + covDerivPhiHOp S x z₂ w := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [covDerivPhiHOp_apply S x (z₁ + z₂) hU, covDerivPhiHOp_apply S x z₁ hU,
    covDerivPhiHOp_apply S x z₂ hU, map_add, map_add, map_add, map_add]
  abel

/-- Scalar homogeneity of `covDerivPhiHOp` in the differentiation direction `z`. -/
theorem covDerivPhiHOp_smul_left (S : AlmostContactMetricStructure I M) (x : M)
    (c : ℝ) (z w : TangentSpace I x) :
    covDerivPhiHOp S x (c • z) w = c • covDerivPhiHOp S x z w := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [covDerivPhiHOp_apply S x (c • z) hU, covDerivPhiHOp_apply S x z hU,
    map_smul, map_smul, map_smul, map_smul, smul_sub]

/-- The divergence `(div (φ h))_x(u) = tr(z ↦ (∇_z (φ h)) u)` of the `(1, 1)`-tensor field
`φ ∘ h` (Equation (17), `484.tex:152`). -/
@[nolint defsWithUnderscore]
def divPhiHOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] ℝ where
  toFun u := LinearMap.trace ℝ (TangentSpace I x)
    { toFun := fun z ↦ covDerivPhiHOp S x z u
      map_add' := fun z₁ z₂ ↦ covDerivPhiHOp_add_left S x z₁ z₂ u
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply]
        exact covDerivPhiHOp_smul_left S x c z u }
  map_add' u₁ u₂ := by
    have hL :
        ({ toFun := fun z ↦ covDerivPhiHOp S x z (u₁ + u₂)
           map_add' := fun z₁ z₂ ↦ covDerivPhiHOp_add_left S x z₁ z₂ (u₁ + u₂)
           map_smul' := fun c z ↦ by
             rw [RingHom.id_apply]; exact covDerivPhiHOp_smul_left S x c z (u₁ + u₂) } :
          TangentSpace I x →ₗ[ℝ] TangentSpace I x) =
        ({ toFun := fun z ↦ covDerivPhiHOp S x z u₁
           map_add' := fun z₁ z₂ ↦ covDerivPhiHOp_add_left S x z₁ z₂ u₁
           map_smul' := fun c z ↦ by
             rw [RingHom.id_apply]; exact covDerivPhiHOp_smul_left S x c z u₁ } :
          TangentSpace I x →ₗ[ℝ] TangentSpace I x) +
        ({ toFun := fun z ↦ covDerivPhiHOp S x z u₂
           map_add' := fun z₁ z₂ ↦ covDerivPhiHOp_add_left S x z₁ z₂ u₂
           map_smul' := fun c z ↦ by
             rw [RingHom.id_apply]; exact covDerivPhiHOp_smul_left S x c z u₂ } :
          TangentSpace I x →ₗ[ℝ] TangentSpace I x) := by
      ext z
      exact map_add (covDerivPhiHOp S x z) u₁ u₂
    rw [hL, map_add]
  map_smul' c u := by
    have hL :
        ({ toFun := fun z ↦ covDerivPhiHOp S x z (c • u)
           map_add' := fun z₁ z₂ ↦ covDerivPhiHOp_add_left S x z₁ z₂ (c • u)
           map_smul' := fun d z ↦ by
             rw [RingHom.id_apply]; exact covDerivPhiHOp_smul_left S x d z (c • u) } :
          TangentSpace I x →ₗ[ℝ] TangentSpace I x) =
        c • ({ toFun := fun z ↦ covDerivPhiHOp S x z u
               map_add' := fun z₁ z₂ ↦ covDerivPhiHOp_add_left S x z₁ z₂ u
               map_smul' := fun d z ↦ by
                 rw [RingHom.id_apply]; exact covDerivPhiHOp_smul_left S x d z u } :
              TangentSpace I x →ₗ[ℝ] TangentSpace I x) := by
      ext z
      exact map_smul (covDerivPhiHOp S x z) c u
    rw [hL, map_smul, RingHom.id_apply]

/-- Orthonormal-basis contraction formula for `divPhiHOp`. -/
theorem divPhiHOp_eq_sum (S : AlmostContactMetricStructure I M) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u : TangentSpace I x) :
    divPhiHOp S x u = ∑ i, inner ℝ (covDerivPhiHOp S x (b i) u) (b i) := by
  change LinearMap.trace ℝ (TangentSpace I x) _ = _
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]
  rfl

/-- Blair's divergence identity `div(φ h)(u) = 2 η(u) - ⟪Q ξ, u⟫` on a `3`-dimensional contact
metric manifold (Section 3.1). -/
theorem divPhiHOp_eq_of_finrank_eq_three {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) (hdim : Module.finrank ℝ E = 3) (x : M) (u : TangentSpace I x) :
    divPhiHOp S x u = 2 * S.η x u - inner ℝ (ricciOperator I x (S.ξ x)) u := by
  let cov := leviCivitaConnection I M
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨b, hb2, hφ0, _, _⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  obtain ⟨B0, hB0, hB0x⟩ := exists_contMDiff_section_eq I E ∞ (b 0)
  obtain ⟨B1, hB1, hB1x⟩ := exists_contMDiff_section_eq I E ∞ (b 1)
  let B : Fin 3 → Π y : M, TangentSpace I y := ![B0, B1, S.ξ]
  have hB : ∀ i : Fin 3, CMDiff ∞ (T% (B i)) := fun i ↦ by
    fin_cases i
    · exact hB0
    · exact hB1
    · exact S.contMDiff_ξ
  have hBx : ∀ i : Fin 3, B i x = b i := fun i ↦ by
    fin_cases i <;> simp [B, hB0x, hB1x, hb2]
  rw [divPhiHOp_eq_sum S x b (U x)]
  have hφh_eq : (fun y ↦ S.φ y (hOp S y (U y))) =
      -(fun y ↦ cov S.ξ y (U y)) - (fun y ↦ S.φ y (U y)) :=
    funext fun y ↦ by rw [Pi.sub_apply, Pi.neg_apply, covDeriv_ξ_eq]; abel
  have hric_id : ∀ i : Fin 3,
      cov (fun y ↦ cov S.ξ y (U y)) x (b i) - cov S.ξ x (cov U x (b i)) =
        cov.curvatureTensor x (b i) (U x) (S.ξ x) +
          (cov (fun y ↦ cov S.ξ y (B i y)) x (U x) - cov S.ξ x (cov (B i) x (U x))) := by
    intro i
    have hR : cov.curvatureTensor x (b i) (U x) (S.ξ x) = cov.curvatureOperator (B i) U S.ξ x := by
      conv_lhs => rw [← hBx i]
      exact cov.curvatureTensor_apply x (hB i) hU S.contMDiff_ξ
    have htor : mlieBracket I (B i) U x = cov U x (b i) - cov (B i) x (U x) := by
      rw [← hBx i]
      exact ((cov.torsion_eq_zero_iff.mp (isLeviCivitaConnection_leviCivitaConnection (I := I)
        (M := M)).torsion) (hmd (hB i)) (hmd hU)).symm
    rw [hR, curvatureOperator_apply, htor, map_sub, hBx i]
    abel
  have hφ_md_U : ∀ {V : Π y : M, TangentSpace I y}, MDiffAt (T% V) x →
      MDiffAt (T% fun y ↦ S.φ y (V y)) x :=
    mdifferentiableAt_endo_apply S.φ (fun hG ↦ S.contMDiff_φ_apply hG) x
  have hh_md_U : ∀ {V : Π y : M, TangentSpace I y}, MDiffAt (T% V) x →
      MDiffAt (T% fun y ↦ hOp S y (V y)) x :=
    mdifferentiableAt_endo_apply (hOp S) (contMDiff_hOp_apply S) x
  have htr_Dξ : ∑ i : Fin 3,
      inner ℝ (cov (fun y ↦ cov S.ξ y (B i y)) x (U x) -
        cov S.ξ x (cov (B i) x (U x))) (b i) = 0 := by
    have hcovξ_md : ∀ {V : Π y : M, TangentSpace I y}, MDiffAt (T% V) x →
        MDiffAt (T% fun y ↦ cov S.ξ y (V y)) x := by
      have hmd' : ∀ {V : Π y : M, TangentSpace I y}, MDiffAt (T% V) x →
          MDiffAt (T% fun y ↦ -S.φ y (V y) - S.φ y (hOp S y (V y))) x :=
        mdifferentiableAt_endo_apply
          (fun y ↦ ({ toFun := fun v ↦ -S.φ y v - S.φ y (hOp S y v),
                       map_add' := fun u v ↦ by simp only [map_add]; abel,
                       map_smul' := fun c u ↦ by
                         simp only [map_smul, RingHom.id_apply, smul_sub, smul_neg] } :
            TangentSpace I y →ₗ[ℝ] TangentSpace I y))
          (fun {G} hG ↦ (S.contMDiff_φ_apply hG).neg_section.sub_section
            (S.contMDiff_φ_apply (contMDiff_hOp_apply S hG))) x
      intro V hV
      have heq_sec : (T% fun y ↦ cov S.ξ y (V y)) =
          (T% fun y ↦ -S.φ y (V y) - S.φ y (hOp S y (V y))) :=
        funext fun y ↦ TotalSpace.ext rfl (heq_of_eq (covDeriv_ξ_eq S y (V y)))
      rw [heq_sec]
      exact hmd' hV
    have hten_ξ := tensorialAt_covDerivEndo (I := I) (fun y ↦ cov S.ξ y) x hcovξ_md (U x)
    let Dξ : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      (TensorialAt.mkHom _ x hten_ξ).toLinearMap
    have hDξ_apply : ∀ {V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% V) →
        Dξ (V x) = cov (fun y ↦ cov S.ξ y (V y)) x (U x) - cov S.ξ x (cov V x (U x)) :=
      fun hV ↦ TensorialAt.mkHom_apply hten_ξ (hV.contMDiffAt.mdifferentiableAt (by simp))
    let Tφh : TangentSpace I x →ₗ[ℝ] TangentSpace I x := covDerivPhiHOp S x (U x)
    have htr_skew_self : ∀ (A_op S_op : TangentSpace I x →ₗ[ℝ] TangentSpace I x),
        (∀ v w, inner ℝ (A_op v) w = -inner ℝ v (A_op w)) →
        (∀ v w, inner ℝ (S_op v) w = inner ℝ v (S_op w)) →
        LinearMap.trace ℝ (TangentSpace I x) (A_op.comp S_op) = 0 := by
      intro A_op S_op hA_sk hS_sa
      have htr : LinearMap.trace ℝ (TangentSpace I x) (A_op.comp S_op) =
          -LinearMap.trace ℝ (TangentSpace I x) (A_op.comp S_op) := by
        calc LinearMap.trace ℝ (TangentSpace I x) (A_op.comp S_op)
            = LinearMap.trace ℝ (TangentSpace I x) (A_op * S_op) := rfl
          _ = LinearMap.trace ℝ (TangentSpace I x) (S_op * A_op) := by
              rw [LinearMap.trace_mul_comm]
          _ = LinearMap.trace ℝ (TangentSpace I x) (S_op.comp A_op) := rfl
          _ = ∑ i : Fin 3, inner ℝ (b i) (S_op.comp A_op (b i)) :=
              LinearMap.trace_eq_sum_inner _ b
          _ = -∑ i : Fin 3, inner ℝ (b i) (A_op.comp S_op (b i)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hS_sa (b i) (A_op (b i)),
                real_inner_comm, hA_sk]
          _ = -LinearMap.trace ℝ (TangentSpace I x) (A_op.comp S_op) := by
              rw [← LinearMap.trace_eq_sum_inner _ b]
      linarith
    let hten_φ := tensorialAt_covDerivEndo (I := I) S.φ x hφ_md_U (U x)
    let Dφ : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (TensorialAt.mkHom _ x hten_φ).toLinearMap
    have hDφ_apply : ∀ {V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% V) →
        Dφ (V x) = cov (fun y ↦ S.φ y (V y)) x (U x) - S.φ x (cov V x (U x)) :=
      fun hV ↦ TensorialAt.mkHom_apply hten_φ (hV.contMDiffAt.mdifferentiableAt (by simp))
    let hten_h := tensorialAt_covDerivEndo (I := I) (hOp S) x hh_md_U (U x)
    let Dh : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (TensorialAt.mkHom _ x hten_h).toLinearMap
    have hDh_apply : ∀ {V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% V) →
        Dh (V x) = cov (fun y ↦ hOp S y (V y)) x (U x) - hOp S x (cov V x (U x)) :=
      fun hV ↦ TensorialAt.mkHom_apply hten_h (hV.contMDiffAt.mdifferentiableAt (by simp))
    have hTφh_decomp : Tφh = Dφ.comp (hOp S x) + (S.φ x).comp Dh := by
      ext v
      obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      dsimp only [Tφh]
      rw [covDerivPhiHOp_apply S x (U x) hV, hDφ_apply (contMDiff_hOp_apply S hV), hDh_apply hV,
        map_sub]
      abel
    have hDφ_sk : ∀ v w, inner ℝ (Dφ v) w = -inner ℝ v (Dφ w) := by
      intro v w
      obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
      obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
      let f1 : M → ℝ := fun y ↦ inner ℝ (S.φ y (V y)) (W y)
      let f2 : M → ℝ := fun y ↦ inner ℝ (V y) (S.φ y (W y))
      have hfun : f1 + f2 = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ by simp only [f1, f2, Pi.add_apply, S.inner_φ_left]; ring
      have hd := congrArg (fun f ↦ mvfderiv I f x (U x)) hfun
      rw [mvfderiv_add
        ((ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          (S.contMDiff_φ_apply hV) hW : ContMDiff I 𝓘(ℝ) ∞ f1).contMDiffAt.mdifferentiableAt
          (by simp))
        ((ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          hV (S.contMDiff_φ_apply hW) : ContMDiff I 𝓘(ℝ) ∞ f2).contMDiffAt.mdifferentiableAt
          (by simp)),
        mvfderiv_const, add_apply, zero_apply,
        hmc.mvfderiv_inner_eq U (hφ_md_U (hmd hV)) (hmd hW),
        hmc.mvfderiv_inner_eq U (hmd hV) (hφ_md_U (hmd hW))] at hd
      dsimp only at hd
      rw [S.inner_φ_left x (V x), S.inner_φ_right x (cov V x (U x))] at hd
      rw [hDφ_apply hV, hDφ_apply hW, inner_sub_left, inner_sub_right, S.inner_φ_left,
        S.inner_φ_right, neg_neg]
      linarith
    have hDh_sa : ∀ v w, inner ℝ (Dh v) w = inner ℝ v (Dh w) := by
      intro v w
      obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
      obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
      have hfun : (fun y ↦ inner ℝ (hOp S y (V y)) (W y)) -
          (fun y ↦ inner ℝ (V y) (hOp S y (W y))) =
          fun _ ↦ (0 : ℝ) := funext fun y ↦ by rw [Pi.sub_apply, inner_hOp_symm hc]; ring
      have hd := congrArg (fun f ↦ mvfderiv I f x (U x)) hfun
      rw [mvfderiv_sub
        ((ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          (contMDiff_hOp_apply S hV) hW : ContMDiff I 𝓘(ℝ) ∞ _).contMDiffAt.mdifferentiableAt
          (by simp))
        ((ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          hV (contMDiff_hOp_apply S hW) : ContMDiff I 𝓘(ℝ) ∞ _).contMDiffAt.mdifferentiableAt
          (by simp)),
        mvfderiv_const, sub_apply, zero_apply,
        hmc.mvfderiv_inner_eq U (hh_md_U (hmd hV)) (hmd hW),
        hmc.mvfderiv_inner_eq U (hmd hV) (hh_md_U (hmd hW))] at hd
      dsimp only at hd
      rw [inner_hOp_symm hc x (V x) _, ← inner_hOp_symm hc x _ (W x)] at hd
      rw [hDh_apply hV, hDh_apply hW, inner_sub_left, inner_sub_right]
      linarith
    have htr_Tφh : LinearMap.trace ℝ (TangentSpace I x) Tφh = 0 := by
      rw [hTφh_decomp, map_add,
        htr_skew_self Dφ (hOp S x) hDφ_sk (inner_hOp_symm hc x),
        htr_skew_self (S.φ x) Dh (S.inner_φ_left x) hDh_sa, add_zero]
    have htr_Dξ : LinearMap.trace ℝ (TangentSpace I x) Dξ = 0 := by
      have hDξ_eq : Dξ = -Tφh - Dφ := by
        ext v
        obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
        rw [LinearMap.sub_apply, LinearMap.neg_apply, hDξ_apply hV, hDφ_apply hV]
        dsimp only [Tφh]
        rw [covDerivPhiHOp_apply S x (U x) hV]
        have heq : (fun y ↦ cov S.ξ y (V y)) =
            -(fun y ↦ S.φ y (V y)) - (fun y ↦ S.φ y (hOp S y (V y))) :=
          funext fun y ↦ by rw [Pi.sub_apply, Pi.neg_apply, covDeriv_ξ_eq]
        have h1 : CMDiff ∞ (T% fun y ↦ S.φ y (V y)) := S.contMDiff_φ_apply hV
        have h2 : CMDiff ∞ (T% fun y ↦ S.φ y (hOp S y (V y))) :=
          S.contMDiff_φ_apply (contMDiff_hOp_apply S hV)
        dsimp only [cov]
        rw [heq,
          (leviCivitaConnection I M).isCovariantDerivativeOnUniv.sub
            (h1.neg_section.contMDiffAt.mdifferentiableAt (by simp))
            (h2.contMDiffAt.mdifferentiableAt (by simp)) trivial,
          sub_apply,
          (leviCivitaConnection I M).isCovariantDerivativeOnUniv.neg
            (h1.contMDiffAt.mdifferentiableAt (by simp)) trivial,
          neg_apply, covDeriv_ξ_eq]
        abel
      have htr_Dφ : LinearMap.trace ℝ (TangentSpace I x) Dφ = 0 := by
        rw [LinearMap.trace_eq_sum_inner _ b]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 := hDφ_sk (b i) (b i)
        rw [real_inner_comm] at h0
        linarith
      rw [hDξ_eq, map_sub, map_neg, htr_Tφh, htr_Dφ, neg_zero, sub_zero]
    rw [← htr_Dξ, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hBx i, hDξ_apply (hB i), hBx i, real_inner_comm]
  have hdiv_φ : -∑ i : Fin 3, inner ℝ (S.covDerivPhi (B i) U x) (b i) = 2 * S.η x (U x) := by
    have hskew_φ : ∀ (W V Z : Π y : M, TangentSpace I y),
        CMDiff ∞ (T% W) → CMDiff ∞ (T% V) → CMDiff ∞ (T% Z) →
        inner ℝ (S.covDerivPhi W V x) (Z x) = -inner ℝ (V x) (S.covDerivPhi W Z x) := by
      intro W V Z hW hV hZ
      let f1 : M → ℝ := fun y ↦ inner ℝ (S.φ y (V y)) (Z y)
      let f2 : M → ℝ := fun y ↦ inner ℝ (V y) (S.φ y (Z y))
      have hfun : f1 + f2 = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ by simp only [f1, f2, Pi.add_apply, S.inner_φ_left]; ring
      have hd := congrArg (fun f ↦ mvfderiv I f x (W x)) hfun
      rw [mvfderiv_add
        ((ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          (S.contMDiff_φ_apply hV) hZ : ContMDiff I 𝓘(ℝ) ∞ f1).contMDiffAt.mdifferentiableAt
          (by simp))
        ((ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          hV (S.contMDiff_φ_apply hZ) : ContMDiff I 𝓘(ℝ) ∞ f2).contMDiffAt.mdifferentiableAt
          (by simp)),
        mvfderiv_const, add_apply, zero_apply,
        hmc.mvfderiv_inner_eq W (hφ_md_U (hmd hV)) (hmd hZ),
        hmc.mvfderiv_inner_eq W (hmd hV) (hφ_md_U (hmd hZ))] at hd
      dsimp only at hd
      rw [S.inner_φ_left x (V x), S.inner_φ_right x (cov V x (W x))] at hd
      rw [S.covDerivPhi_def, S.covDerivPhi_def, inner_sub_left, inner_sub_right, S.inner_φ_left,
        S.inner_φ_right, neg_neg]
      linarith
    have hdiag0 : ∀ i : Fin 3, inner ℝ (S.covDerivPhi (B i) (B i) x) (b i) = 0 := by
      intro i
      have hsk := hskew_φ (B i) (B i) (B i) (hB i) (hB i) (hB i)
      rw [hBx i] at hsk
      conv_rhs at hsk => rw [real_inner_comm]
      linarith
    have hleib0 : ∀ i : Fin 3,
        S.covDerivPhi (B i) (fun y ↦ S.φ y (B0 y)) x + S.φ x (S.covDerivPhi (B i) B0 x) =
          inner ℝ (cov S.ξ x (b i)) (b 0) • S.ξ x - S.η x (b 0) • cov S.ξ x (b i) := by
      intro i
      have hφ2 : (fun y ↦ S.φ y (S.φ y (B0 y))) = (-B0) + ((fun y ↦ S.η y (B0 y)) • S.ξ) :=
        funext fun y ↦ by simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply', S.φ_apply_φ]
      have hηB0 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (B0 y)) := S.contMDiff_η_apply hB0
      have hηB0_md : MDiffAt (fun y ↦ S.η y (B0 y)) x :=
        hηB0.contMDiffAt.mdifferentiableAt (by simp)
      have hξ_md : MDiffAt (T% S.ξ) x := S.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)
      have hce := S.covDerivEta_eq_inner_covDeriv_ξ (B i) hB0 x
      rw [S.covDerivEta_def, hBx i, hB0x] at hce
      have hdη : mvfderiv I (fun y ↦ S.η y (B0 y)) x (b i) =
          inner ℝ (cov S.ξ x (b i)) (b 0) + S.η x (cov B0 x (b i)) := by linarith
      rw [S.covDerivPhi_def, S.covDerivPhi_def, hφ2,
        cov.isCovariantDerivativeOnUniv.add
          (hB0.neg_section.contMDiffAt.mdifferentiableAt (by simp))
          (hηB0_md.smul_section hξ_md) trivial,
        add_apply,
        cov.isCovariantDerivativeOnUniv.neg
          (hB0.contMDiffAt.mdifferentiableAt (by simp)) trivial,
        neg_apply,
        cov.covariantDerivative_smul_section_apply hηB0_md hξ_md (B i x),
        hBx i, hB0x, hdη, hη0, map_sub, S.φ_apply_φ]
      module
    have h001 : inner ℝ (S.covDerivPhi (B 0) (B 0) x) (b 1) = 0 := by
      have hl := congrArg (fun w ↦ inner ℝ w (b 0)) (hleib0 0)
      have hφB0_x : (fun y ↦ S.φ y (B0 y)) x = b 1 := by simp [hB0x, hφ0]
      have hten0 := tensorialAt_covDerivEndo (I := I) S.φ x hφ_md_U (b 0)
      have hmdφ : MDiffAt (T% fun y ↦ S.φ y (B0 y)) x :=
        (S.contMDiff_φ_apply hB0).contMDiffAt.mdifferentiableAt (by simp)
      have hB1_φ : S.covDerivPhi (B 0) (fun y ↦ S.φ y (B0 y)) x = S.covDerivPhi (B 0) B1 x := by
        have heq1 : S.covDerivPhi (B 0) (fun y ↦ S.φ y (B0 y)) x =
            TensorialAt.mkHom _ x hten0 ((fun y ↦ S.φ y (B0 y)) x) := by
          rw [S.covDerivPhi_def, hBx 0]
          exact (TensorialAt.mkHom_apply hten0 hmdφ).symm
        have heq2 : S.covDerivPhi (B 0) B1 x = TensorialAt.mkHom _ x hten0 (B1 x) := by
          rw [S.covDerivPhi_def, hBx 0]
          exact (TensorialAt.mkHom_apply hten0 (hB1.contMDiffAt.mdifferentiableAt (by simp))).symm
        rw [heq1, heq2, hφB0_x, hB1x]
      rw [hB1_φ] at hl
      simp only [inner_add_left, S.inner_φ_left, hφ0, hη0, zero_smul, sub_zero, inner_smul_left,
        RCLike.conj_to_real, S.inner_ξ_left, mul_zero] at hl
      have hsk := hskew_φ (B 0) (B 0) (B 1) (hB 0) (hB 0) (hB 1)
      rw [hBx 0] at hsk
      change inner ℝ (S.covDerivPhi (B 0) (B 0) x) (B1 x) =
        -inner ℝ (b 0) (S.covDerivPhi (B 0) B1 x) at hsk
      rw [hB1x] at hsk
      conv_rhs at hsk => rw [real_inner_comm]
      change inner ℝ (S.covDerivPhi (B 0) B1 x) (b 0) +
        -inner ℝ (S.covDerivPhi (B 0) (B 0) x) (b 1) = _ at hl
      linarith
    have h110 : inner ℝ (S.covDerivPhi (B 1) (B 1) x) (b 0) = 0 := by
      have hl := congrArg (fun w ↦ inner ℝ w (b 0)) (hleib0 1)
      have hφB0_x : (fun y ↦ S.φ y (B0 y)) x = b 1 := by simp [hB0x, hφ0]
      have hten1 := tensorialAt_covDerivEndo (I := I) S.φ x hφ_md_U (b 1)
      have hmdφ : MDiffAt (T% fun y ↦ S.φ y (B0 y)) x :=
        (S.contMDiff_φ_apply hB0).contMDiffAt.mdifferentiableAt (by simp)
      have hB1_φ : S.covDerivPhi (B 1) (fun y ↦ S.φ y (B0 y)) x = S.covDerivPhi (B 1) B1 x := by
        have heq1 : S.covDerivPhi (B 1) (fun y ↦ S.φ y (B0 y)) x =
            TensorialAt.mkHom _ x hten1 ((fun y ↦ S.φ y (B0 y)) x) := by
          rw [S.covDerivPhi_def, hBx 1]
          exact (TensorialAt.mkHom_apply hten1 hmdφ).symm
        have heq2 : S.covDerivPhi (B 1) B1 x = TensorialAt.mkHom _ x hten1 (B1 x) := by
          rw [S.covDerivPhi_def, hBx 1]
          exact (TensorialAt.mkHom_apply hten1 (hB1.contMDiffAt.mdifferentiableAt (by simp))).symm
        rw [heq1, heq2, hφB0_x, hB1x]
      rw [hB1_φ] at hl
      simp only [inner_add_left, S.inner_φ_left, hφ0, hη0, zero_smul, sub_zero, inner_smul_left,
        RCLike.conj_to_real, S.inner_ξ_left, mul_zero] at hl
      have hsk := hskew_φ (B 1) (B 1) (B 0) (hB 1) (hB 1) (hB 0)
      rw [hBx 1, hBx 0] at hsk
      conv_rhs at hsk => rw [real_inner_comm]
      change inner ℝ (S.covDerivPhi (B 1) (B 1) x) (b 0) +
        -inner ℝ (S.covDerivPhi (B 1) (B 0) x) (b 1) = _ at hl
      linarith
    have h002 : inner ℝ (S.covDerivPhi (B 0) (B 0) x) (b 2) =
        1 + inner ℝ (hOp S x (b 0)) (b 0) := by
      have hsk := hskew_φ (B 0) (B 0) (B 2) (hB 0) (hB 0) (hB 2)
      rw [hBx 0, hBx 2] at hsk
      have hB2_eq : S.covDerivPhi (B 0) (B 2) x = -S.φ x (cov S.ξ x (b 0)) := by
        change S.covDerivPhi (B 0) S.ξ x = -S.φ x (cov S.ξ x (b 0))
        rw [S.covDerivPhi_def, hBx 0]
        have hφξ : (fun y ↦ S.φ y (S.ξ y)) = (0 : Π y : M, TangentSpace I y) :=
          funext fun y ↦ S.φ_ξ y
        rw [hφξ, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero trivial]
        dsimp only [cov]
        exact zero_sub _
      rw [hsk, hB2_eq, covDeriv_ξ_eq, map_sub, map_neg, S.φ_apply_φ, hη0, zero_smul,
        add_zero, S.φ_apply_φ, η_hOp, zero_smul, add_zero, sub_neg_eq_add, neg_neg, neg_add,
        inner_add_right, inner_neg_right, inner_neg_right, b.inner_eq_one,
        real_inner_comm (b 0)]
      ring
    have h112 : inner ℝ (S.covDerivPhi (B 1) (B 1) x) (b 2) =
        1 + inner ℝ (hOp S x (b 1)) (b 1) := by
      have hsk := hskew_φ (B 1) (B 1) (B 2) (hB 1) (hB 1) (hB 2)
      rw [hBx 1, hBx 2] at hsk
      have hB2_eq : S.covDerivPhi (B 1) (B 2) x = -S.φ x (cov S.ξ x (b 1)) := by
        change S.covDerivPhi (B 1) S.ξ x = -S.φ x (cov S.ξ x (b 1))
        rw [S.covDerivPhi_def, hBx 1]
        have hφξ : (fun y ↦ S.φ y (S.ξ y)) = (0 : Π y : M, TangentSpace I y) :=
          funext fun y ↦ S.φ_ξ y
        rw [hφξ, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero trivial]
        dsimp only [cov]
        exact zero_sub _
      rw [hsk, hB2_eq, covDeriv_ξ_eq, map_sub, map_neg, S.φ_apply_φ, hη1, zero_smul,
        add_zero, S.φ_apply_φ, η_hOp, zero_smul, add_zero, sub_neg_eq_add, neg_neg, neg_add,
        inner_add_right, inner_neg_right, inner_neg_right, b.inner_eq_one,
        real_inner_comm (b 1)]
      ring
    have htr_h_3 : inner ℝ (hOp S x (b 0)) (b 0) + inner ℝ (hOp S x (b 1)) (b 1) = 0 := by
      have htr0 := trace_hOp hc x
      rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_three, hb2, hOp_ξ hc, inner_zero_right,
        add_zero, ← inner_hOp_symm hc x (b 0) (b 0), ← inner_hOp_symm hc x (b 1) (b 1)] at htr0
      exact htr0
    have hU_exp : U x = ∑ j : Fin 3, inner ℝ (b j) (U x) • b j := (b.sum_repr' (U x)).symm
    have hterm_i : ∀ i : Fin 3,
        -inner ℝ (S.covDerivPhi (B i) U x) (b i) =
          ∑ j : Fin 3, inner ℝ (b j) (U x) * inner ℝ (S.covDerivPhi (B i) (B i) x) (b j) := by
      intro i
      have hsk_U := hskew_φ (B i) U (B i) (hB i) hU (hB i)
      rw [hBx i] at hsk_U
      rw [hsk_U, neg_neg]
      conv_lhs => rw [hU_exp]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (b j)]
    rw [← Finset.sum_neg_distrib]
    simp_rw [hterm_i, Fin.sum_univ_three]
    have h20 : S.covDerivPhi (B 2) (B 2) x = 0 := by
      change S.covDerivPhi S.ξ S.ξ x = 0
      exact covDerivPhi_ξ_eq_zero hc S.contMDiff_ξ x
    rw [hdiag0 0, hdiag0 1, h20, inner_zero_left, inner_zero_left, inner_zero_left,
      h001, h002, h110, h112, hb2, S.inner_ξ_left]
    linear_combination (S.η x (U x)) * htr_h_3
  have hcovξU : CMDiff ∞ (T% fun y ↦ cov S.ξ y (U y)) :=
    (leviCivitaConnection I M).contMDiff_apply hU S.contMDiff_ξ
  have hφU : CMDiff ∞ (T% fun y ↦ S.φ y (U y)) := S.contMDiff_φ_apply hU
  have hsum_term : ∀ i : Fin 3,
      inner ℝ (covDerivPhiHOp S x (b i) (U x)) (b i) =
        -inner ℝ (cov.curvatureTensor x (b i) (U x) (S.ξ x)) (b i) -
          inner ℝ (cov (fun y ↦ cov S.ξ y (B i y)) x (U x) - cov S.ξ x (cov (B i) x (U x))) (b i) -
          inner ℝ (S.covDerivPhi (B i) U x) (b i) := by
    intro i
    rw [covDerivPhiHOp_apply S x (b i) hU, hφh_eq,
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.sub
        (hcovξU.neg_section.contMDiffAt.mdifferentiableAt (by simp))
        (hφU.contMDiffAt.mdifferentiableAt (by simp)) trivial,
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.neg
        (hcovξU.contMDiffAt.mdifferentiableAt (by simp)) trivial,
      sub_apply, neg_apply]
    have hsub : -cov (fun y ↦ cov S.ξ y (U y)) x (b i) - cov (fun y ↦ S.φ y (U y)) x (b i) -
        (S.φ x (hOp S x (cov U x (b i)))) =
        -(cov (fun y ↦ cov S.ξ y (U y)) x (b i) - cov S.ξ x (cov U x (b i))) -
          S.covDerivPhi (B i) U x := by
      rw [S.covDerivPhi_def, hBx i, covDeriv_ξ_eq]
      abel
    dsimp only [cov] at hsub ⊢
    rw [hsub, hric_id i, neg_add, inner_sub_left, inner_add_left, inner_neg_left, inner_neg_left]
    dsimp only [cov]
    ring
  simp_rw [hsum_term]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hric_sum : -∑ i : Fin 3, inner ℝ (cov.curvatureTensor x (b i) (U x) (S.ξ x)) (b i) =
      -inner ℝ (ricciOperator I x (S.ξ x)) (U x) := by
    rw [inner_ricciOperator,
      IsMetricCompatible.ricciTensor_comm cov hmc (torsion_leviCivitaConnection_eq_zero I) x
        (S.ξ x) (U x),
      cov.ricciTensor_eq_sum_inner x b (U x) (S.ξ x)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm]
  linarith [hric_sum, htr_Dξ, hdiv_φ]

end GeneralContactMetric

end Papers.arxiv_2206_04898
