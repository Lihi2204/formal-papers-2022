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

public import Papers.arxiv_2206_04898.CurvatureThreeDim
public import Papers.arxiv_2206_04898.QuasiYamabeGradient

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Main Theorems: Classification of Quasi Yamabe Solitons on 3D Contact Metric Manifolds

Formalizes the main theorems of Venkatesha and Aruna Kumara (`arXiv:2206.04898v2`):

- `half_lieBracket_ξ_φ_eq_hOp`: explicit verification that `h = (1 / 2) 𝓛_ξ φ`.
- `theorem_1_1_yamabeSoliton`, `theorem_1_1_quasiYamabeSoliton`: Theorem 1.1,
  covering both `m = ∞` (`IsYamabeSoliton`) and `m ≠ 0` (`IsQuasiYamabeSoliton`), together with
  `eq_zero_of_isQuasiYamabeSoliton_collinear_ξ` showing that finite-`m` solutions collinear with
  `ξ` must vanish identically.
- `theorem_1_2_quasiYamabeGradientSoliton`, `theorem_1_2_yamabeGradientSoliton`,
  `theorem_1_2_nonGradient_constScalar`, `theorem_1_2_nonGradient_collinear`: Theorem 1.2 in the
  gradient cases (`m ≠ 0` and `m = ∞`) and constant-scalar / collinear
  non-gradient finite-`m` settings.
- `remark_repaired_quasiYamabeGradientSoliton`, `remark_yamabeGradientSoliton`: sharp repaired
  constant-scalar-curvature theorem for the Remark when `m ≠ 0`, and its
  unconditional `m = ∞` counterpart.

## Source correspondence
- `484.tex` (`arXiv:2206.04898v2`):
  - Section 2 (`h = (1 / 2) 𝓛_ξ φ`, `484.tex:80`): `half_lieBracket_ξ_φ_eq_hOp`.
  - Section 1 / 3.1 (Theorem 1.1, `484.tex:61-63, 110-159`): `theorem_1_1_yamabeSoliton`,
    `theorem_1_1_quasiYamabeSoliton`, `eq_zero_of_isQuasiYamabeSoliton_collinear_ξ`.
  - Section 1 / 3.2 (Theorem 1.2, `484.tex:65-67, 187-229`):
    `theorem_1_2_quasiYamabeGradientSoliton`, `theorem_1_2_yamabeGradientSoliton`,
    `theorem_1_2_nonGradient_constScalar`, `theorem_1_2_nonGradient_collinear`.
  - Section 3 (Remark 3.3, `484.tex:231-233`): `remark_repaired_quasiYamabeGradientSoliton`,
    `remark_yamabeGradientSoliton`.

## Formalization Notes
See `README.md#formalization-notes` and `Papers/arxiv_2206_04898/Witnesses.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_04898

open Bundle CovariantDerivative FiberBundle TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold

section MainResults

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On any contact metric manifold, `(1 / 2) (𝓛_ξ φ)(X) = h(X)`, i.e.,
`(1 / 2) • ([ξ, φ X] - φ [ξ, X]) = h(X)`. -/
theorem half_lieBracket_ξ_φ_eq_hOp {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    (1 / 2 : ℝ) •
        (mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x - S.φ x (mlieBracket I S.ξ X x)) =
      hOp S x (X x) := by
  let cov := leviCivitaConnection I M
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have htor : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) →
      mlieBracket I S.ξ W x = cov W x (S.ξ x) - cov S.ξ x (W x) :=
    fun hW ↦ ((cov.torsion_eq_zero_iff.mp
      (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion)
        (hmd S.contMDiff_ξ) (hmd hW)).symm
  have hcov_φ : cov (fun y ↦ S.φ y (X y)) x (S.ξ x) = S.φ x (cov X x (S.ξ x)) := by
    have h0 := covDerivPhi_ξ_eq_zero hc hX x
    rw [S.covDerivPhi_def, sub_eq_zero] at h0
    exact h0
  have hφX : CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := by
    simpa only [← S.φ_def] using S.contMDiff_φ_apply hX
  rw [htor hφX, htor hX, hcov_φ, covDeriv_ξ_eq S x (S.φ x (X x)),
    covDeriv_ξ_eq S x (X x), hOp_φ hc]
  simp only [map_sub, map_neg, S.φ_apply_φ, η_hOp, zero_smul, add_zero]
  module

private theorem mvfderiv_eq_zero_of_eq_smul_η {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) (hdim : Module.finrank ℝ E = 3)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hξ : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I f x u = mvfderiv I f x (S.ξ x) * S.η x u)
    (x : M) : mvfderiv I f x = 0 := by
  let cov := leviCivitaConnection I M
  let α : M → ℝ := fun y ↦ mvfderiv I f y (S.ξ y)
  have hgrad_eq : mgradient I f = α • S.ξ := by
    funext y
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_mgradient, hξ y v, Pi.smul_apply', inner_smul_left, RCLike.conj_to_real,
      S.inner_ξ_left]
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad_sm : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (I := I) (f := f) (n := ∞) (by simpa using hf)
  have hα_eq : α = fun y ↦ inner ℝ (mgradient I f y) (S.ξ y) :=
    funext fun y ↦ (inner_mgradient (S.ξ y)).symm
  have hα_cm : ContMDiff I 𝓘(ℝ) ∞ α := by
    rw [hα_eq]
    exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      hgrad_sm S.contMDiff_ξ
  have hαd : MDiffAt α x := hα_cm.contMDiffAt.mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x := S.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨b, hb2, hφ0, hφ1, _⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hsymm : hessian I f x (b 0) (b 1) = hessian I f x (b 1) (b 0) :=
    hessian_symm x (hf.of_le (by simp)).contMDiffAt (b 0) (b 1)
  have hhess : ∀ u v : TangentSpace I x,
      hessian I f x u v = α x * inner ℝ (cov S.ξ x u) v + mvfderiv I α x u * S.η x v := by
    intro u v
    rw [hessian_def, hgrad_eq, cov.covariantDerivative_smul_section_apply hαd hξd u,
      inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      S.inner_ξ_left]
  rw [hhess (b 0) (b 1), hhess (b 1) (b 0), hη0, hη1, mul_zero, mul_zero, add_zero, add_zero,
    covDeriv_ξ_eq, covDeriv_ξ_eq, hφ0, hφ1, inner_sub_left, inner_neg_left, b.inner_eq_one,
    inner_sub_left, inner_neg_left, inner_neg_left, neg_neg, b.inner_eq_one,
    inner_φ_hOp_symm hc x (b 0) (b 1)] at hsymm
  have hα0 : α x = 0 := by linarith
  ext v
  rw [zero_apply, hξ x v]
  dsimp only [α] at hα0
  rw [hα0, zero_mul]

private theorem const_of_mvfderiv_eq_smul_η [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hξ : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I f x u = mvfderiv I f x (S.ξ x) * S.η x u)
    (x y : M) : f x = f y := by
  have hmd : MDifferentiable I 𝓘(ℝ) f := hf.mdifferentiable (by simp)
  have hzero : ∀ z : M, mfderiv I 𝓘(ℝ) f z = 0 :=
    fun z ↦ TauCeti.mvfderiv_eq_zero_iff.mp (mvfderiv_eq_zero_of_eq_smul_η hc hdim hf hξ z)
  exact hmd.apply_eq_of_mfderiv_eq_zero hzero x y

private theorem collinear_soliton_eqs {S : AlmostContactMetricStructure I M}
    (hc : S.IsContactMetric) (hdim : Module.finrank ℝ E = 3)
    {V : Π x : M, TangentSpace I x} {lam κ : ℝ} (hV : CMDiff ∞ (T% V))
    (hcol : ∀ x : M, ∃ t : ℝ, V x = t • S.ξ x)
    (hsol : ∀ (x : M) (u v : TangentSpace I x),
      (1 / 2 : ℝ) * lieDerivMetric I V x u v =
        ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
          κ * inner ℝ (V x) u * inner ℝ (V x) v) :
    let σ : M → ℝ := fun x ↦ inner ℝ (V x) (S.ξ x)
    (∀ x : M, V x = σ x • S.ξ x) ∧
      ContMDiff I 𝓘(ℝ) ∞ σ ∧
      (∀ x : M, mvfderiv I σ x = 0) ∧
      (∀ (x : M) (u v : TangentSpace I x),
        -σ x * inner ℝ (S.φ x (hOp S x u)) v =
          ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
            κ * σ x ^ 2 * S.η x u * S.η x v) ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = lam ∧ κ * σ x ^ 2 = 0) := by
  intro σ
  let cov := leviCivitaConnection I M
  have hV_eq : ∀ x : M, V x = σ x • S.ξ x := by
    intro x
    obtain ⟨t, ht⟩ := hcol x
    have hσt : σ x = t := by
      simp only [σ, ht, real_inner_smul_left, S.inner_ξ_ξ, mul_one]
    rw [hσt, ht]
  have hσ_cm : ContMDiff I 𝓘(ℝ) ∞ σ :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hV S.contMDiff_ξ
  have hσd : ∀ x : M, MDiffAt σ x := fun x ↦ hσ_cm.contMDiffAt.mdifferentiableAt (by simp)
  have hξd : ∀ x : M, MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ
  have h33 : ∀ (x : M) (u v : TangentSpace I x),
      (1 / 2 : ℝ) * (mvfderiv I σ x u * S.η x v + mvfderiv I σ x v * S.η x u) -
          σ x * inner ℝ (S.φ x (hOp S x u)) v =
        (cov.scalarCurvature x - lam) * inner ℝ u v + κ * σ x ^ 2 * S.η x u * S.η x v := by
    intro x u v
    have hVfun : V = σ • S.ξ := funext hV_eq
    have hcov_apply : ∀ w : TangentSpace I x,
        leviCivitaConnection I M V x w = mvfderiv I σ x w • S.ξ x -
          σ x • (S.φ x w + S.φ x (hOp S x w)) := by
      intro w
      rw [hVfun, (leviCivitaConnection I M).covariantDerivative_smul_section_apply
        (hσd x) (hξd x) w, covDeriv_ξ_eq]
      module
    have hlie := hsol x u v
    have hsym : inner ℝ u (S.φ x (hOp S x v)) = inner ℝ (S.φ x (hOp S x u)) v :=
      (real_inner_comm _ _).trans (inner_φ_hOp_symm hc x v u)
    rw [lieDerivMetric_apply, hcov_apply u, hcov_apply v, hV_eq x] at hlie
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, S.inner_ξ_left, S.inner_ξ_right,
      S.inner_φ_right x u v, hsym] at hlie
    dsimp only [cov] at hlie ⊢
    linarith
  have h34 : ∀ x : M, mvfderiv I σ x (S.ξ x) = (cov.scalarCurvature x - lam) + κ * σ x ^ 2 := by
    intro x
    have h := h33 x (S.ξ x) (S.ξ x)
    rw [S.η_ξ, S.inner_ξ_ξ, hOp_ξ hc, map_zero, inner_zero_left] at h
    dsimp only [cov] at h ⊢
    linarith
  have h35 : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I σ x u = mvfderiv I σ x (S.ξ x) * S.η x u := by
    intro x u
    have h := h33 x u (S.ξ x)
    rw [S.η_ξ, S.inner_ξ_right, S.inner_ξ_right, S.η_φ] at h
    have hmul : (cov.scalarCurvature x - lam) * S.η x u + κ * σ x ^ 2 * S.η x u * 1 =
        mvfderiv I σ x (S.ξ x) * S.η x u := by
      rw [h34 x]
      ring
    rw [hmul] at h
    linarith
  have hm0 : ∀ x : M, mvfderiv I σ x = 0 := mvfderiv_eq_zero_of_eq_smul_η hc hdim hσ_cm h35
  have hred : ∀ (x : M) (u v : TangentSpace I x),
      -σ x * inner ℝ (S.φ x (hOp S x u)) v =
        (cov.scalarCurvature x - lam) * inner ℝ u v + κ * σ x ^ 2 * S.η x u * S.η x v := by
    intro x u v
    have h := h33 x u v
    rw [hm0 x, zero_apply, zero_apply] at h
    dsimp only [cov] at h ⊢
    linarith
  have hr_eq : ∀ x : M, cov.scalarCurvature x = lam ∧ κ * σ x ^ 2 = 0 := by
    intro x
    have hξ0 : cov.scalarCurvature x - lam + κ * σ x ^ 2 = 0 := by
      have h := h34 x
      rw [hm0 x, zero_apply] at h
      dsimp only [cov] at h ⊢
      linarith
    obtain ⟨b, hb2, _, _, _⟩ := S.exists_phiOrthonormalBasis hdim x
    have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
    have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
    have hη2 : S.η x (b 2) = 1 := by rw [hb2, S.η_ξ]
    have htr_lhs : ∑ i : Fin 3, -σ x * inner ℝ (S.φ x (hOp S x (b i))) (b i) = 0 := by
      have hterm : ∀ i : Fin 3,
          -σ x * inner ℝ (S.φ x (hOp S x (b i))) (b i) =
            -σ x * inner ℝ (b i) (((S.φ x).comp (hOp S x)) (b i)) := fun i ↦ by
        rw [real_inner_comm, LinearMap.comp_apply]
      simp_rw [hterm, ← Finset.mul_sum, ← LinearMap.trace_eq_sum_inner _ b,
        trace_φ_comp_hOp hc x, mul_zero]
    have htr_rhs : ∑ i : Fin 3,
        ((cov.scalarCurvature x - lam) * inner ℝ (b i) (b i) +
          κ * σ x ^ 2 * S.η x (b i) * S.η x (b i)) =
        3 * (cov.scalarCurvature x - lam) + κ * σ x ^ 2 := by
      rw [Fin.sum_univ_three, hη0, hη1, hη2, b.inner_eq_one, b.inner_eq_one, b.inner_eq_one]
      ring
    have hsum : ∑ i : Fin 3, -σ x * inner ℝ (S.φ x (hOp S x (b i))) (b i) =
        ∑ i : Fin 3, ((cov.scalarCurvature x - lam) * inner ℝ (b i) (b i) +
          κ * σ x ^ 2 * S.η x (b i) * S.η x (b i)) :=
      Finset.sum_congr rfl fun i _ ↦ hred x (b i) (b i)
    rw [htr_lhs, htr_rhs] at hsum
    constructor <;> linarith
  exact ⟨hV_eq, hσ_cm, hm0, hred, hr_eq⟩

/-- **Collinear quasi Yamabe solitons (`m ≠ 0`) vanish**: on any `3`-dimensional contact metric
manifold, if `V` is a quasi Yamabe soliton (`m ≠ 0`) pointwise collinear with `ξ`, then `V = 0`
everywhere. (Consequently, non-zero solutions in Theorem 1.1 occur only in the `m = ∞` Yamabe
soliton case.) -/
theorem eq_zero_of_isQuasiYamabeSoliton_collinear_ξ
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) {V : Π x : M, TangentSpace I x} {lam m : ℝ}
    (hqys : IsQuasiYamabeSoliton I V lam m) (hcol : ∀ x : M, ∃ t : ℝ, V x = t • S.ξ x)
    (x : M) : V x = 0 := by
  obtain ⟨hm, hV, hsol⟩ := (isQuasiYamabeSoliton_def I V lam m).1 hqys
  obtain ⟨hV_eq, _, _, _, hr_eq⟩ := collinear_soliton_eqs hc hdim hV hcol hsol
  have h0 : m⁻¹ * inner ℝ (V x) (S.ξ x) ^ 2 = 0 := (hr_eq x).2
  have hσ0 : inner ℝ (V x) (S.ξ x) = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero hm))
  have hVx := hV_eq x
  dsimp only at hVx
  rw [hVx, hσ0, zero_smul]

private theorem theorem_1_1_core [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    {V : Π x : M, TangentSpace I x} {lam κ : ℝ} (hV : CMDiff ∞ (T% V)) (hVne : V ≠ 0)
    (hcol : ∀ x : M, ∃ t : ℝ, V x = t • S.ξ x)
    (hsol : ∀ (x : M) (u v : TangentSpace I x),
      (1 / 2 : ℝ) * lieDerivMetric I V x u v =
        ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
          κ * inner ℝ (V x) u * inner ℝ (V x) v) :
    (∃ c : ℝ, c ≠ 0 ∧ ∀ x : M, V x = c • S.ξ x) ∧
      (∃ r₀ : ℝ, ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = r₀) ∧
      S.IsSasakian ∧ IsKillingField I V := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨hV_eq, hσ_cm, hm0, hred, hr_eq⟩ := collinear_soliton_eqs hc hdim hV hcol hsol
  let σ : M → ℝ := fun x ↦ inner ℝ (V x) (S.ξ x)
  have hx0 : ∃ x₀ : M, V x₀ ≠ 0 := Function.ne_iff.mp hVne
  obtain ⟨x₀, hx₀_ne⟩ := hx0
  let c : ℝ := σ x₀
  have hσ_const : ∀ x : M, σ x = c := fun x ↦ by
    have hmd : MDifferentiable I 𝓘(ℝ) σ := hσ_cm.mdifferentiable (by simp)
    have hzero : ∀ z : M, mfderiv I 𝓘(ℝ) σ z = 0 :=
      fun z ↦ TauCeti.mvfderiv_eq_zero_iff.mp (hm0 z)
    exact hmd.apply_eq_of_mfderiv_eq_zero hzero x x₀
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hx₀_ne
    rw [hV_eq x₀]
    change c • S.ξ x₀ = 0
    rw [hc0, zero_smul]
  have hVc : ∀ x : M, V x = c • S.ξ x := fun x ↦ by
    have hVx := hV_eq x
    dsimp only at hVx
    have hσx : inner ℝ (V x) (S.ξ x) = c := hσ_const x
    rw [hVx, hσx]
  have hdiv_zero : ∀ (x : M) (u : TangentSpace I x), divPhiHOp S x u = 0 := by
    intro x u
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨b, hb2, _, _, _⟩ := S.exists_phiOrthonormalBasis hdim x
    have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
    have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
    have hη2 : S.η x (b 2) = 1 := by rw [hb2, S.η_ξ]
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
    have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
      fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
    have hφhU : CMDiff ∞ (T% fun y ↦ S.φ y (hOp S y (U y))) :=
      S.contMDiff_φ_apply (contMDiff_hOp_apply S hU)
    have hcov_sum : ∀ i : Fin 3,
        -c * inner ℝ (covDerivPhiHOp S x (b i) (U x)) (b i) =
          (κ * c ^ 2) *
            (inner ℝ (cov S.ξ x (b i)) (U x) * S.η x (b i) +
              S.η x (U x) * inner ℝ (cov S.ξ x (b i)) (b i)) := by
      intro i
      have hfun : (fun y ↦ -c * inner ℝ (S.φ y (hOp S y (U y))) (B i y)) =
          fun y ↦ (κ * c ^ 2) * (S.η y (U y) * S.η y (B i y)) := by
        funext y
        have h := hred y (U y) (B i y)
        have hσy : inner ℝ (V y) (S.ξ y) = c := hσ_const y
        dsimp only at h
        rw [hσy, (hr_eq y).1, sub_self, zero_mul, zero_add] at h
        rw [h]
        ring
      have hderiv := congrArg (fun f : M → ℝ ↦ mvfderiv I f x (b i)) hfun
      have hL_md : MDiffAt (fun y ↦ inner ℝ (S.φ y (hOp S y (U y))) (B i y)) x :=
        (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          hφhU (hB i) : ContMDiff I 𝓘(ℝ) ∞ _).contMDiffAt.mdifferentiableAt (by simp)
      have hηU_md : MDiffAt (fun y ↦ S.η y (U y)) x := S.mdifferentiableAt_η_apply hU x
      have hηB_md : MDiffAt (fun y ↦ S.η y (B i y)) x := S.mdifferentiableAt_η_apply (hB i) x
      have hL : mvfderiv I (fun y ↦ -c * inner ℝ (S.φ y (hOp S y (U y))) (B i y)) x (b i) =
          -c * (inner ℝ (cov (fun y ↦ S.φ y (hOp S y (U y))) x (b i)) (b i) +
            inner ℝ (S.φ x (hOp S x (U x))) (cov (B i) x (b i))) := by
        change mvfderiv I ((-c : ℝ) • fun y ↦ inner ℝ (S.φ y (hOp S y (U y))) (B i y)) x (b i) = _
        rw [TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
        have hm := hmc.mvfderiv_inner_eq (FiberBundle.extend E (b i))
          (hmd hφhU) (hmd (hB i))
        simp only [FiberBundle.extend_apply_self, hBx i] at hm
        rw [hm]
      have hR : mvfderiv I (fun y ↦ (κ * c ^ 2) * (S.η y (U y) * S.η y (B i y))) x (b i) =
          (κ * c ^ 2) *
            ((inner ℝ (cov S.ξ x (b i)) (U x) + S.η x (cov U x (b i))) * S.η x (b i) +
              S.η x (U x) * (inner ℝ (cov S.ξ x (b i)) (b i) + S.η x (cov (B i) x (b i)))) := by
        change mvfderiv I
          ((κ * c ^ 2 : ℝ) • ((fun y ↦ S.η y (U y)) * (fun y ↦ S.η y (B i y)))) x (b i) = _
        rw [TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
          mvfderiv_mul hηU_md hηB_md, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        have hdU := S.covDerivEta_eq_inner_covDeriv_ξ (B i) hU x
        have hdB := S.covDerivEta_eq_inner_covDeriv_ξ (B i) (hB i) x
        rw [S.covDerivEta_def, hBx i] at hdU hdB
        have h1 : mvfderiv I (fun y ↦ S.η y (U y)) x (b i) =
            inner ℝ (cov S.ξ x (b i)) (U x) + S.η x (cov U x (b i)) := by linarith
        have h2 : mvfderiv I (fun y ↦ S.η y (B i y)) x (b i) =
            inner ℝ (cov S.ξ x (b i)) (b i) + S.η x (cov (B i) x (b i)) := by linarith
        rw [h1, h2, hBx i]
        ring
      have hpt1 := hred x (cov U x (b i)) (b i)
      have hpt2 := hred x (U x) (cov (B i) x (b i))
      have hσx : inner ℝ (V x) (S.ξ x) = c := hσ_const x
      dsimp only at hpt1 hpt2
      simp only [hσx, (hr_eq x).1, sub_self, zero_mul, zero_add] at hpt1 hpt2
      rw [hL, hR] at hderiv
      dsimp only [cov] at hderiv hpt1 hpt2 ⊢
      calc
        -c * inner ℝ (covDerivPhiHOp S x (b i) (U x)) (b i)
            = -c * (inner ℝ (leviCivitaConnection I M (fun y ↦ S.φ y (hOp S y (U y))) x (b i))
                (b i) +
                inner ℝ (S.φ x (hOp S x (U x))) (leviCivitaConnection I M (B i) x (b i))) -
              (-c * inner ℝ (S.φ x (hOp S x (leviCivitaConnection I M U x (b i)))) (b i)) -
              (-c * inner ℝ (S.φ x (hOp S x (U x))) (leviCivitaConnection I M (B i) x (b i))) := by
                rw [covDerivPhiHOp_apply S x (b i) hU, inner_sub_left]; ring
        _ = (κ * c ^ 2) *
              ((inner ℝ (leviCivitaConnection I M S.ξ x (b i)) (U x) +
                  S.η x (leviCivitaConnection I M U x (b i))) * S.η x (b i) +
                S.η x (U x) * (inner ℝ (leviCivitaConnection I M S.ξ x (b i)) (b i) +
                  S.η x (leviCivitaConnection I M (B i) x (b i)))) -
              (κ * c ^ 2 * S.η x (leviCivitaConnection I M U x (b i)) * S.η x (b i)) -
              (κ * c ^ 2 * S.η x (U x) * S.η x (leviCivitaConnection I M (B i) x (b i))) := by
                rw [hderiv, hpt1, hpt2]
        _ = (κ * c ^ 2) *
              (inner ℝ (leviCivitaConnection I M S.ξ x (b i)) (U x) * S.η x (b i) +
                S.η x (U x) * inner ℝ (leviCivitaConnection I M S.ξ x (b i)) (b i)) := by
              ring
    have hsum_all := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = Finset.univ)
      fun i _ ↦ hcov_sum i
    simp_rw [← Finset.mul_sum] at hsum_all
    rw [← divPhiHOp_eq_sum S x b (U x)] at hsum_all
    have hsum1 : ∑ i : Fin 3, inner ℝ (cov S.ξ x (b i)) (U x) * S.η x (b i) = 0 := by
      rw [Fin.sum_univ_three, hη0, hη1, hη2, mul_zero, mul_zero, mul_one, zero_add, zero_add, hb2,
        covDeriv_ξ_ξ_eq_zero hc x, inner_zero_left]
    have hsum2 : ∑ i : Fin 3, inner ℝ (cov S.ξ x (b i)) (b i) = 0 := by
      have hterm : ∀ i : Fin 3,
          inner ℝ (cov S.ξ x (b i)) (b i) =
            -inner ℝ (b i) (((S.φ x).comp (hOp S x)) (b i)) := fun i ↦ by
        rw [covDeriv_ξ_eq, inner_sub_left, inner_neg_left, S.inner_φ_self, neg_zero, zero_sub,
          real_inner_comm, LinearMap.comp_apply]
      simp_rw [hterm, Finset.sum_neg_distrib, ← LinearMap.trace_eq_sum_inner _ b,
        trace_φ_comp_hOp hc x, neg_zero]
    rw [Finset.sum_add_distrib, hsum1, ← Finset.mul_sum, hsum2, mul_zero, add_zero, mul_zero]
      at hsum_all
    exact (mul_eq_zero.mp hsum_all).resolve_left (neg_ne_zero.mpr hc_ne)
  have htr_eq : ∀ x : M, LinearMap.trace ℝ (TangentSpace I x) (lOp S x) =
      (Module.finrank ℝ (TangentSpace I x) : ℝ) - 1 := by
    intro x
    have h0 := hdiv_zero x (S.ξ x)
    rw [divPhiHOp_eq_of_finrank_eq_three hc hdim x (S.ξ x), S.η_ξ, mul_one,
      ricciOperator_ξ_eq_trace_lOp_smul hq x, inner_smul_left, RCLike.conj_to_real,
      S.inner_ξ_ξ, mul_one] at h0
    have hfin : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 3 := by
      rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]
      norm_num
    linarith
  have hk : S.IsKContact := (isKContact_iff_trace_lOp_eq hc).mpr htr_eq
  have hsas : S.IsSasakian := isSasakian_of_isKContact_of_finrank_eq_three hdim hk
  have hKill : IsKillingField I V := by
    have hVfun : V = c • S.ξ := funext hVc
    rw [hVfun]
    exact hk.2.const_smul c
  exact ⟨⟨c, hc_ne, hVc⟩, ⟨lam, fun x ↦ (hr_eq x).1⟩, hsas, hKill⟩

/-- **Theorem 1.1 (`m = ∞` Yamabe soliton case)**: if a connected `3`-dimensional contact metric
manifold with `Q φ = φ Q` admits a Yamabe soliton with non-zero soliton vector field `V`
pointwise collinear with `ξ`, then `V` is a non-zero constant multiple of `ξ`, the scalar curvature
is constant, the manifold is Sasakian, and `V` is Killing. -/
theorem theorem_1_1_yamabeSoliton [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} (hsol : IsYamabeSoliton I V lam)
    (hVne : V ≠ 0) (hcol : ∀ x : M, ∃ t : ℝ, V x = t • S.ξ x) :
    (∃ c : ℝ, c ≠ 0 ∧ ∀ x : M, V x = c • S.ξ x) ∧
      (∃ r₀ : ℝ, ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = r₀) ∧
      S.IsSasakian ∧ IsKillingField I V := by
  obtain ⟨hV, hseq⟩ := (isYamabeSoliton_def I V lam).1 hsol
  exact theorem_1_1_core (lam := lam) (κ := 0) hc hdim hq hV hVne hcol
    (fun x u v ↦ by simpa only [zero_mul, add_zero] using hseq x u v)

/-- **Theorem 1.1 (`m ≠ 0` quasi Yamabe soliton case)**: statement matching Theorem 1.1 for
`IsQuasiYamabeSoliton`. Note that by
`eq_zero_of_isQuasiYamabeSoliton_collinear_ξ`, finite-`m` solitons collinear with `ξ` satisfy
`V = 0`, so the hypotheses of the finite-`m` case are mutually inconsistent. -/
theorem theorem_1_1_quasiYamabeSoliton [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    {V : Π x : M, TangentSpace I x} {lam m : ℝ} (hsol : IsQuasiYamabeSoliton I V lam m)
    (hVne : V ≠ 0) (hcol : ∀ x : M, ∃ t : ℝ, V x = t • S.ξ x) :
    (∃ c : ℝ, c ≠ 0 ∧ ∀ x : M, V x = c • S.ξ x) ∧
      (∃ r₀ : ℝ, ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = r₀) ∧
      S.IsSasakian ∧ IsKillingField I V := by
  obtain ⟨_, hV, hseq⟩ := (isQuasiYamabeSoliton_def I V lam m).1 hsol
  exact theorem_1_1_core hc hdim hq hV hVne hcol hseq

private theorem inner_curvatureTensor_mgradient_ξ_of_ricciCommutesPhi
    {S : AlmostContactMetricStructure I M} (hdim : Module.finrank ℝ E = 3)
    (hq : RicciCommutesPhi S) (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x)) (S.ξ x) =
      (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x) (lOp S x) *
        (mvfderiv I f x v * S.η x u - mvfderiv I f x u * S.η x v) := by
  rw [curvatureTensor_eq_of_ricciCommutesPhi hdim hq x u v (mgradient I f x), S.inner_ξ_right]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, S.η_ξ, inner_mgradient_right]
  ring

private theorem flat_or_const_of_curvatureTensor_mgradient_eq_zero [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hR : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) = 0) :
    (∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) ∨ (∀ x y : M, f x = f y) := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    by_cases hl₀ : LinearMap.trace ℝ (TangentSpace I x₀) (lOp S x₀) = 0
    · exact Or.inl fun x ↦ curvatureTensor_eq_zero_of_trace_lOp_eq_zero_at hc hdim hq hl₀ x
    · refine Or.inr (const_of_mvfderiv_eq_smul_η hc hdim hf fun x u ↦ ?_)
      have hlx : LinearMap.trace ℝ (TangentSpace I x) (lOp S x) ≠ 0 := by
        rwa [trace_lOp_const_of_ricciCommutesPhi hc hdim hq x x₀]
      have h0 : inner ℝ ((leviCivitaConnection I M).curvatureTensor x u (S.ξ x)
          (mgradient I f x)) (S.ξ x) = 0 := by
        rw [hR x u (S.ξ x), inner_zero_left]
      rw [inner_curvatureTensor_mgradient_ξ_of_ricciCommutesPhi hdim hq f x u (S.ξ x),
        S.η_ξ, mul_one] at h0
      have hdiff : mvfderiv I f x (S.ξ x) * S.η x u - mvfderiv I f x u = 0 :=
        (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hlx)
      linarith
  · exact Or.inl fun x ↦ absurd ⟨x⟩ hM

/-- **Theorem 1.2 (quasi Yamabe gradient soliton, `m ≠ 0`)**: if a compact boundaryless connected
`3`-dimensional contact metric manifold with `Q φ = φ Q` admits a quasi Yamabe gradient soliton,
then either `M` is flat (`R = 0`) or the soliton is trivial (`f` is constant). -/
theorem theorem_1_2_quasiYamabeGradientSoliton
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    {f : M → ℝ} {lam m : ℝ} (hsol : IsQuasiYamabeGradientSoliton I f lam m) :
    (∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) ∨ (∀ x y : M, f x = f y) := by
  have hr_eq : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = lam :=
    scalarCurvature_eq_of_isQuasiYamabeGradientSoliton_of_compactSpace (by omega) hsol
  have hr_deriv : ∀ (x : M) (w : TangentSpace I x),
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x w = 0 := by
    intro x w
    have hfun : (leviCivitaConnection I M).scalarCurvature = fun _ : M ↦ lam := funext hr_eq
    rw [hfun, mvfderiv_const, zero_apply]
  refine flat_or_const_of_curvatureTensor_mgradient_eq_zero hc hdim hq
    ((isQuasiYamabeGradientSoliton_def I f lam m).mp hsol).2.1 fun x u v ↦ ?_
  rw [curvatureTensor_mgradient_of_isQuasiYamabeGradientSoliton hsol x u v,
    hr_deriv x u, hr_deriv x v, hr_eq x, sub_self, zero_div, zero_smul, zero_smul, zero_smul,
    sub_self, add_zero]

/-- **Theorem 1.2 (Yamabe gradient soliton, `m = ∞`)**: if a compact boundaryless connected
`3`-dimensional contact metric manifold with `Q φ = φ Q` admits a Yamabe gradient soliton, then
either `M` is flat (`R = 0`) or the soliton is trivial (`f` is constant). -/
theorem theorem_1_2_yamabeGradientSoliton
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    {f : M → ℝ} {lam : ℝ} (hsol : IsYamabeGradientSoliton I f lam) :
    (∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) ∨ (∀ x y : M, f x = f y) := by
  have hr_eq : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = lam :=
    scalarCurvature_eq_of_isYamabeGradientSoliton_of_compactSpace (by omega) hsol
  have hr_deriv : ∀ (x : M) (w : TangentSpace I x),
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x w = 0 := by
    intro x w
    have hfun : (leviCivitaConnection I M).scalarCurvature = fun _ : M ↦ lam := funext hr_eq
    rw [hfun, mvfderiv_const, zero_apply]
  refine flat_or_const_of_curvatureTensor_mgradient_eq_zero hc hdim hq
    ((isYamabeGradientSoliton_def I f lam).mp hsol).1 fun x u v ↦ ?_
  rw [curvatureTensor_mgradient_of_isYamabeGradientSoliton hsol x u v,
    hr_deriv x u, hr_deriv x v, zero_smul, zero_smul, sub_self]

/-- **Theorem 1.2 (constant-scalar non-gradient `m ≠ 0` form)**: on a compact boundaryless
`3`-dimensional manifold with constant scalar curvature, any quasi Yamabe soliton (`m ≠ 0`) has
vanishing soliton vector field `V = 0`. -/
theorem theorem_1_2_nonGradient_constScalar
    [I.Boundaryless] [CompactSpace M] (hdim : Module.finrank ℝ E = 3)
    {V : Π x : M, TangentSpace I x} {lam m : ℝ} (hsol : IsQuasiYamabeSoliton I V lam m)
    (hr : ∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y)
    (x : M) : V x = 0 :=
  eq_zero_of_isQuasiYamabeSoliton_of_compactSpace_of_const_scalarCurvature (by omega) hsol hr x

/-- **Theorem 1.2 (collinear non-gradient `m ≠ 0` form)**: on any `3`-dimensional contact metric
manifold, any quasi Yamabe soliton (`m ≠ 0`) pointwise collinear with `ξ` has vanishing soliton
vector field `V = 0`. -/
theorem theorem_1_2_nonGradient_collinear
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) {V : Π x : M, TangentSpace I x} {lam m : ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam m) (hcol : ∀ x : M, ∃ t : ℝ, V x = t • S.ξ x)
    (x : M) : V x = 0 :=
  eq_zero_of_isQuasiYamabeSoliton_collinear_ξ hc hdim hsol hcol x

/-- **Repaired Remark (`484.tex:231-233`, Remark 3.3, `m ≠ 0`)**: replacing compactness by
constant scalar curvature on a connected `3`-dimensional contact metric manifold with `Q φ = φ Q`,
a quasi Yamabe gradient soliton (`m ≠ 0`) forces `M` to be flat or `f` to be constant provided at
some (equivalently every) point `tr l = 0 ∨ tr l ≠ 2 (r - λ) / m ∨ r ≠ 3 tr l`. (See
`Witnesses.lean` for the counterexample on an open hemisphere of `S³` showing the Remark fails
without this condition.) -/
theorem remark_repaired_quasiYamabeGradientSoliton [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    {f : M → ℝ} {lam m : ℝ} (hsol : IsQuasiYamabeGradientSoliton I f lam m)
    (hr : ∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y)
    (hsharp : ∀ x : M,
      LinearMap.trace ℝ (TangentSpace I x) (lOp S x) = 0 ∨
      LinearMap.trace ℝ (TangentSpace I x) (lOp S x) ≠
        2 * ((leviCivitaConnection I M).scalarCurvature x - lam) / m ∨
      (leviCivitaConnection I M).scalarCurvature x ≠
        3 * LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) :
    (∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) ∨ (∀ x y : M, f x = f y) := by
  have hf_cm : ContMDiff I 𝓘(ℝ) ∞ f := ((isQuasiYamabeGradientSoliton_def I f lam m).mp hsol).2.1
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hr_deriv : ∀ (x : M) (w : TangentSpace I x),
        mvfderiv I (leviCivitaConnection I M).scalarCurvature x w = 0 := by
      intro x w
      have hfun : (leviCivitaConnection I M).scalarCurvature =
          fun _ : M ↦ (leviCivitaConnection I M).scalarCurvature x₀ := funext fun y ↦ hr y x₀
      rw [hfun, mvfderiv_const, zero_apply]
    rcases hsharp x₀ with hl0 | hne1 | hne2
    · exact Or.inl fun x ↦ curvatureTensor_eq_zero_of_trace_lOp_eq_zero_at hc hdim hq hl0 x
    · refine Or.inr (const_of_mvfderiv_eq_smul_η hc hdim hf_cm fun x u ↦ ?_)
      have h1 : inner ℝ ((leviCivitaConnection I M).curvatureTensor x u (S.ξ x)
          (mgradient I f x)) (S.ξ x) =
          (((leviCivitaConnection I M).scalarCurvature x - lam) / m) *
            (mvfderiv I f x (S.ξ x) * S.η x u - mvfderiv I f x u) := by
        simp only [curvatureTensor_mgradient_of_isQuasiYamabeGradientSoliton hsol x u (S.ξ x),
          hr_deriv x u, hr_deriv x (S.ξ x), zero_smul, sub_self, zero_add,
          S.inner_ξ_right, map_smul, map_sub, smul_eq_mul, S.η_ξ, mul_one]
      have h2 := inner_curvatureTensor_mgradient_ξ_of_ricciCommutesPhi hdim hq f x u (S.ξ x)
      rw [S.η_ξ, mul_one] at h2
      have hcoeff : ((leviCivitaConnection I M).scalarCurvature x - lam) / m -
          (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x) (lOp S x) ≠ 0 := by
        rw [hr x x₀, trace_lOp_const_of_ricciCommutesPhi hc hdim hq x x₀]
        intro heq
        apply hne1
        have hmul : 2 * (((leviCivitaConnection I M).scalarCurvature x₀ - lam) / m) =
            2 * ((leviCivitaConnection I M).scalarCurvature x₀ - lam) / m :=
          mul_div_assoc' 2 _ m
        linarith
      have hprod : (((leviCivitaConnection I M).scalarCurvature x - lam) / m -
          (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) *
          (mvfderiv I f x (S.ξ x) * S.η x u - mvfderiv I f x u) = 0 := by
        linarith [h1, h2]
      linarith [(mul_eq_zero.mp hprod).resolve_left hcoeff]
    · by_cases htr : LinearMap.trace ℝ (TangentSpace I x₀) (lOp S x₀) =
          2 * ((leviCivitaConnection I M).scalarCurvature x₀ - lam) / m
      · refine Or.inr (const_of_mvfderiv_eq_smul_η hc hdim hf_cm fun x u ↦ ?_)
        obtain ⟨b, hb2, _, _, _⟩ := S.exists_phiOrthonormalBasis hdim x
        have hη0 : S.η x (b 0) = 0 := by
          rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
        have hη1 : S.η x (b 1) = 0 := by
          rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
        have hR38 := curvatureTensor_mgradient_of_isQuasiYamabeGradientSoliton hsol x (b 0) (b 1)
        have hR25 := curvatureTensor_eq_of_ricciCommutesPhi hdim hq x (b 0) (b 1) (mgradient I f x)
        rw [hr_deriv x (b 0), hr_deriv x (b 1), zero_smul, zero_smul, sub_self, zero_add] at hR38
        rw [hη0, hη1, inner_mgradient_right, inner_mgradient_right] at hR25
        simp only [mul_zero, zero_mul, zero_smul, sub_self, smul_zero, add_zero] at hR25
        have heq_vec : (((leviCivitaConnection I M).scalarCurvature x - lam) / m -
            ((leviCivitaConnection I M).scalarCurvature x / 2 -
              LinearMap.trace ℝ (TangentSpace I x) (lOp S x))) •
            (mvfderiv I f x (b 1) • b 0 - mvfderiv I f x (b 0) • b 1) = 0 := by
          rw [sub_smul, ← hR38, ← hR25, sub_self]
        have hcoeff_ne : ((leviCivitaConnection I M).scalarCurvature x - lam) / m -
            ((leviCivitaConnection I M).scalarCurvature x / 2 -
              LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) ≠ 0 := by
          rw [hr x x₀, trace_lOp_const_of_ricciCommutesPhi hc hdim hq x x₀]
          intro heq
          apply hne2
          have hmul : 2 * (((leviCivitaConnection I M).scalarCurvature x₀ - lam) / m) =
              2 * ((leviCivitaConnection I M).scalarCurvature x₀ - lam) / m :=
            mul_div_assoc' 2 _ m
          linarith
        have hvec0 : mvfderiv I f x (b 1) • b 0 - mvfderiv I f x (b 0) • b 1 = 0 :=
          (smul_eq_zero.mp heq_vec).resolve_left hcoeff_ne
        have hdf0 : mvfderiv I f x (b 0) = 0 := by
          have hd := congrArg (fun w ↦ inner ℝ w (b 1)) hvec0
          rw [inner_zero_left, inner_sub_left, inner_smul_left, inner_smul_left,
            RCLike.conj_to_real, RCLike.conj_to_real,
            b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), b.inner_eq_one] at hd
          linarith
        have hdf1 : mvfderiv I f x (b 1) = 0 := by
          have hd := congrArg (fun w ↦ inner ℝ w (b 0)) hvec0
          rw [inner_zero_left, inner_sub_left, inner_smul_left, inner_smul_left,
            RCLike.conj_to_real, RCLike.conj_to_real,
            b.inner_eq_one, b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)] at hd
          linarith
        have hu : u = ∑ i : Fin 3, inner ℝ (b i) u • b i := (b.sum_repr' u).symm
        conv_lhs => rw [hu, map_sum, Fin.sum_univ_three]
        simp only [map_smul, smul_eq_mul, hdf0, hdf1, hb2, mul_zero, zero_add, S.inner_ξ_left,
          mul_comm (S.η x u)]
      · refine Or.inr (const_of_mvfderiv_eq_smul_η hc hdim hf_cm fun x u ↦ ?_)
        have h1 : inner ℝ ((leviCivitaConnection I M).curvatureTensor x u (S.ξ x)
            (mgradient I f x)) (S.ξ x) =
            (((leviCivitaConnection I M).scalarCurvature x - lam) / m) *
              (mvfderiv I f x (S.ξ x) * S.η x u - mvfderiv I f x u) := by
          simp only [curvatureTensor_mgradient_of_isQuasiYamabeGradientSoliton hsol x u (S.ξ x),
            hr_deriv x u, hr_deriv x (S.ξ x), zero_smul, sub_self, zero_add,
            S.inner_ξ_right, map_smul, map_sub, smul_eq_mul, S.η_ξ, mul_one]
        have h2 := inner_curvatureTensor_mgradient_ξ_of_ricciCommutesPhi hdim hq f x u (S.ξ x)
        rw [S.η_ξ, mul_one] at h2
        have hcoeff : ((leviCivitaConnection I M).scalarCurvature x - lam) / m -
            (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x) (lOp S x) ≠ 0 := by
          rw [hr x x₀, trace_lOp_const_of_ricciCommutesPhi hc hdim hq x x₀]
          intro heq
          apply htr
          have hmul : 2 * (((leviCivitaConnection I M).scalarCurvature x₀ - lam) / m) =
              2 * ((leviCivitaConnection I M).scalarCurvature x₀ - lam) / m :=
            mul_div_assoc' 2 _ m
          linarith
        have hprod : (((leviCivitaConnection I M).scalarCurvature x - lam) / m -
            (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x) (lOp S x)) *
            (mvfderiv I f x (S.ξ x) * S.η x u - mvfderiv I f x u) = 0 := by
          linarith [h1, h2]
        linarith [(mul_eq_zero.mp hprod).resolve_left hcoeff]
  · exact Or.inl fun x ↦ absurd ⟨x⟩ hM

/-- **Remark 3.3 (`484.tex:231-233`, `m = ∞` Yamabe gradient case)**: for a Yamabe gradient soliton
(`m = ∞`) on a connected `3`-dimensional contact metric manifold with `Q φ = φ Q` and constant
scalar curvature, `M` is flat (`R = 0`) or `f` is constant unconditionally. -/
theorem remark_yamabeGradientSoliton [PreconnectedSpace M]
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric)
    (hdim : Module.finrank ℝ E = 3) (hq : RicciCommutesPhi S)
    {f : M → ℝ} {lam : ℝ} (hsol : IsYamabeGradientSoliton I f lam)
    (hr : ∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y) :
    (∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) ∨ (∀ x y : M, f x = f y) := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hr_deriv : ∀ (x : M) (w : TangentSpace I x),
        mvfderiv I (leviCivitaConnection I M).scalarCurvature x w = 0 := by
      intro x w
      have hfun : (leviCivitaConnection I M).scalarCurvature =
          fun _ : M ↦ (leviCivitaConnection I M).scalarCurvature x₀ := funext fun y ↦ hr y x₀
      rw [hfun, mvfderiv_const, zero_apply]
    refine flat_or_const_of_curvatureTensor_mgradient_eq_zero hc hdim hq
      ((isYamabeGradientSoliton_def I f lam).mp hsol).1 fun x u v ↦ ?_
    rw [curvatureTensor_mgradient_of_isYamabeGradientSoliton hsol x u v,
      hr_deriv x u, hr_deriv x v, zero_smul, zero_smul, sub_self]
  · exact Or.inl fun x ↦ absurd ⟨x⟩ hM

end MainResults

end Papers.arxiv_2206_04898
