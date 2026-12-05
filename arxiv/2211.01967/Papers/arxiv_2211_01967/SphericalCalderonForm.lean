module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalBernstein
public import PaperLib.Analysis.MvPolynomial.SphericalLayerPotential
public import PaperLib.NumericalAnalysis.BoundaryElement.CalderonForm
public import Papers.arxiv_2211_01967.StabilizedLaplaceBeltrami
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Concrete Spherical Calderón Operators and Stabilized Hypersingular Form on $S^2_R$

Section 4 (`\label{sec:POC}`, Eqs. 573, 582, 616, 659–673) of `arXiv:2211.01967v1` (standard Lean
axioms): `SphericalTraceSeq`, `sphereMeanCLM`, Calderón operators (Eq. 573), $L^2(S^2_R)$ identity
(Eq. 582) & compact remainder (Eq. 616), `BoundaryElement.CalderonForm` bridge, and
$\hat{\mathcal{N}}_{ii}$ (Eqs. 659–673) with degree-$0$/$1$ witness. Formalization notes: None.
-/
public section
noncomputable section
namespace Papers.arxiv_2211_01967

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Spherical Harmonic Trace Sequence Space and Zero-Mean Functional -/

section TraceSequenceSpace
/-- Pure-degree orthonormal spherical harmonic index on $S^2 \subset \mathbb{R}^3$. -/
abbrev SphericalHarmonicIdx : Type :=
  Σ d : ℕ, Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d))

/-- Sobolev-weighted $\ell^2$ modal trace sequence space on $S^2$. -/
abbrev SphericalTraceSeq : Type := lp (fun _ : SphericalHarmonicIdx ↦ ℝ) 2

/-- Dimension $2d + 1$ of the degree-$d$ spherical harmonic subspace in $L^2(S^2)$. -/
theorem finrank_sphericalHarmonicToSphereLpSubmodule_fin_three (d : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d) =
      2 * d + 1 := by
  have hlin : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d ≃ₗ[ℝ]
      MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d := by
    rw [MvPolynomial.sphericalHarmonicToSphereLpSubmodule_def]
    exact Submodule.equivMapOfInjective
      (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ℝ).toLinearMap
      (ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ) _) _
  rw [← hlin.finrank_eq, MvPolynomial.finrank_sphericalHarmonicSubmodule (σ := Fin 3) d,
    MvPolynomial.finrank_harmonicSubmodule_fin_three d]

/-- Canonical degree-$0$ index in `SphericalHarmonicIdx`. -/
def zeroModeIdx : SphericalHarmonicIdx :=
  ⟨0, ⟨0, by rw [finrank_sphericalHarmonicToSphereLpSubmodule_fin_three]; decide⟩⟩
/-- Canonical degree-$1$ index in `SphericalHarmonicIdx`. -/
def oneModeIdx : SphericalHarmonicIdx :=
  ⟨1, ⟨0, by rw [finrank_sphericalHarmonicToSphereLpSubmodule_fin_three]; decide⟩⟩
@[simp] theorem zeroModeIdx_fst : zeroModeIdx.1 = 0 := by rw [zeroModeIdx]
@[simp] theorem oneModeIdx_fst : oneModeIdx.1 = 1 := by rw [oneModeIdx]
theorem oneModeIdx_ne_zeroModeIdx : oneModeIdx ≠ zeroModeIdx := fun h ↦
  Nat.one_ne_zero (by simpa [oneModeIdx_fst, zeroModeIdx_fst] using congrArg Sigma.fst h)

private lemma eq_zeroModeIdx_of_fst_eq_zero {idx : SphericalHarmonicIdx} (h0 : idx.1 = 0) :
    idx = zeroModeIdx := by
  rcases idx with ⟨d, k⟩; dsimp only at h0; subst h0
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.lt_one_iff.mp (k.isLt.trans_eq (by
    rw [finrank_sphericalHarmonicToSphereLpSubmodule_fin_three])))))

private lemma sphericalBasis_repr_apply
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (idx : SphericalHarmonicIdx) :
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr f idx =
      ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx, f⟫_ℝ :=
  HilbertBasis.repr_apply_apply _ f idx

/-- Continuous linear mean functional extracting the degree-$0$ mode on `SphericalTraceSeq`. -/
def sphereMeanCLM : SphericalTraceSeq →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : SphericalHarmonicIdx ↦ ℝ) 2 zeroModeIdx
theorem sphereMeanCLM_def (v : SphericalTraceSeq) : sphereMeanCLM v = v zeroModeIdx := by
  rw [sphereMeanCLM, lp.evalCLM_apply]
@[simp, grind =] theorem sphereMeanCLM_apply (v : SphericalTraceSeq) :
    sphereMeanCLM v = v zeroModeIdx := sphereMeanCLM_def v

/-- `sphereMeanCLM (b.repr f) = 0` holds iff $\int_{S^2} f = 0$. -/
theorem sphereMeanCLM_repr_eq_zero_iff_integral_eq_zero
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    sphereMeanCLM ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr f) =
        0 ↔
      ∫ x, f x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
  let oneC := MvPolynomial.sphereEval (1 : MvPolynomial (Fin 3) ℝ)
  let oneLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    ContinuousMap.toLp 2 _ ℝ oneC
  have hone : oneLp ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) 0 :=
    MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr
      ⟨oneC, MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero, rfl⟩
  have hae := ContinuousMap.coeFn_toLp (p := 2)
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (𝕜 := ℝ) oneC
  have hinner (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
      ⟪oneLp, g⟫_ℝ = ∫ x, g x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    rw [L2.inner_def]; refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
    change g x * oneLp x = g x; rw [show oneLp x = 1 by simpa [oneLp, oneC] using hx, mul_one]
  have hformula (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
      ∫ x, g x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        sphereMeanCLM ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis
          (σ := Fin 3)).repr g) * ⟪oneLp, MvPolynomial.sphericalHarmonicToSphereHilbertBasis
            (σ := Fin 3) zeroModeIdx⟫_ℝ := by
    have htsum := ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis
      (σ := Fin 3)).tsum_inner_mul_inner oneLp g).symm
    rw [tsum_eq_single zeroModeIdx] at htsum
    · rw [hinner g, ← sphericalBasis_repr_apply g zeroModeIdx, ← sphereMeanCLM_apply] at htsum
      exact htsum.trans (mul_comm _ _)
    · intro idx hne
      have horth : ⟪oneLp,
          MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx⟫_ℝ = 0 :=
        MvPolynomial.orthogonalFamily_sphericalHarmonicToSphereLpSubmodule (σ := Fin 3)
          (Ne.symm fun h ↦ hne (eq_zeroModeIdx_of_fst_eq_zero h)) ⟨oneLp, hone⟩
          ⟨_, MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem idx⟩
      rw [horth, zero_mul]
  have h4pi : ∫ x, oneLp x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      4 * Real.pi := by
    rw [integral_congr_ae hae]; simp only [oneC, map_one, ContinuousMap.one_apply,
      integral_const, smul_eq_mul, mul_one,
      MvPolynomial.toSphere_volume_real_univ (by decide : 1 ≤ 3), sphereSurfaceArea_fin_three]
  have hκ_ne : ⟪oneLp,
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) zeroModeIdx⟫_ℝ ≠ 0 :=
    fun h0 ↦ by
      have hbad := h4pi.symm.trans ((hformula oneLp).trans (mul_eq_zero_of_right _ h0))
      linarith [Real.pi_pos]
  exact ⟨fun h ↦ (hformula f).trans (mul_eq_zero_of_left h _),
    fun hint ↦ (mul_eq_zero.mp ((hformula f).symm.trans hint)).resolve_right hκ_ne⟩
end TraceSequenceSpace

/-! ### Section 2: Concrete Spherical Calderón Operators and Eq. 573 Identity -/

section CalderonOperators
private lemma lpDiagMulOp_inner_eq_tsum {ι : Type*} (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, |w i| ≤ C) (u v : lp (fun _ : ι ↦ ℝ) 2) :
    ⟪MvPolynomial.lpDiagMulOp w hC hw u, v⟫_ℝ = ∑' i, w i * (u i * v i) := by
  rw [lp.inner_eq_tsum]; refine tsum_congr fun i ↦ ?_
  rw [MvPolynomial.lpDiagMulOp_apply, RCLike.inner_apply, conj_trivial]; ring
private lemma lpDiagMulOp_inner_symm {ι : Type*} (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, |w i| ≤ C) (u v : lp (fun _ : ι ↦ ℝ) 2) :
    ⟪MvPolynomial.lpDiagMulOp w hC hw u, v⟫_ℝ = ⟪u, MvPolynomial.lpDiagMulOp w hC hw v⟫_ℝ := by
  rw [lpDiagMulOp_inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun i ↦ ?_
  rw [MvPolynomial.lpDiagMulOp_apply, RCLike.inner_apply, conj_trivial]; ring
private lemma norm_lpDiagMulOp_apply_le {ι : Type*} (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, |w i| ≤ C) (v : lp (fun _ : ι ↦ ℝ) 2) :
    ‖MvPolynomial.lpDiagMulOp w hC hw v‖ ≤ C * ‖v‖ := by
  let d : lp (fun _ : ι ↦ ℝ) ∞ := ⟨w, memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; exact hw i⟩⟩
  rw [show MvPolynomial.lpDiagMulOp w hC hw v = lp.diagonalCLM (p := 2) d v from by
    ext i; simp [MvPolynomial.lpDiagMulOp_apply, lp.diagonalCLM_apply, d]]
  exact ((lp.diagonalCLM (p := 2) d).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((lp.norm_diagonalCLM d).trans_le (lp.norm_le_of_forall_le hC fun i ↦ hw i)) (norm_nonneg v))
private lemma lpDiagMulOp_coercive_of_pointwise {ι : Type*} (w : ι → ℝ) {C c : ℝ}
    (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) (u : lp (fun _ : ι ↦ ℝ) 2)
    (hpt : ∀ i, u i = 0 ∨ c ≤ w i) :
    c * ‖u‖ ^ 2 ≤ ⟪MvPolynomial.lpDiagMulOp w hC hw u, u⟫_ℝ := by
  have hu := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hu
  have hsq : ‖u‖ ^ 2 = ∑' i, u i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
    exact tsum_congr fun i ↦ by rw [RCLike.inner_apply, conj_trivial, sq]
  rw [lpDiagMulOp_inner_eq_tsum, hsq, ← tsum_mul_left]
  refine (hu.mul_left c).tsum_le_tsum (fun i ↦ ?_) ((hu.mul_left C).of_norm_bounded fun i ↦ ?_)
  · rw [← sq]
    rcases hpt i with h0 | hc <;> [simp [h0]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)]
  · rw [← sq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u i))]
    exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
private lemma abs_doubleLayerWeight_le (d : ℕ) : |-(1 / (2 * (2 * (d : ℝ) + 1)))| ≤ 1 / 2 := by
  rw [abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
private lemma abs_negHypersingularWeight_le (R : ℝ) (d : ℕ) :
    |(d : ℝ) * ((d : ℝ) + 1) / (R * (2 * (d : ℝ) + 1) ^ 2)| ≤ 1 / (4 * |R|) := by
  by_cases hR : R = 0; · simp [hR]
  rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg (by positivity),
    abs_mul, abs_of_pos (by positivity : 0 < (2 * (d : ℝ) + 1) ^ 2),
    div_le_div_iff₀ (mul_pos (abs_pos.mpr hR) (by positivity)) (by positivity)]
  nlinarith [abs_nonneg R]
private lemma repr_comp_eq_modal
    (T : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (S : SphericalTraceSeq →L[ℝ] SphericalTraceSeq) (w : SphericalHarmonicIdx → ℝ)
    (hS : ∀ v idx, S v idx = w idx * v idx)
    (hT : ∀ idx : SphericalHarmonicIdx,
      T (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx) =
        w idx • MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr (T f) =
      S ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr f) := by
  ext idx
  have htsum := (((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).hasSum_repr
    f).mapL ((innerSL ℝ
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) idx)).comp T)).tsum_eq
  rw [tsum_eq_single idx] at htsum
  · simp only [ContinuousLinearMap.comp_apply, map_smul, hT idx, innerSL_apply_apply,
      real_inner_self_eq_norm_sq,
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).orthonormal.1 idx,
      one_pow, mul_one, smul_eq_mul] at htsum
    exact (sphericalBasis_repr_apply (T f) idx).trans (htsum.symm.trans ((mul_comm _ _).trans
      (hS ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr f) idx).symm))
  · intro j hj; simp only [ContinuousLinearMap.comp_apply, map_smul, hT j, innerSL_apply_apply,
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).orthonormal.2 hj.symm,
      smul_zero]

/-- Concrete single-layer trace operator $\mathcal{S}_R : H^{-1/2}(S^2_R) \to H^{1/2}(S^2_R)$
in Sobolev-weighted modal coordinates, acting with multiplier `R`. -/
def sphereSingleLayerTraceOp (R : ℝ) : SphericalTraceSeq →L[ℝ] SphericalTraceSeq :=
  MvPolynomial.lpDiagMulOp (fun _ : SphericalHarmonicIdx ↦ R) (abs_nonneg R) fun _ ↦ le_rfl
theorem sphereSingleLayerTraceOp_def (R : ℝ) (v : SphericalTraceSeq)
    (idx : SphericalHarmonicIdx) : sphereSingleLayerTraceOp R v idx = R * v idx := by
  rw [sphereSingleLayerTraceOp, MvPolynomial.lpDiagMulOp_apply]
@[simp, grind =] theorem sphereSingleLayerTraceOp_apply (R : ℝ) (v : SphericalTraceSeq)
    (idx : SphericalHarmonicIdx) : sphereSingleLayerTraceOp R v idx = R * v idx :=
  sphereSingleLayerTraceOp_def R v idx

/-- Concrete $L^2(S^2)$-level single-layer operator $\mathcal{S}_R = 2R\mathcal{D}$ on
`Lp ℝ 2 volume.toSphere`, with eigenvalue $R / (2d + 1)$ on degree-$d$ harmonics. -/
def sphereSingleLayerL2Op (R : ℝ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  (2 * R) • MvPolynomial.sphereDoubleLayerOp
theorem sphereSingleLayerL2Op_def (R : ℝ) :
    sphereSingleLayerL2Op R = (2 * R) • MvPolynomial.sphereDoubleLayerOp := by
  rw [sphereSingleLayerL2Op]

/-- Exact modal eigenvalue $R / (2d + 1)$ of `sphereSingleLayerL2Op R` on degree-$d$ harmonics. -/
theorem sphereSingleLayerL2Op_apply_of_mem_sphericalHarmonic (R : ℝ) {d : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d) :
    sphereSingleLayerL2Op R f = (R / (2 * (d : ℝ) + 1)) • f := by
  rw [sphereSingleLayerL2Op_def, smul_apply,
    MvPolynomial.sphereDoubleLayerOp_apply_of_mem_sphericalHarmonic hf, smul_smul]
  have hpos : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  congr 1; field_simp [hpos]

/-- Concrete double-layer trace operator $\mathcal{D}_R$ on `SphericalTraceSeq`, with modal
eigenvalue $-\tfrac{1}{2(2d + 1)}$ matching `-MvPolynomial.sphereDoubleLayerOp`. -/
def sphereDoubleLayerTraceOp : SphericalTraceSeq →L[ℝ] SphericalTraceSeq :=
  MvPolynomial.lpDiagMulOp (fun idx : SphericalHarmonicIdx ↦ -(1 / (2 * (2 * (idx.1 : ℝ) + 1))))
    (by norm_num) fun idx ↦ abs_doubleLayerWeight_le idx.1
theorem sphereDoubleLayerTraceOp_def (v : SphericalTraceSeq) (idx : SphericalHarmonicIdx) :
    sphereDoubleLayerTraceOp v idx = -(1 / (2 * (2 * (idx.1 : ℝ) + 1))) * v idx := by
  rw [sphereDoubleLayerTraceOp, MvPolynomial.lpDiagMulOp_apply]
@[simp, grind =] theorem sphereDoubleLayerTraceOp_apply (v : SphericalTraceSeq)
    (idx : SphericalHarmonicIdx) :
    sphereDoubleLayerTraceOp v idx = -(1 / (2 * (2 * (idx.1 : ℝ) + 1))) * v idx :=
  sphereDoubleLayerTraceOp_def v idx

/-- Exact Hilbert-basis intertwining between `-MvPolynomial.sphereDoubleLayerOp` on $L^2(S^2)$ and
`sphereDoubleLayerTraceOp` on `SphericalTraceSeq`. -/
theorem repr_neg_sphereDoubleLayerOp
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr
        (-MvPolynomial.sphereDoubleLayerOp f) =
      sphereDoubleLayerTraceOp
        ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr f) := by
  refine repr_comp_eq_modal (-MvPolynomial.sphereDoubleLayerOp) sphereDoubleLayerTraceOp
    (fun idx ↦ -(1 / (2 * (2 * (idx.1 : ℝ) + 1)))) sphereDoubleLayerTraceOp_apply (fun idx ↦ ?_) f
  rw [neg_apply, MvPolynomial.sphereDoubleLayerOp_apply_of_mem_sphericalHarmonic
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem idx), neg_smul]

/-- Concrete adjoint double-layer trace operator $\mathcal{D}_R^*$ on `SphericalTraceSeq`. -/
def sphereAdjointDoubleLayerTraceOp : SphericalTraceSeq →L[ℝ] SphericalTraceSeq :=
  sphereDoubleLayerTraceOp
theorem sphereAdjointDoubleLayerTraceOp_def :
    sphereAdjointDoubleLayerTraceOp = sphereDoubleLayerTraceOp := by
  rw [sphereAdjointDoubleLayerTraceOp]
@[simp, grind =] theorem sphereAdjointDoubleLayerTraceOp_apply (v : SphericalTraceSeq)
    (idx : SphericalHarmonicIdx) :
    sphereAdjointDoubleLayerTraceOp v idx = -(1 / (2 * (2 * (idx.1 : ℝ) + 1))) * v idx := by
  rw [sphereAdjointDoubleLayerTraceOp_def, sphereDoubleLayerTraceOp_apply]

/-- Concrete negated hypersingular trace operator $-\mathcal{N}_R$ on `SphericalTraceSeq`, with
multiplier $\tfrac{d(d + 1)}{R(2d + 1)^2}$. -/
def sphereNegHypersingularTraceOp (R : ℝ) : SphericalTraceSeq →L[ℝ] SphericalTraceSeq :=
  MvPolynomial.lpDiagMulOp (fun idx : SphericalHarmonicIdx ↦
    (idx.1 : ℝ) * ((idx.1 : ℝ) + 1) / (R * (2 * (idx.1 : ℝ) + 1) ^ 2))
    (by positivity) fun idx ↦ abs_negHypersingularWeight_le R idx.1
theorem sphereNegHypersingularTraceOp_def (R : ℝ) (v : SphericalTraceSeq)
    (idx : SphericalHarmonicIdx) : sphereNegHypersingularTraceOp R v idx =
      ((idx.1 : ℝ) * ((idx.1 : ℝ) + 1) / (R * (2 * (idx.1 : ℝ) + 1) ^ 2)) * v idx := by
  rw [sphereNegHypersingularTraceOp, MvPolynomial.lpDiagMulOp_apply]
@[simp, grind =] theorem sphereNegHypersingularTraceOp_apply (R : ℝ) (v : SphericalTraceSeq)
    (idx : SphericalHarmonicIdx) : sphereNegHypersingularTraceOp R v idx =
      ((idx.1 : ℝ) * ((idx.1 : ℝ) + 1) / (R * (2 * (idx.1 : ℝ) + 1) ^ 2)) * v idx :=
  sphereNegHypersingularTraceOp_def R v idx
private lemma inner_sphereNegHypersingularTraceOp_eq_tsum (R : ℝ) (u v : SphericalTraceSeq) :
    ⟪sphereNegHypersingularTraceOp R u, v⟫_ℝ = ∑' idx : SphericalHarmonicIdx,
      ((idx.1 : ℝ) * ((idx.1 : ℝ) + 1) / (R * (2 * (idx.1 : ℝ) + 1) ^ 2)) * (u idx * v idx) := by
  rw [sphereNegHypersingularTraceOp]; exact lpDiagMulOp_inner_eq_tsum _ _ _ u v

/-- **Concrete Spherical Calderón Identity (Eq. 573)**: for nonzero $R \ne 0$,
$(-\mathcal{N}_R) \circ \mathcal{S}_R = \tfrac{1}{4} I - (\mathcal{D}_R^*)^2$. -/
theorem sphereCalderon_identity {R : ℝ} (hR : R ≠ 0) :
    (sphereNegHypersingularTraceOp R).comp (sphereSingleLayerTraceOp R) =
      (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ SphericalTraceSeq -
        sphereAdjointDoubleLayerTraceOp.comp sphereAdjointDoubleLayerTraceOp := by
  ext v idx
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sphereNegHypersingularTraceOp_apply, sphereSingleLayerTraceOp_apply,
    sphereAdjointDoubleLayerTraceOp_apply]
  have hden : (2 * (idx.1 : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hR, hden]; ring
end CalderonOperators

/-! ### Section 3: Concrete $L^2(S^2_R)$ Calderón Proof of Concept (Eqs. 582 & 616) -/

section L2CalderonPoC
/-- `sphereSingleLayerL2Op R` preserves `MvPolynomial.spherePolyLpSubmodule 3 2 D`. -/
theorem sphereSingleLayerL2Op_mem_spherePolyLpSubmodule (R : ℝ) {D : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.spherePolyLpSubmodule 3 2 D) :
    sphereSingleLayerL2Op R f ∈ MvPolynomial.spherePolyLpSubmodule 3 2 D := by
  refine (show MvPolynomial.spherePolyLpSubmodule 3 2 D ≤
      (MvPolynomial.spherePolyLpSubmodule 3 2 D).comap
        (sphereSingleLayerL2Op R).toLinearMap from ?_) hf
  rw [MvPolynomial.spherePolyLpSubmodule_def]; refine iSup_le fun j ↦ iSup_le fun hj g hg ↦ ?_
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    sphereSingleLayerL2Op_apply_of_mem_sphericalHarmonic R hg]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hg))

private lemma sphereCalderon_L2_poc_of_mem_sphericalHarmonic {R : ℝ} (hR : R ≠ 0) {d : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d)
    (hSf : sphereSingleLayerL2Op R f ∈ MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1) :
    sphereSingleLayerL2Op R ((-(R⁻¹ ^ 2)) • MvPolynomial.weakSphereLaplaceBeltramiLinearMap
        3 2 (by decide) 1 ⟨sphereSingleLayerL2Op R f, hSf⟩) =
      (1 / 4 : ℝ) • f -
        (MvPolynomial.sphereDoubleLayerOp.comp MvPolynomial.sphereDoubleLayerOp) f := by
  have h1 := sphereSingleLayerL2Op_apply_of_mem_sphericalHarmonic R hf
  have hlap := weakSphereLaplaceBeltramiLinearMap_fin_three_of_mem (d := d)
    (f := sphereSingleLayerL2Op R f) (by rw [h1]; exact Submodule.smul_mem _ _ hf)
  have hD : (MvPolynomial.sphereDoubleLayerOp.comp MvPolynomial.sphereDoubleLayerOp) f =
      ((1 / (2 * (2 * (d : ℝ) + 1))) * (1 / (2 * (2 * (d : ℝ) + 1)))) • f := by
    simp only [ContinuousLinearMap.comp_apply,
      MvPolynomial.sphereDoubleLayerOp_apply_of_mem_sphericalHarmonic hf, map_smul, smul_smul]
  rw [map_smul, hlap, map_smul, h1, map_smul, h1, hD, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1; field_simp [hR, show (2 * (d : ℝ) + 1) ≠ 0 by positivity]; ring

/-- **Concrete $L^2(S^2_R)$ Calderón Proof-of-Concept Identity (Eq. 582)**:
for $R \ne 0$, degree bound $D$, and $f \in \Pi_D^3$,
$\mathcal{S}_R (-R^{-2} \widetilde{\Delta}_{S^2})(\mathcal{S}_R f) =
(\tfrac{1}{4} I - \mathcal{D}^2) f$. -/
theorem sphereCalderon_L2_poc {R : ℝ} (hR : R ≠ 0) {D : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere}
    (hf : f ∈ MvPolynomial.spherePolyLpSubmodule 3 2 D) :
    let S_L2 := sphereSingleLayerL2Op R
    have hSf : S_L2 f ∈ MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1 :=
      MvPolynomial.spherePolyLpSubmodule_le_sphereSobolevSubmodule 3 2 (by decide) D 1
        (sphereSingleLayerL2Op_mem_spherePolyLpSubmodule R hf)
    S_L2 ((-(R⁻¹ ^ 2)) •
        MvPolynomial.weakSphereLaplaceBeltramiLinearMap 3 2 (by decide) 1 ⟨S_L2 f, hSf⟩) =
      (1 / 4 : ℝ) • f -
        (MvPolynomial.sphereDoubleLayerOp.comp MvPolynomial.sphereDoubleLayerOp) f := by
  let P := MvPolynomial.spherePolyLpSubmodule 3 2 D; let S_L2 := sphereSingleLayerL2Op R
  let lift : P →ₗ[ℝ] MvPolynomial.sphereSobolevSubmodule 3 2 (by decide) 1 :=
    ⟨⟨fun g ↦ ⟨S_L2 g.1, MvPolynomial.spherePolyLpSubmodule_le_sphereSobolevSubmodule 3 2
      (by decide) D 1 (sphereSingleLayerL2Op_mem_spherePolyLpSubmodule R g.2)⟩,
      fun _ _ ↦ Subtype.ext (S_L2.map_add _ _)⟩, fun _ _ ↦ Subtype.ext (S_L2.map_smul _ _)⟩
  let T : P →ₗ[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (S_L2.toLinearMap.comp ((-(R⁻¹ ^ 2)) •
      MvPolynomial.weakSphereLaplaceBeltramiLinearMap 3 2 (by decide) 1)).comp lift -
      ((1 / 4 : ℝ) • LinearMap.id - (MvPolynomial.sphereDoubleLayerOp.comp
        MvPolynomial.sphereDoubleLayerOp).toLinearMap).comp P.subtype
  have hle : P ≤ (LinearMap.ker T).map P.subtype := by
    conv_lhs => dsimp only [P]; rw [MvPolynomial.spherePolyLpSubmodule_def]
    refine iSup_le fun d ↦ iSup_le fun _ g hg ↦ ⟨⟨g, ?_⟩, LinearMap.mem_ker.mpr
      (sub_eq_zero.mpr (sphereCalderon_L2_poc_of_mem_sphericalHarmonic hR hg _)), rfl⟩
    dsimp only [P]; rw [MvPolynomial.spherePolyLpSubmodule_def]
    exact Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem ‹_› hg)
  rcases hle hf with ⟨⟨g, _⟩, hker, rfl⟩; exact sub_eq_zero.mp (LinearMap.mem_ker.mp hker)

private lemma abs_doubleLayerCompWeight_le (d : ℕ) :
    |-(1 / (4 * (2 * (d : ℝ) + 1) ^ 2))| ≤ (1 / 4 : ℝ) := by
  have hden : 1 ≤ (2 * (d : ℝ) + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  rw [abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Modal operator on `SphericalTraceSeq` representing the compact remainder $-\mathcal{D}^2$
with eigenvalues $-\tfrac{1}{4(2d + 1)^2}$ (Eq. 616). -/
def sphereDoubleLayerCompTraceOp : SphericalTraceSeq →L[ℝ] SphericalTraceSeq :=
  MvPolynomial.lpDiagMulOp (fun idx : SphericalHarmonicIdx ↦
    -(1 / (4 * (2 * (idx.1 : ℝ) + 1) ^ 2))) (by norm_num)
    fun idx ↦ abs_doubleLayerCompWeight_le idx.1
theorem sphereDoubleLayerCompTraceOp_def (v : SphericalTraceSeq) (idx : SphericalHarmonicIdx) :
    sphereDoubleLayerCompTraceOp v idx = -(1 / (4 * (2 * (idx.1 : ℝ) + 1) ^ 2)) * v idx := by
  rw [sphereDoubleLayerCompTraceOp, MvPolynomial.lpDiagMulOp_apply]
@[simp, grind =] theorem sphereDoubleLayerCompTraceOp_apply (v : SphericalTraceSeq)
    (idx : SphericalHarmonicIdx) : sphereDoubleLayerCompTraceOp v idx =
      -(1 / (4 * (2 * (idx.1 : ℝ) + 1) ^ 2)) * v idx :=
  sphereDoubleLayerCompTraceOp_def v idx

/-- Exact Hilbert-basis intertwining between `-(MvPolynomial.sphereDoubleLayerOp.comp
MvPolynomial.sphereDoubleLayerOp)` on $L^2(S^2)$ and `sphereDoubleLayerCompTraceOp`. -/
theorem sphereDoubleLayerComp_intertwine
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr
        (-(MvPolynomial.sphereDoubleLayerOp.comp MvPolynomial.sphereDoubleLayerOp) f) =
      sphereDoubleLayerCompTraceOp
        ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr f) := by
  refine repr_comp_eq_modal
    (-(MvPolynomial.sphereDoubleLayerOp.comp MvPolynomial.sphereDoubleLayerOp))
    sphereDoubleLayerCompTraceOp (fun idx ↦ -(1 / (4 * (2 * (idx.1 : ℝ) + 1) ^ 2)))
    sphereDoubleLayerCompTraceOp_apply (fun idx ↦ ?_) f
  have hmem := MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem idx
  rw [neg_apply, ContinuousLinearMap.comp_apply,
    MvPolynomial.sphereDoubleLayerOp_apply_of_mem_sphericalHarmonic hmem, map_smul,
    MvPolynomial.sphereDoubleLayerOp_apply_of_mem_sphericalHarmonic hmem, smul_smul, neg_smul]
  congr 1; field_simp; ring

/-- Modal eigenvalues $-\tfrac{1}{4(2d + 1)^2}$ of $-\mathcal{D}^2$ tend to $0$ (Eq. 616). -/
theorem tendsto_sphereDoubleLayerComp_eig :
    Tendsto (fun d : ℕ ↦ -(1 / (4 * (2 * (d : ℝ) + 1) ^ 2))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / √(4 * ε)); refine ⟨D, fun d hd ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
  have hlt : 1 / (4 * ε) < (2 * (d : ℝ) + 1) ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * ε), ← one_pow 2, ← div_pow]
    have := Nat.cast_le (α := ℝ).mpr hd
    nlinarith [show 0 < 1 / √(4 * ε) by positivity, show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  rw [div_lt_iff₀ (by positivity)] at hlt; linarith

/-- Compactness of `sphereDoubleLayerCompTraceOp` on `SphericalTraceSeq`. -/
theorem isCompactOperator_sphereDoubleLayerCompTraceOp :
    IsCompactOperator sphereDoubleLayerCompTraceOp := by
  let w : SphericalHarmonicIdx → ℝ := fun idx ↦ -(1 / (4 * (2 * (idx.1 : ℝ) + 1) ^ 2))
  let d : lp (fun _ : SphericalHarmonicIdx ↦ ℝ) ∞ :=
    ⟨w, memℓp_infty ⟨1 / 4, by rintro _ ⟨idx, rfl⟩; exact abs_doubleLayerCompWeight_le idx.1⟩⟩
  rw [show sphereDoubleLayerCompTraceOp = lp.diagonalCLM (p := 2) d from by
    ext x i; simp [lp.diagonalCLM_apply, w, d]]
  refine lp.isCompactOperator_diagonalCLM d ?_; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp tendsto_sphereDoubleLayerComp_eig) ε hε
  have hfin : {idx : SphericalHarmonicIdx | idx.1 < D}.Finite :=
    @Set.toFinite _ _ (Finite.of_injective (fun ⟨idx, hlt⟩ ↦ (⟨⟨idx.1, hlt⟩, idx.2⟩ : Σ k :
        Fin D, Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) k.1)))) fun
        ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ he ↦ by
      simp only [Sigma.mk.inj_iff, Fin.mk.injEq] at he
      rcases he with ⟨rfl, hk⟩; exact Subtype.ext (Sigma.ext rfl hk))
  rw [Filter.eventually_cofinite]; exact hfin.subset fun idx hnot ↦ by
    by_contra hlt; have hdist := hD idx.1 (Nat.le_of_not_lt hlt)
    rw [Real.dist_eq, sub_zero] at hdist
    exact hnot (by simpa [d, w, Real.norm_eq_abs, dist_zero_right] using hdist)
end L2CalderonPoC

/-! ### Section 4: Bridge to `BoundaryElement.CalderonForm` and $\hat{\mathcal{N}}_{ii}$ -/

section CalderonBridge
/-- Continuous bilinear form `(u, v) ↦ ⟪T u, v⟫_ℝ` associated with `T : H →L[ℝ] H`. -/
def bilinearFormOfCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp T
theorem bilinearFormOfCLM_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (u v : H) : bilinearFormOfCLM T u v = ⟪T u, v⟫_ℝ := by
  rw [bilinearFormOfCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
@[simp, grind =] theorem bilinearFormOfCLM_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) (u v : H) :
    bilinearFormOfCLM T u v = ⟪T u, v⟫_ℝ := bilinearFormOfCLM_def T u v

/-- Exact adjointness $\langle \mathcal{D}_R^* \lambda, v \rangle = \langle \lambda,
\mathcal{D}_R v \rangle$ on `SphericalTraceSeq`. -/
theorem sphereCalderon_adj (lam v : SphericalTraceSeq) :
    innerSL ℝ (sphereAdjointDoubleLayerTraceOp lam) v =
      innerSL ℝ lam (sphereDoubleLayerTraceOp v) := by
  simp only [innerSL_apply_apply]; rw [sphereAdjointDoubleLayerTraceOp_def,
    sphereDoubleLayerTraceOp]; exact lpDiagMulOp_inner_symm _ _ _ lam v

/-- Ellipticity of `sphereSingleLayerTraceOp R` on `SphericalTraceSeq` (`c_V = R`). -/
theorem sphereSingleLayer_coercive (R : ℝ) (lam : SphericalTraceSeq) :
    R * ‖lam‖ ^ 2 ≤ innerSL ℝ lam (sphereSingleLayerTraceOp R lam) := by
  rw [innerSL_apply_apply, real_inner_comm, sphereSingleLayerTraceOp]
  exact lpDiagMulOp_coercive_of_pointwise _ (abs_nonneg R) _ lam fun _ ↦ Or.inr le_rfl

/-- Zero-mean ellipticity of `sphereNegHypersingularTraceOp R` on
`BoundaryElement.zeroMeanBoundarySubspace sphereMeanCLM.toLinearMap` (`0 < R`, `c_D = 2/(9R)`). -/
theorem sphereNegHypersingular_coercive_on_zeroMean {R : ℝ} (hR : 0 < R)
    {w : SphericalTraceSeq}
    (hw : w ∈ BoundaryElement.zeroMeanBoundarySubspace sphereMeanCLM.toLinearMap) :
    (2 / (9 * R)) * ‖w‖ ^ 2 ≤ innerSL ℝ (sphereNegHypersingularTraceOp R w) w := by
  rw [BoundaryElement.mem_zeroMeanBoundarySubspace, ContinuousLinearMap.coe_coe,
    sphereMeanCLM_apply] at hw
  rw [innerSL_apply_apply, sphereNegHypersingularTraceOp]
  refine lpDiagMulOp_coercive_of_pointwise _ (by positivity) _ w fun idx ↦ ?_
  by_cases h0 : idx.1 = 0
  · left; rwa [eq_zeroModeIdx_of_fst_eq_zero h0]
  · right; have hd : (1 : ℝ) ≤ idx.1 := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show 2 * (2 * (idx.1 : ℝ) + 1) ^ 2 ≤ 9 * ((idx.1 : ℝ) * ((idx.1 : ℝ) + 1)) by
        nlinarith,
      show (2 / (9 * R)) * (R * (2 * (idx.1 : ℝ) + 1) ^ 2) =
        (2 * (2 * (idx.1 : ℝ) + 1) ^ 2) / 9 by field_simp [hR.ne']]

private lemma norm_sphereSingleLayerTraceOp_le' {R : ℝ} (hR : 0 < R) (v : SphericalTraceSeq) :
    ‖sphereSingleLayerTraceOp R v‖ ≤ R * ‖v‖ := by
  rw [sphereSingleLayerTraceOp]; simpa [abs_of_pos hR] using norm_lpDiagMulOp_apply_le _ _ _ v
private lemma norm_sphereDoubleLayerTraceOp_le (v : SphericalTraceSeq) :
    ‖sphereDoubleLayerTraceOp v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  rw [sphereDoubleLayerTraceOp]; exact norm_lpDiagMulOp_apply_le _ _ _ v
private lemma norm_sphereNegHypersingularTraceOp_le' {R : ℝ} (hR : 0 < R)
    (v : SphericalTraceSeq) : ‖sphereNegHypersingularTraceOp R v‖ ≤ (1 / (4 * R)) * ‖v‖ := by
  rw [sphereNegHypersingularTraceOp]
  simpa [abs_of_pos hR] using norm_lpDiagMulOp_apply_le _ _ _ v
private lemma norm_innerSL_le (l v : SphericalTraceSeq) : ‖innerSL ℝ l v‖ ≤ 1 * ‖l‖ * ‖v‖ := by
  rw [innerSL_apply_apply, one_mul]; exact abs_real_inner_le_norm l v
private lemma norm_sphereAdjointDoubleLayerTraceOp_le (v : SphericalTraceSeq) :
    ‖sphereAdjointDoubleLayerTraceOp v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  rw [sphereAdjointDoubleLayerTraceOp_def]; exact norm_sphereDoubleLayerTraceOp_le v

/-- Uniform continuity bound for `BoundaryElement.skewCalderonForm` on $S^2_R$ (`0 < R`). -/
theorem abs_skewCalderonForm_sphere_le {R : ℝ} (hR : 0 < R)
    (p q : SphericalTraceSeq × SphericalTraceSeq) :
    |BoundaryElement.skewCalderonForm (innerSL ℝ) (sphereSingleLayerTraceOp R)
        sphereDoubleLayerTraceOp sphereAdjointDoubleLayerTraceOp
        (sphereNegHypersingularTraceOp R) p q| ≤
      max R (max (1 / 2) (max (1 / 2) (1 / (4 * R)))) *
        BoundaryElement.traceProductNorm p * BoundaryElement.traceProductNorm q := by
  simpa only [one_mul] using BoundaryElement.abs_skewCalderonForm_le (innerSL ℝ)
    (sphereSingleLayerTraceOp R) sphereDoubleLayerTraceOp sphereAdjointDoubleLayerTraceOp
    (sphereNegHypersingularTraceOp R) (C_pair := 1) (C_V := R) (C_K := 1 / 2) (C_K' := 1 / 2)
    (C_D := 1 / (4 * R)) zero_le_one norm_innerSL_le (norm_sphereSingleLayerTraceOp_le' hR)
    norm_sphereDoubleLayerTraceOp_le norm_sphereAdjointDoubleLayerTraceOp_le
    (norm_sphereNegHypersingularTraceOp_le' hR) p q

/-- Uniform continuity bound for `BoundaryElement.fullCalderonForm` on $S^2_R$ (`0 < R`). -/
theorem abs_fullCalderonForm_sphere_le {R : ℝ} (hR : 0 < R)
    (p q : SphericalTraceSeq × SphericalTraceSeq) :
    |BoundaryElement.fullCalderonForm (innerSL ℝ) (sphereSingleLayerTraceOp R)
        sphereDoubleLayerTraceOp sphereAdjointDoubleLayerTraceOp
        (sphereNegHypersingularTraceOp R) p q| ≤
      (max R (max (1 / 2) (max (1 / 2) (1 / (4 * R)))) + 1 / 2) *
        BoundaryElement.traceProductNorm p * BoundaryElement.traceProductNorm q := by
  simpa only [one_mul] using BoundaryElement.abs_fullCalderonForm_le (innerSL ℝ)
    (sphereSingleLayerTraceOp R) sphereDoubleLayerTraceOp sphereAdjointDoubleLayerTraceOp
    (sphereNegHypersingularTraceOp R) (C_pair := 1) (C_V := R) (C_K := 1 / 2) (C_K' := 1 / 2)
    (C_D := 1 / (4 * R)) zero_le_one norm_innerSL_le (norm_sphereSingleLayerTraceOp_le' hR)
    norm_sphereDoubleLayerTraceOp_le norm_sphereAdjointDoubleLayerTraceOp_le
    (norm_sphereNegHypersingularTraceOp_le' hR) p q

/-- Coercivity of `BoundaryElement.skewCalderonForm` on
`SphericalTraceSeq × zeroMeanBoundarySubspace sphereMeanCLM.toLinearMap` (`0 < R`). -/
theorem skewCalderonForm_sphere_coercive_on_zeroMean {R : ℝ} (hR : 0 < R)
    {lam w : SphericalTraceSeq}
    (hw : w ∈ BoundaryElement.zeroMeanBoundarySubspace sphereMeanCLM.toLinearMap) :
    ((1 / 2 : ℝ) * min R (2 / (9 * R))) * BoundaryElement.traceProductNorm (lam, w) ^ 2 ≤
      BoundaryElement.skewCalderonForm (innerSL ℝ) (sphereSingleLayerTraceOp R)
        sphereDoubleLayerTraceOp sphereAdjointDoubleLayerTraceOp
        (sphereNegHypersingularTraceOp R) (lam, w) (lam, w) :=
  BoundaryElement.skewCalderonForm_coercive_on_zeroMean (innerSL ℝ)
    (sphereSingleLayerTraceOp R) sphereDoubleLayerTraceOp sphereAdjointDoubleLayerTraceOp
    (sphereNegHypersingularTraceOp R) sphereMeanCLM.toLinearMap hR (by positivity)
    sphereCalderon_adj (sphereSingleLayer_coercive R)
    (fun _ hw' ↦ sphereNegHypersingular_coercive_on_zeroMean hR hw') hw

/-- Concrete rank-one stabilized spherical hypersingular bilinear form $\hat{\mathcal{N}}_{ii}$
(Eq. 659): $\langle -\mathcal{N}_R w, v \rangle + \alpha\,\mu(w)\,\mu(v)$. -/
def stabilizedSphereHypersingularForm (R α : ℝ) :
    SphericalTraceSeq →L[ℝ] SphericalTraceSeq →L[ℝ] ℝ :=
  BoundaryElement.stabilizedForm (bilinearFormOfCLM (sphereNegHypersingularTraceOp R))
    sphereMeanCLM α
theorem stabilizedSphereHypersingularForm_def (R α : ℝ) (w v : SphericalTraceSeq) :
    stabilizedSphereHypersingularForm R α w v =
      ⟪sphereNegHypersingularTraceOp R w, v⟫_ℝ + α * sphereMeanCLM w * sphereMeanCLM v := by
  rw [stabilizedSphereHypersingularForm, BoundaryElement.stabilizedForm_apply,
    bilinearFormOfCLM_apply]
@[simp, grind =] theorem stabilizedSphereHypersingularForm_apply (R α : ℝ)
    (w v : SphericalTraceSeq) : stabilizedSphereHypersingularForm R α w v =
      ⟪sphereNegHypersingularTraceOp R w, v⟫_ℝ + α * sphereMeanCLM w * sphereMeanCLM v :=
  stabilizedSphereHypersingularForm_def R α w v

private lemma sphereNegHypersingularForm_symm (R : ℝ) (u v : SphericalTraceSeq) :
    bilinearFormOfCLM (sphereNegHypersingularTraceOp R) u v =
      bilinearFormOfCLM (sphereNegHypersingularTraceOp R) v u := by
  rw [bilinearFormOfCLM_apply, bilinearFormOfCLM_apply, sphereNegHypersingularTraceOp,
    lpDiagMulOp_inner_symm, real_inner_comm]
private lemma sphereNegHypersingularForm_zeroMode_left (R : ℝ) (v : SphericalTraceSeq) :
    bilinearFormOfCLM (sphereNegHypersingularTraceOp R) (lp.single 2 zeroModeIdx (1 : ℝ)) v =
      0 := by
  rw [bilinearFormOfCLM_apply, inner_sphereNegHypersingularTraceOp_eq_tsum]
  refine (tsum_congr fun idx ↦ ?_).trans tsum_zero
  by_cases h : idx = zeroModeIdx
  · subst h; simp [zeroModeIdx_fst]
  · rw [lp.single_apply_ne (E := _) 2 zeroModeIdx 1 h, zero_mul, mul_zero]
private lemma sphereMeanCLM_zeroMode : sphereMeanCLM (lp.single 2 zeroModeIdx (1 : ℝ)) = 1 := by
  rw [sphereMeanCLM_apply, lp.single_apply_self]
private lemma sphereNegHypersingular_coercive_ker {R : ℝ} (hR : 0 < R) (u₀ : SphericalTraceSeq)
    (hu₀ : sphereMeanCLM u₀ = 0) :
    (2 / (9 * R)) * ‖u₀‖ ^ 2 ≤ bilinearFormOfCLM (sphereNegHypersingularTraceOp R) u₀ u₀ := by
  simpa only [bilinearFormOfCLM_apply, innerSL_apply_apply] using
    sphereNegHypersingular_coercive_on_zeroMean hR
      ((BoundaryElement.mem_zeroMeanBoundarySubspace sphereMeanCLM.toLinearMap u₀).mpr hu₀)

/-- Full-space coercivity of `stabilizedSphereHypersingularForm R α` (`0 < R`, `0 < α`,
Eqs. 659–663). -/
theorem isCoercive_stabilizedSphereHypersingularForm {R α : ℝ} (hR : 0 < R) (hα : 0 < α) :
    IsCoercive (stabilizedSphereHypersingularForm R α) :=
  isCoercive_stabilizedBilinearForm (sphereNegHypersingularForm_symm R)
    (sphereNegHypersingularForm_zeroMode_left R) (by simp)
    hα (by positivity) (sphereNegHypersingular_coercive_ker hR)

/-- Zero-mean Galerkin solvability and unstabilized consistency for
`stabilizedSphereHypersingularForm R α` (Eqs. 664–670). -/
theorem galerkinStabilized_sphereHypersingular_mean_zero_and_solves {R α : ℝ}
    (hR : 0 < R) (hα : 0 < α) (V : Submodule ℝ SphericalTraceSeq) [CompleteSpace V]
    (he₀V : lp.single 2 zeroModeIdx (1 : ℝ) ∈ V) {ℓ : StrongDual ℝ SphericalTraceSeq}
    (hℓe₀ : ℓ (lp.single 2 zeroModeIdx (1 : ℝ)) = 0) :
    let hS := isCoercive_stabilizedSphereHypersingularForm hR hα
    sphereMeanCLM (hS.galerkinSolution V ℓ) = 0 ∧
      ∀ v ∈ V, bilinearFormOfCLM (sphereNegHypersingularTraceOp R)
        (hS.galerkinSolution V ℓ) v = ℓ v :=
  galerkinStabilized_mean_zero_and_solves (sphereNegHypersingularForm_symm R)
    (sphereNegHypersingularForm_zeroMode_left R) (by simp)
    hα (by positivity) (sphereNegHypersingular_coercive_ker hR) V he₀V hℓe₀

/-- Symmetric positive definiteness (`Matrix.PosDef`) of the Galerkin stiffness matrix of
`stabilizedSphereHypersingularForm R α` (Eq. 673). -/
theorem posDef_galerkinStiffness_stabilizedSphereHypersingular {ι : Type*} [Finite ι]
    {R α : ℝ} (hR : 0 < R) (hα : 0 < α) {Φ : ι → SphericalTraceSeq}
    (hli : LinearIndependent ℝ Φ) :
    (Matrix.galerkinStiffness
      (BoundaryElement.toBilinearLinearMap (stabilizedSphereHypersingularForm R α)) Φ).PosDef :=
  BoundaryElement.posDef_galerkinStiffness_stabilizedForm hli (sphereNegHypersingularForm_symm R)
    (isCoercive_stabilizedSphereHypersingularForm hR hα)

/-- Nonsingularity (`IsUnit`) of the Galerkin stiffness matrix of
`stabilizedSphereHypersingularForm R α` (Eq. 673). -/
theorem isUnit_galerkinStiffness_stabilizedSphereHypersingular {ι : Type*}
    [Fintype ι] [DecidableEq ι] {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    {Φ : ι → SphericalTraceSeq} (hli : LinearIndependent ℝ Φ) :
    IsUnit (Matrix.galerkinStiffness
      (BoundaryElement.toBilinearLinearMap (stabilizedSphereHypersingularForm R α)) Φ) :=
  BoundaryElement.isUnit_galerkinStiffness_stabilizedForm hli
    (isCoercive_stabilizedSphereHypersingularForm hR hα)

/-- Degree-$0$ / degree-$1$ non-vacuity witness for `stabilizedSphereHypersingularForm`. -/
theorem exists_degreeZeroOne_stabilizedSphereHypersingular_witness {R α : ℝ}
    (hR : 0 < R) (hα : 0 < α) :
    let e₀ : SphericalTraceSeq := lp.single 2 zeroModeIdx (1 : ℝ)
    let e₁ : SphericalTraceSeq := lp.single 2 oneModeIdx (1 : ℝ)
    let Φ : Fin 2 → SphericalTraceSeq := ![e₀, e₁]
    let V : Submodule ℝ SphericalTraceSeq := Submodule.span ℝ {e₀, e₁}
    let ℓ : StrongDual ℝ SphericalTraceSeq := innerSL ℝ e₁
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
    have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    let hS := isCoercive_stabilizedSphereHypersingularForm hR hα
    stabilizedSphereHypersingularForm R α e₀ e₀ = α ∧
      stabilizedSphereHypersingularForm R α e₁ e₁ = 2 / (9 * R) ∧
      bilinearFormOfCLM (sphereNegHypersingularTraceOp R) e₀ e₀ = 0 ∧
      (Matrix.galerkinStiffness
        (BoundaryElement.toBilinearLinearMap (stabilizedSphereHypersingularForm R α)) Φ).PosDef ∧
      IsUnit (Matrix.galerkinStiffness
        (BoundaryElement.toBilinearLinearMap (stabilizedSphereHypersingularForm R α)) Φ) ∧
      (sphereMeanCLM (hS.galerkinSolution V ℓ) = 0 ∧
        ∀ v ∈ V, bilinearFormOfCLM (sphereNegHypersingularTraceOp R)
          (hS.galerkinSolution V ℓ) v = ℓ v) := by
  intro e₀ e₁ Φ V ℓ _ _ hS
  have he₀_s : e₀ zeroModeIdx = 1 := lp.single_apply_self ..
  have he₁_s : e₁ oneModeIdx = 1 := lp.single_apply_self ..
  have he₀_1 : e₀ oneModeIdx = 0 := lp.single_apply_ne (E := _) 2 _ 1 oneModeIdx_ne_zeroModeIdx
  have he₁_0 : e₁ zeroModeIdx = 0 :=
    lp.single_apply_ne (E := _) 2 _ 1 oneModeIdx_ne_zeroModeIdx.symm
  have hli : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Φ] at hc
    have h0 := congrArg (fun x : SphericalTraceSeq ↦ x zeroModeIdx) hc
    have h1 := congrArg (fun x : SphericalTraceSeq ↦ x oneModeIdx) hc
    simp only [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, he₀_s, he₁_s, he₀_1, he₁_0, mul_one, mul_zero, add_zero,
      zero_add] at h0 h1
    fin_cases i <;> [exact h0; exact h1]
  have hℓe₀ : ℓ e₀ = 0 := by
    simp only [ℓ, innerSL_apply_apply, lp.inner_eq_tsum]
    refine (tsum_congr fun idx ↦ ?_).trans tsum_zero
    by_cases h : idx = zeroModeIdx; · subst h; rw [he₁_0, inner_zero_left]
    · rw [lp.single_apply_ne (E := _) 2 _ 1 h, inner_zero_right]
  have he₀_u := sphereNegHypersingularForm_zeroMode_left R e₀
  have he₀_st : stabilizedSphereHypersingularForm R α e₀ e₀ = α := by
    rw [stabilizedSphereHypersingularForm_apply, ← bilinearFormOfCLM_apply, he₀_u, zero_add,
      sphereMeanCLM_zeroMode]; ring
  have he₁_st : stabilizedSphereHypersingularForm R α e₁ e₁ = 2 / (9 * R) := by
    rw [stabilizedSphereHypersingularForm_apply, show sphereMeanCLM e₁ = 0 by simp [he₁_0],
      mul_zero, add_zero, inner_sphereNegHypersingularTraceOp_eq_tsum, tsum_eq_single oneModeIdx]
    · simp only [he₁_s, oneModeIdx_fst, Nat.cast_one]; norm_num; ring
    · intro idx h; rw [lp.single_apply_ne (E := _) 2 _ 1 h, zero_mul, mul_zero]
  exact ⟨he₀_st, he₁_st, he₀_u, posDef_galerkinStiffness_stabilizedSphereHypersingular hR hα hli,
    isUnit_galerkinStiffness_stabilizedSphereHypersingular hR hα hli,
    galerkinStabilized_sphereHypersingular_mean_zero_and_solves hR hα V
      (Submodule.subset_span (by simp [e₀])) hℓe₀⟩
end CalderonBridge
end Papers.arxiv_2211_01967
end
