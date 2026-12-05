module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Patel, Deep Ray, Michael R. A.
   Abdelmalik, Thomas J. R. Hughes, Assad A. Oberai, "Variationally Mimetic Operator Networks",
   arXiv:2209.12871, https://arxiv.org/abs/2209.12871. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12871.StabilityAndTraining

/-!
# Generalization Error and Structural Stiffness-Inverse Estimates

Formalization of Sections 4.5–4.7 of Patel, Ray, Abdelmalik, Hughes, and Oberai,
*Variationally Mimetic Operator Networks* (`arXiv:2209.12871`): finite `L²` covering nets from
compactness, sensor-node quadrature bounds via diagonal weight matrices, the VarMiON
generalization-error theorem and numerical-vs-network corollary, and the structural approximation
estimate for the inverse Galerkin stiffness matrix under standard Lean axioms.

## Source correspondence

* Section 4.5 (Assumptions 4.5–4.6, Eqs. (4.21)–(4.23), Lemma 4.3): `IsDataNetCovered`,
  `l2Image`, `norm_toLp_sub_eq_l2DomainNorm`, `exists_finite_covering_net`, `diagSqrtMatrix`,
  `diagInvSqrtMatrix`, `norm_sampleVec_le_spectralNorm_diagInvSqrt_mul`,
  `norm_diagSqrtMatrix_sampleVec_le_of_isSqQuadApprox`, `norm_sampleVec_le_of_isSqQuadApprox`,
  `norm_sampleVec_domain_le_of_isSqQuadApprox`, `norm_sampleVec_bdry_le_of_isSqQuadApprox`.
* Section 4.6 (Theorem 4.2, Corollary 4.1, Eqs. (4.24)–(4.27)): `quadDiffConstSup`,
  `genErrStabConst`, `genErrQuadConst`, `varmion_generalization_error`,
  `varmion_num_net_generalization_error`.
* Section 4.7 (Theorem 4.3, Eqs. (4.28)–(4.32)):
  `sensorBasisMatrix`, `outBasisMatrix`, `outTrunkMatrix`, `coarseStiffnessInvApprox`,
  `sampleVec_galerkinDiscreteSol_basisComb_zero_bdry`, `sampleVec_evalSensed_basisComb_zero_bdry`,
  `norm_diagSqrt_mulVec_sub_eq`, `spectralNorm_le_of_mul_bound`, `resQuadConstSup`,
  `tildeQuadConst`, `stiffnessInv_approx_bound`.

## Formalization notes

* In Theorem 4.3, item 4, the residual set is written with `u^h - u` and
  `u^h = S ∘ P(f, θ, η)`, whereas Eq. (4.32) of the proof applies the output quadrature estimate
  to `u^h - û = (S^h ∘ P - Ŝ ∘ P̂)(f, θ, η)`. `resQuadConstSup`, `tildeQuadConst`, and
  `stiffnessInv_approx_bound` use the discrete-to-network residual and state the implicit domain
  hypotheses (`0 ∈ 𝒩`, unit-sphere forcing membership in `ℱ`, and output quadrature over
  `ℱ × 𝒯 × 𝒩`) explicitly. See `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_12871

open MeasureTheory Matrix
open scoped BigOperators ENNReal

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

private theorem l2BdryNorm_volume_eq {d : ℕ} (Ω : Set (Euc d)) (g : Euc d → ℝ) :
    l2BdryNorm Ω volume g = l2DomainNorm Ω g := by rw [l2BdryNorm_def, l2DomainNorm_def]

/-! ### Covering nets and compactness-to-net existence -/

section CoveringDefs
variable {d J : ℕ} (Ω Γη S : Set (Euc d)) (μη μ : Measure (Euc d)) (ℱ 𝒯 𝒩 : Set (Euc d → ℝ))
  (W : Fin J → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ)) (εs : ℝ)
/-- Covering-net condition: `W` lies in `ℱ × 𝒯 × 𝒩` and forms an `L²` `ε_s`-net (`0 < ε_s`). -/
def IsDataNetCovered : Prop :=
  0 < εs ∧ (∀ j : Fin J, (W j).1 ∈ ℱ ∧ (W j).2.1 ∈ 𝒯 ∧ (W j).2.2 ∈ 𝒩) ∧
    ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, ∃ j : Fin J, l2DomainNorm Ω (f - (W j).1) < εs ∧
      l2DomainNorm Ω (θ - (W j).2.1) < εs ∧ l2BdryNorm Γη μη (η - (W j).2.2) < εs
/-- Definitional expansion of `IsDataNetCovered`. -/
theorem isDataNetCovered_def : IsDataNetCovered Ω Γη μη ℱ 𝒯 𝒩 W εs =
    (0 < εs ∧ (∀ j : Fin J, (W j).1 ∈ ℱ ∧ (W j).2.1 ∈ 𝒯 ∧ (W j).2.2 ∈ 𝒩) ∧
      ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, ∃ j : Fin J, l2DomainNorm Ω (f - (W j).1) < εs ∧
        l2DomainNorm Ω (θ - (W j).2.1) < εs ∧ l2BdryNorm Γη μη (η - (W j).2.2) < εs) := by rfl
/-- Characterization of `IsDataNetCovered`. -/
@[simp, grind =] theorem isDataNetCovered_iff : IsDataNetCovered Ω Γη μη ℱ 𝒯 𝒩 W εs ↔
    0 < εs ∧ (∀ j : Fin J, (W j).1 ∈ ℱ ∧ (W j).2.1 ∈ 𝒯 ∧ (W j).2.2 ∈ 𝒩) ∧
      ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, ∃ j : Fin J, l2DomainNorm Ω (f - (W j).1) < εs ∧
        l2DomainNorm Ω (θ - (W j).2.1) < εs ∧ l2BdryNorm Γη μη (η - (W j).2.2) < εs := by rfl
/-- Image of a set of functions in the canonical `Lp ℝ 2 (μ.restrict S)` Banach space. -/
def l2Image : Set (Lp ℝ 2 (μ.restrict S)) :=
  {u | ∃ f ∈ ℱ, ∃ hf : MemLp f 2 (μ.restrict S), hf.toLp f = u}
/-- Definitional expansion of `l2Image`. -/
theorem l2Image_def :
    l2Image S μ ℱ = {u | ∃ f ∈ ℱ, ∃ hf : MemLp f 2 (μ.restrict S), hf.toLp f = u} := by rfl
/-- Membership characterization for `l2Image`. -/
@[simp, grind =] theorem mem_l2Image_iff {u : Lp ℝ 2 (μ.restrict S)} :
    u ∈ l2Image S μ ℱ ↔ ∃ f ∈ ℱ, ∃ hf : MemLp f 2 (μ.restrict S), hf.toLp f = u := by rfl
end CoveringDefs

section CoveringTheorems
variable {d : ℕ} {Ω Γη S : Set (Euc d)} {μη μ : Measure (Euc d)}
/-- The `Lp` norm of the difference of two embedded `L²` functions equals `l2BdryNorm`. -/
theorem norm_toLp_sub_eq_l2BdryNorm {f g : Euc d → ℝ}
    (hf : MemLp f 2 (μ.restrict S)) (hg : MemLp g 2 (μ.restrict S)) :
    ‖hf.toLp f - hg.toLp g‖ = l2BdryNorm S μ (f - g) := by
  have hsub : hf.toLp f - hg.toLp g = (hf.sub hg).toLp (f - g) := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp,
      (hf.sub hg).coeFn_toLp] with x h1 h2 h3 h4; rw [h1, Pi.sub_apply, h2, h3, h4]; rfl
  rw [hsub, Lp.norm_toLp (f - g) (hf.sub hg), l2BdryNorm_def]
/-- The `Lp` distance between two embedded `L²` functions equals `l2BdryNorm`. -/
theorem dist_toLp_eq_l2BdryNorm {f g : Euc d → ℝ}
    (hf : MemLp f 2 (μ.restrict S)) (hg : MemLp g 2 (μ.restrict S)) :
    dist (hf.toLp f) (hg.toLp g) = l2BdryNorm S μ (f - g) := by
  rw [dist_eq_norm, norm_toLp_sub_eq_l2BdryNorm hf hg]
/-- The `Lp` norm of the difference of two embedded `L²(Ω)` functions equals `l2DomainNorm`. -/
theorem norm_toLp_sub_eq_l2DomainNorm {f g : Euc d → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    ‖hf.toLp f - hg.toLp g‖ = l2DomainNorm Ω (f - g) :=
  (norm_toLp_sub_eq_l2BdryNorm hf hg).trans (l2BdryNorm_volume_eq Ω _)
/-- The `Lp` distance between two embedded `L²(Ω)` functions equals `l2DomainNorm`. -/
theorem dist_toLp_eq_l2DomainNorm {f g : Euc d → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    dist (hf.toLp f) (hg.toLp g) = l2DomainNorm Ω (f - g) :=
  (dist_toLp_eq_l2BdryNorm hf hg).trans (l2BdryNorm_volume_eq Ω _)

private theorem exists_fin_l2_net {ℱ : Set (Euc d → ℝ)} {εs : ℝ} (hε : 0 < εs)
    (hℱ_ne : ℱ.Nonempty) (hℱ_lp : ∀ f ∈ ℱ, MemLp f 2 (μ.restrict S))
    (hℱ_cpt : IsCompact (l2Image S μ ℱ)) : ∃ (n : ℕ) (w : Fin n → Euc d → ℝ),
      1 ≤ n ∧ (∀ i, w i ∈ ℱ) ∧ ∀ f ∈ ℱ, ∃ i, l2BdryNorm S μ (f - w i) < εs := by
  classical
  let K := l2Image S μ ℱ
  obtain ⟨t, ht⟩ := hℱ_cpt.elim_finite_subcover (fun u : K ↦ Metric.ball u.1 εs)
    (fun _ ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩)
  obtain ⟨f₀, hf₀⟩ := hℱ_ne
  obtain ⟨u₀, hu₀_t, _⟩ := Set.mem_iUnion₂.mp (ht ⟨f₀, hf₀, hℱ_lp f₀ hf₀, rfl⟩)
  let e : t ≃ Fin t.card := t.equivFin; let pick : K → Euc d → ℝ := fun u ↦ Classical.choose u.2
  refine ⟨t.card, fun i ↦ pick (e.symm i).1, Finset.one_le_card.mpr ⟨u₀, hu₀_t⟩,
    fun i ↦ (Classical.choose_spec (e.symm i).1.2).1, fun f hf ↦ ?_⟩
  obtain ⟨u, hu_t, hball⟩ := Set.mem_iUnion₂.mp (ht ⟨f, hf, hℱ_lp f hf, rfl⟩)
  refine ⟨e ⟨u, hu_t⟩, ?_⟩; dsimp only
  rw [show (e.symm (e ⟨u, hu_t⟩)).1 = u from congrArg Subtype.val (e.symm_apply_apply ⟨u, hu_t⟩)]
  obtain ⟨hw_lp, hw_eq⟩ := (Classical.choose_spec u.2).2
  rw [← dist_toLp_eq_l2BdryNorm (hℱ_lp f hf) hw_lp, hw_eq]; exact Metric.mem_ball.mp hball

/-- Compactness of the `L²` images of nonempty data sets yields a finite `ε_s`-covering net
satisfying `IsDataNetCovered` with `1 ≤ J`. -/
theorem exists_finite_covering_net {ℱ 𝒯 𝒩 : Set (Euc d → ℝ)} {εs : ℝ} (hε : 0 < εs)
    (hℱ_ne : ℱ.Nonempty) (h𝒯_ne : 𝒯.Nonempty) (h𝒩_ne : 𝒩.Nonempty)
    (hℱ_lp : ∀ f ∈ ℱ, MemLp f 2 (volume.restrict Ω))
    (h𝒯_lp : ∀ θ ∈ 𝒯, MemLp θ 2 (volume.restrict Ω))
    (h𝒩_lp : ∀ η ∈ 𝒩, MemLp η 2 (μη.restrict Γη))
    (hℱ_cpt : IsCompact (l2Image Ω volume ℱ)) (h𝒯_cpt : IsCompact (l2Image Ω volume 𝒯))
    (h𝒩_cpt : IsCompact (l2Image Γη μη 𝒩)) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ W : Fin J → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ),
      IsDataNetCovered Ω Γη μη ℱ 𝒯 𝒩 W εs := by
  obtain ⟨n₁, w₁, hn₁, hw₁_mem, hw₁⟩ := exists_fin_l2_net hε hℱ_ne hℱ_lp hℱ_cpt
  obtain ⟨n₂, w₂, hn₂, hw₂_mem, hw₂⟩ := exists_fin_l2_net hε h𝒯_ne h𝒯_lp h𝒯_cpt
  obtain ⟨n₃, w₃, hn₃, hw₃_mem, hw₃⟩ := exists_fin_l2_net hε h𝒩_ne h𝒩_lp h𝒩_cpt
  let W : Fin (n₁ * (n₂ * n₃)) → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ) := fun j ↦
    let p₁ := finProdFinEquiv.symm j; let p₂ := finProdFinEquiv.symm p₁.2
    (w₁ p₁.1, w₂ p₂.1, w₃ p₂.2)
  refine ⟨n₁ * (n₂ * n₃), Nat.mul_pos hn₁ (Nat.mul_pos hn₂ hn₃), W, hε,
    fun j ↦ ⟨hw₁_mem _, hw₂_mem _, hw₃_mem _⟩, fun f hf θ hθ η hη ↦ ?_⟩
  obtain ⟨i₁, hi₁⟩ := hw₁ f hf; obtain ⟨i₂, hi₂⟩ := hw₂ θ hθ; obtain ⟨i₃, hi₃⟩ := hw₃ η hη
  refine ⟨finProdFinEquiv (i₁, finProdFinEquiv (i₂, i₃)), ?_⟩
  have hW : W (finProdFinEquiv (i₁, finProdFinEquiv (i₂, i₃))) = (w₁ i₁, w₂ i₂, w₃ i₃) := by
    simp only [W, Equiv.symm_apply_apply]
  rw [hW, ← l2BdryNorm_volume_eq, ← l2BdryNorm_volume_eq]; exact ⟨hi₁, hi₂, hi₃⟩
end CoveringTheorems

/-! ### Diagonal weight matrices and sensor-node quadrature bounds -/

section DiagWeights
variable {m : ℕ} (w : Fin m → ℝ)
/-- Diagonal square-root weight matrix `W_{1/2} = diag(√w_1, ..., √w_m)`. -/
def diagSqrtMatrix : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (w i)
/-- Definitional expansion of `diagSqrtMatrix`. -/
theorem diagSqrtMatrix_def : diagSqrtMatrix w = Matrix.diagonal fun i ↦ Real.sqrt (w i) := by rfl
/-- Entry evaluation of `diagSqrtMatrix`. -/
@[simp, grind =] theorem diagSqrtMatrix_apply (i j : Fin m) :
    diagSqrtMatrix w i j = if i = j then Real.sqrt (w i) else 0 := by
  simp [diagSqrtMatrix, Matrix.diagonal_apply]
/-- Matrix-vector action of `diagSqrtMatrix`. -/
theorem diagSqrtMatrix_mulVec (v : Fin m → ℝ) :
    diagSqrtMatrix w *ᵥ v = fun i ↦ Real.sqrt (w i) * v i := by
  ext i; simp [diagSqrtMatrix, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
/-- Diagonal inverse square-root weight matrix `W_{1/2}⁻¹ = diag((√w_1)⁻¹, ..., (√w_m)⁻¹)`. -/
def diagInvSqrtMatrix : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (w i))⁻¹
/-- Definitional expansion of `diagInvSqrtMatrix`. -/
theorem diagInvSqrtMatrix_def :
    diagInvSqrtMatrix w = Matrix.diagonal fun i ↦ (Real.sqrt (w i))⁻¹ := by rfl
/-- Entry evaluation of `diagInvSqrtMatrix`. -/
@[simp, grind =] theorem diagInvSqrtMatrix_apply (i j : Fin m) :
    diagInvSqrtMatrix w i j = if i = j then (Real.sqrt (w i))⁻¹ else 0 := by
  simp [diagInvSqrtMatrix, Matrix.diagonal_apply]
/-- Matrix-vector action of `diagInvSqrtMatrix`. -/
theorem diagInvSqrtMatrix_mulVec (v : Fin m → ℝ) :
    diagInvSqrtMatrix w *ᵥ v = fun i ↦ (Real.sqrt (w i))⁻¹ * v i := by
  ext i; simp [diagInvSqrtMatrix, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
/-- Left inverse identity `W_{1/2}⁻¹ * W_{1/2} = 1` for strictly positive weights. -/
theorem diagInvSqrtMatrix_mul_diagSqrtMatrix {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    diagInvSqrtMatrix w * diagSqrtMatrix w = 1 := by
  rw [diagInvSqrtMatrix_def, diagSqrtMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne'
/-- Right inverse identity `W_{1/2} * W_{1/2}⁻¹ = 1` for strictly positive weights. -/
theorem diagSqrtMatrix_mul_diagInvSqrtMatrix {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    diagSqrtMatrix w * diagInvSqrtMatrix w = 1 := by
  rw [diagSqrtMatrix_def, diagInvSqrtMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne'
/-- The inverse of `diagSqrtMatrix w` equals `diagInvSqrtMatrix w` for positive weights. -/
theorem inv_diagSqrtMatrix {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    (diagSqrtMatrix w)⁻¹ = diagInvSqrtMatrix w :=
  Matrix.inv_eq_left_inv (diagInvSqrtMatrix_mul_diagSqrtMatrix hw)
/-- Squared Euclidean norm of `diagSqrtMatrix w *ᵥ v` equals the weighted sum of squares. -/
theorem norm_diagSqrtMatrix_mulVec_sq {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (v : Euc m) :
    ‖WithLp.toLp 2 (diagSqrtMatrix w *ᵥ v.ofLp)‖ ^ 2 = ∑ i : Fin m, w i * (v i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, diagSqrtMatrix_mulVec, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (hw i)]
end DiagWeights

private theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have := Real.sq_sqrt ha; have := Real.sq_sqrt hb; have : 0 ≤ Real.sqrt a * Real.sqrt b := by
    positivity
  nlinarith

section SensorQuadrature
variable {d m k k' : ℕ} {S Ω Γη : Set (Euc d)} {μ μη : Measure (Euc d)}
  {nodes : Fin m → Euc d} {xNodes : Fin k → Euc d} {xbNodes : Fin k' → Euc d}
  {weights : Fin m → ℝ} {w : Fin k → ℝ} {wb : Fin k' → ℝ} {rate α α' : ℝ}
  {CQ CQhat CQbhat : (Euc d → ℝ) → ℝ} {g : Euc d → ℝ}
/-- Squared Euclidean norm of the weighted sample vector equals the quadrature sum. -/
theorem norm_diagSqrtMatrix_sampleVec_sq (hw : ∀ i, 0 ≤ weights i) (g : Euc d → ℝ) :
    ‖WithLp.toLp 2 (diagSqrtMatrix weights *ᵥ (sampleVec nodes g).ofLp)‖ ^ 2 =
      ∑ i : Fin m, weights i * (g (nodes i)) ^ 2 := by
  rw [norm_diagSqrtMatrix_mulVec_sq hw]; simp only [sampleVec_def, WithLp.ofLp_toLp]
/-- Sample vector Euclidean norm is bounded by `‖W_{1/2}⁻¹‖₂ * ‖W_{1/2} Ĝ‖₂`. -/
theorem norm_sampleVec_le_spectralNorm_diagInvSqrt_mul (hw : ∀ i, 0 < weights i) (g : Euc d → ℝ) :
    ‖sampleVec nodes g‖ ≤ Matrix.spectralNorm (diagInvSqrtMatrix weights) *
      ‖WithLp.toLp 2 (diagSqrtMatrix weights *ᵥ (sampleVec nodes g).ofLp)‖ := by
  have heq : sampleVec nodes g = (diagInvSqrtMatrix weights).toEuclideanLin
      (WithLp.toLp 2 (diagSqrtMatrix weights *ᵥ (sampleVec nodes g).ofLp)) := by
    ext i; change (sampleVec nodes g).ofLp i =
      (diagInvSqrtMatrix weights *ᵥ (diagSqrtMatrix weights *ᵥ (sampleVec nodes g).ofLp)) i
    rw [Matrix.mulVec_mulVec, diagInvSqrtMatrix_mul_diagSqrtMatrix hw, Matrix.one_mulVec]
  conv_lhs => rw [heq]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm (diagInvSqrtMatrix weights) _
/-- Weighted quadrature norm bound `‖W_{1/2} Ĝ‖₂ ≤ ‖g‖_{L²} + √(C_Q(g)) / m^(rate / 2)`. -/
theorem norm_diagSqrtMatrix_sampleVec_le_of_isSqQuadApprox [NeZero m]
    (hw : ∀ i, 0 ≤ weights i) (hg : MemLp g 2 (μ.restrict S))
    (hq : IsSqQuadApprox S μ nodes weights rate CQ g) :
    ‖WithLp.toLp 2 (diagSqrtMatrix weights *ᵥ (sampleVec nodes g).ofLp)‖ ≤
      l2BdryNorm S μ g + Real.sqrt (CQ g) / (m : ℝ) ^ (rate / 2) := by
  have hcq := cq_nonneg_of_isSqQuadApprox hq; have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsq : ‖WithLp.toLp 2 (diagSqrtMatrix weights *ᵥ (sampleVec nodes g).ofLp)‖ ^ 2 ≤
      (l2BdryNorm S μ g) ^ 2 + CQ g / (m : ℝ) ^ rate := by
    rw [norm_diagSqrtMatrix_sampleVec_sq hw g, sq_l2BdryNorm_eq_integral hg]
    exact isSqQuadApprox_sum_le hq
  have hdiv : Real.sqrt (CQ g / (m : ℝ) ^ rate) = Real.sqrt (CQ g) / (m : ℝ) ^ (rate / 2) := by
    rw [Real.sqrt_div hcq]; congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_nn, show rate * (1 / 2 : ℝ) = rate / 2 by ring]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (l2BdryNorm_nonneg S μ g), ← hdiv]
  exact (Real.sqrt_le_sqrt hsq).trans (sqrt_add_le_add_sqrt (sq_nonneg _) (by positivity))
/-- Quadrature-based Euclidean norm bound for sampled functions on a general measured set. -/
theorem norm_sampleVec_le_of_isSqQuadApprox [NeZero m] (hw : ∀ i, 0 < weights i)
    (hg : MemLp g 2 (μ.restrict S)) (hq : IsSqQuadApprox S μ nodes weights rate CQ g) :
    ‖sampleVec nodes g‖ ≤ Matrix.spectralNorm (diagInvSqrtMatrix weights) *
      (l2BdryNorm S μ g + Real.sqrt (CQ g) / (m : ℝ) ^ (rate / 2)) :=
  (norm_sampleVec_le_spectralNorm_diagInvSqrt_mul hw g).trans <| mul_le_mul_of_nonneg_left
    (norm_diagSqrtMatrix_sampleVec_le_of_isSqQuadApprox (fun i ↦ (hw i).le) hg hq)
    (Matrix.spectralNorm_nonneg _)
/-- Domain sensor-quadrature bound `‖Ĝ‖₂ ≤ ‖Ŵ_{1/2}⁻¹‖₂ (‖g‖_{L²(Ω)} + √Ĉ_Q(g) / k^(α / 2))`. -/
theorem norm_sampleVec_domain_le_of_isSqQuadApprox [NeZero k] (hw : ∀ i, 0 < w i)
    (hg : MemLp g 2 (volume.restrict Ω)) (hq : IsSqQuadApprox Ω volume xNodes w α CQhat g) :
    ‖sampleVec xNodes g‖ ≤ Matrix.spectralNorm (diagInvSqrtMatrix w) *
      (l2DomainNorm Ω g + Real.sqrt (CQhat g) / (k : ℝ) ^ (α / 2)) := by
  rw [← l2BdryNorm_volume_eq]; exact norm_sampleVec_le_of_isSqQuadApprox hw hg hq
/-- Boundary sensor-quadrature bound on `Γ_η` in terms of `l2BdryNorm` and `(k')^(α' / 2)`. -/
theorem norm_sampleVec_bdry_le_of_isSqQuadApprox [NeZero k'] (hwb : ∀ i, 0 < wb i)
    (hg : MemLp g 2 (μη.restrict Γη)) (hq : IsSqQuadApprox Γη μη xbNodes wb α' CQbhat g) :
    ‖sampleVec xbNodes g‖ ≤ Matrix.spectralNorm (diagInvSqrtMatrix wb) *
      (l2BdryNorm Γη μη g + Real.sqrt (CQbhat g) / (k' : ℝ) ^ (α' / 2)) :=
  norm_sampleVec_le_of_isSqQuadApprox hwb hg hq
end SensorQuadrature

/-! ### Generalization error theorem and numerical-vs-network corollary -/

section GenErrDefs
variable {d J k k' p : ℕ}
/-- Supremum quadrature error constant `sup_{f, f' ∈ ℱ} C_Q(f - f')` over pairwise differences. -/
def quadDiffConstSup (ℱ : Set (Euc d → ℝ)) (CQ : (Euc d → ℝ) → ℝ) : ℝ :=
  sSup {r | ∃ f ∈ ℱ, ∃ f' ∈ ℱ, CQ (f - f') = r}
/-- Definitional expansion of `quadDiffConstSup`. -/
theorem quadDiffConstSup_def (ℱ : Set (Euc d → ℝ)) (CQ : (Euc d → ℝ) → ℝ) :
    quadDiffConstSup ℱ CQ = sSup {r | ∃ f ∈ ℱ, ∃ f' ∈ ℱ, CQ (f - f') = r} := by rfl
/-- Any pairwise difference quadrature constant is bounded above by `quadDiffConstSup`. -/
theorem le_quadDiffConstSup {ℱ : Set (Euc d → ℝ)} {CQ : (Euc d → ℝ) → ℝ} {f f' : Euc d → ℝ}
    (hbdd : BddAbove {r | ∃ g ∈ ℱ, ∃ g' ∈ ℱ, CQ (g - g') = r}) (hf : f ∈ ℱ) (hf' : f' ∈ ℱ) :
    CQ (f - f') ≤ quadDiffConstSup ℱ CQ := le_csSup hbdd ⟨f, hf, f', hf', rfl⟩
/-- Nonnegativity of `quadDiffConstSup` on a nonempty set with nonnegative difference constants. -/
theorem quadDiffConstSup_nonneg {ℱ : Set (Euc d → ℝ)} {CQ : (Euc d → ℝ) → ℝ} (hne : ℱ.Nonempty)
    (hbdd : BddAbove {r | ∃ g ∈ ℱ, ∃ g' ∈ ℱ, CQ (g - g') = r})
    (hnn : ∀ f ∈ ℱ, ∀ f' ∈ ℱ, 0 ≤ CQ (f - f')) : 0 ≤ quadDiffConstSup ℱ CQ := by
  obtain ⟨f, hf⟩ := hne; exact (hnn f hf f hf).trans (le_quadDiffConstSup hbdd hf hf)
/-- Combined stability constant `\bar{C}_S` entering the generalization error bound. -/
def genErrStabConst (Cstab ChatStab : ℝ) (w : Fin k → ℝ) (wb : Fin k' → ℝ) : ℝ :=
  3 * Cstab + ChatStab *
    (2 * Matrix.spectralNorm (diagInvSqrtMatrix w) + Matrix.spectralNorm (diagInvSqrtMatrix wb))
/-- Definitional expansion of `genErrStabConst`. -/
theorem genErrStabConst_def (Cstab ChatStab : ℝ) (w : Fin k → ℝ) (wb : Fin k' → ℝ) :
    genErrStabConst Cstab ChatStab w wb = 3 * Cstab + ChatStab *
      (2 * Matrix.spectralNorm (diagInvSqrtMatrix w) +
        Matrix.spectralNorm (diagInvSqrtMatrix wb)) := by rfl
/-- Nonnegativity of `genErrStabConst` for nonnegative stability constants. -/
theorem genErrStabConst_nonneg {Cstab ChatStab : ℝ} {w : Fin k → ℝ} {wb : Fin k' → ℝ}
    (hC : 0 ≤ Cstab) (hChat : 0 ≤ ChatStab) : 0 ≤ genErrStabConst Cstab ChatStab w wb := by
  rw [genErrStabConst_def]
  have := Matrix.spectralNorm_nonneg (diagInvSqrtMatrix w)
  have := Matrix.spectralNorm_nonneg (diagInvSqrtMatrix wb); nlinarith

section QuadConst
variable [NeZero J] (ChatStab : ℝ) (w : Fin k → ℝ) (wb : Fin k' → ℝ)
  (CQhat CQbhat CQ : (Euc d → ℝ) → ℝ) (ℱ 𝒯 𝒩 : Set (Euc d → ℝ))
  (W : Fin J → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ))
  (ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ))
  (M : VarMiON d k k' p) (xNodes : Fin k → Euc d) (xbNodes : Fin k' → Euc d)
/-- Combined quadrature constant `\bar{C}_Q` entering the generalization error bound. -/
def genErrQuadConst : ℝ :=
  max (ChatStab * Matrix.spectralNorm (diagInvSqrtMatrix w) *
        (Real.sqrt (quadDiffConstSup ℱ CQhat) + Real.sqrt (quadDiffConstSup 𝒯 CQhat)))
    (max (ChatStab * Matrix.spectralNorm (diagInvSqrtMatrix wb) *
            Real.sqrt (quadDiffConstSup 𝒩 CQbhat))
      (Real.sqrt (trainQuadConstMax W ShP M xNodes xbNodes CQ)))
/-- Definitional expansion of `genErrQuadConst`. -/
theorem genErrQuadConst_def :
    genErrQuadConst ChatStab w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes =
      max (ChatStab * Matrix.spectralNorm (diagInvSqrtMatrix w) *
            (Real.sqrt (quadDiffConstSup ℱ CQhat) + Real.sqrt (quadDiffConstSup 𝒯 CQhat)))
        (max (ChatStab * Matrix.spectralNorm (diagInvSqrtMatrix wb) *
                Real.sqrt (quadDiffConstSup 𝒩 CQbhat))
          (Real.sqrt (trainQuadConstMax W ShP M xNodes xbNodes CQ))) := by rfl
/-- Nonnegativity of `genErrQuadConst`. -/
theorem genErrQuadConst_nonneg :
    0 ≤ genErrQuadConst ChatStab w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes :=
  le_max_of_le_right (le_max_of_le_right (Real.sqrt_nonneg _))
end QuadConst
end GenErrDefs

private theorem norm_sampleVec_sub_le_quadSup {d m : ℕ} [NeZero m] {S : Set (Euc d)}
    {μ : Measure (Euc d)} {nodes : Fin m → Euc d} {weights : Fin m → ℝ} {rate εs : ℝ}
    {CQ : (Euc d → ℝ) → ℝ} {ℱ : Set (Euc d → ℝ)} {f g : Euc d → ℝ}
    (hw : ∀ i, 0 < weights i) (hf : f ∈ ℱ) (hg : g ∈ ℱ)
    (hf_lp : MemLp f 2 (μ.restrict S)) (hg_lp : MemLp g 2 (μ.restrict S))
    (hdist : l2BdryNorm S μ (f - g) < εs) (hq : IsSqQuadApprox S μ nodes weights rate CQ (f - g))
    (hbdd : BddAbove {r | ∃ u ∈ ℱ, ∃ v ∈ ℱ, CQ (u - v) = r}) :
    ‖sampleVec nodes f - sampleVec nodes g‖ ≤ Matrix.spectralNorm (diagInvSqrtMatrix weights) *
      (εs + Real.sqrt (quadDiffConstSup ℱ CQ) / (m : ℝ) ^ (rate / 2)) := by
  rw [← sampleVec_sub]
  refine (norm_sampleVec_le_of_isSqQuadApprox hw (hf_lp.sub hg_lp) hq).trans <|
    mul_le_mul_of_nonneg_left (add_le_add hdist.le <| div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (le_quadDiffConstSup hbdd hf hg)) (by positivity))
      (Matrix.spectralNorm_nonneg _)

section GenErrTheorems
variable {d J k k' p L : ℕ} [NeZero J] [NeZero k] [NeZero k'] [NeZero L]
  {Ω Γη : Set (Euc d)} {μη : Measure (Euc d)} {ℱ 𝒯 𝒩 : Set (Euc d → ℝ)}
  {S ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ)} {M : VarMiON d k k' p}
  {xNodes : Fin k → Euc d} {xbNodes : Fin k' → Euc d} {outNodes : Fin L → Euc d}
  {outWeights : Fin L → ℝ} {W : Fin J → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ)}
  {Ch : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ} {CQ CQhat CQbhat : (Euc d → ℝ) → ℝ}
  {w : Fin k → ℝ} {wb : Fin k' → ℝ} {Cstab εh εs εt CF CT CN CA CAtilde Cτ LD α α' γ : ℝ}
  {θ₀ : Euc d → ℝ}
  (hstab : IsSolOpStable Ω Γη μη ℱ 𝒯 𝒩 S Cstab) (hnum : IsNumApproxBounded Ω ℱ 𝒯 𝒩 S ShP Ch εh)
  (hcov : IsDataNetCovered Ω Γη μη ℱ 𝒯 𝒩 W εs)
  (htrain : IsEpsTrained outNodes outWeights W ShP M xNodes xbNodes εt)
  (hout_w : ∀ l, 0 ≤ outWeights l)
  (hquad_out : ∀ j : Fin J, IsSqQuadApprox Ω volume outNodes outWeights γ CQ
    (ShP (W j).1 (W j).2.1 (W j).2.2 - M.evalSensed xNodes xbNodes (W j).1 (W j).2.1 (W j).2.2))
  (hbnd : IsDataLinftyBounded Ω Γη μη ℱ 𝒯 𝒩 CF CT CN)
  (hΩ : IsOpen Ω) (hpos : IsRelOpenPosMeasure Γη μη) (hΓ : MeasurableSet Γη)
  (hx : ∀ i, xNodes i ∈ Ω) (hxb : ∀ i, xbNodes i ∈ Γη) (hθ₀ : θ₀ ∈ 𝒯)
  (hℱ_cont : ∀ f ∈ ℱ, ContinuousOn f Ω) (h𝒯_cont : ∀ θ ∈ 𝒯, ContinuousOn θ (closure Ω))
  (h𝒩_cont : ∀ η ∈ 𝒩, ContinuousOn η Γη)
  (hD : IsBranchDLipschitz M (sampleVec xNodes '' 𝒯) LD) (hnet : IsVarMiONBounded Ω M CA CAtilde Cτ)
  (hτ : ∀ i, MemLp (M.trunk i) 2 (volume.restrict Ω)) (hw : ∀ i, 0 < w i) (hwb : ∀ i, 0 < wb i)
  (hquad_f : ∀ f ∈ ℱ, ∀ f' ∈ ℱ, IsSqQuadApprox Ω volume xNodes w α CQhat (f - f'))
  (hquad_θ : ∀ θ ∈ 𝒯, ∀ θ' ∈ 𝒯, IsSqQuadApprox Ω volume xNodes w α CQhat (θ - θ'))
  (hquad_η : ∀ η ∈ 𝒩, ∀ η' ∈ 𝒩, IsSqQuadApprox Γη μη xbNodes wb α' CQbhat (η - η'))
  (hbdd_f : BddAbove {r | ∃ f ∈ ℱ, ∃ f' ∈ ℱ, CQhat (f - f') = r})
  (hbdd_θ : BddAbove {r | ∃ θ ∈ 𝒯, ∃ θ' ∈ 𝒯, CQhat (θ - θ') = r})
  (hbdd_η : BddAbove {r | ∃ η ∈ 𝒩, ∃ η' ∈ 𝒩, CQbhat (η - η') = r})
  (hℱ_lp : ∀ f ∈ ℱ, MemLp f 2 (volume.restrict Ω))
  (h𝒯_lp : ∀ θ ∈ 𝒯, MemLp θ 2 (volume.restrict Ω))
  (h𝒩_lp : ∀ η ∈ 𝒩, MemLp η 2 (μη.restrict Γη))
  (hS_lp : ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, MemLp (S f θ η) 2 (volume.restrict Ω))
include hstab hnum hcov htrain hout_w hquad_out hbnd hΩ hpos hΓ hx hxb hθ₀ hℱ_cont h𝒯_cont
  h𝒩_cont hD hnet hτ hw hwb hquad_f hquad_θ hquad_η hbdd_f hbdd_θ hbdd_η hℱ_lp h𝒯_lp h𝒩_lp hS_lp

/-- Generalization error estimate for a trained VarMiON combining solution-operator stability,
numerical approximation accuracy, `ε_s`-net coverage, `ε_t`-training, VarMiON stability, and
sensor/output quadrature accuracy. -/
theorem varmion_generalization_error
    (hShP_lp : ∀ j : Fin J, MemLp (ShP (W j).1 (W j).2.1 (W j).2.2) 2 (volume.restrict Ω)) :
    ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩,
      genError Ω S M xNodes xbNodes f θ η ≤ numErrConstTrain W Ch * εh +
        genErrStabConst Cstab
          (varmionStabConst M (sampleVec xNodes θ₀) CA CAtilde Cτ LD CF CT CN) w wb * εs +
        Real.sqrt εt +
        genErrQuadConst (varmionStabConst M (sampleVec xNodes θ₀) CA CAtilde Cτ LD CF CT CN)
          w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes *
          (1 / (k : ℝ) ^ (α / 2) + 1 / (k' : ℝ) ^ (α' / 2) + 1 / (L : ℝ) ^ (γ / 2)) := by
  intro f hf θ hθ η hη
  obtain ⟨hCstab_nn, hstab_le⟩ := (isSolOpStable_iff ..).mp hstab
  obtain ⟨hCA_nn, _, hCτ_nn, _, _, _⟩ := (isVarMiONBounded_iff ..).mp hnet
  obtain ⟨hLD_nn, _⟩ := (isBranchDLipschitz_iff ..).mp hD
  obtain ⟨_, hCT_nn, _, _, _, _⟩ := (isDataLinftyBounded_iff ..).mp hbnd
  obtain ⟨j, hfj_lt, hθj_lt, hηj_lt⟩ := hcov.2.2 f hf θ hθ η hη
  obtain ⟨hfj_mem, hθj_mem, hηj_mem⟩ := hcov.2.1 j
  set fj := (W j).1; set θj := (W j).2.1; set ηj := (W j).2.2
  set Chat := varmionStabConst M (sampleVec xNodes θ₀) CA CAtilde Cτ LD CF CT CN
  set Qbar := genErrQuadConst Chat w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes
  set nw := Matrix.spectralNorm (diagInvSqrtMatrix w)
  set nwb := Matrix.spectralNorm (diagInvSqrtMatrix wb)
  set sf := Real.sqrt (quadDiffConstSup ℱ CQhat); set sθ := Real.sqrt (quadDiffConstSup 𝒯 CQhat)
  set sη := Real.sqrt (quadDiffConstSup 𝒩 CQbhat)
  have hChat_nn : 0 ≤ Chat := varmionStabConst_nonneg hCA_nn hCτ_nn hLD_nn hCT_nn
  have hbreak := genError_le_breakup (hS_lp f hf θ hθ η hη) (hS_lp fj hfj_mem θj hθj_mem ηj hηj_mem)
    (hShP_lp j) (M.memLp_evalSensed hτ xNodes xbNodes fj θj ηj)
    (M.memLp_evalSensed hτ xNodes xbNodes f θ η)
  have hterm1 : solOpPerturb Ω S f θ η fj θj ηj ≤ 3 * Cstab * εs := by
    have := hstab_le f hf θ hθ η hη fj hfj_mem θj hθj_mem ηj hηj_mem
    have := mul_le_mul_of_nonneg_left (show l2DomainNorm Ω (f - fj) + l2DomainNorm Ω (θ - θj) +
      l2BdryNorm Γη μη (η - ηj) ≤ 3 * εs by linarith) hCstab_nn; linarith
  have hterm2 := (numApproxError_train_lt hnum hfj_mem hθj_mem hηj_mem).le
  have hterm3 := numNetError_train_le_epsTrained htrain hout_w
    ((hShP_lp j).sub (M.memLp_evalSensed hτ xNodes xbNodes fj θj ηj)) (hquad_out j)
  have hvstab := varmion_stability hbnd hΩ hpos hΓ hx hxb hℱ_cont h𝒯_cont h𝒩_cont hθ₀ hD hnet hτ
    f hf θ hθ η hη fj hfj_mem θj hθj_mem ηj hηj_mem
  rw [netOpPerturb_comm] at hvstab
  have hF_diff := norm_sampleVec_sub_le_quadSup hw hf hfj_mem (hℱ_lp f hf) (hℱ_lp fj hfj_mem)
    (by rwa [l2BdryNorm_volume_eq]) (hquad_f f hf fj hfj_mem) hbdd_f
  have hT_diff := norm_sampleVec_sub_le_quadSup hw hθ hθj_mem (h𝒯_lp θ hθ) (h𝒯_lp θj hθj_mem)
    (by rwa [l2BdryNorm_volume_eq]) (hquad_θ θ hθ θj hθj_mem) hbdd_θ
  have hN_diff := norm_sampleVec_sub_le_quadSup hwb hη hηj_mem (h𝒩_lp η hη) (h𝒩_lp ηj hηj_mem)
    hηj_lt (hquad_η η hη ηj hηj_mem) hbdd_η
  have hterm4 := (hvstab.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hF_diff hT_diff) hN_diff) hChat_nn)).trans_eq (by ring :
      Chat * (nw * (εs + sf / (k : ℝ) ^ (α / 2)) + nw * (εs + sθ / (k : ℝ) ^ (α / 2)) +
        nwb * (εs + sη / (k' : ℝ) ^ (α' / 2))) = Chat * (2 * nw + nwb) * εs +
      Chat * nw * (sf + sθ) * (1 / (k : ℝ) ^ (α / 2)) +
      Chat * nwb * sη * (1 / (k' : ℝ) ^ (α' / 2)))
  have hq1 : Chat * nw * (sf + sθ) * (1 / (k : ℝ) ^ (α / 2)) ≤ Qbar * (1 / (k : ℝ) ^ (α / 2)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hq2 : Chat * nwb * sη * (1 / (k' : ℝ) ^ (α' / 2)) ≤ Qbar * (1 / (k' : ℝ) ^ (α' / 2)) :=
    mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (by positivity)
  have hq3 : Real.sqrt (trainQuadConstMax W ShP M xNodes xbNodes CQ) / (L : ℝ) ^ (γ / 2) ≤
      Qbar * (1 / (L : ℝ) ^ (γ / 2)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (by positivity)
  rw [genErrStabConst_def]; linarith

/-- Corollary bounding the solver-vs-network `L²(Ω)` error `numNetError` over `ℱ × 𝒯 × 𝒩`. -/
theorem varmion_num_net_generalization_error
    (hbdd_Ch : BddAbove {r | ∃ f ∈ ℱ, ∃ θ ∈ 𝒯, ∃ η ∈ 𝒩, Ch f θ η = r})
    (hShP_lp : ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, MemLp (ShP f θ η) 2 (volume.restrict Ω)) :
    ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩,
      numNetError Ω ShP M xNodes xbNodes f θ η ≤ 2 * numErrConstSpace ℱ 𝒯 𝒩 Ch * εh +
        genErrStabConst Cstab
          (varmionStabConst M (sampleVec xNodes θ₀) CA CAtilde Cτ LD CF CT CN) w wb * εs +
        Real.sqrt εt +
        genErrQuadConst (varmionStabConst M (sampleVec xNodes θ₀) CA CAtilde Cτ LD CF CT CN)
          w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes *
          (1 / (k : ℝ) ^ (α / 2) + 1 / (k' : ℝ) ^ (α' / 2) + 1 / (L : ℝ) ^ (γ / 2)) := by
  intro f hf θ hθ η hη
  obtain ⟨hεh_pos, hnum_lt⟩ := (isNumApproxBounded_iff ..).mp hnum
  have hgen := varmion_generalization_error hstab hnum hcov htrain hout_w hquad_out hbnd hΩ hpos hΓ
    hx hxb hθ₀ hℱ_cont h𝒯_cont h𝒩_cont hD hnet hτ hw hwb hquad_f hquad_θ hquad_η hbdd_f hbdd_θ
    hbdd_η hℱ_lp h𝒯_lp h𝒩_lp hS_lp
    (fun j ↦ hShP_lp _ (hcov.2.1 j).1 _ (hcov.2.1 j).2.1 _ (hcov.2.1 j).2.2) f hf θ hθ η hη
  have htri : numNetError Ω ShP M xNodes xbNodes f θ η ≤
      numApproxError Ω S ShP f θ η + genError Ω S M xNodes xbNodes f θ η := by
    rw [numNetError_def, numApproxError_def, genError_def, l2DomainNorm_sub_comm Ω (S f θ η)]
    exact l2DomainNorm_sub_le_of_memLp (hShP_lp f hf θ hθ η hη) (hS_lp f hf θ hθ η hη)
      (M.memLp_evalSensed hτ xNodes xbNodes f θ η)
  have hnum_le := (hnum_lt f hf θ hθ η hη).le.trans
    (mul_le_mul_of_nonneg_right (le_numErrConstSpace hbdd_Ch hf hθ hη) hεh_pos.le)
  have htrain_le := mul_le_mul_of_nonneg_right
    (numErrConstTrain_le_numErrConstSpace hcov.2.1 hbdd_Ch) hεh_pos.le
  linarith
end GenErrTheorems

/-! ### Structural estimates for inverse Galerkin stiffness approximation -/

section StructuralDefs
variable {d k k' p q J : ℕ}
section BasisMats
variable (xNodes : Fin k → Euc d) (outNodes : Fin q → Euc d) (Φ : Fin q → Euc d → ℝ)
  (τ : Fin p → Euc d → ℝ)
/-- Sensor-node basis collocation matrix `\hat{V}_{ij} = \phi_j(\hat{x}_i)`. -/
def sensorBasisMatrix : Matrix (Fin k) (Fin q) ℝ := Matrix.of fun i j ↦ Φ j (xNodes i)
/-- Definitional expansion of `sensorBasisMatrix`. -/
theorem sensorBasisMatrix_def :
    sensorBasisMatrix xNodes Φ = Matrix.of fun i j ↦ Φ j (xNodes i) := by rfl
/-- Entry evaluation of `sensorBasisMatrix`. -/
@[simp, grind =] theorem sensorBasisMatrix_apply (i : Fin k) (j : Fin q) :
    sensorBasisMatrix xNodes Φ i j = Φ j (xNodes i) := by rfl
/-- Output-node basis collocation matrix `V_{ij} = \phi_j(x_i)`. -/
def outBasisMatrix : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j ↦ Φ j (outNodes i)
/-- Definitional expansion of `outBasisMatrix`. -/
theorem outBasisMatrix_def :
    outBasisMatrix outNodes Φ = Matrix.of fun i j ↦ Φ j (outNodes i) := by rfl
/-- Entry evaluation of `outBasisMatrix`. -/
@[simp, grind =] theorem outBasisMatrix_apply (i j : Fin q) :
    outBasisMatrix outNodes Φ i j = Φ j (outNodes i) := by rfl
/-- Output-node trunk evaluation matrix `T_{ij} = \tau_j(x_i)`. -/
def outTrunkMatrix : Matrix (Fin q) (Fin p) ℝ := Matrix.of fun i j ↦ τ j (outNodes i)
/-- Definitional expansion of `outTrunkMatrix`. -/
theorem outTrunkMatrix_def :
    outTrunkMatrix outNodes τ = Matrix.of fun i j ↦ τ j (outNodes i) := by rfl
/-- Entry evaluation of `outTrunkMatrix`. -/
@[simp, grind =] theorem outTrunkMatrix_apply (i : Fin q) (j : Fin p) :
    outTrunkMatrix outNodes τ i j = τ j (outNodes i) := by rfl
end BasisMats

/-- VarMiON-induced approximation `Q(\hat{\Theta}) = V⁻¹ T D(\hat{\Theta}) A \hat{V} M⁻¹` to the
inverse Galerkin stiffness matrix `K(\theta^h)⁻¹`. -/
def coarseStiffnessInvApprox (M : VarMiON d k k' p) (xNodes : Fin k → Euc d)
    (outNodes : Fin q → Euc d) (Φ : Fin q → Euc d → ℝ) (Ω : Set (Euc d)) (Thhat : Euc k) :
    Matrix (Fin q) (Fin q) ℝ :=
  (outBasisMatrix outNodes Φ)⁻¹ * outTrunkMatrix outNodes M.trunk * M.branchD Thhat * M.branchA *
    sensorBasisMatrix xNodes Φ * (massMatrix Ω Φ)⁻¹
/-- Definitional expansion of `coarseStiffnessInvApprox`. -/
theorem coarseStiffnessInvApprox_def (M : VarMiON d k k' p) (xNodes : Fin k → Euc d)
    (outNodes : Fin q → Euc d) (Φ : Fin q → Euc d → ℝ) (Ω : Set (Euc d)) (Thhat : Euc k) :
    coarseStiffnessInvApprox M xNodes outNodes Φ Ω Thhat =
      (outBasisMatrix outNodes Φ)⁻¹ * outTrunkMatrix outNodes M.trunk * M.branchD Thhat *
        M.branchA * sensorBasisMatrix xNodes Φ * (massMatrix Ω Φ)⁻¹ := by rfl

section ResQuadConst
variable (ℱ 𝒯 𝒩 : Set (Euc d → ℝ)) (ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ))
  (M : VarMiON d k k' p) (xNodes : Fin k → Euc d) (xbNodes : Fin k' → Euc d) (CQ : (Euc d → ℝ) → ℝ)
/-- Supremum output quadrature constant over discrete-vs-network residuals on `ℱ × 𝒯 × 𝒩`. -/
def resQuadConstSup : ℝ :=
  sSup {r | ∃ f ∈ ℱ, ∃ θ ∈ 𝒯, ∃ η ∈ 𝒩, CQ (ShP f θ η - M.evalSensed xNodes xbNodes f θ η) = r}
/-- Definitional expansion of `resQuadConstSup`. -/
theorem resQuadConstSup_def : resQuadConstSup ℱ 𝒯 𝒩 ShP M xNodes xbNodes CQ =
    sSup {r | ∃ f ∈ ℱ, ∃ θ ∈ 𝒯, ∃ η ∈ 𝒩,
      CQ (ShP f θ η - M.evalSensed xNodes xbNodes f θ η) = r} := by rfl
end ResQuadConst

/-- Any residual quadrature constant on `ℱ × 𝒯 × 𝒩` is bounded above by `resQuadConstSup`. -/
theorem le_resQuadConstSup {ℱ 𝒯 𝒩 : Set (Euc d → ℝ)}
    {ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ)} {M : VarMiON d k k' p}
    {xNodes : Fin k → Euc d} {xbNodes : Fin k' → Euc d} {CQ : (Euc d → ℝ) → ℝ} {f θ η : Euc d → ℝ}
    (hbdd : BddAbove {r | ∃ f' ∈ ℱ, ∃ θ' ∈ 𝒯, ∃ η' ∈ 𝒩,
      CQ (ShP f' θ' η' - M.evalSensed xNodes xbNodes f' θ' η') = r})
    (hf : f ∈ ℱ) (hθ : θ ∈ 𝒯) (hη : η ∈ 𝒩) :
    CQ (ShP f θ η - M.evalSensed xNodes xbNodes f θ η) ≤
      resQuadConstSup ℱ 𝒯 𝒩 ShP M xNodes xbNodes CQ := le_csSup hbdd ⟨f, hf, θ, hθ, η, hη, rfl⟩

section TildeQuad
variable [NeZero J] (ChatStab : ℝ) (w : Fin k → ℝ) (wb : Fin k' → ℝ)
  (CQhat CQbhat CQ : (Euc d → ℝ) → ℝ) (ℱ 𝒯 𝒩 : Set (Euc d → ℝ))
  (W : Fin J → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ))
  (ShP : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ))
  (M : VarMiON d k k' p) (xNodes : Fin k → Euc d) (xbNodes : Fin k' → Euc d)
/-- Combined structural quadrature constant `\widetilde{C}_Q = \bar{C}_Q + √C_{Q,h}`. -/
def tildeQuadConst : ℝ :=
  genErrQuadConst ChatStab w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes +
    Real.sqrt (resQuadConstSup ℱ 𝒯 𝒩 ShP M xNodes xbNodes CQ)
/-- Definitional expansion of `tildeQuadConst`. -/
theorem tildeQuadConst_def :
    tildeQuadConst ChatStab w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes =
      genErrQuadConst ChatStab w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes +
        Real.sqrt (resQuadConstSup ℱ 𝒯 𝒩 ShP M xNodes xbNodes CQ) := by rfl
/-- Nonnegativity of `tildeQuadConst`. -/
theorem tildeQuadConst_nonneg :
    0 ≤ tildeQuadConst ChatStab w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes :=
  add_nonneg (genErrQuadConst_nonneg ChatStab w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes)
    (Real.sqrt_nonneg _)
end TildeQuad
end StructuralDefs

section StructuralTheorems
variable {d k k' p q q' J : ℕ} {Ω Γη : Set (Euc d)} {μη : Measure (Euc d)}
  {a : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ} {Φ : Fin q → Euc d → ℝ} {R : Fin q' ↪ Fin q}
  {M : VarMiON d k k' p} {xNodes : Fin k → Euc d} {xbNodes : Fin k' → Euc d}
  {outNodes : Fin q → Euc d}
/-- Nodal evaluation of `galerkinDiscreteSol` at `basisComb Φ F` with zero boundary data equals
`V *ᵥ (K(θ^h)⁻¹ *ᵥ (M *ᵥ F))`. -/
theorem sampleVec_galerkinDiscreteSol_basisComb_zero_bdry (hM : IsUnit (massMatrix Ω Φ))
    (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω)) (F : Fin q → ℝ) {θh : Euc d → ℝ}
    (hθ : θh ∈ discreteSpace Φ) :
    (sampleVec outNodes (galerkinDiscreteSol Ω Γη μη a Φ R (basisComb Φ F) θh 0)).ofLp =
      outBasisMatrix outNodes Φ *ᵥ ((stiffnessMatrix a Φ θh)⁻¹ *ᵥ (massMatrix Ω Φ *ᵥ F)) := by
  rw [galerkinDiscreteSol_basisComb hM hΦ F hθ 0, bdryProjCoeffs_zero,
    discreteSolFromCoeffs_def, discreteSolCoeffs_zero_bdry, discreteBulkCoeff_def,
    sampleVec_basisComb, outBasisMatrix_def]
/-- Nodal evaluation of `M.evalSensed` at `basisComb Φ F` with zero boundary data equals
`T *ᵥ ((D(Θ̂) * A) *ᵥ (V̂ *ᵥ F))`. -/
theorem sampleVec_evalSensed_basisComb_zero_bdry (F : Fin q → ℝ) (θh : Euc d → ℝ) :
    (sampleVec outNodes (M.evalSensed xNodes xbNodes (basisComb Φ F) θh 0)).ofLp =
      outTrunkMatrix outNodes M.trunk *ᵥ
        ((M.branchD (sampleVec xNodes θh) * M.branchA) *ᵥ (sensorBasisMatrix xNodes Φ *ᵥ F)) := by
  rw [M.evalSensed_def, sampleVec_zero, M.sampleVec_eval_zero_bdry, sampleVec_basisComb,
    outTrunkMatrix_def, sensorBasisMatrix_def]
/-- Algebraic residual identity equating the weighted output-node error norm to the action of
`W_{1/2} V (K(θ^h)⁻¹ - Q(Θ̂)) M` on the forcing coordinate vector `F`. -/
theorem norm_diagSqrt_mulVec_sub_eq (hV : IsUnit (outBasisMatrix outNodes Φ))
    (hM : IsUnit (massMatrix Ω Φ)) (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω))
    {θh : Euc d → ℝ} (hθ : θh ∈ discreteSpace Φ) (w : Fin q → ℝ) (F : Fin q → ℝ) :
    ‖WithLp.toLp 2 (diagSqrtMatrix w *ᵥ
      (sampleVec outNodes (galerkinDiscreteSol Ω Γη μη a Φ R (basisComb Φ F) θh 0 -
        M.evalSensed xNodes xbNodes (basisComb Φ F) θh 0)).ofLp)‖ =
      ‖(diagSqrtMatrix w * outBasisMatrix outNodes Φ *
        ((stiffnessMatrix a Φ θh)⁻¹ -
          coarseStiffnessInvApprox M xNodes outNodes Φ Ω (sampleVec xNodes θh)) *
        massMatrix Ω Φ).toEuclideanLin (WithLp.toLp 2 F)‖ := by
  set V := outBasisMatrix outNodes Φ; set Mmat := massMatrix Ω Φ
  set Kinv := (stiffnessMatrix a Φ θh)⁻¹; set T := outTrunkMatrix outNodes M.trunk
  set D := M.branchD (sampleVec xNodes θh); set Vh := sensorBasisMatrix xNodes Φ
  have hmat : V * (Kinv - coarseStiffnessInvApprox M xNodes outNodes Φ Ω (sampleVec xNodes θh)) *
      Mmat = V * Kinv * Mmat - T * D * M.branchA * Vh := by
    rw [Matrix.mul_sub, Matrix.sub_mul, coarseStiffnessInvApprox_def]; congr 1
    calc V * (V⁻¹ * T * D * M.branchA * Vh * Mmat⁻¹) * Mmat
        = (V * V⁻¹) * (T * D * M.branchA * Vh) * (Mmat⁻¹ * Mmat) := by simp only [Matrix.mul_assoc]
      _ = T * D * M.branchA * Vh := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV),
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
            Matrix.one_mul, Matrix.mul_one]
  congr 1; ext i
  change (diagSqrtMatrix w *ᵥ
      (sampleVec outNodes (galerkinDiscreteSol Ω Γη μη a Φ R (basisComb Φ F) θh 0 -
        M.evalSensed xNodes xbNodes (basisComb Φ F) θh 0)).ofLp) i =
    ((diagSqrtMatrix w * V *
      (Kinv - coarseStiffnessInvApprox M xNodes outNodes Φ Ω (sampleVec xNodes θh)) * Mmat) *ᵥ F) i
  rw [sampleVec_sub, WithLp.ofLp_sub, sampleVec_galerkinDiscreteSol_basisComb_zero_bdry hM hΦ F hθ,
    sampleVec_evalSensed_basisComb_zero_bdry F θh, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.sub_mulVec, ← hmat,
    Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
/-- Spectral-norm lifting: a uniform bound on `W_{1/2} V E M` lifts to `E` via the spectral norms
of `W_{1/2}⁻¹`, `V⁻¹`, and `M⁻¹`. -/
theorem spectralNorm_le_of_mul_bound {w : Fin q → ℝ} {V E Mmat : Matrix (Fin q) (Fin q) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i, 0 < w i) (hV : IsUnit V) (hM : IsUnit Mmat)
    (hbound : ∀ F : Euc q, ‖(diagSqrtMatrix w * V * E * Mmat).toEuclideanLin F‖ ≤ B * ‖F‖) :
    Matrix.spectralNorm E ≤ B * Matrix.spectralNorm (diagInvSqrtMatrix w) *
      Matrix.spectralNorm V⁻¹ * Matrix.spectralNorm Mmat⁻¹ := by
  set S := diagSqrtMatrix w * V * E * Mmat; set Winv := diagInvSqrtMatrix w
  have hS : Matrix.spectralNorm S ≤ B := (Matrix.spectralNorm_le_iff hB).mpr hbound
  have hE : E = V⁻¹ * Winv * S * Mmat⁻¹ := by
    calc E = (V⁻¹ * V) * E * (Mmat * Mmat⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV),
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
            Matrix.one_mul, Matrix.mul_one]
      _ = V⁻¹ * ((Winv * diagSqrtMatrix w) * V * E * Mmat) * Mmat⁻¹ := by
          rw [diagInvSqrtMatrix_mul_diagSqrtMatrix hw]; simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = V⁻¹ * Winv * S * Mmat⁻¹ := by simp only [S, Matrix.mul_assoc]
  have h1 : Matrix.spectralNorm E ≤ Matrix.spectralNorm V⁻¹ * Matrix.spectralNorm Winv *
      Matrix.spectralNorm S * Matrix.spectralNorm Mmat⁻¹ := by
    rw [hE]
    refine (Matrix.spectralNorm_mul_le (V⁻¹ * Winv * S) Mmat⁻¹).trans <|
      mul_le_mul_of_nonneg_right ((Matrix.spectralNorm_mul_le (V⁻¹ * Winv) S).trans <|
        mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le V⁻¹ Winv)
          (Matrix.spectralNorm_nonneg _)) (Matrix.spectralNorm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS
    (mul_nonneg (Matrix.spectralNorm_nonneg V⁻¹) (Matrix.spectralNorm_nonneg Winv)))
    (Matrix.spectralNorm_nonneg Mmat⁻¹)
  linarith

private theorem forall_mul_bound_of_unit_sphere {A : Matrix (Fin q) (Fin q) ℝ} {B : ℝ}
    (hunit : ∀ F : Euc q, ‖F‖ = 1 → ‖A.toEuclideanLin F‖ ≤ B) :
    ∀ F : Euc q, ‖A.toEuclideanLin F‖ ≤ B * ‖F‖ := by
  intro F; by_cases hF : F = 0
  · simp [hF]
  · have hpos : 0 < ‖F‖ := norm_pos_iff.mpr hF
    have hb := hunit (‖F‖⁻¹ • F) (by simp [norm_smul, inv_mul_cancel₀ hpos.ne'])
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_le_iff₀ hpos] at hb; linarith

/-- Structural approximation bound on `‖K(θ^h)⁻¹ - Q(Θ̂)‖₂` for a trained VarMiON when the number
of output nodes equals the discrete basis dimension `q`. -/
theorem stiffnessInv_approx_bound [NeZero J] [NeZero k] [NeZero k'] [NeZero q]
    {ℱ 𝒯 𝒩 : Set (Euc d → ℝ)} {S : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ)}
    {outWeights : Fin q → ℝ} {W : Fin J → (Euc d → ℝ) × (Euc d → ℝ) × (Euc d → ℝ)}
    {Ch : (Euc d → ℝ) → (Euc d → ℝ) → (Euc d → ℝ) → ℝ} {CQ CQhat CQbhat : (Euc d → ℝ) → ℝ}
    {w : Fin k → ℝ} {wb : Fin k' → ℝ} {Cstab εh εs εt CF CT CN CA CAtilde Cτ LD α α' γ : ℝ}
    {θ₀ θh : Euc d → ℝ}
    (hstab : IsSolOpStable Ω Γη μη ℱ 𝒯 𝒩 S Cstab) (hcov : IsDataNetCovered Ω Γη μη ℱ 𝒯 𝒩 W εs)
    (hnum : IsNumApproxBounded Ω ℱ 𝒯 𝒩 S (galerkinDiscreteSol Ω Γη μη a Φ R) Ch εh)
    (htrain : IsEpsTrained outNodes outWeights W (galerkinDiscreteSol Ω Γη μη a Φ R) M
      xNodes xbNodes εt)
    (hbnd : IsDataLinftyBounded Ω Γη μη ℱ 𝒯 𝒩 CF CT CN) (hΩ : IsOpen Ω)
    (hpos : IsRelOpenPosMeasure Γη μη) (hΓ : MeasurableSet Γη) (hx : ∀ i, xNodes i ∈ Ω)
    (hxb : ∀ i, xbNodes i ∈ Γη) (hθ₀ : θ₀ ∈ 𝒯) (hℱ_cont : ∀ f ∈ ℱ, ContinuousOn f Ω)
    (h𝒯_cont : ∀ θ ∈ 𝒯, ContinuousOn θ (closure Ω)) (h𝒩_cont : ∀ η ∈ 𝒩, ContinuousOn η Γη)
    (hD : IsBranchDLipschitz M (sampleVec xNodes '' 𝒯) LD)
    (hnet : IsVarMiONBounded Ω M CA CAtilde Cτ)
    (hτ : ∀ i, MemLp (M.trunk i) 2 (volume.restrict Ω))
    (hΦ : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω)) (hw : ∀ i, 0 < w i) (hwb : ∀ i, 0 < wb i)
    (hquad_f : ∀ f ∈ ℱ, ∀ f' ∈ ℱ, IsSqQuadApprox Ω volume xNodes w α CQhat (f - f'))
    (hquad_θ : ∀ θ ∈ 𝒯, ∀ θ' ∈ 𝒯, IsSqQuadApprox Ω volume xNodes w α CQhat (θ - θ'))
    (hquad_η : ∀ η ∈ 𝒩, ∀ η' ∈ 𝒩, IsSqQuadApprox Γη μη xbNodes wb α' CQbhat (η - η'))
    (hbdd_f : BddAbove {r | ∃ f ∈ ℱ, ∃ f' ∈ ℱ, CQhat (f - f') = r})
    (hbdd_θ : BddAbove {r | ∃ θ ∈ 𝒯, ∃ θ' ∈ 𝒯, CQhat (θ - θ') = r})
    (hbdd_η : BddAbove {r | ∃ η ∈ 𝒩, ∃ η' ∈ 𝒩, CQbhat (η - η') = r})
    (hbdd_Ch : BddAbove {r | ∃ f ∈ ℱ, ∃ θ ∈ 𝒯, ∃ η ∈ 𝒩, Ch f θ η = r})
    (hℱ_lp : ∀ f ∈ ℱ, MemLp f 2 (volume.restrict Ω))
    (h𝒯_lp : ∀ θ ∈ 𝒯, MemLp θ 2 (volume.restrict Ω))
    (h𝒩_lp : ∀ η ∈ 𝒩, MemLp η 2 (μη.restrict Γη))
    (hS_lp : ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, MemLp (S f θ η) 2 (volume.restrict Ω))
    (hV : IsUnit (outBasisMatrix outNodes Φ)) (hM : IsUnit (massMatrix Ω Φ))
    (hout_w : ∀ l, 0 < outWeights l)
    (hquad_out : ∀ f ∈ ℱ, ∀ θ ∈ 𝒯, ∀ η ∈ 𝒩, IsSqQuadApprox Ω volume outNodes outWeights γ CQ
      (galerkinDiscreteSol Ω Γη μη a Φ R f θ η - M.evalSensed xNodes xbNodes f θ η))
    (hbdd_res : BddAbove {r | ∃ f ∈ ℱ, ∃ θ ∈ 𝒯, ∃ η ∈ 𝒩,
      CQ (galerkinDiscreteSol Ω Γη μη a Φ R f θ η - M.evalSensed xNodes xbNodes f θ η) = r})
    (hunit : ∀ F : Euc q, ‖F‖ = 1 → basisComb Φ F.ofLp ∈ ℱ)
    (hzero_N : (0 : Euc d → ℝ) ∈ 𝒩) (hθh_mem : θh ∈ 𝒯) (hθh_disc : θh ∈ discreteSpace Φ) :
    Matrix.spectralNorm ((stiffnessMatrix a Φ θh)⁻¹ -
        coarseStiffnessInvApprox M xNodes outNodes Φ Ω (sampleVec xNodes θh)) ≤
      (2 * numErrConstSpace ℱ 𝒯 𝒩 Ch * εh +
          genErrStabConst Cstab
            (varmionStabConst M (sampleVec xNodes θ₀) CA CAtilde Cτ LD CF CT CN) w wb * εs +
          Real.sqrt εt +
          tildeQuadConst (varmionStabConst M (sampleVec xNodes θ₀) CA CAtilde Cτ LD CF CT CN)
            w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W (galerkinDiscreteSol Ω Γη μη a Φ R) M xNodes xbNodes *
            (1 / (k : ℝ) ^ (α / 2) + 1 / (k' : ℝ) ^ (α' / 2) + 1 / (q : ℝ) ^ (γ / 2))) *
        Matrix.spectralNorm (diagInvSqrtMatrix outWeights) *
        Matrix.spectralNorm (outBasisMatrix outNodes Φ)⁻¹ *
        Matrix.spectralNorm (massMatrix Ω Φ)⁻¹ := by
  obtain ⟨hCstab_nn, _⟩ := (isSolOpStable_iff ..).mp hstab
  obtain ⟨hεh_pos, _⟩ := (isNumApproxBounded_iff ..).mp hnum
  obtain ⟨hCA_nn, _, hCτ_nn, _, _, _⟩ := (isVarMiONBounded_iff ..).mp hnet
  obtain ⟨hLD_nn, _⟩ := (isBranchDLipschitz_iff ..).mp hD
  obtain ⟨_, hCT_nn, _, _, _, _⟩ := (isDataLinftyBounded_iff ..).mp hbnd
  set ShP := galerkinDiscreteSol Ω Γη μη a Φ R
  set Chat := varmionStabConst M (sampleVec xNodes θ₀) CA CAtilde Cτ LD CF CT CN
  set Qbar := genErrQuadConst Chat w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes
  set Qt := tildeQuadConst Chat w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes
  set sR := Real.sqrt (resQuadConstSup ℱ 𝒯 𝒩 ShP M xNodes xbNodes CQ)
  set rpowSum := 1 / (k : ℝ) ^ (α / 2) + 1 / (k' : ℝ) ^ (α' / 2) + 1 / (q : ℝ) ^ (γ / 2)
  set B := 2 * numErrConstSpace ℱ 𝒯 𝒩 Ch * εh + genErrStabConst Cstab Chat w wb * εs +
    Real.sqrt εt + Qt * rpowSum
  have hCh_nn : 0 ≤ numErrConstSpace ℱ 𝒯 𝒩 Ch :=
    (ch_pos_of_isNumApproxBounded hnum (hcov.2.1 0).1 (hcov.2.1 0).2.1 (hcov.2.1 0).2.2).le.trans
      (le_numErrConstSpace hbdd_Ch (hcov.2.1 0).1 (hcov.2.1 0).2.1 (hcov.2.1 0).2.2)
  have hStab_nn : 0 ≤ genErrStabConst Cstab Chat w wb :=
    genErrStabConst_nonneg hCstab_nn (varmionStabConst_nonneg hCA_nn hCτ_nn hLD_nn hCT_nn)
  have hQt_nn : 0 ≤ Qt :=
    tildeQuadConst_nonneg Chat w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes
  have hB_nn : 0 ≤ B := by have := hεh_pos.le; have := hcov.1.le; positivity
  have hcor := varmion_num_net_generalization_error hstab hnum hcov htrain (fun l ↦ (hout_w l).le)
    (fun j ↦ hquad_out _ (hcov.2.1 j).1 _ (hcov.2.1 j).2.1 _ (hcov.2.1 j).2.2) hbnd hΩ hpos hΓ hx
    hxb hθ₀ hℱ_cont h𝒯_cont h𝒩_cont hD hnet hτ hw hwb hquad_f hquad_θ hquad_η hbdd_f hbdd_θ hbdd_η
    hℱ_lp h𝒯_lp h𝒩_lp hS_lp hbdd_Ch
    (fun f _ θ _ η _ ↦ memLp_galerkinDiscreteSol Ω Γη μη a Φ R f θ η hΦ)
  refine spectralNorm_le_of_mul_bound hB_nn hout_w hV hM
    (forall_mul_bound_of_unit_sphere fun F hF_norm ↦ ?_)
  set f := basisComb Φ F.ofLp; have hf_mem : f ∈ ℱ := hunit F hF_norm
  have heq := norm_diagSqrt_mulVec_sub_eq (Γη := Γη) (μη := μη) (a := a) (R := R) (M := M)
    (xNodes := xNodes) (xbNodes := xbNodes) hV hM hΦ hθh_disc outWeights F.ofLp
  rw [show WithLp.toLp 2 F.ofLp = F from rfl] at heq; rw [← heq]
  have hquad_f0 := norm_diagSqrtMatrix_sampleVec_le_of_isSqQuadApprox (fun l ↦ (hout_w l).le)
    ((memLp_galerkinDiscreteSol Ω Γη μη a Φ R f θh 0 hΦ).sub
      (M.memLp_evalSensed hτ xNodes xbNodes f θh 0)) (hquad_out f hf_mem θh hθh_mem 0 hzero_N)
  rw [l2BdryNorm_volume_eq, ← numNetError_def] at hquad_f0
  have hcor_f0 := hcor f hf_mem θh hθh_mem 0 hzero_N
  have hres_le : Real.sqrt (CQ (ShP f θh 0 - M.evalSensed xNodes xbNodes f θh 0)) /
      (q : ℝ) ^ (γ / 2) ≤ sR * rpowSum := by
    rw [div_eq_mul_one_div]
    have h1 := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (le_resQuadConstSup hbdd_res hf_mem hθh_mem hzero_N))
      (show (0 : ℝ) ≤ 1 / (q : ℝ) ^ (γ / 2) by positivity)
    have h2 : 1 / (q : ℝ) ^ (γ / 2) ≤ rpowSum := by
      have : 0 ≤ 1 / (k : ℝ) ^ (α / 2) := by positivity
      have : 0 ≤ 1 / (k' : ℝ) ^ (α' / 2) := by positivity
      dsimp only [rpowSum]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  have hQt_eq : Qt * rpowSum = Qbar * rpowSum + sR * rpowSum := by
    rw [show Qt = Qbar + sR from
      tildeQuadConst_def Chat w wb CQhat CQbhat CQ ℱ 𝒯 𝒩 W ShP M xNodes xbNodes]; ring
  linarith
end StructuralTheorems

end Papers.arxiv_2209_12871
end
