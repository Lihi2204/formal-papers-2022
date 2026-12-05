module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerald Gebhardt, Hamideh Saadabadi, Herbert
   Werner, "Event-Triggered l2-Optimal Formation Control with State-Estimation for Agents
   Modeled as LPV Systems", arXiv:2209.01888 (v1), https://arxiv.org/abs/2209.01888. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01888.PlantAndNetwork
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dynamic Unicycle LPV Modeling and Three-Agent Formation Simulation Setup

This module formalizes Sections V and VI of Gebhardt, Saadabadi, and Werner
(`arXiv:2209.01888v1`):

1. **Dynamic unicycle with handle point**: parameter record `DynamicUnicycleParams` (with
   non-degenerate benchmark witness `benchmarkUnicycleParams`), body-frame rotation matrix
   `rotationMatrix2D` with orthogonality and determinant identities
   (`rotationMatrix2D_mul_transpose`, `rotationMatrix2D_transpose_mul`, `rotationMatrix2D_det`),
   continuous-time LPV state-space matrices `unicycleContA` and `unicycleContBu`, and exact
   time-derivative derivation `unicycle_handle_lpv_hasDerivAt` via `HasDerivAt`.
2. **Affine parameter dependence and forward-Euler polytopic embedding**: affine dependence proofs
   `isAffineParamMatrix_const`, `isAffineParamMatrix_smul`, `isAffineParamMatrix_add`,
   `isAffineParamMatrix_unicycleContA`, and `isAffineParamMatrix_unicycleDiscA` for the
   discretized matrices `unicycleDiscA` and `unicycleDiscBu`, two-vertex polytopic embedding
   `unicyclePolytopicAgent`, scheduling simplex coordinates `unicycleSimplexCoord`
   (`unicycleSimplexCoord_valid`, `unicycleSimplexCoord_sum_vertices`,
   `unicyclePolytopicAgent_eval_eq`), and `unicycleClosedLoopTrajectory`.
3. **Three-agent complete-graph simulation setup and performance metrics**: complete graph
   `simGraph` with connectivity `simGraph_connected` and explicit Laplacian
   `simGraph_lapMatrix_eq`, formation reference `simReference`, trigger threshold `simSigma`,
   sampling period `simTs`, mean formation error norm `meanFormationErrorNorm`
   (`meanFormationErrorNorm_nonneg`, `meanFormationErrorNorm_eq_avg`), and empirical trigger
   count and rate `triggerCount` and `triggerRate` (`triggerCount_le`, `triggerRate_nonneg`,
   `triggerRate_le_one`, `triggerRate_bounds`).

## Main declarations

- `DynamicUnicycleParams`, `benchmarkUnicycleParams`, `rotationMatrix2D`, `rotationMatrix2D_def`,
  `rotationMatrix2D_mul_transpose`, `rotationMatrix2D_transpose_mul`, `rotationMatrix2D_det`,
  `unicycleContA`, `unicycleContA_def`, `unicycleContBu`, `unicycleContBu_def`,
  `unicycle_handle_lpv_hasDerivAt`.
- `isAffineParamMatrix_const`, `isAffineParamMatrix_smul`, `isAffineParamMatrix_add`,
  `isAffineParamMatrix_unicycleContA`, `unicycleDiscA`, `unicycleDiscA_def`, `unicycleDiscBu`,
  `unicycleDiscBu_def`, `isAffineParamMatrix_unicycleDiscA`, `unicyclePolytopicAgent`,
  `unicyclePolytopicAgent_def`, `unicycleSimplexCoord`, `unicycleSimplexCoord_def`,
  `unicycleSimplexCoord_valid`, `unicycleSimplexCoord_sum_vertices`,
  `unicyclePolytopicAgent_eval_eq`, `unicycleClosedLoopTrajectory`.
- `simGraph`, `simReference`, `simSigma`, `simTs`, `simGraph_connected`, `simGraph_lapMatrix_eq`,
  `meanFormationErrorNorm`, `meanFormationErrorNorm_def`, `meanFormationErrorNorm_nonneg`,
  `meanFormationErrorNorm_eq_avg`, `triggerCount`, `triggerCount_def`, `triggerCount_le`,
  `triggerRate`, `triggerRate_def`, `triggerRate_nonneg`, `triggerRate_le_one`,
  `triggerRate_bounds`.

## Source correspondence

Corresponds to `sample.tex` (`arXiv:2209.01888v1`), Section V
(Section V-A) and Section VI.

## Formalization Notes

None in this module; closed-loop estimation and synthesis LMI discrepancies in Sections III-C and
IV are documented in `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2209_01888

/-! ### 1. Dynamic Unicycle with Handle Point -/

section DynamicUnicycle

/-- Physical parameters of a planar dynamic unicycle with a handle point: mass $m > 0$, moment
of inertia $I > 0$, and forward handle offset distance $d > 0$. -/
@[ext]
structure DynamicUnicycleParams where
  /-- Vehicle mass $m > 0$. -/
  m : ℝ
  /-- Moment of inertia $I > 0$. -/
  I : ℝ
  /-- Distance $d > 0$ from center of mass $(x, y)$ to handle point $(x^d, y^d)$ along $\tilde{x}$.
  -/
  d : ℝ
  /-- Positivity of mass $m$. -/
  hm : 0 < m
  /-- Positivity of moment of inertia $I$. -/
  hI : 0 < I
  /-- Positivity of handle offset $d$. -/
  hd : 0 < d

/-- Concrete non-degenerate parameter witness $(m, I, d) = (2, 1, 1/2)$ for `DynamicUnicycleParams`.
-/
noncomputable def benchmarkUnicycleParams : DynamicUnicycleParams where
  m := 2
  I := 1
  d := 1 / 2
  hm := by norm_num
  hI := by norm_num
  hd := by norm_num

/-- Planar coordinate transformation matrix $T_\phi = \begin{bmatrix} \cos \phi & \sin \phi \\
-\sin \phi & \cos \phi \end{bmatrix}$ from $(x, y)$-coordinates to $(\tilde{x}, \tilde{y})$-
coordinates. -/
noncomputable def rotationMatrix2D (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]]

/-- Definitional unfolding of `rotationMatrix2D`. -/
theorem rotationMatrix2D_def (φ : ℝ) :
    rotationMatrix2D φ = ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]] :=
  by rfl

/-- Right orthogonality $T_\phi T_\phi^\top = I_2$ of `rotationMatrix2D`. -/
theorem rotationMatrix2D_mul_transpose (φ : ℝ) :
    rotationMatrix2D φ * (rotationMatrix2D φ)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix2D]
  · linear_combination Real.cos_sq_add_sin_sq φ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq φ

/-- Left orthogonality $T_\phi^\top T_\phi = I_2$ of `rotationMatrix2D`. -/
theorem rotationMatrix2D_transpose_mul (φ : ℝ) :
    (rotationMatrix2D φ)ᵀ * rotationMatrix2D φ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix2D]
  · linear_combination Real.cos_sq_add_sin_sq φ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq φ

/-- Determinant identity $\det T_\phi = 1$ for `rotationMatrix2D`. -/
theorem rotationMatrix2D_det (φ : ℝ) :
    (rotationMatrix2D φ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotationMatrix2D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination Real.cos_sq_add_sin_sq φ

/-- Continuous-time LPV state matrix $A(v_t)$ for the dynamic unicycle handle-point model. -/
noncomputable def unicycleContA (d vt : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, vt / d, 1, 0], ![-vt / d, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Definitional unfolding of `unicycleContA`. -/
theorem unicycleContA_def (d vt : ℝ) :
    unicycleContA d vt =
      ![![0, vt / d, 1, 0], ![-vt / d, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]] :=
  by rfl

/-- Continuous-time control input matrix $B_u$ for the dynamic unicycle handle-point model. -/
noncomputable def unicycleContBu (m I d : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![0, 0], ![0, 0], ![1 / m, 0], ![0, d / I]]

/-- Definitional unfolding of `unicycleContBu`. -/
theorem unicycleContBu_def (m I d : ℝ) :
    unicycleContBu m I d = ![![0, 0], ![0, 0], ![1 / m, 0], ![0, d / I]] :=
  by rfl

private lemma unicycleCont_mulVec_coords (m I d vt xtilde ytilde vn f τ : ℝ) :
    let ξ : Fin 4 → ℝ := ![xtilde, ytilde, vn, vt]
    let u : Fin 2 → ℝ := ![f, τ]
    (unicycleContA d vt *ᵥ ξ + unicycleContBu m I d *ᵥ u) 0 = vt * d⁻¹ * ytilde + vn ∧
      (unicycleContA d vt *ᵥ ξ + unicycleContBu m I d *ᵥ u) 1 = -(vt * d⁻¹ * xtilde) + vt ∧
      (unicycleContA d vt *ᵥ ξ + unicycleContBu m I d *ᵥ u) 2 = m⁻¹ * f ∧
      (unicycleContA d vt *ᵥ ξ + unicycleContBu m I d *ᵥ u) 3 = d * I⁻¹ * τ := by
  intro ξ u
  dsimp only [ξ, u]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
    unicycleContA, unicycleContBu, div_eq_mul_inv]

/-- Exact continuous-time LPV state-space derivative identity for the dynamic unicycle handle-point
coordinates $\xi = [\tilde{x}^d, \tilde{y}^d, v_n, v_t]^\top$ and input $u = [f, \tau]^\top$:
$\dot{\xi}(t) = A(v_t(t))\xi(t) + B_u u(t)$. -/
theorem unicycle_handle_lpv_hasDerivAt (p : DynamicUnicycleParams)
    (x y v φ ω f τ : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (v t * Real.cos (φ t)) t)
    (hy : HasDerivAt y (v t * Real.sin (φ t)) t)
    (hv : HasDerivAt v (f t / p.m) t)
    (hφ : HasDerivAt φ (ω t) t)
    (hω : HasDerivAt ω (τ t / p.I) t) :
    let xd : ℝ → ℝ := fun s ↦ x s + p.d * Real.cos (φ s)
    let yd : ℝ → ℝ := fun s ↦ y s + p.d * Real.sin (φ s)
    let xtilde : ℝ → ℝ := fun s ↦ Real.cos (φ s) * xd s + Real.sin (φ s) * yd s
    let ytilde : ℝ → ℝ := fun s ↦ -Real.sin (φ s) * xd s + Real.cos (φ s) * yd s
    let vn : ℝ → ℝ := fun s ↦ v s
    let vt : ℝ → ℝ := fun s ↦ p.d * ω s
    let ξ : ℝ → Fin 4 → ℝ := fun s ↦ ![xtilde s, ytilde s, vn s, vt s]
    let u : ℝ → Fin 2 → ℝ := fun s ↦ ![f s, τ s]
    ∀ j : Fin 4,
      HasDerivAt (fun s ↦ ξ s j)
        ((unicycleContA p.d (vt t) *ᵥ ξ t + unicycleContBu p.m p.I p.d *ᵥ u t) j) t := by
  intro xd yd xtilde ytilde vn vt ξ u j
  have hcos : HasDerivAt (fun s ↦ Real.cos (φ s)) (-Real.sin (φ t) * ω t) t :=
    (Real.hasDerivAt_cos (φ t)).comp t hφ
  have hsin : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ t) * ω t) t :=
    (Real.hasDerivAt_sin (φ t)).comp t hφ
  have hxd : HasDerivAt xd (v t * Real.cos (φ t) + p.d * (-Real.sin (φ t) * ω t)) t :=
    hx.add (hcos.const_mul p.d)
  have hyd : HasDerivAt yd (v t * Real.sin (φ t) + p.d * (Real.cos (φ t) * ω t)) t :=
    hy.add (hsin.const_mul p.d)
  have hxtilde : HasDerivAt xtilde
      ((-Real.sin (φ t) * ω t) * xd t +
        Real.cos (φ t) * (v t * Real.cos (φ t) + p.d * (-Real.sin (φ t) * ω t)) +
        ((Real.cos (φ t) * ω t) * yd t +
        Real.sin (φ t) * (v t * Real.sin (φ t) + p.d * (Real.cos (φ t) * ω t)))) t :=
    (hcos.mul hxd).add (hsin.mul hyd)
  have hytilde : HasDerivAt ytilde
      ((-Real.cos (φ t) * ω t) * xd t +
        -Real.sin (φ t) * (v t * Real.cos (φ t) + p.d * (-Real.sin (φ t) * ω t)) +
        ((-Real.sin (φ t) * ω t) * yd t +
        Real.cos (φ t) * (v t * Real.sin (φ t) + p.d * (Real.cos (φ t) * ω t)))) t := by
    have hnsin : HasDerivAt (fun s ↦ -Real.sin (φ s)) (-Real.cos (φ t) * ω t) t := by
      convert hsin.neg using 1
      ring
    exact (hnsin.mul hxd).add (hcos.mul hyd)
  have hvn : HasDerivAt vn (f t / p.m) t := hv
  have hvt : HasDerivAt vt (p.d * (τ t / p.I)) t := hω.const_mul p.d
  obtain ⟨hrhs0, hrhs1, hrhs2, hrhs3⟩ :=
    unicycleCont_mulVec_coords p.m p.I p.d (vt t) (xtilde t) (ytilde t) (vn t) (f t) (τ t)
  have hd_ne : p.d ≠ 0 := p.hd.ne'
  dsimp only [ξ, u]
  rcases j with ⟨_ | _ | _ | _ | _, hj⟩
  · refine hxtilde.congr_deriv ?_
    change _ = (unicycleContA p.d (vt t) *ᵥ ![xtilde t, ytilde t, vn t, vt t] +
      unicycleContBu p.m p.I p.d *ᵥ ![f t, τ t]) 0
    rw [hrhs0]
    dsimp [vt, xtilde, ytilde, vn]
    field_simp [hd_ne]
    linear_combination v t * Real.cos_sq_add_sin_sq (φ t)
  · refine hytilde.congr_deriv ?_
    change _ = (unicycleContA p.d (vt t) *ᵥ ![xtilde t, ytilde t, vn t, vt t] +
      unicycleContBu p.m p.I p.d *ᵥ ![f t, τ t]) 1
    rw [hrhs1]
    dsimp [vt, xtilde, ytilde, vn]
    field_simp [hd_ne]
    linear_combination (p.d * ω t) * Real.sin_sq_add_cos_sq (φ t)
  · refine hvn.congr_deriv ?_
    change _ = (unicycleContA p.d (vt t) *ᵥ ![xtilde t, ytilde t, vn t, vt t] +
      unicycleContBu p.m p.I p.d *ᵥ ![f t, τ t]) 2
    rw [hrhs2]
    ring
  · refine hvt.congr_deriv ?_
    change _ = (unicycleContA p.d (vt t) *ᵥ ![xtilde t, ytilde t, vn t, vt t] +
      unicycleContBu p.m p.I p.d *ᵥ ![f t, τ t]) 3
    rw [hrhs3]
    ring
  · omega

end DynamicUnicycle

/-! ### 2. Affine Parameter Dependence and Forward-Euler Polytopic Embedding -/

section PolytopicEmbedding

/-- Any parameter-independent matrix family $M(\theta) = M_0$ satisfies `IsAffineParamMatrix`. -/
theorem isAffineParamMatrix_const {nθ p q : ℕ} (M₀ : Matrix (Fin p) (Fin q) ℝ) :
    IsAffineParamMatrix (fun _ : Fin nθ → ℝ ↦ M₀) := by
  refine ⟨M₀, fun _ ↦ 0, fun θ ↦ ?_⟩
  simp

/-- Scalar multiplication preserves `IsAffineParamMatrix`. -/
theorem isAffineParamMatrix_smul {nθ p q : ℕ} (c : ℝ)
    {M : (Fin nθ → ℝ) → Matrix (Fin p) (Fin q) ℝ} (hM : IsAffineParamMatrix M) :
    IsAffineParamMatrix (fun θ ↦ c • M θ) := by
  rcases hM with ⟨M₀, Mdir, hMeq⟩
  refine ⟨c • M₀, fun r ↦ c • Mdir r, fun θ ↦ ?_⟩
  simp [hMeq, smul_add, Finset.smul_sum, smul_comm c]

/-- Pointwise addition preserves `IsAffineParamMatrix`. -/
theorem isAffineParamMatrix_add {nθ p q : ℕ}
    {M N : (Fin nθ → ℝ) → Matrix (Fin p) (Fin q) ℝ}
    (hM : IsAffineParamMatrix M) (hN : IsAffineParamMatrix N) :
    IsAffineParamMatrix (fun θ ↦ M θ + N θ) := by
  rcases hM with ⟨M₀, Mdir, hMeq⟩
  rcases hN with ⟨N₀, Ndir, hNeq⟩
  refine ⟨M₀ + N₀, fun r ↦ Mdir r + Ndir r, fun θ ↦ ?_⟩
  simp [hMeq, hNeq, smul_add, Finset.sum_add_distrib]
  abel

/-- The continuous-time unicycle state matrix $A(\theta) = A(v_t)$ depends affinely on the
scalar scheduling parameter $\theta_0 = v_t$. -/
theorem isAffineParamMatrix_unicycleContA (d : ℝ) :
    IsAffineParamMatrix (fun θ : Fin 1 → ℝ ↦ unicycleContA d (θ 0)) := by
  refine ⟨unicycleContA d 0,
    fun _ ↦ Matrix.of ![![0, 1 / d, 0, 0], ![-1 / d, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    fun θ ↦ ?_⟩
  ext i j
  rw [Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [unicycleContA] <;> ring

/-- Forward-Euler discretized state matrix $A_{\mathrm{disc}}(\theta) = I_4 + T_s A(\theta_0)$
with sampling time $T_s$. -/
noncomputable def unicycleDiscA (d Ts : ℝ) (θ : Fin 1 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  1 + Ts • unicycleContA d (θ 0)

/-- Definitional unfolding of `unicycleDiscA`. -/
theorem unicycleDiscA_def (d Ts : ℝ) (θ : Fin 1 → ℝ) :
    unicycleDiscA d Ts θ = 1 + Ts • unicycleContA d (θ 0) :=
  by rfl

/-- Forward-Euler discretized control input matrix $B_{u,\mathrm{disc}} = T_s B_u$ with sampling
time $T_s$. -/
noncomputable def unicycleDiscBu (m I d Ts : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Ts • unicycleContBu m I d

/-- Definitional unfolding of `unicycleDiscBu`. -/
theorem unicycleDiscBu_def (m I d Ts : ℝ) :
    unicycleDiscBu m I d Ts = Ts • unicycleContBu m I d :=
  by rfl

/-- The forward-Euler discretized state matrix `unicycleDiscA d Ts` satisfies
`IsAffineParamMatrix`. -/
theorem isAffineParamMatrix_unicycleDiscA (d Ts : ℝ) :
    IsAffineParamMatrix (unicycleDiscA d Ts) :=
  isAffineParamMatrix_add
    (isAffineParamMatrix_const (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (isAffineParamMatrix_smul Ts (isAffineParamMatrix_unicycleContA d))

/-- Two-vertex polytopic LPV agent realization of the forward-Euler discretized unicycle on the
scheduling interval $[\theta_{\min}, \theta_{\max}]$. -/
noncomputable def unicyclePolytopicAgent {nw ny : ℕ} (m I d Ts θmin θmax : ℝ)
    (Bw : Matrix (Fin 4) (Fin nw) ℝ) (Cy : Matrix (Fin ny) (Fin 4) ℝ) :
    PolytopicLPVAgent 1 4 nw 2 ny 2 :=
  PolytopicLPVAgent.ofAffine
    ![fun _ ↦ θmin, fun _ ↦ θmax]
    (unicycleDiscA d Ts)
    (fun _ ↦ Bw)
    (fun _ ↦ unicycleDiscBu m I d Ts)
    (fun _ ↦ Cy)

/-- Definitional unfolding of `unicyclePolytopicAgent`. -/
theorem unicyclePolytopicAgent_def {nw ny : ℕ} (m I d Ts θmin θmax : ℝ)
    (Bw : Matrix (Fin 4) (Fin nw) ℝ) (Cy : Matrix (Fin ny) (Fin 4) ℝ) :
    unicyclePolytopicAgent m I d Ts θmin θmax Bw Cy =
      PolytopicLPVAgent.ofAffine
        ![fun _ ↦ θmin, fun _ ↦ θmax]
        (unicycleDiscA d Ts)
        (fun _ ↦ Bw)
        (fun _ ↦ unicycleDiscBu m I d Ts)
        (fun _ ↦ Cy) :=
  by rfl

/-- Barycentric simplex coordinates
$\alpha(\theta) = \left[\frac{\theta_{\max} - \theta}{\theta_{\max} - \theta_{\min}}, \;
\frac{\theta - \theta_{\min}}{\theta_{\max} - \theta_{\min}}\right]^\top$ on
$[\theta_{\min}, \theta_{\max}]$. -/
noncomputable def unicycleSimplexCoord (θmin θmax θ : ℝ) : Fin 2 → ℝ :=
  ![(θmax - θ) / (θmax - θmin), (θ - θmin) / (θmax - θmin)]

/-- Definitional unfolding of `unicycleSimplexCoord`. -/
theorem unicycleSimplexCoord_def (θmin θmax θ : ℝ) :
    unicycleSimplexCoord θmin θmax θ =
      ![(θmax - θ) / (θmax - θmin), (θ - θmin) / (θmax - θmin)] :=
  by rfl

/-- Whenever $\theta_{\min} < \theta_{\max}$ and $\theta \in [\theta_{\min}, \theta_{\max}]$,
`unicycleSimplexCoord θmin θmax θ` satisfies `IsSimplexCoord`. -/
theorem unicycleSimplexCoord_valid {θmin θmax θ : ℝ}
    (hminmax : θmin < θmax) (hθ : θ ∈ Set.Icc θmin θmax) :
    IsSimplexCoord (unicycleSimplexCoord θmin θmax θ) := by
  have hden : 0 < θmax - θmin := sub_pos.mpr hminmax
  refine ⟨fun l ↦ ?_, ?_⟩
  · fin_cases l
    · simp only [unicycleSimplexCoord, Fin.zero_eta, Matrix.cons_val_zero]
      exact div_nonneg (sub_nonneg.mpr hθ.2) hden.le
    · simp only [unicycleSimplexCoord, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact div_nonneg (sub_nonneg.mpr hθ.1) hden.le
  · simp only [unicycleSimplexCoord, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hne : θmax - θmin ≠ 0 := hden.ne'
    field_simp [hne]
    ring

/-- Convex combination of the two polytope vertices recovers `fun _ ↦ θ`. -/
theorem unicycleSimplexCoord_sum_vertices {θmin θmax θ : ℝ}
    (hminmax : θmin < θmax) :
    (∑ l : Fin 2,
      unicycleSimplexCoord θmin θmax θ l •
        (![fun _ : Fin 1 ↦ θmin, fun _ : Fin 1 ↦ θmax] : Fin 2 → Fin 1 → ℝ) l) =
      fun _ ↦ θ := by
  ext r
  simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    unicycleSimplexCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hne : θmax - θmin ≠ 0 := (sub_pos.mpr hminmax).ne'
  field_simp [hne]
  ring

/-- Exact evaluation of `unicyclePolytopicAgent` at `unicycleSimplexCoord θmin θmax θ` for any
$\theta \in [\theta_{\min}, \theta_{\max}]$ with $\theta_{\min} < \theta_{\max}$. -/
theorem unicyclePolytopicAgent_eval_eq {nw ny : ℕ} (m I d Ts : ℝ)
    {θmin θmax θ : ℝ} (hminmax : θmin < θmax) (hθ : θ ∈ Set.Icc θmin θmax)
    (Bw : Matrix (Fin 4) (Fin nw) ℝ) (Cy : Matrix (Fin ny) (Fin 4) ℝ) :
    let plant := unicyclePolytopicAgent m I d Ts θmin θmax Bw Cy
    let α := unicycleSimplexCoord θmin θmax θ
    plant.evalA α = unicycleDiscA d Ts (fun _ ↦ θ) ∧
      plant.evalBu α = unicycleDiscBu m I d Ts ∧
      plant.evalBw α = Bw ∧
      plant.evalCy α = Cy := by
  intro plant α
  have hα : IsSimplexCoord α := unicycleSimplexCoord_valid hminmax hθ
  have hsum :
      (∑ l : Fin 2,
        α l • (![fun _ : Fin 1 ↦ θmin, fun _ : Fin 1 ↦ θmax] : Fin 2 → Fin 1 → ℝ) l) =
        fun _ ↦ θ :=
    unicycleSimplexCoord_sum_vertices hminmax
  dsimp only [plant]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [unicyclePolytopicAgent_def,
      PolytopicLPVAgent.evalA_ofAffine _ (isAffineParamMatrix_unicycleDiscA d Ts) _ _ _ hα,
      hsum]
  · rw [unicyclePolytopicAgent_def,
      PolytopicLPVAgent.evalBu_ofAffine _ _ _
        (isAffineParamMatrix_const (nθ := 1) (unicycleDiscBu m I d Ts)) _ hα]
  · rw [unicyclePolytopicAgent_def,
      PolytopicLPVAgent.evalBw_ofAffine _ _ (isAffineParamMatrix_const (nθ := 1) Bw) _ _ hα]
  · rw [unicyclePolytopicAgent_def,
      PolytopicLPVAgent.evalCy_ofAffine _ _ _ _ (isAffineParamMatrix_const (nθ := 1) Cy) hα]

end PolytopicEmbedding

/-! ### 3. Three-Agent Complete-Graph Simulation Setup and Performance Metrics -/

section SimulationAndMetrics

/-- Complete communication graph $K_3$ on `Fin 3` used in the three-agent simulation. -/
abbrev simGraph : SimpleGraph (Fin 3) :=
  ⊤

/-- Reference trajectory $r_k = [1, 0, 0, 0.5, 0.5, -0.5]^\top$ partitioned across three agents
with two output channels each: $r^0 = [1, 0]^\top$, $r^1 = [0, 0.5]^\top$,
$r^2 = [0.5, -0.5]^\top$. -/
def simReference : Fin 3 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 0.5], ![0.5, -0.5]]

/-- Event-trigger threshold $\sigma = 10^{-3}$ used in the simulation. -/
noncomputable def simSigma : ℝ :=
  1 / 1000

/-- Sampling time $T_s = 0.01$ used in the simulation. -/
noncomputable def simTs : ℝ :=
  1 / 100

/-- Connectivity of `simGraph`. -/
theorem simGraph_connected : simGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Adj.toWalk huv⟩

/-- Explicit graph Laplacian identity $\mathcal{L} = 3 I_3 - \mathbf{1}_3 \mathbf{1}_3^\top$ for
`simGraph`. -/
theorem simGraph_lapMatrix_eq :
    simGraph.lapMatrix ℝ =
      3 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.of (fun _ _ ↦ 1) := by
  have h := SimpleGraph.lapMatrix_completeGraph_eq (V := Fin 3)
  ext i j
  have hij := congr_fun (congr_fun h i) j
  simp [simGraph, Matrix.one_apply] at hij ⊢

/-- Construct a `ClosedLoopTrajectory` on the three-agent complete graph `simGraph` for Euler-
discretized unicycle agents with bounded lateral velocities $v_{t,k}^i \in [\theta_{\min},
\theta_{\max}]$. -/
noncomputable def unicycleClosedLoopTrajectory {nw ny : ℕ} (p : DynamicUnicycleParams) (Ts : ℝ)
    {θmin θmax : ℝ} (hminmax : θmin < θmax)
    (Bw : Matrix (Fin 4) (Fin nw) ℝ) (Cy : Matrix (Fin ny) (Fin 4) ℝ)
    (ctrl : GainScheduledController 4 2 ny 2) (αz βz : ℝ)
    (vt : ℕ → Fin 3 → ℝ) (hvt : ∀ k v, vt k v ∈ Set.Icc θmin θmax)
    (x : ℕ → Fin 3 → Fin 4 → ℝ) (zeta ztilde yhat r : ℕ → Fin 3 → Fin ny → ℝ)
    (w : ℕ → Fin 3 → Fin nw → ℝ)
    (hx : ∀ k v, x (k + 1) v =
      unicycleDiscA p.d Ts (fun _ ↦ vt k v) *ᵥ x k v + Bw *ᵥ w k v +
        unicycleDiscBu p.m p.I p.d Ts *ᵥ
          agentControlInput ctrl (unicycleSimplexCoord θmin θmax (vt k v)) (x k v) (zeta k v))
    (hzeta : ∀ k v, zeta (k + 1) v = zeta k v + estFormationError simGraph (r k) (yhat k) v)
    (hztilde : ∀ k v, ztilde (k + 1) v =
      filterStateNext αz βz (ztilde k) (r k) (fun u ↦ Cy *ᵥ x k u) v) :
    ClosedLoopTrajectory (Fin 3) simGraph
      (unicyclePolytopicAgent p.m p.I p.d Ts θmin θmax Bw Cy) ctrl αz βz where
  alpha k v := unicycleSimplexCoord θmin θmax (vt k v)
  alpha_simplex k v := unicycleSimplexCoord_valid hminmax (hvt k v)
  x := x
  zeta := zeta
  ztilde := ztilde
  yhat := yhat
  r := r
  w := w
  x_step k v := by
    obtain ⟨hA, hBu, hBw, _⟩ :=
      unicyclePolytopicAgent_eval_eq p.m p.I p.d Ts hminmax (hvt k v) Bw Cy
    rw [hA, hBu, hBw]
    exact hx k v
  zeta_step := hzeta
  ztilde_step k v := by
    have hCy : ∀ u : Fin 3,
        (unicyclePolytopicAgent p.m p.I p.d Ts θmin θmax Bw Cy).evalCy
          (unicycleSimplexCoord θmin θmax (vt k u)) = Cy := fun u ↦
      (unicyclePolytopicAgent_eval_eq p.m p.I p.d Ts hminmax (hvt k u) Bw Cy).2.2.2
    simp_rw [hCy]
    exact hztilde k v

/-- Mean Euclidean formation error norm
$\overline{\|\eta\|_2} = \sum_{k=1}^{K} \frac{T_s \|\eta_k\|_2}{K T_s}$ over steps
$k = 1, \dots, K$. -/
noncomputable def meanFormationErrorNorm {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (r y : ℕ → V → Fin ny → ℝ) (Ts : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    (Ts * √(agentVecNormSq (trueFormationError G (r k) (y k)))) / (K * Ts)

/-- Definitional unfolding of `meanFormationErrorNorm`. -/
theorem meanFormationErrorNorm_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (r y : ℕ → V → Fin ny → ℝ) (Ts : ℝ) (K : ℕ) :
    meanFormationErrorNorm G r y Ts K =
      ∑ k ∈ Finset.Icc 1 K,
        (Ts * √(agentVecNormSq (trueFormationError G (r k) (y k)))) / (K * Ts) :=
  by rfl

/-- Nonnegativity of `meanFormationErrorNorm`. -/
theorem meanFormationErrorNorm_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (r y : ℕ → V → Fin ny → ℝ) (Ts : ℝ) (K : ℕ) :
    0 ≤ meanFormationErrorNorm G r y Ts K := by
  rw [meanFormationErrorNorm_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  by_cases hTs : Ts = 0
  · simp [hTs]
  · rw [mul_comm (K : ℝ) Ts, mul_div_mul_left _ _ hTs]
    exact div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg K)

/-- When $T_s \ne 0$, `meanFormationErrorNorm` simplifies to the arithmetic mean
$\frac{1}{K} \sum_{k=1}^{K} \|\eta_k\|_2$. -/
theorem meanFormationErrorNorm_eq_avg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (r y : ℕ → V → Fin ny → ℝ) {Ts : ℝ} (hTs : Ts ≠ 0)
    (K : ℕ) :
    meanFormationErrorNorm G r y Ts K =
      (∑ k ∈ Finset.Icc 1 K, √(agentVecNormSq (trueFormationError G (r k) (y k)))) / K := by
  rw [meanFormationErrorNorm_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (K : ℝ) Ts, mul_div_mul_left _ _ hTs]

/-- Total number of event-trigger activations across all agents $v \in V$ over steps
$k = 1, \dots, K$. -/
def triggerCount {V : Type*} [Fintype V] (events : ℕ → V → Bool) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 K, ∑ v : V, if events k v then 1 else 0

/-- Definitional unfolding of `triggerCount`. -/
theorem triggerCount_def {V : Type*} [Fintype V] (events : ℕ → V → Bool) (K : ℕ) :
    triggerCount events K =
      ∑ k ∈ Finset.Icc 1 K, ∑ v : V, if events k v then 1 else 0 :=
  by rfl

/-- Upper bound `triggerCount events K ≤ Fintype.card V * K` on total trigger activations. -/
theorem triggerCount_le {V : Type*} [Fintype V] (events : ℕ → V → Bool) (K : ℕ) :
    triggerCount events K ≤ Fintype.card V * K := by
  rw [triggerCount_def]
  calc
    ∑ k ∈ Finset.Icc 1 K, ∑ v : V, (if events k v then 1 else 0)
      ≤ ∑ _k ∈ Finset.Icc 1 K, ∑ _v : V, 1 := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        split_ifs <;> omega
    _ = Fintype.card V * K := by
        simp [Nat.card_Icc, mul_comm]

/-- Empirical trigger rate: ratio of actual trigger activations to the total number of possible
trigger events $|V| \cdot K$. -/
noncomputable def triggerRate {V : Type*} [Fintype V] (events : ℕ → V → Bool) (K : ℕ) : ℝ :=
  (triggerCount events K : ℝ) / ((Fintype.card V : ℝ) * (K : ℝ))

/-- Definitional unfolding of `triggerRate`. -/
theorem triggerRate_def {V : Type*} [Fintype V] (events : ℕ → V → Bool) (K : ℕ) :
    triggerRate events K = (triggerCount events K : ℝ) / ((Fintype.card V : ℝ) * (K : ℝ)) :=
  by rfl

/-- Nonnegativity of `triggerRate`. -/
theorem triggerRate_nonneg {V : Type*} [Fintype V] (events : ℕ → V → Bool) (K : ℕ) :
    0 ≤ triggerRate events K := by
  rw [triggerRate_def]
  positivity

/-- Unit upper bound `triggerRate events K ≤ 1` when `0 < Fintype.card V` and `0 < K`. -/
theorem triggerRate_le_one {V : Type*} [Fintype V] (events : ℕ → V → Bool) (K : ℕ)
    (hV : 0 < Fintype.card V) (hK : 0 < K) :
    triggerRate events K ≤ 1 := by
  rw [triggerRate_def]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) * (K : ℝ) := by positivity
  rw [div_le_one hden]
  exact_mod_cast triggerCount_le events K

/-- Interval enclosure `0 ≤ triggerRate events K ∧ triggerRate events K ≤ 1` when
`0 < Fintype.card V` and `0 < K`. -/
theorem triggerRate_bounds {V : Type*} [Fintype V] (events : ℕ → V → Bool) (K : ℕ)
    (hV : 0 < Fintype.card V) (hK : 0 < K) :
    0 ≤ triggerRate events K ∧ triggerRate events K ≤ 1 :=
  ⟨triggerRate_nonneg events K, triggerRate_le_one events K hV hK⟩

end SimulationAndMetrics

end Papers.arxiv_2209_01888
