module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menghuai Xu, Jiang Zhu, Jun Fang, Ning
   Zhang, Zhiwei Xu, "CFAR based NOMP for Line Spectral Estimation and Detection",
   arXiv:2210.10302 (v1), https://arxiv.org/abs/2210.10302. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10302.DFTAndCFAR
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# NOMP-CFAR Residual Decomposition, Least Squares, Newton Refinement, and Greedy MOE

Formalization of Section III-B (`\label{AdCFARMDOMP}`, Algorithm 2
`\label{AdapCFARMDNOMPalgorithm}`) of Menghuai Xu, Jiang Zhu, Jun Fang, Ning Zhang, and Zhiwei Xu,
*CFAR based NOMP for Line Spectral Estimation and Detection* (`arXiv:2210.10302v1`), proved in
Lean with standard Lean axioms.

## Main declarations

- `SpectralComponent`, `residualTensor`, `leaveOneOutResidual`,
  `leaveOneOutResidual_eq_residualTensor_eraseIdx`, `residualTensor_exact_recovery`.
- `singleFreqLSAmplitude`, `normSq_sub_smul_steeringTensor_eq`, `singleFreqLSAmplitude_isMin`,
  `multiFreqLSObjective`, `multiFreqLS_normalEq_iff_isMin`, `multiFreqLSSolution`,
  `multiFreqLSSolution_normalEq`, `multiFreqLSSolution_isMin`.
- `spectralCorrelation`, `spectralCorrelation1D`, `spectralCorrelation_update_eq`,
  `spectralCorrelation1D_hasDerivAt`, `spectralCorrelation1D_hasDerivAt_deriv`,
  `newtonRefineStep1D`, `newtonRefineFreq`, `cyclicRefineAndLS`.
- `componentCFARScores`, `minCFARComponent`, `MOEState`, `moeTransitionStep`, `runMOELoop`,
  `runNOMPCFAR`, `runNOMPCFAR_length_le`, `runNOMPCFAR_fixedPoint_spec`,
  `runNOMPCFAR_fixedPoint_witness`.

## Source correspondence

- `single12.tex` (`arXiv:2210.10302v1`), Section III-B, Eqs.
  (45)–(48), Algorithm 2 (`\label{AdapCFARMDNOMPalgorithm}`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10302

open scoped Matrix

section SpectralComponentAndResiduals

/-- Candidate sinusoidal component $(\hat{x}_k, \hat{\boldsymbol{\omega}}_k)$ in $D$ dimensions. -/
@[ext]
structure SpectralComponent (D : ℕ) where
  /-- Complex sinusoidal amplitude $\hat{x}_k$. -/
  amp : ℂ
  /-- Angular frequency vector $\hat{\boldsymbol{\omega}}_k \in \mathbb{R}^D$. -/
  freq : Fin D → ℝ

instance (D : ℕ) : Inhabited (SpectralComponent D) := ⟨⟨1, fun _ ↦ 0⟩⟩

/-- Concrete non-degenerate 1D spectral component witness with nonzero complex amplitude. -/
noncomputable def benchmarkComponent1D : SpectralComponent 1 :=
  ⟨(2 : ℂ) + Complex.I, fun _ ↦ Real.pi / 4⟩

/-- Concrete non-degenerate 2D spectral component witness with nonzero complex amplitude. -/
noncomputable def benchmarkComponent2D : SpectralComponent 2 :=
  ⟨(3 : ℂ) - 2 * Complex.I, ![Real.pi / 3, -Real.pi / 5]⟩

theorem benchmarkComponent1D_amp_ne_zero : benchmarkComponent1D.amp ≠ 0 :=
  fun h ↦ by simpa [benchmarkComponent1D] using congrArg Complex.im h

theorem benchmarkComponent2D_amp_ne_zero : benchmarkComponent2D.amp ≠ 0 :=
  fun h ↦ by simpa [benchmarkComponent2D] using congrArg Complex.re h

/-- Residual tensor after subtracting the synthesized contribution of `K` from `Y`. -/
noncomputable def residualTensor {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N)
    (K : List (SpectralComponent D)) : SignalTensor D N :=
  Y - (K.map fun c ↦ c.amp • steeringTensor D N c.freq).sum

private lemma list_sum_apply {D : ℕ} (N : Fin D → ℕ) (L : List (SignalTensor D N))
    (n : ∀ d : Fin D, Fin (N d)) : L.sum n = (L.map fun X ↦ X n).sum := by
  induction L with | nil => simp | cons X xs ih => simp [ih]

@[simp, grind =]
theorem residualTensor_apply {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N)
    (K : List (SpectralComponent D)) (n : ∀ d : Fin D, Fin (N d)) :
    residualTensor N Y K n = Y n - (K.map fun c ↦ c.amp * steeringTensor D N c.freq n).sum := by
  rw [residualTensor, PiLp.sub_apply, list_sum_apply, List.map_map]; rfl

@[simp] theorem residualTensor_nil {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N) :
    residualTensor N Y [] = Y := by simp [residualTensor]

theorem residualTensor_cons {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N)
    (c : SpectralComponent D) (K : List (SpectralComponent D)) :
    residualTensor N Y (c :: K) = residualTensor N Y K - c.amp • steeringTensor D N c.freq := by
  simp only [residualTensor, List.map_cons, List.sum_cons]; abel

private lemma list_map_sum_eq_sum_fin {M : Type*} [AddCommMonoid M] {α : Type*}
    (K : List α) (f : α → M) : (K.map f).sum = ∑ k : Fin K.length, f (K.get k) := by
  induction K with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.sum_cons, ih]
      exact (Fin.sum_univ_succ (fun k : Fin (a :: t).length ↦ f ((a :: t).get k))).symm

/-- Expressing `residualTensor N Y K` in terms of `lineSpectralTensor`. -/
theorem residualTensor_eq_sub_lineSpectralTensor {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N)
    (K : List (SpectralComponent D)) :
    residualTensor N Y K =
      Y - lineSpectralTensor D N K.length (fun k ↦ (K.get k).amp) (fun k ↦ (K.get k).freq) := by
  rw [residualTensor, lineSpectralTensor_def, list_map_sum_eq_sum_fin]

/-- Leave-one-out pseudo-measurement tensor obtained by adding the $k$-th component's steering
contribution back into the residual tensor. -/
noncomputable def leaveOneOutResidual {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N)
    (K : List (SpectralComponent D)) (k : Fin K.length) : SignalTensor D N :=
  residualTensor N Y K + (K.get k).amp • steeringTensor D N (K.get k).freq

private lemma sum_eraseIdx_add_getElem {M : Type*} [AddCommMonoid M]
    (L : List M) (i : ℕ) (hi : i < L.length) : (L.eraseIdx i).sum + L[i] = L.sum := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
      cases i with
      | zero => simp [add_comm]
      | succ j =>
          simp only [List.eraseIdx_cons_succ, List.sum_cons, List.getElem_cons_succ]
          rw [add_assoc, ih j (Nat.lt_of_succ_lt_succ hi)]

/-- Adding the $k$-th component back to `residualTensor N Y K` equals the residual tensor after
erasing index `k` from `K`. -/
theorem leaveOneOutResidual_eq_residualTensor_eraseIdx {D : ℕ} (N : Fin D → ℕ)
    (Y : SignalTensor D N) (K : List (SpectralComponent D)) (k : Fin K.length) :
    leaveOneOutResidual N Y K k = residualTensor N Y (K.eraseIdx k) := by
  let f : SpectralComponent D → SignalTensor D N := fun c ↦ c.amp • steeringTensor D N c.freq
  rw [leaveOneOutResidual, residualTensor, residualTensor, ← List.eraseIdx_map]
  have hsum := sum_eraseIdx_add_getElem (K.map f) k (by simp)
  rw [List.getElem_map, ← List.get_eq_getElem] at hsum
  rw [← hsum]; abel

/-- Exact noise recovery when subtracting all candidate components from a signal-plus-noise
observation. -/
theorem residualTensor_add_noise {D : ℕ} (N : Fin D → ℕ)
    (K : List (SpectralComponent D)) (W : SignalTensor D N) :
    residualTensor N ((K.map fun c ↦ c.amp • steeringTensor D N c.freq).sum + W) K = W := by
  rw [residualTensor]; abel

/-- Exact leave-one-out pseudo-measurement recovery for a signal-plus-noise observation. -/
theorem leaveOneOutResidual_add_noise {D : ℕ} (N : Fin D → ℕ)
    (K : List (SpectralComponent D)) (W : SignalTensor D N) (k : Fin K.length) :
    leaveOneOutResidual N ((K.map fun c ↦ c.amp • steeringTensor D N c.freq).sum + W) K k =
      (K.get k).amp • steeringTensor D N (K.get k).freq + W := by
  rw [leaveOneOutResidual, residualTensor_add_noise]; abel

/-- Joint residual and leave-one-out recovery identity for a signal-plus-noise observation. -/
theorem residualTensor_exact_recovery {D : ℕ} (N : Fin D → ℕ)
    (K : List (SpectralComponent D)) (W : SignalTensor D N) :
    residualTensor N ((K.map fun c ↦ c.amp • steeringTensor D N c.freq).sum + W) K = W ∧
      ∀ k : Fin K.length,
        leaveOneOutResidual N ((K.map fun c ↦ c.amp • steeringTensor D N c.freq).sum + W) K k =
          (K.get k).amp • steeringTensor D N (K.get k).freq + W :=
  ⟨residualTensor_add_noise N K W, leaveOneOutResidual_add_noise N K W⟩

end SpectralComponentAndResiduals

section LeastSquaresEstimation

/-- Closed-form single-frequency least-squares amplitude estimate minimizing
$\|\mathcal{Y}_{\mathrm{r}} - x \mathcal{A}(\boldsymbol{\omega})\|_F^2$. -/
noncomputable def singleFreqLSAmplitude {D : ℕ} (N : Fin D → ℕ) (Yres : SignalTensor D N)
    (ω : Fin D → ℝ) : ℂ :=
  ((∏ d : Fin D, (N d : ℂ))⁻¹) * inner ℂ (steeringTensor D N ω) Yres

/-- Orthogonal decomposition of the single-frequency residual energy around
`singleFreqLSAmplitude N Yres ω`. -/
theorem normSq_sub_smul_steeringTensor_eq {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Yres : SignalTensor D N) (ω : Fin D → ℝ) (x : ℂ) :
    ‖Yres - x • steeringTensor D N ω‖ ^ 2 =
      ‖Yres - singleFreqLSAmplitude N Yres ω • steeringTensor D N ω‖ ^ 2 +
        (∏ d : Fin D, (N d : ℝ)) * ‖x - singleFreqLSAmplitude N Yres ω‖ ^ 2 := by
  let a := steeringTensor D N ω
  let xHat := singleFreqLSAmplitude N Yres ω
  have ha_inner : inner ℂ a a = ∏ d : Fin D, (N d : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← map_pow, normSq_steeringTensor]; push_cast; rfl
  have hprod_ne : (∏ d : Fin D, (N d : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun d _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (N d))
  have horth : inner ℂ a (Yres - xHat • a) = 0 := by
    rw [inner_sub_right, inner_smul_right, ha_inner]
    dsimp [xHat, singleFreqLSAmplitude]
    rw [mul_comm (((∏ d : Fin D, (N d : ℂ))⁻¹) * inner ℂ a Yres) _, ← mul_assoc,
      mul_inv_cancel₀ hprod_ne, one_mul, sub_self]
  have hsplit : Yres - x • a = (Yres - xHat • a) + (xHat - x) • a := by module
  have horth_uv : inner ℂ (Yres - xHat • a) ((xHat - x) • a) = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, horth, map_zero, mul_zero]
  rw [show Yres - x • steeringTensor D N ω = (Yres - xHat • a) + (xHat - x) • a from hsplit,
    norm_add_sq (𝕜 := ℂ), horth_uv, map_zero, mul_zero, add_zero]
  congr 1; rw [norm_smul, norm_sub_rev, mul_pow, mul_comm, normSq_steeringTensor]; push_cast; rfl

/-- Global least-squares optimality of `singleFreqLSAmplitude N Yres ω` over $x \in \mathbb{C}$. -/
theorem singleFreqLSAmplitude_isMin {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Yres : SignalTensor D N) (ω : Fin D → ℝ) (x : ℂ) :
    ‖Yres - singleFreqLSAmplitude N Yres ω • steeringTensor D N ω‖ ^ 2 ≤
      ‖Yres - x • steeringTensor D N ω‖ ^ 2 := by
  conv_rhs => rw [normSq_sub_smul_steeringTensor_eq]
  have hnn : 0 ≤ (∏ d : Fin D, (N d : ℝ)) * ‖x - singleFreqLSAmplitude N Yres ω‖ ^ 2 := by
    positivity
  exact le_add_of_nonneg_right hnn

/-- Multi-frequency least-squares objective
$\|\mathcal{Y} - \sum_{m=0}^{M-1} x_m \mathcal{A}(\boldsymbol{\omega}_m)\|_F^2$. -/
noncomputable def multiFreqLSObjective {D : ℕ} (N : Fin D → ℕ) (M : ℕ)
    (Y : SignalTensor D N) (ω : Fin M → Fin D → ℝ) (x : Fin M → ℂ) : ℝ :=
  ‖Y - lineSpectralTensor D N M x ω‖ ^ 2

/-- Matrix-vector normal-equations residual equals the inner product of each steering tensor
with the tensor residual. -/
theorem conjTranspose_steeringMatrix_mulVec_sub {D : ℕ} (N : Fin D → ℕ) (M : ℕ)
    (Y : SignalTensor D N) (ω : Fin M → Fin D → ℝ) (x : Fin M → ℂ) (m : Fin M) :
    ((steeringMatrix D N M ω)ᴴ *ᵥ
        ((vectorizeTensor D N Y).ofLp - (steeringMatrix D N M ω) *ᵥ x)) m =
      inner ℂ (steeringTensor D N (ω m)) (Y - lineSpectralTensor D N M x ω) := by
  rw [← (vectorizeTensor D N).inner_map_map, PiLp.inner_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, steeringMatrix_apply,
    RCLike.inner_apply, map_sub, vectorizeTensor_lineSpectralTensor_eq_mulVec,
    vectorizeTensor_steeringTensor_eq_kron, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]; rfl

private lemma lineSpectralTensor_add {D : ℕ} (N : Fin D → ℕ) (M : ℕ)
    (x v : Fin M → ℂ) (ω : Fin M → Fin D → ℝ) :
    lineSpectralTensor D N M (x + v) ω =
      lineSpectralTensor D N M x ω + lineSpectralTensor D N M v ω := by
  simp only [lineSpectralTensor_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Characterization of global multi-frequency least-squares minimizers via the normal
equations $\mathbf{A}^{\mathrm{H}}(\mathbf{y} - \mathbf{A}\hat{\mathbf{x}}) = \mathbf{0}$. -/
theorem multiFreqLS_normalEq_iff_isMin {D : ℕ} (N : Fin D → ℕ) (M : ℕ)
    (Y : SignalTensor D N) (ω : Fin M → Fin D → ℝ) (xHat : Fin M → ℂ) :
    (steeringMatrix D N M ω)ᴴ *ᵥ
        ((vectorizeTensor D N Y).ofLp - (steeringMatrix D N M ω) *ᵥ xHat) = 0 ↔
      ∀ x : Fin M → ℂ, multiFreqLSObjective N M Y ω xHat ≤ multiFreqLSObjective N M Y ω x := by
  let g := (steeringMatrix D N M ω)ᴴ *ᵥ
    ((vectorizeTensor D N Y).ofLp - (steeringMatrix D N M ω) *ᵥ xHat)
  have hexpand (v : Fin M → ℂ) :
      multiFreqLSObjective N M Y ω (xHat + v) = multiFreqLSObjective N M Y ω xHat -
        2 * RCLike.re (∑ m : Fin M, starRingEnd ℂ (v m) * g m) +
        ‖lineSpectralTensor D N M v ω‖ ^ 2 := by
    dsimp only [multiFreqLSObjective]
    rw [lineSpectralTensor_add, show Y - (lineSpectralTensor D N M xHat ω +
      lineSpectralTensor D N M v ω) = (Y - lineSpectralTensor D N M xHat ω) -
      lineSpectralTensor D N M v ω from by module, norm_sub_sq (𝕜 := ℂ)]
    have hinner : inner ℂ (Y - lineSpectralTensor D N M xHat ω)
        (lineSpectralTensor D N M v ω) = ∑ m : Fin M, v m * starRingEnd ℂ (g m) := by
      rw [show lineSpectralTensor D N M v ω = ∑ m : Fin M, v m • steeringTensor D N (ω m) from rfl,
        inner_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_smul_right, ← inner_conj_symm, ← conjTranspose_steeringMatrix_mulVec_sub]
    have hconj : starRingEnd ℂ (∑ m : Fin M, v m * starRingEnd ℂ (g m)) =
        ∑ m : Fin M, starRingEnd ℂ (v m) * g m := by simp [map_sum, map_mul]
    rw [hinner, ← hconj, RCLike.conj_re]
  constructor
  · intro hg x
    have hv := hexpand (x - xHat)
    rw [add_sub_cancel] at hv
    have hg0 : (∑ m : Fin M, starRingEnd ℂ ((x - xHat) m) * g m) = 0 := by simp [g, hg]
    rw [hv, hg0, map_zero, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro hmin
    ext m; by_contra hgm
    let Nprod : ℝ := ∏ d : Fin D, (N d : ℝ)
    have hNprod_nn : 0 ≤ Nprod := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    let t : ℝ := 1 / (2 * (Nprod + 1))
    have ht_pos : 0 < t := by positivity
    let v : Fin M → ℂ := fun j ↦ if j = m then (t : ℂ) * g m else 0
    have hle := hmin (xHat + v)
    rw [hexpand v] at hle
    have hsum_v : (∑ j : Fin M, starRingEnd ℂ (v j) * g j) = ((t * ‖g m‖ ^ 2 : ℝ) : ℂ) := by
      have hterm (j : Fin M) : starRingEnd ℂ (v j) * g j =
          if j = m then ((t * ‖g m‖ ^ 2 : ℝ) : ℂ) else 0 := by
        by_cases hj : j = m
        · subst hj
          simp [v, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        · simp [v, hj]
      simp [hterm]
    have hd_norm : ‖lineSpectralTensor D N M v ω‖ ^ 2 = t ^ 2 * ‖g m‖ ^ 2 * Nprod := by
      have hvec : lineSpectralTensor D N M v ω = ((t : ℂ) * g m) • steeringTensor D N (ω m) := by
        simp [lineSpectralTensor_def, v]
      rw [hvec, norm_smul, norm_mul, Complex.norm_of_nonneg ht_pos.le, mul_pow, mul_pow,
        normSq_steeringTensor]
      push_cast [Nprod]; ring
    simp only [hsum_v, RCLike.re_to_complex, Complex.ofReal_re, hd_norm] at hle
    have hgn_pos : 0 < ‖g m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgm)
    have htN : t * Nprod < 1 := by
      dsimp [t]; rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
    have hneg : t * ‖g m‖ ^ 2 * (t * Nprod - 2) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos ht_pos hgn_pos) (by linarith)
    linarith

/-- Unconditional multi-frequency least-squares amplitude estimator obtained via orthogonal
projection onto the span of the candidate steering tensors. -/
noncomputable def multiFreqLSSolution {D : ℕ} (N : Fin D → ℕ) (M : ℕ)
    (Y : SignalTensor D N) (ω : Fin M → Fin D → ℝ) : Fin M → ℂ :=
  Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (Submodule.coe_mem ((Submodule.span ℂ
      (Set.range fun m : Fin M ↦ steeringTensor D N (ω m))).orthogonalProjectionOnto Y)))

theorem lineSpectralTensor_multiFreqLSSolution {D : ℕ} (N : Fin D → ℕ) (M : ℕ)
    (Y : SignalTensor D N) (ω : Fin M → Fin D → ℝ) :
    lineSpectralTensor D N M (multiFreqLSSolution N M Y ω) ω =
      (Submodule.span ℂ (Set.range fun m : Fin M ↦ steeringTensor D N (ω m))).starProjection Y := by
  rw [Submodule.starProjection_apply]
  exact Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (Submodule.coe_mem ((Submodule.span ℂ
      (Set.range fun m : Fin M ↦ steeringTensor D N (ω m))).orthogonalProjectionOnto Y)))

/-- The orthogonal-projection estimator `multiFreqLSSolution` satisfies the multi-frequency
least-squares normal equations unconditionally. -/
theorem multiFreqLSSolution_normalEq {D : ℕ} (N : Fin D → ℕ) (M : ℕ)
    (Y : SignalTensor D N) (ω : Fin M → Fin D → ℝ) :
    (steeringMatrix D N M ω)ᴴ *ᵥ
        ((vectorizeTensor D N Y).ofLp -
          (steeringMatrix D N M ω) *ᵥ multiFreqLSSolution N M Y ω) = 0 := by
  ext m; rw [conjTranspose_steeringMatrix_mulVec_sub, lineSpectralTensor_multiFreqLSSolution]
  let V := Submodule.span ℂ (Set.range fun j : Fin M ↦ steeringTensor D N (ω j))
  have horth := V.sub_starProjection_mem_orthogonal Y
  rw [Submodule.mem_orthogonal] at horth
  exact horth (steeringTensor D N (ω m)) (Submodule.subset_span ⟨m, rfl⟩)

/-- Global least-squares optimality of `multiFreqLSSolution` over all amplitude vectors. -/
theorem multiFreqLSSolution_isMin {D : ℕ} (N : Fin D → ℕ) (M : ℕ)
    (Y : SignalTensor D N) (ω : Fin M → Fin D → ℝ) (x : Fin M → ℂ) :
    multiFreqLSObjective N M Y ω (multiFreqLSSolution N M Y ω) ≤
      multiFreqLSObjective N M Y ω x :=
  (multiFreqLS_normalEq_iff_isMin N M Y ω (multiFreqLSSolution N M Y ω)).mp
    (multiFreqLSSolution_normalEq N M Y ω) x

end LeastSquaresEstimation

section NewtonRefinement

/-- Spectral correlation objective $S(\boldsymbol{\omega}) =
|\langle \mathcal{A}(\boldsymbol{\omega}), \mathcal{Y}_{\mathrm{r}} \rangle|^2$. -/
noncomputable def spectralCorrelation {D : ℕ} (N : Fin D → ℕ) (Yres : SignalTensor D N)
    (ω : Fin D → ℝ) : ℝ :=
  ‖inner ℂ (steeringTensor D N ω) Yres‖ ^ 2

/-- One-dimensional spectral correlation objective
$S(\omega) = |\langle \mathbf{a}_P(\omega), \mathbf{y}_{\mathrm{r}} \rangle|^2$. -/
noncomputable def spectralCorrelation1D (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) : ℝ :=
  ‖inner ℂ (steeringVec P ω) y‖ ^ 2

/-- Coordinate-$d$ fiber projection of `Yres` at frequency vector `ω`. -/
noncomputable def fiberProjection {D : ℕ} (N : Fin D → ℕ) (Yres : SignalTensor D N)
    (ω : Fin D → ℝ) (d : Fin D) : EuclideanSpace ℂ (Fin (N d)) :=
  WithLp.toLp 2 fun p : Fin (N d) ↦
    ∑ n : ∀ j : Fin D, Fin (N j),
      if n d = p then
        Yres n * ∏ j ∈ Finset.univ.erase d,
          starRingEnd ℂ (steeringVec (N j) (ω j) (n j))
      else 0

/-- Varying coordinate `d` of `ω` in `spectralCorrelation N Yres` reduces identically to the 1D
spectral correlation `spectralCorrelation1D` along `fiberProjection N Yres ω d`. -/
theorem spectralCorrelation_update_eq {D : ℕ} (N : Fin D → ℕ) (Yres : SignalTensor D N)
    (ω : Fin D → ℝ) (d : Fin D) (θ : ℝ) :
    spectralCorrelation N Yres (Function.update ω d θ) =
      spectralCorrelation1D (N d) (fiberProjection N Yres ω d) θ := by
  dsimp only [spectralCorrelation, spectralCorrelation1D]; congr 2
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hterm (n : ∀ j : Fin D, Fin (N j)) :
      inner ℂ (steeringTensor D N (Function.update ω d θ) n) (Yres n) =
        ∑ p : Fin (N d), if n d = p then
          (Yres n * ∏ j ∈ Finset.univ.erase d,
            starRingEnd ℂ (steeringVec (N j) (ω j) (n j))) *
            starRingEnd ℂ (steeringVec (N d) θ p) else 0 := by
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h,
      RCLike.inner_apply, steeringTensor_apply, map_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d), Function.update_self]
    have hprod : (∏ j ∈ Finset.univ.erase d,
        starRingEnd ℂ (steeringVec (N j) (Function.update ω d θ j) (n j))) =
        ∏ j ∈ Finset.univ.erase d, starRingEnd ℂ (steeringVec (N j) (ω j) (n j)) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [RCLike.inner_apply, fiberProjection]; dsimp; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; split_ifs <;> simp

private lemma corrInner1D_eq_sum (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) :
    inner ℂ (steeringVec P ω) y =
      ∑ p : Fin P, y p * Complex.exp (-Complex.I * (p : ℂ) * (ω : ℂ)) := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [RCLike.inner_apply, steeringVec_apply, ← Complex.exp_conj]; congr 2; simp [mul_assoc]

/-- First derivative of $\omega \mapsto \langle \mathbf{a}_P(\omega), \mathbf{y} \rangle$. -/
noncomputable def corrInner1DDeriv (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) : ℂ :=
  ∑ p : Fin P, (-Complex.I * (p : ℂ)) * y p * Complex.exp (-Complex.I * (p : ℂ) * (ω : ℂ))

/-- Second derivative of $\omega \mapsto \langle \mathbf{a}_P(\omega), \mathbf{y} \rangle$. -/
noncomputable def corrInner1DSecondDeriv (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) : ℂ :=
  ∑ p : Fin P, (-((p : ℂ) ^ 2)) * y p * Complex.exp (-Complex.I * (p : ℂ) * (ω : ℂ))

/-- First derivative of $S(\omega) = |\langle \mathbf{a}_P(\omega), \mathbf{y} \rangle|^2$. -/
noncomputable def spectralCorrelation1DDeriv (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) : ℝ :=
  2 * (starRingEnd ℂ (inner ℂ (steeringVec P ω) y) * corrInner1DDeriv P y ω).re

/-- Second derivative of $S(\omega) = |\langle \mathbf{a}_P(\omega), \mathbf{y} \rangle|^2$. -/
noncomputable def spectralCorrelation1DSecondDeriv (P : ℕ) (y : EuclideanSpace ℂ (Fin P))
    (ω : ℝ) : ℝ :=
  2 * (‖corrInner1DDeriv P y ω‖ ^ 2 +
    (starRingEnd ℂ (inner ℂ (steeringVec P ω) y) * corrInner1DSecondDeriv P y ω).re)

private lemma hasDerivAt_const_mul_ofReal (c : ℂ) (ω : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c ω := by
  simpa using (Complex.ofRealCLM.hasDerivAt.const_mul c :
    HasDerivAt (fun t : ℝ ↦ c * Complex.ofRealCLM t) _ ω)

private lemma corrInner1D_hasDerivAt (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) :
    HasDerivAt (fun t : ℝ ↦ inner ℂ (steeringVec P t) y) (corrInner1DDeriv P y ω) ω := by
  simp_rw [corrInner1D_eq_sum]
  rw [show corrInner1DDeriv P y ω = ∑ p : Fin P,
      y p * (Complex.exp (-Complex.I * (p : ℂ) * (ω : ℂ)) * (-Complex.I * (p : ℂ))) from
    Finset.sum_congr rfl fun p _ ↦ by ring]
  exact HasDerivAt.fun_sum fun p _ ↦
    (hasDerivAt_const_mul_ofReal (-Complex.I * (p : ℂ)) ω).cexp.const_mul (y p)

private lemma corrInner1DDeriv_hasDerivAt (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) :
    HasDerivAt (corrInner1DDeriv P y) (corrInner1DSecondDeriv P y ω) ω := by
  have hterm (p : Fin P) : ((-Complex.I * (p : ℂ)) * y p) *
      (Complex.exp (-Complex.I * (p : ℂ) * (ω : ℂ)) * (-Complex.I * (p : ℂ))) =
      (-((p : ℂ) ^ 2)) * y p * Complex.exp (-Complex.I * (p : ℂ) * (ω : ℂ)) := by
    have hI : (-Complex.I * (p : ℂ)) * (-Complex.I * (p : ℂ)) = -((p : ℂ) ^ 2) := by
      calc _ = Complex.I ^ 2 * (p : ℂ) ^ 2 := by ring
        _ = -((p : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    rw [← hI]; ring
  rw [show corrInner1DSecondDeriv P y ω = ∑ p : Fin P, ((-Complex.I * (p : ℂ)) * y p) *
      (Complex.exp (-Complex.I * (p : ℂ) * (ω : ℂ)) * (-Complex.I * (p : ℂ))) from
    (Finset.sum_congr rfl fun p _ ↦ hterm p).symm]
  exact HasDerivAt.fun_sum fun p _ ↦
    (hasDerivAt_const_mul_ofReal (-Complex.I * (p : ℂ)) ω).cexp.const_mul
      ((-Complex.I * (p : ℂ)) * y p)

/-- Exact first derivative of `spectralCorrelation1D P y` at `ω`. -/
theorem spectralCorrelation1D_hasDerivAt (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) :
    HasDerivAt (spectralCorrelation1D P y) (spectralCorrelation1DDeriv P y ω) ω := by
  let F : ℝ → ℂ := fun t ↦ inner ℂ (steeringVec P t) y
  have hF := corrInner1D_hasDerivAt P y ω
  have hre : HasDerivAt (fun t ↦ (F t).re) (corrInner1DDeriv P y ω).re ω :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ω hF
  have him : HasDerivAt (fun t ↦ (F t).im) (corrInner1DDeriv P y ω).im ω :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ω hF
  have hsq : spectralCorrelation1D P y =
      (fun t ↦ (F t).re) * (fun t ↦ (F t).re) + (fun t ↦ (F t).im) * (fun t ↦ (F t).im) := by
    ext t; simp [spectralCorrelation1D, Complex.sq_norm, Complex.normSq_apply, F]
  rw [hsq]; convert (hre.mul hre).add (him.mul him) using 1
  simp only [spectralCorrelation1DDeriv, Complex.mul_re, Complex.conj_re, Complex.conj_im, F]; ring

/-- Exact second derivative of `spectralCorrelation1D P y` expressed via
`spectralCorrelation1DDeriv`. -/
theorem spectralCorrelation1DDeriv_hasDerivAt (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) :
    HasDerivAt (spectralCorrelation1DDeriv P y) (spectralCorrelation1DSecondDeriv P y ω) ω := by
  let F : ℝ → ℂ := fun t ↦ inner ℂ (steeringVec P t) y
  let F' : ℝ → ℂ := corrInner1DDeriv P y
  have hF := corrInner1D_hasDerivAt P y ω
  have hF' := corrInner1DDeriv_hasDerivAt P y ω
  have hre : HasDerivAt (fun t ↦ (F t).re) (F' ω).re ω :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ω hF
  have him : HasDerivAt (fun t ↦ (F t).im) (F' ω).im ω :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ω hF
  have hre' : HasDerivAt (fun t ↦ (F' t).re) (corrInner1DSecondDeriv P y ω).re ω :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ω hF'
  have him' : HasDerivAt (fun t ↦ (F' t).im) (corrInner1DSecondDeriv P y ω).im ω :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ω hF'
  have heq : spectralCorrelation1DDeriv P y =
      2 * ((fun t ↦ (F t).re) * (fun t ↦ (F' t).re) +
        (fun t ↦ (F t).im) * (fun t ↦ (F' t).im)) := by
    ext t; simp only [spectralCorrelation1DDeriv, Pi.mul_apply, Pi.add_apply, Pi.ofNat_apply,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, F, F']; ring
  rw [heq]; convert ((hre.mul hre').add (him.mul him')).const_mul 2 using 1
  simp only [spectralCorrelation1DSecondDeriv, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, F, F']; ring

theorem deriv_spectralCorrelation1D_eq (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) :
    deriv (spectralCorrelation1D P y) = spectralCorrelation1DDeriv P y :=
  funext fun ω ↦ (spectralCorrelation1D_hasDerivAt P y ω).deriv

/-- Exact second derivative of `spectralCorrelation1D P y` at `ω`. -/
theorem spectralCorrelation1D_hasDerivAt_deriv (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) :
    HasDerivAt (deriv (spectralCorrelation1D P y)) (spectralCorrelation1DSecondDeriv P y ω) ω := by
  rw [deriv_spectralCorrelation1D_eq]; exact spectralCorrelation1DDeriv_hasDerivAt P y ω

/-- One-dimensional Newton step $\omega \mapsto \omega - S'(\omega)/S''(\omega)$ when
$S''(\omega) < 0$, and $\omega$ otherwise. -/
noncomputable def newtonRefineStep1D (P : ℕ) (y : EuclideanSpace ℂ (Fin P)) (ω : ℝ) : ℝ :=
  if spectralCorrelation1DSecondDeriv P y ω < 0 then
    ω - spectralCorrelation1DDeriv P y ω / spectralCorrelation1DSecondDeriv P y ω
  else ω

theorem newtonRefineStep1D_eq_of_neg {P : ℕ} {y : EuclideanSpace ℂ (Fin P)} {ω : ℝ}
    (hneg : spectralCorrelation1DSecondDeriv P y ω < 0) :
    newtonRefineStep1D P y ω =
      ω - deriv (spectralCorrelation1D P y) ω / deriv (deriv (spectralCorrelation1D P y)) ω := by
  dsimp only [newtonRefineStep1D]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h, deriv_spectralCorrelation1D_eq,
    (spectralCorrelation1DDeriv_hasDerivAt P y ω).deriv]

theorem newtonRefineStep1D_fixedPoint_of_deriv_eq_zero {P : ℕ}
    {y : EuclideanSpace ℂ (Fin P)} {ω : ℝ} (h0 : spectralCorrelation1DDeriv P y ω = 0) :
    newtonRefineStep1D P y ω = ω := by
  dsimp only [newtonRefineStep1D]; rw [h0]; split_ifs <;> simp

theorem newtonRefineStep1D_ascent {P : ℕ} {y : EuclideanSpace ℂ (Fin P)} {ω : ℝ}
    (hneg : spectralCorrelation1DSecondDeriv P y ω < 0)
    (hne : spectralCorrelation1DDeriv P y ω ≠ 0) :
    0 < (newtonRefineStep1D P y ω - ω) * spectralCorrelation1DDeriv P y ω := by
  dsimp only [newtonRefineStep1D]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h]
  have hid : (ω - spectralCorrelation1DDeriv P y ω / spectralCorrelation1DSecondDeriv P y ω - ω) *
      spectralCorrelation1DDeriv P y ω =
      spectralCorrelation1DDeriv P y ω ^ 2 / (-spectralCorrelation1DSecondDeriv P y ω) := by
    field_simp [hneg.ne]; ring
  rw [hid]
  exact div_pos (sq_pos_of_ne_zero hne) (neg_pos.mpr hneg)

/-- DFT grid frequency vector corresponding to cell index `n`. -/
noncomputable def coarseFreq {D : ℕ} (N : Fin D → ℕ) (n : ∀ d : Fin D, Fin (N d)) : Fin D → ℝ :=
  fun d ↦ (n d : ℝ) * (2 * Real.pi / (N d : ℝ))

/-- Single coordinate-wise Newton sweep over all dimensions $d \in \mathrm{Fin}\ D$. -/
noncomputable def newtonRefineSweep {D : ℕ} (N : Fin D → ℕ) (Yres : SignalTensor D N)
    (ω : Fin D → ℝ) : Fin D → ℝ :=
  (List.finRange D).foldl (fun ωcur d ↦
    Function.update ωcur d (newtonRefineStep1D (N d) (fiberProjection N Yres ωcur d) (ωcur d))) ω

/-- Iterated coordinate-wise Newton refinement of a frequency vector `ω` on residual `Yres`. -/
noncomputable def newtonRefineFreq {D : ℕ} (N : Fin D → ℕ) (nNewton : ℕ)
    (Yres : SignalTensor D N) (ω : Fin D → ℝ) : Fin D → ℝ :=
  Nat.iterate (newtonRefineSweep N Yres) nNewton ω

/-- Single-component refinement: refines `ω₀` via `nNewton` Newton sweeps and sets amplitude. -/
noncomputable def singleRefinement {D : ℕ} (N : Fin D → ℕ) (nNewton : ℕ)
    (Yres : SignalTensor D N) (ω₀ : Fin D → ℝ) : SpectralComponent D :=
  let ωHat := newtonRefineFreq N nNewton Yres ω₀
  { amp := singleFreqLSAmplitude N Yres ωHat, freq := ωHat }

/-- Joint multi-frequency least-squares amplitude update on a candidate list `K`. -/
noncomputable def lsUpdateComponents {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N)
    (K : List (SpectralComponent D)) : List (SpectralComponent D) :=
  let ω : Fin K.length → Fin D → ℝ := fun k ↦ (K.get k).freq
  let xHat := multiFreqLSSolution N K.length Y ω
  List.ofFn fun k : Fin K.length ↦ { amp := xHat k, freq := ω k }

@[simp]
theorem lsUpdateComponents_length {D : ℕ} (N : Fin D → ℕ) (Y : SignalTensor D N)
    (K : List (SpectralComponent D)) : (lsUpdateComponents N Y K).length = K.length := by
  simp [lsUpdateComponents]

/-- Auxiliary prefix loop performing single-component leave-one-out Newton refinement over the
first `m` candidate components of `K`. -/
noncomputable def cyclicRefineAux {D : ℕ} (N : Fin D → ℕ) (nNewton : ℕ)
    (Y : SignalTensor D N) : ℕ → List (SpectralComponent D) → List (SpectralComponent D)
  | 0, K => K
  | m + 1, K =>
      let Kprev := cyclicRefineAux N nNewton Y m K
      if h : m < Kprev.length then
        let Yk := leaveOneOutResidual N Y Kprev ⟨m, h⟩
        Kprev.set m (singleRefinement N nNewton Yk (Kprev.get ⟨m, h⟩).freq)
      else Kprev

private lemma cyclicRefineAux_length {D : ℕ} (N : Fin D → ℕ) (nNewton : ℕ)
    (Y : SignalTensor D N) (m : ℕ) (K : List (SpectralComponent D)) :
    (cyclicRefineAux N nNewton Y m K).length = K.length := by
  induction m with | zero => rfl | succ m ih => simp only [cyclicRefineAux]; split_ifs <;> simp [ih]

/-- Cyclic Newton refinement over all components in `K`, followed by joint LS amplitude update. -/
noncomputable def cyclicRefineAndLS {D : ℕ} (N : Fin D → ℕ) (nNewton : ℕ)
    (Y : SignalTensor D N) (K : List (SpectralComponent D)) : List (SpectralComponent D) :=
  lsUpdateComponents N Y (cyclicRefineAux N nNewton Y K.length K)

@[simp]
theorem cyclicRefineAndLS_length {D : ℕ} (N : Fin D → ℕ) (nNewton : ℕ)
    (Y : SignalTensor D N) (K : List (SpectralComponent D)) :
    (cyclicRefineAndLS N nNewton Y K).length = K.length := by
  rw [cyclicRefineAndLS, lsUpdateComponents_length, cyclicRefineAux_length]

end NewtonRefinement

section GreedyMOEAndAlgorithm

/-- Soft CA-CFAR scores $\Delta_k$ evaluated on leave-one-out residuals of `K`. -/
noncomputable def componentCFARScores {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (α : ℝ) (K : List (SpectralComponent D)) : Fin K.length → ℝ :=
  fun k ↦ softCFARScore N refCells (leaveOneOutResidual N Y K k) α

/-- Greedy selection of $\hat{k} = \arg\min_k \Delta_k$ and $\Delta_{\hat{k}}$, or `none` if
`K` is empty. -/
noncomputable def minCFARComponent {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (α : ℝ) (K : List (SpectralComponent D)) :
    Option (Fin K.length × ℝ) :=
  if hK : 0 < K.length then
    let scores := componentCFARScores N refCells Y α K
    let kHat := Classical.choose (Finset.univ.exists_min_image scores ⟨⟨0, hK⟩, Finset.mem_univ _⟩)
    some (kHat, scores kHat)
  else none

theorem minCFARComponent_eq_none_iff {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (α : ℝ) (K : List (SpectralComponent D)) :
    minCFARComponent N refCells Y α K = none ↔ K = [] := by
  rw [minCFARComponent]; split_ifs with hK
  · simp [List.length_pos_iff_ne_nil.mp hK]
  · simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hK)]

theorem minCFARComponent_eq_some {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (α : ℝ) (K : List (SpectralComponent D))
    {kHat : Fin K.length} {Δmin : ℝ}
    (hmin : minCFARComponent N refCells Y α K = some (kHat, Δmin)) :
    Δmin = componentCFARScores N refCells Y α K kHat ∧
      ∀ k : Fin K.length, Δmin ≤ componentCFARScores N refCells Y α K k := by
  rw [minCFARComponent] at hmin; split_ifs at hmin with hK
  obtain ⟨rfl, rfl⟩ := Option.some.inj hmin
  exact ⟨rfl, fun k ↦ (Classical.choose_spec
    (Finset.univ.exists_min_image (componentCFARScores N refCells Y α K)
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩)).2 k (Finset.mem_univ k)⟩

theorem all_scores_nonneg_of_minCFARComponent {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (α : ℝ) (K : List (SpectralComponent D))
    (hnonneg : ∀ kHat Δmin, minCFARComponent N refCells Y α K = some (kHat, Δmin) → 0 ≤ Δmin) :
    ∀ k : Fin K.length, 0 ≤ componentCFARScores N refCells Y α K k := by
  intro k
  cases h : minCFARComponent N refCells Y α K with
  | none => rw [(minCFARComponent_eq_none_iff N refCells Y α K).mp h] at k; exact Fin.elim0 k
  | some p =>
      rcases p with ⟨kHat, Δmin⟩
      exact (hnonneg kHat Δmin h).trans ((minCFARComponent_eq_some N refCells Y α K h).2 k)

/-- State of the greedy Model Order Estimation (MOE) loop. -/
@[ext]
structure MOEState (D : ℕ) where
  /-- Current list of estimated sinusoidal components $(\hat{x}_k, \hat{\boldsymbol{\omega}}_k)$. -/
  components : List (SpectralComponent D)
  /-- Termination flag indicating whether the greedy MOE loop has halted. -/
  halted : Bool

instance (D : ℕ) : Inhabited (MOEState D) := ⟨⟨[], false⟩⟩

/-- Activation step of the greedy MOE loop: appends a refined peak component when
`components.length < Kmax` and the residual soft CFAR score is nonnegative, or halts otherwise. -/
noncomputable def moeActivationStep {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton : ℕ) (α : ℝ)
    (components : List (SpectralComponent D)) : MOEState D :=
  let Δnew := softCFARScore N refCells (residualTensor N Y components) α
  if components.length < Kmax ∧ 0 ≤ Δnew then
    let Yres := residualTensor N Y components
    let compNew := singleRefinement N nNewton Yres (coarseFreq N (peakCell N Yres))
    { components := components ++ [compNew], halted := false }
  else { components := components, halted := true }

/-- Single greedy MOE transition step: deactivates the minimum-score component when
$\Delta_{\hat{k}} < 0$ (followed by cyclic Newton refinement and joint LS), or tests the
residual for activation when all $\Delta_k \ge 0$, halting when $\Delta_{\mathrm{new}} < 0$
or the model order reaches `Kmax`. -/
noncomputable def moeTransitionStep {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton : ℕ) (α : ℝ) (state : MOEState D) : MOEState D :=
  if state.halted then state
  else
    match minCFARComponent N refCells Y α state.components with
    | some (kHat, Δmin) =>
        if Δmin < 0 then
          { components := cyclicRefineAndLS N nNewton Y (state.components.eraseIdx kHat),
            halted := false }
        else moeActivationStep N refCells Y Kmax nNewton α state.components
    | none => moeActivationStep N refCells Y Kmax nNewton α state.components

private lemma moeActivationStep_length_le {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton : ℕ) (α : ℝ)
    {comps : List (SpectralComponent D)} (hle : comps.length ≤ Kmax) :
    (moeActivationStep N refCells Y Kmax nNewton α comps).components.length ≤ Kmax := by
  dsimp [moeActivationStep]; split_ifs with hact
  · simpa using Nat.succ_le_of_lt hact.1
  · exact hle

theorem moeTransitionStep_length_le {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton : ℕ) (α : ℝ) {state : MOEState D}
    (hle : state.components.length ≤ Kmax) :
    (moeTransitionStep N refCells Y Kmax nNewton α state).components.length ≤ Kmax := by
  rw [moeTransitionStep]; split_ifs
  · exact hle
  · cases hmin : minCFARComponent N refCells Y α state.components with
    | none => exact moeActivationStep_length_le N refCells Y Kmax nNewton α hle
    | some p =>
        rcases p with ⟨kHat, Δmin⟩; dsimp; split_ifs
        · rw [cyclicRefineAndLS_length]
          exact (List.length_eraseIdx_le state.components kHat).trans hle
        · exact moeActivationStep_length_le N refCells Y Kmax nNewton α hle

/-- Bounded iterative execution of `moeTransitionStep` for at most `maxIter` iterations. -/
noncomputable def runMOELoop {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton maxIter : ℕ) (α : ℝ) (init : MOEState D) : MOEState D :=
  match maxIter with
  | 0 => init
  | n + 1 =>
      runMOELoop N refCells Y Kmax nNewton n α (moeTransitionStep N refCells Y Kmax nNewton α init)

@[simp]
theorem runMOELoop_zero {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton : ℕ) (α : ℝ) (init : MOEState D) :
    runMOELoop N refCells Y Kmax nNewton 0 α init = init := rfl

theorem runMOELoop_succ {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton n : ℕ) (α : ℝ) (init : MOEState D) :
    runMOELoop N refCells Y Kmax nNewton (n + 1) α init =
      runMOELoop N refCells Y Kmax nNewton n α
        (moeTransitionStep N refCells Y Kmax nNewton α init) := rfl

theorem runMOELoop_of_halted {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton maxIter : ℕ) (α : ℝ)
    {state : MOEState D} (hh : state.halted = true) :
    runMOELoop N refCells Y Kmax nNewton maxIter α state = state := by
  induction maxIter with
  | zero => rfl
  | succ n ih =>
      rw [runMOELoop_succ, show moeTransitionStep N refCells Y Kmax nNewton α state = state
        from by simp [moeTransitionStep, hh]]
      exact ih

/-- Candidate count invariant: whenever the MOE loop starts with at most `Kmax` components, the
candidate count remains `≤ Kmax` after any number of iterations. -/
theorem runMOELoop_length_le {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton maxIter : ℕ) (α : ℝ)
    {init : MOEState D} (hinit : init.components.length ≤ Kmax) :
    (runMOELoop N refCells Y Kmax nNewton maxIter α init).components.length ≤ Kmax := by
  induction maxIter generalizing init with
  | zero => exact hinit
  | succ n ih =>
      rw [runMOELoop_succ]; exact ih (moeTransitionStep_length_le N refCells Y Kmax nNewton α hinit)

private lemma moeActivationStep_halted_spec {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton : ℕ) (α : ℝ)
    {comps : List (SpectralComponent D)} {next : MOEState D}
    (hact : moeActivationStep N refCells Y Kmax nNewton α comps = next)
    (hh : next.halted = true) (hlt : next.components.length < Kmax) :
    next.components = comps ∧ softCFARScore N refCells (residualTensor N Y comps) α < 0 := by
  dsimp [moeActivationStep] at hact; split_ifs at hact with hcond
  · rw [← hact] at hh; simp at hh
  · rw [← hact] at hlt ⊢; exact ⟨rfl, lt_of_not_ge fun hge ↦ hcond ⟨hlt, hge⟩⟩

/-- Fixed-point optimality of `runMOELoop`: whenever the loop starts unhalted (`init.halted =
false`) and halts (`state.halted = true`) with strictly fewer than `Kmax` components, every
retained component has nonnegative soft CFAR score ($0 \le \Delta_k$) and the residual tensor has
strictly negative soft CFAR score ($\Delta_{\mathrm{new}} < 0$). -/
theorem runMOELoop_fixedPoint_spec {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton maxIter : ℕ) (α : ℝ)
    {init : MOEState D} (hinit : init.halted = false)
    (hhalted : (runMOELoop N refCells Y Kmax nNewton maxIter α init).halted = true)
    (hlt : (runMOELoop N refCells Y Kmax nNewton maxIter α init).components.length < Kmax) :
    (∀ k : Fin (runMOELoop N refCells Y Kmax nNewton maxIter α init).components.length,
      0 ≤ componentCFARScores N refCells Y α
        (runMOELoop N refCells Y Kmax nNewton maxIter α init).components k) ∧
    softCFARScore N refCells
      (residualTensor N Y (runMOELoop N refCells Y Kmax nNewton maxIter α init).components) α <
      0 := by
  induction maxIter generalizing init with
  | zero => rw [runMOELoop_zero] at hhalted; simp [hinit] at hhalted
  | succ n ih =>
      rw [runMOELoop_succ] at hhalted hlt ⊢
      let next := moeTransitionStep N refCells Y Kmax nNewton α init
      cases hnext : next.halted with
      | false => exact ih hnext hhalted hlt
      | true =>
          rw [runMOELoop_of_halted N refCells Y Kmax nNewton n α hnext] at hlt ⊢
          have hstep : moeTransitionStep N refCells Y Kmax nNewton α init = next := rfl
          rw [moeTransitionStep, ite_eq_right_iff.mpr fun hh ↦ absurd hh (by simp [hinit])] at hstep
          cases hmin : minCFARComponent N refCells Y α init.components with
          | none =>
              rw [hmin] at hstep
              obtain ⟨hcomp, hres⟩ :=
                moeActivationStep_halted_spec N refCells Y Kmax nNewton α hstep hnext hlt
              rw [hcomp]; refine ⟨fun k ↦ ?_, hres⟩
              rw [(minCFARComponent_eq_none_iff N refCells Y α init.components).mp hmin] at k
              exact Fin.elim0 k
          | some p =>
              rcases p with ⟨kHat, Δmin⟩; rw [hmin] at hstep; dsimp at hstep
              split_ifs at hstep with hneg
              · rw [← hstep] at hnext; simp at hnext
              · obtain ⟨hcomp, hres⟩ :=
                  moeActivationStep_halted_spec N refCells Y Kmax nNewton α hstep hnext hlt
                have hscores := (minCFARComponent_eq_some N refCells Y α init.components hmin).2
                rw [hcomp]; exact ⟨fun k ↦ (le_of_not_gt hneg).trans (hscores k), hres⟩

/-- NOMP initialization routine extracting `Kmax` refined candidate components. -/
noncomputable def nompInit {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Kmax nNewton : ℕ) (Y : SignalTensor D N) : List (SpectralComponent D) :=
  match Kmax with
  | 0 => []
  | k + 1 =>
      let prev := nompInit N k nNewton Y
      let Yres := residualTensor N Y prev
      cyclicRefineAndLS N nNewton Y
        (prev ++ [singleRefinement N nNewton Yres (coarseFreq N (peakCell N Yres))])

@[simp]
theorem nompInit_length {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Kmax nNewton : ℕ) (Y : SignalTensor D N) : (nompInit N Kmax nNewton Y).length = Kmax := by
  induction Kmax with | zero => rfl | succ k ih => simp [nompInit, cyclicRefineAndLS_length, ih]

/-- Full NOMP-CFAR algorithm combining NOMP initialization with the bounded greedy MOE loop. -/
noncomputable def runNOMPCFAR {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton maxIter : ℕ) (α : ℝ) : List (SpectralComponent D) :=
  (runMOELoop N refCells Y Kmax nNewton maxIter α
    { components := nompInit N Kmax nNewton Y, halted := false }).components

/-- Output cardinality bound for `runNOMPCFAR`: at most `Kmax` spectral components are returned. -/
theorem runNOMPCFAR_length_le {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton maxIter : ℕ) (α : ℝ) :
    (runNOMPCFAR N refCells Y Kmax nNewton maxIter α).length ≤ Kmax :=
  runMOELoop_length_le N refCells Y Kmax nNewton maxIter α (by simp [nompInit_length])

/-- Fixed-point optimality corollary for `runNOMPCFAR`. -/
theorem runNOMPCFAR_fixedPoint_spec {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (Y : SignalTensor D N) (Kmax nNewton maxIter : ℕ) (α : ℝ)
    (hhalted : (runMOELoop N refCells Y Kmax nNewton maxIter α
      { components := nompInit N Kmax nNewton Y, halted := false }).halted = true)
    (hlt : (runNOMPCFAR N refCells Y Kmax nNewton maxIter α).length < Kmax) :
    (∀ k : Fin (runNOMPCFAR N refCells Y Kmax nNewton maxIter α).length,
      0 ≤ componentCFARScores N refCells Y α (runNOMPCFAR N refCells Y Kmax nNewton maxIter α) k) ∧
    softCFARScore N refCells
      (residualTensor N Y (runNOMPCFAR N refCells Y Kmax nNewton maxIter α)) α < 0 :=
  runMOELoop_fixedPoint_spec N refCells Y Kmax nNewton maxIter α rfl hhalted hlt

private lemma steeringTensor_coarseFreq {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (k₀ : ∀ d : Fin D, Fin (N d)) :
    steeringTensor D N (coarseFreq N k₀) =
      ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ) •
        normalizedIDFT N (WithLp.toLp 2 fun k ↦ if k = k₀ then (1 : ℂ) else 0) := by
  have hprod_pos : 0 < ∏ d : Fin D, (N d : ℝ) :=
    Finset.prod_pos fun d _ ↦ Nat.cast_pos.mpr (NeZero.pos (N d))
  have hc_ne : ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hprod_pos).ne'
  ext n
  rw [steeringTensor_apply, PiLp.smul_apply, smul_eq_mul, normalizedIDFT_apply]
  dsimp only
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [steeringVec_apply, coarseFreq]
  congr 1
  push_cast
  ring

private lemma normalizedDFT_steeringTensor_coarseFreq {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (k₀ : ∀ d : Fin D, Fin (N d)) :
    normalizedDFT N (steeringTensor D N (coarseFreq N k₀)) =
      ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ) •
        WithLp.toLp 2 (fun k ↦ if k = k₀ then (1 : ℂ) else 0) := by
  rw [steeringTensor_coarseFreq, normalizedDFT_smul, normalizedDFT_normalizedIDFT]

private lemma inner_steeringTensor_coarseFreq {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (k₁ k₂ : ∀ d : Fin D, Fin (N d)) :
    inner ℂ (steeringTensor D N (coarseFreq N k₁)) (steeringTensor D N (coarseFreq N k₂)) =
      if k₁ = k₂ then ∏ d : Fin D, (N d : ℂ) else 0 := by
  rw [← inner_normalizedDFT N, normalizedDFT_steeringTensor_coarseFreq,
    normalizedDFT_steeringTensor_coarseFreq, inner_smul_left, inner_smul_right, PiLp.inner_apply]
  have hsum : (∑ k : ∀ d : Fin D, Fin (N d),
      inner ℂ (if k = k₁ then (1 : ℂ) else 0) (if k = k₂ then (1 : ℂ) else 0)) =
      if k₁ = k₂ then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single k₁]
    · by_cases h : k₁ = k₂ <;> simp [h]
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ k₁) hm
  have hprod_nn : 0 ≤ ∏ d : Fin D, (N d : ℝ) :=
    Finset.prod_nonneg fun d _ ↦ Nat.cast_nonneg _
  have hc : starRingEnd ℂ ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ) = ∏ d : Fin D, (N d : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hprod_nn]
    simp
  rw [hsum]; split_ifs with h
  · rw [mul_one]; exact hc
  · simp

private lemma singleFreqLSAmplitude_coarseFreq {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Y : SignalTensor D N) (k₀ : ∀ d : Fin D, Fin (N d)) :
    singleFreqLSAmplitude N Y (coarseFreq N k₀) =
      ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ)⁻¹ * normalizedDFT N Y k₀ := by
  have hprod_pos : 0 < ∏ d : Fin D, (N d : ℝ) :=
    Finset.prod_pos fun d _ ↦ Nat.cast_pos.mpr (NeZero.pos (N d))
  have hc_ne : ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hprod_pos).ne'
  rw [singleFreqLSAmplitude, ← inner_normalizedDFT N, normalizedDFT_steeringTensor_coarseFreq,
    inner_smul_left, PiLp.inner_apply]
  have hsum : (∑ k : ∀ d : Fin D, Fin (N d),
      inner ℂ (if k = k₀ then (1 : ℂ) else 0) (normalizedDFT N Y k)) =
      normalizedDFT N Y k₀ := by
    simp [RCLike.inner_apply]
  have hsq : ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt (∏ d : Fin D, (N d : ℝ)) : ℝ) : ℂ) = ∏ d : Fin D, (N d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hprod_pos.le]; simp
  rw [hsum, Complex.conj_ofReal, ← hsq]
  field_simp [hc_ne]

private lemma multiFreqLSSolution_of_orthogonal {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    {M : ℕ} (Y : SignalTensor D N) (ω : Fin M → Fin D → ℝ)
    (horth : ∀ i j : Fin M, i ≠ j →
      inner ℂ (steeringTensor D N (ω i)) (steeringTensor D N (ω j)) = 0) (m : Fin M) :
    multiFreqLSSolution N M Y ω m = singleFreqLSAmplitude N Y (ω m) := by
  have hm := congr_fun (multiFreqLSSolution_normalEq N M Y ω) m
  rw [Pi.zero_apply, conjTranspose_steeringMatrix_mulVec_sub, inner_sub_right,
    lineSpectralTensor_def, inner_sum] at hm
  have hsum : (∑ j : Fin M, inner ℂ (steeringTensor D N (ω m))
      (multiFreqLSSolution N M Y ω j • steeringTensor D N (ω j))) =
      multiFreqLSSolution N M Y ω m * ∏ d : Fin D, (N d : ℂ) := by
    rw [Finset.sum_eq_single m]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← map_pow, normSq_steeringTensor]
      push_cast; ring
    · intro j _ hjm
      rw [inner_smul_right, horth m j hjm.symm, mul_zero]
    · intro hm_mem; exact absurd (Finset.mem_univ m) hm_mem
  rw [hsum, sub_eq_zero] at hm
  have hprod_ne : (∏ d : Fin D, (N d : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun d _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (N d))
  rw [singleFreqLSAmplitude, hm, mul_comm (multiFreqLSSolution N M Y ω m) _, ← mul_assoc,
    inv_mul_cancel₀ hprod_ne, one_mul]

private lemma cyclicRefineAndLS_eq_of_orthogonal {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (Y : SignalTensor D N) (K : List (SpectralComponent D))
    (horth : ∀ i j : Fin K.length, i ≠ j →
      inner ℂ (steeringTensor D N (K.get i).freq) (steeringTensor D N (K.get j).freq) = 0)
    (hamp : ∀ i : Fin K.length, singleFreqLSAmplitude N Y (K.get i).freq = (K.get i).amp) :
    cyclicRefineAndLS N 0 Y K = K := by
  have hloo (i : Fin K.length) :
      singleFreqLSAmplitude N (leaveOneOutResidual N Y K i) (K.get i).freq = (K.get i).amp := by
    rw [← hamp i, singleFreqLSAmplitude, singleFreqLSAmplitude]; congr 1
    rw [leaveOneOutResidual, residualTensor, list_map_sum_eq_sum_fin, inner_add_right,
      inner_sub_right, inner_sum]
    have hsum : (∑ j : Fin K.length, inner ℂ (steeringTensor D N (K.get i).freq)
        ((K.get j).amp • steeringTensor D N (K.get j).freq)) =
        inner ℂ (steeringTensor D N (K.get i).freq)
          ((K.get i).amp • steeringTensor D N (K.get i).freq) := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [inner_smul_right, horth i j hji.symm, mul_zero]
    rw [hsum]; ring
  have haux : ∀ m ≤ K.length, cyclicRefineAux N 0 Y m K = K := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [cyclicRefineAux, ih (Nat.le_of_succ_le hm)]
        split_ifs with hlt
        · dsimp only
          have hsr : singleRefinement N 0 (leaveOneOutResidual N Y K ⟨m, hlt⟩)
              (K.get ⟨m, hlt⟩).freq = K.get ⟨m, hlt⟩ := by
            ext
            · simpa [singleRefinement, newtonRefineFreq, List.get_eq_getElem] using hloo ⟨m, hlt⟩
            · simp [singleRefinement, newtonRefineFreq, List.get_eq_getElem]
          rw [hsr]
          apply List.ext_getElem (by simp)
          intro j hj _
          by_cases hjm : m = j
          · subst hjm; simp
          · simp
        · exact absurd hm hlt
  rw [cyclicRefineAndLS, haux K.length le_rfl]
  refine List.ext_getElem (lsUpdateComponents_length N Y K) fun i _ hi₂ ↦ ?_
  have hsol := multiFreqLSSolution_of_orthogonal N Y (fun k : Fin K.length ↦ (K.get k).freq)
    horth ⟨i, hi₂⟩
  simp only [lsUpdateComponents, List.getElem_ofFn]
  ext
  · simpa [List.get_eq_getElem] using hsol.trans (hamp ⟨i, hi₂⟩)
  · simp [List.get_eq_getElem]

private lemma peakCell_eq_of_strictMax {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    {Y : SignalTensor D N} {k₀ : ∀ d : Fin D, Fin (N d)}
    (hstrict : ∀ k, k ≠ k₀ → ‖normalizedDFT N Y k‖ ^ 2 < ‖normalizedDFT N Y k₀‖ ^ 2) :
    peakCell N Y = k₀ :=
  by_contra fun hne ↦
    lt_irrefl _ (lt_of_lt_of_le (hstrict _ hne) (normSq_normalizedDFT_le_peakCell N Y k₀))

private lemma normalizedDFT_sub {D : ℕ} (N : Fin D → ℕ) (X Y : SignalTensor D N) :
    normalizedDFT N (X - Y) = normalizedDFT N X - normalizedDFT N Y := by
  rw [sub_eq_add_neg, normalizedDFT_add, show -Y = (-1 : ℂ) • Y from by simp,
    normalizedDFT_smul, neg_one_smul, sub_eq_add_neg]

private lemma softCFARScore_pos_of_gt {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    {Y : SignalTensor D N} {α : ℝ} (hα : 0 < α) (hgt : α < cfarTestStat N refCells Y) :
    0 < softCFARScore N refCells Y α :=
  (softCFARScore_pos_iff N refCells Y hα).mpr hgt

private lemma softCFARScore_neg_of_lt {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    {Y : SignalTensor D N} {α : ℝ} (hpos : 0 < cfarTestStat N refCells Y)
    (hlt : cfarTestStat N refCells Y < α) :
    softCFARScore N refCells Y α < 0 := by
  rw [softCFARScore_eq_logb_cfarTestStat, Real.logb]
  have hα : 0 < α := hpos.trans hlt
  exact mul_neg_of_pos_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (Real.log_neg (div_pos hpos hα) ((div_lt_one hα).mpr hlt))
      (Real.log_pos (by norm_num)))

private theorem runNOMPCFAR_fixedPoint_witness_aux
    (Y spec : SignalTensor 1 (fun _ ↦ 4))
    (hspec : ∀ k : ∀ _ : Fin 1, Fin 4, spec k =
      if (k 0 : ℕ) = 0 then (10 : ℂ) else if (k 0 : ℕ) = 1 then (2 : ℂ) else 1)
    (hY : normalizedDFT (fun _ ↦ 4) Y = spec) :
    let N : Fin 1 → ℕ := fun _ ↦ 4
    let refCells : (∀ d : Fin 1, Fin (N d)) → Finset (∀ d : Fin 1, Fin (N d)) :=
      fun k ↦ Finset.univ.erase k
    let init : MOEState 1 := { components := nompInit N 2 0 Y, halted := false }
    (runMOELoop N refCells Y 2 0 2 8 init).halted = true ∧
      (runNOMPCFAR N refCells Y 2 0 2 8).length = 1 ∧
      (runNOMPCFAR N refCells Y 2 0 2 8).length < 2 ∧
      (∀ k : Fin (runNOMPCFAR N refCells Y 2 0 2 8).length,
        0 ≤ componentCFARScores N refCells Y 8 (runNOMPCFAR N refCells Y 2 0 2 8) k) ∧
      softCFARScore N refCells
        (residualTensor N Y (runNOMPCFAR N refCells Y 2 0 2 8)) 8 < 0 := by
  let N : Fin 1 → ℕ := fun _ ↦ 4
  let refCells : (∀ d : Fin 1, Fin (N d)) → Finset (∀ d : Fin 1, Fin (N d)) :=
    fun k ↦ Finset.univ.erase k
  let init : MOEState 1 := { components := nompInit N 2 0 Y, halted := false }
  change (runMOELoop N refCells Y 2 0 2 8 init).halted = true ∧
    (runNOMPCFAR N refCells Y 2 0 2 8).length = 1 ∧
    (runNOMPCFAR N refCells Y 2 0 2 8).length < 2 ∧
    (∀ k : Fin (runNOMPCFAR N refCells Y 2 0 2 8).length,
      0 ≤ componentCFARScores N refCells Y 8 (runNOMPCFAR N refCells Y 2 0 2 8) k) ∧
    softCFARScore N refCells (residualTensor N Y (runNOMPCFAR N refCells Y 2 0 2 8)) 8 < 0
  let k₀ : ∀ _ : Fin 1, Fin 4 := fun _ ↦ 0
  let k₁ : ∀ _ : Fin 1, Fin 4 := fun _ ↦ 1
  have hk₀₁ : k₀ ≠ k₁ := fun h ↦ by
    have h0 := congrArg (fun f : ∀ _ : Fin 1, Fin 4 ↦ (f 0 : ℕ)) h
    simp [k₀, k₁] at h0
  let c₀ : SpectralComponent 1 := { amp := 5, freq := coarseFreq N k₀ }
  let c₁ : SpectralComponent 1 := { amp := 1, freq := coarseFreq N k₁ }
  have hsqrt : Real.sqrt (∏ d : Fin 1, (N d : ℝ)) = 2 := by
    rw [Fin.prod_univ_one]
    rw [show (N 0 : ℝ) = 2 ^ 2 by dsimp [N]; norm_num, Real.sqrt_sq zero_le_two]
  have hdft_Y : ∀ k : ∀ _ : Fin 1, Fin 4, normalizedDFT N Y k =
      if (k 0 : ℕ) = 0 then (10 : ℂ) else if (k 0 : ℕ) = 1 then (2 : ℂ) else 1 := fun k ↦ by
    rw [hY, hspec]
  have hamp0 : singleFreqLSAmplitude N Y c₀.freq = c₀.amp := by
    rw [show c₀.freq = coarseFreq N k₀ from rfl, singleFreqLSAmplitude_coarseFreq, hsqrt, hdft_Y]
    simp [k₀, c₀]; norm_num
  have hamp1 : singleFreqLSAmplitude N Y c₁.freq = c₁.amp := by
    rw [show c₁.freq = coarseFreq N k₁ from rfl, singleFreqLSAmplitude_coarseFreq, hsqrt, hdft_Y]
    simp [k₁, c₁]
  have hcy1 : cyclicRefineAndLS N 0 Y [c₀] = [c₀] :=
    cyclicRefineAndLS_eq_of_orthogonal N Y [c₀]
      (fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd rfl hab)
      (fun i ↦ by fin_cases i; exact hamp0)
  have hcy2 : cyclicRefineAndLS N 0 Y [c₀, c₁] = [c₀, c₁] :=
    cyclicRefineAndLS_eq_of_orthogonal N Y [c₀, c₁]
      (fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          simp [c₀, c₁, inner_steeringTensor_coarseFreq, hk₀₁, hk₀₁.symm] at hab ⊢)
      (fun i ↦ by
        fin_cases i
        · exact hamp0
        · exact hamp1)
  have hdft_c₀ : ∀ k : ∀ _ : Fin 1, Fin 4,
      normalizedDFT N (c₀.amp • steeringTensor 1 N c₀.freq) k =
        if k = k₀ then (10 : ℂ) else 0 := by
    intro k
    rw [normalizedDFT_smul, normalizedDFT_steeringTensor_coarseFreq, hsqrt]
    simp [c₀]; split_ifs <;> norm_num
  have hdft_c₁ : ∀ k : ∀ _ : Fin 1, Fin 4,
      normalizedDFT N (c₁.amp • steeringTensor 1 N c₁.freq) k =
        if k = k₁ then (2 : ℂ) else 0 := by
    intro k
    rw [normalizedDFT_smul, normalizedDFT_steeringTensor_coarseFreq, hsqrt]
    simp [c₁]
  have hfin : ∀ k : ∀ _ : Fin 1, Fin 4,
      (k 0 : ℕ) = 0 ∨ (k 0 : ℕ) = 1 ∨ (k 0 : ℕ) = 2 ∨ (k 0 : ℕ) = 3 := fun k ↦ by
    have hk := (k 0).isLt; omega
  have hk₀_val : (k₀ 0 : ℕ) = 0 := rfl
  have hk₁_val : (k₁ 0 : ℕ) = 1 := rfl
  have hkeq0 (k : ∀ d : Fin 1, Fin (N d)) (h0 : (k 0 : ℕ) = 0) : k = k₀ :=
    funext fun d ↦ by
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd; exact Fin.ext (h0.trans hk₀_val.symm)
  have hkeq1 (k : ∀ d : Fin 1, Fin (N d)) (h1 : (k 0 : ℕ) = 1) : k = k₁ :=
    funext fun d ↦ by
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd; exact Fin.ext (h1.trans hk₁_val.symm)
  have hpow_Y : ∀ k : ∀ _ : Fin 1, Fin 4, ‖normalizedDFT N Y k‖ ^ 2 =
      if (k 0 : ℕ) = 0 then (100 : ℝ) else if (k 0 : ℕ) = 1 then 4 else 1 := by
    intro k; rw [hdft_Y k]
    rcases hfin k with h | h | h | h <;> simp [h] <;> norm_num
  have hpeak_Y : peakCell N Y = k₀ := peakCell_eq_of_strictMax N fun k hk ↦ by
    have hk0 : (k 0 : ℕ) ≠ 0 := fun h0 ↦ hk (hkeq0 k h0)
    rw [hpow_Y k, hpow_Y k₀]; simp [k₀, hk0]; split_ifs <;> norm_num
  have hdft_res0 : ∀ k : ∀ _ : Fin 1, Fin 4, normalizedDFT N (residualTensor N Y [c₀]) k =
      if (k 0 : ℕ) = 0 then (0 : ℂ) else if (k 0 : ℕ) = 1 then (2 : ℂ) else 1 := by
    intro k
    rw [residualTensor, List.map_singleton, List.sum_singleton, normalizedDFT_sub, PiLp.sub_apply,
      hdft_Y k, hdft_c₀ k]
    by_cases hk0 : (k 0 : ℕ) = 0
    · have hkeq : k = k₀ := hkeq0 k hk0
      subst hkeq; dsimp [k₀]; norm_num
    · have hkne : k ≠ k₀ := fun h ↦ hk0 (by rw [h]; rfl)
      simp [hk0, hkne]
  have hpow_res0 : ∀ k : ∀ _ : Fin 1, Fin 4,
      ‖normalizedDFT N (residualTensor N Y [c₀]) k‖ ^ 2 =
        if (k 0 : ℕ) = 0 then (0 : ℝ) else if (k 0 : ℕ) = 1 then 4 else 1 := by
    intro k; rw [hdft_res0 k]
    rcases hfin k with h | h | h | h <;> simp [h]; norm_num
  have hpeak_res0 : peakCell N (residualTensor N Y [c₀]) = k₁ :=
    peakCell_eq_of_strictMax N fun k hk ↦ by
      have hk1 : (k 0 : ℕ) ≠ 1 := fun h1 ↦ hk (hkeq1 k h1)
      rw [hpow_res0 k, hpow_res0 k₁]; simp [k₁, hk1]; split_ifs <;> norm_num
  have hinit1 : nompInit N 1 0 Y = [c₀] := by
    have hsr0 : singleRefinement N 0 Y (coarseFreq N k₀) = c₀ := by
      ext <;> simp [singleRefinement, newtonRefineFreq, hamp0, c₀]
    rw [nompInit, nompInit, List.nil_append, residualTensor_nil, hpeak_Y, hsr0, hcy1]
  have hinit2 : nompInit N 2 0 Y = [c₀, c₁] := by
    have hamp_res0 : singleFreqLSAmplitude N (residualTensor N Y [c₀]) (coarseFreq N k₁) =
        c₁.amp := by
      rw [singleFreqLSAmplitude_coarseFreq, hsqrt, hdft_res0 k₁]; simp [k₁, c₁]
    have hsr1 : singleRefinement N 0 (residualTensor N Y [c₀]) (coarseFreq N k₁) = c₁ := by
      ext <;> simp [singleRefinement, newtonRefineFreq, hamp_res0, c₁]
    rw [nompInit, hinit1, hpeak_res0, hsr1, List.singleton_append, hcy2]
  have hdft_loo0 : ∀ k : ∀ _ : Fin 1, Fin 4,
      normalizedDFT N (leaveOneOutResidual N Y [c₀, c₁] 0) k =
        if (k 0 : ℕ) = 0 then (10 : ℂ) else if (k 0 : ℕ) = 1 then 0 else 1 := by
    intro k
    rw [leaveOneOutResidual_eq_residualTensor_eraseIdx, Fin.val_zero, List.eraseIdx_zero,
      List.tail_cons, residualTensor, List.map_singleton, List.sum_singleton, normalizedDFT_sub,
      PiLp.sub_apply, hdft_Y k, hdft_c₁ k]
    by_cases hk1 : (k 0 : ℕ) = 1
    · have hkeq : k = k₁ := hkeq1 k hk1
      subst hkeq; dsimp [k₁]; norm_num
    · have hkne : k ≠ k₁ := fun h ↦ hk1 (by rw [h]; rfl)
      simp [hk1, hkne]
  have hpow_loo0 : ∀ k : ∀ _ : Fin 1, Fin 4,
      ‖normalizedDFT N (leaveOneOutResidual N Y [c₀, c₁] 0) k‖ ^ 2 =
        if (k 0 : ℕ) = 0 then (100 : ℝ) else if (k 0 : ℕ) = 1 then 0 else 1 := by
    intro k; rw [hdft_loo0 k]
    rcases hfin k with h | h | h | h <;> simp [h]; norm_num
  have hpeak_loo0 : peakCell N (leaveOneOutResidual N Y [c₀, c₁] 0) = k₀ :=
    peakCell_eq_of_strictMax N fun k hk ↦ by
      have hk0 : (k 0 : ℕ) ≠ 0 := fun h0 ↦ hk (hkeq0 k h0)
      rw [hpow_loo0 k, hpow_loo0 k₀]; simp [k₀, hk0]; split_ifs <;> norm_num
  have hcard_univ : (Finset.univ : Finset (∀ d : Fin 1, Fin (N d))).card = 4 := by
    rw [Finset.card_univ, Fintype.card_pi, Fin.prod_univ_one]; simp [N]
  have hcard_erase (k : ∀ d : Fin 1, Fin (N d)) : ((refCells k).card : ℝ) = 3 := by
    dsimp only [refCells]
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), hcard_univ]; norm_num
  have hsum_all (f : (∀ d : Fin 1, Fin (N d)) → ℝ) (k : ∀ d : Fin 1, Fin (N d)) :
      ∑ n ∈ refCells k, f n = (∑ n : ∀ d : Fin 1, Fin (N d), f n) - f k := by
    dsimp only [refCells]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]
  have hsum_univ_pi (f : (∀ d : Fin 1, Fin (N d)) → ℝ) :
      ∑ n : ∀ d : Fin 1, Fin (N d), f n =
        f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2) + f (fun _ ↦ 3) := by
    let e : Fin 4 ≃ (∀ d : Fin 1, Fin (N d)) :=
      { toFun := fun j _ ↦ j
        invFun := fun g ↦ g 0
        left_inv := fun j ↦ rfl
        right_inv := fun g ↦ by ext d; fin_cases d; rfl }
    rw [← Equiv.sum_comp e, Fin.sum_univ_four]
    simp [e]
  have hstat_loo0 : cfarTestStat N refCells (leaveOneOutResidual N Y [c₀, c₁] 0) = 150 := by
    rw [cfarTestStat_def, caNoiseVarEst_def, hpeak_loo0, hcard_erase, hsum_all, hsum_univ_pi]
    simp only [hpow_loo0]
    norm_num [k₀]
  have hloo1_eq : leaveOneOutResidual N Y [c₀, c₁] 1 = residualTensor N Y [c₀] := by
    rw [leaveOneOutResidual_eq_residualTensor_eraseIdx]; rfl
  have hstat_res0 : cfarTestStat N refCells (residualTensor N Y [c₀]) = 6 := by
    rw [cfarTestStat_def, caNoiseVarEst_def, hpeak_res0, hcard_erase, hsum_all, hsum_univ_pi]
    simp only [hpow_res0]
    norm_num [k₁]
  have hstat_Y : cfarTestStat N refCells Y = 50 := by
    rw [cfarTestStat_def, caNoiseVarEst_def, hpeak_Y, hcard_erase, hsum_all, hsum_univ_pi]
    simp only [hpow_Y]
    norm_num [k₀]
  have hscore2_0 : 0 < componentCFARScores N refCells Y 8 [c₀, c₁] 0 := by
    dsimp only [componentCFARScores]
    exact softCFARScore_pos_of_gt N refCells (by norm_num) (by rw [hstat_loo0]; norm_num)
  have hscore2_1 : componentCFARScores N refCells Y 8 [c₀, c₁] 1 < 0 := by
    dsimp only [componentCFARScores]
    rw [hloo1_eq]
    exact softCFARScore_neg_of_lt N refCells (by rw [hstat_res0]; norm_num)
      (by rw [hstat_res0]; norm_num)
  have hmin2 : minCFARComponent N refCells Y 8 [c₀, c₁] =
      some (1, componentCFARScores N refCells Y 8 [c₀, c₁] 1) := by
    cases h : minCFARComponent N refCells Y 8 [c₀, c₁] with
    | none =>
        exact absurd ((minCFARComponent_eq_none_iff N refCells Y 8 [c₀, c₁]).mp h)
          (List.cons_ne_nil _ _)
    | some p =>
        rcases p with ⟨kHat, Δmin⟩
        obtain ⟨rfl, hle⟩ := minCFARComponent_eq_some N refCells Y 8 [c₀, c₁] h
        have hkHat : kHat = 1 := by
          fin_cases kHat
          · have hle1 : componentCFARScores N refCells Y 8 [c₀, c₁] 0 ≤
                componentCFARScores N refCells Y 8 [c₀, c₁] 1 := hle 1
            exfalso; linarith
          · rfl
        subst hkHat; rfl
  have hstep1 : moeTransitionStep N refCells Y 2 0 8 { components := [c₀, c₁], halted := false } =
      { components := [c₀], halted := false } := by
    rw [moeTransitionStep, ite_eq_right Bool.false_ne_true, hmin2]
    dsimp only
    rw [ite_eq_left hscore2_1]
    simp only [Fin.val_one, List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons]
    rw [hcy1]
  have hloo10 : leaveOneOutResidual N Y [c₀] 0 = Y := by
    rw [leaveOneOutResidual_eq_residualTensor_eraseIdx, Fin.val_zero, List.eraseIdx_zero,
      List.tail_cons, residualTensor_nil]
  have hscore1_0 : 0 < componentCFARScores N refCells Y 8 [c₀] 0 := by
    dsimp only [componentCFARScores]
    rw [hloo10]
    exact softCFARScore_pos_of_gt N refCells (by norm_num) (by rw [hstat_Y]; norm_num)
  have hres0_neg : softCFARScore N refCells (residualTensor N Y [c₀]) 8 < 0 :=
    softCFARScore_neg_of_lt N refCells (by rw [hstat_res0]; norm_num)
      (by rw [hstat_res0]; norm_num)
  have hmin1 : ∃ Δmin, minCFARComponent N refCells Y 8 [c₀] = some (0, Δmin) ∧ 0 < Δmin := by
    cases h : minCFARComponent N refCells Y 8 [c₀] with
    | none =>
        exact absurd ((minCFARComponent_eq_none_iff N refCells Y 8 [c₀]).mp h)
          (List.cons_ne_nil _ _)
    | some p =>
        rcases p with ⟨kHat, Δmin⟩
        obtain ⟨rfl, _⟩ := minCFARComponent_eq_some N refCells Y 8 [c₀] h
        fin_cases kHat
        exact ⟨_, rfl, hscore1_0⟩
  have hstep2 : moeTransitionStep N refCells Y 2 0 8 { components := [c₀], halted := false } =
      { components := [c₀], halted := true } := by
    rcases hmin1 with ⟨Δmin, hmin1_eq, hΔ_pos⟩
    rw [moeTransitionStep, ite_eq_right Bool.false_ne_true, hmin1_eq]
    dsimp only
    rw [ite_eq_right (not_lt.mpr hΔ_pos.le), moeActivationStep]
    dsimp only
    exact ite_eq_right fun h ↦ absurd h.2 (not_le.mpr hres0_neg)
  have hloop : runMOELoop N refCells Y 2 0 2 8 init = { components := [c₀], halted := true } := by
    dsimp only [init]
    rw [hinit2, runMOELoop_succ, hstep1, runMOELoop_succ, hstep2, runMOELoop_zero]
  have hnomp : runNOMPCFAR N refCells Y 2 0 2 8 = [c₀] := by
    rw [runNOMPCFAR]; change (runMOELoop N refCells Y 2 0 2 8 init).components = [c₀]
    rw [hloop]
  have hhalted : (runMOELoop N refCells Y 2 0 2 8 init).halted = true := by rw [hloop]
  have hlt : (runNOMPCFAR N refCells Y 2 0 2 8).length < 2 := by rw [hnomp]; simp
  obtain ⟨hscores, hres⟩ := runNOMPCFAR_fixedPoint_spec N refCells Y 2 0 2 8 hhalted hlt
  exact ⟨hhalted, by rw [hnomp]; simp, hlt, hscores, hres⟩

/-- Concrete non-vacuity witness for `runNOMPCFAR_fixedPoint_spec`: on a 4-point 1D signal with
DFT bin powers $(100, 4, 1, 1)$, threshold multiplier $\alpha = 8$, and complementary reference
windows `Finset.univ.erase k`, `runNOMPCFAR` initializes $K_{\max} = 2$ components, deactivates
the weaker component, and halts in two MOE steps at model order $1 < 2$ with nonnegative
retained score $\Delta_0 \ge 0$ and negative residual score $\Delta_{\mathrm{new}} < 0$. -/
theorem runNOMPCFAR_fixedPoint_witness :
    let N : Fin 1 → ℕ := fun _ ↦ 4
    let refCells : (∀ d : Fin 1, Fin (N d)) → Finset (∀ d : Fin 1, Fin (N d)) :=
      fun k ↦ Finset.univ.erase k
    let spec : SignalTensor 1 N := WithLp.toLp 2 fun k ↦
      if (k 0 : ℕ) = 0 then (10 : ℂ) else if (k 0 : ℕ) = 1 then (2 : ℂ) else 1
    let Y : SignalTensor 1 N := normalizedIDFT N spec
    let init : MOEState 1 := { components := nompInit N 2 0 Y, halted := false }
    (runMOELoop N refCells Y 2 0 2 8 init).halted = true ∧
      (runNOMPCFAR N refCells Y 2 0 2 8).length = 1 ∧
      (runNOMPCFAR N refCells Y 2 0 2 8).length < 2 ∧
      (∀ k : Fin (runNOMPCFAR N refCells Y 2 0 2 8).length,
        0 ≤ componentCFARScores N refCells Y 8 (runNOMPCFAR N refCells Y 2 0 2 8) k) ∧
      softCFARScore N refCells
        (residualTensor N Y (runNOMPCFAR N refCells Y 2 0 2 8)) 8 < 0 := by
  intro N refCells spec Y init
  exact runNOMPCFAR_fixedPoint_witness_aux Y spec (fun _ ↦ rfl)
    (normalizedDFT_normalizedIDFT N spec)

end GreedyMOEAndAlgorithm

end Papers.arxiv_2210_10302
