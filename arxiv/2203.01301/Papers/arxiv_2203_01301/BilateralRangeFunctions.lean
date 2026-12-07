module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Cabrelli, Ursula Molter, Daniel
   Suárez, "Frames of iterations and vector-valued model spaces", arXiv:2203.01301,
   https://arxiv.org/abs/2203.01301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01301.BilateralFrameNumber
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Section 3: Helson's Range-Function Characterization and Full Bilateral Frame Number

This module formalizes the Helson–Lowdenslager–Srinivasan measurable range-function bijection
for doubly invariant subspaces $\mathfrak{M} \subset (L^2)^m$ and the full `Option ℕ∞` version of
Theorem 3.6 (`minimum-double`) in Section 3 of *Frames of iterations and vector-valued model
spaces* by Carlos Cabrelli, Ursula Molter, and Daniel Suárez (`arXiv:2203.01301v3`):

1. **Range-function subspace and projection matrix**: `subspaceOfRangeFunction`
   $\mathfrak{M}_{\mathcal{J}} = \{f \in (L^2)^m : f(t) \in \mathcal{J}(t) \text{ a.e.}\}$,
   pointwise projection matrix `projMatrixOfRangeFunction`, orthogonal projection formula
   `starProjection_subspaceOfRangeFunction`, and the a.e. identity
   $(P_{\mathfrak{M}_{\mathcal{J}}} f)(t) = P_{\mathcal{J}(t)} f(t)$ (`main.tex` lines 964–994).
2. **Helson's bijection & a.e. uniqueness**: `ae_eq_of_subspaceOfRangeFunction_eq` and
   `isFinDoublyInvariant_iff_exists_measurableRangeFunction` (`main.tex` lines 972–981).
3. **Full `Option ℕ∞` Theorem 3.6 (`minimum-double`)**:
   `bilateralFrameNumber_eq_some_essSup_matrixKerDim`, establishing
   $\vartheta_-(U|_{\mathfrak{M}}) = \mathrm{some}\, (\mathrm{ess\,sup}_{t \in \mathbb{T}}
   \dim \ker \Theta(t))$ (`main.tex` lines 1142–1152).
-/

public section
noncomputable section

namespace Papers.arxiv_2203_01301

open MeasureTheory Complex TauCeti InnerProductSpace Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal ComplexConjugate Matrix lp

/-! ### Helper Lemmas on `LInftyMatrix`, `evalFinL2Circle`, and Orthogonal Projections -/

private lemma starProjection_eq_of_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {K₁ K₂ : Submodule ℂ H}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂) :
    K₁.starProjection = K₂.starProjection := by
  subst h
  rfl

private lemma ae_evalLInftyMatrixCircle_mul {m k l : ℕ}
    (A : LInftyMatrix m k) (B : LInftyMatrix k l) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle (A * B) t =
        evalLInftyMatrixCircle A t * evalLInftyMatrixCircle B t := by
  have hentry : ∀ (i : Fin m) (j : Fin l), ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle (A * B) t i j =
        (evalLInftyMatrixCircle A t * evalLInftyMatrixCircle B t) i j := by
    intro i j
    simp only [evalLInftyMatrixCircle_apply, Matrix.mul_apply]
    have hsum : ∀ (s : Finset (Fin k)), ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        ((∑ r ∈ s, A i r * B r j : CircleLInfty) : UnitAddCircle → ℂ) t =
          ∑ r ∈ s, (A i r : UnitAddCircle → ℂ) t * (B r j : UnitAddCircle → ℂ) t := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht
        rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
      | @insert r s hr ih =>
        filter_upwards [ih, Lp.coeFn_add (A i r * B r j) (∑ q ∈ s, A i q * B q j),
          Lp.coeFn_mul (A i r) (B r j)] with t hih hadd hmul
        rw [Finset.sum_insert hr, Finset.sum_insert hr, hadd, Pi.add_apply, hmul, Pi.mul_apply, hih]
    exact hsum Finset.univ
  exact (MeasureTheory.ae_all_iff.mpr fun i ↦
    MeasureTheory.ae_all_iff.mpr fun j ↦ hentry i j).mono fun _ ht ↦
    Matrix.ext fun i j ↦ ht i j

private lemma lInftyMatrix_eq_iff_ae {m k : ℕ} (A B : LInftyMatrix m k) :
    A = B ↔ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle A t = evalLInftyMatrixCircle B t := by
  refine ⟨fun h ↦ by subst h; exact Filter.Eventually.of_forall fun _ ↦ rfl, fun hae ↦ ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  apply Lp.ext
  filter_upwards [hae] with t ht
  simpa only [evalLInftyMatrixCircle_apply] using congrFun (congrFun ht i) j

private lemma ae_evalFinL2Circle_zero {m : ℕ} :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalFinL2Circle (0 : FinL2Space m) t = 0 := by
  have hall : ∀ i : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((0 : FinL2Space m) i : UnitAddCircle → ℂ) t = 0 := fun i ↦ by
    rw [lp.coeFn_zero, Pi.zero_apply]
    exact MeasureTheory.Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle (T := 1))
  filter_upwards [MeasureTheory.ae_all_iff.mpr hall] with t ht
  ext i
  rw [evalFinL2Circle_apply, ht i]
  rfl

private lemma ae_evalFinL2Circle_add {m : ℕ} (f g : FinL2Space m) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalFinL2Circle (f + g) t = evalFinL2Circle f t + evalFinL2Circle g t := by
  have hall : ∀ i : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((f + g) i : UnitAddCircle → ℂ) t =
        (f i : UnitAddCircle → ℂ) t + (g i : UnitAddCircle → ℂ) t := fun i ↦ by
    rw [lp.coeFn_add, Pi.add_apply]
    filter_upwards [MeasureTheory.Lp.coeFn_add (f i) (g i)] with t ht
    rw [ht, Pi.add_apply]
  filter_upwards [MeasureTheory.ae_all_iff.mpr hall] with t ht
  ext i
  simp only [evalFinL2Circle_apply, WithLp.ofLp_add, Pi.add_apply, ht i]

private lemma ae_evalFinL2Circle_sub {m : ℕ} (f g : FinL2Space m) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalFinL2Circle (f - g) t = evalFinL2Circle f t - evalFinL2Circle g t := by
  have hall : ∀ i : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((f - g) i : UnitAddCircle → ℂ) t =
        (f i : UnitAddCircle → ℂ) t - (g i : UnitAddCircle → ℂ) t := fun i ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply]
    filter_upwards [MeasureTheory.Lp.coeFn_sub (f i) (g i)] with t ht
    rw [ht, Pi.sub_apply]
  filter_upwards [MeasureTheory.ae_all_iff.mpr hall] with t ht
  ext i
  simp only [evalFinL2Circle_apply, WithLp.ofLp_sub, Pi.sub_apply, ht i]

private lemma ae_evalFinL2Circle_smul {m : ℕ} (c : ℂ) (f : FinL2Space m) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalFinL2Circle (c • f) t = c • evalFinL2Circle f t := by
  have hall : ∀ i : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((c • f) i : UnitAddCircle → ℂ) t = c * (f i : UnitAddCircle → ℂ) t := fun i ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply]
    filter_upwards [MeasureTheory.Lp.coeFn_smul c (f i)] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]
  filter_upwards [MeasureTheory.ae_all_iff.mpr hall] with t ht
  ext i
  simp only [evalFinL2Circle_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ht i]

private lemma norm_euclideanSpace_single_le_one {m : ℕ} (i : Fin m) :
    ‖EuclideanSpace.single i (1 : ℂ)‖ ≤ 1 := by
  have h := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin m)).1 i
  exact h.le

private def projMatrixOfPointwise {m : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin m))) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j : Fin m ↦
    ⟪EuclideanSpace.single i (1 : ℂ), K.starProjection (EuclideanSpace.single j (1 : ℂ))⟫_ℂ

private lemma projMatrixOfPointwise_apply {m : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin m))) (i j : Fin m) :
    projMatrixOfPointwise K i j =
      ⟪EuclideanSpace.single i (1 : ℂ), K.starProjection (EuclideanSpace.single j (1 : ℂ))⟫_ℂ :=
  rfl

private lemma toEuclideanLin_projMatrixOfPointwise {m : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin m))) (x : EuclideanSpace ℂ (Fin m)) :
    Matrix.toEuclideanLin (projMatrixOfPointwise K) x = K.starProjection x := by
  have hbasis : x = ∑ j : Fin m, x.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
    have h := (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr x
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h.symm
  ext i
  have hlhs : (Matrix.toEuclideanLin (projMatrixOfPointwise K) x).ofLp i =
      ∑ j : Fin m,
        ⟪EuclideanSpace.single i (1 : ℂ),
          K.starProjection (EuclideanSpace.single j (1 : ℂ))⟫_ℂ * x.ofLp j := by
    simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      projMatrixOfPointwise]
  have hrhs : (K.starProjection x).ofLp i =
      ⟪EuclideanSpace.single i (1 : ℂ), K.starProjection x⟫_ℂ := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [hlhs, hrhs]
  conv_rhs => rw [hbasis, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_right, mul_comm]

private lemma projMatrixOfPointwise_mul_self {m : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin m))) :
    projMatrixOfPointwise K * projMatrixOfPointwise K = projMatrixOfPointwise K := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v.ofLp i)
    (toEuclideanLin_projMatrixOfPointwise K (K.starProjection (EuclideanSpace.single j (1 : ℂ))))
  have h2 : K.starProjection (K.starProjection (EuclideanSpace.single j (1 : ℂ))) =
      K.starProjection (EuclideanSpace.single j (1 : ℂ)) :=
    K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem _)
  rw [h2] at h1
  have hlhs : (Matrix.toEuclideanLin (projMatrixOfPointwise K)
      (K.starProjection (EuclideanSpace.single j (1 : ℂ)))).ofLp i =
      ∑ r : Fin m, projMatrixOfPointwise K i r * projMatrixOfPointwise K r j := by
    change ((projMatrixOfPointwise K *ᵥ
      (K.starProjection (EuclideanSpace.single j (1 : ℂ))).ofLp)) i = _
    rw [Matrix.mulVec]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    simp only [projMatrixOfPointwise, Matrix.of_apply, EuclideanSpace.inner_single_left,
      map_one, one_mul]
  have hrhs : (K.starProjection (EuclideanSpace.single j (1 : ℂ))).ofLp i =
      projMatrixOfPointwise K i j := by
    simp only [projMatrixOfPointwise, Matrix.of_apply, EuclideanSpace.inner_single_left,
      map_one, one_mul]
  rw [← hlhs, ← hrhs]
  exact h1

private lemma projMatrixOfPointwise_conjTranspose {m : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin m))) :
    (projMatrixOfPointwise K)ᴴ = projMatrixOfPointwise K := by
  ext i j
  simp only [Matrix.conjTranspose_apply, projMatrixOfPointwise, Matrix.of_apply,
    RCLike.star_def, inner_conj_symm]
  exact K.inner_starProjection_left_eq_right _ _

private lemma range_toEuclideanLin_projMatrixOfPointwise {m : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin m))) :
    LinearMap.range (Matrix.toEuclideanLin (projMatrixOfPointwise K)) = K := by
  ext x
  rw [LinearMap.mem_range]
  refine ⟨?_, fun hx ↦ ⟨x, (toEuclideanLin_projMatrixOfPointwise K x).trans
    (K.starProjection_eq_self_iff.mpr hx)⟩⟩
  rintro ⟨y, rfl⟩
  rw [toEuclideanLin_projMatrixOfPointwise K y]
  exact K.starProjection_apply_mem y

/-! ### Subspace of a Range Function and Pointwise Projection Matrix -/

/-- The subspace $\mathfrak{M}_{\mathcal{J}} = \{f \in (L^2)^m : f(t) \in \mathcal{J}(t)
\text{ a.e.}\}$ associated to a range function
$\mathcal{J} : \mathbb{T} \to \mathrm{Submodule}\,\mathbb{C}\,\mathbb{C}^m$
(`main.tex` lines 975–977). -/
def subspaceOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m))) :
    Submodule ℂ (FinL2Space m) where
  carrier := {f : FinL2Space m |
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), evalFinL2Circle f t ∈ J t}
  zero_mem' := by
    filter_upwards [ae_evalFinL2Circle_zero (m := m)] with t ht
    rw [ht]
    exact (J t).zero_mem
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, ae_evalFinL2Circle_add f g] with t hft hgt hadd
    rw [hadd]
    exact (J t).add_mem hft hgt
  smul_mem' c {f} hf := by
    filter_upwards [hf, ae_evalFinL2Circle_smul c f] with t hft hsmul
    rw [hsmul]
    exact (J t).smul_mem c hft

theorem subspaceOfRangeFunction_def {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m))) :
    (subspaceOfRangeFunction J : Set (FinL2Space m)) =
      {f : FinL2Space m |
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), evalFinL2Circle f t ∈ J t} := by
  rfl

@[simp]
theorem mem_subspaceOfRangeFunction_iff {m : ℕ}
    {J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m))} {f : FinL2Space m} :
    f ∈ subspaceOfRangeFunction J ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), evalFinL2Circle f t ∈ J t := by
  rfl

theorem subspaceOfRangeFunction_congr_ae {m : ℕ}
    {J₁ J₂ : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m))}
    (hJ : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), J₁ t = J₂ t) :
    subspaceOfRangeFunction J₁ = subspaceOfRangeFunction J₂ := by
  refine SetLike.ext fun f ↦ ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · filter_upwards [hf, hJ] with t hft ht
    rwa [← ht]
  · filter_upwards [hf, hJ] with t hft ht
    rwa [ht]

theorem isClosed_subspaceOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m))) :
    IsClosed (subspaceOfRangeFunction J : Set (FinL2Space m)) := by
  refine isSeqClosed_iff_isClosed.mp fun u f hu hlim ↦ ?_
  have hsubseq : ∀ s : Finset (Fin m), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        Tendsto (fun n ↦ (u (φ n) i : UnitAddCircle → ℂ) t) atTop
          (nhds ((f i : UnitAddCircle → ℂ) t)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
    | @insert i s hi ih =>
      obtain ⟨φ₁, hφ₁, hconv₁⟩ := ih
      have htend_i : Tendsto (fun n ↦ u (φ₁ n) i) atTop (nhds (f i)) :=
        ((lp.evalCLM ℂ (fun _ : Fin m ↦ CircleL2) 2 i).continuous.tendsto f).comp
          (hlim.comp hφ₁.tendsto_atTop)
      obtain ⟨ψ, hψ, hconv_i⟩ :=
        (MeasureTheory.tendstoInMeasure_of_tendsto_Lp htend_i).exists_seq_tendsto_ae
      refine ⟨φ₁ ∘ ψ, hφ₁.comp hψ, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hconv_i
      · filter_upwards [hconv₁ j hjs] with t ht
        exact ht.comp hψ.tendsto_atTop
  obtain ⟨φ, _, hconv⟩ := hsubseq Finset.univ
  have hconv_all : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ∀ i : Fin m, Tendsto (fun n ↦ (u (φ n) i : UnitAddCircle → ℂ) t) atTop
        (nhds ((f i : UnitAddCircle → ℂ) t)) :=
    MeasureTheory.ae_all_iff.mpr fun i ↦ hconv i (Finset.mem_univ i)
  have hu_all : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ∀ n : ℕ, evalFinL2Circle (u (φ n)) t ∈ J t :=
    MeasureTheory.ae_all_iff.mpr fun n ↦ hu (φ n)
  change ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), evalFinL2Circle f t ∈ J t
  filter_upwards [hconv_all, hu_all] with t ht_conv ht_mem
  have heq_fn : (fun n ↦ evalFinL2Circle (u (φ n)) t) =
      fun n ↦ WithLp.toLp 2 (fun i : Fin m ↦ (u (φ n) i : UnitAddCircle → ℂ) t) :=
    funext fun n ↦ by ext i; rw [evalFinL2Circle_apply]
  have heq_f : evalFinL2Circle f t =
      WithLp.toLp 2 (fun i : Fin m ↦ (f i : UnitAddCircle → ℂ) t) := by
    ext i; rw [evalFinL2Circle_apply]
  have ht_vec : Tendsto (fun n ↦ evalFinL2Circle (u (φ n)) t) atTop
      (nhds (evalFinL2Circle f t)) := by
    rw [heq_fn, heq_f]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℂ)).tendsto _).comp
      (tendsto_pi_nhds.mpr ht_conv)
  exact (Submodule.isClosed_of_finiteDimensional (J t)).mem_of_tendsto ht_vec
    (Filter.Eventually.of_forall ht_mem)

instance instIsClosedSubspaceOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m))) :
    IsClosed (subspaceOfRangeFunction J : Set (FinL2Space m)) :=
  isClosed_subspaceOfRangeFunction J

instance instCompleteSpaceSubspaceOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m))) :
    CompleteSpace (subspaceOfRangeFunction J) :=
  (isClosed_subspaceOfRangeFunction J).completeSpace_coe

private lemma ae_evalFinL2Circle_clmZPow_finBilateralShift {m : ℕ} (n : ℤ) (f : FinL2Space m) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalFinL2Circle (clmZPow (finBilateralShift m) n f) t =
        fourier n t • evalFinL2Circle f t := by
  have hall : ∀ i : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((clmZPow (finBilateralShift m) n f) i : UnitAddCircle → ℂ) t =
        fourier n t * (f i : UnitAddCircle → ℂ) t := fun i ↦ by
    rw [clmZPow_vecBilateralShift_apply, clmZPow_scalarBilateralShift]
    filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ n) (f i),
      coeFn_fourierLp (T := 1) ∞ n] with t hmul hf_four
    rw [hmul, hf_four, smul_eq_mul]
  filter_upwards [MeasureTheory.ae_all_iff.mpr hall] with t ht
  ext i
  simp only [evalFinL2Circle_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ht i]

theorem isFinDoublyInvariant_subspaceOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m))) :
    IsFinDoublyInvariant (subspaceOfRangeFunction J) := by
  change IsVecBilateralDoublyInvariant (subspaceOfRangeFunction J)
  rw [isVecBilateralDoublyInvariant_def]
  have hshift_mem : ∀ (n : ℤ) {f : FinL2Space m},
      f ∈ subspaceOfRangeFunction J →
        clmZPow (finBilateralShift m) n f ∈ subspaceOfRangeFunction J := by
    intro n f hf
    rw [mem_subspaceOfRangeFunction_iff] at hf ⊢
    filter_upwards [hf, ae_evalFinL2Circle_clmZPow_finBilateralShift n f] with t hft ht
    rw [ht]
    exact (J t).smul_mem (fourier n t) hft
  refine ⟨isClosed_subspaceOfRangeFunction J, fun f hf ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa only [clmZPow_one, ContinuousLinearEquiv.coe_coe] using hshift_mem 1 hf
  · rw [← inner_vecBilateralShift_symm_left]
    have hsymm : (finBilateralShift m).symm y ∈ subspaceOfRangeFunction J := by
      simpa only [clmZPow_neg_one, ContinuousLinearEquiv.coe_coe] using hshift_mem (-1) hy
    exact Submodule.inner_right_of_mem_orthogonal hsymm hx

private lemma memLp_projMatrixEntry {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hJ : IsMeasurableRangeFunction J) (i j : Fin m) :
    MemLp (fun t : UnitAddCircle ↦ projMatrixOfPointwise (J t) i j) ∞
      (AddCircle.haarAddCircle (T := 1)) := by
  rw [isMeasurableRangeFunction_def] at hJ
  obtain ⟨hJ1, hJ2⟩ := hJ
  have hmeas : Measurable (fun t : UnitAddCircle ↦ projMatrixOfPointwise (J t) i j) := by
    have heq : (fun t : UnitAddCircle ↦ projMatrixOfPointwise (J t) i j) =
        fun t ↦ star ⟪(J t).topologicalClosure.starProjection (EuclideanSpace.single j (1 : ℂ)),
          EuclideanSpace.single i (1 : ℂ)⟫_ℂ := by
      ext t
      simp only [projMatrixOfPointwise, Matrix.of_apply, RCLike.star_def, inner_conj_symm,
        starProjection_eq_of_eq (hJ1 t).submodule_topologicalClosure_eq]
    rw [heq]
    exact continuous_star.measurable.comp
      (hJ2 (EuclideanSpace.single j (1 : ℂ)) (EuclideanSpace.single i (1 : ℂ)))
  refine MeasureTheory.memLp_top_of_bound hmeas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [projMatrixOfPointwise_apply]
  have h1 : ‖(J t).starProjection (EuclideanSpace.single j (1 : ℂ))‖ ≤ 1 :=
    ((J t).norm_starProjection_apply_le _).trans (norm_euclideanSpace_single_le_one j)
  have h2 : ‖EuclideanSpace.single i (1 : ℂ)‖ ≤ 1 := norm_euclideanSpace_single_le_one i
  calc ‖⟪EuclideanSpace.single i (1 : ℂ),
          (J t).starProjection (EuclideanSpace.single j (1 : ℂ))⟫_ℂ‖
      ≤ ‖EuclideanSpace.single i (1 : ℂ)‖ *
          ‖(J t).starProjection (EuclideanSpace.single j (1 : ℂ))‖ := norm_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The $L^\infty$ projection matrix $\sigma \in (L^\infty)^{m \times m}$ representing
$t \mapsto P_{\mathcal{J}(t)}$ in the standard orthonormal basis of $\mathbb{C}^m$
(`main.tex` lines 985–991). -/
def projMatrixOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hJ : IsMeasurableRangeFunction J) : LInftyMatrix m m :=
  Matrix.of fun i j ↦ (memLp_projMatrixEntry J hJ i j).toLp _

theorem ae_evalLInftyMatrixCircle_projMatrixOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hJ : IsMeasurableRangeFunction J) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle (projMatrixOfRangeFunction J hJ) t =
        Matrix.of fun i j : Fin m ↦
          ⟪EuclideanSpace.single i (1 : ℂ),
            (J t).starProjection (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
  have hentry : ∀ i j : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle (projMatrixOfRangeFunction J hJ) t i j =
        projMatrixOfPointwise (J t) i j := fun i j ↦ by
    simp only [evalLInftyMatrixCircle_apply, projMatrixOfRangeFunction, Matrix.of_apply]
    exact (memLp_projMatrixEntry J hJ i j).coeFn_toLp
  exact (MeasureTheory.ae_all_iff.mpr fun i ↦
    MeasureTheory.ae_all_iff.mpr fun j ↦ hentry i j).mono fun _ ht ↦
    Matrix.ext fun i j ↦ ht i j

theorem projMatrixOfRangeFunction_mul_self {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hJ : IsMeasurableRangeFunction J) :
    projMatrixOfRangeFunction J hJ * projMatrixOfRangeFunction J hJ =
      projMatrixOfRangeFunction J hJ := by
  rw [lInftyMatrix_eq_iff_ae]
  filter_upwards [ae_evalLInftyMatrixCircle_mul (projMatrixOfRangeFunction J hJ)
      (projMatrixOfRangeFunction J hJ),
    ae_evalLInftyMatrixCircle_projMatrixOfRangeFunction J hJ] with t hmul ht
  rw [hmul, ht]
  exact projMatrixOfPointwise_mul_self (J t)

theorem projMatrixOfRangeFunction_conjTranspose {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hJ : IsMeasurableRangeFunction J) :
    (projMatrixOfRangeFunction J hJ)ᴴ = projMatrixOfRangeFunction J hJ := by
  rw [lInftyMatrix_eq_iff_ae]
  filter_upwards [ae_evalLInftyMatrixCircle_conjTranspose (projMatrixOfRangeFunction J hJ),
    ae_evalLInftyMatrixCircle_projMatrixOfRangeFunction J hJ] with t hct ht
  rw [hct, ht]
  exact projMatrixOfPointwise_conjTranspose (J t)

theorem ae_evalFinL2Circle_matrixMulOp_projMatrixOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hJ : IsMeasurableRangeFunction J) (f : FinL2Space m) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalFinL2Circle (matrixMulOp (projMatrixOfRangeFunction J hJ) f) t =
        (J t).starProjection (evalFinL2Circle f t) := by
  filter_upwards [ae_evalFinL2Circle_matrixMulOp (projMatrixOfRangeFunction J hJ) f,
    ae_evalLInftyMatrixCircle_projMatrixOfRangeFunction J hJ] with t hmul ht
  rw [hmul, ht]
  exact toEuclideanLin_projMatrixOfPointwise (J t) (evalFinL2Circle f t)

theorem subspaceOfRangeFunction_eq_range_matrixMulOp {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hJ : IsMeasurableRangeFunction J) :
    subspaceOfRangeFunction J =
      LinearMap.range (matrixMulOp (projMatrixOfRangeFunction J hJ)).toLinearMap := by
  set σ := projMatrixOfRangeFunction J hJ
  ext f
  rw [mem_subspaceOfRangeFunction_iff, LinearMap.mem_range]
  constructor
  · intro hf
    refine ⟨f, ?_⟩
    have hae_zero : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        ‖evalFinL2Circle (f - matrixMulOp σ f) t‖ ^ 2 = 0 := by
      filter_upwards [hf, ae_evalFinL2Circle_matrixMulOp_projMatrixOfRangeFunction J hJ f,
        ae_evalFinL2Circle_sub f (matrixMulOp σ f)] with t hft hmul hsub
      rw [hsub, hmul, (J t).starProjection_eq_self_iff.mpr hft, sub_self, norm_zero,
        zero_pow two_ne_zero]
    have hnorm_sq : ‖f - matrixMulOp σ f‖ ^ 2 = 0 := by
      rw [norm_finL2Space_sq_eq_integral, integral_congr_ae hae_zero, integral_zero]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))).symm
  · rintro ⟨u, rfl⟩
    have hae := ae_evalFinL2Circle_matrixMulOp_projMatrixOfRangeFunction J hJ u
    filter_upwards [hae] with t ht
    change evalFinL2Circle (matrixMulOp σ u) t ∈ J t
    rw [ht]
    exact (J t).starProjection_apply_mem (evalFinL2Circle u t)

/-! ### Helson's Bijection and A.E. Uniqueness (`main.tex` lines 972–994) -/

theorem starProjection_subspaceOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hJ : IsMeasurableRangeFunction J) :
    (subspaceOfRangeFunction J).starProjection =
      matrixMulOp (projMatrixOfRangeFunction J hJ) := by
  have hsub : subspaceOfRangeFunction J =
      LinearMap.range (matrixMulOp (projMatrixOfRangeFunction J hJ)).toLinearMap :=
    subspaceOfRangeFunction_eq_range_matrixMulOp J hJ
  have : (LinearMap.range
      (matrixMulOp (projMatrixOfRangeFunction J hJ)).toLinearMap).HasOrthogonalProjection := by
    rw [← hsub]
    infer_instance
  exact (starProjection_eq_of_eq hsub).trans
    (starProjection_eq_matrixMulOp_of_range (projMatrixOfRangeFunction J hJ)
      (projMatrixOfRangeFunction_mul_self J hJ) (projMatrixOfRangeFunction_conjTranspose J hJ))

/-- Pointwise a.e. formula $(P_{\mathfrak{M}_{\mathcal{J}}} f)(t) = P_{\mathcal{J}(t)} f(t)$
(`main.tex` line 980). -/
theorem ae_evalFinL2Circle_starProjection_subspaceOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hJ : IsMeasurableRangeFunction J) (f : FinL2Space m) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalFinL2Circle ((subspaceOfRangeFunction J).starProjection f) t =
        (J t).starProjection (evalFinL2Circle f t) := by
  rw [starProjection_subspaceOfRangeFunction J hJ]
  exact ae_evalFinL2Circle_matrixMulOp_projMatrixOfRangeFunction J hJ f

/-- The measurable range function $\mathcal{J}_\sigma(t) := \mathrm{Ran}(\sigma_{\mathrm{proj}}(t))
\subset \mathbb{C}^m$ induced by $\sigma \in (L^\infty)^{m \times m}$, equipped with exposed
definitional and membership API (`main.tex` lines 985–994). -/
def rangeFunctionOfProj {m : ℕ} (σ : LInftyMatrix m m) (t : UnitAddCircle) :
    Submodule ℂ (EuclideanSpace ℂ (Fin m)) :=
  LinearMap.range (Matrix.toEuclideanLin (evalLInftyProjSanitized σ t))

theorem rangeFunctionOfProj_def {m : ℕ} (σ : LInftyMatrix m m) (t : UnitAddCircle) :
    rangeFunctionOfProj σ t =
      LinearMap.range (Matrix.toEuclideanLin (evalLInftyProjSanitized σ t)) := by
  rfl

@[simp]
theorem mem_rangeFunctionOfProj_iff {m : ℕ} (σ : LInftyMatrix m m) (t : UnitAddCircle)
    (x : EuclideanSpace ℂ (Fin m)) :
    x ∈ rangeFunctionOfProj σ t ↔
      ∃ c : EuclideanSpace ℂ (Fin m),
        Matrix.toEuclideanLin (evalLInftyProjSanitized σ t) c = x := by
  rfl

theorem starProjection_rangeFunctionOfProj_apply {m : ℕ}
    (σ : LInftyMatrix m m) (t : UnitAddCircle) (x : EuclideanSpace ℂ (Fin m)) :
    (rangeFunctionOfProj σ t).starProjection x =
      Matrix.toEuclideanLin (evalLInftyProjSanitized σ t) x := by
  set P := evalLInftyProjSanitized σ t
  have hP : P * P = P ∧ Pᴴ = P := evalLInftyProjSanitized_isProj σ t
  have hmem : Matrix.toEuclideanLin P x ∈ rangeFunctionOfProj σ t := ⟨x, rfl⟩
  have horth : x - Matrix.toEuclideanLin P x ∈ (rangeFunctionOfProj σ t)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨c, rfl⟩
    change ⟪WithLp.toLp 2 (P *ᵥ c.ofLp), x - WithLp.toLp 2 (P *ᵥ x.ofLp)⟫_ℂ = 0
    have h1 : ⟪WithLp.toLp 2 (P *ᵥ c.ofLp), x - WithLp.toLp 2 (P *ᵥ x.ofLp)⟫_ℂ =
        ⟪c, WithLp.toLp 2 (Pᴴ *ᵥ (x.ofLp - P *ᵥ x.ofLp))⟫_ℂ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, WithLp.ofLp_sub, Pi.sub_apply,
        Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, Matrix.mulVec_sub, hP.2, Matrix.mulVec_mulVec, hP.1, sub_self,
      WithLp.toLp_zero, inner_zero_right]
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

theorem ae_rangeFunctionOfProj_projMatrixOfRangeFunction {m : ℕ}
    (J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hJ : IsMeasurableRangeFunction J) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      rangeFunctionOfProj (projMatrixOfRangeFunction J hJ) t = J t := by
  filter_upwards [ae_evalLInftyMatrixCircle_mul (projMatrixOfRangeFunction J hJ)
      (projMatrixOfRangeFunction J hJ),
    ae_evalLInftyMatrixCircle_conjTranspose (projMatrixOfRangeFunction J hJ),
    ae_evalLInftyMatrixCircle_projMatrixOfRangeFunction J hJ] with t hmul hct ht
  have hidem : evalLInftyMatrixCircle (projMatrixOfRangeFunction J hJ) t *
      evalLInftyMatrixCircle (projMatrixOfRangeFunction J hJ) t =
      evalLInftyMatrixCircle (projMatrixOfRangeFunction J hJ) t := by
    rw [← hmul, projMatrixOfRangeFunction_mul_self J hJ]
  have hsa : (evalLInftyMatrixCircle (projMatrixOfRangeFunction J hJ) t)ᴴ =
      evalLInftyMatrixCircle (projMatrixOfRangeFunction J hJ) t := by
    rw [← hct, projMatrixOfRangeFunction_conjTranspose J hJ]
  rw [rangeFunctionOfProj_def,
    evalLInftyProjSanitized_of_proj _ t ⟨hidem, hsa⟩, ht]
  exact range_toEuclideanLin_projMatrixOfPointwise (J t)

theorem isMeasurableRangeFunction_rangeFunctionOfProj {m : ℕ}
    (σ : LInftyMatrix m m) :
    IsMeasurableRangeFunction (rangeFunctionOfProj σ) := by
  rw [isMeasurableRangeFunction_def]
  refine ⟨fun _ ↦ Submodule.isClosed_of_finiteDimensional _, fun a b ↦ ?_⟩
  have hproj : ∀ t : UnitAddCircle,
      (rangeFunctionOfProj σ t).topologicalClosure.starProjection a =
        Matrix.toEuclideanLin (evalLInftyProjSanitized σ t) a := fun t ↦ by
    rw [starProjection_eq_of_eq (rangeFunctionOfProj σ t).topologicalClosure_eq_self,
      starProjection_rangeFunctionOfProj_apply]
  simp_rw [hproj]
  have hinner_eq : (fun t : UnitAddCircle ↦
      ⟪Matrix.toEuclideanLin (evalLInftyProjSanitized σ t) a, b⟫_ℂ) =
      fun t ↦ ∑ i : Fin m, star (∑ j : Fin m, evalLInftyProjSanitized σ t i j * a.ofLp j) *
        b.ofLp i := by
    ext t
    simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  rw [hinner_eq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((continuous_star.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_evalLInftyProjSanitized σ i j).mul measurable_const))).mul measurable_const

theorem subspaceOfRangeFunction_rangeFunctionOfProj {m : ℕ}
    (σ : LInftyMatrix m m) (hidem : σ * σ = σ) (hsa : σᴴ = σ) :
    subspaceOfRangeFunction (rangeFunctionOfProj σ) =
      LinearMap.range (matrixMulOp σ).toLinearMap := by
  have hae_san : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyProjSanitized σ t = evalLInftyMatrixCircle σ t := by
    filter_upwards [ae_evalLInftyMatrixCircle_mul σ σ,
      ae_evalLInftyMatrixCircle_conjTranspose σ] with t hmul hct
    exact evalLInftyProjSanitized_of_proj σ t ⟨by rw [← hmul, hidem], by rw [← hct, hsa]⟩
  have hae_mul : ∀ f : FinL2Space m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalFinL2Circle (matrixMulOp σ f) t =
        (rangeFunctionOfProj σ t).starProjection (evalFinL2Circle f t) := fun f ↦ by
    filter_upwards [ae_evalFinL2Circle_matrixMulOp σ f, hae_san] with t hmul hsan
    rw [hmul, ← hsan, starProjection_rangeFunctionOfProj_apply]
  ext f
  rw [mem_subspaceOfRangeFunction_iff, LinearMap.mem_range]
  constructor
  · intro hf
    refine ⟨f, ?_⟩
    have hae_zero : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        ‖evalFinL2Circle (f - matrixMulOp σ f) t‖ ^ 2 = 0 := by
      filter_upwards [hf, hae_mul f, ae_evalFinL2Circle_sub f (matrixMulOp σ f)] with
        t hft hmul hsub
      rw [hsub, hmul, (rangeFunctionOfProj σ t).starProjection_eq_self_iff.mpr hft, sub_self,
        norm_zero, zero_pow two_ne_zero]
    have hnorm_sq : ‖f - matrixMulOp σ f‖ ^ 2 = 0 := by
      rw [norm_finL2Space_sq_eq_integral, integral_congr_ae hae_zero, integral_zero]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))).symm
  · rintro ⟨u, rfl⟩
    have hae := hae_mul u
    filter_upwards [hae] with t ht
    change evalFinL2Circle (matrixMulOp σ u) t ∈ rangeFunctionOfProj σ t
    rw [ht]
    exact (rangeFunctionOfProj σ t).starProjection_apply_mem (evalFinL2Circle u t)

theorem eq_subspaceOfRangeFunction_of_matrixMulOp_eq_starProjection {m : ℕ}
    {M : Submodule ℂ (FinL2Space m)} [M.HasOrthogonalProjection]
    (σ : LInftyMatrix m m) (hσ : matrixMulOp σ = M.starProjection) :
    M = subspaceOfRangeFunction (rangeFunctionOfProj σ) ∧
      ∀ f : FinL2Space m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        evalFinL2Circle (M.starProjection f) t =
          (rangeFunctionOfProj σ t).starProjection (evalFinL2Circle f t) := by
  have hidem : σ * σ = σ := matrixMulOp_injective
    (by rw [← matrixMulOp_comp, hσ]; exact M.isIdempotentElem_starProjection.eq)
  have hsa : σᴴ = σ := matrixMulOp_injective (by
    rw [← adjoint_matrixMulOp, hσ]
    ext1 x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, M.inner_starProjection_left_eq_right])
  have hM_eq : M = subspaceOfRangeFunction (rangeFunctionOfProj σ) := by
    rw [subspaceOfRangeFunction_rangeFunctionOfProj σ hidem hsa]
    ext x
    rw [LinearMap.mem_range]
    refine ⟨fun hx ↦ ⟨x, ?_⟩, ?_⟩
    · change (matrixMulOp σ) x = x
      rw [hσ, M.starProjection_eq_self_iff.mpr hx]
    · rintro ⟨y, rfl⟩
      change (matrixMulOp σ) y ∈ M
      rw [hσ]
      exact M.starProjection_apply_mem y
  refine ⟨hM_eq, fun f ↦ ?_⟩
  have hproj_eq : M.starProjection f =
      (subspaceOfRangeFunction (rangeFunctionOfProj σ)).starProjection f :=
    DFunLike.congr_fun (starProjection_eq_of_eq hM_eq) f
  rw [hproj_eq]
  exact ae_evalFinL2Circle_starProjection_subspaceOfRangeFunction
    (rangeFunctionOfProj σ) (isMeasurableRangeFunction_rangeFunctionOfProj σ) f

/-- Almost-everywhere uniqueness of the measurable range function representing a doubly invariant
subspace (`main.tex` line 973). -/
theorem ae_eq_of_subspaceOfRangeFunction_eq {m : ℕ}
    {J₁ J₂ : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m))}
    (hJ₁ : IsMeasurableRangeFunction J₁) (hJ₂ : IsMeasurableRangeFunction J₂)
    (heq : subspaceOfRangeFunction J₁ = subspaceOfRangeFunction J₂) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), J₁ t = J₂ t := by
  have hσ : projMatrixOfRangeFunction J₁ hJ₁ = projMatrixOfRangeFunction J₂ hJ₂ := by
    apply matrixMulOp_injective
    rw [← starProjection_subspaceOfRangeFunction J₁ hJ₁,
      ← starProjection_subspaceOfRangeFunction J₂ hJ₂]
    exact starProjection_eq_of_eq heq
  filter_upwards [ae_evalLInftyMatrixCircle_projMatrixOfRangeFunction J₁ hJ₁,
    ae_evalLInftyMatrixCircle_projMatrixOfRangeFunction J₂ hJ₂] with t ht1 ht2
  have hmat : projMatrixOfPointwise (J₁ t) = projMatrixOfPointwise (J₂ t) := by
    have h12 : evalLInftyMatrixCircle (projMatrixOfRangeFunction J₁ hJ₁) t =
        evalLInftyMatrixCircle (projMatrixOfRangeFunction J₂ hJ₂) t := by
      rw [hσ]
    exact (ht1.symm.trans h12).trans ht2
  rw [← range_toEuclideanLin_projMatrixOfPointwise (J₁ t),
    ← range_toEuclideanLin_projMatrixOfPointwise (J₂ t), hmat]

/-- **Helson's Range-Function Theorem (`main.tex` lines 972–981)**: a subspace
$\mathfrak{M} \subset (L^2)^m$ is closed and doubly invariant if and only if there exists an
a.e. unique measurable range function
$\mathcal{J} : \mathbb{T} \to \{\text{closed subspaces of }\mathbb{C}^m\}$ such that
$\mathfrak{M} = \mathfrak{M}_{\mathcal{J}}$. -/
theorem isFinDoublyInvariant_iff_exists_measurableRangeFunction {m : ℕ}
    (M : Submodule ℂ (FinL2Space m)) :
    IsFinDoublyInvariant M ↔
      ∃ J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)),
        IsMeasurableRangeFunction J ∧
        M = subspaceOfRangeFunction J ∧
        (∀ J' : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin m)),
          IsMeasurableRangeFunction J' →
          M = subspaceOfRangeFunction J' →
          ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), J t = J' t) := by
  refine ⟨fun hM ↦ ?_, fun ⟨J, _, hMJ, _⟩ ↦ hMJ ▸ isFinDoublyInvariant_subspaceOfRangeFunction J⟩
  have : CompleteSpace M := hM.isClosed.completeSpace_coe
  obtain ⟨σ, ⟨hσ, _, _⟩, _⟩ := existsUnique_lInftyMatrix_mulOp_eq_orthogonalProjection M hM
  have hM_eq := (eq_subspaceOfRangeFunction_of_matrixMulOp_eq_starProjection σ hσ).1
  refine ⟨rangeFunctionOfProj σ, isMeasurableRangeFunction_rangeFunctionOfProj σ, hM_eq, ?_⟩
  intro J' hJ' hMJ'
  exact ae_eq_of_subspaceOfRangeFunction_eq
    (isMeasurableRangeFunction_rangeFunctionOfProj σ) hJ' (hM_eq.symm.trans hMJ')

/-! ### Full `Option ℕ∞` Bilateral Frame Number (`Theorem 3.6` / `minimum-double`) -/

theorem hasBilateralOrbitFrameOfCard_restrictedVecBilateralShift_multiplicity {m : ℕ}
    (M : Submodule ℂ (FinL2Space m)) (hM : IsFinDoublyInvariant M)
    [M.HasOrthogonalProjection] :
    HasBilateralOrbitFrameOfCard (restrictedVecBilateralShift hM) m := by
  rw [hasBilateralOrbitFrameOfCard_iff]
  exact ⟨fun j : Fin m ↦ M.orthogonalProjectionOnto (vecL2StdBasis j), 1, 1,
    isParsevalFrame_iff.mp (bilateralOrbit_restrictedVecBilateralShift_isParsevalFrame hM)⟩

theorem hasBilateralOrbitFrameOfCard_restrictedVecBilateralShift_essSup {m : ℕ}
    (M : Submodule ℂ (FinL2Space m)) (hM : IsFinDoublyInvariant M)
    [M.HasOrthogonalProjection] (Θ : LInftyMatrix m m)
    (hΘ : matrixMulOp Θ = Mᗮ.starProjection) :
    HasBilateralOrbitFrameOfCard (restrictedVecBilateralShift hM)
      (essSup (fun t : UnitAddCircle ↦ matrixKerDim (evalLInftyMatrixCircle Θ t))
        (AddCircle.haarAddCircle (T := 1))) := by
  rw [← bilateralFrameNumberNat_eq_essSup_matrixKerDim M hM Θ hΘ, bilateralFrameNumberNat_def]
  exact Nat.sInf_mem
    (s := {k : ℕ | HasBilateralOrbitFrameOfCard (restrictedVecBilateralShift hM) k})
    ⟨m, hasBilateralOrbitFrameOfCard_restrictedVecBilateralShift_multiplicity M hM⟩

/-- **Theorem 3.6 (`minimum-double`, The bilateral frame number, full `Option ℕ∞` version,
`main.tex` lines 1142–1152)**: for any closed doubly invariant subspace
$\mathfrak{M} \subset (L^2)^m$ and $\Theta \in (L^\infty)^{m \times m}$ satisfying
$M_\Theta = P_{\mathfrak{M}^\perp}$,
$$\vartheta_-(U|_{\mathfrak{M}}) =
\mathrm{some}\, \big(\mathrm{ess\,sup}_{t \in \mathbb{T}} (\dim \ker \Theta(t))\big).$$ -/
theorem bilateralFrameNumber_eq_some_essSup_matrixKerDim {m : ℕ}
    (M : Submodule ℂ (FinL2Space m)) (hM : IsFinDoublyInvariant M)
    [M.HasOrthogonalProjection] (Θ : LInftyMatrix m m)
    (hΘ : matrixMulOp Θ = Mᗮ.starProjection) :
    bilateralFrameNumber (restrictedVecBilateralShift hM) =
      some ((essSup (fun t : UnitAddCircle ↦ matrixKerDim (evalLInftyMatrixCircle Θ t))
        (AddCircle.haarAddCircle (T := 1)) : ℕ) : ℕ∞) := by
  rw [bilateralFrameNumber_eq_some_nat
    ⟨m, hasBilateralOrbitFrameOfCard_restrictedVecBilateralShift_multiplicity M hM⟩,
    bilateralFrameNumberNat_eq_essSup_matrixKerDim M hM Θ hΘ]

end Papers.arxiv_2203_01301
