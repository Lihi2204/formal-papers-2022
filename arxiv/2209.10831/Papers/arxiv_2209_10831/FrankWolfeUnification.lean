module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryotaro Mitsuboshi, Kohei Hatano, Eiji
   Takimoto, "Boosting as Frank-Wolfe", arXiv:2209.10831 (v2), https://arxiv.org/abs/2209.10831.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FrankWolfe.LineSearch
public import Papers.arxiv_2209_10831.FenchelDuality
public import Papers.arxiv_2209_10831.SmoothedConjugate
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unified Frank-Wolfe View of LPBoost, ERLPBoost, and C-ERLPBoost

This module formalizes Section 4.1 (`contribution.tex:10-103`) and the algorithm definitions from
Section 3 (`related_work.tex:18-75`) of Mitsuboshi, Hatano, and Takimoto,
*Boosting as Frank-Wolfe* (`arXiv:2209.10831v2`).

## Main declarations

- `probSimplex_eq_stdSimplex`: identification of `probSimplex m` with `stdSimplex ℝ (Fin m)`.
- `negSimplexImage`: the feasible set `-A 𝒫^n = { -A w | w ∈ 𝒫^n }` of the dual problem
  (`contribution.tex:31-35`), with convexity, compactness, and
  `smoothed_softMargin_eq_neg_inf_negSimplex`.
- `cerlpbDistUpdate_eq_smoothedConjGrad`: equivalence between the C-ERLPBoost distribution
  subproblem (`eq:cerlpb_update`) and `∇f̃⋆(-A w_t)`.
- `maxEdge_iff_fwLMO_negSimplex`: equivalence between selecting a maximum-edge hypothesis
  `j_{t+1} ∈ arg max_j (d_tᵀ A)_j` and solving the Frank-Wolfe linear minimization oracle
  `arg min_{θ ∈ -A 𝒫^n} θᵀ ∇f̃⋆(θ_t)` (`contribution.tex:50-57`).
- `cerlpbShortStep_eq_fwShortStep`: equivalence between the C-ERLPBoost weight update and the
  Frank-Wolfe short-step update on `f̃⋆` over `-A 𝒫^n` (`contribution.tex:60-66`).
- `IsCERLPBoostStep`, `IsERLPBoostPrimalStep`, `IsERLPBoostStep`, `erlpb_primal_dual_of_zero_gap`,
  `IsLPBoostPrimalStep`, `IsLPBoostStep`, `lpboost_primal_dual_of_zero_gap`: formal primal and dual
  specifications of the three boosting algorithms and zero-duality-gap optimality equivalences.
- `boosting_algorithms_are_frank_wolfe`: **Theorem 2** (`contribution.tex:101-103`), proving that
  C-ERLPBoost is an instance of the Frank-Wolfe algorithm on `f̃⋆` over `-A 𝒫^n`, and ERLPBoost
  and LPBoost are instances of the Fully-Corrective Frank-Wolfe algorithm on `f̃⋆` and `f⋆` over
  `-A 𝒫^n`, respectively.

## Source correspondence

- `related_work.tex:20-30`: LPBoost primal update (`eq:lpb_update`).
- `related_work.tex:36-43`: ERLPBoost primal update (`eq:erlpb_update`).
- `related_work.tex:64-75`: C-ERLPBoost distribution and weight updates (`eq:cerlpb_update`).
- `preliminary.tex:236-243`: Frank-Wolfe short-step rule (`eq:short_step_update`).
- `contribution.tex:26-39`: Reformulation of smoothed soft-margin maximization over `-A 𝒫^n`.
- `contribution.tex:41-71`: C-ERLPBoost gradient, LMO, and short-step correspondence.
- `contribution.tex:73-103`: LPBoost and ERLPBoost as Fully-Corrective FW; Theorem 2.
-/

namespace Papers.arxiv_2209_10831

open scoped Matrix

public section

/-! ### Feasible set `-A 𝒫^n` and reformulated soft-margin objective -/

/-- Identification of `probSimplex m` with the image of Mathlib's
`Convexity.StdSimplex ℝ (Fin m)`. -/
theorem probSimplex_eq_stdSimplex (m : ℕ) :
    probSimplex m =
      Set.range (fun s : Convexity.StdSimplex ℝ (Fin m) ↦ (s.weights : Fin m → ℝ)) := by
  ext w
  simp only [mem_probSimplex_iff, Set.mem_range]
  refine ⟨fun ⟨hw0, hw1⟩ ↦ ?_, ?_⟩
  · refine ⟨⟨Finsupp.equivFunOnFinite.symm w, fun i ↦ hw0 i, ?_⟩, ?_⟩
    · simp [Finsupp.sum_fintype, hw1]
    · ext i; simp
  · rintro ⟨s, rfl⟩
    refine ⟨fun i ↦ s.nonneg i, ?_⟩
    have hsum := s.total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum
    exact hsum

/-- The feasible set `-A 𝒫^n = { -A w | w ∈ 𝒫^n } ⊆ ℝ^m` (`contribution.tex:31-35`). -/
@[expose] def negSimplexImage {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  (fun w ↦ -(A.mulVec w)) '' probSimplex n

theorem mem_negSimplexImage_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (θ : Fin m → ℝ) :
    θ ∈ negSimplexImage A ↔ ∃ w ∈ probSimplex n, -(A.mulVec w) = θ :=
  Iff.rfl

theorem convex_negSimplexImage {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Convex ℝ (negSimplexImage A) := by
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
  refine ⟨a • w₁ + b • w₂, convex_probSimplex n hw₁ hw₂ ha hb hab, ?_⟩
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, neg_add_rev, smul_neg]
  abel

theorem isCompact_negSimplexImage {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsCompact (negSimplexImage A) := by
  refine (isCompact_probSimplex n).image ?_
  have h_eq : (fun w : Fin n → ℝ ↦ -(A.mulVec w)) = fun w i ↦ -(∑ j, A i j * w j) := by
    ext w i; simp [Matrix.mulVec, dotProduct]
  rw [h_eq]
  fun_prop

/-- **Smoothed soft-margin reformulation (`contribution.tex:27-33`)**:
`sup_{w ∈ 𝒫^n} (-f̃⋆(-A w)) = -(inf_{θ ∈ -A 𝒫^n} f̃⋆(θ))`. -/
theorem smoothed_softMargin_eq_neg_inf_negSimplex {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (⨆ w ∈ probSimplex n,
        -fenchelConj (regularizedSimplexObj m ν η) (-(A.mulVec w))) =
      -(⨅ θ ∈ negSimplexImage A, ((smoothedConjReal ν η θ : ℝ) : EReal)) := by
  have h_neg : -(⨅ θ ∈ negSimplexImage A, ((smoothedConjReal ν η θ : ℝ) : EReal)) =
      ⨆ θ ∈ negSimplexImage A, -((smoothedConjReal ν η θ : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [← neg_neg (⨆ θ ∈ negSimplexImage A, -((smoothedConjReal ν η θ : ℝ) : EReal)),
        EReal.neg_le_neg_iff]
      refine le_iInf fun θ ↦ le_iInf fun hθ ↦ ?_
      rw [← neg_neg (((smoothedConjReal ν η θ : ℝ) : EReal)), EReal.neg_le_neg_iff]
      exact le_iSup₂ (f := fun θ _ ↦ -((smoothedConjReal ν η θ : ℝ) : EReal)) θ hθ
    · refine iSup₂_le fun θ hθ ↦ ?_
      rw [EReal.neg_le_neg_iff]
      exact iInf₂_le θ hθ
  rw [h_neg]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun w hw ↦ ?_
    rw [fenchelConj_regularizedSimplexObj_eq hν_pos hν_le hη]
    exact le_iSup₂ (f := fun θ _ ↦ -((smoothedConjReal ν η θ : ℝ) : EReal))
      (-(A.mulVec w)) ⟨w, hw, rfl⟩
  · refine iSup₂_le fun θ ⟨w, hw, hθ⟩ ↦ ?_
    rw [← hθ, ← fenchelConj_regularizedSimplexObj_eq hν_pos hν_le hη]
    exact le_iSup₂ (f := fun w _ ↦
      -fenchelConj (regularizedSimplexObj m ν η) (-(A.mulVec w))) w hw

/-! ### C-ERLPBoost distribution update, LMO, and short-step correspondence -/

/-- **C-ERLPBoost distribution update (`eq:cerlpb_update`, `contribution.tex:41-45`)**:
`d_t = arg min_{d ∈ 𝒫^m_ν} (dᵀ A w_t + (1 / η) Δ(d))` equals `∇f̃⋆(-A w_t)`. -/
theorem cerlpbDistUpdate_eq_smoothedConjGrad {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) :
    let dStar := smoothedConjGrad ν η (-(A.mulVec w))
    dStar ∈ cappedSimplex m ν ∧
      (∀ d ∈ cappedSimplex m ν,
        dStar ⬝ᵥ (A.mulVec w) + (1 / η) * uniformRelEntropy dStar ≤
          d ⬝ᵥ (A.mulVec w) + (1 / η) * uniformRelEntropy d) ∧
      (∀ d ∈ cappedSimplex m ν,
        (∀ d' ∈ cappedSimplex m ν,
          d ⬝ᵥ (A.mulVec w) + (1 / η) * uniformRelEntropy d ≤
            d' ⬝ᵥ (A.mulVec w) + (1 / η) * uniformRelEntropy d') →
        d = dStar) := by
  intro dStar
  refine ⟨smoothedConjGrad_mem_cappedSimplex hν_pos hν_le hη _, ?_, ?_⟩
  · intro d hd
    have hmax := smoothedConjGrad_isMaxOn hν_pos hν_le hη (-(A.mulVec w)) hd
    change d ⬝ᵥ -(A.mulVec w) - (1 / η) * uniformRelEntropy d ≤
      dStar ⬝ᵥ -(A.mulVec w) - (1 / η) * uniformRelEntropy dStar at hmax
    simp only [dotProduct_neg] at hmax
    linarith
  · intro d hd hmin
    refine eq_smoothedConjGrad_of_isMaxOn hν_pos hν_le hη (-(A.mulVec w)) hd fun d' hd' ↦ ?_
    have hle := hmin d' hd'
    change d' ⬝ᵥ -(A.mulVec w) - (1 / η) * uniformRelEntropy d' ≤
      d ⬝ᵥ -(A.mulVec w) - (1 / η) * uniformRelEntropy d
    simp only [dotProduct_neg]
    linarith

/-- Edge identity connecting `(Aᵀ d) j` to `-((-A e_j) ⬝ᵥ d)`. -/
theorem edge_eq_neg_dotProduct_negBasis {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin m → ℝ) (j : Fin n) :
    (A.transpose.mulVec d) j = -((-(A.mulVec (stdBasis n j))) ⬝ᵥ d) := by
  rw [neg_dotProduct, neg_neg, dotProduct_comm, ← transpose_mulVec_dotProduct_eq, stdBasis_def]
  simp [dotProduct, Pi.single_apply]

/-- Linear minimization oracle over a set `X ⊆ Fin m → ℝ` with respect to dot product. -/
@[expose] def IsLinearMinOracleDot {m : ℕ} (X : Set (Fin m → ℝ))
    (g v : Fin m → ℝ) : Prop :=
  v ∈ X ∧ ∀ z ∈ X, v ⬝ᵥ g ≤ z ⬝ᵥ g

/-- Equivalence between `IsLinearMinOracleDot` on `Fin m → ℝ` and
`Optimization.IsLinearMinOracle` on `EuclideanSpace ℝ (Fin m)`. -/
theorem isLinearMinOracleDot_iff_optimization {m : ℕ} (X : Set (Fin m → ℝ))
    (g v : Fin m → ℝ) :
    IsLinearMinOracleDot X g v ↔
      Optimization.IsLinearMinOracle
        ((WithLp.equiv 2 (Fin m → ℝ)).symm '' X)
        ((WithLp.equiv 2 (Fin m → ℝ)).symm g)
        ((WithLp.equiv 2 (Fin m → ℝ)).symm v) := by
  rw [Optimization.isLinearMinOracle_iff]
  simp only [IsLinearMinOracleDot, Set.mem_image,
    Equiv.injective (WithLp.equiv 2 (Fin m → ℝ)).symm |>.eq_iff, exists_eq_right,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  refine ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hmin⟩ ↦ ⟨hv, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hmin z hz
  · intro z hz; exact hmin _ ⟨z, hz, rfl⟩

/-- **LMO equivalence (`contribution.tex:51-57`)**:
A hypothesis index `j* : Fin n` maximizes the edge `(d_tᵀ A)_j` over `j : Fin n` if and only if
`-A e_{j*}` minimizes `θᵀ ∇f̃⋆(θ_t)` over all `θ ∈ -A 𝒫^n`. -/
theorem maxEdge_iff_fwLMO_negSimplex {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (jStar : Fin n) :
    (∀ j : Fin n, (A.transpose.mulVec d) j ≤ (A.transpose.mulVec d) jStar) ↔
      IsLinearMinOracleDot (negSimplexImage A) d (-(A.mulVec (stdBasis n jStar))) := by
  refine ⟨fun hmax ↦ ?_, fun hlmo j ↦ ?_⟩
  · refine ⟨⟨stdBasis n jStar, stdBasis_mem_probSimplex n jStar, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    have hw_decomp : -(A.mulVec w) = ∑ j : Fin n, w j • (-(A.mulVec (stdBasis n j))) := by
      conv_lhs => arg 1; rw [← sum_smul_stdBasis_eq w]
      rw [Matrix.mulVec_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, smul_neg]
    rw [hw_decomp, sum_dotProduct]
    calc ∑ j : Fin n, (w j • -(A.mulVec (stdBasis n j))) ⬝ᵥ d
        = ∑ j : Fin n, w j * ((-(A.mulVec (stdBasis n j))) ⬝ᵥ d) := by
          refine Finset.sum_congr rfl fun j _ ↦ smul_dotProduct _ _ _
      _ ≥ ∑ j : Fin n, w j * ((-(A.mulVec (stdBasis n jStar))) ⬝ᵥ d) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.1 j)
          have hj := hmax j
          rw [edge_eq_neg_dotProduct_negBasis, edge_eq_neg_dotProduct_negBasis] at hj
          linarith
      _ = (∑ j : Fin n, w j) * ((-(A.mulVec (stdBasis n jStar))) ⬝ᵥ d) := by
          rw [← Finset.sum_mul]
      _ = (-(A.mulVec (stdBasis n jStar))) ⬝ᵥ d := by
          rw [hw.2, one_mul]
  · have hmem : -(A.mulVec (stdBasis n j)) ∈ negSimplexImage A :=
      ⟨stdBasis n j, stdBasis_mem_probSimplex n j, rfl⟩
    have hle := hlmo.2 _ hmem
    rw [edge_eq_neg_dotProduct_negBasis, edge_eq_neg_dotProduct_negBasis]
    linarith

/-- **Short-step correspondence (`preliminary.tex:236-243`, `contribution.tex:60-66`)**:
For `θ_t = -A w_t`, `s_{t+1} = -A e_{j+1}`, and `d_t = ∇f̃⋆(θ_t)`, the Frank-Wolfe short step on
`f̃⋆` over `-A 𝒫^n` equals the C-ERLPBoost short step `clipUnit ((d_tᵀ A (e_{j+1} - w_t)) /
(η ‖A (e_{j+1} - w_t)‖_∞^2))`, and `θ_t + λ_t (s_{t+1} - θ_t) = -A (w_t + λ_t (e_{j+1} - w_t))`. -/
theorem cerlpbShortStep_eq_fwShortStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (η : ℝ) (w_t e_next : Fin n → ℝ) (d_t : Fin m → ℝ) :
    let θ_t := -(A.mulVec w_t)
    let s_next := -(A.mulVec e_next)
    clipUnit
        (((θ_t - s_next) ⬝ᵥ d_t) / (η * linfNorm (s_next - θ_t) ^ 2)) =
      clipUnit
        ((d_t ⬝ᵥ A.mulVec (e_next - w_t)) / (η * linfNorm (A.mulVec (e_next - w_t)) ^ 2)) ∧
      ∀ lam : ℝ,
        θ_t + lam • (s_next - θ_t) = -(A.mulVec (w_t + lam • (e_next - w_t))) := by
  intro θ_t s_next
  refine ⟨?_, fun lam ↦ ?_⟩
  · have h_num : (θ_t - s_next) ⬝ᵥ d_t = d_t ⬝ᵥ A.mulVec (e_next - w_t) := by
      dsimp [θ_t, s_next]
      rw [Matrix.mulVec_sub, dotProduct_comm]
      congr 1
      ext i
      simp [Pi.sub_apply]
      ring
    have h_norm : linfNorm (s_next - θ_t) = linfNorm (A.mulVec (e_next - w_t)) := by
      dsimp [θ_t, s_next]
      rw [Matrix.mulVec_sub, linfNorm_def, linfNorm_def, ← norm_neg]
      congr 1
      ext i
      simp only [Pi.neg_apply, Pi.sub_apply]
      ring
    rw [h_num, h_norm]
  · dsimp [θ_t, s_next]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    ext i
    simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-! ### Active atoms and primal-dual specifications of C-ERLPBoost, ERLPBoost, and LPBoost -/

/-- Active atoms `-A ℰ_t = { -A e_j | j ∈ J_t } ⊆ -A 𝒫^n` (`contribution.tex:75-78`). -/
@[expose] def activeNegAtoms {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin n)) : Set (Fin m → ℝ) :=
  (fun w ↦ -(A.mulVec w)) '' activeBasisSet J

/-- Image of `CH(ℰ_t)` under `w ↦ -A w` equals `CH(-A ℰ_t)`. -/
theorem image_convexHull_negMulVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin n)) :
    (fun w ↦ -(A.mulVec w)) '' convexHull ℝ (activeBasisSet J) =
      convexHull ℝ (activeNegAtoms A J) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := -(Matrix.mulVecLin A)
  have hL : (fun w ↦ -(A.mulVec w)) = L := by
    ext w i; simp [L]
  rw [hL, LinearMap.image_convexHull]
  rfl

/-- One iteration of **C-ERLPBoost** (`eq:cerlpb_update`, `related_work.tex:66-75`,
`contribution.tex:41-66`):
1. `0 < ν ∧ ν ≤ m ∧ 0 < η`, `w_t ∈ 𝒫^n`, and `d_t ∈ 𝒫^m_ν` minimizes
   `d ↦ dᵀ A w_t + (1 / η) Δ(d)` over `𝒫^m_ν`;
2. `j_{next}` maximizes the edge `(d_tᵀ A)_j`;
3. `w_{next} = w_t + λ_t (e_{j_{next}} - w_t)` with short-step `λ_t` (`eq:short_step_update`). -/
@[expose] def IsCERLPBoostStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (w_t : Fin n → ℝ) (d_t : Fin m → ℝ) (j_next : Fin n) (w_next : Fin n → ℝ) : Prop :=
  (0 < ν ∧ ν ≤ m ∧ 0 < η) ∧
    w_t ∈ probSimplex n ∧
    d_t ∈ cappedSimplex m ν ∧
    (∀ d ∈ cappedSimplex m ν,
      d_t ⬝ᵥ A.mulVec w_t + (1 / η) * uniformRelEntropy d_t ≤
        d ⬝ᵥ A.mulVec w_t + (1 / η) * uniformRelEntropy d) ∧
    (∀ j : Fin n, (A.transpose.mulVec d_t) j ≤ (A.transpose.mulVec d_t) j_next) ∧
    let lam := clipUnit
      ((d_t ⬝ᵥ A.mulVec (stdBasis n j_next - w_t)) /
        (η * linfNorm (A.mulVec (stdBasis n j_next - w_t)) ^ 2))
    w_next = w_t + lam • (stdBasis n j_next - w_t)

/-- The distribution `d_t` in a C-ERLPBoost step equals `smoothedConjGrad ν η (-(A.mulVec w_t))`. -/
theorem IsCERLPBoostStep.dist_eq_smoothedConjGrad {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ν η : ℝ} {w_t : Fin n → ℝ} {d_t : Fin m → ℝ} {j_next : Fin n} {w_next : Fin n → ℝ}
    (hstep : IsCERLPBoostStep A ν η w_t d_t j_next w_next) :
    d_t = smoothedConjGrad ν η (-(A.mulVec w_t)) := by
  obtain ⟨⟨hν_pos, hν_le, hη⟩, _, hd_mem, hd_min, _, _⟩ := hstep
  exact (cerlpbDistUpdate_eq_smoothedConjGrad hν_pos hν_le hη A w_t).2.2 d_t hd_mem hd_min

/-- Primal distribution update of **ERLPBoost** (`eq:erlpb_update`, `related_work.tex:38-43`):
`d_t ∈ 𝒫^m_ν` minimizes `max_{j ∈ J_t} (dᵀ A)_j + (1 / η) Δ(d)` over `𝒫^m_ν`. -/
@[expose] def IsERLPBoostPrimalStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (J_t : Finset (Fin n)) (hJ : J_t.Nonempty) (d_t : Fin m → ℝ) : Prop :=
  d_t ∈ cappedSimplex m ν ∧
    ∀ d ∈ cappedSimplex m ν,
      maxSubsetCoord J_t hJ (A.transpose.mulVec d_t) + (1 / η) * uniformRelEntropy d_t ≤
        maxSubsetCoord J_t hJ (A.transpose.mulVec d) + (1 / η) * uniformRelEntropy d

/-- Dual weight and distribution update of **ERLPBoost** (`eq:erlpb_weight`,
`contribution.tex:82,89-93`):
1. `w_t ∈ CH(ℰ_t)` maximizes `-f̃⋆(-A w)` over `CH(ℰ_t)`;
2. `d_t = ∇f̃⋆(-A w_t)`. -/
@[expose] def IsERLPBoostStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (J_t : Finset (Fin n)) (w_t : Fin n → ℝ) (d_t : Fin m → ℝ) : Prop :=
  w_t ∈ convexHull ℝ (activeBasisSet J_t) ∧
    (∀ w ∈ convexHull ℝ (activeBasisSet J_t),
      smoothedConjReal ν η (-(A.mulVec w_t)) ≤ smoothedConjReal ν η (-(A.mulVec w))) ∧
    d_t = smoothedConjGrad ν η (-(A.mulVec w_t))

private lemma dotProduct_mulVec_le_maxSubsetCoord {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin n)) (hJ : J.Nonempty)
    (d : Fin m → ℝ) {w : Fin n → ℝ} (hw : w ∈ convexHull ℝ (activeBasisSet J)) :
    d ⬝ᵥ A.mulVec w ≤ maxSubsetCoord J hJ (A.transpose.mulVec d) := by
  obtain ⟨hw_simp, hw_zero⟩ := (mem_convexHull_activeBasisSet_iff J w).mp hw
  rw [← transpose_mulVec_dotProduct_eq]
  have hsum_J : (A.transpose.mulVec d) ⬝ᵥ w = ∑ j ∈ J, (A.transpose.mulVec d) j * w j := by
    change ∑ j : Fin n, (A.transpose.mulVec d) j * w j = ∑ j ∈ J, (A.transpose.mulVec d) j * w j
    symm
    exact Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [hw_zero j hj]
  have hw_J : ∑ j ∈ J, w j = 1 :=
    (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ hw_zero j hj).trans hw_simp.2
  calc (A.transpose.mulVec d) ⬝ᵥ w
      = ∑ j ∈ J, (A.transpose.mulVec d) j * w j := hsum_J
    _ ≤ ∑ j ∈ J, maxSubsetCoord J hJ (A.transpose.mulVec d) * w j :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' (A.transpose.mulVec d) hj) (hw_simp.1 j)
    _ = maxSubsetCoord J hJ (A.transpose.mulVec d) * ∑ j ∈ J, w j := by rw [← Finset.mul_sum]
    _ = maxSubsetCoord J hJ (A.transpose.mulVec d) := by rw [hw_J, mul_one]

/-- Zero duality gap on `J_t` for ERLPBoost yields primal optimality (`IsERLPBoostPrimalStep`),
dual optimality (`IsERLPBoostStep`), and `d_t = smoothedConjGrad ν η (-(A.mulVec w_t))`. -/
theorem erlpb_primal_dual_of_zero_gap {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (A : Matrix (Fin m) (Fin n) ℝ) (J_t : Finset (Fin n)) (hJ : J_t.Nonempty)
    {d_t : Fin m → ℝ} {w_t : Fin n → ℝ}
    (hd_mem : d_t ∈ cappedSimplex m ν)
    (hw_mem : w_t ∈ convexHull ℝ (activeBasisSet J_t))
    (hgap : maxSubsetCoord J_t hJ (A.transpose.mulVec d_t) + (1 / η) * uniformRelEntropy d_t =
      -smoothedConjReal ν η (-(A.mulVec w_t))) :
    IsERLPBoostPrimalStep A ν η J_t hJ d_t ∧
      IsERLPBoostStep A ν η J_t w_t d_t ∧
      d_t = smoothedConjGrad ν η (-(A.mulVec w_t)) := by
  have hweak : ∀ d ∈ cappedSimplex m ν, ∀ w ∈ convexHull ℝ (activeBasisSet J_t),
      -smoothedConjReal ν η (-(A.mulVec w)) ≤
        d ⬝ᵥ A.mulVec w + (1 / η) * uniformRelEntropy d ∧
      d ⬝ᵥ A.mulVec w + (1 / η) * uniformRelEntropy d ≤
        maxSubsetCoord J_t hJ (A.transpose.mulVec d) + (1 / η) * uniformRelEntropy d := by
    intro d hd w hw
    refine ⟨?_, ?_⟩
    · have hmax := smoothedConjGrad_isMaxOn hν_pos hν_le hη (-(A.mulVec w)) hd
      change d ⬝ᵥ -(A.mulVec w) - (1 / η) * uniformRelEntropy d ≤
        smoothedConjReal ν η (-(A.mulVec w)) at hmax
      rw [dotProduct_neg] at hmax
      linarith
    · linarith [dotProduct_mulVec_le_maxSubsetCoord A J_t hJ d hw]
  have hd_grad : d_t = smoothedConjGrad ν η (-(A.mulVec w_t)) := by
    obtain ⟨h1, h2⟩ := hweak d_t hd_mem w_t hw_mem
    have h_eq : d_t ⬝ᵥ A.mulVec w_t + (1 / η) * uniformRelEntropy d_t =
        -smoothedConjReal ν η (-(A.mulVec w_t)) := by linarith
    refine eq_smoothedConjGrad_of_isMaxOn hν_pos hν_le hη (-(A.mulVec w_t)) hd_mem fun d' hd' ↦ ?_
    have hmax := smoothedConjGrad_isMaxOn hν_pos hν_le hη (-(A.mulVec w_t)) hd'
    change smoothedConjPrimalTerm η (-(A.mulVec w_t)) d' ≤
      smoothedConjReal ν η (-(A.mulVec w_t)) at hmax
    change smoothedConjPrimalTerm η (-(A.mulVec w_t)) d' ≤
      d_t ⬝ᵥ -(A.mulVec w_t) - (1 / η) * uniformRelEntropy d_t
    rw [dotProduct_neg]
    linarith
  refine ⟨⟨hd_mem, fun d hd ↦ ?_⟩, ⟨hw_mem, fun w hw ↦ ?_, hd_grad⟩, hd_grad⟩
  · obtain ⟨h1, h2⟩ := hweak d hd w_t hw_mem
    linarith
  · obtain ⟨h1, h2⟩ := hweak d_t hd_mem w hw
    linarith

/-- Primal distribution update of **LPBoost** (`eq:lpb_update`, `related_work.tex:22-27`):
`d_t ∈ 𝒫^m_ν` minimizes `max_{j ∈ J_t} (dᵀ A)_j` over `𝒫^m_ν`. -/
@[expose] def IsLPBoostPrimalStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν : ℝ)
    (J_t : Finset (Fin n)) (hJ : J_t.Nonempty) (d_t : Fin m → ℝ) : Prop :=
  d_t ∈ cappedSimplex m ν ∧
    ∀ d ∈ cappedSimplex m ν,
      maxSubsetCoord J_t hJ (A.transpose.mulVec d_t) ≤
        maxSubsetCoord J_t hJ (A.transpose.mulVec d)

/-- Dual weight and distribution update of **LPBoost** (`eq:lpb_weight`,
`contribution.tex:81,84-88`):
1. `w_t ∈ CH(ℰ_t)` maximizes `-f⋆(-A w)` over `CH(ℰ_t)`;
2. `d_t ∈ 𝒫^m_ν` and `-A w_t ∈ ∂f(d_t)` (equivalently `d_t ∈ ∂f⋆(-A w_t)` by Fenchel–Young
   equality). -/
@[expose] def IsLPBoostStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν : ℝ)
    (J_t : Finset (Fin n)) (w_t : Fin n → ℝ) (d_t : Fin m → ℝ) : Prop :=
  w_t ∈ convexHull ℝ (activeBasisSet J_t) ∧
    (∀ w ∈ convexHull ℝ (activeBasisSet J_t),
      -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) ≤
        -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w_t))) ∧
    d_t ∈ cappedSimplex m ν ∧
    -(dotDual w_t).comp (transposeMulVecCLM A) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing (indicatorCappedSimplex m ν) d_t

/-- Zero duality gap on `J_t` for LPBoost yields primal optimality (`IsLPBoostPrimalStep`),
dual optimality (`IsLPBoostStep`), and `-A w_t ∈ ∂f(d_t)`. -/
theorem lpboost_primal_dual_of_zero_gap {m n : ℕ} {ν : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (J_t : Finset (Fin n)) (hJ : J_t.Nonempty)
    {d_t : Fin m → ℝ} {w_t : Fin n → ℝ}
    (hd_mem : d_t ∈ cappedSimplex m ν)
    (hw_mem : w_t ∈ convexHull ℝ (activeBasisSet J_t))
    (hgap : ((maxSubsetCoord J_t hJ (A.transpose.mulVec d_t) : ℝ) : EReal) =
      -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w_t))) :
    IsLPBoostPrimalStep A ν J_t hJ d_t ∧
      IsLPBoostStep A ν J_t w_t d_t ∧
      -(dotDual w_t).comp (transposeMulVecCLM A) ∈
        TauCeti.subdifferential TauCeti.strongDualPairing (indicatorCappedSimplex m ν) d_t := by
  have hweak : ∀ d ∈ cappedSimplex m ν, ∀ w ∈ convexHull ℝ (activeBasisSet J_t),
      -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) ≤
        ((d ⬝ᵥ A.mulVec w : ℝ) : EReal) ∧
      ((d ⬝ᵥ A.mulVec w : ℝ) : EReal) ≤
        ((maxSubsetCoord J_t hJ (A.transpose.mulVec d) : ℝ) : EReal) := by
    intro d hd w hw
    refine ⟨?_, EReal.coe_le_coe_iff.mpr (dotProduct_mulVec_le_maxSubsetCoord A J_t hJ d hw)⟩
    rw [neg_fenchelConj_indicatorCappedSimplex]
    exact iInf₂_le d hd
  have hsub : -(dotDual w_t).comp (transposeMulVecCLM A) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing (indicatorCappedSimplex m ν) d_t := by
    classical
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨?_, ?_, fun d' ↦ ?_⟩
    · simp only [indicatorCappedSimplex_def, hd_mem, ↓reduceIte]; exact EReal.coe_ne_bot 0
    · simp only [indicatorCappedSimplex_def, hd_mem, ↓reduceIte]; exact EReal.coe_ne_top 0
    · simp only [indicatorCappedSimplex_def, hd_mem, ↓reduceIte, zero_add]
      split_ifs with hd'
      · obtain ⟨h1, _⟩ := hweak d' hd' w_t hw_mem
        rw [← hgap] at h1
        have hle_val : maxSubsetCoord J_t hJ (A.transpose.mulVec d_t) ≤ d' ⬝ᵥ A.mulVec w_t :=
          EReal.coe_le_coe_iff.mp h1
        have hdt_le : d_t ⬝ᵥ A.mulVec w_t ≤ d' ⬝ᵥ A.mulVec w_t :=
          (dotProduct_mulVec_le_maxSubsetCoord A J_t hJ d_t hw_mem).trans hle_val
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff, TauCeti.strongDualPairing_apply, neg_apply,
          ContinuousLinearMap.comp_apply, transposeMulVecCLM_apply, dotDual_apply,
          transpose_mulVec_dotProduct_eq, sub_dotProduct]
        linarith
      · exact le_top
  refine ⟨⟨hd_mem, fun d hd ↦ ?_⟩, ⟨hw_mem, fun w hw ↦ ?_, hd_mem, hsub⟩, hsub⟩
  · obtain ⟨h1, h2⟩ := hweak d hd w_t hw_mem
    rw [← hgap] at h1
    exact EReal.coe_le_coe_iff.mp (h1.trans h2)
  · obtain ⟨h1, h2⟩ := hweak d_t hd_mem w hw
    rw [← hgap]
    exact h1.trans h2

/-! ### Frank-Wolfe unification (`Theorem 2`, `contribution.tex:101-103`) -/

/-- A single Frank-Wolfe step on `smoothedConjReal ν η` over `-A 𝒫^n` with short-step rule
(`preliminary.tex:222-246`, `contribution.tex:45-68`). -/
@[expose] def IsFWShortStepOnNegSimplex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (θ_t s_next θ_next : Fin m → ℝ) : Prop :=
  θ_t ∈ negSimplexImage A ∧
    IsLinearMinOracleDot (negSimplexImage A) (smoothedConjGrad ν η θ_t) s_next ∧
    let lam := clipUnit
      (((θ_t - s_next) ⬝ᵥ smoothedConjGrad ν η θ_t) /
        (η * linfNorm (s_next - θ_t) ^ 2))
    θ_next = θ_t + lam • (s_next - θ_t)

/-- A Fully-Corrective Frank-Wolfe iterate minimizing `φ : (Fin m → ℝ) → EReal` over
`CH(S_t)` (`preliminary.tex:255-261`, `contribution.tex:94-96`). -/
@[expose] def IsFullyCorrectiveFWIterate {m : ℕ} (φ : (Fin m → ℝ) → EReal)
    (S_t : Set (Fin m → ℝ)) (θ_t : Fin m → ℝ) : Prop :=
  θ_t ∈ convexHull ℝ S_t ∧ ∀ θ ∈ convexHull ℝ S_t, φ θ_t ≤ φ θ

private lemma fenchelConj_indicatorCappedSimplex_subgradient {m n : ℕ} {ν : ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {w_t : Fin n → ℝ} {d_t : Fin m → ℝ}
    (hd_mem : d_t ∈ cappedSimplex m ν)
    (hsub : -(dotDual w_t).comp (transposeMulVecCLM A) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing (indicatorCappedSimplex m ν) d_t) :
    d_t ∈ TauCeti.subdifferential (dotBilinear m).flip
      (fenchelConj (indicatorCappedSimplex m ν)) (-(A.mulVec w_t)) := by
  classical
  let θ := -(A.mulVec w_t)
  have hd_top : indicatorCappedSimplex m ν d_t ≠ ⊤ := by
    simp only [indicatorCappedSimplex_def, hd_mem, ↓reduceIte]; exact EReal.coe_ne_top 0
  rw [TauCeti.mem_subdifferential_iff] at hsub
  obtain ⟨_, _, hsub_ineq⟩ := hsub
  have h_le_dt : ∀ d' ∈ cappedSimplex m ν, d' ⬝ᵥ θ ≤ d_t ⬝ᵥ θ := by
    intro d' hd'
    have h1 := hsub_ineq d'
    simp only [indicatorCappedSimplex_def, hd_mem, hd', ↓reduceIte, zero_add] at h1
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, TauCeti.strongDualPairing_apply, neg_apply,
      ContinuousLinearMap.comp_apply, transposeMulVecCLM_apply, dotDual_apply,
      transpose_mulVec_dotProduct_eq, sub_dotProduct] at h1
    have hneg : ∀ u : Fin m → ℝ, u ⬝ᵥ θ = -(u ⬝ᵥ A.mulVec w_t) := fun u ↦ dotProduct_neg u _
    rw [hneg d', hneg d_t]
    linarith
  have hfStar_eq : fenchelConj (indicatorCappedSimplex m ν) θ = ((d_t ⬝ᵥ θ : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [fenchelConj_apply]
      refine iSup_le fun d' ↦ ?_
      simp only [indicatorCappedSimplex_def]
      split_ifs with hd'
      · rw [sub_zero, EReal.coe_le_coe_iff]
        exact h_le_dt d' hd'
      · rw [EReal.sub_top]
        exact bot_le
    · rw [fenchelConj_apply]
      refine le_iSup_of_le d_t ?_
      simp only [indicatorCappedSimplex_def, hd_mem, ↓reduceIte, sub_zero, le_rfl]
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨TauCeti.fenchelConjugate_ne_bot (dotBilinear m) hd_top θ, ?_, fun θ' ↦ ?_⟩
  · rw [hfStar_eq]; exact EReal.coe_ne_top _
  · rw [hfStar_eq]
    have h_pair : ((dotBilinear m).flip (θ' - θ)) d_t = d_t ⬝ᵥ (θ' - θ) := rfl
    rw [h_pair, ← EReal.coe_add, dotProduct_sub, add_sub_cancel, fenchelConj_apply]
    refine le_iSup_of_le d_t ?_
    simp only [indicatorCappedSimplex_def, hd_mem, ↓reduceIte, sub_zero, le_rfl]

/-- **Theorem 2 (`contribution.tex:101-103`)**:
*LPBoost, ERLPBoost, and C-ERLPBoost are instances of the Frank-Wolfe algorithm:*
1. Every C-ERLPBoost step `(w_t, d_t, j_{next}, w_{next})` induces a short-step Frank-Wolfe step on
   `f̃⋆` over `-A 𝒫^n` with iterates `θ_t = -A w_t`, `s_{next} = -A e_{j_{next}}`,
   `θ_{next} = -A w_{next}`, `HasFDerivAt (smoothedConjReal ν η) (dotDual d_t) (-A w_t)`, and
   `Optimization.IsLinearMinOracle` on `EuclideanSpace ℝ (Fin m)`.
2. Every ERLPBoost step `(w_t, d_t)` over `J_t` (for `0 < ν ≤ m`, `0 < η`) induces a
   Fully-Corrective Frank-Wolfe iterate `θ_t = -A w_t` minimizing `f̃⋆` over `CH(-A ℰ_t)` with
   gradient `∇f̃⋆(θ_t) = d_t` and `HasFDerivAt (smoothedConjReal ν η) (dotDual d_t) (-A w_t)`.
3. Every LPBoost step `(w_t, d_t)` over `J_t` induces a Fully-Corrective Frank-Wolfe iterate
   `θ_t = -A w_t` minimizing `f⋆` over `CH(-A ℰ_t)` with `d_t ∈ 𝒫^m_ν` and
   `d_t ∈ ∂f⋆(-A w_t)`. -/
theorem boosting_algorithms_are_frank_wolfe {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ {ν η : ℝ} {w_t : Fin n → ℝ} {d_t : Fin m → ℝ} {j_next : Fin n} {w_next : Fin n → ℝ},
      IsCERLPBoostStep A ν η w_t d_t j_next w_next →
        IsFWShortStepOnNegSimplex A ν η
          (-(A.mulVec w_t)) (-(A.mulVec (stdBasis n j_next))) (-(A.mulVec w_next)) ∧
        HasFDerivAt (smoothedConjReal ν η) (dotDual d_t) (-(A.mulVec w_t)) ∧
        Optimization.IsLinearMinOracle
          ((WithLp.equiv 2 (Fin m → ℝ)).symm '' negSimplexImage A)
          ((WithLp.equiv 2 (Fin m → ℝ)).symm d_t)
          ((WithLp.equiv 2 (Fin m → ℝ)).symm (-(A.mulVec (stdBasis n j_next))))) ∧
    (∀ {ν η : ℝ} {J_t : Finset (Fin n)} {w_t : Fin n → ℝ} {d_t : Fin m → ℝ},
      0 < ν → ν ≤ m → 0 < η →
      IsERLPBoostStep A ν η J_t w_t d_t →
        IsFullyCorrectiveFWIterate
          (fun θ ↦ ((smoothedConjReal ν η θ : ℝ) : EReal))
          (activeNegAtoms A J_t) (-(A.mulVec w_t)) ∧
        smoothedConjGrad ν η (-(A.mulVec w_t)) = d_t ∧
        HasFDerivAt (smoothedConjReal ν η) (dotDual d_t) (-(A.mulVec w_t))) ∧
    (∀ {ν : ℝ} {J_t : Finset (Fin n)} {w_t : Fin n → ℝ} {d_t : Fin m → ℝ},
      IsLPBoostStep A ν J_t w_t d_t →
        IsFullyCorrectiveFWIterate
          (fenchelConj (indicatorCappedSimplex m ν))
          (activeNegAtoms A J_t) (-(A.mulVec w_t)) ∧
        d_t ∈ cappedSimplex m ν ∧
        d_t ∈ TauCeti.subdifferential (dotBilinear m).flip
          (fenchelConj (indicatorCappedSimplex m ν)) (-(A.mulVec w_t))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ν η w_t d_t j_next w_next hstep
    have hd_grad : d_t = smoothedConjGrad ν η (-(A.mulVec w_t)) :=
      hstep.dist_eq_smoothedConjGrad
    obtain ⟨⟨hν_pos, hν_le, hη⟩, hw_t, _, _, hmax, hw_next⟩ := hstep
    have hlmo_dot : IsLinearMinOracleDot (negSimplexImage A) d_t
        (-(A.mulVec (stdBasis n j_next))) :=
      (maxEdge_iff_fwLMO_negSimplex A d_t j_next).mp hmax
    refine ⟨⟨⟨w_t, hw_t, rfl⟩, ?_, ?_⟩, ?_, ?_⟩
    · rwa [← hd_grad]
    · dsimp only
      obtain ⟨h_lam, h_vec⟩ :=
        cerlpbShortStep_eq_fwShortStep A η w_t (stdBasis n j_next) d_t
      rw [← hd_grad, h_lam, h_vec]
      exact congrArg (fun w ↦ -(A.mulVec w)) hw_next
    · rw [hd_grad]
      exact hasFDerivAt_smoothedConjReal hν_pos hν_le hη (-(A.mulVec w_t))
    · exact (isLinearMinOracleDot_iff_optimization _ _ _).mp hlmo_dot
  · intro ν η J_t w_t d_t hν_pos hν_le hη ⟨hw_t, hmin, hd_t⟩
    refine ⟨⟨?_, ?_⟩, hd_t.symm, ?_⟩
    · rw [← image_convexHull_negMulVec_eq]
      exact ⟨w_t, hw_t, rfl⟩
    · rw [← image_convexHull_negMulVec_eq]
      rintro _ ⟨w, hw, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hmin w hw)
    · rw [hd_t]
      exact hasFDerivAt_smoothedConjReal hν_pos hν_le hη (-(A.mulVec w_t))
  · intro ν J_t w_t d_t ⟨hw_t, hmax, hd_t, hsub⟩
    refine ⟨⟨?_, ?_⟩, hd_t, fenchelConj_indicatorCappedSimplex_subgradient hd_t hsub⟩
    · rw [← image_convexHull_negMulVec_eq]
      exact ⟨w_t, hw_t, rfl⟩
    · rw [← image_convexHull_negMulVec_eq]
      rintro _ ⟨w, hw, rfl⟩
      exact EReal.neg_le_neg_iff.mp (hmax w hw)

end

end Papers.arxiv_2209_10831
