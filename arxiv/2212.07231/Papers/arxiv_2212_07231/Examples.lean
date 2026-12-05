module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Timo Berthold, Mathieu
   Besançon, Thorsten Koch, "Cutting Plane Selection with Analytic Centers and Multiregression",
   arXiv:2212.07231, https://arxiv.org/abs/2212.07231. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.SupportVectorRegression
public import Papers.arxiv_2212_07231.Measures

/-!
# Geometric Counterexamples, Static Root Features, and Multiregression Selection

Concrete two-dimensional counterexamples illustrating the failure modes of classical cut selection
measures under LP-infeasible orthogonal projections, dual degeneracy, and expected improvement,
together with a disproof of the literal cut-dominance wording and formal definitions of the five
static root-node instance features, relative node performance, regression-based measure selector,
cubic-kernel SVR measure predictor, shifted geometric mean, and PCA feature projection components
from Turner, Berthold, Besançon, and Koch (`arXiv:2212.07231`).

## Main declarations

- `infeasibleProjection_counterexample`: 2D polytope $[0, 2]^2$ where cut $(B) : x_0 + x_1 \le 3/2$
  dominates cut $(A) : x_1 \le 3/2$, the orthogonal projection of $x^{LP} = (0, 2)$ onto $(B)$ is
  LP-infeasible ($x_0 = -1/4 < 0$), and $\mathtt{eff}(B, x^{LP}) < \mathtt{eff}(A, x^{LP})$.
- `dualDegeneracy_counterexample`: 2D polytope $[0, 2]^2$ under $\min x_1$ with optimal face
  $[0, 2] \times \{0\}$, analytic center $x^{F_c} = (1, 0)$, and optimal vertices
  $x^{LP}_1 = (0, 0)$, $x^{LP}_2 = (2, 0)$ where $\mathtt{eff}$ at $x^{LP}_2$ prefers
  $(A) : x_0 - x_1 \le 1$ over $(B) : -x_1 \le -1/2$, while $\mathtt{eff}$ at $x^{F_c}$,
  $\mathtt{avgEff}$, and $\mathtt{minEff}$ all prefer $(B)$.
- `expImprov_nonconsistent_counterexample`: 2D polytope $[0, 2]^2$ under $\min x_1$ at
  $x^{LP} = (0, 0)$ where both orthogonal projections onto $(B) : -x_1 \le -1$ and
  $(A) : -x_0 - x_1 \le -1$ are LP-feasible and $(B)$ dominates $(A)$, yet
  $\mathtt{expImprov}(B) = -1 < -1/2 = \mathtt{expImprov}(A)$.
- `not_literal_cutDominance_wording`: proof that no two cuts on any set $P$ can simultaneously
  have $(A)$ separate a subset of $(B)$'s separated points and $(A)$ separate a point not
  separated by $(B)$.
- `dualDegeneracy`, `primalDegeneracy`, `solutionFractionality`, `thinness`, `constraintDensity`:
  the five static root-node features with $[0, 1]$ range bounds.
- `virtualBestNodes`, `relativeNodePerformance`, `selectBestMeasure`, `pcaComponent1`,
  `pcaComponent2`: multi-output regression performance target, argmax measure selector, and first
  two principal component projections.
- `cubicKernel`, `svrMeasureScore`, `selectBestSVRMeasure`, `shiftedGeometricMean`: cubic
  polynomial kernel, SVR measure predictor and argmax policy, and shifted geometric mean with
  constancy, nonnegativity, and monotonicity theorems.

## Source correspondence

Corresponds to `main.tex`:

- Section 3.2–3.3 (`\label{fig:eff_dual_degeneracy}`, lines 468–541, 557, 599–602, 628–663):
  `infeasibleProjection_counterexample`, `dualDegeneracy_counterexample`,
  `expImprov_nonconsistent_counterexample`, `not_literal_cutDominance_wording`.
- Section 3.4 (`\label{subsec:ml_intro}`, lines 665–679): `dualDegeneracy`, `primalDegeneracy`,
  `solutionFractionality`, `thinness`, `constraintDensity` and their `[0, 1]` range theorems.
- Section 4.3 (`\label{subsec:ml_experiments}`, lines 841–861, 1030):
  `virtualBestNodes`, `relativeNodePerformance`, `selectBestMeasure`, `pcaComponent1`,
  `pcaComponent2`, `cubicKernel`, `svrMeasureScore`, `selectBestSVRMeasure`,
  `shiftedGeometricMean`.

## Formalization Notes

See `README.md#formalization-notes` regarding `main.tex:557`, formalized in
`not_literal_cutDominance_wording`.
-/

@[expose] public section

open Set Filter PaperLib
open scoped Matrix BigOperators

namespace Papers.arxiv_2212_07231

/-! ### Auxiliary 2D Euclidean helpers -/

section TwoDimHelpers

private lemma dotProduct_fin2 (u v : Fin 2 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 :=
  Fin.sum_univ_two _

private lemma eucNorm_fin2 (u : Fin 2 → ℝ) :
    eucNorm u = Real.sqrt (u 0 * u 0 + u 1 * u 1) := by
  rw [eucNorm_eq_sqrt_dotProduct, dotProduct_fin2]

private lemma mem_box2D_iff {z : Fin 2 → ℝ} :
    z ∈ Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2) ↔ 0 ≤ z 0 ∧ z 0 ≤ 2 ∧ 0 ≤ z 1 ∧ z 1 ≤ 2 := by
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun ⟨h0, h2⟩ ↦ ⟨h0 0, h2 0, h0 1, h2 1⟩,
    fun ⟨h00, h02, h10, h12⟩ ↦
      ⟨fun i ↦ by fin_cases i <;> simp [h00, h10],
       fun i ↦ by fin_cases i <;> simp [h02, h12]⟩⟩

private lemma lpRelaxSet_zero_box2D :
    lpRelaxSet (0 : Matrix (Fin 1) (Fin 2) ℝ) 0 0 (fun _ ↦ 2) =
      Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2) := by
  ext z
  simp [mem_lpRelaxSet_iff]

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end TwoDimHelpers

/-! ### Counterexample 1: LP-infeasible orthogonal projection (`fig:infeasible_projection`) -/

section CounterexampleInfeasibleProjection

/-- Two-dimensional counterexample (`fig:infeasible_projection`) on $P = [0, 2]^2$ with
$x^{LP} = (0, 2)$: cut $(B) = ((1, 1), 3/2)$ dominates cut $(A) = ((0, 1), 3/2)$ on $P$, the
orthogonal projection of $x^{LP}$ onto $(B)$ is $(-1/4, 7/4) \notin P$, and
$\mathtt{eff}(B, x^{LP}) = \frac{1}{2\sqrt{2}} < \frac{1}{2} = \mathtt{eff}(A, x^{LP})$. -/
theorem infeasibleProjection_counterexample :
    let P : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2)
    let xLP : Fin 2 → ℝ := ![0, 2]
    let αB : Fin 2 → ℝ := ![1, 1]
    let βB : ℝ := 3 / 2
    let αA : Fin 2 → ℝ := ![0, 1]
    let βA : ℝ := 3 / 2
    P = lpRelaxSet (0 : Matrix (Fin 1) (Fin 2) ℝ) 0 0 (fun _ ↦ 2) ∧
      xLP ∈ P ∧
      (∀ z ∈ P, βA < αA ⬝ᵥ z → βB < αB ⬝ᵥ z) ∧
      (∃ z ∈ P, βB < αB ⬝ᵥ z ∧ αA ⬝ᵥ z ≤ βA) ∧
      orthProj αB βB xLP = ![-1 / 4, 7 / 4] ∧
      orthProj αB βB xLP ∉ P ∧
      eff αB βB xLP = 1 / (2 * Real.sqrt 2) ∧
      eff αA βA xLP = 1 / 2 ∧
      eff αB βB xLP < eff αA βA xLP := by
  intro P xLP αB βB αA βA
  have hxLP : xLP ∈ P := mem_box2D_iff.mpr (by simp [xLP])
  have hdom_all : ∀ z ∈ P, βA < αA ⬝ᵥ z → βB < αB ⬝ᵥ z := by
    intro z hz hA
    obtain ⟨hz0, _, _, _⟩ := mem_box2D_iff.mp hz
    simp only [αA, αB, βA, βB, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, zero_add] at hA ⊢
    linarith
  have hdom_ex : ∃ z ∈ P, βB < αB ⬝ᵥ z ∧ αA ⬝ᵥ z ≤ βA := by
    refine ⟨![1, 1], mem_box2D_iff.mpr (by simp), ?_, ?_⟩ <;>
      simp [αA, αB, βA, βB] <;> norm_num
  have hproj : orthProj αB βB xLP = ![-1 / 4, 7 / 4] := by
    ext i
    fin_cases i <;> simp [orthProj_def, αB, βB, xLP] <;> norm_num
  have hproj_notMem : orthProj αB βB xLP ∉ P := by
    rw [hproj, mem_box2D_iff]
    norm_num
  have heffB : eff αB βB xLP = 1 / (2 * Real.sqrt 2) := by
    have hnorm : eucNorm αB = Real.sqrt 2 := by
      rw [eucNorm_fin2]; simp [αB]; norm_num
    rw [eff_def, hnorm]
    simp only [αB, βB, xLP, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have heffA : eff αA βA xLP = 1 / 2 := by
    have hnorm : eucNorm αA = 1 := by
      rw [eucNorm_fin2]; simp [αA]
    rw [eff_def, hnorm]
    simp only [αA, βA, xLP, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hlt : eff αB βB xLP < eff αA βA xLP := by
    rw [heffB, heffA]
    have hpos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith [one_lt_sqrt_two]
  exact ⟨lpRelaxSet_zero_box2D.symm, hxLP, hdom_all, hdom_ex, hproj, hproj_notMem,
    heffB, heffA, hlt⟩

end CounterexampleInfeasibleProjection

/-! ### Counterexample 2: Dual degeneracy (`fig:eff_dual_degeneracy`) -/

section CounterexampleDualDegeneracy

private lemma isIntrinsicAnalyticCenter_optFace_box2D :
    Optimization.IsIntrinsicAnalyticCenter
      (optFaceMatrix (0 : Matrix (Fin 1) (Fin 2) ℝ) ![0, 1])
      (optFaceRhs (0 : Fin 1 → ℝ) (0 : Fin 2 → ℝ) (fun _ : Fin 2 ↦ (2 : ℝ)) 0)
      ![1, 0] := by
  let M := optFaceMatrix (0 : Matrix (Fin 1) (Fin 2) ℝ) ![0, 1]
  let r := optFaceRhs (0 : Fin 1 → ℝ) (0 : Fin 2 → ℝ) (fun _ : Fin 2 ↦ (2 : ℝ)) 0
  have hxP : (![1, 0] : Fin 2 → ℝ) ∈ M.halfspacePolyhedron r := by
    rw [optFaceMatrix_halfspacePolyhedron_eq, lpRelaxSet_zero_box2D]
    exact ⟨mem_box2D_iff.mpr (by simp), by simp⟩
  have hy_eq : ∀ y ∈ M.halfspacePolyhedron r, y 1 = 0 := by
    intro y hy
    rw [optFaceMatrix_halfspacePolyhedron_eq, lpRelaxSet_zero_box2D] at hy
    have hdot : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ y = 0 := hy.2
    rw [dotProduct_fin2] at hdot
    simpa using hdot
  have hnt_iff : ∀ idx, idx ∈ Optimization.nonTightRows M r ↔
      idx = Sum.inl (Sum.inr (Sum.inl 0)) ∨
        idx = Sum.inl (Sum.inr (Sum.inl 1)) ∨
        idx = Sum.inl (Sum.inr (Sum.inr 0)) := by
    intro idx
    rw [Optimization.mem_nonTightRows_iff]
    rcases idx with (i | k | k) | u | u
    · simp [M, r]
    · fin_cases k
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨![1, 0], hxP, by simp [M, r]⟩⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨![1, 0], hxP, by simp [M, r]⟩⟩
    · fin_cases k
      · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨![1, 0], hxP, by simp [M, r]⟩⟩
      · refine ⟨fun ⟨y, hy, hlt⟩ ↦ ?_, fun h ↦ by rcases h with h | h | h <;> cases h⟩
        have hy1 : y 1 = 0 := hy_eq y hy
        simp [M, r, hy1] at hlt
    · refine ⟨fun ⟨y, hy, hlt⟩ ↦ ?_, fun h ↦ by rcases h with h | h | h <;> cases h⟩
      cases u
      have hy1 : Matrix.vecHead (Matrix.vecTail y) = 0 := hy_eq y hy
      have hlt' : Matrix.vecHead (Matrix.vecTail y) < 0 := by simpa [M, r] using hlt
      linarith
    · refine ⟨fun ⟨y, hy, hlt⟩ ↦ ?_, fun h ↦ by rcases h with h | h | h <;> cases h⟩
      cases u
      have hy1 : Matrix.vecHead (Matrix.vecTail y) = 0 := hy_eq y hy
      have hlt' : 0 < Matrix.vecHead (Matrix.vecTail y) := by simpa [M, r] using hlt
      linarith
  have hx_int : (![1, 0] : Fin 2 → ℝ) ∈ intrinsicInterior ℝ (M.halfspacePolyhedron r) := by
    rw [Optimization.mem_intrinsicInterior_halfspacePolyhedron_iff]
    refine ⟨hxP, fun idx hidx ↦ ?_⟩
    rcases (hnt_iff idx).mp hidx with rfl | rfl | rfl <;> simp [M, r]
  refine Optimization.isIntrinsicAnalyticCenter_of_directional_grad_zero hx_int fun y hy ↦ ?_
  let i0 : (Fin 1 ⊕ Fin 2 ⊕ Fin 2) ⊕ Unit ⊕ Unit := Sum.inl (Sum.inr (Sum.inl 0))
  let i1 : (Fin 1 ⊕ Fin 2 ⊕ Fin 2) ⊕ Unit ⊕ Unit := Sum.inl (Sum.inr (Sum.inl 1))
  let i2 : (Fin 1 ⊕ Fin 2 ⊕ Fin 2) ⊕ Unit ⊕ Unit := Sum.inl (Sum.inr (Sum.inr 0))
  have hS : Optimization.nonTightRowsFinset M r = {i0, i1, i2} := by
    ext idx
    rw [Optimization.mem_nonTightRowsFinset_iff, hnt_iff]
    simp [i0, i1, i2]
  have hi0_not : i0 ∉ ({i1, i2} : Finset _) := by simp [i0, i1, i2]
  have hi1_not : i1 ∉ ({i2} : Finset _) := by simp [i1, i2]
  have hy1 : y 1 = 0 := hy_eq y hy
  rw [hS, Finset.sum_insert hi0_not, Finset.sum_insert hi1_not, Finset.sum_singleton]
  change (1 / (r i0 - (M *ᵥ ![1, 0]) i0)) * (M *ᵥ (y - ![1, 0])) i0 +
    ((1 / (r i1 - (M *ᵥ ![1, 0]) i1)) * (M *ᵥ (y - ![1, 0])) i1 +
      (1 / (r i2 - (M *ᵥ ![1, 0]) i2)) * (M *ᵥ (y - ![1, 0])) i2) = 0
  simp only [i0, i1, i2, M, r, optFaceMatrix_mulVec_inl, fullLPMatrix_mulVec_inr_inl,
    fullLPMatrix_mulVec_inr_inr, optFaceRhs_inl, fullLPRhs_inr_inl, fullLPRhs_inr_inr,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, neg_zero, hy1]
  ring

/-- Two-dimensional dual-degeneracy counterexample (`fig:eff_dual_degeneracy`) on $P = [0, 2]^2$
under $\min x_1$: $x^{LP}_1 = (0, 0)$ and $x^{LP}_2 = (2, 0)$ lie on the optimal face,
$x^{F_c} = (1, 0)$ is the intrinsic analytic center of the optimal face, $\mathtt{eff}$ at
$x^{LP}_2$ ranks cut $(A) = ((1, -1), 1)$ above cut $(B) = ((0, -1), -1/2)$, whereas
$\mathtt{eff}$ at $x^{F_c}$, $\mathtt{avgEff}$, and $\mathtt{minEff}$ all rank $(B)$ above $(A)$. -/
theorem dualDegeneracy_counterexample :
    let A0 : Matrix (Fin 1) (Fin 2) ℝ := 0
    let b0 : Fin 1 → ℝ := 0
    let l0 : Fin 2 → ℝ := 0
    let u0 : Fin 2 → ℝ := fun _ ↦ 2
    let P : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2)
    let cObj : Fin 2 → ℝ := ![0, 1]
    let xLP₁ : Fin 2 → ℝ := ![0, 0]
    let xLP₂ : Fin 2 → ℝ := ![2, 0]
    let xF : Fin 2 → ℝ := ![1, 0]
    let S : Finset (Fin 2 → ℝ) := {xLP₁, xLP₂}
    let αB : Fin 2 → ℝ := ![0, -1]
    let βB : ℝ := -1 / 2
    let αA : Fin 2 → ℝ := ![1, -1]
    let βA : ℝ := 1
    P = lpRelaxSet A0 b0 l0 u0 ∧
      xLP₁ ∈ lpOptimalFace A0 b0 cObj l0 u0 ∧
      xLP₂ ∈ lpOptimalFace A0 b0 cObj l0 u0 ∧
      xF ∈ lpOptimalFace A0 b0 cObj l0 u0 ∧
      Optimization.IsIntrinsicAnalyticCenter (optFaceMatrix A0 cObj) (optFaceRhs b0 l0 u0 0) xF ∧
      eff αB βB xLP₂ = 1 / 2 ∧
      eff αA βA xLP₂ = 1 / Real.sqrt 2 ∧
      eff αB βB xLP₂ < eff αA βA xLP₂ ∧
      eff αA βA xF = 0 ∧
      eff αB βB xF = 1 / 2 ∧
      eff αA βA xF < eff αB βB xF ∧
      avgEff αA βA S = 0 ∧
      avgEff αB βB S = 1 / 2 ∧
      avgEff αA βA S < avgEff αB βB S ∧
      ∀ hS : S.Nonempty,
        minEff αA βA S hS = -1 / Real.sqrt 2 ∧
        minEff αB βB S hS = 1 / 2 ∧
        minEff αA βA S hS < minEff αB βB S hS := by
  intro A0 b0 l0 u0 P cObj xLP₁ xLP₂ xF S αB βB αA βA
  have hopt_of : ∀ x ∈ P, x 1 = 0 → x ∈ lpOptimalFace A0 b0 cObj l0 u0 := by
    intro x hxP hx1
    rw [mem_lpOptimalFace_iff, lpRelaxSet_zero_box2D]
    refine ⟨hxP, fun y hy ↦ ?_⟩
    obtain ⟨_, _, hy1, _⟩ := mem_box2D_iff.mp hy
    simp only [cObj, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, zero_add]
    linarith
  have hxLP₁_opt : xLP₁ ∈ lpOptimalFace A0 b0 cObj l0 u0 :=
    hopt_of xLP₁ (mem_box2D_iff.mpr (by simp [xLP₁])) (by simp [xLP₁])
  have hxLP₂_opt : xLP₂ ∈ lpOptimalFace A0 b0 cObj l0 u0 :=
    hopt_of xLP₂ (mem_box2D_iff.mpr (by simp [xLP₂])) (by simp [xLP₂])
  have hxF_opt : xF ∈ lpOptimalFace A0 b0 cObj l0 u0 :=
    hopt_of xF (mem_box2D_iff.mpr (by simp [xF])) (by simp [xF])
  have hnormB : eucNorm αB = 1 := by rw [eucNorm_fin2]; simp [αB]
  have hnormA : eucNorm αA = Real.sqrt 2 := by rw [eucNorm_fin2]; simp [αA]; norm_num
  have heffB₁ : eff αB βB xLP₁ = 1 / 2 := by
    rw [eff_def, hnormB]
    simp only [αB, βB, xLP₁, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have heffB₂ : eff αB βB xLP₂ = 1 / 2 := by
    rw [eff_def, hnormB]
    simp only [αB, βB, xLP₂, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have heffA₁ : eff αA βA xLP₁ = -1 / Real.sqrt 2 := by
    rw [eff_def, hnormA]
    simp only [αA, βA, xLP₁, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have heffA₂ : eff αA βA xLP₂ = 1 / Real.sqrt 2 := by
    rw [eff_def, hnormA]
    simp only [αA, βA, xLP₂, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have heff_lp2_lt : eff αB βB xLP₂ < eff αA βA xLP₂ := by
    rw [heffB₂, heffA₂]
    have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    linarith [sqrt_two_lt_two]
  have heffAF : eff αA βA xF = 0 := by
    rw [eff_def, hnormA]
    simp only [αA, βA, xF, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have heffBF : eff αB βB xF = 1 / 2 := by
    rw [eff_def, hnormB]
    simp only [αB, βB, xF, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have heff_xF_lt : eff αA βA xF < eff αB βB xF := by rw [heffAF, heffBF]; norm_num
  have hne12 : xLP₁ ≠ xLP₂ := by
    intro h; have h0 := congrFun h 0; simp [xLP₁, xLP₂] at h0
  have havgA : avgEff αA βA S = 0 := by
    rw [avgEff_def, Finset.sum_pair hne12, Finset.card_pair hne12, heffA₁, heffA₂]; ring
  have havgB : avgEff αB βB S = 1 / 2 := by
    rw [avgEff_def, Finset.sum_pair hne12, Finset.card_pair hne12, heffB₁, heffB₂]; norm_num
  have havg_lt : avgEff αA βA S < avgEff αB βB S := by rw [havgA, havgB]; norm_num
  refine ⟨lpRelaxSet_zero_box2D.symm, hxLP₁_opt, hxLP₂_opt, hxF_opt,
    isIntrinsicAnalyticCenter_optFace_box2D, heffB₂, heffA₂, heff_lp2_lt, heffAF, heffBF,
    heff_xF_lt, havgA, havgB, havg_lt, fun hS ↦ ?_⟩
  have hminA : minEff αA βA S hS = -1 / Real.sqrt 2 := by
    rw [minEff_def, Finset.inf'_insert (Finset.singleton_nonempty xLP₂), Finset.inf'_singleton,
      heffA₁, heffA₂]
    refine min_eq_left ?_
    have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
    rw [div_le_div_iff₀ hpos hpos]
    nlinarith
  have hminB : minEff αB βB S hS = 1 / 2 := by
    rw [minEff_def, Finset.inf'_insert (Finset.singleton_nonempty xLP₂), Finset.inf'_singleton,
      heffB₁, heffB₂, min_self]
  have hmin_lt : minEff αA βA S hS < minEff αB βB S hS := by
    rw [hminA, hminB]
    have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    nlinarith
  exact ⟨hminA, hminB, hmin_lt⟩

end CounterexampleDualDegeneracy

/-! ### Counterexample 3: Expected improvement non-consistency (`fig:expimprov-nonconsist`) -/

section CounterexampleExpImprov

/-- Two-dimensional counterexample (`fig:expimprov-nonconsist`) on $P = [0, 2]^2$ under $\min x_1$
at $x^{LP} = (0, 0)$: both orthogonal projections onto $(B) = ((0, -1), -1)$ and
$(A) = ((-1, -1), -1)$ belong to $P$ and $(B)$ dominates $(A)$, yet
$\mathtt{expImprov}(B) = -1 < -1/2 = \mathtt{expImprov}(A)$. -/
theorem expImprov_nonconsistent_counterexample :
    let P : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 2)
    let cObj : Fin 2 → ℝ := ![0, 1]
    let xLP : Fin 2 → ℝ := ![0, 0]
    let αB : Fin 2 → ℝ := ![0, -1]
    let βB : ℝ := -1
    let αA : Fin 2 → ℝ := ![-1, -1]
    let βA : ℝ := -1
    orthProj αB βB xLP = ![0, 1] ∧
      orthProj αA βA xLP = ![1 / 2, 1 / 2] ∧
      orthProj αB βB xLP ∈ P ∧
      orthProj αA βA xLP ∈ P ∧
      (∀ z ∈ P, βA < αA ⬝ᵥ z → βB < αB ⬝ᵥ z) ∧
      (∃ z ∈ P, βB < αB ⬝ᵥ z ∧ αA ⬝ᵥ z ≤ βA) ∧
      expImprov αB βB cObj xLP = -1 ∧
      expImprov αA βA cObj xLP = -1 / 2 ∧
      expImprov αB βB cObj xLP < expImprov αA βA cObj xLP := by
  intro P cObj xLP αB βB αA βA
  have hprojB : orthProj αB βB xLP = ![0, 1] := by
    ext i; fin_cases i <;> simp [orthProj_def, αB, βB, xLP]
  have hprojA : orthProj αA βA xLP = ![1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [orthProj_def, αA, βA, xLP] <;> norm_num
  have hprojB_mem : orthProj αB βB xLP ∈ P := by rw [hprojB, mem_box2D_iff]; simp
  have hprojA_mem : orthProj αA βA xLP ∈ P := by rw [hprojA, mem_box2D_iff]; simp; norm_num
  have hdom_all : ∀ z ∈ P, βA < αA ⬝ᵥ z → βB < αB ⬝ᵥ z := by
    intro z hz hA
    obtain ⟨hz0, _, _, _⟩ := mem_box2D_iff.mp hz
    simp only [αA, αB, βA, βB, dotProduct_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_mul, one_mul, zero_mul, zero_add] at hA ⊢
    linarith
  have hdom_ex : ∃ z ∈ P, βB < αB ⬝ᵥ z ∧ αA ⬝ᵥ z ≤ βA := by
    refine ⟨![1, 0], mem_box2D_iff.mpr (by simp), ?_, ?_⟩ <;> simp [αA, αB, βA, βB]
  have hαB_ne : αB ≠ 0 := by intro h; have h1 := congrFun h 1; simp [αB] at h1
  have hαA_ne : αA ≠ 0 := by intro h; have h0 := congrFun h 0; simp [αA] at h0
  have hc_ne : cObj ≠ 0 := by intro h; have h1 := congrFun h 1; simp [cObj] at h1
  have hexpB : expImprov αB βB cObj xLP = -1 := by
    rw [expImprov_eq_dotProduct_orthProj hαB_ne hc_ne xLP, hprojB]; simp [cObj, xLP]
  have hexpA : expImprov αA βA cObj xLP = -1 / 2 := by
    rw [expImprov_eq_dotProduct_orthProj hαA_ne hc_ne xLP, hprojA]; simp [cObj, xLP]; norm_num
  have hexp_lt : expImprov αB βB cObj xLP < expImprov αA βA cObj xLP := by
    rw [hexpB, hexpA]; norm_num
  exact ⟨hprojB, hprojA, hprojB_mem, hprojA_mem, hdom_all, hdom_ex, hexpB, hexpA, hexp_lt⟩

end CounterexampleExpImprov

/-! ### Counterexample 4: Literal cut-dominance prose disproof -/

section LiteralCutDominanceWording

/-- Disproof of the literal prose wording for cut dominance: no pair of cuts $(\alpha_A, \beta_A)$
and $(\alpha_B, \beta_B)$ on any set $P$ can simultaneously have every $z \in P$ cut off by $(A)$
also cut off by $(B)$ and some $z \in P$ cut off by $(A)$ not cut off by $(B)$. -/
theorem not_literal_cutDominance_wording {n : Type*} [Fintype n] (P : Set (n → ℝ))
    (αA αB : n → ℝ) (βA βB : ℝ) :
    ¬ ((∀ z ∈ P, βA < αA ⬝ᵥ z → βB < αB ⬝ᵥ z) ∧
      (∃ z ∈ P, βA < αA ⬝ᵥ z ∧ αB ⬝ᵥ z ≤ βB)) := by
  rintro ⟨hall, z, hzP, hA, hB⟩
  exact not_lt_of_ge hB (hall z hzP hA)

end LiteralCutDominanceWording

/-! ### Static root-node features and multi-output regression selection -/

section RootFeaturesAndRegression

private lemma nat_div_le_one {k m : ℕ} (h : k ≤ m) :
    (k : ℝ) / (m : ℝ) ≤ 1 := by
  by_cases h0 : (m : ℝ) = 0
  · simp [h0]
  · have hpos : 0 < (m : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
    rw [div_le_one hpos]
    exact_mod_cast h

/-- Dual degeneracy feature: fraction of non-basic variables with zero reduced cost. -/
noncomputable def dualDegeneracy {n : Type*} (nonBasic : Finset n)
    (reducedCost : n → ℝ) : ℝ := by
  classical
  exact ((nonBasic.filter fun j ↦ reducedCost j = 0).card : ℝ) / (nonBasic.card : ℝ)

/-- `0 ≤ dualDegeneracy nonBasic reducedCost`. -/
lemma dualDegeneracy_nonneg {n : Type*} (nonBasic : Finset n) (reducedCost : n → ℝ) :
    0 ≤ dualDegeneracy nonBasic reducedCost := by
  classical exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `dualDegeneracy nonBasic reducedCost ≤ 1`. -/
theorem dualDegeneracy_le_one {n : Type*} (nonBasic : Finset n) (reducedCost : n → ℝ) :
    dualDegeneracy nonBasic reducedCost ≤ 1 := by
  classical exact nat_div_le_one (Finset.card_filter_le nonBasic _)

/-- Primal degeneracy feature: fraction of basic variables at their lower or upper bound. -/
noncomputable def primalDegeneracy {n : Type*} (basic : Finset n)
    (x l u : n → ℝ) : ℝ := by
  classical
  exact ((basic.filter fun j ↦ x j = l j ∨ x j = u j).card : ℝ) / (basic.card : ℝ)

/-- `0 ≤ primalDegeneracy basic x l u`. -/
lemma primalDegeneracy_nonneg {n : Type*} (basic : Finset n) (x l u : n → ℝ) :
    0 ≤ primalDegeneracy basic x l u := by
  classical exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `primalDegeneracy basic x l u ≤ 1`. -/
theorem primalDegeneracy_le_one {n : Type*} (basic : Finset n) (x l u : n → ℝ) :
    primalDegeneracy basic x l u ≤ 1 := by
  classical exact nat_div_le_one (Finset.card_filter_le basic _)

/-- Solution fractionality feature: fraction of integer-constrained variables taking fractional
values in the LP relaxation solution `x`. -/
noncomputable def solutionFractionality {n : Type*} (intVars : Finset n)
    (x : n → ℝ) : ℝ := by
  classical
  exact ((intVars.filter fun j ↦ ¬ ∃ z : ℤ, (z : ℝ) = x j).card : ℝ) /
    (intVars.card : ℝ)

/-- `0 ≤ solutionFractionality intVars x`. -/
lemma solutionFractionality_nonneg {n : Type*} (intVars : Finset n) (x : n → ℝ) :
    0 ≤ solutionFractionality intVars x := by
  classical exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `solutionFractionality intVars x ≤ 1`. -/
theorem solutionFractionality_le_one {n : Type*} (intVars : Finset n) (x : n → ℝ) :
    solutionFractionality intVars x ≤ 1 := by
  classical exact nat_div_le_one (Finset.card_filter_le intVars _)

/-- Thinness feature: fraction of equality constraints among all `m` constraints. -/
noncomputable def thinness {m : Type*} [Fintype m] (eqRows : Finset m) : ℝ :=
  (eqRows.card : ℝ) / (Fintype.card m : ℝ)

/-- Definitional equality for `thinness`. -/
lemma thinness_def {m : Type*} [Fintype m] (eqRows : Finset m) :
    thinness eqRows = (eqRows.card : ℝ) / (Fintype.card m : ℝ) :=
  rfl

/-- `0 ≤ thinness eqRows`. -/
lemma thinness_nonneg {m : Type*} [Fintype m] (eqRows : Finset m) :
    0 ≤ thinness eqRows :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `thinness eqRows ≤ 1`. -/
theorem thinness_le_one {m : Type*} [Fintype m] (eqRows : Finset m) :
    thinness eqRows ≤ 1 :=
  nat_div_le_one (Finset.card_le_univ eqRows)

/-- Constraint matrix density feature: fraction of non-zero entries in `A : Matrix m n ℝ`. -/
noncomputable def constraintDensity {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : m × n ↦ A p.1 p.2 ≠ 0).card : ℝ) /
    ((Fintype.card m * Fintype.card n : ℕ) : ℝ)

/-- `0 ≤ constraintDensity A`. -/
lemma constraintDensity_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ constraintDensity A := by
  classical exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `constraintDensity A ≤ 1`. -/
theorem constraintDensity_le_one {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    constraintDensity A ≤ 1 := by
  classical
  refine nat_div_le_one ?_
  calc (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 ≠ 0).card
      ≤ (Finset.univ : Finset (m × n)).card := Finset.card_filter_le _ _
    _ = Fintype.card (m × n) := Finset.card_univ
    _ = Fintype.card m * Fintype.card n := Fintype.card_prod m n

/-- Virtual best number of branch-and-bound nodes across all candidate cut-selection measures. -/
def virtualBestNodes {ι : Type*} [Fintype ι] [Nonempty ι] (nodes : ι → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty nodes

/-- Definitional equality for `virtualBestNodes`. -/
lemma virtualBestNodes_def {ι : Type*} [Fintype ι] [Nonempty ι] (nodes : ι → ℕ) :
    virtualBestNodes nodes = Finset.univ.inf' Finset.univ_nonempty nodes :=
  rfl

/-- Multi-output regression target: virtual best node count divided by the node count achieved by
measure `i`. -/
noncomputable def relativeNodePerformance {ι : Type*} [Fintype ι] [Nonempty ι]
    (nodes : ι → ℕ) (i : ι) : ℝ :=
  (virtualBestNodes nodes : ℝ) / (nodes i : ℝ)

/-- Definitional equality for `relativeNodePerformance`. -/
lemma relativeNodePerformance_def {ι : Type*} [Fintype ι] [Nonempty ι] (nodes : ι → ℕ) (i : ι) :
    relativeNodePerformance nodes i = (virtualBestNodes nodes : ℝ) / (nodes i : ℝ) :=
  rfl

/-- `0 ≤ relativeNodePerformance nodes i`. -/
lemma relativeNodePerformance_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (nodes : ι → ℕ) (i : ι) :
    0 ≤ relativeNodePerformance nodes i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `relativeNodePerformance nodes i ≤ 1` for every measure `i`. -/
theorem relativeNodePerformance_le_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (nodes : ι → ℕ) (i : ι) :
    relativeNodePerformance nodes i ≤ 1 :=
  nat_div_le_one (Finset.inf'_le nodes (Finset.mem_univ i))

/-- Measure selection policy choosing a distance measure maximizing predicted relative performance
`pred : ι → ℝ`. -/
noncomputable def selectBestMeasure {ι : Type*} [Fintype ι] [Nonempty ι] (pred : ι → ℝ) : ι :=
  Classical.choose (Finset.exists_max_image Finset.univ pred Finset.univ_nonempty)

/-- Definitional equality for `selectBestMeasure`. -/
lemma selectBestMeasure_def {ι : Type*} [Fintype ι] [Nonempty ι] (pred : ι → ℝ) :
    selectBestMeasure pred =
      Classical.choose (Finset.exists_max_image Finset.univ pred Finset.univ_nonempty) :=
  rfl

/-- `selectBestMeasure pred` achieves predicted relative performance at least `pred j` for every
candidate measure `j`. -/
theorem le_pred_selectBestMeasure {ι : Type*} [Fintype ι] [Nonempty ι] (pred : ι → ℝ) (j : ι) :
    pred j ≤ pred (selectBestMeasure pred) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ pred Finset.univ_nonempty)).2 j (Finset.mem_univ j)

/-- First principal component projection of the five static root-node features:
$0.947\,\mathrm{dual\_deg} - 0.205\,\mathrm{primal\_deg} + 0.22\,\mathrm{frac}
- 0.089\,\mathrm{thin} - 0.063\,\mathrm{density}$. -/
noncomputable def pcaComponent1 (dualDeg primalDeg frac thin density : ℝ) : ℝ :=
  0.947 * dualDeg - 0.205 * primalDeg + 0.22 * frac - 0.089 * thin - 0.063 * density

/-- Definitional equality for `pcaComponent1`. -/
lemma pcaComponent1_def (dualDeg primalDeg frac thin density : ℝ) :
    pcaComponent1 dualDeg primalDeg frac thin density =
      0.947 * dualDeg - 0.205 * primalDeg + 0.22 * frac - 0.089 * thin - 0.063 * density :=
  rfl

/-- Second principal component projection of the five static root-node features:
$-0.27\,\mathrm{dual\_deg} - 0.733\,\mathrm{primal\_deg} + 0.467\,\mathrm{frac}
- 0.256\,\mathrm{thin} + 0.326\,\mathrm{density}$. -/
noncomputable def pcaComponent2 (dualDeg primalDeg frac thin density : ℝ) : ℝ :=
  -0.27 * dualDeg - 0.733 * primalDeg + 0.467 * frac - 0.256 * thin + 0.326 * density

/-- Definitional equality for `pcaComponent2`. -/
lemma pcaComponent2_def (dualDeg primalDeg frac thin density : ℝ) :
    pcaComponent2 dualDeg primalDeg frac thin density =
      -0.27 * dualDeg - 0.733 * primalDeg + 0.467 * frac - 0.256 * thin + 0.326 * density :=
  rfl

end RootFeaturesAndRegression

/-! ### Cubic-kernel SVR measure selection and shifted geometric mean -/

section SVRSelectionAndShiftedGeometricMean

/-- Cubic polynomial kernel $K(x, y) = (\gamma \langle x, y \rangle + c_0)^3$ used in
support vector regression. -/
def cubicKernel {n : Type*} [Fintype n] (γ coef0 : ℝ) (x y : n → ℝ) : ℝ :=
  (γ * (x ⬝ᵥ y) + coef0) ^ 3

/-- Definitional equality for `cubicKernel`. -/
lemma cubicKernel_def {n : Type*} [Fintype n] (γ coef0 : ℝ) (x y : n → ℝ) :
    cubicKernel γ coef0 x y = (γ * (x ⬝ᵥ y) + coef0) ^ 3 :=
  rfl

/-- Symmetry of the cubic polynomial kernel: $K(x, y) = K(y, x)$. -/
theorem cubicKernel_symm {n : Type*} [Fintype n] (γ coef0 : ℝ) (x y : n → ℝ) :
    cubicKernel γ coef0 x y = cubicKernel γ coef0 y x := by
  simp only [cubicKernel_def, dotProduct_comm]

/-- Nonnegativity of `cubicKernel γ coef0 x y` when $\gamma \langle x, y \rangle + c_0 \ge 0$. -/
theorem cubicKernel_nonneg_of_nonneg {n : Type*} [Fintype n] {γ coef0 : ℝ} {x y : n → ℝ}
    (h : 0 ≤ γ * (x ⬝ᵥ y) + coef0) :
    0 ≤ cubicKernel γ coef0 x y := by
  rw [cubicKernel_def]
  exact pow_nonneg h 3

/-- Predicted relative performance of cut-selection measure `i` at root feature vector `feat`
under support vector regression with a cubic polynomial kernel. -/
def svrMeasureScore {n mι ι : Type*} [Fintype n] [Fintype mι]
    (γ coef0 : ℝ) (trainX : mι → (n → ℝ)) (dualCoeff : ι → mι → ℝ) (bias : ι → ℝ)
    (i : ι) (feat : n → ℝ) : ℝ :=
  Optimization.svrKernelPredictor (cubicKernel γ coef0) trainX (dualCoeff i) (bias i) feat

/-- Definitional equality for `svrMeasureScore`. -/
lemma svrMeasureScore_def {n mι ι : Type*} [Fintype n] [Fintype mι]
    (γ coef0 : ℝ) (trainX : mι → (n → ℝ)) (dualCoeff : ι → mι → ℝ) (bias : ι → ℝ)
    (i : ι) (feat : n → ℝ) :
    svrMeasureScore γ coef0 trainX dualCoeff bias i feat =
      Optimization.svrKernelPredictor
        (cubicKernel γ coef0) trainX (dualCoeff i) (bias i) feat :=
  rfl

/-- Explicit dual kernel expansion for `svrMeasureScore`:
$\hat{y}_i(x) = \sum_{k} \alpha_{i,k} (\gamma \langle x_k, x \rangle + c_0)^3 + b_i$. -/
theorem svrMeasureScore_eq_sum {n mι ι : Type*} [Fintype n] [Fintype mι]
    (γ coef0 : ℝ) (trainX : mι → (n → ℝ)) (dualCoeff : ι → mι → ℝ) (bias : ι → ℝ)
    (i : ι) (feat : n → ℝ) :
    svrMeasureScore γ coef0 trainX dualCoeff bias i feat =
      (∑ k : mι, dualCoeff i k * (γ * (trainX k ⬝ᵥ feat) + coef0) ^ 3) + bias i := by
  rw [svrMeasureScore_def, Optimization.svrKernelPredictor_def]
  simp only [cubicKernel_def]

/-- Cut-selection measure maximizing the cubic-kernel SVR predicted relative performance at
root feature vector `feat`. -/
noncomputable def selectBestSVRMeasure {n mι ι : Type*} [Fintype n] [Fintype mι] [Fintype ι]
    [Nonempty ι] (γ coef0 : ℝ) (trainX : mι → (n → ℝ)) (dualCoeff : ι → mι → ℝ)
    (bias : ι → ℝ) (feat : n → ℝ) : ι :=
  selectBestMeasure fun i ↦ svrMeasureScore γ coef0 trainX dualCoeff bias i feat

/-- Definitional equality for `selectBestSVRMeasure`. -/
lemma selectBestSVRMeasure_def {n mι ι : Type*} [Fintype n] [Fintype mι] [Fintype ι]
    [Nonempty ι] (γ coef0 : ℝ) (trainX : mι → (n → ℝ)) (dualCoeff : ι → mι → ℝ)
    (bias : ι → ℝ) (feat : n → ℝ) :
    selectBestSVRMeasure γ coef0 trainX dualCoeff bias feat =
      selectBestMeasure fun i ↦ svrMeasureScore γ coef0 trainX dualCoeff bias i feat :=
  rfl

/-- `selectBestSVRMeasure` attains predicted SVR score at least `svrMeasureScore ... j feat`
for every candidate cut-selection measure `j`. -/
theorem le_svrMeasureScore_selectBestSVRMeasure {n mι ι : Type*} [Fintype n] [Fintype mι]
    [Fintype ι] [Nonempty ι] (γ coef0 : ℝ) (trainX : mι → (n → ℝ))
    (dualCoeff : ι → mι → ℝ) (bias : ι → ℝ) (feat : n → ℝ) (j : ι) :
    svrMeasureScore γ coef0 trainX dualCoeff bias j feat ≤
      svrMeasureScore γ coef0 trainX dualCoeff bias
        (selectBestSVRMeasure γ coef0 trainX dualCoeff bias feat) feat :=
  le_pred_selectBestMeasure
    (fun i ↦ svrMeasureScore γ coef0 trainX dualCoeff bias i feat) j

/-- Shifted geometric mean $\exp\!\left(\frac{1}{|\kappa|} \sum_{k \in \kappa}
\ln(v_k + s)\right) - s$ with shift parameter $s$. -/
noncomputable def shiftedGeometricMean {κ : Type*} [Fintype κ] (s : ℝ)
    (vals : κ → ℝ) : ℝ :=
  Real.exp (((Finset.univ : Finset κ).card : ℝ)⁻¹ * ∑ k : κ, Real.log (vals k + s)) - s

/-- Definitional equality for `shiftedGeometricMean`. -/
lemma shiftedGeometricMean_def {κ : Type*} [Fintype κ] (s : ℝ)
    (vals : κ → ℝ) :
    shiftedGeometricMean s vals =
      Real.exp (((Finset.univ : Finset κ).card : ℝ)⁻¹ *
        ∑ k : κ, Real.log (vals k + s)) - s :=
  rfl

/-- On a constant family `fun _ ↦ c` with $c + s > 0$, `shiftedGeometricMean s` equals $c$. -/
theorem shiftedGeometricMean_const {κ : Type*} [Fintype κ] [Nonempty κ] {s c : ℝ}
    (hpos : 0 < c + s) :
    shiftedGeometricMean s (fun _ : κ ↦ c) = c := by
  rw [shiftedGeometricMean_def, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.univ : Finset κ).card : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr Finset.univ_nonempty.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul, Real.exp_log hpos, add_sub_cancel_right]

/-- For $s > 0$ and $v_k \ge 0$ for all $k$, `shiftedGeometricMean s vals` is nonnegative. -/
theorem shiftedGeometricMean_nonneg {κ : Type*} [Fintype κ] [Nonempty κ] {s : ℝ}
    (hs : 0 < s) {vals : κ → ℝ} (hvals : ∀ k : κ, 0 ≤ vals k) :
    0 ≤ shiftedGeometricMean s vals := by
  rw [shiftedGeometricMean_def, sub_nonneg]
  have hsum : ((Finset.univ : Finset κ).card : ℝ) * Real.log s ≤
      ∑ k : κ, Real.log (vals k + s) := by
    calc ((Finset.univ : Finset κ).card : ℝ) * Real.log s
        = ∑ _k : κ, Real.log s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k : κ, Real.log (vals k + s) :=
          Finset.sum_le_sum fun k _ ↦ Real.log_le_log hs (by linarith [hvals k])
  have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset κ).card : ℝ) :=
    Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
  have havg : Real.log s ≤
      ((Finset.univ : Finset κ).card : ℝ)⁻¹ * ∑ k : κ, Real.log (vals k + s) := by
    calc Real.log s
        = ((Finset.univ : Finset κ).card : ℝ)⁻¹ *
            (((Finset.univ : Finset κ).card : ℝ) * Real.log s) := by
          rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
      _ ≤ ((Finset.univ : Finset κ).card : ℝ)⁻¹ * ∑ k : κ, Real.log (vals k + s) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
  calc s = Real.exp (Real.log s) := (Real.exp_log hs).symm
    _ ≤ Real.exp (((Finset.univ : Finset κ).card : ℝ)⁻¹ * ∑ k : κ, Real.log (vals k + s)) :=
        Real.exp_le_exp.mpr havg

/-- Monotonicity of `shiftedGeometricMean s`: if $u_k + s > 0$ and $u_k \le v_k$ for all $k$,
then `shiftedGeometricMean s u ≤ shiftedGeometricMean s v`. -/
theorem shiftedGeometricMean_mono {κ : Type*} [Fintype κ] {s : ℝ}
    {u v : κ → ℝ} (hs_pos : ∀ k : κ, 0 < u k + s) (huv : ∀ k : κ, u k ≤ v k) :
    shiftedGeometricMean s u ≤ shiftedGeometricMean s v := by
  rw [shiftedGeometricMean_def, shiftedGeometricMean_def]
  refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) s
  have hcard_nonneg : (0 : ℝ) ≤ ((Finset.univ : Finset κ).card : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hcard_nonneg
  exact Real.log_le_log (hs_pos k) (by linarith [huv k])

end SVRSelectionAndShiftedGeometricMean

end Papers.arxiv_2212_07231
