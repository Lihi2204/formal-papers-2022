module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence and uniqueness of
solutions to Bogomol'nyi equations on graphs", arXiv:2202.05039v2,
https://arxiv.org/abs/2202.05039v2.
Original paper copyright (c) 2022 Yuanyang Hu (with template notice Korean Mathematical Society),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author or copyright holders is implied.
See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus
public import PaperLib.Combinatorics.WeightedGraph.Laplacian
public import PaperLib.Combinatorics.WeightedGraph.Metric

/-!
# Function Spaces, Differential Operators, and Bogomol'nyi Equations on Finite Graphs

Foundational definitions, discrete function spaces, differential operators, Green's identities,
and PDE predicates for Yuanyang Hu, *Existence and uniqueness of solutions to Bogomol'nyi
equations on graphs* (`arXiv:2202.05039`). Given a finite simple graph $G = (V, E)$ with compatible
edge weight $w : V \to V \to \mathbb{R}$ and vertex measure $\mu : V \to \mathbb{R}$, we develop
vertex integration, discrete Dirac masses, $\Delta u$, $\Gamma(u, v)$, $|\nabla u|$, the spaces
$L^p(V)$, $L^2(V)$, and $W^{1,2}(V) = H^1(V)$, and the original and reduced Bogomol'nyi equations.

## Main declarations

- **Compatible edge weights**: `Papers.arxiv_2202_05039.IsEdgeWeight`,
  `Papers.arxiv_2202_05039.IsEdgeWeight.isPosEdgeWeight`,
  `Papers.arxiv_2202_05039.IsEdgeWeight.isGraphWeight`,
  `Papers.arxiv_2202_05039.IsEdgeWeight.supportGraph_eq`,
  `Papers.arxiv_2202_05039.isEdgeWeight_simpleGraphWeight`.
- **Vertex measure, volume, integral, and Dirac mass**: `Papers.arxiv_2202_05039.measureVol`,
  `Papers.arxiv_2202_05039.measureIntegral`,
  `Papers.arxiv_2202_05039.measureIntegral_mul_le_sqrt_mul_sqrt`,
  `Papers.arxiv_2202_05039.diracDelta`, `Papers.arxiv_2202_05039.measureIntegral_diracDelta`,
  `Papers.arxiv_2202_05039.measureIntegral_mul_diracDelta`,
  `Papers.arxiv_2202_05039.measureIntegral_diracDelta_mul`.
- **$\mu$-weighted Laplacian, gradient form, and Green's identities**:
  `Papers.arxiv_2202_05039.measureLaplacian`, `Papers.arxiv_2202_05039.gradForm`,
  `Papers.arxiv_2202_05039.gradLength`,
  `Papers.arxiv_2202_05039.measureLaplacian_nonpos_of_forall_le`,
  `Papers.arxiv_2202_05039.abs_gradForm_le_gradLength_mul`,
  `Papers.arxiv_2202_05039.abs_measureIntegral_gradForm_le`,
  `Papers.arxiv_2202_05039.measureIntegral_gradForm_eq_edgeInner`,
  `Papers.arxiv_2202_05039.measureIntegral_mul_measureLaplacian_eq_neg_gradForm`,
  `Papers.arxiv_2202_05039.measureIntegral_measureLaplacian_eq_zero`,
  `Papers.arxiv_2202_05039.measureIntegral_gradLength_sq_eq_zero_iff_exists_const`,
  `Papers.arxiv_2202_05039.gradLength_eq_zero_iff_exists_const`,
  `Papers.arxiv_2202_05039.measureLaplacian_eq_zero_iff_exists_const`.
- **$L^p(V)$, $L^2(V)$, and Sobolev space $W^{1,2}(V)$**: `Papers.arxiv_2202_05039.measureLpNorm`,
  `Papers.arxiv_2202_05039.MeasureL2`, `Papers.arxiv_2202_05039.measureL2LinearEquivFun`,
  `Papers.arxiv_2202_05039.measureL2EvalCLM`, `Papers.arxiv_2202_05039.measureL2EquivWeightedL2`,
  `Papers.arxiv_2202_05039.SobolevW12`, `Papers.arxiv_2202_05039.sobolevW12LinearEquivFun`,
  `Papers.arxiv_2202_05039.sobolevW12EvalCLM`, `Papers.arxiv_2202_05039.sobolevToL2`,
  `Papers.arxiv_2202_05039.norm_sobolevToL2_le`.
- **Bogomol'nyi vortex equations and concrete witnesses**: `Papers.arxiv_2202_05039.vortexSource`,
  `Papers.arxiv_2202_05039.measureIntegral_vortexSource`,
  `Papers.arxiv_2202_05039.IsBogomolnyiSol`, `Papers.arxiv_2202_05039.IsReducedBogomolnyiSol`,
  `Papers.arxiv_2202_05039.isBogomolnyiSol_iff_isReducedBogomolnyiSol`,
  `Papers.arxiv_2202_05039.measureLaplacian_completeGraph_fin3_indicator`,
  `Papers.arxiv_2202_05039.gradForm_completeGraph_fin3_indicator`,
  `Papers.arxiv_2202_05039.not_isBogomolnyiSol_completeGraph_fin3_zero`.

## Source correspondence

Corresponds to Sections 1–3 of `BKMStouairxiv.tex`:
- Eq. (1): `Papers.arxiv_2202_05039.diracDelta`, `Papers.arxiv_2202_05039.vortexSource`,
  `Papers.arxiv_2202_05039.IsBogomolnyiSol`.
- Eqs. (3)–(5): `Papers.arxiv_2202_05039.measureLaplacian`, `Papers.arxiv_2202_05039.gradForm`,
  `Papers.arxiv_2202_05039.gradLength`.
- Eq. (6): `Papers.arxiv_2202_05039.measureIntegral_mul_measureLaplacian_eq_neg_gradForm`,
  `Papers.arxiv_2202_05039.measureIntegral_measureLaplacian_eq_zero`,
  `Papers.arxiv_2202_05039.measureLaplacian_eq_zero_iff_exists_const`.
- Reduced equation: `Papers.arxiv_2202_05039.IsReducedBogomolnyiSol`,
  `Papers.arxiv_2202_05039.isBogomolnyiSol_iff_isReducedBogomolnyiSol`.
-/

@[expose] public section
open scoped InnerProductSpace
namespace Papers.arxiv_2202_05039
open SimpleGraph

/-! ### Edge Weights Compatible with a Simple Graph -/

section EdgeWeights
variable {V : Type*}

/-- An edge weight $w : V \to V \to \mathbb{R}$ is compatible with a simple graph $G$ if it is
nonnegative, symmetric, and strictly positive precisely on the edges of $G$. -/
def IsEdgeWeight (G : SimpleGraph V) (w : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ w x y) ∧ (∀ x y, w x y = w y x) ∧ ∀ x y, 0 < w x y ↔ G.Adj x y
lemma isEdgeWeight_def (G : SimpleGraph V) (w : V → V → ℝ) :
    IsEdgeWeight G w =
      ((∀ x y, 0 ≤ w x y) ∧ (∀ x y, w x y = w y x) ∧ ∀ x y, 0 < w x y ↔ G.Adj x y) := rfl
@[simp, grind =] lemma isEdgeWeight_iff (G : SimpleGraph V) (w : V → V → ℝ) :
    IsEdgeWeight G w ↔
      (∀ x y, 0 ≤ w x y) ∧ (∀ x y, w x y = w y x) ∧ ∀ x y, 0 < w x y ↔ G.Adj x y := Iff.rfl
lemma IsEdgeWeight.nonneg {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) (x y : V) :
    0 ≤ w x y := hw.1 x y
lemma IsEdgeWeight.symm {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) (x y : V) :
    w x y = w y x := hw.2.1 x y
lemma IsEdgeWeight.pos_iff {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) (x y : V) :
    0 < w x y ↔ G.Adj x y := hw.2.2 x y
lemma IsEdgeWeight.pos_of_adj {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {x y : V} (h : G.Adj x y) : 0 < w x y := (hw.pos_iff x y).mpr h
lemma IsEdgeWeight.eq_zero_of_not_adj {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {x y : V} (h : ¬ G.Adj x y) : w x y = 0 :=
  le_antisymm (not_lt.mp (mt (hw.pos_iff x y).mp h)) (hw.nonneg x y)
lemma IsEdgeWeight.diag {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) (x : V) :
    w x x = 0 := hw.eq_zero_of_not_adj (G.loopless.irrefl x)

/-- Every compatible edge weight on $G$ is a positive symmetric edge weight in the sense of
`SimpleGraph.IsPosEdgeWeight`. -/
theorem IsEdgeWeight.isPosEdgeWeight {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) :
    G.IsPosEdgeWeight w := (isPosEdgeWeight_iff G w).mpr ⟨fun _ _ h ↦ hw.pos_of_adj h, hw.symm⟩

/-- On a finite vertex type, every compatible edge weight is a locally summable graph weight in the
sense of `WeightedGraph.IsGraphWeight`. -/
theorem IsEdgeWeight.isGraphWeight [Finite V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) : WeightedGraph.IsGraphWeight w :=
  (WeightedGraph.isGraphWeight_finite_iff w).mpr ⟨hw.nonneg, hw.symm, hw.diag⟩

/-- On a finite vertex type, the support graph of a compatible edge weight on $G$ equals $G$. -/
theorem IsEdgeWeight.supportGraph_eq [Finite V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) : WeightedGraph.supportGraph w hw.isGraphWeight = G := by
  ext x y; rw [WeightedGraph.supportGraph_adj, hw.pos_iff]

/-- The canonical $\{0, 1\}$-valued adjacency weight of any simple graph $G$ satisfies
`IsEdgeWeight G`. -/
theorem isEdgeWeight_simpleGraphWeight (G : SimpleGraph V) :
    IsEdgeWeight G (WeightedGraph.simpleGraphWeight G) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · by_cases h : G.Adj x y
    · rw [WeightedGraph.simpleGraphWeight_of_adj h]; norm_num
    · rw [WeightedGraph.simpleGraphWeight_of_not_adj h]
  · by_cases h : G.Adj x y
    · rw [WeightedGraph.simpleGraphWeight_of_adj h, WeightedGraph.simpleGraphWeight_of_adj h.symm]
    · rw [WeightedGraph.simpleGraphWeight_of_not_adj h,
        WeightedGraph.simpleGraphWeight_of_not_adj fun hyx ↦ h hyx.symm]
  · by_cases h : G.Adj x y <;> simp [h]
end EdgeWeights

/-! ### Vertex Measure, Volume, Integral, and Dirac Mass -/

section MeasureAndDirac

variable {V : Type*}

/-- The discrete Dirac mass $\delta_z(x)$ normalized with respect to a vertex measure $\mu$, taking
value $1 / \mu(z)$ at $x = z$ and $0$ otherwise. -/
noncomputable def diracDelta (μ : V → ℝ) (z x : V) : ℝ := by
  classical exact if x = z then 1 / μ z else 0
lemma diracDelta_def (μ : V → ℝ) (z x : V) :
    diracDelta μ z x = by classical exact if x = z then 1 / μ z else 0 := rfl
@[simp, grind =] lemma diracDelta_self (μ : V → ℝ) (z : V) : diracDelta μ z z = 1 / μ z := by
  classical simp [diracDelta_def]
lemma diracDelta_of_ne (μ : V → ℝ) {z x : V} (h : x ≠ z) : diracDelta μ z x = 0 := by
  classical simp [diracDelta_def, h]
lemma diracDelta_nonneg {μ : V → ℝ} {z : V} (hμ : 0 ≤ μ z) (x : V) : 0 ≤ diracDelta μ z x := by
  by_cases h : x = z
  · subst h; rw [diracDelta_self]; exact one_div_nonneg.mpr hμ
  · rw [diracDelta_of_ne μ h]

section FintypeMeasure
variable [Fintype V]

/-- The total $\mu$-volume $\mathrm{Vol}(V) = \sum_{x \in V} \mu(x)$ of a finite vertex set $V$. -/
def measureVol (μ : V → ℝ) : ℝ := ∑ x : V, μ x
lemma measureVol_def (μ : V → ℝ) : measureVol μ = ∑ x : V, μ x := rfl
lemma measureVol_pos [Nonempty V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) : 0 < measureVol μ :=
  Finset.sum_pos (fun x _ ↦ hμ x) Finset.univ_nonempty
lemma measureVol_nonneg {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) : 0 ≤ measureVol μ :=
  Finset.sum_nonneg fun x _ ↦ hμ x
@[simp, grind =] lemma measureVol_const_one :
    measureVol (fun _ : V ↦ (1 : ℝ)) = Fintype.card V := by simp [measureVol_def]

/-- The discrete integral $\int_V u \, d\mu = \sum_{x \in V} \mu(x) u(x)$ on a finite vertex
set. -/
def measureIntegral (μ : V → ℝ) (u : V → ℝ) : ℝ := ∑ x : V, μ x * u x
lemma measureIntegral_def (μ : V → ℝ) (u : V → ℝ) :
    measureIntegral μ u = ∑ x : V, μ x * u x := rfl
@[simp, grind =] lemma measureIntegral_zero (μ : V → ℝ) : measureIntegral μ 0 = 0 := by
  simp [measureIntegral_def]
@[simp] lemma measureIntegral_const (μ : V → ℝ) (c : ℝ) :
    measureIntegral μ (fun _ ↦ c) = c * measureVol μ := by
  simp only [measureIntegral_def, measureVol_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
@[simp, grind =] lemma measureIntegral_one (μ : V → ℝ) : measureIntegral μ 1 = measureVol μ := by
  simp [measureIntegral_def, measureVol_def]
lemma measureIntegral_add (μ u v : V → ℝ) :
    measureIntegral μ (u + v) = measureIntegral μ u + measureIntegral μ v := by
  simp only [measureIntegral_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma measureIntegral_neg (μ u : V → ℝ) : measureIntegral μ (-u) = -measureIntegral μ u := by
  simp only [measureIntegral_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
lemma measureIntegral_sub (μ u v : V → ℝ) :
    measureIntegral μ (u - v) = measureIntegral μ u - measureIntegral μ v := by
  rw [sub_eq_add_neg, measureIntegral_add, measureIntegral_neg, sub_eq_add_neg]
lemma measureIntegral_smul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    measureIntegral μ (c • u) = c * measureIntegral μ u := by
  simp only [measureIntegral_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma measureIntegral_mul_const (μ u : V → ℝ) (c : ℝ) :
    measureIntegral μ (fun x ↦ u x * c) = measureIntegral μ u * c := by
  simp only [measureIntegral_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma measureIntegral_const_mul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    measureIntegral μ (fun x ↦ c * u x) = c * measureIntegral μ u := measureIntegral_smul μ c u
lemma measureIntegral_nonneg {μ u : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hu : ∀ x, 0 ≤ u x) :
    0 ≤ measureIntegral μ u := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (hu x)
lemma measureIntegral_mono {μ u v : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (huv : ∀ x, u x ≤ v x) :
    measureIntegral μ u ≤ measureIntegral μ v :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (huv x) (hμ x)
lemma measureIntegral_pos_of_forall_pos [Nonempty V] {μ u : V → ℝ}
    (hμ : ∀ x, 0 < μ x) (hu : ∀ x, 0 < u x) : 0 < measureIntegral μ u :=
  Finset.sum_pos (fun x _ ↦ mul_pos (hμ x) (hu x)) Finset.univ_nonempty
lemma abs_measureIntegral_le {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (u : V → ℝ) :
    |measureIntegral μ u| ≤ measureIntegral μ (fun x ↦ |u x|) := by
  rw [measureIntegral_def, measureIntegral_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (hμ x)]

/-- Cauchy–Schwarz inequality $|\int_V u v \, d\mu| \le (\int_V u^2 \, d\mu)^{1/2}
(\int_V v^2 \, d\mu)^{1/2}$ for a nonnegative vertex measure. -/
theorem abs_measureIntegral_mul_le_sqrt_mul_sqrt {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (u v : V → ℝ) :
    |measureIntegral μ (fun x ↦ u x * v x)| ≤
      Real.sqrt (measureIntegral μ (fun x ↦ (u x) ^ 2)) *
        Real.sqrt (measureIntegral μ (fun x ↦ (v x) ^ 2)) := by
  let uE : EuclideanSpace ℝ V := WithLp.toLp 2 (fun x ↦ Real.sqrt (μ x) * u x)
  let vE : EuclideanSpace ℝ V := WithLp.toLp 2 (fun x ↦ Real.sqrt (μ x) * v x)
  have hinner : ∀ f g : V → ℝ,
      ⟪(WithLp.toLp 2 (fun x ↦ Real.sqrt (μ x) * f x) : EuclideanSpace ℝ V),
        WithLp.toLp 2 (fun x ↦ Real.sqrt (μ x) * g x)⟫_ℝ =
        measureIntegral μ (fun x ↦ f x * g x) := fun f g ↦ by
    rw [PiLp.inner_apply, measureIntegral_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    calc Real.sqrt (μ x) * g x * (Real.sqrt (μ x) * f x)
        = (Real.sqrt (μ x) * Real.sqrt (μ x)) * (f x * g x) := by ring
      _ = μ x * (f x * g x) := by rw [Real.mul_self_sqrt (hμ x)]
  have hu : ‖uE‖ = Real.sqrt (measureIntegral μ (fun x ↦ (u x) ^ 2)) := by
    rw [norm_eq_sqrt_real_inner, hinner u u]; simp only [sq]
  have hv : ‖vE‖ = Real.sqrt (measureIntegral μ (fun x ↦ (v x) ^ 2)) := by
    rw [norm_eq_sqrt_real_inner, hinner v v]; simp only [sq]
  rw [← hinner u v, ← hu, ← hv]; exact abs_real_inner_le_norm uE vE

/-- Signed Cauchy–Schwarz inequality $\int_V u v \, d\mu \le (\int_V u^2 \, d\mu)^{1/2}
(\int_V v^2 \, d\mu)^{1/2}$ for a nonnegative vertex measure. -/
theorem measureIntegral_mul_le_sqrt_mul_sqrt {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (u v : V → ℝ) :
    measureIntegral μ (fun x ↦ u x * v x) ≤
      Real.sqrt (measureIntegral μ (fun x ↦ (u x) ^ 2)) *
        Real.sqrt (measureIntegral μ (fun x ↦ (v x) ^ 2)) :=
  (le_abs_self _).trans (abs_measureIntegral_mul_le_sqrt_mul_sqrt hμ u v)

/-- Unit mass normalization $\int_V \delta_z \, d\mu = 1$ for $\mu(z) > 0$. -/
@[simp, grind =] theorem measureIntegral_diracDelta {μ : V → ℝ} {z : V} (hμ : 0 < μ z) :
    measureIntegral μ (diracDelta μ z) = 1 := by
  classical
  rw [measureIntegral_def, Finset.sum_eq_single z]
  · rw [diracDelta_self, mul_one_div_cancel hμ.ne']
  · intro x _ hx; rw [diracDelta_of_ne μ hx, mul_zero]
  · exact fun hz ↦ (hz (Finset.mem_univ z)).elim
/-- Sifting identity $\int_V u \delta_z \, d\mu = u(z)$ for $\mu(z) > 0$. -/
@[simp] theorem measureIntegral_mul_diracDelta {μ : V → ℝ} {z : V} (hμ : 0 < μ z) (u : V → ℝ) :
    measureIntegral μ (fun x ↦ u x * diracDelta μ z x) = u z := by
  classical
  rw [measureIntegral_def, Finset.sum_eq_single z]
  · rw [diracDelta_self]; have hz := hμ.ne'; field_simp [hz]
  · intro x _ hx; rw [diracDelta_of_ne μ hx, mul_zero, mul_zero]
  · exact fun hz ↦ (hz (Finset.mem_univ z)).elim
/-- Commuted sifting identity $\int_V \delta_z u \, d\mu = u(z)$ for $\mu(z) > 0$. -/
@[simp] theorem measureIntegral_diracDelta_mul {μ : V → ℝ} {z : V} (hμ : 0 < μ z) (u : V → ℝ) :
    measureIntegral μ (fun x ↦ diracDelta μ z x * u x) = u z := by
  have hcomm : (fun x ↦ diracDelta μ z x * u x) = fun x ↦ u x * diracDelta μ z x :=
    funext fun _ ↦ mul_comm _ _
  rw [hcomm, measureIntegral_mul_diracDelta hμ]
end FintypeMeasure
end MeasureAndDirac

/-! ### $\mu$-Weighted Graph Laplacian, Gradient Form, and Gradient Length -/

section MeasureDifferentialOperators
variable {V : Type*}

/-- The $\mu$-weighted graph Laplacian
$(\Delta u)(x) = \frac{1}{\mu(x)} \sum_{y \sim x} w(y, x) (u(y) - u(x))$ on a finite simple
graph. -/
noncomputable def measureLaplacian (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ)
    (u : V → ℝ) (x : V) : ℝ := by
  classical exact (1 / μ x) * ∑ y ∈ G.neighborFinset x, w y x * (u y - u x)
lemma measureLaplacian_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ)
    (x : V) : measureLaplacian G w μ u x = by
      classical exact (1 / μ x) * ∑ y ∈ G.neighborFinset x, w y x * (u y - u x) := rfl

/-- The $\mu$-weighted bilinear gradient form
$\Gamma(u, v)(x) = \frac{1}{2 \mu(x)} \sum_{y \sim x} w(x, y) (u(y) - u(x)) (v(y) - v(x))$ on a
finite simple graph. -/
noncomputable def gradForm (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ)
    (u v : V → ℝ) (x : V) : ℝ := by
  classical exact (1 / (2 * μ x)) * ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x)
lemma gradForm_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ) (u v : V → ℝ)
    (x : V) : gradForm G w μ u v x = by
      classical exact
        (1 / (2 * μ x)) * ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x) := rfl

/-- The pointwise length $|\nabla u|(x) = \sqrt{\Gamma(u, u)(x)}$ of the discrete gradient on a
finite simple graph. -/
noncomputable def gradLength (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ)
    (u : V → ℝ) (x : V) : ℝ := Real.sqrt (gradForm G w μ u u x)
lemma gradLength_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ) (u : V → ℝ)
    (x : V) : gradLength G w μ u x = Real.sqrt (gradForm G w μ u u x) := rfl

section FintypeDifferential
variable [Fintype V]

lemma measureLaplacian_eq_sum_neighborFinset (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℝ) (μ u : V → ℝ) (x : V) :
    measureLaplacian G w μ u x = (1 / μ x) * ∑ y ∈ G.neighborFinset x, w y x * (u y - u x) := by
  rw [measureLaplacian_def]; congr 1
  exact Finset.sum_congr (by ext y; simp only [mem_neighborFinset]) fun _ _ ↦ rfl
lemma gradForm_eq_sum_neighborFinset (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℝ) (μ u v : V → ℝ) (x : V) :
    gradForm G w μ u v x =
      (1 / (2 * μ x)) * ∑ y ∈ G.neighborFinset x, w x y * (u y - u x) * (v y - v x) := by
  rw [gradForm_def]; congr 1
  exact Finset.sum_congr (by ext y; simp only [mem_neighborFinset]) fun _ _ ↦ rfl

/-- For a compatible edge weight $w$, `measureLaplacian` equals $(1 / \mu(x))$ times
`WeightedGraph.graphLaplacian w u x`. -/
theorem measureLaplacian_eq_div_graphLaplacian {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (μ u : V → ℝ) (x : V) :
    measureLaplacian G w μ u x = (1 / μ x) * WeightedGraph.graphLaplacian w u x := by
  classical
  rw [measureLaplacian_def, WeightedGraph.graphLaplacian_apply]; congr 1
  rw [Finset.sum_subset (Finset.subset_univ (G.neighborFinset x))]
  · exact Finset.sum_congr rfl fun y _ ↦ by rw [hw.symm y x]
  · intro y _ hy; rw [mem_neighborFinset] at hy
    rw [hw.eq_zero_of_not_adj (fun h ↦ hy h.symm), zero_mul]
lemma measureLaplacian_eq_sum_univ {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : IsEdgeWeight G w) (μ u : V → ℝ) (x : V) :
    measureLaplacian G w μ u x = (1 / μ x) * ∑ y : V, w x y * (u y - u x) := by
  rw [measureLaplacian_eq_div_graphLaplacian hw, WeightedGraph.graphLaplacian_apply]
lemma gradForm_eq_sum_univ {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (μ u v : V → ℝ) (x : V) :
    gradForm G w μ u v x =
      (1 / (2 * μ x)) * ∑ y : V, w x y * (u y - u x) * (v y - v x) := by
  classical
  rw [gradForm_def]; congr 1
  refine Finset.sum_subset (Finset.subset_univ (G.neighborFinset x)) fun y _ hy ↦ ?_
  rw [mem_neighborFinset] at hy; rw [hw.eq_zero_of_not_adj hy, zero_mul, zero_mul]
@[simp, grind =] lemma measureLaplacian_zero (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) :
    measureLaplacian G w μ 0 = 0 := by classical ext x; simp [measureLaplacian_def]
@[simp] lemma measureLaplacian_const (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (c : ℝ) :
    measureLaplacian G w μ (fun _ ↦ c) = 0 := by classical ext x; simp [measureLaplacian_def]
lemma measureLaplacian_add (G : SimpleGraph V) (w : V → V → ℝ) (μ u v : V → ℝ) :
    measureLaplacian G w μ (u + v) = measureLaplacian G w μ u + measureLaplacian G w μ v := by
  classical
  ext x; simp only [measureLaplacian_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma measureLaplacian_neg (G : SimpleGraph V) (w : V → V → ℝ) (μ u : V → ℝ) :
    measureLaplacian G w μ (-u) = -measureLaplacian G w μ u := by
  classical
  ext x; simp only [measureLaplacian_def, Pi.neg_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma measureLaplacian_sub (G : SimpleGraph V) (w : V → V → ℝ) (μ u v : V → ℝ) :
    measureLaplacian G w μ (u - v) = measureLaplacian G w μ u - measureLaplacian G w μ v := by
  rw [sub_eq_add_neg, measureLaplacian_add, measureLaplacian_neg, sub_eq_add_neg]
lemma measureLaplacian_smul (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    measureLaplacian G w μ (c • u) = c • measureLaplacian G w μ u := by
  classical
  ext x; simp only [measureLaplacian_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma measureLaplacian_add_const (G : SimpleGraph V) (w : V → V → ℝ) (μ u : V → ℝ) (c : ℝ) :
    measureLaplacian G w μ (fun y ↦ u y + c) = measureLaplacian G w μ u := by
  change measureLaplacian G w μ (u + fun _ ↦ c) = measureLaplacian G w μ u
  rw [measureLaplacian_add, measureLaplacian_const, add_zero]
lemma measureLaplacian_sub_const (G : SimpleGraph V) (w : V → V → ℝ) (μ u : V → ℝ) (c : ℝ) :
    measureLaplacian G w μ (fun y ↦ u y - c) = measureLaplacian G w μ u := by
  change measureLaplacian G w μ (u - fun _ ↦ c) = measureLaplacian G w μ u
  rw [measureLaplacian_sub, measureLaplacian_const, sub_zero]
/-- Discrete maximum principle at a global maximum $x_0$: if $w(y, x) \ge 0$, $\mu(x_0) > 0$, and
$u(y) \le u(x_0)$ for all $y \in V$, then $(\Delta u)(x_0) \le 0$. -/
theorem measureLaplacian_nonpos_of_forall_le (G : SimpleGraph V) {w : V → V → ℝ} {μ u : V → ℝ}
    {x₀ : V} (hw : ∀ x y, 0 ≤ w y x) (hμ : 0 < μ x₀) (hu : ∀ y, u y ≤ u x₀) :
    measureLaplacian G w μ u x₀ ≤ 0 := by
  classical
  rw [measureLaplacian_def]
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hμ).le
    (Finset.sum_nonpos fun y _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw x₀ y) (sub_nonpos.mpr (hu y)))

lemma gradForm_comm (G : SimpleGraph V) (w : V → V → ℝ) (μ u v : V → ℝ) :
    gradForm G w μ u v = gradForm G w μ v u := by
  classical ext x; simp only [gradForm_def]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma gradForm_zero_left (G : SimpleGraph V) (w : V → V → ℝ) (μ v : V → ℝ) :
    gradForm G w μ 0 v = 0 := by classical ext x; simp [gradForm_def]
@[simp, grind =] lemma gradForm_zero_right (G : SimpleGraph V) (w : V → V → ℝ) (μ u : V → ℝ) :
    gradForm G w μ u 0 = 0 := by rw [gradForm_comm, gradForm_zero_left]
@[simp] lemma gradForm_const_left (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (c : ℝ)
    (v : V → ℝ) : gradForm G w μ (fun _ ↦ c) v = 0 := by classical ext x; simp [gradForm_def]
@[simp] lemma gradForm_const_right (G : SimpleGraph V) (w : V → V → ℝ) (μ u : V → ℝ) (c : ℝ) :
    gradForm G w μ u (fun _ ↦ c) = 0 := by rw [gradForm_comm, gradForm_const_left]
lemma gradForm_add_left (G : SimpleGraph V) (w : V → V → ℝ) (μ u₁ u₂ v : V → ℝ) :
    gradForm G w μ (u₁ + u₂) v = gradForm G w μ u₁ v + gradForm G w μ u₂ v := by
  classical ext x; simp only [gradForm_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma gradForm_add_right (G : SimpleGraph V) (w : V → V → ℝ) (μ u v₁ v₂ : V → ℝ) :
    gradForm G w μ u (v₁ + v₂) = gradForm G w μ u v₁ + gradForm G w μ u v₂ := by
  rw [gradForm_comm G, gradForm_add_left, gradForm_comm G w μ v₁, gradForm_comm G w μ v₂]
lemma gradForm_smul_left (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (c : ℝ) (u v : V → ℝ) :
    gradForm G w μ (c • u) v = c • gradForm G w μ u v := by
  classical ext x; simp only [gradForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma gradForm_smul_right (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (c : ℝ) (u v : V → ℝ) :
    gradForm G w μ u (c • v) = c • gradForm G w μ u v := by
  rw [gradForm_comm, gradForm_smul_left, gradForm_comm]
lemma gradForm_neg_left (G : SimpleGraph V) (w : V → V → ℝ) (μ u v : V → ℝ) :
    gradForm G w μ (-u) v = -gradForm G w μ u v := by simpa using gradForm_smul_left G w μ (-1) u v
lemma gradForm_neg_right (G : SimpleGraph V) (w : V → V → ℝ) (μ u v : V → ℝ) :
    gradForm G w μ u (-v) = -gradForm G w μ u v := by simpa using gradForm_smul_right G w μ (-1) u v
lemma gradForm_sub_left (G : SimpleGraph V) (w : V → V → ℝ) (μ u₁ u₂ v : V → ℝ) :
    gradForm G w μ (u₁ - u₂) v = gradForm G w μ u₁ v - gradForm G w μ u₂ v := by
  rw [sub_eq_add_neg, gradForm_add_left, gradForm_neg_left, sub_eq_add_neg]
lemma gradForm_sub_right (G : SimpleGraph V) (w : V → V → ℝ) (μ u v₁ v₂ : V → ℝ) :
    gradForm G w μ u (v₁ - v₂) = gradForm G w μ u v₁ - gradForm G w μ u v₂ := by
  rw [sub_eq_add_neg, gradForm_add_right, gradForm_neg_right, sub_eq_add_neg]
lemma gradForm_self_nonneg {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u : V → ℝ) (x : V) :
    0 ≤ gradForm G w μ u u x := by
  rw [gradForm_eq_sum_univ hw]
  refine mul_nonneg (by have := hμ x; positivity) (Finset.sum_nonneg fun y _ ↦ ?_)
  have hsq : w x y * (u y - u x) * (u y - u x) = w x y * (u y - u x) ^ 2 := by ring
  rw [hsq]; exact mul_nonneg (hw.nonneg x y) (sq_nonneg _)
lemma gradLength_nonneg (G : SimpleGraph V) (w : V → V → ℝ) (μ u : V → ℝ) (x : V) :
    0 ≤ gradLength G w μ u x := Real.sqrt_nonneg _
lemma sq_gradLength {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u : V → ℝ) (x : V) :
    (gradLength G w μ u x) ^ 2 = gradForm G w μ u u x :=
  Real.sq_sqrt (gradForm_self_nonneg hw hμ u x)
@[simp, grind =] lemma gradLength_zero (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) :
    gradLength G w μ 0 = 0 := by ext x; simp [gradLength_def]
@[simp] lemma gradLength_const (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ) (c : ℝ) :
    gradLength G w μ (fun _ ↦ c) = 0 := by ext x; simp [gradLength_def]
lemma gradLength_neg (G : SimpleGraph V) (w : V → V → ℝ) (μ u : V → ℝ) :
    gradLength G w μ (-u) = gradLength G w μ u := by
  ext x; rw [gradLength_def, gradLength_def, gradForm_neg_left, gradForm_neg_right, Pi.neg_apply,
    Pi.neg_apply, neg_neg]

/-- Pointwise Cauchy–Schwarz inequality $|\Gamma(u, v)(x)| \le |\nabla u|(x) |\nabla v|(x)$. -/
theorem abs_gradForm_le_gradLength_mul {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u v : V → ℝ) (x : V) :
    |gradForm G w μ u v x| ≤ gradLength G w μ u x * gradLength G w μ v x := by
  let pE : EuclideanSpace ℝ V :=
    WithLp.toLp 2 (fun y ↦ Real.sqrt (w x y / (2 * μ x)) * (u y - u x))
  let qE : EuclideanSpace ℝ V :=
    WithLp.toLp 2 (fun y ↦ Real.sqrt (w x y / (2 * μ x)) * (v y - v x))
  have hinner : ∀ f g : V → ℝ,
      ⟪(WithLp.toLp 2 (fun y ↦ Real.sqrt (w x y / (2 * μ x)) * (f y - f x)) : EuclideanSpace ℝ V),
        WithLp.toLp 2 (fun y ↦ Real.sqrt (w x y / (2 * μ x)) * (g y - g x))⟫_ℝ =
        gradForm G w μ f g x := fun f g ↦ by
    rw [PiLp.inner_apply, gradForm_eq_sum_univ hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    have hnonneg : 0 ≤ w x y / (2 * μ x) := div_nonneg (hw.nonneg x y) (by have := hμ x; positivity)
    calc Real.sqrt (w x y / (2 * μ x)) * (g y - g x) *
          (Real.sqrt (w x y / (2 * μ x)) * (f y - f x))
        = (Real.sqrt (w x y / (2 * μ x)) * Real.sqrt (w x y / (2 * μ x))) *
            ((f y - f x) * (g y - g x)) := by ring
      _ = (w x y / (2 * μ x)) * ((f y - f x) * (g y - g x)) := by rw [Real.mul_self_sqrt hnonneg]
      _ = 1 / (2 * μ x) * (w x y * (f y - f x) * (g y - g x)) := by ring
  have hp : ‖pE‖ = gradLength G w μ u x := by
    rw [norm_eq_sqrt_real_inner, hinner u u, gradLength_def]
  have hq : ‖qE‖ = gradLength G w μ v x := by
    rw [norm_eq_sqrt_real_inner, hinner v v, gradLength_def]
  rw [← hinner u v, ← hp, ← hq]; exact abs_real_inner_le_norm pE qE

/-- Integrated Cauchy–Schwarz inequality
$|\int_V \Gamma(u, v) \, d\mu| \le (\int_V |\nabla u|^2 \, d\mu)^{1/2}
(\int_V |\nabla v|^2 \, d\mu)^{1/2}$. -/
theorem abs_measureIntegral_gradForm_le {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u v : V → ℝ) :
    |measureIntegral μ (gradForm G w μ u v)| ≤
      Real.sqrt (measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2)) *
        Real.sqrt (measureIntegral μ (fun x ↦ (gradLength G w μ v x) ^ 2)) := by
  have hμ0 : ∀ x, 0 ≤ μ x := fun x ↦ (hμ x).le
  calc |measureIntegral μ (gradForm G w μ u v)|
      ≤ measureIntegral μ (fun x ↦ |gradForm G w μ u v x|) := abs_measureIntegral_le hμ0 _
    _ ≤ measureIntegral μ (fun x ↦ gradLength G w μ u x * gradLength G w μ v x) :=
        measureIntegral_mono hμ0 (abs_gradForm_le_gradLength_mul hw hμ u v)
    _ ≤ Real.sqrt (measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2)) *
          Real.sqrt (measureIntegral μ (fun x ↦ (gradLength G w μ v x) ^ 2)) :=
        measureIntegral_mul_le_sqrt_mul_sqrt hμ0 _ _
/-- Integrating $\Gamma(u, v)$ against $\mu$ recovers
$\langle \nabla_G u, \nabla_G v \rangle_E$. -/
theorem measureIntegral_gradForm_eq_edgeInner {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u v : V → ℝ) :
    measureIntegral μ (gradForm G w μ u v) =
      WeightedGraph.edgeInner (WeightedGraph.graphGrad w u) (WeightedGraph.graphGrad w v) := by
  rw [measureIntegral_def, WeightedGraph.edgeInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [gradForm_eq_sum_univ hw]
  have hx : μ x * (1 / (2 * μ x)) = 1 / 2 := by have hne := (hμ x).ne'; field_simp [hne]
  rw [← mul_assoc, hx]; congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [WeightedGraph.graphGrad_apply, WeightedGraph.graphGrad_apply]
  calc w x y * (u y - u x) * (v y - v x)
      = (Real.sqrt (w x y) * Real.sqrt (w x y)) * ((u x - u y) * (v x - v y)) := by
          rw [Real.mul_self_sqrt (hw.nonneg x y)]; ring
    _ = Real.sqrt (w x y) * (u x - u y) * (Real.sqrt (w x y) * (v x - v y)) := by ring
/-- Identity $\int_V |\nabla u|^2 \, d\mu = \|\nabla_G u\|_E^2$. -/
theorem measureIntegral_gradLength_sq_eq_edgeNormSq {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2) =
      WeightedGraph.edgeNormSq (WeightedGraph.graphGrad w u) := by
  have hfun : (fun x ↦ (gradLength G w μ u x) ^ 2) = gradForm G w μ u u :=
    funext (sq_gradLength hw hμ u)
  rw [hfun, measureIntegral_gradForm_eq_edgeInner hw hμ, WeightedGraph.edgeNormSq_def]
/-- Identity $\int_V |\nabla u|^2 \, d\mu = \int_V \Gamma(u, u) \, d\mu$. -/
theorem measureIntegral_gradLength_sq_eq_gradForm_self {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2) =
      measureIntegral μ (gradForm G w μ u u) :=
  congrArg (measureIntegral μ) (funext (sq_gradLength hw hμ u))
/-- Discrete Green's first identity $\int_V v \Delta u \, d\mu = -\int_V \Gamma(u, v) \, d\mu$. -/
theorem measureIntegral_mul_measureLaplacian_eq_neg_gradForm {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u v : V → ℝ) :
    measureIntegral μ (fun x ↦ v x * measureLaplacian G w μ u x) =
      -measureIntegral μ (gradForm G w μ u v) := by
  calc measureIntegral μ (fun x ↦ v x * measureLaplacian G w μ u x)
      = ∑ x : V, μ x * (v x * ((1 / μ x) * WeightedGraph.graphLaplacian w u x)) := by
          rw [measureIntegral_def]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [measureLaplacian_eq_div_graphLaplacian hw]
    _ = ∑ x : V, v x * WeightedGraph.graphLaplacian w u x :=
          Finset.sum_congr rfl fun x _ ↦ by have hne := (hμ x).ne'; field_simp [hne]
    _ = -WeightedGraph.edgeInner (WeightedGraph.graphGrad w v) (WeightedGraph.graphGrad w u) :=
          WeightedGraph.sum_mul_graphLaplacian_eq_neg_edgeInner hw.isGraphWeight v u
    _ = -WeightedGraph.edgeInner (WeightedGraph.graphGrad w u) (WeightedGraph.graphGrad w v) := by
          rw [WeightedGraph.edgeInner_symm]
    _ = -measureIntegral μ (gradForm G w μ u v) := by
          rw [measureIntegral_gradForm_eq_edgeInner hw hμ]
/-- Commuted Green's identity $\int_V (\Delta u) v \, d\mu = -\int_V \Gamma(u, v) \, d\mu$. -/
theorem measureIntegral_measureLaplacian_mul_eq_neg_gradForm {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u v : V → ℝ) :
    measureIntegral μ (fun x ↦ measureLaplacian G w μ u x * v x) =
      -measureIntegral μ (gradForm G w μ u v) := by
  have hcomm : (fun x ↦ measureLaplacian G w μ u x * v x) =
      (fun x ↦ v x * measureLaplacian G w μ u x) := funext fun _ ↦ mul_comm _ _
  rw [hcomm, measureIntegral_mul_measureLaplacian_eq_neg_gradForm hw hμ]
/-- Divergence theorem on a finite graph: $\int_V \Delta u \, d\mu = 0$. -/
theorem measureIntegral_measureLaplacian_eq_zero {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    measureIntegral μ (measureLaplacian G w μ u) = 0 := by
  simpa using measureIntegral_mul_measureLaplacian_eq_neg_gradForm hw hμ u (fun _ ↦ 1)
/-- On a connected finite graph, $\int_V |\nabla u|^2 \, d\mu = 0$ iff $u$ is constant. -/
theorem measureIntegral_gradLength_sq_eq_zero_iff_exists_const {G : SimpleGraph V}
    (hG : G.Connected) {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    (u : V → ℝ) :
    measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2) = 0 ↔ ∃ c : ℝ, ∀ x : V, u x = c := by
  rw [measureIntegral_gradLength_sq_eq_edgeNormSq hw hμ,
    WeightedGraph.edgeNormSq_graphGrad_eq_zero_iff_exists_const hw.isGraphWeight
      (hw.supportGraph_eq.symm ▸ hG)]
/-- On a connected finite graph, $|\nabla u| = 0$ identically iff $u$ is constant. -/
theorem gradLength_eq_zero_iff_exists_const {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    gradLength G w μ u = 0 ↔ ∃ c : ℝ, ∀ x : V, u x = c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [funext hc, gradLength_const]⟩
  refine (measureIntegral_gradLength_sq_eq_zero_iff_exists_const hG hw hμ u).mp ?_
  rw [h0]; simp
/-- On a connected finite graph, $\Delta u = 0$ identically iff $u$ is constant. -/
theorem measureLaplacian_eq_zero_iff_exists_const {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u : V → ℝ) :
    measureLaplacian G w μ u = 0 ↔ ∃ c : ℝ, ∀ x : V, u x = c := by
  refine ⟨fun hlap ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [funext hc, measureLaplacian_const]⟩
  refine (WeightedGraph.graphLaplacian_eq_zero_iff_exists_const hw.isGraphWeight
    (hw.supportGraph_eq.symm ▸ hG) u).mp ?_
  ext x; have hx := congrFun hlap x
  rw [measureLaplacian_eq_div_graphLaplacian hw, Pi.zero_apply] at hx
  exact (mul_eq_zero.mp hx).resolve_left (one_div_ne_zero (hμ x).ne')
end FintypeDifferential
end MeasureDifferentialOperators

/-! ### $L^p(V)$, $L^2(V)$, and Sobolev Space $W^{1,2}(V) = H^1(V)$ -/

section FunctionSpaces
variable {V : Type*}
/-- The discrete $L^p(V, \mu)$ norm $\|u\|_p = (\int_V |u|^p \, d\mu)^{1/p}$. -/
noncomputable def measureLpNorm [Fintype V] (μ : V → ℝ) (p : ℝ) (u : V → ℝ) : ℝ :=
  (measureIntegral μ (fun x ↦ |u x| ^ p)) ^ (1 / p)
lemma measureLpNorm_def [Fintype V] (μ : V → ℝ) (p : ℝ) (u : V → ℝ) :
    measureLpNorm μ p u = (measureIntegral μ (fun x ↦ |u x| ^ p)) ^ (1 / p) := rfl
lemma measureLpNorm_nonneg [Fintype V] {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (p : ℝ) (u : V → ℝ) :
    0 ≤ measureLpNorm μ p u :=
  Real.rpow_nonneg (measureIntegral_nonneg hμ fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) p) (1 / p)
/-- Identity $\|u\|_p^p = \int_V |u|^p \, d\mu$ for $p \ge 1$ and $\mu \ge 0$. -/
theorem rpow_measureLpNorm [Fintype V] {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) {p : ℝ} (hp : 1 ≤ p)
    (u : V → ℝ) :
    (measureLpNorm μ p u) ^ p = measureIntegral μ (fun x ↦ |u x| ^ p) := by
  have hp0 : p ≠ 0 := by linarith
  have hint : 0 ≤ measureIntegral μ (fun x ↦ |u x| ^ p) :=
    measureIntegral_nonneg hμ fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) p
  rw [measureLpNorm_def, ← Real.rpow_mul hint, one_div_mul_cancel hp0, Real.rpow_one]

/-- The finite-dimensional Hilbert space $L^2(V, \mu)$ of real functions on $V$ equipped with the
$\mu$-weighted inner product $\langle u, v \rangle_{L^2} = \int_V u v \, d\mu$. -/
@[ext] structure MeasureL2 [Fintype V] (μ : V → ℝ) (hμ : ∀ x, 0 < μ x) where
  /-- Underlying real-valued function on the vertex set $V$. -/
  toFun : V → ℝ
section MeasureL2Instances
variable [Fintype V] {μ : V → ℝ} {hμ : ∀ x, 0 < μ x}

/-- Function coercion on `MeasureL2 μ hμ`. -/
instance instFunLikeMeasureL2 : FunLike (MeasureL2 μ hμ) V ℝ where
  coe := MeasureL2.toFun; coe_injective u v h := MeasureL2.ext (x := u) (y := v) h
@[ext] lemma measureL2_ext {u v : MeasureL2 μ hμ} (h : ∀ x : V, u x = v x) : u = v :=
  DFunLike.ext u v h
@[simp, grind =] lemma measureL2_mk_apply (u : V → ℝ) (x : V) :
    (⟨u⟩ : MeasureL2 μ hμ) x = u x := rfl
/-- Pointwise zero on `MeasureL2 μ hμ`. -/
instance instZeroMeasureL2 : Zero (MeasureL2 μ hμ) := ⟨⟨0⟩⟩
/-- Pointwise addition on `MeasureL2 μ hμ`. -/
instance instAddMeasureL2 : Add (MeasureL2 μ hμ) := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
/-- Pointwise negation on `MeasureL2 μ hμ`. -/
instance instNegMeasureL2 : Neg (MeasureL2 μ hμ) := ⟨fun u ↦ ⟨-u.toFun⟩⟩
/-- Pointwise subtraction on `MeasureL2 μ hμ`. -/
instance instSubMeasureL2 : Sub (MeasureL2 μ hμ) := ⟨fun u v ↦ ⟨u.toFun - v.toFun⟩⟩
/-- Pointwise scalar multiplication on `MeasureL2 μ hμ`. -/
instance instSMulMeasureL2 {R : Type*} [SMul R ℝ] : SMul R (MeasureL2 μ hμ) :=
  ⟨fun c u ↦ ⟨c • u.toFun⟩⟩
@[simp, grind =] lemma measureL2_zero_apply (x : V) : (0 : MeasureL2 μ hμ) x = 0 := rfl
@[simp, grind =] lemma measureL2_add_apply (u v : MeasureL2 μ hμ) (x : V) :
    (u + v) x = u x + v x := rfl
@[simp, grind =] lemma measureL2_neg_apply (u : MeasureL2 μ hμ) (x : V) : (-u) x = -u x := rfl
@[simp, grind =] lemma measureL2_sub_apply (u v : MeasureL2 μ hμ) (x : V) :
    (u - v) x = u x - v x := rfl
@[simp, grind =] lemma measureL2_smul_apply (c : ℝ) (u : MeasureL2 μ hμ) (x : V) :
    (c • u) x = c * u x := rfl
/-- Additive group structure on `MeasureL2 μ hμ` given by pointwise operations. -/
instance instAddCommGroupMeasureL2 : AddCommGroup (MeasureL2 μ hμ) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `MeasureL2 μ hμ` given by pointwise scalar multiplication. -/
instance instModuleMeasureL2 : Module ℝ (MeasureL2 μ hμ) :=
  DFunLike.coe_injective.module ℝ ⟨⟨_, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Core real inner product structure on `MeasureL2 μ hμ` with
$\langle u, v \rangle = \int_V u v \, d\mu$. -/
noncomputable instance instInnerProductSpaceCoreMeasureL2 :
    InnerProductSpace.Core ℝ (MeasureL2 μ hμ) where
  inner u v := measureIntegral μ (fun x ↦ u x * v x)
  conj_inner_symm u v := by
    simp only [conj_trivial]; exact congrArg (measureIntegral μ) (funext fun _ ↦ mul_comm _ _)
  re_inner_nonneg u :=
    measureIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦ mul_self_nonneg (u x)
  definite u hu := by
    ext x
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (hμ y).le (mul_self_nonneg (u y))).mp hu x (Finset.mem_univ x)
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hμ x).ne')
  add_left u v w := by
    rw [← measureIntegral_add]
    exact congrArg (measureIntegral μ) (funext fun x ↦ add_mul (u x) (v x) (w x))
  smul_left u v r := by
    simp only [conj_trivial]; rw [← measureIntegral_const_mul]
    exact congrArg (measureIntegral μ) (funext fun _ ↦ mul_assoc _ _ _)
/-- Normed group structure on `MeasureL2 μ hμ` induced by the $\mu$-weighted inner product. -/
noncomputable instance instNormedAddCommGroupMeasureL2 : NormedAddCommGroup (MeasureL2 μ hμ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
/-- Real inner product space structure on `MeasureL2 μ hμ`. -/
noncomputable instance instInnerProductSpaceMeasureL2 : InnerProductSpace ℝ (MeasureL2 μ hμ) :=
  InnerProductSpace.ofCore _
/-- Linear equivalence between `MeasureL2 μ hμ` and the bare function space `V → ℝ`. -/
def measureL2LinearEquivFun (μ : V → ℝ) (hμ : ∀ x, 0 < μ x) : MeasureL2 μ hμ ≃ₗ[ℝ] (V → ℝ) where
  toFun u := u; invFun f := ⟨f⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] lemma measureL2LinearEquivFun_apply (μ : V → ℝ) (hμ : ∀ x, 0 < μ x)
    (u : MeasureL2 μ hμ) (x : V) : measureL2LinearEquivFun μ hμ u x = u x := rfl
@[simp, grind =] lemma measureL2LinearEquivFun_symm_apply (μ : V → ℝ) (hμ : ∀ x, 0 < μ x)
    (f : V → ℝ) (x : V) : (measureL2LinearEquivFun μ hμ).symm f x = f x := rfl
/-- Finite-dimensionality of `MeasureL2 μ hμ` over $\mathbb{R}$. -/
instance instFiniteDimensionalMeasureL2 : FiniteDimensional ℝ (MeasureL2 μ hμ) :=
  Module.Finite.equiv (measureL2LinearEquivFun μ hμ).symm
/-- Completeness of `MeasureL2 μ hμ`. -/
instance instCompleteSpaceMeasureL2 : CompleteSpace (MeasureL2 μ hμ) :=
  FiniteDimensional.completeSpace ℝ (MeasureL2 μ hμ)
/-- Metric properness (Heine–Borel property) of `MeasureL2 μ hμ`. -/
instance instProperSpaceMeasureL2 : ProperSpace (MeasureL2 μ hμ) :=
  FiniteDimensional.proper_real (MeasureL2 μ hμ)

lemma measureL2_inner_eq (u v : MeasureL2 μ hμ) :
    ⟪u, v⟫_ℝ = measureIntegral μ (fun x ↦ u x * v x) := rfl
lemma measureL2_norm_sq_eq (u : MeasureL2 μ hμ) :
    ‖u‖ ^ 2 = measureIntegral μ (fun x ↦ (u x) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, measureL2_inner_eq]; simp only [sq]
/-- Compatibility between the Hilbert norm on `MeasureL2 μ hμ` and `measureLpNorm μ 2`. -/
theorem measureL2_norm_eq_measureLpNorm_two (u : MeasureL2 μ hμ) :
    ‖u‖ = measureLpNorm μ 2 u := by
  rw [← Real.sqrt_sq (norm_nonneg u), measureL2_norm_sq_eq, measureLpNorm_def, Real.sqrt_eq_rpow]
  congr 2; ext x; have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_natCast, sq_abs]
/-- Point evaluation at a vertex $x \in V$ as a continuous linear functional on `MeasureL2 μ hμ`. -/
noncomputable def measureL2EvalCLM (x : V) : MeasureL2 μ hμ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun u := u x, map_add' _ _ := rfl, map_smul' _ _ := rfl }
lemma measureL2EvalCLM_def (x : V) (u : MeasureL2 μ hμ) : measureL2EvalCLM x u = u x := rfl
@[simp, grind =] lemma measureL2EvalCLM_apply (x : V) (u : MeasureL2 μ hμ) :
    measureL2EvalCLM x u = u x := rfl

/-- Linear isometric equivalence between `MeasureL2 μ hμ` and
`SimpleGraph.WeightedL2 (fun x ↦ √(μ x)) _`. -/
noncomputable def measureL2EquivWeightedL2 (μ : V → ℝ) (hμ : ∀ x, 0 < μ x) :
    MeasureL2 μ hμ ≃ₗᵢ[ℝ] WeightedL2 (fun x ↦ Real.sqrt (μ x)) (fun x ↦ Real.sqrt_pos.mpr (hμ x))
    where
  toFun u := weightedL2OfFun (fun x ↦ Real.sqrt (μ x)) (fun x ↦ Real.sqrt_pos.mpr (hμ x)) u
    (hasSum_fintype _).summable
  invFun f := ⟨fun x ↦ f x⟩
  left_inv u := by ext x; simp
  right_inv f := weightedL2_ext fun x ↦ by simp
  map_add' u v := weightedL2_ext fun x ↦ by simp
  map_smul' c u := weightedL2_ext fun x ↦ by simp
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [weightedL2_norm_sq_eq_tsum, tsum_fintype, measureL2_norm_sq_eq, measureIntegral_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change Real.sqrt (μ x) ^ 2 *
        (weightedL2OfFun (fun y ↦ Real.sqrt (μ y)) (fun y ↦ Real.sqrt_pos.mpr (hμ y)) u
          (hasSum_fintype _).summable x) ^ 2 = μ x * u x ^ 2
    rw [weightedL2OfFun_apply, Real.sq_sqrt (hμ x).le]
@[simp, grind =] lemma measureL2EquivWeightedL2_apply (μ : V → ℝ) (hμ : ∀ x, 0 < μ x)
    (u : MeasureL2 μ hμ) (x : V) : measureL2EquivWeightedL2 μ hμ u x = u x :=
  weightedL2OfFun_apply (fun y ↦ Real.sqrt (μ y)) (fun y ↦ Real.sqrt_pos.mpr (hμ y)) u
    (hasSum_fintype _).summable x
@[simp, grind =] lemma measureL2EquivWeightedL2_symm_apply (μ : V → ℝ) (hμ : ∀ x, 0 < μ x)
    (f : WeightedL2 (fun x ↦ Real.sqrt (μ x)) (fun x ↦ Real.sqrt_pos.mpr (hμ x))) (x : V) :
    (measureL2EquivWeightedL2 μ hμ).symm f x = f x := rfl
end MeasureL2Instances

/-- The discrete Sobolev space $W^{1,2}(V) = H^1(V)$ on a finite weighted graph $(G, w, \mu)$,
equipped with the Hilbert inner product
$\langle u, v \rangle_{W^{1,2}} = \int_V (\Gamma(u, v) + u v) \, d\mu$. -/
@[ext] structure SobolevW12 (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ)
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) where
  /-- Underlying real-valued function on the vertex set $V$. -/
  toFun : V → ℝ

section SobolevW12Instances
variable {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ} {μ : V → ℝ}
  {hw : IsEdgeWeight G w} {hμ : ∀ x, 0 < μ x}
/-- Function coercion on `SobolevW12 G w μ hw hμ`. -/
instance instFunLikeSobolevW12 : FunLike (SobolevW12 G w μ hw hμ) V ℝ where
  coe := SobolevW12.toFun; coe_injective u v h := SobolevW12.ext (x := u) (y := v) h
@[ext] lemma sobolevW12_ext {u v : SobolevW12 G w μ hw hμ} (h : ∀ x : V, u x = v x) : u = v :=
  DFunLike.ext u v h
@[simp, grind =] lemma sobolevW12_mk_apply (u : V → ℝ) (x : V) :
    (⟨u⟩ : SobolevW12 G w μ hw hμ) x = u x := rfl
/-- Pointwise zero on `SobolevW12 G w μ hw hμ`. -/
instance instZeroSobolevW12 : Zero (SobolevW12 G w μ hw hμ) := ⟨⟨0⟩⟩
/-- Pointwise addition on `SobolevW12 G w μ hw hμ`. -/
instance instAddSobolevW12 : Add (SobolevW12 G w μ hw hμ) := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
/-- Pointwise negation on `SobolevW12 G w μ hw hμ`. -/
instance instNegSobolevW12 : Neg (SobolevW12 G w μ hw hμ) := ⟨fun u ↦ ⟨-u.toFun⟩⟩
/-- Pointwise subtraction on `SobolevW12 G w μ hw hμ`. -/
instance instSubSobolevW12 : Sub (SobolevW12 G w μ hw hμ) := ⟨fun u v ↦ ⟨u.toFun - v.toFun⟩⟩
/-- Pointwise scalar multiplication on `SobolevW12 G w μ hw hμ`. -/
instance instSMulSobolevW12 {R : Type*} [SMul R ℝ] : SMul R (SobolevW12 G w μ hw hμ) :=
  ⟨fun c u ↦ ⟨c • u.toFun⟩⟩
@[simp, grind =] lemma sobolevW12_zero_apply (x : V) : (0 : SobolevW12 G w μ hw hμ) x = 0 := rfl
@[simp, grind =] lemma sobolevW12_add_apply (u v : SobolevW12 G w μ hw hμ) (x : V) :
    (u + v) x = u x + v x := rfl
@[simp, grind =] lemma sobolevW12_neg_apply (u : SobolevW12 G w μ hw hμ) (x : V) :
    (-u) x = -u x := rfl
@[simp, grind =] lemma sobolevW12_sub_apply (u v : SobolevW12 G w μ hw hμ) (x : V) :
    (u - v) x = u x - v x := rfl
@[simp, grind =] lemma sobolevW12_smul_apply (c : ℝ) (u : SobolevW12 G w μ hw hμ) (x : V) :
    (c • u) x = c * u x := rfl
/-- Additive group structure on `SobolevW12 G w μ hw hμ` given by pointwise operations. -/
instance instAddCommGroupSobolevW12 : AddCommGroup (SobolevW12 G w μ hw hμ) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `SobolevW12 G w μ hw hμ` given by pointwise scalar
multiplication. -/
instance instModuleSobolevW12 : Module ℝ (SobolevW12 G w μ hw hμ) :=
  DFunLike.coe_injective.module ℝ ⟨⟨_, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

/-- Core real inner product structure on `SobolevW12 G w μ hw hμ` with
$\langle u, v \rangle_{W^{1,2}} = \int_V (\Gamma(u, v) + u v) \, d\mu$. -/
noncomputable instance instInnerProductSpaceCoreSobolevW12 :
    InnerProductSpace.Core ℝ (SobolevW12 G w μ hw hμ) where
  inner u v := measureIntegral μ (fun x ↦ gradForm G w μ u v x + u x * v x)
  conj_inner_symm u v := by
    simp only [conj_trivial]
    exact congrArg (measureIntegral μ)
      (funext fun x ↦ by rw [congrFun (gradForm_comm G w μ v u) x, mul_comm])
  re_inner_nonneg u :=
    measureIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦
      add_nonneg (gradForm_self_nonneg hw hμ u x) (mul_self_nonneg (u x))
  definite u hu := by
    ext x
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (hμ y).le
        (add_nonneg (gradForm_self_nonneg hw hμ u y) (mul_self_nonneg (u y)))).mp
        hu x (Finset.mem_univ x)
    have hsum : gradForm G w μ u u x + u x * u x = 0 :=
      (mul_eq_zero.mp h0).resolve_left (hμ x).ne'
    exact mul_self_eq_zero.mp
      (le_antisymm (by linarith [gradForm_self_nonneg hw hμ u x]) (mul_self_nonneg (u x)))
  add_left u v z := by
    rw [← measureIntegral_add]; refine congrArg (measureIntegral μ) (funext fun x ↦ ?_)
    have hcoe : ((u + v : SobolevW12 G w μ hw hμ) : V → ℝ) = (u : V → ℝ) + (v : V → ℝ) := rfl
    rw [hcoe, gradForm_add_left]; simp only [Pi.add_apply]; ring
  smul_left u v r := by
    simp only [conj_trivial]; rw [← measureIntegral_const_mul]
    refine congrArg (measureIntegral μ) (funext fun x ↦ ?_)
    have hcoe : ((r • u : SobolevW12 G w μ hw hμ) : V → ℝ) = r • (u : V → ℝ) := rfl
    rw [hcoe, gradForm_smul_left]; simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Normed group structure on `SobolevW12 G w μ hw hμ` induced by the $W^{1,2}$ inner product. -/
noncomputable instance instNormedAddCommGroupSobolevW12 :
    NormedAddCommGroup (SobolevW12 G w μ hw hμ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
/-- Real inner product space structure on `SobolevW12 G w μ hw hμ`. -/
noncomputable instance instInnerProductSpaceSobolevW12 :
    InnerProductSpace ℝ (SobolevW12 G w μ hw hμ) :=
  InnerProductSpace.ofCore _
/-- Linear equivalence between `SobolevW12 G w μ hw hμ` and the bare function space `V → ℝ`. -/
def sobolevW12LinearEquivFun (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ)
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) : SobolevW12 G w μ hw hμ ≃ₗ[ℝ] (V → ℝ) where
  toFun u := u; invFun f := ⟨f⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] lemma sobolevW12LinearEquivFun_apply (G : SimpleGraph V) (w : V → V → ℝ)
    (μ : V → ℝ) (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u : SobolevW12 G w μ hw hμ) (x : V) :
    sobolevW12LinearEquivFun G w μ hw hμ u x = u x := rfl
@[simp, grind =] lemma sobolevW12LinearEquivFun_symm_apply (G : SimpleGraph V) (w : V → V → ℝ)
    (μ : V → ℝ) (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (f : V → ℝ) (x : V) :
    (sobolevW12LinearEquivFun G w μ hw hμ).symm f x = f x := rfl
/-- Finite-dimensionality of `SobolevW12 G w μ hw hμ` over $\mathbb{R}$. -/
instance instFiniteDimensionalSobolevW12 : FiniteDimensional ℝ (SobolevW12 G w μ hw hμ) :=
  Module.Finite.equiv (sobolevW12LinearEquivFun G w μ hw hμ).symm
/-- Completeness of `SobolevW12 G w μ hw hμ`. -/
instance instCompleteSpaceSobolevW12 : CompleteSpace (SobolevW12 G w μ hw hμ) :=
  FiniteDimensional.completeSpace ℝ (SobolevW12 G w μ hw hμ)
/-- Metric properness (Heine–Borel precompactness of bounded sets) of `SobolevW12 G w μ hw hμ`. -/
instance instProperSpaceSobolevW12 : ProperSpace (SobolevW12 G w μ hw hμ) :=
  FiniteDimensional.proper_real (SobolevW12 G w μ hw hμ)

lemma sobolevW12_inner_eq (u v : SobolevW12 G w μ hw hμ) :
    ⟪u, v⟫_ℝ = measureIntegral μ (fun x ↦ gradForm G w μ u v x + u x * v x) := rfl
lemma sobolevW12_norm_sq_eq (u : SobolevW12 G w μ hw hμ) :
    ‖u‖ ^ 2 = measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2 + (u x) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, sobolevW12_inner_eq]
  exact congrArg (measureIntegral μ) (funext fun x ↦ by rw [sq_gradLength hw hμ, sq])
lemma sobolevW12_norm_eq (u : SobolevW12 G w μ hw hμ) :
    ‖u‖ = Real.sqrt (measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2 + (u x) ^ 2)) := by
  rw [← Real.sqrt_sq (norm_nonneg u), sobolevW12_norm_sq_eq]
lemma measureIntegral_sq_le_norm_sq_sobolevW12 (u : SobolevW12 G w μ hw hμ) :
    measureIntegral μ (fun x ↦ (u x) ^ 2) ≤ ‖u‖ ^ 2 := by
  rw [sobolevW12_norm_sq_eq]
  exact measureIntegral_mono (fun x ↦ (hμ x).le) fun x ↦ le_add_of_nonneg_left (sq_nonneg _)
lemma measureIntegral_gradLength_sq_le_norm_sq_sobolevW12 (u : SobolevW12 G w μ hw hμ) :
    measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2) ≤ ‖u‖ ^ 2 := by
  rw [sobolevW12_norm_sq_eq]
  exact measureIntegral_mono (fun x ↦ (hμ x).le) fun x ↦ le_add_of_nonneg_right (sq_nonneg _)
/-- Point evaluation at a vertex $x \in V$ as a continuous linear functional on
`SobolevW12 G w μ hw hμ`. -/
noncomputable def sobolevW12EvalCLM (x : V) : SobolevW12 G w μ hw hμ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun u := u x, map_add' _ _ := rfl, map_smul' _ _ := rfl }
lemma sobolevW12EvalCLM_def (x : V) (u : SobolevW12 G w μ hw hμ) :
    sobolevW12EvalCLM x u = u x := rfl
@[simp, grind =] lemma sobolevW12EvalCLM_apply (x : V) (u : SobolevW12 G w μ hw hμ) :
    sobolevW12EvalCLM x u = u x := rfl
/-- The canonical continuous linear embedding $W^{1,2}(V) \hookrightarrow L^2(V)$. -/
noncomputable def sobolevToL2 : SobolevW12 G w μ hw hμ →L[ℝ] MeasureL2 μ hμ :=
  LinearMap.toContinuousLinearMap { toFun u := ⟨u⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
lemma sobolevToL2_def (u : SobolevW12 G w μ hw hμ) : sobolevToL2 u = ⟨u⟩ := rfl
@[simp, grind =] lemma sobolevToL2_apply (u : SobolevW12 G w μ hw hμ) (x : V) :
    sobolevToL2 u x = u x := rfl
/-- Contractivity $\|u\|_{L^2} \le \|u\|_{W^{1,2}}$ of `sobolevToL2`. -/
theorem norm_sobolevToL2_le (u : SobolevW12 G w μ hw hμ) : ‖sobolevToL2 u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [measureL2_norm_sq_eq]; exact measureIntegral_sq_le_norm_sq_sobolevW12 u

end SobolevW12Instances
end FunctionSpaces

/-! ### Bogomol'nyi Vortex Equation and Reduced Equation -/

section BogomolnyiEquations
variable {V : Type*}

/-- The multivortex Dirac source term $4\pi \sum_{s=1}^k n_s \delta_{z_s}(x)$ appearing on the
right-hand side of the Bogomol'nyi equation. -/
noncomputable def vortexSource (μ : V → ℝ) {k : ℕ} (z : Fin k → V) (n : Fin k → ℕ) (x : V) : ℝ :=
  4 * Real.pi * ∑ s : Fin k, (n s : ℝ) * diracDelta μ (z s) x
lemma vortexSource_def (μ : V → ℝ) {k : ℕ} (z : Fin k → V) (n : Fin k → ℕ) (x : V) :
    vortexSource μ z n x = 4 * Real.pi * ∑ s : Fin k, (n s : ℝ) * diracDelta μ (z s) x := rfl
lemma vortexSource_nonneg {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) {k : ℕ} (z : Fin k → V)
    (n : Fin k → ℕ) (x : V) : 0 ≤ vortexSource μ z n x := by
  rw [vortexSource_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦
    mul_nonneg (Nat.cast_nonneg (n s)) (diracDelta_nonneg (hμ (z s)) x))

/-- Total integral $\int_V 4\pi \sum_{s=1}^k n_s \delta_{z_s} \, d\mu = 4\pi \sum_{s=1}^k n_s$ for
a strictly positive vertex measure. -/
theorem measureIntegral_vortexSource [Fintype V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {k : ℕ}
    (z : Fin k → V) (n : Fin k → ℕ) :
    measureIntegral μ (vortexSource μ z n) = 4 * Real.pi * ∑ s : Fin k, (n s : ℝ) := by
  rw [measureIntegral_def]
  calc ∑ x : V, μ x * vortexSource μ z n x
      = 4 * Real.pi * ∑ x : V, ∑ s : Fin k, μ x * ((n s : ℝ) * diracDelta μ (z s) x) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [vortexSource_def, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 4 * Real.pi * ∑ s : Fin k, (n s : ℝ) * measureIntegral μ (diracDelta μ (z s)) := by
          rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [measureIntegral_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 4 * Real.pi * ∑ s : Fin k, (n s : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun s _ ↦ by
            rw [measureIntegral_diracDelta (hμ (z s)), mul_one]

/-- Predicate that $u : V \to \mathbb{R}$ solves the discrete Bogomol'nyi vortex equation
$\Delta u = e^u - 1 + 4\pi \sum_{s=1}^k n_s \delta_{z_s}$ on $G$. -/
def IsBogomolnyiSol (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ) {k : ℕ}
    (z : Fin k → V) (n : Fin k → ℕ) (u : V → ℝ) : Prop :=
  ∀ x : V, measureLaplacian G w μ u x = Real.exp (u x) - 1 + vortexSource μ z n x
lemma isBogomolnyiSol_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ) {k : ℕ}
    (z : Fin k → V) (n : Fin k → ℕ) (u : V → ℝ) :
    IsBogomolnyiSol G w μ z n u =
      ∀ x : V, measureLaplacian G w μ u x = Real.exp (u x) - 1 + vortexSource μ z n x := rfl
@[simp, grind =] lemma isBogomolnyiSol_iff (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (μ : V → ℝ) {k : ℕ} (z : Fin k → V) (n : Fin k → ℕ) (u : V → ℝ) :
    IsBogomolnyiSol G w μ z n u ↔
      ∀ x : V, measureLaplacian G w μ u x = Real.exp (u x) - 1 + vortexSource μ z n x := Iff.rfl

/-- Predicate that $v : V \to \mathbb{R}$ solves the reduced Bogomol'nyi equation
$\Delta v = e^{v + u_0} - 1 + 4\pi N f$ on $G$. -/
def IsReducedBogomolnyiSol (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ)
    (u₀ f : V → ℝ) (N : ℝ) (v : V → ℝ) : Prop :=
  ∀ x : V, measureLaplacian G w μ v x = Real.exp (v x + u₀ x) - 1 + 4 * Real.pi * N * f x
lemma isReducedBogomolnyiSol_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (μ : V → ℝ)
    (u₀ f : V → ℝ) (N : ℝ) (v : V → ℝ) :
    IsReducedBogomolnyiSol G w μ u₀ f N v =
      ∀ x, measureLaplacian G w μ v x = Real.exp (v x + u₀ x) - 1 + 4 * Real.pi * N * f x := rfl
@[simp, grind =] lemma isReducedBogomolnyiSol_iff (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (μ : V → ℝ) (u₀ f : V → ℝ) (N : ℝ) (v : V → ℝ) :
    IsReducedBogomolnyiSol G w μ u₀ f N v ↔
      ∀ x, measureLaplacian G w μ v x = Real.exp (v x + u₀ x) - 1 + 4 * Real.pi * N * f x := Iff.rfl

/-- Equivalence between the Bogomol'nyi equation for $u$ and the reduced Bogomol'nyi equation for
$v = u - u_0$ whenever $\Delta u_0 = -4\pi N f + 4\pi \sum_{s=1}^k n_s \delta_{z_s}$. -/
theorem isBogomolnyiSol_iff_isReducedBogomolnyiSol (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (μ : V → ℝ) {k : ℕ} (z : Fin k → V) (n : Fin k → ℕ) (u₀ f u : V → ℝ)
    (hu₀ : ∀ x : V, measureLaplacian G w μ u₀ x =
      -4 * Real.pi * (∑ s : Fin k, (n s : ℝ)) * f x + vortexSource μ z n x) :
    IsBogomolnyiSol G w μ z n u ↔
      IsReducedBogomolnyiSol G w μ u₀ f (∑ s : Fin k, (n s : ℝ)) (u - u₀) := by
  simp only [isBogomolnyiSol_iff, isReducedBogomolnyiSol_iff]; refine forall_congr' fun x ↦ ?_
  have hsub := congrFun (measureLaplacian_sub G w μ u u₀) x
  simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, sub_add_cancel, hu₀ x]
  constructor <;> intro h <;> linarith
end BogomolnyiEquations

/-! ### Concrete Benchmarks on $K_3$ -/

section CompleteGraphFin3Benchmarks
/-- Positive edge-weight witness on $K_3$: `WeightedGraph.simpleGraphWeight` satisfies
`IsEdgeWeight` on `completeGraph (Fin 3)`. -/
theorem isEdgeWeight_completeGraph_fin3 :
    IsEdgeWeight (completeGraph (Fin 3))
      (WeightedGraph.simpleGraphWeight (completeGraph (Fin 3))) :=
  isEdgeWeight_simpleGraphWeight (completeGraph (Fin 3))
/-- Negative edge-weight witness on $K_3$: the constant weight $1$ fails `IsEdgeWeight` because it
is nonzero on the diagonal. -/
theorem not_isEdgeWeight_const_one_completeGraph_fin3 :
    ¬ IsEdgeWeight (completeGraph (Fin 3)) (fun _ _ ↦ 1) := fun hw ↦ by
  have h0 := hw.diag 0; norm_num at h0
/-- Explicit evaluation of `measureLaplacian` on `completeGraph (Fin 3)` with unit measure and unit
edge weights on the vertex indicator $u = \mathbf{1}_{\{0\}}$, yielding $(\Delta u)(0) = -2$. -/
theorem measureLaplacian_completeGraph_fin3_indicator :
    measureLaplacian (completeGraph (Fin 3))
      (WeightedGraph.simpleGraphWeight (completeGraph (Fin 3)))
      (fun _ ↦ 1) (fun i ↦ if i = 0 then 1 else 0) 0 = -2 := by
  rw [measureLaplacian_eq_div_graphLaplacian isEdgeWeight_completeGraph_fin3,
    WeightedGraph.graphLaplacian_apply, Fin.sum_univ_three]
  have h00 : ¬ (completeGraph (Fin 3)).Adj 0 0 := (completeGraph (Fin 3)).loopless.irrefl 0
  have h01 : (completeGraph (Fin 3)).Adj 0 1 := by decide
  have h02 : (completeGraph (Fin 3)).Adj 0 2 := by decide
  rw [WeightedGraph.simpleGraphWeight_of_not_adj h00, WeightedGraph.simpleGraphWeight_of_adj h01,
    WeightedGraph.simpleGraphWeight_of_adj h02]; norm_num
/-- Explicit evaluation of `gradForm` on `completeGraph (Fin 3)` with unit measure and unit edge
weights on the vertex indicator $u = \mathbf{1}_{\{0\}}$, yielding $\Gamma(u, u)(0) = 1$. -/
theorem gradForm_completeGraph_fin3_indicator :
    gradForm (completeGraph (Fin 3))
      (WeightedGraph.simpleGraphWeight (completeGraph (Fin 3)))
      (fun _ ↦ 1) (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 0 then 1 else 0) 0 = 1 := by
  rw [gradForm_eq_sum_univ isEdgeWeight_completeGraph_fin3, Fin.sum_univ_three]
  have h00 : ¬ (completeGraph (Fin 3)).Adj 0 0 := (completeGraph (Fin 3)).loopless.irrefl 0
  have h01 : (completeGraph (Fin 3)).Adj 0 1 := by decide
  have h02 : (completeGraph (Fin 3)).Adj 0 2 := by decide
  rw [WeightedGraph.simpleGraphWeight_of_not_adj h00, WeightedGraph.simpleGraphWeight_of_adj h01,
    WeightedGraph.simpleGraphWeight_of_adj h02]; norm_num
/-- Negative PDE witness on $K_3$: the zero function is not a solution to the single-vortex
Bogomol'nyi equation with multiplicity $1$ at vertex $0$. -/
theorem not_isBogomolnyiSol_completeGraph_fin3_zero :
    ¬ IsBogomolnyiSol (completeGraph (Fin 3))
      (WeightedGraph.simpleGraphWeight (completeGraph (Fin 3)))
      (fun _ ↦ 1) (fun _ : Fin 1 ↦ (0 : Fin 3)) (fun _ : Fin 1 ↦ 1) 0 := by
  intro hsol; have h0 := hsol 0
  simp only [measureLaplacian_zero, Pi.zero_apply, Real.exp_zero, sub_self, zero_add,
    vortexSource_def, Fin.sum_univ_one, Nat.cast_one, diracDelta_self, div_one, mul_one] at h0
  linarith [Real.pi_pos]
end CompleteGraphFin3Benchmarks
end Papers.arxiv_2202_05039
