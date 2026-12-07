module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
   relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747,
   https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747 (v2),
https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 Yuanyang Hu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Laplacian
public import PaperLib.Combinatorics.WeightedGraph.Metric

/-!
# Discrete Calculus, Green's Identities, Maximum Principles, and Zero-Mean Poisson Theory

This module develops the discrete calculus on weighted finite graphs $(G, \mu, w)$: positive
vertex measures, discrete integration, Dirac masses, the analyst's Laplacian, carré du champ,
gradient length, Green's identities, harmonic constancy on connected graphs, discrete maximum
principles, zero-mean subspace decomposition, and unique zero-mean Poisson solvability.

## Main declarations

- **Vertex measures, volume, integral, and Dirac masses**: `IsPosVertexMeasure`, `graphVolume`,
  `muIntegral`, `muDirac`, `muIntegral_mul_muDirac`, `muIntegral_muDirac`.
- **Analyst's Laplacian, carré du champ, and gradient length**: `muLaplacian`,
  `muLaplacian_eq_neg_formalWeightedLaplacian`, `carreDuChamp`, `gradLength`, `gradLength_sq`.
- **Zero-mean subspace and additive splitting**: `zeroMeanSubspace`, `zeroMeanProj`,
  `existsUnique_const_add_mem_zeroMeanSubspace`.
- **Green's identities, harmonic constancy, maximum principles, and Poisson solver**:
  `muIntegral_carreDuChamp_eq_neg_muIntegral_mul_muLaplacian`, `muIntegral_muLaplacian_eq_zero`,
  `muIntegral_carreDuChamp_self_eq_zero_iff_exists_const`, `muLaplacian_eq_zero_iff_exists_const`,
  `muLaplacian_nonpos_of_forall_le`, `eq_of_forall_le_of_muLaplacian_nonneg`,
  `existsUnique_zeroMean_muLaplacian_eq`, `poissonZeroMean`.

## Source correspondence

Formalizes the weighted graph calculus and Poisson background equations of `arXiv:2203.08747v2`:
- Section 2 definitions (Eq. (2.1) and surrounding definitions of $\Gamma(u, v)$, $|\nabla u|$,
  $\int_V u \, d\mu$, and $|V|$);
- Section 3 zero-mean Poisson background equation (lines 278–281);
- Section 4 constant and zero-mean splitting.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08747

open SimpleGraph

/-! ### Positive Vertex Measures, Graph Volume, Discrete Integral, and Dirac Masses -/

section MeasureAndDirac

variable {V : Type*}

/-- A vertex measure `μ : V → ℝ` is strictly positive if `0 < μ x` at every vertex `x : V`. -/
@[expose] def IsPosVertexMeasure (μ : V → ℝ) : Prop := ∀ x, 0 < μ x

lemma isPosVertexMeasure_def (μ : V → ℝ) : IsPosVertexMeasure μ = (∀ x, 0 < μ x) := rfl

@[simp, grind =]
lemma isPosVertexMeasure_iff (μ : V → ℝ) : IsPosVertexMeasure μ ↔ ∀ x, 0 < μ x := Iff.rfl

/-- Strict positivity of `μ x` at a vertex `x` under `IsPosVertexMeasure μ`. -/
lemma IsPosVertexMeasure.pos {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (x : V) : 0 < μ x := hμ x

/-- Nonvanishing of `μ x` at a vertex `x` under `IsPosVertexMeasure μ`. -/
lemma IsPosVertexMeasure.ne' {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (x : V) : μ x ≠ 0 :=
  (hμ.pos x).ne'

/-- Nonnegativity of `μ x` at a vertex `x` under `IsPosVertexMeasure μ`. -/
lemma IsPosVertexMeasure.nonneg {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) (x : V) : 0 ≤ μ x :=
  (hμ.pos x).le

/-- Normalized Dirac mass $\delta_p : V \to \mathbb{R}$ centered at `p : V` with respect to `μ`,
taking value $(\mu(p))^{-1}$ at `p` and `0` elsewhere so that $\int_V u \delta_p \, d\mu = u(p)$. -/
@[expose] noncomputable def muDirac (μ : V → ℝ) (p x : V) : ℝ := by
  classical exact if x = p then (μ p)⁻¹ else 0

lemma muDirac_def (μ : V → ℝ) (p x : V) :
    muDirac μ p x = (by classical exact if x = p then (μ p)⁻¹ else 0) := rfl

@[simp, grind =]
lemma muDirac_self (μ : V → ℝ) (p : V) : muDirac μ p p = (μ p)⁻¹ := by rw [muDirac_def]; simp

@[simp, grind =]
lemma muDirac_of_ne (μ : V → ℝ) {p x : V} (h : x ≠ p) : muDirac μ p x = 0 := by
  rw [muDirac_def]; simp [h]

/-- `muDirac μ p` is nonnegative whenever `0 ≤ μ p`. -/
theorem muDirac_nonneg {μ : V → ℝ} {p : V} (hμ : 0 ≤ μ p) (x : V) : 0 ≤ muDirac μ p x := by
  by_cases h : x = p
  · subst h; rw [muDirac_self]; exact inv_nonneg.mpr hμ
  · rw [muDirac_of_ne μ h]

end MeasureAndDirac

section FiniteIntegral

variable {V : Type*} [Fintype V]

/-- Total vertex volume $|V| = \sum_{x \in V} \mu(x)$ of a finite vertex type `V` under `μ`. -/
@[expose] def graphVolume (μ : V → ℝ) : ℝ := ∑ x : V, μ x

lemma graphVolume_def (μ : V → ℝ) : graphVolume μ = ∑ x : V, μ x := rfl

/-- `graphVolume μ` is nonnegative when `μ` is a positive vertex measure. -/
theorem graphVolume_nonneg {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) : 0 ≤ graphVolume μ :=
  Finset.sum_nonneg fun x _ ↦ hμ.nonneg x

/-- On a nonempty finite vertex set with strictly positive measure `μ`, `graphVolume μ > 0`. -/
theorem graphVolume_pos [Nonempty V] {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) :
    0 < graphVolume μ :=
  Finset.sum_pos (fun x _ ↦ hμ.pos x) Finset.univ_nonempty

/-- Discrete vertex integral $\int_V u \, d\mu = \sum_{x \in V} \mu(x) u(x)$ on a finite vertex
type `V`. -/
@[expose] def muIntegral (μ : V → ℝ) (u : V → ℝ) : ℝ := ∑ x : V, μ x * u x

lemma muIntegral_def (μ : V → ℝ) (u : V → ℝ) : muIntegral μ u = ∑ x : V, μ x * u x := rfl

@[simp, grind =]
lemma muIntegral_zero (μ : V → ℝ) : muIntegral μ 0 = 0 := by simp [muIntegral_def]

@[simp, grind =]
lemma muIntegral_add (μ : V → ℝ) (u v : V → ℝ) :
    muIntegral μ (u + v) = muIntegral μ u + muIntegral μ v := by
  simp only [muIntegral_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma muIntegral_fun_add (μ : V → ℝ) (u v : V → ℝ) :
    muIntegral μ (fun x ↦ u x + v x) = muIntegral μ u + muIntegral μ v :=
  muIntegral_add μ u v

@[simp, grind =]
lemma muIntegral_neg (μ : V → ℝ) (u : V → ℝ) : muIntegral μ (-u) = -muIntegral μ u := by
  simp only [muIntegral_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma muIntegral_fun_neg (μ : V → ℝ) (u : V → ℝ) :
    muIntegral μ (fun x ↦ -u x) = -muIntegral μ u :=
  muIntegral_neg μ u

@[simp, grind =]
lemma muIntegral_sub (μ : V → ℝ) (u v : V → ℝ) :
    muIntegral μ (u - v) = muIntegral μ u - muIntegral μ v := by
  simp only [muIntegral_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma muIntegral_fun_sub (μ : V → ℝ) (u v : V → ℝ) :
    muIntegral μ (fun x ↦ u x - v x) = muIntegral μ u - muIntegral μ v :=
  muIntegral_sub μ u v

@[simp, grind =]
lemma muIntegral_smul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    muIntegral μ (c • u) = c * muIntegral μ u := by
  simp only [muIntegral_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
lemma muIntegral_const_mul (μ : V → ℝ) (c : ℝ) (u : V → ℝ) :
    muIntegral μ (fun x ↦ c * u x) = c * muIntegral μ u :=
  muIntegral_smul μ c u

@[simp]
lemma muIntegral_mul_const (μ : V → ℝ) (u : V → ℝ) (c : ℝ) :
    muIntegral μ (fun x ↦ u x * c) = muIntegral μ u * c := by
  simp only [muIntegral_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
lemma muIntegral_const (μ : V → ℝ) (c : ℝ) : muIntegral μ (fun _ ↦ c) = c * graphVolume μ := by
  rw [muIntegral_def, graphVolume_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Linearity of `muIntegral` across a finite sum of functions. -/
theorem muIntegral_sum {ι : Type*} (μ : V → ℝ) (s : Finset ι) (f : ι → V → ℝ) :
    muIntegral μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, muIntegral μ (f i) := by
  simp only [muIntegral_def, Finset.mul_sum]; exact Finset.sum_comm

/-- Monotonicity of `muIntegral μ` under a positive vertex measure `μ`. -/
theorem muIntegral_mono {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) {u v : V → ℝ}
    (huv : ∀ x, u x ≤ v x) : muIntegral μ u ≤ muIntegral μ v :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (huv x) (hμ.nonneg x)

/-- Nonnegativity of `muIntegral μ u` for a nonnegative function `u` under
`IsPosVertexMeasure μ`. -/
theorem muIntegral_nonneg {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) {u : V → ℝ}
    (hu : ∀ x, 0 ≤ u x) : 0 ≤ muIntegral μ u :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ.nonneg x) (hu x)

/-- Strict positivity of `muIntegral μ u` on a nonempty vertex set when `u` is pointwise strictly
positive. -/
theorem muIntegral_pos_of_forall_pos [Nonempty V] {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    {u : V → ℝ} (hu : ∀ x, 0 < u x) : 0 < muIntegral μ u :=
  Finset.sum_pos (fun x _ ↦ mul_pos (hμ.pos x) (hu x)) Finset.univ_nonempty

/-- A nonnegative function whose `μ`-integral vanishes on a positive measure space is identically
zero. -/
theorem eq_zero_of_muIntegral_eq_zero {μ : V → ℝ} (hμ : IsPosVertexMeasure μ) {u : V → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hint : muIntegral μ u = 0) (x : V) : u x = 0 := by
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ ↦ mul_nonneg (hμ.nonneg y) (hu y))).mp hint x (Finset.mem_univ x)
  exact (mul_eq_zero.mp hall).resolve_left (hμ.ne' x)

/-- Sifting property $\int_V u \delta_p \, d\mu = u(p)$ of `muDirac` when `0 < μ p`. -/
theorem muIntegral_mul_muDirac {μ : V → ℝ} {p : V} (hμ : 0 < μ p) (u : V → ℝ) :
    muIntegral μ (fun x ↦ u x * muDirac μ p x) = u p := by
  classical
  rw [muIntegral_def, Finset.sum_eq_single p]
  · rw [muDirac_self, mul_left_comm, mul_inv_cancel₀ hμ.ne', mul_one]
  · intro x _ hxp; rw [muDirac_of_ne μ hxp, mul_zero, mul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Left-multiplied sifting property $\int_V \delta_p u \, d\mu = u(p)$ when `0 < μ p`. -/
theorem muIntegral_muDirac_mul {μ : V → ℝ} {p : V} (hμ : 0 < μ p) (u : V → ℝ) :
    muIntegral μ (fun x ↦ muDirac μ p x * u x) = u p := by
  simpa only [mul_comm] using muIntegral_mul_muDirac hμ u

/-- Unit mass normalization $\int_V \delta_p \, d\mu = 1$ of `muDirac` when `0 < μ p`. -/
theorem muIntegral_muDirac {μ : V → ℝ} {p : V} (hμ : 0 < μ p) :
    muIntegral μ (muDirac μ p) = 1 := by
  simpa using muIntegral_mul_muDirac hμ (fun _ ↦ 1)

end FiniteIntegral

/-! ### Analyst's Laplacian, Carré du Champ, and Gradient Length -/

section DifferentialOperators

variable {V : Type*} [Fintype V]

/-- The analyst's weighted graph Laplacian
$(\Delta u)(x) = \frac{1}{\mu(x)} \sum_{y \sim x} w_{y x} (u(y) - u(x))$ on a finite simple
graph `G`. -/
@[expose] noncomputable def muLaplacian (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (x : V) : ℝ :=
  (1 / μ x) * ∑ y : V, (by classical exact if G.Adj y x then w y x * (u y - u x) else 0)

lemma muLaplacian_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (u : V → ℝ) (x : V) :
    muLaplacian G μ w u x =
      (1 / μ x) * ∑ y : V, (by classical exact if G.Adj y x then w y x * (u y - u x) else 0) :=
  rfl

@[simp, grind =]
lemma muLaplacian_zero (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (x : V) :
    muLaplacian G μ w 0 x = 0 := by classical simp [muLaplacian_def]

@[simp]
lemma muLaplacian_const (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (c : ℝ) (x : V) :
    muLaplacian G μ w (fun _ ↦ c) x = 0 := by classical simp [muLaplacian_def]

/-- Additivity of `muLaplacian` in `u`. -/
theorem muLaplacian_add (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v : V → ℝ) (x : V) :
    muLaplacian G μ w (u + v) x = muLaplacian G μ w u x + muLaplacian G μ w v x := by
  classical
  simp only [muLaplacian_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Scalar homogeneity of `muLaplacian` in `u`. -/
theorem muLaplacian_smul (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (c : ℝ) (u : V → ℝ) (x : V) :
    muLaplacian G μ w (c • u) x = c * muLaplacian G μ w u x := by
  classical
  simp only [muLaplacian_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Negation equivariance of `muLaplacian`. -/
theorem muLaplacian_neg (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (x : V) :
    muLaplacian G μ w (-u) x = -muLaplacian G μ w u x := by
  simpa using muLaplacian_smul G μ w (-1) u x

/-- Subtraction linearity of `muLaplacian`. -/
theorem muLaplacian_sub (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v : V → ℝ) (x : V) :
    muLaplacian G μ w (u - v) x = muLaplacian G μ w u x - muLaplacian G μ w v x := by
  rw [sub_eq_add_neg, muLaplacian_add, muLaplacian_neg, sub_eq_add_neg]

/-- Adding a constant to `u` leaves `muLaplacian` unchanged. -/
@[simp]
theorem muLaplacian_add_const (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (c : ℝ) (x : V) :
    muLaplacian G μ w (fun y ↦ u y + c) x = muLaplacian G μ w u x := by
  change muLaplacian G μ w (u + fun _ ↦ c) x = _
  rw [muLaplacian_add, muLaplacian_const, add_zero]

/-- On a locally finite graph with positive vertex measure `μ` and positive symmetric edge weight
`w`, the analyst's Laplacian `muLaplacian G μ w` equals `-G.formalWeightedLaplacian √μ w`. -/
theorem muLaplacian_eq_neg_formalWeightedLaplacian (G : SimpleGraph V) [G.LocallyFinite]
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    (u : V → ℝ) (x : V) :
    muLaplacian G μ w u x =
      -G.formalWeightedLaplacian (fun z ↦ Real.sqrt (μ z)) w u x := by
  classical
  rw [muLaplacian_def, formalWeightedLaplacian_def, Real.sq_sqrt (hμ.nonneg x)]
  have hsum : ∑ y ∈ G.neighborFinset x, w x y * (u x - u y) =
      -∑ y : V, if G.Adj y x then w y x * (u y - u x) else 0 := by
    rw [← Finset.sum_neg_distrib]
    have hfilt : G.neighborFinset x = Finset.univ.filter (fun y ↦ G.Adj y x) := by
      ext y; simp [G.mem_neighborFinset, G.adj_comm]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · rw [hw.symm x y]; ring
    · ring
  rw [hsum]; ring

/-- The discrete bilinear gradient form (carré du champ)
$\Gamma(u, v)(x) = \frac{1}{2 \mu(x)} \sum_{y \sim x} w_{x y} (u(y) - u(x))(v(y) - v(x))$. -/
@[expose] noncomputable def carreDuChamp (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v : V → ℝ) (x : V) : ℝ :=
  (1 / (2 * μ x)) *
    ∑ y : V, (by classical exact if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0)

lemma carreDuChamp_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v : V → ℝ) (x : V) :
    carreDuChamp G μ w u v x = (1 / (2 * μ x)) * ∑ y : V,
      (by classical exact if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0) :=
  rfl

/-- Symmetry $\Gamma(u, v)(x) = \Gamma(v, u)(x)$ of `carreDuChamp`. -/
theorem carreDuChamp_comm (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v : V → ℝ) (x : V) :
    carreDuChamp G μ w u v x = carreDuChamp G μ w v u x := by
  classical
  simp only [carreDuChamp_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

@[simp, grind =]
lemma carreDuChamp_zero_left (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (v : V → ℝ) (x : V) : carreDuChamp G μ w 0 v x = 0 := by classical simp [carreDuChamp_def]

@[simp, grind =]
lemma carreDuChamp_zero_right (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (x : V) : carreDuChamp G μ w u 0 x = 0 := by
  rw [carreDuChamp_comm, carreDuChamp_zero_left]

@[simp]
lemma carreDuChamp_const_left (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (c : ℝ) (v : V → ℝ) (x : V) : carreDuChamp G μ w (fun _ ↦ c) v x = 0 := by
  classical simp [carreDuChamp_def]

@[simp]
lemma carreDuChamp_const_right (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (c : ℝ) (x : V) : carreDuChamp G μ w u (fun _ ↦ c) x = 0 := by
  rw [carreDuChamp_comm, carreDuChamp_const_left]

/-- Left additivity of `carreDuChamp`. -/
theorem carreDuChamp_add_left (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u₁ u₂ v : V → ℝ) (x : V) :
    carreDuChamp G μ w (u₁ + u₂) v x =
      carreDuChamp G μ w u₁ v x + carreDuChamp G μ w u₂ v x := by
  classical
  simp only [carreDuChamp_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Right additivity of `carreDuChamp`. -/
theorem carreDuChamp_add_right (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v₁ v₂ : V → ℝ) (x : V) :
    carreDuChamp G μ w u (v₁ + v₂) x =
      carreDuChamp G μ w u v₁ x + carreDuChamp G μ w u v₂ x := by
  rw [carreDuChamp_comm, carreDuChamp_add_left, carreDuChamp_comm G μ w v₁,
    carreDuChamp_comm G μ w v₂]

/-- Left scalar homogeneity of `carreDuChamp`. -/
theorem carreDuChamp_smul_left (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (c : ℝ) (u v : V → ℝ) (x : V) :
    carreDuChamp G μ w (c • u) v x = c * carreDuChamp G μ w u v x := by
  classical
  simp only [carreDuChamp_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Right scalar homogeneity of `carreDuChamp`. -/
theorem carreDuChamp_smul_right (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (c : ℝ) (u v : V → ℝ) (x : V) :
    carreDuChamp G μ w u (c • v) x = c * carreDuChamp G μ w u v x := by
  rw [carreDuChamp_comm, carreDuChamp_smul_left, carreDuChamp_comm]

/-- Left negation equivariance of `carreDuChamp`. -/
theorem carreDuChamp_neg_left (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v : V → ℝ) (x : V) : carreDuChamp G μ w (-u) v x = -carreDuChamp G μ w u v x := by
  simpa using carreDuChamp_smul_left G μ w (-1) u v x

/-- Right negation equivariance of `carreDuChamp`. -/
theorem carreDuChamp_neg_right (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v : V → ℝ) (x : V) : carreDuChamp G μ w u (-v) x = -carreDuChamp G μ w u v x := by
  simpa using carreDuChamp_smul_right G μ w (-1) u v x

/-- Left subtraction linearity of `carreDuChamp`. -/
theorem carreDuChamp_sub_left (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u₁ u₂ v : V → ℝ) (x : V) :
    carreDuChamp G μ w (u₁ - u₂) v x =
      carreDuChamp G μ w u₁ v x - carreDuChamp G μ w u₂ v x := by
  rw [sub_eq_add_neg, carreDuChamp_add_left, carreDuChamp_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `carreDuChamp`. -/
theorem carreDuChamp_sub_right (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v₁ v₂ : V → ℝ) (x : V) :
    carreDuChamp G μ w u (v₁ - v₂) x =
      carreDuChamp G μ w u v₁ x - carreDuChamp G μ w u v₂ x := by
  rw [sub_eq_add_neg, carreDuChamp_add_right, carreDuChamp_neg_right, sub_eq_add_neg]

/-- Shift invariance of `carreDuChamp` under adding a constant to the left argument. -/
@[simp]
theorem carreDuChamp_add_const_left (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (c : ℝ) (v : V → ℝ) (x : V) :
    carreDuChamp G μ w (fun y ↦ u y + c) v x = carreDuChamp G μ w u v x := by
  change carreDuChamp G μ w (u + fun _ ↦ c) v x = _
  rw [carreDuChamp_add_left, carreDuChamp_const_left, add_zero]

/-- Shift invariance of `carreDuChamp` under adding a constant to the right argument. -/
@[simp]
theorem carreDuChamp_add_const_right (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u v : V → ℝ) (c : ℝ) (x : V) :
    carreDuChamp G μ w u (fun y ↦ v y + c) x = carreDuChamp G μ w u v x := by
  change carreDuChamp G μ w u (v + fun _ ↦ c) x = _
  rw [carreDuChamp_add_right, carreDuChamp_const_right, add_zero]

/-- Pointwise nonnegativity $\Gamma(u, u)(x) \ge 0$ under positive vertex measure and edge
weights. -/
theorem carreDuChamp_self_nonneg (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ}
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) (u : V → ℝ) (x : V) :
    0 ≤ carreDuChamp G μ w u u x := by
  classical
  rw [carreDuChamp_def]
  refine mul_nonneg (by positivity [hμ.pos x]) (Finset.sum_nonneg fun y _ ↦ ?_)
  split_ifs with hadj
  · rw [mul_assoc]; exact mul_nonneg (hw.nonneg hadj) (mul_self_nonneg (u y - u x))
  · exact le_rfl

/-- Length of the discrete gradient $|\nabla u|(x) = \sqrt{\Gamma(u, u)(x)}$ at vertex `x`. -/
@[expose] noncomputable def gradLength (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (x : V) : ℝ :=
  Real.sqrt (carreDuChamp G μ w u u x)

lemma gradLength_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (u : V → ℝ) (x : V) :
    gradLength G μ w u x = Real.sqrt (carreDuChamp G μ w u u x) := rfl

/-- Pointwise nonnegativity $|\nabla u|(x) \ge 0$ of `gradLength`. -/
theorem gradLength_nonneg (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (x : V) : 0 ≤ gradLength G μ w u x :=
  Real.sqrt_nonneg _

@[simp, grind =]
lemma gradLength_zero (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (x : V) :
    gradLength G μ w 0 x = 0 := by simp [gradLength_def]

@[simp]
lemma gradLength_const (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (c : ℝ) (x : V) :
    gradLength G μ w (fun _ ↦ c) x = 0 := by simp [gradLength_def]

/-- Shift invariance $|\nabla(u + c)|(x) = |\nabla u|(x)$ of `gradLength`. -/
@[simp]
theorem gradLength_add_const (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (c : ℝ) (x : V) :
    gradLength G μ w (fun y ↦ u y + c) x = gradLength G μ w u x := by
  simp [gradLength_def]

/-- Squared gradient length identity $|\nabla u|(x)^2 = \Gamma(u, u)(x)$ under positive vertex
measure and edge weights. -/
theorem gradLength_sq (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ}
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) (u : V → ℝ) (x : V) :
    gradLength G μ w u x ^ 2 = carreDuChamp G μ w u u x :=
  Real.sq_sqrt (carreDuChamp_self_nonneg G hμ hw u x)

/-- Scalar homogeneity $|\nabla(c \cdot u)|(x) = |c| \, |\nabla u|(x)$ of `gradLength`. -/
theorem gradLength_smul (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (c : ℝ) (u : V → ℝ) (x : V) :
    gradLength G μ w (c • u) x = |c| * gradLength G μ w u x := by
  rw [gradLength_def, gradLength_def, carreDuChamp_smul_left, carreDuChamp_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Negation invariance $|\nabla(-u)|(x) = |\nabla u|(x)$ of `gradLength`. -/
@[simp]
theorem gradLength_neg (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (u : V → ℝ) (x : V) : gradLength G μ w (-u) x = gradLength G μ w u x := by
  simpa using gradLength_smul G μ w (-1) u x

end DifferentialOperators

/-! ### Zero-Mean Subspace Decomposition -/

section ZeroMeanSubspace

variable {V : Type*} [Fintype V]

/-- The zero-mean subspace $H^0(V) = \{v : V \to \mathbb{R} \mid \int_V v \, d\mu = 0\}$. -/
@[expose] def zeroMeanSubspace (μ : V → ℝ) : Submodule ℝ (V → ℝ) where
  carrier := {v : V → ℝ | muIntegral μ v = 0}
  zero_mem' := muIntegral_zero μ
  add_mem' {u v} hu hv := by
    change muIntegral μ (u + v) = 0; rw [muIntegral_add, hu, hv, add_zero]
  smul_mem' c {u} hu := by
    change muIntegral μ (c • u) = 0; rw [muIntegral_smul, hu, mul_zero]

@[simp, grind =]
lemma mem_zeroMeanSubspace_iff {μ : V → ℝ} {v : V → ℝ} :
    v ∈ zeroMeanSubspace μ ↔ muIntegral μ v = 0 := Iff.rfl

/-- Canonical projection $f \mapsto f - \frac{1}{|V|} \int_V f \, d\mu$ onto the zero-mean
subspace `zeroMeanSubspace μ`. -/
@[expose] noncomputable def zeroMeanProj (μ : V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  f x - muIntegral μ f / graphVolume μ

lemma zeroMeanProj_def (μ : V → ℝ) (f : V → ℝ) :
    zeroMeanProj μ f = fun x ↦ f x - muIntegral μ f / graphVolume μ := rfl

@[simp, grind =]
lemma zeroMeanProj_apply (μ : V → ℝ) (f : V → ℝ) (x : V) :
    zeroMeanProj μ f x = f x - muIntegral μ f / graphVolume μ := rfl

/-- The projection `zeroMeanProj μ f` has zero `μ`-integral on a nonempty positive measure
space. -/
theorem muIntegral_zeroMeanProj [Nonempty V] {μ : V → ℝ} (hμ : IsPosVertexMeasure μ)
    (f : V → ℝ) : muIntegral μ (zeroMeanProj μ f) = 0 := by
  have hvol : graphVolume μ ≠ 0 := (graphVolume_pos hμ).ne'
  rw [zeroMeanProj_def, muIntegral_fun_sub, muIntegral_const, div_mul_cancel₀ _ hvol, sub_self]

/-- `zeroMeanProj μ f` belongs to `zeroMeanSubspace μ` on a nonempty positive measure space. -/
theorem zeroMeanProj_mem_zeroMeanSubspace [Nonempty V] {μ : V → ℝ}
    (hμ : IsPosVertexMeasure μ) (f : V → ℝ) : zeroMeanProj μ f ∈ zeroMeanSubspace μ :=
  muIntegral_zeroMeanProj hμ f

/-- Additive splitting $f = \bar{f} + (f - \bar{f})$ of `f` into its `μ`-mean and
`zeroMeanProj μ f`. -/
theorem const_add_zeroMeanProj (μ : V → ℝ) (f : V → ℝ) :
    (fun _ ↦ muIntegral μ f / graphVolume μ) + zeroMeanProj μ f = f := by
  ext x; simp [zeroMeanProj_apply]

/-- Every function `f : V → ℝ` on a nonempty positive vertex measure space admits a unique
decomposition `f = (fun _ ↦ c) + g` into a constant `c : ℝ` and `g ∈ zeroMeanSubspace μ`. -/
theorem existsUnique_const_add_mem_zeroMeanSubspace [Nonempty V] {μ : V → ℝ}
    (hμ : IsPosVertexMeasure μ) (f : V → ℝ) :
    ∃! p : ℝ × (V → ℝ), p.2 ∈ zeroMeanSubspace μ ∧ (fun _ ↦ p.1) + p.2 = f := by
  have hvol : graphVolume μ ≠ 0 := (graphVolume_pos hμ).ne'
  refine ⟨⟨muIntegral μ f / graphVolume μ, zeroMeanProj μ f⟩,
    ⟨zeroMeanProj_mem_zeroMeanSubspace hμ f, const_add_zeroMeanProj μ f⟩, ?_⟩
  rintro ⟨c, g⟩ ⟨hg, hfg⟩
  have hf_int : muIntegral μ f = c * graphVolume μ := by
    rw [← hfg, muIntegral_add, muIntegral_const, mem_zeroMeanSubspace_iff.mp hg, add_zero]
  have hc : c = muIntegral μ f / graphVolume μ := by
    rw [hf_int, mul_div_cancel_right₀ c hvol]
  refine Prod.ext hc (funext fun x ↦ ?_)
  have hx := congrFun hfg x
  simp only [Pi.add_apply] at hx
  dsimp only
  rw [zeroMeanProj_apply, ← hc]; linarith

end ZeroMeanSubspace

/-! ### Green's Identities, Connectedness Kernel, Maximum Principles, and Poisson Solver -/

section GreenAndPoisson

variable {V : Type*} [Fintype V]

/-- **Discrete Green's first identity** (left Laplacian form):
$\int_V \Gamma(u, v) \, d\mu = -\int_V (\Delta u) v \, d\mu$ under positive vertex measure and
positive symmetric edge weights. -/
theorem muIntegral_carreDuChamp_eq_neg_muIntegral_muLaplacian_mul (G : SimpleGraph V)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    (u v : V → ℝ) :
    muIntegral μ (carreDuChamp G μ w u v) =
      -muIntegral μ (fun x ↦ muLaplacian G μ w u x * v x) := by
  classical
  have hL : muIntegral μ (carreDuChamp G μ w u v) = (1 / 2) * ∑ x : V, ∑ y : V,
      if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0 := by
    rw [muIntegral_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [carreDuChamp_def, ← mul_assoc]; congr 1
    have hx := hμ.ne' x; field_simp [hx]
  have hR : muIntegral μ (fun x ↦ muLaplacian G μ w u x * v x) =
      ∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * v x else 0 := by
    rw [muIntegral_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [muLaplacian_def, ← mul_assoc, ← mul_assoc, mul_one_div_cancel (hμ.ne' x), one_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [G.adj_comm]
    split_ifs
    · rw [hw.symm y x]
    · ring
  have hswap : (∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * v x else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u x - u y) * v y else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [G.adj_comm]
    split_ifs
    · rw [hw.symm y x]
    · rfl
  have hdouble : 2 * (∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * v x else 0) =
      -∑ x : V, ∑ y : V, if G.Adj x y then w x y * (u y - u x) * (v y - v x) else 0 := by
    rw [two_mul]; nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hL, hR]; linarith

/-- **Discrete Green's first identity** (right Laplacian form):
$\int_V \Gamma(u, v) \, d\mu = -\int_V u (\Delta v) \, d\mu$ under positive vertex measure and
positive symmetric edge weights. -/
theorem muIntegral_carreDuChamp_eq_neg_muIntegral_mul_muLaplacian (G : SimpleGraph V)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    (u v : V → ℝ) :
    muIntegral μ (carreDuChamp G μ w u v) =
      -muIntegral μ (fun x ↦ u x * muLaplacian G μ w v x) := by
  have hcomm : carreDuChamp G μ w u v = carreDuChamp G μ w v u :=
    funext (carreDuChamp_comm G μ w u v)
  rw [hcomm, muIntegral_carreDuChamp_eq_neg_muIntegral_muLaplacian_mul G hμ hw v u]
  congr 2; ext x; exact mul_comm _ _

/-- **Discrete Green's second identity** (self-adjointness of `muLaplacian` with respect to
`muIntegral`): $\int_V (\Delta u) v \, d\mu = \int_V u (\Delta v) \, d\mu$. -/
theorem muIntegral_muLaplacian_mul_eq_symm (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ}
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) (u v : V → ℝ) :
    muIntegral μ (fun x ↦ muLaplacian G μ w u x * v x) =
      muIntegral μ (fun x ↦ u x * muLaplacian G μ w v x) := by
  linarith [muIntegral_carreDuChamp_eq_neg_muIntegral_muLaplacian_mul G hμ hw u v,
    muIntegral_carreDuChamp_eq_neg_muIntegral_mul_muLaplacian G hμ hw u v]

/-- Energy identity $\int_V |\nabla u|^2 \, d\mu = -\int_V u (\Delta u) \, d\mu$. -/
theorem muIntegral_gradLength_sq_eq_neg_muIntegral_mul_muLaplacian (G : SimpleGraph V)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    (u : V → ℝ) :
    muIntegral μ (fun x ↦ gradLength G μ w u x ^ 2) =
      -muIntegral μ (fun x ↦ u x * muLaplacian G μ w u x) := by
  rw [funext (gradLength_sq G hμ hw u)]
  exact muIntegral_carreDuChamp_eq_neg_muIntegral_mul_muLaplacian G hμ hw u u

/-- Divergence theorem $\int_V \Delta u \, d\mu = 0$ on a finite weighted graph. -/
theorem muIntegral_muLaplacian_eq_zero (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ}
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) (u : V → ℝ) :
    muIntegral μ (muLaplacian G μ w u) = 0 := by
  have h := muIntegral_carreDuChamp_eq_neg_muIntegral_muLaplacian_mul G hμ hw u (fun _ ↦ 1)
  have hzero : carreDuChamp G μ w u (fun _ ↦ 1) = 0 :=
    funext (carreDuChamp_const_right G μ w u 1)
  have hmul : (fun x ↦ muLaplacian G μ w u x * 1) = muLaplacian G μ w u :=
    funext fun _ ↦ mul_one _
  rw [hzero, muIntegral_zero, hmul] at h; linarith

omit [Fintype V] in
private lemma eq_of_connected_of_adj_eq {G : SimpleGraph V} (hG : G.Connected) {u : V → ℝ}
    (hadj : ∀ ⦃x y : V⦄, G.Adj x y → u x = u y) (x y : V) : u x = u y := by
  obtain ⟨p⟩ := hG x y
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj h).trans ih

/-- On a connected finite graph with positive vertex measure and positive symmetric edge weights,
$\int_V \Gamma(u, u) \, d\mu = 0$ if and only if `u` is constant. -/
theorem muIntegral_carreDuChamp_self_eq_zero_iff_exists_const (G : SimpleGraph V)
    (hG : G.Connected) {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    (hw : G.IsPosEdgeWeight w) (u : V → ℝ) :
    muIntegral μ (carreDuChamp G μ w u u) = 0 ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  classical
  constructor
  · intro hint
    have hpt : ∀ x : V, carreDuChamp G μ w u u x = 0 :=
      eq_zero_of_muIntegral_eq_zero hμ (carreDuChamp_self_nonneg G hμ hw u) hint
    have hadj_eq : ∀ ⦃x y : V⦄, G.Adj x y → u x = u y := by
      intro x y hadj
      have hx := hpt x; rw [carreDuChamp_def] at hx
      have hfac : 1 / (2 * μ x) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero (hμ.ne' x))
      have hsum : (∑ z : V, if G.Adj x z then w x z * (u z - u x) * (u z - u x) else 0) = 0 :=
        (mul_eq_zero.mp hx).resolve_left hfac
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
        split_ifs with hxz
        · rw [mul_assoc]; exact mul_nonneg (hw.nonneg hxz) (mul_self_nonneg _)
        · exact le_rfl).mp hsum y (Finset.mem_univ y)
      simp only [hadj, ↓reduceIte, mul_assoc] at hterm
      have hsq : (u y - u x) * (u y - u x) = 0 :=
        (mul_eq_zero.mp hterm).resolve_left (hw.pos hadj).ne'
      linarith [mul_self_eq_zero.mp hsq]
    obtain ⟨x₀⟩ := hG.nonempty
    exact ⟨u x₀, funext fun x ↦ eq_of_connected_of_adj_eq hG hadj_eq x x₀⟩
  · rintro ⟨c, rfl⟩
    have h0 : carreDuChamp G μ w (fun _ ↦ c) (fun _ ↦ c) = 0 :=
      funext (carreDuChamp_const_left G μ w c _)
    rw [h0, muIntegral_zero]

/-- On a connected finite graph with positive vertex measure and positive symmetric edge weights,
`muLaplacian G μ w u` vanishes identically if and only if `u` is constant. -/
theorem muLaplacian_eq_zero_iff_exists_const (G : SimpleGraph V) (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    (u : V → ℝ) : (∀ x, muLaplacian G μ w u x = 0) ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  constructor
  · intro hlap
    apply (muIntegral_carreDuChamp_self_eq_zero_iff_exists_const G hG hμ hw u).mp
    rw [muIntegral_carreDuChamp_eq_neg_muIntegral_muLaplacian_mul G hμ hw u u]
    have h0 : (fun x ↦ muLaplacian G μ w u x * u x) = 0 :=
      funext fun x ↦ by rw [hlap x, zero_mul]; rfl
    rw [h0, muIntegral_zero, neg_zero]
  · rintro ⟨c, rfl⟩ x; exact muLaplacian_const G μ w c x

/-- **Discrete maximum principle at a maximizer**: if `x₀` maximizes `u` on `V`, then
`muLaplacian G μ w u x₀ ≤ 0` under positive vertex measure and edge weights. -/
theorem muLaplacian_nonpos_of_forall_le (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ}
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) {u : V → ℝ} {x₀ : V}
    (hx₀ : ∀ y, u y ≤ u x₀) : muLaplacian G μ w u x₀ ≤ 0 := by
  classical
  rw [muLaplacian_def]
  refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (hμ.nonneg x₀))
    (Finset.sum_nonpos fun y _ ↦ ?_)
  split_ifs with hadj
  · exact mul_nonpos_of_nonneg_of_nonpos (hw.nonneg hadj) (sub_nonpos.mpr (hx₀ y))
  · exact le_rfl

/-- **Discrete minimum principle at a minimizer**: if `x₀` minimizes `u` on `V`, then
`0 ≤ muLaplacian G μ w u x₀` under positive vertex measure and edge weights. -/
theorem muLaplacian_nonneg_of_forall_ge (G : SimpleGraph V) {μ : V → ℝ} {w : V → V → ℝ}
    (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w) {u : V → ℝ} {x₀ : V}
    (hx₀ : ∀ y, u x₀ ≤ u y) : 0 ≤ muLaplacian G μ w u x₀ := by
  have h := muLaplacian_nonpos_of_forall_le G hμ hw (u := -u) (x₀ := x₀) fun y ↦ neg_le_neg (hx₀ y)
  rw [muLaplacian_neg] at h; linarith

/-- One-step propagation at a global maximizer `x₀`: if `∀ y, u y ≤ u x₀` and
`0 ≤ muLaplacian G μ w u x₀`, then `u` equals `u x₀` on every neighbor of `x₀`. -/
theorem eq_of_adj_of_forall_le_of_muLaplacian_nonneg (G : SimpleGraph V) {μ : V → ℝ}
    {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {u : V → ℝ} {x₀ : V} (hx₀ : ∀ y, u y ≤ u x₀) (hlap : 0 ≤ muLaplacian G μ w u x₀)
    {y : V} (hadj : G.Adj x₀ y) : u y = u x₀ := by
  classical
  have h0 : muLaplacian G μ w u x₀ = 0 :=
    le_antisymm (muLaplacian_nonpos_of_forall_le G hμ hw hx₀) hlap
  rw [muLaplacian_def] at h0
  have hsum : (∑ z : V, if G.Adj z x₀ then w z x₀ * (u z - u x₀) else 0) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hμ.ne' x₀))
  have hneg : (∑ z : V, if G.Adj z x₀ then -(w z x₀ * (u z - u x₀)) else 0) = 0 := by
    have hrew : (∑ z : V, if G.Adj z x₀ then -(w z x₀ * (u z - u x₀)) else 0) =
        -∑ z : V, if G.Adj z x₀ then w z x₀ * (u z - u x₀) else 0 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hrew, hsum, neg_zero]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
    split_ifs with hzx
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw.nonneg hzx) (sub_nonpos.mpr (hx₀ z)))
    · exact le_rfl).mp hneg y (Finset.mem_univ y)
  simp only [hadj.symm, ↓reduceIte, neg_eq_zero] at hterm
  linarith [(mul_eq_zero.mp hterm).resolve_left (hw.pos hadj.symm).ne']

/-- One-step propagation at a global maximizer `x₀` where `muLaplacian G μ w u x₀ = 0`: every
neighbor of `x₀` achieves the same maximum value `u x₀`. -/
theorem eq_of_adj_of_forall_le_of_muLaplacian_eq_zero (G : SimpleGraph V) {μ : V → ℝ}
    {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {u : V → ℝ} {x₀ : V} (hx₀ : ∀ y, u y ≤ u x₀) (hlap : muLaplacian G μ w u x₀ = 0)
    {y : V} (hadj : G.Adj x₀ y) : u y = u x₀ :=
  eq_of_adj_of_forall_le_of_muLaplacian_nonneg G hμ hw hx₀ hlap.symm.le hadj

/-- **Discrete strong maximum principle**: on a connected finite graph, if a subharmonic function
(`∀ x, 0 ≤ muLaplacian G μ w u x`) attains a global maximum at `x₀`, then it is constant. -/
theorem eq_of_forall_le_of_muLaplacian_nonneg (G : SimpleGraph V) (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {u : V → ℝ} {x₀ : V} (hx₀ : ∀ y, u y ≤ u x₀) (hsub : ∀ x, 0 ≤ muLaplacian G μ w u x)
    (y : V) : u y = u x₀ := by
  obtain ⟨p⟩ := hG x₀ y
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    have hab : u b = u a :=
      eq_of_adj_of_forall_le_of_muLaplacian_nonneg G hμ hw hx₀ (hsub a) hadj
    exact (ih fun z ↦ (hx₀ z).trans_eq hab.symm).trans hab

/-- **Unique solvability of the discrete zero-mean Poisson equation**: on a connected finite graph
with positive symmetric edge weights and positive vertex measure, for every `f : V → ℝ` with
`muIntegral μ f = 0` there exists a unique `u : V → ℝ` satisfying `muLaplacian G μ w u = f` and
`muIntegral μ u = 0`. -/
theorem existsUnique_zeroMean_muLaplacian_eq (G : SimpleGraph V) (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hμ : IsPosVertexMeasure μ)
    {f : V → ℝ} (hf : muIntegral μ f = 0) :
    ∃! u : V → ℝ, (∀ x, muLaplacian G μ w u x = f x) ∧ muIntegral μ u = 0 := by
  have hne : Nonempty V := hG.nonempty
  have hvol : graphVolume μ ≠ 0 := (graphVolume_pos hμ).ne'
  let L : zeroMeanSubspace μ →ₗ[ℝ] zeroMeanSubspace μ :=
    { toFun := fun u ↦ ⟨muLaplacian G μ w u.1, muIntegral_muLaplacian_eq_zero G hμ hw u.1⟩
      map_add' := fun u v ↦ Subtype.ext (funext (muLaplacian_add G μ w u.1 v.1))
      map_smul' := fun c u ↦ Subtype.ext (funext (muLaplacian_smul G μ w c u.1)) }
  have hL_inj : Function.Injective L := by
    intro u v huv
    have hdiff : ∀ x, muLaplacian G μ w (u.1 - v.1) x = 0 := fun x ↦ by
      rw [muLaplacian_sub]
      have hx : muLaplacian G μ w u.1 x = muLaplacian G μ w v.1 x :=
        congrFun (congrArg Subtype.val huv) x
      linarith
    obtain ⟨c, hc⟩ := (muLaplacian_eq_zero_iff_exists_const G hG hμ hw (u.1 - v.1)).mp hdiff
    have hint : muIntegral μ (u.1 - v.1) = 0 := by
      rw [muIntegral_sub, mem_zeroMeanSubspace_iff.mp u.2, mem_zeroMeanSubspace_iff.mp v.2,
        sub_self]
    rw [hc, muIntegral_const] at hint
    have hc0 : c = 0 := (mul_eq_zero.mp hint).resolve_right hvol
    rw [hc0] at hc
    exact Subtype.ext (sub_eq_zero.mp hc)
  obtain ⟨u₀, hu₀⟩ := LinearMap.injective_iff_surjective.mp hL_inj ⟨f, hf⟩
  refine ⟨u₀.1, ⟨fun x ↦ congrFun (congrArg Subtype.val hu₀) x, u₀.2⟩, ?_⟩
  rintro u ⟨hlap, hu_int⟩
  have hLu : L ⟨u, hu_int⟩ = ⟨f, hf⟩ := Subtype.ext (funext hlap)
  exact congrArg Subtype.val (hL_inj (hLu.trans hu₀.symm))

/-- Canonical zero-mean Poisson solution operator assigning to `f : V → ℝ` the unique zero-mean
solution of $\Delta u = f$ when solvable, and `0` otherwise. -/
@[expose] noncomputable def poissonZeroMean (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (f : V → ℝ) : V → ℝ := by
  classical
  exact if h : ∃ u : V → ℝ, (∀ x, muLaplacian G μ w u x = f x) ∧ muIntegral μ u = 0
    then h.choose else 0

lemma poissonZeroMean_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ) (f : V → ℝ) :
    poissonZeroMean G μ w f = (by
      classical
      exact if h : ∃ u : V → ℝ, (∀ x, muLaplacian G μ w u x = f x) ∧ muIntegral μ u = 0
        then h.choose else 0) :=
  rfl

/-- `poissonZeroMean G μ w f` always has zero `μ`-integral. -/
@[simp]
theorem muIntegral_poissonZeroMean (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (f : V → ℝ) : muIntegral μ (poissonZeroMean G μ w f) = 0 := by
  classical
  rw [poissonZeroMean_def]
  split_ifs with h
  · exact h.choose_spec.2
  · exact muIntegral_zero μ

/-- `poissonZeroMean G μ w f` always belongs to `zeroMeanSubspace μ`. -/
theorem poissonZeroMean_mem_zeroMeanSubspace (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (f : V → ℝ) : poissonZeroMean G μ w f ∈ zeroMeanSubspace μ :=
  muIntegral_poissonZeroMean G μ w f

/-- Pointwise PDE specification $\Delta(\mathrm{poissonZeroMean}(f)) = f$ for zero-mean data `f`
on a connected finite weighted graph. -/
theorem muLaplacian_poissonZeroMean (G : SimpleGraph V) (hG : G.Connected) {μ : V → ℝ}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hμ : IsPosVertexMeasure μ)
    {f : V → ℝ} (hf : muIntegral μ f = 0) (x : V) :
    muLaplacian G μ w (poissonZeroMean G μ w f) x = f x := by
  classical
  have hex : ∃ u : V → ℝ, (∀ y, muLaplacian G μ w u y = f y) ∧ muIntegral μ u = 0 :=
    (existsUnique_zeroMean_muLaplacian_eq G hG hw hμ hf).exists
  rw [poissonZeroMean_def]; simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.1 x

/-- Uniqueness of `poissonZeroMean G μ w f`: any zero-mean function `u` solving
`∀ x, muLaplacian G μ w u x = f x` on a connected finite weighted graph equals
`poissonZeroMean G μ w f`. -/
theorem poissonZeroMean_unique (G : SimpleGraph V) (hG : G.Connected) {μ : V → ℝ}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hμ : IsPosVertexMeasure μ)
    {f u : V → ℝ} (hlap : ∀ x, muLaplacian G μ w u x = f x) (hu : muIntegral μ u = 0) :
    u = poissonZeroMean G μ w f := by
  have hf : muIntegral μ f = 0 := by
    rw [← funext hlap]; exact muIntegral_muLaplacian_eq_zero G hμ hw u
  exact (existsUnique_zeroMean_muLaplacian_eq G hG hw hμ hf).unique ⟨hlap, hu⟩
    ⟨muLaplacian_poissonZeroMean G hG hw hμ hf, muIntegral_poissonZeroMean G μ w f⟩

end GreenAndPoisson

end arxiv_2203_08747

end Papers
