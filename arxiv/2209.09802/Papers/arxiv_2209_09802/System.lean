module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Almaraz, Piotr Kalita, José A. Langa,
   Fernando Soler-Toscano, "Structural stability of invasion graphs for Lotka--Volterra
   systems", arXiv:2209.09802, https://arxiv.org/abs/2209.09802. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.LinearAlgebra.Matrix.VolterraLyapunov
public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lotka–Volterra Systems, Invariance, and Appendix C Matrix Stability

Formalizes the Lotka–Volterra differential system `(1)` (`arXiv:2209.09802v6`), its
orthant cones and face supports, principal submatrices and subvectors, coordinate
variation-of-constants invariance, and the matrix-stability and LCP hierarchy of Appendix C.

## Main declarations

- `nonnegCone`, `posCone`, `posConeOn`, `supportFinset`, `posCone_eq_interior_nonnegCone`:
  orthant cones $\overline{C}_+$, $C_+$, $C_+^J$, and strict support $J(x)$.
- `principalSubmatrix`, `subvector`, `orderedPrincipalSubmatrix`, `orderedSubvector`,
  `extendByZero`: community submatrices $A(J)$, subvectors $b(J)$, and zero-padding extension.
- `lvField`, `contDiff_lvField`, `lipschitzOnWith_lvField_closedBall`: the Lotka–Volterra vector
  field $F_i(u) = u_i (b_i + \sum_j a_{ij} u_j)$.
- `lv_coord_eq_mul_exp_integral`, `lv_supportFinset_eq`: exact integrating-factor representation
  and forward/backward sign and support invariance.
- Appendix C bridges (`appendixC_*`, including `appendixC_exists_hurwitz_not_dStable` and
  `appendixC_exists_dStable_not_vlStable`) re-exporting and connecting the paper's matrix
  stability hierarchy and LCP correspondence to `Matrix.IsVolterraLyapunovStable`.

## Source correspondence

- `ecology_v03_03_24_submit_PK.tex` (`arXiv:2209.09802v6`):
  - Section 2: cones, `principalSubmatrix`, `(1)`, face invariance.
  - Appendix C: stable/D-stable/VL-stable/quasidominant hierarchy and $LCP(-A,-b)$.
-/

public section

namespace Papers.arxiv_2209_09802

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

/-! ### 1. Orthant Cones, Support Sets, and Principal Submatrices -/

section ConesAndSubmatrices

/-- Closed nonnegative orthant
$\overline{C}_+ = \{x \in \mathbb{R}^\iota \mid \forall i,\, 0 \le x_i\}$. -/
@[expose] def nonnegCone (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

lemma nonnegCone_def (ι : Type*) :
    nonnegCone ι = {x : ι → ℝ | ∀ i, 0 ≤ x i} := by rfl

@[simp]
lemma mem_nonnegCone_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ nonnegCone ι ↔ ∀ i, 0 ≤ x i := by exact Iff.rfl

/-- Bridge to `PaperLib.Analysis.ODE.Compartmental`'s `ODE.nonnegOrthant`. -/
lemma toLp_mem_nonnegOrthant_iff {ι : Type*} {x : ι → ℝ} :
    WithLp.toLp 2 x ∈ ODE.nonnegOrthant ι ↔ x ∈ nonnegCone ι := by
  simp [ODE.mem_nonnegOrthant_iff]

lemma isClosed_nonnegCone (ι : Type*) : IsClosed (nonnegCone ι) := by
  have heq : nonnegCone ι = ⋂ i : ι, {x : ι → ℝ | 0 ≤ x i} := by
    ext x; simp [mem_nonnegCone_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

lemma convex_nonnegCone (ι : Type*) : Convex ℝ (nonnegCone ι) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Open strictly positive orthant
$C_+ = \{x \in \mathbb{R}^\iota \mid \forall i,\, 0 < x_i\}$. -/
@[expose] def posCone (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 < x i}

lemma posCone_def (ι : Type*) :
    posCone ι = {x : ι → ℝ | ∀ i, 0 < x i} := by rfl

@[simp]
lemma mem_posCone_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ posCone ι ↔ ∀ i, 0 < x i := by exact Iff.rfl

/-- Partial positive face cone
$C_+^J = \{x \in \overline{C}_+ \mid \forall i \in J,\, 0 < x_i\}$. -/
@[expose] def posConeOn {ι : Type*} (J : Set ι) : Set (ι → ℝ) :=
  {x ∈ nonnegCone ι | ∀ i ∈ J, 0 < x i}

lemma posConeOn_def {ι : Type*} (J : Set ι) :
    posConeOn J = {x ∈ nonnegCone ι | ∀ i ∈ J, 0 < x i} := by rfl

@[simp]
lemma mem_posConeOn_iff {ι : Type*} {J : Set ι} {x : ι → ℝ} :
    x ∈ posConeOn J ↔ x ∈ nonnegCone ι ∧ ∀ i ∈ J, 0 < x i := by exact Iff.rfl

/-- For finite index sets, $C_+ = \mathrm{int}(\overline{C}_+)$. -/
theorem posCone_eq_interior_nonnegCone (ι : Type*) [Finite ι] :
    posCone ι = interior (nonnegCone ι) := by
  have heq : posCone ι = ⋂ i : ι, {x : ι → ℝ | 0 < x i} := by
    ext x; simp
  have hopen : IsOpen (posCone ι) := by
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  refine Subset.antisymm (interior_maximal (fun x hx i ↦ (hx i).le) hopen) ?_
  intro x hx i
  classical
  have hcont : Continuous fun r : ℝ ↦ Function.update x i r := by
    rw [continuous_pi_iff]
    intro j
    by_cases h : j = i
    · subst h; simpa using continuous_id'
    · simp [h, continuous_const]
  have hnhds : {r : ℝ | Function.update x i r ∈ nonnegCone ι} ∈ 𝓝 (x i) := by
    have htend : Tendsto (fun r : ℝ ↦ Function.update x i r) (𝓝 (x i)) (𝓝 x) := by
      simpa using (hcont.continuousAt (x := x i)).tendsto
    exact htend (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  by_contra hnot
  have hmem_ball : x i - ε / 2 ∈ Metric.ball (x i) ε := by
    rw [Metric.mem_ball, Real.dist_eq, show x i - ε / 2 - x i = -(ε / 2) by ring,
      abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hy_cone : Function.update x i (x i - ε / 2) ∈ nonnegCone ι := hball hmem_ball
  have hy_nonneg : 0 ≤ x i - ε / 2 := by simpa using hy_cone i
  linarith [not_lt.mp hnot]

/-- Strictly positive coordinate support $J(x) = \{i \mid x_i > 0\}$ as a `Finset`. -/
@[expose] noncomputable def supportFinset {ι : Type*} [Fintype ι] (x : ι → ℝ) : Finset ι := by
  classical exact Finset.univ.filter (fun i ↦ 0 < x i)

lemma supportFinset_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    supportFinset x = by classical exact Finset.univ.filter (fun i ↦ 0 < x i) := by rfl

@[simp]
lemma mem_supportFinset_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} {i : ι} :
    i ∈ supportFinset x ↔ 0 < x i := by
  classical simp [supportFinset]

lemma mem_posConeOn_supportFinset {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ∈ nonnegCone ι) :
    x ∈ posConeOn (supportFinset x : Set ι) :=
  ⟨hx, fun _ hi ↦ mem_supportFinset_iff.mp hi⟩

/-- Principal submatrix $A(J)$ indexed by the subtype $J$. -/
@[expose] def principalSubmatrix {ι : Type*} (A : Matrix ι ι ℝ) (J : Finset ι) : Matrix J J ℝ :=
  A.submatrix Subtype.val Subtype.val

lemma principalSubmatrix_def {ι : Type*} (A : Matrix ι ι ℝ) (J : Finset ι) :
    principalSubmatrix A J = A.submatrix Subtype.val Subtype.val := by rfl

@[simp]
lemma principalSubmatrix_apply {ι : Type*} (A : Matrix ι ι ℝ) (J : Finset ι) (i j : J) :
    principalSubmatrix A J i j = A i.1 j.1 := by rfl

/-- Subvector $b(J)$ indexed by the subtype $J$. -/
@[expose] def subvector {ι : Type*} (b : ι → ℝ) (J : Finset ι) : J → ℝ :=
  fun i ↦ b i.1

lemma subvector_def {ι : Type*} (b : ι → ℝ) (J : Finset ι) :
    subvector b J = fun i ↦ b i.1 := by rfl

@[simp]
lemma subvector_apply {ι : Type*} (b : ι → ℝ) (J : Finset ι) (i : J) :
    subvector b J i = b i.1 := by rfl

/-- Ordered principal submatrix $A(J) \in \mathbb{R}^{|J| \times |J|}$ on `Fin n` matching
`1 \le i_1 < \dots < i_m \le n` in Section 2. -/
@[expose] def orderedPrincipalSubmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) : Matrix (Fin J.card) (Fin J.card) ℝ :=
  A.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)

@[simp]
lemma orderedPrincipalSubmatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) (i j : Fin J.card) :
    orderedPrincipalSubmatrix A J i j =
      A (J.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j) := by rfl

/-- Ordered subvector $b(J) \in \mathbb{R}^{|J|}$ on `Fin n`. -/
@[expose] def orderedSubvector {n : ℕ} (b : Fin n → ℝ) (J : Finset (Fin n)) : Fin J.card → ℝ :=
  fun i ↦ b (J.orderEmbOfFin rfl i)

@[simp]
lemma orderedSubvector_apply {n : ℕ} (b : Fin n → ℝ) (J : Finset (Fin n)) (i : Fin J.card) :
    orderedSubvector b J i = b (J.orderEmbOfFin rfl i) := by rfl

/-- Equivalence bridging `principalSubmatrix A J` and `orderedPrincipalSubmatrix A J`. -/
lemma orderedPrincipalSubmatrix_eq_reindex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) :
    orderedPrincipalSubmatrix A J =
      Matrix.reindex (J.orderIsoOfFin rfl).symm.toEquiv (J.orderIsoOfFin rfl).symm.toEquiv
        (principalSubmatrix A J) := by
  ext i j
  simp [Matrix.reindex_apply]

/-- Zero-padding extension of a subcommunity vector `v : J → ℝ` to `ι → ℝ`. -/
@[expose] noncomputable def extendByZero {ι : Type*} (J : Finset ι) (v : J → ℝ) : ι → ℝ := by
  classical exact fun i ↦ if h : i ∈ J then v ⟨i, h⟩ else 0

lemma extendByZero_def {ι : Type*} (J : Finset ι) (v : J → ℝ) :
    extendByZero J v = by classical exact fun i ↦ if h : i ∈ J then v ⟨i, h⟩ else 0 := by rfl

@[simp]
lemma extendByZero_apply_of_mem {ι : Type*} {J : Finset ι} (v : J → ℝ) {i : ι} (hi : i ∈ J) :
    extendByZero J v i = v ⟨i, hi⟩ := by
  classical simp [extendByZero, hi]

@[simp]
lemma extendByZero_apply_of_notMem {ι : Type*} {J : Finset ι} (v : J → ℝ) {i : ι}
    (hi : i ∉ J) : extendByZero J v i = 0 := by
  classical simp [extendByZero, hi]

@[simp]
lemma subvector_extendByZero {ι : Type*} (J : Finset ι) (v : J → ℝ) :
    subvector (extendByZero J v) J = v := by
  ext ⟨i, hi⟩
  exact extendByZero_apply_of_mem v hi

lemma mulVec_extendByZero_of_mem {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (J : Finset ι) (v : J → ℝ) {i : ι} (hi : i ∈ J) :
    (A *ᵥ extendByZero J v) i = (principalSubmatrix A J *ᵥ v) ⟨i, hi⟩ := by
  classical
  simp only [Matrix.mulVec, dotProduct, principalSubmatrix_apply]
  have hsub :
      ∑ j : ι, A i j * extendByZero J v j =
        ∑ j ∈ J, A i j * extendByZero J v j := by
    rw [← Finset.sum_subset (Finset.subset_univ J)]
    intro j _ hj; simp [hj]
  rw [hsub, ← Finset.sum_coe_sort J (fun j ↦ A i j * extendByZero J v j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [extendByZero_apply_of_mem v j.2]

end ConesAndSubmatrices

/-! ### 2. Generalized Lotka–Volterra Vector Field, Integrating Factor, and Invariance -/

section VectorFieldAndInvariance

variable {ι : Type*} [Fintype ι]

/-- Generalized Lotka–Volterra vector field
`F_i(u) = u_i (b_i + \sum_j a_{ij} u_j)` from `\eqref{lv}`. -/
@[expose] def lvField (A : Matrix ι ι ℝ) (b : ι → ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun i ↦ u i * (b i + (A *ᵥ u) i)

lemma lvField_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (u : ι → ℝ) :
    lvField A b u = fun i ↦ u i * (b i + (A *ᵥ u) i) := by rfl

@[simp]
lemma lvField_apply (A : Matrix ι ι ℝ) (b u : ι → ℝ) (i : ι) :
    lvField A b u i = u i * (b i + (A *ᵥ u) i) := by rfl

/-- Restriction compatibility of `lvField` along zero-padded extensions `extendByZero J`. -/
lemma lvField_extendByZero (A : Matrix ι ι ℝ) (b : ι → ℝ) (J : Finset ι)
    (v : J → ℝ) :
    lvField A b (extendByZero J v) =
      extendByZero J (lvField (principalSubmatrix A J) (subvector b J) v) := by
  classical
  ext i
  by_cases hi : i ∈ J
  · simp [hi, mulVec_extendByZero_of_mem]
  · simp [hi]

/-- `lvField A b` is $C^\infty$ on $\mathbb{R}^\iota$. -/
theorem contDiff_lvField (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (lvField A b) := by
  rw [contDiff_pi]
  intro i
  have hcoord : ContDiff ℝ (⊤ : ℕ∞ω) fun u : ι → ℝ ↦ u i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff
  have hlin : ContDiff ℝ (⊤ : ℕ∞ω) fun u : ι → ℝ ↦ (A *ᵥ u) i := by
    let φ : (ι → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        A.mulVecLin.toContinuousLinearMap
    exact φ.contDiff
  exact hcoord.mul (contDiff_const.add hlin)

/-- On every closed ball around `0`, `lvField A b` is Lipschitz with an explicit bound. -/
theorem lipschitzOnWith_lvField_closedBall (A : Matrix ι ι ℝ) (b : ι → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzOnWith L (lvField A b) (Metric.closedBall (0 : ι → ℝ) R) := by
  let K_A : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  let M : ℝ := ‖b‖ + 2 * ‖K_A‖ * R
  have hM : 0 ≤ M := by positivity
  let L : ℝ≥0 := ⟨M, hM⟩
  have hLcoe : (L : ℝ) = M := rfl
  refine ⟨L, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  rw [mem_closedBall_zero_iff] at hu hv
  rw [dist_eq_norm, dist_eq_norm, hLcoe]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))]
  intro i
  simp only [Pi.sub_apply, lvField_apply]
  have heq :
      u i * (b i + (A *ᵥ u) i) - v i * (b i + (A *ᵥ v) i) =
        (u i - v i) * (b i + (A *ᵥ u) i) + v i * (A *ᵥ (u - v)) i := by
    rw [Matrix.mulVec_sub, Pi.sub_apply]; ring
  rw [heq, Real.norm_eq_abs]
  have hAu : |(A *ᵥ u) i| ≤ ‖K_A‖ * R :=
    (norm_le_pi_norm (A *ᵥ u) i).trans
      ((K_A.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
  have hAuv : |(A *ᵥ (u - v)) i| ≤ ‖K_A‖ * ‖u - v‖ :=
    (norm_le_pi_norm (A *ᵥ (u - v)) i).trans (K_A.le_opNorm (u - v))
  have hbi : |b i| ≤ ‖b‖ := norm_le_pi_norm b i
  have hui : |u i - v i| ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
  have hvi : |v i| ≤ R := (norm_le_pi_norm v i).trans hv
  calc
    |(u i - v i) * (b i + (A *ᵥ u) i) + v i * (A *ᵥ (u - v)) i|
        ≤ |u i - v i| * |b i + (A *ᵥ u) i| + |v i| * |(A *ᵥ (u - v)) i| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ ‖u - v‖ * (‖b‖ + ‖K_A‖ * R) + R * (‖K_A‖ * ‖u - v‖) := by
          refine add_le_add ?_ (mul_le_mul hvi hAuv (abs_nonneg _) hR)
          exact mul_le_mul hui ((abs_add_le _ _).trans (add_le_add hbi hAu))
            (abs_nonneg _) (norm_nonneg _)
    _ = M * ‖u - v‖ := by dsimp [M]; ring

/-- **Integrating-factor coordinate identity**: along any Lotka–Volterra solution on a convex
interval `I`, every coordinate evolves by
`u t i = u t₀ i * exp (∫ s in t₀..t, b i + (A *ᵥ u s) i)`. -/
theorem lv_coord_eq_mul_exp_integral {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) {u : ℝ → ι → ℝ}
    (hu : ∀ t ∈ I, HasDerivWithinAt u (lvField A b (u t)) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (i : ι) :
    u t i = u t₀ i * Real.exp (∫ s in t₀..t, b i + (A *ᵥ u s) i) := by
  rcases eq_or_ne t t₀ with rfl | hne
  · simp
  let a : ℝ := min t₀ t
  let c : ℝ := max t₀ t
  have hac : a < c := min_lt_max.mpr hne.symm
  have hJ_sub : Icc a c ⊆ I := hI.ordConnected.uIcc_subset ht₀ ht
  let g : ℝ → ℝ := fun s ↦ b i + (A *ᵥ u s) i
  have hg_cont : ContinuousOn g (Icc a c) := by
    have hu_cont : ContinuousOn u (Icc a c) := fun s hs ↦
      (hu s (hJ_sub hs)).continuousWithinAt.mono hJ_sub
    have hA_cont : Continuous (fun v : ι → ℝ ↦ (A *ᵥ v) i) :=
      ((continuous_apply i).comp A.mulVecLin.toContinuousLinearMap.continuous)
    exact continuousOn_const.add (hA_cont.comp_continuousOn hu_cont)
  let gext : ℝ → ℝ := fun s ↦ g (Set.projIcc a c hac.le s : ℝ)
  have hgext_cont : Continuous gext :=
    hg_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc a c hac.le s).2
  let G : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, g s
  let Gext : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, gext s
  have hG_eq : EqOn G Gext (Icc a c) := fun r hr ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc a c := by
      have ht₀_J : t₀ ∈ Icc a c := ⟨min_le_left t₀ t, le_max_left t₀ t⟩
      exact (convex_Icc a c).ordConnected.uIcc_subset ht₀_J hr hs
    simp [gext, Set.projIcc_of_mem hac.le hs_mem]
  let f : ℝ → ℝ := fun r ↦ u r i * Real.exp (-G r)
  have hf_deriv : ∀ r ∈ Icc a c, HasDerivWithinAt f 0 (Icc a c) r := by
    intro r hr
    have hu_r : HasDerivWithinAt (fun s ↦ u s i) (lvField A b (u r) i) (Icc a c) r :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
        r (hu r (hJ_sub hr))).mono hJ_sub
    have hGext_r : HasDerivAt Gext (gext r) r :=
      intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable _ _)
        (hgext_cont.stronglyMeasurableAtFilter _ _) hgext_cont.continuousAt
    have hG_r : HasDerivWithinAt G (g r) (Icc a c) r := by
      have hproj_eq : gext r = g r := by simp [gext, Set.projIcc_of_mem hac.le hr]
      exact (hGext_r.hasDerivWithinAt.congr_of_eventuallyEq
        (Eventually.mono self_mem_nhdsWithin fun s hs ↦ hG_eq hs) (hG_eq hr)).congr_deriv
        hproj_eq
    have hexp_r : HasDerivWithinAt (fun s ↦ Real.exp (-G s)) (-(Real.exp (-G r) * g r))
        (Icc a c) r := by
      simpa [mul_comm, neg_mul] using (hG_r.neg.exp)
    have hsmul := hu_r.smul hexp_r
    have hderiv0 :
        u r i • -(Real.exp (-G r) * g r) + lvField A b (u r) i • Real.exp (-G r) = 0 := by
      simp [smul_eq_mul, g, lvField_apply]; ring
    exact hsmul.congr_deriv hderiv0
  have hf_diff : DifferentiableOn ℝ f (Icc a c) := fun r hr ↦
    (hf_deriv r hr).differentiableWithinAt
  have hf_zero : ∀ r ∈ Icc a c, fderivWithin ℝ f (Icc a c) r = 0 := fun r hr ↦ by
    have := (hf_deriv r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hac r hr)
    simpa using this
  have ht₀_J : t₀ ∈ Icc a c := ⟨min_le_left t₀ t, le_max_left t₀ t⟩
  have ht_J : t ∈ Icc a c := ⟨min_le_right t₀ t, le_max_right t₀ t⟩
  have hconst := (convex_Icc a c).is_const_of_fderivWithin_eq_zero hf_diff hf_zero ht_J ht₀_J
  have hGt₀ : G t₀ = 0 := intervalIntegral.integral_same
  have heq : u t i * Real.exp (-G t) = u t₀ i := by
    simpa [f, hGt₀] using hconst
  calc
    u t i = (u t i * Real.exp (-G t)) * Real.exp (G t) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = u t₀ i * Real.exp (G t) := by rw [heq]

/-- Coordinate nonnegativity, strict positivity, and vanishing are invariant both forwards and
backwards along any interval solution of `\eqref{lv}`. -/
lemma lv_coord_pos_iff {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ι → ℝ} (hu : ∀ t ∈ I, HasDerivWithinAt u (lvField A b (u t)) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (i : ι) :
    0 < u t i ↔ 0 < u t₀ i := by
  rw [lv_coord_eq_mul_exp_integral hI hu ht₀ ht i]
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

lemma lv_coord_nonneg_iff {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ι → ℝ} (hu : ∀ t ∈ I, HasDerivWithinAt u (lvField A b (u t)) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (i : ι) :
    0 ≤ u t i ↔ 0 ≤ u t₀ i := by
  rw [lv_coord_eq_mul_exp_integral hI hu ht₀ ht i]
  exact mul_nonneg_iff_of_pos_right (Real.exp_pos _)

lemma lv_coord_eq_zero_iff {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ι → ℝ} (hu : ∀ t ∈ I, HasDerivWithinAt u (lvField A b (u t)) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (i : ι) :
    u t i = 0 ↔ u t₀ i = 0 := by
  rw [lv_coord_eq_mul_exp_integral hI hu ht₀ ht i, mul_eq_zero]
  simp [(Real.exp_pos _).ne']

/-- Exact invariance of the support $J(u(t)) = J(u(t_0))$ along any interval solution. -/
theorem lv_supportFinset_eq {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ι → ℝ} (hu : ∀ t ∈ I, HasDerivWithinAt u (lvField A b (u t)) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    supportFinset (u t) = supportFinset (u t₀) := by
  ext i
  simp only [mem_supportFinset_iff]
  exact lv_coord_pos_iff hI hu ht₀ ht i

/-- Both `nonnegCone ι` and `posConeOn J` are invariant along any interval solution. -/
theorem lv_mem_nonnegCone_iff {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ι → ℝ} (hu : ∀ t ∈ I, HasDerivWithinAt u (lvField A b (u t)) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    u t ∈ nonnegCone ι ↔ u t₀ ∈ nonnegCone ι := by
  simp only [mem_nonnegCone_iff]
  exact forall_congr' fun i ↦ lv_coord_nonneg_iff hI hu ht₀ ht i

theorem lv_mem_posConeOn_iff {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ι → ℝ} (hu : ∀ t ∈ I, HasDerivWithinAt u (lvField A b (u t)) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (J : Set ι) :
    u t ∈ posConeOn J ↔ u t₀ ∈ posConeOn J := by
  simp only [mem_posConeOn_iff]
  exact and_congr (lv_mem_nonnegCone_iff hI hu ht₀ ht)
    (forall₂_congr fun i _ ↦ lv_coord_pos_iff hI hu ht₀ ht i)

/-- Boundary hyperplane invariance (Section 2, L228): `{x ∈ \overline{C}_+ | ∀ i ∈ J, x_i = 0}`
and `\overline{C}_+ \ C_+^J` are both positively and negatively invariant along solutions. -/
theorem lv_boundary_face_invariance {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ι → ℝ} (hu : ∀ t ∈ I, HasDerivWithinAt u (lvField A b (u t)) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (J : Set ι) :
    (u t ∈ nonnegCone ι ∧ ∀ i ∈ J, u t i = 0) ↔
      (u t₀ ∈ nonnegCone ι ∧ ∀ i ∈ J, u t₀ i = 0) :=
  and_congr (lv_mem_nonnegCone_iff hI hu ht₀ ht)
    (forall₂_congr fun i _ ↦ lv_coord_eq_zero_iff hI hu ht₀ ht i)

/-- Backward and forward invariance of `\overline{C}_+ \setminus C_+^J` along interval solutions. -/
theorem lv_compl_posConeOn_invariance {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ι → ℝ} (hu : ∀ t ∈ I, HasDerivWithinAt u (lvField A b (u t)) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (J : Set ι) :
    (u t ∈ nonnegCone ι \ posConeOn J) ↔ (u t₀ ∈ nonnegCone ι \ posConeOn J) := by
  simp only [Set.mem_sdiff]
  exact and_congr (lv_mem_nonnegCone_iff hI hu ht₀ ht)
    (not_congr (lv_mem_posConeOn_iff hI hu ht₀ ht J))

end VectorFieldAndInvariance

/-! ### 3. Appendix C Bridges: Stable, D-Stable, VL-Stable, Quasidominant, and LCP -/

section AppendixC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Appendix C Fact 1: Every D-stable matrix is Hurwitz stable, and there exists a `2 × 2`
Hurwitz-stable matrix that is not D-stable. -/
theorem appendixC_dStable_isHurwitzStable {A : Matrix ι ι ℝ} (hA : A.IsDStable) :
    A.IsHurwitzStable :=
  hA.isHurwitzStable

/-- Appendix C witness (`2 × 2`): there exists a Hurwitz-stable matrix that is not D-stable. -/
theorem appendixC_exists_hurwitz_not_dStable :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsHurwitzStable ∧ ¬ A.IsDStable :=
  Matrix.exists_isHurwitzStable_not_isDStable_twoByTwo

/-- Appendix C Fact (`\label{D-stable}`): Every Volterra–Lyapunov stable matrix is D-stable, and
Johnson's `3 × 3` matrix is D-stable without being Volterra–Lyapunov stable. -/
theorem appendixC_vlStable_isDStable {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) :
    A.IsDStable :=
  hA.isDStable

/-- Appendix C witness (`3 × 3`, Johnson): there exists a D-stable matrix that is not
Volterra–Lyapunov stable. -/
theorem appendixC_exists_dStable_not_vlStable :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsDStable ∧ ¬ A.IsVolterraLyapunovStable :=
  Matrix.exists_isDStable_not_isVolterraLyapunovStable_threeByThree

/-- Appendix C Fact (Cross Theorem 2): For cooperative (Metzler) matrices (`a_{ij} ≥ 0` for
`i ≠ j`), Volterra–Lyapunov stability, D-stability, and Hurwitz stability are equivalent. -/
theorem appendixC_metzler_stability_tfae {A : Matrix ι ι ℝ} (hM : A.IsMetzler) :
    List.TFAE [A.IsVolterraLyapunovStable, A.IsDStable, A.IsHurwitzStable] :=
  Matrix.isVolterraLyapunovStable_tfae_of_isMetzler hM

/-- Appendix C Lemma (Moylan Theorem 3): Row negative diagonal quasidominance implies
Volterra–Lyapunov stability and passes to every principal submatrix. -/
theorem appendixC_quasidominant_isVLStable {A : Matrix ι ι ℝ}
    (hA : A.IsRowNegDiagQuasidominant) : A.IsVolterraLyapunovStable :=
  hA.isVolterraLyapunovStable

/-- Principal submatrix closure of `Matrix.IsRowNegDiagQuasidominant`. -/
theorem appendixC_quasidominant_principalSubmatrix {A : Matrix ι ι ℝ}
    (hA : A.IsRowNegDiagQuasidominant) (J : Finset ι) :
    (principalSubmatrix A J).IsRowNegDiagQuasidominant :=
  hA.submatrix_injective Subtype.coe_injective

/-- Appendix C Lemma (`\label{lem:minor}`): Every principal submatrix of a Volterra–Lyapunov
stable matrix is Volterra–Lyapunov stable, and every Volterra–Lyapunov stable matrix is
nonsingular. -/
theorem appendixC_vlStable_principalSubmatrix {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (J : Finset ι) :
    (principalSubmatrix A J).IsVolterraLyapunovStable :=
  hA.submatrix_injective Subtype.coe_injective

/-- Ordered principal submatrix closure of `Matrix.IsVolterraLyapunovStable` on `Fin n`. -/
theorem appendixC_vlStable_orderedPrincipalSubmatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsVolterraLyapunovStable) (J : Finset (Fin n)) :
    (orderedPrincipalSubmatrix A J).IsVolterraLyapunovStable := by
  have heq :
      orderedPrincipalSubmatrix A J =
        (principalSubmatrix A J).submatrix (J.orderIsoOfFin rfl).toEquiv
          (J.orderIsoOfFin rfl).toEquiv := by
    ext i j
    simp [orderedPrincipalSubmatrix, principalSubmatrix]
  rw [heq]
  exact (Matrix.isVolterraLyapunovStable_submatrix_equiv_iff _).mpr
    (appendixC_vlStable_principalSubmatrix hA J)

/-- Every Volterra–Lyapunov stable matrix has nonzero determinant. -/
theorem appendixC_vlStable_det_ne_zero {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) :
    A.det ≠ 0 :=
  hA.det_ne_zero

/-- Appendix C LCP correspondence: every `u` solving `LCP(-A, -b)` is an equilibrium of `\eqref{lv}`
in $\overline{C}_+$ with nonpositive invasion rates `b_i + (Au)_i ≤ 0`, and when `A` is
Volterra–Lyapunov stable a unique such solution exists. -/
theorem appendixC_lcp_eq_lvField_zero {ι' : Type*} [Fintype ι'] {A : Matrix ι' ι' ℝ}
    {b u : ι' → ℝ} (hlcp : Complementarity.IsLCPSolution (-A) (-b) u) :
    u ∈ nonnegCone ι' ∧ lvField A b u = 0 ∧ ∀ i, b i + (A *ᵥ u) i ≤ 0 := by
  rw [Complementarity.isLCPSolution_iff] at hlcp
  rcases hlcp with ⟨hu_nn, hres, hcomp⟩
  have hle : ∀ i, b i + (A *ᵥ u) i ≤ 0 := fun i ↦ by
    have hi := hres i
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply] at hi
    linarith
  have hzero : lvField A b u = 0 := by
    ext i
    have hi : u i * (-(A *ᵥ u) i + -b i) = 0 := by
      simpa [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply] using hcomp i
    rw [lvField_apply, Pi.zero_apply]
    linarith
  exact ⟨hu_nn, hzero, hle⟩

/-- Unique solvability of `LCP(-A, -b)` for every Volterra–Lyapunov stable matrix `A`. -/
theorem appendixC_vlStable_existsUnique_lcp {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    ∃! u : ι → ℝ, Complementarity.IsLCPSolution (-A) (-b) u :=
  hA.existsUnique_isLCPSolution_neg (-b)

end AppendixC

end Papers.arxiv_2209_09802
