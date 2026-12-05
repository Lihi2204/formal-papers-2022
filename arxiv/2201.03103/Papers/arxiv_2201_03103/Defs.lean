module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia De Pasquale, Kevin D. Smith,
   Francesco Bullo, Maria Elena Valcher, "Dual Seminorms, Ergodic Coefficients and
   Semicontraction Theory", arXiv:2201.03103 (v3), https://arxiv.org/abs/2201.03103. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Core Definitions for Dual Seminorms, Ergodic Coefficients, and Semicontraction Theory

Foundational definitions and basic properties for `arXiv:2201.03103v3` (*Dual Seminorms, Ergodic
Coefficients and Semicontraction Theory*): projectors, complete-graph incidence matrix, seminorm
kernels, orthogonal complements, induced matrix seminorms, generalized $\ell_p$ ergodicity
coefficients, $p$-optimal deflation, and graph Laplacians.

## Main declarations

* `onesVec`, `avgVec`, `orthProjVec`, `centeringProj`, `completeIncidenceMatrix`
* `seminormKernel`, `orthComplement`, `exists_orth_decomp`, `IsKernelInvariant`
* `orthProjMap`, `orthProjMatrix`
* `weightedSeminorm`, `inducedSeminorm`, `exists_isMaxOn_inducedSeminorm`
* `lpMatrixNorm`, `ergodicityCoeffLpSubspace`, `ergodicityCoeffLp`, `stochErgodicityCoeffLp`,
  `deflatedInducedNorm`, `adjacencyLaplacian`

## Source correspondence

`main.tex` (`arXiv:2201.03103` v3):
* Section II-A (Notation, lines 245–269): `onesVec`, `avgVec`, `orthProjVec`, `centeringProj`,
  `completeIncidenceMatrix`, `Optimization.probSimplex`.
* Section II-B (Basic concepts, lines 270–420): `seminormKernel`, `orthComplement`,
  `orthProjMatrix`, `inducedSeminorm`, `ergodicityCoeffLpSubspace`, `lpMatrixNorm`.
* Section IV-A (, lines 1041–1046): `deflatedInducedNorm`.
* Section IV-B (, lines 1163–1184): `adjacencyLaplacian`.
-/

@[expose] public section

open ENNReal Filter Matrix Set Submodule Topology
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2201_03103

/-! ### 1. Standard vectors, projectors, and complete-graph incidence matrix -/

/-- The all-ones column vector $\mathbf{1}_n \in \mathbb{R}^n$. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

@[simp, grind =]
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

/-- The coordinate average $\mathrm{ave}(x) = \frac{1}{n} \sum_{i=1}^n x_i$. -/
noncomputable def avgVec {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i : Fin n, x i) / (n : ℝ)

theorem avgVec_def {n : ℕ} (x : Fin n → ℝ) : avgVec x = (∑ i : Fin n, x i) / (n : ℝ) := rfl

/-- The orthogonal projector $P_v = I_n - \frac{v v^\top}{\|v\|_2^2}$ onto
$\langle v \rangle^\perp$. Evaluates to $I_n$ when $v = 0$. -/
noncomputable def orthProjVec {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (‖WithLp.toLp 2 v‖ ^ 2)⁻¹ • Matrix.vecMulVec v v

theorem orthProjVec_def {n : ℕ} (v : Fin n → ℝ) :
    orthProjVec v = 1 - (‖WithLp.toLp 2 v‖ ^ 2)⁻¹ • Matrix.vecMulVec v v := rfl

/-- The centering projector $\Pi_n = P_{\mathbf{1}_n}$. -/
noncomputable def centeringProj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := orthProjVec (onesVec n)

theorem centeringProj_def (n : ℕ) : centeringProj n = orthProjVec (onesVec n) := rfl

/-- The oriented incidence matrix $C_n \in \{-1, 0, 1\}^{n \times (n \times n)}$ of the complete
graph on `Fin n`, with column `(i, j)` equal to `e_i - e_j` for `i ≠ j` and `0` on the diagonal. -/
def completeIncidenceMatrix (n : ℕ) : Matrix (Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun k e ↦ if e.1 = e.2 then 0 else if k = e.1 then 1 else if k = e.2 then -1 else 0

@[simp, grind =]
theorem transpose_completeIncidenceMatrix_mulVec {n : ℕ} (x : Fin n → ℝ) (e : Fin n × Fin n) :
    ((completeIncidenceMatrix n)ᵀ *ᵥ x) e = x e.1 - x e.2 := by
  simp only [mulVec, dotProduct, transpose_apply, completeIncidenceMatrix, Matrix.of_apply]
  by_cases h12 : e.1 = e.2
  · simp [h12]
  · simp only [h12, ↓reduceIte]
    have hsum : (∑ k : Fin n, (if k = e.1 then (1 : ℝ) else if k = e.2 then -1 else 0) * x k) =
        ∑ k : Fin n, ((if k = e.1 then x k else 0) + (if k = e.2 then -x k else 0)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk1 : k = e.1
      · subst hk1; simp [h12]
      · by_cases hk2 : k = e.2
        · subst hk2; simp [Ne.symm h12]
        · simp [hk1, hk2]
    rw [hsum, Finset.sum_add_distrib]
    simp [sub_eq_add_neg]

/-! ### 2. Basic identities for `orthProjVec` and `centeringProj` -/

section OrthProj
variable {n : ℕ}

/-- The squared Euclidean norm of `WithLp.toLp 2 v` equals `dotProduct v v`. -/
theorem norm_toLp_two_sq (v : Fin n → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [PiLp.norm_eq_of_L2]
  have hnonneg : 0 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnonneg, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

theorem norm_toLp_two_sq_ne_zero {v : Fin n → ℝ} (hv : v ≠ 0) :
    ‖WithLp.toLp 2 v‖ ^ 2 ≠ 0 := by
  have h : WithLp.toLp 2 v ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h)

@[simp]
theorem orthProjVec_transpose (v : Fin n → ℝ) : (orthProjVec v)ᵀ = orthProjVec v := by
  simp [orthProjVec_def, transpose_sub, transpose_smul, transpose_vecMulVec]

@[simp]
theorem orthProjVec_mulVec_self (v : Fin n → ℝ) : orthProjVec v *ᵥ v = 0 := by
  by_cases hv : v = 0
  · simp [hv, orthProjVec_def]
  · rw [orthProjVec_def, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
      ← norm_toLp_two_sq]
    have hne := norm_toLp_two_sq_ne_zero hv
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul]
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, sub_self, Pi.zero_apply]

theorem orthProjVec_mulVec_of_dotProduct_eq_zero {v x : Fin n → ℝ} (hvx : dotProduct v x = 0) :
    orthProjVec v *ᵥ x = x := by
  rw [orthProjVec_def, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hvx]
  ext i
  simp

theorem dotProduct_orthProjVec_mulVec (v x : Fin n → ℝ) :
    dotProduct v (orthProjVec v *ᵥ x) = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [orthProjVec_def, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      ← norm_toLp_two_sq]
    have hne := norm_toLp_two_sq_ne_zero hv
    rw [mul_comm (v ⬝ᵥ x), ← mul_assoc, inv_mul_cancel₀ hne, one_mul, sub_self]

theorem orthProjVec_mulVec_eq_self_iff {v x : Fin n → ℝ} :
    orthProjVec v *ᵥ x = x ↔ dotProduct v x = 0 := by
  refine ⟨fun h ↦ ?_, orthProjVec_mulVec_of_dotProduct_eq_zero⟩
  rw [← h]
  exact dotProduct_orthProjVec_mulVec v x

@[simp]
theorem orthProjVec_mul_self (v : Fin n → ℝ) : orthProjVec v * orthProjVec v = orthProjVec v := by
  by_cases hv : v = 0
  · simp [hv, orthProjVec_def]
  · have hne := norm_toLp_two_sq_ne_zero hv
    rw [orthProjVec_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul,
      Matrix.vecMulVec_mul_vecMulVec, ← norm_toLp_two_sq, smul_smul, vecMulVec_smul, smul_smul]
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    abel

theorem norm_toLp_two_onesVec (n : ℕ) : ‖WithLp.toLp 2 (onesVec n)‖ ^ 2 = (n : ℝ) := by
  rw [norm_toLp_two_sq, dotProduct]
  simp [onesVec]

theorem centeringProj_mulVec_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    (centeringProj n *ᵥ x) i = x i - avgVec x := by
  rw [centeringProj_def, orthProjVec_def, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    norm_toLp_two_onesVec]
  have hdot : dotProduct (onesVec n) x = ∑ j : Fin n, x j := by simp [dotProduct, onesVec]
  rw [hdot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul, Pi.smul_apply,
    smul_eq_mul, onesVec_apply, mul_one, avgVec_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]

end OrthProj

/-! ### 3. Seminorm kernel, continuity, and Euclidean orthogonal complement -/

section Kernel
variable {n : ℕ}

/-- The kernel $\mathcal{W} = \{x \in \mathbb{R}^n : s(x) = 0\}$ of a seminorm `s` on
`Fin n → ℝ`. -/
def seminormKernel (s : Seminorm ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | s x = 0}
  zero_mem' := map_zero s
  add_mem' {x y} hx hy := le_antisymm
    ((map_add_le_add s x y).trans_eq (by rw [hx, hy, add_zero])) (apply_nonneg s _)
  smul_mem' c {x} hx := by
    change s (c • x) = 0
    change s x = 0 at hx
    rw [map_smul_eq_mul, hx, mul_zero]

@[simp]
theorem mem_seminormKernel_iff {s : Seminorm ℝ (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ seminormKernel s ↔ s x = 0 := Iff.rfl

theorem seminorm_add_eq_of_mem_kernel {s : Seminorm ℝ (Fin n → ℝ)} {w x : Fin n → ℝ}
    (hw : w ∈ seminormKernel s) : s (w + x) = s x := by
  refine le_antisymm ?_ ?_
  · calc s (w + x) ≤ s w + s x := map_add_le_add s w x
      _ = s x := by rw [mem_seminormKernel_iff.mp hw, zero_add]
  · have h := map_add_le_add s (-w) (w + x)
    have hw' : s (-w) = 0 := by rw [map_neg_eq_map]; exact mem_seminormKernel_iff.mp hw
    simpa [hw'] using h

private theorem seminorm_finset_sum_le {ι : Type*} (s : Seminorm ℝ (Fin n → ℝ))
    (t : Finset ι) (f : ι → Fin n → ℝ) :
    s (∑ i ∈ t, f i) ≤ ∑ i ∈ t, s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add s _ _).trans (add_le_add_right ih _)

/-- Every seminorm on `Fin n → ℝ` is bounded above by a constant multiple of the sup norm. -/
theorem seminorm_le_const_mul_norm (s : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    s x ≤ (∑ i : Fin n, s (Pi.single i 1)) * ‖x‖ := by
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc s x = s (∑ i : Fin n, x i • Pi.single i (1 : ℝ)) := by nth_rw 1 [hx]
    _ ≤ ∑ i : Fin n, s (x i • Pi.single i (1 : ℝ)) := seminorm_finset_sum_le s _ _
    _ = ∑ i : Fin n, |x i| * s (Pi.single i 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, ‖x‖ * s (Pi.single i 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs (x i)) ▸ norm_le_pi_norm x i)
        (apply_nonneg s _)
    _ = (∑ i : Fin n, s (Pi.single i 1)) * ‖x‖ := by
      rw [← Finset.mul_sum, mul_comm]

/-- Every seminorm on `Fin n → ℝ` is continuous. -/
theorem continuous_seminorm (s : Seminorm ℝ (Fin n → ℝ)) : Continuous s := by
  let C : NNReal := ⟨∑ i : Fin n, s (Pi.single i 1),
    Finset.sum_nonneg fun _ _ ↦ apply_nonneg s _⟩
  refine LipschitzWith.continuous (K := C) fun x y ↦ ?_
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
  have h1 : |s x - s y| ≤ s (x - y) := abs_sub_map_le_sub s x y
  have h2 : s (x - y) ≤ (C : ℝ) * ‖x - y‖ := seminorm_le_const_mul_norm s (x - y)
  exact ENNReal.ofReal_le_ofReal (h1.trans h2)

/-- The Euclidean orthogonal complement $\mathcal{W}^\perp$ of a submodule `W` of `Fin n → ℝ`. -/
def orthComplement (W : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ w ∈ W, dotProduct w x = 0}
  zero_mem' w _ := dotProduct_zero w
  add_mem' {x y} hx hy w hw := by rw [dotProduct_add, hx w hw, hy w hw, add_zero]
  smul_mem' c {x} hx w hw := by rw [dotProduct_smul, hx w hw, smul_zero]

@[simp]
theorem mem_orthComplement_iff {W : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ orthComplement W ↔ ∀ w ∈ W, dotProduct w x = 0 := Iff.rfl

theorem eq_zero_of_mem_inter_orthComplement {W : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ}
    (hxW : x ∈ W) (hxO : x ∈ orthComplement W) : x = 0 := by
  have hd : dotProduct x x = 0 := hxO x hxW
  have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = 0 := by rw [norm_toLp_two_sq, hd]
  have h0 : WithLp.toLp 2 x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  exact congrArg WithLp.ofLp h0

/-- Orthogonal decomposition $\mathbb{R}^n = \mathcal{W} \oplus \mathcal{W}^\perp$ for any
submodule `W` of `Fin n → ℝ`. -/
theorem exists_orth_decomp (W : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ x₁ ∈ W, ∃ x₂ ∈ orthComplement W, x = x₁ + x₂ := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map e.toLinearMap
  let p₁ : EuclideanSpace ℝ (Fin n) := W'.starProjection (e x)
  let p₂ : EuclideanSpace ℝ (Fin n) := e x - p₁
  refine ⟨e.symm p₁, ?_, e.symm p₂, ?_, ?_⟩
  · obtain ⟨w, hwW, hwe⟩ := Submodule.mem_map.mp (Submodule.starProjection_apply_mem W' (e x))
    change e w = p₁ at hwe
    rw [← hwe, LinearEquiv.symm_apply_apply]
    exact hwW
  · rw [mem_orthComplement_iff]
    intro w hwW
    have hwW' : e w ∈ W' := Submodule.mem_map_of_mem hwW
    have horth : p₂ ∈ W'ᗮ := Submodule.sub_starProjection_mem_orthogonal (e x)
    have hinner : ⟪p₂, e w⟫_ℝ = 0 := (Submodule.mem_orthogonal' W' p₂).mp horth (e w) hwW'
    simpa [e, PiLp.inner_apply, dotProduct] using hinner
  · rw [← map_add]
    have hsum : p₁ + p₂ = e x := add_sub_cancel p₁ (e x)
    rw [hsum, LinearEquiv.symm_apply_apply]

/-- Kernel invariance $A \mathcal{W} \subseteq \mathcal{W}$ for a seminorm `s` and matrix `A`. -/
def IsKernelInvariant (s : Seminorm ℝ (Fin n → ℝ)) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ w ∈ seminormKernel s, A *ᵥ w ∈ seminormKernel s

theorem isKernelInvariant_iff {s : Seminorm ℝ (Fin n → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsKernelInvariant s A ↔ ∀ w, s w = 0 → s (A *ᵥ w) = 0 := Iff.rfl

end Kernel

/-! ### 4. Weighted $\ell_p$ seminorms and induced matrix seminorms -/

section WeightedAndInduced

/-- The $R$-weighted $\ell_p$ vector seminorm $\seminorm{x}{p, R} = \|R x\|_p$ on $\mathbb{R}^n$. -/
noncomputable def weightedSeminorm {ι : Type*} [Fintype ι] {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (R : Matrix ι (Fin n) ℝ) : Seminorm ℝ (Fin n → ℝ) where
  toFun x := ‖WithLp.toLp p (R *ᵥ x)‖
  map_zero' := by simp
  add_le' x y := by
    rw [mulVec_add, WithLp.toLp_add]
    exact norm_add_le _ _
  neg' x := by
    rw [mulVec_neg, WithLp.toLp_neg, norm_neg]
  smul' c x := by
    rw [mulVec_smul, WithLp.toLp_smul, norm_smul]

@[simp, grind =]
theorem weightedSeminorm_apply {ι : Type*} [Fintype ι] {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (R : Matrix ι (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedSeminorm p R x = ‖WithLp.toLp p (R *ᵥ x)‖ := rfl

theorem mem_seminormKernel_weightedSeminorm_iff {ι : Type*} [Fintype ι] {n : ℕ}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : Matrix ι (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ seminormKernel (weightedSeminorm p R) ↔ R *ᵥ x = 0 := by
  rw [mem_seminormKernel_iff, weightedSeminorm_apply, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ congrArg (WithLp.toLp p) h⟩

/-- The induced matrix seminorm $\seminorm{A} = \max_{s(x) \le 1,\, x \perp \mathcal{W}} s(A x)$. -/
noncomputable def inducedSeminorm {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ orthComplement (seminormKernel s), s x ≤ 1 ∧ r = s (A *ᵥ x)}

theorem inducedSeminorm_def {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ)) (A : Matrix (Fin n) (Fin n) ℝ) :
    inducedSeminorm s A =
      sSup {r : ℝ | ∃ x ∈ orthComplement (seminormKernel s), s x ≤ 1 ∧ r = s (A *ᵥ x)} := rfl

/-- Compactness of the unit ball of `s` restricted to `(seminormKernel s)ᗮ`. -/
theorem isCompact_orthComplement_unitBall {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ)) :
    IsCompact {x : Fin n → ℝ | x ∈ orthComplement (seminormKernel s) ∧ s x ≤ 1} := by
  let S : Set (Fin n → ℝ) := {x | x ∈ orthComplement (seminormKernel s) ∧ s x ≤ 1}
  have hs_cont : Continuous s := continuous_seminorm s
  have hclosed : IsClosed S := by
    have h1 : IsClosed (orthComplement (seminormKernel s) : Set (Fin n → ℝ)) :=
      Submodule.isClosed_of_finiteDimensional _
    have h2 : IsClosed {x : Fin n → ℝ | s x ≤ 1} := isClosed_le hs_cont continuous_const
    exact h1.inter h2
  let Sph : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | x ∈ orthComplement (seminormKernel s) ∧ ‖x‖ = 1}
  have hSph_compact : IsCompact Sph := by
    have h1 : IsClosed (orthComplement (seminormKernel s) : Set (Fin n → ℝ)) :=
      Submodule.isClosed_of_finiteDimensional _
    have h2 : IsClosed {x : Fin n → ℝ | ‖x‖ = 1} := isClosed_eq continuous_norm continuous_const
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨h1.inter h2,
      isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ le_of_eq hx.2⟩⟩
  have hbdd : Bornology.IsBounded S := by
    by_cases hne : Sph.Nonempty
    · obtain ⟨u₀, hu₀, hmin⟩ := hSph_compact.exists_isMinOn hne hs_cont.continuousOn
      have hc_pos : 0 < s u₀ := by
        refine lt_of_le_of_ne (apply_nonneg s u₀) (fun h0 ↦ ?_)
        have hu₀W : u₀ ∈ seminormKernel s := mem_seminormKernel_iff.mpr h0.symm
        have hu₀0 : u₀ = 0 := eq_zero_of_mem_inter_orthComplement hu₀W hu₀.1
        have : ‖u₀‖ = 0 := by simp [hu₀0]
        linarith [hu₀.2]
      refine isBounded_iff_forall_norm_le.mpr ⟨(s u₀)⁻¹, fun x hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0, inv_nonneg.mpr hc_pos.le]
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : Fin n → ℝ := ‖x‖⁻¹ • x
        have huSph : u ∈ Sph := by
          refine ⟨(orthComplement (seminormKernel s)).smul_mem _ hx.1, ?_⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
        have hle : s u₀ ≤ s u := hmin huSph
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx)] at hle
        have hmul : s u₀ * ‖x‖ ≤ s x := by
          have h1 := mul_le_mul_of_nonneg_right hle hnx.le
          have h2 : ‖x‖⁻¹ * s x * ‖x‖ = s x := by
            rw [mul_right_comm, inv_mul_cancel₀ hnx.ne', one_mul]
          linarith
        calc ‖x‖ = (s u₀)⁻¹ * (s u₀ * ‖x‖) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
          _ ≤ (s u₀)⁻¹ * s x := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)
          _ ≤ (s u₀)⁻¹ * 1 := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hc_pos.le)
          _ = (s u₀)⁻¹ := mul_one _
    · refine isBounded_iff_forall_norm_le.mpr ⟨0, fun x hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0]
      · exfalso
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine hne ⟨‖x‖⁻¹ • x, (orthComplement (seminormKernel s)).smul_mem _ hx.1, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩

private theorem image_unitBall_eq_set {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (fun x : Fin n → ℝ ↦ s (A *ᵥ x)) ''
      {x : Fin n → ℝ | x ∈ orthComplement (seminormKernel s) ∧ s x ≤ 1} =
      {r : ℝ | ∃ x ∈ orthComplement (seminormKernel s), s x ≤ 1 ∧ r = s (A *ᵥ x)} := by
  ext r
  simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hxr⟩ ↦ ⟨x, hx1, hx2, hxr.symm⟩,
    fun ⟨x, hx1, hx2, hrx⟩ ↦ ⟨x, ⟨hx1, hx2⟩, hrx.symm⟩⟩

/-- The induced matrix seminorm supremum is attained at some unit vector in `Wᗮ`. -/
theorem exists_isMaxOn_inducedSeminorm {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x ∈ orthComplement (seminormKernel s), s x ≤ 1 ∧ inducedSeminorm s A = s (A *ᵥ x) := by
  let S : Set (Fin n → ℝ) := {x | x ∈ orthComplement (seminormKernel s) ∧ s x ≤ 1}
  have hcomp : IsCompact S := isCompact_orthComplement_unitBall s
  have hne : S.Nonempty := ⟨0, (orthComplement (seminormKernel s)).zero_mem, by simp⟩
  have hcont : Continuous fun x : Fin n → ℝ ↦ s (A *ᵥ x) :=
    (continuous_seminorm s).comp (Matrix.mulVecLin A).continuous_of_finiteDimensional
  obtain ⟨x₀, hx₀S, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hbdd : BddAbove {r : ℝ | ∃ x ∈ orthComplement (seminormKernel s),
      s x ≤ 1 ∧ r = s (A *ᵥ x)} := by
    rw [← image_unitBall_eq_set]
    exact hcomp.bddAbove_image hcont.continuousOn
  refine ⟨x₀, hx₀S.1, hx₀S.2, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨s (A *ᵥ x₀), ⟨x₀, hx₀S.1, hx₀S.2, rfl⟩⟩ ?_
    rintro r ⟨x, hxO, hxs, rfl⟩
    exact hmax ⟨hxO, hxs⟩
  · exact le_csSup hbdd ⟨x₀, hx₀S.1, hx₀S.2, rfl⟩

theorem inducedSeminorm_nonneg {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ inducedSeminorm s A := by
  obtain ⟨x, _, _, hxeq⟩ := exists_isMaxOn_inducedSeminorm s A
  rw [hxeq]
  exact apply_nonneg s _

theorem le_inducedSeminorm {n : ℕ} {s : Seminorm ℝ (Fin n → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hxO : x ∈ orthComplement (seminormKernel s)) (hxs : s x ≤ 1) :
    s (A *ᵥ x) ≤ inducedSeminorm s A := by
  let S : Set (Fin n → ℝ) := {y | y ∈ orthComplement (seminormKernel s) ∧ s y ≤ 1}
  have hcomp : IsCompact S := isCompact_orthComplement_unitBall s
  have hcont : Continuous fun y : Fin n → ℝ ↦ s (A *ᵥ y) :=
    (continuous_seminorm s).comp (Matrix.mulVecLin A).continuous_of_finiteDimensional
  have hbdd : BddAbove {r : ℝ | ∃ y ∈ orthComplement (seminormKernel s),
      s y ≤ 1 ∧ r = s (A *ᵥ y)} := by
    rw [← image_unitBall_eq_set]
    exact hcomp.bddAbove_image hcont.continuousOn
  exact le_csSup hbdd ⟨x, hxO, hxs, rfl⟩

/-! ### 5. Induced $\ell_p$ matrix norm, ergodicity coefficient, and deflated induced norm -/

/-- The induced $\ell_p$ matrix norm $\|A\|_p = \max_{\|x\|_p \le 1} \|A x\|_p$. -/
noncomputable def lpMatrixNorm {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toLpLin p p A).toContinuousLinearMap‖

theorem lpMatrixNorm_def {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm p A = ‖(Matrix.toLpLin p p A).toContinuousLinearMap‖ := rfl

theorem lpMatrixNorm_nonneg {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ lpMatrixNorm p A := norm_nonneg _

theorem lpMatrixNorm_apply_le {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ‖WithLp.toLp p (A *ᵥ x)‖ ≤ lpMatrixNorm p A * ‖WithLp.toLp p x‖ :=
  (Matrix.toLpLin p p A).toContinuousLinearMap.le_opNorm (WithLp.toLp p x)

theorem lpMatrixNorm_le_iff {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    lpMatrixNorm p A ≤ C ↔
      ∀ x : Fin n → ℝ, ‖WithLp.toLp p (A *ᵥ x)‖ ≤ C * ‖WithLp.toLp p x‖ := by
  rw [lpMatrixNorm_def, ContinuousLinearMap.opNorm_le_iff hC]
  exact ⟨fun h x ↦ h (WithLp.toLp p x), fun h x ↦ h (WithLp.ofLp x)⟩

theorem lpMatrixNorm_mul {m n r : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    lpMatrixNorm p (A * B) ≤ lpMatrixNorm p A * lpMatrixNorm p B := by
  refine (lpMatrixNorm_le_iff p (A * B)
    (mul_nonneg (lpMatrixNorm_nonneg p A) (lpMatrixNorm_nonneg p B))).mpr fun x ↦ ?_
  rw [← mulVec_mulVec, mul_assoc]
  exact (lpMatrixNorm_apply_le p A (B *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (lpMatrixNorm_apply_le p B x) (lpMatrixNorm_nonneg p A))

/-- The generalized $\ell_p$ ergodicity coefficient
$\tau_p(\mathcal{K}, A) = \sup_{\|z\|_p \le 1,\, z \perp \mathcal{K}} \|A^\top z\|_p$
(Definition ). -/
noncomputable def ergodicityCoeffLpSubspace {m n : ℕ} (p : ℝ≥0∞)
    (K : Submodule ℝ (Fin m → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin m → ℝ, ‖WithLp.toLp p x‖ ≤ 1 ∧ x ∈ orthComplement K ∧
    r = ‖WithLp.toLp p (Aᵀ *ᵥ x)‖}

theorem ergodicityCoeffLpSubspace_def {m n : ℕ} (p : ℝ≥0∞)
    (K : Submodule ℝ (Fin m → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ) :
    ergodicityCoeffLpSubspace p K A =
      sSup {r : ℝ | ∃ x : Fin m → ℝ, ‖WithLp.toLp p x‖ ≤ 1 ∧ x ∈ orthComplement K ∧
        r = ‖WithLp.toLp p (Aᵀ *ᵥ x)‖} := rfl

/-- The vector-parameterized $\ell_p$ ergodicity coefficient $\tau_p(v, A)$, coinciding with
`ergodicityCoeffLpSubspace p (Submodule.span ℝ {v}) A`. -/
noncomputable def ergodicityCoeffLp {m n : ℕ} (p : ℝ≥0∞)
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin m → ℝ, ‖WithLp.toLp p x‖ ≤ 1 ∧ dotProduct v x = 0 ∧
    r = ‖WithLp.toLp p (Aᵀ *ᵥ x)‖}

theorem ergodicityCoeffLp_def {m n : ℕ} (p : ℝ≥0∞)
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ergodicityCoeffLp p v A =
      sSup {r : ℝ | ∃ x : Fin m → ℝ, ‖WithLp.toLp p x‖ ≤ 1 ∧ dotProduct v x = 0 ∧
        r = ‖WithLp.toLp p (Aᵀ *ᵥ x)‖} := rfl

theorem ergodicityCoeffLp_eq_subspace {m n : ℕ} (p : ℝ≥0∞)
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ergodicityCoeffLp p v A = ergodicityCoeffLpSubspace p (Submodule.span ℝ {v}) A := by
  simp only [ergodicityCoeffLp_def, ergodicityCoeffLpSubspace_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, mem_orthComplement_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, hx, hvx, rfl⟩
    refine ⟨x, hx, ?_, rfl⟩
    rintro w ⟨c, rfl⟩
    rw [smul_dotProduct, smul_eq_mul, hvx, mul_zero]
  · rintro ⟨x, hx, hvx, rfl⟩
    exact ⟨x, hx, hvx v ⟨1, one_smul ℝ v⟩, rfl⟩

private theorem continuous_dotProduct_left {m : ℕ} (v : Fin m → ℝ) :
    Continuous fun x : Fin m → ℝ ↦ dotProduct v x := by
  let C : NNReal := ⟨∑ i : Fin m, |v i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  refine LipschitzWith.continuous (K := C) fun x y ↦ ?_
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← dotProduct_sub, dotProduct,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
  have h1 : |∑ i : Fin m, v i * (x - y) i| ≤ ∑ i : Fin m, |v i * (x - y) i| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i : Fin m, |v i * (x - y) i| ≤ (C : ℝ) * ‖x - y‖ := by
    calc ∑ i : Fin m, |v i * (x - y) i|
        = ∑ i : Fin m, |v i| * |(x - y) i| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin m, |v i| * ‖x - y‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs ((x - y) i)) ▸ norm_le_pi_norm _ i)
          (abs_nonneg _)
      _ = (C : ℝ) * ‖x - y‖ := by rw [← Finset.sum_mul]; rfl
  exact ENNReal.ofReal_le_ofReal (h1.trans h2)

private theorem isCompact_lp_orth_unitBall {m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Fin m → ℝ) :
    IsCompact {x : Fin m → ℝ | ‖WithLp.toLp p x‖ ≤ 1 ∧ dotProduct v x = 0} := by
  have hp_cont : Continuous fun x : Fin m → ℝ ↦ ‖WithLp.toLp p x‖ :=
    continuous_norm.comp (WithLp.linearEquiv p ℝ (Fin m → ℝ)).symm.continuous_of_finiteDimensional
  have hd_cont : Continuous fun x : Fin m → ℝ ↦ dotProduct v x := continuous_dotProduct_left v
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨(isClosed_le hp_cont continuous_const).inter
    (isClosed_eq hd_cont continuous_const), ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  calc ‖x i‖ ≤ ‖WithLp.toLp p x‖ := PiLp.norm_apply_le (WithLp.toLp p x) i
    _ ≤ 1 := hx.1

private theorem image_lp_orth_unitBall_eq_set {m n : ℕ} (p : ℝ≥0∞)
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (fun x : Fin m → ℝ ↦ ‖WithLp.toLp p (Aᵀ *ᵥ x)‖) ''
      {x : Fin m → ℝ | ‖WithLp.toLp p x‖ ≤ 1 ∧ dotProduct v x = 0} =
      {r : ℝ | ∃ x : Fin m → ℝ, ‖WithLp.toLp p x‖ ≤ 1 ∧ dotProduct v x = 0 ∧
        r = ‖WithLp.toLp p (Aᵀ *ᵥ x)‖} := by
  ext r
  simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hxr⟩ ↦ ⟨x, hx1, hx2, hxr.symm⟩,
    fun ⟨x, hx1, hx2, hrx⟩ ↦ ⟨x, ⟨hx1, hx2⟩, hrx.symm⟩⟩

/-- The $\ell_p$ ergodicity coefficient supremum is attained. -/
theorem exists_isMaxOn_ergodicityCoeffLp {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ x : Fin m → ℝ, ‖WithLp.toLp p x‖ ≤ 1 ∧ dotProduct v x = 0 ∧
      ergodicityCoeffLp p v A = ‖WithLp.toLp p (Aᵀ *ᵥ x)‖ := by
  let S : Set (Fin m → ℝ) := {x | ‖WithLp.toLp p x‖ ≤ 1 ∧ dotProduct v x = 0}
  have hcomp : IsCompact S := isCompact_lp_orth_unitBall p v
  have hne : S.Nonempty := ⟨0, by simp [S]⟩
  have hp_cont : Continuous fun x : Fin n → ℝ ↦ ‖WithLp.toLp p x‖ :=
    continuous_norm.comp (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm.continuous_of_finiteDimensional
  have hf_cont : Continuous fun x : Fin m → ℝ ↦ ‖WithLp.toLp p (Aᵀ *ᵥ x)‖ :=
    hp_cont.comp (Matrix.mulVecLin Aᵀ).continuous_of_finiteDimensional
  obtain ⟨x₀, hx₀S, hmax⟩ := hcomp.exists_isMaxOn hne hf_cont.continuousOn
  have hbdd : BddAbove {r : ℝ | ∃ x : Fin m → ℝ, ‖WithLp.toLp p x‖ ≤ 1 ∧ dotProduct v x = 0 ∧
      r = ‖WithLp.toLp p (Aᵀ *ᵥ x)‖} := by
    rw [← image_lp_orth_unitBall_eq_set]
    exact hcomp.bddAbove_image hf_cont.continuousOn
  refine ⟨x₀, hx₀S.1, hx₀S.2, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨‖WithLp.toLp p (Aᵀ *ᵥ x₀)‖, ⟨x₀, hx₀S.1, hx₀S.2, rfl⟩⟩ ?_
    rintro r ⟨x, hxp, hxv, rfl⟩
    exact hmax ⟨hxp, hxv⟩
  · exact le_csSup hbdd ⟨x₀, hx₀S.1, hx₀S.2, rfl⟩

theorem ergodicityCoeffLp_nonneg {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ ergodicityCoeffLp p v A := by
  obtain ⟨x, _, _, hxeq⟩ := exists_isMaxOn_ergodicityCoeffLp p v A
  rw [hxeq]
  exact norm_nonneg _

theorem le_ergodicityCoeffLp {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {v : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin m → ℝ}
    (hxp : ‖WithLp.toLp p x‖ ≤ 1) (hxv : dotProduct v x = 0) :
    ‖WithLp.toLp p (Aᵀ *ᵥ x)‖ ≤ ergodicityCoeffLp p v A := by
  let S : Set (Fin m → ℝ) := {y | ‖WithLp.toLp p y‖ ≤ 1 ∧ dotProduct v y = 0}
  have hcomp : IsCompact S := isCompact_lp_orth_unitBall p v
  have hp_cont : Continuous fun y : Fin n → ℝ ↦ ‖WithLp.toLp p y‖ :=
    continuous_norm.comp (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm.continuous_of_finiteDimensional
  have hf_cont : Continuous fun y : Fin m → ℝ ↦ ‖WithLp.toLp p (Aᵀ *ᵥ y)‖ :=
    hp_cont.comp (Matrix.mulVecLin Aᵀ).continuous_of_finiteDimensional
  have hbdd : BddAbove {r : ℝ | ∃ y : Fin m → ℝ, ‖WithLp.toLp p y‖ ≤ 1 ∧ dotProduct v y = 0 ∧
      r = ‖WithLp.toLp p (Aᵀ *ᵥ y)‖} := by
    rw [← image_lp_orth_unitBall_eq_set]
    exact hcomp.bddAbove_image hf_cont.continuousOn
  exact le_csSup hbdd ⟨x, hxp, hxv, rfl⟩

/-- For row-stochastic matrices, $\tau_p(A) = \tau_p(\mathbf{1}_n, A)$. -/
noncomputable def stochErgodicityCoeffLp {n : ℕ} (p : ℝ≥0∞)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ergodicityCoeffLp p (onesVec n) A

theorem stochErgodicityCoeffLp_def {n : ℕ} (p : ℝ≥0∞)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    stochErgodicityCoeffLp p A = ergodicityCoeffLp p (onesVec n) A := rfl

/-- The $\ell_p$ deflated induced norm / $p$-optimal deflation
$|A|_p = \Psi_p(\mathbf{1}_m, A) = \inf_{c \in \mathbb{R}^n} \|A - v c^\top\|_p$
(Definition ). -/
noncomputable def deflatedInducedNorm {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ c : Fin n → ℝ, r = lpMatrixNorm p (A - Matrix.vecMulVec v c)}

theorem deflatedInducedNorm_def {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    deflatedInducedNorm p v A =
      sInf {r : ℝ | ∃ c : Fin n → ℝ, r = lpMatrixNorm p (A - Matrix.vecMulVec v c)} := rfl

theorem deflatedInducedNorm_le {m n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    deflatedInducedNorm p v A ≤ lpMatrixNorm p (A - Matrix.vecMulVec v c) := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, rfl⟩
  rintro r ⟨c', rfl⟩
  exact lpMatrixNorm_nonneg p _

/-! ### 6. Subspace orthogonal projection and graph Laplacian -/

/-- Orthogonal projection map $\Pi_\perp : \mathbb{R}^n \to \mathbb{R}^n$ onto
$\mathcal{K}^\perp$. -/
noncomputable def orthProjMap {n : ℕ} (K : Submodule ℝ (Fin n → ℝ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let K' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := K.map e.toLinearMap
  e.symm.toLinearMap.comp (K'ᗮ.starProjection.toLinearMap.comp e.toLinearMap)

/-- Orthogonal projection matrix $\Pi_\perp \in \mathbb{R}^{n \times n}$ onto
$\mathcal{K}^\perp$. -/
noncomputable def orthProjMatrix {n : ℕ} (K : Submodule ℝ (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) (orthProjMap K)

/-- The out-degree Laplacian matrix $L = \mathrm{diag}(A \mathbf{1}_n) - A$ of a weighted
adjacency matrix $A \in \mathbb{R}^{n \times n}$. -/
def adjacencyLaplacian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (A *ᵥ onesVec n) - A

theorem adjacencyLaplacian_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    adjacencyLaplacian A = Matrix.diagonal (A *ᵥ onesVec n) - A := rfl

/-- For `0 < n`, the $\Pi_n$-weighted seminorm has kernel equal to `ℝ ∙ onesVec n`. -/
theorem seminormKernel_weightedSeminorm_centeringProj {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    seminormKernel (weightedSeminorm p (centeringProj n)) = Submodule.span ℝ {onesVec n} := by
  ext x
  rw [mem_seminormKernel_weightedSeminorm_iff, Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · refine ⟨avgVec x, funext fun i ↦ ?_⟩
    have hi := congrFun h i
    rw [centeringProj_mulVec_apply hn x i, Pi.zero_apply, sub_eq_zero] at hi
    simp [onesVec, hi]
  · rw [← hc, centeringProj_def, mulVec_smul, orthProjVec_mulVec_self, smul_zero]

end WeightedAndInduced

end Papers.arxiv_2201_03103
