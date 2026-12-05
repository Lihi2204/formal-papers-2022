module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Antoine Maillard, Nikita
   Zhivotovskiy, "A remark on Kashin's discrepancy argument and partial coloring in the Komlós
   conjecture", arXiv:2206.08734, https://arxiv.org/abs/2206.08734. Original paper copyright (c)
   2022 Afonso S. Bandeira, Antoine Maillard, Nikita Zhivotovskiy (retained under CC BY 4.0),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.SetSystem
public import PaperLib.NumberTheory.GeometryOfNumbers.Vaaler

import PaperLib.NumberTheory.GeometryOfNumbers.VanDerCorput
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2206_08734.Vaaler
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Kashin's Partial Coloring Theorem

This module formalizes Kashin's partial coloring theorem and its complete
proof from Afonso S. Bandeira, Antoine Maillard, and Nikita Zhivotovskiy, *A remark on Kashin's
discrepancy argument and partial coloring in the Komlós conjecture* (`arXiv:2206.08734`),
building on Vaaler's cube-slicing inequality and Van der Corput's convex body theorem.

Given $n \ge 1$, $m \in \mathbb{N}$, and vectors $x_1, \dots, x_m \in \mathbb{R}^n$ with
$\sum_{i=1}^m \|x_i\|_2^2 \le m$, Kashin's geometric argument considers the symmetric convex
level set
$E_\lambda = \{z \in [-1, 1]^n : \max_i |\langle z, x_i \rangle| \le \lambda^{-1} \sqrt{m/n}\}$,
lower bounds $\mathrm{vol}(E_\lambda)$ via Vaaler's theorem applied to an $(m + n) \times n$
block matrix $A$ of rank $n$ and the trace-determinant inequality for $A^\top A$, and compares the
resulting Van der Corput nonzero integer lattice point count in $(2 - \delta) E_\lambda$ against
the cardinality of $\{-1, 0, 1\}$-vectors with $\ell_1$-norm at most $n/6$.

## Main declarations

- `Papers.arxiv_2206_08734.kashinLevelSet`, `Papers.arxiv_2206_08734.kashinLevelSet_def`,
  `Papers.arxiv_2206_08734.mem_kashinLevelSet_iff`,
  `Papers.arxiv_2206_08734.neg_mem_kashinLevelSet`,
  `Papers.arxiv_2206_08734.convex_kashinLevelSet`,
  `Papers.arxiv_2206_08734.isCompact_kashinLevelSet`: the level set
  $E_\lambda \subseteq \mathbb{R}^n$ and its symmetry, convexity, and compactness.
- `Papers.arxiv_2206_08734.kashinMatrix`, `Papers.arxiv_2206_08734.kashinMatrix_def`,
  `Papers.arxiv_2206_08734.kashinMatrix_addLeft`,
  `Papers.arxiv_2206_08734.kashinMatrix_addRight`,
  `Papers.arxiv_2206_08734.kashinMatrix_rank`,
  `Papers.arxiv_2206_08734.mulVec_kashinMatrix_mem_halfUnitCube_iff`,
  `Papers.arxiv_2206_08734.det_transpose_mul_kashinMatrix_le`: the $(m + n) \times n$ block
  matrix $A$, full column rank $n$, cube-preimage equivalence with $E_\lambda$, and Gram determinant
  bound.
- `Papers.arxiv_2206_08734.kashinDelta`, `Papers.arxiv_2206_08734.kashinLambda`,
  `Papers.arxiv_2206_08734.kashinConst`,
  `Papers.arxiv_2206_08734.two_pow_mul_dilated_lt_volume_real_dilated_kashinLevelSet`: concrete
  parameters $\delta = 1/100$, $\lambda = 1/10$, $c = 199/10$, and the dilated volume lower bound.
- `Papers.arxiv_2206_08734.isPartialSignVector_of_int_mem_dilated_kashinLevelSet`,
  `Papers.arxiv_2206_08734.two_mul_floor_le_ncard_nonzero_int_mem_dilated_kashinLevelSet`,
  `Papers.arxiv_2206_08734.smallL1PartialSignVecs`,
  `Papers.arxiv_2206_08734.card_smallL1PartialSignVecs_eq`,
  `Papers.arxiv_2206_08734.card_smallL1PartialSignVecs_le_twelve_exp`,
  `Papers.arxiv_2206_08734.twelve_mul_exp_rpow_lt_two_mul_floor`: Van der Corput lattice-point
  count, small-$\ell_1$ partial sign-vector counting bound, and exponential comparison.
- `Papers.arxiv_2206_08734.kashin_partial_coloring_explicit`,
  `Papers.arxiv_2206_08734.kashin_partial_coloring`: Kashin's partial coloring theorem with
  explicit constant $199/10$ and existential constant $c > 0$.
- `Papers.arxiv_2206_08734.kashinWitnessVecsFin6`,
  `Papers.arxiv_2206_08734.kashin_partial_coloring_witness_fin6`: concrete non-degenerate
  $6 \times 6$ unit-norm witness.

## Source correspondence

Corresponds to `main.tex` (lines 87–93 and 160–180):
- `\label{thm:kashin}`: `Papers.arxiv_2206_08734.kashin_partial_coloring_explicit`,
  `Papers.arxiv_2206_08734.kashin_partial_coloring`.
- Level set $E_\lambda$ and matrix $A$ (lines 160–170):
  `Papers.arxiv_2206_08734.kashinLevelSet`, `Papers.arxiv_2206_08734.kashinMatrix`,
  `Papers.arxiv_2206_08734.kashinMatrix_rank`,
  `Papers.arxiv_2206_08734.mulVec_kashinMatrix_mem_halfUnitCube_iff`,
  `Papers.arxiv_2206_08734.det_transpose_mul_kashinMatrix_le`.
- Parameter choice, Vaaler volume lower bound, Van der Corput integer-point count, and binomial
  counting comparison (lines 172–180):
  `Papers.arxiv_2206_08734.two_pow_mul_dilated_lt_volume_real_dilated_kashinLevelSet`,
  `Papers.arxiv_2206_08734.two_mul_floor_le_ncard_nonzero_int_mem_dilated_kashinLevelSet`,
  `Papers.arxiv_2206_08734.smallL1PartialSignVecs`,
  `Papers.arxiv_2206_08734.card_smallL1PartialSignVecs_eq`,
  `Papers.arxiv_2206_08734.card_smallL1PartialSignVecs_le_twelve_exp`,
  `Papers.arxiv_2206_08734.twelve_mul_exp_rpow_lt_two_mul_floor`.

## Formalization Notes

- **Line 176 (nonzero integer point count in $(2 - \delta) E_\lambda$)**: the text states that
  $(2 - \delta) E_\lambda$ (with $\delta = 0.01$) contains at least $2(2 - \delta)^n (1 - \delta)^n$
  nonzero integer points. At $n = 1$, $2(2 - \delta)(1 - \delta) = 3.9402 > 2$, whereas
  $(2 - \delta) E_\lambda \subseteq [-1.99, 1.99]$ contains only $2$ nonzero integer points
  ($\pm 1$). Replacing the lower bound by $2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$ aligns
  with Van der Corput's convex body theorem and suffices for the subsequent counting step
  $(12 e)^{n/6} < 2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$ for all $n \ge 1$.
-/

public section

namespace Papers.arxiv_2206_08734

open scoped ENNReal Matrix Pointwise

/-! ### Section 1: Level Set $E_\lambda$ and Block Matrix $A$ -/

section LevelSetAndMatrix

/-- The symmetric convex level set
$E_\lambda = \{z \in \mathbb{R}^n : \|z\|_\infty \le 1 \text{ and }
\forall i,\, |\langle z, x_i \rangle| \le \lambda^{-1} \sqrt{m / n}\}$. -/
def kashinLevelSet {m n : ℕ} (x : Fin m → Fin n → ℝ) (lam : ℝ) : Set (Fin n → ℝ) :=
  {z | (∀ j, |z j| ≤ 1) ∧
    ∀ i : Fin m, |∑ j : Fin n, z j * x i j| ≤ (1 / lam) * Real.sqrt ((m : ℝ) / (n : ℝ))}

/-- Definitional unfolding of `Papers.arxiv_2206_08734.kashinLevelSet`. -/
theorem kashinLevelSet_def {m n : ℕ} (x : Fin m → Fin n → ℝ) (lam : ℝ) :
    kashinLevelSet x lam =
      {z : Fin n → ℝ | (∀ j, |z j| ≤ 1) ∧
        ∀ i : Fin m, |∑ j : Fin n, z j * x i j| ≤ (1 / lam) * Real.sqrt ((m : ℝ) / (n : ℝ))} :=
  (rfl)

/-- Membership characterization for `Papers.arxiv_2206_08734.kashinLevelSet`. -/
@[simp, grind =]
theorem mem_kashinLevelSet_iff {m n : ℕ} {x : Fin m → Fin n → ℝ} {lam : ℝ} {z : Fin n → ℝ} :
    z ∈ kashinLevelSet x lam ↔
      (∀ j, |z j| ≤ 1) ∧
      ∀ i : Fin m, |∑ j : Fin n, z j * x i j| ≤ (1 / lam) * Real.sqrt ((m : ℝ) / (n : ℝ)) :=
  Iff.rfl

/-- `Papers.arxiv_2206_08734.kashinLevelSet` is symmetric about the origin. -/
theorem neg_mem_kashinLevelSet {m n : ℕ} {x : Fin m → Fin n → ℝ} {lam : ℝ} {z : Fin n → ℝ}
    (hz : z ∈ kashinLevelSet x lam) : -z ∈ kashinLevelSet x lam := by
  rw [mem_kashinLevelSet_iff] at hz ⊢
  refine ⟨fun j ↦ by simpa using hz.1 j, fun i ↦ ?_⟩
  have hsum : ∑ j : Fin n, (-z) j * x i j = -(∑ j : Fin n, z j * x i j) := by
    simp [Finset.sum_neg_distrib]
  rw [hsum, abs_neg]
  exact hz.2 i

/-- `Papers.arxiv_2206_08734.kashinLevelSet` is convex over $\mathbb{R}$. -/
theorem convex_kashinLevelSet {m n : ℕ} (x : Fin m → Fin n → ℝ) (lam : ℝ) :
    Convex ℝ (kashinLevelSet x lam) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_kashinLevelSet_iff] at hz₁ hz₂ ⊢
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · calc
      |(a • z₁ + b • z₂) j| = |a * z₁ j + b * z₂ j| := by simp
      _ ≤ |a * z₁ j| + |b * z₂ j| := abs_add_le _ _
      _ = a * |z₁ j| + b * |z₂ j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr; exacts [hz₁.1 j, hz₂.1 j]
      _ = 1 := by linarith
  · set R : ℝ := (1 / lam) * Real.sqrt ((m : ℝ) / (n : ℝ))
    have hlin :
        ∑ j : Fin n, (a • z₁ + b • z₂) j * x i j =
          a * (∑ j : Fin n, z₁ j * x i j) + b * (∑ j : Fin n, z₂ j * x i j) := by
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hlin]
    calc
      |a * (∑ j : Fin n, z₁ j * x i j) + b * (∑ j : Fin n, z₂ j * x i j)|
        ≤ |a * (∑ j : Fin n, z₁ j * x i j)| + |b * (∑ j : Fin n, z₂ j * x i j)| :=
          abs_add_le _ _
      _ = a * |∑ j : Fin n, z₁ j * x i j| + b * |∑ j : Fin n, z₂ j * x i j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R := by gcongr; exacts [hz₁.2 i, hz₂.2 i]
      _ = R := by rw [← add_mul, hab, one_mul]

/-- `Papers.arxiv_2206_08734.kashinLevelSet` is compact in `Fin n → ℝ`. -/
theorem isCompact_kashinLevelSet {m n : ℕ} (x : Fin m → Fin n → ℝ) (lam : ℝ) :
    IsCompact (kashinLevelSet x lam) := by
  let box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1
  have hbox_cpt : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : kashinLevelSet x lam ⊆ box := by
    intro z hz j _
    exact abs_le.mp ((mem_kashinLevelSet_iff.mp hz).1 j)
  have hclosed_box : IsClosed {z : Fin n → ℝ | ∀ j : Fin n, |z j| ≤ 1} := by
    rw [show {z : Fin n → ℝ | ∀ j : Fin n, |z j| ≤ 1} =
        ⋂ j : Fin n, {z : Fin n → ℝ | |z j| ≤ 1} from by ext z; simp]
    refine isClosed_iInter fun j ↦ ?_
    have hcont : Continuous (fun z : Fin n → ℝ ↦ |z j|) := by fun_prop
    exact isClosed_Iic.preimage hcont
  have hclosed_lin :
      IsClosed
        {z : Fin n → ℝ |
          ∀ i : Fin m, |∑ j : Fin n, z j * x i j| ≤ (1 / lam) * Real.sqrt ((m : ℝ) / (n : ℝ))} := by
    rw [show {z : Fin n → ℝ |
        ∀ i : Fin m, |∑ j : Fin n, z j * x i j| ≤ (1 / lam) * Real.sqrt ((m : ℝ) / (n : ℝ))} =
        ⋂ i : Fin m, {z : Fin n → ℝ |
          |∑ j : Fin n, z j * x i j| ≤ (1 / lam) * Real.sqrt ((m : ℝ) / (n : ℝ))} from by
      ext z; simp]
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous (fun z : Fin n → ℝ ↦ |∑ j : Fin n, z j * x i j|) := by fun_prop
    exact isClosed_Iic.preimage hcont
  have heq : kashinLevelSet x lam =
      {z : Fin n → ℝ | ∀ j : Fin n, |z j| ≤ 1} ∩ {z : Fin n → ℝ |
        ∀ i : Fin m, |∑ j : Fin n, z j * x i j| ≤ (1 / lam) * Real.sqrt ((m : ℝ) / (n : ℝ))} := by
    ext z
    simp
  exact hbox_cpt.of_isClosed_subset (heq ▸ hclosed_box.inter hclosed_lin) hsub

/-- The $(m + n) \times n$ matrix whose first $m$ rows are $\frac{\lambda}{2}\sqrt{n/m}\, x_i$
and whose remaining $n$ rows are $\frac{1}{2} e_i^\top$. -/
noncomputable def kashinMatrix {m n : ℕ} (x : Fin m → Fin n → ℝ) (lam : ℝ) :
    Matrix (Fin (m + n)) (Fin n) ℝ :=
  Matrix.of fun r j ↦
    Fin.addCases
      (fun i ↦ (lam / 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) * x i j)
      (fun i' ↦ if i' = j then (1 / 2 : ℝ) else 0) r

/-- Definitional unfolding of `Papers.arxiv_2206_08734.kashinMatrix`. -/
theorem kashinMatrix_def {m n : ℕ} (x : Fin m → Fin n → ℝ) (lam : ℝ) :
    kashinMatrix x lam =
      Matrix.of fun r j ↦
        Fin.addCases
          (fun i ↦ (lam / 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) * x i j)
          (fun i' ↦ if i' = j then (1 / 2 : ℝ) else 0) r :=
  (rfl)

/-- Upper-block row evaluation of `Papers.arxiv_2206_08734.kashinMatrix`. -/
@[simp, grind =]
theorem kashinMatrix_addLeft {m n : ℕ} (x : Fin m → Fin n → ℝ) (lam : ℝ)
    (i : Fin m) (j : Fin n) :
    kashinMatrix x lam (Fin.castAdd n i) j =
      (lam / 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) * x i j := by
  simp [kashinMatrix]

/-- Lower-block row evaluation of `Papers.arxiv_2206_08734.kashinMatrix`. -/
@[simp, grind =]
theorem kashinMatrix_addRight {m n : ℕ} (x : Fin m → Fin n → ℝ) (lam : ℝ)
    (i' j : Fin n) :
    kashinMatrix x lam (Fin.natAdd m i') j =
      if i' = j then (1 / 2 : ℝ) else 0 := by
  simp [kashinMatrix]

/-- Unconditionally, `Papers.arxiv_2206_08734.kashinMatrix x lam` has full column rank $n$. -/
theorem kashinMatrix_rank {m n : ℕ} (x : Fin m → Fin n → ℝ) (lam : ℝ) :
    (kashinMatrix x lam).rank = n := by
  refine ((Matrix.rank_eq_card_iff_linearIndependent_col (kashinMatrix x lam)).mpr ?_).trans
    (Fintype.card_fin n)
  rw [Fintype.linearIndependent_iff]
  intro c hc j₀
  have hj := congrFun hc (Fin.natAdd m j₀)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col_apply,
    kashinMatrix_addRight, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    at hj
  linarith

/-- For $\lambda > 0$ and $m, n \ge 1$, $A z \in [-1/2, 1/2]^{m+n}$ if and only if
$z \in E_\lambda$. -/
theorem mulVec_kashinMatrix_mem_halfUnitCube_iff {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hm : 0 < m) (hn : 0 < n) (x : Fin m → Fin n → ℝ) (z : Fin n → ℝ) :
    kashinMatrix x lam *ᵥ z ∈ Matrix.halfUnitCube (Fin (m + n)) ↔
      z ∈ kashinLevelSet x lam := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / (m : ℝ)) := Real.sqrt_pos.mpr (div_pos hn_pos hm_pos)
  have hc_pos : 0 < (lam / 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) := by positivity
  have hinv_eq :
      (1 / 2 : ℝ) / ((lam / 2) * Real.sqrt ((n : ℝ) / (m : ℝ))) =
        (1 / lam) * Real.sqrt ((m : ℝ) / (n : ℝ)) := by
    have hsqrt_inv : Real.sqrt ((m : ℝ) / (n : ℝ)) = (Real.sqrt ((n : ℝ) / (m : ℝ)))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hsqrt_inv]
    field_simp [hlam.ne', hsqrt_pos.ne']
  rw [Matrix.mem_halfUnitCube_iff, Fin.forall_fin_add, mem_kashinLevelSet_iff, and_comm]
  refine and_congr ?_ ?_
  · refine forall_congr' fun j ↦ ?_
    have hrow : (kashinMatrix x lam *ᵥ z) (Fin.natAdd m j) = (1 / 2 : ℝ) * z j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hrow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    constructor <;> intro h <;> linarith
  · refine forall_congr' fun i ↦ ?_
    have hrow :
        (kashinMatrix x lam *ᵥ z) (Fin.castAdd n i) =
          ((lam / 2) * Real.sqrt ((n : ℝ) / (m : ℝ))) * (∑ j : Fin n, z j * x i j) := by
      simp only [Matrix.mulVec, dotProduct, kashinMatrix_addLeft, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrow, abs_mul, abs_of_pos hc_pos, ← le_div_iff₀' hc_pos, hinv_eq]

/-- Gram determinant bound for `Papers.arxiv_2206_08734.kashinMatrix`: for $m, n \ge 1$ and
$\sum_{i=1}^m \|x_i\|_2^2 \le m$, $\det(A^\top A) \le ((\lambda^2 + 1) / 4)^n$. -/
theorem det_transpose_mul_kashinMatrix_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : Fin m → Fin n → ℝ) (lam : ℝ)
    (hx : ∑ i : Fin m, ‖WithLp.toLp 2 (x i)‖ ^ 2 ≤ (m : ℝ)) :
    ((kashinMatrix x lam)ᵀ * kashinMatrix x lam).det ≤ ((lam ^ 2 + 1) / 4) ^ n := by
  let A := kashinMatrix x lam
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hdet := hpsd.det_le_trace_div_card_pow
  rw [Fintype.card_fin] at hdet
  have htr : (Aᵀ * A).trace =
      (lam ^ 2 / 4) * ((n : ℝ) / (m : ℝ)) * (∑ i : Fin m, ‖WithLp.toLp 2 (x i)‖ ^ 2) +
        (n : ℝ) / 4 := by
    rw [Matrix.trace, Finset.sum_congr rfl fun j _ ↦ Matrix.diag_apply (Aᵀ * A) j]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    rw [Fin.sum_univ_add]
    have hleft :
        ∑ i : Fin m, ∑ j : Fin n, A (Fin.castAdd n i) j * A (Fin.castAdd n i) j =
          (lam ^ 2 / 4) * ((n : ℝ) / (m : ℝ)) *
            (∑ i : Fin m, ‖WithLp.toLp 2 (x i)‖ ^ 2) := by
      have hterm : ∀ i : Fin m,
          ∑ j : Fin n, A (Fin.castAdd n i) j * A (Fin.castAdd n i) j =
            (lam ^ 2 / 4) * ((n : ℝ) / (m : ℝ)) * ‖WithLp.toLp 2 (x i)‖ ^ 2 := by
        intro i
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [A]
        rw [kashinMatrix_addLeft, sq_abs]
        have hsq : Real.sqrt ((n : ℝ) / (m : ℝ)) * Real.sqrt ((n : ℝ) / (m : ℝ)) =
            (n : ℝ) / (m : ℝ) := Real.mul_self_sqrt (by positivity)
        calc
          ((lam / 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) * x i j) *
              ((lam / 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) * x i j)
            = (lam ^ 2 / 4) *
                (Real.sqrt ((n : ℝ) / (m : ℝ)) * Real.sqrt ((n : ℝ) / (m : ℝ))) *
                (x i j) ^ 2 := by ring
          _ = (lam ^ 2 / 4) * ((n : ℝ) / (m : ℝ)) * (x i j) ^ 2 := by rw [hsq]
      simp_rw [hterm, ← Finset.mul_sum]
    have hright :
        ∑ i' : Fin n, ∑ j : Fin n, A (Fin.natAdd m i') j * A (Fin.natAdd m i') j =
          (n : ℝ) / 4 := by
      have hterm : ∀ i' : Fin n,
          ∑ j : Fin n, A (Fin.natAdd m i') j * A (Fin.natAdd m i') j = (1 / 4 : ℝ) := by
        intro i'
        dsimp [A]
        simp [kashinMatrix_addRight]
        norm_num
      simp_rw [hterm]
      simp [div_eq_mul_inv]
    rw [hleft, hright]
  have htr_nonneg : 0 ≤ (Aᵀ * A).trace := by
    rw [htr]
    positivity
  have htr_le : (Aᵀ * A).trace ≤ (n : ℝ) * ((lam ^ 2 + 1) / 4) := by
    rw [htr]
    calc
      (lam ^ 2 / 4) * ((n : ℝ) / (m : ℝ)) * (∑ i : Fin m, ‖WithLp.toLp 2 (x i)‖ ^ 2) +
          (n : ℝ) / 4
        ≤ (lam ^ 2 / 4) * ((n : ℝ) / (m : ℝ)) * (m : ℝ) + (n : ℝ) / 4 := by
          gcongr
      _ = (n : ℝ) * ((lam ^ 2 + 1) / 4) := by
          field_simp [hm_pos.ne']
  have hdiv_le : (Aᵀ * A).trace / (n : ℝ) ≤ (lam ^ 2 + 1) / 4 :=
    (div_le_iff₀ hn_pos).mpr (by simpa [mul_comm] using htr_le)
  exact hdet.trans (pow_le_pow_left₀ (div_nonneg htr_nonneg hn_pos.le) hdiv_le n)

end LevelSetAndMatrix

/-! ### Section 2: Concrete Parameters and Dilated Volume Lower Bound -/

section ParametersAndVolume

/-- Shrinkage parameter $\delta = 1 / 100$. -/
noncomputable def kashinDelta : ℝ := 1 / 100

/-- Definitional unfolding of `Papers.arxiv_2206_08734.kashinDelta`. -/
theorem kashinDelta_def : kashinDelta = 1 / 100 := (rfl)

/-- Level-set parameter $\lambda = 1 / 10$. -/
noncomputable def kashinLambda : ℝ := 1 / 10

/-- Definitional unfolding of `Papers.arxiv_2206_08734.kashinLambda`. -/
theorem kashinLambda_def : kashinLambda = 1 / 10 := (rfl)

/-- Explicit Kashin constant $(2 - \delta) / \lambda = 199 / 10$. -/
noncomputable def kashinConst : ℝ := (2 - kashinDelta) / kashinLambda

/-- Definitional unfolding of `Papers.arxiv_2206_08734.kashinConst`. -/
theorem kashinConst_def : kashinConst = (2 - kashinDelta) / kashinLambda := (rfl)

/-- Exact rational value of `Papers.arxiv_2206_08734.kashinConst`. -/
theorem kashinConst_eq : kashinConst = 199 / 10 := by
  norm_num [kashinConst, kashinDelta, kashinLambda]

/-- Volume lower bound on $(2 - \delta) E_\lambda$ via Vaaler's theorem: for $m, n \ge 1$ and
$\sum_{i=1}^m \|x_i\|_2^2 \le m$,
$2^n (2 - \delta)^n (1 - \delta)^n < \mathrm{vol}((2 - \delta) E_\lambda)$. -/
theorem two_pow_mul_dilated_lt_volume_real_dilated_kashinLevelSet {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (x : Fin m → Fin n → ℝ)
    (hx : ∑ i : Fin m, ‖WithLp.toLp 2 (x i)‖ ^ 2 ≤ (m : ℝ)) :
    (2 : ℝ) ^ n * ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n) <
      MeasureTheory.volume.real ((2 - kashinDelta) • kashinLevelSet x kashinLambda) := by
  let A := kashinMatrix x kashinLambda
  have hm_pos : 0 < m := hm
  have hn_pos : 0 < n := hn
  have hlam_pos : 0 < kashinLambda := by norm_num [kashinLambda]
  have hrank : A.rank = n := kashinMatrix_rank x kashinLambda
  have hli : LinearIndependent ℝ A.col :=
    (Matrix.rank_eq_card_iff_linearIndependent_col A).mp (hrank.trans (Fintype.card_fin n).symm)
  have hdet_pos : 0 < (Aᵀ * A).det := Matrix.det_transpose_mul_pos hli
  have hsqrt_pos : 0 < Real.sqrt (Aᵀ * A).det := Real.sqrt_pos.mpr hdet_pos
  have hvaaler := vaaler_volume_theorem A hrank
  have hpre :
      {z : Fin n → ℝ | A *ᵥ z ∈ Matrix.halfUnitCube (Fin (m + n))} =
        kashinLevelSet x kashinLambda := by
    ext z
    exact mulVec_kashinMatrix_mem_halfUnitCube_iff hlam_pos hm_pos hn_pos x z
  rw [hpre] at hvaaler
  have hdet_le := det_transpose_mul_kashinMatrix_le hm_pos hn_pos x kashinLambda hx
  have hsqrt_le : Real.sqrt (Aᵀ * A).det ≤ (Real.sqrt ((kashinLambda ^ 2 + 1) / 4)) ^ n := by
    calc
      Real.sqrt (Aᵀ * A).det
        ≤ Real.sqrt (((kashinLambda ^ 2 + 1) / 4) ^ n) := Real.sqrt_le_sqrt hdet_le
      _ = (Real.sqrt ((kashinLambda ^ 2 + 1) / 4)) ^ n := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm n 2,
          pow_mul, Real.sq_sqrt (by positivity)]
  have hnum_sqrt : Real.sqrt ((kashinLambda ^ 2 + 1) / 4) < 1 / (2 * (1 - kashinDelta)) := by
    rw [Real.sqrt_lt' (by norm_num [kashinDelta])]
    norm_num [kashinLambda, kashinDelta]
  have hbase_lt :
      2 * (1 - kashinDelta) < 1 / Real.sqrt ((kashinLambda ^ 2 + 1) / 4) := by
    have hsq_pos : 0 < Real.sqrt ((kashinLambda ^ 2 + 1) / 4) := by positivity
    rw [lt_div_iff₀ hsq_pos]
    have h2 : 0 < 2 * (1 - kashinDelta) := by norm_num [kashinDelta]
    exact (lt_div_iff₀' h2).mp hnum_sqrt
  have hpow_lt :
      (2 : ℝ) ^ n * (1 - kashinDelta) ^ n <
        MeasureTheory.volume.real (kashinLevelSet x kashinLambda) := by
    calc
      (2 : ℝ) ^ n * (1 - kashinDelta) ^ n
        = (2 * (1 - kashinDelta)) ^ n := (mul_pow 2 (1 - kashinDelta) n).symm
      _ < (1 / Real.sqrt ((kashinLambda ^ 2 + 1) / 4)) ^ n :=
        pow_lt_pow_left₀ hbase_lt (by norm_num [kashinDelta]) (Nat.ne_of_gt hn)
      _ = 1 / (Real.sqrt ((kashinLambda ^ 2 + 1) / 4)) ^ n := by rw [one_div_pow]
      _ ≤ 1 / Real.sqrt (Aᵀ * A).det := one_div_le_one_div_of_le hsqrt_pos hsqrt_le
      _ ≤ MeasureTheory.volume.real (kashinLevelSet x kashinLambda) := hvaaler
  have hscale :
      MeasureTheory.volume.real ((2 - kashinDelta) • kashinLevelSet x kashinLambda) =
        (2 - kashinDelta) ^ n * MeasureTheory.volume.real (kashinLevelSet x kashinLambda) := by
    have hc : 0 ≤ 2 - kashinDelta := by norm_num [kashinDelta]
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.addHaar_smul_of_nonneg _ hc,
      MeasureTheory.measureReal_def, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc n)]
  have hc_pow_pos : 0 < (2 - kashinDelta) ^ n := by
    have : 0 < 2 - kashinDelta := by norm_num [kashinDelta]
    positivity
  calc
    (2 : ℝ) ^ n * ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n)
      = (2 - kashinDelta) ^ n * ((2 : ℝ) ^ n * (1 - kashinDelta) ^ n) := by ring
    _ < (2 - kashinDelta) ^ n * MeasureTheory.volume.real (kashinLevelSet x kashinLambda) :=
      mul_lt_mul_of_pos_left hpow_lt hc_pow_pos
    _ = MeasureTheory.volume.real ((2 - kashinDelta) • kashinLevelSet x kashinLambda) :=
      hscale.symm

end ParametersAndVolume

/-! ### Section 3: Van der Corput Lattice Count and Small-$\ell_1$ Counting Bound -/

section LatticeAndCounting

/-- Every integer point in $(2 - \delta) E_\lambda$ has coordinates in $\{-1, 0, 1\}$. -/
private lemma int_mem_neg_one_zero_one_of_mem_dilated_kashinLevelSet {m n : ℕ}
    {x : Fin m → Fin n → ℝ} {z : Fin n → ℤ}
    (hz : (fun j ↦ (z j : ℝ)) ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda) :
    ∀ j : Fin n, z j ∈ ({-1, 0, 1} : Finset ℤ) := by
  rcases hz with ⟨w, hw, hwz⟩
  intro j
  have hzj : (2 - kashinDelta) * w j = (z j : ℝ) := congrFun hwz j
  have hwj : |w j| ≤ 1 := (mem_kashinLevelSet_iff.mp hw).1 j
  have hc : 0 ≤ 2 - kashinDelta := by norm_num [kashinDelta]
  have habs_lt : |(z j : ℝ)| < 2 := by
    calc
      |(z j : ℝ)| = |(2 - kashinDelta) * w j| := by rw [hzj]
      _ = (2 - kashinDelta) * |w j| := by rw [abs_mul, abs_of_nonneg hc]
      _ ≤ (2 - kashinDelta) * 1 := by gcongr
      _ < 2 := by norm_num [kashinDelta]
  have habs_int : |z j| < 2 := by exact_mod_cast habs_lt
  rw [abs_lt] at habs_int
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Every integer point in $(2 - \delta) E_\lambda$ casts to a partial sign vector in
$\{-1, 0, 1\}^n$. -/
theorem isPartialSignVector_of_int_mem_dilated_kashinLevelSet {m n : ℕ}
    {x : Fin m → Fin n → ℝ} {z : Fin n → ℤ}
    (hz : (fun j ↦ (z j : ℝ)) ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda) :
    Discrepancy.IsPartialSignVector (fun j ↦ (z j : ℝ)) := by
  rw [Discrepancy.isPartialSignVector_iff]
  intro j
  have hmem := int_mem_neg_one_zero_one_of_mem_dilated_kashinLevelSet hz j
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inr (Or.inl (by simp [h]))
  · exact Or.inl (by simp [h])

/-- Van der Corput nonzero integer-point count in $(2 - \delta) E_\lambda$: for $m, n \ge 1$ and
$\sum_{i=1}^m \|x_i\|_2^2 \le m$, the set of nonzero integer vectors in $(2 - \delta) E_\lambda$
is finite and has cardinality at least $2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$. -/
theorem two_mul_floor_le_ncard_nonzero_int_mem_dilated_kashinLevelSet {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (x : Fin m → Fin n → ℝ)
    (hx : ∑ i : Fin m, ‖WithLp.toLp 2 (x i)‖ ^ 2 ≤ (m : ℝ)) :
    let S : Set (Fin n → ℤ) :=
      {z : Fin n → ℤ | z ≠ 0 ∧
        (fun j ↦ (z j : ℝ)) ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda}
    S.Finite ∧ 2 * Nat.floor ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n) ≤ S.ncard := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let E := kashinLevelSet x kashinLambda
  let s : Set (Fin n → ℝ) := (2 - kashinDelta) • E
  let k : ℕ := Nat.floor ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n)
  have hbase_ge_one : 1 ≤ (2 - kashinDelta) * (1 - kashinDelta) := by
    norm_num [kashinDelta]
  have hprod_ge_one : 1 ≤ (2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n := by
    rw [← mul_pow]
    exact one_le_pow₀ hbase_ge_one
  have hk : 1 ≤ k := Nat.le_floor (by exact_mod_cast hprod_ge_one)
  have h_symm : ∀ y ∈ s, -y ∈ s := by
    rintro y ⟨w, hw, rfl⟩
    exact ⟨-w, neg_mem_kashinLevelSet hw, smul_neg _ w⟩
  have h_conv : Convex ℝ s := (convex_kashinLevelSet x kashinLambda).smul (2 - kashinDelta)
  have h_cpt : IsCompact s := (isCompact_kashinLevelSet x kashinLambda).smul (2 - kashinDelta)
  have hvol_lt := two_pow_mul_dilated_lt_volume_real_dilated_kashinLevelSet hm hn x hx
  have hk_le_real : (k : ℝ) ≤ (2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n :=
    Nat.floor_le (by positivity)
  have hvol_real_le : (k : ℝ) * (2 : ℝ) ^ n < MeasureTheory.volume.real s := by
    calc
      (k : ℝ) * (2 : ℝ) ^ n
        ≤ (2 : ℝ) ^ n * ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n) := by
          rw [mul_comm]
          gcongr
      _ < MeasureTheory.volume.real s := hvol_lt
  have hvol_enn : (k : ℝ≥0∞) * 2 ^ Fintype.card (Fin n) ≤ MeasureTheory.volume s := by
    have hofReal :
        ENNReal.ofReal ((k : ℝ) * (2 : ℝ) ^ n) ≤ ENNReal.ofReal (MeasureTheory.volume.real s) :=
      ENNReal.ofReal_le_ofReal hvol_real_le.le
    rw [MeasureTheory.ofReal_measureReal h_cpt.measure_lt_top.ne] at hofReal
    have hLHS :
        ENNReal.ofReal ((k : ℝ) * (2 : ℝ) ^ n) = (k : ℝ≥0∞) * 2 ^ Fintype.card (Fin n) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Fintype.card_fin]
    exact hLHS ▸ hofReal
  obtain ⟨hfin_all, hncard_all, -⟩ :=
    MeasureTheory.exists_finset_antipodalFree_int_vec_mem_of_mul_two_pow_le_volume
      hk h_symm h_conv h_cpt hvol_enn
  let S_all : Set (Fin n → ℤ) := {z : Fin n → ℤ | (fun j ↦ (z j : ℝ)) ∈ s}
  let S : Set (Fin n → ℤ) := {z : Fin n → ℤ | z ≠ 0 ∧ (fun j ↦ (z j : ℝ)) ∈ s}
  have hS_sub : S ⊆ S_all := fun _ hz ↦ hz.2
  have hfin_S : S.Finite := hfin_all.subset hS_sub
  have h0_mem : (0 : Fin n → ℤ) ∈ S_all := by
    refine ⟨0, ?_, by ext; simp⟩
    rw [mem_kashinLevelSet_iff]
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, abs_zero]
    have hlam_nonneg : 0 ≤ 1 / kashinLambda := by norm_num [kashinLambda]
    exact mul_nonneg hlam_nonneg (Real.sqrt_nonneg _)
  have hS_ins : S_all = insert (0 : Fin n → ℤ) S := by
    ext z
    simp only [S_all, S, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · intro hz
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      · exact Or.inr ⟨hz0, hz⟩
    · rintro (rfl | ⟨_, hz⟩)
      · exact h0_mem
      · exact hz
  have h0_notMem : (0 : Fin n → ℤ) ∉ S := fun h ↦ h.1 rfl
  have hncard_eq : S_all.ncard = S.ncard + 1 := by
    rw [hS_ins, Set.ncard_insert_of_notMem h0_notMem hfin_S]
  have hncard_all' : 2 * k + 1 ≤ S_all.ncard := hncard_all
  refine ⟨hfin_S, ?_⟩
  change 2 * k ≤ S.ncard
  omega

/-- The finite set of partial sign vectors in $\{-1, 0, 1\}^n$ with $\ell_1$-norm at most
$\lfloor n / 6 \rfloor$. -/
def smallL1PartialSignVecs (n : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)).filter
    fun z ↦ ∑ j : Fin n, (z j).natAbs ≤ n / 6

/-- Definitional unfolding of `Papers.arxiv_2206_08734.smallL1PartialSignVecs`. -/
theorem smallL1PartialSignVecs_def (n : ℕ) :
    smallL1PartialSignVecs n =
      (Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)).filter
        fun z ↦ ∑ j : Fin n, (z j).natAbs ≤ n / 6 :=
  (rfl)

/-- Membership characterization for `Papers.arxiv_2206_08734.smallL1PartialSignVecs`. -/
@[simp, grind =]
theorem mem_smallL1PartialSignVecs_iff {n : ℕ} {z : Fin n → ℤ} :
    z ∈ smallL1PartialSignVecs n ↔
      (∀ j : Fin n, z j ∈ ({-1, 0, 1} : Finset ℤ)) ∧ ∑ j : Fin n, (z j).natAbs ≤ n / 6 := by
  simp [smallL1PartialSignVecs]

/-- Exact binomial cardinality formula for `Papers.arxiv_2206_08734.smallL1PartialSignVecs n`:
$\sum_{r=0}^{\lfloor n/6 \rfloor} \binom{n}{r} 2^r$. -/
theorem card_smallL1PartialSignVecs_eq (n : ℕ) :
    (smallL1PartialSignVecs n).card =
      ∑ r ∈ Finset.range (n / 6 + 1), n.choose r * 2 ^ r := by
  let fiber : Finset (Fin n) → Finset (Fin n → ℤ) :=
    fun A ↦ Fintype.piFinset fun j ↦ if j ∈ A then ({-1, 1} : Finset ℤ) else ({0} : Finset ℤ)
  have hfiber_card : ∀ A : Finset (Fin n), (fiber A).card = 2 ^ A.card := by
    intro A
    dsimp [fiber]
    rw [Fintype.card_piFinset]
    have hterm : ∀ j : Fin n,
        (if j ∈ A then ({-1, 1} : Finset ℤ) else ({0} : Finset ℤ)).card =
          if j ∈ A then 2 else 1 := by
      intro j
      split_ifs <;> decide
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
      Finset.filter_univ_mem]
  have hfiber_support : ∀ A : Finset (Fin n), ∀ z ∈ fiber A,
      (Finset.univ.filter fun j ↦ z j ≠ 0) = A := by
    intro A z hz
    rw [Fintype.mem_piFinset] at hz
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj := hz j
    by_cases hjA : j ∈ A
    · simp only [hjA, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h <;> simp [h, hjA]
    · simp only [hjA, ↓reduceIte, Finset.mem_singleton] at hj
      simp [hj, hjA]
  have hfiber_disj : ∀ {A₁ A₂ : Finset (Fin n)}, A₁ ≠ A₂ → Disjoint (fiber A₁) (fiber A₂) := by
    intro A₁ A₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 := hfiber_support A₁ z hz₁
    have h2 := hfiber_support A₂ z hz₂
    exact hne (h1.symm.trans h2)
  have heq :
      smallL1PartialSignVecs n =
        (Finset.range (n / 6 + 1)).biUnion
          fun r ↦ (Finset.powersetCard r Finset.univ).biUnion fiber := by
    ext z
    simp only [mem_smallL1PartialSignVecs_iff, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hz, hsum⟩
      let A : Finset (Fin n) := Finset.univ.filter fun j ↦ z j ≠ 0
      have hsum_eq : ∑ j : Fin n, (z j).natAbs = A.card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := hz j
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h <;> simp [h]
      refine ⟨A.card, by omega, A, rfl, ?_⟩
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hjA : j ∈ A
      · have hjne : z j ≠ 0 := (Finset.mem_filter.mp hjA).2
        have hj := hz j
        simp only [hjA, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        omega
      · have hjeq : z j = 0 := by
          by_contra hne
          exact hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hjA, hjeq]
    · rintro ⟨r, hr, A, rfl, hzA⟩
      have hmem : ∀ j : Fin n, z j ∈ ({-1, 0, 1} : Finset ℤ) := by
        intro j
        have hj := (Fintype.mem_piFinset.mp hzA) j
        split_ifs at hj <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢ <;> omega
      refine ⟨hmem, ?_⟩
      have hsupp := hfiber_support A z hzA
      have hsum_eq : ∑ j : Fin n, (z j).natAbs = A.card := by
        rw [← hsupp, Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := hmem j
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h <;> simp [h]
      omega
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_biUnion]
    · simp_rw [hfiber_card]
      have hconst : ∀ A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
          2 ^ A.card = 2 ^ r := fun A hA ↦ by
        rw [(Finset.mem_powersetCard.mp hA).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro A₁ hA₁ A₂ hA₂ hne
      exact hfiber_disj hne
  · intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_biUnion.mp hz₁ with ⟨A₁, hA₁, hzA₁⟩
    rcases Finset.mem_biUnion.mp hz₂ with ⟨A₂, hA₂, hzA₂⟩
    have hcard₁ : A₁.card = r₁ := (Finset.mem_powersetCard.mp hA₁).2
    have hcard₂ : A₂.card = r₂ := (Finset.mem_powersetCard.mp hA₂).2
    have hA_eq : A₁ = A₂ := (hfiber_support A₁ z hzA₁).symm.trans (hfiber_support A₂ z hzA₂)
    exact hne (hcard₁.symm.trans (hA_eq ▸ hcard₂))

/-- Exponential upper bound on `Papers.arxiv_2206_08734.smallL1PartialSignVecs`:
$|\{z \in \{-1, 0, 1\}^n : \|z\|_1 \le \lfloor n / 6 \rfloor\}| \le (12 e)^{n/6}$. -/
theorem card_smallL1PartialSignVecs_le_twelve_exp (n : ℕ) :
    ((smallL1PartialSignVecs n).card : ℝ) ≤ (12 * Real.exp 1) ^ ((n : ℝ) / 6) := by
  rw [card_smallL1PartialSignVecs_eq, Nat.cast_sum]
  let k : ℕ := n / 6
  have hk_le_n : k ≤ n := Nat.div_le_self n 6
  have hk_real : (k : ℝ) ≤ (n : ℝ) / 6 := by
    have hk_mul : 6 * k ≤ n := Nat.mul_div_le n 6
    have hk_mul_r : (6 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_mul
    linarith
  have hstep1 :
      ∑ r ∈ Finset.range (k + 1), ((n.choose r * 2 ^ r : ℕ) : ℝ) ≤
        (2 : ℝ) ^ k * ∑ r ∈ Finset.range (k + 1), (n.choose r : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    push_cast
    rw [mul_comm ((2 : ℝ) ^ k)]
    gcongr
    norm_num
  have hstep2 :
      ∑ r ∈ Finset.range (k + 1), (n.choose r : ℝ) ≤ (6 : ℝ) ^ k * (1 + 1 / 6 : ℝ) ^ n := by
    have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.add_le_add_right hk_le_n 1)
    have hbinom :
        ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (1 / 6 : ℝ) ^ r =
          (1 + 1 / 6 : ℝ) ^ n := by
      simpa [one_pow, one_mul, mul_comm, add_comm] using (add_pow (1 / 6 : ℝ) (1 : ℝ) n).symm
    calc
      ∑ r ∈ Finset.range (k + 1), (n.choose r : ℝ)
        = (6 : ℝ) ^ k * ∑ r ∈ Finset.range (k + 1), (n.choose r : ℝ) * (1 / 6 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hpow : (6 : ℝ) ^ k * ((1 / 6 : ℝ) ^ k) = 1 := by
            rw [← mul_pow]; norm_num
          calc
            (n.choose r : ℝ) = (n.choose r : ℝ) * ((6 : ℝ) ^ k * (1 / 6 : ℝ) ^ k) := by
              rw [hpow, mul_one]
            _ = (6 : ℝ) ^ k * ((n.choose r : ℝ) * (1 / 6 : ℝ) ^ k) := by ring
      _ ≤ (6 : ℝ) ^ k * ∑ r ∈ Finset.range (k + 1), (n.choose r : ℝ) * (1 / 6 : ℝ) ^ r := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) (by positivity)
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) hrk
      _ ≤ (6 : ℝ) ^ k * ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (1 / 6 : ℝ) ^ r := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ by positivity
      _ = (6 : ℝ) ^ k * (1 + 1 / 6 : ℝ) ^ n := by rw [hbinom]
  have hexp_bound : (1 + 1 / 6 : ℝ) ^ n ≤ (Real.exp 1) ^ ((n : ℝ) / 6) := by
    have h1 : (1 + 1 / 6 : ℝ) ≤ Real.exp (1 / 6) := by
      simpa [add_comm] using Real.add_one_le_exp (1 / 6 : ℝ)
    calc
      (1 + 1 / 6 : ℝ) ^ n ≤ (Real.exp (1 / 6)) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
      _ = Real.exp ((n : ℝ) / 6) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ = (Real.exp 1) ^ ((n : ℝ) / 6) := (Real.exp_one_rpow _).symm
  have h12_rpow : (12 : ℝ) ^ k ≤ (12 : ℝ) ^ ((n : ℝ) / 6) := by
    rw [← Real.rpow_natCast (12 : ℝ) k]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_real
  calc
    ∑ r ∈ Finset.range (k + 1), ((n.choose r * 2 ^ r : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ k * ((6 : ℝ) ^ k * (1 + 1 / 6 : ℝ) ^ n) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ = (12 : ℝ) ^ k * (1 + 1 / 6 : ℝ) ^ n := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ (12 : ℝ) ^ ((n : ℝ) / 6) * (Real.exp 1) ^ ((n : ℝ) / 6) :=
        mul_le_mul h12_rpow hexp_bound (by positivity) (by positivity)
    _ = (12 * Real.exp 1) ^ ((n : ℝ) / 6) :=
        (Real.mul_rpow (by norm_num) (Real.exp_pos 1).le).symm

/-- For every $n \ge 1$, $(12 e)^{n/6} < 2 \lfloor (2 - \delta)^n (1 - \delta)^n \rfloor$. -/
theorem twelve_mul_exp_rpow_lt_two_mul_floor {n : ℕ} (hn : 1 ≤ n) :
    (12 * Real.exp 1) ^ ((n : ℝ) / 6) <
      (2 * Nat.floor ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n) : ℝ) := by
  have hbase_lt : (12 * Real.exp 1) ^ (1 / 6 : ℝ) < (9 / 5 : ℝ) := by
    have hpow6 : 12 * Real.exp 1 < (9 / 5 : ℝ) ^ 6 := by
      have hexp := Real.exp_one_lt_d9
      linarith
    have hpos : 0 ≤ 12 * Real.exp 1 := by positivity
    calc
      (12 * Real.exp 1) ^ (1 / 6 : ℝ)
        < ((9 / 5 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_lt_rpow hpos hpow6 (by norm_num)
      _ = (((9 / 5 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ)) := by norm_cast
      _ = 9 / 5 := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
  have hlhs_lt : (12 * Real.exp 1) ^ ((n : ℝ) / 6) < (9 / 5 : ℝ) ^ n := by
    have hrew : (12 * Real.exp 1) ^ ((n : ℝ) / 6) = ((12 * Real.exp 1) ^ (1 / 6 : ℝ)) ^ n := by
      rw [← Real.rpow_natCast ((12 * Real.exp 1) ^ (1 / 6 : ℝ)) n,
        ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [hrew]
    exact pow_lt_pow_left₀ hbase_lt (by positivity) (Nat.ne_of_gt hn)
  let b : ℝ := (2 - kashinDelta) * (1 - kashinDelta)
  have hb_eq : b = 19701 / 10000 := by norm_num [b, kashinDelta]
  have hgap : ∀ m : ℕ, 1 ≤ m → 2 + (9 / 5 : ℝ) ^ m ≤ 2 * b ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num [hb_eq]
    | succ k _ ih =>
      have hb1 : (9 / 5 : ℝ) ≤ b := by norm_num [hb_eq]
      have hb2 : (1 : ℝ) ≤ b := by norm_num [hb_eq]
      have hpow_pos : (0 : ℝ) ≤ (9 / 5 : ℝ) ^ k := by positivity
      calc
        2 + (9 / 5 : ℝ) ^ (k + 1)
          = 2 * 1 + (9 / 5 : ℝ) * (9 / 5 : ℝ) ^ k := by rw [pow_succ']; ring
        _ ≤ 2 * b + b * (9 / 5 : ℝ) ^ k := by
            gcongr
        _ = b * (2 + (9 / 5 : ℝ) ^ k) := by ring
        _ ≤ b * (2 * b ^ k) := by gcongr
        _ = 2 * b ^ (k + 1) := by rw [pow_succ']; ring
  have hfloor_gt : (9 / 5 : ℝ) ^ n <
      (2 * Nat.floor ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n) : ℝ) := by
    have hlt_floor := Nat.lt_floor_add_one (b ^ n)
    have hmul_eq : (2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n = b ^ n := by
      rw [← mul_pow]
    rw [hmul_eq]
    linarith [hgap n hn]
  exact hlhs_lt.trans hfloor_gt

end LatticeAndCounting

/-! ### Section 4: Kashin's Partial Coloring Theorem and Non-Degenerate Witness -/

section MainTheorem

/-- **Kashin's partial coloring theorem** (explicit constant $c = 199/10$): for all $n \ge 1$,
$m \in \mathbb{N}$, and $x_1, \dots, x_m \in \mathbb{R}^n$ satisfying
$\sum_{i=1}^m \|x_i\|_2^2 \le m$, there exists $\varepsilon \in \{-1, 0, 1\}^n$ with
$\|\varepsilon\|_1 \ge n / 6$ and $\max_i |\langle \varepsilon, x_i \rangle| \le
\frac{199}{10} \sqrt{m / n}$. -/
theorem kashin_partial_coloring_explicit {n m : ℕ} (hn : 1 ≤ n) (x : Fin m → Fin n → ℝ)
    (hx : ∑ i : Fin m, ‖WithLp.toLp 2 (x i)‖ ^ 2 ≤ (m : ℝ)) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsPartialSignVector ε ∧
      (n : ℝ) / 6 ≤ ∑ j : Fin n, |ε j| ∧
      ∀ i : Fin m, |∑ j : Fin n, ε j * x i j| ≤
        kashinConst * Real.sqrt ((m : ℝ) / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_, fun i ↦ i.elim0⟩
    simp only [abs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  · let S : Set (Fin n → ℤ) :=
      {z : Fin n → ℤ | z ≠ 0 ∧
        (fun j ↦ (z j : ℝ)) ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda}
    have hS := two_mul_floor_le_ncard_nonzero_int_mem_dilated_kashinLevelSet hm hn x hx
    have hfin : S.Finite := hS.1
    have hncard : 2 * Nat.floor ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n) ≤ S.ncard := hS.2
    have hcard_lt : (smallL1PartialSignVecs n).card < hfin.toFinset.card := by
      have hreal : ((smallL1PartialSignVecs n).card : ℝ) < (hfin.toFinset.card : ℝ) := by
        calc
          ((smallL1PartialSignVecs n).card : ℝ)
            ≤ (12 * Real.exp 1) ^ ((n : ℝ) / 6) := card_smallL1PartialSignVecs_le_twelve_exp n
          _ < (2 * Nat.floor ((2 - kashinDelta) ^ n * (1 - kashinDelta) ^ n) : ℝ) :=
            twelve_mul_exp_rpow_lt_two_mul_floor hn
          _ ≤ (S.ncard : ℝ) := by exact_mod_cast hncard
          _ = (hfin.toFinset.card : ℝ) := by
            rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset]
      exact_mod_cast hreal
    have hnot_sub : ¬ hfin.toFinset ⊆ smallL1PartialSignVecs n := fun hsub ↦
      hcard_lt.not_ge (Finset.card_le_card hsub)
    obtain ⟨z, hzS_fin, hz_not_small⟩ := Finset.not_subset.mp hnot_sub
    have hzS : (fun j ↦ (z j : ℝ)) ∈ (2 - kashinDelta) • kashinLevelSet x kashinLambda :=
      (hfin.mem_toFinset.mp hzS_fin).2
    have hz_sign : Discrepancy.IsPartialSignVector (fun j ↦ (z j : ℝ)) :=
      isPartialSignVector_of_int_mem_dilated_kashinLevelSet hzS
    have hz_mem : ∀ j : Fin n, z j ∈ ({-1, 0, 1} : Finset ℤ) :=
      int_mem_neg_one_zero_one_of_mem_dilated_kashinLevelSet hzS
    have hsum_gt : n / 6 < ∑ j : Fin n, (z j).natAbs := by
      by_contra! hle
      exact hz_not_small (mem_smallL1PartialSignVecs_iff.mpr ⟨hz_mem, hle⟩)
    have hL1_ge : (n : ℝ) / 6 ≤ ∑ j : Fin n, |(z j : ℝ)| := by
      have hnat_ge : n / 6 + 1 ≤ ∑ j : Fin n, (z j).natAbs := hsum_gt
      have hn_lt : n < 6 * (n / 6 + 1) := by omega
      have hn_lt_r : (n : ℝ) / 6 < ((n / 6 + 1 : ℕ) : ℝ) := by
        have : (n : ℝ) < 6 * ((n / 6 + 1 : ℕ) : ℝ) := by exact_mod_cast hn_lt
        linarith
      have hcast_sum : ((∑ j : Fin n, (z j).natAbs : ℕ) : ℝ) = ∑ j : Fin n, |(z j : ℝ)| := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      calc
        (n : ℝ) / 6 ≤ ((n / 6 + 1 : ℕ) : ℝ) := hn_lt_r.le
        _ ≤ ((∑ j : Fin n, (z j).natAbs : ℕ) : ℝ) := by exact_mod_cast hnat_ge
        _ = ∑ j : Fin n, |(z j : ℝ)| := hcast_sum
    refine ⟨fun j ↦ (z j : ℝ), hz_sign, hL1_ge, fun i ↦ ?_⟩
    rcases hzS with ⟨w, hw, hwz⟩
    have hsum_eq :
        ∑ j : Fin n, (z j : ℝ) * x i j =
          (2 - kashinDelta) * ∑ j : Fin n, w j * x i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzj : (z j : ℝ) = (2 - kashinDelta) * w j := (congrFun hwz j).symm
      rw [hzj, mul_assoc]
    have hc_nonneg : 0 ≤ 2 - kashinDelta := by norm_num [kashinDelta]
    rw [hsum_eq, abs_mul, abs_of_nonneg hc_nonneg]
    calc
      (2 - kashinDelta) * |∑ j : Fin n, w j * x i j|
        ≤ (2 - kashinDelta) *
            ((1 / kashinLambda) * Real.sqrt ((m : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left ((mem_kashinLevelSet_iff.mp hw).2 i) hc_nonneg
      _ = kashinConst * Real.sqrt ((m : ℝ) / (n : ℝ)) := by
          rw [kashinConst_def]
          ring

/-- **Kashin's partial coloring theorem** (Bandeira--Maillard--Zhivotovskiy, arXiv:2206.08734;
originally B. Kashin, *C. R. Acad. Bulgare Sci.* 38 (1985)): there exists an absolute constant
$c > 0$ such that for all $n \ge 1$, $m \in \mathbb{N}$, and $x_1, \dots, x_m \in \mathbb{R}^n$
with $\sum_{i=1}^m \|x_i\|_2^2 \le m$, there exists $\varepsilon \in \{-1, 0, 1\}^n$ satisfying
$\|\varepsilon\|_1 \ge n/6$ and $\max_i |\langle \varepsilon, x_i \rangle| \le c \sqrt{m/n}$. -/
theorem kashin_partial_coloring :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ), 1 ≤ n → ∀ x : Fin m → Fin n → ℝ,
      (∑ i : Fin m, ‖WithLp.toLp 2 (x i)‖ ^ 2 ≤ (m : ℝ)) →
      ∃ ε : Fin n → ℝ, Discrepancy.IsPartialSignVector ε ∧
        (n : ℝ) / 6 ≤ ∑ j : Fin n, |ε j| ∧
        ∀ i : Fin m, |∑ j : Fin n, ε j * x i j| ≤ c * Real.sqrt ((m : ℝ) / (n : ℝ)) :=
  ⟨kashinConst, by norm_num [kashinConst, kashinDelta, kashinLambda],
    fun _ _ hn x hx ↦ kashin_partial_coloring_explicit hn x hx⟩

/-- Non-degenerate $6 \times 6$ vector family with entries $\pm 1 / \sqrt{6}$ (negative on the
diagonal and positive off the diagonal), whose rows are linearly independent unit vectors in
$\mathbb{R}^6$. -/
noncomputable def kashinWitnessVecsFin6 (i j : Fin 6) : ℝ :=
  if i = j then -(1 / Real.sqrt 6) else 1 / Real.sqrt 6

/-- Definitional unfolding of `Papers.arxiv_2206_08734.kashinWitnessVecsFin6`. -/
theorem kashinWitnessVecsFin6_def (i j : Fin 6) :
    kashinWitnessVecsFin6 i j = if i = j then -(1 / Real.sqrt 6) else 1 / Real.sqrt 6 :=
  (rfl)

/-- Entry evaluation of `Papers.arxiv_2206_08734.kashinWitnessVecsFin6`. -/
@[simp, grind =]
theorem kashinWitnessVecsFin6_apply (i j : Fin 6) :
    kashinWitnessVecsFin6 i j = if i = j then -(1 / Real.sqrt 6) else 1 / Real.sqrt 6 :=
  (rfl)

/-- Intended-domain non-vacuity witness for
`Papers.arxiv_2206_08734.kashin_partial_coloring_explicit` at $n = m = 6$ on the linearly
independent unit-norm family `Papers.arxiv_2206_08734.kashinWitnessVecsFin6`. -/
theorem kashin_partial_coloring_witness_fin6 :
    LinearIndependent ℝ kashinWitnessVecsFin6 ∧
      (∀ i : Fin 6, ‖WithLp.toLp 2 (kashinWitnessVecsFin6 i)‖ = 1) ∧
      (∑ i : Fin 6, ‖WithLp.toLp 2 (kashinWitnessVecsFin6 i)‖ ^ 2 ≤ (6 : ℝ)) ∧
      ∃ ε : Fin 6 → ℝ, Discrepancy.IsPartialSignVector ε ∧
        (1 : ℝ) ≤ ∑ j : Fin 6, |ε j| ∧
        ∀ i : Fin 6, |∑ j : Fin 6, ε j * kashinWitnessVecsFin6 i j| ≤ kashinConst := by
  have hli : LinearIndependent ℝ kashinWitnessVecsFin6 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoord : ∀ j : Fin 6, ∑ i : Fin 6, c i - 2 * c j = 0 := by
      intro j
      have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        kashinWitnessVecsFin6_apply] at hj
      have hscale : Real.sqrt 6 *
          (∑ i : Fin 6, c i * (if i = j then -(1 / Real.sqrt 6) else 1 / Real.sqrt 6)) = 0 := by
        rw [hj, mul_zero]
      rw [Finset.mul_sum] at hscale
      have hterm : ∀ i : Fin 6,
          Real.sqrt 6 * (c i * (if i = j then -(1 / Real.sqrt 6) else 1 / Real.sqrt 6)) =
            c i - (if i = j then 2 * c i else 0) := by
        intro i
        have hsqrt_ne : Real.sqrt 6 ≠ 0 := by positivity
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, mul_neg, mul_one_div]
          field_simp [hsqrt_ne]
          ring
        · simp only [hij, ↓reduceIte, mul_one_div]
          field_simp [hsqrt_ne]
          ring
      simp_rw [hterm, Finset.sum_sub_distrib] at hscale
      simpa using hscale
    have hsum0 : ∑ i : Fin 6, c i = 0 := by
      have hsum_j : ∑ j : Fin 6, (∑ i : Fin 6, c i - 2 * c j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hcoord j
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at hsum_j
      norm_num at hsum_j
      linarith
    intro j
    have hj := hcoord j
    rw [hsum0, zero_sub, neg_eq_zero] at hj
    linarith
  have hnorm : ∀ i : Fin 6, ‖WithLp.toLp 2 (kashinWitnessVecsFin6 i)‖ = 1 := by
    intro i
    have hsq : ‖WithLp.toLp 2 (kashinWitnessVecsFin6 i)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ j : Fin 6, ‖kashinWitnessVecsFin6 i j‖ ^ 2 = (1 / 6 : ℝ) := by
        intro j
        rw [Real.norm_eq_abs, sq_abs, kashinWitnessVecsFin6_apply]
        split_ifs
        · rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        · rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (kashinWitnessVecsFin6 i))]
  have hsum_le : ∑ i : Fin 6, ‖WithLp.toLp 2 (kashinWitnessVecsFin6 i)‖ ^ 2 ≤ (6 : ℝ) := by
    simp_rw [hnorm, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  obtain ⟨ε, hε, hL1, hdisc⟩ :=
    kashin_partial_coloring_explicit (n := 6) (m := 6) (by norm_num)
      kashinWitnessVecsFin6 hsum_le
  refine ⟨hli, hnorm, hsum_le, ε, hε, by norm_num at hL1; exact hL1, fun i ↦ ?_⟩
  simpa using hdisc i

end MainTheorem

end Papers.arxiv_2206_08734
