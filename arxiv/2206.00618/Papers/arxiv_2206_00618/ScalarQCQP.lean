module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.GeneralQCQP

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Global Minima Characterization for Scalar QCQP (S-QCQP)

Convexity of the epigraph-like image set `Ω₀` for scalar quadratic functionals and the resulting
global optimality characterization for possibly nonconvex scalar QCQP (S-QCQP) problems when the
number of constraints `m` satisfies `m + 1 < n`:

1. **Convexity of `Ω₀` for scalar quadratic families** (Theorem 8):
   for any family `f : ι → QuadFunc n` of scalar quadratic functionals (`(f k).quad = a_k • I`)
   with `Fintype.card ι < Fintype.card n` (so `m + 1 < n` when `ι = Option m`), the set
   `omegaSet f` is convex (`convex_omegaSet_of_scalar`, `QCQP.convex_omegaZero_of_isScalar`,
   `ScalarQCQP.convex_omegaZero`). The proof follows the rank-nullity and quadratic root
   construction of Section 4: picking a nonzero vector `u` orthogonal to all linear terms `b_k`
   and solving `‖α u + λ x_v + (1 - λ) x_w‖² = λ ‖x_v‖² + (1 - λ) ‖x_w‖²` via nonnegative
   discriminant `Δ ≥ 0`.
2. **Generalized S-Lemma for scalar quadratic families**: `genSAlternative_of_scalar` when
   `Fintype.card ι < Fintype.card n`.
3. **Remarks 1 and 2** (`BednarczukBruccola.tex`, Remark 1 and Remark 2(1)–(3)):
   - Reduction of `ScalarQuadFunc.eval` to an affine functional when `f.quadCoeff = 0`
     (`ScalarQuadFunc.eval_eq_affine_of_quadCoeff_eq_zero`).
   - Sharp full-rank sphere condition for `λ ∈ (0, 1)` (`rem2_rank_full_eq`:
     `‖λ x_v + (1 - λ) x_w‖² = λ ‖x_v‖² + (1 - λ) ‖x_w‖² ↔ x_v = x_w`) and counterexample to
     the paper's orthogonality claim `λ x_v ⊥ (1 - λ) x_w` (`exists_rem2_perp_not_on_sphere`).
   - Necessity of sphere membership `‖x̃‖² = λ ‖x_v‖² + (1 - λ) ‖x_w‖²` when opposite
     quadratic components `‖x‖²` and `-‖x‖²` are present (`rem2_opposite_quad_sphere`).
   - Exact collinear basis norm equation (`rem2_collinear_basis`) and counterexample to the
     paper's written formula omitting `Real.sqrt` in the numerator
     (`exists_rem2_part3_written_formula_counterexample`).
4. **Fritz-John and KKT global optimality characterization for S-QCQP** (Theorem 9, and Remark 3):
   - Necessary Fritz-John conditions (`QCQP.exists_isFritzJohn_of_isScalar`,
     `ScalarQCQP.exists_isFritzJohn_of_isGlobalMin`).
   - Necessary and sufficient KKT conditions under Slater strict feasibility
     (`QCQP.isGlobalMin_iff_exists_isKKT_of_isScalar`,
     `ScalarQCQP.isGlobalMin_iff_exists_isKKT`), plus explicit scalar KKT reformulation
     `ScalarQCQP.IsScalarKKT` where `(a_J + ∑ k, γ_k a_k) I ⪰ 0` becomes `0 ≤ a_J + ∑ k, γ_k a_k`
     (`ScalarQCQP.isScalarKKT_iff_isKKT`, `ScalarQCQP.isGlobalMin_of_isScalarKKT`,
     `ScalarQCQP.isGlobalMin_iff_exists_isScalarKKT`).
   - Unconditional non-degenerate active-KKT witness on `Fin 3`, `Fin 1`
     (`exists_scalarQCQP_kkt_witness`).

## Main declarations

- `Papers.arxiv_2206_00618.convex_omegaSet_of_scalar`,
  `Papers.arxiv_2206_00618.genSAlternative_of_scalar`,
  `Papers.arxiv_2206_00618.rem2_rank_full_eq`,
  `Papers.arxiv_2206_00618.exists_rem2_perp_not_on_sphere`,
  `Papers.arxiv_2206_00618.rem2_opposite_quad_sphere`,
  `Papers.arxiv_2206_00618.rem2_collinear_basis`,
  `Papers.arxiv_2206_00618.exists_rem2_part3_written_formula_counterexample`.
- `Papers.arxiv_2206_00618.ScalarQuadFunc.eval_eq_affine_of_quadCoeff_eq_zero`,
  `Papers.arxiv_2206_00618.QCQP.convex_omegaZero_of_isScalar`,
  `Papers.arxiv_2206_00618.ScalarQCQP.convex_omegaZero`.
- `Papers.arxiv_2206_00618.QCQP.exists_isFritzJohn_of_isScalar`,
  `Papers.arxiv_2206_00618.QCQP.exists_isKKT_of_isScalar`,
  `Papers.arxiv_2206_00618.QCQP.isGlobalMin_iff_exists_isKKT_of_isScalar`.
- `Papers.arxiv_2206_00618.ScalarQCQP.IsScalarKKT`,
  `Papers.arxiv_2206_00618.ScalarQCQP.isScalarKKT_iff_isKKT`,
  `Papers.arxiv_2206_00618.ScalarQCQP.isGlobalMin_of_isScalarKKT`,
  `Papers.arxiv_2206_00618.ScalarQCQP.exists_isFritzJohn_of_isGlobalMin`,
  `Papers.arxiv_2206_00618.ScalarQCQP.isGlobalMin_iff_exists_isKKT`,
  `Papers.arxiv_2206_00618.ScalarQCQP.isGlobalMin_iff_exists_isScalarKKT`,
  `Papers.arxiv_2206_00618.exists_scalarQCQP_kkt_witness`.

## Source correspondence

`BednarczukBruccola.tex` (`arXiv:2206.00618v1`), Sections 1 & 4:
- Remark 1 (lines 136–140): `ScalarQuadFunc.eval_eq_affine_of_quadCoeff_eq_zero`.
- `\label{omega0isconvex}` (Theorem 8): `convex_omegaSet_of_scalar`,
  `QCQP.convex_omegaZero_of_isScalar`, `ScalarQCQP.convex_omegaZero`.
- Remark 2(1)–(3) (lines 717–743): `rem2_rank_full_eq`, `exists_rem2_perp_not_on_sphere`,
  `rem2_opposite_quad_sphere`, `rem2_collinear_basis`,
  `exists_rem2_part3_written_formula_counterexample`.
- `\label{sqcqpcharcter}` (Theorem 9) and Remark 3: `QCQP.exists_isFritzJohn_of_isScalar`,
  `QCQP.isGlobalMin_iff_exists_isKKT_of_isScalar`, `ScalarQCQP.IsScalarKKT`,
  `ScalarQCQP.isScalarKKT_iff_isKKT`, `ScalarQCQP.isGlobalMin_of_isScalarKKT`,
  `ScalarQCQP.isGlobalMin_iff_exists_isScalarKKT`.

## Formalization notes

- Same KKT multiplier `γ ≥ 0` note as in Theorem 7 (see `GeneralQCQP.lean` and
  `Papers/arxiv_2206_00618/README.md` (`## Formalization Notes`)). Note also that Assumption 2
  (`∃ γ ∈ ℝ₊^m \ {0}, A_J + ∑ k, γ_k A_k ⪰ 0`) stated in Theorem 9 is never used in the proof;
  our theorems hold without requiring it.
- In Remark 2(1) (`BednarczukBruccola.tex`, line 717), the text equates
  `λ x_v + (1 - λ) x_w ∈ S^n` with `λ x_v ⊥ (1 - λ) x_w`; by `dotProduct_convexComb_self`,
  sphere membership for `λ ∈ (0, 1)` actually holds if and only if `x_v = x_w`
  (`rem2_rank_full_eq`), even when `λ x_v ⊥ (1 - λ) x_w` (`exists_rem2_perp_not_on_sphere`).
- In Remark 2(3) (`BednarczukBruccola.tex`, line 741), the written formula omits the square root
  in the numerator of `|α_* ± 1|`; the exact equivalence requires `Real.sqrt` in the numerator
  (`rem2_collinear_basis`), and omitting it violates sphere membership
  (`exists_rem2_part3_written_formula_counterexample`).
-/

public section

noncomputable section

open Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2206_00618

section ScalarOmegaConvex

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- Existence of a nonzero vector in the kernel of a linear map `(n → ℝ) →ₗ[ℝ] (ι → ℝ)` when
`Fintype.card ι < Fintype.card n` (by rank-nullity). -/
private lemma exists_ne_zero_forall_dotProduct_eq_zero (b : ι → n → ℝ)
    (hcard : Fintype.card ι < Fintype.card n) :
    ∃ u : n → ℝ, u ≠ 0 ∧ ∀ k : ι, b k ⬝ᵥ u = 0 := by
  let B : (n → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun y k ↦ b k ⬝ᵥ y
      map_add' := fun y₁ y₂ ↦ by ext k; exact dotProduct_add (b k) y₁ y₂
      map_smul' := fun r y ↦ by ext k; simp [dotProduct_smul] }
  have hlt : Module.finrank ℝ (LinearMap.range B) < Module.finrank ℝ (n → ℝ) := by
    calc Module.finrank ℝ (LinearMap.range B)
        ≤ Module.finrank ℝ (ι → ℝ) := Submodule.finrank_le (LinearMap.range B)
      _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ
      _ < Fintype.card n := hcard
      _ = Module.finrank ℝ (n → ℝ) := (Module.finrank_fintype_fun_eq_card ℝ).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker B
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker B) := by omega
  have hne_bot : LinearMap.ker B ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨u, hu_ne, fun k ↦ congr_fun (LinearMap.mem_ker.mp hu_mem) k⟩

/-- Norm-square convex-combination identity (Bauschke–Combettes Corollary 2.14,
`\eqref{corollary214}`):
`‖λ x + (1 - λ) y‖² = λ ‖x‖² + (1 - λ) ‖y‖² - λ (1 - λ) ‖x - y‖²`. -/
private lemma dotProduct_convexComb_self (x y : n → ℝ) (lam : ℝ) :
    (lam • x + (1 - lam) • y) ⬝ᵥ (lam • x + (1 - lam) • y) =
      lam * (x ⬝ᵥ x) + (1 - lam) * (y ⬝ᵥ y) - lam * (1 - lam) * ((x - y) ⬝ᵥ (x - y)) := by
  have hcomm : x ⬝ᵥ y = y ⬝ᵥ x := dotProduct_comm x y
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    dotProduct_sub, smul_eq_mul, hcomm]
  ring

/-- **Convexity of `Ω₀` for scalar quadratic families**:
if every `f k` has scalar quadratic matrix `a_k • I` and `Fintype.card ι < Fintype.card n`,
then `omegaSet f` is convex. -/
theorem convex_omegaSet_of_scalar [DecidableEq n] (f : ι → QuadFunc n)
    (hscalar : ∀ k : ι, ∃ ak : ℝ, (f k).quad = ak • (1 : Matrix n n ℝ))
    (hcard : Fintype.card ι < Fintype.card n) :
    Convex ℝ (omegaSet f) := by
  intro v hv w hw lam μ hlam hμ hsum
  obtain ⟨xv, hxv⟩ := hv
  obtain ⟨xw, hxw⟩ := hw
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hμ1 : μ = 1 := by linarith
    rw [hμ1, zero_smul, zero_add, one_smul]
    exact ⟨xw, hxw⟩
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have hlam1 : lam = 1 := by linarith
    rw [hlam1, zero_smul, add_zero, one_smul]
    exact ⟨xv, hxv⟩
  have hμ_eq : μ = 1 - lam := by linarith
  subst hμ_eq
  -- Obtain a nonzero vector `u` orthogonal to all linear vectors `(f k).lin`.
  obtain ⟨u, hu_ne, hu_orth⟩ :=
    exists_ne_zero_forall_dotProduct_eq_zero (fun k ↦ (f k).lin) hcard
  have hu_pos : 0 < u ⬝ᵥ u := by
    by_contra! hle
    have h0 : u ⬝ᵥ u = 0 := le_antisymm hle (dotProduct_self_star_nonneg u)
    exact hu_ne ((dotProduct_self_eq_zero).mp h0)
  let mVec : n → ℝ := lam • xv + (1 - lam) • xw
  -- Solve `(u ⬝ᵥ u) α² + 2 (u ⬝ᵥ mVec) α - lam (1 - lam) ((xv - xw) ⬝ᵥ (xv - xw)) = 0`.
  let p : ℝ := u ⬝ᵥ mVec
  let q : ℝ := lam * (1 - lam) * ((xv - xw) ⬝ᵥ (xv - xw))
  have hq_nn : 0 ≤ q :=
    mul_nonneg (mul_nonneg (le_of_lt hlam_pos) (le_of_lt hμ_pos))
      (dotProduct_self_star_nonneg (xv - xw))
  let Δ : ℝ := p ^ 2 + (u ⬝ᵥ u) * q
  have hΔ_nn : 0 ≤ Δ := by positivity
  let α : ℝ := (-p + Real.sqrt Δ) / (u ⬝ᵥ u)
  have hα_quad : (u ⬝ᵥ u) * α ^ 2 + 2 * p * α - q = 0 := by
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_nn
    have hne : u ⬝ᵥ u ≠ 0 := ne_of_gt hu_pos
    dsimp [α]
    field_simp [hne]
    nlinarith [hsq]
  let xTilde : n → ℝ := α • u + mVec
  have hnorm_eq : xTilde ⬝ᵥ xTilde = lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw) := by
    have hexp : xTilde ⬝ᵥ xTilde =
        (u ⬝ᵥ u) * α ^ 2 + 2 * p * α + mVec ⬝ᵥ mVec := by
      have hcomm : mVec ⬝ᵥ u = u ⬝ᵥ mVec := dotProduct_comm mVec u
      simp only [xTilde, p, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hcomm]
      ring
    rw [hexp, dotProduct_convexComb_self xv xw lam]
    dsimp [q] at hα_quad
    linarith
  refine ⟨xTilde, fun k ↦ ?_⟩
  obtain ⟨ak, hak⟩ := hscalar k
  have hfk_eq : ∀ z : n → ℝ,
      (f k).eval z = ak * (z ⬝ᵥ z) + 2 * ((f k).lin ⬝ᵥ z) + (f k).const := by
    intro z
    rw [QuadFunc.eval_apply, hak, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
  have hlin_eq :
      (f k).lin ⬝ᵥ xTilde = lam * ((f k).lin ⬝ᵥ xv) + (1 - lam) * ((f k).lin ⬝ᵥ xw) := by
    simp only [xTilde, mVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hu_orth k, mul_zero,
      zero_add]
  have heval_eq : (f k).eval xTilde = lam * (f k).eval xv + (1 - lam) * (f k).eval xw := by
    rw [hfk_eq xTilde, hfk_eq xv, hfk_eq xw, hnorm_eq, hlin_eq]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heval_eq]
  nlinarith [hxv k, hxw k]

/-- **Generalized S-Lemma for scalar quadratic families**: if every `f k` has scalar quadratic
matrix `a_k • I` and `Fintype.card ι < Fintype.card n`, then `GenSAlternative f` holds. -/
theorem genSAlternative_of_scalar [DecidableEq n] (f : ι → QuadFunc n)
    (hscalar : ∀ k : ι, ∃ ak : ℝ, (f k).quad = ak • (1 : Matrix n n ℝ))
    (hcard : Fintype.card ι < Fintype.card n) :
    GenSAlternative f :=
  generalized_sLemma_of_convex_omegaSet f (convex_omegaSet_of_scalar f hscalar hcard)

end ScalarOmegaConvex

section Remark2

variable {n : Type*} [Fintype n]

/-- **Remark 2(1)** (`BednarczukBruccola.tex`, Remark 2(1), sharp characterization):
for any `λ ∈ (0, 1)`, the convex combination `λ x_v + (1 - λ) x_w` lies on the sphere
`‖x‖² = λ ‖x_v‖² + (1 - λ) ‖x_w‖²` if and only if `x_v = x_w`. -/
theorem rem2_rank_full_eq (xv xw : n → ℝ) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    (lam • xv + (1 - lam) • xw) ⬝ᵥ (lam • xv + (1 - lam) • xw) =
      lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw) ↔ xv = xw := by
  rw [dotProduct_convexComb_self]
  constructor
  · intro heq
    have hprod_zero : lam * (1 - lam) * ((xv - xw) ⬝ᵥ (xv - xw)) = 0 := by linarith
    have hprod_pos : 0 < lam * (1 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
    have hnorm_zero : (xv - xw) ⬝ᵥ (xv - xw) = 0 :=
      (mul_eq_zero.mp hprod_zero).resolve_left (ne_of_gt hprod_pos)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hnorm_zero)
  · rintro rfl
    simp

/-- **Counterexample to the orthogonality claim in Remark 2(1)** (`BednarczukBruccola.tex`,
Remark 2(1), line 717): on `ℝ²` with `λ = 1/2`, `x_v = (1, 0)` and `x_w = (0, 1)` satisfy
`x_v ≠ x_w` and `⟨λ x_v, (1 - λ) x_w⟩ = 0`, yet
`‖λ x_v + (1 - λ) x_w‖² = 1/2 ≠ 1 = λ ‖x_v‖² + (1 - λ) ‖x_w‖²`. -/
theorem exists_rem2_perp_not_on_sphere :
    ∃ (xv xw : Fin 2 → ℝ) (lam : ℝ),
      lam = 1 / 2 ∧
      xv ≠ xw ∧
      (lam • xv) ⬝ᵥ ((1 - lam) • xw) = 0 ∧
      (lam • xv + (1 - lam) • xw) ⬝ᵥ (lam • xv + (1 - lam) • xw) ≠
        lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw) := by
  let xv : Fin 2 → ℝ := ![1, 0]
  let xw : Fin 2 → ℝ := ![0, 1]
  let lam : ℝ := 1 / 2
  refine ⟨xv, xw, lam, rfl, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [xv, xw] at h0
  · simp [xv, xw, lam, dotProduct, Fin.sum_univ_two]
  · simp only [xv, xw, lam, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-- **Remark 2(2)** (`BednarczukBruccola.tex`, Remark 2(2), lines 719–734):
if a family `f : ι → QuadFunc n` contains components `f_i(x) = ‖x‖²` and `f_j(x) = -‖x‖²`,
then any `xTilde` satisfying `f_k(xTilde) ≤ λ f_k(x_v) + (1 - λ) f_k(x_w)` for all `k`
must satisfy `‖xTilde‖² = λ ‖x_v‖² + (1 - λ) ‖x_w‖²`. -/
theorem rem2_opposite_quad_sphere {ι : Type*} (f : ι → QuadFunc n) {xv xw xTilde : n → ℝ}
    {lam : ℝ}
    (hopp : ∃ i j : ι, (∀ x : n → ℝ, (f i).eval x = x ⬝ᵥ x) ∧
      (∀ x : n → ℝ, (f j).eval x = -(x ⬝ᵥ x)))
    (hle : ∀ k : ι, (f k).eval xTilde ≤ lam * (f k).eval xv + (1 - lam) * (f k).eval xw) :
    xTilde ⬝ᵥ xTilde = lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw) := by
  obtain ⟨i, j, hi, hj⟩ := hopp
  have hle_i := hle i
  have hle_j := hle j
  rw [hi xTilde, hi xv, hi xw] at hle_i
  rw [hj xTilde, hj xv, hj xw] at hle_j
  linarith

/-- **Remark 2(3)** (`BednarczukBruccola.tex`, Remark 2(3), lines 735–743, corrected formula):
for `m = λ x_v + (1 - λ) x_w ≠ 0`, `λ ‖x_v‖² + (1 - λ) ‖x_w‖² ≥ 0`, and `σ ∈ {1, -1}`,
the vector `x̃ = (α σ + 1) m` lies on `‖x̃‖² = λ ‖x_v‖² + (1 - λ) ‖x_w‖²` if and only if
`|α σ + 1| = √(λ ‖x_v‖² + (1 - λ) ‖x_w‖²) / √(m ⬝ᵥ m)`. -/
theorem rem2_collinear_basis (xv xw : n → ℝ) {lam : ℝ} (α : ℝ) {σ : ℝ}
    (hm : lam • xv + (1 - lam) • xw ≠ 0)
    (hr : 0 ≤ lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw))
    (hσ : σ = 1 ∨ σ = -1) :
    let m := lam • xv + (1 - lam) • xw
    let xTilde := (α * σ + 1) • m
    xTilde ⬝ᵥ xTilde = lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw) ↔
      |α * σ + 1| =
        Real.sqrt (lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw)) / Real.sqrt (m ⬝ᵥ m) := by
  intro m xTilde
  have hm_pos : 0 < m ⬝ᵥ m := by
    by_contra! hle
    exact hm (dotProduct_self_eq_zero.mp (le_antisymm hle (dotProduct_self_star_nonneg m)))
  have hsqrt_m_pos : 0 < Real.sqrt (m ⬝ᵥ m) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_m_sq : Real.sqrt (m ⬝ᵥ m) ^ 2 = m ⬝ᵥ m := Real.sq_sqrt (le_of_lt hm_pos)
  have hsqrt_r_sq :
      Real.sqrt (lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw)) ^ 2 =
        lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw) :=
    Real.sq_sqrt hr
  have hx_eq : xTilde ⬝ᵥ xTilde = (|α * σ + 1| * Real.sqrt (m ⬝ᵥ m)) ^ 2 := by
    have h1 : xTilde ⬝ᵥ xTilde = (α * σ + 1) ^ 2 * (m ⬝ᵥ m) := by
      simp only [xTilde, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [h1, ← sq_abs (α * σ + 1)]
    conv_lhs => rhs; rw [← hsqrt_m_sq]
    ring
  rw [eq_div_iff (ne_of_gt hsqrt_m_pos)]
  conv_lhs =>
    lhs
    rw [hx_eq]
  conv_lhs =>
    rhs
    rw [← hsqrt_r_sq]
  have ha_nn : 0 ≤ |α * σ + 1| * Real.sqrt (m ⬝ᵥ m) :=
    mul_nonneg (abs_nonneg _) (le_of_lt hsqrt_m_pos)
  have hb_nn : 0 ≤ Real.sqrt (lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw)) :=
    Real.sqrt_nonneg _
  rcases hσ with rfl | rfl
  · constructor
    · intro hsq
      exact (sq_eq_sq₀ ha_nn hb_nn).mp hsq
    · intro heq
      rw [heq]
  · constructor
    · intro hsq
      exact (sq_eq_sq₀ ha_nn hb_nn).mp hsq
    · intro heq
      rw [heq]

/-- **Counterexample to the written norm formula in Remark 2(3)** (`BednarczukBruccola.tex`,
Remark 2(3), line 741): the paper omits the square root in the numerator and writes
`|α_* ± 1| = (λ ‖x_v‖² + (1 - λ) ‖x_w‖²) / ‖λ x_v + (1 - λ) x_w‖`. On `ℝ²` with
`x_v = (3, 0)`, `x_w = (0, 4)`, `λ = 1/2`, `σ = 1`, and `α = 4`, we have `m = (3/2, 2)` with
`‖m‖ = 5/2`, so `|α σ + 1| = 5 = (25/2) / (5/2)` satisfies the written formula, yet
`‖(α σ + 1) m‖² = 625/4 ≠ 25/2 = λ ‖x_v‖² + (1 - λ) ‖x_w‖²`. -/
theorem exists_rem2_part3_written_formula_counterexample :
    ∃ (xv xw : Fin 2 → ℝ) (lam α σ : ℝ),
      xv ≠ 0 ∧
      xw ≠ 0 ∧
      xv ≠ xw ∧
      lam ∈ Ioo (0 : ℝ) 1 ∧
      (σ = 1 ∨ σ = -1) ∧
      (let m := lam • xv + (1 - lam) • xw
       let xTilde := (α * σ + 1) • m
       m ≠ 0 ∧
       |α * σ + 1| =
         (lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw)) / Real.sqrt (m ⬝ᵥ m) ∧
       xTilde ⬝ᵥ xTilde ≠ lam * (xv ⬝ᵥ xv) + (1 - lam) * (xw ⬝ᵥ xw)) := by
  let xv : Fin 2 → ℝ := ![3, 0]
  let xw : Fin 2 → ℝ := ![0, 4]
  let lam : ℝ := 1 / 2
  let α : ℝ := 4
  let σ : ℝ := 1
  refine ⟨xv, xw, lam, α, σ, ?_, ?_, ?_, ?_, Or.inl rfl, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [xv] at h0
  · intro h
    have h1 := congrFun h 1
    simp [xw] at h1
  · intro h
    have h0 := congrFun h 0
    simp [xv, xw] at h0
  · refine ⟨by norm_num [lam], by norm_num [lam]⟩
  · dsimp only
    have hm_ne : lam • xv + (1 - lam) • xw ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simp [xv, xw, lam] at h0
    have hm_dot :
        (lam • xv + (1 - lam) • xw) ⬝ᵥ (lam • xv + (1 - lam) • xw) = 25 / 4 := by
      simp only [xv, xw, lam, dotProduct, Fin.sum_univ_two]
      norm_num
    have hsqrt_m :
        Real.sqrt ((lam • xv + (1 - lam) • xw) ⬝ᵥ (lam • xv + (1 - lam) • xw)) = 5 / 2 := by
      rw [hm_dot, show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hxv_dot : xv ⬝ᵥ xv = 9 := by
      simp only [xv, dotProduct, Fin.sum_univ_two]
      norm_num
    have hxw_dot : xw ⬝ᵥ xw = 16 := by
      simp only [xw, dotProduct, Fin.sum_univ_two]
      norm_num
    refine ⟨hm_ne, ?_, ?_⟩
    · rw [hsqrt_m, hxv_dot, hxw_dot]
      norm_num [lam, α, σ]
    · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [hm_dot, hxv_dot, hxw_dot]
      norm_num [lam, α, σ]

end Remark2

section SQCQPOptimality

variable {n m : Type*} [Fintype n]

/-- **Remark 1** (`BednarczukBruccola.tex`, Remark 1, lines 136–140):
when `f.quadCoeff = 0`, `f.eval x` reduces to the affine functional
`2 * (f.lin ⬝ᵥ x) + f.const` (a linear form when `f.const = 0`). -/
theorem ScalarQuadFunc.eval_eq_affine_of_quadCoeff_eq_zero (f : ScalarQuadFunc n)
    (h0 : f.quadCoeff = 0) (x : n → ℝ) :
    f.eval x = 2 * (f.lin ⬝ᵥ x) + f.const := by
  rw [ScalarQuadFunc.eval_apply, h0, zero_mul, zero_add]

/-- Primal feasibility for `ScalarQCQP`. -/
@[expose]
def ScalarQCQP.IsFeasible (P : ScalarQCQP n m) (x : n → ℝ) : Prop :=
  ∀ k : m, (P.con k).eval x ≤ 0

/-- Definitional unfolding of `ScalarQCQP.IsFeasible`. -/
lemma ScalarQCQP.isFeasible_def (P : ScalarQCQP n m) (x : n → ℝ) :
    P.IsFeasible x = ∀ k : m, (P.con k).eval x ≤ 0 :=
  rfl

/-- Characterization of `ScalarQCQP.IsFeasible`. -/
@[simp, grind =]
lemma ScalarQCQP.isFeasible_iff (P : ScalarQCQP n m) (x : n → ℝ) :
    P.IsFeasible x ↔ ∀ k : m, (P.con k).eval x ≤ 0 :=
  Iff.rfl

/-- Equivalence between `ScalarQCQP.IsFeasible` and `P.toQCQP.IsFeasible`. -/
@[grind =]
lemma ScalarQCQP.toQCQP_isFeasible_iff [DecidableEq n] (P : ScalarQCQP n m) (x : n → ℝ) :
    P.toQCQP.IsFeasible x ↔ P.IsFeasible x := by
  rw [QCQP.isFeasible_def, ScalarQCQP.isFeasible_def]
  simp only [ScalarQCQP.toQCQP_con, ScalarQuadFunc.toQuadFunc_eval]

/-- Global minimality for `ScalarQCQP`. -/
@[expose]
def ScalarQCQP.IsGlobalMin (P : ScalarQCQP n m) (xStar : n → ℝ) : Prop :=
  P.IsFeasible xStar ∧ ∀ x : n → ℝ, P.IsFeasible x → P.obj.eval xStar ≤ P.obj.eval x

/-- Definitional unfolding of `ScalarQCQP.IsGlobalMin`. -/
lemma ScalarQCQP.isGlobalMin_def (P : ScalarQCQP n m) (xStar : n → ℝ) :
    P.IsGlobalMin xStar =
      (P.IsFeasible xStar ∧ ∀ x : n → ℝ, P.IsFeasible x → P.obj.eval xStar ≤ P.obj.eval x) :=
  rfl

/-- Characterization of `ScalarQCQP.IsGlobalMin`. -/
@[simp, grind =]
lemma ScalarQCQP.isGlobalMin_iff (P : ScalarQCQP n m) (xStar : n → ℝ) :
    P.IsGlobalMin xStar ↔
      P.IsFeasible xStar ∧ ∀ x : n → ℝ, P.IsFeasible x → P.obj.eval xStar ≤ P.obj.eval x :=
  Iff.rfl

/-- Equivalence between `ScalarQCQP.IsGlobalMin` and `P.toQCQP.IsGlobalMin`. -/
@[grind =]
lemma ScalarQCQP.toQCQP_isGlobalMin_iff [DecidableEq n] (P : ScalarQCQP n m) (xStar : n → ℝ) :
    P.toQCQP.IsGlobalMin xStar ↔ P.IsGlobalMin xStar := by
  rw [QCQP.isGlobalMin_def, ScalarQCQP.isGlobalMin_def, P.toQCQP_isFeasible_iff]
  simp only [P.toQCQP_isFeasible_iff, ScalarQCQP.toQCQP_obj, ScalarQuadFunc.toQuadFunc_eval]

/-- Slater strict feasibility for `ScalarQCQP`. -/
@[expose]
def ScalarQCQP.HasSlater (P : ScalarQCQP n m) : Prop :=
  ∃ x₀ : n → ℝ, ∀ k : m, (P.con k).eval x₀ < 0

/-- Definitional unfolding of `ScalarQCQP.HasSlater`. -/
lemma ScalarQCQP.hasSlater_def (P : ScalarQCQP n m) :
    P.HasSlater = ∃ x₀ : n → ℝ, ∀ k : m, (P.con k).eval x₀ < 0 :=
  rfl

/-- Characterization of `ScalarQCQP.HasSlater`. -/
@[simp, grind =]
lemma ScalarQCQP.hasSlater_iff (P : ScalarQCQP n m) :
    P.HasSlater ↔ ∃ x₀ : n → ℝ, ∀ k : m, (P.con k).eval x₀ < 0 :=
  Iff.rfl

/-- Equivalence between `ScalarQCQP.HasSlater` and `P.toQCQP.HasSlater`. -/
@[grind =]
lemma ScalarQCQP.toQCQP_hasSlater_iff [DecidableEq n] (P : ScalarQCQP n m) :
    P.toQCQP.HasSlater ↔ P.HasSlater := by
  rw [QCQP.hasSlater_def, ScalarQCQP.hasSlater_def]
  simp only [ScalarQCQP.toQCQP_con, ScalarQuadFunc.toQuadFunc_eval]

section

variable [Fintype m]

/-- **Convexity of `Ω₀` for a scalar QCQP**:
if `P : QCQP n m` satisfies `P.IsScalar` and `Fintype.card m + 1 < Fintype.card n`, then
`P.omegaZero xStar` is convex for any `xStar : n → ℝ`. -/
theorem QCQP.convex_omegaZero_of_isScalar [DecidableEq n] (P : QCQP n m) (hscalar : P.IsScalar)
    (hdim : Fintype.card m + 1 < Fintype.card n) (xStar : n → ℝ) :
    Convex ℝ (P.omegaZero xStar) := by
  refine convex_omegaSet_of_scalar (P.augmentedFuncs xStar) ?_ ?_
  · rintro (_ | k)
    · exact hscalar.1
    · exact hscalar.2 k
  · simpa [Fintype.card_option] using hdim

/-- **Necessity of Fritz-John conditions for scalar QCQP**:
if `P : QCQP n m` satisfies `P.IsScalar`, `m + 1 < n`, and `xStar` is a global minimizer of `P`,
then the Fritz-John conditions hold at `xStar`. -/
theorem QCQP.exists_isFritzJohn_of_isScalar [DecidableEq n] (P : QCQP n m) (hscalar : P.IsScalar)
    (hdim : Fintype.card m + 1 < Fintype.card n) {xStar : n → ℝ} (hmin : P.IsGlobalMin xStar) :
    ∃ (γ₀ : ℝ) (γ : m → ℝ), P.IsFritzJohn xStar γ₀ γ :=
  P.exists_isFritzJohn_of_isGlobalMin hmin (P.convex_omegaZero_of_isScalar hscalar hdim xStar)

/-- **Necessity of KKT conditions for scalar QCQP under Slater's condition**:
if `P : QCQP n m` satisfies `P.IsScalar`, `m + 1 < n`, `P.HasSlater`, and `xStar` is a global
minimizer of `P`, then there exists `γ ∈ ℝ₊^m` satisfying `P.IsKKT xStar γ`. -/
theorem QCQP.exists_isKKT_of_isScalar [DecidableEq n] (P : QCQP n m) (hscalar : P.IsScalar)
    (hdim : Fintype.card m + 1 < Fintype.card n) (hSlater : P.HasSlater)
    {xStar : n → ℝ} (hmin : P.IsGlobalMin xStar) :
    ∃ γ : m → ℝ, P.IsKKT xStar γ :=
  P.exists_isKKT_of_isGlobalMin hmin (P.convex_omegaZero_of_isScalar hscalar hdim xStar) hSlater

/-- **Necessary and sufficient KKT characterization of global minima for scalar QCQP**:
for `P : QCQP n m` satisfying `P.IsScalar`, `m + 1 < n`, and `P.HasSlater`, a feasible point
`xStar` is a global minimizer of `P` if and only if there exists `γ ∈ ℝ₊^m` satisfying
`P.IsKKT xStar γ`. -/
theorem QCQP.isGlobalMin_iff_exists_isKKT_of_isScalar [DecidableEq n] (P : QCQP n m)
    (hscalar : P.IsScalar) (hdim : Fintype.card m + 1 < Fintype.card n) (hSlater : P.HasSlater)
    {xStar : n → ℝ} (hfeas : P.IsFeasible xStar) :
    P.IsGlobalMin xStar ↔ ∃ γ : m → ℝ, P.IsKKT xStar γ :=
  P.isGlobalMin_iff_exists_isKKT hfeas hSlater (P.convex_omegaZero_of_isScalar hscalar hdim xStar)

/-- Convexity of `P.toQCQP.omegaZero xStar` when `m + 1 < n`. -/
theorem ScalarQCQP.convex_omegaZero [DecidableEq n] (P : ScalarQCQP n m)
    (hdim : Fintype.card m + 1 < Fintype.card n) (xStar : n → ℝ) :
    Convex ℝ (P.toQCQP.omegaZero xStar) :=
  P.toQCQP.convex_omegaZero_of_isScalar P.isScalar_toQCQP hdim xStar

/-- **Scalar KKT conditions** for `P : ScalarQCQP n m` at `xStar` with nonnegative multipliers
`γ : m → ℝ`:
1. `0 ≤ γ k` for all `k`;
2. `0 ≤ a_J + ∑ k, γ_k a_k`;
3. `2 b_J + 2 ∑ k, γ_k b_k + 2 (a_J + ∑ k, γ_k a_k) xStar = 0`;
4. `γ_k f_k(xStar) = 0` for all `k`. -/
@[expose]
def ScalarQCQP.IsScalarKKT (P : ScalarQCQP n m) (xStar : n → ℝ) (γ : m → ℝ) : Prop :=
  (∀ k : m, 0 ≤ γ k) ∧
    0 ≤ P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff ∧
    (2 • P.obj.lin + 2 • ∑ k : m, γ k • (P.con k).lin +
      (2 * (P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff)) • xStar = 0) ∧
    ∀ k : m, γ k * (P.con k).eval xStar = 0

/-- Definitional unfolding of `ScalarQCQP.IsScalarKKT`. -/
lemma ScalarQCQP.isScalarKKT_def (P : ScalarQCQP n m) (xStar : n → ℝ) (γ : m → ℝ) :
    P.IsScalarKKT xStar γ =
      ((∀ k : m, 0 ≤ γ k) ∧
        0 ≤ P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff ∧
        (2 • P.obj.lin + 2 • ∑ k : m, γ k • (P.con k).lin +
          (2 * (P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff)) • xStar = 0) ∧
        ∀ k : m, γ k * (P.con k).eval xStar = 0) :=
  rfl

/-- Characterization of `ScalarQCQP.IsScalarKKT`. -/
@[simp, grind =]
lemma ScalarQCQP.isScalarKKT_iff (P : ScalarQCQP n m) (xStar : n → ℝ) (γ : m → ℝ) :
    P.IsScalarKKT xStar γ ↔
      (∀ k : m, 0 ≤ γ k) ∧
        0 ≤ P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff ∧
        (2 • P.obj.lin + 2 • ∑ k : m, γ k • (P.con k).lin +
          (2 * (P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff)) • xStar = 0) ∧
        ∀ k : m, γ k * (P.con k).eval xStar = 0 :=
  Iff.rfl

/-- Equivalence between the scalar KKT system and `P.toQCQP.IsKKT` when `n` is nonempty. -/
theorem ScalarQCQP.isScalarKKT_iff_isKKT [DecidableEq n] [Nonempty n] (P : ScalarQCQP n m)
    (xStar : n → ℝ) (γ : m → ℝ) :
    P.IsScalarKKT xStar γ ↔ P.toQCQP.IsKKT xStar γ := by
  have hmat : P.toQCQP.obj.quad + ∑ k : m, γ k • (P.toQCQP.con k).quad =
      (P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff) • (1 : Matrix n n ℝ) := by
    simp only [ScalarQCQP.toQCQP_obj, ScalarQCQP.toQCQP_con, ScalarQuadFunc.toQuadFunc_quad,
      smul_smul, ← Finset.sum_smul, ← add_smul]
  have hgrad : P.toQCQP.obj.grad xStar + ∑ k : m, γ k • (P.toQCQP.con k).grad xStar =
      2 • P.obj.lin + 2 • ∑ k : m, γ k • (P.con k).lin +
        (2 * (P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff)) • xStar := by
    ext i
    simp only [ScalarQCQP.toQCQP_obj, ScalarQCQP.toQCQP_con, ScalarQuadFunc.toQuadFunc_quad,
      ScalarQuadFunc.toQuadFunc_lin, QuadFunc.grad_apply, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Matrix.smul_mulVec, Matrix.one_mulVec, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat]
    have hobj : (2 * (P.obj.quadCoeff • xStar + P.obj.lin)) i =
        2 * P.obj.quadCoeff * xStar i + 2 * P.obj.lin i := by
      simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcon : ∑ k : m, γ k * (2 * ((P.con k).quadCoeff • xStar + (P.con k).lin)) i =
        2 * (∑ k : m, γ k * (P.con k).quadCoeff) * xStar i +
          2 * ∑ k : m, γ k * (P.con k).lin i := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsum_lin : (2 * ∑ k : m, γ k • (P.con k).lin) i = 2 * ∑ k : m, γ k * (P.con k).lin i := by
      simp only [Pi.mul_apply, Pi.ofNat_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h2lin : (2 * P.obj.lin) i = 2 * P.obj.lin i := rfl
    rw [hobj, hcon, hsum_lin, h2lin]
    ring
  rw [QCQP.isKKT_iff, ScalarQCQP.isScalarKKT_def, hmat, smul_one_posSemidef_iff, hgrad]
  simp only [ScalarQCQP.toQCQP_con, ScalarQuadFunc.toQuadFunc_eval]
  tauto

/-- **Sufficiency of scalar KKT conditions for global optimality**:
if `xStar` is feasible for `P : ScalarQCQP n m` and satisfies `P.IsScalarKKT xStar γ` for some
`γ : m → ℝ`, then `xStar` is a global minimizer of `P` (without needing `m + 1 < n`, Slater's
condition, or `[Nonempty n]`). -/
theorem ScalarQCQP.isGlobalMin_of_isScalarKKT (P : ScalarQCQP n m) {xStar : n → ℝ} {γ : m → ℝ}
    (hfeas : P.IsFeasible xStar) (hkkt : P.IsScalarKKT xStar γ) :
    P.IsGlobalMin xStar := by
  obtain ⟨hγ_nn, haL_nn, hstat, hcomp⟩ := hkkt
  refine ⟨hfeas, fun x hx ↦ ?_⟩
  let aL : ℝ := P.obj.quadCoeff + ∑ k : m, γ k * (P.con k).quadCoeff
  let bL : n → ℝ := P.obj.lin + ∑ k : m, γ k • (P.con k).lin
  have hbL_eq : ∀ i : n, bL i = -(aL * xStar i) := fun i ↦ by
    have hi := congr_fun hstat i
    simp only [aL, bL, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, Pi.smul_apply,
      Finset.sum_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at hi ⊢
    linarith
  have hbL_dot : ∀ z : n → ℝ, bL ⬝ᵥ z = -(aL * (xStar ⬝ᵥ z)) := fun z ↦ by
    simp only [dotProduct, hbL_eq]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hL_eval : ∀ z : n → ℝ,
      P.obj.eval z + ∑ k : m, γ k * (P.con k).eval z =
        aL * (z ⬝ᵥ z) + 2 * (bL ⬝ᵥ z) + (P.obj.const + ∑ k : m, γ k * (P.con k).const) := by
    intro z
    simp only [aL, bL, ScalarQuadFunc.eval_apply, add_dotProduct, sum_dotProduct, smul_dotProduct,
      smul_eq_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hsum1 : ∑ k : m, γ k * ((P.con k).quadCoeff * (z ⬝ᵥ z)) =
        (∑ k : m, γ k * (P.con k).quadCoeff) * (z ⬝ᵥ z) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hsum2 : ∑ k : m, γ k * (2 * ((P.con k).lin ⬝ᵥ z)) =
        2 * ∑ k : m, γ k * ((P.con k).lin ⬝ᵥ z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum1, hsum2, ← Finset.mul_sum]
    ring
  have hdiff :
      (P.obj.eval x + ∑ k : m, γ k * (P.con k).eval x) -
        (P.obj.eval xStar + ∑ k : m, γ k * (P.con k).eval xStar) =
        aL * ((x - xStar) ⬝ᵥ (x - xStar)) := by
    rw [hL_eval x, hL_eval xStar, hbL_dot x, hbL_dot xStar]
    have hcomm : x ⬝ᵥ xStar = xStar ⬝ᵥ x := dotProduct_comm x xStar
    simp only [sub_dotProduct, dotProduct_sub, hcomm]
    ring
  have hnn : 0 ≤ aL * ((x - xStar) ⬝ᵥ (x - xStar)) :=
    mul_nonneg haL_nn (dotProduct_self_star_nonneg (x - xStar))
  have hsum_star : ∑ k : m, γ k * (P.con k).eval xStar = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hcomp k
  have hsum_x : ∑ k : m, γ k * (P.con k).eval x ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hγ_nn k) (hx k)
  linarith

/-- **Necessity of Fritz-John conditions for `ScalarQCQP`**. -/
theorem ScalarQCQP.exists_isFritzJohn_of_isGlobalMin [DecidableEq n] (P : ScalarQCQP n m)
    (hdim : Fintype.card m + 1 < Fintype.card n) {xStar : n → ℝ} (hmin : P.IsGlobalMin xStar) :
    ∃ (γ₀ : ℝ) (γ : m → ℝ), P.toQCQP.IsFritzJohn xStar γ₀ γ :=
  P.toQCQP.exists_isFritzJohn_of_isScalar P.isScalar_toQCQP hdim
    ((P.toQCQP_isGlobalMin_iff xStar).mpr hmin)

/-- **Necessary and sufficient KKT characterization for `ScalarQCQP`**. -/
theorem ScalarQCQP.isGlobalMin_iff_exists_isKKT [DecidableEq n] (P : ScalarQCQP n m)
    (hdim : Fintype.card m + 1 < Fintype.card n) (hSlater : P.HasSlater)
    {xStar : n → ℝ} (hfeas : P.IsFeasible xStar) :
    P.IsGlobalMin xStar ↔ ∃ γ : m → ℝ, P.toQCQP.IsKKT xStar γ := by
  rw [← P.toQCQP_isGlobalMin_iff]
  exact P.toQCQP.isGlobalMin_iff_exists_isKKT_of_isScalar P.isScalar_toQCQP hdim
    (P.toQCQP_hasSlater_iff.mpr hSlater) ((P.toQCQP_isFeasible_iff xStar).mpr hfeas)

/-- **Necessary and sufficient scalar KKT characterization for `ScalarQCQP`**. -/
theorem ScalarQCQP.isGlobalMin_iff_exists_isScalarKKT (P : ScalarQCQP n m)
    (hdim : Fintype.card m + 1 < Fintype.card n) (hSlater : P.HasSlater)
    {xStar : n → ℝ} (hfeas : P.IsFeasible xStar) :
    P.IsGlobalMin xStar ↔ ∃ γ : m → ℝ, P.IsScalarKKT xStar γ := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  rw [P.isGlobalMin_iff_exists_isKKT hdim hSlater hfeas]
  exact exists_congr fun γ ↦ (P.isScalarKKT_iff_isKKT xStar γ).symm

/-- **Unconditional non-degenerate active-KKT witness for `ScalarQCQP`** on `Fin 3` with `m = 1`:
minimizing `J(x) = -‖x‖² + 2 x₀` subject to `f₁(x) = ‖x‖² - 1 ≤ 0`, Slater's condition holds at
`x₀ = 0`, `x* = (-1, 0, 0) ≠ 0` is a global minimizer, and `γ = 2 ≠ 0` is a scalar KKT
multiplier with `a_J + γ a₁ = 1 ≥ 0`. -/
theorem exists_scalarQCQP_kkt_witness :
    ∃ (P : ScalarQCQP (Fin 3) (Fin 1)) (xStar : Fin 3 → ℝ) (γ : Fin 1 → ℝ),
      xStar ≠ 0 ∧
      P.obj.lin ≠ 0 ∧
      γ ≠ 0 ∧
      P.HasSlater ∧
      P.IsGlobalMin xStar ∧
      P.IsScalarKKT xStar γ := by
  let P : ScalarQCQP (Fin 3) (Fin 1) :=
    { obj := { quadCoeff := -1, lin := ![1, 0, 0], const := 0 }
      con := fun _ ↦ { quadCoeff := 1, lin := 0, const := -1 } }
  let xStar : Fin 3 → ℝ := ![-1, 0, 0]
  let γ : Fin 1 → ℝ := fun _ ↦ 2
  have hx_ne : xStar ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [xStar] at h0
  have hlin_ne : P.obj.lin ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [P] at h0
  have hγ_ne : γ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [γ] at h0
  have hSlater : P.HasSlater := ⟨0, fun _ ↦ by
    simp [P, ScalarQuadFunc.eval_apply]⟩
  have hactive : (P.con 0).eval xStar = 0 := by
    simp only [P, xStar, ScalarQuadFunc.eval_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    norm_num
  have hfeas : P.IsFeasible xStar := fun k ↦ by
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    exact le_of_eq hactive
  have hkkt : P.IsScalarKKT xStar γ := by
    refine ⟨fun _ ↦ by norm_num [γ], ?_, ?_, ?_⟩
    · simp [P, γ]
    · ext i
      fin_cases i
      · simp [P, xStar, γ]
        norm_num
      · simp [P, xStar, γ]
      · simp [P, xStar, γ]
    · intro k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [hactive, mul_zero]
  exact ⟨P, xStar, γ, hx_ne, hlin_ne, hγ_ne, hSlater,
    P.isGlobalMin_of_isScalarKKT hfeas hkkt, hkkt⟩

end

end SQCQPOptimality

end Papers.arxiv_2206_00618
