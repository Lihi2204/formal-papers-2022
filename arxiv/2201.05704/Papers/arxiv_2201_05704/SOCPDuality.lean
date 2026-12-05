module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.Optimization.Conic.SecondOrderCone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General SOCP Duality, Variable Elimination, and IEEE-754 Rounding Bounds

This module formalizes Appendix II of Ethan Patrick White, "Erdős' minimum overlap problem"
(`arXiv:2201.05704v1`) under standard Lean axioms:

1. **General SOCP primal–dual weak duality and equality elimination**: embedding second-order
   cone constraints into `ProperCone.secondOrderCone`, deriving the bilinear cone pairing
   inequality from Hilbert self-duality (`ProperCone.isSelfDual_secondOrderCone`), proving
   `general_socp_weak_duality`, formalizing equality-constraint elimination
   via `elimDualMultiplier`, and providing a concrete non-vacuity witness on `n = 1, m = 2`.
2. **Higham IEEE-754 summation and dot-product rounding bounds**: deriving Higham's
   `k * u / (1 - k * u)` factor bound, left-to-right summation bound, repaired dot-product error
   bounds (`abs_dot_sub_flDot_two_term_higham`, `abs_dot_sub_flDot_higham`), compiling
   counterexamples (`not_literal_FLerr_one`, `not_literal_FLerr_two`) to the literal `(n - 1)`
   exponent in , and verifying the `< 10^{-13}` floating-point error margin for
    at `n = 14000`, `u = 2^{-53}`.

## Main declarations

* `Papers.arxiv_2201_05704.socpVec`, `Papers.arxiv_2201_05704.socpPair`,
  `Papers.arxiv_2201_05704.mem_secondOrderCone_socpPair_iff`,
  `Papers.arxiv_2201_05704.dotProduct_add_mul_nonneg_of_mem_soc`: second-order cone embedding
  and self-dual inner-product nonnegativity.
* `Papers.arxiv_2201_05704.IsGeneralSOCPPrimalFeasible`,
  `Papers.arxiv_2201_05704.IsGeneralSOCPDualFeasible`,
  `Papers.arxiv_2201_05704.general_socp_weak_duality`: general SOCP formulation and weak duality.
* `Papers.arxiv_2201_05704.elimDualMultiplier`, `Papers.arxiv_2201_05704.elimDualZ`,
  `Papers.arxiv_2201_05704.elimDualY`,
  `Papers.arxiv_2201_05704.isGeneralSOCPDualFeasible_elim`,
  `Papers.arxiv_2201_05704.elim_socp_weak_duality`,
  `Papers.arxiv_2201_05704.exists_general_socp_weak_duality_elim_witness`: equality-constraint
  elimination and `n = 1, m = 2` non-vacuity witness.
* `Papers.arxiv_2201_05704.one_add_pow_sub_one_le_higham`,
  `Papers.arxiv_2201_05704.abs_sum_sub_flSum_higham`,
  `Papers.arxiv_2201_05704.abs_dot_sub_flDot_two_term_higham`,
  `Papers.arxiv_2201_05704.abs_dot_sub_flDot_higham`: Higham summation and dot-product bounds.
* `Papers.arxiv_2201_05704.not_literal_FLerr_one`,
  `Papers.arxiv_2201_05704.not_literal_FLerr_two`,
  `Papers.arxiv_2201_05704.findualcon_ieee754_error_lt`,
  `Papers.arxiv_2201_05704.findualcon_ieee754_abs_dot_sub_flDot_lt`: counterexamples to literal
   and IEEE-754 verification of .

## Source correspondence

* Appendix II (`minimum_overlap_7.tex`, lines 912–931, , ,
  ): general SOCP primal/dual pair and variable elimination.
* Appendix II.2 (`minimum_overlap_7.tex`, lines 1166–1186, , ):
  IEEE-754 floating-point summation/dot-product error estimates and final dual constraint check.

## Formalization Notes

* Appendix II.2 (`minimum_overlap_7.tex`, line 1180, , `arXiv:2201.05704v1`): the
  literal dot-product error estimate uses `(n - 1)` in both bounds, omitting the first-stage
  multiplication rounding error `∑ |x_i y_i - fl(x_i y_i)|`. This fails already at `n = 1`
  (`not_literal_FLerr_one`) and at `n = 2` (`not_literal_FLerr_two`). Adding that term yields the
  exact two-term bound (`abs_dot_sub_flDot_two_term_higham`) and the repaired Higham factor
  `n u / (1 - n u)` (`abs_dot_sub_flDot_higham`), preserving the `< 10^{-13}` margin in
   (`findualcon_ieee754_error_lt`).
-/

public section

namespace Papers.arxiv_2201_05704

/-! ### Second-order cone embeddings and bilinear pairing -/

section SecondOrderCone

/-- Embed a real tuple `v : Fin k → ℝ` into `EuclideanSpace ℝ (Fin k)`. -/
def socpVec {k : ℕ} (v : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v

/-- Definitional function equality for `socpVec`. -/
theorem socpVec_def {k : ℕ} : (socpVec (k := k)) = fun v ↦ WithLp.toLp 2 v := by rfl

/-- Evaluation formula for `socpVec`. -/
@[simp, grind =] theorem socpVec_apply {k : ℕ} (v : Fin k → ℝ) :
    socpVec v = WithLp.toLp 2 v := by rfl

/-- Embed a scalar-vector pair `(r, v)` into `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin k))`. -/
def socpPair {k : ℕ} (r : ℝ) (v : Fin k → ℝ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin k)) :=
  WithLp.toLp 2 (r, WithLp.toLp 2 v)

/-- Definitional function equality for `socpPair`. -/
theorem socpPair_def {k : ℕ} :
    (socpPair (k := k)) = fun r v ↦ WithLp.toLp 2 (r, WithLp.toLp 2 v) := by rfl

/-- First coordinate of `socpPair r v`. -/
@[simp, grind =] theorem socpPair_fst {k : ℕ} (r : ℝ) (v : Fin k → ℝ) :
    (socpPair r v).fst = r := by rfl

/-- Second coordinate of `socpPair r v`. -/
@[simp, grind =] theorem socpPair_snd {k : ℕ} (r : ℝ) (v : Fin k → ℝ) :
    (socpPair r v).snd = WithLp.toLp 2 v := by rfl

/-- Euclidean norm squared of `WithLp.toLp 2 v` equals the sum of squared coordinates. -/
theorem norm_sq_toLp_fin {k : ℕ} (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin k, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Membership of `socpPair r v` in `ProperCone.secondOrderCone` holds iff
`‖WithLp.toLp 2 v‖ ≤ r`. -/
theorem mem_secondOrderCone_socpPair_iff {k : ℕ} (r : ℝ) (v : Fin k → ℝ) :
    socpPair r v ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin k)) ↔
      ‖WithLp.toLp 2 v‖ ≤ r := by
  rw [ProperCone.mem_secondOrderCone_iff, socpPair_fst, socpPair_snd]

/-- Sum-of-squares characterization of `socpPair r v ∈ ProperCone.secondOrderCone`. -/
theorem mem_secondOrderCone_socpPair_iff_sq {k : ℕ} (r : ℝ) (v : Fin k → ℝ) :
    socpPair r v ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin k)) ↔
      0 ≤ r ∧ ∑ i : Fin k, (v i) ^ 2 ≤ r ^ 2 := by
  rw [mem_secondOrderCone_socpPair_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hr, hsq⟩ ↦ ?_⟩
  · have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_sq_toLp_fin] at hsq
    exact ⟨(norm_nonneg _).trans h, hsq⟩
  · rw [← norm_sq_toLp_fin] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp hsq

/-- Explicit inner product of two embedded Lorentz pairs `socpPair r u` and `socpPair y z`. -/
theorem inner_socpPair {k : ℕ} (r y : ℝ) (u z : Fin k → ℝ) :
    inner ℝ (socpPair r u) (socpPair y z) = r * y + u ⬝ᵥ z := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  change y * r + ∑ i : Fin k, z i * u i = r * y + ∑ i : Fin k, u i * z i
  simp only [mul_comm]

/-- Fundamental second-order cone inner-product inequality: if `‖WithLp.toLp 2 u‖ ≤ r` and
`‖WithLp.toLp 2 z‖ ≤ y`, then `0 ≤ r * y + u ⬝ᵥ z`, proved directly from Hilbert self-duality
of `ProperCone.secondOrderCone`. -/
theorem dotProduct_add_mul_nonneg_of_mem_soc {k : ℕ} {r y : ℝ} {u z : Fin k → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ ≤ r) (hz : ‖WithLp.toLp 2 z‖ ≤ y) :
    0 ≤ r * y + u ⬝ᵥ z := by
  have hu_mem : socpPair r u ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin k)) :=
    (mem_secondOrderCone_socpPair_iff r u).mpr hu
  have hz_mem : socpPair y z ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin k)) :=
    (mem_secondOrderCone_socpPair_iff y z).mpr hz
  have hdual := (ProperCone.isSelfDual_secondOrderCone
    (E := EuclideanSpace ℝ (Fin k))).mem_iff_forall_inner_nonneg.mp hu_mem (socpPair y z) hz_mem
  rwa [inner_socpPair] at hdual

/-- Cauchy–Schwarz bound for second-order cone vectors via Hilbert self-duality on
`socpPair r (-u)` and `socpPair r u`. -/
theorem abs_dotProduct_le_mul_of_mem_soc {k : ℕ} {r y : ℝ} {u z : Fin k → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ ≤ r) (hz : ‖WithLp.toLp 2 z‖ ≤ y) :
    |u ⬝ᵥ z| ≤ r * y := by
  have hneg_norm : ‖WithLp.toLp 2 (-u)‖ ≤ r := by
    have hneg_eq : WithLp.toLp 2 (-u) = -WithLp.toLp 2 u := rfl
    rwa [hneg_eq, norm_neg]
  have hpos := dotProduct_add_mul_nonneg_of_mem_soc hu hz
  have hneg := dotProduct_add_mul_nonneg_of_mem_soc hneg_norm hz
  rw [neg_dotProduct] at hneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SecondOrderCone

/-! ### General SOCP primal, dual, weak duality, and equality elimination -/

section GeneralSOCP

/-- Primal feasibility for the general indexed SOCP: for every block
`i : Fin m`, `‖A_i x + b_i‖ ≤ c_i ⬝ᵥ x + d_i`. -/
def IsGeneralSOCPPrimalFeasible {n m : ℕ} (k : Fin m → ℕ)
    (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ)
    (b : ∀ i : Fin m, Fin (k i) → ℝ)
    (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin m,
    socpPair ((c i ⬝ᵥ x) + d i) (fun r ↦ (A i r ⬝ᵥ x) + b i r) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (k i)))

/-- Definitional expansion of `IsGeneralSOCPPrimalFeasible`. -/
theorem isGeneralSOCPPrimalFeasible_def {n m : ℕ} (k : Fin m → ℕ)
    (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ) (b : ∀ i : Fin m, Fin (k i) → ℝ)
    (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ) (x : Fin n → ℝ) :
    IsGeneralSOCPPrimalFeasible k A b c d x =
      (∀ i : Fin m,
        socpPair ((c i ⬝ᵥ x) + d i) (fun r ↦ (A i r ⬝ᵥ x) + b i r) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (k i)))) := by rfl

/-- Norm characterization of `IsGeneralSOCPPrimalFeasible`. -/
@[simp] theorem isGeneralSOCPPrimalFeasible_iff {n m : ℕ} (k : Fin m → ℕ)
    (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ) (b : ∀ i : Fin m, Fin (k i) → ℝ)
    (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ) (x : Fin n → ℝ) :
    IsGeneralSOCPPrimalFeasible k A b c d x ↔
      ∀ i : Fin m, ‖WithLp.toLp 2 (fun r ↦ (A i r ⬝ᵥ x) + b i r)‖ ≤ (c i ⬝ᵥ x) + d i := by
  simp only [isGeneralSOCPPrimalFeasible_def, mem_secondOrderCone_socpPair_iff]

/-- Dual feasibility for the general indexed SOCP: each `(y_i, z_i)` lies
in the second-order cone and `∑ i, (A_i^T z_i + c_i y_i) = Φ`. -/
def IsGeneralSOCPDualFeasible {n m : ℕ} (k : Fin m → ℕ) (phi : Fin n → ℝ)
    (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ) (c : Fin m → Fin n → ℝ)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ) : Prop :=
  (∀ i : Fin m,
    socpPair (y i) (z i) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (k i)))) ∧
    (∀ j : Fin n,
      ∑ i : Fin m, ((∑ r : Fin (k i), A i r j * z i r) + c i j * y i) = phi j)

/-- Definitional expansion of `IsGeneralSOCPDualFeasible`. -/
theorem isGeneralSOCPDualFeasible_def {n m : ℕ} (k : Fin m → ℕ) (phi : Fin n → ℝ)
    (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ) (c : Fin m → Fin n → ℝ)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ) :
    IsGeneralSOCPDualFeasible k phi A c z y =
      ((∀ i : Fin m,
        socpPair (y i) (z i) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (k i)))) ∧
        (∀ j : Fin n,
          ∑ i : Fin m, ((∑ r : Fin (k i), A i r j * z i r) + c i j * y i) = phi j)) := by rfl

/-- Norm-and-equality characterization of `IsGeneralSOCPDualFeasible`. -/
@[simp] theorem isGeneralSOCPDualFeasible_iff {n m : ℕ} (k : Fin m → ℕ) (phi : Fin n → ℝ)
    (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ) (c : Fin m → Fin n → ℝ)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ) :
    IsGeneralSOCPDualFeasible k phi A c z y ↔
      (∀ i : Fin m, ‖WithLp.toLp 2 (z i)‖ ≤ y i) ∧
        (∀ j : Fin n,
          ∑ i : Fin m, ((∑ r : Fin (k i), A i r j * z i r) + c i j * y i) = phi j) := by
  simp only [isGeneralSOCPDualFeasible_def, mem_secondOrderCone_socpPair_iff]

/-- Weak duality for general SOCP ( and ):
any dual-feasible `(z, y)` bounds any primal-feasible `x` from below:
`-∑ i, (b_i ⬝ᵥ z_i + d_i y_i) ≤ Φ ⬝ᵥ x`. -/
theorem general_socp_weak_duality {n m : ℕ} {k : Fin m → ℕ} {phi : Fin n → ℝ}
    {A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ} {b : ∀ i : Fin m, Fin (k i) → ℝ}
    {c : Fin m → Fin n → ℝ} {d : Fin m → ℝ} {x : Fin n → ℝ}
    {z : ∀ i : Fin m, Fin (k i) → ℝ} {y : Fin m → ℝ}
    (hx : IsGeneralSOCPPrimalFeasible k A b c d x)
    (hzy : IsGeneralSOCPDualFeasible k phi A c z y) :
    -∑ i : Fin m, ((b i ⬝ᵥ z i) + d i * y i) ≤ phi ⬝ᵥ x := by
  rw [isGeneralSOCPPrimalFeasible_iff] at hx
  rw [isGeneralSOCPDualFeasible_iff] at hzy
  rcases hzy with ⟨hcone, heq⟩
  have hphi_x : phi ⬝ᵥ x =
      ∑ i : Fin m, ((∑ r : Fin (k i), (A i r ⬝ᵥ x) * z i r) + (c i ⬝ᵥ x) * y i) := by
    calc
      phi ⬝ᵥ x = ∑ j : Fin n,
            (∑ i : Fin m, ((∑ r : Fin (k i), A i r j * z i r) + c i j * y i)) * x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [heq j]
      _ = ∑ j : Fin n,
            ∑ i : Fin m, ((∑ r : Fin (k i), A i r j * z i r) * x j + c i j * y i * x j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin m,
            ∑ j : Fin n, ((∑ r : Fin (k i), A i r j * z i r) * x j + c i j * y i * x j) :=
          Finset.sum_comm
      _ = ∑ i : Fin m, ((∑ r : Fin (k i), (A i r ⬝ᵥ x) * z i r) + (c i ⬝ᵥ x) * y i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_add_distrib]
          congr 1
          · calc
              ∑ j : Fin n, (∑ r : Fin (k i), A i r j * z i r) * x j
                  = ∑ j : Fin n, ∑ r : Fin (k i), (A i r j * x j) * z i r := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
              _ = ∑ r : Fin (k i), ∑ j : Fin n, (A i r j * x j) * z i r := Finset.sum_comm
              _ = ∑ r : Fin (k i), (A i r ⬝ᵥ x) * z i r := by
                    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.sum_mul]; rfl
          · simp only [dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_nonneg : 0 ≤ phi ⬝ᵥ x + ∑ i : Fin m, ((b i ⬝ᵥ z i) + d i * y i) := by
    rw [hphi_x, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hpair := dotProduct_add_mul_nonneg_of_mem_soc (hx i) (hcone i)
    have hid :
        ((∑ r : Fin (k i), (A i r ⬝ᵥ x) * z i r) + (c i ⬝ᵥ x) * y i) +
            ((b i ⬝ᵥ z i) + d i * y i) =
          ((c i ⬝ᵥ x) + d i) * y i + (fun r ↦ (A i r ⬝ᵥ x) + b i r) ⬝ᵥ z i := by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib]; ring
    linarith
  linarith

/-- Eliminated dual multiplier `y_{elimIdx j}` solving row `j` of the dual equality constraints
 in terms of the remaining variables on `Finset.univ \ image elimIdx`. -/
noncomputable def elimDualMultiplier {n m : ℕ} (k : Fin m → ℕ)
    (phi : Fin n → ℝ) (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ)
    (c : Fin m → Fin n → ℝ) (elimIdx : Fin n → Fin m)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ) (j : Fin n) : ℝ :=
  (phi j - ∑ i ∈ Finset.univ \ Finset.univ.image elimIdx,
    ((∑ r : Fin (k i), A i r j * z i r) + c i j * y i)) / c (elimIdx j) j

/-- Definitional expansion of `elimDualMultiplier`. -/
theorem elimDualMultiplier_def {n m : ℕ} (k : Fin m → ℕ)
    (phi : Fin n → ℝ) (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ)
    (c : Fin m → Fin n → ℝ) (elimIdx : Fin n → Fin m)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ) (j : Fin n) :
    elimDualMultiplier k phi A c elimIdx z y j =
      (phi j - ∑ i ∈ Finset.univ \ Finset.univ.image elimIdx,
        ((∑ r : Fin (k i), A i r j * z i r) + c i j * y i)) / c (elimIdx j) j := by rfl

/-- Extended dual vector `z'` setting `z' i = 0` on eliminated indices `i ∈ image elimIdx`
and retaining `z i` elsewhere. -/
def elimDualZ {n m : ℕ} (k : Fin m → ℕ) (elimIdx : Fin n → Fin m)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (i : Fin m) : Fin (k i) → ℝ :=
  if i ∈ Finset.univ.image elimIdx then 0 else z i

/-- Definitional expansion of `elimDualZ`. -/
theorem elimDualZ_def {n m : ℕ} (k : Fin m → ℕ) (elimIdx : Fin n → Fin m)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (i : Fin m) :
    elimDualZ k elimIdx z i = if i ∈ Finset.univ.image elimIdx then 0 else z i := by rfl

/-- Value of `elimDualZ` on an eliminated index `elimIdx j`. -/
@[simp] theorem elimDualZ_elim {n m : ℕ} (k : Fin m → ℕ) (elimIdx : Fin n → Fin m)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (j : Fin n) :
    elimDualZ k elimIdx z (elimIdx j) = 0 := by
  rw [elimDualZ_def, ite_eq_left_iff]
  exact fun h ↦ absurd (Finset.mem_image_of_mem elimIdx (Finset.mem_univ j)) h

/-- Value of `elimDualZ` outside `Finset.univ.image elimIdx`. -/
@[simp] theorem elimDualZ_of_not_mem {n m : ℕ} (k : Fin m → ℕ) (elimIdx : Fin n → Fin m)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) {i : Fin m} (hi : i ∉ Finset.univ.image elimIdx) :
    elimDualZ k elimIdx z i = z i := by
  rw [elimDualZ_def, ite_eq_right_iff]; exact fun h ↦ absurd h hi

/-- Extended dual scalar multiplier `y'` assigning `elimDualMultiplier ... j` at `elimIdx j`
and retaining `y i` elsewhere. -/
noncomputable def elimDualY {n m : ℕ} (k : Fin m → ℕ)
    (phi : Fin n → ℝ) (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ)
    (c : Fin m → Fin n → ℝ) (elimIdx : Fin n → Fin m)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  if i ∈ Finset.univ.image elimIdx then
    ∑ j : Fin n, if elimIdx j = i then elimDualMultiplier k phi A c elimIdx z y j else 0
  else y i

/-- Definitional expansion of `elimDualY`. -/
theorem elimDualY_def {n m : ℕ} (k : Fin m → ℕ)
    (phi : Fin n → ℝ) (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ)
    (c : Fin m → Fin n → ℝ) (elimIdx : Fin n → Fin m)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    elimDualY k phi A c elimIdx z y i =
      if i ∈ Finset.univ.image elimIdx then
        ∑ j : Fin n, if elimIdx j = i then elimDualMultiplier k phi A c elimIdx z y j else 0
      else y i := by rfl

/-- Value of `elimDualY` at an eliminated index `elimIdx j` when `elimIdx` is injective. -/
theorem elimDualY_elim {n m : ℕ} (k : Fin m → ℕ)
    (phi : Fin n → ℝ) (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ)
    (c : Fin m → Fin n → ℝ) {elimIdx : Fin n → Fin m}
    (helim_inj : Function.Injective elimIdx)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ) (j : Fin n) :
    elimDualY k phi A c elimIdx z y (elimIdx j) =
      elimDualMultiplier k phi A c elimIdx z y j := by
  rw [elimDualY_def]
  have hmem : elimIdx j ∈ Finset.univ.image elimIdx :=
    Finset.mem_image_of_mem elimIdx (Finset.mem_univ j)
  simp only [hmem, ↓reduceIte, helim_inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ]

/-- Value of `elimDualY` outside `Finset.univ.image elimIdx`. -/
@[simp] theorem elimDualY_of_not_mem {n m : ℕ} (k : Fin m → ℕ)
    (phi : Fin n → ℝ) (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ)
    (c : Fin m → Fin n → ℝ) (elimIdx : Fin n → Fin m)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ) {i : Fin m}
    (hi : i ∉ Finset.univ.image elimIdx) :
    elimDualY k phi A c elimIdx z y i = y i := by
  rw [elimDualY_def, ite_eq_right_iff]; exact fun h ↦ absurd h hi

/-- Equality-constraint elimination: if `elimIdx : Fin n → Fin m` is
injective, each `k (elimIdx j) = 0`, `c (elimIdx j)` is supported exclusively at coordinate `j`
with `c (elimIdx j) j ≠ 0`, the reduced variables satisfy `‖z i‖ ≤ y i` outside `image elimIdx`,
and `0 ≤ elimDualMultiplier ... j` for all `j`, then `(elimDualZ, elimDualY)` is dual-feasible
for the full SOCP. -/
theorem isGeneralSOCPDualFeasible_elim {n m : ℕ} (k : Fin m → ℕ)
    (phi : Fin n → ℝ) (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ)
    (c : Fin m → Fin n → ℝ) {elimIdx : Fin n → Fin m}
    (helim_inj : Function.Injective elimIdx) (_hk : ∀ j : Fin n, k (elimIdx j) = 0)
    (hc_ne : ∀ j : Fin n, c (elimIdx j) j ≠ 0)
    (hc_zero : ∀ j j' : Fin n, j' ≠ j → c (elimIdx j) j' = 0)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ)
    (hcone : ∀ i ∉ Finset.univ.image elimIdx, ‖WithLp.toLp 2 (z i)‖ ≤ y i)
    (hy_nonneg : ∀ j : Fin n, 0 ≤ elimDualMultiplier k phi A c elimIdx z y j) :
    IsGeneralSOCPDualFeasible k phi A c
      (elimDualZ k elimIdx z) (elimDualY k phi A c elimIdx z y) := by
  rw [isGeneralSOCPDualFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j' ↦ ?_⟩
  · by_cases hi : i ∈ Finset.univ.image elimIdx
    · rw [Finset.mem_image] at hi
      rcases hi with ⟨j, _, rfl⟩
      rw [elimDualZ_elim, elimDualY_elim k phi A c helim_inj]
      have hzero : (WithLp.toLp 2 (0 : Fin (k (elimIdx j)) → ℝ) :
          EuclideanSpace ℝ (Fin (k (elimIdx j)))) = 0 := rfl
      rw [hzero, norm_zero]
      exact hy_nonneg j
    · rw [elimDualZ_of_not_mem k elimIdx z hi, elimDualY_of_not_mem k phi A c elimIdx z y hi]
      exact hcone i hi
  · have hsplit : (Finset.univ : Finset (Fin m)) =
        (Finset.univ \ Finset.univ.image elimIdx) ∪ Finset.univ.image elimIdx := by
      ext i; by_cases hi : i ∈ Finset.univ.image elimIdx <;> simp
    have hdisj : Disjoint (Finset.univ \ Finset.univ.image elimIdx)
        (Finset.univ.image elimIdx) := Finset.sdiff_disjoint
    conv_lhs => rw [hsplit, Finset.sum_union hdisj]
    have hrem :
        ∑ i ∈ Finset.univ \ Finset.univ.image elimIdx,
          ((∑ r : Fin (k i), A i r j' * elimDualZ k elimIdx z i r) +
            c i j' * elimDualY k phi A c elimIdx z y i) =
          ∑ i ∈ Finset.univ \ Finset.univ.image elimIdx,
            ((∑ r : Fin (k i), A i r j' * z i r) + c i j' * y i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hni := (Finset.mem_sdiff.mp hi).2
      rw [elimDualZ_of_not_mem k elimIdx z hni, elimDualY_of_not_mem k phi A c elimIdx z y hni]
    have helim_sum :
        ∑ i ∈ Finset.univ.image elimIdx,
          ((∑ r : Fin (k i), A i r j' * elimDualZ k elimIdx z i r) +
            c i j' * elimDualY k phi A c elimIdx z y i) =
          c (elimIdx j') j' * elimDualMultiplier k phi A c elimIdx z y j' := by
      rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ helim_inj h)]
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          ((∑ r : Fin (k (elimIdx j)), A (elimIdx j) r j' *
              elimDualZ k elimIdx z (elimIdx j) r) +
            c (elimIdx j) j' * elimDualY k phi A c elimIdx z y (elimIdx j)) =
          if j = j' then c (elimIdx j) j' * elimDualMultiplier k phi A c elimIdx z y j
          else 0 := by
        intro j _
        rw [elimDualZ_elim, elimDualY_elim k phi A c helim_inj]
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        split_ifs with hj
        · rfl
        · rw [hc_zero j j' (Ne.symm hj), zero_mul]
      rw [Finset.sum_congr rfl hterm]
      simp [Finset.sum_ite_eq']
    rw [hrem, helim_sum, elimDualMultiplier_def, mul_div_cancel₀ _ (hc_ne j')]
    ring

/-- Exact dual objective formula for the eliminated dual solution `(elimDualZ, elimDualY)`. -/
theorem elim_socp_dual_objective_eq {n m : ℕ} (k : Fin m → ℕ)
    (phi : Fin n → ℝ) (A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ)
    (b : ∀ i : Fin m, Fin (k i) → ℝ) (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ)
    {elimIdx : Fin n → Fin m} (helim_inj : Function.Injective elimIdx)
    (z : ∀ i : Fin m, Fin (k i) → ℝ) (y : Fin m → ℝ) :
    -∑ i : Fin m,
        ((b i ⬝ᵥ elimDualZ k elimIdx z i) + d i * elimDualY k phi A c elimIdx z y i) =
      -(∑ i ∈ Finset.univ \ Finset.univ.image elimIdx, ((b i ⬝ᵥ z i) + d i * y i) +
        ∑ j : Fin n, d (elimIdx j) * elimDualMultiplier k phi A c elimIdx z y j) := by
  have hsplit : (Finset.univ : Finset (Fin m)) =
      (Finset.univ \ Finset.univ.image elimIdx) ∪ Finset.univ.image elimIdx := by
    ext i; by_cases hi : i ∈ Finset.univ.image elimIdx <;> simp
  have hdisj : Disjoint (Finset.univ \ Finset.univ.image elimIdx)
      (Finset.univ.image elimIdx) := Finset.sdiff_disjoint
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  congr 2
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hni := (Finset.mem_sdiff.mp hi).2
    rw [elimDualZ_of_not_mem k elimIdx z hni, elimDualY_of_not_mem k phi A c elimIdx z y hni]
  · rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ helim_inj h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [elimDualZ_elim, dotProduct_zero, zero_add, elimDualY_elim k phi A c helim_inj]

/-- Weak duality for the equality-eliminated dual SOCP. -/
theorem elim_socp_weak_duality {n m : ℕ} {k : Fin m → ℕ} {phi : Fin n → ℝ}
    {A : ∀ i : Fin m, Fin (k i) → Fin n → ℝ} {b : ∀ i : Fin m, Fin (k i) → ℝ}
    {c : Fin m → Fin n → ℝ} {d : Fin m → ℝ} {elimIdx : Fin n → Fin m}
    (helim_inj : Function.Injective elimIdx) (hk : ∀ j : Fin n, k (elimIdx j) = 0)
    (hc_ne : ∀ j : Fin n, c (elimIdx j) j ≠ 0)
    (hc_zero : ∀ j j' : Fin n, j' ≠ j → c (elimIdx j) j' = 0)
    {x : Fin n → ℝ} (hx : IsGeneralSOCPPrimalFeasible k A b c d x)
    {z : ∀ i : Fin m, Fin (k i) → ℝ} {y : Fin m → ℝ}
    (hcone : ∀ i ∉ Finset.univ.image elimIdx, ‖WithLp.toLp 2 (z i)‖ ≤ y i)
    (hy_nonneg : ∀ j : Fin n, 0 ≤ elimDualMultiplier k phi A c elimIdx z y j) :
    -(∑ i ∈ Finset.univ \ Finset.univ.image elimIdx, ((b i ⬝ᵥ z i) + d i * y i) +
      ∑ j : Fin n, d (elimIdx j) * elimDualMultiplier k phi A c elimIdx z y j) ≤ phi ⬝ᵥ x := by
  have hdual :=
    isGeneralSOCPDualFeasible_elim k phi A c helim_inj hk hc_ne hc_zero z y hcone hy_nonneg
  have hwd := general_socp_weak_duality hx hdual
  rwa [elim_socp_dual_objective_eq k phi A b c d helim_inj z y] at hwd

/-- Non-vacuity witness on `n = 1, m = 2` (`k = ![2, 0]`) exhibiting simultaneous strict primal
feasibility, strict dual feasibility via equality-constraint elimination (`elimIdx = ![1]`),
nonzero objective and variables, and the strict weak-duality gap `-12 < 7`. -/
theorem exists_general_socp_weak_duality_elim_witness :
    ∃ (k : Fin 2 → ℕ) (phi : Fin 1 → ℝ)
      (A : ∀ i : Fin 2, Fin (k i) → Fin 1 → ℝ) (b : ∀ i : Fin 2, Fin (k i) → ℝ)
      (c : Fin 2 → Fin 1 → ℝ) (d : Fin 2 → ℝ) (elimIdx : Fin 1 → Fin 2)
      (x : Fin 1 → ℝ) (z : ∀ i : Fin 2, Fin (k i) → ℝ) (y : Fin 2 → ℝ),
      k = ![2, 0] ∧ Function.Injective elimIdx ∧ (∀ j : Fin 1, k (elimIdx j) = 0) ∧
      (∀ j : Fin 1, c (elimIdx j) j ≠ 0) ∧ IsGeneralSOCPPrimalFeasible k A b c d x ∧
      (∀ i ∉ Finset.univ.image elimIdx, ‖WithLp.toLp 2 (z i)‖ ≤ y i) ∧
      (∀ j : Fin 1, 0 ≤ elimDualMultiplier k phi A c elimIdx z y j) ∧
      IsGeneralSOCPDualFeasible k phi A c
        (elimDualZ k elimIdx z) (elimDualY k phi A c elimIdx z y) ∧
      -(∑ i : Fin 2,
          ((b i ⬝ᵥ elimDualZ k elimIdx z i) +
            d i * elimDualY k phi A c elimIdx z y i)) ≤ phi ⬝ᵥ x ∧
      -(∑ i : Fin 2,
          ((b i ⬝ᵥ elimDualZ k elimIdx z i) +
            d i * elimDualY k phi A c elimIdx z y i)) = -12 ∧ phi ⬝ᵥ x = 7 := by
  let k : Fin 2 → ℕ := ![2, 0]
  let phi : Fin 1 → ℝ := ![7]
  let A : ∀ i : Fin 2, Fin (k i) → Fin 1 → ℝ
    | ⟨0, _⟩ => ![![3], ![0]]
    | ⟨1, _⟩ => fun r _ ↦ Fin.elim0 r
  let b : ∀ i : Fin 2, Fin (k i) → ℝ
    | ⟨0, _⟩ => ![0, 4]
    | ⟨1, _⟩ => fun r ↦ Fin.elim0 r
  let c : Fin 2 → Fin 1 → ℝ := ![![1], ![2]]
  let d : Fin 2 → ℝ := ![5, 2]
  let elimIdx : Fin 1 → Fin 2 := ![1]
  let x : Fin 1 → ℝ := ![1]
  let z : ∀ i : Fin 2, Fin (k i) → ℝ
    | ⟨0, _⟩ => ![1, 0]
    | ⟨1, _⟩ => fun r ↦ Fin.elim0 r
  let y : Fin 2 → ℝ := ![2, 0]
  have helim_inj : Function.Injective elimIdx := fun a b _ ↦ Subsingleton.elim a b
  have hk : ∀ j : Fin 1, k (elimIdx j) = 0 := fun j ↦ by rw [Subsingleton.elim j 0]; rfl
  have hc_ne : ∀ j : Fin 1, c (elimIdx j) j ≠ 0 := fun j ↦ by
    rw [Subsingleton.elim j 0]; simp [c, elimIdx]
  have hc_zero : ∀ j j' : Fin 1, j' ≠ j → c (elimIdx j) j' = 0 := fun j j' hj ↦
    absurd (Subsingleton.elim j' j) hj
  have hprimal : IsGeneralSOCPPrimalFeasible k A b c d x := by
    rw [isGeneralSOCPPrimalFeasible_def]
    rintro ⟨i, hi⟩
    interval_cases i
    · rw [mem_secondOrderCone_socpPair_iff_sq]
      refine ⟨by simp [c, d, x]; norm_num, ?_⟩
      change ∑ r : Fin 2, (A 0 r ⬝ᵥ x + b 0 r) ^ 2 ≤ (c 0 ⬝ᵥ x + d 0) ^ 2
      rw [Fin.sum_univ_two]
      simp [A, b, c, d, x, dotProduct]; norm_num
    · rw [mem_secondOrderCone_socpPair_iff_sq]
      refine ⟨by simp [c, d, x], ?_⟩
      change ∑ r : Fin 0, (A 1 r ⬝ᵥ x + b 1 r) ^ 2 ≤ (c 1 ⬝ᵥ x + d 1) ^ 2
      simp [c, d, x, dotProduct]
  have hcone : ∀ i ∉ Finset.univ.image elimIdx, ‖WithLp.toLp 2 (z i)‖ ≤ y i := by
    rintro ⟨i, hi_lt⟩ hi
    interval_cases i
    · have hnorm_sq : ‖WithLp.toLp 2 (z 0)‖ ^ 2 = (1 : ℝ) ^ 2 := by
        rw [norm_sq_toLp_fin]; change ∑ r : Fin 2, (z 0 r) ^ 2 = 1 ^ 2
        rw [Fin.sum_univ_two]; simp [z]
      have hnorm : ‖WithLp.toLp 2 (z 0)‖ ≤ 1 :=
        (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (le_of_eq hnorm_sq)
      change ‖WithLp.toLp 2 (z 0)‖ ≤ y 0
      linarith [show y 0 = 2 from rfl]
    · exact absurd (Finset.mem_image_of_mem elimIdx (Finset.mem_univ 0)) hi
  have hsdiff : (Finset.univ \ Finset.univ.image elimIdx : Finset (Fin 2)) = {0} := by
    ext ⟨i, hi_lt⟩; interval_cases i <;> simp [elimIdx]
  have hy_elim_val : elimDualMultiplier k phi A c elimIdx z y 0 = 1 := by
    rw [elimDualMultiplier_def, hsdiff, Finset.sum_singleton]
    change (phi 0 - ((∑ r : Fin 2, A 0 r 0 * z 0 r) + c 0 0 * y 0)) / c (elimIdx 0) 0 = 1
    rw [Fin.sum_univ_two]
    simp [phi, A, z, c, y, elimIdx]; norm_num
  have hy_nonneg : ∀ j : Fin 1, 0 ≤ elimDualMultiplier k phi A c elimIdx z y j := fun j ↦ by
    rw [Subsingleton.elim j 0, hy_elim_val]; norm_num
  have hdual :=
    isGeneralSOCPDualFeasible_elim k phi A c helim_inj hk hc_ne hc_zero z y hcone hy_nonneg
  have hobj_dual :
      -(∑ i : Fin 2,
          ((b i ⬝ᵥ elimDualZ k elimIdx z i) +
            d i * elimDualY k phi A c elimIdx z y i)) = -12 := by
    rw [elim_socp_dual_objective_eq k phi A b c d helim_inj z y, hsdiff, Finset.sum_singleton,
      Finset.univ_unique, Finset.sum_singleton]
    change -(((b 0 ⬝ᵥ z 0) + d 0 * y 0) + d 1 * elimDualMultiplier k phi A c elimIdx z y 0) = -12
    rw [hy_elim_val]
    change -(((∑ r : Fin 2, b 0 r * z 0 r) + d 0 * y 0) + d 1 * 1) = -12
    rw [Fin.sum_univ_two]
    simp [b, z, d, y]; norm_num
  have hobj_primal : phi ⬝ᵥ x = 7 := by simp [dotProduct, phi, x]
  refine ⟨k, phi, A, b, c, d, elimIdx, x, z, y, rfl, helim_inj, hk, hc_ne, hprimal,
    hcone, hy_nonneg, hdual, general_socp_weak_duality hprimal hdual, hobj_dual, hobj_primal⟩

end GeneralSOCP

/-! ### Higham IEEE-754 summation and dot-product rounding bounds -/

section HighamFloatingPoint

/-- Elementary algebraic inequality `(1 + u)^k * (1 - k * u) ≤ 1` for `0 ≤ u` and `k * u ≤ 1`. -/
private lemma one_add_pow_mul_one_sub_le_one (k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hku : (k : ℝ) * u ≤ 1) : (1 + u) ^ k * (1 - (k : ℝ) * u) ≤ 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hmu : (m : ℝ) * u ≤ 1 := by
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      nlinarith
    have hstep : (1 + u) * (1 - ((m + 1 : ℕ) : ℝ) * u) ≤ 1 - (m : ℝ) * u := by
      push_cast; nlinarith [sq_nonneg u]
    calc
      (1 + u) ^ (m + 1) * (1 - ((m + 1 : ℕ) : ℝ) * u)
          = (1 + u) ^ m * ((1 + u) * (1 - ((m + 1 : ℕ) : ℝ) * u)) := by rw [pow_succ]; ring
      _ ≤ (1 + u) ^ m * (1 - (m : ℝ) * u) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ 1 := ih hmu

/-- Higham's factor bound: `(1 + u)^k - 1 ≤ k * u / (1 - k * u)` whenever `0 ≤ u` and
`k * u < 1`. -/
theorem one_add_pow_sub_one_le_higham (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hku : (k : ℝ) * u < 1) :
    (1 + u) ^ k - 1 ≤ (k : ℝ) * u / (1 - (k : ℝ) * u) := by
  have hmul : (1 + u) ^ k * (1 - (k : ℝ) * u) ≤ 1 :=
    one_add_pow_mul_one_sub_le_one k hu hku.le
  rw [le_div_iff₀ (sub_pos.mpr hku)]
  linarith

/-- Higham's left-to-right summation rounding bound (`minimum_overlap_7.tex`, line 1174):
`|∑ i, x_i - flSum x η| ≤ ((n - 1) * u / (1 - (n - 1) * u)) * ∑ i, |x_i|`. -/
theorem abs_sum_sub_flSum_higham {n : ℕ} (x η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : ((n - 1 : ℕ) : ℝ) * u < 1) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i - FloatingPoint.flSum x η| ≤
      (((n - 1 : ℕ) : ℝ) * u / (1 - ((n - 1 : ℕ) : ℝ) * u)) * ∑ i : Fin n, |x i| := by
  exact (FloatingPoint.abs_sum_sub_flSum_le_mul x η hu hη).trans
    (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_higham (n - 1) hu hnu)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Explicit two-term pre-rounded dot-product error bound correcting  by keeping the
first-stage multiplication error `u * ∑ |x_i y_i|` alongside the Higham summation error of the
rounded products `flMul (x i) (y i) (δ i)`. -/
theorem abs_dot_sub_flDot_two_term_higham {n : ℕ} (x y δ η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : ((n - 1 : ℕ) : ℝ) * u < 1)
    (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i * y i - FloatingPoint.flDot x y δ η| ≤
      u * ∑ i : Fin n, |x i * y i| +
        (((n - 1 : ℕ) : ℝ) * u / (1 - ((n - 1 : ℕ) : ℝ) * u)) *
          ∑ i : Fin n, |FloatingPoint.flMul (x i) (y i) (δ i)| := by
  let p : Fin n → ℝ := fun i ↦ FloatingPoint.flMul (x i) (y i) (δ i)
  have hflDot : FloatingPoint.flDot x y δ η = FloatingPoint.flSum p η := by
    rw [FloatingPoint.flDot_def]; simp only [p, FloatingPoint.flMul_def]
  have hsplit : ∑ i : Fin n, x i * y i - FloatingPoint.flDot x y δ η =
      (∑ i : Fin n, (x i * y i - p i)) + (∑ i : Fin n, p i - FloatingPoint.flSum p η) := by
    rw [hflDot, Finset.sum_sub_distrib]; ring
  have hmul_err : |∑ i : Fin n, (x i * y i - p i)| ≤ u * ∑ i : Fin n, |x i * y i| := by
    calc
      |∑ i : Fin n, (x i * y i - p i)|
          ≤ ∑ i : Fin n, |x i * y i - p i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, u * |x i * y i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hdiff : x i * y i - p i = -(x i * y i * δ i) := by
            simp only [p, FloatingPoint.flMul_def]; ring
          rw [hdiff, abs_neg, abs_mul, mul_comm |x i * y i|]
          exact mul_le_mul_of_nonneg_right (hδ i) (abs_nonneg _)
      _ = u * ∑ i : Fin n, |x i * y i| := by rw [← Finset.mul_sum]
  have hsum_err : |∑ i : Fin n, p i - FloatingPoint.flSum p η| ≤
      (((n - 1 : ℕ) : ℝ) * u / (1 - ((n - 1 : ℕ) : ℝ) * u)) * ∑ i : Fin n, |p i| :=
    abs_sum_sub_flSum_higham p η hu hnu hη
  calc
    |∑ i : Fin n, x i * y i - FloatingPoint.flDot x y δ η|
        ≤ |∑ i : Fin n, (x i * y i - p i)| +
            |∑ i : Fin n, p i - FloatingPoint.flSum p η| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ u * ∑ i : Fin n, |x i * y i| +
          (((n - 1 : ℕ) : ℝ) * u / (1 - ((n - 1 : ℕ) : ℝ) * u)) *
            ∑ i : Fin n, |p i| := add_le_add hmul_err hsum_err

/-- Repaired Higham floating-point dot-product error bound (, line 1180):
`|∑ i, x_i y_i - flDot x y δ η| ≤ (n * u / (1 - n * u)) * ∑ i, |x_i y_i|`. -/
theorem abs_dot_sub_flDot_higham {n : ℕ} (x y δ η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i * y i - FloatingPoint.flDot x y δ η| ≤
      ((n : ℝ) * u / (1 - (n : ℝ) * u)) * ∑ i : Fin n, |x i * y i| := by
  have hbase := FloatingPoint.abs_dot_sub_flDot_le_mul x y δ η hu hδ hη
  have hsum_eq : ∑ i : Fin n, |x i| * |y i| = ∑ i : Fin n, |x i * y i| :=
    Finset.sum_congr rfl fun i _ ↦ (abs_mul (x i) (y i)).symm
  rw [hsum_eq] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_higham n hu hnu)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Counterexample at `n = 1` refuting the literal `(n - 1)` exponent in
(`minimum_overlap_7.tex`, line 1180): with `u = 2^{-53}`, `x = ![1]`, `y = ![1]`, `δ = ![u]`,
`η = ![0]`, the dot-product error is `u > 0`, whereas both literal `(n - 1)` bounds equal `0`. -/
theorem not_literal_FLerr_one :
    let u : ℝ := (2 : ℝ) ^ (-53 : ℤ)
    let x : Fin 1 → ℝ := ![1]
    let y : Fin 1 → ℝ := ![1]
    let δ : Fin 1 → ℝ := ![u]
    let η : Fin 1 → ℝ := ![0]
    0 < u ∧ (1 : ℝ) * u < 1 ∧ (∀ i, |δ i| ≤ u) ∧ (∀ i, |η i| ≤ u) ∧
      |∑ i : Fin 1, x i * y i - FloatingPoint.flDot x y δ η| = u ∧
      (((1 - 1 : ℕ) : ℝ) * u / (1 - ((1 - 1 : ℕ) : ℝ) * u)) *
          ∑ i : Fin 1, |FloatingPoint.flMul (x i) (y i) (δ i)| <
        |∑ i : Fin 1, x i * y i - FloatingPoint.flDot x y δ η| ∧
      (((1 - 1 : ℕ) : ℝ) * u * (1 + u) / (1 - ((1 - 1 : ℕ) : ℝ) * u)) *
          ∑ i : Fin 1, |x i * y i| <
        |∑ i : Fin 1, x i * y i - FloatingPoint.flDot x y δ η| := by
  intro u x y δ η
  have hu : 0 < u := by norm_num [u]
  have hnu : (1 : ℝ) * u < 1 := by norm_num [u]
  have hδ : ∀ i, |δ i| ≤ u := fun i ↦ by fin_cases i; simp [δ, abs_of_pos hu]
  have hη : ∀ i, |η i| ≤ u := fun i ↦ by fin_cases i; simp [η, hu.le]
  have herr : |∑ i : Fin 1, x i * y i - FloatingPoint.flDot x y δ η| = u := by
    have hfl : FloatingPoint.flDot x y δ η = 1 + u := by
      rw [FloatingPoint.flDot_def, FloatingPoint.flSum_one]; simp [x, y, δ]
    simp only [Fin.sum_univ_one, x, y, Matrix.cons_val_zero, mul_one, hfl]
    rw [show (1 : ℝ) - (1 + u) = -u by ring, abs_neg, abs_of_pos hu]
  refine ⟨hu, hnu, hδ, hη, herr, ?_, ?_⟩ <;>
    · rw [herr]
      have hzero : (((1 - 1 : ℕ) : ℝ) * u / (1 - ((1 - 1 : ℕ) : ℝ) * u)) = 0 := by simp
      have hzero2 : (((1 - 1 : ℕ) : ℝ) * u * (1 + u) / (1 - ((1 - 1 : ℕ) : ℝ) * u)) = 0 := by
        simp
      simp only [hzero, hzero2, zero_mul, hu]

/-- Counterexample at `n = 2` refuting the literal `(n - 1)` exponent in
(`minimum_overlap_7.tex`, line 1180) even for `n ≥ 2`: with `u = 2^{-53}`, `x = y = ![1, 1]`,
`δ = η = ![u, u]`, `|∑ x_i y_i - flDot x y δ η| = 4u + 2u^2`, strictly exceeding both literal
`(n - 1)` right-hand bounds `2u(1 + u)/(1 - u)`. -/
theorem not_literal_FLerr_two :
    let u : ℝ := (2 : ℝ) ^ (-53 : ℤ)
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1, 1]
    let δ : Fin 2 → ℝ := ![u, u]
    let η : Fin 2 → ℝ := ![u, u]
    0 < u ∧ (2 : ℝ) * u < 1 ∧ (∀ i, |δ i| ≤ u) ∧ (∀ i, |η i| ≤ u) ∧
      |∑ i : Fin 2, x i * y i - FloatingPoint.flDot x y δ η| = 4 * u + 2 * u ^ 2 ∧
      (((2 - 1 : ℕ) : ℝ) * u / (1 - ((2 - 1 : ℕ) : ℝ) * u)) *
          ∑ i : Fin 2, |FloatingPoint.flMul (x i) (y i) (δ i)| <
        |∑ i : Fin 2, x i * y i - FloatingPoint.flDot x y δ η| ∧
      (((2 - 1 : ℕ) : ℝ) * u * (1 + u) / (1 - ((2 - 1 : ℕ) : ℝ) * u)) *
          ∑ i : Fin 2, |x i * y i| <
        |∑ i : Fin 2, x i * y i - FloatingPoint.flDot x y δ η| := by
  intro u x y δ η
  have hu : 0 < u := by norm_num [u]
  have hnu : (2 : ℝ) * u < 1 := by norm_num [u]
  have hδ : ∀ i, |δ i| ≤ u := fun i ↦ by fin_cases i <;> simp [δ, abs_of_pos hu]
  have hη : ∀ i, |η i| ≤ u := fun i ↦ by fin_cases i <;> simp [η, abs_of_pos hu]
  have hfl : FloatingPoint.flDot x y δ η = 2 + 4 * u + 2 * u ^ 2 := by
    rw [FloatingPoint.flDot_def, FloatingPoint.flSum_succ_succ, FloatingPoint.flSum_one]
    simp [Fin.init, x, y, δ, η]; ring
  have herr : |∑ i : Fin 2, x i * y i - FloatingPoint.flDot x y δ η| = 4 * u + 2 * u ^ 2 := by
    rw [Fin.sum_univ_two, hfl]
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [show (1 : ℝ) + 1 - (2 + 4 * u + 2 * u ^ 2) = -(4 * u + 2 * u ^ 2) by ring,
      abs_neg, abs_of_pos (by positivity)]
  have hlit1 :
      (((2 - 1 : ℕ) : ℝ) * u / (1 - ((2 - 1 : ℕ) : ℝ) * u)) *
          ∑ i : Fin 2, |FloatingPoint.flMul (x i) (y i) (δ i)| = 2 * u * (1 + u) / (1 - u) := by
    rw [Fin.sum_univ_two]
    simp only [x, y, δ, FloatingPoint.flMul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul]
    rw [abs_of_pos (by positivity)]; norm_num [u]
  have hlit2 :
      (((2 - 1 : ℕ) : ℝ) * u * (1 + u) / (1 - ((2 - 1 : ℕ) : ℝ) * u)) *
          ∑ i : Fin 2, |x i * y i| = 2 * u * (1 + u) / (1 - u) := by
    rw [Fin.sum_univ_two]; simp [x, y]; ring
  have hgap : 2 * u * (1 + u) / (1 - u) < 4 * u + 2 * u ^ 2 := by norm_num [u]
  refine ⟨hu, hnu, hδ, hη, herr, ?_, ?_⟩
  · rw [herr, hlit1]; exact hgap
  · rw [herr, hlit2]; exact hgap

/-- IEEE-754 floating-point margin check for  (`minimum_overlap_7.tex`,
lines 1181–1183): for any `n ≤ 14000` (including `n = 2 * 7000 = 14000`), `u = 2^{-53}`, and
`∀ i, |z i| ≤ 0.0005`, the repaired Higham dot-product error bound for `∑ z_i^2` is at most
`10^{-14}`. -/
theorem findualcon_ieee754_error_le (n : ℕ) (hn : n ≤ 14000) (z : Fin n → ℝ)
    (hz : ∀ i : Fin n, |z i| ≤ (1 / 2000 : ℝ)) :
    let u : ℝ := (2 : ℝ) ^ (-53 : ℤ)
    ((n : ℝ) * u / (1 - (n : ℝ) * u)) * ∑ i : Fin n, |z i * z i| ≤ (10 : ℝ) ^ (-14 : ℤ) := by
  intro u
  have hnR : (n : ℝ) ≤ 14000 := by exact_mod_cast hn
  have hsum_le : ∑ i : Fin n, |z i * z i| ≤ (n : ℝ) * (1 / 2000 : ℝ) ^ 2 := by
    calc
      ∑ i : Fin n, |z i * z i|
          ≤ ∑ _i : Fin n, (1 / 2000 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, ← sq]
            exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
      _ = (n : ℝ) * (1 / 2000 : ℝ) ^ 2 := by simp
  have hu0 : 0 ≤ u := by norm_num [u]
  have hnu : 0 < 1 - (14000 : ℝ) * u := by norm_num [u]
  have hden : 1 - (14000 : ℝ) * u ≤ 1 - (n : ℝ) * u := by nlinarith
  have hnum_le : (n : ℝ) * u ≤ (14000 : ℝ) * u := by nlinarith
  have hfac :
      (n : ℝ) * u / (1 - (n : ℝ) * u) ≤ (14000 : ℝ) * u / (1 - (14000 : ℝ) * u) :=
    div_le_div₀ (mul_nonneg (by norm_num) hu0) hnum_le hnu hden
  have hbound :
      ((n : ℝ) * u / (1 - (n : ℝ) * u)) * ∑ i : Fin n, |z i * z i| ≤
        ((14000 : ℝ) * u / (1 - (14000 : ℝ) * u)) * ((14000 : ℝ) * (1 / 2000 : ℝ) ^ 2) := by
    have hs0 : 0 ≤ ∑ i : Fin n, |z i * z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hs1 : ∑ i : Fin n, |z i * z i| ≤ (14000 : ℝ) * (1 / 2000 : ℝ) ^ 2 :=
      hsum_le.trans (mul_le_mul_of_nonneg_right hnR (by positivity))
    exact mul_le_mul hfac hs1 hs0 (div_nonneg (by positivity) hnu.le)
  have hnum :
      ((14000 : ℝ) * u / (1 - (14000 : ℝ) * u)) * ((14000 : ℝ) * (1 / 2000 : ℝ) ^ 2) ≤
        (10 : ℝ) ^ (-14 : ℤ) := by norm_num [u]
  exact hbound.trans hnum

/-- Strict `< 10^{-13}` floating-point error margin for  (`n ≤ 14000`). -/
theorem findualcon_ieee754_error_lt (n : ℕ) (hn : n ≤ 14000) (z : Fin n → ℝ)
    (hz : ∀ i : Fin n, |z i| ≤ (1 / 2000 : ℝ)) :
    let u : ℝ := (2 : ℝ) ^ (-53 : ℤ)
    ((n : ℝ) * u / (1 - (n : ℝ) * u)) * ∑ i : Fin n, |z i * z i| < (10 : ℝ) ^ (-13 : ℤ) :=
  (findualcon_ieee754_error_le n hn z hz).trans_lt (by norm_num)

/-- Direct rounding-error margin `< 10^{-13}` for `flDot z z δ η` in
with `n ≤ 14000` (including `n = 2 * 7000 = 14000`), `u = 2^{-53}`, and `|z i| ≤ 0.0005`. -/
theorem findualcon_ieee754_abs_dot_sub_flDot_lt (n : ℕ) (hn : n ≤ 14000) (z δ η : Fin n → ℝ)
    (hz : ∀ i : Fin n, |z i| ≤ (1 / 2000 : ℝ))
    (hδ : ∀ i : Fin n, |δ i| ≤ (2 : ℝ) ^ (-53 : ℤ))
    (hη : ∀ i : Fin n, |η i| ≤ (2 : ℝ) ^ (-53 : ℤ)) :
    |∑ i : Fin n, z i * z i - FloatingPoint.flDot z z δ η| < (10 : ℝ) ^ (-13 : ℤ) := by
  have hnR : (n : ℝ) ≤ 14000 := by exact_mod_cast hn
  have hnu : (n : ℝ) * (2 : ℝ) ^ (-53 : ℤ) < 1 :=
    (mul_le_mul_of_nonneg_right hnR (by positivity)).trans_lt (by norm_num)
  exact (abs_dot_sub_flDot_higham z z δ η (by norm_num) hnu hδ hη).trans_lt
    (findualcon_ieee754_error_lt n hn z hz)

/-- Concrete `n = 14000` (`T = 7000`) specialization of  giving the `≤ 10^{-14}`
margin directly on `Fin 14000` (`10^{-14} < 10^{-13}`). -/
theorem findualcon_ieee754_abs_dot_sub_flDot_le_14000 (z δ η : Fin 14000 → ℝ)
    (hz : ∀ i : Fin 14000, |z i| ≤ (1 / 2000 : ℝ))
    (hδ : ∀ i : Fin 14000, |δ i| ≤ (2 : ℝ) ^ (-53 : ℤ))
    (hη : ∀ i : Fin 14000, |η i| ≤ (2 : ℝ) ^ (-53 : ℤ)) :
    |∑ i : Fin 14000, z i * z i - FloatingPoint.flDot z z δ η| ≤ (10 : ℝ) ^ (-14 : ℤ) :=
  (abs_dot_sub_flDot_higham z z δ η (by norm_num) (by norm_num) hδ hη).trans
    (findualcon_ieee754_error_le 14000 le_rfl z hz)

end HighamFloatingPoint

end Papers.arxiv_2201_05704
