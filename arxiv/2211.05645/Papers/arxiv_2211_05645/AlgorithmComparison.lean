module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming",
arXiv:2211.05645 (v2), https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05645.BipartiteDescent

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Comparing Cone-Candidate Heuristics and the Shor SDP Relaxation

This module formalizes Section 4.3 of Julia Lindberg and Jose Israel Rodriguez,
"Invariants of SDP exactness in quadratic programming" (`arXiv:2211.05645v2`), comparing
polyhedral-cone candidate solutions and multi-start candidate sets for binary quadratic programs
against the Shor semidefinite relaxation under standard Lean axioms:

1. **True BQP optimal value $p^*$ (`bqpOptimalValue`)**:
   - Attainment of the global minimum `bqpOptimalValue C c` over $\{-1, +1\}^n$
     (`exists_mem_realVariety_qcqpObj_eq_bqpOptimalValue`), feasible upper bound
     `bqpOptimalValue_le_qcqpObj`, and strict single-coordinate local optimality
     `qcqpObj_lt_flipCoord_of_mem_bqpCone` for cone candidates $(C, c) \in P_x$.
2. **Elliptope characterization and Shor SDP optimal value $p_{\mathrm{SDP}}$
   (`bqpShorOptimalValue`)**:
   - Explicit identification of `shorFeasible (bqpSystem n)` with the $(n+1)$-dimensional
     elliptope (`mem_shorFeasible_bqpSystem_iff`, `mem_shorFeasible_bqpSystem_iff_mem_elliptope`),
     entrywise bound `|X.toMatrix i j| ≤ 1`, compactness `isCompact_shorFeasible_bqpSystem`, and
     nonemptiness `nonempty_shorFeasible_bqpSystem`.
   - Weierstrass attainment `exists_mem_shorFeasible_eq_bqpShorOptimalValue`, lower bound
     `bqpShorOptimalValue_le_trace`, sandwich inequalities
     `bqpShorOptimalValue_le_bqpOptimalValue` and `bqpShorOptimalValue_le_qcqpObj`
     ($p_{\mathrm{SDP}} \le p^* \le p_x$), and exactness equalities on `spectrahedralShadow` and
     `sdpExactRegion` (`bqpShorOptimalValue_eq_of_mem_spectrahedralShadow`,
     `bqpShorOptimalValue_eq_bqpOptimalValue_of_mem_sdpExactRegion`,
     `exists_rankOne_shorOptimal_of_mem_sdpExactRegion`).
3. **Multi-start candidate bound $p_x^{(M)}$ (`bqpMultiStartValue`)**:
   - Minimum over a finite candidate set $V$, upper bound `bqpMultiStartValue_le_of_mem` when
     $x \in V$, and full chain $p_{\mathrm{SDP}} \le p^* \le p_x^{(M)} \le p_x$ when
     $V \subseteq \{-1, +1\}^n$ (`bqpOptimalValue_le_bqpMultiStartValue`,
     `bqpShorOptimalValue_le_bqpMultiStartValue_chain`).
4. **Normalized gap function $\mathcal{D}$ and BQP cone-candidate counterexamples**:
   - Both the printed expression `gapDppPrinted` and the `[0, 1/2]`-normalized function `gapDpp`,
     range `gapDpp_mem_Icc`, multi-start gap monotonicity `bqp_gapDpp_multiStart_le`, zero
     characterization `gapDpp_eq_zero_iff` and BQP optimality characterization
     `bqp_gapDpp_eq_zero_iff`, boundary characterizations `gapDpp_eq_half_iff` and
     `gapDpp_eq_half_iff_of_sameSign`, direct `bqpAlgOutput` comparison
     `bqpAlgOutput_shor_comparison`, and universal `n = 3` generic BQP Algorithm-1 output
     witnesses `bqpAlgOutput_k3ShiftC`, `gapDppPrinted_erratum_bqp`, and
     `gapDpp_oppositeSign_erratum_bqp`.

## Main declarations

- `Papers.«arxiv-2211.05645».bqpOptimalValue`,
  `Papers.«arxiv-2211.05645».exists_mem_realVariety_qcqpObj_eq_bqpOptimalValue`,
  `Papers.«arxiv-2211.05645».bqpOptimalValue_le_qcqpObj`,
  `Papers.«arxiv-2211.05645».qcqpObj_lt_flipCoord_of_mem_bqpCone`.
- `Papers.«arxiv-2211.05645».mem_shorFeasible_bqpSystem_iff`,
  `Papers.«arxiv-2211.05645».mem_shorFeasible_bqpSystem_iff_mem_elliptope`,
  `Papers.«arxiv-2211.05645».abs_toMatrix_apply_le_one_of_mem_shorFeasible_bqpSystem`,
  `Papers.«arxiv-2211.05645».isCompact_shorFeasible_bqpSystem`,
  `Papers.«arxiv-2211.05645».nonempty_shorFeasible_bqpSystem`.
- `Papers.«arxiv-2211.05645».bqpShorOptimalValue`,
  `Papers.«arxiv-2211.05645».exists_mem_shorFeasible_eq_bqpShorOptimalValue`,
  `Papers.«arxiv-2211.05645».bqpShorOptimalValue_le_trace`,
  `Papers.«arxiv-2211.05645».bqpShorOptimalValue_le_bqpOptimalValue`,
  `Papers.«arxiv-2211.05645».bqpShorOptimalValue_le_qcqpObj`,
  `Papers.«arxiv-2211.05645».bqpOptimalValue_mem_Icc`,
  `Papers.«arxiv-2211.05645».bqpShorOptimalValue_eq_of_mem_spectrahedralShadow`,
  `Papers.«arxiv-2211.05645».bqpShorOptimalValue_eq_bqpOptimalValue_of_mem_sdpExactRegion`,
  `Papers.«arxiv-2211.05645».exists_rankOne_shorOptimal_of_mem_sdpExactRegion`.
- `Papers.«arxiv-2211.05645».bqpMultiStartValue`,
  `Papers.«arxiv-2211.05645».bqpMultiStartValue_le_of_mem`,
  `Papers.«arxiv-2211.05645».bqpOptimalValue_le_bqpMultiStartValue`,
  `Papers.«arxiv-2211.05645».bqpShorOptimalValue_le_bqpMultiStartValue_chain`.
- `Papers.«arxiv-2211.05645».gapDppPrinted`, `Papers.«arxiv-2211.05645».gapDpp`,
  `Papers.«arxiv-2211.05645».gapDpp_mem_Icc`,
  `Papers.«arxiv-2211.05645».gapDpp_eq_zero_iff`,
  `Papers.«arxiv-2211.05645».bqp_gapDpp_eq_zero_iff`,
  `Papers.«arxiv-2211.05645».gapDpp_eq_half_iff`,
  `Papers.«arxiv-2211.05645».gapDpp_eq_half_iff_of_sameSign`,
  `Papers.«arxiv-2211.05645».bqp_gapDpp_eq_half_iff_of_sameSign`,
  `Papers.«arxiv-2211.05645».mem_bqpCone_shor_comparison`,
  `Papers.«arxiv-2211.05645».bqpAlgOutput_shor_comparison`,
  `Papers.«arxiv-2211.05645».bqp_gapDpp_multiStart_le`.
- `Papers.«arxiv-2211.05645».k3ShiftC`, `Papers.«arxiv-2211.05645».k3Pertc`,
  `Papers.«arxiv-2211.05645».k3ConeCandidate`,
  `Papers.«arxiv-2211.05645».isBqpGeneric_k3ShiftC`,
  `Papers.«arxiv-2211.05645».bqpAlgOutput_k3ShiftC`,
  `Papers.«arxiv-2211.05645».gapDppPrinted_erratum_bqp`,
  `Papers.«arxiv-2211.05645».gapDpp_oppositeSign_erratum_bqp`.

## Source correspondence

Compiled source: `arXiv:2211.05645v2` (`revision1-arxiv.tex`):
- Lower and upper bounds on BQP optimal value and Shor SDP relaxation (Section 4.3, lines
  937–944): `bqpOptimalValue`, `exists_mem_realVariety_qcqpObj_eq_bqpOptimalValue`,
  `bqpOptimalValue_le_qcqpObj`, `qcqpObj_lt_flipCoord_of_mem_bqpCone`,
  `mem_shorFeasible_bqpSystem_iff`, `isCompact_shorFeasible_bqpSystem`, `bqpShorOptimalValue`,
  `exists_mem_shorFeasible_eq_bqpShorOptimalValue`, `bqpShorOptimalValue_le_bqpOptimalValue`,
  `bqpShorOptimalValue_le_qcqpObj`, `bqpOptimalValue_mem_Icc`,
  `bqpShorOptimalValue_eq_of_mem_spectrahedralShadow`,
  `exists_rankOne_shorOptimal_of_mem_sdpExactRegion`, `mem_bqpCone_shor_comparison`,
  `bqpAlgOutput_shor_comparison`.
- Normalized gap function $\mathcal{D}$ and optimality/boundary properties (Section 4.3, lines
  945–954): `gapDppPrinted`, `gapDpp`, `gapDpp_mem_Icc`, `gapDpp_eq_zero_iff`,
  `bqp_gapDpp_eq_zero_iff`, `gapDpp_eq_half_iff`, `gapDpp_eq_half_iff_of_sameSign`,
  `bqp_gapDpp_eq_half_iff_of_sameSign`, `bqpOptimalValue_gap_bound`.
- Multi-start candidate minimum $p_x^{(M)}$ (Section 4.3, line 956): `bqpMultiStartValue`,
  `bqpMultiStartValue_le_of_mem`, `bqpOptimalValue_le_bqpMultiStartValue`,
  `bqpShorOptimalValue_le_bqpMultiStartValue_chain`, `bqp_gapDpp_multiStart_le`.

## Formalization notes

- In `arXiv:2211.05645v2`, Section 4.3 (lines 945–946 of `revision1-arxiv.tex`), the text declares
  $\mathcal{D} : \mathbb{R} \times \mathbb{R} \to [0, \frac{1}{2}]$ and states on line 951 that
  $\frac{1}{2}$ is the upper boundary value, while the displayed equation on line 946 writes
  $\mathcal{D}(p_x, p_{\mathrm{SDP}}) = \frac{p_x - p_{\mathrm{SDP}}}{\frac{1}{2}(|p_x| +
  |p_{\mathrm{SDP}}|)}$ instead of $\frac{p_x - p_{\mathrm{SDP}}}{2(|p_x| + |p_{\mathrm{SDP}}|)}$
  (and leaves $(p_x, p_{\mathrm{SDP}}) \ne (0, 0)$ implicit). The printed factor of $\frac{1}{2}$
  in the denominator multiplies the ratio by $4$, giving range $[0, 2]$ for
  $p_{\mathrm{SDP}} \le p_x$: `gapDppPrinted_erratum_bqp` constructs a generic `n = 3` BQP
  objective and cone candidate with `gapDppPrinted = 2 ∉ [0, 1/2]`, while `gapDpp` formalizes the
  `[0, 1/2]`-normalized denominator `2 * (|px| + |pSdp|)`.
- In `arXiv:2211.05645v2`, Section 4.3 (line 951 of `revision1-arxiv.tex`), the text states that
  $\mathcal{D}(p_x, p_{\mathrm{SDP}}) = \frac{1}{2}$ if and only if $p_x = 0$ or
  $p_{\mathrm{SDP}} = 0$. Under `gapDpp` (for $(p_x, p_{\mathrm{SDP}}) \ne (0, 0)$), equality with
  $\frac{1}{2}$ holds if and only if $p_{\mathrm{SDP}} \le 0 \le p_x$ (`gapDpp_eq_half_iff`),
  which is equivalent to $p_x = 0 \vee p_{\mathrm{SDP}} = 0$ when $p_x$ and $p_{\mathrm{SDP}}$
  share a weak sign $0 \le p_x \cdot p_{\mathrm{SDP}}$ (`gapDpp_eq_half_iff_of_sameSign`). When
  $p_{\mathrm{SDP}} < 0 < p_x$, $|p_x| + |p_{\mathrm{SDP}}| = p_x - p_{\mathrm{SDP}}$ gives
  $\mathcal{D}(p_x, p_{\mathrm{SDP}}) = \frac{1}{2}$ with both arguments nonzero, witnessed on a
  generic `n = 3` BQP cone candidate by `gapDpp_oppositeSign_erratum_bqp`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_05645

/-! ### True BQP optimal value $p^*$ -/

section BqpOptimalValue

/-- The all-ones vector belongs to `realVariety (bqpSystem n)` for every `n : ℕ`. -/
theorem allOnes_mem_realVariety_bqpSystem (n : ℕ) :
    (fun _ : Fin n ↦ (1 : ℝ)) ∈ realVariety (bqpSystem n) :=
  mem_realVariety_bqpSystem_iff.mpr fun _ ↦ Or.inl rfl

/-- The BQP feasible set `realVariety (bqpSystem n)` is nonempty for every `n : ℕ`. -/
theorem nonempty_realVariety_bqpSystem (n : ℕ) :
    (realVariety (bqpSystem n)).Nonempty :=
  ⟨fun _ ↦ 1, allOnes_mem_realVariety_bqpSystem n⟩

/-- The true global minimum value
$p^* = \inf \{ x^\top C x + 2 c^\top x : x \in \{-1, +1\}^n \}$ of the binary quadratic program
over `realVariety (bqpSystem n)`. -/
noncomputable def bqpOptimalValue {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) : ℝ :=
  sInf (qcqpObj C c '' realVariety (bqpSystem n))

/-- Definitional formula for `bqpOptimalValue`. -/
lemma bqpOptimalValue_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    bqpOptimalValue C c = sInf (qcqpObj C c '' realVariety (bqpSystem n)) := (rfl)

private lemma isCompact_image_qcqpObj_bqpSystem {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) :
    IsCompact (qcqpObj C c '' realVariety (bqpSystem n)) :=
  ((finite_realVariety_bqpSystem n).image (qcqpObj C c)).isCompact

/-- The global minimum `bqpOptimalValue C c` is attained at some binary vector
$x^* \in \{-1, +1\}^n$. -/
theorem exists_mem_realVariety_qcqpObj_eq_bqpOptimalValue {n : ℕ}
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    ∃ x ∈ realVariety (bqpSystem n), qcqpObj C c x = bqpOptimalValue C c := by
  rw [bqpOptimalValue_def]
  exact (isCompact_image_qcqpObj_bqpSystem C c).sInf_mem
    ((nonempty_realVariety_bqpSystem n).image (qcqpObj C c))

/-- Every binary vector $x \in \{-1, +1\}^n$ yields an upper bound on `bqpOptimalValue C c`. -/
theorem bqpOptimalValue_le_qcqpObj {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n)) :
    bqpOptimalValue C c ≤ qcqpObj C c x := by
  rw [bqpOptimalValue_def]
  exact csInf_le (isCompact_image_qcqpObj_bqpSystem C c).bddBelow
    (Set.mem_image_of_mem (qcqpObj C c) hx)

/-- A real number `b` is a lower bound for `bqpOptimalValue C c` if and only if `b ≤ qcqpObj C c x`
for all $x \in \{-1, +1\}^n$. -/
theorem le_bqpOptimalValue_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {b : ℝ} :
    b ≤ bqpOptimalValue C c ↔ ∀ x ∈ realVariety (bqpSystem n), b ≤ qcqpObj C c x := by
  refine ⟨fun hb x hx ↦ hb.trans (bqpOptimalValue_le_qcqpObj C c hx), fun h ↦ ?_⟩
  obtain ⟨x, hx, hxeq⟩ := exists_mem_realVariety_qcqpObj_eq_bqpOptimalValue C c
  exact hxeq ▸ h x hx

/-- Every cone candidate $x \in \{-1, +1\}^n$ with $(C, c) \in P_x$ is a strict single-coordinate
local minimizer on $\{-1, +1\}^n$ and upper-bounds `bqpOptimalValue C c`. -/
theorem qcqpObj_lt_flipCoord_of_mem_bqpCone {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n))
    (hcone : (C, c) ∈ bqpCone n x) (k : Fin n) :
    bqpOptimalValue C c ≤ qcqpObj C c x ∧ qcqpObj C c x < qcqpObj C c (flipCoord x k) := by
  refine ⟨bqpOptimalValue_le_qcqpObj C c hx, ?_⟩
  have hk : 0 < bqpLinearForm C c x k := mem_bqpCone_iff.mp hcone k
  have hsub := qcqpObj_flipCoord_sub C c hx k
  linarith

end BqpOptimalValue

/-! ### Elliptope characterization and Shor SDP optimal value $p_{\mathrm{SDP}}$ -/

section BqpShorOptimalValue

/-- Pairing `shorA0Matrix n` with `X` extracts the `(0, 0)` entry `X.toMatrix 0 0`. -/
theorem shorA0Matrix_trace_mul {n : ℕ} (X : Matrix.SymmFrobenius (Fin (n + 1))) :
    ((shorA0Matrix n).toMatrix * X.toMatrix).trace = X.toMatrix 0 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, shorA0Matrix_def,
    Fin.sum_univ_succ, shorBlockMatrix_toMatrix_zero_zero, shorBlockMatrix_toMatrix_zero_succ,
    shorBlockMatrix_toMatrix_succ_zero, shorBlockMatrix_toMatrix_succ_succ, Pi.zero_apply,
    map_zero, Matrix.zero_apply, one_mul, zero_mul, Finset.sum_const_zero, add_zero]

/-- Pairing the $i$-th BQP constraint matrix `shorConstraintMatrix (bqpSystem n i)` with `X`
computes `X.toMatrix i.succ i.succ - X.toMatrix 0 0`. -/
theorem shorConstraintMatrix_bqpSystem_trace_mul {n : ℕ} (i : Fin n)
    (X : Matrix.SymmFrobenius (Fin (n + 1))) :
    ((shorConstraintMatrix (bqpSystem n i)).toMatrix * X.toMatrix).trace =
      X.toMatrix i.succ i.succ - X.toMatrix 0 0 := by
  rw [shorConstraintMatrix_def, quadMatrix_bqpSystem, quadLinear_bqpSystem, quadConst_bqpSystem]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    shorBlockMatrix_toMatrix_zero_zero, shorBlockMatrix_toMatrix_zero_succ,
    shorBlockMatrix_toMatrix_succ_zero, shorBlockMatrix_toMatrix_succ_succ, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply]
  have hsum :
      (∑ j : Fin n, ∑ l : Fin n,
        (if i = j ∧ i = l then (1 : ℝ) else 0) * X.toMatrix l.succ j.succ) =
      X.toMatrix i.succ i.succ := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro j _ hji
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum]
  ring

/-- Explicit characterization of the BQP Shor feasible region as the $(n+1)$-dimensional
elliptope: positive semidefinite symmetric matrices with unit diagonal. -/
theorem mem_shorFeasible_bqpSystem_iff {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin (n + 1))} :
    X ∈ shorFeasible (bqpSystem n) ↔
      X.toMatrix.PosSemidef ∧ ∀ k : Fin (n + 1), X.toMatrix k k = 1 := by
  rw [mem_shorFeasible_iff, shorA0Matrix_trace_mul]
  simp_rw [shorConstraintMatrix_bqpSystem_trace_mul]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hcon, h0⟩ ↦ ?_, fun hdiag ↦ ?_⟩
  · exact Fin.forall_fin_succ.mpr ⟨h0, fun i ↦ by linarith [hcon i]⟩
  · exact ⟨fun i ↦ by rw [hdiag i.succ, hdiag 0, sub_self], hdiag 0⟩

/-- The $m$-dimensional elliptope: symmetric positive semidefinite $m \times m$ real matrices
with unit diagonal. -/
def elliptope (m : ℕ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  { A | A.PosSemidef ∧ ∀ k : Fin m, A k k = 1 }

/-- Membership characterization for `elliptope`. -/
lemma mem_elliptope_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} :
    A ∈ elliptope m ↔ A.PosSemidef ∧ ∀ k : Fin m, A k k = 1 := Iff.rfl

/-- Every matrix `A ∈ elliptope m` has entries bounded in absolute value by `1`. -/
lemma abs_apply_le_one_of_mem_elliptope {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A ∈ elliptope m) (i j : Fin m) : |A i j| ≤ 1 := by
  rcases hA with ⟨hpsd, hdiag⟩
  by_cases hij : i = j
  · subst hij; rw [hdiag i, abs_one]
  · have hsymm : A j i = A i j := by simpa using (hpsd.isHermitian.apply j i).symm
    have hdot_single : ∀ (k : Fin m) (r : ℝ) (w : Fin m → ℝ),
        Pi.single k r ⬝ᵥ w = r * w k := fun k r w ↦ by
      rw [dotProduct, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hmulVec_single : ∀ (k : Fin m) (r : ℝ) (a : Fin m),
        (A *ᵥ Pi.single k r) a = A a k * r := fun k r a ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hquad : ∀ t : ℝ, 0 ≤ 1 + 2 * t * A i j + t ^ 2 := fun t ↦ by
      let v : Fin m → ℝ := Pi.single i 1 + Pi.single j t
      have hnn : 0 ≤ star v ⬝ᵥ (A *ᵥ v) := hpsd.dotProduct_mulVec_nonneg v
      have hcalc : star v ⬝ᵥ (A *ᵥ v) = 1 + 2 * t * A i j + t ^ 2 := by
        rw [star_trivial]
        dsimp only [v]
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hdot_single, hdot_single, hdot_single, hdot_single,
          hmulVec_single, hmulVec_single, hmulVec_single, hmulVec_single,
          hdiag i, hdiag j, hsymm]
        ring
      linarith
    have h1 := hquad 1
    have hm1 := hquad (-1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `elliptope m` is closed in `Matrix (Fin m) (Fin m) ℝ`. -/
lemma isClosed_elliptope (m : ℕ) : IsClosed (elliptope m) := by
  have hdiag : IsClosed { A : Matrix (Fin m) (Fin m) ℝ | ∀ k : Fin m, A k k = 1 } := by
    have heq : { A : Matrix (Fin m) (Fin m) ℝ | ∀ k : Fin m, A k k = 1 } =
        ⋂ k : Fin m, (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A k k) ⁻¹' {1} := by
      ext A; simp
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_singleton.preimage ?_
    exact (continuous_apply k).comp (continuous_apply k)
  have hsymm : IsClosed { A : Matrix (Fin m) (Fin m) ℝ | A.IsHermitian } := by
    have heq : { A : Matrix (Fin m) (Fin m) ℝ | A.IsHermitian } =
        ⋂ i : Fin m, ⋂ j : Fin m,
          (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A j i - A i j) ⁻¹' {0} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        sub_eq_zero]
      constructor
      · intro h i j; simpa using (h.apply j i).symm
      · intro h; ext i j; simpa using (h j i).symm
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_singleton.preimage ?_
    refine Continuous.sub ?_ ?_
    · exact (continuous_apply i).comp (continuous_apply j)
    · exact (continuous_apply j).comp (continuous_apply i)
  have hsum_cont : ∀ (s : Finset (Fin m)) (g : Fin m → Matrix (Fin m) (Fin m) ℝ → ℝ),
      (∀ i ∈ s, Continuous (g i)) → Continuous (fun A ↦ ∑ i ∈ s, g i A) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hnn : IsClosed
      { A : Matrix (Fin m) (Fin m) ℝ | ∀ v : Fin m → ℝ, 0 ≤ star v ⬝ᵥ (A *ᵥ v) } := by
    have heq : { A : Matrix (Fin m) (Fin m) ℝ | ∀ v : Fin m → ℝ, 0 ≤ star v ⬝ᵥ (A *ᵥ v) } =
        ⋂ v : Fin m → ℝ,
          (fun A : Matrix (Fin m) (Fin m) ℝ ↦ star v ⬝ᵥ (A *ᵥ v)) ⁻¹' Set.Ici 0 := by
      ext A; simp
    rw [heq]
    refine isClosed_iInter fun v ↦ isClosed_Ici.preimage ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    refine hsum_cont Finset.univ _ fun i _ ↦ continuous_const.mul ?_
    refine hsum_cont Finset.univ _ fun j _ ↦ ?_
    refine Continuous.mul ?_ continuous_const
    exact (continuous_apply j).comp (continuous_apply i)
  have hpsd : { A : Matrix (Fin m) (Fin m) ℝ | A.PosSemidef } =
      { A | A.IsHermitian } ∩ { A | ∀ v : Fin m → ℝ, 0 ≤ star v ⬝ᵥ (A *ᵥ v) } := by
    ext A
    exact ⟨fun h ↦ ⟨h.isHermitian, h.dotProduct_mulVec_nonneg⟩,
      fun ⟨h1, h2⟩ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h1 h2⟩
  have hell : elliptope m =
      ({ A : Matrix (Fin m) (Fin m) ℝ | A.PosSemidef } ∩
        { A : Matrix (Fin m) (Fin m) ℝ | ∀ k : Fin m, A k k = 1 }) := rfl
  rw [hell, hpsd]
  exact (hsymm.inter hnn).inter hdiag

/-- `X` belongs to `shorFeasible (bqpSystem n)` if and only if `X.toMatrix` belongs to
`elliptope (n + 1)`. -/
theorem mem_shorFeasible_bqpSystem_iff_mem_elliptope {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin (n + 1))} :
    X ∈ shorFeasible (bqpSystem n) ↔ X.toMatrix ∈ elliptope (n + 1) := by
  rw [mem_shorFeasible_bqpSystem_iff, mem_elliptope_iff]

/-- Every matrix `X ∈ shorFeasible (bqpSystem n)` satisfies the entrywise bound
`|X.toMatrix i j| ≤ 1`. -/
theorem abs_toMatrix_apply_le_one_of_mem_shorFeasible_bqpSystem {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin (n + 1))} (hX : X ∈ shorFeasible (bqpSystem n))
    (i j : Fin (n + 1)) :
    |X.toMatrix i j| ≤ 1 :=
  abs_apply_le_one_of_mem_elliptope (mem_shorFeasible_bqpSystem_iff_mem_elliptope.mp hX) i j

/-- `shorFeasible (bqpSystem n)` is closed in `Matrix.SymmFrobenius (Fin (n + 1))`. -/
theorem isClosed_shorFeasible_bqpSystem (n : ℕ) :
    IsClosed (shorFeasible (bqpSystem n)) := by
  have hpre :
      shorFeasible (bqpSystem n) =
        Matrix.SymmFrobenius.toMatrix ⁻¹' elliptope (n + 1) := by
    ext X
    exact mem_shorFeasible_bqpSystem_iff_mem_elliptope
  rw [hpre]
  exact (isClosed_elliptope (n + 1)).preimage Matrix.SymmFrobenius.continuous_toMatrix

/-- `shorFeasible (bqpSystem n)` is bounded in `Matrix.SymmFrobenius (Fin (n + 1))`. -/
theorem isBounded_shorFeasible_bqpSystem (n : ℕ) :
    Bornology.IsBounded (shorFeasible (bqpSystem n)) := by
  refine (Metric.isBounded_closedBall (x := (0 : Matrix.SymmFrobenius (Fin (n + 1))))
    (r := ((n + 1 : ℕ) : ℝ))).subset ?_
  intro X hX
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖X‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
    have hentry : ∀ i j : Fin (n + 1), X.toMatrix i j ^ 2 ≤ 1 := fun i j ↦ by
      rw [← sq_abs]
      nlinarith [abs_toMatrix_apply_le_one_of_mem_shorFeasible_bqpSystem hX i j,
        abs_nonneg (X.toMatrix i j)]
    calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), X.toMatrix i j ^ 2
      _ ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = ((n + 1 : ℕ) : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Nat.cast_add, Nat.cast_one]
          ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- The BQP Shor feasible region `shorFeasible (bqpSystem n)` is compact in
`Matrix.SymmFrobenius (Fin (n + 1))`. -/
theorem isCompact_shorFeasible_bqpSystem (n : ℕ) :
    IsCompact (shorFeasible (bqpSystem n)) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_shorFeasible_bqpSystem n)
    (isBounded_shorFeasible_bqpSystem n)

/-- The BQP Shor feasible region `shorFeasible (bqpSystem n)` is nonempty for every `n : ℕ`. -/
theorem nonempty_shorFeasible_bqpSystem (n : ℕ) :
    (shorFeasible (bqpSystem n)).Nonempty :=
  ⟨shorLiftMatrix (fun _ : Fin n ↦ (1 : ℝ)),
    shorLiftMatrix_mem_shorFeasible (totalDegree_bqpSystem_le n)
      (allOnes_mem_realVariety_bqpSystem n)⟩

/-- The optimal value $p_{\mathrm{SDP}} = \inf_{X \in \mathrm{shorFeasible}(F_{\mathrm{BQP}})}
\langle \mathcal{C}, X \rangle$ of the Shor semidefinite relaxation of the binary quadratic
program. -/
noncomputable def bqpShorOptimalValue {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) : ℝ :=
  sInf ((fun X : Matrix.SymmFrobenius (Fin (n + 1)) ↦
    ((shorObjMatrix C c).toMatrix * X.toMatrix).trace) '' shorFeasible (bqpSystem n))

/-- Definitional formula for `bqpShorOptimalValue`. -/
lemma bqpShorOptimalValue_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    bqpShorOptimalValue C c =
      sInf ((fun X : Matrix.SymmFrobenius (Fin (n + 1)) ↦
        ((shorObjMatrix C c).toMatrix * X.toMatrix).trace) '' shorFeasible (bqpSystem n)) := (rfl)

private lemma continuous_shorObjTrace {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) :
    Continuous (fun X : Matrix.SymmFrobenius (Fin (n + 1)) ↦
      ((shorObjMatrix C c).toMatrix * X.toMatrix).trace) := by
  have heq :
      (fun X : Matrix.SymmFrobenius (Fin (n + 1)) ↦
        ((shorObjMatrix C c).toMatrix * X.toMatrix).trace) =
      fun X ↦ inner ℝ (shorObjMatrix C c) X := by
    ext X
    exact (Matrix.SymmFrobenius.inner_eq_trace_mul (shorObjMatrix C c) X).symm
  rw [heq]
  exact continuous_const.inner continuous_id

private lemma isCompact_image_shorObjTrace_bqpSystem {n : ℕ}
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    IsCompact ((fun X : Matrix.SymmFrobenius (Fin (n + 1)) ↦
      ((shorObjMatrix C c).toMatrix * X.toMatrix).trace) '' shorFeasible (bqpSystem n)) :=
  (isCompact_shorFeasible_bqpSystem n).image (continuous_shorObjTrace C c)

/-- By Weierstrass's extreme value theorem on the compact nonempty elliptope
`shorFeasible (bqpSystem n)`, `bqpShorOptimalValue C c` is attained by some optimal matrix
`X* ∈ shorFeasible (bqpSystem n)`. -/
theorem exists_mem_shorFeasible_eq_bqpShorOptimalValue {n : ℕ}
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    ∃ X ∈ shorFeasible (bqpSystem n),
      ((shorObjMatrix C c).toMatrix * X.toMatrix).trace = bqpShorOptimalValue C c := by
  rw [bqpShorOptimalValue_def]
  exact (isCompact_image_shorObjTrace_bqpSystem C c).sInf_mem
    ((nonempty_shorFeasible_bqpSystem n).image _)

/-- Every Shor-feasible matrix `X ∈ shorFeasible (bqpSystem n)` has objective value at least
`bqpShorOptimalValue C c`. -/
theorem bqpShorOptimalValue_le_trace {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) {X : Matrix.SymmFrobenius (Fin (n + 1))}
    (hX : X ∈ shorFeasible (bqpSystem n)) :
    bqpShorOptimalValue C c ≤ ((shorObjMatrix C c).toMatrix * X.toMatrix).trace := by
  rw [bqpShorOptimalValue_def]
  exact csInf_le (isCompact_image_shorObjTrace_bqpSystem C c).bddBelow
    (Set.mem_image_of_mem _ hX)

/-- A real number `b` is a lower bound for `bqpShorOptimalValue C c` if and only if
`b ≤ ((shorObjMatrix C c).toMatrix * X.toMatrix).trace` for every `X ∈ shorFeasible (bqpSystem n)`.
-/
theorem le_bqpShorOptimalValue_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {b : ℝ} :
    b ≤ bqpShorOptimalValue C c ↔
      ∀ X ∈ shorFeasible (bqpSystem n),
        b ≤ ((shorObjMatrix C c).toMatrix * X.toMatrix).trace := by
  refine ⟨fun hb X hX ↦ hb.trans (bqpShorOptimalValue_le_trace C c hX), fun h ↦ ?_⟩
  obtain ⟨X, hX, hXeq⟩ := exists_mem_shorFeasible_eq_bqpShorOptimalValue C c
  exact hXeq ▸ h X hX

/-- For every binary vector $x \in \{-1, +1\}^n$, the Shor SDP optimal value lower-bounds
`qcqpObj C c x`. -/
theorem bqpShorOptimalValue_le_qcqpObj {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n)) :
    bqpShorOptimalValue C c ≤ qcqpObj C c x := by
  rw [← shorObjMatrix_trace_lift C c x]
  exact bqpShorOptimalValue_le_trace C c
    (shorLiftMatrix_mem_shorFeasible (totalDegree_bqpSystem_le n) hx)

/-- The Shor SDP optimal value $p_{\mathrm{SDP}}$ lower-bounds the true BQP optimal value $p^*$. -/
theorem bqpShorOptimalValue_le_bqpOptimalValue {n : ℕ}
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    bqpShorOptimalValue C c ≤ bqpOptimalValue C c :=
  le_bqpOptimalValue_iff.mpr fun _ hx ↦ bqpShorOptimalValue_le_qcqpObj C c hx

/-- For every $x \in \{-1, +1\}^n$, the true BQP optimal value $p^*$ lies in the closed interval
$[p_{\mathrm{SDP}}, p_x]$. -/
theorem bqpOptimalValue_mem_Icc {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n)) :
    bqpOptimalValue C c ∈ Set.Icc (bqpShorOptimalValue C c) (qcqpObj C c x) :=
  ⟨bqpShorOptimalValue_le_bqpOptimalValue C c, bqpOptimalValue_le_qcqpObj C c hx⟩

/-- If `(C, c) ∈ spectrahedralShadow (bqpSystem n) xStar`, then both `bqpShorOptimalValue C c`
and `bqpOptimalValue C c` coincide with `qcqpObj C c xStar`. -/
theorem bqpShorOptimalValue_eq_of_mem_spectrahedralShadow {n : ℕ}
    {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ} {xStar : Fin n → ℝ}
    (hp : (C, c) ∈ spectrahedralShadow (bqpSystem n) xStar) :
    bqpShorOptimalValue C c = qcqpObj C c xStar ∧
      bqpOptimalValue C c = qcqpObj C c xStar := by
  have hxStar : xStar ∈ realVariety (bqpSystem n) := (mem_spectrahedralShadow_iff.mp hp).1
  have hge : qcqpObj C c xStar ≤ bqpShorOptimalValue C c :=
    le_bqpShorOptimalValue_iff.mpr fun _ hX ↦
      mem_spectrahedralShadow_shor_lower_bound (totalDegree_bqpSystem_le n) hp hX
  have h1 : bqpShorOptimalValue C c ≤ bqpOptimalValue C c :=
    bqpShorOptimalValue_le_bqpOptimalValue C c
  have h2 : bqpOptimalValue C c ≤ qcqpObj C c xStar :=
    bqpOptimalValue_le_qcqpObj C c hxStar
  exact ⟨by linarith, by linarith⟩

/-- If `(C, c) ∈ sdpExactRegion (bqpSystem n)`, then the Shor relaxation is objective-exact
($p_{\mathrm{SDP}} = p^*$). -/
theorem bqpShorOptimalValue_eq_bqpOptimalValue_of_mem_sdpExactRegion {n : ℕ}
    {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    (hp : (C, c) ∈ sdpExactRegion (bqpSystem n)) :
    bqpShorOptimalValue C c = bqpOptimalValue C c := by
  rw [sdpExactRegion_eq_iUnion_spectrahedralShadow] at hp
  simp only [Set.mem_iUnion, exists_prop] at hp
  obtain ⟨xStar, _, hxS⟩ := hp
  obtain ⟨h1, h2⟩ := bqpShorOptimalValue_eq_of_mem_spectrahedralShadow hxS
  exact h1.trans h2.symm

/-- If `(C, c) ∈ sdpExactRegion (bqpSystem n)`, there exists $x^* \in \{-1, +1\}^n$ whose rank-one
lift `shorLiftMatrix x*` is an optimal rank-one solution of the Shor SDP relaxation attaining
$p_{\mathrm{SDP}} = p^*$. -/
theorem exists_rankOne_shorOptimal_of_mem_sdpExactRegion {n : ℕ}
    {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    (hp : (C, c) ∈ sdpExactRegion (bqpSystem n)) :
    ∃ xStar ∈ realVariety (bqpSystem n),
      shorLiftMatrix xStar ∈ shorFeasible (bqpSystem n) ∧
        (shorLiftMatrix xStar).toMatrix.rank = 1 ∧
        ((shorObjMatrix C c).toMatrix * (shorLiftMatrix xStar).toMatrix).trace =
          bqpShorOptimalValue C c ∧
        qcqpObj C c xStar = bqpOptimalValue C c := by
  rw [sdpExactRegion_eq_iUnion_spectrahedralShadow] at hp
  simp only [Set.mem_iUnion, exists_prop] at hp
  obtain ⟨xStar, hxStar, hxS⟩ := hp
  obtain ⟨hShor, hOpt⟩ := bqpShorOptimalValue_eq_of_mem_spectrahedralShadow hxS
  exact ⟨xStar, hxStar,
    shorLiftMatrix_mem_shorFeasible (totalDegree_bqpSystem_le n) hxStar,
    rank_shorLiftMatrix_eq_one xStar,
    (shorObjMatrix_trace_lift C c xStar).trans hShor.symm,
    hOpt.symm⟩

end BqpShorOptimalValue

/-! ### Multi-start candidate minimum $p_x^{(M)}$ -/

section BqpMultiStart

/-- The multi-start candidate value $p_x^{(M)} = \min \{ x^\top C x + 2 c^\top x : x \in V \}$
over a nonempty finite set `V` of candidate vectors. -/
noncomputable def bqpMultiStartValue {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (V : Finset (Fin n → ℝ)) (hV : V.Nonempty) : ℝ :=
  (V.image (qcqpObj C c)).min' (hV.image _)

/-- Definitional formula for `bqpMultiStartValue`. -/
lemma bqpMultiStartValue_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (V : Finset (Fin n → ℝ)) (hV : V.Nonempty) :
    bqpMultiStartValue C c V hV = (V.image (qcqpObj C c)).min' (hV.image _) := (rfl)

/-- `bqpMultiStartValue C c V hV` is attained by some vector `v ∈ V`. -/
theorem exists_mem_qcqpObj_eq_bqpMultiStartValue {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) (V : Finset (Fin n → ℝ)) (hV : V.Nonempty) :
    ∃ v ∈ V, qcqpObj C c v = bqpMultiStartValue C c V hV := by
  rw [bqpMultiStartValue_def]
  exact Finset.mem_image.mp (Finset.min'_mem (V.image (qcqpObj C c)) (hV.image _))

/-- Whenever $x \in V$, the multi-start value satisfies $p_x^{(M)} \le p_x$. -/
theorem bqpMultiStartValue_le_of_mem {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) {V : Finset (Fin n → ℝ)} (hV : V.Nonempty) {x : Fin n → ℝ}
    (hx : x ∈ V) :
    bqpMultiStartValue C c V hV ≤ qcqpObj C c x := by
  rw [bqpMultiStartValue_def]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)

/-- Enlarging the candidate set `V₁ ⊆ V₂` weakly decreases `bqpMultiStartValue`. -/
theorem bqpMultiStartValue_anti {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    {V₁ V₂ : Finset (Fin n → ℝ)} (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty) (hsub : V₁ ⊆ V₂) :
    bqpMultiStartValue C c V₂ hV₂ ≤ bqpMultiStartValue C c V₁ hV₁ := by
  obtain ⟨v, hv, hveq⟩ := exists_mem_qcqpObj_eq_bqpMultiStartValue C c V₁ hV₁
  exact hveq ▸ bqpMultiStartValue_le_of_mem C c hV₂ (hsub hv)

/-- If every vector in `V` belongs to `realVariety (bqpSystem n)`, then
$p_{\mathrm{SDP}} \le p^* \le p_x^{(M)}$. -/
theorem bqpOptimalValue_le_bqpMultiStartValue {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    (c : Fin n → ℝ) {V : Finset (Fin n → ℝ)} (hV : V.Nonempty)
    (hVsub : ∀ v ∈ V, v ∈ realVariety (bqpSystem n)) :
    bqpShorOptimalValue C c ≤ bqpOptimalValue C c ∧
      bqpOptimalValue C c ≤ bqpMultiStartValue C c V hV := by
  refine ⟨bqpShorOptimalValue_le_bqpOptimalValue C c, ?_⟩
  obtain ⟨v, hv, hveq⟩ := exists_mem_qcqpObj_eq_bqpMultiStartValue C c V hV
  exact hveq ▸ bqpOptimalValue_le_qcqpObj C c (hVsub v hv)

/-- Complete four-level sandwich inequality $p_{\mathrm{SDP}} \le p^* \le p_x^{(M)} \le p_x$
whenever $x \in V$ and $V \subseteq \{-1, +1\}^n$. -/
theorem bqpShorOptimalValue_le_bqpMultiStartValue_chain {n : ℕ}
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) {V : Finset (Fin n → ℝ)}
    (hV : V.Nonempty) (hVsub : ∀ v ∈ V, v ∈ realVariety (bqpSystem n))
    {x : Fin n → ℝ} (hx : x ∈ V) :
    bqpShorOptimalValue C c ≤ bqpOptimalValue C c ∧
      bqpOptimalValue C c ≤ bqpMultiStartValue C c V hV ∧
      bqpMultiStartValue C c V hV ≤ qcqpObj C c x := by
  obtain ⟨h1, h2⟩ := bqpOptimalValue_le_bqpMultiStartValue C c hV hVsub
  exact ⟨h1, h2, bqpMultiStartValue_le_of_mem C c hV hx⟩

end BqpMultiStart

/-! ### Normalized gap function $\mathcal{D}$ and optimality characterizations -/

section GapFunction

/-- Unnormalized ratio $(p_x - p_{\mathrm{SDP}}) / (\frac{1}{2}(|p_x| + |p_{\mathrm{SDP}}|))$,
which equals `4 * gapDpp px pSdp`. -/
noncomputable def gapDppPrinted (px pSdp : ℝ) : ℝ :=
  (px - pSdp) / ((1 / 2 : ℝ) * (|px| + |pSdp|))

/-- Definitional formula for `gapDppPrinted`. -/
lemma gapDppPrinted_def (px pSdp : ℝ) :
    gapDppPrinted px pSdp = (px - pSdp) / ((1 / 2 : ℝ) * (|px| + |pSdp|)) := (rfl)

/-- The `[0, 1/2]`-normalized gap function
$\mathcal{D}(p_x, p_{\mathrm{SDP}}) = (p_x - p_{\mathrm{SDP}}) / (2 (|p_x| + |p_{\mathrm{SDP}}|))$.
-/
noncomputable def gapDpp (px pSdp : ℝ) : ℝ :=
  (px - pSdp) / (2 * (|px| + |pSdp|))

/-- Definitional formula for `gapDpp`. -/
lemma gapDpp_def (px pSdp : ℝ) :
    gapDpp px pSdp = (px - pSdp) / (2 * (|px| + |pSdp|)) := (rfl)

/-- `gapDpp px pSdp` equals one quarter of `gapDppPrinted px pSdp`. -/
theorem gapDpp_eq_quarter_mul_gapDppPrinted (px pSdp : ℝ) :
    gapDpp px pSdp = (1 / 4 : ℝ) * gapDppPrinted px pSdp := by
  rw [gapDpp_def, gapDppPrinted_def,
    show (2 : ℝ) * (|px| + |pSdp|) = 4 * ((1 / 2 : ℝ) * (|px| + |pSdp|)) by ring,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Strict positivity of the normalizing denominator `2 * (|px| + |pSdp|)` whenever at least one
argument is nonzero. -/
theorem two_mul_abs_add_abs_pos {px pSdp : ℝ} (hne : px ≠ 0 ∨ pSdp ≠ 0) :
    0 < 2 * (|px| + |pSdp|) := by
  rcases hne with hpx | hpSdp
  · have h1 : 0 < |px| := abs_pos.mpr hpx
    have h2 : 0 ≤ |pSdp| := abs_nonneg pSdp
    linarith
  · have h1 : 0 ≤ |px| := abs_nonneg px
    have h2 : 0 < |pSdp| := abs_pos.mpr hpSdp
    linarith

/-- Whenever `pSdp ≤ px`, the normalized gap `gapDpp px pSdp` lies in `[0, 1/2]`. -/
theorem gapDpp_mem_Icc {px pSdp : ℝ} (hle : pSdp ≤ px) :
    gapDpp px pSdp ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rw [gapDpp_def]
  refine ⟨div_nonneg (sub_nonneg.mpr hle) (by positivity), ?_⟩
  by_cases h0 : 2 * (|px| + |pSdp|) = 0
  · rw [h0, div_zero]
    norm_num
  · have hpos : 0 < 2 * (|px| + |pSdp|) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_iff₀ hpos]
    have h1 : px ≤ |px| := le_abs_self px
    have h2 : -pSdp ≤ |pSdp| := neg_le_abs pSdp
    linarith

/-- Whenever `pSdp ≤ px`, `gapDppPrinted px pSdp` lies in `[0, 2]`. -/
theorem gapDppPrinted_mem_Icc {px pSdp : ℝ} (hle : pSdp ≤ px) :
    gapDppPrinted px pSdp ∈ Set.Icc (0 : ℝ) 2 := by
  have h := gapDpp_mem_Icc hle
  rw [gapDpp_eq_quarter_mul_gapDppPrinted] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Exact reconstruction of the unnormalized gap `px - pSdp` from `gapDpp px pSdp`. -/
theorem sub_eq_two_mul_abs_add_mul_gapDpp (px pSdp : ℝ) :
    px - pSdp = 2 * (|px| + |pSdp|) * gapDpp px pSdp := by
  rw [gapDpp_def]
  by_cases h0 : |px| + |pSdp| = 0
  · have hpx : px = 0 := abs_eq_zero.mp (by linarith [abs_nonneg px, abs_nonneg pSdp])
    have hpSdp : pSdp = 0 := abs_eq_zero.mp (by linarith [abs_nonneg px, abs_nonneg pSdp])
    simp [hpx, hpSdp]
  · have hd : 2 * (|px| + |pSdp|) ≠ 0 := mul_ne_zero two_ne_zero h0
    exact (mul_div_cancel₀ (px - pSdp) hd).symm

/-- For any nonzero pair `(px, pSdp)`, `gapDpp px pSdp = 0` holds if and only if `px = pSdp`. -/
theorem gapDpp_eq_zero_iff {px pSdp : ℝ} (hne : px ≠ 0 ∨ pSdp ≠ 0) :
    gapDpp px pSdp = 0 ↔ px = pSdp := by
  have hpos := two_mul_abs_add_abs_pos hne
  rw [gapDpp_def, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hpos.ne', Or.inl⟩

/-- For any nonzero pair `(px, pSdp)`, `gapDpp px pSdp = 1 / 2` holds if and only if
`pSdp ≤ 0 ∧ 0 ≤ px`. -/
theorem gapDpp_eq_half_iff {px pSdp : ℝ} (hne : px ≠ 0 ∨ pSdp ≠ 0) :
    gapDpp px pSdp = 1 / 2 ↔ pSdp ≤ 0 ∧ 0 ≤ px := by
  have hpos := two_mul_abs_add_abs_pos hne
  rw [gapDpp_def, div_eq_iff hpos.ne']
  have habs1 : px ≤ |px| := le_abs_self px
  have habs2 : -pSdp ≤ |pSdp| := neg_le_abs pSdp
  refine ⟨fun h ↦ ?_, fun ⟨hpSdp, hpx⟩ ↦ ?_⟩
  · have heq : px - pSdp = |px| + |pSdp| := by linarith
    have hpx_eq : |px| = px := by linarith
    have hpSdp_eq : |pSdp| = -pSdp := by linarith
    exact ⟨abs_eq_neg_self.mp hpSdp_eq, abs_eq_self.mp hpx_eq⟩
  · rw [abs_of_nonpos hpSdp, abs_of_nonneg hpx]
    ring

/-- When `pSdp ≤ px`, `(px, pSdp) ≠ (0, 0)`, and `px` and `pSdp` have the same weak sign
(`0 ≤ px * pSdp`), `gapDpp px pSdp = 1 / 2` holds if and only if `px = 0 ∨ pSdp = 0`. -/
theorem gapDpp_eq_half_iff_of_sameSign {px pSdp : ℝ} (hle : pSdp ≤ px)
    (hne : px ≠ 0 ∨ pSdp ≠ 0) (hsame : 0 ≤ px * pSdp) :
    gapDpp px pSdp = 1 / 2 ↔ px = 0 ∨ pSdp = 0 := by
  rw [gapDpp_eq_half_iff hne]
  refine ⟨fun ⟨hpSdp, hpx⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hboth
    push Not at hboth
    have hlt1 : pSdp < 0 := lt_of_le_of_ne hpSdp hboth.2
    have hlt2 : 0 < px := lt_of_le_of_ne hpx hboth.1.symm
    nlinarith [mul_neg_of_pos_of_neg hlt2 hlt1]
  · rcases h0 with rfl | rfl
    · exact ⟨hle, le_rfl⟩
    · exact ⟨le_rfl, hle⟩

private lemma gapDpp_mono_left {pSdp p₁ p₂ : ℝ} (h₁ : pSdp ≤ p₁) (h₁₂ : p₁ ≤ p₂) :
    gapDpp p₁ pSdp ≤ gapDpp p₂ pSdp := by
  by_cases hd₁ : |p₁| + |pSdp| = 0
  · have hp₁ : p₁ = 0 := abs_eq_zero.mp (by linarith [abs_nonneg p₁, abs_nonneg pSdp])
    have hpS : pSdp = 0 := abs_eq_zero.mp (by linarith [abs_nonneg p₁, abs_nonneg pSdp])
    subst hp₁; subst hpS
    have h0 : gapDpp 0 0 = 0 := by simp [gapDpp_def]
    rw [h0]
    exact (gapDpp_mem_Icc (h₁.trans h₁₂)).1
  · have hpos₁ : 0 < 2 * (|p₁| + |pSdp|) :=
      mul_pos two_pos (lt_of_le_of_ne (by positivity) (Ne.symm hd₁))
    have hd₂ : |p₂| + |pSdp| ≠ 0 := fun h0 ↦ by
      have hp₂ : p₂ = 0 := abs_eq_zero.mp (by linarith [abs_nonneg p₂, abs_nonneg pSdp])
      have hpS : pSdp = 0 := abs_eq_zero.mp (by linarith [abs_nonneg p₂, abs_nonneg pSdp])
      have hp₁ : p₁ = 0 := by linarith
      exact hd₁ (by simp [hp₁, hpS])
    have hpos₂ : 0 < 2 * (|p₂| + |pSdp|) :=
      mul_pos two_pos (lt_of_le_of_ne (by positivity) (Ne.symm hd₂))
    rw [gapDpp_def, gapDpp_def, div_le_div_iff₀ hpos₁ hpos₂]
    rcases le_total pSdp 0 with hpS | hpS <;>
      rcases le_total p₁ 0 with hp₁ | hp₁ <;>
      rcases le_total p₂ 0 with hp₂ | hp₂
    all_goals
      try rw [abs_of_nonpos hpS]
      try rw [abs_of_nonneg hpS]
      try rw [abs_of_nonpos hp₁]
      try rw [abs_of_nonneg hp₁]
      try rw [abs_of_nonpos hp₂]
      try rw [abs_of_nonneg hp₂]
      nlinarith

/-- For any feasible point $x \in \{-1, +1\}^n$, the BQP normalized gap lies in `[0, 1/2]`. -/
theorem bqp_gapDpp_mem_Icc {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n)) :
    gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  gapDpp_mem_Icc (bqpShorOptimalValue_le_qcqpObj C c hx)

/-- For $x \in \{-1, +1\}^n$ with `(qcqpObj C c x, bqpShorOptimalValue C c) ≠ (0, 0)`,
`gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c) = 0` holds if and only if both `x` is a global
optimal solution to BQP and the Shor SDP relaxation achieves `bqpOptimalValue C c`. -/
theorem bqp_gapDpp_eq_zero_iff {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n))
    (hne : qcqpObj C c x ≠ 0 ∨ bqpShorOptimalValue C c ≠ 0) :
    gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c) = 0 ↔
      qcqpObj C c x = bqpOptimalValue C c ∧
        bqpShorOptimalValue C c = bqpOptimalValue C c := by
  rw [gapDpp_eq_zero_iff hne]
  have h1 := bqpShorOptimalValue_le_bqpOptimalValue C c
  have h2 := bqpOptimalValue_le_qcqpObj C c hx
  exact ⟨fun heq ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ ha.trans hb.symm⟩

/-- Distance bound from `qcqpObj C c x` and `bqpShorOptimalValue C c` to the true optimal value
`bqpOptimalValue C c` in terms of `gapDpp`. -/
theorem bqpOptimalValue_gap_bound {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n)) :
    qcqpObj C c x - bqpOptimalValue C c ≤
      2 * (|qcqpObj C c x| + |bqpShorOptimalValue C c|) *
        gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c) ∧
    bqpOptimalValue C c - bqpShorOptimalValue C c ≤
      2 * (|qcqpObj C c x| + |bqpShorOptimalValue C c|) *
        gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c) := by
  have hmem := bqpOptimalValue_mem_Icc C c hx
  have hsub := sub_eq_two_mul_abs_add_mul_gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c)
  exact ⟨by linarith [hmem.1, hmem.2, hsub], by linarith [hmem.1, hmem.2, hsub]⟩

/-- For $x \in \{-1, +1\}^n$ with `(qcqpObj C c x, bqpShorOptimalValue C c) ≠ (0, 0)` and weak
same-sign `0 ≤ qcqpObj C c x * bqpShorOptimalValue C c`, the normalized gap equals `1 / 2` if and
only if either `qcqpObj C c x = 0` or `bqpShorOptimalValue C c = 0`. -/
theorem bqp_gapDpp_eq_half_iff_of_sameSign {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n))
    (hne : qcqpObj C c x ≠ 0 ∨ bqpShorOptimalValue C c ≠ 0)
    (hsame : 0 ≤ qcqpObj C c x * bqpShorOptimalValue C c) :
    gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c) = 1 / 2 ↔
      qcqpObj C c x = 0 ∨ bqpShorOptimalValue C c = 0 :=
  gapDpp_eq_half_iff_of_sameSign (bqpShorOptimalValue_le_qcqpObj C c hx) hne hsame

/-- Comparison profile for any polyhedral-cone candidate $x \in \{-1, +1\}^n$ with
$(C, c) \in P_x$: `bqpShorOptimalValue C c` and `qcqpObj C c x` bracket `bqpOptimalValue C c`,
`gapDpp` lies in `[0, 1/2]`, and `x` strictly improves on every single-coordinate flip
`flipCoord x k`. -/
theorem mem_bqpCone_shor_comparison {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n))
    (hcone : (C, c) ∈ bqpCone n x) :
    bqpShorOptimalValue C c ≤ bqpOptimalValue C c ∧
      bqpOptimalValue C c ≤ qcqpObj C c x ∧
      gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ∀ k : Fin n, qcqpObj C c x < qcqpObj C c (flipCoord x k) :=
  ⟨bqpShorOptimalValue_le_bqpOptimalValue C c,
    bqpOptimalValue_le_qcqpObj C c hx,
    bqp_gapDpp_mem_Icc C c hx,
    fun k ↦ (qcqpObj_lt_flipCoord_of_mem_bqpCone hx hcone k).2⟩

/-- Comparison profile for the cone-search output `x := bqpAlgOutput C c x₀` of a generic BQP
objective `(C, c)` from any initial feasible vector `x₀ ∈ realVariety (bqpSystem n)`. -/
theorem bqpAlgOutput_shor_comparison {n : ℕ} {C : Matrix.SymmFrobenius (Fin n)}
    {c : Fin n → ℝ} (hg : IsBqpGeneric C c) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ realVariety (bqpSystem n)) :
    let x := bqpAlgOutput C c x₀
    x ∈ realVariety (bqpSystem n) ∧
      (C, c) ∈ bqpCone n x ∧
      bqpShorOptimalValue C c ≤ bqpOptimalValue C c ∧
      bqpOptimalValue C c ≤ qcqpObj C c x ∧
      gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      ∀ k : Fin n, qcqpObj C c x < qcqpObj C c (flipCoord x k) := by
  dsimp only
  have hx := bqpAlgOutput_mem_realVariety (C := C) (c := c) hx₀
  have hcone := mem_bqpCone_bqpAlgOutput hg hx₀
  exact ⟨hx, hcone, mem_bqpCone_shor_comparison hx hcone⟩

/-- Multi-start gap improvement: whenever $x \in V$ and $V \subseteq \{-1, +1\}^n$,
$\mathcal{D}(p_x^{(M)}, p_{\mathrm{SDP}}) \le \mathcal{D}(p_x, p_{\mathrm{SDP}})$. -/
theorem bqp_gapDpp_multiStart_le {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    {V : Finset (Fin n → ℝ)} (hV : V.Nonempty)
    (hVsub : ∀ v ∈ V, v ∈ realVariety (bqpSystem n)) {x : Fin n → ℝ} (hx : x ∈ V) :
    gapDpp (bqpMultiStartValue C c V hV) (bqpShorOptimalValue C c) ≤
      gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c) := by
  obtain ⟨h1, h2, h3⟩ := bqpShorOptimalValue_le_bqpMultiStartValue_chain C c hV hVsub hx
  exact gapDpp_mono_left (h1.trans h2) h3

end GapFunction

/-! ### Universal genuine `n = 3` BQP cone-candidate counterexamples -/

section GapCounterexamples

private def k3ShiftCMat (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if i = j then α else 1

private lemma isSymm_k3ShiftCMat (α : ℝ) : (k3ShiftCMat α).IsSymm := by
  ext i j
  simp only [k3ShiftCMat, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Symmetric `3 × 3` matrix with diagonal entries equal to `α` and off-diagonal entries equal
to `1`. -/
noncomputable def k3ShiftC (α : ℝ) : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm (k3ShiftCMat α) (isSymm_k3ShiftCMat α)

/-- Underlying matrix of `k3ShiftC α`. -/
lemma k3ShiftC_toMatrix (α : ℝ) :
    (k3ShiftC α).toMatrix = Matrix.of fun i j : Fin 3 ↦ if i = j then α else 1 := (rfl)

/-- Entrywise formula for `(k3ShiftC α).toMatrix`. -/
@[simp] lemma k3ShiftC_apply (α : ℝ) (i j : Fin 3) :
    (k3ShiftC α).toMatrix i j = if i = j then α else 1 := by
  simp [k3ShiftC, k3ShiftCMat]

/-- Perturbed linear vector `![1 / 32, 1 / 16, 1 / 8]` on `Fin 3` breaking all objective ties on
`{-1, +1}^3`. -/
noncomputable def k3Pertc : Fin 3 → ℝ :=
  ![1 / 32, 1 / 16, 1 / 8]

/-- Definitional formula for `k3Pertc`. -/
lemma k3Pertc_def : k3Pertc = ![1 / 32, 1 / 16, 1 / 8] := (rfl)

@[simp] lemma k3Pertc_zero : k3Pertc 0 = 1 / 32 := (rfl)
@[simp] lemma k3Pertc_one : k3Pertc 1 = 1 / 16 := (rfl)
@[simp] lemma k3Pertc_two : k3Pertc 2 = 1 / 8 := (rfl)

/-- Cone-candidate binary vector `![-1, -1, 1] ∈ {-1, +1}^3` reached by coordinate descent from
`(1, 1, 1)` on `(k3ShiftC α, k3Pertc)`. -/
def k3ConeCandidate : Fin 3 → ℝ :=
  ![-1, -1, 1]

/-- Definitional formula for `k3ConeCandidate`. -/
lemma k3ConeCandidate_def : k3ConeCandidate = ![-1, -1, 1] := (rfl)

@[simp] lemma k3ConeCandidate_zero : k3ConeCandidate 0 = -1 := (rfl)
@[simp] lemma k3ConeCandidate_one : k3ConeCandidate 1 = -1 := (rfl)
@[simp] lemma k3ConeCandidate_two : k3ConeCandidate 2 = 1 := (rfl)

/-- `k3ConeCandidate` belongs to `realVariety (bqpSystem 3)`. -/
theorem k3ConeCandidate_mem_realVariety :
    k3ConeCandidate ∈ realVariety (bqpSystem 3) := by
  rw [mem_realVariety_bqpSystem_iff]
  intro i
  fin_cases i <;> simp

private lemma qcqpObj_k3ShiftC_of_mem_realVariety (α : ℝ) {x : Fin 3 → ℝ}
    (hx : x ∈ realVariety (bqpSystem 3)) :
    qcqpObj (k3ShiftC α) k3Pertc x =
      3 * α + ((x 0 + x 1 + x 2) ^ 2 - 3) +
        ((1 / 16 : ℝ) * x 0 + (1 / 8 : ℝ) * x 1 + (1 / 4 : ℝ) * x 2) := by
  have hx0 : x 0 * x 0 = 1 := realVariety_bqpSystem_mul_self hx 0
  have hx1 : x 1 * x 1 = 1 := realVariety_bqpSystem_mul_self hx 1
  have hx2 : x 2 * x 2 = 1 := realVariety_bqpSystem_mul_self hx 2
  rw [qcqpObj_def]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, k3ShiftC_apply, Fin.isValue,
    ite_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ite_false, k3Pertc_zero, k3Pertc_one, k3Pertc_two]
  linear_combination (α - 1) * hx0 + (α - 1) * hx1 + (α - 1) * hx2

/-- For every `α : ℝ`, `(k3ShiftC α, k3Pertc)` is a generic BQP objective (`IsBqpGeneric`). -/
theorem isBqpGeneric_k3ShiftC (α : ℝ) :
    IsBqpGeneric (k3ShiftC α) k3Pertc := by
  rw [isBqpGeneric_def]
  intro x hx y hy hxy heq
  rw [qcqpObj_k3ShiftC_of_mem_realVariety α hx,
    qcqpObj_k3ShiftC_of_mem_realVariety α hy] at heq
  have hx_sq : (x 0 + x 1 + x 2) ^ 2 = 9 ∨ (x 0 + x 1 + x 2) ^ 2 = 1 := by
    rcases mem_realVariety_bqpSystem_iff.mp hx 0 with h0 | h0 <;>
      rcases mem_realVariety_bqpSystem_iff.mp hx 1 with h1 | h1 <;>
      rcases mem_realVariety_bqpSystem_iff.mp hx 2 with h2 | h2 <;>
      rw [h0, h1, h2] <;> norm_num
  have hy_sq : (y 0 + y 1 + y 2) ^ 2 = 9 ∨ (y 0 + y 1 + y 2) ^ 2 = 1 := by
    rcases mem_realVariety_bqpSystem_iff.mp hy 0 with h0 | h0 <;>
      rcases mem_realVariety_bqpSystem_iff.mp hy 1 with h1 | h1 <;>
      rcases mem_realVariety_bqpSystem_iff.mp hy 2 with h2 | h2 <;>
      rw [h0, h1, h2] <;> norm_num
  have hb0 : |x 0 - y 0| ≤ 2 := by
    rcases mem_realVariety_bqpSystem_iff.mp hx 0 with h0 | h0 <;>
      rcases mem_realVariety_bqpSystem_iff.mp hy 0 with g0 | g0 <;>
      rw [h0, g0] <;> norm_num
  have hb1 : |x 1 - y 1| ≤ 2 := by
    rcases mem_realVariety_bqpSystem_iff.mp hx 1 with h1 | h1 <;>
      rcases mem_realVariety_bqpSystem_iff.mp hy 1 with g1 | g1 <;>
      rw [h1, g1] <;> norm_num
  have hb2 : |x 2 - y 2| ≤ 2 := by
    rcases mem_realVariety_bqpSystem_iff.mp hx 2 with h2 | h2 <;>
      rcases mem_realVariety_bqpSystem_iff.mp hy 2 with g2 | g2 <;>
      rw [h2, g2] <;> norm_num
  have hsq_eq : (x 0 + x 1 + x 2) ^ 2 = (y 0 + y 1 + y 2) ^ 2 := by
    rcases hx_sq with hx9 | hx1 <;> rcases hy_sq with hy9 | hy1
    · rw [hx9, hy9]
    · exfalso
      rw [hx9, hy1] at heq
      linarith [abs_le.mp hb0, abs_le.mp hb1, abs_le.mp hb2]
    · exfalso
      rw [hx1, hy9] at heq
      linarith [abs_le.mp hb0, abs_le.mp hb1, abs_le.mp hb2]
    · rw [hx1, hy1]
  have hlin : (x 0 - y 0) + 2 * (x 1 - y 1) + 4 * (x 2 - y 2) = 0 := by
    linarith [heq, hsq_eq]
  have heq2 : x 2 = y 2 := by
    rcases mem_realVariety_bqpSystem_iff.mp hx 2 with h2 | h2 <;>
      rcases mem_realVariety_bqpSystem_iff.mp hy 2 with g2 | g2
    · rw [h2, g2]
    · exfalso; rw [h2, g2] at hlin; linarith [abs_le.mp hb0, abs_le.mp hb1]
    · exfalso; rw [h2, g2] at hlin; linarith [abs_le.mp hb0, abs_le.mp hb1]
    · rw [h2, g2]
  have heq1 : x 1 = y 1 := by
    rw [heq2, sub_self, mul_zero, add_zero] at hlin
    rcases mem_realVariety_bqpSystem_iff.mp hx 1 with h1 | h1 <;>
      rcases mem_realVariety_bqpSystem_iff.mp hy 1 with g1 | g1
    · rw [h1, g1]
    · exfalso; rw [h1, g1] at hlin; linarith [abs_le.mp hb0]
    · exfalso; rw [h1, g1] at hlin; linarith [abs_le.mp hb0]
    · rw [h1, g1]
  have heq0 : x 0 = y 0 := by linarith [hlin, heq1, heq2]
  exact hxy (funext fun i ↦ by fin_cases i <;> assumption)

/-- For every `α : ℝ`, `(k3ShiftC α, k3Pertc)` belongs to `bqpCone 3 k3ConeCandidate`. -/
theorem mem_bqpCone_k3ShiftC (α : ℝ) :
    (k3ShiftC α, k3Pertc) ∈ bqpCone 3 k3ConeCandidate := by
  rw [mem_bqpCone_iff]
  intro j
  fin_cases j
  · dsimp
    have hfilter :
        (Finset.univ.filter (· ≠ (0 : Fin 3))) = {(1 : Fin 3), 2} := by decide
    rw [bqpLinearForm_apply, hfilter, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num [k3ShiftC_apply]
  · dsimp
    have hfilter :
        (Finset.univ.filter (· ≠ (1 : Fin 3))) = {(0 : Fin 3), 2} := by decide
    rw [bqpLinearForm_apply, hfilter, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    norm_num [k3ShiftC_apply]
  · dsimp
    have hfilter :
        (Finset.univ.filter (· ≠ (2 : Fin 3))) = {(0 : Fin 3), 1} := by decide
    rw [bqpLinearForm_apply, hfilter, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [k3ShiftC_apply]

/-- Exact objective value of `(k3ShiftC α, k3Pertc)` at `k3ConeCandidate`:
`qcqpObj (k3ShiftC α) k3Pertc k3ConeCandidate = 3 * α - 31 / 16`. -/
theorem qcqpObj_k3ShiftC_k3ConeCandidate (α : ℝ) :
    qcqpObj (k3ShiftC α) k3Pertc k3ConeCandidate = 3 * α - 31 / 16 := by
  rw [qcqpObj_k3ShiftC_of_mem_realVariety α k3ConeCandidate_mem_realVariety]
  simp only [k3ConeCandidate_zero, k3ConeCandidate_one, k3ConeCandidate_two]
  ring

private noncomputable def k3EquiCorrMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = j then 1
    else if i = 0 ∨ j = 0 then 0
    else -1 / 2

private lemma isSymm_k3EquiCorrMat : k3EquiCorrMat.IsSymm := by
  ext i j
  simp only [k3EquiCorrMat, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, or_comm]

private noncomputable def k3EquiCorr : Matrix.SymmFrobenius (Fin 4) :=
  Matrix.SymmFrobenius.ofIsSymm k3EquiCorrMat isSymm_k3EquiCorrMat

private lemma k3EquiCorr_mem_shorFeasible :
    k3EquiCorr ∈ shorFeasible (bqpSystem 3) := by
  rw [mem_shorFeasible_bqpSystem_iff]
  refine ⟨?_, fun k ↦ by simp [k3EquiCorr, k3EquiCorrMat]⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg k3EquiCorr.isHermitian_toMatrix fun v ↦ ?_
  have hquad :
      star v ⬝ᵥ (k3EquiCorr.toMatrix *ᵥ v) =
        v 0 ^ 2 + (1 / 2 : ℝ) * ((v 1 - v 2) ^ 2 + (v 1 - v 3) ^ 2 + (v 2 - v 3) ^ 2) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
      k3EquiCorr, Matrix.SymmFrobenius.toMatrix_ofIsSymm, k3EquiCorrMat, Matrix.of_apply,
      Fin.isValue]
    norm_num
    ring
  rw [hquad]
  positivity

private lemma k3EquiCorr_trace (α : ℝ) :
    ((shorObjMatrix (k3ShiftC α) k3Pertc).toMatrix * k3EquiCorr.toMatrix).trace =
      3 * α - 3 := by
  rw [← Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_sum]
  simp only [Fin.sum_univ_succ, shorObjMatrix_def, shorBlockMatrix_toMatrix_zero_zero,
    shorBlockMatrix_toMatrix_zero_succ, shorBlockMatrix_toMatrix_succ_zero,
    shorBlockMatrix_toMatrix_succ_succ, k3ShiftC_apply, k3EquiCorr,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, k3EquiCorrMat, Matrix.of_apply, Fin.isValue]
  norm_num
  ring

/-- Upper bound `bqpShorOptimalValue (k3ShiftC α) k3Pertc ≤ 3 * α - 3` witnessed by the
equicorrelated elliptope matrix on `Fin 4`. -/
theorem bqpShorOptimalValue_k3ShiftC_le (α : ℝ) :
    bqpShorOptimalValue (k3ShiftC α) k3Pertc ≤ 3 * α - 3 :=
  (bqpShorOptimalValue_le_trace (k3ShiftC α) k3Pertc k3EquiCorr_mem_shorFeasible).trans_eq
    (k3EquiCorr_trace α)

/-- Coordinate-descent step witness on `(k3ShiftC α, k3Pertc)`: at `(1, 1, 1)` the `0`-th linear
form is negative, and after flipping `0` to `![-1, 1, 1]` the `0`-th linear form is positive while
the `1`-st linear form is negative (flipping `1` reaches `k3ConeCandidate`). -/
theorem bqpLinearForm_k3ShiftC_descent_steps (α : ℝ) :
    bqpLinearForm (k3ShiftC α) k3Pertc ![1, 1, 1] 0 < 0 ∧
      0 < bqpLinearForm (k3ShiftC α) k3Pertc ![-1, 1, 1] 0 ∧
      bqpLinearForm (k3ShiftC α) k3Pertc ![-1, 1, 1] 1 < 0 := by
  have hf0 : (Finset.univ.filter (· ≠ (0 : Fin 3))) = {(1 : Fin 3), 2} := by decide
  have hf1 : (Finset.univ.filter (· ≠ (1 : Fin 3))) = {(0 : Fin 3), 2} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [bqpLinearForm_apply, hf0, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num [k3ShiftC_apply]
  · rw [bqpLinearForm_apply, hf0, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num [k3ShiftC_apply]
  · rw [bqpLinearForm_apply, hf1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    norm_num [k3ShiftC_apply]

/-- Starting from the all-ones vector `(fun _ ↦ 1) ∈ {-1, +1}^3`, the greedy cone-search procedure
`bqpAlgOutput` on `(k3ShiftC α, k3Pertc)` terminates in `2` flips at `k3ConeCandidate`. -/
theorem bqpAlgOutput_k3ShiftC (α : ℝ) :
    bqpAlgOutput (k3ShiftC α) k3Pertc (fun _ ↦ 1) = k3ConeCandidate ∧
      bqpAlgSteps (k3ShiftC α) k3Pertc (fun _ ↦ 1) = 2 := by
  obtain ⟨hd0, hd10, hd11⟩ := bqpLinearForm_k3ShiftC_descent_steps α
  have h111 : (fun _ : Fin 3 ↦ (1 : ℝ)) = ![1, 1, 1] := by ext i; fin_cases i <;> rfl
  have hmem111 : (![1, 1, 1] : Fin 3 → ℝ) ∈ realVariety (bqpSystem 3) := by
    rw [mem_realVariety_bqpSystem_iff]; intro i; fin_cases i <;> simp
  have hsome0 : bqpFirstNegIndex (k3ShiftC α) k3Pertc ![1, 1, 1] = some 0 :=
    bqpFirstNegIndex_eq_some_iff.mpr ⟨hd0, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
  have hflip0 : flipCoord (![1, 1, 1] : Fin 3 → ℝ) 0 = ![-1, 1, 1] := by
    ext i; fin_cases i <;> simp
  have hiter1 : bqpAlgIter (k3ShiftC α) k3Pertc ![1, 1, 1] 1 = ![-1, 1, 1] := by
    rw [bqpAlgIter_succ_of_eq_some (k := 0) (by simpa using hsome0), bqpAlgIter_zero, hflip0]
  have hsome1 : bqpFirstNegIndex (k3ShiftC α) k3Pertc ![-1, 1, 1] = some 1 := by
    refine bqpFirstNegIndex_eq_some_iff.mpr ⟨hd11, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by ext; simpa using Nat.lt_one_iff.mp hj
    rw [hj0]; linarith
  have hflip1 : flipCoord (![-1, 1, 1] : Fin 3 → ℝ) 1 = k3ConeCandidate := by
    ext i; fin_cases i <;> simp [k3ConeCandidate_def]
  have hiter2 : bqpAlgIter (k3ShiftC α) k3Pertc ![1, 1, 1] 2 = k3ConeCandidate := by
    rw [bqpAlgIter_succ_of_eq_some (k := 1) (by simpa [hiter1] using hsome1), hiter1, hflip1]
  have hnone2 : bqpFirstNegIndex (k3ShiftC α) k3Pertc k3ConeCandidate = none :=
    (bqpFirstNegIndex_eq_none_iff (isBqpGeneric_k3ShiftC α) k3ConeCandidate_mem_realVariety).mpr
      (mem_bqpCone_k3ShiftC α)
  rw [h111]
  refine ⟨?_, ?_⟩
  · rw [bqpAlgOutput_def]
    exact (bqpAlgIter_eq_of_eq_none (by simpa [hiter2] using hnone2) (by decide)).trans hiter2
  · rw [bqpAlgSteps_eq_iff hmem111]
    refine ⟨fun j hj ↦ ?_, by simpa [hiter2] using hnone2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | rfl
    · have hj_eq : j = 0 := Nat.lt_one_iff.mp hj0
      subst hj_eq; simp [hsome0]
    · simp [hiter1, hsome1]

/-- Genuine `n = 3` generic BQP cone-search output counterexample for `gapDppPrinted`: at
`α = 31 / 48`, `(k3ShiftC (31 / 48), k3Pertc)` is generic, `k3ConeCandidate = bqpAlgOutput C c 1`
lies in `{-1, +1}^3` with `(C, c) ∈ bqpCone 3 k3ConeCandidate`, `qcqpObj C c k3ConeCandidate = 0`,
and `bqpShorOptimalValue C c < 0`, yielding `gapDppPrinted = 2 ∉ [0, 1/2]`. -/
theorem gapDppPrinted_erratum_bqp :
    let C := k3ShiftC (31 / 48)
    let c := k3Pertc
    let x := bqpAlgOutput C c (fun _ ↦ 1)
    IsBqpGeneric C c ∧
      x = k3ConeCandidate ∧
      x ∈ realVariety (bqpSystem 3) ∧
      (C, c) ∈ bqpCone 3 x ∧
      qcqpObj C c x = 0 ∧
      bqpShorOptimalValue C c < 0 ∧
      gapDppPrinted (qcqpObj C c x) (bqpShorOptimalValue C c) = 2 ∧
      gapDppPrinted (qcqpObj C c x) (bqpShorOptimalValue C c) ∉ Set.Icc (0 : ℝ) (1 / 2) := by
  dsimp only
  have hx_eq : bqpAlgOutput (k3ShiftC (31 / 48)) k3Pertc (fun _ ↦ 1) = k3ConeCandidate :=
    (bqpAlgOutput_k3ShiftC (31 / 48)).1
  have hpx : qcqpObj (k3ShiftC (31 / 48)) k3Pertc k3ConeCandidate = 0 := by
    rw [qcqpObj_k3ShiftC_k3ConeCandidate]; norm_num
  have hpSdp_le : bqpShorOptimalValue (k3ShiftC (31 / 48)) k3Pertc ≤ -17 / 16 := by
    have h := bqpShorOptimalValue_k3ShiftC_le (31 / 48)
    linarith
  have hpSdp_neg : bqpShorOptimalValue (k3ShiftC (31 / 48)) k3Pertc < 0 := by linarith
  have hprint :
      gapDppPrinted (qcqpObj (k3ShiftC (31 / 48)) k3Pertc k3ConeCandidate)
        (bqpShorOptimalValue (k3ShiftC (31 / 48)) k3Pertc) = 2 := by
    rw [hpx, gapDppPrinted_def, abs_zero, zero_add, zero_sub, abs_of_neg hpSdp_neg]
    have hne : bqpShorOptimalValue (k3ShiftC (31 / 48)) k3Pertc ≠ 0 := hpSdp_neg.ne
    field_simp [hne]
  rw [hx_eq]
  refine ⟨isBqpGeneric_k3ShiftC _, rfl, k3ConeCandidate_mem_realVariety, mem_bqpCone_k3ShiftC _,
    hpx, hpSdp_neg, hprint, ?_⟩
  rw [hprint]
  rintro ⟨_, h2⟩
  norm_num at h2

/-- Genuine `n = 3` generic BQP cone-search output counterexample to the opposite-sign case of the
`1 / 2` boundary characterization: at `α = 3 / 4`, `(k3ShiftC (3 / 4), k3Pertc)` is generic,
`x := bqpAlgOutput C c 1 = k3ConeCandidate` satisfies `(C, c) ∈ bqpCone 3 x`,
`0 < qcqpObj C c x`, and `bqpShorOptimalValue C c < 0`, so `gapDpp = 1 / 2` even though neither
argument is `0`. -/
theorem gapDpp_oppositeSign_erratum_bqp :
    let C := k3ShiftC (3 / 4)
    let c := k3Pertc
    let x := bqpAlgOutput C c (fun _ ↦ 1)
    IsBqpGeneric C c ∧
      x = k3ConeCandidate ∧
      x ∈ realVariety (bqpSystem 3) ∧
      (C, c) ∈ bqpCone 3 x ∧
      0 < qcqpObj C c x ∧
      bqpShorOptimalValue C c < 0 ∧
      gapDpp (qcqpObj C c x) (bqpShorOptimalValue C c) = 1 / 2 ∧
      ¬ (qcqpObj C c x = 0 ∨ bqpShorOptimalValue C c = 0) := by
  dsimp only
  have hx_eq : bqpAlgOutput (k3ShiftC (3 / 4)) k3Pertc (fun _ ↦ 1) = k3ConeCandidate :=
    (bqpAlgOutput_k3ShiftC (3 / 4)).1
  have hpx_eq : qcqpObj (k3ShiftC (3 / 4)) k3Pertc k3ConeCandidate = 5 / 16 := by
    rw [qcqpObj_k3ShiftC_k3ConeCandidate]; norm_num
  have hpx_pos : 0 < qcqpObj (k3ShiftC (3 / 4)) k3Pertc k3ConeCandidate := by linarith
  have hpSdp_le : bqpShorOptimalValue (k3ShiftC (3 / 4)) k3Pertc ≤ -3 / 4 := by
    have h := bqpShorOptimalValue_k3ShiftC_le (3 / 4)
    linarith
  have hpSdp_neg : bqpShorOptimalValue (k3ShiftC (3 / 4)) k3Pertc < 0 := by linarith
  have hhalf :
      gapDpp (qcqpObj (k3ShiftC (3 / 4)) k3Pertc k3ConeCandidate)
        (bqpShorOptimalValue (k3ShiftC (3 / 4)) k3Pertc) = 1 / 2 :=
    (gapDpp_eq_half_iff (Or.inl hpx_pos.ne')).mpr ⟨hpSdp_neg.le, hpx_pos.le⟩
  rw [hx_eq]
  refine ⟨isBqpGeneric_k3ShiftC _, rfl, k3ConeCandidate_mem_realVariety, mem_bqpCone_k3ShiftC _,
    hpx_pos, hpSdp_neg, hhalf, ?_⟩
  rintro (h0 | h0) <;> linarith

end GapCounterexamples

end Papers.arxiv_2211_05645
