module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sneh Lata, Sushant Pokhriyal, Dinesh Singh,
   "Invariant subspaces of powers of some unicellular operators", arXiv:2205.00252 (v1),
   https://arxiv.org/abs/2205.00252. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NestAlgebra.CSL
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Unicellular Operators, Weighted Shifts, and Nilpotent Cyclic Splitting

This module formalizes under standard Lean axioms the operator-theoretic and linear-algebraic
foundations for unicellular weighted shifts on a complex Hilbert space $H$ with an orthonormal
basis $\{e_n\}_{n \in \mathbb{N}}$ (`HilbertBasis ℕ ℂ H`). For positive bounded weights `w`
(`IsPosBoundedWeight`), we construct `forwardWeightedShift e w hw : H →L[ℂ] H`
($T e_n = w_n e_{n+1}$) and characterize its adjoint $T^\dagger$, initial spans $M_k$
(`initialSubspace`, `initialClosedSubspace`), and closed tail subspaces $L_n$ (`tailSubspace`)
with $M_k^\perp = L_{k+1}$ and $\ker((T^\dagger)^m) = M_{m-1}$ ($m \ge 1$).

When $T$ is unicellular (`IsUnicellular`), we prove that for every $l \ge 1$ and finite-dimensional
$(T^\dagger)^l$-invariant $M \subseteq H$, $(T^\dagger)^l|_M$ is nilpotent and $M \subseteq M_k$ for
some $k$. We construct the global diagonal scaling equivalence `weightScalingCLE` conjugating
$(T_w^\dagger)^r$ on $M_k$ to $(T_1^\dagger)^r$, prove nilpotent orbit linear independence and the
cyclic nilpotent decomposition theorem from Jordan-chain bases, and deduce that every nonzero
finite-dimensional $(T^\dagger)^n$-invariant subspace ($n \ge 1$) splits into at most $n$ cyclic
$(T^\dagger)^n$-invariant subspaces.

## Main declarations

- `Papers.arxiv_2205_00252.IsUnicellular`, `Papers.arxiv_2205_00252.isUnicellular_iff_isNest`,
  `Papers.arxiv_2205_00252.mem_latOp_adjoint_iff`,
  `Papers.arxiv_2205_00252.orthogonal_mem_latOp_adjoint_iff`,
  `Papers.arxiv_2205_00252.isUnicellular_adjoint_iff`: unicellular operators and adjoint duality.
- `Papers.arxiv_2205_00252.IsPosBoundedWeight`, `Papers.arxiv_2205_00252.weightProd`,
  `Papers.arxiv_2205_00252.unitWeight`, `Papers.arxiv_2205_00252.donoghueWeight`: positive
  bounded weight sequences and consecutive weight products.
- `Papers.arxiv_2205_00252.forwardWeightedShift`,
  `Papers.arxiv_2205_00252.forwardWeightedShift_basis`,
  `Papers.arxiv_2205_00252.adjoint_forwardWeightedShift_basis_zero`,
  `Papers.arxiv_2205_00252.adjoint_forwardWeightedShift_basis_succ`,
  `Papers.arxiv_2205_00252.inner_basis_adjoint_forwardWeightedShift_pow`: forward/backward shifts.
- `Papers.arxiv_2205_00252.initialSubspace`, `Papers.arxiv_2205_00252.initialClosedSubspace`,
  `Papers.arxiv_2205_00252.ker_adjoint_forwardWeightedShift_pow`,
  `Papers.arxiv_2205_00252.tailSubspace`,
  `Papers.arxiv_2205_00252.orthogonal_initialClosedSubspace`: $M_k$, $L_n$, kernels, and duality.
- `Papers.arxiv_2205_00252.cyclicSubmodule`, `Papers.arxiv_2205_00252.cyclicSpan`,
  `Papers.arxiv_2205_00252.IsCyclicSubspace`,
  `Papers.arxiv_2205_00252.linearIndependent_pow_of_pow_pred_ne_zero`,
  `Papers.arxiv_2205_00252.exists_directSum_cyclic_of_isNilpotent`: cyclic nilpotent splitting.
- `Papers.arxiv_2205_00252.isNilpotent_restrict_adjoint_pow_of_isUnicellular`,
  `Papers.arxiv_2205_00252.exists_le_initialSubspace_of_isUnicellular`: nilpotence and $M_k$
  containment for finite-dimensional $(T^\dagger)^l$-invariant subspaces.
- `Papers.arxiv_2205_00252.weightScalingCLE`,
  `Papers.arxiv_2205_00252.weightScalingCLE_conj_adjoint_pow`,
  `Papers.arxiv_2205_00252.invt_adjoint_pow_iff_map_weightScalingCLE`,
  `Papers.arxiv_2205_00252.isCyclicSubspace_iff_map_weightScalingCLE`: diagonal scaling $X$.
- `Papers.arxiv_2205_00252.exists_directSum_cyclic_invt_adjoint_pow`,
  `Papers.arxiv_2205_00252.exists_directSum_cyclic_invt_adjoint_pow_of_le_initialSubspace`:
  direct-sum decomposition into at most $n$ cyclic subspaces.

## Source correspondence

Corresponds to `main.tex` (arXiv:2205.00252v1, Sections 1–2):
- Section 1 standing definitions (lines 116–122): `IsPosBoundedWeight`, `forwardWeightedShift`,
  `IsUnicellular`, `isUnicellular_adjoint_iff`, `donoghueWeight`, `initialSubspace`, `tailSubspace`.
- Section 2 nilpotence and $M_k$ containment (lines 154–161):
  `isNilpotent_restrict_adjoint_pow_of_isUnicellular`,
  `exists_pow_adjoint_pow_eq_zero_of_isUnicellular`, `exists_le_initialSubspace_of_isUnicellular`.
- Section 2 diagonal similarity $X$ and Remark 2.6 (lines 162–174, 315–332):
  `unitWeight`, `weightScalingCLE`, `adjoint_unitWeight_pow_weightScalingCLE`,
  `weightScalingCLE_conj_adjoint_pow`, `invt_adjoint_pow_iff_map_weightScalingCLE`,
  `map_cyclicSpan_weightScalingCLE`, `isCyclicSubspace_iff_map_weightScalingCLE`.
- Lemma 2.1: `linearIndependent_pow_of_pow_pred_ne_zero`,
  `linearIndependent_set_pow_of_pow_pred_ne_zero`, `linearIndependent_clm_pow_of_pow_pred_ne_zero`.
- Theorem 2.2 (Cyclic Nilpotent Theorem):
  `exists_directSum_cyclic_of_isNilpotent`.
- Corollary 2.3: `exists_directSum_cyclic_invt_adjoint_pow`,
  `exists_directSum_cyclic_invt_adjoint_pow_of_le_initialSubspace`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace InnerProduct BigOperators ENNReal

namespace Papers.arxiv_2205_00252

/-! ### 1. Unicellular Bounded Operators and Adjoint Duality -/

section Unicellular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded linear operator `A : H →L[ℂ] H` is **unicellular** if its lattice of closed
invariant subspaces `SubspaceLattice.latOp {A}` is totally ordered by inclusion. -/
def IsUnicellular (A : H →L[ℂ] H) : Prop := IsChain (· ≤ ·) (SubspaceLattice.latOp {A})
lemma isUnicellular_def (A : H →L[ℂ] H) :
    IsUnicellular A = IsChain (· ≤ ·) (SubspaceLattice.latOp {A}) := by rfl
@[grind =] theorem isUnicellular_iff (A : H →L[ℂ] H) :
    IsUnicellular A ↔ IsChain (· ≤ ·) (SubspaceLattice.latOp {A}) := by rfl

section Complete
variable [CompleteSpace H]

/-- On a complete complex Hilbert space, an operator `A` is unicellular if and only if its
invariant subspace lattice `SubspaceLattice.latOp {A}` forms a nest. -/
theorem isUnicellular_iff_isNest (A : H →L[ℂ] H) :
    IsUnicellular A ↔ SubspaceLattice.IsNest (SubspaceLattice.latOp {A}) :=
  ⟨fun h ↦ ⟨SubspaceLattice.isSubspaceLattice_latOp {A}, h⟩, fun h ↦ h.isChain⟩

private lemma orthogonal_mem_latOp_of_mem_latOp_adjoint {A : H →L[ℂ] H} {U : ClosedSubmodule ℂ H}
    (hU : U ∈ SubspaceLattice.latOp {A†}) : Uᗮ ∈ SubspaceLattice.latOp {A} := by
  rw [SubspaceLattice.mem_latOp_iff] at hU ⊢
  intro B hB y hy
  rw [Set.mem_singleton_iff.mp hB, ClosedSubmodule.mem_orthogonal]
  intro x hx
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (ClosedSubmodule.mem_orthogonal U y).mp hy ((A†) x) (hU (A†) rfl x hx)

/-- Orthogonal complementation exchanges `A†`-invariant closed subspaces with `A`-invariant closed
subspaces: `U ∈ latOp {A†} ↔ Uᗮ ∈ latOp {A}`. -/
@[grind =] theorem mem_latOp_adjoint_iff (A : H →L[ℂ] H) (U : ClosedSubmodule ℂ H) :
    U ∈ SubspaceLattice.latOp {A†} ↔ Uᗮ ∈ SubspaceLattice.latOp {A} := by
  refine ⟨orthogonal_mem_latOp_of_mem_latOp_adjoint, fun h ↦ ?_⟩
  have h' := orthogonal_mem_latOp_of_mem_latOp_adjoint (A := A†) (U := Uᗮ)
    (by simpa only [ContinuousLinearMap.adjoint_adjoint] using h)
  rwa [ClosedSubmodule.orthogonal_orthogonal_eq] at h'

theorem orthogonal_mem_latOp_adjoint_iff (A : H →L[ℂ] H) (U : ClosedSubmodule ℂ H) :
    Uᗮ ∈ SubspaceLattice.latOp {A†} ↔ U ∈ SubspaceLattice.latOp {A} := by
  rw [mem_latOp_adjoint_iff, ClosedSubmodule.orthogonal_orthogonal_eq]

private lemma isUnicellular_adjoint_of_isUnicellular {A : H →L[ℂ] H} (h : IsUnicellular A) :
    IsUnicellular (A†) := fun U hU V hV hne ↦
  (h ((mem_latOp_adjoint_iff A U).mp hU) ((mem_latOp_adjoint_iff A V).mp hV)
      fun heq ↦ hne (ClosedSubmodule.orthogonal_injective heq)).elim
    (fun hle ↦ Or.inr (ClosedSubmodule.orthogonal_le_orthogonal_iff.mp hle))
    (fun hle ↦ Or.inl (ClosedSubmodule.orthogonal_le_orthogonal_iff.mp hle))

/-- A bounded operator `A` on a complex Hilbert space is unicellular if and only if its adjoint
`A†` is unicellular. -/
@[simp, grind =] theorem isUnicellular_adjoint_iff (A : H →L[ℂ] H) :
    IsUnicellular (A†) ↔ IsUnicellular A :=
  ⟨fun h ↦ by simpa only [ContinuousLinearMap.adjoint_adjoint] using
      isUnicellular_adjoint_of_isUnicellular h,
    isUnicellular_adjoint_of_isUnicellular⟩

end Complete
end Unicellular

/-! ### 2. Positive Bounded Weight Sequences and Consecutive Products -/

/-- Predicate expressing that `w : ℕ → ℝ` is a bounded sequence of strictly positive real
weights. -/
def IsPosBoundedWeight (w : ℕ → ℝ) : Prop := (∀ n, 0 < w n) ∧ BddAbove (Set.range w)
lemma isPosBoundedWeight_def (w : ℕ → ℝ) :
    IsPosBoundedWeight w = ((∀ n, 0 < w n) ∧ BddAbove (Set.range w)) := by rfl
@[simp, grind =] theorem isPosBoundedWeight_iff (w : ℕ → ℝ) :
    IsPosBoundedWeight w ↔ (∀ n, 0 < w n) ∧ BddAbove (Set.range w) := by rfl
theorem IsPosBoundedWeight.pos {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (n : ℕ) : 0 < w n := hw.1 n
theorem IsPosBoundedWeight.nonneg {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (n : ℕ) : 0 ≤ w n :=
  (hw.pos n).le
theorem IsPosBoundedWeight.ne_zero {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (n : ℕ) : w n ≠ 0 :=
  (hw.pos n).ne'
theorem IsPosBoundedWeight.bddAbove {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) :
    BddAbove (Set.range w) := hw.2

/-- Every positive bounded weight sequence admits a strictly positive uniform upper bound. -/
theorem IsPosBoundedWeight.exists_upperBound {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, w n ≤ M := by
  obtain ⟨M, hM⟩ := hw.2
  exact ⟨M, lt_of_lt_of_le (hw.pos 0) (hM ⟨0, rfl⟩), fun n ↦ hM ⟨n, rfl⟩⟩

/-- Product $\prod_{i=a}^{b-1} w_i$ of consecutive weights over `Finset.Ico a b` (`1` for
`b ≤ a`). -/
def weightProd (w : ℕ → ℝ) (a b : ℕ) : ℝ := ∏ i ∈ Finset.Ico a b, w i
lemma weightProd_def (w : ℕ → ℝ) (a b : ℕ) : weightProd w a b = ∏ i ∈ Finset.Ico a b, w i := by rfl
@[simp, grind =] theorem weightProd_self (w : ℕ → ℝ) (a : ℕ) : weightProd w a a = 1 := by
  simp [weightProd]
theorem weightProd_of_le (w : ℕ → ℝ) {a b : ℕ} (h : b ≤ a) : weightProd w a b = 1 := by
  rw [weightProd, Finset.Ico_eq_empty_of_le h, Finset.prod_empty]
@[simp] theorem weightProd_zero_right (w : ℕ → ℝ) (a : ℕ) : weightProd w a 0 = 1 :=
  weightProd_of_le w (Nat.zero_le a)
theorem weightProd_succ_right (w : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    weightProd w a (b + 1) = weightProd w a b * w b := Finset.prod_Ico_succ_top h w
@[simp] theorem weightProd_zero_succ (w : ℕ → ℝ) (b : ℕ) :
    weightProd w 0 (b + 1) = weightProd w 0 b * w b := weightProd_succ_right w (Nat.zero_le b)
theorem weightProd_succ_left (w : ℕ → ℝ) {a b : ℕ} (h : a < b) :
    weightProd w a b = w a * weightProd w (a + 1) b := Finset.prod_eq_prod_Ico_succ_bot h w
@[simp] theorem weightProd_self_succ (w : ℕ → ℝ) (a : ℕ) : weightProd w a (a + 1) = w a := by
  rw [weightProd_succ_right w le_rfl, weightProd_self, one_mul]

/-- Multiplicativity of consecutive weight products over adjacent intervals. -/
theorem weightProd_mul_consecutive (w : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    weightProd w a b * weightProd w b c = weightProd w a c := Finset.prod_Ico_consecutive w hab hbc
theorem weightProd_pos {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (a b : ℕ) : 0 < weightProd w a b :=
  Finset.prod_pos fun i _ ↦ hw i
theorem weightProd_nonneg {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (a b : ℕ) : 0 ≤ weightProd w a b :=
  Finset.prod_nonneg fun i _ ↦ hw i
theorem weightProd_ne_zero {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (a b : ℕ) : weightProd w a b ≠ 0 :=
  (weightProd_pos hw a b).ne'

/-- The constant unit weight sequence $w_n = 1$. -/
def unitWeight : ℕ → ℝ := fun _ ↦ 1
lemma unitWeight_def : unitWeight = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem unitWeight_apply (n : ℕ) : unitWeight n = 1 := by rfl

/-- The constant unit weight sequence `unitWeight` is positive and bounded. -/
theorem isPosBoundedWeight_unitWeight : IsPosBoundedWeight unitWeight :=
  ⟨fun _ ↦ one_pos, ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
@[simp, grind =] theorem weightProd_unitWeight (a b : ℕ) : weightProd unitWeight a b = 1 :=
  Finset.prod_eq_one fun _ _ ↦ by rfl

/-- Donoghue's geometric weight sequence $w_n = (1 / 2)^n$. -/
noncomputable def donoghueWeight : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
lemma donoghueWeight_def : donoghueWeight = fun n ↦ (1 / 2 : ℝ) ^ n := by rfl
@[simp, grind =] theorem donoghueWeight_apply (n : ℕ) :
    donoghueWeight n = (1 / 2 : ℝ) ^ n := by rfl

/-- Donoghue's geometric weight sequence `donoghueWeight` is positive and bounded. -/
theorem isPosBoundedWeight_donoghueWeight : IsPosBoundedWeight donoghueWeight := by
  refine ⟨fun n ↦ by rw [donoghueWeight_apply]; positivity, ⟨1, ?_⟩⟩
  rintro _ ⟨n, rfl⟩; rw [donoghueWeight_apply]; exact pow_le_one₀ (by positivity) (by norm_num)

/-! ### 3. Forward Weighted Shift and Canonical Subspaces -/

section LpOperators

private lemma memℓp_diag (d : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ n, ‖d n‖ ≤ M)
    (c : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (fun n ↦ d n * c n) 2 := by
  refine ((lp.memℓp c).const_smul (M : ℂ)).mono' fun n ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (hd n) (norm_nonneg (c n))

private noncomputable def diagLp (d : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ n, ‖d n‖ ≤ M) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨fun n ↦ d n * c n, memℓp_diag d hM hd c⟩
      map_add' := fun c₁ c₂ ↦ by ext n; exact mul_add (d n) (c₁ n) (c₂ n)
      map_smul' := fun α c ↦ by ext n; exact mul_left_comm (d n) α (c n) }
    M fun c ↦ by
      refine (lp.norm_mono (by simp) (y := (M : ℂ) • c) fun n ↦ ?_).trans
        ((lp.norm_const_smul_le (by simp) (M : ℂ) c).trans_eq
          (by rw [Complex.norm_real, Real.norm_of_nonneg hM]))
      change ‖d n * c n‖ ≤ ‖(M : ℂ) * c n‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hd n) (norm_nonneg (c n))

private lemma diagLp_apply (d : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ n, ‖d n‖ ≤ M)
    (c : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : diagLp d hM hd c n = d n * c n := rfl

private def shiftSeq (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => c k

private lemma sum_shiftSeq_rpow_le (c : lp (fun _ : ℕ ↦ ℂ) 2) (s : Finset ℕ) :
    ∑ i ∈ s, ‖shiftSeq c i‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖c‖ ^ (2 : ℝ≥0∞).toReal := by
  let N := s.sup id
  have hsub : s ⊆ Finset.range (N + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc ∑ i ∈ s, ‖shiftSeq c i‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ i ∈ Finset.range (N + 1), ‖shiftSeq c i‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.range N, ‖shiftSeq c (k + 1)‖ ^ (2 : ℝ≥0∞).toReal +
          ‖shiftSeq c 0‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_range_succ' (fun i ↦ ‖shiftSeq c i‖ ^ (2 : ℝ≥0∞).toReal) N
    _ = ∑ k ∈ Finset.range N, ‖c k‖ ^ (2 : ℝ≥0∞).toReal := by simp [shiftSeq]
    _ ≤ ‖c‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow (by simp) c (Finset.range N)

private noncomputable def shiftLp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨shiftSeq c, memℓp_gen' (sum_shiftSeq_rpow_le c)⟩
      map_add' := fun c₁ c₂ ↦ by
        ext n; change shiftSeq (c₁ + c₂) n = shiftSeq c₁ n + shiftSeq c₂ n
        rcases n with _ | k <;> simp [shiftSeq]
      map_smul' := fun α c ↦ by
        ext n; change shiftSeq (α • c) n = α * shiftSeq c n
        rcases n with _ | k <;> simp [shiftSeq] }
    1 fun c ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg c) (sum_shiftSeq_rpow_le c)

/-- Forward weighted shift operator on `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ ↦ ℂ) 2`). -/
noncomputable def forwardWeightedShiftLp (w : ℕ → ℝ) (hw : IsPosBoundedWeight w) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  shiftLp.comp (diagLp (fun n ↦ (w n : ℂ))
    ((hw.nonneg 0).trans (le_csSup hw.bddAbove ⟨0, rfl⟩))
    fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hw.nonneg n)]
      exact le_csSup hw.bddAbove ⟨n, rfl⟩)

@[simp] theorem forwardWeightedShiftLp_apply_zero (w : ℕ → ℝ) (hw : IsPosBoundedWeight w)
    (c : lp (fun _ : ℕ ↦ ℂ) 2) : forwardWeightedShiftLp w hw c 0 = 0 := by rfl
@[simp] theorem forwardWeightedShiftLp_apply_succ (w : ℕ → ℝ) (hw : IsPosBoundedWeight w)
    (c : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    forwardWeightedShiftLp w hw c (n + 1) = (w n : ℂ) * c n := by rfl

end LpOperators

section ForwardShiftAndSubspacesPre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma eq_of_forall_inner_basis_eq (e : HilbertBasis ℕ ℂ H) {x y : H}
    (h : ∀ n, ⟪e n, x⟫_ℂ = ⟪e n, y⟫_ℂ) : x = y := by
  apply e.repr.injective; ext n; simpa only [e.repr_apply_apply] using h n

private lemma eq_zero_of_forall_inner_basis_eq_zero (e : HilbertBasis ℕ ℂ H) {x : H}
    (h : ∀ n, ⟪e n, x⟫_ℂ = 0) : x = 0 :=
  eq_of_forall_inner_basis_eq e fun n ↦ by rw [h n, inner_zero_right]

/-- The bounded **forward weighted shift** operator $T \in B(H)$ associated to `e` and `w`,
satisfying $T(e_n) = w_n e_{n+1}$ for all $n \in \mathbb{N}$. -/
noncomputable def forwardWeightedShift (e : HilbertBasis ℕ ℂ H) (w : ℕ → ℝ)
    (hw : IsPosBoundedWeight w) : H →L[ℂ] H :=
  (e.repr.symm.toContinuousLinearEquiv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H).comp
    ((forwardWeightedShiftLp w hw).comp
      (e.repr.toContinuousLinearEquiv : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))

lemma forwardWeightedShift_def (e : HilbertBasis ℕ ℂ H) (w : ℕ → ℝ) (hw : IsPosBoundedWeight w) :
    forwardWeightedShift e w hw =
      (e.repr.symm.toContinuousLinearEquiv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H).comp
        ((forwardWeightedShiftLp w hw).comp
          (e.repr.toContinuousLinearEquiv : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by rfl

@[simp, grind =] theorem inner_basis_forwardWeightedShift_zero (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (x : H) :
    ⟪e 0, forwardWeightedShift e w hw x⟫_ℂ = 0 := by
  rw [← e.repr_apply_apply]
  change e.repr (e.repr.symm (forwardWeightedShiftLp w hw (e.repr x))) 0 = 0
  rw [LinearIsometryEquiv.apply_symm_apply, forwardWeightedShiftLp_apply_zero]

@[simp, grind =] theorem inner_basis_forwardWeightedShift_succ (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (n : ℕ) (x : H) :
    ⟪e (n + 1), forwardWeightedShift e w hw x⟫_ℂ = (w n : ℂ) * ⟪e n, x⟫_ℂ := by
  rw [← e.repr_apply_apply, ← e.repr_apply_apply]
  change e.repr (e.repr.symm (forwardWeightedShiftLp w hw (e.repr x))) (n + 1) = _
  rw [LinearIsometryEquiv.apply_symm_apply, forwardWeightedShiftLp_apply_succ]

/-- Action of `forwardWeightedShift` on the orthonormal basis `e`. -/
@[simp, grind =] theorem forwardWeightedShift_basis (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (n : ℕ) :
    forwardWeightedShift e w hw (e n) = (w n : ℂ) • e (n + 1) := by
  apply eq_of_forall_inner_basis_eq e
  have horth := orthonormal_iff_ite.mp e.orthonormal
  rintro (_ | k)
  · rw [inner_basis_forwardWeightedShift_zero, inner_smul_right, horth 0 (n + 1)]; simp
  · rw [inner_basis_forwardWeightedShift_succ, inner_smul_right, horth k n, horth (k + 1) (n + 1)]
    by_cases h : k = n <;> simp [h]

/-- Action of powers of `forwardWeightedShift` on basis vectors. -/
theorem forwardWeightedShift_pow_basis (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (m n : ℕ) :
    ((forwardWeightedShift e w hw) ^ m) (e n) = (weightProd w n (n + m) : ℂ) • e (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, forwardWeightedShift_basis, smul_smul,
      ← Complex.ofReal_mul, ← Nat.add_assoc n m 1, weightProd_succ_right w (Nat.le_add_right n m)]

theorem inner_basis_forwardWeightedShift_pow_lt (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k m : ℕ} (h : k < m) (x : H) :
    ⟪e k, ((forwardWeightedShift e w hw) ^ m) x⟫_ℂ = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    rcases k with _ | j
    · exact inner_basis_forwardWeightedShift_zero e hw _
    · rw [inner_basis_forwardWeightedShift_succ, ih (by omega), mul_zero]

theorem inner_basis_forwardWeightedShift_pow_add (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (k m : ℕ) (x : H) :
    ⟪e (k + m), ((forwardWeightedShift e w hw) ^ m) x⟫_ℂ =
      (weightProd w k (k + m) : ℂ) * ⟪e k, x⟫_ℂ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ← Nat.add_assoc, inner_basis_forwardWeightedShift_succ, ih,
      ← mul_assoc, mul_comm (w (k + m) : ℂ), ← Complex.ofReal_mul,
      ← weightProd_succ_right w (Nat.le_add_right k m), Nat.add_assoc]

/-- The finite-dimensional initial subspace $M_k = \mathrm{span}\{e_i : i \le k\}$. -/
def initialSubspace (e : HilbertBasis ℕ ℂ H) (k : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ {e i | (i : ℕ) (_ : i ≤ k)}
lemma initialSubspace_def (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    initialSubspace e k = Submodule.span ℂ {e i | (i : ℕ) (_ : i ≤ k)} := by rfl

theorem initialSubspace_eq_span_fin (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    initialSubspace e k = Submodule.span ℂ (Set.range fun i : Fin (k + 1) ↦ e i) := by
  rw [initialSubspace_def]; congr 1; ext x
  exact ⟨fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, hix⟩,
    fun ⟨i, hix⟩ ↦ ⟨i, Nat.le_of_lt_succ i.2, hix⟩⟩

theorem basis_mem_initialSubspace (e : HilbertBasis ℕ ℂ H) {i k : ℕ} (hi : i ≤ k) :
    e i ∈ initialSubspace e k := Submodule.subset_span ⟨i, hi, rfl⟩

private lemma inner_eq_zero_of_mem_initialSubspace (e : HilbertBasis ℕ ℂ H) {k n : ℕ}
    (hkn : k < n) {x : H} (hx : x ∈ initialSubspace e k) : ⟪e n, x⟫_ℂ = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [orthonormal_iff_ite.mp e.orthonormal n i]; split_ifs <;> [omega; rfl]
  | zero => exact inner_zero_right (e n)
  | add y z _ _ ihy ihz => rw [inner_add_right, ihy, ihz, add_zero]
  | smul c y _ ihy => rw [inner_smul_right, ihy, mul_zero]

private lemma eq_sum_range_inner_of_forall_gt_eq_zero (e : HilbertBasis ℕ ℂ H) {k : ℕ} {x : H}
    (h : ∀ n, k < n → ⟪e n, x⟫_ℂ = 0) :
    x = ∑ i ∈ Finset.range (k + 1), ⟪e i, x⟫_ℂ • e i := by
  apply eq_of_forall_inner_basis_eq e
  have horth := orthonormal_iff_ite.mp e.orthonormal
  intro m; rw [inner_sum]
  by_cases hm : m ≤ k
  · rw [Finset.sum_eq_single m]
    · rw [inner_smul_right, horth m m]; simp
    · intro i _ him
      rw [inner_smul_right, horth m i]
      split_ifs with hmi
      · exact absurd hmi.symm him
      · exact mul_zero _
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
  · rw [h m (by omega)]; symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [inner_smul_right, horth m i]; split_ifs <;> [omega; exact mul_zero _]

/-- Orthogonality characterization of `initialSubspace e k`: `x ∈ M_k` if and only if
`⟪e n, x⟫_ℂ = 0` for all `n > k`. -/
theorem mem_initialSubspace_iff (e : HilbertBasis ℕ ℂ H) (k : ℕ) (x : H) :
    x ∈ initialSubspace e k ↔ ∀ n, k < n → ⟪e n, x⟫_ℂ = 0 := by
  refine ⟨fun hx n hkn ↦ inner_eq_zero_of_mem_initialSubspace e hkn hx, fun h ↦ ?_⟩
  rw [eq_sum_range_inner_of_forall_gt_eq_zero e h]
  exact Submodule.sum_mem _ fun _ hi ↦ Submodule.smul_mem _ _
    (basis_mem_initialSubspace e (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

/-- Finite basis expansion of any vector `x ∈ initialSubspace e k`. -/
theorem sum_range_inner_eq_of_mem_initialSubspace (e : HilbertBasis ℕ ℂ H) {k : ℕ} {x : H}
    (hx : x ∈ initialSubspace e k) :
    ∑ i ∈ Finset.range (k + 1), ⟪e i, x⟫_ℂ • e i = x :=
  (eq_sum_range_inner_of_forall_gt_eq_zero e ((mem_initialSubspace_iff e k x).mp hx)).symm

theorem mem_initialSubspace_iff_eq_sum (e : HilbertBasis ℕ ℂ H) (k : ℕ) (x : H) :
    x ∈ initialSubspace e k ↔ x = ∑ i ∈ Finset.range (k + 1), ⟪e i, x⟫_ℂ • e i :=
  ⟨fun hx ↦ (sum_range_inner_eq_of_mem_initialSubspace e hx).symm, fun hx ↦ hx ▸
    Submodule.sum_mem _ fun _ hi ↦ Submodule.smul_mem _ _
      (basis_mem_initialSubspace e (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))⟩

theorem basis_notMem_initialSubspace (e : HilbertBasis ℕ ℂ H) {i k : ℕ} (hi : k < i) :
    e i ∉ initialSubspace e k := fun hmem ↦
  e.orthonormal.ne_zero i (inner_self_eq_zero.mp ((mem_initialSubspace_iff e k (e i)).mp hmem i hi))

theorem initialSubspace_mono (e : HilbertBasis ℕ ℂ H) {j k : ℕ} (h : j ≤ k) :
    initialSubspace e j ≤ initialSubspace e k := fun x hx ↦
  (mem_initialSubspace_iff e k x).mpr fun n hkn ↦
    (mem_initialSubspace_iff e j x).mp hx n (lt_of_le_of_lt h hkn)

/-- Every `initialSubspace e k` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalInitialSubspace (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    FiniteDimensional ℂ (initialSubspace e k) := by
  rw [initialSubspace_eq_span_fin]; exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The complex dimension of `initialSubspace e k` is `k + 1`. -/
theorem finrank_initialSubspace (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    Module.finrank ℂ (initialSubspace e k) = k + 1 := by
  have hli : LinearIndependent ℂ (fun i : Fin (k + 1) ↦ e i) :=
    e.orthonormal.linearIndependent.comp (fun i : Fin (k + 1) ↦ (i : ℕ)) Fin.val_injective
  rw [initialSubspace_eq_span_fin, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every `initialSubspace e k` is closed in `H`. -/
theorem isClosed_initialSubspace (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    IsClosed (initialSubspace e k : Set H) := (initialSubspace e k).isClosed_of_finiteDimensional

/-- Bundled closed subspace `initialClosedSubspace e k : ClosedSubmodule ℂ H` representing $M_k$. -/
def initialClosedSubspace (e : HilbertBasis ℕ ℂ H) (k : ℕ) : ClosedSubmodule ℂ H :=
  ⟨initialSubspace e k, isClosed_initialSubspace e k⟩
lemma initialClosedSubspace_def (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    initialClosedSubspace e k = ⟨initialSubspace e k, isClosed_initialSubspace e k⟩ := by rfl
@[simp, grind =] theorem toSubmodule_initialClosedSubspace (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    (initialClosedSubspace e k).toSubmodule = initialSubspace e k := by rfl
@[simp, grind =] theorem mem_initialClosedSubspace_iff (e : HilbertBasis ℕ ℂ H) (k : ℕ) (x : H) :
    x ∈ initialClosedSubspace e k ↔ x ∈ initialSubspace e k := by rfl
theorem initialClosedSubspace_mono (e : HilbertBasis ℕ ℂ H) {j k : ℕ} (h : j ≤ k) :
    initialClosedSubspace e j ≤ initialClosedSubspace e k := initialSubspace_mono e h

/-- The closed tail subspace $L_n = \overline{\mathrm{span}}\{e_i : n \le i\}$ bundled as a
`ClosedSubmodule ℂ H`. -/
def tailSubspace (e : HilbertBasis ℕ ℂ H) (n : ℕ) : ClosedSubmodule ℂ H :=
  ⟨(Submodule.span ℂ {e i | (i : ℕ) (_ : n ≤ i)}).topologicalClosure,
    Submodule.isClosed_topologicalClosure _⟩
lemma tailSubspace_def (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    tailSubspace e n =
      ⟨(Submodule.span ℂ {e i | (i : ℕ) (_ : n ≤ i)}).topologicalClosure,
        Submodule.isClosed_topologicalClosure _⟩ := by rfl
theorem basis_mem_tailSubspace (e : HilbertBasis ℕ ℂ H) {i n : ℕ} (hi : n ≤ i) :
    e i ∈ tailSubspace e n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hi, rfl⟩)

private lemma mem_orthogonal_tailSubspace_iff (e : HilbertBasis ℕ ℂ H) (n : ℕ) (x : H) :
    x ∈ (tailSubspace e n)ᗮ ↔ ∀ i, n ≤ i → ⟪e i, x⟫_ℂ = 0 := by
  rw [ClosedSubmodule.mem_orthogonal]
  refine ⟨fun hx i hi ↦ hx (e i) (basis_mem_tailSubspace e hi), fun hx ↦ ?_⟩
  let Z : Set H := {y : H | ⟪y, x⟫_ℂ = 0}
  have hZ : IsClosed Z := isClosed_singleton.preimage (continuous_id.inner continuous_const)
  have hsub : (Submodule.span ℂ {e i | (i : ℕ) (_ : n ≤ i)} : Set H) ⊆ Z := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨i, hi, rfl⟩ := hz; exact hx i hi
    | zero => exact inner_zero_left x
    | add u v _ _ ihu ihv => change ⟪u + v, x⟫_ℂ = 0; rw [inner_add_left, ihu, ihv, add_zero]
    | smul c u _ ihu => change ⟪c • u, x⟫_ℂ = 0; rw [inner_smul_left, ihu, mul_zero]
  exact fun y hy ↦ closure_minimal hsub hZ hy

/-- Orthogonal duality `(tailSubspace e (k + 1))ᗮ = initialClosedSubspace e k`. -/
@[simp, grind =] theorem orthogonal_tailSubspace_succ (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    (tailSubspace e (k + 1))ᗮ = initialClosedSubspace e k := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_orthogonal_tailSubspace_iff, mem_initialClosedSubspace_iff, mem_initialSubspace_iff]
  exact forall_congr' fun i ↦ imp_congr_left Nat.succ_le_iff

end ForwardShiftAndSubspacesPre

/-! ### 4. Backward Weighted Shift $T^\dagger$, Kernels, and Tail Subspace Duality -/

section AdjointAndTailComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Coordinate shift formula for `(forwardWeightedShift e w hw)†`. -/
@[simp, grind =] theorem inner_basis_adjoint_forwardWeightedShift (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (k : ℕ) (x : H) :
    ⟪e k, ((forwardWeightedShift e w hw)†) x⟫_ℂ = (w k : ℂ) * ⟪e (k + 1), x⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right, forwardWeightedShift_basis, inner_smul_left,
    Complex.conj_ofReal]

/-- The backward weighted shift `(forwardWeightedShift e w hw)†` annihilates `e 0`. -/
@[simp, grind =] theorem adjoint_forwardWeightedShift_basis_zero (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) :
    ((forwardWeightedShift e w hw)†) (e 0) = 0 := by
  apply eq_zero_of_forall_inner_basis_eq_zero e; intro k
  rw [inner_basis_adjoint_forwardWeightedShift, orthonormal_iff_ite.mp e.orthonormal (k + 1) 0]
  simp

/-- Action of the backward weighted shift `(forwardWeightedShift e w hw)†` on `e (n + 1)`. -/
@[simp, grind =] theorem adjoint_forwardWeightedShift_basis_succ (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (n : ℕ) :
    ((forwardWeightedShift e w hw)†) (e (n + 1)) = (w n : ℂ) • e n := by
  apply eq_of_forall_inner_basis_eq e
  have horth := orthonormal_iff_ite.mp e.orthonormal
  intro k
  rw [inner_basis_adjoint_forwardWeightedShift, inner_smul_right, horth (k + 1) (n + 1), horth k n]
  by_cases h : k = n <;> simp [h]

/-- Coordinate formula for powers of the backward weighted shift `((T†) ^ m)`. -/
theorem inner_basis_adjoint_forwardWeightedShift_pow (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (k m : ℕ) (x : H) :
    ⟪e k, (((forwardWeightedShift e w hw)†) ^ m) x⟫_ℂ =
      (weightProd w k (k + m) : ℂ) * ⟪e (k + m), x⟫_ℂ := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, inner_basis_adjoint_forwardWeightedShift, ih (k + 1),
      ← mul_assoc, ← Complex.ofReal_mul, Nat.add_right_comm k 1 m,
      ← weightProd_succ_left w (show k < k + m + 1 by omega), Nat.add_assoc]

theorem adjoint_forwardWeightedShift_pow_basis_of_lt (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {m n : ℕ} (h : n < m) :
    (((forwardWeightedShift e w hw)†) ^ m) (e n) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp]
    rcases n with _ | j
    · rw [adjoint_forwardWeightedShift_basis_zero, map_zero]
    · rw [adjoint_forwardWeightedShift_basis_succ, map_smul, ih (by omega), smul_zero]

theorem adjoint_forwardWeightedShift_pow_basis_of_le (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {m n : ℕ} (h : m ≤ n) :
    (((forwardWeightedShift e w hw)†) ^ m) (e n) =
      (weightProd w (n - m) n : ℂ) • e (n - m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rcases n with _ | j
    · omega
    · rw [pow_succ, mul_apply_eq_comp, adjoint_forwardWeightedShift_basis_succ, map_smul,
        ih (by omega), smul_smul, Nat.succ_sub_succ_eq_sub, ← Complex.ofReal_mul, mul_comm (w j),
        ← weightProd_succ_right w (Nat.sub_le j m)]

theorem adjoint_forwardWeightedShift_mem_initialSubspace (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {x : H} (hx : x ∈ initialSubspace e k) :
    ((forwardWeightedShift e w hw)†) x ∈ initialSubspace e k := by
  rw [mem_initialSubspace_iff] at hx ⊢
  intro n hkn; rw [inner_basis_adjoint_forwardWeightedShift, hx (n + 1) (by omega), mul_zero]

theorem initialClosedSubspace_mem_latOp_adjoint (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (k : ℕ) :
    initialClosedSubspace e k ∈ SubspaceLattice.latOp {(forwardWeightedShift e w hw)†} := by
  rw [SubspaceLattice.mem_latOp_iff]; intro B hB x hx
  rw [Set.mem_singleton_iff.mp hB]; exact adjoint_forwardWeightedShift_mem_initialSubspace e hw hx

theorem adjoint_forwardWeightedShift_pow_mem_initialSubspace (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (m : ℕ) {k : ℕ} {x : H} (hx : x ∈ initialSubspace e k) :
    (((forwardWeightedShift e w hw)†) ^ m) x ∈ initialSubspace e k := by
  induction m with
  | zero => simpa using hx
  | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact
      adjoint_forwardWeightedShift_mem_initialSubspace e hw ih

/-- Applying `((T†) ^ m)` (`m ≤ k`) maps `initialSubspace e k` into `initialSubspace e (k - m)`. -/
theorem adjoint_forwardWeightedShift_pow_mem_initialSubspace_sub (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {m k : ℕ} (hmk : m ≤ k) {x : H}
    (hx : x ∈ initialSubspace e k) :
    (((forwardWeightedShift e w hw)†) ^ m) x ∈ initialSubspace e (k - m) := by
  rw [mem_initialSubspace_iff] at hx ⊢
  intro n hn; rw [inner_basis_adjoint_forwardWeightedShift_pow, hx (n + m) (by omega), mul_zero]

theorem adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {k m : ℕ} (hkm : k < m) {x : H}
    (hx : x ∈ initialSubspace e k) :
    (((forwardWeightedShift e w hw)†) ^ m) x = 0 :=
  eq_zero_of_forall_inner_basis_eq_zero e fun n ↦ by
    rw [inner_basis_adjoint_forwardWeightedShift_pow,
      (mem_initialSubspace_iff e k x).mp hx (n + m) (by omega), mul_zero]

/-- Exact kernel characterization: for `1 ≤ m`, `ker ((T†) ^ m) = initialSubspace e (m - 1)`. -/
theorem ker_adjoint_forwardWeightedShift_pow (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {m : ℕ} (hm : 1 ≤ m) :
    LinearMap.ker ((((forwardWeightedShift e w hw)†) ^ m : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      initialSubspace e (m - 1) := by
  ext x; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_initialSubspace_iff]
  refine ⟨fun hx j hj ↦ ?_, fun hx ↦
    adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e hw (by omega)
      ((mem_initialSubspace_iff e (m - 1) x).mpr hx)⟩
  have h0 : ⟪e (j - m), (((forwardWeightedShift e w hw)†) ^ m) x⟫_ℂ = 0 := by
    rw [hx, inner_zero_right]
  rw [inner_basis_adjoint_forwardWeightedShift_pow, show j - m + m = j by omega] at h0
  exact (mul_eq_zero.mp h0).resolve_left
    (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos (j - m) j))

@[simp, grind =] theorem tailSubspace_zero (e : HilbertBasis ℕ ℂ H) : tailSubspace e 0 = ⊤ := by
  rw [← ClosedSubmodule.orthogonal_eq_bot_iff]; refine SetLike.ext fun x ↦ ?_
  rw [ClosedSubmodule.mem_bot, mem_orthogonal_tailSubspace_iff]
  exact ⟨fun h ↦ eq_zero_of_forall_inner_basis_eq_zero e fun i ↦ h i (Nat.zero_le i),
    fun hx i _ ↦ by rw [hx, inner_zero_right]⟩

/-- Orthogonal duality `(initialClosedSubspace e k)ᗮ = tailSubspace e (k + 1)`. -/
@[simp, grind =] theorem orthogonal_initialClosedSubspace (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    (initialClosedSubspace e k)ᗮ = tailSubspace e (k + 1) := by
  rw [← orthogonal_tailSubspace_succ, ClosedSubmodule.orthogonal_orthogonal_eq]

/-- Coordinate characterization of `tailSubspace e n`: `x ∈ L_n ↔ ∀ i < n, ⟪e i, x⟫_ℂ = 0`. -/
theorem mem_tailSubspace_iff (e : HilbertBasis ℕ ℂ H) (n : ℕ) (x : H) :
    x ∈ tailSubspace e n ↔ ∀ i < n, ⟪e i, x⟫_ℂ = 0 := by
  rcases n with _ | k
  · simp
  · rw [← orthogonal_initialClosedSubspace, ClosedSubmodule.mem_orthogonal]
    refine ⟨fun hx i hi ↦ hx (e i) (basis_mem_initialSubspace e (Nat.le_of_lt_succ hi)),
      fun hx y hy ↦ ?_⟩
    rw [← sum_range_inner_eq_of_mem_initialSubspace e hy, sum_inner]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [inner_smul_left, hx i (Finset.mem_range.mp hi), mul_zero]

theorem tailSubspace_antitone (e : HilbertBasis ℕ ℂ H) : Antitone (tailSubspace e) :=
  fun _ n hmn x hx ↦ (mem_tailSubspace_iff e _ x).mpr fun i hi ↦
    (mem_tailSubspace_iff e n x).mp hx i (lt_of_lt_of_le hi hmn)

/-- Every closed tail subspace `tailSubspace e n` belongs to
`latOp {forwardWeightedShift e w hw}`. -/
theorem tailSubspace_mem_latOp (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ} (hw : IsPosBoundedWeight w)
    (n : ℕ) : tailSubspace e n ∈ SubspaceLattice.latOp {forwardWeightedShift e w hw} := by
  rcases n with _ | k
  · rw [tailSubspace_zero]; exact (SubspaceLattice.isSubspaceLattice_latOp _).top_mem
  · rw [← orthogonal_initialClosedSubspace, ← mem_latOp_adjoint_iff]
    exact initialClosedSubspace_mem_latOp_adjoint e hw k

end AdjointAndTailComplete

/-! ### 5. Cyclic Subspaces, Nilpotent Orbit Independence, and Cyclic Nilpotent Splitting -/

section CyclicSemiring

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- The algebraic cyclic submodule $\langle x \rangle_S = \mathrm{span}\{S^k x : k \in \mathbb{N}\}$
generated by `x : V` under a linear endomorphism `S : V →ₗ[K] V`. -/
def cyclicSubmodule (S : V →ₗ[K] V) (x : V) : Submodule K V :=
  Submodule.span K (Set.range fun k : ℕ ↦ (S ^ k) x)
lemma cyclicSubmodule_def (S : V →ₗ[K] V) (x : V) :
    cyclicSubmodule S x = Submodule.span K (Set.range fun k : ℕ ↦ (S ^ k) x) := by rfl
theorem self_mem_cyclicSubmodule (S : V →ₗ[K] V) (x : V) : x ∈ cyclicSubmodule S x :=
  Submodule.subset_span ⟨0, by simp⟩
theorem pow_apply_mem_cyclicSubmodule (S : V →ₗ[K] V) (x : V) (k : ℕ) :
    (S ^ k) x ∈ cyclicSubmodule S x := Submodule.subset_span ⟨k, rfl⟩

theorem apply_mem_cyclicSubmodule (S : V →ₗ[K] V) {x y : V} (hy : y ∈ cyclicSubmodule S x) :
    S y ∈ cyclicSubmodule S x := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    exact Submodule.subset_span ⟨k + 1, by dsimp only; rw [pow_succ', mul_apply_eq_comp]⟩
  | zero => simp
  | add u v _ _ ihu ihv => rw [map_add]; exact add_mem ihu ihv
  | smul c u _ ihu => rw [map_smul]; exact Submodule.smul_mem _ c ihu

theorem cyclicSubmodule_le_of_mem_of_invt {S : V →ₗ[K] V} {M : Submodule K V} {x : V}
    (hx : x ∈ M) (hM : ∀ y ∈ M, S y ∈ M) : cyclicSubmodule S x ≤ M := by
  rw [cyclicSubmodule_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; dsimp only
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hM _ ih

private lemma pow_apply_eq_zero_of_le {S : V →ₗ[K] V} {x : V} {n k : ℕ} (hnk : n ≤ k)
    (hx : (S ^ n) x = 0) : (S ^ k) x = 0 := by
  rw [show k = (k - n) + n by omega, pow_add, mul_apply_eq_comp, hx, map_zero]

/-- When `(S ^ (m + 1)) x = 0`, `cyclicSubmodule S x = span {(S ^ j) x | j ≤ m}`. -/
theorem cyclicSubmodule_eq_span_le_of_pow_succ_eq_zero (S : V →ₗ[K] V) {x : V} {m : ℕ}
    (h0 : (S ^ (m + 1)) x = 0) :
    cyclicSubmodule S x = Submodule.span K {(S ^ j) x | (j : ℕ) (_ : j ≤ m)} := by
  apply le_antisymm
  · rw [cyclicSubmodule_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩; dsimp only
    by_cases hj : j ≤ m
    · exact Submodule.subset_span ⟨j, hj, rfl⟩
    · rw [pow_apply_eq_zero_of_le (n := m + 1) (by omega) h0]; exact zero_mem _
  · exact Submodule.span_mono fun _ ⟨j, _, hjx⟩ ↦ ⟨j, hjx⟩

/-- Predicate expressing that `M` is algebraically cyclic under `S : V →ₗ[K] V`. -/
def IsCyclicSubmodule (S : V →ₗ[K] V) (M : Submodule K V) : Prop :=
  ∃ x ∈ M, cyclicSubmodule S x = M
lemma isCyclicSubmodule_def (S : V →ₗ[K] V) (M : Submodule K V) :
    IsCyclicSubmodule S M = (∃ x ∈ M, cyclicSubmodule S x = M) := by rfl
@[simp, grind =] theorem isCyclicSubmodule_iff (S : V →ₗ[K] V) (M : Submodule K V) :
    IsCyclicSubmodule S M ↔ ∃ x ∈ M, cyclicSubmodule S x = M := by rfl

end CyclicSemiring

section NilpotentLinearAlgebra

/-- If `1 ≤ m`, `(S ^ (m - 1)) x ≠ 0`, and `(S ^ m) x = 0`, then the truncated orbit
`j ↦ (S ^ j) x` (`j : Fin m`) is linearly independent. -/
theorem linearIndependent_pow_of_pow_pred_ne_zero {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (S : V →ₗ[K] V) {x : V} {m : ℕ} (hm : 1 ≤ m)
    (hne : (S ^ (m - 1)) x ≠ 0) (heq : (S ^ m) x = 0) :
    LinearIndependent K (fun j : Fin m ↦ (S ^ (j : ℕ)) x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  suffices ∀ n, ∀ j : Fin m, (j : ℕ) = n → c j = 0 from fun j ↦ this j j rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro j rfl
    have happly : (S ^ (m - 1 - (j : ℕ))) (∑ i : Fin m, c i • (S ^ (i : ℕ)) x) = 0 := by
      rw [hc, map_zero]
    rw [map_sum, Finset.sum_eq_single j] at happly
    · rw [map_smul, ← mul_apply_eq_comp, ← pow_add,
        show m - 1 - (j : ℕ) + (j : ℕ) = m - 1 by omega] at happly
      exact (smul_eq_zero.mp happly).resolve_right hne
    · intro i _ hij; rw [map_smul, ← mul_apply_eq_comp, ← pow_add]
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hgt
      · rw [ih i hlt i rfl, zero_smul]
      · rw [pow_apply_eq_zero_of_le (n := m) (by omega) heq, smul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Set form of `linearIndependent_pow_of_pow_pred_ne_zero` on `{(S ^ j) x | j < m}`. -/
theorem linearIndependent_set_pow_of_pow_pred_ne_zero {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (S : V →ₗ[K] V) {x : V} {m : ℕ} (hm : 1 ≤ m)
    (hne : (S ^ (m - 1)) x ≠ 0) (heq : (S ^ m) x = 0) :
    LinearIndependent K ((↑) : {(S ^ j) x | (j : ℕ) (_ : j < m)} → V) := by
  have hli := linearIndependent_pow_of_pow_pred_ne_zero S hm hne heq
  have hrange : {(S ^ j) x | (j : ℕ) (_ : j < m)} =
      Set.range (fun j : Fin m ↦ (S ^ (j : ℕ)) x) := by
    ext v; exact ⟨fun ⟨j, hj, hjv⟩ ↦ ⟨⟨j, hj⟩, hjv⟩, fun ⟨j, hjv⟩ ↦ ⟨j, j.2, hjv⟩⟩
  rw [hrange]
  exact (linearIndependent_equiv (Equiv.ofInjective _ hli.injective)).mp hli

/-- Every nilpotent linear endomorphism `S` of a finite-dimensional vector space `V` over a field
`K` splits `V` into an internal direct sum of cyclic `S`-invariant subspaces
`span {(S ^ j) (x i) | j ≤ m i}` with `(S ^ (m i)) (x i) ≠ 0`, `(S ^ (m i + 1)) (x i) = 0`, and
`finrank K V = ∑ i, (m i + 1)` (with `1 ≤ k` whenever `V` is nontrivial). -/
theorem exists_directSum_cyclic_of_isNilpotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {S : Module.End K V} (hS : IsNilpotent S) :
    ∃ (k : ℕ) (x : Fin k → V) (m : Fin k → ℕ),
      (Nontrivial V → 1 ≤ k) ∧
      iSupIndep (fun i ↦ Submodule.span K {(S ^ j) (x i) | (j : ℕ) (_ : j ≤ m i)}) ∧
      (⨆ i, Submodule.span K {(S ^ j) (x i) | (j : ℕ) (_ : j ≤ m i)}) = ⊤ ∧
      (∀ i, cyclicSubmodule S (x i) = Submodule.span K {(S ^ j) (x i) | (j : ℕ) (_ : j ≤ m i)}) ∧
      (∀ i, (S ^ (m i)) (x i) ≠ 0 ∧ (S ^ (m i + 1)) (x i) = 0) ∧
      Module.finrank K V = ∑ i : Fin k, (m i + 1) := by
  obtain ⟨ι, hfin, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hS
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let x : Fin (Fintype.card ι) → V := fun i ↦ c.head (σ i)
  let m : Fin (Fintype.card ι) → ℕ := fun i ↦ c.len (σ i) - 1
  have hlen : ∀ i, m i + 1 = c.len (σ i) := fun i ↦ Nat.sub_add_cancel (c.len_pos (σ i))
  have hpow_zero : ∀ i, (S ^ (m i + 1)) (x i) = 0 := fun i ↦ by
    rw [hlen i]; exact c.pow_len_apply_head (σ i)
  have hpow_ne : ∀ i, (S ^ (m i)) (x i) ≠ 0 := fun i ↦ by
    have hlt : m i < c.len (σ i) := by have := hlen i; omega
    rw [← c.basis_apply ⟨σ i, ⟨m i, hlt⟩⟩]; exact c.basis.ne_zero _
  have hset : ∀ i, {(S ^ j) (x i) | (j : ℕ) (_ : j ≤ m i)} =
      c.basis '' {p : Σ a, Fin (c.len a) | p.1 = σ i} := by
    intro i; ext v; refine ⟨fun ⟨j, hj, hjv⟩ ↦ ?_, fun ⟨p, hp, hpv⟩ ↦ ?_⟩
    · have hlt : j < c.len (σ i) := by have := hlen i; omega
      exact ⟨⟨σ i, ⟨j, hlt⟩⟩, rfl, by simpa [c.basis_apply] using hjv⟩
    · rcases p with ⟨a, j⟩; have ha : a = σ i := hp; subst ha
      have hj_le : (j : ℕ) ≤ m i := by have := j.2; have := hlen i; omega
      exact ⟨j, hj_le, by rw [← hpv, c.basis_apply]⟩
  have hindep : iSupIndep
      (fun i ↦ Submodule.span K {(S ^ j) (x i) | (j : ℕ) (_ : j ≤ m i)}) := by
    rw [iSupIndep_def]; intro i
    have hdisj : Disjoint {p : Σ a, Fin (c.len a) | p.1 = σ i}
        {p : Σ a, Fin (c.len a) | p.1 ≠ σ i} :=
      Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hp₂ hp₁
    have hle : (⨆ (i' : Fin (Fintype.card ι)) (_ : i' ≠ i),
        Submodule.span K {(S ^ j) (x i') | (j : ℕ) (_ : j ≤ m i')}) ≤
        Submodule.span K (c.basis '' {p : Σ a, Fin (c.len a) | p.1 ≠ σ i}) :=
      iSup₂_le fun i' hi' ↦ by
        rw [hset i']
        exact Submodule.span_mono (Set.image_mono fun p hp ↦
          show p.1 ≠ σ i by rw [show p.1 = σ i' from hp]; exact σ.injective.ne hi')
    rw [hset i]; exact (c.basis.linearIndependent.disjoint_span_image hdisj).mono_right hle
  have hsup : (⨆ i, Submodule.span K {(S ^ j) (x i) | (j : ℕ) (_ : j ≤ m i)}) = ⊤ := by
    have hunion : (⋃ i, c.basis '' {p : Σ a, Fin (c.len a) | p.1 = σ i}) = Set.range c.basis := by
      ext v; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨_, p, _, hpv⟩ ↦ ⟨p, hpv⟩,
        fun ⟨p, hpv⟩ ↦ ⟨σ.symm p.1, p, (σ.apply_symm_apply p.1).symm, hpv⟩⟩
    simp_rw [hset, ← Submodule.span_iUnion, hunion, c.basis.span_eq]
  have hdim : Module.finrank K V = ∑ i, (m i + 1) := by
    rw [c.finrank_eq_sum_len, ← σ.sum_comp c.len]
    exact Finset.sum_congr rfl fun i _ ↦ (hlen i).symm
  have hk_pos : Nontrivial V → 1 ≤ Fintype.card ι := fun _ ↦ by
    have hpos : 0 < Module.finrank K V := Module.finrank_pos
    rw [hdim] at hpos; by_contra hk0
    have hk0' : Fintype.card ι = 0 := by omega
    have hemp : IsEmpty (Fin (Fintype.card ι)) := by rw [hk0']; infer_instance
    simp at hpos
  exact ⟨Fintype.card ι, x, m, hk_pos, hindep, hsup,
    fun i ↦ cyclicSubmodule_eq_span_le_of_pow_succ_eq_zero S (hpow_zero i),
    fun i ↦ ⟨hpow_ne i, hpow_zero i⟩, hdim⟩

end NilpotentLinearAlgebra

/-! ### 6. Continuous-Linear Cyclic Spans, Nilpotence, Diagonal Scaling $X$, and Splitting -/

section HilbertCyclicPre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma toLinearMap_pow_apply (S : H →L[ℂ] H) (k : ℕ) (x : H) :
    (S.toLinearMap ^ k) x = (S ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl

private lemma restrict_pow_coe {A : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : ∀ x ∈ M, A x ∈ M) (k : ℕ) (v : M) :
    (((A.toLinearMap.restrict hM) ^ k) v : H) = (A ^ k) (v : H) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl

/-- The algebraic cyclic span $\langle x \rangle_S = \mathrm{span}\{S^k x : k \in \mathbb{N}\}$
generated by `x : H` under a continuous linear operator `S : H →L[ℂ] H`. -/
def cyclicSpan (S : H →L[ℂ] H) (x : H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun k : ℕ ↦ (S ^ k) x)
lemma cyclicSpan_def (S : H →L[ℂ] H) (x : H) :
    cyclicSpan S x = Submodule.span ℂ (Set.range fun k : ℕ ↦ (S ^ k) x) := by rfl
theorem cyclicSpan_eq_cyclicSubmodule (S : H →L[ℂ] H) (x : H) :
    cyclicSpan S x = cyclicSubmodule S.toLinearMap x := by
  rw [cyclicSpan_def, cyclicSubmodule_def]; congr 1; ext y; simp_rw [toLinearMap_pow_apply]
theorem self_mem_cyclicSpan (S : H →L[ℂ] H) (x : H) : x ∈ cyclicSpan S x := by
  rw [cyclicSpan_eq_cyclicSubmodule]; exact self_mem_cyclicSubmodule S.toLinearMap x
theorem pow_apply_mem_cyclicSpan (S : H →L[ℂ] H) (x : H) (k : ℕ) : (S ^ k) x ∈ cyclicSpan S x :=
  Submodule.subset_span ⟨k, rfl⟩
theorem apply_mem_cyclicSpan (S : H →L[ℂ] H) {x y : H} (hy : y ∈ cyclicSpan S x) :
    S y ∈ cyclicSpan S x := by
  rw [cyclicSpan_eq_cyclicSubmodule] at hy ⊢; exact apply_mem_cyclicSubmodule S.toLinearMap hy
theorem cyclicSpan_le_of_mem_of_invt {S : H →L[ℂ] H} {M : Submodule ℂ H} {x : H}
    (hx : x ∈ M) (hM : ∀ y ∈ M, S y ∈ M) : cyclicSpan S x ≤ M := by
  rw [cyclicSpan_eq_cyclicSubmodule]; exact cyclicSubmodule_le_of_mem_of_invt hx hM

theorem cyclicSpan_eq_span_le_of_pow_succ_eq_zero (S : H →L[ℂ] H) {x : H} {m : ℕ}
    (h0 : (S ^ (m + 1)) x = 0) :
    cyclicSpan S x = Submodule.span ℂ {(S ^ j) x | (j : ℕ) (_ : j ≤ m)} := by
  rw [cyclicSpan_eq_cyclicSubmodule,
    cyclicSubmodule_eq_span_le_of_pow_succ_eq_zero S.toLinearMap
      (by simpa only [toLinearMap_pow_apply] using h0)]
  congr 1; ext y; simp_rw [toLinearMap_pow_apply]

/-- Continuous-linear specialization of `linearIndependent_pow_of_pow_pred_ne_zero`. -/
theorem linearIndependent_clm_pow_of_pow_pred_ne_zero (S : H →L[ℂ] H) {x : H} {m : ℕ}
    (hm : 1 ≤ m) (hne : (S ^ (m - 1)) x ≠ 0) (heq : (S ^ m) x = 0) :
    LinearIndependent ℂ (fun j : Fin m ↦ (S ^ (j : ℕ)) x) := by
  simpa only [toLinearMap_pow_apply] using
    linearIndependent_pow_of_pow_pred_ne_zero S.toLinearMap hm
      (by simpa only [toLinearMap_pow_apply] using hne)
      (by simpa only [toLinearMap_pow_apply] using heq)

/-- Predicate expressing that `M : Submodule ℂ H` is algebraically cyclic under `S : H →L[ℂ] H`. -/
def IsCyclicSubspace (S : H →L[ℂ] H) (M : Submodule ℂ H) : Prop := ∃ x ∈ M, cyclicSpan S x = M
lemma isCyclicSubspace_def (S : H →L[ℂ] H) (M : Submodule ℂ H) :
    IsCyclicSubspace S M = (∃ x ∈ M, cyclicSpan S x = M) := by rfl
@[simp, grind =] theorem isCyclicSubspace_iff (S : H →L[ℂ] H) (M : Submodule ℂ H) :
    IsCyclicSubspace S M ↔ ∃ x ∈ M, cyclicSpan S x = M := by rfl
theorem isCyclicSubspace_iff_isCyclicSubmodule (S : H →L[ℂ] H) (M : Submodule ℂ H) :
    IsCyclicSubspace S M ↔ IsCyclicSubmodule S.toLinearMap M := by
  simp only [isCyclicSubspace_iff, isCyclicSubmodule_iff, cyclicSpan_eq_cyclicSubmodule]

end HilbertCyclicPre

section WeightScalingLp

private def scaleFactor (w : ℕ → ℝ) (k n : ℕ) : ℝ := if n ≤ k then weightProd w 0 n else 1

private lemma scaleFactor_pos {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (k n : ℕ) :
    0 < scaleFactor w k n := by
  unfold scaleFactor; split_ifs; exacts [weightProd_pos hw.pos 0 n, one_pos]

private lemma exists_bound_scaleFactor (w : ℕ → ℝ) (hw : IsPosBoundedWeight w) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖(scaleFactor w k n : ℂ)‖ ≤ M := by
  let S : Finset ℝ := insert 1 ((Finset.range (k + 1)).image (weightProd w 0))
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.max' hne, le_trans zero_le_one (S.le_max' 1 (Finset.mem_insert_self 1 _)), fun n ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (scaleFactor_pos hw k n).le]
  unfold scaleFactor; split_ifs with hnk
  · exact S.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))))
  · exact S.le_max' 1 (Finset.mem_insert_self 1 _)

private lemma exists_bound_scaleFactor_inv (w : ℕ → ℝ) (hw : IsPosBoundedWeight w) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖(scaleFactor w k n : ℂ)⁻¹‖ ≤ M := by
  let S : Finset ℝ := insert 1 ((Finset.range (k + 1)).image fun n ↦ (weightProd w 0 n)⁻¹)
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.max' hne, le_trans zero_le_one (S.le_max' 1 (Finset.mem_insert_self 1 _)), fun n ↦ ?_⟩
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (scaleFactor_pos hw k n).le]
  unfold scaleFactor; split_ifs with hnk
  · exact S.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))))
  · rw [inv_one]; exact S.le_max' 1 (Finset.mem_insert_self 1 _)

/-- Diagonal weight-scaling continuous linear equivalence on `ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ ↦ ℂ) 2`). -/
noncomputable def weightScalingLpCLE (w : ℕ → ℝ) (hw : IsPosBoundedWeight w) (k : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := by
  let hB := exists_bound_scaleFactor w hw k
  let hBinv := exists_bound_scaleFactor_inv w hw k
  let fwd := diagLp (fun n ↦ (scaleFactor w k n : ℂ)) hB.choose_spec.1 hB.choose_spec.2
  let bwd := diagLp (fun n ↦ (scaleFactor w k n : ℂ)⁻¹) hBinv.choose_spec.1 hBinv.choose_spec.2
  have hne : ∀ n, (scaleFactor w k n : ℂ) ≠ 0 := fun n ↦
    Complex.ofReal_ne_zero.mpr (scaleFactor_pos hw k n).ne'
  have hleft : ∀ c, bwd (fwd c) = c := fun c ↦ by
    ext n; rw [diagLp_apply, diagLp_apply, ← mul_assoc, inv_mul_cancel₀ (hne n), one_mul]
  have hright : ∀ c, fwd (bwd c) = c := fun c ↦ by
    ext n; rw [diagLp_apply, diagLp_apply, ← mul_assoc, mul_inv_cancel₀ (hne n), one_mul]
  exact ContinuousLinearEquiv.equivOfInverse fwd bwd hleft hright

@[simp] theorem weightScalingLpCLE_apply (w : ℕ → ℝ) (hw : IsPosBoundedWeight w) (k n : ℕ)
    (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    weightScalingLpCLE w hw k c n =
      (if n ≤ k then (weightProd w 0 n : ℂ) else 1) * c n := by
  change (scaleFactor w k n : ℂ) * c n = _; unfold scaleFactor; split_ifs <;> simp

end WeightScalingLp

section WeightScalingPre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Global invertible diagonal scaling operator $X : H \simeq_L H$ sending $e_n$ to
$(\prod_{i=0}^{n-1} w_i) e_n$ for $n \le k$ and fixing $e_n$ for $n > k$. -/
noncomputable def weightScalingCLE (e : HilbertBasis ℕ ℂ H) (w : ℕ → ℝ)
    (hw : IsPosBoundedWeight w) (k : ℕ) : H ≃L[ℂ] H :=
  e.repr.toContinuousLinearEquiv.trans
    ((weightScalingLpCLE w hw k).trans e.repr.symm.toContinuousLinearEquiv)

lemma weightScalingCLE_def (e : HilbertBasis ℕ ℂ H) (w : ℕ → ℝ) (hw : IsPosBoundedWeight w)
    (k : ℕ) :
    weightScalingCLE e w hw k =
      e.repr.toContinuousLinearEquiv.trans
        ((weightScalingLpCLE w hw k).trans e.repr.symm.toContinuousLinearEquiv) := by rfl

theorem inner_basis_weightScalingCLE (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (k n : ℕ) (x : H) :
    ⟪e n, weightScalingCLE e w hw k x⟫_ℂ =
      (if n ≤ k then (weightProd w 0 n : ℂ) else 1) * ⟪e n, x⟫_ℂ := by
  rw [← e.repr_apply_apply, ← e.repr_apply_apply]
  change e.repr (e.repr.symm (weightScalingLpCLE w hw k (e.repr x))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply, weightScalingLpCLE_apply]

theorem inner_basis_weightScalingCLE_of_le (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k n : ℕ} (hnk : n ≤ k) (x : H) :
    ⟪e n, weightScalingCLE e w hw k x⟫_ℂ = (weightProd w 0 n : ℂ) * ⟪e n, x⟫_ℂ := by
  rw [inner_basis_weightScalingCLE]; simp [hnk]

theorem inner_basis_weightScalingCLE_of_gt (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k n : ℕ} (hkn : k < n) (x : H) :
    ⟪e n, weightScalingCLE e w hw k x⟫_ℂ = ⟪e n, x⟫_ℂ := by
  rw [inner_basis_weightScalingCLE]; have : ¬ n ≤ k := by omega
  simp [this]

theorem inner_basis_weightScalingCLE_symm (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (k n : ℕ) (x : H) :
    ⟪e n, (weightScalingCLE e w hw k).symm x⟫_ℂ =
      (if n ≤ k then (weightProd w 0 n : ℂ)⁻¹ else 1) * ⟪e n, x⟫_ℂ := by
  have h := inner_basis_weightScalingCLE e hw k n ((weightScalingCLE e w hw k).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  split_ifs at h ⊢ with hnk
  · rw [h, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos 0 n)), one_mul]
  · rw [h, one_mul, one_mul]

theorem inner_basis_weightScalingCLE_symm_of_le (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k n : ℕ} (hnk : n ≤ k) (x : H) :
    ⟪e n, (weightScalingCLE e w hw k).symm x⟫_ℂ = (weightProd w 0 n : ℂ)⁻¹ * ⟪e n, x⟫_ℂ := by
  rw [inner_basis_weightScalingCLE_symm]; simp [hnk]

@[simp, grind =] theorem inner_basis_weightScalingCLE_ne_zero_iff (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (k n : ℕ) (x : H) :
    ⟪e n, weightScalingCLE e w hw k x⟫_ℂ ≠ 0 ↔ ⟪e n, x⟫_ℂ ≠ 0 := by
  rw [inner_basis_weightScalingCLE, mul_ne_zero_iff]; refine and_iff_right ?_
  split_ifs
  · exact Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos 0 n)
  · exact one_ne_zero

@[simp, grind =] theorem inner_basis_weightScalingCLE_symm_ne_zero_iff (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (k n : ℕ) (x : H) :
    ⟪e n, (weightScalingCLE e w hw k).symm x⟫_ℂ ≠ 0 ↔ ⟪e n, x⟫_ℂ ≠ 0 := by
  have h := inner_basis_weightScalingCLE_ne_zero_iff e hw k n ((weightScalingCLE e w hw k).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h; exact h.symm

@[simp, grind =] theorem weightScalingCLE_basis (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (k n : ℕ) :
    weightScalingCLE e w hw k (e n) =
      (if n ≤ k then (weightProd w 0 n : ℂ) else 1) • e n := by
  apply eq_of_forall_inner_basis_eq e; intro m
  rw [inner_basis_weightScalingCLE, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal m n]
  by_cases h : m = n <;> simp [h]

theorem weightScalingCLE_basis_of_le (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k n : ℕ} (hnk : n ≤ k) :
    weightScalingCLE e w hw k (e n) = (weightProd w 0 n : ℂ) • e n := by
  rw [weightScalingCLE_basis]; simp [hnk]

theorem weightScalingCLE_basis_of_gt (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k n : ℕ} (hkn : k < n) :
    weightScalingCLE e w hw k (e n) = e n := by
  rw [weightScalingCLE_basis]; have : ¬ n ≤ k := by omega
  simp [this]

@[simp, grind =] theorem weightScalingCLE_symm_basis (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (k n : ℕ) :
    (weightScalingCLE e w hw k).symm (e n) =
      (if n ≤ k then (weightProd w 0 n : ℂ)⁻¹ else 1) • e n := by
  apply eq_of_forall_inner_basis_eq e; intro m
  rw [inner_basis_weightScalingCLE_symm, inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal m n]
  by_cases h : m = n <;> simp [h]

theorem weightScalingCLE_symm_basis_of_le (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k n : ℕ} (hnk : n ≤ k) :
    (weightScalingCLE e w hw k).symm (e n) = (weightProd w 0 n : ℂ)⁻¹ • e n := by
  rw [weightScalingCLE_symm_basis]; simp [hnk]

@[simp, grind =] theorem weightScalingCLE_mem_initialSubspace_iff (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (k m : ℕ) (x : H) :
    weightScalingCLE e w hw k x ∈ initialSubspace e m ↔ x ∈ initialSubspace e m := by
  simp only [mem_initialSubspace_iff, ← not_ne_iff, inner_basis_weightScalingCLE_ne_zero_iff]

@[simp, grind =] theorem weightScalingCLE_symm_mem_initialSubspace_iff (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) (k m : ℕ) (x : H) :
    (weightScalingCLE e w hw k).symm x ∈ initialSubspace e m ↔ x ∈ initialSubspace e m := by
  simp only [mem_initialSubspace_iff, ← not_ne_iff, inner_basis_weightScalingCLE_symm_ne_zero_iff]

@[simp] theorem map_initialSubspace_weightScalingCLE (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (k m : ℕ) :
    (initialSubspace e m).map (weightScalingCLE e w hw k).toLinearMap = initialSubspace e m := by
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨(weightScalingCLE e w hw k).symm y,
    (weightScalingCLE_symm_mem_initialSubspace_iff e hw k m y).mpr hy,
    ContinuousLinearEquiv.apply_symm_apply _ y⟩⟩
  rw [← hxy]; exact (weightScalingCLE_mem_initialSubspace_iff e hw k m x).mpr hx

theorem map_initialSubspace_weightScalingCLE_symm (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (k m : ℕ) :
    (initialSubspace e m).map (weightScalingCLE e w hw k).symm.toLinearMap =
      initialSubspace e m := by
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨weightScalingCLE e w hw k y,
    (weightScalingCLE_mem_initialSubspace_iff e hw k m y).mpr hy,
    ContinuousLinearEquiv.symm_apply_apply _ y⟩⟩
  rw [← hxy]; exact (weightScalingCLE_symm_mem_initialSubspace_iff e hw k m x).mpr hx

/-- `(weightScalingCLE e w hw k).symm` fixes the span of any subset `e '' s` of basis vectors. -/
theorem map_span_basis_weightScalingCLE_symm (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) (k : ℕ) (s : Set ℕ) :
    (Submodule.span ℂ (e '' s)).map (weightScalingCLE e w hw k).symm.toLinearMap =
      Submodule.span ℂ (e '' s) := by
  rw [Submodule.map_span]; apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    change (weightScalingCLE e w hw k).symm (e n) ∈ _
    rw [weightScalingCLE_symm_basis]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨n, hn, rfl⟩
    have hc : (if n ≤ k then (weightProd w 0 n : ℂ) else 1) •
        (weightScalingCLE e w hw k).symm (e n) = e n := by
      rw [weightScalingCLE_symm_basis, smul_smul]; split_ifs
      · rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos 0 n)), one_smul]
      · simp
    rw [← hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e n, ⟨n, hn, rfl⟩, rfl⟩)

end WeightScalingPre

/-! #### Nilpotence, Intertwining on $M_k$, and Cyclic Direct-Sum Splitting of $(T^\dagger)^n$ -/

section MainTheoremsComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isNilpotent_of_forall_ne_zero_not_hasEigenvalue {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {S : Module.End ℂ V}
    (hno : ∀ μ : ℂ, μ ≠ 0 → ¬ S.HasEigenvalue μ) : IsNilpotent S := by
  have hbot : ∀ μ : ℂ, μ ≠ 0 → S.maxGenEigenspace μ = ⊥ := fun μ hμ ↦ by
    rw [S.maxGenEigenspace_eq_genEigenspace_finrank]
    rcases Nat.eq_zero_or_pos (Module.finrank ℂ V) with h0 | _
    · rw [h0]; exact Module.End.genEigenspace_zero
    · by_contra hne; exact hno μ hμ (Module.End.hasEigenvalue_of_hasGenEigenvalue hne)
  have htop : S.maxGenEigenspace 0 = ⊤ := by
    have hsup := S.iSup_maxGenEigenspace_eq_top
    have hle : (⨆ μ : ℂ, S.maxGenEigenspace μ) ≤ S.maxGenEigenspace 0 :=
      iSup_le fun μ ↦ if hμ : μ = 0 then hμ ▸ le_rfl else (hbot μ hμ).le.trans bot_le
    exact top_le_iff.mp (hsup ▸ hle)
  rw [S.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_zero_nat,
    LinearMap.ker_eq_top] at htop
  exact ⟨Module.finrank ℂ V, htop⟩

/-- If `T = forwardWeightedShift e w hw` is unicellular, `1 ≤ l`, and `M` is a finite-dimensional
subspace invariant under `(T†) ^ l`, then the restriction of `(T†) ^ l` to `M` is nilpotent. -/
theorem isNilpotent_restrict_adjoint_pow_of_isUnicellular {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw)) {l : ℕ} (hl : 1 ≤ l)
    {M : Submodule ℂ H} [FiniteDimensional ℂ M]
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ l) x ∈ M) :
    IsNilpotent (((((forwardWeightedShift e w hw)†) ^ l).toLinearMap).restrict hM) := by
  let B : H →L[ℂ] H := (forwardWeightedShift e w hw)†
  refine isNilpotent_of_forall_ne_zero_not_hasEigenvalue fun μ hμ hEigen ↦ ?_
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hEigen.exists_hasUnifEigenvector
  let v : H := (v₀ : H)
  have hv_ne : v ≠ 0 := Subtype.coe_injective.ne hv₀_ne
  have hv_eig : (B ^ l) v = μ • v :=
    congrArg Subtype.val (Module.End.mem_genEigenspace_one.mp hv₀_mem)
  have hv_pow : ∀ m : ℕ, ((B ^ l) ^ m) v = (μ ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv_eig, smul_smul, ← pow_succ]
  let F : Submodule ℂ H := Submodule.span ℂ (Set.range fun j : Fin l ↦ (B ^ (j : ℕ)) v)
  have hF_fd : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hF_dim : Module.finrank ℂ F ≤ l := by
    let Φ : (Fin l → ℂ) →ₗ[ℂ] H := Fintype.linearCombination ℂ fun j : Fin l ↦ (B ^ (j : ℕ)) v
    have hle := Φ.finrank_range_le
    rw [Fintype.range_linearCombination ℂ (fun j : Fin l ↦ (B ^ (j : ℕ)) v),
      Module.finrank_fin_fun] at hle
    exact hle
  have hvF : v ∈ F := Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩
  have hF_inv : ∀ x ∈ F, B x ∈ F := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy; dsimp only; rw [← mul_apply_eq_comp, ← pow_succ']
      by_cases hj : (j : ℕ) + 1 < l
      · exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, hj⟩, rfl⟩
      · rw [show (j : ℕ) + 1 = l by omega, hv_eig]; exact Submodule.smul_mem F μ hvF
    | zero => simp
    | add y z _ _ ihy ihz => rw [map_add]; exact add_mem ihy ihz
    | smul c y _ ihy => rw [map_smul]; exact Submodule.smul_mem F c ihy
  let F_cl : ClosedSubmodule ℂ H := ⟨F, F.isClosed_of_finiteDimensional⟩
  have hF_lat : F_cl ∈ SubspaceLattice.latOp {B} := by
    rw [SubspaceLattice.mem_latOp_iff]; intro C hC x hx
    rw [Set.mem_singleton_iff.mp hC]; exact hF_inv x hx
  have hMl_lat : initialClosedSubspace e l ∈ SubspaceLattice.latOp {B} :=
    initialClosedSubspace_mem_latOp_adjoint e hw l
  have hnot_le : ¬ (initialClosedSubspace e l ≤ F_cl) := fun hle ↦ by
    have hdim_le : Module.finrank ℂ (initialSubspace e l) ≤ Module.finrank ℂ F :=
      Submodule.finrank_mono hle
    rw [finrank_initialSubspace] at hdim_le; omega
  have hFle : F_cl ≤ initialClosedSubspace e l :=
    (((isUnicellular_adjoint_iff _).mpr huni).total hF_lat hMl_lat).resolve_right hnot_le
  have hkill : (B ^ (l * (l + 1))) v = 0 :=
    adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e hw (by nlinarith) (hFle hvF)
  have hne_kill : (B ^ (l * (l + 1))) v ≠ 0 := by
    rw [pow_mul, hv_pow (l + 1)]; exact smul_ne_zero (pow_ne_zero (l + 1) hμ) hv_ne
  exact hne_kill hkill

/-- Unbundled nilpotence of `(T†) ^ l` on a finite-dimensional invariant subspace `M` when `T` is
unicellular: there exists `n ≥ 1` such that `((T†) ^ (l * n))` vanishes on `M`. -/
theorem exists_pow_adjoint_pow_eq_zero_of_isUnicellular {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw)) {l : ℕ} (hl : 1 ≤ l)
    {M : Submodule ℂ H} [FiniteDimensional ℂ M]
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ l) x ∈ M) :
    ∃ n ≥ 1, ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ (l * n)) x = 0 := by
  obtain ⟨m, hm⟩ := isNilpotent_restrict_adjoint_pow_of_isUnicellular huni hl hM
  refine ⟨max 1 m, le_max_left 1 m, fun x hx ↦ ?_⟩
  have hm' : ((((forwardWeightedShift e w hw)†) ^ l).toLinearMap.restrict hM) ^ max 1 m = 0 := by
    rw [show max 1 m = (max 1 m - m) + m by omega, pow_add, hm, mul_zero]
  have hval := restrict_pow_coe hM (max 1 m) ⟨x, hx⟩
  rw [hm', LinearMap.zero_apply, ZeroMemClass.coe_zero, ← pow_mul] at hval
  exact hval.symm

/-- Every finite-dimensional `(T†) ^ l`-invariant subspace (`1 ≤ l`) for a unicellular forward
weighted shift `T` is contained in `initialSubspace e k` ($M_k$) for some `k : ℕ`. -/
theorem exists_le_initialSubspace_of_isUnicellular {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw)) {l : ℕ} (hl : 1 ≤ l)
    {M : Submodule ℂ H} [FiniteDimensional ℂ M]
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ l) x ∈ M) :
    ∃ k : ℕ, M ≤ initialSubspace e k := by
  obtain ⟨n, hn, hzero⟩ := exists_pow_adjoint_pow_eq_zero_of_isUnicellular huni hl hM
  refine ⟨l * n - 1, fun x hx ↦ ?_⟩
  rw [← ker_adjoint_forwardWeightedShift_pow e hw (Nat.mul_pos hl hn), LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  exact hzero x hx

/-- Intertwining identity on `initialSubspace e k`: for every `x ∈ initialSubspace e k` and
`r : ℕ`, `((T_1†) ^ r) (X x) = X (((T_w†) ^ r) x)`. -/
theorem adjoint_unitWeight_pow_weightScalingCLE (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {x : H} (hx : x ∈ initialSubspace e k) (r : ℕ) :
    (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ r)
        (weightScalingCLE e w hw k x) =
      weightScalingCLE e w hw k ((((forwardWeightedShift e w hw)†) ^ r) x) := by
  apply eq_of_forall_inner_basis_eq e; intro n
  have hxX : weightScalingCLE e w hw k x ∈ initialSubspace e k :=
    (weightScalingCLE_mem_initialSubspace_iff e hw k k x).mpr hx
  by_cases hnk : n ≤ k
  · rw [inner_basis_adjoint_forwardWeightedShift_pow, weightProd_unitWeight, Complex.ofReal_one,
      one_mul, inner_basis_weightScalingCLE_of_le e hw hnk,
      inner_basis_adjoint_forwardWeightedShift_pow, ← mul_assoc, ← Complex.ofReal_mul,
      weightProd_mul_consecutive w (Nat.zero_le n) (Nat.le_add_right n r)]
    by_cases hnr : n + r ≤ k
    · rw [inner_basis_weightScalingCLE_of_le e hw hnr]
    · rw [(mem_initialSubspace_iff e k _).mp hxX (n + r) (by omega),
        (mem_initialSubspace_iff e k x).mp hx (n + r) (by omega), mul_zero]
  · have hLHS : (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ r)
        (weightScalingCLE e w hw k x) ∈ initialSubspace e k :=
      adjoint_forwardWeightedShift_pow_mem_initialSubspace e isPosBoundedWeight_unitWeight r hxX
    have hRHS : weightScalingCLE e w hw k ((((forwardWeightedShift e w hw)†) ^ r) x) ∈
        initialSubspace e k :=
      (weightScalingCLE_mem_initialSubspace_iff e hw k k _).mpr
        (adjoint_forwardWeightedShift_pow_mem_initialSubspace e hw r hx)
    rw [(mem_initialSubspace_iff e k _).mp hLHS n (by omega),
      (mem_initialSubspace_iff e k _).mp hRHS n (by omega)]

/-- Conjugation formula on `initialSubspace e k`:
`X⁻¹ (((T_1†) ^ r) (X x)) = ((T_w†) ^ r) x` for all `x ∈ initialSubspace e k` and `r : ℕ`. -/
theorem weightScalingCLE_conj_adjoint_pow (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {x : H} (hx : x ∈ initialSubspace e k) (r : ℕ) :
    (weightScalingCLE e w hw k).symm
        ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ r)
          (weightScalingCLE e w hw k x)) =
      (((forwardWeightedShift e w hw)†) ^ r) x := by
  rw [adjoint_unitWeight_pow_weightScalingCLE e hw hx r, ContinuousLinearEquiv.symm_apply_apply]

/-- Inverse intertwining formula on `initialSubspace e k`. -/
theorem adjoint_pow_weightScalingCLE_symm (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {y : H} (hy : y ∈ initialSubspace e k) (r : ℕ) :
    (((forwardWeightedShift e w hw)†) ^ r) ((weightScalingCLE e w hw k).symm y) =
      (weightScalingCLE e w hw k).symm
        ((((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ r) y) := by
  have hx : (weightScalingCLE e w hw k).symm y ∈ initialSubspace e k :=
    (weightScalingCLE_symm_mem_initialSubspace_iff e hw k k y).mpr hy
  have h := weightScalingCLE_conj_adjoint_pow e hw hx r
  rw [ContinuousLinearEquiv.apply_symm_apply] at h; exact h.symm

/-- For `M ≤ initialSubspace e k`, `M` is `((T_w†) ^ r)`-invariant iff `M.map X` is
`((T_1†) ^ r)`-invariant. -/
theorem invt_adjoint_pow_iff_map_weightScalingCLE (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {M : Submodule ℂ H} (hMk : M ≤ initialSubspace e k)
    (r : ℕ) :
    (∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ r) x ∈ M) ↔
      ∀ y ∈ M.map (weightScalingCLE e w hw k).toLinearMap,
        (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ r) y ∈
          M.map (weightScalingCLE e w hw k).toLinearMap := by
  refine ⟨fun hM y hy ↦ ?_, fun hXM x hx ↦ ?_⟩
  · rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    change (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ r)
      (weightScalingCLE e w hw k x) ∈ _
    rw [adjoint_unitWeight_pow_weightScalingCLE e hw (hMk hx) r]
    exact Submodule.mem_map_of_mem (hM x hx)
  · have hy : weightScalingCLE e w hw k x ∈ M.map (weightScalingCLE e w hw k).toLinearMap :=
      Submodule.mem_map_of_mem hx
    rcases Submodule.mem_map.mp (hXM _ hy) with ⟨z, hz, hz_eq⟩
    rw [← weightScalingCLE_conj_adjoint_pow e hw (hMk hx) r, ← hz_eq]
    simpa using hz

theorem map_cyclicSpan_weightScalingCLE (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {x : H} (hx : x ∈ initialSubspace e k) (r : ℕ) :
    (cyclicSpan (((forwardWeightedShift e w hw)†) ^ r) x).map
        (weightScalingCLE e w hw k).toLinearMap =
      cyclicSpan (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ r)
        (weightScalingCLE e w hw k x) := by
  rw [cyclicSpan_def, cyclicSpan_def, Submodule.map_span]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩⟩
  · rw [← hj, ← pow_mul, ← pow_mul]
    exact adjoint_unitWeight_pow_weightScalingCLE e hw hx (r * j)
  · rw [← hj, ← pow_mul, ← pow_mul]
    exact (adjoint_unitWeight_pow_weightScalingCLE e hw hx (r * j)).symm

theorem map_cyclicSpan_weightScalingCLE_symm (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {y : H} (hy : y ∈ initialSubspace e k) (r : ℕ) :
    (cyclicSpan (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ r) y).map
        (weightScalingCLE e w hw k).symm.toLinearMap =
      cyclicSpan (((forwardWeightedShift e w hw)†) ^ r)
        ((weightScalingCLE e w hw k).symm y) := by
  rw [cyclicSpan_def, cyclicSpan_def, Submodule.map_span]; congr 1; ext z
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩⟩
  · rw [← hj]; change _ = (weightScalingCLE e w hw k).symm _
    rw [← pow_mul, ← pow_mul]; exact adjoint_pow_weightScalingCLE_symm e hw hy (r * j)
  · rw [← hj]; change (weightScalingCLE e w hw k).symm _ = _
    rw [← pow_mul, ← pow_mul]; exact (adjoint_pow_weightScalingCLE_symm e hw hy (r * j)).symm

/-- For `M ≤ initialSubspace e k`, `M` is cyclic under `((T_w†) ^ r)` if and only if `M.map X` is
cyclic under `((T_1†) ^ r)`. -/
theorem isCyclicSubspace_iff_map_weightScalingCLE (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {k : ℕ} {M : Submodule ℂ H} (hMk : M ≤ initialSubspace e k)
    (r : ℕ) :
    IsCyclicSubspace (((forwardWeightedShift e w hw)†) ^ r) M ↔
      IsCyclicSubspace (((forwardWeightedShift e unitWeight isPosBoundedWeight_unitWeight)†) ^ r)
        (M.map (weightScalingCLE e w hw k).toLinearMap) := by
  refine ⟨fun ⟨x, hxM, hspan⟩ ↦ ⟨weightScalingCLE e w hw k x, Submodule.mem_map_of_mem hxM, ?_⟩,
    fun ⟨y, hyM, hspan⟩ ↦ ?_⟩
  · rw [← map_cyclicSpan_weightScalingCLE e hw (hMk hxM) r, hspan]
  · rcases Submodule.mem_map.mp hyM with ⟨x, hxM, hyx⟩
    have hyx' : weightScalingCLE e w hw k x = y := hyx
    subst hyx'
    refine ⟨x, hxM, ?_⟩
    have hmap := congrArg (Submodule.map (weightScalingCLE e w hw k).symm.toLinearMap) hspan
    have hyk : weightScalingCLE e w hw k x ∈ initialSubspace e k :=
      (weightScalingCLE_mem_initialSubspace_iff e hw k k x).mpr (hMk hxM)
    rw [map_cyclicSpan_weightScalingCLE_symm e hw hyk r, ← Submodule.map_comp] at hmap
    have hcomp : (weightScalingCLE e w hw k).symm.toLinearMap.comp
        (weightScalingCLE e w hw k).toLinearMap = LinearMap.id := by ext z; simp
    simpa [hcomp] using hmap

/-- If `1 ≤ r`, `x ∈ initialSubspace e m`, and `⟪e m, x⟫_ℂ ≠ 0`, then `cyclicSpan ((T†) ^ r) x`
has dimension `m / r + 1` with linearly independent truncated orbit. -/
theorem finrank_cyclicSpan_adjoint_pow_of_mem_initialSubspace (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {r m : ℕ} (hr : 1 ≤ r) {x : H}
    (hx : x ∈ initialSubspace e m) (hne : ⟪e m, x⟫_ℂ ≠ 0) :
    (((forwardWeightedShift e w hw)† ^ r) ^ (m / r)) x ≠ 0 ∧
      (((forwardWeightedShift e w hw)† ^ r) ^ (m / r + 1)) x = 0 ∧
      LinearIndependent ℂ
        (fun j : Fin (m / r + 1) ↦ (((forwardWeightedShift e w hw)† ^ r) ^ (j : ℕ)) x) ∧
      Module.finrank ℂ (cyclicSpan ((forwardWeightedShift e w hw)† ^ r) x) = m / r + 1 := by
  let B : H →L[ℂ] H := (forwardWeightedShift e w hw)†
  have h1 : ((B ^ r) ^ (m / r)) x ≠ 0 := fun h0 ↦ by
    have hinner : ⟪e (m % r), (B ^ (r * (m / r))) x⟫_ℂ = 0 := by rw [pow_mul, h0, inner_zero_right]
    rw [inner_basis_adjoint_forwardWeightedShift_pow, Nat.mod_add_div m r] at hinner
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos (m % r) m)) hne)
      hinner
  have h2 : ((B ^ r) ^ (m / r + 1)) x = 0 := by
    rw [← pow_mul]
    have hlt : m < r * (m / r + 1) := by
      have hmod : m % r < r := Nat.mod_lt m hr
      have hdiv : r * (m / r) + m % r = m := Nat.div_add_mod m r
      rw [Nat.mul_add, Nat.mul_one]; omega
    exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e hw hlt hx
  have hli : LinearIndependent ℂ (fun j : Fin (m / r + 1) ↦ ((B ^ r) ^ (j : ℕ)) x) :=
    linearIndependent_clm_pow_of_pow_pred_ne_zero (B ^ r) (Nat.le_add_left 1 (m / r))
      (by simpa using h1) h2
  have hspan : cyclicSpan (B ^ r) x =
      Submodule.span ℂ (Set.range fun j : Fin (m / r + 1) ↦ ((B ^ r) ^ (j : ℕ)) x) := by
    rw [cyclicSpan_eq_span_le_of_pow_succ_eq_zero (B ^ r) h2]; congr 1; ext y
    exact ⟨fun ⟨j, hj, hjy⟩ ↦ ⟨⟨j, Nat.lt_succ_of_le hj⟩, hjy⟩,
      fun ⟨j, hjy⟩ ↦ ⟨j, Nat.le_of_lt_succ j.2, hjy⟩⟩
  refine ⟨h1, h2, hli, ?_⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- General `M_{k₀}`-bounded cyclic direct-sum decomposition for `((T†) ^ n)` (valid for any
positive bounded weights `w`, including `unitWeight`): every nonzero subspace
`M ≤ initialSubspace e k₀` invariant under `((T†) ^ n)` (`1 ≤ n`) splits into an internal direct
sum of `k` (`1 ≤ k ≤ n`) cyclic `((T†) ^ n)`-invariant subspaces. -/
theorem exists_directSum_cyclic_invt_adjoint_pow_of_le_initialSubspace {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} (hw : IsPosBoundedWeight w) {n k₀ : ℕ} (hn : 1 ≤ n) {M : Submodule ℂ H}
    (hMk₀ : M ≤ initialSubspace e k₀) (hM_ne : M ≠ ⊥)
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ n) x ∈ M) :
    ∃ (k : ℕ), 1 ≤ k ∧ k ≤ n ∧
      ∃ (x : Fin k → H) (m : Fin k → ℕ),
        (∀ i, x i ∈ M) ∧
        iSupIndep (fun i ↦ cyclicSpan (((forwardWeightedShift e w hw)†) ^ n) (x i)) ∧
        (⨆ i, cyclicSpan (((forwardWeightedShift e w hw)†) ^ n) (x i)) = M ∧
        (∀ i, cyclicSpan (((forwardWeightedShift e w hw)†) ^ n) (x i) =
          Submodule.span ℂ
            {((((forwardWeightedShift e w hw)†) ^ n) ^ j) (x i) | (j : ℕ) (_ : j ≤ m i)}) ∧
        (∀ i, ((((forwardWeightedShift e w hw)†) ^ n) ^ (m i)) (x i) ≠ 0 ∧
          ((((forwardWeightedShift e w hw)†) ^ n) ^ (m i + 1)) (x i) = 0) ∧
        Module.finrank ℂ M = ∑ i : Fin k, (m i + 1) := by
  let A : H →L[ℂ] H := ((forwardWeightedShift e w hw)†) ^ n
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMk₀
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM_ne
  let S : Module.End ℂ M := A.toLinearMap.restrict hM
  have hSnil : IsNilpotent S := by
    refine ⟨k₀ + 1, LinearMap.ext fun v ↦ Subtype.ext ?_⟩
    rw [restrict_pow_coe hM (k₀ + 1) v, LinearMap.zero_apply, ZeroMemClass.coe_zero, ← pow_mul]
    exact adjoint_forwardWeightedShift_pow_eq_zero_of_mem_initialSubspace e hw
      (by nlinarith) (hMk₀ v.2)
  obtain ⟨k, x₀, m, hk_pos, hindep₀, hsup₀, hcyc₀, hpow₀, hdim₀⟩ :=
    exists_directSum_cyclic_of_isNilpotent hSnil
  have hk1 : 1 ≤ k := hk_pos inferInstance
  let x : Fin k → H := fun i ↦ (x₀ i : H)
  have hpow_eq : ∀ i j, ((S ^ j) (x₀ i) : H) = (A ^ j) (x i) := fun i j ↦
    restrict_pow_coe hM j (x₀ i)
  have hmap_cyc : ∀ i, (cyclicSubmodule S (x₀ i)).map M.subtype = cyclicSpan A (x i) := by
    intro i; rw [cyclicSubmodule_def, cyclicSpan_def, Submodule.map_span]; congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Submodule.coe_subtype, hpow_eq]
  have hmap_span : ∀ i,
      (Submodule.span ℂ {(S ^ j) (x₀ i) | (j : ℕ) (_ : j ≤ m i)}).map M.subtype =
        Submodule.span ℂ {(A ^ j) (x i) | (j : ℕ) (_ : j ≤ m i)} := by
    intro i; rw [Submodule.map_span]; congr 1; ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype]
    exact ⟨fun ⟨z, ⟨j, hj, hjz⟩, hzy⟩ ↦ ⟨j, hj, by rw [← hzy, ← hjz, hpow_eq]⟩,
      fun ⟨j, hj, hjy⟩ ↦ ⟨(S ^ j) (x₀ i), ⟨j, hj, rfl⟩, by rw [← hjy, hpow_eq]⟩⟩
  have hcyc : ∀ i, cyclicSpan A (x i) =
      Submodule.span ℂ {(A ^ j) (x i) | (j : ℕ) (_ : j ≤ m i)} := fun i ↦ by
    rw [← hmap_cyc i, hcyc₀ i, hmap_span i]
  have hindep : iSupIndep (fun i ↦ cyclicSpan A (x i)) := by
    have hmap_indep : iSupIndep (fun i ↦
        (Submodule.span ℂ {(S ^ j) (x₀ i) | (j : ℕ) (_ : j ≤ m i)}).map M.subtype) := by
      rw [iSupIndep_def] at hindep₀ ⊢; intro i
      simp_rw [← Submodule.map_iSup, disjoint_iff,
        ← Submodule.map_inf M.subtype M.injective_subtype, (hindep₀ i).eq_bot, Submodule.map_bot]
    simpa only [← hcyc₀, hmap_cyc] using hmap_indep
  have hsup : (⨆ i, cyclicSpan A (x i)) = M := by
    simp_rw [← hmap_cyc, hcyc₀, ← Submodule.map_iSup, hsup₀, Submodule.map_subtype_top]
  have hpow : ∀ i, (A ^ (m i)) (x i) ≠ 0 ∧ (A ^ (m i + 1)) (x i) = 0 := fun i ↦
    ⟨by rw [← hpow_eq i (m i)]; exact Subtype.coe_injective.ne (hpow₀ i).1,
     by rw [← hpow_eq i (m i + 1), (hpow₀ i).2, ZeroMemClass.coe_zero]⟩
  have hkn : k ≤ n := by
    let u : Fin k → H := fun i ↦ (A ^ (m i)) (x i)
    have hu_li : LinearIndependent ℂ u := hindep.linearIndependent _
      (fun i ↦ pow_apply_mem_cyclicSpan A (x i) (m i)) (fun i ↦ (hpow i).1)
    have hu_ker : ∀ i, u i ∈ initialSubspace e (n - 1) := fun i ↦ by
      rw [← ker_adjoint_forwardWeightedShift_pow e hw hn, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe]
      change A ((A ^ (m i)) (x i)) = 0
      rw [← mul_apply_eq_comp, ← pow_succ', (hpow i).2]
    let u' : Fin k → initialSubspace e (n - 1) := fun i ↦ ⟨u i, hu_ker i⟩
    have hu'_li : LinearIndependent ℂ u' :=
      LinearIndependent.of_comp (initialSubspace e (n - 1)).subtype hu_li
    have hcard := hu'_li.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_initialSubspace, show n - 1 + 1 = n by omega] at hcard
    exact hcard
  exact ⟨k, hk1, hkn, x, m, fun i ↦ (x₀ i).2, hindep, hsup, hcyc, hpow, hdim₀⟩

/-- If `T = forwardWeightedShift e w hw` is unicellular, `1 ≤ n`, and `M` is a nonzero
finite-dimensional subspace invariant under `(T†) ^ n`, then `M` splits into an internal direct sum
of `k` (`1 ≤ k ≤ n`) cyclic `(T†) ^ n`-invariant subspaces. -/
theorem exists_directSum_cyclic_invt_adjoint_pow {e : HilbertBasis ℕ ℂ H}
    {w : ℕ → ℝ} {hw : IsPosBoundedWeight w}
    (huni : IsUnicellular (forwardWeightedShift e w hw)) {n : ℕ} (hn : 1 ≤ n)
    {M : Submodule ℂ H} [FiniteDimensional ℂ M] (hM_ne : M ≠ ⊥)
    (hM : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ n) x ∈ M) :
    ∃ (k : ℕ), 1 ≤ k ∧ k ≤ n ∧
      ∃ (x : Fin k → H) (m : Fin k → ℕ),
        (∀ i, x i ∈ M) ∧
        iSupIndep (fun i ↦ cyclicSpan (((forwardWeightedShift e w hw)†) ^ n) (x i)) ∧
        (⨆ i, cyclicSpan (((forwardWeightedShift e w hw)†) ^ n) (x i)) = M ∧
        (∀ i, cyclicSpan (((forwardWeightedShift e w hw)†) ^ n) (x i) =
          Submodule.span ℂ
            {((((forwardWeightedShift e w hw)†) ^ n) ^ j) (x i) | (j : ℕ) (_ : j ≤ m i)}) ∧
        (∀ i, ((((forwardWeightedShift e w hw)†) ^ n) ^ (m i)) (x i) ≠ 0 ∧
          ((((forwardWeightedShift e w hw)†) ^ n) ^ (m i + 1)) (x i) = 0) ∧
        Module.finrank ℂ M = ∑ i : Fin k, (m i + 1) := by
  obtain ⟨k₀, hk₀⟩ := exists_le_initialSubspace_of_isUnicellular huni hn hM
  exact exists_directSum_cyclic_invt_adjoint_pow_of_le_initialSubspace hw hn hk₀ hM_ne hM

end MainTheoremsComplete

end Papers.arxiv_2205_00252
