module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Wang, Peng Chen, Mert Pilanci, Wuchen
   Li, "Optimal Neural Network Approximation of Wasserstein Gradient Direction via Convex
   Optimization", arXiv:2205.13098 (v1), https://arxiv.org/abs/2205.13098. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13098.Defs

import PaperLib.Optimization.Conic.FinitelyGenerated
import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_13098.VariationalAndPrimalDual

/-!
# Relaxed Dual and Bi-Dual SDPs (`arXiv:2205.13098v1`)

Trust-region SDP duality, sharply repaired relaxed dual lower bounds, relaxed bi-dual strong
duality under Slater strict feasibility, regularization threshold characterizations, and CNWD
algorithm step invariants for `arXiv:2205.13098v1`
(`arxiv.tex`) under standard Lean axioms.

## Main declarations

- `isSymm_signDiag`, `isSymm_strictSignDiag`, `arrangementFinset_nonempty_of_pos`,
  `strictArrangementFinset_nonempty`;
- `trustRegion_weak_duality`, `cornerMat_isTrustRegionSDPFeasible`,
  `exists_trustRegion_dualSlater`, `lem_SDP_d_strong_duality`, `lem_SDP_d_lower_bound_iff`;
- `dualConstraintTerm_right_eq_dotProduct`, `dualConstraintTerm_left_eq_dotProduct`,
  `nonneg_of_isRelaxedDualFeasible`, `prop_dual_relax_right`, `prop_dual_relax_strict`,
  `prop_dual_relax_lower_bound_right`, `prop_dual_relax_lower_bound_strict`;
- `inner_adjointDualQuad`, `relaxedBidualObj_sub_dualObj`, `prop_bidual_weak_duality`,
  `eq_neg_sub_of_dualObj_eq_relaxedBidualObj`, `prop_bidual_strong_duality`,
  `prop_bidual_optimal_kkt`, `hasRelaxedDualSlater_arrangementFinset_of_large_beta`,
  `hasRelaxedDualSlater_strictArrangementFinset_of_large_beta`;
- `regLowerThreshold_nonneg`, `hasRelaxedDualSlater_of_gt_regLowerThreshold`,
  `bidual_strong_duality_of_gt_regLowerThreshold`, `regUpperThreshold_nonneg`,
  `regLowerThreshold_le_regUpperThreshold`, `dualOpt_fixed_of_gt_regUpperThreshold`,
  `cnwdStep_some_eq`, `cnwdStep_none_fixed`, `cnwdStep_beta_decay_of_some`,
  `cnwdStep_beta_inflate_of_none`.

## Source correspondence

- , ,  (`arxiv.tex:1049-1070`)
- , ,
  (`arxiv.tex:504-534, 1017-1118`)
- ,  (`arxiv.tex:538-549, 1120-1138`)
-  (`arxiv.tex:678-696`),  (`arxiv.tex:898-932`)

## Formalization notes

See `Papers/arxiv_2205_13098/README.md` (`## Formalization Notes`) for all four verified
statement discrepancies and their sharp repairs proved here: `\ref{prop:dual_relax}`
(`prop_dual_relax_right` / `prop_dual_relax_strict`), unconditional Slater in
`\ref{prop:bidual}` (explicit `HasRelaxedDualSlater` / `2 * N + 2 < βTilde` /
`regLowerThreshold < βTilde` conditions), and the negated upper threshold `-Y` in `\ref{app:reg}`.
-/
public section
namespace Papers.arxiv_2205_13098
open Matrix (SymmFrobenius fromBlocks toBlocks₁₁ toBlocks₂₂ fromBlocks_apply₁₁ symmTraceInner
  symmTraceInner_add_left symmTraceInner_add_right symmTraceInner_sub_left symmTraceInner_sub_right
  symmTraceInner_neg_left symmTraceInner_smul_left symmTraceInner_smul_right symmTraceInner_sum_left
  symmTraceInner_comm symmTraceInner_zero_left)
open Matrix.SymmFrobenius (ofIsSymm toMatrix_ofIsSymm inner_eq_symmTraceInner)
open Optimization (homogenizeGram homogenizeQuadMatrix SymmSDP posSemidef_homogenizeGram
  homogenizeGram_corner trace_homogenizeQuadMatrix_mul_homogenizeGram)
open Filter (Tendsto Eventually atTop)
open Finset (sum_congr sum_add_distrib sum_sub_distrib sum_neg_distrib sum_nonneg sum_le_sum mul_sum
  sum_mul sum_comm single_le_sum mem_univ)
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

section BasicHelpers
private abbrev MatNN (N : ℕ) := Matrix (Fin N) (Fin N) ℝ
private abbrev MatNd (N d : ℕ) := Matrix (Fin N) (Fin d) ℝ
private abbrev Matdd (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev MatD (d : ℕ) := Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ
private abbrev SF (d : ℕ) := SymmFrobenius (Fin d ⊕ Unit)
/-- Any `signDiag X w` matrix is symmetric. -/
theorem isSymm_signDiag {d N : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (w : Fin d → ℝ) :
    (signDiag X w).IsSymm := by rw [signDiag_def]; exact Matrix.diagonal_transpose _
/-- Any `strictSignDiag X w` matrix is symmetric. -/
theorem isSymm_strictSignDiag {d N : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (w : Fin d → ℝ) :
    (strictSignDiag X w).IsSymm := by rw [strictSignDiag_def]; exact Matrix.diagonal_transpose _
/-- Every matrix in `arrangementFinset X` is symmetric. -/
theorem isSymm_of_mem_arrangementFinset {d N : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hD : D ∈ arrangementFinset X) : D.IsSymm :=
  let ⟨w, _, h⟩ := isSignDiag_iff.mp (mem_arrangementFinset_iff.mp hD); h ▸ isSymm_signDiag X w
/-- Every matrix in `strictArrangementFinset X` is symmetric. -/
theorem isSymm_of_mem_strictArrangementFinset {d N : ℕ} {X : Matrix (Fin N) (Fin d) ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hD : D ∈ strictArrangementFinset X) : D.IsSymm :=
  let ⟨w, h⟩ := isStrictSignDiag_iff.mp (mem_strictArrangementFinset_iff.mp hD)
  h ▸ isSymm_strictSignDiag X w
/-- When `0 < d`, `arrangementFinset X` is nonempty. -/
theorem arrangementFinset_nonempty_of_pos {d N : ℕ} (hd : 0 < d) (X : Matrix (Fin N) (Fin d) ℝ) :
    (arrangementFinset X).Nonempty := ⟨signDiag X fun _ ↦ 1,
  mem_arrangementFinset_iff.mpr (isSignDiag_iff.mpr
    ⟨_, fun h ↦ one_ne_zero (congrFun h ⟨0, hd⟩), rfl⟩)⟩
/-- `strictArrangementFinset X` is always nonempty. -/
theorem strictArrangementFinset_nonempty {d N : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) :
    (strictArrangementFinset X).Nonempty :=
  ⟨strictSignDiag X 0, mem_strictArrangementFinset_iff.mpr (isStrictSignDiag_iff.mpr ⟨0, rfl⟩)⟩
private lemma psdSymm {ι : Type*} {M : Matrix ι ι ℝ} (h : M.PosSemidef) : M.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp h.isHermitian
private lemma liftBlock_add {d : ℕ} (A B : Matdd d) :
    liftBlock (A + B) = liftBlock A + liftBlock B := by ext (i | i) (j | j) <;> simp
private lemma liftBlock_neg {d : ℕ} (A : Matdd d) :
    liftBlock (-A) = -liftBlock A := by ext (i | i) (j | j) <;> simp
private lemma liftBlock_smul {d : ℕ} (c : ℝ) (A : Matdd d) :
    liftBlock (c • A) = c • liftBlock A := by ext (i | i) (j | j) <;> simp
private lemma isSymm_fromBlocks_diag {α β : Type*} {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (fromBlocks A 0 0 B).IsSymm := by
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hA.eq, hB.eq]; simp
private lemma isSymm_liftBlock {d : ℕ} {M : Matdd d} (hM : M.IsSymm) : (liftBlock M).IsSymm := by
  rw [liftBlock_def]; exact isSymm_fromBlocks_diag hM Matrix.transpose_zero
private lemma isSymm_cornerMat (d : ℕ) : (cornerMat d).IsSymm := psdSymm (posSemidef_cornerMat d)
private lemma symmTraceInner_cornerMat_left {d : ℕ} (Z : MatD d) :
    symmTraceInner (cornerMat d) Z = Z (.inr ()) (.inr ()) := by
  rw [Matrix.symmTraceInner_def, Matrix.trace]; simp [Matrix.mul_apply, Fintype.sum_sum_type]
private lemma symmTraceInner_cornerMat_right {d : ℕ} (Z : MatD d) :
    symmTraceInner Z (cornerMat d) = Z (.inr ()) (.inr ()) :=
  (symmTraceInner_comm Z _).trans (symmTraceInner_cornerMat_left Z)
private lemma symmTraceInner_liftBlock_homogenizeGram {d : ℕ} (M : Matdd d) (q : Fin d → ℝ) :
    symmTraceInner (liftBlock M) (homogenizeGram q) = q ⬝ᵥ (M *ᵥ q) := by
  rw [Matrix.symmTraceInner_def, show liftBlock M = homogenizeQuadMatrix M 0 0 by
    ext (i | i) (j | j) <;> simp, trace_homogenizeQuadMatrix_mul_homogenizeGram]; simp
private lemma symmTraceInner_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    symmTraceInner (fromBlocks A 0 0 B) M =
      symmTraceInner A M.toBlocks₁₁ + symmTraceInner B M.toBlocks₂₂ := by
  simp [Matrix.symmTraceInner_def, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type,
    toBlocks₁₁, toBlocks₂₂]
private lemma norm_sq_add_three {m n : Type*} [Fintype m] [Fintype n] (Z Y Lam : Matrix m n ℝ) :
    (1 / 2 : ℝ) * ‖Z + Y + Lam‖ ^ 2 = (1 / 2 : ℝ) * ‖Z + Y‖ ^ 2 - (1 / 2 : ℝ) * ‖Y‖ ^ 2 +
      (1 / 2 : ℝ) * ‖Lam + Y‖ ^ 2 + ⟪Lam, Z⟫_ℝ := by
  rw [norm_add_sq_real (Z + Y) Lam, norm_add_sq_real Z Y, norm_add_sq_real Lam Y,
    inner_add_left Z Y Lam, real_inner_comm Lam Z, real_inner_comm Lam Y]
  ring
private lemma posSemidef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β] {A : Matrix α α ℝ}
    {B : Matrix β β ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  refine .of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_fromBlocks_diag (psdSymm hA) (psdSymm hB))) fun v ↦ by
    simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type] using add_nonneg
      (hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl)) (hB.dotProduct_mulVec_nonneg (v ∘ Sum.inr))
private lemma posDef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β] {A : Matrix α α ℝ}
    {B : Matrix β β ℝ} (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  refine .of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_fromBlocks_diag (psdSymm hA.posSemidef) (psdSymm hB.posSemidef))) fun v hv ↦ ?_
  rw [show star v ⬝ᵥ (fromBlocks A 0 0 B *ᵥ v) = (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) +
    (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) by simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]]
  by_cases h1 : v ∘ Sum.inl = 0
  · have h2 : v ∘ Sum.inr ≠ 0 := fun h2 ↦ hv <| funext <| Sum.rec (congrFun h1) (congrFun h2)
    exact add_pos_of_nonneg_of_pos (by simp [h1]) (by simpa using hB.dotProduct_mulVec_pos h2)
  · exact add_pos_of_pos_of_nonneg (by simpa using hA.dotProduct_mulVec_pos h1)
      (by simpa using hB.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr))
private lemma posSemidef_abs_apply_le {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (a b : ι) : |A a b| ≤ (A a a + A b b) / 2 := by
  have := Fintype.ofFinite ι; classical
  have hxy x y : (Pi.single x (1 : ℝ) : ι → ℝ) ⬝ᵥ (A *ᵥ Pi.single y 1) = A x y := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hp := hA.dotProduct_mulVec_nonneg (Pi.single a 1 + Pi.single b 1)
  have hm := hA.dotProduct_mulVec_nonneg (Pi.single a 1 - Pi.single b 1)
  simp only [star_trivial, dotProduct_add, dotProduct_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
    add_dotProduct, sub_dotProduct, hxy] at hp hm
  exact abs_le.mpr ⟨by linarith [(psdSymm hA).apply a b], by linarith [(psdSymm hA).apply a b]⟩
private lemma posDef_block_of_quad_lower {ι : Type*} [Fintype ι]
    {M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hMs : M.IsSymm) {b : ℝ}
    (hb : 2 * (∑ i : ι, M (.inl i) (.inr ()) ^ 2) < b)
    (h11 : ∀ u : ι → ℝ, ∑ i, u i ^ 2 ≤ ∑ i, ∑ j, u i * M (.inl i) (.inl j) * u j)
    (h22 : b ≤ M (.inr ()) (.inr ())) : M.PosDef := by
  refine .of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hMs) fun v hv ↦ ?_
  let u i := v (.inl i); let t := v (.inr ()); let c i := M (.inl i) (.inr ())
  have h23 i : M (.inr ()) (.inl i) = c i := hMs.apply (.inl i) (.inr ())
  have hq : star v ⬝ᵥ (M *ᵥ v) = (∑ i, ∑ j, u i * M (.inl i) (.inl j) * u j) +
      (∑ i, 2 * t * c i * u i) + M (.inr ()) (.inr ()) * t ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, h23, mul_add, sum_add_distrib, mul_sum,
      ← mul_assoc]
    have h0 : (∑ i : ι, ∑ j : ι, v (.inl i) * M (.inl i) (.inl j) * v (.inl j)) =
        ∑ i, ∑ j, u i * M (.inl i) (.inl j) * u j := rfl
    have h1 : (∑ i : ι, v (.inl i) * M (.inl i) (.inr ()) * v (.inr ())) +
        ∑ i : ι, v (.inr ()) * c i * v (.inl i) = ∑ i : ι, 2 * t * c i * u i := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by dsimp [u, t, c]; ring
    have h2 : v (.inr ()) * M (.inr ()) (.inr ()) * v (.inr ()) =
        M (.inr ()) (.inr ()) * t ^ 2 := by dsimp [t]; ring
    linarith
  have hsq : 0 ≤ (∑ i : ι, u i ^ 2) / 2 + (∑ i : ι, 2 * t * c i * u i) +
      (2 * ∑ i : ι, c i ^ 2) * t ^ 2 := by
    have h0 : 0 ≤ ∑ i : ι, (u i ^ 2 / 2 + 2 * t * c i * u i + 2 * c i ^ 2 * t ^ 2) :=
      sum_nonneg fun i _ ↦ by linarith [sq_nonneg (u i + 2 * t * c i)]
    simpa only [sum_add_distrib, ← Finset.sum_div, ← mul_sum, ← sum_mul] using h0
  have h2t : b * t ^ 2 ≤ M (.inr ()) (.inr ()) * t ^ 2 :=
    mul_le_mul_of_nonneg_right h22 (sq_nonneg t)
  have hb' : 0 < b - 2 * ∑ i : ι, c i ^ 2 := sub_pos.mpr hb
  have hdiff : (b - 2 * ∑ i : ι, c i ^ 2) * t ^ 2 =
      b * t ^ 2 - (2 * ∑ i : ι, c i ^ 2) * t ^ 2 := by ring
  have hlower : (∑ i : ι, u i ^ 2) / 2 + (b - 2 * ∑ i : ι, c i ^ 2) * t ^ 2 ≤
      star v ⬝ᵥ (M *ᵥ v) := by linarith [h11 u]
  obtain ⟨i₀ | ⟨⟩, hx⟩ := Function.ne_iff.mp hv <;> simp only [Pi.zero_apply] at hx
  · have hu : 0 < ∑ i : ι, u i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ sq_nonneg (u i)) ⟨i₀, mem_univ i₀, sq_pos_of_ne_zero hx⟩
    linarith [mul_nonneg hb'.le (sq_nonneg t)]
  · have hu : 0 ≤ ∑ i : ι, u i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (u i)
    linarith [mul_pos hb' (sq_pos_of_ne_zero hx)]
end BasicHelpers

section TrustRegionSDP
private lemma liftBlock_weak_duality {d N : ℕ} {D : MatNN N} {X : MatNd N d} {A : Matdd d}
    {Z : MatD d} {r : Option (Fin N) → ℝ} {γ : ℝ} (hZ : IsTrustRegionSDPFeasible D X Z)
    (hr : ∀ k, 0 ≤ r k) (hpsd : (liftBlock A + (∑ k : Option (Fin N),
      r k • trustRegionConstraintBlock D X k) + γ • cornerMat d).PosSemidef) :
    -γ ≤ symmTraceInner (liftBlock A) Z := by
  rw [isTrustRegionSDPFeasible_iff] at hZ
  have htr := hpsd.symmTraceInner_nonneg hZ.1
  rw [symmTraceInner_add_left, symmTraceInner_add_left, symmTraceInner_sum_left,
    symmTraceInner_smul_left, symmTraceInner_cornerMat_left, hZ.2.1, mul_one] at htr
  linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ (symmTraceInner_smul_left (r k)
    (trustRegionConstraintBlock D X k) Z).symm ▸ mul_nonpos_of_nonneg_of_nonpos (hr k) (hZ.2.2 k)]
/-- Unconditional weak duality between `(sdp:dual)` and `(sdp:bidual)`. -/
theorem trustRegion_weak_duality {d N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    {X Lam : Matrix (Fin N) (Fin d) ℝ} {Z : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ}
    {r : Option (Fin N) → ℝ} {γ : ℝ} (hZ : IsTrustRegionSDPFeasible D X Z)
    (hDual : IsTrustRegionDualFeasible D X Lam r γ) :
    trustRegionDualObj γ ≤ trustRegionSDPObj D X Lam Z := by
  rw [isTrustRegionDualFeasible_iff] at hDual
  simpa [trustRegionDualObj_def, trustRegionSDPObj_def, homogDualQuadMat_def, homogBiasQuadMat_def,
    ← liftBlock_add] using liftBlock_weak_duality hZ hDual.1
      (by simpa [homogDualQuadMat_def, homogBiasQuadMat_def, liftBlock_add] using hDual.2)
/-- The corner matrix `cornerMat d` is unconditionally feasible for `(sdp:dual)`. -/
theorem cornerMat_isTrustRegionSDPFeasible (d : ℕ) {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) : IsTrustRegionSDPFeasible D X (cornerMat d) :=
  isTrustRegionSDPFeasible_iff.mpr ⟨posSemidef_cornerMat d, cornerMat_inr_inr d () (),
    fun k ↦ by cases k <;> simp [trustRegionConstraintBlock_none, trustRegionConstraintBlock_some,
      symmTraceInner_cornerMat_right, normBoundBlock_def, signBoundBlock_def]⟩
/-- The trust-region primal SDP objective vanishes at `cornerMat d`. -/
theorem trustRegionSDPObj_cornerMat {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) : trustRegionSDPObj D X Lam (cornerMat d) = 0 := by
  rw [trustRegionSDPObj_def, homogDualQuadMat_def, homogBiasQuadMat_def, symmTraceInner_add_left,
    symmTraceInner_cornerMat_right, symmTraceInner_cornerMat_right]; simp
private lemma exists_liftBlock_dualSlater {d N : ℕ} {A : Matdd d} (hA : A.IsSymm)
    (D : MatNN N) (X : MatNd N d) : ∃ (r : Option (Fin N) → ℝ) (γ : ℝ),
    (∀ k : Option (Fin N), 0 < r k) ∧ (liftBlock A +
      (∑ k : Option (Fin N), r k • trustRegionConstraintBlock D X k) + γ • cornerMat d).PosDef := by
  let M₀ := liftBlock A + ∑ n : Fin N, (1 : ℝ) • signBoundBlock D X n
  have hM₀ : M₀.IsSymm := (isSymm_liftBlock hA).add (by
    rw [Matrix.IsSymm, Matrix.transpose_sum]; exact sum_congr rfl fun n _ ↦ by
      rw [Matrix.transpose_smul, (isSymm_signBoundBlock D X n).eq])
  let R₀ : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, |M₀ (.inl i) (.inl j)|
  let γ : ℝ := R₀ + 1 - M₀ (.inr ()) (.inr ()) + 2 * ∑ i, M₀ (.inl i) (.inr ()) ^ 2
  let r : Option (Fin N) → ℝ | none => R₀ | some _ => 1
  let M := M₀ + R₀ • normBoundBlock d + γ • cornerMat d
  have hMs : M.IsSymm :=
    (hM₀.add ((isSymm_normBoundBlock d).smul R₀)).add ((isSymm_cornerMat d).smul γ)
  have hM11 (u : Fin d → ℝ) : ∑ i, u i ^ 2 ≤ ∑ i, ∑ j, u i * M (.inl i) (.inl j) * u j := by
    have hbd : -(∑ i, ∑ j, |M₀ (.inl i) (.inl j)|) * ∑ k, u k ^ 2 ≤
        ∑ i, ∑ j, u i * M₀ (.inl i) (.inl j) * u j := by
      simp_rw [neg_mul, sum_mul, ← sum_neg_distrib]
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      have hi := single_le_sum (fun m _ ↦ sq_nonneg (u m)) (mem_univ i)
      have hj := single_le_sum (fun m _ ↦ sq_nonneg (u m)) (mem_univ j)
      rcases abs_cases (M₀ (.inl i) (.inl j)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        [rw [h]; rw [h]] <;> nlinarith [sq_nonneg (u i + u j), sq_nonneg (u i - u j)]
    have hdiag : ∑ i, ∑ j, u i * M (.inl i) (.inl j) * u j =
        (∑ i, ∑ j, u i * M₀ (.inl i) (.inl j) * u j) + R₀ * ∑ i, u i ^ 2 := by
      simp only [show ∀ i j, M (.inl i) (.inl j) = M₀ (.inl i) (.inl j) + if i = j then R₀ else 0
        from fun i j ↦ by simp [M, normBoundBlock_def, Matrix.one_apply], mul_add, add_mul,
        sum_add_distrib, mul_ite, mul_zero, ite_mul, zero_mul, mul_sum]
      congr 1; exact sum_congr rfl fun i _ ↦ by simp; ring
    rw [hdiag]; dsimp [R₀] at *; linarith
  have hsum : liftBlock A + (∑ k, r k • trustRegionConstraintBlock D X k) + γ • cornerMat d =
      M := by rw [Fintype.sum_option]; simp only [r, trustRegionConstraintBlock_none,
    trustRegionConstraintBlock_some, M, M₀]; abel
  refine ⟨r, γ, fun | none => by change 0 < R₀; positivity | some _ => zero_lt_one,
    hsum ▸ posDef_block_of_quad_lower hMs (b := 1 + 2 * ∑ i, M (.inl i) (.inr ()) ^ 2)
      (by linarith) hM11 (by simp [M, normBoundBlock_def, γ]; linarith)⟩
/-- Explicit Slater dual feasibility witness for `(sdp:bidual)` when `D` is symmetric. -/
theorem exists_trustRegion_dualSlater {d N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsSymm)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) :
    ∃ (r : Option (Fin N) → ℝ) (γ : ℝ), (∀ k : Option (Fin N), 0 < r k) ∧
      (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D + (∑ k : Option (Fin N),
        r k • trustRegionConstraintBlock D X k) + γ • cornerMat d).PosDef := by
  rw [homogDualQuadMat_def, homogBiasQuadMat_def, ← liftBlock_add]
  exact exists_liftBlock_dualSlater ((isSymm_dualQuadMat hD X Lam).add (isSymm_biasQuadMat D)) D X
private lemma liftBlock_strong_duality {d N : ℕ} (D : MatNN N) (X : MatNd N d) {A : Matdd d}
    (hA : A.IsSymm) :
    let dualSet : Set ℝ := {v : ℝ | ∃ (r : Option (Fin N) → ℝ) (γ : ℝ), ((∀ k, 0 ≤ r k) ∧
      (liftBlock A + (∑ k : Option (Fin N), r k • trustRegionConstraintBlock D X k) +
        γ • cornerMat d).PosSemidef) ∧ -γ = v}
    let primalSet : Set ℝ := {v : ℝ | ∃ Z : MatD d,
      IsTrustRegionSDPFeasible D X Z ∧ symmTraceInner (liftBlock A) Z = v}
    sSup dualSet = sInf primalSet ∧ ∃ Z : MatD d,
      IsTrustRegionSDPFeasible D X Z ∧ symmTraceInner (liftBlock A) Z = sSup dualSet := by
  intro dualSet primalSet; let C₀ := liftBlock A; let H := trustRegionConstraintBlock D X
  let P : SymmSDP (Option (Option (Fin N))) ((Fin d ⊕ Unit) ⊕ Option (Fin N)) :=
    { cost := fromBlocks C₀ 0 0 0, rhs := fun x ↦ x.elim 1 fun _ ↦ 0
      constraint := fun x ↦ x.elim (fromBlocks (cornerMat d) 0 0 0)
        fun k ↦ fromBlocks (H k) 0 0 (Matrix.diagonal (Pi.single k 1)) }
  have htr k (M : Matrix (Option (Fin N)) (Option (Fin N)) ℝ) :
      symmTraceInner (Matrix.diagonal (Pi.single k (1 : ℝ))) M = M k k := by
    rw [Matrix.symmTraceInner_def, Matrix.trace]
    cases k <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply]
  have hP : P.IsSymm := ⟨isSymm_fromBlocks_diag (isSymm_liftBlock hA) Matrix.transpose_zero, fun
    | none => isSymm_fromBlocks_diag (isSymm_cornerMat d) Matrix.transpose_zero
    | some k => isSymm_fromBlocks_diag (isSymm_trustRegionConstraintBlock D X k)
        (Matrix.diagonal_transpose _)⟩
  have hmkP Z (hZ : IsTrustRegionSDPFeasible D X Z) :
      P.IsPrimalFeasible (fromBlocks Z 0 0 (Matrix.diagonal fun k ↦ -symmTraceInner (H k) Z)) ∧
      P.primalObjective (fromBlocks Z 0 0 (Matrix.diagonal fun k ↦ -symmTraceInner (H k) Z)) =
        symmTraceInner C₀ Z := by
    rw [isTrustRegionSDPFeasible_iff] at hZ
    exact ⟨⟨posSemidef_fromBlocks_diag hZ.1 (.diagonal fun k ↦
      neg_nonneg.mpr (hZ.2.2 k)), fun l ↦ by cases l <;> simp [P, symmTraceInner_fromBlocks_diag,
      symmTraceInner_cornerMat_left, htr, hZ.2.1]⟩,
    by simp [SymmSDP.primalObjective_def, P, symmTraceInner_fromBlocks_diag]⟩
  have hslk y : P.dualSlack y = fromBlocks (C₀ + (∑ k, (-y (some k)) • H k) +
      (-y none) • cornerMat d) 0 0 (Matrix.diagonal fun k ↦ -y (some k)) := by
    rw [SymmSDP.dualSlack_def, Fintype.sum_option]
    ext (i | i) (j | j) <;> try (simp [P, Matrix.sum_apply]; done)
    · simp only [P, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, Option.elim_some, Option.elim_none,
        neg_smul, sum_neg_distrib]; ring
    · by_cases hij : i = j <;> [cases j <;> simp [P, hij, Matrix.sum_apply, Pi.single_apply];
        simp [P, hij, Matrix.sum_apply]]
  obtain ⟨r₀, γ₀, hr₀, hpd₀⟩ := exists_liftBlock_dualSlater hA D X
  let mkY (r : Option (Fin N) → ℝ) (γ : ℝ) : Option (Option (Fin N)) → ℝ
    | none => -γ | some k => -r k
  have hy₀ : P.IsStrictlyDualFeasible (mkY r₀ γ₀) := by
    rw [SymmSDP.isStrictlyDualFeasible_iff, hslk]; exact posDef_fromBlocks_diag
      (by simpa [mkY, C₀] using hpd₀) (.diagonal fun k ↦ by simpa [mkY] using hr₀ k)
  obtain ⟨hEq, Mopt, hMopt, hMopt_eq⟩ := SymmSDP.dualValue_eq_primalValue_of_slater hP
    (hmkP _ (cornerMat_isTrustRegionSDPFeasible d D X)).1 hy₀
  have hPr M (hM : P.IsPrimalFeasible M) : IsTrustRegionSDPFeasible D X M.toBlocks₁₁ ∧
      P.primalObjective M = symmTraceInner C₀ M.toBlocks₁₁ := by
    have h1 := hM.2 none; have hk := fun k ↦ hM.2 (some k)
    simp only [P, symmTraceInner_fromBlocks_diag, symmTraceInner_zero_left, add_zero,
      symmTraceInner_cornerMat_left, Option.elim_none, htr, Option.elim_some] at h1 hk
    refine ⟨isTrustRegionSDPFeasible_iff.mpr ⟨hM.1.submatrix Sum.inl, h1, fun k ↦ ?_⟩,
      by simp [SymmSDP.primalObjective_def, P, symmTraceInner_fromBlocks_diag]⟩
    linarith [hM.1.diag_nonneg (i := Sum.inr k), hk k,
      show M.toBlocks₂₂ k k = M (.inr k) (.inr k) from rfl]
  have hPset : P.primalObjectiveSet = primalSet := by
    ext v; exact ⟨fun ⟨M, hM, hv⟩ ↦ ⟨M.toBlocks₁₁, (hPr M hM).1, hv ▸ (hPr M hM).2.symm⟩,
      fun ⟨Z, hZ, hv⟩ ↦ ⟨_, (hmkP Z hZ).1, (hmkP Z hZ).2.trans hv⟩⟩
  have hDset : P.dualObjectiveSet = dualSet := by
    ext v; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Set.mem_ofPred_eq, SymmSDP.isDualFeasible_iff, hslk] at hy
      exact ⟨fun k ↦ -y (some k), -y none, ⟨fun k ↦ by simpa using hy.diag_nonneg (i := .inr k),
        hy.submatrix Sum.inl⟩, by rw [SymmSDP.dualObjective_def, Fintype.sum_option]; simp [P]⟩
    · rintro ⟨r, γ, ⟨hr, hpsd⟩, rfl⟩
      refine ⟨mkY r γ, ?_, by rw [SymmSDP.dualObjective_def, Fintype.sum_option]; simp [P, mkY]⟩
      rw [Set.mem_ofPred_eq, SymmSDP.isDualFeasible_iff, hslk]
      exact posSemidef_fromBlocks_diag (by simpa [mkY, C₀] using hpsd)
        (.diagonal fun k ↦ by simpa [mkY] using hr k)
  refine ⟨by simpa [SymmSDP.dualValue_def, SymmSDP.primalValue_def, hDset, hPset] using hEq,
    Mopt.toBlocks₁₁, (hPr Mopt hMopt).1, ?_⟩
  rw [← (hPr Mopt hMopt).2, hMopt_eq, ← hEq]; simp [SymmSDP.dualValue_def, hDset]
/-- Strong duality/attainment for `(sdp:dual)` and `(sdp:bidual)`. -/
theorem lem_SDP_d_strong_duality {d N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsSymm)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) :
    let dualSet : Set ℝ := {v : ℝ | ∃ (r : Option (Fin N) → ℝ) (γ : ℝ),
      IsTrustRegionDualFeasible D X Lam r γ ∧ trustRegionDualObj γ = v}
    let primalSet : Set ℝ := {v : ℝ | ∃ Z : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ,
      IsTrustRegionSDPFeasible D X Z ∧ trustRegionSDPObj D X Lam Z = v}
    sSup dualSet = sInf primalSet ∧ ∃ Z : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ,
      IsTrustRegionSDPFeasible D X Z ∧ trustRegionSDPObj D X Lam Z = sSup dualSet := by
  simpa only [isTrustRegionDualFeasible_iff, trustRegionDualObj_def, trustRegionSDPObj_def,
    homogDualQuadMat_def, homogBiasQuadMat_def, liftBlock_add] using
    liftBlock_strong_duality D X ((isSymm_dualQuadMat hD X Lam).add (isSymm_biasQuadMat D))
private lemma liftBlock_lower_bound_iff {d N : ℕ} (D : MatNN N) (X : MatNd N d) {A : Matdd d}
    (hA : A.IsSymm) (βTilde : ℝ) : (∀ Z : MatD d, IsTrustRegionSDPFeasible D X Z →
      -βTilde ≤ symmTraceInner (liftBlock A) Z) ↔ ∃ r : Option (Fin N) → ℝ,
      (∀ k : Option (Fin N), 0 ≤ r k) ∧ (liftBlock A +
        (∑ k : Option (Fin N), r k • trustRegionConstraintBlock D X k) +
        βTilde • cornerMat d).PosSemidef := by
  refine ⟨fun hlow ↦ ?_, fun ⟨r, hr, hpsd⟩ Z hZ ↦ liftBlock_weak_duality hZ hr hpsd⟩
  obtain ⟨_, Zopt, hZopt, hZopt_eq⟩ := liftBlock_strong_duality D X hA
  let H := trustRegionConstraintBlock D X; let ε (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  let C₀ := liftBlock A; let C₀s := ofIsSymm C₀ (isSymm_liftBlock hA)
  let Ecs := ofIsSymm (cornerMat d) (isSymm_cornerMat d)
  let dualSet : Set ℝ := {v : ℝ | ∃ (r : Option (Fin N) → ℝ) (γ : ℝ), ((∀ k, 0 ≤ r k) ∧
    (C₀ + (∑ k, r k • H k) + γ • cornerMat d).PosSemidef) ∧ -γ = v}
  have hsup_ge : -βTilde ≤ sSup dualSet := (hlow Zopt hZopt).trans_eq hZopt_eq
  let L : (Option (Fin N) → ℝ) →ₗ[ℝ] SF d :=
    { toFun r := ∑ k, r k • ofIsSymm (H k) (isSymm_trustRegionConstraintBlock D X k)
      map_add' _ _ := by simp [add_smul, sum_add_distrib]
      map_smul' _ _ := by simp [mul_smul, Finset.smul_sum] }
  have hfeas_m (m : ℕ) : ∃ r : Option (Fin N) → ℝ, (∀ k, 0 ≤ r k) ∧
      (C₀ + (L r).toMatrix + (βTilde + ε m) • cornerMat d).PosSemidef := by
    have hε : 0 < ε m := by positivity
    obtain ⟨r₀, γ₀, hD₀, hγ₀⟩ := exists_liftBlock_dualSlater hA D X
    obtain ⟨_, ⟨r, γ, ⟨hr, hpsd⟩, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (s := dualSet)
      (b := -βTilde - ε m) ⟨-γ₀, ⟨r₀, γ₀, ⟨fun k ↦ (hD₀ k).le, hγ₀.posSemidef⟩, rfl⟩⟩
      (by linarith)
    refine ⟨r, hr, ?_⟩
    convert hpsd.add ((posSemidef_cornerMat d).smul (by linarith : 0 ≤ βTilde + ε m - γ)) using 1
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, toMatrix_ofIsSymm, sub_smul]
    abel
  choose rSeq hrSeq_nn hrSeq_psd using hfeas_m
  let K : ℝ := |C₀.trace| + (d : ℝ) * (|βTilde| + 1) + |βTilde| + 1
  let R : ℝ := (Fintype.card (Fin d ⊕ Unit) : ℝ) * K + ‖C₀s‖ + (|βTilde| + 1) * ‖Ecs‖
  have hL_bdd (m : ℕ) : L (rSeq m) ∈ Metric.closedBall (0 : SF d) R := by
    let M := C₀ + (L (rSeq m)).toMatrix + (βTilde + ε m) • cornerMat d
    have hL_to : (L (rSeq m)).toMatrix = ∑ k, rSeq m k • H k := by simp [L, map_sum, map_smul]
    have heps : 0 ≤ ε m ∧ ε m ≤ 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hr0 : rSeq m none ≤ |βTilde| + 1 := by
      have hm : M (.inr ()) (.inr ()) = -rSeq m none + (βTilde + ε m) := by
        simp [M, hL_to, Fintype.sum_option, H, Matrix.sum_apply, Matrix.smul_apply,
          trustRegionConstraintBlock_none, trustRegionConstraintBlock_some, normBoundBlock_def,
          signBoundBlock_def, C₀]
      linarith [(hrSeq_psd m).diag_nonneg (i := .inr ()), le_abs_self βTilde]
    have hM_tr : M.trace ≤ K := by
      have hm : M.trace = C₀.trace + ((d : ℝ) - 1) * rSeq m none + (βTilde + ε m) := by
        rw [show M.trace = C₀.trace + (∑ k, rSeq m k • H k).trace + (βTilde + ε m) *
          (cornerMat d).trace by simp [M, hL_to, Matrix.trace_add, Matrix.trace_smul],
          Matrix.trace_sum, Fintype.sum_option]
        simp [H, trustRegionConstraintBlock_none, trustRegionConstraintBlock_some, Matrix.trace,
          Fintype.sum_sum_type, normBoundBlock_def, signBoundBlock_def]; ring
      dsimp [K]; nlinarith [le_abs_self C₀.trace, le_abs_self βTilde, hrSeq_nn m none]
    let Ms := ofIsSymm M (psdSymm (hrSeq_psd m))
    have hdiag a : M a a ≤ K := hM_tr.trans' <| single_le_sum (f := fun x ↦ M x x)
      (fun x _ ↦ (hrSeq_psd m).diag_nonneg (i := x)) (mem_univ a)
    have hMs_norm : ‖Ms‖ ≤ (Fintype.card (Fin d ⊕ Unit) : ℝ) * K :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| (SymmFrobenius.norm_sq_eq_sum_sq
        Ms).trans_le <| (sum_le_sum fun a _ ↦ sum_le_sum (g := fun _ ↦ K ^ 2) fun b _ ↦ by
        rw [toMatrix_ofIsSymm, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by
          linarith [posSemidef_abs_apply_le (hrSeq_psd m) a b, hdiag a, hdiag b]) 2).trans_eq
        (by simp; ring)
    have hsc : |βTilde + ε m| ≤ |βTilde| + 1 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg heps.1]; linarith)
    rw [mem_closedBall_zero_iff, show L (rSeq m) = Ms - C₀s - (βTilde + ε m) • Ecs from
      SymmFrobenius.toMatrix_injective <| by simp [Ms, C₀s, Ecs, M, sub_eq_add_neg]; abel]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _)
      (by rw [norm_smul, Real.norm_eq_abs]))).trans (by dsimp [R]; nlinarith [norm_nonneg Ecs])
  obtain ⟨Sstar, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : SF d) R).tendsto_subseq hL_bdd
  obtain ⟨rstar, hrstar_nn, hrstar_eq⟩ := (LinearMap.isClosed_image_nonneg L).mem_of_tendsto
    hφ_tend (Eventually.of_forall fun m ↦ ⟨rSeq (φ m), hrSeq_nn (φ m), rfl⟩)
  have hsc : Tendsto (fun m : ℕ ↦ βTilde + ε (φ m)) atTop (nhds βTilde) := by
    simpa [ε] using (tendsto_const_nhds (x := βTilde)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hlim : C₀s + Sstar + βTilde • Ecs ∈ ProperCone.psdCone (Fin d ⊕ Unit) :=
    (ProperCone.psdCone _).isClosed.mem_of_tendsto (((tendsto_const_nhds (x := C₀s)).add
      hφ_tend).add (hsc.smul tendsto_const_nhds)) (Eventually.of_forall fun m ↦ by
        rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff]
        simpa [C₀s, Ecs, map_add, map_smul] using hrSeq_psd (φ m))
  rw [ProperCone.mem_psdCone_iff, ← hrstar_eq] at hlim
  exact ⟨rstar, hrstar_nn, by simpa [C₀, C₀s, Ecs, L, H, map_add, map_sum, map_smul,
    toMatrix_ofIsSymm] using hlim⟩
/-- Equivalence between `-β̃ ≤ min_Z tr((A_tilde(Λ) + B_tilde) Z)` and `r ≥ 0` LMI feasibility. -/
theorem lem_SDP_d_lower_bound_iff {d N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsSymm)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) :
    (∀ Z : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ, IsTrustRegionSDPFeasible D X Z → -βTilde ≤
      trustRegionSDPObj D X Lam Z) ↔ ∃ r : Option (Fin N) → ℝ, (∀ k : Option (Fin N), 0 ≤ r k) ∧
      (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D + (∑ k : Option (Fin N),
        r k • trustRegionConstraintBlock D X k) + βTilde • cornerMat d).PosSemidef := by
  simpa only [trustRegionSDPObj_def, homogDualQuadMat_def, homogBiasQuadMat_def, liftBlock_add]
    using liftBlock_lower_bound_iff D X ((isSymm_dualQuadMat hD X Lam).add (isSymm_biasQuadMat D))
      βTilde
end TrustRegionSDP

section RelaxedDualProblem
private lemma dualConstraintTerm_eq_dotProduct_of_diag {d N : ℕ} (ψ'' : ℝ → ℝ) (δ : Fin N → ℝ)
    (X Lam : MatNd N d) (w : EuclideanSpace ℝ (Fin d))
    (hrow : ∀ n, ψ'' ((X *ᵥ w.ofLp) n) = 2 * δ n ∧
      squaredReluDeriv ((X *ᵥ w.ofLp) n) = 2 * δ n * (X *ᵥ w.ofLp) n) :
    dualConstraintTerm ψ'' X Lam w = w.ofLp ⬝ᵥ
      ((biasQuadMat (d := d) (Matrix.diagonal δ) + dualQuadMat (Matrix.diagonal δ) X Lam) *ᵥ
      w.ofLp) := by
  have hw2 : ‖w‖ ^ 2 = ∑ i : Fin d, w.ofLp i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hbias : w.ofLp ⬝ᵥ (biasQuadMat (d := d) (Matrix.diagonal δ) *ᵥ w.ofLp) =
      ∑ n : Fin N, 2 * δ n * (∑ i : Fin d, w.ofLp i ^ 2) := by
    simp only [biasQuadMat_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, mul_assoc, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by simp only [dotProduct, sq, mul_sum]
  have htr (A B : MatNd N d) : w.ofLp ⬝ᵥ ((Aᵀ * Matrix.diagonal δ * B) *ᵥ w.ofLp) = ∑ n : Fin N,
      δ n * (∑ j : Fin d, A n j * w.ofLp j) * (∑ j : Fin d, B n j * w.ofLp j) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, mem_univ, ↓reduceIte]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.add_mulVec, dotProduct_add, hbias, dualQuadMat_def, Matrix.sub_mulVec,
    Matrix.neg_mulVec, dotProduct_sub, dotProduct_neg, htr Lam X, htr X Lam, ← sum_neg_distrib,
    ← sum_sub_distrib, ← sum_add_distrib, dualConstraintTerm_def]
  refine sum_congr rfl fun n _ ↦ ?_
  obtain ⟨h1, h2⟩ := hrow n; simp only [Matrix.mulVec, dotProduct] at h1 h2; rw [hw2, h1, h2]; ring
/-- Quadratic-form identity for `dualConstraintTerm squaredReluSecondDerivRight`. -/
theorem dualConstraintTerm_right_eq_dotProduct {d N : ℕ} (X Lam : Matrix (Fin N) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : dualConstraintTerm squaredReluSecondDerivRight X Lam w =
      w.ofLp ⬝ᵥ ((biasQuadMat (d := d) (signDiag X w.ofLp) +
        dualQuadMat (signDiag X w.ofLp) X Lam) *ᵥ w.ofLp) := by
  rw [signDiag_def]; refine dualConstraintTerm_eq_dotProduct_of_diag _ _ X Lam w fun n ↦ ?_
  by_cases hn : 0 ≤ (X *ᵥ w.ofLp) n
  · simp [hn]
  · have hlt := not_le.mp hn; simp [hn, hlt, hlt.le]
/-- Quadratic-form identity for `dualConstraintTerm squaredReluSecondDerivLeft`. -/
theorem dualConstraintTerm_left_eq_dotProduct {d N : ℕ} (X Lam : Matrix (Fin N) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : dualConstraintTerm squaredReluSecondDerivLeft X Lam w =
      w.ofLp ⬝ᵥ ((biasQuadMat (d := d) (strictSignDiag X w.ofLp) +
        dualQuadMat (strictSignDiag X w.ofLp) X Lam) *ᵥ w.ofLp) := by
  rw [strictSignDiag_def]; refine dualConstraintTerm_eq_dotProduct_of_diag _ _ X Lam w fun n ↦ ?_
  by_cases hn : 0 < (X *ᵥ w.ofLp) n <;> [simp [hn, hn.le]; simp [hn, not_lt.mp hn]]
/-- Homogenized trace representation for `squaredReluSecondDerivRight`. -/
theorem dualConstraintTerm_right_eq_symmTraceInner {d N : ℕ} (X Lam : Matrix (Fin N) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : dualConstraintTerm squaredReluSecondDerivRight X Lam w =
      trustRegionSDPObj (signDiag X w.ofLp) X Lam (Optimization.homogenizeGram w.ofLp) := by
  rw [dualConstraintTerm_right_eq_dotProduct, trustRegionSDPObj_def, homogDualQuadMat_def,
    homogBiasQuadMat_def, symmTraceInner_add_left, symmTraceInner_liftBlock_homogenizeGram,
    symmTraceInner_liftBlock_homogenizeGram, Matrix.add_mulVec, dotProduct_add, add_comm]
/-- Homogenized trace representation for `squaredReluSecondDerivLeft`. -/
theorem dualConstraintTerm_left_eq_symmTraceInner {d N : ℕ} (X Lam : Matrix (Fin N) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : dualConstraintTerm squaredReluSecondDerivLeft X Lam w =
      trustRegionSDPObj (strictSignDiag X w.ofLp) X Lam (Optimization.homogenizeGram w.ofLp) := by
  rw [dualConstraintTerm_left_eq_dotProduct, trustRegionSDPObj_def, homogDualQuadMat_def,
    homogBiasQuadMat_def, symmTraceInner_add_left, symmTraceInner_liftBlock_homogenizeGram,
    symmTraceInner_liftBlock_homogenizeGram, Matrix.add_mulVec, dotProduct_add, add_comm]
private lemma homogenizeGram_isTrustRegionSDPFeasible_of_diag {d N : ℕ} (δ : Fin N → ℝ)
    (X : MatNd N d) (w : EuclideanSpace ℝ (Fin d)) (hw : ‖w‖ ≤ 1)
    (hcone : ∀ n : Fin N, (1 - 2 * δ n) * (X *ᵥ w.ofLp) n ≤ 0) :
    IsTrustRegionSDPFeasible (Matrix.diagonal δ) X (homogenizeGram w.ofLp) := by
  refine isTrustRegionSDPFeasible_iff.mpr ⟨posSemidef_homogenizeGram w.ofLp,
    homogenizeGram_corner w.ofLp () (), fun | none => ?_ | some n => ?_⟩
  · have hw2 : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      exact sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [trustRegionConstraintBlock_none, Matrix.symmTraceInner_def, show normBoundBlock d =
      homogenizeQuadMatrix (1 : Matdd d) 0 (-1) from Matrix.ext fun | .inl _ | .inr _ => fun
        | .inl _ | .inr _ => by simp [normBoundBlock_def],
      trace_homogenizeQuadMatrix_mul_homogenizeGram, Matrix.one_mulVec, zero_dotProduct, add_zero,
      hw2]; nlinarith [norm_nonneg w]
  · rw [trustRegionConstraintBlock_some, Matrix.symmTraceInner_def, show signBoundBlock
      (Matrix.diagonal δ) X n = homogenizeQuadMatrix 0 ((2 * (1 - 2 * δ n)) • X n) 0 by
        ext (i | i) (j | j) <;> simp [signBoundBlock_def] <;> ring,
      trace_homogenizeQuadMatrix_mul_homogenizeGram, Matrix.zero_mulVec, dotProduct_zero, zero_add,
      add_zero, smul_dotProduct, smul_eq_mul, mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hcone n)
/-- For `‖w‖ ≤ 1`, `homogenizeGram w.ofLp` is feasible with `signDiag X w.ofLp`. -/
theorem homogenizeGram_isTrustRegionSDPFeasible_signDiag {d N : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1) :
    IsTrustRegionSDPFeasible (signDiag X w.ofLp) X (Optimization.homogenizeGram w.ofLp) := by
  rw [signDiag_def]; exact homogenizeGram_isTrustRegionSDPFeasible_of_diag _ X w hw fun n ↦ by
    split_ifs <;> linarith
/-- For `‖w‖ ≤ 1`, `homogenizeGram w.ofLp` is feasible with `strictSignDiag X w.ofLp`. -/
theorem homogenizeGram_isTrustRegionSDPFeasible_strictSignDiag {d N : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1) :
    IsTrustRegionSDPFeasible (strictSignDiag X w.ofLp) X (Optimization.homogenizeGram w.ofLp) := by
  rw [strictSignDiag_def]; exact homogenizeGram_isTrustRegionSDPFeasible_of_diag _ X w hw fun n ↦
    by split_ifs with hn <;> [linarith; linarith [not_lt.mp hn]]
/-- Any feasible point of `(cvx_nn:d_relax)` over a nonempty `S` forces `0 ≤ βTilde`. -/
theorem nonneg_of_isRelaxedDualFeasible {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hS : S.Nonempty) {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} {Lam : Matrix (Fin N) (Fin d) ℝ}
    {rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ}
    (hFeas : IsRelaxedDualFeasible S X βTilde Lam rNeg rPos) : 0 ≤ βTilde := by
  obtain ⟨D, hD⟩ := hS
  have hFD := isRelaxedDualFeasible_iff.mp hFeas D hD
  have h := trustRegion_weak_duality (cornerMat_isTrustRegionSDPFeasible d D X)
    (isTrustRegionDualFeasible_iff.mpr ⟨hFD.1, hFD.2.2.1⟩)
  rw [trustRegionDualObj_def, trustRegionSDPObj_cornerMat] at h; linarith
private lemma abs_trustRegionSDPObj_le_of_relaxed {d N : ℕ} {D : MatNN N} {X Lam : MatNd N d}
    {βTilde : ℝ} {rNeg rPos : Option (Fin N) → ℝ} {Z : MatD d} (hZ : IsTrustRegionSDPFeasible D X Z)
    (hrn : ∀ k, 0 ≤ rNeg k) (hrp : ∀ k, 0 ≤ rPos k) (hMneg : (homogDualQuadMat D X Lam +
      homogBiasQuadMat (d := d) D + (∑ k, rNeg k • trustRegionConstraintBlock D X k) +
      βTilde • cornerMat d).PosSemidef) (hMpos : (-(homogDualQuadMat D X Lam) -
      homogBiasQuadMat (d := d) D + (∑ k, rPos k • trustRegionConstraintBlock D X k) +
      βTilde • cornerMat d).PosSemidef) : |trustRegionSDPObj D X Lam Z| ≤ βTilde := by
  have h1 := liftBlock_weak_duality hZ hrn (A := dualQuadMat D X Lam + biasQuadMat (d := d) D)
    (by simpa [homogDualQuadMat_def, homogBiasQuadMat_def, liftBlock_add] using hMneg)
  have h2 := liftBlock_weak_duality hZ hrp (A := -(dualQuadMat D X Lam + biasQuadMat (d := d) D))
    (by convert hMpos using 2; simp [homogDualQuadMat_def, homogBiasQuadMat_def, liftBlock_add,
      liftBlock_neg]; abel)
  rw [trustRegionSDPObj_def, homogDualQuadMat_def, homogBiasQuadMat_def, ← liftBlock_add]
  rw [liftBlock_neg, symmTraceInner_neg_left] at h2; exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Relaxed dual feasibility implies `IsDualFeasible` under `ψ''(0) = 2` (`0 ≤ βTilde` case). -/
theorem prop_dual_relax_right_of_nonneg {d N : ℕ} {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    (hβ : 0 ≤ βTilde) {Lam : Matrix (Fin N) (Fin d) ℝ}
    {rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ}
    (hFeas : IsRelaxedDualFeasible (arrangementFinset X) X βTilde Lam rNeg rPos) :
    IsDualFeasible squaredReluSecondDerivRight X βTilde Lam :=
  isDualFeasible_iff.mpr fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0; simpa [dualConstraintTerm_def] using hβ
    · have hF := isRelaxedDualFeasible_iff.mp hFeas _ (mem_arrangementFinset_iff.mpr
        (isSignDiag_iff.mpr ⟨w.ofLp, fun h ↦ hw0 ((WithLp.ofLp_eq_zero 2).mp h), rfl⟩))
      rw [dualConstraintTerm_right_eq_symmTraceInner]; exact abs_trustRegionSDPObj_le_of_relaxed
        (homogenizeGram_isTrustRegionSDPFeasible_signDiag X hw) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
/-- Sharp repair (A) of  for `0 < d` and `squaredReluSecondDerivRight`. -/
theorem prop_dual_relax_right {d N : ℕ} (hd : 0 < d) {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    {Lam : Matrix (Fin N) (Fin d) ℝ} {rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ}
    (hFeas : IsRelaxedDualFeasible (arrangementFinset X) X βTilde Lam rNeg rPos) :
    IsDualFeasible squaredReluSecondDerivRight X βTilde Lam := prop_dual_relax_right_of_nonneg
  (nonneg_of_isRelaxedDualFeasible (arrangementFinset_nonempty_of_pos hd X) hFeas) hFeas
/-- Sharp repair (B) of  for `squaredReluSecondDerivLeft`. -/
theorem prop_dual_relax_strict {d N : ℕ} {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    {Lam : Matrix (Fin N) (Fin d) ℝ} {rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ}
    (hFeas : IsRelaxedDualFeasible (strictArrangementFinset X) X βTilde Lam rNeg rPos) :
    IsDualFeasible squaredReluSecondDerivLeft X βTilde Lam :=
  isDualFeasible_iff.mpr fun w hw ↦ by
    have hF := isRelaxedDualFeasible_iff.mp hFeas _
      (mem_strictArrangementFinset_iff.mpr (isStrictSignDiag_iff.mpr ⟨w.ofLp, rfl⟩))
    rw [dualConstraintTerm_left_eq_symmTraceInner]; exact abs_trustRegionSDPObj_le_of_relaxed
      (homogenizeGram_isTrustRegionSDPFeasible_strictSignDiag X hw) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
/-- Lower bound from `(cvx_nn:d_relax)` over `arrangementFinset X` to `(cvx_nn:p)`. -/
theorem prop_dual_relax_lower_bound_right {d N m : ℕ} (hd : 0 < d)
    {X Y Lam Z : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    {rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ}
    {W : Fin m → EuclideanSpace ℝ (Fin d)} {α : Fin m → ℝ}
    (hRelax : IsRelaxedDualFeasible (arrangementFinset X) X βTilde Lam rNeg rPos)
    (hPrim : IsPrimalSlackFeasible X Z W α) :
    dualObj Y Lam ≤ primalSlackObj squaredReluSecondDerivRight X Y βTilde Z W α :=
  prop_dual squaredReluSecondDerivRight hPrim (prop_dual_relax_right hd hRelax)
/-- Lower bound from `(cvx_nn:d_relax)` over `strictArrangementFinset X` to `(cvx_nn:p)`. -/
theorem prop_dual_relax_lower_bound_strict {d N m : ℕ} {X Y Lam Z : Matrix (Fin N) (Fin d) ℝ}
    {βTilde : ℝ} {rNeg rPos : Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ}
    {W : Fin m → EuclideanSpace ℝ (Fin d)} {α : Fin m → ℝ}
    (hRelax : IsRelaxedDualFeasible (strictArrangementFinset X) X βTilde Lam rNeg rPos)
    (hPrim : IsPrimalSlackFeasible X Z W α) :
    dualObj Y Lam ≤ primalSlackObj squaredReluSecondDerivLeft X Y βTilde Z W α :=
  prop_dual squaredReluSecondDerivLeft hPrim (prop_dual_relax_strict hRelax)
end RelaxedDualProblem

section RelaxedBidualProblem
open TauCeti (fenchelPrimalVal fenchelConjugate strongDualPairing HasFenchelQualification
  hasFenchelQualification_iff exists_fenchelDual_attainment fenchelPrimalVal_le
  le_fenchelPrimalVal_iff fenchelConjugate_le sub_le_fenchelConjugate strongDualPairing_apply)
/-- Linearity of `adjointDualQuad D X` in matrix subtraction. -/
theorem adjointDualQuad_sub {d N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin d) ℝ)
    (S₁ S₂ : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) : adjointDualQuad D X (S₁ - S₂) =
    adjointDualQuad D X S₁ - adjointDualQuad D X S₂ := by simp only [adjointDualQuad_def,
  show (S₁ - S₂).toBlocks₁₁ = S₁.toBlocks₁₁ - S₂.toBlocks₁₁ from rfl, Matrix.mul_sub, smul_sub]
private lemma frobenius_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A B : Matrix m n ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm (r • B) A, Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_comm]
/-- Adjoint identity `⟪Λ, A_j^*(S)⟫_ℝ = tr(A_tilde_j(Λ) S)` whenever `D`, `S` are symmetric. -/
theorem inner_adjointDualQuad {d N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsSymm)
    (X Lam : Matrix (Fin N) (Fin d) ℝ) {S : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ}
    (hS : S.IsSymm) :
    ⟪Lam, adjointDualQuad D X S⟫_ℝ = Matrix.symmTraceInner (homogDualQuadMat D X Lam) S := by
  have hS11 : S.toBlocks₁₁.IsSymm := Matrix.ext fun _ _ ↦ congrFun (congrFun hS.eq _) _
  have hgen : symmTraceInner (homogDualQuadMat D X Lam) S =
      (dualQuadMat D X Lam * S.toBlocks₁₁).trace := by
    rw [homogDualQuadMat_def, liftBlock_def, Matrix.symmTraceInner_def, Matrix.trace, Matrix.trace]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₁₁]
  have hcomm : ((Xᵀ * D * Lam) * S.toBlocks₁₁).trace = ((Lamᵀ * D * X) * S.toBlocks₁₁).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS11.eq, hD.eq, Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [adjointDualQuad_def, frobenius_inner_smul_right,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hgen, dualQuadMat_def, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.trace_sub, Matrix.trace_neg, hcomm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  ring
/-- Exact relaxed bi-dual / relaxed dual duality gap identity (`arxiv.tex:543-544`). -/
theorem relaxedBidualObj_sub_dualObj {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)} (hS : ∀ D ∈
    S, D.IsSymm) {X Y Lam Z : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} {rNeg rPos : Matrix (Fin N)
    (Fin N) ℝ → Option (Fin N) → ℝ} {sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit)
    (Fin d ⊕ Unit) ℝ} (hsPos : ∀ D ∈ S, (sPos D).IsSymm) (hsNeg : ∀ D ∈ S, (sNeg D).IsSymm) (hZ :
    Z = ∑ D ∈ S, adjointDualQuad D X (sNeg D - sPos D)) : relaxedBidualObj S Y Z βTilde sPos sNeg
    - dualObj Y Lam = (1 / 2 : ℝ) * ‖Z + Y + Lam‖ ^ 2 + ∑ D ∈ S, Matrix.symmTraceInner
    (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D + (∑ k : Option (Fin N), rNeg D k •
    trustRegionConstraintBlock D X k) + βTilde • cornerMat d) (sPos D) + ∑ D ∈ S,
    Matrix.symmTraceInner (-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D + (∑ k :
    Option (Fin N), rPos D k • trustRegionConstraintBlock D X k) + βTilde • cornerMat d) (sNeg D) +
    ∑ D ∈ S, ∑ k : Option (Fin N), (rNeg D k * (-Matrix.symmTraceInner (sPos D)
    (trustRegionConstraintBlock D X k)) + rPos D k * (-Matrix.symmTraceInner (sNeg D)
    (trustRegionConstraintBlock D X k))) := by
  have hs : ⟪Lam, ∑ D ∈ S, adjointDualQuad D X (sNeg D - sPos D)⟫_ℝ =
      ∑ D ∈ S, ⟪Lam, adjointDualQuad D X (sNeg D - sPos D)⟫_ℝ := inner_sum _ _ _
  have hAdj : ⟪Lam, Z⟫_ℝ = (∑ D ∈ S, symmTraceInner (homogDualQuadMat D X Lam) (sNeg D)) -
      ∑ D ∈ S, symmTraceInner (homogDualQuadMat D X Lam) (sPos D) := by
    rw [hZ, hs, ← sum_sub_distrib]; exact sum_congr rfl fun D hD ↦
      (inner_adjointDualQuad (hS D hD) X Lam ((hsNeg D hD).sub (hsPos D hD))).trans
        (symmTraceInner_sub_right _ _ _)
  rw [relaxedBidualObj_def, dualObj_def]; simp only [symmTraceInner_add_left,
    symmTraceInner_sub_left, symmTraceInner_neg_left, symmTraceInner_sum_left,
    symmTraceInner_smul_left, symmTraceInner_sub_right, sum_add_distrib, sum_sub_distrib,
    sum_neg_distrib, ← mul_sum]; simp_rw [symmTraceInner_comm (cornerMat d),
    symmTraceInner_comm (trustRegionConstraintBlock _ X _), mul_neg, sum_neg_distrib, mul_add]
  linarith [norm_sq_add_three Z Y Lam, hAdj]
private lemma relaxedBidual_gap_bounds {d N : ℕ} {S : Finset (MatNN N)} (hS : ∀ D ∈ S, D.IsSymm)
    {X Y Lam Z : MatNd N d} {βTilde : ℝ} {rNeg rPos : MatNN N → Option (Fin N) → ℝ}
    {sPos sNeg : MatNN N → MatD d} (hDual : IsRelaxedDualFeasible S X βTilde Lam rNeg rPos)
    (hBid : IsRelaxedBidualFeasible S X Z sPos sNeg) :
    (1 / 2 : ℝ) * ‖Z + Y + Lam‖ ^ 2 +
      ∑ D ∈ S, symmTraceInner (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
        (∑ k, rNeg D k • trustRegionConstraintBlock D X k) + βTilde • cornerMat d) (sPos D) +
      ∑ D ∈ S, symmTraceInner (-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
        (∑ k, rPos D k • trustRegionConstraintBlock D X k) + βTilde • cornerMat d) (sNeg D) ≤
      relaxedBidualObj S Y Z βTilde sPos sNeg - dualObj Y Lam ∧
    (∀ D ∈ S, 0 ≤ symmTraceInner (homogDualQuadMat D X Lam + homogBiasQuadMat (d := d) D +
      (∑ k, rNeg D k • trustRegionConstraintBlock D X k) + βTilde • cornerMat d) (sPos D)) ∧
    (∀ D ∈ S, 0 ≤ symmTraceInner (-(homogDualQuadMat D X Lam) - homogBiasQuadMat (d := d) D +
      (∑ k, rPos D k • trustRegionConstraintBlock D X k) + βTilde • cornerMat d) (sNeg D)) := by
  rw [isRelaxedDualFeasible_iff] at hDual; rw [isRelaxedBidualFeasible_iff] at hBid
  have hg := relaxedBidualObj_sub_dualObj hS (Y := Y) (Lam := Lam) (βTilde := βTilde)
    (rNeg := rNeg) (rPos := rPos) (fun D hD ↦ psdSymm (hBid.2 D hD).1)
    (fun D hD ↦ psdSymm (hBid.2 D hD).2.1) hBid.1
  have h4 : 0 ≤ ∑ D ∈ S, ∑ k, (rNeg D k * (-symmTraceInner (sPos D)
      (trustRegionConstraintBlock D X k)) + rPos D k * (-symmTraceInner (sNeg D)
      (trustRegionConstraintBlock D X k))) := sum_nonneg fun D hD ↦ sum_nonneg fun k _ ↦
    add_nonneg (mul_nonneg ((hDual D hD).1 k) (neg_nonneg.mpr ((hBid.2 D hD).2.2.2 k)))
      (mul_nonneg ((hDual D hD).2.1 k) (neg_nonneg.mpr ((hBid.2 D hD).2.2.1 k)))
  exact ⟨by linarith, fun D hD ↦ (hDual D hD).2.2.1.symmTraceInner_nonneg (hBid.2 D hD).1,
    fun D hD ↦ (hDual D hD).2.2.2.symmTraceInner_nonneg (hBid.2 D hD).2.1⟩
/-- Unconditional weak duality between `(cvx_nn:d_relax)` and `(cvx_nn:bidual)`. -/
theorem prop_bidual_weak_duality {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)} (hS : ∀ D ∈ S,
    D.IsSymm) {X Y Lam Z : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} {rNeg rPos : Matrix (Fin N)
    (Fin N) ℝ → Option (Fin N) → ℝ} {sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit)
    (Fin d ⊕ Unit) ℝ} (hDual : IsRelaxedDualFeasible S X βTilde Lam rNeg rPos) (hBid :
    IsRelaxedBidualFeasible S X Z sPos sNeg) : dualObj Y Lam ≤ relaxedBidualObj S Y Z βTilde sPos
    sNeg := by
  obtain ⟨hgap, h2, h3⟩ := relaxedBidual_gap_bounds (Y := Y) hS hDual hBid
  linarith [sq_nonneg ‖Z + Y + Lam‖, sum_nonneg h2, sum_nonneg h3]
/-- Complementary slackness / KKT recovery `Z = -Λ - Y` from strong duality equality. -/
theorem eq_neg_sub_of_dualObj_eq_relaxedBidualObj {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N)
    ℝ)} (hS : ∀ D ∈ S, D.IsSymm) {X Y Lam Z : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} {rNeg rPos :
    Matrix (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ} {sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix
    (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ} (hDual : IsRelaxedDualFeasible S X βTilde Lam rNeg rPos)
    (hBid : IsRelaxedBidualFeasible S X Z sPos sNeg) (heq : dualObj Y Lam = relaxedBidualObj S Y Z
    βTilde sPos sNeg) : Z = -Lam - Y := by
  obtain ⟨hgap, h2, h3⟩ := relaxedBidual_gap_bounds (Y := Y) hS hDual hBid
  have hz : Z + Y + Lam = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sum_nonneg h2, sum_nonneg h3]) (sq_nonneg _)))
  calc Z = (Z + Y + Lam) - Lam - Y := by abel
    _ = -Lam - Y := by rw [hz, zero_sub]
/-- The zero triple `(0, 0, 0)` is always feasible for `(cvx_nn:bidual)`. -/
theorem zero_isRelaxedBidualFeasible {d N : ℕ} (S : Finset (Matrix (Fin N) (Fin N) ℝ)) (X : Matrix
    (Fin N) (Fin d) ℝ) : IsRelaxedBidualFeasible S X 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  isRelaxedBidualFeasible_iff.mpr ⟨(Finset.sum_eq_zero fun _ _ ↦ by
    simp [adjointDualQuad_def, show (0 : MatD d).toBlocks₁₁ = 0 from rfl]).symm,
    fun _ _ ↦ ⟨.zero, .zero, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩
private lemma exists_pos_mul_norm_le_symmTraceInner_of_posDef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : ∃ δ > 0, ∀ B : SymmFrobenius ι,
    B.toMatrix.PosSemidef → δ * ‖B‖ ≤ symmTraceInner M B.toMatrix := by
  obtain ⟨δ, hδ, hbd⟩ := ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos
    (ProperCone.mem_interior_iff_forall_innerDual_pos.mp ((ProperCone.mem_interior_psdCone_iff
      (X := ofIsSymm M (psdSymm hM.posSemidef))).mpr hM))
  exact ⟨δ, hδ, fun B hB ↦ by
    simpa [inner_eq_symmTraceInner] using
      hbd B ((ProperCone.innerDual_psdCone ι).symm ▸ ProperCone.mem_psdCone_iff.mpr hB)⟩
/-- Strong duality and bi-dual attainment under `HasRelaxedDualSlater`. -/
theorem prop_bidual_strong_duality {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)} (hS : ∀ D ∈ S,
    D.IsSymm) (X Y : Matrix (Fin N) (Fin d) ℝ) {βTilde : ℝ} (hSlater : HasRelaxedDualSlater S X
    βTilde) :
    let dualSet : Set ℝ := {v : ℝ | ∃ (Lam : Matrix (Fin N) (Fin d) ℝ) (rNeg rPos : Matrix (Fin N)
      (Fin N) ℝ → Option (Fin N) → ℝ), IsRelaxedDualFeasible S X βTilde Lam rNeg rPos ∧ dualObj Y
      Lam = v}
    let bidualSet : Set ℝ := {v : ℝ | ∃ (Z : Matrix (Fin N) (Fin d) ℝ) (sPos sNeg : Matrix (Fin N)
      (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ), IsRelaxedBidualFeasible S X Z sPos sNeg ∧
      relaxedBidualObj S Y Z βTilde sPos sNeg = v}
    sSup dualSet = sInf bidualSet ∧ ∃ (Z : Matrix (Fin N) (Fin d) ℝ) (sPos sNeg : Matrix (Fin N)
      (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ), IsRelaxedBidualFeasible S X Z sPos sNeg ∧
      relaxedBidualObj S Y Z βTilde sPos sNeg = sSup dualSet := by
  classical
  intro dualSet bidualSet
  obtain ⟨Lam₀, rNeg₀, rPos₀, hSl₀⟩ := hasRelaxedDualSlater_iff.mp hSlater
  have hDual₀ : IsRelaxedDualFeasible S X βTilde Lam₀ rNeg₀ rPos₀ :=
    isRelaxedDualFeasible_iff.mpr fun D hD ↦ ⟨fun k ↦ (hSl₀ D hD).1 k |>.le,
      fun k ↦ (hSl₀ D hD).2.1 k |>.le, (hSl₀ D hD).2.2.1.posSemidef, (hSl₀ D hD).2.2.2.posSemidef⟩
  have hbid_ne : bidualSet.Nonempty := ⟨_, _, _, _, zero_isRelaxedBidualFeasible S X, rfl⟩
  have hbid_bdd : BddBelow bidualSet :=
    ⟨_, fun _ ⟨_, _, _, hB, h⟩ ↦ h ▸ prop_bidual_weak_duality hS hDual₀ hB⟩
  have hsup_le_inf : sSup dualSet ≤ sInf bidualSet := csSup_le ⟨_, Lam₀, rNeg₀, rPos₀, hDual₀, rfl⟩
    fun _ ⟨_, _, _, hD', h⟩ ↦ h ▸ le_csInf hbid_ne fun _ ⟨_, _, _, hB, h2⟩ ↦ h2 ▸
      prop_bidual_weak_duality hS hD' hB
  let E := (↥S → SF d) × (↥S → SF d); let F := Matrix (Fin N) (Fin d) ℝ
  let H (D : ↥S) k := trustRegionConstraintBlock D.1 X k
  let toFn (u : ↥S → SF d) (D : MatNN N) := if h : D ∈ S then (u ⟨D, h⟩).toMatrix else 0
  have hto u (D : ↥S) : toFn u D.1 = (u D).toMatrix := by simp [toFn, D.2]
  let A : E →L[ℝ] F := LinearMap.toContinuousLinearMap
    { toFun x := ∑ D : ↥S, adjointDualQuad D.1 X ((x.2 D).toMatrix - (x.1 D).toMatrix)
      map_add' x y := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun D _ ↦ ?_
        simp only [adjointDualQuad_def, show (((x + y).2 D).toMatrix -
          ((x + y).1 D).toMatrix).toBlocks₁₁ = ((x.2 D).toMatrix - (x.1 D).toMatrix).toBlocks₁₁ +
          ((y.2 D).toMatrix - (y.1 D).toMatrix).toBlocks₁₁ from Matrix.ext fun _ _ ↦
          add_sub_add_comm _ _ _ _, Matrix.mul_add, smul_add]
      map_smul' r x := by
        rw [RingHom.id_apply, Finset.smul_sum]; refine sum_congr rfl fun D _ ↦ ?_
        simp only [adjointDualQuad_def, show (((r • x).2 D).toMatrix -
          ((r • x).1 D).toMatrix).toBlocks₁₁ = r • ((x.2 D).toMatrix - (x.1 D).toMatrix).toBlocks₁₁
          from Matrix.ext fun _ _ ↦ (mul_sub r _ _).symm, Matrix.mul_smul,
          smul_comm (-(2 : ℝ)) r] }
  let L₀ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun x := (∑ D : ↥S, symmTraceInner (homogBiasQuadMat (d := d) D.1) ((x.1 D).toMatrix -
        (x.2 D).toMatrix)) + βTilde * ∑ D : ↥S, symmTraceInner ((x.1 D).toMatrix +
        (x.2 D).toMatrix) (cornerMat d)
      map_add' x y := by
        have h1 D : ((x + y).1 D).toMatrix = (x.1 D).toMatrix + (y.1 D).toMatrix := rfl
        have h2 D : ((x + y).2 D).toMatrix = (x.2 D).toMatrix + (y.2 D).toMatrix := rfl
        simp only [h1, h2, symmTraceInner_add_left, symmTraceInner_add_right,
          symmTraceInner_sub_right, sum_add_distrib, sum_sub_distrib]; ring
      map_smul' r x := by
        have h1 D : ((r • x).1 D).toMatrix = r • (x.1 D).toMatrix := rfl
        have h2 D : ((r • x).2 D).toMatrix = r • (x.2 D).toMatrix := rfl
        simp only [h1, h2, RingHom.id_apply, smul_eq_mul, symmTraceInner_sub_right,
          symmTraceInner_add_left, symmTraceInner_smul_left, symmTraceInner_smul_right,
          ← mul_sub, ← mul_add, ← mul_sum]; ring }
  let C : Set E := {x : E | ∀ D : ↥S, (x.1 D).toMatrix.PosSemidef ∧ (x.2 D).toMatrix.PosSemidef ∧
    (∀ k, symmTraceInner (x.2 D).toMatrix (H D k) ≤ 0) ∧
    (∀ k, symmTraceInner (x.1 D).toMatrix (H D k) ≤ 0)}
  have hC0 : (0 : E) ∈ C := fun _ ↦ ⟨.zero, .zero, fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hC_smul {x : E} (hx : x ∈ C) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ C := fun D ↦
    ⟨(hx D).1.smul ht, (hx D).2.1.smul ht,
     fun k ↦ symmTraceInner_smul_left t _ (H D k) ▸ mul_nonpos_of_nonneg_of_nonpos ht
       ((hx D).2.2.1 k),
     fun k ↦ symmTraceInner_smul_left t _ (H D k) ▸ mul_nonpos_of_nonneg_of_nonpos ht
       ((hx D).2.2.2 k)⟩
  have hC_add {x y : E} (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C := fun D ↦
    ⟨(hx D).1.add (hy D).1, (hx D).2.1.add (hy D).2.1,
     fun k ↦ symmTraceInner_add_left _ _ (H D k) ▸ add_nonpos ((hx D).2.2.1 k) ((hy D).2.2.1 k),
     fun k ↦ symmTraceInner_add_left _ _ (H D k) ▸ add_nonpos ((hx D).2.2.2 k) ((hy D).2.2.2 k)⟩
  let g₀ (v : F) : ℝ := (1 / 2 : ℝ) * ‖v + Y‖ ^ 2 - (1 / 2 : ℝ) * ‖Y‖ ^ 2
  let f (x : E) : EReal := if x ∈ C then (L₀ x : EReal) else ⊤
  let g (v : F) : EReal := (g₀ v : EReal)
  have hObj x : L₀ x + g₀ (A x) = relaxedBidualObj S Y (A x) βTilde (toFn x.1) (toFn x.2) := by
    rw [relaxedBidualObj_def]
    simp_rw [← Finset.sum_coe_sort S, hto]; simp only [L₀, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, g₀]; ring
  have hFeasOfC {x : E} (hx : x ∈ C) :
      IsRelaxedBidualFeasible S X (A x) (toFn x.1) (toFn x.2) :=
    isRelaxedBidualFeasible_iff.mpr
      ⟨by simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ← Finset.sum_coe_sort S]; exact sum_congr rfl fun D _ ↦ by simp [hto],
       fun D hD ↦ by simpa [hto _ ⟨D, hD⟩] using hx ⟨D, hD⟩⟩
  have hPack {Z sP sN} (hB : IsRelaxedBidualFeasible S X Z sP sN) : ∃ x ∈ C, A x = Z ∧
      L₀ x + g₀ (A x) = relaxedBidualObj S Y Z βTilde sP sN := by
    rw [isRelaxedBidualFeasible_iff] at hB
    let x : E := (fun D ↦ ofIsSymm (sP D.1) (psdSymm (hB.2 D.1 D.2).1),
      fun D ↦ ofIsSymm (sN D.1) (psdSymm (hB.2 D.1 D.2).2.1))
    have hAx : A x = Z := by
      rw [hB.1, ← Finset.sum_coe_sort S]; simp [A, x]
    refine ⟨x, fun D ↦ by simpa [x] using hB.2 D.1 D.2, hAx, ?_⟩
    rw [hObj x, hAx, relaxedBidualObj_def, relaxedBidualObj_def]
    congr 2 <;> refine sum_congr rfl fun D hD ↦ by simp [hto _ ⟨D, hD⟩, x]
  have hVal : fenchelPrimalVal f g A = ((sInf bidualSet : ℝ) : EReal) :=
    le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ by
      obtain ⟨_, ⟨Z, sP, sN, hB, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hbid_ne
        (EReal.coe_lt_coe_iff.mp hr); obtain ⟨x, hxC, _, heq⟩ := hPack hB
      exact (fenchelPrimalVal_le f g A x).trans
        (by simpa [f, g, hxC, ← EReal.coe_add, heq] using hlt.le))
      (le_fenchelPrimalVal_iff.mpr fun x ↦ if hxC : x ∈ C then by
        simpa [f, g, hxC, ← EReal.coe_add, hObj x] using csInf_le hbid_bdd
          ⟨_, _, _, hFeasOfC hxC, rfl⟩
        else by simp [f, g, hxC, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := fun ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb
      _ ↦ by
    have h1 : x₁ ∈ C := by_contra fun h ↦ by simp [f, h] at hx₁
    have h2 : x₂ ∈ C := by_contra fun h ↦ by simp [f, h] at hx₂
    simp only [Set.mem_ofPred_eq, f, h1, h2, ↓reduceIte, EReal.coe_le_coe_iff] at hx₁ hx₂
    change f (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    simp only [f, hC_add (hC_smul h1 ha) (hC_smul h2 hb), ↓reduceIte, EReal.coe_le_coe_iff, map_add,
      map_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]
  have hg_conv : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2} := fun ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb
      hab ↦ by
    simp only [Set.mem_ofPred_eq, g, g₀, EReal.coe_le_coe_iff] at hx₁ hx₂
    change g (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    have hsq : ‖a • x₁ + b • x₂ + Y‖ ^ 2 ≤ a * ‖x₁ + Y‖ ^ 2 + b * ‖x₂ + Y‖ ^ 2 := by
      have hd : 0 ≤ a * b * ‖(x₁ + Y) - (x₂ + Y)‖ ^ 2 := by positivity
      rw [norm_sub_sq_real] at hd
      rw [show a • x₁ + b • x₂ + Y = a • (x₁ + Y) + b • (x₂ + Y) by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul],
        norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, mul_pow, mul_pow, Matrix.frobenius_inner_smul_left,
        frobenius_inner_smul_right, starRingEnd_apply, star_trivial]
      have hid : a * ‖x₁ + Y‖ ^ 2 + b * ‖x₂ + Y‖ ^ 2 -
          (a ^ 2 * ‖x₁ + Y‖ ^ 2 + 2 * (a * (b * inner ℝ (x₁ + Y) (x₂ + Y))) +
            b ^ 2 * ‖x₂ + Y‖ ^ 2) =
          a * b * (‖x₁ + Y‖ ^ 2 - 2 * inner ℝ (x₁ + Y) (x₂ + Y) + ‖x₂ + Y‖ ^ 2) := by
        rw [show a = 1 - b by linarith]; ring
      linarith
    simp only [g, g₀, EReal.coe_le_coe_iff]; linarith [mul_le_mul_of_nonneg_left hx₁ ha,
      mul_le_mul_of_nonneg_left hx₂ hb, show a * ‖Y‖ ^ 2 + b * ‖Y‖ ^ 2 = ‖Y‖ ^ 2 by
        rw [← add_mul, hab, one_mul]]
  have hg₀_eq (v : Matrix (Fin N) (Fin d) ℝ) : g₀ v = (1 / 2 : ℝ) *
      (∑ n : Fin N, ∑ j : Fin d, (v n j + Y n j) ^ 2) - (1 / 2 : ℝ) * ‖Y‖ ^ 2 := by
    dsimp only [g₀]
    rw [← real_inner_self_eq_norm_sq (v + Y), Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.add_apply, ← sq]
  have hContG : Continuous g₀ := by
    simp_rw [funext hg₀_eq]
    have hsum {ι} (s : Finset ι) (φ : ι → Matrix (Fin N) (Fin d) ℝ → ℝ)
        (hφ : ∀ i ∈ s, Continuous (φ i)) : Continuous fun v ↦ ∑ i ∈ s, φ i v := by
      classical induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact continuous_add.comp ((hφ a (Finset.mem_insert_self _ _)).prodMk
          (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)))
    have hcoord (n : Fin N) (j : Fin d) :
        Continuous fun v : Matrix (Fin N) (Fin d) ℝ ↦ (v n j + Y n j) ^ 2 :=
      (continuous_pow 2).comp (continuous_add.comp
        (((continuous_id (X := Matrix (Fin N) (Fin d) ℝ)).matrix_elem n j).prodMk
          continuous_const))
    have h1 : Continuous fun v : Matrix (Fin N) (Fin d) ℝ ↦
        ∑ n : Fin N, ∑ j : Fin d, (v n j + Y n j) ^ 2 :=
      hsum Finset.univ _ fun n _ ↦ hsum Finset.univ _ fun j _ ↦ hcoord n j
    have h2 : Continuous fun v : Matrix (Fin N) (Fin d) ℝ ↦
        (1 / 2 : ℝ) * ∑ n : Fin N, ∑ j : Fin d, (v n j + Y n j) ^ 2 :=
      continuous_mul.comp (continuous_const.prodMk h1)
    exact continuous_sub.comp (h2.prodMk continuous_const)
  obtain ⟨yStar, -, hy_eq⟩ := exists_fenchelDual_attainment hf_conv hg_conv
    (hasFenchelQualification_iff.mpr ⟨fun x ↦ by dsimp [f]; split_ifs <;> simp, fun _ ↦
      EReal.coe_ne_bot _, 0, {v | g₀ v < 1}, 1, (isOpen_Iio.preimage hContG).mem_nhds (by
      simp [g₀]), by simp [f, hC0], fun _ hv ↦ EReal.coe_le_coe_iff.mpr hv.le⟩)
    (by rw [hVal]; exact EReal.coe_ne_bot _)
  let Lam : MatNd N d := Matrix.of fun n j ↦ -yStar (Matrix.single n j (1 : ℝ))
  have hyStar_eq v : yStar v = -⟪Lam, v⟫_ℝ := by
    have hv : v = ∑ n : Fin N, ∑ j : Fin d, v n j • Matrix.single n j (1 : ℝ) := by
      ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      ← sum_neg_distrib]
    exact sum_congr rfl fun n _ ↦ sum_congr rfl fun j _ ↦ by
      dsimp only [Lam]; rw [Matrix.of_apply]; ring
  have hg_conj : fenchelConjugate strongDualPairing g yStar = ((-dualObj Y Lam : ℝ) : EReal) := by
    have hid v : yStar v - g₀ v = -dualObj Y Lam - (1 / 2 : ℝ) * ‖v + Y + Lam‖ ^ 2 := by
      rw [dualObj_def, norm_add_sq_real (v + Y) Lam, norm_add_sq_real Lam Y, hyStar_eq,
        inner_add_left, real_inner_comm Lam v, real_inner_comm Lam Y]; dsimp [g₀]; ring
    refine le_antisymm (fenchelConjugate_le strongDualPairing fun v ↦ ?_) ?_
    · rw [strongDualPairing_apply]; dsimp only [g]; rw [← EReal.coe_sub, hid]
      exact EReal.coe_le_coe_iff.mpr (by linarith [sq_nonneg ‖v + Y + Lam‖])
    · have h0 := sub_le_fenchelConjugate strongDualPairing g (-(Lam + Y)) yStar
      rw [strongDualPairing_apply] at h0; dsimp only [g] at h0; rw [← EReal.coe_sub, hid] at h0
      simpa [show -(Lam + Y) + Y + Lam = 0 by abel] using h0
  have hf_conj_nn : 0 ≤ fenchelConjugate strongDualPairing f (-yStar.comp A) := by
    simpa [f, hC0] using sub_le_fenchelConjugate strongDualPairing f 0 (-yStar.comp A)
  have hf_conj_nt : fenchelConjugate strongDualPairing f (-yStar.comp A) ≠ ⊤ := fun ht ↦ by
    rw [hVal, hg_conj, ht, EReal.top_add_coe] at hy_eq; exact EReal.coe_ne_bot _ hy_eq
  have hCone_le {x : E} (hx : x ∈ C) : -yStar (A x) ≤ L₀ x := by
    by_contra! hgt; let c := (fenchelConjugate strongDualPairing f (-yStar.comp A)).toReal
    let t := (|c| + 1) / (-yStar (A x) - L₀ x)
    have ht : 0 ≤ t := div_nonneg (by positivity) (sub_pos.mpr hgt).le
    have hsub := sub_le_fenchelConjugate strongDualPairing f (t • x) (-yStar.comp A)
    rw [strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply, map_smul, map_smul,
      smul_eq_mul, ← EReal.coe_toReal hf_conj_nt (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0)
      hf_conj_nn)] at hsub; simp only [f, hC_smul hx ht, ↓reduceIte, map_smul, smul_eq_mul,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
    nlinarith [le_abs_self c, div_mul_cancel₀ (|c| + 1) (sub_pos.mpr hgt).ne']
  have hf_conj_0 : fenchelConjugate strongDualPairing f (-yStar.comp A) = 0 :=
    le_antisymm (fenchelConjugate_le strongDualPairing fun x ↦ if hx : x ∈ C then by
      simp only [strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply, f, hx,
        ↓reduceIte, ← EReal.coe_sub, EReal.coe_nonpos]; exact sub_nonpos.mpr (hCone_le hx)
      else by simp [strongDualPairing_apply, f, hx]) hf_conj_nn
  rw [hVal, hf_conj_0, hg_conj, zero_add, EReal.coe_neg, neg_neg, EReal.coe_eq_coe_iff] at hy_eq
  have hDual_ex : ∃ rNeg rPos, IsRelaxedDualFeasible S X βTilde Lam rNeg rPos := by
    have hadj_x (x : E) : -yStar (A x) = ∑ D : ↥S, symmTraceInner (homogDualQuadMat D.1 X Lam)
        ((x.2 D).toMatrix - (x.1 D).toMatrix) := by
      simp only [hyStar_eq, neg_neg, A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, inner_sum]
      exact sum_congr rfl fun D _ ↦ inner_adjointDualQuad (hS D.1 D.2) X Lam
        ((x.2 D).isSymm_toMatrix.sub (x.1 D).isSymm_toMatrix)
    have hBr (D : ↥S) (pos : Bool) : ∃ r : Option (Fin N) → ℝ, (∀ k, 0 ≤ r k) ∧ ((if pos then
        (1 : ℝ) else -1) • (homogDualQuadMat D.1 X Lam + homogBiasQuadMat (d := d) D.1) +
        (∑ k, r k • H D k) + βTilde • cornerMat d).PosSemidef := by
      let s : ℝ := if pos then 1 else -1
      have hsym := ((isSymm_dualQuadMat (hS D.1 D.2) X Lam).add (isSymm_biasQuadMat D.1)).smul s
      simpa only [homogDualQuadMat_def, homogBiasQuadMat_def, liftBlock_add, liftBlock_smul] using
        (liftBlock_lower_bound_iff D.1 X hsym βTilde).mp fun Z hZ ↦ by
          rw [isTrustRegionSDPFeasible_iff] at hZ
          let Zs := ofIsSymm Z (psdSymm hZ.1)
          let u : ↥S → SF d := fun D' ↦ if D' = D then Zs else 0
          let x : E := if pos then (u, 0) else (0, u)
          have hz k : symmTraceInner Z (H D k) ≤ 0 := (symmTraceInner_comm Z _).trans_le (hZ.2.2 k)
          have hle := hCone_le (x := x) fun D' ↦ by
            by_cases h : D' = D <;> cases pos <;> simp [x, u, h, Zs, Matrix.PosSemidef.zero, hZ.1,
              hz]
          have hsD {α} [AddCommMonoid α] (φ : ↥S → α) (h0 : ∀ D' ≠ D, φ D' = 0) :
              ∑ D' : ↥S, φ D' = φ D := Finset.sum_eq_single D (fun D' _ h ↦ h0 D' h) (by simp)
          have hL1 : -yStar (A x) = -s * symmTraceInner (homogDualQuadMat D.1 X Lam) Z := by
            rw [hadj_x, hsD _ (fun D' hD' ↦ by cases pos <;> simp [x, u, hD'])]
            cases pos <;> simp [x, u, Zs, s]
          have hL2 : L₀ x = s * symmTraceInner (homogBiasQuadMat (d := d) D.1) Z + βTilde := by
            dsimp only [L₀, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
            rw [hsD _ (fun D' hD' ↦ by cases pos <;> simp [x, u, hD']),
              hsD _ (fun D' hD' ↦ by cases pos <;> simp [x, u, hD'])]
            cases pos <;> simp [x, u, Zs, s, symmTraceInner_cornerMat_right, hZ.2.1]
          rw [hL1, hL2] at hle; rw [liftBlock_smul, liftBlock_add, symmTraceInner_smul_left,
            symmTraceInner_add_left, ← homogDualQuadMat_def, ← homogBiasQuadMat_def]; linarith
    choose rN hrN hpN using fun D : ↥S ↦ hBr D true
    choose rP hrP hpP using fun D : ↥S ↦ hBr D false
    exact ⟨fun D k ↦ if h : D ∈ S then rN ⟨D, h⟩ k else 0,
      fun D k ↦ if h : D ∈ S then rP ⟨D, h⟩ k else 0,
      isRelaxedDualFeasible_iff.mpr fun D hD ↦ ⟨by simpa [hD] using hrN ⟨D, hD⟩,
        by simpa [hD] using hrP ⟨D, hD⟩, by simpa [hD] using hpN ⟨D, hD⟩,
        by simpa [hD, neg_one_smul, sub_eq_add_neg, neg_add] using hpP ⟨D, hD⟩⟩⟩
  obtain ⟨rNeg, rPos, hDual_feas⟩ := hDual_ex
  have hStr : sSup dualSet = sInf bidualSet := le_antisymm hsup_le_inf (hy_eq ▸ le_csSup ⟨_, fun _
    ⟨_, _, _, hD', h⟩ ↦ h ▸ prop_bidual_weak_duality hS hD' (zero_isRelaxedBidualFeasible S X)⟩
    ⟨Lam, rNeg, rPos, hDual_feas, rfl⟩)
  choose δ₁ hδ₁_pos hδ₁_bd using fun D : ↥S ↦
    exists_pos_mul_norm_le_symmTraceInner_of_posDef (hSl₀ D.1 D.2).2.2.1
  choose δ₂ hδ₂_pos hδ₂_bd using fun D : ↥S ↦
    exists_pos_mul_norm_le_symmTraceInner_of_posDef (hSl₀ D.1 D.2).2.2.2
  have hseq (m : ℕ) : ∃ x ∈ C, L₀ x + g₀ (A x) < sInf bidualSet + 1 / ((m : ℝ) + 1) := by
    obtain ⟨_, ⟨Z, sP, sN, hB, rfl⟩, hZm⟩ := exists_lt_of_csInf_lt hbid_ne
      (lt_add_of_pos_right (sInf bidualSet) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
    obtain ⟨x, hxC, _, heq⟩ := hPack hB; exact ⟨x, hxC, heq.symm ▸ hZm⟩
  choose xSeq hxSeqC hxSeq_lt using hseq; let M : ℝ := sInf bidualSet + 1 - dualObj Y Lam₀
  let K : Set E := (Set.univ.pi fun D : ↥S ↦ Metric.closedBall 0 (M / δ₁ D)) ×ˢ
    (Set.univ.pi fun D : ↥S ↦ Metric.closedBall 0 (M / δ₂ D))
  have hxSeq_K (m : ℕ) : xSeq m ∈ K := by
    obtain ⟨hgap, h2_nn, h3_nn⟩ :=
      relaxedBidual_gap_bounds (Y := Y) hS hDual₀ (hFeasOfC (hxSeqC m))
    have hlt := hxSeq_lt m; rw [hObj (xSeq m)] at hlt
    have h1m : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    refine ⟨fun D _ ↦ mem_closedBall_zero_iff.mpr ((le_div_iff₀ (hδ₁_pos D)).mpr ?_),
      fun D _ ↦ mem_closedBall_zero_iff.mpr ((le_div_iff₀ (hδ₂_pos D)).mpr ?_)⟩
    · have h1 := hδ₁_bd D ((xSeq m).1 D) ((hxSeqC m D).1); rw [← hto] at h1
      linarith [single_le_sum h2_nn D.2, sum_nonneg h2_nn, sum_nonneg h3_nn,
        sq_nonneg ‖A (xSeq m) + Y + Lam₀‖]
    · have h2 := hδ₂_bd D ((xSeq m).2 D) ((hxSeqC m D).2.1); rw [← hto] at h2
      linarith [single_le_sum h3_nn D.2, sum_nonneg h2_nn, sum_nonneg h3_nn,
        sq_nonneg ‖A (xSeq m) + Y + Lam₀‖]
  obtain ⟨xStar, _, φ, hφ_mono, hφ_tend⟩ := ((isCompact_univ_pi fun _ ↦
    isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ ↦
    isCompact_closedBall _ _)).tendsto_subseq hxSeq_K
  have hxStarC : xStar ∈ C := fun D ↦ by
    have ht1 := ((continuous_apply D).comp continuous_fst).continuousAt.tendsto.comp hφ_tend
    have ht2 := ((continuous_apply D).comp continuous_snd).continuousAt.tendsto.comp hφ_tend
    have hcl (u : ℕ → SF d) l (hu : Tendsto u atTop (nhds l)) k (hk : ∀ m, symmTraceInner
        (u m).toMatrix (H D k) ≤ 0) : symmTraceInner l.toMatrix (H D k) ≤ 0 := by
      have hc : Continuous fun p : SF d ↦ inner ℝ p (ofIsSymm (H D k)
          (isSymm_trustRegionConstraintBlock D.1 X k)) := continuous_id.inner continuous_const
      simpa [inner_eq_symmTraceInner] using le_of_tendsto (hc.continuousAt.tendsto.comp hu)
        (Eventually.of_forall fun m ↦ by simpa [inner_eq_symmTraceInner] using hk m)
    exact ⟨(ProperCone.psdCone _).isClosed.mem_of_tendsto ht1 (Eventually.of_forall fun m ↦
      (hxSeqC (φ m) D).1), (ProperCone.psdCone _).isClosed.mem_of_tendsto ht2
      (Eventually.of_forall fun m ↦ (hxSeqC (φ m) D).2.1), fun k ↦ hcl _ _ ht2 k fun m ↦
      (hxSeqC (φ m) D).2.2.1 k, fun k ↦ hcl _ _ ht1 k fun m ↦ (hxSeqC (φ m) D).2.2.2 k⟩
  have htend : Tendsto (fun m : ℕ ↦ sInf bidualSet + 1 / ((φ m : ℝ) + 1)) atTop
      (nhds (sInf bidualSet)) := by
    simpa using (tendsto_const_nhds (x := sInf bidualSet)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hle_inf : L₀ xStar + g₀ (A xStar) ≤ sInf bidualSet := le_of_tendsto_of_tendsto
    ((L₀.continuous.add (hContG.comp A.continuous)).continuousAt.tendsto.comp hφ_tend) htend
    (Eventually.of_forall fun m ↦ (hxSeq_lt _).le)
  refine ⟨hStr, _, _, _, hFeasOfC hxStarC, ?_⟩; rw [hStr, ← hObj xStar]
  exact le_antisymm hle_inf (csInf_le hbid_bdd ⟨_, _, _, hFeasOfC hxStarC, hObj xStar ▸ rfl⟩)
/-- Optimal KKT relation `Z* = -Λ* - Y` under `HasRelaxedDualSlater`. -/
theorem prop_bidual_optimal_kkt {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)} (hS : ∀ D ∈ S,
    D.IsSymm) {X Y LamOpt : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} {rNegOpt rPosOpt : Matrix
    (Fin N) (Fin N) ℝ → Option (Fin N) → ℝ} {ZOpt : Matrix (Fin N) (Fin d) ℝ} {sPosOpt sNegOpt :
    Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ} (hSlater :
    HasRelaxedDualSlater S X βTilde) (hDualFeas : IsRelaxedDualFeasible S X βTilde LamOpt rNegOpt
    rPosOpt) (hDualOpt : ∀ (Lam : Matrix (Fin N) (Fin d) ℝ) (rNeg rPos : Matrix (Fin N) (Fin N) ℝ →
    Option (Fin N) → ℝ), IsRelaxedDualFeasible S X βTilde Lam rNeg rPos → dualObj Y Lam ≤ dualObj Y
    LamOpt) (hBidFeas : IsRelaxedBidualFeasible S X ZOpt sPosOpt sNegOpt) (hBidOpt : ∀ (Z : Matrix
    (Fin N) (Fin d) ℝ) (sPos sNeg : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit)
    ℝ), IsRelaxedBidualFeasible S X Z sPos sNeg → relaxedBidualObj S Y ZOpt βTilde sPosOpt sNegOpt ≤
    relaxedBidualObj S Y Z βTilde sPos sNeg) : ZOpt = -LamOpt - Y := by
  obtain ⟨_, Zs, sPs, sNs, hZs, hZeq⟩ := prop_bidual_strong_duality hS X Y hSlater
  exact eq_neg_sub_of_dualObj_eq_relaxedBidualObj hS hDualFeas hBidFeas <| le_antisymm
    (prop_bidual_weak_duality hS hDualFeas hBidFeas) ((hBidOpt Zs sPs sNs hZs).trans (by
      rw [hZeq]; exact csSup_le ⟨_, LamOpt, rNegOpt, rPosOpt, hDualFeas, rfl⟩ fun _
        ⟨Lam, rN, rP, hD', hv⟩ ↦ hv ▸ hDualOpt Lam rN rP hD'))
private lemma homogDualQuadMat_smul {d N : ℕ} (D : MatNN N) (X Lam : MatNd N d) (a : ℝ) :
    homogDualQuadMat D X (a • Lam) = a • homogDualQuadMat D X Lam := by
  rw [homogDualQuadMat_def, homogDualQuadMat_def, ← liftBlock_smul]; congr 1
  simp only [dualQuadMat_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_neg,
    smul_sub]
private lemma homogDualQuadMat_zero {d N : ℕ} (D : MatNN N) (X : MatNd N d) :
    homogDualQuadMat D X 0 = 0 := by ext (i | i) (j | j) <;> simp [homogDualQuadMat_def,
  dualQuadMat_def]
private lemma posDef_zero_one_diag_block {d N : ℕ} {D : MatNN N} (hDiag : ∀ n : Fin N, D n n = 0 ∨
    D n n = 1) (X : MatNd N d) {βTilde s : ℝ} (hs : s = 1 ∨ s = -1) (hβ : 2 * (N : ℝ) + 2 <
    βTilde) : let ε : ℝ := 1 / (2 * (∑ i : Fin d, (∑ n : Fin N, |X n i|) ^ 2 + 1))
    let r : Option (Fin N) → ℝ := fun k ↦ match k with | none => 2 * (N : ℝ) + 1 | some _ => ε
    (s • homogBiasQuadMat (d := d) D + (∑ k : Option (Fin N),
      r k • trustRegionConstraintBlock D X k) + βTilde • cornerMat d).PosDef := by
  intro ε r; let M := s • homogBiasQuadMat (d := d) D +
    (∑ k : Option (Fin N), r k • trustRegionConstraintBlock D X k) + βTilde • cornerMat d
  have hSr : (∑ k : Option (Fin N), r k • trustRegionConstraintBlock D X k).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]; exact sum_congr rfl fun k _ ↦ by
      rw [Matrix.transpose_smul, (isSymm_trustRegionConstraintBlock D X k).eq]
  have hMs : M.IsSymm := by
    rw [show M = s • liftBlock (biasQuadMat D) +
      (∑ k : Option (Fin N), r k • trustRegionConstraintBlock D X k) + βTilde • cornerMat d by
      simp only [M, homogBiasQuadMat_def]]
    exact (((isSymm_liftBlock (isSymm_biasQuadMat D)).smul s).add hSr).add
      ((isSymm_cornerMat d).smul βTilde)
  have hM_def : M = s • homogBiasQuadMat D + (r none • normBoundBlock d +
      ∑ n, r (some n) • signBoundBlock D X n) + βTilde • cornerMat d := by
    dsimp only [M]; rw [Fintype.sum_option, trustRegionConstraintBlock_none]
    simp_rw [trustRegionConstraintBlock_some]
  have htr : 0 ≤ D.trace ∧ D.trace ≤ N := ⟨sum_nonneg fun n _ ↦ by
    rcases hDiag n with h | h <;> simp [Matrix.diag_apply, h], (sum_le_sum (g := fun _ : Fin N ↦
    (1 : ℝ)) fun n _ ↦ by rcases hDiag n with h | h <;> norm_num [Matrix.diag_apply, h]).trans_eq
    (by simp)⟩
  have hM11 (u : Fin d → ℝ) :
      ∑ i, u i ^ 2 ≤ ∑ i, ∑ j, u i * M (.inl i) (.inl j) * u j := by
    have hE i j : M (.inl i) (.inl j) =
        (2 * s * D.trace + (2 * (N : ℝ) + 1)) * (if i = j then 1 else 0) := by
      rw [hM_def]; simp [r, homogBiasQuadMat_def, biasQuadMat_def, normBoundBlock_def,
        signBoundBlock_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;>
        ring
    simp only [hE, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ,
      ↓reduceIte]
    exact sum_le_sum fun i _ ↦ by rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (u i)]
  have hb : 2 * ∑ i : Fin d, M (.inl i) (.inr ()) ^ 2 < 1 := by
    have hε : 0 < ε := by positivity
    have hsum : (∑ i, M (.inl i) (.inr ()) ^ 2) ≤ ε ^ 2 * ∑ i, (∑ n, |X n i|) ^ 2 := by
      rw [mul_sum]; refine sum_le_sum fun i _ ↦ ?_
      rw [show M (.inl i) (.inr ()) = ε * ∑ n, (1 - 2 * D n n) * X n i by
        rw [hM_def]; simp [r, homogBiasQuadMat_def, normBoundBlock_def, signBoundBlock_def,
          Matrix.sum_apply, Matrix.smul_apply, mul_sum], mul_pow,
        ← sq_abs (∑ n, (1 - 2 * D n n) * X n i)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs
        _ _).trans <| sum_le_sum fun n _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (by
            rcases hDiag n with h | h <;> norm_num [h])) 2) (sq_nonneg _)
    have heps : 2 * ε * (∑ i : Fin d, (∑ n : Fin N, |X n i|) ^ 2 + 1) = 1 := by
      dsimp [ε]; field_simp
    have hss : 0 ≤ ∑ i : Fin d, (∑ n : Fin N, |X n i|) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg ε, mul_nonneg hε.le hss]
  have h22 : (1 : ℝ) ≤ M (.inr ()) (.inr ()) := by
    rw [hM_def]; simp [r, homogBiasQuadMat_def, normBoundBlock_def, signBoundBlock_def,
      Matrix.sum_apply, Matrix.smul_apply]; linarith
  exact posDef_block_of_quad_lower hMs hb hM11 h22
/-- Any 0/1-diagonal `S` satisfies `HasRelaxedDualSlater S X βTilde` for `2 * N + 2 < βTilde`. -/
theorem hasRelaxedDualSlater_of_zero_one_diag_of_large_beta {d N : ℕ} {S : Finset (Matrix (Fin N)
    (Fin N) ℝ)} (hDiag : ∀ D ∈ S, ∀ n : Fin N, D n n = 0 ∨ D n n = 1) (X : Matrix (Fin N) (Fin d)
    ℝ) {βTilde : ℝ} (hβ : 2 * (N : ℝ) + 2 < βTilde) : HasRelaxedDualSlater S X βTilde := by
  let r : MatNN N → Option (Fin N) → ℝ := fun _ k ↦ match k with
    | none => 2 * (N : ℝ) + 1 | some _ => 1 / (2 * (∑ i : Fin d, (∑ n : Fin N, |X n i|) ^ 2 + 1))
  have hpos k : 0 < r 0 k := by cases k <;> [linarith; positivity]
  refine hasRelaxedDualSlater_iff.mpr ⟨0, r, r, fun D hD ↦ ⟨hpos, hpos, ?_, ?_⟩⟩
  · simpa only [homogDualQuadMat_zero D X, zero_add, one_smul] using
      posDef_zero_one_diag_block (hDiag D hD) X (Or.inl rfl) hβ
  · simpa only [homogDualQuadMat_zero D X, neg_zero, zero_sub, neg_one_smul] using
      posDef_zero_one_diag_block (hDiag D hD) X (Or.inr rfl) hβ
/-- Explicit large-`β̃` Slater strict feasibility on `arrangementFinset X`. -/
theorem hasRelaxedDualSlater_arrangementFinset_of_large_beta {d N : ℕ} (X : Matrix (Fin N) (Fin d)
    ℝ) {βTilde : ℝ} (hβ : 2 * (N : ℝ) + 2 < βTilde) : HasRelaxedDualSlater (arrangementFinset X) X
    βTilde := hasRelaxedDualSlater_of_zero_one_diag_of_large_beta (fun _ hD n ↦ by
  rcases isSignDiag_iff.mp (mem_arrangementFinset_iff.mp hD) with ⟨w, _, rfl⟩
  by_cases h : 0 ≤ (X *ᵥ w) n <;> simp [signDiag_apply_eq, h]) X hβ
/-- Explicit large-`β̃` Slater strict feasibility on `strictArrangementFinset X`. -/
theorem hasRelaxedDualSlater_strictArrangementFinset_of_large_beta {d N : ℕ} (X : Matrix (Fin N)
    (Fin d) ℝ) {βTilde : ℝ} (hβ : 2 * (N : ℝ) + 2 < βTilde) : HasRelaxedDualSlater
    (strictArrangementFinset X) X βTilde := hasRelaxedDualSlater_of_zero_one_diag_of_large_beta
  (fun _ hD n ↦ by
    rcases isStrictSignDiag_iff.mp (mem_strictArrangementFinset_iff.mp hD) with ⟨w, rfl⟩
    by_cases h : 0 < (X *ᵥ w) n <;> simp [strictSignDiag_apply_eq, h]) X hβ
end RelaxedBidualProblem

section RegularizationThresholdsAndAlgorithm
/-- Monotonicity of `IsRelaxedDualFeasible` with respect to `βTilde`. -/
theorem isRelaxedDualFeasible_mono {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)} {X Lam :
    Matrix (Fin N) (Fin d) ℝ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {rNeg rPos : Matrix (Fin N) (Fin N) ℝ →
    Option (Fin N) → ℝ} (h1 : IsRelaxedDualFeasible S X β₁ Lam rNeg rPos) : IsRelaxedDualFeasible S
    X β₂ Lam rNeg rPos := isRelaxedDualFeasible_iff.mpr fun D hD ↦ by
  have hF := isRelaxedDualFeasible_iff.mp h1 D hD
  have hd := (posSemidef_cornerMat d).smul (sub_nonneg.mpr hβ)
  refine ⟨hF.1, hF.2.1, ?_, ?_⟩
  · convert hF.2.2.1.add hd using 1; rw [sub_smul]; abel
  · convert hF.2.2.2.add hd using 1; rw [sub_smul]; abel
/-- Monotonicity of `IsRegLowerFeasible` in `βTilde`. -/
theorem isRegLowerFeasible_mono {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)} {X : Matrix
    (Fin N) (Fin d) ℝ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (h1 : IsRegLowerFeasible S X β₁) :
    IsRegLowerFeasible S X β₂ :=
  let ⟨L, rN, rP, hF⟩ := isRegLowerFeasible_iff.mp h1
  isRegLowerFeasible_iff.mpr ⟨L, rN, rP, isRelaxedDualFeasible_mono hβ hF⟩
/-- Monotonicity of `IsRegFixedFeasible` in `βTilde`. -/
theorem isRegFixedFeasible_mono {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)} {X M : Matrix
    (Fin N) (Fin d) ℝ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (h1 : IsRegFixedFeasible S X M β₁) :
    IsRegFixedFeasible S X M β₂ :=
  let ⟨rN, rP, hF⟩ := isRegFixedFeasible_iff.mp h1
  isRegFixedFeasible_iff.mpr ⟨rN, rP, isRelaxedDualFeasible_mono hβ hF⟩
private lemma exists_relaxedDualSlater_of_fixed {d N : ℕ} {S : Finset (MatNN N)} (hS : ∀ D ∈ S,
    D.IsSymm) (X M : MatNd N d) : ∃ (βTilde : ℝ) (rNeg rPos : MatNN N → Option (Fin N) → ℝ),
    ∀ D ∈ S, (∀ k, 0 < rNeg D k) ∧ (∀ k, 0 < rPos D k) ∧ (homogDualQuadMat D X M +
      homogBiasQuadMat (d := d) D + (∑ k, rNeg D k • trustRegionConstraintBlock D X k) +
      βTilde • cornerMat d).PosDef ∧ (-(homogDualQuadMat D X M) - homogBiasQuadMat (d := d) D +
      (∑ k, rPos D k • trustRegionConstraintBlock D X k) + βTilde • cornerMat d).PosDef := by
  classical
  choose rN γN hrN hN using fun D : ↥S ↦ exists_liftBlock_dualSlater
    ((isSymm_dualQuadMat (hS D.1 D.2) X M).add (isSymm_biasQuadMat D.1)) D.1 X
  choose rP γP hrP hP using fun D : ↥S ↦ exists_liftBlock_dualSlater
    ((isSymm_dualQuadMat (hS D.1 D.2) X M).add (isSymm_biasQuadMat D.1)).neg D.1 X
  let β : ℝ := ∑ D : ↥S, (|γN D| + |γP D|)
  refine ⟨β, fun D k ↦ if h : D ∈ S then rN ⟨D, h⟩ k else 0,
    fun D k ↦ if h : D ∈ S then rP ⟨D, h⟩ k else 0, fun D hD ↦ ?_⟩
  have hle := single_le_sum (f := fun x : ↥S ↦ |γN x| + |γP x|) (fun _ _ ↦ by positivity)
    (mem_univ ⟨D, hD⟩)
  refine ⟨fun k ↦ by simpa [hD] using hrN ⟨D, hD⟩ k,
    fun k ↦ by simpa [hD] using hrP ⟨D, hD⟩ k, ?_, ?_⟩
  · convert (hN ⟨D, hD⟩).add_posSemidef ((posSemidef_cornerMat d).smul (sub_nonneg.mpr
      (by linarith [le_abs_self (γN ⟨D, hD⟩), abs_nonneg (γP ⟨D, hD⟩)] : γN ⟨D, hD⟩ ≤ β)))
      using 1
    simp only [hD, ↓reduceDIte, homogDualQuadMat_def, homogBiasQuadMat_def, ← liftBlock_add,
      sub_smul]; abel
  · convert (hP ⟨D, hD⟩).add_posSemidef ((posSemidef_cornerMat d).smul (sub_nonneg.mpr
      (by linarith [le_abs_self (γP ⟨D, hD⟩), abs_nonneg (γN ⟨D, hD⟩)] : γP ⟨D, hD⟩ ≤ β)))
      using 1
    simp only [hD, ↓reduceDIte, homogDualQuadMat_def, homogBiasQuadMat_def, sub_smul]
    rw [sub_eq_add_neg, ← liftBlock_neg, ← liftBlock_neg, ← liftBlock_add, ← neg_add]; abel
/-- Every fixed matrix `M` is feasible in `(cvx_nn:d_relax)` for sufficiently large `β̃`. -/
theorem exists_isRegFixedFeasible_of_isSymm {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hS : ∀ D ∈ S, D.IsSymm) (X M : Matrix (Fin N) (Fin d) ℝ) : ∃ βTilde : ℝ,
    IsRegFixedFeasible S X M βTilde :=
  let ⟨β, rN, rP, h⟩ := exists_relaxedDualSlater_of_fixed hS X M
  ⟨β, isRegFixedFeasible_iff.mpr ⟨rN, rP, isRelaxedDualFeasible_iff.mpr fun D hD ↦
    ⟨fun k ↦ (h D hD).1 k |>.le, fun k ↦ (h D hD).2.1 k |>.le,
      (h D hD).2.2.1.posSemidef, (h D hD).2.2.2.posSemidef⟩⟩⟩
/-- `(cvx_nn:d_relax)` is always feasible for sufficiently large `β̃`. -/
theorem exists_isRegLowerFeasible_of_isSymm {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hS : ∀ D ∈ S, D.IsSymm) (X : Matrix (Fin N) (Fin d) ℝ) : ∃ βTilde : ℝ,
    IsRegLowerFeasible S X βTilde :=
  let ⟨β, h⟩ := exists_isRegFixedFeasible_of_isSymm hS X 0
  let ⟨rN, rP, hF⟩ := isRegFixedFeasible_iff.mp h
  ⟨β, isRegLowerFeasible_iff.mpr ⟨0, rN, rP, hF⟩⟩
/-- Lower threshold `β̃₁ ≥ 0` whenever `S` is nonempty. -/
theorem regLowerThreshold_nonneg {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hS : S.Nonempty) (X : Matrix (Fin N) (Fin d) ℝ) : 0 ≤ regLowerThreshold S X := by
  rw [regLowerThreshold_def]
  exact Real.sInf_nonneg fun _ hm ↦
    let ⟨_, _, _, hF⟩ := isRegLowerFeasible_iff.mp hm; nonneg_of_isRelaxedDualFeasible hS hF
/-- Any feasible `β̃` bounds `regLowerThreshold S X` from above. -/
theorem regLowerThreshold_le_of_feasible {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hS : S.Nonempty) {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} (h : IsRegLowerFeasible S X
    βTilde) : regLowerThreshold S X ≤ βTilde := by
  rw [regLowerThreshold_def]
  exact csInf_le ⟨0, fun _ hm ↦
    let ⟨_, _, _, hF⟩ := isRegLowerFeasible_iff.mp hm; nonneg_of_isRelaxedDualFeasible hS hF⟩ h
/-- Below `β̃₁`, `(cvx_nn:d_relax)` is infeasible. -/
theorem not_isRegLowerFeasible_of_lt {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hS : S.Nonempty) {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} (hlt : βTilde <
    regLowerThreshold S X) : ¬ IsRegLowerFeasible S X βTilde :=
  fun h ↦ not_le.mpr hlt (regLowerThreshold_le_of_feasible hS h)
/-- Strictly above `β̃₁`, `(cvx_nn:d_relax)` is feasible. -/
theorem isRegLowerFeasible_of_gt {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)} (hSymm : ∀ D ∈
    S, D.IsSymm) {X : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} (hgt :
    regLowerThreshold S X < βTilde) : IsRegLowerFeasible S X βTilde := by
  rw [regLowerThreshold_def] at hgt
  let ⟨β₀, hβ₀⟩ := exists_isRegLowerFeasible_of_isSymm hSymm X
  let ⟨_, hβ', hlt⟩ := exists_lt_of_csInf_lt ⟨β₀, hβ₀⟩ hgt
  exact isRegLowerFeasible_mono hlt.le hβ'
/-- Strictly above `β̃₁`, Slater strict feasibility holds for `(cvx_nn:d_relax)`. -/
theorem hasRelaxedDualSlater_of_gt_regLowerThreshold {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N)
    ℝ)} (hSymm : ∀ D ∈ S, D.IsSymm) (X : Matrix (Fin N) (Fin d) ℝ) {βTilde : ℝ} (hgt :
    regLowerThreshold S X < βTilde) : HasRelaxedDualSlater S X βTilde := by
  let β' := (regLowerThreshold S X + βTilde) / 2
  obtain ⟨L₁, rN₁, rP₁, hF₁⟩ := isRegLowerFeasible_iff.mp
    (isRegLowerFeasible_of_gt hSymm (X := X) (βTilde := β') (by dsimp [β']; linarith))
  rw [isRelaxedDualFeasible_iff] at hF₁
  obtain ⟨β₀, rN₀, rP₀, hSl₀⟩ := exists_relaxedDualSlater_of_fixed hSymm X 0
  let t := min (1 / 2) ((βTilde - β') / (|β₀ - β'| + 1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (by dsimp [β']; linarith) (by positivity))
  have ht1 : 0 < 1 - t := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
  have hd : 0 ≤ βTilde - ((1 - t) * β' + t * β₀) := by
    have : t * (|β₀ - β'| + 1) ≤ βTilde - β' := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [le_abs_self (β₀ - β')]
  refine hasRelaxedDualSlater_iff.mpr ⟨(1 - t) • L₁, fun D k ↦ (1 - t) * rN₁ D k + t * rN₀ D k,
    fun D k ↦ (1 - t) * rP₁ D k + t * rP₀ D k, fun D hD ↦ ⟨
      fun k ↦ add_pos_of_nonneg_of_pos (mul_nonneg ht1.le ((hF₁ D hD).1 k))
        (mul_pos ht ((hSl₀ D hD).1 k)),
      fun k ↦ add_pos_of_nonneg_of_pos (mul_nonneg ht1.le ((hF₁ D hD).2.1 k))
        (mul_pos ht ((hSl₀ D hD).2.1 k)), ?_, ?_⟩⟩
  · convert (((hSl₀ D hD).2.2.1.smul ht).add_posSemidef
      ((hF₁ D hD).2.2.1.smul ht1.le)).add_posSemidef ((posSemidef_cornerMat d).smul hd) using 1
    simp only [homogDualQuadMat_smul, homogDualQuadMat_zero D X, zero_add, add_smul, smul_add,
      sum_add_distrib, smul_smul, Finset.smul_sum]; module
  · convert (((hSl₀ D hD).2.2.2.smul ht).add_posSemidef
      ((hF₁ D hD).2.2.2.smul ht1.le)).add_posSemidef ((posSemidef_cornerMat d).smul hd) using 1
    simp only [homogDualQuadMat_smul, homogDualQuadMat_zero D X, neg_zero, zero_sub, add_smul,
      smul_add, smul_sub, smul_neg, sum_add_distrib, smul_smul, Finset.smul_sum]; module
/-- Strong duality and attainment for `(cvx_nn:bidual)` strictly above `β̃₁`. -/
theorem bidual_strong_duality_of_gt_regLowerThreshold {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N)
    ℝ)} (hSymm : ∀ D ∈ S, D.IsSymm) (X Y : Matrix (Fin N) (Fin d) ℝ) {βTilde : ℝ} (hgt :
    regLowerThreshold S X < βTilde) :
    let dualSet : Set ℝ := {v : ℝ | ∃ (Lam : Matrix (Fin N) (Fin d) ℝ) (rNeg rPos : Matrix (Fin N)
      (Fin N) ℝ → Option (Fin N) → ℝ), IsRelaxedDualFeasible S X βTilde Lam rNeg rPos ∧ dualObj Y
      Lam = v}
    let bidualSet : Set ℝ := {v : ℝ | ∃ (Z : Matrix (Fin N) (Fin d) ℝ) (sPos sNeg : Matrix (Fin N)
      (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ), IsRelaxedBidualFeasible S X Z sPos sNeg ∧
      relaxedBidualObj S Y Z βTilde sPos sNeg = v}
    sSup dualSet = sInf bidualSet ∧ ∃ (Z : Matrix (Fin N) (Fin d) ℝ) (sPos sNeg : Matrix (Fin N)
      (Fin N) ℝ → Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ), IsRelaxedBidualFeasible S X Z sPos sNeg ∧
      relaxedBidualObj S Y Z βTilde sPos sNeg = sSup dualSet :=
  prop_bidual_strong_duality hSymm X Y (hasRelaxedDualSlater_of_gt_regLowerThreshold hSymm X hgt)
/-- Upper threshold `β̃₂^* ≥ 0` whenever `S` is nonempty. -/
theorem regUpperThreshold_nonneg {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hS : S.Nonempty) (X Y : Matrix (Fin N) (Fin d) ℝ) : 0 ≤ regUpperThreshold S X Y := by
  rw [regUpperThreshold_def]
  exact Real.sInf_nonneg fun _ hm ↦
    let ⟨_, _, hF⟩ := isRegFixedFeasible_iff.mp hm; nonneg_of_isRelaxedDualFeasible hS hF
/-- Lower threshold is bounded above by the upper threshold (`β̃₁ ≤ β̃₂^*`). -/
theorem regLowerThreshold_le_regUpperThreshold {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hS : S.Nonempty) (hSymm : ∀ D ∈ S, D.IsSymm) (X Y : Matrix (Fin N) (Fin d) ℝ) :
    regLowerThreshold S X ≤ regUpperThreshold S X Y := by
  rw [regLowerThreshold_def, regUpperThreshold_def]
  let ⟨β₀, hβ₀⟩ := exists_isRegFixedFeasible_of_isSymm hSymm X (-Y)
  exact csInf_le_csInf ⟨0, fun _ hm ↦
      let ⟨_, _, _, hF⟩ := isRegLowerFeasible_iff.mp hm; nonneg_of_isRelaxedDualFeasible hS hF⟩
    ⟨β₀, hβ₀⟩ fun _ hm ↦ let ⟨rN, rP, hF⟩ := isRegFixedFeasible_iff.mp hm
      isRegLowerFeasible_iff.mpr ⟨-Y, rN, rP, hF⟩
/-- Any feasible `β̃` for `-Y` bounds `regUpperThreshold S X Y` from above. -/
theorem regUpperThreshold_le_of_feasible {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hS : S.Nonempty) {X Y : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} (h : IsRegFixedFeasible S X
    (-Y) βTilde) : regUpperThreshold S X Y ≤ βTilde := by
  rw [regUpperThreshold_def]
  exact csInf_le ⟨0, fun _ hm ↦
    let ⟨_, _, hF⟩ := isRegFixedFeasible_iff.mp hm; nonneg_of_isRelaxedDualFeasible hS hF⟩ h
/-- Below `β̃₂^*`, `Λ = -Y` is infeasible in `(cvx_nn:d_relax)`. -/
theorem not_isRegFixedFeasible_of_lt {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hS : S.Nonempty) {X Y : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} (hlt : βTilde <
    regUpperThreshold S X Y) : ¬ IsRegFixedFeasible S X (-Y) βTilde :=
  fun h ↦ not_le.mpr hlt (regUpperThreshold_le_of_feasible hS h)
/-- Strictly above `β̃₂^*`, `Λ = -Y` is feasible in `(cvx_nn:d_relax)`. -/
theorem isRegFixedFeasible_of_gt {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)} (hSymm : ∀ D ∈
    S, D.IsSymm) {X Y : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} (hgt : regUpperThreshold S X Y <
    βTilde) : IsRegFixedFeasible S X (-Y) βTilde := by
  rw [regUpperThreshold_def] at hgt
  let ⟨β₀, hβ₀⟩ := exists_isRegFixedFeasible_of_isSymm hSymm X (-Y)
  let ⟨_, hβ', hlt⟩ := exists_lt_of_csInf_lt ⟨β₀, hβ₀⟩ hgt
  exact isRegFixedFeasible_mono hlt.le hβ'
/-- When `Λ = -Y` is feasible, it attains the global dual maximum value `0`. -/
theorem dualOptVal_zero_of_isRegFixedFeasible {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    {X Y : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} (hFix : IsRegFixedFeasible S X (-Y) βTilde) :
    (∃ rNeg rPos, IsRelaxedDualFeasible S X βTilde (-Y) rNeg rPos ∧ dualObj Y (-Y) = 0) ∧ ∀ Lam
    rNeg rPos, IsRelaxedDualFeasible S X βTilde Lam rNeg rPos → dualObj Y Lam ≤ 0 :=
  let ⟨rN, rP, hF⟩ := isRegFixedFeasible_iff.mp hFix
  ⟨⟨rN, rP, hF, by simp [dualObj_def]⟩, fun Lam _ _ _ ↦ dualObj_nonpos Y Lam⟩
/-- `dualObj Y Lam = 0` holds iff `Lam = -Y`. -/
theorem dualObj_eq_zero_iff_eq_neg {d N : ℕ} (Y Lam : Matrix (Fin N) (Fin d) ℝ) :
    dualObj Y Lam = 0 ↔ Lam = -Y := by
  rw [dualObj_def, neg_mul, neg_eq_zero, mul_eq_zero, or_iff_right (by norm_num),
    sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg]
/-- Dual optimal value `0` is attained iff `IsRegFixedFeasible S X (-Y) βTilde`. -/
theorem exists_dualObj_eq_zero_iff_isRegFixedFeasible {d N : ℕ}
    (S : Finset (Matrix (Fin N) (Fin N) ℝ)) (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) :
    (∃ Lam rNeg rPos, IsRelaxedDualFeasible S X βTilde Lam rNeg rPos ∧ dualObj Y Lam = 0) ↔
      IsRegFixedFeasible S X (-Y) βTilde := by
  rw [isRegFixedFeasible_iff]
  exact ⟨fun ⟨Lam, rN, rP, hF, h0⟩ ↦ ⟨rN, rP, (dualObj_eq_zero_iff_eq_neg Y Lam).mp h0 ▸ hF⟩,
   fun ⟨rN, rP, hF⟩ ↦ ⟨-Y, rN, rP, hF, (dualObj_eq_zero_iff_eq_neg Y (-Y)).mpr rfl⟩⟩
/-- Above `β̃₂^*`, `Λ = -Y` is dual-optimal with value `0` and leaves particles fixed. -/
theorem dualOpt_fixed_of_gt_regUpperThreshold {d N : ℕ} {S : Finset (Matrix (Fin N) (Fin N) ℝ)}
    (hSymm : ∀ D ∈ S, D.IsSymm) (X Y : Matrix (Fin N) (Fin d) ℝ) {βTilde α γ₁ γ₂ : ℝ} (hgt :
    regUpperThreshold S X Y < βTilde) : ∃ rNeg rPos, IsRelaxedDualFeasible S X βTilde (-Y) rNeg
    rPos ∧ dualObj Y (-Y) = 0 ∧ (∀ Lam rN rP, IsRelaxedDualFeasible S X βTilde Lam rN rP → dualObj
    Y Lam ≤ 0) ∧ (cnwdStep X Y βTilde α γ₁ γ₂ (some (-Y))).1 = X :=
  let ⟨⟨rN, rP, hF, h0⟩, hle⟩ := dualOptVal_zero_of_isRegFixedFeasible (isRegFixedFeasible_of_gt
    hSymm hgt)
  ⟨rN, rP, hF, h0, hle, by simp [cnwdStep_some]⟩
/-- Explicit update for `cnwdStep` in the feasible (`some Lam`) branch. -/
theorem cnwdStep_some_eq {d N : ℕ} (X Y Lam : Matrix (Fin N) (Fin d) ℝ) (βTilde α γ₁ γ₂ : ℝ) :
    cnwdStep X Y βTilde α γ₁ γ₂ (some Lam) = (X + α • (Lam + Y), γ₁ * βTilde) :=
  cnwdStep_some X Y Lam βTilde α γ₁ γ₂
/-- In the infeasible (`none`) branch, `cnwdStep` fixes `X` and scales `β̃` by `γ₂⁻¹`. -/
theorem cnwdStep_none_fixed {d N : ℕ} (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde α γ₁ γ₂ : ℝ) :
    cnwdStep X Y βTilde α γ₁ γ₂ none = (X, γ₂⁻¹ * βTilde) :=
  cnwdStep_none X Y βTilde α γ₁ γ₂
/-- Evaluating `cnwdStep` at `some (-Y)` keeps particles fixed (`X_next = X`). -/
theorem cnwdStep_some_neg_rhs {d N : ℕ} (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde α γ₁ γ₂ : ℝ) :
    (cnwdStep X Y βTilde α γ₁ γ₂ (some (-Y))).1 = X := by simp [cnwdStep_some]
/-- In the feasible branch with `0 < β̃` and `γ₁ < 1`, `cnwdStep` strictly decreases `β̃`. -/
theorem cnwdStep_beta_decay_of_some {d N : ℕ} (X Y Lam : Matrix (Fin N) (Fin d) ℝ) {βTilde α γ₁ γ₂
    : ℝ} (hβ : 0 < βTilde) (hγ₁ : γ₁ < 1) : (cnwdStep X Y βTilde α γ₁ γ₂ (some Lam)).2 < βTilde :=
  by simpa [cnwdStep_some] using mul_lt_of_lt_one_left hβ hγ₁
/-- In the infeasible branch with `0 < β̃` and `0 < γ₂ < 1`, `cnwdStep` strictly increases `β̃`. -/
theorem cnwdStep_beta_inflate_of_none {d N : ℕ} (X Y : Matrix (Fin N) (Fin d) ℝ) {βTilde α γ₁ γ₂ :
    ℝ} (hβ : 0 < βTilde) (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ < 1) : βTilde < (cnwdStep X Y βTilde α γ₁ γ₂
    none).2 := by simpa [cnwdStep_none] using lt_mul_of_one_lt_left hβ ((one_lt_inv₀ hγ₂0).mpr hγ₂1)
end RegularizationThresholdsAndAlgorithm

end Papers.arxiv_2205_13098
