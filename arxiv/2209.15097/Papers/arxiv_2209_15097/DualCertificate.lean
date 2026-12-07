module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v2), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.Model

import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# KKT Dual Certificate, Rank-One Block Construction, and Quadratic Decomposition for LA-SDP

Deterministic dual certificate optimality and uniqueness theory, explicit rank-one block dual
construction, nullspace annihilation, and quadratic form decompositions for the Likelihood-Adjusted
Semidefinite Program (LA-SDP), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **KKT dual certificate and deterministic uniqueness**: `dualSlackMatrix`,
   `IsDualCertificate`, `lasdpObjective_le_dual`, `lasdpObjective_clusterLiftedMatrix_eq_dual`,
   `InOrthogonalSpan`, `orthogonalSpanSubspace`, `inOrthogonalSpan_iff_inner_eq_zero`,
   `dual_certificate_unique_maximizer`, and `dual_certificate_unique_maximizer_of_pos`.
2. **Explicit rank-one block dual construction**: `dualAlpha`, `blockTargetVec`,
   `blockTargetVec_self_eq_zero`, `blockTargetVec_offDiag_eq`, `blockTargetVec_laSimMatrix_eq`,
   `sum_blockTargetVec_comm`, `blockRankOneB`, `isHermitian_blockRankOneB`,
   `blockRankOneB_nonneg_and_pos`, `dualSlackMatrix_mulVec_indicator_eq_zero`, and
   `isDualCertificate_of_blockTargetVec_pos`.
3. **Quadratic form decompositions on the orthogonal complement**:
   `dotProduct_dualSlackMatrix_mulVec_eq`, `dotProduct_laSimMatrix_mulVec_eq`,
   `dotProduct_blockRankOneB_mulVec_eq`, and `sum_v_mul_blockTargetVec_eq`.

## Main declarations

- `Papers.«arxiv-2209.15097».dualSlackMatrix`, `Papers.«arxiv-2209.15097».IsDualCertificate`,
  `Papers.«arxiv-2209.15097».lasdpObjective_le_dual`,
  `Papers.«arxiv-2209.15097».dual_certificate_unique_maximizer`.
- `Papers.«arxiv-2209.15097».dualAlpha`, `Papers.«arxiv-2209.15097».blockTargetVec`,
  `Papers.«arxiv-2209.15097».blockRankOneB`,
  `Papers.«arxiv-2209.15097».dualSlackMatrix_mulVec_indicator_eq_zero`,
  `Papers.«arxiv-2209.15097».isDualCertificate_of_blockTargetVec_pos`.
- `Papers.«arxiv-2209.15097».dotProduct_dualSlackMatrix_mulVec_eq`,
  `Papers.«arxiv-2209.15097».dotProduct_laSimMatrix_mulVec_eq`,
  `Papers.«arxiv-2209.15097».dotProduct_blockRankOneB_mulVec_eq`,
  `Papers.«arxiv-2209.15097».sum_v_mul_blockTargetVec_eq`.
-/

public section

open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2209_15097

/-! ### 1. KKT Dual Certificate, Weak Duality, and Deterministic Uniqueness -/

section DualCertificateAndUniqueness

/-- Dual slack matrix
`W_k = lam • I_n + (1 / 2) • (alpha 1_nᵀ + 1_n alphaᵀ) - A_k - B_k`. -/
noncomputable def dualSlackMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (alpha : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  lam • 1 + (1 / 2 : ℝ) •
    (Matrix.vecMulVec alpha (fun _ ↦ 1) + Matrix.vecMulVec (fun _ ↦ 1) alpha) - A - B

/-- Definitional unfolding of `dualSlackMatrix`. -/
lemma dualSlackMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (alpha : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    dualSlackMatrix A lam alpha B = lam • 1 + (1 / 2 : ℝ) •
      (Matrix.vecMulVec alpha (fun _ ↦ 1) + Matrix.vecMulVec (fun _ ↦ 1) alpha) - A - B := by rfl

/-- Entrywise evaluation of `dualSlackMatrix`. -/
@[simp, grind =] lemma dualSlackMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (alpha : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    dualSlackMatrix A lam alpha B i j =
      (if i = j then lam else 0) + (1 / 2 : ℝ) * (alpha i + alpha j) - A i j - B i j := by
  simp only [dualSlackMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one, one_mul, mul_ite, mul_zero]

/-- `dualSlackMatrix A lam alpha B` is Hermitian (symmetric) whenever `A` and `B` are Hermitian. -/
theorem isHermitian_dualSlackMatrix {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (lam : ℝ) (alpha : Fin n → ℝ) :
    (dualSlackMatrix A lam alpha B).IsHermitian := by
  ext i j
  have hAji : A j i = A i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hA i) j
  have hBji : B j i = B i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hB i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, dualSlackMatrix_apply, hAji, hBji]
  by_cases hij : i = j <;> simp [hij, eq_comm, add_comm]

/-- KKT dual certificate predicate for LA-SDP at cluster partition `G`:
entrywise nonnegativity of `B`, positive semidefiniteness of each dual slack `W_k`, and
complementary slackness `tr(W_k Z_k^*) = 0` and `tr(B_k Z_k^*) = 0`. -/
@[expose] def IsDualCertificate {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (alpha : Fin n → ℝ)
    (B : Fin K → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k i j, 0 ≤ B k i j) ∧ (∀ k, (dualSlackMatrix (A k) lam alpha (B k)).PosSemidef) ∧
  (∀ k, (dualSlackMatrix (A k) lam alpha (B k) * clusterLiftedMatrix G k).trace = 0) ∧
  (∀ k, (B k * clusterLiftedMatrix G k).trace = 0)

/-- Definitional unfolding of `IsDualCertificate`. -/
lemma isDualCertificate_def {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (alpha : Fin n → ℝ)
    (B : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    IsDualCertificate G A lam alpha B =
      ((∀ k i j, 0 ≤ B k i j) ∧ (∀ k, (dualSlackMatrix (A k) lam alpha (B k)).PosSemidef) ∧
      (∀ k, (dualSlackMatrix (A k) lam alpha (B k) * clusterLiftedMatrix G k).trace = 0) ∧
      (∀ k, (B k * clusterLiftedMatrix G k).trace = 0)) := by rfl

/-- Characterization of `IsDualCertificate`. -/
@[grind =] lemma isDualCertificate_iff {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (alpha : Fin n → ℝ)
    (B : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    IsDualCertificate G A lam alpha B ↔
      (∀ k i j, 0 ≤ B k i j) ∧ (∀ k, (dualSlackMatrix (A k) lam alpha (B k)).PosSemidef) ∧
      (∀ k, (dualSlackMatrix (A k) lam alpha (B k) * clusterLiftedMatrix G k).trace = 0) ∧
      (∀ k, (B k * clusterLiftedMatrix G k).trace = 0) := Iff.rfl

private lemma trace_mul_eq_sum_mul {n : ℕ} {M Z : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : (M * Z).trace = ∑ i : Fin n, ∑ j : Fin n, M i j * Z i j :=
  (kmeansSDPObjective_eq_trace_mul hM).symm

private lemma lasdp_duality_identity {n K : ℕ} {A B Z : Fin K → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ k, (A k).IsHermitian) (hB : ∀ k, (B k).IsHermitian)
    (hZ : IsLASDPFeasible n K Z) (lam : ℝ) (alpha : Fin n → ℝ) :
    lasdpObjective A Z = lam * K + (∑ i : Fin n, alpha i) -
      (∑ k : Fin K, (dualSlackMatrix (A k) lam alpha (B k) * Z k).trace) -
      (∑ k : Fin K, (B k * Z k).trace) := by
  rcases hZ with ⟨hpsd, htr, hrow, _⟩
  have hW (k : Fin K) : (dualSlackMatrix (A k) lam alpha (B k)).IsHermitian :=
    isHermitian_dualSlackMatrix (hA k) (hB k) lam alpha
  have hdiag : ∀ k : Fin K, (∑ i : Fin n, ∑ j : Fin n, (if i = j then lam else 0) * Z k i j) =
      lam * (Z k).trace := fun k ↦ by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hij ↦ by simp [hij.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rfl
  have h1 : ∀ k : Fin K,
      ((∑ i, ∑ j, dualSlackMatrix (A k) lam alpha (B k) i j * Z k i j) +
        (∑ i, ∑ j, A k i j * Z k i j) + ∑ i, ∑ j, B k i j * Z k i j) =
      lam * (Z k).trace + (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, alpha i * Z k i j) +
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, alpha j * Z k i j) := fun k ↦ by
    have hpt : ∀ i j, dualSlackMatrix (A k) lam alpha (B k) i j * Z k i j +
        A k i j * Z k i j + B k i j * Z k i j =
        (if i = j then lam else 0) * Z k i j + (1 / 2 : ℝ) * (alpha i * Z k i j) +
          (1 / 2 : ℝ) * (alpha j * Z k i j) := fun i j ↦ by
      rw [dualSlackMatrix_apply]; ring
    simp_rw [← Finset.sum_add_distrib, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hdiag k]
  have halpha1 : (∑ k : Fin K, ∑ i : Fin n, ∑ j : Fin n, alpha i * Z k i j) =
      ∑ i : Fin n, alpha i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrowi : (∑ k : Fin K, ∑ j : Fin n, Z k i j) = 1 := by
      rw [Finset.sum_comm]
      simpa only [Matrix.mulVec, dotProduct, Matrix.sum_apply, mul_one] using congrFun hrow i
    simp_rw [← Finset.mul_sum]; rw [hrowi, mul_one]
  have halpha2 : (∑ k : Fin K, ∑ i : Fin n, ∑ j : Fin n, alpha j * Z k i j) =
      ∑ i : Fin n, alpha i := by
    have hsymm : ∀ k i j, Z k i j = Z k j i := fun k i j ↦ by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun (hpsd k).isHermitian j) i
    calc (∑ k : Fin K, ∑ i : Fin n, ∑ j : Fin n, alpha j * Z k i j)
      _ = ∑ k : Fin K, ∑ j : Fin n, ∑ i : Fin n, alpha j * Z k j i :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [hsymm k i j]
      _ = ∑ i : Fin n, alpha i := halpha1
  have hsplit : (∑ k : Fin K, ((∑ i, ∑ j, dualSlackMatrix (A k) lam alpha (B k) i j * Z k i j) +
      (∑ i, ∑ j, A k i j * Z k i j) + ∑ i, ∑ j, B k i j * Z k i j)) =
      (∑ k : Fin K, lam * (Z k).trace) +
      (1 / 2 : ℝ) * (∑ k : Fin K, ∑ i : Fin n, ∑ j : Fin n, alpha i * Z k i j) +
      (1 / 2 : ℝ) * (∑ k : Fin K, ∑ i : Fin n, ∑ j : Fin n, alpha j * Z k i j) := by
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsumW : (∑ k : Fin K, (dualSlackMatrix (A k) lam alpha (B k) * Z k).trace) +
      lasdpObjective A Z + (∑ k : Fin K, (B k * Z k).trace) =
      lam * K + ∑ i : Fin n, alpha i := by
    simp_rw [trace_mul_eq_sum_mul (hW _), trace_mul_eq_sum_mul (hB _),
      lasdpObjective_apply, kmeansSDPObjective_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hsplit, ← Finset.mul_sum, htr,
      halpha1, halpha2]
    ring
  linarith

/-- **LA-SDP Weak Duality**: for any KKT dual certificate `(lam, alpha, B)` with symmetric `A`
and `B`, and any LA-SDP feasible `Z`, the LA-SDP objective equals
`lam * K + ∑ i, alpha i - ∑ k, tr(W_k Z_k) - ∑ k, tr(B_k Z_k)` and is at most
`lam * K + ∑ i, alpha i`. -/
theorem lasdpObjective_le_dual {n K : ℕ} {G : Fin K → Finset (Fin n)}
    {A B : Fin K → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k, (A k).IsHermitian)
    (hB : ∀ k, (B k).IsHermitian) {lam : ℝ} {alpha : Fin n → ℝ}
    (hcert : IsDualCertificate G A lam alpha B) {Z : Fin K → Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsLASDPFeasible n K Z) :
    lasdpObjective A Z = lam * K + (∑ i : Fin n, alpha i) -
      (∑ k : Fin K, (dualSlackMatrix (A k) lam alpha (B k) * Z k).trace) -
      (∑ k : Fin K, (B k * Z k).trace) ∧
    lasdpObjective A Z ≤ lam * K + ∑ i : Fin n, alpha i := by
  have hid := lasdp_duality_identity hA hB hZ lam alpha
  refine ⟨hid, ?_⟩
  rcases hcert with ⟨hBnn, hWpsd, _, _⟩
  rcases hZ with ⟨hZpsd, _, _, hZnn⟩
  have htrW : 0 ≤ ∑ k : Fin K, (dualSlackMatrix (A k) lam alpha (B k) * Z k).trace :=
    Finset.sum_nonneg fun k _ ↦ (hWpsd k).trace_mul_nonneg (hZpsd k)
  have htrB : 0 ≤ ∑ k : Fin K, (B k * Z k).trace := Finset.sum_nonneg fun k _ ↦ by
    rw [trace_mul_eq_sum_mul (hB k)]
    exact Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hBnn k i j) (hZnn k i j)
  linarith

/-- Strong duality at `clusterLiftedMatrix G`: when `G` is a nonempty `K`-partition and
`IsDualCertificate G A lam alpha B` holds with symmetric `A` and `B`,
`lasdpObjective A (clusterLiftedMatrix G) = lam * K + ∑ i, alpha i`. -/
theorem lasdpObjective_clusterLiftedMatrix_eq_dual {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ k, (G k).Nonempty)
    {A B : Fin K → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k, (A k).IsHermitian)
    (hB : ∀ k, (B k).IsHermitian) {lam : ℝ} {alpha : Fin n → ℝ}
    (hcert : IsDualCertificate G A lam alpha B) :
    lasdpObjective A (clusterLiftedMatrix G) = lam * K + ∑ i : Fin n, alpha i := by
  have hid := (lasdpObjective_le_dual hA hB hcert (isLASDPFeasible_clusterLiftedMatrix hG hne)).1
  rcases hcert with ⟨_, _, hWZ, hBZ⟩
  simp only [hWZ, hBZ, Finset.sum_const_zero, sub_zero] at hid
  exact hid

/-- Predicate `v ∈ Γ` asserting that `v : Fin n → ℝ` has zero sum on every cluster `G l`. -/
@[expose] def InOrthogonalSpan {n K : ℕ} (G : Fin K → Finset (Fin n)) (v : Fin n → ℝ) : Prop :=
  ∀ l : Fin K, ∑ i ∈ G l, v i = 0

/-- Definitional unfolding of `InOrthogonalSpan`. -/
lemma inOrthogonalSpan_def {n K : ℕ} (G : Fin K → Finset (Fin n)) (v : Fin n → ℝ) :
    InOrthogonalSpan G v = (∀ l : Fin K, ∑ i ∈ G l, v i = 0) := by rfl

/-- Characterization of `InOrthogonalSpan`. -/
@[grind =] lemma inOrthogonalSpan_iff {n K : ℕ} (G : Fin K → Finset (Fin n))
    (v : Fin n → ℝ) : InOrthogonalSpan G v ↔ ∀ l : Fin K, ∑ i ∈ G l, v i = 0 := Iff.rfl

/-- Orthogonal complement `Γ = span {1_{G_l} : l ∈ Fin K}ᗮ` as a `Submodule` of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def orthogonalSpanSubspace {n K : ℕ} (G : Fin K → Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Submodule.span ℝ (Set.range fun l : Fin K ↦ WithLp.toLp 2 (clusterIndicator G l)))ᗮ

/-- Definitional carrier equality for `orthogonalSpanSubspace`. -/
lemma orthogonalSpanSubspace_def {n K : ℕ} (G : Fin K → Finset (Fin n)) :
    orthogonalSpanSubspace G =
      (Submodule.span ℝ (Set.range fun l : Fin K ↦ WithLp.toLp 2 (clusterIndicator G l)))ᗮ := by rfl

/-- Inner product equivalence: `InOrthogonalSpan G v` holds if and only if `v` is orthogonal to
every cluster indicator vector `1_{G_l}` in `EuclideanSpace ℝ (Fin n)`. -/
theorem inOrthogonalSpan_iff_inner_eq_zero {n K : ℕ} (G : Fin K → Finset (Fin n))
    (v : Fin n → ℝ) :
    InOrthogonalSpan G v ↔
      ∀ l : Fin K, inner ℝ (WithLp.toLp 2 (clusterIndicator G l)) (WithLp.toLp 2 v) = 0 :=
  forall_congr' fun l ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, clusterIndicator_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

/-- Membership characterization for `orthogonalSpanSubspace G`. -/
@[simp, grind =] theorem mem_orthogonalSpanSubspace_iff {n K : ℕ}
    (G : Fin K → Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ orthogonalSpanSubspace G ↔ InOrthogonalSpan G v.ofLp := by
  rw [orthogonalSpanSubspace_def, Submodule.mem_orthogonal]
  refine ⟨fun h l ↦ (inOrthogonalSpan_iff_inner_eq_zero G v.ofLp).mpr (fun l' ↦
      h _ (Submodule.subset_span ⟨l', rfl⟩)) l, fun hv u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨l, rfl⟩; exact (inOrthogonalSpan_iff_inner_eq_zero G v.ofLp).mp hv l
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

private lemma mul_eq_zero_of_posSemidef_trace_mul_eq_zero {n : ℕ}
    {W Z : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) (hZ : Z.PosSemidef)
    (htr : (W * Z).trace = 0) : W * Z = 0 := by
  let Ws : Matrix.SymmFrobenius (Fin n) :=
    Matrix.SymmFrobenius.ofIsSymm W (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian)
  let Zs : Matrix.SymmFrobenius (Fin n) :=
    Matrix.SymmFrobenius.ofIsSymm Z (Matrix.isHermitian_iff_isSymm.mp hZ.isHermitian)
  have hmemW : Ws ∈ ProperCone.psdCone (Fin n) := (ProperCone.mem_psdCone_iff).mpr hW
  have hmemZ : Zs ∈ ProperCone.psdCone (Fin n) := (ProperCone.mem_psdCone_iff).mpr hZ
  have hinner : inner ℝ Ws Zs = 0 := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
    simpa only [Ws, Zs, Matrix.SymmFrobenius.toMatrix_ofIsSymm] using htr
  have hmul := (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hmemW hmemZ).mp hinner
  simpa only [Ws, Zs, Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hmul

private lemma col_mem_span_of_nullspace {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ k, (G k).Nonempty)
    {W : Matrix (Fin n) (Fin n) ℝ} (S : Finset (Fin K))
    (hW_ind : ∀ l ∈ S, W.mulVec (clusterIndicator G l) = 0)
    (hW_strict : ∀ v : Fin n → ℝ, InOrthogonalSpan G v → v ≠ 0 → 0 < dotProduct v (W.mulVec v))
    {u : Fin n → ℝ} (hu_supp : ∀ l ∉ S, ∀ i ∈ G l, u i = 0) (hWu : W.mulVec u = 0) :
    ∀ l : Fin K, ∀ i ∈ G l, u i = ((G l).card : ℝ)⁻¹ * ∑ a ∈ G l, u a := by
  let coeff : Fin K → ℝ := fun l ↦ ((G l).card : ℝ)⁻¹ * ∑ a ∈ G l, u a
  let upar : Fin n → ℝ := fun i ↦ ∑ l ∈ S, coeff l * clusterIndicator G l i
  let uperp : Fin n → ℝ := fun i ↦ u i - upar i
  have hupar_mem : ∀ l : Fin K, ∀ i ∈ G l,
      upar i = if l ∈ S then coeff l else 0 := fun l i hi ↦ by
    dsimp only [upar]
    by_cases hlS : l ∈ S
    · have hself : coeff l * clusterIndicator G l i = coeff l := by
        rw [clusterIndicator_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h, mul_one]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlS h, Finset.sum_eq_single l
        (fun l' _ hl' ↦ mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦
          absurd h fun hil' ↦ hl' ((hG.existsUnique i).unique hil' hi)))
        (fun hl ↦ absurd hlS hl)]
      exact hself
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlS]
      exact Finset.sum_eq_zero fun l' hl' ↦ mul_eq_zero_of_right _
        (ite_eq_right_iff.mpr fun h ↦ absurd h fun hil' ↦
          hlS ((hG.existsUnique i).unique hi hil' ▸ hl'))
  have huperp_orth : InOrthogonalSpan G uperp := fun l ↦ by
    by_cases hlS : l ∈ S
    · have hcard : ((G l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne l).card_ne_zero
      have hsum_upar : ∑ i ∈ G l, upar i = ∑ a ∈ G l, u a := by
        rw [Finset.sum_congr rfl fun i hi ↦ by
            rw [hupar_mem l i hi, ite_eq_left_iff.mpr fun h ↦ absurd hlS h],
          Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
        dsimp only [coeff]; field_simp [hcard]
      simp only [uperp, Finset.sum_sub_distrib, hsum_upar, sub_self]
    · exact Finset.sum_eq_zero fun i hi ↦ by
        dsimp only [uperp]
        rw [hu_supp l hlS i hi, hupar_mem l i hi, ite_eq_right_iff.mpr fun h ↦ absurd h hlS,
          sub_zero]
  have hWupar : W.mulVec upar = 0 := by
    have hvec : upar = ∑ l ∈ S, coeff l • clusterIndicator G l := by
      ext i; simp only [upar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hvec, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun l hl ↦ by rw [Matrix.mulVec_smul, hW_ind l hl, smul_zero]
  have huperp_zero : uperp = 0 := by
    by_contra hne0
    have hWuperp : W.mulVec uperp = 0 := by
      change W.mulVec (u - upar) = 0; rw [Matrix.mulVec_sub, hWu, hWupar, sub_zero]
    have hpos := hW_strict uperp huperp_orth hne0
    rw [hWuperp, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  intro l i hi
  rw [sub_eq_zero.mp (congrFun huperp_zero i), hupar_mem l i hi]
  by_cases hlS : l ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlS h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlS]
    rw [Finset.sum_eq_zero fun a ha ↦ hu_supp l hlS a ha, mul_zero]

private lemma sum_univ_eq_sum_biUnion {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = ∑ k : Fin K, ∑ i ∈ G k, f i := by
  rw [← Finset.sum_biUnion hG.2, hG.1]

private lemma dual_cert_zero_blocks {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ k : Fin K, (G k).Nonempty)
    {A B : Fin K → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k, (A k).IsHermitian)
    (hB : ∀ k, (B k).IsHermitian) {lam : ℝ} {alpha : Fin n → ℝ}
    (hcert : IsDualCertificate G A lam alpha B) {Z : Fin K → Matrix (Fin n) (Fin n) ℝ}
    (hZ : IsLASDPFeasible n K Z)
    (hmax : lasdpObjective A (clusterLiftedMatrix G) ≤ lasdpObjective A Z) :
    (∀ k : Fin K, dualSlackMatrix (A k) lam alpha (B k) * Z k = 0) ∧
      (∀ k : Fin K, (B k * Z k).trace = 0) := by
  have hdual_eq := lasdpObjective_clusterLiftedMatrix_eq_dual hG hne hA hB hcert
  have hdual_le := (lasdpObjective_le_dual hA hB hcert hZ).1
  rcases hcert with ⟨hBnn, hWpsd, _, _⟩
  rcases hZ with ⟨hZpsd, _, _, hZnn⟩
  have htrW_nn : ∀ k, 0 ≤ (dualSlackMatrix (A k) lam alpha (B k) * Z k).trace := fun k ↦
    (hWpsd k).trace_mul_nonneg (hZpsd k)
  have htrB_nn : ∀ k, 0 ≤ (B k * Z k).trace := fun k ↦ by
    rw [trace_mul_eq_sum_mul (hB k)]
    exact Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hBnn k i j) (hZnn k i j)
  have hsum : (∑ m, (dualSlackMatrix (A m) lam alpha (B m) * Z m).trace) +
      (∑ m, (B m * Z m).trace) ≤ 0 := by linarith
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have h1 : (∑ m, (dualSlackMatrix (A m) lam alpha (B m) * Z m).trace) ≤ 0 := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun m _ ↦ htrB_nn m]
    exact mul_eq_zero_of_posSemidef_trace_mul_eq_zero (hWpsd k) (hZpsd k)
      (le_antisymm ((Finset.single_le_sum (fun m _ ↦ htrW_nn m) (Finset.mem_univ k)).trans h1)
        (htrW_nn k))
  · have h1 : (∑ m, (B m * Z m).trace) ≤ 0 := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun m _ ↦ htrW_nn m]
    exact le_antisymm ((Finset.single_le_sum (fun m _ ↦ htrB_nn m) (Finset.mem_univ k)).trans h1)
      (htrB_nn k)

private lemma block_const_of_col_avg {n K : ℕ} {G : Fin K → Finset (Fin n)}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsHermitian) {P : Fin K → Prop}
    (hcol : ∀ l : Fin K, P l → ∀ j : Fin n, ∀ i ∈ G l,
      Z i j = ((G l).card : ℝ)⁻¹ * ∑ a ∈ G l, Z a j) :
    ∀ l' l : Fin K, P l' → P l → ∀ i₁ ∈ G l', ∀ i₂ ∈ G l', ∀ j₁ ∈ G l, ∀ j₂ ∈ G l,
      Z i₁ j₁ = Z i₂ j₂ := by
  intro l' l hl' hl i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂
  have hsymm : ∀ a b : Fin n, Z a b = Z b a := fun a b ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hZ b) a
  calc Z i₁ j₁ = ((G l').card : ℝ)⁻¹ * ∑ a ∈ G l', Z a j₁ := hcol l' hl' j₁ i₁ hi₁
    _ = Z i₂ j₁ := (hcol l' hl' j₁ i₂ hi₂).symm
    _ = Z j₁ i₂ := hsymm i₂ j₁
    _ = ((G l).card : ℝ)⁻¹ * ∑ b ∈ G l, Z b i₂ := hcol l hl i₂ j₁ hj₁
    _ = Z j₂ i₂ := (hcol l hl i₂ j₂ hj₂).symm
    _ = Z i₂ j₂ := hsymm j₂ i₂

private lemma eq_clusterLiftedMatrix_of_diag_const_of_off_zero {n K : ℕ}
    {G : Fin K → Finset (Fin n)} (hG : IsLabelPartition n K G)
    {Z : Fin K → Matrix (Fin n) (Fin n) ℝ}
    (hZrow : (∑ k : Fin K, Z k).mulVec (fun _ ↦ 1) = (fun _ ↦ 1))
    (hdiag : ∀ k : Fin K, ∀ i₁ ∈ G k, ∀ i₂ ∈ G k, ∀ j₁ ∈ G k, ∀ j₂ ∈ G k,
      Z k i₁ j₁ = Z k i₂ j₂)
    (hoff : ∀ k l' l : Fin K, (l', l) ≠ (k, k) → ∀ i ∈ G l', ∀ j ∈ G l, Z k i j = 0) :
    Z = clusterLiftedMatrix G := by
  ext k i j
  obtain ⟨ki, hki, _⟩ := hG.existsUnique i
  obtain ⟨kj, hkj, _⟩ := hG.existsUnique j
  by_cases hkk : (ki, kj) = (k, k)
  · obtain ⟨hki_eq, hkj_eq⟩ := Prod.mk.inj hkk
    cases hki_eq; cases hkj_eq
    rw [clusterLiftedMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hki, hkj⟩ h]
    have hrow_i : (∑ m : Fin K, ∑ b : Fin n, Z m i b) = 1 := by
      rw [Finset.sum_comm]
      simpa only [Matrix.mulVec, dotProduct, Matrix.sum_apply, mul_one] using congrFun hZrow i
    have hk_row : (∑ b : Fin n, Z k i b) = 1 := by
      rw [Finset.sum_eq_single k] at hrow_i
      · exact hrow_i
      · intro m _ hm
        rw [sum_univ_eq_sum_biUnion hG]
        exact Finset.sum_eq_zero fun kb _ ↦ Finset.sum_eq_zero fun b hb ↦
          hoff m k kb (fun heq ↦ hm (congrArg Prod.fst heq).symm) i hki b hb
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    have hk_in : (∑ b : Fin n, Z k i b) = ((G k).card : ℝ) * Z k i j := by
      rw [sum_univ_eq_sum_biUnion hG, Finset.sum_eq_single k]
      · rw [Finset.sum_congr rfl fun b hb ↦ hdiag k i hki i hki b hb j hkj,
          Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
      · intro kb _ hkb
        exact Finset.sum_eq_zero fun b hb ↦
          hoff k k kb (fun heq ↦ hkb (congrArg Prod.snd heq)) i hki b hb
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    exact eq_inv_of_mul_eq_one_right (hk_in.symm.trans hk_row)
  · rw [hoff k ki kj hkk i hki j hkj, clusterLiftedMatrix_apply,
      ite_eq_right_iff.mpr fun ⟨hik, hjk⟩ ↦ absurd (Prod.ext ((hG.existsUnique i).unique hki hik)
        ((hG.existsUnique j).unique hkj hjk)) hkk]

private lemma off_block_zero_of_exists_pos {n : ℕ} {B Z : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (hBnn : ∀ i j, 0 ≤ B i j) (hZnn : ∀ i j, 0 ≤ Z i j)
    (htr : (B * Z).trace = 0) {i₀ j₀ : Fin n} (hpos : 0 < B i₀ j₀) : Z i₀ j₀ = 0 := by
  have hsum : ∑ a : Fin n, ∑ b : Fin n, B a b * Z a b = 0 := by
    rw [← trace_mul_eq_sum_mul hB]; exact htr
  have hrow : ∑ b : Fin n, B i₀ b * Z i₀ b = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hBnn a b) (hZnn a b)) |>.mp hsum i₀ (Finset.mem_univ i₀)
  have hprod : B i₀ j₀ * Z i₀ j₀ = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦
      mul_nonneg (hBnn i₀ b) (hZnn i₀ b)) |>.mp hrow j₀ (Finset.mem_univ j₀)
  exact (mul_eq_zero.mp hprod).resolve_left hpos.ne'

/-- **Deterministic LA-SDP Uniqueness Theorem**: if `G` is a nonempty `K`-partition,
`(lam, alpha, B)` is a KKT dual certificate with symmetric `A` and `B`, every slack `W_k`
annihilates all cluster indicators `1_{G_l}` and is strictly positive definite on `Γ \ {0}`, and
every off-diagonal block `(l', l) ≠ (k, k)` of `B_k` has at least one strictly positive entry,
then `clusterLiftedMatrix G` is the unique global maximizer of `lasdpObjective A` over
`IsLASDPFeasible n K`. -/
theorem dual_certificate_unique_maximizer {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ k : Fin K, (G k).Nonempty)
    {A B : Fin K → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k, (A k).IsHermitian)
    (hB : ∀ k, (B k).IsHermitian) {lam : ℝ} {alpha : Fin n → ℝ}
    (hcert : IsDualCertificate G A lam alpha B)
    (hW_ind : ∀ k l : Fin K,
      (dualSlackMatrix (A k) lam alpha (B k)).mulVec (clusterIndicator G l) = 0)
    (hW_strict : ∀ k : Fin K, ∀ v : Fin n → ℝ, InOrthogonalSpan G v → v ≠ 0 →
      0 < dotProduct v ((dualSlackMatrix (A k) lam alpha (B k)).mulVec v))
    (hB_pos : ∀ k l l' : Fin K, (l', l) ≠ (k, k) → ∃ i ∈ G l', ∃ j ∈ G l, 0 < B k i j)
    {Z : Fin K → Matrix (Fin n) (Fin n) ℝ} (hZ : IsLASDPFeasible n K Z)
    (hmax : lasdpObjective A (clusterLiftedMatrix G) ≤ lasdpObjective A Z) :
    Z = clusterLiftedMatrix G := by
  obtain ⟨hWZ_zero, htrB_zero⟩ := dual_cert_zero_blocks hG hne hA hB hcert hZ hmax
  rcases hcert with ⟨hBnn, _, _, _⟩
  rcases hZ with ⟨hZpsd, _, hZrow, hZnn⟩
  have hZ_col : ∀ k l : Fin K, True → ∀ j : Fin n, ∀ i ∈ G l,
      Z k i j = ((G l).card : ℝ)⁻¹ * ∑ a ∈ G l, Z k a j := by
    intro k l _ j i hi
    have hWu : (dualSlackMatrix (A k) lam alpha (B k)).mulVec (fun r ↦ Z k r j) = 0 := by
      ext r
      simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.zero_apply,
        Pi.zero_apply] using congrFun (congrFun (hWZ_zero k) r) j
    exact col_mem_span_of_nullspace hG hne Finset.univ (fun l' _ ↦ hW_ind k l')
      (hW_strict k) (fun l' hl' ↦ absurd (Finset.mem_univ l') hl') hWu l i hi
  have hZ_block_const : ∀ k l' l : Fin K,
      ∀ i₁ ∈ G l', ∀ i₂ ∈ G l', ∀ j₁ ∈ G l, ∀ j₂ ∈ G l, Z k i₁ j₁ = Z k i₂ j₂ := fun k l' l ↦
    block_const_of_col_avg (hZpsd k).isHermitian (hZ_col k) l' l trivial trivial
  have hZ_off_zero : ∀ k l' l : Fin K, (l', l) ≠ (k, k) → ∀ i ∈ G l', ∀ j ∈ G l,
      Z k i j = 0 := by
    intro k l' l hne_kk i hi j hj
    obtain ⟨i₀, hi₀, j₀, hj₀, hBpos⟩ := hB_pos k l l' hne_kk
    rw [hZ_block_const k l' l i hi i₀ hi₀ j hj j₀ hj₀,
      off_block_zero_of_exists_pos (hB k) (hBnn k) (hZnn k) (htrB_zero k) hBpos]
  exact eq_clusterLiftedMatrix_of_diag_const_of_off_zero hG hZrow
    (fun k ↦ hZ_block_const k k k) hZ_off_zero

/-- **Deterministic Uniqueness under Full Off-Diagonal Positivity**: when `B_k` is strictly
positive on every entry of every off-diagonal block `(l', l) ≠ (k, k)`, complementary slackness
`tr(W_k Z_k^*) = 0` alone (without separately assuming `W_k 1_{G_l} = 0` for `l ≠ k`) suffices
to guarantee that `clusterLiftedMatrix G` is the unique global maximizer of `lasdpObjective A`
over `IsLASDPFeasible n K`. -/
theorem dual_certificate_unique_maximizer_of_pos {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ k : Fin K, (G k).Nonempty)
    {A B : Fin K → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k, (A k).IsHermitian)
    (hB : ∀ k, (B k).IsHermitian) {lam : ℝ} {alpha : Fin n → ℝ}
    (hcert : IsDualCertificate G A lam alpha B)
    (hW_strict : ∀ k : Fin K, ∀ v : Fin n → ℝ, InOrthogonalSpan G v → v ≠ 0 →
      0 < dotProduct v ((dualSlackMatrix (A k) lam alpha (B k)).mulVec v))
    (hB_all_pos : ∀ k l l' : Fin K, (l', l) ≠ (k, k) → ∀ i ∈ G l', ∀ j ∈ G l, 0 < B k i j)
    {Z : Fin K → Matrix (Fin n) (Fin n) ℝ} (hZ : IsLASDPFeasible n K Z)
    (hmax : lasdpObjective A (clusterLiftedMatrix G) ≤ lasdpObjective A Z) :
    Z = clusterLiftedMatrix G := by
  obtain ⟨hWZ_zero, htrB_zero⟩ := dual_cert_zero_blocks hG hne hA hB hcert hZ hmax
  rcases hcert with ⟨hBnn, hWpsd, hWZstar, _⟩
  rcases hZ with ⟨hZpsd, _, hZrow, hZnn⟩
  have hWZstar_zero : ∀ k : Fin K,
      dualSlackMatrix (A k) lam alpha (B k) * clusterLiftedMatrix G k = 0 := fun k ↦
    mul_eq_zero_of_posSemidef_trace_mul_eq_zero
      (hWpsd k) (posSemidef_clusterLiftedMatrix G k) (hWZstar k)
  have hW_self_ind : ∀ k : Fin K,
      (dualSlackMatrix (A k) lam alpha (B k)).mulVec (clusterIndicator G k) = 0 := fun k ↦ by
    obtain ⟨j₀, hj₀⟩ := hne k
    have hcard : ((G k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne k).card_ne_zero
    ext i
    have hij := congrFun (congrFun (hWZstar_zero k) i) j₀
    simp only [Matrix.mul_apply, Matrix.zero_apply] at hij
    have hmul_eq : (∑ b : Fin n, dualSlackMatrix (A k) lam alpha (B k) i b *
        clusterLiftedMatrix G k b j₀) = ((G k).card : ℝ)⁻¹ *
        (dualSlackMatrix (A k) lam alpha (B k)).mulVec (clusterIndicator G k) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [clusterLiftedMatrix_apply, clusterIndicator_apply]
      by_cases hb : b ∈ G k <;> simp [hb, hj₀, mul_comm]
    rw [hmul_eq, mul_eq_zero] at hij
    exact hij.resolve_left (inv_ne_zero hcard)
  have hZ_off_zero : ∀ k l' l : Fin K, (l', l) ≠ (k, k) → ∀ i ∈ G l', ∀ j ∈ G l,
      Z k i j = 0 := fun k l' l hne_kk i hi j hj ↦
    off_block_zero_of_exists_pos (hB k) (hBnn k) (hZnn k) (htrB_zero k)
      (hB_all_pos k l l' hne_kk i hi j hj)
  have hZ_diag_col : ∀ k l : Fin K, l = k → ∀ j : Fin n, ∀ i ∈ G l,
      Z k i j = ((G l).card : ℝ)⁻¹ * ∑ a ∈ G l, Z k a j := by
    intro k l hlk j i hi; subst hlk
    by_cases hj : j ∈ G l
    · have hWu : (dualSlackMatrix (A l) lam alpha (B l)).mulVec (fun r ↦ Z l r j) = 0 := by
        ext r
        simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.zero_apply,
          Pi.zero_apply] using congrFun (congrFun (hWZ_zero l) r) j
      exact col_mem_span_of_nullspace hG hne {l}
        (fun l' hl' ↦ by rcases Finset.mem_singleton.mp hl' with rfl; exact hW_self_ind l')
        (hW_strict l)
        (fun l' hl' r hr ↦ hZ_off_zero l l' l (fun heq ↦
          hl' (Finset.mem_singleton.mpr (congrArg Prod.fst heq))) r hr j hj) hWu l i hi
    · obtain ⟨kj, hkj, _⟩ := hG.existsUnique j
      have hne_ll : (l, kj) ≠ (l, l) := fun heq ↦ hj ((Prod.mk.inj heq).2 ▸ hkj)
      rw [hZ_off_zero l l kj hne_ll i hi j hkj,
        Finset.sum_eq_zero fun a ha ↦ hZ_off_zero l l kj hne_ll a ha j hkj, mul_zero]
  have hZ_diag_const : ∀ k : Fin K,
      ∀ i₁ ∈ G k, ∀ i₂ ∈ G k, ∀ j₁ ∈ G k, ∀ j₂ ∈ G k, Z k i₁ j₁ = Z k i₂ j₂ := fun k ↦
    block_const_of_col_avg (hZpsd k).isHermitian (hZ_diag_col k) k k rfl rfl
  exact eq_clusterLiftedMatrix_of_diag_const_of_off_zero hG hZrow hZ_diag_const hZ_off_zero

end DualCertificateAndUniqueness

/-! ### 2. Explicit Rank-One Block Dual Construction and Nullspace Verification -/

section RankOneBlockConstruction

/-- Explicit dual vector `alpha : Fin n → ℝ` for partition `G`, similarity matrices `A`, and
spectral shift `lam`. -/
noncomputable def dualAlpha {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin K, if i ∈ G k then
    (2 / ((G k).card : ℝ)) * (∑ j ∈ G k, A k i j) -
      ((G k).card : ℝ)⁻¹ ^ 2 * (∑ a ∈ G k, ∑ b ∈ G k, A k a b) - lam / ((G k).card : ℝ)
  else 0

/-- Definitional unfolding of `dualAlpha`. -/
lemma dualAlpha_def {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    dualAlpha G A lam = fun i ↦ ∑ k : Fin K, if i ∈ G k then
      (2 / ((G k).card : ℝ)) * (∑ j ∈ G k, A k i j) -
        ((G k).card : ℝ)⁻¹ ^ 2 * (∑ a ∈ G k, ∑ b ∈ G k, A k a b) - lam / ((G k).card : ℝ)
    else 0 := by rfl

/-- Pointwise evaluation of `dualAlpha`. -/
@[grind =] lemma dualAlpha_apply {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (i : Fin n) :
    dualAlpha G A lam i = ∑ k : Fin K, if i ∈ G k then
      (2 / ((G k).card : ℝ)) * (∑ j ∈ G k, A k i j) -
        ((G k).card : ℝ)⁻¹ ^ 2 * (∑ a ∈ G k, ∑ b ∈ G k, A k a b) - lam / ((G k).card : ℝ)
    else 0 := by rfl

/-- Explicit cluster formula for `dualAlpha G A lam i` when `i ∈ G k` in a partition `G`. -/
theorem dualAlpha_apply_of_mem {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    {k : Fin K} {i : Fin n} (hi : i ∈ G k) :
    dualAlpha G A lam i = (2 / ((G k).card : ℝ)) * (∑ j ∈ G k, A k i j) -
      ((G k).card : ℝ)⁻¹ ^ 2 * (∑ a ∈ G k, ∑ b ∈ G k, A k a b) - lam / ((G k).card : ℝ) := by
  rw [dualAlpha_apply, Finset.sum_eq_single k
    (fun l _ hlk ↦ ite_eq_right_iff.mpr fun hil ↦ absurd hil fun h ↦
      hlk ((hG.existsUnique i).unique h hi))
    (fun hk ↦ absurd (Finset.mem_univ k) hk), ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- Cluster sum identity for `dualAlpha` on any nonempty cluster `G k`. -/
theorem sum_dualAlpha_of_mem {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ m : Fin K, (G m).Nonempty)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k : Fin K) :
    ∑ i ∈ G k, dualAlpha G A lam i =
      ((G k).card : ℝ)⁻¹ * (∑ a ∈ G k, ∑ b ∈ G k, A k a b) - lam := by
  have hcard : ((G k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne k).card_ne_zero
  rw [Finset.sum_congr rfl fun i hi ↦ dualAlpha_apply_of_mem hG A lam hi]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_eq_mul, ← Finset.mul_sum]
  field_simp [hcard]; ring

/-- Target block-sum vector `B_{k, G_{l'} G_l} 1_{G_l}` supported on `G_{l'}`. -/
noncomputable def blockTargetVec {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k l' l : Fin K) (i : Fin n) : ℝ :=
  if i ∈ G l' then
    (if l' = l then lam else 0) +
      (1 / 2 : ℝ) * ((G l).card : ℝ) * dualAlpha G A lam i +
      (1 / 2 : ℝ) * (∑ b ∈ G l, dualAlpha G A lam b) - ∑ b ∈ G l, A k i b
  else 0

/-- Definitional unfolding of `blockTargetVec`. -/
lemma blockTargetVec_def {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k l' l : Fin K) :
    blockTargetVec G A lam k l' l = fun i ↦ if i ∈ G l' then
      (if l' = l then lam else 0) +
        (1 / 2 : ℝ) * ((G l).card : ℝ) * dualAlpha G A lam i +
        (1 / 2 : ℝ) * (∑ b ∈ G l, dualAlpha G A lam b) - ∑ b ∈ G l, A k i b
    else 0 := by rfl

/-- Pointwise evaluation of `blockTargetVec`. -/
@[grind =] lemma blockTargetVec_apply {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k l' l : Fin K) (i : Fin n) :
    blockTargetVec G A lam k l' l i = if i ∈ G l' then
      (if l' = l then lam else 0) +
        (1 / 2 : ℝ) * ((G l).card : ℝ) * dualAlpha G A lam i +
        (1 / 2 : ℝ) * (∑ b ∈ G l, dualAlpha G A lam b) - ∑ b ∈ G l, A k i b
    else 0 := by rfl

/-- Diagonal block formula for `blockTargetVec G A lam k l l` on `G l`. -/
theorem blockTargetVec_diag_eq {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ m : Fin K, (G m).Nonempty)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k l : Fin K) {i : Fin n}
    (hi : i ∈ G l) :
    blockTargetVec G A lam k l l i = ∑ b ∈ G l, A l i b - ∑ b ∈ G l, A k i b := by
  have hcard : ((G l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne l).card_ne_zero
  rw [blockTargetVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, dualAlpha_apply_of_mem hG A lam hi,
    sum_dualAlpha_of_mem hG hne A lam l]
  field_simp [hcard]; ring

/-- Same-cluster diagonal target vector vanishes identically: `blockTargetVec G A lam k k k = 0`. -/
theorem blockTargetVec_self_eq_zero {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ m : Fin K, (G m).Nonempty)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k : Fin K) :
    blockTargetVec G A lam k k k = 0 := by
  ext i
  by_cases hi : i ∈ G k
  · rw [blockTargetVec_diag_eq hG hne A lam k k hi, sub_self, Pi.zero_apply]
  · rw [blockTargetVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hi, Pi.zero_apply]

/-- Off-diagonal target reduction (`l' ≠ l`, `i ∈ G l'`). -/
theorem blockTargetVec_offDiag_eq {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) {k l' l : Fin K} (hne_l : l' ≠ l)
    {i : Fin n} (hi : i ∈ G l') :
    blockTargetVec G A lam k l' l i =
      blockTargetVec G A lam l l' l i + ∑ b ∈ G l, A l i b - ∑ b ∈ G l, A k i b := by
  simp only [blockTargetVec_apply, hi, ↓reduceIte, hne_l]; ring

private lemma sum_laSimMatrix_eq {p n K : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hSigma : Sigma.IsHermitian) (G : Fin K → Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {m : Fin K} (hm : (G m).Nonempty) (i : Fin n) :
    ∑ b ∈ G m, laSimMatrix Sigma X i b =
      -((G m).card : ℝ) * Real.log Sigma.det -
      (1 / 2 : ℝ) * ((G m).card : ℝ) *
        mahalanobisInner Sigma⁻¹ (sampleMean G X m - X i) (sampleMean G X m - X i) +
      (1 / 2 : ℝ) * ((G m).card : ℝ) *
        mahalanobisInner Sigma⁻¹ (sampleMean G X m) (sampleMean G X m) -
      (1 / 2 : ℝ) * ∑ b ∈ G m, mahalanobisInner Sigma⁻¹ (X b) (X b) := by
  have hinv : Sigma⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hSigma.eq]
  have hcard : ((G m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.card_ne_zero
  have hsumX : ∑ b ∈ G m, X b = ((G m).card : ℝ) • sampleMean G X m := by
    rw [sampleMean_apply, ← mul_smul, mul_inv_cancel₀ hcard, one_smul]
  have hcross : ∑ b ∈ G m, mahalanobisInner Sigma⁻¹ (X i) (X b) =
      ((G m).card : ℝ) * mahalanobisInner Sigma⁻¹ (sampleMean G X m) (X i) := by
    rw [← mahalanobisInner_sum_right, hsumX, mahalanobisInner_smul_right,
      mahalanobisInner_comm hinv]
  simp only [laSimMatrix_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← Finset.mul_sum, hcross]
  rw [mahalanobisInner_sub_self hinv (sampleMean G X m) (X i)]; ring

private lemma double_sum_laSimMatrix_eq {p n K : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hSigma : Sigma.IsHermitian) (G : Fin K → Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {m : Fin K} (hm : (G m).Nonempty) :
    ∑ a ∈ G m, ∑ b ∈ G m, laSimMatrix Sigma X a b =
      -((G m).card : ℝ) ^ 2 * Real.log Sigma.det -
      ((G m).card : ℝ) * ∑ b ∈ G m, mahalanobisInner Sigma⁻¹ (X b) (X b) +
      ((G m).card : ℝ) ^ 2 * mahalanobisInner Sigma⁻¹ (sampleMean G X m) (sampleMean G X m) := by
  have hinv : Sigma⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hSigma.eq]
  have hcard : ((G m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.card_ne_zero
  have hsumX : ∑ a ∈ G m, X a = ((G m).card : ℝ) • sampleMean G X m := by
    rw [sampleMean_apply, ← mul_smul, mul_inv_cancel₀ hcard, one_smul]
  have hsum_dev : ∑ a ∈ G m,
      mahalanobisInner Sigma⁻¹ (sampleMean G X m - X a) (sampleMean G X m - X a) =
      (∑ a ∈ G m, mahalanobisInner Sigma⁻¹ (X a) (X a)) -
        ((G m).card : ℝ) * mahalanobisInner Sigma⁻¹ (sampleMean G X m) (sampleMean G X m) := by
    simp_rw [mahalanobisInner_sub_self hinv (sampleMean G X m)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← Finset.mul_sum, ← mahalanobisInner_sum_right,
      hsumX, mahalanobisInner_smul_right]
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ sum_laSimMatrix_eq Sigma hSigma G X hm a]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← Finset.mul_sum, hsum_dev]
  ring

private lemma dualAlpha_laSimMatrix_eq {p n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ m : Fin K, (G m).Nonempty)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (hSigma : ∀ m, (Sigma m).IsHermitian)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (lam : ℝ) {m : Fin K} {i : Fin n}
    (hi : i ∈ G m) :
    dualAlpha G (fun r ↦ laSimMatrix (Sigma r) X) lam i =
      -Real.log (Sigma m).det -
        mahalanobisInner (Sigma m)⁻¹ (sampleMean G X m - X i) (sampleMean G X m - X i) -
        lam / ((G m).card : ℝ) := by
  have hcard : ((G m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne m).card_ne_zero
  rw [dualAlpha_apply_of_mem hG _ lam hi,
    sum_laSimMatrix_eq (Sigma m) (hSigma m) G X (hne m) i,
    double_sum_laSimMatrix_eq (Sigma m) (hSigma m) G X (hne m)]
  field_simp [hcard]; ring

/-- Explicit GMM likelihood-ratio expansion of `blockTargetVec` on off-diagonal blocks `l' ≠ l`. -/
theorem blockTargetVec_laSimMatrix_eq {p n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ m : Fin K, (G m).Nonempty)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (hSigma : ∀ m, (Sigma m).IsHermitian)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (lam : ℝ) {l' l : Fin K} (hne_l : l' ≠ l)
    {i : Fin n} (hi : i ∈ G l') :
    blockTargetVec G (fun m ↦ laSimMatrix (Sigma m) X) lam l l' l i =
      -(((G l').card : ℝ) + (G l).card) / (2 * (G l').card) * lam +
        ((G l).card : ℝ) / 2 *
          ((mahalanobisInner (Sigma l)⁻¹ (sampleMean G X l - X i) (sampleMean G X l - X i) +
              Real.log (Sigma l).det) -
            (mahalanobisInner (Sigma l')⁻¹ (sampleMean G X l' - X i) (sampleMean G X l' - X i) +
              Real.log (Sigma l').det)) := by
  have hcard' : ((G l').card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne l').card_ne_zero
  have hcard : ((G l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne l).card_ne_zero
  have hsum_alpha : ∑ b ∈ G l, dualAlpha G (fun m ↦ laSimMatrix (Sigma m) X) lam b =
      -((G l).card : ℝ) * Real.log (Sigma l).det -
        (∑ b ∈ G l, mahalanobisInner (Sigma l)⁻¹ (X b) (X b)) +
        ((G l).card : ℝ) * mahalanobisInner (Sigma l)⁻¹ (sampleMean G X l) (sampleMean G X l) -
        lam := by
    rw [sum_dualAlpha_of_mem hG hne _ lam l,
      double_sum_laSimMatrix_eq (Sigma l) (hSigma l) G X (hne l)]
    field_simp [hcard]
  rw [blockTargetVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne_l,
    dualAlpha_laSimMatrix_eq hG hne Sigma hSigma X lam hi, hsum_alpha,
    sum_laSimMatrix_eq (Sigma l) (hSigma l) G X (hne l) i]
  field_simp [hcard']; ring

/-- Crucial block-sum symmetry: for symmetric `A`, the sum of `blockTargetVec G A lam k l' l`
over `G l'` equals the sum of `blockTargetVec G A lam k l l'` over `G l`. -/
theorem sum_blockTargetVec_comm {n K : ℕ} {G : Fin K → Finset (Fin n)}
    {A : Fin K → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ m, (A m).IsHermitian)
    (lam : ℝ) (k l' l : Fin K) :
    ∑ i ∈ G l', blockTargetVec G A lam k l' l i =
      ∑ j ∈ G l, blockTargetVec G A lam k l l' j := by
  rcases eq_or_ne l' l with rfl | hll
  · rfl
  · have hsum : ∀ u v : Fin K, u ≠ v → ∑ i ∈ G u, blockTargetVec G A lam k u v i =
        (1 / 2 : ℝ) * ((G v).card : ℝ) * (∑ i ∈ G u, dualAlpha G A lam i) +
        (1 / 2 : ℝ) * ((G u).card : ℝ) * (∑ b ∈ G v, dualAlpha G A lam b) -
        ∑ i ∈ G u, ∑ b ∈ G v, A k i b := fun u v huv ↦ by
      rw [Finset.sum_congr rfl fun i hi ↦ by
        rw [blockTargetVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
          ite_eq_right_iff.mpr fun h ↦ absurd h huv]]
      simp only [zero_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← Finset.mul_sum]
      ring
    have hA_swap : ∑ i ∈ G l', ∑ b ∈ G l, A k i b = ∑ j ∈ G l, ∑ b ∈ G l', A k j b := by
      trans ∑ b ∈ G l, ∑ i ∈ G l', A k i b
      · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          simpa only [Matrix.conjTranspose_apply, star_trivial] using
            congrFun (congrFun (hA k) j) i
    rw [hsum l' l hll, hsum l l' (Ne.symm hll), hA_swap]; ring

/-- Rank-one block dual matrix `B^\#_k` with zero diagonal `(k, k)` block and rank-one outer
products `(blockTargetVec G A lam k l' l) (blockTargetVec G A lam k l l')ᵀ / sum` on all other
blocks `(l', l) ≠ (k, k)`. -/
noncomputable def blockRankOneB {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k : Fin K) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑ l' : Fin K, ∑ l : Fin K,
    if i ∈ G l' ∧ j ∈ G l ∧ (l', l) ≠ (k, k) then
      (blockTargetVec G A lam k l' l i * blockTargetVec G A lam k l l' j) /
        (∑ a ∈ G l', blockTargetVec G A lam k l' l a)
    else 0

/-- Definitional unfolding of `blockRankOneB`. -/
lemma blockRankOneB_def {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k : Fin K) :
    blockRankOneB G A lam k = Matrix.of fun i j ↦ ∑ l' : Fin K, ∑ l : Fin K,
      if i ∈ G l' ∧ j ∈ G l ∧ (l', l) ≠ (k, k) then
        (blockTargetVec G A lam k l' l i * blockTargetVec G A lam k l l' j) /
          (∑ a ∈ G l', blockTargetVec G A lam k l' l a)
      else 0 := by rfl

/-- Entrywise evaluation of `blockRankOneB`. -/
@[grind =] lemma blockRankOneB_apply {n K : ℕ} (G : Fin K → Finset (Fin n))
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k : Fin K) (i j : Fin n) :
    blockRankOneB G A lam k i j = ∑ l' : Fin K, ∑ l : Fin K,
      if i ∈ G l' ∧ j ∈ G l ∧ (l', l) ≠ (k, k) then
        (blockTargetVec G A lam k l' l i * blockTargetVec G A lam k l l' j) /
          (∑ a ∈ G l', blockTargetVec G A lam k l' l a)
      else 0 := by rfl

/-- Block-wise evaluation of `blockRankOneB G A lam k` when `i ∈ G l'` and `j ∈ G l`. -/
theorem blockRankOneB_apply_of_mem {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (k : Fin K) {l' l : Fin K} {i j : Fin n} (hi : i ∈ G l') (hj : j ∈ G l) :
    blockRankOneB G A lam k i j =
      if (l', l) = (k, k) then 0 else
        (blockTargetVec G A lam k l' l i * blockTargetVec G A lam k l l' j) /
          (∑ a ∈ G l', blockTargetVec G A lam k l' l a) := by
  rw [blockRankOneB_apply, Finset.sum_eq_single l'
    (fun m' _ hm' ↦ Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h.1 fun him' ↦ hm' ((hG.existsUnique i).unique him' hi))
    (fun hl' ↦ absurd (Finset.mem_univ l') hl'),
    Finset.sum_eq_single l
    (fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h.2.1 fun hjm ↦ hm ((hG.existsUnique j).unique hjm hj))
    (fun hl ↦ absurd (Finset.mem_univ l) hl)]
  by_cases hkk : (l', l) = (k, k) <;> simp [hi, hj, hkk]

/-- Symmetry of `blockRankOneB G A lam k` whenever `A` is symmetric. -/
theorem isHermitian_blockRankOneB {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) {A : Fin K → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ m, (A m).IsHermitian) (lam : ℝ) (k : Fin K) :
    (blockRankOneB G A lam k).IsHermitian := by
  ext i j
  obtain ⟨ki, hki, _⟩ := hG.existsUnique i
  obtain ⟨kj, hkj, _⟩ := hG.existsUnique j
  simp only [Matrix.conjTranspose_apply, star_trivial,
    blockRankOneB_apply_of_mem hG A lam k hkj hki,
    blockRankOneB_apply_of_mem hG A lam k hki hkj]
  by_cases hkk : (kj, ki) = (k, k)
  · rcases Prod.mk.inj hkk with ⟨rfl, rfl⟩; simp
  · have hkk' : (ki, kj) ≠ (k, k) := fun heq ↦
      hkk (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkk,
      ite_eq_right_iff.mpr fun h ↦ absurd h hkk',
      mul_comm (blockTargetVec G A lam k kj ki j), sum_blockTargetVec_comm hA lam k kj ki]

/-- Entrywise nonnegativity and off-diagonal block positivity of `blockRankOneB G A lam k`. -/
theorem blockRankOneB_nonneg_and_pos {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ m : Fin K, (G m).Nonempty)
    (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k : Fin K)
    (hpos : ∀ l' l : Fin K, (l', l) ≠ (k, k) → ∀ i ∈ G l', 0 < blockTargetVec G A lam k l' l i) :
    (∀ i j, 0 ≤ blockRankOneB G A lam k i j) ∧
      (∀ l' l : Fin K, (l', l) ≠ (k, k) → ∀ i ∈ G l', ∀ j ∈ G l,
        0 < blockRankOneB G A lam k i j) := by
  have hoff_pos : ∀ l' l : Fin K, (l', l) ≠ (k, k) → ∀ i ∈ G l', ∀ j ∈ G l,
      0 < blockRankOneB G A lam k i j := fun l' l hne_kk i hi j hj ↦ by
    have hne_swap : (l, l') ≠ (k, k) := fun heq ↦
      hne_kk (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
    rw [blockRankOneB_apply_of_mem hG A lam k hi hj,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne_kk]
    exact div_pos (mul_pos (hpos l' l hne_kk i hi) (hpos l l' hne_swap j hj))
      (Finset.sum_pos (fun a ha ↦ hpos l' l hne_kk a ha) (hne l'))
  refine ⟨fun i j ↦ ?_, hoff_pos⟩
  obtain ⟨ki, hki, _⟩ := hG.existsUnique i
  obtain ⟨kj, hkj, _⟩ := hG.existsUnique j
  by_cases hkk : (ki, kj) = (k, k)
  · rw [blockRankOneB_apply_of_mem hG A lam k hki hkj, ite_eq_left_iff.mpr fun h ↦ absurd hkk h]
  · exact (hoff_pos ki kj hkk i hki j hkj).le

/-- **Nullspace Annihilation Identity**: `W_k 1_{G_l} = 0` for all `k, l : Fin K`. -/
theorem dualSlackMatrix_mulVec_indicator_eq_zero {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ m : Fin K, (G m).Nonempty)
    {A : Fin K → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ m, (A m).IsHermitian)
    (lam : ℝ) (k : Fin K)
    (hsum_ne : ∀ l' l : Fin K, (l', l) ≠ (k, k) →
      ∑ i ∈ G l', blockTargetVec G A lam k l' l i ≠ 0) :
    ∀ l : Fin K,
      (dualSlackMatrix (A k) lam (dualAlpha G A lam) (blockRankOneB G A lam k)).mulVec
        (clusterIndicator G l) = 0 := by
  intro l; ext i
  obtain ⟨l', hi, _⟩ := hG.existsUnique i
  simp only [Matrix.mulVec, dotProduct, clusterIndicator_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter, Pi.zero_apply]
  have hdiag_sum : (∑ j ∈ G l, (if i = j then lam else 0)) = if l' = l then lam else 0 := by
    by_cases hll : l' = l
    · subst hll
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_eq_single i (fun j _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij.symm)
          (fun hi' ↦ absurd hi hi'), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hll]
      exact Finset.sum_eq_zero fun j hj ↦
        ite_eq_right_iff.mpr fun heq ↦ absurd heq fun h ↦
          hll ((hG.existsUnique i).unique hi (h ▸ hj))
  have hW_sum : ∑ j ∈ G l,
      dualSlackMatrix (A k) lam (dualAlpha G A lam) (blockRankOneB G A lam k) i j =
      blockTargetVec G A lam k l' l i - ∑ j ∈ G l, blockRankOneB G A lam k i j := by
    simp_rw [dualSlackMatrix_apply]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag_sum,
      ← Finset.mul_sum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul,
      blockTargetVec_apply, hi, ↓reduceIte]
    ring
  have hB_sum : ∑ j ∈ G l, blockRankOneB G A lam k i j = blockTargetVec G A lam k l' l i := by
    by_cases hkk : (l', l) = (k, k)
    · obtain ⟨hl'_eq, hl_eq⟩ := Prod.mk.inj hkk
      cases hl'_eq; cases hl_eq
      rw [Finset.sum_congr rfl fun j hj ↦ by
          rw [blockRankOneB_apply_of_mem hG A lam k hi hj,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h],
        Finset.sum_const_zero, blockTargetVec_self_eq_zero hG hne, Pi.zero_apply]
    · rw [Finset.sum_congr rfl fun j hj ↦ by
          rw [blockRankOneB_apply_of_mem hG A lam k hi hj,
            ite_eq_right_iff.mpr fun h ↦ absurd h hkk],
        ← Finset.sum_div, ← Finset.mul_sum, ← sum_blockTargetVec_comm hA lam k l' l,
        mul_div_cancel_right₀ _ (hsum_ne l' l hkk)]
  rw [hW_sum, hB_sum, sub_self]

/-- **Explicit Dual Certificate Construction**: whenever `blockTargetVec G A lam k l' l` is
strictly positive on `G l'` for all `(l', l) ≠ (k, k)` and every slack `W_k` is positive
semidefinite, `(lam, dualAlpha G A lam, blockRankOneB G A lam)` is a valid KKT dual certificate. -/
theorem isDualCertificate_of_blockTargetVec_pos {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ m : Fin K, (G m).Nonempty)
    {A : Fin K → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ m, (A m).IsHermitian) (lam : ℝ)
    (hpos : ∀ k l' l : Fin K, (l', l) ≠ (k, k) →
      ∀ i ∈ G l', 0 < blockTargetVec G A lam k l' l i)
    (hWpsd : ∀ k : Fin K,
      (dualSlackMatrix (A k) lam (dualAlpha G A lam) (blockRankOneB G A lam k)).PosSemidef) :
    IsDualCertificate G A lam (dualAlpha G A lam) (blockRankOneB G A lam) := by
  have hsum_ne : ∀ k l' l : Fin K, (l', l) ≠ (k, k) →
      ∑ i ∈ G l', blockTargetVec G A lam k l' l i ≠ 0 := fun k l' l hkk ↦
    (Finset.sum_pos (fun i hi ↦ hpos k l' l hkk i hi) (hne l')).ne'
  refine ⟨fun k ↦ (blockRankOneB_nonneg_and_pos hG hne A lam k (hpos k)).1, hWpsd,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · have hW := isHermitian_dualSlackMatrix (hA k) (isHermitian_blockRankOneB hG hA lam k)
      lam (dualAlpha G A lam)
    rw [trace_mul_eq_sum_mul hW]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ G k
    · have hind := congrFun (dualSlackMatrix_mulVec_indicator_eq_zero hG hne hA lam k
        (hsum_ne k) k) i
      simp only [Matrix.mulVec, dotProduct, clusterIndicator_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter, Pi.zero_apply] at hind
      have hpt : ∀ j : Fin n,
          dualSlackMatrix (A k) lam (dualAlpha G A lam) (blockRankOneB G A lam k) i j *
          clusterLiftedMatrix G k i j = if j ∈ G k then ((G k).card : ℝ)⁻¹ *
            dualSlackMatrix (A k) lam (dualAlpha G A lam) (blockRankOneB G A lam k) i j
          else 0 := fun j ↦ by
        by_cases hj : j ∈ G k
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, clusterLiftedMatrix_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, hj⟩ h, mul_comm]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, clusterLiftedMatrix_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj, mul_zero]
      rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_ite_mem, Finset.univ_inter,
        ← Finset.mul_sum, hind, mul_zero]
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [clusterLiftedMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi, mul_zero]
  · rw [trace_mul_eq_sum_mul (isHermitian_blockRankOneB hG hA lam k)]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i ∈ G k ∧ j ∈ G k
    · rw [blockRankOneB_apply_of_mem hG A lam k hij.1 hij.2,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_mul]
    · rw [clusterLiftedMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero]

/-- **End-to-End Deterministic LA-SDP Exact Recovery**: if `blockTargetVec G A lam k l' l` is
strictly positive on `G l'` for all `(l', l) ≠ (k, k)` and every slack `W_k` is positive
semidefinite and strictly positive definite on `Γ \ {0}`, then `clusterLiftedMatrix G` is the
unique global maximizer of `lasdpObjective A` over `IsLASDPFeasible n K`. -/
theorem lasdp_exact_recovery_of_blockTargetVec_pos {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ m : Fin K, (G m).Nonempty)
    {A : Fin K → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ m, (A m).IsHermitian) (lam : ℝ)
    (hpos : ∀ k l' l : Fin K, (l', l) ≠ (k, k) →
      ∀ i ∈ G l', 0 < blockTargetVec G A lam k l' l i)
    (hWpsd : ∀ k : Fin K,
      (dualSlackMatrix (A k) lam (dualAlpha G A lam) (blockRankOneB G A lam k)).PosSemidef)
    (hW_strict : ∀ k : Fin K, ∀ v : Fin n → ℝ, InOrthogonalSpan G v → v ≠ 0 →
      0 < dotProduct v ((dualSlackMatrix (A k) lam (dualAlpha G A lam)
        (blockRankOneB G A lam k)).mulVec v))
    {Z : Fin K → Matrix (Fin n) (Fin n) ℝ} (hZ : IsLASDPFeasible n K Z)
    (hmax : lasdpObjective A (clusterLiftedMatrix G) ≤ lasdpObjective A Z) :
    Z = clusterLiftedMatrix G :=
  dual_certificate_unique_maximizer_of_pos hG hne hA
    (fun k ↦ isHermitian_blockRankOneB hG hA lam k)
    (isDualCertificate_of_blockTargetVec_pos hG hne hA lam hpos hWpsd)
    hW_strict (fun k l l' hne_kk i hi j hj ↦
      (blockRankOneB_nonneg_and_pos hG hne A lam k (hpos k)).2 l' l hne_kk i hi j hj) hZ hmax

end RankOneBlockConstruction

/-! ### 3. Quadratic Form Decompositions on the Orthogonal Complement -/

section QuadraticFormDecomposition

/-- Quadratic form expansion of the dual slack matrix `W_k` on `Γ`: for any `v` with
`InOrthogonalSpan G v`, `v ⬝ᵥ (W_k *ᵥ v) = lam * ‖v‖^2 - v ⬝ᵥ (A_k *ᵥ v) - v ⬝ᵥ (B_k *ᵥ v)`. -/
theorem dotProduct_dualSlackMatrix_mulVec_eq {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (k : Fin K)
    {v : Fin n → ℝ} (hv : InOrthogonalSpan G v) :
    dotProduct v ((dualSlackMatrix (A k) lam (dualAlpha G A lam)
        (blockRankOneB G A lam k)).mulVec v) =
      lam * (∑ i : Fin n, v i ^ 2) - dotProduct v ((A k).mulVec v) -
        dotProduct v ((blockRankOneB G A lam k).mulVec v) := by
  have hsum_v : ∑ i : Fin n, v i = 0 := by
    rw [sum_univ_eq_sum_biUnion hG]; exact Finset.sum_eq_zero fun l _ ↦ hv l
  set alpha := dualAlpha G A lam
  set B := blockRankOneB G A lam k
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, dualSlackMatrix_apply]
  have hpoint : ∀ i j : Fin n, v i * (((if i = j then lam else 0) +
      (1 / 2 : ℝ) * (alpha i + alpha j) - A k i j - B i j) * v j) =
      (if i = j then lam * v i ^ 2 else 0) +
      (1 / 2 : ℝ) * ((v i * alpha i) * v j + v i * (alpha j * v j)) -
      v i * (A k i j * v j) - v i * (B i j * v j) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]; ring
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then lam * v i ^ 2 else 0) =
      ∑ i : Fin n, lam * v i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have halpha : (∑ i : Fin n, ∑ j : Fin n,
      (1 / 2 : ℝ) * ((v i * alpha i) * v j + v i * (alpha j * v j))) = 0 := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_v]
    ring
  rw [hdiag, halpha, add_zero]

/-- Quadratic form identity `S_k(v) = v ⬝ᵥ (laSimMatrix Sigma X *ᵥ v)` for zero-sum vectors
`∑ i, v i = 0`. -/
theorem dotProduct_laSimMatrix_mulVec_eq {p n : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {v : Fin n → ℝ} (hv : ∑ i : Fin n, v i = 0) :
    dotProduct v ((laSimMatrix Sigma X).mulVec v) =
      mahalanobisInner Sigma⁻¹ (∑ i : Fin n, v i • X i) (∑ i : Fin n, v i • X i) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, laSimMatrix_apply]
  have hpoint : ∀ i j : Fin n, v i * ((-Real.log Sigma.det - (1 / 2 : ℝ) *
      (mahalanobisInner Sigma⁻¹ (X i) (X i) + mahalanobisInner Sigma⁻¹ (X j) (X j)) +
      mahalanobisInner Sigma⁻¹ (X i) (X j)) * v j) =
      (-Real.log Sigma.det) * v i * v j -
      (1 / 2 : ℝ) * (v i * mahalanobisInner Sigma⁻¹ (X i) (X i)) * v j -
      (1 / 2 : ℝ) * v i * (v j * mahalanobisInner Sigma⁻¹ (X j) (X j)) +
      mahalanobisInner Sigma⁻¹ (v i • X i) (v j • X j) := fun i j ↦ by
    rw [mahalanobisInner_smul_left, mahalanobisInner_smul_right]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpoint i j]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, (-Real.log Sigma.det) * v i * v j) = 0 := by
    simp_rw [← Finset.mul_sum, hv, mul_zero, Finset.sum_const_zero]
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      (1 / 2 : ℝ) * (v i * mahalanobisInner Sigma⁻¹ (X i) (X i)) * v j) = 0 := by
    simp_rw [← Finset.mul_sum, hv, mul_zero, Finset.sum_const_zero]
  have h3 : (∑ i : Fin n, ∑ j : Fin n,
      (1 / 2 : ℝ) * v i * (v j * mahalanobisInner Sigma⁻¹ (X j) (X j))) = 0 := by
    calc (∑ i : Fin n, ∑ j : Fin n,
        (1 / 2 : ℝ) * v i * (v j * mahalanobisInner Sigma⁻¹ (X j) (X j)))
      _ = ∑ j : Fin n, ∑ i : Fin n,
          ((1 / 2 : ℝ) * (v j * mahalanobisInner Sigma⁻¹ (X j) (X j))) * v i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by
          rw [Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, hv, mul_zero],
            Finset.sum_const_zero]
  rw [h1, h2, h3]
  simp only [sub_zero, zero_add, mahalanobisInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ (mahalanobisInner_sum_right _ _ _ _).symm

/-- Quadratic form identity `S_k(v)` specialized to `InOrthogonalSpan G v`. -/
theorem dotProduct_laSimMatrix_mulVec_eq_of_inOrthogonalSpan {p n K : ℕ}
    {G : Fin K → Finset (Fin n)} (hG : IsLabelPartition n K G)
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    {v : Fin n → ℝ} (hv : InOrthogonalSpan G v) :
    dotProduct v ((laSimMatrix Sigma X).mulVec v) =
      mahalanobisInner Sigma⁻¹ (∑ i : Fin n, v i • X i) (∑ i : Fin n, v i • X i) :=
  dotProduct_laSimMatrix_mulVec_eq Sigma X
    (by rw [sum_univ_eq_sum_biUnion hG]; exact Finset.sum_eq_zero fun l _ ↦ hv l)

/-- Quadratic form expansion `T_k(v) = v ⬝ᵥ (blockRankOneB G A lam k *ᵥ v)` across diagonal
(`l ≠ k`) and off-diagonal (`l' ≠ l`) cluster blocks. -/
theorem dotProduct_blockRankOneB_mulVec_eq {n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (A : Fin K → Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (k : Fin K) (v : Fin n → ℝ) :
    dotProduct v ((blockRankOneB G A lam k).mulVec v) =
      (∑ l ∈ Finset.univ.erase k,
        (∑ i ∈ G l, v i * blockTargetVec G A lam k l l i) ^ 2 /
          (∑ i ∈ G l, blockTargetVec G A lam k l l i)) +
      ∑ l' : Fin K, ∑ l ∈ Finset.univ.erase l',
        ((∑ i ∈ G l', v i * blockTargetVec G A lam k l' l i) *
          (∑ j ∈ G l, v j * blockTargetVec G A lam k l l' j)) /
          (∑ i ∈ G l', blockTargetVec G A lam k l' l i) := by
  let term : Fin K → Fin K → ℝ := fun l' l ↦
    ((∑ i ∈ G l', v i * blockTargetVec G A lam k l' l i) *
      (∑ j ∈ G l, v j * blockTargetVec G A lam k l l' j)) /
      (∑ i ∈ G l', blockTargetVec G A lam k l' l i)
  have hblock : ∀ l' l : Fin K,
      (∑ i ∈ G l', ∑ j ∈ G l, v i * blockRankOneB G A lam k i j * v j) =
        if (l', l) = (k, k) then 0 else term l' l := fun l' l ↦ by
    by_cases hkk : (l', l) = (k, k)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkk h]
      exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [blockRankOneB_apply_of_mem hG A lam k hi hj,
          ite_eq_left_iff.mpr fun h ↦ absurd hkk h, mul_zero, zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkk]
      have hpt : ∀ i ∈ G l', ∀ j ∈ G l, v i * blockRankOneB G A lam k i j * v j =
          ((v i * blockTargetVec G A lam k l' l i) *
            (v j * blockTargetVec G A lam k l l' j)) /
            (∑ a ∈ G l', blockTargetVec G A lam k l' l a) := fun i hi j hj ↦ by
        rw [blockRankOneB_apply_of_mem hG A lam k hi hj,
          ite_eq_right_iff.mpr fun h ↦ absurd h hkk]; ring
      rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hpt i hi j hj]
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, term]
  have hquad : dotProduct v ((blockRankOneB G A lam k).mulVec v) =
      ∑ l' : Fin K, ∑ l : Fin K, if (l', l) = (k, k) then 0 else term l' l := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [sum_univ_eq_sum_biUnion hG]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    have hinner : (∑ i ∈ G l', ∑ j : Fin n, v i * (blockRankOneB G A lam k i j * v j)) =
        ∑ i ∈ G l', ∑ l : Fin K, ∑ j ∈ G l, v i * blockRankOneB G A lam k i j * v j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [sum_univ_eq_sum_biUnion hG]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ hblock l' l
  have hsplit_l' : ∀ l' : Fin K,
      (∑ l : Fin K, if (l', l) = (k, k) then 0 else term l' l) =
        (if l' = k then 0 else term l' l') + ∑ l ∈ Finset.univ.erase l', term l' l := fun l' ↦ by
    rw [← Finset.add_sum_erase Finset.univ
      (fun l ↦ if (l', l) = (k, k) then 0 else term l' l) (Finset.mem_univ l')]
    congr 1
    · by_cases hlk : l' = k <;> simp [hlk]
    · exact Finset.sum_congr rfl fun l hl ↦ by
        have hne_kk : (l', l) ≠ (k, k) := fun heq ↦
          Finset.ne_of_mem_erase hl ((congrArg Prod.snd heq).trans (congrArg Prod.fst heq).symm)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_kk]
  have hdiag_sum : (∑ l' : Fin K, if l' = k then 0 else term l' l') =
      ∑ l ∈ Finset.univ.erase k,
        (∑ i ∈ G l, v i * blockTargetVec G A lam k l l i) ^ 2 /
          (∑ i ∈ G l, blockTargetVec G A lam k l l i) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun l' ↦ if l' = k then 0 else term l' l') (Finset.mem_univ k),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hl)]; simp [term, sq]
  rw [hquad, Finset.sum_congr rfl fun l' _ ↦ hsplit_l' l', Finset.sum_add_distrib, hdiag_sum]

/-- Exact `V_{k, l, l'}^{(1..4)}` decomposition of `∑ j ∈ G l', v j * blockTargetVec ... j`
for `X j = μ l' + ε j` and zero-sum cluster weights `∑ j ∈ G l', v j = 0`. -/
theorem sum_v_mul_blockTargetVec_eq {p n K : ℕ} {G : Fin K → Finset (Fin n)}
    (hG : IsLabelPartition n K G) (hne : ∀ m : Fin K, (G m).Nonempty)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (hSigma : ∀ m, (Sigma m).IsHermitian)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    (ε : Fin n → EuclideanSpace ℝ (Fin p))
    (hX : ∀ m : Fin K, ∀ j ∈ G m, X j = μ m + ε j) (lam : ℝ) (k l' l : Fin K)
    {v : Fin n → ℝ} (hv : ∑ j ∈ G l', v j = 0) :
    ∑ j ∈ G l', v j * blockTargetVec G (fun m ↦ laSimMatrix (Sigma m) X) lam k l' l j =
      ((G l).card : ℝ) * (
        mahalanobisInner (Sigma l)⁻¹ (μ l' - μ l) (∑ j ∈ G l', v j • ε j) +
        (mahalanobisInner (Sigma l')⁻¹ (((G l').card : ℝ)⁻¹ • ∑ i ∈ G l', ε i)
          (∑ j ∈ G l', v j • ε j) -
        mahalanobisInner (Sigma l)⁻¹ (((G l).card : ℝ)⁻¹ • ∑ i ∈ G l, ε i)
          (∑ j ∈ G l', v j • ε j)) +
        (1 / 2 : ℝ) * ∑ j ∈ G l', v j * (mahalanobisInner (Sigma l)⁻¹ (ε j) (ε j) -
          mahalanobisInner (Sigma l')⁻¹ (ε j) (ε j))) +
      ∑ j ∈ G l', v j *
        ∑ b ∈ G l, (laSimMatrix (Sigma l) X j b - laSimMatrix (Sigma k) X j b) := by
  let A : Fin K → Matrix (Fin n) (Fin n) ℝ := fun m ↦ laSimMatrix (Sigma m) X
  by_cases hll : l' = l
  · rcases hll with rfl
    have hdiag_lhs : ∑ j ∈ G l', v j * blockTargetVec G A lam k l' l' j =
        ∑ j ∈ G l', v j * ∑ b ∈ G l', (A l' j b - A k j b) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [blockTargetVec_diag_eq hG hne A lam k l' hj, Finset.sum_sub_distrib]
    rw [hdiag_lhs]
    simp only [sub_self, mahalanobisInner_zero_left, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add, A]
  · have hstep1 : ∑ j ∈ G l', v j * blockTargetVec G A lam k l' l j =
        (∑ j ∈ G l', v j * blockTargetVec G A lam l l' l j) +
          ∑ j ∈ G l', v j * ∑ b ∈ G l, (A l j b - A k j b) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [blockTargetVec_offDiag_eq G A lam hll hj, Finset.sum_sub_distrib]; ring
    let epsBar : Fin K → EuclideanSpace ℝ (Fin p) := fun m ↦
      ((G m).card : ℝ)⁻¹ • ∑ i ∈ G m, ε i
    have hmean : ∀ m : Fin K, sampleMean G X m = μ m + epsBar m := fun m ↦ by
      have hcard : ((G m).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne m).card_ne_zero
      rw [sampleMean_apply, Finset.sum_congr rfl fun i hi ↦ hX m i hi, Finset.sum_add_distrib,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, ← mul_smul,
        inv_mul_cancel₀ hcard, one_smul]
    have hinv : ∀ m : Fin K, (Sigma m)⁻¹.IsHermitian := fun m ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, (hSigma m).eq]
    let c₀ : ℝ := -(((G l').card : ℝ) + (G l).card) / (2 * (G l').card) * lam +
      ((G l).card : ℝ) / 2 * (
        (mahalanobisInner (Sigma l)⁻¹ (μ l - μ l' + epsBar l) (μ l - μ l' + epsBar l) +
          Real.log (Sigma l).det) -
        (mahalanobisInner (Sigma l')⁻¹ (epsBar l') (epsBar l') + Real.log (Sigma l').det))
    have hpt : ∀ j ∈ G l', v j * blockTargetVec G A lam l l' l j =
        v j * c₀ + ((G l).card : ℝ) * (v j * mahalanobisInner (Sigma l)⁻¹ (μ l' - μ l) (ε j)) +
        ((G l).card : ℝ) * (v j * mahalanobisInner (Sigma l')⁻¹ (epsBar l') (ε j)) -
        ((G l).card : ℝ) * (v j * mahalanobisInner (Sigma l)⁻¹ (epsBar l) (ε j)) +
        ((G l).card : ℝ) * ((1 / 2 : ℝ) * (v j * (mahalanobisInner (Sigma l)⁻¹ (ε j) (ε j) -
          mahalanobisInner (Sigma l')⁻¹ (ε j) (ε j)))) := fun j hj ↦ by
      have hlin : mahalanobisInner (Sigma l)⁻¹ (μ l - μ l' + epsBar l) (ε j) =
          -mahalanobisInner (Sigma l)⁻¹ (μ l' - μ l) (ε j) +
            mahalanobisInner (Sigma l)⁻¹ (epsBar l) (ε j) := by
        have hdecomp : μ l - μ l' + epsBar l = (-1 : ℝ) • (μ l' - μ l) + epsBar l := by
          rw [neg_one_smul]; abel
        rw [hdecomp, mahalanobisInner_add_left, mahalanobisInner_smul_left]; ring
      rw [blockTargetVec_laSimMatrix_eq hG hne Sigma hSigma X lam hll hj,
        hmean l, hmean l', hX l' j hj,
        (by abel : (μ l + epsBar l) - (μ l' + ε j) = (μ l - μ l' + epsBar l) - ε j),
        (by abel : (μ l' + epsBar l') - (μ l' + ε j) = epsBar l' - ε j),
        mahalanobisInner_sub_self (hinv l), mahalanobisInner_sub_self (hinv l'), hlin]
      dsimp only [c₀]; ring
    have hlin_sum : ∀ Ω : Matrix (Fin p) (Fin p) ℝ, ∀ u : EuclideanSpace ℝ (Fin p),
        (∑ j ∈ G l', v j * mahalanobisInner Ω u (ε j)) =
          mahalanobisInner Ω u (∑ j ∈ G l', v j • ε j) := fun Ω u ↦ by
      rw [mahalanobisInner_sum_right]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mahalanobisInner_smul_right]
    have hsum_main : ∑ j ∈ G l', v j * blockTargetVec G A lam l l' l j =
        ((G l).card : ℝ) * (
          mahalanobisInner (Sigma l)⁻¹ (μ l' - μ l) (∑ j ∈ G l', v j • ε j) +
          (mahalanobisInner (Sigma l')⁻¹ (epsBar l') (∑ j ∈ G l', v j • ε j) -
            mahalanobisInner (Sigma l)⁻¹ (epsBar l) (∑ j ∈ G l', v j • ε j)) +
          (1 / 2 : ℝ) * ∑ j ∈ G l', v j * (mahalanobisInner (Sigma l)⁻¹ (ε j) (ε j) -
            mahalanobisInner (Sigma l')⁻¹ (ε j) (ε j))) := by
      rw [Finset.sum_congr rfl hpt]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hv, zero_mul, zero_add, hlin_sum]
      ring
    rw [hstep1, hsum_main]

end QuadraticFormDecomposition

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

private lemma posDef_diagonal_fin2 {d₀ d₁ : ℝ} (h₀ : 0 < d₀) (h₁ : 0 < d₁) :
    (Matrix.diagonal ![d₀, d₁]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases (by by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2]) :
      x 0 ≠ 0 ∨ x 1 ≠ 0) with hne | hne
  · nlinarith [mul_pos h₀ (sq_pos_of_ne_zero hne), sq_nonneg (x 1)]
  · nlinarith [mul_pos h₁ (sq_pos_of_ne_zero hne), sq_nonneg (x 0)]

private lemma inv_diag2 {d₀ d₁ : ℝ} (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    (Matrix.diagonal ![d₀, d₁])⁻¹ = Matrix.diagonal ![d₀⁻¹, d₁⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [h₀, h₁]

private lemma mahalanobis_diag2 {d₀ d₁ : ℝ} (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    mahalanobisInner (Matrix.diagonal ![d₀, d₁])⁻¹ x y =
      d₀⁻¹ * (x 0 * y 0) + d₁⁻¹ * (x 1 * y 1) := by
  rw [mahalanobisInner_eq_dotProduct, inv_diag2 h₀ h₁]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma det_diag2 (d₀ d₁ : ℝ) : (Matrix.diagonal ![d₀, d₁]).det = d₀ * d₁ := by
  rw [Matrix.det_diagonal, Fin.prod_univ_two]; rfl

/-- Non-vacuity witness for the rank-one block dual construction and quadratic decomposition on a
`Fin 4` anisotropic 2-cluster partition in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_dualCertificate_witness : ∃ (G : Fin 2 → Finset (Fin 4))
    (Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (X : Fin 4 → EuclideanSpace ℝ (Fin 2)),
    IsLabelPartition 4 2 G ∧ (∀ k, (G k).Nonempty) ∧ (∀ k, (Sigma k).PosDef) ∧
    (∀ k l, (dualSlackMatrix (laSimMatrix (Sigma k) X) 1
      (dualAlpha G (fun m ↦ laSimMatrix (Sigma m) X) 1)
      (blockRankOneB G (fun m ↦ laSimMatrix (Sigma m) X) 1 k)).mulVec
        (clusterIndicator G l) = 0) := by
  let z : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  set G : Fin 2 → Finset (Fin 4) := ProbabilityTheory.clusterFiber z
  let Sigma : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![2, 1], Matrix.diagonal ![1, 2]]
  let X : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, -2]]
  have hG : IsLabelPartition 4 2 G := isLabelPartition_fiber z
  have hsum0 : ∀ f : Fin 4 → ℝ, ∑ i ∈ G 0, f i = f 0 + f 1 := fun f ↦ by
    rw [show G 0 = {0, 1} by ext i; fin_cases i <;> simp [G, z], Finset.sum_pair (by decide)]
  have hsum1 : ∀ f : Fin 4 → ℝ, ∑ i ∈ G 1, f i = f 2 + f 3 := fun f ↦ by
    rw [show G 1 = {2, 3} by ext i; fin_cases i <;> simp [G, z], Finset.sum_pair (by decide)]
  have hcard0 : ((G 0).card : ℝ) = 2 := by
    rw [show G 0 = {0, 1} by ext i; fin_cases i <;> simp [G, z]]; norm_num
  have hcard1 : ((G 1).card : ℝ) = 2 := by
    rw [show G 1 = {2, 3} by ext i; fin_cases i <;> simp [G, z]]; norm_num
  have hm00 : (0 : Fin 4) ∈ G 0 := by simp [G, z]
  have hm10 : (1 : Fin 4) ∈ G 0 := by simp [G, z]
  have hm20 : (2 : Fin 4) ∉ G 0 := by simp [G, z]
  have hm30 : (3 : Fin 4) ∉ G 0 := by simp [G, z]
  have hm01 : (0 : Fin 4) ∉ G 1 := by simp [G, z]
  have hm11 : (1 : Fin 4) ∉ G 1 := by simp [G, z]
  have hm21 : (2 : Fin 4) ∈ G 1 := by simp [G, z]
  have hm31 : (3 : Fin 4) ∈ G 1 := by simp [G, z]
  have hne : ∀ k : Fin 2, (G k).Nonempty :=
    Fin.forall_fin_two.mpr ⟨⟨0, hm00⟩, ⟨2, hm21⟩⟩
  have hSigma : ∀ k : Fin 2, (Sigma k).PosDef := Fin.forall_fin_two.mpr ⟨posDef_diagonal_fin2
    (by norm_num) (by norm_num), posDef_diagonal_fin2 (by norm_num) (by norm_num)⟩
  have hA : ∀ k : Fin 2, (laSimMatrix (Sigma k) X).IsHermitian := fun k ↦
    isHermitian_laSimMatrix (hSigma k).isHermitian X
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x <;> [left; right] <;> rfl
  have hx0 : (X 0) 0 = 1 ∧ (X 0) 1 = 0 := ⟨rfl, rfl⟩
  have hx1 : (X 1) 0 = -1 ∧ (X 1) 1 = 0 := ⟨rfl, rfl⟩
  have hx2 : (X 2) 0 = 0 ∧ (X 2) 1 = 2 := ⟨rfl, rfl⟩
  have hx3 : (X 3) 0 = 0 ∧ (X 3) 1 = -2 := ⟨rfl, rfl⟩
  have hsum_ne : ∀ k l' l : Fin 2, (l', l) ≠ (k, k) →
      ∑ i ∈ G l', blockTargetVec G (fun m ↦ laSimMatrix (Sigma m) X) 1 k l' l i ≠ 0 := by
    intro k l' l hkk
    rcases hfin2 k with rfl | rfl <;> rcases hfin2 l' with rfl | rfl <;>
      rcases hfin2 l with rfl | rfl <;> (try exact absurd rfl hkk) <;>
      · simp only [blockTargetVec_apply, dualAlpha_apply, Fin.sum_univ_two, hsum0, hsum1,
          hcard0, hcard1, hm00, hm10, hm20, hm30, hm01, hm11, hm21, hm31, ↓reduceIte,
          laSimMatrix_apply, Sigma, Matrix.cons_val_zero, Matrix.cons_val_one, det_diag2,
          mahalanobis_diag2 (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0),
          mahalanobis_diag2 (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
        simp only [hx0.1, hx0.2, hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2]
        ring_nf
        norm_num
  exact ⟨G, Sigma, X, hG, hne, hSigma, fun k l ↦
    dualSlackMatrix_mulVec_indicator_eq_zero hG hne hA 1 k (hsum_ne k) l⟩

end Witnesses

end Papers.arxiv_2209_15097
