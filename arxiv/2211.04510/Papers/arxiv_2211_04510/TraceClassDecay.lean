module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.Defs

/-!
# Trace-Class Ideal Closure and Exponential Decay Criteria

Establishes the two-sided ideal closure and trace linearity/cyclicity properties of
`IsTraceClassOp`, proves the rank-one $\ell^1$ site-basis trace-class criterion and diagonal trace
evaluation on `SingleParticleHilbert σ`, and deduces trace-class membership for exponentially
localized operators, separated spatial projector products, three-sector products, and higher-order
two-sector and four-quadrant commutators.

## Main declarations

- `IsTraceClassOp.zero`, `IsTraceClassOp.add`, `IsTraceClassOp.neg`, `IsTraceClassOp.sub`,
  `IsTraceClassOp.smul`, `IsTraceClassOp.mul_left`, `IsTraceClassOp.mul_right`,
  `IsTraceClassOp.adjoint`, `IsTraceClassOp.comm_pow`: two-sided $*$-ideal and commutator closure.
- `operatorTrace_add`, `operatorTrace_neg`, `operatorTrace_sub`, `operatorTrace_smul`,
  `operatorTrace_mul_comm`, `operatorTrace_comm_eq_zero`: trace linearity and cyclicity.
- `isTraceClassOp_of_summable_siteBasis`, `operatorTrace_eq_tsum_siteBasis`,
  `isTraceClassOp_of_matrix_exp_decay`: site-basis trace-class and exponential decay criteria.
- `isTraceClassOp_spatialProj_sep_mul_spatialProj`, `isTraceClassOp_triple_sector`,
  `isTraceClassOp_triple_sector_pow`, `isTraceClassOp_comm_sector`,
  `isTraceClassOp_comm_sector_pow`, `isTraceClassOp_comm_quadrant_pow`,
  `isTraceClassOp_spatialProj_of_finite`: geometric trace-class theorems for sector and quadrant
  partitions.

## Source correspondence

`main.tex`, Sections 2.1–2.2 & Appendix A:
- Section 2.1 (, Eqs. 2.2–2.3) & Appendix A
  (, Eqs. A.1–A.3): trace-class convergence of
  $\nu(P)$, $\alpha_3(m, n)$, $\alpha_2(m, n)$, and $\rho(m, n)$.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Trace-class ideal closure and diagonal trace on `SingleParticleHilbert σ` -/

section TraceClassIdeal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem IsTraceClassOp.zero : IsTraceClassOp (0 : H →L[ℂ] H) := by
  rw [isTraceClassOp_def]
  exact Submodule.zero_mem _

theorem IsTraceClassOp.add {S T : H →L[ℂ] H} (hS : IsTraceClassOp S) (hT : IsTraceClassOp T) :
    IsTraceClassOp (S + T) := by
  rw [isTraceClassOp_def] at hS hT ⊢
  exact Submodule.add_mem _ hS hT

theorem IsTraceClassOp.neg {T : H →L[ℂ] H} (hT : IsTraceClassOp T) : IsTraceClassOp (-T) := by
  rw [isTraceClassOp_def] at hT ⊢
  exact Submodule.neg_mem _ hT

theorem IsTraceClassOp.sub {S T : H →L[ℂ] H} (hS : IsTraceClassOp S) (hT : IsTraceClassOp T) :
    IsTraceClassOp (S - T) := by
  rw [isTraceClassOp_def] at hS hT ⊢
  exact Submodule.sub_mem _ hS hT

theorem IsTraceClassOp.smul (c : ℂ) {T : H →L[ℂ] H} (hT : IsTraceClassOp T) :
    IsTraceClassOp (c • T) := by
  rw [isTraceClassOp_def] at hT ⊢
  exact Submodule.smul_mem _ c hT

theorem IsTraceClassOp.mul_left (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : IsTraceClassOp T) :
    IsTraceClassOp (A * T) := by
  rw [isTraceClassOp_def, ← TauCeti.mem_nuclearOperators_iff_mem_traceClass,
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top] at hT
  rw [isTraceClassOp_def]
  exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT A

theorem IsTraceClassOp.mul_right {T : H →L[ℂ] H} (hT : IsTraceClassOp T) (A : H →L[ℂ] H) :
    IsTraceClassOp (T * A) := by
  rw [isTraceClassOp_def, ← TauCeti.mem_nuclearOperators_iff_mem_traceClass,
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top] at hT
  rw [isTraceClassOp_def]
  exact ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hT A

theorem IsTraceClassOp.adjoint {T : H →L[ℂ] H} (hT : IsTraceClassOp T) :
    IsTraceClassOp (ContinuousLinearMap.adjoint T) := by
  rw [isTraceClassOp_def] at hT ⊢
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  rw [hfac, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact hS₁.adjoint.comp_mem_traceClass hS₂

theorem IsTraceClassOp.comm_pow {X Y : H →L[ℂ] H} (hXY : IsTraceClassOp (X * Y - Y * X)) :
    ∀ m n : ℕ, IsTraceClassOp (X ^ m * Y ^ n - Y ^ n * X ^ m) := by
  have h1 : ∀ m : ℕ, IsTraceClassOp (X ^ m * Y - Y * X ^ m) := by
    intro m
    induction m with
    | zero => simp [IsTraceClassOp.zero]
    | succ m ih =>
      have hid : X ^ (m + 1) * Y - Y * X ^ (m + 1) =
          X ^ m * (X * Y - Y * X) + (X ^ m * Y - Y * X ^ m) * X := by
        simp only [pow_succ, mul_sub, sub_mul, mul_assoc]
        abel
      rw [hid]
      exact (hXY.mul_left (X ^ m)).add (ih.mul_right X)
  intro m n
  induction n with
  | zero => simp [IsTraceClassOp.zero]
  | succ n ih =>
    have hid : X ^ m * Y ^ (n + 1) - Y ^ (n + 1) * X ^ m =
        Y ^ n * (X ^ m * Y - Y * X ^ m) + (X ^ m * Y ^ n - Y ^ n * X ^ m) * Y := by
      simp only [pow_succ, mul_sub, sub_mul, mul_assoc]
      abel
    rw [hid]
    exact ((h1 m).mul_left (Y ^ n)).add (ih.mul_right Y)

theorem operatorTrace_add {S T : H →L[ℂ] H} (hS : IsTraceClassOp S) (hT : IsTraceClassOp T) :
    (S + T).operatorTrace = S.operatorTrace + T.operatorTrace := by
  rw [isTraceClassOp_def] at hS hT
  exact ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hS hT

theorem operatorTrace_neg {T : H →L[ℂ] H} (hT : IsTraceClassOp T) :
    (-T).operatorTrace = -T.operatorTrace := by
  have h := operatorTrace_add hT hT.neg
  rw [add_neg_cancel, ContinuousLinearMap.operatorTrace_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem operatorTrace_sub {S T : H →L[ℂ] H} (hS : IsTraceClassOp S) (hT : IsTraceClassOp T) :
    (S - T).operatorTrace = S.operatorTrace - T.operatorTrace := by
  rw [sub_eq_add_neg, operatorTrace_add hS hT.neg, operatorTrace_neg hT, sub_eq_add_neg]

theorem operatorTrace_smul (c : ℂ) (T : H →L[ℂ] H) :
    (c • T).operatorTrace = c * T.operatorTrace := by
  simp [ContinuousLinearMap.operatorTrace_smul]

theorem operatorTrace_mul_comm {T : H →L[ℂ] H} (hT : IsTraceClassOp T) (A : H →L[ℂ] H) :
    (A * T).operatorTrace = (T * A).operatorTrace := by
  rw [isTraceClassOp_def] at hT
  exact ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hT A

theorem operatorTrace_comm_eq_zero (S : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : IsTraceClassOp T) :
    (S * T - T * S).operatorTrace = 0 := by
  rw [operatorTrace_sub (hT.mul_left S) (hT.mul_right S), operatorTrace_mul_comm hT S, sub_self]

end TraceClassIdeal

/-- Rank-one $\ell^1$ trace-class criterion on `SingleParticleHilbert σ`: if the basis image norms
$\|T|j\rangle\|$ are summable over $j \in \mathbb{Z}^2 \times \sigma$, then $T$ is trace-class. -/
theorem isTraceClassOp_of_summable_siteBasis {σ : Type*}
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hsum : Summable fun j : LatticeSite σ ↦ ‖T (siteBasis j)‖) :
    IsTraceClassOp T := by
  rw [isTraceClassOp_def, ← TauCeti.mem_nuclearOperators_iff_mem_traceClass,
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top, ← TauCeti.nuclearGauge_eq_nuclearENorm]
  have hrep : ∀ ψ : SingleParticleHilbert σ,
      HasSum (fun j : LatticeSite σ ↦ (innerSL ℂ (siteBasis j) ψ) • T (siteBasis j)) (T ψ) := by
    intro ψ
    have hb := (siteHilbertBasis σ).hasSum_repr ψ
    have hmap := hb.map T T.continuous
    refine hmap.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply]
    rw [map_smul, innerSL_apply_apply, (siteHilbertBasis σ).repr_apply_apply,
      siteHilbertBasis_apply]
  have hle : TauCeti.nuclearGauge ℂ _ _ T ≤
      ∑' j : LatticeSite σ, ‖innerSL ℂ (siteBasis j)‖ₑ * ‖T (siteBasis j)‖ₑ :=
    TauCeti.nuclearGauge_le_tsum_of_hasSum hrep
  have hnorm1 : ∀ j : LatticeSite σ, ‖innerSL ℂ (siteBasis j)‖ₑ = 1 := by
    intro j
    rw [← ofReal_norm, innerSL_apply_norm, siteBasis_norm, ENNReal.ofReal_one]
  simp_rw [hnorm1, one_mul, ← ofReal_norm] at hle
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum] at hle
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- The canonical operator trace of a trace-class operator on `SingleParticleHilbert σ` equals the
diagonal sum over the orthonormal lattice site basis. -/
theorem operatorTrace_eq_tsum_siteBasis {σ : Type*}
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hT : IsTraceClassOp T) :
    T.operatorTrace = ∑' j : LatticeSite σ, ⟪siteBasis j, T (siteBasis j)⟫_ℂ := by
  rw [isTraceClassOp_def] at hT
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT
    (siteHilbertBasis σ)]
  refine tsum_congr fun j ↦ ?_
  rw [siteHilbertBasis_apply]

/-! ### Exponential decay summability on $\mathbb{Z}^2 \times \sigma$ -/

section ExpDecay

private lemma summable_exp_neg_abs_int {r : ℝ} (hr : 0 < r) :
    Summable fun x : ℤ ↦ Real.exp (-r * |(x : ℝ)|) := by
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-r)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine hgeom.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    ring_nf
  · refine (hgeom.mul_left (Real.exp (-r))).congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    ring_nf

private lemma summable_exp_neg_latNorm_prod {r : ℝ} (hr : 0 < r) :
    Summable fun p : ℤ × ℤ ↦ Real.exp (-r * latNorm p) := by
  have heq : (fun p : ℤ × ℤ ↦ Real.exp (-r * latNorm p)) =
      fun p ↦ Real.exp (-r * |(p.1 : ℝ)|) * Real.exp (-r * |(p.2 : ℝ)|) := by
    ext p
    rw [latNorm_def, mul_add, Real.exp_add]
  rw [heq]
  exact (summable_exp_neg_abs_int hr).mul_of_nonneg (summable_exp_neg_abs_int hr)
    (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)

/-- Summability of $e^{-r \|j\|_1}$ over $j \in \mathbb{Z}^2 \times \sigma$ for finite $\sigma$
and $r > 0$. -/
theorem summable_exp_neg_latNorm_site {σ : Type*} [Finite σ] {r : ℝ} (hr : 0 < r) :
    Summable fun j : LatticeSite σ ↦ Real.exp (-r * latNorm j.1) := by
  cases nonempty_fintype σ
  rw [summable_prod_of_nonneg (fun _ ↦ Real.exp_nonneg _)]
  refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (summable_exp_neg_latNorm_prod hr).mul_left _

private lemma norm_le_tsum_siteBasis_coord {σ : Type*} (φ : SingleParticleHilbert σ)
    (hsum : Summable fun j : LatticeSite σ ↦ ‖⟪siteBasis j, φ⟫_ℂ‖) :
    ‖φ‖ ≤ ∑' j : LatticeSite σ, ‖⟪siteBasis j, φ⟫_ℂ‖ := by
  have hnorm_eq : (fun j : LatticeSite σ ↦
      ‖((siteHilbertBasis σ).repr φ) j • siteHilbertBasis σ j‖) =
      fun j ↦ ‖⟪siteBasis j, φ⟫_ℂ‖ := by
    ext j
    rw [(siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply, norm_smul, siteBasis_norm,
      mul_one]
  have hsum_norm : Summable fun j : LatticeSite σ ↦
      ‖((siteHilbertBasis σ).repr φ) j • siteHilbertBasis σ j‖ := by
    rwa [hnorm_eq]
  have h1 := norm_tsum_le_tsum_norm hsum_norm
  rw [((siteHilbertBasis σ).hasSum_repr φ).tsum_eq, hnorm_eq] at h1
  exact h1

/-- Any bounded operator on `SingleParticleHilbert σ` (`[Finite σ]`) whose matrix elements decay
exponentially in $\|j\|_1 + \|k\|_1$ is trace-class. -/
theorem isTraceClassOp_of_matrix_exp_decay {σ : Type*} [Finite σ]
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    {M r : ℝ} (hr : 0 < r)
    (hdec : ∀ j k : LatticeSite σ,
      ‖⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ ≤ M * Real.exp (-r * (latNorm j.1 + latNorm k.1))) :
    IsTraceClassOp T := by
  refine isTraceClassOp_of_summable_siteBasis ?_
  have hbase := summable_exp_neg_latNorm_site (σ := σ) hr
  set Z : ℝ := ∑' j : LatticeSite σ, Real.exp (-r * latNorm j.1)
  refine (hbase.mul_left (M * Z)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hk_row : ∀ j : LatticeSite σ,
      ‖⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ ≤
        (M * Real.exp (-r * latNorm k.1)) * Real.exp (-r * latNorm j.1) := by
    intro j
    refine (hdec j k).trans_eq ?_
    rw [mul_add, Real.exp_add]
    ring
  have hk_sum : Summable fun j : LatticeSite σ ↦ ‖⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ :=
    (hbase.mul_left (M * Real.exp (-r * latNorm k.1))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hk_row
  refine (norm_le_tsum_siteBasis_coord (T (siteBasis k)) hk_sum).trans ?_
  refine (hk_sum.tsum_le_tsum hk_row (hbase.mul_left _)).trans_eq ?_
  rw [tsum_mul_left]
  ring

end ExpDecay

/-! ### Trace-class membership for separated spatial projectors and commutators -/

section GeometricTraceClass

/-- Symmetry of the spatial projector inner product $\langle \Pi_S \psi, \varphi \rangle =
\langle \psi, \Pi_S \varphi \rangle$. -/
theorem inner_spatialProj_left {σ : Type*} (S : Set (ℤ × ℤ))
    (ψ φ : SingleParticleHilbert σ) :
    ⟪spatialProj S ψ, φ⟫_ℂ = ⟪ψ, spatialProj S φ⟫_ℂ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (spatialProj_isSelfAdjoint S) ψ φ

/-- Resolution of the identity $\Pi_A + \Pi_B + \Pi_C = 1$ for a three-sector partition. -/
theorem spatialProj_add_compl_of_tripartition {σ : Type*} (S : SectorPartition) :
    (spatialProj S.A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) +
      spatialProj S.B + spatialProj S.C = 1 := by
  rw [← spatialProj_union_of_disjoint S.disjoint_AB,
    ← spatialProj_union_of_disjoint (Disjoint.union_left S.disjoint_CA.symm S.disjoint_BC),
    S.union_eq_univ, spatialProj_univ]

/-- Resolution of the identity $\Pi_1 + \Pi_2 + \Pi_3 + \Pi_4 = 1$ for a four-quadrant
partition. -/
theorem spatialProj_quadrant_sum {σ : Type*} (Q : FourQuadrantPartition) :
    (spatialProj Q.Q₁ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) +
      spatialProj Q.Q₂ + spatialProj Q.Q₃ + spatialProj Q.Q₄ = 1 := by
  have h123 : Disjoint (Q.Q₁ ∪ Q.Q₂) Q.Q₃ :=
    Disjoint.union_left Q.disjoint_13 Q.disjoint_23
  have h1234 : Disjoint (Q.Q₁ ∪ Q.Q₂ ∪ Q.Q₃) Q.Q₄ :=
    Disjoint.union_left (Disjoint.union_left Q.disjoint_14 Q.disjoint_24) Q.disjoint_34
  rw [← spatialProj_union_of_disjoint Q.disjoint_12,
    ← spatialProj_union_of_disjoint h123,
    ← spatialProj_union_of_disjoint h1234,
    Q.union_eq_univ, spatialProj_univ]

/-- If two spatial subsets $U, V \subseteq \mathbb{Z}^2$ are linearly separated through the origin,
then $\Pi_U P \Pi_V$ is trace-class. -/
theorem isTraceClassOp_spatialProj_sep_mul_spatialProj {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {U V : Set (ℤ × ℤ)} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ a ∈ U, ∀ b ∈ V, c * (latNorm a + latNorm b) ≤ latDist a b) :
    IsTraceClassOp (spatialProj U * P.op * spatialProj V) := by
  have hC : 0 ≤ P.decayConst := P.decayConst_pos.le
  let T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    spatialProj U * P.op * spatialProj V
  refine isTraceClassOp_of_matrix_exp_decay (T := T) (M := P.decayConst)
    (div_pos hc P.corrLength_pos) fun j k ↦ ?_
  have hinner : ⟪siteBasis j, T (siteBasis k)⟫_ℂ =
      ⟪spatialProj U (siteBasis j), P.op (spatialProj V (siteBasis k))⟫_ℂ := by
    dsimp only [T]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact (inner_spatialProj_left U (siteBasis j) (P.op (spatialProj V (siteBasis k)))).symm
  rw [hinner, spatialProj_siteBasis U j, spatialProj_siteBasis V k]
  split_ifs with hj hk
  · refine (P.decay j k).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    have h1 := hsep j.1 hj k.1 hk
    have h2 := P.corrLength_pos
    rw [div_eq_mul_inv, div_eq_mul_inv]
    nlinarith [inv_pos.mpr h2]
  · simp only [map_zero, inner_zero_right, norm_zero]
    positivity
  · simp only [inner_zero_left, norm_zero]
    positivity
  · simp only [inner_zero_left, norm_zero]
    positivity

theorem isTraceClassOp_quadrant_one_three {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (Q : FourQuadrantPartition) :
    IsTraceClassOp (spatialProj Q.Q₁ * P.op * spatialProj Q.Q₃) :=
  isTraceClassOp_spatialProj_sep_mul_spatialProj P zero_lt_one fun a ha b hb ↦ by
    simpa using Q.sep_13 a ha b hb

theorem isTraceClassOp_quadrant_three_one {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (Q : FourQuadrantPartition) :
    IsTraceClassOp (spatialProj Q.Q₃ * P.op * spatialProj Q.Q₁) :=
  isTraceClassOp_spatialProj_sep_mul_spatialProj P zero_lt_one fun a ha b hb ↦ by
    rw [latDist_comm, add_comm]
    simpa using Q.sep_13 b hb a ha

theorem isTraceClassOp_quadrant_two_four {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (Q : FourQuadrantPartition) :
    IsTraceClassOp (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) :=
  isTraceClassOp_spatialProj_sep_mul_spatialProj P zero_lt_one fun a ha b hb ↦ by
    simpa using Q.sep_24 a ha b hb

theorem isTraceClassOp_quadrant_four_two {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (Q : FourQuadrantPartition) :
    IsTraceClassOp (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) :=
  isTraceClassOp_spatialProj_sep_mul_spatialProj P zero_lt_one fun a ha b hb ↦ by
    rw [latDist_comm, add_comm]
    simpa using Q.sep_24 b hb a ha

private lemma inner_P_mul_spatialProj_mul_P {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (V : Set (ℤ × ℤ)) (j k : LatticeSite σ) :
    ⟪siteBasis j,
        ((P.op * spatialProj V * P.op : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis k))⟫_ℂ =
      ∑' l : LatticeSite σ, @ite _ (l.1 ∈ V) (Classical.propDecidable _)
        (⟪siteBasis j, P.op (siteBasis l)⟫_ℂ * ⟪siteBasis l, P.op (siteBasis k)⟫_ℂ) 0 := by
  let f : SingleParticleHilbert σ →L[ℂ] ℂ :=
    (innerSL ℂ (siteBasis j)).comp (P.op * spatialProj V)
  have hsum := (siteHilbertBasis σ).hasSum_repr (P.op (siteBasis k))
  have hmap := hsum.map f f.continuous
  have hval : f (P.op (siteBasis k)) =
      ⟪siteBasis j,
        ((P.op * spatialProj V * P.op : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis k))⟫_ℂ := by
    simp [f, ContinuousLinearMap.mul_def]
  rw [← hval, ← hmap.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  dsimp only [Function.comp_apply, f]
  rw [map_smul, smul_eq_mul, (siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, spatialProj_siteBasis V l]
  split_ifs with hl
  · ring
  · simp

private lemma inner_spatialProj_mul_P_mul_spatialProj_mul_P_mul_spatialProj {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (U V W : Set (ℤ × ℤ)) (j k : LatticeSite σ) :
    ⟪siteBasis j,
        ((spatialProj U * P.op * spatialProj V * P.op * spatialProj W :
            SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis k))⟫_ℂ =
      @ite _ (j.1 ∈ U ∧ k.1 ∈ W) (Classical.propDecidable _)
        (∑' l : LatticeSite σ, @ite _ (l.1 ∈ V) (Classical.propDecidable _)
          (⟪siteBasis j, P.op (siteBasis l)⟫_ℂ * ⟪siteBasis l, P.op (siteBasis k)⟫_ℂ) 0) 0 := by
  have hmul :
      ⟪siteBasis j,
        ((spatialProj U * P.op * spatialProj V * P.op * spatialProj W :
            SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ =
      ⟪spatialProj U (siteBasis j),
        ((P.op * spatialProj V * P.op : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (spatialProj W (siteBasis k)))⟫_ℂ := by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact (inner_spatialProj_left U (siteBasis j) _).symm
  rw [hmul, spatialProj_siteBasis U j, spatialProj_siteBasis W k]
  split_ifs
  · exact inner_P_mul_spatialProj_mul_P P V j k
  · tauto
  · tauto
  · simp
  · tauto
  · simp
  · tauto
  · simp

private lemma triple_sep_path_bound {S : SectorPartition} {a b d : ℤ × ℤ}
    (ha : a ∈ S.A) (hb : b ∈ S.B) (hd : d ∈ S.C) :
    (S.sepConst / 2) * (latNorm a + latNorm b + latNorm d) ≤ latDist a b + latDist b d := by
  have h1 := S.triple_sep a ha b hb d hd
  have h2 : latDist d a ≤ latDist a b + latDist b d := by
    rw [latDist_comm]
    exact latDist_triangle a b d
  linarith

/-- The truncated three-sector product $\Pi_A P \Pi_B P \Pi_C$ is trace-class for any
`SectorPartition`. -/
theorem isTraceClassOp_spatialProj_triple {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    IsTraceClassOp (spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C) := by
  set r : ℝ := S.sepConst / (2 * P.corrLength)
  have hr : 0 < r := div_pos S.sepConst_pos (mul_pos two_pos P.corrLength_pos)
  set Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)
  have hZ_sum : Summable fun l : LatticeSite σ ↦ Real.exp (-r * latNorm l.1) :=
    summable_exp_neg_latNorm_site hr
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  have hC : 0 ≤ P.decayConst := P.decayConst_pos.le
  let T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C
  refine isTraceClassOp_of_matrix_exp_decay (T := T) (M := P.decayConst ^ 2 * Z) hr
    fun j k ↦ ?_
  dsimp only [T]
  rw [inner_spatialProj_mul_P_mul_spatialProj_mul_P_mul_spatialProj]
  split_ifs with hjk
  · have hterm : ∀ l : LatticeSite σ,
        ‖@ite _ (l.1 ∈ S.B) (Classical.propDecidable _)
          (⟪siteBasis j, P.op (siteBasis l)⟫_ℂ * ⟪siteBasis l, P.op (siteBasis k)⟫_ℂ) 0‖ ≤
        (P.decayConst ^ 2 * Real.exp (-r * (latNorm j.1 + latNorm k.1))) *
          Real.exp (-r * latNorm l.1) := by
      intro l
      split_ifs with hl
      · rw [norm_mul]
        refine (mul_le_mul (P.decay j l) (P.decay l k) (norm_nonneg _)
          (by positivity)).trans ?_
        have hpath := triple_sep_path_bound hjk.1 hl hjk.2
        have hξ : 0 < P.corrLength := P.corrLength_pos
        calc P.decayConst * Real.exp (-latDist j.1 l.1 / P.corrLength) *
              (P.decayConst * Real.exp (-latDist l.1 k.1 / P.corrLength))
            = P.decayConst ^ 2 *
                (Real.exp (-latDist j.1 l.1 / P.corrLength) *
                  Real.exp (-latDist l.1 k.1 / P.corrLength)) := by ring
          _ = P.decayConst ^ 2 *
                Real.exp (-(latDist j.1 l.1 + latDist l.1 k.1) / P.corrLength) := by
              rw [← Real.exp_add]; ring_nf
          _ ≤ P.decayConst ^ 2 *
                Real.exp (-r * (latNorm j.1 + latNorm l.1 + latNorm k.1)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hdiv : r = (S.sepConst / 2) / P.corrLength := by
                dsimp only [r]; ring
              rw [hdiv, div_eq_mul_inv, div_eq_mul_inv]
              nlinarith [inv_pos.mpr hξ]
          _ = (P.decayConst ^ 2 * Real.exp (-r * (latNorm j.1 + latNorm k.1))) *
                Real.exp (-r * latNorm l.1) := by
              have hrearr : -r * (latNorm j.1 + latNorm l.1 + latNorm k.1) =
                  -r * (latNorm j.1 + latNorm k.1) + -r * latNorm l.1 := by ring
              rw [hrearr, Real.exp_add]
              ring
      · rw [norm_zero]
        positivity
    have hsum_norm : Summable fun l : LatticeSite σ ↦
        ‖@ite _ (l.1 ∈ S.B) (Classical.propDecidable _)
          (⟪siteBasis j, P.op (siteBasis l)⟫_ℂ * ⟪siteBasis l, P.op (siteBasis k)⟫_ℂ) 0‖ :=
      (hZ_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    refine (hsum_norm.tsum_le_tsum hterm (hZ_sum.mul_left _)).trans_eq ?_
    rw [tsum_mul_left]
    dsimp only [Z]
    ring
  · rw [norm_zero]
    positivity

/-- The three-sector product $P A P B P C$ is trace-class for any `SectorPartition`. -/
theorem isTraceClassOp_triple_sector {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    IsTraceClassOp (P.op * spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C) := by
  have heq : P.op * spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C =
      P.op * (spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C) := by
    simp only [mul_assoc]
  rw [heq]
  exact (isTraceClassOp_spatialProj_triple P S).mul_left P.op

/-- Higher-order three-sector products $(P A P)^m (P B P) (P C P)^n$ are trace-class for all
$m, n \ge 1$. -/
theorem isTraceClassOp_triple_sector_pow {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsTraceClassOp ((P.op * spatialProj S.A * P.op) ^ m * (P.op * spatialProj S.B * P.op) *
      (P.op * spatialProj S.C * P.op) ^ n) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hbase : IsTraceClassOp
      ((P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) *
        (P.op * spatialProj S.C * P.op)) := by
    have heq : (P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) *
        (P.op * spatialProj S.C * P.op) =
        (P.op * spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C) * P.op := by
      calc (P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) *
            (P.op * spatialProj S.C * P.op)
          = P.op * spatialProj S.A * (P.op * P.op) * spatialProj S.B * (P.op * P.op) *
              spatialProj S.C * P.op := by simp only [mul_assoc]
        _ = (P.op * spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C) *
              P.op := by rw [P.isIdempotent]
    rw [heq]
    exact (isTraceClassOp_triple_sector P S).mul_right P.op
  have hsplit : (P.op * spatialProj S.A * P.op) ^ (m' + 1) * (P.op * spatialProj S.B * P.op) *
      (P.op * spatialProj S.C * P.op) ^ (n' + 1) =
      (P.op * spatialProj S.A * P.op) ^ m' *
        ((P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) *
          (P.op * spatialProj S.C * P.op)) *
        (P.op * spatialProj S.C * P.op) ^ n' := by
    rw [pow_succ, pow_succ']
    simp only [mul_assoc]
  rw [hsplit]
  exact (hbase.mul_left _).mul_right _

private lemma two_sector_comm_alt_B {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    (P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) -
      (P.op * spatialProj S.B * P.op) * (P.op * spatialProj S.A * P.op) =
    (P.op * spatialProj S.C * P.op) * (P.op * spatialProj S.A * P.op) -
      (P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.C * P.op) := by
  have hB : (spatialProj S.B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      1 - spatialProj S.A - spatialProj S.C := by
    have hsum := spatialProj_add_compl_of_tripartition (σ := σ) S
    have h1 : (spatialProj S.A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) +
        spatialProj S.C + spatialProj S.B = 1 := by
      rw [← hsum]; abel
    rw [sub_sub, eq_sub_iff_add_eq, add_comm, h1]
  have hPP : ∀ X Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      (P.op * X * P.op) * (P.op * Y * P.op) = P.op * X * (P.op * P.op) * Y * P.op := fun _ _ ↦ by
    simp only [mul_assoc]
  rw [hB, hPP, hPP, hPP, hPP, P.isIdempotent]
  simp only [mul_sub, sub_mul, mul_one, mul_assoc, P.isIdempotent]
  abel

private lemma two_sector_comm_alt_A {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    (P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) -
      (P.op * spatialProj S.B * P.op) * (P.op * spatialProj S.A * P.op) =
    (P.op * spatialProj S.B * P.op) * (P.op * spatialProj S.C * P.op) -
      (P.op * spatialProj S.C * P.op) * (P.op * spatialProj S.B * P.op) := by
  have hA : (spatialProj S.A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      1 - spatialProj S.B - spatialProj S.C := by
    have hsum := spatialProj_add_compl_of_tripartition (σ := σ) S
    have h1 : (spatialProj S.B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) +
        spatialProj S.C + spatialProj S.A = 1 := by
      rw [← hsum]; abel
    rw [sub_sub, eq_sub_iff_add_eq, add_comm, h1]
  have hPP : ∀ X Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      (P.op * X * P.op) * (P.op * Y * P.op) = P.op * X * (P.op * P.op) * Y * P.op := fun _ _ ↦ by
    simp only [mul_assoc]
  rw [hA, hPP, hPP, hPP, hPP, P.isIdempotent]
  simp only [mul_sub, sub_mul, mul_one, mul_assoc, P.isIdempotent]
  abel

private lemma inner_P_mul_U_mul_P_mul_V_mul_P {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (U V : Set (ℤ × ℤ)) (j k : LatticeSite σ) :
    ⟪siteBasis j,
        (((P.op * spatialProj U * P.op) * (P.op * spatialProj V * P.op) :
            SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis k))⟫_ℂ =
      ∑' a : LatticeSite σ, ∑' b : LatticeSite σ,
        @ite _ (a.1 ∈ U ∧ b.1 ∈ V) (Classical.propDecidable _)
          (⟪siteBasis j, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
            ⟪siteBasis b, P.op (siteBasis k)⟫_ℂ) 0 := by
  have hid : ((P.op * spatialProj U * P.op) * (P.op * spatialProj V * P.op) :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      (P.op * spatialProj U) * (P.op * spatialProj V * P.op) := by
    calc (P.op * spatialProj U * P.op) * (P.op * spatialProj V * P.op)
        = P.op * spatialProj U * (P.op * P.op) * spatialProj V * P.op := by simp only [mul_assoc]
      _ = (P.op * spatialProj U) * (P.op * spatialProj V * P.op) := by
          rw [P.isIdempotent]; simp only [mul_assoc]
  rw [hid]
  let f : SingleParticleHilbert σ →L[ℂ] ℂ :=
    (innerSL ℂ (siteBasis j)).comp (P.op * spatialProj U)
  let R : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := P.op * spatialProj V * P.op
  have hsum := (siteHilbertBasis σ).hasSum_repr (R (siteBasis k))
  have hmap := hsum.map f f.continuous
  have hval : f (R (siteBasis k)) =
      ⟪siteBasis j,
        (((P.op * spatialProj U) * (P.op * spatialProj V * P.op) :
            SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (siteBasis k))⟫_ℂ := by
    simp [f, R, ContinuousLinearMap.mul_def]
  rw [← hval, ← hmap.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  dsimp only [Function.comp_apply, f]
  rw [map_smul, smul_eq_mul, (siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, spatialProj_siteBasis U a]
  split_ifs with ha
  · rw [inner_P_mul_spatialProj_mul_P P V a k, mul_comm, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    split_ifs
    · ring
    · tauto
    · tauto
    · simp
  · rw [map_zero, inner_zero_right, mul_zero]
    symm
    refine (tsum_congr fun b ↦ ?_).trans tsum_zero
    split_ifs
    · tauto
    · rfl

private lemma triple_exp_bound_from_anchor {c : ℝ} (hc : 0 < c) {j k a b d : ℤ × ℤ}
    (hsep : c * (latNorm a + latNorm b + latNorm d) ≤ latDist a b + latDist b d + latDist d a)
    (hdj : d = j) :
    min (c / 8) (1 / 4) * (latNorm a + latNorm b + latNorm j + latNorm k) ≤
      latDist j a + latDist a b + latDist b k := by
  subst hdj
  set r : ℝ := min (c / 8) (1 / 4)
  have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
  have hr_c : r ≤ c / 8 := min_le_left _ _
  have hr_q : r ≤ 1 / 4 := min_le_right _ _
  have hD1 : 0 ≤ latDist d a + latDist a b := add_nonneg (latDist_nonneg _ _) (latDist_nonneg _ _)
  have hD2 : 0 ≤ latDist b k := latDist_nonneg _ _
  have hA : 0 ≤ latNorm a := latNorm_nonneg _
  have hB : 0 ≤ latNorm b := latNorm_nonneg _
  have hJ : 0 ≤ latNorm d := latNorm_nonneg _
  have htri1 : latDist b d ≤ latDist d a + latDist a b := by
    rw [latDist_comm b d]
    exact latDist_triangle d a b
  have hsep' : (c / 2) * (latNorm a + latNorm b + latNorm d) ≤ latDist d a + latDist a b := by
    linarith
  have hK : latNorm k ≤ latNorm d + (latDist d a + latDist a b + latDist b k) := by
    have hk1 : latNorm k ≤ latNorm d + latDist d k := by
      simpa [latNorm_def, latDist_def] using latDist_triangle (0, 0) d k
    have hk2 : latDist d k ≤ latDist d a + latDist a b + latDist b k := by
      have ht1 := latDist_triangle d b k
      have ht2 := latDist_triangle d a b
      linarith
    linarith
  have h1 : r * (latNorm a + latNorm b + 2 * latNorm d) ≤
      (1 / 2) * (latDist d a + latDist a b) := by
    nlinarith
  have h2 : r * (latDist d a + latDist a b + latDist b k) ≤
      (1 / 2) * (latDist d a + latDist a b) + latDist b k := by
    nlinarith
  nlinarith

/-- The basic two-sector commutator $[P A P, P B P]$ is trace-class for any `SectorPartition`. -/
theorem isTraceClassOp_comm_sector {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    IsTraceClassOp
      ((P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) -
        (P.op * spatialProj S.B * P.op) * (P.op * spatialProj S.A * P.op)) := by
  set r : ℝ := min (S.sepConst / 8) (1 / 4) / P.corrLength
  have hr : 0 < r :=
    div_pos (lt_min (div_pos S.sepConst_pos (by norm_num)) (by norm_num)) P.corrLength_pos
  set Z : ℝ := ∑' a : LatticeSite σ, Real.exp (-r * latNorm a.1)
  have hZ_sum : Summable fun a : LatticeSite σ ↦ Real.exp (-r * latNorm a.1) :=
    summable_exp_neg_latNorm_site hr
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  have hC : 0 ≤ P.decayConst := P.decayConst_pos.le
  set M : ℝ := 2 * P.decayConst ^ 3 * Z ^ 2
  let T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    (P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) -
      (P.op * spatialProj S.B * P.op) * (P.op * spatialProj S.A * P.op)
  refine isTraceClassOp_of_matrix_exp_decay (T := T) (M := M) hr fun j k ↦ ?_
  dsimp only [T]
  have hbranch : ∀ (U V : Set (ℤ × ℤ)),
      (∀ a ∈ U, ∀ b ∈ V, S.sepConst * (latNorm a + latNorm b + latNorm j.1) ≤
        latDist a b + latDist b j.1 + latDist j.1 a) →
      ‖⟪siteBasis j,
          (((P.op * spatialProj U * P.op) * (P.op * spatialProj V * P.op) :
              SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
            (siteBasis k))⟫_ℂ‖ ≤
        (P.decayConst ^ 3 * Z ^ 2) * Real.exp (-r * (latNorm j.1 + latNorm k.1)) := by
    intro U V hUV
    rw [inner_P_mul_U_mul_P_mul_V_mul_P]
    have hterm_ab : ∀ a b : LatticeSite σ,
        ‖@ite _ (a.1 ∈ U ∧ b.1 ∈ V) (Classical.propDecidable _)
          (⟪siteBasis j, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
            ⟪siteBasis b, P.op (siteBasis k)⟫_ℂ) 0‖ ≤
        (P.decayConst ^ 3 * Real.exp (-r * (latNorm j.1 + latNorm k.1)) *
          Real.exp (-r * latNorm a.1)) * Real.exp (-r * latNorm b.1) := by
      intro a b
      split_ifs with hab
      · rw [norm_mul, norm_mul]
        have hdec := mul_le_mul (mul_le_mul (P.decay j a) (P.decay a b) (norm_nonneg _)
          (by positivity)) (P.decay b k) (norm_nonneg _) (by positivity)
        refine hdec.trans ?_
        have hpath :=
          triple_exp_bound_from_anchor (k := k.1) S.sepConst_pos (hUV a.1 hab.1 b.1 hab.2) rfl
        have hξ : 0 < P.corrLength := P.corrLength_pos
        calc P.decayConst * Real.exp (-latDist j.1 a.1 / P.corrLength) *
              (P.decayConst * Real.exp (-latDist a.1 b.1 / P.corrLength)) *
              (P.decayConst * Real.exp (-latDist b.1 k.1 / P.corrLength))
            = P.decayConst ^ 3 *
                (Real.exp (-latDist j.1 a.1 / P.corrLength) *
                  Real.exp (-latDist a.1 b.1 / P.corrLength) *
                  Real.exp (-latDist b.1 k.1 / P.corrLength)) := by ring
          _ = P.decayConst ^ 3 *
                Real.exp (-(latDist j.1 a.1 + latDist a.1 b.1 + latDist b.1 k.1) /
                  P.corrLength) := by
              rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ P.decayConst ^ 3 *
                Real.exp (-r * (latNorm a.1 + latNorm b.1 + latNorm j.1 + latNorm k.1)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              dsimp only [r]
              rw [div_eq_mul_inv, div_eq_mul_inv]
              nlinarith [inv_pos.mpr hξ]
          _ = (P.decayConst ^ 3 * Real.exp (-r * (latNorm j.1 + latNorm k.1)) *
                Real.exp (-r * latNorm a.1)) * Real.exp (-r * latNorm b.1) := by
              have hrearr : -r * (latNorm a.1 + latNorm b.1 + latNorm j.1 + latNorm k.1) =
                  -r * (latNorm j.1 + latNorm k.1) + -r * latNorm a.1 + -r * latNorm b.1 := by
                ring
              rw [hrearr, Real.exp_add, Real.exp_add]
              ring
      · rw [norm_zero]
        positivity
    have hsum_b : ∀ a : LatticeSite σ, Summable fun b : LatticeSite σ ↦
        ‖@ite _ (a.1 ∈ U ∧ b.1 ∈ V) (Classical.propDecidable _)
          (⟪siteBasis j, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
            ⟪siteBasis b, P.op (siteBasis k)⟫_ℂ) 0‖ := fun a ↦
      (hZ_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_ab a)
    have hbound_a : ∀ a : LatticeSite σ,
        ‖∑' b : LatticeSite σ, @ite _ (a.1 ∈ U ∧ b.1 ∈ V) (Classical.propDecidable _)
          (⟪siteBasis j, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
            ⟪siteBasis b, P.op (siteBasis k)⟫_ℂ) 0‖ ≤
        (P.decayConst ^ 3 * Real.exp (-r * (latNorm j.1 + latNorm k.1)) * Z) *
          Real.exp (-r * latNorm a.1) := by
      intro a
      refine (norm_tsum_le_tsum_norm (hsum_b a)).trans ?_
      refine ((hsum_b a).tsum_le_tsum (hterm_ab a) (hZ_sum.mul_left _)).trans_eq ?_
      rw [tsum_mul_left]
      dsimp only [Z]
      ring
    have hsum_a : Summable fun a : LatticeSite σ ↦
        ‖∑' b : LatticeSite σ, @ite _ (a.1 ∈ U ∧ b.1 ∈ V) (Classical.propDecidable _)
          (⟪siteBasis j, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis b)⟫_ℂ *
            ⟪siteBasis b, P.op (siteBasis k)⟫_ℂ) 0‖ :=
      (hZ_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_a
    refine (norm_tsum_le_tsum_norm hsum_a).trans ?_
    refine (hsum_a.tsum_le_tsum hbound_a (hZ_sum.mul_left _)).trans_eq ?_
    rw [tsum_mul_left]
    dsimp only [Z]
    ring
  have huniv : j.1 ∈ S.A ∪ S.B ∪ S.C := by rw [S.union_eq_univ]; trivial
  rcases huniv with (hjA | hjB) | hjC
  · rw [two_sector_comm_alt_A P S, sub_apply, inner_sub_right]
    have h1 := hbranch S.B S.C fun a ha b hb ↦ by
      have := S.triple_sep j.1 hjA a ha b hb
      linarith [latDist_comm j.1 a, latDist_comm b j.1]
    have h2 := hbranch S.C S.B fun a ha b hb ↦ by
      have := S.triple_sep j.1 hjA b hb a ha
      linarith [latDist_comm j.1 b, latDist_comm a b, latDist_comm a j.1]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [M]
    linarith
  · rw [two_sector_comm_alt_B P S, sub_apply, inner_sub_right]
    have h1 := hbranch S.C S.A fun a ha b hb ↦ by
      have := S.triple_sep b hb j.1 hjB a ha
      linarith [latDist_comm b j.1, latDist_comm j.1 a, latDist_comm a b]
    have h2 := hbranch S.A S.C fun a ha b hb ↦ by
      have := S.triple_sep a ha j.1 hjB b hb
      linarith [latDist_comm a j.1, latDist_comm j.1 b, latDist_comm b a]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [M]
    linarith
  · rw [sub_apply, inner_sub_right]
    have h1 := hbranch S.A S.B fun a ha b hb ↦ S.triple_sep a ha b hb j.1 hjC
    have h2 := hbranch S.B S.A fun a ha b hb ↦ by
      have := S.triple_sep b hb a ha j.1 hjC
      linarith [latDist_comm a b, latDist_comm b j.1, latDist_comm j.1 a]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [M]
    linarith

/-- Higher-order two-sector commutators $[(P A P)^m, (P B P)^n]$ are trace-class for all
$m, n \in \mathbb{N}$ (in particular for $m, n \ge 1$). -/
theorem isTraceClassOp_comm_sector_pow {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) (m n : ℕ) :
    IsTraceClassOp
      ((P.op * spatialProj S.A * P.op) ^ m * (P.op * spatialProj S.B * P.op) ^ n -
        (P.op * spatialProj S.B * P.op) ^ n * (P.op * spatialProj S.A * P.op) ^ m) :=
  (isTraceClassOp_comm_sector P S).comm_pow m n

/-- Associated three-sector partition $(Q_1, Q_2, Q_3 \cup Q_4)$ of a four-quadrant partition. -/
def FourQuadrantPartition.toSector (Q : FourQuadrantPartition) : SectorPartition where
  A := Q.Q₁
  B := Q.Q₂
  C := Q.Q₃ ∪ Q.Q₄
  disjoint_AB := Q.disjoint_12
  disjoint_BC := Disjoint.union_right Q.disjoint_23 Q.disjoint_24
  disjoint_CA := Disjoint.union_left Q.disjoint_13.symm Q.disjoint_14.symm
  union_eq_univ := by
    rw [← Set.union_assoc, Q.union_eq_univ]
  sepConst := 1 / 2
  sepConst_pos := by norm_num
  triple_sep := by
    rintro a ha b hb d (hd3 | hd4)
    · have h13 := Q.sep_13 a ha d hd3
      have htri : latNorm b ≤ latNorm a + latDist a b := by
        simpa [latNorm_def, latDist_def] using latDist_triangle (0, 0) a b
      linarith [latDist_comm a d, latDist_nonneg b d, latNorm_nonneg a, latNorm_nonneg d,
        latDist_nonneg a b]
    · have h24 := Q.sep_24 b hb d hd4
      have htri : latNorm a ≤ latNorm b + latDist b a := by
        simpa [latNorm_def, latDist_def] using latDist_triangle (0, 0) b a
      linarith [latDist_comm b a, latDist_nonneg d a, latNorm_nonneg b, latNorm_nonneg d,
        latDist_nonneg a b]

@[simp]
theorem FourQuadrantPartition.toSector_A (Q : FourQuadrantPartition) :
    Q.toSector.A = Q.Q₁ := by
  rw [FourQuadrantPartition.toSector]

@[simp]
theorem FourQuadrantPartition.toSector_B (Q : FourQuadrantPartition) :
    Q.toSector.B = Q.Q₂ := by
  rw [FourQuadrantPartition.toSector]

@[simp]
theorem FourQuadrantPartition.toSector_C (Q : FourQuadrantPartition) :
    Q.toSector.C = Q.Q₃ ∪ Q.Q₄ := by
  rw [FourQuadrantPartition.toSector]

/-- Cyclic rotation $(Q_4, Q_1, Q_2 \cup Q_3)$ of a four-quadrant partition. -/
def FourQuadrantPartition.toSectorRot (Q : FourQuadrantPartition) : SectorPartition where
  A := Q.Q₄
  B := Q.Q₁
  C := Q.Q₂ ∪ Q.Q₃
  disjoint_AB := Q.disjoint_14.symm
  disjoint_BC := Disjoint.union_right Q.disjoint_12 Q.disjoint_13
  disjoint_CA := Disjoint.union_left Q.disjoint_24 Q.disjoint_34
  union_eq_univ := by
    ext p
    have hu : p ∈ Q.Q₁ ∪ Q.Q₂ ∪ Q.Q₃ ∪ Q.Q₄ := by rw [Q.union_eq_univ]; trivial
    simp only [Set.mem_union, Set.mem_univ, iff_true] at hu ⊢
    tauto
  sepConst := 1 / 2
  sepConst_pos := by norm_num
  triple_sep := by
    rintro a ha b hb d (hd2 | hd3)
    · have h24 := Q.sep_24 d hd2 a ha
      have htri : latNorm b ≤ latNorm a + latDist a b := by
        simpa [latNorm_def, latDist_def] using latDist_triangle (0, 0) a b
      linarith [latDist_nonneg b d, latNorm_nonneg a, latNorm_nonneg d, latDist_nonneg a b]
    · have h13 := Q.sep_13 b hb d hd3
      have htri : latNorm a ≤ latNorm b + latDist b a := by
        simpa [latNorm_def, latDist_def] using latDist_triangle (0, 0) b a
      linarith [latDist_comm b a, latDist_nonneg d a, latNorm_nonneg b, latNorm_nonneg d,
        latDist_nonneg a b]

@[simp]
theorem FourQuadrantPartition.toSectorRot_A (Q : FourQuadrantPartition) :
    Q.toSectorRot.A = Q.Q₄ := by
  rw [FourQuadrantPartition.toSectorRot]

@[simp]
theorem FourQuadrantPartition.toSectorRot_B (Q : FourQuadrantPartition) :
    Q.toSectorRot.B = Q.Q₁ := by
  rw [FourQuadrantPartition.toSectorRot]

@[simp]
theorem FourQuadrantPartition.toSectorRot_C (Q : FourQuadrantPartition) :
    Q.toSectorRot.C = Q.Q₂ ∪ Q.Q₃ := by
  rw [FourQuadrantPartition.toSectorRot]

/-- Four-quadrant half-plane commutators $[(P \Pi_x P)^m, (P \Pi_y P)^n]$ are trace-class for all
$m, n \in \mathbb{N}$ (in particular for $m, n \ge 1$). -/
theorem isTraceClassOp_comm_quadrant_pow {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (Q : FourQuadrantPartition) (m n : ℕ) :
    IsTraceClassOp
      ((P.op * Q.projX * P.op) ^ m * (P.op * Q.projY * P.op) ^ n -
        (P.op * Q.projY * P.op) ^ n * (P.op * Q.projX * P.op) ^ m) := by
  refine IsTraceClassOp.comm_pow ?_ m n
  rw [Q.projX_eq_add, Q.projY_eq_add]
  have hdecomp :
      (P.op * (spatialProj Q.Q₁ + spatialProj Q.Q₄) * P.op) *
          (P.op * (spatialProj Q.Q₁ + spatialProj Q.Q₂) * P.op) -
        (P.op * (spatialProj Q.Q₁ + spatialProj Q.Q₂) * P.op) *
          (P.op * (spatialProj Q.Q₁ + spatialProj Q.Q₄) * P.op) =
      ((P.op * spatialProj Q.Q₁ * P.op) * (P.op * spatialProj Q.Q₂ * P.op) -
        (P.op * spatialProj Q.Q₂ * P.op) * (P.op * spatialProj Q.Q₁ * P.op)) +
      ((P.op * spatialProj Q.Q₄ * P.op) * (P.op * spatialProj Q.Q₁ * P.op) -
        (P.op * spatialProj Q.Q₁ * P.op) * (P.op * spatialProj Q.Q₄ * P.op)) +
      ((P.op * spatialProj Q.Q₄ * P.op) * (P.op * spatialProj Q.Q₂ * P.op)) -
      ((P.op * spatialProj Q.Q₂ * P.op) * (P.op * spatialProj Q.Q₄ * P.op)) := by
    simp only [mul_add, add_mul, mul_assoc]
    abel
  rw [hdecomp]
  have h12 := isTraceClassOp_comm_sector P Q.toSector
  have h41 := isTraceClassOp_comm_sector P Q.toSectorRot
  have h42 :
      IsTraceClassOp ((P.op * spatialProj Q.Q₄ * P.op) * (P.op * spatialProj Q.Q₂ * P.op)) := by
    have heq : (P.op * spatialProj Q.Q₄ * P.op) * (P.op * spatialProj Q.Q₂ * P.op) =
        P.op * (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) * P.op := by
      calc (P.op * spatialProj Q.Q₄ * P.op) * (P.op * spatialProj Q.Q₂ * P.op)
          = P.op * spatialProj Q.Q₄ * (P.op * P.op) * spatialProj Q.Q₂ * P.op := by
              simp only [mul_assoc]
        _ = P.op * (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) * P.op := by
              rw [P.isIdempotent]; simp only [mul_assoc]
    rw [heq]
    exact ((isTraceClassOp_quadrant_four_two P Q).mul_left P.op).mul_right P.op
  have h24 :
      IsTraceClassOp ((P.op * spatialProj Q.Q₂ * P.op) * (P.op * spatialProj Q.Q₄ * P.op)) := by
    have heq : (P.op * spatialProj Q.Q₂ * P.op) * (P.op * spatialProj Q.Q₄ * P.op) =
        P.op * (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) * P.op := by
      calc (P.op * spatialProj Q.Q₂ * P.op) * (P.op * spatialProj Q.Q₄ * P.op)
          = P.op * spatialProj Q.Q₂ * (P.op * P.op) * spatialProj Q.Q₄ * P.op := by
              simp only [mul_assoc]
        _ = P.op * (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) * P.op := by
              rw [P.isIdempotent]; simp only [mul_assoc]
    rw [heq]
    exact ((isTraceClassOp_quadrant_two_four P Q).mul_left P.op).mul_right P.op
  exact ((h12.add h41).add h42).sub h24

/-- Spatial projection onto a finite set of lattice sites yields a trace-class operator $\Pi_D$. -/
theorem isTraceClassOp_spatialProj_of_finite {σ : Type*} [Finite σ]
    {D : Set (ℤ × ℤ)} (hD : D.Finite) :
    IsTraceClassOp (spatialProj D : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) := by
  classical
  refine isTraceClassOp_of_summable_siteBasis ?_
  have hfin : {j : LatticeSite σ | j.1 ∈ D}.Finite :=
    (hD.prod Set.finite_univ).subset fun j hj ↦ ⟨hj, trivial⟩
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj ↦ ?_
  have hjD : j.1 ∉ D := fun h ↦ hj (hfin.mem_toFinset.mpr h)
  rw [spatialProj_siteBasis D j, ite_eq_right_iff.mpr (fun h ↦ absurd h hjD), norm_zero]

end GeometricTraceClass

end Papers.arxiv_2211_04510
