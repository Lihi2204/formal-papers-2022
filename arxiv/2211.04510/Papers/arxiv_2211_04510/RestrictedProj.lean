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
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import Papers.arxiv_2211_04510.TraceClassDecay

/-!
# Finite-Disk Spatial Truncations and Restricted Spectral Projectors

Defines finite spatial disks $D_R$, tripartitions $D_R = A_R \sqcup B_R \sqcup C_R$, restricted
spectral projectors $P_\Omega = \Omega P \Omega$, finite-matrix compressions `restrictedMatrix`,
finite-rank embeddings `embedFinsetMatrix`, and the matrix logarithm `logRestrictedProj`.

## Main declarations

- `diskSet`, `DiskTripartition`, `diskTripartition`: finite disks and tripartitions.
- `restrictedProj`, `restrictedMatrix`, `embedFinsetMatrix`, `logRestrictedProj`: finite-disk
  spectral restrictions and matrix logarithm via `cfc Real.log`.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp Matrix ComplexOrder

namespace Papers.arxiv_2211_04510

/-! ### Section 1: Finite-disk spatial truncations and restricted spectral projectors -/

/-- The finite spatial disk $D_R = \{p \in \mathbb{Z}^2 : \|p\|_1 \le R\}$ of $\ell^1$-radius $R$.
-/
def diskSet (R : ℝ) : Set (ℤ × ℤ) := {p | latNorm p ≤ R}

theorem diskSet_def (R : ℝ) : diskSet R = {p | latNorm p ≤ R} := by rw [diskSet]

@[simp, grind =]
theorem mem_diskSet_iff (p : ℤ × ℤ) (R : ℝ) : p ∈ diskSet R ↔ latNorm p ≤ R := by
  rw [diskSet_def]; rfl

theorem diskSet_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) : diskSet R₁ ⊆ diskSet R₂ := fun _ hp ↦
  le_trans hp h

theorem eventually_mem_diskSet (p : ℤ × ℤ) : ∀ᶠ R : ℝ in atTop, p ∈ diskSet R :=
  (Filter.eventually_ge_atTop (latNorm p)).mono fun _ hR ↦ hR

/-- Every $\ell^1$-disk $D_R \subseteq \mathbb{Z}^2$ is finite. -/
theorem diskSet_finite (R : ℝ) : (diskSet R).Finite := by
  have hsub : diskSet R ⊆ Set.Icc ⌈-R⌉ ⌊R⌋ ×ˢ Set.Icc ⌈-R⌉ ⌊R⌋ := by
    intro p hp
    rw [mem_diskSet_iff, latNorm_def] at hp
    have h1 : |(p.1 : ℝ)| ≤ R := by linarith [abs_nonneg (p.2 : ℝ)]
    have h2 : |(p.2 : ℝ)| ≤ R := by linarith [abs_nonneg (p.1 : ℝ)]
    rw [abs_le] at h1 h2
    exact ⟨⟨Int.ceil_le.mpr h1.1, Int.le_floor.mpr h1.2⟩,
      ⟨Int.ceil_le.mpr h2.1, Int.le_floor.mpr h2.2⟩⟩
  exact ((Set.finite_Icc ⌈-R⌉ ⌊R⌋).prod (Set.finite_Icc ⌈-R⌉ ⌊R⌋)).subset hsub

/-- Finite-disk tripartition $D_R = A_R \sqcup B_R \sqcup C_R$ induced by a three-sector partition
$S = (A, B, C)$ and radius $R \in \mathbb{R}$ (Appendix C). -/
structure DiskTripartition (S : SectorPartition) (R : ℝ) where
  /-- Truncated sector $A_R = A \cap D_R$. -/
  A_R : Finset (ℤ × ℤ)
  /-- Truncated sector $B_R = B \cap D_R$. -/
  B_R : Finset (ℤ × ℤ)
  /-- Truncated sector $C_R = C \cap D_R$. -/
  C_R : Finset (ℤ × ℤ)
  /-- Finite disk $D_R = \{p \in \mathbb{Z}^2 : \|p\|_1 \le R\}$. -/
  D_R : Finset (ℤ × ℤ)
  /-- Coercion equality $A_R = A \cap D_R$. -/
  coe_A_R : (A_R : Set (ℤ × ℤ)) = S.A ∩ diskSet R
  /-- Coercion equality $B_R = B \cap D_R$. -/
  coe_B_R : (B_R : Set (ℤ × ℤ)) = S.B ∩ diskSet R
  /-- Coercion equality $C_R = C \cap D_R$. -/
  coe_C_R : (C_R : Set (ℤ × ℤ)) = S.C ∩ diskSet R
  /-- Coercion equality $D_R = D_R$. -/
  coe_D_R : (D_R : Set (ℤ × ℤ)) = diskSet R

/-- Canonical finite-disk tripartition associated to `S : SectorPartition` and `R : ℝ`. -/
def diskTripartition (S : SectorPartition) (R : ℝ) : DiskTripartition S R where
  A_R := ((diskSet_finite R).inter_of_right S.A).toFinset
  B_R := ((diskSet_finite R).inter_of_right S.B).toFinset
  C_R := ((diskSet_finite R).inter_of_right S.C).toFinset
  D_R := (diskSet_finite R).toFinset
  coe_A_R := Set.Finite.coe_toFinset _
  coe_B_R := Set.Finite.coe_toFinset _
  coe_C_R := Set.Finite.coe_toFinset _
  coe_D_R := Set.Finite.coe_toFinset _

namespace DiskTripartition

variable {S : SectorPartition} {R : ℝ} (T : DiskTripartition S R)

theorem disjoint_AB : Disjoint T.A_R T.B_R := by
  rw [← Finset.disjoint_coe, T.coe_A_R, T.coe_B_R]
  exact S.disjoint_AB.mono Set.inter_subset_left Set.inter_subset_left

theorem disjoint_BC : Disjoint T.B_R T.C_R := by
  rw [← Finset.disjoint_coe, T.coe_B_R, T.coe_C_R]
  exact S.disjoint_BC.mono Set.inter_subset_left Set.inter_subset_left

theorem disjoint_CA : Disjoint T.C_R T.A_R := by
  rw [← Finset.disjoint_coe, T.coe_C_R, T.coe_A_R]
  exact S.disjoint_CA.mono Set.inter_subset_left Set.inter_subset_left

theorem union_eq_D_R : T.A_R ∪ T.B_R ∪ T.C_R = T.D_R := by
  apply Finset.coe_injective
  push_cast
  rw [T.coe_A_R, T.coe_B_R, T.coe_C_R, T.coe_D_R]
  ext p
  have hu : p ∈ S.A ∪ S.B ∪ S.C := by rw [S.union_eq_univ]; trivial
  simp only [Set.mem_union, Set.mem_inter_iff] at hu ⊢
  tauto

/-- Spatial projector onto $A_R$. -/
def projA_R {σ : Type*} : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  spatialProj (T.A_R : Set (ℤ × ℤ))

/-- Spatial projector onto $B_R$. -/
def projB_R {σ : Type*} : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  spatialProj (T.B_R : Set (ℤ × ℤ))

/-- Spatial projector onto $C_R$. -/
def projC_R {σ : Type*} : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  spatialProj (T.C_R : Set (ℤ × ℤ))

/-- Spatial projector onto $D_R$. -/
def projD_R {σ : Type*} : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  spatialProj (T.D_R : Set (ℤ × ℤ))

theorem projA_R_add_projB_R_add_projC_R {σ : Type*} :
    (T.projA_R : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) + T.projB_R + T.projC_R =
      T.projD_R := by
  have hAB : Disjoint (T.A_R : Set (ℤ × ℤ)) (T.B_R : Set (ℤ × ℤ)) :=
    Finset.disjoint_coe.mpr T.disjoint_AB
  have hABC : Disjoint ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) (T.C_R : Set (ℤ × ℤ)) := by
    rw [Finset.coe_union, Set.disjoint_union_left]
    exact ⟨(Finset.disjoint_coe.mpr T.disjoint_CA).symm, Finset.disjoint_coe.mpr T.disjoint_BC⟩
  rw [projA_R, projB_R, ← spatialProj_union_of_disjoint hAB, ← Finset.coe_union,
    projC_R, ← spatialProj_union_of_disjoint hABC, ← Finset.coe_union, T.union_eq_D_R, projD_R]

end DiskTripartition

section FiniteRankTrace

theorem ext_siteBasis_inner {σ : Type*} {ψ φ : SingleParticleHilbert σ}
    (h : ∀ i : LatticeSite σ, ⟪siteBasis i, ψ⟫_ℂ = ⟪siteBasis i, φ⟫_ℂ) : ψ = φ := by
  refine (siteHilbertBasis σ).repr.injective ?_
  ext i
  rw [(siteHilbertBasis σ).repr_apply_apply, (siteHilbertBasis σ).repr_apply_apply,
    siteHilbertBasis_apply]
  exact h i

theorem ext_clm_siteBasis {σ : Type*}
    {A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (h : ∀ i j : LatticeSite σ, ⟪siteBasis i, A (siteBasis j)⟫_ℂ =
      ⟪siteBasis i, B (siteBasis j)⟫_ℂ) : A = B := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_siteBasis_inner fun i ↦ ?_
  have hrepr := (siteHilbertBasis σ).hasSum_repr ψ
  have hA : HasSum (fun j ↦ ((siteHilbertBasis σ).repr ψ j) *
      ⟪siteBasis i, A (siteBasis j)⟫_ℂ) ⟪siteBasis i, A ψ⟫_ℂ := by
    have h1 := A.hasSum hrepr
    have h2 := ((innerSL ℂ (siteBasis i)).hasSum h1)
    refine h2.congr_fun fun j ↦ ?_
    simp [siteHilbertBasis_apply]
  have hB : HasSum (fun j ↦ ((siteHilbertBasis σ).repr ψ j) *
      ⟪siteBasis i, B (siteBasis j)⟫_ℂ) ⟪siteBasis i, B ψ⟫_ℂ := by
    have h1 := B.hasSum hrepr
    have h2 := ((innerSL ℂ (siteBasis i)).hasSum h1)
    refine h2.congr_fun fun j ↦ ?_
    simp [siteHilbertBasis_apply]
  exact hA.unique (by simpa only [h i] using hB)

private lemma mem_traceClass_mul_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : IsTraceClassOp T) : IsTraceClassOp (A * T) := by
  rw [isTraceClassOp_def] at hT ⊢
  have hlt : T.nuclearENorm < ∞ :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hT)
  exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hlt A

private lemma mem_traceClass_mul_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsTraceClassOp T) (A : H →L[ℂ] H) : IsTraceClassOp (T * A) := by
  rw [isTraceClassOp_def] at hT ⊢
  have hlt : T.nuclearENorm < ∞ :=
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hT)
  exact ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hlt A

private lemma operatorTrace_sub_of_mem_traceClass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S T : H →L[ℂ] H}
    (hS : IsTraceClassOp S) (hT : IsTraceClassOp T) :
    (S - T).operatorTrace = S.operatorTrace - T.operatorTrace := by
  rw [isTraceClassOp_def] at hS hT
  have hnegT :
      -T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    Submodule.neg_mem _ hT
  rw [sub_eq_add_neg, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hS hnegT,
    ContinuousLinearMap.operatorTrace_neg, sub_eq_add_neg]

theorem operatorTrace_sum_of_mem_traceClass {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (s : Finset ι) (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s, IsTraceClassOp (f i)) :
    (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      calc (0 : H →L[ℂ] H).operatorTrace
          = ((0 : ℂ) • (0 : H →L[ℂ] H)).operatorTrace := by rw [zero_smul]
        _ = (0 : ℂ) * (0 : H →L[ℂ] H).operatorTrace := ContinuousLinearMap.operatorTrace_smul _ _
        _ = 0 := zero_mul _
  | @insert a s has ih =>
      have ha : IsTraceClassOp (f a) := hf a (Finset.mem_insert_self a s)
      have hs : ∀ i ∈ s, IsTraceClassOp (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum : IsTraceClassOp (∑ i ∈ s, f i) := by
        rw [isTraceClassOp_def]
        exact Submodule.sum_mem _ fun i hi ↦ by simpa [isTraceClassOp_def] using hs i hi
      rw [Finset.sum_insert has, Finset.sum_insert has,
        ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
          (by simpa [isTraceClassOp_def] using ha) (by simpa [isTraceClassOp_def] using hsum),
        ih hs]

/-- Any spatial projector onto a finite subset `F : Finset (ℤ × ℤ)` is trace-class. -/
theorem spatialProj_finset_mem_traceClass {σ : Type*} [Finite σ] (F : Finset (ℤ × ℤ)) :
    IsTraceClassOp (spatialProj (F : Set (ℤ × ℤ)) :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) := by
  classical
  cases nonempty_fintype σ
  have heq : (spatialProj (F : Set (ℤ × ℤ)) :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      ∑ k ∈ F ×ˢ (Finset.univ : Finset σ),
        InnerProductSpace.rankOne ℂ (siteBasis k) (siteBasis k) := by
    refine ext_clm_siteBasis fun i j ↦ ?_
    rw [spatialProj_siteBasis, FunLike.coe_sum, Finset.sum_apply, inner_sum]
    have hterm (k : LatticeSite σ) :
        ⟪siteBasis i, InnerProductSpace.rankOne ℂ (siteBasis k) (siteBasis k) (siteBasis j)⟫_ℂ =
          if k = j then (if i = j then 1 else 0) else 0 := by
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_siteBasis, inner_siteBasis]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    simp_rw [hterm]
    by_cases hj : j.1 ∈ (F : Set (ℤ × ℤ))
    · have hj' : j ∈ F ×ˢ (Finset.univ : Finset σ) :=
        Finset.mem_product.mpr ⟨Finset.mem_coe.mp hj, Finset.mem_univ _⟩
      have hite : @ite _ (j.1 ∈ (F : Set (ℤ × ℤ))) (Classical.propDecidable _)
          (siteBasis j) 0 = siteBasis j :=
        @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hj h
      rw [hite, inner_siteBasis, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; exact ite_eq_right_iff.mpr fun h ↦ absurd h hkj
      · intro hnj; exact absurd hj' hnj
    · have hite : @ite _ (j.1 ∈ (F : Set (ℤ × ℤ))) (Classical.propDecidable _)
          (siteBasis j) 0 = 0 :=
        @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hj
      rw [hite, inner_zero_right, eq_comm, Finset.sum_eq_zero]
      intro k hk
      refine ite_eq_right_iff.mpr fun hkj ↦ absurd ?_ hj
      rw [← hkj]
      exact Finset.mem_coe.mpr (Finset.mem_product.mp hk).1
  rw [isTraceClassOp_def, heq]
  exact Submodule.sum_mem _ fun j _ ↦ ContinuousLinearMap.rankOne_mem_traceClass _ _

/-- Cyclicity of `operatorTrace` across a finite-set spatial projector `spatialProj F`. -/
theorem operatorTrace_mul_spatialProj_finset_comm {σ : Type*} [Finite σ]
    (F : Finset (ℤ × ℤ)) (X Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    (X * spatialProj (F : Set (ℤ × ℤ)) * Y).operatorTrace =
      (Y * X * spatialProj (F : Set (ℤ × ℤ))).operatorTrace := by
  have hF : IsTraceClassOp (spatialProj (F : Set (ℤ × ℤ)) :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :=
    spatialProj_finset_mem_traceClass (σ := σ) F
  have hFY : IsTraceClassOp ((spatialProj (F : Set (ℤ × ℤ)) :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) * Y) :=
    mem_traceClass_mul_right hF Y
  rw [isTraceClassOp_def] at hF hFY
  have h1 := ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hFY X
  have h2 := ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hF (Y * X)
  have heq1 : X ∘L (spatialProj (F : Set (ℤ × ℤ)) * Y) =
      X * spatialProj (F : Set (ℤ × ℤ)) * Y := (mul_assoc _ _ _).symm
  have heq2 : (spatialProj (F : Set (ℤ × ℤ)) * Y) ∘L X =
      spatialProj (F : Set (ℤ × ℤ)) ∘L (Y * X) := mul_assoc _ _ _
  calc (X * spatialProj (F : Set (ℤ × ℤ)) * Y).operatorTrace
      = (X ∘L (spatialProj (F : Set (ℤ × ℤ)) * Y)).operatorTrace := by rw [heq1]
    _ = ((spatialProj (F : Set (ℤ × ℤ)) * Y) ∘L X).operatorTrace := h1
    _ = (spatialProj (F : Set (ℤ × ℤ)) ∘L (Y * X)).operatorTrace := by rw [heq2]
    _ = ((Y * X) ∘L spatialProj (F : Set (ℤ × ℤ))).operatorTrace := h2.symm
    _ = (Y * X * spatialProj (F : Set (ℤ × ℤ))).operatorTrace := rfl

end FiniteRankTrace

section RestrictedProj

/-- Spectral projector $P$ restricted to a spatial region $\Omega \subseteq \mathbb{Z}^2$:
$P_\Omega := \Omega P \Omega$ (Section 3, line 468 & Appendix C, line 976). -/
def restrictedProj {σ : Type*} [Fintype σ] (P : GappedProjector σ) (Ω : Set (ℤ × ℤ)) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  spatialProj Ω * P.op * spatialProj Ω

theorem restrictedProj_def {σ : Type*} [Fintype σ] (P : GappedProjector σ) (Ω : Set (ℤ × ℤ)) :
    restrictedProj P Ω = spatialProj Ω * P.op * spatialProj Ω := by rw [restrictedProj]

/-- Every restricted spectral projector $P_\Omega = \Omega P \Omega$ is self-adjoint. -/
theorem restrictedProj_isSelfAdjoint {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Ω : Set (ℤ × ℤ)) : IsSelfAdjoint (restrictedProj P Ω) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  have hΩ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (spatialProj_isSelfAdjoint (σ := σ) Ω))
  have hP := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp P.isSelfAdjoint)
  calc ⟪restrictedProj P Ω ψ, φ⟫_ℂ
      = ⟪spatialProj Ω (P.op (spatialProj Ω ψ)), φ⟫_ℂ := rfl
    _ = ⟪P.op (spatialProj Ω ψ), spatialProj Ω φ⟫_ℂ := hΩ _ _
    _ = ⟪spatialProj Ω ψ, P.op (spatialProj Ω φ)⟫_ℂ := hP _ _
    _ = ⟪ψ, spatialProj Ω (P.op (spatialProj Ω φ))⟫_ℂ := hΩ _ _
    _ = ⟪ψ, restrictedProj P Ω φ⟫_ℂ := rfl

private lemma gappedProjector_inner_eq_norm_sq {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (φ : SingleParticleHilbert σ) : ⟪φ, P.op φ⟫_ℂ = (‖P.op φ‖ ^ 2 : ℂ) := by
  have hP := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp P.isSelfAdjoint)
  have hidem : P.op (P.op φ) = P.op φ :=
    DFunLike.congr_fun P.isIdempotent φ
  calc ⟪φ, P.op φ⟫_ℂ = ⟪φ, P.op (P.op φ)⟫_ℂ := by rw [hidem]
    _ = ⟪P.op φ, P.op φ⟫_ℂ := (hP φ (P.op φ)).symm
    _ = (‖P.op φ‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K _

private lemma gappedProjector_norm_apply_le {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (φ : SingleParticleHilbert σ) : ‖P.op φ‖ ≤ ‖φ‖ := by
  have hsq : ‖P.op φ‖ ^ 2 ≤ ‖φ‖ * ‖P.op φ‖ := by
    have hre : (⟪φ, P.op φ⟫_ℂ).re = ‖P.op φ‖ ^ 2 := by
      rw [gappedProjector_inner_eq_norm_sq]; norm_cast
    rw [← hre]
    exact le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      (norm_inner_le_norm φ (P.op φ))
  rcases eq_or_ne ‖P.op φ‖ 0 with h0 | hne
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖P.op φ‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
    nlinarith

private lemma gappedProjector_opNorm_le_one {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    ‖P.op‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
    simpa only [one_mul] using gappedProjector_norm_apply_le P ψ

private lemma spatialProj_opNorm_le_one {σ : Type*} (Ω : Set (ℤ × ℤ)) :
    ‖(spatialProj Ω : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by norm_num)
  refine ((spatialProj Ω ψ).2.summable (by norm_num)).tsum_le_tsum (fun j ↦ ?_)
    (ψ.2.summable (by norm_num))
  simp only [spatialProj_apply]
  split_ifs
  · exact le_rfl
  · simp

private lemma spatialProj_norm_apply_le {σ : Type*} (Ω : Set (ℤ × ℤ))
    (ψ : SingleParticleHilbert σ) : ‖spatialProj Ω ψ‖ ≤ ‖ψ‖ := by
  simpa only [one_mul] using
    le_trans (ContinuousLinearMap.le_opNorm _ ψ)
      (mul_le_mul_of_nonneg_right (spatialProj_opNorm_le_one Ω) (norm_nonneg ψ))

/-- Positivity $0 \le P_\Omega$: $\mathrm{Re}\,\langle \psi, P_\Omega \psi \rangle \ge 0$. -/
theorem restrictedProj_zero_le {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Ω : Set (ℤ × ℤ)) (ψ : SingleParticleHilbert σ) :
    0 ≤ (⟪ψ, restrictedProj P Ω ψ⟫_ℂ).re := by
  have hΩ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (spatialProj_isSelfAdjoint (σ := σ) Ω))
  have heq : ⟪ψ, restrictedProj P Ω ψ⟫_ℂ = ⟪spatialProj Ω ψ, P.op (spatialProj Ω ψ)⟫_ℂ := by
    change ⟪ψ, spatialProj Ω (P.op (spatialProj Ω ψ))⟫_ℂ = _
    exact (hΩ ψ _).symm
  rw [heq, gappedProjector_inner_eq_norm_sq]
  norm_cast
  exact sq_nonneg _

/-- Contraction bound $P_\Omega \le I$:
$\mathrm{Re}\,\langle \psi, P_\Omega \psi \rangle \le \|\psi\|^2$. -/
theorem restrictedProj_le_one {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Ω : Set (ℤ × ℤ)) (ψ : SingleParticleHilbert σ) :
    (⟪ψ, restrictedProj P Ω ψ⟫_ℂ).re ≤ ‖ψ‖ ^ 2 := by
  have hΩ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (spatialProj_isSelfAdjoint (σ := σ) Ω))
  have heq : ⟪ψ, restrictedProj P Ω ψ⟫_ℂ = ⟪spatialProj Ω ψ, P.op (spatialProj Ω ψ)⟫_ℂ := by
    change ⟪ψ, spatialProj Ω (P.op (spatialProj Ω ψ))⟫_ℂ = _
    exact (hΩ ψ _).symm
  rw [heq, gappedProjector_inner_eq_norm_sq]
  norm_cast
  have h1 : ‖P.op (spatialProj Ω ψ)‖ ≤ ‖ψ‖ :=
    le_trans (gappedProjector_norm_apply_le P _) (spatialProj_norm_apply_le Ω ψ)
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Finite-matrix compression $M_{jk} = \langle j | P | k \rangle$ of $P$ onto a finite site
set $\Omega \subseteq \mathbb{Z}^2 \times \sigma$. -/
def restrictedMatrix {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Ω : Finset (LatticeSite σ)) : Matrix Ω Ω ℂ :=
  Matrix.of fun j k ↦ ⟪siteBasis j.1, P.op (siteBasis k.1)⟫_ℂ

theorem restrictedMatrix_def {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Ω : Finset (LatticeSite σ)) :
    restrictedMatrix P Ω = Matrix.of fun j k ↦ ⟪siteBasis j.1, P.op (siteBasis k.1)⟫_ℂ := by
  rw [restrictedMatrix]

@[simp, grind =]
theorem restrictedMatrix_apply {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Ω : Finset (LatticeSite σ)) (j k : Ω) :
    restrictedMatrix P Ω j k = ⟪siteBasis j.1, P.op (siteBasis k.1)⟫_ℂ := by
  rw [restrictedMatrix_def, Matrix.of_apply]

/-- The finite-matrix restriction `restrictedMatrix P Ω` is Hermitian. -/
theorem restrictedMatrix_isHermitian {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Ω : Finset (LatticeSite σ)) : (restrictedMatrix P Ω).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, restrictedMatrix_apply, star_def]
  have hP := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp P.isSelfAdjoint)
    (siteBasis j.1) (siteBasis k.1)
  calc (starRingEnd ℂ) ⟪siteBasis k.1, P.op (siteBasis j.1)⟫_ℂ
      = ⟪P.op (siteBasis j.1), siteBasis k.1⟫_ℂ := inner_conj_symm _ _
    _ = ⟪siteBasis j.1, P.op (siteBasis k.1)⟫_ℂ := hP

/-- Embed a finite matrix `M : Matrix Ω Ω ℂ` into `SingleParticleHilbert σ →L[ℂ]
SingleParticleHilbert σ` supported on `Ω` and vanishing on `Ωᶜ`. -/
def embedFinsetMatrix {σ : Type*} (Ω : Finset (LatticeSite σ)) (M : Matrix Ω Ω ℂ) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  ∑ j : Ω, ∑ k : Ω, M j k • InnerProductSpace.rankOne ℂ (siteBasis j.1) (siteBasis k.1)

theorem embedFinsetMatrix_def {σ : Type*} (Ω : Finset (LatticeSite σ)) (M : Matrix Ω Ω ℂ) :
    embedFinsetMatrix Ω M =
      ∑ j : Ω, ∑ k : Ω, M j k • InnerProductSpace.rankOne ℂ (siteBasis j.1) (siteBasis k.1) := by
  rw [embedFinsetMatrix]

theorem inner_embedFinsetMatrix {σ : Type*} [DecidableEq σ] (Ω : Finset (LatticeSite σ))
    (M : Matrix Ω Ω ℂ) (i j : LatticeSite σ) :
    ⟪siteBasis i, embedFinsetMatrix Ω M (siteBasis j)⟫_ℂ =
      if hi : i ∈ Ω then (if hj : j ∈ Ω then M ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0 := by
  rw [embedFinsetMatrix_def, FunLike.coe_sum, Finset.sum_apply, inner_sum]
  have hrow (r : Ω) :
      ⟪siteBasis i, (∑ k : Ω, M r k •
        InnerProductSpace.rankOne ℂ (siteBasis r.1) (siteBasis k.1)) (siteBasis j)⟫_ℂ =
        if i = r.1 then (if hj : j ∈ Ω then M r ⟨j, hj⟩ else 0) else 0 := by
    rw [FunLike.coe_sum, Finset.sum_apply, inner_sum]
    have hcol (k : Ω) :
        ⟪siteBasis i, (M r k • InnerProductSpace.rankOne ℂ (siteBasis r.1) (siteBasis k.1))
          (siteBasis j)⟫_ℂ =
          if k.1 = j then (if i = r.1 then M r k else 0) else 0 := by
      rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right, InnerProductSpace.rankOne_apply,
        inner_smul_right, inner_siteBasis, inner_siteBasis]
      by_cases hkj : k.1 = j <;> by_cases hir : i = r.1 <;> simp [hkj, hir]
    simp_rw [hcol]
    by_cases hir : i = r.1
    · simp only [hir, ↓reduceIte]
      by_cases hj : j ∈ Ω
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro k _ hkj
          have hne : k.1 ≠ j := fun h ↦ hkj (Subtype.ext h)
          simp [hne]
        · intro hnj; exact absurd (Finset.mem_univ _) hnj
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : k.1 ≠ j := fun h ↦ hj (h ▸ k.2)
        simp [hne]
    · simp only [hir, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp
  simp_rw [hrow]
  by_cases hi : i ∈ Ω
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j ∈ Ω
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro r _ hri
        have hne : i ≠ r.1 := fun h ↦ hri (Subtype.ext h.symm)
        simp [hne]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · simp only [hj, ↓reduceDIte]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : i ≠ r.1 := fun h ↦ hi (h ▸ r.2)
    simp [hne]

theorem embedFinsetMatrix_add {σ : Type*} (Ω : Finset (LatticeSite σ))
    (M₁ M₂ : Matrix Ω Ω ℂ) :
    embedFinsetMatrix Ω (M₁ + M₂) = embedFinsetMatrix Ω M₁ + embedFinsetMatrix Ω M₂ := by
  rw [embedFinsetMatrix_def, embedFinsetMatrix_def, embedFinsetMatrix_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.add_apply, add_smul]

theorem embedFinsetMatrix_smul {σ : Type*} (Ω : Finset (LatticeSite σ))
    (c : ℂ) (M : Matrix Ω Ω ℂ) :
    embedFinsetMatrix Ω (c • M) = c • embedFinsetMatrix Ω M := by
  rw [embedFinsetMatrix_def, embedFinsetMatrix_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_smul]

theorem embedFinsetMatrix_neg {σ : Type*} (Ω : Finset (LatticeSite σ))
    (M : Matrix Ω Ω ℂ) :
    embedFinsetMatrix Ω (-M) = -embedFinsetMatrix Ω M := by
  simpa using embedFinsetMatrix_smul Ω (-1 : ℂ) M

theorem embedFinsetMatrix_sub {σ : Type*} (Ω : Finset (LatticeSite σ))
    (M₁ M₂ : Matrix Ω Ω ℂ) :
    embedFinsetMatrix Ω (M₁ - M₂) = embedFinsetMatrix Ω M₁ - embedFinsetMatrix Ω M₂ := by
  rw [sub_eq_add_neg, embedFinsetMatrix_add, embedFinsetMatrix_neg, sub_eq_add_neg]

theorem embedFinsetMatrix_mul {σ : Type*} (Ω : Finset (LatticeSite σ))
    (M₁ M₂ : Matrix Ω Ω ℂ) :
    embedFinsetMatrix Ω (M₁ * M₂) = embedFinsetMatrix Ω M₁ * embedFinsetMatrix Ω M₂ := by
  classical
  refine ext_clm_siteBasis fun i j ↦ ?_
  rw [inner_embedFinsetMatrix]
  have hexp : embedFinsetMatrix Ω M₂ (siteBasis j) =
      if hj : j ∈ Ω then ∑ k : Ω, M₂ k ⟨j, hj⟩ • siteBasis k.1 else 0 := by
    refine ext_siteBasis_inner fun l ↦ ?_
    rw [inner_embedFinsetMatrix]
    by_cases hj : j ∈ Ω
    · simp only [hj, ↓reduceDIte]
      by_cases hl : l ∈ Ω
      · simp only [hl, ↓reduceDIte]
        rw [inner_sum, Finset.sum_eq_single ⟨l, hl⟩]
        · rw [inner_smul_right, inner_siteBasis, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
        · intro k _ hkl
          have hne : l ≠ k.1 := fun h ↦ hkl (Subtype.ext h.symm)
          rw [inner_smul_right, inner_siteBasis, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            mul_zero]
        · intro hnl; exact absurd (Finset.mem_univ _) hnl
      · simp only [hl, ↓reduceDIte]
        rw [inner_sum, eq_comm]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : l ≠ k.1 := fun h ↦ hl (h ▸ k.2)
        rw [inner_smul_right, inner_siteBasis, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · simp [hj]
  change _ = ⟪siteBasis i, embedFinsetMatrix Ω M₁ (embedFinsetMatrix Ω M₂ (siteBasis j))⟫_ℂ
  rw [hexp]
  by_cases hj : j ∈ Ω
  · simp only [hj, ↓reduceDIte]
    by_cases hi : i ∈ Ω
    · simp only [hi, ↓reduceDIte]
      rw [map_sum, inner_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, inner_smul_right, inner_embedFinsetMatrix]
      simp [hi, mul_comm]
    · simp only [hi, ↓reduceDIte]
      rw [map_sum, inner_sum, eq_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, inner_smul_right, inner_embedFinsetMatrix]
      simp [hi]
  · simp [hj]

theorem embedFinsetMatrix_one_finset {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : Finset (ℤ × ℤ)) :
    embedFinsetMatrix (F ×ˢ Finset.univ) (1 : Matrix (↥(F ×ˢ (Finset.univ : Finset σ)))
      (↥(F ×ˢ (Finset.univ : Finset σ))) ℂ) = spatialProj (F : Set (ℤ × ℤ)) := by
  refine ext_clm_siteBasis fun i j ↦ ?_
  rw [inner_embedFinsetMatrix, spatialProj_siteBasis]
  by_cases hj : j.1 ∈ (F : Set (ℤ × ℤ))
  · have hj' : j ∈ F ×ˢ (Finset.univ : Finset σ) :=
      Finset.mem_product.mpr ⟨Finset.mem_coe.mp hj, Finset.mem_univ _⟩
    have hite : @ite _ (j.1 ∈ (F : Set (ℤ × ℤ))) (Classical.propDecidable _)
        (siteBasis j) 0 = siteBasis j :=
      @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hj h
    rw [hite, inner_siteBasis]
    by_cases hi' : i ∈ F ×ˢ (Finset.univ : Finset σ)
    · simp only [hi', hj', ↓reduceDIte, Matrix.one_apply, Subtype.mk.injEq]
    · have hij : i ≠ j := fun h ↦ hi' (h ▸ hj')
      simp [hi', hij]
  · have hj' : j ∉ F ×ˢ (Finset.univ : Finset σ) := fun h ↦
      hj (Finset.mem_coe.mpr (Finset.mem_product.mp h).1)
    have hite : @ite _ (j.1 ∈ (F : Set (ℤ × ℤ))) (Classical.propDecidable _)
        (siteBasis j) 0 = 0 :=
      @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hj
    rw [hite, inner_zero_right]
    simp [hj']

theorem embedFinsetMatrix_pow_finset {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : Finset (ℤ × ℤ))
    (M : Matrix (↥(F ×ˢ (Finset.univ : Finset σ))) (↥(F ×ˢ (Finset.univ : Finset σ))) ℂ)
    (n : ℕ) (h : n ≠ 0) :
    embedFinsetMatrix (F ×ˢ Finset.univ) (M ^ n) =
      (embedFinsetMatrix (F ×ˢ Finset.univ) M) ^ n := by
  induction n with
  | zero => exact absurd rfl h
  | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [pow_succ, embedFinsetMatrix_mul, ih hm, pow_succ]

theorem embedFinsetMatrix_restrictedMatrix {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (F : Finset (ℤ × ℤ)) :
    embedFinsetMatrix (F ×ˢ Finset.univ) (restrictedMatrix P (F ×ˢ Finset.univ)) =
      restrictedProj P (F : Set (ℤ × ℤ)) := by
  classical
  refine ext_clm_siteBasis fun i j ↦ ?_
  rw [inner_embedFinsetMatrix, restrictedProj_def]
  have hsym : ⟪siteBasis i, spatialProj (F : Set (ℤ × ℤ))
      (P.op (spatialProj (F : Set (ℤ × ℤ)) (siteBasis j)))⟫_ℂ =
      ⟪spatialProj (F : Set (ℤ × ℤ)) (siteBasis i),
        P.op (spatialProj (F : Set (ℤ × ℤ)) (siteBasis j))⟫_ℂ :=
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (spatialProj_isSelfAdjoint (σ := σ) (F : Set (ℤ × ℤ)))) (siteBasis i) _).symm
  change _ = ⟪siteBasis i, spatialProj (F : Set (ℤ × ℤ))
    (P.op (spatialProj (F : Set (ℤ × ℤ)) (siteBasis j)))⟫_ℂ
  rw [hsym, spatialProj_siteBasis, spatialProj_siteBasis]
  by_cases hi : i.1 ∈ (F : Set (ℤ × ℤ))
  · have hi' : i ∈ F ×ˢ (Finset.univ : Finset σ) :=
      Finset.mem_product.mpr ⟨Finset.mem_coe.mp hi, Finset.mem_univ _⟩
    have hite_i : @ite _ (i.1 ∈ (F : Set (ℤ × ℤ))) (Classical.propDecidable _)
        (siteBasis i) 0 = siteBasis i :=
      @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hi h
    rw [hite_i]
    by_cases hj : j.1 ∈ (F : Set (ℤ × ℤ))
    · have hj' : j ∈ F ×ˢ (Finset.univ : Finset σ) :=
        Finset.mem_product.mpr ⟨Finset.mem_coe.mp hj, Finset.mem_univ _⟩
      have hite_j : @ite _ (j.1 ∈ (F : Set (ℤ × ℤ))) (Classical.propDecidable _)
          (siteBasis j) 0 = siteBasis j :=
        @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hj h
      rw [hite_j]
      simp [hi', hj']
    · have hj' : j ∉ F ×ˢ (Finset.univ : Finset σ) := fun h ↦
        hj (Finset.mem_coe.mpr (Finset.mem_product.mp h).1)
      have hite_j : @ite _ (j.1 ∈ (F : Set (ℤ × ℤ))) (Classical.propDecidable _)
          (siteBasis j) 0 = 0 :=
        @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hj
      rw [hite_j]
      simp [hi', hj']
  · have hi' : i ∉ F ×ˢ (Finset.univ : Finset σ) := fun h ↦
      hi (Finset.mem_coe.mpr (Finset.mem_product.mp h).1)
    have hite_i : @ite _ (i.1 ∈ (F : Set (ℤ × ℤ))) (Classical.propDecidable _)
        (siteBasis i) 0 = 0 :=
      @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hi
    rw [hite_i]
    simp [hi']

/-- Matrix logarithm $\ln P_\Omega$ on a finite lattice region $\Omega$, defined via the Hermitian
continuous functional calculus `cfc Real.log` on `restrictedMatrix P Ω` and embedded as
an operator supported on $\Omega$ and zero on $\Omega^c$. -/
def logRestrictedProj {σ : Type*} [Fintype σ] [DecidableEq σ] (P : GappedProjector σ)
    (Ω : Finset (LatticeSite σ)) : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  embedFinsetMatrix Ω (cfc Real.log (restrictedMatrix P Ω))

theorem logRestrictedProj_def {σ : Type*} [Fintype σ] [DecidableEq σ] (P : GappedProjector σ)
    (Ω : Finset (LatticeSite σ)) :
    logRestrictedProj P Ω = embedFinsetMatrix Ω (cfc Real.log (restrictedMatrix P Ω)) := by
  rw [logRestrictedProj]

theorem logRestrictedProj_apply_of_notMem {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (Ω : Finset (LatticeSite σ)) {j : LatticeSite σ} (hj : j ∉ Ω) :
    logRestrictedProj P Ω (siteBasis j) = 0 := by
  refine ext_siteBasis_inner fun i ↦ ?_
  rw [logRestrictedProj_def, inner_embedFinsetMatrix, inner_zero_right]
  simp [hj]

theorem inner_logRestrictedProj_eq_zero_of_notMem {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (Ω : Finset (LatticeSite σ)) {l : LatticeSite σ} (hl : l ∉ Ω)
    (ψ : SingleParticleHilbert σ) :
    ⟪siteBasis l, logRestrictedProj P Ω ψ⟫_ℂ = 0 := by
  have hrepr := (siteHilbertBasis σ).hasSum_repr ψ
  have h1 := (logRestrictedProj P Ω).hasSum hrepr
  have h2 := ((innerSL ℂ (siteBasis l)).hasSum h1)
  have hzero : ∀ j : LatticeSite σ,
      ((innerSL ℂ (siteBasis l)) (logRestrictedProj P Ω
        (((siteHilbertBasis σ).repr ψ j) • (siteHilbertBasis σ) j))) = 0 := by
    intro j
    change ⟪siteBasis l, logRestrictedProj P Ω
      (((siteHilbertBasis σ).repr ψ j) • (siteHilbertBasis σ) j)⟫_ℂ = 0
    rw [siteHilbertBasis_apply, map_smul, inner_smul_right, logRestrictedProj_def,
      inner_embedFinsetMatrix]
    simp [hl]
  exact h2.unique (by simp_rw [hzero]; exact hasSum_zero)

end RestrictedProj

end Papers.arxiv_2211_04510
