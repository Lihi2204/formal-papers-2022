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

public import Papers.arxiv_2211_04510.TraceClassDecay

/-!
# Symmetry and Topological Invariance of Kitaev's Real-Space Chern Number

Establishes the fundamental symmetry and topological invariance properties of Kitaev's real-space
Chern number $\nu(P)$ (Section 2.1, Eq. 2.3) and evaluates the base cases $m = n = 1$ of the
generalized invariants $\alpha_3(1, 1) = \alpha_2(1, 1) = \rho(1, 1) = \nu(P)$ (Section 2.2 &
Appendix A, Eq. A.3).

## Main declarations

- `SectorPartition.rotate`, `SectorPartition.reflect`: cyclic permutation and reflection of a
  three-sector partition.
- `realSpaceChern_re`: reality $(\nu(P)).\mathrm{im} = 0$ of Kitaev's real-space Chern number.
- `realSpaceChern_cyclic`, `realSpaceChern_reflect`: cyclic invariance and reflection
  antisymmetry of $\nu(P)$.
- `realSpaceChern_sector_reassignment`, `realSpaceChern_finite_reassignment`: invariance of
  $\nu(P)$ under reassigning trace-class or finite boundary subsets between sectors.
- `alphaThree_one_one`, `alphaTwo_one_one`, `rhoQuadrant_one_one`: base-case reductions
  $\alpha_3(1, 1) = \alpha_2(1, 1) = \rho(1, 1) = \nu(P)$.

## Source correspondence

`main.tex`, Sections 2.1–2.2 & Appendix A:
- Section 2.1 (, Eq. 2.3): `realSpaceChern_re`,
  `realSpaceChern_cyclic`, `realSpaceChern_reflect`, `realSpaceChern_sector_reassignment`,
  `realSpaceChern_finite_reassignment`.
- Section 2.2 & Appendix A
  (, Eq. A.3): `alphaThree_one_one`,
  `alphaTwo_one_one`, `rhoQuadrant_one_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Kitaev's real-space Chern number properties (Section 2.1, Eq. 2.3) -/

section RealSpaceChern

/-- Cyclic permutation $(B, C, A)$ of a `SectorPartition`. -/
def SectorPartition.rotate (S : SectorPartition) : SectorPartition where
  A := S.B
  B := S.C
  C := S.A
  disjoint_AB := S.disjoint_BC
  disjoint_BC := S.disjoint_CA
  disjoint_CA := S.disjoint_AB
  union_eq_univ := by
    ext p
    have hu : p ∈ S.A ∪ S.B ∪ S.C := by rw [S.union_eq_univ]; trivial
    simp only [Set.mem_union, Set.mem_univ, iff_true] at hu ⊢
    tauto
  sepConst := S.sepConst
  sepConst_pos := S.sepConst_pos
  triple_sep := fun a ha b hb d hd ↦ by
    have h := S.triple_sep d hd a ha b hb
    linarith

@[simp]
theorem SectorPartition.rotate_A (S : SectorPartition) : S.rotate.A = S.B := by
  rw [SectorPartition.rotate]

@[simp]
theorem SectorPartition.rotate_B (S : SectorPartition) : S.rotate.B = S.C := by
  rw [SectorPartition.rotate]

@[simp]
theorem SectorPartition.rotate_C (S : SectorPartition) : S.rotate.C = S.A := by
  rw [SectorPartition.rotate]

/-- Reflection $(C, B, A)$ of a `SectorPartition`. -/
def SectorPartition.reflect (S : SectorPartition) : SectorPartition where
  A := S.C
  B := S.B
  C := S.A
  disjoint_AB := S.disjoint_BC.symm
  disjoint_BC := S.disjoint_AB.symm
  disjoint_CA := S.disjoint_CA.symm
  union_eq_univ := by
    ext p
    have hu : p ∈ S.A ∪ S.B ∪ S.C := by rw [S.union_eq_univ]; trivial
    simp only [Set.mem_union, Set.mem_univ, iff_true] at hu ⊢
    tauto
  sepConst := S.sepConst
  sepConst_pos := S.sepConst_pos
  triple_sep := fun a ha b hb d hd ↦ by
    have h := S.triple_sep d hd b hb a ha
    linarith [latDist_comm a b, latDist_comm b d, latDist_comm d a]

@[simp]
theorem SectorPartition.reflect_A (S : SectorPartition) : S.reflect.A = S.C := by
  rw [SectorPartition.reflect]

@[simp]
theorem SectorPartition.reflect_B (S : SectorPartition) : S.reflect.B = S.B := by
  rw [SectorPartition.reflect]

@[simp]
theorem SectorPartition.reflect_C (S : SectorPartition) : S.reflect.C = S.A := by
  rw [SectorPartition.reflect]

/-- Kitaev's real-space Chern number is real, i.e., its imaginary part vanishes:
$(\nu(P)).\mathrm{im} = 0$ (Eq. 2.3). -/
theorem realSpaceChern_re {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition := standardKitaevPartition) :
    (realSpaceChern P S).im = 0 := by
  let T₁ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    P.op * spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C
  let M : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    spatialProj S.C * P.op * spatialProj S.B * P.op * spatialProj S.A
  let T₂ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := P.op * M
  have hT₁ : IsTraceClassOp T₁ := isTraceClassOp_triple_sector P S
  have hM : IsTraceClassOp M := by
    have h := isTraceClassOp_spatialProj_triple P S.reflect
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B,
      SectorPartition.reflect_C] using h
  have hT₂ : IsTraceClassOp T₂ := by
    simpa only [T₂, M, mul_assoc, SectorPartition.reflect_A, SectorPartition.reflect_B,
      SectorPartition.reflect_C] using isTraceClassOp_triple_sector P S.reflect
  have hadj : ContinuousLinearMap.adjoint T₁ = M * P.op := by
    dsimp only [T₁, M]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc,
      P.isSelfAdjoint.adjoint_eq, (spatialProj_isSelfAdjoint _).adjoint_eq]
  have htr : T₂.operatorTrace = star T₁.operatorTrace := by
    calc T₂.operatorTrace
        = (P.op * M).operatorTrace := rfl
      _ = (M * P.op).operatorTrace := operatorTrace_mul_comm hM P.op
      _ = (ContinuousLinearMap.adjoint T₁).operatorTrace := by rw [hadj]
      _ = star T₁.operatorTrace := ContinuousLinearMap.operatorTrace_adjoint T₁
  rw [realSpaceChern_def P S]
  change ((12 * Real.pi * Complex.I) * (T₁ - T₂).operatorTrace).im = 0
  rw [operatorTrace_sub hT₁ hT₂, htr]
  simp [Complex.mul_im, Complex.sub_re]

private lemma operatorTrace_triple_sector_eq_pow_one {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    (P.op * spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C).operatorTrace =
      ((P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) *
        (P.op * spatialProj S.C * P.op)).operatorTrace := by
  have htc : IsTraceClassOp
      (spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C) :=
    isTraceClassOp_spatialProj_triple P S
  have hlhs : P.op * spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C =
      P.op * (spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C) := by
    simp only [mul_assoc]
  have hrhs : (P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) *
      (P.op * spatialProj S.C * P.op) =
      (P.op * (spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C)) * P.op := by
    calc (P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) *
          (P.op * spatialProj S.C * P.op)
        = P.op * spatialProj S.A * (P.op * P.op) * spatialProj S.B * (P.op * P.op) *
            spatialProj S.C * P.op := by simp only [mul_assoc]
      _ = (P.op * (spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C)) *
            P.op := by rw [P.isIdempotent]; simp only [mul_assoc]
  rw [hrhs, ← operatorTrace_mul_comm (htc.mul_left P.op) P.op, ← mul_assoc, P.isIdempotent, ← hlhs]

/-- At $m = n = 1$, $\alpha_3(1, 1)$ reduces to Kitaev's real-space Chern number $\nu(P)$
(Section 2.2, line 368; Appendix A, line 695). -/
theorem alphaThree_one_one {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) :
    alphaThree P S 1 1 = realSpaceChern P S := by
  rw [alphaThree_def, pow_one, pow_one, realSpaceChern_def P S]
  have h1 := isTraceClassOp_triple_sector_pow P S le_rfl le_rfl
  have h2 := isTraceClassOp_triple_sector_pow P S.reflect le_rfl le_rfl
  have h1' := isTraceClassOp_triple_sector P S
  have h2' := isTraceClassOp_triple_sector P S.reflect
  simp only [pow_one, SectorPartition.reflect_A, SectorPartition.reflect_B,
    SectorPartition.reflect_C] at h1 h2
  simp only [SectorPartition.reflect_A, SectorPartition.reflect_B,
    SectorPartition.reflect_C] at h2'
  have h2eq := operatorTrace_triple_sector_eq_pow_one P S.reflect
  simp only [SectorPartition.reflect_A, SectorPartition.reflect_B,
    SectorPartition.reflect_C] at h2eq
  rw [operatorTrace_sub h1 h2, operatorTrace_sub h1' h2',
    ← operatorTrace_triple_sector_eq_pow_one P S, ← h2eq]

private lemma operatorTrace_spatialProj_mul_comm {σ : Type*}
    (U : Set (ℤ × ℤ)) (M : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (h1 : IsTraceClassOp (spatialProj U * M)) (h2 : IsTraceClassOp (M * spatialProj U)) :
    (spatialProj U * M).operatorTrace = (M * spatialProj U).operatorTrace := by
  rw [operatorTrace_eq_tsum_siteBasis h1, operatorTrace_eq_tsum_siteBasis h2]
  refine tsum_congr fun j ↦ ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [← inner_spatialProj_left U (siteBasis j) (M (siteBasis j)), spatialProj_siteBasis U j]
  split_ifs <;> simp

/-- Trace cyclicity for a projected spatial projector $P \Pi_U P$ when the truncated products
$\Pi_U P Y$ and $Y P \Pi_U$ are trace-class. -/
theorem operatorTrace_P_spatialProj_P_mul_comm {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (U : Set (ℤ × ℤ))
    (Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (h1 : IsTraceClassOp (spatialProj U * P.op * Y))
    (h2 : IsTraceClassOp (Y * P.op * spatialProj U)) :
    ((P.op * spatialProj U * P.op) * Y).operatorTrace =
      (Y * (P.op * spatialProj U * P.op)).operatorTrace := by
  have hlhs : (P.op * spatialProj U * P.op) * Y = P.op * (spatialProj U * P.op * Y) := by
    simp only [mul_assoc]
  have hrhs : Y * (P.op * spatialProj U * P.op) = (Y * P.op * spatialProj U) * P.op := by
    simp only [mul_assoc]
  have hmid1 : (spatialProj U * P.op * Y) * P.op = spatialProj U * (P.op * Y * P.op) := by
    simp only [mul_assoc]
  have hmid2 : P.op * (Y * P.op * spatialProj U) = (P.op * Y * P.op) * spatialProj U := by
    simp only [mul_assoc]
  rw [hlhs, operatorTrace_mul_comm h1 P.op, hmid1,
    operatorTrace_spatialProj_mul_comm U (P.op * Y * P.op)
      (by rw [← hmid1]; exact h1.mul_right P.op)
      (by rw [← hmid2]; exact h2.mul_left P.op),
    ← hmid2, operatorTrace_mul_comm h2 P.op, ← hrhs]

/-- Cyclic invariance of Kitaev's real-space Chern number under $(A, B, C) \mapsto (B, C, A)$. -/
theorem realSpaceChern_cyclic {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) :
    realSpaceChern P S.rotate = realSpaceChern P S := by
  have hcyc : ∀ T : SectorPartition,
      (P.op * spatialProj T.B * P.op * spatialProj T.C * P.op * spatialProj T.A).operatorTrace =
      (P.op * spatialProj T.A * P.op * spatialProj T.B * P.op * spatialProj T.C).operatorTrace := by
    intro T
    have hlhs : P.op * spatialProj T.B * P.op * spatialProj T.C * P.op * spatialProj T.A =
        P.op * (spatialProj T.B * P.op * spatialProj T.C * P.op * spatialProj T.A) := by
      simp only [mul_assoc]
    have hrhs : P.op * spatialProj T.A * P.op * spatialProj T.B * P.op * spatialProj T.C =
        P.op * (spatialProj T.A * P.op * spatialProj T.B * P.op * spatialProj T.C) := by
      simp only [mul_assoc]
    have htc1 : IsTraceClassOp
        (spatialProj T.B * P.op * spatialProj T.C * P.op * spatialProj T.A) := by
      have h := isTraceClassOp_spatialProj_triple P T.rotate
      simpa only [SectorPartition.rotate_A, SectorPartition.rotate_B,
        SectorPartition.rotate_C] using h
    have htc2 : IsTraceClassOp
        (spatialProj T.A * P.op * spatialProj T.B * P.op * spatialProj T.C) :=
      isTraceClassOp_spatialProj_triple P T
    have hmid1 : P.op * (spatialProj T.B * P.op * spatialProj T.C * P.op * spatialProj T.A) =
        (P.op * spatialProj T.B * P.op * spatialProj T.C * P.op) * spatialProj T.A := by
      simp only [mul_assoc]
    have hmid2 : (spatialProj T.A * P.op * spatialProj T.B * P.op * spatialProj T.C) * P.op =
        spatialProj T.A * (P.op * spatialProj T.B * P.op * spatialProj T.C * P.op) := by
      simp only [mul_assoc]
    rw [hrhs, operatorTrace_mul_comm htc2 P.op, hmid2,
      operatorTrace_spatialProj_mul_comm T.A
        (P.op * spatialProj T.B * P.op * spatialProj T.C * P.op)
        (by rw [← hmid2]; exact htc2.mul_right P.op)
        (by rw [← hmid1, ← hlhs]; exact htc1.mul_left P.op),
      ← hmid1, ← hlhs]
  rw [realSpaceChern_def P S.rotate, realSpaceChern_def P S]
  have h1 := isTraceClassOp_triple_sector P S.rotate
  have h2 := isTraceClassOp_triple_sector P S.rotate.reflect
  have h3 := isTraceClassOp_triple_sector P S
  have h4 := isTraceClassOp_triple_sector P S.reflect
  simp only [SectorPartition.reflect_A, SectorPartition.reflect_B,
    SectorPartition.reflect_C] at h2 h4
  rw [operatorTrace_sub h1 h2, operatorTrace_sub h3 h4]
  simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C]
  have hfwd := hcyc S
  have hbwd := hcyc S.reflect.rotate
  have hbwd2 := hcyc S.reflect
  simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C,
    SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
    at hbwd hbwd2
  rw [hfwd, hbwd, hbwd2]

/-- Reflection antisymmetry of $\nu(P)$ under $(A, B, C) \mapsto (C, B, A)$. -/
theorem realSpaceChern_reflect {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) :
    realSpaceChern P S.reflect = -realSpaceChern P S := by
  rw [realSpaceChern_def P S.reflect, realSpaceChern_def P S]
  have h1 := isTraceClassOp_triple_sector P S.reflect
  have h2 := isTraceClassOp_triple_sector P S
  simp only [SectorPartition.reflect_A, SectorPartition.reflect_B,
    SectorPartition.reflect_C] at h1 ⊢
  rw [operatorTrace_sub h1 h2, operatorTrace_sub h2 h1]
  ring

/-- Topological invariance of Kitaev's real-space Chern number under reassigning a subset
$D \subseteq B$ from sector $B$ to sector $A$ whenever $\Pi_D P \Pi_C$ is trace-class (in
particular for any finite set of lattice sites $D$, Section 2.1, line 317). -/
theorem realSpaceChern_sector_reassignment {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S S' : SectorPartition) {D : Set (ℤ × ℤ)} (hDB : D ⊆ S.B)
    (hA' : S'.A = S.A ∪ D) (hB' : S'.B = S.B \ D) (hC' : S'.C = S.C)
    (hDC : IsTraceClassOp (spatialProj D * P.op * spatialProj S.C)) :
    realSpaceChern P S' = realSpaceChern P S := by
  rw [← realSpaceChern_cyclic P S', ← realSpaceChern_cyclic P S]
  have hCD : IsTraceClassOp (spatialProj S.C * P.op * spatialProj D) := by
    have hadj : ContinuousLinearMap.adjoint (spatialProj D * P.op * spatialProj S.C) =
        spatialProj S.C * P.op * spatialProj D := by
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.comp_assoc,
        P.isSelfAdjoint.adjoint_eq, (spatialProj_isSelfAdjoint _).adjoint_eq]
    rw [← hadj]
    exact hDC.adjoint
  have hdisj_AD : Disjoint S.A D := Disjoint.mono_right hDB S.disjoint_AB
  have hprojA' : (spatialProj S'.A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj S.A + spatialProj D := by
    rw [hA', spatialProj_union_of_disjoint hdisj_AD]
  have hprojB : (spatialProj S.B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj S'.B + spatialProj D := by
    have hunion : S'.B ∪ D = S.B := by rw [hB', Set.sdiff_union_of_subset hDB]
    have hdisj : Disjoint S'.B D := by rw [hB']; exact Set.disjoint_sdiff_left
    rw [← hunion, spatialProj_union_of_disjoint hdisj]
  have hprojB' : (spatialProj S'.B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj S.B - spatialProj D := eq_sub_of_add_eq hprojB.symm
  have hAB : (spatialProj S.A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) +
      spatialProj S.B = 1 - spatialProj S.C :=
    eq_sub_of_add_eq (spatialProj_add_compl_of_tripartition S)
  let A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.A
  let B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.B
  let C : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj S.C
  let E : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := spatialProj D
  have hS_tc : IsTraceClassOp (P.op * B * P.op * C * P.op * A - P.op * A * P.op * C * P.op * B) :=
    (isTraceClassOp_triple_sector P S.rotate).sub (isTraceClassOp_triple_sector P S.rotate.reflect)
  have hS'_tc : IsTraceClassOp
      (P.op * spatialProj S'.B * P.op * spatialProj S'.C * P.op * spatialProj S'.A -
        P.op * spatialProj S'.A * P.op * spatialProj S'.C * P.op * spatialProj S'.B) :=
    (isTraceClassOp_triple_sector P S'.rotate).sub
      (isTraceClassOp_triple_sector P S'.rotate.reflect)
  have h1_tc : IsTraceClassOp (P.op * C * P.op * E) := by
    have heq : P.op * C * P.op * E = P.op * (C * P.op * E) := by simp only [mul_assoc]
    rw [heq]; exact hCD.mul_left P.op
  have h2_tc : IsTraceClassOp (P.op * E * P.op * C * P.op) := (hDC.mul_left P.op).mul_right P.op
  have h3_tc : IsTraceClassOp (P.op * C * P.op * C * P.op * E) := by
    have heq : P.op * C * P.op * C * P.op * E = (P.op * C * P.op) * (C * P.op * E) := by
      simp only [mul_assoc]
    rw [heq]; exact hCD.mul_left _
  have h4_tc : IsTraceClassOp (P.op * E * P.op * C * P.op * C) := by
    have heq : P.op * E * P.op * C * P.op * C = P.op * (E * P.op * C) * (P.op * C) := by
      simp only [mul_assoc]
    rw [heq]; exact (hDC.mul_left P.op).mul_right _
  have htr1 :
      (P.op * C * P.op * E).operatorTrace = (P.op * E * P.op * C * P.op).operatorTrace := by
    have e1 : P.op * C * P.op * E = P.op * (C * P.op * E) := by simp only [mul_assoc]
    have e2 : (C * P.op * E) * P.op = C * (P.op * E * P.op) := by simp only [mul_assoc]
    have e3 : (P.op * E * P.op) * C = P.op * E * P.op * C := by simp only [mul_assoc]
    have hP_right :
        (P.op * E * P.op * C).operatorTrace = (P.op * E * P.op * C * P.op).operatorTrace := by
      calc (P.op * E * P.op * C).operatorTrace
          = ((P.op * P.op) * (E * P.op * C)).operatorTrace := by
            rw [P.isIdempotent]; simp only [mul_assoc]
        _ = (P.op * (P.op * (E * P.op * C))).operatorTrace := by simp only [mul_assoc]
        _ = ((P.op * (E * P.op * C)) * P.op).operatorTrace :=
            operatorTrace_mul_comm (hDC.mul_left P.op) P.op
        _ = (P.op * E * P.op * C * P.op).operatorTrace := by simp only [mul_assoc]
    rw [e1, operatorTrace_mul_comm hCD P.op, e2,
      operatorTrace_spatialProj_mul_comm S.C (P.op * E * P.op)
        (by rw [← e2]; exact hCD.mul_right P.op)
        (by rw [e3]; exact (by simp only [mul_assoc]; exact hDC.mul_left P.op)),
      e3, hP_right]
  have htr2 :
      (P.op * C * P.op * C * P.op * E).operatorTrace =
        (P.op * E * P.op * C * P.op * C).operatorTrace := by
    have e1 : P.op * C * P.op * C * P.op * E = (P.op * C * P.op) * (C * P.op * E) := by
      simp only [mul_assoc]
    have e2 : (C * P.op * E) * (P.op * C * P.op) = C * (P.op * E * P.op * C * P.op) := by
      calc (C * P.op * E) * (P.op * C * P.op)
          = C * P.op * E * (P.op * P.op) * C * P.op := by rw [P.isIdempotent]; simp only [mul_assoc]
        _ = C * (P.op * E * P.op * C * P.op) := by rw [P.isIdempotent]; simp only [mul_assoc]
    have e5 : (P.op * E * P.op * C * P.op) * C = (P.op * E * P.op * C) * P.op * C := by
      simp only [mul_assoc]
    rw [e1, operatorTrace_mul_comm hCD (P.op * C * P.op), e2,
      operatorTrace_spatialProj_mul_comm S.C (P.op * E * P.op * C * P.op)
        (by rw [← e2]; exact hCD.mul_right _)
        (by rw [e5]; exact h4_tc),
      e5]
  have halg :
      (P.op * spatialProj S'.B * P.op * spatialProj S'.C * P.op * spatialProj S'.A -
        P.op * spatialProj S'.A * P.op * spatialProj S'.C * P.op * spatialProj S'.B) -
      (P.op * B * P.op * C * P.op * A - P.op * A * P.op * C * P.op * B) =
      (P.op * C * P.op * E - P.op * E * P.op * C * P.op) -
      (P.op * C * P.op * C * P.op * E - P.op * E * P.op * C * P.op * C) := by
    have hAB' : B + A = 1 - C := by dsimp only [A, B, C]; rw [add_comm, hAB]
    calc (P.op * spatialProj S'.B * P.op * spatialProj S'.C * P.op * spatialProj S'.A -
            P.op * spatialProj S'.A * P.op * spatialProj S'.C * P.op * spatialProj S'.B) -
          (P.op * B * P.op * C * P.op * A - P.op * A * P.op * C * P.op * B)
        = P.op * (B + A) * P.op * C * P.op * E - P.op * E * P.op * C * P.op * (B + A) := by
          rw [hprojA', hprojB', hC']
          dsimp only [A, B, C, E]
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
          abel
      _ = P.op * (1 - C) * P.op * C * P.op * E - P.op * E * P.op * C * P.op * (1 - C) := by
          rw [hAB']
      _ = (P.op * C * P.op * E - P.op * E * P.op * C * P.op) -
          (P.op * C * P.op * C * P.op * E - P.op * E * P.op * C * P.op * C) := by
          have hp1 : P.op * 1 * P.op * C * P.op * E = P.op * C * P.op * E := by
            rw [mul_one, P.isIdempotent]
          have hp2 : P.op * E * P.op * C * P.op * 1 = P.op * E * P.op * C * P.op := by
            rw [mul_one]
          simp only [mul_sub, sub_mul, mul_assoc] at hp1 hp2 ⊢
          rw [hp1, hp2]
          abel
  rw [realSpaceChern_def P S'.rotate, realSpaceChern_def P S.rotate]
  simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C]
  have hsub_tr := operatorTrace_sub hS'_tc hS_tc
  dsimp only [A, B, C] at hsub_tr halg
  rw [halg, operatorTrace_sub (h1_tc.sub h2_tc) (h3_tc.sub h4_tc),
    operatorTrace_sub h1_tc h2_tc, operatorTrace_sub h3_tc h4_tc, htr1, htr2,
    sub_self, sub_self, sub_zero] at hsub_tr
  rw [sub_eq_zero.mp hsub_tr.symm]

/-- Special case of site reassignment for any finite set of lattice sites $D \subseteq B$. -/
theorem realSpaceChern_finite_reassignment {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S S' : SectorPartition) {D : Set (ℤ × ℤ)} (hD : D.Finite) (hDB : D ⊆ S.B)
    (hA' : S'.A = S.A ∪ D) (hB' : S'.B = S.B \ D) (hC' : S'.C = S.C) :
    realSpaceChern P S' = realSpaceChern P S :=
  realSpaceChern_sector_reassignment P S S' hDB hA' hB' hC'
    (((isTraceClassOp_spatialProj_of_finite hD).mul_right P.op).mul_right (spatialProj S.C))

end RealSpaceChern

/-! ### Base cases at $m = n = 1$ (Section 2.2 & Appendix A, Eq. A.3) -/

section BaseCases

private lemma trace_comm_sep_spatialProj_eq_zero {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {U V : Set (ℤ × ℤ)}
    (hUV : IsTraceClassOp (spatialProj U * P.op * spatialProj V))
    (hVU : IsTraceClassOp (spatialProj V * P.op * spatialProj U)) :
    ((P.op * spatialProj U * P.op) * (P.op * spatialProj V * P.op) -
      (P.op * spatialProj V * P.op) * (P.op * spatialProj U * P.op)).operatorTrace = 0 := by
  have e1 : (P.op * spatialProj U * P.op) * (P.op * spatialProj V * P.op) =
      P.op * (spatialProj U * P.op * spatialProj V) * P.op := by
    calc (P.op * spatialProj U * P.op) * (P.op * spatialProj V * P.op)
        = P.op * spatialProj U * (P.op * P.op) * spatialProj V * P.op := by simp only [mul_assoc]
      _ = P.op * (spatialProj U * P.op * spatialProj V) * P.op := by
          rw [P.isIdempotent]; simp only [mul_assoc]
  have e2 : (P.op * spatialProj V * P.op) * (P.op * spatialProj U * P.op) =
      P.op * (spatialProj V * P.op * spatialProj U) * P.op := by
    calc (P.op * spatialProj V * P.op) * (P.op * spatialProj U * P.op)
        = P.op * spatialProj V * (P.op * P.op) * spatialProj U * P.op := by simp only [mul_assoc]
      _ = P.op * (spatialProj V * P.op * spatialProj U) * P.op := by
          rw [P.isIdempotent]; simp only [mul_assoc]
  rw [e1, e2, operatorTrace_sub ((hUV.mul_left P.op).mul_right P.op)
    ((hVU.mul_left P.op).mul_right P.op)]
  have heq :
      (P.op * (spatialProj U * P.op * spatialProj V) * P.op).operatorTrace =
        (P.op * (spatialProj V * P.op * spatialProj U) * P.op).operatorTrace := by
    calc (P.op * (spatialProj U * P.op * spatialProj V) * P.op).operatorTrace
        = (P.op * (P.op * (spatialProj U * P.op * spatialProj V))).operatorTrace :=
          (operatorTrace_mul_comm (hUV.mul_left P.op) P.op).symm
      _ = ((P.op * P.op) * (spatialProj U * P.op * spatialProj V)).operatorTrace := by
          rw [← mul_assoc]
      _ = (P.op * (spatialProj U * P.op * spatialProj V)).operatorTrace := by
          rw [P.isIdempotent]
      _ = ((spatialProj U * P.op * spatialProj V) * P.op).operatorTrace :=
          operatorTrace_mul_comm hUV P.op
      _ = (spatialProj U * (P.op * spatialProj V * P.op)).operatorTrace := by
          simp only [mul_assoc]
      _ = ((P.op * spatialProj V * P.op) * spatialProj U).operatorTrace :=
          operatorTrace_spatialProj_mul_comm U (P.op * spatialProj V * P.op)
            (by
              have : spatialProj U * (P.op * spatialProj V * P.op) =
                  (spatialProj U * P.op * spatialProj V) * P.op := by simp only [mul_assoc]
              rw [this]; exact hUV.mul_right P.op)
            (by
              have : (P.op * spatialProj V * P.op) * spatialProj U =
                  P.op * (spatialProj V * P.op * spatialProj U) := by simp only [mul_assoc]
              rw [this]; exact hVU.mul_left P.op)
      _ = (P.op * (spatialProj V * P.op * spatialProj U)).operatorTrace := by
          simp only [mul_assoc]
      _ = ((P.op * P.op) * (spatialProj V * P.op * spatialProj U)).operatorTrace := by
          rw [P.isIdempotent]
      _ = (P.op * (P.op * (spatialProj V * P.op * spatialProj U))).operatorTrace := by
          rw [mul_assoc]
      _ = (P.op * (spatialProj V * P.op * spatialProj U) * P.op).operatorTrace :=
          operatorTrace_mul_comm (hVU.mul_left P.op) P.op
  rw [heq, sub_self]

/-- At $m = n = 1$, $\alpha_2(1, 1)$ equals $\nu(P)$ (Appendix A, line 695). -/
theorem alphaTwo_one_one {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) :
    alphaTwo P S 1 1 = realSpaceChern P S := by
  let X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := P.op * spatialProj S.A * P.op
  let Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := P.op * spatialProj S.B * P.op
  let Z : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := P.op * spatialProj S.C * P.op
  have hsum_XYZ : X + Y + Z = P.op := by
    dsimp only [X, Y, Z]
    have h1 := spatialProj_add_compl_of_tripartition (σ := σ) S
    calc P.op * spatialProj S.A * P.op + P.op * spatialProj S.B * P.op +
            P.op * spatialProj S.C * P.op
        = P.op * (spatialProj S.A + spatialProj S.B + spatialProj S.C) * P.op := by
            simp only [mul_add, add_mul]
      _ = P.op := by rw [h1, mul_one, P.isIdempotent]
  have hP_mul : ∀ W ∈ ({X, Y, Z} : Set _), W * P.op = W ∧ P.op * W = W := by
    intro W hW
    rcases hW with rfl | rfl | rfl
    · refine ⟨by dsimp only [X]; simp only [mul_assoc, P.isIdempotent], ?_⟩
      dsimp only [X]
      calc P.op * (P.op * spatialProj S.A * P.op)
          = (P.op * P.op) * spatialProj S.A * P.op := by simp only [mul_assoc]
        _ = P.op * spatialProj S.A * P.op := by rw [P.isIdempotent]
    · refine ⟨by dsimp only [Y]; simp only [mul_assoc, P.isIdempotent], ?_⟩
      dsimp only [Y]
      calc P.op * (P.op * spatialProj S.B * P.op)
          = (P.op * P.op) * spatialProj S.B * P.op := by simp only [mul_assoc]
        _ = P.op * spatialProj S.B * P.op := by rw [P.isIdempotent]
    · refine ⟨by dsimp only [Z]; simp only [mul_assoc, P.isIdempotent], ?_⟩
      dsimp only [Z]
      calc P.op * (P.op * spatialProj S.C * P.op)
          = (P.op * P.op) * spatialProj S.C * P.op := by simp only [mul_assoc]
        _ = P.op * spatialProj S.C * P.op := by rw [P.isIdempotent]
  have hXP := hP_mul X (by simp)
  have hYP := hP_mul Y (by simp)
  have hZP := hP_mul Z (by simp)
  have halg :
      (X * Y * Z - Z * Y * X) + (Y * Z * X - X * Z * Y) + (Z * X * Y - Y * X * Z) =
        X * Y - Y * X := by
    have hZ : Z = P.op - X - Y := by
      have h1 : X + Y + Z = P.op := hsum_XYZ
      rw [sub_sub, eq_sub_iff_add_eq, add_comm, h1]
    have hP_XY : P.op * (X * Y) = X * Y := by rw [← mul_assoc, hXP.2]
    have hP_YX : P.op * (Y * X) = Y * X := by rw [← mul_assoc, hYP.2]
    rw [hZ]
    simp only [mul_sub, sub_mul, mul_assoc]
    rw [hXP.1, hYP.1, hXP.2, hYP.2, hP_XY, hP_YX]
    abel
  have hc1 := (isTraceClassOp_triple_sector_pow P S le_rfl le_rfl).sub
    (isTraceClassOp_triple_sector_pow P S.reflect le_rfl le_rfl)
  have hc2 := (isTraceClassOp_triple_sector_pow P S.rotate le_rfl le_rfl).sub
    (isTraceClassOp_triple_sector_pow P S.rotate.reflect le_rfl le_rfl)
  have hc3 := (isTraceClassOp_triple_sector_pow P S.rotate.rotate le_rfl le_rfl).sub
    (isTraceClassOp_triple_sector_pow P S.rotate.rotate.reflect le_rfl le_rfl)
  simp only [pow_one, SectorPartition.rotate_A, SectorPartition.rotate_B,
    SectorPartition.rotate_C, SectorPartition.reflect_A, SectorPartition.reflect_B,
    SectorPartition.reflect_C] at hc1 hc2 hc3
  have h3_eq :
      (12 * Real.pi * Complex.I) * (X * Y * Z - Z * Y * X).operatorTrace = realSpaceChern P S ∧
      (12 * Real.pi * Complex.I) * (Y * Z * X - X * Z * Y).operatorTrace = realSpaceChern P S ∧
      (12 * Real.pi * Complex.I) * (Z * X * Y - Y * X * Z).operatorTrace = realSpaceChern P S := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [alphaThree_def, pow_one] using alphaThree_one_one P S
    · have h := alphaThree_one_one P S.rotate
      rw [realSpaceChern_cyclic] at h
      simpa [alphaThree_def, pow_one, SectorPartition.rotate_A, SectorPartition.rotate_B,
        SectorPartition.rotate_C] using h
    · have h := alphaThree_one_one P S.rotate.rotate
      rw [realSpaceChern_cyclic, realSpaceChern_cyclic] at h
      simpa [alphaThree_def, pow_one, SectorPartition.rotate_A, SectorPartition.rotate_B,
        SectorPartition.rotate_C] using h
  rw [alphaTwo_def, pow_one, pow_one]
  change (4 * Real.pi * Complex.I) * (X * Y - Y * X).operatorTrace = realSpaceChern P S
  rw [← halg, operatorTrace_add (hc1.add hc2) hc3, operatorTrace_add hc1 hc2]
  linear_combination (1 / 3 : ℂ) * h3_eq.1 + (1 / 3 : ℂ) * h3_eq.2.1 + (1 / 3 : ℂ) * h3_eq.2.2

/-- At $m = n = 1$, the four-quadrant commutator invariant $\rho(1, 1)$ reduces to Kitaev's
real-space Chern number $\nu(P)$ on $(Q_1, Q_2, Q_3 \cup Q_4)$ (Eq. A.3, line 718). -/
theorem rhoQuadrant_one_one {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : FourQuadrantPartition := standardFourQuadrantPartition) :
    rhoQuadrant P Q 1 1 = realSpaceChern P Q.toSector := by
  rw [rhoQuadrant_def P Q, pow_one, pow_one, Q.projX_eq_add, Q.projY_eq_add]
  let X₁ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    P.op * spatialProj Q.Q₁ * P.op
  let X₂ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    P.op * spatialProj Q.Q₂ * P.op
  let X₄ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    P.op * spatialProj Q.Q₄ * P.op
  have hdecomp :
      (P.op * (spatialProj Q.Q₁ + spatialProj Q.Q₄) * P.op) *
          (P.op * (spatialProj Q.Q₁ + spatialProj Q.Q₂) * P.op) -
        (P.op * (spatialProj Q.Q₁ + spatialProj Q.Q₂) * P.op) *
          (P.op * (spatialProj Q.Q₁ + spatialProj Q.Q₄) * P.op) =
      (X₁ * X₂ - X₂ * X₁) + (X₄ * X₁ - X₁ * X₄) + (X₄ * X₂ - X₂ * X₄) := by
    dsimp only [X₁, X₂, X₄]
    simp only [mul_add, add_mul, mul_assoc]
    abel
  have htc12 : IsTraceClassOp (X₁ * X₂ - X₂ * X₁) := by
    simpa only [FourQuadrantPartition.toSector_A, FourQuadrantPartition.toSector_B] using
      isTraceClassOp_comm_sector P Q.toSector
  have htc41 : IsTraceClassOp (X₄ * X₁ - X₁ * X₄) := by
    simpa only [FourQuadrantPartition.toSectorRot_A, FourQuadrantPartition.toSectorRot_B] using
      isTraceClassOp_comm_sector P Q.toSectorRot
  have htc42 : IsTraceClassOp (X₄ * X₂ - X₂ * X₄) := by
    have e1 : X₄ * X₂ = P.op * (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) * P.op := by
      dsimp only [X₄, X₂]
      calc (P.op * spatialProj Q.Q₄ * P.op) * (P.op * spatialProj Q.Q₂ * P.op)
          = P.op * spatialProj Q.Q₄ * (P.op * P.op) * spatialProj Q.Q₂ * P.op := by
              simp only [mul_assoc]
        _ = P.op * (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) * P.op := by
              rw [P.isIdempotent]; simp only [mul_assoc]
    have e2 : X₂ * X₄ = P.op * (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) * P.op := by
      dsimp only [X₄, X₂]
      calc (P.op * spatialProj Q.Q₂ * P.op) * (P.op * spatialProj Q.Q₄ * P.op)
          = P.op * spatialProj Q.Q₂ * (P.op * P.op) * spatialProj Q.Q₄ * P.op := by
              simp only [mul_assoc]
        _ = P.op * (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) * P.op := by
              rw [P.isIdempotent]; simp only [mul_assoc]
    rw [e1, e2]
    exact (((isTraceClassOp_quadrant_four_two P Q).mul_left P.op).mul_right P.op).sub
      (((isTraceClassOp_quadrant_two_four P Q).mul_left P.op).mul_right P.op)
  have htr42 : (X₄ * X₂ - X₂ * X₄).operatorTrace = 0 :=
    trace_comm_sep_spatialProj_eq_zero P (isTraceClassOp_quadrant_four_two P Q)
      (isTraceClassOp_quadrant_two_four P Q)
  rw [hdecomp, operatorTrace_add (htc12.add htc41) htc42, operatorTrace_add htc12 htc41,
    htr42, add_zero]
  have ha12 : (4 * Real.pi * Complex.I) * (X₁ * X₂ - X₂ * X₁).operatorTrace =
      realSpaceChern P Q.toSector := by
    simpa [alphaTwo_def, pow_one, FourQuadrantPartition.toSector_A,
      FourQuadrantPartition.toSector_B] using alphaTwo_one_one P Q.toSector
  have ha41 : (4 * Real.pi * Complex.I) * (X₄ * X₁ - X₁ * X₄).operatorTrace =
      realSpaceChern P Q.toSectorRot := by
    simpa [alphaTwo_def, pow_one, FourQuadrantPartition.toSectorRot_A,
      FourQuadrantPartition.toSectorRot_B] using alphaTwo_one_one P Q.toSectorRot
  have hreass : realSpaceChern P Q.toSectorRot = realSpaceChern P Q.toSector := by
    rw [← realSpaceChern_cyclic P Q.toSectorRot, ← realSpaceChern_cyclic P Q.toSectorRot.rotate,
      ← realSpaceChern_cyclic P Q.toSector]
    refine realSpaceChern_sector_reassignment P Q.toSector.rotate Q.toSectorRot.rotate.rotate
      (D := Q.Q₃) ?_ ?_ ?_ ?_ ?_
    · rw [SectorPartition.rotate_B, FourQuadrantPartition.toSector_C]
      exact Set.subset_union_left
    · rw [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_A,
        FourQuadrantPartition.toSector_B, FourQuadrantPartition.toSectorRot_C, Set.union_comm]
    · ext p
      rw [SectorPartition.rotate_B, SectorPartition.rotate_C, SectorPartition.rotate_B,
        FourQuadrantPartition.toSector_C, FourQuadrantPartition.toSectorRot_A]
      simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · intro hp
        exact ⟨Or.inr hp, Set.disjoint_right.mp Q.disjoint_34 hp⟩
      · rintro ⟨hp3 | hp4, hn3⟩
        · exact absurd hp3 hn3
        · exact hp4
    · rw [SectorPartition.rotate_C, SectorPartition.rotate_A, SectorPartition.rotate_C,
        FourQuadrantPartition.toSector_A, FourQuadrantPartition.toSectorRot_B]
    · rw [SectorPartition.rotate_C, FourQuadrantPartition.toSector_A]
      exact isTraceClassOp_quadrant_three_one P Q
  linear_combination (1 / 2 : ℂ) * ha12 + (1 / 2 : ℂ) * ha41 + (1 / 2 : ℂ) * hreass

end BaseCases

end Papers.arxiv_2211_04510
