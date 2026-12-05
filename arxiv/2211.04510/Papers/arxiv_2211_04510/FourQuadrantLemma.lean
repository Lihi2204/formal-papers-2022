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

public import Papers.arxiv_2211_04510.SectorInvariance
import Papers.arxiv_2211_04510.ExpDecayOperators

/-!
# Four-Quadrant Commutator Invariance Lemma (Appendix A, Eqs. A.3–A.5)

Proves that $\rho(m, n) := 2\pi i \,\mathrm{Tr}[(P \Pi_x P)^m, (P \Pi_y P)^n]$ is independent of
$m, n \ge 1$ and equals Kitaev's real-space Chern number $\nu(P)$ (`rhoQuadrant_eq_realSpaceChern`
and `rhoGenQuadrant_eq_realSpaceChern`).

## Main declarations

- `GenFourQuadrantPartition`, `GenFourQuadrantPartition.ofSector`,
  `GenFourQuadrantPartition.toSector`, `GenFourQuadrantPartition.rotate`,
  `GenFourQuadrantPartition.reflectDiag`: generalized four-quadrant partitions with arbitrary
  linear separation constant.
- `rhoGenQuadrant`, `rhoGenQuadrant_step_left`, `rhoGenQuadrant_step_right`,
  `rhoGenQuadrant_reflectDiag`, `rhoGenQuadrant_one_one`, `rhoGenQuadrant_eq_realSpaceChern`:
  four-quadrant commutator invariance for generalized partitions.
- `rhoQuadrant_step_left`: $\rho(m, n) = \rho(m - 1, n)$ for $m > 1, n \ge 1$ (Eqs. A.4–A.5).
- `rhoQuadrant_step_right`: $\rho(m, n) = \rho(m, n - 1)$ for $m \ge 1, n > 1$.
- `rhoQuadrant_eq_realSpaceChern`: $\rho(m, n) = \nu(P)$ for all $m, n \ge 1$ (Eq. A.3).

## Source correspondence

`main.tex`, Appendix A, Eqs. A.3–A.5.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-- Generalized four-quadrant partition of $\mathbb{Z}^2$ with arbitrary linear separation constant
`sepConst > 0`. -/
structure GenFourQuadrantPartition where
  /-- First quadrant $Q_1$. -/
  Q₁ : Set (ℤ × ℤ)
  /-- Second quadrant $Q_2$. -/
  Q₂ : Set (ℤ × ℤ)
  /-- Third quadrant $Q_3$. -/
  Q₃ : Set (ℤ × ℤ)
  /-- Fourth quadrant $Q_4$. -/
  Q₄ : Set (ℤ × ℤ)
  /-- Disjointness of $Q_1$ and $Q_2$. -/
  disjoint_12 : Disjoint Q₁ Q₂
  /-- Disjointness of $Q_1$ and $Q_3$. -/
  disjoint_13 : Disjoint Q₁ Q₃
  /-- Disjointness of $Q_1$ and $Q_4$. -/
  disjoint_14 : Disjoint Q₁ Q₄
  /-- Disjointness of $Q_2$ and $Q_3$. -/
  disjoint_23 : Disjoint Q₂ Q₃
  /-- Disjointness of $Q_2$ and $Q_4$. -/
  disjoint_24 : Disjoint Q₂ Q₄
  /-- Disjointness of $Q_3$ and $Q_4$. -/
  disjoint_34 : Disjoint Q₃ Q₄
  /-- Full cover $Q_1 \cup Q_2 \cup Q_3 \cup Q_4 = \mathbb{Z}^2$. -/
  union_eq_univ : Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄ = Set.univ
  /-- Linear separation constant $c > 0$ between opposite quadrants. -/
  sepConst : ℝ
  /-- Positivity of `sepConst`. -/
  sepConst_pos : 0 < sepConst
  /-- Linear separation between $Q_1$ and $Q_3$. -/
  sep_13 : ∀ a ∈ Q₁, ∀ b ∈ Q₃, sepConst * (latNorm a + latNorm b) ≤ latDist a b
  /-- Linear separation between $Q_2$ and $Q_4$. -/
  sep_24 : ∀ a ∈ Q₂, ∀ b ∈ Q₄, sepConst * (latNorm a + latNorm b) ≤ latDist a b

private def FourQuadrantPartition.toGen (Q : FourQuadrantPartition) : GenFourQuadrantPartition where
  Q₁ := Q.Q₁
  Q₂ := Q.Q₂
  Q₃ := Q.Q₃
  Q₄ := Q.Q₄
  disjoint_12 := Q.disjoint_12
  disjoint_13 := Q.disjoint_13
  disjoint_14 := Q.disjoint_14
  disjoint_23 := Q.disjoint_23
  disjoint_24 := Q.disjoint_24
  disjoint_34 := Q.disjoint_34
  union_eq_univ := Q.union_eq_univ
  sepConst := 1
  sepConst_pos := zero_lt_one
  sep_13 := fun a ha b hb ↦ by rw [one_mul]; exact Q.sep_13 a ha b hb
  sep_24 := fun a ha b hb ↦ by rw [one_mul]; exact Q.sep_24 a ha b hb

/-- Refine a three-sector partition $S = (A, B, C)$ into a generalized four-quadrant partition
with $Q_1 = A$, $Q_2 = B$, and $Q_3 \sqcup Q_4 = C$. -/
def GenFourQuadrantPartition.ofSector (S : SectorPartition) : GenFourQuadrantPartition where
  Q₁ := S.A
  Q₂ := S.B
  Q₃ := {d ∈ S.C | ∃ b ∈ S.B, latDist d b < (S.sepConst / 4) * (latNorm d + latNorm b)}
  Q₄ := S.C \ {d ∈ S.C | ∃ b ∈ S.B, latDist d b < (S.sepConst / 4) * (latNorm d + latNorm b)}
  disjoint_12 := S.disjoint_AB
  disjoint_13 := Disjoint.mono_right (fun _ h ↦ h.1) S.disjoint_CA.symm
  disjoint_14 := Disjoint.mono_right (fun _ h ↦ h.1) S.disjoint_CA.symm
  disjoint_23 := Disjoint.mono_right (fun _ h ↦ h.1) S.disjoint_BC
  disjoint_24 := Disjoint.mono_right (fun _ h ↦ h.1) S.disjoint_BC
  disjoint_34 := Set.disjoint_sdiff_right
  union_eq_univ := by
    have h34 : {d ∈ S.C | ∃ b ∈ S.B, latDist d b < (S.sepConst / 4) * (latNorm d + latNorm b)} ∪
        (S.C \ {d ∈ S.C | ∃ b ∈ S.B, latDist d b < (S.sepConst / 4) * (latNorm d + latNorm b)}) =
        S.C :=
      Set.union_sdiff_cancel (fun _ h ↦ h.1)
    rw [Set.union_assoc, h34, S.union_eq_univ]
  sepConst := S.sepConst / 4
  sepConst_pos := div_pos S.sepConst_pos (by norm_num)
  sep_13 := by
    rintro a ha d ⟨hdC, b, hb, hdb⟩
    have htri := S.triple_sep a ha b hb d hdC
    have hab : latDist a b ≤ latDist a d + latDist d b := latDist_triangle a d b
    have hda : latDist d a = latDist a d := latDist_comm d a
    have hbd : latDist b d = latDist d b := latDist_comm b d
    have hna : 0 ≤ latNorm a := latNorm_nonneg a
    have hnb : 0 ≤ latNorm b := latNorm_nonneg b
    have hnd : 0 ≤ latNorm d := latNorm_nonneg d
    have hc : 0 < S.sepConst := S.sepConst_pos
    nlinarith
  sep_24 := by
    rintro b hb d ⟨hdC, hn3⟩
    by_contra hlt
    push Not at hlt
    rw [latDist_comm, add_comm] at hlt
    exact hn3 ⟨hdC, b, hb, hlt⟩

/-- First quadrant of `GenFourQuadrantPartition.ofSector S`. -/
@[simp]
theorem GenFourQuadrantPartition.ofSector_Q₁ (S : SectorPartition) :
    (GenFourQuadrantPartition.ofSector S).Q₁ = S.A := by
  rw [GenFourQuadrantPartition.ofSector]

/-- Second quadrant of `GenFourQuadrantPartition.ofSector S`. -/
@[simp]
theorem GenFourQuadrantPartition.ofSector_Q₂ (S : SectorPartition) :
    (GenFourQuadrantPartition.ofSector S).Q₂ = S.B := by
  rw [GenFourQuadrantPartition.ofSector]

/-- Union of the third and fourth quadrants of `GenFourQuadrantPartition.ofSector S`. -/
@[simp]
theorem GenFourQuadrantPartition.ofSector_Q₃_union_Q₄ (S : SectorPartition) :
    (GenFourQuadrantPartition.ofSector S).Q₃ ∪ (GenFourQuadrantPartition.ofSector S).Q₄ = S.C := by
  rw [GenFourQuadrantPartition.ofSector]
  exact Set.union_sdiff_cancel fun _ h ↦ h.1

/-- Cyclic rotation $(Q_2, Q_3, Q_4, Q_1)$ of a generalized four-quadrant partition. -/
def GenFourQuadrantPartition.rotate (Q : GenFourQuadrantPartition) :
    GenFourQuadrantPartition where
  Q₁ := Q.Q₂
  Q₂ := Q.Q₃
  Q₃ := Q.Q₄
  Q₄ := Q.Q₁
  disjoint_12 := Q.disjoint_23
  disjoint_13 := Q.disjoint_24
  disjoint_14 := Q.disjoint_12.symm
  disjoint_23 := Q.disjoint_34
  disjoint_24 := Q.disjoint_13.symm
  disjoint_34 := Q.disjoint_14.symm
  union_eq_univ := by
    ext p
    have hu : p ∈ Q.Q₁ ∪ Q.Q₂ ∪ Q.Q₃ ∪ Q.Q₄ := by rw [Q.union_eq_univ]; trivial
    simp only [Set.mem_union, Set.mem_univ, iff_true] at hu ⊢
    tauto
  sepConst := Q.sepConst
  sepConst_pos := Q.sepConst_pos
  sep_13 := Q.sep_24
  sep_24 := fun a ha b hb ↦ by
    rw [latDist_comm, add_comm]
    exact Q.sep_13 b hb a ha

/-- First quadrant of `Q.rotate`. -/
@[simp]
theorem GenFourQuadrantPartition.rotate_Q₁ (Q : GenFourQuadrantPartition) :
    Q.rotate.Q₁ = Q.Q₂ := by
  rw [GenFourQuadrantPartition.rotate]

/-- Second quadrant of `Q.rotate`. -/
@[simp]
theorem GenFourQuadrantPartition.rotate_Q₂ (Q : GenFourQuadrantPartition) :
    Q.rotate.Q₂ = Q.Q₃ := by
  rw [GenFourQuadrantPartition.rotate]

/-- Third quadrant of `Q.rotate`. -/
@[simp]
theorem GenFourQuadrantPartition.rotate_Q₃ (Q : GenFourQuadrantPartition) :
    Q.rotate.Q₃ = Q.Q₄ := by
  rw [GenFourQuadrantPartition.rotate]

/-- Fourth quadrant of `Q.rotate`. -/
@[simp]
theorem GenFourQuadrantPartition.rotate_Q₄ (Q : GenFourQuadrantPartition) :
    Q.rotate.Q₄ = Q.Q₁ := by
  rw [GenFourQuadrantPartition.rotate]

/-- Diagonal reflection $(Q_1, Q_4, Q_3, Q_2)$ swapping $Q_2 \leftrightarrow Q_4$. -/
def GenFourQuadrantPartition.reflectDiag (Q : GenFourQuadrantPartition) :
    GenFourQuadrantPartition where
  Q₁ := Q.Q₁
  Q₂ := Q.Q₄
  Q₃ := Q.Q₃
  Q₄ := Q.Q₂
  disjoint_12 := Q.disjoint_14
  disjoint_13 := Q.disjoint_13
  disjoint_14 := Q.disjoint_12
  disjoint_23 := Q.disjoint_34.symm
  disjoint_24 := Q.disjoint_24.symm
  disjoint_34 := Q.disjoint_23.symm
  union_eq_univ := by
    ext p
    have hu : p ∈ Q.Q₁ ∪ Q.Q₂ ∪ Q.Q₃ ∪ Q.Q₄ := by rw [Q.union_eq_univ]; trivial
    simp only [Set.mem_union, Set.mem_univ, iff_true] at hu ⊢
    tauto
  sepConst := Q.sepConst
  sepConst_pos := Q.sepConst_pos
  sep_13 := Q.sep_13
  sep_24 := fun a ha b hb ↦ by
    rw [latDist_comm, add_comm]
    exact Q.sep_24 b hb a ha

/-- First quadrant of `Q.reflectDiag`. -/
@[simp]
theorem GenFourQuadrantPartition.reflectDiag_Q₁ (Q : GenFourQuadrantPartition) :
    Q.reflectDiag.Q₁ = Q.Q₁ := by
  rw [GenFourQuadrantPartition.reflectDiag]

/-- Second quadrant of `Q.reflectDiag`. -/
@[simp]
theorem GenFourQuadrantPartition.reflectDiag_Q₂ (Q : GenFourQuadrantPartition) :
    Q.reflectDiag.Q₂ = Q.Q₄ := by
  rw [GenFourQuadrantPartition.reflectDiag]

/-- Third quadrant of `Q.reflectDiag`. -/
@[simp]
theorem GenFourQuadrantPartition.reflectDiag_Q₃ (Q : GenFourQuadrantPartition) :
    Q.reflectDiag.Q₃ = Q.Q₃ := by
  rw [GenFourQuadrantPartition.reflectDiag]

/-- Fourth quadrant of `Q.reflectDiag`. -/
@[simp]
theorem GenFourQuadrantPartition.reflectDiag_Q₄ (Q : GenFourQuadrantPartition) :
    Q.reflectDiag.Q₄ = Q.Q₂ := by
  rw [GenFourQuadrantPartition.reflectDiag]

/-- Associated three-sector partition $(Q_1, Q_2, Q_3 \cup Q_4)$ of a generalized four-quadrant
partition. -/
def GenFourQuadrantPartition.toSector (Q : GenFourQuadrantPartition) : SectorPartition where
  A := Q.Q₁
  B := Q.Q₂
  C := Q.Q₃ ∪ Q.Q₄
  disjoint_AB := Q.disjoint_12
  disjoint_BC := Disjoint.union_right Q.disjoint_23 Q.disjoint_24
  disjoint_CA := Disjoint.union_left Q.disjoint_13.symm Q.disjoint_14.symm
  union_eq_univ := by rw [← Set.union_assoc, Q.union_eq_univ]
  sepConst := min Q.sepConst 1 / 2
  sepConst_pos := half_pos (lt_min Q.sepConst_pos zero_lt_one)
  triple_sep := by
    have hc0 : 0 ≤ min Q.sepConst 1 := le_min Q.sepConst_pos.le zero_le_one
    have hc1 : min Q.sepConst 1 ≤ Q.sepConst := min_le_left _ _
    have hc2 : min Q.sepConst 1 ≤ 1 := min_le_right _ _
    rintro a ha b hb d (hd3 | hd4)
    · have h13 := Q.sep_13 a ha d hd3
      have htri : latNorm b ≤ latNorm a + latDist a b := by
        simpa [latNorm_def, latDist_def] using latDist_triangle (0, 0) a b
      have hna : 0 ≤ latNorm a := latNorm_nonneg a
      have hnb : 0 ≤ latNorm b := latNorm_nonneg b
      have hnd : 0 ≤ latNorm d := latNorm_nonneg d
      nlinarith [latDist_comm a d, latDist_nonneg b d, latDist_nonneg a b]
    · have h24 := Q.sep_24 b hb d hd4
      have htri : latNorm a ≤ latNorm b + latDist b a := by
        simpa [latNorm_def, latDist_def] using latDist_triangle (0, 0) b a
      have hna : 0 ≤ latNorm a := latNorm_nonneg a
      have hnb : 0 ≤ latNorm b := latNorm_nonneg b
      have hnd : 0 ≤ latNorm d := latNorm_nonneg d
      nlinarith [latDist_comm b a, latDist_nonneg d a, latDist_nonneg a b]

/-- First sector of `Q.toSector`. -/
@[simp]
theorem GenFourQuadrantPartition.toSector_A (Q : GenFourQuadrantPartition) :
    Q.toSector.A = Q.Q₁ := by
  rw [GenFourQuadrantPartition.toSector]

/-- Second sector of `Q.toSector`. -/
@[simp]
theorem GenFourQuadrantPartition.toSector_B (Q : GenFourQuadrantPartition) :
    Q.toSector.B = Q.Q₂ := by
  rw [GenFourQuadrantPartition.toSector]

/-- Third sector of `Q.toSector`. -/
@[simp]
theorem GenFourQuadrantPartition.toSector_C (Q : GenFourQuadrantPartition) :
    Q.toSector.C = Q.Q₃ ∪ Q.Q₄ := by
  rw [GenFourQuadrantPartition.toSector]

/-- Half-plane projector $\Pi_x = \Pi_{Q_1 \cup Q_4}$ of a generalized four-quadrant partition. -/
def GenFourQuadrantPartition.projX {σ : Type*}
    (Q : GenFourQuadrantPartition) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  spatialProj (Q.Q₁ ∪ Q.Q₄)

/-- Definitional expansion of `GenFourQuadrantPartition.projX`. -/
theorem GenFourQuadrantPartition.projX_def {σ : Type*} (Q : GenFourQuadrantPartition) :
    (Q.projX : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj (Q.Q₁ ∪ Q.Q₄) := by
  rw [GenFourQuadrantPartition.projX]

/-- Half-plane projector $\Pi_y = \Pi_{Q_1 \cup Q_2}$ of a generalized four-quadrant partition. -/
def GenFourQuadrantPartition.projY {σ : Type*}
    (Q : GenFourQuadrantPartition) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  spatialProj (Q.Q₁ ∪ Q.Q₂)

/-- Definitional expansion of `GenFourQuadrantPartition.projY`. -/
theorem GenFourQuadrantPartition.projY_def {σ : Type*} (Q : GenFourQuadrantPartition) :
    (Q.projY : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj (Q.Q₁ ∪ Q.Q₂) := by
  rw [GenFourQuadrantPartition.projY]

/-- Additive decomposition $\Pi_x = \Pi_1 + \Pi_4$. -/
theorem GenFourQuadrantPartition.projX_eq_add {σ : Type*}
    (Q : GenFourQuadrantPartition) :
    (Q.projX : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj Q.Q₁ + spatialProj Q.Q₄ := by
  rw [GenFourQuadrantPartition.projX_def]
  exact spatialProj_union_of_disjoint Q.disjoint_14

/-- Additive decomposition $\Pi_y = \Pi_1 + \Pi_2$. -/
theorem GenFourQuadrantPartition.projY_eq_add {σ : Type*}
    (Q : GenFourQuadrantPartition) :
    (Q.projY : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj Q.Q₁ + spatialProj Q.Q₂ := by
  rw [GenFourQuadrantPartition.projY_def]
  exact spatialProj_union_of_disjoint Q.disjoint_12

/-- Resolution of the identity $\Pi_1 + \Pi_2 + \Pi_3 + \Pi_4 = 1$ for a generalized
four-quadrant partition. -/
theorem GenFourQuadrantPartition.spatialProj_sum {σ : Type*}
    (Q : GenFourQuadrantPartition) :
    (spatialProj Q.Q₁ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) +
      spatialProj Q.Q₂ + spatialProj Q.Q₃ + spatialProj Q.Q₄ = 1 := by
  have h123 : Disjoint (Q.Q₁ ∪ Q.Q₂) Q.Q₃ := Disjoint.union_left Q.disjoint_13 Q.disjoint_23
  have h1234 : Disjoint (Q.Q₁ ∪ Q.Q₂ ∪ Q.Q₃) Q.Q₄ :=
    Disjoint.union_left (Disjoint.union_left Q.disjoint_14 Q.disjoint_24) Q.disjoint_34
  rw [← spatialProj_union_of_disjoint Q.disjoint_12, ← spatialProj_union_of_disjoint h123,
    ← spatialProj_union_of_disjoint h1234, Q.union_eq_univ, spatialProj_univ]

private lemma expDecay_pow_sub_pow_sum {σ : Type*}
    {A B C : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hAB : A = C + B) :
    ∀ k : ℕ, A ^ k - B ^ k = ∑ j ∈ Finset.range k, B ^ j * C * A ^ (k - 1 - j) := by
  intro k
  have hC : A - B = C := by rw [hAB]; exact add_sub_cancel_right C B
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    have hshift : ∀ j ∈ Finset.range k,
        B ^ j * C * A ^ (k - j) = (B ^ j * C * A ^ (k - 1 - j)) * A := by
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]; simp only [mul_assoc]
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul, ← ih]
    simp only [Nat.sub_self, pow_zero, mul_one, pow_succ]
    rw [← hC]
    simp only [sub_mul, mul_sub]
    abel

private lemma isTraceClassOp_finset_sum {σ ι : Type*} (s : Finset ι)
    (f : ι → SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (hf : ∀ i ∈ s, IsTraceClassOp (f i)) :
    IsTraceClassOp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTraceClassOp.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma operatorTrace_finset_sum {σ ι : Type*} (s : Finset ι)
    (f : ι → SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (hf : ∀ i ∈ s, IsTraceClassOp (f i)) :
    (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hs : ∀ i ∈ s, IsTraceClassOp (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert has, Finset.sum_insert has,
      operatorTrace_add (hf a (Finset.mem_insert_self a s)) (isTraceClassOp_finset_sum s f hs),
      ih hs]

private lemma genQuadrant_step_trace_zero {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (Q : GenFourQuadrantPartition) {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    IsTraceClassOp
      (((P.op * spatialProj Q.Q₂ * P.op + P.op * spatialProj Q.Q₃ * P.op) *
          (P.op * Q.projX * P.op) ^ a) * (P.op * Q.projY * P.op) ^ n -
        (P.op * Q.projY * P.op) ^ n *
          ((P.op * spatialProj Q.Q₂ * P.op + P.op * spatialProj Q.Q₃ * P.op) *
            (P.op * Q.projX * P.op) ^ a)) ∧
    (((P.op * spatialProj Q.Q₂ * P.op + P.op * spatialProj Q.Q₃ * P.op) *
        (P.op * Q.projX * P.op) ^ a) * (P.op * Q.projY * P.op) ^ n -
      (P.op * Q.projY * P.op) ^ n *
        ((P.op * spatialProj Q.Q₂ * P.op + P.op * spatialProj Q.Q₃ * P.op) *
          (P.op * Q.projX * P.op) ^ a)).operatorTrace = 0 := by
  let X₁ := P.op * spatialProj Q.Q₁ * P.op
  let X₂ := P.op * spatialProj Q.Q₂ * P.op
  let X₃ := P.op * spatialProj Q.Q₃ * P.op
  let X₄ := P.op * spatialProj Q.Q₄ * P.op
  let Px := P.op * Q.projX * P.op
  let Py := P.op * Q.projY * P.op
  have hP_dec := hasExpDecay_gappedProjector P
  have hX₁_dec : HasExpDecay X₁ := (hP_dec.mul (hasExpDecay_spatialProj Q.Q₁)).mul hP_dec
  have hX₂_dec : HasExpDecay X₂ := (hP_dec.mul (hasExpDecay_spatialProj Q.Q₂)).mul hP_dec
  have hX₃_dec : HasExpDecay X₃ := (hP_dec.mul (hasExpDecay_spatialProj Q.Q₃)).mul hP_dec
  have hX₄_dec : HasExpDecay X₄ := (hP_dec.mul (hasExpDecay_spatialProj Q.Q₄)).mul hP_dec
  have hPx_split : Px = X₁ + X₄ := by
    dsimp only [Px, X₁, X₄]; rw [Q.projX_eq_add, mul_add, add_mul]
  have hPy_split : Py = X₂ + X₁ := by
    dsimp only [Py, X₁, X₂]; rw [Q.projY_eq_add, add_comm (spatialProj Q.Q₁), mul_add, add_mul]
  have hPx_dec : HasExpDecay Px := by rw [hPx_split]; exact hX₁_dec.add hX₄_dec
  have hPy_dec : HasExpDecay Py := by rw [hPy_split]; exact hX₂_dec.add hX₁_dec
  have h1_3 : ∀ {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ},
      HasExpDecay T → IsTraceClassOp (X₁ * T * X₃) := by
    intro T hT
    have heq : X₁ * T * X₃ =
        P.op * (spatialProj Q.Q₁ * (P.op * T * P.op) * spatialProj Q.Q₃) * P.op := by
      dsimp only [X₁, X₃]; simp only [mul_assoc]
    rw [heq]
    exact ((isTraceClassOp_spatialProj_expDecay_sep ((hP_dec.mul hT).mul hP_dec)
      Q.sepConst_pos Q.sep_13).mul_left P.op).mul_right P.op
  have h3_1 : ∀ {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ},
      HasExpDecay T → IsTraceClassOp (X₃ * T * X₁) := by
    intro T hT
    have heq : X₃ * T * X₁ =
        P.op * (spatialProj Q.Q₃ * (P.op * T * P.op) * spatialProj Q.Q₁) * P.op := by
      dsimp only [X₁, X₃]; simp only [mul_assoc]
    rw [heq]
    refine ((isTraceClassOp_spatialProj_expDecay_sep ((hP_dec.mul hT).mul hP_dec)
      Q.sepConst_pos fun u hu v hv ↦ ?_).mul_left P.op).mul_right P.op
    rw [latDist_comm, add_comm]; exact Q.sep_13 v hv u hu
  have h2_4 : ∀ {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ},
      HasExpDecay T → IsTraceClassOp (X₂ * T * X₄) := by
    intro T hT
    have heq : X₂ * T * X₄ =
        P.op * (spatialProj Q.Q₂ * (P.op * T * P.op) * spatialProj Q.Q₄) * P.op := by
      dsimp only [X₂, X₄]; simp only [mul_assoc]
    rw [heq]
    exact ((isTraceClassOp_spatialProj_expDecay_sep ((hP_dec.mul hT).mul hP_dec)
      Q.sepConst_pos Q.sep_24).mul_left P.op).mul_right P.op
  have h4_2 : ∀ {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ},
      HasExpDecay T → IsTraceClassOp (X₄ * T * X₂) := by
    intro T hT
    have heq : X₄ * T * X₂ =
        P.op * (spatialProj Q.Q₄ * (P.op * T * P.op) * spatialProj Q.Q₂) * P.op := by
      dsimp only [X₂, X₄]; simp only [mul_assoc]
    rw [heq]
    refine ((isTraceClassOp_spatialProj_expDecay_sep ((hP_dec.mul hT).mul hP_dec)
      Q.sepConst_pos fun u hu v hv ↦ ?_).mul_left P.op).mul_right P.op
    rw [latDist_comm, add_comm]; exact Q.sep_24 v hv u hu
  have h1_dec : HasExpDecay (1 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) := by
    rw [← spatialProj_univ]; exact hasExpDecay_spatialProj Set.univ
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hPx_eq : Px ^ (a' + 1) =
      (∑ i ∈ Finset.range (a' + 1), X₄ ^ i * X₁ * Px ^ (a' - i)) + X₄ ^ (a' + 1) := by
    have hdiff := expDecay_pow_sub_pow_sum hPx_split (a' + 1)
    simp only [Nat.add_sub_cancel] at hdiff
    exact eq_add_of_sub_eq hdiff
  have hPy_eq : Py ^ (n' + 1) =
      (∑ j ∈ Finset.range (n' + 1), X₁ ^ j * X₂ * Py ^ (n' - j)) + X₁ ^ (n' + 1) := by
    have hdiff := expDecay_pow_sub_pow_sum hPy_split (n' + 1)
    simp only [Nat.add_sub_cancel] at hdiff
    exact eq_add_of_sub_eq hdiff
  have hsum_P : X₁ + X₂ + X₃ + X₄ = P.op := by
    dsimp only [X₁, X₂, X₃, X₄]
    calc P.op * spatialProj Q.Q₁ * P.op + P.op * spatialProj Q.Q₂ * P.op +
          P.op * spatialProj Q.Q₃ * P.op + P.op * spatialProj Q.Q₄ * P.op
        = P.op * (spatialProj Q.Q₁ + spatialProj Q.Q₂ +
            spatialProj Q.Q₃ + spatialProj Q.Q₄) * P.op := by simp only [mul_add, add_mul]
      _ = P.op := by rw [Q.spatialProj_sum, mul_one, P.isIdempotent]
  have hPy_P : Py - P.op = -(X₃ + X₄) := by
    have h1 : Py + (X₃ + X₄) = P.op := by
      dsimp only [Py] at hPy_split ⊢
      rw [hPy_split, ← hsum_P]; abel
    rw [← h1]; abel
  have hP_Py_pow : ∀ k : ℕ, P.op * Py ^ (k + 1) = Py ^ (k + 1) := by
    intro k
    rw [pow_succ']
    dsimp only [Py]
    calc P.op * (P.op * Q.projY * P.op * (P.op * Q.projY * P.op) ^ k)
        = (P.op * P.op) * Q.projY * P.op * (P.op * Q.projY * P.op) ^ k := by simp only [mul_assoc]
      _ = P.op * Q.projY * P.op * (P.op * Q.projY * P.op) ^ k := by rw [P.isIdempotent]
  have hPy_sub_P : Py ^ (n' + 1) - P.op =
      -(X₃ + X₄) * (Finset.sum (Finset.range (n' + 1)) fun j ↦ Py ^ j) := by
    have hgeom : ∀ m : ℕ, (Py - P.op) * (Finset.sum (Finset.range (m + 1)) fun j ↦ Py ^ j) =
        Py ^ (m + 1) - P.op := by
      intro m
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, mul_add, ihk, sub_mul, hP_Py_pow k, ← pow_succ']
        abel
    rw [← hgeom n', hPy_P]
  let W := Finset.sum (Finset.range (n' + 1)) fun j ↦ Py ^ j
  -- Helper: `X₃ * Px^(a'+1)` commutes in trace with `Py^(n'+1)`.
  have h3_L_fwd_tc : ∀ i : ℕ,
      IsTraceClassOp (X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)) * Py ^ (n' + 1)) := by
    intro i
    have heq : X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)) * Py ^ (n' + 1) =
        (X₃ * X₄ ^ i * X₁) * (Px ^ (a' - i) * Py ^ (n' + 1)) := by simp only [mul_assoc]
    rw [heq]; exact (h3_1 (hX₄_dec.pow i)).mul_right _
  have h3_L_bwd_tc : ∀ i : ℕ,
      IsTraceClassOp (Py ^ (n' + 1) * (X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)))) := by
    intro i
    have heq : Py ^ (n' + 1) * (X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i))) =
        Py ^ (n' + 1) * (X₃ * X₄ ^ i * X₁) * Px ^ (a' - i) := by simp only [mul_assoc]
    rw [heq]; exact ((h3_1 (hX₄_dec.pow i)).mul_left _).mul_right _
  have h3_R1_fwd_tc : ∀ j : ℕ,
      IsTraceClassOp (X₃ * X₄ ^ (a' + 1) * (X₁ ^ j * X₂ * Py ^ (n' - j))) := by
    intro j
    have heq : X₃ * X₄ ^ (a' + 1) * (X₁ ^ j * X₂ * Py ^ (n' - j)) =
        (X₃ * X₄ ^ a') * (X₄ * X₁ ^ j * X₂) * Py ^ (n' - j) := by
      rw [pow_succ X₄ a']; simp only [mul_assoc]
    rw [heq]; exact ((h4_2 (hX₁_dec.pow j)).mul_left _).mul_right _
  have h3_R1_bwd_tc : ∀ j : ℕ,
      IsTraceClassOp ((X₁ ^ j * X₂ * Py ^ (n' - j)) * (X₃ * X₄ ^ (a' + 1))) := by
    intro j
    have heq : (X₁ ^ j * X₂ * Py ^ (n' - j)) * (X₃ * X₄ ^ (a' + 1)) =
        X₁ ^ j * (X₂ * (Py ^ (n' - j) * X₃ * X₄ ^ a') * X₄) := by
      rw [pow_succ X₄ a']; simp only [mul_assoc]
    rw [heq]; exact (h2_4 ((hPy_dec.pow (n' - j) |>.mul hX₃_dec).mul (hX₄_dec.pow a'))).mul_left _
  have h3_R2_fwd_tc : IsTraceClassOp (X₃ * X₄ ^ (a' + 1) * X₁ ^ (n' + 1)) := by
    have heq : X₃ * X₄ ^ (a' + 1) * X₁ ^ (n' + 1) =
        (X₃ * X₄ ^ (a' + 1) * X₁) * X₁ ^ n' := by
      rw [pow_succ' X₁ n']; simp only [mul_assoc]
    rw [heq]; exact (h3_1 (hX₄_dec.pow (a' + 1))).mul_right _
  have h3_R2_bwd_tc : IsTraceClassOp (X₁ ^ (n' + 1) * (X₃ * X₄ ^ (a' + 1))) := by
    have heq : X₁ ^ (n' + 1) * (X₃ * X₄ ^ (a' + 1)) =
        X₁ ^ n' * (X₁ * 1 * X₃) * X₄ ^ (a' + 1) := by
      rw [pow_succ X₁ n', mul_one]; simp only [mul_assoc]
    rw [heq]; exact ((h1_3 h1_dec).mul_left _).mul_right _
  have hsplit1 : X₃ * Px ^ (a' + 1) * Py ^ (n' + 1) =
      (∑ i ∈ Finset.range (a' + 1), X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)) * Py ^ (n' + 1)) +
      ((∑ j ∈ Finset.range (n' + 1), X₃ * X₄ ^ (a' + 1) * (X₁ ^ j * X₂ * Py ^ (n' - j))) +
        X₃ * X₄ ^ (a' + 1) * X₁ ^ (n' + 1)) := by
    calc X₃ * Px ^ (a' + 1) * Py ^ (n' + 1)
        = X₃ * ((∑ i ∈ Finset.range (a' + 1), X₄ ^ i * X₁ * Px ^ (a' - i)) +
            X₄ ^ (a' + 1)) * Py ^ (n' + 1) := by rw [hPx_eq]
      _ = (∑ i ∈ Finset.range (a' + 1), X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)) * Py ^ (n' + 1)) +
            X₃ * X₄ ^ (a' + 1) * Py ^ (n' + 1) := by
          simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      _ = (∑ i ∈ Finset.range (a' + 1), X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)) * Py ^ (n' + 1)) +
            ((∑ j ∈ Finset.range (n' + 1), X₃ * X₄ ^ (a' + 1) * (X₁ ^ j * X₂ * Py ^ (n' - j))) +
              X₃ * X₄ ^ (a' + 1) * X₁ ^ (n' + 1)) := by
          conv_lhs => rhs; rhs; rw [hPy_eq]
          simp only [mul_add, Finset.mul_sum]
  have hsplit2 : Py ^ (n' + 1) * (X₃ * Px ^ (a' + 1)) =
      (∑ i ∈ Finset.range (a' + 1), Py ^ (n' + 1) * (X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)))) +
      ((∑ j ∈ Finset.range (n' + 1), (X₁ ^ j * X₂ * Py ^ (n' - j)) * (X₃ * X₄ ^ (a' + 1))) +
        X₁ ^ (n' + 1) * (X₃ * X₄ ^ (a' + 1))) := by
    calc Py ^ (n' + 1) * (X₃ * Px ^ (a' + 1))
        = Py ^ (n' + 1) * (X₃ * ((∑ i ∈ Finset.range (a' + 1), X₄ ^ i * X₁ * Px ^ (a' - i)) +
            X₄ ^ (a' + 1))) := by rw [hPx_eq]
      _ = (∑ i ∈ Finset.range (a' + 1), Py ^ (n' + 1) * (X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)))) +
            Py ^ (n' + 1) * (X₃ * X₄ ^ (a' + 1)) := by
          simp only [mul_add, Finset.mul_sum]
      _ = (∑ i ∈ Finset.range (a' + 1), Py ^ (n' + 1) * (X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)))) +
            ((∑ j ∈ Finset.range (n' + 1), (X₁ ^ j * X₂ * Py ^ (n' - j)) * (X₃ * X₄ ^ (a' + 1))) +
              X₁ ^ (n' + 1) * (X₃ * X₄ ^ (a' + 1))) := by
          conv_lhs => rhs; lhs; rw [hPy_eq]
          simp only [add_mul, Finset.sum_mul]
  have h3_fwd : IsTraceClassOp (X₃ * Px ^ (a' + 1) * Py ^ (n' + 1)) := by
    rw [hsplit1]
    exact (isTraceClassOp_finset_sum _ _ fun i _ ↦ h3_L_fwd_tc i).add
      ((isTraceClassOp_finset_sum _ _ fun j _ ↦ h3_R1_fwd_tc j).add h3_R2_fwd_tc)
  have h3_bwd : IsTraceClassOp (Py ^ (n' + 1) * (X₃ * Px ^ (a' + 1))) := by
    rw [hsplit2]
    exact (isTraceClassOp_finset_sum _ _ fun i _ ↦ h3_L_bwd_tc i).add
      ((isTraceClassOp_finset_sum _ _ fun j _ ↦ h3_R1_bwd_tc j).add h3_R2_bwd_tc)
  have h3_tr :
      (X₃ * Px ^ (a' + 1) * Py ^ (n' + 1) - Py ^ (n' + 1) * (X₃ * Px ^ (a' + 1))).operatorTrace =
        0 := by
    have hcomm_L : ∀ i : ℕ,
        (X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)) * Py ^ (n' + 1)).operatorTrace =
          (Py ^ (n' + 1) * (X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)))).operatorTrace := by
      intro i
      have hK : IsTraceClassOp (X₃ * X₄ ^ i * X₁) := h3_1 (hX₄_dec.pow i)
      have e1 : X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i)) * Py ^ (n' + 1) =
          (X₃ * X₄ ^ i * X₁) * (Px ^ (a' - i) * Py ^ (n' + 1)) := by simp only [mul_assoc]
      have e2 : (Px ^ (a' - i) * Py ^ (n' + 1)) * (X₃ * X₄ ^ i * X₁) =
          Px ^ (a' - i) * (Py ^ (n' + 1) * (X₃ * X₄ ^ i * X₁)) := by simp only [mul_assoc]
      have e3 : (Py ^ (n' + 1) * (X₃ * X₄ ^ i * X₁)) * Px ^ (a' - i) =
          Py ^ (n' + 1) * (X₃ * (X₄ ^ i * X₁ * Px ^ (a' - i))) := by simp only [mul_assoc]
      rw [e1, ← operatorTrace_mul_comm hK (Px ^ (a' - i) * Py ^ (n' + 1)), e2,
        operatorTrace_mul_comm (hK.mul_left (Py ^ (n' + 1))) (Px ^ (a' - i)), e3]
    have hcomm_R1 : ∀ j : ℕ,
        (X₃ * X₄ ^ (a' + 1) * (X₁ ^ j * X₂ * Py ^ (n' - j))).operatorTrace =
          ((X₁ ^ j * X₂ * Py ^ (n' - j)) * (X₃ * X₄ ^ (a' + 1))).operatorTrace := by
      intro j
      have hM : IsTraceClassOp (X₃ * X₄ ^ a' * (X₄ * X₁ ^ j * X₂)) :=
        (h4_2 (hX₁_dec.pow j)).mul_left _
      have hN : IsTraceClassOp (X₂ * (Py ^ (n' - j) * X₃ * X₄ ^ a') * X₄) :=
        h2_4 ((hPy_dec.pow (n' - j) |>.mul hX₃_dec).mul (hX₄_dec.pow a'))
      have e1 : X₃ * X₄ ^ (a' + 1) * (X₁ ^ j * X₂ * Py ^ (n' - j)) =
          (X₃ * X₄ ^ a' * (X₄ * X₁ ^ j * X₂)) * Py ^ (n' - j) := by
        rw [pow_succ X₄ a']; simp only [mul_assoc]
      have e2 : Py ^ (n' - j) * (X₃ * X₄ ^ a' * (X₄ * X₁ ^ j * X₂)) =
          (Py ^ (n' - j) * X₃ * X₄ ^ (a' + 1) * X₁ ^ j) * X₂ := by
        rw [pow_succ X₄ a']; simp only [mul_assoc]
      have e3 : X₂ * (Py ^ (n' - j) * X₃ * X₄ ^ (a' + 1) * X₁ ^ j) =
          (X₂ * (Py ^ (n' - j) * X₃ * X₄ ^ a') * X₄) * X₁ ^ j := by
        rw [pow_succ X₄ a']; simp only [mul_assoc]
      have e4 : X₁ ^ j * (X₂ * (Py ^ (n' - j) * X₃ * X₄ ^ a') * X₄) =
          (X₁ ^ j * X₂ * Py ^ (n' - j)) * (X₃ * X₄ ^ (a' + 1)) := by
        rw [pow_succ X₄ a']; simp only [mul_assoc]
      have hX2_comm :
          ((Py ^ (n' - j) * X₃ * X₄ ^ (a' + 1) * X₁ ^ j) * X₂).operatorTrace =
            (X₂ * (Py ^ (n' - j) * X₃ * X₄ ^ (a' + 1) * X₁ ^ j)).operatorTrace := by
        refine (operatorTrace_P_spatialProj_P_mul_comm P Q.Q₂
          (Py ^ (n' - j) * X₃ * X₄ ^ (a' + 1) * X₁ ^ j) ?_ ?_).symm
        · have h1 : spatialProj Q.Q₂ * P.op * (Py ^ (n' - j) * X₃ * X₄ ^ (a' + 1) * X₁ ^ j) =
              (spatialProj Q.Q₂ * (P.op * Py ^ (n' - j) * X₃ * X₄ ^ a' * P.op) *
                  spatialProj Q.Q₄) * (P.op * X₁ ^ j) := by
            rw [pow_succ X₄ a']; dsimp only [X₄]; simp only [mul_assoc]
          rw [h1]
          exact (isTraceClassOp_spatialProj_expDecay_sep
            ((((hP_dec.mul (hPy_dec.pow (n' - j))).mul hX₃_dec).mul
              (hX₄_dec.pow a')).mul hP_dec)
            Q.sepConst_pos Q.sep_24).mul_right _
        · have h1 : (Py ^ (n' - j) * X₃ * X₄ ^ (a' + 1) * X₁ ^ j) * P.op * spatialProj Q.Q₂ =
              (Py ^ (n' - j) * X₃ * X₄ ^ a' * P.op) *
                (spatialProj Q.Q₄ * (P.op * X₁ ^ j * P.op) * spatialProj Q.Q₂) := by
            rw [pow_succ X₄ a']; dsimp only [X₄]; simp only [mul_assoc]
          rw [h1]
          refine (isTraceClassOp_spatialProj_expDecay_sep ((hP_dec.mul (hX₁_dec.pow j)).mul hP_dec)
            Q.sepConst_pos fun u hu v hv ↦ ?_).mul_left _
          rw [latDist_comm, add_comm]; exact Q.sep_24 v hv u hu
      rw [e1, ← operatorTrace_mul_comm hM (Py ^ (n' - j)), e2, hX2_comm, e3,
        ← operatorTrace_mul_comm hN (X₁ ^ j), e4]
    have hcomm_R2 :
        (X₃ * X₄ ^ (a' + 1) * X₁ ^ (n' + 1)).operatorTrace =
          (X₁ ^ (n' + 1) * (X₃ * X₄ ^ (a' + 1))).operatorTrace := by
      have hM : IsTraceClassOp (X₃ * X₄ ^ (a' + 1) * X₁) := h3_1 (hX₄_dec.pow (a' + 1))
      have e1 : X₃ * X₄ ^ (a' + 1) * X₁ ^ (n' + 1) =
          (X₃ * X₄ ^ (a' + 1) * X₁) * X₁ ^ n' := by
        rw [pow_succ' X₁ n']; simp only [mul_assoc]
      have e2 : X₁ ^ n' * (X₃ * X₄ ^ (a' + 1) * X₁) =
          (X₁ ^ n' * X₃ * X₄ ^ (a' + 1)) * X₁ := by
        simp only [mul_assoc]
      have e3 : X₁ * (X₁ ^ n' * X₃ * X₄ ^ (a' + 1)) =
          X₁ ^ (n' + 1) * (X₃ * X₄ ^ (a' + 1)) := by
        rw [pow_succ' X₁ n']; simp only [mul_assoc]
      have hX1_comm :
          ((X₁ ^ n' * X₃ * X₄ ^ (a' + 1)) * X₁).operatorTrace =
            (X₁ * (X₁ ^ n' * X₃ * X₄ ^ (a' + 1))).operatorTrace := by
        refine (operatorTrace_P_spatialProj_P_mul_comm P Q.Q₁
          (X₁ ^ n' * X₃ * X₄ ^ (a' + 1)) ?_ ?_).symm
        · have h1 : spatialProj Q.Q₁ * P.op * (X₁ ^ n' * X₃ * X₄ ^ (a' + 1)) =
              (spatialProj Q.Q₁ * (P.op * X₁ ^ n' * P.op) * spatialProj Q.Q₃) *
                (P.op * X₄ ^ (a' + 1)) := by
            dsimp only [X₃]; simp only [mul_assoc]
          rw [h1]
          exact (isTraceClassOp_spatialProj_expDecay_sep
            ((hP_dec.mul (hX₁_dec.pow n')).mul hP_dec)
            Q.sepConst_pos Q.sep_13).mul_right _
        · have h1 : (X₁ ^ n' * X₃ * X₄ ^ (a' + 1)) * P.op * spatialProj Q.Q₁ =
              (X₁ ^ n' * P.op) *
                (spatialProj Q.Q₃ * (P.op * X₄ ^ (a' + 1) * P.op) * spatialProj Q.Q₁) := by
            dsimp only [X₃]; simp only [mul_assoc]
          rw [h1]
          refine (isTraceClassOp_spatialProj_expDecay_sep
            ((hP_dec.mul (hX₄_dec.pow (a' + 1))).mul hP_dec)
            Q.sepConst_pos fun u hu v hv ↦ ?_).mul_left _
          rw [latDist_comm, add_comm]; exact Q.sep_13 v hv u hu
      rw [e1, ← operatorTrace_mul_comm hM (X₁ ^ n'), e2, hX1_comm, e3]
    rw [operatorTrace_sub h3_fwd h3_bwd, hsplit1, hsplit2,
      operatorTrace_add (isTraceClassOp_finset_sum _ _ fun i _ ↦ h3_L_fwd_tc i)
        ((isTraceClassOp_finset_sum _ _ fun j _ ↦ h3_R1_fwd_tc j).add h3_R2_fwd_tc),
      operatorTrace_add (isTraceClassOp_finset_sum _ _ fun j _ ↦ h3_R1_fwd_tc j) h3_R2_fwd_tc,
      operatorTrace_add (isTraceClassOp_finset_sum _ _ fun i _ ↦ h3_L_bwd_tc i)
        ((isTraceClassOp_finset_sum _ _ fun j _ ↦ h3_R1_bwd_tc j).add h3_R2_bwd_tc),
      operatorTrace_add (isTraceClassOp_finset_sum _ _ fun j _ ↦ h3_R1_bwd_tc j) h3_R2_bwd_tc,
      operatorTrace_finset_sum _ _ fun i _ ↦ h3_L_fwd_tc i,
      operatorTrace_finset_sum _ _ fun j _ ↦ h3_R1_fwd_tc j,
      operatorTrace_finset_sum _ _ fun i _ ↦ h3_L_bwd_tc i,
      operatorTrace_finset_sum _ _ fun j _ ↦ h3_R1_bwd_tc j,
      Finset.sum_congr rfl fun i _ ↦ hcomm_L i,
      Finset.sum_congr rfl fun j _ ↦ hcomm_R1 j,
      hcomm_R2, sub_self]
  -- Helper: `X₂ * Px^(a'+1)` commutes in trace with `Py^(n'+1)`.
  have h2_X4_raw : IsTraceClassOp (X₂ * Px ^ (a' + 1) * P.op * spatialProj Q.Q₄) := by
    have heq : X₂ * Px ^ (a' + 1) * P.op * spatialProj Q.Q₄ =
        P.op * (spatialProj Q.Q₂ * (P.op * Px ^ (a' + 1) * P.op) * spatialProj Q.Q₄) := by
      dsimp only [X₂]; simp only [mul_assoc]
    rw [heq]
    exact (isTraceClassOp_spatialProj_expDecay_sep
      ((hP_dec.mul (hPx_dec.pow (a' + 1))).mul hP_dec) Q.sepConst_pos Q.sep_24).mul_left P.op
  have h2_X4 : IsTraceClassOp (X₂ * Px ^ (a' + 1) * X₄) := by
    have heq : X₂ * Px ^ (a' + 1) * X₄ = (X₂ * Px ^ (a' + 1) * P.op * spatialProj Q.Q₄) * P.op := by
      dsimp only [X₄]; simp only [mul_assoc]
    rw [heq]; exact h2_X4_raw.mul_right P.op
  have h2_X3_raw : IsTraceClassOp (X₂ * Px ^ (a' + 1) * P.op * spatialProj Q.Q₃) := by
    rw [hPx_eq]
    have hexp : X₂ * ((∑ i ∈ Finset.range (a' + 1), X₄ ^ i * X₁ * Px ^ (a' - i)) +
        X₄ ^ (a' + 1)) * P.op * spatialProj Q.Q₃ =
        (∑ i ∈ Finset.range (a' + 1), (X₂ * X₄ ^ i * P.op) *
          (spatialProj Q.Q₁ * (P.op * Px ^ (a' - i) * P.op) * spatialProj Q.Q₃)) +
        (X₂ * X₄ ^ a' * X₄) * (P.op * spatialProj Q.Q₃) := by
      rw [pow_succ X₄ a']; dsimp only [X₁]
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [hexp]
    refine (isTraceClassOp_finset_sum _ _ fun i _ ↦ ?_).add ((h2_4 (hX₄_dec.pow a')).mul_right _)
    exact (isTraceClassOp_spatialProj_expDecay_sep
      ((hP_dec.mul (hPx_dec.pow (a' - i))).mul hP_dec) Q.sepConst_pos Q.sep_13).mul_left _
  have h2_X3 : IsTraceClassOp (X₂ * Px ^ (a' + 1) * X₃) := by
    have heq : X₂ * Px ^ (a' + 1) * X₃ = (X₂ * Px ^ (a' + 1) * P.op * spatialProj Q.Q₃) * P.op := by
      dsimp only [X₃]; simp only [mul_assoc]
    rw [heq]; exact h2_X3_raw.mul_right P.op
  have h2_W_X4_fwd : IsTraceClassOp (X₂ * Px ^ (a' + 1) * (X₄ * W)) := by
    have heq : X₂ * Px ^ (a' + 1) * (X₄ * W) = (X₂ * Px ^ (a' + 1) * X₄) * W := by
      simp only [mul_assoc]
    rw [heq]; exact h2_X4.mul_right W
  have h2_W_X3_fwd : IsTraceClassOp (X₂ * Px ^ (a' + 1) * (X₃ * W)) := by
    have heq : X₂ * Px ^ (a' + 1) * (X₃ * W) = (X₂ * Px ^ (a' + 1) * X₃) * W := by
      simp only [mul_assoc]
    rw [heq]; exact h2_X3.mul_right W
  have h2_W_X4_bwd_raw :
      IsTraceClassOp (spatialProj Q.Q₄ * P.op * W * X₂ * Px ^ (a' + 1)) := by
    have hterm : ∀ j : ℕ, IsTraceClassOp (spatialProj Q.Q₄ * P.op * Py ^ j * X₂) := by
      intro j
      have heq : spatialProj Q.Q₄ * P.op * Py ^ j * X₂ =
          (spatialProj Q.Q₄ * (P.op * Py ^ j * P.op) * spatialProj Q.Q₂) * P.op := by
        dsimp only [X₂]; simp only [mul_assoc]
      rw [heq]
      refine (isTraceClassOp_spatialProj_expDecay_sep
        ((hP_dec.mul (hPy_dec.pow j)).mul hP_dec)
        Q.sepConst_pos fun u hu v hv ↦ ?_).mul_right P.op
      rw [latDist_comm, add_comm]; exact Q.sep_24 v hv u hu
    have hsum : IsTraceClassOp (spatialProj Q.Q₄ * P.op * W * X₂) := by
      have heq : spatialProj Q.Q₄ * P.op * W * X₂ =
          ∑ j ∈ Finset.range (n' + 1), spatialProj Q.Q₄ * P.op * Py ^ j * X₂ := by
        dsimp only [W]; simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [heq]; exact isTraceClassOp_finset_sum _ _ fun j _ ↦ hterm j
    exact hsum.mul_right _
  have h2_W_X4_bwd : IsTraceClassOp ((X₄ * W) * (X₂ * Px ^ (a' + 1))) := by
    have heq : (X₄ * W) * (X₂ * Px ^ (a' + 1)) =
        P.op * (spatialProj Q.Q₄ * P.op * W * X₂ * Px ^ (a' + 1)) := by
      dsimp only [X₄]; simp only [mul_assoc]
    rw [heq]; exact h2_W_X4_bwd_raw.mul_left P.op
  have h2_W_X3_bwd_raw :
      IsTraceClassOp (spatialProj Q.Q₃ * P.op * W * X₂ * Px ^ (a' + 1)) := by
    have hterm : ∀ j : ℕ,
        IsTraceClassOp (spatialProj Q.Q₃ * P.op * Py ^ j * X₂ * Px ^ (a' + 1)) := by
      intro j
      rw [hPx_eq]
      have hexp :
          spatialProj Q.Q₃ * P.op * Py ^ j * X₂ *
            ((∑ i ∈ Finset.range (a' + 1), X₄ ^ i * X₁ * Px ^ (a' - i)) + X₄ ^ (a' + 1)) =
          (∑ i ∈ Finset.range (a' + 1),
            (spatialProj Q.Q₃ * (P.op * (Py ^ j * X₂ * X₄ ^ i) * P.op) * spatialProj Q.Q₁) *
              (P.op * Px ^ (a' - i))) +
          (spatialProj Q.Q₃ * P.op * Py ^ j) * (X₂ * (X₄ ^ a') * X₄) := by
        rw [pow_succ X₄ a']; dsimp only [X₁]
        simp only [mul_add, Finset.mul_sum, mul_assoc]
      rw [hexp]
      refine (isTraceClassOp_finset_sum _ _ fun i _ ↦ ?_).add ((h2_4 (hX₄_dec.pow a')).mul_left _)
      refine (isTraceClassOp_spatialProj_expDecay_sep
        ((hP_dec.mul (((hPy_dec.pow j).mul hX₂_dec).mul (hX₄_dec.pow i))).mul hP_dec)
        Q.sepConst_pos fun u hu v hv ↦ ?_).mul_right _
      rw [latDist_comm, add_comm]; exact Q.sep_13 v hv u hu
    have heq : spatialProj Q.Q₃ * P.op * W * X₂ * Px ^ (a' + 1) =
        Finset.sum (Finset.range (n' + 1)) fun j ↦
          spatialProj Q.Q₃ * P.op * Py ^ j * X₂ * Px ^ (a' + 1) := by
      dsimp only [W]; simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [heq]; exact isTraceClassOp_finset_sum _ _ fun j _ ↦ hterm j
  have h2_W_X3_bwd : IsTraceClassOp ((X₃ * W) * (X₂ * Px ^ (a' + 1))) := by
    have heq : (X₃ * W) * (X₂ * Px ^ (a' + 1)) =
        P.op * (spatialProj Q.Q₃ * P.op * W * X₂ * Px ^ (a' + 1)) := by
      dsimp only [X₃]; simp only [mul_assoc]
    rw [heq]; exact h2_W_X3_bwd_raw.mul_left P.op
  have hP_X2Px : P.op * (X₂ * Px ^ (a' + 1)) = X₂ * Px ^ (a' + 1) ∧
      (X₂ * Px ^ (a' + 1)) * P.op = X₂ * Px ^ (a' + 1) := by
    refine ⟨?_, ?_⟩
    · dsimp only [X₂]
      calc P.op * (P.op * spatialProj Q.Q₂ * P.op * Px ^ (a' + 1))
          = (P.op * P.op) * spatialProj Q.Q₂ * P.op * Px ^ (a' + 1) := by simp only [mul_assoc]
        _ = P.op * spatialProj Q.Q₂ * P.op * Px ^ (a' + 1) := by rw [P.isIdempotent]
    · rw [pow_succ]
      dsimp only [Px]
      calc X₂ * ((P.op * Q.projX * P.op) ^ a' * (P.op * Q.projX * P.op)) * P.op
          = X₂ * (P.op * Q.projX * P.op) ^ a' * P.op * Q.projX * (P.op * P.op) := by
            simp only [mul_assoc]
        _ = X₂ * ((P.op * Q.projX * P.op) ^ a' * (P.op * Q.projX * P.op)) := by
            rw [P.isIdempotent]; simp only [mul_assoc]
  have h2_comm_id : X₂ * Px ^ (a' + 1) * Py ^ (n' + 1) - Py ^ (n' + 1) * (X₂ * Px ^ (a' + 1)) =
      -(X₂ * Px ^ (a' + 1) * (X₃ * W) - (X₃ * W) * (X₂ * Px ^ (a' + 1))) -
      (X₂ * Px ^ (a' + 1) * (X₄ * W) - (X₄ * W) * (X₂ * Px ^ (a' + 1))) := by
    have h1 : X₂ * Px ^ (a' + 1) * (Py ^ (n' + 1) - P.op) -
        (Py ^ (n' + 1) - P.op) * (X₂ * Px ^ (a' + 1)) =
        X₂ * Px ^ (a' + 1) * Py ^ (n' + 1) - Py ^ (n' + 1) * (X₂ * Px ^ (a' + 1)) := by
      simp only [mul_sub, sub_mul, hP_X2Px.1, hP_X2Px.2]
      abel
    have hnegW : -(X₃ + X₄) * W = -(X₃ * W) - X₄ * W := by
      rw [neg_mul (X₃ + X₄) W, add_mul, neg_add, ← sub_eq_add_neg]
    rw [← h1, hPy_sub_P]
    change X₂ * Px ^ (a' + 1) * (-(X₃ + X₄) * W) - (-(X₃ + X₄) * W) * (X₂ * Px ^ (a' + 1)) = _
    rw [hnegW]
    have hm1 : X₂ * Px ^ (a' + 1) * (-(X₃ * W) - X₄ * W) =
        -(X₂ * Px ^ (a' + 1) * (X₃ * W)) - X₂ * Px ^ (a' + 1) * (X₄ * W) := by
      rw [mul_sub, mul_neg (X₂ * Px ^ (a' + 1)) (X₃ * W)]
    have hm2 : (-(X₃ * W) - X₄ * W) * (X₂ * Px ^ (a' + 1)) =
        -((X₃ * W) * (X₂ * Px ^ (a' + 1))) - (X₄ * W) * (X₂ * Px ^ (a' + 1)) := by
      rw [sub_mul, neg_mul (X₃ * W) (X₂ * Px ^ (a' + 1))]
    rw [hm1, hm2]
    abel
  have h2_tc :
      IsTraceClassOp
        (X₂ * Px ^ (a' + 1) * Py ^ (n' + 1) - Py ^ (n' + 1) * (X₂ * Px ^ (a' + 1))) := by
    rw [h2_comm_id]
    exact ((h2_W_X3_fwd.sub h2_W_X3_bwd).neg).sub (h2_W_X4_fwd.sub h2_W_X4_bwd)
  have h2_tr :
      (X₂ * Px ^ (a' + 1) * Py ^ (n' + 1) - Py ^ (n' + 1) * (X₂ * Px ^ (a' + 1))).operatorTrace =
        0 := by
    have htr_X3 :
        (X₂ * Px ^ (a' + 1) * (X₃ * W)).operatorTrace =
          ((X₃ * W) * (X₂ * Px ^ (a' + 1))).operatorTrace := by
      have e1 : X₂ * Px ^ (a' + 1) * (X₃ * W) = (X₂ * Px ^ (a' + 1) * X₃) * W := by
        simp only [mul_assoc]
      have e2 : W * (X₂ * Px ^ (a' + 1) * X₃) = (W * X₂ * Px ^ (a' + 1)) * X₃ := by
        simp only [mul_assoc]
      have e3 : X₃ * (W * X₂ * Px ^ (a' + 1)) = (X₃ * W) * (X₂ * Px ^ (a' + 1)) := by
        simp only [mul_assoc]
      have hcomm3 :
          ((W * X₂ * Px ^ (a' + 1)) * X₃).operatorTrace =
            (X₃ * (W * X₂ * Px ^ (a' + 1))).operatorTrace := by
        refine (operatorTrace_P_spatialProj_P_mul_comm P Q.Q₃
          (W * X₂ * Px ^ (a' + 1)) ?_ ?_).symm
        · have h3 : spatialProj Q.Q₃ * P.op * (W * X₂ * Px ^ (a' + 1)) =
              spatialProj Q.Q₃ * P.op * W * X₂ * Px ^ (a' + 1) := by simp only [mul_assoc]
          rw [h3]; exact h2_W_X3_bwd_raw
        · have h1 : (W * X₂ * Px ^ (a' + 1)) * P.op * spatialProj Q.Q₃ =
              W * (X₂ * Px ^ (a' + 1) * P.op * spatialProj Q.Q₃) := by
            simp only [mul_assoc]
          rw [h1]; exact h2_X3_raw.mul_left W
      rw [e1, ← operatorTrace_mul_comm h2_X3 W, e2, hcomm3, e3]
    have htr_X4 :
        (X₂ * Px ^ (a' + 1) * (X₄ * W)).operatorTrace =
          ((X₄ * W) * (X₂ * Px ^ (a' + 1))).operatorTrace := by
      have e1 : X₂ * Px ^ (a' + 1) * (X₄ * W) = (X₂ * Px ^ (a' + 1) * X₄) * W := by
        simp only [mul_assoc]
      have e2 : W * (X₂ * Px ^ (a' + 1) * X₄) = (W * X₂ * Px ^ (a' + 1)) * X₄ := by
        simp only [mul_assoc]
      have e3 : X₄ * (W * X₂ * Px ^ (a' + 1)) = (X₄ * W) * (X₂ * Px ^ (a' + 1)) := by
        simp only [mul_assoc]
      have hcomm4 :
          ((W * X₂ * Px ^ (a' + 1)) * X₄).operatorTrace =
            (X₄ * (W * X₂ * Px ^ (a' + 1))).operatorTrace := by
        refine (operatorTrace_P_spatialProj_P_mul_comm P Q.Q₄
          (W * X₂ * Px ^ (a' + 1)) ?_ ?_).symm
        · have h3 : spatialProj Q.Q₄ * P.op * (W * X₂ * Px ^ (a' + 1)) =
              spatialProj Q.Q₄ * P.op * W * X₂ * Px ^ (a' + 1) := by simp only [mul_assoc]
          rw [h3]; exact h2_W_X4_bwd_raw
        · have h1 : (W * X₂ * Px ^ (a' + 1)) * P.op * spatialProj Q.Q₄ =
              W * (X₂ * Px ^ (a' + 1) * P.op * spatialProj Q.Q₄) := by
            simp only [mul_assoc]
          rw [h1]; exact h2_X4_raw.mul_left W
      rw [e1, ← operatorTrace_mul_comm h2_X4 W, e2, hcomm4, e3]
    rw [h2_comm_id, operatorTrace_sub (h2_W_X3_fwd.sub h2_W_X3_bwd).neg
      (h2_W_X4_fwd.sub h2_W_X4_bwd), operatorTrace_neg (h2_W_X3_fwd.sub h2_W_X3_bwd),
      operatorTrace_sub h2_W_X3_fwd h2_W_X3_bwd, operatorTrace_sub h2_W_X4_fwd h2_W_X4_bwd,
      htr_X3, htr_X4, sub_self, neg_zero, sub_self, sub_zero]
  have hcomb :
      ((X₂ + X₃) * Px ^ (a' + 1)) * Py ^ (n' + 1) -
        Py ^ (n' + 1) * ((X₂ + X₃) * Px ^ (a' + 1)) =
      (X₂ * Px ^ (a' + 1) * Py ^ (n' + 1) - Py ^ (n' + 1) * (X₂ * Px ^ (a' + 1))) +
      (X₃ * Px ^ (a' + 1) * Py ^ (n' + 1) - Py ^ (n' + 1) * (X₃ * Px ^ (a' + 1))) := by
    simp only [add_mul, mul_add]
    abel
  refine ⟨?_, ?_⟩
  · change IsTraceClassOp
      (((X₂ + X₃) * Px ^ (a' + 1)) * Py ^ (n' + 1) -
        Py ^ (n' + 1) * ((X₂ + X₃) * Px ^ (a' + 1)))
    rw [hcomb]
    exact h2_tc.add (h3_fwd.sub h3_bwd)
  · change (((X₂ + X₃) * Px ^ (a' + 1)) * Py ^ (n' + 1) -
      Py ^ (n' + 1) * ((X₂ + X₃) * Px ^ (a' + 1))).operatorTrace = 0
    rw [hcomb, operatorTrace_add h2_tc (h3_fwd.sub h3_bwd), h2_tr, h3_tr, add_zero]

/-- Generalized four-quadrant half-plane commutator invariant
$\rho(m, n) := 2\pi i \, \mathrm{Tr}[(P \Pi_x P)^m, (P \Pi_y P)^n]$ (Appendix A, Eq. A.3). -/
def rhoGenQuadrant {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : GenFourQuadrantPartition) (m n : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I) *
    ((P.op * Q.projX * P.op) ^ m * (P.op * Q.projY * P.op) ^ n -
      (P.op * Q.projY * P.op) ^ n * (P.op * Q.projX * P.op) ^ m).operatorTrace

/-- Definitional expansion of `rhoGenQuadrant`. -/
theorem rhoGenQuadrant_def {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : GenFourQuadrantPartition) (m n : ℕ) :
    rhoGenQuadrant P Q m n =
      (2 * Real.pi * Complex.I) *
        ((P.op * Q.projX * P.op) ^ m * (P.op * Q.projY * P.op) ^ n -
          (P.op * Q.projY * P.op) ^ n * (P.op * Q.projX * P.op) ^ m).operatorTrace := by
  rw [rhoGenQuadrant]

/-- Generalized four-quadrant commutators $[(P \Pi_x P)^m, (P \Pi_y P)^n]$ are trace-class for
all $m, n \in \mathbb{N}$. -/
theorem isTraceClassOp_comm_genQuadrant_pow {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (Q : GenFourQuadrantPartition) (m n : ℕ) :
    IsTraceClassOp
      ((P.op * Q.projX * P.op) ^ m * (P.op * Q.projY * P.op) ^ n -
        (P.op * Q.projY * P.op) ^ n * (P.op * Q.projX * P.op) ^ m) := by
  refine IsTraceClassOp.comm_pow ?_ m n
  let X₁ := P.op * spatialProj Q.Q₁ * P.op
  let X₂ := P.op * spatialProj Q.Q₂ * P.op
  let X₄ := P.op * spatialProj Q.Q₄ * P.op
  have h12 := isTraceClassOp_comm_sector P Q.toSector
  have h41 := isTraceClassOp_comm_sector P Q.rotate.rotate.rotate.toSector
  have h42 : IsTraceClassOp (X₄ * X₂) := by
    have heq : X₄ * X₂ = P.op * (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) * P.op := by
      dsimp only [X₄, X₂]
      calc (P.op * spatialProj Q.Q₄ * P.op) * (P.op * spatialProj Q.Q₂ * P.op)
          = P.op * spatialProj Q.Q₄ * (P.op * P.op) * spatialProj Q.Q₂ * P.op := by
            simp only [mul_assoc]
        _ = P.op * (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) * P.op := by
            rw [P.isIdempotent]; simp only [mul_assoc]
    rw [heq]
    refine ((isTraceClassOp_spatialProj_sep_mul_spatialProj P Q.sepConst_pos fun u hu v hv ↦ ?_
      ).mul_left P.op).mul_right P.op
    rw [latDist_comm, add_comm]; exact Q.sep_24 v hv u hu
  have h24 : IsTraceClassOp (X₂ * X₄) := by
    have heq : X₂ * X₄ = P.op * (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) * P.op := by
      dsimp only [X₄, X₂]
      calc (P.op * spatialProj Q.Q₂ * P.op) * (P.op * spatialProj Q.Q₄ * P.op)
          = P.op * spatialProj Q.Q₂ * (P.op * P.op) * spatialProj Q.Q₄ * P.op := by
            simp only [mul_assoc]
        _ = P.op * (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) * P.op := by
            rw [P.isIdempotent]; simp only [mul_assoc]
    rw [heq]
    exact ((isTraceClassOp_spatialProj_sep_mul_spatialProj P Q.sepConst_pos Q.sep_24
      ).mul_left P.op).mul_right P.op
  have hdec : (P.op * Q.projX * P.op) * (P.op * Q.projY * P.op) -
      (P.op * Q.projY * P.op) * (P.op * Q.projX * P.op) =
      (X₁ * X₂ - X₂ * X₁) + (X₄ * X₁ - X₁ * X₄) + X₄ * X₂ - X₂ * X₄ := by
    dsimp only [X₁, X₂, X₄]
    rw [Q.projX_eq_add, Q.projY_eq_add]
    simp only [mul_add, add_mul, mul_assoc]
    abel
  rw [hdec]
  exact ((h12.add h41).add h42).sub h24

/-- Left step invariance of `rhoGenQuadrant`: for $m > 1$ and $n \ge 1$,
$\rho(m, n) = \rho(m - 1, n)$ (Appendix A, Eqs. A.4–A.5). -/
theorem rhoGenQuadrant_step_left {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : GenFourQuadrantPartition) {m n : ℕ} (hm : 1 < m) (hn : 1 ≤ n) :
    rhoGenQuadrant P Q m n = rhoGenQuadrant P Q (m - 1) n := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  have ha : 1 ≤ a := by omega
  simp only [Nat.add_sub_cancel]
  let X₁ := P.op * spatialProj Q.Q₁ * P.op
  let X₂ := P.op * spatialProj Q.Q₂ * P.op
  let X₃ := P.op * spatialProj Q.Q₃ * P.op
  let X₄ := P.op * spatialProj Q.Q₄ * P.op
  let Px := P.op * Q.projX * P.op
  let Py := P.op * Q.projY * P.op
  have hsum_P : X₁ + X₂ + X₃ + X₄ = P.op := by
    dsimp only [X₁, X₂, X₃, X₄]
    calc P.op * spatialProj Q.Q₁ * P.op + P.op * spatialProj Q.Q₂ * P.op +
          P.op * spatialProj Q.Q₃ * P.op + P.op * spatialProj Q.Q₄ * P.op
        = P.op * (spatialProj Q.Q₁ + spatialProj Q.Q₂ +
            spatialProj Q.Q₃ + spatialProj Q.Q₄) * P.op := by simp only [mul_add, add_mul]
      _ = P.op := by rw [Q.spatialProj_sum, mul_one, P.isIdempotent]
  have hPx_split : Px = X₁ + X₄ := by
    dsimp only [Px, X₁, X₄]; rw [Q.projX_eq_add, mul_add, add_mul]
  have hPx_P : Px - P.op = -(X₂ + X₃) := by
    have h1 : Px + (X₂ + X₃) = P.op := by rw [hPx_split, ← hsum_P]; abel
    rw [← h1]; abel
  have hP_Pxa : P.op * Px ^ a = Px ^ a := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [pow_succ']
    dsimp only [Px]
    calc P.op * (P.op * Q.projX * P.op * (P.op * Q.projX * P.op) ^ a')
        = (P.op * P.op) * Q.projX * P.op * (P.op * Q.projX * P.op) ^ a' := by simp only [mul_assoc]
      _ = P.op * Q.projX * P.op * (P.op * Q.projX * P.op) ^ a' := by rw [P.isIdempotent]
  have hPx_pow : Px ^ (a + 1) - Px ^ a = -(X₂ + X₃) * Px ^ a := by
    calc Px ^ (a + 1) - Px ^ a = Px * Px ^ a - P.op * Px ^ a := by rw [pow_succ', hP_Pxa]
      _ = (Px - P.op) * Px ^ a := by rw [sub_mul]
      _ = -(X₂ + X₃) * Px ^ a := by rw [hPx_P]
  have hdiff :
      (Px ^ (a + 1) * Py ^ n - Py ^ n * Px ^ (a + 1)) - (Px ^ a * Py ^ n - Py ^ n * Px ^ a) =
        -(((X₂ + X₃) * Px ^ a) * Py ^ n - Py ^ n * ((X₂ + X₃) * Px ^ a)) := by
    have h1 : (Px ^ (a + 1) * Py ^ n - Py ^ n * Px ^ (a + 1)) -
        (Px ^ a * Py ^ n - Py ^ n * Px ^ a) =
        (Px ^ (a + 1) - Px ^ a) * Py ^ n - Py ^ n * (Px ^ (a + 1) - Px ^ a) := by
      simp only [sub_mul, mul_sub]; abel
    have hnegA : -(X₂ + X₃) * Px ^ a = -((X₂ + X₃) * Px ^ a) := neg_mul (X₂ + X₃) (Px ^ a)
    rw [h1, hPx_pow, hnegA, neg_mul ((X₂ + X₃) * Px ^ a) (Py ^ n),
      mul_neg (Py ^ n) ((X₂ + X₃) * Px ^ a)]
    abel
  obtain ⟨htc_step, htr_step⟩ := genQuadrant_step_trace_zero P Q ha hn
  rw [rhoGenQuadrant_def, rhoGenQuadrant_def]
  change (2 * Real.pi * Complex.I) * (Px ^ (a + 1) * Py ^ n - Py ^ n * Px ^ (a + 1)).operatorTrace =
    (2 * Real.pi * Complex.I) * (Px ^ a * Py ^ n - Py ^ n * Px ^ a).operatorTrace
  congr 1
  rw [← sub_eq_zero,
    ← operatorTrace_sub (isTraceClassOp_comm_genQuadrant_pow P Q (a + 1) n)
      (isTraceClassOp_comm_genQuadrant_pow P Q a n),
    hdiff, operatorTrace_neg htc_step, htr_step, neg_zero]

/-- Diagonal reflection antisymmetry of `rhoGenQuadrant`: swapping $Q_2 \leftrightarrow Q_4$
exchanges $\Pi_x \leftrightarrow \Pi_y$ and negates $\rho(m, n)$. -/
theorem rhoGenQuadrant_reflectDiag {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : GenFourQuadrantPartition) (m n : ℕ) :
    rhoGenQuadrant P Q.reflectDiag n m = -rhoGenQuadrant P Q m n := by
  have hx :
      (Q.reflectDiag.projX : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = Q.projY := by
    rw [GenFourQuadrantPartition.projX_eq_add, GenFourQuadrantPartition.projY_eq_add]
    simp only [GenFourQuadrantPartition.reflectDiag_Q₁, GenFourQuadrantPartition.reflectDiag_Q₄]
  have hy :
      (Q.reflectDiag.projY : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = Q.projX := by
    rw [GenFourQuadrantPartition.projX_eq_add, GenFourQuadrantPartition.projY_eq_add]
    simp only [GenFourQuadrantPartition.reflectDiag_Q₁, GenFourQuadrantPartition.reflectDiag_Q₂]
  rw [rhoGenQuadrant_def, rhoGenQuadrant_def, hx, hy, ← neg_sub,
    operatorTrace_neg (isTraceClassOp_comm_genQuadrant_pow P Q m n)]
  ring

/-- Right step invariance of `rhoGenQuadrant`: for $m \ge 1$ and $n > 1$,
$\rho(m, n) = \rho(m, n - 1)$ (Appendix A, line 732). -/
theorem rhoGenQuadrant_step_right {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : GenFourQuadrantPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    rhoGenQuadrant P Q m n = rhoGenQuadrant P Q m (n - 1) := by
  have hr1 := rhoGenQuadrant_reflectDiag P Q m n
  have hr2 := rhoGenQuadrant_reflectDiag P Q m (n - 1)
  rw [← neg_inj, ← hr1, ← hr2]
  exact rhoGenQuadrant_step_left P Q.reflectDiag hn hm

/-- At $m = n = 1$, `rhoGenQuadrant` reduces to Kitaev's real-space Chern number $\nu(P)$ on
$(Q_1, Q_2, Q_3 \cup Q_4)$ (Appendix A, Eq. A.3). -/
theorem rhoGenQuadrant_one_one {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : GenFourQuadrantPartition) :
    rhoGenQuadrant P Q 1 1 = realSpaceChern P Q.toSector := by
  rw [rhoGenQuadrant_def P Q, pow_one, pow_one, Q.projX_eq_add, Q.projY_eq_add]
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
    simpa only [GenFourQuadrantPartition.toSector_A, GenFourQuadrantPartition.toSector_B] using
      isTraceClassOp_comm_sector P Q.toSector
  have htc41 : IsTraceClassOp (X₄ * X₁ - X₁ * X₄) := by
    simpa only [GenFourQuadrantPartition.toSector_A, GenFourQuadrantPartition.toSector_B,
      GenFourQuadrantPartition.rotate_Q₁, GenFourQuadrantPartition.rotate_Q₂,
      GenFourQuadrantPartition.rotate_Q₃, GenFourQuadrantPartition.rotate_Q₄] using
      isTraceClassOp_comm_sector P Q.rotate.rotate.rotate.toSector
  have h42_raw : IsTraceClassOp (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) := by
    refine isTraceClassOp_spatialProj_sep_mul_spatialProj P Q.sepConst_pos fun u hu v hv ↦ ?_
    rw [latDist_comm, add_comm]; exact Q.sep_24 v hv u hu
  have h24_raw : IsTraceClassOp (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) :=
    isTraceClassOp_spatialProj_sep_mul_spatialProj P Q.sepConst_pos Q.sep_24
  have htc42_fwd : IsTraceClassOp (X₄ * X₂) := by
    have e1 : X₄ * X₂ = P.op * (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) * P.op := by
      dsimp only [X₄, X₂]
      calc (P.op * spatialProj Q.Q₄ * P.op) * (P.op * spatialProj Q.Q₂ * P.op)
          = P.op * spatialProj Q.Q₄ * (P.op * P.op) * spatialProj Q.Q₂ * P.op := by
            simp only [mul_assoc]
        _ = P.op * (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) * P.op := by
            rw [P.isIdempotent]; simp only [mul_assoc]
    rw [e1]; exact (h42_raw.mul_left P.op).mul_right P.op
  have htc42_bwd : IsTraceClassOp (X₂ * X₄) := by
    have e2 : X₂ * X₄ = P.op * (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) * P.op := by
      dsimp only [X₄, X₂]
      calc (P.op * spatialProj Q.Q₂ * P.op) * (P.op * spatialProj Q.Q₄ * P.op)
          = P.op * spatialProj Q.Q₂ * (P.op * P.op) * spatialProj Q.Q₄ * P.op := by
            simp only [mul_assoc]
        _ = P.op * (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) * P.op := by
            rw [P.isIdempotent]; simp only [mul_assoc]
    rw [e2]; exact (h24_raw.mul_left P.op).mul_right P.op
  have htr42 : (X₄ * X₂ - X₂ * X₄).operatorTrace = 0 := by
    rw [operatorTrace_sub htc42_fwd htc42_bwd, sub_eq_zero]
    refine operatorTrace_P_spatialProj_P_mul_comm P Q.Q₄ X₂ ?_ ?_
    · have e1 : spatialProj Q.Q₄ * P.op * X₂ =
          (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) * P.op := by
        dsimp only [X₂]
        calc spatialProj Q.Q₄ * P.op * (P.op * spatialProj Q.Q₂ * P.op)
            = spatialProj Q.Q₄ * (P.op * P.op) * spatialProj Q.Q₂ * P.op := by
              simp only [mul_assoc]
          _ = (spatialProj Q.Q₄ * P.op * spatialProj Q.Q₂) * P.op := by rw [P.isIdempotent]
      rw [e1]; exact h42_raw.mul_right P.op
    · have e2 : X₂ * P.op * spatialProj Q.Q₄ =
          P.op * (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) := by
        dsimp only [X₂]
        calc (P.op * spatialProj Q.Q₂ * P.op) * P.op * spatialProj Q.Q₄
            = P.op * spatialProj Q.Q₂ * (P.op * P.op) * spatialProj Q.Q₄ := by
              simp only [mul_assoc]
          _ = P.op * (spatialProj Q.Q₂ * P.op * spatialProj Q.Q₄) := by
              rw [P.isIdempotent]; simp only [mul_assoc]
      rw [e2]; exact h24_raw.mul_left P.op
  rw [hdecomp, operatorTrace_add (htc12.add htc41) (htc42_fwd.sub htc42_bwd),
    operatorTrace_add htc12 htc41, htr42, add_zero]
  have ha12 : (4 * Real.pi * Complex.I) * (X₁ * X₂ - X₂ * X₁).operatorTrace =
      realSpaceChern P Q.toSector := by
    simpa [alphaTwo_def, pow_one, GenFourQuadrantPartition.toSector_A,
      GenFourQuadrantPartition.toSector_B] using alphaTwo_one_one P Q.toSector
  have ha41 : (4 * Real.pi * Complex.I) * (X₄ * X₁ - X₁ * X₄).operatorTrace =
      realSpaceChern P Q.rotate.rotate.rotate.toSector := by
    simpa [alphaTwo_def, pow_one, GenFourQuadrantPartition.toSector_A,
      GenFourQuadrantPartition.toSector_B, GenFourQuadrantPartition.rotate_Q₁,
      GenFourQuadrantPartition.rotate_Q₂, GenFourQuadrantPartition.rotate_Q₃,
      GenFourQuadrantPartition.rotate_Q₄] using alphaTwo_one_one P Q.rotate.rotate.rotate.toSector
  have hreass : realSpaceChern P Q.rotate.rotate.rotate.toSector = realSpaceChern P Q.toSector := by
    rw [← realSpaceChern_cyclic P Q.rotate.rotate.rotate.toSector,
      ← realSpaceChern_cyclic P Q.rotate.rotate.rotate.toSector.rotate,
      ← realSpaceChern_cyclic P Q.toSector]
    refine realSpaceChern_sector_reassignment P Q.toSector.rotate
      Q.rotate.rotate.rotate.toSector.rotate.rotate (D := Q.Q₃) ?_ ?_ ?_ ?_ ?_
    · rw [SectorPartition.rotate_B, GenFourQuadrantPartition.toSector_C]
      exact Set.subset_union_left
    · rw [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_A,
        GenFourQuadrantPartition.toSector_C, GenFourQuadrantPartition.toSector_B]
      rfl
    · ext p
      rw [SectorPartition.rotate_B, SectorPartition.rotate_C, SectorPartition.rotate_B,
        GenFourQuadrantPartition.toSector_A, GenFourQuadrantPartition.toSector_C]
      change p ∈ Q.Q₄ ↔ p ∈ (Q.Q₃ ∪ Q.Q₄) \ Q.Q₃
      simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · intro hp
        exact ⟨Or.inr hp, Set.disjoint_right.mp Q.disjoint_34 hp⟩
      · rintro ⟨hp3 | hp4, hn3⟩
        · exact absurd hp3 hn3
        · exact hp4
    · rw [SectorPartition.rotate_C, SectorPartition.rotate_A, SectorPartition.rotate_C,
        GenFourQuadrantPartition.toSector_B, GenFourQuadrantPartition.toSector_A]
      rfl
    · rw [SectorPartition.rotate_C, GenFourQuadrantPartition.toSector_A]
      refine isTraceClassOp_spatialProj_sep_mul_spatialProj P Q.sepConst_pos fun u hu v hv ↦ ?_
      rw [latDist_comm, add_comm]; exact Q.sep_13 v hv u hu
  linear_combination (1 / 2 : ℂ) * ha12 + (1 / 2 : ℂ) * ha41 + (1 / 2 : ℂ) * hreass

/-- Generalized four-quadrant lemma (Appendix A, Eq. A.3): `rhoGenQuadrant P Q m n = ν(P)` for
all $m, n \ge 1$. -/
theorem rhoGenQuadrant_eq_realSpaceChern {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : GenFourQuadrantPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    rhoGenQuadrant P Q m n = realSpaceChern P Q.toSector := by
  have hm_red : ∀ k : ℕ, 1 ≤ k → rhoGenQuadrant P Q k n = rhoGenQuadrant P Q 1 n := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · rw [rhoGenQuadrant_step_left P Q (by omega : 1 < k + 1) hn]
        exact ih (by omega)
  have hn_red : ∀ l : ℕ, 1 ≤ l → rhoGenQuadrant P Q 1 l = rhoGenQuadrant P Q 1 1 := by
    intro l
    induction l with
    | zero => intro hl; omega
    | succ l ih =>
      intro _
      by_cases hl0 : l = 0
      · subst hl0; rfl
      · rw [rhoGenQuadrant_step_right P Q le_rfl (by omega : 1 < l + 1)]
        exact ih (by omega)
  rw [hm_red m hm, hn_red n hn, rhoGenQuadrant_one_one P Q]

private lemma rhoQuadrant_eq_gen {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : FourQuadrantPartition) (m n : ℕ) :
    rhoQuadrant P Q m n = rhoGenQuadrant P Q.toGen m n := by
  rw [rhoQuadrant_def P Q m n]
  dsimp only [rhoGenQuadrant]
  have hx : (Q.projX : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = Q.toGen.projX :=
    FourQuadrantPartition.projX_def Q
  have hy : (Q.projY : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = Q.toGen.projY :=
    FourQuadrantPartition.projY_def Q
  rw [hx, hy]

/-- Left step invariance of $\rho(m, n)$: for $m > 1$ and $n \ge 1$, $\rho(m, n) = \rho(m - 1, n)$
(Appendix A, Eqs. A.4–A.5). -/
theorem rhoQuadrant_step_left {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : FourQuadrantPartition) {m n : ℕ} (hm : 1 < m) (hn : 1 ≤ n) :
    rhoQuadrant P Q m n = rhoQuadrant P Q (m - 1) n := by
  rw [rhoQuadrant_eq_gen, rhoQuadrant_eq_gen]
  exact rhoGenQuadrant_step_left P Q.toGen hm hn

/-- Right step invariance of $\rho(m, n)$: for $m \ge 1$ and $n > 1$, $\rho(m, n) = \rho(m, n - 1)$
(Appendix A, line 732). -/
theorem rhoQuadrant_step_right {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : FourQuadrantPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    rhoQuadrant P Q m n = rhoQuadrant P Q m (n - 1) := by
  rw [rhoQuadrant_eq_gen, rhoQuadrant_eq_gen]
  have hr1 := rhoGenQuadrant_reflectDiag P Q.toGen m n
  have hr2 := rhoGenQuadrant_reflectDiag P Q.toGen m (n - 1)
  rw [← neg_inj, ← hr1, ← hr2]
  exact rhoGenQuadrant_step_left P Q.toGen.reflectDiag hn hm

/-- Four-quadrant lemma (Appendix A, Eq. A.3): $\rho(m, n) = \nu(P)$ for all $m, n \ge 1$. -/
theorem rhoQuadrant_eq_realSpaceChern {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : FourQuadrantPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    rhoQuadrant P Q m n = realSpaceChern P Q.toSector := by
  have hm_red : ∀ k : ℕ, 1 ≤ k → rhoQuadrant P Q k n = rhoQuadrant P Q 1 n := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · rw [rhoQuadrant_step_left P Q (by omega : 1 < k + 1) hn]
        exact ih (by omega)
  have hn_red : ∀ l : ℕ, 1 ≤ l → rhoQuadrant P Q 1 l = rhoQuadrant P Q 1 1 := by
    intro l
    induction l with
    | zero => intro hl; omega
    | succ l ih =>
      intro _
      by_cases hl0 : l = 0
      · subst hl0; rfl
      · rw [rhoQuadrant_step_right P Q le_rfl (by omega : 1 < l + 1)]
        exact ih (by omega)
  rw [hm_red m hm, hn_red n hn, rhoQuadrant_one_one P Q]

end Papers.arxiv_2211_04510
