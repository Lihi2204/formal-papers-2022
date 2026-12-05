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

public import Papers.arxiv_2211_04510.RestrictedProj
public import Papers.arxiv_2211_04510.RestrictedSeries
public import Papers.arxiv_2211_04510.SectorInvariance
import Papers.arxiv_2211_04510.ExpDecayOperators

/-!
# Finite-Disk Reduction for Commutators of Restricted Spectral Projectors (Appendix C)

Formalizes $Q = 1 - P$, finite-disk zero-exponent and $Q_{AB}$ boundary trace cancellation
identities, Appendix C Steps 1–2 (Eqs. C.3–C.4) on finite disks $D_R$, and Steps 3–4
(Eqs. C.5–C.8) giving $O(e^{-c R})$ convergence as $R \to \infty$ to the `alphaThree` / `alphaTwo`
sum.

## Main declarations

- `complementProjector`, `realSpaceChern_complement`: $Q = 1 - P$ and $\nu(1 - P) = -\nu(P)$.
- `restrictedDisk_comm_zero_left`, `restrictedDisk_comm_zero_right`: $m = 0$ and $n = 0$ cases.
- `restrictedDisk_Q_AB_comm_spatialProj_BC_trace`: finite-disk boundary trace cancellation.
- `restrictedDisk_step1`, `restrictedDisk_step2`, `restrictedDisk_tendsto_restrictedInf`,
  `restrictedDisk_comm_tendsto_alpha_sum`: Appendix C Steps 1–4
  (`main.tex`, Section 3 & Appendix C, ,
  Eqs. C.3–C.8).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

private abbrev EndH (σ : Type*) := SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ

private abbrev spF {σ : Type*} (F : Finset (ℤ × ℤ)) : EndH σ := spatialProj (F : Set (ℤ × ℤ))

private def powProj {σ : Type*} [Fintype σ] (P : GappedProjector σ) (U : Set (ℤ × ℤ))
    (k : ℕ) : EndH σ := (P.op * spatialProj U) ^ k * P.op

/-! ### Complementary projector $Q = 1 - P$ -/

section ComplementProjector

/-- Complementary orthogonal spectral projector $Q := 1 - P$ with decay constant
`1 + P.decayConst` and correlation length `P.corrLength`. -/
def complementProjector {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    GappedProjector σ where
  op := 1 - P.op
  isIdempotent := by rw [mul_sub, mul_one, sub_mul, one_mul, P.isIdempotent, sub_self, sub_zero]
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro ψ φ
    have hP := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp P.isSelfAdjoint ψ φ
    simp only [ContinuousLinearMap.coe_coe] at hP
    change ⟪ψ - P.op ψ, φ⟫_ℂ = ⟪ψ, φ - P.op φ⟫_ℂ; rw [inner_sub_left, inner_sub_right, hP]
  decayConst := 1 + P.decayConst
  corrLength := P.corrLength
  decayConst_pos := by linarith [P.decayConst_pos]
  corrLength_pos := P.corrLength_pos
  decay j k := by
    classical
    change ‖⟪siteBasis j, siteBasis k - P.op (siteBasis k)⟫_ℂ‖ ≤
      (1 + P.decayConst) * Real.exp (-latDist j.1 k.1 / P.corrLength)
    rw [inner_sub_right, inner_siteBasis]
    by_cases hjk : j = k
    · subst hjk; have hP0 := P.decay j j
      simp only [latDist_self, neg_zero, zero_div, Real.exp_zero, mul_one, ↓reduceIte] at hP0 ⊢
      exact (norm_sub_le _ _).trans (by simpa only [norm_one] using add_le_add_right hP0 1)
    · simp only [hjk, ↓reduceIte, zero_sub, norm_neg]
      exact (P.decay j k).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

@[simp]
theorem complementProjector_op {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    (complementProjector P).op = 1 - P.op := by rw [complementProjector]

theorem restrictedProj_complement {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Ω : Set (ℤ × ℤ)) :
    restrictedProj (complementProjector P) Ω = spatialProj Ω - restrictedProj P Ω := by
  simp only [restrictedProj_def, complementProjector_op, mul_sub, sub_mul, mul_one,
    spatialProj_idem]

/-- The real-space Chern number reverses sign under $P \mapsto 1 - P$: $\nu(1 - P) = -\nu(P)$. -/
theorem realSpaceChern_complement {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition := standardKitaevPartition) :
    realSpaceChern (complementProjector P) S = -realSpaceChern P S := by
  let A : EndH σ := spatialProj S.A; let B : EndH σ := spatialProj S.B
  let C : EndH σ := spatialProj S.C
  have hmul0 {U V : Set (ℤ × ℤ)} (h : Disjoint U V) : (spatialProj U : EndH σ) * spatialProj V =
      0 := by rw [spatialProj_mul_spatialProj, h.inter_eq, spatialProj_empty]
  have hexp (X Y Z : EndH σ) (hXY : X * Y = 0) (hYZ : Y * Z = 0) :
      (1 - P.op) * X * (1 - P.op) * Y * (1 - P.op) * Z =
        X * P.op * Y * P.op * Z - P.op * X * P.op * Y * P.op * Z := by
    have h1 : (1 - P.op) * X * (1 - P.op) * Y = -((1 - P.op) * X * P.op * Y) := by
      rw [mul_sub ((1 - P.op) * X), mul_one, sub_mul, mul_assoc _ X Y, hXY, mul_zero, zero_sub]
    rw [h1, neg_mul, neg_mul, mul_sub ((1 - P.op) * X * P.op * Y), mul_one, sub_mul,
      mul_assoc ((1 - P.op) * X * P.op) Y Z, hYZ, mul_zero, zero_sub, neg_neg]
    simp only [sub_mul, one_mul]
  have htc1 := isTraceClassOp_spatialProj_triple P S
  have htc2 : IsTraceClassOp (C * P.op * B * P.op * A) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_spatialProj_triple P S.reflect
  have htcP1 := isTraceClassOp_triple_sector P S
  have htcP2 : IsTraceClassOp (P.op * C * P.op * B * P.op * A) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_triple_sector P S.reflect
  have htr0 {U V W : Set (ℤ × ℤ)} (hUW : Disjoint U W)
      (htc : IsTraceClassOp (spatialProj U * P.op * spatialProj V * P.op * spatialProj W)) :
      (spatialProj U * P.op * spatialProj V * P.op * spatialProj W : EndH σ).operatorTrace =
        0 := by
    rw [operatorTrace_eq_tsum_siteBasis htc]; refine (tsum_congr fun j ↦ ?_).trans tsum_zero
    rw [show (spatialProj U * P.op * spatialProj V * P.op * spatialProj W : EndH σ) =
        spatialProj U * (P.op * spatialProj V * P.op) * spatialProj W by simp only [mul_assoc],
      inner_spatialProj_mul_siteBasis]
    split_ifs with h <;> [exact absurd h.2 (Set.disjoint_left.mp hUW h.1); rfl]
  rw [realSpaceChern_def (complementProjector P) S, realSpaceChern_def P S]
  simp only [complementProjector_op]
  change (12 * Real.pi * Complex.I) * ((1 - P.op) * A * (1 - P.op) * B * (1 - P.op) * C -
      (1 - P.op) * C * (1 - P.op) * B * (1 - P.op) * A).operatorTrace =
    -((12 * Real.pi * Complex.I) * (P.op * A * P.op * B * P.op * C -
      P.op * C * P.op * B * P.op * A).operatorTrace)
  rw [hexp A B C (hmul0 S.disjoint_AB) (hmul0 S.disjoint_BC),
    hexp C B A (hmul0 S.disjoint_BC.symm) (hmul0 S.disjoint_AB.symm),
    operatorTrace_sub (htc1.sub htcP1) (htc2.sub htcP2), operatorTrace_sub htc1 htcP1,
    operatorTrace_sub htc2 htcP2, operatorTrace_sub htcP1 htcP2,
    htr0 S.disjoint_CA.symm htc1, htr0 S.disjoint_CA htc2]; ring

end ComplementProjector

/-! ### Finite-disk zero cases and $Q_{AB}$ boundary trace cancellation -/

section FiniteDiskIdentities

private lemma spF_subset_l {σ : Type*} {F G : Finset (ℤ × ℤ)} (hFG : F ⊆ G) :
    (spF G : EndH σ) * spF F = spF F := by
  rw [spatialProj_mul_spatialProj, Set.inter_eq_right.mpr (Finset.coe_subset.mpr hFG)]

private lemma spF_subset_r {σ : Type*} {F G : Finset (ℤ × ℤ)} (hFG : F ⊆ G) :
    (spF F : EndH σ) * spF G = spF F := by
  rw [spatialProj_mul_spatialProj, Set.inter_eq_left.mpr (Finset.coe_subset.mpr hFG)]

private lemma DiskTripartition.AB_subset_D {S : SectorPartition} {R : ℝ}
    (T : DiskTripartition S R) : T.A_R ∪ T.B_R ⊆ T.D_R :=
  T.union_eq_D_R ▸ Finset.subset_union_left

private lemma DiskTripartition.BC_subset_D {S : SectorPartition} {R : ℝ}
    (T : DiskTripartition S R) : T.B_R ∪ T.C_R ⊆ T.D_R :=
  T.union_eq_D_R ▸ Finset.union_subset
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right

private lemma DiskTripartition.spatialProj_AB_mul_BC {σ : Type*} {S : SectorPartition} {R : ℝ}
    (T : DiskTripartition S R) :
    (spF (T.A_R ∪ T.B_R) : EndH σ) * spF (T.B_R ∪ T.C_R) = spF T.B_R := by
  rw [spatialProj_mul_spatialProj]; congr 1; ext p; have := Finset.disjoint_left.mp T.disjoint_CA
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_union]; tauto

private lemma DiskTripartition.spatialProj_BC_mul_AB {σ : Type*} {S : SectorPartition} {R : ℝ}
    (T : DiskTripartition S R) :
    (spF (T.B_R ∪ T.C_R) : EndH σ) * spF (T.A_R ∪ T.B_R) = spF T.B_R := by
  rw [spatialProj_mul_spatialProj, Set.inter_comm, ← spatialProj_mul_spatialProj]
  exact T.spatialProj_AB_mul_BC

/-- Finite-disk commutator vanishes identically at $m = 0$. -/
theorem restrictedDisk_comm_zero_left {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (R : ℝ) (n : ℕ) :
    let T := diskTripartition S R
    ((restrictedProj P (T.D_R : Set (ℤ × ℤ))) *
      ((restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ 0 *
        (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n -
      (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n *
        (restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ 0)).operatorTrace =
      0 := by simp [ContinuousLinearMap.operatorTrace_zero]

/-- Finite-disk commutator vanishes identically at $n = 0$. -/
theorem restrictedDisk_comm_zero_right {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (R : ℝ) (m : ℕ) :
    let T := diskTripartition S R
    ((restrictedProj P (T.D_R : Set (ℤ × ℤ))) *
      ((restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m *
        (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ 0 -
      (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ 0 *
        (restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m)).operatorTrace =
      0 := by simp [ContinuousLinearMap.operatorTrace_zero]

private lemma spatialProj_mul_restrictedProj_pow {σ : Type*} [Fintype σ]
    (Q : GappedProjector σ) (F : Finset (ℤ × ℤ)) (k : ℕ) :
    (spF F : EndH σ) * restrictedProj Q (F : Set (ℤ × ℤ)) ^ k =
      restrictedProj Q (F : Set (ℤ × ℤ)) ^ k * spF F :=
  (Commute.pow_right (by
    rw [Commute, SemiconjBy, restrictedProj_def]; dsimp only [spF]
    rw [← mul_assoc _ (_ * _), ← mul_assoc (spatialProj ↑F), spatialProj_idem,
      mul_assoc (_ * Q.op), spatialProj_idem]) k).eq

/-- Exact finite-disk boundary trace cancellation:
$\mathrm{Tr}(Q_{ABC,R} [Q_{AB,R}^m, \Pi_{B_R \cup C_R}]) = 0$ for all $m \ge 1$ and all
$R \in \mathbb{R}$, proved by finite-rank cyclicity across $\Pi_{B_R}$ and
$\Pi_{A_R \cup B_R}$. -/
theorem restrictedDisk_Q_AB_comm_spatialProj_BC_trace {σ : Type*} [Fintype σ]
    (Q : GappedProjector σ) (S : SectorPartition) (R : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    let T := diskTripartition S R
    let Q_AB := restrictedProj Q ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
    ((restrictedProj Q (T.D_R : Set (ℤ × ℤ))) *
      (Q_AB ^ m * spatialProj ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) -
        spatialProj ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) * Q_AB ^ m)).operatorTrace =
      0 := by
  intro T Q_AB; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let PiD : EndH σ := spF T.D_R; let PiAB : EndH σ := spF (T.A_R ∪ T.B_R)
  let PiBC : EndH σ := spF (T.B_R ∪ T.C_R); let PiB : EndH σ := spF T.B_R
  let R_k : EndH σ := Q_AB ^ k * PiAB
  have hQ_AB : Q_AB = PiAB * Q.op * PiAB := restrictedProj_def Q _
  have hR_comm : R_k = PiAB * Q_AB ^ k := (spatialProj_mul_restrictedProj_pow Q _ k).symm
  have hD_R : PiD * R_k = R_k := by rw [hR_comm, ← mul_assoc, spF_subset_l T.AB_subset_D]
  have hR_D : R_k * PiD = R_k := by dsimp only [R_k]; rw [mul_assoc, spF_subset_r T.AB_subset_D]
  have hB_tc : IsTraceClassOp PiB := spatialProj_finset_mem_traceClass T.B_R
  have hR_tc : IsTraceClassOp R_k := by
    rw [hR_comm]; exact (spatialProj_finset_mem_traceClass (T.A_R ∪ T.B_R)).mul_right _
  have hBD : T.B_R ⊆ T.D_R := Finset.Subset.trans Finset.subset_union_right T.AB_subset_D
  rw [mul_sub, show restrictedProj Q (T.D_R : Set (ℤ × ℤ)) * (Q_AB ^ k.succ * PiBC) =
      PiD * Q.op * R_k * Q.op * PiB by
      rw [restrictedProj_def, pow_succ]; nth_rw 2 [hQ_AB]
      rw [show (PiD * Q.op * PiD) * ((Q_AB ^ k * (PiAB * Q.op * PiAB)) * PiBC) =
          PiD * Q.op * (PiD * R_k) * Q.op * (PiAB * PiBC) by
          dsimp only [R_k]; simp only [mul_assoc], hD_R, T.spatialProj_AB_mul_BC],
    show restrictedProj Q (T.D_R : Set (ℤ × ℤ)) * (PiBC * Q_AB ^ k.succ) =
      PiD * Q.op * PiB * Q.op * R_k by
      rw [restrictedProj_def, pow_succ']; nth_rw 1 [hQ_AB]
      rw [show (PiD * Q.op * PiD) * (PiBC * ((PiAB * Q.op * PiAB) * Q_AB ^ k)) =
          PiD * Q.op * (PiD * (PiBC * PiAB)) * Q.op * (PiAB * Q_AB ^ k) by simp only [mul_assoc],
        T.spatialProj_BC_mul_AB, spF_subset_l hBD, ← hR_comm],
    operatorTrace_sub (hB_tc.mul_left _) (hR_tc.mul_left _), operatorTrace_mul_comm hB_tc,
    show PiB * (PiD * Q.op * R_k * Q.op) = ((PiB * PiD) * Q.op) * (R_k * Q.op) by
      simp only [mul_assoc], spF_subset_r hBD, operatorTrace_mul_comm hR_tc,
    show R_k * (PiD * Q.op * PiB * Q.op) = ((R_k * PiD) * Q.op) * (PiB * Q.op) by
      simp only [mul_assoc], hR_D, operatorTrace_mul_comm (hB_tc.mul_right Q.op) (R_k * Q.op),
    sub_self]

end FiniteDiskIdentities

/-! ### Appendix C Steps 1–2 on the finite disk (Eqs. C.3–C.4) -/

section AppendixCSteps12

private lemma spatialProj_mul_restrictedProj_pow_eq {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (F : Finset (ℤ × ℤ)) {m : ℕ} (hm : 1 ≤ m) :
    (restrictedProj P (F : Set (ℤ × ℤ))) ^ m = (spF F * P.op) ^ m * spF F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction k with
  | zero => simp [restrictedProj_def]
  | succ k ih =>
    let X : EndH σ := spF F
    rw [pow_succ, ih (by omega), restrictedProj_def, show (X * P.op) ^ (k + 1) * X * (X * P.op *
      X) = ((X * P.op) ^ (k + 1) * ((X * X) * P.op)) * X by simp only [mul_assoc],
      spatialProj_idem, ← pow_succ]

private lemma restrictedProj_pow_eq_spatialProj_mul {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (F : Finset (ℤ × ℤ)) {m : ℕ} (hm : 1 ≤ m) :
    (restrictedProj P (F : Set (ℤ × ℤ))) ^ m = spF F * (P.op * spF F) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction k with
  | zero => simp [restrictedProj_def, mul_assoc]
  | succ k ih =>
    let X : EndH σ := spF F
    rw [pow_succ', ih (by omega), restrictedProj_def, show (X * P.op * X) * (X * (P.op * X) ^
      (k + 1)) = X * ((P.op * (X * X)) * (P.op * X) ^ (k + 1)) by simp only [mul_assoc],
      spatialProj_idem, ← pow_succ']

private lemma P_mul_restrictedProj_mul {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {F G : Finset (ℤ × ℤ)} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    P.op * restrictedProj P (F : Set (ℤ × ℤ)) ^ a * restrictedProj P (G : Set (ℤ × ℤ)) ^ b =
      (P.op * spF F) ^ a * (P.op * (spF F * spF G)) * (P.op * spF G) ^ b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [restrictedProj_pow_eq_spatialProj_mul P _ ha, restrictedProj_pow_eq_spatialProj_mul P _ hb]
  let PiF : EndH σ := spF F; let PiG : EndH σ := spF G
  rw [show P.op * (PiF * (P.op * PiF) ^ a'.succ) * (PiG * (P.op * PiG) ^ b) = ((P.op * PiF) *
      (P.op * PiF) ^ a') * (P.op * (PiF * PiG)) * (P.op * PiG) ^ b by
      rw [pow_succ (P.op * PiF) a']; simp only [mul_assoc], ← pow_succ' (P.op * PiF) a']

/-- **Appendix C, Step 1 (Eq. C.3)**:
On any finite disk $D_R$ and for all $m, n \ge 1$, the restricted commutator trace reduces by
cyclicity across $D_R$ and subtraction of the $C_R$-free commutator
$[(P(A_R + B_R))^m, (P B_R)^{n+1}]$ to
$\mathrm{Tr}\big((P(A_R+B_R))^m P B_R ((P(B_R+C_R))^n - (P B_R)^n) -
((P(B_R+C_R))^n - (P B_R)^n) P B_R (P(A_R+B_R))^m\big)$. -/
theorem restrictedDisk_step1 {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (R : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let T := diskTripartition S R
    let X_AB : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
      spatialProj ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
    let X_BC : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
      spatialProj ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
    let X_B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
      spatialProj (T.B_R : Set (ℤ × ℤ))
    ((restrictedProj P (T.D_R : Set (ℤ × ℤ))) *
      ((restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m *
        (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n -
      (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n *
        (restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m)).operatorTrace =
    ((P.op * X_AB) ^ m * (P.op * X_B) * ((P.op * X_BC) ^ n - (P.op * X_B) ^ n) -
      ((P.op * X_BC) ^ n - (P.op * X_B) ^ n) * (P.op * X_B) * (P.op * X_AB) ^ m).operatorTrace
      := by
  intro T X_AB X_BC X_B
  let P_AB := restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
  let P_BC := restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
  let PiD : EndH σ := spF T.D_R
  have hl {F : Finset (ℤ × ℤ)} (hF : F ⊆ T.D_R) {k : ℕ} (hk : 1 ≤ k) :
      PiD * restrictedProj P (F : Set (ℤ × ℤ)) ^ k = restrictedProj P (F : Set (ℤ × ℤ)) ^ k := by
    rw [restrictedProj_pow_eq_spatialProj_mul P _ hk, ← mul_assoc, spF_subset_l hF]
  have hr {F : Finset (ℤ × ℤ)} (hF : F ⊆ T.D_R) {k : ℕ} (hk : 1 ≤ k) :
      restrictedProj P (F : Set (ℤ × ℤ)) ^ k * PiD = restrictedProj P (F : Set (ℤ × ℤ)) ^ k := by
    rw [spatialProj_mul_restrictedProj_pow_eq P _ hk, mul_assoc, spF_subset_r hF]
  have hstrip : (restrictedProj P (T.D_R : Set (ℤ × ℤ)) *
      (P_AB ^ m * P_BC ^ n - P_BC ^ n * P_AB ^ m)).operatorTrace =
      (P.op * (P_AB ^ m * P_BC ^ n - P_BC ^ n * P_AB ^ m)).operatorTrace := by
    rw [restrictedProj_def, show (PiD * P.op * PiD) * (P_AB ^ m * P_BC ^ n - P_BC ^ n * P_AB ^
        m) = PiD * (P.op * ((PiD * P_AB ^ m) * P_BC ^ n - (PiD * P_BC ^ n) * P_AB ^ m)) by
        simp only [mul_sub, mul_assoc], hl T.AB_subset_D hm, hl T.BC_subset_D hn,
      ← operatorTrace_mul_comm (spatialProj_finset_mem_traceClass T.D_R)]
    congr 1; simp only [mul_sub, sub_mul, mul_assoc]
    rw [hr T.BC_subset_D hn, hr T.AB_subset_D hm]
  have hC3_op : P.op * (P_AB ^ m * P_BC ^ n - P_BC ^ n * P_AB ^ m) =
      ((P.op * X_AB) ^ m * (P.op * X_B) * ((P.op * X_BC) ^ n - (P.op * X_B) ^ n) -
        ((P.op * X_BC) ^ n - (P.op * X_B) ^ n) * (P.op * X_B) * (P.op * X_AB) ^ m) +
      ((P.op * X_AB) ^ m * (P.op * X_B) ^ (n + 1) -
        (P.op * X_B) ^ (n + 1) * (P.op * X_AB) ^ m) := by
    rw [mul_sub, ← mul_assoc P.op, ← mul_assoc P.op, P_mul_restrictedProj_mul P hm hn,
      P_mul_restrictedProj_mul P hn hm, T.spatialProj_AB_mul_BC, T.spatialProj_BC_mul_AB]
    change (P.op * X_AB) ^ m * (P.op * X_B) * (P.op * X_BC) ^ n -
        (P.op * X_BC) ^ n * (P.op * X_B) * (P.op * X_AB) ^ m = _
    nth_rw 1 [pow_succ' (P.op * X_B) n]; rw [pow_succ (P.op * X_B) n]
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  have hB_tc : IsTraceClassOp (P.op * X_B) := (spatialProj_finset_mem_traceClass T.B_R).mul_left _
  have hBn_tc : IsTraceClassOp ((P.op * X_B) ^ (n + 1)) := by
    rw [pow_succ]; exact hB_tc.mul_left _
  rw [hstrip, hC3_op, operatorTrace_add (((hB_tc.mul_left _).mul_right _).sub
      ((hB_tc.mul_left _).mul_right _)) ((hBn_tc.mul_left _).sub (hBn_tc.mul_right _)),
    operatorTrace_comm_eq_zero ((P.op * X_AB) ^ m) hBn_tc, add_zero]

/-- **Appendix C, Step 2 (Eq. C.4)**:
Cyclic permutation of one $P(A_R + B_R)$ factor, insertion of $P = P^2$ at the right end, and
cancellation of the boundary $B_R$ terms reduce the finite-disk commutator trace identically to
$\mathrm{Tr}\big((P(A_R+B_R))^{m-1} P B_R ((P(B_R+C_R))^n - (P B_R)^n) P A_R P -
P A_R ((P(B_R+C_R))^n - (P B_R)^n) P B_R (P(A_R+B_R))^{m-1} P\big)$. -/
theorem restrictedDisk_step2 {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (R : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let T := diskTripartition S R
    let X_AB : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
      spatialProj ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
    let X_BC : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
      spatialProj ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
    let X_A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
      spatialProj (T.A_R : Set (ℤ × ℤ))
    let X_B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
      spatialProj (T.B_R : Set (ℤ × ℤ))
    ((restrictedProj P (T.D_R : Set (ℤ × ℤ))) *
      ((restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m *
        (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n -
      (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n *
        (restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m)).operatorTrace =
    ((P.op * X_AB) ^ (m - 1) * (P.op * X_B) * ((P.op * X_BC) ^ n - (P.op * X_B) ^ n) *
        (P.op * X_A * P.op) -
      (P.op * X_A) * ((P.op * X_BC) ^ n - (P.op * X_B) ^ n) * (P.op * X_B) *
        (P.op * X_AB) ^ (m - 1) * P.op).operatorTrace := by
  intro T X_AB X_BC X_A X_B; rw [restrictedDisk_step1 P S R hm hn]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rw [Nat.succ_sub_one]
  let U : EndH σ := P.op * X_AB; let W : EndH σ := (P.op * X_BC) ^ n - (P.op * X_B) ^ n
  have hB_tc : IsTraceClassOp (P.op * X_B) := (spatialProj_finset_mem_traceClass T.B_R).mul_left _
  have hA_tc : IsTraceClassOp (P.op * X_A) := (spatialProj_finset_mem_traceClass T.A_R).mul_left _
  have htB (L R : EndH σ) : IsTraceClassOp (L * (P.op * X_B) * R) :=
    (hB_tc.mul_left L).mul_right R
  have hU_split : U = P.op * X_A + P.op * X_B := by
    dsimp only [U, X_AB, X_A, X_B]; rw [Finset.coe_union, spatialProj_union_of_disjoint
      (Finset.disjoint_coe.mpr T.disjoint_AB), mul_add]
  have hP_UkPB : P.op * (U ^ k * (P.op * X_B)) = U ^ k * (P.op * X_B) := by
    cases k <;> [simp only [pow_zero, one_mul, ← mul_assoc, P.isIdempotent];
      (dsimp only [U]; rw [pow_succ']; simp only [← mul_assoc, P.isIdempotent])]
  have ht1 : (U ^ (k + 1) * (P.op * X_B) * W).operatorTrace =
      (U ^ k * (P.op * X_B) * W * U * P.op).operatorTrace := by
    rw [pow_succ', mul_assoc U, mul_assoc U, operatorTrace_mul_comm (htB (U ^ k) W) U]
    nth_rw 1 [show U ^ k * (P.op * X_B) * W * U = P.op * (U ^ k * (P.op * X_B) * W * U) by
        rw [← mul_assoc P.op, ← mul_assoc P.op, hP_UkPB]]
    exact operatorTrace_mul_comm ((htB (U ^ k) W).mul_right U) P.op
  have ht2 : (W * (P.op * X_B) * U ^ (k + 1)).operatorTrace =
      (U * W * (P.op * X_B) * U ^ k * P.op).operatorTrace := by
    rw [pow_succ U k, ← mul_assoc (W * (P.op * X_B)), ← operatorTrace_mul_comm (htB W (U ^ k)) U]
    nth_rw 1 [show U * (W * (P.op * X_B) * U ^ k) = P.op * (U * (W * (P.op * X_B) * U ^ k)) by
        dsimp only [U]; simp only [← mul_assoc, P.isIdempotent]]
    rw [operatorTrace_mul_comm ((htB W (U ^ k)).mul_left U) P.op]; simp only [mul_assoc]
  have hBc : (U ^ k * (P.op * X_B) * W * (P.op * X_B * P.op)).operatorTrace =
      ((P.op * X_B) * W * (P.op * X_B) * U ^ k * P.op).operatorTrace := by
    let M := (P.op * X_B) * W * (P.op * X_B)
    have hM := (hB_tc.mul_right W).mul_right (P.op * X_B)
    rw [show U ^ k * (P.op * X_B) * W * (P.op * X_B * P.op) = (U ^ k * M) * P.op by
        dsimp only [M]; simp only [mul_assoc], ← operatorTrace_mul_comm (hM.mul_left _) P.op,
      show P.op * (U ^ k * M) = U ^ k * M by
        rw [show P.op * (U ^ k * M) = (P.op * (U ^ k * (P.op * X_B))) * W * (P.op * X_B) by
          dsimp only [M]; simp only [mul_assoc], hP_UkPB]; dsimp only [M]; simp only [mul_assoc],
      operatorTrace_mul_comm hM (U ^ k)]
    nth_rw 1 [show M * U ^ k = (P.op * M) * U ^ k by
        dsimp only [M]; simp only [← mul_assoc, P.isIdempotent]]
    rw [mul_assoc P.op, operatorTrace_mul_comm (hM.mul_right _) P.op]
  rw [operatorTrace_sub (by rw [pow_succ']; exact htB (U * U ^ k) W) (htB W (U ^ (k + 1))),
    ht1, ht2, show U ^ k * (P.op * X_B) * W * U * P.op = U ^ k * (P.op * X_B) * W *
      (P.op * X_A * P.op) + U ^ k * (P.op * X_B) * W * (P.op * X_B * P.op) by
      rw [hU_split]; simp only [mul_add, add_mul, mul_assoc],
    show U * W * (P.op * X_B) * U ^ k * P.op = (P.op * X_A) * W * (P.op * X_B) * U ^ k * P.op +
      (P.op * X_B) * W * (P.op * X_B) * U ^ k * P.op by
      rw [hU_split]; simp only [add_mul, mul_assoc],
    operatorTrace_add ((htB (U ^ k) W).mul_right _) ((htB (U ^ k) W).mul_right _),
    operatorTrace_add ((((hA_tc.mul_right _).mul_right _).mul_right _).mul_right _)
      ((htB (P.op * X_B * W) (U ^ k)).mul_right P.op), hBc,
    operatorTrace_sub ((htB (U ^ k) W).mul_right _)
      ((((hA_tc.mul_right _).mul_right _).mul_right _).mul_right _)]; ring

end AppendixCSteps12

/-! ### Appendix C Steps 3–4: Exponential convergence and infinite-plane limit (Eqs. C.5–C.8) -/

section AppendixCSteps34

private lemma latDist_zero_left (p : ℤ × ℤ) : latDist (0, 0) p = latNorm p := by
  simp [latDist_def, latNorm_def]

private def HasExpDecayAt {σ : Type*} (M r : ℝ) (T : EndH σ) : Prop :=
  0 ≤ M ∧ 0 < r ∧ ∀ j k : LatticeSite σ,
    ‖⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ ≤ M * Real.exp (-r * latDist j.1 k.1)

private def shiftSiteEquiv {σ : Type*} (q : ℤ × ℤ) : LatticeSite σ ≃ LatticeSite σ :=
  ⟨fun l ↦ ((l.1.1 + q.1, l.1.2 + q.2), l.2), fun l ↦ ((l.1.1 - q.1, l.1.2 - q.2), l.2),
   fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩

private lemma tsum_exp_neg_latDist_eq {σ : Type*} (r : ℝ) (q : ℤ × ℤ) :
    (∑' p : LatticeSite σ, Real.exp (-r * latDist p.1 q)) =
      ∑' p : LatticeSite σ, Real.exp (-r * latNorm p.1) :=
  ((shiftSiteEquiv q).tsum_eq _).symm.trans <| tsum_congr fun _ ↦ by
    simp [shiftSiteEquiv, latDist_def, latNorm_def]

private lemma summable_exp_neg_latDist_right {σ : Type*} [Finite σ] {r : ℝ} (hr : 0 < r)
    (q : ℤ × ℤ) : Summable fun p : LatticeSite σ ↦ Real.exp (-r * latDist p.1 q) :=
  (shiftSiteEquiv q).summable_iff.mp <| (summable_exp_neg_latNorm_site hr).congr fun _ ↦ by
    simp [shiftSiteEquiv, latDist_def, latNorm_def]

private lemma hasExpDecayAt_gappedProjector {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    HasExpDecayAt P.decayConst (1 / P.corrLength) P.op :=
  ⟨P.decayConst_pos.le, div_pos zero_lt_one P.corrLength_pos, fun j k ↦ (P.decay j k).trans_eq
    (by rw [neg_div, div_eq_mul_inv, one_div, neg_mul, mul_comm P.corrLength⁻¹])⟩

private lemma hasExpDecayAt_one {σ : Type*} : HasExpDecayAt 1 1 (1 : EndH σ) := by
  classical
  refine ⟨zero_le_one, zero_lt_one, fun j k ↦ ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp [latDist_self, inner_self_eq_norm_sq_to_K, siteBasis_norm]
  · rw [one_apply_eq_self, inner_siteBasis, ite_eq_right_iff.mpr fun h ↦ absurd h hjk, norm_zero]
    positivity

private lemma HasExpDecayAt.mono {σ : Type*} {M M' r r' : ℝ} {A : EndH σ}
    (hA : HasExpDecayAt M r A) (hM : M ≤ M') (hr' : 0 < r') (hr : r' ≤ r) :
    HasExpDecayAt M' r' A :=
  ⟨hA.1.trans hM, hr', fun j k ↦ (hA.2.2 j k).trans <| (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [latDist_nonneg j.1 k.1])) hA.1).trans
    (mul_le_mul_of_nonneg_right hM (Real.exp_nonneg _))⟩

private lemma HasExpDecayAt.mul_spatialProj_right {σ : Type*} {M r : ℝ} {A : EndH σ}
    (hA : HasExpDecayAt M r A) (Ω : Set (ℤ × ℤ)) : HasExpDecayAt M r (A * spatialProj Ω) := by
  classical
  refine ⟨hA.1, hA.2.1, fun j k ↦ ?_⟩
  change ‖⟪siteBasis j, A (spatialProj Ω (siteBasis k))⟫_ℂ‖ ≤ _; rw [spatialProj_siteBasis Ω k]
  split_ifs
  · exact hA.2.2 j k
  · rw [map_zero, inner_zero_right, norm_zero]; exact mul_nonneg hA.1 (Real.exp_nonneg _)

private lemma HasExpDecayAt.mul {σ : Type*} [Finite σ] {M₁ r₁ M₂ r₂ : ℝ} {A B : EndH σ}
    (hA : HasExpDecayAt M₁ r₁ A) (hB : HasExpDecayAt M₂ r₂ B) :
    HasExpDecayAt (M₁ * M₂ * ∑' l : LatticeSite σ,
      Real.exp (-(min r₁ r₂ / 2) * latNorm l.1)) (min r₁ r₂ / 2) (A * B) := by
  obtain ⟨hM₁, hr₁, dA⟩ := hA; obtain ⟨hM₂, hr₂, dB⟩ := hB
  set r := min r₁ r₂ / 2; have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  refine ⟨by positivity, hr, fun j k ↦ ?_⟩
  let f : SingleParticleHilbert σ →L[ℂ] ℂ := (innerSL ℂ (siteBasis j)).comp A
  rw [show ⟪siteBasis j, (A * B) (siteBasis k)⟫_ℂ = f (B (siteBasis k)) by
      simp [f, ContinuousLinearMap.mul_def],
    ← (((siteHilbertBasis σ).hasSum_repr (B (siteBasis k))).map f f.continuous).tsum_eq]
  have hshift := summable_exp_neg_latDist_right (σ := σ) hr j.1
  have hterm (l : LatticeSite σ) :
      ‖f (((siteHilbertBasis σ).repr (B (siteBasis k))) l • siteHilbertBasis σ l)‖ ≤
        (M₁ * M₂ * Real.exp (-r * latDist j.1 k.1)) * Real.exp (-r * latDist l.1 j.1) := by
    simp only [f, map_smul, smul_eq_mul, (siteHilbertBasis σ).repr_apply_apply,
      siteHilbertBasis_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, norm_mul,
      mul_comm]
    refine (mul_le_mul (dA j l) (dB l k) (norm_nonneg _) (by positivity)).trans ?_
    have := latDist_triangle j.1 l.1 k.1; have := latDist_comm j.1 l.1
    have := min_le_left r₁ r₂; have := min_le_right r₁ r₂
    have hexp : -r₁ * latDist j.1 l.1 + -r₂ * latDist l.1 k.1 ≤ -r * latDist j.1 k.1 +
        -r * latDist l.1 j.1 := by
      dsimp only [r] at *; nlinarith [latDist_nonneg j.1 l.1, latDist_nonneg l.1 k.1]
    rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (M₁ * M₂), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  have hsn := (hshift.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hterm
    (hshift.mul_left _)).trans_eq ?_); rw [tsum_mul_left, tsum_exp_neg_latDist_eq]; ring

private lemma exists_powProj_hasExpDecayAt {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (k : ℕ) :
    ∃ M r : ℝ, ∀ Ω : Set (ℤ × ℤ), HasExpDecayAt M r (powProj P Ω k) := by
  induction k with
  | zero => exact ⟨_, _, fun Ω ↦ by simpa [powProj] using hasExpDecayAt_gappedProjector P⟩
  | succ k ih =>
    obtain ⟨M, r, hM⟩ := ih; exact ⟨_, _, fun Ω ↦ by
      rw [powProj, pow_succ', mul_assoc]
      exact ((hasExpDecayAt_gappedProjector P).mul_spatialProj_right Ω).mul (hM Ω)⟩

private lemma exists_uniform_hasExpDecayAt_le {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (N : ℕ) : ∃ M r : ℝ, HasExpDecayAt M r (1 : EndH σ) ∧
      (∀ k ≤ N, ∀ Ω : Set (ℤ × ℤ), HasExpDecayAt M r (powProj P Ω k)) := by
  induction N with
  | zero =>
    have hP := hasExpDecayAt_gappedProjector P; have hr := lt_min zero_lt_one hP.2.1
    refine ⟨max 1 P.decayConst, min 1 (1 / P.corrLength),
      hasExpDecayAt_one.mono (le_max_left _ _) hr (min_le_left _ _), fun k hk Ω ↦ ?_⟩
    rw [Nat.le_zero.mp hk, powProj, pow_zero, one_mul]
    exact hP.mono (le_max_right _ _) hr (min_le_right _ _)
  | succ N ih =>
    obtain ⟨Ma, ra, ha1, hale⟩ := ih
    obtain ⟨Mb, rb, hMb⟩ := exists_powProj_hasExpDecayAt P (N + 1)
    have hr := lt_min ha1.2.1 (hMb Set.univ).2.1
    refine ⟨max Ma Mb, min ra rb,
      ha1.mono (le_max_left _ _) hr (min_le_left _ _), fun k hk Ω ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact (hale k (Nat.lt_succ_iff.mp hlt) Ω).mono (le_max_left _ _) hr (min_le_left _ _)
    · exact (hMb Ω).mono (le_max_right _ _) hr (min_le_right _ _)

private lemma inner_mul_spatialProj_mul {σ : Type*} (A B : EndH σ) (X : Set (ℤ × ℤ))
    (j k : LatticeSite σ) :
    ⟪siteBasis j, ((A * spatialProj X * B : EndH σ) (siteBasis k))⟫_ℂ =
      ∑' p : LatticeSite σ, @ite _ (p.1 ∈ X) (Classical.propDecidable _)
        (⟪siteBasis j, A (siteBasis p)⟫_ℂ * ⟪siteBasis p, B (siteBasis k)⟫_ℂ) 0 := by
  let f : SingleParticleHilbert σ →L[ℂ] ℂ := (innerSL ℂ (siteBasis j)).comp (A * spatialProj X)
  rw [show ⟪siteBasis j, ((A * spatialProj X * B : EndH σ) (siteBasis k))⟫_ℂ =
      f (B (siteBasis k)) by simp [f, ContinuousLinearMap.mul_def],
    ← (((siteHilbertBasis σ).hasSum_repr (B (siteBasis k))).map f f.continuous).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [f, Function.comp_apply, map_smul, smul_eq_mul, (siteHilbertBasis σ).repr_apply_apply,
    siteHilbertBasis_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.mul_def, spatialProj_siteBasis X p]
  split_ifs <;> simp [mul_comm]

private lemma inner_four_spatialProj {σ : Type*} (A₁ A₂ A₃ A₄ A₅ : EndH σ)
    (X₁ X₂ X₃ X₄ : Set (ℤ × ℤ)) (j k : LatticeSite σ) :
    ⟪siteBasis j, ((A₁ * spatialProj X₁ * A₂ * spatialProj X₂ * A₃ * spatialProj X₃ *
        A₄ * spatialProj X₄ * A₅ : EndH σ) (siteBasis k))⟫_ℂ =
      ∑' p₁ : LatticeSite σ, ∑' p₂ : LatticeSite σ, ∑' p₃ : LatticeSite σ,
        ∑' p₄ : LatticeSite σ,
          @ite _ (p₁.1 ∈ X₁ ∧ p₂.1 ∈ X₂ ∧ p₃.1 ∈ X₃ ∧ p₄.1 ∈ X₄) (Classical.propDecidable _)
            (⟪siteBasis j, A₁ (siteBasis p₁)⟫_ℂ * ⟪siteBasis p₁, A₂ (siteBasis p₂)⟫_ℂ *
              ⟪siteBasis p₂, A₃ (siteBasis p₃)⟫_ℂ * ⟪siteBasis p₃, A₄ (siteBasis p₄)⟫_ℂ *
              ⟪siteBasis p₄, A₅ (siteBasis k)⟫_ℂ) 0 := by
  rw [show (A₁ * spatialProj X₁ * A₂ * spatialProj X₂ * A₃ * spatialProj X₃ * A₄ *
      spatialProj X₄ * A₅ : EndH σ) = A₁ * spatialProj X₁ * (A₂ * spatialProj X₂ *
        (A₃ * spatialProj X₃ * (A₄ * spatialProj X₄ * A₅))) by simp only [mul_assoc],
    inner_mul_spatialProj_mul]
  refine tsum_congr fun p₁ ↦ ?_
  by_cases h₁ : p₁.1 ∈ X₁ <;> [simp only [h₁, ↓reduceIte]; simp [h₁]]
  rw [inner_mul_spatialProj_mul, ← tsum_mul_left]; refine tsum_congr fun p₂ ↦ ?_
  by_cases h₂ : p₂.1 ∈ X₂ <;> [simp only [h₂, ↓reduceIte]; simp [h₂]]
  rw [inner_mul_spatialProj_mul, ← mul_assoc, ← tsum_mul_left]; refine tsum_congr fun p₃ ↦ ?_
  by_cases h₃ : p₃.1 ∈ X₃ <;> [simp only [h₃, ↓reduceIte]; simp [h₃]]
  rw [inner_mul_spatialProj_mul, ← mul_assoc, ← tsum_mul_left]; refine tsum_congr fun p₄ ↦ ?_
  by_cases h₄ : p₄.1 ∈ X₄ <;> [simp only [h₁, h₂, h₃, h₄, and_self, ↓reduceIte]; simp [h₄]]; ring

private lemma norm_tsum_exp_le {σ : Type*} {r' : ℝ} (C : ℝ)
    (hZ : Summable fun p : LatticeSite σ ↦ Real.exp (-r' * latNorm p.1))
    {f : LatticeSite σ → ℂ} (hf : ∀ p, ‖f p‖ ≤ C * Real.exp (-r' * latNorm p.1)) :
    ‖∑' p, f p‖ ≤ C * ∑' p : LatticeSite σ, Real.exp (-r' * latNorm p.1) :=
  have h : Summable fun x ↦ ‖f x‖ := (hZ.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf
  ((norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum hf (hZ.mul_left C))).trans_eq tsum_mul_left

private abbrev sepExpRate (c₀ r : ℝ) : ℝ := r * (min (c₀ / 2) 1 / 2)

private abbrev sepExpConst (σ : Type*) (M c₀ r : ℝ) : ℝ :=
  M ^ 5 * (∑' l : LatticeSite σ, Real.exp (-sepExpRate c₀ r * latNorm l.1)) ^ 5

private abbrev tcBound {σ : Type*} (T : EndH σ) (B : ℝ) : Prop :=
  IsTraceClassOp T ∧ ‖T.operatorTrace‖ ≤ B

private abbrev TripleSep (c : ℝ) (U V W : Set (ℤ × ℤ)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, ∀ w ∈ W,
    c * (latNorm u + latNorm v + latNorm w) ≤ latDist u v + latDist v w + latDist w u

private abbrev Path4Sep (c₀ : ℝ) (X₁ X₂ X₃ X₄ : Set (ℤ × ℤ)) : Prop :=
  ∀ p₁ ∈ X₁, ∀ p₂ ∈ X₂, ∀ p₃ ∈ X₃, ∀ p₄ ∈ X₄,
    c₀ * (latNorm p₁ + latNorm p₂ + latNorm p₃ + latNorm p₄) ≤
      latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄

private lemma four_sep_path_bound {M r c₀ R : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hc₀ : 0 < c₀)
    {j k p₁ p₂ p₃ p₄ : ℤ × ℤ}
    (hnorm : c₀ * (latNorm p₁ + latNorm p₂ + latNorm p₃ + latNorm p₄) ≤
      latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄)
    (hR : R ≤ latNorm p₁ + latNorm p₂ + latNorm p₃ + latNorm p₄) :
    M * Real.exp (-r * latDist j p₁) * (M * Real.exp (-r * latDist p₁ p₂)) *
      (M * Real.exp (-r * latDist p₂ p₃)) * (M * Real.exp (-r * latDist p₃ p₄)) *
      (M * Real.exp (-r * latDist p₄ k)) ≤
    (M ^ 5 * Real.exp (-sepExpRate c₀ r * (latNorm j + latNorm k + R))) *
      (Real.exp (-sepExpRate c₀ r * latNorm p₁) * Real.exp (-sepExpRate c₀ r * latNorm p₂) *
        Real.exp (-sepExpRate c₀ r * latNorm p₃) * Real.exp (-sepExpRate c₀ r * latNorm p₄)) := by
  set α := min (c₀ / 2) 1; set r' := sepExpRate c₀ r
  have := lt_min (half_pos hc₀) zero_lt_one; have := min_le_right (c₀ / 2) 1
  have : 2 * α ≤ c₀ := by dsimp only [α]; linarith [min_le_left (c₀ / 2) 1]
  have := by simpa [latDist_zero_left, latDist_comm p₁ j] using latDist_triangle (0, 0) p₁ j
  have := by simpa [latDist_zero_left] using latDist_triangle (0, 0) p₄ k
  have h0 : (α / 2) * (latNorm j + latNorm k + R + latNorm p₁ + latNorm p₂ + latNorm p₃ +
      latNorm p₄) ≤ latDist j p₁ + latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄ +
      latDist p₄ k := by
    nlinarith [latNorm_nonneg p₁, latNorm_nonneg p₂, latNorm_nonneg p₃, latNorm_nonneg p₄,
      latDist_nonneg j p₁, latDist_nonneg p₄ k, latNorm_nonneg j, latNorm_nonneg k]
  have h2 := mul_le_mul_of_nonneg_left h0 hr.le; dsimp only [r', sepExpRate, α] at h2 ⊢
  have hexp : M ^ 5 * Real.exp (-r * latDist j p₁ + -r * latDist p₁ p₂ + -r * latDist p₂ p₃ +
        -r * latDist p₃ p₄ + -r * latDist p₄ k) ≤ M ^ 5 * Real.exp (-r' * (latNorm j +
        latNorm k + R) + -r' * latNorm p₁ + -r' * latNorm p₂ + -r' * latNorm p₃ +
        -r' * latNorm p₄) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by dsimp only [r', sepExpRate]; linarith)) (pow_nonneg hM 5)
  simp only [Real.exp_add] at hexp; exact (le_of_eq (by ring)).trans (hexp.trans_eq (by ring))

private lemma isTraceClassOp_four_spatialProj_sep_exp_bound {σ : Type*} [Finite σ]
    {M r c₀ R : ℝ} (hc₀ : 0 < c₀) {A₁ A₂ A₃ A₄ A₅ : EndH σ}
    (h₁ : HasExpDecayAt M r A₁) (h₂ : HasExpDecayAt M r A₂)
    (h₃ : HasExpDecayAt M r A₃) (h₄ : HasExpDecayAt M r A₄)
    (h₅ : HasExpDecayAt M r A₅) {X₁ X₂ X₃ X₄ : Set (ℤ × ℤ)} (hnorm : Path4Sep c₀ X₁ X₂ X₃ X₄)
    (hR : ∀ p₁ ∈ X₁, ∀ p₂ ∈ X₂, ∀ p₃ ∈ X₃, ∀ p₄ ∈ X₄,
      R ≤ latNorm p₁ + latNorm p₂ + latNorm p₃ + latNorm p₄) :
    tcBound (A₁ * spatialProj X₁ * A₂ * spatialProj X₂ * A₃ * spatialProj X₃ *
      A₄ * spatialProj X₄ * A₅) (sepExpConst σ M c₀ r * Real.exp (-sepExpRate c₀ r * R)) := by
  have hM := h₁.1; have hr := h₁.2.1; set r' := sepExpRate c₀ r
  have hr' : 0 < r' := mul_pos hr (half_pos (lt_min (half_pos hc₀) zero_lt_one))
  have hZ'_sum := summable_exp_neg_latNorm_site (σ := σ) hr'
  set Z' := ∑' l : LatticeSite σ, Real.exp (-r' * latNorm l.1)
  let e (p : LatticeSite σ) : ℝ := Real.exp (-r' * latNorm p.1)
  let T : EndH σ :=
    A₁ * spatialProj X₁ * A₂ * spatialProj X₂ * A₃ * spatialProj X₃ * A₄ * spatialProj X₄ * A₅
  have hmat (j k : LatticeSite σ) : ‖⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ ≤
      (M ^ 5 * Z' ^ 4 * Real.exp (-r' * R)) * Real.exp (-r' * (latNorm j.1 + latNorm k.1)) := by
    set C₀ := M ^ 5 * Real.exp (-r' * (latNorm j.1 + latNorm k.1 + R))
    have hf_le (p₁ p₂ p₃ p₄ : LatticeSite σ) :
        ‖@ite _ (p₁.1 ∈ X₁ ∧ p₂.1 ∈ X₂ ∧ p₃.1 ∈ X₃ ∧ p₄.1 ∈ X₄) (Classical.propDecidable _)
          (⟪siteBasis j, A₁ (siteBasis p₁)⟫_ℂ * ⟪siteBasis p₁, A₂ (siteBasis p₂)⟫_ℂ *
            ⟪siteBasis p₂, A₃ (siteBasis p₃)⟫_ℂ * ⟪siteBasis p₃, A₄ (siteBasis p₄)⟫_ℂ *
            ⟪siteBasis p₄, A₅ (siteBasis k)⟫_ℂ) 0‖ ≤ C₀ * (e p₁ * e p₂ * e p₃ * e p₄) := by
      split_ifs with hp
      · simp only [norm_mul]
        exact (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (h₁.2.2 j p₁) (h₂.2.2 p₁ p₂)
          (norm_nonneg _) (by positivity)) (h₃.2.2 p₂ p₃) (norm_nonneg _) (by positivity))
          (h₄.2.2 p₃ p₄) (norm_nonneg _) (by positivity)) (h₅.2.2 p₄ k) (norm_nonneg _)
          (by positivity)).trans (four_sep_path_bound hM hr hc₀
            (hnorm p₁.1 hp.1 p₂.1 hp.2.1 p₃.1 hp.2.2.1 p₄.1 hp.2.2.2)
            (hR p₁.1 hp.1 p₂.1 hp.2.1 p₃.1 hp.2.2.1 p₄.1 hp.2.2.2))
      · rw [norm_zero]; positivity
    dsimp only [T]; rw [inner_four_spatialProj]
    refine (norm_tsum_exp_le (C₀ * Z' ^ 3) hZ'_sum fun p₁ ↦ (norm_tsum_exp_le
      (C₀ * e p₁ * Z' ^ 2) hZ'_sum fun p₂ ↦ (norm_tsum_exp_le (C₀ * e p₁ * e p₂ * Z') hZ'_sum
      fun p₃ ↦ (norm_tsum_exp_le (C₀ * e p₁ * e p₂ * e p₃) hZ'_sum fun p₄ ↦
        (hf_le p₁ p₂ p₃ p₄).trans_eq (by ring)).trans_eq (by dsimp only [Z']; ring)).trans_eq
        (by dsimp only [Z']; ring)).trans_eq (by dsimp only [Z']; ring)).trans_eq ?_
    dsimp only [C₀, Z']; rw [show -r' * (latNorm j.1 + latNorm k.1 + R) =
      -r' * R + -r' * (latNorm j.1 + latNorm k.1) by ring, Real.exp_add]; ring
  have htc : IsTraceClassOp T := isTraceClassOp_of_matrix_exp_decay
    (M := M ^ 5 * Z' ^ 4 * Real.exp (-r' * R)) hr' hmat
  refine ⟨htc, ?_⟩; rw [operatorTrace_eq_tsum_siteBasis htc]
  refine (norm_tsum_exp_le _ hZ'_sum fun j ↦ (hmat j j).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [latNorm_nonneg j.1])) (by positivity))).trans_eq ?_
  dsimp only [Z', sepExpConst]; ring

private lemma path4_dist_bounds (p₁ p₂ p₃ p₄ : ℤ × ℤ) :
    let dmid := latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄
    latDist p₁ p₂ ≤ dmid ∧ latDist p₁ p₃ ≤ dmid ∧ latDist p₁ p₄ ≤ dmid ∧
      latDist p₂ p₃ ≤ dmid ∧ latDist p₂ p₄ ≤ dmid ∧ latDist p₃ p₄ ≤ dmid := by
  have := latDist_nonneg p₁ p₂; have := latDist_nonneg p₂ p₃; have := latDist_nonneg p₃ p₄
  have := latDist_triangle p₁ p₂ p₃; have := latDist_triangle p₂ p₃ p₄
  have := latDist_triangle p₁ p₃ p₄
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma four_norm_sep_of_triple {c : ℝ} (hc : 0 < c) {u v w z p₁ p₂ p₃ p₄ : ℤ × ℤ}
    (htriple : c * (latNorm u + latNorm v + latNorm w) ≤
      latDist u v + latDist v w + latDist w u)
    (hsum : latNorm p₁ + latNorm p₂ + latNorm p₃ + latNorm p₄ =
      latNorm u + latNorm v + latNorm w + latNorm z)
    (huv : latDist u v ≤ latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄)
    (hvw : latDist v w ≤ latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄)
    (hwu : latDist w u ≤ latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄)
    (hz : latDist u z ≤ latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄ ∨
          latDist v z ≤ latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄ ∨
          latDist w z ≤ latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄) :
    min (c / 8) (1 / 4) * (latNorm p₁ + latNorm p₂ + latNorm p₃ + latNorm p₄) ≤
      latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄ := by
  set dmid := latDist p₁ p₂ + latDist p₂ p₃ + latDist p₃ p₄; set c₀ := min (c / 8) (1 / 4)
  have hzu : latNorm z ≤ latNorm u + latNorm v + latNorm w + dmid := by
    rcases hz with h | h | h
    · linarith [latDist_triangle (0, 0) u z, latDist_zero_left u, latDist_zero_left z,
        latNorm_nonneg v, latNorm_nonneg w]
    · linarith [latDist_triangle (0, 0) v z, latDist_zero_left v, latDist_zero_left z,
        latNorm_nonneg u, latNorm_nonneg w]
    · linarith [latDist_triangle (0, 0) w z, latDist_zero_left w, latDist_zero_left z,
        latNorm_nonneg u, latNorm_nonneg v]
  have : 0 ≤ c₀ := le_min (by positivity) (by norm_num)
  have : 0 ≤ dmid := by
    linarith [latDist_nonneg p₁ p₂, latDist_nonneg p₂ p₃, latDist_nonneg p₃ p₄]
  rw [hsum]; nlinarith [latNorm_nonneg u, latNorm_nonneg v, latNorm_nonneg w,
    min_le_left (c / 8) (1 / 4), min_le_right (c / 8) (1 / 4)]

private lemma hnorm_123 {c : ℝ} (hc : 0 < c) {U V W X₁ X₂ X₃ X₄ : Set (ℤ × ℤ)}
    (h₁ : X₁ ⊆ U) (h₂ : X₂ ⊆ V) (h₃ : X₃ ⊆ W) (hsep : TripleSep c U V W) :
    Path4Sep (min (c / 8) (1 / 4)) X₁ X₂ X₃ X₄ :=
  fun p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ _ ↦ let hb := path4_dist_bounds p₁ p₂ p₃ p₄
  four_norm_sep_of_triple hc (hsep p₁ (h₁ hp₁) p₂ (h₂ hp₂) p₃ (h₃ hp₃)) rfl
    hb.1 hb.2.2.2.1 (by rw [latDist_comm]; exact hb.2.1) (Or.inr (Or.inr hb.2.2.2.2.2))

private lemma isTraceClassOp_three_sector_product {σ : Type*} [Finite σ]
    {c : ℝ} (hc : 0 < c) {X₁ X₂ X₃ : Set (ℤ × ℤ)} (hsep : TripleSep c X₁ X₂ X₃)
    {A₁ A₂ A₃ A₄ : EndH σ} (h₁ : HasExpDecay A₁) (h₂ : HasExpDecay A₂)
    (h₃ : HasExpDecay A₃) (h₄ : HasExpDecay A₄) :
    IsTraceClassOp (A₁ * spatialProj X₁ * A₂ * spatialProj X₂ * A₃ * spatialProj X₃ * A₄) := by
  rw [hasExpDecay_def] at h₁ h₂ h₃ h₄
  obtain ⟨M₁, r₁, hM₁, hr₁, d₁⟩ := h₁; obtain ⟨M₂, r₂, hM₂, hr₂, d₂⟩ := h₂
  obtain ⟨M₃, r₃, hM₃, hr₃, d₃⟩ := h₃; obtain ⟨M₄, r₄, hM₄, hr₄, d₄⟩ := h₄
  set M := max 1 (max M₁ (max M₂ (max M₃ M₄))); set r := min 1 (min r₁ (min r₂ (min r₃ r₄)))
  have hr : 0 < r := lt_min zero_lt_one (lt_min hr₁ (lt_min hr₂ (lt_min hr₃ hr₄)))
  have hmk {A : EndH σ} {Ma ra} (hMa : 0 ≤ Ma) (hra : 0 < ra) (hm : Ma ≤ M) (hlr : r ≤ ra)
      (dA : ∀ j k, ‖⟪siteBasis j, A (siteBasis k)⟫_ℂ‖ ≤ Ma * Real.exp (-ra * latDist j.1 k.1)) :=
    HasExpDecayAt.mono ⟨hMa, hra, dA⟩ hm hr hlr
  rw [show A₁ * spatialProj X₁ * A₂ * spatialProj X₂ * A₃ * spatialProj X₃ * A₄ =
      A₁ * spatialProj X₁ * A₂ * spatialProj X₂ * A₃ * spatialProj X₃ *
        1 * spatialProj Set.univ * A₄ by rw [spatialProj_univ, mul_one, mul_one]]
  refine (isTraceClassOp_four_spatialProj_sep_exp_bound (c₀ := min (c / 8) (1 / 4)) (R := 0)
      (lt_min (by positivity) (by norm_num)) (hmk hM₁ hr₁ (by simp [M]) (by simp [r]) d₁)
      (hmk hM₂ hr₂ (by simp [M]) (by simp [r]) d₂) (hmk hM₃ hr₃ (by simp [M]) (by simp [r]) d₃)
      ((hasExpDecayAt_one (σ := σ)).mono (le_max_left _ _) hr (min_le_left _ _))
      (hmk hM₄ hr₄ (by simp [M]) (by simp [r]) d₄) (hnorm_123 hc .rfl .rfl .rfl hsep)
      fun p₁ _ p₂ _ p₃ _ p₄ _ ↦ by
        linarith [latNorm_nonneg p₁, latNorm_nonneg p₂, latNorm_nonneg p₃, latNorm_nonneg p₄]).1

private lemma sep_cyc {c : ℝ} {U V W : Set (ℤ × ℤ)} (h : TripleSep c U V W) : TripleSep c V W U :=
  fun _ hv _ hw _ hu ↦ by linarith [h _ hu _ hv _ hw]

private lemma sep_rev {c : ℝ} {U V W : Set (ℤ × ℤ)} (h : TripleSep c U V W) : TripleSep c W V U :=
  fun w hw v hv u hu ↦ by have := h u hu v hv w hw; rw [latDist_comm u v, latDist_comm v w,
    latDist_comm w u] at this; linarith

/-- Reflection antisymmetry for $\alpha_3$:
$\alpha_3(S^{\mathrm{reflect}}; a, b) = -\alpha_3(S; b, a)$. -/
theorem alphaThree_reflect {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (a b : ℕ) :
    alphaThree P S.reflect a b = -alphaThree P S b a := by
  rw [alphaThree_def P S.reflect a b, alphaThree_def P S b a]
  simp only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
  rw [← neg_sub, ContinuousLinearMap.operatorTrace_neg]; ring

/-- Infinite-plane limit operator $K_\infty(P, S, m, n)$ appearing in Step 3 of Appendix C
(Eq. C.5):
$(P(1-C))^{m-1} P B ((P(1-A))^n - (PB)^n) P A P -
P A ((P(1-A))^n - (PB)^n) P B (P(1-C))^{m-1} P$. -/
def restrictedInfOp {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (m n : ℕ) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  let A : EndH σ := spatialProj S.A
  let B : EndH σ := spatialProj S.B
  let C : EndH σ := spatialProj S.C
  (P.op * (1 - C)) ^ (m - 1) * (P.op * B) * ((P.op * (1 - A)) ^ n - (P.op * B) ^ n) *
      (P.op * A * P.op) -
    (P.op * A) * ((P.op * (1 - A)) ^ n - (P.op * B) ^ n) * (P.op * B) *
      (P.op * (1 - C)) ^ (m - 1) * P.op

theorem restrictedInfOp_def {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (m n : ℕ) :
    restrictedInfOp P S m n =
      (P.op * (1 - spatialProj S.C)) ^ (m - 1) * (P.op * spatialProj S.B) *
          ((P.op * (1 - spatialProj S.A)) ^ n - (P.op * spatialProj S.B) ^ n) *
          (P.op * spatialProj S.A * P.op) -
        (P.op * spatialProj S.A) *
          ((P.op * (1 - spatialProj S.A)) ^ n - (P.op * spatialProj S.B) ^ n) *
          (P.op * spatialProj S.B) * (P.op * (1 - spatialProj S.C)) ^ (m - 1) * P.op := by
  rw [restrictedInfOp]

private lemma P_mul_one_sub_pow_mul_P {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (U : EndH σ) (k : ℕ) :
    (P.op * (1 - U)) ^ k * P.op = (1 - P.op * U * P.op) ^ k * P.op ∧
      (P.op * (1 - U)) ^ k * P.op = P.op * (1 - P.op * U * P.op) ^ k := by
  have hP : P.op * (1 - P.op * U * P.op) = P.op - P.op * U * P.op := by
    rw [mul_sub, mul_one, ← mul_assoc, ← mul_assoc, P.isIdempotent]
  have hcomm : Commute P.op (1 - P.op * U * P.op) := by
    rw [Commute, SemiconjBy, hP, sub_mul, one_mul, mul_assoc (P.op * U) P.op P.op, P.isIdempotent]
  suffices h : (P.op * (1 - U)) ^ k * P.op = P.op * (1 - P.op * U * P.op) ^ k from
    ⟨h.trans (hcomm.pow_right k).eq, h⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, show (P.op * (1 - U)) * P.op = P.op - P.op * U *
      P.op by rw [mul_sub, mul_one, sub_mul, P.isIdempotent], ← hP, mul_assoc, ← pow_succ']

private lemma one_sub_pow_eq_sum {σ : Type*} (X : EndH σ) (k : ℕ) :
    (1 - X) ^ k = ∑ i ∈ Finset.range (k + 1), ((-1 : ℂ) ^ i * (k.choose i : ℂ)) • X ^ i := by
  rw [sub_eq_add_neg, add_comm, (Commute.one_right (-X)).add_pow' k,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m p ↦ k.choose m • ((-X) ^ m * (1 : EndH σ) ^ p))]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [one_pow, mul_one, show -X = (-1 : ℂ) • X from (neg_one_smul ℂ X).symm, smul_pow,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]

private lemma P_mul_spatialProj_pow_mul_P {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (U : EndH σ) (k : ℕ) : (P.op * U) ^ (k + 1) * P.op = (P.op * U * P.op) ^ (k + 1) := by
  induction k with
  | zero => simp [mul_assoc]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← show P.op * (P.op * U * P.op) ^ (k + 1) =
      (P.op * U * P.op) ^ (k + 1) by rw [pow_succ']; simp only [← mul_assoc, P.isIdempotent],
      ← mul_assoc (P.op * U), ← pow_succ']

/-- **Appendix C, Step 4 operator expansion (Eqs. C.6–C.7)**:
Exact algebraic expansion of `restrictedInfOp P S m n` into the double and single finite sums of
triple-sector and two-sector commutator terms. -/
theorem restrictedInf_expand {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) :
    let PA := P.op * spatialProj S.A * P.op
    let PB := P.op * spatialProj S.B * P.op
    let PC := P.op * spatialProj S.C * P.op
    restrictedInfOp P S m n =
      (∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (m' + n') * ((m - 1).choose m' : ℂ) * (n.choose n' : ℂ)) •
          (PC ^ m' * PB * PA ^ (n' + 1) - PA ^ (n' + 1) * PB * PC ^ m')) -
      (∑ m' ∈ Finset.range m,
        ((-1 : ℂ) ^ m' * ((m - 1).choose m' : ℂ)) •
          (PC ^ m' * PB ^ (n + 1) * PA - PA * PB ^ (n + 1) * PC ^ m')) := by
  intro PA PB PC; have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  let A : EndH σ := spatialProj S.A; let B : EndH σ := spatialProj S.B
  let C : EndH σ := spatialProj S.C
  let LC := (P.op * (1 - C)) ^ (m - 1); let LA := (P.op * (1 - A)) ^ n
  have hPowL (U : EndH σ) (k : ℕ) : (P.op * (1 - U)) ^ k * P.op = ∑ i ∈ Finset.range (k + 1),
      ((-1 : ℂ) ^ i * (k.choose i : ℂ)) • ((P.op * U * P.op) ^ i * P.op) := by
    rw [(P_mul_one_sub_pow_mul_P P U k).1, one_sub_pow_eq_sum _ k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_mul_assoc _ _ _
  have hC_l : LC * P.op = ∑ m' ∈ Finset.range m,
      ((-1 : ℂ) ^ m' * ((m - 1).choose m' : ℂ)) • (PC ^ m' * P.op) := by
    simpa only [hm_eq] using hPowL C (m - 1)
  have hC_r : LC * P.op = ∑ m' ∈ Finset.range m,
      ((-1 : ℂ) ^ m' * ((m - 1).choose m' : ℂ)) • (P.op * PC ^ m') := by
    rw [(P_mul_one_sub_pow_mul_P P C (m - 1)).2, one_sub_pow_eq_sum PC (m - 1), hm_eq,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm _ _ _
  have hP_PU (U : EndH σ) (k : ℕ) : P.op * (P.op * U * P.op) ^ (k + 1) =
      (P.op * U * P.op) ^ (k + 1) := by rw [pow_succ']; simp only [← mul_assoc, P.isIdempotent]
  have hPU_P (U : EndH σ) (k : ℕ) : (P.op * U * P.op) ^ (k + 1) * P.op =
      (P.op * U * P.op) ^ (k + 1) := by
    rw [pow_succ, mul_assoc ((P.op * U * P.op) ^ k), mul_assoc (P.op * U), P.isIdempotent]
  have hPA_comm (k : ℕ) : PA ^ k * P.op = P.op * PA ^ k := by
    cases k <;> [simp; rw [hPU_P A _, hP_PU A _]]
  have hP_A : P.op * A * P.op = P.op * PA := by
    dsimp only [PA]; rw [← mul_assoc, ← mul_assoc, P.isIdempotent]
  have hterm1_A : LC * (P.op * B) * LA * (P.op * A * P.op) =
      ∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (m' + n') * ((m - 1).choose m' : ℂ) * (n.choose n' : ℂ)) •
          (PC ^ m' * PB * PA ^ (n' + 1)) := by
    rw [show LC * (P.op * B) * LA * (P.op * A * P.op) = (LC * P.op) * B * ((LA * P.op) * PA) by
        rw [hP_A]; simp only [mul_assoc], hC_l, hPowL A n]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun n' _ ↦ by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1
        · rw [pow_add]; ring
        · rw [show P.op * A * P.op = PA from rfl, hPA_comm n', pow_succ PA n']
          dsimp only [PB, B]; simp only [mul_assoc]
  have hterm2_A : (P.op * A) * LA * (P.op * B) * LC * P.op =
      ∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (m' + n') * ((m - 1).choose m' : ℂ) * (n.choose n' : ℂ)) •
          (PA ^ (n' + 1) * PB * PC ^ m') := by
    rw [show (P.op * A) * LA * (P.op * B) * LC * P.op = (P.op * A * (LA * P.op)) * B * (LC * P.op)
        by simp only [mul_assoc], hPowL A n, hC_r]
    simp_rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun n' _ ↦ by
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul]; congr 1
        · rw [pow_add]; ring
        · rw [show P.op * A * P.op = PA from rfl, hPA_comm n',
            ← mul_assoc (P.op * A) P.op (PA ^ n'), show P.op * A * P.op = PA from rfl,
            ← pow_succ' PA n']
          conv_lhs => rw [← show PA ^ (n' + 1) * P.op = PA ^ (n' + 1) from hPU_P A n']
          dsimp only [PB, B]; simp only [mul_assoc]
  have hterm1_B : LC * (P.op * B) * (P.op * B) ^ n * (P.op * A * P.op) =
      ∑ m' ∈ Finset.range m,
        ((-1 : ℂ) ^ m' * ((m - 1).choose m' : ℂ)) • (PC ^ m' * PB ^ (n + 1) * PA) := by
    rw [show LC * (P.op * B) * (P.op * B) ^ n * (P.op * A * P.op) =
        (LC * P.op) * (B * ((P.op * B) ^ n * P.op) * PA) by rw [hP_A]; simp only [mul_assoc],
      hC_l, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m' _ ↦ by
      rw [smul_mul_assoc, show PC ^ m' * P.op * (B * ((P.op * B) ^ n * P.op) * PA) =
        PC ^ m' * ((P.op * B) ^ (n + 1) * P.op) * PA by rw [pow_succ']; simp only [mul_assoc],
        P_mul_spatialProj_pow_mul_P P B n]
  have hterm2_B : (P.op * A) * (P.op * B) ^ n * (P.op * B) * LC * P.op =
      ∑ m' ∈ Finset.range m,
        ((-1 : ℂ) ^ m' * ((m - 1).choose m' : ℂ)) • (PA * PB ^ (n + 1) * PC ^ m') := by
    have hP_LC : P.op * (LC * P.op) = LC * P.op := by
      rw [(P_mul_one_sub_pow_mul_P P C (m - 1)).2, ← mul_assoc, P.isIdempotent]
    rw [show (P.op * A) * (P.op * B) ^ n * (P.op * B) * LC * P.op =
        (P.op * A) * (((P.op * B) ^ (n + 1) * P.op) * (LC * P.op)) by
        rw [pow_succ (P.op * B) n]; simp only [mul_assoc, hP_LC],
      P_mul_spatialProj_pow_mul_P P B n, show (P.op * A) * ((P.op * B * P.op) ^ (n + 1) *
        (LC * P.op)) = PA * PB ^ (n + 1) * (LC * P.op) by
        conv_lhs => rw [← hP_PU B n]
        dsimp only [PA, PB, A, B]; simp only [mul_assoc], hC_r, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_smul_comm]; congr 1; simp only [mul_assoc]
      rw [← mul_assoc (PB ^ _), show PB ^ (n + 1) * P.op = PB ^ (n + 1) from hPU_P B n]
  rw [restrictedInfOp_def]; change (LC * (P.op * B) * (LA - (P.op * B) ^ n) * (P.op * A * P.op) -
    (P.op * A) * (LA - (P.op * B) ^ n) * (P.op * B) * LC * P.op) = _
  rw [mul_sub (LC * (P.op * B)) LA _, sub_mul _ _ (P.op * A * P.op), mul_sub (P.op * A) LA _,
    sub_mul _ _ (P.op * B), sub_mul _ _ LC, sub_mul _ _ P.op, sub_sub_sub_comm, hterm1_A,
    hterm2_A, hterm1_B, hterm2_B]; simp only [← Finset.sum_sub_distrib, ← smul_sub]

private lemma isTraceClassOp_sum {σ ι : Type*} (s : Finset ι) (f : ι → EndH σ)
    (hf : ∀ i ∈ s, IsTraceClassOp (f i)) : IsTraceClassOp (∑ i ∈ s, f i) := by
  rw [isTraceClassOp_def]
  exact Submodule.sum_mem _ fun i hi ↦ by simpa only [isTraceClassOp_def] using hf i hi

private lemma isTraceClassOp_doubleSum_term {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (m' n' : ℕ) :
    IsTraceClassOp ((P.op * spatialProj S.C * P.op) ^ m' * (P.op * spatialProj S.B * P.op) *
        (P.op * spatialProj S.A * P.op) ^ (n' + 1) -
      (P.op * spatialProj S.A * P.op) ^ (n' + 1) * (P.op * spatialProj S.B * P.op) *
        (P.op * spatialProj S.C * P.op) ^ m') := by
  cases m' with
  | zero =>
    rw [pow_zero, one_mul, mul_one, ← neg_sub ((P.op * spatialProj S.A * P.op) ^ (n' + 1) * _)]
    simpa only [pow_one] using (isTraceClassOp_comm_sector_pow P S (n' + 1) 1).neg
  | succ m' =>
    have h1 := isTraceClassOp_triple_sector_pow P S.reflect (Nat.succ_pos m') (Nat.succ_pos n')
    simp only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      at h1
    exact h1.sub (isTraceClassOp_triple_sector_pow P S (Nat.succ_pos n') (Nat.succ_pos m'))

private lemma hasExpDecay_sector_pow {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (U : Set (ℤ × ℤ)) (k : ℕ) : HasExpDecay ((P.op * spatialProj U * P.op) ^ k) :=
  (((hasExpDecay_gappedProjector P).mul (hasExpDecay_spatialProj U)).mul
    (hasExpDecay_gappedProjector P)).pow k

private lemma hasExpDecay_one {σ : Type*} : HasExpDecay (1 : EndH σ) := by
  rw [← spatialProj_univ]; exact hasExpDecay_spatialProj Set.univ

private lemma isTraceClassOp_singleSum_lhs {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (n m' : ℕ) :
    IsTraceClassOp ((P.op * spatialProj S.C * P.op) ^ (m' + 1) *
      (P.op * spatialProj S.B * P.op) ^ (n + 1) * (P.op * spatialProj S.A * P.op)) := by
  have hP := hasExpDecay_gappedProjector P
  rw [show (P.op * spatialProj S.C * P.op) ^ (m' + 1) *
      (P.op * spatialProj S.B * P.op) ^ (n + 1) * (P.op * spatialProj S.A * P.op) =
      P.op * spatialProj S.C * (P.op * (P.op * spatialProj S.C * P.op) ^ m' * P.op) *
      spatialProj S.B * (P.op * (P.op * spatialProj S.B * P.op) ^ n * P.op) *
      spatialProj S.A * P.op by rw [pow_succ', pow_succ']; simp only [mul_assoc]]
  exact isTraceClassOp_three_sector_product S.sepConst_pos (sep_rev S.triple_sep) hP
    ((hP.mul (hasExpDecay_sector_pow P S.C m')).mul hP)
    ((hP.mul (hasExpDecay_sector_pow P S.B n)).mul hP) hP

private lemma isTraceClassOp_singleSum_rhs {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (n m' : ℕ) :
    IsTraceClassOp ((P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) ^ (n + 1) *
      (P.op * spatialProj S.C * P.op) ^ (m' + 1)) := by
  have hP := hasExpDecay_gappedProjector P
  rw [show (P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) ^ (n + 1) *
      (P.op * spatialProj S.C * P.op) ^ (m' + 1) = P.op * spatialProj S.A * (P.op * P.op) *
      spatialProj S.B * (P.op * (P.op * spatialProj S.B * P.op) ^ n * P.op) * spatialProj S.C *
      (P.op * (P.op * spatialProj S.C * P.op) ^ m') by
      rw [pow_succ', pow_succ']; simp only [mul_assoc]]
  exact isTraceClassOp_three_sector_product S.sepConst_pos S.triple_sep hP (hP.mul hP)
    ((hP.mul (hasExpDecay_sector_pow P S.B n)).mul hP) (hP.mul (hasExpDecay_sector_pow P S.C m'))

private lemma isTraceClassOp_singleSum_term {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (n m' : ℕ) :
    IsTraceClassOp ((P.op * spatialProj S.C * P.op) ^ m' *
        (P.op * spatialProj S.B * P.op) ^ (n + 1) * (P.op * spatialProj S.A * P.op) -
      (P.op * spatialProj S.A * P.op) * (P.op * spatialProj S.B * P.op) ^ (n + 1) *
        (P.op * spatialProj S.C * P.op) ^ m') := by
  cases m' <;> [
    (rw [pow_zero, one_mul, mul_one, ← neg_sub];
      simpa only [pow_one] using (isTraceClassOp_comm_sector_pow P S 1 (n + 1)).neg);
    exact (isTraceClassOp_singleSum_lhs P S n _).sub (isTraceClassOp_singleSum_rhs P S n _)]

private lemma operatorTrace_PC_pow_mul_comm_gen {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) (Y : EndH σ)
    (hTC : ∀ k j : ℕ,
      IsTraceClassOp (spatialProj S.C * P.op * ((P.op * spatialProj S.C * P.op) ^ k * Y *
        (P.op * spatialProj S.C * P.op) ^ j)) ∧
      IsTraceClassOp (((P.op * spatialProj S.C * P.op) ^ k * Y *
        (P.op * spatialProj S.C * P.op) ^ j) * P.op * spatialProj S.C)) :
    ∀ k j : ℕ, ((P.op * spatialProj S.C * P.op) ^ k *
        (Y * (P.op * spatialProj S.C * P.op) ^ j)).operatorTrace =
      (Y * (P.op * spatialProj S.C * P.op) ^ (j + k)).operatorTrace := by
  let PC := P.op * spatialProj S.C * P.op; intro k; induction k with
  | zero => intro j; simp
  | succ k ih =>
    intro j; rw [show PC ^ (k + 1) * (Y * PC ^ j) = PC * (PC ^ k * Y * PC ^ j) by
        rw [pow_succ']; simp only [mul_assoc],
      operatorTrace_P_spatialProj_P_mul_comm P S.C _ (hTC k j).1 (hTC k j).2,
      show (PC ^ k * Y * PC ^ j) * PC = PC ^ k * (Y * PC ^ (j + 1)) by
        rw [pow_succ]; simp only [mul_assoc], ih (j + 1), add_assoc, add_comm 1 k]

/-- Trace-class membership of `restrictedInfOp P S m n` for $m \ge 1$. -/
theorem restrictedInf_isTraceClass {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    IsTraceClassOp (restrictedInfOp P S m n) := by
  rw [restrictedInf_expand P S hm]
  exact (isTraceClassOp_sum _ _ fun _ _ ↦ isTraceClassOp_sum _ _ fun _ _ ↦
    (isTraceClassOp_doubleSum_term P S _ _).smul _).sub
    (isTraceClassOp_sum _ _ fun _ _ ↦ (isTraceClassOp_singleSum_term P S n _).smul _)

/-- **Appendix C, Step 4 trace evaluation (Eq. C.8)**:
Evaluates $(12\pi i) \, \mathrm{Tr}(K_\infty(P, S, m, n))$ as the finite double and single sum of
`alphaThree` and `alphaTwo` invariants. -/
theorem restrictedInf_trace_eq_alpha_sum {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (12 * Real.pi * Complex.I) * (restrictedInfOp P S m n).operatorTrace =
      (∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (m' + n') * ((m - 1).choose m' : ℂ) * (n.choose n' : ℂ)) *
          (if m' = 0 then -3 * alphaTwo P S (n' + 1) 1
           else alphaThree P S.reflect m' (n' + 1))) -
      (∑ m' ∈ Finset.range m,
        ((-1 : ℂ) ^ m' * ((m - 1).choose m' : ℂ)) *
          (if m' = 0 then -3 * alphaTwo P S 1 (n + 1)
           else alphaThree P S.rotate.rotate.reflect (n + 1) m')) := by
  let PA := P.op * spatialProj S.A * P.op; let PB := P.op * spatialProj S.B * P.op
  let PC := P.op * spatialProj S.C * P.op
  have htc_in (m' : ℕ) : IsTraceClassOp (∑ n' ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ (m' + n') * ((m - 1).choose m' : ℂ) * (n.choose n' : ℂ)) •
        (PC ^ m' * PB * PA ^ (n' + 1) - PA ^ (n' + 1) * PB * PC ^ m')) :=
    isTraceClassOp_sum _ _ fun n' _ ↦ (isTraceClassOp_doubleSum_term P S m' n').smul _
  have hval1 (m' n' : ℕ) : (12 * Real.pi * Complex.I) *
      (PC ^ m' * PB * PA ^ (n' + 1) - PA ^ (n' + 1) * PB * PC ^ m').operatorTrace =
      if m' = 0 then -3 * alphaTwo P S (n' + 1) 1 else alphaThree P S.reflect m' (n' + 1) := by
    cases m' <;> [simp only [↓reduceIte, pow_zero, one_mul, mul_one, alphaTwo_def, pow_one];
      (simp only [Nat.succ_ne_zero, ↓reduceIte, alphaThree_def, SectorPartition.reflect_A,
        SectorPartition.reflect_B, SectorPartition.reflect_C]; rfl)]
    rw [← neg_sub, ContinuousLinearMap.operatorTrace_neg]; ring
  have hval2 (m' : ℕ) : (12 * Real.pi * Complex.I) *
      (PC ^ m' * PB ^ (n + 1) * PA - PA * PB ^ (n + 1) * PC ^ m').operatorTrace =
      if m' = 0 then -3 * alphaTwo P S 1 (n + 1)
      else alphaThree P S.rotate.rotate.reflect (n + 1) m' := by
    cases m' with
    | zero =>
      simp only [↓reduceIte, pow_zero, one_mul, mul_one, alphaTwo_def, pow_one]
      rw [← neg_sub, ContinuousLinearMap.operatorTrace_neg]; ring
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, alphaThree_def, SectorPartition.reflect_A,
        SectorPartition.reflect_B, SectorPartition.reflect_C, SectorPartition.rotate_A,
        SectorPartition.rotate_B, SectorPartition.rotate_C]
      have hP := hasExpDecay_gappedProjector P; have hB := hasExpDecay_sector_pow P S.B n
      let hC := hasExpDecay_sector_pow P S.C
      have hCk (k : ℕ) := (hP.mul (hC k)).mul hP; have hCkp (k : ℕ) := (hC k).mul hP
      have hBm := (hP.mul hB).mul hP
      have hcyca : (PC ^ (m' + 1) * (PB ^ (n + 1) * PA)).operatorTrace =
          (PB ^ (n + 1) * PA * PC ^ (m' + 1)).operatorTrace := by
        simpa only [mul_one, pow_zero, zero_add, PA, PB, PC] using
          operatorTrace_PC_pow_mul_comm_gen P S (PB ^ (n + 1) * PA) (fun k j ↦ ⟨by
            rw [show spatialProj S.C * P.op * (PC ^ k * (PB ^ (n + 1) * PA) * PC ^ j) =
                1 * spatialProj S.C * (P.op * PC ^ k * P.op) * spatialProj S.B *
                  (P.op * PB ^ n * P.op) * spatialProj S.A * (P.op * PC ^ j) by
                rw [pow_succ' PB n]; dsimp only [PA, PB, PC]; simp only [mul_assoc, one_mul]]
            exact isTraceClassOp_three_sector_product S.sepConst_pos (sep_rev S.triple_sep)
              hasExpDecay_one (hCk k) hBm (hP.mul (hC j)), by
            rw [show (PC ^ k * (PB ^ (n + 1) * PA) * PC ^ j) * P.op * spatialProj S.C =
                (PC ^ k * P.op) * spatialProj S.B * (P.op * PB ^ n * P.op) * spatialProj S.A *
                  (P.op * PC ^ j * P.op) * spatialProj S.C * 1 by
                rw [pow_succ' PB n]; dsimp only [PA, PB, PC]; simp only [mul_assoc, mul_one]]
            exact isTraceClassOp_three_sector_product S.sepConst_pos
              (sep_cyc (sep_rev S.triple_sep)) (hCkp k) hBm (hCk j) hasExpDecay_one⟩)
              (m' + 1) 0
      have hcycb : (PA * PB ^ (n + 1) * PC ^ (m' + 1)).operatorTrace =
          (PC ^ (m' + 1) * PA * PB ^ (n + 1)).operatorTrace := by
        simpa only [mul_one, pow_zero, zero_add, mul_assoc, PA, PB, PC] using
          (operatorTrace_PC_pow_mul_comm_gen P S (PA * PB ^ (n + 1)) (fun k j ↦ ⟨by
            rw [show spatialProj S.C * P.op * (PC ^ k * (PA * PB ^ (n + 1)) * PC ^ j) =
                1 * spatialProj S.C * (P.op * PC ^ k * P.op) * spatialProj S.A * (P.op * P.op) *
                  spatialProj S.B * (P.op * PB ^ n * PC ^ j) by
                rw [pow_succ' PB n]; dsimp only [PA, PB, PC]; simp only [mul_assoc, one_mul]]
            exact isTraceClassOp_three_sector_product S.sepConst_pos
              (sep_cyc (sep_cyc S.triple_sep)) hasExpDecay_one (hCk k) (hP.mul hP)
              ((hP.mul hB).mul (hC j)), by
            rw [show (PC ^ k * (PA * PB ^ (n + 1)) * PC ^ j) * P.op * spatialProj S.C =
                (PC ^ k * P.op) * spatialProj S.A * (P.op * P.op) * spatialProj S.B *
                  (P.op * PB ^ n * PC ^ j * P.op) * spatialProj S.C * 1 by
                rw [pow_succ' PB n]; dsimp only [PA, PB, PC]; simp only [mul_assoc, mul_one]]
            exact isTraceClassOp_three_sector_product S.sepConst_pos S.triple_sep (hCkp k)
              (hP.mul hP) (((hP.mul hB).mul (hC j)).mul hP) hasExpDecay_one⟩) (m' + 1) 0).symm
      have htc_lhs := isTraceClassOp_triple_sector_pow P S.rotate.rotate.reflect
        (Nat.succ_pos n) (Nat.succ_pos m')
      have htc_rhs := isTraceClassOp_triple_sector_pow P S.rotate.rotate
        (Nat.succ_pos m') (Nat.succ_pos n)
      simp only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C,
        SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C]
        at htc_lhs htc_rhs; dsimp only [PA, PB, PC]
      rw [operatorTrace_sub (isTraceClassOp_singleSum_lhs P S n m')
          (isTraceClassOp_singleSum_rhs P S n m'), operatorTrace_sub htc_lhs htc_rhs]
      change 12 * Real.pi * Complex.I * ((PC ^ (m' + 1) * (PB ^ (n + 1) * PA)).operatorTrace -
          (PA * PB ^ (n + 1) * PC ^ (m' + 1)).operatorTrace) = _; rw [hcyca, hcycb]
  rw [restrictedInf_expand P S hm,
    operatorTrace_sub (isTraceClassOp_sum _ _ fun m' _ ↦ htc_in m')
      (isTraceClassOp_sum _ _ fun m' _ ↦ (isTraceClassOp_singleSum_term P S n m').smul _),
    operatorTrace_sum_of_mem_traceClass _ _ fun m' _ ↦ htc_in m',
    operatorTrace_sum_of_mem_traceClass _ _ fun m' _ ↦
      (isTraceClassOp_singleSum_term P S n m').smul _, mul_sub, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun m' _ ↦ ?_) (Finset.sum_congr rfl fun m' _ ↦
    by rw [operatorTrace_smul, ← mul_assoc, mul_comm (12 * Real.pi * Complex.I), mul_assoc,
      hval2])
  rw [operatorTrace_sum_of_mem_traceClass _ _ fun n' _ ↦
    (isTraceClassOp_doubleSum_term P S m' n').smul _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n' _ ↦ by
    rw [operatorTrace_smul, ← mul_assoc, mul_comm (12 * Real.pi * Complex.I), mul_assoc, hval1]

private lemma pow_sub_pow_eq_sum {α : Type*} [Ring α] (x y : α) (k : ℕ) :
    x ^ k - y ^ k = ∑ i ∈ Finset.range k, x ^ i * (x - y) * y ^ (k - 1 - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.succ_sub_one, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ i ∈ Finset.range k, x ^ i * (x - y) * y ^ (k - i) = (x ^ k - y ^ k) * y := by
      rw [ih, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := Finset.mem_range.mp hi
      rw [mul_assoc (x ^ i * (x - y)), ← pow_succ, show k - 1 - i + 1 = k - i by omega]
    rw [hsum, pow_succ, pow_succ, sub_mul, mul_sub, add_comm, sub_add_sub_cancel]

private lemma spatialProj_compl {σ : Type*} (U : Set (ℤ × ℤ)) :
    (1 : EndH σ) - spatialProj U = spatialProj Uᶜ := by
  rw [← spatialProj_univ, ← Set.union_compl_self U,
    spatialProj_union_of_disjoint disjoint_compl_right, add_sub_cancel_left]

private lemma sector_AB_eq_compl_C (S : SectorPartition) : S.A ∪ S.B = S.Cᶜ := by
  ext p; have hu : p ∈ S.A ∪ S.B ∪ S.C := by rw [S.union_eq_univ]; trivial
  have := Set.disjoint_left.mp S.disjoint_CA; have := Set.disjoint_left.mp S.disjoint_BC
  simp only [Set.mem_union, Set.mem_compl_iff] at hu ⊢; tauto

private lemma sector_BC_eq_compl_A (S : SectorPartition) : S.B ∪ S.C = S.Aᶜ := by
  simpa only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C]
    using sector_AB_eq_compl_C S.rotate

private lemma DiskTripartition.coe_AB {S : SectorPartition} {R : ℝ} (T : DiskTripartition S R) :
    ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) = S.Cᶜ ∩ diskSet R := by
  rw [Finset.coe_union, T.coe_A_R, T.coe_B_R, ← Set.union_inter_distrib_right,
    sector_AB_eq_compl_C]

private lemma DiskTripartition.coe_BC {S : SectorPartition} {R : ℝ} (T : DiskTripartition S R) :
    ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) = S.Aᶜ ∩ diskSet R := by
  rw [Finset.coe_union, T.coe_B_R, T.coe_C_R, ← Set.union_inter_distrib_right,
    sector_BC_eq_compl_A]

private lemma spatialProj_sub_inter {σ : Type*} (U V : Set (ℤ × ℤ)) :
    (spatialProj U : EndH σ) - spatialProj (U ∩ V) = spatialProj (U ∩ Vᶜ) := by
  nth_rw 1 [show U = U ∩ V ∪ U ∩ Vᶜ by
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]]
  rw [spatialProj_union_of_disjoint (disjoint_compl_right.mono inf_le_right inf_le_right),
    add_sub_cancel_left]

private lemma mem_compl_diskSet_ge {R : ℝ} {p : ℤ × ℤ} (hp : p ∈ (diskSet R)ᶜ) :
    R ≤ latNorm p := le_of_not_ge (by simpa [mem_diskSet_iff] using hp)

private lemma pow_mul_spatialProj_diff {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (U V : Set (ℤ × ℤ)) (k : ℕ) :
    powProj P U k - powProj P V k = ∑ i ∈ Finset.range k,
      powProj P U i * (spatialProj U - spatialProj V) * powProj P V (k - 1 - i) := by
  simp only [powProj]; rw [← sub_mul, pow_sub_pow_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_sub P.op]; simp only [mul_assoc]

private lemma hnorm_234 {c : ℝ} (hc : 0 < c) {U V W X₁ X₂ X₃ X₄ : Set (ℤ × ℤ)}
    (h₂ : X₂ ⊆ U) (h₃ : X₃ ⊆ V) (h₄ : X₄ ⊆ W) (hsep : TripleSep c U V W) :
    Path4Sep (min (c / 8) (1 / 4)) X₁ X₂ X₃ X₄ :=
  fun p₁ _ p₂ hp₂ p₃ hp₃ p₄ hp₄ ↦ let hb := path4_dist_bounds p₁ p₂ p₃ p₄
  four_norm_sep_of_triple hc (hsep p₂ (h₂ hp₂) p₃ (h₃ hp₃) p₄ (h₄ hp₄)) (by ring) hb.2.2.2.1
    hb.2.2.2.2.2 (by rw [latDist_comm]; exact hb.2.2.2.2.1)
    (Or.inl (by rw [latDist_comm]; exact hb.1))

private lemma hnorm_134 {c : ℝ} (hc : 0 < c) {U V W X₁ X₂ X₃ X₄ : Set (ℤ × ℤ)}
    (h₁ : X₁ ⊆ U) (h₃ : X₃ ⊆ V) (h₄ : X₄ ⊆ W) (hsep : TripleSep c U V W) :
    Path4Sep (min (c / 8) (1 / 4)) X₁ X₂ X₃ X₄ :=
  fun p₁ hp₁ p₂ _ p₃ hp₃ p₄ hp₄ ↦ let hb := path4_dist_bounds p₁ p₂ p₃ p₄
  four_norm_sep_of_triple hc (hsep p₁ (h₁ hp₁) p₃ (h₃ hp₃) p₄ (h₄ hp₄)) (by ring)
    hb.2.1 hb.2.2.2.2.2 (by rw [latDist_comm]; exact hb.2.2.1) (Or.inl hb.1)

private lemma hnorm_124 {c : ℝ} (hc : 0 < c) {U V W X₁ X₂ X₃ X₄ : Set (ℤ × ℤ)}
    (h₁ : X₁ ⊆ U) (h₂ : X₂ ⊆ V) (h₄ : X₄ ⊆ W) (hsep : TripleSep c U V W) :
    Path4Sep (min (c / 8) (1 / 4)) X₁ X₂ X₃ X₄ :=
  fun p₁ hp₁ p₂ hp₂ p₃ _ p₄ hp₄ ↦ let hb := path4_dist_bounds p₁ p₂ p₃ p₄
  four_norm_sep_of_triple hc (hsep p₁ (h₁ hp₁) p₂ (h₂ hp₂) p₄ (h₄ hp₄)) (by ring)
    hb.1 hb.2.2.2.2.1 (by rw [latDist_comm]; exact hb.2.2.1) (Or.inr (Or.inl hb.2.2.2.1))

private lemma hR_of {R : ℝ} {p₁ p₂ p₃ p₄ : ℤ × ℤ} {U : Set (ℤ × ℤ)}
    (h : p₁ ∈ U ∩ (diskSet R)ᶜ ∨ p₂ ∈ U ∩ (diskSet R)ᶜ ∨
      p₃ ∈ U ∩ (diskSet R)ᶜ ∨ p₄ ∈ U ∩ (diskSet R)ᶜ) :
    R ≤ latNorm p₁ + latNorm p₂ + latNorm p₃ + latNorm p₄ := by
  rcases h with h | h | h | h <;> linarith [mem_compl_diskSet_ge h.2,
    latNorm_nonneg p₁, latNorm_nonneg p₂, latNorm_nonneg p₃, latNorm_nonneg p₄]

private lemma trace_bound_sub {σ : Type*} {T₁ T₂ : EndH σ} {B₁ B₂ : ℝ}
    (h₁ : tcBound T₁ B₁) (h₂ : tcBound T₂ B₂) : tcBound (T₁ - T₂) (B₁ + B₂) :=
  ⟨h₁.1.sub h₂.1, by
    rw [operatorTrace_sub h₁.1 h₂.1]; exact (norm_sub_le _ _).trans (add_le_add h₁.2 h₂.2)⟩

private lemma trace_bound_add {σ : Type*} {T₁ T₂ : EndH σ} {B₁ B₂ : ℝ}
    (h₁ : tcBound T₁ B₁) (h₂ : tcBound T₂ B₂) : tcBound (T₁ + T₂) (B₁ + B₂) :=
  ⟨h₁.1.add h₂.1, by
    rw [operatorTrace_add h₁.1 h₂.1]; exact (norm_add_le _ _).trans (add_le_add h₁.2 h₂.2)⟩

private lemma trace_bound_sum {σ ι : Type*} (s : Finset ι) (f : ι → EndH σ) {B : ℝ}
    (hf : ∀ i ∈ s, tcBound (f i) B) : tcBound (∑ i ∈ s, f i) ((s.card : ℝ) * B) := by
  refine ⟨isTraceClassOp_sum s f fun i hi ↦ (hf i hi).1, ?_⟩
  rw [operatorTrace_sum_of_mem_traceClass s f fun i hi ↦ (hf i hi).1]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul s _ B fun i hi ↦ (hf i hi).2).trans_eq
    (nsmul_eq_mul _ _))

private lemma powDiff_trace_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (U : Set (ℤ × ℤ)) (R : ℝ) (k : ℕ) (L Rop : EndH σ) {B : ℝ}
    (h : ∀ i < k, tcBound (L * powProj P U i * spatialProj (U ∩ (diskSet R)ᶜ) *
        powProj P (U ∩ diskSet R) (k - 1 - i) * Rop) B) :
    tcBound (L * (powProj P U k - powProj P (U ∩ diskSet R) k) * Rop) ((k : ℝ) * B) := by
  rw [pow_mul_spatialProj_diff, spatialProj_sub_inter]; simp_rw [Finset.mul_sum, Finset.sum_mul]
  simpa only [Finset.card_range] using trace_bound_sum (Finset.range k) _ fun i hi ↦ by
    simpa only [mul_assoc] using h i (Finset.mem_range.mp hi)

private lemma tcBound_three_sep_exp {σ : Type*} [Finite σ] {M r c R : ℝ} (hc : 0 < c)
    (h1 : HasExpDecayAt M r (1 : EndH σ)) {U V W X₁ X₂ X₃ : Set (ℤ × ℤ)}
    (h₁ : X₁ ⊆ U) (h₂ : X₂ ⊆ V) (h₃ : X₃ ⊆ W) (hsep : TripleSep c U V W)
    (hR : (∀ p ∈ X₁, R ≤ latNorm p) ∨ (∀ p ∈ X₂, R ≤ latNorm p) ∨
      (∀ p ∈ X₃, R ≤ latNorm p))
    {A₁ A₂ A₃ A₄ : EndH σ} (ha₁ : HasExpDecayAt M r A₁) (ha₂ : HasExpDecayAt M r A₂)
    (ha₃ : HasExpDecayAt M r A₃) (ha₄ : HasExpDecayAt M r A₄) :
    tcBound (A₁ * spatialProj X₁ * A₂ * spatialProj X₂ * A₃ * spatialProj X₃ * A₄)
      (sepExpConst σ M (min (c / 8) (1 / 4)) r *
        Real.exp (-sepExpRate (min (c / 8) (1 / 4)) r * R)) := by
  rw [show A₁ * spatialProj X₁ * A₂ * spatialProj X₂ * A₃ * spatialProj X₃ * A₄ =
      A₁ * spatialProj X₁ * A₂ * spatialProj X₂ * A₃ * spatialProj X₃ *
        A₄ * spatialProj Set.univ * 1 by rw [spatialProj_univ, mul_one, mul_one]]
  refine isTraceClassOp_four_spatialProj_sep_exp_bound (lt_min (by positivity) (by norm_num))
    ha₁ ha₂ ha₃ ha₄ h1 (hnorm_123 hc h₁ h₂ h₃ hsep) fun p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ _ ↦ ?_
  rcases hR with h | h | h
  · linarith [h p₁ hp₁, latNorm_nonneg p₂, latNorm_nonneg p₃, latNorm_nonneg p₄]
  · linarith [h p₂ hp₂, latNorm_nonneg p₁, latNorm_nonneg p₃, latNorm_nonneg p₄]
  · linarith [h p₃ hp₃, latNorm_nonneg p₁, latNorm_nonneg p₂, latNorm_nonneg p₄]

private lemma tcBound_telescope6 {σ : Type*}
    {f₁ f₂ f₃ f₄ f₅ f₆ g₁ g₂ g₃ g₄ g₅ g₆ : EndH σ} {c B : ℝ}
    (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) (hc : c₁ + c₂ + c₃ + c₄ + c₅ + c₆ = c)
    (h₁ : tcBound ((f₁ - g₁) * f₂ * f₃ * f₄ * f₅ * f₆) (c₁ * B))
    (h₂ : tcBound (g₁ * (f₂ - g₂) * f₃ * f₄ * f₅ * f₆) (c₂ * B))
    (h₃ : tcBound (g₁ * g₂ * (f₃ - g₃) * f₄ * f₅ * f₆) (c₃ * B))
    (h₄ : tcBound (g₁ * g₂ * g₃ * (f₄ - g₄) * f₅ * f₆) (c₄ * B))
    (h₅ : tcBound (g₁ * g₂ * g₃ * g₄ * (f₅ - g₅) * f₆) (c₅ * B))
    (h₆ : tcBound (g₁ * g₂ * g₃ * g₄ * g₅ * (f₆ - g₆)) (c₆ * B)) :
    tcBound (f₁ * f₂ * f₃ * f₄ * f₅ * f₆ - g₁ * g₂ * g₃ * g₄ * g₅ * g₆) (c * B) := by
  rw [show f₁ * f₂ * f₃ * f₄ * f₅ * f₆ - g₁ * g₂ * g₃ * g₄ * g₅ * g₆ = (f₁ - g₁) * f₂ * f₃ *
      f₄ * f₅ * f₆ + g₁ * (f₂ - g₂) * f₃ * f₄ * f₅ * f₆ + g₁ * g₂ * (f₃ - g₃) * f₄ * f₅ * f₆ +
      g₁ * g₂ * g₃ * (f₄ - g₄) * f₅ * f₆ + g₁ * g₂ * g₃ * g₄ * (f₅ - g₅) * f₆ +
      g₁ * g₂ * g₃ * g₄ * g₅ * (f₆ - g₆) by simp only [sub_mul, mul_sub]; abel]
  have hs := trace_bound_add (trace_bound_add (trace_bound_add (trace_bound_add
    (trace_bound_add h₁ h₂) h₃) h₄) h₅) h₆
  exact ⟨hs.1, hs.2.trans_eq (by rw [← hc]; ring)⟩

private lemma t1_diff_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n j : ℕ} (hm : 1 ≤ m) (hj : j < n) (R : ℝ) {M r : ℝ}
    (h1 : HasExpDecayAt M r (1 : EndH σ))
    (hP : ∀ k ≤ max m n, ∀ Ω : Set (ℤ × ℤ), HasExpDecayAt M r (powProj P Ω k)) :
    let c₀ := min (S.sepConst / 8) (1 / 4)
    tcBound (powProj P S.Cᶜ (m - 1) * spatialProj S.B * powProj P S.Aᶜ j * spatialProj S.C *
        powProj P S.B (n - 1 - j) * (spatialProj S.A * P.op) -
      powProj P (S.Cᶜ ∩ diskSet R) (m - 1) * spatialProj (S.B ∩ diskSet R) *
        powProj P (S.Aᶜ ∩ diskSet R) j * spatialProj (S.C ∩ diskSet R) *
        powProj P (S.B ∩ diskSet R) (n - 1 - j) * (spatialProj (S.A ∩ diskSet R) * P.op))
      ((m + n + 1 : ℝ) * (sepExpConst σ M c₀ r * Real.exp (-sepExpRate c₀ r * R))) := by
  intro c₀; have hc₀ : 0 < c₀ := lt_min (by linarith [S.sepConst_pos]) (by norm_num)
  have hP0 : HasExpDecayAt M r P.op := by simpa [powProj] using hP 0 (Nat.zero_le _) ∅
  have hsep := sep_cyc S.triple_sep; have q {k Ω} (hk : k ≤ max m n) := hP k hk Ω
  have si {U V : Set (ℤ × ℤ)} := @Set.inter_subset_left (ℤ × ℤ) U V
  have hR0 {U : Set (ℤ × ℤ)} : ∀ p ∈ U ∩ (diskSet R)ᶜ, R ≤ latNorm p :=
    fun _ h ↦ mem_compl_diskSet_ge h.2
  let f4 := @isTraceClassOp_four_spatialProj_sep_exp_bound σ _ M r c₀ R hc₀
  let f3 := @tcBound_three_sep_exp σ _ M r S.sepConst R S.sepConst_pos h1
  let f₁ := powProj P S.Cᶜ (m - 1); let g₁ := powProj P (S.Cᶜ ∩ diskSet R) (m - 1)
  let f₂ : EndH σ := spatialProj S.B; let g₂ : EndH σ := spatialProj (S.B ∩ diskSet R)
  let f₃ := powProj P S.Aᶜ j; let g₃ := powProj P (S.Aᶜ ∩ diskSet R) j
  let f₄ : EndH σ := spatialProj S.C; let g₄ : EndH σ := spatialProj (S.C ∩ diskSet R)
  let f₅ := powProj P S.B (n - 1 - j); let g₅ := powProj P (S.B ∩ diskSet R) (n - 1 - j)
  let f₆ := spatialProj S.A * P.op; let g₆ := spatialProj (S.A ∩ diskSet R) * P.op
  change tcBound (f₁ * f₂ * f₃ * f₄ * f₅ * f₆ - g₁ * g₂ * g₃ * g₄ * g₅ * g₆) _
  refine tcBound_telescope6 ((m - 1 : ℕ) : ℝ) 1 (j : ℝ) 1 ((n - 1 - j : ℕ) : ℝ) 1
    (by rw [Nat.cast_sub hm, Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; ring) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [show (f₁ - g₁) * f₂ * f₃ * f₄ * f₅ * f₆ = 1 * (f₁ - g₁) * (f₂ * f₃ * f₄ * f₅ * f₆) by
      rw [one_mul]; simp only [mul_assoc]]
    refine powDiff_trace_bound P S.Cᶜ R (m - 1) 1 _ fun i hi ↦ ?_
    dsimp only [f₂, f₃, f₄, f₅, f₆]; rw [one_mul]; simp only [← mul_assoc]
    refine f4 ?_ ?_ ?_ ?_ hP0 (hnorm_234 S.sepConst_pos .rfl .rfl .rfl hsep)
      (fun _ h _ _ _ _ _ _ ↦ hR_of (.inl h)) <;> exact q (by omega)
  · dsimp only [g₁, f₂, g₂, f₃, f₄, f₅, f₆]; rw [one_mul, spatialProj_sub_inter]
    simp only [← mul_assoc]
    refine f3 si .rfl .rfl hsep (.inl hR0) ?_ ?_ ?_ hP0 <;> exact q (by omega)
  · rw [show g₁ * g₂ * (f₃ - g₃) * f₄ * f₅ * f₆ = (g₁ * g₂) * (f₃ - g₃) * (f₄ * f₅ * f₆) by
      simp only [mul_assoc]]
    refine powDiff_trace_bound P S.Aᶜ R j (g₁ * g₂) _ fun i hi ↦ ?_
    dsimp only [g₁, g₂, f₄, f₅, f₆]; simp only [← mul_assoc]
    refine f4 ?_ ?_ ?_ ?_ hP0 (hnorm_134 S.sepConst_pos si .rfl .rfl hsep)
      (fun _ _ _ h _ _ _ _ ↦ hR_of (.inr (.inl h))) <;> exact q (by omega)
  · dsimp only [g₁, g₂, g₃, f₄, g₄, f₅, f₆]; rw [one_mul, spatialProj_sub_inter]
    simp only [← mul_assoc]
    refine f3 si si .rfl hsep (.inr (.inl hR0)) ?_ ?_ ?_ hP0 <;> exact q (by omega)
  · refine powDiff_trace_bound P S.B R (n - 1 - j) _ f₆ fun i hi ↦ ?_
    dsimp only [g₁, g₂, g₃, g₄, f₆]; simp only [← mul_assoc]
    refine f4 ?_ ?_ ?_ ?_ hP0 (hnorm_124 S.sepConst_pos si si .rfl hsep)
      (fun _ _ _ _ _ h _ _ ↦ hR_of (.inr (.inr (.inl h)))) <;> exact q (by omega)
  · dsimp only [g₁, g₂, g₃, g₄, g₅, f₆, g₆]; rw [one_mul, ← sub_mul, spatialProj_sub_inter]
    simp only [← mul_assoc]
    refine f3 si si si hsep (.inr (.inr hR0)) ?_ ?_ ?_ hP0 <;> exact q (by omega)

private lemma t2_diff_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n j : ℕ} (hm : 1 ≤ m) (hj : j < n) (R : ℝ) {M r : ℝ}
    (h1 : HasExpDecayAt M r (1 : EndH σ))
    (hP : ∀ k ≤ max m n, ∀ Ω : Set (ℤ × ℤ), HasExpDecayAt M r (powProj P Ω k)) :
    let c₀ := min (S.sepConst / 8) (1 / 4)
    tcBound ((P.op * spatialProj S.A) * powProj P S.Aᶜ j * spatialProj S.C *
        powProj P S.B (n - 1 - j) * spatialProj S.B * powProj P S.Cᶜ (m - 1) -
      (P.op * spatialProj (S.A ∩ diskSet R)) * powProj P (S.Aᶜ ∩ diskSet R) j *
        spatialProj (S.C ∩ diskSet R) * powProj P (S.B ∩ diskSet R) (n - 1 - j) *
        spatialProj (S.B ∩ diskSet R) * powProj P (S.Cᶜ ∩ diskSet R) (m - 1))
      ((m + n + 1 : ℝ) * (sepExpConst σ M c₀ r * Real.exp (-sepExpRate c₀ r * R))) := by
  intro c₀; have hc₀ : 0 < c₀ := lt_min (by linarith [S.sepConst_pos]) (by norm_num)
  have hP0 : HasExpDecayAt M r P.op := by simpa [powProj] using hP 0 (Nat.zero_le _) ∅
  have hsep := sep_cyc (sep_cyc (sep_rev S.triple_sep))
  have q {k Ω} (hk : k ≤ max m n) := hP k hk Ω
  have si {U V : Set (ℤ × ℤ)} := @Set.inter_subset_left (ℤ × ℤ) U V
  have hR0 {U : Set (ℤ × ℤ)} : ∀ p ∈ U ∩ (diskSet R)ᶜ, R ≤ latNorm p :=
    fun _ h ↦ mem_compl_diskSet_ge h.2
  let f4 := @isTraceClassOp_four_spatialProj_sep_exp_bound σ _ M r c₀ R hc₀
  let f3 := @tcBound_three_sep_exp σ _ M r S.sepConst R S.sepConst_pos h1
  let f₁ := P.op * spatialProj S.A; let g₁ := P.op * spatialProj (S.A ∩ diskSet R)
  let f₂ := powProj P S.Aᶜ j; let g₂ := powProj P (S.Aᶜ ∩ diskSet R) j
  let f₃ : EndH σ := spatialProj S.C; let g₃ : EndH σ := spatialProj (S.C ∩ diskSet R)
  let f₄ := powProj P S.B (n - 1 - j); let g₄ := powProj P (S.B ∩ diskSet R) (n - 1 - j)
  let f₅ : EndH σ := spatialProj S.B; let g₅ : EndH σ := spatialProj (S.B ∩ diskSet R)
  let f₆ := powProj P S.Cᶜ (m - 1); let g₆ := powProj P (S.Cᶜ ∩ diskSet R) (m - 1)
  change tcBound (f₁ * f₂ * f₃ * f₄ * f₅ * f₆ - g₁ * g₂ * g₃ * g₄ * g₅ * g₆) _
  refine tcBound_telescope6 1 (j : ℝ) 1 ((n - 1 - j : ℕ) : ℝ) 1 ((m - 1 : ℕ) : ℝ)
    (by rw [Nat.cast_sub hm, Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; ring) ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [f₁, g₁, f₂, f₃, f₄, f₅, f₆]; rw [one_mul, ← mul_sub, spatialProj_sub_inter]
    refine f3 si .rfl .rfl hsep (.inl hR0) hP0 ?_ ?_ ?_ <;> exact q (by omega)
  · rw [show g₁ * (f₂ - g₂) * f₃ * f₄ * f₅ * f₆ = g₁ * (f₂ - g₂) * (f₃ * f₄ * f₅ * f₆) by
      simp only [mul_assoc]]
    refine powDiff_trace_bound P S.Aᶜ R j g₁ _ fun i hi ↦ ?_
    dsimp only [g₁, f₃, f₄, f₅, f₆]; simp only [← mul_assoc]
    refine f4 hP0 ?_ ?_ ?_ ?_ (hnorm_134 S.sepConst_pos si .rfl .rfl hsep)
      (fun _ _ _ h _ _ _ _ ↦ hR_of (.inr (.inl h))) <;> exact q (by omega)
  · dsimp only [g₁, g₂, f₃, g₃, f₄, f₅, f₆]; rw [one_mul, spatialProj_sub_inter]
    refine f3 si si .rfl hsep (.inr (.inl hR0)) hP0 ?_ ?_ ?_ <;> exact q (by omega)
  · rw [show g₁ * g₂ * g₃ * (f₄ - g₄) * f₅ * f₆ = (g₁ * g₂ * g₃) * (f₄ - g₄) * (f₅ * f₆) by
      simp only [mul_assoc]]
    refine powDiff_trace_bound P S.B R (n - 1 - j) _ (f₅ * f₆) fun i hi ↦ ?_
    dsimp only [g₁, g₂, g₃, f₅, f₆]; simp only [← mul_assoc]
    refine f4 hP0 ?_ ?_ ?_ ?_ (hnorm_123 S.sepConst_pos si si si hsep)
      (fun _ _ _ _ _ h _ _ ↦ hR_of (.inr (.inr (.inl h)))) <;> exact q (by omega)
  · dsimp only [g₁, g₂, g₃, g₄, f₅, g₅, f₆]; rw [one_mul, spatialProj_sub_inter]
    refine f3 si si si hsep (.inr (.inr hR0)) hP0 ?_ ?_ ?_ <;> exact q (by omega)
  · rw [← mul_one (g₁ * g₂ * g₃ * g₄ * g₅ * (f₆ - g₆))]
    refine powDiff_trace_bound P S.Cᶜ R (m - 1) _ 1 fun i hi ↦ ?_
    dsimp only [g₁, g₂, g₃, g₄, g₅]; rw [mul_one]
    refine f4 hP0 ?_ ?_ ?_ ?_ (hnorm_123 S.sepConst_pos si si si hsep)
      (fun _ _ _ _ _ _ _ h ↦ hR_of (.inr (.inr (.inr h)))) <;> exact q (by omega)

/-- **Appendix C, Step 3 (Eq. C.5)**:
Uniform exponential convergence rate $O(e^{-c R})$ as $R \to \infty$ of the finite-disk restricted
commutator trace to the infinite-plane trace $\mathrm{Tr}(K_\infty(P, S, m, n))$. -/
theorem restrictedDisk_sub_restrictedInf_exp_bound {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ R : ℝ,
      let T := diskTripartition S R
      ‖((restrictedProj P (T.D_R : Set (ℤ × ℤ))) *
        ((restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m *
          (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n -
        (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n *
          (restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m)).operatorTrace
        - (restrictedInfOp P S m n).operatorTrace‖ ≤ C * Real.exp (-c * R) := by
  obtain ⟨M, r, h1, hle⟩ := exists_uniform_hasExpDecayAt_le P (max m n)
  have hM := h1.1; let c₀ := min (S.sepConst / 8) (1 / 4)
  have hc₀ : 0 < c₀ := lt_min (by linarith [S.sepConst_pos]) (by norm_num)
  refine ⟨(n : ℝ) * (2 * (m + n + 1 : ℝ)) * sepExpConst σ M c₀ r, sepExpRate c₀ r, by positivity,
    mul_pos h1.2.1 (half_pos (lt_min (half_pos hc₀) zero_lt_one)), fun R ↦ ?_⟩
  intro T; rw [restrictedDisk_step2 P S R hm hn]
  have hBC_B : (spatialProj (S.Aᶜ ∩ diskSet R) : EndH σ) -
      spatialProj (S.B ∩ diskSet R) = spatialProj (S.C ∩ diskSet R) := by
    rw [← T.coe_BC, Finset.coe_union, spatialProj_union_of_disjoint
      (Finset.disjoint_coe.mpr T.disjoint_BC), T.coe_B_R, T.coe_C_R, add_sub_cancel_left]
  have hAc_B : (spatialProj S.Aᶜ : EndH σ) - spatialProj S.B = spatialProj S.C := by
    rw [← sector_BC_eq_compl_A S, spatialProj_union_of_disjoint S.disjoint_BC,
      add_sub_cancel_left]
  let T1_inf (j : ℕ) := powProj P S.Cᶜ (m - 1) * spatialProj S.B * powProj P S.Aᶜ j *
    spatialProj S.C * powProj P S.B (n - 1 - j) * (spatialProj S.A * P.op)
  let T1_R (j : ℕ) := powProj P (S.Cᶜ ∩ diskSet R) (m - 1) * spatialProj (S.B ∩ diskSet R) *
    powProj P (S.Aᶜ ∩ diskSet R) j * spatialProj (S.C ∩ diskSet R) *
    powProj P (S.B ∩ diskSet R) (n - 1 - j) * (spatialProj (S.A ∩ diskSet R) * P.op)
  let T2_inf (j : ℕ) := (P.op * spatialProj S.A) * powProj P S.Aᶜ j * spatialProj S.C *
    powProj P S.B (n - 1 - j) * spatialProj S.B * powProj P S.Cᶜ (m - 1)
  let T2_R (j : ℕ) := (P.op * spatialProj (S.A ∩ diskSet R)) * powProj P (S.Aᶜ ∩ diskSet R) j *
    spatialProj (S.C ∩ diskSet R) * powProj P (S.B ∩ diskSet R) (n - 1 - j) *
    spatialProj (S.B ∩ diskSet R) * powProj P (S.Cᶜ ∩ diskSet R) (m - 1)
  let S2 := (P.op * spF (T.A_R ∪ T.B_R)) ^ (m - 1) * (P.op * spF T.B_R) *
      ((P.op * spF (T.B_R ∪ T.C_R)) ^ n - (P.op * spF T.B_R) ^ n) * (P.op * spF T.A_R * P.op) -
    (P.op * spF T.A_R) * ((P.op * spF (T.B_R ∪ T.C_R)) ^ n - (P.op * spF T.B_R) ^ n) *
      (P.op * spF T.B_R) * (P.op * spF (T.A_R ∪ T.B_R)) ^ (m - 1) * P.op
  have hS2_eq : S2 = ∑ j ∈ Finset.range n, (T1_R j - T2_R j) := by
    dsimp only [S2, T1_R, T2_R, spF]; simp only [powProj]
    rw [T.coe_AB, T.coe_BC, T.coe_A_R, T.coe_B_R, pow_sub_pow_eq_sum]
    simp_rw [← mul_sub P.op, hBC_B, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
  have hInf_eq : restrictedInfOp P S m n = ∑ j ∈ Finset.range n, (T1_inf j - T2_inf j) := by
    dsimp only [T1_inf, T2_inf]; simp only [powProj]
    rw [restrictedInfOp_def, spatialProj_compl S.A, spatialProj_compl S.C, pow_sub_pow_eq_sum]
    simp_rw [← mul_sub P.op, hAc_B, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
  have hdiff : tcBound (restrictedInfOp P S m n - S2) ((n : ℝ) * (2 * (m + n + 1 : ℝ)) *
      sepExpConst σ M c₀ r * Real.exp (-sepExpRate c₀ r * R)) := by
    have hsum := trace_bound_sum (Finset.range n)
      (fun j ↦ (T1_inf j - T1_R j) - (T2_inf j - T2_R j)) fun j hj ↦
      trace_bound_sub (t1_diff_bound P S hm (Finset.mem_range.mp hj) R h1 hle)
        (t2_diff_bound P S hm (Finset.mem_range.mp hj) R h1 hle)
    rw [show ∑ j ∈ Finset.range n, ((T1_inf j - T1_R j) - (T2_inf j - T2_R j)) =
        restrictedInfOp P S m n - S2 by
        rw [hInf_eq, hS2_eq, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ sub_sub_sub_comm _ _ _ _] at hsum
    exact ⟨hsum.1, hsum.2.trans_eq (by rw [Finset.card_range]; ring)⟩
  have htc_inf := restrictedInf_isTraceClass P S hm n
  change ‖S2.operatorTrace - (restrictedInfOp P S m n).operatorTrace‖ ≤ _
  rw [norm_sub_rev, ← operatorTrace_sub htc_inf (by
    rw [← sub_sub_cancel (restrictedInfOp P S m n) S2]; exact htc_inf.sub hdiff.1)]
  exact hdiff.2.trans_eq (by ring)

/-- Large-disk limit ($R \to \infty$) of the finite-disk restricted commutator trace to
`restrictedInfOp P S m n` (Eq. C.5). -/
theorem restrictedDisk_tendsto_restrictedInf {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Tendsto (fun R : ℝ ↦
      let T := diskTripartition S R
      ((restrictedProj P (T.D_R : Set (ℤ × ℤ))) *
        ((restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m *
          (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n -
        (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n *
          (restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m)).operatorTrace)
      atTop (𝓝 (restrictedInfOp P S m n).operatorTrace) := by
  obtain ⟨C, c, _, hc, hbound⟩ := restrictedDisk_sub_restrictedInf_exp_bound P S hm hn
  simpa only [sub_add_cancel, zero_add] using (tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by
      simpa only [Function.comp_apply, id_eq, mul_zero, neg_mul] using
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul C))).add_const
      (restrictedInfOp P S m n).operatorTrace

/-- Large-disk limit ($R \to \infty$) of
$12\pi i \, \mathrm{Tr}(P_{ABC,R} [P_{AB,R}^m, P_{BC,R}^n])$ to the finite double and single
sum of `alphaThree` and `alphaTwo` invariants (Eqs. C.5–C.8). -/
theorem restrictedDisk_comm_tendsto_alpha_sum {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Tendsto (fun R : ℝ ↦
      let T := diskTripartition S R
      (12 * Real.pi * Complex.I) * ((restrictedProj P (T.D_R : Set (ℤ × ℤ))) *
        ((restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m *
          (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n -
        (restrictedProj P ((T.B_R ∪ T.C_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ n *
          (restrictedProj P ((T.A_R ∪ T.B_R : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) ^ m)).operatorTrace)
      atTop (𝓝 (
        (∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (m' + n') * ((m - 1).choose m' : ℂ) * (n.choose n' : ℂ)) *
            (if m' = 0 then -3 * alphaTwo P S (n' + 1) 1
             else alphaThree P S.reflect m' (n' + 1))) -
        (∑ m' ∈ Finset.range m,
          ((-1 : ℂ) ^ m' * ((m - 1).choose m' : ℂ)) *
            (if m' = 0 then -3 * alphaTwo P S 1 (n + 1)
             else alphaThree P S.rotate.rotate.reflect (n + 1) m')))) := by
  rw [← restrictedInf_trace_eq_alpha_sum P S hm n]
  exact tendsto_const_nhds.mul (restrictedDisk_tendsto_restrictedInf P S hm hn)

end AppendixCSteps34

end Papers.arxiv_2211_04510
