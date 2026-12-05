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

public import Papers.arxiv_2211_04510.RestrictedReduction
public import Papers.arxiv_2211_04510.GeneralizedFormulas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Commutators of Restricted Spectral Projectors and Logarithmic Formulas (Section 3 & Appendix C)

Formalizes the large-disk power commutator limit (Eqs. 3.1, C.1), operator reflection symmetry
(Eq. 3.2), unconditional iterated Mercator truncation limits (Eq. 3.3), exact fixed-disk
Mercator series expansions for `logRestrictedProj`, and the analytic continuation and derivatives
of the Eq. (3.1) coefficient at $m = 0$ and/or $n = 0$ (`main.tex:480-482`).

## Main declarations

- `restricted_commutator_power_tendsto`: Eq. (3.1) / Appendix C Step 5.
- `restrictedDisk_spatialProj_AB_comm_P_BC_trace`, `restricted_commutator_reflect_left_tendsto`,
  `restricted_commutator_reflect_right_tendsto`, `restricted_commutator_reflect_both_tendsto`:
  reflection symmetry (Eq. 3.2).
- `mercatorTrunc`, `mercatorTrunc_def`, `restricted_single_log_trunc_P_tendsto`,
  `restricted_single_log_trunc_oneSub_tendsto`, `restricted_single_log_trunc_tendsto`,
  `restricted_double_log_trunc_tendsto`: unconditional iterated Mercator limits (Eq. 3.3).
- `logRestrictedProj_eq_tsum`, `logRestrictedProj_finset_eq_tsum`,
  `logRestrictedProj_complement_eq_tsum`, `logRestrictedProj_complement_finset_eq_tsum`:
  exact fixed-disk Mercator series expansions for `logRestrictedProj`.
- `restrictedCommutatorAnalytic`, `restrictedCommutatorAnalytic_def`,
  `restrictedCommutatorAnalytic_nat`, `restrictedCommutatorAnalytic_deriv_x_zero`,
  `restrictedCommutatorAnalytic_mixed_deriv_zero`: analytic continuation of Eq. (3.1) via the
  Euler Beta integral and its single and mixed derivatives at $m = 0$ and/or $n = 0$ (Eq. 3.3).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp Matrix ComplexOrder

namespace Papers.arxiv_2211_04510

private abbrev EndH (σ : Type*) := SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ

private abbrev spF {σ : Type*} (F : Finset (ℤ × ℤ)) : EndH σ := spatialProj (F : Set (ℤ × ℤ))

/-! ### Section 1: Power Commutator Limit (Eqs. 3.1, C.1) -/

section PowerCommutator

private lemma coeff_zero_of_or {m n : ℕ} (h : m = 0 ∨ n = 0) :
    (1 / (m + n + 1 : ℂ) -
      ((m.factorial : ℂ) * (n.factorial : ℂ)) / ((m + n + 1).factorial : ℂ)) = 0 := by
  rcases h with rfl | rfl
  · have h1 : (n + 1 : ℂ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.cast_zero, zero_add, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul,
      Nat.factorial_succ]; push_cast; field_simp [h1, h2]; ring
  · have h1 : (m + 1 : ℂ) ≠ 0 := by positivity
    have h2 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Nat.cast_zero, add_zero, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.factorial_succ]; push_cast; field_simp [h1, h2]; ring

/-- **Power commutator limit (Eqs. 3.1, C.1)**: for any `P : GappedProjector σ`,
`S : SectorPartition`, and `m n : ℕ`,
`12πi Tr(P_{ABC,R} [P_{AB,R}^m, P_{BC,R}^n]) → 6 (1/(m+n+1) - m!n!/(m+n+1)!) ν(P)`
as `R → ∞`. -/
theorem restricted_commutator_power_tendsto {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (m n : ℕ) :
    Tendsto (fun R : ℝ ↦
      let T := diskTripartition S R
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        (restrictedProj P ↑(T.A_R ∪ T.B_R) ^ m * restrictedProj P ↑(T.B_R ∪ T.C_R) ^ n -
          restrictedProj P ↑(T.B_R ∪ T.C_R) ^ n *
            restrictedProj P ↑(T.A_R ∪ T.B_R) ^ m)).operatorTrace)
      atTop (𝓝 (6 * (1 / (m + n + 1 : ℂ) -
        ((m.factorial : ℂ) * (n.factorial : ℂ)) / ((m + n + 1).factorial : ℂ)) *
        realSpaceChern P S)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp_rw [restrictedDisk_comm_zero_left P S _ n, mul_zero,
      coeff_zero_of_or (Or.inl rfl), mul_zero, zero_mul]; exact tendsto_const_nhds
  rcases eq_or_ne n 0 with rfl | hn0
  · simp_rw [restrictedDisk_comm_zero_right P S _ m, mul_zero,
      coeff_zero_of_or (Or.inr rfl), mul_zero, zero_mul]; exact tendsto_const_nhds
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0; have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hlim := restrictedDisk_comm_tendsto_alpha_sum P S hm hn
  have hterm1 : ∀ m' n' : ℕ, (if m' = 0 then -3 * alphaTwo P S (n' + 1) 1
      else alphaThree P S.reflect m' (n' + 1)) = -6 * ((m'.factorial : ℂ) *
      ((n' + 1).factorial : ℂ) / ((m' + n' + 2).factorial : ℂ)) * realSpaceChern P S := by
    intro m' n'; rcases eq_or_ne m' 0 with rfl | hm'
    · simp only [↓reduceIte, alphaTwo_eq P S (Nat.succ_pos n') le_rfl]
      rw [show n' + 1 + 1 = 0 + n' + 2 by omega, Nat.factorial_zero, Nat.factorial_one]
      push_cast; ring
    · simp only [hm', ↓reduceIte, alphaThree_eq P S.reflect (Nat.pos_of_ne_zero hm')
        (Nat.succ_pos n'), realSpaceChern_reflect]
      rw [show m' + (n' + 1) + 1 = m' + n' + 2 by omega]; push_cast; ring
  have hterm2 : ∀ m' : ℕ, (if m' = 0 then -3 * alphaTwo P S 1 (n + 1)
      else alphaThree P S.rotate.rotate.reflect (n + 1) m') = -6 * ((m'.factorial : ℂ) *
      ((n + 1).factorial : ℂ) / ((m' + n + 2).factorial : ℂ)) * realSpaceChern P S := by
    intro m'; rcases eq_or_ne m' 0 with rfl | hm'
    · simp only [↓reduceIte, alphaTwo_eq P S le_rfl (Nat.succ_pos n)]
      rw [show 1 + (n + 1) = 0 + n + 2 by omega, Nat.factorial_zero, Nat.factorial_one]
      push_cast; ring
    · simp only [hm', ↓reduceIte, alphaThree_eq P S.rotate.rotate.reflect (Nat.succ_pos n)
        (Nat.pos_of_ne_zero hm'), realSpaceChern_reflect, realSpaceChern_cyclic]
      rw [show n + 1 + m' + 1 = m' + n + 2 by omega]; push_cast; ring
  have hbeta := congrArg (fun r : ℝ ↦ -6 * (r : ℂ) * realSpaceChern P S)
    (binomial_beta_sum_identity hm n)
  push_cast at hbeta
  have heval : (∑ m' ∈ Finset.range m, ∑ n' ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ (m' + n') * ((m - 1).choose m' : ℂ) * (n.choose n' : ℂ)) *
        (if m' = 0 then -3 * alphaTwo P S (n' + 1) 1 else alphaThree P S.reflect m' (n' + 1))) -
      (∑ m' ∈ Finset.range m, ((-1 : ℂ) ^ m' * ((m - 1).choose m' : ℂ)) *
        (if m' = 0 then -3 * alphaTwo P S 1 (n + 1)
         else alphaThree P S.rotate.rotate.reflect (n + 1) m')) = 6 * (1 / (m + n + 1 : ℂ) -
        ((m.factorial : ℂ) * (n.factorial : ℂ)) / ((m + n + 1).factorial : ℂ)) *
        realSpaceChern P S := by
    simp_rw [hterm1, hterm2]
    have hs1 : ∀ a : ℕ, ∑ n' ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (a + n') * ((m - 1).choose a : ℂ) * (n.choose n' : ℂ)) *
          (-6 * ((a.factorial : ℂ) * ((n' + 1).factorial : ℂ) / ((a + n' + 2).factorial : ℂ)) *
            realSpaceChern P S) = -6 * (∑ n' ∈ Finset.range (n + 1), (-1 : ℂ) ^ (a + n') *
          ((m - 1).choose a : ℂ) * (n.choose n' : ℂ) * (((a.factorial : ℂ) *
            ((n' + 1).factorial : ℂ)) / ((a + n' + 2).factorial : ℂ))) * realSpaceChern P S :=
      fun a ↦ by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun n' _ ↦ by ring
    simp_rw [hs1, ← Finset.sum_mul, ← Finset.mul_sum]
    have hs2 : ∑ m' ∈ Finset.range m, ((-1 : ℂ) ^ m' * ((m - 1).choose m' : ℂ)) *
        (-6 * ((m'.factorial : ℂ) * ((n + 1).factorial : ℂ) / ((m' + n + 2).factorial : ℂ)) *
          realSpaceChern P S) = -6 * (∑ m' ∈ Finset.range m, (-1 : ℂ) ^ m' *
          ((m - 1).choose m' : ℂ) * (((m'.factorial : ℂ) * ((n + 1).factorial : ℂ)) /
            ((m' + n + 2).factorial : ℂ))) * realSpaceChern P S := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun m' _ ↦ by ring
    rw [hs2, ← sub_mul, ← mul_sub, hbeta]; ring
  rwa [heval] at hlim

end PowerCommutator

/-! ### Section 2: Reflection Symmetry (Eq. 3.2) -/

section ReflectionSymmetry

private lemma DiskTripartition.AB_subset_D {S : SectorPartition} {R : ℝ}
    (T : DiskTripartition S R) : T.A_R ∪ T.B_R ⊆ T.D_R :=
  T.union_eq_D_R ▸ Finset.subset_union_left

private lemma DiskTripartition.BC_subset_D {S : SectorPartition} {R : ℝ}
    (T : DiskTripartition S R) : T.B_R ∪ T.C_R ⊆ T.D_R :=
  T.union_eq_D_R ▸ Finset.union_subset
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right

private lemma DiskTripartition.spF_AB_mul_BC {σ : Type*} {S : SectorPartition} {R : ℝ}
    (T : DiskTripartition S R) :
    (spF (T.A_R ∪ T.B_R) : EndH σ) * spF (T.B_R ∪ T.C_R) = spF T.B_R := by
  rw [spatialProj_mul_spatialProj]; congr 1; ext p
  have := Finset.disjoint_left.mp T.disjoint_CA
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_union]; tauto

private lemma DiskTripartition.spF_BC_mul_AB {σ : Type*} {S : SectorPartition} {R : ℝ}
    (T : DiskTripartition S R) :
    (spF (T.B_R ∪ T.C_R) : EndH σ) * spF (T.A_R ∪ T.B_R) = spF T.B_R := by
  rw [spatialProj_mul_spatialProj, Set.inter_comm, ← spatialProj_mul_spatialProj]
  exact T.spF_AB_mul_BC

private lemma spF_subset_l {σ : Type*} {F G : Finset (ℤ × ℤ)} (hFG : F ⊆ G) :
    (spF G : EndH σ) * spF F = spF F := by
  rw [spatialProj_mul_spatialProj, Set.inter_eq_right.mpr (Finset.coe_subset.mpr hFG)]

private lemma spF_subset_r {σ : Type*} {F G : Finset (ℤ × ℤ)} (hFG : F ⊆ G) :
    (spF F : EndH σ) * spF G = spF F := by
  rw [spatialProj_mul_spatialProj, Set.inter_eq_left.mpr (Finset.coe_subset.mpr hFG)]

private lemma spF_mul_restrictedProj_pow {σ : Type*} [Fintype σ]
    (Q : GappedProjector σ) (F : Finset (ℤ × ℤ)) (k : ℕ) :
    (spF F : EndH σ) * restrictedProj Q (F : Set (ℤ × ℤ)) ^ k =
      restrictedProj Q (F : Set (ℤ × ℤ)) ^ k * spF F :=
  (Commute.pow_right (by
    rw [Commute, SemiconjBy, restrictedProj_def]; dsimp only [spF]
    rw [← mul_assoc _ (_ * _), ← mul_assoc (spatialProj ↑F), spatialProj_idem,
      mul_assoc (_ * Q.op), spatialProj_idem]) k).eq

private lemma isTraceClassOp_restrictedProj_finset {σ : Type*} [Fintype σ]
    (Q : GappedProjector σ) (F : Finset (ℤ × ℤ)) :
    IsTraceClassOp (restrictedProj Q (F : Set (ℤ × ℤ))) := by
  rw [restrictedProj_def]; exact ((spatialProj_finset_mem_traceClass F).mul_right _).mul_right _

/-- Exact finite-disk boundary trace cancellation on the left spatial identity:
`\mathrm{Tr}(P_{ABC,R} [\Pi_{A_R \cup B_R}, P_{BC,R}^n]) = 0` for all `R` and all `n ≥ 1`. -/
theorem restrictedDisk_spatialProj_AB_comm_P_BC_trace {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) (R : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let T := diskTripartition S R
    let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
    ((restrictedProj P ↑T.D_R) *
      (spatialProj ↑(T.A_R ∪ T.B_R) * P_BC ^ n -
        P_BC ^ n * spatialProj ↑(T.A_R ∪ T.B_R))).operatorTrace = 0 := by
  intro T P_BC
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let PiD : EndH σ := spF T.D_R; let PiAB : EndH σ := spF (T.A_R ∪ T.B_R)
  let PiBC : EndH σ := spF (T.B_R ∪ T.C_R); let PiB : EndH σ := spF T.B_R
  let R_k : EndH σ := P_BC ^ k * PiBC
  have hP_BC : P_BC = PiBC * P.op * PiBC := restrictedProj_def P _
  have hR_comm : R_k = PiBC * P_BC ^ k := (spF_mul_restrictedProj_pow P _ k).symm
  have hD_R : PiD * R_k = R_k := by rw [hR_comm, ← mul_assoc, spF_subset_l T.BC_subset_D]
  have hR_D : R_k * PiD = R_k := by dsimp only [R_k]; rw [mul_assoc, spF_subset_r T.BC_subset_D]
  have hB_tc : IsTraceClassOp PiB := spatialProj_finset_mem_traceClass T.B_R
  have hR_tc : IsTraceClassOp R_k := by
    rw [hR_comm]; exact (spatialProj_finset_mem_traceClass (T.B_R ∪ T.C_R)).mul_right _
  have hBD : T.B_R ⊆ T.D_R := Finset.Subset.trans Finset.subset_union_right T.AB_subset_D
  rw [mul_sub,
    show restrictedProj P ↑T.D_R * (PiAB * P_BC ^ k.succ) = PiD * P.op * PiB * P.op * R_k by
      rw [restrictedProj_def, pow_succ']; nth_rw 1 [hP_BC]
      rw [show (PiD * P.op * PiD) * (PiAB * ((PiBC * P.op * PiBC) * P_BC ^ k)) =
          PiD * P.op * (PiD * (PiAB * PiBC)) * P.op * (PiBC * P_BC ^ k) by
          simp only [mul_assoc], T.spF_AB_mul_BC, spF_subset_l hBD, ← hR_comm],
    show restrictedProj P ↑T.D_R * (P_BC ^ k.succ * PiAB) = PiD * P.op * R_k * P.op * PiB by
      rw [restrictedProj_def, pow_succ]; nth_rw 2 [hP_BC]
      rw [show (PiD * P.op * PiD) * ((P_BC ^ k * (PiBC * P.op * PiBC)) * PiAB) =
          PiD * P.op * (PiD * R_k) * P.op * (PiBC * PiAB) by
          dsimp only [R_k]; simp only [mul_assoc], hD_R, T.spF_BC_mul_AB],
    operatorTrace_sub (hR_tc.mul_left _) (hB_tc.mul_left _), operatorTrace_mul_comm hR_tc,
    show R_k * (PiD * P.op * PiB * P.op) = ((R_k * PiD) * P.op) * (PiB * P.op) by
      simp only [mul_assoc], hR_D, operatorTrace_mul_comm hB_tc,
    show PiB * (PiD * P.op * R_k * P.op) = ((PiB * PiD) * P.op) * (R_k * P.op) by
      simp only [mul_assoc], spF_subset_r hBD,
    operatorTrace_mul_comm (hB_tc.mul_right P.op) (R_k * P.op), sub_self]

private lemma spatialProj_sub_restrictedProj_pow {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (Ω : Set (ℤ × ℤ)) {m : ℕ} (hm : 1 ≤ m) :
    (spatialProj Ω - restrictedProj P Ω) ^ m =
      spatialProj Ω + ∑ j ∈ Finset.Icc 1 m,
        ((-1 : ℂ) ^ j * (m.choose j : ℂ)) • (restrictedProj P Ω) ^ j := by
  let IΩ : EndH σ := spatialProj Ω; let PΩ : EndH σ := restrictedProj P Ω
  have hI_pow : ∀ k : ℕ, 1 ≤ k → IΩ ^ k = IΩ := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [IΩ]
      | succ k => rw [pow_succ, ih (by omega)]; exact spatialProj_idem Ω
  have hIP : IΩ * PΩ = PΩ ∧ PΩ * IΩ = PΩ := by
    dsimp only [IΩ, PΩ]; rw [restrictedProj_def]
    exact ⟨by rw [← mul_assoc, ← mul_assoc, spatialProj_idem],
      by rw [mul_assoc _ _ (spatialProj Ω), spatialProj_idem]⟩
  have hP_pow_I : ∀ b a : ℕ, 1 ≤ b → PΩ ^ b * IΩ ^ a = PΩ ^ b := fun b a hb ↦ by
    cases a with | zero => simp | succ a =>
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      rw [hI_pow (a + 1) (Nat.succ_pos a), pow_succ, mul_assoc, hIP.2]
  have hmul_nat : ∀ (A : EndH σ) (n : ℕ), A * (n : EndH σ) = (n : ℂ) • A := fun A n ↦ by
    induction n with | zero => simp | succ n ih => simp [Nat.cast_succ, mul_add, ih, add_smul]
  have hcomm : Commute (-PΩ) IΩ := by
    change (-PΩ) * IΩ = IΩ * (-PΩ); rw [neg_mul, mul_neg, hIP.1, hIP.2]
  change (IΩ - PΩ) ^ m = IΩ + _
  rw [sub_eq_add_neg, add_comm, hcomm.add_pow, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
    hI_pow m hm]
  rw [add_comm _ IΩ, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  congr 1; simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm 1 j, ← neg_one_smul ℂ PΩ, smul_pow, smul_mul_assoc,
    hP_pow_I (j + 1) (m - (j + 1)) (Nat.succ_pos j), hmul_nat, smul_smul,
    mul_comm (m.choose (j + 1) : ℂ)]

private lemma reflect_zero_case {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (c : ℂ) {m n : ℕ} (h : m = 0 ∨ n = 0) (D A B : ℝ → EndH σ) :
    Tendsto (fun R : ℝ ↦
      (12 * Real.pi * Complex.I) * (D R * (A R ^ m * B R ^ n - B R ^ n * A R ^ m)).operatorTrace)
      atTop (𝓝 (c * (1 / (m + n + 1 : ℂ) -
        ((m.factorial : ℂ) * (n.factorial : ℂ)) / ((m + n + 1).factorial : ℂ)) *
        realSpaceChern P S)) := by
  have hzero : ∀ R : ℝ, A R ^ m * B R ^ n - B R ^ n * A R ^ m = 0 := fun R ↦ by
    rcases h with rfl | rfl <;> simp
  simp_rw [hzero, mul_zero, ContinuousLinearMap.operatorTrace_zero, mul_zero,
    coeff_zero_of_or h, mul_zero, zero_mul]; exact tendsto_const_nhds

private lemma reflect_sub_comm_trace {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (F : Finset (ℤ × ℤ)) (Y D : EndH σ) {k : ℕ} (hk : 1 ≤ k) (hD_tc : IsTraceClassOp D)
    (hI_comm : (D * (spF F * Y - Y * spF F)).operatorTrace = 0) :
    (D * ((spF F - restrictedProj P (F : Set (ℤ × ℤ))) ^ k * Y -
      Y * (spF F - restrictedProj P (F : Set (ℤ × ℤ))) ^ k)).operatorTrace =
    ∑ j ∈ Finset.Icc 1 k, ((-1 : ℂ) ^ j * (k.choose j : ℂ)) *
      (D * ((restrictedProj P (F : Set (ℤ × ℤ))) ^ j * Y -
        Y * (restrictedProj P (F : Set (ℤ × ℤ))) ^ j)).operatorTrace := by
  let IΩ : EndH σ := spF F; let PΩ : EndH σ := restrictedProj P (F : Set (ℤ × ℤ))
  rw [spatialProj_sub_restrictedProj_pow P _ hk, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  have hsplit : (IΩ * Y + ∑ x ∈ Finset.Icc 1 k, ((-1 : ℂ) ^ x * (k.choose x : ℂ)) • PΩ ^ x * Y) -
      (Y * IΩ + ∑ x ∈ Finset.Icc 1 k, Y * (((-1 : ℂ) ^ x * (k.choose x : ℂ)) • PΩ ^ x)) =
      (IΩ * Y - Y * IΩ) + ∑ x ∈ Finset.Icc 1 k,
        ((-1 : ℂ) ^ x * (k.choose x : ℂ)) • (PΩ ^ x * Y - Y * PΩ ^ x) := by
    simp_rw [smul_mul_assoc, mul_smul_comm, smul_sub, Finset.sum_sub_distrib]; abel
  rw [hsplit, mul_add, operatorTrace_add (hD_tc.mul_right _) (hD_tc.mul_right _), hI_comm,
    zero_add, Finset.mul_sum,
    operatorTrace_sum_of_mem_traceClass _ _ (fun _ _ ↦ hD_tc.mul_right _)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm, operatorTrace_smul]

/-- **Left reflection symmetry (Eq. 3.2)**: replacing `P_{AB,R}` by `I_{AB,R} - P_{AB,R}`
flips the sign of the large-disk power commutator limit. -/
theorem restricted_commutator_reflect_left_tendsto {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) (m n : ℕ) :
    Tendsto (fun R : ℝ ↦
      let T := diskTripartition S R
      let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
      let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        ((I_AB - P_AB) ^ m * P_BC ^ n - P_BC ^ n * (I_AB - P_AB) ^ m)).operatorTrace)
      atTop (𝓝 (-6 * (1 / (m + n + 1 : ℂ) -
        ((m.factorial : ℂ) * (n.factorial : ℂ)) / ((m + n + 1).factorial : ℂ)) *
        realSpaceChern P S)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact reflect_zero_case P S (-6) (Or.inl rfl) _ _ _
  rcases eq_or_ne n 0 with rfl | hn0
  · exact reflect_zero_case P S (-6) (Or.inr rfl) _ _ _
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0; have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hrew : ∀ R : ℝ,
      let T := diskTripartition S R
      let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
      let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        ((I_AB - P_AB) ^ m * P_BC ^ n - P_BC ^ n * (I_AB - P_AB) ^ m)).operatorTrace =
      ∑ m' ∈ Finset.range (m + 1), ((-1 : ℂ) ^ m' * (m.choose m' : ℂ)) *
        ((12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
          (P_AB ^ m' * P_BC ^ n - P_BC ^ n * P_AB ^ m')).operatorTrace) := by
    intro R T I_AB P_AB P_BC
    rw [reflect_sub_comm_trace P (T.A_R ∪ T.B_R) (P_BC ^ n) (restrictedProj P ↑T.D_R) hm
        (isTraceClassOp_restrictedProj_finset P T.D_R)
        (restrictedDisk_spatialProj_AB_comm_P_BC_trace P S R hn),
      Finset.mul_sum, Finset.sum_range_succ', restrictedDisk_comm_zero_left P S R n, mul_zero,
      mul_zero, add_zero, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [add_comm 1 j]; ring
  have hsum := tendsto_finsetSum (Finset.range (m + 1)) fun m' _ ↦
    (tendsto_const_nhds (x := ((-1 : ℂ) ^ m' * (m.choose m' : ℂ)))).mul
      (restricted_commutator_power_tendsto P S m' n)
  rw [restricted_commutator_reflection_left_coeff hm n (realSpaceChern P S)] at hsum
  exact hsum.congr fun R ↦ (hrew R).symm

/-- **Right reflection symmetry (Eq. 3.2)**: replacing `P_{BC,R}` by `I_{BC,R} - P_{BC,R}`
flips the sign of the large-disk power commutator limit. -/
theorem restricted_commutator_reflect_right_tendsto {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) (m n : ℕ) :
    Tendsto (fun R : ℝ ↦
      let T := diskTripartition S R
      let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
      let I_BC := spatialProj ↑(T.B_R ∪ T.C_R); let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        (P_AB ^ m * (I_BC - P_BC) ^ n - (I_BC - P_BC) ^ n * P_AB ^ m)).operatorTrace)
      atTop (𝓝 (-6 * (1 / (m + n + 1 : ℂ) -
        ((m.factorial : ℂ) * (n.factorial : ℂ)) / ((m + n + 1).factorial : ℂ)) *
        realSpaceChern P S)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact reflect_zero_case P S (-6) (Or.inl rfl) _ _ _
  rcases eq_or_ne n 0 with rfl | hn0
  · exact reflect_zero_case P S (-6) (Or.inr rfl) _ _ _
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0; have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hrew : ∀ R : ℝ,
      let T := diskTripartition S R
      let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
      let I_BC := spatialProj ↑(T.B_R ∪ T.C_R); let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        (P_AB ^ m * (I_BC - P_BC) ^ n - (I_BC - P_BC) ^ n * P_AB ^ m)).operatorTrace =
      ∑ n' ∈ Finset.range (n + 1), ((-1 : ℂ) ^ n' * (n.choose n' : ℂ)) *
        ((12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
          (P_AB ^ m * P_BC ^ n' - P_BC ^ n' * P_AB ^ m)).operatorTrace) := by
    intro R T P_AB I_BC P_BC
    have hD_tc := isTraceClassOp_restrictedProj_finset P T.D_R
    have hI_comm : ((restrictedProj P ↑T.D_R) *
        (spF (T.B_R ∪ T.C_R) * P_AB ^ m - P_AB ^ m * spF (T.B_R ∪ T.C_R))).operatorTrace = 0 := by
      rw [← neg_sub (P_AB ^ m * spF (T.B_R ∪ T.C_R)), mul_neg,
        operatorTrace_neg (hD_tc.mul_right _),
        restrictedDisk_Q_AB_comm_spatialProj_BC_trace P S R hm, neg_zero]
    rw [← neg_sub ((I_BC - P_BC) ^ n * P_AB ^ m), mul_neg, operatorTrace_neg (hD_tc.mul_right _),
      reflect_sub_comm_trace P (T.B_R ∪ T.C_R) (P_AB ^ m) (restrictedProj P ↑T.D_R) hn hD_tc
        hI_comm,
      mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_range_succ',
      restrictedDisk_comm_zero_right P S R m, mul_zero, mul_zero, add_zero,
      ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← neg_sub (P_AB ^ m * P_BC ^ (1 + j)), mul_neg (restrictedProj P ↑T.D_R),
      operatorTrace_neg (hD_tc.mul_right _)]; simp only [add_comm 1 j]; ring
  have hsum := tendsto_finsetSum (Finset.range (n + 1)) fun n' _ ↦
    (tendsto_const_nhds (x := ((-1 : ℂ) ^ n' * (n.choose n' : ℂ)))).mul
      (restricted_commutator_power_tendsto P S m n')
  rw [restricted_commutator_reflection_right_coeff m hn (realSpaceChern P S)] at hsum
  exact hsum.congr fun R ↦ (hrew R).symm

/-- **Double reflection symmetry (Eq. 3.2)**: replacing both `P_{AB,R}` and `P_{BC,R}`
by `I_{AB,R} - P_{AB,R}` and `I_{BC,R} - P_{BC,R}` flips the sign twice, recovering
`+6 (1/(m+n+1) - m!n!/(m+n+1)!) ν(P)`. -/
theorem restricted_commutator_reflect_both_tendsto {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) (m n : ℕ) :
    Tendsto (fun R : ℝ ↦
      let T := diskTripartition S R
      let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
      let I_BC := spatialProj ↑(T.B_R ∪ T.C_R); let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        ((I_AB - P_AB) ^ m * (I_BC - P_BC) ^ n -
          (I_BC - P_BC) ^ n * (I_AB - P_AB) ^ m)).operatorTrace)
      atTop (𝓝 (6 * (1 / (m + n + 1 : ℂ) -
        ((m.factorial : ℂ) * (n.factorial : ℂ)) / ((m + n + 1).factorial : ℂ)) *
        realSpaceChern P S)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact reflect_zero_case P S 6 (Or.inl rfl) _ _ _
  rcases eq_or_ne n 0 with rfl | hn0
  · exact reflect_zero_case P S 6 (Or.inr rfl) _ _ _
  let Q := complementProjector P
  have hrew : ∀ R : ℝ,
      let T := diskTripartition S R
      let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
      let I_BC := spatialProj ↑(T.B_R ∪ T.C_R); let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        ((I_AB - P_AB) ^ m * (I_BC - P_BC) ^ n -
          (I_BC - P_BC) ^ n * (I_AB - P_AB) ^ m)).operatorTrace =
      -((12 * Real.pi * Complex.I) * ((restrictedProj Q ↑T.D_R) *
        (restrictedProj Q ↑(T.A_R ∪ T.B_R) ^ m * restrictedProj Q ↑(T.B_R ∪ T.C_R) ^ n -
          restrictedProj Q ↑(T.B_R ∪ T.C_R) ^ n *
            restrictedProj Q ↑(T.A_R ∪ T.B_R) ^ m)).operatorTrace) := by
    intro R T I_AB P_AB I_BC P_BC
    let Q_AB := restrictedProj Q ↑(T.A_R ∪ T.B_R); let Q_BC := restrictedProj Q ↑(T.B_R ∪ T.C_R)
    have hD_eq : restrictedProj P ↑T.D_R = spF T.D_R - restrictedProj Q ↑T.D_R := by
      rw [restrictedProj_complement P, sub_sub_cancel]
    have hQBC_tc : IsTraceClassOp (Q_BC ^ n) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [pow_succ']; exact (isTraceClassOp_restrictedProj_finset Q (T.B_R ∪ T.C_R)).mul_right _
    have hD_sp_QAB : spF T.D_R * Q_AB ^ m = Q_AB ^ m := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      dsimp only [Q_AB]; rw [pow_succ', restrictedProj_def Q]
      simp only [← mul_assoc]; rw [spF_subset_l T.AB_subset_D]
    have hD_sp_QBC : spF T.D_R * Q_BC ^ n = Q_BC ^ n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      dsimp only [Q_BC]; rw [pow_succ', restrictedProj_def Q]
      simp only [← mul_assoc]; rw [spF_subset_l T.BC_subset_D]
    have hcomm_tr :
        (spF T.D_R * (Q_AB ^ m * Q_BC ^ n - Q_BC ^ n * Q_AB ^ m)).operatorTrace = 0 := by
      rw [mul_sub, ← mul_assoc, hD_sp_QAB, ← mul_assoc, hD_sp_QBC]
      exact operatorTrace_comm_eq_zero (Q_AB ^ m) hQBC_tc
    have htr1 : IsTraceClassOp (spF T.D_R * (Q_AB ^ m * Q_BC ^ n - Q_BC ^ n * Q_AB ^ m)) :=
      (spatialProj_finset_mem_traceClass T.D_R).mul_right _
    have htr2 : IsTraceClassOp (restrictedProj Q ↑T.D_R *
        (Q_AB ^ m * Q_BC ^ n - Q_BC ^ n * Q_AB ^ m)) :=
      (isTraceClassOp_restrictedProj_finset Q T.D_R).mul_right _
    rw [← restrictedProj_complement P, ← restrictedProj_complement P]
    change (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        (Q_AB ^ m * Q_BC ^ n - Q_BC ^ n * Q_AB ^ m)).operatorTrace =
      -((12 * Real.pi * Complex.I) * ((restrictedProj Q ↑T.D_R) *
        (Q_AB ^ m * Q_BC ^ n - Q_BC ^ n * Q_AB ^ m)).operatorTrace)
    rw [hD_eq, sub_mul, operatorTrace_sub htr1 htr2, hcomm_tr, zero_sub, mul_neg]
  simp_rw [hrew]
  simpa [Q, realSpaceChern_complement P S] using (restricted_commutator_power_tendsto Q S m n).neg

end ReflectionSymmetry

/-! ### Section 3: Unconditional Iterated Mercator Truncation Limits (Eq. 3.3) -/

section MercatorTruncation

/-- Finite-order Mercator series truncation
`-\sum_{k=0}^{M-1} \frac{1}{k+1} X^{k+1}` approximating `\ln(I_\Omega - X)`. -/
def mercatorTrunc {σ : Type*} (M : ℕ)
    (X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  -∑ k ∈ Finset.range M, ((1 : ℂ) / (k + 1 : ℂ)) • X ^ (k + 1)

theorem mercatorTrunc_def {σ : Type*} (M : ℕ)
    (X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    mercatorTrunc M X = -∑ k ∈ Finset.range M, ((1 : ℂ) / (k + 1 : ℂ)) • X ^ (k + 1) := by
  rw [mercatorTrunc]

private lemma single_log_coeff_real_hasSum :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ) *
      (6 * (1 / (k + 3 : ℝ) - 1 / ((k + 2 : ℝ) * (k + 3 : ℝ))))) 3 := by
  have htsum : ∑' k : ℕ, (1 : ℝ) / (k + 1 : ℝ) *
      (6 * (1 / (k + 3 : ℝ) - 1 / ((k + 2 : ℝ) * (k + 3 : ℝ)))) = 3 := by
    linarith [log_commutator_coeff_single]
  have hdom : Summable fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ) *
      (6 * (1 / (k + 3 : ℝ) - 1 / ((k + 2 : ℝ) * (k + 3 : ℝ)))) := by
    have heq : (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ) *
        (6 * (1 / (k + 3 : ℝ) - 1 / ((k + 2 : ℝ) * (k + 3 : ℝ))))) =
        fun k : ℕ ↦ 6 * (1 / ((k + 2 : ℝ) * (k + 3 : ℝ))) := by
      ext k; have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
      have h3 : (k + 3 : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2, h3]; ring
    rw [heq]
    refine ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
      (fun (a b : ℕ) (h : a + 2 = b + 2) ↦ Nat.add_right_cancel h)).mul_left 6 |>.of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, Real.rpow_two, inv_eq_one_div]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hs := hdom.hasSum; rwa [htsum] at hs

private lemma single_log_coeff_term_eq (k : ℕ) (ν : ℂ) :
    ((1 : ℂ) / (k + 1 : ℂ)) *
      (6 * (1 / ((k + 1 : ℕ) + (1 : ℕ) + 1 : ℂ) -
        (((k + 1).factorial : ℂ) * ((1 : ℕ).factorial : ℂ)) /
          (((k + 1) + 1 + 1).factorial : ℂ)) * ν) =
    (((1 : ℝ) / (k + 1 : ℝ) *
      (6 * (1 / (k + 3 : ℝ) - 1 / ((k + 2 : ℝ) * (k + 3 : ℝ)))) : ℝ) : ℂ) * ν := by
  have h1 : (k + 1 : ℂ) ≠ 0 := by positivity
  have h2 : (k + 2 : ℂ) ≠ 0 := by positivity
  have h3 : (k + 3 : ℂ) ≠ 0 := by positivity
  have hfac : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show (k + 1) + 1 + 1 = k + 3 by omega, Nat.factorial_succ (k + 2),
    Nat.factorial_succ (k + 1)]; push_cast; field_simp [h1, h2, h3, hfac]; ring

private lemma single_log_coeff_complex_tendsto (ν : ℂ) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, ((1 : ℂ) / (k + 1 : ℂ)) *
      (6 * (1 / ((k + 1 : ℕ) + (1 : ℕ) + 1 : ℂ) -
        (((k + 1).factorial : ℂ) * ((1 : ℕ).factorial : ℂ)) /
          (((k + 1) + 1 + 1).factorial : ℂ)) * ν)) atTop (𝓝 (3 * ν)) := by
  simp_rw [single_log_coeff_term_eq, ← Finset.sum_mul]
  simpa only [Function.comp_apply, Complex.ofReal_sum, Complex.ofReal_ofNat] using
    ((Complex.continuous_ofReal.tendsto 3).comp
      single_log_coeff_real_hasSum.tendsto_sum_nat).mul_const ν

private lemma mercatorTrunc_comm_left_rew {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (R : ℝ) (M : ℕ) (X Y : EndH σ) :
    let T := diskTripartition S R
    ((restrictedProj P ↑T.D_R) * (mercatorTrunc M X * Y - Y * mercatorTrunc M X)).operatorTrace =
    -∑ k ∈ Finset.range M, ((1 : ℂ) / (k + 1 : ℂ)) *
      ((restrictedProj P ↑T.D_R) * (X ^ (k + 1) * Y - Y * X ^ (k + 1))).operatorTrace := by
  intro T; have hD_tc := isTraceClassOp_restrictedProj_finset P T.D_R
  have halg : (-∑ k ∈ Finset.range M, ((1 : ℂ) / (k + 1 : ℂ)) • X ^ (k + 1)) * Y -
        Y * (-∑ k ∈ Finset.range M, ((1 : ℂ) / (k + 1 : ℂ)) • X ^ (k + 1)) =
      -(∑ k ∈ Finset.range M, ((1 : ℂ) / (k + 1 : ℂ)) • (X ^ (k + 1) * Y - Y * X ^ (k + 1))) := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rw [mercatorTrunc_def, halg, mul_neg, operatorTrace_neg (hD_tc.mul_right _), Finset.mul_sum,
    operatorTrace_sum_of_mem_traceClass _ _ (fun _ _ ↦ hD_tc.mul_right _)]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, operatorTrace_smul]

private lemma singleLog_trunc_branch {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (X : ℝ → EndH σ) (sgn : ℂ)
    (hpow : ∀ k : ℕ, Tendsto (fun R : ℝ ↦
      let T := diskTripartition S R; let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        (X R ^ (k + 1) * P_BC - P_BC * X R ^ (k + 1))).operatorTrace)
      atTop (𝓝 (sgn * 6 * (1 / ((k + 1 : ℕ) + (1 : ℕ) + 1 : ℂ) -
        (((k + 1).factorial : ℂ) * ((1 : ℕ).factorial : ℂ)) /
          (((k + 1) + 1 + 1).factorial : ℂ)) * realSpaceChern P S))) (M : ℕ) :
    Tendsto (fun R : ℝ ↦
      let T := diskTripartition S R; let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        (mercatorTrunc M (X R) * P_BC - P_BC * mercatorTrunc M (X R))).operatorTrace)
      atTop (𝓝 (-sgn * ∑ k ∈ Finset.range M, ((1 : ℂ) / (k + 1 : ℂ)) *
        (6 * (1 / ((k + 1 : ℕ) + (1 : ℕ) + 1 : ℂ) -
          (((k + 1).factorial : ℂ) * ((1 : ℕ).factorial : ℂ)) /
            (((k + 1) + 1 + 1).factorial : ℂ)) * realSpaceChern P S))) := by
  have hsum := tendsto_finsetSum (Finset.range M) fun k _ ↦
    (tendsto_const_nhds (x := -((1 : ℂ) / (k + 1 : ℂ)))).mul (hpow k)
  rw [show ∑ k ∈ Finset.range M, (-((1 : ℂ) / (k + 1 : ℂ))) *
        (sgn * 6 * (1 / ((k + 1 : ℕ) + (1 : ℕ) + 1 : ℂ) -
          (((k + 1).factorial : ℂ) * ((1 : ℕ).factorial : ℂ)) /
            (((k + 1) + 1 + 1).factorial : ℂ)) * realSpaceChern P S) =
      -sgn * ∑ k ∈ Finset.range M, ((1 : ℂ) / (k + 1 : ℂ)) *
        (6 * (1 / ((k + 1 : ℕ) + (1 : ℕ) + 1 : ℂ) -
          (((k + 1).factorial : ℂ) * ((1 : ℕ).factorial : ℂ)) /
            (((k + 1) + 1 + 1).factorial : ℂ)) * realSpaceChern P S) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring] at hsum
  refine hsum.congr fun R ↦ ?_; dsimp only
  rw [mercatorTrunc_comm_left_rew, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Unconditional iterated single-logarithm truncation limit (`R → ∞`, then `M → ∞`) for
`ln P_{AB,R} ≈ mercatorTrunc M (I_{AB,R} - P_{AB,R})` (Eq. 3.3): converges to `+3 ν(P)`. -/
theorem restricted_single_log_trunc_P_tendsto {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    let L : ℕ → ℂ := fun M ↦ ∑ k ∈ Finset.range M,
      ((1 : ℂ) / (k + 1 : ℂ)) *
        (6 * (1 / ((k + 1 : ℕ) + (1 : ℕ) + 1 : ℂ) -
          (((k + 1).factorial : ℂ) * ((1 : ℕ).factorial : ℂ)) /
            (((k + 1) + 1 + 1).factorial : ℂ)) * realSpaceChern P S)
    (∀ M : ℕ, Tendsto (fun R : ℝ ↦
      let T := diskTripartition S R
      let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
      let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        (mercatorTrunc M (I_AB - P_AB) * P_BC -
          P_BC * mercatorTrunc M (I_AB - P_AB))).operatorTrace)
      atTop (𝓝 (L M))) ∧
    Tendsto L atTop (𝓝 (3 * realSpaceChern P S)) := by
  intro L; refine ⟨fun M ↦ ?_, single_log_coeff_complex_tendsto (realSpaceChern P S)⟩
  let X : ℝ → EndH σ := fun R ↦ let T := diskTripartition S R
    spF (T.A_R ∪ T.B_R) - restrictedProj P ↑(T.A_R ∪ T.B_R)
  simpa only [L, X, spF, neg_neg, one_mul] using singleLog_trunc_branch P S X (-1) (fun k ↦ by
    simpa only [X, spF, pow_one, neg_mul, one_mul] using
      restricted_commutator_reflect_left_tendsto P S (k + 1) 1) M

/-- Unconditional iterated single-logarithm truncation limit (`R → ∞`, then `M → ∞`) for
`ln(I_{AB,R} - P_{AB,R}) ≈ mercatorTrunc M P_{AB,R}` (Eq. 3.3): converges to `-3 ν(P)`. -/
theorem restricted_single_log_trunc_oneSub_tendsto {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    let L : ℕ → ℂ := fun M ↦ -∑ k ∈ Finset.range M,
      ((1 : ℂ) / (k + 1 : ℂ)) *
        (6 * (1 / ((k + 1 : ℕ) + (1 : ℕ) + 1 : ℂ) -
          (((k + 1).factorial : ℂ) * ((1 : ℕ).factorial : ℂ)) /
            (((k + 1) + 1 + 1).factorial : ℂ)) * realSpaceChern P S)
    (∀ M : ℕ, Tendsto (fun R : ℝ ↦
      let T := diskTripartition S R
      let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
      let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
        (mercatorTrunc M P_AB * P_BC - P_BC * mercatorTrunc M P_AB)).operatorTrace)
      atTop (𝓝 (L M))) ∧
    Tendsto L atTop (𝓝 (-3 * realSpaceChern P S)) := by
  intro L; refine ⟨fun M ↦ ?_, by simpa [L, neg_mul] using
    (single_log_coeff_complex_tendsto (realSpaceChern P S)).neg⟩
  let X : ℝ → EndH σ := fun R ↦
    restrictedProj P ↑((diskTripartition S R).A_R ∪ (diskTripartition S R).B_R)
  simpa only [L, X, neg_mul, one_mul] using singleLog_trunc_branch P S X 1 (fun k ↦ by
    simpa only [X, pow_one, one_mul] using restricted_commutator_power_tendsto P S (k + 1) 1) M

/-- Combined unconditional iterated single-logarithm truncation limits (Eq. 3.3):
both `ln P_{AB,R}` (`+3 ν(P)`) and `ln(I_{AB,R} - P_{AB,R})` (`-3 ν(P)`). -/
theorem restricted_single_log_trunc_tendsto {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    (∃ L_P : ℕ → ℂ,
      (∀ M : ℕ, Tendsto (fun R : ℝ ↦
        let T := diskTripartition S R
        let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
        let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
        (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
          (mercatorTrunc M (I_AB - P_AB) * P_BC -
            P_BC * mercatorTrunc M (I_AB - P_AB))).operatorTrace)
        atTop (𝓝 (L_P M))) ∧
      Tendsto L_P atTop (𝓝 (3 * realSpaceChern P S))) ∧
    (∃ L_Q : ℕ → ℂ,
      (∀ M : ℕ, Tendsto (fun R : ℝ ↦
        let T := diskTripartition S R
        let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
        let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
        (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
          (mercatorTrunc M P_AB * P_BC - P_BC * mercatorTrunc M P_AB)).operatorTrace)
        atTop (𝓝 (L_Q M))) ∧
      Tendsto L_Q atTop (𝓝 (-3 * realSpaceChern P S))) :=
  ⟨⟨_, restricted_single_log_trunc_P_tendsto P S⟩,
   ⟨_, restricted_single_log_trunc_oneSub_tendsto P S⟩⟩

private def doubleLogCoeffReal (p : ℕ × ℕ) : ℝ :=
  ((1 : ℝ) / ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ))) *
    (6 * (1 / (p.1 + p.2 + 3 : ℝ) -
      ((p.1 + 1).factorial * (p.2 + 1).factorial : ℝ) / ((p.1 + p.2 + 3).factorial : ℝ)))

private lemma doubleLogCoeffReal_nonneg (p : ℕ × ℕ) : 0 ≤ doubleLogCoeffReal p := by
  dsimp only [doubleLogCoeffReal]
  refine mul_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr ?_))
  have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add (p.1 + 1) (p.2 + 1)
  rw [show p.1 + 1 + (p.2 + 1) = p.1 + p.2 + 2 by omega] at hdvd
  have hle : (p.1 + p.2 + 3) * ((p.1 + 1).factorial * (p.2 + 1).factorial) ≤
      (p.1 + p.2 + 3).factorial :=
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)).trans_eq
      (Nat.factorial_succ _).symm
  have hleR : (p.1 + p.2 + 3 : ℝ) * ((p.1 + 1).factorial * (p.2 + 1).factorial : ℝ) ≤
      ((p.1 + p.2 + 3).factorial : ℝ) := by exact_mod_cast hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

private lemma summable_doubleLogCoeffReal : Summable doubleLogCoeffReal := by
  have h1d : Summable (fun n : ℕ ↦ ((n + 1 : ℝ)) ^ (-(3 / 2 : ℝ))) := by
    refine ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      (fun (a b : ℕ) (h : a + 1 = b + 1) ↦ Nat.add_right_cancel h)).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  refine ((h1d.mul_of_nonneg h1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
    3).of_nonneg_of_le doubleLogCoeffReal_nonneg fun p ↦ ?_
  let a : ℝ := (p.1 : ℝ) + 1; let b : ℝ := (p.2 : ℝ) + 1
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have ham : 2 * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) ≤ a + b := by
    have ha1 : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by rw [← Real.rpow_two, ← Real.rpow_mul ha.le]; norm_num
    have hb1 : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by rw [← Real.rpow_two, ← Real.rpow_mul hb.le]; norm_num
    linarith [sq_nonneg (a ^ (1 / 2 : ℝ) - b ^ (1 / 2 : ℝ)), ha1, hb1]
  have hrpow3 : ∀ x : ℝ, 0 < x → x * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := fun x hx ↦ by
    nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; norm_num
  have hden : 2 * (a ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ)) ≤ a * b * (p.1 + p.2 + 3 : ℝ) :=
    calc 2 * (a ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ))
        = (a * b) * (2 * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ))) := by
          rw [← hrpow3 a ha, ← hrpow3 b hb]; ring
      _ ≤ (a * b) * (a + b) := by gcongr
      _ ≤ (a * b) * (p.1 + p.2 + 3 : ℝ) := mul_le_mul_of_nonneg_left
          (by dsimp only [a, b]; linarith) (by positivity)
  have hinv_le : 6 / (a * b * (p.1 + p.2 + 3 : ℝ)) ≤
      3 * (a ^ (-(3 / 2 : ℝ)) * b ^ (-(3 / 2 : ℝ))) := by
    rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, ← mul_inv, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hle1 : doubleLogCoeffReal p ≤ 6 / (a * b * (p.1 + p.2 + 3 : ℝ)) := by
    dsimp only [doubleLogCoeffReal]
    have hfac_nn : 0 ≤ ((p.1 + 1).factorial * (p.2 + 1).factorial : ℝ) /
        ((p.1 + p.2 + 3).factorial : ℝ) := by positivity
    calc (1 / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) *
          (6 * (1 / ((p.1 : ℝ) + p.2 + 3) - ((p.1 + 1).factorial * (p.2 + 1).factorial : ℝ) /
            ((p.1 + p.2 + 3).factorial : ℝ)))
        ≤ (1 / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) * (6 * (1 / ((p.1 : ℝ) + p.2 + 3))) := by
          gcongr; linarith
      _ = 6 / (a * b * (p.1 + p.2 + 3 : ℝ)) := by dsimp only [a, b]; field_simp
  exact hle1.trans hinv_le

private lemma doubleLogCoeffReal_hasSum : HasSum doubleLogCoeffReal (Real.pi ^ 2) := by
  have htsum : ∑' p : ℕ × ℕ, doubleLogCoeffReal p = Real.pi ^ 2 := by
    rw [summable_doubleLogCoeffReal.tsum_prod]; exact log_commutator_coeff_double
  have hs := summable_doubleLogCoeffReal.hasSum; rwa [htsum] at hs

private lemma doubleLog_coeff_term_eq (sgn : ℂ) (j k : ℕ) (ν : ℂ) :
    ((1 : ℂ) / ((j + 1 : ℂ) * (k + 1 : ℂ))) *
      (sgn * (6 * (1 / ((j + 1 : ℕ) + (k + 1 : ℕ) + 1 : ℂ) -
        (((j + 1).factorial : ℂ) * ((k + 1).factorial : ℂ)) /
          (((j + 1) + (k + 1) + 1).factorial : ℂ)) * ν)) =
    sgn * ((doubleLogCoeffReal (j, k) : ℝ) : ℂ) * ν := by
  dsimp only [doubleLogCoeffReal]
  rw [show (j + 1) + (k + 1) + 1 = j + k + 3 by omega]; push_cast; ring

private lemma doubleLog_rect_tendsto (sgn : ℂ) (ν : ℂ) :
    Tendsto (fun M : ℕ × ℕ ↦ ∑ j ∈ Finset.range M.1, ∑ k ∈ Finset.range M.2,
      ((1 : ℂ) / ((j + 1 : ℂ) * (k + 1 : ℂ))) *
        (sgn * (6 * (1 / ((j + 1 : ℕ) + (k + 1 : ℕ) + 1 : ℂ) -
          (((j + 1).factorial : ℂ) * ((k + 1).factorial : ℂ)) /
            (((j + 1) + (k + 1) + 1).factorial : ℂ)) * ν)))
      (atTop ×ˢ atTop) (𝓝 (sgn * Real.pi ^ 2 * ν)) := by
  have hrect : Tendsto (fun M : ℕ × ℕ ↦ Finset.range M.1 ×ˢ Finset.range M.2)
      (atTop ×ˢ atTop) atTop := by
    rw [tendsto_atTop]; intro S
    refine eventually_prod_iff.mpr ⟨_, eventually_ge_atTop (S.sup Prod.fst + 1),
      _, eventually_ge_atTop (S.sup Prod.snd + 1), fun {m₁} hm₁ {m₂} hm₂ p hp ↦ ?_⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := Prod.fst) hp) hm₁),
       Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := Prod.snd) hp) hm₂)⟩
  have hcomplex : Tendsto (fun S : Finset (ℕ × ℕ) ↦ ∑ p ∈ S, (doubleLogCoeffReal p : ℂ))
      atTop (𝓝 (Real.pi ^ 2 : ℂ)) := by
    have h0 := doubleLogCoeffReal_hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous
    rw [HasSum, SummationFilter.unconditional_filter] at h0
    simpa [Function.comp_def] using h0
  refine ((hcomplex.comp hrect).const_mul sgn |>.mul_const ν).congr'
    (Eventually.of_forall fun M ↦ ?_)
  dsimp only [Function.comp_apply]; rw [← Finset.sum_product']
  simp_rw [doubleLog_coeff_term_eq, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma doubleLog_comm_rew {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (R : ℝ) (M₁ M₂ : ℕ) (X₁ X₂ : EndH σ) :
    let T := diskTripartition S R
    ((restrictedProj P ↑T.D_R) * (mercatorTrunc M₁ X₁ * mercatorTrunc M₂ X₂ -
      mercatorTrunc M₂ X₂ * mercatorTrunc M₁ X₁)).operatorTrace =
    ∑ j ∈ Finset.range M₁, ∑ k ∈ Finset.range M₂, ((1 : ℂ) / ((j + 1 : ℂ) * (k + 1 : ℂ))) *
      ((restrictedProj P ↑T.D_R) *
        (X₁ ^ (j + 1) * X₂ ^ (k + 1) - X₂ ^ (k + 1) * X₁ ^ (j + 1))).operatorTrace := by
  intro T; have hD_tc := isTraceClassOp_restrictedProj_finset P T.D_R
  have hprod2 : (∑ k ∈ Finset.range M₂, ((1 : ℂ) / (k + 1 : ℂ)) • X₂ ^ (k + 1)) *
        (∑ j ∈ Finset.range M₁, ((1 : ℂ) / (j + 1 : ℂ)) • X₁ ^ (j + 1)) =
      ∑ j ∈ Finset.range M₁, ∑ k ∈ Finset.range M₂,
        ((1 : ℂ) / ((j + 1 : ℂ) * (k + 1 : ℂ))) • (X₂ ^ (k + 1) * X₁ ^ (j + 1)) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_comm ((1 : ℂ) / (k + 1 : ℂ)), one_div_mul_one_div]
  have halg : (-∑ j ∈ Finset.range M₁, ((1 : ℂ) / (j + 1 : ℂ)) • X₁ ^ (j + 1)) *
        (-∑ k ∈ Finset.range M₂, ((1 : ℂ) / (k + 1 : ℂ)) • X₂ ^ (k + 1)) -
      (-∑ k ∈ Finset.range M₂, ((1 : ℂ) / (k + 1 : ℂ)) • X₂ ^ (k + 1)) *
        (-∑ j ∈ Finset.range M₁, ((1 : ℂ) / (j + 1 : ℂ)) • X₁ ^ (j + 1)) =
      ∑ j ∈ Finset.range M₁, ∑ k ∈ Finset.range M₂,
        ((1 : ℂ) / ((j + 1 : ℂ) * (k + 1 : ℂ))) •
          (X₁ ^ (j + 1) * X₂ ^ (k + 1) - X₂ ^ (k + 1) * X₁ ^ (j + 1)) := by
    rw [neg_mul_neg, neg_mul_neg, hprod2, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, one_div_mul_one_div, smul_sub]
  rw [mercatorTrunc_def, mercatorTrunc_def, halg, Finset.mul_sum,
    operatorTrace_sum_of_mem_traceClass _ _ (fun _ _ ↦ hD_tc.mul_right _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, operatorTrace_sum_of_mem_traceClass _ _ (fun _ _ ↦ hD_tc.mul_right _)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, operatorTrace_smul]

private lemma doubleLog_trunc_branch {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (X₁ X₂ : ℝ → EndH σ) (sgn : ℂ)
    (hpow : ∀ j k : ℕ, Tendsto (fun R : ℝ ↦
      (12 * Real.pi * Complex.I) * ((restrictedProj P ↑(diskTripartition S R).D_R) *
        (X₁ R ^ (j + 1) * X₂ R ^ (k + 1) - X₂ R ^ (k + 1) * X₁ R ^ (j + 1))).operatorTrace)
      atTop (𝓝 (sgn * 6 * (1 / ((j + 1 : ℕ) + (k + 1 : ℕ) + 1 : ℂ) -
        (((j + 1).factorial : ℂ) * ((k + 1).factorial : ℂ)) /
          (((j + 1) + (k + 1) + 1).factorial : ℂ)) * realSpaceChern P S))) :
    ∃ L : ℕ × ℕ → ℂ,
      (∀ M₁ M₂ : ℕ, Tendsto (fun R : ℝ ↦ (12 * Real.pi * Complex.I) *
        ((restrictedProj P ↑(diskTripartition S R).D_R) *
          (mercatorTrunc M₁ (X₁ R) * mercatorTrunc M₂ (X₂ R) -
            mercatorTrunc M₂ (X₂ R) * mercatorTrunc M₁ (X₁ R))).operatorTrace)
        atTop (𝓝 (L (M₁, M₂)))) ∧
      Tendsto L (atTop ×ˢ atTop) (𝓝 (sgn * Real.pi ^ 2 * realSpaceChern P S)) := by
  let L : ℕ × ℕ → ℂ := fun M ↦ ∑ j ∈ Finset.range M.1, ∑ k ∈ Finset.range M.2,
    ((1 : ℂ) / ((j + 1 : ℂ) * (k + 1 : ℂ))) *
      (sgn * (6 * (1 / ((j + 1 : ℕ) + (k + 1 : ℕ) + 1 : ℂ) -
        (((j + 1).factorial : ℂ) * ((k + 1).factorial : ℂ)) /
          (((j + 1) + (k + 1) + 1).factorial : ℂ)) * realSpaceChern P S))
  refine ⟨L, fun M₁ M₂ ↦ ?_, doubleLog_rect_tendsto sgn (realSpaceChern P S)⟩
  have hsum := tendsto_finsetSum (Finset.range M₁) fun j _ ↦
    tendsto_finsetSum (Finset.range M₂) fun k _ ↦
      (tendsto_const_nhds (x := ((1 : ℂ) / ((j + 1 : ℂ) * (k + 1 : ℂ))))).mul (hpow j k)
  rw [show ∑ j ∈ Finset.range M₁, ∑ k ∈ Finset.range M₂,
        ((1 : ℂ) / ((j + 1 : ℂ) * (k + 1 : ℂ))) *
          (sgn * 6 * (1 / ((j + 1 : ℕ) + (k + 1 : ℕ) + 1 : ℂ) -
            (((j + 1).factorial : ℂ) * ((k + 1).factorial : ℂ)) /
              (((j + 1) + (k + 1) + 1).factorial : ℂ)) * realSpaceChern P S) = L (M₁, M₂) by
    dsimp only [L]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring]
    at hsum
  refine hsum.congr fun R ↦ ?_; rw [doubleLog_comm_rew, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Unconditional iterated double-logarithm truncation limits (Eq. 3.3) for all four
sign combinations of `(P_{AB}, I_{AB} - P_{AB})` and `(P_{BC}, I_{BC} - P_{BC})`. -/
theorem restricted_double_log_trunc_tendsto {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (S : SectorPartition) :
    (∃ L : ℕ × ℕ → ℂ,
      (∀ M₁ M₂ : ℕ, Tendsto (fun R : ℝ ↦
        let T := diskTripartition S R
        let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
        let I_BC := spatialProj ↑(T.B_R ∪ T.C_R); let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
        (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
          (mercatorTrunc M₁ (I_AB - P_AB) * mercatorTrunc M₂ (I_BC - P_BC) -
            mercatorTrunc M₂ (I_BC - P_BC) * mercatorTrunc M₁ (I_AB - P_AB))).operatorTrace)
        atTop (𝓝 (L (M₁, M₂)))) ∧
      Tendsto L (atTop ×ˢ atTop) (𝓝 (Real.pi ^ 2 * realSpaceChern P S))) ∧
    (∃ L : ℕ × ℕ → ℂ,
      (∀ M₁ M₂ : ℕ, Tendsto (fun R : ℝ ↦
        let T := diskTripartition S R
        let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
        let I_BC := spatialProj ↑(T.B_R ∪ T.C_R); let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
        (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
          (mercatorTrunc M₁ P_AB * mercatorTrunc M₂ (I_BC - P_BC) -
            mercatorTrunc M₂ (I_BC - P_BC) * mercatorTrunc M₁ P_AB)).operatorTrace)
        atTop (𝓝 (L (M₁, M₂)))) ∧
      Tendsto L (atTop ×ˢ atTop) (𝓝 (-(Real.pi ^ 2 * realSpaceChern P S)))) ∧
    (∃ L : ℕ × ℕ → ℂ,
      (∀ M₁ M₂ : ℕ, Tendsto (fun R : ℝ ↦
        let T := diskTripartition S R
        let I_AB := spatialProj ↑(T.A_R ∪ T.B_R); let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
        let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
        (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
          (mercatorTrunc M₁ (I_AB - P_AB) * mercatorTrunc M₂ P_BC -
            mercatorTrunc M₂ P_BC * mercatorTrunc M₁ (I_AB - P_AB))).operatorTrace)
        atTop (𝓝 (L (M₁, M₂)))) ∧
      Tendsto L (atTop ×ˢ atTop) (𝓝 (-(Real.pi ^ 2 * realSpaceChern P S)))) ∧
    (∃ L : ℕ × ℕ → ℂ,
      (∀ M₁ M₂ : ℕ, Tendsto (fun R : ℝ ↦
        let T := diskTripartition S R
        let P_AB := restrictedProj P ↑(T.A_R ∪ T.B_R)
        let P_BC := restrictedProj P ↑(T.B_R ∪ T.C_R)
        (12 * Real.pi * Complex.I) * ((restrictedProj P ↑T.D_R) *
          (mercatorTrunc M₁ P_AB * mercatorTrunc M₂ P_BC -
            mercatorTrunc M₂ P_BC * mercatorTrunc M₁ P_AB)).operatorTrace)
        atTop (𝓝 (L (M₁, M₂)))) ∧
      Tendsto L (atTop ×ˢ atTop) (𝓝 (Real.pi ^ 2 * realSpaceChern P S))) := by
  let P_AB : ℝ → EndH σ := fun R ↦ restrictedProj P
    ↑((diskTripartition S R).A_R ∪ (diskTripartition S R).B_R)
  let Q_AB : ℝ → EndH σ := fun R ↦
    spF ((diskTripartition S R).A_R ∪ (diskTripartition S R).B_R) - P_AB R
  let P_BC : ℝ → EndH σ := fun R ↦ restrictedProj P
    ↑((diskTripartition S R).B_R ∪ (diskTripartition S R).C_R)
  let Q_BC : ℝ → EndH σ := fun R ↦
    spF ((diskTripartition S R).B_R ∪ (diskTripartition S R).C_R) - P_BC R
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Q_AB, P_AB, Q_BC, P_BC, spF, one_mul] using
      doubleLog_trunc_branch P S Q_AB Q_BC 1 fun j k ↦ by
        simpa only [Q_AB, P_AB, Q_BC, P_BC, spF, one_mul] using
          restricted_commutator_reflect_both_tendsto P S (j + 1) (k + 1)
  · simpa only [Q_AB, P_AB, Q_BC, P_BC, spF, neg_mul, one_mul] using
      doubleLog_trunc_branch P S P_AB Q_BC (-1) fun j k ↦ by
        simpa only [P_AB, Q_BC, P_BC, spF, neg_mul, one_mul] using
          restricted_commutator_reflect_right_tendsto P S (j + 1) (k + 1)
  · simpa only [Q_AB, P_AB, Q_BC, P_BC, spF, neg_mul, one_mul] using
      doubleLog_trunc_branch P S Q_AB P_BC (-1) fun j k ↦ by
        simpa only [Q_AB, P_AB, P_BC, spF, neg_mul, one_mul] using
          restricted_commutator_reflect_left_tendsto P S (j + 1) (k + 1)
  · simpa only [P_AB, P_BC, one_mul] using doubleLog_trunc_branch P S P_AB P_BC 1 fun j k ↦ by
      simpa only [P_AB, P_BC, one_mul] using restricted_commutator_power_tendsto P S (j + 1) (k + 1)

end MercatorTruncation

/-! ### Section 4: Exact Fixed-Disk Mercator Series Expansions and Tannery Convergence -/

section ExactLogAndTannery

private lemma hasSum_finset_sum {ι G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] (s : Finset ι) (f : ι → ℕ → G) (L : ι → G)
    (hf : ∀ i ∈ s, HasSum (f i) (L i)) :
    HasSum (fun k : ℕ ↦ ∑ i ∈ s, f i k) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma embedFinsetMatrix_pow {σ : Type*} [DecidableEq σ] (Ω : Finset (LatticeSite σ))
    (M : Matrix Ω Ω ℂ) : ∀ n : ℕ, n ≠ 0 →
    embedFinsetMatrix Ω (M ^ n) = (embedFinsetMatrix Ω M) ^ n
  | 0, hn => absurd rfl hn
  | 1, _ => by simp
  | n + 2, _ => by
    rw [pow_succ M, embedFinsetMatrix_mul, embedFinsetMatrix_pow Ω M (n + 1) (Nat.succ_ne_zero n),
      ← pow_succ]

private lemma hermitian_pow_succ_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hUU' : star U * U = 1) (d : ι → ℝ) :
    ∀ k : ℕ, (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * star U) ^ (k + 1) =
      U * Matrix.diagonal (fun i ↦ ((d i ^ (k + 1) : ℝ) : ℂ)) * star U := fun k ↦ by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU', Matrix.one_mul,
      ← Matrix.mul_assoc _ _ (star U), Matrix.diagonal_mul_diagonal]
    congr 2; ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp [pow_succ]

private lemma mercator_scalar_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ -((1 : ℂ) / (k + 1 : ℂ)) * ((x ^ (k + 1) : ℝ) : ℂ))
      (Real.log (1 - x) : ℂ) := by
  have hreal : HasSum (fun k : ℕ ↦ -(x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) (Real.log (1 - x)) := by
    have h1 := (hasSum_nat_add_iff (f := fun n : ℕ ↦ x ^ n / (n : ℝ)) 1).mpr
      (by simpa using Real.hasSum_pow_div_natCast hx)
    simpa [add_comm 1] using h1.neg
  refine (hreal.map Complex.ofRealCLM Complex.ofRealCLM.continuous).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]; push_cast; ring

private lemma matrix_spectral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have hd : Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) =
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
    ext i j; simp [Matrix.diagonal_apply]
  ext j k
  simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, hd] using
    congrArg (fun M : Matrix ι ι ℂ ↦ M j k) hA.spectral_theorem

private lemma embedFinsetMatrix_hasSum_of_diagonal {σ : Type*} [DecidableEq σ]
    (Ω : Finset (LatticeSite σ)) (A R : Matrix Ω Ω ℂ) (U : Matrix.unitaryGroup Ω ℂ)
    (d f : Ω → ℝ)
    (hA_eq : A = (U : Matrix Ω Ω ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      star (U : Matrix Ω Ω ℂ))
    (hR_eq : R = (U : Matrix Ω Ω ℂ) * Matrix.diagonal (fun i ↦ (Real.log (f i) : ℂ)) *
      star (U : Matrix Ω Ω ℂ))
    (hsum : ∀ i : Ω, HasSum (fun k : ℕ ↦
      -((1 : ℂ) / (k + 1 : ℂ)) * ((d i ^ (k + 1) : ℝ) : ℂ)) (Real.log (f i) : ℂ)) :
    HasSum (fun k : ℕ ↦ -((1 : ℂ) / (k + 1 : ℂ)) • (embedFinsetMatrix Ω A) ^ (k + 1))
      (embedFinsetMatrix Ω R) := by
  let Um : Matrix Ω Ω ℂ := U
  have hpow : ∀ k : ℕ, A ^ (k + 1) =
      Um * Matrix.diagonal (fun i ↦ ((d i ^ (k + 1) : ℝ) : ℂ)) * star Um := fun k ↦ by
    rw [hA_eq]; exact hermitian_pow_succ_diagonal Um (Unitary.coe_star_mul_self U) d k
  have hentry : ∀ a b : Ω, HasSum (fun k : ℕ ↦ -((1 : ℂ) / (k + 1 : ℂ)) * (A ^ (k + 1)) a b)
      (R a b) := fun a b ↦ by
    have hdiag : ∀ k : ℕ, -((1 : ℂ) / (k + 1 : ℂ)) * (A ^ (k + 1)) a b =
        ∑ i : Ω, (Um a i * (star Um) i b) *
          (-((1 : ℂ) / (k + 1 : ℂ)) * ((d i ^ (k + 1) : ℝ) : ℂ)) := fun k ↦ by
      rw [hpow k, Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [Matrix.diagonal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hR_ab : R a b = ∑ i : Ω, (Um a i * (star Um) i b) * (Real.log (f i) : ℂ) := by
      rw [hR_eq, Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diagonal_mul]; ring
    simp_rw [hdiag, hR_ab]; exact hasSum_finset_sum Finset.univ _ _ fun i _ ↦ (hsum i).mul_left _
  have hfull : HasSum (fun k : ℕ ↦ ∑ a : Ω, ∑ b : Ω, (-((1 : ℂ) / (k + 1 : ℂ)) *
        (A ^ (k + 1)) a b) • InnerProductSpace.rankOne ℂ (siteBasis a.1) (siteBasis b.1))
      (embedFinsetMatrix Ω R) := by
    rw [embedFinsetMatrix_def]; exact hasSum_finset_sum Finset.univ _ _ fun a _ ↦
      hasSum_finset_sum Finset.univ _ _ fun b _ ↦ (hentry a b).smul_const _
  refine hfull.congr_fun fun k ↦ ?_
  rw [← embedFinsetMatrix_pow Ω A (k + 1) (Nat.succ_ne_zero k), ← embedFinsetMatrix_smul,
    embedFinsetMatrix_def]; simp only [Matrix.smul_apply, smul_eq_mul]

/-- **Exact fixed-disk Mercator series expansion (Section 3)**: for any finite site set
`Ω : Finset (LatticeSite σ)` such that every eigenvalue `λ` of `restrictedMatrix P Ω` satisfies
`0 < λ ∧ λ < 1`, the matrix logarithm `logRestrictedProj P Ω` is the norm-convergent `HasSum`
of `-\sum_{k=0}^\infty \frac{1}{k+1} (I_\Omega - P_\Omega)^{k+1}` without any `R`-uniform
eigenvalue lower bound. -/
theorem logRestrictedProj_eq_tsum {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (Ω : Finset (LatticeSite σ))
    (heig : ∀ i : Ω, 0 < (restrictedMatrix_isHermitian P Ω).eigenvalues i ∧
      (restrictedMatrix_isHermitian P Ω).eigenvalues i < 1) :
    HasSum (fun k : ℕ ↦ -((1 : ℂ) / (k + 1 : ℂ)) •
      (embedFinsetMatrix Ω (1 - restrictedMatrix P Ω)) ^ (k + 1))
      (logRestrictedProj P Ω) := by
  have hM := restrictedMatrix_isHermitian P Ω
  have hdiag1 : (1 : Matrix Ω Ω ℂ) - Matrix.diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i ↦ ((1 - hM.eigenvalues i : ℝ) : ℂ)) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hUstar : (hM.eigenvectorUnitary : Matrix Ω Ω ℂ) *
      star (hM.eigenvectorUnitary : Matrix Ω Ω ℂ) = 1 := by
    rw [← Unitary.coe_star, Unitary.coe_mul_star_self]
  have h1M_eq : 1 - restrictedMatrix P Ω = (hM.eigenvectorUnitary : Matrix Ω Ω ℂ) *
      Matrix.diagonal (fun i ↦ ((1 - hM.eigenvalues i : ℝ) : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix Ω Ω ℂ) := by
    rw [← hdiag1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUstar, ← matrix_spectral_eq hM]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ hM.eigenvalues) =
      Matrix.diagonal (fun i ↦ (Real.log (hM.eigenvalues i) : ℂ)) := by
    ext i j; simp [Matrix.diagonal_apply]
  have hcfc : cfc Real.log (restrictedMatrix P Ω) = (hM.eigenvectorUnitary : Matrix Ω Ω ℂ) *
      Matrix.diagonal (fun i ↦ (Real.log (hM.eigenvalues i) : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix Ω Ω ℂ) := by
    rw [hM.cfc_eq Real.log, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, hdiag]
  rw [logRestrictedProj_def]
  refine embedFinsetMatrix_hasSum_of_diagonal Ω (1 - restrictedMatrix P Ω)
    (cfc Real.log (restrictedMatrix P Ω)) hM.eigenvectorUnitary
    (fun i ↦ 1 - hM.eigenvalues i) hM.eigenvalues h1M_eq hcfc fun i ↦ ?_
  have hi := heig i
  have hs := mercator_scalar_hasSum (x := 1 - hM.eigenvalues i)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rwa [sub_sub_cancel] at hs

/-- Specialization of `logRestrictedProj_eq_tsum` to spatial product sets `F ×ˢ Finset.univ`,
expanding `logRestrictedProj P (F ×ˢ Finset.univ)` in `(I_F - P_F)^{k+1}`. -/
theorem logRestrictedProj_finset_eq_tsum {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (F : Finset (ℤ × ℤ))
    (heig : ∀ i : ↥(F ×ˢ (Finset.univ : Finset σ)),
      0 < (restrictedMatrix_isHermitian P (F ×ˢ Finset.univ)).eigenvalues i ∧
      (restrictedMatrix_isHermitian P (F ×ˢ Finset.univ)).eigenvalues i < 1) :
    HasSum (fun k : ℕ ↦ -((1 : ℂ) / (k + 1 : ℂ)) •
      (spatialProj (F : Set (ℤ × ℤ)) - restrictedProj P (F : Set (ℤ × ℤ))) ^ (k + 1))
      (logRestrictedProj P (F ×ˢ Finset.univ)) := by
  have hsub : embedFinsetMatrix (F ×ˢ Finset.univ) (1 - restrictedMatrix P (F ×ˢ Finset.univ)) =
      spatialProj (F : Set (ℤ × ℤ)) - restrictedProj P (F : Set (ℤ × ℤ)) := by
    rw [embedFinsetMatrix_sub, embedFinsetMatrix_one_finset, embedFinsetMatrix_restrictedMatrix]
  simpa only [hsub] using logRestrictedProj_eq_tsum P (F ×ˢ Finset.univ) heig

private lemma restrictedMatrix_complement {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (Ω : Finset (LatticeSite σ)) :
    restrictedMatrix (complementProjector P) Ω = 1 - restrictedMatrix P Ω := by
  ext j k
  rw [restrictedMatrix_apply, complementProjector_op, Matrix.sub_apply, Matrix.one_apply,
    restrictedMatrix_apply]
  change ⟪siteBasis j.1, siteBasis k.1 - P.op (siteBasis k.1)⟫_ℂ = _
  rw [inner_sub_right, inner_siteBasis]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hjk1 : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h); simp [hjk, hjk1]

/-- Mirror exact fixed-disk Mercator series expansion for `complementProjector P`:
`logRestrictedProj (complementProjector P) Ω` expands directly in `P_\Omega^{k+1}`. -/
theorem logRestrictedProj_complement_eq_tsum {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (Ω : Finset (LatticeSite σ))
    (heig : ∀ i : Ω, 0 < (restrictedMatrix_isHermitian P Ω).eigenvalues i ∧
      (restrictedMatrix_isHermitian P Ω).eigenvalues i < 1) :
    HasSum (fun k : ℕ ↦ -((1 : ℂ) / (k + 1 : ℂ)) •
      (embedFinsetMatrix Ω (restrictedMatrix P Ω)) ^ (k + 1))
      (logRestrictedProj (complementProjector P) Ω) := by
  let M := restrictedMatrix P Ω; have hM := restrictedMatrix_isHermitian P Ω
  have h1M_cfc : 1 - M = cfc (fun x : ℝ ↦ 1 - x) M := by
    rw [cfc_sub (fun _ : ℝ ↦ 1) (fun x : ℝ ↦ x) M (M.finite_real_spectrum.continuousOn _)
        (M.finite_real_spectrum.continuousOn _),
      cfc_const_one ℝ M hM.isSelfAdjoint, cfc_id' ℝ M hM.isSelfAdjoint]
  have hcfc_comp : cfc Real.log (1 - M) = cfc (fun x : ℝ ↦ Real.log (1 - x)) M := by
    rw [h1M_cfc]
    exact (cfc_comp Real.log (fun x : ℝ ↦ 1 - x) M hM.isSelfAdjoint
      ((M.finite_real_spectrum.image _).continuousOn Real.log)
      (M.finite_real_spectrum.continuousOn _)).symm
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ Real.log (1 - x)) ∘ hM.eigenvalues) =
      Matrix.diagonal (fun i ↦ (Real.log (1 - hM.eigenvalues i) : ℂ)) := by
    ext i j; simp [Matrix.diagonal_apply]
  have hcfc : cfc Real.log (1 - M) = (hM.eigenvectorUnitary : Matrix Ω Ω ℂ) *
      Matrix.diagonal (fun i ↦ (Real.log (1 - hM.eigenvalues i) : ℂ)) *
      star (hM.eigenvectorUnitary : Matrix Ω Ω ℂ) := by
    rw [hcfc_comp, hM.cfc_eq (fun x : ℝ ↦ Real.log (1 - x)), Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, hdiag]
  rw [logRestrictedProj_def, restrictedMatrix_complement P Ω]
  refine embedFinsetMatrix_hasSum_of_diagonal Ω M (cfc Real.log (1 - M)) hM.eigenvectorUnitary
    hM.eigenvalues (fun i ↦ 1 - hM.eigenvalues i) (matrix_spectral_eq hM) hcfc fun i ↦ ?_
  have hi := heig i
  exact mercator_scalar_hasSum (x := hM.eigenvalues i) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Specialization of `logRestrictedProj_complement_eq_tsum` to `F ×ˢ Finset.univ`,
expanding `logRestrictedProj (complementProjector P) (F ×ˢ Finset.univ)` in `P_F^{k+1}`. -/
theorem logRestrictedProj_complement_finset_eq_tsum {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : GappedProjector σ) (F : Finset (ℤ × ℤ))
    (heig : ∀ i : ↥(F ×ˢ (Finset.univ : Finset σ)),
      0 < (restrictedMatrix_isHermitian P (F ×ˢ Finset.univ)).eigenvalues i ∧
      (restrictedMatrix_isHermitian P (F ×ˢ Finset.univ)).eigenvalues i < 1) :
    HasSum (fun k : ℕ ↦ -((1 : ℂ) / (k + 1 : ℂ)) •
      (restrictedProj P (F : Set (ℤ × ℤ))) ^ (k + 1))
      (logRestrictedProj (complementProjector P) (F ×ˢ Finset.univ)) := by
  simpa only [embedFinsetMatrix_restrictedMatrix] using
    logRestrictedProj_complement_eq_tsum P (F ×ˢ Finset.univ) heig

end ExactLogAndTannery

/-! ### Section 5: Analytic Continuation and Derivatives of Eq. (3.1) (main.tex:480-482) -/

section AnalyticContinuation

/-- Analytic continuation of the Eq. (3.1) coefficient to real exponents `x, y`:
`6 * (1 / (x + y + 1) - ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ y) * ν`.
At natural numbers `m, n : ℕ`, the integral equals the Euler Beta value
`B(m + 1, n + 1) = m! n! / (m + n + 1)!`. -/
def restrictedCommutatorAnalytic (x y : ℝ) (ν : ℂ) : ℂ :=
  6 * (((1 / (x + y + 1) - ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ y : ℝ) : ℂ)) * ν

theorem restrictedCommutatorAnalytic_def (x y : ℝ) (ν : ℂ) :
    restrictedCommutatorAnalytic x y ν =
      6 * (((1 / (x + y + 1) - ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ y : ℝ) : ℂ)) * ν := by
  rw [restrictedCommutatorAnalytic]

private lemma beta_nat_succ_eq_factorial (m n : ℕ) :
    ProbabilityTheory.beta ((m : ℝ) + 1) ((n : ℝ) + 1) =
      (m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n + 1).factorial : ℝ) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_add, ProbabilityTheory.beta_one_left (by positivity : (0 : ℝ) < n + 1),
      Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, Nat.factorial_succ]
    push_cast
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hnf, hn1]
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast, ProbabilityTheory.beta_add_one_left (by positivity) (by positivity), ih]
    have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfkn : ((k + 1 + n + 1).factorial : ℝ) =
        ((k : ℝ) + n + 2) * ((k + n + 1).factorial : ℝ) := by
      rw [show k + 1 + n + 1 = (k + n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [hfk, hfkn]
    have hne1 : ((k + n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (k : ℝ) + 1 + ((n : ℝ) + 1) ≠ 0 := by positivity
    have hne3 : (k : ℝ) + (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]; ring

/-- At natural numbers `m, n : ℕ`, `restrictedCommutatorAnalytic m n ν` reproduces the exact
Eq. (3.1) coefficient `6 * (1 / (m + n + 1) - m! n! / (m + n + 1)!) * ν`. -/
theorem restrictedCommutatorAnalytic_nat (m n : ℕ) (ν : ℂ) :
    restrictedCommutatorAnalytic m n ν =
      6 * (1 / ((m : ℂ) + n + 1) -
        (m.factorial : ℂ) * (n.factorial : ℂ) / ((m + n + 1).factorial : ℂ)) * ν := by
  have hint : (∫ t in (0 : ℝ)..1, t ^ (m : ℝ) * (1 - t) ^ (n : ℝ)) =
      (m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n + 1).factorial : ℝ) := by
    have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow
      (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    simpa only [add_sub_cancel_right, beta_nat_succ_eq_factorial] using hbeta
  rw [restrictedCommutatorAnalytic_def, hint]
  push_cast; ring

/-- First derivative of the Eq. (3.1) analytic continuation at `x = 0`, `y = 1` (Eq. 3.3,
`main.tex:480-482`): `∂_x F(x, 1, ν)|_{x=0} = 3 ν`. -/
theorem restrictedCommutatorAnalytic_deriv_x_zero (ν : ℂ) :
    HasDerivAt (fun x : ℝ ↦ restrictedCommutatorAnalytic x 1 ν) (3 * ν) 0 := by
  have hev : (fun x : ℝ ↦ restrictedCommutatorAnalytic x 1 ν) =ᶠ[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ 6 * (((x / ((x + 1) * (x + 2)) : ℝ) : ℂ)) * ν) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
    have hx_gt : (-1 : ℝ) < x := Set.mem_Ioi.mp hx
    have hx1 : (0 : ℝ) < x + 1 := by linarith
    have hx2 : (0 : ℝ) < x + 2 := by linarith
    have hint : (∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (1 : ℝ)) = 1 / ((x + 1) * (x + 2)) := by
      have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow hx1 (by norm_num : (0 : ℝ) < (2 : ℝ))
      rw [show (x + 1) - 1 = x by ring, show (2 : ℝ) - 1 = 1 by norm_num] at hbeta
      rw [hbeta, ProbabilityTheory.beta_comm,
        show (2 : ℝ) = 1 + 1 by norm_num,
        ProbabilityTheory.beta_add_one_left one_ne_zero (by linarith),
        ProbabilityTheory.beta_one_left hx1]
      field_simp [hx1.ne', hx2.ne']
      rw [show (1 : ℝ) + (x + 1) = x + (1 + 1) by ring, div_self (by linarith)]
    rw [restrictedCommutatorAnalytic_def, hint]
    congr 2; congr 1
    field_simp [hx1.ne', hx2.ne']; ring
  have hreal : HasDerivAt (fun x : ℝ ↦ x / ((x + 1) * (x + 2))) (1 / 2 : ℝ) 0 := by
    have hnum : HasDerivAt (fun x : ℝ ↦ x) 1 0 := hasDerivAt_id 0
    have hden : HasDerivAt (fun x : ℝ ↦ (x + 1) * (x + 2)) 3 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).mul
        ((hasDerivAt_id (0 : ℝ)).add_const (2 : ℝ)) using 1
      · rfl
      · simp; norm_num
    have hq := hnum.div hden (by norm_num)
    convert hq using 1; norm_num
  have hC : HasDerivAt (fun x : ℝ ↦ 6 * (((x / ((x + 1) * (x + 2)) : ℝ) : ℂ)) * ν)
      (3 * ν) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ ((x / ((x + 1) * (x + 2)) : ℝ) : ℂ))
        (((1 / 2 : ℝ) : ℂ)) 0 := hreal.ofReal_comp
    have h2 := (h1.const_mul (6 : ℂ)).mul_const ν
    convert h2 using 1; push_cast; ring
  exact hC.congr_of_eventuallyEq hev

private lemma neg_log_le_four_rpow_neg_quarter {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    -Real.log u ≤ 4 * u ^ (-(1 / 4 : ℝ)) := by
  have hv_pos : 0 < u ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hu0 _
  have hlog : Real.log (u ^ (-(1 / 4 : ℝ))) = -(1 / 4 : ℝ) * Real.log u :=
    Real.log_rpow hu0 _
  have hle : Real.log (u ^ (-(1 / 4 : ℝ))) ≤ u ^ (-(1 / 4 : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos hv_pos
  linarith

private lemma hasDerivAt_integral_rpow_y_zero {x : ℝ} (hx : -1 / 2 < x) :
    HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ y)
      (∫ t in (0 : ℝ)..1, t ^ x * Real.log (1 - t)) 0 := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
  have heq_I : ∀ y : ℝ, (∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ y) =
      ∫ t, t ^ x * (1 - t) ^ y ∂μ := fun y ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
  have heq_D : (∫ t in (0 : ℝ)..1, t ^ x * Real.log (1 - t)) =
      ∫ t, t ^ x * Real.log (1 - t) ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
  simp_rw [heq_I, heq_D]
  let F : ℝ → ℝ → ℝ := fun y t ↦ t ^ x * (1 - t) ^ y
  let F' : ℝ → ℝ → ℝ := fun y t ↦ t ^ x * ((1 - t) ^ y * Real.log (1 - t))
  let bound : ℝ → ℝ := fun t ↦ 4 * (t ^ x * (1 - t) ^ (-(1 / 2 : ℝ)))
  have hbound_int : MeasureTheory.Integrable bound μ := by
    have h0 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
      (a := x + 1) (b := 1 / 2)).mpr ⟨by linarith, by norm_num⟩
    have h1 : MeasureTheory.Integrable (fun t : ℝ ↦ t ^ x * (1 - t) ^ (-(1 / 2 : ℝ))) μ := by
      simpa only [MeasureTheory.IntegrableOn, add_sub_cancel_right,
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] using h0
    exact h1.const_mul 4
  have hF_meas : ∀ᶠ y in 𝓝 (0 : ℝ), MeasureTheory.AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y ↦
      ((measurable_id.pow_const x).mul
        ((measurable_const.sub measurable_id).pow_const y)).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F 0) μ := by
    have h0 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
      (a := x + 1) (b := 1)).mpr ⟨by linarith, by norm_num⟩
    simpa only [MeasureTheory.IntegrableOn, F, add_sub_cancel_right, sub_self] using h0
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' 0) μ :=
    ((measurable_id.pow_const x).mul (((measurable_const.sub measurable_id).pow_const 0).mul
      (Real.measurable_log.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
  have hbound_ae : ∀ᵐ t ∂μ, ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), ‖F' y t‖ ≤ bound t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht y hy
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_lt1 : 1 - t < 1 := by linarith
    have htx_nn : 0 ≤ t ^ x := Real.rpow_nonneg ht0.le x
    have h1ty_nn : 0 ≤ (1 - t) ^ y := Real.rpow_nonneg ht1.le y
    have hlog_neg : Real.log (1 - t) ≤ 0 := Real.log_nonpos ht1.le h1t_lt1.le
    have hneg_log_nn : 0 ≤ -Real.log (1 - t) := neg_nonneg.mpr hlog_neg
    have hnorm : ‖F' y t‖ = t ^ x * ((1 - t) ^ y * (-Real.log (1 - t))) := by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg htx_nn, abs_of_nonneg h1ty_nn,
        abs_of_nonpos hlog_neg]
    have hpow_le : (1 - t) ^ y ≤ (1 - t) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht1 h1t_lt1.le (by linarith [hy.1])
    have hlog_le : -Real.log (1 - t) ≤ 4 * (1 - t) ^ (-(1 / 4 : ℝ)) :=
      neg_log_le_four_rpow_neg_quarter ht1 h1t_lt1
    rw [hnorm]
    calc t ^ x * ((1 - t) ^ y * (-Real.log (1 - t)))
        ≤ t ^ x * ((1 - t) ^ (-(1 / 4 : ℝ)) * (4 * (1 - t) ^ (-(1 / 4 : ℝ)))) := by
          gcongr
      _ = 4 * (t ^ x * ((1 - t) ^ (-(1 / 4 : ℝ)) * (1 - t) ^ (-(1 / 4 : ℝ)))) := by ring
      _ = bound t := by
          dsimp only [bound]
          rw [← Real.rpow_add ht1, show -(1 / 4 : ℝ) + -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num]
  have hderiv_ae : ∀ᵐ t ∂μ, ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
      HasDerivAt (fun z ↦ F z t) (F' y t) y := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht y _
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have h1 : HasDerivAt (fun z : ℝ ↦ (1 - t) ^ z) ((1 - t) ^ y * Real.log (1 - t)) y := by
      convert (hasDerivAt_id y).const_rpow ht1 using 1
      · rfl
      · simp [mul_comm]
    exact h1.const_mul (t ^ x)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4))
    hF_meas hF_int hF'_meas hbound_ae hbound_int hderiv_ae).2
  convert hmain using 1
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
  simp [F']

private lemma integral_rpow_mul_neg_log_one_sub {x : ℝ} (hx : -1 / 2 < x) :
    (∫ t in (0 : ℝ)..1, t ^ x * (-Real.log (1 - t))) =
      ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (x + (k : ℝ) + 2)) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
  have heq : (∫ t in (0 : ℝ)..1, t ^ x * (-Real.log (1 - t))) =
      ∫ t, t ^ x * (-Real.log (1 - t)) ∂μ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
  rw [heq]
  let G : ℕ → ℝ → ℝ := fun k t ↦ t ^ (x + (k : ℝ) + 1) / ((k : ℝ) + 1)
  have hG_int : ∀ k : ℕ, MeasureTheory.Integrable (G k) μ := fun k ↦ by
    have h0 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
      (a := x + (k : ℝ) + 2) (b := 1)).mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by norm_num⟩
    have h1 : MeasureTheory.Integrable (fun t : ℝ ↦ t ^ (x + (k : ℝ) + 1)) μ := by
      simpa only [MeasureTheory.IntegrableOn, sub_self, Real.rpow_zero, mul_one,
        show x + (k : ℝ) + 2 - 1 = x + (k : ℝ) + 1 by ring] using h0
    simpa only [G, div_eq_mul_inv] using h1.mul_const (((k : ℝ) + 1)⁻¹)
  have hG_val : ∀ k : ℕ, (∫ t, G k t ∂μ) = 1 / (((k : ℝ) + 1) * (x + (k : ℝ) + 2)) := fun k ↦ by
    have ha : 0 < x + (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow ha zero_lt_one
    rw [sub_self, show x + (k : ℝ) + 2 - 1 = x + (k : ℝ) + 1 by ring,
      ProbabilityTheory.beta_one_right ha] at hbeta
    simp only [Real.rpow_zero, mul_one] at hbeta
    have hint : (∫ t, t ^ (x + (k : ℝ) + 1) ∂μ) = 1 / (x + (k : ℝ) + 2) := by
      rw [← hbeta, intervalIntegral.integral_of_le zero_le_one]
      exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm).symm
    have hdiv : (∫ t, G k t ∂μ) = (∫ t, t ^ (x + (k : ℝ) + 1) ∂μ) / ((k : ℝ) + 1) := by
      dsimp only [G]; exact MeasureTheory.integral_div ((k : ℝ) + 1) _
    rw [hdiv, hint, div_div, mul_comm]
  have hG_norm : ∀ k : ℕ, (∫ t, ‖G k t‖ ∂μ) = 1 / (((k : ℝ) + 1) * (x + (k : ℝ) + 2)) := fun k ↦ by
    rw [← hG_val k]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    have hnn : 0 ≤ G k t := div_nonneg (Real.rpow_nonneg ht.1.le _) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ t, ‖G k t‖ ∂μ) := by
    simp_rw [hG_norm]
    have hinv2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
      refine (h0.comp_injective
        (fun a b (h : a + 1 = b + 1) ↦ Nat.add_right_cancel h)).congr fun k ↦ ?_
      simp [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    refine hinv2.of_nonneg_of_le (fun k ↦ by
      have hxk2 : (0 : ℝ) < x + (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      positivity) fun k ↦ ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (k : ℝ) + 1 ≤ x + (k : ℝ) + 2 := by linarith
    have hxk2 : (0 : ℝ) < x + (k : ℝ) + 2 := lt_of_lt_of_le hk1 hk2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htsum_eq : ∀ᵐ t ∂μ, t ^ x * (-Real.log (1 - t)) = ∑' k : ℕ, G k t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := t)
      (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)
    have hs2 := hs.mul_left (t ^ x)
    rw [← hs2.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp only [G]
    rw [← Real.rpow_natCast t (k + 1), ← mul_div_assoc, ← Real.rpow_add ht.1]
    push_cast; ring_nf
  rw [MeasureTheory.integral_congr_ae htsum_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hsum_norm]
  exact tsum_congr hG_val

private lemma hasSum_inv_succ_mul_succ_succ_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2))
      (2 - Real.pi ^ 2 / 6) := by
  have htel : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      rw [sub_nonneg, one_div_le_one_div (by positivity) (by positivity)]; linarith)]
    have hsum_range : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
          1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum_range]
    have hlim0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub hlim0
  have hzeta2 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h0 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 2] at h0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, zero_pow two_ne_zero, div_zero, zero_add, one_pow, div_one] at h0
    exact h0.congr_fun fun k ↦ by push_cast; ring
  have hdiff := htel.sub hzeta2
  rw [show (1 : ℝ) - (Real.pi ^ 2 / 6 - 1) = 2 - Real.pi ^ 2 / 6 by ring] at hdiff
  exact hdiff.congr_fun fun k ↦ by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk1, hk2]; ring

/-- Mixed partial derivative of the Eq. (3.1) analytic continuation at `(x, y) = (0, 0)` (Eq. 3.3,
`main.tex:480-482`): `∂_x (∂_y F(x, y, ν)|_{y=0})|_{x=0} = π² ν`. -/
theorem restrictedCommutatorAnalytic_mixed_deriv_zero (ν : ℂ) :
    HasDerivAt (fun x : ℝ ↦ deriv (fun y : ℝ ↦ restrictedCommutatorAnalytic x y ν) 0)
      (Real.pi ^ 2 * ν) 0 := by
  let S : ℝ → ℝ := fun x ↦ ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * (x + (k : ℝ) + 2))
  have hderiv_y : ∀ x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      deriv (fun y : ℝ ↦ restrictedCommutatorAnalytic x y ν) 0 =
        6 * (((-(1 / (x + 1) ^ 2) + S x : ℝ) : ℂ)) * ν := fun x hx ↦ by
    have hx1 : (x + 1 : ℝ) ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 / (x + y + 1)) (-(1 / (x + 1) ^ 2)) 0 := by
      have ha : HasDerivAt (fun y : ℝ ↦ x + y + 1) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).add_const (1 : ℝ)
      have hq := ha.inv (by simpa using hx1)
      convert hq using 1
      · ext y; simp [one_div]
      · simp [one_div, add_zero, neg_div]
    have h2 : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ y) (-S x) 0 := by
      have hraw := hasDerivAt_integral_rpow_y_zero hx.1
      have heq_neg : (∫ t in (0 : ℝ)..1, t ^ x * Real.log (1 - t)) = -S x := by
        have hpos := integral_rpow_mul_neg_log_one_sub hx.1
        have hneg : (∫ t in (0 : ℝ)..1, t ^ x * (-Real.log (1 - t))) =
            -(∫ t in (0 : ℝ)..1, t ^ x * Real.log (1 - t)) := by
          simp_rw [mul_neg, intervalIntegral.integral_neg]
        linarith
      rwa [heq_neg] at hraw
    have hreal : HasDerivAt
        (fun y : ℝ ↦ 1 / (x + y + 1) - ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ y)
        (-(1 / (x + 1) ^ 2) + S x) 0 := by
      convert h1.sub h2 using 1
      ring
    have hC : HasDerivAt (fun y : ℝ ↦ restrictedCommutatorAnalytic x y ν)
        (6 * (((-(1 / (x + 1) ^ 2) + S x : ℝ) : ℂ)) * ν) 0 := by
      have h0 := (hreal.ofReal_comp.const_mul (6 : ℂ)).mul_const ν
      simpa only [restrictedCommutatorAnalytic_def] using h0
    exact hC.deriv
  have hS_deriv : HasDerivAt S (-(2 - Real.pi ^ 2 / 6)) 0 := by
    let u : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2
    have hu : Summable u := by
      have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
      refine (h0.comp_injective
        (fun a b (h : a + 1 = b + 1) ↦ Nat.add_right_cancel h)).congr fun k ↦ ?_
      simp [u, Function.comp_apply, Nat.cast_add, Nat.cast_one]
    let g : ℕ → ℝ → ℝ := fun k x ↦ (1 : ℝ) / (((k : ℝ) + 1) * (x + (k : ℝ) + 2))
    let g' : ℕ → ℝ → ℝ := fun k x ↦ -(1 : ℝ) / (((k : ℝ) + 1) * (x + (k : ℝ) + 2) ^ 2)
    have hg : ∀ k : ℕ, ∀ x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt (g k) (g' k x) x := by
      intro k x hx
      have hden_ne : x + (k : ℝ) + 2 ≠ 0 := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have ha : HasDerivAt (fun z : ℝ ↦ z + (k : ℝ) + 2) 1 x := by
        simpa using ((hasDerivAt_id x).add_const (k : ℝ)).add_const (2 : ℝ)
      have hq := (ha.inv hden_ne).const_mul ((1 : ℝ) / ((k : ℝ) + 1))
      convert hq using 1
      · ext z; dsimp only [g, Pi.inv_apply]; rw [one_div, one_div, mul_inv]
      · dsimp only [g']; field_simp [hk1, hden_ne]
    have hg' : ∀ k : ℕ, ∀ x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), ‖g' k x‖ ≤ u k := by
      intro k x hx
      dsimp only [g', u]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (k : ℝ) + 1 ≤ x + (k : ℝ) + 2 := by linarith [hx.1]
      have hxk2 : (0 : ℝ) < x + (k : ℝ) + 2 := lt_of_lt_of_le hk1 hk2
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one,
        abs_of_pos (mul_pos hk1 (sq_pos_of_pos hxk2))]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hg0 : Summable (fun k : ℕ ↦ g k 0) := by
      refine hu.of_nonneg_of_le (fun k ↦ by dsimp only [g]; positivity) fun k ↦ ?_
      dsimp only [g, u]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hmain := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg hg' (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) hg0
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    have hsum_val : (∑' k : ℕ, g' k 0) = -(2 - Real.pi ^ 2 / 6) := by
      have hneg := hasSum_inv_succ_mul_succ_succ_sq.neg
      rw [← hneg.tsum_eq]
      exact tsum_congr fun k ↦ by dsimp only [g']; ring
    rwa [hsum_val] at hmain
  have h1_deriv : HasDerivAt (fun x : ℝ ↦ -(1 / (x + 1) ^ 2)) (2 : ℝ) 0 := by
    have ha : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 2) 2 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).pow 2 using 1
      · rfl
      · simp
    have hq := (ha.inv (by norm_num)).neg
    convert hq using 1
    · ext x; simp [Pi.neg_apply, Pi.inv_apply, one_div]
    · norm_num
  have hreal : HasDerivAt (fun x : ℝ ↦ -(1 / (x + 1) ^ 2) + S x) (Real.pi ^ 2 / 6) 0 := by
    convert h1_deriv.add hS_deriv using 1; ring
  have hC : HasDerivAt (fun x : ℝ ↦ 6 * (((-(1 / (x + 1) ^ 2) + S x : ℝ) : ℂ)) * ν)
      (Real.pi ^ 2 * ν) 0 := by
    have h0 := (hreal.ofReal_comp.const_mul (6 : ℂ)).mul_const ν
    convert h0 using 1; push_cast; ring
  exact hC.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact hderiv_y x hx)

end AnalyticContinuation

end Papers.arxiv_2211_04510
