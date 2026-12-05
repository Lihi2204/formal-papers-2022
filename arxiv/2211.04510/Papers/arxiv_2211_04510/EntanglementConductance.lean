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

public import Papers.arxiv_2211_04510.GaussianStates
public import Papers.arxiv_2211_04510.Defs

/-!
# Peschel Entanglement Hamiltonian and Electric Hall Conductance (Section 3.1)

Formalizes spatial region charges, Wick contraction of $[K_{AB}, Q_{BC}^2]$, Peschel's
entanglement Hamiltonian kernel $k_{AB} = \ln((I_{AB} - P_{AB})/P_{AB})$, and the electric Hall
conductance relation (Eqs. 3.4–3.7).
-/

public section

noncomputable section

open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2211_04510

/-! ### Peschel's entanglement Hamiltonian and electric Hall conductance (Section 3.1) -/

/-- Spatial indicator diagonal matrix $\chi_\Omega$ on finite mode space `ι`. -/
def spatialDiag {ι : Type*} [DecidableEq ι] (Ω : Set ι) [DecidablePred (· ∈ Ω)] :
    Matrix ι ι ℂ :=
  Matrix.diagonal fun j ↦ if j ∈ Ω then 1 else 0

theorem spatialDiag_def {ι : Type*} [DecidableEq ι] (Ω : Set ι)
    [DecidablePred (· ∈ Ω)] :
    spatialDiag Ω = Matrix.diagonal fun j ↦ if j ∈ Ω then 1 else 0 := by
  rw [spatialDiag]

@[simp]
theorem spatialDiag_apply {ι : Type*} [DecidableEq ι] (Ω : Set ι)
    [DecidablePred (· ∈ Ω)] (j k : ι) :
    spatialDiag Ω j k = if j = k then (if j ∈ Ω then 1 else 0) else 0 := by
  rw [spatialDiag_def, Matrix.diagonal_apply]

theorem spatialDiag_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Set ι)
    [DecidablePred (· ∈ Ω)] :
    spatialDiag Ω * spatialDiag Ω = spatialDiag Ω := by
  rw [spatialDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext j
  split_ifs <;> simp

theorem spatialDiag_isHermitian {ι : Type*} [DecidableEq ι] (Ω : Set ι)
    [DecidablePred (· ∈ Ω)] :
    (spatialDiag Ω).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, spatialDiag_apply]
  split_ifs with hjk hkj <;> simp_all

theorem spatialDiag_mul_of_subset_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω₁ Ω₂ : Set ι} [DecidablePred (· ∈ Ω₁)] [DecidablePred (· ∈ Ω₂)] (h : Ω₁ ⊆ Ω₂) :
    spatialDiag Ω₁ * spatialDiag Ω₂ = spatialDiag Ω₁ := by
  rw [spatialDiag_def, spatialDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext j
  by_cases h1 : j ∈ Ω₁
  · simp [h1, h h1]
  · simp [h1]

theorem spatialDiag_mul_of_subset_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω₁ Ω₂ : Set ι} [DecidablePred (· ∈ Ω₁)] [DecidablePred (· ∈ Ω₂)] (h : Ω₂ ⊆ Ω₁) :
    spatialDiag Ω₁ * spatialDiag Ω₂ = spatialDiag Ω₂ := by
  rw [spatialDiag_def, spatialDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext j
  by_cases h2 : j ∈ Ω₂
  · simp [h2, h h2]
  · simp [h2]

theorem support_left_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set ι} [DecidablePred (· ∈ Ω)] {M : Matrix ι ι ℂ}
    (h : (1 - spatialDiag Ω) * M = 0) :
    spatialDiag Ω * M = M := by
  rw [sub_mul, one_mul, sub_eq_zero] at h
  exact h.symm

theorem support_right_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set ι} [DecidablePred (· ∈ Ω)] {M : Matrix ι ι ℂ}
    (h : M * (1 - spatialDiag Ω) = 0) :
    M * spatialDiag Ω = M := by
  rw [mul_sub, mul_one, sub_eq_zero] at h
  exact h.symm

/-- Subregion charge operator $Q_\Omega = \sum_{j \in \Omega} c_j^\dagger c_j$. -/
def regionCharge {ι : Type*} [Fintype ι] [LinearOrder ι] (Ω : Set ι) [DecidablePred (· ∈ Ω)] :
    QuantumInformation.FermionicFock ι →ₗ[ℂ] QuantumInformation.FermionicFock ι :=
  quadFermionOp (spatialDiag Ω)

theorem regionCharge_def {ι : Type*} [Fintype ι] [LinearOrder ι] (Ω : Set ι)
    [DecidablePred (· ∈ Ω)] :
    regionCharge Ω = quadFermionOp (spatialDiag Ω) := by
  rw [regionCharge]

private theorem trace_comm_proj_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C : Set ι} [DecidablePred (· ∈ A ∪ B)] [DecidablePred (· ∈ B ∪ C)]
    (hdisjCA : Disjoint C A)
    {P k_AB : Matrix ι ι ℂ}
    (hsuppL : (1 - spatialDiag (A ∪ B)) * k_AB = 0)
    (hsuppR : k_AB * (1 - spatialDiag (A ∪ B)) = 0)
    (hcommP : k_AB * (spatialDiag (A ∪ B) * P * spatialDiag (A ∪ B)) =
      (spatialDiag (A ∪ B) * P * spatialDiag (A ∪ B)) * k_AB) :
    ((k_AB * spatialDiag (B ∪ C) - spatialDiag (B ∪ C) * k_AB) * P).trace = 0 := by
  classical
  have hkL : spatialDiag (A ∪ B) * k_AB = k_AB := support_left_eq hsuppL
  have hkR : k_AB * spatialDiag (A ∪ B) = k_AB := support_right_eq hsuppR
  have hAB_BC : spatialDiag (A ∪ B) * spatialDiag (B ∪ C) = spatialDiag B := by
    rw [spatialDiag_def, spatialDiag_def, spatialDiag_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; simp only [Set.mem_union]
    by_cases hjB : j ∈ B
    · simp [hjB]
    · by_cases hjA : j ∈ A
      · have hjC : j ∉ C := fun hC ↦ Set.disjoint_left.mp hdisjCA hC hjA
        simp [hjA, hjB, hjC]
      · simp [hjA, hjB]
  have hBC_AB : spatialDiag (B ∪ C) * spatialDiag (A ∪ B) = spatialDiag B := by
    rw [spatialDiag_def, spatialDiag_def, spatialDiag_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; simp only [Set.mem_union]
    by_cases hjB : j ∈ B
    · simp [hjB]
    · by_cases hjC : j ∈ C
      · have hjA : j ∉ A := fun hA ↦ Set.disjoint_left.mp hdisjCA hjC hA
        simp [hjC, hjB, hjA]
      · simp [hjC, hjB]
  let P_AB := spatialDiag (A ∪ B) * P * spatialDiag (A ∪ B)
  have hB_sub : spatialDiag (A ∪ B) * spatialDiag B = spatialDiag B :=
    spatialDiag_mul_of_subset_right Set.subset_union_right
  have hB_subR : spatialDiag B * spatialDiag (A ∪ B) = spatialDiag B :=
    spatialDiag_mul_of_subset_left Set.subset_union_right
  have ht1 : (k_AB * spatialDiag (B ∪ C) * P).trace = (k_AB * spatialDiag B * P_AB).trace := by
    calc
      (k_AB * spatialDiag (B ∪ C) * P).trace
        = (spatialDiag (A ∪ B) * (k_AB * spatialDiag (B ∪ C) * P)).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hkL]
      _ = ((k_AB * spatialDiag (B ∪ C) * P) * spatialDiag (A ∪ B)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (k_AB * (spatialDiag (A ∪ B) * spatialDiag (B ∪ C)) * P * spatialDiag (A ∪ B)).trace := by
          nth_rw 1 [← hkR]; simp only [Matrix.mul_assoc]
      _ = (k_AB * spatialDiag B * P * spatialDiag (A ∪ B)).trace := by rw [hAB_BC]
      _ = (k_AB * (spatialDiag B * spatialDiag (A ∪ B)) * P * spatialDiag (A ∪ B)).trace := by
          rw [hB_subR]
      _ = (k_AB * spatialDiag B * P_AB).trace := by simp only [P_AB, Matrix.mul_assoc]
  have ht2 : (spatialDiag (B ∪ C) * k_AB * P).trace = (k_AB * P_AB * spatialDiag B).trace := by
    calc
      (spatialDiag (B ∪ C) * k_AB * P).trace
        = (spatialDiag (B ∪ C) * (k_AB * P)).trace := by simp only [Matrix.mul_assoc]
      _ = ((k_AB * P) * spatialDiag (B ∪ C)).trace := Matrix.trace_mul_comm _ _
      _ = (spatialDiag (A ∪ B) * (k_AB * P * spatialDiag (B ∪ C))).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hkL]
      _ = ((k_AB * P * spatialDiag (B ∪ C)) * spatialDiag (A ∪ B)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (k_AB * P * (spatialDiag (B ∪ C) * spatialDiag (A ∪ B))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (k_AB * P * spatialDiag B).trace := by rw [hBC_AB]
      _ = (k_AB * P * (spatialDiag (A ∪ B) * spatialDiag B)).trace := by rw [hB_sub]
      _ = (k_AB * P_AB * spatialDiag B).trace := by
          nth_rw 1 [← hkR]; simp only [P_AB, Matrix.mul_assoc]
  have hc_end : (k_AB * spatialDiag B * P_AB).trace = (k_AB * P_AB * spatialDiag B).trace := by
    calc
      (k_AB * spatialDiag B * P_AB).trace
        = (spatialDiag B * (P_AB * k_AB)).trace := by
          rw [Matrix.mul_assoc k_AB, Matrix.trace_mul_comm k_AB,
            Matrix.mul_assoc (spatialDiag B) P_AB k_AB]
      _ = (spatialDiag B * (k_AB * P_AB)).trace := by rw [← hcommP]
      _ = (k_AB * P_AB * spatialDiag B).trace := Matrix.trace_mul_comm _ _
  rw [sub_mul, Matrix.trace_sub, ht1, ht2, hc_end, sub_self]

/-- Exact Wick contraction reduction for the electric Hall commutator (Eq. 3.7):
$\frac{i}{2}\langle\psi|[K_{AB}, Q_{BC}^2]|\psi\rangle =
-i\,\mathrm{Tr}(P_{ABC}[k_{AB}, P_{BC}])$. -/
theorem electricHall_wick_commutator {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian)
    {A B C : Set ι}
    [DecidablePred (· ∈ A ∪ B)] [DecidablePred (· ∈ B ∪ C)] [DecidablePred (· ∈ A ∪ B ∪ C)]
    (hdisjCA : Disjoint C A)
    {k_AB : Matrix ι ι ℂ}
    (hsuppL : (1 - spatialDiag (A ∪ B)) * k_AB = 0)
    (hsuppR : k_AB * (1 - spatialDiag (A ∪ B)) = 0)
    (hcommP : k_AB * (spatialDiag (A ∪ B) * P * spatialDiag (A ∪ B)) =
      (spatialDiag (A ∪ B) * P * spatialDiag (A ∪ B)) * k_AB) :
    let ψ := gaussianState hP hHerm
    let K_AB := quadFermionOp k_AB
    let Q_BC := regionCharge (B ∪ C)
    let P_BC := spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)
    let P_ABC := spatialDiag (A ∪ B ∪ C) * P * spatialDiag (A ∪ B ∪ C)
    (Complex.I / 2) * ⟪ψ, (K_AB ∘ₗ (Q_BC ∘ₗ Q_BC) - (Q_BC ∘ₗ Q_BC) ∘ₗ K_AB) ψ⟫_ℂ =
      -Complex.I * (P_ABC * (k_AB * P_BC - P_BC * k_AB)).trace := by
  intro ψ K_AB Q_BC P_BC P_ABC
  let M : Matrix ι ι ℂ := k_AB * spatialDiag (B ∪ C) - spatialDiag (B ∪ C) * k_AB
  have hcomm_quad : K_AB ∘ₗ Q_BC - Q_BC ∘ₗ K_AB = quadFermionOp M := by
    dsimp only [K_AB, Q_BC]
    rw [regionCharge_def]
    exact quadFermionOp_comm k_AB (spatialDiag (B ∪ C))
  have hcomm_sq : K_AB ∘ₗ (Q_BC ∘ₗ Q_BC) - (Q_BC ∘ₗ Q_BC) ∘ₗ K_AB =
      quadFermionOp M ∘ₗ Q_BC + Q_BC ∘ₗ quadFermionOp M := by
    refine LinearMap.ext fun x ↦ ?_
    have h1 := LinearMap.congr_fun hcomm_quad (Q_BC x)
    have h2 := congrArg Q_BC (LinearMap.congr_fun hcomm_quad x)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub] at h1 h2 ⊢
    calc
      K_AB (Q_BC (Q_BC x)) - Q_BC (Q_BC (K_AB x))
        = (K_AB (Q_BC (Q_BC x)) - Q_BC (K_AB (Q_BC x))) +
            (Q_BC (K_AB (Q_BC x)) - Q_BC (Q_BC (K_AB x))) := by abel
      _ = quadFermionOp M (Q_BC x) + Q_BC (quadFermionOp M x) := by rw [h1, h2]
  have hexp : ⟪ψ, (K_AB ∘ₗ (Q_BC ∘ₗ Q_BC) - (Q_BC ∘ₗ Q_BC) ∘ₗ K_AB) ψ⟫_ℂ =
      (M * (2 • (P * spatialDiag (B ∪ C)).trace • P + P * spatialDiag (B ∪ C) +
        spatialDiag (B ∪ C) * P - 2 • (P * spatialDiag (B ∪ C) * P))).trace := by
    rw [hcomm_sq, LinearMap.add_apply, inner_add_right]
    dsimp only [Q_BC]
    rw [regionCharge_def]
    have hpart1 :
        ⟪ψ, quadFermionOp M (quadFermionOp (spatialDiag (B ∪ C)) ψ)⟫_ℂ =
          ∑ i : ι, ∑ j : ι, M i j * ∑ k : ι, ∑ l : ι, spatialDiag (B ∪ C) k l *
            ⟪ψ, QuantumInformation.fermionCreate i (QuantumInformation.fermionAnnihilate j
              (QuantumInformation.fermionCreate k
                (QuantumInformation.fermionAnnihilate l ψ)))⟫_ℂ := by
      nth_rw 1 [quadFermionOp_def]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [quadFermionOp_def]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        map_sum, map_smul, inner_sum, inner_smul_right]
    have hpart2 :
        ⟪ψ, quadFermionOp (spatialDiag (B ∪ C)) (quadFermionOp M ψ)⟫_ℂ =
          ∑ k : ι, ∑ l : ι, spatialDiag (B ∪ C) k l * ∑ i : ι, ∑ j : ι, M i j *
            ⟪ψ, QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate l
              (QuantumInformation.fermionCreate i
                (QuantumInformation.fermionAnnihilate j ψ)))⟫_ℂ := by
      nth_rw 1 [quadFermionOp_def]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      rw [quadFermionOp_def]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        map_sum, map_smul, inner_sum, inner_smul_right]
    simp only [LinearMap.comp_apply]
    rw [hpart1, hpart2]
    have hwick : ∀ i j k : ι,
        ⟪ψ, QuantumInformation.fermionCreate i (QuantumInformation.fermionAnnihilate j
          (QuantumInformation.fermionCreate k
            (QuantumInformation.fermionAnnihilate k ψ)))⟫_ℂ +
        ⟪ψ, QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate k
          (QuantumInformation.fermionCreate i
            (QuantumInformation.fermionAnnihilate j ψ)))⟫_ℂ =
        2 * P j i * P k k + P k i * (if j = k then 1 else 0) +
          P j k * (if k = i then 1 else 0) - 2 * P k i * P j k := by
      intro i j k
      rw [gaussianState_wick_four hP hHerm i j k k, gaussianState_wick_four hP hHerm k k i j]
      ring
    have hdiag1 : ∀ i j : ι,
        (∑ k : ι, ∑ l : ι, spatialDiag (B ∪ C) k l *
          ⟪ψ, QuantumInformation.fermionCreate i (QuantumInformation.fermionAnnihilate j
            (QuantumInformation.fermionCreate k
              (QuantumInformation.fermionAnnihilate l ψ)))⟫_ℂ) =
        ∑ k : ι, spatialDiag (B ∪ C) k k *
          ⟪ψ, QuantumInformation.fermionCreate i (QuantumInformation.fermionAnnihilate j
            (QuantumInformation.fermionCreate k
              (QuantumInformation.fermionAnnihilate k ψ)))⟫_ℂ := by
      intro i j; refine Finset.sum_congr rfl fun k _ ↦ by simp [spatialDiag_apply]
    have hdiag2 :
        (∑ k : ι, ∑ l : ι, spatialDiag (B ∪ C) k l * ∑ i : ι, ∑ j : ι, M i j *
          ⟪ψ, QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate l
            (QuantumInformation.fermionCreate i
              (QuantumInformation.fermionAnnihilate j ψ)))⟫_ℂ) =
        ∑ i : ι, ∑ j : ι, M i j * ∑ k : ι, spatialDiag (B ∪ C) k k *
          ⟪ψ, QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate k
            (QuantumInformation.fermionCreate i
              (QuantumInformation.fermionAnnihilate j ψ)))⟫_ℂ := by
      have hstep :
          (∑ k : ι, ∑ l : ι, spatialDiag (B ∪ C) k l * ∑ i : ι, ∑ j : ι, M i j *
            ⟪ψ, QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate l
              (QuantumInformation.fermionCreate i
                (QuantumInformation.fermionAnnihilate j ψ)))⟫_ℂ) =
          ∑ k : ι, ∑ i : ι, ∑ j : ι, spatialDiag (B ∪ C) k k * (M i j *
            ⟪ψ, QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate k
              (QuantumInformation.fermionCreate i
                (QuantumInformation.fermionAnnihilate j ψ)))⟫_ℂ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
        · intro l _ hlk
          simp [spatialDiag_apply, hlk.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hstep, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hterm1 :
        (∑ i : ι, ∑ j : ι, M i j * ∑ k : ι, ∑ l : ι, spatialDiag (B ∪ C) k l *
          ⟪ψ, QuantumInformation.fermionCreate i (QuantumInformation.fermionAnnihilate j
            (QuantumInformation.fermionCreate k
              (QuantumInformation.fermionAnnihilate l ψ)))⟫_ℂ) =
        ∑ i : ι, ∑ j : ι, M i j * ∑ k : ι, spatialDiag (B ∪ C) k k *
          ⟪ψ, QuantumInformation.fermionCreate i (QuantumInformation.fermionAnnihilate j
            (QuantumInformation.fermionCreate k
              (QuantumInformation.fermionAnnihilate k ψ)))⟫_ℂ :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hdiag1 i j]
    rw [hterm1, hdiag2, ← Finset.sum_add_distrib]
    simp_rw [← Nat.cast_smul_eq_nsmul ℂ 2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    have hlhs :
        ∑ k : ι, (spatialDiag (B ∪ C) k k *
            ⟪ψ, QuantumInformation.fermionCreate i (QuantumInformation.fermionAnnihilate j
              (QuantumInformation.fermionCreate k
                (QuantumInformation.fermionAnnihilate k ψ)))⟫_ℂ +
          spatialDiag (B ∪ C) k k *
            ⟪ψ, QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate k
              (QuantumInformation.fermionCreate i
                (QuantumInformation.fermionAnnihilate j ψ)))⟫_ℂ) =
        (∑ k : ι, spatialDiag (B ∪ C) k k * (2 * P j i * P k k)) +
          (∑ k : ι, spatialDiag (B ∪ C) k k * (P k i * if j = k then 1 else 0)) +
          (∑ k : ι, spatialDiag (B ∪ C) k k * (P j k * if k = i then 1 else 0)) -
          (∑ k : ι, spatialDiag (B ∪ C) k k * (2 * P k i * P j k)) := by
      simp_rw [← mul_add, hwick, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlhs]
    simp only [spatialDiag_apply, ↓reduceIte, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
      one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
    have ht1 :
        (∑ k : ι, if k ∈ B ∪ C then 2 * P j i * P k k else 0) =
          2 * ((∑ k : ι, if k ∈ B ∪ C then P k k else 0) * P j i) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    have ht4 :
        (∑ k : ι, if k ∈ B ∪ C then 2 * P k i * P j k else 0) =
          2 * ∑ k : ι, if k ∈ B ∪ C then P j k * P k i else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [ht1, ht4]
    ring
  have htr0 : (M * P).trace = 0 := trace_comm_proj_eq_zero hdisjCA hsuppL hsuppR hcommP
  have htr_mid : (M * (P * spatialDiag (B ∪ C) + spatialDiag (B ∪ C) * P)).trace = 0 := by
    rw [mul_add, Matrix.trace_add]
    have ha : (M * (P * spatialDiag (B ∪ C))).trace =
        (k_AB * spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)).trace -
          (spatialDiag (B ∪ C) * k_AB * P * spatialDiag (B ∪ C)).trace := by
      simp only [M, sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
    have hb : (M * (spatialDiag (B ∪ C) * P)).trace =
        (k_AB * spatialDiag (B ∪ C) * P).trace -
          (spatialDiag (B ∪ C) * k_AB * spatialDiag (B ∪ C) * P).trace := by
      have hidem := spatialDiag_mul_self (B ∪ C)
      simp only [M, sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
      nth_rw 1 [← Matrix.mul_assoc (spatialDiag (B ∪ C)), hidem]
    rw [ha, hb]
    have hc1 : (spatialDiag (B ∪ C) * k_AB * spatialDiag (B ∪ C) * P).trace =
        (k_AB * spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)).trace := by
      calc (spatialDiag (B ∪ C) * k_AB * spatialDiag (B ∪ C) * P).trace
          = (spatialDiag (B ∪ C) * (k_AB * spatialDiag (B ∪ C) * P)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (k_AB * spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)).trace :=
            Matrix.trace_mul_comm _ _
    have hc2 : (k_AB * spatialDiag (B ∪ C) * P).trace -
        (spatialDiag (B ∪ C) * k_AB * P * spatialDiag (B ∪ C)).trace = (M * P).trace := by
      have hcyc : (spatialDiag (B ∪ C) * k_AB * P * spatialDiag (B ∪ C)).trace =
          (spatialDiag (B ∪ C) * k_AB * P).trace := by
        rw [Matrix.trace_mul_comm _ (spatialDiag (B ∪ C)), ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, spatialDiag_mul_self (B ∪ C)]
      rw [hcyc]; simp [M, sub_mul, Matrix.trace_sub]
    have hsub_tr :
        (k_AB * spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)).trace -
          (spatialDiag (B ∪ C) * k_AB * P * spatialDiag (B ∪ C)).trace +
        ((k_AB * spatialDiag (B ∪ C) * P).trace -
          (k_AB * spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)).trace) = (M * P).trace := by
      rw [← hc2]; ring
    rw [hc1, hsub_tr, htr0]
  have hk_ABC_L : spatialDiag (A ∪ B ∪ C) * k_AB = k_AB := by
    have hkL := support_left_eq hsuppL
    calc
      spatialDiag (A ∪ B ∪ C) * k_AB
        = spatialDiag (A ∪ B ∪ C) * (spatialDiag (A ∪ B) * k_AB) := by rw [hkL]
      _ = (spatialDiag (A ∪ B ∪ C) * spatialDiag (A ∪ B)) * k_AB := by rw [Matrix.mul_assoc]
      _ = spatialDiag (A ∪ B) * k_AB := by
          rw [spatialDiag_mul_of_subset_right Set.subset_union_left]
      _ = k_AB := hkL
  have hk_ABC_R : k_AB * spatialDiag (A ∪ B ∪ C) = k_AB := by
    have hkR := support_right_eq hsuppR
    calc
      k_AB * spatialDiag (A ∪ B ∪ C)
        = (k_AB * spatialDiag (A ∪ B)) * spatialDiag (A ∪ B ∪ C) := by rw [hkR]
      _ = k_AB * (spatialDiag (A ∪ B) * spatialDiag (A ∪ B ∪ C)) := by rw [Matrix.mul_assoc]
      _ = k_AB * spatialDiag (A ∪ B) := by
          rw [spatialDiag_mul_of_subset_left Set.subset_union_left]
      _ = k_AB := hkR
  have hBC_sub : B ∪ C ⊆ A ∪ B ∪ C := fun x hx ↦ hx.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr
  have hPBC_ABC_L : spatialDiag (A ∪ B ∪ C) * P_BC = P_BC := by
    simp only [P_BC, ← Matrix.mul_assoc, spatialDiag_mul_of_subset_right hBC_sub]
  have hPBC_ABC_R : P_BC * spatialDiag (A ∪ B ∪ C) = P_BC := by
    simp only [P_BC, Matrix.mul_assoc, spatialDiag_mul_of_subset_left hBC_sub]
  have hconj_ABC : spatialDiag (A ∪ B ∪ C) * (k_AB * P_BC - P_BC * k_AB) *
      spatialDiag (A ∪ B ∪ C) = k_AB * P_BC - P_BC * k_AB := by
    rw [mul_sub, sub_mul, ← Matrix.mul_assoc (spatialDiag (A ∪ B ∪ C)) k_AB, hk_ABC_L,
      Matrix.mul_assoc k_AB P_BC, hPBC_ABC_R,
      ← Matrix.mul_assoc (spatialDiag (A ∪ B ∪ C)) P_BC, hPBC_ABC_L,
      Matrix.mul_assoc P_BC k_AB, hk_ABC_R]
  have htr_surv : (M * (P * spatialDiag (B ∪ C) * P)).trace =
      (P_ABC * (k_AB * P_BC - P_BC * k_AB)).trace := by
    dsimp only [P_ABC]
    calc
      (M * (P * spatialDiag (B ∪ C) * P)).trace
        = (k_AB * spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C) * P).trace -
            (spatialDiag (B ∪ C) * k_AB * P * spatialDiag (B ∪ C) * P).trace := by
          simp only [M, sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
      _ = (k_AB * P_BC * P).trace - (k_AB * P * P_BC).trace := by
          congr 1
          · simp only [P_BC, Matrix.mul_assoc]
          · calc (spatialDiag (B ∪ C) * k_AB * P * spatialDiag (B ∪ C) * P).trace
                = (spatialDiag (B ∪ C) * (k_AB * P * spatialDiag (B ∪ C) * P)).trace := by
                  simp only [Matrix.mul_assoc]
              _ = (k_AB * P * spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)).trace :=
                  Matrix.trace_mul_comm _ _
              _ = (k_AB * P * P_BC).trace := by simp only [P_BC, Matrix.mul_assoc]
      _ = (P * (k_AB * P_BC - P_BC * k_AB)).trace := by
          rw [Matrix.trace_mul_comm (k_AB * P_BC) P,
            show (k_AB * P * P_BC).trace = (P * (P_BC * k_AB)).trace by
              calc (k_AB * P * P_BC).trace
                  = (k_AB * (P * P_BC)).trace := by rw [Matrix.mul_assoc]
                _ = ((P * P_BC) * k_AB).trace := Matrix.trace_mul_comm _ _
                _ = (P * (P_BC * k_AB)).trace := by rw [Matrix.mul_assoc],
            ← Matrix.trace_sub, ← mul_sub]
      _ = (P * (spatialDiag (A ∪ B ∪ C) * (k_AB * P_BC - P_BC * k_AB) *
            spatialDiag (A ∪ B ∪ C))).trace := by rw [hconj_ABC]
      _ = (spatialDiag (A ∪ B ∪ C) * P * spatialDiag (A ∪ B ∪ C) *
            (k_AB * P_BC - P_BC * k_AB)).trace := by
          calc (P * (spatialDiag (A ∪ B ∪ C) * (k_AB * P_BC - P_BC * k_AB) *
                spatialDiag (A ∪ B ∪ C))).trace
              = ((P * spatialDiag (A ∪ B ∪ C)) * ((k_AB * P_BC - P_BC * k_AB) *
                  spatialDiag (A ∪ B ∪ C))).trace := by simp only [Matrix.mul_assoc]
            _ = (((k_AB * P_BC - P_BC * k_AB) * spatialDiag (A ∪ B ∪ C)) *
                  (P * spatialDiag (A ∪ B ∪ C))).trace := Matrix.trace_mul_comm _ _
            _ = ((k_AB * P_BC - P_BC * k_AB) * (spatialDiag (A ∪ B ∪ C) * P *
                  spatialDiag (A ∪ B ∪ C))).trace := by simp only [Matrix.mul_assoc]
            _ = (spatialDiag (A ∪ B ∪ C) * P * spatialDiag (A ∪ B ∪ C) *
                  (k_AB * P_BC - P_BC * k_AB)).trace := Matrix.trace_mul_comm _ _
  have htr1 : (M * (2 • (P * spatialDiag (B ∪ C)).trace • P)).trace = 0 := by
    rw [two_smul, mul_add, Matrix.trace_add, mul_smul_comm, Matrix.trace_smul, htr0, smul_zero,
      add_zero]
  have htr2 : (M * (2 • (P * spatialDiag (B ∪ C) * P))).trace =
      2 * (P_ABC * (k_AB * P_BC - P_BC * k_AB)).trace := by
    rw [two_smul, mul_add, Matrix.trace_add, htr_surv, two_mul]
  rw [hexp, mul_sub, Matrix.trace_sub, add_assoc (2 • (P * spatialDiag (B ∪ C)).trace • P),
    mul_add, Matrix.trace_add, htr_mid, add_zero, htr1, htr2]
  ring

/-- Spectral matrix logarithm $\ln A = U \mathrm{diag}(\ln \lambda_i) U^*$ of a Hermitian
matrix `A`. -/
def hermitianMatrixLog {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i ↦ (Real.log (hA.eigenvalues i) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix ι ι ℂ)

theorem hermitianMatrixLog_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    hermitianMatrixLog hA =
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ (Real.log (hA.eigenvalues i) : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [hermitianMatrixLog]

private theorem hermitianMatrixLog_comm_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hermitianMatrixLog hA * A = A * hermitianMatrixLog hA := by
  let U := hA.eigenvectorUnitary
  have hspec := spectral_eq_mul_diagonal hA
  rw [hermitianMatrixLog_def]
  conv_lhs => rhs; rw [hspec]
  conv_rhs => lhs; rw [hspec]
  calc
    ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (Real.log (hA.eigenvalues i) : ℂ)) *
        star (U : Matrix ι ι ℂ)) *
      ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
        star (U : Matrix ι ι ℂ))
      = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (Real.log (hA.eigenvalues i) : ℂ)) *
          (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *
          Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * star (U : Matrix ι ι ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) *
          (Matrix.diagonal (fun i ↦ (Real.log (hA.eigenvalues i) : ℂ)) *
            Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ))) * star (U : Matrix ι ι ℂ) := by
        rw [Unitary.coe_star_mul_self U]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) *
          (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i ↦ (Real.log (hA.eigenvalues i) : ℂ))) *
          star (U : Matrix ι ι ℂ) := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 3; ext i; exact mul_comm _ _
    _ = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
          (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *
          Matrix.diagonal (fun i ↦ (Real.log (hA.eigenvalues i) : ℂ)) *
          star (U : Matrix ι ι ℂ) := by
        rw [Unitary.coe_star_mul_self U]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
          star (U : Matrix ι ι ℂ)) *
        ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (Real.log (hA.eigenvalues i) : ℂ)) *
          star (U : Matrix ι ι ℂ)) := by
        simp only [Matrix.mul_assoc]

private theorem hermitianMatrixLog_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (hermitianMatrixLog hA).IsHermitian := by
  have hdiagH : (Matrix.diagonal fun i ↦ (Real.log (hA.eigenvalues i) : ℂ))ᴴ =
      Matrix.diagonal fun i ↦ (Real.log (hA.eigenvalues i) : ℂ) := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs with hji hij <;> simp_all
  rw [hermitianMatrixLog_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    hdiagH, Matrix.mul_assoc]

theorem restrictedExt_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] {P : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    (spatialDiag Ω * P * spatialDiag Ω + (1 - spatialDiag Ω)).IsHermitian := by
  refine Matrix.IsHermitian.add ?_ (Matrix.IsHermitian.sub Matrix.isHermitian_one
    (spatialDiag_isHermitian Ω))
  have hχ := spatialDiag_isHermitian Ω
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hχ.eq, hP.eq, Matrix.mul_assoc]

/-- Restricted spectral logarithm $\ln P_\Omega$ supported on $\Omega$, defined by applying the
spectral logarithm to $P_\Omega + (I - \chi_\Omega)$. -/
def restrictedLog {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    Matrix ι ι ℂ :=
  hermitianMatrixLog (restrictedExt_isHermitian Ω hP)

theorem restrictedLog_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    restrictedLog Ω P hP = hermitianMatrixLog (restrictedExt_isHermitian Ω hP) := by
  rw [restrictedLog]

theorem restrictedLog_support_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    restrictedLog Ω P hP * (1 - spatialDiag Ω) = 0 := by
  let B := spatialDiag Ω * P * spatialDiag Ω + (1 - spatialDiag Ω)
  have hB : B.IsHermitian := restrictedExt_isHermitian Ω hP
  let U := hB.eigenvectorUnitary
  have hB_fix : B * (1 - spatialDiag Ω) = 1 - spatialDiag Ω := by
    have horth : spatialDiag Ω * (1 - spatialDiag Ω) = 0 := by
      rw [mul_sub, mul_one, spatialDiag_mul_self, sub_self]
    simp only [B, add_mul, Matrix.mul_assoc, horth, mul_zero]
    rw [zero_add, sub_mul, one_mul, mul_sub, mul_one, spatialDiag_mul_self]; abel
  have hdiag_eig : Matrix.diagonal (fun i ↦ (hB.eigenvalues i : ℂ)) *
      (star (U : Matrix ι ι ℂ) * (1 - spatialDiag Ω)) =
      star (U : Matrix ι ι ℂ) * (1 - spatialDiag Ω) := by
    have h1 := star_eigenvectorUnitary_mul_self_mul hB
    calc
      Matrix.diagonal (fun i ↦ (hB.eigenvalues i : ℂ)) *
          (star (U : Matrix ι ι ℂ) * (1 - spatialDiag Ω))
        = (star (U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)) *
            (star (U : Matrix ι ι ℂ) * (1 - spatialDiag Ω)) := by rw [← h1]
      _ = star (U : Matrix ι ι ℂ) * B * ((U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ)) *
            (1 - spatialDiag Ω) := by simp only [Matrix.mul_assoc]
      _ = star (U : Matrix ι ι ℂ) * (B * (1 - spatialDiag Ω)) := by
        rw [show (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 from Unitary.coe_mul_star_self U]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = star (U : Matrix ι ι ℂ) * (1 - spatialDiag Ω) := by rw [hB_fix]
  have hlog_zero : Matrix.diagonal (fun i ↦ (Real.log (hB.eigenvalues i) : ℂ)) *
      (star (U : Matrix ι ι ℂ) * (1 - spatialDiag Ω)) = 0 := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.zero_apply]
    have hij := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hdiag_eig
    simp only [Matrix.diagonal_mul] at hij
    by_cases hval : (star (U : Matrix ι ι ℂ) * (1 - spatialDiag Ω)) i j = 0
    · simp [hval]
    · have heig1 : (hB.eigenvalues i : ℂ) = 1 :=
        mul_right_cancel₀ hval (by simpa using hij)
      have heig1R : hB.eigenvalues i = 1 := by exact_mod_cast heig1
      simp [heig1R]
  rw [restrictedLog_def, hermitianMatrixLog_def, Matrix.mul_assoc, Matrix.mul_assoc,
    hlog_zero, Matrix.mul_zero]

theorem restrictedLog_support_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    (1 - spatialDiag Ω) * restrictedLog Ω P hP = 0 := by
  have hlogH : (restrictedLog Ω P hP).IsHermitian := by
    rw [restrictedLog_def]
    exact hermitianMatrixLog_isHermitian (restrictedExt_isHermitian Ω hP)
  have hprojH : (1 - spatialDiag Ω).IsHermitian :=
    Matrix.IsHermitian.sub Matrix.isHermitian_one (spatialDiag_isHermitian Ω)
  have hstar := congrArg Matrix.conjTranspose (restrictedLog_support_right Ω P hP)
  rw [Matrix.conjTranspose_mul, hlogH.eq, hprojH.eq, Matrix.conjTranspose_zero] at hstar
  exact hstar

theorem restrictedLog_comm_restrictedProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    restrictedLog Ω P hP * (spatialDiag Ω * P * spatialDiag Ω) =
      (spatialDiag Ω * P * spatialDiag Ω) * restrictedLog Ω P hP := by
  let B := spatialDiag Ω * P * spatialDiag Ω + (1 - spatialDiag Ω)
  have hcommB : restrictedLog Ω P hP * B = B * restrictedLog Ω P hP :=
    hermitianMatrixLog_comm_self (restrictedExt_isHermitian Ω hP)
  have hP_eq : spatialDiag Ω * P * spatialDiag Ω = B - (1 - spatialDiag Ω) := by simp [B]
  rw [hP_eq, mul_sub, sub_mul, hcommB, restrictedLog_support_right, restrictedLog_support_left]

/-- Peschel's single-particle entanglement kernel
$k_\Omega = \ln((I_\Omega - P_\Omega) / P_\Omega) = \ln(I_\Omega - P_\Omega) - \ln P_\Omega$
(Eq. 3.6). -/
def peschelKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    Matrix ι ι ℂ :=
  restrictedLog Ω (1 - P) (Matrix.IsHermitian.sub Matrix.isHermitian_one hP) -
    restrictedLog Ω P hP

theorem peschelKernel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    peschelKernel Ω P hP =
      restrictedLog Ω (1 - P) (Matrix.IsHermitian.sub Matrix.isHermitian_one hP) -
        restrictedLog Ω P hP := by
  rw [peschelKernel]

theorem peschelKernel_support_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    (1 - spatialDiag Ω) * peschelKernel Ω P hP = 0 := by
  rw [peschelKernel_def, mul_sub, restrictedLog_support_left,
    restrictedLog_support_left, sub_self]

theorem peschelKernel_support_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    peschelKernel Ω P hP * (1 - spatialDiag Ω) = 0 := by
  rw [peschelKernel_def, sub_mul, restrictedLog_support_right,
    restrictedLog_support_right, sub_self]

theorem peschelKernel_comm_restrictedProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set ι) [DecidablePred (· ∈ Ω)] (P : Matrix ι ι ℂ) (hP : P.IsHermitian) :
    peschelKernel Ω P hP * (spatialDiag Ω * P * spatialDiag Ω) =
      (spatialDiag Ω * P * spatialDiag Ω) * peschelKernel Ω P hP := by
  have h1 : restrictedLog Ω (1 - P) (Matrix.IsHermitian.sub Matrix.isHermitian_one hP) *
      (spatialDiag Ω * P * spatialDiag Ω) =
      (spatialDiag Ω * P * spatialDiag Ω) *
        restrictedLog Ω (1 - P) (Matrix.IsHermitian.sub Matrix.isHermitian_one hP) := by
    have hsplit : spatialDiag Ω * (1 - P) * spatialDiag Ω =
        spatialDiag Ω - spatialDiag Ω * P * spatialDiag Ω := by
      rw [mul_sub, mul_one, sub_mul, spatialDiag_mul_self]
    have hc := restrictedLog_comm_restrictedProj Ω (1 - P)
      (Matrix.IsHermitian.sub Matrix.isHermitian_one hP)
    rw [hsplit, mul_sub, sub_mul] at hc
    have hχ : restrictedLog Ω (1 - P) (Matrix.IsHermitian.sub Matrix.isHermitian_one hP) *
        spatialDiag Ω =
        spatialDiag Ω *
          restrictedLog Ω (1 - P) (Matrix.IsHermitian.sub Matrix.isHermitian_one hP) := by
      rw [support_right_eq (restrictedLog_support_right Ω (1 - P)
        (Matrix.IsHermitian.sub Matrix.isHermitian_one hP)),
        support_left_eq (restrictedLog_support_left Ω (1 - P)
        (Matrix.IsHermitian.sub Matrix.isHermitian_one hP))]
    rw [hχ] at hc
    exact sub_right_inj.mp hc
  rw [peschelKernel_def, sub_mul, mul_sub, h1, restrictedLog_comm_restrictedProj]

/-- Evaluation of the electric Hall trace formula from the restricted logarithmic commutators
(Eqs. 3.3, 3.7): when $k_{AB} = L_{1 - P_{AB}} - L_{P_{AB}}$ and
$12\pi i \mathrm{Tr}(P_{ABC}[L_{1 - P_{AB}}, P_{BC}]) = -3\nu$,
$12\pi i \mathrm{Tr}(P_{ABC}[L_{P_{AB}}, P_{BC}]) = 3\nu$, the trace equals
$\nu/(2\pi) = \sigma_{xy}$. -/
theorem electricHall_from_log_commutator {ι : Type*} [Fintype ι]
    {P_ABC P_BC L_oneSub L_P : Matrix ι ι ℂ} {ν : ℂ}
    (h_oneSub : (12 * Real.pi * Complex.I) * (P_ABC * (L_oneSub * P_BC - P_BC * L_oneSub)).trace =
      -3 * ν)
    (h_P : (12 * Real.pi * Complex.I) * (P_ABC * (L_P * P_BC - P_BC * L_P)).trace = 3 * ν) :
    let k_AB := L_oneSub - L_P;
    -Complex.I * (P_ABC * (k_AB * P_BC - P_BC * k_AB)).trace = ν / (2 * Real.pi) := by
  intro k_AB
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h12 : (12 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [hpi, Complex.I_ne_zero]
  have hsplit : (P_ABC * (k_AB * P_BC - P_BC * k_AB)).trace =
      (P_ABC * (L_oneSub * P_BC - P_BC * L_oneSub)).trace -
        (P_ABC * (L_P * P_BC - P_BC * L_P)).trace := by
    have hmat : P_ABC * (k_AB * P_BC - P_BC * k_AB) =
        P_ABC * (L_oneSub * P_BC - P_BC * L_oneSub) -
          P_ABC * (L_P * P_BC - P_BC * L_P) := by
      simp only [k_AB, sub_mul, mul_sub]; abel
    rw [hmat, Matrix.trace_sub]
  rw [hsplit]
  apply mul_left_cancel₀ h12
  calc
    (12 * Real.pi * Complex.I) *
        (-Complex.I * ((P_ABC * (L_oneSub * P_BC - P_BC * L_oneSub)).trace -
          (P_ABC * (L_P * P_BC - P_BC * L_P)).trace))
      = -Complex.I * ((12 * Real.pi * Complex.I) *
          (P_ABC * (L_oneSub * P_BC - P_BC * L_oneSub)).trace -
          (12 * Real.pi * Complex.I) *
          (P_ABC * (L_P * P_BC - P_BC * L_P)).trace) := by ring
    _ = -Complex.I * (-3 * ν - 3 * ν) := by rw [h_oneSub, h_P]
    _ = 6 * Complex.I * ν := by ring
    _ = (12 * Real.pi * Complex.I) * (ν / (2 * Real.pi)) := by field_simp [hpi]; ring

/-- End-to-end proof of the electric Hall conductance formula (Eq. 3.7) for Peschel's
entanglement Hamiltonian $K_{AB} = Q(\ln((I_{AB} - P_{AB})/P_{AB}))$. -/
theorem electricHall_from_peschel_entanglement {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian)
    {A B C : Set ι}
    [DecidablePred (· ∈ A ∪ B)] [DecidablePred (· ∈ B ∪ C)] [DecidablePred (· ∈ A ∪ B ∪ C)]
    (hdisjCA : Disjoint C A) {ν : ℂ}
    (h_oneSub : (12 * Real.pi * Complex.I) *
      ((spatialDiag (A ∪ B ∪ C) * P * spatialDiag (A ∪ B ∪ C)) *
        (restrictedLog (A ∪ B) (1 - P) (Matrix.IsHermitian.sub Matrix.isHermitian_one hHerm) *
          (spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)) -
         (spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)) *
          restrictedLog (A ∪ B) (1 - P)
            (Matrix.IsHermitian.sub Matrix.isHermitian_one hHerm))).trace = -3 * ν)
    (h_P : (12 * Real.pi * Complex.I) *
      ((spatialDiag (A ∪ B ∪ C) * P * spatialDiag (A ∪ B ∪ C)) *
        (restrictedLog (A ∪ B) P hHerm * (spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)) -
         (spatialDiag (B ∪ C) * P * spatialDiag (B ∪ C)) *
          restrictedLog (A ∪ B) P hHerm)).trace = 3 * ν) :
    let ψ := gaussianState hP hHerm
    let K_AB := quadFermionOp (peschelKernel (A ∪ B) P hHerm)
    let Q_BC := regionCharge (B ∪ C)
    (Complex.I / 2) * ⟪ψ, (K_AB ∘ₗ (Q_BC ∘ₗ Q_BC) - (Q_BC ∘ₗ Q_BC) ∘ₗ K_AB) ψ⟫_ℂ =
      ν / (2 * Real.pi) := by
  dsimp only
  rw [electricHall_wick_commutator hP hHerm hdisjCA
    (peschelKernel_support_left (A ∪ B) P hHerm)
    (peschelKernel_support_right (A ∪ B) P hHerm)
    (peschelKernel_comm_restrictedProj (A ∪ B) P hHerm), peschelKernel_def]
  exact electricHall_from_log_commutator h_oneSub h_P


end Papers.arxiv_2211_04510
