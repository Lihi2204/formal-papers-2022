module

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Papers.arxiv_2211_16254.Thermodynamics
public import Papers.arxiv_2211_16254.ChemicalKinetics
public import Papers.arxiv_2211_16254.EntropyVariables
public import Papers.arxiv_2211_16254.DgOdeDiscretization
import PaperLib.NumericalAnalysis.SummationByParts.Operator
import Papers.arxiv_2211_16254.EntropyConvexity

/-!
# Discrete Temporal Entropy Stability for SBP DGODE (Section 6.3.2)

Formalizes Section 6.3.2 (Theorem 5 and Remark 7) of Ching, Johnson, and Kercher,
*"Positivity-preserving and entropy-bounded discontinuous Galerkin method for the chemically
reacting, compressible Euler equations. Part I: The one-dimensional case"* (`arXiv:2211.16254`).
-/

public section

namespace Papers.arxiv_2211_16254

open scoped BigOperators Matrix
open NumericalAnalysis

/-! ### 5. Discrete Temporal Entropy Stability, Theorem 5, and Remark 7 (Section 6.3.2) -/

section DiscreteTemporalEntropyStability

variable {d n_s : ℕ}

/-- **Entropy stability of the upwind temporal numerical state** (Section 6.3.2, line 2285):
$(\mathsf{v}(y_R) - \mathsf{v}(y_L)) \cdot y_L \le \mathcal{U}(y_R) - \mathcal{U}(y_L)$ on the
admissible thermodynamic domain. -/
theorem upwindNumericalState_entropy_stable {mix : ThermallyPerfectMixture n_s}
    {yL yR : State d n_s}
    (hCL : ∀ i, 0 < stateConc yL i) (hρL : 0 < density mix yL)
    (hustarL : 0 < shiftedInternalEnergyDensity mix yL)
    (hCR : ∀ i, 0 < stateConc yR i) (hρR : 0 < density mix yR)
    (hustarR : 0 < shiftedInternalEnergyDensity mix yR) :
    (entropyVars mix yR - entropyVars mix yL) ⬝ᵥ yL ≤
      entropyPotential mix yR - entropyPotential mix yL := by
  have hyL : IsAdmissibleState mix yL :=
    (isAdmissibleState_iff mix yL).mpr ⟨fun i ↦ (hCL i).le, hρL, hustarL⟩
  have hyR : IsStrictAdmissibleState mix yR :=
    (isStrictAdmissibleState_iff mix yR).mpr ⟨hCR, hρR, hustarR⟩
  have hbreg := mathEntropy_bregman_nonneg mix hyL hyR
  rw [entropyPotential_def, entropyPotential_def, sub_dotProduct]
  rw [dotProduct_sub] at hbreg
  linarith

private theorem sbp_boundary_sum {P : ℕ} (hP : 1 ≤ P) (f : Fin (P + 1) → ℝ) :
    (∑ i : Fin (P + 1),
      (if (i : ℕ) = 0 then (-1 : ℝ) else if (i : ℕ) = P then 1 else 0) * f i) =
    f (Fin.last P) - f 0 := by
  have h0neL : (0 : Fin (P + 1)) ≠ Fin.last P := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (P + 1)))]
  have hLmem : Fin.last P ∈ Finset.univ.erase (0 : Fin (P + 1)) :=
    Finset.mem_erase.mpr ⟨h0neL.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hLmem]
  have hrest :
      (∑ i ∈ (Finset.univ.erase (0 : Fin (P + 1))).erase (Fin.last P),
        (if (i : ℕ) = 0 then (-1 : ℝ) else if (i : ℕ) = P then 1 else 0) * f i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_erase] at hi
    have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
    have hiP : (i : ℕ) ≠ P := fun h ↦ hi.1 (Fin.ext h)
    simp [hi0, hiP]
  have hPne : P ≠ 0 := by omega
  rw [hrest, add_zero]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_last, hPne]
  ring

/-- **SBP Slab Entropy Identity**
(Equations `eq:entropy-stability-proof-A-plus-B` & `eq:entropy-stability-proof-A-inequality`):
for any symmetric, consistent, entropy-conservative two-point numerical state $y^\ddagger$,
$\sum_{i,j} 2 w_i \mathsf{D}_{ij} (y^\ddagger(y_i, y_j) \cdot \mathsf{v}(y_i)) =
U(y_P) - U(y_0)$. -/
theorem sbp_slab_entropy_identity {P : ℕ} (hP : 1 ≤ P)
    (mix : ThermallyPerfectMixture n_s)
    (yStar : State d n_s → State d n_s → State d n_s)
    (y : Fin (P + 1) → State d n_s)
    (hsymm : ∀ a b, yStar a b = yStar b a)
    (hcons : ∀ i : Fin (P + 1), yStar (y i) (y i) = y i)
    (hec : ∀ i j : Fin (P + 1),
      (entropyVars mix (y j) - entropyVars mix (y i)) ⬝ᵥ yStar (y i) (y j) =
        entropyPotential mix (y j) - entropyPotential mix (y i)) :
    (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
      (2 * DiscontinuousGalerkin.gllRefWeights P i * SummationByParts.gllDiffMatrix P i j) *
        (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y i))) =
      mathEntropy mix (y (Fin.last P)) - mathEntropy mix (y 0) := by
  have hP2 : 2 ≤ P + 1 := by omega
  set Q := SummationByParts.stiffnessMatrix
    (DiscontinuousGalerkin.gllRefWeights P) (SummationByParts.gllDiffMatrix P)
  set B := SummationByParts.sbpBoundaryOp (P + 1)
  have hsbp : Q + Qᵀ = B := SummationByParts.gll_sbp_identity hP
  have hB_sum : ∀ f : Fin (P + 1) → ℝ,
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), B i j * f i) = f (Fin.last P) - f 0 := by
    intro f
    have hrow : ∀ i : Fin (P + 1),
        (∑ j : Fin (P + 1), B i j * f i) =
          (if (i : ℕ) = 0 then -1 else if (i : ℕ) = P then 1 else 0) * f i := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp [B, SummationByParts.sbpBoundaryOp_apply_of_two_le hP2]
      · intro j _ hji
        simp [B, SummationByParts.sbpBoundaryOp_apply_of_two_le hP2, hji.symm]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    simp_rw [hrow]
    exact sbp_boundary_sum hP f
  have hQ_row_sum : ∀ i : Fin (P + 1), ∑ j : Fin (P + 1), Q i j = 0 := fun i ↦ by
    simp only [Q, SummationByParts.stiffnessMatrix_apply, ← Finset.mul_sum,
      SummationByParts.sum_gllDiffMatrix_row, mul_zero]
  have hswap :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        Q j i * (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y i))) =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        Q i j * (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm (y j) (y i)]
  have h2Q :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        (2 * DiscontinuousGalerkin.gllRefWeights P i * SummationByParts.gllDiffMatrix P i j) *
          (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y i))) =
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        Q i j * (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y i))) -
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        Q j i * (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y i))) +
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        B i j * (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y i))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hB_ij : Q i j + Q j i = B i j := by
      have := congr_fun (congr_fun hsbp i) j
      simpa using this
    have hQ_ij : Q i j = DiscontinuousGalerkin.gllRefWeights P i *
        SummationByParts.gllDiffMatrix P i j :=
      SummationByParts.stiffnessMatrix_apply _ _ i j
    rw [← hB_ij, hQ_ij]
    ring
  rw [h2Q, hswap, ← Finset.sum_sub_distrib]
  have hec_sum :
      (∑ i : Fin (P + 1),
        ((∑ j : Fin (P + 1), Q i j * (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y i))) -
          (∑ j : Fin (P + 1), Q i j * (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y j))))) =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        Q i j * (entropyPotential mix (y i) - entropyPotential mix (y j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := hec j i
    rw [hsymm (y j) (y i), sub_dotProduct, dotProduct_comm (entropyVars mix (y i)),
      dotProduct_comm (entropyVars mix (y j))] at h1
    rw [← mul_sub, h1]
  rw [hec_sum]
  have hU_sum :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        Q i j * (entropyPotential mix (y i) - entropyPotential mix (y j))) =
      -(entropyPotential mix (y (Fin.last P)) - entropyPotential mix (y 0)) := by
    have hsplit :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          Q i j * (entropyPotential mix (y i) - entropyPotential mix (y j))) =
        (∑ i : Fin (P + 1), (∑ j : Fin (P + 1), Q i j) * entropyPotential mix (y i)) -
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), B i j * entropyPotential mix (y i)) +
          (∑ i : Fin (P + 1), (∑ j : Fin (P + 1), Q i j) * entropyPotential mix (y i)) := by
      have hswapU :
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), Q i j * entropyPotential mix (y j)) =
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), Q j i * entropyPotential mix (y i) :=
        Finset.sum_comm
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hswapU]
      have hRHS :
          (∑ i : Fin (P + 1), (∑ j : Fin (P + 1), Q i j) * entropyPotential mix (y i)) -
            (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), B i j * entropyPotential mix (y i)) +
            (∑ i : Fin (P + 1), (∑ j : Fin (P + 1), Q i j) * entropyPotential mix (y i)) =
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), Q i j * entropyPotential mix (y i)) -
            (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), Q j i * entropyPotential mix (y i)) := by
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hB_ij : Q i j + Q j i = B i j := by
          have := congr_fun (congr_fun hsbp i) j
          simpa using this
        rw [← hB_ij]
        ring
      exact hRHS.symm
    rw [hsplit]
    simp_rw [hQ_row_sum, zero_mul, Finset.sum_const_zero]
    rw [hB_sum]
    ring
  have hB_diag :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        B i j * (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y i))) =
      (y (Fin.last P) ⬝ᵥ entropyVars mix (y (Fin.last P))) -
        (y 0 ⬝ᵥ entropyVars mix (y 0)) := by
    have hdiag : ∀ i : Fin (P + 1),
        (∑ j : Fin (P + 1), B i j * (yStar (y i) (y j) ⬝ᵥ entropyVars mix (y i))) =
        ∑ j : Fin (P + 1), B i j * (y i ⬝ᵥ entropyVars mix (y i)) := fun i ↦ by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; rw [hcons i]
      · simp [B, SummationByParts.sbpBoundaryOp_apply_of_two_le hP2, hij]
    simp_rw [hdiag]
    exact hB_sum (fun i ↦ y i ⬝ᵥ entropyVars mix (y i))
  rw [hU_sum, hB_diag]
  have hU0 : mathEntropy mix (y 0) =
      y 0 ⬝ᵥ entropyVars mix (y 0) - entropyPotential mix (y 0) := by
    rw [entropyPotential_def, dotProduct_comm]; ring
  have hUP : mathEntropy mix (y (Fin.last P)) =
      y (Fin.last P) ⬝ᵥ entropyVars mix (y (Fin.last P)) -
        entropyPotential mix (y (Fin.last P)) := by
    rw [entropyPotential_def, dotProduct_comm]; ring
  linarith [hU0, hUP]

/-- Temporal inflow state $y_n^-$ for slab $n \in \mathrm{Fin}\;N_t$: equals $y_0^{\mathrm{init}}$
at $n = 0$ and the end-of-slab state $y_{n-1}(P)$ for $n > 0$. -/
def slabInflowState {Nt P : ℕ} (yInit : State d n_s)
    (y : Fin Nt → Fin (P + 1) → State d n_s) (n : Fin Nt) : State d n_s :=
  if hn : (n : ℕ) = 0 then yInit else y ⟨(n : ℕ) - 1, by omega⟩ (Fin.last P)

theorem slabInflowState_zero {Nt P : ℕ} (hNt : 0 < Nt) (yInit : State d n_s)
    (y : Fin Nt → Fin (P + 1) → State d n_s) :
    slabInflowState yInit y ⟨0, hNt⟩ = yInit := by
  simp [slabInflowState]

theorem slabInflowState_succ {Nt P : ℕ} (yInit : State d n_s)
    (y : Fin Nt → Fin (P + 1) → State d n_s) (k : ℕ) (hk : k + 1 < Nt) :
    slabInflowState yInit y ⟨k + 1, hk⟩ = y ⟨k, by omega⟩ (Fin.last P) := by
  simp [slabInflowState]

private theorem single_slab_mass_conservation {P : ℕ} (hP : 1 ≤ P)
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech)
    (h : ℝ) (y : Fin (P + 1) → State d n_s) (yLMinus yRMinus : State d n_s)
    (hC : ∀ i s, 0 ≤ stateConc (y i) s)
    (hres : ∀ i : Fin (P + 1),
      projectedDgOdeElementResidual mix mech (ecNumericalState mix) h y yLMinus yRMinus i = 0) :
    density mix (y (Fin.last P)) = density mix yLMinus := by
  have hP2 : 2 ≤ P + 1 := by omega
  let mVec : State d n_s := mkState (fun _ ↦ 0) 0 mix.W
  have hm_dot : ∀ z : State d n_s, mVec ⬝ᵥ z = density mix z := fun z ↦ by
    rw [state_dotProduct_eq]
    simp [mVec, density_apply]
  have htest :
      (∑ i : Fin (P + 1),
        mVec ⬝ᵥ
          projectedDgOdeElementResidual mix mech (ecNumericalState mix) h y yLMinus yRMinus i) =
      0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hres i, dotProduct_zero]
  set Q := SummationByParts.stiffnessMatrix
    (DiscontinuousGalerkin.gllRefWeights P) (SummationByParts.gllDiffMatrix P)
  set B := SummationByParts.sbpBoundaryOp (P + 1)
  have hsbp : Q + Qᵀ = B := SummationByParts.gll_sbp_identity hP
  have h0_ne_last : (0 : Fin (P + 1)) ≠ Fin.last P := fun heq ↦ by
    have hv := congrArg Fin.val heq; simp at hv; omega
  have hbdry :
      (∑ i : Fin (P + 1),
        mVec ⬝ᵥ
          ((if i = 0 then upwindNumericalState (y 0) yLMinus (-1) - (-1 : ℝ) • y 0 else 0) +
            if i = Fin.last P then
              upwindNumericalState (y (Fin.last P)) yRMinus 1 - (1 : ℝ) • y (Fin.last P)
            else 0)) =
      density mix (y 0) - density mix yLMinus := by
    have hsplit : ∀ i : Fin (P + 1),
        mVec ⬝ᵥ
          ((if i = 0 then upwindNumericalState (y 0) yLMinus (-1) - (-1 : ℝ) • y 0 else 0) +
            if i = Fin.last P then
              upwindNumericalState (y (Fin.last P)) yRMinus 1 - (1 : ℝ) • y (Fin.last P)
            else 0) =
        (if i = 0 then density mix (y 0) - density mix yLMinus else 0) := fun i ↦ by
      by_cases hi0 : i = 0
      · subst hi0
        have hvec : -yLMinus - (-1 : ℝ) • y 0 = y 0 + (-1 : ℝ) • yLMinus := by
          ext idx; simp; ring
        simp only [h0_ne_last, ↓reduceIte, add_zero,
          upwindNumericalState_of_neg _ _ (by norm_num : (-1 : ℝ) < 0), hm_dot, hvec,
          density_add, density_smul]
        ring
      · by_cases hiP : i = Fin.last P
        · subst hiP
          simp [hi0]
        · simp [hi0, hiP]
    simp_rw [hsplit]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; simp [hi0]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  have hsrc : ∀ i : Fin (P + 1),
      mVec ⬝ᵥ ((h / 2) • chemicalSource mix mech (y i)) = 0 := fun i ↦ by
    rw [dotProduct_smul, state_dotProduct_eq]
    simp only [mVec, chemicalSource_def, stateMomentum_mkState, Finset.sum_const_zero,
      stateTotalEnergy_mkState, add_zero, stateConc_mkState,
      chemicalSource_mass_conservation mix mech hmass (y i), smul_eq_mul, mul_zero]
  let phi : Fin (P + 1) → Fin (P + 1) → ℝ := fun i j ↦
    density mix (ecNumericalState mix (y i) (y j))
  have hphi_symm : ∀ i j, phi i j = phi j i := fun i j ↦ by
    dsimp only [phi]
    rw [ecNumericalState_symm]
  have hvol :
      (∑ i : Fin (P + 1),
        mVec ⬝ᵥ
          (DiscontinuousGalerkin.gllRefWeights P i •
            ((2 : ℝ) •
                (∑ j : Fin (P + 1),
                  SummationByParts.gllDiffMatrix P i j • ecNumericalState mix (y i) (y j)) -
              (h / 2) • chemicalSource mix mech (y i)))) =
      density mix (y (Fin.last P)) - density mix (y 0) := by
    have hterm : ∀ i : Fin (P + 1),
        mVec ⬝ᵥ
          (DiscontinuousGalerkin.gllRefWeights P i •
            ((2 : ℝ) •
                (∑ j : Fin (P + 1),
                  SummationByParts.gllDiffMatrix P i j • ecNumericalState mix (y i) (y j)) -
              (h / 2) • chemicalSource mix mech (y i))) =
        ∑ j : Fin (P + 1), (2 * Q i j) * phi i j := fun i ↦ by
      rw [dotProduct_smul, dotProduct_sub, hsrc i, sub_zero, dotProduct_smul, dotProduct_sum]
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_smul, hm_dot, smul_eq_mul]
      have hQij : Q i j = DiscontinuousGalerkin.gllRefWeights P i *
          SummationByParts.gllDiffMatrix P i j :=
        SummationByParts.stiffnessMatrix_apply _ _ i j
      rw [hQij]
      dsimp only [phi]
      ring
    simp_rw [hterm]
    have h2Q_phi :
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), (2 * Q i j) * phi i j) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), B i j * phi i j := by
      have hswap :
          (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), Q j i * phi i j) =
          ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), Q i j * phi i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hphi_symm j i]
      calc (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), (2 * Q i j) * phi i j)
          = (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), Q i j * phi i j) +
              (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), Q j i * phi i j) := by
            rw [hswap, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), B i j * phi i j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hBij : Q i j + Q j i = B i j := by
              have := congr_fun (congr_fun hsbp i) j
              simpa using this
            rw [← hBij]
            ring
    rw [h2Q_phi]
    have hB_phi : ∀ i : Fin (P + 1),
        (∑ j : Fin (P + 1), B i j * phi i j) =
          (if (i : ℕ) = 0 then -1 else if (i : ℕ) = P then 1 else 0) * phi i i := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp [B, SummationByParts.sbpBoundaryOp_apply_of_two_le hP2]
      · intro j _ hji
        simp [B, SummationByParts.sbpBoundaryOp_apply_of_two_le hP2, hji.symm]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    simp_rw [hB_phi]
    have hphi_diag : ∀ i : Fin (P + 1), phi i i = density mix (y i) := fun i ↦ by
      dsimp only [phi]
      rw [density_apply, density_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [ecNumericalState_def, stateConc_mkState]
      rw [Real.logarithmicMean_self (hC i s)]
    simp_rw [hphi_diag]
    exact sbp_boundary_sum hP (fun i ↦ density mix (y i))
  have hsum_split :
      (∑ i : Fin (P + 1),
        mVec ⬝ᵥ
          projectedDgOdeElementResidual mix mech (ecNumericalState mix) h y yLMinus yRMinus i) =
      (density mix (y 0) - density mix yLMinus) +
        (density mix (y (Fin.last P)) - density mix (y 0)) := by
    have hpt : ∀ i : Fin (P + 1),
        mVec ⬝ᵥ
          projectedDgOdeElementResidual mix mech (ecNumericalState mix) h y yLMinus yRMinus i =
        mVec ⬝ᵥ
          ((if i = 0 then upwindNumericalState (y 0) yLMinus (-1) - (-1 : ℝ) • y 0 else 0) +
            if i = Fin.last P then
              upwindNumericalState (y (Fin.last P)) yRMinus 1 - (1 : ℝ) • y (Fin.last P)
            else 0) +
        mVec ⬝ᵥ
          (DiscontinuousGalerkin.gllRefWeights P i •
            ((2 : ℝ) •
                (∑ j : Fin (P + 1),
                  SummationByParts.gllDiffMatrix P i j • ecNumericalState mix (y i) (y j)) -
              (h / 2) • chemicalSource mix mech (y i))) := fun i ↦ by
      rw [projectedDgOdeElementResidual_def, dotProduct_add]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, hbdry, hvol]
  rw [hsum_split] at htest
  linarith

private theorem single_slab_entropy_stable {P : ℕ} (hP : 1 ≤ P)
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech)
    {h : ℝ} (hh : 0 < h) (y : Fin (P + 1) → State d n_s) (yLMinus yRMinus : State d n_s)
    (hCL : ∀ s, 0 < stateConc yLMinus s) (hρL : 0 < density mix yLMinus)
    (hustarL : 0 < shiftedInternalEnergyDensity mix yLMinus)
    (hC : ∀ i s, 0 < stateConc (y i) s) (hρ : ∀ i, 0 < density mix (y i))
    (hustar : ∀ i, 0 < shiftedInternalEnergyDensity mix (y i))
    (hres : ∀ i : Fin (P + 1),
      projectedDgOdeElementResidual mix mech (ecNumericalState mix) h y yLMinus yRMinus i = 0) :
    mathEntropy mix (y (Fin.last P)) ≤ mathEntropy mix yLMinus := by
  have htest :
      (∑ i : Fin (P + 1),
        projectedDgOdeElementResidual mix mech (ecNumericalState mix) h y yLMinus yRMinus i ⬝ᵥ
          entropyVars mix (y i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hres i, zero_dotProduct]
  have h0_ne_last : (0 : Fin (P + 1)) ≠ Fin.last P := fun heq ↦ by
    have hv := congrArg Fin.val heq; simp at hv; omega
  have hbdry :
      (∑ i : Fin (P + 1),
        ((if i = 0 then upwindNumericalState (y 0) yLMinus (-1) - (-1 : ℝ) • y 0 else 0) +
          if i = Fin.last P then
            upwindNumericalState (y (Fin.last P)) yRMinus 1 - (1 : ℝ) • y (Fin.last P)
          else 0) ⬝ᵥ entropyVars mix (y i)) =
      (y 0 - yLMinus) ⬝ᵥ entropyVars mix (y 0) := by
    have hsplit : ∀ i : Fin (P + 1),
        ((if i = 0 then upwindNumericalState (y 0) yLMinus (-1) - (-1 : ℝ) • y 0 else 0) +
          if i = Fin.last P then
            upwindNumericalState (y (Fin.last P)) yRMinus 1 - (1 : ℝ) • y (Fin.last P)
          else 0) ⬝ᵥ entropyVars mix (y i) =
        (if i = 0 then (y 0 - yLMinus) ⬝ᵥ entropyVars mix (y 0) else 0) := fun i ↦ by
      by_cases hi0 : i = 0
      · subst hi0
        simp [h0_ne_last]
        ring
      · by_cases hiP : i = Fin.last P
        · subst hiP
          simp [hi0]
        · simp [hi0, hiP]
    simp_rw [hsplit]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; simp [hi0]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  have hvol_ec :
      (∑ i : Fin (P + 1),
        (DiscontinuousGalerkin.gllRefWeights P i •
          ((2 : ℝ) •
            (∑ j : Fin (P + 1),
              SummationByParts.gllDiffMatrix P i j • ecNumericalState mix (y i) (y j)))) ⬝ᵥ
          entropyVars mix (y i)) =
      mathEntropy mix (y (Fin.last P)) - mathEntropy mix (y 0) := by
    have hrewrite :
        (∑ i : Fin (P + 1),
          (DiscontinuousGalerkin.gllRefWeights P i •
            ((2 : ℝ) •
              (∑ j : Fin (P + 1),
                SummationByParts.gllDiffMatrix P i j • ecNumericalState mix (y i) (y j)))) ⬝ᵥ
            entropyVars mix (y i)) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          (2 * DiscontinuousGalerkin.gllRefWeights P i * SummationByParts.gllDiffMatrix P i j) *
            (ecNumericalState mix (y i) (y j) ⬝ᵥ entropyVars mix (y i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, sum_dotProduct,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
      ring
    rw [hrewrite]
    exact sbp_slab_entropy_identity hP mix (ecNumericalState mix) y
      (ecNumericalState_symm mix)
      (fun i ↦ ecNumericalState_consistent (hC i) (hρ i) (hustar i))
      (fun i j ↦ ecNumericalState_entropy_conservative
        (hC i) (hρ i) (hustar i) (hC j) (hρ j) (hustar j))
  have hB_nonneg :
      0 ≤ -∑ i : Fin (P + 1),
        (DiscontinuousGalerkin.gllRefWeights P i • ((h / 2) • chemicalSource mix mech (y i))) ⬝ᵥ
          entropyVars mix (y i) := by
    rw [neg_nonneg]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hw : 0 < DiscontinuousGalerkin.gllRefWeights P i :=
      DiscontinuousGalerkin.gllRefWeights_pos hP i
    have hdiss := chemicalSource_dot_entropyVars_nonpos mix mech hmass (hC i) (hρ i) (hustar i)
    exact mul_nonpos_of_nonneg_of_nonpos hw.le
      (mul_nonpos_of_nonneg_of_nonpos (half_pos hh).le hdiss)
  have hsum_split :
      (∑ i : Fin (P + 1),
        projectedDgOdeElementResidual mix mech (ecNumericalState mix) h y yLMinus yRMinus i ⬝ᵥ
          entropyVars mix (y i)) =
      (y 0 - yLMinus) ⬝ᵥ entropyVars mix (y 0) +
        (mathEntropy mix (y (Fin.last P)) - mathEntropy mix (y 0)) +
        (-∑ i : Fin (P + 1),
          (DiscontinuousGalerkin.gllRefWeights P i • ((h / 2) • chemicalSource mix mech (y i))) ⬝ᵥ
            entropyVars mix (y i)) := by
    have hbdry' :
        (∑ i : Fin (P + 1),
          (if i = 0 then upwindNumericalState (y 0) yLMinus (-1) - (-1 : ℝ) • y 0 else 0) ⬝ᵥ
            entropyVars mix (y i)) +
        (∑ i : Fin (P + 1),
          (if i = Fin.last P then
            upwindNumericalState (y (Fin.last P)) yRMinus 1 - (1 : ℝ) • y (Fin.last P)
          else 0) ⬝ᵥ entropyVars mix (y i)) =
        (y 0 - yLMinus) ⬝ᵥ entropyVars mix (y 0) := by
      rw [← Finset.sum_add_distrib]
      simpa only [add_dotProduct] using hbdry
    simp_rw [projectedDgOdeElementResidual_def, add_dotProduct, smul_sub, sub_dotProduct]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hbdry', hvol_ec]
    rw [sub_dotProduct]
    ring
  have hupwind := upwindNumericalState_entropy_stable hCL hρL hustarL (hC 0) (hρ 0) (hustar 0)
  have hU0 : mathEntropy mix (y 0) =
      entropyVars mix (y 0) ⬝ᵥ y 0 - entropyPotential mix (y 0) := by
    rw [entropyPotential_def]; ring
  have hUL : mathEntropy mix yLMinus =
      entropyVars mix yLMinus ⬝ᵥ yLMinus - entropyPotential mix yLMinus := by
    rw [entropyPotential_def]; ring
  have hiface :
      mathEntropy mix (y (Fin.last P)) - mathEntropy mix yLMinus ≤
        (y 0 - yLMinus) ⬝ᵥ entropyVars mix (y 0) +
          (mathEntropy mix (y (Fin.last P)) - mathEntropy mix (y 0)) := by
    rw [sub_dotProduct] at hupwind
    rw [sub_dotProduct, dotProduct_comm (y 0), dotProduct_comm yLMinus]
    linarith [hU0, hUL, hupwind]
  rw [hsum_split] at htest
  linarith [htest, hB_nonneg, hiface]

/-- **Theorem 5 (Discrete Mass Conservation)**: if the entropy-conservative SBP DGODE residual
vanishes on every temporal slab $n = 0, \dots, N_t - 1$ ($N_t \ge 1, P \ge 1$) with a
mass-conserving chemical reaction mechanism, then total mixture density is conserved:
$\rho(y_{N_t - 1}(P)) = \rho(y_0^{\mathrm{init}})$. -/
theorem sbp_dgOde_mass_conservation {Nt P : ℕ} (hNt : 0 < Nt) (hP : 1 ≤ P)
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech)
    (h : Fin Nt → ℝ) (yInit : State d n_s) (y : Fin Nt → Fin (P + 1) → State d n_s)
    (hC : ∀ n i s, 0 ≤ stateConc (y n i) s)
    (hres : ∀ (n : Fin Nt) (i : Fin (P + 1)),
      projectedDgOdeElementResidual mix mech (ecNumericalState mix) (h n) (y n)
        (slabInflowState yInit y n) (y n (Fin.last P)) i = 0) :
    density mix (y ⟨Nt - 1, by omega⟩ (Fin.last P)) = density mix yInit := by
  suffices hstep : ∀ k (hk : k < Nt),
      density mix (y ⟨k, hk⟩ (Fin.last P)) = density mix yInit from
    hstep (Nt - 1) (by omega)
  intro k
  induction k with
  | zero =>
    intro hk
    have h1 := single_slab_mass_conservation hP mix mech hmass (h ⟨0, hk⟩) (y ⟨0, hk⟩)
      (slabInflowState yInit y ⟨0, hk⟩) (y ⟨0, hk⟩ (Fin.last P)) (hC ⟨0, hk⟩) (hres ⟨0, hk⟩)
    rw [slabInflowState_zero hk] at h1
    exact h1
  | succ m ih =>
    intro hk
    have h1 := single_slab_mass_conservation hP mix mech hmass (h ⟨m + 1, hk⟩) (y ⟨m + 1, hk⟩)
      (slabInflowState yInit y ⟨m + 1, hk⟩) (y ⟨m + 1, hk⟩ (Fin.last P))
      (hC ⟨m + 1, hk⟩) (hres ⟨m + 1, hk⟩)
    rw [slabInflowState_succ yInit y m hk, ih (by omega)] at h1
    exact h1

/-- **Theorem 5 (Discrete Mathematical Entropy Stability)**: if the entropy-conservative SBP
DGODE residual vanishes on every temporal slab $n = 0, \dots, N_t - 1$ ($N_t \ge 1, P \ge 1$)
with step sizes $h_n > 0$ on admissible thermodynamic states, then
$U(y_{N_t - 1}(P)) \le U(y_0^{\mathrm{init}})$ (Equation `eq:entropy-stability-definition`). -/
theorem sbp_dgOde_entropy_stable {Nt P : ℕ} (hNt : 0 < Nt) (hP : 1 ≤ P)
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech)
    {h : Fin Nt → ℝ} (hh : ∀ n, 0 < h n)
    (yInit : State d n_s) (y : Fin Nt → Fin (P + 1) → State d n_s)
    (hCL : ∀ s, 0 < stateConc yInit s) (hρL : 0 < density mix yInit)
    (hustarL : 0 < shiftedInternalEnergyDensity mix yInit)
    (hC : ∀ n i s, 0 < stateConc (y n i) s) (hρ : ∀ n i, 0 < density mix (y n i))
    (hustar : ∀ n i, 0 < shiftedInternalEnergyDensity mix (y n i))
    (hres : ∀ (n : Fin Nt) (i : Fin (P + 1)),
      projectedDgOdeElementResidual mix mech (ecNumericalState mix) (h n) (y n)
        (slabInflowState yInit y n) (y n (Fin.last P)) i = 0) :
    mathEntropy mix (y ⟨Nt - 1, by omega⟩ (Fin.last P)) ≤ mathEntropy mix yInit := by
  suffices hstep : ∀ k (hk : k < Nt),
      mathEntropy mix (y ⟨k, hk⟩ (Fin.last P)) ≤ mathEntropy mix yInit from
    hstep (Nt - 1) (by omega)
  intro k
  induction k with
  | zero =>
    intro hk
    have h1 := single_slab_entropy_stable hP mix mech hmass (hh ⟨0, hk⟩) (y ⟨0, hk⟩)
      (slabInflowState yInit y ⟨0, hk⟩) (y ⟨0, hk⟩ (Fin.last P))
      (by rw [slabInflowState_zero hk]; exact hCL)
      (by rw [slabInflowState_zero hk]; exact hρL)
      (by rw [slabInflowState_zero hk]; exact hustarL)
      (hC ⟨0, hk⟩) (hρ ⟨0, hk⟩) (hustar ⟨0, hk⟩) (hres ⟨0, hk⟩)
    rw [slabInflowState_zero hk] at h1
    exact h1
  | succ m ih =>
    intro hk
    have h1 := single_slab_entropy_stable hP mix mech hmass (hh ⟨m + 1, hk⟩) (y ⟨m + 1, hk⟩)
      (slabInflowState yInit y ⟨m + 1, hk⟩) (y ⟨m + 1, hk⟩ (Fin.last P))
      (by rw [slabInflowState_succ yInit y m hk]; exact hC ⟨m, by omega⟩ (Fin.last P))
      (by rw [slabInflowState_succ yInit y m hk]; exact hρ ⟨m, by omega⟩ (Fin.last P))
      (by rw [slabInflowState_succ yInit y m hk]; exact hustar ⟨m, by omega⟩ (Fin.last P))
      (hC ⟨m + 1, hk⟩) (hρ ⟨m + 1, hk⟩) (hustar ⟨m + 1, hk⟩) (hres ⟨m + 1, hk⟩)
    rw [slabInflowState_succ yInit y m hk] at h1
    exact h1.trans (ih (by omega))

/-- **Theorem 5 (Minimum Specific Thermodynamic Entropy Principle)**: combining discrete mass
conservation (`sbp_dgOde_mass_conservation`) and mathematical entropy stability
(`sbp_dgOde_entropy_stable`) yields $s(y_{N_t - 1}(P)) \ge s(y_0^{\mathrm{init}})$
(Equation `eq:entropy-stability-specific-thermodynamic-entropy`). -/
theorem sbp_dgOde_specificEntropy_ge {Nt P : ℕ} (hNt : 0 < Nt) (hP : 1 ≤ P)
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech)
    {h : Fin Nt → ℝ} (hh : ∀ n, 0 < h n)
    (yInit : State d n_s) (y : Fin Nt → Fin (P + 1) → State d n_s)
    (hCL : ∀ s, 0 < stateConc yInit s) (hρL : 0 < density mix yInit)
    (hustarL : 0 < shiftedInternalEnergyDensity mix yInit)
    (hC : ∀ n i s, 0 < stateConc (y n i) s) (hρ : ∀ n i, 0 < density mix (y n i))
    (hustar : ∀ n i, 0 < shiftedInternalEnergyDensity mix (y n i))
    (hres : ∀ (n : Fin Nt) (i : Fin (P + 1)),
      projectedDgOdeElementResidual mix mech (ecNumericalState mix) (h n) (y n)
        (slabInflowState yInit y n) (y n (Fin.last P)) i = 0) :
    specificEntropy mix yInit ≤ specificEntropy mix (y ⟨Nt - 1, by omega⟩ (Fin.last P)) := by
  have hmass_eq := sbp_dgOde_mass_conservation hNt hP mix mech hmass h yInit y
    (fun n i s ↦ (hC n i s).le) hres
  have hent_le := sbp_dgOde_entropy_stable hNt hP mix mech hmass hh yInit y
    hCL hρL hustarL hC hρ hustar hres
  set yF := y ⟨Nt - 1, by omega⟩ (Fin.last P)
  have hρF : 0 < density mix yF := by rw [hmass_eq]; exact hρL
  have hUF : mathEntropy mix yF = -(density mix yF * specificEntropy mix yF) := by
    rw [mathEntropy_def, volumetricEntropy_eq_density_mul_specificEntropy mix hρF.ne']
  have hU0 : mathEntropy mix yInit = -(density mix yInit * specificEntropy mix yInit) := by
    rw [mathEntropy_def, volumetricEntropy_eq_density_mul_specificEntropy mix hρL.ne']
  rw [hUF, hU0, hmass_eq] at hent_le
  nlinarith [hρL]

/-- **Remark 7 (Hybrid DGODE Switching Step)**: chooses the standard DGODE solution
$y^{\mathrm{std}}$ whenever $s(y^{\mathrm{std}}) \ge s(y_0)$, and falls back to the
entropy-stable DGODE solution $y^{\mathrm{ES}}$ otherwise. -/
noncomputable def hybridDgOdeStep (mix : ThermallyPerfectMixture n_s)
    (yInit yStd yES : State d n_s) : State d n_s :=
  if specificEntropy mix yInit ≤ specificEntropy mix yStd then yStd else yES

theorem hybridDgOdeStep_def (mix : ThermallyPerfectMixture n_s)
    (yInit yStd yES : State d n_s) :
    hybridDgOdeStep mix yInit yStd yES =
      if specificEntropy mix yInit ≤ specificEntropy mix yStd then yStd else yES := by rfl

/-- **Remark 7 (Specific Entropy Preservation of Hybrid DGODE)**: whenever the fallback
entropy-stable DGODE step satisfies $s(y^{\mathrm{ES}}) \ge s(y_0)$, the hybrid step guarantees
$s(y_{\mathrm{out}}) \ge s(y_0)$. -/
theorem hybridDgOdeStep_specificEntropy_ge (mix : ThermallyPerfectMixture n_s)
    {yInit yStd yES : State d n_s}
    (hES : specificEntropy mix yInit ≤ specificEntropy mix yES) :
    specificEntropy mix yInit ≤ specificEntropy mix (hybridDgOdeStep mix yInit yStd yES) := by
  rw [hybridDgOdeStep_def]
  split_ifs with h
  · exact h
  · exact hES

end DiscreteTemporalEntropyStability

end Papers.arxiv_2211_16254
