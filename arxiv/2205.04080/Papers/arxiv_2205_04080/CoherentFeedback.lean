module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.LinearQuantumSystem

/-!
# Quantum Coherent Feedback Networks, Gough–James Products, and Hybrid Atom-Optomechanics

Section 8 of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*,
`arXiv:2205.04080v1`, formalized under standard Lean axioms: coherent feedback linear networks,
causal in-loop elimination, quadrature intertwining, Gough–James SLH products, and the hybrid
atom-optomechanical experiment.

## Main declarations
- `Papers.«arxiv-2205.04080».directHint`, `Papers.«arxiv-2205.04080».FeedbackPlant`,
  `Papers.«arxiv-2205.04080».closedLoop_inLoop_elimination`,
  `Papers.«arxiv-2205.04080».closedLoopQuadA_eq_intertwine`.
- `Papers.«arxiv-2205.04080».OperatorSLH`, `Papers.«arxiv-2205.04080».seriesSLH_assoc`,
  `Papers.«arxiv-2205.04080».cascadeBosonicSLH_apr3_6_counterexample`,
  `Papers.«arxiv-2205.04080».spinMembraneHeff_eq`.

## Source correspondence
- Subsection 8.1, Eqs. `dec31-2`–`dec31-9`, `eq:direct-7`, `syn_performance`, Remark 8.1 (lines
  2853–3096): `directXi`, `directB12`, `directB21`, `directHint`,
  `neg_I_smul_comm_directHint_plant`, `neg_I_smul_comm_directHint_controller`,
  `cavity_cooling_numberState_fin1`, `FeedbackPlant`, `CausalFeedbackController`,
  `closedLoop_inLoop_elimination`, `closedLoopQuadA_eq_intertwine`,
  `closedLoopQuadG_eq_intertwine`, `closedLoopQuadBEC_eq_intertwine`.
- Subsection 8.2, `eq:Series_product`, Eqs. `apr3-1`–`apr3-15`, Remark 8.2 `apr14-1`–`apr14-3`,
  `apr14-7` (lines 3099–3501): `OperatorSLH`, `concatSLH`, `seriesSLH`, `seriesSLH_assoc`,
  `spinEnsembleSLH`, `laserSLH`, `cascadeBosonicSLH`, `quadC_cascadeBosonicSLH`,
  `quadA_cascadeBosonicSLH`, `cascadeBosonicSLH_apr3_6_counterexample`, `membraneBosonicSLH`,
  `membraneBosonicSLH_quadDCBA`, `membrane_cascade_interaction_eq`, `quadrature_phaseShifter_eq`,
  `spinMembraneHint1_eq`, `spinMembraneHint2_eq`, `spinMembraneL2_eq`, `spinMembraneHeff_eq`.
-/

@[expose] public section
namespace Papers.arxiv_2205_04080
open Matrix SymmetricFock
open scoped InnerProductSpace Matrix ComplexOrder

/-! ### Subsection 8.1: Direct Interaction Hamiltonian and Cavity Cooling Identity -/
section DirectCoupling
variable {ι_p ι_k : Type*}
/-- Doubled-up direct interaction matrix $\Xi = \Delta(\imath K_-, \imath K_+)$. -/
def directXi (Kminus Kplus : Matrix ι_k ι_p ℂ) : Matrix (ι_k ⊕ ι_k) (ι_p ⊕ ι_p) ℂ :=
  doubledUp (Complex.I • Kminus) (Complex.I • Kplus)
/-- Direct coupling matrix $\mathcal{B}_{12} = -\Delta(K_-, K_+)^\flat$ from controller to plant. -/
def directB12 [Fintype ι_p] [DecidableEq ι_p] [Fintype ι_k] [DecidableEq ι_k]
    (Kminus Kplus : Matrix ι_k ι_p ℂ) : Matrix (ι_p ⊕ ι_p) (ι_k ⊕ ι_k) ℂ :=
  -flatAdjoint (doubledUp Kminus Kplus)
/-- Direct coupling matrix $\mathcal{B}_{21} = \Delta(K_-, K_+)$ from plant to controller. -/
def directB21 (Kminus Kplus : Matrix ι_k ι_p ℂ) : Matrix (ι_k ⊕ ι_k) (ι_p ⊕ ι_p) ℂ :=
  doubledUp Kminus Kplus
/-- Direct plant-controller interaction Hamiltonian $\mathbf{H}_{\mathrm{int}}$. -/
noncomputable def directHint {A : Type*} [Ring A] [Star A] [Algebra ℂ A] [Fintype ι_p] [Fintype ι_k]
    (Kminus Kplus : Matrix ι_k ι_p ℂ) (ap : ι_p ⊕ ι_p → A) (ak : ι_k ⊕ ι_k → A) : A :=
  (1 / 2 : ℂ) • (quadForm (fun i ↦ star (ap i)) (directXi Kminus Kplus)ᴴ ak +
    quadForm (fun j ↦ star (ak j)) (directXi Kminus Kplus) ap)
theorem directB21_eq_neg_flatAdjoint_directB12 [Fintype ι_p] [DecidableEq ι_p] [Fintype ι_k]
    [DecidableEq ι_k] (Kminus Kplus : Matrix ι_k ι_p ℂ) :
    directB21 Kminus Kplus = -flatAdjoint (directB12 Kminus Kplus) := by simp [directB12, directB21]
theorem isDoubledUp_directB12 [Fintype ι_p] [DecidableEq ι_p] [Fintype ι_k] [DecidableEq ι_k]
    (Kminus Kplus : Matrix ι_k ι_p ℂ) : IsDoubledUp (directB12 Kminus Kplus) :=
  (isDoubledUp_doubledUp Kminus Kplus).flatAdjoint.neg
theorem isDoubledUp_directB21 (Kminus Kplus : Matrix ι_k ι_p ℂ) :
    IsDoubledUp (directB21 Kminus Kplus) := isDoubledUp_doubledUp Kminus Kplus
private lemma directXi_eq_I_smul_jDiag_mul [Fintype ι_k] [DecidableEq ι_k]
    (Kminus Kplus : Matrix ι_k ι_p ℂ) :
    directXi Kminus Kplus = Complex.I • (jDiag ι_k * doubledUp Kminus Kplus) := by
  have h := neg_I_smul_jDiag_mul_doubledUp (ι := ι_k) (-Kminus) (-Kplus)
  rw [← doubledUp_neg, Matrix.mul_neg, smul_neg, neg_smul, neg_neg, smul_neg, smul_neg, neg_smul,
    neg_neg, neg_smul, neg_neg] at h; exact h.symm
section DirectCommutators
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
private lemma comm_symm_quadForm {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {M : Matrix (n ⊕ n) (m ⊕ m) ℂ} (hM : IsDoubledUp M) (u : m ⊕ m → A) (v : n ⊕ n → A)
    (hu : ∀ r, star (u r) = u r.swap) (hv : ∀ s, star (v s) = v s.swap)
    (hccr : ∀ r s, u r * star (u s) - star (u s) * u r = jDiag m r s • (1 : A))
    (huv : ∀ r s, u r * v s - v s * u r = 0)
    (huv_star : ∀ r s, u r * star (v s) - star (v s) * u r = 0) (r : m ⊕ m) :
    let H := (1 / 2 : ℂ) • (quadForm (fun i ↦ star (u i)) Mᴴ v + quadForm (fun j ↦ star (v j)) M u)
    u r * H - H * u r = ∑ s : n ⊕ n, (jDiag m * Mᴴ) r s • v s := by
  classical
  intro H; have hself (x y : m ⊕ m) : u x * u y - u y * u x = jSymp m x y • (1 : A) := by
    have hc := hccr x y.swap; rw [hu, Sum.swap_swap] at hc; rw [hc]; congr 1
    cases x <;> cases y <;> simp [jDiag_def, jSymp_def, Matrix.one_apply]
  have h1 := commutator_quadForm_eq u (fun i ↦ star (u i)) v Mᴴ (jDiag m) 0 hccr
    (fun i k ↦ by simp [huv i k]) r
  have h2 := commutator_quadForm_eq u (fun j ↦ star (v j)) u M 0 (jSymp m)
    (fun i j ↦ by simp [huv_star i j]) hself r
  simp only [Matrix.zero_mul, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
    zero_add] at h1 h2
  have hsw (N : Matrix (m ⊕ m) (n ⊕ n) ℂ) :
      (∑ s, N r s • star (v s)) = ∑ t, (N * swapDiag n) r t • v t := by
    have hmul (t : n ⊕ n) : (N * swapDiag n) r t = N r t.swap := by
      cases t <;> simp [swapDiag_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    simp_rw [hv, hmul]; simp [Fintype.sum_sum_type, add_comm]
  have hc : conjMat M = swapDiag n * M * swapDiag m := by
    nth_rw 2 [← (isDoubledUp_iff_swapDiag_conjMat M).mp hM]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, swapDiag_mul_self, Matrix.one_mul, Matrix.mul_assoc,
      swapDiag_mul_self, Matrix.mul_one]
  have hjM : jSymp m * Mᵀ * swapDiag n = jDiag m * Mᴴ := by
    rw [← conjMat_transpose_eq_conjTranspose, hc, transpose_mul, transpose_mul, swapDiag_transpose,
      swapDiag_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, jDiag_mul_swapDiag,
      Matrix.mul_assoc]
  have hsp (a x y : A) : a * (x + y) - (x + y) * a = (a * x - x * a) + (a * y - y * a) := by
    noncomm_ring
  rw [hsw, Matrix.mul_assoc, ← Matrix.mul_assoc (jSymp m), hjM] at h2; dsimp only [H]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, hsp, h1, h2,
    ← Finset.sum_add_distrib, Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← two_smul ℂ ((jDiag m * Mᴴ) r s • v s), smul_smul]; norm_num
/-- Commutator $-\imath [\breve{\mathbf{a}}_p, \mathbf{H}_{\mathrm{int}}]$ for the plant modes. -/
theorem neg_I_smul_comm_directHint_plant [Fintype ι_p] [DecidableEq ι_p] [Fintype ι_k]
    [DecidableEq ι_k] (Kminus Kplus : Matrix ι_k ι_p ℂ) (ap : ι_p ⊕ ι_p → A) (ak : ι_k ⊕ ι_k → A)
    (hap : ∀ r, star (ap r) = ap r.swap) (hak : ∀ s, star (ak s) = ak s.swap)
    (hccr_p : ∀ r s, ap r * star (ap s) - star (ap s) * ap r = jDiag ι_p r s • (1 : A))
    (hcomm_pk : ∀ r s, ap r * ak s - ak s * ap r = 0)
    (hcomm_pk_star : ∀ r s, ap r * star (ak s) - star (ak s) * ap r = 0) (r : ι_p ⊕ ι_p) :
    -Complex.I • (ap r * directHint Kminus Kplus ap ak - directHint Kminus Kplus ap ak * ap r) =
      ∑ s : ι_k ⊕ ι_k, directB12 Kminus Kplus r s • ak s := by
  have hcomm := comm_symm_quadForm (M := directXi Kminus Kplus) (isDoubledUp_doubledUp _ _)
    ap ak hap hak hccr_p hcomm_pk hcomm_pk_star r
  have hmat : -Complex.I • (jDiag ι_p * (directXi Kminus Kplus)ᴴ) = directB12 Kminus Kplus := by
    rw [directXi_eq_I_smul_jDiag_mul, conjTranspose_smul, Complex.star_def, Complex.conj_I,
      conjTranspose_mul, jDiag_conjTranspose, Matrix.mul_smul, smul_smul,
      show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by simp, neg_one_smul, ← Matrix.mul_assoc,
      ← flatAdjoint_def, directB12]
  rw [directHint, hcomm, Finset.smul_sum, ← hmat]
  exact Finset.sum_congr rfl fun s _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, smul_smul]
/-- Commutator $-\imath [\breve{\mathbf{a}}_k, \mathbf{H}_{\mathrm{int}}]$ for the controller. -/
theorem neg_I_smul_comm_directHint_controller [Fintype ι_p] [Fintype ι_k] [DecidableEq ι_k]
    (Kminus Kplus : Matrix ι_k ι_p ℂ) (ap : ι_p ⊕ ι_p → A) (ak : ι_k ⊕ ι_k → A)
    (hap : ∀ r, star (ap r) = ap r.swap) (hak : ∀ s, star (ak s) = ak s.swap)
    (hccr_k : ∀ r s, ak r * star (ak s) - star (ak s) * ak r = jDiag ι_k r s • (1 : A))
    (hcomm_pk : ∀ r s, ap r * ak s - ak s * ap r = 0)
    (hcomm_kp_star : ∀ s r, ak s * star (ap r) - star (ap r) * ak s = 0) (s : ι_k ⊕ ι_k) :
    -Complex.I • (ak s * directHint Kminus Kplus ap ak - directHint Kminus Kplus ap ak * ak s) =
      ∑ r : ι_p ⊕ ι_p, directB21 Kminus Kplus s r • ap r := by
  let Ξ := directXi Kminus Kplus
  have hdu : IsDoubledUp Ξᴴ := ⟨(Complex.I • Kminus)ᴴ, (Complex.I • Kplus)ᵀ,
    by simp [Ξ, directXi, doubledUp_def, fromBlocks_conjTranspose]⟩
  have hkp (s' r') : ak s' * ap r' - ap r' * ak s' = 0 := by
    simpa [neg_sub] using congrArg Neg.neg (hcomm_pk r' s')
  have hH : directHint Kminus Kplus ap ak = (1 / 2 : ℂ) •
      (quadForm (fun j ↦ star (ak j)) (Ξᴴ)ᴴ ap + quadForm (fun i ↦ star (ap i)) Ξᴴ ak) := by
    simp [directHint, Ξ, add_comm]
  have hmat : -Complex.I • (jDiag ι_k * Ξ) = directB21 Kminus Kplus := by
    dsimp only [Ξ]; rw [directXi_eq_I_smul_jDiag_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc, jDiag_mul_self, Matrix.one_mul, directB21,
      show (-Complex.I) * Complex.I = (1 : ℂ) by simp, one_smul]
  rw [hH, comm_symm_quadForm hdu ak ap hak hap hccr_k hkp hcomm_kp_star s,
    conjTranspose_conjTranspose, Finset.smul_sum, ← hmat]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, smul_smul]
end DirectCommutators
/-- Single-mode cavity cooling identity on Fock number states $|k\rangle_0$. -/
theorem cavity_cooling_numberState_fin1 (k : ℕ) :
    let Ψ := modeNumberState (0 : Fin 1) k; let hΨ := modeNumberState_mem_numberOp_domain 0 k
    let hΨs := modeNumberState_mem_numberOpSqrt_domain (0 : Fin 1) k
    (1 / 2 : ℂ) • (modePosOp 0 ⟨modePosOp 0 ⟨Ψ, hΨs⟩, modePosOp_mem_domain 0 hΨ⟩ +
        modeMomOp 0 ⟨modeMomOp 0 ⟨Ψ, hΨs⟩, modeMomOp_mem_domain 0 hΨ⟩ - Ψ) =
      modeCreateOp 0 ⟨modeAnnihilOp 0 ⟨Ψ, hΨs⟩,
        annihilOp_mem_numberOpSqrt_domain (modeBasis 0) hΨ⟩ ∧
    modeCreateOp 0 ⟨modeAnnihilOp 0 ⟨Ψ, hΨs⟩,
        annihilOp_mem_numberOpSqrt_domain (modeBasis 0) hΨ⟩ = (k : ℂ) • Ψ := by
  intro Ψ hΨ hΨs; let b0 := modeBasis (0 : Fin 1)
  let D := (numberOpSqrt (H := EuclideanSpace ℂ (Fin 1))).domain
  let Lplus := createOpLinear b0; let Lminus := annihilOpLinear b0; refine ⟨?_, ?_⟩
  · let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let u : D := ⟨modeCreateOp 0 ⟨Ψ, hΨs⟩, createOp_mem_numberOpSqrt_domain b0 hΨ⟩
    let v : D := ⟨modeAnnihilOp 0 ⟨Ψ, hΨs⟩, annihilOp_mem_numberOpSqrt_domain b0 hΨ⟩
    have hc2 : c * c = (1 / 2 : ℂ) := by
      simpa [c] using congrArg ((↑) : ℝ → ℂ) (show (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2
        by rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)])
    have hpos2 : modePosOp 0 ⟨modePosOp 0 ⟨Ψ, hΨs⟩, modePosOp_mem_domain 0 hΨ⟩ =
        (1 / 2 : ℂ) • ((Lplus u + Lminus u) + (Lplus v + Lminus v)) := by
      change c • ((Lplus + Lminus) (c • (u + v))) = _; rw [map_smul, map_add, smul_smul, hc2]; rfl
    have hmom2 : modeMomOp 0 ⟨modeMomOp 0 ⟨Ψ, hΨs⟩, modeMomOp_mem_domain 0 hΨ⟩ =
        (-1 / 2 : ℂ) • ((Lplus u - Lminus u) - (Lplus v - Lminus v)) := by
      have hci : (c * Complex.I) * (c * Complex.I) = (-1 / 2 : ℂ) := by
        rw [mul_mul_mul_comm, hc2, Complex.I_mul_I]; norm_num
      change (c * Complex.I) • ((Lplus - Lminus) ((c * Complex.I) • (u - v))) = _
      rw [map_smul, map_sub, smul_smul, hci]; rfl
    have hccr := modeAnnihilOp_createOp_comm (0 : Fin 1) 0 hΨ
    simp only [↓reduceIte, one_smul] at hccr; change Lminus u - Lplus v = Ψ at hccr
    rw [hpos2, hmom2, eq_add_of_sub_eq hccr]; change _ = Lplus v; module
  · dsimp only [Ψ, hΨ, hΨs]; cases k with
    | zero =>
      have han0 : modeAnnihilOp (0 : Fin 1)
          ⟨modeNumberState 0 0, modeNumberState_mem_numberOpSqrt_domain 0 0⟩ = 0 :=
        (congrArg (modeAnnihilOp 0) (Subtype.ext (modeNumberState_zero 0))).trans
          (modeAnnihilOp_vacuum 0)
      calc modeCreateOp (0 : Fin 1) ⟨modeAnnihilOp 0 _, _⟩
        _ = Lplus 0 := congrArg Lplus (Subtype.ext han0)
        _ = ((0 : ℕ) : ℂ) • modeNumberState 0 0 := by simp [Lplus]
    | succ m =>
      have hsq : (((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) =
          ((m + 1 : ℕ) : ℂ) := by
        simpa [Nat.cast_add] using
          congrArg ((↑) : ℝ → ℂ) (Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ m + 1))
      calc modeCreateOp (0 : Fin 1) ⟨modeAnnihilOp 0 _, _⟩
        _ = ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) • modeCreateOp (0 : Fin 1)
            ⟨modeNumberState 0 m, modeNumberState_mem_numberOpSqrt_domain 0 m⟩ :=
          (congrArg Lplus (Subtype.ext (modeAnnihilOp_numberState_succ 0 m))).trans (map_smul ..)
        _ = ((m + 1 : ℕ) : ℂ) • modeNumberState 0 (m + 1) := by
          rw [modeCreateOp_numberState, smul_smul, hsq]
end DirectCoupling
/-! ### Subsection 8.1: Closed-Loop Bosonic and Quadrature Feedback Elimination -/
/-- Quantum linear plant parameters for coherent feedback interconnection. -/
structure FeedbackPlant (ι_p μ_p κ_p1 κ_p2 κ_p3 κ_pk : Type*) [Fintype ι_p] [DecidableEq ι_p]
    [Fintype μ_p] [DecidableEq μ_p] [Fintype κ_p1] [DecidableEq κ_p1] [Fintype κ_p2]
    [DecidableEq κ_p2] [Fintype κ_p3] [DecidableEq κ_p3] [Fintype κ_pk] [DecidableEq κ_pk] where
  /-- Plant drift matrix $\mathcal{A}_p$. -/ Ap : Matrix (ι_p ⊕ ι_p) (ι_p ⊕ ι_p) ℂ
  /-- Plant classical drive matrix $\mathcal{E}_p$. -/ Ep : Matrix (ι_p ⊕ ι_p) (μ_p ⊕ μ_p) ℂ
  /-- Free noise input matrix $\mathcal{B}_{p_1}$. -/ Bp1 : Matrix (ι_p ⊕ ι_p) (κ_p1 ⊕ κ_p1) ℂ
  /-- Modulated input matrix $\mathcal{B}_{p_2}$. -/ Bp2 : Matrix (ι_p ⊕ ι_p) (κ_p2 ⊕ κ_p2) ℂ
  /-- Feedback input matrix $\mathcal{B}_{p_3}$. -/ Bp3 : Matrix (ι_p ⊕ ι_p) (κ_p3 ⊕ κ_p3) ℂ
  /-- Plant output matrix $\mathcal{C}_{p_k}$. -/ Cpk : Matrix (κ_pk ⊕ κ_pk) (ι_p ⊕ ι_p) ℂ
  /-- Feedthrough matrix $\mathcal{D}_{p_{k1}}$. -/ Dpk1 : Matrix (κ_pk ⊕ κ_pk) (κ_p1 ⊕ κ_p1) ℂ
  /-- Feedthrough matrix $\mathcal{D}_{p_{k2}}$. -/ Dpk2 : Matrix (κ_pk ⊕ κ_pk) (κ_p2 ⊕ κ_p2) ℂ
  /-- Feedthrough matrix $\mathcal{D}_{p_{k3}}$. -/ Dpk3 : Matrix (κ_pk ⊕ κ_pk) (κ_p3 ⊕ κ_p3) ℂ
/-- Causal quantum linear feedback controller ($\mathcal{D}_{k_{p1}} = 0$ ensures causality). -/
structure CausalFeedbackController (ι_k μ_k κ_pk κ_k2 κ_k3 κ_p3 : Type*) [Fintype ι_k]
    [DecidableEq ι_k] [Fintype μ_k] [DecidableEq μ_k] [Fintype κ_pk] [DecidableEq κ_pk]
    [Fintype κ_k2] [DecidableEq κ_k2] [Fintype κ_k3] [DecidableEq κ_k3] [Fintype κ_p3]
    [DecidableEq κ_p3] where
  /-- Controller drift matrix $\mathcal{A}_k$. -/ Ak : Matrix (ι_k ⊕ ι_k) (ι_k ⊕ ι_k) ℂ
  /-- Controller classical drive matrix $\mathcal{E}_k$. -/ Ek : Matrix (ι_k ⊕ ι_k) (μ_k ⊕ μ_k) ℂ
  /-- Plant-output input matrix $\mathcal{B}_{k_1}$. -/ Bk1 : Matrix (ι_k ⊕ ι_k) (κ_pk ⊕ κ_pk) ℂ
  /-- Controller free noise matrix $\mathcal{B}_{k_2}$. -/ Bk2 : Matrix (ι_k ⊕ ι_k) (κ_k2 ⊕ κ_k2) ℂ
  /-- Controller modulated matrix $\mathcal{B}_{k_3}$. -/ Bk3 : Matrix (ι_k ⊕ ι_k) (κ_k3 ⊕ κ_k3) ℂ
  /-- Controller output matrix $\mathcal{C}_{k_p}$. -/ Ckp : Matrix (κ_p3 ⊕ κ_p3) (ι_k ⊕ ι_k) ℂ
  /-- Feedthrough matrix $\mathcal{D}_{k_{p2}}$. -/ Dkp2 : Matrix (κ_p3 ⊕ κ_p3) (κ_k2 ⊕ κ_k2) ℂ
  /-- Feedthrough matrix $\mathcal{D}_{k_{p3}}$. -/ Dkp3 : Matrix (κ_p3 ⊕ κ_p3) (κ_k3 ⊕ κ_k3) ℂ
/-- Action of $X \in \mathbb{C}^{r \times c}$ on a vector in a $\mathbb{C}$-module `M`. -/
def matAct {M r c : Type*} [AddCommGroup M] [Module ℂ M] [Fintype c]
    (X : Matrix r c ℂ) (v : c → M) : r → M := fun i ↦ ∑ j : c, X i j • v j
/-- Quadrature similarity transform $V_r X V_c^\dagger$ of a block matrix $X$. -/
noncomputable def quadTransform {r c : Type*} [Fintype r] [DecidableEq r] [Fintype c]
    [DecidableEq c] (X : Matrix (r ⊕ r) (c ⊕ c) ℂ) :=
  quadratureUnitary r * X * (quadratureUnitary c)ᴴ
/-- Two-block diagonal quadrature unitary $\mathrm{diag}(V_a, V_b)$. -/
noncomputable def quadBlockDiag2 (a b : Type*) [DecidableEq a] [DecidableEq b] :=
  fromBlocks (quadratureUnitary a) 0 0 (quadratureUnitary b)
/-- Four-block diagonal quadrature unitary $\mathrm{diag}(V_a, V_b, V_c, V_d)$. -/
noncomputable def quadBlockDiag4 (a b c d : Type*) [DecidableEq a] [DecidableEq b] [DecidableEq c]
    [DecidableEq d] := fromBlocks (quadBlockDiag2 a b) 0 0 (quadBlockDiag2 c d)
section ClosedLoopBosonic
local notation "𝒬" => quadTransform
section Helpers
variable {M r s c r₁ r₂ c₁ c₂ a b d e : Type*} [AddCommGroup M] [Module ℂ M] [Fintype s] [Fintype c]
  [Fintype c₁] [Fintype c₂] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
private lemma matAct_add_left (X Y : Matrix r c ℂ) (v : c → M) :
    matAct (X + Y) v = matAct X v + matAct Y v := by
  ext; simp [matAct, add_smul, Finset.sum_add_distrib]
private lemma matAct_add_right (X : Matrix r c ℂ) (u v : c → M) :
    matAct X (u + v) = matAct X u + matAct X v := by
  ext; simp [matAct, smul_add, Finset.sum_add_distrib]
private lemma matAct_zero (v : c → M) : matAct (0 : Matrix r c ℂ) v = 0 := by ext; simp [matAct]
private lemma matAct_mul (X : Matrix r s ℂ) (Y : Matrix s c ℂ) (v : c → M) :
    matAct (X * Y) v = matAct X (matAct Y v) := by
  ext; simp only [matAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm
private lemma matAct_fromBlocks (A : Matrix r₁ c₁ ℂ) (B : Matrix r₁ c₂ ℂ) (C : Matrix r₂ c₁ ℂ)
    (D : Matrix r₂ c₂ ℂ) (u : c₁ → M) (v : c₂ → M) : matAct (fromBlocks A B C D) (Sum.elim u v) =
      Sum.elim (matAct A u + matAct B v) (matAct C u + matAct D v) := by
  ext (_ | _) <;> simp [matAct, Fintype.sum_sum_type]
private lemma matAct_fromCols (A : Matrix r c₁ ℂ) (B : Matrix r c₂ ℂ) (u : c₁ → M) (v : c₂ → M) :
    matAct (fromCols A B) (Sum.elim u v) = matAct A u + matAct B v := by
  ext; simp [matAct, Fintype.sum_sum_type]
private lemma quadTransform_mul (X : Matrix (a ⊕ a) (b ⊕ b) ℂ) (Y : Matrix (b ⊕ b) (d ⊕ d) ℂ) :
    𝒬 X * 𝒬 Y = 𝒬 (X * Y) := by simp [quadTransform, Matrix.mul_assoc]
private lemma quadTransform_add (X Y : Matrix (a ⊕ a) (b ⊕ b) ℂ) : 𝒬 X + 𝒬 Y = 𝒬 (X + Y) := by
  simp [quadTransform, Matrix.mul_add, Matrix.add_mul]
private lemma quadBlockDiag2_intertwine (A : Matrix (a ⊕ a) (d ⊕ d) ℂ)
    (B : Matrix (a ⊕ a) (e ⊕ e) ℂ) (C : Matrix (b ⊕ b) (d ⊕ d) ℂ) (D : Matrix (b ⊕ b) (e ⊕ e) ℂ) :
    quadBlockDiag2 a b * fromBlocks A B C D * (quadBlockDiag2 d e)ᴴ =
      fromBlocks (𝒬 A) (𝒬 B) (𝒬 C) (𝒬 D) := by
  simp [quadBlockDiag2, fromBlocks_conjTranspose, fromBlocks_multiply, quadTransform]
private lemma mul_fromCols_mul_diag (L : Matrix r s ℂ) (A : Matrix s c₁ ℂ) (B : Matrix s c₂ ℂ)
    (U : Matrix c₁ r₁ ℂ) (V : Matrix c₂ r₂ ℂ) :
    L * fromCols A B * fromBlocks U 0 0 V = fromCols (L * A * U) (L * B * V) := by
  ext i (_ | _) <;>
    simp [fromCols, fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_mul, mul_assoc]
end Helpers
variable {ι_p μ_p κ_p1 κ_p2 κ_p3 κ_pk ι_k μ_k κ_k2 κ_k3 κ_z : Type*}
  [Fintype ι_p] [DecidableEq ι_p] [Fintype μ_p] [DecidableEq μ_p] [Fintype κ_p1] [DecidableEq κ_p1]
  [Fintype κ_p2] [DecidableEq κ_p2] [Fintype κ_p3] [DecidableEq κ_p3] [Fintype κ_pk]
  [DecidableEq κ_pk] [Fintype ι_k] [DecidableEq ι_k] [Fintype μ_k] [DecidableEq μ_k]
  [Fintype κ_k2] [DecidableEq κ_k2] [Fintype κ_k3] [DecidableEq κ_k3]
/-- Closed-loop bosonic performance state matrix $[\mathcal{C}_p, \mathcal{C}_k]$. -/
def closedLoopSysC (Cp : Matrix (κ_z ⊕ κ_z) (ι_p ⊕ ι_p) ℂ)
    (Ck : Matrix (κ_z ⊕ κ_z) (ι_k ⊕ ι_k) ℂ) := fromCols Cp Ck
/-- Closed-loop quadrature performance state matrix $\mathbb{C}_{\mathrm{cl}}$. -/
noncomputable def closedLoopQuadC [Fintype κ_z] [DecidableEq κ_z]
    (Cp : Matrix (κ_z ⊕ κ_z) (ι_p ⊕ ι_p) ℂ) (Ck : Matrix (κ_z ⊕ κ_z) (ι_k ⊕ ι_k) ℂ) :=
  fromCols (𝒬 Cp) (𝒬 Ck)
/-- Closed-loop quadrature performance feedthrough matrix $\mathbb{D}_{\mathrm{cl}}$. -/
noncomputable def closedLoopQuadD [Fintype κ_z] [DecidableEq κ_z]
    (Dz : Matrix (κ_z ⊕ κ_z) ((κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3)) ℂ) :=
  quadratureUnitary κ_z * Dz * (quadBlockDiag2 κ_p2 κ_k3)ᴴ
/-- Causal controller-to-plant feedback output $d\breve{\mathbf{B}}_{\mathrm{out},k_p}$. -/
def controllerFeedbackOut {M : Type*} [AddCommGroup M] [Module ℂ M]
    (K : CausalFeedbackController ι_k μ_k κ_pk κ_k2 κ_k3 κ_p3) (ak_dt : ι_k ⊕ ι_k → M)
    (dBk2 : κ_k2 ⊕ κ_k2 → M) (dBk3 wk_dt : κ_k3 ⊕ κ_k3 → M) : κ_p3 ⊕ κ_p3 → M :=
  matAct K.Ckp ak_dt + matAct K.Dkp2 dBk2 + matAct K.Dkp3 (dBk3 + wk_dt)
/-- Plant-to-controller feedback output $d\breve{\mathbf{B}}_{\mathrm{out},p_k}$. -/
def plantFeedbackOut {M : Type*} [AddCommGroup M] [Module ℂ M]
    (P : FeedbackPlant ι_p μ_p κ_p1 κ_p2 κ_p3 κ_pk) (ap_dt : ι_p ⊕ ι_p → M)
    (dBp1 : κ_p1 ⊕ κ_p1 → M) (dBp2 wp_dt : κ_p2 ⊕ κ_p2 → M) (dBp3 : κ_p3 ⊕ κ_p3 → M) :=
  matAct P.Cpk ap_dt + matAct P.Dpk1 dBp1 + matAct P.Dpk2 (dBp2 + wp_dt) + matAct P.Dpk3 dBp3
variable (P : FeedbackPlant ι_p μ_p κ_p1 κ_p2 κ_p3 κ_pk)
  (K : CausalFeedbackController ι_k μ_k κ_pk κ_k2 κ_k3 κ_p3)
/-- Closed-loop bosonic drift matrix $\mathcal{A}_{\mathrm{cl}}$. -/
def closedLoopSysA (B12 : Matrix (ι_p ⊕ ι_p) (ι_k ⊕ ι_k) ℂ)
    (B21 : Matrix (ι_k ⊕ ι_k) (ι_p ⊕ ι_p) ℂ) :=
  fromBlocks P.Ap (P.Bp3 * K.Ckp + B12) (K.Bk1 * P.Cpk + B21) (K.Ak + K.Bk1 * P.Dpk3 * K.Ckp)
/-- Closed-loop bosonic disturbance/signal matrix $\mathcal{B}_{\mathrm{cl},w}$. -/
def closedLoopSysBw :=
  fromBlocks P.Bp2 (P.Bp3 * K.Dkp3) (K.Bk1 * P.Dpk2) (K.Bk3 + K.Bk1 * P.Dpk3 * K.Dkp3)
/-- Closed-loop bosonic classical drive matrix $\mathcal{E}_{\mathrm{cl}}$. -/
def closedLoopSysE : Matrix ((ι_p ⊕ ι_p) ⊕ (ι_k ⊕ ι_k)) ((μ_p ⊕ μ_p) ⊕ (μ_k ⊕ μ_k)) ℂ :=
  fromBlocks P.Ep 0 0 K.Ek
/-- Closed-loop bosonic quantum noise diffusion matrix $\mathcal{G}_{\mathrm{cl}}$. -/
def closedLoopSysG := fromBlocks (fromCols P.Bp1 P.Bp2) (fromCols (P.Bp3 * K.Dkp2) (P.Bp3 * K.Dkp3))
  (fromCols (K.Bk1 * P.Dpk1) (K.Bk1 * P.Dpk2))
  (fromCols (K.Bk2 + K.Bk1 * P.Dpk3 * K.Dkp2) (K.Bk3 + K.Bk1 * P.Dpk3 * K.Dkp3))
/-- Causal in-loop feedback elimination for the plant-controller network. -/
theorem closedLoop_inLoop_elimination {M : Type*} [AddCommGroup M] [Module ℂ M]
    (B12 : Matrix (ι_p ⊕ ι_p) (ι_k ⊕ ι_k) ℂ) (B21 : Matrix (ι_k ⊕ ι_k) (ι_p ⊕ ι_p) ℂ)
    (ap_dt : ι_p ⊕ ι_p → M) (ak_dt : ι_k ⊕ ι_k → M) (vp_dt : μ_p ⊕ μ_p → M) (vk_dt : μ_k ⊕ μ_k → M)
    (wp_dt dBp2 : κ_p2 ⊕ κ_p2 → M) (wk_dt dBk3 : κ_k3 ⊕ κ_k3 → M) (dBp1 : κ_p1 ⊕ κ_p1 → M)
    (dBk2 : κ_k2 ⊕ κ_k2 → M) :
    let dBp3 := controllerFeedbackOut K ak_dt dBk2 dBk3 wk_dt
    let dBk1 := plantFeedbackOut P ap_dt dBp1 dBp2 wp_dt dBp3
    let dap := matAct P.Ap ap_dt + matAct B12 ak_dt + matAct P.Ep vp_dt +
      matAct P.Bp1 dBp1 + matAct P.Bp2 (dBp2 + wp_dt) + matAct P.Bp3 dBp3
    let dak := matAct K.Ak ak_dt + matAct B21 ap_dt + matAct K.Ek vk_dt +
      matAct K.Bk1 dBk1 + matAct K.Bk2 dBk2 + matAct K.Bk3 (dBk3 + wk_dt)
    Sum.elim dap dak = matAct (closedLoopSysA P K B12 B21) (Sum.elim ap_dt ak_dt) +
      matAct (closedLoopSysBw P K) (Sum.elim wp_dt wk_dt) +
      matAct (closedLoopSysE P K) (Sum.elim vp_dt vk_dt) +
      matAct (closedLoopSysG P K) (Sum.elim (Sum.elim dBp1 dBp2) (Sum.elim dBk2 dBk3)) := by
  simp only [closedLoopSysA, closedLoopSysBw, closedLoopSysE, closedLoopSysG, controllerFeedbackOut,
    plantFeedbackOut, matAct_fromBlocks, matAct_fromCols, matAct_add_left, matAct_add_right,
    matAct_zero, ← matAct_mul, Matrix.mul_assoc]
  ext (_ | _) <;> simp only [Pi.add_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr] <;> abel
/-- Closed-loop quadrature drift matrix $\mathbb{A}_{\mathrm{cl}}$. -/
noncomputable def closedLoopQuadA (B12 : Matrix (ι_p ⊕ ι_p) (ι_k ⊕ ι_k) ℂ)
    (B21 : Matrix (ι_k ⊕ ι_k) (ι_p ⊕ ι_p) ℂ) :=
  fromBlocks (𝒬 P.Ap) (𝒬 P.Bp3 * 𝒬 K.Ckp + 𝒬 B12) (𝒬 K.Bk1 * 𝒬 P.Cpk + 𝒬 B21)
    (𝒬 K.Ak + 𝒬 K.Bk1 * 𝒬 P.Dpk3 * 𝒬 K.Ckp)
/-- Closed-loop quadrature disturbance matrix $\mathbb{B}_{\mathrm{cl}}$. -/
noncomputable def closedLoopQuadB := fromBlocks (𝒬 P.Bp2) (𝒬 P.Bp3 * 𝒬 K.Dkp3)
  (𝒬 K.Bk1 * 𝒬 P.Dpk2) (𝒬 K.Bk3 + 𝒬 K.Bk1 * 𝒬 P.Dpk3 * 𝒬 K.Dkp3)
/-- Closed-loop quadrature classical drive matrix $\mathbb{E}_{\mathrm{cl}}$. -/
noncomputable def closedLoopQuadE := fromBlocks (𝒬 P.Ep) 0 0 (𝒬 K.Ek)
/-- Closed-loop quadrature quantum noise diffusion matrix $\mathbb{G}_{\mathrm{cl}}$. -/
noncomputable def closedLoopQuadG := fromBlocks (fromCols (𝒬 P.Bp1) (𝒬 P.Bp2))
  (fromCols (𝒬 P.Bp3 * 𝒬 K.Dkp2) (𝒬 P.Bp3 * 𝒬 K.Dkp3))
  (fromCols (𝒬 K.Bk1 * 𝒬 P.Dpk1) (𝒬 K.Bk1 * 𝒬 P.Dpk2))
  (fromCols (𝒬 K.Bk2 + 𝒬 K.Bk1 * 𝒬 P.Dpk3 * 𝒬 K.Dkp2) (𝒬 K.Bk3 + 𝒬 K.Bk1 * 𝒬 P.Dpk3 * 𝒬 K.Dkp3))
theorem closedLoopQuadA_eq_intertwine (B12 : Matrix (ι_p ⊕ ι_p) (ι_k ⊕ ι_k) ℂ)
    (B21 : Matrix (ι_k ⊕ ι_k) (ι_p ⊕ ι_p) ℂ) : closedLoopQuadA P K B12 B21 =
      quadBlockDiag2 ι_p ι_k * closedLoopSysA P K B12 B21 * (quadBlockDiag2 ι_p ι_k)ᴴ := by
  simp only [closedLoopQuadA, closedLoopSysA, quadBlockDiag2_intertwine, quadTransform_mul,
    quadTransform_add]
theorem closedLoopQuadG_eq_intertwine : closedLoopQuadG P K =
    quadBlockDiag2 ι_p ι_k * closedLoopSysG P K * (quadBlockDiag4 κ_p1 κ_p2 κ_k2 κ_k3)ᴴ := by
  simp only [closedLoopQuadG, closedLoopSysG, quadBlockDiag4, quadBlockDiag2,
    fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, quadTransform_mul, quadTransform_add,
    mul_fromCols_mul_diag]; rfl
theorem closedLoopQuadBEC_eq_intertwine [Fintype κ_z] [DecidableEq κ_z]
    (Cp : Matrix (κ_z ⊕ κ_z) (ι_p ⊕ ι_p) ℂ) (Ck : Matrix (κ_z ⊕ κ_z) (ι_k ⊕ ι_k) ℂ) :
    closedLoopQuadB P K = quadBlockDiag2 ι_p ι_k * closedLoopSysBw P K *
      (quadBlockDiag2 κ_p2 κ_k3)ᴴ ∧
    closedLoopQuadE P K = quadBlockDiag2 ι_p ι_k * closedLoopSysE P K * (quadBlockDiag2 μ_p μ_k)ᴴ ∧
    closedLoopQuadC Cp Ck = quadratureUnitary κ_z * closedLoopSysC Cp Ck *
      (quadBlockDiag2 ι_p ι_k)ᴴ :=
  ⟨by simp only [closedLoopQuadB, closedLoopSysBw, quadBlockDiag2_intertwine, quadTransform_mul,
        quadTransform_add],
   by simp [closedLoopQuadE, closedLoopSysE, quadBlockDiag2_intertwine, quadTransform],
   by simp only [closedLoopQuadC, closedLoopSysC, quadBlockDiag2, fromBlocks_conjTranspose,
        conjTranspose_zero, mul_fromCols_mul_diag]; rfl⟩
end ClosedLoopBosonic
/-! ### Subsection 8.2: Gough–James SLH Concatenation and Series Products -/
/-- Operator-valued Gough–James $(\mathbf{S}, \mathbf{L}, \mathbf{H})$ system triple. -/
@[ext] structure OperatorSLH (A : Type*) (κ : Type*) where
  /-- Field scattering matrix $\mathbf{S}$. -/ S : Matrix κ κ ℂ
  /-- Channel coupling operator vector $\mathbf{L}$. -/ L : κ → A
  /-- System Hamiltonian operator $\mathbf{H}$. -/ H : A
/-- Gough–James concatenation product $G_1 \boxplus G_2$. -/
def concatSLH {A κ₁ κ₂ : Type*} [Add A]
    (G₁ : OperatorSLH A κ₁) (G₂ : OperatorSLH A κ₂) : OperatorSLH A (κ₁ ⊕ κ₂) :=
  ⟨fromBlocks G₁.S 0 0 G₂.S, Sum.elim G₁.L G₂.L, G₁.H + G₂.H⟩
theorem concatSLH_unitary {A κ₁ κ₂ : Type*} [Add A] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    [DecidableEq κ₂] (G₁ : OperatorSLH A κ₁) (G₂ : OperatorSLH A κ₂)
    (h₁ : G₁.S * G₁.Sᴴ = 1 ∧ G₁.Sᴴ * G₁.S = 1) (h₂ : G₂.S * G₂.Sᴴ = 1 ∧ G₂.Sᴴ * G₂.S = 1) :
    (concatSLH G₁ G₂).S * (concatSLH G₁ G₂).Sᴴ = 1 ∧
      (concatSLH G₁ G₂).Sᴴ * (concatSLH G₁ G₂).S = 1 := by
  simp [concatSLH, fromBlocks_conjTranspose, fromBlocks_multiply, h₁, h₂, ← fromBlocks_one]
theorem star_concatSLH_H {A κ₁ κ₂ : Type*} [AddMonoid A] [StarAddMonoid A]
    (G₁ : OperatorSLH A κ₁) (G₂ : OperatorSLH A κ₂)
    (h₁ : star G₁.H = G₁.H) (h₂ : star G₂.H = G₂.H) :
    star (concatSLH G₁ G₂).H = (concatSLH G₁ G₂).H := by simp [concatSLH, h₁, h₂]
section SeriesSLH
variable {A κ : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Fintype κ]
/-- Cascade interaction Hamiltonian of $G_2 \triangleleft G_1$. -/
noncomputable def seriesInteractionH (G₂ G₁ : OperatorSLH A κ) : A :=
  ((1 : ℂ) / (2 * Complex.I)) • ∑ i : κ, ∑ j : κ,
    (G₂.S i j • (star (G₂.L i) * G₁.L j) - star (G₂.S i j) • (star (G₁.L j) * G₂.L i))
/-- Gough–James series product $G_2 \triangleleft G_1$. -/
noncomputable def seriesSLH (G₂ G₁ : OperatorSLH A κ) : OperatorSLH A κ :=
  ⟨G₂.S * G₁.S, fun i ↦ G₂.L i + ∑ j : κ, G₂.S i j • G₁.L j, G₁.H + G₂.H + seriesInteractionH G₂ G₁⟩
private def slhPairTerm (S : Matrix κ κ ℂ) (X Y : κ → A) : A := ∑ i, ∑ j, S i j • (star (X i) * Y j)
private lemma seriesInteractionH_eq_pair [StarModule ℂ A] (G₂ G₁ : OperatorSLH A κ) :
    seriesInteractionH G₂ G₁ = ((1 : ℂ) / (2 * Complex.I)) •
      (slhPairTerm G₂.S G₂.L G₁.L - star (slhPairTerm G₂.S G₂.L G₁.L)) := by
  rw [seriesInteractionH, slhPairTerm, star_sum]
  simp_rw [star_sum, star_smul, star_mul, star_star, ← Finset.sum_sub_distrib]
theorem seriesSLH_unitary [DecidableEq κ] (G₂ G₁ : OperatorSLH A κ)
    (h₂ : G₂.S * G₂.Sᴴ = 1 ∧ G₂.Sᴴ * G₂.S = 1) (h₁ : G₁.S * G₁.Sᴴ = 1 ∧ G₁.Sᴴ * G₁.S = 1) :
  (seriesSLH G₂ G₁).S * (seriesSLH G₂ G₁).Sᴴ = 1 ∧ (seriesSLH G₂ G₁).Sᴴ * (seriesSLH G₂ G₁).S = 1 :=
  ⟨by rw [seriesSLH, conjTranspose_mul, mul_assoc, ← mul_assoc G₁.S, h₁.1, one_mul, h₂.1],
   by rw [seriesSLH, conjTranspose_mul, mul_assoc, ← mul_assoc G₂.Sᴴ, h₂.2, one_mul, h₁.2]⟩
theorem star_seriesSLH_H [StarModule ℂ A] (G₂ G₁ : OperatorSLH A κ)
    (h₂ : star G₂.H = G₂.H) (h₁ : star G₁.H = G₁.H) :
    star (seriesSLH G₂ G₁).H = (seriesSLH G₂ G₁).H := by
  have hint : star (seriesInteractionH G₂ G₁) = seriesInteractionH G₂ G₁ := by
    rw [seriesInteractionH_eq_pair, star_smul, star_sub, star_star,
      show star ((1 : ℂ) / (2 * Complex.I)) = -((1 : ℂ) / (2 * Complex.I)) by simp [Complex.conj_I],
      neg_smul, ← smul_neg, neg_sub]
  simp [seriesSLH, h₁, h₂, hint]
/-- Associativity of the Gough–James series product when $S_3^\dagger S_3 = I_\kappa$. -/
theorem seriesSLH_assoc [StarModule ℂ A] [DecidableEq κ] (G₃ G₂ G₁ : OperatorSLH A κ)
    (hS₃ : G₃.Sᴴ * G₃.S = 1) : seriesSLH G₃ (seriesSLH G₂ G₁) = seriesSLH (seriesSLH G₃ G₂) G₁ := by
  have hP₁ : slhPairTerm G₃.S G₃.L (seriesSLH G₂ G₁).L =
      slhPairTerm G₃.S G₃.L G₂.L + slhPairTerm (G₃.S * G₂.S) G₃.L G₁.L := by
    simp only [slhPairTerm, seriesSLH, mul_add, smul_add, Finset.sum_add_distrib, Finset.mul_sum,
      Algebra.mul_smul_comm, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hP₂ : slhPairTerm (G₃.S * G₂.S) (seriesSLH G₃ G₂).L G₁.L =
      slhPairTerm (G₃.S * G₂.S) G₃.L G₁.L + slhPairTerm G₂.S G₂.L G₁.L := by
    simp only [slhPairTerm, seriesSLH, star_add, add_mul, smul_add, Finset.sum_add_distrib]; congr 1
    calc ∑ i : κ, ∑ k : κ, (G₃.S * G₂.S) i k • (star (∑ m : κ, G₃.S i m • G₂.L m) * G₁.L k)
      _ = ∑ k, ∑ m, ((G₃.Sᴴ * (G₃.S * G₂.S)) m k) • (star (G₂.L m) * G₁.L k) := by
        simp only [star_sum, star_smul, Finset.sum_mul, Algebra.smul_mul_assoc, Finset.smul_sum,
          smul_smul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show (G₃.Sᴴ * (G₃.S * G₂.S)) m k = ∑ i, star (G₃.S i m) * (G₃.S * G₂.S) i k by
          simp [Matrix.mul_apply], Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
      _ = slhPairTerm G₂.S G₂.L G₁.L := by
        rw [← Matrix.mul_assoc, hS₃, Matrix.one_mul, Finset.sum_comm]; rfl
  refine OperatorSLH.ext (by simp [seriesSLH, Matrix.mul_assoc]) (funext fun i ↦ ?_) ?_
  · simp only [seriesSLH, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
      Matrix.mul_apply, Finset.sum_smul]; rw [add_assoc]; congr 2; exact Finset.sum_comm
  · have hS : (seriesSLH G₃ G₂).S = G₃.S * G₂.S := rfl
    change (G₁.H + G₂.H + seriesInteractionH G₂ G₁) + G₃.H +
        seriesInteractionH G₃ (seriesSLH G₂ G₁) =
      G₁.H + (G₂.H + G₃.H + seriesInteractionH G₃ G₂) + seriesInteractionH (seriesSLH G₃ G₂) G₁
    rw [seriesInteractionH_eq_pair G₂ G₁, seriesInteractionH_eq_pair G₃ G₂,
      seriesInteractionH_eq_pair G₃ (seriesSLH G₂ G₁),
      seriesInteractionH_eq_pair (seriesSLH G₃ G₂) G₁, hS, hP₁, hP₂, star_add, star_add]; module
end SeriesSLH
/-! ### Subsection 8.2: Hybrid Atom-Optomechanical System and Two-Step Feedback Loop -/
section AtomOptomechanics
section AtomHelpers
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
private noncomputable def skewComm (X Y : A) : A :=
  ((1 : ℂ) / (2 * Complex.I)) • (star X * Y - star Y * X)
private lemma skewComm_add_right (X Y₁ Y₂ : A) :
    skewComm X (Y₁ + Y₂) = skewComm X Y₁ + skewComm X Y₂ := by
  simp only [skewComm, star_add, mul_add, add_mul, ← smul_add]; congr 1; abel
private lemma skewComm_smul_comm [StarModule ℂ A] (c d : ℂ) {x y : A} (hx : star x = x)
    (hy : star y = y) (hxy : x * y = y * x) :
    skewComm (c • x) (d • y) = (((star c * d).im : ℝ) : ℂ) • (x * y) := by
  have him (z : ℂ) : ((1 : ℂ) / (2 * Complex.I)) * (z - star z) = (z.im : ℂ) := by
    rw [show z - star z = (2 : ℂ) * Complex.I * (z.im : ℂ) from
      Complex.ext (by simp) (by simp [← two_mul])]
    field_simp [Complex.I_ne_zero]
  rw [skewComm, star_smul, star_smul, hx, hy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, ← hxy, ← sub_smul,
    smul_smul, show star d * c = star (star c * d) by simp [mul_comm], him]
end AtomHelpers
private lemma add_div_sqrt_two (x : ℝ) : x / Real.sqrt 2 + x / Real.sqrt 2 = Real.sqrt 2 * x := by
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply mul_left_cancel₀ h2; rw [mul_add, mul_div_cancel₀ _ h2, ← two_mul, ← mul_assoc,
    Real.mul_self_sqrt (by norm_num)]
private lemma sqrt2_mul_sqrt2_mul {x y : ℝ} (hx : 0 ≤ x) :
    Real.sqrt 2 * Real.sqrt x * (Real.sqrt 2 * Real.sqrt y) = 2 * Real.sqrt (x * y) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num), ← Real.sqrt_mul hx]
private lemma sqrt_two_mul_self_mul {x y : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (2 * x) * Real.sqrt (2 * y) = 2 * Real.sqrt (x * y) := by
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), sqrt2_mul_sqrt2_mul hx]
private lemma sqrt_two_mul_mul_div_sqrt_two (x y : ℝ) :
    Real.sqrt (2 * x) * (y / Real.sqrt 2) = Real.sqrt x * y := by
  rw [Real.sqrt_mul (by norm_num), mul_comm (Real.sqrt 2), mul_assoc,
    mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
private lemma exp_I_ofReal (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
private lemma scale_laser_annihil {A : Type*} [Ring A] [Algebra ℂ A] (κ_ext : ℝ) (q_l p_l : A) :
    (Real.sqrt κ_ext : ℂ) • (((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_l + Complex.I • p_l)) =
      ((Real.sqrt κ_ext / Real.sqrt 2 : ℝ) : ℂ) • q_l +
        (((Real.sqrt κ_ext / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • p_l := by
  rw [smul_smul, smul_add, smul_smul]; congr 1 <;> (congr 1; push_cast; ring)
/-- Atomic spin ensemble operator SLH triple $P = (I_3, \mathbf{L}_p, \mathbf{H}_p)$. -/
noncomputable def spinEnsembleSLH {A : Type*} [Ring A] [Algebra ℂ A] (γ_s Γ_s Ω_s : ℝ)
    (q_s p_s : A) : OperatorSLH A (Fin 3) :=
  ⟨1, ![(Real.sqrt γ_s : ℂ) • q_s, (Real.sqrt (2 * Γ_s) : ℂ) • q_s,
      (Real.sqrt (2 * Γ_s) : ℂ) • q_s], ((Ω_s / 2 : ℝ) : ℂ) • (q_s * q_s + p_s * p_s)⟩
/-- Single-channel coherent laser beam operator SLH triple. -/
noncomputable def laserSLH {A : Type*} [Ring A] [Algebra ℂ A] (κ_ext : ℝ) (α : ℂ) (a_l : A) :
    OperatorSLH A (Fin 1) := ⟨1, ![(Real.sqrt κ_ext : ℂ) • a_l + α • (1 : A)], 0⟩
/-- Three-channel padded laser SLH triple injecting the coherent laser on channel $1$. -/
noncomputable def paddedLaserSLH {A : Type*} [Ring A] [Algebra ℂ A] (κ_ext : ℝ) (α : ℂ) (a_l : A) :
    OperatorSLH A (Fin 3) := ⟨1, ![0, (Real.sqrt κ_ext : ℂ) • a_l + α • (1 : A), 0], 0⟩
theorem spinLaserCascade_SL {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (γ_s Γ_s Ω_s κ_ext : ℝ) (α : ℂ) (q_s p_s a_l : A) :
    (seriesSLH (spinEnsembleSLH γ_s Γ_s Ω_s q_s p_s) (paddedLaserSLH κ_ext α a_l)).S = 1 ∧
    (seriesSLH (spinEnsembleSLH γ_s Γ_s Ω_s q_s p_s) (paddedLaserSLH κ_ext α a_l)).L =
      ![(Real.sqrt γ_s : ℂ) • q_s, (Real.sqrt (2 * Γ_s) : ℂ) • q_s +
        ((Real.sqrt κ_ext : ℂ) • a_l + α • (1 : A)), (Real.sqrt (2 * Γ_s) : ℂ) • q_s] :=
  ⟨by simp [seriesSLH, spinEnsembleSLH, paddedLaserSLH], by
    ext i; fin_cases i <;> simp [seriesSLH, spinEnsembleSLH, paddedLaserSLH, Matrix.one_apply]⟩
private lemma matrix_of_coe {m n α : Type*} (M : Matrix m n α) (i : m) (j : n) :
    Matrix.of (M : m → n → α) i j = M i j := rfl
/-- Two-mode (`s, l`), three-channel `BosonicSLH` model of $P \triangleleft \mathrm{laser}$. -/
noncomputable def cascadeBosonicSLH (γ_s Γ_s Ω_s κ_ext : ℝ) :
    BosonicSLH (Fin 2) (Fin 3) (Fin 0) where
  Ωminus := Matrix.of !![(Ω_s : ℂ), -(Complex.I / 2) * (Real.sqrt (κ_ext * Γ_s) : ℂ);
    (Complex.I / 2) * (Real.sqrt (κ_ext * Γ_s) : ℂ), 0]
  Ωplus := Matrix.of !![0, (Complex.I / 2) * (Real.sqrt (κ_ext * Γ_s) : ℂ);
    (Complex.I / 2) * (Real.sqrt (κ_ext * Γ_s) : ℂ), 0]
  Cminus := Matrix.of !![((Real.sqrt γ_s / Real.sqrt 2 : ℝ) : ℂ), 0;
    ((Real.sqrt (2 * Γ_s) / Real.sqrt 2 : ℝ) : ℂ), (Real.sqrt κ_ext : ℂ);
    ((Real.sqrt (2 * Γ_s) / Real.sqrt 2 : ℝ) : ℂ), 0]
  Cplus := Matrix.of !![((Real.sqrt γ_s / Real.sqrt 2 : ℝ) : ℂ), 0;
    ((Real.sqrt (2 * Γ_s) / Real.sqrt 2 : ℝ) : ℂ), 0;
    ((Real.sqrt (2 * Γ_s) / Real.sqrt 2 : ℝ) : ℂ), 0]
  S := 1; K := 0; hS_mul := (by simp); hS_conj_mul := (by simp)
  hΩminus := by
    ext i j; simp only [conjTranspose_apply, matrix_of_coe]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  hΩplus := by
    ext i j; simp only [transpose_apply, matrix_of_coe]
    fin_cases i <;> fin_cases j <;> simp
theorem cascadeBosonicSLH_quadLambda_quadH (γ_s Γ_s Ω_s κ_ext : ℝ) :
    quadLambda (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext) = fromCols
        (Matrix.of !![(Real.sqrt γ_s : ℂ), 0;
          (Real.sqrt (2 * Γ_s) : ℂ), ((Real.sqrt (2 * κ_ext) / 2 : ℝ) : ℂ);
          (Real.sqrt (2 * Γ_s) : ℂ), 0])
        (Matrix.of !![0, 0; 0, ((Real.sqrt (2 * κ_ext) / 2 : ℝ) : ℂ) * Complex.I; 0, 0]) ∧
    quadH (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext) = fromBlocks (Matrix.of !![(Ω_s : ℂ), 0; 0, 0])
      (Matrix.of !![0, (Real.sqrt (κ_ext * Γ_s) : ℂ); 0, 0])
      (Matrix.of !![0, 0; (Real.sqrt (κ_ext * Γ_s) : ℂ), 0])
      (Matrix.of !![(Ω_s : ℂ), 0; 0, 0]) := by
  refine ⟨?_, ?_⟩
  · have hdiv (x : ℝ) := congrArg ((↑) : ℝ → ℂ) (show (x / Real.sqrt 2) / Real.sqrt 2 +
        (x / Real.sqrt 2) / Real.sqrt 2 = x by rw [div_div, Real.mul_self_sqrt (by norm_num)]; ring)
    have hκ2 := congrArg ((↑) : ℝ → ℂ) (show Real.sqrt κ_ext / Real.sqrt 2 =
        Real.sqrt 2 * Real.sqrt κ_ext / 2 by rw [← add_div_sqrt_two (Real.sqrt κ_ext)]; ring)
    rw [quadLambda_def, quadratureUnitary_conjTranspose]; ext i (j | j) <;> fin_cases i <;>
      fin_cases j <;> simp [cascadeBosonicSLH, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply, matrix_of_coe]
    · simpa [div_eq_mul_inv] using hdiv (Real.sqrt γ_s)
    · simpa [div_eq_mul_inv] using congrArg ((↑) : ℝ → ℂ) (add_div_sqrt_two (Real.sqrt Γ_s))
    · simpa [div_eq_mul_inv] using hκ2
    · simpa [div_eq_mul_inv] using congrArg ((↑) : ℝ → ℂ) (add_div_sqrt_two (Real.sqrt Γ_s))
    · simpa [div_eq_mul_inv, ← mul_assoc] using congrArg (· * Complex.I) hκ2
  · change quadratureUnitary (Fin 2) * omegaMat (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext) *
      (quadratureUnitary (Fin 2))ᴴ = _; rw [omegaMat_def, quadratureUnitary_doubledUp_conjTranspose]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [cascadeBosonicSLH, matrix_of_coe] <;> ring
theorem quadC_cascadeBosonicSLH (γ_s Γ_s Ω_s κ_ext : ℝ) :
    quadC (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext) = fromBlocks
        (Matrix.of !![(Real.sqrt (2 * γ_s) : ℂ), 0;
          (2 * Real.sqrt Γ_s : ℂ), (Real.sqrt κ_ext : ℂ); (2 * Real.sqrt Γ_s : ℂ), 0]) 0 0
        (Matrix.of !![0, 0; 0, (Real.sqrt κ_ext : ℂ); 0, 0]) := by
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num); rw [quadC_eq_fromBlocks]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [cascadeBosonicSLH, matrix_of_coe, mul_div_cancel_left₀ _ h2]
  · simpa using congrArg ((↑) : ℝ → ℂ) (add_div_sqrt_two (Real.sqrt γ_s))
  · ring
  · ring
theorem cascadeBosonicSLH_quadDB (γ_s Γ_s Ω_s κ_ext : ℝ) :
    quadD (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext) = 1 ∧ quadB (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext) =
      -fromBlocks (Matrix.of !![0, 0, 0; 0, (Real.sqrt κ_ext : ℂ), 0]) 0 0
        (Matrix.of !![(Real.sqrt (2 * γ_s) : ℂ), (2 * Real.sqrt Γ_s : ℂ), (2 * Real.sqrt Γ_s : ℂ);
           0, (Real.sqrt κ_ext : ℂ), 0]) := by
  have hD : quadD (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext) = 1 := by
    rw [quadD_eq_fromBlocks, ← fromBlocks_one]
    congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [cascadeBosonicSLH])
  refine ⟨hD, ?_⟩; rw [quadB_eq, quadC_cascadeBosonicSLH, hD, Matrix.mul_one, sharpAdjoint_def,
    jSymp_def, jSymp_def]; simp only [fromBlocks_conjTranspose, fromBlocks_neg, fromBlocks_multiply]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [conjTranspose_apply, matrix_of_coe]
/-- Sharp quadrature drift matrix $\mathbb{A}_c$ of `cascadeBosonicSLH`. -/
theorem quadA_cascadeBosonicSLH {γ_s Γ_s Ω_s κ_ext : ℝ} (hκ : 0 ≤ κ_ext) :
    quadA (cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext) =
      fromBlocks (Matrix.of !![0, 0; 0, -((κ_ext : ℂ) / 2)])
        (Matrix.of !![(Ω_s : ℂ), 0; 0, 0]) (Matrix.of !![-(Ω_s : ℂ), 0; 0, 0])
        (Matrix.of !![0, -(2 * (Real.sqrt (κ_ext * Γ_s) : ℂ)); 0, -((κ_ext : ℂ) / 2)]) := by
  rw [quadA_eq, (cascadeBosonicSLH_quadLambda_quadH γ_s Γ_s Ω_s κ_ext).2, quadC_cascadeBosonicSLH,
    sharpAdjoint_def, jSymp_def, jSymp_def, sub_eq_add_neg]; simp only [fromBlocks_conjTranspose,
    fromBlocks_neg, fromBlocks_multiply, fromBlocks_smul, fromBlocks_add]
  have hκsq : (Real.sqrt κ_ext : ℂ) * Real.sqrt κ_ext = κ_ext := by
    exact_mod_cast Real.mul_self_sqrt hκ
  have hhalf : (2⁻¹ : ℂ) * κ_ext = κ_ext / 2 := by ring
  have h10 : (Real.sqrt κ_ext : ℂ) * Real.sqrt Γ_s -
      (1 / 2 : ℂ) * (Real.sqrt κ_ext * (2 * Real.sqrt Γ_s)) = 0 := by ring
  have h01 : -(Real.sqrt κ_ext : ℂ) * Real.sqrt Γ_s -
      (1 / 2 : ℂ) * (2 * Real.sqrt Γ_s * Real.sqrt κ_ext) =
      -(2 * (Real.sqrt κ_ext * Real.sqrt Γ_s)) := by ring
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three, Real.sqrt_mul hκ,
      matrix_of_coe, map_ofNat, hκsq, hhalf, sub_eq_add_neg] at * <;>
    simp [h10, h01]
/-- Concrete counterexample at $\gamma_s = \Gamma_s = \Omega_s = \kappa_{\mathrm{ext}} = 1$. -/
theorem cascadeBosonicSLH_apr3_6_counterexample :
    quadC (cascadeBosonicSLH 1 1 1 1) (Sum.inl 1) (Sum.inl 0) = 2 ∧ (2 : ℂ) ≠ 2 * Real.sqrt 2 ∧
    quadA (cascadeBosonicSLH 1 1 1 1) (Sum.inl 1) (Sum.inl 0) = 0 ∧ (0 : ℂ) ≠ 1 - Real.sqrt 2 :=
  ⟨by rw [quadC_cascadeBosonicSLH]; simp [matrix_of_coe],
   fun h ↦ by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
     show (2 : ℝ) = 2 * Real.sqrt 2 by exact_mod_cast h],
   by rw [quadA_cascadeBosonicSLH (by norm_num)]; simp [matrix_of_coe],
   fun h ↦ by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
     show (0 : ℝ) = 1 - Real.sqrt 2 by exact_mod_cast h]⟩
/-- Single-mode, two-channel `BosonicSLH` model of the micromechanical membrane $K$. -/
noncomputable def membraneBosonicSLH (γ_m Γ_m Ω_m : ℝ) : BosonicSLH (Fin 1) (Fin 2) (Fin 0) where
  Ωminus := Matrix.of !![(Ω_m : ℂ)]; Ωplus := 0
  Cminus := Matrix.of !![-Complex.I * ((Real.sqrt (2 * Γ_m) / Real.sqrt 2 : ℝ) : ℂ);
    ((Real.sqrt γ_m / Real.sqrt 2 : ℝ) : ℂ)]
  Cplus := Matrix.of !![-Complex.I * ((Real.sqrt (2 * Γ_m) / Real.sqrt 2 : ℝ) : ℂ);
    ((Real.sqrt γ_m / Real.sqrt 2 : ℝ) : ℂ)]
  S := 1; K := 0; hΩplus := (by simp); hS_mul := (by simp); hS_conj_mul := (by simp)
  hΩminus := by
    ext i j; simp only [conjTranspose_apply, matrix_of_coe]
    fin_cases i; fin_cases j; simp
theorem membraneBosonicSLH_quadDCBA (γ_m Γ_m Ω_m : ℝ) :
    quadD (membraneBosonicSLH γ_m Γ_m Ω_m) = 1 ∧ quadC (membraneBosonicSLH γ_m Γ_m Ω_m) =
      fromBlocks (Matrix.of !![0; (Real.sqrt (2 * γ_m) : ℂ)]) 0
        (Matrix.of !![-(2 * (Real.sqrt Γ_m : ℂ)); 0]) 0 ∧
    quadB (membraneBosonicSLH γ_m Γ_m Ω_m) = -fromBlocks 0 0
      (Matrix.of !![(2 * Real.sqrt Γ_m : ℂ), 0]) (Matrix.of !![0, (Real.sqrt (2 * γ_m) : ℂ)]) ∧
    quadA (membraneBosonicSLH γ_m Γ_m Ω_m) =
      fromBlocks 0 (Matrix.of !![(Ω_m : ℂ)]) (Matrix.of !![-(Ω_m : ℂ)]) 0 := by
  let M := membraneBosonicSLH γ_m Γ_m Ω_m
  have hD : quadD M = 1 := by
    rw [quadD_eq_fromBlocks, ← fromBlocks_one]
    congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [M, membraneBosonicSLH])
  have hC : quadC M = fromBlocks (Matrix.of !![0; (Real.sqrt (2 * γ_m) : ℂ)]) 0
      (Matrix.of !![-(2 * (Real.sqrt Γ_m : ℂ)); 0]) 0 := by
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num); rw [quadC_eq_fromBlocks]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [M, membraneBosonicSLH, matrix_of_coe, mul_div_cancel_left₀ _ h2]
    · simpa using congrArg ((↑) : ℝ → ℂ) (add_div_sqrt_two (Real.sqrt γ_m))
    · ring
  have hH : quadH M =
      fromBlocks (Matrix.of !![(Ω_m : ℂ)]) 0 0 (Matrix.of !![(Ω_m : ℂ)]) := by
    change quadratureUnitary (Fin 1) * omegaMat M * (quadratureUnitary (Fin 1))ᴴ = _
    rw [omegaMat_def, quadratureUnitary_doubledUp_conjTranspose]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [M, membraneBosonicSLH, matrix_of_coe]
  refine ⟨hD, hC, ?_, ?_⟩
  · rw [quadB_eq, hC, hD, Matrix.mul_one, sharpAdjoint_def, jSymp_def, jSymp_def]
    simp only [fromBlocks_conjTranspose, fromBlocks_neg, fromBlocks_multiply]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [conjTranspose_apply, matrix_of_coe]
  · rw [quadA_eq, hH, hC, sharpAdjoint_def, jSymp_def, jSymp_def, sub_eq_add_neg]
    simp only [fromBlocks_conjTranspose, fromBlocks_neg, fromBlocks_multiply, fromBlocks_smul,
      fromBlocks_add]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two, matrix_of_coe]
theorem quadrature_phaseShifter_eq (φ : ℝ) :
    quadratureUnitary (Fin 1) * doubledUp (Complex.exp (Complex.I * (φ : ℂ)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 * (quadratureUnitary (Fin 1))ᴴ =
      fromBlocks (Matrix.of !![(Real.cos φ : ℂ)]) (Matrix.of !![-(Real.sin φ : ℂ)])
        (Matrix.of !![(Real.sin φ : ℂ)]) (Matrix.of !![(Real.cos φ : ℂ)]) := by
  rw [quadratureUnitary_doubledUp_conjTranspose]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [exp_I_ofReal, matrix_of_coe]
theorem phaseShifted_membrane_output_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    (φ Γ_m : ℝ) (q_m q_in p_in : M) :
    let p_out := -(2 * (Real.sqrt Γ_m : ℂ)) • q_m + p_in
    let u_out : Fin 1 ⊕ Fin 1 → M := Sum.elim ![q_in] ![p_out]
    let rot := quadratureUnitary (Fin 1) * doubledUp (Complex.exp (Complex.I * (φ : ℂ)) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 * (quadratureUnitary (Fin 1))ᴴ
    matAct rot u_out (Sum.inl 0) = (Real.cos φ : ℂ) • q_in - (Real.sin φ : ℂ) • p_out ∧
    matAct rot u_out (Sum.inr 0) = (Real.cos φ : ℂ) • p_out + (Real.sin φ : ℂ) • q_in := by
  intro p_out u_out rot; dsimp only [rot]; rw [quadrature_phaseShifter_eq, matAct_fromBlocks]
  exact ⟨by simp [matAct, sub_eq_add_neg, matrix_of_coe],
    by simp [matAct, add_comm, matrix_of_coe]⟩
theorem spinMembraneL2_eq {A : Type*} [Ring A] [Algebra ℂ A] (Γ_s Γ_m φ : ℝ) (q_s q_m : A) :
    (Real.sqrt (2 * Γ_s) : ℂ) • q_s + Complex.exp (Complex.I * (φ : ℂ)) •
        ((-Complex.I * (Real.sqrt (2 * Γ_m) : ℂ)) • q_m + (Real.sqrt (2 * Γ_s) : ℂ) • q_s) =
      (-Complex.I * Complex.exp (Complex.I * (φ : ℂ)) * (Real.sqrt (2 * Γ_m) : ℂ)) • q_m +
        ((1 + Complex.exp (Complex.I * (φ : ℂ))) * (Real.sqrt (2 * Γ_s) : ℂ)) • q_s := by
  rw [smul_add, smul_smul, smul_smul]; module
section OperatorIdentities
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
private lemma im_coeffs (a b : ℝ) (z : ℂ) :
    (star (a : ℂ) * b).im = 0 ∧ (star (a : ℂ) * (b * Complex.I)).im = a * b ∧
    (star (a : ℂ) * z).im = a * z.im ∧ (star (-Complex.I * a) * b).im = a * b ∧
    (star (-Complex.I * a) * (b * Complex.I)).im = 0 ∧ (star (-Complex.I * a) * z).im = a * z.re :=
  by simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
       Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
       Complex.I_im]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
theorem spinLaserCascade_H_gen {γ_s Γ_s Ω_s κ_ext : ℝ} (hκ : 0 ≤ κ_ext) (α : ℂ)
    (q_s p_s q_l p_l : A) (hqs : star q_s = q_s) (hql : star q_l = q_l) (hpl : star p_l = p_l)
    (hcomm_q : q_s * q_l = q_l * q_s) (hcomm_p : q_s * p_l = p_l * q_s) :
    let a_l := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_l + Complex.I • p_l)
    (seriesSLH (spinEnsembleSLH γ_s Γ_s Ω_s q_s p_s) (paddedLaserSLH κ_ext α a_l)).H =
      ((Ω_s / 2 : ℝ) : ℂ) • (q_s * q_s + p_s * p_s) + (Real.sqrt (κ_ext * Γ_s) : ℂ) • (q_s * p_l) +
        ((α.im * Real.sqrt (2 * Γ_s) : ℝ) : ℂ) • q_s := by
  intro a_l; let P := spinEnsembleSLH γ_s Γ_s Ω_s q_s p_s; let Lpad := paddedLaserSLH κ_ext α a_l
  have hint : seriesInteractionH P Lpad =
      skewComm ((Real.sqrt (2 * Γ_s) : ℂ) • q_s) ((Real.sqrt κ_ext : ℂ) • a_l + α • 1) := by
    rw [seriesInteractionH, Fin.sum_univ_three]; simp only [P, Lpad, Fin.sum_univ_three,
      spinEnsembleSLH, paddedLaserSLH, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul, star_zero,
      mul_zero, zero_mul, sub_self, add_zero, zero_add, star_one]; rfl
  rcases im_coeffs (Real.sqrt (2 * Γ_s)) (Real.sqrt κ_ext / Real.sqrt 2) α with ⟨c1, c2, c3, -⟩
  change Lpad.H + P.H + seriesInteractionH P Lpad = _; rw [hint, scale_laser_annihil,
    skewComm_add_right, skewComm_add_right, skewComm_smul_comm _ _ hqs hql hcomm_q,
    skewComm_smul_comm _ _ hqs hpl hcomm_p, skewComm_smul_comm _ _ hqs (star_one A) (by simp),
    c1, c2, c3, sqrt_two_mul_mul_div_sqrt_two, mul_comm (Real.sqrt Γ_s), ← Real.sqrt_mul hκ,
    mul_comm (Real.sqrt (2 * Γ_s)) α.im]; dsimp only [P, Lpad, spinEnsembleSLH, paddedLaserSLH]
  simp only [Complex.ofReal_zero, zero_smul, zero_add, mul_one]; abel
theorem spinLaserCascade_H {γ_s Γ_s Ω_s κ_ext : ℝ} (hκ : 0 ≤ κ_ext) {α : ℂ} (hα : α.im = 0)
    (q_s p_s q_l p_l : A) (hqs : star q_s = q_s) (hql : star q_l = q_l) (hpl : star p_l = p_l)
    (hcomm_q : q_s * q_l = q_l * q_s) (hcomm_p : q_s * p_l = p_l * q_s) :
    let a_l := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_l + Complex.I • p_l)
    (seriesSLH (spinEnsembleSLH γ_s Γ_s Ω_s q_s p_s) (paddedLaserSLH κ_ext α a_l)).H =
      ((Ω_s / 2 : ℝ) : ℂ) • (q_s * q_s + p_s * p_s) + (Real.sqrt (κ_ext * Γ_s) : ℂ) • (q_s * p_l) :=
  by intro a_l; rw [spinLaserCascade_H_gen hκ α q_s p_s q_l p_l hqs hql hpl hcomm_q hcomm_p, hα,
       zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
theorem membrane_cascade_interaction_eq {Γ_s Γ_m κ_ext : ℝ} (hΓs : 0 ≤ Γ_s) (hΓm : 0 ≤ Γ_m)
    (α : ℂ) (q_s q_m q_l p_l : A) (hqs : star q_s = q_s) (hqm : star q_m = q_m)
    (hql : star q_l = q_l) (hpl : star p_l = p_l) (hcomm_sm : q_s * q_m = q_m * q_s)
    (hcomm_ml : q_m * q_l = q_l * q_m) (hcomm_mp : q_m * p_l = p_l * q_m) :
    let Lk1 := (-Complex.I * (Real.sqrt (2 * Γ_m) : ℂ)) • q_m
    let a_l := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q_l + Complex.I • p_l)
    let Lc2 := (Real.sqrt (2 * Γ_s) : ℂ) • q_s + (Real.sqrt κ_ext : ℂ) • a_l + α • (1 : A)
    ((1 : ℂ) / (2 * Complex.I)) • (star Lk1 * Lc2 - star Lc2 * Lk1) =
      (2 * Real.sqrt (Γ_s * Γ_m) : ℂ) • (q_s * q_m) + (Real.sqrt (Γ_m * κ_ext) : ℂ) • (q_m * q_l) +
        ((Real.sqrt (2 * Γ_m) * α.re : ℝ) : ℂ) • q_m := by
  intro Lk1 a_l Lc2
  rcases im_coeffs (Real.sqrt (2 * Γ_m)) (Real.sqrt (2 * Γ_s)) α with ⟨-, -, -, hr1, -, hr4⟩
  rcases im_coeffs (Real.sqrt (2 * Γ_m)) (Real.sqrt κ_ext / Real.sqrt 2) α with ⟨-, -, -, r2, r3, -⟩
  change skewComm Lk1 Lc2 = _; dsimp only [Lc2, a_l]
  rw [scale_laser_annihil, skewComm_add_right, skewComm_add_right, skewComm_add_right,
    skewComm_smul_comm _ _ hqm hqs hcomm_sm.symm, skewComm_smul_comm _ _ hqm hql hcomm_ml,
    skewComm_smul_comm _ _ hqm hpl hcomm_mp, skewComm_smul_comm _ _ hqm (star_one A) (by simp),
    ← hcomm_sm, hr1, r2, r3, hr4, sqrt_two_mul_mul_div_sqrt_two, ← Real.sqrt_mul hΓm,
    mul_comm (Real.sqrt (2 * Γ_m)) (Real.sqrt (2 * Γ_s)), sqrt_two_mul_self_mul hΓs,
    Complex.ofReal_zero, zero_smul, add_zero, mul_one]; push_cast; rfl
section SpinMembraneLoop
variable {Γ_s Γ_m : ℝ} (q_s q_m : A) (hqs : star q_s = q_s) (hqm : star q_m = q_m)
  (hcomm : q_s * q_m = q_m * q_s)
include hqs hqm hcomm
theorem spinMembraneHint1_eq (hΓm : 0 ≤ Γ_m) :
    ((1 : ℂ) / (2 * Complex.I)) • (star ((-Complex.I * (Real.sqrt (2 * Γ_m) : ℂ)) • q_m) *
        ((Real.sqrt (2 * Γ_s) : ℂ) • q_s) - star ((Real.sqrt (2 * Γ_s) : ℂ) • q_s) *
        ((-Complex.I * (Real.sqrt (2 * Γ_m) : ℂ)) • q_m)) =
      (2 * Real.sqrt (Γ_m * Γ_s) : ℂ) • (q_m * q_s) := by
  change skewComm _ _ = _; rw [skewComm_smul_comm _ _ hqm hqs hcomm.symm]
  simp [sqrt2_mul_sqrt2_mul (y := Γ_s) hΓm]
theorem spinMembraneHint2_eq (hΓs : 0 ≤ Γ_s) (hΓm : 0 ≤ Γ_m) (φ : ℝ) :
    let Lp := (Real.sqrt (2 * Γ_s) : ℂ) • q_s
    let L1 := (-Complex.I * (Real.sqrt (2 * Γ_m) : ℂ)) • q_m + Lp
    ((1 : ℂ) / (2 * Complex.I)) • (star Lp * (Complex.exp (Complex.I * (φ : ℂ)) • L1) -
        star L1 * (Complex.exp (-Complex.I * (φ : ℂ)) • Lp)) =
      (-(2 * Real.sqrt (Γ_m * Γ_s) * Real.cos φ : ℝ) : ℂ) • (q_s * q_m) +
        ((2 * Real.sin φ * Γ_s : ℝ) : ℂ) • (q_s * q_s) := by
  intro Lp L1; let eφ := Complex.exp (Complex.I * φ); let eneg := Complex.exp (-Complex.I * φ)
  have heneg : eneg = star eφ := by dsimp [eneg, eφ]; rw [← Complex.exp_conj]; congr 1; simp
  have hst : star L1 * (eneg • Lp) = star (eφ • L1) * Lp := by
    rw [heneg, star_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hsk : ((1 : ℂ) / (2 * Complex.I)) • (star Lp * (eφ • L1) - star L1 * (eneg • Lp)) =
      skewComm Lp ((eφ * (-Complex.I * (Real.sqrt (2 * Γ_m) : ℂ))) • q_m +
        (eφ * (Real.sqrt (2 * Γ_s) : ℂ)) • q_s) := by
    rw [hst]; dsimp only [skewComm, L1, Lp]; rw [smul_add, smul_smul, smul_smul]
  have hφ (a b : ℝ) : (star (a : ℂ) * (eφ * (-Complex.I * (b : ℂ)))).im = -(Real.cos φ * (b * a)) ∧
      (star (a : ℂ) * (eφ * (b : ℂ))).im = Real.sin φ * (a * b) := by
    dsimp only [eφ]; rw [exp_I_ofReal]; simp only [Complex.star_def, Complex.conj_ofReal, add_mul,
      mul_add, mul_neg, neg_mul, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; exact ⟨by ring, by ring⟩
  rw [hsk, skewComm_add_right, skewComm_smul_comm _ _ hqs hqm hcomm,
    skewComm_smul_comm _ _ hqs hqs rfl, (hφ _ _).1, (hφ _ _).2, Real.mul_self_sqrt (by positivity),
    sqrt_two_mul_self_mul hΓm]; congr 1 <;> (congr 1; push_cast; ring)
/-- Combined effective spin-membrane interaction Hamiltonian $\mathbf{H}_{sm}$. -/
theorem spinMembraneHeff_eq (hΓs : 0 ≤ Γ_s) (hΓm : 0 ≤ Γ_m) (φ : ℝ) :
    let Lp := (Real.sqrt (2 * Γ_s) : ℂ) • q_s
    let Lk1 := (-Complex.I * (Real.sqrt (2 * Γ_m) : ℂ)) • q_m
    ((1 : ℂ) / (2 * Complex.I)) • (star Lk1 * Lp - star Lp * Lk1) +
      ((1 : ℂ) / (2 * Complex.I)) • (star Lp * (Complex.exp (Complex.I * (φ : ℂ)) • (Lk1 + Lp)) -
        star (Lk1 + Lp) * (Complex.exp (-Complex.I * (φ : ℂ)) • Lp)) =
      (((1 - Real.cos φ) * (2 * Real.sqrt (Γ_m * Γ_s)) : ℝ) : ℂ) • (q_s * q_m) +
        ((2 * Real.sin φ * Γ_s : ℝ) : ℂ) • (q_s * q_s) := by
  intro Lp Lk1; rw [spinMembraneHint1_eq q_s q_m hqs hqm hcomm hΓm,
    spinMembraneHint2_eq q_s q_m hqs hqm hcomm hΓs hΓm φ, ← hcomm, ← add_assoc, ← add_smul]
  congr 2; push_cast; ring
end SpinMembraneLoop
end OperatorIdentities
end AtomOptomechanics
end Papers.arxiv_2205_04080
