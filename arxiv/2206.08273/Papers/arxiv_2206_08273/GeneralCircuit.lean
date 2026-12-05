module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxi Li, Ruilin Ye, Xuanqiang Zhao, and
   Xin Wang, "Concentration of Data Encoding in Parameterized Quantum Circuits",
   arXiv:2206.08273 (v1), https://arxiv.org/abs/2206.08273, Advances in Neural Information
   Processing Systems (NeurIPS), 2022, 35: 19456-19469. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2206_08273.Defs
public import Papers.arxiv_2206_08273.GaussianTrig
public import Papers.arxiv_2206_08273.PauliTransition
public import Papers.arxiv_2206_08273.SpectralBounds

/-!
# General $U3$-Entangling Data Encoding Concentration and $R_y$-Etg Mixing

Formalization under standard Lean axioms of Theorem 2 and Generalization (II) from
*Concentration of Data Encoding in Parameterized Quantum Circuits* (`arXiv:2206.08273v1`,
Section 2.2 and Appendix B). See `Papers.arxiv_2206_08273.Generalizations` for the Eq. (7)
analytical approximations and Generalization (I) covering all six two-distinct-Pauli-axis
rotation pairs.

## Main declarations

- `rotZTransition`, `rotYTransition`, `u3TransitionMatrix`, `integral_pauliTransition1_rotZ`,
  `integral_pauliTransition1_rotY`, `integral_pauliTransition1_gateU3`,
  `posSemidef_u3TransitionMatrix_subblock_le`,
  `posSemidef_diagonal_sub_u3TransitionMatrix_mul_transpose`
- `u3LayerUnitary`, `u3EtgUnitary`, `u3EtgEncodedState`, `expectedU3EtgState`,
  `integral_u3EtgEncodedState_eq`, `isDensityMatrix_expectedU3EtgState`,
  `trace_expectedU3EtgState_sq_le`, `petzRenyiD2_expectedU3EtgState_le`,
  `petzRenyiD2_integral_u3EtgEncodedState_le`, `petzRenyiD2_etgCircuit_le_of_chain_psd`
- `ryEtgUnitary`, `ryEtgEncodedState`, `expectedRyEtgState`, `integral_ryEtgEncodedState_eq`,
  `IsYPauliString`, `IsYMixingUnitary`, `isYMixingUnitary_cnotGate`, `isYMixingUnitary_czGate`,
  `posSemidef_ry_twoLayer_contraction`, `petzRenyiD2_expectedRyEtgState_le`,
  `petzRenyiD2_integral_ryEtgEncodedState_le`

## Source correspondence

- Section 2.2 & Appendix B (Theorem 2, Eq. (6), Eq. (S14), Fig. 3, Fig. S2, Eqs. (S40)–(S61),
  and Generalization (II) of `arXiv_v1.tex`).

## Formalization notes

- **Generalization (II) (`arXiv_v1.tex` line 1088)**: For $n \ge 3$ qubits, an arbitrary group of
  two-qubit CNOT or CZ gates need not map nonzero $Y$-type Pauli strings out of the $\{I, Y\}^n$
  subspace fixed by $R_y$ layers, so $\mathcal{T}_{d-1} \mathcal{E}_{d-1} \mathcal{T}_d$ can have
  singular value $1$ and the $\lfloor D / 2 \rfloor$ bound requires `IsYMixingUnitary` (see
  `Papers.arxiv_2206_08273.gen_ii_ryEtg_counterexample`).
-/

public section

namespace Papers.arxiv_2206_08273

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator

private lemma continuous_rotZ : Continuous rotZ := by simp_rw [funext rotZ_def]; fun_prop
private lemma continuous_rotY : Continuous rotY := by simp_rw [funext rotY_def]; fun_prop
private lemma continuous_pauliTransition1_entry {α : Type*} [TopologicalSpace α]
    {G : α → Matrix (Fin 2) (Fin 2) ℂ} (hG : Continuous G) (a b : Fin 4) :
    Continuous (fun v : α ↦ pauliTransition1 (G v) a b) := by
  simp_rw [pauliTransition1_apply]; exact continuous_const.mul (Complex.continuous_re.comp <|
    (((hG.matrix_mul continuous_const).matrix_mul hG.matrix_conjTranspose).matrix_mul
      continuous_const).matrix_trace)
private lemma exp_half_sq (σ : ℝ) : Real.exp (-σ ^ 2 / 2) ^ 2 = Real.exp (-σ ^ 2) := by
  rw [sq, ← Real.exp_add]; ring_nf
private lemma mul_transpose_assoc_conj {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) : (A * B) * (A * B)ᵀ = A * (B * Bᵀ) * Aᴴ := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]; simp [Matrix.mul_assoc]
private lemma dotProduct_transpose_mulVec_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) : (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A * Aᵀ) *ᵥ x := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
/-- Loewner bound `c • 1 - A * Aᵀ ≥ 0` from the vector inequality `‖Aᵀ x‖₂² ≤ c ‖x‖₂²`. -/
theorem posSemidef_smul_one_sub_mul_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (c : ℝ) (A : Matrix m n ℝ)
    (h : ∀ x : m → ℝ, (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    (c • (1 : Matrix m m ℝ) - A * Aᵀ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    simp [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_mul]) fun x ↦ ?_
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg,
    ← dotProduct_transpose_mulVec_self] using h x
private lemma norm_mul_entry_le {ι 𝕜 : Type*} [Fintype ι] [NormedRing 𝕜] {A B : Matrix ι ι 𝕜}
    {CA CB : ℝ} (hCA : 0 ≤ CA) (hA : ∀ r c, ‖A r c‖ ≤ CA) (hB : ∀ r c, ‖B r c‖ ≤ CB) (r c : ι) :
    ‖(A * B) r c‖ ≤ (Fintype.card ι : ℝ) * (CA * CB) := by
  rw [Matrix.mul_apply]; exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦
    (norm_mul_le _ _).trans (mul_le_mul (hA r k) (hB k c) (norm_nonneg _) hCA)).trans_eq
    (by simp [nsmul_eq_mul])
/-! ### Single-Qubit Transition Matrices and $U3$ Factorization -/
/-- Single-qubit Pauli transition matrix of a Gaussian $R_Z$ rotation gate. -/
noncomputable def rotZTransition (μ σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun
  | 0, 0 | 1, 1 => 1 | 2, 2 | 3, 3 => Real.exp (-σ ^ 2 / 2) * Real.cos μ
  | 2, 3 => Real.exp (-σ ^ 2 / 2) * Real.sin μ | 3, 2 => -(Real.exp (-σ ^ 2 / 2) * Real.sin μ)
  | _, _ => 0
theorem rotZTransition_def (μ σ : ℝ) : rotZTransition μ σ = Matrix.of fun
  | 0, 0 | 1, 1 => 1 | 2, 2 | 3, 3 => Real.exp (-σ ^ 2 / 2) * Real.cos μ
  | 2, 3 => Real.exp (-σ ^ 2 / 2) * Real.sin μ | 3, 2 => -(Real.exp (-σ ^ 2 / 2) * Real.sin μ)
  | _, _ => 0 := by rfl
@[simp, grind =] theorem rotZTransition_zero_row (μ σ : ℝ) (b : Fin 4) :
    rotZTransition μ σ 0 b = if b = 0 then 1 else 0 := by fin_cases b <;> rfl
@[simp, grind =] theorem rotZTransition_zero_col (μ σ : ℝ) (a : Fin 4) :
    rotZTransition μ σ a 0 = if a = 0 then 1 else 0 := by fin_cases a <;> rfl

/-- Single-qubit Pauli transition matrix of a Gaussian $R_Y$ rotation gate. -/
noncomputable def rotYTransition (μ σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun
  | 0, 0 | 3, 3 => 1 | 1, 1 | 2, 2 => Real.exp (-σ ^ 2 / 2) * Real.cos μ
  | 1, 2 => Real.exp (-σ ^ 2 / 2) * Real.sin μ | 2, 1 => -(Real.exp (-σ ^ 2 / 2) * Real.sin μ)
  | _, _ => 0
theorem rotYTransition_def (μ σ : ℝ) : rotYTransition μ σ = Matrix.of fun
  | 0, 0 | 3, 3 => 1 | 1, 1 | 2, 2 => Real.exp (-σ ^ 2 / 2) * Real.cos μ
  | 1, 2 => Real.exp (-σ ^ 2 / 2) * Real.sin μ | 2, 1 => -(Real.exp (-σ ^ 2 / 2) * Real.sin μ)
  | _, _ => 0 := by rfl
@[simp, grind =] theorem rotYTransition_zero_row (μ σ : ℝ) (b : Fin 4) :
    rotYTransition μ σ 0 b = if b = 0 then 1 else 0 := by fin_cases b <;> rfl
@[simp, grind =] theorem rotYTransition_zero_col (μ σ : ℝ) (a : Fin 4) :
    rotYTransition μ σ a 0 = if a = 0 then 1 else 0 := by fin_cases a <;> rfl

/-- Expected single-qubit Pauli transition matrix of a Gaussian $U3$ gate. -/
noncomputable def u3TransitionMatrix (μ σ : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  rotZTransition (μ 0) (σ 0) * rotYTransition (μ 1) (σ 1) * rotZTransition (μ 2) (σ 2)
theorem u3TransitionMatrix_def (μ σ : Fin 3 → ℝ) : u3TransitionMatrix μ σ =
    rotZTransition (μ 0) (σ 0) * rotYTransition (μ 1) (σ 1) * rotZTransition (μ 2) (σ 2) := by rfl

private lemma unit_mul_zero_row {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι)
    {A B : Matrix ι ι ℝ} (hA : ∀ b, A z b = if b = z then 1 else 0)
    (hB : ∀ b, B z b = if b = z then 1 else 0) (b : ι) :
    (A * B) z b = if b = z then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single z] <;> simp_all
private lemma unit_mul_zero_col {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι)
    {A B : Matrix ι ι ℝ} (hA : ∀ a, A a z = if a = z then 1 else 0)
    (hB : ∀ a, B a z = if a = z then 1 else 0) (a : ι) :
    (A * B) a z = if a = z then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single z] <;> simp_all
@[simp, grind =] theorem u3TransitionMatrix_zero_row (μ σ : Fin 3 → ℝ) (b : Fin 4) :
    u3TransitionMatrix μ σ 0 b = if b = 0 then 1 else 0 := unit_mul_zero_row 0
  (unit_mul_zero_row 0 (rotZTransition_zero_row _ _) (rotYTransition_zero_row _ _))
  (rotZTransition_zero_row _ _) b
@[simp, grind =] theorem u3TransitionMatrix_zero_col (μ σ : Fin 3 → ℝ) (a : Fin 4) :
    u3TransitionMatrix μ σ a 0 = if a = 0 then 1 else 0 := unit_mul_zero_col 0
  (unit_mul_zero_col 0 (rotZTransition_zero_col _ _) (rotYTransition_zero_col _ _))
  (rotZTransition_zero_col _ _) a

/-- Single-qubit Pauli transition matrix reverses gate multiplication order. -/
theorem pauliTransition1_mul (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliTransition1 (U * V) = pauliTransition1 V * pauliTransition1 U := by
  have hkr : pauliTransition (Matrix.piKronecker fun _ : Fin 1 ↦ U * V) =
      pauliTransition (Matrix.piKronecker fun _ : Fin 1 ↦ V) *
        pauliTransition (Matrix.piKronecker fun _ : Fin 1 ↦ U) := by
    rw [show (fun _ : Fin 1 ↦ U * V) = fun j ↦ (fun _ ↦ U) j * (fun _ ↦ V) j from rfl,
      ← Matrix.piKronecker_mul, pauliTransition_mul]
  simp only [pauliTransition_piKronecker, Matrix.piKronecker_mul] at hkr
  ext a b; simpa [Matrix.piKronecker_apply] using congrArg (fun M ↦ M (fun _ ↦ a) (fun _ ↦ b)) hkr

/-- Deterministic Pauli transition matrix of `rotZ θ`. -/
theorem pauliTransition1_rotZ (θ : ℝ) : pauliTransition1 (rotZ θ) = rotZTransition θ 0 := by
  ext a b; rw [pauliTransition1_apply]; fin_cases a <;> fin_cases b <;>
    simp [rotZTransition_def, rotZ_mul_pauliZ_mul_conjTranspose,
      rotZ_mul_pauliX_mul_conjTranspose, rotZ_mul_pauliY_mul_conjTranspose, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_smul, mul_pauliI, pauliZ_mul_pauliX, pauliZ_mul_pauliY,
      pauliX_mul_pauliZ, pauliX_mul_pauliY, pauliY_mul_pauliZ, pauliY_mul_pauliX,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

/-- Deterministic Pauli transition matrix of `rotY θ`. -/
theorem pauliTransition1_rotY (θ : ℝ) : pauliTransition1 (rotY θ) = rotYTransition θ 0 := by
  ext a b; rw [pauliTransition1_apply]; fin_cases a <;> fin_cases b <;>
    simp [rotYTransition_def, rotY_mul_pauliZ_mul_conjTranspose,
      rotY_mul_pauliX_mul_conjTranspose, rotY_mul_pauliY_mul_conjTranspose, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_smul, mul_pauliI, pauliZ_mul_pauliX, pauliZ_mul_pauliY,
      pauliX_mul_pauliZ, pauliX_mul_pauliY, pauliY_mul_pauliZ, pauliY_mul_pauliX,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

/-- Deterministic Pauli transition matrix factorization of `gateU3`. -/
theorem pauliTransition1_gateU3 (θ₁ θ₂ θ₃ : ℝ) : pauliTransition1 (gateU3 θ₁ θ₂ θ₃) =
    rotZTransition θ₁ 0 * rotYTransition θ₂ 0 * rotZTransition θ₃ 0 := by
  rw [gateU3_def, pauliTransition1_mul, pauliTransition1_mul, pauliTransition1_rotZ,
    pauliTransition1_rotY, pauliTransition1_rotZ, Matrix.mul_assoc]

private lemma rotTrans_eq (b : Bool) (θ : ℝ) :
    (if b then rotYTransition θ 0 else rotZTransition θ 0) =
      pauliTransition1 (if b then rotY θ else rotZ θ) := by
  cases b <;> simp [pauliTransition1_rotZ, pauliTransition1_rotY]
private lemma rot_trig_continuous (b : Bool) (r c : Fin 4) : Continuous fun θ : ℝ ↦
    (if b then rotYTransition θ 0 else rotZTransition θ 0) r c := by
  simp_rw [rotTrans_eq]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  exacts [continuous_pauliTransition1_entry continuous_rotZ r c,
    continuous_pauliTransition1_entry continuous_rotY r c]
private lemma integral_pauliTransition1_rot_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {μ σ : ℝ} (b : Bool)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (a b' : Fin 4) :
    ∫ ω, pauliTransition1 (if b then rotY (X ω) else rotZ (X ω)) a b' ∂P =
      (if b then rotYTransition μ σ else rotZTransition μ σ) a b' := by
  have : IsProbabilityMeasure P :=
    hX.isProbabilityMeasure_iff.mpr (ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _)
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, pauliTransition1_rotZ,
    pauliTransition1_rotY] <;> fin_cases a <;> fin_cases b' <;> simp [rotZTransition_def,
      rotYTransition_def, integral_const, probReal_univ, HasLaw.integral_cos_gaussianReal hX,
      HasLaw.integral_sin_gaussianReal hX, integral_neg]

/-- Expected single-qubit Pauli transition matrix of a Gaussian $R_Z$ rotation gate. -/
theorem integral_pauliTransition1_rotZ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (a b : Fin 4) :
    ∫ ω, pauliTransition1 (rotZ (X ω)) a b ∂P = rotZTransition μ σ a b :=
  integral_pauliTransition1_rot_aux false hX a b

/-- Expected single-qubit Pauli transition matrix of a Gaussian $R_Y$ rotation gate. -/
theorem integral_pauliTransition1_rotY {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (a b : Fin 4) :
    ∫ ω, pauliTransition1 (rotY (X ω)) a b ∂P = rotYTransition μ σ a b :=
  integral_pauliTransition1_rot_aux true hX a b

private lemma abs_rot_le_one (b : Bool) (θ : ℝ) (r c : Fin 4) :
    |(if b then rotYTransition θ 0 else rotZTransition θ 0) r c| ≤ 1 := by
  cases b <;> fin_cases r <;> fin_cases c <;>
    simp [rotYTransition_def, rotZTransition_def, Real.abs_cos_le_one, Real.abs_sin_le_one]
/-- Expected matrix product of independent single-qubit Pauli transitions factorizes. -/
theorem integral_rotTransition_mul_indep {Ω α β : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → α} {Z : Ω → β} (hYZ : IndepFun Y Z P) (hmY : AEMeasurable Y P)
    (hmZ : AEMeasurable Z P) (F : α → Matrix (Fin 4) (Fin 4) ℝ)
    (G : β → Matrix (Fin 4) (Fin 4) ℝ) (EF EG : Matrix (Fin 4) (Fin 4) ℝ)
    (hFm : ∀ a c, Measurable (fun y ↦ F y a c)) (hGm : ∀ c b, Measurable (fun z ↦ G z c b))
    {CF CG : ℝ} (hFb : ∀ y a c, |F y a c| ≤ CF) (hGb : ∀ z c b, |G z c b| ≤ CG)
    (hFi : ∀ a c, ∫ ω, F (Y ω) a c ∂P = EF a c) (hGi : ∀ c b, ∫ ω, G (Z ω) c b ∂P = EG c b)
    (a b : Fin 4) : ∫ ω, (F (Y ω) * G (Z ω)) a b ∂P = (EF * EG) a b := by
  have hF1 c := Integrable.of_bound ((hFm a c).comp_aemeasurable hmY).aestronglyMeasurable
    (max CF 0) (Filter.Eventually.of_forall fun ω ↦ (hFb (Y ω) a c).trans (le_max_left _ _))
  have hG1 c := Integrable.of_bound ((hGm c b).comp_aemeasurable hmZ).aestronglyMeasurable
    (max CG 0) (Filter.Eventually.of_forall fun ω ↦ (hGb (Z ω) c b).trans (le_max_left _ _))
  have hind c := hYZ.comp (hFm a c) (hGm c b)
  rw [show (fun ω ↦ (F (Y ω) * G (Z ω)) a b) = fun ω ↦ ∑ c : Fin 4,
      ((fun y ↦ F y a c) ∘ Y * (fun z ↦ G z c b) ∘ Z) ω from
      funext fun _ ↦ by simp only [Matrix.mul_apply, Pi.mul_apply, Function.comp_apply],
    Matrix.mul_apply, integral_finsetSum Finset.univ fun c _ ↦ (hind c).integrable_mul
      (hF1 c) (hG1 c)]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [(hind c).integral_mul_eq_mul_integral (hF1 c).aestronglyMeasurable
      (hG1 c).aestronglyMeasurable]; simp only [Function.comp_apply, hFi a c, hGi c b]

/-- Expected single-qubit Pauli transition matrix of a Gaussian $U3$ gate. -/
theorem integral_pauliTransition1_gateU3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Fin 3 → Ω → ℝ} {μ σ : Fin 3 → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ k : Fin 3, HasLaw (X k) (gaussianReal (μ k) ⟨(σ k) ^ 2, sq_nonneg (σ k)⟩) P)
    (a b : Fin 4) :
    ∫ ω, pauliTransition1 (gateU3 (X 0 ω) (X 1 ω) (X 2 ω)) a b ∂P =
      u3TransitionMatrix μ σ a b := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  simp_rw [pauliTransition1_gateU3]
  have hZi k r c : ∫ ω, rotZTransition (X k ω) 0 r c ∂P = rotZTransition (μ k) (σ k) r c := by
    simpa only [pauliTransition1_rotZ] using integral_pauliTransition1_rotZ (hX_law k) r c
  have h01 := integral_rotTransition_mul_indep (hX_indep.indepFun (by decide : (0 : Fin 3) ≠ 1))
    (hX_law 0).aemeasurable (hX_law 1).aemeasurable (rotZTransition · 0) (rotYTransition · 0)
    (rotZTransition (μ 0) (σ 0)) (rotYTransition (μ 1) (σ 1))
    (fun r c ↦ (rot_trig_continuous false r c).measurable)
    (fun c s ↦ (rot_trig_continuous true c s).measurable) (abs_rot_le_one false)
    (abs_rot_le_one true) (hZi 0) fun r c ↦ by
      simpa only [pauliTransition1_rotY] using integral_pauliTransition1_rotY (hX_law 1) r c
  exact integral_rotTransition_mul_indep (indepFun_comp_of_disjoint hX_indep
      (fun k ↦ (hX_law k).aemeasurable) (e₁ := Fin.castSucc) (e₂ := fun _ : Unit ↦ (2 : Fin 3))
      (fun p _ ↦ by fin_cases p <;> decide)
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (measurable_pi_apply ()))
    ((hX_law 0).aemeasurable.prodMk (hX_law 1).aemeasurable) (hX_law 2).aemeasurable
    (fun u : ℝ × ℝ ↦ rotZTransition u.1 0 * rotYTransition u.2 0) (rotZTransition · 0) _ _
    (fun r c ↦ Finset.measurable_sum Finset.univ fun d _ ↦
      ((rot_trig_continuous false r d).comp continuous_fst).measurable.mul
        ((rot_trig_continuous true d c).comp continuous_snd).measurable)
    (fun c s ↦ (rot_trig_continuous false c s).measurable) (CF := 4)
    (fun u r c ↦ (Real.norm_eq_abs _).symm.trans_le <| (norm_mul_entry_le zero_le_one
      (fun x y ↦ (Real.norm_eq_abs _).trans_le (abs_rot_le_one false u.1 x y))
      (fun x y ↦ (Real.norm_eq_abs _).trans_le (abs_rot_le_one true u.2 x y)) r c).trans_eq
      (by norm_num)) (abs_rot_le_one false) h01 (hZi 2) a b

/-- Subblock `submatrix Fin.succ Fin.succ` commutes with multiplication when row/col `0` vanish. -/
theorem submatrix_succ_mul_of_zero_row_col {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ a ≠ 0, A a 0 = 0) (hB : ∀ b ≠ 0, B 0 b = 0) : (A * B).submatrix Fin.succ Fin.succ =
      A.submatrix Fin.succ Fin.succ * B.submatrix Fin.succ Fin.succ := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [hA i.succ (Fin.succ_ne_zero i), hB j.succ (Fin.succ_ne_zero j), zero_mul, zero_add]
private lemma rotZSub3_mul_transpose (μ σ : ℝ) :
    (rotZTransition μ σ).submatrix Fin.succ Fin.succ *
      ((rotZTransition μ σ).submatrix Fin.succ Fin.succ)ᵀ =
      Matrix.diagonal ![1, Real.exp (-σ ^ 2), Real.exp (-σ ^ 2)] := by
  have hsin : Real.sin μ ^ 2 = 1 - Real.cos μ ^ 2 := by linarith [Real.cos_sq_add_sin_sq μ]
  rw [← exp_half_sq σ]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Fin.sum_univ_three] <;>
    simp [rotZTransition_def] <;>
    ring_nf <;> rw [hsin] <;> ring
private lemma rotYTransition_mul_transpose (μ σ : ℝ) :
    rotYTransition μ σ * (rotYTransition μ σ)ᵀ =
      Matrix.diagonal ![1, Real.exp (-σ ^ 2), Real.exp (-σ ^ 2), 1] := by
  have hsin : Real.sin μ ^ 2 = 1 - Real.cos μ ^ 2 := by linarith [Real.cos_sq_add_sin_sq μ]
  rw [← exp_half_sq σ]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    simp [rotYTransition_def] <;>
    ring_nf <;> rw [hsin] <;> ring
private lemma rotSub3_mul_transpose_eq_one (b : Bool) (μ : ℝ) :
    let M := (if b then rotYTransition μ 0 else rotZTransition μ 0).submatrix Fin.succ Fin.succ
    M * Mᵀ = 1 := by
  have hsin : Real.sin μ ^ 2 = 1 - Real.cos μ ^ 2 := by linarith [Real.cos_sq_add_sin_sq μ]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [rotZSub3_mul_transpose]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Fin.sum_univ_three] <;>
      simp [rotYTransition_def] <;>
      ring_nf <;> rw [hsin] <;> ring
private lemma posSemidef_rot2_sub3 {μ₁ σ₁ μ₂ σ₂ σ₀ : ℝ} (b : Bool) (hσ₀ : 0 ≤ σ₀)
    (hσ₁ : σ₀ ≤ σ₁) (hσ₂ : σ₀ ≤ σ₂) :
    let rT (c : Bool) μ' σ' :=
      (if c then rotYTransition μ' σ' else rotZTransition μ' σ').submatrix Fin.succ Fin.succ
    let A := rT b μ₁ σ₁ * rT (!b) μ₂ σ₂
    (Real.exp (-σ₀ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A * Aᵀ).PosSemidef := by
  intro rT A
  have hle {x : ℝ} (hx : σ₀ ≤ x) : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-σ₀ ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith) hx])
  let e1 := Real.exp (-σ₁ ^ 2 / 2); let e2 := Real.exp (-σ₂ ^ 2 / 2)
  let D := Matrix.diagonal ![if b then e1 else e2, e1 * e2, if b then e2 else e1]
  have hfact : A = rT b μ₁ 0 * (D * rT (!b) μ₂ 0) := by
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, rT, D, e1, e2, rotZTransition_def, rotYTransition_def, Matrix.mul_apply,
        Fin.sum_univ_three] <;> ring
  have hD : (Real.exp (-σ₀ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D * D).PosSemidef := by
    rw [show Real.exp (-σ₀ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D * D = Matrix.diagonal
        (fun i ↦ Real.exp (-σ₀ ^ 2) - ![if b then e1 else e2, e1 * e2, if b then e2 else e1] i
          ^ 2) from by ext i j; fin_cases i <;> fin_cases j <;> simp [D, sq],
      posSemidef_diagonal_iff]
    intro i; rw [sub_nonneg, ← exp_half_sq σ₀]; fin_cases i
    · exact pow_le_pow_left₀ (show 0 ≤ if b then e1 else e2 from by split_ifs <;> positivity)
        (show (if b then e1 else e2) ≤ Real.exp (-σ₀ ^ 2 / 2) from by
          split_ifs; exacts [hle hσ₁, hle hσ₂]) 2
    · exact pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_right (Real.exp_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg σ₂]))).trans (hle hσ₁)) 2
    · exact pow_le_pow_left₀ (show 0 ≤ if b then e2 else e1 from by split_ifs <;> positivity)
        (show (if b then e2 else e1) ≤ Real.exp (-σ₀ ^ 2 / 2) from by
          split_ifs; exacts [hle hσ₂, hle hσ₁]) 2
  have hDD : (D * rT (!b) μ₂ 0) * (D * rT (!b) μ₂ 0)ᵀ = D * D := by
    rw [mul_transpose_assoc_conj, rotSub3_mul_transpose_eq_one (!b) μ₂, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  rw [hfact, mul_transpose_assoc_conj, hDD, ← one_mul (Real.exp (-σ₀ ^ 2)), ← one_pow 2]
  exact posSemidef_sub_conj_of_posSemidef (Real.exp_nonneg _) hD (by
    rw [one_pow, one_smul, Matrix.conjTranspose_eq_transpose_of_trivial,
      rotSub3_mul_transpose_eq_one b μ₁, sub_self]; exact PosSemidef.zero)

/-- Loewner contraction bound for the traceless subblock of `u3TransitionMatrix`. -/
theorem posSemidef_u3TransitionMatrix_subblock_le {μ σ : Fin 3 → ℝ} {σ₀ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hσ : ∀ k : Fin 3, σ₀ ≤ σ k) :
    (Real.exp (-σ₀ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (u3TransitionMatrix μ σ).submatrix Fin.succ Fin.succ *
        ((u3TransitionMatrix μ σ).submatrix Fin.succ Fin.succ)ᵀ).PosSemidef := by
  have hsub : (u3TransitionMatrix μ σ).submatrix Fin.succ Fin.succ =
      (rotZTransition (μ 0) (σ 0)).submatrix Fin.succ Fin.succ *
        ((rotYTransition (μ 1) (σ 1)).submatrix Fin.succ Fin.succ *
          (rotZTransition (μ 2) (σ 2)).submatrix Fin.succ Fin.succ) := by
    rw [u3TransitionMatrix_def, Matrix.mul_assoc, submatrix_succ_mul_of_zero_row_col
      (fun a h ↦ by simp [rotZTransition_zero_col, h]) (fun b h ↦ by
        rw [unit_mul_zero_row 0 (rotYTransition_zero_row _ _) (rotZTransition_zero_row _ _) b,
          ite_eq_right_iff.mpr fun hb ↦ absurd hb h]),
      submatrix_succ_mul_of_zero_row_col (fun a h ↦ by simp [rotYTransition_zero_col, h])
        (fun b h ↦ by simp [rotZTransition_zero_row, h])]
  rw [hsub, mul_transpose_assoc_conj, ← one_mul (Real.exp (-σ₀ ^ 2)), ← one_pow 2]
  exact posSemidef_sub_conj_of_posSemidef (Real.exp_nonneg _)
    (posSemidef_rot2_sub3 true hσ₀ (hσ 1) (hσ 2)) (by
      rw [one_pow, one_smul, Matrix.conjTranspose_eq_transpose_of_trivial,
        show (1 : Matrix (Fin 3) (Fin 3) ℝ) - (rotZTransition (μ 0) (σ 0)).submatrix Fin.succ
          Fin.succ * ((rotZTransition (μ 0) (σ 0)).submatrix Fin.succ Fin.succ)ᵀ =
          Matrix.diagonal ![0, 1 - Real.exp (-(σ 0) ^ 2), 1 - Real.exp (-(σ 0) ^ 2)] from by
            rw [rotZSub3_mul_transpose]; ext i j; fin_cases i <;> fin_cases j <;> simp,
        posSemidef_diagonal_iff]
      intro i; fin_cases i <;> simp [Real.exp_le_one_iff, neg_nonpos.mpr (sq_nonneg (σ 0))])

/-- Block-diagonal Loewner contraction bound for `u3TransitionMatrix`. -/
theorem posSemidef_diagonal_sub_u3TransitionMatrix_mul_transpose {μ σ : Fin 3 → ℝ} {σ₀ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hσ : ∀ k : Fin 3, σ₀ ≤ σ k) :
    (Matrix.diagonal ![1, Real.exp (-σ₀ ^ 2), Real.exp (-σ₀ ^ 2), Real.exp (-σ₀ ^ 2)] -
      u3TransitionMatrix μ σ * (u3TransitionMatrix μ σ)ᵀ).PosSemidef := by
  rw [← exp_half_sq]
  refine posSemidef_diagonal_sub_mul_transpose_of_block (u3TransitionMatrix_zero_row μ σ 0)
    (fun b hb ↦ by simp [u3TransitionMatrix_zero_row, hb])
    (fun a ha ↦ by simp [u3TransitionMatrix_zero_col, ha]) ?_
  rw [exp_half_sq]; exact posSemidef_u3TransitionMatrix_subblock_le hσ₀ hσ

/-! ### General Layered Entangling Circuit Infrastructure -/

/-- Bochner expectation of density matrices over a probability measure is a density matrix. -/
theorem isDensityMatrix_integral {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Matrix ι ι ℂ} (hM_int : Integrable M P) (hM_dm : ∀ ω, (M ω).IsDensityMatrix) :
    (∫ ω, M ω ∂P).IsDensityMatrix := by
  have hM_e := integrable_matrix_iff.mp hM_int
  refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
      ext i j; simp_rw [Matrix.conjTranspose_apply, matrix_integral_apply hM_e, RCLike.star_def,
        ← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
          congrFun (congrFun (hM_dm ω).isHermitian i) j))
    fun x ↦ ?_, by
      simp_rw [Matrix.trace, Matrix.diag_apply, matrix_integral_apply hM_e]
      rw [← integral_finsetSum _ fun i _ ↦ hM_e i i]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Matrix.trace] using (hM_dm ω).trace)).trans
        (by simp [integral_const, probReal_univ])⟩
  let qL : Matrix ι ι ℂ →L[ℝ] ℂ :=
    { toFun := fun A ↦ star x ⬝ᵥ A *ᵥ x,
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add],
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul],
      cont := by unfold dotProduct Matrix.mulVec; fun_prop }
  have hq : Integrable (fun ω ↦ qL (M ω)) P := qL.integrable_comp hM_int
  rw [show star x ⬝ᵥ (∫ ω, M ω ∂P) *ᵥ x = ∫ ω, qL (M ω) ∂P from
    (qL.integral_comp_comm hM_int).symm, Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [← RCLike.re_eq_complex_re, ← integral_re hq]
    exact integral_nonneg fun ω ↦
      (Complex.nonneg_iff.mp ((hM_dm ω).posSemidef.dotProduct_mulVec_nonneg x)).1
  · rw [← RCLike.im_eq_complex_im, ← integral_im hq, show (fun ω ↦ RCLike.im (qL (M ω))) =
      fun _ ↦ 0 from funext fun ω ↦ (Complex.nonneg_iff.mp
        ((hM_dm ω).posSemidef.dotProduct_mulVec_nonneg x)).2.symm, integral_zero]

/-- Real Pauli-basis coordinates of the $n$-qubit computational zero state `zeroState n`. -/
noncomputable def zeroStatePauliCoords (n : ℕ) : (Fin n → Fin 4) → ℝ :=
  fun α ↦ if ∀ j : Fin n, α j = 0 ∨ α j = 1 then ((2 : ℝ) ^ n)⁻¹ else 0
theorem zeroStatePauliCoords_def (n : ℕ) : zeroStatePauliCoords n =
    fun α ↦ if ∀ j : Fin n, α j = 0 ∨ α j = 1 then ((2 : ℝ) ^ n)⁻¹ else 0 := by rfl

theorem zeroState_eq_pauliExpand (n : ℕ) :
    zeroState n = pauliExpand (zeroStatePauliCoords n) := by
  have htr1 (a : Fin 4) :
      (singleZeroState * pauliBasis a).trace = if a = 0 ∨ a = 1 then 1 else 0 := by
    fin_cases a <;> simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, singleZeroState_apply]
  have hcoords : pauliCoords (zeroState n) = zeroStatePauliCoords n := by
    ext α; rw [pauliCoords_apply, zeroState_eq_piKronecker, pauliString_def,
      Matrix.piKronecker_mul, Matrix.trace_piKronecker]; simp_rw [htr1]
    by_cases h : ∀ j : Fin n, α j = 0 ∨ α j = 1; · simp [h, zeroStatePauliCoords_def]
    · obtain ⟨j, hj⟩ := not_forall.mp h; rw [zeroStatePauliCoords_def]; dsimp only
      rw [ite_eq_right_iff.mpr fun hh ↦ absurd hh h,
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]; simp
  rw [← hcoords]; exact isHermitian_eq_pauliExpand (isDensityMatrix_zeroState n).isHermitian

/-- Parallel single-qubit parameterized gate layer across $n$ qubits. -/
noncomputable def paramLayerUnitary {m n : ℕ}
    (G : (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (y : Fin n → Fin m → ℝ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := Matrix.piKronecker (fun j ↦ G (y j))

/-- Total $n$-qubit unitary of a depth-$D$ alternating parameterized-entangling circuit. -/
noncomputable def etgCircuitUnitary {m : ℕ} (G : (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) :
    (n D : ℕ) → (Fin n → Fin D → Fin m → ℝ) →
      (Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) →
      Matrix (QubitIndex n) (QubitIndex n) ℂ
  | _, 0, _, _ => 1 | _, 1, x, _ => paramLayerUnitary G (fun j ↦ x j 0)
  | n, D + 2, x, Etg => etgCircuitUnitary G n (D + 1) (fun j d ↦ x j d.succ)
      (fun i : Fin D ↦ Etg i.succ) * Etg (0 : Fin (D + 1)) * paramLayerUnitary G (fun j ↦ x j 0)

private lemma paramLayerUnitary_conjTranspose_mul_self {m n : ℕ}
    {G : (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℂ} (hG : ∀ v, (G v)ᴴ * G v = 1)
    (y : Fin n → Fin m → ℝ) : (paramLayerUnitary G y)ᴴ * paramLayerUnitary G y = 1 := by
  rw [paramLayerUnitary, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]; simp [hG]
private lemma continuous_paramLayerUnitary {m n : ℕ}
    {G : (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℂ} (hG : Continuous G) :
    Continuous (paramLayerUnitary G (n := n)) := continuous_matrix fun r c ↦ by
  simp_rw [paramLayerUnitary, Matrix.piKronecker_apply]
  exact continuous_finsetProd Finset.univ fun j _ ↦ (hG.matrix_elem _ _).comp (continuous_apply j)
/-- Total unitary `etgCircuitUnitary` is left-unitary whenever all entangling layers are. -/
theorem etgCircuitUnitary_conjTranspose_mul_self {m : ℕ}
    {G : (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℂ} (hG : ∀ v, (G v)ᴴ * G v = 1) :
    ∀ (n D : ℕ) (x : Fin n → Fin D → Fin m → ℝ)
      (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ), (∀ i, (Etg i)ᴴ * Etg i = 1) →
      (etgCircuitUnitary G n D x Etg)ᴴ * etgCircuitUnitary G n D x Etg = 1
  | _, 0, _, _, _ => by simp [etgCircuitUnitary]
  | _, 1, _, _, _ => by simp [etgCircuitUnitary, paramLayerUnitary_conjTranspose_mul_self hG]
  | n, D + 2, x, Etg, hEtg => by
    have hih := etgCircuitUnitary_conjTranspose_mul_self hG n (D + 1)
      (fun j d ↦ x j d.succ) (fun i : Fin D ↦ Etg i.succ) (fun i : Fin D ↦ hEtg i.succ)
    simp only [etgCircuitUnitary, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (etgCircuitUnitary G n (D + 1) _ _)ᴴ, hih, Matrix.one_mul,
      ← Matrix.mul_assoc (Etg (0 : Fin (D + 1)))ᴴ, hEtg _, Matrix.one_mul,
      paramLayerUnitary_conjTranspose_mul_self hG]
private lemma continuous_etgCircuitUnitary {m : ℕ}
    {G : (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℂ} (hG : Continuous G) :
    ∀ (n D : ℕ) (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ),
      Continuous (fun x : Fin n → Fin D → Fin m → ℝ ↦ etgCircuitUnitary G n D x Etg)
  | _, 0, _ => by simp [etgCircuitUnitary, continuous_const]
  | _, 1, _ => (continuous_paramLayerUnitary hG).comp (by fun_prop)
  | n, D + 2, Etg => (((continuous_etgCircuitUnitary hG n (D + 1) _).comp
      (by fun_prop)).matrix_mul continuous_const).matrix_mul
      ((continuous_paramLayerUnitary hG).comp (by fun_prop))
private lemma norm_evolveState_entry_le_of_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U ρ : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) {C : ℝ} (hC : ∀ a b, ‖ρ a b‖ ≤ C) (r c : ι) :
    ‖evolveState U ρ r c‖ ≤ (Fintype.card ι : ℝ) ^ 2 * max C 0 := by
  have h1 := norm_mul_entry_le zero_le_one (fun r k ↦ norm_apply_le_one_of_conjTranspose_mul_self
    hU r k) (fun k c ↦ (hC k c).trans (le_max_left C 0))
  have h2 := norm_mul_entry_le (B := Uᴴ) (by positivity) h1 fun r' c' ↦ by
    rw [Matrix.conjTranspose_apply, norm_star]
    exact norm_apply_le_one_of_conjTranspose_mul_self hU _ _
  rw [evolveState_apply]; exact (h2 r c).trans_eq (by ring)
private lemma norm_evolveState_zeroState_entry_le_one {n : ℕ}
    {U : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hU : Uᴴ * U = 1) (r c : QubitIndex n) :
    ‖evolveState U (zeroState n) r c‖ ≤ 1 := by
  let z0 : QubitIndex n := fun _ ↦ 0
  have heq : evolveState U (zeroState n) r c = U r z0 * star (U c z0) := by
    rw [evolveState_apply, Matrix.mul_apply, Fintype.sum_eq_single z0]
    · rw [Matrix.mul_apply, Fintype.sum_eq_single z0]
      exacts [by simp [zeroState_apply, z0], fun k hk ↦ by simp [zeroState_apply, z0, hk]]
    · exact fun b hb ↦ by
        rw [Matrix.mul_apply, Finset.sum_eq_zero fun _ _ ↦ by simp [zeroState_apply, z0, hb],
          zero_mul]
  rw [heq, norm_mul, norm_star]; exact (mul_le_mul (norm_apply_le_one_of_conjTranspose_mul_self
    hU r z0) (norm_apply_le_one_of_conjTranspose_mul_self hU c z0) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul _)
private lemma integral_evolveState_paramLayer_eq {m n : ℕ}
    (G : (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (T : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hG_cont : Continuous G) (hG_unit : ∀ v, (G v)ᴴ * G v = 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Fin n × Fin m → Ω → ℝ} {μ σ : Fin n → Fin m → ℝ}
    (hX_indep : iIndepFun X P) (hmX : ∀ p, AEMeasurable (X p) P)
    (hT_int : ∀ j a b, ∫ ω, pauliTransition1 (G (fun k ↦ X (j, k) ω)) a b ∂P = T (μ j) (σ j) a b)
    (π₀ : (Fin n → Fin 4) → ℝ) :
    ∫ ω, evolveState (paramLayerUnitary G (fun j k ↦ X (j, k) ω)) (pauliExpand π₀) ∂P =
      pauliExpand (vecMul π₀ (Matrix.piKronecker (fun j ↦ T (μ j) (σ j)))) := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  simp only [evolveState_pauliExpand]
  have hpt (v : Fin n → Fin m → ℝ) (α β : Fin n → Fin 4) : pauliTransition
      (paramLayerUnitary G v) α β = ∏ j : Fin n, pauliTransition1 (G (v j)) (α j) (β j) := by
    rw [show paramLayerUnitary G v = Matrix.piKronecker (fun j ↦ G (v j)) from rfl,
      pauliTransition_piKronecker, Matrix.piKronecker_apply]
  have abs16 (v : Fin m → ℝ) a b : |pauliTransition1 (G v) a b| ≤ 16 := by
    have hPb (p : Fin 4) r c : ‖pauliBasis p r c‖ ≤ 1 := by
      fin_cases p <;> fin_cases r <;> fin_cases c <;> simp
    have hev k i : ‖(G v * pauliBasis a * (G v)ᴴ) k i‖ ≤ 4 := by simpa [evolveState_def] using
      (norm_evolveState_entry_le_of_bound (hG_unit v) (hPb a) k i).trans_eq (by norm_num)
    have htr : |(G v * pauliBasis a * (G v)ᴴ * pauliBasis b).trace.re| ≤ 16 := by
      rw [Matrix.trace, Complex.re_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
        (g := fun _ : Fin 2 ↦ (8 : ℝ)) fun i _ ↦ (Complex.abs_re_le_norm _).trans <|
        (norm_mul_entry_le (by norm_num) hev (hPb b) i i).trans_eq (by norm_num)).trans_eq
        (by norm_num)
    rw [pauliTransition1_apply, abs_mul, abs_of_nonneg (by positivity)]; linarith
  have hprod_int (α β : Fin n → Fin 4) : Integrable (fun ω ↦
      ∏ j : Fin n, pauliTransition1 (G (fun k ↦ X (j, k) ω)) (α j) (β j)) P :=
    Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
      ((continuous_pauliTransition1_entry hG_cont (α j) (β j)).aemeasurable.comp_aemeasurable
        (AEMeasurable.of_eval fun k ↦ hmX (j, k))).aestronglyMeasurable) ((16 : ℝ) ^ n)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
          abs16 _ (α j) (β j)).trans_eq (by simp))
  have hexp_int (π' : Ω → (Fin n → Fin 4) → ℝ) (hπ' : ∀ β, Integrable (fun ω ↦ π' ω β) P) :
      ∫ ω, pauliExpand (π' ω) ∂P = pauliExpand (fun β ↦ ∫ ω, π' ω β ∂P) := by
    simp_rw [pauliExpand_def, show ∀ (c : ℝ) (M : Matrix (QubitIndex n) (QubitIndex n) ℂ),
        (c : ℂ) • M = c • M from fun c M ↦ (RCLike.real_smul_eq_coe_smul (K := ℂ) c M).symm,
      integral_finsetSum Finset.univ fun β _ ↦ (hπ' β).smul_const (pauliString β)]
    exact Finset.sum_congr rfl fun β _ ↦ integral_smul_const _ (pauliString β)
  rw [hexp_int _ fun β ↦ by
      simp_rw [hpt]; exact integrable_finsetSum _ fun α _ ↦ (hprod_int α β).const_mul _]
  congr 1; ext β; simp_rw [hpt]
  rw [integral_finsetSum _ fun α _ ↦ (hprod_int α β).const_mul _, vecMul, dotProduct]
  simp_rw [integral_const_mul]; refine Finset.sum_congr rfl fun α _ ↦ congrArg (π₀ α * ·) ?_
  rw [integral_finset_prod_of_iIndepFun_real (hX_indep.precomp fun p₁ p₂ h ↦ by
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at h ⊢; exact h)
    hmX (fun j v ↦ pauliTransition1 (G v) (α j) (β j))
    (fun j ↦ continuous_pauliTransition1_entry hG_cont (α j) (β j)) Finset.univ,
    Matrix.piKronecker_apply]
  exact Finset.prod_congr rfl fun j _ ↦ hT_int j (α j) (β j)
/-- Bochner expectation of an alternating `etgCircuitUnitary` evolution under independent inputs. -/
theorem integral_evolveState_etgCircuitUnitary_eq {m : ℕ}
    (G : (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (T : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hG_cont : Continuous G) (hG_unit : ∀ v, (G v)ᴴ * G v = 1) {n : ℕ} (D : ℕ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Fin n × Fin D × Fin m → Ω → ℝ} {μ σ : Fin n → Fin D → Fin m → ℝ}
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ)
    (hX_indep : iIndepFun X P) (hmX : ∀ p, AEMeasurable (X p) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    (hT_int : ∀ j d a b, ∫ ω, pauliTransition1 (G (fun k ↦ X (j, d, k) ω)) a b ∂P =
      T (μ j d) (σ j d) a b) (π₀ : (Fin n → Fin 4) → ℝ) :
    ∫ ω, evolveState (etgCircuitUnitary G n D (fun j d k ↦ X (j, d, k) ω) Etg)
      (pauliExpand π₀) ∂P = pauliExpand (vecMul π₀ (alternatingChain D
        (fun d ↦ Matrix.piKronecker (fun j ↦ T (μ j d) (σ j d)))
        (fun i ↦ pauliTransition (Etg i)))) := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  induction D generalizing π₀ with
  | zero => simp [etgCircuitUnitary, evolveState_def, integral_const, probReal_univ]
  | succ D ih => cases D with
    | zero =>
      rw [alternatingChain_one]; exact integral_evolveState_paramLayer_eq G T hG_cont hG_unit
        (hX_indep.precomp fun p₁ p₂ h ↦ by
          cases p₁; cases p₂; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩)
        (fun p ↦ hmX (p.1, 0, p.2)) (fun j a b ↦ hT_int j 0 a b) π₀
    | succ D' =>
      let E0 := Etg (0 : Fin (D' + 1)); let Etg' : Fin D' → _ := fun i ↦ Etg i.succ
      let fTail (y : Fin n × Fin (D' + 1) × Fin m → ℝ) :=
        etgCircuitUnitary G n (D' + 1) (fun j d k ↦ y (j, d, k)) Etg' * E0
      let fM0 (y : Fin n × Fin m → ℝ) :=
        evolveState (paramLayerUnitary G (fun j k ↦ y (j, k))) (pauliExpand π₀)
      have hL : Continuous fun y : Fin n × Fin m → ℝ ↦ paramLayerUnitary G (fun j k ↦ y (j, k)) :=
        (continuous_paramLayerUnitary hG_cont).comp (by fun_prop)
      have hM0_c : Continuous fM0 := by simpa only [fM0, evolveState_def] using
        (hL.matrix_mul continuous_const).matrix_mul hL.matrix_conjTranspose
      have hfTail_c : Continuous fTail :=
        ((continuous_etgCircuitUnitary hG_cont n (D' + 1) Etg').comp (by fun_prop)).matrix_mul
          continuous_const
      let C₀ : ℝ := ∑ r : QubitIndex n, ∑ c : QubitIndex n, ‖pauliExpand π₀ r c‖
      have h0_b ω r c : ‖fM0 (fun q ↦ X (q.1, 0, q.2) ω) r c‖ ≤
          (Fintype.card (QubitIndex n) : ℝ) ^ 2 * max C₀ 0 :=
        norm_evolveState_entry_le_of_bound (paramLayerUnitary_conjTranspose_mul_self hG_unit _)
          (fun r' c' ↦ (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ c')).trans
            (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ r'))) r c
      let pTail : Ω → Fin n × Fin (D' + 1) × Fin m → ℝ := fun ω p ↦ X (p.1, p.2.1.succ, p.2.2) ω
      let pHead : Ω → Fin n × Fin m → ℝ := fun ω q ↦ X (q.1, 0, q.2) ω
      have hmTail : AEMeasurable pTail P := aemeasurable_pi_iff.mpr fun p ↦ hmX _
      have hmHead : AEMeasurable pHead P := aemeasurable_pi_iff.mpr fun q ↦ hmX _
      rw [show (fun ω ↦ evolveState (etgCircuitUnitary G n (D' + 2)
            (fun j d k ↦ X (j, d, k) ω) Etg) (pauliExpand π₀)) =
          fun ω ↦ evolveState (fTail (pTail ω)) (fM0 (pHead ω)) from funext fun _ ↦ by
            rw [etgCircuitUnitary]
            simp only [fTail, fM0, E0, Etg', pTail, pHead, evolveState_def,
              Matrix.conjTranspose_mul, Matrix.mul_assoc],
        integral_evolveState_of_indepFun_unitary (indepFun_comp_of_disjoint hX_indep hmX
          (e₁ := fun p : Fin n × Fin (D' + 1) × Fin m ↦ (p.1, p.2.1.succ, p.2.2))
          (e₂ := fun q : Fin n × Fin m ↦ (q.1, 0, q.2))
          (fun p _ h ↦ Fin.succ_ne_zero p.2.1 (congrArg (fun x ↦ x.2.1) h))
          hfTail_c.measurable hM0_c.measurable)
        (hfTail_c.aemeasurable.comp_aemeasurable hmTail)
        (hM0_c.aemeasurable.comp_aemeasurable hmHead)
        (fun ω ↦ by
          simp only [fTail, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (etgCircuitUnitary _ _ _ _ _)ᴴ,
            etgCircuitUnitary_conjTranspose_mul_self hG_unit n (D' + 1) _ Etg' fun i ↦
              hEtg i.succ, Matrix.one_mul, hEtg (0 : Fin (D' + 1))])
        ⟨_, fun ω r c ↦ h0_b ω r c⟩]
      have hM0_int : (∫ ω', fM0 (fun b ↦ X (b.1, 0, b.2) ω') ∂P) = pauliExpand (vecMul π₀
          (Matrix.piKronecker fun j ↦ T (μ j 0) (σ j 0))) :=
        integral_evolveState_paramLayer_eq G T hG_cont hG_unit (hX_indep.precomp fun p₁ p₂ h ↦
          by cases p₁; cases p₂; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩)
          (fun p ↦ hmX (p.1, 0, p.2)) (fun j a b ↦ hT_int j 0 a b) π₀
      rw [hM0_int]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans
        ((ih Etg' (hX_indep.precomp fun p₁ p₂ h ↦ by
            rcases p₁ with ⟨_, _, _⟩; rcases p₂ with ⟨_, _, _⟩
            simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, Fin.succ_inj.mp h.2.1, h.2.2⟩)
          (fun p ↦ hmX (p.1, p.2.1.succ, p.2.2)) (fun i : Fin D' ↦ hEtg i.succ)
          (fun j d a b ↦ hT_int j d.succ a b) (vecMul (vecMul π₀
            (Matrix.piKronecker fun j ↦ T (μ j 0) (σ j 0))) (pauliTransition E0))).trans ?_)
      · have h1 : evolveState (fTail (pTail ω)) (pauliExpand (vecMul π₀
            (Matrix.piKronecker fun j ↦ T (μ j 0) (σ j 0)))) =
            evolveState (etgCircuitUnitary G n (D' + 1) (fun j d k ↦ X (j, d.succ, k) ω) Etg')
              (evolveState E0 (pauliExpand (vecMul π₀
                (Matrix.piKronecker fun j ↦ T (μ j 0) (σ j 0))))) := by
          simp only [fTail, pTail, evolveState_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [h1, evolveState_pauliExpand]; rfl
      · rw [alternatingChain_succ_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
private lemma piKronecker_zero_row_col {n : ℕ} {M : Fin n → Matrix (Fin 4) (Fin 4) ℝ}
    (hMr : ∀ j b, M j 0 b = if b = 0 then 1 else 0)
    (hMc : ∀ j a, M j a 0 = if a = 0 then 1 else 0) :
    (∀ β, Matrix.piKronecker M (pauliZero n) β = if β = pauliZero n then 1 else 0) ∧
    (∀ α, Matrix.piKronecker M α (pauliZero n) = if α = pauliZero n then 1 else 0) := by
  refine ⟨fun β ↦ ?_, fun α ↦ ?_⟩ <;> rw [Matrix.piKronecker_apply] <;>
    [by_cases h : β = pauliZero n; by_cases h : α = pauliZero n]
  · subst h; simp [hMr]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h; simp only [pauliZero_apply] at hj
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hMr j (β j), hj])
  · subst h; simp [hMc]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h; simp only [pauliZero_apply] at hj
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hMc j (α j), hj])
private lemma alternatingChain_zero_row_col {n : ℕ} :
    ∀ (D : ℕ) (T : Fin D → Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℝ)
      (E : Fin (D - 1) → Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℝ),
      (∀ d β, T d (pauliZero n) β = if β = pauliZero n then 1 else 0) →
      (∀ d α, T d α (pauliZero n) = if α = pauliZero n then 1 else 0) →
      (∀ i β, E i (pauliZero n) β = if β = pauliZero n then 1 else 0) →
      (∀ i α, E i α (pauliZero n) = if α = pauliZero n then 1 else 0) →
      (∀ β, alternatingChain D T E (pauliZero n) β = if β = pauliZero n then 1 else 0) ∧
      (∀ α, alternatingChain D T E α (pauliZero n) = if α = pauliZero n then 1 else 0) ∧
      tracelessSubmatrix (alternatingChain D T E) = alternatingChain D
        (fun d ↦ tracelessSubmatrix (T d)) (fun i ↦ tracelessSubmatrix (E i))
  | 0, _, _, _, _, _, _ => ⟨fun _ ↦ by simp [Matrix.one_apply, eq_comm],
      fun _ ↦ by simp [Matrix.one_apply], by simp⟩
  | 1, T, _, hTr, hTc, _, _ => ⟨fun _ ↦ by simp [alternatingChain_one, hTr 0],
      fun _ ↦ by simp [alternatingChain_one, hTc 0], by simp [alternatingChain_one]⟩
  | D + 2, T, E, hTr, hTc, hEr, hEc => by
    have hih := alternatingChain_zero_row_col (D + 1) (fun d ↦ T d.succ) (fun i ↦ E i.succ)
      (fun d ↦ hTr d.succ) (fun d ↦ hTc d.succ) (fun i ↦ hEr i.succ) (fun i ↦ hEc i.succ)
    have hEM_r := unit_mul_zero_row (pauliZero n) (hEr (0 : Fin (D + 1))) hih.1
    refine ⟨fun β ↦ ?_, fun α ↦ ?_, ?_⟩
    · rw [alternatingChain_succ_succ, Matrix.mul_assoc]; exact unit_mul_zero_row _ (hTr 0) hEM_r β
    · rw [alternatingChain_succ_succ, Matrix.mul_assoc]
      exact unit_mul_zero_col _ (hTc 0) (unit_mul_zero_col _ (hEc (0 : Fin (D + 1))) hih.2.1) α
    · have h1 := tracelessSubmatrix_mul_of_zero_row_col (T 0)
        (E (0 : Fin (D + 1)) * alternatingChain (D + 1) (fun d ↦ T d.succ) (fun i ↦ E i.succ))
        (fun α hα ↦ by rw [hTc 0 α, ite_eq_right_iff.mpr fun h ↦ absurd h hα])
        (fun β hβ ↦ by rw [hEM_r β, ite_eq_right_iff.mpr fun h ↦ absurd h hβ])
      have h2 := tracelessSubmatrix_mul_of_zero_row_col (E (0 : Fin (D + 1)))
        (alternatingChain (D + 1) (fun d ↦ T d.succ) (fun i ↦ E i.succ))
        (fun α hα ↦ by rw [hEc (0 : Fin (D + 1)) α, ite_eq_right_iff.mpr fun h ↦ absurd h hα])
        (fun β hβ ↦ by rw [hih.1 β, ite_eq_right_iff.mpr fun h ↦ absurd h hβ])
      rw [alternatingChain_succ_succ, Matrix.mul_assoc, h1, h2, hih.2.2, ← Matrix.mul_assoc]
      exact (alternatingChain_succ_succ (fun d ↦ tracelessSubmatrix (T d))
        (fun i : Fin (D + 1) ↦ tracelessSubmatrix (E i))).symm
/-- Purity bound for an alternating Kronecker–entangling chain from a traceless Loewner bound. -/
theorem trace_sq_le_of_piKronecker_chain {n D : ℕ}
    (T₁ : Fin n → Fin D → Matrix (Fin 4) (Fin 4) ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ)
    (hT1_r : ∀ j d b, T₁ j d 0 b = if b = 0 then 1 else 0)
    (hT1_c : ∀ j d a, T₁ j d a 0 = if a = 0 then 1 else 0) (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    {rBound : ℝ} (hchain : let M := alternatingChain D (fun d ↦ tracelessSubmatrix
        (Matrix.piKronecker fun j ↦ T₁ j d)) (fun i ↦ tracelessSubmatrix
        (pauliTransition (Etg i)))
      (rBound • (1 : Matrix (TracelessPauli n) (TracelessPauli n) ℝ) - M * Mᵀ).PosSemidef) :
    let π := vecMul (zeroStatePauliCoords n) (alternatingChain D
      (fun d ↦ Matrix.piKronecker (fun j ↦ T₁ j d)) (fun i ↦ pauliTransition (Etg i)))
    π (pauliZero n) = ((2 : ℝ) ^ n)⁻¹ ∧ ((pauliExpand π * pauliExpand π).trace).re ≤
      (1 + ((2 : ℝ) ^ n - 1) * rBound) / (2 : ℝ) ^ n := by
  intro π; have hM := alternatingChain_zero_row_col D (fun d ↦ Matrix.piKronecker (T₁ · d))
    (fun i ↦ pauliTransition (Etg i))
    (fun d ↦ (piKronecker_zero_row_col (hT1_r · d) (hT1_c · d)).1)
    (fun d ↦ (piKronecker_zero_row_col (hT1_r · d) (hT1_c · d)).2)
    (fun i ↦ pauliTransition_zero_left ((mul_conjTranspose_eq_one_iff _).mpr (hEtg i)))
    (fun i ↦ pauliTransition_zero_right (hEtg i))
  let M := alternatingChain D (fun d ↦ Matrix.piKronecker (T₁ · d)) (pauliTransition <| Etg ·)
  let ℳ := tracelessSubmatrix M; let v₀ : TracelessPauli n → ℝ := (zeroStatePauliCoords n ·.1)
  have hπ0 : π (pauliZero n) = ((2 : ℝ) ^ n)⁻¹ := by
    change vecMul (zeroStatePauliCoords n) M (pauliZero n) = _
    rw [vecMul, dotProduct, Fintype.sum_eq_single (pauliZero n)]
    exacts [by simp [zeroStatePauliCoords_def, M, hM.1 (pauliZero n)],
      fun α hα ↦ by simp [M, hM.2.1 α, hα]]
  refine ⟨hπ0, ?_⟩
  have herase (f : (Fin n → Fin 4) → ℝ) :
      ∑ α ∈ Finset.univ.erase (pauliZero n), f α = ∑ α : TracelessPauli n, f α.1 :=
    Finset.sum_subtype (Finset.univ.erase (pauliZero n)) (fun _ ↦ by simp) f
  have hπ_sub (β : TracelessPauli n) : π β.1 = (ℳᵀ *ᵥ v₀) β := by
    change vecMul (zeroStatePauliCoords n) M β.1 = ∑ α : TracelessPauli n, ℳ α β * v₀ α
    rw [vecMul, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ (pauliZero n)),
      show M (pauliZero n) β.1 = 0 by simpa [M, β.2] using hM.1 β.1, mul_zero, zero_add, herase]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [ℳ, v₀, mul_comm]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hsum_split : ∑ α : Fin n → Fin 4, (π α) ^ 2 = ((4 : ℝ) ^ n)⁻¹ + v₀ ⬝ᵥ (ℳ * ℳᵀ) *ᵥ v₀ := by
    rw [← dotProduct_transpose_mulVec_self ℳ v₀,
      ← Finset.add_sum_erase Finset.univ (fun α ↦ (π α) ^ 2) (Finset.mem_univ (pauliZero n)),
      hπ0, inv_pow, sq, ← h4, herase (fun α ↦ (π α) ^ 2)]
    congr 1; rw [dotProduct]; exact Finset.sum_congr rfl fun β _ ↦ by rw [hπ_sub β, sq]
  have hv0 : v₀ ⬝ᵥ v₀ = ((2 : ℝ) ^ n - 1) / (4 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hfull : (2 : ℝ) ^ n * ∑ α : Fin n → Fin 4, (zeroStatePauliCoords n α) ^ 2 = 1 := by
      rw [← trace_pauliExpand_sq, ← zeroState_eq_pauliExpand,
        show zeroState n * zeroState n = zeroState n by
          rw [zeroState_eq_piKronecker, Matrix.piKronecker_mul]; simp [singleZeroState_mul_self],
        (isDensityMatrix_zeroState n).trace, Complex.one_re]
    have hinv := mul_left_cancel₀ h2 (hfull.trans (mul_inv_cancel₀ h2).symm)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (pauliZero n)), herase,
      show (zeroStatePauliCoords n (pauliZero n)) ^ 2 = ((4 : ℝ) ^ n)⁻¹ by
        simp [zeroStatePauliCoords_def, h4, sq]] at hinv
    simpa [v₀, dotProduct, sq] using show ∑ α : TracelessPauli n,
        (zeroStatePauliCoords n α.1) ^ 2 = ((2 : ℝ) ^ n - 1) / (4 : ℝ) ^ n by
      linarith [show ((2 : ℝ) ^ n)⁻¹ - ((4 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ n - 1) / (4 : ℝ) ^ n by
        rw [h4]; field_simp]
  have hgram : v₀ ⬝ᵥ (ℳ * ℳᵀ) *ᵥ v₀ ≤ rBound * (((2 : ℝ) ^ n - 1) / (4 : ℝ) ^ n) := by
    have hq := hchain.dotProduct_mulVec_nonneg v₀; rw [← hM.2.2] at hq
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, hv0] using hq
  rw [trace_pauliExpand_sq, hsum_split]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hgram _) (by positivity)).trans_eq ?_
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [h4]; field_simp
/-- Petz–Rényi divergence bound against `maxMixedState n` from normalized purity bound. -/
theorem petzRenyiD2_le_of_trace_sq_le {n : ℕ} {π : (Fin n → Fin 4) → ℝ}
    (hπ0 : π (pauliZero n) = ((2 : ℝ) ^ n)⁻¹) {B : ℝ}
    (htr : ((pauliExpand π * pauliExpand π).trace).re ≤ (1 + B) / (2 : ℝ) ^ n) :
    petzRenyiD2 (pauliExpand π) (maxMixedState n) ≤ log2 (1 + B) := by
  rw [petzRenyiD2_maxMixedState]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hle := Finset.single_le_sum (f := fun α ↦ (π α) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (pauliZero n))
  rw [hπ0, inv_pow, sq, ← h4] at hle; have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  refine log2_le_log2 (by
      rw [trace_pauliExpand_sq, ← mul_assoc, ← h4]
      linarith [mul_le_mul_of_nonneg_left hle h4pos.le, mul_inv_cancel₀ h4pos.ne'])
    ((mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq
      (by field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]))
/-! ### General $U3$-Etg Circuit and Data Encoding Concentration -/
/-- Single depth layer of parallel $U3$ gates across $n$ qubits. -/
noncomputable def u3LayerUnitary {n : ℕ} (y : Fin n → Fin 3 → ℝ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  Matrix.piKronecker (fun j ↦ gateU3 (y j 0) (y j 1) (y j 2))
theorem u3LayerUnitary_def {n : ℕ} (y : Fin n → Fin 3 → ℝ) : u3LayerUnitary y =
    Matrix.piKronecker (fun j ↦ gateU3 (y j 0) (y j 1) (y j 2)) := by rfl
@[simp, grind =] theorem u3LayerUnitary_conjTranspose_mul_self {n : ℕ} (y : Fin n → Fin 3 → ℝ) :
    (u3LayerUnitary y)ᴴ * u3LayerUnitary y = 1 :=
  paramLayerUnitary_conjTranspose_mul_self (fun v ↦ conjTranspose_mul_gateU3 (v 0) (v 1) (v 2)) y
@[simp, grind =] theorem u3LayerUnitary_mul_conjTranspose {n : ℕ} (y : Fin n → Fin 3 → ℝ) :
    u3LayerUnitary y * (u3LayerUnitary y)ᴴ = 1 :=
  (mul_conjTranspose_eq_one_iff _).mpr (u3LayerUnitary_conjTranspose_mul_self y)

/-- Total $n$-qubit unitary of a depth-$D$ alternating $U3$-Etg encoding circuit. -/
noncomputable def u3EtgUnitary : (n D : ℕ) → (Fin n → Fin D → Fin 3 → ℝ) →
    (Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) →
    Matrix (QubitIndex n) (QubitIndex n) ℂ
  | _, 0, _, _ => 1 | _, 1, x, _ => u3LayerUnitary (fun j ↦ x j 0)
  | n, D + 2, x, Etg => u3EtgUnitary n (D + 1) (fun j d ↦ x j d.succ)
      (fun i : Fin D ↦ Etg i.succ) * Etg (0 : Fin (D + 1)) * u3LayerUnitary (fun j ↦ x j 0)
theorem u3EtgUnitary_zero (n : ℕ) (x : Fin n → Fin 0 → Fin 3 → ℝ)
    (Etg : Fin 0 → Matrix (QubitIndex n) (QubitIndex n) ℂ) : u3EtgUnitary n 0 x Etg = 1 := by rfl
theorem u3EtgUnitary_one (n : ℕ) (x : Fin n → Fin 1 → Fin 3 → ℝ)
    (Etg : Fin 0 → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    u3EtgUnitary n 1 x Etg = u3LayerUnitary (fun j ↦ x j 0) := by rfl
theorem u3EtgUnitary_succ_succ (n D : ℕ) (x : Fin n → Fin (D + 2) → Fin 3 → ℝ)
    (Etg : Fin (D + 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) : u3EtgUnitary n (D + 2) x Etg =
    u3EtgUnitary n (D + 1) (fun j d ↦ x j d.succ) (fun i : Fin D ↦ Etg i.succ) *
      Etg (0 : Fin (D + 1)) * u3LayerUnitary (fun j ↦ x j 0) := by rfl

private lemma u3EtgUnitary_eq_etgCircuitUnitary (n : ℕ) : ∀ (D : ℕ)
    (x : Fin n → Fin D → Fin 3 → ℝ) (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ),
    u3EtgUnitary n D x Etg = etgCircuitUnitary (fun v ↦ gateU3 (v 0) (v 1) (v 2)) n D x Etg
  | 0, _, _ | 1, _, _ => rfl
  | D + 2, _, _ => by
    rw [u3EtgUnitary_succ_succ, etgCircuitUnitary, u3EtgUnitary_eq_etgCircuitUnitary n (D + 1)]
    rfl

/-- Unitarity of `u3EtgUnitary` when all entangling layers satisfy `(Etg i)ᴴ * Etg i = 1`. -/
theorem u3EtgUnitary_conjTranspose_mul_self {n D : ℕ} (x : Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) : (u3EtgUnitary n D x Etg)ᴴ * u3EtgUnitary n D x Etg = 1 :=
  by rw [u3EtgUnitary_eq_etgCircuitUnitary]
     exact etgCircuitUnitary_conjTranspose_mul_self
       (fun v ↦ conjTranspose_mul_gateU3 (v 0) (v 1) (v 2)) n D x Etg hEtg

/-- Right-unitarity of `u3EtgUnitary` when entangling layers satisfy `(Etg i)ᴴ * Etg i = 1`. -/
theorem u3EtgUnitary_mul_conjTranspose {n D : ℕ} (x : Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) : u3EtgUnitary n D x Etg * (u3EtgUnitary n D x Etg)ᴴ = 1 :=
  (mul_conjTranspose_eq_one_iff _).mpr (u3EtgUnitary_conjTranspose_mul_self x hEtg)

/-- Pure state encoded by a depth-$D$ $U3$-Etg circuit on $|0\rangle^{\otimes n}$. -/
noncomputable def u3EtgEncodedState {n D : ℕ} (x : Fin n → Fin D → Fin 3 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := evolveState (u3EtgUnitary n D x Etg) (zeroState n)
theorem u3EtgEncodedState_def {n D : ℕ} (x : Fin n → Fin D → Fin 3 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    u3EtgEncodedState x Etg = evolveState (u3EtgUnitary n D x Etg) (zeroState n) := by rfl

/-- `u3EtgEncodedState` is a valid quantum density matrix when all `Etg i` are unitary. -/
theorem isDensityMatrix_u3EtgEncodedState {n D : ℕ} (x : Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) : (u3EtgEncodedState x Etg).IsDensityMatrix :=
  isDensityMatrix_evolveState (u3EtgUnitary_conjTranspose_mul_self x hEtg)
    (isDensityMatrix_zeroState n)

private lemma continuous_gateU3 : Continuous (fun v : Fin 3 → ℝ ↦ gateU3 (v 0) (v 1) (v 2)) := by
  rw [show (fun v : Fin 3 → ℝ ↦ gateU3 (v 0) (v 1) (v 2)) =
      fun v ↦ rotZ (v 2) * rotY (v 1) * rotZ (v 0) from funext fun v ↦ gateU3_def _ _ _]
  exact ((continuous_rotZ.comp (continuous_apply 2)).matrix_mul
    (continuous_rotY.comp (continuous_apply 1))).matrix_mul
    (continuous_rotZ.comp (continuous_apply 0))

/-- Each entry of `u3EtgEncodedState` depends continuously on the encoding parameters. -/
theorem continuous_u3EtgEncodedState_entry {n D : ℕ}
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) (r c : QubitIndex n) :
    Continuous (fun x : Fin n → Fin D → Fin 3 → ℝ ↦ u3EtgEncodedState x Etg r c) := by
  have hc : Continuous fun x : Fin n → Fin D → Fin 3 → ℝ ↦ u3EtgEncodedState x Etg := by
    simp_rw [u3EtgEncodedState_def, u3EtgUnitary_eq_etgCircuitUnitary, evolveState_def]
    have hU := continuous_etgCircuitUnitary continuous_gateU3 n D Etg
    exact (hU.matrix_mul continuous_const).matrix_mul hU.matrix_conjTranspose
  exact hc.matrix_elem r c

/-- Every entry of `u3EtgEncodedState` has norm at most one when all `Etg i` are unitary. -/
theorem norm_u3EtgEncodedState_entry_le_one {n D : ℕ} (x : Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) (r c : QubitIndex n) :
    ‖u3EtgEncodedState x Etg r c‖ ≤ 1 :=
  norm_evolveState_zeroState_entry_le_one (u3EtgUnitary_conjTranspose_mul_self x hEtg) r c

/-- The random matrix `u3EtgEncodedState` is Bochner integrable on any finite measure space. -/
theorem integrable_u3EtgEncodedState {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {n D : ℕ} {X : Fin n × Fin D × Fin 3 → Ω → ℝ}
    (hX : ∀ p, AEMeasurable (X p) P) {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) :
    Integrable (fun ω ↦ u3EtgEncodedState (fun j d k ↦ X (j, d, k) ω) Etg) P :=
  integrable_matrix_of_norm_bound (aemeasurable_matrix_iff.mpr fun r c ↦
      (continuous_u3EtgEncodedState_entry Etg r c).aemeasurable.comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_pi_iff.mpr fun d ↦
          aemeasurable_pi_iff.mpr fun k ↦ hX (j, d, k)))
    fun _ r c ↦ norm_u3EtgEncodedState_entry_le_one _ hEtg r c

/-- Expected $n$-qubit density matrix of a depth-$D$ $U3$-Etg circuit via Pauli expansion. -/
noncomputable def expectedU3EtgState (n D : ℕ) (μ σ : Fin n → Fin D → Fin 3 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  pauliExpand (vecMul (zeroStatePauliCoords n) (alternatingChain D
    (fun d ↦ Matrix.piKronecker (fun j ↦ u3TransitionMatrix (μ j d) (σ j d)))
    (fun i ↦ pauliTransition (Etg i))))
theorem expectedU3EtgState_def (n D : ℕ) (μ σ : Fin n → Fin D → Fin 3 → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    expectedU3EtgState n D μ σ Etg = pauliExpand (vecMul (zeroStatePauliCoords n)
      (alternatingChain D (fun d ↦ Matrix.piKronecker
          (fun j ↦ u3TransitionMatrix (μ j d) (σ j d))) (fun i ↦ pauliTransition (Etg i)))) :=
  by rfl

/-- Bochner expectation of `u3EtgEncodedState` under independent Gaussian inputs equals
`expectedU3EtgState`. -/
theorem integral_u3EtgEncodedState_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n D : ℕ} {X : Fin n × Fin D × Fin 3 → Ω → ℝ} {μ σ : Fin n → Fin D → Fin 3 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) :
    ∫ ω, u3EtgEncodedState (fun j d k ↦ X (j, d, k) ω) Etg ∂P =
      expectedU3EtgState n D μ σ Etg := by
  simp_rw [u3EtgEncodedState_def, u3EtgUnitary_eq_etgCircuitUnitary, zeroState_eq_pauliExpand]
  exact integral_evolveState_etgCircuitUnitary_eq (fun v ↦ gateU3 (v 0) (v 1) (v 2))
    u3TransitionMatrix continuous_gateU3 (fun v ↦ conjTranspose_mul_gateU3 (v 0) (v 1) (v 2)) D
    Etg hX_indep (fun p ↦ (hX_law p.1 p.2.1 p.2.2).aemeasurable) hEtg
    (fun j d a b ↦ integral_pauliTransition1_gateU3
      (hX_indep.precomp fun k₁ k₂ h ↦ by simpa using h) (fun k ↦ hX_law j d k) a b)
    (zeroStatePauliCoords n)

/-- `expectedU3EtgState` is a valid quantum density matrix whenever all `Etg i` are unitary. -/
theorem isDensityMatrix_expectedU3EtgState {n D : ℕ} (μ σ : Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) : (expectedU3EtgState n D μ σ Etg).IsDensityMatrix := by
  let ν : Fin n × Fin D × Fin 3 → Measure ℝ := fun p ↦
    gaussianReal (μ p.1 p.2.1 p.2.2) ⟨(σ p.1 p.2.1 p.2.2) ^ 2, sq_nonneg _⟩
  have : ∀ p, IsProbabilityMeasure (ν p) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hX_law : ∀ j d k, HasLaw (fun ω : Fin n × Fin D × Fin 3 → ℝ ↦ ω (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) (Measure.pi ν) :=
    fun j d k ↦ (measurePreserving_eval ν (j, d, k)).hasLaw
  rw [← integral_u3EtgEncodedState_eq (iIndepFun_pi fun _ ↦ aemeasurable_id) hX_law hEtg]
  exact isDensityMatrix_integral
    (integrable_u3EtgEncodedState (fun p ↦ (hX_law p.1 p.2.1 p.2.2).aemeasurable) hEtg)
    fun _ ↦ isDensityMatrix_u3EtgEncodedState _ hEtg

/-- Layerwise Loewner contraction for an alternating Kronecker–entangling traceless chain. -/
theorem posSemidef_chain_of_subblock_le {m n D : ℕ}
    (T₁ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (μ σ : Fin n → Fin D → Fin m → ℝ) {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) (hT1_r : ∀ μ' σ' b, T₁ μ' σ' 0 b = if b = 0 then 1 else 0)
    (hT1_c : ∀ μ' σ' a, T₁ μ' σ' a 0 = if a = 0 then 1 else 0) {σ₀ : ℝ}
    (hsub : ∀ j d, (Real.exp (-σ₀ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (T₁ (μ j d) (σ j d)).submatrix Fin.succ Fin.succ *
        ((T₁ (μ j d) (σ j d)).submatrix Fin.succ Fin.succ)ᵀ).PosSemidef) :
    let M := alternatingChain D (fun d ↦ tracelessSubmatrix (Matrix.piKronecker fun j ↦
      T₁ (μ j d) (σ j d))) (fun i ↦ tracelessSubmatrix (pauliTransition (Etg i)))
    (Real.exp (-(D : ℝ) * σ₀ ^ 2) •
      (1 : Matrix (TracelessPauli n) (TracelessPauli n) ℝ) - M * Mᵀ).PosSemidef := by
  let r := Real.exp (-σ₀ ^ 2 / 2)
  let 𝒯 : Fin D → _ := fun d ↦ tracelessSubmatrix (Matrix.piKronecker fun j ↦ T₁ (μ j d) (σ j d))
  let ℰ : Fin (D - 1) → _ := fun i ↦ tracelessSubmatrix (pauliTransition (Etg i))
  let e : TracelessPauli n ≃ {α : Fin n → Fin 4 // α ≠ fun _ ↦ 0} :=
    ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun h ↦ hα (h.trans (funext fun j ↦ (pauliZero_apply n j).symm))⟩,
      fun ⟨α, hα⟩ ↦ ⟨α, fun h ↦ hα (h.trans (funext fun j ↦ pauliZero_apply n j))⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h𝒯 d : (r ^ 2 • (1 : Matrix (TracelessPauli n) (TracelessPauli n) ℝ) -
      𝒯 d * (𝒯 d)ᵀ).PosSemidef := by
    have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by have : 0 ≤ σ₀ ^ 2 := sq_nonneg σ₀; linarith)
    have hM := posSemidef_tracelessSubmatrix_gram_le (fun j ↦ T₁ (μ j d) (σ j d))
      (Real.exp_nonneg _) hr1 fun j ↦ posSemidef_diagonal_sub_mul_transpose_of_block (hT1_r _ _ 0)
        (fun b hb ↦ by rw [hT1_r _ _ b, ite_eq_right_iff.mpr fun h ↦ absurd h hb])
        (fun a ha ↦ by rw [hT1_c _ _ a, ite_eq_right_iff.mpr fun h ↦ absurd h ha])
        (by rw [exp_half_sq]; exact hsub j d)
    convert hM.submatrix e using 1; ext ⟨α, _⟩ ⟨β, _⟩
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      e.injective.eq_iff, Matrix.mul_apply, Matrix.transpose_apply, 𝒯, tracelessSubmatrix_apply]
    congr 1; exact Equiv.sum_comp e fun γ ↦ Matrix.piKronecker (fun j ↦ T₁ (μ j d) (σ j d))
      α γ.1 * Matrix.piKronecker (fun j ↦ T₁ (μ j d) (σ j d)) β γ.1
  have hℰ i : ((1 : Matrix (TracelessPauli n) (TracelessPauli n) ℝ) - ℰ i * (ℰ i)ᵀ).PosSemidef :=
    by simp [ℰ, tracelessSubmatrix_pauliTransition_mul_transpose (hEtg i), PosSemidef.zero]
  have hexp : (r ^ 2) ^ D = Real.exp (-(D : ℝ) * σ₀ ^ 2) := by
    rw [exp_half_sq, ← Real.exp_nat_mul]; congr 1; ring
  simpa only [hexp, 𝒯, ℰ] using posSemidef_alternatingChain_gram_le D 𝒯 ℰ (sq_nonneg r) h𝒯 hℰ
private lemma u3_chain_trace_sq_bound {n D : ℕ} (μ σ : Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    let π := vecMul (zeroStatePauliCoords n) (alternatingChain D
      (fun d ↦ Matrix.piKronecker fun j ↦ u3TransitionMatrix (μ j d) (σ j d))
      (fun i ↦ pauliTransition (Etg i)))
    π (pauliZero n) = ((2 : ℝ) ^ n)⁻¹ ∧ ((pauliExpand π * pauliExpand π).trace).re ≤
      (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) / (2 : ℝ) ^ n :=
  trace_sq_le_of_piKronecker_chain (fun j d ↦ u3TransitionMatrix (μ j d) (σ j d)) Etg
    (fun _ _ ↦ u3TransitionMatrix_zero_row _ _) (fun _ _ ↦ u3TransitionMatrix_zero_col _ _) hEtg
    (posSemidef_chain_of_subblock_le u3TransitionMatrix μ σ hEtg u3TransitionMatrix_zero_row
      u3TransitionMatrix_zero_col
      fun j d ↦ posSemidef_u3TransitionMatrix_subblock_le hσ₀ (hσ j d))

/-- Purity upper bound for the expected $U3$-Etg state. -/
theorem trace_expectedU3EtgState_sq_le {n D : ℕ} (μ σ : Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    ((expectedU3EtgState n D μ σ Etg * expectedU3EtgState n D μ σ Etg).trace).re ≤
      (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) / (2 : ℝ) ^ n :=
  (u3_chain_trace_sq_bound μ σ hEtg hσ₀ hσ).2

/-- Concentration bound for `expectedU3EtgState`. -/
theorem petzRenyiD2_expectedU3EtgState_le {n D : ℕ} (μ σ : Fin n → Fin D → Fin 3 → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (expectedU3EtgState n D μ σ Etg) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) :=
  have h := u3_chain_trace_sq_bound μ σ hEtg hσ₀ hσ; petzRenyiD2_le_of_trace_sq_le h.1 h.2

/-- Bochner-integral Petz–Rényi order-two divergence bound for a general $U3$-Etg circuit. -/
theorem petzRenyiD2_integral_u3EtgEncodedState_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D × Fin 3 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 3 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d k, HasLaw (X (j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k) :
    petzRenyiD2 (∫ ω, u3EtgEncodedState (fun j d k ↦ X (j, d, k) ω) Etg ∂P) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)) := by
  rw [integral_u3EtgEncodedState_eq hX_indep hX_law hEtg]
  exact petzRenyiD2_expectedU3EtgState_le μ σ hEtg hσ₀ hσ

/-- Petz–Rényi order-two divergence bound for an arbitrary `etgCircuitUnitary` chain from a
traceless subblock Gram Loewner contraction bound. -/
theorem petzRenyiD2_etgCircuit_le_of_chain_psd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m n D : ℕ} (G : (Fin m → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (T₁ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hG_cont : Continuous G) (hG_unit : ∀ v, (G v)ᴴ * G v = 1)
    {X : Fin n × Fin D × Fin m → Ω → ℝ} {μ σ : Fin n → Fin D → Fin m → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hmX : ∀ p, AEMeasurable (X p) P) (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    (hT_int : ∀ j d a b, ∫ ω, pauliTransition1 (G (fun k ↦ X (j, d, k) ω)) a b ∂P =
      T₁ (μ j d) (σ j d) a b) (hT1_r : ∀ j d b, T₁ (μ j d) (σ j d) 0 b = if b = 0 then 1 else 0)
    (hT1_c : ∀ j d a, T₁ (μ j d) (σ j d) a 0 = if a = 0 then 1 else 0) {rBound : ℝ}
    (hchain : let M := alternatingChain D (fun d ↦ tracelessSubmatrix (Matrix.piKronecker
        fun j ↦ T₁ (μ j d) (σ j d))) (fun i ↦ tracelessSubmatrix (pauliTransition (Etg i)))
      (rBound • (1 : Matrix (TracelessPauli n) (TracelessPauli n) ℝ) - M * Mᵀ).PosSemidef) :
    petzRenyiD2 (∫ ω, evolveState (etgCircuitUnitary G n D (fun j d k ↦ X (j, d, k) ω) Etg)
      (zeroState n) ∂P) (maxMixedState n) ≤ log2 (1 + ((2 : ℝ) ^ n - 1) * rBound) := by
  simp_rw [zeroState_eq_pauliExpand n]
  rw [integral_evolveState_etgCircuitUnitary_eq G T₁ hG_cont hG_unit D Etg hX_indep hmX hEtg
    hT_int _]
  have hts := trace_sq_le_of_piKronecker_chain (fun j d ↦ T₁ (μ j d) (σ j d)) Etg hT1_r hT1_c
    hEtg hchain
  exact petzRenyiD2_le_of_trace_sq_le hts.1 hts.2

/-! ### Generalization (II): $R_y$-Etg Circuits and $Y$-Mixing -/

/-- Total $n$-qubit unitary of a depth-$D$ alternating $R_y$-Etg encoding circuit. -/
noncomputable def ryEtgUnitary (n D : ℕ) (x : Fin n → Fin D → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  etgCircuitUnitary (fun v : Fin 1 → ℝ ↦ rotY (v 0)) n D (fun j d _ ↦ x j d) Etg
theorem ryEtgUnitary_def (n D : ℕ) (x : Fin n → Fin D → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) : ryEtgUnitary n D x Etg =
    etgCircuitUnitary (fun v : Fin 1 → ℝ ↦ rotY (v 0)) n D (fun j d _ ↦ x j d) Etg := by rfl

/-- Pure state encoded by a depth-$D$ $R_y$-Etg circuit on $|0\rangle^{\otimes n}$. -/
noncomputable def ryEtgEncodedState {n D : ℕ} (x : Fin n → Fin D → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ := evolveState (ryEtgUnitary n D x Etg) (zeroState n)
theorem ryEtgEncodedState_def {n D : ℕ} (x : Fin n → Fin D → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    ryEtgEncodedState x Etg = evolveState (ryEtgUnitary n D x Etg) (zeroState n) := by rfl

/-- Predicate characterizing Pauli strings supported purely on $I$ and $Y$. -/
def IsYPauliString {n : ℕ} (α : Fin n → Fin 4) : Prop := ∀ j : Fin n, α j = 0 ∨ α j = 3
theorem isYPauliString_def {n : ℕ} (α : Fin n → Fin 4) :
    IsYPauliString α = ∀ j : Fin n, α j = 0 ∨ α j = 3 := by rfl

private local instance instDecidablePredIsYPauliString {n : ℕ} :
    DecidablePred (@IsYPauliString n) := fun _ ↦ Fintype.decidableForallFintype

/-- Predicate characterizing unitary operators whose traceless Pauli transition matrix maps no
nonzero $Y$-type Pauli string into another nonzero $Y$-type Pauli string. -/
def IsYMixingUnitary {n : ℕ} (U : Matrix (QubitIndex n) (QubitIndex n) ℂ) : Prop :=
  (Uᴴ * U = 1) ∧ ∀ α β : TracelessPauli n, IsYPauliString α.1 → IsYPauliString β.1 →
    tracelessSubmatrix (pauliTransition U) α β = 0
theorem isYMixingUnitary_def {n : ℕ} (U : Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    IsYMixingUnitary U = ((Uᴴ * U = 1) ∧ ∀ α β : TracelessPauli n, IsYPauliString α.1 →
      IsYPauliString β.1 → tracelessSubmatrix (pauliTransition U) α β = 0) := by rfl
private lemma isYMixingUnitary_of_twoQubitPerm {U : Matrix (QubitIndex 2) (QubitIndex 2) ℂ}
    (hU : Uᴴ * U = 1) (perm : Fin 4 × Fin 4 → Fin 4 × Fin 4) (sgn : Fin 4 × Fin 4 → ℝ)
    (hconj : ∀ a b : Fin 4, U * twoQubitTensor (pauliBasis a) (pauliBasis b) * Uᴴ =
      (sgn (a, b) : ℂ) • twoQubitTensor (pauliBasis (perm (a, b)).1)
        (pauliBasis (perm (a, b)).2))
    (hperm : ∀ a b : Fin 4, (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) → ¬ (a = 0 ∧ b = 0) →
      ¬ (((perm (a, b)).1 = 0 ∨ (perm (a, b)).1 = 3) ∧
        ((perm (a, b)).2 = 0 ∨ (perm (a, b)).2 = 3))) : IsYMixingUnitary U := by
  refine ⟨hU, fun α β hα hβ ↦ ?_⟩
  rw [tracelessSubmatrix_apply, pauliTransition_apply,
    show pauliString α.1 = twoQubitTensor (pauliBasis (α.1 0)) (pauliBasis (α.1 1)) by
      rw [twoQubitTensor_pauliBasis]; congr 1; ext j; fin_cases j <;> rfl,
    hconj, twoQubitTensor_pauliBasis, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_pauliString_mul]
  have hne : ![(perm (α.1 0, α.1 1)).1, (perm (α.1 0, α.1 1)).2] ≠ β.1 := fun heq ↦
    hperm (α.1 0) (α.1 1) (hα 0) (hα 1)
      (fun ⟨h0, h1⟩ ↦ α.2 (funext fun j ↦ by fin_cases j <;> simp [pauliZero_apply, h0, h1]))
      ⟨by have h0 := hβ 0; rwa [← heq, Matrix.cons_val_zero] at h0,
       by have h1 := hβ 1; rwa [← heq, Matrix.cons_val_one, Matrix.cons_val_zero] at h1⟩
  simp [hne]

/-- The two-qubit `CNOT` gate satisfies `IsYMixingUnitary`. -/
theorem isYMixingUnitary_cnotGate : IsYMixingUnitary cnotGate :=
  isYMixingUnitary_of_twoQubitPerm conjTranspose_mul_cnotGate cnotPauliPerm cnotPauliSign
    cnotGate_conj_twoQubitTensor fun a b ha hb _ ↦ by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [cnotPauliPerm_def]

/-- The two-qubit `CZ` gate satisfies `IsYMixingUnitary`. -/
theorem isYMixingUnitary_czGate : IsYMixingUnitary czGate :=
  isYMixingUnitary_of_twoQubitPerm conjTranspose_mul_czGate czPauliPerm czPauliSign
    czGate_conj_twoQubitTensor fun a b ha hb _ ↦ by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [czPauliPerm_def]

private lemma rotY_piKronecker_of_isY {n : ℕ} (μ σ : Fin n → ℝ)
    {α β : Fin n → Fin 4} (h : IsYPauliString α ∨ IsYPauliString β) :
    Matrix.piKronecker (fun j ↦ rotYTransition (μ j) (σ j)) α β = if α = β then 1 else 0 := by
  have hentry j : rotYTransition (μ j) (σ j) (α j) (β j) = if α j = β j then 1 else 0 := by
    have hj := h.imp (fun hα ↦ hα j) (fun hβ ↦ hβ j)
    generalize α j = a at hj ⊢; generalize β j = b at hj ⊢
    fin_cases a <;> fin_cases b <;> simp_all [rotYTransition_def]
  rw [Matrix.piKronecker_apply]; by_cases hab : α = β; · subst hab; simp [hentry]
  · simp only [hab, ↓reduceIte]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hentry j, hj])
private noncomputable def yNormSq {n : ℕ} (w : TracelessPauli n → ℝ) : ℝ :=
  ∑ α : TracelessPauli n, if IsYPauliString α.1 then w α ^ 2 else 0
private noncomputable def nonYNormSq {n : ℕ} (w : TracelessPauli n → ℝ) : ℝ :=
  ∑ α : TracelessPauli n, if IsYPauliString α.1 then 0 else w α ^ 2
private lemma dotProduct_self_eq_y_add_nonY {n : ℕ} (w : TracelessPauli n → ℝ) :
    w ⬝ᵥ w = yNormSq w + nonYNormSq w := by
  simp only [yNormSq, nonYNormSq, dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by by_cases h : IsYPauliString α.1 <;> simp [h, sq]
private lemma rotY_single_layer_norms {n : ℕ} (μ σ : Fin n → ℝ) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀)
    (hσ : ∀ j, σ₀ ≤ σ j) (x : TracelessPauli n → ℝ) :
    let 𝒯 := tracelessSubmatrix (Matrix.piKronecker fun j ↦ rotYTransition (μ j) (σ j))
    (∀ β : TracelessPauli n, IsYPauliString β.1 → (𝒯ᵀ *ᵥ x) β = x β) ∧
    nonYNormSq (𝒯ᵀ *ᵥ x) ≤ Real.exp (-σ₀ ^ 2) * nonYNormSq x := by
  intro 𝒯; refine ⟨fun β hβ ↦ by
    rw [mulVec, dotProduct, Fintype.sum_eq_single β]
    · simp only [𝒯, Matrix.transpose_apply, tracelessSubmatrix_apply,
        rotY_piKronecker_of_isY μ σ (Or.inr hβ), ↓reduceIte, one_mul]
    · intro α hα; simp only [𝒯, Matrix.transpose_apply, tracelessSubmatrix_apply,
        rotY_piKronecker_of_isY μ σ (Or.inr hβ),
        ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hα, zero_mul], ?_⟩
  let xN : TracelessPauli n → ℝ := fun α ↦ if IsYPauliString α.1 then 0 else x α
  have hxN (β : TracelessPauli n) (hβ : ¬ IsYPauliString β.1) : (𝒯ᵀ *ᵥ x) β = (𝒯ᵀ *ᵥ xN) β :=
    Finset.sum_congr rfl fun α _ ↦ by
      by_cases hα : IsYPauliString α.1
      · have hz : 𝒯 α β = 0 := (tracelessSubmatrix_apply _ α β).trans <|
          (rotY_piKronecker_of_isY μ σ (Or.inl hα)).trans
            (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hα) hβ)
        change 𝒯 α β * x α = 𝒯 α β * xN α; rw [hz, zero_mul, zero_mul]
      · simp [xN, hα]
  have hlhs : nonYNormSq (𝒯ᵀ *ᵥ x) ≤ xN ⬝ᵥ (𝒯 * 𝒯ᵀ) *ᵥ xN := by
    rw [← dotProduct_transpose_mulVec_self 𝒯 xN]; exact Finset.sum_le_sum fun β _ ↦ by
      by_cases hβ : IsYPauliString β.1 <;> simp [hβ, hxN, sq, mul_self_nonneg]
  let rSq := Real.exp (-σ₀ ^ 2); let D_Y := Matrix.diagonal ![1, rSq, rSq, 1]
  have hKron := posSemidef_piKronecker_sub_piKronecker (Q := fun _ : Fin n ↦ D_Y)
    (fun j ↦ by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (rotYTransition (μ j) (σ j)))
    (fun j ↦ by
      rw [rotYTransition_mul_transpose, show D_Y -
          Matrix.diagonal ![1, Real.exp (-(σ j) ^ 2), Real.exp (-(σ j) ^ 2), 1] =
          Matrix.diagonal ![0, rSq - Real.exp (-(σ j) ^ 2), rSq - Real.exp (-(σ j) ^ 2), 0] from
        by ext a b; fin_cases a <;> fin_cases b <;> simp [D_Y], posSemidef_diagonal_iff]
      intro i; have hle : Real.exp (-(σ j) ^ 2) ≤ rSq :=
        Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hσ j]) (hσ j)])
      fin_cases i <;> simp [hle])
  let T := Matrix.piKronecker (fun j ↦ rotYTransition (μ j) (σ j))
  have hTc := (piKronecker_zero_row_col (fun j b ↦ rotYTransition_zero_row (μ j) (σ j) b)
    (fun j a ↦ rotYTransition_zero_col (μ j) (σ j) a)).2
  have hTT : tracelessSubmatrix (T * Tᵀ) = 𝒯 * 𝒯ᵀ := by
    rw [tracelessSubmatrix_mul_of_zero_row_col T Tᵀ
      (fun α hα ↦ (hTc α).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hα))
      (fun β hβ ↦ (Matrix.transpose_apply T _ _).trans <|
        (hTc β).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hβ)), tracelessSubmatrix_transpose]
  have hquad : xN ⬝ᵥ (𝒯 * 𝒯ᵀ) *ᵥ xN ≤
      xN ⬝ᵥ tracelessSubmatrix (Matrix.piKronecker fun _ : Fin n ↦ D_Y) *ᵥ xN := by
    have hnn := (hKron.submatrix
      (Subtype.val : TracelessPauli n → Fin n → Fin 4)).dotProduct_mulVec_nonneg xN
    have hsub : (Matrix.piKronecker (fun _ : Fin n ↦ D_Y) - Matrix.piKronecker fun j ↦
        rotYTransition (μ j) (σ j) * (rotYTransition (μ j) (σ j))ᵀ).submatrix
        (Subtype.val : TracelessPauli n → Fin n → Fin 4) Subtype.val =
        tracelessSubmatrix (Matrix.piKronecker fun _ : Fin n ↦ D_Y) - 𝒯 * 𝒯ᵀ := by
      ext α β; simp only [Matrix.submatrix_apply, Matrix.sub_apply]
      rw [← tracelessSubmatrix_apply (Matrix.piKronecker fun _ : Fin n ↦ D_Y) α β, ← hTT,
        tracelessSubmatrix_apply]
      simp only [T, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, tracelessSubmatrix_apply]
    rw [hsub, star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn; exact hnn
  have hD_mul (α : TracelessPauli n) :
      (tracelessSubmatrix (Matrix.piKronecker fun _ : Fin n ↦ D_Y) *ᵥ xN) α =
        Matrix.piKronecker (fun _ : Fin n ↦ D_Y) α.1 α.1 * xN α := by
    rw [mulVec, dotProduct, Fintype.sum_eq_single α]; · simp
    · intro β hβ; obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hβ (Subtype.ext h))
      rw [tracelessSubmatrix_apply, Matrix.piKronecker_apply,
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [D_Y, hj.symm]), zero_mul]
  refine (hlhs.trans hquad).trans ?_; simp only [dotProduct, nonYNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_; rw [hD_mul α]; by_cases hα : IsYPauliString α.1
  · simp [xN, hα]
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, ¬ (α.1 j₀ = 0 ∨ α.1 j₀ = 3) := by
      by_contra hall; push Not at hall; exact hα hall
    have hr0 : 0 ≤ rSq := Real.exp_nonneg _; have hr1 : rSq ≤ 1 := by simp [rSq, sq_nonneg σ₀]
    have hdiag_le : Matrix.piKronecker (fun _ : Fin n ↦ D_Y) α.1 α.1 ≤ rSq := by
      rw [Matrix.piKronecker_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        show D_Y (α.1 j₀) (α.1 j₀) = rSq by
          generalize hc : α.1 j₀ = c; fin_cases c <;> simp_all [D_Y]]
      exact mul_le_of_le_one_right hr0 (Finset.prod_le_one₀
        (fun j _ ↦ by generalize α.1 j = c; fin_cases c <;> simp [D_Y, hr0])
        (fun j _ ↦ by generalize α.1 j = c; fin_cases c <;> simp [D_Y, hr1]))
    rw [mul_left_comm (xN α)]; simp only [xN, hα, ↓reduceIte, ← sq]
    exact mul_le_mul_of_nonneg_right hdiag_le (sq_nonneg _)

/-- Two-layer Loewner contraction for alternating $R_y$ layers separated by a $Y$-mixing unitary.
-/
theorem posSemidef_ry_twoLayer_contraction {n : ℕ} (μ₁ σ₁ μ₂ σ₂ : Fin n → ℝ)
    {U : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hU : IsYMixingUnitary U)
    {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₁ : ∀ j, σ₀ ≤ σ₁ j) (hσ₂ : ∀ j, σ₀ ≤ σ₂ j) :
    let 𝒯₁ := tracelessSubmatrix (Matrix.piKronecker fun j ↦ rotYTransition (μ₁ j) (σ₁ j))
    let ℰ := tracelessSubmatrix (pauliTransition U)
    let 𝒯₂ := tracelessSubmatrix (Matrix.piKronecker fun j ↦ rotYTransition (μ₂ j) (σ₂ j))
    (Real.exp (-σ₀ ^ 2) • (1 : Matrix (TracelessPauli n) (TracelessPauli n) ℝ) -
      (𝒯₁ * ℰ * 𝒯₂) * (𝒯₁ * ℰ * 𝒯₂)ᵀ).PosSemidef := by
  intro 𝒯₁ ℰ 𝒯₂; refine posSemidef_smul_one_sub_mul_transpose _ _ fun x ↦ ?_
  let rSq := Real.exp (-σ₀ ^ 2); have hr1 : rSq ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  let u := 𝒯₁ᵀ *ᵥ x; let v := ℰᵀ *ᵥ u; let y := 𝒯₂ᵀ *ᵥ v
  rw [show ((𝒯₁ * ℰ * 𝒯₂)ᵀ *ᵥ x) = y by
    simp [y, v, u, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mulVec_mulVec]]
  have h1 := rotY_single_layer_norms μ₁ σ₁ hσ₀ hσ₁ x
  have h2 := rotY_single_layer_norms μ₂ σ₂ hσ₀ hσ₂ v; dsimp only at h1 h2
  have hℰ_orth (w : TracelessPauli n → ℝ) : (ℰᵀ *ᵥ w) ⬝ᵥ (ℰᵀ *ᵥ w) = w ⬝ᵥ w := by
    rw [dotProduct_transpose_mulVec_self, tracelessSubmatrix_pauliTransition_mul_transpose hU.1,
      Matrix.one_mulVec]
  let uN : TracelessPauli n → ℝ := fun α ↦ if IsYPauliString α.1 then 0 else u α
  have hNY_v_le : yNormSq v ≤ nonYNormSq u := by
    have hveq (β : TracelessPauli n) (hβ : IsYPauliString β.1) : v β = (ℰᵀ *ᵥ uN) β :=
      Finset.sum_congr rfl fun α _ ↦ by
        by_cases hα : IsYPauliString α.1
        · dsimp only [ℰ]; rw [Matrix.transpose_apply, hU.2 α β hα hβ, zero_mul, zero_mul]
        · simp [uN, hα]
    exact (Finset.sum_le_sum fun β _ ↦ by
      by_cases hβ : IsYPauliString β.1 <;> simp [hβ, hveq, sq, mul_self_nonneg]).trans_eq
      ((hℰ_orth uN).trans <| (Finset.sum_congr rfl fun α _ ↦ by
        by_cases hα : IsYPauliString α.1 <;> simp [uN, hα, sq]).symm)
  have hy_eq (a b : TracelessPauli n → ℝ) (hab : ∀ β, IsYPauliString β.1 → a β = b β) :
      yNormSq a = yNormSq b :=
    Finset.sum_congr rfl fun β _ ↦ by by_cases hβ : IsYPauliString β.1 <;> simp [hab, hβ]
  have hv_eq : yNormSq v + nonYNormSq v = yNormSq x + nonYNormSq u := by
    rw [← dotProduct_self_eq_y_add_nonY v, show v = ℰᵀ *ᵥ u from rfl, hℰ_orth u,
      dotProduct_self_eq_y_add_nonY u, hy_eq u x h1.1]
  calc y ⬝ᵥ y = yNormSq y + nonYNormSq y := dotProduct_self_eq_y_add_nonY y
    _ ≤ yNormSq v + rSq * nonYNormSq v := by linarith [hy_eq y v h2.1, h2.2]
    _ = (1 - rSq) * yNormSq v + rSq * (yNormSq v + nonYNormSq v) := by ring
    _ ≤ (1 - rSq) * nonYNormSq u + rSq * (yNormSq x + nonYNormSq u) := by
      nlinarith [hv_eq, hNY_v_le, hr1]
    _ = rSq * yNormSq x + nonYNormSq u := by ring
    _ ≤ rSq * yNormSq x + rSq * nonYNormSq x := by linarith [h1.2]
    _ = rSq * (x ⬝ᵥ x) := by rw [dotProduct_self_eq_y_add_nonY x]; ring
private lemma posSemidef_ry_chain_contraction {n : ℕ} (σ₀ : ℝ) (hσ₀ : 0 ≤ σ₀) :
    ∀ (D : ℕ) (μ σ : Fin n → Fin D → ℝ)
      (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ),
      (∀ j d, σ₀ ≤ σ j d) → (∀ i, IsYMixingUnitary (Etg i)) →
      let M := alternatingChain D (fun d ↦ tracelessSubmatrix (Matrix.piKronecker
          fun j ↦ rotYTransition (μ j d) (σ j d)))
        (fun i ↦ tracelessSubmatrix (pauliTransition (Etg i)))
      (Real.exp (-((D / 2 : ℕ) : ℝ) * σ₀ ^ 2) •
        (1 : Matrix (TracelessPauli n) (TracelessPauli n) ℝ) - M * Mᵀ).PosSemidef
  | 0, _, _, _, _, _ => by simp [PosSemidef.zero]
  | 1, μ, σ, _, hσ, _ => by
    intro M; rw [show ((1 / 2 : ℕ) : ℝ) = 0 from by norm_num, neg_zero, zero_mul, Real.exp_zero,
      one_smul, ← one_smul ℝ (1 : Matrix _ _ ℝ)]
    refine posSemidef_smul_one_sub_mul_transpose 1 M fun x ↦ ?_
    have h1 := rotY_single_layer_norms (μ · 0) (σ · 0) hσ₀ (hσ · 0) x
    have hM1 : M = tracelessSubmatrix (Matrix.piKronecker fun j ↦ rotYTransition (μ j 0) (σ j 0))
      := alternatingChain_one _ _
    have hy : yNormSq (Mᵀ *ᵥ x) = yNormSq x := Finset.sum_congr rfl fun β _ ↦ by
      by_cases hβ : IsYPauliString β.1 <;> simp [hM1, hβ, h1.1 β]
    have hnY : 0 ≤ nonYNormSq x := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hr1 : Real.exp (-σ₀ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg σ₀])
    rw [dotProduct_self_eq_y_add_nonY, dotProduct_self_eq_y_add_nonY x, one_mul, hy]
    nlinarith [hM1 ▸ h1.2]
  | 2, μ, σ, Etg, hσ, hEtg => by
    intro M; rw [show M = tracelessSubmatrix (Matrix.piKronecker fun j ↦
        rotYTransition (μ j 0) (σ j 0)) * tracelessSubmatrix (pauliTransition (Etg 0)) *
        tracelessSubmatrix (Matrix.piKronecker fun j ↦ rotYTransition (μ j 1) (σ j 1)) from by
      dsimp only [M]; rw [alternatingChain_succ_succ, alternatingChain_one]; rfl,
      show ((2 / 2 : ℕ) : ℝ) = 1 from by norm_num, neg_mul, one_mul]
    exact posSemidef_ry_twoLayer_contraction (μ · 0) (σ · 0) (μ · 1) (σ · 1) (hEtg 0) hσ₀
      (hσ · 0) (hσ · 1)
  | D + 3, μ, σ, Etg, hσ, hEtg => by
    intro M; let 𝒯 : Fin (D + 3) → _ := fun d ↦
      tracelessSubmatrix (Matrix.piKronecker fun j ↦ rotYTransition (μ j d) (σ j d))
    let ℰ : Fin (D + 2) → _ := fun i ↦ tracelessSubmatrix (pauliTransition (Etg i))
    let M' := alternatingChain (D + 1) (fun d ↦ 𝒯 d.succ.succ) (fun i : Fin D ↦ ℰ i.succ.succ)
    have hM' := posSemidef_ry_chain_contraction σ₀ hσ₀ (D + 1) (fun j d ↦ μ j d.succ.succ)
      (fun j d ↦ σ j d.succ.succ) (fun i : Fin D ↦ Etg i.succ.succ)
      (fun j d ↦ hσ j d.succ.succ) (fun i : Fin D ↦ hEtg i.succ.succ)
    have hE1 : (Real.exp (-(((D + 1) / 2 : ℕ) : ℝ) * σ₀ ^ 2) •
        (1 : Matrix (TracelessPauli n) (TracelessPauli n) ℝ) -
        (ℰ (1 : Fin (D + 2)) * M') * (ℰ (1 : Fin (D + 2)) * M')ᵀ).PosSemidef := by
      rw [mul_transpose_assoc_conj, ← one_mul (Real.exp _), ← one_pow 2]
      exact posSemidef_sub_conj_of_posSemidef (Real.exp_nonneg _) hM' (by
        simpa [one_smul, Matrix.conjTranspose_eq_transpose_of_trivial, ℰ,
          tracelessSubmatrix_pauliTransition_mul_transpose (hEtg (1 : Fin (D + 2))).1]
          using PosSemidef.zero)
    have hcomb := posSemidef_sub_conj_of_posSemidef (Real.exp_nonneg _) hE1 (by
      rw [exp_half_sq, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact posSemidef_ry_twoLayer_contraction (μ · 0) (σ · 0) (μ · 1) (σ · 1)
        (hEtg (0 : Fin (D + 2))) hσ₀ (hσ · 0) (hσ · 1))
    rw [show Real.exp (-σ₀ ^ 2 / 2) ^ 2 * Real.exp (-(((D + 1) / 2 : ℕ) : ℝ) * σ₀ ^ 2) =
        Real.exp (-(((D + 3) / 2 : ℕ) : ℝ) * σ₀ ^ 2) by
      have hdiv : (D + 3) / 2 = (D + 1) / 2 + 1 := by omega
      rw [exp_half_sq, ← Real.exp_add, hdiv, Nat.cast_add, Nat.cast_one]; congr 1; ring] at hcomb
    rwa [show M = (𝒯 0 * ℰ (0 : Fin (D + 2)) * 𝒯 1) * (ℰ (1 : Fin (D + 2)) * M') from by
      dsimp only [M, 𝒯, ℰ, M']; rw [alternatingChain_succ_succ, alternatingChain_succ_succ]
      simp only [Matrix.mul_assoc]; rfl, mul_transpose_assoc_conj]

/-- Expected $n$-qubit density matrix of a depth-$D$ $R_y$-Etg circuit via Pauli expansion. -/
noncomputable def expectedRyEtgState (n D : ℕ) (μ σ : Fin n → Fin D → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    Matrix (QubitIndex n) (QubitIndex n) ℂ :=
  pauliExpand (vecMul (zeroStatePauliCoords n) (alternatingChain D
    (fun d ↦ Matrix.piKronecker (fun j ↦ rotYTransition (μ j d) (σ j d)))
    (fun i ↦ pauliTransition (Etg i))))
theorem expectedRyEtgState_def (n D : ℕ) (μ σ : Fin n → Fin D → ℝ)
    (Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ) :
    expectedRyEtgState n D μ σ Etg = pauliExpand (vecMul (zeroStatePauliCoords n)
      (alternatingChain D (fun d ↦ Matrix.piKronecker (fun j ↦ rotYTransition (μ j d) (σ j d)))
        (fun i ↦ pauliTransition (Etg i)))) := by rfl

/-- Bochner expectation of `ryEtgEncodedState` under independent Gaussian inputs equals
`expectedRyEtgState`. -/
theorem integral_ryEtgEncodedState_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n D : ℕ} {X : Fin n × Fin D → Ω → ℝ} {μ σ : Fin n → Fin D → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d, HasLaw (X (j, d))
      (gaussianReal (μ j d) ⟨(σ j d) ^ 2, sq_nonneg (σ j d)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1) :
    ∫ ω, ryEtgEncodedState (fun j d ↦ X (j, d) ω) Etg ∂P = expectedRyEtgState n D μ σ Etg := by
  let X' : Fin n × Fin D × Fin 1 → Ω → ℝ := fun p ↦ X (p.1, p.2.1)
  have hX'_indep : iIndepFun X' P := hX_indep.precomp fun p₁ p₂ h ↦ by
    rcases p₁ with ⟨_, _, k₁⟩; rcases p₂ with ⟨_, _, k₂⟩
    fin_cases k₁; fin_cases k₂; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2, trivial⟩
  simp_rw [ryEtgEncodedState_def, ryEtgUnitary_def, zeroState_eq_pauliExpand,
    expectedRyEtgState_def]
  exact integral_evolveState_etgCircuitUnitary_eq (fun v : Fin 1 → ℝ ↦ rotY (v 0))
    (fun μ' σ' : Fin 1 → ℝ ↦ rotYTransition (μ' 0) (σ' 0))
    (continuous_rotY.comp (continuous_apply 0)) (fun v ↦ conjTranspose_mul_rotY (v 0)) D Etg
    (μ := fun j d _ ↦ μ j d) (σ := fun j d _ ↦ σ j d) hX'_indep
    (fun p ↦ (hX_law p.1 p.2.1).aemeasurable) hEtg
    (fun j d a b ↦ integral_pauliTransition1_rotY (hX_law j d) a b) (zeroStatePauliCoords n)

/-- Concentration bound for `expectedRyEtgState` with $Y$-mixing entangling layers. -/
theorem petzRenyiD2_expectedRyEtgState_le {n D : ℕ} (μ σ : Fin n → Fin D → ℝ)
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hEtg : ∀ i, IsYMixingUnitary (Etg i)) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d, σ₀ ≤ σ j d) :
    petzRenyiD2 (expectedRyEtgState n D μ σ Etg) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-((D / 2 : ℕ) : ℝ) * σ₀ ^ 2)) :=
  let hts := trace_sq_le_of_piKronecker_chain (fun j d ↦ rotYTransition (μ j d) (σ j d)) Etg
    (fun j d ↦ rotYTransition_zero_row (μ j d) (σ j d))
    (fun j d ↦ rotYTransition_zero_col (μ j d) (σ j d)) (fun i ↦ (hEtg i).1)
    (posSemidef_ry_chain_contraction σ₀ hσ₀ D μ σ Etg hσ hEtg)
  petzRenyiD2_le_of_trace_sq_le hts.1 hts.2

/-- Concentration bound for the $R_y$-Etg encoding circuit with $Y$-mixing entangling layers,
achieving exponent $\lfloor D / 2 \rfloor$. -/
theorem petzRenyiD2_integral_ryEtgEncodedState_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n D : ℕ} {X : Fin n × Fin D → Ω → ℝ} {μ σ : Fin n → Fin D → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j d, HasLaw (X (j, d)) (gaussianReal (μ j d) ⟨(σ j d) ^ 2, sq_nonneg (σ j d)⟩) P)
    (hEtg : ∀ i, IsYMixingUnitary (Etg i)) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ : ∀ j d, σ₀ ≤ σ j d) :
    petzRenyiD2 (∫ ω, ryEtgEncodedState (fun j d ↦ X (j, d) ω) Etg ∂P) (maxMixedState n) ≤
      log2 (1 + ((2 : ℝ) ^ n - 1) * Real.exp (-((D / 2 : ℕ) : ℝ) * σ₀ ^ 2)) := by
  rw [integral_ryEtgEncodedState_eq hX_indep hX_law fun i ↦ (hEtg i).1]
  exact petzRenyiD2_expectedRyEtgState_le μ σ hEtg hσ₀ hσ

end Papers.arxiv_2206_08273
