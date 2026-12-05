module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, Sauvik Sen,
   "Refractive index profiles for a $\mathcal{PT}$-symmetric optical structure",
   arXiv:2212.01608 (v1), https://arxiv.org/abs/2212.01608, DOI:
   https://doi.org/10.1142/S0217732324500822. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_01608.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2 & 3.0: Non-Paraxial Longitudinal Helmholtz, SUSY Algebra, and Riccati Splitting

Formalization of Section 2 (`Main.tex:172-230`) and the general Riccati framework of Section 3
(`Main.tex:233-250`) of Bagchi, Ghosh, and Sen (`arXiv:2212.01608v1`):

* Exact equivalence of the one-dimensional non-paraxial longitudinal scalar Helmholtz equation
  and the stationary Schrödinger equation under
  $V^{(+)}(z) = \varepsilon - k^2 (n(z)/n_0)^2$.
* Pauli ladder matrices $\sigma_\pm = \frac{1}{2}(\sigma_1 \pm i\sigma_2)$, $2 \times 2$ matrix
  form of the odd supercharges $Q = \mathcal{O} \otimes \sigma_-$ and
  $Q^\dagger = \mathcal{O}^\dagger \otimes \sigma_+$ (, `Main.tex:204-206`),
  nilpotency $Q^2 = 0 = (Q^\dagger)^2$, diagonal anticommutator Hamiltonian
  $\mathcal{H} = \{Q, Q^\dagger\} = \mathrm{diag}(\mathcal{H}^{(-)}, \mathcal{H}^{(+)})$, and
  graded commutators $[Q, \mathcal{H}] = 0 = [Q^\dagger, \mathcal{H}]$ (`Main.tex:193-213`).
* Riccati partner potentials $V^{(\pm)}(z) = W(z)^2 \pm W'(z) + \Lambda$ and operator
  factorizations $\mathcal{O}\mathcal{O}^\dagger = -\partial_z^2 +
  V^{(+)} - \Lambda$ and $\mathcal{O}^\dagger\mathcal{O} = -\partial_z^2 + V^{(-)} - \Lambda$.
* Zero-mode ground-state characterization $\mathcal{O}\psi = 0 \iff \psi(z) = \psi(0)
  \exp(-\int_0^z W(t)\,dt)$, annihilation $\mathcal{H}^{(-)}\psi_0 = 0$, and asymptotic decay
  criterion $\int_0^z W(t)\,dt \to +\infty$ (`Main.tex:220-225`).
* Intertwining identities $\mathcal{O}\mathcal{H}^{(-)} = \mathcal{H}^{(+)}\mathcal{O}$ and
  $\mathcal{H}^{(-)}\mathcal{O}^\dagger = \mathcal{O}^\dagger\mathcal{H}^{(+)}$ and nonzero-energy
  isospectral eigenstate transfer (`Main.tex:226-227`).
* Refractive-index Riccati equations $k^2 (n^{(\pm)}/n_0)^2 = \varepsilon - \lambda - (W^2 \pm
  W')$ and real/imaginary splitting for $W = f + i g$.

## Main declarations

* `Papers.arxiv_2212_01608.helmholtz1D_iff_schrodinger1D`
* `Papers.arxiv_2212_01608.pauliSigmaPlus_eq_matrixOf`,
  `Papers.arxiv_2212_01608.pauliSigmaMinus_eq_matrixOf`
* `Papers.arxiv_2212_01608.superchargeQ_components`,
  `Papers.arxiv_2212_01608.superchargeQPartner_components`
* `Papers.arxiv_2212_01608.susyGradedAlgebra_identities`
* `Papers.arxiv_2212_01608.susyOp_comp_susyPartnerOp`,
  `Papers.arxiv_2212_01608.susyPartnerOp_comp_susyOp`
* `Papers.arxiv_2212_01608.susyOp_eq_zero_iff_eq_susyGroundState`,
  `Papers.arxiv_2212_01608.susyGroundState_tendsto_zero_iff_integral_atTop`
* `Papers.arxiv_2212_01608.susy_intertwining_identities`,
  `Papers.arxiv_2212_01608.susy_isospectral_eigenstate_transfer`
* `Papers.arxiv_2212_01608.partnerIndex_riccati_iff`,
  `Papers.arxiv_2212_01608.complexSuperpotential_riccati_re_im`

## Source correspondence

* , ,  (`Main.tex:177-188`)
* , , supercharges, ground state, and intertwining
  (`Main.tex:193-228`)
* , ,  (`Main.tex:235-248`)

## Formalization Notes

None in Section 2 or Section 3.0.
-/

public section

namespace Papers.arxiv_2212_01608

/-! ### Longitudinal Scalar Helmholtz and Stationary Schrödinger Equivalence -/

/-- Pointwise operator identity $-\psi'' + (V^{(+)} - \varepsilon)\psi =
-(\psi'' + k^2 (n/n_0)^2 \psi)$ under $V^{(+)}(z) = \varepsilon - k^2 (n(z)/n_0)^2$. -/
theorem schrodinger1DOp_opticalPotential_eq_neg_helmholtz1DOp
    (ε k n₀ : ℝ) (n ψ : ℝ → ℂ) (z : ℝ) :
    schrodinger1DOp ε (opticalPotential ε k n₀ n) ψ z = -helmholtz1DOp k n₀ n ψ z := by
  simp only [schrodinger1DOp_apply, opticalPotential_apply, helmholtz1DOp_apply]
  ring

/-- Equivalence between the one-dimensional non-paraxial scalar Helmholtz equation
 and the stationary Schrödinger equation  under
$V^{(+)}(z) = \varepsilon - k^2 (n(z)/n_0)^2$, plus inversion for $(n(z)/n_0)^2$ when $k \neq 0$.
-/
theorem helmholtz1D_iff_schrodinger1D {ε k n₀ : ℝ} (hk : k ≠ 0) (n ψ : ℝ → ℂ) :
    ((∀ z : ℝ, helmholtz1DOp k n₀ n ψ z = 0) ↔
      (∀ z : ℝ, schrodinger1DOp ε (opticalPotential ε k n₀ n) ψ z = 0)) ∧
    (∀ z : ℝ,
      (n z / (n₀ : ℂ)) ^ 2 = ((ε : ℂ) - opticalPotential ε k n₀ n z) / (k : ℂ) ^ 2) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  refine ⟨?_, ?_⟩
  · constructor <;> intro h z
    · rw [schrodinger1DOp_opticalPotential_eq_neg_helmholtz1DOp, h z, neg_zero]
    · have hz := h z
      rw [schrodinger1DOp_opticalPotential_eq_neg_helmholtz1DOp] at hz
      exact neg_eq_zero.mp hz
  · intro z
    simp only [opticalPotential_apply]
    field_simp [hkC]
    ring

/-! ### Pauli Ladder Matrices and Graded Supersymmetric Algebra -/

/-- Explicit $2 \times 2$ matrix form $\sigma_+ = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ of
the raising Pauli ladder matrix $\frac{1}{2}(\sigma_1 + i\sigma_2)$. -/
theorem pauliSigmaPlus_eq_matrixOf :
    pauliSigmaPlus = Matrix.of ![![0, 1], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliSigmaPlus_def, pauliSigma1_def, pauliSigma2_def, TauCeti.pauli_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
  · norm_num
  · push_cast
    linear_combination -(2⁻¹ : ℂ) * Complex.I_sq
  · push_cast
    linear_combination (2⁻¹ : ℂ) * Complex.I_sq
  · norm_num

/-- Explicit $2 \times 2$ matrix form $\sigma_- = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ of
the lowering Pauli ladder matrix $\frac{1}{2}(\sigma_1 - i\sigma_2)$. -/
theorem pauliSigmaMinus_eq_matrixOf :
    pauliSigmaMinus = Matrix.of ![![0, 0], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliSigmaMinus_def, pauliSigma1_def, pauliSigma2_def, TauCeti.pauli_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
  · norm_num
  · push_cast
    linear_combination (2⁻¹ : ℂ) * Complex.I_sq
  · push_cast
    linear_combination -(2⁻¹ : ℂ) * Complex.I_sq
  · norm_num

/-- Matrix component action of $Q = \mathcal{O} \otimes \sigma_-$ (`Main.tex:205`):
$Q \begin{pmatrix} \Psi_0 \\ \Psi_1 \end{pmatrix} = \begin{pmatrix} 0 \\ (\partial_z + W)\Psi_0
\end{pmatrix}$. -/
theorem superchargeQ_components (W : ℝ → ℂ) (Ψ : ℝ → Fin 2 → ℂ) (z : ℝ) :
    superchargeQ W Ψ z 0 = 0 ∧
      superchargeQ W Ψ z 1 = susyOp W (fun z' ↦ Ψ z' 0) z := by
  simp [superchargeQ_apply, tensorScalarMatrixOp_apply, pauliSigmaMinus_eq_matrixOf,
    Fin.sum_univ_two]

/-- Matrix component action of $Q^\dagger = \mathcal{O}^\dagger \otimes \sigma_+$ (`Main.tex:205`):
$Q^\dagger \begin{pmatrix} \Psi_0 \\ \Psi_1 \end{pmatrix} =
\begin{pmatrix} (-\partial_z + W)\Psi_1 \\ 0 \end{pmatrix}$. -/
theorem superchargeQPartner_components (W : ℝ → ℂ) (Ψ : ℝ → Fin 2 → ℂ) (z : ℝ) :
    superchargeQPartner W Ψ z 0 = susyPartnerOp W (fun z' ↦ Ψ z' 1) z ∧
      superchargeQPartner W Ψ z 1 = 0 := by
  simp [superchargeQPartner_apply, tensorScalarMatrixOp_apply, pauliSigmaPlus_eq_matrixOf,
    Fin.sum_univ_two]

private lemma susyOp_zero_fun (W : ℝ → ℂ) (z : ℝ) :
    susyOp W (fun _ ↦ 0) z = 0 := by
  simp [susyOp_apply]

private lemma susyPartnerOp_zero_fun (W : ℝ → ℂ) (z : ℝ) :
    susyPartnerOp W (fun _ ↦ 0) z = 0 := by
  simp [susyPartnerOp_apply]

/-- Closed graded supersymmetric algebra (`Main.tex:194-213`): $Q^2 = 0$, $(Q^\dagger)^2 = 0$,
$\mathcal{H} = \{Q, Q^\dagger\} = \mathrm{diag}(\mathcal{O}^\dagger\mathcal{O},
\mathcal{O}\mathcal{O}^\dagger)$, and $[Q, \mathcal{H}] = 0 = [Q^\dagger, \mathcal{H}]$. -/
theorem susyGradedAlgebra_identities (W : ℝ → ℂ) (Ψ : ℝ → Fin 2 → ℂ) :
    superchargeQ W (superchargeQ W Ψ) = 0 ∧
      superchargeQPartner W (superchargeQPartner W Ψ) = 0 ∧
      (∀ z : ℝ,
        susyGradedHamiltonian W Ψ z 0 =
            susyPartnerOp W (susyOp W (fun z' ↦ Ψ z' 0)) z ∧
          susyGradedHamiltonian W Ψ z 1 =
            susyOp W (susyPartnerOp W (fun z' ↦ Ψ z' 1)) z) ∧
      superchargeQ W (susyGradedHamiltonian W Ψ) =
        susyGradedHamiltonian W (superchargeQ W Ψ) ∧
      superchargeQPartner W (susyGradedHamiltonian W Ψ) =
        susyGradedHamiltonian W (superchargeQPartner W Ψ) := by
  have hQ0 : ∀ Φ : ℝ → Fin 2 → ℂ, (fun z' ↦ superchargeQ W Φ z' 0) = fun _ ↦ 0 := by
    intro Φ; ext z'; exact (superchargeQ_components W Φ z').1
  have hQ1 : ∀ Φ : ℝ → Fin 2 → ℂ,
      (fun z' ↦ superchargeQ W Φ z' 1) = susyOp W (fun z' ↦ Φ z' 0) := by
    intro Φ; ext z'; exact (superchargeQ_components W Φ z').2
  have hQP0 : ∀ Φ : ℝ → Fin 2 → ℂ,
      (fun z' ↦ superchargeQPartner W Φ z' 0) = susyPartnerOp W (fun z' ↦ Φ z' 1) := by
    intro Φ; ext z'; exact (superchargeQPartner_components W Φ z').1
  have hQP1 : ∀ Φ : ℝ → Fin 2 → ℂ, (fun z' ↦ superchargeQPartner W Φ z' 1) = fun _ ↦ 0 := by
    intro Φ; ext z'; exact (superchargeQPartner_components W Φ z').2
  have hdiag : ∀ Φ : ℝ → Fin 2 → ℂ, ∀ z : ℝ,
      susyGradedHamiltonian W Φ z 0 = susyPartnerOp W (susyOp W (fun z' ↦ Φ z' 0)) z ∧
        susyGradedHamiltonian W Φ z 1 = susyOp W (susyPartnerOp W (fun z' ↦ Φ z' 1)) z := by
    intro Φ z
    constructor
    · simp only [susyGradedHamiltonian_apply, (superchargeQ_components W _ z).1, zero_add,
        (superchargeQPartner_components W _ z).1, hQ1]
    · simp only [susyGradedHamiltonian_apply, (superchargeQPartner_components W _ z).2, add_zero,
        (superchargeQ_components W _ z).2, hQP0]
  refine ⟨?_, ?_, hdiag Ψ, ?_, ?_⟩
  · ext z i
    fin_cases i
    · exact (superchargeQ_components W _ z).1
    · simp only [Fin.mk_one, (superchargeQ_components W _ z).2, hQ0, susyOp_zero_fun,
        Pi.zero_apply]
  · ext z i
    fin_cases i
    · simp only [Fin.zero_eta, (superchargeQPartner_components W _ z).1, hQP1,
        susyPartnerOp_zero_fun, Pi.zero_apply]
    · exact (superchargeQPartner_components W _ z).2
  · ext z i
    fin_cases i
    · rw [Fin.zero_eta, (superchargeQ_components W _ z).1, (hdiag (superchargeQ W Ψ) z).1, hQ0]
      have hz0 : susyOp W (fun _ ↦ 0) = fun _ ↦ 0 := funext (susyOp_zero_fun W)
      rw [hz0, susyPartnerOp_zero_fun]
    · rw [Fin.mk_one, (superchargeQ_components W _ z).2, (hdiag (superchargeQ W Ψ) z).2, hQ1]
      have hh0 : (fun z' ↦ susyGradedHamiltonian W Ψ z' 0) =
          susyPartnerOp W (susyOp W (fun z' ↦ Ψ z' 0)) := by
        ext z'; exact (hdiag Ψ z').1
      rw [hh0]
  · ext z i
    fin_cases i
    · rw [Fin.zero_eta, (superchargeQPartner_components W _ z).1,
        (hdiag (superchargeQPartner W Ψ) z).1, hQP0]
      have hh1 : (fun z' ↦ susyGradedHamiltonian W Ψ z' 1) =
          susyOp W (susyPartnerOp W (fun z' ↦ Ψ z' 1)) := by
        ext z'; exact (hdiag Ψ z').2
      rw [hh1]
    · rw [Fin.mk_one, (superchargeQPartner_components W _ z).2,
        (hdiag (superchargeQPartner W Ψ) z).2, hQP1]
      have hz0 : susyPartnerOp W (fun _ ↦ 0) = fun _ ↦ 0 := funext (susyPartnerOp_zero_fun W)
      rw [hz0, susyOp_zero_fun]

/-! ### Riccati Partner Potentials and Operator Factorizations -/

/-- Factorization $\mathcal{O}\mathcal{O}^\dagger \psi = -\psi'' + (V^{(+)} - \Lambda)\psi$ with
$V^{(+)}(z) = W(z)^2 + W'(z) + \Lambda$ (, `Main.tex:211-217`). -/
theorem susyOp_comp_susyPartnerOp (Λ : ℝ) {W ψ : ℝ → ℂ}
    (hW : Differentiable ℝ W) (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ))
    (z : ℝ) :
    susyOp W (susyPartnerOp W ψ) z = partnerHamiltonianPlus Λ W ψ z := by
  have hfun : susyPartnerOp W ψ = fun t ↦ -deriv ψ t + W t * ψ t := by
    ext t; exact susyPartnerOp_apply W ψ t
  have hd1 : HasDerivAt (fun t ↦ -deriv ψ t) (-deriv (deriv ψ) z) z :=
    (hψ' z).hasDerivAt.neg
  have hd2 : HasDerivAt (fun t ↦ W t * ψ t) (deriv W z * ψ z + W z * deriv ψ z) z :=
    (hW z).hasDerivAt.mul (hψ z).hasDerivAt
  have hd : deriv (susyPartnerOp W ψ) z =
      -deriv (deriv ψ) z + (deriv W z * ψ z + W z * deriv ψ z) := by
    rw [hfun]
    exact (hd1.add hd2).deriv
  simp only [susyOp_apply, hd, susyPartnerOp_apply, partnerHamiltonianPlus_apply,
    partnerPotentialPlus_apply]
  ring

/-- Factorization $\mathcal{O}^\dagger\mathcal{O} \psi = -\psi'' + (V^{(-)} - \Lambda)\psi$ with
$V^{(-)}(z) = W(z)^2 - W'(z) + \Lambda$ (, `Main.tex:212-217`). -/
theorem susyPartnerOp_comp_susyOp (Λ : ℝ) {W ψ : ℝ → ℂ}
    (hW : Differentiable ℝ W) (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ))
    (z : ℝ) :
    susyPartnerOp W (susyOp W ψ) z = partnerHamiltonianMinus Λ W ψ z := by
  have hfun : susyOp W ψ = fun t ↦ deriv ψ t + W t * ψ t := by
    ext t; exact susyOp_apply W ψ t
  have hd1 : HasDerivAt (deriv ψ) (deriv (deriv ψ) z) z :=
    (hψ' z).hasDerivAt
  have hd2 : HasDerivAt (fun t ↦ W t * ψ t) (deriv W z * ψ z + W z * deriv ψ z) z :=
    (hW z).hasDerivAt.mul (hψ z).hasDerivAt
  have hd : deriv (susyOp W ψ) z =
      deriv (deriv ψ) z + (deriv W z * ψ z + W z * deriv ψ z) := by
    rw [hfun]
    exact (hd1.add hd2).deriv
  simp only [susyPartnerOp_apply, hd, susyOp_apply, partnerHamiltonianMinus_apply,
    partnerPotentialMinus_apply]
  ring

/-! ### Ground-State Zero Mode and Normalizability Asymptotics -/

private lemma hasDerivAt_susyGroundState {W : ℝ → ℂ} (hW : Continuous W) (c₀ : ℂ) (z : ℝ) :
    HasDerivAt (susyGroundState W c₀) (-W z * susyGroundState W c₀ z) z := by
  have hint : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, W t) (W z) z :=
    (hW.integral_hasStrictDerivAt 0 z).hasDerivAt
  have hexp := hint.neg.cexp.const_mul c₀
  have hfun : susyGroundState W c₀ =
      fun y ↦ c₀ * Complex.exp ((-fun u ↦ ∫ t in (0 : ℝ)..u, W t) y) := by
    ext y; simp [susyGroundState_apply]
  rw [hfun]
  convert hexp using 1
  ring

/-- Complete characterization of the zero-mode ODE $\mathcal{O}\psi = 0$ (`Main.tex:220-224`):
for continuous $W : \mathbb{R} \to \mathbb{C}$, $\psi_0(z) = c_0 \exp(-\int_0^z W(t)\,dt)$ is
differentiable and satisfies $\mathcal{O}\psi_0 = 0$, and conversely every differentiable solution
of $\mathcal{O}\psi = 0$ equals $\psi(0) \exp(-\int_0^z W(t)\,dt)$ (one-dimensional kernel). -/
theorem susyOp_eq_zero_iff_eq_susyGroundState {W : ℝ → ℂ} (hW : Continuous W) :
    (∀ c₀ : ℂ, Differentiable ℝ (susyGroundState W c₀) ∧
      ∀ z : ℝ, susyOp W (susyGroundState W c₀) z = 0) ∧
    (∀ ψ : ℝ → ℂ, Differentiable ℝ ψ →
      ((∀ z : ℝ, susyOp W ψ z = 0) ↔ ψ = susyGroundState W (ψ 0))) := by
  have hgs_diff : ∀ c₀ : ℂ, Differentiable ℝ (susyGroundState W c₀) := by
    intro c₀ z
    exact (hasDerivAt_susyGroundState hW c₀ z).differentiableAt
  have hgs_sol : ∀ c₀ : ℂ, ∀ z : ℝ, susyOp W (susyGroundState W c₀) z = 0 := by
    intro c₀ z
    simp only [susyOp_apply, (hasDerivAt_susyGroundState hW c₀ z).deriv]
    ring
  refine ⟨fun c₀ ↦ ⟨hgs_diff c₀, hgs_sol c₀⟩, ?_⟩
  intro ψ hψ
  constructor
  · intro hzero
    let F : ℝ → ℂ := fun z ↦ ψ z * Complex.exp (∫ t in (0 : ℝ)..z, W t)
    have hF_deriv : ∀ z : ℝ, HasDerivAt F 0 z := by
      intro z
      have hint : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, W t) (W z) z :=
        (hW.integral_hasStrictDerivAt 0 z).hasDerivAt
      have hprod := (hψ z).hasDerivAt.mul hint.cexp
      convert hprod using 1
      have hz := hzero z
      simp only [susyOp_apply] at hz
      linear_combination -(Complex.exp (∫ t in (0 : ℝ)..z, W t)) * hz
    have hF_diff : Differentiable ℝ F := fun z ↦ (hF_deriv z).differentiableAt
    have hF_zero : ∀ z : ℝ, deriv F z = 0 := fun z ↦ (hF_deriv z).deriv
    ext z
    have hconst : F z = F 0 := is_const_of_deriv_eq_zero hF_diff hF_zero z 0
    have hF0 : F 0 = ψ 0 := by
      simp [F]
    rw [hF0] at hconst
    calc
      ψ z = F z * Complex.exp (-∫ t in (0 : ℝ)..z, W t) := by
        simp only [F, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = susyGroundState W (ψ 0) z := by
        rw [hconst, susyGroundState_apply]
  · intro hψ_eq z
    rw [hψ_eq]
    exact hgs_sol (ψ 0) z

/-- When $W$ is differentiable, the ground state $\psi_0(z) = c_0 \exp(-\int_0^z W(t)\,dt)$ lies
in the kernel of the negative partner Hamiltonian $\mathcal{H}^{(-)} = -\partial_z^2 + V^{(-)} -
\Lambda$ (`Main.tex:220-224`). -/
theorem partnerHamiltonianMinus_susyGroundState_eq_zero (Λ : ℝ) {W : ℝ → ℂ}
    (hW : Differentiable ℝ W) (c₀ : ℂ) (z : ℝ) :
    partnerHamiltonianMinus Λ W (susyGroundState W c₀) z = 0 := by
  have hWc : Continuous W := hW.continuous
  have hgs_diff : Differentiable ℝ (susyGroundState W c₀) :=
    fun x ↦ (hasDerivAt_susyGroundState hWc c₀ x).differentiableAt
  have hderiv_eq : deriv (susyGroundState W c₀) = fun x ↦ -W x * susyGroundState W c₀ x := by
    ext x
    exact (hasDerivAt_susyGroundState hWc c₀ x).deriv
  have hgs_diff' : Differentiable ℝ (deriv (susyGroundState W c₀)) := by
    rw [hderiv_eq]
    exact hW.neg.mul hgs_diff
  rw [← susyPartnerOp_comp_susyOp Λ hW hgs_diff hgs_diff' z]
  have hzero : susyOp W (susyGroundState W c₀) = fun _ ↦ 0 := by
    ext x
    exact ((susyOp_eq_zero_iff_eq_susyGroundState hWc).1 c₀).2 x
  rw [hzero, susyPartnerOp_zero_fun]

/-- Asymptotic decay criterion for a real superpotential $W_{\mathbb{R}} : \mathbb{R} \to
\mathbb{R}$ (`Main.tex:225`): $\left\|\exp(-\int_0^z W_{\mathbb{R}}(t)\,dt)\right\| \to 0$ as
$z \to +\infty$ if and only if $\int_0^z W_{\mathbb{R}}(t)\,dt \to +\infty$. -/
theorem susyGroundState_tendsto_zero_iff_integral_atTop (WR : ℝ → ℝ) :
    Filter.Tendsto
        (fun z : ℝ ↦ ‖susyGroundState (fun t ↦ (WR t : ℂ)) 1 z‖) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun z : ℝ ↦ ∫ t in (0 : ℝ)..z, WR t) Filter.atTop Filter.atTop := by
  have hnorm : (fun z : ℝ ↦ ‖susyGroundState (fun t ↦ (WR t : ℂ)) 1 z‖) =
      fun z : ℝ ↦ Real.exp (-∫ t in (0 : ℝ)..z, WR t) := by
    ext z
    simp only [susyGroundState_apply, one_mul, intervalIntegral.integral_ofReal,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  rw [hnorm, Real.tendsto_exp_comp_nhds_zero]
  exact Filter.tendsto_neg_atBot_iff

/-! ### Intertwining Relations and Isospectral Eigenstate Transfer -/

/-- Intertwining identities $\mathcal{O}\mathcal{H}^{(-)} = \mathcal{H}^{(+)}\mathcal{O}$ and
$\mathcal{H}^{(-)}\mathcal{O}^\dagger = \mathcal{O}^\dagger\mathcal{H}^{(+)}$ (`Main.tex:226-227`)
for twice-differentiable superpotential $W$ and thrice-differentiable wavefunction $\psi$. -/
theorem susy_intertwining_identities (Λ : ℝ) {W ψ : ℝ → ℂ}
    (hW : Differentiable ℝ W) (hW' : Differentiable ℝ (deriv W))
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ))
    (hψ'' : Differentiable ℝ (deriv (deriv ψ))) (z : ℝ) :
    susyOp W (partnerHamiltonianMinus Λ W ψ) z =
        partnerHamiltonianPlus Λ W (susyOp W ψ) z ∧
      partnerHamiltonianMinus Λ W (susyPartnerOp W ψ) z =
        susyPartnerOp W (partnerHamiltonianPlus Λ W ψ) z := by
  have hOp_eq : susyOp W ψ = fun t ↦ deriv ψ t + W t * ψ t :=
    funext (susyOp_apply W ψ)
  have hOp_deriv_at : ∀ x : ℝ,
      HasDerivAt (susyOp W ψ) (deriv (deriv ψ) x + (deriv W x * ψ x + W x * deriv ψ x)) x := by
    intro x
    rw [hOp_eq]
    exact (hψ' x).hasDerivAt.add ((hW x).hasDerivAt.mul (hψ x).hasDerivAt)
  have hOp_diff : Differentiable ℝ (susyOp W ψ) := fun x ↦ (hOp_deriv_at x).differentiableAt
  have hOp_deriv_eq : deriv (susyOp W ψ) =
      fun x ↦ deriv (deriv ψ) x + (deriv W x * ψ x + W x * deriv ψ x) :=
    funext fun x ↦ (hOp_deriv_at x).deriv
  have hOp_diff' : Differentiable ℝ (deriv (susyOp W ψ)) := by
    rw [hOp_deriv_eq]
    exact hψ''.add ((hW'.mul hψ).add (hW.mul hψ'))
  have hPOp_eq : susyPartnerOp W ψ = fun t ↦ -deriv ψ t + W t * ψ t :=
    funext (susyPartnerOp_apply W ψ)
  have hPOp_deriv_at : ∀ x : ℝ,
      HasDerivAt (susyPartnerOp W ψ)
        (-deriv (deriv ψ) x + (deriv W x * ψ x + W x * deriv ψ x)) x := by
    intro x
    rw [hPOp_eq]
    exact (hψ' x).hasDerivAt.neg.add ((hW x).hasDerivAt.mul (hψ x).hasDerivAt)
  have hPOp_diff : Differentiable ℝ (susyPartnerOp W ψ) :=
    fun x ↦ (hPOp_deriv_at x).differentiableAt
  have hPOp_deriv_eq : deriv (susyPartnerOp W ψ) =
      fun x ↦ -deriv (deriv ψ) x + (deriv W x * ψ x + W x * deriv ψ x) :=
    funext fun x ↦ (hPOp_deriv_at x).deriv
  have hPOp_diff' : Differentiable ℝ (deriv (susyPartnerOp W ψ)) := by
    rw [hPOp_deriv_eq]
    exact hψ''.neg.add ((hW'.mul hψ).add (hW.mul hψ'))
  constructor
  · have hminus : partnerHamiltonianMinus Λ W ψ = susyPartnerOp W (susyOp W ψ) :=
      funext fun x ↦ (susyPartnerOp_comp_susyOp Λ hW hψ hψ' x).symm
    rw [hminus, susyOp_comp_susyPartnerOp Λ hW hOp_diff hOp_diff' z]
  · have hplus : partnerHamiltonianPlus Λ W ψ = susyOp W (susyPartnerOp W ψ) :=
      funext fun x ↦ (susyOp_comp_susyPartnerOp Λ hW hψ hψ' x).symm
    rw [hplus, susyPartnerOp_comp_susyOp Λ hW hPOp_diff hPOp_diff' z]

/-- Nonzero-eigenvalue isospectral transfer between $\mathcal{H}^{(-)}$ and $\mathcal{H}^{(+)}$
(`Main.tex:226-227`): $\mathcal{O}$ maps nonzero eigenstates of $\mathcal{H}^{(-)}$ with eigenvalue
$E \neq 0$ to nonzero eigenstates of $\mathcal{H}^{(+)}$ with the same eigenvalue $E$. -/
theorem susy_isospectral_eigenstate_transfer (Λ : ℝ) {E : ℂ} {W ψ : ℝ → ℂ}
    (hE : E ≠ 0) (hW : Differentiable ℝ W) (hW' : Differentiable ℝ (deriv W))
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ))
    (hψ'' : Differentiable ℝ (deriv (deriv ψ)))
    (heig : ∀ z : ℝ, partnerHamiltonianMinus Λ W ψ z = E * ψ z) (hne : ψ ≠ 0) :
    (∀ z : ℝ, partnerHamiltonianPlus Λ W (susyOp W ψ) z = E * susyOp W ψ z) ∧
      susyOp W ψ ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro z
    rw [← (susy_intertwining_identities Λ hW hW' hψ hψ' hψ'' z).1]
    have hfun : partnerHamiltonianMinus Λ W ψ = fun x ↦ E * ψ x := funext heig
    rw [hfun]
    simp only [susyOp_apply, deriv_const_mul_field]
    ring
  · intro hzero
    apply hne
    ext z
    have hz := heig z
    rw [← susyPartnerOp_comp_susyOp Λ hW hψ hψ' z, hzero] at hz
    have hpz : susyPartnerOp W 0 z = 0 := by simp [susyPartnerOp_apply]
    rw [hpz] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left hE

/-! ### Refractive-Index Riccati Equations and Complex Superpotential Splitting -/

/-- Equivalence between matching the optical potential $\varepsilon - k^2 (n^{(\pm)}/n_0)^2$ to the
Riccati partner potentials $V^{(\pm)} = W^2 \pm W' + \lambda$ and the refractive
index Riccati equations $k^2 (n^{(\pm)}/n_0)^2 = \varepsilon - \lambda - (W^2 \pm W')$. -/
theorem partnerIndex_riccati_iff (ε lam k n₀ : ℝ) (W nPlus nMinus : ℝ → ℂ) :
    ((∀ z : ℝ, partnerPotentialPlus lam W z = opticalPotential ε k n₀ nPlus z) ↔
      (∀ z : ℝ,
        (k : ℂ) ^ 2 * (nPlus z / (n₀ : ℂ)) ^ 2 =
          (ε : ℂ) - (lam : ℂ) - (W z ^ 2 + deriv W z))) ∧
    ((∀ z : ℝ, partnerPotentialMinus lam W z = opticalPotential ε k n₀ nMinus z) ↔
      (∀ z : ℝ,
        (k : ℂ) ^ 2 * (nMinus z / (n₀ : ℂ)) ^ 2 =
          (ε : ℂ) - (lam : ℂ) - (W z ^ 2 - deriv W z))) := by
  refine ⟨?_, ?_⟩ <;>
    (constructor <;> intro h z <;> have hz := h z <;>
      simp only [partnerPotentialPlus_apply, partnerPotentialMinus_apply,
        opticalPotential_apply] at hz ⊢ <;>
      linear_combination hz)

/-- Derivative and real/imaginary Riccati components of a complex superpotential
$W(z) = f(z) + i g(z)$ (, `Main.tex:244-248`). -/
theorem complexSuperpotential_riccati_re_im {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℝ) :
    deriv (complexSuperpotential f g) z =
        Complex.ofReal (deriv f z) + Complex.I * Complex.ofReal (deriv g z) ∧
      (complexSuperpotential f g z ^ 2 + deriv (complexSuperpotential f g) z).re =
        f z ^ 2 - g z ^ 2 + deriv f z ∧
      (complexSuperpotential f g z ^ 2 + deriv (complexSuperpotential f g) z).im =
        2 * f z * g z + deriv g z ∧
      (complexSuperpotential f g z ^ 2 - deriv (complexSuperpotential f g) z).re =
        f z ^ 2 - g z ^ 2 - deriv f z ∧
      (complexSuperpotential f g z ^ 2 - deriv (complexSuperpotential f g) z).im =
        2 * f z * g z - deriv g z := by
  have hdf : HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (Complex.ofReal (deriv f z)) z := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt z (hf z).hasDerivAt
  have hdg : HasDerivAt (fun t : ℝ ↦ Complex.I * (g t : ℂ))
      (Complex.I * Complex.ofReal (deriv g z)) z := by
    have hg0 : HasDerivAt (fun t : ℝ ↦ (g t : ℂ)) (Complex.ofReal (deriv g z)) z := by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt z (hg z).hasDerivAt
    exact hg0.const_mul Complex.I
  have hd : deriv (complexSuperpotential f g) z =
      Complex.ofReal (deriv f z) + Complex.I * Complex.ofReal (deriv g z) := by
    have hfun : complexSuperpotential f g = fun t ↦ (f t : ℂ) + Complex.I * (g t : ℂ) :=
      funext (complexSuperpotential_apply f g)
    rw [hfun]
    exact (hdf.add hdg).deriv
  have hsq : complexSuperpotential f g z ^ 2 =
      Complex.ofReal (f z ^ 2 - g z ^ 2) + Complex.I * Complex.ofReal (2 * f z * g z) := by
    rw [complexSuperpotential_apply]
    push_cast
    linear_combination (g z : ℂ) ^ 2 * Complex.I_sq
  have hplus : complexSuperpotential f g z ^ 2 + deriv (complexSuperpotential f g) z =
      Complex.ofReal (f z ^ 2 - g z ^ 2 + deriv f z) +
        Complex.I * Complex.ofReal (2 * f z * g z + deriv g z) := by
    rw [hsq, hd]
    push_cast
    ring
  have hminus : complexSuperpotential f g z ^ 2 - deriv (complexSuperpotential f g) z =
      Complex.ofReal (f z ^ 2 - g z ^ 2 - deriv f z) +
        Complex.I * Complex.ofReal (2 * f z * g z - deriv g z) := by
    rw [hsq, hd]
    push_cast
    ring
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · rw [hplus]; simp [-Complex.ofReal_pow]
  · rw [hplus]; simp [-Complex.ofReal_pow]
  · rw [hminus]; simp [-Complex.ofReal_pow]
  · rw [hminus]; simp [-Complex.ofReal_pow]

end Papers.arxiv_2212_01608
