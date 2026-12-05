module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.DifferentialOperators
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Generalised Calogero–Moser–Sutherland Hamiltonian and Identification with $L_{\mathbf{z}^2}$

This module constructs, under standard Lean axioms, the generalised rational-trigonometric
Calogero–Moser–Sutherland potential $V(x) = \sum_{\gamma \in R_+} g_\gamma
\sinh^{-2}\langle \gamma, x \rangle$ and Schrödinger operator $H = -\Delta + V(x)$ on
`cfg.regularLocus`, proves the operator identity $L_{\mathbf{z}^2} = -H$ for every modified
Baker–Akhiezer function $\psi(z, x)$ via the subleading homogeneous term of $P(z, x)$, deduces the
eigenfunction equation $H \psi(z, \cdot) = -\mathbf{z}^2 \psi(z, \cdot)$ and quantum integrability
$[H, L_p] = 0$, and exhibits an explicit non-degenerate rank-one $A_1$ instantiation.

## Main declarations

* `cmsPotential`, `analyticOnNhd_cmsPotential`, `cmsOperator`: generalised
  Calogero–Moser–Sutherland potential and holomorphic differential operator
  $H = -\Delta + \sum_{\gamma \in R_+} g_\gamma \sinh^{-2}\langle \gamma, x \rangle$ on
  `cfg.regularLocus`.
* `bakerAkhiezerDiffOp_normSq`, `cmsOperator_apply_bakerAkhiezer`,
  `commute_cmsOperator_bakerAkhiezerDiffOp`: identification $L_{\mathbf{z}^2} = -H$, eigenfunction
  equation $H \psi = -\mathbf{z}^2 \psi$, and commutativity $[H, L_p] = 0$ for all
  $p \in \mathcal{R}$.
* `exists_rankOne_bakerAkhiezer_cms`: non-degenerate rank-one $A_1$ instantiation of the modified
  Baker–Akhiezer function, differential operator ring, and generalised CMS operator.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

*  (line 512): `cmsPotential`, `analyticOnNhd_cmsPotential`, `cmsOperator`.
*  (lines 515–523):
  `bakerAkhiezerDiffOp_normSq`, `cmsOperator_apply_bakerAkhiezer`,
  `commute_cmsOperator_bakerAkhiezerDiffOp`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Generalised CMS Operator and Identification with $L_{\mathbf{z}^2}$ -/

section GeneralisedCMS

private lemma totalDegree_C_mul_le {n : ℕ} (c : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.C c * q).totalDegree ≤ q.totalDegree := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.totalDegree_smul_le c q

/-- Potential $V(x) = \sum_{\gamma \in R_+} g_\gamma \sinh^{-2}\langle \gamma, x \rangle$ of the
generalised rational-trigonometric Calogero–Moser–Sutherland operator on `cfg.regularLocus`. -/
noncomputable def cmsPotential {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ) : ℂ :=
  ∑ γ ∈ cfg.posRoots, cfg.couplingConst γ / Complex.sinh (bilinPair γ x) ^ 2

/-- Definitional expansion of `cmsPotential`. -/
theorem cmsPotential_def {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ) :
    cmsPotential cfg x =
      ∑ γ ∈ cfg.posRoots, cfg.couplingConst γ / Complex.sinh (bilinPair γ x) ^ 2 := by rfl

private lemma analyticOnNhd_sinh_bilinPair {n : ℕ} (γ : Fin n → ℂ) :
    AnalyticOnNhd ℂ (fun x ↦ Complex.sinh (bilinPair γ x)) univ := by
  have heq : (fun x ↦ Complex.sinh (bilinPair γ x)) =
      fun x ↦ (Complex.exp (bilinPair γ x) - Complex.exp (-bilinPair γ x)) / 2 := by
    ext x; have h := Complex.two_sinh (bilinPair γ x); linear_combination h / 2
  rw [heq]
  have h1 : AnalyticOnNhd ℂ (fun x ↦ Complex.exp (bilinPair γ x)) univ :=
    (analyticOnNhd_bilinPair_right γ).cexp
  have h2 : AnalyticOnNhd ℂ (fun x ↦ Complex.exp (-bilinPair γ x)) univ :=
    ((analyticOnNhd_bilinPair_right γ).neg).cexp
  exact (h1.sub h2).div (analyticOnNhd_const (v := (2 : ℂ))) fun _ _ ↦ two_ne_zero

private lemma analyticOnNhd_cosh_bilinPair {n : ℕ} (γ : Fin n → ℂ) :
    AnalyticOnNhd ℂ (fun x ↦ Complex.cosh (bilinPair γ x)) univ := by
  have heq : (fun x ↦ Complex.cosh (bilinPair γ x)) =
      fun x ↦ (Complex.exp (bilinPair γ x) + Complex.exp (-bilinPair γ x)) / 2 := by
    ext x; have h := Complex.two_cosh (bilinPair γ x); linear_combination h / 2
  rw [heq]
  have h1 : AnalyticOnNhd ℂ (fun x ↦ Complex.exp (bilinPair γ x)) univ :=
    (analyticOnNhd_bilinPair_right γ).cexp
  have h2 : AnalyticOnNhd ℂ (fun x ↦ Complex.exp (-bilinPair γ x)) univ :=
    ((analyticOnNhd_bilinPair_right γ).neg).cexp
  exact (h1.add h2).div (analyticOnNhd_const (v := (2 : ℂ))) fun _ _ ↦ two_ne_zero

/-- The generalised CMS potential `cmsPotential cfg` is complex-analytic on `cfg.regularLocus`. -/
theorem analyticOnNhd_cmsPotential {n : ℕ} (cfg : RootConfig n) :
    AnalyticOnNhd ℂ (cmsPotential cfg) cfg.regularLocus := fun x hx ↦
  Finset.analyticAt_fun_sum cfg.posRoots fun γ hγ ↦
    analyticAt_const.div ((analyticOnNhd_sinh_bilinPair γ x (mem_univ x)).pow 2)
      (pow_ne_zero 2 (cfg.mem_regularLocus.mp hx γ hγ))

/-- Generalised Calogero–Moser–Sutherland Hamiltonian
$H = -\Delta + \sum_{\gamma \in R_+} g_\gamma \sinh^{-2}\langle \gamma, x \rangle$ in
`HolomorphicPDO n cfg.regularLocus`. -/
noncomputable def cmsOperator {n : ℕ} (cfg : RootConfig n) :
    HolomorphicPDO n cfg.regularLocus :=
  -laplacianPDO cfg.regularLocus +
    potentialPDO cfg.regularLocus (cmsPotential cfg)
      (by rw [cfg.isOpen_regularLocus.interior_eq]; exact analyticOnNhd_cmsPotential cfg)

/-- Definitional expansion of `cmsOperator`. -/
theorem cmsOperator_def {n : ℕ} (cfg : RootConfig n) :
    cmsOperator cfg = -laplacianPDO cfg.regularLocus +
      potentialPDO cfg.regularLocus (cmsPotential cfg)
        (by rw [cfg.isOpen_regularLocus.interior_eq]; exact analyticOnNhd_cmsPotential cfg) := by
  rfl

private lemma partialDeriv_cosh_bilinPair {n : ℕ} (γ : Fin n → ℂ) (i : Fin n) (x : Fin n → ℂ) :
    TauCeti.partialDeriv i (fun y ↦ Complex.cosh (bilinPair γ y)) x =
      γ i * Complex.sinh (bilinPair γ x) := by
  have heq : (fun y ↦ Complex.cosh (bilinPair γ y)) =
      fun y ↦ (Complex.exp (bilinPair γ y) + Complex.exp (bilinPair (-γ) y)) * (2⁻¹ : ℂ) := by
    ext y; have h := Complex.two_cosh (bilinPair γ y)
    rw [bilinPair_neg_left]; linear_combination h / 2
  have h1 : AnalyticOnNhd ℂ (fun y ↦ Complex.exp (bilinPair γ y)) univ :=
    (analyticOnNhd_bilinPair_right γ).cexp
  have h2 : AnalyticOnNhd ℂ (fun y ↦ Complex.exp (bilinPair (-γ) y)) univ :=
    (analyticOnNhd_bilinPair_right (-γ)).cexp
  have h12 : AnalyticOnNhd ℂ
      (fun y ↦ Complex.exp (bilinPair γ y) + Complex.exp (bilinPair (-γ) y)) univ := h1.add h2
  have hm := partialDeriv_mul_of_isOpen h12 (analyticOnNhd_const (v := (2⁻¹ : ℂ))) i (mem_univ x)
  have hc0 : TauCeti.partialDeriv i (fun _ : Fin n → ℂ ↦ (2⁻¹ : ℂ)) x = 0 := by
    simp [TauCeti.partialDeriv_apply]
  rw [partialDeriv_congr_of_isOpen isOpen_univ i (fun y _ ↦ congrFun heq y) (mem_univ x), hm,
    hc0, mul_zero, add_zero, partialDeriv_add_of_isOpen h1 h2 i (mem_univ x),
    partialDeriv_exp_bilinPair, partialDeriv_exp_bilinPair]
  have hs := Complex.two_sinh (bilinPair γ x)
  dsimp only
  rw [bilinPair_neg_left]
  simp only [Pi.neg_apply]
  linear_combination -(γ i / 2) * hs

private lemma partialDeriv_sinh_bilinPair {n : ℕ} (γ : Fin n → ℂ) (i : Fin n) (x : Fin n → ℂ) :
    TauCeti.partialDeriv i (fun y ↦ Complex.sinh (bilinPair γ y)) x =
      γ i * Complex.cosh (bilinPair γ x) := by
  have heq : (fun y ↦ Complex.sinh (bilinPair γ y)) =
      fun y ↦ (Complex.exp (bilinPair γ y) - Complex.exp (bilinPair (-γ) y)) * (2⁻¹ : ℂ) := by
    ext y; have h := Complex.two_sinh (bilinPair γ y)
    rw [bilinPair_neg_left]; linear_combination h / 2
  have h1 : AnalyticOnNhd ℂ (fun y ↦ Complex.exp (bilinPair γ y)) univ :=
    (analyticOnNhd_bilinPair_right γ).cexp
  have h2 : AnalyticOnNhd ℂ (fun y ↦ Complex.exp (bilinPair (-γ) y)) univ :=
    (analyticOnNhd_bilinPair_right (-γ)).cexp
  have h12 : AnalyticOnNhd ℂ
      (fun y ↦ Complex.exp (bilinPair γ y) - Complex.exp (bilinPair (-γ) y)) univ := h1.sub h2
  have hm := partialDeriv_mul_of_isOpen h12 (analyticOnNhd_const (v := (2⁻¹ : ℂ))) i (mem_univ x)
  have hc0 : TauCeti.partialDeriv i (fun _ : Fin n → ℂ ↦ (2⁻¹ : ℂ)) x = 0 := by
    simp [TauCeti.partialDeriv_apply]
  rw [partialDeriv_congr_of_isOpen isOpen_univ i (fun y _ ↦ congrFun heq y) (mem_univ x), hm,
    hc0, mul_zero, add_zero]
  have hsub : TauCeti.partialDeriv i
      (fun y ↦ Complex.exp (bilinPair γ y) - Complex.exp (bilinPair (-γ) y)) x =
      TauCeti.partialDeriv i (fun y ↦ Complex.exp (bilinPair γ y)) x -
        TauCeti.partialDeriv i (fun y ↦ Complex.exp (bilinPair (-γ) y)) x := by
    rw [TauCeti.partialDeriv_apply,
      show (fun y ↦ Complex.exp (bilinPair γ y) - Complex.exp (bilinPair (-γ) y)) =
        (fun y ↦ Complex.exp (bilinPair γ y)) - (fun y ↦ Complex.exp (bilinPair (-γ) y)) from rfl,
      fderiv_sub (h1 x (mem_univ x)).differentiableAt (h2 x (mem_univ x)).differentiableAt]
    simp [TauCeti.partialDeriv_apply]
  rw [hsub, partialDeriv_exp_bilinPair, partialDeriv_exp_bilinPair]
  have hc := Complex.two_cosh (bilinPair γ x)
  dsimp only
  rw [bilinPair_neg_left]
  simp only [Pi.neg_apply]
  linear_combination -(γ i / 2) * hc

private lemma partialDeriv_coth_bilinPair {n : ℕ} (γ : Fin n → ℂ) (i : Fin n) {x : Fin n → ℂ}
    (hsinh : Complex.sinh (bilinPair γ x) ≠ 0) :
    TauCeti.partialDeriv i
        (fun y ↦ Complex.cosh (bilinPair γ y) / Complex.sinh (bilinPair γ y)) x =
      -γ i / Complex.sinh (bilinPair γ x) ^ 2 := by
  let U := {y : Fin n → ℂ | Complex.sinh (bilinPair γ y) ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage
    (continuousOn_univ.mp (analyticOnNhd_sinh_bilinPair γ).continuousOn)
  have hinv_anal : AnalyticOnNhd ℂ (fun y ↦ (Complex.sinh (bilinPair γ y))⁻¹) U := fun y hy ↦
    (analyticOnNhd_sinh_bilinPair γ y (mem_univ y)).inv hy
  have hquot : EqOn (fun y ↦ Complex.cosh (bilinPair γ y) / Complex.sinh (bilinPair γ y))
      (fun y ↦ Complex.cosh (bilinPair γ y) * (Complex.sinh (bilinPair γ y))⁻¹) U :=
    fun _ _ ↦ div_eq_mul_inv _ _
  have hinv_deriv : TauCeti.partialDeriv i (fun y ↦ (Complex.sinh (bilinPair γ y))⁻¹) x =
      -(γ i * Complex.cosh (bilinPair γ x)) / Complex.sinh (bilinPair γ x) ^ 2 := by
    have h1 := partialDeriv_mul_of_isOpen (analyticOnNhd_sinh_bilinPair γ |>.mono (subset_univ U))
      hinv_anal i hsinh
    have hone : EqOn (fun y ↦ Complex.sinh (bilinPair γ y) * (Complex.sinh (bilinPair γ y))⁻¹)
        (fun _ ↦ 1) U := fun _ hy ↦ mul_inv_cancel₀ hy
    rw [partialDeriv_congr_of_isOpen hU i hone hsinh, partialDeriv_sinh_bilinPair] at h1
    have hc0 : TauCeti.partialDeriv i (fun _ : Fin n → ℂ ↦ (1 : ℂ)) x = 0 := by
      simp [TauCeti.partialDeriv_apply]
    rw [hc0] at h1
    have hsolve : Complex.sinh (bilinPair γ x) *
        TauCeti.partialDeriv i (fun y ↦ (Complex.sinh (bilinPair γ y))⁻¹) x =
        -(γ i * Complex.cosh (bilinPair γ x)) * (Complex.sinh (bilinPair γ x))⁻¹ := by
      calc Complex.sinh (bilinPair γ x) *
            TauCeti.partialDeriv i (fun y ↦ (Complex.sinh (bilinPair γ y))⁻¹) x
          = (γ i * Complex.cosh (bilinPair γ x) * (Complex.sinh (bilinPair γ x))⁻¹ +
              Complex.sinh (bilinPair γ x) *
                TauCeti.partialDeriv i (fun y ↦ (Complex.sinh (bilinPair γ y))⁻¹) x) -
              γ i * Complex.cosh (bilinPair γ x) * (Complex.sinh (bilinPair γ x))⁻¹ := by ring
        _ = -(γ i * Complex.cosh (bilinPair γ x)) * (Complex.sinh (bilinPair γ x))⁻¹ := by
              rw [← h1]; ring
    calc TauCeti.partialDeriv i (fun y ↦ (Complex.sinh (bilinPair γ y))⁻¹) x
        = (Complex.sinh (bilinPair γ x))⁻¹ *
            (Complex.sinh (bilinPair γ x) *
              TauCeti.partialDeriv i (fun y ↦ (Complex.sinh (bilinPair γ y))⁻¹) x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsinh, one_mul]
      _ = -(γ i * Complex.cosh (bilinPair γ x)) / Complex.sinh (bilinPair γ x) ^ 2 := by
          rw [hsolve]; field_simp [hsinh]
  rw [partialDeriv_congr_of_isOpen hU i hquot hsinh,
    partialDeriv_mul_of_isOpen ((analyticOnNhd_cosh_bilinPair γ).mono (subset_univ U))
      hinv_anal i hsinh,
    partialDeriv_cosh_bilinPair, hinv_deriv]
  have hid := Complex.cosh_sq_sub_sinh_sq (bilinPair γ x)
  have h1 : γ i * Complex.sinh (bilinPair γ x) * (Complex.sinh (bilinPair γ x))⁻¹ +
      Complex.cosh (bilinPair γ x) *
        (-(γ i * Complex.cosh (bilinPair γ x)) / Complex.sinh (bilinPair γ x) ^ 2) =
      -γ i * (Complex.cosh (bilinPair γ x) ^ 2 - Complex.sinh (bilinPair γ x) ^ 2) /
        Complex.sinh (bilinPair γ x) ^ 2 := by
    field_simp [hsinh]; ring
  rw [h1, hid]; ring

private lemma dotLinearForm_eq_sum_C_mul_X {n : ℕ} (γ : Fin n → ℂ) :
    MvPolynomial.dotLinearForm γ = ∑ i : Fin n, MvPolynomial.C (γ i) * MvPolynomial.X i := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_dotLinearForm_eq_bilinPair, bilinPair_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- **Identification of $L_{\mathbf{z}^2}$ with $-H$**: for any modified Baker–Akhiezer function
`ψ` of configuration `cfg`, the differential operator `bakerAkhiezerDiffOp cfg hψ` evaluated at
`MvPolynomial.normSq (Fin n) ℂ` equals `-cmsOperator cfg`. -/
theorem bakerAkhiezerDiffOp_normSq {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ) :
    bakerAkhiezerDiffOp cfg hψ
        ⟨MvPolynomial.normSq (Fin n) ℂ, normSq_mem_quasiInvariantPolySubring cfg⟩ =
      -cmsOperator cfg := by
  symm
  refine bakerAkhiezerDiffOp_eq_of_apply cfg hψ _ fun z x hx ↦ ?_
  let P := bakerAkhiezerPoly cfg ψ
  have hP_anal := analyticOnNhd_coeff_bakerAkhiezerPoly hψ
  have hP_deg : ∀ y ∈ cfg.regularLocus, (P y).totalDegree ≤ cfg.degSum :=
    fun _ hy ↦ bakerAkhiezerPoly_totalDegree_le hψ hy
  have hneg_cms : -cmsOperator cfg =
      laplacianPDO cfg.regularLocus -
        potentialPDO cfg.regularLocus (cmsPotential cfg)
          (by rw [cfg.isOpen_regularLocus.interior_eq]; exact analyticOnNhd_cmsPotential cfg) := by
    rw [cmsOperator_def, neg_add, neg_neg, sub_eq_add_neg]
  have hlap_act : ∀ u : Fin n → ℂ, ∀ y ∈ cfg.regularLocus,
      (laplacianPDO cfg.regularLocus).apply (fun w ↦ ψ u w) y =
        MvPolynomial.eval u
          (∑ i : Fin n, conjDeriv (cfg.degSum + 1) i (conjDeriv cfg.degSum i P) y) *
          Complex.exp (bilinPair u y) := by
    intro u y hy
    rw [laplacianPDO_def, HolomorphicPDO.sum_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, HolomorphicPDO.mul_apply_of_isOpen cfg.isOpen_regularLocus _ _
      (analyticOnNhd_bakerAkhiezer_right hψ u) hy,
      partialDerivPDO_apply_of_isOpen cfg.isOpen_regularLocus i _ hy]
    have heq1 : EqOn ((partialDerivPDO cfg.regularLocus i).apply (fun w ↦ ψ u w))
        (fun w ↦ MvPolynomial.eval u (conjDeriv cfg.degSum i P w) * Complex.exp (bilinPair u w))
        cfg.regularLocus := fun w hw ↦ by
      rw [partialDerivPDO_apply_of_isOpen cfg.isOpen_regularLocus i _ hw,
        partialDeriv_congr_of_isOpen cfg.isOpen_regularLocus i
          (fun _ hu ↦ eval_bakerAkhiezerPoly_mul_exp hψ hu u) hw,
        partialDeriv_eval_mul_exp cfg.isOpen_regularLocus hP_anal hP_deg i u hw]
    rw [partialDeriv_congr_of_isOpen cfg.isOpen_regularLocus i heq1 hy,
      partialDeriv_eval_mul_exp cfg.isOpen_regularLocus
        (analyticOnNhd_coeff_conjDeriv cfg.isOpen_regularLocus cfg.degSum i hP_anal)
        (fun _ hw ↦ totalDegree_conjDeriv_le hP_deg i hw) i u hy]
  let D : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun y ↦
    (∑ i : Fin n, conjDeriv (cfg.degSum + 1) i (conjDeriv cfg.degSum i P) y) -
      MvPolynomial.C (cmsPotential cfg y) * P y -
      MvPolynomial.normSq (Fin n) ℂ * P y
  have hexpand : ∀ i : Fin n,
      conjDeriv (cfg.degSum + 1) i (conjDeriv cfg.degSum i P) x =
        coeffPartialDeriv (cfg.degSum + 1) i (coeffPartialDeriv cfg.degSum i P) x +
          MvPolynomial.C 2 * (MvPolynomial.X i * coeffPartialDeriv cfg.degSum i P x) +
          MvPolynomial.X i ^ 2 * P x := fun i ↦
    conjDeriv_conjDeriv_eq cfg.isOpen_regularLocus hP_anal hP_deg i hx
  have hD_eq : D x =
      (∑ i : Fin n,
        coeffPartialDeriv (cfg.degSum + 1) i (coeffPartialDeriv cfg.degSum i P) x) +
      MvPolynomial.C 2 *
        (∑ i : Fin n, MvPolynomial.X i * coeffPartialDeriv cfg.degSum i P x) -
      MvPolynomial.C (cmsPotential cfg x) * P x := by
    dsimp only [D]
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← MvPolynomial.normSq_def]
    ring
  have hD_zero : D x = 0 := by
    by_cases hd0 : cfg.degSum = 0
    · have hempty : cfg.posRoots = ∅ := by
        by_contra hne
        have := cfg.one_le_degSum_of_posRoots_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
        omega
      have hV0 : cmsPotential cfg x = 0 := by simp [cmsPotential_def, hempty]
      have hP_const : ∀ w ∈ cfg.regularLocus, P w = cfg.topHomogeneous := fun w hw ↦ by
        ext ν
        by_cases hν0 : ν = 0
        · subst hν0
          have hcomp := bakerAkhiezerPoly_homogeneousComponent hψ hw
          rw [hd0] at hcomp
          simpa [MvPolynomial.coeff_homogeneousComponent] using
            congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff 0) hcomp
        · have hpos : 0 < ν.degree := by
            by_contra hle
            have h0 : ν.degree = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hle)
            apply hν0
            ext i
            rw [Finsupp.zero_apply]
            have hle_i : ν i ≤ ν.degree := by
              rw [Finsupp.degree_apply]
              by_cases hi : i ∈ ν.support
              · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
              · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
            omega
          have h1 : (P w).coeff ν = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt
            (by rw [← Finsupp.degree_apply]; have := hP_deg w hw; omega)
          have h2 : cfg.topHomogeneous.coeff ν = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt
            (by rw [← Finsupp.degree_apply, cfg.totalDegree_topHomogeneous]; omega)
          rw [h1, h2]
      have h1_on : ∀ y ∈ cfg.regularLocus, ∀ i : Fin n, coeffPartialDeriv cfg.degSum i P y = 0 :=
        fun y hy i ↦
          coeffPartialDeriv_eq_zero_of_eqOn_const cfg.isOpen_regularLocus cfg.degSum hP_const i hy
      have h1_0 : ∀ i : Fin n, coeffPartialDeriv cfg.degSum i P x = 0 := h1_on x hx
      have h2_0 : ∀ i : Fin n,
          coeffPartialDeriv (cfg.degSum + 1) i (coeffPartialDeriv cfg.degSum i P) x = 0 :=
        fun i ↦ coeffPartialDeriv_eq_zero_of_eqOn_const cfg.isOpen_regularLocus
          (cfg.degSum + 1) (fun y hy ↦ h1_on y hy i) i hx
      rw [hD_eq]; simp [hV0, h1_0, h2_0]
    · have hN_pos : 1 ≤ cfg.degSum := Nat.pos_of_ne_zero hd0
      have hcpd1_le : ∀ y ∈ cfg.regularLocus, ∀ i : Fin n,
          (coeffPartialDeriv cfg.degSum i P y).totalDegree ≤ cfg.degSum - 1 := fun y hy i ↦
        totalDegree_coeffPartialDeriv_le_sub_one_of_homogeneousComponent_const
          cfg.isOpen_regularLocus hN_pos hP_deg
          (fun _ hw ↦ bakerAkhiezerPoly_homogeneousComponent hψ hw) i hy
      have hcpd2_le : ∀ i : Fin n,
          (coeffPartialDeriv (cfg.degSum + 1) i (coeffPartialDeriv cfg.degSum i P) x).totalDegree ≤
            cfg.degSum - 1 := fun i ↦
        totalDegree_coeffPartialDeriv_le_of_deg_le cfg.isOpen_regularLocus (cfg.degSum + 1)
          (fun y hy ↦ hcpd1_le y hy i) i hx
      have hD_inv : IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts
          (fun w ↦ MvPolynomial.eval w (D x) * Complex.exp (bilinPair w x)) := by
        intro α hα s hs w hw
        have heval_D : ∀ u : Fin n → ℂ,
            MvPolynomial.eval u (D x) * Complex.exp (bilinPair u x) =
              (-cmsOperator cfg).apply (fun y ↦ ψ u y) x -
                MvPolynomial.eval u (MvPolynomial.normSq (Fin n) ℂ) * ψ u x := fun u ↦ by
          rw [hneg_cms, HolomorphicPDO.sub_apply, hlap_act u x hx,
            potentialPDO_apply_of_isOpen cfg.isOpen_regularLocus _ (analyticOnNhd_cmsPotential cfg)
              _ hx,
            eval_bakerAkhiezerPoly_mul_exp hψ hx u]
          dsimp only [D]; simp only [map_sub, map_mul, MvPolynomial.eval_C]; ring
        have hqi := isQuasiInvariant_apply_bakerAkhiezer hψ (-cmsOperator cfg) x α hα s hs w hw
        have hnsq := normSq_mem_quasiInvariantPolySubring cfg α hα s hs w hw
        have hba := ((isBakerAkhiezer_iff cfg ψ).mp hψ x hx).2 α hα s hs w hw
        dsimp only at hqi hnsq hba ⊢
        rw [heval_D (w + (s : ℂ) • α), heval_D (w - (s : ℂ) • α), hqi, hnsq, hba]
      have hD_deg : (D x).totalDegree ≤ cfg.degSum := by
        rw [hD_eq]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
              (hcpd2_le i).trans (Nat.sub_le _ _)))
            ((totalDegree_C_mul_le _ _).trans
              ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ by
                refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                have hXi : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 :=
                  (MvPolynomial.isHomogeneous_X ℂ i).totalDegree_le
                have h1 := hcpd1_le x hx i
                omega)))))
          ((totalDegree_C_mul_le _ _).trans (hP_deg x hx)))
      have hcomp_D : (D x).homogeneousComponent cfg.degSum = 0 := by
        rw [hD_eq, map_sub, map_add,
          MvPolynomial.homogeneousComponent_eq_zero cfg.degSum _
            ((MvPolynomial.totalDegree_finsetSum _ _).trans_lt
              ((Finset.sup_lt_iff hN_pos).mpr fun i _ ↦
                (hcpd2_le i).trans_lt (Nat.sub_lt hN_pos zero_lt_one))),
          zero_add, MvPolynomial.homogeneousComponent_C_mul,
          MvPolynomial.homogeneousComponent_C_mul,
          bakerAkhiezerPoly_homogeneousComponent hψ hx]
        have hcpd_comp : ∀ i : Fin n,
            (coeffPartialDeriv cfg.degSum i P x).homogeneousComponent (cfg.degSum - 1) =
              ∑ γ ∈ cfg.posRoots,
                MvPolynomial.C ((cfg.couplingConst γ / 2) *
                  (γ i / Complex.sinh (bilinPair γ x) ^ 2)) * rootQuotientPoly cfg γ := by
          intro i
          ext μ
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
          by_cases hμ : μ.degree = cfg.degSum - 1
          · simp only [hμ, ↓reduceIte]
            rw [coeff_coeffPartialDeriv_of_deg_le cfg.isOpen_regularLocus hP_deg i hx μ]
            have hsub_on : EqOn (fun y ↦ (P y).coeff μ)
                (fun y ↦ (subleadingModelPoly cfg y).coeff μ) cfg.regularLocus := fun y hy ↦ by
              have hsub := homogeneousComponent_bakerAkhiezerPoly_degSum_sub_one hN_pos hψ hy
              have hc := congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff μ) hsub
              simpa [MvPolynomial.coeff_homogeneousComponent, hμ] using hc
            rw [partialDeriv_congr_of_isOpen cfg.isOpen_regularLocus i hsub_on hx]
            have hexp_sub : (fun y ↦ (subleadingModelPoly cfg y).coeff μ) =
                fun y ↦ ∑ γ ∈ cfg.posRoots,
                  -(cfg.couplingConst γ / 2 * (rootQuotientPoly cfg γ).coeff μ) *
                    (Complex.cosh (bilinPair γ y) / Complex.sinh (bilinPair γ y)) := by
              ext y
              rw [subleadingModelPoly_def, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
                MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              rw [MvPolynomial.coeff_C_mul]; ring
            rw [hexp_sub, partialDeriv_sum_of_isOpen cfg.posRoots (fun γ hγ ↦ ?_) i hx]
            · refine Finset.sum_congr rfl fun γ hγ ↦ ?_
              let cγ : ℂ := -(cfg.couplingConst γ / 2 * (rootQuotientPoly cfg γ).coeff μ)
              have hcoth_anal : AnalyticOnNhd ℂ
                  (fun y ↦ Complex.cosh (bilinPair γ y) / Complex.sinh (bilinPair γ y))
                  cfg.regularLocus := fun y hy ↦
                (analyticOnNhd_cosh_bilinPair γ y (mem_univ y)).div
                  (analyticOnNhd_sinh_bilinPair γ y (mem_univ y))
                  (cfg.mem_regularLocus.mp hy γ hγ)
              have hconst := partialDeriv_mul_of_isOpen (analyticOnNhd_const (v := cγ))
                hcoth_anal i hx
              have hc0 : TauCeti.partialDeriv i (fun _ : Fin n → ℂ ↦ cγ) x = 0 := by
                simp [TauCeti.partialDeriv_apply]
              rw [hc0, zero_mul, zero_add] at hconst
              dsimp only [cγ] at hconst
              rw [hconst, partialDeriv_coth_bilinPair γ i (cfg.mem_regularLocus.mp hx γ hγ)]
              simp only [MvPolynomial.coeff_C_mul]; ring
            · let cγ : ℂ := -(cfg.couplingConst γ / 2 * (rootQuotientPoly cfg γ).coeff μ)
              exact (analyticOnNhd_const (v := cγ)).mul fun y hy ↦
                (analyticOnNhd_cosh_bilinPair γ y (mem_univ y)).div
                  (analyticOnNhd_sinh_bilinPair γ y (mem_univ y))
                  (cfg.mem_regularLocus.mp hy γ hγ)
          · simp only [hμ, ↓reduceIte]
            symm; refine Finset.sum_eq_zero fun γ _ ↦ ?_
            rw [MvPolynomial.coeff_C_mul,
              (isHomogeneous_rootQuotientPoly cfg γ).coeff_eq_zero hμ, mul_zero]
        have hsum_comp : (∑ i : Fin n,
            MvPolynomial.X i * coeffPartialDeriv cfg.degSum i P x).homogeneousComponent
              cfg.degSum =
            ∑ i : Fin n, MvPolynomial.X i *
              (coeffPartialDeriv cfg.degSum i P x).homogeneousComponent (cfg.degSum - 1) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have heqN : (cfg.degSum - 1) + 1 = cfg.degSum := Nat.sub_add_cancel hN_pos
          nth_rw 1 [← heqN]
          exact homogeneousComponent_X_mul i _ (cfg.degSum - 1)
        rw [hsum_comp]
        simp_rw [hcpd_comp, Finset.mul_sum]
        rw [Finset.sum_comm, sub_eq_zero, cmsPotential_def, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ hγ ↦ ?_
        have hterm : (∑ i : Fin n,
            MvPolynomial.C (2 : ℂ) * (MvPolynomial.X i *
              (MvPolynomial.C ((cfg.couplingConst γ / 2) *
                (γ i / Complex.sinh (bilinPair γ x) ^ 2)) * rootQuotientPoly cfg γ))) =
            MvPolynomial.C (Complex.sinh (bilinPair γ x) ^ 2)⁻¹ *
              (MvPolynomial.C (cfg.couplingConst γ) *
                (MvPolynomial.dotLinearForm γ * rootQuotientPoly cfg γ)) := by
          rw [dotLinearForm_eq_sum_C_mul_X, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [div_eq_mul_inv (cfg.couplingConst γ) 2,
            div_eq_mul_inv (γ i) (Complex.sinh (bilinPair γ x) ^ 2)]
          simp only [map_mul]
          have h2half : (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin n) ℂ) *
              MvPolynomial.C (2 : ℂ)⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
          linear_combination MvPolynomial.X i * rootQuotientPoly cfg γ * MvPolynomial.C (γ i) *
            MvPolynomial.C (Complex.sinh (bilinPair γ x) ^ 2)⁻¹ *
            MvPolynomial.C (cfg.couplingConst γ) * h2half
        rw [hterm, couplingConst_mul_dotLinearForm_mul_rootQuotientPoly cfg hγ,
          ← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (cfg.couplingConst γ)]
      have hD_lt : (D x).totalDegree < cfg.degSum := by
        by_contra hge; push Not at hge
        have heq : (D x).totalDegree = cfg.degSum := le_antisymm hD_deg hge
        have hne := MvPolynomial.homogeneousComponent_totalDegree_ne_zero (D x)
          (fun h0 ↦ by rw [h0, MvPolynomial.totalDegree_zero] at heq; exact hd0 heq.symm)
        rw [heq, hcomp_D] at hne; exact hne rfl
      exact eq_zero_of_isQuasiInvariant_of_totalDegree_lt cfg hx hD_lt hD_inv
  have hact_diff : (-cmsOperator cfg).apply (fun y ↦ ψ z y) x -
      MvPolynomial.eval z (MvPolynomial.normSq (Fin n) ℂ) * ψ z x = 0 := by
    rw [hneg_cms, HolomorphicPDO.sub_apply, hlap_act z x hx,
      potentialPDO_apply_of_isOpen cfg.isOpen_regularLocus _ (analyticOnNhd_cmsPotential cfg) _ hx,
      eval_bakerAkhiezerPoly_mul_exp hψ hx z]
    have heq : (∑ i : Fin n, conjDeriv (cfg.degSum + 1) i (conjDeriv cfg.degSum i P) x) =
        D x + MvPolynomial.C (cmsPotential cfg x) * P x +
          MvPolynomial.normSq (Fin n) ℂ * P x := by
      dsimp only [D]; ring
    rw [heq, hD_zero, zero_add, map_add, map_mul, map_mul, MvPolynomial.eval_C]; ring
  exact sub_eq_zero.mp hact_diff

/-- **Eigenfunction equation for the generalised CMS Hamiltonian**: for any modified
Baker–Akhiezer function `ψ` of configuration `cfg`, `H ψ(z, ·) = -z² ψ(z, ·)` on
`cfg.regularLocus`. -/
theorem cmsOperator_apply_bakerAkhiezer {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (z : Fin n → ℂ) {x : Fin n → ℂ} (hx : x ∈ cfg.regularLocus) :
    (cmsOperator cfg).apply (fun y ↦ ψ z y) x =
      -MvPolynomial.eval z (MvPolynomial.normSq (Fin n) ℂ) * ψ z x := by
  have h := congrFun (congrFun (congrArg HolomorphicPDO.apply (bakerAkhiezerDiffOp_normSq cfg hψ))
    (fun y ↦ ψ z y)) x
  rw [bakerAkhiezerDiffOp_apply_bakerAkhiezer cfg hψ _ z hx, HolomorphicPDO.neg_apply] at h
  dsimp only at h
  calc (cmsOperator cfg).apply (fun y ↦ ψ z y) x
      = -(-(cmsOperator cfg).apply (fun y ↦ ψ z y) x) := (neg_neg _).symm
    _ = -(MvPolynomial.eval z (MvPolynomial.normSq (Fin n) ℂ) * ψ z x) := by rw [← h]
    _ = -MvPolynomial.eval z (MvPolynomial.normSq (Fin n) ℂ) * ψ z x := by ring

/-- **Quantum integrability / commutativity with the generalised CMS Hamiltonian**:
`cmsOperator cfg` commutes with every differential operator `bakerAkhiezerDiffOp cfg hψ p` in
`HolomorphicPDO n cfg.regularLocus`. -/
theorem commute_cmsOperator_bakerAkhiezerDiffOp {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (p : quasiInvariantPolySubring cfg) :
    Commute (cmsOperator cfg) (bakerAkhiezerDiffOp cfg hψ p) := by
  have hc := commute_bakerAkhiezerDiffOp cfg hψ
    ⟨MvPolynomial.normSq (Fin n) ℂ, normSq_mem_quasiInvariantPolySubring cfg⟩ p
  rw [bakerAkhiezerDiffOp_normSq cfg hψ] at hc
  simpa using hc.neg_left

end GeneralisedCMS

/-! ### 2. Non-Degenerate Rank-One $A_1$ Instantiation -/

section RankOneWitness

/-- Non-degenerate rank-one $A_1$ instantiation (`n = 1`, `R = {±e₀}`, `m_{e₀} = 1`): constructs
the canonical rank-one configuration, its regular locus `{x | sinh(x₀) ≠ 0}`, its explicit
modified Baker–Akhiezer function `ψ(z, x) = (z₀ - coth x₀) exp(z₀ x₀)`, and verifies that
`L_{z₀²} = -H` where `H = -∂_{x₀}² + 2 / sinh²(x₀)`. -/
theorem exists_rankOne_bakerAkhiezer_cms :
    ∃ (cfg : RootConfig 1) (ψ : (Fin 1 → ℂ) → (Fin 1 → ℂ) → ℂ) (hψ : IsBakerAkhiezer cfg ψ),
      cfg.degSum = 1 ∧
      (∀ x : Fin 1 → ℂ, x ∈ cfg.regularLocus ↔ Complex.sinh (x 0) ≠ 0) ∧
      (∀ x ∈ cfg.regularLocus, cmsPotential cfg x = 2 / Complex.sinh (x 0) ^ 2) ∧
      bakerAkhiezerDiffOp cfg hψ
          ⟨MvPolynomial.normSq (Fin 1) ℂ, normSq_mem_quasiInvariantPolySubring cfg⟩ =
        -cmsOperator cfg := by
  classical
  let e₀ : Fin 1 → ℂ := fun _ ↦ 1
  have he₀_pair : bilinPair e₀ e₀ = 1 := by simp [e₀, bilinPair_def]
  have he₀_ne_neg : e₀ ≠ -e₀ := fun h ↦ by
    have h0 := congrFun h 0; simp [e₀] at h0; norm_num at h0
  let cfg : RootConfig 1 :=
    { roots := {e₀, -e₀}, posRoots := {e₀}, mult := fun v ↦ if v = e₀ ∨ v = -e₀ then 1 else 0
      nonisotropic := fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [he₀_pair]
        · rw [Finset.mem_singleton.mp hv']; simp [he₀_pair]
      roots_eq_union := by ext v; simp
      disjoint_pos_neg := by simp [he₀_ne_neg]
      collinear_pos := fun α hα β hβ hne _ ↦
        (hne ((Finset.mem_singleton.mp hα).trans (Finset.mem_singleton.mp hβ).symm)).elim
      mult_eq_zero_of_notMem := fun v hv ↦ by simp at hv; simp [hv]
      one_le_mult_reduced := fun α hα _ ↦ by
        rcases Finset.mem_insert.mp hα with rfl | hα'
        · simp
        · rw [Finset.mem_singleton.mp hα']; simp }
  have hdeg : cfg.degSum = 1 := by
    rw [RootConfig.degSum_def]; simp [cfg, Finset.filter_true_of_mem]
  have htop : cfg.topHomogeneous = MvPolynomial.X 0 := by
    rw [RootConfig.topHomogeneous_def]
    simp only [cfg, Finset.prod_singleton, ↓reduceIte, true_or, pow_one]
    rw [MvPolynomial.dotLinearForm_def, Fin.sum_univ_one]; simp [e₀]
  have hreg : ∀ x : Fin 1 → ℂ, x ∈ cfg.regularLocus ↔ Complex.sinh (x 0) ≠ 0 := fun x ↦ by
    simp [RootConfig.mem_regularLocus, cfg, e₀, bilinPair_def]
  let ψ : (Fin 1 → ℂ) → (Fin 1 → ℂ) → ℂ := fun z x ↦
    (z 0 - Complex.cosh (x 0) / Complex.sinh (x 0)) * Complex.exp (z 0 * x 0)
  have hψ : IsBakerAkhiezer cfg ψ := by
    intro x hx
    have hsinh : Complex.sinh (x 0) ≠ 0 := (hreg x).mp hx
    let Px : MvPolynomial (Fin 1) ℂ :=
      MvPolynomial.X 0 - MvPolynomial.C (Complex.cosh (x 0) / Complex.sinh (x 0))
    refine (isBakerAkhiezerAt_iff cfg x (fun z ↦ ψ z x)).mpr ⟨⟨Px, ?_, ?_, ?_⟩, ?_⟩
    · rw [hdeg]
      exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 1)).totalDegree_le (by simp))
    · have hC0 : (MvPolynomial.C (Complex.cosh (x 0) / Complex.sinh (x 0)) :
          MvPolynomial (Fin 1) ℂ).homogeneousComponent 1 = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero 1 _ (by simp)
      rw [hdeg, htop, map_sub,
        MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 1)),
        hC0, sub_zero]
    · intro z; simp [ψ, Px, bilinPair_def]
    · intro α hα s hs z hz
      have hα_eq : α = e₀ := Finset.mem_singleton.mp (cfg.reducedPosRoots_subset_posRoots hα)
      subst hα_eq
      have hz0 : z 0 = 0 := by simpa [e₀, bilinPair_def] using hz
      have hs1 : s = 1 := by
        rw [cfg.mem_axiomShifts] at hs
        rcases hs with ⟨_, _⟩ | ⟨_, _, _, _⟩
        · have hm : cfg.mult e₀ = 1 := by simp [cfg]
          omega
        · have hm2 : cfg.mult ((2 : ℂ) • e₀) = 0 := by
            simp only [cfg, ite_eq_right_iff]; rintro (h | h) <;>
            · have h0 := congrFun h 0
              simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, e₀] at h0
              norm_num at h0
          omega
      subst hs1
      simp only [ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e₀, hz0,
        zero_add, zero_sub, one_mul, neg_one_mul, Nat.cast_one]
      have hadd : Complex.exp (x 0) = Complex.cosh (x 0) + Complex.sinh (x 0) := by
        have h1 := Complex.two_cosh (x 0)
        have h2 := Complex.two_sinh (x 0)
        apply mul_left_cancel₀ (two_ne_zero' ℂ)
        calc (2 : ℂ) * Complex.exp (x 0)
            = 2 * Complex.cosh (x 0) + 2 * Complex.sinh (x 0) := by rw [h1, h2]; ring
          _ = 2 * (Complex.cosh (x 0) + Complex.sinh (x 0)) := by ring
      have hsub : Complex.exp (-x 0) = Complex.cosh (x 0) - Complex.sinh (x 0) := by
        have h1 := Complex.two_cosh (x 0)
        have h2 := Complex.two_sinh (x 0)
        apply mul_left_cancel₀ (two_ne_zero' ℂ)
        calc (2 : ℂ) * Complex.exp (-x 0)
            = 2 * Complex.cosh (x 0) - 2 * Complex.sinh (x 0) := by rw [h1, h2]; ring
          _ = 2 * (Complex.cosh (x 0) - Complex.sinh (x 0)) := by ring
      rw [hadd, hsub]; field_simp [hsinh]; ring
  refine ⟨cfg, ψ, hψ, hdeg, hreg, fun x _ ↦ ?_, bakerAkhiezerDiffOp_normSq cfg hψ⟩
  have hnot2 : ¬((2 : ℂ) • e₀ = e₀ ∨ (2 : ℂ) • e₀ = -e₀) := by
    rintro (h | h) <;>
    · have h0 := congrFun h 0
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, e₀] at h0
      norm_num at h0
  simp only [cmsPotential_def, RootConfig.couplingConst_def, Finset.sum_singleton, e₀,
    bilinPair_def, Fin.sum_univ_one, one_mul, cfg, hnot2, ↓reduceIte]
  simp

end RankOneWitness

end Papers.arxiv_2204_03677
