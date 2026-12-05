module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Reshma Sanjhira, "On the
   matrix function $_pR_q(A, B; z)$ and its fractional calculus properties", arXiv:2210.12354,
   https://arxiv.org/abs/2210.12354, DOI: https://doi.org/10.46298/cm.10205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Papers.arxiv_2210_12354.Convergence

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral Representation and Fractional Calculus of ${}_pR_q(A, B; z)$

This module formalizes Sections 5 and 6 of Dwivedi–Sanjhira (`arXiv:2210.12354`):

1. **Euler Beta integral representation** (Theorem 5.1, Eq. (3.14)):
   `theorem_5_1_of_summable`, `theorem_5_1_of_le`, `theorem_5_1_one_of_le`, and positive-index
   wrappers `theorem_5_1_of_pos_summable`, `theorem_5_1_of_pos_le`.
2. **Complex-order Riemann–Liouville operators** (Eqs. (6.1)–(6.2)): `rlIntegral`,
   `rlDerivOrder`, and `rlDeriv`, together with real-order compatibility bridges
   `rlIntegral_ofReal_eq_riemannLiouvilleIntegral` and
   `rlDeriv_ofReal_eq_riemannLiouvilleDerivOrder` to `MeasureTheory.riemannLiouvilleIntegral` and
   `MeasureTheory.riemannLiouvilleDerivOrder`.
3. **Fractional integral transforms** (Lemma 6.1 and Theorem 6.2): `lemma_6_1`,
   `theorem_6_2_of_summable`, `theorem_6_2_of_le`, `theorem_6_2_one_of_le`, and `theorem_6_2_real`.
4. **Fractional derivative transform and Case-1 erratum** (Theorem 6.3, Eq. (6.8)):
   `refuted_theorem_6_3` disproves the paper's literal exponent $D_j - (\mu - 1)I$, and
   `theorem_6_3_repaired_of_summable`, `theorem_6_3_repaired_of_le`,
   `theorem_6_3_repaired_one_of_le`, and `theorem_6_3_real` prove the sharp repaired formula with
   exponent $D_j - (\mu + 1)I$.

## Source correspondence

* `CiM-573-Dwivedi_Sanjhira.tex` (Sections 5–6, L286–L426).

## Formalization Notes

Eq. (6.8) in Theorem 6.3 of `arXiv:2210.12354` prints the exponent $z^{D_j - (\mu - 1)I}$ and says
"fractional integral" in its statement; the true exponent is $z^{D_j - (\mu + 1)I}$. See
`refuted_theorem_6_3` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2210_12354

/-! ### 1. Matrix Commutation, Series Bounds, and Scaled Beta Integrability Helpers -/

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma finite_spectrum_complex (Y : Matrix ι ι ℂ) : (spectrum ℂ Y).Finite := by
  refine ((Y.charpoly.roots.toFinset : Finset ℂ).finite_toSet).subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Y.charpoly_monic).ne_zero]
  exact (Matrix.mem_spectrum_iff_isRoot_charpoly).mp hz

private lemma commute_adjugate_right {X Y : Matrix ι ι ℂ} (hXY : Commute X Y) :
    Commute X Y.adjugate := by
  let F : ℂ → Matrix ι ι ℂ := fun t ↦ X * (Y + t • 1).adjugate - (Y + t • 1).adjugate * X
  have hcont : Continuous F := by
    have hY : Continuous (fun t : ℂ ↦ Y + t • (1 : Matrix ι ι ℂ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (continuous_const.mul hY.matrix_adjugate).sub
      (hY.matrix_adjugate.mul continuous_const)
  have hS_fin : ((Neg.neg '' spectrum ℂ Y) \ {(0 : ℂ)}).Finite :=
    ((finite_spectrum_complex Y).image Neg.neg).subset Set.sdiff_subset
  have hS_open : IsOpen ((Neg.neg '' spectrum ℂ Y) \ {(0 : ℂ)})ᶜ :=
    hS_fin.isClosed.isOpen_compl
  have h0_mem : (0 : ℂ) ∈ ((Neg.neg '' spectrum ℂ Y) \ {(0 : ℂ)})ᶜ := fun h ↦ h.2 rfl
  have hev : ∀ᶠ t : ℂ in 𝓝[≠] 0, F t = 0 := by
    have hmem : ((Neg.neg '' spectrum ℂ Y) \ {(0 : ℂ)})ᶜ ∩ {(0 : ℂ)}ᶜ ∈ 𝓝[≠] 0 :=
      inter_mem (nhdsWithin_le_nhds (hS_open.mem_nhds h0_mem)) self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    have hnt : -t ∉ spectrum ℂ Y := fun hsp ↦ ht.1 ⟨⟨-t, hsp, neg_neg t⟩, ht.2⟩
    have hdet : IsUnit (Y + t • (1 : Matrix ι ι ℂ)).det := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hnt
      have hneg : (-t) • (1 : Matrix ι ι ℂ) - Y = -(Y + t • (1 : Matrix ι ι ℂ)) := by
        rw [neg_smul]; abel
      rw [hneg, Matrix.det_neg, IsUnit.mul_iff] at hnt
      exact (not_not.mp hnt).2
    let Z : Matrix ι ι ℂ := Y + t • 1
    have hXZ : Commute X Z := hXY.add_right ((Commute.one_right X).smul_right t)
    have hZinv : Commute X Z⁻¹ := by
      rw [Commute, SemiconjBy]
      calc X * Z⁻¹ = (Z⁻¹ * Z) * X * Z⁻¹ := by rw [Matrix.nonsing_inv_mul Z hdet, Matrix.one_mul]
        _ = Z⁻¹ * (X * Z) * Z⁻¹ := by simp only [Matrix.mul_assoc, hXZ.eq]
        _ = Z⁻¹ * X * (Z * Z⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Z⁻¹ * X := by rw [Matrix.mul_nonsing_inv Z hdet, Matrix.mul_one]
    have hadj : Z.adjugate = Z.det • Z⁻¹ := by
      calc Z.adjugate = (Z⁻¹ * Z) * Z.adjugate := by
            rw [Matrix.nonsing_inv_mul Z hdet, Matrix.one_mul]
        _ = Z⁻¹ * (Z.det • 1) := by rw [Matrix.mul_assoc, Matrix.mul_adjugate]
        _ = Z.det • Z⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
    change X * Z.adjugate - Z.adjugate * X = 0
    rw [hadj, (hZinv.smul_right Z.det).eq, sub_self]
  have hlim : Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto F (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact sub_eq_zero.mp (by simpa [F] using tendsto_nhds_unique hlim hlim0)

private lemma commute_nonsing_inv_right {X Y : Matrix ι ι ℂ} (hXY : Commute X Y) :
    Commute X Y⁻¹ := by
  rw [Matrix.inv_def]; exact (commute_adjugate_right hXY).smul_right _

private lemma commute_orderedMatProd_pochhammer_inv {q : ℕ}
    {D : Fin q → Matrix ι ι ℂ} {X : Matrix ι ι ℂ}
    (hcomm : ∀ j : Fin q, Commute X (D j)) (n : ℕ) :
    Commute X (orderedMatProd fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹) :=
  commute_orderedMatProd fun j ↦
    commute_nonsing_inv_right (Matrix.pochhammer_comm (hcomm j).symm n).symm

private lemma pRqCoeff_shiftParam_eq {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (j : Fin q) (c : ℂ) (n : ℕ)
    (hDj : IsUnit (Matrix.pochhammer (D j) n).det)
    (hcomm : ∀ k : Fin q, Commute (D k) (D j)) :
    pRqCoeff A B C (shiftParam D j (c • 1)) n =
      pRqCoeff A B C D n *
        (Matrix.pochhammer (D j) n * (Matrix.pochhammer (D j + c • 1) n)⁻¹) := by
  let X : Matrix ι ι ℂ := D j + c • 1
  let M_D : Fin q → Matrix ι ι ℂ := fun k ↦ (Matrix.pochhammer (D k) n)⁻¹
  have hcomm_suf : ∀ Y : Matrix ι ι ℂ, (∀ k : Fin q, Commute Y (D k)) →
      Commute Y (orderedSuffix M_D j) := fun Y hY ↦
    commute_orderedSuffix fun k _ ↦
      commute_nonsing_inv_right (Matrix.pochhammer_comm (hY k).symm n).symm
  have hcomm_suf_P : Commute (Matrix.pochhammer (D j) n) (orderedSuffix M_D j) :=
    hcomm_suf _ fun k ↦ Matrix.pochhammer_comm (hcomm k).symm n
  have hcomm_suf_PX : Commute (Matrix.pochhammer X n)⁻¹ (orderedSuffix M_D j) :=
    hcomm_suf _ fun k ↦ (commute_nonsing_inv_right (Matrix.pochhammer_comm
      ((hcomm k).symm.add_left ((Commute.one_left _).smul_left c)) n).symm).symm
  have hupd : (fun k : Fin q ↦ (Matrix.pochhammer (shiftParam D j (c • 1) k) n)⁻¹) =
      Function.update M_D j (Matrix.pochhammer X n)⁻¹ := by
    ext k a b
    by_cases hkj : k = j
    · subst hkj; simp [M_D, X]
    · simp [M_D, hkj]
  rw [pRqCoeff_def, pRqCoeff_def, hupd, orderedMatProd_update,
    orderedMatProd_eq_prefix_mul_suffix M_D j]
  have hmid : (Matrix.pochhammer X n)⁻¹ * orderedSuffix M_D j =
      (Matrix.pochhammer (D j) n)⁻¹ * orderedSuffix M_D j *
        (Matrix.pochhammer (D j) n * (Matrix.pochhammer X n)⁻¹) := by
    calc (Matrix.pochhammer X n)⁻¹ * orderedSuffix M_D j
        = (Matrix.pochhammer (D j) n)⁻¹ * Matrix.pochhammer (D j) n *
            ((Matrix.pochhammer X n)⁻¹ * orderedSuffix M_D j) := by
          rw [Matrix.nonsing_inv_mul _ hDj, Matrix.one_mul]
      _ = (Matrix.pochhammer (D j) n)⁻¹ *
            (Matrix.pochhammer (D j) n * (orderedSuffix M_D j * (Matrix.pochhammer X n)⁻¹)) := by
          rw [hcomm_suf_PX.eq]; simp only [Matrix.mul_assoc]
      _ = (Matrix.pochhammer (D j) n)⁻¹ * orderedSuffix M_D j *
            (Matrix.pochhammer (D j) n * (Matrix.pochhammer X n)⁻¹) := by
          rw [← Matrix.mul_assoc (Matrix.pochhammer (D j) n), hcomm_suf_P.eq]
          simp only [Matrix.mul_assoc]
  dsimp only [M_D, X] at hmid ⊢
  simp only [Matrix.mul_assoc]
  congr 3; rw [hmid]; simp only [Matrix.mul_assoc]

private lemma norm_pRqTerm_le_of_norm_le {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {w z : ℂ} (hwz : ‖w‖ ≤ ‖z‖) (n : ℕ) :
    ‖pRqTerm A B C D w n‖ ≤ ‖pRqTerm A B C D z n‖ := by
  rw [pRqTerm_def, pRqTerm_def, norm_smul, norm_smul, norm_div, norm_div, norm_pow, norm_pow,
    Complex.norm_natCast]
  gcongr

private lemma tsum_mul_right_of_summable {ι' : Type*} [Fintype ι']
    {f : ℕ → Matrix ι' ι' ℂ} (hf : Summable f) (M : Matrix ι' ι' ℂ) :
    (∑' n : ℕ, f n) * M = ∑' n : ℕ, f n * M :=
  (hf.hasSum.mul_right M).tsum_eq.symm

private lemma isPositiveStable_scalar {μ : ℂ} (hμ : 0 < μ.re) :
    (μ • (1 : Matrix ι ι ℂ)).IsPositiveStable := by
  have hsc : μ • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ ↦ μ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsc, Matrix.isPositiveStable_diagonal_iff]
  exact fun _ ↦ hμ

private lemma tsum_lintegral_ne_top {F : ℕ → ℝ → Matrix ι ι ℂ} {s : Set ℝ} {g : ℝ → ℝ}
    {a : ℕ → ℝ} (hs : MeasurableSet s) (hg_int : IntegrableOn g s) (hsum : Summable a)
    (ha : ∀ n, 0 ≤ a n) (hF_bound : ∀ n, ∀ t ∈ s, ‖F n t‖ ≤ a n * g t) :
    (∑' n : ℕ, ∫⁻ t in s, ‖F n t‖ₑ) ≠ ⊤ := by
  have hle_n : ∀ n : ℕ, (∫⁻ t in s, ‖F n t‖ₑ) ≤
      ENNReal.ofReal (a n) * ∫⁻ t in s, ENNReal.ofReal (g t) := fun n ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (ha n)]
    exact ENNReal.ofReal_le_ofReal (hF_bound n t ht)
  have hsum_enn : (∑' n : ℕ, ENNReal.ofReal (a n) * ∫⁻ t in s, ENNReal.ofReal (g t)) < ⊤ := by
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg ha hsum]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_int.lintegral_lt_top
  exact (lt_of_le_of_lt (tsum_le_tsum hle_n) hsum_enn).ne

private lemma integrableOn_cpow_mul_sub_scalar_Ioo {A : Matrix ι ι ℂ}
    (hA : A.IsPositiveStable) {μ : ℂ} (hμ : 0 < μ.re) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ Matrix.cpow t (A - 1) * Matrix.cpow (x - t) (μ • 1 - 1)) (Set.Ioo 0 x) := by
  have hμ1 : (μ • (1 : Matrix ι ι ℂ)).IsPositiveStable := isPositiveStable_scalar hμ
  have hcomp := (Matrix.intervalIntegrable_beta_integrand hA hμ1).comp_mul_right
    (c := x⁻¹) (by simp) (by simp)
  simp only [zero_div, one_div, inv_inv] at hcomp
  have hcomp_on : IntegrableOn (ε := Matrix ι ι ℂ)
      (fun t : ℝ ↦ Matrix.cpow (t * x⁻¹) (A - 1) * Matrix.cpow (1 - t * x⁻¹) (μ • 1 - 1))
      (Set.Ioo 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mp hcomp
  let C : Matrix ι ι ℂ := Matrix.cpow x (A - 1) * Matrix.cpow x (μ • 1 - 1)
  let L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ := ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) C
  refine Integrable.congr (L.integrable_comp hcomp_on)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
  have htx0 : 0 < t * x⁻¹ := mul_pos ht.1 (inv_pos.mpr hx)
  have h1tx : 0 < 1 - t * x⁻¹ := by
    have : t * x⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hx]; exact ht.2
    linarith
  have hsc1 : Matrix.cpow x (μ • (1 : Matrix ι ι ℂ) - 1) =
      ((x : ℂ) ^ (μ - 1)) • (1 : Matrix ι ι ℂ) := by
    rw [show μ • (1 : Matrix ι ι ℂ) - 1 = (μ - 1) • (1 : Matrix ι ι ℂ) by rw [sub_smul, one_smul],
      Matrix.cpow_scalar hx]
  have hcomm_x : Commute (Matrix.cpow (t * x⁻¹) (A - 1)) (Matrix.cpow x (μ • 1 - 1)) := by
    rw [hsc1]; exact (Commute.one_right _).smul_right _
  change C * (Matrix.cpow (t * x⁻¹) (A - 1) * Matrix.cpow (1 - t * x⁻¹) (μ • 1 - 1)) =
    Matrix.cpow t (A - 1) * Matrix.cpow (x - t) (μ • 1 - 1)
  dsimp only [C]
  calc (Matrix.cpow x (A - 1) * Matrix.cpow x (μ • 1 - 1)) *
        (Matrix.cpow (t * x⁻¹) (A - 1) * Matrix.cpow (1 - t * x⁻¹) (μ • 1 - 1))
      = (Matrix.cpow x (A - 1) * Matrix.cpow (t * x⁻¹) (A - 1)) *
          (Matrix.cpow x (μ • 1 - 1) * Matrix.cpow (1 - t * x⁻¹) (μ • 1 - 1)) := by
        rw [Matrix.mul_assoc (Matrix.cpow x (A - 1)),
          ← Matrix.mul_assoc (Matrix.cpow x (μ • 1 - 1)), ← hcomm_x.eq,
          Matrix.mul_assoc (Matrix.cpow (t * x⁻¹) (A - 1)),
          ← Matrix.mul_assoc (Matrix.cpow x (A - 1))]
    _ = Matrix.cpow (x * (t * x⁻¹)) (A - 1) * Matrix.cpow (x * (1 - t * x⁻¹)) (μ • 1 - 1) := by
        rw [← Matrix.cpow_mul_of_pos hx htx0, ← Matrix.cpow_mul_of_pos hx h1tx]
    _ = Matrix.cpow t (A - 1) * Matrix.cpow (x - t) (μ • 1 - 1) := by
        rw [(show x * (t * x⁻¹) = t by field_simp [hx.ne']),
          (show x * (1 - t * x⁻¹) = x - t by field_simp [hx.ne'])]

end Helpers

/-! ### 2. Euler Beta Integral Representation (Section 5, Theorem 5.1) -/

section Theorem5_1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 5.1 (Euler beta integral representation, convergence-hypothesis form)**
(`arXiv:2210.12354`, Section 5, Eq. (3.14)): under positive stability of `C (Fin.last p)`,
`D (Fin.last q)`, and `D (Fin.last q) - C (Fin.last p)`, commutation of `C (Fin.last p)` with
every `D j`, and absolute convergence of the lower-order series at `z`,
${}_{p+1}R_{q+1}(A, B; z)$ is expressed as an Euler beta matrix integral of ${}_pR_q(A, B; t z)$.
-/
theorem theorem_5_1_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin (p + 1) → Matrix ι ι ℂ} {D : Fin (q + 1) → Matrix ι ι ℂ} {z : ℂ}
    (hCp : (C (Fin.last p)).IsPositiveStable)
    (hDq : (D (Fin.last q)).IsPositiveStable)
    (hDCp : (D (Fin.last q) - C (Fin.last p)).IsPositiveStable)
    (hCD : ∀ j : Fin (q + 1), Commute (C (Fin.last p)) (D j))
    (hsum : Summable fun n : ℕ ↦
      ‖pRqTerm A B (C ∘ Fin.castSucc) (D ∘ Fin.castSucc) z n‖) :
    pRq A B C D z =
      (∫ t in (0 : ℝ)..1,
        pRq A B (C ∘ Fin.castSucc) (D ∘ Fin.castSucc) ((t : ℂ) * z) *
          Matrix.cpow t (C (Fin.last p) - 1) *
          Matrix.cpow (1 - t) (D (Fin.last q) - C (Fin.last p) - 1)) *
      (Matrix.gamma (D (Fin.last q)) * Matrix.invGamma (C (Fin.last p)) *
        Matrix.invGamma (D (Fin.last q) - C (Fin.last p))) := by
  let C' : Fin p → Matrix ι ι ℂ := C ∘ Fin.castSucc
  let D' : Fin q → Matrix ι ι ℂ := D ∘ Fin.castSucc
  let Cp : Matrix ι ι ℂ := C (Fin.last p)
  let Dq : Matrix ι ι ℂ := D (Fin.last q)
  let F : ℕ → ℝ → Matrix ι ι ℂ := fun n t ↦
    pRqTerm A B C' D' ((t : ℂ) * z) n * Matrix.cpow t (Cp - 1) *
      Matrix.cpow (1 - t) (Dq - Cp - 1)
  let g : ℝ → ℝ := fun t ↦ ‖Matrix.cpow t (Cp - 1) * Matrix.cpow (1 - t) (Dq - Cp - 1)‖
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) :=
    (Matrix.integrableOn_beta_integrand hCp hDCp).norm
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    fun n ↦ ContinuousOn.aestronglyMeasurable (by
      have hterm_cont : Continuous fun t : ℝ ↦ pRqTerm A B C' D' ((t : ℂ) * z) n := by
        simp_rw [pRqTerm_def]
        exact (((Complex.continuous_ofReal.mul continuous_const).pow n).div_const _).smul
          continuous_const
      have hpow1 : ContinuousOn (fun t : ℝ ↦ Matrix.cpow t (Cp - 1)) (Set.Ioo (0 : ℝ) 1) :=
        (Matrix.continuousOn_cpow (Cp - 1)).mono fun _ ht ↦ ht.1
      have hpow2 : ContinuousOn (fun t : ℝ ↦ Matrix.cpow (1 - t) (Dq - Cp - 1))
          (Set.Ioo (0 : ℝ) 1) :=
        (Matrix.continuousOn_cpow (Dq - Cp - 1)).comp
          (continuous_const.sub continuous_id).continuousOn fun _ ht ↦ sub_pos.mpr ht.2
      exact (hterm_cont.continuousOn.mul hpow1).mul hpow2) measurableSet_Ioo
  have htz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖(t : ℂ) * z‖ ≤ ‖z‖ := fun t ht ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg z) ht.2.le
  have hF_bound : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
      ‖F n t‖ ≤ ‖pRqTerm A B C' D' z n‖ * g t := fun n t ht ↦ by
    dsimp only [F, g]
    rw [Matrix.mul_assoc]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pRqTerm_le_of_norm_le (htz t ht) n) (norm_nonneg _))
  have hF_tsum : (∑' n : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖ₑ) ≠ ⊤ :=
    tsum_lintegral_ne_top measurableSet_Ioo hg_int hsum (fun _ ↦ norm_nonneg _) hF_bound
  have hswap : (∫ t in (0 : ℝ)..1, pRq A B C' D' ((t : ℂ) * z) * Matrix.cpow t (Cp - 1) *
      Matrix.cpow (1 - t) (Dq - Cp - 1)) = ∑' n : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, F n t := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ t in Set.Ioo (0 : ℝ) 1,
        pRq A B C' D' ((t : ℂ) * z) * Matrix.cpow t (Cp - 1) *
          Matrix.cpow (1 - t) (Dq - Cp - 1)) =
        ∫ t in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, F n t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hsum_t : Summable (pRqTerm A B C' D' ((t : ℂ) * z)) :=
        (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
          norm_pRqTerm_le_of_norm_le (htz t ht) n).of_norm
      rw [pRq_def, tsum_mul_right_of_summable hsum_t, tsum_mul_right_of_summable
        (hsum_t.mul_right _)]
    rw [hcongr]
    exact MeasureTheory.integral_tsum hF_meas hF_tsum
  have hterm_int : ∀ n : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, F n t =
      pRqTerm A B C' D' z n * Matrix.beta (Cp + (n : ℂ) • 1) (Dq - Cp) := fun n ↦ by
    have heq : (∫ t in Set.Ioo (0 : ℝ) 1, F n t) =
        ∫ t in Set.Ioo (0 : ℝ) 1, pRqTerm A B C' D' z n *
          (Matrix.cpow t (Cp + (n : ℂ) • 1 - 1) * Matrix.cpow (1 - t) (Dq - Cp - 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [F]
      rw [pRqTerm_mul_left, Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_assoc]
      congr 2
      rw [← Complex.cpow_natCast (t : ℂ) n, ← Matrix.cpow_add_scalar ht.1]
      congr 2; abel
    rw [heq]
    let L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
      ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) (pRqTerm A B C' D' z n)
    have hint_n : IntegrableOn (ε := Matrix ι ι ℂ)
        (fun t : ℝ ↦ Matrix.cpow t (Cp + (n : ℂ) • 1 - 1) * Matrix.cpow (1 - t) (Dq - Cp - 1))
        (Set.Ioo 0 1) := Matrix.integrableOn_beta_integrand (hCp.add_natCast n) hDCp
    exact (L.integral_comp_comm hint_n).trans
      (congrArg L (Matrix.beta_eq_setIntegral_Ioo _ _).symm)
  have hsum_beta : Summable fun n : ℕ ↦
      pRqTerm A B C' D' z n * Matrix.beta (Cp + (n : ℂ) • 1) (Dq - Cp) := by
    have hle : ∀ n : ℕ, ‖∫ t in Set.Ioo (0 : ℝ) 1, F n t‖ ≤
        ‖pRqTerm A B C' D' z n‖ * ∫ t in Set.Ioo (0 : ℝ) 1, g t := fun n ↦ by
      have hdom : IntegrableOn (fun t ↦ ‖pRqTerm A B C' D' z n‖ * g t) (Set.Ioo (0 : ℝ) 1) :=
        hg_int.const_mul _
      calc ‖∫ t in Set.Ioo (0 : ℝ) 1, F n t‖
          ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖pRqTerm A B C' D' z n‖ * g t :=
            norm_integral_le_of_norm_le hdom ((ae_restrict_mem measurableSet_Ioo).mono
              fun t ht ↦ hF_bound n t ht)
        _ = ‖pRqTerm A B C' D' z n‖ * ∫ t in Set.Ioo (0 : ℝ) 1, g t := integral_const_mul _ _
    exact ((hsum.mul_right (∫ t in Set.Ioo (0 : ℝ) 1, g t)).of_norm_bounded hle).congr hterm_int
  change pRq A B C D z =
    (∫ t in (0 : ℝ)..1, pRq A B C' D' ((t : ℂ) * z) * Matrix.cpow t (Cp - 1) *
      Matrix.cpow (1 - t) (Dq - Cp - 1)) *
      (Matrix.gamma Dq * Matrix.invGamma Cp * Matrix.invGamma (Dq - Cp))
  rw [hswap]
  simp_rw [hterm_int]
  rw [tsum_mul_right_of_summable hsum_beta, pRq_def]
  refine tsum_congr fun n ↦ ?_
  rw [Matrix.mul_assoc, ← Matrix.pochhammer_mul_pochhammer_inv_eq_beta hCp hDq hDCp
    (hCD (Fin.last q)) n, pRqTerm_def, pRqTerm_def, smul_mul_assoc]
  congr 1
  rw [pRqCoeff_def, pRqCoeff_def,
    orderedMatProd_succ_right (M := fun i ↦ Matrix.pochhammer (C i) n),
    orderedMatProd_succ_right (M := fun j ↦ (Matrix.pochhammer (D j) n)⁻¹)]
  have hcomm_D : Commute (Matrix.pochhammer (C (Fin.last p)) n)
      (orderedMatProd fun j : Fin q ↦ (Matrix.pochhammer (D j.castSucc) n)⁻¹) :=
    commute_orderedMatProd_pochhammer_inv
      (fun j ↦ Matrix.pochhammer_comm (hCD j.castSucc) n) n
  dsimp only [Cp, D', Dq]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (Matrix.pochhammer (C (Fin.last p)) n), hcomm_D.eq, Matrix.mul_assoc]
  rfl

/-- **Theorem 5.1 (entire case `p ≤ q + 1`)** (`arXiv:2210.12354`, Section 5, Eq. (3.14)):
unconditional integral representation for all `z : ℂ` when `p ≤ q + 1`, `A` is positive stable,
and each `D j.castSucc` is positive stable. -/
theorem theorem_5_1_of_le {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin (p + 1) → Matrix ι ι ℂ} {D : Fin (q + 1) → Matrix ι ι ℂ}
    (hpq : p ≤ q + 1) (hA : A.IsPositiveStable)
    (hD_rest : ∀ j : Fin q, (D j.castSucc).IsPositiveStable)
    (hCp : (C (Fin.last p)).IsPositiveStable)
    (hDq : (D (Fin.last q)).IsPositiveStable)
    (hDCp : (D (Fin.last q) - C (Fin.last p)).IsPositiveStable)
    (hCD : ∀ j : Fin (q + 1), Commute (C (Fin.last p)) (D j)) (z : ℂ) :
    pRq A B C D z =
      (∫ t in (0 : ℝ)..1,
        pRq A B (C ∘ Fin.castSucc) (D ∘ Fin.castSucc) ((t : ℂ) * z) *
          Matrix.cpow t (C (Fin.last p) - 1) *
          Matrix.cpow (1 - t) (D (Fin.last q) - C (Fin.last p) - 1)) *
      (Matrix.gamma (D (Fin.last q)) * Matrix.invGamma (C (Fin.last p)) *
        Matrix.invGamma (D (Fin.last q) - C (Fin.last p))) :=
  theorem_5_1_of_summable hCp hDq hDCp hCD
    (summable_norm_pRqTerm_of_le hA hD_rest hpq z)

/-- **Theorem 5.1 (unit-disk case `A = 1`, `p ≤ q + 2`)** (`arXiv:2210.12354`, Section 5,
Eq. (3.14)): unconditional integral representation for `‖z‖ < 1` when `A = 1`, `p ≤ q + 2`,
and `B` and each `D j.castSucc` are positive stable. -/
theorem theorem_5_1_one_of_le {p q : ℕ} {B : Matrix ι ι ℂ}
    {C : Fin (p + 1) → Matrix ι ι ℂ} {D : Fin (q + 1) → Matrix ι ι ℂ}
    (hpq : p ≤ q + 2) (hB : B.IsPositiveStable)
    (hD_rest : ∀ j : Fin q, (D j.castSucc).IsPositiveStable)
    (hCp : (C (Fin.last p)).IsPositiveStable)
    (hDq : (D (Fin.last q)).IsPositiveStable)
    (hDCp : (D (Fin.last q) - C (Fin.last p)).IsPositiveStable)
    (hCD : ∀ j : Fin (q + 1), Commute (C (Fin.last p)) (D j)) {z : ℂ} (hz : ‖z‖ < 1) :
    pRq 1 B C D z =
      (∫ t in (0 : ℝ)..1,
        pRq 1 B (C ∘ Fin.castSucc) (D ∘ Fin.castSucc) ((t : ℂ) * z) *
          Matrix.cpow t (C (Fin.last p) - 1) *
          Matrix.cpow (1 - t) (D (Fin.last q) - C (Fin.last p) - 1)) *
      (Matrix.gamma (D (Fin.last q)) * Matrix.invGamma (C (Fin.last p)) *
        Matrix.invGamma (D (Fin.last q) - C (Fin.last p))) :=
  theorem_5_1_of_summable hCp hDq hDCp hCD
    (summable_norm_pRqTerm_one_of_le hB hD_rest hpq hz)

private lemma pRq_reindex {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (A B : Matrix ι ι ℂ) (C : Fin p₂ → Matrix ι ι ℂ) (D : Fin q₂ → Matrix ι ι ℂ) (z : ℂ) :
    pRq A B (fun i : Fin p₁ ↦ C (i.cast hp)) (fun j : Fin q₁ ↦ D (j.cast hq)) z =
      pRq A B C D z := by
  subst hp; subst hq; rfl

/-- Positive-index wrapper for Theorem 5.1 (`1 ≤ p`, `1 ≤ q`) under summability of the
${}_{p-1}R_{q-1}$ series. -/
theorem theorem_5_1_of_pos_summable {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {z : ℂ}
    (hCp : (C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩).IsPositiveStable)
    (hDq : (D ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩).IsPositiveStable)
    (hDCp : (D ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ -
      C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩).IsPositiveStable)
    (hCD : ∀ j : Fin q, Commute (C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) (D j))
    (hsum : Summable fun n : ℕ ↦ ‖pRqTerm A B
      (fun i : Fin (p - 1) ↦ C ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le p 1)⟩)
      (fun j : Fin (q - 1) ↦ D ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le q 1)⟩) z n‖) :
    pRq A B C D z =
      (∫ t in (0 : ℝ)..1,
        pRq A B (fun i : Fin (p - 1) ↦ C ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le p 1)⟩)
          (fun j : Fin (q - 1) ↦ D ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le q 1)⟩)
          ((t : ℂ) * z) *
          Matrix.cpow t (C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ - 1) *
          Matrix.cpow (1 - t) (D ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ -
            C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ - 1)) *
      (Matrix.gamma (D ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩) *
        Matrix.invGamma (C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) *
        Matrix.invGamma (D ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ -
          C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)) := by
  have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel hq
  let C' : Fin (p - 1 + 1) → Matrix ι ι ℂ := fun i ↦ C (i.cast hp_eq)
  let D' : Fin (q - 1 + 1) → Matrix ι ι ℂ := fun j ↦ D (j.cast hq_eq)
  have h51 := theorem_5_1_of_summable (C := C') (D := D') (z := z) hCp hDq hDCp
    (fun j ↦ hCD (j.cast hq_eq)) hsum
  rwa [pRq_reindex hp_eq hq_eq] at h51

/-- Positive-index wrapper for Theorem 5.1 (`1 ≤ p`, `1 ≤ q`) in the entire case `p ≤ q + 1`. -/
theorem theorem_5_1_of_pos_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ}
    (hpq : p ≤ q + 1) (hA : A.IsPositiveStable)
    (hD_rest : ∀ j : Fin (q - 1),
      (D ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le q 1)⟩).IsPositiveStable)
    (hCp : (C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩).IsPositiveStable)
    (hDq : (D ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩).IsPositiveStable)
    (hDCp : (D ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ -
      C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩).IsPositiveStable)
    (hCD : ∀ j : Fin q, Commute (C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) (D j)) (z : ℂ) :
    pRq A B C D z =
      (∫ t in (0 : ℝ)..1,
        pRq A B (fun i : Fin (p - 1) ↦ C ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le p 1)⟩)
          (fun j : Fin (q - 1) ↦ D ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le q 1)⟩)
          ((t : ℂ) * z) *
          Matrix.cpow t (C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ - 1) *
          Matrix.cpow (1 - t) (D ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ -
            C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ - 1)) *
      (Matrix.gamma (D ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩) *
        Matrix.invGamma (C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) *
        Matrix.invGamma (D ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ -
          C ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩)) :=
  theorem_5_1_of_pos_summable hp hq hCp hDq hDCp hCD
    (summable_norm_pRqTerm_of_le hA hD_rest (by omega) z)

end Theorem5_1

/-! ### 3. Complex-Order Riemann–Liouville Operators and Real-Order Bridges (Section 6) -/

section RLOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left-sided Riemann–Liouville fractional integral of complex order `μ : ℂ` anchored at `0`,
Eq. (6.1) of `arXiv:2210.12354`:
`(I^μ f)(x) = Γ(μ)⁻¹ • ∫ t in (0, x), (x - t)^(μ - 1) • f t`. -/
def rlIntegral (μ : ℂ) (f : ℝ → Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  (Complex.Gamma μ)⁻¹ • ∫ t in Set.Ioo (0 : ℝ) x, ((x - t : ℝ) : ℂ) ^ (μ - 1) • f t

/-- Definitional unfolding of `rlIntegral`. -/
theorem rlIntegral_def (μ : ℂ) (f : ℝ → Matrix ι ι ℂ) (x : ℝ) :
    rlIntegral μ f x =
      (Complex.Gamma μ)⁻¹ • ∫ t in Set.Ioo (0 : ℝ) x, ((x - t : ℝ) : ℂ) ^ (μ - 1) • f t := by
  rw [rlIntegral]

/-- Arbitrary-order Riemann–Liouville fractional derivative of complex order `μ : ℂ` with integer
ceiling `r : ℕ`, Eq. (6.2) proof convention `D^r I^{r - μ} f(x)`. -/
def rlDerivOrder (r : ℕ) (μ : ℂ) (f : ℝ → Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  iteratedDeriv r (rlIntegral ((r : ℂ) - μ) f) x

/-- Definitional unfolding of `rlDerivOrder`. -/
theorem rlDerivOrder_def (r : ℕ) (μ : ℂ) (f : ℝ → Matrix ι ι ℂ) (x : ℝ) :
    rlDerivOrder r μ f x = iteratedDeriv r (rlIntegral ((r : ℂ) - μ) f) x := by
  rw [rlDerivOrder]

/-- Canonical Riemann–Liouville fractional derivative of complex order `μ : ℂ` with
`r = Nat.floor μ.re + 1`. -/
def rlDeriv (μ : ℂ) (f : ℝ → Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  rlDerivOrder (Nat.floor μ.re + 1) μ f x

/-- Definitional unfolding of `rlDeriv`. -/
theorem rlDeriv_def (μ : ℂ) (f : ℝ → Matrix ι ι ℂ) (x : ℝ) :
    rlDeriv μ f x = rlDerivOrder (Nat.floor μ.re + 1) μ f x := by
  rw [rlDeriv]

/-- Compatibility of `rlIntegral` on real orders `μ > 0` with
`MeasureTheory.riemannLiouvilleIntegral`. -/
theorem rlIntegral_ofReal_eq_riemannLiouvilleIntegral {μ : ℝ} (_hμ : 0 < μ)
    (f : ℝ → Matrix ι ι ℂ) (x : ℝ) :
    rlIntegral (μ : ℂ) f x = MeasureTheory.riemannLiouvilleIntegral μ 0 f x := by
  rw [rlIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hxt : 0 ≤ x - t := sub_nonneg.mpr ht.2.le
  rw [show (μ : ℂ) - 1 = ((μ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hxt,
    smul_smul, ← Complex.ofReal_mul, div_eq_inv_mul]
  rfl

/-- Compatibility of `rlDeriv` on real orders `μ ≥ 0` with
`MeasureTheory.riemannLiouvilleDerivOrder`. -/
theorem rlDeriv_ofReal_eq_riemannLiouvilleDerivOrder {μ : ℝ} (_hμ : 0 ≤ μ)
    (f : ℝ → Matrix ι ι ℂ) (x : ℝ) :
    rlDeriv (μ : ℂ) f x = MeasureTheory.riemannLiouvilleDerivOrder (Nat.floor μ + 1) μ 0 f x := by
  rw [rlDeriv_def, rlDerivOrder_def, MeasureTheory.riemannLiouvilleDerivOrder_def,
    Complex.ofReal_re]
  have hpos : 0 < ((Nat.floor μ + 1 : ℕ) : ℝ) - μ := by
    push_cast; linarith [Nat.lt_floor_add_one μ]
  have hfun : rlIntegral (((Nat.floor μ + 1 : ℕ) : ℂ) - (μ : ℂ)) f =
      MeasureTheory.riemannLiouvilleIntegral (((Nat.floor μ + 1 : ℕ) : ℝ) - μ) 0 f := by
    funext y
    rw [show (((Nat.floor μ + 1 : ℕ) : ℂ) - (μ : ℂ)) =
      ((((Nat.floor μ + 1 : ℕ) : ℝ) - μ : ℝ) : ℂ) by push_cast; ring]
    exact rlIntegral_ofReal_eq_riemannLiouvilleIntegral hpos f y
  rw [hfun]

end RLOperators

/-! ### 4. Fractional Integral Transforms (Lemma 6.1 and Theorem 6.2) -/

section FractionalIntegralTransforms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 6.1** (`arXiv:2210.12354`, Section 6):
for positive-stable `A : Matrix ι ι ℂ`, `0 < μ.re`, and `0 < x`,
`(I^μ (t ↦ t^{A - I}))(x) = Γ(A) Γ⁻¹(A + μ I) x^{A + (μ - 1) I}`. -/
theorem lemma_6_1 {A : Matrix ι ι ℂ} {μ : ℂ} {x : ℝ} (hA : A.IsPositiveStable)
    (hμ : 0 < μ.re) (hx : 0 < x) :
    rlIntegral μ (fun t : ℝ ↦ Matrix.cpow t (A - 1)) x =
      Matrix.gamma A * Matrix.invGamma (A + μ • 1) * Matrix.cpow x (A + (μ - 1) • 1) := by
  have hμ1 : (μ • (1 : Matrix ι ι ℂ)).IsPositiveStable := isPositiveStable_scalar hμ
  have hcomm : Commute A (μ • (1 : Matrix ι ι ℂ)) := (Commute.one_right A).smul_right μ
  have hint_eq : (∫ t in Set.Ioo (0 : ℝ) x,
      ((x - t : ℝ) : ℂ) ^ (μ - 1) • Matrix.cpow t (A - 1)) =
      ∫ t in (0 : ℝ)..x, Matrix.cpow t (A - 1) * Matrix.cpow (x - t) (μ • 1 - 1) := by
    rw [intervalIntegral.integral_of_le hx.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    rw [show μ • (1 : Matrix ι ι ℂ) - 1 = (μ - 1) • (1 : Matrix ι ι ℂ) by rw [sub_smul, one_smul],
      Matrix.cpow_scalar hxt, Matrix.mul_smul, Matrix.mul_one]
  rw [rlIntegral_def, hint_eq, Matrix.integral_cpow_mul_sub_cpow hA hμ1 hcomm hx,
    Matrix.beta_eq_gamma_mul_invGamma hA hμ1 hcomm]
  have hμ_ne : ∀ m : ℕ, μ ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Matrix.gamma_scalar hμ_ne, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hμ), one_smul,
    (show A + μ • (1 : Matrix ι ι ℂ) - 1 = A + (μ - 1) • 1 by
      rw [sub_smul, one_smul, add_sub_assoc])]
  have hcA : Commute (A + (μ - 1) • (1 : Matrix ι ι ℂ)) A :=
    (Commute.refl A).add_left ((Commute.one_left A).smul_left _)
  have hcAμ : Commute (A + (μ - 1) • (1 : Matrix ι ι ℂ)) (A + μ • (1 : Matrix ι ι ℂ)) :=
    ((Commute.refl A).add_right ((Commute.one_right A).smul_right _)).add_left
      (((Commute.one_left _).smul_left _).add_right
        ((Commute.one_right _).smul_left _ |>.smul_right _))
  exact (Commute.mul_right
    (Matrix.cpow_comm_right (Matrix.gamma_comm hA.spectrum_ne_neg_natCast hcA.symm).symm x)
    (Matrix.cpow_comm_right (Matrix.invGamma_comm hcAμ.symm).symm x)).eq

/-- **Theorem 6.2 (convergence-hypothesis form)** (`arXiv:2210.12354`, Section 6):
for positive-stable `D j` commuting with all `D k`, `0 < μ.re`, `0 < x`, and absolute convergence
at `x`, `(I^μ ({}_pR_q(A, B; t) t^{D_j - I}))(x)` shifts `D_j ↦ D_j + μ I`. -/
theorem theorem_6_2_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (j : Fin q) {μ : ℂ} {x : ℝ}
    (hDj : (D j).IsPositiveStable) (hcomm : ∀ k : Fin q, Commute (D k) (D j))
    (hμ : 0 < μ.re) (hx : 0 < x)
    (hsum : Summable fun n : ℕ ↦ ‖pRqTerm A B C D (x : ℂ) n‖) :
    rlIntegral μ (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      pRq A B C (shiftParam D j (μ • 1)) (x : ℂ) *
        Matrix.cpow x (D j + (μ - 1) • 1) *
        (Matrix.gamma (D j) * Matrix.invGamma (D j + μ • 1)) := by
  let G : ℕ → ℝ → Matrix ι ι ℂ := fun n t ↦
    ((x - t : ℝ) : ℂ) ^ (μ - 1) • (pRqTerm A B C D (t : ℂ) n * Matrix.cpow t (D j - 1))
  let g : ℝ → ℝ := fun t ↦ (x - t) ^ (μ.re - 1) * ‖Matrix.cpow t (D j - 1)‖
  have hg_eq : ∀ t ∈ Set.Ioo (0 : ℝ) x,
      g t = ‖Matrix.cpow t (D j - 1) * Matrix.cpow (x - t) (μ • 1 - 1)‖ := fun t ht ↦ by
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    rw [show μ • (1 : Matrix ι ι ℂ) - 1 = (μ - 1) • (1 : Matrix ι ι ℂ) by rw [sub_smul, one_smul],
      Matrix.cpow_scalar hxt, Matrix.mul_smul, Matrix.mul_one, norm_smul,
      Complex.norm_cpow_eq_rpow_re_of_pos hxt, Complex.sub_re, Complex.one_re]
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) x) :=
    (integrableOn_cpow_mul_sub_scalar_Ioo hDj hμ hx).norm.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hg_eq t ht).symm)
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G n) (volume.restrict (Set.Ioo (0 : ℝ) x)) :=
    fun n ↦ ContinuousOn.aestronglyMeasurable (by
      have h1 : ContinuousOn (fun t : ℝ ↦ ((x - t : ℝ) : ℂ) ^ (μ - 1)) (Set.Ioo (0 : ℝ) x) :=
        fun t ht ↦ ((Complex.continuousAt_ofReal_cpow_const _ _
          (Or.inr (sub_pos.mpr ht.2).ne')).comp
          (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
      have h2 : Continuous fun t : ℝ ↦ pRqTerm A B C D (t : ℂ) n := by
        simp_rw [pRqTerm_def]
        exact (((Complex.continuous_ofReal.pow n).div_const _).smul continuous_const)
      have h3 : ContinuousOn (fun t : ℝ ↦ Matrix.cpow t (D j - 1)) (Set.Ioo (0 : ℝ) x) :=
        (Matrix.continuousOn_cpow (D j - 1)).mono fun _ ht ↦ ht.1
      exact h1.smul (h2.continuousOn.mul h3)) measurableSet_Ioo
  have htx : ∀ t ∈ Set.Ioo (0 : ℝ) x, ‖(t : ℂ)‖ ≤ ‖(x : ℂ)‖ := fun t ht ↦ by
    simp only [Complex.norm_real, Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg hx.le]
    exact ht.2.le
  have hG_bound : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) x →
      ‖G n t‖ ≤ ‖pRqTerm A B C D (x : ℂ) n‖ * g t := fun n t ht ↦ by
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    dsimp only [G, g]
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hxt, Complex.sub_re, Complex.one_re]
    calc (x - t) ^ (μ.re - 1) * ‖pRqTerm A B C D (t : ℂ) n * Matrix.cpow t (D j - 1)‖
        ≤ (x - t) ^ (μ.re - 1) * (‖pRqTerm A B C D (t : ℂ) n‖ * ‖Matrix.cpow t (D j - 1)‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (Real.rpow_nonneg hxt.le _)
      _ ≤ (x - t) ^ (μ.re - 1) * (‖pRqTerm A B C D (x : ℂ) n‖ * ‖Matrix.cpow t (D j - 1)‖) := by
          gcongr; exact norm_pRqTerm_le_of_norm_le (htx t ht) n
      _ = ‖pRqTerm A B C D (x : ℂ) n‖ * ((x - t) ^ (μ.re - 1) * ‖Matrix.cpow t (D j - 1)‖) := by
          ring
  have hG_tsum : (∑' n : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) x, ‖G n t‖ₑ) ≠ ⊤ :=
    tsum_lintegral_ne_top measurableSet_Ioo hg_int hsum (fun _ ↦ norm_nonneg _) hG_bound
  have hswap : rlIntegral μ (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      ∑' n : ℕ, (Complex.Gamma μ)⁻¹ • ∫ t in Set.Ioo (0 : ℝ) x, G n t := by
    rw [rlIntegral_def]
    have hcongr : (∫ t in Set.Ioo (0 : ℝ) x, ((x - t : ℝ) : ℂ) ^ (μ - 1) •
        (pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1))) =
        ∫ t in Set.Ioo (0 : ℝ) x, ∑' n : ℕ, G n t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hsum_t : Summable (pRqTerm A B C D (t : ℂ)) :=
        (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
          norm_pRqTerm_le_of_norm_le (htx t ht) n).of_norm
      rw [pRq_def, tsum_mul_right_of_summable hsum_t]
      let L : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
        ((x - t : ℝ) : ℂ) ^ (μ - 1) • ContinuousLinearMap.id ℂ (Matrix ι ι ℂ)
      exact L.map_tsum (hsum_t.mul_right _)
    rw [hcongr, MeasureTheory.integral_tsum hG_meas hG_tsum]
    have hsum_int : Summable fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) x, G n t := by
      refine (hsum.mul_right (∫ t in Set.Ioo (0 : ℝ) x, g t)).of_norm_bounded fun n ↦ ?_
      have hdom : IntegrableOn (fun t ↦ ‖pRqTerm A B C D (x : ℂ) n‖ * g t) (Set.Ioo (0 : ℝ) x) :=
        hg_int.const_mul _
      exact (norm_integral_le_of_norm_le hdom ((ae_restrict_mem measurableSet_Ioo).mono
        fun t ht ↦ hG_bound n t ht)).trans_eq (integral_const_mul _ _)
    let LΓ : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
      (Complex.Gamma μ)⁻¹ • ContinuousLinearMap.id ℂ (Matrix ι ι ℂ)
    exact LΓ.map_tsum hsum_int
  let W : Matrix ι ι ℂ :=
    Matrix.cpow x (D j + (μ - 1) • 1) * (Matrix.gamma (D j) * Matrix.invGamma (D j + μ • 1))
  have hterm_eq : ∀ n : ℕ, (Complex.Gamma μ)⁻¹ • ∫ t in Set.Ioo (0 : ℝ) x, G n t =
      pRqTerm A B C (shiftParam D j (μ • 1)) (x : ℂ) n * W := fun n ↦ by
    have hDn : (D j + (n : ℂ) • (1 : Matrix ι ι ℂ)).IsPositiveStable := hDj.add_natCast n
    let c_n : Matrix ι ι ℂ := (n.factorial : ℂ)⁻¹ • pRqCoeff A B C D n
    have hint_n : IntegrableOn (ε := Matrix ι ι ℂ)
        (fun t : ℝ ↦ ((x - t : ℝ) : ℂ) ^ (μ - 1) •
          Matrix.cpow t ((D j + (n : ℂ) • 1) - 1)) (Set.Ioo (0 : ℝ) x) := by
      refine (integrableOn_cpow_mul_sub_scalar_Ioo hDn hμ hx).congr_fun (fun t ht ↦ ?_)
        measurableSet_Ioo
      have hxt : 0 < x - t := sub_pos.mpr ht.2
      change Matrix.cpow t (D j + (n : ℂ) • 1 - 1) *
          Matrix.cpow (x - t) (μ • (1 : Matrix ι ι ℂ) - 1) =
        ((x - t : ℝ) : ℂ) ^ (μ - 1) • Matrix.cpow t (D j + (n : ℂ) • 1 - 1)
      rw [show μ • (1 : Matrix ι ι ℂ) - 1 = (μ - 1) • (1 : Matrix ι ι ℂ) by rw [sub_smul, one_smul],
        Matrix.cpow_scalar hxt, Matrix.mul_smul, Matrix.mul_one]
    have hcongr_n : ∫ t in Set.Ioo (0 : ℝ) x, G n t =
        ∫ t in Set.Ioo (0 : ℝ) x, c_n * (((x - t : ℝ) : ℂ) ^ (μ - 1) •
          Matrix.cpow t ((D j + (n : ℂ) • 1) - 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [G, c_n]
      rw [show D j + (n : ℂ) • (1 : Matrix ι ι ℂ) - 1 = (D j - 1) + (n : ℂ) • 1 by abel,
        Matrix.cpow_add_scalar ht.1, Complex.cpow_natCast, pRqTerm_def]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; rw [div_eq_mul_inv]; ring
    let Lc : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ := ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) c_n
    have hpull := Lc.integral_comp_comm hint_n
    change ∫ t in Set.Ioo (0 : ℝ) x, c_n * _ = c_n * ∫ t in Set.Ioo (0 : ℝ) x, _ at hpull
    rw [hcongr_n, hpull, ← Matrix.mul_smul, ← rlIntegral_def, lemma_6_1 hDn hμ hx]
    have hDμ : (D j + μ • (1 : Matrix ι ι ℂ)).IsPositiveStable :=
      hDj.add_scalar_of_nonneg hμ.le
    have hgam_n : Matrix.gamma (D j + (n : ℂ) • 1) =
        Matrix.pochhammer (D j) n * Matrix.gamma (D j) :=
      Matrix.gamma_add_natCast hDj.spectrum_ne_neg_natCast n
    have hinv_n : Matrix.invGamma (D j + (n : ℂ) • 1 + μ • 1) =
        (Matrix.pochhammer (D j + μ • 1) n)⁻¹ * Matrix.invGamma (D j + μ • 1) := by
      have hid := Matrix.invGamma_eq_pochhammer_mul (D j + μ • 1) n
      rw [show D j + μ • (1 : Matrix ι ι ℂ) + (n : ℂ) • 1 =
        D j + (n : ℂ) • 1 + μ • 1 by abel] at hid
      rw [hid, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hDμ.pochhammer_isUnit_det n),
        Matrix.one_mul]
    have hcp_n : Matrix.cpow x (D j + (n : ℂ) • 1 + (μ - 1) • 1) =
        (x : ℂ) ^ n • Matrix.cpow x (D j + (μ - 1) • 1) := by
      rw [show D j + (n : ℂ) • (1 : Matrix ι ι ℂ) + (μ - 1) • 1 =
        (D j + (μ - 1) • 1) + (n : ℂ) • 1 by abel, Matrix.cpow_add_scalar hx,
        Complex.cpow_natCast]
    have hcomm_G_Pμ : Commute (Matrix.gamma (D j)) (Matrix.pochhammer (D j + μ • 1) n)⁻¹ :=
      commute_nonsing_inv_right (Matrix.pochhammer_comm ((Matrix.gamma_comm
        hDj.spectrum_ne_neg_natCast
        ((Commute.refl _).add_right ((Commute.one_right _).smul_right _))).symm) n).symm
    have hcomm_cp : Commute (Matrix.gamma (D j) * Matrix.invGamma (D j + μ • 1))
        (Matrix.cpow x (D j + (μ - 1) • 1)) := by
      refine Commute.mul_left ?_ ?_
      · exact (Matrix.cpow_comm_right (Matrix.gamma_comm hDj.spectrum_ne_neg_natCast
          ((Commute.refl _).add_right ((Commute.one_right _).smul_right _))).symm x).symm
      · exact (Matrix.cpow_comm_right (Matrix.invGamma_comm
          (((Commute.refl _).add_left ((Commute.one_left _).smul_left _)).add_right
            ((Commute.one_right _).smul_right _))).symm x).symm
    dsimp only [c_n, W]
    rw [hgam_n, hinv_n, hcp_n, pRqTerm_def (D := shiftParam D j (μ • 1)),
      pRqCoeff_shiftParam_eq j μ n (hDj.pochhammer_isUnit_det n) hcomm]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [div_eq_mul_inv, mul_comm ((x : ℂ) ^ n)]
    congr 1
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (Matrix.gamma (D j)) (Matrix.pochhammer (D j + μ • 1) n)⁻¹,
      hcomm_G_Pμ.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.gamma (D j)),
      hcomm_cp.eq, ← Matrix.mul_assoc]
  have hsum_prod : Summable fun n : ℕ ↦ pRqTerm A B C (shiftParam D j (μ • 1)) (x : ℂ) n * W := by
    refine ((hsum.mul_right (‖Complex.Gamma μ‖⁻¹ * ∫ t in Set.Ioo (0 : ℝ) x, g t)).of_norm_bounded
      fun n ↦ ?_).congr hterm_eq
    rw [norm_smul, norm_inv]
    have h1 : ‖∫ t in Set.Ioo (0 : ℝ) x, G n t‖ ≤
        ‖pRqTerm A B C D (x : ℂ) n‖ * ∫ t in Set.Ioo (0 : ℝ) x, g t :=
      (norm_integral_le_of_norm_le (hg_int.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono
        fun t ht ↦ hG_bound n t ht)).trans_eq (integral_const_mul _ _)
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by ring)
  have hunit_W : IsUnit W.det := by
    have h1 : Matrix.cpow x (D j + (μ - 1) • 1) *
        Matrix.cpow x (-(D j + (μ - 1) • (1 : Matrix ι ι ℂ))) = 1 := by
      rw [← Matrix.cpow_add_of_commute hx
        (Commute.neg_right (Commute.refl (D j + (μ - 1) • (1 : Matrix ι ι ℂ)))),
        add_neg_cancel, Matrix.cpow_zero_mat hx]
    have hdet := congrArg Matrix.det h1; rw [Matrix.det_mul, Matrix.det_one] at hdet
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (IsUnit.of_mul_eq_one _ hdet).mul
      ((Matrix.gamma_isUnit_det hDj.spectrum_ne_neg_natCast).mul
        (Matrix.invGamma_isUnit_det (hDj.add_scalar_of_nonneg hμ.le).spectrum_ne_neg_natCast))
  have hsum_shift : Summable fun n : ℕ ↦ pRqTerm A B C (shiftParam D j (μ • 1)) (x : ℂ) n :=
    (hsum_prod.mul_right W⁻¹).congr fun n ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv W hunit_W, Matrix.mul_one]
  rw [hswap]; simp_rw [hterm_eq]; rw [← tsum_mul_right_of_summable hsum_shift W, ← pRq_def,
    Matrix.mul_assoc]

/-- **Theorem 6.2 (entire case `p ≤ q + 1`)** (`arXiv:2210.12354`, Section 6):
unconditional fractional integral formula for all `x > 0` when `p ≤ q + 1` and `A, D k` are
positive stable. -/
theorem theorem_6_2_of_le {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (j : Fin q) {μ : ℂ} {x : ℝ}
    (hpq : p ≤ q + 1) (hA : A.IsPositiveStable) (hD : ∀ k : Fin q, (D k).IsPositiveStable)
    (hcomm : ∀ k : Fin q, Commute (D k) (D j)) (hμ : 0 < μ.re) (hx : 0 < x) :
    rlIntegral μ (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      pRq A B C (shiftParam D j (μ • 1)) (x : ℂ) *
        Matrix.cpow x (D j + (μ - 1) • 1) *
        (Matrix.gamma (D j) * Matrix.invGamma (D j + μ • 1)) :=
  theorem_6_2_of_summable j (hD j) hcomm hμ hx (summable_norm_pRqTerm_of_le hA hD hpq (x : ℂ))

/-- **Theorem 6.2 (unit-disk case `A = 1`, `p ≤ q + 2`)** (`arXiv:2210.12354`, Section 6):
unconditional fractional integral formula for `0 < x < 1` when `A = 1`,
`p ≤ q + 2`, and `B, D k` are positive stable. -/
theorem theorem_6_2_one_of_le {p q : ℕ} {B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (j : Fin q) {μ : ℂ} {x : ℝ}
    (hpq : p ≤ q + 2) (hB : B.IsPositiveStable) (hD : ∀ k : Fin q, (D k).IsPositiveStable)
    (hcomm : ∀ k : Fin q, Commute (D k) (D j)) (hμ : 0 < μ.re) (hx : 0 < x)
    (hx1 : ‖(x : ℂ)‖ < 1) :
    rlIntegral μ (fun t : ℝ ↦ pRq 1 B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      pRq 1 B C (shiftParam D j (μ • 1)) (x : ℂ) *
        Matrix.cpow x (D j + (μ - 1) • 1) *
        (Matrix.gamma (D j) * Matrix.invGamma (D j + μ • 1)) :=
  theorem_6_2_of_summable j (hD j) hcomm hμ hx
    (summable_norm_pRqTerm_one_of_le hB hD hpq hx1)

/-- Real-order specialization of Theorem 6.2 expressed directly via
`MeasureTheory.riemannLiouvilleIntegral`. -/
theorem theorem_6_2_real {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (j : Fin q) {μ x : ℝ}
    (hDj : (D j).IsPositiveStable) (hcomm : ∀ k : Fin q, Commute (D k) (D j))
    (hμ : 0 < μ) (hx : 0 < x)
    (hsum : Summable fun n : ℕ ↦ ‖pRqTerm A B C D (x : ℂ) n‖) :
    MeasureTheory.riemannLiouvilleIntegral μ 0
        (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      pRq A B C (shiftParam D j ((μ : ℂ) • 1)) (x : ℂ) *
        Matrix.cpow x (D j + ((μ : ℂ) - 1) • 1) *
        (Matrix.gamma (D j) * Matrix.invGamma (D j + (μ : ℂ) • 1)) := by
  rw [← rlIntegral_ofReal_eq_riemannLiouvilleIntegral hμ]
  exact theorem_6_2_of_summable j hDj hcomm (by simpa using hμ) hx hsum

end FractionalIntegralTransforms

/-! ### 5. Fractional Derivative Transform and Case-1 Erratum (Theorem 6.3, Eq. (6.8)) -/

section Theorem6_3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma matrix_mul_inv_rev {A B : Matrix ι ι ℂ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  calc (A * B) * (B⁻¹ * A⁻¹) = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv B hB, Matrix.mul_one, Matrix.mul_nonsing_inv A hA]

private lemma nat_factorial_add_le (a b : ℕ) :
    ((a + b).factorial : ℝ) ≤ ((a + b + 1 : ℕ) : ℝ) ^ a * (b.factorial : ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h1 : ((a + b + 1 : ℕ) : ℝ) ≤ ((a + b + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : a + b + 1 ≤ a + b + 1 + 1)
    have h2 : ((a + b + 1 : ℕ) : ℝ) ^ a ≤ ((a + b + 1 + 1 : ℕ) : ℝ) ^ a :=
      pow_le_pow_left₀ (by positivity) h1 a
    have ih' : ((a + b).factorial : ℝ) ≤ ((a + b + 1 + 1 : ℕ) : ℝ) ^ a * (b.factorial : ℝ) :=
      ih.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
    exact (mul_le_mul h1 ih' (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

private lemma summable_norm_pRqTerm_shiftParam_ball {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (j : Fin q) (c : ℂ) {R : ℝ}
    (hDj : (D j).IsPositiveStable)
    (hDenom : ∀ m : ℕ, IsUnit (D j + c • 1 + (m : ℂ) • 1).det)
    (hcomm : ∀ k : Fin q, Commute (D k) (D j))
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖) :
    ∀ w ∈ Metric.ball (0 : ℂ) R,
      Summable fun n : ℕ ↦ ‖pRqTerm A B C (shiftParam D j (c • 1)) w n‖ := by
  let X : Matrix ι ι ℂ := D j + c • 1
  let N₀ : ℕ := Nat.ceil (-X.spectralLowerRe) + 1
  let X' : Matrix ι ι ℂ := X + (N₀ : ℂ) • 1
  have hX' : X'.IsPositiveStable := by
    rw [Matrix.isPositiveStable_iff]
    intro z hz
    have hmem : z - (N₀ : ℂ) ∈ spectrum ℂ X := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hz ⊢
      rwa [show (z - (N₀ : ℂ)) • (1 : Matrix ι ι ℂ) - X = z • 1 - X' by
        dsimp only [X']; rw [sub_smul]; abel]
    have hlt : -X.spectralLowerRe < (N₀ : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil (-X.spectralLowerRe)) (by dsimp only [N₀]; push_cast; linarith)
    have hle := Matrix.spectralLowerRe_le_re hmem
    simp only [Complex.sub_re, Complex.natCast_re] at hle; linarith
  obtain ⟨K_D, hKD⟩ := l2_opNorm_pochhammer_le (D j)
  obtain ⟨C_X, _, hCX⟩ := l2_opNorm_pochhammer_inv_le hX'
  let E : ℕ := N₀ + K_D + Fintype.card ι + 1
  let M₁ : ℝ := (K_D + 1 : ℝ) ^ K_D * C_X * ‖(Matrix.pochhammer X N₀)⁻¹‖
  let M₀ : ℝ := max (max M₁ 1) (Finset.sup' (Finset.range (N₀ + 1))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    fun n ↦ ‖Matrix.pochhammer (D j) n * (Matrix.pochhammer X n)⁻¹‖)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (le_max_left _ _)
  have hratio : ∀ n : ℕ, ‖Matrix.pochhammer (D j) n * (Matrix.pochhammer X n)⁻¹‖ ≤
      M₀ * (n + 1 : ℝ) ^ E := fun n ↦ by
    by_cases hn : n < N₀ + 1
    · have h1 : ‖Matrix.pochhammer (D j) n * (Matrix.pochhammer X n)⁻¹‖ ≤ M₀ :=
        (Finset.le_sup' (f := fun m ↦ ‖Matrix.pochhammer (D j) m * (Matrix.pochhammer X m)⁻¹‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      have hpow : (1 : ℝ) ≤ (n + 1 : ℝ) ^ E :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact (le_mul_of_one_le_right hM₀_pos.le hpow).trans' (by linarith)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : N₀ ≤ n)
      rw [add_comm m N₀, Matrix.pochhammer_add X N₀ m,
        matrix_mul_inv_rev (Matrix.pochhammer_isUnit_det N₀ fun k _ ↦ hDenom k)
          (hX'.pochhammer_isUnit_det m)]
      have hmul : ‖Matrix.pochhammer (D j) (N₀ + m) *
            ((Matrix.pochhammer X' m)⁻¹ * (Matrix.pochhammer X N₀)⁻¹)‖ ≤
          ‖Matrix.pochhammer (D j) (N₀ + m)‖ *
            (‖(Matrix.pochhammer X' m)⁻¹‖ * ‖(Matrix.pochhammer X N₀)⁻¹‖) :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      have hm_le : (m + 1 : ℝ) ≤ (N₀ + m + 1 : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ N₀ + m + 1)
      have hKD_le : (N₀ + m + K_D : ℝ) ≤ (K_D + 1 : ℝ) * (N₀ + m + 1 : ℝ) := by
        have : (0 : ℝ) ≤ N₀ + m := by positivity
        have : (0 : ℝ) ≤ K_D := Nat.cast_nonneg _
        nlinarith
      have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hbd_D : ‖Matrix.pochhammer (D j) (N₀ + m)‖ ≤
          (N₀ + m + 1 : ℝ) ^ N₀ * (m.factorial : ℝ) *
            ((K_D + 1 : ℝ) ^ K_D * (N₀ + m + 1 : ℝ) ^ K_D) := by
        have h1 := hKD (N₀ + m); push_cast at h1 ⊢
        have h2 : ((N₀ + m + K_D : ℝ) ^ K_D) ≤ ((K_D + 1 : ℝ) * (N₀ + m + 1 : ℝ)) ^ K_D :=
          pow_le_pow_left₀ (by positivity) hKD_le K_D
        rw [mul_pow] at h2
        exact h1.trans (mul_le_mul (by exact_mod_cast nat_factorial_add_le N₀ m) h2
          (by positivity) (by positivity))
      have hbd_X : ‖(Matrix.pochhammer X' m)⁻¹‖ ≤
          C_X * (N₀ + m + 1 : ℝ) ^ (Fintype.card ι + 1) / (m.factorial : ℝ) :=
        (hCX m).trans (by gcongr)
      have hmain : ‖Matrix.pochhammer (D j) (N₀ + m)‖ *
            (‖(Matrix.pochhammer X' m)⁻¹‖ * ‖(Matrix.pochhammer X N₀)⁻¹‖) ≤
          M₁ * (N₀ + m + 1 : ℝ) ^ E := by
        calc ‖Matrix.pochhammer (D j) (N₀ + m)‖ *
              (‖(Matrix.pochhammer X' m)⁻¹‖ * ‖(Matrix.pochhammer X N₀)⁻¹‖)
            ≤ ((N₀ + m + 1 : ℝ) ^ N₀ * (m.factorial : ℝ) *
                  ((K_D + 1 : ℝ) ^ K_D * (N₀ + m + 1 : ℝ) ^ K_D)) *
                ((C_X * (N₀ + m + 1 : ℝ) ^ (Fintype.card ι + 1) / (m.factorial : ℝ)) *
                  ‖(Matrix.pochhammer X N₀)⁻¹‖) := by gcongr
          _ = M₁ * (N₀ + m + 1 : ℝ) ^ E := by
              dsimp only [M₁, E]; rw [pow_add, pow_add]; field_simp [hm_pos.ne']; ring
      refine hmul.trans (hmain.trans ?_)
      push_cast; gcongr; exact (le_max_left M₁ 1).trans (le_max_left _ _)
  have hterm_eq : ∀ (w : ℂ) (n : ℕ), pRqTerm A B C (shiftParam D j (c • 1)) w n =
      pRqTerm A B C D w n * (Matrix.pochhammer (D j) n * (Matrix.pochhammer X n)⁻¹) := fun w n ↦ by
    rw [pRqTerm_def, pRqTerm_def, smul_mul_assoc]
    exact congrArg _ (pRqCoeff_shiftParam_eq j c n (hDj.pochhammer_isUnit_det n) hcomm)
  intro w hw
  have hw_lt : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
  let r : ℝ := (‖w‖ + R) / 2
  have hwr : ‖w‖ < r := by dsimp only [r]; linarith
  have hrR : r < R := by dsimp only [r]; linarith
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hwr
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hrR
  let q₀ : ℝ := ‖w‖ / r
  have hq₀0 : 0 ≤ q₀ := div_nonneg (norm_nonneg w) hr0.le
  have hq₀1 : q₀ < 1 := (div_lt_one hr0).mpr hwr
  have hpoly : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ E * q₀ ^ n) atTop (𝓝 0) := by
    by_cases hq0 : q₀ = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn; simp [hq0, zero_pow (by omega : n ≠ 0)]
    · have hshift : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ E * q₀ ^ (n + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_pow_const_mul_const_pow_of_lt_one E hq₀0 hq₀1).comp (tendsto_add_atTop_nat 1)
      have hdiv := hshift.div_const q₀; rw [zero_div] at hdiv
      exact hdiv.congr fun n ↦ by rw [mul_div_assoc, pow_succ q₀ n, mul_div_cancel_right₀ _ hq0]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hpoly).2 1 zero_lt_one)
  let C₀ : ℝ := max 1 (Finset.sup' (Finset.range (N + 1))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) fun n ↦ (n + 1 : ℝ) ^ E * q₀ ^ n)
  have hpoly_bd : ∀ n : ℕ, (n + 1 : ℝ) ^ E * q₀ ^ n ≤ C₀ := fun n ↦ by
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (f := fun m : ℕ ↦ ((m : ℝ) + 1) ^ E * q₀ ^ m)
        (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · exact (hN n (by omega)).le.trans (le_max_left _ _)
  refine ((hsum (r : ℂ) hr_ball).mul_left (M₀ * C₀)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [hterm_eq w n]
  have hw_split : ‖w‖ ^ n = q₀ ^ n * r ^ n := by
    dsimp only [q₀]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr0.ne')]
  have hterm_r : ‖pRqTerm A B C D w n‖ = q₀ ^ n * ‖pRqTerm A B C D (r : ℂ) n‖ := by
    rw [pRqTerm_def, pRqTerm_def, norm_smul, norm_smul, norm_div, norm_div, norm_pow, norm_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hr0.le, hw_split]; ring
  calc ‖pRqTerm A B C D w n * (Matrix.pochhammer (D j) n * (Matrix.pochhammer X n)⁻¹)‖
      ≤ ‖pRqTerm A B C D w n‖ * ‖Matrix.pochhammer (D j) n * (Matrix.pochhammer X n)⁻¹‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (q₀ ^ n * ‖pRqTerm A B C D (r : ℂ) n‖) * (M₀ * (n + 1 : ℝ) ^ E) := by
        rw [hterm_r]
        exact mul_le_mul_of_nonneg_left (hratio n) (mul_nonneg (pow_nonneg hq₀0 n) (norm_nonneg _))
    _ = M₀ * ((n + 1 : ℝ) ^ E * q₀ ^ n) * ‖pRqTerm A B C D (r : ℂ) n‖ := by ring
    _ ≤ (M₀ * C₀) * ‖pRqTerm A B C D (r : ℂ) n‖ := by gcongr; exact hpoly_bd n

private lemma contDiffOn_pRq_ofReal {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} {R : ℝ}
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ pRq A B C D (t : ℂ)) (Complex.ofReal ⁻¹' Metric.ball 0 R) := by
  have hcd : ContDiffOn ℂ ∞ (pRq A B C D) (Metric.ball 0 R) :=
    (differentiableOn_pRq_of_summable hsum).contDiffOn Metric.isOpen_ball
  exact (hcd.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
    (Set.mapsTo_preimage _ _)

private lemma contDiffOn_cpow_Ioi (M : Matrix ι ι ℂ) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ Matrix.cpow t M) (Set.Ioi (0 : ℝ)) := by
  have hlog : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (Real.log t : ℂ)) (Set.Ioi (0 : ℝ)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn fun t ht ↦
      (Real.contDiffAt_log.mpr (Set.mem_Ioi.mp ht).ne').contDiffWithinAt
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
    (contDiff_iff_contDiffAt.mpr fun x ↦
      (NormedSpace.exp_analytic (𝕂 := ℂ) x).contDiffAt).restrict_scalars ℝ
  exact (hexp.comp_contDiffOn (hlog.smul contDiffOn_const)).congr fun t ht ↦
    Matrix.cpow_of_pos (Set.mem_Ioi.mp ht) M

private lemma iteratedDeriv_mul_const_of_contDiffOn {S : Set ℝ} (hS : IsOpen S)
    (K : Matrix ι ι ℂ) :
    ∀ (k : ℕ) {f : ℝ → Matrix ι ι ℂ} {x : ℝ},
      x ∈ S → ContDiffOn ℝ k f S →
      iteratedDeriv k (fun t : ℝ ↦ f t * K) x = iteratedDeriv k f x * K
  | 0, _, _, _, _ => by simp
  | k + 1, f, x, hx, hf => by
    rw [Nat.cast_add, Nat.cast_one] at hf
    have hsucc := (contDiffOn_succ_iff_deriv_of_isOpen hS).mp hf
    have hev : deriv (fun t : ℝ ↦ f t * K) =ᶠ[𝓝 x] fun t : ℝ ↦ deriv f t * K := by
      filter_upwards [hS.mem_nhds hx] with y hy
      exact ((hsucc.1.differentiableAt (hS.mem_nhds hy)).hasDerivAt.mul_const K).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hev.iteratedDeriv_eq k,
      iteratedDeriv_mul_const_of_contDiffOn hS K k hx hsucc.2.2]

private lemma hasDerivAt_pRq_shiftParam_mul_cpow {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {M : Fin q → Matrix ι ι ℂ} (j : Fin q) {R t : ℝ}
    (hsumM : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C M w n‖)
    (hsumM1 : ∀ w ∈ Metric.ball (0 : ℂ) R,
      Summable fun n : ℕ ↦ ‖pRqTerm A B C (shiftParam M j 1) w n‖)
    (hMj : IsUnit (M j).det)
    (hMj1 : ∀ m : ℕ, IsUnit (M j + 1 + (m : ℂ) • 1).det)
    (hcomm : ∀ l : Fin q, Commute (M l) (M j))
    (ht : 0 < t) (htR : (t : ℂ) ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt
      (fun u : ℝ ↦ pRq A B C (shiftParam M j 1) (u : ℂ) * Matrix.cpow u (M j))
      (pRq A B C M (t : ℂ) * Matrix.cpow t (M j - 1) * M j) t := by
  let N : Fin q → Matrix ι ι ℂ := shiftParam M j 1
  have hd_pRq : HasDerivAt (fun u : ℝ ↦ pRq A B C N (u : ℂ))
      (deriv (pRq A B C N) (t : ℂ)) t := by
    have hdc := (differentiableOn_pRq_of_summable hsumM1 (t : ℂ) htR).differentiableAt
      (Metric.isOpen_ball.mem_nhds htR) |>.hasDerivAt
    have hd_real := (hdc.hasFDerivAt.restrictScalars ℝ).comp t (Complex.ofRealCLM.hasFDerivAt)
    exact hd_real.hasDerivAt.congr_deriv (by simp [N])
  have hd_cpow : HasDerivAt (fun u : ℝ ↦ Matrix.cpow u (M j))
      (t⁻¹ • (M j * Matrix.cpow t (M j))) t := Matrix.hasDerivAt_cpow (M j) ht
  refine (hd_pRq.mul hd_cpow).congr_deriv ?_
  have hcp_split : Matrix.cpow t (M j) = (t : ℂ) • Matrix.cpow t (M j - 1) := by
    nth_rw 1 [(show M j = (M j - 1) + (1 : ℂ) • 1 by rw [one_smul, sub_add_cancel])]
    rw [Matrix.cpow_add_scalar ht, Complex.cpow_one]
  have htheta : deriv (pRq A B C N) (t : ℂ) * Matrix.cpow t (M j) =
      (∑' n : ℕ, (n : ℂ) • pRqTerm A B C N (t : ℂ) n) * Matrix.cpow t (M j - 1) := by
    rw [hcp_split, Matrix.mul_smul, ← smul_mul_assoc, theta_pRq_of_summable hsumM1 htR]
  have hcp_term : pRq A B C N (t : ℂ) * (t⁻¹ • (M j * Matrix.cpow t (M j))) =
      (pRq A B C N (t : ℂ) * M j) * Matrix.cpow t (M j - 1) := by
    rw [hcp_split]
    simp only [Matrix.mul_smul]
    rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
      Complex.ofReal_one, one_smul, Matrix.mul_assoc]
  have hsum_N : Summable fun n : ℕ ↦ pRqTerm A B C N (t : ℂ) n := (hsumM1 (t : ℂ) htR).of_norm
  have hsum_theta : Summable fun n : ℕ ↦ (n : ℂ) • pRqTerm A B C N (t : ℂ) n := by
    have hsh : Summable fun n : ℕ ↦ ((t : ℂ) ^ n / (n.factorial : ℂ)) • pRqCoeff A B C N (n + 1) :=
      (summable_norm_shift_pow_div_factorial (M := pRqCoeff A B C N)
        (fun w hw ↦ by simpa only [pRqTerm_def] using hsumM1 w hw) 1 htR).of_norm
    have hsucc : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) • pRqTerm A B C N (t : ℂ) (n + 1) := by
      refine (hsh.const_smul (t : ℂ)).congr fun n ↦ ?_
      rw [pRqTerm_def, smul_smul, smul_smul]
      refine congrArg (· • pRqCoeff A B C N (n + 1)) ?_
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]; field_simp [hn1]
    exact (summable_nat_add_iff 1).mp hsucc
  have hterm_comb : ∀ n : ℕ,
      (n : ℂ) • pRqTerm A B C N (t : ℂ) n + pRqTerm A B C N (t : ℂ) n * M j =
        pRqTerm A B C M (t : ℂ) n * M j := fun n ↦ by
    have hunit0 : IsUnit (Matrix.pochhammer (M j) n).det :=
      Matrix.pochhammer_isUnit_det n fun k _ ↦ by
        cases k with
        | zero => simpa using hMj
        | succ k =>
          have heq : M j + ((k + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ) = M j + 1 + (k : ℂ) • 1 := by
            rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
          rw [heq]; exact hMj1 k
    have hunit1 : IsUnit (Matrix.pochhammer (M j + 1) n).det :=
      Matrix.pochhammer_isUnit_det n fun k _ ↦ hMj1 k
    have hpoch_inv : (Matrix.pochhammer (M j + 1) n)⁻¹ * (M j + (n : ℂ) • 1) =
        (Matrix.pochhammer (M j) n)⁻¹ * M j := by
      have hid : Matrix.pochhammer (M j) n * (M j + (n : ℂ) • 1) =
          M j * Matrix.pochhammer (M j + 1) n := by
        rw [← Matrix.pochhammer_succ_right, Matrix.pochhammer_succ_left]
      have hcomm_M01 : Commute (M j + 1) (M j) := (Commute.refl (M j)).add_left (Commute.one_left _)
      have hc2 : Commute (Matrix.pochhammer (M j + 1) n) (M j) :=
        Matrix.pochhammer_comm hcomm_M01 n
      have hc1 : Commute (Matrix.pochhammer (M j + 1) n) (Matrix.pochhammer (M j) n)⁻¹ :=
        commute_nonsing_inv_right (Matrix.pochhammer_comm (hc2.symm) n).symm
      calc (Matrix.pochhammer (M j + 1) n)⁻¹ * (M j + (n : ℂ) • 1)
          = (Matrix.pochhammer (M j + 1) n)⁻¹ * ((Matrix.pochhammer (M j) n)⁻¹ *
              (Matrix.pochhammer (M j) n * (M j + (n : ℂ) • 1))) := by
            rw [← Matrix.mul_assoc (Matrix.pochhammer (M j) n)⁻¹,
              Matrix.nonsing_inv_mul _ hunit0, Matrix.one_mul]
        _ = (Matrix.pochhammer (M j + 1) n)⁻¹ *
              (Matrix.pochhammer (M j + 1) n * ((Matrix.pochhammer (M j) n)⁻¹ * M j)) := by
            rw [hid, ← hc2.eq, ← Matrix.mul_assoc (Matrix.pochhammer (M j) n)⁻¹, ← hc1.eq,
              Matrix.mul_assoc (Matrix.pochhammer (M j + 1) n)]
        _ = (Matrix.pochhammer (M j) n)⁻¹ * M j := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit1, Matrix.one_mul]
    have hN_eq : N = shiftParam M j ((1 : ℂ) • 1) := by simp [N]
    simp_rw [pRqTerm_def]
    rw [smul_mul_assoc, smul_comm (n : ℂ), ← smul_add, smul_mul_assoc]
    congr 1
    calc (n : ℂ) • pRqCoeff A B C N n + pRqCoeff A B C N n * M j
        = pRqCoeff A B C N n * (M j + (n : ℂ) • 1) := by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, add_comm]
      _ = pRqCoeff A B C M n * (Matrix.pochhammer (M j) n *
            ((Matrix.pochhammer (M j + 1) n)⁻¹ * (M j + (n : ℂ) • 1))) := by
          rw [hN_eq, pRqCoeff_shiftParam_eq j 1 n hunit0 hcomm, one_smul, Matrix.mul_assoc,
            Matrix.mul_assoc]
      _ = pRqCoeff A B C M n * M j := by
          rw [hpoch_inv, ← Matrix.mul_assoc (Matrix.pochhammer (M j) n),
            Matrix.mul_nonsing_inv _ hunit0, Matrix.one_mul]
  have hcomm_cp : Commute (M j) (Matrix.cpow t (M j - 1)) :=
    (Matrix.cpow_comm_right
      (Commute.sub_left (Commute.refl (M j)) (Commute.one_left (M j))) t).symm
  rw [htheta, hcp_term, ← Matrix.add_mul, pRq_def (D := N),
    tsum_mul_right_of_summable hsum_N (M j), ← hsum_theta.tsum_add (hsum_N.mul_right (M j))]
  simp_rw [hterm_comb]
  rw [← tsum_mul_right_of_summable (hsumM (t : ℂ) htR).of_norm (M j), ← pRq_def,
    Matrix.mul_assoc, hcomm_cp.eq, ← Matrix.mul_assoc]

private lemma iteratedDeriv_pRq_mul_cpow_add_natCast {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D₀ : Fin q → Matrix ι ι ℂ} (j : Fin q) {R : ℝ}
    (hDenom : ∀ m : ℕ, IsUnit (D₀ j + (m : ℂ) • 1).det)
    (hcomm : ∀ l : Fin q, Commute (D₀ l) (D₀ j))
    (hsum_all : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R,
      Summable fun n : ℕ ↦ ‖pRqTerm A B C (shiftParam D₀ j ((k : ℂ) • 1)) w n‖) :
    ∀ (r : ℕ) {x : ℝ}, 0 < x → (x : ℂ) ∈ Metric.ball (0 : ℂ) R →
      iteratedDeriv r (fun t : ℝ ↦
        pRq A B C (shiftParam D₀ j ((r : ℂ) • 1)) (t : ℂ) *
          Matrix.cpow t (D₀ j + (r : ℂ) • 1 - 1)) x =
      pRq A B C D₀ (x : ℂ) * Matrix.cpow x (D₀ j - 1) * Matrix.pochhammer (D₀ j) r
  | 0, x, _, _ => by
    have h0 : shiftParam D₀ j (((0 : ℕ) : ℂ) • 1) = D₀ := by
      ext l a b; by_cases hlj : l = j <;> simp [hlj]
    rw [h0]; simp
  | r + 1, x, hx, hxR => by
    let S : Set ℝ := Set.Ioi (0 : ℝ) ∩ Complex.ofReal ⁻¹' Metric.ball (0 : ℂ) R
    have hS : IsOpen S := isOpen_Ioi.inter (Metric.isOpen_ball.preimage Complex.continuous_ofReal)
    have hxS : x ∈ S := ⟨hx, hxR⟩
    let M : Fin q → Matrix ι ι ℂ := shiftParam D₀ j ((r : ℂ) • 1)
    have hM1 : shiftParam M j 1 = shiftParam D₀ j (((r + 1 : ℕ) : ℂ) • 1) := by
      ext l a b
      by_cases hlj : l = j
      · subst hlj
        simp only [M, shiftParam_self, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
      · simp [M, hlj]
    have hexp : D₀ j + (((r + 1 : ℕ) : ℂ) • (1 : Matrix ι ι ℂ)) - 1 = M j := by
      dsimp only [M]
      rw [shiftParam_self, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
    have hMj_unit : IsUnit (M j).det := by
      dsimp only [M]; rw [shiftParam_self]; exact hDenom r
    have hMj1_unit : ∀ m : ℕ, IsUnit (M j + 1 + (m : ℂ) • 1).det := fun m ↦ by
      dsimp only [M]
      rw [shiftParam_self, show D₀ j + (r : ℂ) • (1 : Matrix ι ι ℂ) + 1 + (m : ℂ) • 1 =
        D₀ j + ((r + 1 + m : ℕ) : ℂ) • 1 by push_cast; module]
      exact hDenom (r + 1 + m)
    have hcomm_M : ∀ l : Fin q, Commute (M l) (M j) := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; exact Commute.refl _
      · dsimp only [M]; rw [shiftParam_of_ne _ hlj, shiftParam_self]
        exact (hcomm l).add_right ((Commute.one_right _).smul_right _)
    have hsum1 : ∀ w ∈ Metric.ball (0 : ℂ) R,
        Summable fun n : ℕ ↦ ‖pRqTerm A B C (shiftParam M j 1) w n‖ := by
      rw [hM1]; exact hsum_all (r + 1)
    have hev : deriv (fun t : ℝ ↦
        pRq A B C (shiftParam D₀ j (((r + 1 : ℕ) : ℂ) • 1)) (t : ℂ) *
          Matrix.cpow t (D₀ j + (((r + 1 : ℕ) : ℂ) • 1) - 1)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (pRq A B C M (t : ℂ) * Matrix.cpow t (D₀ j + (r : ℂ) • 1 - 1)) * M j := by
      filter_upwards [hS.mem_nhds hxS] with t ht
      have hdt := hasDerivAt_pRq_shiftParam_mul_cpow j (hsum_all r) hsum1
        hMj_unit hMj1_unit hcomm_M ht.1 ht.2
      dsimp only [M] at hM1
      rw [hM1] at hdt
      have hdt' : HasDerivAt (fun u : ℝ ↦
          pRq A B C (shiftParam D₀ j (((r + 1 : ℕ) : ℂ) • 1)) (u : ℂ) *
            Matrix.cpow u (D₀ j + (((r + 1 : ℕ) : ℂ) • 1) - 1))
          (pRq A B C M (t : ℂ) * Matrix.cpow t (D₀ j + (r : ℂ) • 1 - 1) * M j) t := by
        rw [hexp]; dsimp only [M] at hdt ⊢; simpa only [shiftParam_self] using hdt
      rw [hdt'.deriv]
    have hcd_f : ContDiffOn ℝ r (fun t : ℝ ↦
        pRq A B C M (t : ℂ) * Matrix.cpow t (D₀ j + (r : ℂ) • 1 - 1)) S :=
      (((contDiffOn_pRq_ofReal (hsum_all r)).mono Set.inter_subset_right).mul
        ((contDiffOn_cpow_Ioi (D₀ j + (r : ℂ) • 1 - 1)).mono Set.inter_subset_left)).of_le
          (WithTop.coe_le_coe.mpr le_top)
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq r,
      iteratedDeriv_mul_const_of_contDiffOn hS (M j) r hxS hcd_f,
      iteratedDeriv_pRq_mul_cpow_add_natCast j hDenom hcomm hsum_all r hx hxR,
      Matrix.mul_assoc]
    congr 1; dsimp only [M]; rw [shiftParam_self, ← Matrix.pochhammer_succ_right]

/-- **Theorem 6.3 (repaired sharp version, convergence-hypothesis form)**
(`arXiv:2210.12354`, Section 6, repaired Eq. (6.8)):
under positive stability of `D j`, denominator invertibility of `shiftParam D j (-μ • 1)`,
commutation `Commute (D k) (D j)`, `0 < μ.re`, `0 < x`, and absolute convergence on an open disk
`Metric.ball 0 R` containing `x`,
`(D^μ ({}_pR_q(A, B; t) t^{D_j - I}))(x)` equals
`{}_pR_q(D_j - μ I; x) x^{D_j - (μ + 1) I} Γ(D_j) Γ⁻¹(D_j - μ I)`. -/
theorem theorem_6_3_repaired_of_summable {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (j : Fin q) {μ : ℂ} {x R : ℝ}
    (hDj : (D j).IsPositiveStable)
    (hDenom : IsDenomInvertible (shiftParam D j (-μ • 1)))
    (hcomm : ∀ k : Fin q, Commute (D k) (D j))
    (_hμ : 0 < μ.re) (hx : 0 < x) (hxR : (x : ℂ) ∈ Metric.ball (0 : ℂ) R)
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖) :
    rlDeriv μ (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      pRq A B C (shiftParam D j (-μ • 1)) (x : ℂ) *
        Matrix.cpow x (D j - (μ + 1) • 1) *
        (Matrix.gamma (D j) * Matrix.invGamma (D j - μ • 1)) := by
  let r : ℕ := Nat.floor μ.re + 1
  let D₀ : Fin q → Matrix ι ι ℂ := shiftParam D j (-μ • 1)
  have hD0_eq : D₀ j = D j - μ • 1 := by
    dsimp only [D₀]; rw [shiftParam_self, neg_smul, ← sub_eq_add_neg]
  have hr_re : 0 < ((r : ℂ) - μ).re := by
    rw [Complex.sub_re, Complex.natCast_re]
    dsimp only [r]; push_cast; linarith [Nat.lt_floor_add_one μ.re]
  let K : Matrix ι ι ℂ := Matrix.gamma (D j) * Matrix.invGamma (D j + ((r : ℂ) - μ) • 1)
  let S : Set ℝ := Set.Ioi (0 : ℝ) ∩ Complex.ofReal ⁻¹' Metric.ball (0 : ℂ) R
  have hS : IsOpen S := isOpen_Ioi.inter (Metric.isOpen_ball.preimage Complex.continuous_ofReal)
  have hxS : x ∈ S := ⟨hx, hxR⟩
  have hshift_eq : ∀ k : ℕ, shiftParam D₀ j ((k : ℂ) • 1) = shiftParam D j (((k : ℂ) - μ) • 1) :=
    fun k ↦ by
      funext l; by_cases hlj : l = j
      · subst hlj; simp only [D₀, shiftParam_self]
        rw [sub_eq_neg_add, add_smul, neg_smul, add_assoc]
      · simp [D₀, hlj]
  have hDenom_D₀ : ∀ m : ℕ, IsUnit (D₀ j + (m : ℂ) • 1).det := fun m ↦ by
    simpa [D₀, shiftParam_self, sub_eq_add_neg, neg_smul] using
      (isDenomInvertible_iff.mp hDenom) j m
  have hcomm_D₀ : ∀ l : Fin q, Commute (D₀ l) (D₀ j) := fun l ↦ by
    by_cases hlj : l = j
    · subst hlj; exact Commute.refl _
    · dsimp only [D₀]; rw [shiftParam_of_ne _ hlj, shiftParam_self]
      exact (hcomm l).add_right ((Commute.one_right _).smul_right _)
  have hsum_all : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R,
      Summable fun n : ℕ ↦ ‖pRqTerm A B C (shiftParam D₀ j ((k : ℂ) • 1)) w n‖ := fun k ↦ by
    rw [hshift_eq k]
    refine summable_norm_pRqTerm_shiftParam_ball j (((k : ℂ) - μ)) hDj (fun m ↦ ?_) hcomm hsum
    have hm := hDenom_D₀ (k + m); dsimp only [D₀] at hm; rw [shiftParam_self] at hm
    rwa [show D j + ((k : ℂ) - μ) • (1 : Matrix ι ι ℂ) + (m : ℂ) • 1 =
      D j + -μ • 1 + ((k + m : ℕ) : ℂ) • 1 by push_cast; module]
  have hexp_eq : D₀ j + (r : ℂ) • (1 : Matrix ι ι ℂ) - 1 = D j + ((r : ℂ) - μ - 1) • 1 := by
    rw [hD0_eq, sub_smul, sub_smul, one_smul]; abel
  have hev : rlIntegral ((r : ℂ) - μ)
        (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (pRq A B C (shiftParam D₀ j ((r : ℂ) • 1)) (t : ℂ) *
        Matrix.cpow t (D₀ j + (r : ℂ) • 1 - 1)) * K := by
    filter_upwards [hS.mem_nhds hxS] with t ht
    rw [theorem_6_2_of_summable j hDj hcomm hr_re ht.1 (hsum (t : ℂ) ht.2), ← hshift_eq r, hexp_eq]
  have hcd_r : ContDiffOn ℝ r (fun t : ℝ ↦
      pRq A B C (shiftParam D₀ j ((r : ℂ) • 1)) (t : ℂ) *
        Matrix.cpow t (D₀ j + (r : ℂ) • 1 - 1)) S :=
    (((contDiffOn_pRq_ofReal (hsum_all r)).mono Set.inter_subset_right).mul
      ((contDiffOn_cpow_Ioi (D₀ j + (r : ℂ) • 1 - 1)).mono Set.inter_subset_left)).of_le
        (WithTop.coe_le_coe.mpr le_top)
  rw [rlDeriv_def, rlDerivOrder_def]
  change iteratedDeriv r (rlIntegral ((r : ℂ) - μ) _) x = _
  rw [hev.iteratedDeriv_eq r, iteratedDeriv_mul_const_of_contDiffOn hS K r hxS hcd_r,
    iteratedDeriv_pRq_mul_cpow_add_natCast j hDenom_D₀ hcomm_D₀ hsum_all r hx hxR,
    Matrix.mul_assoc]
  have hcomm_K : Commute (Matrix.pochhammer (D₀ j) r) (Matrix.gamma (D j)) := by
    rw [hD0_eq]
    exact Matrix.pochhammer_comm ((Matrix.gamma_comm hDj.spectrum_ne_neg_natCast
      ((Commute.refl _).sub_right ((Commute.one_right _).smul_right _))).symm) r
  have hgam_eq :
      Matrix.pochhammer (D₀ j) r * K = Matrix.gamma (D j) * Matrix.invGamma (D j - μ • 1) := by
    dsimp only [K]; rw [← Matrix.mul_assoc, hcomm_K.eq, Matrix.mul_assoc]; congr 1
    rw [show D j + ((r : ℂ) - μ) • (1 : Matrix ι ι ℂ) = D₀ j + (r : ℂ) • 1 by
      rw [hD0_eq, sub_smul]; abel, hD0_eq, ← Matrix.invGamma_eq_pochhammer_mul]
  rw [hgam_eq]; congr 1; congr 1; rw [hD0_eq, add_smul, one_smul]; abel

/-- **Theorem 6.3 (repaired entire case `p ≤ q + 1`)** (`arXiv:2210.12354`, Section 6,
repaired Eq. (6.8)). -/
theorem theorem_6_3_repaired_of_le {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (j : Fin q) {μ : ℂ} {x : ℝ}
    (hpq : p ≤ q + 1) (hA : A.IsPositiveStable) (hD : ∀ k : Fin q, (D k).IsPositiveStable)
    (hDenom : IsDenomInvertible (shiftParam D j (-μ • 1)))
    (hcomm : ∀ k : Fin q, Commute (D k) (D j)) (hμ : 0 < μ.re) (hx : 0 < x) :
    rlDeriv μ (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      pRq A B C (shiftParam D j (-μ • 1)) (x : ℂ) *
        Matrix.cpow x (D j - (μ + 1) • 1) *
        (Matrix.gamma (D j) * Matrix.invGamma (D j - μ • 1)) := by
  have hxR : (x : ℂ) ∈ Metric.ball (0 : ℂ) (x + 1) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.le]; linarith
  exact theorem_6_3_repaired_of_summable j (hD j) hDenom hcomm hμ hx hxR
    fun w _ ↦ summable_norm_pRqTerm_of_le hA hD hpq w

/-- **Theorem 6.3 (repaired unit-disk case `A = 1`, `p ≤ q + 2`)** (`arXiv:2210.12354`,
Section 6, repaired Eq. (6.8)). -/
theorem theorem_6_3_repaired_one_of_le {p q : ℕ} {B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (j : Fin q) {μ : ℂ} {x : ℝ}
    (hpq : p ≤ q + 2) (hB : B.IsPositiveStable) (hD : ∀ k : Fin q, (D k).IsPositiveStable)
    (hDenom : IsDenomInvertible (shiftParam D j (-μ • 1)))
    (hcomm : ∀ k : Fin q, Commute (D k) (D j)) (hμ : 0 < μ.re) (hx : 0 < x)
    (hx1 : ‖(x : ℂ)‖ < 1) :
    rlDeriv μ (fun t : ℝ ↦ pRq 1 B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      pRq 1 B C (shiftParam D j (-μ • 1)) (x : ℂ) *
        Matrix.cpow x (D j - (μ + 1) • 1) *
        (Matrix.gamma (D j) * Matrix.invGamma (D j - μ • 1)) := by
  have hxR : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hx1
  exact theorem_6_3_repaired_of_summable j (hD j) hDenom hcomm hμ hx hxR
    fun w hw ↦ summable_norm_pRqTerm_one_of_le hB hD hpq (by
      simpa [Metric.mem_ball, dist_zero_right] using hw)

/-- Real-order specialization of the repaired Theorem 6.3 expressed via
`MeasureTheory.riemannLiouvilleDerivOrder`. -/
theorem theorem_6_3_real {p q : ℕ} {A B : Matrix ι ι ℂ}
    {C : Fin p → Matrix ι ι ℂ} {D : Fin q → Matrix ι ι ℂ} (j : Fin q) {μ x R : ℝ}
    (hDj : (D j).IsPositiveStable)
    (hDenom : IsDenomInvertible (shiftParam D j (-(μ : ℂ) • 1)))
    (hcomm : ∀ k : Fin q, Commute (D k) (D j))
    (hμ : 0 < μ) (hx : 0 < x) (hxR : (x : ℂ) ∈ Metric.ball (0 : ℂ) R)
    (hsum : ∀ w ∈ Metric.ball (0 : ℂ) R, Summable fun n : ℕ ↦ ‖pRqTerm A B C D w n‖) :
    MeasureTheory.riemannLiouvilleDerivOrder (Nat.floor μ + 1) μ 0
        (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D j - 1)) x =
      pRq A B C (shiftParam D j (-(μ : ℂ) • 1)) (x : ℂ) *
        Matrix.cpow x (D j - ((μ : ℂ) + 1) • 1) *
        (Matrix.gamma (D j) * Matrix.invGamma (D j - (μ : ℂ) • 1)) := by
  rw [← rlDeriv_ofReal_eq_riemannLiouvilleDerivOrder hμ.le]
  simpa using theorem_6_3_repaired_of_summable j hDj hDenom hcomm (by simpa using hμ) hx hxR hsum

private lemma ascPochhammer_eval_ofReal (n : ℕ) (r : ℝ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; rfl

/-- **Case-1 refutation of literal Eq. (6.8)** in `arXiv:2210.12354` (Section 6, L411):
for `ι = Fin 1`, `p = 1`, `q = 1`, `A = 1`, `B = 1`, `C = ![1]`, `D = ![(3 : ℂ) • 1]`, `j = 0`,
`μ = 1 / 2`, and `x = 2`, every standing and local hypothesis holds (in particular `D 0` and
`D 0 - μ • 1 = (5 / 2 : ℂ) • 1` are positive stable), yet the paper's literal Eq. (6.8) with
exponent `D 0 - (μ - 1) • 1` fails because its right-hand side is `4` times the true nonzero
derivative. -/
theorem refuted_theorem_6_3 :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let C : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := ![1]
    let D : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := ![(3 : ℂ) • 1]
    let μ : ℂ := 1 / 2
    let x : ℝ := 2
    (D 0).IsPositiveStable ∧
      IsDenomInvertible (shiftParam D 0 (-μ • 1)) ∧
      (∀ k : Fin 1, Commute (D k) (D 0)) ∧
      0 < μ.re ∧
      0 < x ∧
      rlDeriv μ (fun t : ℝ ↦ pRq A B C D (t : ℂ) * Matrix.cpow t (D 0 - 1)) x ≠
        pRq A B C (shiftParam D 0 (-μ • 1)) (x : ℂ) *
          Matrix.cpow x (D 0 - (μ - 1) • 1) *
          (Matrix.gamma (D 0) * Matrix.invGamma (D 0 - μ • 1)) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℂ := 1
  let B : Matrix (Fin 1) (Fin 1) ℂ := 1
  let C : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := ![1]
  let D : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := ![(3 : ℂ) • 1]
  let μ : ℂ := 1 / 2
  let x : ℝ := 2
  have hA : A.IsPositiveStable := by
    change (1 : Matrix (Fin 1) (Fin 1) ℂ).IsPositiveStable
    rw [← one_smul ℂ (1 : Matrix (Fin 1) (Fin 1) ℂ)]; exact isPositiveStable_scalar (by norm_num)
  have hD : ∀ k : Fin 1, (D k).IsPositiveStable := fun k ↦ by
    fin_cases k; exact isPositiveStable_scalar (by norm_num)
  have hDμ : (D 0 - μ • (1 : Matrix (Fin 1) (Fin 1) ℂ)).IsPositiveStable := by
    rw [show D 0 - μ • (1 : Matrix (Fin 1) (Fin 1) ℂ) = (5 / 2 : ℂ) • 1 by
      ext i j; fin_cases i; fin_cases j; simp [D, μ]; norm_num]
    exact isPositiveStable_scalar (by norm_num)
  have hDenom : IsDenomInvertible (shiftParam D 0 (-μ • 1)) :=
    IsDenomInvertible.of_isPositiveStable fun k ↦ by
      fin_cases k; simpa [shiftParam_self, sub_eq_add_neg, neg_smul] using hDμ
  have hcomm : ∀ k : Fin 1, Commute (D k) (D 0) := fun k ↦ by fin_cases k; exact Commute.refl _
  refine ⟨hD 0, hDenom, hcomm, by norm_num, by norm_num, ?_⟩
  rw [theorem_6_3_repaired_of_le (A := A) (B := B) (C := C) (D := D) 0
    (by decide : 1 ≤ 1 + 1) hA hD hDenom hcomm (by norm_num) (by norm_num)]
  have h1 : D 0 - (μ - 1) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = (7 / 2 : ℂ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, μ]; norm_num
  have h2 : D 0 - (μ + 1) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = (3 / 2 : ℂ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, μ]; norm_num
  have hcp_rel : Matrix.cpow x (D 0 - (μ - 1) • 1) =
      (4 : ℂ) • Matrix.cpow x (D 0 - (μ + 1) • 1) := by
    rw [h1, h2, Matrix.cpow_scalar (by norm_num : (0 : ℝ) < x),
      Matrix.cpow_scalar (by norm_num : (0 : ℝ) < x), smul_smul]
    congr 1
    rw [show (7 / 2 : ℂ) = 2 + 3 / 2 by norm_num, Complex.cpow_add _ _ (by norm_num),
      Complex.cpow_two]
    norm_num
  let D' := shiftParam D 0 (-μ • 1)
  have hD'_0 : D' 0 = (5 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [D', D, μ]; norm_num
  let c : ℕ → ℝ := fun n ↦ x ^ n * (Real.Gamma ((n + 1 : ℕ) : ℝ))⁻¹ *
    ((ascPochhammer ℝ n).eval (5 / 2 : ℝ))⁻¹
  have hterm_eq : ∀ n : ℕ,
      pRqTerm A B C D' (x : ℂ) n = ((c n : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun n ↦ by
    rw [pRqTerm_def, pRqCoeff_def, orderedMatProd_one, orderedMatProd_one]
    have hB : n • A + B = ((n + 1 : ℕ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      change n • (1 : Matrix (Fin 1) (Fin 1) ℂ) + 1 = _
      nth_rw 2 [← one_smul ℂ (1 : Matrix (Fin 1) (Fin 1) ℂ)]
      rw [← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]; push_cast; rfl
    have hpoch_C : Matrix.pochhammer (C 0) n = (n.factorial : ℂ) • 1 := by
      change Matrix.pochhammer (1 : Matrix (Fin 1) (Fin 1) ℂ) n = _
      rw [← one_smul ℂ (1 : Matrix (Fin 1) (Fin 1) ℂ), Matrix.pochhammer_scalar]
      simp [ascPochhammer_eval_one]
    have hpos_eval : (0 : ℝ) < (ascPochhammer ℝ n).eval (5 / 2 : ℝ) :=
      ascPochhammer_pos n (5 / 2) (by norm_num)
    have hpoch_D : (Matrix.pochhammer (D' 0) n)⁻¹ =
        ((ascPochhammer ℂ n).eval (5 / 2 : ℂ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hD'_0, Matrix.pochhammer_scalar]
      have hne : (ascPochhammer ℂ n).eval (5 / 2 : ℂ) ≠ 0 := by
        rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num, ascPochhammer_eval_ofReal]
        exact Complex.ofReal_ne_zero.mpr hpos_eval.ne'
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hne,
        one_smul]
    rw [hB, Matrix.invGamma_scalar, hpoch_C, hpoch_D]
    simp only [Matrix.mul_smul, smul_smul, Matrix.mul_one]
    congr 1
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hG_pos : (0 : ℝ) < Real.Gamma ((n + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
    have hGn : Complex.Gamma ((n + 1 : ℕ) : ℂ) = (Real.Gamma ((n + 1 : ℕ) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; norm_cast
    dsimp only [c]
    rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num, ascPochhammer_eval_ofReal, hGn]
    push_cast
    field_simp [hfac_ne, Complex.ofReal_ne_zero.mpr hG_pos.ne',
      Complex.ofReal_ne_zero.mpr hpos_eval.ne']
  have hsum_D' : Summable (pRqTerm A B C D' (x : ℂ)) :=
    (summable_norm_pRqTerm_of_le hA
      (fun k ↦ by fin_cases k; simpa [D', shiftParam_self, sub_eq_add_neg, neg_smul] using hDμ)
      (by decide : 1 ≤ 1 + 1) (x : ℂ)).of_norm
  have hge : 1 ≤ (pRq A B C D' (x : ℂ) 0 0).re := by
    rw [pRq_def]
    let evR : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ :=
      { toFun := fun M ↦ (M 0 0).re, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ by simp,
        cont := Complex.continuous_re.comp (continuous_apply_apply 0 0) }
    change 1 ≤ evR (∑' n, pRqTerm A B C D' (x : ℂ) n)
    rw [evR.map_tsum hsum_D']
    have h0 : evR (pRqTerm A B C D' (x : ℂ) 0) = 1 := by
      change ((pRqTerm A B C D' (x : ℂ) 0) 0 0).re = 1
      simp [pRqTerm_zero, B, Matrix.invGamma_one]
    have hnn : ∀ n : ℕ, 0 ≤ evR (pRqTerm A B C D' (x : ℂ) n) := fun n ↦ by
      have hc : 0 ≤ c n := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) n)
        (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le))
        (inv_nonneg.mpr (ascPochhammer_pos n (5 / 2) (by norm_num)).le)
      change 0 ≤ ((pRqTerm A B C D' (x : ℂ) n) 0 0).re
      rw [hterm_eq n]; simp [hc]
    calc (1 : ℝ) = evR (pRqTerm A B C D' (x : ℂ) 0) := h0.symm
      _ ≤ ∑' n, evR (pRqTerm A B C D' (x : ℂ) n) := (evR.summable hsum_D').le_tsum 0 fun n _ ↦ hnn n
  let K : ℝ := x ^ (3 / 2 : ℝ) * Real.Gamma 3 * (Real.Gamma (5 / 2 : ℝ))⁻¹
  have hK_pos : 0 < K := mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by norm_num))) (inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num)))
  have hK_mat : Matrix.cpow x (D 0 - (μ + 1) • 1) *
      (Matrix.gamma (D 0) * Matrix.invGamma (D 0 - μ • 1)) =
      ((K : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [h2, Matrix.cpow_scalar (by norm_num : (0 : ℝ) < x),
      show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ x),
      show D 0 - μ • (1 : Matrix (Fin 1) (Fin 1) ℂ) = ((5 / 2 : ℝ) : ℂ) • 1 by
        ext i j; fin_cases i; fin_cases j; simp [D, μ]; norm_num,
      show D 0 = ((3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) by
        ext i j; fin_cases i; fin_cases j; simp [D],
      Matrix.gamma_scalar (fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]),
      Matrix.invGamma_scalar, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_inv]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    dsimp only [K]; push_cast; congr 1; ring
  intro heq
  change pRq A B C D' (x : ℂ) * Matrix.cpow x (D 0 - (μ + 1) • 1) *
      (Matrix.gamma (D 0) * Matrix.invGamma (D 0 - μ • 1)) =
    pRq A B C D' (x : ℂ) * Matrix.cpow x (D 0 - (μ - 1) • 1) *
      (Matrix.gamma (D 0) * Matrix.invGamma (D 0 - μ • 1)) at heq
  rw [hcp_rel, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hK_mat, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, show (4 : ℂ) * (K : ℂ) = (((4 * K : ℝ) : ℂ)) by push_cast; rfl]
    at heq
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ (M 0 0).re) heq
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at h00
  nlinarith

end Theorem6_3

end Papers.arxiv_2210_12354
