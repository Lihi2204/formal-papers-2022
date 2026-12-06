module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. B. Drissi, S. Lounis, E. H. Saidi,
   "Higher order topological matter and fractional chiral states", arXiv:2211.02362 (v1),
   https://arxiv.org/abs/2211.02362, DOI: https://doi.org/10.1140/epjp/s13360-022-02975-2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_02362.ChiralAlgebra

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reduced Chiral Hamiltonian, 3D SSH Model, and Discrete Symmetries

Formalizes the 6-parameter reduced chiral Hamiltonian `H_k` (`eq. (31)`), its mass-matrix form
(`eqs. (614)–(620)`), Clifford square and multiplicity-4 energy spectrum `±E_g / 2` (`eq. (ge)`),
fractional chiral symmetries `Cₓ, C_y, C_z` and `2/3` / `1/3` fixed loci (`eqs. (te), (684)–(695)`),
the 3D Su–Schrieffer–Heeger (SSH) lattice Hamiltonian (`sshHam`, `unitSshHam`,
`sshHamWithSpacing`, `eq. (32)`), real-space inverse Fourier transforms for unit and general
lattice constants `a > 0` (`eq. (761)`), Appendix C real-space tight-binding Fourier link
(`eqs. (C.1)–(C.2)`), class-BDI time-reversal, particle-hole, mirror, and inversion symmetries
(`eqs. (3m), (2m)`), and the eight Dirac points separating the topological (`|Δᵢ| < |tᵢ|`) and
trivial (`|tᵢ| < |Δᵢ|`) phases for general lattice constants `a` and hoppings `t`
(`Fig. 1`, `eq. (805)`) from L. B. Drissi, S. Lounis, and E. H. Saidi, *Higher order topological
matter and fractional chiral states* (`arXiv:2211.02362v1`).

## Source correspondence

- `1Manuscript.tex`: Section 3.1 `eq. (31)`, Section 3.2
  `eqs. (608)–(695)`, Section 3.3 `eqs. (32), (761), (3m), (2m), (805)` (`Fig. 1`), and Appendix C
  `eqs. (C.1)–(C.2)`.
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex
open scoped ComplexConjugate Kronecker

section ReducedChiralHamiltonian

/-- Reduced 6-parameter chiral Hamiltonian `H_k = ∑ fᵢ Υᵢ + ∑ gᵢ Λᵢ` (`eq. (31)`). -/
def reducedHam (f g : Fin 3 → ℝ) : Matrix SpinorIdx SpinorIdx ℂ :=
  (∑ i : Fin 3, (f i : ℂ) • upsilon i) + (∑ i : Fin 3, (g i : ℂ) • lambda i)

/-- Definitional unfolding of `reducedHam`. -/
theorem reducedHam_def (f g : Fin 3 → ℝ) :
    reducedHam f g =
      (∑ i : Fin 3, (f i : ℂ) • upsilon i) + (∑ i : Fin 3, (g i : ℂ) • lambda i) := by rfl

/-- Every `reducedHam f g` is Hermitian. -/
theorem isHermitian_reducedHam (f g : Fin 3 → ℝ) : (reducedHam f g).IsHermitian := by
  have h1 : (∑ i : Fin 3, (f i : ℂ) • upsilon i).IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_upsilon]
  have h2 : (∑ i : Fin 3, (g i : ℂ) • lambda i).IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_lambda]
  exact h1.add h2

/-- Every `reducedHam f g` anticommutes with `Γ₇`. -/
theorem gamma7_mul_reducedHam (f g : Fin 3 → ℝ) :
    gamma7 * reducedHam f g = -(reducedHam f g * gamma7) := by
  simp only [reducedHam_def, mul_add, add_mul, neg_add, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib, mul_smul_comm, smul_mul_assoc, gamma7_mul_upsilon,
    gamma7_mul_lambda, smul_neg]

/-- Every `reducedHam f g` is traceless. -/
@[simp]
theorem trace_reducedHam (f g : Fin 3 → ℝ) : (reducedHam f g).trace = 0 :=
  trace_eq_zero_of_gamma7_anticomm (gamma7_mul_reducedHam f g)

/-- Chiral mass-matrix operator `φ_l = g_l C_l` (`eq. (618)`). -/
noncomputable def massTerm (g : Fin 3 → ℝ) (l : Fin 3) : Matrix SpinorIdx SpinorIdx ℂ :=
  (g l : ℂ) • chiralOp l

/-- Definitional unfolding of `massTerm`. -/
theorem massTerm_def (g : Fin 3 → ℝ) (l : Fin 3) :
    massTerm g l = (g l : ℂ) • chiralOp l := by rfl

/-- Mass-matrix factorization `H_k = ∑_l Υ_l (f_l - i φ_l)` (`eq. (614)`). -/
theorem reducedHam_eq_massMatrix (f g : Fin 3 → ℝ) :
    reducedHam f g = ∑ l : Fin 3, upsilon l * ((f l : ℂ) • 1 - I • massTerm g l) := by
  rw [reducedHam_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [massTerm_def, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, mul_smul_comm, smul_smul,
    lambda_eq_neg_I_mul_upsilon_mul_chiralOp, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2; ring

end ReducedChiralHamiltonian

section GapEnergyAndSpectrum

private lemma upsilon_mul_anticomm {i j : Fin 3} (hij : i ≠ j) :
    upsilon i * upsilon j = -(upsilon j * upsilon i) := by
  have h := upsilon_clifford i j; simp only [hij, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma lambda_mul_anticomm {a b : Fin 3} (hab : a ≠ b) :
    lambda a * lambda b = -(lambda b * lambda a) := by
  have h := lambda_clifford a b; simp only [hab, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma sum_clifford_triple_sq (B : Fin 3 → Matrix SpinorIdx SpinorIdx ℂ)
    (hsq : ∀ i, B i * B i = 1) (hanti : ∀ i j, i ≠ j → B i * B j = -(B j * B i))
    (c : Fin 3 → ℝ) :
    (∑ i : Fin 3, (c i : ℂ) • B i) * (∑ j : Fin 3, (c j : ℂ) • B j) =
      ((∑ i : Fin 3, c i ^ 2 : ℝ) : ℂ) • 1 := by
  simp only [Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_pow, add_smul]
  have h01 := hanti 0 1 (by decide)
  have h02 := hanti 0 2 (by decide)
  have h12 := hanti 1 2 (by decide)
  simp only [add_mul, mul_add, smul_mul_smul_comm, hsq, h01, h02, h12, smul_neg, sq,
    mul_comm (c 1 : ℂ) (c 0 : ℂ), mul_comm (c 2 : ℂ) (c 0 : ℂ), mul_comm (c 2 : ℂ) (c 1 : ℂ)]
  abel

/-- Clifford square `H_k² = (∑ (fᵢ² + gᵢ²)) I₈` (`eq. (625)`). -/
theorem reducedHam_mul_self (f g : Fin 3 → ℝ) :
    reducedHam f g * reducedHam f g =
      ((∑ i : Fin 3, (f i ^ 2 + g i ^ 2) : ℝ) : ℂ) • 1 := by
  rw [reducedHam_def]
  set U := ∑ i : Fin 3, (f i : ℂ) • upsilon i
  set L := ∑ i : Fin 3, (g i : ℂ) • lambda i
  have hUL : U * L + L * U = 0 := by
    simp only [U, L, Fin.sum_univ_three, add_mul, mul_add, smul_mul_smul_comm, upsilon_mul_lambda,
      smul_neg, mul_comm (g 0 : ℂ), mul_comm (g 1 : ℂ), mul_comm (g 2 : ℂ)]
    abel
  calc (U + L) * (U + L)
      = U * U + (U * L + L * U) + L * L := by
          rw [add_mul, mul_add, mul_add, ← add_assoc, add_assoc (U * U)]
    _ = U * U + L * L := by rw [hUL, add_zero]
    _ = ((∑ i : Fin 3, (f i ^ 2 + g i ^ 2) : ℝ) : ℂ) • 1 := by
          rw [sum_clifford_triple_sq upsilon upsilon_mul_self (fun _ _ h ↦ upsilon_mul_anticomm h),
            sum_clifford_triple_sq lambda lambda_mul_self (fun _ _ h ↦ lambda_mul_anticomm h),
            ← add_smul, ← Complex.ofReal_add, Finset.sum_add_distrib]

/-- Energy gap `E_g = 2 √(∑ (fᵢ² + gᵢ²))` between the conduction and valence bands (`eq. (ge)`). -/
noncomputable def gapEnergy (f g : Fin 3 → ℝ) : ℝ :=
  2 * Real.sqrt (∑ i : Fin 3, (f i ^ 2 + g i ^ 2))

/-- Definitional unfolding of `gapEnergy`. -/
theorem gapEnergy_def (f g : Fin 3 → ℝ) :
    gapEnergy f g = 2 * Real.sqrt (∑ i : Fin 3, (f i ^ 2 + g i ^ 2)) := by rfl

/-- `gapEnergy f g` is always nonnegative. -/
theorem gapEnergy_nonneg (f g : Fin 3 → ℝ) : 0 ≤ gapEnergy f g := by
  rw [gapEnergy_def]; positivity

private lemma sum_sq_nonneg (f g : Fin 3 → ℝ) : 0 ≤ ∑ i : Fin 3, (f i ^ 2 + g i ^ 2) :=
  Finset.sum_nonneg fun i _ ↦ by positivity

/-- `gapEnergy f g = 0` iff all six parameters `fᵢ, gᵢ` vanish. -/
theorem gapEnergy_eq_zero_iff (f g : Fin 3 → ℝ) :
    gapEnergy f g = 0 ↔ ∀ i : Fin 3, f i = 0 ∧ g i = 0 := by
  rw [gapEnergy_def, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or, Real.sqrt_eq_zero (sum_sq_nonneg f g)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  have hi := h i (Finset.mem_univ i)
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (f i), sq_nonneg (g i)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (f i), sq_nonneg (g i)])⟩

/-- `0 < gapEnergy f g` iff at least one of the six parameters `fᵢ, gᵢ` is nonzero. -/
theorem gapEnergy_pos_iff (f g : Fin 3 → ℝ) :
    0 < gapEnergy f g ↔ ∃ i : Fin 3, f i ≠ 0 ∨ g i ≠ 0 := by
  rw [lt_iff_le_and_ne]
  simp only [gapEnergy_nonneg, true_and, ne_eq, eq_comm (a := (0 : ℝ)), gapEnergy_eq_zero_iff,
    not_forall, not_and_or]

/-- Every eigenvalue of `reducedHam f g` satisfies `λ_k² = (E_g / 2)²`, and when `0 < E_g`,
`+E_g / 2` and `-E_g / 2` each occur with multiplicity `4` (`L583–589`). -/
theorem eigenvalues_reducedHam (f g : Fin 3 → ℝ)
    (hH : (reducedHam f g).IsHermitian := isHermitian_reducedHam f g) :
    (∀ k : SpinorIdx, (hH.eigenvalues k) ^ 2 = (gapEnergy f g / 2) ^ 2) ∧
    (0 < gapEnergy f g →
      (Finset.univ.filter (fun k : SpinorIdx ↦
        hH.eigenvalues k = gapEnergy f g / 2)).card = 4 ∧
      (Finset.univ.filter (fun k : SpinorIdx ↦
        hH.eigenvalues k = -(gapEnergy f g / 2))).card = 4) := by
  set E : ℝ := gapEnergy f g / 2
  have hEsq : E ^ 2 = ∑ i : Fin 3, (f i ^ 2 + g i ^ 2) := by
    have hE : E = Real.sqrt (∑ i : Fin 3, (f i ^ 2 + g i ^ 2)) := by simp [E, gapEnergy_def]
    rw [hE, Real.sq_sqrt (sum_sq_nonneg f g)]
  have hsq : ∀ k : SpinorIdx, (hH.eigenvalues k) ^ 2 = E ^ 2 := by
    intro k
    set v : SpinorVec := ⇑(hH.eigenvectorBasis k)
    obtain ⟨idx, hidx⟩ := Function.ne_iff.mp
      ((WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero k))
    have heig : reducedHam f g *ᵥ v = (hH.eigenvalues k : ℂ) • v := by
      simpa [v, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis k
    have h1 : (reducedHam f g * reducedHam f g) *ᵥ v = ((hH.eigenvalues k : ℂ) ^ 2) • v := by
      rw [← mulVec_mulVec, heig, mulVec_smul, heig, smul_smul, sq]
    have h2 : (reducedHam f g * reducedHam f g) *ᵥ v =
        ((∑ i : Fin 3, (f i ^ 2 + g i ^ 2) : ℝ) : ℂ) • v := by
      rw [reducedHam_mul_self, smul_mulVec, one_mulVec]
    have hc : ((hH.eigenvalues k : ℂ) ^ 2) = ((∑ i : Fin 3, (f i ^ 2 + g i ^ 2) : ℝ) : ℂ) :=
      mul_right_cancel₀ hidx (by simpa using congrFun (h1.symm.trans h2) idx)
    have hr : (hH.eigenvalues k) ^ 2 = ∑ i : Fin 3, (f i ^ 2 + g i ^ 2) :=
      Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_pow] using hc)
    exact hr.trans hEsq.symm
  refine ⟨hsq, fun hpos ↦ ?_⟩
  have hE_pos : 0 < E := half_pos hpos
  have hE_ne : E ≠ 0 := hE_pos.ne'
  have hE_ne_neg : E ≠ -E := by linarith
  set Spos := Finset.univ.filter (fun k : SpinorIdx ↦ hH.eigenvalues k = E)
  set Sneg := Finset.univ.filter (fun k : SpinorIdx ↦ hH.eigenvalues k = -E)
  have hSneg_eq : Sneg = Finset.univ.filter (fun k ↦ ¬ hH.eigenvalues k = E) := by
    ext k; simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq k) with h | h <;>
      simp [h, hE_ne_neg, hE_ne_neg.symm]
  have hcard : Spos.card + Sneg.card = 8 := by
    rw [hSneg_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ, card_spinorIdx]
  have htr0 := hH.trace_eq_sum_eigenvalues; rw [trace_reducedHam] at htr0
  have htr : ∑ k : SpinorIdx, hH.eigenvalues k = 0 :=
    Complex.ofReal_eq_zero.mp (by simpa [Complex.ofReal_sum] using htr0.symm)
  have hsum_split : ∑ k : SpinorIdx, hH.eigenvalues k =
      ((Spos.card : ℝ) - (Sneg.card : ℝ)) * E := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : SpinorIdx ↦ hH.eigenvalues k = E) (fun k ↦ hH.eigenvalues k)).symm
    rw [← hSneg_eq] at h1
    have hs1 : ∑ k ∈ Spos, hH.eigenvalues k = (Spos.card : ℝ) * E := by
      rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2,
        Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ k ∈ Sneg, hH.eigenvalues k = (Sneg.card : ℝ) * (-E) := by
      rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2,
        Finset.sum_const, nsmul_eq_mul]
    rw [h1, hs1, hs2]; ring
  rw [htr] at hsum_split
  have hce : Spos.card = Sneg.card := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hsum_split.symm).resolve_right hE_ne)
  exact ⟨by omega, by omega⟩

end GapEnergyAndSpectrum

section FractionalChiralSymmetries

/-- Fractional chiral symmetry `C_l H[f, g] C_l⁻¹ = H[f[l ↦ -f_l], g[l ↦ -g_l]]` (`eq. (te)`). -/
theorem chiralOp_conj_reducedHam (l : Fin 3) (f g : Fin 3 → ℝ) :
    chiralOp l * reducedHam f g * chiralOp l =
      reducedHam (Function.update f l (-f l)) (Function.update g l (-g l)) := by
  simp only [reducedHam_def, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
    mul_smul_comm, smul_mul_assoc, chiralOp_conj_upsilon, chiralOp_conj_lambda]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · by_cases hlj : l = j
    · subst hlj; simp [smul_neg]
    · simp [hlj, Ne.symm hlj]
  · by_cases hlj : l = j
    · subst hlj; simp [smul_neg]
    · simp [hlj, Ne.symm hlj]

/-- `gapEnergy` is invariant under the fractional chiral sign flip `(f_l, g_l) ↦ (-f_l, -g_l)`. -/
theorem gapEnergy_update_neg (l : Fin 3) (f g : Fin 3 → ℝ) :
    gapEnergy (Function.update f l (-f l)) (Function.update g l (-g l)) = gapEnergy f g := by
  simp only [gapEnergy_def]; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjl : j = l
  · subst hjl; simp
  · simp [hjl]

/-- General `ℤ₂³` fractional chiral conjugation action on `reducedHam f g`:
`(b_i = 1)` flips `(f_i, g_i) ↦ (-f_i, -g_i)` (`eq. (te)` and `Appendix D, eq. (D.1)`). -/
theorem fractionalChiralMat_conj_reducedHam (b : Fin 3 → ZMod 2) (f g : Fin 3 → ℝ) :
    fractionalChiralMat b * reducedHam f g * fractionalChiralMat b =
      reducedHam (fun i ↦ if b i = 1 then -f i else f i)
        (fun i ↦ if b i = 1 then -g i else g i) := by
  let b0 : Fin 3 → ZMod 2 := Pi.single 0 (b 0)
  let b1 : Fin 3 → ZMod 2 := Pi.single 1 (b 1)
  let b2 : Fin 3 → ZMod 2 := Pi.single 2 (b 2)
  have hsplit : b = b0 + b1 + b2 := by
    ext i; fin_cases i <;> simp [b0, b1, b2]
  have hsingle : ∀ (l : Fin 3) (x : ZMod 2) (f' g' : Fin 3 → ℝ),
      fractionalChiralMat (Pi.single l x) * reducedHam f' g' *
          fractionalChiralMat (Pi.single l x) =
        reducedHam (fun i ↦ if i = l ∧ x = 1 then -f' i else f' i)
          (fun i ↦ if i = l ∧ x = 1 then -g' i else g' i) := by
    intro l x f' g'
    have hx : x = 0 ∨ x = 1 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hx with rfl | rfl
    · simp only [Pi.single_zero, fractionalChiralMat_zero, one_mul, mul_one,
        show (0 : ZMod 2) ≠ 1 by decide, and_false, ↓reduceIte]
    · rw [fractionalChiralMat_single_eq_chiralOp l, chiralOp_conj_reducedHam]
      congr 1 <;> ext i <;> by_cases hil : i = l <;> simp [hil]
  have hcomm : ∀ x y : Fin 3 → ZMod 2,
      fractionalChiralMat x * fractionalChiralMat y =
        fractionalChiralMat y * fractionalChiralMat x := by
    intro x y
    rw [← fractionalChiralMat_add, ← fractionalChiralMat_add, add_comm]
  have hreorder :
      fractionalChiralMat (b0 + b1 + b2) * reducedHam f g * fractionalChiralMat (b0 + b1 + b2) =
        fractionalChiralMat b0 * (fractionalChiralMat b1 *
          (fractionalChiralMat b2 * reducedHam f g * fractionalChiralMat b2) *
          fractionalChiralMat b1) * fractionalChiralMat b0 := by
    rw [fractionalChiralMat_add, fractionalChiralMat_add]
    have hR : fractionalChiralMat b0 * fractionalChiralMat b1 * fractionalChiralMat b2 =
        fractionalChiralMat b2 * fractionalChiralMat b1 * fractionalChiralMat b0 := by
      calc fractionalChiralMat b0 * fractionalChiralMat b1 * fractionalChiralMat b2
          = fractionalChiralMat b1 * fractionalChiralMat b0 * fractionalChiralMat b2 := by
              rw [hcomm b0 b1]
        _ = fractionalChiralMat b1 * (fractionalChiralMat b2 * fractionalChiralMat b0) := by
              rw [mul_assoc, hcomm b0 b2]
        _ = (fractionalChiralMat b1 * fractionalChiralMat b2) * fractionalChiralMat b0 := by
              rw [mul_assoc]
        _ = fractionalChiralMat b2 * fractionalChiralMat b1 * fractionalChiralMat b0 := by
              rw [hcomm b1 b2]
    conv_lhs => rhs; rw [hR]
    simp only [mul_assoc]
  rw [hsplit, hreorder, hsingle 2 (b 2), hsingle 1 (b 1), hsingle 0 (b 0)]
  congr 1 <;> ext i <;> fin_cases i <;> simp [b0, b1, b2]

/-- A reduced chiral Hamiltonian `reducedHam f g` is invariant under the fractional chiral
symmetry `C_l` iff `f l = 0 ∧ g l = 0` (`1Manuscript.tex:680-695, 1645-1653`). -/
theorem chiralOp_conj_reducedHam_eq_self_iff (l : Fin 3) (f g : Fin 3 → ℝ) :
    chiralOp l * reducedHam f g * chiralOp l = reducedHam f g ↔ f l = 0 ∧ g l = 0 := by
  rw [chiralOp_conj_reducedHam]
  constructor
  · intro heq
    have hlin : (2 * f l : ℝ) • upsilon l + (2 * g l : ℝ) • lambda l = 0 := by
      have hsub : reducedHam f g -
          reducedHam (Function.update f l (-f l)) (Function.update g l (-g l)) =
          (2 * f l : ℝ) • upsilon l + (2 * g l : ℝ) • lambda l := by
        rw [reducedHam_def, reducedHam_def]
        have h1 : (∑ i : Fin 3, (f i : ℂ) • upsilon i) -
            (∑ i : Fin 3, (Function.update f l (-f l) i : ℂ) • upsilon i) =
            (2 * f l : ℝ) • upsilon l := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l]
          · simp only [Function.update_self, Complex.ofReal_neg, neg_smul, sub_neg_eq_add,
              ← add_smul, ← Complex.coe_smul]
            congr 1; push_cast; ring
          · intro j _ hjl; simp [hjl]
          · intro hl; exact absurd (Finset.mem_univ l) hl
        have h2 : (∑ i : Fin 3, (g i : ℂ) • lambda i) -
            (∑ i : Fin 3, (Function.update g l (-g l) i : ℂ) • lambda i) =
            (2 * g l : ℝ) • lambda l := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l]
          · simp only [Function.update_self, Complex.ofReal_neg, neg_smul, sub_neg_eq_add,
              ← add_smul, ← Complex.coe_smul]
            congr 1; push_cast; ring
          · intro j _ hjl; simp [hjl]
          · intro hl; exact absurd (Finset.mem_univ l) hl
        calc ((∑ i : Fin 3, (f i : ℂ) • upsilon i) +
              (∑ i : Fin 3, (g i : ℂ) • lambda i)) -
              ((∑ i : Fin 3, (Function.update f l (-f l) i : ℂ) • upsilon i) +
              (∑ i : Fin 3, (Function.update g l (-g l) i : ℂ) • lambda i))
            = ((∑ i : Fin 3, (f i : ℂ) • upsilon i) -
                (∑ i : Fin 3, (Function.update f l (-f l) i : ℂ) • upsilon i)) +
              ((∑ i : Fin 3, (g i : ℂ) • lambda i) -
                (∑ i : Fin 3, (Function.update g l (-g l) i : ℂ) • lambda i)) := by abel
          _ = (2 * f l : ℝ) • upsilon l + (2 * g l : ℝ) • lambda l := by rw [h1, h2]
      rw [← hsub, heq, sub_self]
    let Su : Finset (Fin 6) := {⟨2 * l.1, by omega⟩}
    let Sl : Finset (Fin 6) := {⟨2 * l.1 + 1, by omega⟩}
    have hSu_Sl : Su ≠ Sl := by
      intro h
      have hmem : (⟨2 * l.1, by omega⟩ : Fin 6) ∈ Sl := h ▸ Finset.mem_singleton_self _
      rw [Finset.mem_singleton, Fin.ext_iff] at hmem
      dsimp at hmem
      omega
    have hu_gen : upsilon l = genBasisMat Su := by
      rw [genBasisMat_singleton]
      fin_cases l
      · exact upsilon_zero
      · exact upsilon_one
      · exact upsilon_two
    have hl_gen : lambda l = genBasisMat Sl := by
      rw [genBasisMat_singleton]
      fin_cases l
      · exact lambda_zero
      · exact lambda_one
      · exact lambda_two
    rw [hu_gen, hl_gen] at hlin
    have hpair : LinearIndependent ℝ ![genBasisMat Su, genBasisMat Sl] := by
      let idx : Fin 2 → Finset (Fin 6) := ![Su, Sl]
      have hinj : Function.Injective idx := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [idx, hSu_Sl.symm]
      have hcomp := linearIndependent_genBasisMat.comp idx hinj
      convert hcomp using 1
      ext k i j
      fin_cases k <;> rfl
    have hcoeff := hpair.eq_zero_of_pair hlin
    exact ⟨by linarith [hcoeff.1], by linarith [hcoeff.2]⟩
  · rintro ⟨hf, hg⟩
    congr 1 <;> ext i <;> by_cases hil : i = l
    · subst hil; simp [hf]
    · simp [hil]
    · subst hil; simp [hg]
    · simp [hil]

/-- The `2/3` fixed locus `(0, 0; 0, 0; f_z, g_z)` is invariant under `Cₓ` and `C_y`
(`eq. (684)`). -/
theorem chiralOp_fixed_twoThirdsLocus (fz gz : ℝ) :
    chiralOp 0 * reducedHam ![0, 0, fz] ![0, 0, gz] * chiralOp 0 =
      reducedHam ![0, 0, fz] ![0, 0, gz] ∧
    chiralOp 1 * reducedHam ![0, 0, fz] ![0, 0, gz] * chiralOp 1 =
      reducedHam ![0, 0, fz] ![0, 0, gz] := by
  refine ⟨?_, ?_⟩ <;> (rw [chiralOp_conj_reducedHam]; congr 1 <;> ext i <;> fin_cases i <;> simp)

/-- Gap energy on the `2/3` fixed locus `(0, 0; 0, 0; f_z, g_z)`: `E_g^z = 2 √(f_z² + g_z²)`
(`L686`). -/
theorem gapEnergy_twoThirdsLocus (fz gz : ℝ) :
    gapEnergy ![0, 0, fz] ![0, 0, gz] = 2 * Real.sqrt (fz ^ 2 + gz ^ 2) := by
  simp [gapEnergy_def, Fin.sum_univ_three]

/-- The `1/3` fixed locus `(0, 0; f_y, g_y; f_z, g_z)` is invariant under `Cₓ` (`eq. (691)`). -/
theorem chiralOp_fixed_oneThirdLocus (fy gy fz gz : ℝ) :
    chiralOp 0 * reducedHam ![0, fy, fz] ![0, gy, gz] * chiralOp 0 =
      reducedHam ![0, fy, fz] ![0, gy, gz] := by
  rw [chiralOp_conj_reducedHam]; congr 1 <;> ext i <;> fin_cases i <;> simp

/-- Gap energy on the `1/3` fixed locus `(0, 0; f_y, g_y; f_z, g_z)`:
`E_g^{yz} = 2 √(f_y² + g_y² + f_z² + g_z²)` (`L693`). -/
theorem gapEnergy_oneThirdLocus (fy gy fz gz : ℝ) :
    gapEnergy ![0, fy, fz] ![0, gy, gz] = 2 * Real.sqrt (fy ^ 2 + gy ^ 2 + fz ^ 2 + gz ^ 2) := by
  simp only [gapEnergy_def, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring_nf

end FractionalChiralSymmetries

section SSHLatticeHamiltonian

/-- 3D SSH odd-channel coefficient `fᵢ(kᵢ) = tᵢ sin kᵢ` (`eq. (32)`). -/
noncomputable def sshF (t k : Fin 3 → ℝ) (i : Fin 3) : ℝ := t i * Real.sin (k i)

/-- Evaluation of `sshF`. -/
@[simp]
theorem sshF_apply (t k : Fin 3 → ℝ) (i : Fin 3) : sshF t k i = t i * Real.sin (k i) := by rfl

/-- 3D SSH even-channel coefficient `gᵢ(kᵢ) = Δᵢ - tᵢ cos kᵢ` (`eq. (32)`). -/
noncomputable def sshG (t delta k : Fin 3 → ℝ) (i : Fin 3) : ℝ := delta i - t i * Real.cos (k i)

/-- Evaluation of `sshG`. -/
@[simp]
theorem sshG_apply (t delta k : Fin 3 → ℝ) (i : Fin 3) :
    sshG t delta k i = delta i - t i * Real.cos (k i) := by rfl

/-- 3D SSH lattice Bloch Hamiltonian `H(k; t, Δ)` (`eqs. (31)–(32)`). -/
noncomputable def sshHam (t delta k : Fin 3 → ℝ) : Matrix SpinorIdx SpinorIdx ℂ :=
  reducedHam (sshF t k) (sshG t delta k)

/-- Definitional unfolding of `sshHam`. -/
theorem sshHam_def (t delta k : Fin 3 → ℝ) :
    sshHam t delta k = reducedHam (sshF t k) (sshG t delta k) := by rfl

/-- Unit-hopping 3D SSH Hamiltonian `H(k; Δ)` with `t_x = t_y = t_z = 1` (`L731`). -/
noncomputable def unitSshHam (delta k : Fin 3 → ℝ) : Matrix SpinorIdx SpinorIdx ℂ :=
  sshHam (fun _ ↦ 1) delta k

/-- Definitional unfolding of `unitSshHam`. -/
theorem unitSshHam_def (delta k : Fin 3 → ℝ) :
    unitSshHam delta k = sshHam (fun _ ↦ 1) delta k := by rfl

/-- 3D SSH lattice Bloch Hamiltonian `H(k; a, t, Δ)` with lattice constants `a = (aₓ, a_y, a_z)`
and hoppings `t = (tₓ, t_y, t_z)` (`eqs. (31)–(32), (1582)`). -/
noncomputable def sshHamWithSpacing (a t delta k : Fin 3 → ℝ) : Matrix SpinorIdx SpinorIdx ℂ :=
  sshHam t delta (fun i ↦ a i * k i)

/-- Definitional unfolding of `sshHamWithSpacing`. -/
theorem sshHamWithSpacing_def (a t delta k : Fin 3 → ℝ) :
    sshHamWithSpacing a t delta k = sshHam t delta (fun i ↦ a i * k i) := by rfl

/-- At `a = (1, 1, 1)`, `sshHamWithSpacing` reduces to `sshHam`. -/
@[simp]
theorem sshHamWithSpacing_one (t delta k : Fin 3 → ℝ) :
    sshHamWithSpacing (fun _ ↦ 1) t delta k = sshHam t delta k := by
  simp [sshHamWithSpacing_def]

/-- Appendix C real-space nearest-neighbor Bloch hopping matrix (`eqs. (C.1)–(C.2)`). -/
noncomputable def realSpaceBlochCell (t t' delta k : Fin 3 → ℝ) :
    Matrix SpinorIdx SpinorIdx ℂ :=
  (∑ j : Fin 3,
    (-I * (t j : ℂ) * (Complex.exp (I * (k j : ℂ)) - Complex.exp (-I * (k j : ℂ))) / 2) •
      upsilon j) +
  (∑ j : Fin 3,
    ((-(t' j : ℂ)) * (Complex.exp (I * (k j : ℂ)) + Complex.exp (-I * (k j : ℂ))) / 2 +
      (delta j : ℂ)) • lambda j)

/-- Definitional unfolding of `realSpaceBlochCell`. -/
theorem realSpaceBlochCell_def (t t' delta k : Fin 3 → ℝ) :
    realSpaceBlochCell t t' delta k =
      (∑ j : Fin 3,
        (-I * (t j : ℂ) * (Complex.exp (I * (k j : ℂ)) - Complex.exp (-I * (k j : ℂ))) / 2) •
          upsilon j) +
      (∑ j : Fin 3,
        ((-(t' j : ℂ)) * (Complex.exp (I * (k j : ℂ)) + Complex.exp (-I * (k j : ℂ))) / 2 +
          (delta j : ℂ)) • lambda j) := by rfl

private lemma euler_exp_pair (z : ℝ) :
    Complex.exp (I * (z : ℂ)) = Complex.cos z + Complex.sin z * I ∧
    Complex.exp (-I * (z : ℂ)) = Complex.cos z - Complex.sin z * I := by
  refine ⟨by rw [mul_comm, Complex.exp_mul_I], ?_⟩
  rw [show -I * (z : ℂ) = (-z : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
  simp [sub_eq_add_neg]

/-- Fourier equivalence of the Appendix C real-space tight-binding cell with `reducedHam`. -/
theorem realSpaceBlochCell_eq_sshHam (t t' delta k : Fin 3 → ℝ) :
    realSpaceBlochCell t t' delta k = reducedHam (sshF t k) (sshG t' delta k) := by
  rw [realSpaceBlochCell_def, reducedHam_def]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · congr 1
    obtain ⟨h1, h2⟩ := euler_exp_pair (k j)
    rw [h1, h2, sshF_apply, Complex.ofReal_mul, Complex.ofReal_sin]
    calc -I * (t j : ℂ) *
          (Complex.cos ↑(k j) + Complex.sin ↑(k j) * I -
            (Complex.cos ↑(k j) - Complex.sin ↑(k j) * I)) / 2
        = -(I * I) * (t j : ℂ) * Complex.sin ↑(k j) := by ring
      _ = (t j : ℂ) * Complex.sin ↑(k j) := by rw [I_mul_I]; ring
  · congr 1
    obtain ⟨h1, h2⟩ := euler_exp_pair (k j)
    rw [h1, h2, sshG_apply, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_cos]; ring

/-- When `t' = t`, `realSpaceBlochCell` equals the 3D SSH Hamiltonian `sshHam t delta k`. -/
theorem realSpaceBlochCell_eq_sshHam_self (t delta k : Fin 3 → ℝ) :
    realSpaceBlochCell t t delta k = sshHam t delta k :=
  realSpaceBlochCell_eq_sshHam t t delta k

/-- Unit lattice displacement vector `a_j = e_j` (`a ≡ 1`, `L764`, `L1582`). -/
def latticeUnitVec (j : Fin 3) : Fin 3 → ℤ := Pi.single j 1

/-- Coordinate evaluation of `latticeUnitVec`. -/
@[simp]
theorem latticeUnitVec_apply (j i : Fin 3) :
    latticeUnitVec j i = if i = j then 1 else 0 := by
  simp [latticeUnitVec, Pi.single_apply]

/-- Appendix C real-space nearest-neighbor tight-binding operator `h₁ + h₂ + h₃` on the 3D cubic
lattice (`eqs. (C.1)–(C.2)`). -/
noncomputable def latticeTightBindingOp (t t' delta : Fin 3 → ℝ)
    (ψ : (Fin 3 → ℤ) → SpinorVec) (r : Fin 3 → ℤ) : SpinorVec :=
  (∑ j : Fin 3,
    ((-I * (t j : ℂ)) • (upsilon j *ᵥ ψ (r + latticeUnitVec j)) +
      (I * (t j : ℂ)) • (upsilon j *ᵥ ψ (r - latticeUnitVec j)))) +
  (∑ j : Fin 3,
    ((t' j : ℂ) • (lambda j *ᵥ ψ (r + latticeUnitVec j)) +
      (t' j : ℂ) • (lambda j *ᵥ ψ (r - latticeUnitVec j)) +
      (delta j : ℂ) • (lambda j *ᵥ ψ r)))

/-- Definitional unfolding of `latticeTightBindingOp`. -/
theorem latticeTightBindingOp_def (t t' delta : Fin 3 → ℝ)
    (ψ : (Fin 3 → ℤ) → SpinorVec) (r : Fin 3 → ℤ) :
    latticeTightBindingOp t t' delta ψ r =
      (∑ j : Fin 3,
        ((-I * (t j : ℂ)) • (upsilon j *ᵥ ψ (r + latticeUnitVec j)) +
          (I * (t j : ℂ)) • (upsilon j *ᵥ ψ (r - latticeUnitVec j)))) +
      (∑ j : Fin 3,
        ((t' j : ℂ) • (lambda j *ᵥ ψ (r + latticeUnitVec j)) +
          (t' j : ℂ) • (lambda j *ᵥ ψ (r - latticeUnitVec j)) +
          (delta j : ℂ) • (lambda j *ᵥ ψ r))) := by rfl

/-- Bloch plane-wave spinor `exp(i k · r) u` on the 3D cubic lattice. -/
noncomputable def latticePlaneWave (k : Fin 3 → ℝ) (u : SpinorVec) (r : Fin 3 → ℤ) : SpinorVec :=
  Complex.exp (I * ∑ j : Fin 3, (k j : ℂ) * (r j : ℂ)) • u

/-- Definitional unfolding of `latticePlaneWave`. -/
theorem latticePlaneWave_def (k : Fin 3 → ℝ) (u : SpinorVec) (r : Fin 3 → ℤ) :
    latticePlaneWave k u r =
      Complex.exp (I * ∑ j : Fin 3, (k j : ℂ) * (r j : ℂ)) • u := by rfl

private lemma latticePlaneWave_shift (k : Fin 3 → ℝ) (u : SpinorVec) (r : Fin 3 → ℤ)
    (j : Fin 3) (s : ℤ) :
    latticePlaneWave k u (r + s • latticeUnitVec j) =
      Complex.exp (I * ∑ i : Fin 3, (k i : ℂ) * (r i : ℂ)) •
        (Complex.exp ((s : ℂ) * I * (k j : ℂ)) • u) := by
  simp only [latticePlaneWave_def, smul_smul, ← Complex.exp_add]
  congr 2
  have hsum : ∑ i : Fin 3, (k i : ℂ) * (((r + s • latticeUnitVec j) i : ℤ) : ℂ) =
      (∑ i : Fin 3, (k i : ℂ) * (r i : ℂ)) + (s : ℂ) * (k j : ℂ) := by
    have hterm : ∀ i : Fin 3,
        (k i : ℂ) * (((r + s • latticeUnitVec j) i : ℤ) : ℂ) =
          (k i : ℂ) * (r i : ℂ) + if i = j then (s : ℂ) * (k j : ℂ) else 0 := fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, latticeUnitVec_apply]
      split_ifs with hij
      · subst hij; push_cast; ring
      · push_cast; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum]; ring

/-- Real-space tight-binding action on a Bloch plane wave equals multiplication by
`realSpaceBlochCell` (`eqs. (C.1)–(C.2)`). -/
theorem latticeTightBindingOp_planeWave (t t' delta k : Fin 3 → ℝ)
    (u : SpinorVec) (r : Fin 3 → ℤ) :
    latticeTightBindingOp t t' delta (latticePlaneWave k u) r =
      latticePlaneWave k
        (realSpaceBlochCell (fun j ↦ 2 * t j) (fun j ↦ -2 * t' j) delta k *ᵥ u) r := by
  have hp (j : Fin 3) : latticePlaneWave k u (r + latticeUnitVec j) =
      Complex.exp (I * ∑ i : Fin 3, (k i : ℂ) * (r i : ℂ)) •
        (Complex.exp (I * (k j : ℂ)) • u) := by
    simpa using latticePlaneWave_shift k u r j 1
  have hm (j : Fin 3) : latticePlaneWave k u (r - latticeUnitVec j) =
      Complex.exp (I * ∑ i : Fin 3, (k i : ℂ) * (r i : ℂ)) •
        (Complex.exp (-I * (k j : ℂ)) • u) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℤ (latticeUnitVec j)]
    simpa using latticePlaneWave_shift k u r j (-1)
  rw [latticeTightBindingOp_def, realSpaceBlochCell_def, add_mulVec, sum_mulVec, sum_mulVec]
  simp only [hp, hm, latticePlaneWave_def, mulVec_smul, smul_mulVec, smul_smul, smul_add,
    Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [← add_smul]
    congr 1; push_cast; ring
  · rw [← add_smul, ← add_smul]
    congr 1; push_cast; ring

/-- Specialization of `latticeTightBindingOp_planeWave` to the 3D SSH hopping parameters
`t_hop = t / 2`, `t'_hop = -t / 2` (`eq. (32)`). -/
theorem latticeTightBindingOp_planeWave_ssh (t delta k : Fin 3 → ℝ)
    (u : SpinorVec) (r : Fin 3 → ℤ) :
    latticeTightBindingOp (fun j ↦ t j / 2) (fun j ↦ -(t j / 2)) delta
        (latticePlaneWave k u) r =
      latticePlaneWave k (sshHam t delta k *ᵥ u) r := by
  rw [latticeTightBindingOp_planeWave]
  have ht1 : (fun j : Fin 3 ↦ 2 * (t j / 2)) = t := funext fun j ↦ by ring
  have ht2 : (fun j : Fin 3 ↦ -2 * -(t j / 2)) = t := funext fun j ↦ by ring
  rw [ht1, ht2, realSpaceBlochCell_eq_sshHam_self]

/-- Bloch plane-wave spinor `exp(i ∑ a_j k_j r_j) u` on the 3D cubic lattice with lattice
constants `a = (aₓ, a_y, a_z)` (`eq. (1582)`). -/
noncomputable def latticePlaneWaveWithSpacing (a k : Fin 3 → ℝ) (u : SpinorVec)
    (r : Fin 3 → ℤ) : SpinorVec :=
  latticePlaneWave (fun j ↦ a j * k j) u r

/-- Definitional unfolding of `latticePlaneWaveWithSpacing`. -/
theorem latticePlaneWaveWithSpacing_def (a k : Fin 3 → ℝ) (u : SpinorVec) (r : Fin 3 → ℤ) :
    latticePlaneWaveWithSpacing a k u r =
      Complex.exp (I * ∑ j : Fin 3, (a j * k j : ℂ) * (r j : ℂ)) • u := by
  simp [latticePlaneWaveWithSpacing, latticePlaneWave_def]

/-- Real-space tight-binding action on a Bloch plane wave with general lattice spacing `a`
equals multiplication by `sshHamWithSpacing a t delta k` (`eqs. (32), (C.1)–(C.2)`). -/
theorem latticeTightBindingOp_planeWave_sshWithSpacing (a t delta k : Fin 3 → ℝ)
    (u : SpinorVec) (r : Fin 3 → ℤ) :
    latticeTightBindingOp (fun j ↦ t j / 2) (fun j ↦ -(t j / 2)) delta
        (latticePlaneWaveWithSpacing a k u) r =
      latticePlaneWaveWithSpacing a k (sshHamWithSpacing a t delta k *ᵥ u) r :=
  latticeTightBindingOp_planeWave_ssh t delta (fun j ↦ a j * k j) u r

private lemma star_dotProduct_mulVec_of_isHermitian {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x y : n → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : star (A i j) = A j i := by
    simpa [conjTranspose_apply] using congrFun (congrFun hA.eq j) i
  rw [hij]; ring

private lemma sum_shift_dotProduct_eq {A : Matrix SpinorIdx SpinorIdx ℂ} (hA : A.IsHermitian)
    (ψ φ : (Fin 3 → ℤ) → SpinorVec) (S : Finset (Fin 3 → ℤ)) (e : Fin 3 → ℤ)
    (hψe : ∀ r, ψ r ≠ 0 → r + e ∈ S) (hφe : ∀ r, φ r ≠ 0 → r - e ∈ S) :
    ∑ r ∈ S, star (ψ r) ⬝ᵥ (A *ᵥ φ (r + e)) =
      ∑ r ∈ S, star (A *ᵥ ψ (r - e)) ⬝ᵥ φ r := by
  have h1 : ∑ r ∈ S, star (ψ r) ⬝ᵥ (A *ᵥ φ (r + e)) =
      ∑ r ∈ S.filter (fun r ↦ r + e ∈ S), star (ψ r) ⬝ᵥ (A *ᵥ φ (r + e)) := by
    symm; refine Finset.sum_filter_of_ne fun r hr hne ↦ ?_
    by_contra hmem; apply hne
    have h0 : ψ r = 0 := by
      by_contra hψ0
      exact hmem (hψe r hψ0)
    simp [h0]
  have h2 : ∑ r ∈ S, star (A *ᵥ ψ (r - e)) ⬝ᵥ φ r =
      ∑ r ∈ S.filter (fun r ↦ r - e ∈ S), star (A *ᵥ ψ (r - e)) ⬝ᵥ φ r := by
    symm; refine Finset.sum_filter_of_ne fun r hr hne ↦ ?_
    by_contra hmem; apply hne
    have h0 : φ r = 0 := by
      by_contra hφ0
      exact hmem (hφe r hφ0)
    simp [h0]
  rw [h1, h2]
  refine Finset.sum_bij' (fun r _ ↦ r + e) (fun r _ ↦ r - e)
    (fun r hr ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hr).2, by simpa using (Finset.mem_filter.mp hr).1⟩)
    (fun r hr ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hr).2, by simpa using (Finset.mem_filter.mp hr).1⟩)
    (fun r _ ↦ add_sub_cancel_right r e) (fun r _ ↦ sub_add_cancel r e) fun r _ ↦ ?_
  rw [add_sub_cancel_right, star_dotProduct_mulVec_of_isHermitian hA]

private lemma hop_pair_symm {A : Matrix SpinorIdx SpinorIdx ℂ} (hA : A.IsHermitian) (c : ℂ)
    (ψ φ : (Fin 3 → ℤ) → SpinorVec) (S : Finset (Fin 3 → ℤ)) (e : Fin 3 → ℤ)
    (hψe : ∀ r, ψ r ≠ 0 → r + e ∈ S ∧ r - e ∈ S)
    (hφe : ∀ r, φ r ≠ 0 → r + e ∈ S ∧ r - e ∈ S) :
    ∑ r ∈ S, (c * (star (ψ r) ⬝ᵥ (A *ᵥ φ (r + e))) +
        star c * (star (ψ r) ⬝ᵥ (A *ᵥ φ (r - e)))) =
      ∑ r ∈ S, (star c * (star (A *ᵥ ψ (r + e)) ⬝ᵥ φ r) +
        c * (star (A *ᵥ ψ (r - e)) ⬝ᵥ φ r)) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_shift_dotProduct_eq hA ψ φ S e (fun r h ↦ (hψe r h).1) (fun r h ↦ (hφe r h).2)]
  have hneg := sum_shift_dotProduct_eq hA ψ φ S (-e)
    (fun r h ↦ by simpa [sub_eq_add_neg] using (hψe r h).2)
    (fun r h ↦ by simpa [sub_eq_add_neg] using (hφe r h).1)
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at hneg
  rw [hneg]; ring

/-- Inner-product symmetry of `latticeTightBindingOp` on finitely supported spinor fields
over any finite set `S` containing their supports and nearest-neighbor shells
(`eqs. (C.1)–(C.2)`). -/
theorem latticeTightBindingOp_isHermitian_of_support (t t' delta : Fin 3 → ℝ)
    (ψ φ : (Fin 3 → ℤ) → SpinorVec) (S : Finset (Fin 3 → ℤ))
    (hψ : ∀ r, ψ r ≠ 0 →
      r ∈ S ∧ ∀ j : Fin 3, r + latticeUnitVec j ∈ S ∧ r - latticeUnitVec j ∈ S)
    (hφ : ∀ r, φ r ≠ 0 →
      r ∈ S ∧ ∀ j : Fin 3, r + latticeUnitVec j ∈ S ∧ r - latticeUnitVec j ∈ S) :
    ∑ r ∈ S, star (ψ r) ⬝ᵥ latticeTightBindingOp t t' delta φ r =
      ∑ r ∈ S, star (latticeTightBindingOp t t' delta ψ r) ⬝ᵥ φ r := by
  have hL :
      (∑ r ∈ S, star (ψ r) ⬝ᵥ
        (∑ j : Fin 3,
          ((-I * (t j : ℂ)) • (upsilon j *ᵥ φ (r + latticeUnitVec j))))) +
      (∑ r ∈ S, star (ψ r) ⬝ᵥ
        (∑ j : Fin 3,
          ((I * (t j : ℂ)) • (upsilon j *ᵥ φ (r - latticeUnitVec j))))) =
      (∑ r ∈ S, star
        (∑ j : Fin 3,
          ((-I * (t j : ℂ)) • (upsilon j *ᵥ ψ (r + latticeUnitVec j)))) ⬝ᵥ φ r) +
      (∑ r ∈ S, star
        (∑ j : Fin 3,
          ((I * (t j : ℂ)) • (upsilon j *ᵥ ψ (r - latticeUnitVec j)))) ⬝ᵥ φ r) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [← dotProduct_add, ← star_add, ← add_dotProduct, ← Finset.sum_add_distrib]
    simp only [dotProduct_sum, star_sum, sum_dotProduct]
    rw [Finset.sum_comm, Finset.sum_comm (s := S)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dotProduct_add, dotProduct_smul, star_add, star_smul, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    have hc : star (-I * (t j : ℂ)) = I * (t j : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    simpa [hc] using hop_pair_symm (isHermitian_upsilon j) (-I * (t j : ℂ)) ψ φ S
      (latticeUnitVec j) (fun r h ↦ (hψ r h).2 j) (fun r h ↦ (hφ r h).2 j)
  have hR :
      ((∑ r ∈ S, star (ψ r) ⬝ᵥ
        (∑ j : Fin 3, (t' j : ℂ) • (lambda j *ᵥ φ (r + latticeUnitVec j)))) +
      (∑ r ∈ S, star (ψ r) ⬝ᵥ
        (∑ j : Fin 3, (t' j : ℂ) • (lambda j *ᵥ φ (r - latticeUnitVec j)))) +
      (∑ r ∈ S, star (ψ r) ⬝ᵥ
        (∑ j : Fin 3, (delta j : ℂ) • (lambda j *ᵥ φ r)))) =
      ((∑ r ∈ S, star
        (∑ j : Fin 3, (t' j : ℂ) • (lambda j *ᵥ ψ (r + latticeUnitVec j))) ⬝ᵥ φ r) +
      (∑ r ∈ S, star
        (∑ j : Fin 3, (t' j : ℂ) • (lambda j *ᵥ ψ (r - latticeUnitVec j))) ⬝ᵥ φ r) +
      (∑ r ∈ S, star
        (∑ j : Fin 3, (delta j : ℂ) • (lambda j *ᵥ ψ r)) ⬝ᵥ φ r)) := by
    simp only [dotProduct_sum, star_sum, sum_dotProduct, dotProduct_smul, star_smul,
      smul_dotProduct, smul_eq_mul]
    rw [Finset.sum_comm (s := S), Finset.sum_comm (s := S), Finset.sum_comm (s := S),
      Finset.sum_comm (s := S), Finset.sum_comm (s := S), Finset.sum_comm (s := S)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← Finset.mul_sum]
    have hhop := hop_pair_symm (isHermitian_lambda j) (t' j : ℂ) ψ φ S (latticeUnitVec j)
      (fun r h ↦ (hψ r h).2 j) (fun r h ↦ (hφ r h).2 j)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hhop
    have htstar : star (t' j : ℂ) = (t' j : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hdstar : star (delta j : ℂ) = (delta j : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [htstar] at hhop
    have hzero := sum_shift_dotProduct_eq (isHermitian_lambda j) ψ φ S 0
      (fun r h ↦ by simpa using (hψ r h).1) (fun r h ↦ by simpa using (hφ r h).1)
    simp only [add_zero, sub_zero] at hzero
    rw [htstar, hdstar]
    linear_combination hhop + (delta j : ℂ) * hzero
  simp only [latticeTightBindingOp_def, dotProduct_add, star_add, add_dotProduct,
    Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) hL hR

/-- Inner-product symmetry of `latticeTightBindingOp` on single-site lattice basis spinors
(`eqs. (C.1)–(C.2)`). -/
theorem latticeTightBindingOp_isHermitian_singleSite (t t' delta : Fin 3 → ℝ)
    (r₁ r₂ : Fin 3 → ℤ) (u v : SpinorVec) :
    let S : Finset (Fin 3 → ℤ) :=
      {r₁, r₂} ∪ (Finset.univ.image fun j : Fin 3 ↦ r₁ + latticeUnitVec j) ∪
        (Finset.univ.image fun j : Fin 3 ↦ r₁ - latticeUnitVec j) ∪
        (Finset.univ.image fun j : Fin 3 ↦ r₂ + latticeUnitVec j) ∪
        (Finset.univ.image fun j : Fin 3 ↦ r₂ - latticeUnitVec j)
    ∑ r ∈ S, star (if r = r₁ then u else 0) ⬝ᵥ
        latticeTightBindingOp t t' delta (fun r' ↦ if r' = r₂ then v else 0) r =
      ∑ r ∈ S, star (latticeTightBindingOp t t' delta (fun r' ↦ if r' = r₁ then u else 0) r) ⬝ᵥ
        (if r = r₂ then v else 0) := by
  intro S
  refine latticeTightBindingOp_isHermitian_of_support t t' delta
    (fun r' ↦ if r' = r₁ then u else 0) (fun r' ↦ if r' = r₂ then v else 0) S ?_ ?_
  · intro r hr
    have hrr : r = r₁ := by by_contra h; exact hr (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
    rw [hrr]
    refine ⟨?_, fun j ↦ ⟨?_, ?_⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_insert_self r₁ _))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  · intro r hr
    have hrr : r = r₂ := by by_contra h; exact hr (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
    rw [hrr]
    refine ⟨?_, fun j ↦ ⟨?_, ?_⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)))))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

private lemma integral_exp_int_mul_I (m : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (I * (m : ℂ) * (θ : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [two_mul]
  · have hc : I * (m : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hint :
        (∫ θ in (-Real.pi)..Real.pi, Complex.exp (I * (m : ℂ) * (θ : ℂ))) =
          (Complex.exp (I * (m : ℂ) * (Real.pi : ℂ)) -
            Complex.exp (I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ))) / (I * (m : ℂ)) := by
      simpa [mul_assoc] using
        (integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc)
    rw [hint]
    have hpos : Complex.exp (I * (m : ℂ) * (Real.pi : ℂ)) =
        (Real.cos ((m : ℝ) * Real.pi) : ℂ) := by
      rw [show I * (m : ℂ) * (Real.pi : ℂ) = (((m : ℝ) * Real.pi : ℝ) : ℂ) * I by
        push_cast; ring]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.sin_int_mul_pi m, Complex.ofReal_zero, zero_mul, add_zero]
    have hneg : Complex.exp (I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) =
        (Real.cos ((m : ℝ) * Real.pi) : ℂ) := by
      rw [show I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) = ((-((m : ℝ) * Real.pi) : ℝ) : ℂ) * I by
        push_cast; ring]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.sin_int_mul_pi m, neg_zero,
        Complex.ofReal_zero, zero_mul, add_zero]
    rw [hpos, hneg, sub_self, zero_div]

/-- Inverse Fourier transform of `sin k` on `[-π, π]`:
`∫_{-π}^π sin(k) e^{i x k} dk = iπ(δ_{x,1} - δ_{x,-1})`
(`1Manuscript.tex:756–767`, `eq. (761)` with unit lattice constant `a = 1`). -/
theorem integral_sin_mul_exp_I_int (x : ℤ) :
    (∫ k in (-Real.pi)..Real.pi, (Real.sin k : ℂ) * Complex.exp (I * (x : ℂ) * (k : ℂ))) =
      if x = 1 then I * Real.pi else if x = -1 then -I * Real.pi else 0 := by
  have heq : (fun k : ℝ ↦ (Real.sin k : ℂ) * Complex.exp (I * (x : ℂ) * (k : ℂ))) =
      fun k : ℝ ↦ (1 / (2 * I)) *
        (Complex.exp (I * ((x + 1 : ℤ) : ℂ) * (k : ℂ)) -
          Complex.exp (I * ((x - 1 : ℤ) : ℂ) * (k : ℂ))) := by
    ext k
    obtain ⟨h1, h2⟩ := euler_exp_pair k
    have hsin : (Real.sin k : ℂ) =
        (1 / (2 * I)) * (Complex.exp (I * (k : ℂ)) - Complex.exp (-I * (k : ℂ))) := by
      rw [h1, h2, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      field_simp
      ring
    rw [hsin, mul_assoc, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 3 <;> (push_cast; ring)
  have hint_fn : ∀ m : ℤ,
      IntervalIntegrable (fun k : ℝ ↦ Complex.exp (I * (m : ℂ) * (k : ℂ)))
        MeasureTheory.volume (-Real.pi) Real.pi := fun m ↦
    ((continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hint_fn (x + 1)) (hint_fn (x - 1)),
    integral_exp_int_mul_I (x + 1), integral_exp_int_mul_I (x - 1)]
  by_cases hx1 : x = 1
  · subst hx1
    have h2 : (1 + 1 : ℤ) ≠ 0 := by decide
    have h0 : (1 - 1 : ℤ) = 0 := by decide
    simp only [↓reduceIte, h2, h0, zero_sub]
    calc (1 / (2 * I)) * (-(2 * (Real.pi : ℂ)))
        = -((Real.pi : ℂ) / I) := by field_simp
      _ = I * (Real.pi : ℂ) := by rw [Complex.div_I]; ring
  · by_cases hxm1 : x = -1
    · subst hxm1
      have h0 : (-1 + 1 : ℤ) = 0 := by decide
      have hm2 : (-1 - 1 : ℤ) ≠ 0 := by decide
      simp only [h0, ↓reduceIte, hm2, sub_zero, show (-1 : ℤ) ≠ 1 by decide]
      calc (1 / (2 * I)) * (2 * (Real.pi : ℂ))
          = (Real.pi : ℂ) / I := by field_simp
        _ = -I * (Real.pi : ℂ) := by rw [Complex.div_I]; ring
    · have hp : x + 1 ≠ 0 := by omega
      have hm : x - 1 ≠ 0 := by omega
      simp [hx1, hxm1, hp, hm]

/-- Real-space inverse Fourier transform of the unit-hopping 3D SSH odd-channel coefficient
`f_i(k) = sin k_i` (`eq. (761)`, `a = 1`). -/
theorem integral_sshF_unit_mul_exp_I_int (k : Fin 3 → ℝ) (i : Fin 3) (x : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi,
      (sshF (fun _ ↦ 1) (Function.update k i θ) i : ℂ) *
        Complex.exp (I * (x : ℂ) * (θ : ℂ))) =
      if x = 1 then I * Real.pi else if x = -1 then -I * Real.pi else 0 := by
  simpa [sshF_apply] using integral_sin_mul_exp_I_int x

/-- Forward Fourier transform of the unit-hopping 3D SSH odd-channel coefficient
`f_i(k) = sin k_i` with kernel `e^{-i x θ}` (`eq. (761)`). -/
theorem integral_sshF_unit_mul_exp_neg_I_int (k : Fin 3 → ℝ) (i : Fin 3) (x : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi,
      (sshF (fun _ ↦ 1) (Function.update k i θ) i : ℂ) *
        Complex.exp (-I * (x : ℂ) * (θ : ℂ))) =
      if x = 1 then -I * Real.pi else if x = -1 then I * Real.pi else 0 := by
  have heq :
      (fun θ : ℝ ↦ (sshF (fun _ ↦ 1) (Function.update k i θ) i : ℂ) *
        Complex.exp (-I * (x : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ (Real.sin θ : ℂ) * Complex.exp (I * ((-x : ℤ) : ℂ) * (θ : ℂ)) := by
    ext θ
    simp only [sshF_apply, Function.update_self, one_mul, Int.cast_neg]
    ring_nf
  rw [heq, integral_sin_mul_exp_I_int (-x)]
  by_cases hx1 : x = 1
  · subst hx1; simp
  · by_cases hxm1 : x = -1
    · subst hxm1; simp
    · have hnx1 : -x ≠ 1 := by omega
      have hnxm1 : -x ≠ -1 := by omega
      simp [hx1, hxm1, hnx1, hnxm1]

/-- Inverse Fourier transform of `sin (a k)` over `[-π/a, π/a]` for general lattice constant
`a > 0`: `a ∫_{-π/a}^{π/a} sin(a k) e^{i (x a) k} dk = iπ(δ_{x,1} - δ_{x,-1})`
(`1Manuscript.tex:756–767`, `eq. (761)`). -/
theorem integral_sin_mul_exp_I_lattice {a : ℝ} (ha : 0 < a) (x : ℤ) :
    (a : ℂ) * ∫ k in (-Real.pi / a)..(Real.pi / a),
      (Real.sin (a * k) : ℂ) * Complex.exp (I * ((x : ℝ) * a : ℂ) * (k : ℂ)) =
      if x = 1 then I * Real.pi else if x = -1 then -I * Real.pi else 0 := by
  have hfn : (fun k : ℝ ↦
      (Real.sin (a * k) : ℂ) * Complex.exp (I * ((x : ℝ) * a : ℂ) * (k : ℂ))) =
      fun k : ℝ ↦ (Real.sin (a * k) : ℂ) * Complex.exp (I * (x : ℂ) * ((a * k : ℝ) : ℂ)) := by
    ext k
    congr 2
    push_cast
    ring
  rw [hfn]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ (Real.sin u : ℂ) * Complex.exp (I * (x : ℂ) * (u : ℂ))) ha.ne'
    (a := -Real.pi / a) (b := Real.pi / a)
  rw [hcomp, Complex.real_smul, show a * (-Real.pi / a) = -Real.pi by field_simp,
    show a * (Real.pi / a) = Real.pi by field_simp,
    ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
    Complex.ofReal_one, one_mul]
  exact integral_sin_mul_exp_I_int x

/-- Inverse Fourier transform of the general-hopping, general-spacing 3D SSH odd-channel
coefficient `f_i(k) = t_i sin(a_i k_i)` over `[-π/a_i, π/a_i]` (`eq. (761)`). -/
theorem integral_sshF_mul_exp_I_lattice {a t : Fin 3 → ℝ} (ha : ∀ i : Fin 3, 0 < a i)
    (k : Fin 3 → ℝ) (i : Fin 3) (x : ℤ) :
    (a i : ℂ) * ∫ θ in (-Real.pi / a i)..(Real.pi / a i),
      (sshF t (fun j ↦ a j * Function.update k i θ j) i : ℂ) *
        Complex.exp (I * ((x : ℝ) * a i : ℂ) * (θ : ℂ)) =
      (t i : ℂ) * (if x = 1 then I * Real.pi else if x = -1 then -I * Real.pi else 0) := by
  have heq : (fun θ : ℝ ↦ (sshF t (fun j ↦ a j * Function.update k i θ j) i : ℂ) *
      Complex.exp (I * ((x : ℝ) * a i : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ (t i : ℂ) *
        ((Real.sin (a i * θ) : ℂ) * Complex.exp (I * ((x : ℝ) * a i : ℂ) * (θ : ℂ))) := by
    ext θ
    simp only [sshF_apply, Function.update_self, Complex.ofReal_mul]
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    show (a i : ℂ) * ((t i : ℂ) * ∫ θ in (-Real.pi / a i)..(Real.pi / a i),
      (Real.sin (a i * θ) : ℂ) * Complex.exp (I * ((x : ℝ) * a i : ℂ) * (θ : ℂ))) =
      (t i : ℂ) * ((a i : ℂ) * ∫ θ in (-Real.pi / a i)..(Real.pi / a i),
      (Real.sin (a i * θ) : ℂ) * Complex.exp (I * ((x : ℝ) * a i : ℂ) * (θ : ℂ))) by ring,
    integral_sin_mul_exp_I_lattice (ha i) x]

end SSHLatticeHamiltonian

section DiscreteSymmetries

private lemma matConj_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix SpinorIdx SpinorIdx ℂ) :
    matConj (∑ i ∈ s, f i) = ∑ i ∈ s, matConj (f i) := by
  ext a b; simp [matConj_apply, Matrix.sum_apply]

/-- Time-reversal symmetry `T H(k; Δ) T⁻¹ = H(-k; Δ)` with `T = matConj` (`T² = id`, `L708–716`). -/
theorem trs_sshHam (t delta k : Fin 3 → ℝ) :
    matConj (sshHam t delta k) = sshHam t delta (-k) := by
  simp only [sshHam_def, reducedHam_def, matConj_add, matConj_sum, matConj_smul, matConj_upsilon,
    matConj_lambda, RCLike.star_def, Complex.conj_ofReal, smul_neg, sshF_apply, sshG_apply,
    Pi.neg_apply, Real.sin_neg, Real.cos_neg, mul_neg, Complex.ofReal_neg, neg_smul]

/-- Particle-hole symmetry operator `P = Γ₇ K` (`L711–716`). -/
noncomputable def phsOp (M : Matrix SpinorIdx SpinorIdx ℂ) : Matrix SpinorIdx SpinorIdx ℂ :=
  gamma7 * matConj M * gamma7

/-- Definitional unfolding of `phsOp`. -/
theorem phsOp_apply (M : Matrix SpinorIdx SpinorIdx ℂ) :
    phsOp M = gamma7 * matConj M * gamma7 := by rfl

/-- Particle-hole operator squares to the identity: `P² = id` (class BDI). -/
@[simp]
theorem phsOp_phsOp (M : Matrix SpinorIdx SpinorIdx ℂ) : phsOp (phsOp M) = M := by
  simp only [phsOp_apply, matConj_mul, matConj_gamma7, matConj_matConj]
  calc gamma7 * (gamma7 * M * gamma7) * gamma7
      = gamma7 * (gamma7 * (M * (gamma7 * gamma7))) := by simp only [mul_assoc]
    _ = M := by simp only [← mul_assoc, gamma7_mul_self, one_mul, mul_one]

/-- Particle-hole symmetry `P H(k; Δ) P⁻¹ = -H(-k; Δ)` (`L712–713`). -/
theorem phsOp_sshHam (t delta k : Fin 3 → ℝ) :
    phsOp (sshHam t delta k) = -sshHam t delta (-k) := by
  rw [phsOp_apply, trs_sshHam, sshHam_def, gamma7_mul_reducedHam, neg_mul, mul_assoc,
    gamma7_mul_self, mul_one]

/-- Mirror reflection operator `Mᵢ = i Υᵢ Γ₇` (`eq. (2m)`). -/
noncomputable def mirrorOp (i : Fin 3) : Matrix SpinorIdx SpinorIdx ℂ :=
  I • (upsilon i * gamma7)

/-- Definitional unfolding of `mirrorOp`. -/
theorem mirrorOp_def (i : Fin 3) : mirrorOp i = I • (upsilon i * gamma7) := by rfl

private lemma upsilon_gamma7_pair (a b : Fin 3) :
    (upsilon a * gamma7) * (upsilon b * gamma7) = -(upsilon a * upsilon b) := by
  calc (upsilon a * gamma7) * (upsilon b * gamma7)
      = upsilon a * (gamma7 * upsilon b) * gamma7 := by simp [mul_assoc]
    _ = -(upsilon a * upsilon b * (gamma7 * gamma7)) := by
          rw [gamma7_mul_upsilon]; simp [mul_neg, neg_mul, mul_assoc]
    _ = -(upsilon a * upsilon b) := by simp

/-- Every mirror operator `Mᵢ` is Hermitian. -/
theorem isHermitian_mirrorOp (i : Fin 3) : (mirrorOp i).IsHermitian := by
  rw [IsHermitian, mirrorOp_def, conjTranspose_smul, conjTranspose_mul, conjTranspose_gamma7,
    conjTranspose_upsilon, RCLike.star_def, conj_I, gamma7_mul_upsilon, smul_neg, neg_smul, neg_neg]

/-- Every mirror operator `Mᵢ` squares to `1`. -/
@[simp]
theorem mirrorOp_mul_self (i : Fin 3) : mirrorOp i * mirrorOp i = 1 := by
  rw [mirrorOp_def, smul_mul_smul_comm, I_mul_I, upsilon_gamma7_pair, upsilon_mul_self, smul_neg,
    neg_one_smul, neg_neg]

private lemma mirrorOp_conj_upsilon (i j : Fin 3) :
    mirrorOp i * upsilon j * mirrorOp i = if i = j then -upsilon j else upsilon j := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mirrorOp_def, smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I]
    calc (-1 : ℂ) • (upsilon i * gamma7 * upsilon i * (upsilon i * gamma7))
        = (-1 : ℂ) • (upsilon i * gamma7 * (upsilon i * upsilon i) * gamma7) := by
            simp only [mul_assoc]
      _ = (-1 : ℂ) • (upsilon i * (gamma7 * gamma7)) := by simp [mul_assoc]
      _ = -upsilon i := by simp
  · simp only [hij, ↓reduceIte, mirrorOp_def, smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I]
    calc (-1 : ℂ) • (upsilon i * gamma7 * upsilon j * (upsilon i * gamma7))
        = (-1 : ℂ) • (-(upsilon i * upsilon j * gamma7 * upsilon i * gamma7)) := by
            rw [mul_assoc (upsilon i) gamma7 (upsilon j), gamma7_mul_upsilon]
            simp [mul_neg, neg_mul, mul_assoc]
      _ = (-1 : ℂ) • (upsilon j * ((upsilon i * gamma7) * (upsilon i * gamma7))) := by
            rw [upsilon_mul_anticomm hij]; simp [neg_mul, mul_assoc]
      _ = upsilon j := by rw [upsilon_gamma7_pair, upsilon_mul_self]; simp

private lemma mirrorOp_conj_lambda (i a : Fin 3) :
    mirrorOp i * lambda a * mirrorOp i = lambda a := by
  simp only [mirrorOp_def, smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I]
  calc (-1 : ℂ) • (upsilon i * gamma7 * lambda a * (upsilon i * gamma7))
      = (-1 : ℂ) • (-(upsilon i * lambda a * gamma7 * upsilon i * gamma7)) := by
          rw [mul_assoc (upsilon i) gamma7 (lambda a), gamma7_mul_lambda]
          simp [mul_neg, neg_mul, mul_assoc]
    _ = (-1 : ℂ) • (lambda a * ((upsilon i * gamma7) * (upsilon i * gamma7))) := by
          rw [upsilon_mul_lambda]; simp [neg_mul, mul_assoc]
    _ = lambda a := by rw [upsilon_gamma7_pair, upsilon_mul_self]; simp

/-- Reflection symmetry `Mᵢ H(k; Δ) Mᵢ⁻¹ = H(k[i ↦ -kᵢ]; Δ)` (`eq. (3m)`). -/
theorem mirrorOp_conj_sshHam (i : Fin 3) (t delta k : Fin 3 → ℝ) :
    mirrorOp i * sshHam t delta k * mirrorOp i = sshHam t delta (Function.update k i (-k i)) := by
  simp only [sshHam_def, reducedHam_def, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
    mul_smul_comm, smul_mul_assoc, mirrorOp_conj_upsilon, mirrorOp_conj_lambda]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · by_cases hij : i = j
    · subst hij; simp [smul_neg]
    · simp [hij, Ne.symm hij]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [Ne.symm hij]

/-- On the mirror planes `kᵢ = 0` or `kᵢ = π` (`Fig. 1`), `Mᵢ` commutes with `H(k; Δ)`. -/
theorem mirrorOp_comm_sshHam_of_fixed {i : Fin 3} {k : Fin 3 → ℝ}
    (hk : k i = 0 ∨ k i = Real.pi) (t delta : Fin 3 → ℝ) :
    mirrorOp i * sshHam t delta k = sshHam t delta k * mirrorOp i := by
  have hsin : Real.sin (k i) = 0 := by rcases hk with h | h <;> simp [h]
  have hconj : mirrorOp i * sshHam t delta k * mirrorOp i = sshHam t delta k := by
    rw [mirrorOp_conj_sshHam]; simp only [sshHam_def, reducedHam_def]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · by_cases hji : j = i
      · subst hji; simp [hsin]
      · simp [hji]
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
  calc mirrorOp i * sshHam t delta k
      = (mirrorOp i * sshHam t delta k * mirrorOp i) * mirrorOp i := by
          rw [mul_assoc (mirrorOp i * sshHam t delta k), mirrorOp_mul_self, mul_one]
    _ = sshHam t delta k * mirrorOp i := by rw [hconj]

/-- Spatial inversion operator `I = i M_z M_y M_x` (`L798–800`). -/
noncomputable def inversionOp : Matrix SpinorIdx SpinorIdx ℂ :=
  I • (mirrorOp 2 * mirrorOp 1 * mirrorOp 0)

/-- Definitional unfolding of `inversionOp`. -/
theorem inversionOp_def : inversionOp = I • (mirrorOp 2 * mirrorOp 1 * mirrorOp 0) := by rfl

private lemma upsilon_prod_eq_pauli :
    upsilon 0 * upsilon 1 * upsilon 2 = I • (pauliMat 2 ⊗ₖ (pauliMat 3 ⊗ₖ pauliMat 2)) := by
  rw [upsilon_zero, upsilon_one, upsilon_two, gamma_zero, gamma_two, gamma_four,
    smallGamma_zero, smallGamma_two, smallGamma_four]
  have h13 : pauliMat 1 * pauliMat 3 = (-I) • pauliMat 2 := by
    have h := eq_neg_of_add_eq_zero_left
      (pauliMat_anticomm_fin4 (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0)
        (by decide : (1 : Fin 4) ≠ 3))
    rw [h, pauliMat_three_mul_one, neg_smul]
  have hneg : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      A ⊗ₖ (-B) = -(A ⊗ₖ B) := fun A B ↦ by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
  simp only [← mul_kronecker_mul, pauliMat_zero, mul_one, pauliMat_mul_self, h13,
    kronecker_smul, hneg, mul_neg]
  simp only [neg_mul, neg_neg, smul_mul_assoc, ← mul_kronecker_mul, one_mul, mul_one, neg_smul]

private lemma neg_I_mul_lambda_prod_eq_pauli :
    (-I) • (lambda 0 * lambda 1 * lambda 2) = pauliMat 1 ⊗ₖ (pauliMat 0 ⊗ₖ pauliMat 2) := by
  rw [lambda_zero, lambda_one, lambda_two, gamma_one, gamma_three, gamma_five,
    smallGamma_one, smallGamma_three, smallGamma_four]
  have hneg : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      A ⊗ₖ (-B) = -(A ⊗ₖ B) := fun A B ↦ by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
  simp only [← mul_kronecker_mul, pauliMat_zero, mul_one, pauliMat_two_mul_one,
    smul_kronecker, kronecker_smul, hneg, mul_neg, smul_mul_assoc,
    one_mul, pauliMat_mul_self, smul_neg, smul_smul]
  simp [I_mul_I]

/-- Explicit product formula `I = -i Λ₁ Λ₂ Λ₃ = Λ₁₂₃` (`L798–800`). -/
theorem inversionOp_eq_neg_I_mul_lambda :
    inversionOp = (-I) • (lambda 0 * lambda 1 * lambda 2) := by
  have h1 : I • (mirrorOp 2 * mirrorOp 1 * mirrorOp 0) =
      (upsilon 0 * upsilon 1 * upsilon 2) * gamma7 := by
    simp only [mirrorOp_def, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hc : (I : ℂ) * (I * (I * I)) = 1 := by
      calc (I : ℂ) * (I * (I * I)) = (I * I) * (I * I) := by ring
        _ = 1 := by rw [I_mul_I]; ring
    rw [hc, one_smul]
    calc (upsilon 2 * gamma7) * (upsilon 1 * gamma7) * (upsilon 0 * gamma7)
        = -(upsilon 2 * upsilon 1) * (upsilon 0 * gamma7) := by rw [upsilon_gamma7_pair]
      _ = (upsilon 1 * upsilon 2) * upsilon 0 * gamma7 := by
            rw [upsilon_mul_anticomm (by decide : (2 : Fin 3) ≠ 1)]; simp [mul_assoc]
      _ = -(upsilon 1 * upsilon 0 * upsilon 2 * gamma7) := by
            rw [mul_assoc (upsilon 1), upsilon_mul_anticomm (by decide : (2 : Fin 3) ≠ 0)]
            simp [mul_neg, neg_mul, mul_assoc]
      _ = (upsilon 0 * upsilon 1 * upsilon 2) * gamma7 := by
            rw [upsilon_mul_anticomm (by decide : (1 : Fin 3) ≠ 0)]; simp [neg_mul]
  rw [inversionOp_def, h1, upsilon_prod_eq_pauli, gamma7_eq_pauli, neg_I_mul_lambda_prod_eq_pauli]
  simp only [smul_mul_assoc, mul_neg, ← mul_kronecker_mul, pauliMat_two_mul_three,
    pauliMat_mul_self, pauliMat_zero, mul_one, smul_kronecker, smul_smul]
  simp [I_mul_I]

/-- `inversionOp` coincides with the degree-3 pseudo-real block `Λ₁₂₃`. -/
theorem inversionOp_eq_lambda123 : inversionOp = lambda123 :=
  inversionOp_eq_neg_I_mul_lambda.trans
    (neg_I_mul_lambda_prod_eq_pauli.trans lambda123_eq_pauli.symm)

/-- Spatial inversion `I` squares to `1`. -/
@[simp]
theorem inversionOp_mul_self : inversionOp * inversionOp = 1 := by
  rw [inversionOp_eq_lambda123, lambda123_eq_pauli, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp

private lemma mirrorOp_anticomm {i j : Fin 3} (hij : i ≠ j) :
    mirrorOp i * mirrorOp j = -(mirrorOp j * mirrorOp i) := by
  simp only [mirrorOp_def, smul_mul_smul_comm, I_mul_I, upsilon_gamma7_pair]
  rw [upsilon_mul_anticomm hij]; simp [neg_neg, smul_neg]

/-- Spatial inversion symmetry `I H(k; Δ) I⁻¹ = H(-k; Δ)` (`L798–802`). -/
theorem inversionOp_conj_sshHam (t delta k : Fin 3 → ℝ) :
    inversionOp * sshHam t delta k * inversionOp = sshHam t delta (-k) := by
  have hrev : mirrorOp 2 * mirrorOp 1 * mirrorOp 0 = -(mirrorOp 0 * mirrorOp 1 * mirrorOp 2) := by
    calc mirrorOp 2 * mirrorOp 1 * mirrorOp 0
        = -(mirrorOp 1 * (mirrorOp 2 * mirrorOp 0)) := by
            rw [mirrorOp_anticomm (by decide : (2 : Fin 3) ≠ 1)]; simp [neg_mul, mul_assoc]
      _ = -(mirrorOp 0 * mirrorOp 1 * mirrorOp 2) := by
            rw [mirrorOp_anticomm (by decide : (2 : Fin 3) ≠ 0)]
            simp only [mul_neg, ← mul_assoc]
            rw [mirrorOp_anticomm (by decide : (1 : Fin 3) ≠ 0)]
            simp [neg_mul]
  rw [inversionOp_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, I_mul_I]
  conv_lhs => rhs; lhs; lhs; rw [hrev]
  rw [neg_one_smul, neg_mul, neg_mul, neg_neg]
  calc (mirrorOp 0 * mirrorOp 1 * mirrorOp 2) * sshHam t delta k *
        (mirrorOp 2 * mirrorOp 1 * mirrorOp 0)
      = mirrorOp 0 * (mirrorOp 1 * (mirrorOp 2 * sshHam t delta k * mirrorOp 2) * mirrorOp 1) *
          mirrorOp 0 := by simp only [mul_assoc]
    _ = sshHam t delta (Function.update
          (Function.update (Function.update k 2 (-k 2)) 1 (-(Function.update k 2 (-k 2) 1)))
          0 (-(Function.update (Function.update k 2 (-k 2)) 1
            (-(Function.update k 2 (-k 2) 1)) 0))) := by
          rw [mirrorOp_conj_sshHam 2, mirrorOp_conj_sshHam 1, mirrorOp_conj_sshHam 0]
    _ = sshHam t delta (-k) := by congr 1; ext i; fin_cases i <;> simp

end DiscreteSymmetries

section DiracPointsAndPhaseDiagram

/-- The eight time-reversal-invariant Dirac momenta `k_* = (n_x π, n_y π, n_z π)` at the
corners of the cube `[0, π]³` (`Fig. 1`, `L742–744`). -/
noncomputable def diracPoint (n : Fin 3 → Fin 2) : Fin 3 → ℝ :=
  fun i ↦ (n i : ℝ) * Real.pi

/-- Coordinate evaluation of `diracPoint`. -/
@[simp]
theorem diracPoint_apply (n : Fin 3 → Fin 2) (i : Fin 3) :
    diracPoint n i = (n i : ℝ) * Real.pi := by rfl

/-- Gap energy at the eight Dirac points `k_* = (n_x π, n_y π, n_z π)`:
`E_g = 2 √(∑ (Δᵢ - (-1)^{nᵢ})²)` (`eq. (805)`). -/
theorem gapEnergy_unitSshHam_diracPoint (delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) :
    gapEnergy (sshF (fun _ ↦ 1) (diracPoint n)) (sshG (fun _ ↦ 1) delta (diracPoint n)) =
      2 * Real.sqrt (∑ i : Fin 3, (delta i - (-1 : ℝ) ^ (n i).1) ^ 2) := by
  simp only [gapEnergy_def, sshF_apply, sshG_apply, diracPoint_apply, one_mul,
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]

/-- The bulk gap at `diracPoint n` closes iff `Δᵢ = (-1)^{nᵢ}` for all `i` (`L809`). -/
theorem gapEnergy_unitSshHam_diracPoint_eq_zero_iff (delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) :
    gapEnergy (sshF (fun _ ↦ 1) (diracPoint n)) (sshG (fun _ ↦ 1) delta (diracPoint n)) = 0 ↔
      ∀ i : Fin 3, delta i = (-1 : ℝ) ^ (n i).1 := by
  rw [gapEnergy_unitSshHam_diracPoint, mul_eq_zero]
  have hnonneg : 0 ≤ ∑ i : Fin 3, (delta i - (-1 : ℝ) ^ (n i).1) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  simp only [OfNat.ofNat_ne_zero, false_or, Real.sqrt_eq_zero hnonneg]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

private lemma gapEnergy_unitSshHam_pos_of_abs_ne_one {delta k : Fin 3 → ℝ} {i : Fin 3}
    (hi : |delta i| ≠ 1) :
    0 < gapEnergy (sshF (fun _ ↦ 1) k) (sshG (fun _ ↦ 1) delta k) := by
  rw [gapEnergy_pos_iff]
  refine ⟨i, ?_⟩
  by_contra h
  push Not at h
  simp only [sshF_apply, sshG_apply, one_mul, sub_eq_zero] at h
  have htrig := Real.sin_sq_add_cos_sq (k i)
  rw [h.1, ← h.2] at htrig
  have hsq : delta i ^ 2 = 1 := by linarith
  have habs : |delta i| = 1 := by
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (delta i)]
  exact hi habs

/-- Non-trivial topological phase (`|Δᵢ| < 1` for all `i`): the bulk energy gap is strictly
positive across the entire Brillouin zone (`L812`). -/
theorem gapEnergy_unitSshHam_pos_of_abs_lt_one {delta : Fin 3 → ℝ}
    (hdelta : ∀ i : Fin 3, |delta i| < 1) (k : Fin 3 → ℝ) :
    0 < gapEnergy (sshF (fun _ ↦ 1) k) (sshG (fun _ ↦ 1) delta k) :=
  gapEnergy_unitSshHam_pos_of_abs_ne_one (hdelta 0).ne

/-- Trivial phase (`1 < |Δᵢ|` for all `i`): the bulk energy gap is strictly positive across the
entire Brillouin zone (`L813–814`). -/
theorem gapEnergy_unitSshHam_pos_of_one_lt_abs {delta : Fin 3 → ℝ}
    (hdelta : ∀ i : Fin 3, 1 < |delta i|) (k : Fin 3 → ℝ) :
    0 < gapEnergy (sshF (fun _ ↦ 1) k) (sshG (fun _ ↦ 1) delta k) :=
  gapEnergy_unitSshHam_pos_of_abs_ne_one (hdelta 0).ne'

/-- The unit-hopping 3D SSH bulk gap closes at some momentum `k ∈ ℝ³` iff `|Δᵢ| = 1` for every
axis `i : Fin 3` (`1Manuscript.tex:809-814`). -/
theorem exists_k_gapEnergy_unitSshHam_eq_zero_iff (delta : Fin 3 → ℝ) :
    (∃ k : Fin 3 → ℝ, gapEnergy (sshF (fun _ ↦ 1) k) (sshG (fun _ ↦ 1) delta k) = 0) ↔
      ∀ i : Fin 3, |delta i| = 1 := by
  constructor
  · rintro ⟨k, hk⟩ i
    by_contra hi
    exact (gapEnergy_unitSshHam_pos_of_abs_ne_one (k := k) hi).ne' hk
  · intro hdelta
    let n : Fin 3 → Fin 2 := fun i ↦ if delta i = 1 then 0 else 1
    refine ⟨diracPoint n, (gapEnergy_unitSshHam_diracPoint_eq_zero_iff delta n).mpr fun i ↦ ?_⟩
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hdelta i) with hi | hi
    · simp [n, hi]
    · have hne : delta i ≠ 1 := by linarith
      simp [n, hi]
      norm_num [hne]

/-- The eight time-reversal-invariant Dirac momenta `k_* = (n_x π / a_x, n_y π / a_y, n_z π / a_z)`
for arbitrary nonzero lattice constants `a = (a_x, a_y, a_z)` (`Fig. 1`, `L742–744`). -/
noncomputable def diracPointWithSpacing (a : Fin 3 → ℝ) (n : Fin 3 → Fin 2) : Fin 3 → ℝ :=
  fun i ↦ (n i : ℝ) * Real.pi / a i

/-- Coordinate evaluation of `diracPointWithSpacing`. -/
@[simp]
theorem diracPointWithSpacing_apply (a : Fin 3 → ℝ) (n : Fin 3 → Fin 2) (i : Fin 3) :
    diracPointWithSpacing a n i = (n i : ℝ) * Real.pi / a i := by rfl

/-- At `a = (1, 1, 1)`, `diracPointWithSpacing` reduces to `diracPoint`. -/
@[simp]
theorem diracPointWithSpacing_one (n : Fin 3 → Fin 2) :
    diracPointWithSpacing (fun _ ↦ 1) n = diracPoint n := by
  ext i; simp [diracPointWithSpacing, diracPoint]

/-- Gap energy at `diracPointWithSpacing a n` for general lattice constants `a` (`a_i ≠ 0`) and
general hoppings `t` (`eq. (805)`). -/
theorem gapEnergy_sshHamWithSpacing_diracPoint {a : Fin 3 → ℝ} (ha : ∀ i : Fin 3, a i ≠ 0)
    (t delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) :
    gapEnergy (sshF t (fun i ↦ a i * diracPointWithSpacing a n i))
        (sshG t delta (fun i ↦ a i * diracPointWithSpacing a n i)) =
      2 * Real.sqrt (∑ i : Fin 3, (delta i - (-1 : ℝ) ^ (n i).1 * t i) ^ 2) := by
  have hmul : (fun i : Fin 3 ↦ a i * diracPointWithSpacing a n i) = diracPoint n :=
    funext fun i ↦ by
      simp [diracPointWithSpacing_apply, diracPoint_apply, mul_div_cancel₀ _ (ha i)]
  rw [hmul]
  simp only [gapEnergy_def, sshF_apply, sshG_apply, diracPoint_apply,
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The bulk gap at `diracPointWithSpacing a n` closes iff `Δᵢ = (-1)^{nᵢ} tᵢ` for all `i`
(`L809`). -/
theorem gapEnergy_sshHamWithSpacing_diracPoint_eq_zero_iff {a : Fin 3 → ℝ}
    (ha : ∀ i : Fin 3, a i ≠ 0) (t delta : Fin 3 → ℝ) (n : Fin 3 → Fin 2) :
    gapEnergy (sshF t (fun i ↦ a i * diracPointWithSpacing a n i))
        (sshG t delta (fun i ↦ a i * diracPointWithSpacing a n i)) = 0 ↔
      ∀ i : Fin 3, delta i = (-1 : ℝ) ^ (n i).1 * t i := by
  rw [gapEnergy_sshHamWithSpacing_diracPoint ha, mul_eq_zero]
  have hnonneg : 0 ≤ ∑ i : Fin 3, (delta i - (-1 : ℝ) ^ (n i).1 * t i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  simp only [OfNat.ofNat_ne_zero, false_or, Real.sqrt_eq_zero hnonneg]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

private lemma gapEnergy_sshHamWithSpacing_pos_of_abs_ne {a t delta k : Fin 3 → ℝ} {i : Fin 3}
    (hi : |delta i| ≠ |t i|) :
    0 < gapEnergy (sshF t (fun j ↦ a j * k j)) (sshG t delta (fun j ↦ a j * k j)) := by
  rw [gapEnergy_pos_iff]
  refine ⟨i, ?_⟩
  by_contra h
  push Not at h
  simp only [sshF_apply, sshG_apply, sub_eq_zero] at h
  have htrig := Real.sin_sq_add_cos_sq (a i * k i)
  have hsq : delta i ^ 2 = t i ^ 2 := by
    calc delta i ^ 2 = (t i * Real.cos (a i * k i)) ^ 2 := by rw [h.2]
      _ = (t i * Real.sin (a i * k i)) ^ 2 + (t i * Real.cos (a i * k i)) ^ 2 := by
          rw [h.1]; ring
      _ = t i ^ 2 * (Real.sin (a i * k i) ^ 2 + Real.cos (a i * k i) ^ 2) := by ring
      _ = t i ^ 2 := by rw [htrig, mul_one]
  rw [← sq_abs (delta i), ← sq_abs (t i)] at hsq
  have habs : |delta i| = |t i| := by nlinarith [abs_nonneg (delta i), abs_nonneg (t i)]
  exact hi habs

/-- Topological gapped phase (`|Δᵢ| < |tᵢ|` for all `i`): the bulk energy gap of
`sshHamWithSpacing` is strictly positive across the entire Brillouin zone (`L812`). -/
theorem gapEnergy_sshHamWithSpacing_pos_of_abs_lt (a : Fin 3 → ℝ) {t delta : Fin 3 → ℝ}
    (hdelta : ∀ i : Fin 3, |delta i| < |t i|) (k : Fin 3 → ℝ) :
    0 < gapEnergy (sshF t (fun j ↦ a j * k j)) (sshG t delta (fun j ↦ a j * k j)) :=
  gapEnergy_sshHamWithSpacing_pos_of_abs_ne (hdelta 0).ne

/-- Trivial gapped phase (`|tᵢ| < |Δᵢ|` for all `i`): the bulk energy gap of
`sshHamWithSpacing` is strictly positive across the entire Brillouin zone (`L813–814`). -/
theorem gapEnergy_sshHamWithSpacing_pos_of_lt_abs (a : Fin 3 → ℝ) {t delta : Fin 3 → ℝ}
    (hdelta : ∀ i : Fin 3, |t i| < |delta i|) (k : Fin 3 → ℝ) :
    0 < gapEnergy (sshF t (fun j ↦ a j * k j)) (sshG t delta (fun j ↦ a j * k j)) :=
  gapEnergy_sshHamWithSpacing_pos_of_abs_ne (hdelta 0).ne'

/-- The general 3D SSH bulk gap (with nonzero lattice constants `a` and arbitrary hoppings `t`)
closes at some momentum `k ∈ ℝ³` iff `|Δᵢ| = |tᵢ|` for every axis `i : Fin 3`
(`1Manuscript.tex:809-814`). -/
theorem exists_k_gapEnergy_sshHamWithSpacing_eq_zero_iff {a : Fin 3 → ℝ}
    (ha : ∀ i : Fin 3, a i ≠ 0) (t delta : Fin 3 → ℝ) :
    (∃ k : Fin 3 → ℝ,
      gapEnergy (sshF t (fun i ↦ a i * k i)) (sshG t delta (fun i ↦ a i * k i)) = 0) ↔
      ∀ i : Fin 3, |delta i| = |t i| := by
  constructor
  · rintro ⟨k, hk⟩ i
    by_contra hi
    exact (gapEnergy_sshHamWithSpacing_pos_of_abs_ne (a := a) (k := k) hi).ne' hk
  · intro hdelta
    let n : Fin 3 → Fin 2 := fun i ↦ if delta i = t i then 0 else 1
    refine ⟨diracPointWithSpacing a n,
      (gapEnergy_sshHamWithSpacing_diracPoint_eq_zero_iff ha t delta n).mpr fun i ↦ ?_⟩
    rcases abs_eq_abs.mp (hdelta i) with hi | hi
    · simp [n, hi]
    · by_cases hdt : delta i = t i
      · simp [n, hdt]
      · have hdt' : ¬ (-t i = t i) := by rwa [← hi]
        simp [n, hi, hdt']

end DiracPointsAndPhaseDiagram

end Papers.arxiv_2211_02362
