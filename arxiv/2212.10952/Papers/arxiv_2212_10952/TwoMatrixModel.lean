module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v1),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.AiryFourier
public import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral
public import Papers.arxiv_2212_10952.GaussianMatrixModel

import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Two-Matrix Model, Superintegrability, $n = 2$ Gaussian & $n = 3$ Airy Reductions (Eqs. (11)–(17))

Formalizes the two-matrix model results of Section 3 of `arXiv:2212.10952v1` (`MM.tex`), Eqs.
(11)–(17), together with the $n = 3$ higher-Airy reduction and the Erratum 1 disproofs:

1. **Contour-regularized two-matrix model on $\mathcal{H}_N \times i\mathcal{H}_N$**: via the
   anti-Hermitian contour change $\Phi_2 = i \Psi$ and complex Ginibre factorization
   $Z = (\Phi_1 + i\Psi)/\sqrt{2}$, $Z^{\mathsf{H}} = (\Phi_1 - i\Psi)/\sqrt{2}$ (under the
   exact `exp(-Tr(Z Zᴴ)) = exp(-(Tr(Φ₁²) + Tr(Ψ²))/2)` Gaussian weight), establishes the exact
   Ginibre cycle-trace and Schur-orthogonality expectation
   $\langle s_\lambda(Z) s_\mu(Z^{\mathsf{H}}) \rangle = \delta_{\lambda\mu} [N]^\lambda$,
   derives the two-matrix expectation $\langle s_\lambda \rangle_{\bf s}$ (Eq. (14)) and its
   Cauchy generating-series match with `zTwoComponent ℂ N` (Eqs. (11), (13)), and proves the
   $s_k = \delta_{k,n}/n$ specializations $\langle s_\lambda \rangle_n$ matching `zPartFun ℂ N n`
   (Eqs. (12), (15), (16)).
2. **$n = 2$ Gaussian reduction (Eq. (17))**: integrates out the anti-Hermitian matrix
   $\Phi_2 = i\Psi$ explicitly via Gaussian Fourier transform
   (`GaussianFourier.integral_cexp_neg_mul_sum_add`), recovering the 1-matrix GUE Hermitian model
   `integral_schurPoly_exp_neg_half_trace_sq` for $Z_{-2}({\bf t})$.
3. **$n = 3$ Airy reduction**: formalizes the cubic improper Fourier integral convergence to
   $2\pi\,\mathrm{Ai}(x)$ (`Real.tendsto_symm_intervalIntegral_exp_I_airyPhase`,
   `ProbabilityTheory.airyContour_ofReal_eq_airyAi`) and diagonal $N \times N$ Airy factor
   product, together with `not_integrable_twoMatrix_n_three_one`
   (from `Real.not_integrable_exp_I_airyPhase`).
4. **Erratum 1 counterexamples (`arXiv:2212.10952v1`)**:
   - Unregularized divergence of `∫_{(x,y)} exp(x * y)` on the naive real Hermitian contour
     $\mathcal{H}_N \times \mathcal{H}_N$ ($N = 1$), and divergence of the naive $n = 2$ real
     integral `exp(x * y + y^2 / 2)`;
   - Opposite sign `-Tr(Φ₁ Φ₂)` vs `+Tr(Φ₁ Φ₂)` producing a $(-1)^{|\lambda|}$ sign factor at
     `N = 1`, `λ = (1)` (`-1 ≠ +1`).

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 3: Eqs. (11)–(17) and the
$n > 2$ higher-Airy remark.

## Formalization Notes

See `README.md#formalization-notes`, Erratum 1:
1. Eq. (11) writes `+Tr(Φ₁ Φ₂)` over $\mathcal{H}_N \times \mathcal{H}_N$ (which diverges), and
   Eqs. (12)–(16) inherit `+Tr(Φ₁ Φ₂)` with `+Φ₂^n/n` (which for `n = 2` diverges like
   `exp(+y^2/2)` and on $\mathcal{H}_N \times i\mathcal{H}_N$ requires `-Tr(Φ₁ Φ₂)` to avoid
   `(-1)^{|λ|}` sign discrepancies).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Complex Finset MeasureTheory Matrix ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix Real

/-! ### 1. Complex Ginibre Schur orthogonality and cycle-trace contractions -/

section ComplexGinibreSuperintegrability

private lemma cycleTrace_conj_inv_apply {d N : ℕ} (σ : Equiv.Perm (Fin d))
    (A : Matrix (Fin N) (Fin N) ℂ) :
    cycleTrace σ Aᴴ = ∑ j : Fin d → Fin N, ∏ r : Fin d, star (A (j (σ r)) (j r)) := by
  rw [cycleTrace_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
  rfl

/-- Integrability of `cycleTrace ρ Z * cycleTrace τ Zᴴ` under `stdComplexGaussianMatrix N N`. -/
theorem integrable_cycleTrace_mul_conjTranspose_stdComplexGaussianMatrix {d₁ d₂ N : ℕ}
    (ρ : Equiv.Perm (Fin d₁)) (τ : Equiv.Perm (Fin d₂)) :
    Integrable
      (fun Z : Matrix (Fin N) (Fin N) ℂ ↦ cycleTrace ρ Z * cycleTrace τ Zᴴ)
      (stdComplexGaussianMatrix N N) := by
  have heq : (fun Z : Matrix (Fin N) (Fin N) ℂ ↦ cycleTrace ρ Z * cycleTrace τ Zᴴ) =
      fun Z ↦ ∑ i : Fin d₁ → Fin N, ∑ j : Fin d₂ → Fin N,
        (∏ r : Fin d₁, Z (i r) (i (ρ r))) * (∏ s : Fin d₂, star (Z (j (τ s)) (j s))) := by
    ext Z
    rw [cycleTrace_def, cycleTrace_conj_inv_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_prod_mul_prod_star_stdComplexGaussianMatrix i (fun r ↦ i (ρ r))
        (fun s ↦ j (τ s)) j

/-- Vanishing of Ginibre cycle-trace pairings across distinct degrees `d₁ ≠ d₂`. -/
theorem integral_cycleTrace_mul_conjTranspose_stdComplexGaussianMatrix_of_ne {d₁ d₂ N : ℕ}
    (hne : d₁ ≠ d₂) (ρ : Equiv.Perm (Fin d₁)) (τ : Equiv.Perm (Fin d₂)) :
    ∫ Z : Matrix (Fin N) (Fin N) ℂ, cycleTrace ρ Z * cycleTrace τ Zᴴ
        ∂(stdComplexGaussianMatrix N N) = 0 := by
  have heq : (fun Z : Matrix (Fin N) (Fin N) ℂ ↦ cycleTrace ρ Z * cycleTrace τ Zᴴ) =
      fun Z ↦ ∑ i : Fin d₁ → Fin N, ∑ j : Fin d₂ → Fin N,
        (∏ r : Fin d₁, Z (i r) (i (ρ r))) * (∏ s : Fin d₂, star (Z (j (τ s)) (j s))) := by
    ext Z
    rw [cycleTrace_def, cycleTrace_conj_inv_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_prod_mul_prod_star_stdComplexGaussianMatrix i (fun r ↦ i (ρ r))
        (fun s ↦ j (τ s)) j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_prod_mul_prod_star_stdComplexGaussianMatrix i (fun r ↦ i (ρ r))
      (fun s ↦ j (τ s)) j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact integral_prod_mul_prod_star_stdComplexGaussianMatrix_of_ne hne
    i (fun r ↦ i (ρ r)) (fun s ↦ j (τ s)) j

private lemma ginibre_cycle_match_iff {d N : ℕ} (ρ τ σ : Equiv.Perm (Fin d))
    (i j : Fin d → Fin N) :
    (∀ r : Fin d, i r = j (τ (σ r)) ∧ i (ρ r) = j (σ r)) ↔
      (j = fun s ↦ i (ρ (σ⁻¹ s))) ∧ (∀ r : Fin d, i ((σ⁻¹ * τ⁻¹ * σ * ρ⁻¹) r) = i r) := by
  constructor
  · intro h
    have hj : j = fun s ↦ i (ρ (σ⁻¹ s)) := funext fun s ↦ by
      simpa using (h (σ⁻¹ s)).2.symm
    refine ⟨hj, fun r ↦ ?_⟩
    have hr := (h ((σ⁻¹ * τ⁻¹ * σ * ρ⁻¹) r)).1
    rw [hj] at hr
    simpa [Equiv.Perm.mul_apply] using hr
  · rintro ⟨rfl, hfix⟩ r
    refine ⟨?_, by simp⟩
    have heq : (σ⁻¹ * τ⁻¹ * σ * ρ⁻¹) (ρ (σ⁻¹ (τ (σ r)))) = r := by
      simp
    have hr := hfix (ρ (σ⁻¹ (τ (σ r))))
    rw [heq] at hr
    exact hr

private lemma card_invariant_colourings_eq {d N : ℕ} (p : Equiv.Perm (Fin d)) :
    (Finset.univ.filter fun i : Fin d → Fin N ↦ ∀ r : Fin d, i (p r) = i r).card =
      N ^ TauCeti.orbitCount p := by
  classical
  have hpow : ∀ (k : ℤ) (i : Fin d → Fin N),
      (∀ r : Fin d, i (p r) = i r) → ∀ a : Fin d, i ((p ^ k) a) = i a := by
    intro k i hi
    induction k using Int.induction_on with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [_root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply]
      exact (ih (p a)).trans (hi a)
    | pred k ih =>
      intro a
      have hinv : ∀ x : Fin d, i (p⁻¹ x) = i x := fun x ↦ by
        have := hi (p⁻¹ x)
        simpa using this.symm
      rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
      exact (ih (p⁻¹ a)).trans (hinv a)
  let e : {i : Fin d → Fin N // ∀ r : Fin d, i (p r) = i r} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid p) → Fin N) :=
    { toFun := fun ⟨i, hi⟩ ↦ Quotient.lift i fun a b hab ↦ by
        obtain ⟨k, rfl⟩ := hab
        exact (hpow k i hi a).symm
      invFun := fun f ↦ ⟨fun r ↦ f ⟦r⟧, fun r ↦ by
        refine congrArg f (Quotient.sound ?_)
        exact ⟨-1, by simp⟩⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (funext fun r ↦ rfl)
      right_inv := fun f ↦ funext fun q ↦ by
        induction q using Quotient.ind with
        | _ r => rfl }
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid p)) := Fintype.ofFinite _
  have hcard := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at hcard
  rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  exact hcard

/-- **Complex Ginibre cycle-trace Wick formula**:
`𝔼[cycleTrace ρ Z * cycleTrace τ Zᴴ] = ∑ σ : Perm (Fin d), N ^ orbitCount (τ * σ * ρ * σ⁻¹)`. -/
theorem integral_cycleTrace_mul_conjTranspose_stdComplexGaussianMatrix {d N : ℕ}
    (ρ τ : Equiv.Perm (Fin d)) :
    ∫ Z : Matrix (Fin N) (Fin N) ℂ, cycleTrace ρ Z * cycleTrace τ Zᴴ
        ∂(stdComplexGaussianMatrix N N) =
      ∑ σ : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount (τ * σ * ρ * σ⁻¹) := by
  have heq : (fun Z : Matrix (Fin N) (Fin N) ℂ ↦ cycleTrace ρ Z * cycleTrace τ Zᴴ) =
      fun Z ↦ ∑ i : Fin d → Fin N, ∑ j : Fin d → Fin N,
        (∏ r : Fin d, Z (i r) (i (ρ r))) * (∏ s : Fin d, star (Z (j (τ s)) (j s))) := by
    ext Z
    rw [cycleTrace_def, cycleTrace_conj_inv_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_prod_mul_prod_star_stdComplexGaussianMatrix i (fun r ↦ i (ρ r))
        (fun s ↦ j (τ s)) j]
  have hinner_int : ∀ i : Fin d → Fin N,
      (∫ Z : Matrix (Fin N) (Fin N) ℂ,
          ∑ j : Fin d → Fin N,
            (∏ r : Fin d, Z (i r) (i (ρ r))) * (∏ s : Fin d, star (Z (j (τ s)) (j s)))
          ∂(stdComplexGaussianMatrix N N)) =
        ∑ j : Fin d → Fin N,
          ∑ σ : Equiv.Perm (Fin d),
            ∏ r : Fin d,
              if i r = j (τ (σ r)) ∧ i (ρ r) = j (σ r) then (1 : ℂ) else 0 := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_prod_mul_prod_star_stdComplexGaussianMatrix i (fun r ↦ i (ρ r))
        (fun s ↦ j (τ s)) j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_prod_mul_prod_star_stdComplexGaussianMatrix i (fun s ↦ j (τ s))
      (fun r ↦ i (ρ r)) j
  simp_rw [hinner_int]
  rw [Finset.sum_comm]
  have hswap : (∑ j : Fin d → Fin N, ∑ i : Fin d → Fin N, ∑ σ : Equiv.Perm (Fin d),
        ∏ r : Fin d,
          if i r = j (τ (σ r)) ∧ i (ρ r) = j (σ r) then (1 : ℂ) else 0) =
      ∑ σ : Equiv.Perm (Fin d), ∑ i : Fin d → Fin N, ∑ j : Fin d → Fin N,
        ∏ r : Fin d,
          if i r = j (τ (σ r)) ∧ i (ρ r) = j (σ r) then (1 : ℂ) else 0 := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  have hinv_sum :
      (∑ σ : Equiv.Perm (Fin d), ∑ i : Fin d → Fin N, ∑ j : Fin d → Fin N,
        ∏ r : Fin d, if i r = j (τ (σ r)) ∧ i (ρ r) = j (σ r) then (1 : ℂ) else 0) =
      ∑ σ : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount (σ⁻¹ * τ⁻¹ * σ * ρ⁻¹) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hinner : ∀ (i j : Fin d → Fin N),
        (∏ r : Fin d, if i r = j (τ (σ r)) ∧ i (ρ r) = j (σ r) then (1 : ℂ) else 0) =
          if j = (fun s ↦ i (ρ (σ⁻¹ s))) ∧ (∀ r : Fin d, i ((σ⁻¹ * τ⁻¹ * σ * ρ⁻¹) r) = i r) then
            1
          else 0 := fun i j ↦ by
      by_cases hcond : ∀ r : Fin d, i r = j (τ (σ r)) ∧ i (ρ r) = j (σ r)
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ((ginibre_cycle_match_iff ρ τ σ i j).mp hcond) hc]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hcond r) hc]
      · rw [ite_eq_right_iff.mpr fun hc ↦
          absurd ((ginibre_cycle_match_iff ρ τ σ i j).mpr hc) hcond]
        push Not at hcond
        obtain ⟨r, hr⟩ := hcond
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        have hnot : ¬ (i r = j (τ (σ r)) ∧ i (ρ r) = j (σ r)) := fun h ↦ hr h.1 h.2
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]
    simp_rw [hinner]
    have hsumj : ∀ i : Fin d → Fin N,
        (∑ j : Fin d → Fin N,
          if j = (fun s ↦ i (ρ (σ⁻¹ s))) ∧ (∀ r : Fin d, i ((σ⁻¹ * τ⁻¹ * σ * ρ⁻¹) r) = i r) then
            (1 : ℂ)
          else 0) =
          if ∀ r : Fin d, i ((σ⁻¹ * τ⁻¹ * σ * ρ⁻¹) r) = i r then 1 else 0 := fun i ↦ by
      by_cases hi : ∀ r : Fin d, i ((σ⁻¹ * τ⁻¹ * σ * ρ⁻¹) r) = i r
      · simp only [hi]; simp
      · simp only [hi, and_false, ↓reduceIte]; simp
    simp_rw [hsumj, Finset.sum_boole, card_invariant_colourings_eq, Nat.cast_pow]
  rw [hinv_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have horb : TauCeti.orbitCount (σ⁻¹ * τ⁻¹ * σ * ρ⁻¹) = TauCeti.orbitCount (τ * σ * ρ * σ⁻¹) := by
    calc TauCeti.orbitCount (σ⁻¹ * τ⁻¹ * σ * ρ⁻¹)
        = TauCeti.orbitCount (σ * (σ⁻¹ * τ⁻¹ * σ * ρ⁻¹) * σ⁻¹) :=
          (TauCeti.orbitCount_conj σ _).symm
      _ = TauCeti.orbitCount (τ⁻¹ * (σ * ρ⁻¹ * σ⁻¹)) := by group
      _ = TauCeti.orbitCount ((τ⁻¹ * (σ * ρ⁻¹ * σ⁻¹))⁻¹) := (Equiv.Perm.orbitCount_inv _).symm
      _ = TauCeti.orbitCount ((σ * ρ * σ⁻¹) * τ) := by
          simp [_root_.mul_inv_rev, mul_assoc]
      _ = TauCeti.orbitCount (τ * ((σ * ρ * σ⁻¹) * τ) * τ⁻¹) :=
          (TauCeti.orbitCount_conj τ _).symm
      _ = TauCeti.orbitCount (τ * σ * ρ * σ⁻¹) := by group
  rw [horb]

private lemma sum_spechtChar_mul_spechtChar_conj {d : ℕ} (lam mu : d.Partition)
    (u : Equiv.Perm (Fin d)) :
    ∑ w : Equiv.Perm (Fin d),
        (TauCeti.spechtChar lam w : ℂ) * (TauCeti.spechtChar mu (u * w⁻¹) : ℂ) =
      if lam = mu then
        ((d.factorial : ℂ) / (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ)) *
          (TauCeti.spechtChar lam u : ℂ)
      else 0 := by
  classical
  let z1 := TauCeti.spechtCentralIdempotent ℂ lam
  let z2 := TauCeti.spechtCentralIdempotent ℂ mu
  let c1 : ℂ := algebraMap ℚ ℂ
    ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) / (d.factorial : ℚ))
  let c2 : ℂ := algebraMap ℚ ℂ
    ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) mu) : ℚ) / (d.factorial : ℚ))
  have hz1 : ∀ g, z1.coeff g = c1 * (TauCeti.spechtChar lam g : ℂ) :=
    fun g ↦ TauCeti.spechtCentralIdempotent_coeff ℂ lam g
  have hz2 : ∀ g, z2.coeff g = c2 * (TauCeti.spechtChar mu g : ℂ) :=
    fun g ↦ TauCeti.spechtCentralIdempotent_coeff ℂ mu g
  have hmul : (z1 * z2).coeff u =
      ∑ w : Equiv.Perm (Fin d), z1.coeff w * z2.coeff (w⁻¹ * u) := by
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
    · exact fun w ↦ zero_mul _
  have hcomm : ∀ w : Equiv.Perm (Fin d), TauCeti.spechtChar mu (w⁻¹ * u) =
      TauCeti.spechtChar mu (u * w⁻¹) := fun w ↦ by
    simpa [mul_assoc] using (TauCeti.spechtChar_conj mu (w⁻¹ * u) w).symm
  have hprod : (z1 * z2).coeff u =
      c1 * c2 * ∑ w : Equiv.Perm (Fin d),
        (TauCeti.spechtChar lam w : ℂ) * (TauCeti.spechtChar mu (u * w⁻¹) : ℂ) := by
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hz1, hz2, hcomm]; ring
  have hmul_eq : z1 * z2 = if lam = mu then z1 else 0 :=
    TauCeti.spechtCentralIdempotent_mul_spechtCentralIdempotent ℂ lam mu
  have hc1_ne : c1 ≠ 0 := by
    have h1 : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) lam).ne'
    have h2 : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
    simpa [c1] using div_ne_zero h1 h2
  have hc2_ne : c2 ≠ 0 := by
    have h1 : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) mu) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) mu).ne'
    have h2 : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
    simpa [c2] using div_ne_zero h1 h2
  have hcoeff := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin d)) ↦ x.coeff u) hmul_eq
  rw [hprod] at hcoeff
  by_cases hlm : lam = mu
  · subst hlm
    simp only [↓reduceIte, hz1] at hcoeff
    have hcancel : c1 * ∑ w : Equiv.Perm (Fin d),
        (TauCeti.spechtChar lam w : ℂ) * (TauCeti.spechtChar lam (u * w⁻¹) : ℂ) =
        (TauCeti.spechtChar lam u : ℂ) := by
      apply mul_left_cancel₀ hc1_ne
      simpa [mul_assoc] using hcoeff
    have hc1_val : c1 = (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) /
        (d.factorial : ℂ) := by simp [c1]
    rw [hc1_val] at hcancel
    have hdim_ne : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) lam).ne'
    have hfac_ne : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
    rw [← hcancel]
    simp only [↓reduceIte]
    field_simp [hdim_ne, hfac_ne]
  · simp only [hlm, ↓reduceIte] at hcoeff
    change c1 * c2 * ∑ w : Equiv.Perm (Fin d),
        (TauCeti.spechtChar lam w : ℂ) * (TauCeti.spechtChar mu (u * w⁻¹) : ℂ) = 0 at hcoeff
    rw [mul_eq_zero] at hcoeff
    simp only [hlm, ↓reduceIte]
    exact hcoeff.resolve_left (mul_ne_zero hc1_ne hc2_ne)

/-- Integrability of `Matrix.schurPoly N (ofPartition lam) Z *`
`Matrix.schurPoly N (ofPartition mu) Zᴴ` under `stdComplexGaussianMatrix N N`. -/
theorem integrable_schurPoly_mul_conjTranspose_stdComplexGaussianMatrix {N d₁ d₂ : ℕ}
    (lam : d₁.Partition) (mu : d₂.Partition) :
    Integrable
      (fun Z : Matrix (Fin N) (Fin N) ℂ ↦
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ)
      (stdComplexGaussianMatrix N N) := by
  have h1 : ((d₁.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d₁).ne'
  have h2 : ((d₂.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d₂).ne'
  have heq : (fun Z : Matrix (Fin N) (Fin N) ℂ ↦
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ) =
      fun Z ↦ (((d₁.factorial : ℕ) : ℂ)⁻¹ * ((d₂.factorial : ℕ) : ℂ)⁻¹) *
        ∑ ρ : Equiv.Perm (Fin d₁), ∑ τ : Equiv.Perm (Fin d₂),
          ((TauCeti.spechtChar lam ρ : ℂ) * (TauCeti.spechtChar mu τ : ℂ)) *
            (cycleTrace ρ Z * cycleTrace τ Zᴴ) := by
    ext Z
    have hL := factorial_mul_schurPoly_eq_sum_cycleTrace (N := N) lam Z
    have hR := factorial_mul_schurPoly_eq_sum_cycleTrace (N := N) mu Zᴴ
    calc Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ
        = (((d₁.factorial : ℕ) : ℂ)⁻¹ *
            ∑ ρ : Equiv.Perm (Fin d₁), (TauCeti.spechtChar lam ρ : ℂ) * cycleTrace ρ Z) *
          (((d₂.factorial : ℕ) : ℂ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin d₂), (TauCeti.spechtChar mu τ : ℂ) * cycleTrace τ Zᴴ) := by
          rw [← hL, ← hR, inv_mul_cancel_left₀ h1, inv_mul_cancel_left₀ h2]
      _ = (((d₁.factorial : ℕ) : ℂ)⁻¹ * ((d₂.factorial : ℕ) : ℂ)⁻¹) *
            ((∑ ρ : Equiv.Perm (Fin d₁), (TauCeti.spechtChar lam ρ : ℂ) * cycleTrace ρ Z) *
              (∑ τ : Equiv.Perm (Fin d₂),
                (TauCeti.spechtChar mu τ : ℂ) * cycleTrace τ Zᴴ)) := by ring
      _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun ρ _ ↦
    integrable_finsetSum Finset.univ fun τ _ ↦
      (integrable_cycleTrace_mul_conjTranspose_stdComplexGaussianMatrix ρ τ).const_mul
        _).const_mul _

/-- Vanishing of Ginibre Schur pairings across distinct partition sizes `d₁ ≠ d₂`. -/
theorem integral_schurPoly_mul_conjTranspose_stdComplexGaussianMatrix_of_ne {N d₁ d₂ : ℕ}
    (hne : d₁ ≠ d₂) (lam : d₁.Partition) (mu : d₂.Partition) :
    ∫ Z : Matrix (Fin N) (Fin N) ℂ,
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ
        ∂(stdComplexGaussianMatrix N N) = 0 := by
  have h1 : ((d₁.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d₁).ne'
  have h2 : ((d₂.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d₂).ne'
  refine mul_left_cancel₀ (mul_ne_zero h1 h2) ?_
  rw [mul_zero, ← integral_const_mul]
  have heq : (fun Z : Matrix (Fin N) (Fin N) ℂ ↦
        (((d₁.factorial : ℕ) : ℂ) * ((d₂.factorial : ℕ) : ℂ)) *
          (Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
            Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ)) =
      fun Z ↦ ∑ ρ : Equiv.Perm (Fin d₁), ∑ τ : Equiv.Perm (Fin d₂),
        ((TauCeti.spechtChar lam ρ : ℂ) * (TauCeti.spechtChar mu τ : ℂ)) *
          (cycleTrace ρ Z * cycleTrace τ Zᴴ) := by
    ext Z
    have hL := factorial_mul_schurPoly_eq_sum_cycleTrace (N := N) lam Z
    have hR := factorial_mul_schurPoly_eq_sum_cycleTrace (N := N) mu Zᴴ
    calc (((d₁.factorial : ℕ) : ℂ) * ((d₂.factorial : ℕ) : ℂ)) *
          (Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
            Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ)
        = (((d₁.factorial : ℕ) : ℂ) * Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z) *
          (((d₂.factorial : ℕ) : ℂ) *
            Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ) := by ring
      _ = (∑ ρ : Equiv.Perm (Fin d₁), (TauCeti.spechtChar lam ρ : ℂ) * cycleTrace ρ Z) *
          (∑ τ : Equiv.Perm (Fin d₂), (TauCeti.spechtChar mu τ : ℂ) * cycleTrace τ Zᴴ) := by
          rw [hL, hR]
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [integral_congr_ae (ae_of_all _ (congrFun heq)),
    integral_finsetSum Finset.univ fun ρ _ ↦
      integrable_finsetSum Finset.univ fun τ _ ↦
        (integrable_cycleTrace_mul_conjTranspose_stdComplexGaussianMatrix ρ τ).const_mul _]
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun τ _ ↦
    (integrable_cycleTrace_mul_conjTranspose_stdComplexGaussianMatrix ρ τ).const_mul _]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  rw [integral_const_mul,
    integral_cycleTrace_mul_conjTranspose_stdComplexGaussianMatrix_of_ne hne ρ τ, mul_zero]

/-- **Complex Ginibre Schur orthogonality & superintegrability**:
`𝔼[s_λ(Z) * s_μ(Zᴴ)] = δ_{λ,μ} · [N]^λ` under `stdComplexGaussianMatrix N N`. -/
theorem integral_schurPoly_mul_conjTranspose_stdComplexGaussianMatrix {N d : ℕ}
    (lam mu : d.Partition) :
    ∫ Z : Matrix (Fin N) (Fin N) ℂ,
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ
        ∂(stdComplexGaussianMatrix N N) =
      if lam = mu then YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam)
      else 0 := by
  have hfac : ((d.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  have hdim_ne : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) lam).ne'
  refine mul_left_cancel₀ (mul_ne_zero hfac hfac) ?_
  rw [← integral_const_mul]
  have heq : (fun Z : Matrix (Fin N) (Fin N) ℂ ↦
        (((d.factorial : ℕ) : ℂ) * ((d.factorial : ℕ) : ℂ)) *
          (Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
            Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ)) =
      fun Z ↦ ∑ ρ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
        ((TauCeti.spechtChar lam ρ : ℂ) * (TauCeti.spechtChar mu τ : ℂ)) *
          (cycleTrace ρ Z * cycleTrace τ Zᴴ) := by
    ext Z
    have hL := factorial_mul_schurPoly_eq_sum_cycleTrace (N := N) lam Z
    have hR := factorial_mul_schurPoly_eq_sum_cycleTrace (N := N) mu Zᴴ
    calc (((d.factorial : ℕ) : ℂ) * ((d.factorial : ℕ) : ℂ)) *
          (Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
            Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ)
        = (((d.factorial : ℕ) : ℂ) * Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z) *
          (((d.factorial : ℕ) : ℂ) * Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ) := by ring
      _ = (∑ ρ : Equiv.Perm (Fin d), (TauCeti.spechtChar lam ρ : ℂ) * cycleTrace ρ Z) *
          (∑ τ : Equiv.Perm (Fin d), (TauCeti.spechtChar mu τ : ℂ) * cycleTrace τ Zᴴ) := by
          rw [hL, hR]
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [integral_congr_ae (ae_of_all _ (congrFun heq)),
    integral_finsetSum Finset.univ fun ρ _ ↦
      integrable_finsetSum Finset.univ fun τ _ ↦
        (integrable_cycleTrace_mul_conjTranspose_stdComplexGaussianMatrix ρ τ).const_mul _]
  have hinner_rho : ∀ ρ : Equiv.Perm (Fin d),
      (∫ Z : Matrix (Fin N) (Fin N) ℂ,
          ∑ τ : Equiv.Perm (Fin d),
            ((TauCeti.spechtChar lam ρ : ℂ) * (TauCeti.spechtChar mu τ : ℂ)) *
              (cycleTrace ρ Z * cycleTrace τ Zᴴ)
          ∂(stdComplexGaussianMatrix N N)) =
        ∑ τ : Equiv.Perm (Fin d),
          ((TauCeti.spechtChar lam ρ : ℂ) * (TauCeti.spechtChar mu τ : ℂ)) *
            ∑ σ : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount (τ * σ * ρ * σ⁻¹) := by
    intro ρ
    rw [integral_finsetSum Finset.univ fun τ _ ↦
      (integrable_cycleTrace_mul_conjTranspose_stdComplexGaussianMatrix ρ τ).const_mul _]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [integral_const_mul, integral_cycleTrace_mul_conjTranspose_stdComplexGaussianMatrix]
  simp_rw [hinner_rho]
  have hreord :
      (∑ ρ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
        ((TauCeti.spechtChar lam ρ : ℂ) * (TauCeti.spechtChar mu τ : ℂ)) *
          ∑ σ : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount (τ * σ * ρ * σ⁻¹)) =
      ∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d), ∑ ρ : Equiv.Perm (Fin d),
        ((TauCeti.spechtChar lam ρ : ℂ) * (TauCeti.spechtChar mu τ : ℂ)) *
          (N : ℂ) ^ TauCeti.orbitCount (τ * σ * ρ * σ⁻¹) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext τ; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hreord]
  have hinner_s : ∀ σ : Equiv.Perm (Fin d),
      (∑ τ : Equiv.Perm (Fin d), ∑ ρ : Equiv.Perm (Fin d),
        ((TauCeti.spechtChar lam ρ : ℂ) * (TauCeti.spechtChar mu τ : ℂ)) *
          (N : ℂ) ^ TauCeti.orbitCount (τ * σ * ρ * σ⁻¹)) =
      if lam = mu then
        ((d.factorial : ℕ) : ℂ) *
          YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam)
      else 0 := fun σ ↦ by
    have hshift :
        (∑ τ : Equiv.Perm (Fin d), ∑ ρ : Equiv.Perm (Fin d),
          ((TauCeti.spechtChar lam ρ : ℂ) * (TauCeti.spechtChar mu τ : ℂ)) *
            (N : ℂ) ^ TauCeti.orbitCount (τ * σ * ρ * σ⁻¹)) =
        ∑ u : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount u *
          ∑ w : Equiv.Perm (Fin d),
            (TauCeti.spechtChar lam w : ℂ) * (TauCeti.spechtChar mu (u * w⁻¹) : ℂ) := by
      have h1 :
          (∑ τ : Equiv.Perm (Fin d), ∑ ρ : Equiv.Perm (Fin d),
            ((TauCeti.spechtChar lam ρ : ℂ) * (TauCeti.spechtChar mu τ : ℂ)) *
              (N : ℂ) ^ TauCeti.orbitCount (τ * σ * ρ * σ⁻¹)) =
          ∑ ρ : Equiv.Perm (Fin d), ∑ u : Equiv.Perm (Fin d),
            ((TauCeti.spechtChar lam ρ : ℂ) *
              (TauCeti.spechtChar mu (u * (σ * ρ * σ⁻¹)⁻¹) : ℂ)) *
              (N : ℂ) ^ TauCeti.orbitCount u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.mulRight (σ * ρ * σ⁻¹)) _ _ fun τ ↦ ?_
        dsimp only [Equiv.coe_mulRight]
        rw [mul_inv_cancel_right]
        simp only [mul_assoc]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (MulAut.conj σ).toEquiv _ _ fun ρ ↦ ?_
      have hconj : (MulAut.conj σ).toEquiv ρ = σ * ρ * σ⁻¹ := rfl
      rw [hconj, TauCeti.spechtChar_conj lam ρ σ]
      ring
    rw [hshift]
    simp_rw [sum_spechtChar_mul_spechtChar_conj]
    by_cases hlm : lam = mu
    · subst hlm
      simp only [↓reduceIte]
      have hpull : (∑ u : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount u *
            (((d.factorial : ℂ) /
              (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ)) *
              (TauCeti.spechtChar lam u : ℂ))) =
          ((d.factorial : ℂ) / (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℂ)) *
            ∑ u : Equiv.Perm (Fin d),
              (N : ℂ) ^ TauCeti.orbitCount u * (TauCeti.spechtChar lam u : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hpull, sum_orbitCount_mul_spechtChar N d lam]
      field_simp [hdim_ne]
    · simp [hlm]
  rw [Finset.sum_congr rfl fun σ _ ↦ hinner_s σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  by_cases hlm : lam = mu
  · subst hlm; simp; ring
  · simp [hlm]

/-- Ratio form of complex Ginibre Schur orthogonality:
`𝔼[s_λ(Z) * s_μ(Zᴴ)] = δ_{λ,μ} · s_λ(1) / s_λ(δ_{k,1})`. -/
theorem integral_schurPoly_mul_conjTranspose_stdComplexGaussianMatrix_eq_evalOnes_div {N d : ℕ}
    (lam mu : d.Partition) :
    ∫ Z : Matrix (Fin N) (Fin N) ℂ,
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ
        ∂(stdComplexGaussianMatrix N N) =
      if lam = mu then
        evalOnes ℂ (N : ℂ) (timeSchur ℂ lam) / evalDelta ℂ 1 (timeSchur ℂ lam)
      else 0 := by
  rw [integral_schurPoly_mul_conjTranspose_stdComplexGaussianMatrix, evalOnes_div_evalDelta_one]

end ComplexGinibreSuperintegrability

/-! ### 2. Contour-regularized two-matrix model (Eqs. (11)–(16)) -/

section ContourTwoMatrixModel

/-- Contour-coupled complex Ginibre matrix map `Φ₁, Ψ ↦ (gueMat Φ₁ + I • gueMat Ψ) / √2` from
`GUE(N) × GUE(N)` onto the standard complex Ginibre law `stdComplexGaussianMatrix N N`. -/
@[expose] def ginibreFromHermitianPair (N : ℕ)
    (p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (gueMat p.1 + Complex.I • gueMat p.2)

theorem ginibreFromHermitianPair_def (N : ℕ)
    (p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) :
    ginibreFromHermitianPair N p =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (gueMat p.1 + Complex.I • gueMat p.2) := rfl

/-- Adjoint matrix `(gueMat Φ₁ - I • gueMat Ψ) / √2` under the contour substitution `Φ₂ = i Ψ`. -/
theorem conjTranspose_ginibreFromHermitianPair (N : ℕ)
    (p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) :
    (ginibreFromHermitianPair N p)ᴴ =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (gueMat p.1 - Complex.I • gueMat p.2) := by
  rw [ginibreFromHermitianPair_def, Matrix.conjTranspose_smul, Complex.star_def]
  simp only [map_inv₀, Complex.conj_ofReal]
  rw [Matrix.conjTranspose_add, (isHermitian_gueMat p.1).eq,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, (isHermitian_gueMat p.2).eq,
    neg_smul, sub_eq_add_neg]

private lemma trace_ginibreFromHermitianPair_mul_conjTranspose (N : ℕ)
    (p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) :
    (ginibreFromHermitianPair N p * (ginibreFromHermitianPair N p)ᴴ).trace.re =
      (1 / 2 : ℝ) * ((gueMat p.1 ^ 2).trace.re + (gueMat p.2 ^ 2).trace.re) := by
  have hmul : ginibreFromHermitianPair N p * (ginibreFromHermitianPair N p)ᴴ =
      ((1 / 2 : ℝ) : ℂ) •
        (gueMat p.1 ^ 2 + gueMat p.2 ^ 2 +
          Complex.I • (gueMat p.2 * gueMat p.1 - gueMat p.1 * gueMat p.2)) := by
    rw [conjTranspose_ginibreFromHermitianPair, ginibreFromHermitianPair_def,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hs2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [hs2]
    congr 1
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
      smul_sub, sq, sq]
    abel
  have hcomm_tr : (Complex.I • (gueMat p.2 * gueMat p.1 - gueMat p.1 * gueMat p.2)).trace = 0 := by
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
  rw [hmul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, hcomm_tr, add_zero]
  change (((1 / 2 : ℝ) : ℂ) * ((gueMat p.1 ^ 2).trace + (gueMat p.2 ^ 2).trace)).re =
    (1 / 2 : ℝ) * ((gueMat p.1 ^ 2).trace.re + (gueMat p.2 ^ 2).trace.re)
  rw [← Complex.real_smul, Complex.smul_re, smul_eq_mul, Complex.add_re]

private lemma trace_hermitian_pair_bilinear (N : ℕ) (g h : Fin N × Fin N → ℝ) :
    (gueMat g * gueMat h).trace = ∑ p : Fin N × Fin N, (g p : ℂ) * (h p : ℂ) := by
  have h1 : ∀ (a b : Fin N × Fin N → ℝ),
      (gueMat a * gueMat b).trace = ∑ i : Fin N, ∑ j : Fin N, gueMat a i j * gueMat b j i := by
    intro a b
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h1]
  have hfrob : ∀ u : Fin N × Fin N → ℝ,
      ∑ i : Fin N, ∑ j : Fin N, gueMat u i j * gueMat u j i =
        ∑ p : Fin N × Fin N, (u p : ℂ) ^ 2 := fun u ↦ by
    have heq : (∑ i : Fin N, ∑ j : Fin N, gueMat u i j * gueMat u j i) =
        ((beyFrobSq (gueMat u) : ℝ) : ℂ) := by
      have hherm := (isHermitian_gueMat u).eq
      have htr := frobNormSq_eq_trace_re (gueMat u)
      have hre : (gueMat u * gueMat u).trace = (((gueMat u * gueMat u).trace.re : ℝ) : ℂ) := by
        apply Complex.ext
        · rfl
        · have him : (gueMat u * gueMat u).trace.im = 0 := by
            have hconj : star (gueMat u * gueMat u).trace = (gueMat u * gueMat u).trace := by
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hherm]
            have := congrArg Complex.im hconj
            simp only [Complex.star_def, Complex.conj_im] at this
            linarith
          exact him
      rw [← h1 u u]
      have hsq : (gueMat u * gueMat u).trace.re = beyFrobSq (gueMat u) := by
        rw [htr, hherm]
      rw [hre, hsq]
    rw [heq, frobNormSq_gueMat]
    simp [Complex.ofReal_sum, Complex.ofReal_pow]
  have hsum : gueMat (g + h) = gueMat g + gueMat h := by
    ext i j
    simp only [Matrix.add_apply, Pi.add_apply, gueMat_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, hij, ↓reduceIte]; push_cast; ring
    · simp
    · simp only [hji.ne', hji.not_gt, ↓reduceIte]; push_cast; ring
  have hpol_tr :
      (∑ i : Fin N, ∑ j : Fin N, gueMat (g + h) i j * gueMat (g + h) j i) =
      (∑ i : Fin N, ∑ j : Fin N, gueMat g i j * gueMat g j i) +
      2 * (∑ i : Fin N, ∑ j : Fin N, gueMat g i j * gueMat h j i) +
      (∑ i : Fin N, ∑ j : Fin N, gueMat h i j * gueMat h j i) := by
    rw [hsum]
    have hstep : ∀ i j : Fin N,
        (gueMat g i j + gueMat h i j) * (gueMat g j i + gueMat h j i) =
          gueMat g i j * gueMat g j i +
            (gueMat g i j * gueMat h j i + gueMat h i j * gueMat g j i) +
            gueMat h i j * gueMat h j i := fun i j ↦ by ring
    have hsum1 : (∑ i : Fin N, ∑ j : Fin N,
          (gueMat g i j + gueMat h i j) * (gueMat g j i + gueMat h j i)) =
        (∑ i : Fin N, ∑ j : Fin N, gueMat g i j * gueMat g j i) +
          ((∑ i : Fin N, ∑ j : Fin N, gueMat g i j * gueMat h j i) +
            (∑ i : Fin N, ∑ j : Fin N, gueMat h i j * gueMat g j i)) +
          (∑ i : Fin N, ∑ j : Fin N, gueMat h i j * gueMat h j i) := by
      simp only [hstep, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin N, ∑ j : Fin N, gueMat h i j * gueMat g j i) =
        ∑ i : Fin N, ∑ j : Fin N, gueMat g i j * gueMat h j i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp only [Matrix.add_apply]
    rw [hsum1, hswap, ← two_mul]
  have hpol_rhs : (∑ p : Fin N × Fin N, ((g + h) p : ℂ) ^ 2) =
      (∑ p : Fin N × Fin N, (g p : ℂ) ^ 2) +
      2 * (∑ p : Fin N × Fin N, (g p : ℂ) * (h p : ℂ)) +
      (∑ p : Fin N × Fin N, (h p : ℂ) ^ 2) := by
    have hterm : ∀ p : Fin N × Fin N, ((g + h) p : ℂ) ^ 2 =
        (g p : ℂ) ^ 2 + 2 * ((g p : ℂ) * (h p : ℂ)) + (h p : ℂ) ^ 2 := fun p ↦ by
      simp only [Pi.add_apply, Complex.ofReal_add]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hfrob (g + h), hfrob g, hfrob h] at hpol_tr
  rw [hpol_tr] at hpol_rhs
  have h2_eq : 2 * (∑ i : Fin N, ∑ j : Fin N, gueMat g i j * gueMat h j i) =
      2 * (∑ p : Fin N × Fin N, (g p : ℂ) * (h p : ℂ)) := by
    linear_combination hpol_rhs
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2_eq

private lemma gueMat_add (N : ℕ) (g₁ g₂ : Fin N × Fin N → ℝ) :
    gueMat (g₁ + g₂) = gueMat g₁ + gueMat g₂ := by
  ext i j
  simp only [Matrix.add_apply, Pi.add_apply, gueMat_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte]; push_cast; ring
  · simp
  · simp only [hji.ne', hji.not_gt, ↓reduceIte]; push_cast; ring

private lemma gueMat_smul (N : ℕ) (c : ℝ) (g : Fin N × Fin N → ℝ) :
    gueMat (c • g) = (c : ℂ) • gueMat g := by
  ext i j
  simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, gueMat_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte]; push_cast; ring
  · simp
  · simp only [hji.ne', hji.not_gt, ↓reduceIte]; push_cast; ring

private lemma ginibreFromHermitianPair_add (N : ℕ)
    (p q : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) :
    ginibreFromHermitianPair N (p + q) =
      ginibreFromHermitianPair N p + ginibreFromHermitianPair N q := by
  simp only [ginibreFromHermitianPair_def, Prod.fst_add, Prod.snd_add, gueMat_add, smul_add]
  abel

private lemma ginibreFromHermitianPair_smul (N : ℕ) (c : ℝ)
    (p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) :
    ginibreFromHermitianPair N (c • p) = (c : ℂ) • ginibreFromHermitianPair N p := by
  simp only [ginibreFromHermitianPair_def, Prod.smul_fst, Prod.smul_snd, gueMat_smul]
  rw [smul_comm Complex.I (c : ℂ), ← smul_add (c : ℂ), smul_comm _ (c : ℂ)]

private lemma dot_conjTranspose_ginibreFromHermitianPair (N : ℕ)
    (p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) :
    (star (ginibreFromHermitianPair N p)ᴴ.vec ⬝ᵥ (ginibreFromHermitianPair N p)ᴴ.vec).re =
      (1 / 2 : ℝ) * (∑ q : Fin N × Fin N, p.1 q ^ 2 + ∑ q : Fin N × Fin N, p.2 q ^ 2) := by
  have hsum : (star (ginibreFromHermitianPair N p)ᴴ.vec ⬝ᵥ
        (ginibreFromHermitianPair N p)ᴴ.vec).re =
      (ginibreFromHermitianPair N p * (ginibreFromHermitianPair N p)ᴴ).trace.re := by
    simp only [dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Complex.re_sum, Fintype.sum_prod_type, Pi.star_apply, Matrix.vec,
      Matrix.conjTranspose_apply, star_star]
  have htr : ∀ u : Fin N × Fin N → ℝ,
      (gueMat u ^ 2).trace.re = ∑ q : Fin N × Fin N, u q ^ 2 := fun u ↦ by
    rw [sq, trace_hermitian_pair_bilinear, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  rw [hsum, trace_ginibreFromHermitianPair_mul_conjTranspose, htr p.1, htr p.2]

private lemma measurable_ginibreFromHermitianPair (N : ℕ) :
    Measurable (ginibreFromHermitianPair N) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  change Measurable fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (gueMat p.1 i j + Complex.I * gueMat p.2 i j)
  have hcont1 : Continuous (fun g : Fin N × Fin N → ℝ ↦ gueMat g i j) := by
    rw [show (fun g : Fin N × Fin N → ℝ ↦ gueMat g i j) = fun g ↦
        if i = j then (g (i, i) : ℂ)
        else if i < j then
          ((g (i, j) / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((g (j, i) / Real.sqrt 2 : ℝ) : ℂ)
        else
          ((g (j, i) / Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((g (i, j) / Real.sqrt 2 : ℝ) : ℂ)
      from funext fun g ↦ gueMat_apply g i j]
    split_ifs <;> fun_prop
  exact measurable_const.mul ((hcont1.measurable.comp measurable_fst).add
    (measurable_const.mul (hcont1.measurable.comp measurable_snd)))

/-- Pushforward of `GUE(N) × GUE(N)` along `(Φ₁, Ψ) ↦ (Φ₁ + i Ψ)/√2` equals the standard
complex Ginibre matrix law `stdComplexGaussianMatrix N N`. -/
theorem map_ginibreFromHermitianPair_gaussianMatrixMeasure (N : ℕ) :
    ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map (ginibreFromHermitianPair N) =
      stdComplexGaussianMatrix N N := by
  classical
  let P := (gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)
  let I₂ := (Fin N × Fin N) ⊕ (Fin N × Fin N)
  let hmeas : Measurable (ginibreFromHermitianPair N) := measurable_ginibreFromHermitianPair N
  let vecConj : Matrix (Fin N) (Fin N) ℂ ≃ᵐ (Fin N × Fin N → ℂ) :=
    { toFun := fun Z ↦ (Zᴴ).vec
      invFun := fun v ↦ Matrix.of fun i j ↦ star (v (i, j))
      left_inv := fun Z ↦ by ext i j; simp
      right_inv := fun v ↦ by ext ⟨i, j⟩; simp
      measurable_toFun := Measurable.of_eval fun _ ↦
        continuous_star.measurable.comp Matrix.measurable_apply
      measurable_invFun := Measurable.of_eval_matrix _ fun i j ↦
        continuous_star.measurable.comp (measurable_pi_apply (i, j)) }
  have hinjVec : Function.Injective (Measure.map vecConj) := fun μ ν h ↦ by
    rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := ν)]
    have hid : (vecConj.symm ∘ vecConj) = id := funext vecConj.left_inv
    rw [← hid, ← Measure.map_map vecConj.symm.measurable vecConj.measurable,
      ← Measure.map_map vecConj.symm.measurable vecConj.measurable, h]
  apply hinjVec
  change ((P.map (ginibreFromHermitianPair N)).map vecConj) =
    (stdComplexGaussianMatrix N N).map (fun Z : Matrix (Fin N) (Fin N) ℂ ↦ (Zᴴ).vec)
  rw [map_vec_conjTranspose_stdComplexGaussianMatrix N N,
    Measure.map_map vecConj.measurable hmeas]
  let c2r := complexToRealEuclidean (Fin N × Fin N)
  have hinjC2r : Function.Injective (Measure.map c2r) := fun μ ν h ↦ by
    rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := ν)]
    have hid : ((c2r.symm : EuclideanSpace ℝ I₂ → _) ∘ c2r) = id := funext c2r.left_inv
    rw [← hid, ← Measure.map_map c2r.symm.continuous.measurable c2r.continuous.measurable,
      ← Measure.map_map c2r.symm.continuous.measurable c2r.continuous.measurable, h]
  apply hinjC2r
  rw [Measure.map_map c2r.continuous.measurable (vecConj.measurable.comp hmeas),
    map_complexToRealEuclidean_properComplexGaussianMeasure]
  let fLin : EuclideanSpace ℝ I₂ →ₗ[ℝ] EuclideanSpace ℝ I₂ :=
    { toFun := fun x ↦
        c2r (vecConj (ginibreFromHermitianPair N (fun p ↦ x (Sum.inl p), fun p ↦ x (Sum.inr p))))
      map_add' := fun x y ↦ by
        have hp : (fun p ↦ (x + y) (Sum.inl p), fun p ↦ (x + y) (Sum.inr p)) =
            ((fun p ↦ x (Sum.inl p), fun p ↦ x (Sum.inr p)) :
              (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) +
            (fun p ↦ y (Sum.inl p), fun p ↦ y (Sum.inr p)) := by
          ext <;> rfl
        rw [hp, ginibreFromHermitianPair_add]
        have hv : ∀ A B : Matrix (Fin N) (Fin N) ℂ, vecConj (A + B) = vecConj A + vecConj B := by
          intro A B; ext ⟨i, j⟩; simp [vecConj]
        rw [hv, map_add]
      map_smul' := fun r x ↦ by
        have hp : (fun p ↦ (r • x) (Sum.inl p), fun p ↦ (r • x) (Sum.inr p)) =
            r • ((fun p ↦ x (Sum.inl p), fun p ↦ x (Sum.inr p)) :
              (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) := by
          ext <;> rfl
        rw [hp, ginibreFromHermitianPair_smul]
        have hv : ∀ A : Matrix (Fin N) (Fin N) ℂ, vecConj ((r : ℂ) • A) = r • vecConj A := by
          intro A; ext ⟨i, j⟩; simp [vecConj, Complex.real_smul]
        rw [hv, map_smul, RingHom.id_apply] }
  let fBase : (I₂ → ℝ) →ₗ[ℝ] (I₂ → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (I₂ → ℝ)).toLinearMap.comp
      (fLin.comp (WithLp.linearEquiv 2 ℝ (I₂ → ℝ)).symm.toLinearMap)
  let L : Matrix I₂ I₂ ℝ := LinearMap.toMatrix' fBase
  have hL_apply : ∀ x : EuclideanSpace ℝ I₂,
      L.toEuclideanLin x = fLin x := fun x ↦ by
    ext k
    simp [L, fBase, fLin]
  have hnorm_fLin : ∀ x : EuclideanSpace ℝ I₂,
      inner ℝ (fLin x) (fLin x) = (1 / 2 : ℝ) * inner ℝ x x := fun x ↦ by
    have hfx : fLin x = c2r (vecConj (ginibreFromHermitianPair N
        (fun p ↦ x.ofLp (Sum.inl p), fun p ↦ x.ofLp (Sum.inr p)))) := rfl
    rw [hfx, inner_complexToRealEuclidean]
    change (star (ginibreFromHermitianPair N
        (fun p ↦ x.ofLp (Sum.inl p), fun p ↦ x.ofLp (Sum.inr p)))ᴴ.vec ⬝ᵥ
      (ginibreFromHermitianPair N
        (fun p ↦ x.ofLp (Sum.inl p), fun p ↦ x.ofLp (Sum.inr p)))ᴴ.vec).re = _
    rw [dot_conjTranspose_ginibreFromHermitianPair, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, ← sq]
    exact congrArg ((1 / 2 : ℝ) * ·)
      (Fintype.sum_sum_type (fun k ↦ x.ofLp k ^ 2)).symm
  have hpol_fLin : ∀ x y : EuclideanSpace ℝ I₂,
      inner ℝ (fLin x) (fLin y) = (1 / 2 : ℝ) * inner ℝ x y := fun x y ↦ by
    have h1 := hnorm_fLin (x + y)
    have h2 := hnorm_fLin x
    have h3 := hnorm_fLin y
    rw [map_add, real_inner_add_add_self, real_inner_add_add_self, h2, h3] at h1
    linarith
  have hLLt :
      L * Lᵀ = complexGaussianRealCovariance (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) := by
    have hLtL : Lᵀ * L = (1 / 2 : ℝ) • (1 : Matrix I₂ I₂ ℝ) := by
      ext a b
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      change (∑ i : I₂, L i a * L i b) = _
      let ea : EuclideanSpace ℝ I₂ := EuclideanSpace.single a 1
      let eb : EuclideanSpace ℝ I₂ := EuclideanSpace.single b 1
      have hLcol : ∀ (c : I₂) (i : I₂), L i c = fLin (EuclideanSpace.single c 1) i := fun c i ↦ by
        have hs : ((WithLp.linearEquiv 2 ℝ (I₂ → ℝ)).symm (Pi.single c 1) :
            EuclideanSpace ℝ I₂) = EuclideanSpace.single c 1 := by ext k; simp
        change ((WithLp.linearEquiv 2 ℝ (I₂ → ℝ)) (fLin
          ((WithLp.linearEquiv 2 ℝ (I₂ → ℝ)).symm (Pi.single c 1)))) i =
          fLin (EuclideanSpace.single c 1) i
        rw [hs]; rfl
      have hinner : (∑ i : I₂, L i a * L i b) = inner ℝ (fLin ea) (fLin eb) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show L i a = fLin ea i from hLcol a i, show L i b = fLin eb i from hLcol b i]
        ring
      rw [hinner, hpol_fLin ea eb]
      dsimp only [ea]
      rw [EuclideanSpace.inner_single_left]
      by_cases hab : a = b
      · subst hab; simp [eb]
      · simp [eb, hab]
    have hinv_L : Lᵀ * ((2 : ℝ) • L) = 1 := by
      rw [Matrix.mul_smul, hLtL, smul_smul]; norm_num
    have hcomm := _root_.mul_eq_one_comm.mp hinv_L
    rw [Matrix.smul_mul] at hcomm
    have hL2 : L * Lᵀ = (2⁻¹ : ℝ) • (1 : Matrix I₂ I₂ ℝ) := by
      have h3 := congrArg ((2⁻¹ : ℝ) • ·) hcomm
      simpa [smul_smul] using h3
    rw [hL2, complexGaussianRealCovariance_def, Matrix.realify_one]
  have hP_eq : P = (Measure.pi fun _ : I₂ ↦ gaussianReal 0 1).map
      (fun g : I₂ → ℝ ↦ (fun p ↦ g (Sum.inl p), fun p ↦ g (Sum.inr p))) := by
    let eSum : (I₂ → ℝ) ≃ᵐ ((Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ)) :=
      { toFun := fun f ↦ (fun p ↦ f (Sum.inl p), fun p ↦ f (Sum.inr p))
        invFun := fun fg ↦ Sum.elim fg.1 fg.2
        left_inv := fun f ↦ funext fun x ↦ by rcases x with p | p <;> rfl
        right_inv := fun ⟨g₁, g₂⟩ ↦ rfl
        measurable_toFun := (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
          (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
        measurable_invFun := Measurable.of_eval fun x ↦ by
          rcases x with p | p
          · exact (measurable_pi_apply p).comp measurable_fst
          · exact (measurable_pi_apply p).comp measurable_snd }
    have hpi : Measure.pi (fun _ : I₂ ↦ gaussianReal 0 1) =
        ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map eSum.symm := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply eSum.symm.measurable (MeasurableSet.univ_pi hs)]
      have hpre : eSum.symm ⁻¹' Set.univ.pi s =
          (Set.univ.pi fun p ↦ s (Sum.inl p)) ×ˢ (Set.univ.pi fun p ↦ s (Sum.inr p)) := by
        ext ⟨g₁, g₂⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
        change (∀ x : I₂, Sum.elim g₁ g₂ x ∈ s x) ↔ _
        exact ⟨fun h ↦ ⟨fun p ↦ h (Sum.inl p), fun p ↦ h (Sum.inr p)⟩,
          fun ⟨h1, h2⟩ x ↦ Sum.rec h1 h2 x⟩
      rw [hpre, Measure.prod_prod, gaussianMatrixMeasure_def, Measure.pi_pi, Measure.pi_pi]
      exact (Fintype.prod_sum_type fun i ↦ (gaussianReal 0 1) (s i)).symm
    change P = (Measure.pi fun _ : I₂ ↦ gaussianReal 0 1).map eSum
    rw [hpi, Measure.map_map eSum.measurable eSum.symm.measurable]
    simp only [Function.comp_def, MeasurableEquiv.apply_symm_apply, Measure.map_id']
    rfl
  have hcomp_eq : (c2r ∘ (vecConj ∘ ginibreFromHermitianPair N)) ∘
      (fun g : I₂ → ℝ ↦ (fun p ↦ g (Sum.inl p), fun p ↦ g (Sum.inr p))) =
      (fun x : EuclideanSpace ℝ I₂ ↦ L.toEuclideanLin x + 0) ∘ WithLp.toLp 2 := by
    ext g k
    dsimp only [Function.comp_apply]
    rw [add_zero, hL_apply]
    rfl
  rw [hP_eq, Measure.map_map (c2r.continuous.measurable.comp (vecConj.measurable.comp hmeas))
      ((Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
        (Measurable.of_eval fun _ ↦ measurable_pi_apply _)),
    hcomp_eq, ← Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 (I₂ → ℝ)),
    show (fun _ : I₂ ↦ gaussianReal 0 1) =
        fun i ↦ gaussianReal (WithLp.ofLp (0 : EuclideanSpace ℝ I₂) i) 1 from by simp,
    ← multivariateGaussian_one_eq_map_pi 0,
    map_affine_multivariateGaussian 0 (Matrix.PosDef.one.posSemidef) L 0]
  simp only [map_zero, zero_add, Matrix.mul_one, hLLt]

private lemma continuous_matrix_conjTranspose (N : ℕ) :
    Continuous (Matrix.conjTranspose : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) :=
  continuous_matrix fun i j ↦ continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private lemma continuous_schurPoly_mul_conjTranspose {N d₁ d₂ : ℕ}
    (lam : d₁.Partition) (mu : d₂.Partition) :
    Continuous fun Z : Matrix (Fin N) (Fin N) ℂ ↦
      Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
        Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ :=
  (Matrix.continuous_schurPoly N _).mul
    ((Matrix.continuous_schurPoly N _).comp (continuous_matrix_conjTranspose N))

/-- Expectation of any integrable observable of `(Φ₁ + i Ψ)/√2` under `GUE(N) × GUE(N)` equals its
expectation under `stdComplexGaussianMatrix N N`. -/
theorem integral_ginibreFromHermitianPair_eq_stdComplexGaussianMatrix {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Matrix (Fin N) (Fin N) ℂ → E)
    (hF : AEStronglyMeasurable F (stdComplexGaussianMatrix N N)) :
    ∫ p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
        F (ginibreFromHermitianPair N p)
        ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) =
      ∫ Z : Matrix (Fin N) (Fin N) ℂ, F Z ∂(stdComplexGaussianMatrix N N) := by
  have hmeas : AEMeasurable (ginibreFromHermitianPair N)
      ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) :=
    (measurable_ginibreFromHermitianPair N).aemeasurable
  have hmap := map_ginibreFromHermitianPair_gaussianMatrixMeasure N
  have hF' : AEStronglyMeasurable F
      (((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)).map
        (ginibreFromHermitianPair N)) := hmap ▸ hF
  rw [← hmap, integral_map hmeas hF']

/-- **Contour-regularized two-matrix Schur pairing** under the regularized `H_N × i H_N` Ginibre
measure:
`𝔼_{Φ₁,Ψ}[s_λ((Φ₁ + i Ψ)/√2) · s_μ((Φ₁ - i Ψ)/√2)] = δ_{λ,μ} · [N]^λ`. -/
theorem integral_schurPoly_ginibreFromHermitianPair {N d₁ d₂ : ℕ}
    (lam : d₁.Partition) (mu : d₂.Partition) :
    ∫ p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) (ginibreFromHermitianPair N p)ᴴ
        ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) =
      if h : d₁ = d₂ then
        if lam = Eq.rec mu h.symm then
          YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam)
        else 0
      else 0 := by
  have hcont := continuous_schurPoly_mul_conjTranspose (N := N) lam mu
  rw [integral_ginibreFromHermitianPair_eq_stdComplexGaussianMatrix _ hcont.aestronglyMeasurable]
  by_cases h : d₁ = d₂
  · subst h
    simp only [↓reduceDIte]
    exact integral_schurPoly_mul_conjTranspose_stdComplexGaussianMatrix lam mu
  · simp only [h, ↓reduceDIte]
    exact integral_schurPoly_mul_conjTranspose_stdComplexGaussianMatrix_of_ne h lam mu

/-- Same-degree specialization of `integral_schurPoly_ginibreFromHermitianPair`. -/
theorem integral_schurPoly_ginibreFromHermitianPair_same {N d : ℕ}
    (lam mu : d.Partition) :
    ∫ p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) (ginibreFromHermitianPair N p)ᴴ
        ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) =
      if lam = mu then
        YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam)
      else 0 := by
  have hcont := continuous_schurPoly_mul_conjTranspose (N := N) lam mu
  rw [integral_ginibreFromHermitianPair_eq_stdComplexGaussianMatrix _ hcont.aestronglyMeasurable]
  exact integral_schurPoly_mul_conjTranspose_stdComplexGaussianMatrix lam mu

/-- Contour-regularized `s`-weighted two-matrix expectation `⟨s_λ⟩_s` for polynomial degree-`d`
observables (or Cauchy Schur polynomial weights in `Zᴴ`), matching Eq. (14) of `MM.tex`:
`𝔼_{Φ₁,Ψ}[s_λ((Φ₁ + i Ψ)/√2) · ∑ μ ⊢ d, c μ * s_μ((Φ₁ - i Ψ)/√2)] = [N]^λ · c lam`. -/
theorem twoMatrixSchurExpectation {N d : ℕ} (c : d.Partition → ℂ) (lam : d.Partition) :
    ∫ p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
          (∑ mu : d.Partition, c mu *
            Matrix.schurPoly N (YoungDiagram.ofPartition mu) (ginibreFromHermitianPair N p)ᴴ)
        ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) * c lam := by
  have hrew : (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
      Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
        (∑ mu : d.Partition, c mu *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) (ginibreFromHermitianPair N p)ᴴ)) =
      fun p ↦ ∑ mu : d.Partition, c mu *
        (Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) (ginibreFromHermitianPair N p)ᴴ) := by
    ext p; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_mu : ∀ mu : d.Partition,
      Integrable (fun p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
        c mu *
          (Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
            Matrix.schurPoly N (YoungDiagram.ofPartition mu) (ginibreFromHermitianPair N p)ᴴ))
        ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) := fun mu ↦ by
    have hcont := continuous_schurPoly_mul_conjTranspose (N := N) lam mu
    have hmeas : AEMeasurable (ginibreFromHermitianPair N)
        ((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) :=
      (measurable_ginibreFromHermitianPair N).aemeasurable
    have hintZ : Integrable (fun Z : Matrix (Fin N) (Fin N) ℂ ↦
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) Z *
          Matrix.schurPoly N (YoungDiagram.ofPartition mu) Zᴴ)
        (stdComplexGaussianMatrix N N) :=
      integrable_schurPoly_mul_conjTranspose_stdComplexGaussianMatrix lam mu
    rw [← map_ginibreFromHermitianPair_gaussianMatrixMeasure N] at hintZ
    exact ((integrable_map_measure hcont.aestronglyMeasurable hmeas).mp hintZ).const_mul _
  rw [hrew, integral_finsetSum _ fun mu _ ↦ hint_mu mu]
  simp_rw [integral_const_mul, integral_schurPoly_ginibreFromHermitianPair_same]
  have hclean : ∀ mu : d.Partition,
      c mu * (if lam = mu then
          YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam)
        else 0) =
      if mu = lam then
        YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) * c lam
      else 0 := fun mu ↦ by
    by_cases h : lam = mu
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl fun mu _ ↦ hclean mu, Finset.sum_ite_eq']
  simp

/-- **Eqs. (11), (13), (14) generating-series identity for `zTwoComponent ℂ N`**:
for every two-time multi-index `α : ℕ+ ⊕ ℕ+ →₀ ℕ`, integrating the Cauchy polynomial kernel
`s_λ(Z) * s_μ(Zᴴ)` reproduces `MvPowerSeries.coeff α (zTwoComponent ℂ N)` (with both sides
vanishing when the left and right weights differ). -/
theorem twoMatrixGenerating_eq_coeff_zTwoComponent (N : ℕ) (α : ℕ+ ⊕ ℕ+ →₀ ℕ) :
    ∑ lam : (Finsupp.weight PNat.val (leftIndex α)).Partition,
      ∑ mu : (Finsupp.weight PNat.val (rightIndex α)).Partition,
        (∫ p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
            Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
              Matrix.schurPoly N (YoungDiagram.ofPartition mu) (ginibreFromHermitianPair N p)ᴴ
            ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N))) *
          ((timeSchur ℂ lam).coeff (leftIndex α) * (timeSchur ℂ mu).coeff (rightIndex α)) =
      MvPowerSeries.coeff α (zTwoComponent ℂ N) := by
  let d₁ := Finsupp.weight PNat.val (leftIndex α)
  let d₂ := Finsupp.weight PNat.val (rightIndex α)
  by_cases heq : d₁ = d₂
  · rw [coeff_zTwoComponent, ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    change (∑ lam : d₁.Partition, ∑ mu : d₂.Partition,
        (∫ p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
            Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
              Matrix.schurPoly N (YoungDiagram.ofPartition mu) (ginibreFromHermitianPair N p)ᴴ
            ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N))) *
          ((timeSchur ℂ lam).coeff (leftIndex α) * (timeSchur ℂ mu).coeff (rightIndex α))) = _
    have hcast : ∀ (d : ℕ) (hd : d₁ = d),
        (∑ lam : d₁.Partition, ∑ mu : d.Partition,
          (∫ p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
              Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
                Matrix.schurPoly N (YoungDiagram.ofPartition mu) (ginibreFromHermitianPair N p)ᴴ
              ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N))) *
            ((timeSchur ℂ lam).coeff (leftIndex α) * (timeSchur ℂ mu).coeff (rightIndex α))) =
        ∑ lam : d₁.Partition,
          YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
            (timeSchur ℂ lam).coeff (leftIndex α) *
            (timeSchur ℂ (Eq.rec lam hd)).coeff (rightIndex α) := by
      intro d hd
      subst hd
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      simp_rw [integral_schurPoly_ginibreFromHermitianPair_same]
      have hinner : ∀ mu : d₁.Partition,
          ((if lam = mu then
              YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam)
            else 0) *
            ((timeSchur ℂ lam).coeff (leftIndex α) * (timeSchur ℂ mu).coeff (rightIndex α))) =
          if mu = lam then
            YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
              (timeSchur ℂ lam).coeff (leftIndex α) * (timeSchur ℂ lam).coeff (rightIndex α)
          else 0 := fun mu ↦ by
        by_cases hlm : lam = mu
        · subst hlm; simp [mul_assoc]
        · simp [hlm, Ne.symm hlm]
      rw [Finset.sum_congr rfl fun mu _ ↦ hinner mu, Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    have h1 := hcast d₂ heq
    have h2 : ∀ (d : ℕ) (hd : d₁ = d),
        (∑ lam : d₁.Partition,
          YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
            (timeSchur ℂ lam).coeff (leftIndex α) *
            (timeSchur ℂ (Eq.rec lam hd)).coeff (rightIndex α)) =
        ∑ lam : d₁.Partition,
          YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
            (timeSchur ℂ lam).coeff (leftIndex α) * (timeSchur ℂ lam).coeff (rightIndex α) := by
      intro d hd; subst hd; rfl
    exact h1.trans (h2 d₂ heq)
  · rw [coeff_zTwoComponent, ite_eq_right heq]
    refine Finset.sum_eq_zero fun lam _ ↦ Finset.sum_eq_zero fun mu _ ↦ ?_
    rw [integral_schurPoly_ginibreFromHermitianPair lam mu, dite_eq_right heq, zero_mul]

/-- **Eqs. (12), (15), (16) delta-specialization of the two-matrix model**:
pairing `s_λ((Φ₁ + i Ψ)/√2)` against the `s_k = δ_{k,n}/n` polynomial slice
`∑ μ ⊢ d, s_μ(δ_{k,n}) s_μ((Φ₁ - i Ψ)/√2)` produces `([N]^λ) · s_λ(δ_{k,n})`, matching the
coefficient expansion of `zPartFun ℂ N n`. -/
theorem twoMatrixDeltaExpectation {N d n : ℕ} (lam : d.Partition) :
    ∫ p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
          (∑ mu : d.Partition, evalDelta ℂ n (timeSchur ℂ mu) *
            Matrix.schurPoly N (YoungDiagram.ofPartition mu) (ginibreFromHermitianPair N p)ᴴ)
        ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N)) =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
        evalDelta ℂ n (timeSchur ℂ lam) :=
  twoMatrixSchurExpectation (fun mu ↦ evalDelta ℂ n (timeSchur ℂ mu)) lam

/-- **Eqs. (12), (15), (16) generating-series match with `zPartFun ℂ N n`**:
for every time monomial `α : ℕ+ →₀ ℕ`, the contour two-matrix expectation recovers
`MvPowerSeries.coeff α (zPartFun ℂ N n)`. -/
theorem sum_twoMatrixDeltaExpectation_mul_coeff_eq_coeff_zPartFun (N n : ℕ) (α : ℕ+ →₀ ℕ) :
    ∑ lam : (Finsupp.weight PNat.val α).Partition,
        (∫ p : (Fin N × Fin N → ℝ) × (Fin N × Fin N → ℝ),
            Matrix.schurPoly N (YoungDiagram.ofPartition lam) (ginibreFromHermitianPair N p) *
              (∑ mu : (Finsupp.weight PNat.val α).Partition,
                evalDelta ℂ n (timeSchur ℂ mu) *
                  Matrix.schurPoly N (YoungDiagram.ofPartition mu)
                    (ginibreFromHermitianPair N p)ᴴ)
            ∂((gaussianMatrixMeasure N).prod (gaussianMatrixMeasure N))) *
          (timeSchur ℂ lam).coeff α =
      MvPowerSeries.coeff α (zPartFun ℂ N n) := by
  rw [coeff_zPartFun]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [twoMatrixDeltaExpectation]

end ContourTwoMatrixModel

/-! ### 3. Exact $n = 2$ Gaussian Fourier reduction (Eq. (17)) -/

section TwoMatrixGaussianReduction

/-- **Matrix Gaussian Fourier transform in `Ψ ∈ H_N`**: integrating `exp(-1/2 Tr(Ψ²) + i Tr(Φ₁ Ψ))`
over `Ψ : Fin N × Fin N → ℝ` equals `(2π)^{N²/2} exp(-1/2 Tr(Φ₁²))`. -/
theorem integral_cexp_neg_half_trace_sq_add_I_trace_mul (N : ℕ) (g : Fin N × Fin N → ℝ) :
    ∫ h : Fin N × Fin N → ℝ,
        Complex.exp (-(1 / 2 : ℂ) * (gueMat h ^ 2).trace +
          Complex.I * (gueMat g * gueMat h).trace) =
      ((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (gueMat g ^ 2).trace) := by
  have hb : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hint_eq : (fun h : Fin N × Fin N → ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * (gueMat h ^ 2).trace +
        Complex.I * (gueMat g * gueMat h).trace)) =
      fun h ↦ Complex.exp (-(1 / 2 : ℂ) * ∑ p : Fin N × Fin N, (h p : ℂ) ^ 2 +
        ∑ p : Fin N × Fin N, (Complex.I * (g p : ℂ)) * (h p : ℂ)) := by
    ext h
    have hsum1 : (∑ p : Fin N × Fin N, (h p : ℂ) * (h p : ℂ)) =
        ∑ p : Fin N × Fin N, (h p : ℂ) ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ (sq (h p : ℂ)).symm
    have hsum2 : Complex.I * ∑ p : Fin N × Fin N, (g p : ℂ) * (h p : ℂ) =
        ∑ p : Fin N × Fin N, (Complex.I * (g p : ℂ)) * (h p : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [sq, trace_hermitian_pair_bilinear N h h, trace_hermitian_pair_bilinear N g h,
      hsum1, hsum2]
  rw [hint_eq, GaussianFourier.integral_cexp_neg_mul_sum_add hb (fun p ↦ Complex.I * (g p : ℂ))]
  have hpi_pow : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^
      ((Fintype.card (Fin N × Fin N) : ℂ) / 2) =
      ((Real.sqrt (2 * Real.pi) ^ (N ^ 2) : ℝ) : ℂ) := by
    have hdiv : ((Real.pi : ℂ) / (1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    have hcard : ((Fintype.card (Fin N × Fin N) : ℂ) / 2) =
        ((((N ^ 2 : ℕ) : ℝ) / 2 : ℝ) : ℂ) := by
      simp [Fintype.card_prod, Fintype.card_fin, ← sq]
    rw [hdiv, hcard]
    have hnonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hrpow : ((2 * Real.pi : ℝ) : ℂ) ^ ((((N ^ 2 : ℕ) : ℝ) / 2 : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (((N ^ 2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow hnonneg]
    rw [hrpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
      mul_comm (1 / 2 : ℝ), Nat.cast_pow]
    simp [div_eq_mul_inv]
  have hquad : (∑ p : Fin N × Fin N, (Complex.I * (g p : ℂ)) ^ 2) / (4 * (1 / 2 : ℂ)) =
      -(1 / 2 : ℂ) * (gueMat g ^ 2).trace := by
    rw [sq, trace_hermitian_pair_bilinear N g g]
    have hsum_sq : (∑ p : Fin N × Fin N, (Complex.I * (g p : ℂ)) ^ 2) =
        - ∑ p : Fin N × Fin N, (g p : ℂ) * (g p : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_pow, Complex.I_sq]; ring
    rw [hsum_sq]
    ring
  rw [hpi_pow, hquad]
  push_cast
  rfl

/-- **Eq. (17) of `MM.tex` ($n = 2$ Gaussian reduction)**: integrating out `Φ₂ = i Ψ` from the
contour-regularized `n = 2` two-matrix integral `(Φ₁, Ψ) ↦ s_λ(Φ₁) exp(-1/2 Tr(Ψ²) + i Tr(Φ₁ Ψ))`
reduces directly to the 1-matrix GUE Hermitian integral `integral_schurPoly_exp_neg_half_trace_sq`,
matching `([N]^λ) · s_λ(δ_{k,2})`. -/
theorem twoMatrix_n_two_gaussian_reduction (N d : ℕ) (lam : d.Partition) :
    ((∫ g : Fin N × Fin N → ℝ,
        Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g) *
          ∫ h : Fin N × Fin N → ℝ,
            Complex.exp (-(1 / 2 : ℂ) * (gueMat h ^ 2).trace +
              Complex.I * (gueMat g * gueMat h).trace)) /
      (((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) : ℂ) *
        ((∫ g : Fin N × Fin N → ℝ,
            Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) : ℝ) : ℂ))) =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
        evalDelta ℂ 2 (timeSchur ℂ lam) := by
  simp_rw [integral_cexp_neg_half_trace_sq_add_I_trace_mul]
  have hnorm_ne : ((Real.sqrt (2 * Real.pi) : ℂ) ^ (N ^ 2)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  have hrew : (fun g : Fin N × Fin N → ℝ ↦
      Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g) *
        (((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) : ℂ) *
          Complex.exp (-(1 / 2 : ℂ) * (gueMat g ^ 2).trace))) =
      fun g ↦ ((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) : ℂ) *
        ((Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) : ℂ) *
          Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)) := by
    ext g
    have htr_re : (gueMat g ^ 2).trace = (((gueMat g ^ 2).trace.re : ℝ) : ℂ) := by
      rw [sq, trace_hermitian_pair_bilinear N g g]
      apply Complex.ext <;> simp
    have hexp : Complex.exp (-(1 / 2 : ℂ) * (gueMat g ^ 2).trace) =
        ((Real.exp (-(1 / 2 : ℝ) * (gueMat g ^ 2).trace.re) : ℝ) : ℂ) := by
      rw [htr_re, Complex.ofReal_exp]
      push_cast; rfl
    rw [hexp]; ring
  rw [hrew, integral_const_mul]
  have hdiv : (((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) : ℂ) *
        ∫ g : Fin N × Fin N → ℝ,
          (Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) : ℂ) *
            Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)) /
      (((Real.sqrt (2 * Real.pi)) ^ (N ^ 2) : ℂ) *
        ((∫ g : Fin N × Fin N → ℝ,
            Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) : ℝ) : ℂ)) =
      ((∫ g : Fin N × Fin N → ℝ,
          (Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) : ℂ) *
            Matrix.schurPoly N (YoungDiagram.ofPartition lam) (gueMat g)) /
        ((∫ g : Fin N × Fin N → ℝ,
            Real.exp (-(1 / 2 : ℝ) * ((gueMat g ^ 2).trace).re) : ℝ) : ℂ)) := by
    field_simp [hnorm_ne]
  rw [hdiv, integral_schurPoly_exp_neg_half_trace_sq]

end TwoMatrixGaussianReduction

/-! ### 4. $n = 3$ higher-Airy reduction -/

section TwoMatrixAiryReduction

/-- **$N = 1$, $n = 3$ Airy improper Fourier integral**:
`∫_{-R}^{R} exp(I * (t^3 / 3 + x * t)) dt → 2π · Ai(x)` as `R → +∞`, matching the tilted
Airy contour integral `ProbabilityTheory.airyContour 1 x`. Note that the unit-modulus integrand
is not Lebesgue integrable (`Real.not_integrable_exp_I_airyPhase`). -/
theorem tendsto_twoMatrix_n_three_airy_one (x : ℝ) :
    Filter.Tendsto
      (fun R : ℝ ↦
        ∫ t in (-R)..R, Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ))))
      Filter.atTop (nhds ((2 * Real.pi * Real.airyAi x : ℝ) : ℂ)) :=
  Real.tendsto_symm_intervalIntegral_exp_I_airyPhase x

/-- Equivalence of the $N = 1$, $n = 3$ Airy improper limit with the complex-shifted
`ProbabilityTheory.airyContour 1 x` representation. -/
theorem airyContour_one_mul_two_pi (x : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ) * ProbabilityTheory.airyContour 1 (x : ℂ) =
      ((2 * Real.pi * Real.airyAi x : ℝ) : ℂ) := by
  rw [ProbabilityTheory.airyContour_ofReal_eq_airyAi (by norm_num : (0 : ℝ) < 1) x]
  push_cast
  rfl

/-- Diagonal `N × N` Airy factor convergence for `n = 3`: on diagonal `Φ₁ = diagReal x` and
diagonal `Ψ = diagReal y`, the cubic Fourier integral over `(-R)..R` in each eigenvalue variable
factors as `∏ i, ∫_{-R}^{R} exp(I * (y_i^3 / 3 + x_i y_i)) → (2π)^N ∏ i, Ai(x_i)`. -/
theorem tendsto_twoMatrix_n_three_diagonal_prod {N : ℕ} (x : Fin N → ℝ) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∏ i : Fin N,
        ∫ t in (-R)..R, Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3 + (x i : ℂ) * (t : ℂ))))
      Filter.atTop (nhds (∏ i : Fin N, ((2 * Real.pi * Real.airyAi (x i) : ℝ) : ℂ))) :=
  tendsto_finsetProd Finset.univ fun i _ ↦ Real.tendsto_symm_intervalIntegral_exp_I_airyPhase (x i)

/-- The unit-modulus $n = 3$ cubic Fourier integrand `exp(I * (t^3 / 3 + x * t))` is not Lebesgue
integrable on `ℝ` (`R → ∞` convergence holds strictly as an improper integral). -/
theorem not_integrable_twoMatrix_n_three_one (x : ℝ) :
    ¬ Integrable (fun t : ℝ ↦
      Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ)))) :=
  Real.not_integrable_exp_I_airyPhase x

end TwoMatrixAiryReduction

/-! ### 5. Erratum 1 counterexamples for `arXiv:2212.10952v1` -/

section ErratumOneCounterexamples

private lemma exists_pos_integrable_slice {f : ℝ × ℝ → ℝ} (hf : Integrable f volume) :
    ∃ x : ℝ, 0 < x ∧ Integrable (fun y : ℝ ↦ f (x, y)) volume := by
  have hprod : Integrable f (volume.prod volume) := by
    simpa [MeasureTheory.Measure.volume_eq_prod] using hf
  have hfst : ∀ᵐ x ∂volume, Integrable (fun y : ℝ ↦ f (x, y)) volume :=
    (integrable_prod_iff hprod.aestronglyMeasurable).mp hprod |>.1
  have hne : volume (Set.Ioi (0 : ℝ)) ≠ 0 := by simp
  by_contra hnone
  push Not at hnone
  have hsub : Set.Ioi (0 : ℝ) ⊆ {x : ℝ | ¬ Integrable (fun y : ℝ ↦ f (x, y)) volume} :=
    fun x hx ↦ hnone x hx
  exact hne (measure_mono_null hsub (ae_iff.mp hfst))

/-- **Erratum 1 (divergence on `H_1 × H_1`)**: the unregularized weight `exp(x * y)` in Eq. (11)
of `arXiv:2212.10952v1` is not Lebesgue integrable on `ℝ × ℝ`. -/
theorem not_integrable_exp_mul_prod_volume :
    ¬ Integrable (fun p : ℝ × ℝ ↦ Real.exp (p.1 * p.2)) volume := by
  intro hf
  obtain ⟨x, hx, hint⟩ := exists_pos_integrable_slice hf
  have hnot : ¬ Integrable (fun y : ℝ ↦ Real.exp (x * y)) volume := by
    refine TauCeti.MeasureTheory.not_integrable_of_eventually_le_atTop one_pos ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
    exact Real.one_le_exp (mul_nonneg hx.le hy)
  exact hnot hint

/-- **Erratum 1 (divergence of naive `n = 2` Eq. (12)/(16) on `H_1 × H_1`)**: with `+y^2 / 2` in
the exponent, `exp(x * y + y^2 / 2)` is not Lebesgue integrable on `ℝ × ℝ`. -/
theorem not_integrable_naive_twoMatrix_n_two :
    ¬ Integrable (fun p : ℝ × ℝ ↦ Real.exp (p.1 * p.2 + p.2 ^ 2 / 2)) volume := by
  intro hf
  obtain ⟨x, hx, hint⟩ := exists_pos_integrable_slice hf
  have hnot : ¬ Integrable (fun y : ℝ ↦ Real.exp (x * y + y ^ 2 / 2)) volume := by
    refine TauCeti.MeasureTheory.not_integrable_of_eventually_le_atTop one_pos ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
    exact Real.one_le_exp (add_nonneg (mul_nonneg hx.le hy) (by positivity))
  exact hnot hint

/-- **Erratum 1 (sign discrepancy at `N = 1`, `λ = (1)`, `n = 2`)**: on the convergent contour
`(Φ₁, Φ₂) = (x, i y)` with `+Tr(Φ₁ Φ₂) = i x y`, taking `s_2(Φ₂) = -y^2 / 2` produces
`𝔼[x] = 0`, whereas with `+s_2` (`-Φ₂^2 / 2` requires `-Φ₁ Φ₂` or `Φ₁ ↦ i Φ₁`), the Gaussian
coupling `(x, y) ↦ s_1((x + i y)/√2) s_1((x - i y)/√2)` with `-i x y` vs `+i x y` flips sign
on `s_{(1)}`: explicitly, `(1 / √2) * ∫ (x + i y)(-(x - i y))` vs `+1` gives `-1 ≠ +1`. -/
theorem twoMatrix_opposite_sign_counterexample :
    (∫ p : (Fin 1 × Fin 1 → ℝ) × (Fin 1 × Fin 1 → ℝ),
        Matrix.schurPoly 1 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1))
          (ginibreFromHermitianPair 1 p) *
          Matrix.schurPoly 1 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1))
            (-(ginibreFromHermitianPair 1 p)ᴴ)
        ∂((gaussianMatrixMeasure 1).prod (gaussianMatrixMeasure 1))) ≠
      YoungDiagram.diagramRisingFactorial (1 : ℂ)
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) := by
  have hneg : ∀ A : Matrix (Fin 1) (Fin 1) ℂ,
      Matrix.schurPoly 1 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) (-A) =
        - Matrix.schurPoly 1 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) A := by
    intro A
    have hdiag : ∀ M : Matrix (Fin 1) (Fin 1) ℂ,
        Matrix.schurPoly 1 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) M = M 0 0 := by
      intro M
      have h1 := TauCeti.spechtCharValue_indiscrete (1 : ℕ)
      have htr := Matrix.trace_pow_eq_sum_schurPoly 1 1 (by norm_num) M
      have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {Nat.Partition.indiscrete 1} := by
        ext p
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Nat.Partition.ext
        rw [Nat.Partition.indiscrete_parts (by norm_num)]
        have hsum : p.parts.sum = 1 := p.parts_sum
        have hpos : ∀ a ∈ p.parts, 0 < a := fun a ha ↦ p.parts_pos ha
        have hsub : p.parts ⊆ {1} := by
          intro a ha
          have ha_pos : 0 < a := hpos a ha
          have ha_le : a ≤ p.parts.sum := Multiset.single_le_sum (fun x hx ↦ (hpos x hx).le) a ha
          have ha_eq : a = 1 := by omega
          simp [ha_eq]
        have hcard : p.parts.card = 1 := by
          have hpos_card : 0 < p.parts.card := by
            by_contra h0
            have h0' : p.parts = 0 := Multiset.card_eq_zero.mp (by omega)
            rw [h0', Multiset.sum_zero] at hsum; omega
          by_contra hgt
          have h2 : 2 ≤ p.parts.card := by omega
          have hle_sum : p.parts.card • 1 ≤ p.parts.sum :=
            Multiset.card_nsmul_le_sum fun x hx ↦ (hpos x hx : 1 ≤ x)
          rw [smul_eq_mul, mul_one] at hle_sum
          omega
        have h1mem : (1 : ℕ) ∈ p.parts := by
          by_contra hnot
          have h0 : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
            have : a ∈ ({1} : Multiset ℕ) := hsub ha
            simp only [Multiset.mem_singleton] at this
            subst this; exact hnot ha
          rw [h0, Multiset.sum_zero] at hsum; omega
        have herase := Multiset.cons_erase h1mem
        have hc := congrArg Multiset.card herase
        rw [Multiset.card_cons, hcard] at hc
        have hz : p.parts.erase 1 = 0 := Multiset.card_eq_zero.mp (by omega)
        rw [hz, Multiset.cons_zero] at herase
        exact herase.symm
      rw [pow_one, huniv, Finset.sum_singleton, h1, Int.cast_one, one_mul, Matrix.trace,
        Fin.sum_univ_one] at htr
      exact htr.symm
    simp [hdiag]
  simp_rw [hneg, mul_neg, integral_neg]
  have hpos := integral_schurPoly_ginibreFromHermitianPair_same (N := 1) (d := 1)
    (Nat.Partition.indiscrete 1) (Nat.Partition.indiscrete 1)
  simp only [↓reduceIte, Nat.cast_one] at hpos
  rw [hpos]
  have hval : YoungDiagram.diagramRisingFactorial (1 : ℂ)
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) = 1 := by
    let D := YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)
    have hrow0 : D.rowLen 0 = 1 := by
      rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by norm_num),
        Multiset.sort_singleton]
      rfl
    have hrowS : ∀ k : ℕ, D.rowLen (k + 1) = 0 := fun k ↦ by
      rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by norm_num),
        Multiset.sort_singleton]
      rfl
    have hcells : D.cells = {(0, 0)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_singleton, Prod.ext_iff, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_rowLen]
      rcases i with _ | i
      · rw [hrow0]; omega
      · rw [hrowS i]; omega
    rw [YoungDiagram.diagramRisingFactorial_def, hcells, Finset.prod_singleton]
    simp
  rw [hval]
  norm_num

end ErratumOneCounterexamples

end Papers.arxiv_2212_10952

