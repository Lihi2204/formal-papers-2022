module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Böttcher, Mason A. Porter, "Complex
   networks with complex weights", arXiv:2212.06257 (v1), https://arxiv.org/abs/2212.06257, DOI:
   https://doi.org/10.1103/PhysRevE.109.024314. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2212_06257.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Schrödinger–Lohe Dynamics, Kuramoto Reduction, and Quantum Consensus

Formalization of the Schrödinger–Lohe model, its reductions to Kuramoto, DeGroot, and
Sakaguchi–Kuramoto dynamics, and the quantum consensus order parameter from Section II.B–C
(, Eqs. (7)–(11), (13)) and Appendix A (,
Eq. (A1)) of Böttcher and Porter, *Complex networks with complex weights* (`arXiv:2212.06257v1`).

## Main declarations

- `hasDerivAt_normSq_schrodingerLohe`, `schrodingerLohe_normSq_not_conserved_of_unnormalized`:
  `L²` norm conservation along unit-norm Schrödinger–Lohe dynamics (Appendix A, Eq. (A1)) and a
  `K_2` witness showing non-conservation when `‖ψ_i‖² ≠ 1`.
- `weightedSchrodingerLoheHam_isHermitian_iff`: Hermiticity characterization of the weighted
  Schrödinger–Lohe Hamiltonian `(H_q)_i` on loopless networks (Eq. (10)).
- `weightedSchrodingerLoheHam_mulVec_unit`,
  `weightedSchrodingerLoheHam_symm_mulVec_eq_schrodingerLoheField`: action of `-i (H_q)_i` on
  unit-norm states and equivalence with `schrodingerLoheField` for symmetric `A` (Eqs. (7)–(8)).
- `schrodingerLoheField_kuramoto_reduction`: reduction of the 1D unweighted Schrödinger–Lohe model
  to the Kuramoto phase velocity (Eq. (9)).
- `kuramoto_linearization_eq_degrootField`: small-phase linearization of the Kuramoto model at
  `K = N` yielding `degrootField` (Section II.B, line 264).
- `weightedSchrodingerLoheHam_phase_mulVec_re`,
  `weightedSchrodingerLoheHam_sakaguchiKuramoto_literal`, `erratum_eq11_counterexample`,
  `weightedSchrodingerLoheHam_sakaguchiKuramoto_reduction`: exact phase-velocity identity, analysis
  and counterexample for the Eq. (11) sign discrepancy, and repaired Sakaguchi–Kuramoto phase
  reduction (Eqs. (10)–(11)).
- `quantumConsensusOrderSq_eq_inner_re`, `quantumConsensusOrderSq_nonneg`,
  `quantumConsensusOrderSq_le_one`, `quantumConsensusOrderSq_eq_one_iff`,
  `quantumConsensusOrderSq_phase_eq_kuramotoOrderParam_sq`: bounds, synchronization equivalence, and
  identification with `(Dynamics.kuramotoOrderParam N θ)^2` (Eq. (13)).

## Source correspondence

- `cplx-weights.tex`, Section II.B–C (,
  Eqs. (7)–(11), (13), lines 240–318) and Appendix A (, Eq. (A1),
  lines 660–668).

## Formalization Notes

- Section II.B, Eq. (11) (`cplx-weights.tex`, lines 274–279): with the literal phase-lagged
  weights $w_{ij} = (a_{ij} K / (2 N)) e^{-\mathrm{i}\alpha}$ and
  $w_{ji} = (a_{ij} K / (2 N)) e^{\mathrm{i}\alpha}$ in Eq. (10), the phase velocity evaluates to
  $(K / N) \sum_j a_{ij} \sin(\theta_j - \theta_i - \alpha)$ rather than
  $(K / N) \sum_j a_{ij} \sin(\theta_j - \theta_i + \alpha)$ (see
  `weightedSchrodingerLoheHam_sakaguchiKuramoto_literal` and `erratum_eq11_counterexample`).
  Using $w_{ij} = (a_{ij} K / (2 N)) e^{\mathrm{i}\alpha}$ and
  $w_{ji} = (a_{ij} K / (2 N)) e^{-\mathrm{i}\alpha}$ recovers Eq. (11) (see
  `weightedSchrodingerLoheHam_sakaguchiKuramoto_reduction`).
-/

namespace Papers.arxiv_2212_06257

open scoped BigOperators ComplexConjugate Matrix

public section

section SchrodingerLoheConservationAndHermiticity

variable {V : Type*}

private lemma hasDerivAt_complex_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Complex.normSq (f s)) (2 * (star (f t) * f').re) t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : HasDerivAt (fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im)
      (f'.re * (f t).re + (f t).re * f'.re + (f'.im * (f t).im + (f t).im * f'.im)) t :=
    (hre.mul hre).add (him.mul him)
  have hfn : (fun s ↦ Complex.normSq (f s)) =
      fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im := by
    funext s; rw [Complex.normSq_apply]
  rw [hfn]
  convert hsq using 1
  simp [Complex.mul_re]
  ring

/-- Conservation of the `L²` norm `∑ α, |ψ_i(t, α)|²` along unit-norm Schrödinger–Lohe
dynamics. -/
theorem hasDerivAt_normSq_schrodingerLohe [Fintype V] {H : Type*} [Fintype H]
    (A : Matrix V V ℝ) (ψ : ℝ → V → H → ℂ) (i : V) (t : ℝ)
    (hψ : HasDerivAt (fun s ↦ ψ s i) (schrodingerLoheField A (ψ t) i) t)
    (hnorm : ∑ α : H, Complex.normSq (ψ t i α) = 1) :
    HasDerivAt (fun s ↦ ∑ α : H, Complex.normSq (ψ s i α)) 0 t := by
  rw [hasDerivAt_pi] at hψ
  have hsum : HasDerivAt (fun s ↦ ∑ α : H, Complex.normSq (ψ s i α))
      (∑ α : H, 2 * (star (ψ t i α) * schrodingerLoheField A (ψ t) i α).re) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun α _ ↦ hasDerivAt_complex_normSq (hψ α)
  have hnormC : ∑ α : H, star (ψ t i α) * ψ t i α = 1 := by
    have hc : (∑ α : H, ((Complex.normSq (ψ t i α) : ℝ) : ℂ)) = 1 := by exact_mod_cast hnorm
    rw [← hc]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  have hzero : ∑ α : H, 2 * (star (ψ t i α) * schrodingerLoheField A (ψ t) i α).re = 0 := by
    rw [← Finset.mul_sum]
    have hre : (∑ α : H, star (ψ t i α) * schrodingerLoheField A (ψ t) i α).re = 0 := by
      have hexp :
          ∑ α : H, star (ψ t i α) * schrodingerLoheField A (ψ t) i α =
            ∑ j : V, (A i j : ℂ) *
              ((∑ α : H, star (ψ t i α) * ψ t j α) -
                (∑ α : H, star (ψ t j α) * ψ t i α)) := by
        simp only [schrodingerLoheField_def, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc
          ∑ α : H, star (ψ t i α) * ((A i j : ℂ) *
              (ψ t j α - (∑ β : H, star (ψ t j β) * ψ t i β) * ψ t i α))
            = ∑ α : H, ((A i j : ℂ) * (star (ψ t i α) * ψ t j α) -
                (A i j : ℂ) * ((∑ β : H, star (ψ t j β) * ψ t i β) *
                  (star (ψ t i α) * ψ t i α))) := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_; ring
          _ = (A i j : ℂ) * ((∑ α : H, star (ψ t i α) * ψ t j α) -
                (∑ β : H, star (ψ t j β) * ψ t i β) *
                  (∑ α : H, star (ψ t i α) * ψ t i α)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
                ← mul_sub]
          _ = (A i j : ℂ) *
                ((∑ α : H, star (ψ t i α) * ψ t j α) -
                  (∑ α : H, star (ψ t j α) * ψ t i α)) := by rw [hnormC, mul_one]
      rw [hexp, Complex.re_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hconj : star (∑ α : H, star (ψ t i α) * ψ t j α) =
          ∑ α : H, star (ψ t j α) * ψ t i α := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [star_mul, star_star, mul_comm]
      rw [← hconj, Complex.re_ofReal_mul]
      simp [Complex.sub_re]
    rw [← Complex.re_sum, hre, mul_zero]
  rwa [hzero] at hsum

/-- For unnormalized states `‖ψ_i‖² ≠ 1`, the unweighted Schrödinger–Lohe vector field
(Section II.B / Appendix A Eq. (A1)) need not preserve `‖ψ_i‖²`: on `K_2` with `ψ_0 = 2`,
`ψ_1 = 1` (`‖ψ_0‖² = 4 ≠ 1`), the derivative of `‖ψ_0‖²` along a state trajectory with initial
velocity `schrodingerLoheField A ψ₀ 0` is `-12 ≠ 0`. -/
theorem schrodingerLohe_normSq_not_conserved_of_unnormalized :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    let ψ₀ : Fin 2 → Unit → ℂ := fun i _ ↦ if i = 0 then 2 else 1
    let ψ : ℝ → Fin 2 → Unit → ℂ := fun t i α ↦
      ψ₀ i α + (t : ℂ) • schrodingerLoheField A ψ₀ i α
    HasDerivAt (fun s ↦ ψ s 0) (schrodingerLoheField A (ψ 0) 0) 0 ∧
      HasDerivAt (fun s ↦ ∑ α : Unit, Complex.normSq (ψ s 0 α)) (-12) 0 ∧
      (-12 : ℝ) ≠ 0 := by
  intro A ψ₀ ψ
  have hfield : schrodingerLoheField A ψ₀ 0 () = -3 := by
    rw [schrodingerLoheField_def, Fin.sum_univ_two]
    simp [A, ψ₀]; norm_num
  have hd_u : HasDerivAt (fun s ↦ ψ s 0 ()) (schrodingerLoheField A ψ₀ 0 ()) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const
      (schrodingerLoheField A ψ₀ 0 ())).const_add (ψ₀ 0 ())
    simpa [ψ, Complex.real_smul] using h1
  have hψ0 : ψ 0 = ψ₀ := by ext i α; simp [ψ]
  have hd_pi : HasDerivAt (fun s ↦ ψ s 0) (schrodingerLoheField A (ψ 0) 0) 0 := by
    rw [hasDerivAt_pi, hψ0]
    intro _
    exact hd_u
  have hnorm : HasDerivAt (fun s ↦ ∑ α : Unit, Complex.normSq (ψ s 0 α)) (-12) 0 := by
    have hd := hasDerivAt_complex_normSq hd_u
    have heq : 2 * (star (ψ 0 0 ()) * schrodingerLoheField A ψ₀ 0 ()).re = (-12 : ℝ) := by
      simp [ψ, ψ₀, hfield]; norm_num
    rw [heq] at hd
    simpa [Fintype.sum_unique] using hd
  exact ⟨hd_pi, hnorm, by norm_num⟩

/-- On a loopless network (`HasZeroDiagonal W`) with nonempty internal Hilbert space `H`, the
weighted Schrödinger–Lohe Hamiltonian `(H_q)_i` is Hermitian for every state configuration if and
only if `W` is Hermitian. -/
theorem weightedSchrodingerLoheHam_isHermitian_iff [Fintype V]
    {H : Type*} [Nonempty H] {W : Matrix V V ℂ} (hdiag : HasZeroDiagonal W) :
    (∀ (ψ : V → H → ℂ) (i : V), (weightedSchrodingerLoheHam W ψ i).IsHermitian) ↔
      W.IsHermitian := by
  classical
  constructor
  · intro hHerm; ext i j; rw [Matrix.conjTranspose_apply]
    by_cases hij : i = j
    · subst hij; rw [(hasZeroDiagonal_def W).mp hdiag i, star_zero]
    · let α₀ : H := Classical.arbitrary H
      let ψ₁ : V → H → ℂ := fun k α ↦ if (k = i ∨ k = j) ∧ α = α₀ then 1 else 0
      let ψ₂ : V → H → ℂ := fun k α ↦
        if α = α₀ then (if k = i then 1 else if k = j then Complex.I else 0) else 0
      have h1 := Matrix.IsHermitian.apply (hHerm ψ₁ i) α₀ α₀
      have h2 := Matrix.IsHermitian.apply (hHerm ψ₂ i) α₀ α₀
      have hval1 : weightedSchrodingerLoheHam W ψ₁ i α₀ α₀ = Complex.I * (W j i - W i j) := by
        rw [weightedSchrodingerLoheHam_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : ∑ k ∈ Finset.univ.erase j,
            (W k i • Matrix.vecMulVec (ψ₁ k) (star (ψ₁ i)) -
              W i k • Matrix.vecMulVec (ψ₁ i) (star (ψ₁ k))) α₀ α₀ = 0 := by
          rw [Finset.sum_eq_single i]
          · simp [Matrix.vecMulVec_apply, Pi.star_apply, ψ₁]
          · intro k hk hki
            simp [Matrix.vecMulVec_apply, Pi.star_apply, ψ₁, hki, (Finset.mem_erase.mp hk).1]
          · intro hi; exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hi
        rw [hrest, add_zero]
        simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          ψ₁, Ne.symm hij]
      have hval2 : weightedSchrodingerLoheHam W ψ₂ i α₀ α₀ = -(W j i + W i j) := by
        rw [weightedSchrodingerLoheHam_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : ∑ k ∈ Finset.univ.erase j,
            (W k i • Matrix.vecMulVec (ψ₂ k) (star (ψ₂ i)) -
              W i k • Matrix.vecMulVec (ψ₂ i) (star (ψ₂ k))) α₀ α₀ = 0 := by
          rw [Finset.sum_eq_single i]
          · simp [Matrix.vecMulVec_apply, Pi.star_apply, ψ₂]
          · intro k hk hki
            simp [Matrix.vecMulVec_apply, Pi.star_apply, ψ₂, hki, (Finset.mem_erase.mp hk).1]
          · intro hi; exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hi
        rw [hrest, add_zero]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          smul_eq_mul, ψ₂, ↓reduceIte, Ne.symm hij, star_one, mul_one, one_mul,
          Complex.star_def, Complex.conj_I]
        ring_nf; simp [Complex.I_sq]; ring
      rw [hval1] at h1; rw [hval2] at h2
      have hdiff : W j i - W i j = -(star (W j i) - star (W i j)) := by
        have h1' := congrArg (fun z ↦ -Complex.I * z) h1; dsimp at h1'
        have hl : -Complex.I * (Complex.I * (W j i - W i j)) = W j i - W i j := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        have hr : -Complex.I * ((starRingEnd ℂ) (Complex.I * (W j i - W i j))) =
            -(star (W j i) - star (W i j)) := by
          rw [map_mul, Complex.conj_I, map_sub, ← mul_assoc, neg_mul_neg, Complex.I_mul_I,
            neg_one_mul]
          rfl
        rw [hl, hr] at h1'; exact h1'.symm
      have hsum : W j i + W i j = star (W j i) + star (W i j) := by
        have h2' := congrArg Neg.neg h2; dsimp at h2'
        rw [map_neg, map_add, neg_neg, neg_neg] at h2'; exact h2'.symm
      have h2eq : (2 : ℂ) * star (W j i) = (2 : ℂ) * W i j := by
        calc
          (2 : ℂ) * star (W j i) =
              (star (W j i) - star (W i j)) + (star (W j i) + star (W i j)) := by ring
          _ = -(W j i - W i j) + (W j i + W i j) := by rw [hdiff, hsum]; ring
          _ = (2 : ℂ) * W i j := by ring
      exact mul_left_cancel₀ (two_ne_zero (α := ℂ)) h2eq
  · intro hW ψ i; ext α β
    rw [Matrix.conjTranspose_apply, weightedSchrodingerLoheHam_def, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply, smul_eq_mul, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_I, map_sum, mul_comm _ (-Complex.I),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
      Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.star_apply,
      Pi.star_apply, Pi.star_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_sub, map_mul, map_mul, map_mul, map_mul]
    have hij : (starRingEnd ℂ) (W i j) = W j i := Matrix.IsHermitian.apply hW j i
    have hji : (starRingEnd ℂ) (W j i) = W i j := Matrix.IsHermitian.apply hW i j
    rw [hij, hji]
    simp only [starRingEnd_apply, star_star]
    ring

/-- Action of `-i (H_q)_i` on a unit-norm state `|ψ_i⟩` (`∑ α, |ψ_i(α)|² = 1`). -/
theorem weightedSchrodingerLoheHam_mulVec_unit [Fintype V] {H : Type*} [Fintype H]
    (W : Matrix V V ℂ) (ψ : V → H → ℂ) (i : V)
    (hnorm : ∑ α : H, Complex.normSq (ψ i α) = 1) :
    -Complex.I • (weightedSchrodingerLoheHam W ψ i *ᵥ ψ i) =
      ∑ j : V, (W j i • ψ j - W i j • ((∑ α : H, star (ψ j α) * ψ i α) • ψ i)) := by
  have hnormC : ∑ β : H, star (ψ i β) * ψ i β = 1 := by
    have hc : (∑ β : H, ((Complex.normSq (ψ i β) : ℝ) : ℂ)) = 1 := by exact_mod_cast hnorm
    rw [← hc]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ext α
  rw [Pi.smul_apply, weightedSchrodingerLoheHam_def, Matrix.mulVec, dotProduct,
    Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ β : H,
      (Complex.I • ∑ j : V,
        (W j i • Matrix.vecMulVec (ψ j) (star (ψ i)) -
          W i j • Matrix.vecMulVec (ψ i) (star (ψ j)))) α β * ψ i β =
      Complex.I * ∑ j : V,
        (W j i * (ψ j α * star (ψ i β)) * ψ i β - W i j * (ψ i α * star (ψ j β)) * ψ i β) := by
    intro β
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Pi.star_apply, smul_eq_mul, smul_eq_mul, sub_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : ∑ β : H, W j i * (ψ j α * star (ψ i β)) * ψ i β = W j i * ψ j α := by
    calc
      ∑ β : H, W j i * (ψ j α * star (ψ i β)) * ψ i β
        = W j i * ψ j α * ∑ β : H, star (ψ i β) * ψ i β := by
          rw [Finset.mul_sum (s := Finset.univ)]
          exact Finset.sum_congr rfl fun β _ ↦ by ring
      _ = W j i * ψ j α := by rw [hnormC, mul_one]
  have h2 : ∑ β : H, W i j * (ψ i α * star (ψ j β)) * ψ i β =
      W i j * ((∑ β : H, star (ψ j β) * ψ i β) * ψ i α) := by
    rw [mul_comm (∑ β : H, star (ψ j β) * ψ i β) (ψ i α), ← mul_assoc,
      Finset.mul_sum (s := Finset.univ)]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [h1, h2]

/-- For a symmetric real adjacency matrix `A` and unit-norm state `ψ_i`, the Schrödinger equation
term `-i (H_q)_i |ψ_i⟩` for `W = A.map Complex.ofReal` equals `schrodingerLoheField A ψ i`. -/
theorem weightedSchrodingerLoheHam_symm_mulVec_eq_schrodingerLoheField
    [Fintype V] {H : Type*} [Fintype H]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (ψ : V → H → ℂ) (i : V)
    (hnorm : ∑ α : H, Complex.normSq (ψ i α) = 1) :
    -Complex.I • (weightedSchrodingerLoheHam (A.map Complex.ofReal) ψ i *ᵥ ψ i) =
      schrodingerLoheField A ψ i := by
  rw [weightedSchrodingerLoheHam_mulVec_unit (A.map Complex.ofReal) ψ i hnorm,
    schrodingerLoheField_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsymm : A j i = A i j := (hA.apply j i).symm
  simp only [Matrix.map_apply, hsymm, smul_sub]

end SchrodingerLoheConservationAndHermiticity

section KuramotoAndSakaguchiKuramoto

variable {V : Type*}

/-- Reduction of the unweighted 1D Schrödinger–Lohe model with rescaled weights `a_{ij} K / (2 N)`
to the Kuramoto phase velocity `(K / N) ∑ j, a_{ij} sin(θ_j - θ_i)`. -/
theorem schrodingerLoheField_kuramoto_reduction [Fintype V]
    (A : Matrix V V ℝ) (K : ℝ) (θ : V → ℝ) (i : V) :
    let ψ : V → Unit → ℂ := fun k _ ↦ Complex.exp (-Complex.I * (θ k : ℂ))
    let A' : Matrix V V ℝ := fun u v ↦ (A u v * K) / (2 * (Fintype.card V : ℝ))
    (Complex.I * Complex.exp (Complex.I * (θ i : ℂ)) * schrodingerLoheField A' ψ i ()).re =
      (K / (Fintype.card V : ℝ)) * ∑ j : V, A i j * Real.sin (θ j - θ i) := by
  intro ψ A'
  rw [schrodingerLoheField_def, Finset.sum_apply, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Fintype.univ_punit,
    Finset.sum_singleton]
  change (Complex.I * Complex.exp (Complex.I * (θ i : ℂ)) *
      (((A i j * K / (2 * (Fintype.card V : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (θ j : ℂ)) -
          star (Complex.exp (-Complex.I * (θ j : ℂ))) *
            Complex.exp (-Complex.I * (θ i : ℂ)) *
            Complex.exp (-Complex.I * (θ i : ℂ))))).re =
    K / (Fintype.card V : ℝ) * (A i j * Real.sin (θ j - θ i))
  have hstar : star (Complex.exp (-Complex.I * (θ j : ℂ))) =
      Complex.exp (Complex.I * (θ j : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  rw [hstar]
  have halg :
      Complex.I * Complex.exp (Complex.I * (θ i : ℂ)) *
        (((A i j * K / (2 * (Fintype.card V : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (θ j : ℂ)) -
            Complex.exp (Complex.I * (θ j : ℂ)) * Complex.exp (-Complex.I * (θ i : ℂ)) *
              Complex.exp (-Complex.I * (θ i : ℂ)))) =
      (((A i j * K) / (2 * (Fintype.card V : ℝ)) : ℝ) : ℂ) *
        (Complex.I * (Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I))) := by
    have he1 : Complex.exp (Complex.I * (θ i : ℂ)) * Complex.exp (-Complex.I * (θ j : ℂ)) =
        Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * (θ i : ℂ)) *
        (Complex.exp (Complex.I * (θ j : ℂ)) * Complex.exp (-Complex.I * (θ i : ℂ)) *
          Complex.exp (-Complex.I * (θ i : ℂ))) =
        Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc
      Complex.I * Complex.exp (Complex.I * (θ i : ℂ)) *
          (((A i j * K / (2 * (Fintype.card V : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (θ j : ℂ)) -
              Complex.exp (Complex.I * (θ j : ℂ)) * Complex.exp (-Complex.I * (θ i : ℂ)) *
                Complex.exp (-Complex.I * (θ i : ℂ))))
        = (((A i j * K) / (2 * (Fintype.card V : ℝ)) : ℝ) : ℂ) *
            (Complex.I * (Complex.exp (Complex.I * (θ i : ℂ)) *
              Complex.exp (-Complex.I * (θ j : ℂ)) -
              Complex.exp (Complex.I * (θ i : ℂ)) *
                (Complex.exp (Complex.I * (θ j : ℂ)) * Complex.exp (-Complex.I * (θ i : ℂ)) *
                  Complex.exp (-Complex.I * (θ i : ℂ))))) := by ring
      _ = (((A i j * K) / (2 * (Fintype.card V : ℝ)) : ℝ) : ℂ) *
            (Complex.I * (Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I))) := by rw [he1, he2]
  rw [halg, Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (θ i - θ j) = Real.cos (θ j - θ i) := by rw [← Real.cos_neg, neg_sub]
  have hsin : Real.sin (θ i - θ j) = -Real.sin (θ j - θ i) := by rw [← Real.sin_neg, neg_sub]
  simp only [Complex.I_mul, Complex.sub_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im,
    hcos, hsin]
  ring

/-- Small-phase linearization of the Kuramoto vector field at `K = N`: the derivative at `ε = 0`
of `ε ↦ (K / N) * ∑ j, A i j * sin(ε * x_j - ε * x_i)` equals `degrootField A x i`. -/
theorem kuramoto_linearization_eq_degrootField [Fintype V]
    (hV : 0 < Fintype.card V) (A : Matrix V V ℝ) (x : V → ℝ)
    (K : ℝ) (hK : K = (Fintype.card V : ℝ)) (i : V) :
    HasDerivAt
      (fun ε : ℝ ↦
        (K / (Fintype.card V : ℝ)) * ∑ j : V, A i j * Real.sin (ε * x j - ε * x i))
      (degrootField A x i) 0 := by
  have hterm : ∀ j : V,
      HasDerivAt (fun ε : ℝ ↦ A i j * Real.sin (ε * x j - ε * x i)) (A i j * (x j - x i)) 0 := by
    intro j
    have hdiff : HasDerivAt (fun ε : ℝ ↦ ε * x j - ε * x i) (x j - x i) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ ε * x j) (1 * x j) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (x j)
      have h2 : HasDerivAt (fun ε : ℝ ↦ ε * x i) (1 * x i) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (x i)
      simpa only [one_mul] using h1.fun_sub h2
    have hsin : HasDerivAt (fun ε : ℝ ↦ Real.sin (ε * x j - ε * x i)) (x j - x i) 0 := by
      simpa only [zero_mul, sub_self, Real.cos_zero, one_mul] using hdiff.sin
    exact hsin.const_mul (A i j)
  have hsum :
      HasDerivAt (fun ε : ℝ ↦ ∑ j : V, A i j * Real.sin (ε * x j - ε * x i))
        (degrootField A x i) 0 := by
    rw [degrootField_def]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  have hNne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr hV).ne'
  have hscale : K / (Fintype.card V : ℝ) * degrootField A x i = degrootField A x i := by
    rw [hK, div_self hNne, one_mul]
  simpa only [hscale] using hsum.const_mul (K / (Fintype.card V : ℝ))

/-- Exact phase-velocity formula for the weighted 1D Schrödinger–Lohe Hamiltonian on phase states
`ψ_k = exp(-i θ_k)`: the real projection `Re(e^{i θ_i} ((H_q)_i ψ_i))` expands as
`∑ j, Re(i (w_{ji} e^{i (θ_i - θ_j)} - w_{ij} e^{i (θ_j - θ_i)}))`. -/
theorem weightedSchrodingerLoheHam_phase_mulVec_re [Fintype V]
    (W : Matrix V V ℂ) (θ : V → ℝ) (i : V) :
    let ψ : V → Unit → ℂ := fun k _ ↦ Complex.exp (-Complex.I * (θ k : ℂ))
    (Complex.exp (Complex.I * (θ i : ℂ)) *
        (weightedSchrodingerLoheHam W ψ i *ᵥ ψ i) ()).re =
      ∑ j : V,
        (Complex.I *
          (W j i * Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) -
            W i j * Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)))).re := by
  intro ψ
  rw [weightedSchrodingerLoheHam_def, Matrix.mulVec, dotProduct, Fintype.univ_punit,
    Finset.sum_singleton, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hfactor :
      Complex.exp (Complex.I * (θ i : ℂ)) *
        ((Complex.I * ∑ j : V,
          (W j i • Matrix.vecMulVec (ψ j) (star (ψ i)) -
            W i j • Matrix.vecMulVec (ψ i) (star (ψ j))) () ()) *
        ψ i ()) =
      ∑ j : V, Complex.I * (Complex.exp (Complex.I * (θ i : ℂ)) *
        (W j i • Matrix.vecMulVec (ψ j) (star (ψ i)) -
          W i j • Matrix.vecMulVec (ψ i) (star (ψ j))) () () * ψ i ()) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hfactor, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Pi.star_apply, smul_eq_mul, smul_eq_mul]
  have hstar_i : star (ψ i ()) = Complex.exp (Complex.I * (θ i : ℂ)) := by
    dsimp only [ψ]
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have hstar_j : star (ψ j ()) = Complex.exp (Complex.I * (θ j : ℂ)) := by
    dsimp only [ψ]
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  rw [hstar_i, hstar_j]
  dsimp only [ψ]
  have he1 : Complex.exp (Complex.I * (θ i : ℂ)) *
      (Complex.exp (-Complex.I * (θ j : ℂ)) * Complex.exp (Complex.I * (θ i : ℂ))) *
      Complex.exp (-Complex.I * (θ i : ℂ)) =
      Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have he2 : Complex.exp (Complex.I * (θ i : ℂ)) *
      (Complex.exp (-Complex.I * (θ i : ℂ)) * Complex.exp (Complex.I * (θ j : ℂ))) *
      Complex.exp (-Complex.I * (θ i : ℂ)) =
      Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  congr 2
  calc
    Complex.exp (Complex.I * (θ i : ℂ)) *
        (W j i * (Complex.exp (-Complex.I * (θ j : ℂ)) * Complex.exp (Complex.I * (θ i : ℂ))) -
          W i j * (Complex.exp (-Complex.I * (θ i : ℂ)) * Complex.exp (Complex.I * (θ j : ℂ)))) *
        Complex.exp (-Complex.I * (θ i : ℂ))
      = W j i * (Complex.exp (Complex.I * (θ i : ℂ)) *
          (Complex.exp (-Complex.I * (θ j : ℂ)) * Complex.exp (Complex.I * (θ i : ℂ))) *
          Complex.exp (-Complex.I * (θ i : ℂ))) -
        W i j * (Complex.exp (Complex.I * (θ i : ℂ)) *
          (Complex.exp (-Complex.I * (θ i : ℂ)) * Complex.exp (Complex.I * (θ j : ℂ))) *
          Complex.exp (-Complex.I * (θ i : ℂ))) := by ring
    _ = W j i * Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) -
        W i j * Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by rw [he1, he2]

/-- Repaired reduction of the weighted 1D Schrödinger–Lohe Hamiltonian with phase-lagged Hermitian
weights `w_{ij} = (a_{ij} K / (2 N)) e^{i α}` and `w_{ji} = (a_{ij} K / (2 N)) e^{-i α}` to the
Sakaguchi–Kuramoto phase velocity `(K / N) ∑ j, a_{ij} sin(θ_j - θ_i + α)`. -/
theorem weightedSchrodingerLoheHam_sakaguchiKuramoto_reduction [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (K α : ℝ) (θ : V → ℝ) (i : V)
    (hW : ∀ j : V,
      W i j = ((A i j : ℂ) * (K : ℂ) / (2 * (Fintype.card V : ℝ))) *
        Complex.exp (Complex.I * (α : ℂ)) ∧
      W j i = ((A i j : ℂ) * (K : ℂ) / (2 * (Fintype.card V : ℝ))) *
        Complex.exp (-Complex.I * (α : ℂ))) :
    let ψ : V → Unit → ℂ := fun k _ ↦ Complex.exp (-Complex.I * (θ k : ℂ))
    (Complex.exp (Complex.I * (θ i : ℂ)) *
        (weightedSchrodingerLoheHam W ψ i *ᵥ ψ i) ()).re =
      (K / (Fintype.card V : ℝ)) * ∑ j : V, A i j * Real.sin (θ j - θ i + α) := by
  intro ψ
  rw [weightedSchrodingerLoheHam_phase_mulVec_re, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hW j).1, (hW j).2]
  have he1 : Complex.exp (-Complex.I * (α : ℂ)) *
      Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) =
      Complex.exp (((-(θ j - θ i + α) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp (Complex.I * (α : ℂ)) *
      Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) =
      Complex.exp (((θ j - θ i + α : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have halg :
      Complex.I *
        (((A i j : ℂ) * (K : ℂ) / (2 * (Fintype.card V : ℝ))) *
            Complex.exp (-Complex.I * (α : ℂ)) *
            Complex.exp (Complex.I * ((θ i - θ j : ℝ) : ℂ)) -
          ((A i j : ℂ) * (K : ℂ) / (2 * (Fintype.card V : ℝ))) *
            Complex.exp (Complex.I * (α : ℂ)) *
            Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ))) =
      (((A i j * K) / (2 * (Fintype.card V : ℝ)) : ℝ) : ℂ) *
        (Complex.I * (Complex.exp (((-(θ j - θ i + α) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((θ j - θ i + α : ℝ) : ℂ) * Complex.I))) := by
    rw [mul_assoc _ (Complex.exp (-Complex.I * (α : ℂ))), he1,
      mul_assoc _ (Complex.exp (Complex.I * (α : ℂ))), he2]
    push_cast; ring
  rw [halg, Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  simp only [Complex.I_mul, Complex.sub_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im]
  ring

/-- Under the literal weights `w_{ij} = (a_{ij} K / (2 N)) e^{-i α}` and
`w_{ji} = (a_{ij} K / (2 N)) e^{i α}`, the weighted 1D Schrödinger–Lohe Hamiltonian yields the
opposite phase lag `-α`, i.e. `(K / N) ∑ j, a_{ij} sin(θ_j - θ_i - α)`. -/
theorem weightedSchrodingerLoheHam_sakaguchiKuramoto_literal [Fintype V]
    (A : Matrix V V ℝ) (W : Matrix V V ℂ) (K α : ℝ) (θ : V → ℝ) (i : V)
    (hW : ∀ j : V,
      W i j = ((A i j : ℂ) * (K : ℂ) / (2 * (Fintype.card V : ℝ))) *
        Complex.exp (-Complex.I * (α : ℂ)) ∧
      W j i = ((A i j : ℂ) * (K : ℂ) / (2 * (Fintype.card V : ℝ))) *
        Complex.exp (Complex.I * (α : ℂ))) :
    let ψ : V → Unit → ℂ := fun k _ ↦ Complex.exp (-Complex.I * (θ k : ℂ))
    (Complex.exp (Complex.I * (θ i : ℂ)) *
        (weightedSchrodingerLoheHam W ψ i *ᵥ ψ i) ()).re =
      (K / (Fintype.card V : ℝ)) * ∑ j : V, A i j * Real.sin (θ j - θ i - α) := by
  have hW' : ∀ j : V,
      W i j = ((A i j : ℂ) * (K : ℂ) / (2 * (Fintype.card V : ℝ))) *
        Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) ∧
      W j i = ((A i j : ℂ) * (K : ℂ) / (2 * (Fintype.card V : ℝ))) *
        Complex.exp (-Complex.I * ((-α : ℝ) : ℂ)) := by
    intro j
    rcases hW j with ⟨hij, hji⟩
    refine ⟨?_, ?_⟩
    · rw [hij]; congr 2; push_cast; ring
    · rw [hji]; congr 2; push_cast; ring
  simpa only [sub_eq_add_neg] using
    weightedSchrodingerLoheHam_sakaguchiKuramoto_reduction A W K (-α) θ i hW'

/-- Explicit two-node counterexample demonstrating the Sakaguchi–Kuramoto sign discrepancy:
with `A = ![![0, 1], ![1, 0]]`, `K = 2`, `α = π / 2`, `θ = fun _ ↦ 0`, and the literal Hermitian
weights `w_{01} = (1 / 2) e^{-i π / 2}`, `w_{10} = (1 / 2) e^{i π / 2}`, the phase velocity from
the weighted Schrödinger–Lohe Hamiltonian evaluates to `-1`, whereas `(K / N) ∑ j, a_{0j}
sin(θ_j - θ_0 + α)` evaluates to `+1`. -/
theorem erratum_eq11_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let K : ℝ := 2
    let α : ℝ := Real.pi / 2
    let θ : Fin 2 → ℝ := fun _ ↦ 0
    let ψ : Fin 2 → Unit → ℂ := fun k _ ↦ Complex.exp (-Complex.I * (θ k : ℂ))
    let W : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = j then 0
        else if i = 0 then (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ))
        else (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ))
    A.IsSymm ∧
    HasZeroDiagonal W ∧
    W.IsHermitian ∧
    |α| ≤ Real.pi / 2 ∧
    (∀ j : Fin 2,
      W 0 j = ((A 0 j : ℂ) * (K : ℂ) / (2 * (Fintype.card (Fin 2) : ℝ))) *
        Complex.exp (-Complex.I * (α : ℂ)) ∧
      W j 0 = ((A 0 j : ℂ) * (K : ℂ) / (2 * (Fintype.card (Fin 2) : ℝ))) *
        Complex.exp (Complex.I * (α : ℂ))) ∧
    (Complex.exp (Complex.I * (θ 0 : ℂ)) *
        (weightedSchrodingerLoheHam W ψ 0 *ᵥ ψ 0) ()).re = -1 ∧
    (K / (Fintype.card (Fin 2) : ℝ)) * ∑ j : Fin 2, A 0 j * Real.sin (θ j - θ 0 + α) = 1 ∧
    (Complex.exp (Complex.I * (θ 0 : ℂ)) *
        (weightedSchrodingerLoheHam W ψ 0 *ᵥ ψ 0) ()).re ≠
      (K / (Fintype.card (Fin 2) : ℝ)) * ∑ j : Fin 2, A 0 j * Real.sin (θ j - θ 0 + α) := by
  intro A K α θ ψ W
  have hAsymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdiag : HasZeroDiagonal W := by
    rw [hasZeroDiagonal_def]
    intro i; simp [W]
  have hWherm : W.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.conjTranspose_apply, ← Complex.exp_conj]
  have hα : |α| ≤ Real.pi / 2 := by
    rw [abs_of_nonneg (by positivity)]
  have hWlit : ∀ j : Fin 2,
      W 0 j = ((A 0 j : ℂ) * (K : ℂ) / (2 * (Fintype.card (Fin 2) : ℝ))) *
        Complex.exp (-Complex.I * (α : ℂ)) ∧
      W j 0 = ((A 0 j : ℂ) * (K : ℂ) / (2 * (Fintype.card (Fin 2) : ℝ))) *
        Complex.exp (Complex.I * (α : ℂ)) := by
    intro j
    fin_cases j
    · simp [W, A]
    · simp only [W, A, K, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
        Fintype.card_fin, Nat.cast_ofNat]
      norm_num
  have hlhs :
      (Complex.exp (Complex.I * (θ 0 : ℂ)) *
          (weightedSchrodingerLoheHam W ψ 0 *ᵥ ψ 0) ()).re = -1 := by
    rw [weightedSchrodingerLoheHam_sakaguchiKuramoto_literal A W K α θ 0 hWlit]
    simp [A, K, α, θ, Fin.sum_univ_two]
  have hrhs :
      (K / (Fintype.card (Fin 2) : ℝ)) *
          ∑ j : Fin 2, A 0 j * Real.sin (θ j - θ 0 + α) = 1 := by
    simp [A, K, α, θ, Fin.sum_univ_two]
  have hne :
      (Complex.exp (Complex.I * (θ 0 : ℂ)) *
          (weightedSchrodingerLoheHam W ψ 0 *ᵥ ψ 0) ()).re ≠
        (K / (Fintype.card (Fin 2) : ℝ)) *
          ∑ j : Fin 2, A 0 j * Real.sin (θ j - θ 0 + α) := by
    rw [hlhs, hrhs]
    norm_num
  exact ⟨hAsymm, hdiag, hWherm, hα, hWlit, hlhs, hrhs, hne⟩

end KuramotoAndSakaguchiKuramoto

section QuantumConsensusOrder

variable {V : Type*}

/-- Inner-product expansion `r_q²(ψ) = N⁻² ∑_{i,j} Re⟨ψ_i | ψ_j⟩` for normalized states. -/
theorem quantumConsensusOrderSq_eq_inner_re [Fintype V] {H : Type*} [Fintype H]
    (hV : 0 < Fintype.card V) {ψ : V → H → ℂ}
    (hnorm : ∀ i : V, ∑ α : H, Complex.normSq (ψ i α) = 1) :
    quantumConsensusOrderSq ψ =
      (1 / (Fintype.card V : ℝ) ^ 2) *
        ∑ i : V, ∑ j : V, (∑ α : H, star (ψ i α) * ψ j α).re := by
  rw [quantumConsensusOrderSq_def]
  set N : ℝ := (Fintype.card V : ℝ)
  have hNne : N ≠ 0 := (Nat.cast_pos.mpr hV).ne'
  have hpair : ∀ i j : V,
      ∑ α : H, Complex.normSq (ψ i α - ψ j α) =
        2 - 2 * (∑ α : H, star (ψ i α) * ψ j α).re := by
    intro i j
    have hterm : ∀ α : H, Complex.normSq (ψ i α - ψ j α) =
        Complex.normSq (ψ i α) + Complex.normSq (ψ j α) - 2 * (star (ψ i α) * ψ j α).re := by
      intro α
      have hc : ((Complex.normSq (ψ i α - ψ j α) : ℝ) : ℂ) =
          ((Complex.normSq (ψ i α) : ℝ) : ℂ) + ((Complex.normSq (ψ j α) : ℝ) : ℂ) -
            (star (ψ i α) * ψ j α + star (ψ j α) * ψ i α) := by
        simp only [Complex.normSq_eq_conj_mul_self, starRingEnd_apply, star_sub]; ring
      have hre := congrArg Complex.re hc
      simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re] at hre
      have hconj : (star (ψ j α) * ψ i α).re = (star (ψ i α) * ψ j α).re := by
        have hs : star (star (ψ i α) * ψ j α) = star (ψ j α) * ψ i α := by
          rw [star_mul, star_star, mul_comm]
        rw [← hs, Complex.star_def, Complex.conj_re]
      linarith
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hnorm i, hnorm j,
      ← Finset.mul_sum, Complex.re_sum]
    ring
  simp_rw [hpair, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  change 1 - 1 / (2 * N ^ 2) *
      (N * (N * 2) - 2 * ∑ i : V, ∑ j : V, (∑ α : H, star (ψ i α) * ψ j α).re) =
    1 / N ^ 2 * ∑ i : V, ∑ j : V, (∑ α : H, star (ψ i α) * ψ j α).re
  field_simp [hNne]; ring

/-- The squared quantum consensus order parameter `r_q²(ψ)` is nonnegative for normalized
states. -/
theorem quantumConsensusOrderSq_nonneg [Fintype V] {H : Type*} [Fintype H]
    (hV : 0 < Fintype.card V) {ψ : V → H → ℂ}
    (hnorm : ∀ i : V, ∑ α : H, Complex.normSq (ψ i α) = 1) :
    0 ≤ quantumConsensusOrderSq ψ := by
  rw [quantumConsensusOrderSq_eq_inner_re hV hnorm]
  have hsum :
      ∑ i : V, ∑ j : V, (∑ α : H, star (ψ i α) * ψ j α).re =
        ∑ α : H, Complex.normSq (∑ i : V, ψ i α) := by
    rw [Finset.sum_comm]
    have hswap : ∀ j : V,
        ∑ i : V, (∑ α : H, star (ψ i α) * ψ j α).re =
          ∑ α : H, ∑ i : V, (star (ψ i α) * ψ j α).re := fun j ↦ by
      simp_rw [Complex.re_sum]; exact Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    have hc : ((Complex.normSq (∑ i : V, ψ i α) : ℝ) : ℂ) =
        ∑ i : V, ∑ j : V, star (ψ i α) * ψ j α := by
      rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply, star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    exact hre.symm
  rw [hsum]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

/-- The squared quantum consensus order parameter satisfies `r_q²(ψ) ≤ 1`. -/
theorem quantumConsensusOrderSq_le_one [Fintype V] {H : Type*} [Fintype H]
    (ψ : V → H → ℂ) :
    quantumConsensusOrderSq ψ ≤ 1 := by
  rw [quantumConsensusOrderSq_def]
  set N : ℝ := (Fintype.card V : ℝ)
  have hsum : 0 ≤ ∑ i : V, ∑ j : V, ∑ α : H, Complex.normSq (ψ i α - ψ j α) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hnonneg : 0 ≤ (1 / (2 * N ^ 2)) *
      ∑ i : V, ∑ j : V, ∑ α : H, Complex.normSq (ψ i α - ψ j α) := by positivity
  linarith

/-- On a nonempty network, `r_q²(ψ) = 1` if and only if all node states coincide:
`ψ_i = ψ_j` for all `i, j`. -/
theorem quantumConsensusOrderSq_eq_one_iff [Fintype V] {H : Type*} [Fintype H]
    (hV : 0 < Fintype.card V) (ψ : V → H → ℂ) :
    quantumConsensusOrderSq ψ = 1 ↔ ∀ i j : V, ψ i = ψ j := by
  rw [quantumConsensusOrderSq_def]
  set N : ℝ := (Fintype.card V : ℝ)
  have hpos : 0 < 1 / (2 * N ^ 2) := by
    have hN : 0 < N := Nat.cast_pos.mpr hV
    positivity
  constructor
  · intro h1 i j
    have hzero : ∑ u : V, ∑ v : V, ∑ α : H, Complex.normSq (ψ u α - ψ v α) = 0 := by
      have hmul : (1 / (2 * N ^ 2)) *
          ∑ u : V, ∑ v : V, ∑ α : H, Complex.normSq (ψ u α - ψ v α) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
    have h1' := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun α _ ↦ Complex.normSq_nonneg _).mp
      hzero i (Finset.mem_univ i)
    have h2' := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
      Finset.sum_nonneg fun α _ ↦ Complex.normSq_nonneg _).mp h1' j (Finset.mem_univ j)
    have h3' := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦ Complex.normSq_nonneg _).mp h2'
    ext α; exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (h3' α (Finset.mem_univ α)))
  · intro hall
    have hzero : ∑ u : V, ∑ v : V, ∑ α : H, Complex.normSq (ψ u α - ψ v α) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
        Finset.sum_eq_zero fun α _ ↦ by rw [hall u v, sub_self, Complex.normSq_zero]
    rw [hzero, mul_zero, sub_zero]

/-- For 1D phase states `ψ_i = e^{-i θ_i}`, `r_q²(ψ)` equals both the pairwise cosine average
`N⁻² ∑_{i,j} cos(θ_j - θ_i)` and the squared Kuramoto order parameter `(r_K(θ))²`. -/
theorem quantumConsensusOrderSq_phase_eq_kuramotoOrderParam_sq {N : ℕ} (hN : 0 < N)
    (θ : Fin N → ℝ) :
    let ψ : Fin N → Unit → ℂ := fun i _ ↦ Complex.exp (-Complex.I * (θ i : ℂ))
    quantumConsensusOrderSq ψ =
      (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) ∧
    quantumConsensusOrderSq ψ = (Dynamics.kuramotoOrderParam N θ) ^ 2 := by
  intro ψ
  have hV : 0 < Fintype.card (Fin N) := by simpa using hN
  have hnorm : ∀ i : Fin N, ∑ α : Unit, Complex.normSq (ψ i α) = 1 := by
    intro i
    simp only [Fintype.univ_punit, Finset.sum_singleton, ψ, Complex.normSq_eq_norm_sq]
    have harg : -Complex.I * (θ i : ℂ) = ((-θ i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hcos : quantumConsensusOrderSq ψ =
      (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i) := by
    rw [quantumConsensusOrderSq_eq_inner_re hV hnorm]
    simp only [Fintype.card_fin, Fintype.univ_punit, Finset.sum_singleton, ψ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod : star (Complex.exp (-Complex.I * (θ i : ℂ))) *
        Complex.exp (-Complex.I * (θ j : ℂ)) =
        Complex.exp (((θ i - θ j : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
        Complex.ofReal_sub]; ring
    rw [hprod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Real.cos_neg, neg_sub]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
  refine ⟨hcos, ?_⟩
  rw [hcos, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_mul]
  have hpre : Complex.normSq (((N : ℝ)⁻¹ : ℂ)) = 1 / (N : ℝ) ^ 2 := by
    rw [← Complex.ofReal_inv, Complex.normSq_ofReal]; ring
  rw [hpre]; congr 1
  have hc : ((Complex.normSq (∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))) : ℝ) : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N,
        star (Complex.exp (Complex.I * (θ i : ℂ))) * Complex.exp (Complex.I * (θ j : ℂ)) := by
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hre := congrArg Complex.re hc
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : star (Complex.exp (Complex.I * (θ i : ℂ))) *
      Complex.exp (Complex.I * (θ j : ℂ)) =
      Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]; ring
  rw [hprod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]

end QuantumConsensusOrder

end

end Papers.arxiv_2212_06257
