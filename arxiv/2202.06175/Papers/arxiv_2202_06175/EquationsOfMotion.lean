module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.SingleVortex

/-!
# $N$-Vortex Equations of Motion, Symmetries, and Conservation Laws (Section 4)

Formalization of the $N$-vortex Hamiltonian equations of motion, global $S^1$-invariance, and
local conservation laws in Section 4 of `main.tex`
(`arXiv:2202.06175`, lines 833–837):

- `vortexVelX`, `vortexVelY`: $N$-vortex equations of motion on the square model of the Klein
  bottle, specializing to `oneVortexVelX` / `oneVortexVelY` at $N = 1$ (`vortexVelX_finOne`,
  `vortexVelY_finOne`) and satisfying Hamilton's canonical equations
  `hasDerivAt_kleinHamiltonian_x` and `hasDerivAt_kleinHamiltonian_y`.
- `kleinHamiltonian_xShift_all`, `sum_mul_vortexVelY_eq_zero`,
  `hasDerivAt_kleinMomentum_along_traj`, and `hasDerivAt_kleinHamiltonian_along_traj`: global
  $S^1$-invariance and conservation of the local $S^1$-momentum $C = \sum_k \Gamma_k y_k$ and
  the Hamiltonian energy $\mathcal{H}$.

## Main declarations

- `vortexVelX`, `vortexVelY`, `vortexVelX_finOne`, `vortexVelY_finOne`
- `hasDerivAt_kleinHamiltonian_x`, `hasDerivAt_kleinHamiltonian_y`
- `kleinHamiltonian_xShift_all`, `sum_mul_vortexVelY_eq_zero`
- `hasDerivAt_kleinMomentum_along_traj`, `hasDerivAt_kleinHamiltonian_along_traj`
- `logDeriv_thetaOne_odd`, `logDeriv_thetaTwo_odd`

## Source correspondence

- `main.tex` (`arXiv:2202.06175`), Section 4 (lines 833–837).
-/

@[expose] public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

/-! ### 1. $N$-Vortex Equations of Motion and Conservation Laws -/

/-- Horizontal velocity $\dot{x}_k$ of vortex $k$ in an $N$-vortex configuration on the square
model of the Klein bottle (derived from $\Gamma_k \dot{x}_k = \partial_{y_k} \mathcal{H}$). -/
def vortexVelX {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (k : Fin N) : ℝ :=
  (1 / (4 * π)) * ∑ j ∈ Finset.univ.erase k, Γ j *
      ((logDeriv tauHalf.thetaOne ((z k - z j) / 2)).im -
        (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).im) -
    (1 / π ^ 2) * ∑ j ∈ Finset.univ.erase k, Γ j * (z j).im +
    oneVortexVelX (Γ k) (z k).im

/-- Definitional unfolding of `vortexVelX`. -/
theorem vortexVelX_def {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (k : Fin N) :
    vortexVelX Γ z k =
      (1 / (4 * π)) * ∑ j ∈ Finset.univ.erase k, Γ j *
          ((logDeriv tauHalf.thetaOne ((z k - z j) / 2)).im -
            (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).im) -
        (1 / π ^ 2) * ∑ j ∈ Finset.univ.erase k, Γ j * (z j).im +
        oneVortexVelX (Γ k) (z k).im := rfl

/-- Vertical velocity $\dot{y}_k$ of vortex $k$ in an $N$-vortex configuration on the square
model of the Klein bottle (derived from $\Gamma_k \dot{y}_k = -\partial_{x_k} \mathcal{H}$). -/
def vortexVelY {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (k : Fin N) : ℝ :=
  (1 / (4 * π)) * ∑ j ∈ Finset.univ.erase k, Γ j *
    ((logDeriv tauHalf.thetaOne ((z k - z j) / 2)).re -
      (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).re)

/-- Definitional unfolding of `vortexVelY`. -/
theorem vortexVelY_def {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (k : Fin N) :
    vortexVelY Γ z k =
      (1 / (4 * π)) * ∑ j ∈ Finset.univ.erase k, Γ j *
        ((logDeriv tauHalf.thetaOne ((z k - z j) / 2)).re -
          (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).re) := rfl

/-- At $N = 1$, `vortexVelX` reduces identically to `oneVortexVelX`. -/
theorem vortexVelX_finOne (Γ : ℝ) (z : ℂ) :
    vortexVelX ![Γ] ![z] 0 = oneVortexVelX Γ z.im := by
  simp [vortexVelX]

/-- At $N = 1$, `vortexVelY` reduces identically to `oneVortexVelY`. -/
theorem vortexVelY_finOne (Γ : ℝ) (z : ℂ) :
    vortexVelY ![Γ] ![z] 0 = oneVortexVelY Γ z.im := by
  simp [vortexVelY, oneVortexVelY_def]

private lemma star_sub_star_div_two (a b : ℂ) :
    star ((b - star a) / 2) = -((a - star b) / 2) := by
  simp only [Complex.star_def, map_div₀, map_sub, map_ofNat, starRingEnd_self_apply]
  field_simp
  ring

private lemma norm_thetaTwo_conj_sub (a b : ℂ) :
    ‖tauHalf.thetaTwo ((a - star b) / 2)‖ = ‖tauHalf.thetaTwo ((b - star a) / 2)‖ := by
  have hconj := thetaTwo_conj tauHalf ((b - star a) / 2)
  rw [conjTau_of_re_eq_zero re_tauHalf, star_sub_star_div_two, UpperHalfPlane.thetaTwo_neg] at hconj
  rw [hconj, norm_star]

private lemma kleinHamiltonian_single_var_formula {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ)
    (k : Fin N) (w : ℂ) :
    kleinHamiltonian Γ (Function.update z k w) =
      -(1 / (2 * π)) * ∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
          Real.log ‖tauHalf.thetaOne ((w - z j) / 2)‖ +
        (1 / (2 * π)) * ∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
          Real.log ‖tauHalf.thetaTwo ((w - star (z j)) / 2)‖ -
        (1 / π ^ 2) * ∑ j ∈ Finset.univ.erase k, Γ k * Γ j * (w.im * (z j).im) +
        (1 / (4 * π)) * (Γ k) ^ 2 * kleinRobinTerm w.im +
        (-(1 / (2 * π)) * ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
            (if α < β then Γ α * Γ β * Real.log ‖tauHalf.thetaOne ((z α - z β) / 2)‖ else 0) +
          (1 / (2 * π)) * ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
            (if α < β then Γ α * Γ β * Real.log ‖tauHalf.thetaTwo ((z α - star (z β)) / 2)‖
              else 0) -
          (1 / π ^ 2) * ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
            (if α < β then Γ α * Γ β * ((z α).im * (z β).im) else 0) +
          (1 / (4 * π)) * ∑ α ∈ Finset.univ.erase k, (Γ α) ^ 2 * kleinRobinTerm (z α).im) := by
  let z' := Function.update z k w
  have hsplit_lt : ∀ (F : ℂ → ℂ → ℝ), (∀ a b : ℂ, F a b = F b a) →
      (∑ α : Fin N, ∑ β : Fin N, if α < β then Γ α * Γ β * F (z' α) (z' β) else 0) =
        (∑ j ∈ Finset.univ.erase k, Γ k * Γ j * F w (z j)) +
          ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
            if α < β then Γ α * Γ β * F (z α) (z β) else 0 := by
    intro F hF
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hrow : (∑ β : Fin N, if k < β then Γ k * Γ β * F (z' k) (z' β) else 0) =
        ∑ β ∈ Finset.univ.erase k, if k < β then Γ k * Γ β * F w (z β) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [lt_self_iff_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      simp [z', Function.update_of_ne (Finset.ne_of_mem_erase hβ)]
    have hrest : (∑ α ∈ Finset.univ.erase k, ∑ β : Fin N,
          if α < β then Γ α * Γ β * F (z' α) (z' β) else 0) =
        (∑ α ∈ Finset.univ.erase k, if α < k then Γ k * Γ α * F w (z α) else 0) +
          ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
            if α < β then Γ α * Γ β * F (z α) (z β) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hneα := Finset.ne_of_mem_erase hα
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      · simp only [z', Function.update_of_ne hneα, Function.update_self]
        split_ifs
        · rw [hF (z α) w]; ring
        · rfl
      · refine Finset.sum_congr rfl fun β hβ ↦ ?_
        simp [z', Function.update_of_ne hneα, Function.update_of_ne (Finset.ne_of_mem_erase hβ)]
    rw [hrow, hrest, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne := Finset.ne_of_mem_erase hj
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · exact absurd rfl hne
    · simp [hgt, not_lt_of_gt hgt]
  rw [kleinHamiltonian_def]
  have h1 := hsplit_lt (fun a b ↦ Real.log ‖tauHalf.thetaOne ((a - b) / 2)‖) fun a b ↦ by
    rw [show (b - a) / 2 = -((a - b) / 2) by ring, UpperHalfPlane.thetaOne_neg, norm_neg]
  have h2 := hsplit_lt (fun a b ↦ Real.log ‖tauHalf.thetaTwo ((a - star b) / 2)‖) fun a b ↦ by
    rw [norm_thetaTwo_conj_sub]
  have h3 := hsplit_lt (fun a b ↦ a.im * b.im) fun a b ↦ mul_comm _ _
  have h4 : (∑ α : Fin N, (Γ α) ^ 2 * kleinRobinTerm (z' α).im) =
      (Γ k) ^ 2 * kleinRobinTerm w.im +
        ∑ α ∈ Finset.univ.erase k, (Γ α) ^ 2 * kleinRobinTerm (z α).im := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [z', Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hα)]
  dsimp only [z'] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  convert HasDerivAt.sum hf using 1
  ext t
  exact (Finset.sum_apply t s f).symm

private lemma hasDerivAt_finset_sum_pi {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → (Fin N → ℂ)) (f' : ι → (Fin N → ℂ)) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  convert HasDerivAt.sum hf using 1
  ext t j
  simp [Finset.sum_apply]

/-- Hamilton's $x$-equation for $N$ vortices on `NonCollidingKleinComplex z`:
$\partial_{x_k} \mathcal{H}(\Gamma, z) = -\Gamma_k \dot{y}_k$. -/
theorem hasDerivAt_kleinHamiltonian_x {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (k : Fin N) :
    HasDerivAt
      (fun x : ℝ ↦ kleinHamiltonian Γ (Function.update z k (x + Complex.I * (z k).im)))
      (-Γ k * vortexVelY Γ z k) (z k).re := by
  rw [nonCollidingKleinComplex_iff_theta] at hz
  have hfn : (fun x : ℝ ↦ kleinHamiltonian Γ (Function.update z k (x + Complex.I * (z k).im))) =
      fun x : ℝ ↦
        -(1 / (2 * π)) * ∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
            Real.log ‖tauHalf.thetaOne ((((x : ℂ) + Complex.I * (z k).im) - z j) / 2)‖ +
          (1 / (2 * π)) * ∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
            Real.log ‖tauHalf.thetaTwo ((((x : ℂ) + Complex.I * (z k).im) - star (z j)) / 2)‖ +
          (-(1 / π ^ 2) * ∑ j ∈ Finset.univ.erase k, Γ k * Γ j * ((z k).im * (z j).im) +
            (1 / (4 * π)) * (Γ k) ^ 2 * kleinRobinTerm (z k).im +
            (-(1 / (2 * π)) * ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
                (if α < β then Γ α * Γ β * Real.log ‖tauHalf.thetaOne ((z α - z β) / 2)‖
                  else 0) +
              (1 / (2 * π)) * ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
                (if α < β then Γ α * Γ β * Real.log ‖tauHalf.thetaTwo ((z α - star (z β)) / 2)‖
                  else 0) -
              (1 / π ^ 2) * ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
                (if α < β then Γ α * Γ β * ((z α).im * (z β).im) else 0) +
              (1 / (4 * π)) * ∑ α ∈ Finset.univ.erase k,
                (Γ α) ^ 2 * kleinRobinTerm (z α).im)) := by
    ext x
    rw [kleinHamiltonian_single_var_formula]
    have him : ((x : ℂ) + Complex.I * ((z k).im : ℂ)).im = (z k).im := by simp
    rw [him]
    ring
  rw [hfn]
  have hz_re_im : ((z k).re : ℂ) + Complex.I * ((z k).im : ℂ) = z k := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hd1 : HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
        Real.log ‖tauHalf.thetaOne ((((x : ℂ) + Complex.I * (z k).im) - z j) / 2)‖)
      (∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
        ((logDeriv tauHalf.thetaOne ((z k - z j) / 2)).re * (1 / 2))) (z k).re := by
    refine hasDerivAt_finset_sum (Finset.univ.erase k) _ _ (z k).re fun j hj ↦ ?_
    have hne := (Finset.ne_of_mem_erase hj).symm
    have hγ : HasDerivAt (fun x : ℝ ↦ (((x : ℂ) + Complex.I * (z k).im) - z j) / 2)
        (1 / 2 : ℂ) (z k).re := by
      have hx := Complex.ofRealCLM.hasDerivAt (x := (z k).re)
      simpa using ((hx.add_const (Complex.I * ((z k).im : ℂ))).sub_const (z j)).div_const (2 : ℂ)
    have hcomp := hasDerivAt_log_norm_comp (f := tauHalf.thetaOne)
      (γ := fun x : ℝ ↦ (((x : ℂ) + Complex.I * (z k).im) - z j) / 2)
      (UpperHalfPlane.differentiable_thetaOne tauHalf
        ((((z k).re + Complex.I * ((z k).im : ℂ)) - z j) / 2))
      (by rw [hz_re_im]; exact (hz k j hne).1) hγ
    rw [hz_re_im] at hcomp
    refine (hcomp.const_mul (Γ k * Γ j)).congr_deriv ?_
    congr 1
    rw [show logDeriv tauHalf.thetaOne ((z k - z j) / 2) * (1 / 2 : ℂ) =
        (1 / 2 : ℝ) • logDeriv tauHalf.thetaOne ((z k - z j) / 2) by
      rw [Complex.real_smul]; push_cast; ring, Complex.smul_re, smul_eq_mul]
    ring
  have hd2 : HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
        Real.log ‖tauHalf.thetaTwo ((((x : ℂ) + Complex.I * (z k).im) - star (z j)) / 2)‖)
      (∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
        ((logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).re * (1 / 2))) (z k).re := by
    refine hasDerivAt_finset_sum (Finset.univ.erase k) _ _ (z k).re fun j hj ↦ ?_
    have hne := (Finset.ne_of_mem_erase hj).symm
    have hγ : HasDerivAt (fun x : ℝ ↦ (((x : ℂ) + Complex.I * (z k).im) - star (z j)) / 2)
        (1 / 2 : ℂ) (z k).re := by
      have hx := Complex.ofRealCLM.hasDerivAt (x := (z k).re)
      simpa using
        ((hx.add_const (Complex.I * ((z k).im : ℂ))).sub_const (star (z j))).div_const (2 : ℂ)
    have hcomp := hasDerivAt_log_norm_comp (f := tauHalf.thetaTwo)
      (γ := fun x : ℝ ↦ (((x : ℂ) + Complex.I * (z k).im) - star (z j)) / 2)
      (UpperHalfPlane.differentiable_thetaTwo tauHalf
        ((((z k).re + Complex.I * ((z k).im : ℂ)) - star (z j)) / 2))
      (by rw [hz_re_im]; exact (hz k j hne).2) hγ
    rw [hz_re_im] at hcomp
    refine (hcomp.const_mul (Γ k * Γ j)).congr_deriv ?_
    congr 1
    rw [show logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2) * (1 / 2 : ℂ) =
        (1 / 2 : ℝ) • logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2) by
      rw [Complex.real_smul]; push_cast; ring, Complex.smul_re, smul_eq_mul]
    ring
  refine (((hd1.const_mul (-(1 / (2 * π)))).add (hd2.const_mul (1 / (2 * π)))).add_const
    _).congr_deriv ?_
  rw [vortexVelY, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Hamilton's $y$-equation for $N$ vortices on `NonCollidingKleinComplex z`:
$\partial_{y_k} \mathcal{H}(\Gamma, z) = \Gamma_k \dot{x}_k$. -/
theorem hasDerivAt_kleinHamiltonian_y {N : ℕ} (Γ : Fin N → ℝ) {z : Fin N → ℂ}
    (hz : NonCollidingKleinComplex z) (k : Fin N) :
    HasDerivAt
      (fun y : ℝ ↦ kleinHamiltonian Γ (Function.update z k ((z k).re + Complex.I * y)))
      (Γ k * vortexVelX Γ z k) (z k).im := by
  rw [nonCollidingKleinComplex_iff_theta] at hz
  have hfn : (fun y : ℝ ↦ kleinHamiltonian Γ (Function.update z k ((z k).re + Complex.I * y))) =
      fun y : ℝ ↦
        -(1 / (2 * π)) * ∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
            Real.log ‖tauHalf.thetaOne ((((z k).re + Complex.I * y) - z j) / 2)‖ +
          (1 / (2 * π)) * ∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
            Real.log ‖tauHalf.thetaTwo ((((z k).re + Complex.I * y) - star (z j)) / 2)‖ -
          (1 / π ^ 2) * ∑ j ∈ Finset.univ.erase k, Γ k * Γ j * (y * (z j).im) +
          (1 / (4 * π)) * (Γ k) ^ 2 * kleinRobinTerm y +
          (-(1 / (2 * π)) * ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
              (if α < β then Γ α * Γ β * Real.log ‖tauHalf.thetaOne ((z α - z β) / 2)‖ else 0) +
            (1 / (2 * π)) * ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
              (if α < β then Γ α * Γ β * Real.log ‖tauHalf.thetaTwo ((z α - star (z β)) / 2)‖
                else 0) -
            (1 / π ^ 2) * ∑ α ∈ Finset.univ.erase k, ∑ β ∈ Finset.univ.erase k,
              (if α < β then Γ α * Γ β * ((z α).im * (z β).im) else 0) +
            (1 / (4 * π)) * ∑ α ∈ Finset.univ.erase k,
              (Γ α) ^ 2 * kleinRobinTerm (z α).im) := by
    ext y
    rw [kleinHamiltonian_single_var_formula]
    have him : (((z k).re : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
    rw [him]
  rw [hfn]
  have hz_re_im : ((z k).re : ℂ) + Complex.I * ((z k).im : ℂ) = z k := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hd1 : HasDerivAt (fun y : ℝ ↦ ∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
        Real.log ‖tauHalf.thetaOne ((((z k).re + Complex.I * y) - z j) / 2)‖)
      (∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
        (-(logDeriv tauHalf.thetaOne ((z k - z j) / 2)).im * (1 / 2))) (z k).im := by
    refine hasDerivAt_finset_sum (Finset.univ.erase k) _ _ (z k).im fun j hj ↦ ?_
    have hne := (Finset.ne_of_mem_erase hj).symm
    have hγ : HasDerivAt (fun y : ℝ ↦ (((z k).re + Complex.I * (y : ℂ)) - z j) / 2)
        (Complex.I / 2) (z k).im := by
      have hy := (Complex.ofRealCLM.hasDerivAt (x := (z k).im)).const_mul Complex.I
      simpa using ((hy.const_add ((z k).re : ℂ)).sub_const (z j)).div_const (2 : ℂ)
    have hcomp := hasDerivAt_log_norm_comp (f := tauHalf.thetaOne)
      (γ := fun y : ℝ ↦ (((z k).re + Complex.I * (y : ℂ)) - z j) / 2)
      (UpperHalfPlane.differentiable_thetaOne tauHalf
        ((((z k).re + Complex.I * ((z k).im : ℂ)) - z j) / 2))
      (by rw [hz_re_im]; exact (hz k j hne).1) hγ
    rw [hz_re_im] at hcomp
    refine (hcomp.const_mul (Γ k * Γ j)).congr_deriv ?_
    congr 1
    rw [show logDeriv tauHalf.thetaOne ((z k - z j) / 2) * (Complex.I / 2) =
        (1 / 2 : ℝ) • (Complex.I * logDeriv tauHalf.thetaOne ((z k - z j) / 2)) by
      rw [Complex.real_smul]; push_cast; ring, Complex.smul_re, smul_eq_mul, Complex.mul_re,
      Complex.I_re, Complex.I_im]
    ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ ∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
        Real.log ‖tauHalf.thetaTwo ((((z k).re + Complex.I * y) - star (z j)) / 2)‖)
      (∑ j ∈ Finset.univ.erase k, Γ k * Γ j *
        (-(logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).im * (1 / 2))) (z k).im := by
    refine hasDerivAt_finset_sum (Finset.univ.erase k) _ _ (z k).im fun j hj ↦ ?_
    have hne := (Finset.ne_of_mem_erase hj).symm
    have hγ : HasDerivAt (fun y : ℝ ↦ (((z k).re + Complex.I * (y : ℂ)) - star (z j)) / 2)
        (Complex.I / 2) (z k).im := by
      have hy := (Complex.ofRealCLM.hasDerivAt (x := (z k).im)).const_mul Complex.I
      simpa using ((hy.const_add ((z k).re : ℂ)).sub_const (star (z j))).div_const (2 : ℂ)
    have hcomp := hasDerivAt_log_norm_comp (f := tauHalf.thetaTwo)
      (γ := fun y : ℝ ↦ (((z k).re + Complex.I * (y : ℂ)) - star (z j)) / 2)
      (UpperHalfPlane.differentiable_thetaTwo tauHalf
        ((((z k).re + Complex.I * ((z k).im : ℂ)) - star (z j)) / 2))
      (by rw [hz_re_im]; exact (hz k j hne).2) hγ
    rw [hz_re_im] at hcomp
    refine (hcomp.const_mul (Γ k * Γ j)).congr_deriv ?_
    congr 1
    rw [show logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2) * (Complex.I / 2) =
        (1 / 2 : ℝ) • (Complex.I * logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)) by
      rw [Complex.real_smul]; push_cast; ring, Complex.smul_re, smul_eq_mul, Complex.mul_re,
      Complex.I_re, Complex.I_im]
    ring
  have hd3 : HasDerivAt (fun y : ℝ ↦ ∑ j ∈ Finset.univ.erase k, Γ k * Γ j * (y * (z j).im))
      (∑ j ∈ Finset.univ.erase k, Γ k * Γ j * (z j).im) (z k).im := by
    refine hasDerivAt_finset_sum (Finset.univ.erase k) _ _ (z k).im fun j _ ↦ ?_
    simpa using ((hasDerivAt_id' (z k).im).mul_const (z j).im).const_mul (Γ k * Γ j)
  have hd4 : HasDerivAt (fun y : ℝ ↦ (1 / (4 * π)) * (Γ k) ^ 2 * kleinRobinTerm y)
      ((1 / (4 * π)) * (Γ k) ^ 2 *
        (Complex.I * logDeriv tauHalf.thetaOne (Complex.I * (z k).im - π / 2) -
          4 * (z k).im / π).re) (z k).im :=
    (hasDerivAt_kleinRobinTerm (z k).im).const_mul ((1 / (4 * π)) * (Γ k) ^ 2)
  refine (((((hd1.const_mul (-(1 / (2 * π)))).add (hd2.const_mul (1 / (2 * π)))).sub
    (hd3.const_mul (1 / π ^ 2))).add hd4).add_const _).congr_deriv ?_
  rw [vortexVelX, oneVortexVelX_def]
  simp_rw [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  · ring

/-- Global $S^1$-symmetry of `kleinHamiltonian`: simultaneous horizontal translation
$z_j \mapsto z_j + \theta$ ($\theta \in \mathbb{R}$) leaves the Hamiltonian invariant
(Section 4). -/
theorem kleinHamiltonian_xShift_all {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) (θ : ℝ) :
    kleinHamiltonian Γ (fun j ↦ z j + θ) = kleinHamiltonian Γ z := by
  rw [kleinHamiltonian_def, kleinHamiltonian_def]
  have h1 : ∀ α β : Fin N, ((z α + (θ : ℂ)) - (z β + (θ : ℂ))) / 2 = (z α - z β) / 2 :=
    fun α β ↦ by ring
  have h2 : ∀ α β : Fin N,
      ((z α + (θ : ℂ)) - star (z β + (θ : ℂ))) / 2 = (z α - star (z β)) / 2 := fun α β ↦ by
    simp only [Complex.star_def, map_add, Complex.conj_ofReal]
    ring
  have him : ∀ α : Fin N, (z α + (θ : ℂ)).im = (z α).im := fun α ↦ by simp
  simp_rw [h1, h2, him]

/-- Oddness of the logarithmic derivative of $\theta_1$:
$(\theta_1' / \theta_1)(-w, \tau) = -(\theta_1' / \theta_1)(w, \tau)$. -/
theorem logDeriv_thetaOne_odd (τ : ℍ) (w : ℂ) :
    logDeriv τ.thetaOne (-w) = -logDeriv τ.thetaOne w := by
  have hcomp :=
    (UpperHalfPlane.differentiable_thetaOne τ (-w)).hasDerivAt.comp w (hasDerivAt_neg w)
  have hfun : (τ.thetaOne ∘ Neg.neg) = fun u : ℂ ↦ -τ.thetaOne u :=
    funext fun u ↦ UpperHalfPlane.thetaOne_neg τ u
  rw [hfun] at hcomp
  have hneg := (UpperHalfPlane.differentiable_thetaOne τ w).hasDerivAt.neg
  have hderiv : deriv τ.thetaOne (-w) = deriv τ.thetaOne w := by
    have hu := hcomp.unique hneg
    linear_combination -hu
  rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaOne_neg, div_neg]

/-- Oddness of the logarithmic derivative of $\theta_2$:
$(\theta_2' / \theta_2)(-w, \tau) = -(\theta_2' / \theta_2)(w, \tau)$. -/
theorem logDeriv_thetaTwo_odd (τ : ℍ) (w : ℂ) :
    logDeriv τ.thetaTwo (-w) = -logDeriv τ.thetaTwo w := by
  have hcomp :=
    (UpperHalfPlane.differentiable_thetaTwo τ (-w)).hasDerivAt.comp w (hasDerivAt_neg w)
  have hfun : (τ.thetaTwo ∘ Neg.neg) = τ.thetaTwo :=
    funext fun u ↦ UpperHalfPlane.thetaTwo_neg τ u
  rw [hfun] at hcomp
  have hderiv : deriv τ.thetaTwo (-w) = -deriv τ.thetaTwo w := by
    have hu := hcomp.unique (UpperHalfPlane.differentiable_thetaTwo τ w).hasDerivAt
    linear_combination -hu
  rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_neg, neg_div]

private lemma logDeriv_thetaTwo_conj_re_eq (a b : ℂ) :
    (logDeriv tauHalf.thetaTwo ((b - star a) / 2)).re =
      -(logDeriv tauHalf.thetaTwo ((a - star b) / 2)).re := by
  have hconj := logDeriv_thetaTwo_conj tauHalf ((a - star b) / 2)
  rw [conjTau_of_re_eq_zero re_tauHalf, star_sub_star_div_two, logDeriv_thetaTwo_odd] at hconj
  have hre := congrArg Complex.re hconj
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
  simp only [Complex.star_def] at hre ⊢
  linarith

/-- Infinitesimal $S^1$-momentum invariance: $\sum_{k=0}^{N-1} \Gamma_k \dot{y}_k = 0$
(Section 4). -/
theorem sum_mul_vortexVelY_eq_zero {N : ℕ} (Γ : Fin N → ℝ) (z : Fin N → ℂ) :
    ∑ k : Fin N, Γ k * vortexVelY Γ z k = 0 := by
  simp_rw [vortexVelY, Finset.mul_sum]
  let F : Fin N → Fin N → ℝ := fun k j ↦ if k ≠ j then
    Γ k * ((1 / (4 * π)) * (Γ j * ((logDeriv tauHalf.thetaOne ((z k - z j) / 2)).re -
      (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).re))) else 0
  have hrewrite : (∑ k : Fin N, ∑ j ∈ Finset.univ.erase k,
      Γ k * ((1 / (4 * π)) * (Γ j * ((logDeriv tauHalf.thetaOne ((z k - z j) / 2)).re -
        (logDeriv tauHalf.thetaTwo ((z k - star (z j)) / 2)).re)))) =
      ∑ k : Fin N, ∑ j : Fin N, F k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (F k) (Finset.mem_univ k)]
    have hkk : F k k = 0 := by simp [F]
    rw [hkk, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [F, (Finset.ne_of_mem_erase hj).symm]
  rw [hrewrite]
  have hskew : ∀ k j : Fin N, F j k = -F k j := fun k j ↦ by
    dsimp only [F]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hjk : j ≠ k := Ne.symm hkj
      simp only [hkj, hjk, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [show (z j - z k) / 2 = -((z k - z j) / 2) by ring, logDeriv_thetaOne_odd,
        Complex.neg_re, logDeriv_thetaTwo_conj_re_eq]
      ring
  have h2 : (∑ k : Fin N, ∑ j : Fin N, F k j) + (∑ k : Fin N, ∑ j : Fin N, F k j) = 0 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hskew k j]
    ring
  linarith

/-- Local conservation of $C = \sum_k \Gamma_k y_k$ along any differentiable trajectory solving
$\dot{y}_k(t) = \mathrm{vortexVelY}(\Gamma, z(t), k)$ (Section 4, line 834). -/
theorem hasDerivAt_kleinMomentum_along_traj {N : ℕ} (Γ : Fin N → ℝ) (z : ℝ → Fin N → ℂ) (t : ℝ)
    (hy : ∀ k : Fin N, HasDerivAt (fun s : ℝ ↦ (z s k).im) (vortexVelY Γ (z t) k) t) :
    HasDerivAt (fun s : ℝ ↦ kleinMomentum Γ (z s)) 0 t := by
  have hfn : (fun s : ℝ ↦ kleinMomentum Γ (z s)) = fun s : ℝ ↦ ∑ k : Fin N, Γ k * (z s k).im :=
    funext fun s ↦ kleinMomentum_def Γ (z s)
  rw [hfn, ← sum_mul_vortexVelY_eq_zero Γ (z t)]
  exact hasDerivAt_finset_sum Finset.univ _ _ t fun k _ ↦ (hy k).const_mul (Γ k)

private lemma differentiableAt_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin N → ℂ) → ℝ) (x : Fin N → ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun w ↦ ∑ i ∈ s, f i w) x := by
  convert DifferentiableAt.sum hf using 1
  ext w
  exact (Finset.sum_apply w s f).symm

private lemma differentiableAt_log_norm_comp {N : ℕ} {g : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun w : Fin N → ℂ ↦ Real.log ‖g w‖) x := by
  have hre : DifferentiableAt ℝ (fun w ↦ (g w).re) x := Complex.reCLM.differentiableAt.comp x hg
  have him : DifferentiableAt ℝ (fun w ↦ (g w).im) x := Complex.imCLM.differentiableAt.comp x hg
  have hnsq : DifferentiableAt ℝ (fun w ↦ (g w).re ^ 2 + (g w).im ^ 2) x :=
    (hre.pow 2).add (him.pow 2)
  have hnsq_pos : 0 < (g x).re ^ 2 + (g x).im ^ 2 := by
    simp only [sq, ← Complex.normSq_apply]
    exact Complex.normSq_pos.mpr h0
  have hlog_eq : (fun w ↦ Real.log ‖g w‖) =
      fun w ↦ (1 / 2 : ℝ) * Real.log ((g w).re ^ 2 + (g w).im ^ 2) := by
    ext w
    simp only [sq, ← Complex.normSq_apply, ← Complex.sq_norm]
    rw [← sq, Real.log_pow]
    ring
  rw [hlog_eq]
  exact ((Real.differentiableAt_log hnsq_pos.ne').comp x hnsq).const_mul _

/-- Energy conservation $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(\Gamma, z(t)) = 0$ along any
differentiable trajectory in `NonCollidingKleinComplex` solving Hamilton's equations. -/
theorem hasDerivAt_kleinHamiltonian_along_traj {N : ℕ} (Γ : Fin N → ℝ) (z : ℝ → Fin N → ℂ)
    (t : ℝ) (hz : NonCollidingKleinComplex (z t))
    (hx : ∀ k : Fin N, HasDerivAt (fun s : ℝ ↦ (z s k).re) (vortexVelX Γ (z t) k) t)
    (hy : ∀ k : Fin N, HasDerivAt (fun s : ℝ ↦ (z s k).im) (vortexVelY Γ (z t) k) t) :
    HasDerivAt (fun s : ℝ ↦ kleinHamiltonian Γ (z s)) 0 t := by
  have hnc := hz
  rw [nonCollidingKleinComplex_iff_theta] at hnc
  have hH_diff : DifferentiableAt ℝ (kleinHamiltonian Γ) (z t) := by
    have hdef : kleinHamiltonian Γ = fun w : Fin N → ℂ ↦
        -(1 / (2 * π)) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β *
            Real.log ‖tauHalf.thetaOne ((w α - w β) / 2)‖ else 0) +
          (1 / (2 * π)) * ∑ α : Fin N, ∑ β : Fin N, (if α < β then Γ α * Γ β *
            Real.log ‖tauHalf.thetaTwo ((w α - star (w β)) / 2)‖ else 0) -
          (1 / π ^ 2) * ∑ α : Fin N, ∑ β : Fin N,
            (if α < β then Γ α * Γ β * ((w α).im * (w β).im) else 0) +
          (1 / (4 * π)) * ∑ α : Fin N, (Γ α) ^ 2 * kleinRobinTerm (w α).im :=
      funext (kleinHamiltonian_def Γ)
    rw [hdef]
    have hd_a : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦ ∑ α : Fin N, ∑ β : Fin N,
        (if α < β then Γ α * Γ β * Real.log ‖tauHalf.thetaOne ((w α - w β) / 2)‖ else 0))
        (z t) := by
      refine differentiableAt_finset_sum Finset.univ _ (z t) fun α _ ↦
        differentiableAt_finset_sum Finset.univ _ (z t) fun β _ ↦ ?_
      split_ifs with hαβ
      · have h0 : tauHalf.thetaOne ((z t α - z t β) / 2) ≠ 0 := (hnc α β hαβ.ne).1
        have hin : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦
            tauHalf.thetaOne ((w α - w β) / 2)) (z t) :=
          ((UpperHalfPlane.differentiable_thetaOne tauHalf _).restrictScalars ℝ).comp (z t)
            (by fun_prop)
        exact (differentiableAt_log_norm_comp hin h0).const_mul _
      · exact differentiableAt_const 0
    have hd_b : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦ ∑ α : Fin N, ∑ β : Fin N,
        (if α < β then Γ α * Γ β *
          Real.log ‖tauHalf.thetaTwo ((w α - star (w β)) / 2)‖ else 0)) (z t) := by
      refine differentiableAt_finset_sum Finset.univ _ (z t) fun α _ ↦
        differentiableAt_finset_sum Finset.univ _ (z t) fun β _ ↦ ?_
      split_ifs with hαβ
      · have h0 : tauHalf.thetaTwo ((z t α - star (z t β)) / 2) ≠ 0 := (hnc α β hαβ.ne).2
        have hdiff_star : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦
            (w α - star (w β)) / 2) (z t) := by
          have hα : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦ w α) (z t) :=
            differentiableAt_pi.mp differentiableAt_id α
          have hβ : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦ w β) (z t) :=
            differentiableAt_pi.mp differentiableAt_id β
          have hβs : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦ star (w β)) (z t) :=
            Complex.conjCLE.differentiableAt.comp (z t) hβ
          have heq2 : (fun w : Fin N → ℂ ↦ (w α - star (w β)) / 2) =
              fun w : Fin N → ℂ ↦ (w α - star (w β)) * ((2 : ℂ)⁻¹) := by
            ext w; rw [div_eq_mul_inv]
          rw [heq2]
          exact (hα.sub hβs).mul_const ((2 : ℂ)⁻¹)
        have hin : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦
            tauHalf.thetaTwo ((w α - star (w β)) / 2)) (z t) :=
          ((UpperHalfPlane.differentiable_thetaTwo tauHalf _).restrictScalars ℝ).comp (z t)
            hdiff_star
        exact (differentiableAt_log_norm_comp hin h0).const_mul _
      · exact differentiableAt_const 0
    have hd_c : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦ ∑ α : Fin N, ∑ β : Fin N,
        (if α < β then Γ α * Γ β * ((w α).im * (w β).im) else 0)) (z t) := by
      refine differentiableAt_finset_sum Finset.univ _ (z t) fun α _ ↦
        differentiableAt_finset_sum Finset.univ _ (z t) fun β _ ↦ ?_
      split_ifs
      · fun_prop
      · exact differentiableAt_const 0
    have hd_d : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦
        ∑ α : Fin N, (Γ α) ^ 2 * kleinRobinTerm (w α).im) (z t) := by
      refine differentiableAt_finset_sum Finset.univ _ (z t) fun α _ ↦ ?_
      have hcoord : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦ w α) (z t) :=
        differentiableAt_pi.mp differentiableAt_id α
      exact ((hasDerivAt_kleinRobinTerm_thetaFour (z t α).im).differentiableAt.comp (z t)
        (Complex.imCLM.differentiableAt.comp (z t) hcoord)).const_mul _
    exact (((hd_a.const_mul _).add (hd_b.const_mul _)).sub (hd_c.const_mul _)).add
      (hd_d.const_mul _)
  let singleCLM : Fin N → (ℂ →L[ℝ] (Fin N → ℂ)) := fun k ↦
    (LinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) k).toContinuousLinearMap
  have hz_k_deriv : ∀ k : Fin N, HasDerivAt (fun s : ℝ ↦ z s k)
      ((vortexVelX Γ (z t) k : ℂ) + Complex.I * (vortexVelY Γ (z t) k : ℂ)) t := by
    intro k
    have hsum := (hx k).ofReal_comp.add ((hy k).ofReal_comp.const_mul Complex.I)
    have heq : (fun s : ℝ ↦ ((z s k).re : ℂ) + Complex.I * ((z s k).im : ℂ)) =
        fun s : ℝ ↦ z s k := by
      ext s
      rw [mul_comm Complex.I, Complex.re_add_im]
    exact (hsum.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)).congr_deriv (by simp)
  have hz_deriv : HasDerivAt z
      (fun k : Fin N ↦ (vortexVelX Γ (z t) k : ℂ) + Complex.I * (vortexVelY Γ (z t) k : ℂ)) t := by
    have hfun : z = fun s : ℝ ↦ ∑ k ∈ Finset.univ, singleCLM k (z s k) := by
      ext s j
      simp [singleCLM, Finset.sum_apply, Pi.single_apply]
    rw [hfun]
    have hsum := hasDerivAt_finset_sum_pi Finset.univ
      (fun k (s : ℝ) ↦ singleCLM k (z s k))
      (fun k ↦ singleCLM k
        ((vortexVelX Γ (z t) k : ℂ) + Complex.I * (vortexVelY Γ (z t) k : ℂ))) t
      fun k _ ↦ (singleCLM k).hasFDerivAt.comp_hasDerivAt t (hz_k_deriv k)
    have hz_eq : (∑ k : Fin N, Pi.single k (z t k)) = z t := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    refine hsum.congr_deriv ?_
    ext j
    simp [singleCLM, Finset.sum_apply, Pi.single_apply, hz_eq]
  have hcomp := hH_diff.hasFDerivAt.comp_hasDerivAt t hz_deriv
  let v : Fin N → ℂ :=
    fun k ↦ (vortexVelX Γ (z t) k : ℂ) + Complex.I * (vortexVelY Γ (z t) k : ℂ)
  have hv_decomp : v =
      (∑ k : Fin N, Pi.single k ((vortexVelX Γ (z t) k : ℝ) • (1 : ℂ))) +
        ∑ k : Fin N, Pi.single k ((vortexVelY Γ (z t) k : ℝ) • Complex.I) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply, Complex.real_smul, v, mul_comm Complex.I]
  have h1_val : ∀ k : Fin N,
      (fderiv ℝ (kleinHamiltonian Γ) (z t)) (Pi.single k 1) = -Γ k * vortexVelY Γ (z t) k := by
    intro k
    have hcurve : HasDerivAt (fun x : ℝ ↦ z t + singleCLM k (x : ℂ)) (Pi.single k 1) 0 := by
      have hp :=
        (singleCLM k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).ofReal_comp
      simpa [singleCLM] using hp.const_add (z t)
    have h0z : z t + singleCLM k ((0 : ℝ) : ℂ) = z t := by simp [singleCLM]
    have hH0 : HasFDerivAt (kleinHamiltonian Γ) (fderiv ℝ (kleinHamiltonian Γ) (z t))
        (z t + singleCLM k ((0 : ℝ) : ℂ)) := by
      rw [h0z]; exact hH_diff.hasFDerivAt
    have hc := hH0.comp_hasDerivAt (0 : ℝ) hcurve
    change HasDerivAt (fun s : ℝ ↦ kleinHamiltonian Γ (z t + singleCLM k (s : ℂ)))
      ((fderiv ℝ (kleinHamiltonian Γ) (z t)) (Pi.single k 1)) 0 at hc
    have hshift : HasDerivAt
        ((fun x : ℝ ↦ kleinHamiltonian Γ (Function.update (z t) k (x + Complex.I * (z t k).im))) ∘
          fun s : ℝ ↦ s + (z t k).re)
        (-Γ k * vortexVelY Γ (z t) k * 1) 0 := by
      have h0 : (0 : ℝ) + (z t k).re = (z t k).re := zero_add _
      have hc0 := hasDerivAt_kleinHamiltonian_x Γ hz k
      rw [← h0] at hc0
      exact hc0.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const (z t k).re)
    have hfun : (fun s : ℝ ↦ kleinHamiltonian Γ (z t + singleCLM k (s : ℂ))) =
        ((fun x : ℝ ↦ kleinHamiltonian Γ (Function.update (z t) k (x + Complex.I * (z t k).im))) ∘
          fun s : ℝ ↦ s + (z t k).re) := by
      ext s
      dsimp only [Function.comp_apply, singleCLM]
      congr 1
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp only [Pi.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.single_apply,
          Pi.single_eq_same, Function.update_self]
        nth_rw 1 [← Complex.re_add_im (z t j)]
        push_cast
        ring
      · simp [LinearMap.coe_toContinuousLinearMap', LinearMap.single_apply, hjk]
    rw [hfun] at hc
    have hu := hc.unique hshift
    simpa using hu
  have h2_val : ∀ k : Fin N,
      (fderiv ℝ (kleinHamiltonian Γ) (z t)) (Pi.single k Complex.I) =
        Γ k * vortexVelX Γ (z t) k := by
    intro k
    have hcurve : HasDerivAt (fun y : ℝ ↦ z t + singleCLM k (Complex.I * (y : ℂ)))
        (Pi.single k Complex.I) 0 := by
      have hp := (singleCLM k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul Complex.I)
      simpa [singleCLM] using hp.const_add (z t)
    have h0z : z t + singleCLM k (Complex.I * ((0 : ℝ) : ℂ)) = z t := by simp [singleCLM]
    have hH0 : HasFDerivAt (kleinHamiltonian Γ) (fderiv ℝ (kleinHamiltonian Γ) (z t))
        (z t + singleCLM k (Complex.I * ((0 : ℝ) : ℂ))) := by
      rw [h0z]; exact hH_diff.hasFDerivAt
    have hc := hH0.comp_hasDerivAt (0 : ℝ) hcurve
    change HasDerivAt (fun s : ℝ ↦ kleinHamiltonian Γ (z t + singleCLM k (Complex.I * (s : ℂ))))
      ((fderiv ℝ (kleinHamiltonian Γ) (z t)) (Pi.single k Complex.I)) 0 at hc
    have hshift : HasDerivAt
        ((fun y : ℝ ↦ kleinHamiltonian Γ (Function.update (z t) k ((z t k).re + Complex.I * y))) ∘
          fun s : ℝ ↦ s + (z t k).im)
        (Γ k * vortexVelX Γ (z t) k * 1) 0 := by
      have h0 : (0 : ℝ) + (z t k).im = (z t k).im := zero_add _
      have hc0 := hasDerivAt_kleinHamiltonian_y Γ hz k
      rw [← h0] at hc0
      exact hc0.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).add_const (z t k).im)
    have hfun : (fun s : ℝ ↦ kleinHamiltonian Γ (z t + singleCLM k (Complex.I * (s : ℂ)))) =
        ((fun y : ℝ ↦ kleinHamiltonian Γ (Function.update (z t) k ((z t k).re + Complex.I * y))) ∘
          fun s : ℝ ↦ s + (z t k).im) := by
      ext s
      dsimp only [Function.comp_apply, singleCLM]
      congr 1
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp only [Pi.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.single_apply,
          Pi.single_eq_same, Function.update_self]
        nth_rw 1 [← Complex.re_add_im (z t j)]
        push_cast
        ring
      · simp [LinearMap.coe_toContinuousLinearMap', LinearMap.single_apply, hjk]
    rw [hfun] at hc
    have hu := hc.unique hshift
    simpa using hu
  refine hcomp.congr_deriv ?_
  change (fderiv ℝ (kleinHamiltonian Γ) (z t)) v = 0
  rw [hv_decomp, map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Pi.single_smul, Pi.single_smul, map_smul, map_smul, h1_val k, h2_val k,
    smul_eq_mul, smul_eq_mul]
  ring

end Papers.arxiv_2202_06175

end
