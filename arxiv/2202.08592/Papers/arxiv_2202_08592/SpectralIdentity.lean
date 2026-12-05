module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "The Hausdorff
   dimension of spectrum of a class of gerneralized Thue-Morse Hamiltonians", arXiv:2202.08592,
   https://arxiv.org/abs/2202.08592. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08592.LowerSpectralInclusion

import Mathlib.Topology.Sequences

/-!
# Periodic Approximants, Floquet Green's Function, and Exact Spectral Identity

This module formalizes the upper spectral inclusion and exact spectral characterization
`\eqref{sp}` of Section 2 of Qinghui Liu and Zhiyi Tang, *"The Hausdorff dimension of spectrum of
a class of gerneralized Thue-Morse Hamiltonians"* (`arXiv:2202.08592`), under standard Lean
axioms:

1. **Periodic approximants** (`periodicPotentialSeq`, `periodicPotential`,
   `periodicSchrodinger`): periodizing $\tau_m^{2r}(a)$ produces self-adjoint periodic discrete
   Schrödinger operators $H_{m,\lambda}^{(r)}$ on $\ell^2(\mathbb{Z}; \mathbb{C})$ converging
   strongly to $H_{m,\lambda}$ as $r \to \infty$.
2. **Floquet Green's function and periodic spectral inclusion**
   (`spectrum_periodicSchrodinger_subset_sigmaSet`): for $|x_{2r}(E)| > 2$, hyperbolic Floquet
   multipliers $|\mu_+| < 1 < |\mu_-|$ produce exponentially decaying solutions $u_\pm$, a
   non-vanishing Wronskian, and a Schur-bounded Green's function resolvent, proving
   $\sigma(H_{m,\lambda}^{(r)}) \subseteq \sigma_{2r}$.
3. **Upper and exact spectral identity `\eqref{sp}`**
   (`spectrum_gtmHamiltonian_subset_closure_iInter_iUnion`, `spectrum_gtmHamiltonian_eq`):
   combining strong-convergence Weyl approximation with band-length dichotomy and zero-mode
   band stability proves
   $$\sigma(H_{m,\lambda}) = \overline{\bigcap_{n \ge 1} \bigcup_{k \ge n} \sigma_k}.$$
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_08592

open Complex Filter Metric Polynomial Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

/-! ### 1. Periodic Approximants and Strong Convergence -/

/-- Index bound for modular lookup in `periodicPotentialSeq`. -/
theorem emod_pow_two_mul_lt {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (n : ℤ) :
    (n.emod (((2 * m) ^ (2 * r) : ℕ) : ℤ)).toNat < (gtmIterWord m (2 * r)).length := by
  rw [length_gtmIterWord]
  have hP : (0 : ℤ) < (((2 * m) ^ (2 * r) : ℕ) : ℤ) := by
    exact_mod_cast Nat.one_le_pow (2 * r) (2 * m) (by omega)
  have hlt := Int.emod_lt_of_pos n hP; have _ := Int.emod_nonneg n hP.ne'
  change (n % (((2 * m) ^ (2 * r) : ℕ) : ℤ)).toNat < (2 * m) ^ (2 * r); omega

/-- Periodic potential sequence $V^{(r)} : \mathbb{Z} \to \{1, -1\}$ of period $(2m)^{2r}$
obtained by repeating the block $\tau_m^{2r}(a)$. -/
def periodicPotentialSeq (m r : ℕ) (n : ℤ) : ℝ :=
  if hm : 1 ≤ m then match (gtmIterWord m (2 * r))[(n.emod (((2 * m) ^ (2 * r) : ℕ) : ℤ)).toNat]'(
      emod_pow_two_mul_lt hm r n) with
    | .a => 1
    | .b => -1
  else 1

/-- Definitional expansion of `periodicPotentialSeq`. -/
theorem periodicPotentialSeq_def (m r : ℕ) (n : ℤ) :
    periodicPotentialSeq m r n = if hm : 1 ≤ m then
        match (gtmIterWord m (2 * r))[(n.emod (((2 * m) ^ (2 * r) : ℕ) : ℤ)).toNat]'(
          emod_pow_two_mul_lt hm r n) with
        | .a => 1
        | .b => -1
      else 1 := rfl

/-- Pointwise unit modulus $|V^{(r)}(n)| = 1$. -/
@[simp, grind =]
theorem abs_periodicPotentialSeq (m r : ℕ) (n : ℤ) : |periodicPotentialSeq m r n| = 1 := by
  rw [periodicPotentialSeq_def]; split_ifs with hm
  · set s := (gtmIterWord m (2 * r))[(n.emod (((2 * m) ^ (2 * r) : ℕ) : ℤ)).toNat]'_
    cases s <;> simp
  · simp

/-- Periodicity $V^{(r)}(n + (2m)^{2r}) = V^{(r)}(n)$ for all $n \in \mathbb{Z}$. -/
theorem periodicPotentialSeq_add_period (m r : ℕ) (n : ℤ) :
    periodicPotentialSeq m r (n + (((2 * m) ^ (2 * r) : ℕ) : ℤ)) = periodicPotentialSeq m r n := by
  rw [periodicPotentialSeq_def, periodicPotentialSeq_def]; split_ifs with hm
  · congr 3; exact Int.add_emod_right n _
  · rfl

/-- Agreement between `periodicPotentialSeq m r` and `gtmPotentialSeq m` on
$[-(2m)^{2r}, (2m)^{2r})$ for $m \ge 1$. -/
theorem periodicPotentialSeq_eq_gtmPotentialSeq {m r : ℕ} (hm : 1 ≤ m) {n : ℤ}
    (hn_lo : -(((2 * m) ^ (2 * r) : ℕ) : ℤ) ≤ n)
    (hn_hi : n < (((2 * m) ^ (2 * r) : ℕ) : ℤ)) :
    periodicPotentialSeq m r n = gtmPotentialSeq m n := by
  rw [periodicPotentialSeq_def]; split_ifs
  rw [gtmPotentialSeq_def, gtmSeq_periodic_window hm hn_lo hn_hi]; rfl

/-- Bounded periodic potential $\lambda V^{(r)} \in \ell^\infty(\mathbb{Z}; \mathbb{R})$. -/
noncomputable def periodicPotential (m : ℕ) (lam : ℝ) (r : ℕ) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun n : ℤ ↦ lam * periodicPotentialSeq m r n,
    memℓp_infty ⟨|lam|, by rintro _ ⟨n, rfl⟩; simp [Real.norm_eq_abs]⟩⟩

/-- Coordinate evaluation of `periodicPotential`. -/
@[simp, grind =]
theorem periodicPotential_apply (m : ℕ) (lam : ℝ) (r : ℕ) (n : ℤ) :
    periodicPotential m lam r n = lam * periodicPotentialSeq m r n := rfl

/-- Periodic discrete Schrödinger operator $H_{m,\lambda}^{(r)}$ on
$\ell^2(\mathbb{Z}; \mathbb{C})$. -/
noncomputable def periodicSchrodinger (m : ℕ) (lam : ℝ) (r : ℕ) : ℓ²ℤ →L[ℂ] ℓ²ℤ :=
  JacobiOperator.discreteSchrodinger (periodicPotential m lam r)

/-- Definitional expansion of `periodicSchrodinger`. -/
theorem periodicSchrodinger_def (m : ℕ) (lam : ℝ) (r : ℕ) :
    periodicSchrodinger m lam r =
      JacobiOperator.discreteSchrodinger (periodicPotential m lam r) := rfl

/-- Self-adjointness of `periodicSchrodinger m lam r`. -/
theorem isSelfAdjoint_periodicSchrodinger (m : ℕ) (lam : ℝ) (r : ℕ) :
    IsSelfAdjoint (periodicSchrodinger m lam r) := by
  rw [periodicSchrodinger_def, JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.isSelfAdjoint_jacobiOperator 1 (periodicPotential m lam r)

private lemma tendsto_periodicSchrodinger_apply {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (ψ : ℓ²ℤ) :
    Tendsto (fun r : ℕ ↦ periodicSchrodinger m lam r ψ) atTop (𝓝 (gtmHamiltonian m lam ψ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsumm : Summable (fun n : ℤ ↦ ‖ψ n‖ ^ 2) := by
    have h := (memℓp_gen_iff hp2).mp ψ.2; simpa [Real.rpow_two] using h
  let C : ℝ := (2 * |lam|) ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨S₀, hS₀⟩ := (Metric.tendsto_atTop.mp hsumm.hasSum) (ε ^ 2 / (2 * C)) (by positivity)
  refine ⟨S₀.sup Int.natAbs + 1, fun r hr ↦ ?_⟩
  let P : ℕ := (2 * m) ^ (2 * r)
  have hBP : S₀.sup Int.natAbs + 1 ≤ P := (Nat.lt_two_pow_self.le).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_le_pow_left (by omega) _))
  let W := Finset.Ico (-(P : ℤ)) (P : ℤ)
  have hS₀_sub : S₀ ⊆ W := fun n hn ↦ by
    have hna : n.natAbs < S₀.sup Int.natAbs + 1 := Nat.lt_succ_of_le (Finset.le_sup hn)
    rw [Finset.mem_Ico]; omega
  have hdiff_apply : ∀ n : ℤ, (periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ) n =
      ((periodicPotential m lam r n - gtmPotential m lam n : ℝ) : ℂ) * ψ n := fun n ↦ by
    simp only [lp.coeFn_sub, Pi.sub_apply, periodicSchrodinger_def, gtmHamiltonian_def,
      JacobiOperator.discreteSchrodinger_apply, periodicPotential_apply, gtmPotential_apply]
    push_cast; ring
  have hdiff_le : ∀ n : ℤ,
      ‖(periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ) n‖ ^ 2 ≤ C * ‖ψ n‖ ^ 2 := fun n ↦ by
    rw [hdiff_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have h1 : |periodicPotentialSeq m r n - gtmPotentialSeq m n| ≤ 2 := by
      have hle := abs_sub (periodicPotentialSeq m r n) (gtmPotentialSeq m n)
      simp only [abs_periodicPotentialSeq, abs_gtmPotentialSeq] at hle; linarith
    have hpot : |periodicPotential m lam r n - gtmPotential m lam n| ≤ 2 * |lam| := by
      rw [periodicPotential_apply, gtmPotential_apply, ← mul_sub, abs_mul]
      nlinarith [abs_nonneg lam]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hpot 2
    rw [periodicPotential_apply, gtmPotential_apply] at hpow
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _)
  have hsumm_diff : Summable (fun n : ℤ ↦
      ‖(periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ) n‖ ^ 2) := by
    have h := (memℓp_gen_iff hp2).mp (periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ).2
    simpa [Real.rpow_two] using h
  have hnorm_sq : ‖periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ‖ ^ 2 =
      ∑' n : ℤ, ‖(periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ) n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp2 (periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ)
    simpa [Real.rpow_two] using h
  have hzero_sum : ∑ x ∈ W, ‖(periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ) x‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      simp [hdiff_apply, periodicPotentialSeq_eq_gtmPotentialSeq hm hx.1 hx.2]
  have htail_le : ∑' x : ↑(↑W : Set ℤ)ᶜ,
      ‖(periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ) (x : ℤ)‖ ^ 2 ≤
      C * ∑' x : ↑(↑W : Set ℤ)ᶜ, ‖ψ (x : ℤ)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact (hsumm_diff.subtype _).tsum_le_tsum (fun x ↦ hdiff_le x) ((hsumm.subtype _).mul_left C)
  have htail_psi : ∑' x : ↑(↑W : Set ℤ)ᶜ, ‖ψ (x : ℤ)‖ ^ 2 ≤ ε ^ 2 / (2 * C) := by
    have hW_dist := hS₀ W hS₀_sub; rw [Real.dist_eq, abs_sub_comm] at hW_dist
    linarith [hsumm.sum_add_tsum_compl (s := W), (le_abs_self _).trans hW_dist.le]
  rw [dist_eq_norm]
  have h1 : ‖periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ‖ ^ 2 ≤ ε ^ 2 / 2 :=
    calc ‖periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ‖ ^ 2
        = ∑' x : ↑(↑W : Set ℤ)ᶜ,
            ‖(periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ) (x : ℤ)‖ ^ 2 := by
          linarith [hnorm_sq, hsumm_diff.sum_add_tsum_compl (s := W), hzero_sum]
      _ ≤ C * ∑' x : ↑(↑W : Set ℤ)ᶜ, ‖ψ (x : ℤ)‖ ^ 2 := htail_le
      _ ≤ C * (ε ^ 2 / (2 * C)) := mul_le_mul_of_nonneg_left htail_psi hC_pos.le
      _ = ε ^ 2 / 2 := by field_simp [hC_pos.ne']
  have hsq_lt : ‖periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ‖ ^ 2 < ε ^ 2 := by
    linarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (periodicSchrodinger m lam r ψ - gtmHamiltonian m lam ψ)]

/-! ### 2. Floquet Green's Function and Periodic Spectral Inclusion -/

private lemma exists_hyperbolic_eigenvalues_of_gt_two {t₀ : ℝ} (ht₀ : 2 < |t₀|) :
    ∃ μp μm : ℂ, μp + μm = (t₀ : ℂ) ∧ μp * μm = 1 ∧ 0 < ‖μp‖ ∧ ‖μp‖ < 1 := by
  have hdisc_pos : 0 < t₀ ^ 2 - 4 := by nlinarith [abs_nonneg t₀, sq_abs t₀]
  let d : ℝ := Real.sqrt (t₀ ^ 2 - 4)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc_pos
  have hd_sq : d ^ 2 = t₀ ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
  rcases le_total 0 t₀ with ht_nn | ht_neg
  · have ht_gt2 : 2 < t₀ := by rwa [abs_of_nonneg ht_nn] at ht₀
    refine ⟨(((t₀ - d) / 2 : ℝ) : ℂ), (((t₀ + d) / 2 : ℝ) : ℂ),
      by push_cast; ring, by norm_cast; linear_combination -hd_sq / 4, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_pos]; intro h0
      have : d = t₀ := by linarith
      nlinarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have : d < t₀ := by nlinarith
      have : t₀ - 2 < d := by nlinarith
      exact ⟨by linarith, by linarith⟩
  · have ht_ltm2 : t₀ < -2 := by linarith [abs_of_nonpos ht_neg]
    refine ⟨(((t₀ + d) / 2 : ℝ) : ℂ), (((t₀ - d) / 2 : ℝ) : ℂ),
      by push_cast; ring, by norm_cast; linear_combination -hd_sq / 4, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_pos]; intro h0
      have : d = -t₀ := by linarith
      nlinarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have : d < -t₀ := by nlinarith
      have : -t₀ - 2 < d := by nlinarith
      exact ⟨by linarith, by linarith⟩

private lemma sl2_zpow_mulVec_eigenvector (M : SL2ℂ) {μ : ℂ} (hμ : μ ≠ 0) {v : Fin 2 → ℂ}
    (hMv : (M : Mat2ℂ).mulVec v = μ • v) (k : ℤ) :
    ((M ^ k : SL2ℂ) : Mat2ℂ).mulVec v = (μ ^ k) • v := by
  have hinv_v : ((M⁻¹ : SL2ℂ) : Mat2ℂ).mulVec v = (μ⁻¹) • v := by
    have h1 := congrArg (fun w : Fin 2 → ℂ ↦ ((M⁻¹ : SL2ℂ) : Mat2ℂ).mulVec w) hMv.symm
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun w : Fin 2 → ℂ ↦ (μ⁻¹) • w) h1
    rwa [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hMv,
      Matrix.mulVec_smul, ih, smul_smul, zpow_add_one₀ hμ, mul_comm]
  | pred j ih =>
    set r : ℤ := -(j : ℤ)
    have h1 : (M : Mat2ℂ).mulVec (((M ^ (r - 1) : SL2ℂ) : Mat2ℂ).mulVec v) = (μ ^ r) • v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        show M * M ^ (r - 1) = M ^ r by rw [← zpow_one_add, show 1 + (r - 1) = r by ring], ih]
    have h2 := congrArg (fun w : Fin 2 → ℂ ↦ ((M⁻¹ : SL2ℂ) : Mat2ℂ).mulVec w) h1
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h2
    rw [h2, Matrix.mulVec_smul, hinv_v, smul_smul, zpow_sub_one₀ hμ, mul_comm]

private lemma summable_rho_zpow_div_sub {q : ℕ} (hq : 0 < q) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k₀ : ℤ) :
    Summable (fun n : ℤ ↦ ρ ^ (n / (q : ℤ) - k₀).natAbs) ∧
      ∑' n : ℤ, ρ ^ (n / (q : ℤ) - k₀).natAbs ≤ (q : ℝ) * (2 / (1 - ρ)) := by
  have hgeom : Summable (fun j : ℕ ↦ ρ ^ j) := summable_geometric_of_lt_one hρ0 hρ1
  have hfin_le : ∀ s : Finset ℤ, ∑ k ∈ s, ρ ^ k.natAbs ≤ 2 / (1 - ρ) := fun s ↦ by
    let N := s.sup Int.natAbs + 1
    have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun k : ℤ ↦ 0 ≤ k)
      (fun k : ℤ ↦ ρ ^ k.natAbs)).symm
    have hpart : ∀ (P : ℤ → Prop) [DecidablePred P], Set.InjOn Int.natAbs (s.filter P : Set ℤ) →
        ∑ k ∈ s.filter P, ρ ^ k.natAbs ≤ ∑ j ∈ Finset.range N, ρ ^ j := by
      intro P _ hinj; rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_filter.mp hk).1)))
        (fun _ _ _ ↦ pow_nonneg hρ0 _)
    have h1 := hpart (fun k : ℤ ↦ 0 ≤ k) fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2; omega
    have h2 := hpart (fun k : ℤ ↦ ¬ (0 ≤ k)) fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2; omega
    have hgeom_bd : ∑ j ∈ Finset.range N, ρ ^ j ≤ (1 - ρ)⁻¹ :=
      (Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ pow_nonneg hρ0 _) hgeom).trans_eq
        (tsum_geometric_of_lt_one hρ0 hρ1)
    rw [hsplit, div_eq_mul_inv]; linarith
  have hsum_Z := summable_of_sum_le (fun _ ↦ pow_nonneg hρ0 _) hfin_le
  have hshift : Summable (fun k : ℤ ↦ ρ ^ (k - k₀).natAbs) ∧
      ∑' k : ℤ, ρ ^ (k - k₀).natAbs ≤ 2 / (1 - ρ) := by
    let e : ℤ ≃ ℤ := Equiv.subRight k₀
    exact ⟨e.summable_iff.mpr hsum_Z,
      (e.tsum_eq (fun k : ℤ ↦ ρ ^ k.natAbs)).le.trans (hsum_Z.tsum_le_of_sum_le hfin_le)⟩
  let eqv : ℤ ≃ ℤ × Fin q :=
    { toFun := fun n ↦ (n / (q : ℤ), ⟨(n % (q : ℤ)).toNat, by
        have hnn := Int.emod_nonneg n (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos n (by exact_mod_cast hq : (0 : ℤ) < q); omega⟩)
      invFun := fun p ↦ p.1 * (q : ℤ) + (p.2.val : ℤ)
      left_inv := fun n ↦ by
        have hnn := Int.emod_nonneg n (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
        dsimp only; rw [Int.toNat_of_nonneg hnn, mul_comm, Int.mul_ediv_add_emod]
      right_inv := fun ⟨k, r⟩ ↦ by
        ext
        · dsimp only; rw [Int.add_ediv_of_dvd_left (dvd_mul_left (q : ℤ) k),
            Int.mul_ediv_cancel k (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0),
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg r.val) (by exact_mod_cast r.isLt), add_zero]
        · dsimp only; rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod,
            Int.emod_eq_of_lt (Nat.cast_nonneg r.val) (by exact_mod_cast r.isLt),
            Int.toNat_natCast] }
  have hprod : Summable (fun p : ℤ × Fin q ↦ ρ ^ (p.1 - k₀).natAbs) := by
    rw [summable_prod_of_nonneg (fun _ ↦ pow_nonneg hρ0 _)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hshift.1.mul_left (q : ℝ)
  refine ⟨eqv.summable_iff.mpr hprod, ?_⟩
  change ∑' n : ℤ, ρ ^ ((eqv n).1 - k₀).natAbs ≤ _
  rw [eqv.tsum_eq (fun p : ℤ × Fin q ↦ ρ ^ (p.1 - k₀).natAbs),
    hprod.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hshift.2 (Nat.cast_nonneg q)

private lemma schur_row_cauchy_schwarz {g : ℤ → ℂ} {M : ℝ}
    (hg : Summable (fun n : ℤ ↦ ‖g n‖)) (hgM : ∑' n : ℤ, ‖g n‖ ≤ M) (ψ : ℓ²ℤ) :
    Summable (fun n : ℤ ↦ ‖g n * ψ n‖) ∧ Summable (fun n : ℤ ↦ ‖g n‖ * ‖ψ n‖ ^ 2) ∧
    ‖∑' n : ℤ, g n * ψ n‖ ^ 2 ≤ M * ∑' n : ℤ, ‖g n‖ * ‖ψ n‖ ^ 2 := by
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hsum_term : Summable (fun n : ℤ ↦ ‖g n * ψ n‖) :=
    (hg.mul_right ‖ψ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm h2ne ψ n) (norm_nonneg _)
  have hsq_sum : Summable (fun n : ℤ ↦ ‖g n‖ * ‖ψ n‖ ^ 2) :=
    (hg.mul_right (‖ψ‖ ^ 2)).of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
      fun n ↦ mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (ψ n), norm_nonneg ψ])
          (lp.norm_apply_le_norm h2ne ψ n)) (norm_nonneg _)
  refine ⟨hsum_term, hsq_sum, ?_⟩
  have htri : ‖∑' n : ℤ, g n * ψ n‖ ≤ ∑' n : ℤ, ‖g n‖ * ‖ψ n‖ :=
    (norm_tsum_le_tsum_norm hsum_term).trans_eq (tsum_congr fun n ↦ norm_mul _ _)
  have hcs_fin : ∀ s : Finset ℤ,
      (∑ n ∈ s, ‖g n‖ * ‖ψ n‖) ^ 2 ≤ (∑ n ∈ s, ‖g n‖) * (∑ n ∈ s, ‖g n‖ * ‖ψ n‖ ^ 2) := fun s ↦ by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun n ↦ Real.sqrt ‖g n‖) (fun n ↦ Real.sqrt ‖g n‖ * ‖ψ n‖)
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · congr 1; exact Finset.sum_congr rfl fun n _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    · congr 1
      · exact Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt (norm_nonneg _)
      · exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  have hsum_lhs : Summable (fun n : ℤ ↦ ‖g n‖ * ‖ψ n‖) := by simpa only [norm_mul] using hsum_term
  have hcs_tsum : (∑' n : ℤ, ‖g n‖ * ‖ψ n‖) ^ 2 ≤ M * (∑' n : ℤ, ‖g n‖ * ‖ψ n‖ ^ 2) := by
    refine le_of_tendsto (hsum_lhs.hasSum.pow 2) (Eventually.of_forall fun s ↦ ?_)
    calc (∑ n ∈ s, ‖g n‖ * ‖ψ n‖) ^ 2 ≤ (∑ n ∈ s, ‖g n‖) * (∑ n ∈ s, ‖g n‖ * ‖ψ n‖ ^ 2) := hcs_fin s
      _ ≤ (∑' n : ℤ, ‖g n‖) * (∑' n : ℤ, ‖g n‖ * ‖ψ n‖ ^ 2) :=
          mul_le_mul (Summable.sum_le_tsum s (fun _ _ ↦ norm_nonneg _) hg)
            (Summable.sum_le_tsum s (fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) hsq_sum)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
            (tsum_nonneg fun _ ↦ norm_nonneg _)
      _ ≤ M * (∑' n : ℤ, ‖g n‖ * ‖ψ n‖ ^ 2) := mul_le_mul_of_nonneg_right hgM
            (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have htsum_nn : 0 ≤ ∑' n : ℤ, ‖g n‖ * ‖ψ n‖ :=
    tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (sq_le_sq' (by linarith [norm_nonneg (∑' n : ℤ, g n * ψ n), htsum_nn]) htri).trans hcs_tsum

private lemma schur_test_bounded {G : ℤ → ℤ → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hrow : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖G m n‖) ∧ ∑' n : ℤ, ‖G m n‖ ≤ M)
    (hcol : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖G m n‖) ∧ ∑' m : ℤ, ‖G m n‖ ≤ M) :
    ∃ R : ℓ²ℤ →L[ℂ] ℓ²ℤ, ∀ (ψ : ℓ²ℤ) (m : ℤ), R ψ m = ∑' n : ℤ, G m n * ψ n := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem_sq : ∀ ψ : ℓ²ℤ, Summable (fun n : ℤ ↦ ‖ψ n‖ ^ 2) ∧ ∑' n : ℤ, ‖ψ n‖ ^ 2 = ‖ψ‖ ^ 2 :=
    fun ψ ↦ by
      have hm := (memℓp_gen_iff hp2).mp ψ.2; have hnorm := lp.norm_rpow_eq_tsum hp2 ψ
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hm hnorm; exact ⟨hm, hnorm.symm⟩
  have hdbl : ∀ ψ : ℓ²ℤ, Summable (fun m : ℤ ↦ ‖∑' n : ℤ, G m n * ψ n‖ ^ 2) ∧
      ∑' m : ℤ, ‖∑' n : ℤ, G m n * ψ n‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 := fun ψ ↦ by
    have hcol_sq : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖G m n‖ * ‖ψ n‖ ^ 2) := fun n ↦
      (hcol n).1.mul_right (‖ψ n‖ ^ 2)
    have houter : Summable (fun n : ℤ ↦ ∑' m : ℤ, ‖G m n‖ * ‖ψ n‖ ^ 2) := by
      refine ((hmem_sq ψ).1.mul_left M).of_nonneg_of_le
        (fun n ↦ tsum_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun n ↦ ?_
      rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hcol n).2 (sq_nonneg _)
    have hprod : Summable (fun p : ℤ × ℤ ↦ ‖G p.1 p.2‖ * ‖ψ p.2‖ ^ 2) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mp
        ((summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr
          ⟨hcol_sq, houter⟩)
    have hsum_m : Summable (fun m : ℤ ↦ M * ∑' n : ℤ, ‖G m n‖ * ‖ψ n‖ ^ 2) :=
      ((summable_prod_of_nonneg
        (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mp hprod).2.mul_left M
    have hsum_R := hsum_m.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦
      (schur_row_cauchy_schwarz (hrow m).1 (hrow m).2 ψ).2.2
    have hcol_dom : Summable (fun n : ℤ ↦ (∑' m : ℤ, ‖G m n‖) * ‖ψ n‖ ^ 2) :=
      ((hmem_sq ψ).1.mul_left M).of_nonneg_of_le
        (fun _ ↦ mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (sq_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_right (hcol n).2 (sq_nonneg _))
    refine ⟨hsum_R, ?_⟩
    calc ∑' m : ℤ, ‖∑' n : ℤ, G m n * ψ n‖ ^ 2 ≤ ∑' m : ℤ, M * ∑' n : ℤ, ‖G m n‖ * ‖ψ n‖ ^ 2 :=
          hsum_R.tsum_le_tsum (fun m ↦ (schur_row_cauchy_schwarz (hrow m).1 (hrow m).2 ψ).2.2)
            hsum_m
      _ = M * ∑' m : ℤ, ∑' n : ℤ, ‖G m n‖ * ‖ψ n‖ ^ 2 := tsum_mul_left
      _ = M * ∑' n : ℤ, ∑' m : ℤ, ‖G m n‖ * ‖ψ n‖ ^ 2 := by
          congr 1; exact (Summable.tsum_comm' (f := fun m n ↦ ‖G m n‖ * ‖ψ n‖ ^ 2) hprod
            (fun m ↦ (schur_row_cauchy_schwarz (hrow m).1 (hrow m).2 ψ).2.1) hcol_sq).symm
      _ = M * ∑' n : ℤ, (∑' m : ℤ, ‖G m n‖) * ‖ψ n‖ ^ 2 := by
          congr 1; exact tsum_congr fun n ↦ tsum_mul_right
      _ ≤ M * ∑' n : ℤ, M * ‖ψ n‖ ^ 2 := mul_le_mul_of_nonneg_left
            (hcol_dom.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (hcol n).2 (sq_nonneg _))
              ((hmem_sq ψ).1.mul_left M)) hM0
      _ = (M * ‖ψ‖) ^ 2 := by rw [tsum_mul_left, (hmem_sq ψ).2]; ring
  let Rlin : ℓ²ℤ →ₗ[ℂ] ℓ²ℤ :=
    { toFun := fun ψ ↦ ⟨fun m ↦ ∑' n : ℤ, G m n * ψ n,
        (memℓp_gen_iff hp2).mpr (by simpa [Real.rpow_two] using (hdbl ψ).1)⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext m; change (∑' n : ℤ, G m n * (ψ₁ n + ψ₂ n)) = _; simp_rw [mul_add]
        exact Summable.tsum_add (schur_row_cauchy_schwarz (hrow m).1 (hrow m).2 ψ₁).1.of_norm
          (schur_row_cauchy_schwarz (hrow m).1 (hrow m).2 ψ₂).1.of_norm
      map_smul' := fun c ψ ↦ by
        ext m; change (∑' n : ℤ, G m n * (c * ψ n)) = c * ∑' n : ℤ, G m n * ψ n
        simp_rw [← mul_assoc, mul_comm (G m _) c, mul_assoc]; exact tsum_mul_left }
  refine ⟨Rlin.mkContinuous M fun ψ ↦ ?_, fun ψ m ↦ rfl⟩
  have hnorm_sq : ‖Rlin ψ‖ ^ 2 = ∑' m : ℤ, ‖∑' n : ℤ, G m n * ψ n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp2 (Rlin ψ); simpa [Rlin, Real.rpow_two] using h
  have hle_sq : ‖Rlin ψ‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 := hnorm_sq.le.trans (hdbl ψ).2
  nlinarith [norm_nonneg (Rlin ψ), mul_nonneg hM0 (norm_nonneg ψ)]

private lemma greens_kernel_row_id {E : ℝ} {V : lp (fun _ : ℤ ↦ ℝ) ⊤} {up um : ℤ → ℂ} {W : ℂ}
    (hW_ne : W ≠ 0)
    (hup_eq : ∀ n : ℤ, up (n + 1) + up (n - 1) + (V n : ℂ) * up n = (E : ℂ) * up n)
    (hum_eq : ∀ n : ℤ, um (n + 1) + um (n - 1) + (V n : ℂ) * um n = (E : ℂ) * um n)
    (hW_const : ∀ n : ℤ, up n * um (n - 1) - up (n - 1) * um n = W)
    {G : ℤ → ℤ → ℂ} (hG : G = fun m n ↦ (-W⁻¹) * (if n ≤ m then up m * um n else um m * up n))
    (m n : ℤ) :
    (((E : ℂ) - (V m : ℂ)) * G m n - G (m + 1) n - G (m - 1) n = if n = m then 1 else 0) ∧
    (G m n * ((E : ℂ) - (V n : ℂ)) - G m (n - 1) - G m (n + 1) = if n = m then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · split_ifs with hnm
    · rw [hnm, hG]
      simp only [le_rfl, ↓reduceIte, show m ≤ m + 1 by omega, show ¬ (m ≤ m - 1) by omega]
      have hcalc : ((E : ℂ) - (V m : ℂ)) * (up m * um m) - up (m + 1) * um m -
          um (m - 1) * up m = -W := by linear_combination -(um m * (hup_eq m)) - hW_const m
      have hring : ((E : ℂ) - (V m : ℂ)) * (-W⁻¹ * (up m * um m)) - -W⁻¹ * (up (m + 1) * um m) -
          -W⁻¹ * (um (m - 1) * up m) = -W⁻¹ * (((E : ℂ) - (V m : ℂ)) * (up m * um m) -
            up (m + 1) * um m - um (m - 1) * up m) := by ring
      rw [hring, hcalc, neg_mul_neg, inv_mul_cancel₀ hW_ne]
    · rcases lt_or_gt_of_ne hnm with hlt | hgt
      · rw [hG]; simp only [show n ≤ m by omega, show n ≤ m + 1 by omega,
          show n ≤ m - 1 by omega, ↓reduceIte]
        linear_combination (-W⁻¹ * um n) * (-(hup_eq m))
      · have h2 : G (m + 1) n = (-W⁻¹) * (um (m + 1) * up n) := by
          rw [hG]; dsimp only; split_ifs with hle
          · rw [show n = m + 1 by omega]; ring
          · rfl
        rw [h2, hG]; simp only [show ¬ (n ≤ m) by omega, show ¬ (n ≤ m - 1) by omega, ↓reduceIte]
        linear_combination (-W⁻¹ * up n) * (-(hum_eq m))
  · split_ifs with hnm
    · rw [hnm, hG]
      simp only [le_rfl, ↓reduceIte, show m - 1 ≤ m by omega, show ¬ (m + 1 ≤ m) by omega]
      have hcalc : ((E : ℂ) - (V m : ℂ)) * (up m * um m) - up m * um (m - 1) -
          um m * up (m + 1) = -W := by linear_combination -(um m * (hup_eq m)) - hW_const m
      have hring : (-W⁻¹ * (up m * um m)) * ((E : ℂ) - (V m : ℂ)) - -W⁻¹ * (up m * um (m - 1)) -
          -W⁻¹ * (um m * up (m + 1)) = -W⁻¹ * (((E : ℂ) - (V m : ℂ)) * (up m * um m) -
            up m * um (m - 1) - um m * up (m + 1)) := by ring
      rw [hring, hcalc, neg_mul_neg, inv_mul_cancel₀ hW_ne]
    · rcases lt_or_gt_of_ne hnm with hlt | hgt
      · rw [hG]; simp only [show n ≤ m by omega, show n - 1 ≤ m by omega,
          show n + 1 ≤ m by omega, ↓reduceIte]
        linear_combination (-W⁻¹ * up m) * (-(hum_eq n))
      · have hG_nm1 : G m (n - 1) = (-W⁻¹) * (um m * up (n - 1)) := by
          rw [hG]; dsimp only; split_ifs with hle
          · rw [show n - 1 = m by omega]; ring
          · rfl
        rw [hG_nm1, hG]; simp only [show ¬ (n ≤ m) by omega, show ¬ (n + 1 ≤ m) by omega,
          ↓reduceIte]
        linear_combination (-W⁻¹ * um m) * (-(hup_eq n))

private lemma floquet_greens_inv {E : ℝ} {V : lp (fun _ : ℤ ↦ ℝ) ⊤}
    {up um : ℤ → ℂ} {W : ℂ} (hW_ne : W ≠ 0)
    (hup_eq : ∀ n : ℤ, up (n + 1) + up (n - 1) + (V n : ℂ) * up n = (E : ℂ) * up n)
    (hum_eq : ∀ n : ℤ, um (n + 1) + um (n - 1) + (V n : ℂ) * um n = (E : ℂ) * um n)
    (hW_const : ∀ n : ℤ, up n * um (n - 1) - up (n - 1) * um n = W)
    {G : ℤ → ℤ → ℂ} (hG : G = fun m n ↦ (-W⁻¹) * (if n ≤ m then up m * um n else um m * up n))
    (hrow : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖G m n‖))
    {R : ℓ²ℤ →L[ℂ] ℓ²ℤ} (hR : ∀ (ψ : ℓ²ℤ) (m : ℤ), R ψ m = ∑' n : ℤ, G m n * ψ n) :
    (algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - JacobiOperator.discreteSchrodinger V) * R = 1 ∧
      R * (algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - JacobiOperator.discreteSchrodinger V) = 1 := by
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  set S : ℓ²ℤ →L[ℂ] ℓ²ℤ := algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - JacobiOperator.discreteSchrodinger V
  have hS_apply : ∀ (ψ : ℓ²ℤ) (m : ℤ),
      S ψ m = ((E : ℂ) - (V m : ℂ)) * ψ m - ψ (m + 1) - ψ (m - 1) := fun ψ m ↦ by
    change ((algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E) ψ - JacobiOperator.discreteSchrodinger V ψ) m = _
    simp only [lp.coeFn_sub, Pi.sub_apply, JacobiOperator.discreteSchrodinger_apply]
    change (E : ℂ) * ψ m - (ψ (m + 1) + (V m : ℂ) * ψ m + ψ (m - 1)) = _; ring
  have hdom : ∀ (m : ℤ) (C : ℝ) (f : ℤ → ℂ), (∀ n : ℤ, ‖f n‖ ≤ C) →
      Summable (fun n : ℤ ↦ G m n * f n) := fun m C f hf ↦
    Summable.of_norm <| ((hrow m).mul_right C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf n) (norm_nonneg _)
  have hsum_G : ∀ (ψ : ℓ²ℤ) (m : ℤ), Summable (fun n : ℤ ↦ G m n * ψ n) := fun ψ m ↦
    hdom m ‖ψ‖ _ fun n ↦ lp.norm_apply_le_norm h2ne ψ n
  refine ⟨?_, ?_⟩
  · ext ψ m; change S (R ψ) m = ψ m
    rw [hS_apply, hR ψ m, hR ψ (m + 1), hR ψ (m - 1)]
    have hs1 := (hsum_G ψ m).mul_left ((E : ℂ) - (V m : ℂ))
    rw [← tsum_mul_left, ← Summable.tsum_sub hs1 (hsum_G ψ (m + 1)),
      ← Summable.tsum_sub (hs1.sub (hsum_G ψ (m + 1))) (hsum_G ψ (m - 1))]
    have hcoeff : ∀ n : ℤ,
        ((E : ℂ) - (V m : ℂ)) * (G m n * ψ n) - G (m + 1) n * ψ n - G (m - 1) n * ψ n =
          if n = m then ψ m else 0 := fun n ↦ by
      have hid := (greens_kernel_row_id hW_ne hup_eq hum_eq hW_const hG m n).1
      calc ((E : ℂ) - (V m : ℂ)) * (G m n * ψ n) - G (m + 1) n * ψ n - G (m - 1) n * ψ n
          = (((E : ℂ) - (V m : ℂ)) * G m n - G (m + 1) n - G (m - 1) n) * ψ n := by ring
        _ = (if n = m then (1 : ℂ) else 0) * ψ n := by rw [hid]
        _ = if n = m then ψ m else 0 := by split_ifs with hnm <;> simp [hnm]
    simp_rw [hcoeff]; exact tsum_ite_eq m (fun _ ↦ ψ m)
  · ext ψ m; change R (S ψ) m = ψ m
    rw [hR (S ψ) m]; simp_rw [hS_apply]
    have hs1 := hdom m ((‖(E : ℂ)‖ + ‖V‖) * ‖ψ‖) (fun n ↦ ((E : ℂ) - (V n : ℂ)) * ψ n) fun n ↦ by
      have hV_le : ‖(E : ℂ) - (V n : ℂ)‖ ≤ ‖(E : ℂ)‖ + ‖V‖ := (norm_sub_le _ _).trans <| by
        simpa using add_le_add_left (lp.norm_apply_le_norm ENNReal.top_ne_zero V n) ‖(E : ℂ)‖
      rw [norm_mul]; exact mul_le_mul hV_le (lp.norm_apply_le_norm h2ne ψ n)
        (norm_nonneg _) (by positivity)
    have hs2 := hdom m ‖ψ‖ (fun n ↦ ψ (n + 1)) fun n ↦ lp.norm_apply_le_norm h2ne ψ (n + 1)
    have hs3 := hdom m ‖ψ‖ (fun n ↦ ψ (n - 1)) fun n ↦ lp.norm_apply_le_norm h2ne ψ (n - 1)
    simp_rw [mul_sub]; rw [Summable.tsum_sub (hs1.sub hs2) hs3, Summable.tsum_sub hs1 hs2]
    have hshift2 : (∑' n : ℤ, G m n * ψ (n + 1)) = ∑' n : ℤ, G m (n - 1) * ψ n := by
      simpa [sub_add_cancel] using
        ((Equiv.subRight (1 : ℤ)).tsum_eq (fun n ↦ G m n * ψ (n + 1))).symm
    have hshift3 : (∑' n : ℤ, G m n * ψ (n - 1)) = ∑' n : ℤ, G m (n + 1) * ψ n := by
      simpa [add_sub_cancel_right] using
        ((Equiv.addRight (1 : ℤ)).tsum_eq (fun n ↦ G m n * ψ (n - 1))).symm
    rw [hshift2, hshift3]
    have hs2' : Summable (fun n : ℤ ↦ G m (n - 1) * ψ n) :=
      ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hs2).congr fun n ↦ by simp
    have hs3' : Summable (fun n : ℤ ↦ G m (n + 1) * ψ n) :=
      ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hs3).congr fun n ↦ by simp
    rw [← Summable.tsum_sub hs1 hs2', ← Summable.tsum_sub (hs1.sub hs2') hs3']
    have hcoeff : ∀ n : ℤ,
        G m n * (((E : ℂ) - (V n : ℂ)) * ψ n) - G m (n - 1) * ψ n - G m (n + 1) * ψ n =
          if n = m then ψ m else 0 := fun n ↦ by
      have hid := (greens_kernel_row_id hW_ne hup_eq hum_eq hW_const hG m n).2
      calc G m n * (((E : ℂ) - (V n : ℂ)) * ψ n) - G m (n - 1) * ψ n - G m (n + 1) * ψ n
          = (G m n * ((E : ℂ) - (V n : ℂ)) - G m (n - 1) - G m (n + 1)) * ψ n := by ring
        _ = (if n = m then (1 : ℂ) else 0) * ψ n := by rw [hid]
        _ = if n = m then ψ m else 0 := by split_ifs with hnm <;> simp [hnm]
    simp_rw [hcoeff]; exact tsum_ite_eq m (fun _ ↦ ψ m)

/-- **Periodic Floquet spectral inclusion**: for $m \ge 1$ and $r \ge 0$, the real spectrum of
`periodicSchrodinger m lam r` is contained in $\sigma_{2r} = \{t \in \mathbb{R} \mid
|x_{2r}(t)| \le 2\}$. -/
theorem spectrum_periodicSchrodinger_subset_sigmaSet {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (r : ℕ) :
    spectrum ℝ (periodicSchrodinger m lam r) ⊆ sigmaSet m lam (2 * r) := by
  intro E hE; by_contra hnot; rw [mem_sigmaSet_iff, not_le] at hnot
  let P : ℕ := (2 * m) ^ (2 * r)
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
  let V : lp (fun _ : ℤ ↦ ℝ) ⊤ := periodicPotential m lam r
  let M_R : Matrix (Fin 2) (Fin 2) ℝ := matM m lam E (2 * r)
  let M_C : Mat2ℂ := M_R.map (algebraMap ℝ ℂ)
  have hMC_det : M_C.det = 1 := by
    dsimp only [M_C]; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_matM, map_one]
  have hMC_tr : M_C.trace = (traceX m lam E (2 * r) : ℂ) := by
    rw [traceX_eq_trace_matM]; simp [M_C, M_R, Matrix.trace_fin_two]
  obtain ⟨μp, μm, hpm_sum, hpm_prod, hμp_pos, hμp_lt1⟩ :=
    exists_hyperbolic_eigenvalues_of_gt_two hnot
  have hμp_ne : μp ≠ 0 := norm_pos_iff.mp hμp_pos
  have hμm_ne : μm ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hpm_prod; exact zero_ne_one hpm_prod
  have hμm_inv : ‖μm‖ = ‖μp‖⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← norm_mul, hpm_prod, norm_one])
  have hμ_ne : μp ≠ μm := fun h ↦ by
    rw [← h] at hpm_prod; have : ‖μp‖ * ‖μp‖ = 1 := by rw [← norm_mul, hpm_prod, norm_one]
    nlinarith [norm_nonneg μp]
  let M : SL2ℂ := ⟨M_C, hMC_det⟩
  obtain ⟨vp, hvp_ne, hMvp⟩ :=
    exists_eigenvector_sl2_vec M μp (by rw [hMC_tr, ← hpm_sum]; linear_combination -hpm_prod)
  obtain ⟨vm, hvm_ne, hMvm⟩ :=
    exists_eigenvector_sl2_vec M μm (by rw [hMC_tr, ← hpm_sum]; linear_combination -hpm_prod)
  let A_mat : ℤ → Mat2ℂ := fun n ↦ Matrix.of ![![(E : ℂ) - (V n : ℂ), -1], ![1, 0]]
  have hA_det : ∀ n : ℤ, (A_mat n).det = 1 := fun n ↦ by simp [A_mat, Matrix.det_fin_two]
  let A_SL : ℤ → SL2ℂ := fun n ↦ ⟨A_mat n, hA_det n⟩
  have hA_per : ∀ n : ℤ, A_SL (n + (P : ℤ)) = A_SL n := fun n ↦ by
    apply Subtype.ext; ext i j
    simp only [A_SL, A_mat, Matrix.of_apply, V, periodicPotential_apply]
    dsimp only [P]; rw [periodicPotentialSeq_add_period]
  let posProd : ℕ → SL2ℂ := Nat.rec 1 fun k prev ↦ A_SL (k : ℤ) * prev
  let negProd : ℕ → SL2ℂ := Nat.rec 1 fun k prev ↦ (A_SL (-((k + 1 : ℕ) : ℤ)))⁻¹ * prev
  let cocycleSL : ℤ → SL2ℂ := fun n ↦ if 0 ≤ n then posProd n.toNat else negProd (-n).toNat
  have hcoc_nat : ∀ k : ℕ, cocycleSL (k : ℤ) = posProd k := fun k ↦ by simp [cocycleSL]
  have hcoc_neg : ∀ k : ℕ, cocycleSL (-((k + 1 : ℕ) : ℤ)) = negProd (k + 1) := fun k ↦ by
    dsimp only [cocycleSL]; rw [ite_eq_right_iff.mpr fun h ↦ by omega, neg_neg, Int.toNat_natCast]
  have hcoc_succ : ∀ n : ℤ, cocycleSL (n + 1) = A_SL n * cocycleSL n := fun n ↦ by
    by_cases hn0 : 0 ≤ n
    · lift n to ℕ using hn0
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, hcoc_nat (n + 1), hcoc_nat n]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n).toNat - 1, by omega⟩
      rw [hcoc_neg k]; change cocycleSL (-((k + 1 : ℕ) : ℤ) + 1) =
        A_SL (-((k + 1 : ℕ) : ℤ)) * ((A_SL (-((k + 1 : ℕ) : ℤ)))⁻¹ * negProd k)
      rw [← mul_assoc, mul_inv_cancel, one_mul]
      rcases k with _ | j
      · rfl
      · rw [show -(((j + 1 + 1 : ℕ) : ℤ)) + 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring, hcoc_neg j]
  have hcoc_pred : ∀ n : ℤ, cocycleSL (n - 1) = (A_SL (n - 1))⁻¹ * cocycleSL n := fun n ↦ by
    have h := congrArg (fun g : SL2ℂ ↦ (A_SL (n - 1))⁻¹ * g) (hcoc_succ (n - 1))
    rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel, one_mul] at h; exact h.symm
  have hcoc_add_P : ∀ n : ℤ, cocycleSL (n + (P : ℤ)) = cocycleSL n * cocycleSL (P : ℤ) := by
    intro n; induction n using Int.induction_on with
    | zero => simp [show cocycleSL 0 = 1 from rfl]
    | succ j ih =>
      rw [show (j : ℤ) + 1 + (P : ℤ) = ((j : ℤ) + (P : ℤ)) + 1 by ring, hcoc_succ, ih, hA_per,
        ← mul_assoc, ← hcoc_succ]
    | pred j ih =>
      rw [show -((j : ℤ)) - 1 + (P : ℤ) = (-((j : ℤ)) + (P : ℤ)) - 1 by ring, hcoc_pred, ih,
        show -((j : ℤ)) + (P : ℤ) - 1 = (-((j : ℤ)) - 1) + (P : ℤ) by ring, hA_per,
        ← mul_assoc, ← hcoc_pred]
  have hcoc_add_mul_P : ∀ (r₀ q : ℤ),
      cocycleSL (r₀ + q * (P : ℤ)) = cocycleSL r₀ * (cocycleSL (P : ℤ)) ^ q := by
    intro r₀ q; induction q using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [show r₀ + ((j : ℤ) + 1) * (P : ℤ) = (r₀ + (j : ℤ) * (P : ℤ)) + (P : ℤ) by ring,
        hcoc_add_P, ih, mul_assoc, ← zpow_add_one]
    | pred j ih =>
      have h1 := hcoc_add_P (r₀ + (-((j : ℤ)) - 1) * (P : ℤ))
      rw [show r₀ + (-((j : ℤ)) - 1) * (P : ℤ) + (P : ℤ) = r₀ + (-((j : ℤ))) * (P : ℤ) by ring,
        ih] at h1
      have h2 := congrArg (fun g : SL2ℂ ↦ g * (cocycleSL (P : ℤ))⁻¹) h1
      rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, ← zpow_sub_one] at h2; exact h2.symm
  have hcoc_P_eq : cocycleSL (P : ℤ) = M := by
    apply Subtype.ext
    have haux : ∀ k ≤ P, (posProd k).1 = (siteTransferZeroAux m lam E k).map (algebraMap ℝ ℂ) := by
      intro k hk; induction k with
      | zero =>
        rw [siteTransferZeroAux_zero]
        ext i j; fin_cases i <;> fin_cases j <;> simp [posProd]
      | succ k ih =>
        have hkP : (k : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : k < P)
        have hV_eq : V (k : ℤ) = gtmPotential m lam (k : ℤ) := by
          dsimp only [V]; rw [periodicPotential_apply, gtmPotential_apply,
            periodicPotentialSeq_eq_gtmPotentialSeq hm (by omega) hkP]
        have hstep_eq : (A_SL (k : ℤ)).1 =
            (siteTransferMatrix m lam E (k : ℤ)).map (algebraMap ℝ ℂ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [A_SL, A_mat, siteTransferMatrix_def, hV_eq]
        change (A_SL (k : ℤ) * posProd k).1 = _
        rw [Matrix.SpecialLinearGroup.coe_mul, hstep_eq, ih (by omega), siteTransferZeroAux_succ]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hcoc_nat P]; exact (haux P le_rfl).trans (by rw [siteTransferZeroAux_eq_matM hm lam E])
  let Up : ℤ → Fin 2 → ℂ := fun n ↦ (cocycleSL n : Mat2ℂ).mulVec vp
  let Um : ℤ → Fin 2 → ℂ := fun n ↦ (cocycleSL n : Mat2ℂ).mulVec vm
  let up : ℤ → ℂ := fun n ↦ Up n 0; let um : ℤ → ℂ := fun n ↦ Um n 0
  have hU_rec : ∀ (U : ℤ → Fin 2 → ℂ) (v : Fin 2 → ℂ), (∀ n, U n = (cocycleSL n : Mat2ℂ).mulVec v) →
      (∀ n : ℤ, U (n + 1) 1 = U n 0) ∧
      (∀ n : ℤ, U (n + 1) 0 + U (n - 1) 0 + (V n : ℂ) * U n 0 = (E : ℂ) * U n 0) := by
    intro U v hU
    have hnext : ∀ n : ℤ, U (n + 1) = (A_SL n : Mat2ℂ).mulVec (U n) := fun n ↦ by
      rw [hU (n + 1), hcoc_succ, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ← hU n]
    have h1 : ∀ n : ℤ, U (n + 1) 1 = U n 0 := fun n ↦ by
      simpa [A_SL, A_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hnext n) 1
    refine ⟨h1, fun n ↦ ?_⟩
    have h0 := congrFun (hnext n) 0
    simp only [A_SL, A_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    have hprev : U n 1 = U (n - 1) 0 := by simpa [sub_add_cancel] using h1 (n - 1)
    rw [hprev] at h0; linear_combination h0
  obtain ⟨hUp1, hup_eq⟩ := hU_rec Up vp (fun _ ↦ rfl)
  obtain ⟨hUm1, hum_eq⟩ := hU_rec Um vm (fun _ ↦ rfl)
  let W : ℂ := vp 0 * vm 1 - vp 1 * vm 0
  have hW_ne : W ≠ 0 := by
    intro hW0; dsimp only [W] at hW0
    have hkill : ∀ c₁ c₂ : ℂ, c₁ • vp + c₂ • vm = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ hl ↦ by
      have hMl : (M : Mat2ℂ).mulVec (c₁ • vp + c₂ • vm) = 0 := by rw [hl, Matrix.mulVec_zero]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMvp, hMvm,
        smul_smul, smul_smul] at hMl
      have hsub : ∀ (a b : ℂ) (w : Fin 2 → ℂ), (a • vp + b • vm = 0) →
          (a * μp) • vp + (b * μm) • vm = 0 → (a * (μp - μm)) • vp = 0 := fun a b w h₀ h₁ ↦ by
        ext i; have hi1 := congrFun h₀ i; have hi2 := congrFun h₁ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
        linear_combination hi2 - μm * hi1
      have h1 := hsub c₁ c₂ vp hl hMl
      have h2 : (c₂ * (μm - μp)) • vm = 0 := by
        ext i; have hi1 := congrFun hl i; have hi2 := congrFun hMl i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
        linear_combination hi2 - μp * hi1
      exact ⟨(mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hvp_ne)).resolve_right
          (sub_ne_zero.mpr hμ_ne),
        (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hvm_ne)).resolve_right
          (sub_ne_zero.mpr hμ_ne.symm)⟩
    have hlin : vm 1 • vp + (-vp 1) • vm = 0 := by
      ext i; fin_cases i
      · simp; linear_combination hW0
      · simp; ring
    have hlin2 : vm 0 • vp + (-vp 0) • vm = 0 := by
      ext i; fin_cases i
      · simp; ring
      · simp; linear_combination -hW0
    obtain ⟨_, hp1⟩ := hkill _ _ hlin; obtain ⟨_, hp0⟩ := hkill _ _ hlin2
    exact hvp_ne (funext fun i ↦ by fin_cases i <;> simp [neg_eq_zero.mp hp0, neg_eq_zero.mp hp1])
  have hW_const : ∀ n : ℤ, up n * um (n - 1) - up (n - 1) * um n = W := fun n ↦ by
    have hmul : Matrix.of ![![Up n 0, Um n 0], ![Up n 1, Um n 1]] =
        (cocycleSL n : Mat2ℂ) * Matrix.of ![![vp 0, vm 0], ![vp 1, vm 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Up, Um, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hdet1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, (cocycleSL n).2, one_mul, Matrix.det_fin_two, Matrix.det_fin_two] at hdet1
    have hp1 : Up n 1 = up (n - 1) := by simpa [up, sub_add_cancel] using hUp1 (n - 1)
    have hm1 : Um n 1 = um (n - 1) := by simpa [um, sub_add_cancel] using hUm1 (n - 1)
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hp1, hm1] at hdet1
    linear_combination hdet1
  have hfloq : ∀ (v : Fin 2 → ℂ) (μ : ℂ), μ ≠ 0 → (M : Mat2ℂ).mulVec v = μ • v →
      ∀ n : ℤ, ((cocycleSL n : Mat2ℂ).mulVec v) 0 =
        μ ^ (n / (P : ℤ)) * ((cocycleSL (n % (P : ℤ)) : Mat2ℂ).mulVec v) 0 := fun v μ hμ hMv n ↦ by
    conv_lhs =>
      rw [show n = n % (P : ℤ) + (n / (P : ℤ)) * (P : ℤ) by rw [mul_comm, Int.emod_add_mul_ediv]]
    rw [hcoc_add_mul_P, hcoc_P_eq, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      sl2_zpow_mulVec_eigenvector M hμ hMv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  let C₀ : ℝ := 1 + ∑ j ∈ Finset.range P, (‖up (j : ℤ)‖ + ‖um (j : ℤ)‖)
  have hC₀_pos : 0 < C₀ := by
    linarith [Finset.sum_nonneg (s := Finset.range P) fun j _ ↦
      add_nonneg (norm_nonneg (up (j : ℤ))) (norm_nonneg (um (j : ℤ)))]
  have hrem_bd : ∀ n : ℤ, ‖up (n % (P : ℤ))‖ ≤ C₀ ∧ ‖um (n % (P : ℤ))‖ ≤ C₀ := fun n ↦ by
    have hnn := Int.emod_nonneg n (by exact_mod_cast hP_pos.ne' : (P : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos n (by exact_mod_cast hP_pos : (0 : ℤ) < P)
    have hle := Finset.single_le_sum (f := fun i : ℕ ↦ ‖up (i : ℤ)‖ + ‖um (i : ℤ)‖)
      (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.mem_range.mpr (by omega : (n % (P : ℤ)).toNat < P))
    rw [Int.toNat_of_nonneg hnn] at hle
    exact ⟨by linarith [norm_nonneg (um (n % (P : ℤ)))],
      by linarith [norm_nonneg (up (n % (P : ℤ)))]⟩
  have hup_bd : ∀ n : ℤ, ‖up n‖ ≤ C₀ * ‖μp‖ ^ (n / (P : ℤ)) := fun n ↦ by
    change ‖((cocycleSL n : Mat2ℂ).mulVec vp) 0‖ ≤ _
    rw [hfloq vp μp hμp_ne hMvp n, norm_mul, norm_zpow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrem_bd n).1 (zpow_nonneg hμp_pos.le _)
  have hum_bd : ∀ n : ℤ, ‖um n‖ ≤ C₀ * ‖μp‖ ^ (-(n / (P : ℤ))) := fun n ↦ by
    change ‖((cocycleSL n : Mat2ℂ).mulVec vm) 0‖ ≤ _
    rw [hfloq vm μm hμm_ne hMvm n, norm_mul, norm_zpow, hμm_inv, inv_zpow, ← zpow_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrem_bd n).2 (zpow_nonneg hμp_pos.le _)
  set G : ℤ → ℤ → ℂ := fun a b ↦ (-W⁻¹) * (if b ≤ a then up a * um b else um a * up b)
  set K : ℝ := ‖W‖⁻¹ * C₀ ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hG_bound : ∀ a b : ℤ, ‖G a b‖ ≤ K * ‖μp‖ ^ (a / (P : ℤ) - b / (P : ℤ)).natAbs := fun a b ↦ by
    dsimp only [G]; rw [norm_mul, norm_neg, norm_inv]; split_ifs with hba
    · have hdiv : 0 ≤ a / (P : ℤ) - b / (P : ℤ) :=
        sub_nonneg.mpr (Int.ediv_le_ediv (by exact_mod_cast hP_pos : (0 : ℤ) < P) hba)
      have hzpow : (C₀ * ‖μp‖ ^ (a / (P : ℤ))) * (C₀ * ‖μp‖ ^ (-(b / (P : ℤ)))) =
          C₀ ^ 2 * ‖μp‖ ^ (a / (P : ℤ) - b / (P : ℤ)).natAbs := by
        rw [mul_mul_mul_comm, ← zpow_natCast ‖μp‖, Int.ofNat_natAbs_of_nonneg hdiv,
          ← zpow_add₀ hμp_pos.ne', sub_eq_add_neg]; ring
      rw [norm_mul, show K = ‖W‖⁻¹ * C₀ ^ 2 from rfl, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (hup_bd a) (hum_bd b) (norm_nonneg _) (by positivity)).trans_eq hzpow)
        (inv_nonneg.mpr (norm_nonneg _))
    · have hdiv : 0 ≤ b / (P : ℤ) - a / (P : ℤ) :=
        sub_nonneg.mpr (Int.ediv_le_ediv (by exact_mod_cast hP_pos : (0 : ℤ) < P)
          (le_of_not_ge hba))
      have hzpow : (C₀ * ‖μp‖ ^ (-(a / (P : ℤ)))) * (C₀ * ‖μp‖ ^ (b / (P : ℤ))) =
          C₀ ^ 2 * ‖μp‖ ^ (a / (P : ℤ) - b / (P : ℤ)).natAbs := by
        rw [mul_mul_mul_comm, ← zpow_natCast ‖μp‖, ← Int.natAbs_neg, neg_sub,
          Int.ofNat_natAbs_of_nonneg hdiv, ← zpow_add₀ hμp_pos.ne', neg_add_eq_sub]; ring
      rw [norm_mul, show K = ‖W‖⁻¹ * C₀ ^ 2 from rfl, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (hum_bd a) (hup_bd b) (norm_nonneg _) (by positivity)).trans_eq hzpow)
        (inv_nonneg.mpr (norm_nonneg _))
  set M_schur : ℝ := K * ((P : ℝ) * (2 / (1 - ‖μp‖)))
  have hM_nn : 0 ≤ M_schur := mul_nonneg hK_nn
    (mul_nonneg (Nat.cast_nonneg P) (div_nonneg (by norm_num) (sub_nonneg.mpr hμp_lt1.le)))
  have hschur_sum : ∀ k₀ : ℤ, Summable (fun x : ℤ ↦ K * ‖μp‖ ^ (x / (P : ℤ) - k₀).natAbs) ∧
      ∑' x : ℤ, K * ‖μp‖ ^ (x / (P : ℤ) - k₀).natAbs ≤ M_schur := fun k₀ ↦ by
    obtain ⟨hs, hle⟩ := summable_rho_zpow_div_sub hP_pos hμp_pos.le hμp_lt1 k₀
    exact ⟨hs.mul_left K, by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hle hK_nn⟩
  have hrow : ∀ a : ℤ, Summable (fun b : ℤ ↦ ‖G a b‖) ∧ ∑' b : ℤ, ‖G a b‖ ≤ M_schur := fun a ↦ by
    obtain ⟨hs, hle⟩ := hschur_sum (a / (P : ℤ))
    have hcongr : ∀ b : ℤ, K * ‖μp‖ ^ (a / (P : ℤ) - b / (P : ℤ)).natAbs =
        K * ‖μp‖ ^ (b / (P : ℤ) - a / (P : ℤ)).natAbs := fun b ↦ by rw [← Int.natAbs_neg, neg_sub]
    have hs' := hs.congr fun b ↦ (hcongr b).symm
    have hrow_s := hs'.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun b ↦ hG_bound a b)
    exact ⟨hrow_s, (hrow_s.tsum_le_tsum (fun b ↦ hG_bound a b) hs').trans
      ((tsum_congr hcongr).le.trans hle)⟩
  have hcol : ∀ b : ℤ, Summable (fun a : ℤ ↦ ‖G a b‖) ∧ ∑' a : ℤ, ‖G a b‖ ≤ M_schur := fun b ↦ by
    obtain ⟨hs, hle⟩ := hschur_sum (b / (P : ℤ))
    have hcol_s := hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ hG_bound a b)
    exact ⟨hcol_s, (hcol_s.tsum_le_tsum (fun a ↦ hG_bound a b) hs).trans hle⟩
  obtain ⟨R, hR⟩ := schur_test_bounded hM_nn hrow hcol
  obtain ⟨hright, hleft⟩ :=
    floquet_greens_inv hW_ne hup_eq hum_eq hW_const rfl (fun a ↦ (hrow a).1) hR
  exact hE ⟨⟨algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - periodicSchrodinger m lam r, R, hright, hleft⟩, rfl⟩

/-! ### 3. Spectral Identity `\eqref{sp}` -/

private lemma mem_iInter_sigmaSet_of_traceX_eq_two_mul_cos_pi_div {m k : ℕ} (hm : 2 ≤ m)
    (hk : 1 ≤ k) {lam s : ℝ} (hs : traceX m lam s k = 2 * Real.cos (Real.pi / (m : ℝ))) :
    s ∈ ⋂ n : {n : ℕ // 1 ≤ n}, ⋃ j ≥ n.1, sigmaSet m lam j := by
  have hdm : (chebD m).eval (traceX m lam s k) = 0 := by
    rw [hs]; simpa using chebD_eval_two_mul_cos_pi_div (k := m) (j := 1) le_rfl (by omega)
  have hd2m : (chebD (2 * m)).eval (traceX m lam s k) = 0 := by
    rw [hs]
    have harg : (2 : ℝ) * Real.pi / ((2 * m : ℕ) : ℝ) = Real.pi / (m : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      push_cast; field_simp [hm_ne]
    rw [← harg]; exact chebD_eval_two_mul_cos_pi_div (k := 2 * m) (j := 2) (by omega) (by omega)
  have hx_succ : traceX m lam s (k + 1) = 2 := by rw [traceX_succ m lam s hk, hdm]; ring
  have hy_succ : traceY m lam s (k + 1) = 2 := by rw [traceY_succ m lam s hk, hd2m]; ring
  have h_all : ∀ d : ℕ, traceX m lam s (k + 1 + d) = 2 ∧ traceY m lam s (k + 1 + d) = 2 := by
    intro d; induction d with
    | zero => exact ⟨hx_succ, hy_succ⟩
    | succ d ih =>
      refine ⟨?_, ?_⟩
      · rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega, traceX_succ m lam s (by omega),
          ih.1, ih.2]; ring
      · rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega, traceY_succ m lam s (by omega),
          ih.1, ih.2]; ring
  rw [Set.mem_iInter]; intro ⟨n, _⟩; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨max n (k + 1), le_max_left _ _, ?_⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_max_right n (k + 1))
  rw [mem_sigmaSet_iff, hr, (h_all r).1]; norm_num

private lemma exists_mem_sigmaSet_near_of_mem_spectrum {m : ℕ} (hm : 1 ≤ m) {lam t ε : ℝ}
    (ht : t ∈ spectrum ℝ (gtmHamiltonian m lam)) (hε : 0 < ε) (N : ℕ) :
    ∃ r : ℕ, N ≤ r ∧ ∃ t' ∈ sigmaSet m lam (2 * (r + 1)), |t' - t| ≤ ε := by
  obtain ⟨ψ, hψ_norm, hψ_res⟩ := exists_approx_eigenvector_of_mem_spectrum
    (isSelfAdjoint_gtmHamiltonian m lam) ht (half_pos hε)
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp (tendsto_periodicSchrodinger_apply hm lam ψ))
    (ε / 2) (half_pos hε)
  let r := max N R
  have hdiff : ‖(periodicSchrodinger m lam (r + 1) - (t : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) ψ‖ ≤ ε := by
    have h1 := hR (r + 1) (by omega); rw [dist_eq_norm] at h1
    have hsplit : (periodicSchrodinger m lam (r + 1) - (t : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) ψ =
        (periodicSchrodinger m lam (r + 1) ψ - gtmHamiltonian m lam ψ) +
          (gtmHamiltonian m lam - (t : ℂ) • (1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)) ψ := by simp only [sub_apply]; abel
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [h1.le, hψ_res])
  obtain ⟨t', ht'_spec, ht'_dist⟩ := exists_mem_spectrum_near_of_approx_eigenvector
    (isSelfAdjoint_periodicSchrodinger m lam (r + 1)) hε.le hψ_norm hdiff
  exact ⟨r, le_max_left N R, t',
    spectrum_periodicSchrodinger_subset_sigmaSet hm lam (r + 1) ht'_spec, ht'_dist⟩

/-- **Upper spectral inclusion**: for $m \ge 2$ and $\lambda \in \mathbb{R}$,
$\sigma(H_{m,\lambda}) \subseteq \overline{\bigcap_{n \ge 1} \bigcup_{k \ge n} \sigma_k}$. -/
theorem spectrum_gtmHamiltonian_subset_closure_iInter_iUnion {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    spectrum ℝ (gtmHamiltonian m lam) ⊆
      closure (⋂ n : {n : ℕ // 1 ≤ n}, ⋃ k ≥ n.1, sigmaSet m lam k) := by
  intro t ht; rw [Metric.mem_closure_iff]; intro ε hε
  have hex_step : ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ ∃ u v : ℝ, u < v ∧
      Set.Icc u v ∈ monotoneBandSet (tracePolyX m lam (2 * (r + 1))) ∧
      Set.Icc u v ⊆ sigmaSet m lam (2 * (r + 1)) ∧
      ∃ t_r ∈ Set.Icc u v, |t_r - t| ≤ ε / 4 := fun N ↦ by
    obtain ⟨r, hrN, t_r, ht_r_sig, ht_r_dist⟩ :=
      exists_mem_sigmaSet_near_of_mem_spectrum (by omega) ht (by positivity : 0 < ε / 4) N
    rw [← sUnion_monotoneBandSet_tracePolyX (by omega) lam (2 * (r + 1))] at ht_r_sig
    obtain ⟨I, hI, ht_r_I⟩ := ht_r_sig
    obtain ⟨u, v, huv, rfl, _, _⟩ := mem_monotoneBandSet_iff_strict.mp hI
    have hI_sub : Set.Icc u v ⊆ sigmaSet m lam (2 * (r + 1)) := by
      rw [← sUnion_monotoneBandSet_tracePolyX (by omega) lam (2 * (r + 1))]
      exact Set.subset_sUnion_of_mem hI
    exact ⟨r, hrN, u, v, huv, hI, hI_sub, t_r, ht_r_I, ht_r_dist⟩
  let rSeq : ℕ → ℕ := Nat.rec (Classical.choose (hex_step 0))
    fun _ prev ↦ Classical.choose (hex_step (prev + 1))
  have hrSeq_strictMono : StrictMono rSeq := strictMono_nat_of_lt_succ fun j ↦
    Nat.succ_le_iff.mp (Classical.choose_spec (hex_step (rSeq j + 1))).1
  have hu_ex : ∀ j : ℕ, ∃ u v : ℝ, u < v ∧
      Set.Icc u v ∈ monotoneBandSet (tracePolyX m lam (2 * (rSeq j + 1))) ∧
      Set.Icc u v ⊆ sigmaSet m lam (2 * (rSeq j + 1)) ∧
      ∃ t_j ∈ Set.Icc u v, |t_j - t| ≤ ε / 4 := fun j ↦ by
    rcases j with _ | j
    · exact (Classical.choose_spec (hex_step 0)).2
    · exact (Classical.choose_spec (hex_step (rSeq j + 1))).2
  let u : ℕ → ℝ := fun j ↦ Classical.choose (hu_ex j)
  let v : ℕ → ℝ := fun j ↦ Classical.choose (Classical.choose_spec (hu_ex j))
  have huv_prop : ∀ j : ℕ, u j < v j ∧
      Set.Icc (u j) (v j) ∈ monotoneBandSet (tracePolyX m lam (2 * (rSeq j + 1))) ∧
      Set.Icc (u j) (v j) ⊆ sigmaSet m lam (2 * (rSeq j + 1)) ∧
      ∃ t_j ∈ Set.Icc (u j) (v j), |t_j - t| ≤ ε / 4 := fun j ↦
    Classical.choose_spec (Classical.choose_spec (hu_ex j))
  by_cases hsmall : ∃ j : ℕ, v j - u j < ε / 2
  · obtain ⟨j, hj_len⟩ := hsmall; obtain ⟨_, hband, _, t_j, ht_j_I, ht_j_dist⟩ := huv_prop j
    have hy₀_mem : 2 * Real.cos (Real.pi / (m : ℝ)) ∈ Set.Icc (-2 : ℝ) 2 :=
      ⟨by linarith [Real.neg_one_le_cos (Real.pi / (m : ℝ))],
       by linarith [Real.cos_le_one (Real.pi / (m : ℝ))]⟩
    obtain ⟨s, hs_I, hs_eval⟩ := hband.2.2.symm ▸ hy₀_mem
    refine ⟨s, mem_iInter_sigmaSet_of_traceX_eq_two_mul_cos_pi_div hm
      (by omega : 1 ≤ 2 * (rSeq j + 1)) hs_eval, ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hst_j : |s - t_j| ≤ v j - u j := abs_le.mpr
      ⟨by linarith [hs_I.1, ht_j_I.2], by linarith [hs_I.2, ht_j_I.1]⟩
    linarith [abs_sub_le s t_j t, hst_j, ht_j_dist, hj_len]
  · push Not at hsmall
    let a : ℕ → ℝ := fun j ↦ max (u j) (t - ε / 2); let b : ℕ → ℝ := fun j ↦ min (v j) (t + ε / 2)
    have hab_prop : ∀ j : ℕ,
        a j ∈ Set.Icc (t - ε / 2) (t + ε / 2) ∧ b j ∈ Set.Icc (t - ε / 2) (t + ε / 2) ∧
        ε / 4 ≤ b j - a j ∧ Set.Icc (a j) (b j) ⊆ sigmaSet m lam (2 * (rSeq j + 1)) := fun j ↦ by
      obtain ⟨_, _, hsub, t_j, ht_j_I, ht_j_dist⟩ := huv_prop j
      have ht_j_bounds := abs_le.mp ht_j_dist
      have hlen : ε / 4 ≤ b j - a j := by
        dsimp only [a, b]
        rcases max_choice (u j) (t - ε / 2) with ha_eq | ha_eq <;>
          rcases min_choice (v j) (t + ε / 2) with hb_eq | hb_eq <;> rw [ha_eq, hb_eq]
        · linarith [hsmall j]
        · linarith [ht_j_I.1, ht_j_bounds.2]
        · linarith [ht_j_I.2, ht_j_bounds.1]
        · linarith
      exact ⟨⟨le_max_right _ _, max_le (by linarith [ht_j_I.1, ht_j_bounds.2]) (by linarith)⟩,
        ⟨le_min (by linarith [ht_j_I.2, ht_j_bounds.1]) (by linarith), min_le_right _ _⟩,
        hlen, fun x hx ↦ hsub ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩⟩
    obtain ⟨⟨a₀, b₀⟩, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun j ↦ (a j, b j))
        fun j ↦ ⟨(hab_prop j).1, (hab_prop j).2.1⟩
    have ha_lim : Tendsto (fun j ↦ a (φ j)) atTop (𝓝 a₀) :=
      (continuous_fst.tendsto (a₀, b₀)).comp hφ_lim
    have hb_lim : Tendsto (fun j ↦ b (φ j)) atTop (𝓝 b₀) :=
      (continuous_snd.tendsto (a₀, b₀)).comp hφ_lim
    have hab_gap : ε / 4 ≤ b₀ - a₀ := isClosed_Ici.mem_of_tendsto (hb_lim.sub ha_lim)
        (Eventually.of_forall fun j ↦ (hab_prop (φ j)).2.2.1)
    let s : ℝ := (a₀ + b₀) / 2
    obtain ⟨J₁, hJ₁⟩ :=
      (tendsto_order.mp ha_lim).2 s (by dsimp [s]; linarith) |>.exists_forall_of_atTop
    obtain ⟨J₂, hJ₂⟩ :=
      (tendsto_order.mp hb_lim).1 s (by dsimp [s]; linarith) |>.exists_forall_of_atTop
    have hs_in : s ∈ ⋂ n : {n : ℕ // 1 ≤ n}, ⋃ k ≥ n.1, sigmaSet m lam k := by
      rw [Set.mem_iInter]; intro ⟨n, _⟩; simp only [Set.mem_iUnion, exists_prop]
      let j := max (max J₁ J₂) n
      have hjn : n ≤ 2 * (rSeq (φ j) + 1) := by
        have h1 : n ≤ j := le_max_right (max J₁ J₂) n
        have h2 : j ≤ φ j := hφ_mono.id_le j
        have h3 : φ j ≤ rSeq (φ j) := hrSeq_strictMono.id_le (φ j)
        omega
      refine ⟨2 * (rSeq (φ j) + 1), hjn, (hab_prop (φ j)).2.2.2
        ⟨(hJ₁ j ((le_max_left J₁ J₂).trans (le_max_left _ _))).le,
         (hJ₂ j ((le_max_right J₁ J₂).trans (le_max_left _ _))).le⟩⟩
    have hs_closed : s ∈ Set.Icc (t - ε / 2) (t + ε / 2) :=
      isClosed_Icc.mem_of_tendsto (ha_lim.add hb_lim |>.div_const 2)
        (Eventually.of_forall fun j ↦ ⟨by linarith [(hab_prop (φ j)).1.1, (hab_prop (φ j)).2.1.1],
          by linarith [(hab_prop (φ j)).1.2, (hab_prop (φ j)).2.1.2]⟩)
    refine ⟨s, hs_in, ?_⟩
    rw [Real.dist_eq, abs_lt]; rw [Set.mem_Icc] at hs_closed
    exact ⟨by linarith [hs_closed.1, hε], by linarith [hs_closed.2, hε]⟩

/-- **Exact spectral identity `\eqref{sp}`**: for all $m \ge 2$ and $\lambda \in \mathbb{R}$,
$\sigma(H_{m,\lambda}) = \overline{\bigcap_{n \ge 1} \bigcup_{k \ge n} \sigma_k}$. -/
theorem spectrum_gtmHamiltonian_eq {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    spectrum ℝ (gtmHamiltonian m lam) =
      closure (⋂ n : {n : ℕ // 1 ≤ n}, ⋃ k ≥ n.1, sigmaSet m lam k) :=
  Set.Subset.antisymm (spectrum_gtmHamiltonian_subset_closure_iInter_iUnion hm lam)
    ((isCompact_spectrum_gtmHamiltonian m lam).isClosed.closure_subset_iff.mpr
      (iInter_iUnion_sigmaSet_subset_spectrum hm lam))

end Papers.arxiv_2202_08592
