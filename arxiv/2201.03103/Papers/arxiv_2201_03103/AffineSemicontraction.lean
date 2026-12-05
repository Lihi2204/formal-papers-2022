module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia De Pasquale, Kevin D. Smith,
   Francesco Bullo, Maria Elena Valcher, "Dual Seminorms, Ergodic Coefficients and
   Semicontraction Theory", arXiv:2201.03103 (v3), https://arxiv.org/abs/2201.03103. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03103.Duality
public import Papers.arxiv_2201_03103.InvarianceAndNL
public import Papers.arxiv_2201_03103.Preliminary

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.ConjExponents

/-!
# Strong Semicontractivity of Discrete- and Continuous-Time Affine Systems

Formalization of `Lemma \ref{general_lem}` (discrete-time affine averaging and flow systems) and
`Lemma \ref{general_lem_ct}` (continuous-time affine averaging and flow systems) from Section V of
`arXiv:2201.03103v3` (*Dual Seminorms, Ergodic Coefficients and Semicontraction Theory*),
together with an unbounded-matrix counterexample for  part 2 and explicit
joint non-vacuity witnesses under standard Lean axioms.

## Main declarations

* `dt_affine_averaging_semicontracting`, `dt_affine_flow_semicontracting`,
  `dt_affine_semicontracting`: strong one-step semicontractivity and
  $\rho^k$ trajectory bounds for discrete-time affine averaging and flow dynamics.
* `ct_affine_averaging_semicontracting`, `ct_affine_flow_semicontracting_of_mem`,
  `ct_affine_flow_semicontracting`, `ct_affine_semicontracting`: strong
  infinitesimal semicontractivity and $e^{-ct}$ trajectory bounds for continuous-time affine
  averaging and flow dynamics.
* `exists_not_ct_affine_flow_without_bounded`: counterexample showing literal
   part 2 fails without local boundedness of $A(t)$ on compact intervals
  $[0, t]$.
* `exists_dt_affine_semicontracting_witness`, `exists_ct_affine_semicontracting_witness`:
  nontrivial ($2 \le n$) joint non-vacuity witnesses satisfying all hypotheses of
  `dt_affine_semicontracting` and `ct_affine_semicontracting`.
-/

public section

open ENNReal Filter Matrix Set Submodule Topology
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2201_03103

/-! ### 1. Private calculus and matrix helpers -/

section Helpers

private lemma hasFDerivAt_matrix_mulVec_add {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v x : Fin n → ℝ) :
    HasFDerivAt (fun z : Fin n → ℝ ↦ M *ᵥ z + v)
      (Matrix.toLin' M).toContinuousLinearMap x := by
  simpa [Matrix.toLin'_apply] using
    ((Matrix.toLin' M).toContinuousLinearMap.hasFDerivAt (x := x)).add_const v

private lemma hasDerivAt_exp_const_mul (c τ : ℝ) :
    HasDerivAt (fun b : ℝ ↦ Real.exp (c * b)) (c * Real.exp (c * τ)) τ := by
  have hd := (Real.hasDerivAt_exp (c * τ)).comp τ ((hasDerivAt_id τ).const_mul c)
  change HasDerivAt (fun b : ℝ ↦ Real.exp (c * b)) (Real.exp (c * τ) * (c * 1)) τ at hd
  simpa [mul_comm] using hd

private lemma le_exp_mul_of_slope_bound {I : Set ℝ} (hI : Convex ℝ I) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u I) (hu_nonneg : ∀ τ ∈ I, 0 ≤ u τ) (α : ℝ)
    (hslope : ∀ τ ∈ I, ∃ L ≤ α, ∃ ψ : ℝ → ℝ,
      (∀ᶠ a in 𝓝[>] τ, slope u τ a ≤ ψ a) ∧ Tendsto ψ (𝓝[>] τ) (𝓝 (L * u τ)))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hle : t₀ ≤ t) :
    u t ≤ Real.exp (α * (t - t₀)) * u t₀ := by
  let g : ℝ → ℝ := fun a ↦ Real.exp (-α * a) * u a
  have hg_cont : ContinuousOn g I :=
    (Real.continuous_exp.comp (continuous_const_mul (-α))).continuousOn.mul hu_cont
  have hdini : ∀ τ ∈ I, 0 ≤ Real.upperRightDini (fun a ↦ -g a) τ := by
    intro τ hτ
    obtain ⟨L, hL, ψ, hψ_le, hψ_lim⟩ := hslope τ hτ
    let ξ : ℝ → ℝ :=
      fun a ↦ Real.exp (-α * a) * ψ a + slope (fun b ↦ Real.exp (-α * b)) τ a * u τ
    have hξ_le : ∀ᶠ a in 𝓝[>] τ, slope g τ a ≤ ξ a := by
      filter_upwards [hψ_le, self_mem_nhdsWithin] with a ha (hτa : τ < a)
      have hpos : 0 < a - τ := sub_pos.mpr hτa
      have hslope_eq : slope g τ a = Real.exp (-α * a) * slope u τ a +
          slope (fun b ↦ Real.exp (-α * b)) τ a * u τ := by
        simp only [slope_def_field, g]
        field_simp [hpos.ne']
        ring
      rw [hslope_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le) le_rfl
    have hξ_lim : Tendsto ξ (𝓝[>] τ)
        (𝓝 (Real.exp (-α * τ) * (L * u τ) + (-α) * Real.exp (-α * τ) * u τ)) :=
      (((hasDerivAt_exp_const_mul (-α) τ).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).mul hψ_lim).add
        (((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ)).mp
          (hasDerivAt_exp_const_mul (-α) τ).hasDerivWithinAt).mul_const (u τ))
    have hM_nonpos :
        Real.exp (-α * τ) * (L * u τ) + (-α) * Real.exp (-α * τ) * u τ ≤ 0 := by
      rw [show Real.exp (-α * τ) * (L * u τ) + (-α) * Real.exp (-α * τ) * u τ =
        Real.exp (-α * τ) * (L - α) * u τ by ring]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hL))
        (hu_nonneg τ hτ)
    have hle_lim := Filter.limsup_le_limsup (hξ_le.mono fun a ha ↦ EReal.coe_le_coe_iff.mpr ha)
    rw [(EReal.tendsto_coe.mpr hξ_lim).limsup_eq] at hle_lim
    rw [Real.upperRightDini_neg]
    exact EReal.neg_nonneg.mpr ((Real.lowerRightDini_le_upperRightDini g τ).trans
      (hle_lim.trans (EReal.coe_nonpos.mpr hM_nonpos)))
  have hle_g : g t ≤ g t₀ := neg_le_neg_iff.mp
    ((Real.monotoneOn_of_upperRightDini_nonneg_off_countable hI hg_cont.neg countable_empty
      fun τ hτ ↦ hdini τ hτ.1) ht₀ ht hle)
  have hexp : Real.exp (α * t) * g t ≤ Real.exp (α * t) * g t₀ :=
    mul_le_mul_of_nonneg_left hle_g (Real.exp_pos _).le
  calc u t = Real.exp (α * t) * g t := by
        dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (α * t) * g t₀ := hexp
    _ = Real.exp (α * (t - t₀)) * u t₀ := by
        dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add, show α * t + -α * t₀ = α * (t - t₀) by ring]

private lemma norm_slope_bound_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z : ℝ → E} {τ : ℝ} {v : E}
    (hz : HasDerivWithinAt z v (Set.Ioi τ) τ) :
    Tendsto (fun a ↦ ‖z a - z τ - (a - τ) • v‖ / (a - τ)) (𝓝[>] τ) (𝓝 0) := by
  have hdiff_lim : Tendsto (fun a ↦ ‖slope z τ a - v‖) (𝓝[>] τ) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ)).mp hz).sub
        (tendsto_const_nhds (x := v))).norm
  refine hdiff_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : τ < a)
  have hpos : 0 < a - τ := sub_pos.mpr ha
  rw [slope_def_module,
    show z a - z τ - (a - τ) • v = (a - τ) • ((a - τ)⁻¹ • (z a - z τ) - v) by
      rw [smul_sub, smul_inv_smul₀ hpos.ne'],
    norm_smul, Real.norm_of_nonneg hpos.le, mul_comm (a - τ),
    mul_div_cancel_right₀ _ hpos.ne']

private lemma hasDerivWithinAt_affine_sub {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) {x y : ℝ → Fin n → ℝ}
    (hx : IsCTSystemTrajectory (fun t z ↦ M t *ᵥ z + b t) x)
    (hy : IsCTSystemTrajectory (fun t z ↦ M t *ᵥ z + b t) y) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (fun a ↦ x a - y a) (M τ *ᵥ (x τ - y τ)) (Set.Ici 0) τ := by
  have hd := ((isCTSystemTrajectory_iff _ x).mp hx τ hτ).sub
    ((isCTSystemTrajectory_iff _ y).mp hy τ hτ)
  have hsub : (M τ *ᵥ x τ + b τ) - (M τ *ᵥ y τ + b τ) = M τ *ᵥ (x τ - y τ) := by
    rw [mulVec_sub]; abel
  rwa [hsub] at hd

end Helpers

/-! ### 2. Discrete-time affine systems -/

section DiscreteTimeAffine

/-- Discrete-time affine averaging systems (, part `\ref{invariance}`):
under $A(k) \mathcal{K} \subseteq \mathcal{K}$ and $\sup_k \tau_p(\mathcal{K}, A(k)) \le \rho
< 1$, the system $x(k + 1) = A(k) x(k) + b(k)$ is strongly one-step semicontracting with rate
$\rho$ in $\seminorm{\cdot}{\dist, q}$, and trajectories contract as
$\seminorm{x(k) - y(k)}{\dist, q} \le \rho^k \seminorm{x(0) - y(0)}{\dist, q}$. -/
theorem dt_affine_averaging_semicontracting {n : ℕ} (K : Submodule ℝ (Fin n → ℝ))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℝ) (ρ : ℝ)
    (hinv : ∀ k : ℕ, ∀ w ∈ K, A k *ᵥ w ∈ K)
    (hbound : ∀ k : ℕ, ergodicityCoeffLpSubspace p K (A k) ≤ ρ)
    (hρ : ρ < 1) :
    IsStronglyOneStepSemicontractingDT (distSeminorm q K) (fun k x ↦ A k *ᵥ x + b k)
      Set.univ ρ ∧
      ∀ x y : ℕ → Fin n → ℝ,
        IsDTSystemTrajectory (fun k z ↦ A k *ᵥ z + b k) x →
        IsDTSystemTrajectory (fun k z ↦ A k *ᵥ z + b k) y →
        ∀ k : ℕ, distSeminorm q K (x k - y k) ≤ ρ ^ k * distSeminorm q K (x 0 - y 0) := by
  let f : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k x ↦ A k *ᵥ x + b k
  have hind_eq : ∀ k : ℕ,
      inducedSeminorm (distSeminorm q K) (A k) = ergodicityCoeffLpSubspace p K (A k) := by
    intro k
    have hdual := ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist q p hpq.symm (hinv k)
    exact (hdual.1.trans hdual.2).symm
  have hρ0 : 0 ≤ ρ :=
    (inducedSeminorm_nonneg (distSeminorm q K) (A 0)).trans_eq (hind_eq 0) |>.trans (hbound 0)
  have hsemi : IsStronglyOneStepSemicontractingDT (distSeminorm q K) f Set.univ ρ := by
    rw [isStronglyOneStepSemicontractingDT_iff]
    refine ⟨hρ0, hρ, fun k x _ ↦ (hasFDerivAt_matrix_mulVec_add (A k) (b k) x).differentiableAt,
      fun k x _ ↦ ?_⟩
    rw [jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_matrix_mulVec_add (A k) (b k) x), hind_eq k]
    exact hbound k
  have hinv_f : ∀ k : ℕ,
      IsSubspaceInvariantOn (f k) (seminormKernel (distSeminorm q K)) Set.univ := by
    intro k
    rw [isSubspaceInvariantOn_iff]
    intro z _ w hw
    rw [seminormKernel_distSeminorm] at hw ⊢
    simpa [f, mulVec_add] using hinv k w hw
  exact ⟨hsemi, fun x y hx hy k ↦ dt_invariance_trajectory_bound_one_step hinv_f hsemi hx hy k⟩

/-- Discrete-time affine flow systems (, part `\ref{conservation}`):
under $A(k) \mathcal{K} \subseteq \mathcal{K}$ and $\sup_k \tau_p(\mathcal{K}, A(k)) \le \rho
< 1$, the system $x(k + 1) = A(k)^\top x(k) + b(k)$ is strongly one-step semicontracting with
rate $\rho$ in $\seminorm{\cdot}{\proj, p}$, and trajectories starting with
$x(0) - y(0) \in \mathcal{K}^\perp$ remain in $\mathcal{K}^\perp$ and satisfy
$\seminorm{x(k) - y(k)}{\proj, p} \le \rho^k \seminorm{x(0) - y(0)}{\proj, p}$. -/
theorem dt_affine_flow_semicontracting {n : ℕ} (K : Submodule ℝ (Fin n → ℝ))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℝ) (ρ : ℝ)
    (hinv : ∀ k : ℕ, ∀ w ∈ K, A k *ᵥ w ∈ K)
    (hbound : ∀ k : ℕ, ergodicityCoeffLpSubspace p K (A k) ≤ ρ)
    (hρ : ρ < 1) :
    IsStronglyOneStepSemicontractingDT (projSeminorm p K) (fun k x ↦ (A k)ᵀ *ᵥ x + b k)
      Set.univ ρ ∧
      ∀ x y : ℕ → Fin n → ℝ,
        IsDTSystemTrajectory (fun k z ↦ (A k)ᵀ *ᵥ z + b k) x →
        IsDTSystemTrajectory (fun k z ↦ (A k)ᵀ *ᵥ z + b k) y →
        x 0 - y 0 ∈ orthComplement K →
        ∀ k : ℕ, x k - y k ∈ orthComplement K ∧
          projSeminorm p K (x k - y k) ≤ ρ ^ k * projSeminorm p K (x 0 - y 0) := by
  let g : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k x ↦ (A k)ᵀ *ᵥ x + b k
  let q := ENNReal.conjExponent p
  have hq1 : Fact (1 ≤ q) := ⟨(ENNReal.HolderConjugate.conjExponent Fact.out).symm.one_le⟩
  have hpq : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hind_eq : ∀ k : ℕ,
      inducedSeminorm (projSeminorm p K) (A k)ᵀ = ergodicityCoeffLpSubspace p K (A k) :=
    fun k ↦ (ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist q p hpq.symm (hinv k)).1.symm
  have hρ0 : 0 ≤ ρ :=
    (inducedSeminorm_nonneg (projSeminorm p K) (A 0)ᵀ).trans_eq (hind_eq 0) |>.trans (hbound 0)
  have hsemi : IsStronglyOneStepSemicontractingDT (projSeminorm p K) g Set.univ ρ := by
    rw [isStronglyOneStepSemicontractingDT_iff]
    refine ⟨hρ0, hρ, fun k x _ ↦ (hasFDerivAt_matrix_mulVec_add (A k)ᵀ (b k) x).differentiableAt,
      fun k x _ ↦ ?_⟩
    rw [jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_matrix_mulVec_add (A k)ᵀ (b k) x), hind_eq k]
    exact hbound k
  refine ⟨hsemi, fun x y hx hy h0 k ↦ ?_⟩
  rw [isDTSystemTrajectory_iff] at hx hy
  induction k with
  | zero => exact ⟨h0, by simp⟩
  | succ k ih =>
      have hdiff : x (k + 1) - y (k + 1) = (A k)ᵀ *ᵥ (x k - y k) := by
        rw [hx k, hy k]
        simp only [mulVec_sub]
        abel
      have hAT_inv : ∀ u ∈ orthComplement K, (A k)ᵀ *ᵥ u ∈ orthComplement K :=
        (forall_mem_orthComplement_mulVec_iff (A k)ᵀ).mpr (by simpa using hinv k)
      have hmem_succ : x (k + 1) - y (k + 1) ∈ orthComplement K :=
        hdiff ▸ hAT_inv (x k - y k) ih.1
      have hmem_ker : x k - y k ∈ orthComplement (seminormKernel (projSeminorm p K)) := by
        simpa [seminormKernel_projSeminorm] using ih.1
      have hstep : projSeminorm p K (x (k + 1) - y (k + 1)) ≤
          ρ * projSeminorm p K (x k - y k) := by
        rw [hdiff]
        exact (inducedSeminorm_mulVec_le (projSeminorm p K) (A k)ᵀ hmem_ker).trans
          (mul_le_mul_of_nonneg_right (hind_eq k ▸ hbound k) (apply_nonneg _ _))
      refine ⟨hmem_succ, (hstep.trans (mul_le_mul_of_nonneg_left ih.2 hρ0)).trans_eq ?_⟩
      ring

/-- Combined Lemma  (`main.tex:1411–1459`): discrete-time affine averaging and
flow systems under $A(k)\mathcal{K} \subseteq \mathcal{K}$ and
$\sup_k \tau_p(\mathcal{K}, A(k)) \le \rho < 1$. -/
theorem dt_affine_semicontracting {n : ℕ} (K : Submodule ℝ (Fin n → ℝ))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℝ) (ρ : ℝ)
    (hinv : ∀ k : ℕ, ∀ w ∈ K, A k *ᵥ w ∈ K)
    (hbound : ∀ k : ℕ, ergodicityCoeffLpSubspace p K (A k) ≤ ρ)
    (hρ : ρ < 1) :
    (IsStronglyOneStepSemicontractingDT (distSeminorm q K) (fun k x ↦ A k *ᵥ x + b k)
        Set.univ ρ ∧
      ∀ x y : ℕ → Fin n → ℝ,
        IsDTSystemTrajectory (fun k z ↦ A k *ᵥ z + b k) x →
        IsDTSystemTrajectory (fun k z ↦ A k *ᵥ z + b k) y →
        ∀ k : ℕ, distSeminorm q K (x k - y k) ≤ ρ ^ k * distSeminorm q K (x 0 - y 0)) ∧
    (IsStronglyOneStepSemicontractingDT (projSeminorm p K) (fun k x ↦ (A k)ᵀ *ᵥ x + b k)
        Set.univ ρ ∧
      ∀ x y : ℕ → Fin n → ℝ,
        IsDTSystemTrajectory (fun k z ↦ (A k)ᵀ *ᵥ z + b k) x →
        IsDTSystemTrajectory (fun k z ↦ (A k)ᵀ *ᵥ z + b k) y →
        x 0 - y 0 ∈ orthComplement K →
        ∀ k : ℕ, x k - y k ∈ orthComplement K ∧
          projSeminorm p K (x k - y k) ≤ ρ ^ k * projSeminorm p K (x 0 - y 0)) :=
  ⟨dt_affine_averaging_semicontracting K p q hpq A b ρ hinv hbound hρ,
    dt_affine_flow_semicontracting K p A b ρ hinv hbound hρ⟩

end DiscreteTimeAffine

/-! ### 3. Continuous-time affine systems -/

section ContinuousTimeAffine

/-- Continuous-time affine averaging systems (, part
`\ref{invariance_ct}`): under $A(t) \mathcal{K} \subseteq \mathcal{K}$ and
$\mu_{\dist, p}(A(t)) \le -c < 0$, the system $\dot{x}(t) = A(t) x(t) + b(t)$ is strongly
infinitesimally semicontracting with rate $c$ in $\seminorm{\cdot}{\dist, p}$, and trajectories
contract as $\seminorm{x(t) - y(t)}{\dist, p} \le e^{-ct} \seminorm{x(0) - y(0)}{\dist, p}$. -/
theorem ct_affine_averaging_semicontracting {n : ℕ} (K : Submodule ℝ (Fin n → ℝ))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ) (c : ℝ)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, A t *ᵥ w ∈ K) (hc : 0 < c)
    (hmu : ∀ t : ℝ, 0 ≤ t → logSeminorm (distSeminorm p K) (A t) ≤ -c) :
    IsStronglySemicontractingCT (distSeminorm p K) (fun t x ↦ A t *ᵥ x + b t) Set.univ c ∧
      ∀ x y : ℝ → Fin n → ℝ,
        IsCTSystemTrajectory (fun t z ↦ A t *ᵥ z + b t) x →
        IsCTSystemTrajectory (fun t z ↦ A t *ᵥ z + b t) y →
        ∀ t : ℝ, 0 ≤ t →
          distSeminorm p K (x t - y t) ≤ Real.exp (-c * t) * distSeminorm p K (x 0 - y 0) := by
  let f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t x ↦ A t *ᵥ x + b t
  have hsemi : IsStronglySemicontractingCT (distSeminorm p K) f Set.univ c :=
    isStronglySemicontractingCT_of_hasFDerivAt hc
      (fun t _ x _ ↦ hasFDerivAt_matrix_mulVec_add (A t) (b t) x)
      (fun _ _ ↦ continuousOn_const)
      (fun t ht _ _ ↦ hmu t ht)
  have hinv_f : ∀ t : ℝ, 0 ≤ t →
      IsSubspaceInvariantOn (f t) (seminormKernel (distSeminorm p K)) Set.univ := by
    intro t ht
    rw [isSubspaceInvariantOn_iff]
    intro z _ w hw
    rw [seminormKernel_distSeminorm] at hw ⊢
    simpa [f, mulVec_add] using hinv t ht w hw
  exact ⟨hsemi, fun x y hx hy t ht ↦ ct_invariance_trajectory_bound hinv_f hsemi hx hy ht⟩

/-- Continuous-time affine flow systems (, part
`\ref{conservation_ct}`) assuming trajectory difference invariance $x(t) - y(t) \in
\mathcal{K}^\perp$: under $\mu_{\dist, p}(A(t)) \le -c < 0$, $\dot{x}(t) = A(t)^\top x(t) +
b(t)$ is strongly infinitesimally semicontracting with rate $c$ in $\seminorm{\cdot}{\proj, q}$,
and trajectories with $x(t) - y(t) \in \mathcal{K}^\perp$ for all $t \ge 0$ satisfy
$\seminorm{x(t) - y(t)}{\proj, q} \le e^{-ct} \seminorm{x(0) - y(0)}{\proj, q}$. -/
theorem ct_affine_flow_semicontracting_of_mem {n : ℕ} (K : Submodule ℝ (Fin n → ℝ))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ) (c : ℝ) (hc : 0 < c)
    (hmu : ∀ t : ℝ, 0 ≤ t → logSeminorm (distSeminorm p K) (A t) ≤ -c) :
    IsStronglySemicontractingCT (projSeminorm q K) (fun t x ↦ (A t)ᵀ *ᵥ x + b t) Set.univ c ∧
      ∀ x y : ℝ → Fin n → ℝ,
        IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) x →
        IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) y →
        (∀ t : ℝ, 0 ≤ t → x t - y t ∈ orthComplement K) →
        ∀ t : ℝ, 0 ≤ t →
          projSeminorm q K (x t - y t) ≤ Real.exp (-c * t) * projSeminorm q K (x 0 - y 0) := by
  let s := projSeminorm q K
  let g : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t x ↦ (A t)ᵀ *ᵥ x + b t
  have hlog : ∀ t : ℝ, 0 ≤ t → logSeminorm s (A t)ᵀ ≤ -c := fun t ht ↦ by
    simpa [s, logSeminorm_dist_eq_proj_transpose p q hpq K (A t)] using hmu t ht
  have hsemi : IsStronglySemicontractingCT s g Set.univ c :=
    isStronglySemicontractingCT_of_hasFDerivAt hc
      (fun t _ x _ ↦ hasFDerivAt_matrix_mulVec_add (A t)ᵀ (b t) x)
      (fun _ _ ↦ continuousOn_const)
      (fun t ht _ _ ↦ hlog t ht)
  refine ⟨hsemi, fun x y hx hy hmem t ht ↦ ?_⟩
  have hker : seminormKernel s ≠ ⊤ := hsemi.seminormKernel_ne_top ⟨0, trivial⟩
  have : Nontrivial (OrthSpace s) := nontrivial_orthSpace_of_ne_top hker
  let z : ℝ → OrthSpace s := fun τ ↦ toOrthSpace s (x τ - y τ)
  let u : ℝ → ℝ := fun τ ↦ s (x τ - y τ)
  have hu_eq : ∀ τ : ℝ, u τ = ‖z τ‖ := fun τ ↦ (norm_toOrthSpace s (x τ - y τ)).symm
  have hu_cont : ContinuousOn u (Set.Ici 0) :=
    (continuous_seminorm s).comp_continuousOn (hx.continuousOn.sub hy.continuousOn)
  let P_orth : (Fin n → ℝ) →L[ℝ] OrthSpace s :=
    LinearMap.mkContinuous
      { toFun := toOrthSpace s
        map_add' := fun a d ↦ OrthSpace.ext (by
          simp [val_toOrthSpace, perpProj_def, mulVec_add])
        map_smul' := fun r a ↦ OrthSpace.ext (by
          rw [RingHom.id_apply, val_smul_orthSpace, val_toOrthSpace, val_toOrthSpace,
            perpProj_def, perpProj_def, mulVec_smul]) }
      (∑ i : Fin n, s (Pi.single i 1))
      fun a ↦ by
        change ‖toOrthSpace s a‖ ≤ _
        rw [norm_toOrthSpace]
        exact seminorm_le_const_mul_norm s a
  have hbound_exp : u t ≤ Real.exp (-c * (t - 0)) * u 0 := by
    refine le_exp_mul_of_slope_bound (convex_Ici 0) hu_cont (fun τ _ ↦ apply_nonneg s _) (-c)
      (fun τ (hτ : 0 ≤ τ) ↦ ?_) (le_refl 0 : (0 : ℝ) ∈ Set.Ici 0) ht ht
    have hdiff_sub := hasDerivWithinAt_affine_sub (fun t ↦ (A t)ᵀ) b hx hy hτ
    have hz_deriv : HasDerivWithinAt z (projRestrictCLM s (A τ)ᵀ (z τ)) (Set.Ioi τ) τ := by
      have hsub_set : Set.Ioi τ ⊆ Set.Ici (0 : ℝ) := fun _ ha ↦ hτ.trans (le_of_lt ha)
      have h1 := (P_orth.hasFDerivAt.comp_hasDerivWithinAt τ hdiff_sub).mono hsub_set
      refine h1.congr_deriv (OrthSpace.ext ?_)
      have hval : (z τ).val = x τ - y τ := by
        rw [val_toOrthSpace, perpProj_def, seminormKernel_projSeminorm]
        exact orthProjMatrix_mulVec_of_mem_orthComplement (hmem τ hτ)
      change (toOrthSpace s ((A τ)ᵀ *ᵥ (x τ - y τ))).val = (projRestrictCLM s (A τ)ᵀ (z τ)).val
      rw [val_toOrthSpace, perpProj_def, projRestrictCLM_apply, hval]
    have hr_lim := norm_slope_bound_of_hasDerivWithinAt hz_deriv
    let v := projRestrictCLM s (A τ)ᵀ (z τ)
    let ψ : ℝ → ℝ := fun a ↦
      ((‖(1 : OrthSpace s →L[ℝ] OrthSpace s) + (a - τ) • projRestrictCLM s (A τ)ᵀ‖ - 1) /
        (a - τ)) * u τ + ‖z a - z τ - (a - τ) • v‖ / (a - τ)
    have hsub_t : Tendsto (fun a : ℝ ↦ a - τ) (𝓝[>] τ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(by simpa [sub_self] using (continuous_sub_right τ).tendsto τ :
            Tendsto (fun a : ℝ ↦ a - τ) (𝓝 τ) (𝓝 0)).mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with a (ha : τ < a); exact sub_pos.mpr ha⟩
    have htan : Tendsto
        (fun h : ℝ ↦
          (‖(1 : OrthSpace s →L[ℝ] OrthSpace s) + h • projRestrictCLM s (A τ)ᵀ‖ - 1) / h)
        (𝓝[>] 0) (𝓝 (logSeminorm s (A τ)ᵀ)) := by
      simpa [norm_one, logSeminorm_def] using
        NormedSpace.tendsto_norm_sub_div_nhdsGT_zero
          (1 : OrthSpace s →L[ℝ] OrthSpace s) (projRestrictCLM s (A τ)ᵀ)
    have hψ_lim : Tendsto ψ (𝓝[>] τ) (𝓝 (logSeminorm s (A τ)ᵀ * u τ)) := by
      have h1 := ((htan.comp hsub_t).mul_const (u τ)).add hr_lim
      rw [add_zero] at h1
      exact h1
    refine ⟨logSeminorm s (A τ)ᵀ, hlog τ hτ, ψ, ?_, hψ_lim⟩
    filter_upwards [self_mem_nhdsWithin] with a (ha : τ < a)
    have hpos : 0 < a - τ := sub_pos.mpr ha
    have hnorm_a : ‖z a‖ ≤
        ‖((1 : OrthSpace s →L[ℝ] OrthSpace s) + (a - τ) • projRestrictCLM s (A τ)ᵀ) (z τ)‖ +
          ‖z a - z τ - (a - τ) • v‖ := by
      have hsplit : z a = (z τ + (a - τ) • v) + (z a - z τ - (a - τ) • v) := by abel
      calc ‖z a‖ ≤ ‖z τ + (a - τ) • v‖ + ‖z a - z τ - (a - τ) • v‖ := by
            nth_rw 1 [hsplit]; exact norm_add_le _ _
        _ = ‖((1 : OrthSpace s →L[ℝ] OrthSpace s) + (a - τ) • projRestrictCLM s (A τ)ᵀ) (z τ)‖ +
              ‖z a - z τ - (a - τ) • v‖ := rfl
    have hop_le :
        ‖((1 : OrthSpace s →L[ℝ] OrthSpace s) + (a - τ) • projRestrictCLM s (A τ)ᵀ) (z τ)‖ ≤
          ‖(1 : OrthSpace s →L[ℝ] OrthSpace s) + (a - τ) • projRestrictCLM s (A τ)ᵀ‖ * u τ :=
      (ContinuousLinearMap.le_opNorm _ (z τ)).trans_eq (by rw [hu_eq τ])
    rw [slope_def_field, hu_eq a, hu_eq τ]
    have hnum : ‖z a‖ - ‖z τ‖ ≤
        (‖(1 : OrthSpace s →L[ℝ] OrthSpace s) + (a - τ) • projRestrictCLM s (A τ)ᵀ‖ - 1) * u τ +
          ‖z a - z τ - (a - τ) • v‖ := by linarith [hu_eq τ]
    have hdiv := div_le_div_of_nonneg_right hnum hpos.le
    refine hdiv.trans_eq ?_
    dsimp only [ψ]
    field_simp [hpos.ne']
  dsimp only [u, s] at hbound_exp
  simpa only [sub_zero] using hbound_exp

private lemma ct_affine_flow_mem_orthComplement {n : ℕ} (K : Submodule ℝ (Fin n → ℝ))
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → Fin n → ℝ}
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, A t *ᵥ w ∈ K)
    (hA_bdd : ∀ t : ℝ, 0 ≤ t → ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i j : Fin n, |A τ i j| ≤ M)
    {x y : ℝ → Fin n → ℝ}
    (hx : IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) x)
    (hy : IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) y)
    (h0 : x 0 - y 0 ∈ orthComplement K) {t : ℝ} (ht : 0 ≤ t) :
    x t - y t ∈ orthComplement K := by
  let P_par : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (Matrix.mulVecLin (1 - orthProjMatrix K)).toContinuousLinearMap
  let e : ℝ → Fin n → ℝ := fun τ ↦ parProj K (x τ - y τ)
  have he_eq : e = fun τ ↦ P_par (x τ - y τ) := funext fun τ ↦ by
    dsimp only [e]; rw [parProj_def]; rfl
  have he0 : e 0 = 0 := (parProj_eq_zero_iff K _).mpr h0
  have he_cont : ContinuousOn e (Set.Ici 0) :=
    he_eq ▸ P_par.continuous.comp_continuousOn (hx.continuousOn.sub hy.continuousOn)
  let L_mat : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    { toFun := fun M ↦ (Matrix.toLin' ((1 - orthProjMatrix K) * Mᵀ)).toContinuousLinearMap
      map_add' := fun X Y ↦ by ext1 v; simp [Matrix.toLin'_apply, transpose_add, Matrix.mul_add]
      map_smul' := fun r X ↦ by ext1 v; simp [Matrix.toLin'_apply, transpose_smul] }
  obtain ⟨M₀, hM₀⟩ := hA_bdd t ht
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hA_le : ∀ τ ∈ Set.Icc 0 t, ∀ i j : Fin n, |A τ i j| ≤ M :=
    fun τ hτ i j ↦ (hM₀ τ hτ i j).trans (le_max_left _ _)
  let C₁ : ℝ := ∑ i : Fin n, ∑ k : Fin n, |(1 - orthProjMatrix K) i k|
  have hC₁_nn : 0 ≤ C₁ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C : ℝ := (n : ℝ) * C₁ * M
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hC₁_nn) hM_nn
  have hL_bound : ∀ τ ∈ Set.Icc 0 t, ‖L_mat (A τ)‖ ≤ C := by
    intro τ hτ
    refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun w ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn (norm_nonneg w))]
    intro i
    change |(((1 - orthProjMatrix K) * (A τ)ᵀ) *ᵥ w) i| ≤ C * ‖w‖
    let g : Fin n → ℝ := fun i' ↦ ∑ k : Fin n, |(1 - orthProjMatrix K) i' k|
    have hrow_sum : (∑ k : Fin n, |(1 - orthProjMatrix K) i k|) ≤ C₁ :=
      Finset.single_le_sum (f := g)
        (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hentry : ∀ j : Fin n, |((1 - orthProjMatrix K) * (A τ)ᵀ) i j| ≤ C₁ * M := by
      intro j
      rw [Matrix.mul_apply]
      calc |∑ k : Fin n, (1 - orthProjMatrix K) i k * (A τ)ᵀ k j|
          ≤ ∑ k : Fin n, |(1 - orthProjMatrix K) i k * A τ j k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin n, |(1 - orthProjMatrix K) i k| * |A τ j k| := by
            refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
        _ ≤ ∑ k : Fin n, |(1 - orthProjMatrix K) i k| * M :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hA_le τ hτ j k) (abs_nonneg _)
        _ = (∑ k : Fin n, |(1 - orthProjMatrix K) i k|) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ C₁ * M := mul_le_mul_of_nonneg_right hrow_sum hM_nn
    calc |(((1 - orthProjMatrix K) * (A τ)ᵀ) *ᵥ w) i|
        = |∑ j : Fin n, ((1 - orthProjMatrix K) * (A τ)ᵀ) i j * w j| := by
          simp [mulVec, dotProduct]
      _ ≤ ∑ j : Fin n, |((1 - orthProjMatrix K) * (A τ)ᵀ) i j * w j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |((1 - orthProjMatrix K) * (A τ)ᵀ) i j| * ‖w j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin n, (C₁ * M) * ‖w‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hentry j) (norm_le_pi_norm w j) (norm_nonneg _)
              (mul_nonneg hC₁_nn hM_nn)
      _ = C * ‖w‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp only [C]
          ring
  have he_bound : ‖e t‖ ≤ Real.exp (C * (t - 0)) * ‖e 0‖ := by
    refine le_exp_mul_of_slope_bound (convex_Icc 0 t)
      (continuous_norm.comp_continuousOn (he_cont.mono Set.Icc_subset_Ici_self))
      (fun _ _ ↦ norm_nonneg _) C (fun τ (hτ : τ ∈ Set.Icc 0 t) ↦ ?_)
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    have hτ0 : 0 ≤ τ := hτ.1
    have hdiff_sub := hasDerivWithinAt_affine_sub (fun t ↦ (A t)ᵀ) b hx hy hτ0
    have hpar_perp :
        (1 - orthProjMatrix K) *ᵥ ((A τ)ᵀ *ᵥ perpProj K (x τ - y τ)) = 0 := by
      rw [← parProj_def, parProj_eq_zero_iff]
      have hAT_inv : ∀ u ∈ orthComplement K, (A τ)ᵀ *ᵥ u ∈ orthComplement K :=
        (forall_mem_orthComplement_mulVec_iff (A τ)ᵀ).mpr (by simpa using hinv τ hτ0)
      exact hAT_inv _ (perpProj_mem_orthComplement K (x τ - y τ))
    have he_deriv : HasDerivWithinAt e (L_mat (A τ) (e τ)) (Set.Ioi τ) τ := by
      have hsub_set : Set.Ioi τ ⊆ Set.Ici (0 : ℝ) := fun _ (ha : τ < _) ↦ hτ0.trans ha.le
      have h1 := (P_par.hasFDerivAt.comp_hasDerivWithinAt τ hdiff_sub).mono hsub_set
      have h1' : HasDerivWithinAt e (P_par ((A τ)ᵀ *ᵥ (x τ - y τ))) (Set.Ioi τ) τ := by
        rw [he_eq]
        exact h1
      refine h1'.congr_deriv ?_
      change (1 - orthProjMatrix K) *ᵥ ((A τ)ᵀ *ᵥ (x τ - y τ)) =
        ((1 - orthProjMatrix K) * (A τ)ᵀ) *ᵥ e τ
      nth_rw 1 [← parProj_add_perpProj K (x τ - y τ)]
      rw [mulVec_add, mulVec_add, hpar_perp, add_zero, ← mulVec_mulVec]
    have hr_lim := norm_slope_bound_of_hasDerivWithinAt he_deriv
    let v : Fin n → ℝ := L_mat (A τ) (e τ)
    have hv_le : ‖v‖ ≤ C * ‖e τ‖ :=
      (L_mat (A τ)).le_opNorm (e τ) |>.trans
        (mul_le_mul_of_nonneg_right (hL_bound τ hτ) (norm_nonneg _))
    let ψ : ℝ → ℝ := fun a ↦ C * ‖e τ‖ + ‖e a - e τ - (a - τ) • v‖ / (a - τ)
    have hψ_lim : Tendsto ψ (𝓝[>] τ) (𝓝 (C * ‖e τ‖)) := by
      simpa [ψ] using (tendsto_const_nhds (x := C * ‖e τ‖)).add hr_lim
    refine ⟨C, le_rfl, ψ, ?_, hψ_lim⟩
    filter_upwards [self_mem_nhdsWithin] with a (ha : τ < a)
    have hpos : 0 < a - τ := sub_pos.mpr ha
    have hnorm_a : ‖e a‖ ≤ ‖e τ‖ + (a - τ) * (C * ‖e τ‖) + ‖e a - e τ - (a - τ) • v‖ := by
      have hsplit : e a = (e τ + (a - τ) • v) + (e a - e τ - (a - τ) • v) := by abel
      calc ‖e a‖ ≤ ‖e τ + (a - τ) • v‖ + ‖e a - e τ - (a - τ) • v‖ := by
            nth_rw 1 [hsplit]; exact norm_add_le _ _
        _ ≤ (‖e τ‖ + ‖(a - τ) • v‖) + ‖e a - e τ - (a - τ) • v‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖e τ‖ + (a - τ) * ‖v‖ + ‖e a - e τ - (a - τ) • v‖ := by
            rw [norm_smul, Real.norm_of_nonneg hpos.le]
        _ ≤ ‖e τ‖ + (a - τ) * (C * ‖e τ‖) + ‖e a - e τ - (a - τ) • v‖ := by
            gcongr
    rw [slope_def_field]
    have hdiv := div_le_div_of_nonneg_right (by linarith :
      ‖e a‖ - ‖e τ‖ ≤ (a - τ) * (C * ‖e τ‖) + ‖e a - e τ - (a - τ) • v‖) hpos.le
    refine hdiv.trans_eq ?_
    dsimp only [ψ]
    field_simp [hpos.ne']
  rw [he0, norm_zero, mul_zero] at he_bound
  exact (parProj_eq_zero_iff K _).mp (norm_eq_zero.mp (le_antisymm he_bound (norm_nonneg _)))

/-- Continuous-time affine flow systems (, part
`\ref{conservation_ct}`) with $A$ locally bounded on compact intervals $[0, t]$: under
$A(t) \mathcal{K} \subseteq \mathcal{K}$ and $\mu_{\dist, p}(A(t)) \le -c < 0$, the system
$\dot{x}(t) = A(t)^\top x(t) + b(t)$ is strongly infinitesimally semicontracting with rate $c$
in $\seminorm{\cdot}{\proj, q}$, and any two trajectories with $x(0) - y(0) \in
\mathcal{K}^\perp$ satisfy $x(t) - y(t) \in \mathcal{K}^\perp$ and
$\seminorm{x(t) - y(t)}{\proj, q} \le e^{-ct} \seminorm{x(0) - y(0)}{\proj, q}$ for all
$t \ge 0$. -/
theorem ct_affine_flow_semicontracting {n : ℕ} (K : Submodule ℝ (Fin n → ℝ))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ) (c : ℝ)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, A t *ᵥ w ∈ K)
    (hA_bdd : ∀ t : ℝ, 0 ≤ t → ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i j : Fin n, |A τ i j| ≤ M)
    (hc : 0 < c)
    (hmu : ∀ t : ℝ, 0 ≤ t → logSeminorm (distSeminorm p K) (A t) ≤ -c) :
    IsStronglySemicontractingCT (projSeminorm q K) (fun t x ↦ (A t)ᵀ *ᵥ x + b t) Set.univ c ∧
      ∀ x y : ℝ → Fin n → ℝ,
        IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) x →
        IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) y →
        x 0 - y 0 ∈ orthComplement K →
        ∀ t : ℝ, 0 ≤ t → x t - y t ∈ orthComplement K ∧
          projSeminorm q K (x t - y t) ≤ Real.exp (-c * t) * projSeminorm q K (x 0 - y 0) := by
  have hbase := ct_affine_flow_semicontracting_of_mem K p q hpq A b c hc hmu
  refine ⟨hbase.1, fun x y hx hy h0 t ht ↦ ?_⟩
  have hmem : ∀ τ : ℝ, 0 ≤ τ → x τ - y τ ∈ orthComplement K :=
    fun τ hτ ↦ ct_affine_flow_mem_orthComplement K hinv hA_bdd hx hy h0 hτ
  exact ⟨hmem t ht, hbase.2 x y hx hy hmem t ht⟩

/-- Combined Lemma  (`main.tex:1849–1903`): continuous-time affine
averaging and flow systems under $A(t)\mathcal{K} \subseteq \mathcal{K}$, local boundedness of
$A$ on compact intervals $[0, t]$, and $\mu_{\dist, p}(A(t)) \le -c < 0$. -/
theorem ct_affine_semicontracting {n : ℕ} (K : Submodule ℝ (Fin n → ℝ))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ) (c : ℝ)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, A t *ᵥ w ∈ K)
    (hA_bdd : ∀ t : ℝ, 0 ≤ t → ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i j : Fin n, |A τ i j| ≤ M)
    (hc : 0 < c)
    (hmu : ∀ t : ℝ, 0 ≤ t → logSeminorm (distSeminorm p K) (A t) ≤ -c) :
    (IsStronglySemicontractingCT (distSeminorm p K) (fun t x ↦ A t *ᵥ x + b t) Set.univ c ∧
      ∀ x y : ℝ → Fin n → ℝ,
        IsCTSystemTrajectory (fun t z ↦ A t *ᵥ z + b t) x →
        IsCTSystemTrajectory (fun t z ↦ A t *ᵥ z + b t) y →
        ∀ t : ℝ, 0 ≤ t →
          distSeminorm p K (x t - y t) ≤ Real.exp (-c * t) * distSeminorm p K (x 0 - y 0)) ∧
    (IsStronglySemicontractingCT (projSeminorm q K) (fun t x ↦ (A t)ᵀ *ᵥ x + b t) Set.univ c ∧
      ∀ x y : ℝ → Fin n → ℝ,
        IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) x →
        IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) y →
        x 0 - y 0 ∈ orthComplement K →
        ∀ t : ℝ, 0 ≤ t → x t - y t ∈ orthComplement K ∧
          projSeminorm q K (x t - y t) ≤ Real.exp (-c * t) * projSeminorm q K (x 0 - y 0)) :=
  ⟨ct_affine_averaging_semicontracting K p A b c hinv hc hmu,
    ct_affine_flow_semicontracting K p q hpq A b c hinv hA_bdd hc hmu⟩

/-- Counterexample showing literal `Lemma \ref{general_lem_ct}` part 2 (`main.tex:1870–1878,
1885–1890`) fails without local boundedness of $t \mapsto A(t)$ on compact intervals $[0, t]$:
with $n = 2$, $\mathcal{K} = \langle \mathbf{1}_2 \rangle$, $p = q = 2$, $c = 2$, and
unbounded $m(t) = 2 / t$ ($t \neq 0$, $m(0) = 0$) giving $A(t) \mathbf{1}_2 = m(t)\mathbf{1}_2$
and $A(t) v = \mathbf{1}_2 - 2 v$ ($v = (1, -1)$), we have $A(t)\mathcal{K} \subseteq
\mathcal{K}$ and $\mu_{\dist, 2}(A(t)) \le -2$ for all $t \ge 0$, yet there exist differentiable
trajectories of $\dot{x} = A(t)^\top x$ with $x(0) - y(0) \in \mathcal{K}^\perp \setminus \{0\}$
such that $x(1) - y(1) \notin \mathcal{K}^\perp$ and
$\seminorm{x(1) - y(1)}{\proj, 2} > e^{-2} \seminorm{x(0) - y(0)}{\proj, 2}$. -/
theorem exists_not_ct_affine_flow_without_bounded :
    ∃ (n : ℕ) (K : Submodule ℝ (Fin n → ℝ)) (p q : ℝ≥0∞)
      (_ : Fact (1 ≤ p)) (_ : Fact (1 ≤ q))
      (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ) (c : ℝ)
      (x y : ℝ → Fin n → ℝ),
      2 ≤ n ∧ ENNReal.HolderConjugate p q ∧
      (∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, A t *ᵥ w ∈ K) ∧
      0 < c ∧
      (∀ t : ℝ, 0 ≤ t → logSeminorm (distSeminorm p K) (A t) ≤ -c) ∧
      IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) x ∧
      IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) y ∧
      x 0 - y 0 ∈ orthComplement K ∧
      0 < projSeminorm q K (x 0 - y 0) ∧
      x 1 - y 1 ∉ orthComplement K ∧
      Real.exp (-c * 1) * projSeminorm q K (x 0 - y 0) < projSeminorm q K (x 1 - y 1) := by
  let K : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {onesVec 2}
  let v : Fin 2 → ℝ := ![(1 : ℝ), -1]
  let m : ℝ → ℝ := fun t ↦ if t = 0 then 0 else 2 / t
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    !![(m t - 1) / 2, (m t + 1) / 2; (m t + 3) / 2, (m t - 3) / 2]
  let b : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  let β : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t + (1 / 4 : ℝ) + (3 / 4 : ℝ) * Real.exp (-2 * t)
  let x : ℝ → Fin 2 → ℝ := fun t ↦ (t ^ 2) • onesVec 2 + β t • v
  let y : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  have h2_fact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h22 : ENNReal.HolderConjugate 2 2 :=
    ENNReal.holderConjugate_coe_iff.mpr NNReal.HolderConjugate.two_two
  have hA_ones : ∀ t : ℝ, A t *ᵥ onesVec 2 = m t • onesVec 2 := by
    intro t; ext i; fin_cases i <;>
      simp [A, onesVec_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hAT_ones : ∀ t : ℝ, (A t)ᵀ *ᵥ onesVec 2 = m t • onesVec 2 + v := by
    intro t; ext i; fin_cases i <;>
      simp [A, v, onesVec_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hAT_v : ∀ t : ℝ, (A t)ᵀ *ᵥ v = (-2 : ℝ) • v := by
    intro t; ext i; fin_cases i <;>
      simp [A, v, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hinv : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, A t *ᵥ w ∈ K := by
    intro t _ w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [mulVec_smul, hA_ones t, smul_smul]
    exact K.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
  have hvO : v ∈ orthComplement K := by
    rw [mem_orthComplement_iff]; intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [v, dotProduct, Fin.sum_univ_two]
  have hv_not_mem : v ∉ K := by
    intro hm; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    have h0 := congrFun ha 0; have h1 := congrFun ha 1
    simp [v] at h0 h1; linarith
  have hker_proj : seminormKernel (projSeminorm 2 K) ≠ ⊤ := by
    rw [seminormKernel_projSeminorm]; exact fun h ↦ hv_not_mem (h ▸ Submodule.mem_top)
  have hlog : ∀ t : ℝ, 0 ≤ t → logSeminorm (distSeminorm 2 K) (A t) ≤ -2 := by
    intro t _
    rw [logSeminorm_dist_eq_proj_transpose 2 2 h22 K (A t)]
    have hclm : projRestrictCLM (projSeminorm 2 K) (1 + (1 / 4 : ℝ) • (A t)ᵀ) =
        (1 / 2 : ℝ) • (1 : OrthSpace (projSeminorm 2 K) →L[ℝ] OrthSpace (projSeminorm 2 K)) := by
      ext1 z; apply OrthSpace.ext
      have hzO : z.val ∈ orthComplement K := by
        simpa [seminormKernel_projSeminorm] using z.mem
      have hz_sum : z.val 0 + z.val 1 = 0 := by
        have hd := (mem_orthComplement_iff.mp hzO) (onesVec 2)
          (Submodule.subset_span (Set.mem_singleton _))
        simpa [dotProduct, Fin.sum_univ_two] using hd
      have hz1 : z.val 1 = -z.val 0 := by linarith
      have hAz : (A t)ᵀ *ᵥ z.val = (-2 : ℝ) • z.val := by
        ext i; fin_cases i <;>
          simp [A, mulVec, dotProduct, Fin.sum_univ_two, hz1] <;> ring
      have h14z : (1 + (1 / 4 : ℝ) • (A t)ᵀ) *ᵥ z.val = (1 / 2 : ℝ) • z.val := by
        calc (1 + (1 / 4 : ℝ) • (A t)ᵀ) *ᵥ z.val
            = (1 : ℝ) • z.val + (1 / 4 : ℝ) • ((-2 : ℝ) • z.val) := by
              rw [add_mulVec, one_mulVec, one_smul, smul_mulVec, hAz]
          _ = (1 / 2 : ℝ) • z.val := by rw [smul_smul, ← add_smul]; norm_num
      rw [projRestrictCLM_apply, h14z, seminormKernel_projSeminorm,
        orthProjMatrix_mulVec_of_mem_orthComplement ((orthComplement K).smul_mem _ hzO)]
      rfl
    have : Nontrivial (OrthSpace (projSeminorm 2 K)) := nontrivial_orthSpace_of_ne_top hker_proj
    have hind : inducedSeminorm (projSeminorm 2 K) (1 + (1 / 4 : ℝ) • (A t)ᵀ) = 1 / 2 := by
      rw [inducedSeminorm_eq_opNorm, hclm, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_one, mul_one]
    exact (logSeminorm_le_div hker_proj (A t)ᵀ (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq (by
      rw [hind]; norm_num)
  have hx_traj : IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) x := by
    refine isCTSystemTrajectory_of_hasDerivAt fun t _ ↦ ?_
    have hα : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t) using 1
      · ext τ; ring
      · ring
    have hβ_poly : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ ^ 2 - (1 / 2 : ℝ) * τ + (1 / 4 : ℝ))
        (t - (1 / 2 : ℝ)) t := by
      have h1 := (hα.const_mul (1 / 2 : ℝ)).sub ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))
      exact (h1.add (hasDerivAt_const t (1 / 4 : ℝ))).congr_deriv (by ring)
    have hβ : HasDerivAt β (t - (1 / 2 : ℝ) - (3 / 2 : ℝ) * Real.exp (-2 * t)) t := by
      have h2 := hβ_poly.add ((hasDerivAt_exp_const_mul (-2) t).const_mul (3 / 4 : ℝ))
      exact h2.congr_deriv (by ring)
    have ht2m : t ^ 2 * m t = 2 * t := by
      by_cases ht0 : t = 0
      · simp [m, ht0]
      · dsimp only [m]
        simp [ht0]
        field_simp
    refine ((hα.smul_const (onesVec 2)).add (hβ.smul_const v)).congr_deriv ?_
    dsimp only [b, x]
    rw [mulVec_add, mulVec_smul, mulVec_smul, hAT_ones t, hAT_v t, add_zero, smul_add, smul_smul,
      smul_smul, ht2m, add_assoc, ← add_smul]
    congr 2
    dsimp only [β]
    ring
  have hy_traj : IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) y :=
    isCTSystemTrajectory_of_hasDerivAt fun t _ ↦ by
      simpa [y, b] using hasDerivAt_const t (0 : Fin 2 → ℝ)
  have hxy0 : x 0 - y 0 = v := by
    have hβ0 : β 0 = 1 := by
      dsimp only [β]
      rw [show (-2 : ℝ) * 0 = 0 by norm_num, Real.exp_zero]
      norm_num
    ext i
    dsimp only [x, y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hβ0, Pi.zero_apply]
    ring
  have hproj0_pos : 0 < projSeminorm 2 K (x 0 - y 0) := by
    rw [hxy0, projSeminorm_apply, orthProjMatrix_mulVec_of_mem_orthComplement hvO,
      PiLp.norm_eq_of_L2]
    exact Real.sqrt_pos.mpr (by simp [v, Fin.sum_univ_two])
  have hx1_not_mem : x 1 - y 1 ∉ orthComplement K := by
    intro hmem
    have hd := (mem_orthComplement_iff.mp hmem) (onesVec 2)
      (Submodule.subset_span (Set.mem_singleton _))
    have hx1 : x 1 - y 1 = onesVec 2 + β 1 • v := by simp [x, y]
    have h11 : dotProduct (onesVec 2) (onesVec 2) = 2 := by
      rw [dotProduct, Fin.sum_univ_two]; norm_num [onesVec_apply]
    have h1v : dotProduct (onesVec 2) v = 0 := by
      rw [dotProduct, Fin.sum_univ_two]; norm_num [v, onesVec_apply]
    have hval : dotProduct (onesVec 2) (x 1 - y 1) = 2 := by
      rw [hx1, dotProduct_add, dotProduct_smul, h11, h1v, smul_zero, add_zero]
    linarith
  have hones_ker : projSeminorm 2 K (onesVec 2) = 0 :=
    mem_seminormKernel_iff.mp
      (by rw [seminormKernel_projSeminorm]; exact Submodule.subset_span (Set.mem_singleton _))
  have hproj1_eq : projSeminorm 2 K (x 1 - y 1) = β 1 * projSeminorm 2 K (x 0 - y 0) := by
    have hx1 : x 1 - y 1 = onesVec 2 + β 1 • v := by simp [x, y]
    have hle1 : projSeminorm 2 K (x 1 - y 1) ≤ projSeminorm 2 K (β 1 • v) := by
      rw [hx1]
      calc projSeminorm 2 K (onesVec 2 + β 1 • v)
          ≤ projSeminorm 2 K (onesVec 2) + projSeminorm 2 K (β 1 • v) := map_add_le_add _ _ _
        _ = projSeminorm 2 K (β 1 • v) := by rw [hones_ker, zero_add]
    have hle2 : projSeminorm 2 K (β 1 • v) ≤ projSeminorm 2 K (x 1 - y 1) := by
      have hsplit : β 1 • v = (x 1 - y 1) + (-onesVec 2) := by rw [hx1]; abel
      calc projSeminorm 2 K (β 1 • v)
          ≤ projSeminorm 2 K (x 1 - y 1) + projSeminorm 2 K (-onesVec 2) := by
            rw [hsplit]; exact map_add_le_add _ _ _
        _ = projSeminorm 2 K (x 1 - y 1) := by rw [map_neg_eq_map, hones_ker, add_zero]
    have hβ1_pos : 0 < β 1 := by
      have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
      dsimp only [β]
      norm_num
      linarith
    rw [le_antisymm hle1 hle2, map_smul_eq_mul, Real.norm_of_nonneg hβ1_pos.le, hxy0]
  have hproj1_gt :
      Real.exp (-2 * 1) * projSeminorm 2 K (x 0 - y 0) < projSeminorm 2 K (x 1 - y 1) := by
    have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hcoeff : Real.exp (-2 * 1) < β 1 := by
      dsimp only [β]
      norm_num
      linarith
    rw [hproj1_eq]
    exact mul_lt_mul_of_pos_right hcoeff hproj0_pos
  exact ⟨2, K, 2, 2, h2_fact, h2_fact, A, b, 2, x, y,
    le_rfl, h22, hinv, by norm_num, hlog, hx_traj, hy_traj, hxy0 ▸ hvO, hproj0_pos,
    hx1_not_mem, hproj1_gt⟩

end ContinuousTimeAffine

/-! ### 4. Joint standing-hypothesis non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Nontrivial ($2 \le n$) joint non-vacuity witness satisfying all hypotheses of
`dt_affine_semicontracting` with $n = 2$, $\mathcal{K} = \langle \mathbf{1}_2 \rangle$,
$p = 1$, $q = \infty$, $\rho = 1 / 3 < 1$, nonzero affine term, and distinct contracting
trajectories. -/
theorem exists_dt_affine_semicontracting_witness :
    ∃ (n : ℕ) (K : Submodule ℝ (Fin n → ℝ)) (p q : ℝ≥0∞)
      (_ : Fact (1 ≤ p)) (_ : Fact (1 ≤ q))
      (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℝ) (ρ : ℝ)
      (x y : ℕ → Fin n → ℝ),
      2 ≤ n ∧ ENNReal.HolderConjugate p q ∧
      (∀ k : ℕ, ∀ w ∈ K, A k *ᵥ w ∈ K) ∧
      (∀ k : ℕ, ergodicityCoeffLpSubspace p K (A k) ≤ ρ) ∧ ρ < 1 ∧
      IsDTSystemTrajectory (fun k z ↦ A k *ᵥ z + b k) x ∧
      IsDTSystemTrajectory (fun k z ↦ A k *ᵥ z + b k) y ∧
      IsDTSystemTrajectory (fun k z ↦ (A k)ᵀ *ᵥ z + b k) x ∧
      IsDTSystemTrajectory (fun k z ↦ (A k)ᵀ *ᵥ z + b k) y ∧
      x 0 - y 0 ∈ orthComplement K ∧
      0 < distSeminorm q K (x 0 - y 0) ∧
      0 < projSeminorm p K (x 0 - y 0) := by
  let K : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {onesVec 2}
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(2 / 3 : ℝ), 1 / 3; 1 / 3, 2 / 3]
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A₀
  let v : Fin 2 → ℝ := ![(1 : ℝ), -1]
  let b : ℕ → Fin 2 → ℝ := fun _ ↦ v
  let x : ℕ → Fin 2 → ℝ := fun k ↦ ((3 / 2 : ℝ) + (1 / 3 : ℝ) ^ k) • v
  let y : ℕ → Fin 2 → ℝ := fun _ ↦ (3 / 2 : ℝ) • v
  have hA₀_symm : A₀ᵀ = A₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  have hA₀_ones : A₀ *ᵥ onesVec 2 = onesVec 2 := by
    ext i; fin_cases i <;> norm_num [A₀, onesVec_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hA₀_v : A₀ *ᵥ v = (1 / 3 : ℝ) • v := by
    ext i; fin_cases i <;> norm_num [A₀, v, mulVec, dotProduct, Fin.sum_univ_two]
  have hinv : ∀ k : ℕ, ∀ w ∈ K, A k *ᵥ w ∈ K := by
    intro k w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact Submodule.mem_span_singleton.mpr ⟨c, by dsimp [A]; rw [mulVec_smul, hA₀_ones]⟩
  have hbound : ∀ k : ℕ, ergodicityCoeffLpSubspace 1 K (A k) ≤ 1 / 3 := by
    intro k
    rw [ergodicityCoeffLpSubspace_def]
    refine csSup_le ⟨0, 0, by simp, (orthComplement K).zero_mem, by simp⟩ ?_
    rintro r ⟨z, hz1, hzO, rfl⟩
    have hz_sum : z 0 + z 1 = 0 := by
      have hd := (mem_orthComplement_iff.mp hzO) (onesVec 2)
        (Submodule.subset_span (Set.mem_singleton _))
      simpa [dotProduct, Fin.sum_univ_two] using hd
    have hz_norm : |z 0| + |z 1| ≤ 1 := by
      rw [PiLp.norm_eq_of_L1] at hz1; simpa [Real.norm_eq_abs, Fin.sum_univ_two] using hz1
    have hz1_eq : z 1 = -z 0 := by linarith
    have hAz0 : (A₀ᵀ *ᵥ z) 0 = (1 / 3 : ℝ) * z 0 := by
      rw [hA₀_symm]; simp [A₀, mulVec, dotProduct, Fin.sum_univ_two, hz1_eq]; ring
    have hAz1 : (A₀ᵀ *ᵥ z) 1 = -(1 / 3 : ℝ) * z 0 := by
      rw [hA₀_symm]; simp [A₀, mulVec, dotProduct, Fin.sum_univ_two, hz1_eq]; ring
    have hval : ‖WithLp.toLp 1 (A₀ᵀ *ᵥ z)‖ = (1 / 3 : ℝ) * (|z 0| + |z 1|) := by
      rw [PiLp.norm_eq_of_L1]
      simp only [Real.norm_eq_abs, Fin.sum_univ_two, hAz0, hAz1, hz1_eq, abs_neg, neg_mul]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      ring
    dsimp [A]; rw [hval]; linarith
  have hx_traj : IsDTSystemTrajectory (fun k z ↦ A k *ᵥ z + b k) x := by
    rw [isDTSystemTrajectory_iff]; intro k; dsimp [A, b, x]
    rw [mulVec_smul, hA₀_v, smul_smul]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hy_traj : IsDTSystemTrajectory (fun k z ↦ A k *ᵥ z + b k) y := by
    rw [isDTSystemTrajectory_iff]; intro k; dsimp [A, b, y]
    rw [mulVec_smul, hA₀_v, smul_smul]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hxy0 : x 0 - y 0 = v := by ext i; simp [x, y]; ring
  have hvO : v ∈ orthComplement K := by
    rw [mem_orthComplement_iff]; intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [v, dotProduct, Fin.sum_univ_two]
  have hdist_pos : 0 < distSeminorm ∞ K (x 0 - y 0) := by
    rw [hxy0]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_distSeminorm_iff.mpr fun u hu ↦ ?_)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hpt : ∀ i : Fin 2, |v i - c| ≤ ‖WithLp.toLp ∞ (v - c • onesVec 2)‖ := fun i ↦ by
      simpa [PiLp.toLp_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp ∞ (v - c • onesVec 2)) i
    have h0' := hpt 0; have h1' := hpt 1
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at h0' h1'
    linarith [le_abs_self (1 - c), neg_le_abs (-1 - c)]
  have hproj_pos : 0 < projSeminorm 1 K (x 0 - y 0) := by
    rw [hxy0, projSeminorm_apply, orthProjMatrix_mulVec_of_mem_orthComplement hvO,
      PiLp.norm_eq_of_L1]
    simp [v, Real.norm_eq_abs, Fin.sum_univ_two]
  refine ⟨2, K, 1, ∞, inferInstance, inferInstance, A, b, 1 / 3, x, y,
    le_rfl, ENNReal.HolderConjugate.one_top, hinv, hbound, by norm_num,
    hx_traj, hy_traj, by simpa [A, hA₀_symm] using hx_traj,
    by simpa [A, hA₀_symm] using hy_traj, hxy0 ▸ hvO, hdist_pos, hproj_pos⟩

/-- Nontrivial ($2 \le n$) joint non-vacuity witness satisfying all hypotheses of
`ct_affine_semicontracting` with $n = 2$, $\mathcal{K} = \langle \mathbf{1}_2 \rangle$,
$p = q = 2$, $c = 2 > 0$, $A(t) = -\begin{bmatrix} 1 & -1 \\ -1 & 1 \end{bmatrix}$,
nonzero affine term, and concrete $e^{-2t}$-contracting trajectories. -/
theorem exists_ct_affine_semicontracting_witness :
    ∃ (n : ℕ) (K : Submodule ℝ (Fin n → ℝ)) (p q : ℝ≥0∞)
      (_ : Fact (1 ≤ p)) (_ : Fact (1 ≤ q))
      (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ) (c : ℝ)
      (x y : ℝ → Fin n → ℝ),
      2 ≤ n ∧ ENNReal.HolderConjugate p q ∧
      (∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, A t *ᵥ w ∈ K) ∧
      (∀ t : ℝ, 0 ≤ t → ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i j : Fin n, |A τ i j| ≤ M) ∧
      0 < c ∧
      (∀ t : ℝ, 0 ≤ t → logSeminorm (distSeminorm p K) (A t) ≤ -c) ∧
      IsCTSystemTrajectory (fun t z ↦ A t *ᵥ z + b t) x ∧
      IsCTSystemTrajectory (fun t z ↦ A t *ᵥ z + b t) y ∧
      IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) x ∧
      IsCTSystemTrajectory (fun t z ↦ (A t)ᵀ *ᵥ z + b t) y ∧
      x 0 - y 0 ∈ orthComplement K ∧
      0 < distSeminorm p K (x 0 - y 0) ∧
      0 < projSeminorm q K (x 0 - y 0) := by
  let K : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {onesVec 2}
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := -!![(1 : ℝ), -1; -1, 1]
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A₀
  let v : Fin 2 → ℝ := ![(1 : ℝ), -1]
  let b : ℝ → Fin 2 → ℝ := fun _ ↦ (2 : ℝ) • v
  let x : ℝ → Fin 2 → ℝ := fun t ↦ (1 + Real.exp (-2 * t)) • v
  let y : ℝ → Fin 2 → ℝ := fun _ ↦ v
  have h2_fact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h22 : ENNReal.HolderConjugate 2 2 :=
    ENNReal.holderConjugate_coe_iff.mpr NNReal.HolderConjugate.two_two
  have hA₀_symm : A₀ᵀ = A₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  have hA₀_ones : A₀ *ᵥ onesVec 2 = 0 := by
    ext i; fin_cases i <;> norm_num [A₀, onesVec_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hA₀_v : A₀ *ᵥ v = (-2 : ℝ) • v := by
    ext i; fin_cases i <;> norm_num [A₀, v, mulVec, dotProduct, Fin.sum_univ_two]
  have hinv : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, A t *ᵥ w ∈ K := by
    intro t _ w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    dsimp [A]; rw [mulVec_smul, hA₀_ones, smul_zero]; exact K.zero_mem
  have hvO : v ∈ orthComplement K := by
    rw [mem_orthComplement_iff]; intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [v, dotProduct, Fin.sum_univ_two]
  have hv_not_mem : v ∉ K := by
    intro hm; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    have h0 := congrFun ha 0; have h1 := congrFun ha 1
    simp [v] at h0 h1; linarith
  have hker_proj : seminormKernel (projSeminorm 2 K) ≠ ⊤ := by
    rw [seminormKernel_projSeminorm]; exact fun h ↦ hv_not_mem (h ▸ Submodule.mem_top)
  have hlog : ∀ t : ℝ, 0 ≤ t → logSeminorm (distSeminorm 2 K) (A t) ≤ -2 := by
    intro t _; dsimp [A]
    rw [logSeminorm_dist_eq_proj_transpose 2 2 h22 K A₀, hA₀_symm]
    have hclm : projRestrictCLM (projSeminorm 2 K) (1 + (1 / 4 : ℝ) • A₀) =
        (1 / 2 : ℝ) • (1 : OrthSpace (projSeminorm 2 K) →L[ℝ] OrthSpace (projSeminorm 2 K)) := by
      ext1 z; apply OrthSpace.ext
      have hzO : z.val ∈ orthComplement K := by
        simpa [seminormKernel_projSeminorm] using z.mem
      have hz_sum : z.val 0 + z.val 1 = 0 := by
        have hd := (mem_orthComplement_iff.mp hzO) (onesVec 2)
          (Submodule.subset_span (Set.mem_singleton _))
        simpa [dotProduct, Fin.sum_univ_two] using hd
      have hz1 : z.val 1 = -z.val 0 := by linarith
      have hAz : A₀ *ᵥ z.val = (-2 : ℝ) • z.val := by
        ext i; fin_cases i <;> simp [A₀, mulVec, dotProduct, Fin.sum_univ_two, hz1] <;> ring
      have h14z : (1 + (1 / 4 : ℝ) • A₀) *ᵥ z.val = (1 / 2 : ℝ) • z.val := by
        calc (1 + (1 / 4 : ℝ) • A₀) *ᵥ z.val
            = (1 : ℝ) • z.val + (1 / 4 : ℝ) • ((-2 : ℝ) • z.val) := by
              rw [add_mulVec, one_mulVec, one_smul, smul_mulVec, hAz]
          _ = (1 / 2 : ℝ) • z.val := by rw [smul_smul, ← add_smul]; norm_num
      rw [projRestrictCLM_apply, h14z, seminormKernel_projSeminorm,
        orthProjMatrix_mulVec_of_mem_orthComplement ((orthComplement K).smul_mem _ hzO)]
      rfl
    have : Nontrivial (OrthSpace (projSeminorm 2 K)) := nontrivial_orthSpace_of_ne_top hker_proj
    have hind : inducedSeminorm (projSeminorm 2 K) (1 + (1 / 4 : ℝ) • A₀) = 1 / 2 := by
      rw [inducedSeminorm_eq_opNorm, hclm, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_one, mul_one]
    exact (logSeminorm_le_div hker_proj A₀ (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq (by
      rw [hind]; norm_num)
  have hx_traj : IsCTSystemTrajectory (fun t z ↦ A t *ᵥ z + b t) x := by
    refine isCTSystemTrajectory_of_hasDerivAt fun t _ ↦ ?_
    have hcoeff : HasDerivAt (fun τ : ℝ ↦ 1 + Real.exp (-2 * τ))
        (0 + -2 * Real.exp (-2 * t)) t :=
      (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_exp_const_mul (-2) t)
    rw [zero_add] at hcoeff
    refine (hcoeff.smul_const v).congr_deriv ?_
    dsimp [A, b, x]; rw [mulVec_smul, hA₀_v, smul_smul, ← add_smul]; congr 1; ring
  have hy_traj : IsCTSystemTrajectory (fun t z ↦ A t *ᵥ z + b t) y := by
    refine isCTSystemTrajectory_of_hasDerivAt fun t _ ↦ ?_
    have hrhs : A t *ᵥ y t + b t = 0 := by
      dsimp [A, b, y]; rw [hA₀_v, ← add_smul]; norm_num
    simpa [y, hrhs] using hasDerivAt_const t v
  have hxy0 : x 0 - y 0 = v := by ext i; simp [x, y]; ring
  have hdist_pos : 0 < distSeminorm 2 K (x 0 - y 0) := by
    rw [hxy0, (distSeminorm_two_consensus_eq (by norm_num : 0 < 2) v).1,
      projSeminorm_apply, orthProjMatrix_mulVec_of_mem_orthComplement hvO, PiLp.norm_eq_of_L2]
    exact Real.sqrt_pos.mpr (by simp [v, Fin.sum_univ_two])
  have hproj_pos : 0 < projSeminorm 2 K (x 0 - y 0) := by
    rw [hxy0, projSeminorm_apply, orthProjMatrix_mulVec_of_mem_orthComplement hvO,
      PiLp.norm_eq_of_L2]
    exact Real.sqrt_pos.mpr (by simp [v, Fin.sum_univ_two])
  have hA_bdd :
      ∀ t : ℝ, 0 ≤ t → ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ∀ i j : Fin 2, |A τ i j| ≤ M :=
    fun _ _ ↦ ⟨1, fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A, A₀]⟩
  refine ⟨2, K, 2, 2, h2_fact, h2_fact, A, b, 2, x, y,
    le_rfl, h22, hinv, hA_bdd, by norm_num, hlog,
    hx_traj, hy_traj, by simpa [A, hA₀_symm] using hx_traj,
    by simpa [A, hA₀_symm] using hy_traj, hxy0 ▸ hvO, hdist_pos, hproj_pos⟩

end NonVacuityWitnesses

end Papers.arxiv_2201_03103
