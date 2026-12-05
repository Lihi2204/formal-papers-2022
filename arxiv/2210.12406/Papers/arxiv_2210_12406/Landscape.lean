module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gereon Koßmann, Lennart Binkowski, Lauritz
   van Luijk, Timo Ziegler, René Schwonnek, "Deep-Circuit QAOA", arXiv:2210.12406 (v3),
   https://arxiv.org/abs/2210.12406, DOI: https://doi.org/10.22331/q-2025-10-13-1882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Group.Quotient
public import Papers.arxiv_2210_12406.Circuits

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Accessible-State Geometry, Directional Derivatives, and Local Extrema

State-space optimization landscape for *Deep-Circuit QAOA* (`arXiv:2210.12406v3`, `main.tex`,
Section III): the compact accessible-state orbit $\Omega \cong G / N$, transitivity of
$\mathrm{SU}(2^N)$ on pure states, directional derivatives $\nabla_A^{(n)} F(\omega)$, critical
points, saddle points, existence of global minima on $\Omega$, and the second-order necessary
condition for local minima.

## Main declarations

- **Accessible states**: `accessibleStates`, `isCompact_accessibleStates`, `stabilizerSubgroup`,
  `accessibleStatesHomeomorphQuotient`, `exists_specialUnitary_stateAction_eq`,
  `accessibleStates_eq_setOf_isPureState_of_asymptoticGroup_eq_top`.
- **Directional derivatives**: `dirDeriv`, `hasDerivAt_objectiveFun_exp_conj`,
  `dirDeriv_one_eq_re_trace_comm`, `dirDeriv_one_eq_neg_re_trace_omega_comm`,
  `trace_mul_comm_objectiveHam_im_eq_zero`, `dirDeriv_two_eq_re_trace_double_comm`,
  `dirDeriv_eq_zero_of_commute`, `dirDeriv_two_pureState_of_eigenvector`.
- **Critical points & local minima**: `IsCriticalPoint`, `IsLocalMinOnAccessible`,
  `IsGlobalMinOnAccessible`, `IsSaddlePoint`, `exists_isGlobalMinOnAccessible`,
  `isLocalMinOnAccessible_implies_critical_and_secondDeriv_nonneg`.

## Source correspondence

`arXiv:2210.12406v3` (`main.tex`): Section III.1 (Eqs. (11), (15)–(18), accessible states and
directional derivatives) and Section III.4 (Corollary 4, Eq. (20)).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12406

open Filter Topology
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Accessible States, Quotient Homeomorphism, and Transitivity -/

section AccessibleStates

variable {N : ℕ}

/-- The set of accessible states $\Omega = \{U \Psi_0 U^* : U \in G(B, C)\}$. -/
def accessibleStates (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) :
    Set (Matrix (BitString N) (BitString N) ℂ) :=
  {ω | ∃ U ∈ asymptoticGroup f, ω = stateAction U Ψ₀}

theorem accessibleStates_def (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) :
    accessibleStates f Ψ₀ = {ω | ∃ U ∈ asymptoticGroup f, ω = stateAction U Ψ₀} := by rfl

@[simp]
theorem mem_accessibleStates_iff {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} :
    ω ∈ accessibleStates f Ψ₀ ↔ ∃ U ∈ asymptoticGroup f, ω = stateAction U Ψ₀ := by rfl

/-- The initial state $\Psi_0$ belongs to $\Omega$. -/
theorem mem_accessibleStates_self (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) : Ψ₀ ∈ accessibleStates f Ψ₀ :=
  ⟨1, (asymptoticGroup f).one_mem, (stateAction_one Ψ₀).symm⟩

/-- $\Omega$ is invariant under the action of $G(B, C)$. -/
theorem stateAction_mem_accessibleStates {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ}
    {U : Matrix.specialUnitaryGroup (BitString N) ℂ}
    (hU : U ∈ asymptoticGroup f) (hω : ω ∈ accessibleStates f Ψ₀) :
    stateAction U ω ∈ accessibleStates f Ψ₀ := by
  rcases hω with ⟨V, hV, rfl⟩
  exact ⟨U * V, (asymptoticGroup f).mul_mem hU hV, stateAction_mul U V Ψ₀⟩

/-- If $\Psi_0$ is a pure state, every accessible state in $\Omega$ is a pure state. -/
theorem accessibleStates_subset_isPureState {f : BitString N → ℝ}
    {Ψ₀ : Matrix (BitString N) (BitString N) ℂ} (hΨ₀ : IsPureState Ψ₀) :
    accessibleStates f Ψ₀ ⊆ {ω | IsPureState ω} := by
  rintro ω ⟨U, _, rfl⟩; exact stateAction_isPureState U hΨ₀

/-- If $\Psi_0$ is a density matrix, every accessible state in $\Omega$ is a density matrix. -/
theorem accessibleStates_subset_isDensityMatrix {f : BitString N → ℝ}
    {Ψ₀ : Matrix (BitString N) (BitString N) ℂ} (hΨ₀ : Ψ₀.IsDensityMatrix) :
    accessibleStates f Ψ₀ ⊆ {ω | ω.IsDensityMatrix} := by
  rintro ω ⟨U, _, rfl⟩; exact stateAction_isDensityMatrix U hΨ₀

/-- The accessible-state set $\Omega$ is compact. -/
theorem isCompact_accessibleStates (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) :
    IsCompact (accessibleStates f Ψ₀) := by
  have hImg : accessibleStates f Ψ₀ =
      (fun U : Matrix.specialUnitaryGroup (BitString N) ℂ ↦ stateAction U Ψ₀) ''
        (asymptoticGroup f : Set _) := by
    ext ω; simp [accessibleStates_def, eq_comm]
  rw [hImg]
  exact (asymptoticGroup_isCompact f).image
    (continuous_stateAction.comp (continuous_id.prodMk continuous_const))

/-- The accessible-state set $\Omega$ is closed. -/
theorem isClosed_accessibleStates (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) :
    IsClosed (accessibleStates f Ψ₀) :=
  (isCompact_accessibleStates f Ψ₀).isClosed

/-- The stabilizer subgroup $N = \{U \in G(B, C) : U \Psi_0 U^* = \Psi_0\}$ of $\Psi_0$ in $G$. -/
def stabilizerSubgroup (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) : Subgroup (asymptoticGroup f) where
  carrier := {U | stateAction U.1 Ψ₀ = Ψ₀}
  one_mem' := stateAction_one Ψ₀
  mul_mem' {U V} hU hV := by
    change stateAction (U.1 * V.1) Ψ₀ = Ψ₀
    rw [← stateAction_mul, hV, hU]
  inv_mem' {U} hU := by
    change stateAction U.1⁻¹ Ψ₀ = Ψ₀
    calc stateAction U.1⁻¹ Ψ₀ = stateAction U.1⁻¹ (stateAction U.1 Ψ₀) := by rw [hU]
      _ = Ψ₀ := stateAction_inv_mul U.1 Ψ₀

theorem stabilizerSubgroup_def (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) :
    (stabilizerSubgroup f Ψ₀ : Set (asymptoticGroup f)) = {U | stateAction U.1 Ψ₀ = Ψ₀} := by rfl

@[simp]
theorem mem_stabilizerSubgroup_iff {f : BitString N → ℝ}
    {Ψ₀ : Matrix (BitString N) (BitString N) ℂ} {U : asymptoticGroup f} :
    U ∈ stabilizerSubgroup f Ψ₀ ↔ stateAction U.1 Ψ₀ = Ψ₀ := by rfl

/-- The stabilizer subgroup $N \le G(B, C)$ is closed in $G(B, C)$. -/
theorem stabilizerSubgroup_isClosed (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) :
    IsClosed (stabilizerSubgroup f Ψ₀ : Set (asymptoticGroup f)) :=
  isClosed_eq
    (continuous_stateAction.comp (continuous_subtype_val.prodMk continuous_const))
    continuous_const

/-- The quotient $G(B, C) / N$ is homeomorphic to the accessible-state space $\Omega$. -/
def accessibleStatesHomeomorphQuotient (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) :
    (asymptoticGroup f ⧸ stabilizerSubgroup f Ψ₀) ≃ₜ accessibleStates f Ψ₀ := by
  let φ : asymptoticGroup f → accessibleStates f Ψ₀ :=
    fun U ↦ ⟨stateAction U.1 Ψ₀, U.1, U.2, rfl⟩
  have hφ_cont : Continuous φ :=
    (continuous_stateAction.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  have hφ_resp : ∀ a b : asymptoticGroup f,
      QuotientGroup.leftRel (stabilizerSubgroup f Ψ₀) a b → φ a = φ b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply, mem_stabilizerSubgroup_iff] at hab
    apply Subtype.ext; change stateAction a.1 Ψ₀ = stateAction b.1 Ψ₀
    calc stateAction a.1 Ψ₀ = stateAction (a.1 * (a.1⁻¹ * b.1)) Ψ₀ := by
            rw [← stateAction_mul]; congr 1; exact hab.symm
      _ = stateAction b.1 Ψ₀ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  let liftFun : (asymptoticGroup f ⧸ stabilizerSubgroup f Ψ₀) → accessibleStates f Ψ₀ :=
    fun x ↦ Quotient.liftOn' x φ hφ_resp
  have hbij : Function.Bijective liftFun := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      refine Quotient.inductionOn₂' x y (fun a b h ↦ ?_) hxy
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, mem_stabilizerSubgroup_iff]
      change stateAction (a.1⁻¹ * b.1) Ψ₀ = Ψ₀
      have hEq : stateAction a.1 Ψ₀ = stateAction b.1 Ψ₀ := congrArg Subtype.val h
      rw [← stateAction_mul, ← hEq, stateAction_inv_mul]
    · rintro ⟨_, U, hU, rfl⟩
      exact ⟨QuotientGroup.mk ⟨U, hU⟩, rfl⟩
  have : CompactSpace (asymptoticGroup f) :=
    isCompact_iff_compactSpace.mp (asymptoticGroup_isCompact f)
  have : CompactSpace (asymptoticGroup f ⧸ stabilizerSubgroup f Ψ₀) :=
    Quotient.compactSpace
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective liftFun hbij)
    (hφ_cont.quotient_liftOn' hφ_resp)

@[simp]
theorem accessibleStatesHomeomorphQuotient_mk (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) (U : asymptoticGroup f) :
    ((accessibleStatesHomeomorphQuotient f Ψ₀ (QuotientGroup.mk U) : accessibleStates f Ψ₀) :
      Matrix (BitString N) (BitString N) ℂ) = stateAction U.1 Ψ₀ := by
  rfl

/-- **Transitivity of $\mathrm{SU}(2^N)$ on pure states**: any pure state can be mapped to any
other pure state by a special unitary matrix. -/
theorem exists_specialUnitary_stateAction_eq {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ}
    (hΨ₀ : IsPureState Ψ₀) (hω : IsPureState ω) :
    ∃ U : Matrix.specialUnitaryGroup (BitString N) ℂ, stateAction U Ψ₀ = ω := by
  obtain ⟨ψ₀, hψ₀, rfl⟩ := isPureState_iff.mp hΨ₀
  obtain ⟨ψ, hψ, rfl⟩ := isPureState_iff.mp hω
  suffices ∃ (W : Matrix (BitString N) (BitString N) ℂ),
      W ∈ Matrix.unitaryGroup (BitString N) ℂ ∧
      W * pureStateMatrix ψ₀ * Wᴴ = pureStateMatrix ψ by
    obtain ⟨W, hW, hWconj⟩ := this
    have hdet_norm : ‖W.det‖ = 1 := by
      have h1 : star W.det * W.det = 1 := by
        rw [← Matrix.det_conjTranspose, ← Matrix.det_mul,
          ← Matrix.star_eq_conjTranspose, hW.1, Matrix.det_one]
      have hsq : ‖W.det‖ ^ 2 = 1 := by
        have hre := congrArg Complex.re h1
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.one_re] at hre
        exact hre
      nlinarith [norm_nonneg W.det]
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨W.det, mem_sphere_zero_iff_norm.mpr hdet_norm⟩
    have hθ_coe : Complex.exp ((θ : ℂ) * Complex.I) = W.det :=
      congrArg (fun z : Circle ↦ (z : ℂ)) hθ
    let α : ℂ := Complex.exp (((-(θ / (2 ^ N : ℝ)) : ℝ) : ℂ) * Complex.I)
    have hα_norm : ‖α‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hα_pow : α ^ (2 ^ N) = (W.det)⁻¹ := by
      rw [← Complex.exp_nat_mul, ← hθ_coe, ← Complex.exp_neg]; congr 1
      have hpos : ((2 ^ N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      push_cast; field_simp
    let Umat : Matrix (BitString N) (BitString N) ℂ := α • W
    have hU_mem : Umat ∈ Matrix.specialUnitaryGroup (BitString N) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]; refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.star_eq_conjTranspose, hW.1,
          Complex.star_def, Complex.conj_mul', hα_norm]; simp
      · rw [Matrix.det_smul, card_bitString, hα_pow, inv_mul_cancel₀ (by
          intro h0; rw [h0, norm_zero] at hdet_norm; norm_num at hdet_norm)]
    refine ⟨⟨Umat, hU_mem⟩, ?_⟩
    rw [stateAction_def]
    change (α • W) * pureStateMatrix ψ₀ * (α • W)ᴴ = pureStateMatrix ψ
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm α (star α), Complex.star_def, Complex.conj_mul', hα_norm]
    simpa using hWconj
  by_cases hsame : pureStateMatrix ψ₀ = pureStateMatrix ψ
  · exact ⟨1, OneMemClass.one_mem _, by simpa using hsame⟩
  let z : ℂ := ⟪ψ₀, ψ⟫_ℂ
  let c : ℂ := if z = 0 then 1 else -(star z / (‖z‖ : ℂ))
  have hc : ‖c‖ = 1 := by
    dsimp only [c]; split_ifs with hz
    · exact norm_one
    · rw [norm_neg, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
  let φ : EuclideanSpace ℂ (BitString N) := c • ψ
  have hφ : ‖φ‖ = 1 := by rw [norm_smul, hc, one_mul, hψ]
  have hφ_state : pureStateMatrix φ = pureStateMatrix ψ := pureStateMatrix_smul_circle hc ψ
  have hinner_real : ⟪ψ₀, φ⟫_ℂ = (-(‖z‖ : ℝ) : ℂ) := by
    rw [inner_smul_right]; dsimp only [c]
    split_ifs with hz
    · simp [z, hz]
    · change -(star z / (‖z‖ : ℂ)) * z = -(‖z‖ : ℂ)
      rw [neg_mul, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
  have hne : ψ₀ ≠ φ := fun hEq ↦ hsame (by rw [hEq, hφ_state])
  let u : EuclideanSpace ℂ (BitString N) := ψ₀ - φ
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hne
  have hu_norm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hu_sq : (‖u‖ ^ 2 : ℝ) = 2 + 2 * ‖z‖ := by
    have hre : RCLike.re ⟪ψ₀, φ⟫_ℂ = -‖z‖ := by rw [hinner_real]; simp
    rw [norm_sub_sq (𝕜 := ℂ), hψ₀, hφ, hre]; ring
  have hu_inner : ⟪u, ψ₀⟫_ℂ = ((1 + ‖z‖ : ℝ) : ℂ) := by
    have hconj : ⟪φ, ψ₀⟫_ℂ = (-(‖z‖ : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hinner_real]; simp
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hψ₀, hconj]; push_cast; ring
  let W : Matrix (BitString N) (BitString N) ℂ :=
    1 - ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) • pureStateMatrix u
  have hW_herm : W.IsHermitian :=
    Matrix.isHermitian_one.sub ((pureStateMatrix_isHermitian u).smul (by simp [IsSelfAdjoint]))
  have hP_sq : pureStateMatrix u * pureStateMatrix u = ((‖u‖ ^ 2 : ℝ) : ℂ) • pureStateMatrix u := by
    have hsum : ∑ k : BitString N, star (u.ofLp k) * u.ofLp k = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Matrix.trace, mul_comm] using trace_pureStateMatrix u
    ext i j; simp only [Matrix.mul_apply, pureStateMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (∑ k : BitString N, u.ofLp i * star (u.ofLp k) * (u.ofLp k * star (u.ofLp j))) =
        (∑ k : BitString N, star (u.ofLp k) * u.ofLp k) * (u.ofLp i * star (u.ofLp j)) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum]
  have hW_sq : W * W = 1 := by
    dsimp only [W]
    rw [sub_mul, mul_sub, mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP_sq]
    have hsc : (((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) * ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ)) *
        ((‖u‖ ^ 2 : ℝ) : ℂ) = 2 * ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) := by
      have hne0 : (‖u‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hu_norm_pos.ne'
      push_cast; field_simp
    rw [← mul_assoc, hsc, sub_sub, sub_eq_self, ← sub_smul, ← add_smul,
      show ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) +
        (((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) - 2 * ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ)) = 0 by ring,
      zero_smul]
  have hW_mem : W ∈ Matrix.unitaryGroup (BitString N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hW_herm.eq, hW_sq]
  have hW_vec : Matrix.toEuclideanLin W ψ₀ = φ := by
    apply WithLp.ofLp_injective 2
    change W *ᵥ ψ₀.ofLp = φ.ofLp
    dsimp only [W]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hPu : pureStateMatrix u *ᵥ ψ₀.ofLp = ⟪u, ψ₀⟫_ℂ • u.ofLp := by
      ext i; simp only [Matrix.mulVec, dotProduct, pureStateMatrix_apply, Pi.smul_apply,
        smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, mul_assoc, ← Finset.mul_sum]
      rw [mul_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
    rw [hPu, smul_smul, hu_inner]
    have hcoeff : ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) * ((1 + ‖z‖ : ℝ) : ℂ) = 1 := by
      rw [hu_sq]; push_cast
      have hpos : (2 + 2 * (‖z‖ : ℂ)) ≠ 0 := by
        exact_mod_cast (show (2 + 2 * ‖z‖ : ℝ) ≠ 0 by positivity)
      field_simp
    rw [hcoeff, one_smul]; ext i; simp [u]
  refine ⟨W, hW_mem, ?_⟩
  rw [pureStateMatrix_conj, hW_vec, hφ_state]

/-- When $G(B, C) = \mathrm{SU}(2^N)$ and $\Psi_0$ is pure, the accessible states coincide with
all pure states: $\Omega = \mathcal{P}(\mathcal{H})$. -/
theorem accessibleStates_eq_setOf_isPureState_of_asymptoticGroup_eq_top {f : BitString N → ℝ}
    {Ψ₀ : Matrix (BitString N) (BitString N) ℂ} (hG : asymptoticGroup f = ⊤)
    (hΨ₀ : IsPureState Ψ₀) : accessibleStates f Ψ₀ = {ω | IsPureState ω} := by
  refine Set.Subset.antisymm (accessibleStates_subset_isPureState hΨ₀) fun ω hω ↦ ?_
  obtain ⟨U, hU⟩ := exists_specialUnitary_stateAction_eq hΨ₀ hω
  exact ⟨U, hG.symm ▸ Subgroup.mem_top U, hU.symm⟩

end AccessibleStates

/-! ### Directional Derivatives, Critical Points, and Local Minima -/

section DerivativesAndExtrema

variable {N : ℕ}

/-- The $n$-th directional derivative $\nabla_A^{(n)} F(\omega) =
\partial_t^{(n)} F(e^{tA} \omega e^{-tA})|_{t=0}$. -/
def dirDeriv (f : BitString N → ℝ) (n : ℕ)
    (A ω : Matrix (BitString N) (BitString N) ℂ) : ℝ :=
  iteratedDeriv n
    (fun t : ℝ ↦ objectiveFun f (NormedSpace.exp (t • A) * ω * NormedSpace.exp ((-t) • A))) 0

theorem dirDeriv_def (f : BitString N → ℝ) (n : ℕ)
    (A ω : Matrix (BitString N) (BitString N) ℂ) :
    dirDeriv f n A ω =
      iteratedDeriv n
        (fun t : ℝ ↦ objectiveFun f (NormedSpace.exp (t • A) * ω * NormedSpace.exp ((-t) • A)))
        0 := by rfl

private def objectiveFunCLM (f : BitString N → ℝ) :
    Matrix (BitString N) (BitString N) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := objectiveFun f
      map_add' := objectiveFun_add f
      map_smul' := fun r ρ ↦ by simpa using objectiveFun_smul f r ρ }

private lemma objectiveFunCLM_apply (f : BitString N → ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) : objectiveFunCLM f ρ = objectiveFun f ρ := rfl

/-- First derivative of $t \mapsto F(e^{tA} \omega e^{-tA})$ at any $t \in \mathbb{R}$. -/
theorem hasDerivAt_objectiveFun_exp_conj (f : BitString N → ℝ)
    (A ω : Matrix (BitString N) (BitString N) ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ objectiveFun f (NormedSpace.exp (s • A) * ω * NormedSpace.exp ((-s) • A)))
      (objectiveFun f (NormedSpace.exp (t • A) * (A * ω - ω * A) * NormedSpace.exp ((-t) • A)))
      t := by
  let : NormedAlgebra ℝ (Matrix (BitString N) (BitString N) ℂ) := Matrix.l2OpNormedAlgebraReal
  exact (objectiveFunCLM f).hasFDerivAt.comp_hasDerivAt t (Matrix.hasDerivAt_exp_smul_mul A ω t)

/-- First directional derivative formula
$\nabla_A^{(1)} F(\omega) = \mathrm{Re}\,\mathrm{tr}(A [\omega, H])$. -/
theorem dirDeriv_one_eq_re_trace_comm (f : BitString N → ℝ)
    (A ω : Matrix (BitString N) (BitString N) ℂ) :
    dirDeriv f 1 A ω = ((A * (ω * objectiveHam f - objectiveHam f * ω)).trace).re := by
  rw [dirDeriv_def, iteratedDeriv_one, (hasDerivAt_objectiveFun_exp_conj f A ω 0).deriv]
  simp only [zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one,
    objectiveFun_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm ω (A * objectiveHam f), Matrix.mul_assoc A (objectiveHam f) ω]

/-- Equivalent form $\nabla_A^{(1)} F(\omega) = -\mathrm{Re}\,\mathrm{tr}(\omega [A, H])$. -/
theorem dirDeriv_one_eq_neg_re_trace_omega_comm (f : BitString N → ℝ)
    (A ω : Matrix (BitString N) (BitString N) ℂ) :
    dirDeriv f 1 A ω = -((ω * (A * objectiveHam f - objectiveHam f * A)).trace).re := by
  rw [dirDeriv_one_eq_re_trace_comm]
  have htr : (A * (ω * objectiveHam f - objectiveHam f * ω)).trace =
      -((ω * (A * objectiveHam f - objectiveHam f * A)).trace) := by
    simp only [Matrix.mul_sub, Matrix.trace_sub, neg_sub]
    rw [Matrix.trace_mul_comm A (ω * objectiveHam f), Matrix.mul_assoc ω (objectiveHam f) A,
      ← Matrix.mul_assoc A (objectiveHam f) ω, Matrix.trace_mul_comm (A * objectiveHam f) ω]
  rw [htr, Complex.neg_re]

/-- For skew-Hermitian $A \in \mathfrak{u}(2^N)$ and Hermitian $\omega$, $\mathrm{tr}(A[\omega,H])$
is purely real (zero imaginary part). -/
theorem trace_mul_comm_objectiveHam_im_eq_zero (f : BitString N → ℝ)
    {A ω : Matrix (BitString N) (BitString N) ℂ}
    (hA : A ∈ LieAlgebra.Unitary.u (BitString N)) (hω : ω.IsHermitian) :
    ((A * (ω * objectiveHam f - objectiveHam f * ω)).trace).im = 0 := by
  have hconj : star (A * (ω * objectiveHam f - objectiveHam f * ω)).trace =
      (A * (ω * objectiveHam f - objectiveHam f * ω)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hA, hω.eq, (objectiveHam_isHermitian f).eq,
      Matrix.mul_neg, ← Matrix.neg_mul, neg_sub, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Second directional derivative formula
$\nabla_A^{(2)} F(\omega) = \mathrm{Re}\,\mathrm{tr}(\omega [A, [A, H]])$. -/
theorem dirDeriv_two_eq_re_trace_double_comm (f : BitString N → ℝ)
    (A ω : Matrix (BitString N) (BitString N) ℂ) :
    dirDeriv f 2 A ω =
      ((ω * (A * (A * objectiveHam f - objectiveHam f * A) -
        (A * objectiveHam f - objectiveHam f * A) * A)).trace).re := by
  rw [dirDeriv_def, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s : ℝ ↦
        objectiveFun f (NormedSpace.exp (s • A) * ω * NormedSpace.exp ((-s) • A))) =
      fun t : ℝ ↦
        objectiveFun f
          (NormedSpace.exp (t • A) * (A * ω - ω * A) * NormedSpace.exp ((-t) • A)) from
      funext fun t ↦ (hasDerivAt_objectiveFun_exp_conj f A ω t).deriv,
    (hasDerivAt_objectiveFun_exp_conj f A (A * ω - ω * A) 0).deriv]
  simp only [zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one,
    objectiveFun_def]
  congr 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have h1 : (A * (A * (ω * objectiveHam f))).trace =
      (ω * (objectiveHam f * (A * A))).trace := by
    rw [← Matrix.mul_assoc A A (ω * objectiveHam f), Matrix.trace_mul_comm (A * A),
      Matrix.mul_assoc]
  have h2 : (A * (ω * (A * objectiveHam f))).trace =
      (ω * (A * (objectiveHam f * A))).trace := by
    rw [Matrix.trace_mul_comm A (ω * (A * objectiveHam f)), Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, h2]; ring

/-- If $[\omega, A] = 0$, every positive-order directional derivative $\nabla_A^{(n)} F(\omega)$
vanishes. -/
theorem dirDeriv_eq_zero_of_commute (f : BitString N → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {A ω : Matrix (BitString N) (BitString N) ℂ} (hcomm : ω * A = A * ω) :
    dirDeriv f n A ω = 0 := by
  rw [dirDeriv_def, show (fun t : ℝ ↦
      objectiveFun f (NormedSpace.exp (t • A) * ω * NormedSpace.exp ((-t) • A))) =
      fun _ ↦ objectiveFun f ω from funext fun t ↦ by
        rw [Matrix.exp_conj_eq_self_of_commute hcomm t]]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [iteratedDeriv_succ', deriv_const']; simp

/-- Second directional derivative at an eigenstate $|\psi\rangle\langle\psi|$ of $H$ with
eigenvalue $\lambda$:
$\nabla_A^{(2)} F(|\psi\rangle\langle\psi|) =
2(\langle A\psi | H | A\psi\rangle - \lambda \|A\psi\|^2)$
for any skew-Hermitian $A \in \mathfrak{u}(2^N)$. -/
theorem dirDeriv_two_pureState_of_eigenvector (f : BitString N → ℝ)
    {A : Matrix (BitString N) (BitString N) ℂ} (hA : A ∈ LieAlgebra.Unitary.u (BitString N))
    {ψ : EuclideanSpace ℂ (BitString N)} {lam : ℝ}
    (heig : objectiveHam f *ᵥ ψ.ofLp = (lam : ℂ) • ψ.ofLp) :
    dirDeriv f 2 A (pureStateMatrix ψ) =
      2 * (objectiveFun f (pureStateMatrix (Matrix.toEuclideanLin A ψ)) -
        lam * ‖Matrix.toEuclideanLin A ψ‖ ^ 2) := by
  rw [dirDeriv_two_eq_re_trace_double_comm]
  have hHA : Aᴴ = -A := LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hA
  have hHψ : objectiveHam f * pureStateMatrix ψ = (lam : ℂ) • pureStateMatrix ψ := by
    ext x y; simp only [objectiveHam_def, Matrix.diagonal_mul, pureStateMatrix_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hx : (f x : ℂ) * ψ.ofLp x = (lam : ℂ) * ψ.ofLp x := by
      simpa [objectiveHam_def, Matrix.mulVec_diagonal] using congrFun heig x
    rw [← mul_assoc, hx, mul_assoc]
  have hψH : pureStateMatrix ψ * objectiveHam f = (lam : ℂ) • pureStateMatrix ψ := by
    have h := congrArg Matrix.conjTranspose hHψ
    simpa [Matrix.conjTranspose_mul, (objectiveHam_isHermitian f).eq,
      (pureStateMatrix_isHermitian ψ).eq] using h
  have hAconj : A * pureStateMatrix ψ * A = -pureStateMatrix (Matrix.toEuclideanLin A ψ) := by
    have h1 := pureStateMatrix_conj A ψ
    rw [hHA, Matrix.mul_neg] at h1
    simpa using congrArg Neg.neg h1
  have hterm1 : (pureStateMatrix ψ * (A * (A * objectiveHam f))).trace =
      (lam : ℂ) * (pureStateMatrix ψ * (A * A)).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (pureStateMatrix ψ * A * A) (objectiveHam f),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHψ, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.mul_assoc, smul_eq_mul]
  have hterm2 : (pureStateMatrix ψ * (objectiveHam f * (A * A))).trace =
      (lam : ℂ) * (pureStateMatrix ψ * (A * A)).trace := by
    rw [← Matrix.mul_assoc, hψH, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hterm3 : (pureStateMatrix ψ * (A * (objectiveHam f * A))).trace =
      -(pureStateMatrix (Matrix.toEuclideanLin A ψ) * objectiveHam f).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (pureStateMatrix ψ * A * objectiveHam f) A,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAconj, Matrix.neg_mul, Matrix.trace_neg]
  have hnormA : (pureStateMatrix ψ * (A * A)).trace =
      -(((‖Matrix.toEuclideanLin A ψ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (pureStateMatrix ψ * A) A,
      ← Matrix.mul_assoc, hAconj, Matrix.trace_neg, trace_pureStateMatrix]
  have htr : (pureStateMatrix ψ * (A * (A * objectiveHam f - objectiveHam f * A) -
      (A * objectiveHam f - objectiveHam f * A) * A)).trace =
      2 * ((pureStateMatrix (Matrix.toEuclideanLin A ψ) * objectiveHam f).trace -
        (lam : ℂ) * ((‖Matrix.toEuclideanLin A ψ‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
    rw [hterm1, hterm2, hterm3, hnormA]; ring
  rw [htr]
  simp only [objectiveFun_def, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero]

/-- A state $\omega \in \Omega$ is a *critical point* of $F$ if $\nabla_A^{(1)} F(\omega) = 0$ for
all $A \in \mathfrak{g}(B, C)$. -/
def IsCriticalPoint (f : BitString N → ℝ)
    (Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ) : Prop :=
  ω ∈ accessibleStates f Ψ₀ ∧ ∀ A ∈ asymptoticLieAlgebra f, dirDeriv f 1 A ω = 0

theorem isCriticalPoint_def (f : BitString N → ℝ)
    (Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ) :
    IsCriticalPoint f Ψ₀ ω =
      (ω ∈ accessibleStates f Ψ₀ ∧ ∀ A ∈ asymptoticLieAlgebra f, dirDeriv f 1 A ω = 0) := by rfl

@[simp]
theorem isCriticalPoint_iff {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} :
    IsCriticalPoint f Ψ₀ ω ↔
      ω ∈ accessibleStates f Ψ₀ ∧ ∀ A ∈ asymptoticLieAlgebra f, dirDeriv f 1 A ω = 0 := by rfl

/-- A state $\omega \in \Omega$ is a *local minimizer* of $F$ on $\Omega$. -/
def IsLocalMinOnAccessible (f : BitString N → ℝ)
    (Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ) : Prop :=
  ω ∈ accessibleStates f Ψ₀ ∧ IsLocalMinOn (objectiveFun f) (accessibleStates f Ψ₀) ω

theorem isLocalMinOnAccessible_def (f : BitString N → ℝ)
    (Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ) :
    IsLocalMinOnAccessible f Ψ₀ ω =
      (ω ∈ accessibleStates f Ψ₀ ∧ IsLocalMinOn (objectiveFun f) (accessibleStates f Ψ₀) ω) := by
  rfl

@[simp]
theorem isLocalMinOnAccessible_iff {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} :
    IsLocalMinOnAccessible f Ψ₀ ω ↔
      ω ∈ accessibleStates f Ψ₀ ∧ IsLocalMinOn (objectiveFun f) (accessibleStates f Ψ₀) ω := by
  rfl

/-- A state $\omega \in \Omega$ is a *global minimizer* of $F$ on $\Omega$. -/
def IsGlobalMinOnAccessible (f : BitString N → ℝ)
    (Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ) : Prop :=
  ω ∈ accessibleStates f Ψ₀ ∧ IsMinOn (objectiveFun f) (accessibleStates f Ψ₀) ω

theorem isGlobalMinOnAccessible_def (f : BitString N → ℝ)
    (Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ) :
    IsGlobalMinOnAccessible f Ψ₀ ω =
      (ω ∈ accessibleStates f Ψ₀ ∧ IsMinOn (objectiveFun f) (accessibleStates f Ψ₀) ω) := by rfl

@[simp]
theorem isGlobalMinOnAccessible_iff {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} :
    IsGlobalMinOnAccessible f Ψ₀ ω ↔
      ω ∈ accessibleStates f Ψ₀ ∧ IsMinOn (objectiveFun f) (accessibleStates f Ψ₀) ω := by rfl

/-- Every global minimizer of $F$ on $\Omega$ is a local minimizer on $\Omega$. -/
theorem IsGlobalMinOnAccessible.isLocalMinOnAccessible {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} (h : IsGlobalMinOnAccessible f Ψ₀ ω) :
    IsLocalMinOnAccessible f Ψ₀ ω :=
  ⟨h.1, h.2.isLocalMinOn⟩

/-- Because $\Omega$ is compact and nonempty and $F$ is continuous, $F$ attains a global minimum on
$\Omega$. -/
theorem exists_isGlobalMinOnAccessible (f : BitString N → ℝ)
    (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) :
    ∃ ω : Matrix (BitString N) (BitString N) ℂ, IsGlobalMinOnAccessible f Ψ₀ ω := by
  obtain ⟨ω, hω, hmin⟩ := (isCompact_accessibleStates f Ψ₀).exists_isMinOn
    ⟨Ψ₀, mem_accessibleStates_self f Ψ₀⟩ (continuous_objectiveFun f).continuousOn
  exact ⟨ω, hω, hmin⟩

/-- A critical point of $F$ on $\Omega$ with indefinite second directional derivatives is a
*saddle point*. -/
def IsSaddlePoint (f : BitString N → ℝ)
    (Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ) : Prop :=
  IsCriticalPoint f Ψ₀ ω ∧
    (∃ A ∈ asymptoticLieAlgebra f, dirDeriv f 2 A ω < 0) ∧
    (∃ A ∈ asymptoticLieAlgebra f, 0 < dirDeriv f 2 A ω)

theorem isSaddlePoint_def (f : BitString N → ℝ)
    (Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ) :
    IsSaddlePoint f Ψ₀ ω = (IsCriticalPoint f Ψ₀ ω ∧
      (∃ A ∈ asymptoticLieAlgebra f, dirDeriv f 2 A ω < 0) ∧
      (∃ A ∈ asymptoticLieAlgebra f, 0 < dirDeriv f 2 A ω)) := by rfl

@[simp]
theorem isSaddlePoint_iff {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} :
    IsSaddlePoint f Ψ₀ ω ↔ IsCriticalPoint f Ψ₀ ω ∧
      (∃ A ∈ asymptoticLieAlgebra f, dirDeriv f 2 A ω < 0) ∧
      (∃ A ∈ asymptoticLieAlgebra f, 0 < dirDeriv f 2 A ω) := by rfl

private lemma second_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ}
    (hg_min : IsLocalMin g 0) (hg1 : Differentiable ℝ g)
    (hg2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0) : 0 ≤ deriv (deriv g) 0 := by
  have hd0 : deriv g 0 = 0 := hg_min.deriv_eq_zero
  by_contra hneg; push Not at hneg
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv g t - deriv g 0)) (𝓝[>] 0)
      (𝓝 (deriv (deriv g) 0)) := by
    simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using
      hg2.tendsto_slope_zero_right
  have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv g t < 0 := by
    filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht htpos
    rw [hd0, sub_zero] at ht
    have hmul := mul_neg_of_pos_of_neg (Set.mem_Ioi.mp htpos) ht
    rwa [← mul_assoc, mul_inv_cancel₀ (Set.mem_Ioi.mp htpos).ne', one_mul] at hmul
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.mp hneg_ev
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.eventually_nhds_iff.mp hg_min
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hval : g (δ / 2) < g 0 := by
    obtain ⟨c, hcIoo, hcmvt⟩ := exists_deriv_eq_slope g (half_pos hδ)
      hg1.continuous.continuousOn (fun x _ ↦ (hg1 x).differentiableWithinAt)
    have hc_neg : deriv g c < 0 := hsub₁ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hcIoo.1]
      exact hcIoo.2.trans_le (by linarith [min_le_left δ₁ δ₂]), hcIoo.1⟩
    rw [hcmvt, sub_zero, div_lt_iff₀ (half_pos hδ), zero_mul] at hc_neg
    linarith
  have hmin_ge : g 0 ≤ g (δ / 2) := hsub₂ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith [min_le_right δ₁ δ₂])
  linarith

/-- **Necessary condition for local extrema**: if $\omega_0 \in \Omega$ is a local minimizer of $F$
on $\Omega$, then $\omega_0$ is a critical point of $F$ and $\nabla_A^{(2)} F(\omega_0) \ge 0$ for
all $A \in \mathfrak{g}(B, C)$. -/
theorem isLocalMinOnAccessible_implies_critical_and_secondDeriv_nonneg {f : BitString N → ℝ}
    {Ψ₀ ω₀ : Matrix (BitString N) (BitString N) ℂ}
    (hmin : IsLocalMinOnAccessible f Ψ₀ ω₀) :
    IsCriticalPoint f Ψ₀ ω₀ ∧ ∀ A ∈ asymptoticLieAlgebra f, 0 ≤ dirDeriv f 2 A ω₀ := by
  have hcurve_min (A : Matrix (BitString N) (BitString N) ℂ) (hA : A ∈ asymptoticLieAlgebra f) :
      IsLocalMin (fun t : ℝ ↦
        objectiveFun f (NormedSpace.exp (t • A) * ω₀ * NormedSpace.exp ((-t) • A))) 0 := by
    obtain ⟨hA_su, hAG⟩ :=
      Matrix.mem_specialUnitaryLieAlgebra_iff.mp (asymptoticLieAlgebra_def f ▸ hA)
    let γ : ℝ → Matrix (BitString N) (BitString N) ℂ := fun t ↦
      NormedSpace.exp (t • A) * ω₀ * NormedSpace.exp ((-t) • A)
    have hγ_mem (t : ℝ) : γ t ∈ accessibleStates f Ψ₀ := by
      have heq : γ t =
          stateAction (Matrix.expSU ⟨t • A, (LieAlgebra.Unitary.su _).smul_mem t hA_su⟩) ω₀ := by
        rw [stateAction_expSU_eq_exp_conj]; simp [γ, neg_smul]
      rw [heq]; exact stateAction_mem_accessibleStates (hAG t) hmin.1
    have hγ_cont : Continuous γ := by
      have heq : γ = fun t : ℝ ↦
          stateAction
            (Matrix.expSU (t • (⟨A, hA_su⟩ : LieAlgebra.Unitary.su (BitString N)))) ω₀ := by
        funext t; rw [stateAction_expSU_eq_exp_conj]; simp [γ, neg_smul]
      rw [heq]
      exact continuous_stateAction.comp
        ((Matrix.continuous_expSU.comp (continuous_id.smul continuous_const)).prodMk
          continuous_const)
    have hγ0 : γ 0 = ω₀ := by simp [γ, NormedSpace.exp_zero]
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ {ω | objectiveFun f ω₀ ≤ objectiveFun f ω} := by
      have hnhds : Tendsto γ (𝓝 0) (𝓝 ω₀) := hγ0 ▸ (hγ_cont.continuousAt (x := (0 : ℝ))).tendsto
      have hpull : Tendsto γ (𝓝 0) (𝓝[accessibleStates f Ψ₀] ω₀) :=
        tendsto_nhdsWithin_iff.mpr ⟨hnhds, Eventually.of_forall hγ_mem⟩
      exact hpull.eventually hmin.2
    simpa [IsLocalMin, IsMinFilter, γ, hγ0] using hmem
  refine ⟨⟨hmin.1, fun A hA ↦ ?_⟩, fun A hA ↦ ?_⟩
  · rw [dirDeriv_def, iteratedDeriv_one]
    exact (hcurve_min A hA).deriv_eq_zero
  · rw [dirDeriv_def, iteratedDeriv_succ, iteratedDeriv_one]
    have hg1 : Differentiable ℝ (fun t : ℝ ↦
        objectiveFun f (NormedSpace.exp (t • A) * ω₀ * NormedSpace.exp ((-t) • A))) :=
      fun t ↦ (hasDerivAt_objectiveFun_exp_conj f A ω₀ t).differentiableAt
    have hd_eq : deriv (fun t : ℝ ↦
        objectiveFun f (NormedSpace.exp (t • A) * ω₀ * NormedSpace.exp ((-t) • A))) =
        fun t : ℝ ↦ objectiveFun f
          (NormedSpace.exp (t • A) * (A * ω₀ - ω₀ * A) * NormedSpace.exp ((-t) • A)) :=
      funext fun t ↦ (hasDerivAt_objectiveFun_exp_conj f A ω₀ t).deriv
    have hg2 : HasDerivAt (deriv (fun t : ℝ ↦
        objectiveFun f (NormedSpace.exp (t • A) * ω₀ * NormedSpace.exp ((-t) • A))))
        (deriv (deriv (fun t : ℝ ↦
          objectiveFun f (NormedSpace.exp (t • A) * ω₀ * NormedSpace.exp ((-t) • A)))) 0) 0 := by
      have h := hasDerivAt_objectiveFun_exp_conj f A (A * ω₀ - ω₀ * A) 0
      rw [hd_eq]; exact h.deriv ▸ h
    exact second_deriv_nonneg_of_isLocalMin (hcurve_min A hA) hg1 hg2

end DerivativesAndExtrema

end Papers.arxiv_2210_12406

end
