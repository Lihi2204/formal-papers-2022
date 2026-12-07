module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, Linjie Song, "Comment on the
   Uniqueness of the Ground State Solutions of a Fractional NLS with a Harmonic Potential",
   arXiv:2209.05389v1, https://arxiv.org/abs/2209.05389v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05389.Pohozaev

/-!
# Algebraic Elimination and Zero-Mass Asymptotics as $\lambda \to -\infty$ (Lemma 2.2)

This module formalizes Section 2, Lemma 2.2 of Hajaiej and Song (`arXiv:2209.05389v1`):
1. Algebraic elimination of $\lambda \int_{\mathbb{R}^N} u_\lambda^2 \, dx$ and
   $\int_{\mathbb{R}^N} |(-\Delta)^{s/2} u_\lambda|^2 \, dx$ between the Nehari identity and the
   Pohožaev identity (2.2).
2. Positivity of the ratio parameter $k = \frac{(q - 2)N - 4s}{2N - (N - 2s)q}$ in the
   $L^2$-supercritical, Sobolev-subcritical regime $2 + 4s/N < q < 2_s^*$, together with the
   action functional representation and lower bound
   $$\Phi_\lambda(u_\lambda)
     = \frac{1 + s}{2s}(1 + k)\int_{\mathbb{R}^N} |x|^2 u_\lambda^2 \, dx
       - (1 + k)\frac{\lambda}{2}\int_{\mathbb{R}^N} u_\lambda^2 \, dx
     \ge -(1 + k)\frac{\lambda}{2}\int_{\mathbb{R}^N} u_\lambda^2 \, dx.$$
3. Ground state characterization on the Nehari manifold $\mathcal{N}_\lambda$, unconditional
   ground-state Pohožaev stationarity (`pohozaev_of_isGroundState`), the Nehari mountain-pass
   upper bound on $\Phi_\lambda(u_\lambda)$, and the unconditional proof under standard Lean axioms
   via rescaled Gaussian test functions $\varphi_\varepsilon(x) = e^{-\|x/\varepsilon\|^2}$ with
   $\varepsilon = (-\lambda)^{-1/(2s)}$ that $\int_{\mathbb{R}^N} u_\lambda^2 \, dx \to 0$ as
   $\lambda \to -\infty$ (`tendsto_mass_atBot`, Lemma 2.2).

## Main declarations

* `pohozaevRatioCoeff`, `pohozaevRatioCoeff_pos`, `kinetic_eq_potential_add_power`,
  `potential_sub_mass_eq_power`, `actionFunctional_eq_potential_sub_mass`,
  `actionFunctional_ge_neg_mass`.
* `IsGroundState`, `IsPositiveGroundState`, `isGroundState_iff_harmonic`,
  `isPositiveGroundState_iff_harmonic`, `pohozaev_of_isGroundState`.
* `actionFunctional_le_nehari_quotient`, `tendsto_mass_atBot` (Lemma 2.2).

## Source correspondence

Corresponds to Section 2, Lemma 2.2 and its proof (`arXiv:2209.05389v1`, lines 102–123):
* Lemma 2.2 (`tendsto_mass_atBot`):
  $\lim_{\lambda \to -\infty} \int_{\mathbb{R}^N} u_\lambda^2 = 0$.
-/

open MeasureTheory Real Set Filter Topology
open scoped SchwartzMap

namespace Papers.arxiv_2209_05389

public section

/-! ### Algebraic Elimination Identities and Action Lower Bound -/

section ActionLowerBound

variable {N : ℕ}

/-- Ratio coefficient `k = ((q - 2)N - 4s) / (2N - (N - 2s)q)` appearing in Lemma 2.2. -/
noncomputable def pohozaevRatioCoeff (N : ℕ) (s q : ℝ) : ℝ :=
  ((q - 2) * (N : ℝ) - 4 * s) / (2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q)

/-- In the `L²`-supercritical, Sobolev-subcritical regime `2 + 4s/N < q < 2_s^*` (`N ≥ 1`, `s > 0`),
the ratio coefficient `k` is strictly positive. -/
theorem pohozaevRatioCoeff_pos (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s)
    (hq : IsL2SupercriticalSubcritical N s q) :
    0 < pohozaevRatioCoeff N s q := by
  rw [pohozaevRatioCoeff]
  exact div_pos (supercritical_numer_pos hN hq.1)
    (subcritical_denom_pos hN (hq.isSobolevSubcritical hN hs))

/-- Exact identity `1 + k = 2s(q - 2) / (2N - (N - 2s)q)` in the subcritical regime. -/
theorem one_add_pohozaevRatioCoeff (hN : 1 ≤ N) {s q : ℝ}
    (hq : IsSobolevSubcritical N s q) :
    1 + pohozaevRatioCoeff N s q =
      (2 * s * (q - 2)) / (2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q) := by
  have hden : (2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q) ≠ 0 :=
    (subcritical_denom_pos hN hq).ne'
  rw [pohozaevRatioCoeff, one_add_div hden]
  congr 1
  ring

/-- `1 + k > 0` in the `L²`-supercritical, Sobolev-subcritical regime. -/
theorem one_add_pohozaevRatioCoeff_pos (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s)
    (hq : IsL2SupercriticalSubcritical N s q) :
    0 < 1 + pohozaevRatioCoeff N s q := by
  linarith [pohozaevRatioCoeff_pos hN hs hq]

/-- First elimination identity between Nehari and Pohožaev (2.2):
`s ∫ |(-Δ)^{s/2} u|^2 dx = ∫ |x|^2 u^2 dx + ((q - 2) / (2q)) N ∫ |u|^q dx`. -/
theorem kinetic_eq_potential_add_power {s q lam : ℝ} (hq0 : q ≠ 0) {u : WeightedHs N s}
    (hneh : u.kineticEnergy + u.potentialEnergy = lam * u.mass + u.powerEnergy q)
    (hpoh : PohozaevIdentity q lam u) :
    s * u.kineticEnergy =
      u.potentialEnergy + ((q - 2) / (2 * q)) * (N : ℝ) * u.powerEnergy q := by
  rw [PohozaevIdentity_def] at hpoh
  have hcomb :
      2 * s * u.kineticEnergy - 2 * u.potentialEnergy =
        ((N : ℝ) - 2 * (N : ℝ) / q) * u.powerEnergy q := by
    linear_combination (N : ℝ) * hneh - hpoh
  have hcoeff : ((N : ℝ) - 2 * (N : ℝ) / q) = 2 * (((q - 2) / (2 * q)) * (N : ℝ)) := by
    field_simp [hq0]
  rw [hcoeff] at hcomb
  linarith

/-- Second elimination identity between Nehari and Pohožaev (2.2):
`2(1 + s) ∫ |x|^2 u^2 dx - 2 s λ ∫ u^2 dx = (2N/q - (N - 2s)) ∫ |u|^q dx`. -/
theorem potential_sub_mass_eq_power {s q lam : ℝ} {u : WeightedHs N s}
    (hneh : u.kineticEnergy + u.potentialEnergy = lam * u.mass + u.powerEnergy q)
    (hpoh : PohozaevIdentity q lam u) :
    2 * (1 + s) * u.potentialEnergy - 2 * s * lam * u.mass =
      (2 * (N : ℝ) / q - ((N : ℝ) - 2 * s)) * u.powerEnergy q := by
  rw [PohozaevIdentity_def] at hpoh
  linear_combination hpoh - ((N : ℝ) - 2 * s) * hneh

/-- Action functional formula from Lemma 2.2:
`Φ_λ(u) = ((1 + s) / (2s))(1 + k) ∫ |x|^2 u^2 dx - (1 + k)(λ / 2) ∫ u^2 dx`. -/
theorem actionFunctional_eq_potential_sub_mass (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hq : IsL2SupercriticalSubcritical N s q) {u : WeightedHs N s}
    (hneh : u.kineticEnergy + u.potentialEnergy = lam * u.mass + u.powerEnergy q)
    (hpoh : PohozaevIdentity q lam u) :
    actionFunctional q lam u =
      ((1 + s) / (2 * s)) * (1 + pohozaevRatioCoeff N s q) * u.potentialEnergy -
        (1 + pohozaevRatioCoeff N s q) * (lam / 2) * u.mass := by
  have hsub := hq.isSobolevSubcritical hN hs
  have hq0 : q ≠ 0 := by linarith [hsub.1]
  have hs0 : s ≠ 0 := hs.ne'
  have hden0 : (2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q) ≠ 0 :=
    (subcritical_denom_pos hN hsub).ne'
  have hact : actionFunctional q lam u = (1 / 2 - 1 / q) * u.powerEnergy q := by
    rw [actionFunctional_def]
    linear_combination (1 / 2 : ℝ) * hneh
  have helim := potential_sub_mass_eq_power hneh hpoh
  have h1k := one_add_pohozaevRatioCoeff hN hsub
  have hlhs :
      ((1 + s) / (2 * s)) * (1 + pohozaevRatioCoeff N s q) * u.potentialEnergy -
        (1 + pohozaevRatioCoeff N s q) * (lam / 2) * u.mass =
      ((1 + pohozaevRatioCoeff N s q) / (4 * s)) *
        (2 * (1 + s) * u.potentialEnergy - 2 * s * lam * u.mass) := by
    field_simp [hs0]
    ring
  have hrhs :
      ((1 + pohozaevRatioCoeff N s q) / (4 * s)) * (2 * (N : ℝ) / q - ((N : ℝ) - 2 * s)) =
        1 / 2 - 1 / q := by
    rw [h1k, div_sub' hq0, mul_comm q ((N : ℝ) - 2 * s)]
    set D := 2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q
    field_simp [hs0, hq0, hden0]
    ring
  rw [hlhs, helim, ← mul_assoc, hrhs, ← hact]

/-- Lower bound on the ground-state action functional in Lemma 2.2:
`Φ_λ(u) ≥ -(1 + k)(λ / 2) ∫ u^2 dx`. -/
theorem actionFunctional_ge_neg_mass (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hq : IsL2SupercriticalSubcritical N s q) {u : WeightedHs N s}
    (hneh : u.kineticEnergy + u.potentialEnergy = lam * u.mass + u.powerEnergy q)
    (hpoh : PohozaevIdentity q lam u) :
    -(1 + pohozaevRatioCoeff N s q) * (lam / 2) * u.mass ≤ actionFunctional q lam u := by
  rw [actionFunctional_eq_potential_sub_mass hN hs hq hneh hpoh]
  have h1k : 0 < 1 + pohozaevRatioCoeff N s q := one_add_pohozaevRatioCoeff_pos hN hs hq
  have hcoeff : 0 ≤ ((1 + s) / (2 * s)) * (1 + pohozaevRatioCoeff N s q) := by positivity
  linarith [mul_nonneg hcoeff u.potentialEnergy_nonneg]

end ActionLowerBound

/-! ### Ground States on the Nehari Manifold and Asymptotics as $\lambda \to -\infty$ -/

section MassAsymptotics

variable {N : ℕ}

/-- Ground state solution of (2.1) at frequency `λ`: a nontrivial weak solution `u ∈ W ∩ L^q`
that minimizes the action functional `Φ_λ` among all non-zero elements of the Nehari manifold
`𝒩_λ = {v ∈ W ∩ L^q \ {0} : ∫ |(-Δ)^{s/2} v|^2 + ∫ |x|^2 v^2 = λ ∫ v^2 + ∫ |v|^q}`. -/
@[expose]
def IsGroundState {s : ℝ} (q lam : ℝ) (u : WeightedHs N s) : Prop :=
  IsWeakSolution q lam u ∧
  u ≠ 0 ∧
  ∀ v : WeightedHs N s,
    v ≠ 0 →
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |v.val x| ^ q) volume →
    v.kineticEnergy + v.potentialEnergy = lam * v.mass + v.powerEnergy q →
    actionFunctional q lam u ≤ actionFunctional q lam v

/-- Positive ground state solution of (2.1) at frequency `λ`: a ground state `u ∈ W`
satisfying `u(x) > 0` almost everywhere on `ℝ^N`. -/
@[expose]
def IsPositiveGroundState {s : ℝ} (q lam : ℝ) (u : WeightedHs N s) : Prop :=
  IsGroundState q lam u ∧
  ∀ᵐ x : EuclideanSpace ℝ (Fin N), 0 < u.val x

/-- Equivalence between `IsGroundState q lam u` on `WeightedHs N s` and
`PaperLib.RealFracSobolev.IsHarmonicGroundState q lam (u.toHarmonic hs)` (`N ≥ 1`, `0 < s`,
`2 < q < 2_s^*`). -/
theorem isGroundState_iff_harmonic (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hq : IsSobolevSubcritical N s q) (u : WeightedHs N s) :
    IsGroundState q lam u ↔
      PaperLib.RealFracSobolev.IsHarmonicGroundState q lam (u.toHarmonic hs) := by
  constructor
  · intro ⟨hweak, hne, hmin⟩
    refine ⟨fun h0 ↦ hne ?_, (isWeakSolution_iff_harmonic hN hs hq u).mp hweak,
      fun w hw_ne hw_neh ↦ ?_⟩
    · rw [← WeightedHs.ofHarmonic_toHarmonic hs u, h0, WeightedHs.ofHarmonic_zero]
    · let v : WeightedHs N s := WeightedHs.ofHarmonic w
      have hvw : v.toHarmonic hs = w := rfl
      have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne (by rw [← hvw, hv0, WeightedHs.toHarmonic_zero])
      have hv_neh : v.kineticEnergy + v.potentialEnergy = lam * v.mass + v.powerEnergy q := by
        rw [← hvw, PaperLib.RealFracSobolev.harmonicNehariFunctional_def,
          PaperLib.RealFracSobolev.harmonicSchrodingerEnergy_def,
          WeightedHs.harmonicKineticEnergy_toHarmonic,
          WeightedHs.harmonicPotentialEnergy_toHarmonic,
          WeightedHs.harmonicMass_toHarmonic, ← powerEnergy_eq_harmonic hs] at hw_neh
        linarith
      rw [← actionFunctional_eq_harmonic hs, ← hvw, ← actionFunctional_eq_harmonic hs]
      exact hmin v hv_ne (integrable_rpow_of_subcritical hN hs hq v) hv_neh
  · intro ⟨hne, hweak, hmin⟩
    refine ⟨(isWeakSolution_iff_harmonic hN hs hq u).mpr hweak,
      fun h0 ↦ hne (by rw [h0, WeightedHs.toHarmonic_zero]), fun v hv_ne _ hv_neh ↦ ?_⟩
    have hw_ne : v.toHarmonic hs ≠ 0 := fun h0 ↦ hv_ne (by
      rw [← WeightedHs.ofHarmonic_toHarmonic hs v, h0, WeightedHs.ofHarmonic_zero])
    have hw_neh :
        PaperLib.RealFracSobolev.harmonicNehariFunctional q lam (v.toHarmonic hs) = 0 := by
      rw [PaperLib.RealFracSobolev.harmonicNehariFunctional_def,
        PaperLib.RealFracSobolev.harmonicSchrodingerEnergy_def,
        WeightedHs.harmonicKineticEnergy_toHarmonic,
        WeightedHs.harmonicPotentialEnergy_toHarmonic,
        WeightedHs.harmonicMass_toHarmonic, ← powerEnergy_eq_harmonic hs]
      linarith
    rw [actionFunctional_eq_harmonic hs, actionFunctional_eq_harmonic hs]
    exact hmin (v.toHarmonic hs) hw_ne hw_neh

/-- Equivalence between `IsPositiveGroundState q lam u` and
`PaperLib.RealFracSobolev.IsPositiveHarmonicGroundState q lam (u.toHarmonic hs)`. -/
theorem isPositiveGroundState_iff_harmonic (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hq : IsSobolevSubcritical N s q) (u : WeightedHs N s) :
    IsPositiveGroundState q lam u ↔
      PaperLib.RealFracSobolev.IsPositiveHarmonicGroundState q lam (u.toHarmonic hs) :=
  and_congr (isGroundState_iff_harmonic hN hs hq u) Iff.rfl

/-- Every ground state `u ∈ W` of (2.1) (`N ≥ 1`, `s > 0`, `2 < q < 2_s^*`) satisfies the Pohožaev
identity (2.2) unconditionally under standard Lean axioms via Nehari fiber dilation stationarity. -/
theorem pohozaev_of_isGroundState (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hq : IsSobolevSubcritical N s q) {u : WeightedHs N s}
    (hu : IsGroundState q lam u) :
    PohozaevIdentity q lam u := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [pohozaevIdentity_iff_harmonic hs]
  exact TauCeti.RealFracSobolev.pohozaev_of_isHarmonicGroundState
    ((isSobolevSubcritical_iff_harmonic hN).mp hq)
    ((isGroundState_iff_harmonic hN hs hq u).mp hu)

/-- Sign symmetry of ground states: if `0 ≤ s` and `u` is a ground state of (2.1), then `-u`
is also a ground state of (2.1) with the same mass and action. -/
theorem IsGroundState.neg {s q lam : ℝ} (hs : 0 ≤ s) {u : WeightedHs N s}
    (hu : IsGroundState q lam u) :
    IsGroundState q lam (-u) := by
  have hneg_val : (-u).val = -u.val := WeightedHs.val_neg u
  refine ⟨⟨?_, ?_⟩, neg_ne_zero.mpr hu.2.1, ?_⟩
  · refine hu.1.1.congr ?_
    filter_upwards [Lp.coeFn_neg u.val] with x hx
    rw [hneg_val, hx, Pi.neg_apply, abs_neg]
  · intro v hvq
    have htest := hu.1.2 v hvq
    have hkin : fracDirichletForm s (-u).val v.val = -fracDirichletForm s u.val v.val := by
      rw [hneg_val, ← neg_one_smul ℝ u.val, fracDirichletForm_smul_left hs (-1) u.mem_sobolev]
      ring
    have hpot :
        (∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * ((-u).val x * v.val x)) =
          -(∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x * v.val x)) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg u.val] with x hx
      rw [hneg_val, hx, Pi.neg_apply]
      ring
    have hmass :
        (∫ x : EuclideanSpace ℝ (Fin N), (-u).val x * v.val x) =
          -(∫ x : EuclideanSpace ℝ (Fin N), u.val x * v.val x) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg u.val] with x hx
      rw [hneg_val, hx, Pi.neg_apply]
      ring
    have hpow :
        (∫ x : EuclideanSpace ℝ (Fin N), |(-u).val x| ^ (q - 2) * (-u).val x * v.val x) =
          -(∫ x : EuclideanSpace ℝ (Fin N), |u.val x| ^ (q - 2) * u.val x * v.val x) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg u.val] with x hx
      rw [hneg_val, hx, Pi.neg_apply, abs_neg]
      ring
    rw [hkin, hpot, hmass, hpow]
    linear_combination -htest
  · intro v hv hvq hneh
    have hact_neg : actionFunctional q lam (-u) = actionFunctional q lam u := by
      rw [actionFunctional_def, actionFunctional_def]
      have hkin : (-u).kineticEnergy = u.kineticEnergy := by
        rw [WeightedHs.kineticEnergy_def, WeightedHs.kineticEnergy_def, hneg_val,
          ← neg_one_smul ℝ u.val, fracDirichletForm_smul_left hs (-1) u.mem_sobolev,
          fracDirichletForm_symm, fracDirichletForm_smul_left hs (-1) u.mem_sobolev]
        ring
      have hpot : (-u).potentialEnergy = u.potentialEnergy := by
        rw [WeightedHs.potentialEnergy_def, WeightedHs.potentialEnergy_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg u.val] with x hx
        rw [hneg_val, hx, Pi.neg_apply]
        ring
      have hmass : (-u).mass = u.mass := by
        rw [WeightedHs.mass_def, WeightedHs.mass_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg u.val] with x hx
        rw [hneg_val, hx, Pi.neg_apply]
        ring
      have hpow : (-u).powerEnergy q = u.powerEnergy q := by
        rw [WeightedHs.powerEnergy_def, WeightedHs.powerEnergy_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg u.val] with x hx
        rw [hneg_val, hx, Pi.neg_apply, abs_neg]
      rw [hkin, hpot, hmass, hpow]
    rw [hact_neg]
    exact hu.2.2 v hv hvq hneh

theorem mass_pos_of_ne_zero {s : ℝ} {v : WeightedHs N s} (hv : v ≠ 0) :
    0 < v.mass := by
  refine lt_of_le_of_ne v.mass_nonneg fun hzero ↦ hv ?_
  rw [v.mass_eq_norm_sq] at hzero
  have hval : v.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero.symm)
  ext1
  exact hval

private lemma powerEnergy_pos_of_ne_zero {s q : ℝ} {v : WeightedHs N s}
    (hv : v ≠ 0) (hvq : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |v.val x| ^ q) volume) :
    0 < v.powerEnergy q := by
  refine lt_of_le_of_ne (v.powerEnergy_nonneg q) fun hzero ↦ hv ?_
  rw [WeightedHs.powerEnergy_def] at hzero
  have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦ |v.val x| ^ q) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hvq).mp hzero.symm
  ext1
  apply Lp.ext_iff.mpr
  filter_upwards [hae,
    Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))] with x hx h0
  change v.val x = (0 : Lp ℝ 2 volume) x
  rw [h0]
  by_contra hne
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) q).ne' hx

private lemma kineticEnergy_smul {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (v : WeightedHs N s) :
    (t • v).kineticEnergy = t ^ 2 * v.kineticEnergy := by
  rw [WeightedHs.kineticEnergy_def, WeightedHs.kineticEnergy_def]
  have hval : (t • v).val = t • v.val := WeightedHs.val_smul t v
  rw [hval, fracDirichletForm_smul_left hs t v.mem_sobolev, fracDirichletForm_symm,
    fracDirichletForm_smul_left hs t v.mem_sobolev]
  ring

private lemma potentialEnergy_smul {s : ℝ} (t : ℝ) (v : WeightedHs N s) :
    (t • v).potentialEnergy = t ^ 2 * v.potentialEnergy := by
  rw [WeightedHs.potentialEnergy_def, WeightedHs.potentialEnergy_def]
  have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 * ((t • v).val x) ^ 2) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin N) ↦ t ^ 2 * (‖x‖ ^ 2 * (v.val x) ^ 2) := by
    have hval : (t • v).val = t • v.val := WeightedHs.val_smul t v
    rw [hval]
    filter_upwards [Lp.coeFn_smul t v.val] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hae, integral_const_mul]

private lemma mass_smul {s : ℝ} (t : ℝ) (v : WeightedHs N s) :
    (t • v).mass = t ^ 2 * v.mass := by
  rw [WeightedHs.mass_def, WeightedHs.mass_def]
  have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦ ((t • v).val x) ^ 2) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin N) ↦ t ^ 2 * (v.val x) ^ 2 := by
    have hval : (t • v).val = t • v.val := WeightedHs.val_smul t v
    rw [hval]
    filter_upwards [Lp.coeFn_smul t v.val] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hae, integral_const_mul]

private lemma integrable_power_smul {s q : ℝ} (t : ℝ) {v : WeightedHs N s}
    (hvq : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |v.val x| ^ q) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |((t • v).val x)| ^ q) volume := by
  have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦ |((t • v).val x)| ^ q) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin N) ↦ |t| ^ q * |v.val x| ^ q := by
    have hval : (t • v).val = t • v.val := WeightedHs.val_smul t v
    rw [hval]
    filter_upwards [Lp.coeFn_smul t v.val] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact (hvq.const_mul (|t| ^ q)).congr hae.symm

private lemma powerEnergy_smul {s q : ℝ} {t : ℝ} (ht : 0 ≤ t) (v : WeightedHs N s) :
    (t • v).powerEnergy q = t ^ q * v.powerEnergy q := by
  rw [WeightedHs.powerEnergy_def, WeightedHs.powerEnergy_def]
  have hae : (fun x : EuclideanSpace ℝ (Fin N) ↦ |((t • v).val x)| ^ q) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin N) ↦ t ^ q * |v.val x| ^ q := by
    have hval : (t • v).val = t • v.val := WeightedHs.val_smul t v
    rw [hval]
    filter_upwards [Lp.coeFn_smul t v.val] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
      Real.mul_rpow ht (abs_nonneg _)]
  rw [integral_congr_ae hae, integral_const_mul]

/-- Nehari mountain-pass upper bound: for `λ < 0` and `q > 2`, every ground state `u` satisfies
`Φ_λ(u) ≤ (1/2 - 1/q) * (‖(-Δ)^{s/2} v‖₂² + ‖|x| v‖₂² - λ ‖v‖₂²)^{q/(q-2)} / (‖v‖_q^q)^{2/(q-2)}`
for any non-zero test function `v ∈ W ∩ L^q`. -/
theorem actionFunctional_le_nehari_quotient {s q lam : ℝ} (hs : 0 ≤ s) (hq : 2 < q)
    (hlam : lam < 0) {u v : WeightedHs N s} (hu : IsGroundState q lam u)
    (hv : v ≠ 0) (hvq : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |v.val x| ^ q) volume) :
    actionFunctional q lam u ≤
      (1 / 2 - 1 / q) *
        ((v.kineticEnergy + v.potentialEnergy - lam * v.mass) ^ (q / (q - 2)) /
          (v.powerEnergy q) ^ (2 / (q - 2))) := by
  have hq2 : 0 < q - 2 := sub_pos.mpr hq
  have hmass : 0 < v.mass := mass_pos_of_ne_zero hv
  have hpow : 0 < v.powerEnergy q := powerEnergy_pos_of_ne_zero hv hvq
  set A := v.kineticEnergy + v.potentialEnergy - lam * v.mass
  set B := v.powerEnergy q
  have hA : 0 < A := by
    have : 0 < -lam * v.mass := mul_pos (neg_pos.mpr hlam) hmass
    dsimp only [A]
    linarith [v.kineticEnergy_nonneg, v.potentialEnergy_nonneg]
  set t := (A / B) ^ ((1 : ℝ) / (q - 2))
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hA hpow) _
  have ht_rpow : t ^ (q - 2) = A / B := by
    dsimp only [t]
    rw [← Real.rpow_mul (div_nonneg hA.le hpow.le), one_div_mul_cancel hq2.ne', Real.rpow_one]
  have ht_q : t ^ q = t ^ 2 * (A / B) := by
    have hsplit : q = (2 : ℝ) + (q - 2) := by ring
    calc t ^ q = t ^ ((2 : ℝ) + (q - 2)) := by rw [← hsplit]
      _ = t ^ (2 : ℝ) * t ^ (q - 2) := Real.rpow_add ht 2 (q - 2)
      _ = t ^ 2 * (A / B) := by rw [Real.rpow_two, ht_rpow]
  have ht_sq : t ^ 2 = (A / B) ^ ((2 : ℝ) / (q - 2)) := by
    dsimp only [t]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_nonneg hA.le hpow.le)]
    congr 1
    ring
  have hw_ne : t • v ≠ 0 := smul_ne_zero ht.ne' hv
  have hw_q : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |((t • v).val x)| ^ q) volume :=
    integrable_power_smul t hvq
  have hw_neh :
      (t • v).kineticEnergy + (t • v).potentialEnergy =
        lam * (t • v).mass + (t • v).powerEnergy q := by
    rw [kineticEnergy_smul hs, potentialEnergy_smul, mass_smul, powerEnergy_smul ht.le, ht_q]
    have hB0 : B ≠ 0 := hpow.ne'
    have hAB : (A / B) * B = A := div_mul_cancel₀ A hB0
    calc t ^ 2 * v.kineticEnergy + t ^ 2 * v.potentialEnergy
        = t ^ 2 * (A + lam * v.mass) := by dsimp only [A]; ring
      _ = lam * (t ^ 2 * v.mass) + t ^ 2 * ((A / B) * B) := by rw [hAB]; ring
      _ = lam * (t ^ 2 * v.mass) + t ^ 2 * (A / B) * B := by ring
  have hle := hu.2.2 (t • v) hw_ne hw_q hw_neh
  have hact_w :
      actionFunctional q lam (t • v) =
        (1 / 2 - 1 / q) * (A ^ (q / (q - 2)) / B ^ (2 / (q - 2))) := by
    rw [actionFunctional_def, kineticEnergy_smul hs, potentialEnergy_smul, mass_smul,
      powerEnergy_smul ht.le, ht_q]
    have hB0 : B ≠ 0 := hpow.ne'
    have hAB : (A / B) * B = A := div_mul_cancel₀ A hB0
    have hlin :
        (1 / 2) * (t ^ 2 * v.kineticEnergy + t ^ 2 * v.potentialEnergy - lam * (t ^ 2 * v.mass)) -
          (1 / q) * (t ^ 2 * (A / B) * B) =
        (1 / 2 - 1 / q) * (t ^ 2 * A) := by
      have h1 :
          t ^ 2 * v.kineticEnergy + t ^ 2 * v.potentialEnergy - lam * (t ^ 2 * v.mass) =
            t ^ 2 * A := by dsimp only [A]; ring
      have h2 : t ^ 2 * (A / B) * B = t ^ 2 * A := by
        calc t ^ 2 * (A / B) * B = t ^ 2 * ((A / B) * B) := by ring
          _ = t ^ 2 * A := by rw [hAB]
      rw [h1, h2]
      ring
    have hrpow_id : t ^ 2 * A = A ^ (q / (q - 2)) / B ^ (2 / (q - 2)) := by
      rw [ht_sq, Real.div_rpow hA.le hpow.le]
      have hAsplit : A ^ (q / (q - 2)) = A ^ ((2 : ℝ) / (q - 2)) * A := by
        conv_lhs => rw [show q / (q - 2) = 2 / (q - 2) + 1 by field_simp [hq2.ne']; ring]
        rw [Real.rpow_add hA, Real.rpow_one]
      rw [hAsplit]
      have hB2 : B ^ ((2 : ℝ) / (q - 2)) ≠ 0 := (Real.rpow_pos_of_pos hpow _).ne'
      field_simp [hB2]
    rw [hlin, hrpow_id]
  exact hle.trans_eq hact_w

private lemma integrable_power_gaussian (N : ℕ) (s : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ |(WeightedHs.gaussian N s).val x| ^ q) volume := by
  let E := EuclideanSpace ℝ (Fin N)
  let f : 𝓢(E, ℝ) := WeightedHs.gaussianSchwartz N
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hC : ∀ x : E, |f x| ≤ C := fun x ↦ by
    simpa [Real.norm_eq_abs, C] using SchwartzMap.norm_le_seminorm ℝ f x
  have hq2 : 0 ≤ q - 2 := sub_nonneg.mpr hq
  have h2 : Integrable (fun x : E ↦ |(WeightedHs.gaussian N s).val x| ^ (2 : ℝ)) volume := by
    have hsq := (Lp.memLp (WeightedHs.gaussian N s).val).integrable_sq
    simpa [Real.norm_eq_abs, Real.rpow_two] using hsq
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ |(WeightedHs.gaussian N s).val x| ^ q) volume :=
    ((Lp.aestronglyMeasurable (WeightedHs.gaussian N s).val).norm.aemeasurable.pow_const
      q).aestronglyMeasurable
  refine (h2.const_mul (C ^ (q - 2))).mono' hmeas ?_
  filter_upwards [WeightedHs.coeFn_gaussian_ae N s] with x hx
  have hval : (WeightedHs.gaussian N s).val x = f x := by
    rw [hx, WeightedHs.gaussianSchwartz_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hval]
  have hsplit : q = (q - 2) + 2 := by ring
  calc |f x| ^ q = |f x| ^ ((q - 2) + 2) := by rw [← hsplit]
    _ = |f x| ^ (q - 2) * |f x| ^ (2 : ℝ) :=
        Real.rpow_add_of_nonneg (abs_nonneg _) hq2 zero_le_two
    _ ≤ C ^ (q - 2) * |f x| ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hC x) hq2)
          (Real.rpow_nonneg (abs_nonneg _) _)

private lemma integrable_power_dilateWeightedHs {s q : ℝ} (hs : 0 ≤ s) {τ : ℝ} (hτ : 0 < τ)
    {u : WeightedHs N s}
    (huq : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |u.val x| ^ q) volume) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ |((dilateWeightedHs hs τ hτ u).val x)| ^ q) volume := by
  let E := EuclideanSpace ℝ (Fin N)
  have hae : (fun x : E ↦ |((dilateWeightedHs hs τ hτ u).val x)| ^ q) =ᵐ[volume]
      fun x : E ↦ |u.val (τ⁻¹ • x)| ^ q := by
    filter_upwards [coeFn_dilateLp_ae hτ u.val] with x hx
    rw [dilateWeightedHs_val, hx]
  rw [integrable_congr hae]
  exact huq.comp_smul (inv_ne_zero hτ.ne')

/-- **Lemma 2.2**: Suppose `N ≥ 1`, `s > 0`, and `2 + 4s/N < q < 2_s^*`. For any branch `u_λ` of
ground state solutions of (2.1) defined for sufficiently negative `λ`,
`∫_{ℝ^N} u_λ^2 dx → 0` as `λ → -∞`. -/
theorem tendsto_mass_atBot (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s)
    (hq : IsL2SupercriticalSubcritical N s q)
    {u : ℝ → WeightedHs N s}
    (hu : ∀ᶠ lam : ℝ in atBot, IsGroundState q lam (u lam)) :
    Tendsto (fun lam : ℝ ↦ (u lam).mass) atBot (nhds 0) := by
  have hsub := hq.isSobolevSubcritical hN hs
  have hq2 : 2 < q := hsub.1
  have hq0 : 0 < q := by linarith
  have hq_sub2 : 0 < q - 2 := sub_pos.mpr hq2
  have h1k : 0 < 1 + pohozaevRatioCoeff N s q := one_add_pohozaevRatioCoeff_pos hN hs hq
  let g : WeightedHs N s := WeightedHs.gaussian N s
  have hg_ne : g ≠ 0 := WeightedHs.gaussian_ne_zero N s
  have hg_q : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |g.val x| ^ q) volume :=
    integrable_power_gaussian N s hq2.le
  have hg_pow_pos : 0 < g.powerEnergy q := powerEnergy_pos_of_ne_zero hg_ne hg_q
  have hg_sum_nonneg : 0 ≤ g.kineticEnergy + g.potentialEnergy + g.mass := by
    linarith [g.kineticEnergy_nonneg, g.potentialEnergy_nonneg, g.mass_nonneg]
  let α : ℝ := ((q - 2) * (N : ℝ) - 4 * s) / (2 * s * (q - 2))
  have hα : 0 < α := by
    dsimp only [α]
    exact div_pos (supercritical_numer_pos hN hq.1) (by positivity)
  let C₀ : ℝ :=
    (2 / (1 + pohozaevRatioCoeff N s q)) *
      ((1 / 2 - 1 / q) *
        ((g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2)) /
          (g.powerEnergy q) ^ (2 / (q - 2))))
  have h_upper : ∀ᶠ lam : ℝ in atBot, (u lam).mass ≤ C₀ * (-lam) ^ (-α) := by
    filter_upwards [hu, eventually_le_atBot (-1 : ℝ)] with lam hulam hlam1
    have hlam_neg : lam < 0 := by linarith
    have hneglam_ge1 : 1 ≤ -lam := by linarith
    have hneglam_pos : 0 < -lam := by linarith
    let ε : ℝ := (-lam) ^ (-(1 / (2 * s)))
    have hε : 0 < ε := Real.rpow_pos_of_pos hneglam_pos _
    let v : WeightedHs N s := dilateWeightedHs hs.le ε hε g
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hm := mass_dilateWeightedHs hs.le hε g
      have hv_mass : v.mass = 0 := by
        rw [hv0, (0 : WeightedHs N s).mass_eq_norm_sq, WeightedHs.val_zero, norm_zero, sq,
          mul_zero]
      change v.mass = ε ^ (N : ℝ) * g.mass at hm
      rw [hv_mass] at hm
      exact (WeightedHs.mass_gaussian_pos N s).ne'
        ((mul_eq_zero.mp hm.symm).resolve_left (Real.rpow_pos_of_pos hε _).ne')
    have hv_q : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |v.val x| ^ q) volume :=
      integrable_power_dilateWeightedHs hs.le hε hg_q
    have hneh_u :
        (u lam).kineticEnergy + (u lam).potentialEnergy =
          lam * (u lam).mass + (u lam).powerEnergy q :=
      nehari_identity hq0 hulam.1
    have hlow :=
      actionFunctional_ge_neg_mass hN hs hq hneh_u (pohozaev_of_isGroundState hN hs hsub hulam)
    have hhigh := actionFunctional_le_nehari_quotient hs.le hq2 hlam_neg hulam hv_ne hv_q
    have hεN : ε ^ (N : ℝ) = (-lam) ^ (-((N : ℝ) / (2 * s))) := by
      dsimp only [ε]
      rw [← Real.rpow_mul hneglam_pos.le]
      congr 1
      ring
    have hε_kin : ε ^ ((N : ℝ) - 2 * s) = (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) := by
      dsimp only [ε]
      rw [← Real.rpow_mul hneglam_pos.le]
      congr 1
      field_simp [hs.ne']
      ring
    have hε_pot : ε ^ ((N : ℝ) + 2) = (-lam) ^ (-((N : ℝ) / (2 * s)) - 1 / s) := by
      dsimp only [ε]
      rw [← Real.rpow_mul hneglam_pos.le]
      congr 1
      field_simp [hs.ne']
      ring
    have hpot_le :
        (-lam) ^ (-((N : ℝ) / (2 * s)) - 1 / s) ≤ (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) := by
      refine Real.rpow_le_rpow_of_exponent_le hneglam_ge1 ?_
      have : 0 ≤ 1 / s := one_div_nonneg.mpr hs.le
      linarith
    have hA_bound :
        v.kineticEnergy + v.potentialEnergy - lam * v.mass ≤
          (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) * (g.kineticEnergy + g.potentialEnergy + g.mass) := by
      dsimp only [v]
      rw [kineticEnergy_dilateWeightedHs hs.le hε g, potentialEnergy_dilateWeightedHs hs.le hε g,
        mass_dilateWeightedHs hs.le hε g, hε_kin, hε_pot, hεN]
      have hmass_term :
          -lam * ((-lam) ^ (-((N : ℝ) / (2 * s))) * g.mass) =
            (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) * g.mass := by
        rw [Real.rpow_add hneglam_pos, Real.rpow_one]
        ring
      have hpot_nonneg := g.potentialEnergy_nonneg
      calc (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) * g.kineticEnergy +
              (-lam) ^ (-((N : ℝ) / (2 * s)) - 1 / s) * g.potentialEnergy -
              lam * ((-lam) ^ (-((N : ℝ) / (2 * s))) * g.mass)
          = (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) * g.kineticEnergy +
              (-lam) ^ (-((N : ℝ) / (2 * s)) - 1 / s) * g.potentialEnergy +
              (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) * g.mass := by
            rw [sub_eq_add_neg, ← neg_mul, hmass_term]
        _ ≤ (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) * g.kineticEnergy +
              (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) * g.potentialEnergy +
              (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) * g.mass := by
            gcongr
        _ = (-lam) ^ (-((N : ℝ) / (2 * s)) + 1) *
              (g.kineticEnergy + g.potentialEnergy + g.mass) := by ring
    have hA_nonneg : 0 ≤ v.kineticEnergy + v.potentialEnergy - lam * v.mass := by
      have hm : 0 ≤ -lam * v.mass := mul_nonneg hneglam_pos.le v.mass_nonneg
      linarith [v.kineticEnergy_nonneg, v.potentialEnergy_nonneg]
    have hq_exp_nonneg : 0 ≤ q / (q - 2) := div_nonneg hq0.le hq_sub2.le
    have hnum_rpow :
        (v.kineticEnergy + v.potentialEnergy - lam * v.mass) ^ (q / (q - 2)) ≤
          (-lam) ^ ((-((N : ℝ) / (2 * s)) + 1) * (q / (q - 2))) *
            (g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2)) := by
      calc (v.kineticEnergy + v.potentialEnergy - lam * v.mass) ^ (q / (q - 2))
          ≤ ((-lam) ^ (-((N : ℝ) / (2 * s)) + 1) *
              (g.kineticEnergy + g.potentialEnergy + g.mass)) ^ (q / (q - 2)) :=
            Real.rpow_le_rpow hA_nonneg hA_bound hq_exp_nonneg
        _ = (-lam) ^ ((-((N : ℝ) / (2 * s)) + 1) * (q / (q - 2))) *
              (g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2)) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hneglam_pos.le _) hg_sum_nonneg,
              ← Real.rpow_mul hneglam_pos.le]
    have hden_rpow :
        (v.powerEnergy q) ^ (2 / (q - 2)) =
          (-lam) ^ (-((N : ℝ) / (2 * s)) * (2 / (q - 2))) *
            (g.powerEnergy q) ^ (2 / (q - 2)) := by
      dsimp only [v]
      rw [powerEnergy_dilateWeightedHs hs.le hε q g, hεN,
        Real.mul_rpow (Real.rpow_nonneg hneglam_pos.le _) hg_pow_pos.le,
        ← Real.rpow_mul hneglam_pos.le]
    have hhalf_q : 0 ≤ 1 / 2 - 1 / q := by
      have : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hq2.le
      linarith
    have hact_bound :
        actionFunctional q lam (u lam) ≤
          (-lam) ^ (1 - α) *
            ((1 / 2 - 1 / q) *
              ((g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2)) /
                (g.powerEnergy q) ^ (2 / (q - 2)))) := by
      refine hhigh.trans ?_
      rw [hden_rpow]
      have hexp_eq :
          (-((N : ℝ) / (2 * s)) + 1) * (q / (q - 2)) -
            (-((N : ℝ) / (2 * s)) * (2 / (q - 2))) = 1 - α := by
        dsimp only [α]
        field_simp [hs.ne', hq_sub2.ne']
        ring
      have hdiv :
          ((-lam) ^ ((-((N : ℝ) / (2 * s)) + 1) * (q / (q - 2))) *
              (g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2))) /
            ((-lam) ^ (-((N : ℝ) / (2 * s)) * (2 / (q - 2))) *
              (g.powerEnergy q) ^ (2 / (q - 2))) =
          (-lam) ^ (1 - α) *
            ((g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2)) /
              (g.powerEnergy q) ^ (2 / (q - 2))) := by
        rw [mul_div_mul_comm, ← Real.rpow_sub hneglam_pos, hexp_eq]
      calc (1 / 2 - 1 / q) *
              ((v.kineticEnergy + v.potentialEnergy - lam * v.mass) ^ (q / (q - 2)) /
                ((-lam) ^ (-((N : ℝ) / (2 * s)) * (2 / (q - 2))) *
                  (g.powerEnergy q) ^ (2 / (q - 2))))
          ≤ (1 / 2 - 1 / q) *
              (((-lam) ^ ((-((N : ℝ) / (2 * s)) + 1) * (q / (q - 2))) *
                  (g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2))) /
                ((-lam) ^ (-((N : ℝ) / (2 * s)) * (2 / (q - 2))) *
                  (g.powerEnergy q) ^ (2 / (q - 2)))) := by
            gcongr
        _ = (-lam) ^ (1 - α) *
              ((1 / 2 - 1 / q) *
                ((g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2)) /
                  (g.powerEnergy q) ^ (2 / (q - 2)))) := by
            rw [hdiv]
            ring
    have hchain := hlow.trans hact_bound
    have hcoeff_pos : 0 < (1 + pohozaevRatioCoeff N s q) * ((-lam) / 2) := by positivity
    have hmul_eq :
        -(1 + pohozaevRatioCoeff N s q) * (lam / 2) * (u lam).mass =
          ((1 + pohozaevRatioCoeff N s q) * ((-lam) / 2)) * (u lam).mass := by ring
    rw [hmul_eq] at hchain
    have hdiv_le :
        (u lam).mass ≤
          ((-lam) ^ (1 - α) *
              ((1 / 2 - 1 / q) *
                ((g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2)) /
                  (g.powerEnergy q) ^ (2 / (q - 2))))) /
            ((1 + pohozaevRatioCoeff N s q) * ((-lam) / 2)) :=
      (le_div_iff₀' hcoeff_pos).mpr hchain
    refine hdiv_le.trans_eq ?_
    have hrpow_sub1 : (-lam) ^ (1 - α) / (-lam) = (-lam) ^ (-α) := by
      have : (1 - α) - 1 = -α := by ring
      rw [← Real.rpow_sub_one hneglam_pos.ne', this]
    dsimp only [C₀]
    calc ((-lam) ^ (1 - α) *
            ((1 / 2 - 1 / q) *
              ((g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2)) /
                (g.powerEnergy q) ^ (2 / (q - 2))))) /
          ((1 + pohozaevRatioCoeff N s q) * ((-lam) / 2))
        = ((-lam) ^ (1 - α) / (-lam)) *
            ((2 / (1 + pohozaevRatioCoeff N s q)) *
              ((1 / 2 - 1 / q) *
                ((g.kineticEnergy + g.potentialEnergy + g.mass) ^ (q / (q - 2)) /
                  (g.powerEnergy q) ^ (2 / (q - 2))))) := by
          field_simp [hneglam_pos.ne', h1k.ne']
      _ = C₀ * (-lam) ^ (-α) := by
          rw [hrpow_sub1]
          dsimp only [C₀]
          ring
  have htend_rhs : Tendsto (fun lam : ℝ ↦ C₀ * (-lam) ^ (-α)) atBot (nhds 0) := by
    have h1 : Tendsto (fun lam : ℝ ↦ -lam) atBot atTop := tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun y : ℝ ↦ y ^ (-α)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hα
    simpa [mul_zero] using (h2.comp h1).const_mul C₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (.of_forall fun lam ↦ (u lam).mass_nonneg)
    h_upper

end MassAsymptotics

end

end Papers.arxiv_2209_05389
