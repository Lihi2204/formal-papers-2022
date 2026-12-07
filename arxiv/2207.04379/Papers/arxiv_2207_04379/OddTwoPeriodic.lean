module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_04379.OperatorEquations
public import Papers.arxiv_2207_04379.PadicPrelims

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Classification of $2$-Periodic Points of the $p$-adic Hard-Core Operator for Odd Primes

This module formalizes the $2$-periodic discriminant $D(\theta) = \theta^2 - 4\theta$ and the
classification and cardinality formulas for the set of minimal $2$-periodic points
`twoPeriodicPointSet lam` of the nonlinear $p$-adic operator
$F_\lambda : C_0(\mathbb{N}, \mathbb{Q}_p) \to C_0(\mathbb{N}, \mathbb{Q}_p)$ for odd primes
$p \ge 3$ from §3.2 of `arXiv:2207.04379v1`:

1. **$2$-periodic discriminant $D(\theta) = \theta^2 - 4\theta$**:
   `twoPeriodicDiscriminant` together with its factorization $\theta(\theta - 4)$ and vanishing
   locus $\{0, 4\}$.
2. **Odd primes $p \ge 3$**:
   - Equivalence `norm_sub_four_lt_one_iff_canonicalDigit_zero` identifying $|\theta - 4|_p < 1$
     on $|\theta|_p = 1$ with $(\theta_0 : \mathbb{Z}/p\mathbb{Z}) = 4$ (and $\theta_0 = 4$ for
     $p \ge 5$).
   - Necessary and sufficient squareness criterion `exists_sq_twoPeriodicDiscriminant_odd_iff` for
     $D(\theta)$ ($\theta \notin \{0, 4\}$), individual regime theorems, the exhaustive
     classification `natCard_twoPeriodicPointSet_of_three_le`, and concrete counterexamples and
     witnesses on $C_0(\mathbb{N}, \mathbb{Q}_5)$ and $C_0(\mathbb{N}, \mathbb{Q}_3)$.

## Main declarations

- `Papers.arxiv_2207_04379.twoPeriodicDiscriminant`,
  `Papers.arxiv_2207_04379.twoPeriodicDiscriminant_eq_mul_sub_four`,
  `Papers.arxiv_2207_04379.twoPeriodicDiscriminant_eq_zero_iff`.
- `Papers.arxiv_2207_04379.norm_sub_four_lt_one_iff_canonicalDigit_zero`,
  `Papers.arxiv_2207_04379.exists_sq_twoPeriodicDiscriminant_odd_iff`,
  `Papers.arxiv_2207_04379.natCard_twoPeriodicPointSet_of_three_le`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §3.2, line 440: `twoPeriodicDiscriminant`.
  - §3.2, Theorem 7 (eq. (3.13), lines 442–469):
    `norm_sub_four_lt_one_iff_canonicalDigit_zero`,
    `norm_sub_four_lt_one_iff_canonicalDigit_zero_eq_four`,
    `exists_sq_twoPeriodicDiscriminant_odd_iff`,
    `natCard_twoPeriodicPointSet_of_three_le_of_one_lt_norm`,
    `natCard_twoPeriodicPointSet_of_three_le_of_norm_lt_one_eq_two`,
    `natCard_twoPeriodicPointSet_of_three_le_of_norm_lt_one_eq_zero`,
    `natCard_twoPeriodicPointSet_of_three_le_of_norm_eq_one_eq_two`,
    `natCard_twoPeriodicPointSet_of_three_le_of_norm_eq_one_eq_zero`,
    `natCard_twoPeriodicPointSet_of_three_le_of_norm_sub_four_lt_one_eq_two`,
    `natCard_twoPeriodicPointSet_of_three_le_of_norm_sub_four_lt_one_eq_zero`,
    `natCard_twoPeriodicPointSet_of_three_le`.

## Source formalization notes

- **Theorem 7 (eq. (3.13), lines 451–452 of `arXiv:2207.04379v1`)**:
  In the proof (line 468), the last two branches on $|\theta|_p = 1$ are derived under
  $\theta \equiv 4 \pmod p$ (i.e. $|\theta - 4|_p < 1$, meaning $\theta_0 = 4$ for $p \ge 5$ and
  $\theta_0 = 1$ for $p = 3$; see `natCard_twoPeriodicPointSet_three_thirteen_witness`). In
  eq. (3.13), the guard $|\theta - 4|_p < 1$ is omitted from lines 451–452, so those clauses
  overlap with lines 449–450 when $|\theta|_p = |\theta - 4|_p = 1$
  (`natCard_twoPeriodicPointSet_five_three_counterexample` and
  `natCard_twoPeriodicPointSet_five_two_counterexample`).
-/

public section

namespace Papers.arxiv_2207_04379

open scoped ZeroAtInfty

/-! ### The $2$-periodic discriminant $D(\theta) = \theta^2 - 4\theta$ -/

section Discriminant

variable {p : ℕ} [Fact p.Prime]

/-- The scalar discriminant $D(\theta) = \theta^2 - 4\theta \in \mathbb{Q}_p$ governing minimal
$2$-periodic points of `hcOperator`. -/
noncomputable def twoPeriodicDiscriminant (θ : ℚ_[p]) : ℚ_[p] :=
  θ ^ 2 - 4 * θ

/-- Definitional unfolding of `twoPeriodicDiscriminant`. -/
theorem twoPeriodicDiscriminant_def (θ : ℚ_[p]) :
    twoPeriodicDiscriminant θ = θ ^ 2 - 4 * θ := by rfl

/-- At $\theta = 0$, `twoPeriodicDiscriminant` vanishes. -/
@[simp, grind =]
theorem twoPeriodicDiscriminant_zero :
    twoPeriodicDiscriminant (0 : ℚ_[p]) = 0 := by rw [twoPeriodicDiscriminant_def]; ring

/-- At $\theta = 4$, `twoPeriodicDiscriminant` vanishes. -/
@[simp, grind =]
theorem twoPeriodicDiscriminant_four :
    twoPeriodicDiscriminant (4 : ℚ_[p]) = 0 := by rw [twoPeriodicDiscriminant_def]; ring

/-- Factored form $D(\theta) = \theta(\theta - 4)$ of `twoPeriodicDiscriminant`. -/
theorem twoPeriodicDiscriminant_eq_mul_sub_four (θ : ℚ_[p]) :
    twoPeriodicDiscriminant θ = θ * (θ - 4) := by rw [twoPeriodicDiscriminant_def]; ring

/-- `twoPeriodicDiscriminant θ` equals $0$ if and only if $\theta = 0$ or $\theta = 4$. -/
@[simp, grind =]
theorem twoPeriodicDiscriminant_eq_zero_iff {θ : ℚ_[p]} :
    twoPeriodicDiscriminant θ = 0 ↔ θ = 0 ∨ θ = 4 := by
  rw [twoPeriodicDiscriminant_eq_mul_sub_four, mul_eq_zero, sub_eq_zero]

/-- For $\theta \notin \{0, 4\}$, `twoPeriodicDiscriminant θ` is nonzero. -/
theorem twoPeriodicDiscriminant_ne_zero {θ : ℚ_[p]} (h0 : θ ≠ 0) (h4 : θ ≠ 4) :
    twoPeriodicDiscriminant θ ≠ 0 := by
  rw [ne_eq, twoPeriodicDiscriminant_eq_zero_iff]; push Not; exact ⟨h0, h4⟩

end Discriminant

/-! ### Internal $p$-adic valuation and residue helpers -/

section PrivateHelpers

private lemma ite_two_zero_eq_two {P : Prop} {d : Decidable P} (h : P) :
    @ite ℕ P d 2 0 = 2 := by
  cases d with
  | isFalse hn => exact (hn h).elim
  | isTrue _ => rfl

private lemma ite_two_zero_eq_zero {P : Prop} {d : Decidable P} (h : ¬ P) :
    @ite ℕ P d 2 0 = 0 := by
  cases d with
  | isFalse _ => rfl
  | isTrue hp => exact (h hp).elim

private lemma ite_two_zero_congr {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (h : P ↔ Q) : @ite ℕ P dP 2 0 = @ite ℕ Q dQ 2 0 := by
  by_cases hP : P
  · rw [ite_two_zero_eq_two hP, ite_two_zero_eq_two (h.mp hP)]
  · rw [ite_two_zero_eq_zero hP, ite_two_zero_eq_zero (mt h.mpr hP)]

private lemma valuation_zpow_mul_coe_of_isUnit {p : ℕ} [Fact p.Prime] (m : ℤ) {z : ℤ_[p]}
    (hz : IsUnit z) :
    ((p : ℚ_[p]) ^ m * (z : ℚ_[p])).valuation = m := by
  rw [Padic.valuation_p_zpow_mul m (PadicInt.coe_ne_zero.mpr hz.ne_zero),
    PadicInt.valuation_coe, PadicInt.valuation_eq_zero_of_isUnit hz, Nat.cast_zero, add_zero]

private lemma unitPart_zpow_mul_coe_of_isUnit {p : ℕ} [Fact p.Prime] (m : ℤ) {z : ℤ_[p]}
    (hz : IsUnit z) :
    unitPart ((p : ℚ_[p]) ^ m * (z : ℚ_[p])) = z := by
  rw [unitPart_zpow_mul (PadicInt.coe_ne_zero.mpr hz.ne_zero) m, unitPart_coe_of_isUnit hz]

private lemma isUnit_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (hz : PadicInt.toZMod z ≠ 0) : IsUnit z := by
  by_contra hnu
  exact hz ((PadicInt.toZMod_eq_zero_iff_dvd z).mpr (PadicInt.not_isUnit_iff_dvd.mp hnu))

private lemma toZMod_ne_zero_of_isUnit {p : ℕ} [Fact p.Prime] {z : ℤ_[p]} (hz : IsUnit z) :
    PadicInt.toZMod z ≠ 0 := fun h0 ↦
  PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd z).mp h0) hz

private lemma isSquare_mul_sq_zmod_iff {p : ℕ} [Fact p.Prime] {c a : ZMod p} (hc : c ≠ 0) :
    IsSquare (c ^ 2 * a) ↔ IsSquare a := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨c⁻¹ * r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨c * r, by rw [hr]; ring⟩⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  calc c ^ 2 * a = r * r := hr
    _ = (c * c⁻¹) ^ 2 * (r * r) := by rw [mul_inv_cancel₀ hc, one_pow, one_mul]
    _ = c ^ 2 * ((c⁻¹ * r) * (c⁻¹ * r)) := by ring

private lemma one_lt_norm_iff_valuation_lt_zero {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]} :
    1 < ‖x‖ ↔ x ≠ 0 ∧ x.valuation < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx, ← _root_.zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp1]
  exact ⟨fun h ↦ ⟨hx, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩

private lemma norm_lt_one_iff_valuation_pos {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]}
    (hx : x ≠ 0) : ‖x‖ < 1 ↔ 0 < x.valuation := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx, ← _root_.zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp1]
  omega

private lemma norm_eq_one_iff_valuation_eq_zero {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]} :
    ‖x‖ = 1 ↔ x ≠ 0 ∧ x.valuation = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.out.ne_one
  rw [Padic.norm_eq_zpow_neg_valuation hx, ← _root_.zpow_zero (p : ℝ), zpow_right_inj₀ hp0 hp1]
  exact ⟨fun h ↦ ⟨hx, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩

end PrivateHelpers

/-! ### Odd primes $p \ge 3$: classification of $2$-periodic points -/

section OddPrimes

variable {p : ℕ} [hp : Fact p.Prime]

private lemma two_zmod_ne_zero_of_three_le (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := fun h2 ↦ by
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h2); omega

private lemma norm_four_eq_one_of_three_le (hp3 : 3 ≤ p) : ‖(4 : ℚ_[p])‖ = 1 := by
  have hcop : p.Coprime 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl]
    exact (hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd (by omega) hdvd; omega).pow_right 2
  exact_mod_cast PadicInt.norm_natCast_eq_one_iff.mpr hcop

private lemma exists_sq_disc_odd_iff_of_eq (hp2 : p ≠ 2) {θ : ℚ_[p]} (h0 : θ ≠ 0) (h4 : θ ≠ 4)
    (m : ℤ) {z : ℤ_[p]} (hz : IsUnit z)
    (hD : twoPeriodicDiscriminant θ = (p : ℚ_[p]) ^ m * (z : ℚ_[p])) :
    (∃ w : ℚ_[p], w ^ 2 = twoPeriodicDiscriminant θ) ↔
      Even m ∧ IsSquare (PadicInt.toZMod z) := by
  rw [exists_sq_eq_iff (twoPeriodicDiscriminant_ne_zero h0 h4), hD,
    valuation_zpow_mul_coe_of_isUnit m hz, natCast_canonicalDigit_zero,
    unitPart_zpow_mul_coe_of_isUnit m hz]
  simp [hp2]

/-- On the unit sphere $|\theta|_p = 1$ for an odd prime $p \ge 3$, the condition
$|\theta - 4|_p < 1$ holds if and only if the leading canonical digit $\theta_0$ reduces to $4$
modulo $p$. -/
theorem norm_sub_four_lt_one_iff_canonicalDigit_zero (hp3 : 3 ≤ p) {θ : ℚ_[p]}
    (hnorm : ‖θ‖ = 1) :
    ‖θ - 4‖ < 1 ↔ (canonicalDigit θ 0 : ZMod p) = 4 := by
  have _ := hp3
  obtain ⟨_, hval0⟩ := norm_eq_one_iff_valuation_eq_zero.mp hnorm
  have hθ_coe : ((unitPart θ : ℤ_[p]) : ℚ_[p]) = θ := by
    have h := eq_zpow_valuation_mul_unitPart θ
    rwa [hval0, _root_.zpow_zero, one_mul, eq_comm] at h
  have hsub_coe : ((unitPart θ - 4 : ℤ_[p]) : ℚ_[p]) = θ - 4 := by
    rw [PadicInt.coe_sub, hθ_coe]; norm_cast
  rw [← hsub_coe, show ‖((unitPart θ - 4 : ℤ_[p]) : ℚ_[p])‖ = ‖(unitPart θ - 4 : ℤ_[p])‖ from rfl,
    PadicInt.norm_lt_one_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd, map_sub, map_ofNat,
    sub_eq_zero, ← natCast_canonicalDigit_zero]

/-- On the unit sphere $|\theta|_p = 1$ for a prime $p \ge 5$, the condition $|\theta - 4|_p < 1$
holds if and only if the leading canonical digit $\theta_0$ equals $4$. -/
theorem norm_sub_four_lt_one_iff_canonicalDigit_zero_eq_four (hp5 : 5 ≤ p) {θ : ℚ_[p]}
    (hnorm : ‖θ‖ = 1) :
    ‖θ - 4‖ < 1 ↔ canonicalDigit θ 0 = 4 := by
  rw [norm_sub_four_lt_one_iff_canonicalDigit_zero (by omega) hnorm]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Nat.cast_ofNat]⟩
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (canonicalDigit_lt θ 0),
    show (4 : ZMod p) = ((4 : ℕ) : ZMod p) by norm_cast,
    ZMod.val_natCast_of_lt (by omega)] at hval

private lemma legendreSym_quad_eq_zero_iff_norm_sub_four_lt_one (hp3 : 3 ≤ p) {θ : ℚ_[p]}
    (hnorm : ‖θ‖ = 1) :
    legendreSym p ((canonicalDigit θ 0 : ℤ) ^ 2 - 4 * canonicalDigit θ 0) = 0 ↔
      ‖θ - 4‖ < 1 := by
  obtain ⟨hθ0, -⟩ := norm_eq_one_iff_valuation_eq_zero.mp hnorm
  rw [legendreSym.eq_zero_iff, norm_sub_four_lt_one_iff_canonicalDigit_zero hp3 hnorm]
  have hd0 : (canonicalDigit θ 0 : ZMod p) ≠ 0 := by
    rw [natCast_canonicalDigit_zero]
    exact toZMod_ne_zero_of_isUnit (isUnit_unitPart_of_ne_zero hθ0)
  have hcast : (((canonicalDigit θ 0 : ℤ) ^ 2 - 4 * canonicalDigit θ 0 : ℤ) : ZMod p) =
      (canonicalDigit θ 0 : ZMod p) * ((canonicalDigit θ 0 : ZMod p) - 4) := by push_cast; ring
  rw [hcast, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hd0, Or.inr⟩

/-- Necessary and sufficient criterion for `twoPeriodicDiscriminant θ` ($\theta \notin \{0, 4\}$)
to be a square in $\mathbb{Q}_p$ for an odd prime $p \ge 3$. -/
theorem exists_sq_twoPeriodicDiscriminant_odd_iff (hp3 : 3 ≤ p) {θ : ℚ_[p]}
    (h0 : θ ≠ 0) (h4 : θ ≠ 4) :
    (∃ w : ℚ_[p], w ^ 2 = twoPeriodicDiscriminant θ) ↔
      (1 < ‖θ‖) ∨
      (‖θ‖ < 1 ∧ Even θ.valuation ∧ legendreSym p (-(canonicalDigit θ 0 : ℤ)) = 1) ∨
      (‖θ‖ = 1 ∧
        legendreSym p ((canonicalDigit θ 0 : ℤ) ^ 2 - 4 * canonicalDigit θ 0) = 1) ∨
      (‖θ‖ = 1 ∧ ‖θ - 4‖ < 1 ∧ Even (θ - 4).valuation ∧
        legendreSym p (canonicalDigit (θ - 4) 0 : ℤ) = 1) := by
  have hp2 : p ≠ 2 := by omega
  have hp0_qp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h2_zmod : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero_of_three_le hp3
  have htoZMod_p : PadicInt.toZMod (p : ℤ_[p]) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd (p : ℤ_[p])).mpr dvd_rfl
  set u : ℤ_[p] := unitPart θ
  have hu : IsUnit u := isUnit_unitPart_of_ne_zero h0
  have hu_mod0 : PadicInt.toZMod u ≠ 0 := toZMod_ne_zero_of_isUnit hu
  have hθ_eq : θ = (p : ℚ_[p]) ^ θ.valuation * (u : ℚ_[p]) := eq_zpow_valuation_mul_unitPart θ
  rcases lt_trichotomy ‖θ‖ 1 with hlt | heq | hgt
  · have hγ_pos : 0 < θ.valuation := (norm_lt_one_iff_valuation_pos h0).mp hlt
    let k : ℕ := θ.valuation.toNat
    have hk_eq : (k : ℤ) = θ.valuation := Int.toNat_of_nonneg hγ_pos.le
    set z : ℤ_[p] := (p : ℤ_[p]) ^ k * u ^ 2 - 4 * u
    have hz_mod : PadicInt.toZMod z = (2 : ZMod p) ^ 2 * (-PadicInt.toZMod u) := by
      dsimp only [z]
      rw [map_sub, map_mul, map_pow, htoZMod_p, zero_pow (by omega), zero_mul, map_mul, map_ofNat]
      ring
    have hz_unit : IsUnit z := isUnit_of_toZMod_ne_zero <| by
      rw [hz_mod]; exact mul_ne_zero (pow_ne_zero 2 h2_zmod) (neg_ne_zero.mpr hu_mod0)
    have hD_eq : twoPeriodicDiscriminant θ = (p : ℚ_[p]) ^ θ.valuation * (z : ℚ_[p]) := by
      rw [twoPeriodicDiscriminant_def]; conv_lhs => rw [hθ_eq]
      dsimp only [z]
      rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow, PadicInt.coe_mul,
        PadicInt.coe_natCast, show ((4 : ℤ_[p]) : ℚ_[p]) = 4 by norm_cast,
        ← zpow_natCast (p : ℚ_[p]) k, hk_eq]
      ring
    have hneg_ne : ((-(canonicalDigit θ 0 : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg, Int.cast_natCast, natCast_canonicalDigit_zero, neg_ne_zero]; exact hu_mod0
    rw [exists_sq_disc_odd_iff_of_eq hp2 h0 h4 _ hz_unit hD_eq, hz_mod,
      isSquare_mul_sq_zmod_iff h2_zmod, ← natCast_canonicalDigit_zero,
      show -(canonicalDigit θ 0 : ZMod p) = ((-(canonicalDigit θ 0 : ℤ) : ℤ) : ZMod p) by simp,
      ← legendreSym.eq_one_iff p hneg_ne]
    have hnot_gt : ¬ (1 < ‖θ‖) := by linarith
    simp [hlt, hnot_gt, hlt.ne]
  · obtain ⟨-, hval0⟩ := norm_eq_one_iff_valuation_eq_zero.mp heq
    have hθ_coe : (u : ℚ_[p]) = θ := by rw [hθ_eq, hval0, _root_.zpow_zero, one_mul]
    by_cases hsub : ‖θ - 4‖ < 1
    · have hleg_quad_zero :
          legendreSym p ((canonicalDigit θ 0 : ℤ) ^ 2 - 4 * canonicalDigit θ 0) = 0 :=
        (legendreSym_quad_eq_zero_iff_norm_sub_four_lt_one hp3 heq).mpr hsub
      set m : ℤ := (θ - 4).valuation
      set w : ℤ_[p] := unitPart (θ - 4)
      have hw : IsUnit w := isUnit_unitPart_of_ne_zero (sub_ne_zero.mpr h4)
      have hw_eq : θ - 4 = (p : ℚ_[p]) ^ m * (w : ℚ_[p]) :=
        eq_zpow_valuation_mul_unitPart (θ - 4)
      have hD_eq : twoPeriodicDiscriminant θ =
          (p : ℚ_[p]) ^ m * ((u * w : ℤ_[p]) : ℚ_[p]) := by
        rw [twoPeriodicDiscriminant_eq_mul_sub_four, hw_eq]
        conv_lhs => rw [← hθ_coe]
        rw [PadicInt.coe_mul]; ring
      have hu_mod : PadicInt.toZMod u = (2 : ZMod p) ^ 2 := by
        rw [← natCast_canonicalDigit_zero,
          (norm_sub_four_lt_one_iff_canonicalDigit_zero hp3 heq).mp hsub]; ring
      have hw_ne : ((canonicalDigit (θ - 4) 0 : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, natCast_canonicalDigit_zero]; exact toZMod_ne_zero_of_isUnit hw
      rw [exists_sq_disc_odd_iff_of_eq hp2 h0 h4 _ (hu.mul hw) hD_eq, map_mul, hu_mod,
        isSquare_mul_sq_zmod_iff h2_zmod, ← natCast_canonicalDigit_zero,
        show (canonicalDigit (θ - 4) 0 : ZMod p) = ((canonicalDigit (θ - 4) 0 : ℤ) : ZMod p)
          by simp,
        ← legendreSym.eq_one_iff p hw_ne]
      simp [heq, hsub, hleg_quad_zero]
    · set z : ℤ_[p] := u ^ 2 - 4 * u
      have hquad_ne0 :
          (((canonicalDigit θ 0 : ℤ) ^ 2 - 4 * canonicalDigit θ 0 : ℤ) : ZMod p) ≠ 0 := by
        rw [ne_eq, ← legendreSym.eq_zero_iff p]
        exact mt (legendreSym_quad_eq_zero_iff_norm_sub_four_lt_one hp3 heq).mp hsub
      have hz_mod : PadicInt.toZMod z =
          (((canonicalDigit θ 0 : ℤ) ^ 2 - 4 * canonicalDigit θ 0 : ℤ) : ZMod p) := by
        dsimp only [z]
        rw [map_sub, map_pow, map_mul, map_ofNat, ← natCast_canonicalDigit_zero]; push_cast; rfl
      have hz_unit : IsUnit z := isUnit_of_toZMod_ne_zero (hz_mod ▸ hquad_ne0)
      have hD_eq : twoPeriodicDiscriminant θ = (p : ℚ_[p]) ^ (0 : ℤ) * (z : ℚ_[p]) := by
        rw [twoPeriodicDiscriminant_def, ← hθ_coe, _root_.zpow_zero, one_mul]
        dsimp only [z]
        rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul,
          show ((4 : ℤ_[p]) : ℚ_[p]) = 4 by norm_cast]
      have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
      rw [exists_sq_disc_odd_iff_of_eq hp2 h0 h4 0 hz_unit hD_eq, hz_mod,
        ← legendreSym.eq_one_iff p hquad_ne0]
      simp [hev0, heq, hsub]
  · obtain ⟨-, hγ_neg⟩ := one_lt_norm_iff_valuation_lt_zero.mp hgt
    let k : ℕ := (-θ.valuation).toNat
    have hk_eq : (k : ℤ) = -θ.valuation := Int.toNat_of_nonneg (by omega)
    set z : ℤ_[p] := u ^ 2 - 4 * (p : ℤ_[p]) ^ k * u
    have hz_mod : PadicInt.toZMod z = PadicInt.toZMod u * PadicInt.toZMod u := by
      dsimp only [z]
      rw [map_sub, sq, map_mul, map_mul, map_mul, map_pow, htoZMod_p, zero_pow (by omega),
        mul_zero, zero_mul, sub_zero]
    have hz_unit : IsUnit z :=
      isUnit_of_toZMod_ne_zero (by rw [hz_mod]; exact mul_ne_zero hu_mod0 hu_mod0)
    have hD_eq : twoPeriodicDiscriminant θ = (p : ℚ_[p]) ^ (2 * θ.valuation) * (z : ℚ_[p]) := by
      rw [twoPeriodicDiscriminant_def]; conv_lhs => rw [hθ_eq]
      dsimp only [z]
      rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_natCast, show ((4 : ℤ_[p]) : ℚ_[p]) = 4 by norm_cast,
        ← zpow_natCast (p : ℚ_[p]) k, hk_eq]
      have hzpow1 : ((p : ℚ_[p]) ^ θ.valuation) ^ 2 = (p : ℚ_[p]) ^ (2 * θ.valuation) := by
        rw [sq, ← zpow_add₀ hp0_qp, two_mul]
      have hzpow2 : (p : ℚ_[p]) ^ (2 * θ.valuation) * (p : ℚ_[p]) ^ (-θ.valuation) =
          (p : ℚ_[p]) ^ θ.valuation := by rw [← zpow_add₀ hp0_qp]; congr 1; omega
      calc ((p : ℚ_[p]) ^ θ.valuation * (u : ℚ_[p])) ^ 2 -
            4 * ((p : ℚ_[p]) ^ θ.valuation * (u : ℚ_[p]))
          = ((p : ℚ_[p]) ^ θ.valuation) ^ 2 * (u : ℚ_[p]) ^ 2 -
              4 * (((p : ℚ_[p]) ^ (2 * θ.valuation) * (p : ℚ_[p]) ^ (-θ.valuation)) *
                (u : ℚ_[p])) := by rw [hzpow2]; ring
        _ = (p : ℚ_[p]) ^ (2 * θ.valuation) *
              ((u : ℚ_[p]) ^ 2 - 4 * (p : ℚ_[p]) ^ (-θ.valuation) * (u : ℚ_[p])) := by
              rw [hzpow1]; ring
    rw [exists_sq_disc_odd_iff_of_eq hp2 h0 h4 _ hz_unit hD_eq]
    have hlhs : Even (2 * θ.valuation) ∧ IsSquare (PadicInt.toZMod z) :=
      ⟨⟨θ.valuation, by ring⟩, ⟨PadicInt.toZMod u, hz_mod⟩⟩
    simp [hlhs, hgt]

/-- Exhaustive classification of the number of minimal $2$-periodic points of `hcOperator lam`
on $C_0(\mathbb{N}, \mathbb{Q}_p)$ for every odd prime $p \ge 3$ and every parameter sequence
`lam`. -/
theorem natCard_twoPeriodicPointSet_of_three_le (hp3 : 3 ≤ p) (lam : C₀(ℕ, ℚ_[p])) :
    Nat.card (twoPeriodicPointSet lam) =
      @ite ℕ
        ((1 < ‖hcSum lam‖) ∨
         (‖hcSum lam‖ < 1 ∧ Even (hcSum lam).valuation ∧
           legendreSym p (-(canonicalDigit (hcSum lam) 0 : ℤ)) = 1) ∨
         (‖hcSum lam‖ = 1 ∧
           legendreSym p
             ((canonicalDigit (hcSum lam) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam) 0) = 1) ∨
         (‖hcSum lam‖ = 1 ∧ ‖hcSum lam - 4‖ < 1 ∧ Even (hcSum lam - 4).valuation ∧
           legendreSym p (canonicalDigit (hcSum lam - 4) 0 : ℤ) = 1))
        (Classical.propDecidable _) 2 0 := by
  rcases eq_or_ne (hcSum lam) 0 with h0 | h0
  · rw [natCard_twoPeriodicPointSet_of_eq_zero_or_eq_four (Or.inl h0)]
    exact (ite_two_zero_eq_zero (by simp [h0])).symm
  rcases eq_or_ne (hcSum lam) 4 with h4 | h4
  · rw [natCard_twoPeriodicPointSet_of_eq_zero_or_eq_four (Or.inr h4)]
    have hnorm4 : ‖(4 : ℚ_[p])‖ = 1 := norm_four_eq_one_of_three_le hp3
    have hleg4 : legendreSym p ((canonicalDigit (4 : ℚ_[p]) 0 : ℤ) ^ 2 -
        4 * canonicalDigit (4 : ℚ_[p]) 0) = 0 :=
      (legendreSym_quad_eq_zero_iff_norm_sub_four_lt_one hp3 hnorm4).mpr (by simp)
    exact (ite_two_zero_eq_zero (by simp [h4, hnorm4, hleg4])).symm
  rw [natCard_twoPeriodicPointSet h0 h4]
  have hiff := exists_sq_twoPeriodicDiscriminant_odd_iff hp3 h0 h4
  rw [twoPeriodicDiscriminant_def] at hiff
  exact ite_two_zero_congr hiff

/-- For an odd prime $p \ge 3$ and $\left|\sum_n \lambda_n\right|_p > 1$, `hcOperator lam`
has exactly $2$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_of_three_le_of_one_lt_norm (hp3 : 3 ≤ p)
    {lam : C₀(ℕ, ℚ_[p])} (hnorm : 1 < ‖hcSum lam‖) :
    Nat.card (twoPeriodicPointSet lam) = 2 := by
  rw [natCard_twoPeriodicPointSet_of_three_le hp3 lam]
  exact ite_two_zero_eq_two (Or.inl hnorm)

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p < 1$, $v_p(\sum_n \lambda_n)$
is even, and $\left(\frac{-\theta_0}{p}\right) = 1$, `hcOperator lam` has exactly $2$ minimal
$2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_of_three_le_of_norm_lt_one_eq_two (hp3 : 3 ≤ p)
    {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ < 1) (heven : Even (hcSum lam).valuation)
    (hleg : legendreSym p (-(canonicalDigit (hcSum lam) 0 : ℤ)) = 1) :
    Nat.card (twoPeriodicPointSet lam) = 2 := by
  rw [natCard_twoPeriodicPointSet_of_three_le hp3 lam]
  exact ite_two_zero_eq_two (Or.inr (Or.inl ⟨hnorm, heven, hleg⟩))

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p < 1$ and either
$v_p(\sum_n \lambda_n)$ is odd or $\left(\frac{-\theta_0}{p}\right) = -1$, `hcOperator lam`
has $0$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_of_three_le_of_norm_lt_one_eq_zero (hp3 : 3 ≤ p)
    {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ < 1)
    (h : ¬ Even (hcSum lam).valuation ∨
      legendreSym p (-(canonicalDigit (hcSum lam) 0 : ℤ)) = -1) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [natCard_twoPeriodicPointSet_of_three_le hp3 lam]
  refine ite_two_zero_eq_zero ?_
  rintro (hgt | ⟨-, hev, hleg1⟩ | ⟨heq, -⟩ | ⟨heq, -⟩) <;> try linarith
  rcases h with hodd | hleg_neg
  · exact hodd hev
  · omega

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p = 1$ and
$\left(\frac{\theta_0^2 - 4\theta_0}{p}\right) = 1$, `hcOperator lam` has exactly $2$ minimal
$2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_of_three_le_of_norm_eq_one_eq_two (hp3 : 3 ≤ p)
    {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ = 1)
    (hleg : legendreSym p
      ((canonicalDigit (hcSum lam) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam) 0) = 1) :
    Nat.card (twoPeriodicPointSet lam) = 2 := by
  rw [natCard_twoPeriodicPointSet_of_three_le hp3 lam]
  exact ite_two_zero_eq_two (Or.inr (Or.inr (Or.inl ⟨hnorm, hleg⟩)))

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p = 1$ and
$\left(\frac{\theta_0^2 - 4\theta_0}{p}\right) = -1$, `hcOperator lam` has $0$ minimal
$2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_of_three_le_of_norm_eq_one_eq_zero (hp3 : 3 ≤ p)
    {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ = 1)
    (hleg : legendreSym p
      ((canonicalDigit (hcSum lam) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam) 0) = -1) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [natCard_twoPeriodicPointSet_of_three_le hp3 lam]
  refine ite_two_zero_eq_zero ?_
  rintro (hgt | ⟨hlt, -⟩ | ⟨-, hleg1⟩ | ⟨-, hsub, -⟩) <;> try linarith
  have := (legendreSym_quad_eq_zero_iff_norm_sub_four_lt_one hp3 hnorm).mpr hsub; omega

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p = 1$,
$\left|\sum_n \lambda_n - 4\right|_p < 1$, $v_p(\sum_n \lambda_n - 4)$ is even, and the leading
canonical digit of $\sum_n \lambda_n - 4$ is a quadratic residue modulo $p$, `hcOperator lam`
has exactly $2$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_of_three_le_of_norm_sub_four_lt_one_eq_two (hp3 : 3 ≤ p)
    {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ = 1) (hsub : ‖hcSum lam - 4‖ < 1)
    (heven : Even (hcSum lam - 4).valuation)
    (hleg : legendreSym p (canonicalDigit (hcSum lam - 4) 0 : ℤ) = 1) :
    Nat.card (twoPeriodicPointSet lam) = 2 := by
  rw [natCard_twoPeriodicPointSet_of_three_le hp3 lam]
  exact ite_two_zero_eq_two (Or.inr (Or.inr (Or.inr ⟨hnorm, hsub, heven, hleg⟩)))

/-- For an odd prime $p \ge 3$, when $\left|\sum_n \lambda_n\right|_p = 1$,
$\left|\sum_n \lambda_n - 4\right|_p < 1$, and either $v_p(\sum_n \lambda_n - 4)$ is odd or the
leading canonical digit of $\sum_n \lambda_n - 4$ is a quadratic nonresidue modulo $p$,
`hcOperator lam` has $0$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_of_three_le_of_norm_sub_four_lt_one_eq_zero (hp3 : 3 ≤ p)
    {lam : C₀(ℕ, ℚ_[p])} (hnorm : ‖hcSum lam‖ = 1) (hsub : ‖hcSum lam - 4‖ < 1)
    (h : ¬ Even (hcSum lam - 4).valuation ∨
      legendreSym p (canonicalDigit (hcSum lam - 4) 0 : ℤ) = -1) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [natCard_twoPeriodicPointSet_of_three_le hp3 lam]
  refine ite_two_zero_eq_zero ?_
  rintro (hgt | ⟨hlt, -⟩ | ⟨-, hleg1⟩ | ⟨-, -, hev, hleg_sub⟩) <;> try linarith
  · have := (legendreSym_quad_eq_zero_iff_norm_sub_four_lt_one hp3 hnorm).mpr hsub; omega
  · rcases h with hodd | hleg_neg
    · exact hodd hev
    · omega

end OddPrimes

/-! ### Odd-prime concrete counterexamples and witnesses -/

section OddPrimeExamples

private lemma odd_unit_natCast_norm_and_digit {p m : ℕ} [Fact p.Prime] (hm : p.Coprime m) :
    ‖((m : ℕ) : ℚ_[p])‖ = 1 ∧ canonicalDigit ((m : ℕ) : ℚ_[p]) 0 = m % p := by
  have hu : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_natCast_of_coprime hm
  refine ⟨PadicInt.norm_natCast_eq_one_iff.mpr hm, ?_⟩
  rw [← PadicInt.coe_natCast, canonicalDigit_coe_of_isUnit hu, PadicInt.digit_zero,
    PadicInt.appr_natCast, pow_one]

private lemma zmod_five_not_isSquare {k : ℤ} (h0 : ¬ (5 : ℤ) ∣ 0 - k)
    (h1 : ¬ (5 : ℤ) ∣ 1 - k) (h2 : ¬ (5 : ℤ) ∣ 4 - k) :
    ¬ IsSquare (k : ZMod 5) := by
  rintro ⟨x, hx⟩
  have hdv : (5 : ℤ) ∣ ((x.val : ℤ) ^ 2 - k) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((x.val : ℤ) ^ 2 - k) 5).mp <| by
      push_cast
      rw [ZMod.natCast_zmod_val]
      linear_combination hx.symm
  have hxlt : x.val < 5 := x.val_lt
  interval_cases hxv : x.val
  · exact h0 (by simpa using hdv)
  · exact h1 (by simpa using hdv)
  · exact h2 (by simpa using hdv)
  · exact h2 (by obtain ⟨q, hq⟩ := hdv; exact ⟨q - 1, by linear_combination hq⟩)
  · exact h1 (by obtain ⟨q, hq⟩ := hdv; exact ⟨q - 3, by linear_combination hq⟩)

/-- Concrete witness at $p = 5$ for $\lambda = 3 e_0 \in C_0(\mathbb{N}, \mathbb{Q}_5)$:
$\theta = 3 \notin \{0, 4\}$ satisfies $|\theta|_5 = 1$, $2 \mid v_5(\theta - 4)$, and
$\left(\frac{(\theta - 4)_0}{5}\right) = \left(\frac{4}{5}\right) = 1$, while
$\left(\frac{\theta_0^2 - 4\theta_0}{5}\right) = \left(\frac{-3}{5}\right) = -1$ and
`twoPeriodicPointSet lam` has cardinality $0$ because $|\theta - 4|_5 = 1 \not< 1$. -/
theorem natCard_twoPeriodicPointSet_five_three_counterexample :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 3
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ ‖hcSum lam‖ = 1 ∧
      Even (hcSum lam - 4).valuation ∧
      legendreSym 5 (canonicalDigit (hcSum lam - 4) 0 : ℤ) = 1 ∧
      legendreSym 5
        ((canonicalDigit (hcSum lam) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam) 0) = -1 ∧
      Nat.card (twoPeriodicPointSet lam) = 0 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  set lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 3
  have hsum : hcSum lam = ((3 : ℕ) : ℚ_[5]) := by rw [hcSum_single]; norm_num
  obtain ⟨hnorm3, hd3⟩ := odd_unit_natCast_norm_and_digit (p := 5) (m := 3) (by decide)
  have hsub_eq : hcSum lam - 4 = ((-1 : ℤ_[5]) : ℚ_[5]) := by
    rw [hsum, PadicInt.coe_neg, PadicInt.coe_one]; norm_num
  have hnorm_sub : ‖hcSum lam - 4‖ = 1 := by
    rw [hsum, show ((3 : ℕ) : ℚ_[5]) - 4 = -1 by norm_num, norm_neg, norm_one]
  have hval_sub : (hcSum lam - 4).valuation = 0 :=
    (norm_eq_one_iff_valuation_eq_zero.mp hnorm_sub).2
  have hd_sub : canonicalDigit (hcSum lam - 4) 0 = 4 := by
    rw [hsub_eq, canonicalDigit_coe_of_isUnit isUnit_one.neg, PadicInt.neg_one_digit]
  have h4ne : ((4 : ℤ) : ZMod 5) ≠ 0 := fun h ↦
    (by decide : ¬ (5 : ℤ) ∣ 4) ((ZMod.intCast_zmod_eq_zero_iff_dvd 4 5).mp h)
  have hleg_sub : legendreSym 5 (canonicalDigit (hcSum lam - 4) 0 : ℤ) = 1 := by
    rw [hd_sub]
    exact (legendreSym.eq_one_iff 5 h4ne).mpr ⟨2, by norm_num⟩
  have hleg_quad : legendreSym 5
      ((canonicalDigit (hcSum lam) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam) 0) = -1 := by
    rw [hsum, hd3, show ((3 % 5 : ℕ) : ℤ) ^ 2 - 4 * ((3 % 5 : ℕ) : ℤ) = -3 by decide]
    exact (legendreSym.eq_neg_one_iff 5).mpr
      (zmod_five_not_isSquare (by decide) (by decide) (by decide))
  exact ⟨by rw [hsum]; norm_num, by rw [hsum]; norm_num, hsum ▸ hnorm3,
    by rw [hval_sub]; exact ⟨0, rfl⟩, hleg_sub, hleg_quad,
    natCard_twoPeriodicPointSet_of_three_le_of_norm_eq_one_eq_zero (by omega)
      (hsum ▸ hnorm3) hleg_quad⟩

/-- Concrete witness at $p = 5$ for $\lambda = 2 e_0 \in C_0(\mathbb{N}, \mathbb{Q}_5)$:
$\theta = 2 \notin \{0, 4\}$ satisfies $|\theta|_5 = 1$ and
$\left(\frac{(\theta - 4)_0}{5}\right) = \left(\frac{3}{5}\right) = -1$, while
$\left(\frac{\theta_0^2 - 4\theta_0}{5}\right) = \left(\frac{-4}{5}\right) = 1$ and
`twoPeriodicPointSet lam` has cardinality $2$ because $|\theta - 4|_5 = 1 \not< 1$. -/
theorem natCard_twoPeriodicPointSet_five_two_counterexample :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 2
    hcSum lam ≠ 0 ∧ hcSum lam ≠ 4 ∧ ‖hcSum lam‖ = 1 ∧
      legendreSym 5 (canonicalDigit (hcSum lam - 4) 0 : ℤ) = -1 ∧
      legendreSym 5
        ((canonicalDigit (hcSum lam) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam) 0) = 1 ∧
      Nat.card (twoPeriodicPointSet lam) = 2 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  set lam : C₀(ℕ, ℚ_[5]) := ZeroAtInftyContinuousMap.single 0 2
  have hsum : hcSum lam = ((2 : ℕ) : ℚ_[5]) := by rw [hcSum_single]; norm_num
  obtain ⟨hnorm2, hd2⟩ := odd_unit_natCast_norm_and_digit (p := 5) (m := 2) (by decide)
  have hu2 : IsUnit (2 : ℤ_[5]) := PadicInt.isUnit_natCast_of_coprime (by decide : Nat.Coprime 5 2)
  have hd_sub : canonicalDigit (hcSum lam - 4) 0 = 3 := by
    have hcoe : hcSum lam - 4 = ((-2 : ℤ_[5]) : ℚ_[5]) := by
      rw [hsum, PadicInt.coe_neg, show ((2 : ℤ_[5]) : ℚ_[5]) = 2 by norm_cast]; norm_num
    have hmod : ((canonicalDigit (hcSum lam - 4) 0 : ℕ) : ZMod 5) = ((3 : ℕ) : ZMod 5) := by
      rw [natCast_canonicalDigit_zero, hcoe, unitPart_coe_of_isUnit hu2.neg, map_neg, map_ofNat]
      have hz : (((-2 - 3 : ℤ) : ZMod 5)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (-2 - 3) 5).mpr (by decide)
      push_cast at hz
      linear_combination hz
    have hval := congrArg ZMod.val hmod
    rwa [ZMod.val_natCast_of_lt (canonicalDigit_lt _ 0),
      ZMod.val_natCast_of_lt (by decide : 3 < 5)] at hval
  have hleg_sub : legendreSym 5 (canonicalDigit (hcSum lam - 4) 0 : ℤ) = -1 := by
    rw [hd_sub]
    exact (legendreSym.eq_neg_one_iff 5).mpr
      (zmod_five_not_isSquare (by decide) (by decide) (by decide))
  have hm4ne : ((-4 : ℤ) : ZMod 5) ≠ 0 := fun h ↦
    (by decide : ¬ (5 : ℤ) ∣ -4) ((ZMod.intCast_zmod_eq_zero_iff_dvd (-4) 5).mp h)
  have hm4sq : IsSquare ((-4 : ℤ) : ZMod 5) := ⟨1, by
    have hz : ((((-4) - 1 * 1 : ℤ) : ZMod 5)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((-4) - 1 * 1) 5).mpr (by decide)
    push_cast at hz
    linear_combination hz⟩
  have hleg_quad : legendreSym 5
      ((canonicalDigit (hcSum lam) 0 : ℤ) ^ 2 - 4 * canonicalDigit (hcSum lam) 0) = 1 := by
    rw [hsum, hd2, show ((2 % 5 : ℕ) : ℤ) ^ 2 - 4 * ((2 % 5 : ℕ) : ℤ) = -4 by decide]
    exact (legendreSym.eq_one_iff 5 hm4ne).mpr hm4sq
  exact ⟨by rw [hsum]; norm_num, by rw [hsum]; norm_num, hsum ▸ hnorm2, hleg_sub, hleg_quad,
    natCard_twoPeriodicPointSet_of_three_le_of_norm_eq_one_eq_two (by omega)
      (hsum ▸ hnorm2) hleg_quad⟩

/-- Concrete positive witness at $p = 3$ for $\lambda = 13 e_0 \in C_0(\mathbb{N}, \mathbb{Q}_3)$:
$\theta = 13 = 4 + 3^2$ satisfies $|\theta|_3 = 1$, $0 < |\theta - 4|_3 < 1$ (with
$\theta_0 = 1 \equiv 4 \pmod 3$), $v_3(\theta - 4) = 2$ even, and
$\left(\frac{(\theta - 4)_0}{3}\right) = 1$, giving $2$ minimal $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_three_thirteen_witness :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 13
    ‖hcSum lam‖ = 1 ∧ 0 < ‖hcSum lam - 4‖ ∧ ‖hcSum lam - 4‖ < 1 ∧
      Even (hcSum lam - 4).valuation ∧
      legendreSym 3 (canonicalDigit (hcSum lam - 4) 0 : ℤ) = 1 ∧
      Nat.card (twoPeriodicPointSet lam) = 2 := by
  set lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 13
  have hsum : hcSum lam = ((13 : ℕ) : ℚ_[3]) := by rw [hcSum_single]; norm_num
  obtain ⟨hnorm13, -⟩ := odd_unit_natCast_norm_and_digit (p := 3) (m := 13) (by decide)
  have h9 : hcSum lam - 4 = ((3 : ℕ) : ℚ_[3]) ^ (2 : ℤ) * ((1 : ℤ_[3]) : ℚ_[3]) := by
    rw [hsum, PadicInt.coe_one]; norm_num
  have h9_ne : hcSum lam - 4 ≠ 0 := by rw [hsum]; norm_num
  have hval9 : (hcSum lam - 4).valuation = 2 := by
    rw [h9, valuation_zpow_mul_coe_of_isUnit 2 isUnit_one]
  have hlt9 : ‖hcSum lam - 4‖ < 1 := (norm_lt_one_iff_valuation_pos h9_ne).mpr (by omega)
  have hleg9 : legendreSym 3 (canonicalDigit (hcSum lam - 4) 0 : ℤ) = 1 := by
    rw [h9, canonicalDigit_def, unitPart_zpow_mul_coe_of_isUnit 2 isUnit_one, PadicInt.digit_zero,
      show (1 : ℤ_[3]) = ((1 : ℕ) : ℤ_[3]) by norm_cast, PadicInt.appr_natCast]
    simp
  have hev9 : Even (hcSum lam - 4).valuation := by rw [hval9]; exact ⟨1, rfl⟩
  exact ⟨hsum ▸ hnorm13, norm_pos_iff.mpr h9_ne, hlt9, hev9, hleg9,
    natCard_twoPeriodicPointSet_of_three_le_of_norm_sub_four_lt_one_eq_two (le_refl 3)
      (hsum ▸ hnorm13) hlt9 hev9 hleg9⟩

end OddPrimeExamples

end Papers.arxiv_2207_04379
