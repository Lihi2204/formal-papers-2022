module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Bhattacharjee, Vikash Kumar Dubey,
   Archan Mukhopadhyay, Sagar Chakraborty, "Periodic orbits in deterministic discrete-time
   evolutionary game dynamics: An information-theoretic perspective", arXiv:2210.00520 (v1),
   https://arxiv.org/abs/2210.00520, DOI: https://doi.org/10.1103/PhysRevE.107.064405. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00520.FixedPoints
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Periodic Orbits: HO, HSO, ISO, Double-Jensen Bounds, and Propositions 1–2

This module formalizes Section III (A–C) and Appendices B and D of `arXiv:2210.00520v1`:

1. Heterogeneity Orbits (`IsHO`) and Heterogeneity Stable Orbits (`IsHSO`): periodicity sum
   characterization, `m = 1` reductions to Nash equilibrium and ESS, exact telescoping identity,
   local asymptotic stability implies HSO, and HSO implies HO.
2. Information Stable Orbits (`IsReplicatorISO`, `IsIncentiveISO`, `IsEscortIncentiveISO`):
   reductions among the three ISO definitions and to `ESS`/`ISS`/`EISS` at `m = 1`, positivity of
   `isoResidual`, and the Appendix B double-Jensen lower bound on `klDivDiffM` for arbitrary
   finite strategy sets.
3. Propositions 1 and 2 for 2-period orbits of the two-strategy replicator map: interiority and
   prime periodicity, Section III.C HSO-to-ISO proof of Proposition 1, and Appendix D algebraic
   proof of Proposition 2 (every 2-period orbit is a periodic ISO regardless of stability) with
   Proposition 1 as a corollary.

## Source correspondence

Source file: `pre_resub2.tex` (`arXiv:2210.00520v1`):
- Sec. III.A (, Eqs. , ,
  ), Sec. III.B (, Eqs. ,
  , , ), Sec. III.C
  (, Proposition 1, Eqs. , ), Sec. III.D
  (Eq. ), Appendix B (, Eq. ),
  and Appendix D (, Proposition 2).

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open ProbabilityTheory InformationTheory Dynamics Filter Topology

namespace Papers.arxiv_2210_00520

section PrivateHelpers

private lemma sum_replicatorMap_iterate_eq_one {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → (ι → ℝ)) {x : ι → ℝ} (hx : ∑ i : ι, x i = 1) (k : ℕ) :
    ∑ i : ι, (replicatorMap f)^[k] x i = 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact sum_replicatorMap_eq_one f ih

private lemma sum_incentiveMap_iterate_eq_one {ι : Type*} [Fintype ι]
    (φ : (ι → ℝ) → (ι → ℝ)) {x : ι → ℝ} (hx : ∑ i : ι, x i = 1) (k : ℕ) :
    ∑ i : ι, (incentiveMap φ)^[k] x i = 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact sum_incentiveMap_eq_one φ ih

private lemma escortIncentiveMap_id_iterate {ι : Type*} [Fintype ι]
    (φ : (ι → ℝ) → (ι → ℝ)) {x : ι → ℝ} (hx : ∑ i : ι, x i = 1) (k : ℕ) :
    (escortIncentiveMap φ id)^[k] x = (incentiveMap φ)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext i
    simp only [escortIncentiveMap_apply, escortDist_apply, id_eq,
      sum_incentiveMap_iterate_eq_one φ hx k, div_one, incentiveMap_apply]

private lemma fin2_dot_sub {x y v : Fin 2 → ℝ} (hx : ∑ i : Fin 2, x i = 1)
    (hy : ∑ i : Fin 2, y i = 1) :
    (∑ i : Fin 2, x i * v i) - (∑ i : Fin 2, y i * v i) = (x 0 - y 0) * (v 0 - v 1) := by
  rw [Fin.sum_univ_two] at hx hy ⊢
  rw [Fin.sum_univ_two]
  have hx1 : x 1 = 1 - x 0 := by linarith
  have hy1 : y 1 = 1 - y 0 := by linarith
  rw [hx1, hy1]; ring

private lemma replicatorMap_zero_sub_of_sum_eq_one (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    {y : Fin 2 → ℝ} (hy : ∑ i : Fin 2, y i = 1) :
    replicatorMap f y 0 - y 0 = y 0 * (1 - y 0) * (f y 0 - f y 1) := by
  rw [Fin.sum_univ_two] at hy
  have hy1 : y 1 = 1 - y 0 := by linarith
  simp only [replicatorMap_apply, Fin.sum_univ_two, hy1]; ring

private lemma heterogeneity_eq_two_mul_of_sum_eq_one {y : Fin 2 → ℝ}
    (hy : ∑ i : Fin 2, y i = 1) :
    heterogeneity y = 2 * y 0 * (1 - y 0) := by
  rw [Fin.sum_univ_two] at hy
  rw [heterogeneity_def, show y 1 = 1 - y 0 by linarith]

private lemma fin2_payoff_diff_eq_two_mul_inv_het (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    f (binaryPrior u) 0 - f (binaryPrior u) 1 =
      2 * (heterogeneity (binaryPrior u))⁻¹ *
        (replicatorMap f (binaryPrior u) 0 - binaryPrior u 0) := by
  have hu0 : u ≠ 0 := hu.1.ne'
  have hu1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  rw [replicatorMap_zero_sub_of_sum_eq_one f (sum_binaryPrior u),
    binaryPrior_zero, heterogeneity_binaryPrior]
  field_simp [hu0, hu1]

private lemma hso_sum_eq_two_mul_diff_of_sum_eq_one (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (m : ℕ)
    {xHat x : Fin 2 → ℝ} (hxHat : ∑ i : Fin 2, xHat i = 1) (hx : ∑ i : Fin 2, x i = 1) :
    (∑ k ∈ Finset.range m,
        heterogeneity ((replicatorMap f)^[k] x) *
          (∑ i : Fin 2, xHat i * f ((replicatorMap f)^[k] x) i)) -
      (∑ k ∈ Finset.range m,
        heterogeneity ((replicatorMap f)^[k] x) *
          (∑ i : Fin 2, x i * f ((replicatorMap f)^[k] x) i)) =
    2 * (xHat 0 - x 0) * (((replicatorMap f)^[m] x) 0 - x 0) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range m,
      heterogeneity ((replicatorMap f)^[k] x) *
          (∑ i : Fin 2, xHat i * f ((replicatorMap f)^[k] x) i) -
        heterogeneity ((replicatorMap f)^[k] x) *
          (∑ i : Fin 2, x i * f ((replicatorMap f)^[k] x) i) =
      2 * (xHat 0 - x 0) *
        (((replicatorMap f)^[k + 1] x) 0 - ((replicatorMap f)^[k] x) 0) := by
    intro k _
    have hsumk := sum_replicatorMap_iterate_eq_one f hx k
    rw [← mul_sub, fin2_dot_sub hxHat hx, heterogeneity_eq_two_mul_of_sum_eq_one hsumk,
      Function.iterate_succ_apply', replicatorMap_zero_sub_of_sum_eq_one f hsumk]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.sum_range_sub (fun k ↦ ((replicatorMap f)^[k] x) 0) m, Function.iterate_zero_apply]

private lemma iterate_inj_of_prime_periodic {α : Type*} {T : α → α} {m : ℕ} {x : α}
    (hper : IsPrimePeriodicOrbit T m x) :
    ∀ j k : Fin m, T^[j.1] x = T^[k.1] x → j = k := by
  rw [isPrimePeriodicOrbit_def] at hper
  intro j k heq
  exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
    (hper.2.symm ▸ j.2) (hper.2.symm ▸ k.2) heq)

private lemma one_add_incentiveDelta_iterate_pos {ι : Type*} [Fintype ι]
    {φ : (ι → ℝ) → (ι → ℝ)} {m : ℕ} {x : ι → ℝ}
    (hx : ∀ j ≤ m, IsInteriorProbDist ((incentiveMap φ)^[j] x))
    {j : ℕ} (hj : j ∈ Finset.range m) (i : ι) :
    0 < 1 + incentiveDelta φ ((incentiveMap φ)^[j] x) i := by
  have hjm : j < m := Finset.mem_range.mp hj
  have hj_int := hx j hjm.le
  have hj1_int : IsInteriorProbDist (incentiveMap φ ((incentiveMap φ)^[j] x)) := by
    simpa only [Function.iterate_succ_apply'] using hx (j + 1) hjm
  have hq : 1 + incentiveDelta φ ((incentiveMap φ)^[j] x) i =
      incentiveMap φ ((incentiveMap φ)^[j] x) i / (incentiveMap φ)^[j] x i := by
    rw [incentiveMap_eq_mul_one_add_delta φ (hj_int.ne_zero i),
      mul_div_cancel_left₀ _ (hj_int.ne_zero i)]
  rw [hq]
  exact div_pos (hj1_int.pos i) (hj_int.pos i)

private lemma avg_one_add_incentiveDelta_pos {ι : Type*} [Fintype ι]
    {φ : (ι → ℝ) → (ι → ℝ)} {m : ℕ} {x : ι → ℝ} (hm : 0 < m)
    (hx : ∀ j ≤ m, IsInteriorProbDist ((incentiveMap φ)^[j] x)) (i : ι) :
    0 < 1 + ∑ j ∈ Finset.range m,
      (1 / (m : ℝ)) * incentiveDelta φ ((incentiveMap φ)^[j] x) i := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_w : ∑ _j ∈ Finset.range m, (1 / (m : ℝ)) = 1 := by simp [hm_ne]
  have harg : 1 + ∑ j ∈ Finset.range m,
        (1 / (m : ℝ)) * incentiveDelta φ ((incentiveMap φ)^[j] x) i =
      ∑ j ∈ Finset.range m,
        (1 / (m : ℝ)) * (1 + incentiveDelta φ ((incentiveMap φ)^[j] x) i) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum_w]
  rw [harg]
  exact Finset.sum_pos
    (fun j hj ↦ mul_pos (by positivity) (one_add_incentiveDelta_iterate_pos hx hj i))
    (Finset.nonempty_range_iff.mpr hm.ne')

end PrivateHelpers

section HOSection

/-- Characterization of a Heterogeneity Orbit (HO) by the periodicity sum condition
`∑_k x^{(k)}_0 (1 - x^{(k)}_0) (f_0(x^{(k)}) - f_1(x^{(k)})) = 0`. -/
theorem isHO_iff_periodicity_sum (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {m : ℕ}
    {seq : Fin m → (Fin 2 → ℝ)} (hinj : Function.Injective seq)
    (hprob : ∀ k : Fin m, IsProbDist (seq k)) :
    IsHO f seq ↔
      ∑ k : Fin m, seq k 0 * (1 - seq k 0) * (f (seq k) 0 - f (seq k) 1) = 0 := by
  have hdiff_eq : ∀ {y z : Fin 2 → ℝ}, ∑ i : Fin 2, y i = 1 → ∑ i : Fin 2, z i = 1 →
      (∑ k : Fin m, heterogeneity (seq k) * (∑ i : Fin 2, y i * f (seq k) i)) -
        (∑ k : Fin m, heterogeneity (seq k) * (∑ i : Fin 2, z i * f (seq k) i)) =
      2 * (y 0 - z 0) * ∑ k : Fin m, seq k 0 * (1 - seq k 0) * (f (seq k) 0 - f (seq k) 1) := by
    intro y z hy hz
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, fin2_dot_sub hy hz, heterogeneity_eq_two_mul_of_sum_eq_one (hprob k).sum_eq_one]
    ring
  rw [isHO_def]
  constructor
  · rintro ⟨_, _, hEq⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h1 := hEq ⟨0, hm⟩ (binaryPrior 1) (isProbDist_binaryPrior (by norm_num) le_rfl)
      have h0 := hEq ⟨0, hm⟩ (binaryPrior 0) (isProbDist_binaryPrior le_rfl (by norm_num))
      have hd := hdiff_eq (sum_binaryPrior 1) (sum_binaryPrior 0)
      rw [binaryPrior_zero, binaryPrior_zero] at hd
      linarith
  · intro hsum
    refine ⟨hinj, hprob, fun j x hx ↦ ?_⟩
    have hd := hdiff_eq (hprob j).sum_eq_one hx.sum_eq_one
    rw [hsum, mul_zero] at hd; linarith

/-- For a physical orbit of `m ≥ 1` distinct states of the two-strategy replicator map, the HO
condition is equivalent to `m`-periodicity `(replicatorMap f)^[m] xHat = xHat`. -/
theorem isHO_orbit_iff_isPeriodicPt (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {m : ℕ}
    {xHat : Fin 2 → ℝ} (hm : 0 < m)
    (hinj : Function.Injective (fun k : Fin m ↦ (replicatorMap f)^[k.1] xHat))
    (hprob : ∀ k : Fin m, IsProbDist ((replicatorMap f)^[k.1] xHat)) :
    IsHO f (fun k : Fin m ↦ (replicatorMap f)^[k.1] xHat) ↔
      (replicatorMap f)^[m] xHat = xHat := by
  have hxHat : IsProbDist xHat := by simpa using hprob ⟨0, hm⟩
  rw [isHO_iff_periodicity_sum f hinj hprob]
  have htel :
      ∑ k : Fin m, ((replicatorMap f)^[k.1] xHat) 0 * (1 - ((replicatorMap f)^[k.1] xHat) 0) *
          (f ((replicatorMap f)^[k.1] xHat) 0 - f ((replicatorMap f)^[k.1] xHat) 1) =
        ((replicatorMap f)^[m] xHat) 0 - xHat 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((replicatorMap f)^[k] xHat) 0 *
      (1 - ((replicatorMap f)^[k] xHat) 0) *
        (f ((replicatorMap f)^[k] xHat) 0 - f ((replicatorMap f)^[k] xHat) 1)) m]
    have hstep : ∀ k ∈ Finset.range m, ((replicatorMap f)^[k] xHat) 0 *
        (1 - ((replicatorMap f)^[k] xHat) 0) *
          (f ((replicatorMap f)^[k] xHat) 0 - f ((replicatorMap f)^[k] xHat) 1) =
        ((replicatorMap f)^[k + 1] xHat) 0 - ((replicatorMap f)^[k] xHat) 0 := fun k _ ↦ by
      rw [Function.iterate_succ_apply']
      exact (replicatorMap_zero_sub_of_sum_eq_one f
        (sum_replicatorMap_iterate_eq_one f hxHat.sum_eq_one k)).symm
    rw [Finset.sum_congr rfl hstep,
      Finset.sum_range_sub (fun k ↦ ((replicatorMap f)^[k] xHat) 0) m, Function.iterate_zero_apply]
  rw [htel, sub_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun heq ↦ by rw [heq]⟩
  rw [eq_binaryPrior_of_sum_eq_one (sum_replicatorMap_iterate_eq_one f hxHat.sum_eq_one m),
    h0, ← eq_binaryPrior_of_sum_eq_one hxHat.sum_eq_one]

/-- For `m = 1`, the HO condition for an interior state reduces to the Nash equilibrium condition
`x̂ · f(x̂) = x · f(x̂)` for all probability distributions `x`. -/
theorem isHO_one_iff_nash (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {xHat : Fin 2 → ℝ}
    (hxHat : IsInteriorProbDist xHat) :
    IsHO f (fun _ : Fin 1 ↦ xHat) ↔
      ∀ x : Fin 2 → ℝ, IsProbDist x →
        ∑ i : Fin 2, xHat i * f xHat i = ∑ i : Fin 2, x i * f xHat i := by
  rw [isHO_def]
  have hhet : heterogeneity xHat ≠ 0 := by
    rw [heterogeneity_def]; positivity [hxHat.pos 0, hxHat.pos 1]
  constructor
  · rintro ⟨_, _, hEq⟩ x hx
    have h0 := hEq 0 x hx
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
    exact mul_left_cancel₀ hhet h0
  · intro hnash
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ hxHat.isProbDist, fun _ x hx ↦ ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hnash x hx]

/-- Exact telescoping identity for the `m`-step HSO payoff difference of the two-strategy
replicator map. -/
theorem hso_sum_eq_two_mul_diff (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (m : ℕ)
    {xHat x : Fin 2 → ℝ} (hxHat : IsProbDist xHat) (hx : IsProbDist x) :
    (∑ k ∈ Finset.range m,
        heterogeneity ((replicatorMap f)^[k] x) *
          (∑ i : Fin 2, xHat i * f ((replicatorMap f)^[k] x) i)) -
      (∑ k ∈ Finset.range m,
        heterogeneity ((replicatorMap f)^[k] x) *
          (∑ i : Fin 2, x i * f ((replicatorMap f)^[k] x) i)) =
    2 * (xHat 0 - x 0) * (((replicatorMap f)^[m] x) 0 - x 0) :=
  hso_sum_eq_two_mul_diff_of_sum_eq_one f m hxHat.sum_eq_one hx.sum_eq_one

/-- For `m = 1`, HSO coincides with ESS. -/
theorem isHSO_one_iff_isESS (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (xHat : Fin 2 → ℝ) :
    IsHSO f 1 xHat ↔ IsESS f xHat := by
  rw [isHSO_def, isESS_def]
  simp only [Nat.zero_lt_one, true_and, Fin.forall_fin_one, Fin.val_zero,
    Function.iterate_zero_apply, Finset.sum_range_one, imp_self]
  refine and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ imp_congr_right fun hx ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ ?_
  have hhet : 0 < heterogeneity x := by rw [heterogeneity_def]; positivity [hx.pos 0, hx.pos 1]
  exact mul_lt_mul_iff_right₀ hhet

/-- A locally asymptotically stable prime `m`-periodic simplex orbit of the two-strategy replicator
map satisfies the HSO condition. -/
theorem isHSO_of_isLocallyAsymptoticallyStable {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {m : ℕ} {a : ℝ}
    (hper : IsPrimePeriodicOrbit (replicatorMap f) m (binaryPrior a))
    (hprob : ∀ k : Fin m, IsProbDist ((replicatorMap f)^[k.1] (binaryPrior a)))
    (hstab : IsDiscreteLocallyAsymptoticallyStable ((scalarReplicatorMap f)^[m]) a)
    (hcont : ∃ ρ > 0,
      ContinuousOn ((scalarReplicatorMap f)^[m]) (Set.Ioo (a - ρ) (a + ρ))) :
    IsHSO f m (binaryPrior a) := by
  obtain ⟨δ, hδ_pos, hsign⟩ := mul_sub_pos_of_isLocallyAsymptoticallyStable hstab hcont
  rw [isHSO_def]
  refine ⟨(isPrimePeriodicOrbit_def _ _ _).mp hper |>.1, hprob,
    iterate_inj_of_prime_periodic hper, δ, hδ_pos, fun x hx hne hdist ↦ ?_⟩
  have hx_eq : x = binaryPrior (x 0) := eq_binaryPrior_of_sum_eq_one hx.sum_eq_one
  have hpos := hsign (x 0) (fun h0 ↦ hne (by rw [hx_eq, h0]))
    (by rw [← dist_binaryPrior (x 0) a, ← hx_eq]; exact hdist)
  have hdiff := hso_sum_eq_two_mul_diff_of_sum_eq_one f m (sum_binaryPrior a) hx.sum_eq_one
  have hiter0 : ((replicatorMap f)^[m] x) 0 = (scalarReplicatorMap f)^[m] (x 0) := by
    conv_lhs => rw [hx_eq]
    rw [replicatorMap_iterate_binaryPrior, binaryPrior_zero]
  rw [binaryPrior_zero, hiter0] at hdiff
  linarith

/-- For a continuous `m`-th iterate, an interior HSO starting at `binaryPrior a` is `m`-periodic
and forms an HO. -/
theorem isHO_of_isHSO {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {m : ℕ} {a : ℝ}
    (ha : IsInteriorProbDist (binaryPrior a))
    (hhso : IsHSO f m (binaryPrior a))
    (hcont : ContinuousAt ((scalarReplicatorMap f)^[m]) a) :
    (replicatorMap f)^[m] (binaryPrior a) = binaryPrior a ∧
      IsHO f (fun k : Fin m ↦ (replicatorMap f)^[k.1] (binaryPrior a)) := by
  rw [isHSO_def] at hhso
  rcases hhso with ⟨hm, hprob, hinj_pts, δ, hδ_pos, hδ⟩
  obtain ⟨ha0, ha1⟩ := isInteriorProbDist_binaryPrior_iff.mp ha
  set T : ℝ → ℝ := (scalarReplicatorMap f)^[m] with hT
  have hsign : ∀ u : ℝ, 0 < u → u < 1 → u ≠ a → |u - a| < δ → (a - u) * (T u - u) > 0 := by
    intro u hu0 hu1 hne habs
    have hgt := hδ (binaryPrior u) (isInteriorProbDist_binaryPrior_iff.mpr ⟨hu0, hu1⟩)
      (fun heq ↦ hne (by simpa using congrFun heq 0)) (by rwa [dist_binaryPrior])
    have hdiff := hso_sum_eq_two_mul_diff_of_sum_eq_one f m (sum_binaryPrior a) (sum_binaryPrior u)
    have hiter0 : ((replicatorMap f)^[m] (binaryPrior u)) 0 = T u := by
      rw [replicatorMap_iterate_binaryPrior, binaryPrior_zero, hT]
    rw [binaryPrior_zero, binaryPrior_zero, hiter0] at hdiff
    linarith
  set r : ℝ := min (min a (1 - a)) δ
  have hr_pos : 0 < r := lt_min (lt_min ha0 (by linarith)) hδ_pos
  have h_inv_tend : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstep : ∀ n : ℕ, 0 < r / ((n : ℝ) + 2) ∧ r / ((n : ℝ) + 2) < r := fun n ↦
    ⟨div_pos hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]),
      div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hle : T a ≤ a := by
    let u : ℕ → ℝ := fun n ↦ a + r / ((n : ℝ) + 2)
    have hu_tend : Tendsto u atTop (nhds a) := by simpa using tendsto_const_nhds.add h_inv_tend
    refine le_of_tendsto_of_tendsto (hcont.tendsto.comp hu_tend) hu_tend
      (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨hsp, hsl⟩ := hstep n
    have hprod := hsign (u n) (by linarith)
      (by linarith [min_le_left (min a (1 - a)) δ, min_le_right a (1 - a)]) (by linarith)
      (abs_lt.mpr ⟨by linarith, by linarith [min_le_right (min a (1 - a)) δ]⟩)
    change T (u n) ≤ u n; nlinarith
  have hge : a ≤ T a := by
    let v : ℕ → ℝ := fun n ↦ a - r / ((n : ℝ) + 2)
    have hv_tend : Tendsto v atTop (nhds a) := by simpa using tendsto_const_nhds.sub h_inv_tend
    refine le_of_tendsto_of_tendsto hv_tend (hcont.tendsto.comp hv_tend)
      (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨hsp, hsl⟩ := hstep n
    have hprod := hsign (v n)
      (by linarith [min_le_left (min a (1 - a)) δ, min_le_left a (1 - a)]) (by linarith)
      (by linarith) (abs_lt.mpr ⟨by linarith [min_le_right (min a (1 - a)) δ], by linarith⟩)
    change v n ≤ T (v n); nlinarith
  have hper : (replicatorMap f)^[m] (binaryPrior a) = binaryPrior a := by
    rw [replicatorMap_iterate_binaryPrior, ← hT, le_antisymm hle hge]
  exact ⟨hper, (isHO_orbit_iff_isPeriodicPt f hm hinj_pts hprob).mpr hper⟩

end HOSection

section ISOSection

variable {ι : Type*}

/-- For `m = 1`, the replicator ISO condition coincides with ESS. -/
theorem isReplicatorISO_one_iff_isESS [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (xHat : ι → ℝ) :
    IsReplicatorISO f 1 xHat ↔ IsESS f xHat := by
  rw [isReplicatorISO_def, isESS_def]
  simp only [Nat.zero_lt_one, true_and, Fin.forall_fin_one, Fin.val_zero,
    Function.iterate_zero_apply, Finset.sum_range_one, imp_self]

/-- Under forward-invariance of the interior simplex, the incentive ISO condition for
`replicatorIncentive f` is equivalent to the replicator ISO condition for `f`. -/
theorem isIncentiveISO_replicatorIncentive_iff [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (m : ℕ)
    (xHat : ι → ℝ)
    (hinv : ∀ y : ι → ℝ, IsInteriorProbDist y → IsInteriorProbDist (replicatorMap f y)) :
    IsIncentiveISO (replicatorIncentive f) m xHat ↔ IsReplicatorISO f m xHat := by
  have hmap : incentiveMap (replicatorIncentive f) = replicatorMap f :=
    funext (incentiveMap_replicatorIncentive f)
  rw [isIncentiveISO_def, isReplicatorISO_def, hmap]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun δ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦
      imp_congr_right fun hx ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hiter_int : ∀ k : ℕ, IsInteriorProbDist ((replicatorMap f)^[k] x) := fun k ↦ by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  have hL :
      ∑ k ∈ Finset.range m, ∑ i : ι,
          xHat i * (replicatorIncentive f ((replicatorMap f)^[k] x) i /
            (replicatorMap f)^[k] x i) =
        ∑ k ∈ Finset.range m, ∑ i : ι, xHat i * f ((replicatorMap f)^[k] x) i :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp only [replicatorIncentive_apply, mul_div_cancel_left₀ _ ((hiter_int k).ne_zero i)]
  rw [hL]
  simp only [replicatorIncentive_apply]

/-- For `m = 1`, the incentive ISO condition coincides with ISS. -/
theorem isIncentiveISO_one_iff_isISS [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (xHat : ι → ℝ) :
    IsIncentiveISO φ 1 xHat ↔ IsISS φ xHat := by
  rw [isIncentiveISO_def, isISS_def]
  simp only [Nat.zero_lt_one, true_and, Fin.forall_fin_one, Fin.val_zero,
    Function.iterate_zero_apply, Finset.sum_range_one, imp_self]

/-- For forward-invariant `incentiveMap φ`, the escort-incentive ISO condition with identity
escort `σ = id` is equivalent to the incentive ISO condition. -/
theorem isEscortIncentiveISO_id_iff [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (m : ℕ)
    (xHat : ι → ℝ)
    (hinv : ∀ y : ι → ℝ, IsInteriorProbDist y → IsInteriorProbDist (incentiveMap φ y)) :
    IsEscortIncentiveISO φ id m xHat ↔ IsIncentiveISO φ m xHat := by
  rw [isEscortIncentiveISO_def, isIncentiveISO_def]
  refine and_congr_right fun hm ↦ ?_
  have hineq_iff :
      (∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
        ∑ k ∈ Finset.range m, ∑ i : ι,
            xHat i * (φ ((escortIncentiveMap φ id)^[k] x) i /
              id ((escortIncentiveMap φ id)^[k] x i)) >
          ∑ k ∈ Finset.range m, ∑ i : ι,
            (escortIncentiveMap φ id)^[k] x i *
              (φ ((escortIncentiveMap φ id)^[k] x) i /
                id ((escortIncentiveMap φ id)^[k] x i))) ↔
      (∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
        ∑ k ∈ Finset.range m, ∑ i : ι,
            xHat i * (φ ((incentiveMap φ)^[k] x) i / (incentiveMap φ)^[k] x i) >
          ∑ k ∈ Finset.range m, ∑ i : ι, φ ((incentiveMap φ)^[k] x) i) := by
    refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦
      imp_congr_right fun hx ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    have hiter_int : ∀ k : ℕ, IsInteriorProbDist ((incentiveMap φ)^[k] x) := fun k ↦ by
      induction k with
      | zero => exact hx
      | succ k ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
    have hL :
        ∑ k ∈ Finset.range m, ∑ i : ι,
            xHat i * (φ ((escortIncentiveMap φ id)^[k] x) i /
              id ((escortIncentiveMap φ id)^[k] x i)) =
          ∑ k ∈ Finset.range m, ∑ i : ι,
            xHat i * (φ ((incentiveMap φ)^[k] x) i / (incentiveMap φ)^[k] x i) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [escortIncentiveMap_id_iterate φ hx.sum_eq_one k, id_eq]
    have hR :
        ∑ k ∈ Finset.range m, ∑ i : ι,
            (escortIncentiveMap φ id)^[k] x i *
              (φ ((escortIncentiveMap φ id)^[k] x) i /
                id ((escortIncentiveMap φ id)^[k] x i)) =
          ∑ k ∈ Finset.range m, ∑ i : ι, φ ((incentiveMap φ)^[k] x) i :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [escortIncentiveMap_id_iterate φ hx.sum_eq_one k, id_eq,
          mul_div_cancel₀ _ ((hiter_int k).ne_zero i)]
    rw [hL, hR]
  constructor
  · rintro ⟨hp, hinj, hcond⟩
    have hx0 : IsProbDist xHat := by simpa using hp ⟨0, hm⟩
    refine ⟨fun k ↦ by simpa [escortIncentiveMap_id_iterate φ hx0.sum_eq_one k.1] using hp k,
      fun j k heq ↦ hinj j k (by
        rw [escortIncentiveMap_id_iterate φ hx0.sum_eq_one j.1,
          escortIncentiveMap_id_iterate φ hx0.sum_eq_one k.1]
        exact heq),
      hineq_iff.mp hcond⟩
  · rintro ⟨hp, hinj, hcond⟩
    have hx0 : IsProbDist xHat := by simpa using hp ⟨0, hm⟩
    refine ⟨fun k ↦ by simpa [escortIncentiveMap_id_iterate φ hx0.sum_eq_one k.1] using hp k,
      fun j k heq ↦ hinj j k (by
        rw [← escortIncentiveMap_id_iterate φ hx0.sum_eq_one j.1,
          ← escortIncentiveMap_id_iterate φ hx0.sum_eq_one k.1]
        exact heq),
      hineq_iff.mpr hcond⟩

/-- For `m = 1`, the escort-incentive ISO condition coincides with EISS. -/
theorem isEscortIncentiveISO_one_iff_isEISS [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ)
    (xHat : ι → ℝ) :
    IsEscortIncentiveISO φ σ 1 xHat ↔ IsEISS φ σ xHat := by
  rw [isEscortIncentiveISO_def, isEISS_def]
  simp only [Nat.zero_lt_one, true_and, Fin.forall_fin_one, Fin.val_zero,
    Function.iterate_zero_apply, Finset.sum_range_one, imp_self]

/-- Positivity of the compact ISO residual `isoResidual φ σ m xHat x` is equivalent to the
escort-incentive ISO inequality. -/
theorem isoResidual_pos_iff [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ) (m : ℕ)
    (xHat x : ι → ℝ) :
    isoResidual φ σ m xHat x > 0 ↔
      ∑ k ∈ Finset.range m, ∑ i : ι,
          xHat i * (φ ((escortIncentiveMap φ σ)^[k] x) i /
            σ ((escortIncentiveMap φ σ)^[k] x i)) >
        ∑ k ∈ Finset.range m, ∑ i : ι,
          (escortIncentiveMap φ σ)^[k] x i *
            (φ ((escortIncentiveMap φ σ)^[k] x) i /
              σ ((escortIncentiveMap φ σ)^[k] x i)) := by
  rw [isoResidual_def]
  simp only [sub_mul, Finset.sum_sub_distrib, gt_iff_lt, sub_pos]

/-- Appendix B exact decomposition of the `m`-step KL divergence change for the incentive map on an
arbitrary finite strategy set. -/
theorem klDivDiffM_incentive_eq_sum [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)} {m : ℕ}
    {xHat x : ι → ℝ} (hm : 0 < m)
    (hx : ∀ j ≤ m, IsInteriorProbDist ((incentiveMap φ)^[j] x)) :
    klDivDiffM (incentiveMap φ) m xHat x =
      -(m : ℝ) * ∑ i : ι, xHat i *
        ∑ j ∈ Finset.range m, (1 / (m : ℝ)) *
          Real.log (1 + incentiveDelta φ ((incentiveMap φ)^[j] x) i) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have htel : klDivDiffM (incentiveMap φ) m xHat x =
      ∑ j ∈ Finset.range m, klDivDiff (incentiveMap φ) xHat ((incentiveMap φ)^[j] x) := by
    rw [klDivDiffM_def]
    have hstep : ∀ j ∈ Finset.range m, klDivDiff (incentiveMap φ) xHat ((incentiveMap φ)^[j] x) =
        discreteKLDiv xHat ((incentiveMap φ)^[j + 1] x) -
          discreteKLDiv xHat ((incentiveMap φ)^[j] x) := fun j _ ↦ by
      rw [klDivDiff_def, Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hstep,
      Finset.sum_range_sub (fun j ↦ discreteKLDiv xHat ((incentiveMap φ)^[j] x)) m,
      Function.iterate_zero_apply]
  have hstep_eq : ∀ j ∈ Finset.range m, klDivDiff (incentiveMap φ) xHat ((incentiveMap φ)^[j] x) =
      -∑ i : ι, xHat i * Real.log (1 + incentiveDelta φ ((incentiveMap φ)^[j] x) i) := fun j hj ↦
    klDivDiff_incentive_eq (hx j (Finset.mem_range.mp hj).le)
      (by simpa only [Function.iterate_succ_apply'] using hx (j + 1) (Finset.mem_range.mp hj))
  rw [htel, Finset.sum_congr rfl hstep_eq, Finset.sum_neg_distrib, Finset.sum_comm, neg_mul]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp [hm_ne]

/-- First Jensen lower bound in Appendix B (over the `m` time steps). -/
theorem klDivDiffM_incentive_ge_inner_jensen [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)} {m : ℕ}
    {xHat x : ι → ℝ} (hm : 0 < m) (hxHat : IsProbDist xHat)
    (hx : ∀ j ≤ m, IsInteriorProbDist ((incentiveMap φ)^[j] x)) :
    klDivDiffM (incentiveMap φ) m xHat x ≥
      -(m : ℝ) * ∑ i : ι, xHat i * Real.log (1 + ∑ j ∈ Finset.range m,
          (1 / (m : ℝ)) * incentiveDelta φ ((incentiveMap φ)^[j] x) i) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_w : ∑ _j ∈ Finset.range m, (1 / (m : ℝ)) = 1 := by simp [hm_pos.ne']
  rw [klDivDiffM_incentive_eq_sum hm hx]
  have hle_sum :
      ∑ i : ι, xHat i * ∑ j ∈ Finset.range m,
          (1 / (m : ℝ)) * Real.log (1 + incentiveDelta φ ((incentiveMap φ)^[j] x) i) ≤
        ∑ i : ι, xHat i * Real.log (1 + ∑ j ∈ Finset.range m,
          (1 / (m : ℝ)) * incentiveDelta φ ((incentiveMap φ)^[j] x) i) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hxHat.nonneg i)
    have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.range m)
      (w := fun _ ↦ (1 / (m : ℝ))) (p := fun j ↦ 1 + incentiveDelta φ ((incentiveMap φ)^[j] x) i)
      (fun _ _ ↦ by positivity) hsum_w
      (fun j hj ↦ Set.mem_Ioi.mpr (one_add_incentiveDelta_iterate_pos hx hj i))
    simpa only [smul_eq_mul, mul_add, mul_one, Finset.sum_add_distrib, hsum_w] using hj
  linarith [mul_le_mul_of_nonneg_left hle_sum hm_pos.le]

/-- Second Jensen lower bound in Appendix B (over the strategy index `i`). -/
theorem klDivDiffM_incentive_ge_outer_jensen [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)} {m : ℕ}
    {xHat x : ι → ℝ} (hm : 0 < m) (hxHat : IsProbDist xHat)
    (hx : ∀ j ≤ m, IsInteriorProbDist ((incentiveMap φ)^[j] x)) :
    klDivDiffM (incentiveMap φ) m xHat x ≥
      -(m : ℝ) * Real.log (1 + ∑ i : ι, xHat i * ∑ j ∈ Finset.range m,
          (1 / (m : ℝ)) * incentiveDelta φ ((incentiveMap φ)^[j] x) i) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hinner := klDivDiffM_incentive_ge_inner_jensen hm hxHat hx
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := xHat)
    (p := fun i ↦ 1 + ∑ j ∈ Finset.range m,
      (1 / (m : ℝ)) * incentiveDelta φ ((incentiveMap φ)^[j] x) i)
    (fun i _ ↦ hxHat.nonneg i) hxHat.sum_eq_one
    (fun i _ ↦ Set.mem_Ioi.mpr (avg_one_add_incentiveDelta_pos hm hx i))
  simp only [smul_eq_mul, mul_add, mul_one, Finset.sum_add_distrib, hxHat.sum_eq_one] at hj
  linarith [mul_le_mul_of_nonneg_left hj hm_pos.le]

/-- Decreasing `m`-step KL divergence under the incentive map implies the `m`-step incentive ISO
inequality for arbitrary finite strategy sets. -/
theorem incentive_iso_ineq_of_klDivDiffM_neg [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)} {m : ℕ}
    {xHat x : ι → ℝ} (hm : 0 < m) (hxHat : IsProbDist xHat)
    (hx : ∀ j ≤ m, IsInteriorProbDist ((incentiveMap φ)^[j] x))
    (hneg : klDivDiffM (incentiveMap φ) m xHat x < 0) :
    ∑ j ∈ Finset.range m, ∑ i : ι,
        xHat i * (φ ((incentiveMap φ)^[j] x) i / (incentiveMap φ)^[j] x i) >
      ∑ j ∈ Finset.range m, ∑ i : ι, φ ((incentiveMap φ)^[j] x) i := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have houter := klDivDiffM_incentive_ge_outer_jensen hm hxHat hx
  set S : ℝ := ∑ i : ι, xHat i *
    ∑ j ∈ Finset.range m, (1 / (m : ℝ)) * incentiveDelta φ ((incentiveMap φ)^[j] x) i
  have hlog_pos : 0 < Real.log (1 + S) := by nlinarith
  have harg_pos : 0 < 1 + S := by
    have hrew : 1 + S = ∑ i : ι, xHat i * (1 + ∑ j ∈ Finset.range m,
        (1 / (m : ℝ)) * incentiveDelta φ ((incentiveMap φ)^[j] x) i) := by
      simp only [S, mul_add, mul_one, Finset.sum_add_distrib, hxHat.sum_eq_one]
    rw [hrew]; obtain ⟨i₀, hi₀⟩ := hxHat.exists_pos
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (hxHat.nonneg i) (avg_one_add_incentiveDelta_pos hm hx i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (avg_one_add_incentiveDelta_pos hm hx i₀)⟩
  have hgt_one : 1 < 1 + S := (Real.log_pos_iff harg_pos.le).mp hlog_pos
  have hS_pos : 0 < (m : ℝ) * S := mul_pos hm_pos (by linarith)
  have hS_eq : (m : ℝ) * S =
      (∑ j ∈ Finset.range m, ∑ i : ι,
          xHat i * (φ ((incentiveMap φ)^[j] x) i / (incentiveMap φ)^[j] x i)) -
        (∑ j ∈ Finset.range m, ∑ i : ι, φ ((incentiveMap φ)^[j] x) i) := by
    calc
      (m : ℝ) * S = ∑ i : ι, ∑ j ∈ Finset.range m,
          xHat i * incentiveDelta φ ((incentiveMap φ)^[j] x) i := by
        simp only [S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hm_ne]
      _ = ∑ j ∈ Finset.range m, ∑ i : ι,
            xHat i * incentiveDelta φ ((incentiveMap φ)^[j] x) i := Finset.sum_comm
      _ = ∑ j ∈ Finset.range m,
            ((∑ i : ι, xHat i * (φ ((incentiveMap φ)^[j] x) i / (incentiveMap φ)^[j] x i)) -
              ∑ i : ι, φ ((incentiveMap φ)^[j] x) i) := Finset.sum_congr rfl fun j _ ↦ by
        simp only [incentiveDelta_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hxHat.sum_eq_one, one_mul]
      _ = _ := Finset.sum_sub_distrib _ _
  linarith

/-- Decreasing `m`-step KL divergence under the replicator map implies the `m`-step replicator ISO
inequality for arbitrary finite strategy sets (Appendix B). -/
theorem replicator_iso_ineq_of_klDivDiffM_neg [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)} {m : ℕ}
    {xHat x : ι → ℝ} (hm : 0 < m) (hxHat : IsProbDist xHat)
    (hx : ∀ j ≤ m, IsInteriorProbDist ((replicatorMap f)^[j] x))
    (hneg : klDivDiffM (replicatorMap f) m xHat x < 0) :
    ∑ j ∈ Finset.range m, ∑ i : ι, xHat i * f ((replicatorMap f)^[j] x) i >
      ∑ j ∈ Finset.range m,
        ∑ i : ι, (replicatorMap f)^[j] x i * f ((replicatorMap f)^[j] x) i := by
  have hmap : replicatorMap f = incentiveMap (replicatorIncentive f) :=
    funext fun y ↦ (incentiveMap_replicatorIncentive f y).symm
  have hiss := incentive_iso_ineq_of_klDivDiffM_neg hm hxHat
    (by simpa [hmap] using hx) (by simpa [hmap] using hneg)
  simp only [← hmap] at hiss
  have hL :
      ∑ j ∈ Finset.range m, ∑ i : ι,
          xHat i * (replicatorIncentive f ((replicatorMap f)^[j] x) i /
            (replicatorMap f)^[j] x i) =
        ∑ j ∈ Finset.range m, ∑ i : ι, xHat i * f ((replicatorMap f)^[j] x) i :=
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp only [replicatorIncentive_apply,
        mul_div_cancel_left₀ _ ((hx j (Finset.mem_range.mp hj).le).ne_zero i)]
  rw [hL] at hiss
  simpa only [replicatorIncentive_apply] using hiss

end ISOSection

section PropositionsOneAndTwo

/-- Every 2-period orbit `{a, T a}` of the two-strategy replicator map in `[0, 1]` lies strictly in
the open interval `(0, 1)` and defines a prime 2-periodic orbit of `replicatorMap f`. -/
theorem two_period_orbit_interior {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : scalarReplicatorMap f a ∈ Set.Icc (0 : ℝ) 1)
    (hper : scalarReplicatorMap f (scalarReplicatorMap f a) = a)
    (hne : scalarReplicatorMap f a ≠ a) :
    (0 < a ∧ a < 1 ∧ 0 < scalarReplicatorMap f a ∧ scalarReplicatorMap f a < 1) ∧
      IsPrimePeriodicOrbit (replicatorMap f) 2 (binaryPrior a) := by
  have hfix0 : scalarReplicatorMap f 0 = 0 := by simp [scalarReplicatorMap_eq]
  have hfix1 : scalarReplicatorMap f 1 = 1 := by simp [scalarReplicatorMap_eq]
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun h ↦ hne (by rw [← h, hfix0])
  have ha1 : a < 1 := lt_of_le_of_ne ha.2 fun h ↦ hne (by rw [h, hfix1])
  have hb0 : 0 < scalarReplicatorMap f a :=
    lt_of_le_of_ne hb.1 fun h ↦ ha0.ne (by rw [← hper, ← h, hfix0])
  have hb1 : scalarReplicatorMap f a < 1 :=
    lt_of_le_of_ne hb.2 fun h ↦ ha1.ne' (by rw [← hper, h, hfix1])
  refine ⟨⟨ha0, ha1, hb0, hb1⟩, (isPrimePeriodicOrbit_def _ _ _).mpr ⟨by norm_num, ?_⟩⟩
  have hpt : Function.IsPeriodicPt (replicatorMap f) 2 (binaryPrior a) := by
    change (replicatorMap f)^[2] (binaryPrior a) = binaryPrior a
    rw [replicatorMap_iterate_binaryPrior]
    simpa [Function.iterate_succ_apply'] using congrArg binaryPrior hper
  have hpos : 0 < Function.minimalPeriod (replicatorMap f) (binaryPrior a) :=
    hpt.minimalPeriod_pos (by norm_num)
  have hle2 : Function.minimalPeriod (replicatorMap f) (binaryPrior a) ≤ 2 :=
    Nat.le_of_dvd (by norm_num) hpt.minimalPeriod_dvd
  have hne1 : Function.minimalPeriod (replicatorMap f) (binaryPrior a) ≠ 1 := fun h1 ↦ by
    have hmin := Function.isPeriodicPt_minimalPeriod (replicatorMap f) (binaryPrior a)
    rw [h1] at hmin
    have hfix : replicatorMap f (binaryPrior a) = binaryPrior a := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hmin
    exact hne (by simpa [scalarReplicatorMap_def] using congrFun hfix 0)
  omega

/-- Section III.C algebraic identity (Eqs. (21)–(22)) decomposing the 2-step ISO difference into
the normalized HSO difference plus the heterogeneity-weighted residual term. -/
theorem iso_two_sub_eq_hso_add_rhs (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {a u1 : ℝ}
    (hu1 : u1 ∈ Set.Ioo (0 : ℝ) 1)
    (hu2 : scalarReplicatorMap f u1 ∈ Set.Ioo (0 : ℝ) 1) :
    let xHat := binaryPrior a
    let x1 := binaryPrior u1
    let x2 := replicatorMap f x1
    let x3 := replicatorMap f x2
    (∑ k ∈ Finset.range 2,
        (∑ i : Fin 2, xHat i * f ((replicatorMap f)^[k] x1) i -
          ∑ i : Fin 2, (replicatorMap f)^[k] x1 i * f ((replicatorMap f)^[k] x1) i)) =
      (heterogeneity x1)⁻¹ *
        (∑ k ∈ Finset.range 2,
          heterogeneity ((replicatorMap f)^[k] x1) *
            (∑ i : Fin 2, xHat i * f ((replicatorMap f)^[k] x1) i -
              ∑ i : Fin 2, x1 i * f ((replicatorMap f)^[k] x1) i)) +
      2 * (heterogeneity x2)⁻¹ * (x3 0 - x2 0) *
        ((xHat 0 - x2 0) - (heterogeneity x2 / heterogeneity x1) * (xHat 0 - x1 0)) := by
  dsimp only
  set u2 : ℝ := scalarReplicatorMap f u1
  have hx2 : replicatorMap f (binaryPrior u1) = binaryPrior u2 :=
    binaryPrior_scalarReplicatorMap f u1
  have hH1 : heterogeneity (binaryPrior u1) ≠ 0 := by
    rw [heterogeneity_binaryPrior]; exact (by nlinarith [hu1.1, hu1.2] : (0 : ℝ) < _).ne'
  have hH2 : heterogeneity (binaryPrior u2) ≠ 0 := by
    rw [heterogeneity_binaryPrior]; exact (by nlinarith [hu2.1, hu2.2] : (0 : ℝ) < _).ne'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero_apply,
    Function.iterate_one, hx2, fin2_dot_sub (sum_binaryPrior a) (sum_binaryPrior u1),
    fin2_dot_sub (sum_binaryPrior a) (sum_binaryPrior u2)]
  rw [fin2_payoff_diff_eq_two_mul_inv_het f hu2]
  simp only [binaryPrior_zero]
  field_simp [hH1, hH2]; ring

/-- Proposition 1 (Section III.C): a locally asymptotically stable 2-period orbit of the
two-strategy replicator map is an ISO, proved via HSO and Eqs. (21)–(22). -/
theorem proposition1_stable_two_period_is_iso {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : scalarReplicatorMap f a ∈ Set.Icc (0 : ℝ) 1)
    (hper : scalarReplicatorMap f (scalarReplicatorMap f a) = a)
    (hne : scalarReplicatorMap f a ≠ a)
    (hcont_a : ContinuousAt (scalarReplicatorMap f) a)
    (hcont_b : ContinuousAt (scalarReplicatorMap f) (scalarReplicatorMap f a))
    (hstab : IsDiscreteLocallyAsymptoticallyStable ((scalarReplicatorMap f)^[2]) a)
    (hcont2 : ∃ ρ > 0,
      ContinuousOn ((scalarReplicatorMap f)^[2]) (Set.Ioo (a - ρ) (a + ρ))) :
    IsReplicatorISO f 2 (binaryPrior a) := by
  obtain ⟨⟨ha0, ha1, hb0, hb1⟩, hprime⟩ := two_period_orbit_interior ha hb hper hne
  have hprob : ∀ k : Fin 2, IsProbDist ((replicatorMap f)^[k.1] (binaryPrior a)) := fun k ↦ by
    fin_cases k
    · exact isProbDist_binaryPrior ha.1 ha.2
    · simpa [binaryPrior_scalarReplicatorMap] using isProbDist_binaryPrior hb.1 hb.2
  have hhso := isHSO_of_isLocallyAsymptoticallyStable hprime hprob hstab hcont2
  rw [isHSO_def] at hhso
  rcases hhso with ⟨hm, _, hinj_pts, δ₁, hδ₁_pos, hδ₁⟩
  set T : ℝ → ℝ := scalarReplicatorMap f
  set b : ℝ := T a
  let rhs : ℝ → ℝ := fun u ↦
    2 * (2 * T u * (1 - T u))⁻¹ * (T (T u) - T u) *
      ((a - T u) - (2 * T u * (1 - T u) / (2 * u * (1 - u))) * (a - u))
  have hH_a_ne : 2 * a * (1 - a) ≠ 0 := (by nlinarith : (0 : ℝ) < 2 * a * (1 - a)).ne'
  have hH_b_ne : 2 * b * (1 - b) ≠ 0 := (by nlinarith : (0 : ℝ) < 2 * b * (1 - b)).ne'
  have hcont_Hu : ContinuousAt (fun u ↦ 2 * u * (1 - u)) a :=
    (continuousAt_const.mul continuousAt_id).mul (continuousAt_const.sub continuousAt_id)
  have hcont_HTu : ContinuousAt (fun u ↦ 2 * T u * (1 - T u)) a :=
    (continuousAt_const.mul hcont_a).mul (continuousAt_const.sub hcont_a)
  have hcont_rhs : ContinuousAt rhs a :=
    ((continuousAt_const.mul (hcont_HTu.inv₀ hH_b_ne)).mul ((hcont_b.comp hcont_a).sub hcont_a)).mul
      ((continuousAt_const.sub hcont_a).sub
        ((hcont_HTu.div hcont_Hu hH_a_ne).mul (continuousAt_const.sub continuousAt_id)))
  have hrhs_a : 0 < rhs a := by
    have hval : rhs a = (a - b) ^ 2 / (b * (1 - b)) := by
      simp only [rhs, b, hper, sub_self, mul_zero, sub_zero]; field_simp [hH_b_ne]
    rw [hval]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) (mul_pos hb0 (by linarith))
  have hev_u : ∀ᶠ u in nhds a, u ∈ Set.Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ⟨ha0, ha1⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
    (hev_u.and ((hcont_a.eventually (isOpen_Ioo.mem_nhds ⟨hb0, hb1⟩)).and
      (hcont_rhs.eventually (isOpen_Ioi.mem_nhds hrhs_a))))
  rw [isReplicatorISO_def]
  refine ⟨hm, hprob, hinj_pts, min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx hne_x hdist ↦ ?_⟩
  have hx_eq : x = binaryPrior (x 0) := eq_binaryPrior_of_sum_eq_one hx.sum_eq_one
  obtain ⟨hu1, hu2, hrhs_pos⟩ := hδ₂ (by
    rw [Real.dist_eq, ← dist_binaryPrior (x 0) a, ← hx_eq]
    exact lt_of_lt_of_le hdist (min_le_right _ _))
  have hhso_pos := hδ₁ x hx hne_x (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdecomp := iso_two_sub_eq_hso_add_rhs f (a := a) hu1 hu2
  dsimp only at hdecomp
  rw [← hx_eq] at hdecomp
  have hrhs_eq :
      2 * (heterogeneity (replicatorMap f x))⁻¹ *
          (replicatorMap f (replicatorMap f x) 0 - replicatorMap f x 0) *
          ((binaryPrior a 0 - replicatorMap f x 0) -
            (heterogeneity (replicatorMap f x) / heterogeneity x) *
              (binaryPrior a 0 - x 0)) = rhs (x 0) := by
    conv_lhs => rw [hx_eq]
    simp only [rhs, T, binaryPrior_scalarReplicatorMap, heterogeneity_binaryPrior, binaryPrior_zero]
  rw [hrhs_eq] at hdecomp
  simp only [Finset.sum_sub_distrib, mul_sub] at hdecomp
  have hH_pos : 0 < (heterogeneity x)⁻¹ := by
    rw [inv_pos, heterogeneity_def]; positivity [hx.pos 0, hx.pos 1]
  have hterm1 : 0 < (heterogeneity x)⁻¹ *
      ((∑ k ∈ Finset.range 2, heterogeneity ((replicatorMap f)^[k] x) *
          ∑ i : Fin 2, binaryPrior a i * f ((replicatorMap f)^[k] x) i) -
        (∑ k ∈ Finset.range 2, heterogeneity ((replicatorMap f)^[k] x) *
          ∑ i : Fin 2, x i * f ((replicatorMap f)^[k] x) i)) :=
    mul_pos hH_pos (by linarith)
  linarith

/-- Appendix D algebraic equivalences (Eqs. (D1)–(D3)) connecting the sign of
`Δx^{(1)} Δx^{(2)} + ((H_{x2}/H_{x1}) Δx^{(1)} + Δx^{(2)}) (x^{(1)} - x̂)` directly to the
2-step ISO payoff difference. -/
theorem appendixD_equiv_iso_two (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {a u1 : ℝ}
    (hu1 : u1 ∈ Set.Ioo (0 : ℝ) 1)
    (hu2 : scalarReplicatorMap f u1 ∈ Set.Ioo (0 : ℝ) 1) :
    let xHat := binaryPrior a
    let x1 := binaryPrior u1
    let x2 := replicatorMap f x1
    let x3 := replicatorMap f x2
    ((x2 0 - x1 0) * (x3 0 - x2 0) +
        ((heterogeneity x2 / heterogeneity x1) * (x2 0 - x1 0) + (x3 0 - x2 0)) *
          (x1 0 - xHat 0) =
      heterogeneity x2 *
        ((heterogeneity x1)⁻¹ * (x2 0 - x1 0) * (x1 0 - xHat 0) +
          (heterogeneity x2)⁻¹ * (x3 0 - x2 0) * (x2 0 - xHat 0))) ∧
    (2 * ((heterogeneity x1)⁻¹ * (x2 0 - x1 0) * (x1 0 - xHat 0) +
          (heterogeneity x2)⁻¹ * (x3 0 - x2 0) * (x2 0 - xHat 0)) =
      -∑ k ∈ Finset.range 2,
        (∑ i : Fin 2, xHat i * f ((replicatorMap f)^[k] x1) i -
          ∑ i : Fin 2, (replicatorMap f)^[k] x1 i * f ((replicatorMap f)^[k] x1) i)) := by
  dsimp only
  set u2 : ℝ := scalarReplicatorMap f u1
  have hx2 : replicatorMap f (binaryPrior u1) = binaryPrior u2 :=
    binaryPrior_scalarReplicatorMap f u1
  have hH1 : heterogeneity (binaryPrior u1) ≠ 0 := by
    rw [heterogeneity_binaryPrior]; exact (by nlinarith [hu1.1, hu1.2] : (0 : ℝ) < _).ne'
  have hH2 : heterogeneity (binaryPrior u2) ≠ 0 := by
    rw [heterogeneity_binaryPrior]; exact (by nlinarith [hu2.1, hu2.2] : (0 : ℝ) < _).ne'
  constructor
  · rw [hx2]; field_simp [hH1, hH2]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero_apply,
      Function.iterate_one, hx2, fin2_dot_sub (sum_binaryPrior a) (sum_binaryPrior u1),
      fin2_dot_sub (sum_binaryPrior a) (sum_binaryPrior u2)]
    rw [fin2_payoff_diff_eq_two_mul_inv_het f hu1,
      fin2_payoff_diff_eq_two_mul_inv_het f hu2, hx2]
    field_simp [hH1, hH2]; ring

/-- Proposition 2 (Appendix D, anchored at `binaryPrior a`): every 2-period orbit of the
two-strategy replicator map satisfies the ISO condition at `binaryPrior a`, without any stability
assumption. -/
theorem proposition2_two_period_is_iso {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : scalarReplicatorMap f a ∈ Set.Icc (0 : ℝ) 1)
    (hper : scalarReplicatorMap f (scalarReplicatorMap f a) = a)
    (hne : scalarReplicatorMap f a ≠ a)
    (hcont_a : ContinuousAt (scalarReplicatorMap f) a)
    (hcont_b : ContinuousAt (scalarReplicatorMap f) (scalarReplicatorMap f a)) :
    IsReplicatorISO f 2 (binaryPrior a) := by
  obtain ⟨⟨ha0, ha1, hb0, hb1⟩, hprime⟩ := two_period_orbit_interior ha hb hper hne
  have hprob : ∀ k : Fin 2, IsProbDist ((replicatorMap f)^[k.1] (binaryPrior a)) := fun k ↦ by
    fin_cases k
    · exact isProbDist_binaryPrior ha.1 ha.2
    · simpa [binaryPrior_scalarReplicatorMap] using isProbDist_binaryPrior hb.1 hb.2
  set T : ℝ → ℝ := scalarReplicatorMap f
  set b : ℝ := T a
  let G : ℝ → ℝ := fun u ↦
    (T u - u) * (T (T u) - T u) +
      ((2 * T u * (1 - T u) / (2 * u * (1 - u))) * (T u - u) + (T (T u) - T u)) * (u - a)
  have hH_a_ne : 2 * a * (1 - a) ≠ 0 := (by nlinarith : (0 : ℝ) < 2 * a * (1 - a)).ne'
  have hcont_TT : ContinuousAt (fun u ↦ T (T u)) a := hcont_b.comp hcont_a
  have hcont_Hu : ContinuousAt (fun u ↦ 2 * u * (1 - u)) a :=
    (continuousAt_const.mul continuousAt_id).mul (continuousAt_const.sub continuousAt_id)
  have hcont_HTu : ContinuousAt (fun u ↦ 2 * T u * (1 - T u)) a :=
    (continuousAt_const.mul hcont_a).mul (continuousAt_const.sub hcont_a)
  have hcont_G : ContinuousAt G a :=
    ((hcont_a.sub continuousAt_id).mul (hcont_TT.sub hcont_a)).add
      ((((hcont_HTu.div hcont_Hu hH_a_ne).mul (hcont_a.sub continuousAt_id)).add
        (hcont_TT.sub hcont_a)).mul (continuousAt_id.sub continuousAt_const))
  have hGa : G a < 0 := by
    have hval : G a = -((b - a) ^ 2) := by
      simp only [G, b, hper, sub_self, mul_zero, add_zero]; ring
    rw [hval]
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hev_u : ∀ᶠ u in nhds a, u ∈ Set.Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ⟨ha0, ha1⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hev_u.and ((hcont_a.eventually (isOpen_Ioo.mem_nhds ⟨hb0, hb1⟩)).and
      (hcont_G.eventually (isOpen_Iio.mem_nhds hGa))))
  rw [isReplicatorISO_def]
  refine ⟨by norm_num, hprob, iterate_inj_of_prime_periodic hprime, δ, hδ_pos,
    fun x hx _ hdist ↦ ?_⟩
  have hx_eq : x = binaryPrior (x 0) := eq_binaryPrior_of_sum_eq_one hx.sum_eq_one
  obtain ⟨hu1, hu2, hGu⟩ := hδ (by
    rw [Real.dist_eq, ← dist_binaryPrior (x 0) a, ← hx_eq]; exact hdist)
  obtain ⟨hD1, hD2⟩ := appendixD_equiv_iso_two f (a := a) hu1 hu2
  rw [← hx_eq] at hD1 hD2
  have hGu_eq : G (x 0) =
      (replicatorMap f x 0 - x 0) * (replicatorMap f (replicatorMap f x) 0 - replicatorMap f x 0) +
        ((heterogeneity (replicatorMap f x) / heterogeneity x) * (replicatorMap f x 0 - x 0) +
          (replicatorMap f (replicatorMap f x) 0 - replicatorMap f x 0)) *
          (x 0 - binaryPrior a 0) := by
    conv_rhs => rw [hx_eq]
    simp only [G, T, binaryPrior_scalarReplicatorMap, heterogeneity_binaryPrior, binaryPrior_zero]
  have hH2_pos : 0 < heterogeneity (replicatorMap f x) := by
    rw [hx_eq, binaryPrior_scalarReplicatorMap, heterogeneity_binaryPrior]
    nlinarith [hu2.1, hu2.2]
  have hneg_inner :
      (heterogeneity x)⁻¹ * (replicatorMap f x 0 - x 0) * (x 0 - binaryPrior a 0) +
        (heterogeneity (replicatorMap f x))⁻¹ *
          (replicatorMap f (replicatorMap f x) 0 - replicatorMap f x 0) *
          (replicatorMap f x 0 - binaryPrior a 0) < 0 := by
    nlinarith [hD1, hGu_eq, hGu, hH2_pos]
  rw [Finset.sum_sub_distrib] at hD2
  linarith [hD2, hneg_inner]

/-- Proposition 2 (full periodic-orbit ISO form): both states of any 2-period orbit of the
two-strategy replicator map satisfy the ISO condition. -/
theorem proposition2_two_period_is_periodic_iso {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : scalarReplicatorMap f a ∈ Set.Icc (0 : ℝ) 1)
    (hper : scalarReplicatorMap f (scalarReplicatorMap f a) = a)
    (hne : scalarReplicatorMap f a ≠ a)
    (hcont_a : ContinuousAt (scalarReplicatorMap f) a)
    (hcont_b : ContinuousAt (scalarReplicatorMap f) (scalarReplicatorMap f a)) :
    IsPeriodicReplicatorISO f 2 (binaryPrior a) := by
  rw [isPeriodicReplicatorISO_def]
  refine ⟨(two_period_orbit_interior ha hb hper hne).2, fun k hk ↦ ?_⟩
  have hk2 : k = 0 ∨ k = 1 := by have := Finset.mem_range.mp hk; omega
  rcases hk2 with rfl | rfl
  · simpa using proposition2_two_period_is_iso ha hb hper hne hcont_a hcont_b
  · simp only [Function.iterate_one, binaryPrior_scalarReplicatorMap]
    exact proposition2_two_period_is_iso hb (hper.symm ▸ ha)
      (congrArg (scalarReplicatorMap f) hper) (hper.symm ▸ hne.symm)
      hcont_b (hper.symm ▸ hcont_a)

/-- Proposition 1 as an immediate corollary of Proposition 2 (Appendix D): any locally
asymptotically stable 2-period orbit of the two-strategy replicator map is a periodic ISO. -/
theorem proposition1_of_proposition2 {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : scalarReplicatorMap f a ∈ Set.Icc (0 : ℝ) 1)
    (hne : scalarReplicatorMap f a ≠ a)
    (hcont_a : ContinuousAt (scalarReplicatorMap f) a)
    (hcont_b : ContinuousAt (scalarReplicatorMap f) (scalarReplicatorMap f a))
    (hstab : IsDiscreteLocallyAsymptoticallyStable ((scalarReplicatorMap f)^[2]) a) :
    IsPeriodicReplicatorISO f 2 (binaryPrior a) := by
  have hper : scalarReplicatorMap f (scalarReplicatorMap f a) = a := by
    simpa [Function.IsFixedPt, Function.iterate_succ_apply'] using
      hstab.isDiscreteLyapunovStable.isFixedPt
  exact proposition2_two_period_is_periodic_iso ha hb hper hne hcont_a hcont_b

end PropositionsOneAndTwo

end Papers.arxiv_2210_00520

end
