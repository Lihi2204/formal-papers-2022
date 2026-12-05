module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2204_01077.SpherePolesCones
public import Papers.arxiv_2204_01077.WidthBounds

import Mathlib.Basic.Real.Basic

/-!
# Brillouin Chamber Size Bounds (`arXiv:2204.01077`, §§6.1–6.2)

Formalization of upper bounds on chamber diameters and volumes in the `k`-th Brillouin zone of
`0 ∈ ℤᵈ` (`§6.1`), and existence of arbitrarily small bounded perturbations of `ℤᵈ` whose zones
contain chambers of uniformly lower-bounded diameter and volume for all `k ≥ 1` (`§6.2`),
together with explicit errata disproofs for `d = 0` and `τ < 0`.

## Main declarations

In `Papers.arxiv_2204_01077`:
- `diam_le_of_mem_brillouinChambers_intLattice`
- `volume_le_of_mem_brillouinChambers_intLattice`
- `size_for_integer_lattices`
- `volume_size_for_integer_lattices`
- `isBigO_diam_brillouinChambers_intLattice`
- `isBigO_volume_brillouinChambers_intLattice`
- `size_for_perturbed_integer_lattices`
- `brillouinZone_two_empty_finZero`, `not_exists_chamber_finZero`,
  `not_perturbationMagnitude_le_of_neg`

## Source correspondence

Corresponds to `Brillouin_20240318.tex`, Section 6:
- Section 6.1 (, lines 1084–1113):
  `diam_le_of_mem_brillouinChambers_intLattice`,
  `volume_le_of_mem_brillouinChambers_intLattice`, `size_for_integer_lattices`,
  `volume_size_for_integer_lattices`, `isBigO_diam_brillouinChambers_intLattice`,
  `isBigO_volume_brillouinChambers_intLattice`.
- Section 6.2 (, lines 1136–1174):
  `size_for_perturbed_integer_lattices`.

## Formalization Notes

- : requires `1 ≤ d` (at `d = 0`,
  `brillouinZone 2 b (Set.range ψ) = ∅` and `brillouinChambers 2 b (Set.range ψ) = ∅` for
  every `ψ` and `b`) and `0 ≤ τ` (since `0 ≤ perturbationMagnitude ψ`, making
  `perturbationMagnitude ψ ≤ τ` unsatisfiable for `τ < 0`).
-/

public section

namespace Papers.arxiv_2204_01077

open MeasureTheory
open scoped Asymptotics ENNReal Pointwise RealInnerProductSpace

/-! ### Section 6.1: Chamber Size Bounds for Integer Lattices -/

section IntegerLatticeSize

private lemma volume_le_ofReal_diam_pow {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs_ne : s.Nonempty) (hs_bdd : Bornology.IsBounded s) :
    volume s ≤ ENNReal.ofReal (Metric.diam s ^ d) := by
  obtain ⟨x₀, hx₀⟩ := hs_ne
  let a : Fin d → ℝ := fun i ↦ sInf ((fun y : EuclideanSpace ℝ (Fin d) ↦ y i) '' s)
  let cubePi : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦ Set.Icc (a i) (a i + Metric.diam s)
  have hbdd_below : ∀ i : Fin d, BddBelow ((fun y : EuclideanSpace ℝ (Fin d) ↦ y i) '' s) := by
    intro i
    refine ⟨x₀ i - Metric.diam s, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hcoord : |x₀ i - y i| ≤ dist x₀ y := by
      rw [dist_eq_norm]
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x₀ - y) i
    have hle := hcoord.trans (Metric.dist_le_diam_of_mem hs_bdd hx₀ hy)
    linarith [(abs_le.mp hle).2]
  have hsub : s ⊆ (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' cubePi := by
    intro x hx i _
    refine ⟨csInf_le (hbdd_below i) ⟨x, hx, rfl⟩, ?_⟩
    have hle_sInf : x i - Metric.diam s ≤ a i := by
      refine le_csInf ⟨x i, x, hx, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hcoord : |x i - y i| ≤ dist x y := by
        rw [dist_eq_norm]
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
      linarith [(abs_le.mp (hcoord.trans (Metric.dist_le_diam_of_mem hs_bdd hx hy))).2]
    linarith
  have hmeas : NullMeasurableSet cubePi volume :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
  calc volume s ≤ volume ((@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' cubePi) := measure_mono hsub
    _ = volume cubePi := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas
    _ = ∏ i : Fin d, volume (Set.Icc (a i) (a i + Metric.diam s)) := volume_pi_pi _
    _ = ∏ _i : Fin d, ENNReal.ofReal (Metric.diam s) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Real.volume_Icc, add_sub_cancel_left]
    _ = ENNReal.ofReal (Metric.diam s ^ d) := by
        rw [Finset.prod_const, Finset.card_fin, ENNReal.ofReal_pow Metric.diam_nonneg]

private lemma two_le_sqrt_mul_unitBallVolume_rpow {d : ℕ} (hd : 1 ≤ d) :
    2 ≤ Real.sqrt d * unitBallVolume d ^ (1 / (d : ℝ)) := by
  have hsub : unitCubeAround (0 : EuclideanSpace ℝ (Fin d)) ⊆
      Metric.closedBall 0 (Real.sqrt d / 2) := fun z hz ↦
    Metric.mem_closedBall.mpr (dist_le_half_sqrt_of_mem_unitCubeAround hz)
  have hvol := (volume_unitCubeAround_zero d).symm.trans_le (measure_mono hsub)
  rw [volume_closedBall_eq_unitBallVolume hd 0 (by positivity), ← ENNReal.ofReal_one] at hvol
  have hnu : 0 < unitBallVolume d := unitBallVolume_pos d
  have h1 : 1 ≤ unitBallVolume d * (Real.sqrt d / 2) ^ d := by
    by_contra hlt; push Not at hlt
    have hlt' : ENNReal.ofReal (unitBallVolume d * (Real.sqrt d / 2) ^ d) < ENNReal.ofReal 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt
    exact hlt'.not_ge hvol
  have hpow : (1 : ℝ) ^ d ≤ (Real.sqrt d / 2 * unitBallVolume d ^ (1 / (d : ℝ))) ^ d := by
    rw [one_pow, mul_pow, one_div,
      Real.rpow_inv_natCast_pow hnu.le (Nat.ne_of_gt hd)]
    linarith
  have hle : 1 ≤ Real.sqrt d / 2 * unitBallVolume d ^ (1 / (d : ℝ)) := by
    by_contra hlt; push Not at hlt
    have hlt' := pow_lt_pow_left₀ hlt (by positivity) (Nat.ne_of_gt hd)
    linarith
  linarith

private lemma one_le_of_chamber_threshold {d k : ℕ} (hd : 2 ≤ d)
    (hk : unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d ≤ (k : ℝ)) : 1 ≤ k := by
  have hnu := unitBallVolume_pos d
  have htwo := two_le_sqrt_mul_unitBallVolume_rpow (by omega : 1 ≤ d)
  have hpow : (1 : ℝ) ≤ unitBallVolume d * (Real.sqrt d / 2) ^ d := by
    have h1 : (1 : ℝ) ≤ (Real.sqrt d / 2 * unitBallVolume d ^ (1 / (d : ℝ))) ^ d :=
      one_le_pow₀ (by linarith)
    rwa [mul_pow, one_div, Real.rpow_inv_natCast_pow hnu.le (by omega), mul_comm] at h1
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hbig : (1 : ℝ) < unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d := by
    have hlt_pow : (Real.sqrt d / 2) ^ d < (18 * (d : ℝ) * Real.sqrt d) ^ d :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) (by omega)
    nlinarith
  have hk_gt : (1 : ℝ) < (k : ℝ) := hbig.trans_le hk
  exact Nat.one_le_cast.mp hk_gt.le

private lemma not_dist_gt_of_mem_openChamber_norm_le {d k : ℕ} (hd : 2 ≤ d)
    (hk : unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d ≤ (k : ℝ))
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hSA : (S : Set _) ⊆ intLattice d \ {0})
    (hSc : S.card = k - 1) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openChamberOfCloserSet 0 (intLattice d) (S : Set _))
    (hy : y ∈ openChamberOfCloserSet 0 (intLattice d) (S : Set _))
    (hxy_norm : ‖x‖ ≤ ‖y‖)
    (hdist :
      (18 * (d : ℝ) * Real.sqrt d) * unitBallVolume d ^ (1 / (d : ℝ)) *
        (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ)) < dist x y) : False := by
  have hk1 : 1 ≤ k := one_le_of_chamber_threshold hd hk
  have hd_pos : (0 : ℝ) < d := by positivity
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hnu_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  set ρ : ℝ := ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ))
  have hρ_ge : 18 * (d : ℝ) * Real.sqrt d ≤ ρ := by
    have hdiv : (18 * (d : ℝ) * Real.sqrt d) ^ d ≤ (k : ℝ) / unitBallVolume d :=
      (le_div_iff₀' hnu_pos).mpr hk
    dsimp [ρ]
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hd_pos]
    exact_mod_cast hdiv
  have hy_zone : y ∈ brillouinZone k 0 (intLattice d) := by
    have hch : IsBrillouinChamber k 0 (intLattice d)
        (closure (openChamberOfCloserSet 0 (intLattice d) (S : Set _))) :=
      ⟨S, hSA, hSc, ⟨y, hy⟩, rfl⟩
    exact hch.subset_brillouinZone isLocallyFinitePointSet_intLattice (subset_closure hy)
  set r : ℝ := ‖x‖; set R : ℝ := ‖y‖
  have hR_min : ρ - Real.sqrt d / 2 < R := by
    have h1 := ballRadius_sub_lt_zoneMinDist hd hk1
    have h2 := zoneMinDist_le_dist hy_zone
    rw [dist_zero_right] at h2
    exact h1.trans_le h2
  have hR_cone : (18 * (d : ℝ) - 1 / 2) * Real.sqrt d ≤ R := by linarith
  have hR_sd : Real.sqrt d < R := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hR_two_thirds : (2 / 3 : ℝ) * ρ < R := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hsd_le : Real.sqrt d / 2 ≤ ρ / 3 := by nlinarith
    linarith
  set Dk : ℝ := (18 * (d : ℝ) * Real.sqrt d) * unitBallVolume d ^ (1 / (d : ℝ)) *
    (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ))
  have hDk_pos : 0 < Dk := by positivity
  have hxy : x ≠ y := dist_pos.mp (hDk_pos.trans hdist)
  obtain ⟨i, sgn, -, hp_cone⟩ :=
    poles_and_cones (by omega : 1 ≤ d) y hR_cone (sub_ne_zero.mpr hxy.symm)
  set p : EuclideanSpace ℝ (Fin d) := nearbySphereIntPoint y R i sgn
  have hpL : p ∈ intLattice d := by
    rw [intLattice_def, SetLike.mem_coe]; exact nearbySphereIntPoint_mem_lattice y R i sgn
  have hpy : p ≠ y := nearbySphereIntPoint_ne_center y hR_sd i sgn
  have hp_dist : dist p y ≤ R := dist_nearbySphereIntPoint_le y hR_sd.le i sgn
  have hp_gap : R - dist p y ≤
      2 * Real.sqrt d * (2 * Real.sqrt d / R) ^ (1 - (1 : ℝ) / 2 ^ (d - 1)) :=
    sub_dist_nearbySphereIntPoint_le y hR_sd.le i sgn
  set θ₀ : ℝ := Real.arccos (1 / (3 * Real.sqrt d))
  have hsd_ge1 : 1 ≤ Real.sqrt d :=
    Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d))
  have hcos_val : Real.cos θ₀ = 1 / (3 * Real.sqrt d) :=
    Real.cos_arccos (by linarith [show (0 : ℝ) ≤ 1 / (3 * Real.sqrt d) by positivity])
      ((div_le_one (by positivity)).mpr (by linarith))
  have hθ₀_nn : 0 ≤ θ₀ := Real.arccos_nonneg _
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by positivity)
  set q : ℝ := 1 - (1 : ℝ) / 2 ^ (d - 1)
  have hq_pos : 0 < q := by
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ d - 1)
    have : (1 : ℝ) / (2 : ℝ) ^ (d - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow2
    dsimp [q]; linarith
  have hq_le1 : q ≤ 1 := by dsimp [q]; linarith [show (0 : ℝ) ≤ 1 / 2 ^ (d - 1) by positivity]
  set α : ℝ := 3 * Real.sqrt d * unitBallVolume d ^ (1 / (d : ℝ))
  have hα_ge6 : 6 ≤ α := by
    have := two_le_sqrt_mul_unitBallVolume_rpow (by omega : 1 ≤ d)
    dsimp [α]; linarith
  have hdiv_lt : 2 * Real.sqrt d / R < α / (k : ℝ) ^ (1 / (d : ℝ)) := by
    have hR_pos : 0 < (2 / 3 : ℝ) * ρ := by positivity
    have hlt1 : 2 * Real.sqrt d / R < 2 * Real.sqrt d / ((2 / 3 : ℝ) * ρ) :=
      div_lt_div_of_pos_left (by positivity) hR_pos hR_two_thirds
    have hρ_eq : ρ = (k : ℝ) ^ (1 / (d : ℝ)) / unitBallVolume d ^ (1 / (d : ℝ)) :=
      Real.div_rpow hk_pos.le hnu_pos.le _
    have heq : 2 * Real.sqrt d / ((2 / 3 : ℝ) * ρ) = α / (k : ℝ) ^ (1 / (d : ℝ)) := by
      rw [hρ_eq]; dsimp [α]
      have hkpow_ne : (k : ℝ) ^ (1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      have hnupow_ne : unitBallVolume d ^ (1 / (d : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hnu_pos _).ne'
      field_simp [hkpow_ne, hnupow_ne]
    rwa [← heq]
  have hrpow_lt : (2 * Real.sqrt d / R) ^ q < (α / (k : ℝ) ^ (1 / (d : ℝ))) ^ q :=
    Real.rpow_lt_rpow (by positivity) hdiv_lt hq_pos
  have hα_pow : α ^ q ≤ α := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ α) hq_le1
  have hk_pow : ((k : ℝ) ^ (1 / (d : ℝ))) ^ (-q) =
      (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ)) := by
    rw [← Real.rpow_mul hk_pos.le]
    congr 1; dsimp [q]; ring
  have hgap_bound :
      2 * Real.sqrt d * (α / (k : ℝ) ^ (1 / (d : ℝ))) ^ q ≤ Dk / (3 * Real.sqrt d) := by
    have hkpow_pos : 0 < (k : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hk_pos _
    rw [Real.div_rpow (by positivity) hkpow_pos.le, div_eq_mul_inv, ← Real.rpow_neg hkpow_pos.le,
      hk_pow]
    calc 2 * Real.sqrt d * (α ^ q * (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ)))
        ≤ 2 * Real.sqrt d * (α * (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ))) := by
          gcongr
      _ = 6 * Real.sqrt d ^ 2 * unitBallVolume d ^ (1 / (d : ℝ)) *
            (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ)) := by dsimp [α]; ring
      _ = 6 * (d : ℝ) * unitBallVolume d ^ (1 / (d : ℝ)) *
            (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ)) := by
          rw [Real.sq_sqrt hd_pos.le]
      _ = Dk / (3 * Real.sqrt d) := by dsimp [Dk]; field_simp [hsd_pos.ne']; ring
  have hgap_lt : R - dist p y < dist x y * Real.cos θ₀ := by
    have hmul : 2 * Real.sqrt d * (2 * Real.sqrt d / R) ^ q <
        2 * Real.sqrt d * (α / (k : ℝ) ^ (1 / (d : ℝ))) ^ q :=
      mul_lt_mul_of_pos_left hrpow_lt (by positivity)
    have hDk_cos : Dk / (3 * Real.sqrt d) < dist x y * Real.cos θ₀ := by
      rw [hcos_val, mul_one_div]
      exact div_lt_div_of_pos_right hdist (by positivity)
    exact hp_gap.trans_lt (lt_trans (hmul.trans_le hgap_bound) hDk_cos)
  have hr_lt : r < dist p x :=
    hemisphere_cap_dist_gt hxy_norm hxy hpy hp_cone hθ₀_nn hθ₀_lt hgap_lt
  have hp_ne0 : p ≠ 0 := by
    intro h0; rw [h0, dist_zero_left] at hr_lt; exact hr_lt.false
  have hpS : p ∈ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    by_contra hp_not
    have hgt : dist y 0 < dist y p := hy.2 p ⟨⟨hpL, hp_ne0⟩, hp_not⟩
    rw [dist_zero_right, dist_comm] at hgt
    exact hgt.not_ge hp_dist
  have hpx_lt : dist x p < dist x 0 := hx.1 p hpS
  rw [dist_zero_right, dist_comm x p] at hpx_lt
  exact hpx_lt.not_gt hr_lt

/-- **Chamber Diameter Bound at Threshold**:
for `2 ≤ d` and `ν_d (18 d √d)^d ≤ k`, every chamber in the `k`-th Brillouin zone of `0 ∈ ℤᵈ`
has diameter at most `(18 d √d) ν_d^(1/d) k^((-1 + 1/2^(d-1))/d)`. -/
theorem diam_le_of_mem_brillouinChambers_intLattice {d k : ℕ} (hd : 2 ≤ d)
    (hk : unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d ≤ (k : ℝ))
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : C ∈ brillouinChambers k 0 (intLattice d)) :
    Metric.diam C ≤
      (18 * (d : ℝ) * Real.sqrt d) * unitBallVolume d ^ (1 / (d : ℝ)) *
        (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ)) := by
  rw [mem_brillouinChambers_iff, isBrillouinChamber_iff] at hC
  obtain ⟨S, hSA, hSc, -, rfl⟩ := hC
  set Dk : ℝ := (18 * (d : ℝ) * Real.sqrt d) * unitBallVolume d ^ (1 / (d : ℝ)) *
    (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ))
  have hk1 : 1 ≤ k := one_le_of_chamber_threshold hd hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hnu_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hDk_nn : 0 ≤ Dk := by positivity
  have hopen_dist : ∀ x ∈ openChamberOfCloserSet 0 (intLattice d) (S : Set _),
      ∀ y ∈ openChamberOfCloserSet 0 (intLattice d) (S : Set _), dist x y ≤ Dk := by
    intro x hx y hy
    by_contra hlt; push Not at hlt
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · exact not_dist_gt_of_mem_openChamber_norm_le hd hk hSA hSc hx hy hxy hlt
    · exact not_dist_gt_of_mem_openChamber_norm_le hd hk hSA hSc hy hx hyx
        (dist_comm x y ▸ hlt)
  refine Metric.diam_le_of_forall_dist_le hDk_nn fun x hx y hy ↦ ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨x', hx', hxx'⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨y', hy', hyy'⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  rw [dist_comm y y'] at hyy'
  linarith [dist_triangle x x' y, dist_triangle x' y' y, hopen_dist x' hx' y' hy']

/-- **Chamber Volume Bound at Threshold**:
for `2 ≤ d` and `ν_d (18 d √d)^d ≤ k`, every chamber in the `k`-th Brillouin zone of `0 ∈ ℤᵈ`
has volume at most `(18 d √d)^d ν_d k^(-1 + 1/2^(d-1))`. -/
theorem volume_le_of_mem_brillouinChambers_intLattice {d k : ℕ} (hd : 2 ≤ d)
    (hk : unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d ≤ (k : ℝ))
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : C ∈ brillouinChambers k 0 (intLattice d)) :
    volume C ≤
      ENNReal.ofReal ((18 * (d : ℝ) * Real.sqrt d) ^ d * unitBallVolume d *
        (k : ℝ) ^ (-1 + 1 / (2 : ℝ) ^ (d - 1))) := by
  have hk1 : 1 ≤ k := one_le_of_chamber_threshold hd hk
  have hC_sub : C ⊆ brillouinZone k 0 (intLattice d) :=
    IsBrillouinChamber.subset_brillouinZone isLocallyFinitePointSet_intLattice hC
  have hdiam := diam_le_of_mem_brillouinChambers_intLattice hd hk hC
  obtain ⟨S, -, -, ⟨x₀, hx₀⟩, rfl⟩ := hC
  have hC_ne : (closure (openChamberOfCloserSet 0 (intLattice d) (S : Set _))).Nonempty :=
    ⟨x₀, subset_closure hx₀⟩
  have hcomp : IsCompact (brillouinZone k 0 (intLattice d)) := by
    simpa [range_intVec] using
      (isBoundedPerturbation_intVec d).isCompact_brillouinZone (by omega) hk1
  have hC_bdd : Bornology.IsBounded
      (closure (openChamberOfCloserSet 0 (intLattice d) (S : Set _))) :=
    hcomp.isBounded.subset hC_sub
  have hvol := volume_le_ofReal_diam_pow hC_ne hC_bdd
  have hpow_eq : ((18 * (d : ℝ) * Real.sqrt d) * unitBallVolume d ^ (1 / (d : ℝ)) *
        (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ))) ^ d =
      (18 * (d : ℝ) * Real.sqrt d) ^ d * unitBallVolume d *
        (k : ℝ) ^ (-1 + 1 / (2 : ℝ) ^ (d - 1)) := by
    have hnu := (unitBallVolume_pos d).le
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [mul_pow, mul_pow, one_div, Real.rpow_inv_natCast_pow hnu (by omega),
      ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_nn]
    congr 1; congr 1; field_simp
  refine hvol.trans ?_
  rw [← hpow_eq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ Metric.diam_nonneg hdiam d)

/-- **Size for Integer Lattices**:
for every `d ≥ 2`, every chamber in the `k`-th Brillouin zone of `0 ∈ ℤᵈ` has diameter at most
`O(k^((-1 + 1/2^(d-1))/d))`, and for `k ≥ ν_d (18 d √d)^d` at most
`(18 d √d) ν_d^(1/d) k^((-1 + 1/2^(d-1))/d)`. -/
theorem size_for_integer_lattices {d : ℕ} (hd : 2 ≤ d) :
    (∃ M > 0, ∀ k : ℕ, 1 ≤ k → ∀ C ∈ brillouinChambers k 0 (intLattice d),
      Metric.diam C ≤ M * (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ))) ∧
    (∀ {k : ℕ}, unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d ≤ (k : ℝ) →
      ∀ C ∈ brillouinChambers k 0 (intLattice d),
        Metric.diam C ≤
          (18 * (d : ℝ) * Real.sqrt d) * unitBallVolume d ^ (1 / (d : ℝ)) *
            (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ))) := by
  refine ⟨?_, fun hk C hC ↦ diam_le_of_mem_brillouinChambers_intLattice hd hk hC⟩
  have hd_pos : (0 : ℝ) < d := by positivity
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hnu_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  set D₀ : ℝ := (18 * (d : ℝ) * Real.sqrt d) * unitBallVolume d ^ (1 / (d : ℝ))
  set K₀ : ℕ := Nat.ceil (unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d) + 1
  set e : ℝ := (-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ)
  set B : ℝ := 2 * (((K₀ : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2)
  have hK₀_pos : (0 : ℝ) < K₀ := by positivity
  have he_neg : e ≤ 0 := by
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ d - 1)
    have : (1 : ℝ) / (2 : ℝ) ^ (d - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow2
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd_pos.le
  have hD₀_pos : 0 < D₀ := by positivity
  set M : ℝ := max D₀ (B / (K₀ : ℝ) ^ e)
  refine ⟨M, lt_of_lt_of_le hD₀_pos (le_max_left _ _), fun k hk C hC ↦ ?_⟩
  by_cases hbig : K₀ ≤ k
  · have hthresh : unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d ≤ (k : ℝ) := by
      have hceil := Nat.le_ceil (unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d)
      have hk' :
          (Nat.ceil (unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hbig
      exact hceil.trans hk'
    calc Metric.diam C ≤ D₀ * (k : ℝ) ^ e :=
          diam_le_of_mem_brillouinChambers_intLattice hd hthresh hC
      _ ≤ M * (k : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  · push Not at hbig
    have hC_sub : C ⊆ brillouinZone k 0 (intLattice d) :=
      IsBrillouinChamber.subset_brillouinZone isLocallyFinitePointSet_intLattice hC
    have hRmax : zoneMaxDist k 0 (intLattice d) ≤
        ((K₀ : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2 := by
      have h1 := (width_for_integer_lattices_of_one_le hd hk).2.1.2
      have h2 : ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) ≤
          ((K₀ : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast hbig.le) hnu_pos.le) (by positivity)
      linarith
    have hdiam_C : Metric.diam C ≤ B := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
      have hx' := dist_le_zoneMaxDist (by omega) hk (isBoundedPerturbation_intVec d)
        (range_intVec.symm ▸ hC_sub hx)
      have hy' := dist_le_zoneMaxDist (by omega) hk (isBoundedPerturbation_intVec d)
        (range_intVec.symm ▸ hC_sub hy)
      rw [range_intVec] at hx' hy'
      calc dist x y ≤ dist x 0 + dist y 0 := dist_triangle_right x y 0
        _ ≤ zoneMaxDist k 0 (intLattice d) + zoneMaxDist k 0 (intLattice d) := add_le_add hx' hy'
        _ ≤ B := by dsimp [B]; linarith
    have hk_pow_ge : (K₀ : ℝ) ^ e ≤ (k : ℝ) ^ e :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk) (by exact_mod_cast hbig.le) he_neg
    have hKe_pos : 0 < (K₀ : ℝ) ^ e := Real.rpow_pos_of_pos hK₀_pos _
    have hB_nn : 0 ≤ B := by positivity
    calc Metric.diam C ≤ B := hdiam_C
      _ = (B / (K₀ : ℝ) ^ e) * (K₀ : ℝ) ^ e := by field_simp [hKe_pos.ne']
      _ ≤ M * (K₀ : ℝ) ^ e := mul_le_mul_of_nonneg_right (le_max_right _ _) hKe_pos.le
      _ ≤ M * (k : ℝ) ^ e :=
          mul_le_mul_of_nonneg_left hk_pow_ge ((le_trans hD₀_pos.le (le_max_left _ _)))

/-- **Chamber Volume Size for Integer Lattices**:
for every `d ≥ 2`, every chamber in the `k`-th Brillouin zone of `0 ∈ ℤᵈ` has volume at most
`O(k^(-1 + 1/2^(d-1)))`, and for `k ≥ ν_d (18 d √d)^d` at most
`(18 d √d)^d ν_d k^(-1 + 1/2^(d-1))`. -/
theorem volume_size_for_integer_lattices {d : ℕ} (hd : 2 ≤ d) :
    (∃ M > 0, ∀ k : ℕ, 1 ≤ k → ∀ C ∈ brillouinChambers k 0 (intLattice d),
      volume C ≤ ENNReal.ofReal (M * (k : ℝ) ^ (-1 + 1 / (2 : ℝ) ^ (d - 1)))) ∧
    (∀ {k : ℕ}, unitBallVolume d * (18 * (d : ℝ) * Real.sqrt d) ^ d ≤ (k : ℝ) →
      ∀ C ∈ brillouinChambers k 0 (intLattice d),
        volume C ≤
          ENNReal.ofReal ((18 * (d : ℝ) * Real.sqrt d) ^ d * unitBallVolume d *
            (k : ℝ) ^ (-1 + 1 / (2 : ℝ) ^ (d - 1)))) := by
  refine ⟨?_, fun hk C hC ↦ volume_le_of_mem_brillouinChambers_intLattice hd hk hC⟩
  obtain ⟨M, hM_pos, hM⟩ := (size_for_integer_lattices hd).1
  refine ⟨M ^ d, pow_pos hM_pos d, fun k hk C hC ↦ ?_⟩
  have hC_sub : C ⊆ brillouinZone k 0 (intLattice d) :=
    IsBrillouinChamber.subset_brillouinZone isLocallyFinitePointSet_intLattice hC
  have hdiam := hM k hk C hC
  obtain ⟨S, -, -, ⟨x₀, hx₀⟩, rfl⟩ := hC
  have hC_ne : (closure (openChamberOfCloserSet 0 (intLattice d) (S : Set _))).Nonempty :=
    ⟨x₀, subset_closure hx₀⟩
  have hcomp : IsCompact (brillouinZone k 0 (intLattice d)) := by
    simpa [range_intVec] using
      (isBoundedPerturbation_intVec d).isCompact_brillouinZone (by omega) hk
  have hC_bdd : Bornology.IsBounded
      (closure (openChamberOfCloserSet 0 (intLattice d) (S : Set _))) :=
    hcomp.isBounded.subset hC_sub
  have hpow_eq : (M * (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ))) ^ d =
      M ^ d * (k : ℝ) ^ (-1 + 1 / (2 : ℝ) ^ (d - 1)) := by
    rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg k)]
    congr 1; congr 1; field_simp
  refine (volume_le_ofReal_diam_pow hC_ne hC_bdd).trans ?_
  rw [← hpow_eq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ Metric.diam_nonneg hdiam d)

/-- Asymptotic `=O` diameter form of `size_for_integer_lattices`. -/
theorem isBigO_diam_brillouinChambers_intLattice {d : ℕ} (hd : 2 ≤ d) :
    (fun k : ℕ ↦ sSup (Metric.diam '' brillouinChambers k 0 (intLattice d))) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ))) := by
  obtain ⟨M, hM_pos, hM⟩ := (size_for_integer_lattices hd).1
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, (Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_⟩
  have hs_nn : 0 ≤ sSup (Metric.diam '' brillouinChambers k 0 (intLattice d)) :=
    Real.sSup_nonneg fun _ hx ↦ by rcases hx with ⟨_, _, rfl⟩; exact Metric.diam_nonneg
  have hr_nn : 0 ≤ (k : ℝ) ^ ((-1 + 1 / (2 : ℝ) ^ (d - 1)) / (d : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg k) _
  rw [Real.norm_of_nonneg hs_nn, Real.norm_of_nonneg hr_nn]
  refine Real.sSup_le (fun _ hx ↦ ?_) (mul_nonneg hM_pos.le hr_nn)
  rcases hx with ⟨C, hC, rfl⟩
  exact hM k hk C hC

/-- Asymptotic `=O` volume form of `size_for_integer_lattices`. -/
theorem isBigO_volume_brillouinChambers_intLattice {d : ℕ} (hd : 2 ≤ d) :
    (fun k : ℕ ↦ sSup ((fun C ↦ (volume C).toReal) '' brillouinChambers k 0 (intLattice d)))
        =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-1 + 1 / (2 : ℝ) ^ (d - 1))) := by
  obtain ⟨M, hM_pos, hM⟩ := (volume_size_for_integer_lattices hd).1
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, (Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_⟩
  have hs_nn : 0 ≤ sSup ((fun C ↦ (volume C).toReal) '' brillouinChambers k 0 (intLattice d)) :=
    Real.sSup_nonneg fun _ hx ↦ by rcases hx with ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg
  have hr_nn : 0 ≤ (k : ℝ) ^ (-1 + 1 / (2 : ℝ) ^ (d - 1)) :=
    Real.rpow_nonneg (Nat.cast_nonneg k) _
  rw [Real.norm_of_nonneg hs_nn, Real.norm_of_nonneg hr_nn]
  refine Real.sSup_le (fun _ hx ↦ ?_) (mul_nonneg hM_pos.le hr_nn)
  rcases hx with ⟨C, hC, rfl⟩
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM_pos.le hr_nn) (hM k hk C hC)

end IntegerLatticeSize

/-! ### Section 6.2: Large Chambers for Perturbed Integer Lattices -/

section PerturbedLatticeSize

private lemma exists_openChamber_witness_intLattice {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ intLattice d \ {0} ∧ S.card = k - 1 ∧
      x ∈ openChamberOfCloserSet 0 (intLattice d) (S : Set _) ∧ 1 / 2 < ‖x‖ := by
  obtain ⟨z, hz⟩ := (isBoundedPerturbation_intVec d).nonempty_brillouinZone hd (by omega : 1 ≤ k)
  rw [range_intVec, brillouinZone_eq_sUnion_brillouinChambers (by omega : 1 ≤ k)
    isLocallyFinitePointSet_intLattice] at hz
  obtain ⟨C, hC, _⟩ := Set.mem_sUnion.mp hz
  rw [mem_brillouinChambers_iff, isBrillouinChamber_iff] at hC
  obtain ⟨S, hSA, hSc, ⟨x, hx⟩, rfl⟩ := hC
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀S⟩ := hS_ne
  have ha₀_lat := hSA ha₀S
  have hdist1 : 1 ≤ dist a₀ 0 :=
    one_le_dist_of_mem_intLattice_ne ha₀_lat.1 zero_mem_intLattice ha₀_lat.2
  have hxa₀ : dist x a₀ < dist x 0 := hx.1 a₀ ha₀S
  have htri : dist a₀ 0 ≤ dist a₀ x + dist x 0 := dist_triangle a₀ x 0
  rw [dist_comm a₀ x] at htri
  simp only [dist_zero_right] at hdist1 hxa₀ htri
  exact ⟨S, x, hSA, hSc, hx, by linarith⟩

private noncomputable def shiftPt {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if q = 0 then 0
  else if ‖x‖ < dist x q ∧ dist x q < ‖x‖ + τ then ((‖x‖ + τ) / dist x q - 1) • (q - x)
  else if ‖x‖ - τ < dist x q ∧ dist x q < ‖x‖ then ((‖x‖ - τ) / dist x q - 1) • (q - x)
  else 0

private lemma shiftPt_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    shiftPt x τ 0 = 0 := by simp [shiftPt]

private lemma norm_shiftPt_lt {d : ℕ} {x q : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hτ0 : 0 < τ) (hτ : τ < 1 / 2) (hx : 1 / 2 < ‖x‖) : ‖shiftPt x τ q‖ < τ := by
  dsimp [shiftPt]
  split_ifs with hq0 h1 h2
  · rw [norm_zero]; exact hτ0
  · have hd_pos : 0 < dist x q := (by linarith : 0 < ‖x‖).trans h1.1
    have hsub_pos : 0 < ‖x‖ + τ - dist x q := sub_pos.mpr h1.2
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm q x]
    have hcoeff : |(‖x‖ + τ) / dist x q - 1| = (‖x‖ + τ - dist x q) / dist x q := by
      rw [show (‖x‖ + τ) / dist x q - 1 = (‖x‖ + τ - dist x q) / dist x q by
        field_simp [hd_pos.ne']]
      exact abs_of_pos (div_pos hsub_pos hd_pos)
    rw [hcoeff, div_mul_cancel₀ _ hd_pos.ne']; linarith [h1.1]
  · have hd_pos : 0 < dist x q := (by linarith : 0 < ‖x‖ - τ).trans h2.1
    have hsub_pos : 0 < dist x q - (‖x‖ - τ) := sub_pos.mpr h2.1
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm q x]
    have hcoeff : |(‖x‖ - τ) / dist x q - 1| = (dist x q - (‖x‖ - τ)) / dist x q := by
      rw [show (‖x‖ - τ) / dist x q - 1 = -(dist x q - (‖x‖ - τ)) / dist x q by
        field_simp [hd_pos.ne']; ring, abs_div, abs_neg, abs_of_pos hsub_pos, abs_of_pos hd_pos]
    rw [hcoeff, div_mul_cancel₀ _ hd_pos.ne']; linarith [h2.2]
  · rw [norm_zero]; exact hτ0

private lemma dist_add_shiftPt_le_of_lt {d : ℕ} {x q : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hτ : τ < 1 / 2) (hx : 1 / 2 < ‖x‖) (hq0 : q ≠ 0) (hq : dist x q < ‖x‖) :
    dist (q + shiftPt x τ q) x ≤ ‖x‖ - τ := by
  dsimp [shiftPt]
  split_ifs with h0 h1 h2
  · exact absurd h0 hq0
  · exact absurd h1.1 hq.not_gt
  · have hd_pos : 0 < dist x q := (by linarith : 0 < ‖x‖ - τ).trans h2.1
    have heq : (q + ((‖x‖ - τ) / dist x q - 1) • (q - x)) - x =
        ((‖x‖ - τ) / dist x q) • (q - x) := by module
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm q x,
      abs_of_pos (div_pos (by linarith) hd_pos), div_mul_cancel₀ _ hd_pos.ne']
  · rw [add_zero, dist_comm]
    exact le_of_not_gt fun h ↦ h2 ⟨h, hq⟩

private lemma le_dist_add_shiftPt_of_gt {d : ℕ} {x q : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hx : 1 / 2 < ‖x‖) (hq0 : q ≠ 0) (hq : ‖x‖ < dist x q) :
    ‖x‖ + τ ≤ dist (q + shiftPt x τ q) x := by
  dsimp [shiftPt]
  split_ifs with h0 h1 h2
  · exact absurd h0 hq0
  · have hd_pos : 0 < dist x q := (by linarith : 0 < ‖x‖).trans h1.1
    have heq : (q + ((‖x‖ + τ) / dist x q - 1) • (q - x)) - x =
        ((‖x‖ + τ) / dist x q) • (q - x) := by module
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm q x,
      abs_of_pos (div_pos (by linarith) hd_pos), div_mul_cancel₀ _ hd_pos.ne']
  · exact absurd h2.2 hq.not_gt
  · rw [add_zero, dist_comm]
    exact le_of_not_gt fun h ↦ h1 ⟨hq, h⟩

private noncomputable def separatedCenterCoord (Rnat : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => separatedCenterCoord Rnat k + Rnat k + Rnat (k + 1) + 1

private lemma two_le_separatedCenterCoord_sub (Rnat : ℕ → ℕ) :
    ∀ k : ℕ, 2 ≤ k → Rnat k + 2 ≤ separatedCenterCoord Rnat k := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp [separatedCenterCoord]
  | succ m ih =>
    have h1 := ih (by omega)
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, separatedCenterCoord]
    omega

private lemma separatedCenterCoord_gap (Rnat : ℕ → ℕ) :
    ∀ k j : ℕ, j < k →
      separatedCenterCoord Rnat j + Rnat j + Rnat k < separatedCenterCoord Rnat k
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
    · have ih := separatedCenterCoord_gap Rnat k j hj_lt
      rw [separatedCenterCoord]; omega
    · rw [separatedCenterCoord]; omega

private lemma isCompact_brillouinZone_translate {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ)
    {b₀ : Fin d → ℤ} (hb₀ : ψ b₀ = intVec b₀) :
    IsCompact (brillouinZone k (intVec b₀) (Set.range ψ)) := by
  let ψ' : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun a ↦ ψ (a + b₀) - intVec b₀
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', hb₀]
  have hψ'_inj : Function.Injective ψ' := fun a₁ a₂ heq ↦ by
    have h1 := sub_left_injective heq
    have h2 := hψ.1.1 h1
    exact add_right_cancel h2
  have hψ'_bdd : IsBoundedPerturbation ψ' := by
    refine ⟨⟨hψ'_inj, hψ'0⟩, ⟨perturbationMagnitude ψ, ?_⟩⟩
    rintro _ ⟨a, rfl⟩
    dsimp [ψ']
    rw [dist_eq_norm, show intVec a - (ψ (a + b₀) - intVec b₀) =
        intVec (a + b₀) - ψ (a + b₀) by simp only [intVec_add]; abel, ← dist_eq_norm]
    exact dist_intVec_le_perturbationMagnitude hψ (a + b₀)
  have hrange : intVec b₀ +ᵥ Set.range ψ' = Set.range ψ := by
    ext z; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_range, ψ']
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a + b₀, by abel⟩
    · rintro ⟨a, rfl⟩; exact ⟨ψ a - intVec b₀, ⟨a - b₀, by simp⟩, by abel⟩
  have hzone := brillouinZone_vadd k (intVec b₀) 0 (Set.range ψ')
  rw [vadd_eq_add, add_zero, hrange] at hzone
  rw [hzone]
  exact (hψ'_bdd.isCompact_brillouinZone hd hk).vadd (intVec b₀)

private lemma chamber_diam_and_volume_ge_of_closedBall_subset {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ)
    {b₀ : Fin d → ℤ} (hb₀ : ψ b₀ = intVec b₀) {c : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hτ0 : 0 ≤ τ) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : C ∈ brillouinChambers k (intVec b₀) (Set.range ψ))
    (hball : Metric.closedBall c (τ / 2) ⊆ C) :
    τ ≤ Metric.diam C ∧ ENNReal.ofReal (unitBallVolume d * (τ / 2) ^ d) ≤ volume C := by
  have hC_sub : C ⊆ brillouinZone k (intVec b₀) (Set.range ψ) :=
    IsBrillouinChamber.subset_brillouinZone hψ.isLocallyFinitePointSet hC
  have hC_bdd : Bornology.IsBounded C :=
    (isCompact_brillouinZone_translate hd hk hψ hb₀).isBounded.subset hC_sub
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let p₁ : EuclideanSpace ℝ (Fin d) := c + (τ / 2) • e₀
  let p₂ : EuclideanSpace ℝ (Fin d) := c - (τ / 2) • e₀
  have hp₁ : p₁ ∈ C := hball (Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      he₀, mul_one]))
  have hp₂ : p₂ ∈ C := hball (Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), he₀, mul_one]))
  have hdist : dist p₁ p₂ = τ := by
    rw [dist_eq_norm, show p₁ - p₂ = τ • e₀ by dsimp [p₁, p₂]; module, norm_smul,
      Real.norm_of_nonneg hτ0, he₀, mul_one]
  refine ⟨hdist ▸ Metric.dist_le_diam_of_mem hC_bdd hp₁ hp₂, ?_⟩
  rw [← volume_closedBall_eq_unitBallVolume hd c (by positivity)]
  exact measure_mono hball

/-- **Theorem (Size for Perturbed Integer Lattices)**: for every dimension `d ≥ 1` and every
`0 ≤ τ < 1 / 2`, there exists a bounded perturbation `ψ : (Fin d → ℤ) → ℝᵈ` of magnitude at most
`τ` such that for every `k ≥ 1`, some point `b ∈ Set.range ψ` has a chamber in its `k`-th
Brillouin zone with diameter at least `τ` and volume at least `ν_d (τ / 2)^d`. -/
theorem size_for_perturbed_integer_lattices {d : ℕ} (hd : 1 ≤ d) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ < 1 / 2) :
    ∃ ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d),
      IsBoundedPerturbation ψ ∧ perturbationMagnitude ψ ≤ τ ∧
      ∀ k : ℕ, 1 ≤ k → ∃ b ∈ Set.range ψ, ∃ C ∈ brillouinChambers k b (Set.range ψ),
        τ ≤ Metric.diam C ∧ ENNReal.ofReal (unitBallVolume d * (τ / 2) ^ d) ≤ volume C := by
  classical
  rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
  · refine ⟨intVec, isBoundedPerturbation_intVec d, (perturbationMagnitude_intVec d).le, ?_⟩
    intro k hk
    obtain ⟨z, hz⟩ := (isBoundedPerturbation_intVec d).nonempty_brillouinZone hd hk
    rw [range_intVec, brillouinZone_eq_sUnion_brillouinChambers hk
      isLocallyFinitePointSet_intLattice] at hz
    obtain ⟨C, hC, _⟩ := Set.mem_sUnion.mp hz
    refine ⟨0, ⟨0, intVec_zero⟩, C, ?_, Metric.diam_nonneg, ?_⟩
    · simpa [range_intVec] using hC
    · rw [zero_div, zero_pow (Nat.ne_of_gt hd), mul_zero, ENNReal.ofReal_zero]; positivity
  · have hch : ∀ k : ℕ, ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
        2 ≤ k → (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ intLattice d \ {0} ∧ S.card = k - 1 ∧
          x ∈ openChamberOfCloserSet 0 (intLattice d) (S : Set _) ∧ 1 / 2 < ‖x‖ := fun k ↦ by
      by_cases hk : 2 ≤ k
      · obtain ⟨S, x, hSA, hSc, hx, hxn⟩ := exists_openChamber_witness_intLattice hd hk
        exact ⟨S, x, fun _ ↦ ⟨hSA, hSc, hx, hxn⟩⟩
      · exact ⟨∅, 0, fun hk' ↦ absurd hk' hk⟩
    choose Sk xk hkx using hch
    let Rnat : ℕ → ℕ := fun k ↦ if 2 ≤ k then Nat.ceil (2 * ‖xk k‖ + 2) else 0
    let cCoord : ℕ → ℕ := separatedCenterCoord Rnat
    let bVec : ℕ → (Fin d → ℤ) := fun k i ↦ if i = ⟨0, hd⟩ then (cCoord k : ℤ) else 0
    have hdisj : ∀ {j k : ℕ}, 2 ≤ j → 2 ≤ k → j ≠ k →
        Disjoint (Metric.closedBall (intVec (bVec j)) (Rnat j : ℝ))
          (Metric.closedBall (intVec (bVec k)) (Rnat k : ℝ)) := by
      intro j k hj hk hne
      rw [Set.disjoint_left]
      intro z hzj hzk
      have hdist_b : (Rnat j : ℝ) + (Rnat k : ℝ) < dist (intVec (bVec j)) (intVec (bVec k)) := by
        have hgap : (Rnat j : ℝ) + (Rnat k : ℝ) <
            |(cCoord j : ℝ) - (cCoord k : ℝ)| := by
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hg := separatedCenterCoord_gap Rnat k j hlt
            have hgR : (cCoord j : ℝ) + (Rnat j : ℝ) + (Rnat k : ℝ) < (cCoord k : ℝ) := by
              exact_mod_cast hg
            rw [abs_of_neg (by linarith)]; linarith
          · have hg := separatedCenterCoord_gap Rnat j k hlt
            have hgR : (cCoord k : ℝ) + (Rnat k : ℝ) + (Rnat j : ℝ) < (cCoord j : ℝ) := by
              exact_mod_cast hg
            rw [abs_of_pos (by linarith)]; linarith
        have hcoord0 : |(cCoord j : ℝ) - (cCoord k : ℝ)| ≤
            dist (intVec (bVec j)) (intVec (bVec k)) := by
          rw [dist_eq_norm]
          simpa [bVec, intVec_apply, PiLp.sub_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (intVec (bVec j) - intVec (bVec k)) ⟨0, hd⟩
        exact hgap.trans_le hcoord0
      have htri := dist_triangle (intVec (bVec j)) z (intVec (bVec k))
      rw [dist_comm (intVec (bVec j)) z] at htri
      linarith [Metric.mem_closedBall.mp hzj, Metric.mem_closedBall.mp hzk]
    have hzero_not : ∀ {k : ℕ}, 2 ≤ k →
        (0 : EuclideanSpace ℝ (Fin d)) ∉ Metric.closedBall (intVec (bVec k)) (Rnat k : ℝ) := by
      intro k hk hmem
      have h2 := two_le_separatedCenterCoord_sub Rnat k hk
      have hcoord0 : (cCoord k : ℝ) ≤ dist 0 (intVec (bVec k)) := by
        rw [dist_zero_left]
        simpa [bVec, intVec_apply, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _)] using
          PiLp.norm_apply_le (intVec (bVec k)) ⟨0, hd⟩
      have hle : (Rnat k : ℝ) + 2 ≤ (cCoord k : ℝ) := by exact_mod_cast h2
      linarith [Metric.mem_closedBall.mp hmem]
    let ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun a ↦
      if h : ∃ k : ℕ, 2 ≤ k ∧ intVec a ∈ Metric.closedBall (intVec (bVec k)) (Rnat k : ℝ) then
        let k := Nat.find h
        intVec a + shiftPt (xk k) τ (intVec (a - bVec k))
      else intVec a
    have hψ0 : ψ 0 = 0 := by
      have hnot : ¬ ∃ k : ℕ, 2 ≤ k ∧
          intVec (0 : Fin d → ℤ) ∈ Metric.closedBall (intVec (bVec k)) (Rnat k : ℝ) := by
        rintro ⟨k, hk, hmem⟩
        rw [intVec_zero] at hmem
        exact hzero_not hk hmem
      dsimp [ψ]
      rw [dite_eq_right hnot, intVec_zero]
    have hψ_dist : ∀ a : Fin d → ℤ, dist (intVec a) (ψ a) < τ := fun a ↦ by
      dsimp [ψ]
      split_ifs with h
      · set k := Nat.find h
        have hspec := Nat.find_spec h
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
        exact norm_shiftPt_lt hτ_pos hτ (hkx k hspec.1).2.2.2
      · rw [dist_self]; exact hτ_pos
    have hψ_inj : Function.Injective ψ := fun a₁ a₂ heq ↦ by
      by_contra hne
      have h1 : 1 ≤ dist (intVec a₁) (intVec a₂) :=
        one_le_dist_of_mem_intLattice_ne (intVec_mem_intLattice a₁) (intVec_mem_intLattice a₂)
          (fun h ↦ hne (intVec_injective h))
      have h2 := dist_triangle (intVec a₁) (ψ a₁) (intVec a₂)
      rw [show dist (ψ a₁) (intVec a₂) = dist (intVec a₂) (ψ a₂) by rw [heq, dist_comm]] at h2
      linarith [hψ_dist a₁, hψ_dist a₂]
    have hψ_bdd : IsBoundedPerturbation ψ := by
      refine ⟨⟨hψ_inj, hψ0⟩, ⟨τ, ?_⟩⟩
      rintro _ ⟨a, rfl⟩; exact (hψ_dist a).le
    have hψ_mag : perturbationMagnitude ψ ≤ τ := by
      rw [perturbationMagnitude_def]
      refine csSup_le ⟨0, 0, by simp [hψ0]⟩ ?_
      rintro _ ⟨a, rfl⟩; exact (hψ_dist a).le
    have hψ_eq_of_mem : ∀ {k : ℕ}, 2 ≤ k → ∀ {a : Fin d → ℤ},
        intVec a ∈ Metric.closedBall (intVec (bVec k)) (Rnat k : ℝ) →
        ψ a = intVec (bVec k) +
          (intVec (a - bVec k) + shiftPt (xk k) τ (intVec (a - bVec k))) := by
      intro k hk a ha
      have hex :
          ∃ m : ℕ, 2 ≤ m ∧ intVec a ∈ Metric.closedBall (intVec (bVec m)) (Rnat m : ℝ) :=
        ⟨k, hk, ha⟩
      have hfind : Nat.find hex = k := by
        have hspec := Nat.find_spec hex
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hspec.1 hk hne) hspec.2 ha
      dsimp [ψ]
      rw [dite_eq_left hex, hfind, intVec_sub]
      abel
    have hψ_bVec : ∀ {k : ℕ}, 2 ≤ k → ψ (bVec k) = intVec (bVec k) := fun {k} hk ↦ by
      have hmem : intVec (bVec k) ∈ Metric.closedBall (intVec (bVec k)) (Rnat k : ℝ) :=
        Metric.mem_closedBall_self (Nat.cast_nonneg _)
      rw [hψ_eq_of_mem hk hmem, sub_self, intVec_zero, shiftPt_zero, add_zero, add_zero]
    refine ⟨ψ, hψ_bdd, hψ_mag, fun k hk ↦ ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have h0_ch : (0 : EuclideanSpace ℝ (Fin d)) ∈
          openChamberOfCloserSet 0 (Set.range ψ) (∅ : Finset (EuclideanSpace ℝ (Fin d))) := by
        refine ⟨fun _ h ↦ by simp at h, fun q ⟨⟨⟨a, ha⟩, hq0⟩, _⟩ ↦ ?_⟩
        subst ha
        have ha0 : a ≠ 0 := fun h ↦ hq0 (by simp [h, hψ0])
        have ha1 : 1 ≤ dist (intVec a) 0 :=
          one_le_dist_of_mem_intLattice_ne (intVec_mem_intLattice a) zero_mem_intLattice
            (fun h ↦ ha0 (intVec_injective (by simpa using h)))
        have htri1 : dist (intVec a) 0 ≤ dist (intVec a) (ψ a) + dist (ψ a) 0 :=
          dist_triangle _ _ _
        rw [dist_self, dist_comm 0 (ψ a)]
        linarith [hψ_dist a]
      have hC_mem : closure (openChamberOfCloserSet 0 (Set.range ψ)
            (∅ : Finset (EuclideanSpace ℝ (Fin d)))) ∈
          brillouinChambers 1 0 (Set.range ψ) :=
        ⟨∅, by simp, rfl, ⟨0, h0_ch⟩, rfl⟩
      have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (τ / 2) ⊆
          closure (openChamberOfCloserSet 0 (Set.range ψ)
            (∅ : Finset (EuclideanSpace ℝ (Fin d)))) := by
        rw [← closure_ball (0 : EuclideanSpace ℝ (Fin d)) (half_pos hτ_pos).ne']
        refine closure_mono fun y hy ↦
          ⟨fun _ h ↦ by simp at h, fun q ⟨⟨⟨a, ha⟩, hq0⟩, _⟩ ↦ ?_⟩
        subst ha
        have ha0 : a ≠ 0 := fun h ↦ hq0 (by simp [h, hψ0])
        have ha1 : 1 ≤ dist (intVec a) 0 :=
          one_le_dist_of_mem_intLattice_ne (intVec_mem_intLattice a) zero_mem_intLattice
            (fun h ↦ ha0 (intVec_injective (by simpa using h)))
        have htri1 : dist (intVec a) 0 ≤ dist (intVec a) (ψ a) + dist (ψ a) 0 :=
          dist_triangle _ _ _
        have htri2 : dist (ψ a) 0 ≤ dist (ψ a) y + dist y 0 := dist_triangle _ _ _
        rw [dist_comm (ψ a) y] at htri2
        rw [Metric.mem_ball] at hy
        linarith [hψ_dist a]
      refine ⟨0, ⟨0, hψ0⟩, closure (openChamberOfCloserSet 0 (Set.range ψ)
        (∅ : Finset (EuclideanSpace ℝ (Fin d)))), hC_mem, ?_⟩
      exact chamber_diam_and_volume_ge_of_closedBall_subset hd hk hψ_bdd (b₀ := 0)
        (by simp [hψ0]) hτ0 (by rw [intVec_zero]; exact hC_mem) hball
    · obtain ⟨hSA, hSc, hx_ch, hx_norm⟩ := hkx k hk2
      let b : EuclideanSpace ℝ (Fin d) := intVec (bVec k)
      let x : EuclideanSpace ℝ (Fin d) := xk k
      let S : Finset (EuclideanSpace ℝ (Fin d)) := Sk k
      let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun p ↦ b + (p + shiftPt x τ p)
      have hf_inj : Set.InjOn f (S : Set (EuclideanSpace ℝ (Fin d))) := by
        intro p₁ hp₁ p₂ hp₂ heq
        by_contra hne
        have hp1_lat := (hSA hp₁).1
        have hp2_lat := (hSA hp₂).1
        have h1 : 1 ≤ dist p₁ p₂ := one_le_dist_of_mem_intLattice_ne hp1_lat hp2_lat hne
        have hfp : p₁ + shiftPt x τ p₁ = p₂ + shiftPt x τ p₂ := add_left_cancel heq
        have htri : dist p₁ p₂ ≤ dist p₁ (p₁ + shiftPt x τ p₁) +
            dist (p₂ + shiftPt x τ p₂) p₂ := by
          rw [← hfp]; exact dist_triangle _ _ _
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
        simp only [sub_add_cancel_left, add_sub_cancel_left, norm_neg] at htri
        rw [← dist_eq_norm] at htri
        linarith [norm_shiftPt_lt hτ_pos hτ hx_norm (q := p₁),
          norm_shiftPt_lt hτ_pos hτ hx_norm (q := p₂)]
      let S' : Finset (EuclideanSpace ℝ (Fin d)) := S.image f
      have hS'_sub : (S' : Set (EuclideanSpace ℝ (Fin d))) ⊆ Set.range ψ \ {b} := by
        intro q hq
        rw [Finset.coe_image] at hq
        obtain ⟨p, hpS, rfl⟩ := hq
        have hp_lat := hSA hpS
        rw [← range_intVec] at hp_lat
        obtain ⟨c, rfl⟩ := hp_lat.1
        have hc0 : c ≠ 0 := fun h ↦ hp_lat.2 (by simp [h])
        have hpc : dist x (intVec c) < ‖x‖ := by
          simpa [x, dist_zero_right] using hx_ch.1 (intVec c) hpS
        have hmem_ball : intVec (bVec k + c) ∈ Metric.closedBall b (Rnat k : ℝ) := by
          have hdist : dist (intVec (bVec k + c)) b = ‖intVec c‖ := by
            rw [dist_eq_norm, intVec_add, add_sub_cancel_left]
          have htri : ‖intVec c‖ ≤ dist (intVec c) x + ‖x‖ := by
            simpa [dist_zero_right] using dist_triangle (intVec c) x 0
          rw [dist_comm (intVec c) x] at htri
          have hR_ge : 2 * ‖x‖ + 2 ≤ (Rnat k : ℝ) := by
            have hle := Nat.le_ceil (2 * ‖x‖ + 2)
            simpa [Rnat, show 2 ≤ k from hk2] using hle
          rw [Metric.mem_closedBall, hdist]
          linarith
        have hψ_bc : ψ (bVec k + c) = f (intVec c) := by
          rw [hψ_eq_of_mem hk2 hmem_ball, add_sub_cancel_left]
        refine ⟨⟨bVec k + c, hψ_bc⟩, fun h ↦ ?_⟩
        rw [Set.mem_singleton_iff] at h
        dsimp only [b] at h
        rw [← hψ_bc, ← hψ_bVec hk2] at h
        have hc_eq := hψ_inj h
        exact hc0 (add_eq_left.mp hc_eq)
      have hS'_card : S'.card = k - 1 := by
        rw [Finset.card_image_of_injOn hf_inj, hSc]
      have hball_open :
          Metric.ball (b + x) (τ / 2) ⊆ openChamberOfCloserSet b (Set.range ψ) S' := by
        intro y hy
        rw [Metric.mem_ball] at hy
        let y' : EuclideanSpace ℝ (Fin d) := y - b
        have hy' : dist y' x < τ / 2 := by
          simpa [y', dist_eq_norm, show y - b - x = y - (b + x) by abel] using hy
        have hy0_lt : dist y' 0 < ‖x‖ + τ / 2 := by
          have htri := dist_triangle y' x 0
          simp only [dist_zero_right] at htri ⊢; linarith
        have hy0_gt : ‖x‖ - τ / 2 < dist y' 0 := by
          have htri := dist_triangle x y' 0
          simp only [dist_zero_right] at htri ⊢
          rw [dist_comm x y'] at htri; linarith
        refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
        · rw [Finset.mem_coe, Finset.mem_image] at hq
          obtain ⟨p, hpS, rfl⟩ := hq
          have hp0 : p ≠ 0 := (hSA hpS).2
          have hpx : dist x p < ‖x‖ := by
            simpa [x, dist_zero_right] using hx_ch.1 p hpS
          have hshift := dist_add_shiftPt_le_of_lt hτ hx_norm hp0 hpx
          have htri : dist y' (p + shiftPt x τ p) ≤ dist y' x + dist x (p + shiftPt x τ p) :=
            dist_triangle _ _ _
          rw [dist_comm x (p + shiftPt x τ p)] at htri
          have hd_eq1 : dist y (f p) = dist y' (p + shiftPt x τ p) := by
            dsimp [y', f]
            rw [dist_eq_norm, dist_eq_norm, show y - (b + (p + shiftPt x τ p)) =
              y - b - (p + shiftPt x τ p) by abel]
          have hd_eq2 : dist y b = dist y' 0 := by simp [y', dist_eq_norm]
          rw [hd_eq1, hd_eq2]; linarith
        · rcases hq with ⟨⟨⟨a, ha⟩, hqb⟩, hqS'⟩
          subst ha
          have hab : a ≠ bVec k := fun h ↦ hqb (by simp [h, hψ_bVec hk2, b])
          by_cases ha_in : intVec a ∈ Metric.closedBall b (Rnat k : ℝ)
          · have hψa : ψ a = f (intVec (a - bVec k)) := by
              rw [hψ_eq_of_mem hk2 ha_in]
            have hnotS : intVec (a - bVec k) ∉ (S : Set (EuclideanSpace ℝ (Fin d))) := by
              intro hmem
              exact hqS' (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hmem, hψa.symm⟩))
            have hc0 : intVec (a - bVec k) ≠ 0 := fun h ↦
              hab (sub_eq_zero.mp (intVec_injective (by simpa using h)))
            have hpx : ‖x‖ < dist x (intVec (a - bVec k)) := by
              simpa [x, dist_zero_right] using
                hx_ch.2 (intVec (a - bVec k)) ⟨⟨intVec_mem_intLattice _, hc0⟩, hnotS⟩
            have hshift := le_dist_add_shiftPt_of_gt (τ := τ) hx_norm hc0 hpx
            have htri : dist x (intVec (a - bVec k) + shiftPt x τ (intVec (a - bVec k))) ≤
                dist x y' + dist y' (intVec (a - bVec k) + shiftPt x τ (intVec (a - bVec k))) :=
              dist_triangle _ _ _
            rw [dist_comm x y', dist_comm x (intVec (a - bVec k) + _)] at htri
            have hd_eq1 : dist y (ψ a) =
                dist y' (intVec (a - bVec k) + shiftPt x τ (intVec (a - bVec k))) := by
              rw [hψa]; dsimp [y', f]
              rw [dist_eq_norm, dist_eq_norm, show y - (b + (intVec (a - bVec k) +
                shiftPt x τ (intVec (a - bVec k)))) = y - b - (intVec (a - bVec k) +
                shiftPt x τ (intVec (a - bVec k))) by abel]
            have hd_eq2 : dist y b = dist y' 0 := by simp [y', dist_eq_norm]
            rw [hd_eq1, hd_eq2]; linarith
          · rw [Metric.mem_closedBall, not_le] at ha_in
            have hR_ge : 2 * ‖x‖ + 2 ≤ (Rnat k : ℝ) := by
              have hle := Nat.le_ceil (2 * ‖x‖ + 2)
              simpa [Rnat, show 2 ≤ k from hk2] using hle
            have htri1 : dist (intVec a) b ≤ dist (intVec a) (ψ a) + dist (ψ a) b :=
              dist_triangle _ _ _
            have htri2 : dist (ψ a) b ≤ dist (ψ a) y + dist y b := dist_triangle _ _ _
            have hyb : dist y b = dist y' 0 := by simp [y', dist_eq_norm]
            rw [dist_comm (ψ a) y] at htri2
            linarith [hψ_dist a]
      have hC_mem : closure (openChamberOfCloserSet b (Set.range ψ) S') ∈
          brillouinChambers k b (Set.range ψ) :=
        ⟨S', hS'_sub, hS'_card, ⟨b + x, hball_open (Metric.mem_ball_self (half_pos hτ_pos))⟩, rfl⟩
      have hball_sub : Metric.closedBall (b + x) (τ / 2) ⊆
          closure (openChamberOfCloserSet b (Set.range ψ) S') := by
        rw [← closure_ball (b + x) (half_pos hτ_pos).ne']
        exact closure_mono hball_open
      refine ⟨b, ⟨bVec k, hψ_bVec hk2⟩, closure (openChamberOfCloserSet b (Set.range ψ) S'),
        hC_mem, chamber_diam_and_volume_ge_of_closedBall_subset hd hk hψ_bdd (hψ_bVec hk2)
          hτ0 hC_mem hball_sub⟩

/-- Source erratum witness ( at `d = 0`):
in dimension `0`, the `2`-nd Brillouin zone and its chamber set are empty for every
perturbation. -/
theorem brillouinZone_two_empty_finZero (ψ : (Fin 0 → ℤ) → EuclideanSpace ℝ (Fin 0))
    (b : EuclideanSpace ℝ (Fin 0)) :
    brillouinZone 2 b (Set.range ψ) = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨S, hS, hcard⟩ := hx.2
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact (hS ha).1.2 (Subsingleton.elim a b)

/-- Source erratum witness ( at `d = 0`):
no chamber exists in the `2`-nd Brillouin zone in dimension `0`. -/
theorem not_exists_chamber_finZero (ψ : (Fin 0 → ℤ) → EuclideanSpace ℝ (Fin 0))
    (b : EuclideanSpace ℝ (Fin 0)) :
    ¬ ∃ C ∈ brillouinChambers 2 b (Set.range ψ), True := by
  rintro ⟨C, hC, _⟩
  rw [mem_brillouinChambers_iff, isBrillouinChamber_iff] at hC
  obtain ⟨S, hS, hSc, -, -⟩ := hC
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact (hS ha).2 (Subsingleton.elim a b)

/-- Source erratum witness ( for `τ < 0`):
since perturbation magnitude is nonnegative, no bounded perturbation can have magnitude `≤ τ`
when `τ < 0`. -/
theorem not_perturbationMagnitude_le_of_neg {d : ℕ}
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ)
    {τ : ℝ} (hτ : τ < 0) : ¬ perturbationMagnitude ψ ≤ τ :=
  not_le.mpr (hτ.trans_le (perturbationMagnitude_nonneg hψ))

end PerturbedLatticeSize

end Papers.arxiv_2204_01077

end
