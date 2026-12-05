module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Cristian Cobeli,
   Alexandru Zaharescu, "Visibility phenomena in hypercubes", arXiv:2204.03147v1,
   https://arxiv.org/abs/2204.03147v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03147.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.IdentDistrib

import Papers.arxiv_2204_03147.DistanceConcentration
import Papers.arxiv_2204_03147.OmegaCount
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw

/-!
# Concentration of Ray Angles (`Theorem2`) and Probabilistic Intuition (Section 8)

This module formalizes the ray-angle concentration theorem `Theorem2` from Sections 1 and 6
(`main.tex` lines 492–503, 1796–1806) and the probabilistic strong-law intuition from Section 8
(`main.tex` lines 2103–2166) of *Visibility phenomena in hypercubes* (`arXiv:2204.03147`).

## Main declarations

- `theorem2`: concentration of ray-angle sines on $\Psi$ around $\sqrt{7} / 4$ (`Theorem2`,
  `eqTh1Corollary2`).
- `integral_sq_sub_unit_square`: exact unit-square integral
  $\int_0^1 \int_0^1 (u - v)^2 \, dv \, du = 1 / 6$.
- `integrable_sq_sub_of_uniform_law`, `integral_sq_sub_of_uniform_law`: integrability and
  expectation $1 / 6$ for independent uniform $[0, 1]$ pairs.
- `slln_sqDist_uniform`, `slln_normDist_uniform`, `slln_normDist_of_uniform_law`: almost-sure
  convergence to $1 / 6$ and $1 / \sqrt{6}$ via `ProbabilityTheory.strong_law_ae_real`.

## Source correspondence

- `main.tex` (`arXiv:2204.03147`):
  - Section 1 (`Theorem2`, `eqTh1Corollary2`, lines 485–505).
  - Section 6 (`SectionProofT1T2C1`, lines 1796–1806).
  - Section 8 (`SectionIntuition`, lines 2103–2166).
-/

public section

namespace Papers.arxiv_2204_03147

open scoped RealInnerProductSpace

/-! ### Part 3: Origin-distance concentration, primitive rays, and `Theorem2` -/

private theorem sum_Icc_sq_cast (N : ℕ) :
    ∑ x ∈ Finset.Icc (0 : ℤ) N, (x : ℝ) ^ 2 =
      ((N : ℝ) + 1) * (N : ℝ) * (2 * (N : ℝ) + 1) / 6 := by
  have hbij :
      ∑ x ∈ Finset.Icc (0 : ℤ) N, (x : ℝ) ^ 2 = ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun x _ ↦ x.toNat) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_Icc] at hx₁ hx₂
      have h1 := Int.toNat_of_nonneg hx₁.1; have h2 := Int.toNat_of_nonneg hx₂.1; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro x hx; rw [Finset.mem_Icc] at hx
      rw [show ((x.toNat : ℕ) : ℝ) = (x : ℝ) by exact_mod_cast Int.toNat_of_nonneg hx.1]
  rw [hbij]; clear hbij
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Finite variance bound for the squared normalized distance from the origin on $\mathcal{W}$. -/
private theorem origin_sq_variance_bound {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ((hypercubeLattice d N).card : ℝ)⁻¹ *
        ∑ v ∈ hypercubeLattice d N, (normDist d N 0 v ^ 2 - 1 / 3) ^ 2 ≤
      2 * (1 / (d : ℝ) + 1 / (N : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let S₁ : Finset ℤ := Finset.Icc (0 : ℤ) N
  have hS₁_card : (S₁.card : ℝ) = (N : ℝ) + 1 := by
    simp only [S₁, Int.card_Icc, sub_zero]
    exact_mod_cast (by omega : ((N : ℤ) + 1).toNat = N + 1)
  let g : ℤ → ℝ := fun x ↦ ((x : ℝ) / (N : ℝ)) ^ 2
  let μ : ℝ := 1 / 3 + 1 / (6 * (N : ℝ))
  have hmean : ∑ x ∈ S₁, (g x - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS₁_card]
    have hsum_g : ∑ x ∈ S₁, g x = (∑ x ∈ S₁, (x : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by dsimp only [g]; rw [div_pow]
    rw [hsum_g, sum_Icc_sq_cast]; dsimp only [μ]; field_simp [hN_pos.ne']; ring
  have hnorm0 (v : Fin d → ℤ) :
      normDist d N 0 v ^ 2 = (1 / (d : ℝ)) * ∑ i : Fin d, g (v i) := by
    rw [normDist_sq]; simp only [Pi.zero_apply, Int.cast_zero, sub_zero, g]
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [div_pow]; ring
  have hterm_le (v : Fin d → ℤ) :
      (normDist d N 0 v ^ 2 - 1 / 3) ^ 2 ≤
        2 * ((1 / (d : ℝ)) * ∑ i : Fin d, (g (v i) - μ)) ^ 2 + 1 / (N : ℝ) := by
    have hsplit : normDist d N 0 v ^ 2 - 1 / 3 =
        ((1 / (d : ℝ)) * ∑ i : Fin d, (g (v i) - μ)) + 1 / (6 * (N : ℝ)) := by
      rw [hnorm0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; dsimp only [μ]; field_simp [hd_pos.ne', hN_pos.ne']; ring
    have hbias : 2 * (1 / (6 * (N : ℝ))) ^ 2 ≤ 1 / (N : ℝ) := by
      rw [div_pow, one_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
    rw [hsplit]
    nlinarith [sq_nonneg ((1 / (d : ℝ)) * ∑ i : Fin d, (g (v i) - μ) - 1 / (6 * (N : ℝ)))]
  have hcross {i j : Fin d} (hij : i ≠ j) :
      ∑ v ∈ hypercubeLattice d N, (g (v i) - μ) * (g (v j) - μ) = 0 := by
    let f : Fin d → ℤ → ℝ := fun k x ↦ if k = i then g x - μ else if k = j then g x - μ else 1
    have hprod_eq :
        ∑ v ∈ hypercubeLattice d N, (g (v i) - μ) * (g (v j) - μ) =
          ∑ v ∈ Fintype.piFinset (fun _ : Fin d ↦ S₁), ∏ k : Fin d, f k (v k) := by
      rw [hypercubeLattice_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have h3 : ∏ k ∈ (Finset.univ.erase i).erase j, f k (v k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [f, hki, hkj]
      simp [f, hij.symm, h3]
    rw [hprod_eq, ← Finset.prod_univ_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      show ∑ x ∈ S₁, f i x = 0 by simpa [f] using hmean, zero_mul]
  have hdiag (i : Fin d) :
      ∑ v ∈ hypercubeLattice d N, (g (v i) - μ) ^ 2 ≤ ((hypercubeLattice d N).card : ℝ) := by
    calc
      ∑ v ∈ hypercubeLattice d N, (g (v i) - μ) ^ 2
        ≤ ∑ _v ∈ hypercubeLattice d N, (1 : ℝ) := Finset.sum_le_sum fun v hv ↦ by
            have hvi := (mem_hypercubeLattice.mp hv) i
            have hv0 : (0 : ℝ) ≤ v i := by exact_mod_cast hvi.1
            have hvN : (v i : ℝ) ≤ N := by exact_mod_cast hvi.2
            have hg0 : 0 ≤ g (v i) := sq_nonneg _
            have hg1 : g (v i) ≤ 1 := by
              dsimp only [g]; rw [div_pow, div_le_one (by positivity)]; nlinarith
            have hμ0 : 0 ≤ μ := by dsimp only [μ]; positivity
            have hμ1 : μ ≤ 1 := by
              dsimp only [μ]
              have : 1 / (6 * (N : ℝ)) ≤ 1 / 6 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
              linarith
            nlinarith
      _ = ((hypercubeLattice d N).card : ℝ) := by simp
  have hvar :
      ∑ v ∈ hypercubeLattice d N, ((1 / (d : ℝ)) * ∑ i : Fin d, (g (v i) - μ)) ^ 2 ≤
        ((hypercubeLattice d N).card : ℝ) / (d : ℝ) := by
    have hexp :
        ∑ v ∈ hypercubeLattice d N, ((1 / (d : ℝ)) * ∑ i : Fin d, (g (v i) - μ)) ^ 2 =
          (1 / (d : ℝ) ^ 2) * ∑ i : Fin d, ∑ j : Fin d,
            ∑ v ∈ hypercubeLattice d N, (g (v i) - μ) * (g (v j) - μ) := by
      have h1 :
          ∑ v ∈ hypercubeLattice d N, ((1 / (d : ℝ)) * ∑ i : Fin d, (g (v i) - μ)) ^ 2 =
            (1 / (d : ℝ) ^ 2) * ∑ v ∈ hypercubeLattice d N,
              ∑ i : Fin d, ∑ j : Fin d, (g (v i) - μ) * (g (v j) - μ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [mul_pow, one_div_pow, sq (∑ i : Fin d, (g (v i) - μ)), Finset.sum_mul_sum]
      rw [h1, Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have hinner (i : Fin d) :
        ∑ j : Fin d, ∑ v ∈ hypercubeLattice d N, (g (v i) - μ) * (g (v j) - μ) =
          ∑ v ∈ hypercubeLattice d N, (g (v i) - μ) ^ 2 := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ hcross hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      exact Finset.sum_congr rfl fun v _ ↦ (sq _).symm
    rw [hexp, Finset.sum_congr rfl fun i _ ↦ hinner i]
    calc
      (1 / (d : ℝ) ^ 2) * ∑ i : Fin d, ∑ v ∈ hypercubeLattice d N, (g (v i) - μ) ^ 2
        ≤ (1 / (d : ℝ) ^ 2) * ∑ _i : Fin d, ((hypercubeLattice d N).card : ℝ) := by
            gcongr with i _; exact hdiag i
      _ = ((hypercubeLattice d N).card : ℝ) / (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hd_pos.ne']
  have hW_pos : (0 : ℝ) < (hypercubeLattice d N).card := by rw [card_hypercubeLattice]; positivity
  calc
    ((hypercubeLattice d N).card : ℝ)⁻¹ *
        ∑ v ∈ hypercubeLattice d N, (normDist d N 0 v ^ 2 - 1 / 3) ^ 2
      ≤ ((hypercubeLattice d N).card : ℝ)⁻¹ *
          ∑ v ∈ hypercubeLattice d N,
            (2 * ((1 / (d : ℝ)) * ∑ i : Fin d, (g (v i) - μ)) ^ 2 + 1 / (N : ℝ)) := by
          gcongr with v _; exact hterm_le v
    _ = 2 * (((hypercubeLattice d N).card : ℝ)⁻¹ *
            ∑ v ∈ hypercubeLattice d N, ((1 / (d : ℝ)) * ∑ i : Fin d, (g (v i) - μ)) ^ 2) +
          1 / (N : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_add]
          field_simp [hW_pos.ne']
    _ ≤ 2 * (((hypercubeLattice d N).card : ℝ)⁻¹ *
            (((hypercubeLattice d N).card : ℝ) / (d : ℝ))) + 1 / (N : ℝ) := by gcongr
    _ = 2 * (1 / (d : ℝ)) + 1 / (N : ℝ) := by field_simp [hW_pos.ne']
    _ ≤ 2 * (1 / (d : ℝ) + 1 / (N : ℝ)) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

/-- Chebyshev tail bound for squared normalized distance from the origin on $\mathcal{W}$. -/
private theorem chebyshev_origin_normDist_sq {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {δ : ℝ} (hδ : 0 < δ) :
    (((hypercubeLattice d N).filter fun v ↦
        δ ≤ |normDist d N 0 v ^ 2 - 1 / 3|).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ≤
      (2 / δ ^ 2) * (1 / (d : ℝ) + 1 / (N : ℝ)) := by
  have hW_pos : (0 : ℝ) < (hypercubeLattice d N).card := by
    rw [card_hypercubeLattice]; positivity
  have hsub :
      (hypercubeLattice d N).filter (fun v ↦ δ ≤ |normDist d N 0 v ^ 2 - 1 / 3|) ⊆
        (hypercubeLattice d N).filter (fun v ↦ δ ^ 2 ≤ (normDist d N 0 v ^ 2 - 1 / 3) ^ 2) := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨hv.1, ?_⟩
    rw [← sq_abs (normDist d N 0 v ^ 2 - 1 / 3)]
    exact pow_le_pow_left₀ hδ.le hv.2 2
  have hmark := card_filter_le_inv_mul_sum (hypercubeLattice d N)
    (fun v ↦ (normDist d N 0 v ^ 2 - 1 / 3) ^ 2) (by positivity : 0 < δ ^ 2)
    fun _ _ ↦ sq_nonneg _
  calc
    (((hypercubeLattice d N).filter fun v ↦
          δ ≤ |normDist d N 0 v ^ 2 - 1 / 3|).card : ℝ) / ((hypercubeLattice d N).card : ℝ)
      ≤ ((δ ^ 2)⁻¹ * ∑ v ∈ hypercubeLattice d N, (normDist d N 0 v ^ 2 - 1 / 3) ^ 2) /
          ((hypercubeLattice d N).card : ℝ) :=
          div_le_div_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hmark)
            hW_pos.le
    _ = (δ ^ 2)⁻¹ * (((hypercubeLattice d N).card : ℝ)⁻¹ *
          ∑ v ∈ hypercubeLattice d N, (normDist d N 0 v ^ 2 - 1 / 3) ^ 2) := by
          rw [div_eq_mul_inv]; ring
    _ ≤ (δ ^ 2)⁻¹ * (2 * (1 / (d : ℝ) + 1 / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (origin_sq_variance_bound hd hN) (by positivity)
    _ = (2 / δ ^ 2) * (1 / (d : ℝ) + 1 / (N : ℝ)) := by ring

/-- Every nonzero point in $\mathcal{W}$ has a primitive representative in $\mathcal{W}$ with the
same unit direction. -/
private theorem exists_prim_unitDirection {d N : ℕ} {v : Fin d → ℤ}
    (hv : v ∈ hypercubeLattice d N) (hv0 : v ≠ 0) :
    ∃ v₀ ∈ hypercubeLattice d N, v₀ ≠ 0 ∧ IsVisible 0 v₀ ∧ unitDirection v₀ = unitDirection v := by
  let g : ℕ := (Finset.univ : Finset (Fin d)).gcd fun i ↦ Int.natAbs (v i)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, v i₀ ≠ 0 := by
    by_contra! hall; exact hv0 (funext hall)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    have hdvd : g ∣ Int.natAbs (v i₀) := Finset.gcd_dvd (Finset.mem_univ i₀)
    rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact hi₀ hdvd
  let v₀ : Fin d → ℤ := fun i ↦ v i / (g : ℤ)
  have hmul : ∀ i : Fin d, (g : ℤ) * v₀ i = v i := fun i ↦
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  have hv₀_mem : v₀ ∈ hypercubeLattice d N := by
    rw [mem_hypercubeLattice]
    intro i
    have hi := (mem_hypercubeLattice.mp hv) i
    have hm := hmul i
    exact ⟨by nlinarith, by nlinarith⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hi₀ (by have := hmul i₀; simp [h0] at this; exact this.symm)
  have hv₀_vis : IsVisible 0 v₀ := by
    rw [isVisible_zero_iff]
    let g₀ : ℕ := (Finset.univ : Finset (Fin d)).gcd fun i ↦ Int.natAbs (v₀ i)
    have hgg₀ : g * g₀ ∣ g := Finset.dvd_gcd_iff.mpr fun i _ ↦ by
      have habs : Int.natAbs (v i) = g * Int.natAbs (v₀ i) := by
        rw [← hmul i, Int.natAbs_mul, Int.natAbs_natCast]
      rw [habs]
      exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd (Finset.mem_univ i))
    exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hg_pos (by simpa using hgg₀))
  have hdir : unitDirection v₀ = unitDirection v := by
    have hvec : toEuclidean v = (g : ℝ) • toEuclidean v₀ := by
      ext i
      simp only [toEuclidean_apply, PiLp.smul_apply, smul_eq_mul]
      exact_mod_cast (hmul i).symm
    have hgR : (0 : ℝ) < g := by exact_mod_cast hg_pos
    rw [unitDirection_def, unitDirection_def, hvec, norm_smul, Real.norm_eq_abs,
      abs_of_pos hgR, mul_inv, smul_smul,
      show (g : ℝ)⁻¹ * ‖toEuclidean v₀‖⁻¹ * (g : ℝ) = ‖toEuclidean v₀‖⁻¹ by field_simp [hgR.ne']]
  exact ⟨v₀, hv₀_mem, hv₀_ne, hv₀_vis, hdir⟩

/-- `unitDirection` is injective on nonzero primitive vectors. -/
private theorem unitDirection_injOn_prim {d : ℕ} {v w : Fin d → ℤ}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hv : IsVisible 0 v) (hw : IsVisible 0 w)
    (h : unitDirection v = unitDirection w) : v = w := by
  have hnv : 0 < ‖toEuclidean v‖ := norm_pos_iff.mpr (mt toEuclidean_eq_zero_iff.mp hv0)
  have hnw : 0 < ‖toEuclidean w‖ := norm_pos_iff.mpr (mt toEuclidean_eq_zero_iff.mp hw0)
  set c : ℝ := ‖toEuclidean v‖ / ‖toEuclidean w‖
  have hc_pos : 0 < c := div_pos hnv hnw
  have hvec : toEuclidean v = c • toEuclidean w := by
    rw [unitDirection_def, unitDirection_def] at h
    have h1 := congrArg (‖toEuclidean v‖ • ·) h
    simp only [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul] at h1
    simpa [c, div_eq_mul_inv] using h1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, w i₀ ≠ 0 := by by_contra! hall; exact hw0 (funext hall)
  have hcoord : ∀ i : Fin d, (v i : ℝ) = c * (w i : ℝ) := fun i ↦ by
    simpa only [toEuclidean_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hvec
  let q : ℚ := (v i₀ : ℚ) / (w i₀ : ℚ)
  have hqR : (q : ℝ) = c := by
    dsimp only [q]
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff (Int.cast_ne_zero.mpr hi₀)]
    exact hcoord i₀
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hqR.symm ▸ hc_pos)
  let p : ℕ := q.num.toNat
  let r : ℕ := q.den
  have hp_eq : (p : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hcop : Nat.Coprime p r := by
    have hred := q.reduced; rwa [show q.num.natAbs = p by omega] at hred
  have hrel : ∀ i : Fin d, (r : ℤ) * v i = (p : ℤ) * w i := fun i ↦ by
    have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (v i : ℝ) = ((p : ℝ) / (r : ℝ)) * (w i : ℝ) := by
      rw [← show (q : ℝ) = (p : ℝ) / (r : ℝ) by rw [Rat.cast_def, ← hp_eq]; simp [r], hqR]
      exact hcoord i
    exact_mod_cast (show (r : ℝ) * (v i : ℝ) = (p : ℝ) * (w i : ℝ) by
      field_simp [hrne] at h1; linarith)
  have hrel_abs : ∀ i : Fin d, r * Int.natAbs (v i) = p * Int.natAbs (w i) := fun i ↦ by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs (hrel i)
  have hr1 : r = 1 := Nat.dvd_one.mp <| (isVisible_zero_iff w).mp hw ▸
    Finset.dvd_gcd_iff.mpr fun i _ ↦
      hcop.symm.dvd_of_dvd_mul_left ⟨Int.natAbs (v i), (hrel_abs i).symm⟩
  have hp1 : p = 1 := Nat.dvd_one.mp <| (isVisible_zero_iff v).mp hv ▸
    Finset.dvd_gcd_iff.mpr fun i _ ↦ hcop.dvd_of_dvd_mul_left ⟨Int.natAbs (w i), hrel_abs i⟩
  funext i; have := hrel i; rw [hr1, hp1] at this; simpa using this

private theorem card_filter_dvd_hypercube (d N b : ℕ) (hb : 1 ≤ b) :
    ((hypercubeLattice d N).filter fun v ↦ ∀ i : Fin d, (b : ℤ) ∣ v i).card = (N / b + 1) ^ d := by
  let A₁ := (Finset.Icc (0 : ℤ) N).filter fun x ↦ (b : ℤ) ∣ x
  have hA₁ : A₁ = (Finset.range (N / b + 1)).image fun k : ℕ ↦ ((k * b : ℕ) : ℤ) := by
    ext x
    simp only [A₁, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hx0, hxN⟩, hdvd⟩
      obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mp (by rwa [Int.toNat_of_nonneg hx0] : (b : ℤ) ∣ _)
      rw [mul_comm] at hk
      have hkle : k ≤ N / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
      exact ⟨k, by omega, by rw [← hk]; exact Int.toNat_of_nonneg hx0⟩
    · rintro ⟨k, hk, rfl⟩
      have hkb : k * b ≤ N :=
        (Nat.mul_le_mul_right b (by omega : k ≤ N / b)).trans (Nat.div_mul_le_self N b)
      exact ⟨⟨by omega, by omega⟩, ⟨k, by push_cast; ring⟩⟩
  have hA₁_card : A₁.card = N / b + 1 := by
    rw [hA₁, Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro k₁ k₂ h; exact Nat.mul_right_cancel hb (Int.ofNat.inj h)
  have heq : (hypercubeLattice d N).filter (fun v ↦ ∀ i : Fin d, (b : ℤ) ∣ v i) =
      Fintype.piFinset fun _ : Fin d ↦ A₁ := by
    ext v
    simp only [A₁, Finset.mem_filter, mem_hypercubeLattice, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hA₁_card]

/-- Upper bound on the density of non-primitive points in $\mathcal{W}$ for $d \ge 3$,
$N \ge 3 d$. -/
private theorem card_nonPrim_div_le {d N : ℕ} (hd : 3 ≤ d) (hN : 3 * d ≤ N) :
    (((hypercubeLattice d N).filter fun v ↦ ¬ (v ≠ 0 ∧ IsVisible 0 v)).card : ℝ) /
      ((hypercubeLattice d N).card : ℝ) ≤ 101 * (1 / (d : ℝ) + (d : ℝ) / N) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 1 ≤ d)
  let W := hypercubeLattice d N
  have hW_pos : (0 : ℝ) < W.card := by rw [card_hypercubeLattice]; positivity
  have hsub :
      W.filter (fun v ↦ ¬ (v ≠ 0 ∧ IsVisible 0 v)) ⊆
        {0} ∪ (Finset.Icc 2 N).biUnion fun b ↦ W.filter fun v ↦ ∀ i : Fin d, (b : ℤ) ∣ v i := by
    intro v hv
    rw [Finset.mem_filter] at hv; rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
    by_cases hv0 : v = 0
    · exact Or.inl hv0
    · right
      have hnvis : ¬ IsVisible 0 v := fun h ↦ hv.2 ⟨hv0, h⟩
      rw [isVisible_iff_forall_dvd] at hnvis; push Not at hnvis
      obtain ⟨b, hb2, hdiv⟩ := hnvis (Ne.symm hv0)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, v i₀ ≠ 0 := by by_contra! h; exact hv0 (funext h)
      have hvi₀ := (mem_hypercubeLattice.mp hv.1) i₀
      have hb_dvd : ∀ i : Fin d, (b : ℤ) ∣ v i := fun i ↦ dvd_neg.mp (by simpa using hdiv i)
      have hbN : b ≤ N := by
        have := Int.le_of_dvd (by omega : 0 < v i₀) (hb_dvd i₀); omega
      exact ⟨b, Finset.mem_Icc.mpr ⟨hb2, hbN⟩, Finset.mem_filter.mpr ⟨hv.1, hb_dvd⟩⟩
  have h1 :
      ((W.filter fun v ↦ ¬ (v ≠ 0 ∧ IsVisible 0 v)).card : ℝ) ≤
        1 + ∑ b ∈ Finset.Icc 2 N, (((N / b + 1 : ℕ) : ℝ) ^ d) := by
    have hnat :
        (W.filter fun v ↦ ¬ (v ≠ 0 ∧ IsVisible 0 v)).card ≤
          1 + ∑ b ∈ Finset.Icc 2 N, (N / b + 1) ^ d := by
      calc
        _ ≤ ({0} ∪ (Finset.Icc 2 N).biUnion
              fun b ↦ W.filter fun v ↦ ∀ i : Fin d, (b : ℤ) ∣ v i).card := Finset.card_le_card hsub
        _ ≤ 1 + ∑ b ∈ Finset.Icc 2 N, (W.filter fun v ↦ ∀ i : Fin d, (b : ℤ) ∣ v i).card :=
              (Finset.card_union_le _ _).trans <| by
                simp only [Finset.card_singleton]
                exact Nat.add_le_add_left Finset.card_biUnion_le 1
        _ = 1 + ∑ b ∈ Finset.Icc 2 N, (N / b + 1) ^ d := by
              congr 1; exact Finset.sum_congr rfl fun b hb ↦
                card_filter_dvd_hypercube d N b (by have := (Finset.mem_Icc.mp hb).1; omega)
    exact_mod_cast hnat
  have hterm (b : ℕ) (hb : b ∈ Finset.Icc 2 N) :
      (((N / b + 1 : ℕ) : ℝ) ^ d) / (W.card : ℝ) ≤
        1 / (b : ℝ) ^ d + (1 / (b : ℝ) ^ d) * (((1 + 3 * (b : ℝ) / N) ^ d) - 1) := by
    have hb_pos : (0 : ℝ) < b := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hb).1; omega : 1 ≤ b)
    have hdiv_le : ((N / b + 1 : ℕ) : ℝ) ≤ ((N : ℝ) / (b : ℝ)) * (1 + (b : ℝ) / N) := by
      have hq : ((N / b : ℕ) : ℝ) ≤ (N : ℝ) / (b : ℝ) := by
        rw [le_div_iff₀ hb_pos]; exact_mod_cast Nat.div_mul_le_self N b
      have hfac : ((N : ℝ) / (b : ℝ)) * (1 + (b : ℝ) / N) = (N : ℝ) / (b : ℝ) + 1 := by
        field_simp [hb_pos.ne', hN_pos.ne']
      push_cast; linarith
    have hW_ge : (N : ℝ) ^ d ≤ (W.card : ℝ) := by
      rw [card_hypercubeLattice]; push_cast; exact pow_le_pow_left₀ hN_pos.le (by linarith) d
    have hpow1 : (((N / b + 1 : ℕ) : ℝ) ^ d) / (W.card : ℝ) ≤
        (1 / (b : ℝ) ^ d) * (1 + (b : ℝ) / N) ^ d :=
      (div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hdiv_le d)
        (by positivity) hW_ge).trans_eq <| by
          rw [mul_pow, div_pow]; field_simp [hb_pos.ne', hN_pos.ne']
    have hbase_le : 1 + (b : ℝ) / N ≤ 1 + 3 * (b : ℝ) / N := by
      have h3 : 3 * (b : ℝ) / N = 3 * ((b : ℝ) / N) := by ring
      linarith [show (0 : ℝ) ≤ (b : ℝ) / N by positivity]
    have h2 : (1 / (b : ℝ) ^ d) * (1 + (b : ℝ) / N) ^ d ≤
        (1 / (b : ℝ) ^ d) * (1 + 3 * (b : ℝ) / N) ^ d := by gcongr
    linarith
  have hzeta_sum : ∑ b ∈ Finset.Icc 2 N, (1 : ℝ) / (b : ℝ) ^ d ≤ 2 / (d : ℝ) := by
    have hsum : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ d :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    have hle_z := hsum.sum_le_tsum (insert 1 (Finset.Icc 2 N)) fun _ _ ↦ by positivity
    rw [Finset.sum_insert (by simp), Nat.cast_one, one_pow, div_one,
      ← realZeta_eq_tsum (by omega)] at hle_z
    have hz := realZeta_sub_one_le_of_three_le hd
    have hd2pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2div : 2 / (2 : ℝ) ^ d ≤ 2 / (d : ℝ) := by gcongr
    linarith
  have hbin_sum :
      ∑ b ∈ Finset.Icc 2 N, (1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1) ≤
        100 * (d : ℝ) / N := by
    have hsub_Icc : Finset.Icc 2 N ⊆ Finset.Icc 1 N := fun b hb ↦ by
      simp only [Finset.mem_Icc] at hb ⊢; omega
    have hnn : ∀ b ∈ Finset.Icc 1 N,
        0 ≤ (1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1) := fun b _ ↦ by
      have hge1 : (1 : ℝ) ≤ (1 + 3 * (b : ℝ) / N) ^ d :=
        one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 3 * (b : ℝ) / N by positivity])
      exact mul_nonneg (by positivity) (by linarith)
    have h2 := sum_binomial_harmonic_bound (by omega : 2 ≤ d) hN
    rw [ite_eq_right_iff.mpr (by omega)] at h2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun b hb _ ↦ hnn b hb).trans h2
  have hzero_le : 1 / (W.card : ℝ) ≤ (d : ℝ) / N := by
    have hN_le_W : (N : ℝ) ≤ (W.card : ℝ) := by
      rw [card_hypercubeLattice]; push_cast
      exact (by linarith : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 1).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    exact (one_div_le_one_div_of_le hN_pos hN_le_W).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ d)) hN_pos.le)
  calc
    ((W.filter fun v ↦ ¬ (v ≠ 0 ∧ IsVisible 0 v)).card : ℝ) / (W.card : ℝ)
      ≤ (1 + ∑ b ∈ Finset.Icc 2 N, (((N / b + 1 : ℕ) : ℝ) ^ d)) / (W.card : ℝ) := by gcongr
    _ = 1 / (W.card : ℝ) +
          ∑ b ∈ Finset.Icc 2 N, (((N / b + 1 : ℕ) : ℝ) ^ d) / (W.card : ℝ) := by
          rw [add_div, Finset.sum_div]
    _ ≤ (d : ℝ) / N +
          ∑ b ∈ Finset.Icc 2 N,
            (1 / (b : ℝ) ^ d + (1 / (b : ℝ) ^ d) * (((1 + 3 * (b : ℝ) / N) ^ d) - 1)) :=
          add_le_add hzero_le (Finset.sum_le_sum hterm)
    _ = (d : ℝ) / N + (∑ b ∈ Finset.Icc 2 N, (1 : ℝ) / (b : ℝ) ^ d) +
          ∑ b ∈ Finset.Icc 2 N, (1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1) := by
          rw [Finset.sum_add_distrib]; ring
    _ ≤ (d : ℝ) / N + 2 / (d : ℝ) + 100 * (d : ℝ) / N := by linarith
    _ = 2 * (1 / (d : ℝ)) + 101 * ((d : ℝ) / N) := by ring
    _ ≤ 101 * (1 / (d : ℝ) + (d : ℝ) / N) := by
          linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity]

private theorem sqrt_one_sub_sq_approx {t : ℝ} (ht : |t| ≤ 1) :
    |Real.sqrt (1 - t ^ 2) - Real.sqrt 7 / 4| ≤ 4 * |t - 3 / 4| := by
  have hs7_ge : (1 / 2 : ℝ) ≤ Real.sqrt 7 / 4 := by
    have : (2 : ℝ) ≤ Real.sqrt 7 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have h1t_nn : 0 ≤ 1 - t ^ 2 := by
    have : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    linarith
  have hfac : (Real.sqrt (1 - t ^ 2) - Real.sqrt 7 / 4) *
      (Real.sqrt (1 - t ^ 2) + Real.sqrt 7 / 4) = (3 / 4 - t) * (3 / 4 + t) := by
    calc
      (Real.sqrt (1 - t ^ 2) - Real.sqrt 7 / 4) * (Real.sqrt (1 - t ^ 2) + Real.sqrt 7 / 4)
        = Real.sqrt (1 - t ^ 2) ^ 2 - (Real.sqrt 7 / 4) ^ 2 := by ring
      _ = (1 - t ^ 2) - 7 / 16 := by
            rw [Real.sq_sqrt h1t_nn, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      _ = (3 / 4 - t) * (3 / 4 + t) := by ring
  have hsum_ge : 1 / 2 ≤ Real.sqrt (1 - t ^ 2) + Real.sqrt 7 / 4 := by
    linarith [Real.sqrt_nonneg (1 - t ^ 2)]
  have h34t : |3 / 4 + t| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  have hmul_le : |Real.sqrt (1 - t ^ 2) - Real.sqrt 7 / 4| * (1 / 2) ≤ 2 * |t - 3 / 4| := by
    calc
      |Real.sqrt (1 - t ^ 2) - Real.sqrt 7 / 4| * (1 / 2)
        ≤ |Real.sqrt (1 - t ^ 2) - Real.sqrt 7 / 4| *
            (Real.sqrt (1 - t ^ 2) + Real.sqrt 7 / 4) := by gcongr
      _ = |(3 / 4 - t) * (3 / 4 + t)| := by
            rw [← abs_of_pos (by linarith : 0 < Real.sqrt (1 - t ^ 2) + Real.sqrt 7 / 4),
              ← abs_mul, hfac]
      _ = |t - 3 / 4| * |3 / 4 + t| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |t - 3 / 4| * 2 := by gcongr
      _ = 2 * |t - 3 / 4| := by ring
  linarith

/-- Quantitative law-of-cosines stability: if $\mathfrak{d}_d(\mathbf{0}, \mathbf{v})^2,
\mathfrak{d}_d(\mathbf{0}, \mathbf{w})^2$ are within $\delta \le 1/12$ of $1/3$ and
$\mathfrak{d}_d(\mathbf{v}, \mathbf{w})^2$ is within $\delta$ of $1/6$, then
$|\sin(\widehat{\vec{\mathbf{v}}, \vec{\mathbf{w}}}) - \sqrt{7} / 4| \le 56 \delta$. -/
private theorem raySin_approx_of_sq_normDist_approx {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {v w : Fin d → ℤ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 12)
    (hv : |normDist d N 0 v ^ 2 - 1 / 3| < δ)
    (hw : |normDist d N 0 w ^ 2 - 1 / 3| < δ)
    (hvw : |normDist d N v w ^ 2 - 1 / 6| < δ) :
    |raySin v w - Real.sqrt 7 / 4| ≤ 56 * δ := by
  set a : ℝ := normDist d N 0 v ^ 2
  set b : ℝ := normDist d N 0 w ^ 2
  set c : ℝ := normDist d N v w ^ 2
  have ha_lo : 1 / 4 < a := by linarith [(abs_lt.mp hv).1]
  have hb_lo : 1 / 4 < b := by linarith [(abs_lt.mp hw).1]
  have hb_hi : b < 5 / 12 := by linarith [(abs_lt.mp hw).2]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  set M : ℝ := (d : ℝ) * (N : ℝ) ^ 2
  have hM_pos : 0 < M := by positivity
  have hnv_sq : ‖toEuclidean v‖ ^ 2 = M * a := by
    have h := normDist_sq_eq_eucDist_sq_div (d := d) (N := N) 0 v
    rw [eucDist_zero_left] at h
    exact ((eq_div_iff hM_pos.ne').mp h).symm.trans (mul_comm _ _)
  have hnw_sq : ‖toEuclidean w‖ ^ 2 = M * b := by
    have h := normDist_sq_eq_eucDist_sq_div (d := d) (N := N) 0 w
    rw [eucDist_zero_left] at h
    exact ((eq_div_iff hM_pos.ne').mp h).symm.trans (mul_comm _ _)
  have hvw_sq : eucDist v w ^ 2 = M * c := by
    have h := normDist_sq_eq_eucDist_sq_div (d := d) (N := N) v w
    exact ((eq_div_iff hM_pos.ne').mp h).symm.trans (mul_comm _ _)
  have hinner : ⟪toEuclidean v, toEuclidean w⟫ = M * ((a + b - c) / 2) := by
    have hpol : eucDist v w ^ 2 =
        ‖toEuclidean v‖ ^ 2 + ‖toEuclidean w‖ ^ 2 - 2 * ⟪toEuclidean v, toEuclidean w⟫ := by
      rw [eucDist_sq, norm_sq_toEuclidean, norm_sq_toEuclidean, inner_toEuclidean, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hprod_norm : ‖toEuclidean v‖ * ‖toEuclidean w‖ = M * Real.sqrt (a * b) := by
    rw [← Real.sqrt_sq (norm_nonneg (toEuclidean v)),
      ← Real.sqrt_sq (norm_nonneg (toEuclidean w)), ← Real.sqrt_mul (sq_nonneg _),
      hnv_sq, hnw_sq, show M * a * (M * b) = M ^ 2 * (a * b) by ring,
      Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_pos.le]
  set t : ℝ := Real.cos (InnerProductGeometry.angle (toEuclidean v) (toEuclidean w))
  have ht_eq : t = (a + b - c) / (2 * Real.sqrt (a * b)) := by
    dsimp only [t]; rw [InnerProductGeometry.cos_angle, hinner, hprod_norm]; field_simp [hM_pos.ne']
  have hab_ge : (1 / 4 : ℝ) ≤ Real.sqrt (a * b) := by
    rw [show (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_ab : |Real.sqrt (a * b) - 1 / 3| ≤ 8 / 3 * δ := by
    have hfac : (Real.sqrt (a * b) - 1 / 3) * (Real.sqrt (a * b) + 1 / 3) = a * b - 1 / 9 := by
      calc
        _ = Real.sqrt (a * b) ^ 2 - (1 / 3) ^ 2 := by ring
        _ = a * b - 1 / 9 := by rw [Real.sq_sqrt (by positivity)]; norm_num
    have hpos : 1 / 2 ≤ Real.sqrt (a * b) + 1 / 3 := by linarith
    have hab_diff : |a * b - 1 / 9| ≤ 4 / 3 * δ := by
      rw [show a * b - 1 / 9 = (a - 1 / 3) * b + (1 / 3) * (b - 1 / 3) by ring]
      calc
        |(a - 1 / 3) * b + (1 / 3) * (b - 1 / 3)|
          ≤ |(a - 1 / 3) * b| + |(1 / 3) * (b - 1 / 3)| := abs_add_le _ _
        _ = |a - 1 / 3| * b + (1 / 3) * |b - 1 / 3| := by
              rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < b),
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
        _ ≤ δ * 1 + (1 / 3) * δ := by
              have h1 := mul_le_mul hv.le (by linarith : b ≤ 1) (by linarith) hδ0.le
              linarith
        _ = 4 / 3 * δ := by ring
    have hmul_le : |Real.sqrt (a * b) - 1 / 3| * (1 / 2) ≤ 4 / 3 * δ := by
      calc
        _ ≤ |Real.sqrt (a * b) - 1 / 3| * (Real.sqrt (a * b) + 1 / 3) := by gcongr
        _ = |a * b - 1 / 9| := by
              rw [← abs_of_pos (by linarith : 0 < Real.sqrt (a * b) + 1 / 3), ← abs_mul, hfac]
        _ ≤ 4 / 3 * δ := hab_diff
    linarith
  have ht_diff : |t - 3 / 4| ≤ 14 * δ := by
    have hnum_eq : t - 3 / 4 =
        ((a - 1 / 3) + (b - 1 / 3) - (c - 1 / 6) - (3 / 2) * (Real.sqrt (a * b) - 1 / 3)) /
          (2 * Real.sqrt (a * b)) := by
      rw [ht_eq]; field_simp [show (2 : ℝ) * Real.sqrt (a * b) ≠ 0 by linarith]; ring
    rw [hnum_eq, abs_div, abs_of_pos (by linarith : 0 < 2 * Real.sqrt (a * b))]
    have hnum_le :
        |(a - 1 / 3) + (b - 1 / 3) - (c - 1 / 6) - (3 / 2) * (Real.sqrt (a * b) - 1 / 3)| ≤
          7 * δ := by
      have h1 := abs_sub ((a - 1 / 3) + (b - 1 / 3) - (c - 1 / 6))
        ((3 / 2) * (Real.sqrt (a * b) - 1 / 3))
      have h2 := abs_sub ((a - 1 / 3) + (b - 1 / 3)) (c - 1 / 6)
      have h3 := abs_add_le (a - 1 / 3) (b - 1 / 3)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h1
      linarith
    calc
      _ ≤ (7 * δ) / (1 / 2) := div_le_div₀ (by positivity) hnum_le (by norm_num) (by linarith)
      _ = 14 * δ := by ring
  have hsin_eq : raySin v w = Real.sqrt (1 - t ^ 2) := by
    rw [raySin_def, ← Real.sqrt_sq (InnerProductGeometry.sin_angle_nonneg _ _)]
    congr 1; dsimp only [t]
    linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle (toEuclidean v) (toEuclidean w))]
  rw [hsin_eq]
  exact (sqrt_one_sub_sq_approx (Real.abs_cos_le_one _)).trans (by linarith)

private theorem card_nonVisiblePairs_eq (d N : ℕ) :
    (((hypercubeLattice d N ×ˢ hypercubeLattice d N).filter fun p ↦ ¬ IsVisible p.1 p.2).card : ℝ) =
      ((hypercubeLattice d N).card : ℝ) ^ 2 - ((visiblePairs d N).card : ℝ) := by
  have hs := Finset.card_filter_add_card_filter_not
    (s := hypercubeLattice d N ×ˢ hypercubeLattice d N) (p := fun p ↦ IsVisible p.1 p.2)
  rw [← visiblePairs_def, Finset.card_product, ← sq] at hs
  have hsR : ((visiblePairs d N).card : ℝ) +
      (((hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
        fun p ↦ ¬ IsVisible p.1 p.2).card : ℝ) = ((hypercubeLattice d N).card : ℝ) ^ 2 := by
    exact_mod_cast hs
  linarith

/-- Lower bound on `#(visibleRayPairs d N)` via the injective embedding of primitive mutually
visible pairs. -/
private theorem card_visibleRayPairs_ge_half_sq {d N : ℕ}
    (hdens : (1 - ((visiblePairs d N).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ 2) +
      2 * ((((hypercubeLattice d N).filter fun v ↦ ¬ (v ≠ 0 ∧ IsVisible 0 v)).card : ℝ) /
        ((hypercubeLattice d N).card : ℝ)) ≤ 1 / 2) :
    (1 / 2 : ℝ) * ((hypercubeLattice d N).card : ℝ) ^ 2 ≤ ((visibleRayPairs d N).card : ℝ) := by
  classical
  let W := hypercubeLattice d N
  have hW_pos : (0 : ℝ) < W.card := by rw [card_hypercubeLattice]; positivity
  let Rprim := W.filter fun v ↦ v ≠ 0 ∧ IsVisible 0 v
  let Ωprim := (visiblePairs d N).filter fun p ↦ p.1 ∈ Rprim ∧ p.2 ∈ Rprim
  let nonPrim := W.filter fun v ↦ ¬ (v ≠ 0 ∧ IsVisible 0 v)
  let φ : (Fin d → ℤ) × (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (unitDirection p.1, unitDirection p.2)
  have hφ_inj : Set.InjOn φ (Ωprim : Set ((Fin d → ℤ) × (Fin d → ℤ))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
    have h1a := (Finset.mem_filter.mp h1.1).2; have h1b := (Finset.mem_filter.mp h1.2).2
    have h2a := (Finset.mem_filter.mp h2.1).2; have h2b := (Finset.mem_filter.mp h2.2).2
    ext1
    · exact unitDirection_injOn_prim h1a.1 h2a.1 h1a.2 h2a.2 (congrArg Prod.fst heq)
    · exact unitDirection_injOn_prim h1b.1 h2b.1 h1b.2 h2b.2 (congrArg Prod.snd heq)
  have himg_sub : Ωprim.image φ ⊆ visibleRayPairs d N := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    have h1 := Finset.mem_filter.mp hp
    exact mem_visibleRayPairs.mpr ⟨p.1, p.2, h1.1, (Finset.mem_filter.mp h1.2.1).2.1,
      (Finset.mem_filter.mp h1.2.2).2.1, rfl⟩
  have hΨ_ge_Ωprim : (Ωprim.card : ℝ) ≤ ((visibleRayPairs d N).card : ℝ) := by
    have h := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injOn hφ_inj] at h; exact_mod_cast h
  have hsub_compl :
      (W ×ˢ W) \ Ωprim ⊆
        ((W ×ˢ W).filter fun p ↦ ¬ IsVisible p.1 p.2) ∪ (nonPrim ×ˢ W) ∪ (W ×ˢ nonPrim) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp; have hpW := Finset.mem_product.mp hp.1
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hvis : IsVisible p.1 p.2
    · by_cases h1 : p.1 ∈ Rprim
      · by_cases h2 : p.2 ∈ Rprim
        · exact absurd (Finset.mem_filter.mpr
            ⟨mem_visiblePairs.mpr ⟨hpW.1, hpW.2, hvis⟩, h1, h2⟩) hp.2
        · exact Or.inr (Finset.mem_product.mpr ⟨hpW.1, Finset.mem_filter.mpr
            ⟨hpW.2, fun h ↦ h2 (Finset.mem_filter.mpr ⟨hpW.2, h⟩)⟩⟩)
      · exact Or.inl (Or.inr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨hpW.1, fun h ↦ h1 (Finset.mem_filter.mpr ⟨hpW.1, h⟩)⟩, hpW.2⟩))
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hp.1, hvis⟩))
  have hcard_sdiff :
      (((W ×ˢ W) \ Ωprim).card : ℝ) ≤
        ((W.card : ℝ) ^ 2 - ((visiblePairs d N).card : ℝ)) +
          2 * (W.card : ℝ) * (nonPrim.card : ℝ) := by
    have h1R : (((W ×ˢ W) \ Ωprim).card : ℝ) ≤
        (((W ×ˢ W).filter fun p ↦ ¬ IsVisible p.1 p.2).card : ℝ) +
          ((nonPrim ×ˢ W).card : ℝ) + ((W ×ˢ nonPrim).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_compl).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [card_nonVisiblePairs_eq] at h1R
    simp only [Finset.card_product, Nat.cast_mul] at h1R; linarith
  have hsdiff_eq : (((W ×ˢ W) \ Ωprim).card : ℝ) = (W.card : ℝ) ^ 2 - (Ωprim.card : ℝ) := by
    have hΩprim_sub : Ωprim ⊆ W ×ˢ W := fun p hp ↦
      Finset.mem_product.mpr ⟨(mem_visiblePairs.mp (Finset.mem_filter.mp hp).1).1,
        (mem_visiblePairs.mp (Finset.mem_filter.mp hp).1).2.1⟩
    have hnat := Finset.card_sdiff_add_card_eq_card hΩprim_sub
    rw [Finset.card_product, ← sq] at hnat
    have hR : (((W ×ˢ W) \ Ωprim).card : ℝ) + (Ωprim.card : ℝ) = (W.card : ℝ) ^ 2 := by
      exact_mod_cast hnat
    linarith
  have hratio : ((W.card : ℝ) ^ 2 - (Ωprim.card : ℝ)) / (W.card : ℝ) ^ 2 ≤ 1 / 2 := by
    have hdiv := div_le_div_of_nonneg_right (hsdiff_eq ▸ hcard_sdiff)
      (by positivity : (0 : ℝ) ≤ (W.card : ℝ) ^ 2)
    have hrhs :
        (((W.card : ℝ) ^ 2 - ((visiblePairs d N).card : ℝ)) +
            2 * (W.card : ℝ) * (nonPrim.card : ℝ)) / (W.card : ℝ) ^ 2 =
          (1 - ((visiblePairs d N).card : ℝ) / (W.card : ℝ) ^ 2) +
            2 * ((nonPrim.card : ℝ) / (W.card : ℝ)) := by field_simp [hW_pos.ne']
    exact (hrhs ▸ hdiv).trans hdens
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (W.card : ℝ) ^ 2)).mp hratio
  linarith

/-- Union-bound upper estimate for bad ray pairs in $\Psi$ via primitive representatives. -/
private theorem card_badRay_le {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {ε δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 12) (h56δ : 56 * δ ≤ ε) :
    (((visibleRayPairs d N).filter fun r ↦
        ¬ Real.sin (InnerProductGeometry.angle r.1 r.2) ∈
            Set.Icc (Real.sqrt 7 / 4 - ε) (Real.sqrt 7 / 4 + ε)).card : ℝ) ≤
      (((hypercubeLattice d N).card : ℝ) ^ 2 - ((visiblePairs d N).card : ℝ)) +
        2 * ((hypercubeLattice d N).card : ℝ) *
          (((hypercubeLattice d N).filter fun v ↦ δ ≤ |normDist d N 0 v ^ 2 - 1 / 3|).card : ℝ) +
        (((visiblePairs d N).filter fun p ↦ δ ≤ |normDist d N p.1 p.2 ^ 2 - 1 / 6|).card : ℝ) := by
  classical
  let W := hypercubeLattice d N
  let φ : (Fin d → ℤ) × (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (unitDirection p.1, unitDirection p.2)
  let badOrig := W.filter fun v ↦ δ ≤ |normDist d N 0 v ^ 2 - 1 / 3|
  let badDist := (visiblePairs d N).filter fun p ↦ δ ≤ |normDist d N p.1 p.2 ^ 2 - 1 / 6|
  let badPairAll :=
    ((W ×ˢ W).filter fun p ↦ ¬ IsVisible p.1 p.2) ∪ (badOrig ×ˢ W) ∪ (W ×ˢ badOrig) ∪ badDist
  have hsub :
      (visibleRayPairs d N).filter (fun r ↦
          ¬ Real.sin (InnerProductGeometry.angle r.1 r.2) ∈
              Set.Icc (Real.sqrt 7 / 4 - ε) (Real.sqrt 7 / 4 + ε)) ⊆
        badPairAll.image φ := by
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨v, w, hvw, hv0, hw0, rfl⟩ := mem_visibleRayPairs.mp hr.1
    obtain ⟨v₀, hv₀W, hv₀0, _, hv₀dir⟩ := exists_prim_unitDirection (mem_visiblePairs.mp hvw).1 hv0
    obtain ⟨w₀, hw₀W, hw₀0, _, hw₀dir⟩ :=
      exists_prim_unitDirection (mem_visiblePairs.mp hvw).2.1 hw0
    refine Finset.mem_image.mpr ⟨(v₀, w₀), ?_, by simp [φ, hv₀dir, hw₀dir]⟩
    have hnot_sin : ¬ raySin v₀ w₀ ∈ Set.Icc (Real.sqrt 7 / 4 - ε) (Real.sqrt 7 / 4 + ε) := by
      have hsin : Real.sin (InnerProductGeometry.angle (unitDirection v) (unitDirection w)) =
          raySin v₀ w₀ := by rw [← hv₀dir, ← hw₀dir, angle_unitDirection hv₀0 hw₀0, raySin_def]
      simpa [hsin] using hr.2
    simp only [badPairAll, Finset.mem_union]
    by_cases hvis0 : IsVisible v₀ w₀
    · by_cases hvo : δ ≤ |normDist d N 0 v₀ ^ 2 - 1 / 3|
      · exact Or.inl (Or.inl (Or.inr
          (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hv₀W, hvo⟩, hw₀W⟩)))
      · by_cases hwo : δ ≤ |normDist d N 0 w₀ ^ 2 - 1 / 3|
        · exact Or.inl (Or.inr
            (Finset.mem_product.mpr ⟨hv₀W, Finset.mem_filter.mpr ⟨hw₀W, hwo⟩⟩))
        · refine Or.inr (Finset.mem_filter.mpr ⟨mem_visiblePairs.mpr ⟨hv₀W, hw₀W, hvis0⟩, ?_⟩)
          by_contra hlt
          push Not at hvo hwo hlt
          have h1 := abs_le.mp
            ((raySin_approx_of_sq_normDist_approx hd hN hδ0 hδ hvo hwo hlt).trans h56δ)
          exact hnot_sin (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inl (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₀W, hw₀W⟩, hvis0⟩)))
  have h12 :
      (((visibleRayPairs d N).filter fun r ↦
          ¬ Real.sin (InnerProductGeometry.angle r.1 r.2) ∈
              Set.Icc (Real.sqrt 7 / 4 - ε) (Real.sqrt 7 / 4 + ε)).card : ℝ) ≤
        (((W ×ˢ W).filter fun p ↦ ¬ IsVisible p.1 p.2).card : ℝ) +
          ((badOrig ×ˢ W).card : ℝ) + ((W ×ˢ badOrig).card : ℝ) + (badDist.card : ℝ) := by
    have hcard := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    exact_mod_cast hcard
  rw [card_nonVisiblePairs_eq] at h12
  simp only [Finset.card_product, Nat.cast_mul] at h12
  linarith

/-- **Theorem 2** (`Theorem2`, `eqTh1Corollary2`, `main.tex` lines 492–503): for every
$\varepsilon > 0$, there exists $C \ge 3$ such that for all $d \ge C$ and $N \ge C d$, at least a
$1 - \varepsilon$ proportion of ray pairs $(\vec{\mathbf{v}}, \vec{\mathbf{w}}) \in \Psi$ satisfy
$\sin(\widehat{\vec{\mathbf{v}}, \vec{\mathbf{w}}}) \in [\sqrt{7} / 4 - \varepsilon,
\sqrt{7} / 4 + \varepsilon]$. -/
theorem theorem2 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 3 ≤ C ∧ ∀ {d N : ℕ}, C ≤ d → C * d ≤ N →
      (((visibleRayPairs d N).filter fun r ↦
          Real.sin (InnerProductGeometry.angle r.1 r.2) ∈
            Set.Icc (Real.sqrt 7 / 4 - ε) (Real.sqrt 7 / 4 + ε)).card : ℝ) /
        ((visibleRayPairs d N).card : ℝ) ≥ 1 - ε := by
  obtain ⟨C₀, hC₀_pos, hDens⟩ := one_sub_card_visiblePairs_div_le
  obtain ⟨C₃, hC₃_pos, hChebSq⟩ := chebyshev_normDist_sq
  intro ε hε
  let δ : ℝ := min (1 / 12) (ε / 56)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 12 := min_le_left _ _
  have h56δ : 56 * δ ≤ ε := by linarith [min_le_right (1 / 12 : ℝ) (ε / 56)]
  let B₁ : ℝ := 4 * (C₀ + 204)
  let B₂ : ℝ := 2 * (2 * (C₀ + 2) + (8 + 2 * C₃) / δ ^ 2) / ε
  let C : ℕ := max 3 (Nat.ceil (max B₁ B₂))
  have hC3 : 3 ≤ C := le_max_left 3 _
  refine ⟨C, hC3, fun {d N} hd hN ↦ ?_⟩
  have hC_ge1 : B₁ ≤ (C : ℝ) :=
    (le_max_left B₁ B₂).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 3 _)))
  have hC_ge2 : B₂ ≤ (C : ℝ) :=
    (le_max_right B₁ B₂).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 3 _)))
  have hd3 : 3 ≤ d := hC3.trans hd
  have h3dN : 3 * d ≤ N := (Nat.mul_le_mul_right d hC3).trans hN
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast (by omega : 1 ≤ C)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  have hrate : 1 / (d : ℝ) + (d : ℝ) / N ≤ 2 / (C : ℝ) := by
    have h1d : 1 / (d : ℝ) ≤ 1 / (C : ℝ) := one_div_le_one_div_of_le hC_pos (by exact_mod_cast hd)
    have hdN : (d : ℝ) / N ≤ 1 / (C : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hC_pos, one_mul]
      exact_mod_cast (by linarith : d * C ≤ N)
    have h2C : 1 / (C : ℝ) + 1 / (C : ℝ) = 2 / (C : ℝ) := by ring
    linarith
  let W := hypercubeLattice d N
  have hW_pos : (0 : ℝ) < W.card := by rw [card_hypercubeLattice]; positivity
  have hΨ_lb : (1 / 2 : ℝ) * (W.card : ℝ) ^ 2 ≤ ((visibleRayPairs d N).card : ℝ) := by
    refine card_visibleRayPairs_ge_half_sq ?_
    have htermA := hDens hd3 h3dN
    have hnp := card_nonPrim_div_le hd3 h3dN
    have hbound : (C₀ + 204) * (2 / (C : ℝ)) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hC_pos (by norm_num)]; linarith [hC_ge1]
    calc
      _ ≤ (C₀ + 2) * (1 / (d : ℝ) + (d : ℝ) / N) +
            2 * (101 * (1 / (d : ℝ) + (d : ℝ) / N)) := by linarith
      _ = (C₀ + 204) * (1 / (d : ℝ) + (d : ℝ) / N) := by ring
      _ ≤ (C₀ + 204) * (2 / (C : ℝ)) := by gcongr
      _ ≤ 1 / 2 := hbound
  have hΨ_pos_nat : 0 < (visibleRayPairs d N).card := by
    have : (0 : ℝ) < (visibleRayPairs d N).card := lt_of_lt_of_le (by positivity) hΨ_lb
    exact_mod_cast this
  let badRay := (visibleRayPairs d N).filter fun r ↦
    ¬ Real.sin (InnerProductGeometry.angle r.1 r.2) ∈
        Set.Icc (Real.sqrt 7 / 4 - ε) (Real.sqrt 7 / 4 + ε)
  let badOrig := W.filter fun v ↦ δ ≤ |normDist d N 0 v ^ 2 - 1 / 3|
  let badDist := (visiblePairs d N).filter fun p ↦ δ ≤ |normDist d N p.1 p.2 ^ 2 - 1 / 6|
  have hOm_le_W2 : ((visiblePairs d N).card : ℝ) ≤ (W.card : ℝ) ^ 2 := by
    have hsub : visiblePairs d N ⊆ W ×ˢ W := Finset.filter_subset _ _
    exact_mod_cast (by simpa [Finset.card_product, sq] using Finset.card_le_card hsub)
  have hOm_pos : (0 : ℝ) < (visiblePairs d N).card :=
    Nat.cast_pos.mpr (card_visiblePairs_pos (by omega) (by omega))
  have hbad_div : (badRay.card : ℝ) / ((visibleRayPairs d N).card : ℝ) ≤ ε := by
    have h1 := div_le_div₀ (by positivity)
      (card_badRay_le (by omega) (by omega) hδ_pos hδ_le h56δ) (by positivity) hΨ_lb
    have h2 :
        (((W.card : ℝ) ^ 2 - ((visiblePairs d N).card : ℝ)) +
            2 * (W.card : ℝ) * (badOrig.card : ℝ) + (badDist.card : ℝ)) /
          ((1 / 2 : ℝ) * (W.card : ℝ) ^ 2) =
        2 * (1 - ((visiblePairs d N).card : ℝ) / (W.card : ℝ) ^ 2) +
          4 * ((badOrig.card : ℝ) / (W.card : ℝ)) +
          2 * ((badDist.card : ℝ) / (W.card : ℝ) ^ 2) := by
      field_simp [hW_pos.ne']; ring
    rw [h2] at h1
    have htermA := hDens hd3 h3dN
    have htermB : (badOrig.card : ℝ) / (W.card : ℝ) ≤
        (2 / δ ^ 2) * (1 / (d : ℝ) + (d : ℝ) / N) := by
      have h := chebyshev_origin_normDist_sq (d := d) (N := N) (by omega) (by omega) hδ_pos
      have h1N : 1 / (N : ℝ) ≤ (d : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ d)) hN_pos.le
      calc
        _ ≤ (2 / δ ^ 2) * (1 / (d : ℝ) + 1 / (N : ℝ)) := h
        _ ≤ (2 / δ ^ 2) * (1 / (d : ℝ) + (d : ℝ) / N) := by gcongr
    have htermC : (badDist.card : ℝ) / (W.card : ℝ) ^ 2 ≤
        (C₃ / δ ^ 2) * (1 / (d : ℝ) + (d : ℝ) / N) := by
      have h := hChebSq (by omega) h3dN (a := 1) (T := 1 / δ) one_pos (one_div_pos.mpr hδ_pos)
      have hbd_eq :
          (visiblePairs d N).filter
              (fun p ↦ 1 / (1 * (1 / δ)) ≤ |normDist d N p.1 p.2 ^ 2 - 1 / 6|) = badDist := by
        congr 1; ext p; simp
      rw [hbd_eq] at h
      calc
        _ ≤ (badDist.card : ℝ) / ((visiblePairs d N).card : ℝ) := by gcongr
        _ ≤ C₃ * 1 ^ 2 * (1 / δ) ^ 2 * (1 / (d : ℝ) + (d : ℝ) / N) := h
        _ = (C₃ / δ ^ 2) * (1 / (d : ℝ) + (d : ℝ) / N) := by ring
    have hC_bound : (2 * (C₀ + 2) + (8 + 2 * C₃) / δ ^ 2) * (2 / (C : ℝ)) ≤ ε := by
      have hnum : 2 * (2 * (C₀ + 2) + (8 + 2 * C₃) / δ ^ 2) ≤ (C : ℝ) * ε :=
        (div_le_iff₀ hε).mp hC_ge2
      rw [show (2 * (C₀ + 2) + (8 + 2 * C₃) / δ ^ 2) * (2 / (C : ℝ)) =
            (2 * (2 * (C₀ + 2) + (8 + 2 * C₃) / δ ^ 2)) / (C : ℝ) by ring, div_le_iff₀ hC_pos]
      linarith
    calc
      (badRay.card : ℝ) / ((visibleRayPairs d N).card : ℝ)
        ≤ 2 * ((C₀ + 2) * (1 / (d : ℝ) + (d : ℝ) / N)) +
            4 * ((2 / δ ^ 2) * (1 / (d : ℝ) + (d : ℝ) / N)) +
            2 * ((C₃ / δ ^ 2) * (1 / (d : ℝ) + (d : ℝ) / N)) := by linarith
      _ = (2 * (C₀ + 2) + (8 + 2 * C₃) / δ ^ 2) * (1 / (d : ℝ) + (d : ℝ) / N) := by ring
      _ ≤ (2 * (C₀ + 2) + (8 + 2 * C₃) / δ ^ 2) * (2 / (C : ℝ)) := by gcongr
      _ ≤ ε := hC_bound
  rw [ge_iff_le, card_filter_div_eq_one_sub (visibleRayPairs d N) _ hΨ_pos_nat]
  linarith

/-! ### Part 4: Probabilistic Intuition (Section 8) -/

/-- Exact unit-square integral (`SectionIntuition`, `main.tex` line 2151):
$\int_0^1 \int_0^1 (u - v)^2 \, dv \, du = \frac{1}{6}$. -/
theorem integral_sq_sub_unit_square :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (u - v) ^ 2 = 1 / 6 := by
  have hinner (u : ℝ) : ∫ v in (0 : ℝ)..1, (u - v) ^ 2 = u ^ 2 - u + 1 / 3 := by
    rw [show (fun v : ℝ ↦ (u - v) ^ 2) = fun v ↦ (u ^ 2 - 2 * u * v) + v ^ 2 by ext v; ring,
      intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      show (fun v : ℝ ↦ v) = fun v ↦ v ^ 1 by ext v; simp, integral_pow, integral_pow]
    · norm_num; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [hinner]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const,
    show (fun u : ℝ ↦ u) = fun u ↦ u ^ 1 by ext u; simp, integral_pow, integral_pow]
  · norm_num
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- If $(X_0, Y_0)$ has the uniform product distribution on $[0, 1]^2$, then
$(X_0 - Y_0)^2$ is integrable. -/
theorem integrable_sq_sub_of_uniform_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X₀ Y₀ : Ω → ℝ}
    (hmeas : AEMeasurable (fun ω ↦ (X₀ ω, Y₀ ω)) μ)
    (hlaw : μ.map (fun ω ↦ (X₀ ω, Y₀ ω)) =
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    MeasureTheory.Integrable (fun ω ↦ (X₀ ω - Y₀ ω) ^ 2) μ := by
  let f : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) ^ 2
  have hf_cont : Continuous f := (continuous_fst.sub continuous_snd).pow 2
  have hint_prod :
      MeasureTheory.Integrable f
        ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hf_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← hlaw] at hint_prod
  exact (MeasureTheory.integrable_map_measure hf_cont.aestronglyMeasurable hmeas).mp hint_prod

/-- If $(X_0, Y_0)$ has the uniform product distribution on $[0, 1]^2$, then
$\mathbb{E}[(X_0 - Y_0)^2] = \frac{1}{6}$. -/
theorem integral_sq_sub_of_uniform_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {X₀ Y₀ : Ω → ℝ}
    (hmeas : AEMeasurable (fun ω ↦ (X₀ ω, Y₀ ω)) μ)
    (hlaw : μ.map (fun ω ↦ (X₀ ω, Y₀ ω)) =
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∫ ω, (X₀ ω - Y₀ ω) ^ 2 ∂μ = 1 / 6 := by
  let f : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) ^ 2
  have hf_cont : Continuous f := (continuous_fst.sub continuous_snd).pow 2
  rw [(MeasureTheory.integral_map hmeas hf_cont.aestronglyMeasurable).symm, hlaw]
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  have hint :
      MeasureTheory.Integrable f
        ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hf_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [MeasureTheory.integral_prod f hint]
  simp only [f, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact integral_sq_sub_unit_square

/-- Strong law of large numbers for squared normalized distances of independent coordinates
(`SectionIntuition`, `main.tex` lines 2148–2156): if $Z_n = (X_n - Y_n)^2$ are pairwise
independent, identically distributed, integrable with mean $1 / 6$, then
$\frac{1}{d} \sum_{n=0}^{d-1} (X_n - Y_n)^2 \to \frac{1}{6}$ almost surely. -/
theorem slln_sqDist_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω}
    (X Y : ℕ → Ω → ℝ)
    (hint : MeasureTheory.Integrable (fun ω ↦ (X 0 ω - Y 0 ω) ^ 2) μ)
    (hindep : Pairwise (Function.onFun (ProbabilityTheory.IndepFun (μ := μ))
      fun n ω ↦ (X n ω - Y n ω) ^ 2))
    (hident : ∀ n, ProbabilityTheory.IdentDistrib
      (fun ω ↦ (X n ω - Y n ω) ^ 2) (fun ω ↦ (X 0 ω - Y 0 ω) ^ 2) μ μ)
    (hmean : ∫ ω, (X 0 ω - Y 0 ω) ^ 2 ∂μ = 1 / 6) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun d : ℕ ↦ (∑ n ∈ Finset.range d, (X n ω - Y n ω) ^ 2) / (d : ℝ))
      Filter.atTop (nhds (1 / 6)) := by
  have h := ProbabilityTheory.strong_law_ae_real (fun n ω ↦ (X n ω - Y n ω) ^ 2) hint hindep hident
  simpa [hmean] using h

/-- Strong law of large numbers for normalized distances (`SectionIntuition`, `main.tex`
lines 2157–2160): under the hypotheses of `slln_sqDist_uniform`,
$\sqrt{\frac{1}{d} \sum_{n=0}^{d-1} (X_n - Y_n)^2} \to \frac{1}{\sqrt{6}}$ almost surely. -/
theorem slln_normDist_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω}
    (X Y : ℕ → Ω → ℝ)
    (hint : MeasureTheory.Integrable (fun ω ↦ (X 0 ω - Y 0 ω) ^ 2) μ)
    (hindep : Pairwise (Function.onFun (ProbabilityTheory.IndepFun (μ := μ))
      fun n ω ↦ (X n ω - Y n ω) ^ 2))
    (hident : ∀ n, ProbabilityTheory.IdentDistrib
      (fun ω ↦ (X n ω - Y n ω) ^ 2) (fun ω ↦ (X 0 ω - Y 0 ω) ^ 2) μ μ)
    (hmean : ∫ ω, (X 0 ω - Y 0 ω) ^ 2 ∂μ = 1 / 6) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun d : ℕ ↦ Real.sqrt ((∑ n ∈ Finset.range d, (X n ω - Y n ω) ^ 2) / (d : ℝ)))
      Filter.atTop (nhds (1 / Real.sqrt 6)) := by
  filter_upwards [slln_sqDist_uniform X Y hint hindep hident hmean] with ω hω
  have hsqrt : Real.sqrt (1 / 6 : ℝ) = 1 / Real.sqrt 6 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hcomp := (Real.continuous_sqrt.tendsto (1 / 6 : ℝ)).comp hω
  rw [hsqrt] at hcomp
  exact hcomp

/-- Specialization of `slln_normDist_uniform` when $(X_0, Y_0)$ has product uniform law on
$[0, 1]^2$, deriving both integrability and $\mathbb{E}[(X_0 - Y_0)^2] = 1 / 6$ automatically. -/
theorem slln_normDist_of_uniform_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω}
    (X Y : ℕ → Ω → ℝ)
    (hmeas : AEMeasurable (fun ω ↦ (X 0 ω, Y 0 ω)) μ)
    (hlaw : μ.map (fun ω ↦ (X 0 ω, Y 0 ω)) =
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hindep : Pairwise (Function.onFun (ProbabilityTheory.IndepFun (μ := μ))
      fun n ω ↦ (X n ω - Y n ω) ^ 2))
    (hident : ∀ n, ProbabilityTheory.IdentDistrib
      (fun ω ↦ (X n ω - Y n ω) ^ 2) (fun ω ↦ (X 0 ω - Y 0 ω) ^ 2) μ μ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun d : ℕ ↦ Real.sqrt ((∑ n ∈ Finset.range d, (X n ω - Y n ω) ^ 2) / (d : ℝ)))
      Filter.atTop (nhds (1 / Real.sqrt 6)) :=
  slln_normDist_uniform X Y
    (integrable_sq_sub_of_uniform_law hmeas hlaw)
    hindep hident
    (integral_sq_sub_of_uniform_law hmeas hlaw)

end Papers.arxiv_2204_03147

end
