module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Samuel, "Born-Oppenheimer and the
   Geometry of Ray Space", arXiv:2208.03001 (v1), https://arxiv.org/abs/2208.03001v1, DOI:
   https://doi.org/10.1088/1751-8121/aca63b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2208_03001.Defs
public import Papers.arxiv_2208_03001.GeomElectricField
public import Papers.arxiv_2208_03001.MagneticFields
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic

/-!
# `N`-Wire Geometric Atom Waveguide: Complex Biot-Savart Field and 2D Confinement (Section 7)

Formalization of the `N`-wire geometric atom waveguide (`mainclean.tex:562-576`) of Joseph Samuel,
*Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms*
(`arXiv:2208.03001v1`).

## Main declarations

* `Papers.arxiv_2208_03001.waveguideHolo`, `waveguideHoloDeriv`, `waveguideField_complex_eq`:
  closed-form complex Biot-Savart identity `b₀ - i b₁ = i I N z^(N - 1) / (a^N - z^N)` on
  `z^N ≠ a^N`.
* `Papers.arxiv_2208_03001.waveguideField_harmonicAt`, `waveguideField_harmonicOnNhd`,
  `waveguide_wing_no_strictLocalMin`: harmonicity and divergence-freeness of `waveguideField`
  away from the wires (`z^N ≠ a^N`) and inside the circle `r < a`, and application of Wing's
  theorem showing `V_dyn` alone cannot trap atoms inside `r < a`.
* `Papers.arxiv_2208_03001.waveguide_vgeom_bounds`, `waveguideField_norm_sq`,
  `waveguide_axis_potential`, `waveguide_strictLocalMin_transverse`: two-sided bounds on
  `V_geom`, exact axial potential `-μ |B₀|`, and strict 2D transverse confinement along the
  waveguide axis `(0, 0, z₀)` for all `N ≥ 3`, `a > 0`, `I ≠ 0`, `B₀ ≠ 0`, `μ > 0`, `coeff > 0`.

## Source correspondence

Corresponds to Section 7 (`mainclean.tex:562-576`) of `arXiv:2208.03001v1`.

## Formalization Notes

None in the waveguide claims.
-/

public section

namespace Papers.arxiv_2208_03001

open Complex InnerProductSpace
open scoped Topology

section WaveguideComplex

/-- Closed-form complex holomorphic Biot-Savart function
`z ↦ i * I * N * z ^ (N - 1) / (a ^ N - z ^ N)` for the `N`-wire waveguide. -/
noncomputable def waveguideHolo (N : ℕ) (a I : ℝ) (z : ℂ) : ℂ :=
  Complex.I * (I : ℂ) * (N : ℂ) * z ^ (N - 1) / ((a : ℂ) ^ N - z ^ N)

theorem waveguideHolo_def (N : ℕ) (a I : ℝ) (z : ℂ) :
    waveguideHolo N a I z =
      Complex.I * (I : ℂ) * (N : ℂ) * z ^ (N - 1) / ((a : ℂ) ^ N - z ^ N) := by rfl

/-- Complex derivative of `waveguideHolo N a I` for `N ≥ 2`. -/
noncomputable def waveguideHoloDeriv (N : ℕ) (a I : ℝ) (z : ℂ) : ℂ :=
  Complex.I * (I : ℂ) * (N : ℂ) * z ^ (N - 2) *
    (((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + z ^ N) / ((a : ℂ) ^ N - z ^ N) ^ 2

theorem waveguideHoloDeriv_def (N : ℕ) (a I : ℝ) (z : ℂ) :
    waveguideHoloDeriv N a I z =
      Complex.I * (I : ℂ) * (N : ℂ) * z ^ (N - 2) *
        (((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + z ^ N) / ((a : ℂ) ^ N - z ^ N) ^ 2 := by rfl

private lemma sub_pow_eq_mul_geom {w z : ℂ} :
    ∀ n : ℕ, 1 ≤ n →
      (w - z) * (∑ m ∈ Finset.range n, z ^ m * w ^ (n - 1 - m)) = w ^ n - z ^ n
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    rw [Finset.sum_range_succ']
    have ih := sub_pow_eq_mul_geom (w := w) (z := z) (n + 1) (by omega)
    have hterm : ∑ m ∈ Finset.range (n + 1), z ^ (m + 1) * w ^ (n + 2 - 1 - (m + 1)) =
        z * ∑ m ∈ Finset.range (n + 1), z ^ m * w ^ (n + 1 - 1 - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show n + 2 - 1 - (m + 1) = n + 1 - 1 - m by omega, pow_succ']; ring
    simp only [pow_zero, one_mul, tsub_zero]
    rw [hterm, mul_add, ← mul_assoc]
    calc (w - z) * z * ∑ m ∈ Finset.range (n + 1), z ^ m * w ^ (n + 1 - 1 - m) +
          (w - z) * w ^ (n + 2 - 1)
        = z * ((w - z) * ∑ m ∈ Finset.range (n + 1), z ^ m * w ^ (n + 1 - 1 - m)) +
            (w - z) * w ^ (n + 1) := by
          rw [show n + 2 - 1 = n + 1 by omega]; ring
      _ = z * (w ^ (n + 1) - z ^ (n + 1)) + (w - z) * w ^ (n + 1) := by rw [ih]
      _ = w ^ (n + 2) - z ^ (n + 2) := by ring

private lemma root_of_unity_geom_sum_zero {N r : ℕ} (hr0 : 0 < r) (hrN : r < N) :
    ∑ k : Fin N, (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ r) ^ (k : ℕ) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζr_eq : ζ ^ r = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ)) := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζr_ne : ζ ^ r ≠ 1 := by
    rw [hζr_eq, Ne, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have hpi : 2 * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hrat : (r : ℂ) / (N : ℂ) = (n : ℂ) := by
      have h1 : 2 * Real.pi * Complex.I * ((r : ℂ) / (N : ℂ)) =
          2 * Real.pi * Complex.I * (n : ℂ) := by linear_combination hn
      exact mul_left_cancel₀ hpi h1
    have hmul : (r : ℤ) = n * (N : ℤ) := by
      have hc : (r : ℂ) = (n : ℂ) * (N : ℂ) := (div_eq_iff hN_ne).mp hrat
      exact_mod_cast hc
    have h0 : 0 < n * (N : ℤ) := by linarith
    have hn1 : 1 ≤ n := by
      by_contra hn0; push Not at hn0
      have hle : n * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
      omega
    have hge : (N : ℤ) ≤ n * (N : ℤ) := by nlinarith
    omega
  have hζN : ζ ^ N = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hN_ne, Complex.exp_two_pi_mul_I]
  have hζr_pow : (ζ ^ r) ^ N = 1 := by
    calc (ζ ^ r) ^ N = (ζ ^ N) ^ r := by rw [← pow_mul, mul_comm r N, pow_mul]
      _ = 1 ^ r := by rw [hζN]
      _ = 1 := one_pow r
  have hsum : ∑ k : Fin N, (ζ ^ r) ^ (k : ℕ) = ∑ k ∈ Finset.range N, (ζ ^ r) ^ k := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rfl
    · simp only [Finset.mem_range] at *; omega
  have hgeom := geom_sum_mul (ζ ^ r) N
  rw [hζr_pow, sub_self, mul_eq_zero] at hgeom
  rcases hgeom with hs | hsub
  · rw [hsum, hs]
  · exact absurd (sub_eq_zero.mp hsub) hζr_ne

/-- Closed-form complex Biot-Savart identity for `N` wires on a circle of radius `a` (`N ≥ 1`,
away from the wire positions `z ^ N ≠ (a : ℂ) ^ N`):
`b₁ 0 - i b₁ 1 = i * I * N * z ^ (N - 1) / ((a : ℂ) ^ N - z ^ N)`. -/
theorem waveguideField_complex_eq {N : ℕ} (hN : 1 ≤ N) (a I B₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hz : (e2ToComplex !₂[x 0, x 1]) ^ N ≠ (a : ℂ) ^ N) :
    (waveguideField N a I B₀ x 0 : ℂ) - Complex.I * (waveguideField N a I B₀ x 1 : ℂ) =
      waveguideHolo N a I (e2ToComplex !₂[x 0, x 1]) := by
  set z : ℂ := e2ToComplex !₂[x 0, x 1]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζN : ζ ^ N = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hN_ne, Complex.exp_two_pi_mul_I]
  have hwk_eq (k : Fin N) :
      ((a * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) +
        Complex.I * ((a * Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) =
      (a : ℂ) * ζ ^ (k : ℕ) := by
    have hθ : ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
        (k : ℕ) * (2 * Real.pi * Complex.I / (N : ℂ)) := by
      push_cast; ring
    have hexp := Complex.exp_ofReal_mul_I (2 * Real.pi * (k : ℝ) / (N : ℝ))
    dsimp only [ζ]; rw [← Complex.exp_nat_mul, ← hθ, hexp]; push_cast; ring
  have hwk_pow (k : Fin N) : ((a : ℂ) * ζ ^ (k : ℕ)) ^ N = (a : ℂ) ^ N := by
    rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) N, pow_mul, hζN, one_pow, mul_one]
  have hp_ne (k : Fin N) : !₂[x 0, x 1] ≠
      !₂[a * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)),
         a * Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))] := by
    intro h0
    have hcz := congrArg e2ToComplex h0
    simp only [e2ToComplex_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hcz
    have hcz' : z = ((a * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) +
        Complex.I * ((a * Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
      simpa [z, e2ToComplex_apply] using hcz
    rw [hwk_eq k] at hcz'
    have hp := congrArg (· ^ N) hcz'
    rw [hwk_pow k] at hp
    exact hz hp
  have hwg0 : waveguideField N a I B₀ x 0 = ∑ k : Fin N,
      singleWireField (a * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)))
        (a * Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) I !₂[x 0, x 1] 0 := by
    rw [waveguideField_def]; simp [WithLp.ofLp_sum]
  have hwg1 : waveguideField N a I B₀ x 1 = ∑ k : Fin N,
      singleWireField (a * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)))
        (a * Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) I !₂[x 0, x 1] 1 := by
    rw [waveguideField_def]; simp [WithLp.ofLp_sum]
  rw [hwg0, hwg1, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm (k : Fin N) :
      (singleWireField (a * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)))
          (a * Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) I !₂[x 0, x 1] 0 : ℂ) -
        Complex.I * (singleWireField (a * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)))
          (a * Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) I !₂[x 0, x 1] 1 : ℂ) =
      Complex.I * (I : ℂ) / ((a : ℂ) * ζ ^ (k : ℕ) - z) := by
    rw [singleWireField_complex_eq _ _ I (hp_ne k), hwk_eq k]
  simp_rw [hterm, div_eq_mul_inv, ← Finset.mul_sum]
  have hden_ne : (a : ℂ) ^ N - z ^ N ≠ 0 := sub_ne_zero.mpr hz.symm
  have hsum_inv : ∑ k : Fin N, ((a : ℂ) * ζ ^ (k : ℕ) - z)⁻¹ =
      (N : ℂ) * z ^ (N - 1) / ((a : ℂ) ^ N - z ^ N) := by
    have hsplit (k : Fin N) : ((a : ℂ) * ζ ^ (k : ℕ) - z)⁻¹ =
        (∑ m ∈ Finset.range N, z ^ m * ((a : ℂ) * ζ ^ (k : ℕ)) ^ (N - 1 - m)) /
          ((a : ℂ) ^ N - z ^ N) := by
      have hwk_sub : (a : ℂ) * ζ ^ (k : ℕ) - z ≠ 0 := by
        intro h0; exact hz (by rw [← sub_eq_zero.mp h0, hwk_pow k])
      have hgeo := sub_pow_eq_mul_geom N hN (w := (a : ℂ) * ζ ^ (k : ℕ)) (z := z)
      rw [hwk_pow k] at hgeo
      rw [eq_div_iff hden_ne, ← hgeo, ← mul_assoc, inv_mul_cancel₀ hwk_sub, one_mul]
    simp_rw [hsplit, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∑ m ∈ Finset.range N, ∑ k : Fin N, z ^ m * ((a : ℂ) * ζ ^ (k : ℕ)) ^ (N - 1 - m) =
        (N : ℂ) * z ^ (N - 1) := by
      have hrew (m : ℕ) : (∑ k : Fin N, z ^ m * ((a : ℂ) * ζ ^ (k : ℕ)) ^ (N - 1 - m)) =
          z ^ m * (a : ℂ) ^ (N - 1 - m) *
            ∑ k : Fin N, (ζ ^ (N - 1 - m)) ^ (k : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) (N - 1 - m), pow_mul]; ring
      simp_rw [hrew]
      have hrange : Finset.range N = insert (N - 1) (Finset.range (N - 1)) := by
        have h := Finset.range_add_one (n := N - 1)
        rwa [Nat.sub_add_cancel hN] at h
      rw [hrange, Finset.sum_insert Finset.notMem_range_self]
      have hrest : ∑ m ∈ Finset.range (N - 1),
          z ^ m * (a : ℂ) ^ (N - 1 - m) * ∑ k : Fin N, (ζ ^ (N - 1 - m)) ^ (k : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [root_of_unity_geom_sum_zero (by omega) (by omega), mul_zero]
      rw [hrest, add_zero, Nat.sub_self, pow_zero, mul_one]
      simp [mul_comm]
    rw [hinner]
  rw [hsum_inv, waveguideHolo_def]; ring

private lemma hasDerivAt_waveguideHolo {N : ℕ} (hN : 2 ≤ N) (a I : ℝ) {z : ℂ}
    (hz : z ^ N ≠ (a : ℂ) ^ N) :
    HasDerivAt (waveguideHolo N a I) (waveguideHoloDeriv N a I z) z := by
  have hden_ne : (a : ℂ) ^ N - z ^ N ≠ 0 := sub_ne_zero.mpr hz.symm
  have hnum : HasDerivAt (fun w : ℂ ↦ Complex.I * (I : ℂ) * (N : ℂ) * w ^ (N - 1))
      (Complex.I * (I : ℂ) * (N : ℂ) * (((N - 1 : ℕ) : ℂ) * z ^ (N - 2))) z := by
    have hp := (hasDerivAt_pow (N - 1) z).const_mul (Complex.I * (I : ℂ) * (N : ℂ))
    refine hp.congr_deriv ?_
    rw [show N - 1 - 1 = N - 2 by omega]
  have hden : HasDerivAt (fun w : ℂ ↦ (a : ℂ) ^ N - w ^ N) (-((N : ℂ) * z ^ (N - 1))) z :=
    (hasDerivAt_pow N z).const_sub ((a : ℂ) ^ N)
  have hfun : waveguideHolo N a I = fun w ↦
      (Complex.I * (I : ℂ) * (N : ℂ) * w ^ (N - 1)) / ((a : ℂ) ^ N - w ^ N) :=
    funext (waveguideHolo_def N a I)
  rw [hfun]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  rw [waveguideHoloDeriv_def]
  have hpowN : z ^ (N - 1) * z ^ (N - 1) = z ^ (N - 2) * z ^ N := by
    calc z ^ (N - 1) * z ^ (N - 1) = z ^ (2 * (N - 1)) := by rw [← pow_add]; congr 1; omega
      _ = z ^ (N - 2 + N) := by congr 1; omega
      _ = z ^ (N - 2) * z ^ N := pow_add z (N - 2) N
  have hcast : ((N - 1 : ℕ) : ℂ) + 1 = (N : ℂ) := by
    exact_mod_cast (by omega : (N - 1) + 1 = N)
  rw [eq_div_iff (pow_ne_zero 2 hden_ne), div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne)]
  calc Complex.I * (I : ℂ) * (N : ℂ) * (((N - 1 : ℕ) : ℂ) * z ^ (N - 2)) *
          ((a : ℂ) ^ N - z ^ N) -
        Complex.I * (I : ℂ) * (N : ℂ) * z ^ (N - 1) * -((N : ℂ) * z ^ (N - 1))
      = Complex.I * (I : ℂ) * (N : ℂ) * (((N - 1 : ℕ) : ℂ) * z ^ (N - 2)) *
          ((a : ℂ) ^ N - z ^ N) +
        Complex.I * (I : ℂ) * (N : ℂ) ^ 2 * (z ^ (N - 1) * z ^ (N - 1)) := by ring
    _ = Complex.I * (I : ℂ) * (N : ℂ) * (((N - 1 : ℕ) : ℂ) * z ^ (N - 2)) *
          ((a : ℂ) ^ N - z ^ N) +
        Complex.I * (I : ℂ) * (N : ℂ) ^ 2 * (z ^ (N - 2) * z ^ N) := by rw [hpowN]
    _ = Complex.I * (I : ℂ) * (N : ℂ) * z ^ (N - 2) *
          (((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + (-(N - 1 : ℕ) + (N : ℂ)) * z ^ N) := by ring
    _ = Complex.I * (I : ℂ) * (N : ℂ) * z ^ (N - 2) *
          (((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + z ^ N) := by
          have h1 : -((N - 1 : ℕ) : ℂ) + (N : ℂ) = 1 := by rw [← hcast]; ring
          rw [h1, one_mul]

private lemma analyticAt_waveguideHolo {N : ℕ} (a I : ℝ) {z : ℂ}
    (hz : z ^ N ≠ (a : ℂ) ^ N) : AnalyticAt ℂ (waveguideHolo N a I) z := by
  have hden_ne : (a : ℂ) ^ N - z ^ N ≠ 0 := sub_ne_zero.mpr hz.symm
  have hfun : waveguideHolo N a I = fun w ↦
      (Complex.I * (I : ℂ) * (N : ℂ) * w ^ (N - 1)) / ((a : ℂ) ^ N - w ^ N) :=
    funext (waveguideHolo_def N a I)
  rw [hfun]
  exact (analyticAt_const.mul (analyticAt_id.pow (N - 1))).div
    (analyticAt_const.sub (analyticAt_id.pow N)) hden_ne

private lemma waveguideField_eventuallyEq_holo {N : ℕ} (hN : 1 ≤ N) (a I B₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hz : (e2ToComplex !₂[x 0, x 1]) ^ N ≠ (a : ℂ) ^ N) :
    waveguideField N a I B₀ =ᶠ[𝓝 x]
      fun y ↦ lift2To3CLM (complexToConjVecCLM
        (waveguideHolo N a I (e2ToComplex (proj01CLM y)))) + !₂[0, 0, B₀] := by
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦
      (e2ToComplex !₂[y 0, y 1]) ^ N := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (e2ToComplex !₂[y 0, y 1]) ^ N) =
        fun y ↦ (e2ToComplex (proj01CLM y)) ^ N := funext fun y ↦ by simp [proj01CLM_apply]
    rw [hfn]
    exact (e2ToComplex.continuous.comp proj01CLM.continuous).pow N
  have hev_nz : ∀ᶠ y in 𝓝 x, (e2ToComplex !₂[y 0, y 1]) ^ N ≠ (a : ℂ) ^ N :=
    hcont.continuousAt.eventually_ne hz
  filter_upwards [hev_nz] with y hy
  have hcomp : (waveguideField N a I B₀ y 0 : ℂ) -
      Complex.I * (waveguideField N a I B₀ y 1 : ℂ) =
      waveguideHolo N a I (e2ToComplex (proj01CLM y)) := by
    simpa [proj01CLM_apply] using waveguideField_complex_eq hN a I B₀ hy
  ext k; fin_cases k
  · have hre := congrArg Complex.re hcomp; simpa using hre
  · have him := congrArg Complex.im hcomp
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_mul, zero_add, zero_sub] at him
    change waveguideField N a I B₀ y 1 =
      (lift2To3CLM (complexToConjVecCLM (waveguideHolo N a I (e2ToComplex (proj01CLM y)))) +
        !₂[0, 0, B₀]) 1
    simp only [PiLp.add_apply, lift2To3CLM_apply, complexToConjVecCLM_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, add_zero]
    linarith [him]
  · simp [waveguideField_def]

/-- Harmonicity and divergence-freeness of `waveguideField N a I B₀` at any point away from
the `N` wires (`z ^ N ≠ (a : ℂ) ^ N`). -/
theorem waveguideField_harmonicAt {N : ℕ} (hN : 1 ≤ N) (a I B₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hz : (e2ToComplex !₂[x 0, x 1]) ^ N ≠ (a : ℂ) ^ N) :
    HarmonicAt (waveguideField N a I B₀) x ∧
    (∑ i : Fin 3, partialDeriv i (waveguideField N a I B₀) x i = 0) := by
  have han := analyticAt_waveguideHolo a I hz
  refine ⟨?_, ?_⟩
  · have hharm2 : HarmonicAt
        (fun p ↦ !₂[(waveguideHolo N a I (e2ToComplex p)).re,
          -(waveguideHolo N a I (e2ToComplex p)).im]) (proj01CLM x) := by
      simpa using harmonicAt_conj_of_analyticAt han
    have heq : (fun y ↦ lift2To3CLM (complexToConjVecCLM
        (waveguideHolo N a I (e2ToComplex (proj01CLM y)))) + !₂[0, 0, B₀]) =
        ((lift2To3CLM ∘ fun y ↦ !₂[(waveguideHolo N a I (e2ToComplex (proj01CLM y))).re,
          -(waveguideHolo N a I (e2ToComplex (proj01CLM y))).im]) + fun _ ↦ !₂[0, 0, B₀]) := by
      ext y k; simp
    have hharm3 : HarmonicAt (fun y ↦ lift2To3CLM (complexToConjVecCLM
        (waveguideHolo N a I (e2ToComplex (proj01CLM y)))) + !₂[0, 0, B₀]) x := by
      rw [heq]
      exact ((harmonicAt_comp_proj01 hharm2).comp_CLM lift2To3CLM).add (harmonicAt_const _)
    exact (harmonicAt_congr_nhds (waveguideField_eventuallyEq_holo hN a I B₀ hz)).2 hharm3
  · have hd_holo := han.differentiableAt.hasDerivAt
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := e2ToComplex.toContinuousLinearEquiv
    have hd_holo' : HasDerivAt (waveguideHolo N a I)
        (deriv (waveguideHolo N a I) (e2ToComplex !₂[x 0, x 1])) (L (proj01CLM x)) := by
      simpa [L, proj01CLM_apply] using hd_holo
    have hinner := (hd_holo'.hasFDerivAt.restrictScalars ℝ).comp x
      (L.hasFDerivAt.comp x proj01CLM.hasFDerivAt)
    have hfderiv := (lift2To3CLM.hasFDerivAt.comp x
      (complexToConjVecCLM.hasFDerivAt.comp x hinner)).add_const (!₂[(0 : ℝ), 0, B₀])
    have hfd_w := (hfderiv.congr_of_eventuallyEq
      (waveguideField_eventuallyEq_holo hN a I B₀ hz)).fderiv
    have hpd (k : Fin 3) : partialDeriv k (waveguideField N a I B₀) x =
        if k = 0 then
          !₂[(deriv (waveguideHolo N a I) (e2ToComplex !₂[x 0, x 1])).re,
             -(deriv (waveguideHolo N a I) (e2ToComplex !₂[x 0, x 1])).im, 0]
        else if k = 1 then
          !₂[-(deriv (waveguideHolo N a I) (e2ToComplex !₂[x 0, x 1])).im,
             -(deriv (waveguideHolo N a I) (e2ToComplex !₂[x 0, x 1])).re, 0]
        else 0 := by
      rw [partialDeriv_def, hfd_w]
      fin_cases k <;> simp [L]
    rw [Fin.sum_univ_three, hpd 0, hpd 1, hpd 2]
    simp

/-- **Section 7 Waveguide Harmonicity and Divergence-Freeness (`mainclean.tex:562-576`)**:
Inside the wire circle `Ω = {x | x 0 ^ 2 + x 1 ^ 2 < a ^ 2}` (`a > 0`, `N ≥ 1`),
`waveguideField N a I B₀` is harmonic (`HarmonicOnNhd`) and divergence-free. -/
theorem waveguideField_harmonicOnNhd {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) (I B₀ : ℝ) :
    HarmonicOnNhd (waveguideField N a I B₀)
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < a ^ 2} ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 < a ^ 2 →
      ∑ i : Fin 3, partialDeriv i (waveguideField N a I B₀) x i = 0) := by
  have hz_ne (x : EuclideanSpace ℝ (Fin 3)) (hx : x 0 ^ 2 + x 1 ^ 2 < a ^ 2) :
      (e2ToComplex !₂[x 0, x 1]) ^ N ≠ (a : ℂ) ^ N := by
    intro hpow
    have hn : ‖e2ToComplex !₂[x 0, x 1]‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [e2ToComplex.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hlt : ‖e2ToComplex !₂[x 0, x 1]‖ < a := by
      nlinarith [norm_nonneg (e2ToComplex !₂[x 0, x 1])]
    have hnp := congrArg norm hpow
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le] at hnp
    linarith [pow_lt_pow_left₀ hlt (norm_nonneg (e2ToComplex !₂[x 0, x 1])) (Nat.ne_of_gt hN)]
  exact ⟨fun x hx ↦ (waveguideField_harmonicAt hN a I B₀ (hz_ne x hx)).1,
    fun x hx ↦ (waveguideField_harmonicAt hN a I B₀ (hz_ne x hx)).2⟩

/-- **Section 7 Wing's Theorem forbids trapping in `V_dyn` for the waveguide
(`mainclean.tex:575`)**: Because `waveguideField N a I B₀` is harmonic inside `r < a`,
`V_dyn = -μ ‖B‖` cannot have a strict local minimum anywhere inside the waveguide interior. -/
theorem waveguide_wing_no_strictLocalMin {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) (I B₀ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 ^ 2 + x 1 ^ 2 < a ^ 2) :
    ¬ (∀ᶠ y in 𝓝[≠] x,
      dynPotential μ (waveguideField N a I B₀) x < dynPotential μ (waveguideField N a I B₀) y) :=
  wing_no_strictLocalMin hμ (waveguideField_harmonicOnNhd hN ha I B₀).1 hx

end WaveguideComplex

/-! ### 4. Two-Sided Bounds and Strict 2D Transverse Confinement -/

section WaveguideConfinement

/-- Explicit squared norm of `waveguideField N a I B₀ x` away from the wires:
`‖B x‖² = B₀² + ‖waveguideHolo N a I z‖²`. -/
theorem waveguideField_norm_sq {N : ℕ} (hN : 1 ≤ N) (a I B₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hz : (e2ToComplex !₂[x 0, x 1]) ^ N ≠ (a : ℂ) ^ N) :
    ‖waveguideField N a I B₀ x‖ ^ 2 =
      B₀ ^ 2 + ‖waveguideHolo N a I (e2ToComplex !₂[x 0, x 1])‖ ^ 2 := by
  have hcomp := waveguideField_complex_eq hN a I B₀ hz
  have h2 : ‖waveguideHolo N a I (e2ToComplex !₂[x 0, x 1])‖ ^ 2 =
      waveguideField N a I B₀ x 0 ^ 2 + waveguideField N a I B₀ x 1 ^ 2 := by
    rw [← hcomp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
    ring
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h2]
  have hx2 : waveguideField N a I B₀ x 2 = B₀ := by simp [waveguideField_def]
  rw [hx2]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Two-sided analytic bounds for `geomScalarPotentialBloch` of the `N`-wire waveguide away
from the wires (`N ≥ 2`, `B₀ ≠ 0`, `coeff ≥ 0`). -/
theorem waveguide_vgeom_bounds {N : ℕ} (hN : 2 ≤ N) (a I : ℝ)
    {B₀ : ℝ} (hB₀ : B₀ ≠ 0) {coeff : ℝ} (hcoeff : 0 ≤ coeff) {x : EuclideanSpace ℝ (Fin 3)}
    (hz : (e2ToComplex !₂[x 0, x 1]) ^ N ≠ (a : ℂ) ^ N) :
    let B := waveguideField N a I B₀
    let z := e2ToComplex !₂[x 0, x 1]
    (coeff / 2) * (B₀ ^ 2 / ‖B x‖ ^ 4) * ‖waveguideHoloDeriv N a I z‖ ^ 2 ≤
        geomScalarPotentialBloch coeff B x ∧
      geomScalarPotentialBloch coeff B x ≤
        (coeff / 2) * ‖waveguideHoloDeriv N a I z‖ ^ 2 / ‖B x‖ ^ 2 := by
  intro B z
  have hBx : B x ≠ 0 := fun h0 ↦
    hB₀ (by simpa [B, waveguideField_def] using congrFun (congrArg WithLp.ofLp h0) 2)
  have hnorm_pos : 0 < ‖B x‖ := norm_pos_iff.mpr hBx
  have hhd := hasDerivAt_waveguideHolo hN a I hz
  let f' := waveguideHoloDeriv N a I z
  have hb_near := waveguideField_eventuallyEq_holo (by omega : 1 ≤ N) a I B₀ hz
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := e2ToComplex.toContinuousLinearEquiv
  have hhd' : HasDerivAt (waveguideHolo N a I) f' (L (proj01CLM x)) := by
    simpa [L, proj01CLM_apply, z, f'] using hhd
  have hinner := (hhd'.hasFDerivAt.restrictScalars ℝ).comp x
    (L.hasFDerivAt.comp x proj01CLM.hasFDerivAt)
  have hfderiv := (lift2To3CLM.hasFDerivAt.comp x
    (complexToConjVecCLM.hasFDerivAt.comp x hinner)).add_const (!₂[(0 : ℝ), 0, B₀])
  have hB_deriv : DifferentiableAt ℝ B x :=
    (hfderiv.congr_of_eventuallyEq hb_near).differentiableAt
  have hfd_B := (hfderiv.congr_of_eventuallyEq hb_near).fderiv
  have hpd_B0 : partialDeriv 0 B x = !₂[f'.re, -f'.im, 0] := by
    rw [partialDeriv_def, hfd_B]; simp [L]
  have hpd_B1 : partialDeriv 1 B x = !₂[-f'.im, -f'.re, 0] := by
    rw [partialDeriv_def, hfd_B]; simp [L]
  have hpd_B2 : partialDeriv 2 B x = 0 := by
    rw [partialDeriv_def, hfd_B]; simp [L]
  have hf'_sq_eq : ‖f'‖ ^ 2 = f'.re ^ 2 + f'.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hf'0_sq : ‖partialDeriv 0 B x‖ ^ 2 = ‖f'‖ ^ 2 := by
    rw [hpd_B0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [hf'_sq_eq]
  have hf'1_sq : ‖partialDeriv 1 B x‖ ^ 2 = ‖f'‖ ^ 2 := by
    rw [hpd_B1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [hf'_sq_eq]; ring
  have hcs_b (i : Fin 2) :
      B₀ ^ 2 * ‖partialDeriv i.castSucc B x‖ ^ 2 ≤
        ‖partialDeriv i.castSucc B x‖ ^ 2 * ‖B x‖ ^ 2 -
          ⟪B x, partialDeriv i.castSucc B x⟫_ℝ ^ 2 := by
    let b1 : EuclideanSpace ℝ (Fin 2) := !₂[B x 0, B x 1]
    let db : EuclideanSpace ℝ (Fin 2) := !₂[partialDeriv i.castSucc B x 0,
      partialDeriv i.castSucc B x 1]
    have hBx2 : B x 2 = B₀ := by simp [B, waveguideField_def]
    have hdb2 : partialDeriv i.castSucc B x 2 = 0 := by
      fin_cases i
      · simp [hpd_B0]
      · simp [hpd_B1]
    have hB_sq : ‖B x‖ ^ 2 = ‖b1‖ ^ 2 + B₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp [b1, hBx2]
    have hdB_sq : ‖partialDeriv i.castSucc B x‖ ^ 2 = ‖db‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp [db, hdb2]
    have hin : ⟪B x, partialDeriv i.castSucc B x⟫_ℝ = ⟪b1, db⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [b1, db, hdb2]
    have hcs2 : ⟪b1, db⟫_ℝ ^ 2 ≤ ‖b1‖ ^ 2 * ‖db‖ ^ 2 := by
      have h := abs_real_inner_le_norm b1 db
      have hsq : ⟪b1, db⟫_ℝ ^ 2 ≤ (‖b1‖ * ‖db‖) ^ 2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
      linarith [show (‖b1‖ * ‖db‖) ^ 2 = ‖b1‖ ^ 2 * ‖db‖ ^ 2 by ring]
    rw [hB_sq, hdB_sq, hin]
    linarith
  have hsum_ge :
      (2 * B₀ ^ 2 / ‖B x‖ ^ 4) * ‖f'‖ ^ 2 ≤
        ∑ i : Fin 3, ‖partialDeriv i (fun y ↦ unitVec (B y)) x‖ ^ 2 := by
    rw [Fin.sum_univ_three, norm_sq_partialDeriv_unitVec hB_deriv hBx 0,
      norm_sq_partialDeriv_unitVec hB_deriv hBx 1, norm_sq_partialDeriv_unitVec hB_deriv hBx 2,
      hpd_B2]
    simp only [norm_zero, zero_pow two_ne_zero, zero_mul, inner_zero_right, sub_self, zero_div,
      add_zero]
    have h0 := div_le_div_of_nonneg_right (hcs_b 0) (by positivity : 0 ≤ ‖B x‖ ^ 4)
    have h1 := div_le_div_of_nonneg_right (hcs_b 1) (by positivity : 0 ≤ ‖B x‖ ^ 4)
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
    have h0' : B₀ ^ 2 * ‖f'‖ ^ 2 / ‖B x‖ ^ 4 ≤
        (‖partialDeriv 0 B x‖ ^ 2 * ‖B x‖ ^ 2 - ⟪B x, partialDeriv 0 B x⟫_ℝ ^ 2) /
          ‖B x‖ ^ 4 := by
      rw [← hf'0_sq]; exact h0
    have h1' : B₀ ^ 2 * ‖f'‖ ^ 2 / ‖B x‖ ^ 4 ≤
        (‖partialDeriv 1 B x‖ ^ 2 * ‖B x‖ ^ 2 - ⟪B x, partialDeriv 1 B x⟫_ℝ ^ 2) /
          ‖B x‖ ^ 4 := by
      rw [← hf'1_sq]; exact h1
    calc (2 * B₀ ^ 2 / ‖B x‖ ^ 4) * ‖f'‖ ^ 2
        = B₀ ^ 2 * ‖f'‖ ^ 2 / ‖B x‖ ^ 4 + B₀ ^ 2 * ‖f'‖ ^ 2 / ‖B x‖ ^ 4 := by ring
      _ ≤ _ := add_le_add h0' h1'
  have hsum_le :
      ∑ i : Fin 3, ‖partialDeriv i (fun y ↦ unitVec (B y)) x‖ ^ 2 ≤
        2 * ‖f'‖ ^ 2 / ‖B x‖ ^ 2 := by
    rw [Fin.sum_univ_three, norm_sq_partialDeriv_unitVec hB_deriv hBx 0,
      norm_sq_partialDeriv_unitVec hB_deriv hBx 1, norm_sq_partialDeriv_unitVec hB_deriv hBx 2,
      hpd_B2]
    simp only [norm_zero, zero_pow two_ne_zero, zero_mul, inner_zero_right, sub_self, zero_div,
      add_zero]
    have h0 : (‖partialDeriv 0 B x‖ ^ 2 * ‖B x‖ ^ 2 - ⟪B x, partialDeriv 0 B x⟫_ℝ ^ 2) /
          ‖B x‖ ^ 4 ≤ ‖f'‖ ^ 2 / ‖B x‖ ^ 2 := by
      have hnum : ‖partialDeriv 0 B x‖ ^ 2 * ‖B x‖ ^ 2 - ⟪B x, partialDeriv 0 B x⟫_ℝ ^ 2 ≤
          ‖f'‖ ^ 2 * ‖B x‖ ^ 2 := by
        rw [hf'0_sq]; linarith [sq_nonneg ⟪B x, partialDeriv 0 B x⟫_ℝ]
      calc (‖partialDeriv 0 B x‖ ^ 2 * ‖B x‖ ^ 2 - ⟪B x, partialDeriv 0 B x⟫_ℝ ^ 2) / ‖B x‖ ^ 4
          ≤ (‖f'‖ ^ 2 * ‖B x‖ ^ 2) / ‖B x‖ ^ 4 := div_le_div_of_nonneg_right hnum (by positivity)
        _ = ‖f'‖ ^ 2 / ‖B x‖ ^ 2 := by field_simp [hnorm_pos.ne']
    have h1 : (‖partialDeriv 1 B x‖ ^ 2 * ‖B x‖ ^ 2 - ⟪B x, partialDeriv 1 B x⟫_ℝ ^ 2) /
          ‖B x‖ ^ 4 ≤ ‖f'‖ ^ 2 / ‖B x‖ ^ 2 := by
      have hnum : ‖partialDeriv 1 B x‖ ^ 2 * ‖B x‖ ^ 2 - ⟪B x, partialDeriv 1 B x⟫_ℝ ^ 2 ≤
          ‖f'‖ ^ 2 * ‖B x‖ ^ 2 := by
        rw [hf'1_sq]; linarith [sq_nonneg ⟪B x, partialDeriv 1 B x⟫_ℝ]
      calc (‖partialDeriv 1 B x‖ ^ 2 * ‖B x‖ ^ 2 - ⟪B x, partialDeriv 1 B x⟫_ℝ ^ 2) / ‖B x‖ ^ 4
          ≤ (‖f'‖ ^ 2 * ‖B x‖ ^ 2) / ‖B x‖ ^ 4 := div_le_div_of_nonneg_right hnum (by positivity)
        _ = ‖f'‖ ^ 2 / ‖B x‖ ^ 2 := by field_simp [hnorm_pos.ne']
    calc _ ≤ ‖f'‖ ^ 2 / ‖B x‖ ^ 2 + ‖f'‖ ^ 2 / ‖B x‖ ^ 2 := add_le_add h0 h1
      _ = 2 * ‖f'‖ ^ 2 / ‖B x‖ ^ 2 := by ring
  rw [geomScalarPotentialBloch_def]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ coeff / 4)
    calc (coeff / 2) * (B₀ ^ 2 / ‖B x‖ ^ 4) * ‖f'‖ ^ 2
        = (coeff / 4) * ((2 * B₀ ^ 2 / ‖B x‖ ^ 4) * ‖f'‖ ^ 2) := by ring
      _ ≤ (coeff / 4) * ∑ i : Fin 3, ‖partialDeriv i (fun y ↦ unitVec (B y)) x‖ ^ 2 := hmul
  · have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ coeff / 4)
    calc (coeff / 4) * ∑ i : Fin 3, ‖partialDeriv i (fun y ↦ unitVec (B y)) x‖ ^ 2
        ≤ (coeff / 4) * (2 * ‖f'‖ ^ 2 / ‖B x‖ ^ 2) := hmul
      _ = (coeff / 2) * ‖f'‖ ^ 2 / ‖B x‖ ^ 2 := by ring

/-- Value of total potential `V_dyn + V_geom` on the waveguide axis `(0, 0, z₀)` for `N ≥ 3`. -/
theorem waveguide_axis_potential {N : ℕ} (hN : 3 ≤ N) {a : ℝ} (ha : 0 < a) (I : ℝ)
    {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (μ coeff z₀ : ℝ) :
    let B := waveguideField N a I B₀
    dynPotential μ B !₂[0, 0, z₀] + geomScalarPotentialBloch coeff B !₂[0, 0, z₀] = -μ * |B₀| := by
  intro B
  have hz0 : e2ToComplex !₂[(!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 0,
      (!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 1] = 0 := by simp
  have hz_pow : (e2ToComplex !₂[(!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 0,
      (!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 1]) ^ N ≠ (a : ℂ) ^ N := by
    rw [hz0, zero_pow (by omega)]
    exact (pow_ne_zero N (Complex.ofReal_ne_zero.mpr ha.ne')).symm
  have hholo0 : waveguideHolo N a I
      (e2ToComplex !₂[(!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 1]) = 0 := by
    rw [hz0, waveguideHolo_def, zero_pow (by omega)]; simp
  have hderiv0 : waveguideHoloDeriv N a I (e2ToComplex !₂[(!₂[(0 : ℝ), 0, z₀] :
      EuclideanSpace ℝ (Fin 3)) 0, (!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 1]) = 0 := by
    rw [hz0, waveguideHoloDeriv_def, zero_pow (by omega)]; simp
  have hBnorm : ‖B !₂[0, 0, z₀]‖ = |B₀| := by
    have hsq := waveguideField_norm_sq (by omega : 1 ≤ N) a I B₀ hz_pow
    rw [hholo0, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    have heq : ‖B !₂[0, 0, z₀]‖ ^ 2 = |B₀| ^ 2 := by rw [hsq, sq_abs]
    nlinarith [norm_nonneg (B !₂[0, 0, z₀]), abs_nonneg B₀]
  have hvdyn : dynPotential μ B !₂[0, 0, z₀] = -μ * |B₀| := by
    rw [dynPotential_def, hBnorm]
  have hB_ne : B !₂[0, 0, z₀] ≠ 0 := fun h0 ↦
    hB₀ (by simpa [B, waveguideField_def] using congrFun (congrArg WithLp.ofLp h0) 2)
  have hb_near := waveguideField_eventuallyEq_holo (by omega : 1 ≤ N) a I B₀ hz_pow
  have hhd := hasDerivAt_waveguideHolo (by omega : 2 ≤ N) a I hz_pow
  have hhd_zero : HasDerivAt (waveguideHolo N a I) 0
      (e2ToComplex !₂[(!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 1]) := hderiv0 ▸ hhd
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := e2ToComplex.toContinuousLinearEquiv
  have hhd' : HasDerivAt (waveguideHolo N a I) 0 (L (proj01CLM !₂[(0 : ℝ), 0, z₀])) := by
    simpa [L, proj01CLM_apply] using hhd_zero
  have hinner := (hhd'.hasFDerivAt.restrictScalars ℝ).comp !₂[(0 : ℝ), 0, z₀]
    (L.hasFDerivAt.comp !₂[(0 : ℝ), 0, z₀] proj01CLM.hasFDerivAt)
  have hfderiv := (lift2To3CLM.hasFDerivAt.comp !₂[(0 : ℝ), 0, z₀]
    (complexToConjVecCLM.hasFDerivAt.comp !₂[(0 : ℝ), 0, z₀] hinner)).add_const
      (!₂[(0 : ℝ), 0, B₀])
  have hB_deriv : DifferentiableAt ℝ B !₂[0, 0, z₀] :=
    (hfderiv.congr_of_eventuallyEq hb_near).differentiableAt
  have hpd0 : ∀ i : Fin 3, partialDeriv i B !₂[0, 0, z₀] = 0 := fun i ↦ by
    rw [partialDeriv_def, (hfderiv.congr_of_eventuallyEq hb_near).fderiv]
    simp
  have hvgeom : geomScalarPotentialBloch coeff B !₂[0, 0, z₀] = 0 := by
    rw [geomScalarPotentialBloch_def]
    have hsum : ∑ i : Fin 3, ‖partialDeriv i (fun y ↦ unitVec (B y)) !₂[0, 0, z₀]‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [norm_sq_partialDeriv_unitVec hB_deriv hB_ne i, hpd0 i]; simp
    rw [hsum, mul_zero]
  rw [hvdyn, hvgeom, add_zero]

private lemma waveguide_confinement_bounds {N : ℕ} (hN : 3 ≤ N) {a : ℝ} (ha : 0 < a)
    (I : ℝ) {B₀ : ℝ} (hB₀ : B₀ ≠ 0) {μ coeff : ℝ} (hμ : 0 < μ) (hcoeff : 0 ≤ coeff)
    {x : EuclideanSpace ℝ (Fin 3)} (hr_le : ‖e2ToComplex !₂[x 0, x 1]‖ ≤ a / 2) :
    let B := waveguideField N a I B₀;
    let r := ‖e2ToComplex !₂[x 0, x 1]‖;
    let C_b := (I * (N : ℝ)) ^ 2 / ((7 / 8 : ℝ) * a ^ N) ^ 2;
    let M_B := B₀ ^ 2 + C_b * (a / 2) ^ (2 * N - 2);
    let c_dyn := μ * C_b / (2 * |B₀|);
    let c_geom := (coeff / 2) * (B₀ ^ 2 / M_B ^ 2) *
      ((I * (N : ℝ)) ^ 2 * a ^ (2 * N) / ((9 / 8 : ℝ) * a ^ N) ^ 4);
    -μ * |B₀| - dynPotential μ B x ≤ c_dyn * r ^ (2 * N - 2) ∧
      c_geom * r ^ (2 * N - 4) ≤ geomScalarPotentialBloch coeff B x := by
  intro B r C_b M_B c_dyn c_geom
  set z : ℂ := e2ToComplex !₂[x 0, x 1]
  have hr_nn : 0 ≤ r := norm_nonneg z
  have hr_pow_le : r ^ N ≤ a ^ N / 8 := by
    have h1 : r ^ N ≤ (a / 2) ^ N := pow_le_pow_left₀ hr_nn hr_le N
    have h2 : (a / 2) ^ N = a ^ N / (2 : ℝ) ^ N := div_pow a 2 N
    have h3 : (8 : ℝ) ≤ (2 : ℝ) ^ N := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
    have h4 : a ^ N / (2 : ℝ) ^ N ≤ a ^ N / 8 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h3
    linarith
  have hden_lo : (7 / 8 : ℝ) * a ^ N ≤ ‖(a : ℂ) ^ N - z ^ N‖ := by
    have htri : ‖(a : ℂ) ^ N‖ - ‖z ^ N‖ ≤ ‖(a : ℂ) ^ N - z ^ N‖ := norm_sub_norm_le _ _
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le] at htri
    change a ^ N - r ^ N ≤ ‖(a : ℂ) ^ N - z ^ N‖ at htri
    linarith
  have hden_hi : ‖(a : ℂ) ^ N - z ^ N‖ ≤ (9 / 8 : ℝ) * a ^ N := by
    have htri : ‖(a : ℂ) ^ N - z ^ N‖ ≤ ‖(a : ℂ) ^ N‖ + ‖z ^ N‖ := norm_sub_le _ _
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le] at htri
    change ‖(a : ℂ) ^ N - z ^ N‖ ≤ a ^ N + r ^ N at htri
    linarith
  have hz_ne : z ^ N ≠ (a : ℂ) ^ N := by
    intro h0
    have h0' : ‖(a : ℂ) ^ N - z ^ N‖ = 0 := by rw [h0, sub_self, norm_zero]
    linarith [show (0 : ℝ) < (7 / 8 : ℝ) * a ^ N by positivity]
  have hholo_sq : ‖waveguideHolo N a I z‖ ^ 2 ≤ C_b * r ^ (2 * N - 2) := by
    have hnm : ‖waveguideHolo N a I z‖ =
        |I| * (N : ℝ) * r ^ (N - 1) / ‖(a : ℂ) ^ N - z ^ N‖ := by
      rw [waveguideHolo_def, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I,
        one_mul, Complex.norm_real, Complex.norm_natCast]
      rfl
    rw [hnm, div_pow, mul_pow, mul_pow, sq_abs, ← pow_mul, show (N - 1) * 2 = 2 * N - 2 by omega]
    have hden_sq : ((7 / 8 : ℝ) * a ^ N) ^ 2 ≤ ‖(a : ℂ) ^ N - z ^ N‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_lo 2
    have hdiv := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ (I * (N : ℝ)) ^ 2 * r ^ (2 * N - 2)) (by positivity) hden_sq
    calc (I ^ 2 * (N : ℝ) ^ 2 * r ^ (2 * N - 2)) / ‖(a : ℂ) ^ N - z ^ N‖ ^ 2
        = ((I * (N : ℝ)) ^ 2 * r ^ (2 * N - 2)) / ‖(a : ℂ) ^ N - z ^ N‖ ^ 2 := by ring
      _ ≤ ((I * (N : ℝ)) ^ 2 * r ^ (2 * N - 2)) / ((7 / 8 : ℝ) * a ^ N) ^ 2 := hdiv
      _ = C_b * r ^ (2 * N - 2) := by dsimp only [C_b]; ring
  have hB_sq := waveguideField_norm_sq (by omega : 1 ≤ N) a I B₀ hz_ne
  have hB_sq_le : ‖B x‖ ^ 2 ≤ M_B := by
    rw [hB_sq]
    have hrp : r ^ (2 * N - 2) ≤ (a / 2) ^ (2 * N - 2) := pow_le_pow_left₀ hr_nn hr_le _
    have hCb_nn : 0 ≤ C_b := by positivity
    have hmul : C_b * r ^ (2 * N - 2) ≤ C_b * (a / 2) ^ (2 * N - 2) :=
      mul_le_mul_of_nonneg_left hrp hCb_nn
    dsimp only [M_B]; linarith
  have hB_ge : |B₀| ≤ ‖B x‖ := by
    have hsq : |B₀| ^ 2 ≤ ‖B x‖ ^ 2 := by
      rw [hB_sq, sq_abs]; linarith [sq_nonneg ‖waveguideHolo N a I z‖]
    nlinarith [norm_nonneg (B x), abs_nonneg B₀]
  have hvdyn_diff : -μ * |B₀| - dynPotential μ B x ≤ c_dyn * r ^ (2 * N - 2) := by
    rw [dynPotential_def]
    have hdiff_id : (-μ * |B₀| - -μ * ‖B x‖) * (‖B x‖ + |B₀|) =
        μ * (‖B x‖ ^ 2 - |B₀| ^ 2) := by ring
    have hsum_ge : 2 * |B₀| ≤ ‖B x‖ + |B₀| := by linarith
    have hnum_le : ‖B x‖ ^ 2 - |B₀| ^ 2 ≤ C_b * r ^ (2 * N - 2) := by
      rw [hB_sq, sq_abs]; linarith
    have h1 : (-μ * |B₀| - -μ * ‖B x‖) * (2 * |B₀|) ≤ μ * (C_b * r ^ (2 * N - 2)) := by
      calc (-μ * |B₀| - -μ * ‖B x‖) * (2 * |B₀|)
          ≤ (-μ * |B₀| - -μ * ‖B x‖) * (‖B x‖ + |B₀|) :=
            mul_le_mul_of_nonneg_left hsum_ge (by nlinarith)
        _ = μ * (‖B x‖ ^ 2 - |B₀| ^ 2) := hdiff_id
        _ ≤ μ * (C_b * r ^ (2 * N - 2)) := mul_le_mul_of_nonneg_left hnum_le hμ.le
    rw [show c_dyn * r ^ (2 * N - 2) = (μ * (C_b * r ^ (2 * N - 2))) / (2 * |B₀|) by
      dsimp only [c_dyn]; ring]
    exact (le_div_iff₀ (by positivity)).mpr h1
  have hfac_ge : a ^ N ≤ ‖((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + z ^ N‖ := by
    have htri : ‖((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N‖ - ‖z ^ N‖ ≤
        ‖((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + z ^ N‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N) (-z ^ N)
    rw [norm_mul, Complex.norm_natCast, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha.le] at htri
    have hN1 : (2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N - 1)
    have hmul : 2 * a ^ N ≤ ((N - 1 : ℕ) : ℝ) * a ^ N := by nlinarith [pow_pos ha N]
    change ((N - 1 : ℕ) : ℝ) * a ^ N - r ^ N ≤ _ at htri
    linarith
  have hderiv_sq : (I * (N : ℝ)) ^ 2 * a ^ (2 * N) / ((9 / 8 : ℝ) * a ^ N) ^ 4 * r ^ (2 * N - 4) ≤
      ‖waveguideHoloDeriv N a I z‖ ^ 2 := by
    have hnm : ‖waveguideHoloDeriv N a I z‖ =
        |I| * (N : ℝ) * r ^ (N - 2) * ‖((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + z ^ N‖ /
          ‖(a : ℂ) ^ N - z ^ N‖ ^ 2 := by
      rw [waveguideHoloDeriv_def, norm_div, norm_pow, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_natCast]
      rfl
    have hnm_sq : ‖waveguideHoloDeriv N a I z‖ ^ 2 =
        I ^ 2 * (N : ℝ) ^ 2 * r ^ (2 * N - 4) *
          ‖((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + z ^ N‖ ^ 2 / ‖(a : ℂ) ^ N - z ^ N‖ ^ 4 := by
      rw [hnm]
      simp only [div_pow, mul_pow, sq_abs, ← pow_mul, show (N - 2) * 2 = 2 * N - 4 by omega,
        show (2 : ℕ) * 2 = 4 by rfl]
    rw [hnm_sq]
    have hnum_ge : (I * (N : ℝ)) ^ 2 * a ^ (2 * N) * r ^ (2 * N - 4) ≤
        I ^ 2 * (N : ℝ) ^ 2 * r ^ (2 * N - 4) * ‖((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + z ^ N‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hfac_ge 2
      rw [← pow_mul, show N * 2 = 2 * N by ring] at hsq
      have h1 : (I * (N : ℝ)) ^ 2 * a ^ (2 * N) * r ^ (2 * N - 4) =
          I ^ 2 * (N : ℝ) ^ 2 * r ^ (2 * N - 4) * a ^ (2 * N) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hden_le : ‖(a : ℂ) ^ N - z ^ N‖ ^ 4 ≤ ((9 / 8 : ℝ) * a ^ N) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hden_hi 4
    have hden_pos : 0 < ‖(a : ℂ) ^ N - z ^ N‖ ^ 4 := by
      have hp : 0 < ‖(a : ℂ) ^ N - z ^ N‖ := by
        linarith [show (0 : ℝ) < (7 / 8 : ℝ) * a ^ N by positivity]
      positivity
    calc (I * (N : ℝ)) ^ 2 * a ^ (2 * N) / ((9 / 8 : ℝ) * a ^ N) ^ 4 * r ^ (2 * N - 4)
        = ((I * (N : ℝ)) ^ 2 * a ^ (2 * N) * r ^ (2 * N - 4)) / ((9 / 8 : ℝ) * a ^ N) ^ 4 := by ring
      _ ≤ (I ^ 2 * (N : ℝ) ^ 2 * r ^ (2 * N - 4) *
            ‖((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + z ^ N‖ ^ 2) / ((9 / 8 : ℝ) * a ^ N) ^ 4 :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ (I ^ 2 * (N : ℝ) ^ 2 * r ^ (2 * N - 4) *
            ‖((N - 1 : ℕ) : ℂ) * (a : ℂ) ^ N + z ^ N‖ ^ 2) / ‖(a : ℂ) ^ N - z ^ N‖ ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hvgeom_ge : c_geom * r ^ (2 * N - 4) ≤ geomScalarPotentialBloch coeff B x := by
    have hbnd := (waveguide_vgeom_bounds (by omega : 2 ≤ N) a I hB₀ hcoeff hz_ne).1
    have hB4 : ‖B x‖ ^ 4 ≤ M_B ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hB_sq_le 2
      simpa [← pow_mul] using hsq
    have hB_pos : 0 < ‖B x‖ := lt_of_lt_of_le (abs_pos.mpr hB₀) hB_ge
    have hBx_pos : 0 < ‖B x‖ ^ 4 := pow_pos hB_pos 4
    have hcoef : (coeff / 2) * (B₀ ^ 2 / M_B ^ 2) ≤ (coeff / 2) * (B₀ ^ 2 / ‖B x‖ ^ 4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hBx_pos hB4)
        (by positivity)
    have h1 := mul_le_mul hcoef hderiv_sq (by positivity) (by positivity)
    calc c_geom * r ^ (2 * N - 4)
        = (coeff / 2) * (B₀ ^ 2 / M_B ^ 2) *
            ((I * (N : ℝ)) ^ 2 * a ^ (2 * N) / ((9 / 8 : ℝ) * a ^ N) ^ 4 * r ^ (2 * N - 4)) := by
          dsimp only [c_geom]; ring
      _ ≤ (coeff / 2) * (B₀ ^ 2 / ‖B x‖ ^ 4) * ‖waveguideHoloDeriv N a I z‖ ^ 2 := h1
      _ ≤ geomScalarPotentialBloch coeff B x := hbnd
  exact ⟨hvdyn_diff, hvgeom_ge⟩

/-- **Section 7 Strict 2D Transverse Confinement for the `N`-Wire Waveguide
(`mainclean.tex:562-576`)**: For every `N ≥ 3`, wire circle radius `a > 0`, nonzero wire current
`I ≠ 0`, nonzero axial solenoid field `B₀ ≠ 0`, `μ > 0`, and `coeff > 0`, the total effective
potential `V = V_dyn + V_geom` attains a strict 2D transverse minimum along the waveguide axis
`(0, 0, z₀)`, uniformly in `z`: there exists an explicit radius `δ > 0` such that
`V !₂[0, 0, z₀] < V x` whenever `0 < x 0 ^ 2 + x 1 ^ 2 < δ ^ 2`, and in particular for any
transverse punctured neighborhood of `0 ∈ ℝ²`. -/
theorem waveguide_strictLocalMin_transverse {N : ℕ} (hN : 3 ≤ N) {a : ℝ} (ha : 0 < a)
    {I : ℝ} (hI : I ≠ 0) {B₀ : ℝ} (hB₀ : B₀ ≠ 0) {μ coeff : ℝ} (hμ : 0 < μ)
    (hcoeff : 0 < coeff) :
    let B := waveguideField N a I B₀
    let V : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ dynPotential μ B x + geomScalarPotentialBloch coeff B x
    (∃ δ > 0, ∀ z₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3),
      0 < x 0 ^ 2 + x 1 ^ 2 → x 0 ^ 2 + x 1 ^ 2 < δ ^ 2 →
        V !₂[0, 0, z₀] < V x) ∧
    (∀ z₀ z₁ : ℝ, ∀ᶠ p in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
      V !₂[0, 0, z₀] < V !₂[p 0, p 1, z₁]) := by
  intro B V
  set C_b : ℝ := (I * (N : ℝ)) ^ 2 / ((7 / 8 : ℝ) * a ^ N) ^ 2
  set M_B : ℝ := B₀ ^ 2 + C_b * (a / 2) ^ (2 * N - 2)
  set c_dyn : ℝ := μ * C_b / (2 * |B₀|)
  set c_geom : ℝ := (coeff / 2) * (B₀ ^ 2 / M_B ^ 2) *
    ((I * (N : ℝ)) ^ 2 * a ^ (2 * N) / ((9 / 8 : ℝ) * a ^ N) ^ 4)
  have hCb_pos : 0 < C_b := by positivity
  have hMB_pos : 0 < M_B := by positivity
  have hcd_pos : 0 < c_dyn := by positivity
  have hcg_pos : 0 < c_geom := by positivity
  set δ : ℝ := min (a / 2) (Real.sqrt (c_geom / (2 * c_dyn)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hmain : ∀ z₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3),
      0 < x 0 ^ 2 + x 1 ^ 2 → x 0 ^ 2 + x 1 ^ 2 < δ ^ 2 → V !₂[0, 0, z₀] < V x := by
    intro z₀ x hr_pos hr_lt
    set r : ℝ := ‖e2ToComplex !₂[x 0, x 1]‖
    have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      dsimp only [r]; rw [e2ToComplex.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hr_pos' : 0 < r := by nlinarith [norm_nonneg (e2ToComplex !₂[x 0, x 1])]
    have hr_lt_δ : r < δ := by nlinarith [norm_nonneg (e2ToComplex !₂[x 0, x 1])]
    have hr_le_half : r ≤ a / 2 := (hr_lt_δ.trans_le (min_le_left _ _)).le
    have hr2_lt : r ^ 2 < c_geom / (2 * c_dyn) := by
      have hlt : r < Real.sqrt (c_geom / (2 * c_dyn)) := hr_lt_δ.trans_le (min_le_right _ _)
      have hsq : r ^ 2 < (Real.sqrt (c_geom / (2 * c_dyn))) ^ 2 :=
        pow_lt_pow_left₀ hlt hr_pos'.le two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    obtain ⟨hvdyn_diff, hvgeom_ge⟩ :=
      waveguide_confinement_bounds hN ha I hB₀ hμ hcoeff.le hr_le_half
    have hV_ax : V !₂[0, 0, z₀] = -μ * |B₀| := waveguide_axis_potential hN ha I hB₀ μ coeff z₀
    have hpow_rel : r ^ (2 * N - 2) = r ^ (2 * N - 4) * r ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hr4_pos : 0 < r ^ (2 * N - 4) := pow_pos hr_pos' _
    have hcd_r : c_dyn * r ^ 2 < c_geom / 2 := by
      rw [lt_div_iff₀ two_pos]
      have h1 : 2 * c_dyn * r ^ 2 < c_geom := (lt_div_iff₀' (by positivity)).mp hr2_lt
      linarith
    have hgap : c_dyn * r ^ (2 * N - 2) < c_geom * r ^ (2 * N - 4) := by
      rw [hpow_rel,
        show c_dyn * (r ^ (2 * N - 4) * r ^ 2) = (c_dyn * r ^ 2) * r ^ (2 * N - 4) by ring]
      nlinarith
    change -μ * |B₀| - dynPotential μ B x ≤ c_dyn * r ^ (2 * N - 2) at hvdyn_diff
    change c_geom * r ^ (2 * N - 4) ≤ geomScalarPotentialBloch coeff B x at hvgeom_ge
    dsimp only [V] at hV_ax ⊢
    linarith
  refine ⟨⟨δ, hδ_pos, hmain⟩, fun z₀ z₁ ↦ ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with p hp hne
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 < δ ^ 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hp
    have hsq : ‖p‖ ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hp (norm_nonneg p) two_ne_zero
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hsq
  have hp_pos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    by_contra hle; push Not at hle
    apply hne; ext k; fin_cases k <;> simp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  exact hmain z₀ !₂[p 0, p 1, z₁] (by simpa using hp_pos) (by simpa using hp_sq)

end WaveguideConfinement

end Papers.arxiv_2208_03001
