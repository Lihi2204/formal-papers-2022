module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v2), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14745.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Section 3: Linear System Formulation of the Modified AKNS System

Formalization of Section 3 (`linear`) of `arXiv:2203.14745v2`:

* Cole–Hopf logarithmic transformation (`tr12`, `r1phi`), auxiliary field `s` (`ss`, `sxx`),
  undeformed compatibility `[∂ₜ, ∂ₓ²] φ = 0`, linear connection `IsLinearConnection`
  (`lin01`–`ss110`), and gauge transformations (`gauge1`–`gauge3`) with the repaired Riccati
  equation for `Ω = ∂ₓ Λ`.
* Rational-integral linear systems `(linAx, linAt)` (`AA1`–`AA2`) and `(linTildeAx, linTildeAt)`
  (`cA1`–`cA2`), shifted-parity conjugacy between `linAx` and `linTildeAx`, Fundamental Theorem
  of Calculus spatial derivatives, polynomial zero-curvature identities (`pol1`–`pol3`,
  `dakns21`, `pol11`–`pol31`, `dakns2`), `2×2` diagonal Lax matrices `(maknsMatrixM, maknsMatrixN)`
  (`ss11`–`zc1`), and `2×2` diagonal gauge matrix `maknsGaugeMatrix`.

## Main declarations

* `Papers.arxiv_2203_14745.IsLinearConnection`: compatibility `∂ₓ φ = 𝒜_x φ ∧ ∂ₜ φ = 𝒜_t φ`.
* `Papers.arxiv_2203_14745.coleHopf_logDeriv_riccati`,
  `Papers.arxiv_2203_14745.sxx_of_chi0_logDeriv`,
  `Papers.arxiv_2203_14745.r1phi_ss_undeformed_compatibility`: Cole–Hopf reduction and `sxx`.
* `Papers.arxiv_2203_14745.linearConnection_sxx_identity`,
  `Papers.arxiv_2203_14745.makns_of_two_linearConnections_sxx`: connection consistency with EOMs.
* `Papers.arxiv_2203_14745.linAx`, `Papers.arxiv_2203_14745.linAt`,
  `Papers.arxiv_2203_14745.linTildeAx`, `Papers.arxiv_2203_14745.linTildeAt`: rational-integral
  linear connections and `linAx_shiftedParity`.
* `Papers.arxiv_2203_14745.maknsMatrixM`, `Papers.arxiv_2203_14745.maknsMatrixN`,
  `Papers.arxiv_2203_14745.maknsGaugeMatrix`: `2×2` diagonal Lax pair and gauge transformation.

## Source correspondence

* Section 3 (`linear`): equations `tr12`, `r1phi`, `ss`, `ss1`, `sxx`, `lin01`–`ss110`,
  `gauge1`–`gauge3`, `sys1`–`AA2`, `eqm1`, `pol1`–`dakns21`, `sys11`–`cA2`, `pol11`–`dakns2`,
  `ss11`–`zc1`, and the `Ω = ∂ₓ Λ` / `2×2` gauge equations.

## Formalization Notes

* `AA2` and `cA2` omit the spurious rational boundary terms `(b₀ + ζ b₁)/(2 i ζ² q̄ - ζ q̄ₓ)` and
  `(b̄₀ + ζ b̄₁)/(-2 i ζ² q - ζ qₓ)` so `∂ₓ A_t` equals the integral integrand.
* `b₂` (`b̃₂`) and `pol1`/`pol11` carry factor `4` (`-4`) rather than `8` (`-8`); `pol11`–`pol31`
  carry `-i ∂ₜ q` and `-2 ∂ₓ(q²) ∂ₓ E₁` rather than `+i ∂ₜ q` and `+2 ∂ₓ(q²) ∂ₓ E₁` (and `pol21`
  carries `q` rather than `q̄`).
* `dakns21` (`dakns2`) requires `∂ₓ q̄ p ≠ 0` (`∂ₓ q p ≠ 0`).
* In the gauge Riccati equation for `Ω = ∂ₓ Λ`, `q̄ ∂ₓ Ω` has `q̄ Ω²` and unit factors on `Aₓ`.
-/

public section

namespace Papers.arxiv_2203_14745

open Complex

/-! ### Private Spacetime Calculus Helpers -/

private lemma dx {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := differentiableAt_x_of_contDiff hf p

private lemma dt {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 := differentiableAt_t_of_contDiff hf p

private lemma cx {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    Continuous (fun y : ℝ ↦ f (y, t)) :=
  hf.continuous.comp (continuous_id.prodMk continuous_const)

private lemma cd_x2 {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (partialX (partialX f)) :=
  contDiff_partialX_infty (contDiff_partialX_infty hf)

private lemma cd_x3 {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (partialX (partialX (partialX f))) :=
  contDiff_partialX_infty (cd_x2 hf)

private lemma partialX_sq {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun z ↦ f z ^ 2) p = 2 * f p * partialX f p := by
  rw [partialX_pow hf 2]; norm_num

private lemma partialX_div {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1) (hg0 : g p ≠ 0) :
    partialX (fun z ↦ f z / g z) p = (partialX f p * g p - f p * partialX g p) / g p ^ 2 := by
  simp only [partialX_apply]; exact (hf.hasDerivAt.div hg.hasDerivAt hg0).deriv

private lemma partialT_div {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2)
    (hg : DifferentiableAt ℝ (fun s ↦ g (p.1, s)) p.2) (hg0 : g p ≠ 0) :
    partialT (fun z ↦ f z / g z) p = (partialT f p * g p - f p * partialT g p) / g p ^ 2 := by
  simp only [partialT_apply]; exact (hf.hasDerivAt.div hg.hasDerivAt hg0).deriv

private lemma quad_coeffs_zero_of_three_roots {c2 c1 c0 z1 z2 z3 : ℂ}
    (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (hz1 : c2 * z1 ^ 2 - c1 * z1 - c0 = 0) (hz2 : c2 * z2 ^ 2 - c1 * z2 - c0 = 0)
    (hz3 : c2 * z3 ^ 2 - c1 * z3 - c0 = 0) : c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have e12 : c2 * (z1 + z2) - c1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hz1 - hz2)).resolve_left (sub_ne_zero.mpr h12)
  have e13 : c2 * (z1 + z3) - c1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hz1 - hz3)).resolve_left (sub_ne_zero.mpr h13)
  have hc2 : c2 = 0 :=
    (mul_eq_zero.mp (by linear_combination e12 - e13)).resolve_left (sub_ne_zero.mpr h23)
  have hc1 : c1 = 0 := by linear_combination -e12 + (z1 + z2) * hc2
  exact ⟨hc2, hc1, by linear_combination -hz1 + z1 ^ 2 * hc2 - z1 * hc1⟩

private lemma three_roots_eom_of_poly {c0 c1 E Ex f fx s ζ1 ζ2 ζ3 : ℂ}
    (h12 : ζ1 ≠ ζ2) (h13 : ζ1 ≠ ζ3) (h23 : ζ2 ≠ ζ3) (hf0 : f ≠ 0)
    (hroot : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), (4 * I * f ^ 2 * Ex) * ζ ^ 2 -
      (2 * c1 * (fx * (-E) + f * Ex) + s * 4 * f * fx * Ex) * ζ -
      (2 * c0 * (fx * (-E) + f * Ex) + I * fx ^ 2 * Ex) = 0) :
    Ex = 0 ∧ c0 * fx * (-E) = 0 ∧ c1 * fx * (-E) = 0 ∧
      (fx ≠ 0 → (c0 ≠ 0 ∨ c1 ≠ 0) → -E = 0) := by
  obtain ⟨hc2, hc1, hc0⟩ := quad_coeffs_zero_of_three_roots h12 h13 h23
    (hroot ζ1 (by simp)) (hroot ζ2 (by simp)) (hroot ζ3 (by simp))
  have hEx : Ex = 0 := (mul_eq_zero.mp hc2).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 2 hf0))
  rw [hEx] at hc1 hc0
  have h1 : c1 * fx * (-E) = 0 := by linear_combination hc1 / 2
  have h0 : c0 * fx * (-E) = 0 := by linear_combination hc0 / 2
  refine ⟨hEx, h0, h1, fun hfx hc ↦ ?_⟩
  rcases hc with h | h
  · exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero h hfx)
  · exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero h hfx)

private lemma deriv_const_mul_integral_div {c : ℂ} {num den : ℝ → ℂ} {x : ℝ}
    (hn : Continuous num) (hd : Continuous den) (hd0 : ∀ y ∈ Set.uIcc 0 x, den y ≠ 0) :
    deriv (fun u ↦ c * ∫ y in (0 : ℝ)..u, num y / den y ^ 2) x = c * num x / den x ^ 2 := by
  let g : ℝ → ℂ := fun y ↦ num y / den y ^ 2
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 x :=
    (hn.continuousOn.div (hd.pow 2).continuousOn
      (fun y hy ↦ pow_ne_zero 2 (hd0 y hy))).intervalIntegrable
  have hg_ca : ContinuousAt g x :=
    hn.continuousAt.div (hd.pow 2).continuousAt (pow_ne_zero 2 (hd0 x Set.right_mem_uIcc))
  rw [deriv_const_mul_field c, intervalIntegral.deriv_integral_right hg_int
    (hn.measurable.div (hd.pow 2).measurable).stronglyMeasurable.stronglyMeasurableAtFilter hg_ca]
  simp only [g, mul_div_assoc']

private lemma partialT_rat_conn {f c0 c1 : ℝ × ℝ → ℂ} {ζ s1 s2 : ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc0 : ContDiff ℝ (⊤ : ℕ∞) c0) (hc1 : ContDiff ℝ (⊤ : ℕ∞) c1)
    {p : ℝ × ℝ} (hD : 2 * ζ * f p + s2 * I * partialX f p ≠ 0) :
    partialT (fun z ↦ s1 * ζ * partialX f z + 2 * f z * ((c0 z * ζ + ζ ^ 2 * c1 z) /
        (2 * ζ * f z + s2 * I * partialX f z))) p =
      s1 * ζ * partialT (partialX f) p + 2 * (partialT f p *
        ((c0 p * ζ + ζ ^ 2 * c1 p) / (2 * ζ * f p + s2 * I * partialX f p)) +
        f p * (((partialT c0 p * ζ + ζ ^ 2 * partialT c1 p) *
            (2 * ζ * f p + s2 * I * partialX f p) -
          (c0 p * ζ + ζ ^ 2 * c1 p) *
            (2 * ζ * partialT f p + s2 * I * partialT (partialX f) p)) /
          (2 * ζ * f p + s2 * I * partialX f p) ^ 2)) := by
  have hn := ((dt hc0 p).mul_const ζ).add ((dt hc1 p).const_mul (ζ ^ 2))
  have hd := ((dt hf p).const_mul (2 * ζ)).add
    ((dt (contDiff_partialX_infty hf) p).const_mul (s2 * I))
  rw [partialT_add ((dt (contDiff_partialX_infty hf) p).const_mul (s1 * ζ))
      (((dt hf p).const_mul 2).mul (hn.div hd hD)),
    partialT_const_mul (s1 * ζ), partialT_mul ((dt hf p).const_mul 2) (hn.div hd hD),
    partialT_const_mul 2, partialT_div hn hd hD,
    partialT_add ((dt hc0 p).mul_const ζ) ((dt hc1 p).const_mul (ζ ^ 2)),
    partialT_mul_const c0 ζ p, partialT_const_mul (ζ ^ 2),
    partialT_add ((dt hf p).const_mul (2 * ζ))
      ((dt (contDiff_partialX_infty hf) p).const_mul (s2 * I)),
    partialT_const_mul (2 * ζ), partialT_const_mul (s2 * I)]; ring

/-! ### Cole–Hopf Reduction, Linear Connections `(𝒜_x, 𝒜_t)`, and Gauge Transformations -/

/-- Compatibility of pseudo-potential `φ` with connection `(𝒜_x, 𝒜_t)`. -/
def IsLinearConnection (φ Ax At : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ, partialX φ p = Ax p * φ p ∧ partialT φ p = At p * φ p

/-- Definition unfolding lemma for `IsLinearConnection`. -/
theorem isLinearConnection_def (φ Ax At : ℝ × ℝ → ℂ) :
    IsLinearConnection φ Ax At =
      (∀ p : ℝ × ℝ, partialX φ p = Ax p * φ p ∧ partialT φ p = At p * φ p) := (rfl)

/-- Unfolding lemma for `IsLinearConnection`. -/
@[simp] theorem isLinearConnection_iff (φ Ax At : ℝ × ℝ → ℂ) :
    IsLinearConnection φ Ax At ↔
      ∀ p : ℝ × ℝ, partialX φ p = Ax p * φ p ∧ partialT φ p = At p * φ p := (Iff.rfl)

/-- Cole–Hopf logarithmic derivative substitution `u = -(∂ₓ φ)/(q̄ φ)` transforms the linear
second-order spatial equation into the spatial Riccati equation. -/
theorem coleHopf_logDeriv_riccati {φ q qb : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hφ0 : ∀ p : ℝ × ℝ, φ p ≠ 0) (hqb0 : ∀ p : ℝ × ℝ, qb p ≠ 0)
    (hr1 : ∀ p : ℝ × ℝ, partialX (partialX φ) p =
      -(2 * I * ζ - partialX qb p / qb p) * partialX φ p - qb p * q p * φ p) :
    let u : ℝ × ℝ → ℂ := fun p ↦ -(partialX φ p) / (qb p * φ p)
    (∀ p : ℝ × ℝ, partialX φ p / φ p = -qb p * u p) ∧
      (∀ p : ℝ × ℝ, partialX u p = -2 * I * ζ * u p + q p + qb p * u p ^ 2) := by
  intro u
  refine ⟨fun p ↦ by have := hqb0 p; have := hφ0 p; simp only [u]; field_simp, fun p ↦ ?_⟩
  have hdu := partialX_div (f := fun z ↦ -(partialX φ z)) (g := fun z ↦ qb z * φ z)
    (dx (contDiff_partialX_infty hφ) p).fun_neg ((dx hqb p).fun_mul (dx hφ p))
    (mul_ne_zero (hqb0 p) (hφ0 p))
  rw [partialX_neg, partialX_mul (dx hqb p) (dx hφ p)] at hdu; change partialX u p = _ at hdu
  rw [hdu, hr1 p]; have := hqb0 p; have := hφ0 p; simp only [u]; field_simp; ring

/-- Substituting `∂ₓ s = χ` and the logarithmic-derivative relation `∂ₓ φ / φ = -q̄ u` into the
first-order auxiliary ODE for `χ` yields the second-order spatial equation for `s`. -/
theorem sxx_of_chi0_logDeriv {V' : ℂ → ℂ} {s χ φ u q qb : ℝ × ℝ → ℂ} {ζ : ℂ}
    (h_sx : ∀ z : ℝ × ℝ, partialX s z = χ z)
    (h_log : ∀ z : ℝ × ℝ, partialX φ z / φ z = -qb z * u z)
    {p : ℝ × ℝ}
    (hchi : partialX χ p = (-2 * I * ζ + 2 * u p * qb p + partialX qb p / qb p) * χ p +
      2 * qb p * u p * deformationAnomalyX V' q qb p) :
    partialX (partialX s) p =
      -2 * deformationAnomalyX V' q qb p * (partialX φ p / φ p) -
        (2 * I * ζ - partialX qb p / qb p + 2 * (partialX φ p / φ p)) * partialX s p := by
  have hsxx : partialX (partialX s) p = partialX χ p := by rw [funext h_sx]
  have hub : u p * qb p = -(partialX φ p / φ p) := by linear_combination h_log p
  have hqbu : qb p * u p = -(partialX φ p / φ p) := by linear_combination h_log p
  rw [hsxx, hchi, h_sx p]
  linear_combination 2 * χ p * hub + 2 * deformationAnomalyX V' q qb p * hqbu

/-- Zero curvature `∂ₜ 𝒜_x - ∂ₓ 𝒜_t = 0` from `IsLinearConnection φ 𝒜_x 𝒜_t`. -/
theorem linearConnection_eqm {φ Ax At : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hAx : ContDiff ℝ (⊤ : ℕ∞) Ax)
    (hAt : ContDiff ℝ (⊤ : ℕ∞) At) (hφ0 : ∀ p : ℝ × ℝ, φ p ≠ 0)
    (hconn : IsLinearConnection φ Ax At) (p : ℝ × ℝ) : partialT Ax p - partialX At p = 0 := by
  have hs := partialT_partialX_eq (hφ.of_le (by simp)) p
  rw [show partialX φ = fun z ↦ Ax z * φ z from funext fun z ↦ (hconn z).1,
    show partialT φ = fun z ↦ At z * φ z from funext fun z ↦ (hconn z).2,
    partialT_mul (dt hAx p) (dt hφ p), partialX_mul (dx hAt p) (dx hφ p),
    (hconn p).1, (hconn p).2] at hs
  exact (mul_eq_zero.mp (by linear_combination hs :
    (partialT Ax p - partialX At p) * φ p = 0)).resolve_right (hφ0 p)

/-- Equivalence between the second-order spatial equation for `φ` and the spatial Riccati
equation for `𝒜_x` under `∂ₓ φ = 𝒜_x φ`. -/
theorem r1phi_iff_riccatiAx {φ Ax q qb : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hAx : ContDiff ℝ (⊤ : ℕ∞) Ax)
    (hφ0 : ∀ p : ℝ × ℝ, φ p ≠ 0) (hlin : ∀ p : ℝ × ℝ, partialX φ p = Ax p * φ p) :
    (∀ p : ℝ × ℝ, partialX (partialX φ) p =
        -(2 * I * ζ - partialX qb p / qb p) * partialX φ p - qb p * q p * φ p) ↔
      (∀ p : ℝ × ℝ, partialX Ax p =
        -2 * I * ζ * Ax p - Ax p ^ 2 - qb p * q p + (partialX qb p / qb p) * Ax p) := by
  have hxx : ∀ p : ℝ × ℝ, partialX (partialX φ) p = (partialX Ax p + Ax p ^ 2) * φ p := fun p ↦ by
    rw [show partialX φ = fun z ↦ Ax z * φ z from funext hlin,
      partialX_mul (dx hAx p) (dx hφ p), hlin p]; ring
  refine ⟨fun hr1 p ↦ ?_, fun hricc p ↦ by rw [hxx p, hricc p, hlin p]; ring⟩
  have hp := hr1 p; rw [hxx p, hlin p] at hp
  exact eq_of_sub_eq_zero ((mul_eq_zero.mp (by linear_combination hp :
    (partialX Ax p - (-2 * I * ζ * Ax p - Ax p ^ 2 - qb p * q p +
      (partialX qb p / qb p) * Ax p)) * φ p = 0)).resolve_right (hφ0 p))

/-- Setting `u = -𝒜_x / q̄`, the spatial Riccati equation for `𝒜_x` yields the Riccati equation
for `u`. -/
theorem coleHopf_connection_ricc1 {Ax q qb : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hAx : ContDiff ℝ (⊤ : ℕ∞) Ax) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hqb0 : ∀ p : ℝ × ℝ, qb p ≠ 0) (hricc : ∀ p : ℝ × ℝ,
      partialX Ax p = -2 * I * ζ * Ax p - Ax p ^ 2 - qb p * q p + (partialX qb p / qb p) * Ax p)
    (p : ℝ × ℝ) :
    let u : ℝ × ℝ → ℂ := fun z ↦ -Ax z / qb z
    partialX u p = -2 * I * ζ * u p + q p + qb p * u p ^ 2 := by
  intro u
  have hdu := partialX_div (f := fun z ↦ -Ax z) (g := qb) (dx hAx p).fun_neg (dx hqb p) (hqb0 p)
  rw [partialX_neg] at hdu; change partialX u p = _ at hdu
  rw [hdu, hricc p]; have := hqb0 p; simp only [u]; field_simp; ring

/-- Equivalence between the pseudo-potential expression for `s` and its linear-connection form. -/
theorem linearConnection_auxiliary_s_eq {φ Ax At q qb : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hφ0 : ∀ p : ℝ × ℝ, φ p ≠ 0) (hconn : IsLinearConnection φ Ax At) (p : ℝ × ℝ) :
    qb p * q p - (I * partialT φ p - 2 * I * ζ * partialX φ p -
          (partialX qb p / qb p) * partialX φ p) / φ p =
      qb p * q p - I * At p + (2 * I * ζ + partialX qb p / qb p) * Ax p := by
  rw [(hconn p).1, (hconn p).2]; have := hφ0 p; field_simp; ring

/-- Under zero curvature `∂ₜ 𝒜_x - ∂ₓ 𝒜_t = 0`, `∂ₓ s` matches the local quasi-conservation law
for `u = -𝒜_x / q̄`. -/
theorem qcons_of_linearConnection {Ax At q qb : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hAx : ContDiff ℝ (⊤ : ℕ∞) Ax) (hAt : ContDiff ℝ (⊤ : ℕ∞) At)
    (hqb0 : ∀ p : ℝ × ℝ, qb p ≠ 0) (heqm : ∀ p : ℝ × ℝ, partialT Ax p - partialX At p = 0)
    (p : ℝ × ℝ) :
    let u : ℝ × ℝ → ℂ := fun z ↦ -Ax z / qb z
    let s : ℝ × ℝ → ℂ := fun z ↦ qb z * q z - I * At z + (2 * I * ζ + partialX qb z / qb z) * Ax z
    partialX s p = partialT (fun z ↦ I * qb z * u z) p -
      partialX (fun z ↦ 2 * I * ζ * qb z * u z - qb z * q z + u z * partialX qb z) p := by
  intro u s
  have h1 : (fun z ↦ I * qb z * u z) = fun z ↦ -I * Ax z := by
    ext z; have := hqb0 z; simp only [u]; field_simp
  have h2 : (fun z ↦ 2 * I * ζ * qb z * u z - qb z * q z + u z * partialX qb z) =
      fun z ↦ -(qb z * q z) - (2 * I * ζ + partialX qb z / qb z) * Ax z := by
    ext z; have := hqb0 z; simp only [u]; field_simp; ring
  have ht := ((differentiableAt_const (2 * I * ζ)).add
    ((dx (contDiff_partialX_infty hqb) p).div (dx hqb p) (hqb0 p))).mul (dx hAx p)
  rw [h1, h2, partialT_const_mul (-I)]
  change partialX (fun z ↦ qb z * q z - I * At z + (2 * I * ζ + partialX qb z / qb z) * Ax z) p = _
  rw [partialX_add (((dx hqb p).mul (dx hq p)).sub ((dx hAt p).const_mul I)) ht,
    partialX_sub ((dx hqb p).mul (dx hq p)) ((dx hAt p).const_mul I), partialX_const_mul I,
    partialX_sub ((dx hqb p).mul (dx hq p)).fun_neg ht, partialX_neg, sub_eq_zero.mp (heqm p)]; ring

/-- Exact residual identity relating `∂ₓ² s` to the MAKNS equations under zero curvature and the
spatial Riccati equation for `𝒜_x`. -/
theorem linearConnection_sxx_identity {V' : ℂ → ℂ} {Ax At q qb : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hAx : ContDiff ℝ (⊤ : ℕ∞) Ax) (hAt : ContDiff ℝ (⊤ : ℕ∞) At)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hqb0 : ∀ p : ℝ × ℝ, qb p ≠ 0) (heqm : ∀ p : ℝ × ℝ, partialT Ax p - partialX At p = 0)
    (hricc : ∀ p : ℝ × ℝ,
      partialX Ax p = -2 * I * ζ * Ax p - Ax p ^ 2 - qb p * q p + (partialX qb p / qb p) * Ax p)
    (p : ℝ × ℝ) :
    let s : ℝ × ℝ → ℂ := fun z ↦ qb z * q z - I * At z + (2 * I * ζ + partialX qb z / qb z) * Ax z
    let E1 : ℝ × ℝ → ℂ := fun z ↦ I * partialT q z + partialX (partialX q) z - V' (qb z * q z) * q z
    let E2 : ℝ × ℝ → ℂ := fun z ↦
      -I * partialT qb z + partialX (partialX qb) z - V' (qb z * q z) * qb z
    partialX (partialX s) p - (-2 * deformationAnomalyX V' q qb p * Ax p -
        (2 * I * ζ - partialX qb p / qb p + 2 * Ax p) * partialX s p) =
      qb p * E1 p - q p * E2 p +
        (Ax p / qb p ^ 2) * (qb p * partialX E2 p - partialX qb p * E2 p) := by
  intro s E1 E2
  have hqb_x := contDiff_partialX_infty hqb; have hqb_xx := cd_x2 hqb
  have hdiv : ∀ z : ℝ × ℝ, partialX (fun w ↦ 2 * I * ζ + partialX qb w / qb w) z =
      (partialX (partialX qb) z * qb z - partialX qb z ^ 2) / qb z ^ 2 := fun z ↦ by
    have hc : partialX (fun w ↦ 2 * I * ζ + partialX qb w / qb w) z =
        partialX (fun w ↦ partialX qb w / qb w) z := by
      simpa only [partialX_apply] using
        deriv_const_add (2 * I * ζ) (f := fun y ↦ partialX qb (y, z.2) / qb (y, z.2))
    rw [hc, partialX_div (dx hqb_x z) (dx hqb z) (hqb0 z)]; ring
  have hsx : partialX s = fun z ↦ partialX qb z * q z + qb z * partialX q z - I * partialT Ax z +
      (2 * I * ζ + partialX qb z / qb z) * partialX Ax z +
      ((partialX (partialX qb) z * qb z - partialX qb z ^ 2) / qb z ^ 2) * Ax z := funext fun z ↦ by
    have h4 := (differentiableAt_const (2 * I * ζ)).add ((dx hqb_x z).div (dx hqb z) (hqb0 z))
    change partialX (fun w ↦ qb w * q w - I * At w +
      (2 * I * ζ + partialX qb w / qb w) * Ax w) z = _
    rw [partialX_add (((dx hqb z).mul (dx hq z)).sub ((dx hAt z).const_mul I)) (h4.mul (dx hAx z)),
      partialX_sub ((dx hqb z).mul (dx hq z)) ((dx hAt z).const_mul I),
      partialX_mul (dx hqb z) (dx hq z), partialX_const_mul I,
      partialX_mul h4 (dx hAx z), hdiv z, (sub_eq_zero.mp (heqm z)).symm]; ring
  have d_qbq :=
    ((dx hqb_x p).mul (dx hq p)).add ((dx hqb p).mul (dx (contDiff_partialX_infty hq) p))
  have d_f1 := (differentiableAt_const (2 * I * ζ)).add ((dx hqb_x p).div (dx hqb p) (hqb0 p))
  have d_num := ((dx hqb_xx p).mul (dx hqb p)).sub ((dx hqb_x p).pow 2)
  have hsxx : partialX (partialX s) p =
      (partialX (partialX qb) p * q p + 2 * partialX qb p * partialX q p +
        qb p * partialX (partialX q) p) - I * partialX (partialT Ax) p +
        2 * ((partialX (partialX qb) p * qb p - partialX qb p ^ 2) / qb p ^ 2) * partialX Ax p +
        (2 * I * ζ + partialX qb p / qb p) * partialX (partialX Ax) p +
        ((partialX (partialX (partialX qb)) p * qb p - partialX (partialX qb) p * partialX qb p) *
            qb p - 2 * partialX qb p * (partialX (partialX qb) p * qb p - partialX qb p ^ 2)) /
          qb p ^ 3 * Ax p := by
    rw [hsx, partialX_add ((d_qbq.sub ((dx (contDiff_partialT_infty hAx) p).const_mul I)).add
        (d_f1.mul (dx (contDiff_partialX_infty hAx) p)))
        ((d_num.div ((dx hqb p).pow 2) (pow_ne_zero 2 (hqb0 p))).mul (dx hAx p)),
      partialX_add (d_qbq.sub ((dx (contDiff_partialT_infty hAx) p).const_mul I))
        (d_f1.mul (dx (contDiff_partialX_infty hAx) p)),
      partialX_sub d_qbq ((dx (contDiff_partialT_infty hAx) p).const_mul I),
      partialX_add ((dx hqb_x p).mul (dx hq p))
        ((dx hqb p).mul (dx (contDiff_partialX_infty hq) p)),
      partialX_mul (dx hqb_x p) (dx hq p),
      partialX_mul (dx hqb p) (dx (contDiff_partialX_infty hq) p),
      partialX_const_mul I, partialX_mul d_f1 (dx (contDiff_partialX_infty hAx) p),
      partialX_mul (d_num.div ((dx hqb p).pow 2) (pow_ne_zero 2 (hqb0 p))) (dx hAx p), hdiv p,
      partialX_div d_num ((dx hqb p).pow 2) (pow_ne_zero 2 (hqb0 p)),
      partialX_sub ((dx hqb_xx p).mul (dx hqb p)) ((dx hqb_x p).pow 2),
      partialX_mul (dx hqb_xx p) (dx hqb p), partialX_sq (dx hqb_x p), partialX_sq (dx hqb p)]
    have := hqb0 p; field_simp; ring
  have hAxx : partialX (partialX Ax) p = -2 * I * ζ * partialX Ax p - 2 * Ax p * partialX Ax p -
      (partialX qb p * q p + qb p * partialX q p) +
      ((partialX (partialX qb) p * qb p - partialX qb p ^ 2) / qb p ^ 2) * Ax p +
      (partialX qb p / qb p) * partialX Ax p := by
    conv_lhs => rw [show partialX Ax = fun z ↦
      -2 * I * ζ * Ax z - Ax z ^ 2 - qb z * q z + (partialX qb z / qb z) * Ax z from funext hricc]
    rw [partialX_add ((((dx hAx p).const_mul _).sub ((dx hAx p).pow 2)).sub
          ((dx hqb p).mul (dx hq p))) (((dx hqb_x p).div (dx hqb p) (hqb0 p)).mul (dx hAx p)),
      partialX_sub (((dx hAx p).const_mul _).sub ((dx hAx p).pow 2)) ((dx hqb p).mul (dx hq p)),
      partialX_sub ((dx hAx p).const_mul _) ((dx hAx p).pow 2), partialX_const_mul,
      partialX_sq (dx hAx p), partialX_mul (dx hqb p) (dx hq p),
      partialX_mul ((dx hqb_x p).div (dx hqb p) (hqb0 p)) (dx hAx p),
      partialX_div (dx hqb_x p) (dx hqb p) (hqb0 p)]; ring
  have hAxt : partialX (partialT Ax) p = -2 * I * ζ * partialT Ax p - 2 * Ax p * partialT Ax p -
      (partialT qb p * q p + qb p * partialT q p) +
      ((partialT (partialX qb) p * qb p - partialX qb p * partialT qb p) / qb p ^ 2) * Ax p +
      (partialX qb p / qb p) * partialT Ax p := by
    conv_lhs =>
      rw [← partialT_partialX_eq (hAx.of_le (by simp)) p, show partialX Ax = fun z ↦
        -2 * I * ζ * Ax z - Ax z ^ 2 - qb z * q z + (partialX qb z / qb z) * Ax z from funext hricc]
    rw [partialT_add ((((dt hAx p).const_mul _).sub ((dt hAx p).pow 2)).sub
          ((dt hqb p).mul (dt hq p))) (((dt hqb_x p).div (dt hqb p) (hqb0 p)).mul (dt hAx p)),
      partialT_sub (((dt hAx p).const_mul _).sub ((dt hAx p).pow 2)) ((dt hqb p).mul (dt hq p)),
      partialT_sub ((dt hAx p).const_mul _) ((dt hAx p).pow 2), partialT_const_mul,
      partialT_pow (dt hAx p) 2, partialT_mul (dt hqb p) (dt hq p),
      partialT_mul ((dt hqb_x p).div (dt hqb p) (hqb0 p)) (dt hAx p),
      partialT_div (dt hqb_x p) (dt hqb p) (hqb0 p)]; norm_num; ring
  have hE2x : partialX E2 p = -I * partialT (partialX qb) p + partialX (partialX (partialX qb)) p -
      (partialX (fun z ↦ V' (qb z * q z)) p * qb p + V' (qb p * q p) * partialX qb p) := by
    change partialX (fun z ↦
      -I * partialT qb z + partialX (partialX qb) z - V' (qb z * q z) * qb z) p = _
    rw [partialX_sub (((dx (contDiff_partialT_infty hqb) p).const_mul (-I)).add (dx hqb_xx p))
        ((dx hV' p).mul (dx hqb p)),
      partialX_add ((dx (contDiff_partialT_infty hqb) p).const_mul (-I)) (dx hqb_xx p),
      partialX_const_mul (-I), partialX_mul (dx hV' p) (dx hqb p),
      partialT_partialX_eq (hqb.of_le (by simp)) p]
  have hX : deformationAnomalyX V' q qb p = -(1 / 2 : ℂ) * partialX (fun z ↦ V' (qb z * q z)) p -
      (partialX qb p * q p + qb p * partialX q p) := by
    rw [deformationAnomalyX_apply, partialX_add ((dx hV' p).const_mul _) ((dx hqb p).mul (dx hq p)),
      partialX_const_mul, partialX_mul (dx hqb p) (dx hq p)]; ring
  rw [hsxx, congrFun hsx p, hAxx, hAxt, hricc p, hX, hE2x]
  have := hqb0 p; simp only [E1, E2]; field_simp; ring

/-- Compatibility of the undeformed linear pseudo-potential system (`s = 0` in the spatial and
temporal equations for `φ`): Schwarz's mixed-partial identity `∂ₜ(∂ₓ² φ) = ∂ₓ²(∂ₜ φ)` holds on
smooth `φ`, and when `X = 0` the induced connection `(∂ₓ φ / φ, ∂ₜ φ / φ)` satisfies the
equations-of-motion relation `q̄ E₁ - q E₂ + (𝒜_x / q̄²)(q̄ ∂ₓ E₂ - ∂ₓ q̄ E₂) = 0`. -/
theorem r1phi_ss_undeformed_compatibility {V' : ℂ → ℂ} {φ q qb : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (hφ0 : ∀ z : ℝ × ℝ, φ z ≠ 0) (hqb0 : ∀ z : ℝ × ℝ, qb z ≠ 0)
    (hr1 : ∀ z : ℝ × ℝ, partialX (partialX φ) z =
      -(2 * I * ζ - partialX qb z / qb z) * partialX φ z - qb z * q z * φ z)
    (hss : ∀ z : ℝ × ℝ, I * partialT φ z =
      (2 * I * ζ + partialX qb z / qb z) * partialX φ z + qb z * q z * φ z)
    (p : ℝ × ℝ) :
    let Ax : ℝ × ℝ → ℂ := fun z ↦ partialX φ z / φ z
    let E1 : ℝ × ℝ → ℂ := fun z ↦ I * partialT q z + partialX (partialX q) z - V' (qb z * q z) * q z
    let E2 : ℝ × ℝ → ℂ := fun z ↦
      -I * partialT qb z + partialX (partialX qb) z - V' (qb z * q z) * qb z
    partialT (partialX (partialX φ)) p = partialX (partialX (partialT φ)) p ∧
      (deformationAnomalyX V' q qb p = 0 →
        qb p * E1 p - q p * E2 p +
          (Ax p / qb p ^ 2) * (qb p * partialX E2 p - partialX qb p * E2 p) = 0) := by
  intro Ax E1 E2
  refine ⟨by simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    using partialT_iter_partialX hφ 2 p, fun hX0 ↦ ?_⟩
  let At : ℝ × ℝ → ℂ := fun z ↦ partialT φ z / φ z
  have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (φ z)⁻¹) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have hi : ContDiffAt ℝ (⊤ : ℕ∞) Inv.inv (φ z) :=
      ((contDiffAt_inv ℂ (hφ0 z)).restrict_scalars ℝ)
    exact hi.comp z hφ.contDiffAt
  have hAx : ContDiff ℝ (⊤ : ℕ∞) Ax := by
    simpa only [Ax, div_eq_mul_inv] using (contDiff_partialX_infty hφ).mul hinv
  have hAt : ContDiff ℝ (⊤ : ℕ∞) At := by
    simpa only [At, div_eq_mul_inv] using (contDiff_partialT_infty hφ).mul hinv
  have hconn : IsLinearConnection φ Ax At := fun z ↦
    ⟨(div_mul_cancel₀ _ (hφ0 z)).symm, (div_mul_cancel₀ _ (hφ0 z)).symm⟩
  have heqm : ∀ z : ℝ × ℝ, partialT Ax z - partialX At z = 0 :=
    linearConnection_eqm hφ hAx hAt hφ0 hconn
  have hricc : ∀ z : ℝ × ℝ,
      partialX Ax z = -2 * I * ζ * Ax z - Ax z ^ 2 - qb z * q z + (partialX qb z / qb z) * Ax z :=
    (r1phi_iff_riccatiAx hφ hAx hφ0 (fun z ↦ (hconn z).1)).mp hr1
  have hs0 : (fun z ↦ qb z * q z - I * At z + (2 * I * ζ + partialX qb z / qb z) * Ax z) =
      fun _ ↦ 0 := funext fun z ↦ by
    have hz := hss z; have hfz := hφ0 z
    simp only [Ax, At]
    apply mul_right_cancel₀ hfz
    have h1 : I * (partialT φ z / φ z) * φ z = I * partialT φ z := by
      rw [mul_assoc, div_mul_cancel₀ _ hfz]
    have h2 : (2 * I * ζ + partialX qb z / qb z) * (partialX φ z / φ z) * φ z =
        (2 * I * ζ + partialX qb z / qb z) * partialX φ z := by
      rw [mul_assoc, div_mul_cancel₀ _ hfz]
    linear_combination -h1 + h2 - hz
  have hid := linearConnection_sxx_identity hq hqb hAx hAt hV' hqb0 heqm hricc p
  dsimp only at hid
  have hc0 : partialX (fun _ : ℝ × ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 := funext (partialX_const 0)
  rw [hs0, hc0, partialX_const, hX0] at hid
  linear_combination -hid

/-- On any smooth `IsMaknsSolution V' q qb`, the linear-connection field `s` satisfies its
second-order spatial ODE. -/
theorem sxx_of_isMaknsSolution {V' : ℂ → ℂ} {Ax At q qb : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hAx : ContDiff ℝ (⊤ : ℕ∞) Ax) (hAt : ContDiff ℝ (⊤ : ℕ∞) At)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z))) (hqb0 : ∀ p : ℝ × ℝ, qb p ≠ 0)
    (heqm : ∀ p : ℝ × ℝ, partialT Ax p - partialX At p = 0)
    (hricc : ∀ p : ℝ × ℝ,
      partialX Ax p = -2 * I * ζ * Ax p - Ax p ^ 2 - qb p * q p + (partialX qb p / qb p) * Ax p)
    (hmakns : IsMaknsSolution V' q qb) (p : ℝ × ℝ) :
    let s : ℝ × ℝ → ℂ := fun z ↦ qb z * q z - I * At z + (2 * I * ζ + partialX qb z / qb z) * Ax z
    partialX (partialX s) p = -2 * deformationAnomalyX V' q qb p * Ax p -
      (2 * I * ζ - partialX qb p / qb p + 2 * Ax p) * partialX s p := by
  have hid := linearConnection_sxx_identity hq hqb hAx hAt hV' hqb0 heqm hricc p
  dsimp only at hid ⊢
  have hE2 : ∀ z, -I * partialT qb z + partialX (partialX qb) z - V' (qb z * q z) * qb z = 0 :=
    fun z ↦ ((isMaknsSolution_iff V' q qb).mp hmakns z).2
  have hE2x : partialX (fun z ↦
      -I * partialT qb z + partialX (partialX qb) z - V' (qb z * q z) * qb z) p = 0 := by
    rw [show (fun z ↦ -I * partialT qb z + partialX (partialX qb) z - V' (qb z * q z) * qb z) =
      fun _ ↦ 0 from funext hE2, partialX_const]
  rw [((isMaknsSolution_iff V' q qb).mp hmakns p).1, hE2 p, hE2x] at hid; linear_combination hid

/-- Two distinct linear connections satisfying the second-order `s` equation give
`q̄ ∂ₓ E₂ - ∂ₓ q̄ E₂ = 0` and `q̄ E₁ - q E₂ = 0`. -/
theorem makns_of_two_linearConnections_sxx {V' : ℂ → ℂ}
    {Ax₁ At₁ Ax₂ At₂ q qb : ℝ × ℝ → ℂ} {ζ₁ ζ₂ : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (hAx1 : ContDiff ℝ (⊤ : ℕ∞) Ax₁) (hAt1 : ContDiff ℝ (⊤ : ℕ∞) At₁)
    (hAx2 : ContDiff ℝ (⊤ : ℕ∞) Ax₂) (hAt2 : ContDiff ℝ (⊤ : ℕ∞) At₂)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z))) (hqb0 : ∀ p : ℝ × ℝ, qb p ≠ 0)
    (heqm1 : ∀ p : ℝ × ℝ, partialT Ax₁ p - partialX At₁ p = 0)
    (heqm2 : ∀ p : ℝ × ℝ, partialT Ax₂ p - partialX At₂ p = 0)
    (hricc1 : ∀ p : ℝ × ℝ, partialX Ax₁ p =
      -2 * I * ζ₁ * Ax₁ p - Ax₁ p ^ 2 - qb p * q p + (partialX qb p / qb p) * Ax₁ p)
    (hricc2 : ∀ p : ℝ × ℝ, partialX Ax₂ p =
      -2 * I * ζ₂ * Ax₂ p - Ax₂ p ^ 2 - qb p * q p + (partialX qb p / qb p) * Ax₂ p)
    (p : ℝ × ℝ) (hne : Ax₁ p ≠ Ax₂ p)
    (hsxx1 : partialX (partialX (fun z ↦
        qb z * q z - I * At₁ z + (2 * I * ζ₁ + partialX qb z / qb z) * Ax₁ z)) p =
      -2 * deformationAnomalyX V' q qb p * Ax₁ p -
        (2 * I * ζ₁ - partialX qb p / qb p + 2 * Ax₁ p) * partialX (fun z ↦
          qb z * q z - I * At₁ z + (2 * I * ζ₁ + partialX qb z / qb z) * Ax₁ z) p)
    (hsxx2 : partialX (partialX (fun z ↦
        qb z * q z - I * At₂ z + (2 * I * ζ₂ + partialX qb z / qb z) * Ax₂ z)) p =
      -2 * deformationAnomalyX V' q qb p * Ax₂ p -
        (2 * I * ζ₂ - partialX qb p / qb p + 2 * Ax₂ p) * partialX (fun z ↦
          qb z * q z - I * At₂ z + (2 * I * ζ₂ + partialX qb z / qb z) * Ax₂ z) p) :
    let E1 : ℝ × ℝ → ℂ := fun z ↦ I * partialT q z + partialX (partialX q) z - V' (qb z * q z) * q z
    let E2 : ℝ × ℝ → ℂ := fun z ↦
      -I * partialT qb z + partialX (partialX qb) z - V' (qb z * q z) * qb z
    qb p * partialX E2 p - partialX qb p * E2 p = 0 ∧ qb p * E1 p - q p * E2 p = 0 := by
  intro E1 E2
  have hz1 : qb p * E1 p - q p * E2 p +
      (Ax₁ p / qb p ^ 2) * (qb p * partialX E2 p - partialX qb p * E2 p) = 0 := by
    have hid1 := linearConnection_sxx_identity hq hqb hAx1 hAt1 hV' hqb0 heqm1 hricc1 p
    linear_combination -hid1 + hsxx1
  have hz2 : qb p * E1 p - q p * E2 p +
      (Ax₂ p / qb p ^ 2) * (qb p * partialX E2 p - partialX qb p * E2 p) = 0 := by
    have hid2 := linearConnection_sxx_identity hq hqb hAx2 hAt2 hV' hqb0 heqm2 hricc2 p
    linear_combination -hid2 + hsxx2
  have hE2x : qb p * partialX E2 p - partialX qb p * E2 p = 0 :=
    (mul_eq_zero.mp (by linear_combination hz1 - hz2 : ((Ax₁ p - Ax₂ p) / qb p ^ 2) *
        (qb p * partialX E2 p - partialX qb p * E2 p) = 0)).resolve_left
      (div_ne_zero (sub_ne_zero.mpr hne) (pow_ne_zero 2 (hqb0 p)))
  exact ⟨hE2x, by rw [hE2x, mul_zero, add_zero] at hz1; exact hz1⟩

/-- Gauge transformation `φ ↦ exp(Λ) φ`, `𝒜_x ↦ 𝒜_x + ∂ₓ Λ`, `𝒜_t ↦ 𝒜_t + ∂ₜ Λ` preserves
`IsLinearConnection`. -/
theorem gauge_transformation_connection {φ Ax At Λ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hΛ : ContDiff ℝ (⊤ : ℕ∞) Λ)
    (hconn : IsLinearConnection φ Ax At) :
    IsLinearConnection (fun p ↦ Complex.exp (Λ p) * φ p)
      (fun p ↦ Ax p + partialX Λ p) (fun p ↦ At p + partialT Λ p) := by
  intro p
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ Complex.exp (Λ z)) :=
    (Complex.contDiff_exp (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).comp hΛ
  have hex : partialX (fun z ↦ Complex.exp (Λ z)) p = Complex.exp (Λ p) * partialX Λ p := by
    simpa [partialX_apply, Function.comp_def, smul_eq_mul, mul_comm] using
      ((Complex.hasDerivAt_exp (Λ p)).scomp p.1 (dx hΛ p).hasDerivAt).deriv
  have het : partialT (fun z ↦ Complex.exp (Λ z)) p = Complex.exp (Λ p) * partialT Λ p := by
    simpa [partialT_apply, Function.comp_def, smul_eq_mul, mul_comm] using
      ((Complex.hasDerivAt_exp (Λ p)).scomp p.2 (dt hΛ p).hasDerivAt).deriv
  exact ⟨by rw [partialX_mul (dx he p) (dx hφ p), hex, (hconn p).1]; ring,
    by rw [partialT_mul (dt he p) (dt hφ p), het, (hconn p).2]; ring⟩

/-- Zero curvature `∂ₜ 𝒜_x - ∂ₓ 𝒜_t` is invariant under gauge transformations `Λ`. -/
theorem gauge_transformation_eqm {Ax At Λ : ℝ × ℝ → ℂ}
    (hAx : ContDiff ℝ (⊤ : ℕ∞) Ax) (hAt : ContDiff ℝ (⊤ : ℕ∞) At)
    (hΛ : ContDiff ℝ (⊤ : ℕ∞) Λ) (p : ℝ × ℝ) :
    partialT (fun z ↦ Ax z + partialX Λ z) p - partialX (fun z ↦ At z + partialT Λ z) p =
      partialT Ax p - partialX At p := by
  rw [partialT_add (dt hAx p) (dt (contDiff_partialX_infty hΛ) p),
    partialX_add (dx hAt p) (dx (contDiff_partialT_infty hΛ) p),
    partialT_partialX_eq (hΛ.of_le (by simp)) p]; ring

/-- Repaired Riccati equation for `Ω = ∂ₓ Λ` relating `𝒜_x = A_x - Ω` to `A_x`. -/
theorem gauge_omega_riccati {Ax Ω q qb : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hAx : ContDiff ℝ (⊤ : ℕ∞) Ax) (hΩ : ContDiff ℝ (⊤ : ℕ∞) Ω) (p : ℝ × ℝ)
    (hricc : qb p * partialX (fun z ↦ Ax z - Ω z) p =
      qb p * (-2 * I * ζ * (Ax p - Ω p) - (Ax p - Ω p) ^ 2 - qb p * q p) +
        partialX qb p * (Ax p - Ω p)) :
    qb p * partialX Ω p = qb p * Ω p ^ 2 - ((2 * I * ζ + 2 * Ax p) * qb p - partialX qb p) * Ω p +
      qb p * (2 * I * ζ * Ax p + Ax p ^ 2 + qb p * q p + partialX Ax p) - partialX qb p * Ax p := by
  rw [partialX_sub (dx hAx p) (dx hΩ p)] at hricc; linear_combination -hricc

/-! ### Rational-Integral Linear Systems and `2×2` Diagonal Zero-Curvature -/

/-- Coefficient `b₀` in `A_t`. -/
noncomputable def linB0 (V' : ℂ → ℂ) (q qb a0 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (1 / 2 : ℂ) * I * partialX (fun z ↦ qb z ^ 2) p *
      (2 * partialT a0 p + partialX (fun z ↦ V' (qb z * q z)) p * partialX qb p) +
    I * partialX qb p ^ 2 *
      (V' (qb p * q p) * partialX qb p - partialX (partialX (partialX qb)) p) +
    2 * a0 p * (qb p ^ 2 * partialX (fun z ↦ V' (qb z * q z)) p +
      partialX qb p * partialX (partialX qb) p - qb p * partialX (partialX (partialX qb)) p)

/-- Unfolding lemma for `linB0`. -/
theorem linB0_def (V' : ℂ → ℂ) (q qb a0 : ℝ × ℝ → ℂ) :
    linB0 V' q qb a0 = fun p ↦ (1 / 2 : ℂ) * I * partialX (fun z ↦ qb z ^ 2) p *
        (2 * partialT a0 p + partialX (fun z ↦ V' (qb z * q z)) p * partialX qb p) +
      I * partialX qb p ^ 2 *
        (V' (qb p * q p) * partialX qb p - partialX (partialX (partialX qb)) p) +
      2 * a0 p * (qb p ^ 2 * partialX (fun z ↦ V' (qb z * q z)) p +
        partialX qb p * partialX (partialX qb) p -
        qb p * partialX (partialX (partialX qb)) p) := (rfl)

/-- Pointwise evaluation lemma for `linB0`. -/
@[simp] theorem linB0_apply (V' : ℂ → ℂ) (q qb a0 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    linB0 V' q qb a0 p = (1 / 2 : ℂ) * I * partialX (fun z ↦ qb z ^ 2) p *
        (2 * partialT a0 p + partialX (fun z ↦ V' (qb z * q z)) p * partialX qb p) +
      I * partialX qb p ^ 2 *
        (V' (qb p * q p) * partialX qb p - partialX (partialX (partialX qb)) p) +
      2 * a0 p * (qb p ^ 2 * partialX (fun z ↦ V' (qb z * q z)) p +
        partialX qb p * partialX (partialX qb) p -
        qb p * partialX (partialX (partialX qb)) p) := (rfl)

/-- Coefficient `b₁` in `A_t`. -/
noncomputable def linB1 (V' : ℂ → ℂ) (q qb a0 a1 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  2 * qb p ^ 2 * (2 * partialT a0 p + partialX (fun z ↦ V' (qb z * q z)) p *
      (a1 p + 2 * partialX qb p)) + 2 * a1 p * partialX qb p * partialX (partialX qb) p +
    qb p * (2 * I * partialT a1 p * partialX qb p + 4 * V' (qb p * q p) * partialX qb p ^ 2 -
      2 * (a1 p + 2 * partialX qb p) * partialX (partialX (partialX qb)) p)

/-- Unfolding lemma for `linB1`. -/
theorem linB1_def (V' : ℂ → ℂ) (q qb a0 a1 : ℝ × ℝ → ℂ) :
    linB1 V' q qb a0 a1 = fun p ↦ 2 * qb p ^ 2 * (2 * partialT a0 p +
        partialX (fun z ↦ V' (qb z * q z)) p * (a1 p + 2 * partialX qb p)) +
      2 * a1 p * partialX qb p * partialX (partialX qb) p +
      qb p * (2 * I * partialT a1 p * partialX qb p + 4 * V' (qb p * q p) * partialX qb p ^ 2 -
        2 * (a1 p + 2 * partialX qb p) * partialX (partialX (partialX qb)) p) := (rfl)

/-- Pointwise evaluation lemma for `linB1`. -/
@[simp] theorem linB1_apply (V' : ℂ → ℂ) (q qb a0 a1 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    linB1 V' q qb a0 a1 p = 2 * qb p ^ 2 * (2 * partialT a0 p +
        partialX (fun z ↦ V' (qb z * q z)) p * (a1 p + 2 * partialX qb p)) +
      2 * a1 p * partialX qb p * partialX (partialX qb) p +
      qb p * (2 * I * partialT a1 p * partialX qb p + 4 * V' (qb p * q p) * partialX qb p ^ 2 -
        2 * (a1 p + 2 * partialX qb p) * partialX (partialX (partialX qb)) p) := (rfl)

/-- Repaired coefficient `b₂` (prefactor `4`) in `A_t`. -/
noncomputable def linB2 (V' : ℂ → ℂ) (q qb a1 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  4 * qb p ^ 2 * (partialT a1 p - I * (qb p * partialX (fun z ↦ V' (qb z * q z)) p +
    V' (qb p * q p) * partialX qb p - partialX (partialX (partialX qb)) p))

/-- Unfolding lemma for `linB2`. -/
theorem linB2_def (V' : ℂ → ℂ) (q qb a1 : ℝ × ℝ → ℂ) :
    linB2 V' q qb a1 = fun p ↦ 4 * qb p ^ 2 * (partialT a1 p -
      I * (qb p * partialX (fun z ↦ V' (qb z * q z)) p +
        V' (qb p * q p) * partialX qb p - partialX (partialX (partialX qb)) p)) := (rfl)

/-- Pointwise evaluation lemma for `linB2`. -/
@[simp] theorem linB2_apply (V' : ℂ → ℂ) (q qb a1 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    linB2 V' q qb a1 p = 4 * qb p ^ 2 * (partialT a1 p -
      I * (qb p * partialX (fun z ↦ V' (qb z * q z)) p +
        V' (qb p * q p) * partialX qb p - partialX (partialX (partialX qb)) p)) := (rfl)

/-- Spatial connection `A_x` for the `q̄` sector. -/
noncomputable def linAx (qb a0 a1 : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  -ζ * partialX qb p + 2 * qb p * ((a0 p * ζ + ζ ^ 2 * a1 p) / (2 * ζ * qb p + I * partialX qb p))

/-- Unfolding lemma for `linAx`. -/
theorem linAx_def (qb a0 a1 : ℝ × ℝ → ℂ) (ζ : ℂ) : linAx qb a0 a1 ζ = fun p ↦ -ζ * partialX qb p +
    2 * qb p * ((a0 p * ζ + ζ ^ 2 * a1 p) / (2 * ζ * qb p + I * partialX qb p)) := (rfl)

/-- Pointwise evaluation lemma for `linAx`. -/
@[simp] theorem linAx_apply (qb a0 a1 : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : linAx qb a0 a1 ζ p =
    -ζ * partialX qb p +
      2 * qb p * ((a0 p * ζ + ζ ^ 2 * a1 p) / (2 * ζ * qb p + I * partialX qb p)) := (rfl)

/-- Repaired temporal connection `A_t` for the `q̄` sector. -/
noncomputable def linAt (V' : ℂ → ℂ) (q qb a0 a1 : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  ζ * ∫ y in (0 : ℝ)..p.1, (linB0 V' q qb a0 (y, p.2) + linB1 V' q qb a0 a1 (y, p.2) * ζ +
      linB2 V' q qb a1 (y, p.2) * ζ ^ 2) / (2 * ζ * qb (y, p.2) + I * partialX qb (y, p.2)) ^ 2

/-- Unfolding lemma for `linAt`. -/
theorem linAt_def (V' : ℂ → ℂ) (q qb a0 a1 : ℝ × ℝ → ℂ) (ζ : ℂ) : linAt V' q qb a0 a1 ζ = fun p ↦
    ζ * ∫ y in (0 : ℝ)..p.1, (linB0 V' q qb a0 (y, p.2) + linB1 V' q qb a0 a1 (y, p.2) * ζ +
        linB2 V' q qb a1 (y, p.2) * ζ ^ 2) /
      (2 * ζ * qb (y, p.2) + I * partialX qb (y, p.2)) ^ 2 := (rfl)

/-- Pointwise evaluation lemma for `linAt`. -/
@[simp] theorem linAt_apply (V' : ℂ → ℂ) (q qb a0 a1 : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) :
    linAt V' q qb a0 a1 ζ p = ζ * ∫ y in (0 : ℝ)..p.1,
      (linB0 V' q qb a0 (y, p.2) + linB1 V' q qb a0 a1 (y, p.2) * ζ +
        linB2 V' q qb a1 (y, p.2) * ζ ^ 2) /
      (2 * ζ * qb (y, p.2) + I * partialX qb (y, p.2)) ^ 2 := (rfl)

/-- Dual coefficient `b̃₀` in `Ã_t`. -/
noncomputable def linTildeB0 (V' : ℂ → ℂ) (q qb ta0 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (1 / 2 : ℂ) * I * partialX (fun z ↦ q z ^ 2) p *
      (2 * partialT ta0 p - partialX (fun z ↦ V' (qb z * q z)) p * partialX q p) -
    I * partialX q p ^ 2 * (V' (qb p * q p) * partialX q p - partialX (partialX (partialX q)) p) -
    2 * ta0 p * (q p ^ 2 * partialX (fun z ↦ V' (qb z * q z)) p +
      partialX q p * partialX (partialX q) p - q p * partialX (partialX (partialX q)) p)

/-- Unfolding lemma for `linTildeB0`. -/
theorem linTildeB0_def (V' : ℂ → ℂ) (q qb ta0 : ℝ × ℝ → ℂ) :
    linTildeB0 V' q qb ta0 = fun p ↦ (1 / 2 : ℂ) * I * partialX (fun z ↦ q z ^ 2) p *
        (2 * partialT ta0 p - partialX (fun z ↦ V' (qb z * q z)) p * partialX q p) -
      I * partialX q p ^ 2 *
        (V' (qb p * q p) * partialX q p - partialX (partialX (partialX q)) p) -
      2 * ta0 p * (q p ^ 2 * partialX (fun z ↦ V' (qb z * q z)) p +
        partialX q p * partialX (partialX q) p -
        q p * partialX (partialX (partialX q)) p) := (rfl)

/-- Pointwise evaluation lemma for `linTildeB0`. -/
@[simp] theorem linTildeB0_apply (V' : ℂ → ℂ) (q qb ta0 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    linTildeB0 V' q qb ta0 p = (1 / 2 : ℂ) * I * partialX (fun z ↦ q z ^ 2) p *
        (2 * partialT ta0 p - partialX (fun z ↦ V' (qb z * q z)) p * partialX q p) -
      I * partialX q p ^ 2 *
        (V' (qb p * q p) * partialX q p - partialX (partialX (partialX q)) p) -
      2 * ta0 p * (q p ^ 2 * partialX (fun z ↦ V' (qb z * q z)) p +
        partialX q p * partialX (partialX q) p -
        q p * partialX (partialX (partialX q)) p) := (rfl)

/-- Dual coefficient `b̃₁` in `Ã_t`. -/
noncomputable def linTildeB1 (V' : ℂ → ℂ) (q qb ta0 ta1 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -2 * q p ^ 2 * (2 * partialT ta0 p + partialX (fun z ↦ V' (qb z * q z)) p *
      (ta1 p - 2 * partialX q p)) - 2 * ta1 p * partialX q p * partialX (partialX q) p +
    q p * (2 * I * partialT ta1 p * partialX q p + 4 * V' (qb p * q p) * partialX q p ^ 2 +
      2 * (ta1 p - 2 * partialX q p) * partialX (partialX (partialX q)) p)

/-- Unfolding lemma for `linTildeB1`. -/
theorem linTildeB1_def (V' : ℂ → ℂ) (q qb ta0 ta1 : ℝ × ℝ → ℂ) :
    linTildeB1 V' q qb ta0 ta1 = fun p ↦ -2 * q p ^ 2 * (2 * partialT ta0 p +
        partialX (fun z ↦ V' (qb z * q z)) p * (ta1 p - 2 * partialX q p)) -
      2 * ta1 p * partialX q p * partialX (partialX q) p +
      q p * (2 * I * partialT ta1 p * partialX q p + 4 * V' (qb p * q p) * partialX q p ^ 2 +
        2 * (ta1 p - 2 * partialX q p) * partialX (partialX (partialX q)) p) := (rfl)

/-- Pointwise evaluation lemma for `linTildeB1`. -/
@[simp] theorem linTildeB1_apply (V' : ℂ → ℂ) (q qb ta0 ta1 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    linTildeB1 V' q qb ta0 ta1 p = -2 * q p ^ 2 * (2 * partialT ta0 p +
        partialX (fun z ↦ V' (qb z * q z)) p * (ta1 p - 2 * partialX q p)) -
      2 * ta1 p * partialX q p * partialX (partialX q) p +
      q p * (2 * I * partialT ta1 p * partialX q p + 4 * V' (qb p * q p) * partialX q p ^ 2 +
        2 * (ta1 p - 2 * partialX q p) * partialX (partialX (partialX q)) p) := (rfl)

/-- Repaired dual coefficient `b̃₂` (prefactor `-4`) in `Ã_t`. -/
noncomputable def linTildeB2 (V' : ℂ → ℂ) (q qb ta1 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -4 * q p ^ 2 * (partialT ta1 p - I * (q p * partialX (fun z ↦ V' (qb z * q z)) p +
    V' (qb p * q p) * partialX q p - partialX (partialX (partialX q)) p))

/-- Unfolding lemma for `linTildeB2`. -/
theorem linTildeB2_def (V' : ℂ → ℂ) (q qb ta1 : ℝ × ℝ → ℂ) :
    linTildeB2 V' q qb ta1 = fun p ↦ -4 * q p ^ 2 * (partialT ta1 p -
      I * (q p * partialX (fun z ↦ V' (qb z * q z)) p +
        V' (qb p * q p) * partialX q p - partialX (partialX (partialX q)) p)) := (rfl)

/-- Pointwise evaluation lemma for `linTildeB2`. -/
@[simp] theorem linTildeB2_apply (V' : ℂ → ℂ) (q qb ta1 : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    linTildeB2 V' q qb ta1 p = -4 * q p ^ 2 * (partialT ta1 p -
      I * (q p * partialX (fun z ↦ V' (qb z * q z)) p +
        V' (qb p * q p) * partialX q p - partialX (partialX (partialX q)) p)) := (rfl)

/-- Spatial connection `Ã_x` for the `q` sector. -/
noncomputable def linTildeAx (q ta0 ta1 : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  ζ * partialX q p + 2 * q p * ((ta0 p * ζ + ζ ^ 2 * ta1 p) / (2 * ζ * q p - I * partialX q p))

/-- Unfolding lemma for `linTildeAx`. -/
theorem linTildeAx_def (q ta0 ta1 : ℝ × ℝ → ℂ) (ζ : ℂ) : linTildeAx q ta0 ta1 ζ = fun p ↦
    ζ * partialX q p +
      2 * q p * ((ta0 p * ζ + ζ ^ 2 * ta1 p) / (2 * ζ * q p - I * partialX q p)) := (rfl)

/-- Pointwise evaluation lemma for `linTildeAx`. -/
@[simp] theorem linTildeAx_apply (q ta0 ta1 : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) :
    linTildeAx q ta0 ta1 ζ p = ζ * partialX q p +
      2 * q p * ((ta0 p * ζ + ζ ^ 2 * ta1 p) / (2 * ζ * q p - I * partialX q p)) := (rfl)

/-- Repaired temporal connection `Ã_t` for the `q` sector. -/
noncomputable def linTildeAt (V' : ℂ → ℂ) (q qb ta0 ta1 : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  -ζ * ∫ y in (0 : ℝ)..p.1, (linTildeB0 V' q qb ta0 (y, p.2) +
      linTildeB1 V' q qb ta0 ta1 (y, p.2) * ζ + linTildeB2 V' q qb ta1 (y, p.2) * ζ ^ 2) /
    (2 * ζ * q (y, p.2) - I * partialX q (y, p.2)) ^ 2

/-- Unfolding lemma for `linTildeAt`. -/
theorem linTildeAt_def (V' : ℂ → ℂ) (q qb ta0 ta1 : ℝ × ℝ → ℂ) (ζ : ℂ) :
    linTildeAt V' q qb ta0 ta1 ζ = fun p ↦ -ζ * ∫ y in (0 : ℝ)..p.1,
      (linTildeB0 V' q qb ta0 (y, p.2) + linTildeB1 V' q qb ta0 ta1 (y, p.2) * ζ +
        linTildeB2 V' q qb ta1 (y, p.2) * ζ ^ 2) /
      (2 * ζ * q (y, p.2) - I * partialX q (y, p.2)) ^ 2 := (rfl)

/-- Pointwise evaluation lemma for `linTildeAt`. -/
@[simp] theorem linTildeAt_apply (V' : ℂ → ℂ) (q qb ta0 ta1 : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) :
    linTildeAt V' q qb ta0 ta1 ζ p = -ζ * ∫ y in (0 : ℝ)..p.1,
      (linTildeB0 V' q qb ta0 (y, p.2) + linTildeB1 V' q qb ta0 ta1 (y, p.2) * ζ +
        linTildeB2 V' q qb ta1 (y, p.2) * ζ ^ 2) /
      (2 * ζ * q (y, p.2) - I * partialX q (y, p.2)) ^ 2 := (rfl)

/-- Shifted parity and delayed time reversal sends the spatial connection `linAx` to the dual
spatial connection `linTildeAx` when `(q, q̄)` is a parity-conjugate pair and `ãᵢ = aᵢ ∘ P̃`. -/
theorem linAx_shiftedParity {x₀ t₀ : ℝ} {q qb a0 a1 ta0 ta1 : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hp : IsParityConjugatePair x₀ t₀ q qb) (hqb : Differentiable ℝ qb)
    (hta0 : ∀ z : ℝ × ℝ, ta0 z = a0 (shiftedParity x₀ t₀ z))
    (hta1 : ∀ z : ℝ × ℝ, ta1 z = a1 (shiftedParity x₀ t₀ z)) (p : ℝ × ℝ) :
    linAx qb a0 a1 ζ (shiftedParity x₀ t₀ p) = linTildeAx q ta0 ta1 ζ p := by
  have hqx : partialX q p = -partialX qb (shiftedParity x₀ t₀ p) := by
    have hq_fn : q = fun z ↦ qb (shiftedParity x₀ t₀ z) := funext fun z ↦ (hp.qb_apply z).symm
    conv_lhs => rw [hq_fn]
    exact partialX_comp_shiftedParity hqb p
  have hqbx : partialX qb (shiftedParity x₀ t₀ p) = -partialX q p := by linear_combination hqx
  simp only [linAx_apply, linTildeAx_apply, hp.qb_apply p, hqbx, ← hta0 p, ← hta1 p]
  ring_nf

/-- Fundamental Theorem of Calculus verification for `linAt`. -/
theorem partialX_linAt_eq {V' : ℂ → ℂ} {q qb a0 a1 : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hqb : ContDiff ℝ (⊤ : ℕ∞) qb) (ha0 : ContDiff ℝ (⊤ : ℕ∞) a0) (ha1 : ContDiff ℝ (⊤ : ℕ∞) a1)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ)
    (hdenom : ∀ y ∈ Set.uIcc 0 p.1, 2 * ζ * qb (y, p.2) + I * partialX qb (y, p.2) ≠ 0) :
    partialX (linAt V' q qb a0 a1 ζ) p =
      ζ * (linB0 V' q qb a0 p + linB1 V' q qb a0 a1 p * ζ + linB2 V' q qb a1 p * ζ ^ 2) /
        (2 * ζ * qb p + I * partialX qb p) ^ 2 := by
  have cqb := cx hqb p.2; have cqbx := cx (contDiff_partialX_infty hqb) p.2
  have cqbxx := cx (cd_x2 hqb) p.2; have cqbxxx := cx (cd_x3 hqb) p.2
  have ca0 := cx ha0 p.2; have ca0t := cx (contDiff_partialT_infty ha0) p.2
  have ca1 := cx ha1 p.2; have ca1t := cx (contDiff_partialT_infty ha1) p.2
  have cV' := cx hV' p.2; have cV'x := cx (contDiff_partialX_infty hV') p.2
  have cb0 : Continuous (fun y ↦ linB0 V' q qb a0 (y, p.2)) := by
    simp only [linB0_apply]
    exact ((((cx (contDiff_partialX_infty (hqb.pow 2)) p.2).const_mul ((1 / 2 : ℂ) * I)).mul
      ((ca0t.const_mul 2).add (cV'x.mul cqbx))).add (((cqbx.pow 2).const_mul I).mul
      ((cV'.mul cqbx).sub cqbxxx))).add ((ca0.const_mul 2).mul
      ((((cqb.pow 2).mul cV'x).add (cqbx.mul cqbxx)).sub (cqb.mul cqbxxx)))
  have cb1 : Continuous (fun y ↦ linB1 V' q qb a0 a1 (y, p.2)) := by
    simp only [linB1_apply]
    exact ((((cqb.pow 2).const_mul 2).mul ((ca0t.const_mul 2).add
      (cV'x.mul (ca1.add (cqbx.const_mul 2))))).add (((ca1.const_mul 2).mul cqbx).mul cqbxx)).add
      (cqb.mul ((((ca1t.const_mul (2 * I)).mul cqbx).add ((cV'.const_mul 4).mul (cqbx.pow 2))).sub
      (((ca1.add (cqbx.const_mul 2)).const_mul 2).mul cqbxxx)))
  have cb2 : Continuous (fun y ↦ linB2 V' q qb a1 (y, p.2)) := by
    simp only [linB2_apply]
    exact ((cqb.pow 2).const_mul 4).mul (ca1t.sub
      ((((cqb.mul cV'x).add (cV'.mul cqbx)).sub cqbxxx).const_mul I))
  rw [partialX_apply]; simp only [linAt_apply]
  exact deriv_const_mul_integral_div ((cb0.add (cb1.mul_const ζ)).add (cb2.mul_const (ζ ^ 2)))
    ((cqb.const_mul (2 * ζ)).add (cqbx.const_mul I)) hdenom

/-- Fundamental Theorem of Calculus verification for `linTildeAt`. -/
theorem partialX_linTildeAt_eq {V' : ℂ → ℂ} {q qb ta0 ta1 : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hta0 : ContDiff ℝ (⊤ : ℕ∞) ta0) (hta1 : ContDiff ℝ (⊤ : ℕ∞) ta1)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z))) (p : ℝ × ℝ)
    (hdenom : ∀ y ∈ Set.uIcc 0 p.1, 2 * ζ * q (y, p.2) - I * partialX q (y, p.2) ≠ 0) :
    partialX (linTildeAt V' q qb ta0 ta1 ζ) p =
      -ζ * (linTildeB0 V' q qb ta0 p + linTildeB1 V' q qb ta0 ta1 p * ζ +
        linTildeB2 V' q qb ta1 p * ζ ^ 2) / (2 * ζ * q p - I * partialX q p) ^ 2 := by
  have cq := cx hq p.2; have cqx := cx (contDiff_partialX_infty hq) p.2
  have cqxx := cx (cd_x2 hq) p.2; have cqxxx := cx (cd_x3 hq) p.2
  have cta0 := cx hta0 p.2; have cta0t := cx (contDiff_partialT_infty hta0) p.2
  have cta1 := cx hta1 p.2; have cta1t := cx (contDiff_partialT_infty hta1) p.2
  have cV' := cx hV' p.2; have cV'x := cx (contDiff_partialX_infty hV') p.2
  have ctb0 : Continuous (fun y ↦ linTildeB0 V' q qb ta0 (y, p.2)) := by
    simp only [linTildeB0_apply]
    exact ((((cx (contDiff_partialX_infty (hq.pow 2)) p.2).const_mul ((1 / 2 : ℂ) * I)).mul
      ((cta0t.const_mul 2).sub (cV'x.mul cqx))).sub (((cqx.pow 2).const_mul I).mul
      ((cV'.mul cqx).sub cqxxx))).sub ((cta0.const_mul 2).mul
      ((((cq.pow 2).mul cV'x).add (cqx.mul cqxx)).sub (cq.mul cqxxx)))
  have ctb1 : Continuous (fun y ↦ linTildeB1 V' q qb ta0 ta1 (y, p.2)) := by
    simp only [linTildeB1_apply]
    exact ((((cq.pow 2).const_mul (-2)).mul ((cta0t.const_mul 2).add
      (cV'x.mul (cta1.sub (cqx.const_mul 2))))).sub (((cta1.const_mul 2).mul cqx).mul cqxx)).add
      (cq.mul ((((cta1t.const_mul (2 * I)).mul cqx).add ((cV'.const_mul 4).mul (cqx.pow 2))).add
      (((cta1.sub (cqx.const_mul 2)).const_mul 2).mul cqxxx)))
  have ctb2 : Continuous (fun y ↦ linTildeB2 V' q qb ta1 (y, p.2)) := by
    simp only [linTildeB2_apply]
    exact ((cq.pow 2).const_mul (-4)).mul (cta1t.sub
      ((((cq.mul cV'x).add (cV'.mul cqx)).sub cqxxx).const_mul I))
  rw [partialX_apply]; simp only [linTildeAt_apply]
  exact deriv_const_mul_integral_div ((ctb0.add (ctb1.mul_const ζ)).add (ctb2.mul_const (ζ ^ 2)))
    ((cq.const_mul (2 * ζ)).sub (cqx.const_mul I)) hdenom

/-- Exact repaired polynomial compatibility identity for `(linAx, At)`. -/
theorem lin_zeroCurvature_eq_poly {V' : ℂ → ℂ} {q qb a0 a1 At : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hqb : ContDiff ℝ (⊤ : ℕ∞) qb) (ha0 : ContDiff ℝ (⊤ : ℕ∞) a0)
    (ha1 : ContDiff ℝ (⊤ : ℕ∞) a1) (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (p : ℝ × ℝ) (hD : 2 * ζ * qb p + I * partialX qb p ≠ 0)
    (hAtx : partialX At p = ζ * (linB0 V' q qb a0 p + linB1 V' q qb a0 a1 p * ζ +
      linB2 V' q qb a1 p * ζ ^ 2) / (2 * ζ * qb p + I * partialX qb p) ^ 2) :
    let E2 : ℝ × ℝ → ℂ :=
      fun z ↦ V' (qb z * q z) * qb z + I * partialT qb z - partialX (partialX qb) z
    partialT (linAx qb a0 a1 ζ) p - partialX At p =
      ζ * ((4 * I * qb p ^ 2 * partialX E2 p) * ζ ^ 2 -
          (2 * a1 p * (partialX qb p * (-E2 p) + qb p * partialX E2 p) +
            4 * qb p * partialX qb p * partialX E2 p) * ζ -
          (2 * a0 p * (partialX qb p * (-E2 p) + qb p * partialX E2 p) +
            I * partialX qb p ^ 2 * partialX E2 p)) / (2 * ζ * qb p + I * partialX qb p) ^ 2 := by
  intro E2
  have hAx_t := partialT_rat_conn hqb ha0 ha1 (ζ := ζ) (s1 := -1) (s2 := 1)
    (by simpa [one_mul] using hD)
  simp only [neg_one_mul, one_mul, ← linAx_def] at hAx_t
  have hE2x : partialX E2 p = partialX (fun z ↦ V' (qb z * q z)) p * qb p +
      V' (qb p * q p) * partialX qb p + I * partialX (partialT qb) p -
      partialX (partialX (partialX qb)) p := by
    change partialX (fun z ↦
      V' (qb z * q z) * qb z + I * partialT qb z - partialX (partialX qb) z) p = _
    rw [partialX_sub (((dx hV' p).mul (dx hqb p)).add
        ((dx (contDiff_partialT_infty hqb) p).const_mul I)) (dx (cd_x2 hqb) p),
      partialX_add ((dx hV' p).mul (dx hqb p)) ((dx (contDiff_partialT_infty hqb) p).const_mul I),
      partialX_mul (dx hV' p) (dx hqb p), partialX_const_mul I]
  set D := 2 * ζ * qb p + I * partialX qb p
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have h1 : ∀ x : ℂ, x / D * D ^ 2 = x * D := fun x ↦ by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hD]
  have h2 : ∀ x : ℂ, x / D ^ 2 * D ^ 2 = x := fun x ↦ div_mul_cancel₀ x hD2
  apply eq_div_of_mul_eq hD2
  rw [hAx_t, hAtx, partialT_partialX_eq (hqb.of_le (by simp)) p]
  simp only [sub_mul, add_mul, mul_add, mul_sub, mul_assoc, h1, h2]
  simp only [linB0_apply, linB1_apply, linB2_apply, partialX_sq (dx hqb p), hE2x, E2, D]
  have hI2 : (I ^ 2 + 1 : ℂ) = 0 := by rw [Complex.I_sq]; ring
  linear_combination -(4 * ζ ^ 3 * partialX (partialT qb) p * qb p ^ 2) * hI2

/-- Vanishing of `∂ₜ A_x - ∂ₓ A_t` at 3 distinct nonzero `ζᵢ` yields `∂ₓ E₂ = 0` and the second
MAKNS equation for `q̄` when `∂ₓ q̄ ≠ 0` and `a₀ ≠ 0 ∨ a₁ ≠ 0`. -/
theorem lin_mnls22_of_three_params {V' : ℂ → ℂ} {q qb a0 a1 : ℝ × ℝ → ℂ}
    {At : ℂ → ℝ × ℝ → ℂ} {ζ1 ζ2 ζ3 : ℂ}
    (hqb : ContDiff ℝ (⊤ : ℕ∞) qb) (ha0 : ContDiff ℝ (⊤ : ℕ∞) a0)
    (ha1 : ContDiff ℝ (⊤ : ℕ∞) a1) (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (p : ℝ × ℝ) (h12 : ζ1 ≠ ζ2) (h13 : ζ1 ≠ ζ3) (h23 : ζ2 ≠ ζ3)
    (hz : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), ζ ≠ 0)
    (hD : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), 2 * ζ * qb p + I * partialX qb p ≠ 0)
    (hAtx : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), partialX (At ζ) p =
      ζ * (linB0 V' q qb a0 p + linB1 V' q qb a0 a1 p * ζ + linB2 V' q qb a1 p * ζ ^ 2) /
        (2 * ζ * qb p + I * partialX qb p) ^ 2)
    (hzc : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), partialT (linAx qb a0 a1 ζ) p - partialX (At ζ) p = 0)
    (hqb0 : qb p ≠ 0) :
    let E2 : ℝ × ℝ → ℂ :=
      fun z ↦ V' (qb z * q z) * qb z + I * partialT qb z - partialX (partialX qb) z
    partialX E2 p = 0 ∧
      a0 p * partialX qb p *
        (-I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p) = 0 ∧
      a1 p * partialX qb p *
        (-I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p) = 0 ∧
      (partialX qb p ≠ 0 → (a0 p ≠ 0 ∨ a1 p ≠ 0) →
        -I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p = 0) := by
  intro E2
  have hroot : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), (4 * I * qb p ^ 2 * partialX E2 p) * ζ ^ 2 -
      (2 * a1 p * (partialX qb p * (-E2 p) + qb p * partialX E2 p) +
        1 * 4 * qb p * partialX qb p * partialX E2 p) * ζ -
      (2 * a0 p * (partialX qb p * (-E2 p) + qb p * partialX E2 p) +
        I * partialX qb p ^ 2 * partialX E2 p) = 0 := fun ζ hζ ↦ by
    have heq := lin_zeroCurvature_eq_poly hqb ha0 ha1 hV' p (hD ζ hζ) (hAtx ζ hζ)
    rw [hzc ζ hζ] at heq
    have hmul := congrArg (· * (2 * ζ * qb p + I * partialX qb p) ^ 2) heq.symm
    rw [zero_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (hD ζ hζ))] at hmul
    convert (mul_eq_zero.mp hmul).resolve_left (hz ζ hζ) using 1; ring
  have hneg : -E2 p = -I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p := by
    simp only [E2]; ring
  simpa only [hneg] using three_roots_eom_of_poly h12 h13 h23 hqb0 hroot

/-- Exact repaired polynomial compatibility identity for `(linTildeAx, tAt)`. -/
theorem linTilde_zeroCurvature_eq_poly {V' : ℂ → ℂ} {q qb ta0 ta1 tAt : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hta0 : ContDiff ℝ (⊤ : ℕ∞) ta0)
    (hta1 : ContDiff ℝ (⊤ : ℕ∞) ta1) (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (p : ℝ × ℝ) (hD : 2 * ζ * q p - I * partialX q p ≠ 0)
    (htAtx : partialX tAt p = -ζ * (linTildeB0 V' q qb ta0 p +
      linTildeB1 V' q qb ta0 ta1 p * ζ + linTildeB2 V' q qb ta1 p * ζ ^ 2) /
      (2 * ζ * q p - I * partialX q p) ^ 2) :
    let E1 : ℝ × ℝ → ℂ := fun z ↦ V' (qb z * q z) * q z - I * partialT q z - partialX (partialX q) z
    partialT (linTildeAx q ta0 ta1 ζ) p - partialX tAt p =
      ζ * ((4 * I * q p ^ 2 * partialX E1 p) * ζ ^ 2 -
          (2 * ta1 p * (partialX q p * (-E1 p) + q p * partialX E1 p) -
            4 * q p * partialX q p * partialX E1 p) * ζ -
          (2 * ta0 p * (partialX q p * (-E1 p) + q p * partialX E1 p) +
            I * partialX q p ^ 2 * partialX E1 p)) / (2 * ζ * q p - I * partialX q p) ^ 2 := by
  intro E1
  have htAx_t := partialT_rat_conn hq hta0 hta1 (ζ := ζ) (s1 := 1) (s2 := -1)
    (by simpa [neg_mul, ← sub_eq_add_neg] using hD)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg, ← linTildeAx_def] at htAx_t
  have hE1x : partialX E1 p = partialX (fun z ↦ V' (qb z * q z)) p * q p +
      V' (qb p * q p) * partialX q p - I * partialX (partialT q) p -
      partialX (partialX (partialX q)) p := by
    change partialX (fun z ↦
      V' (qb z * q z) * q z - I * partialT q z - partialX (partialX q) z) p = _
    rw [partialX_sub (((dx hV' p).mul (dx hq p)).sub
        ((dx (contDiff_partialT_infty hq) p).const_mul I)) (dx (cd_x2 hq) p),
      partialX_sub ((dx hV' p).mul (dx hq p)) ((dx (contDiff_partialT_infty hq) p).const_mul I),
      partialX_mul (dx hV' p) (dx hq p), partialX_const_mul I]
  set D := 2 * ζ * q p - I * partialX q p
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have h1 : ∀ x : ℂ, x / D * D ^ 2 = x * D := fun x ↦ by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hD]
  have h2 : ∀ x : ℂ, x / D ^ 2 * D ^ 2 = x := fun x ↦ div_mul_cancel₀ x hD2
  apply eq_div_of_mul_eq hD2
  rw [htAx_t, htAtx, partialT_partialX_eq (hq.of_le (by simp)) p]
  simp only [sub_mul, add_mul, mul_add, mul_sub, mul_assoc, h1, h2]
  simp only [linTildeB0_apply, linTildeB1_apply, linTildeB2_apply, partialX_sq (dx hq p), hE1x,
    E1, D]
  have hI2 : (I ^ 2 + 1 : ℂ) = 0 := by rw [Complex.I_sq]; ring
  linear_combination (4 * ζ ^ 3 * partialX (partialT q) p * q p ^ 2) * hI2

/-- Vanishing of `∂ₜ Ã_x - ∂ₓ Ã_t` at 3 distinct nonzero `ζᵢ` yields `∂ₓ E₁ = 0` and the first
MAKNS equation for `q` when `∂ₓ q ≠ 0` and `ã₀ ≠ 0 ∨ ã₁ ≠ 0`. -/
theorem linTilde_mnls11_of_three_params {V' : ℂ → ℂ} {q qb ta0 ta1 : ℝ × ℝ → ℂ}
    {tAt : ℂ → ℝ × ℝ → ℂ} {ζ1 ζ2 ζ3 : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hta0 : ContDiff ℝ (⊤ : ℕ∞) ta0)
    (hta1 : ContDiff ℝ (⊤ : ℕ∞) ta1) (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (p : ℝ × ℝ) (h12 : ζ1 ≠ ζ2) (h13 : ζ1 ≠ ζ3) (h23 : ζ2 ≠ ζ3)
    (hz : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), ζ ≠ 0)
    (hD : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), 2 * ζ * q p - I * partialX q p ≠ 0)
    (htAtx : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), partialX (tAt ζ) p = -ζ * (linTildeB0 V' q qb ta0 p +
      linTildeB1 V' q qb ta0 ta1 p * ζ + linTildeB2 V' q qb ta1 p * ζ ^ 2) /
      (2 * ζ * q p - I * partialX q p) ^ 2)
    (hzc : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ),
      partialT (linTildeAx q ta0 ta1 ζ) p - partialX (tAt ζ) p = 0) (hq0 : q p ≠ 0) :
    let E1 : ℝ × ℝ → ℂ :=
      fun z ↦ V' (qb z * q z) * q z - I * partialT q z - partialX (partialX q) z
    partialX E1 p = 0 ∧
      ta0 p * partialX q p *
        (I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p) = 0 ∧
      ta1 p * partialX q p *
        (I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p) = 0 ∧
      (partialX q p ≠ 0 → (ta0 p ≠ 0 ∨ ta1 p ≠ 0) →
        I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p = 0) := by
  intro E1
  have hroot : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), (4 * I * q p ^ 2 * partialX E1 p) * ζ ^ 2 -
      (2 * ta1 p * (partialX q p * (-E1 p) + q p * partialX E1 p) +
        (-1) * 4 * q p * partialX q p * partialX E1 p) * ζ -
      (2 * ta0 p * (partialX q p * (-E1 p) + q p * partialX E1 p) +
        I * partialX q p ^ 2 * partialX E1 p) = 0 := fun ζ hζ ↦ by
    have heq := linTilde_zeroCurvature_eq_poly hq hta0 hta1 hV' p (hD ζ hζ) (htAtx ζ hζ)
    rw [hzc ζ hζ] at heq
    have hmul := congrArg (· * (2 * ζ * q p - I * partialX q p) ^ 2) heq.symm
    rw [zero_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (hD ζ hζ))] at hmul
    convert (mul_eq_zero.mp hmul).resolve_left (hz ζ hζ) using 1; ring
  have hneg : -E1 p = I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p := by
    simp only [E1]; ring
  simpa only [hneg] using three_roots_eom_of_poly h12 h13 h23 hq0 hroot

/-- On any smooth MAKNS solution, `(linAx, linAt)` has vanishing curvature
`∂ₜ A_x - ∂ₓ A_t = 0`. -/
theorem linAt_zeroCurvature_of_makns {V' : ℂ → ℂ} {q qb a0 a1 : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hqb : ContDiff ℝ (⊤ : ℕ∞) qb) (ha0 : ContDiff ℝ (⊤ : ℕ∞) a0) (ha1 : ContDiff ℝ (⊤ : ℕ∞) a1)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z))) (hmakns : IsMaknsSolution V' q qb)
    (p : ℝ × ℝ)
    (hdenom : ∀ y ∈ Set.uIcc 0 p.1, 2 * ζ * qb (y, p.2) + I * partialX qb (y, p.2) ≠ 0) :
    partialT (linAx qb a0 a1 ζ) p - partialX (linAt V' q qb a0 a1 ζ) p = 0 := by
  have heq := lin_zeroCurvature_eq_poly hqb ha0 ha1 hV' p (hdenom p.1 Set.right_mem_uIcc)
    (partialX_linAt_eq hqb ha0 ha1 hV' p hdenom)
  dsimp only at heq
  have hE2 : ∀ z, V' (qb z * q z) * qb z + I * partialT qb z - partialX (partialX qb) z = 0 :=
    fun z ↦ by linear_combination -((isMaknsSolution_iff V' q qb).mp hmakns z).2
  have hE2x : partialX (fun z ↦
      V' (qb z * q z) * qb z + I * partialT qb z - partialX (partialX qb) z) p = 0 := by
    rw [show (fun z ↦ V' (qb z * q z) * qb z + I * partialT qb z - partialX (partialX qb) z) =
      fun _ ↦ 0 from funext hE2, partialX_const]
  rw [heq, hE2 p, hE2x]; simp

/-- On any smooth MAKNS solution, `(linTildeAx, linTildeAt)` has vanishing curvature. -/
theorem linTildeAt_zeroCurvature_of_makns {V' : ℂ → ℂ} {q qb ta0 ta1 : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hta0 : ContDiff ℝ (⊤ : ℕ∞) ta0) (hta1 : ContDiff ℝ (⊤ : ℕ∞) ta1)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z))) (hmakns : IsMaknsSolution V' q qb)
    (p : ℝ × ℝ)
    (hdenom : ∀ y ∈ Set.uIcc 0 p.1, 2 * ζ * q (y, p.2) - I * partialX q (y, p.2) ≠ 0) :
    partialT (linTildeAx q ta0 ta1 ζ) p - partialX (linTildeAt V' q qb ta0 ta1 ζ) p = 0 := by
  have heq := linTilde_zeroCurvature_eq_poly hq hta0 hta1 hV' p (hdenom p.1 Set.right_mem_uIcc)
    (partialX_linTildeAt_eq hq hta0 hta1 hV' p hdenom)
  dsimp only at heq
  have hE1 : ∀ z, V' (qb z * q z) * q z - I * partialT q z - partialX (partialX q) z = 0 :=
    fun z ↦ by linear_combination -((isMaknsSolution_iff V' q qb).mp hmakns z).1
  have hE1x : partialX (fun z ↦
      V' (qb z * q z) * q z - I * partialT q z - partialX (partialX q) z) p = 0 := by
    rw [show (fun z ↦ V' (qb z * q z) * q z - I * partialT q z - partialX (partialX q) z) =
      fun _ ↦ 0 from funext hE1, partialX_const]
  rw [heq, hE1 p, hE1x]; simp

/-- `2×2` diagonal spatial Lax matrix `ℳ = diag(A_x, Ã_x)`. -/
def maknsMatrixM (Ax tAx : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Ax p, tAx p]

/-- Unfolding lemma for `maknsMatrixM`. -/
theorem maknsMatrixM_def (Ax tAx : ℝ × ℝ → ℂ) :
    maknsMatrixM Ax tAx = fun p ↦ Matrix.diagonal ![Ax p, tAx p] := (rfl)

/-- Pointwise evaluation lemma for `maknsMatrixM`. -/
@[simp] theorem maknsMatrixM_apply (Ax tAx : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    maknsMatrixM Ax tAx p = Matrix.diagonal ![Ax p, tAx p] := (rfl)

/-- `2×2` diagonal temporal Lax matrix `𝒩 = diag(A_t, Ã_t)`. -/
def maknsMatrixN (At tAt : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![At p, tAt p]

/-- Unfolding lemma for `maknsMatrixN`. -/
theorem maknsMatrixN_def (At tAt : ℝ × ℝ → ℂ) :
    maknsMatrixN At tAt = fun p ↦ Matrix.diagonal ![At p, tAt p] := (rfl)

/-- Pointwise evaluation lemma for `maknsMatrixN`. -/
@[simp] theorem maknsMatrixN_apply (At tAt : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    maknsMatrixN At tAt p = Matrix.diagonal ![At p, tAt p] := (rfl)

/-- The commutator `[ℳ, 𝒩] = ℳ 𝒩 - 𝒩 ℳ` vanishes identically for the diagonal `2×2` system. -/
theorem maknsMatrix_commutator_eq_zero (Ax tAx At tAt : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    maknsMatrixM Ax tAx p * maknsMatrixN At tAt p -
      maknsMatrixN At tAt p * maknsMatrixM Ax tAx p = 0 := by
  simp only [maknsMatrixM_apply, maknsMatrixN_apply, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Entrywise `2×2` matrix zero curvature decouples into both scalar connections. -/
theorem maknsMatrix_zeroCurvature_iff (Ax tAx At tAt : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    (∀ i j : Fin 2, partialT (fun z ↦ maknsMatrixM Ax tAx z i j) p -
        partialX (fun z ↦ maknsMatrixN At tAt z i j) p +
        (maknsMatrixM Ax tAx p * maknsMatrixN At tAt p -
          maknsMatrixN At tAt p * maknsMatrixM Ax tAx p) i j = 0) ↔
      partialT Ax p - partialX At p = 0 ∧ partialT tAx p - partialX tAt p = 0 := by
  have hcomm := maknsMatrix_commutator_eq_zero Ax tAx At tAt p
  constructor
  · intro h
    have h00 := h 0 0; have h11 := h 1 1; rw [hcomm, Matrix.zero_apply, add_zero] at h00 h11
    exact ⟨by simpa [maknsMatrixM_apply, maknsMatrixN_apply] using h00,
      by simpa [maknsMatrixM_apply, maknsMatrixN_apply] using h11⟩
  · rintro ⟨h1, h2⟩ i j; rw [hcomm, Matrix.zero_apply, add_zero]
    fin_cases i <;> fin_cases j
    · simpa [maknsMatrixM_apply, maknsMatrixN_apply] using h1
    · simp [maknsMatrixM_apply, maknsMatrixN_apply]
    · simp [maknsMatrixM_apply, maknsMatrixN_apply]
    · simpa [maknsMatrixM_apply, maknsMatrixN_apply] using h2

/-- `2×2` matrix zero curvature across 3 distinct nonzero parameters gives
`IsMaknsSolution V' q qb`. -/
theorem isMaknsSolution_of_maknsMatrix_zeroCurvature {V' : ℂ → ℂ}
    {q qb a0 a1 ta0 ta1 : ℝ × ℝ → ℂ} {ζ1 ζ2 ζ3 : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (ha0 : ContDiff ℝ (⊤ : ℕ∞) a0) (ha1 : ContDiff ℝ (⊤ : ℕ∞) a1)
    (hta0 : ContDiff ℝ (⊤ : ℕ∞) ta0) (hta1 : ContDiff ℝ (⊤ : ℕ∞) ta1)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z)))
    (h12 : ζ1 ≠ ζ2) (h13 : ζ1 ≠ ζ3) (h23 : ζ2 ≠ ζ3)
    (hz : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), ζ ≠ 0)
    (hq0 : ∀ p : ℝ × ℝ, q p ≠ 0) (hqb0 : ∀ p : ℝ × ℝ, qb p ≠ 0)
    (hqx0 : ∀ p : ℝ × ℝ, partialX q p ≠ 0) (hqbx0 : ∀ p : ℝ × ℝ, partialX qb p ≠ 0)
    (ha : ∀ p : ℝ × ℝ, a0 p ≠ 0 ∨ a1 p ≠ 0) (hta : ∀ p : ℝ × ℝ, ta0 p ≠ 0 ∨ ta1 p ≠ 0)
    (hdenom1 : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), ∀ p : ℝ × ℝ, ∀ y ∈ Set.uIcc 0 p.1,
      2 * ζ * qb (y, p.2) + I * partialX qb (y, p.2) ≠ 0)
    (hdenom2 : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), ∀ p : ℝ × ℝ, ∀ y ∈ Set.uIcc 0 p.1,
      2 * ζ * q (y, p.2) - I * partialX q (y, p.2) ≠ 0)
    (hzc : ∀ ζ ∈ ({ζ1, ζ2, ζ3} : Set ℂ), ∀ p : ℝ × ℝ, ∀ i j : Fin 2,
      partialT (fun z ↦ maknsMatrixM (linAx qb a0 a1 ζ) (linTildeAx q ta0 ta1 ζ) z i j) p -
        partialX (fun z ↦
          maknsMatrixN (linAt V' q qb a0 a1 ζ) (linTildeAt V' q qb ta0 ta1 ζ) z i j) p +
        (maknsMatrixM (linAx qb a0 a1 ζ) (linTildeAx q ta0 ta1 ζ) p *
            maknsMatrixN (linAt V' q qb a0 a1 ζ) (linTildeAt V' q qb ta0 ta1 ζ) p -
          maknsMatrixN (linAt V' q qb a0 a1 ζ) (linTildeAt V' q qb ta0 ta1 ζ) p *
            maknsMatrixM (linAx qb a0 a1 ζ) (linTildeAx q ta0 ta1 ζ) p) i j = 0) :
    IsMaknsSolution V' q qb := by
  rw [isMaknsSolution_iff]; intro p
  have hz' := fun ζ hζ ↦ (maknsMatrix_zeroCurvature_iff _ _ _ _ p).mp (hzc ζ hζ p)
  exact ⟨(linTilde_mnls11_of_three_params hq hta0 hta1 hV' p h12 h13 h23 hz
      (fun ζ hζ ↦ hdenom2 ζ hζ p p.1 Set.right_mem_uIcc)
      (fun ζ hζ ↦ partialX_linTildeAt_eq hq hta0 hta1 hV' p (hdenom2 ζ hζ p))
      (fun ζ hζ ↦ (hz' ζ hζ).2) (hq0 p)).2.2.2 (hqx0 p) (hta p),
    (lin_mnls22_of_three_params hqb ha0 ha1 hV' p h12 h13 h23 hz
      (fun ζ hζ ↦ hdenom1 ζ hζ p p.1 Set.right_mem_uIcc)
      (fun ζ hζ ↦ partialX_linAt_eq hqb ha0 ha1 hV' p (hdenom1 ζ hζ p))
      (fun ζ hζ ↦ (hz' ζ hζ).1) (hqb0 p)).2.2.2 (hqbx0 p) (ha p)⟩

/-- Converse: any smooth `IsMaknsSolution V' q qb` satisfies `2×2` matrix zero curvature. -/
theorem maknsMatrix_zeroCurvature_of_isMaknsSolution {V' : ℂ → ℂ}
    {q qb a0 a1 ta0 ta1 : ℝ × ℝ → ℂ} {ζ : ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqb : ContDiff ℝ (⊤ : ℕ∞) qb)
    (ha0 : ContDiff ℝ (⊤ : ℕ∞) a0) (ha1 : ContDiff ℝ (⊤ : ℕ∞) a1)
    (hta0 : ContDiff ℝ (⊤ : ℕ∞) ta0) (hta1 : ContDiff ℝ (⊤ : ℕ∞) ta1)
    (hV' : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ V' (qb z * q z))) (hmakns : IsMaknsSolution V' q qb)
    (p : ℝ × ℝ)
    (hdenom1 : ∀ y ∈ Set.uIcc 0 p.1, 2 * ζ * qb (y, p.2) + I * partialX qb (y, p.2) ≠ 0)
    (hdenom2 : ∀ y ∈ Set.uIcc 0 p.1, 2 * ζ * q (y, p.2) - I * partialX q (y, p.2) ≠ 0) :
    ∀ i j : Fin 2,
      partialT (fun z ↦ maknsMatrixM (linAx qb a0 a1 ζ) (linTildeAx q ta0 ta1 ζ) z i j) p -
        partialX (fun z ↦
          maknsMatrixN (linAt V' q qb a0 a1 ζ) (linTildeAt V' q qb ta0 ta1 ζ) z i j) p +
        (maknsMatrixM (linAx qb a0 a1 ζ) (linTildeAx q ta0 ta1 ζ) p *
            maknsMatrixN (linAt V' q qb a0 a1 ζ) (linTildeAt V' q qb ta0 ta1 ζ) p -
          maknsMatrixN (linAt V' q qb a0 a1 ζ) (linTildeAt V' q qb ta0 ta1 ζ) p *
            maknsMatrixM (linAx qb a0 a1 ζ) (linTildeAx q ta0 ta1 ζ) p) i j = 0 :=
  (maknsMatrix_zeroCurvature_iff _ _ _ _ p).mpr
    ⟨linAt_zeroCurvature_of_makns hqb ha0 ha1 hV' hmakns p hdenom1,
      linTildeAt_zeroCurvature_of_makns hq hta0 hta1 hV' hmakns p hdenom2⟩

/-- `2×2` diagonal gauge transformation matrix `g = diag(exp(-Λ), exp(-Λ̃))` decoupling the two
linear sectors. -/
noncomputable def maknsGaugeMatrix (Λ Λt : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (-Λ p), Complex.exp (-Λt p)]

/-- Unfolding lemma for `maknsGaugeMatrix`. -/
theorem maknsGaugeMatrix_def (Λ Λt : ℝ × ℝ → ℂ) :
    maknsGaugeMatrix Λ Λt =
      fun p ↦ Matrix.diagonal ![Complex.exp (-Λ p), Complex.exp (-Λt p)] := (rfl)

/-- Pointwise evaluation lemma for `maknsGaugeMatrix`. -/
@[simp] theorem maknsGaugeMatrix_apply (Λ Λt : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    maknsGaugeMatrix Λ Λt p =
      Matrix.diagonal ![Complex.exp (-Λ p), Complex.exp (-Λt p)] := (rfl)

/-- Diagonal commutativity `[ℳ, g] = 0` and `[𝒩, g] = 0` between the `2×2` Lax matrices and the
gauge matrix `maknsGaugeMatrix`. -/
theorem maknsGaugeMatrix_commutator_eq_zero (Ax tAx At tAt Λ Λt : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    (maknsMatrixM Ax tAx p * maknsGaugeMatrix Λ Λt p -
        maknsGaugeMatrix Λ Λt p * maknsMatrixM Ax tAx p = 0) ∧
      (maknsMatrixN At tAt p * maknsGaugeMatrix Λ Λt p -
        maknsGaugeMatrix Λ Λt p * maknsMatrixN At tAt p = 0) := by
  simp only [maknsMatrixM_apply, maknsMatrixN_apply, maknsGaugeMatrix_apply,
    Matrix.diagonal_mul_diagonal]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]⟩

/-- Applying the `2×2` diagonal gauge transformation `(φ, φ̃)ᵀ = g · (Φ, Φ̃)ᵀ` maps decoupled
solutions `(Φ, Φ̃)` of `(A_x, A_t)` and `(Ã_x, Ã_t)` with `A_μ = 𝒜_μ + ∂_μ Λ` and
`Ã_μ = 𝒜̃_μ + ∂_μ Λ̃` to decoupled solutions of `(𝒜_x, 𝒜_t)` and `(𝒜̃_x, 𝒜̃_t)`. -/
theorem maknsGaugeMatrix_connection {Φ Φt Ax At tAx tAt cAx cAt ctAx ctAt Λ Λt : ℝ × ℝ → ℂ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦt : ContDiff ℝ (⊤ : ℕ∞) Φt)
    (hΛ : ContDiff ℝ (⊤ : ℕ∞) Λ) (hΛt : ContDiff ℝ (⊤ : ℕ∞) Λt)
    (hconn1 : IsLinearConnection Φ Ax At) (hconn2 : IsLinearConnection Φt tAx tAt)
    (hgx : ∀ p : ℝ × ℝ, Ax p = cAx p + partialX Λ p)
    (hgt : ∀ p : ℝ × ℝ, At p = cAt p + partialT Λ p)
    (htgx : ∀ p : ℝ × ℝ, tAx p = ctAx p + partialX Λt p)
    (htgt : ∀ p : ℝ × ℝ, tAt p = ctAt p + partialT Λt p) :
    let ψ : ℝ × ℝ → Fin 2 → ℂ := fun p ↦ Matrix.mulVec (maknsGaugeMatrix Λ Λt p) ![Φ p, Φt p]
    IsLinearConnection (fun p ↦ ψ p 0) cAx cAt ∧
      IsLinearConnection (fun p ↦ ψ p 1) ctAx ctAt := by
  intro ψ
  have hψ0 : (fun p ↦ ψ p 0) = fun p ↦ Complex.exp (-Λ p) * Φ p := funext fun p ↦ by
    simp [ψ, maknsGaugeMatrix_apply, Matrix.mulVec_diagonal]
  have hψ1 : (fun p ↦ ψ p 1) = fun p ↦ Complex.exp (-Λt p) * Φt p := funext fun p ↦ by
    simp [ψ, maknsGaugeMatrix_apply, Matrix.mulVec_diagonal]
  have hc1 := gauge_transformation_connection hΦ hΛ.neg hconn1
  have hc2 := gauge_transformation_connection hΦt hΛt.neg hconn2
  have hx1 : (fun p ↦ Ax p + partialX (fun z ↦ -Λ z) p) = cAx := funext fun p ↦ by
    rw [hgx p, partialX_neg]; ring
  have ht1 : (fun p ↦ At p + partialT (fun z ↦ -Λ z) p) = cAt := funext fun p ↦ by
    rw [hgt p, partialT_neg]; ring
  have hx2 : (fun p ↦ tAx p + partialX (fun z ↦ -Λt z) p) = ctAx := funext fun p ↦ by
    rw [htgx p, partialX_neg]; ring
  have ht2 : (fun p ↦ tAt p + partialT (fun z ↦ -Λt z) p) = ctAt := funext fun p ↦ by
    rw [htgt p, partialT_neg]; ring
  rw [hx1, ht1] at hc1
  rw [hx2, ht2] at hc2
  rw [hψ0, hψ1]
  exact ⟨hc1, hc2⟩

end Papers.arxiv_2203_14745
