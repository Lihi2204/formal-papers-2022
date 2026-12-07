module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu
   Prakash, Seshasainath Ch., D. Surabhi Pandey, "A Mathematical Modeling Study of COVID-19 With
   Reference to Immigration from Urban to Rural Population", arXiv:2205.05618,
   https://arxiv.org/abs/2205.05618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05618.WellPosedness
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp

/-!
# Disease-Free Equilibrium, Next-Generation Matrix, and Basic Reproduction Number

Formalization of the disease-free equilibrium `E₀`, the next-generation matrix `K_S`, and the
basic reproduction number `ℛ₀` from Chapter 3 of Vamsi et al., *A Mathematical Modeling Study of
COVID-19 With Reference to Immigration from Urban to Rural Population* (`arXiv:2205.05618`).

## Main declarations

- **Disease-free equilibrium `E₀`**: `dfe`, `dfe_def`, `dfe_Su`, `dfe_Sr`, `dfe_Qr`,
  `totalPop_dfe`, `totalPop_dfe_pos`, `dfe_mem_feasibleRegion`, `dfe_mem_posFeasibleRegion`,
  `seirFieldFixedN_dfe`, `seirField_dfe`, `eq_dfe_of_seirFieldFixedN_eq_zero`,
  `eq_dfe_of_infected_zero`.
- **Next-generation matrix & `ℛ₀`**: `dfePropUrban`, `dfePropRural`, `dfePropUrban_eq_explicit`,
  `dfePropRural_eq_explicit`, `infectedIndex`, `infectedJacobianAtDFE`, `ngmTransmission`,
  `ngmTransition`, `ngmTransitionInv`, `ngmFull`, `ngmSmall`, `R0u`, `R0r`, `R0`,
  `R0u_eq_explicit`, `R0r_eq_explicit`, `R0u_pos`, `R0r_nonneg`, `R0_pos`,
  `infectedJacobianAtDFE_eq_transmission_add_transition`, `ngmTransition_mul_inv`, `ngmSmall_eq`,
  `charpoly_ngmSmall`, `charpoly_ngmFull`, `ngmSmall_eigenvalues`, `ngmFull_eigenvalues`.
- **Chapter 3 DFE & NGM source discrepancies**: `erratum_chapter03_dfe_discrepancy`,
  `erratum_chapter03_ngm_discrepancies`, `erratum_chapter03_R0_not_dominant`.

## Source correspondence & discrepancies

- `Chapters/chapter03.tex` (Chapter 3, lines 11–20, 52–131).
- Source discrepancies:
  1. `dfe`: `chapter03.tex:17-20` prints 10 coordinates `(S_u^*, S_r^*, Q_r^*, 0, ..., 0)` with
     `S_r^*, Q_r^*` placed in the `E_u, I_u` positions and denominator `\mu + m_c` instead of
     `\mu_c + m`.
  2. Next-generation matrix (`chapter03.tex:68-131`): `p₁, p₂` are left undefined; `\Sigma`
     prints `-k - m - \mu_c` instead of `-k - \mu_c` at `(1, 1)`; `\Sigma^{-1}` omits `m` in
     `(1, 0)` and reverses signs in `(1, 0)` and `(3, 0)`; `K_S` drops its `(1, 0)` entry;
     and `R_0 = R0u` fails to be the dominant eigenvalue whenever
     `p₂ / (k + μ_c) > p₁ / (k + m + μ_c)`.
-/

public section

namespace Papers.arxiv_2205_05618

open Filter Function Matrix Polynomial Real Set

/-! ## 1. Disease-Free Equilibrium -/

section DFE

/-- Disease-free equilibrium `E₀` of the nine-compartment SEIR immigration model in compartment
order `(Su, Eu, Iu, Ru, Qr, Sr, Er, Ir, Rr)`:
`Su* = b₁ / (μc + m)`, `Qr* = p * b₁ * m / (d₁ * (μc + m))`,
`Sr* = (1 - p) * b₁ * m / (μc * (μc + m))`, and all other compartments `0`. -/
noncomputable def dfe (params : Params) : EuclideanSpace ℝ Compartment :=
  mkState
    (params.b₁ / (params.μc + params.m)) 0 0 0
    (params.p * params.b₁ * params.m / (params.d₁ * (params.μc + params.m)))
    ((1 - params.p) * params.b₁ * params.m / (params.μc * (params.μc + params.m))) 0 0 0

/-- Defining equality for `dfe`. -/
theorem dfe_def (params : Params) :
    dfe params = mkState
      (params.b₁ / (params.μc + params.m)) 0 0 0
      (params.p * params.b₁ * params.m / (params.d₁ * (params.μc + params.m)))
      ((1 - params.p) * params.b₁ * params.m / (params.μc * (params.μc + params.m)))
      0 0 0 := by rfl

section DFEEval
variable (params : Params)
@[simp, grind =] theorem dfe_Su : dfe params .Su = params.b₁ / (params.μc + params.m) := by
  rw [dfe_def, mkState_Su]
@[simp, grind =] theorem dfe_Eu : dfe params .Eu = 0 := by rw [dfe_def, mkState_Eu]
@[simp, grind =] theorem dfe_Iu : dfe params .Iu = 0 := by rw [dfe_def, mkState_Iu]
@[simp, grind =] theorem dfe_Ru : dfe params .Ru = 0 := by rw [dfe_def, mkState_Ru]
@[simp, grind =] theorem dfe_Qr :
    dfe params .Qr = params.p * params.b₁ * params.m / (params.d₁ * (params.μc + params.m)) := by
  rw [dfe_def, mkState_Qr]
@[simp, grind =] theorem dfe_Sr : dfe params .Sr =
    (1 - params.p) * params.b₁ * params.m / (params.μc * (params.μc + params.m)) := by
  rw [dfe_def, mkState_Sr]
@[simp, grind =] theorem dfe_Er : dfe params .Er = 0 := by rw [dfe_def, mkState_Er]
@[simp, grind =] theorem dfe_Ir : dfe params .Ir = 0 := by rw [dfe_def, mkState_Ir]
@[simp, grind =] theorem dfe_Rr : dfe params .Rr = 0 := by rw [dfe_def, mkState_Rr]
end DFEEval

private lemma add_m_pos {params : Params} (hp : params.IsBiological) :
    0 < params.μc + params.m := add_pos_of_pos_of_nonneg hp.2.2.1 hp.2.2.2.1

/-- Total population at the disease-free equilibrium `dfe params`. -/
theorem totalPop_dfe {params : Params} (hp : params.IsBiological) :
    totalPop (dfe params) =
      params.b₁ * (params.d₁ * params.μc + params.p * params.m * params.μc +
        (1 - params.p) * params.m * params.d₁) /
        (params.d₁ * params.μc * (params.μc + params.m)) := by
  have hμ := hp.2.2.1.ne'; have hd := hp.2.2.2.2.2.2.2.2.ne'; have hm := (add_m_pos hp).ne'
  rw [dfe_def, totalPop_mkState]; field_simp [hμ, hd, hm]; ring

/-- Total population at `dfe params` is strictly positive whenever `params.IsBiological` and
`0 < params.b₁`. -/
theorem totalPop_dfe_pos {params : Params} (hp : params.IsBiological) (hb₁ : 0 < params.b₁) :
    0 < totalPop (dfe params) := by
  rw [totalPop_dfe hp]
  have h1p := hp.one_sub_p_nonneg
  rcases hp with ⟨_, _, hμ, hm, hp0, _, _, _, hd⟩
  have hnum : 0 < params.b₁ * (params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁) :=
    mul_pos hb₁ (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos hd hμ) (mul_nonneg (mul_nonneg hp0 hm) hμ.le))
      (mul_nonneg (mul_nonneg h1p hm) hd.le))
  exact div_pos hnum (mul_pos (mul_pos hd hμ) (add_pos_of_pos_of_nonneg hμ hm))

/-- `dfe params` lies in `feasibleRegion params` for every biologically admissible parameter set. -/
theorem dfe_mem_feasibleRegion {params : Params} (hp : params.IsBiological) :
    dfe params ∈ feasibleRegion params := by
  have hμd := hp.minDeathRate_pos
  have h1p := hp.one_sub_p_nonneg
  rcases hp with ⟨hb₁, _, hμ, hm, hp0, _, _, _, hd⟩
  have hmm := add_pos_of_pos_of_nonneg hμ hm
  refine ⟨fun c ↦ ?_, ?_⟩
  · cases c <;> simp only [dfe_Su, dfe_Eu, dfe_Iu, dfe_Ru, dfe_Qr, dfe_Sr, dfe_Er, dfe_Ir, dfe_Rr]
    · exact div_nonneg hb₁ hmm.le
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (mul_nonneg hp0 hb₁) hm) (mul_nonneg hd.le hmm.le)
    · exact div_nonneg (mul_nonneg (mul_nonneg h1p hb₁) hm) (mul_nonneg hμ.le hmm.le)
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  · rw [dfe_def, totalPop_mkState]
    have hQr_le : params.p * params.b₁ * params.m / (params.d₁ * (params.μc + params.m)) ≤
        params.p * params.b₁ * params.m / (params.minDeathRate * (params.μc + params.m)) := by
      gcongr; exact params.minDeathRate_le_d₁
    have hSr_le : (1 - params.p) * params.b₁ * params.m / (params.μc * (params.μc + params.m)) ≤
        (1 - params.p) * params.b₁ * params.m /
          (params.minDeathRate * (params.μc + params.m)) := by
      gcongr; exact params.minDeathRate_le_μc
    have hSu_le : params.b₁ / (params.μc + params.m) ≤
        params.b₁ * params.μc / (params.minDeathRate * (params.μc + params.m)) := by
      rw [div_le_div_iff₀ hmm (mul_pos hμd hmm)]
      have h1 : params.b₁ * (params.minDeathRate * (params.μc + params.m)) ≤
          params.b₁ * (params.μc * (params.μc + params.m)) := by
        gcongr; exact params.minDeathRate_le_μc
      linarith
    calc params.b₁ / (params.μc + params.m) + 0 + 0 + 0 +
          params.p * params.b₁ * params.m / (params.d₁ * (params.μc + params.m)) +
          (1 - params.p) * params.b₁ * params.m / (params.μc * (params.μc + params.m)) +
          0 + 0 + 0
        ≤ params.b₁ * params.μc / (params.minDeathRate * (params.μc + params.m)) +
          params.p * params.b₁ * params.m / (params.minDeathRate * (params.μc + params.m)) +
          (1 - params.p) * params.b₁ * params.m /
            (params.minDeathRate * (params.μc + params.m)) := by
            linarith
      _ = params.b₁ / params.minDeathRate := by
            field_simp [hμd.ne', hmm.ne']; ring

/-- `dfe params` lies in `posFeasibleRegion params` whenever `params.IsBiological` and
`0 < params.b₁`. -/
theorem dfe_mem_posFeasibleRegion {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) : dfe params ∈ posFeasibleRegion params :=
  ⟨dfe_mem_feasibleRegion hp, mem_posPopRegion_iff.mpr (totalPop_dfe_pos hp hb₁)⟩

/-- `dfe params` is an equilibrium of `seirFieldFixedN params N` for any `N`. -/
theorem seirFieldFixedN_dfe {params : Params} (hp : params.IsBiological) (N : ℝ) :
    seirFieldFixedN params N (dfe params) = 0 := by
  have hμ := hp.2.2.1.ne'; have hd := hp.2.2.2.2.2.2.2.2.ne'; have hm := (add_m_pos hp).ne'
  ext c; cases c <;>
    simp only [seirFieldFixedN_Su, seirFieldFixedN_Eu, seirFieldFixedN_Iu, seirFieldFixedN_Ru,
      seirFieldFixedN_Qr, seirFieldFixedN_Sr, seirFieldFixedN_Er, seirFieldFixedN_Ir,
      seirFieldFixedN_Rr, dfe_Su, dfe_Eu, dfe_Iu, dfe_Ru, dfe_Qr, dfe_Sr, dfe_Er, dfe_Ir, dfe_Rr,
      PiLp.zero_apply] <;>
    field_simp [hμ, hd, hm] <;> ring

/-- `dfe params` is an equilibrium of `seirField params`. -/
theorem seirField_dfe {params : Params} (hp : params.IsBiological) :
    seirField params (dfe params) = 0 := by
  rw [seirField_def]
  exact seirFieldFixedN_dfe hp (totalPop (dfe params))

/-- Uniqueness of the disease-free equilibrium among equilibria of `seirFieldFixedN params N`
with `x .Iu = 0` and `x .Ir = 0` whenever `0 < params.k`, `0 < params.μc`, `0 < params.d₁`,
and `0 ≤ params.m`. -/
theorem eq_dfe_of_seirFieldFixedN_eq_zero {params : Params} (hk : 0 < params.k)
    (hμ : 0 < params.μc) (hd : 0 < params.d₁) (hm : 0 ≤ params.m) (N : ℝ)
    {x : EuclideanSpace ℝ Compartment} (hx : seirFieldFixedN params N x = 0)
    (hIu : x .Iu = 0) (hIr : x .Ir = 0) : x = dfe params := by
  have hcoord (c : Compartment) : seirFieldFixedN params N x c = 0 := by
    simpa only [PiLp.zero_apply] using congrFun (congrArg WithLp.ofLp hx) c
  have hEu : x .Eu = 0 := by
    have h3 := hcoord .Iu; simp only [seirFieldFixedN_Iu, hIu, mul_zero, sub_zero] at h3
    exact mul_eq_zero.mp h3 |>.resolve_left hk.ne'
  have hEr : x .Er = 0 := by
    have h8 := hcoord .Ir; simp only [seirFieldFixedN_Ir, hIr, mul_zero, sub_zero] at h8
    exact mul_eq_zero.mp h8 |>.resolve_left hk.ne'
  have hRu : x .Ru = 0 := by
    have h4 := hcoord .Ru
    simp only [seirFieldFixedN_Ru, hIu, mul_zero, zero_sub, neg_eq_zero] at h4
    exact mul_eq_zero.mp h4 |>.resolve_left hμ.ne'
  have hRr : x .Rr = 0 := by
    have h9 := hcoord .Rr
    simp only [seirFieldFixedN_Rr, hIr, mul_zero, zero_sub, neg_eq_zero] at h9
    exact mul_eq_zero.mp h9 |>.resolve_left hμ.ne'
  have hmm : params.μc + params.m ≠ 0 := (add_pos_of_pos_of_nonneg hμ hm).ne'
  have hSu : x .Su = params.b₁ / (params.μc + params.m) := by
    have h1 := hcoord .Su
    simp only [seirFieldFixedN_Su, hIu, mul_zero, zero_div, sub_zero] at h1
    apply eq_div_of_mul_eq hmm; linarith
  have hQr : x .Qr = params.p * params.b₁ * params.m / (params.d₁ * (params.μc + params.m)) := by
    have h5 := hcoord .Qr
    simp only [seirFieldFixedN_Qr, hEu, add_zero, hSu] at h5
    apply eq_div_of_mul_eq (mul_ne_zero hd.ne' hmm)
    have h5' : params.d₁ * x .Qr = params.p * params.m * (params.b₁ / (params.μc + params.m)) := by
      linarith
    calc x .Qr * (params.d₁ * (params.μc + params.m))
        = (params.d₁ * x .Qr) * (params.μc + params.m) := by ring
      _ = params.p * params.m * (params.b₁ / (params.μc + params.m)) * (params.μc + params.m) := by
            rw [h5']
      _ = params.p * params.b₁ * params.m := by field_simp [hmm]
  have hSr : x .Sr =
      (1 - params.p) * params.b₁ * params.m / (params.μc * (params.μc + params.m)) := by
    have h6 := hcoord .Sr
    simp only [seirFieldFixedN_Sr, hIr, mul_zero, zero_div, sub_zero, hSu] at h6
    apply eq_div_of_mul_eq (mul_ne_zero hμ.ne' hmm)
    have h6' : params.μc * x .Sr =
        (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) := by linarith
    calc x .Sr * (params.μc * (params.μc + params.m))
        = (params.μc * x .Sr) * (params.μc + params.m) := by ring
      _ = (1 - params.p) * params.m * (params.b₁ / (params.μc + params.m)) *
            (params.μc + params.m) := by rw [h6']
      _ = (1 - params.p) * params.b₁ * params.m := by field_simp [hmm]
  ext c; cases c <;> simp [hSu, hEu, hIu, hRu, hQr, hSr, hEr, hIr, hRr]

/-- Uniqueness of the disease-free equilibrium among equilibria of `seirField params` with
`x .Iu = 0` and `x .Ir = 0` whenever `params.IsPos`. -/
theorem eq_dfe_of_infected_zero {params : Params} (hp : params.IsPos)
    {x : EuclideanSpace ℝ Compartment} (hx : seirField params x = 0)
    (hIu : x .Iu = 0) (hIr : x .Ir = 0) : x = dfe params :=
  eq_dfe_of_seirFieldFixedN_eq_zero hp.2.2.2.2.2.2.1 hp.2.2.1 hp.2.2.2.2.2.2.2.2 hp.2.2.2.1
    (totalPop x) (by simpa only [seirField_def] using hx) hIu hIr

end DFE

/-! ## 2. Next-Generation Matrix and Basic Reproduction Number -/

section NGM

/-- Disease-free susceptible urban proportion `p₁ = S_u^* / N(E₀)`. -/
noncomputable def dfePropUrban (params : Params) : ℝ :=
  dfe params .Su / totalPop (dfe params)

/-- Disease-free susceptible rural proportion `p₂ = S_r^* / N(E₀)`. -/
noncomputable def dfePropRural (params : Params) : ℝ :=
  dfe params .Sr / totalPop (dfe params)

theorem dfePropUrban_def (params : Params) :
    dfePropUrban params = dfe params .Su / totalPop (dfe params) := by rfl

theorem dfePropRural_def (params : Params) :
    dfePropRural params = dfe params .Sr / totalPop (dfe params) := by rfl

/-- Explicit rational formula for `p₁ = S_u^* / N(E₀)` independent of `b₁ > 0`. -/
theorem dfePropUrban_eq_explicit {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) :
    dfePropUrban params =
      params.d₁ * params.μc /
        (params.d₁ * params.μc + params.p * params.m * params.μc +
          (1 - params.p) * params.m * params.d₁) := by
  have hp_tot := totalPop_dfe hp
  have h1p := hp.one_sub_p_nonneg
  rcases hp with ⟨_, _, hμ, hm, hp0, _, _, _, hd⟩
  have hden : params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ ≠ 0 := by positivity
  rw [dfePropUrban_def, dfe_Su, hp_tot]
  field_simp [hb₁.ne', hμ.ne', hd.ne', (add_pos_of_pos_of_nonneg hμ hm).ne', hden]

/-- Explicit rational formula for `p₂ = S_r^* / N(E₀)` independent of `b₁ > 0`. -/
theorem dfePropRural_eq_explicit {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) :
    dfePropRural params =
      (1 - params.p) * params.m * params.d₁ /
        (params.d₁ * params.μc + params.p * params.m * params.μc +
          (1 - params.p) * params.m * params.d₁) := by
  have hp_tot := totalPop_dfe hp
  have h1p := hp.one_sub_p_nonneg
  rcases hp with ⟨_, _, hμ, hm, hp0, _, _, _, hd⟩
  have hden : params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ ≠ 0 := by positivity
  rw [dfePropRural_def, dfe_Sr, hp_tot]
  field_simp [hb₁.ne', hμ.ne', hd.ne', (add_pos_of_pos_of_nonneg hμ hm).ne', hden]

theorem dfePropUrban_pos {params : Params} (hp : params.IsBiological) (hb₁ : 0 < params.b₁) :
    0 < dfePropUrban params := by
  rw [dfePropUrban_def, dfe_Su]
  exact div_pos (div_pos hb₁ (add_m_pos hp)) (totalPop_dfe_pos hp hb₁)

theorem dfePropRural_nonneg {params : Params} (hp : params.IsBiological) (hb₁ : 0 < params.b₁) :
    0 ≤ dfePropRural params := by
  have h1p := hp.one_sub_p_nonneg
  rw [dfePropRural_def, dfe_Sr]
  exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg h1p hb₁.le) hp.2.2.2.1)
    (mul_nonneg hp.2.2.1.le (add_m_pos hp).le)) (totalPop_dfe_pos hp hb₁).le

theorem dfePropUrban_add_dfePropRural_le_one {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) : dfePropUrban params + dfePropRural params ≤ 1 := by
  rw [dfePropUrban_eq_explicit hp hb₁, dfePropRural_eq_explicit hp hb₁, ← add_div]
  have h1p := hp.one_sub_p_nonneg
  rcases hp with ⟨_, _, hμ, hm, hp0, _, _, _, hd⟩
  have hden : 0 < params.d₁ * params.μc + params.p * params.m * params.μc +
      (1 - params.p) * params.m * params.d₁ := by positivity
  rw [div_le_one hden]
  linarith [mul_nonneg (mul_nonneg hp0 hm) hμ.le]

/-- Infected-compartment ordering `(Eu, Er, Iu, Ir)` used in Chapter 3's next-generation matrix. -/
def infectedIndex : Fin 4 → Compartment
  | 0 => .Eu | 1 => .Er | 2 => .Iu | 3 => .Ir

/-- Defining equality for `infectedIndex`. -/
theorem infectedIndex_def (i : Fin 4) :
    infectedIndex i = match i with
      | 0 => .Eu | 1 => .Er | 2 => .Iu | 3 => .Ir := by
  fin_cases i <;> rfl

@[simp, grind =] theorem infectedIndex_0 : infectedIndex 0 = .Eu := by rfl
@[simp, grind =] theorem infectedIndex_1 : infectedIndex 1 = .Er := by rfl
@[simp, grind =] theorem infectedIndex_2 : infectedIndex 2 = .Iu := by rfl
@[simp, grind =] theorem infectedIndex_3 : infectedIndex 3 = .Ir := by rfl

/-- Exact `4 × 4` Jacobian of the infected compartments `(Eu, Er, Iu, Ir)` at `dfe params`. -/
noncomputable def infectedJacobianAtDFE (params : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ seirJacobian params (dfe params) (infectedIndex i) (infectedIndex j)

/-- Defining equality for `infectedJacobianAtDFE`. -/
theorem infectedJacobianAtDFE_def (params : Params) :
    infectedJacobianAtDFE params =
      Matrix.of fun i j ↦ seirJacobian params (dfe params) (infectedIndex i) (infectedIndex j) := by
  exact (rfl : infectedJacobianAtDFE params = _)

/-- Exact new-infection transmission matrix `T` in the `(Eu, Er, Iu, Ir)` basis. -/
noncomputable def ngmTransmission (params : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => params.β * dfePropUrban params
    | 1, 3 => params.β * dfePropRural params
    | _, _ => 0

/-- Defining equality for `ngmTransmission`. -/
theorem ngmTransmission_def (params : Params) :
    ngmTransmission params = Matrix.of fun i j ↦ match i, j with
      | 0, 2 => params.β * dfePropUrban params
      | 1, 3 => params.β * dfePropRural params
      | _, _ => 0 := by rfl

/-- Exact transition matrix `Σ` in the `(Eu, Er, Iu, Ir)` basis (`(1, 1)` entry is `-(k + μc)`). -/
def ngmTransition (params : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(params.k + params.μc + params.m)
    | 1, 0 => (1 - params.p) * params.m
    | 1, 1 => -(params.k + params.μc)
    | 2, 0 => params.k
    | 2, 2 => -(params.γ + params.μc)
    | 3, 1 => params.k
    | 3, 3 => -(params.γ + params.μc)
    | _, _ => 0

/-- Defining equality for `ngmTransition`. -/
theorem ngmTransition_def (params : Params) :
    ngmTransition params = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(params.k + params.μc + params.m)
      | 1, 0 => (1 - params.p) * params.m
      | 1, 1 => -(params.k + params.μc)
      | 2, 0 => params.k
      | 2, 2 => -(params.γ + params.μc)
      | 3, 1 => params.k
      | 3, 3 => -(params.γ + params.μc)
      | _, _ => 0 := by rfl

/-- Exact inverse `Σ⁻¹` of the transition matrix `ngmTransition params`. -/
noncomputable def ngmTransitionInv (params : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := params.k + params.μc + params.m
  let b := params.k + params.μc
  let c := params.γ + params.μc
  let q := (1 - params.p) * params.m
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 / a
    | 1, 0 => -q / (a * b)
    | 1, 1 => -1 / b
    | 2, 0 => -params.k / (a * c)
    | 2, 2 => -1 / c
    | 3, 0 => -params.k * q / (a * b * c)
    | 3, 1 => -params.k / (b * c)
    | 3, 3 => -1 / c
    | _, _ => 0

/-- Defining equality for `ngmTransitionInv`. -/
theorem ngmTransitionInv_def (params : Params) :
    ngmTransitionInv params =
      let a := params.k + params.μc + params.m
      let b := params.k + params.μc
      let c := params.γ + params.μc
      let q := (1 - params.p) * params.m
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -1 / a
        | 1, 0 => -q / (a * b)
        | 1, 1 => -1 / b
        | 2, 0 => -params.k / (a * c)
        | 2, 2 => -1 / c
        | 3, 0 => -params.k * q / (a * b * c)
        | 3, 1 => -params.k / (b * c)
        | 3, 3 => -1 / c
        | _, _ => 0 := by rfl

/-- Full-domain `4 × 4` next-generation matrix `K_L = -T * Σ⁻¹`. -/
noncomputable def ngmFull (params : Params) : Matrix (Fin 4) (Fin 4) ℝ :=
  -(ngmTransmission params * ngmTransitionInv params)

/-- Defining equality for `ngmFull`. -/
theorem ngmFull_def (params : Params) :
    ngmFull params = -(ngmTransmission params * ngmTransitionInv params) := by rfl

/-- Exact `2 × 2` small-domain next-generation matrix `K_S = E * (-T Σ⁻¹) * Eᵀ` on `(Eu, Er)`
(retaining the `(1, 0)` urban-to-rural cross-entry). -/
noncomputable def ngmSmall (params : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ngmFull params (i.castAdd 2) (j.castAdd 2)

/-- Defining equality for `ngmSmall`. -/
theorem ngmSmall_def (params : Params) :
    ngmSmall params = Matrix.of fun i j ↦ ngmFull params (i.castAdd 2) (j.castAdd 2) := by rfl

/-- Urban basic reproduction number
`ℛ_{0,u} = β * p₁ * k / ((γ + μc) * (k + m + μc))`. -/
noncomputable def R0u (params : Params) : ℝ :=
  params.β * dfePropUrban params * params.k /
    ((params.γ + params.μc) * (params.k + params.m + params.μc))

/-- Rural basic reproduction number
`ℛ_{0,r} = β * p₂ * k / ((γ + μc) * (k + μc))`. -/
noncomputable def R0r (params : Params) : ℝ :=
  params.β * dfePropRural params * params.k /
    ((params.γ + params.μc) * (params.k + params.μc))

/-- Exact basic reproduction number `ℛ₀ = ρ(K_S) = max(ℛ_{0,u}, ℛ_{0,r})`. -/
noncomputable def R0 (params : Params) : ℝ := max (R0u params) (R0r params)

theorem R0u_def (params : Params) : R0u params = params.β * dfePropUrban params * params.k /
    ((params.γ + params.μc) * (params.k + params.m + params.μc)) := by rfl

theorem R0r_def (params : Params) : R0r params = params.β * dfePropRural params * params.k /
    ((params.γ + params.μc) * (params.k + params.μc)) := by rfl

theorem R0_def (params : Params) : R0 params = max (R0u params) (R0r params) := by rfl

/-- Explicit rational formula for `R0u params` when `params.IsBiological` and `0 < params.b₁`. -/
theorem R0u_eq_explicit {params : Params} (hp : params.IsBiological) (hb₁ : 0 < params.b₁) :
    R0u params =
      params.β * params.k * params.d₁ * params.μc /
        ((params.γ + params.μc) * (params.k + params.m + params.μc) *
          (params.d₁ * params.μc + params.p * params.m * params.μc +
            (1 - params.p) * params.m * params.d₁)) := by
  rw [R0u_def, dfePropUrban_eq_explicit hp hb₁, mul_div_assoc', div_mul_eq_mul_div, div_div]
  congr 1 <;> ring

/-- Explicit rational formula for `R0r params` when `params.IsBiological` and `0 < params.b₁`. -/
theorem R0r_eq_explicit {params : Params} (hp : params.IsBiological) (hb₁ : 0 < params.b₁) :
    R0r params =
      params.β * params.k * (1 - params.p) * params.m * params.d₁ /
        ((params.γ + params.μc) * (params.k + params.μc) *
          (params.d₁ * params.μc + params.p * params.m * params.μc +
            (1 - params.p) * params.m * params.d₁)) := by
  rw [R0r_def, dfePropRural_eq_explicit hp hb₁, mul_div_assoc', div_mul_eq_mul_div, div_div]
  congr 1 <;> ring

theorem R0u_pos {params : Params} (hp : params.IsPos) : 0 < R0u params := by
  rw [R0u_def]
  have hp1 := dfePropUrban_pos hp.isBiological hp.1
  rcases hp with ⟨_, hβ, hμ, hm, _, _, hk, hγ, _⟩
  exact div_pos (mul_pos (mul_pos hβ hp1) hk) (mul_pos (add_pos hγ hμ) (by linarith))

theorem R0r_nonneg {params : Params} (hp : params.IsBiological) (hb₁ : 0 < params.b₁) :
    0 ≤ R0r params := by
  have hp2 := dfePropRural_nonneg hp hb₁
  rcases hp with ⟨_, hβ, hμ, _, _, _, hk, hγ, _⟩
  exact div_nonneg (mul_nonneg (mul_nonneg hβ hp2) hk) (mul_nonneg (by linarith) (by linarith))

theorem R0_pos {params : Params} (hp : params.IsPos) : 0 < R0 params :=
  lt_of_lt_of_le (R0u_pos hp) (le_max_left _ _)

/-- The infected `4 × 4` Jacobian at `dfe params` coincides with `T + Σ`, and equals the exact
submatrix of `seirJacobian params (dfe params)`. -/
theorem infectedJacobianAtDFE_eq_transmission_add_transition (params : Params) :
    infectedJacobianAtDFE params = ngmTransmission params + ngmTransition params := by
  have hN : totalPop (dfe params) * (totalPop (dfe params))⁻¹ ^ 2 =
      (totalPop (dfe params))⁻¹ := by
    by_cases h0 : totalPop (dfe params) = 0
    · simp [h0]
    · field_simp [h0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp [infectedJacobianAtDFE, ngmTransmission, ngmTransition, infectedIndex] <;>
    simp only [seirJacobian_apply, dfe_Iu, dfe_Ir, dfePropUrban_def, dfePropRural_def,
      zero_add, add_zero, sub_zero, zero_sub, mul_zero, zero_div]
  · rw [show (dfe params).ofLp .Su = dfe params .Su from rfl, dfe_Su]
    linear_combination (params.β * (params.b₁ / (params.μc + params.m))) * hN
  · rw [show (dfe params).ofLp .Sr = dfe params .Sr from rfl, dfe_Sr]
    linear_combination (params.β * ((1 - params.p) * params.b₁ * params.m /
      (params.μc * (params.μc + params.m)))) * hN

/-- Left- and right-inverse verification for `ngmTransitionInv params`. -/
theorem ngmTransition_mul_inv {params : Params}
    (ha : params.k + params.μc + params.m ≠ 0)
    (hb : params.k + params.μc ≠ 0)
    (hc : params.γ + params.μc ≠ 0) :
    ngmTransition params * ngmTransitionInv params = 1 ∧
      ngmTransitionInv params * ngmTransition params = 1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ngmTransition, ngmTransitionInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [ha, hb, hc] <;> ring

/-- Entrywise characterization of `ngmSmall params`: lower triangular with diagonal `(R0u, R0r)`
and nonzero `(1, 0)` coupling entry. -/
theorem ngmSmall_eq (params : Params) :
    ngmSmall params =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => R0u params
        | 0, 1 => 0
        | 1, 0 => params.β * dfePropRural params * params.k * (1 - params.p) * params.m /
            ((params.k + params.m + params.μc) * (params.k + params.μc) * (params.γ + params.μc))
        | 1, 1 => R0r params := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ngmSmall, ngmFull, ngmTransmission, ngmTransitionInv, Matrix.mul_apply,
      Fin.sum_univ_four, R0u_def, R0r_def] <;> ring

/-- Exact characteristic polynomial of `ngmSmall params`. -/
theorem charpoly_ngmSmall (params : Params) :
    (ngmSmall params).charpoly = (X - C (R0u params)) * (X - C (R0r params)) := by
  rw [ngmSmall_eq, Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, map_add, zero_mul,
    sub_zero, map_mul]
  ring

/-- Exact characteristic polynomial of `ngmFull params`. -/
theorem charpoly_ngmFull (params : Params) :
    (ngmFull params).charpoly = X ^ 2 * (X - C (R0u params)) * (X - C (R0r params)) := by
  have hrow2 : ∀ j : Fin 4, ngmFull params 2 j = 0 := fun j ↦ by
    fin_cases j <;>
      simp [ngmFull, ngmTransmission, ngmTransitionInv, Matrix.mul_apply]
  have hrow3 : ∀ j : Fin 4, ngmFull params 3 j = 0 := fun j ↦ by
    fin_cases j <;>
      simp [ngmFull, ngmTransmission, ngmTransitionInv, Matrix.mul_apply]
  have h00 : ngmFull params 0 0 = R0u params := by
    simp [ngmFull, ngmTransmission, ngmTransitionInv, Matrix.mul_apply, Fin.sum_univ_four,
      R0u_def]
    ring
  have h01 : ngmFull params 0 1 = 0 := by
    simp [ngmFull, ngmTransmission, ngmTransitionInv, Matrix.mul_apply, Fin.sum_univ_four]
  have h11 : ngmFull params 1 1 = R0r params := by
    simp [ngmFull, ngmTransmission, ngmTransitionInv, Matrix.mul_apply, Fin.sum_univ_four,
      R0r_def]
    ring
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 3), h00, h01]
  have hsub0 : ((Matrix.charmatrix (ngmFull params)).submatrix Fin.succ Fin.succ).det =
      (X - C (R0r params)) * X ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 3),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 3),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 2),
      h11, hrow2, hrow3, map_zero, neg_zero]
    ring
  have hsub2 : ((Matrix.charmatrix (ngmFull params)).submatrix Fin.succ (Fin.succAbove 2)).det =
      0 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
      show (Fin.succAbove (2 : Fin 4) 0 : Fin 4) = 0 from rfl,
      show (Fin.succAbove (2 : Fin 4) 1 : Fin 4) = 1 from rfl,
      show (Fin.succAbove (2 : Fin 4) 2 : Fin 4) = 3 from rfl,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 3),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
      Matrix.charmatrix_apply_eq, hrow2, hrow3, map_zero, neg_zero]
    ring
  have hsub3 : ((Matrix.charmatrix (ngmFull params)).submatrix Fin.succ (Fin.succAbove 3)).det =
      0 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
      show (Fin.succAbove (3 : Fin 4) 0 : Fin 4) = 0 from rfl,
      show (Fin.succAbove (3 : Fin 4) 1 : Fin 4) = 1 from rfl,
      show (Fin.succAbove (3 : Fin 4) 2 : Fin 4) = 2 from rfl,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 1),
      Matrix.charmatrix_apply_eq, hrow2, hrow3, map_zero, neg_zero]
    ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,
    show (Fin.succAbove (0 : Fin 4) : Fin 3 → Fin 4) = Fin.succ from rfl,
    pow_zero, pow_one, pow_two, one_mul, map_zero, hsub0, hsub2, hsub3]
  ring

/-- Eigenvalues of `ngmSmall params` are exactly `R0u params` and `R0r params`. -/
theorem ngmSmall_eigenvalues (params : Params) (z : ℂ) :
    aeval z (ngmSmall params).charpoly = 0 ↔ z = R0u params ∨ z = R0r params := by
  rw [charpoly_ngmSmall, map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rfl

/-- Nonzero eigenvalues of `ngmFull params` are `R0u params` and `R0r params`. -/
theorem ngmFull_eigenvalues (params : Params) (z : ℂ) :
    aeval z (ngmFull params).charpoly = 0 ↔ z = 0 ∨ z = R0u params ∨ z = R0r params := by
  rw [charpoly_ngmFull, map_mul, map_mul, map_pow, map_sub, map_sub, aeval_X, aeval_C, aeval_C,
    mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  tauto

end NGM

/-! ## 3. Chapter 3 DFE and NGM Source Discrepancy Witnesses -/

section Chapter03DFEAndNGMDiscrepancies

/-- **Source discrepancy witness for `chapter03.tex:17-20` (`E₀`)**: `dfe params` has `0` at
`.Eu` and `.Iu`, whereas placing `S_r^*` and `Q_r^*` into coordinates 2 and 3 (indices `.Eu` and
`.Iu`) yields nonzero values whenever `0 < b₁`, `0 < m`, `0 < μc`, `0 < d₁`, and `0 ≤ p ≤ 1`. -/
theorem erratum_chapter03_dfe_discrepancy {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) (hm : 0 < params.m) :
    (dfe params .Eu = 0 ∧ dfe params .Iu = 0) ∧
    (0 < dfe params .Sr ∨ 0 < dfe params .Qr) ∧
    (params.μc ≠ params.m →
      params.b₁ / (params.μc + params.m) ≠ params.b₁ / (params.m + params.m)) := by
  have h1p := hp.one_sub_p_nonneg
  rcases hp with ⟨_, _, hμ, _, hp0, hp1, _, _, hd⟩
  have h_sr_or_qr : 0 < dfe params .Sr ∨ 0 < dfe params .Qr := by
    by_cases hp_zero : params.p = 0
    · left; simp only [dfe_Sr, hp_zero]; positivity
    · right; simp only [dfe_Qr]
      exact div_pos (mul_pos (mul_pos (lt_of_le_of_ne hp0 (Ne.symm hp_zero)) hb₁) hm)
        (mul_pos hd (add_pos hμ hm))
  refine ⟨⟨dfe_Eu params, dfe_Iu params⟩, h_sr_or_qr, fun hne heq ↦ ?_⟩
  rw [div_eq_div_iff (add_pos hμ hm).ne' (add_pos hm hm).ne'] at heq
  exact hne (mul_right_cancel₀ hb₁.ne' (by linarith) |>.symm)

/-- **Source discrepancy witness for `chapter03.tex:92, 103, 105, 122-123` (`Σ`, `Σ⁻¹`, `K_S`)**:
whenever `params.IsPos`, `0 < m`, and `p < 1`, the printed `(1,1)` entry of `Σ`, `(1,0)` and `(3,0)`
entries of `Σ⁻¹`, and `(1,0)` entry of `K_S` differ from the exact matrices. -/
theorem erratum_chapter03_ngm_discrepancies {params : Params} (hp : params.IsPos)
    (hm : 0 < params.m) (hp1 : params.p < 1) :
    ngmTransition params 1 1 ≠ -(params.k + params.m + params.μc) ∧
    ngmTransitionInv params 1 0 ≠
      (1 - params.p) / (-(params.k + params.m + params.μc) * -(params.k + params.μc)) ∧
    ngmTransitionInv params 3 0 ≠
      params.k * (1 - params.p) * params.m /
        (-(params.k + params.m + params.μc) * -(params.k + params.μc) * (params.γ + params.μc)) ∧
    ngmSmall params 1 0 ≠ 0 := by
  have h1p : 0 < 1 - params.p := sub_pos.mpr hp1
  have hp2 : 0 < dfePropRural params := by
    rw [dfePropRural_eq_explicit hp.isBiological hp.1]
    rcases hp with ⟨_, _, hμ, _, hp0, _, _, _, hd⟩
    have hnum : 0 < (1 - params.p) * params.m * params.d₁ := by positivity
    have hden : 0 < params.d₁ * params.μc + params.p * params.m * params.μc +
        (1 - params.p) * params.m * params.d₁ := by positivity
    exact div_pos hnum hden
  rcases hp with ⟨_, hβ, hμ, _, _, _, hk, hγ, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ngmTransition]; linarith
  · simp only [ngmTransitionInv, Matrix.of_apply]
    have ha : 0 < params.k + params.μc + params.m := by positivity
    have hb : 0 < params.k + params.μc := by positivity
    have hneg : -((1 - params.p) * params.m) /
        ((params.k + params.μc + params.m) * (params.k + params.μc)) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos h1p hm)) (mul_pos ha hb)
    have hpos : 0 < (1 - params.p) /
        (-(params.k + params.m + params.μc) * -(params.k + params.μc)) := by
      rw [neg_mul_neg]; exact div_pos h1p (mul_pos (by linarith) hb)
    intro heq
    have hlt : (-(1 - params.p) * params.m /
        ((params.k + params.μc + params.m) * (params.k + params.μc))) < 0 := by
      simpa only [neg_mul] using hneg
    linarith
  · simp only [ngmTransitionInv, Matrix.of_apply]
    have ha : 0 < params.k + params.μc + params.m := by positivity
    have hb : 0 < params.k + params.μc := by positivity
    have hc : 0 < params.γ + params.μc := by positivity
    have hneg : -(params.k * ((1 - params.p) * params.m)) /
        ((params.k + params.μc + params.m) * (params.k + params.μc) * (params.γ + params.μc)) <
        0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hk (mul_pos h1p hm)))
        (mul_pos (mul_pos ha hb) hc)
    have hpos : 0 < params.k * (1 - params.p) * params.m /
        (-(params.k + params.m + params.μc) * -(params.k + params.μc) *
          (params.γ + params.μc)) := by
      rw [neg_mul_neg]
      exact div_pos (mul_pos (mul_pos hk h1p) hm) (mul_pos (mul_pos (by linarith) hb) hc)
    intro heq
    have hlt : (-params.k * ((1 - params.p) * params.m) /
        ((params.k + params.μc + params.m) * (params.k + params.μc) * (params.γ + params.μc))) <
        0 := by
      simpa only [neg_mul] using hneg
    linarith
  · rw [ngmSmall_eq]; simp only [Matrix.of_apply]
    exact ne_of_gt (div_pos (mul_pos (mul_pos (mul_pos (mul_pos hβ hp2) hk) h1p) hm)
      (mul_pos (mul_pos (by positivity) (by positivity)) (by positivity)))

/-- **Source discrepancy witness for `chapter03.tex:131` (`R₀ = R0u` non-dominance)**:
whenever `params.IsPos` and `(k + μc) / (k + m + μc) < (1 - p) * m / μc` (e.g. `p = 0` and
`m > μc`), `R0u params < R0r params = R0 params`, so `R0u params` is not the dominant eigenvalue
of `ngmSmall`. In particular, there exist `params.IsPos` with
`R0u params < 1 < R0r params = R0 params`. -/
theorem erratum_chapter03_R0_not_dominant :
    (∀ {params : Params}, params.IsPos →
      (params.k + params.μc) / (params.k + params.m + params.μc) <
        (1 - params.p) * params.m / params.μc →
      R0u params < R0r params ∧ R0 params = R0r params) ∧
    (∃ params : Params, params.IsPos ∧ R0u params < 1 ∧ 1 < R0r params ∧
      R0 params = R0r params) := by
  refine ⟨fun {params} hp hcond ↦ ?_, ?_⟩
  · have hp_bio := hp.isBiological
    have hlt : R0u params < R0r params := by
      rw [R0u_eq_explicit hp_bio hp.1, R0r_eq_explicit hp_bio hp.1]
      rcases hp with ⟨_, hβ, hμ, hm, hp0, hp1, hk, hγ, hd⟩
      have h1p : 0 ≤ 1 - params.p := sub_nonneg.mpr hp1
      have hden : 0 < params.d₁ * params.μc + params.p * params.m * params.μc +
          (1 - params.p) * params.m * params.d₁ := by positivity
      have ha : 0 < params.k + params.m + params.μc := by positivity
      have hb : 0 < params.k + params.μc := by positivity
      have hc : 0 < params.γ + params.μc := by positivity
      rw [div_lt_div_iff₀ (mul_pos (mul_pos hc ha) hden) (mul_pos (mul_pos hc hb) hden)]
      rw [div_lt_div_iff₀ ha hμ] at hcond
      have h1 : params.μc * (params.k + params.μc) <
          (1 - params.p) * params.m * (params.k + params.m + params.μc) := by linarith
      nlinarith [mul_pos (mul_pos (mul_pos hβ hk) hd) (mul_pos hc hden)]
    exact ⟨hlt, max_eq_right hlt.le⟩
  · let q : Params := ⟨1, 1 / 2, 1 / 10, 1, 0, 1, 1 / 10, 1⟩
    have hq : q.IsPos := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
    have hR0u : R0u q < 1 := by
      rw [R0u_eq_explicit hq.isBiological hq.1]; simp [q]; norm_num
    have hR0r : 1 < R0r q := by
      rw [R0r_eq_explicit hq.isBiological hq.1]; simp [q]; norm_num
    exact ⟨q, hq, hR0u, hR0r, max_eq_right (hR0u.trans hR0r).le⟩

end Chapter03DFEAndNGMDiscrepancies

end Papers.arxiv_2205_05618
