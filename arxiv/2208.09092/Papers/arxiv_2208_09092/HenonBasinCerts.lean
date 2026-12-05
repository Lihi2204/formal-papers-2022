module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman and Alexandra Rodkina, "On Target-Oriented Control of Hénon and Lozi maps",
arXiv:2208.09092 (v1), https://arxiv.org/abs/2208.09092 (DOI: 10.1080/10236198.2022.2088286).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lyapunov Certificates for Explicit Hénon Basin of Attraction

Certificate specification, spectral root bounds, and first-step Lyapunov invariance for the
explicit basin-of-attraction proof of constant Hénon VMTOC (`a = 7 / 5`, `b = 3 / 10`, `β = 0`) in
Section 2.2.1 (, lines 469–472) of Elena Braverman and Alexandra Rodkina,
*On Target-Oriented Control of Hénon and Lozi maps* (`arXiv:2208.09092v1`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2208_09092`:
- `RegimeBCert`, `RegimeBCert.Valid`, `RegimeBCert.valid_def`: interval bounds certifying one-step
  invariance and quartic/quadratic Lyapunov decay across subintervals of `1 - α ∈ [9/25, 121/250]`.
- `RegimeBCert.BasicBounds`, `RegimeBCert.StepSBounds`, `RegimeBCert.Valid.basic`,
  `RegimeBCert.Valid.stepS`, `RegimeBCert.Valid.pLo_pos`, `RegimeBCert.Valid.rHi_ge`,
  `RegimeBCert.Valid.pRHi_ge`, `RegimeBCert.Valid.muLo_pLo_ge`: projected validity helpers.
- `tendsto_zero_of_sub_sq_decay`, `quad_root_bounds`, `regimeB_params_bounds`, `e1_bound_of_sq`,
  `henon_beta_zero_eig_step`, `step1_invariance`.

## Source correspondence

- Supporting lemmas for Section 2.2.1 (, lines 469–472) of
  `GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`
  (`arXiv:2208.09092v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09092

noncomputable section HenonBasinCerts

/-! ### 1. Convergence Helpers and Certificate Specification -/

/-- If a nonnegative sequence satisfies `v (n + 1) ≤ v n - γ * (v n) ^ 2` with `0 < γ`,
then `v` converges to `0`. -/
lemma tendsto_zero_of_sub_sq_decay {v : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hv_nonneg : ∀ n, 0 ≤ v n) (hdecay : ∀ n, v (n + 1) ≤ v n - γ * (v n) ^ 2) :
    Filter.Tendsto v Filter.atTop (nhds 0) := by
  have hanti : Antitone v := antitone_nat_of_succ_le fun n ↦ by
    have := hdecay n
    nlinarith [sq_nonneg (v n)]
  have hbdd : BddBelow (Set.range v) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hv_nonneg n⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ i, v i
  have hL_nonneg : 0 ≤ L := le_ciInf hv_nonneg
  have hlim_succ : Filter.Tendsto (fun n ↦ v (n + 1)) Filter.atTop (nhds L) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hlim_rhs : Filter.Tendsto (fun n ↦ v n - γ * (v n) ^ 2) Filter.atTop
      (nhds (L - γ * L ^ 2)) :=
    hlim.sub (Filter.Tendsto.const_mul γ (hlim.pow 2))
  have hle : L ≤ L - γ * L ^ 2 := le_of_tendsto_of_tendsto' hlim_succ hlim_rhs hdecay
  have hL_sq : L ^ 2 ≤ 0 := by nlinarith
  have hL_zero : L = 0 := by nlinarith
  rwa [hL_zero] at hlim

/-- Interval certificate for quadratic-Lyapunov stabilization across a parameter subinterval
`1 - α ∈ [pLo, pHi]`. -/
@[ext]
structure RegimeBCert where
  /-- Lower endpoint of `1 - α`. -/
  pLo : ℝ
  /-- Upper endpoint of `1 - α`. -/
  pHi : ℝ
  /-- Lower bound on the dominant eigenvalue modulus `μ₁`. -/
  muLo : ℝ
  /-- Upper bound on the dominant eigenvalue modulus `μ₁`. -/
  muHi : ℝ
  /-- Lower bound on the subdominant eigenvalue modulus `λ₂`. -/
  lamLo : ℝ
  /-- Upper bound on the subdominant eigenvalue modulus `λ₂`. -/
  lamHi : ℝ
  /-- Upper bound on `Rmax = 1 / (2 a p) - x*`. -/
  rHi : ℝ
  /-- Upper bound on `p * Rmax = 5/14 - p * x*`. -/
  pRHi : ℝ
  /-- Lower bound on the nonlinearity scale `A`. -/
  aLo : ℝ
  /-- Upper bound on the nonlinearity scale `A`. -/
  aHi : ℝ
  /-- Lower bound on the normal-form coefficient `c`. -/
  cLo : ℝ
  /-- Upper bound on the normal-form coefficient `c`. -/
  cHi : ℝ
  /-- Upper bound `C` on `√V` after step 1. -/
  sqC : ℝ
  /-- Invariant bound `E₁` on `|e₁|`. -/
  e1Bd : ℝ
  /-- Quadratic coefficient lower bound in `ΔV`. -/
  aQuad : ℝ
  /-- Subdominant-coordinate decay coefficient `ε₂` in `ΔV`. -/
  eps2 : ℝ
  /-- Remainder quartic decay coefficient in `ΔV`. -/
  c4Rem : ℝ
  /-- Quartic coefficient allocated to cancelling cross terms in `ΔV`. -/
  c4Use : ℝ
  /-- Upper bound on the `e₁² e₂` cross coefficient in `ΔV`. -/
  c21Ub : ℝ
  /-- Lower bound on the `e₂²` coefficient in `ΔV`. -/
  c02Lb : ℝ

/-- Validity predicate stating all interval-arithmetic inequalities required for first-step
invariance and subsequent step-by-step quartic/quadratic Lyapunov decay. -/
def RegimeBCert.Valid (C : RegimeBCert) : Prop :=
  0 < C.pLo ∧ C.pLo ≤ C.pHi ∧ (1 / 2 : ℝ) ≤ C.muLo ∧ C.muLo ≤ C.muHi ∧ C.muHi ≤ 1 ∧
  0 < C.lamLo ∧ C.lamLo ≤ C.lamHi ∧ 2 * C.lamHi ^ 2 ≤ 1 ∧
  0 < C.aLo ∧ C.aLo ≤ C.aHi ∧
  0 ≤ C.cLo ∧ C.cLo ≤ C.cHi ∧ 0 < C.sqC ∧ 0 < C.e1Bd ∧ 0 ≤ C.rHi ∧ 0 ≤ C.pRHi ∧
  0 ≤ C.aQuad ∧ 0 < C.eps2 ∧ 0 < C.c4Rem ∧ 0 ≤ C.c4Use ∧ C.eps2 < C.c02Lb ∧
  C.muLo ^ 2 - (2 * (7 / 5 : ℝ) * (63135 / 100000) * C.muLo + 3 / 10) * C.pLo ≤ 0 ∧
  (C.muHi = 1 ∨
    0 ≤ C.muHi ^ 2 - (2 * (7 / 5 : ℝ) * (63136 / 100000) * C.muHi + 3 / 10) * C.pHi) ∧
  2 * (7 / 5 : ℝ) * (63136 / 100000) * C.lamLo - 3 / 10 ≤ 0 ∧
  C.lamLo ^ 2 + (2 * (7 / 5 : ℝ) * (63136 / 100000) * C.lamLo - 3 / 10) * C.pLo ≤ 0 ∧
  2 * (7 / 5 : ℝ) * (63135 / 100000) * C.lamHi - 3 / 10 ≤ 0 ∧
  0 ≤ C.lamHi ^ 2 + (2 * (7 / 5 : ℝ) * (63135 / 100000) * C.lamHi - 3 / 10) * C.pHi ∧
  C.aLo ≤ (7 / 5 : ℝ) / ((2 * (7 / 5 : ℝ) * (63136 / 100000)) ^ 2 * C.pHi + 4 * (3 / 10)) ∧
  (7 / 5 : ℝ) / ((2 * (7 / 5 : ℝ) * (63135 / 100000)) ^ 2 * C.pLo + 4 * (3 / 10)) ≤ C.aHi ∧
  C.cLo ≤ C.aLo * C.muLo / (1 + C.muLo) ∧
  C.aHi * C.muHi / (1 + C.muHi) ≤ C.cHi ∧
  1 / (2 * (7 / 5 : ℝ) * C.pLo) - (63135 / 100000 : ℝ) ≤ C.rHi ∧
  (5 / 14 : ℝ) - C.pLo * (63135 / 100000 : ℝ) ≤ C.pRHi ∧
  1 ≤ C.muLo + 2 * (7 / 5 : ℝ) * (63135 / 100000) * C.pLo ∧
  (C.muHi * C.rHi + C.pRHi + C.cHi * (C.muHi * C.rHi + C.pRHi) ^ 2) ^ 2 +
    4 * (C.lamHi * (C.lamHi * C.rHi + C.pRHi + (7 / 5 : ℝ) * C.pRHi * C.rHi)) ^ 2 ≤
      C.sqC ^ 2 ∧
  2 * C.cHi * (C.muHi * C.rHi + C.pRHi + (7 / 5 : ℝ) * C.pRHi * C.rHi) < 1 ∧
  (let Mpos := C.muHi * C.rHi + C.pRHi
   let Mneg := Mpos + (7 / 5 : ℝ) * C.pRHi * C.rHi
   Mneg - C.cLo * Mneg ^ 2 ≤ Mpos + C.cHi * Mpos ^ 2) ∧
  C.sqC ≤ C.e1Bd - C.cHi * C.e1Bd ^ 2 ∧
  2 * C.cHi * (C.muHi * C.e1Bd + C.aHi * (C.muHi * C.e1Bd + C.sqC / 2) ^ 2) < 1 ∧
  2 * C.cHi * C.e1Bd < 1 ∧
  C.aQuad ≤ (1 - C.muHi ^ 2) * (1 - C.cHi * C.e1Bd) ^ 2 ∧
  0 < 2 - C.aHi * C.muHi * C.e1Bd ∧
  0 < 2 - 2 * C.cHi * C.e1Bd -
    C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd) ∧
  C.c4Rem + C.c4Use ≤
    C.aLo * C.muLo ^ 4 * C.cLo * (2 - C.aHi * C.muHi * C.e1Bd) *
      (2 - 2 * C.cHi * C.e1Bd -
        C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd)) -
      4 * C.lamHi ^ 2 * C.aHi ^ 2 * C.muHi ^ 4 ∧
  (let k1 := max (-(C.cHi * (1 - 2 * C.muHi) + 4 * C.lamLo ^ 2 * C.aLo * C.muLo))
                 (C.cLo * (1 - 2 * C.muLo) + 4 * C.lamHi ^ 2 * C.aHi * C.muHi)
   let k2 := 2 * C.muHi * C.cHi ^ 2 + 4 * C.muHi ^ 2 * C.aHi * C.cHi
   let k3 := 2 * C.muHi ^ 2 * C.aHi * C.cHi ^ 2 + 4 * C.muHi ^ 3 * C.aHi * C.cHi ^ 2 +
     C.muHi ^ 3 * C.aHi ^ 2 * C.cHi
   let k4 := 6 * C.muHi ^ 4 * C.aHi ^ 2 * C.cHi ^ 2
   let k5 := 2 * C.muHi ^ 5 * C.aHi ^ 3 * C.cHi ^ 2
   4 * C.aHi * C.muHi ^ 2 *
     ((1 - 2 * C.lamLo ^ 2) + k1 * C.e1Bd + k2 * C.e1Bd ^ 2 +
       k3 * C.e1Bd ^ 3 + k4 * C.e1Bd ^ 4 + k5 * C.e1Bd ^ 5) ≤ C.c21Ub) ∧
  (let yBd := C.muHi * C.e1Bd + C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
   let h1Bd := 2 * C.muHi * C.e1Bd + C.sqC / 2
   let w2Bd := 1 + C.aHi * h1Bd
   let d0Bd := C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
   let g1P := 2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2)
   let g1N := (1 + 2 * C.cHi * yBd) * (2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2))
   2 * C.cHi * yBd ≤ 1 ∧
   C.aHi * C.muHi * C.e1Bd ≤ 1 ∧
   0 ≤ (1 - 2 * C.cHi * yBd) * C.aLo - C.cHi * C.aHi ^ 2 * h1Bd ^ 2 ∧
   C.c02Lb ≤ 4 - 4 * C.lamHi ^ 2 * w2Bd ^ 2 - g1P ^ 2 - 8 * C.lamHi ^ 2 * C.aHi * d0Bd -
     2 * yBd * C.aHi ∧
   C.c02Lb ≤ 4 - 4 * C.lamHi ^ 2 * w2Bd ^ 2 - g1N ^ 2 - 8 * C.lamHi ^ 2 * C.aHi * d0Bd) ∧
  C.c21Ub ^ 2 * C.e1Bd ^ 2 ≤ 4 * (C.aQuad + C.c4Use * C.e1Bd ^ 2) * (C.c02Lb - C.eps2)

/-- Definitional expansion of `RegimeBCert.Valid` for cross-module proof hygiene. -/
theorem RegimeBCert.valid_def (C : RegimeBCert) :
    C.Valid =
      (0 < C.pLo ∧ C.pLo ≤ C.pHi ∧ (1 / 2 : ℝ) ≤ C.muLo ∧ C.muLo ≤ C.muHi ∧ C.muHi ≤ 1 ∧
      0 < C.lamLo ∧ C.lamLo ≤ C.lamHi ∧ 2 * C.lamHi ^ 2 ≤ 1 ∧
      0 < C.aLo ∧ C.aLo ≤ C.aHi ∧
      0 ≤ C.cLo ∧ C.cLo ≤ C.cHi ∧ 0 < C.sqC ∧ 0 < C.e1Bd ∧ 0 ≤ C.rHi ∧ 0 ≤ C.pRHi ∧
      0 ≤ C.aQuad ∧ 0 < C.eps2 ∧ 0 < C.c4Rem ∧ 0 ≤ C.c4Use ∧ C.eps2 < C.c02Lb ∧
      C.muLo ^ 2 - (2 * (7 / 5 : ℝ) * (63135 / 100000) * C.muLo + 3 / 10) * C.pLo ≤ 0 ∧
      (C.muHi = 1 ∨
        0 ≤ C.muHi ^ 2 - (2 * (7 / 5 : ℝ) * (63136 / 100000) * C.muHi + 3 / 10) * C.pHi) ∧
      2 * (7 / 5 : ℝ) * (63136 / 100000) * C.lamLo - 3 / 10 ≤ 0 ∧
      C.lamLo ^ 2 + (2 * (7 / 5 : ℝ) * (63136 / 100000) * C.lamLo - 3 / 10) * C.pLo ≤ 0 ∧
      2 * (7 / 5 : ℝ) * (63135 / 100000) * C.lamHi - 3 / 10 ≤ 0 ∧
      0 ≤ C.lamHi ^ 2 + (2 * (7 / 5 : ℝ) * (63135 / 100000) * C.lamHi - 3 / 10) * C.pHi ∧
      C.aLo ≤ (7 / 5 : ℝ) / ((2 * (7 / 5 : ℝ) * (63136 / 100000)) ^ 2 * C.pHi + 4 * (3 / 10)) ∧
      (7 / 5 : ℝ) / ((2 * (7 / 5 : ℝ) * (63135 / 100000)) ^ 2 * C.pLo + 4 * (3 / 10)) ≤ C.aHi ∧
      C.cLo ≤ C.aLo * C.muLo / (1 + C.muLo) ∧
      C.aHi * C.muHi / (1 + C.muHi) ≤ C.cHi ∧
      1 / (2 * (7 / 5 : ℝ) * C.pLo) - (63135 / 100000 : ℝ) ≤ C.rHi ∧
      (5 / 14 : ℝ) - C.pLo * (63135 / 100000 : ℝ) ≤ C.pRHi ∧
      1 ≤ C.muLo + 2 * (7 / 5 : ℝ) * (63135 / 100000) * C.pLo ∧
      (C.muHi * C.rHi + C.pRHi + C.cHi * (C.muHi * C.rHi + C.pRHi) ^ 2) ^ 2 +
        4 * (C.lamHi * (C.lamHi * C.rHi + C.pRHi + (7 / 5 : ℝ) * C.pRHi * C.rHi)) ^ 2 ≤
          C.sqC ^ 2 ∧
      2 * C.cHi * (C.muHi * C.rHi + C.pRHi + (7 / 5 : ℝ) * C.pRHi * C.rHi) < 1 ∧
      (let Mpos := C.muHi * C.rHi + C.pRHi
       let Mneg := Mpos + (7 / 5 : ℝ) * C.pRHi * C.rHi
       Mneg - C.cLo * Mneg ^ 2 ≤ Mpos + C.cHi * Mpos ^ 2) ∧
      C.sqC ≤ C.e1Bd - C.cHi * C.e1Bd ^ 2 ∧
      2 * C.cHi * (C.muHi * C.e1Bd + C.aHi * (C.muHi * C.e1Bd + C.sqC / 2) ^ 2) < 1 ∧
      2 * C.cHi * C.e1Bd < 1 ∧
      C.aQuad ≤ (1 - C.muHi ^ 2) * (1 - C.cHi * C.e1Bd) ^ 2 ∧
      0 < 2 - C.aHi * C.muHi * C.e1Bd ∧
      0 < 2 - 2 * C.cHi * C.e1Bd -
        C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd) ∧
      C.c4Rem + C.c4Use ≤
        C.aLo * C.muLo ^ 4 * C.cLo * (2 - C.aHi * C.muHi * C.e1Bd) *
          (2 - 2 * C.cHi * C.e1Bd -
            C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd)) -
          4 * C.lamHi ^ 2 * C.aHi ^ 2 * C.muHi ^ 4 ∧
      (let k1 := max (-(C.cHi * (1 - 2 * C.muHi) + 4 * C.lamLo ^ 2 * C.aLo * C.muLo))
                     (C.cLo * (1 - 2 * C.muLo) + 4 * C.lamHi ^ 2 * C.aHi * C.muHi)
       let k2 := 2 * C.muHi * C.cHi ^ 2 + 4 * C.muHi ^ 2 * C.aHi * C.cHi
       let k3 := 2 * C.muHi ^ 2 * C.aHi * C.cHi ^ 2 + 4 * C.muHi ^ 3 * C.aHi * C.cHi ^ 2 +
         C.muHi ^ 3 * C.aHi ^ 2 * C.cHi
       let k4 := 6 * C.muHi ^ 4 * C.aHi ^ 2 * C.cHi ^ 2
       let k5 := 2 * C.muHi ^ 5 * C.aHi ^ 3 * C.cHi ^ 2
       4 * C.aHi * C.muHi ^ 2 *
         ((1 - 2 * C.lamLo ^ 2) + k1 * C.e1Bd + k2 * C.e1Bd ^ 2 +
           k3 * C.e1Bd ^ 3 + k4 * C.e1Bd ^ 4 + k5 * C.e1Bd ^ 5) ≤ C.c21Ub) ∧
      (let yBd := C.muHi * C.e1Bd + C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
       let h1Bd := 2 * C.muHi * C.e1Bd + C.sqC / 2
       let w2Bd := 1 + C.aHi * h1Bd
       let d0Bd := C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
       let g1P := 2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2)
       let g1N := (1 + 2 * C.cHi * yBd) * (2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2))
       2 * C.cHi * yBd ≤ 1 ∧
       C.aHi * C.muHi * C.e1Bd ≤ 1 ∧
       0 ≤ (1 - 2 * C.cHi * yBd) * C.aLo - C.cHi * C.aHi ^ 2 * h1Bd ^ 2 ∧
       C.c02Lb ≤ 4 - 4 * C.lamHi ^ 2 * w2Bd ^ 2 - g1P ^ 2 - 8 * C.lamHi ^ 2 * C.aHi * d0Bd -
         2 * yBd * C.aHi ∧
       C.c02Lb ≤ 4 - 4 * C.lamHi ^ 2 * w2Bd ^ 2 - g1N ^ 2 - 8 * C.lamHi ^ 2 * C.aHi * d0Bd) ∧
      C.c21Ub ^ 2 * C.e1Bd ^ 2 ≤ 4 * (C.aQuad + C.c4Use * C.e1Bd ^ 2) * (C.c02Lb - C.eps2)) :=
  rfl

/-- Basic positivity and ordering conjuncts projected from `RegimeBCert.Valid`. -/
def RegimeBCert.BasicBounds (C : RegimeBCert) : Prop :=
  0 < C.pLo ∧ C.pLo ≤ C.pHi ∧ (1 / 2 : ℝ) ≤ C.muLo ∧ C.muLo ≤ C.muHi ∧ C.muHi ≤ 1 ∧
  0 < C.lamLo ∧ C.lamLo ≤ C.lamHi ∧ 2 * C.lamHi ^ 2 ≤ 1 ∧
  0 < C.aLo ∧ C.aLo ≤ C.aHi ∧
  0 ≤ C.cLo ∧ C.cLo ≤ C.cHi ∧ 0 < C.sqC ∧ 0 < C.e1Bd ∧ 0 ≤ C.rHi ∧ 0 ≤ C.pRHi ∧
  0 ≤ C.aQuad ∧ 0 < C.eps2 ∧ 0 < C.c4Rem ∧ 0 ≤ C.c4Use ∧ C.eps2 < C.c02Lb

/-- Definitional expansion of `RegimeBCert.BasicBounds`. -/
theorem RegimeBCert.basicBounds_def (C : RegimeBCert) :
    C.BasicBounds =
      (0 < C.pLo ∧ C.pLo ≤ C.pHi ∧ (1 / 2 : ℝ) ≤ C.muLo ∧ C.muLo ≤ C.muHi ∧ C.muHi ≤ 1 ∧
      0 < C.lamLo ∧ C.lamLo ≤ C.lamHi ∧ 2 * C.lamHi ^ 2 ≤ 1 ∧
      0 < C.aLo ∧ C.aLo ≤ C.aHi ∧
      0 ≤ C.cLo ∧ C.cLo ≤ C.cHi ∧ 0 < C.sqC ∧ 0 < C.e1Bd ∧ 0 ≤ C.rHi ∧ 0 ≤ C.pRHi ∧
      0 ≤ C.aQuad ∧ 0 < C.eps2 ∧ 0 < C.c4Rem ∧ 0 ≤ C.c4Use ∧ C.eps2 < C.c02Lb) :=
  rfl

/-- Projection of `RegimeBCert.BasicBounds` from `RegimeBCert.Valid`. -/
lemma RegimeBCert.Valid.basic {C : RegimeBCert} (hC : C.Valid) : C.BasicBounds :=
  ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private def RegimeBCert.SpectralBounds (C : RegimeBCert) : Prop :=
  C.muLo ^ 2 - (2 * (7 / 5 : ℝ) * (63135 / 100000) * C.muLo + 3 / 10) * C.pLo ≤ 0 ∧
  (C.muHi = 1 ∨
    0 ≤ C.muHi ^ 2 - (2 * (7 / 5 : ℝ) * (63136 / 100000) * C.muHi + 3 / 10) * C.pHi) ∧
  2 * (7 / 5 : ℝ) * (63136 / 100000) * C.lamLo - 3 / 10 ≤ 0 ∧
  C.lamLo ^ 2 + (2 * (7 / 5 : ℝ) * (63136 / 100000) * C.lamLo - 3 / 10) * C.pLo ≤ 0 ∧
  2 * (7 / 5 : ℝ) * (63135 / 100000) * C.lamHi - 3 / 10 ≤ 0 ∧
  0 ≤ C.lamHi ^ 2 + (2 * (7 / 5 : ℝ) * (63135 / 100000) * C.lamHi - 3 / 10) * C.pHi ∧
  C.aLo ≤ (7 / 5 : ℝ) / ((2 * (7 / 5 : ℝ) * (63136 / 100000)) ^ 2 * C.pHi + 4 * (3 / 10)) ∧
  (7 / 5 : ℝ) / ((2 * (7 / 5 : ℝ) * (63135 / 100000)) ^ 2 * C.pLo + 4 * (3 / 10)) ≤ C.aHi ∧
  C.cLo ≤ C.aLo * C.muLo / (1 + C.muLo) ∧
  C.aHi * C.muHi / (1 + C.muHi) ≤ C.cHi

private lemma RegimeBCert.Valid.spectral {C : RegimeBCert} (hC : C.Valid) : C.SpectralBounds :=
  ⟨hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private def RegimeBCert.Step1Bounds (C : RegimeBCert) : Prop :=
  1 / (2 * (7 / 5 : ℝ) * C.pLo) - (63135 / 100000 : ℝ) ≤ C.rHi ∧
  (5 / 14 : ℝ) - C.pLo * (63135 / 100000 : ℝ) ≤ C.pRHi ∧
  1 ≤ C.muLo + 2 * (7 / 5 : ℝ) * (63135 / 100000) * C.pLo ∧
  (C.muHi * C.rHi + C.pRHi + C.cHi * (C.muHi * C.rHi + C.pRHi) ^ 2) ^ 2 +
    4 * (C.lamHi * (C.lamHi * C.rHi + C.pRHi + (7 / 5 : ℝ) * C.pRHi * C.rHi)) ^ 2 ≤
      C.sqC ^ 2 ∧
  2 * C.cHi * (C.muHi * C.rHi + C.pRHi + (7 / 5 : ℝ) * C.pRHi * C.rHi) < 1 ∧
  (let Mpos := C.muHi * C.rHi + C.pRHi
   let Mneg := Mpos + (7 / 5 : ℝ) * C.pRHi * C.rHi
   Mneg - C.cLo * Mneg ^ 2 ≤ Mpos + C.cHi * Mpos ^ 2) ∧
  C.sqC ≤ C.e1Bd - C.cHi * C.e1Bd ^ 2

private lemma RegimeBCert.Valid.step1 {C : RegimeBCert} (hC : C.Valid) : C.Step1Bounds :=
  let t := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1⟩

/-- Subsequent-step Lyapunov decay conjuncts projected from `RegimeBCert.Valid`. -/
def RegimeBCert.StepSBounds (C : RegimeBCert) : Prop :=
  C.sqC ≤ C.e1Bd - C.cHi * C.e1Bd ^ 2 ∧
  2 * C.cHi * (C.muHi * C.e1Bd + C.aHi * (C.muHi * C.e1Bd + C.sqC / 2) ^ 2) < 1 ∧
  2 * C.cHi * C.e1Bd < 1 ∧
  C.aQuad ≤ (1 - C.muHi ^ 2) * (1 - C.cHi * C.e1Bd) ^ 2 ∧
  0 < 2 - C.aHi * C.muHi * C.e1Bd ∧
  0 < 2 - 2 * C.cHi * C.e1Bd -
    C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd) ∧
  C.c4Rem + C.c4Use ≤
    C.aLo * C.muLo ^ 4 * C.cLo * (2 - C.aHi * C.muHi * C.e1Bd) *
      (2 - 2 * C.cHi * C.e1Bd -
        C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd)) -
      4 * C.lamHi ^ 2 * C.aHi ^ 2 * C.muHi ^ 4 ∧
  (let k1 := max (-(C.cHi * (1 - 2 * C.muHi) + 4 * C.lamLo ^ 2 * C.aLo * C.muLo))
                 (C.cLo * (1 - 2 * C.muLo) + 4 * C.lamHi ^ 2 * C.aHi * C.muHi)
   let k2 := 2 * C.muHi * C.cHi ^ 2 + 4 * C.muHi ^ 2 * C.aHi * C.cHi
   let k3 := 2 * C.muHi ^ 2 * C.aHi * C.cHi ^ 2 + 4 * C.muHi ^ 3 * C.aHi * C.cHi ^ 2 +
     C.muHi ^ 3 * C.aHi ^ 2 * C.cHi
   let k4 := 6 * C.muHi ^ 4 * C.aHi ^ 2 * C.cHi ^ 2
   let k5 := 2 * C.muHi ^ 5 * C.aHi ^ 3 * C.cHi ^ 2
   4 * C.aHi * C.muHi ^ 2 *
     ((1 - 2 * C.lamLo ^ 2) + k1 * C.e1Bd + k2 * C.e1Bd ^ 2 +
       k3 * C.e1Bd ^ 3 + k4 * C.e1Bd ^ 4 + k5 * C.e1Bd ^ 5) ≤ C.c21Ub) ∧
  (let yBd := C.muHi * C.e1Bd + C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
   let h1Bd := 2 * C.muHi * C.e1Bd + C.sqC / 2
   let w2Bd := 1 + C.aHi * h1Bd
   let d0Bd := C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
   let g1P := 2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2)
   let g1N := (1 + 2 * C.cHi * yBd) * (2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2))
   2 * C.cHi * yBd ≤ 1 ∧
   C.aHi * C.muHi * C.e1Bd ≤ 1 ∧
   0 ≤ (1 - 2 * C.cHi * yBd) * C.aLo - C.cHi * C.aHi ^ 2 * h1Bd ^ 2 ∧
   C.c02Lb ≤ 4 - 4 * C.lamHi ^ 2 * w2Bd ^ 2 - g1P ^ 2 - 8 * C.lamHi ^ 2 * C.aHi * d0Bd -
     2 * yBd * C.aHi ∧
   C.c02Lb ≤ 4 - 4 * C.lamHi ^ 2 * w2Bd ^ 2 - g1N ^ 2 - 8 * C.lamHi ^ 2 * C.aHi * d0Bd) ∧
  C.c21Ub ^ 2 * C.e1Bd ^ 2 ≤ 4 * (C.aQuad + C.c4Use * C.e1Bd ^ 2) * (C.c02Lb - C.eps2)

/-- Definitional expansion of `RegimeBCert.StepSBounds`. -/
theorem RegimeBCert.stepSBounds_def (C : RegimeBCert) :
    C.StepSBounds =
      (C.sqC ≤ C.e1Bd - C.cHi * C.e1Bd ^ 2 ∧
      2 * C.cHi * (C.muHi * C.e1Bd + C.aHi * (C.muHi * C.e1Bd + C.sqC / 2) ^ 2) < 1 ∧
      2 * C.cHi * C.e1Bd < 1 ∧
      C.aQuad ≤ (1 - C.muHi ^ 2) * (1 - C.cHi * C.e1Bd) ^ 2 ∧
      0 < 2 - C.aHi * C.muHi * C.e1Bd ∧
      0 < 2 - 2 * C.cHi * C.e1Bd -
        C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd) ∧
      C.c4Rem + C.c4Use ≤
        C.aLo * C.muLo ^ 4 * C.cLo * (2 - C.aHi * C.muHi * C.e1Bd) *
          (2 - 2 * C.cHi * C.e1Bd -
            C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd)) -
          4 * C.lamHi ^ 2 * C.aHi ^ 2 * C.muHi ^ 4 ∧
      (let k1 := max (-(C.cHi * (1 - 2 * C.muHi) + 4 * C.lamLo ^ 2 * C.aLo * C.muLo))
                     (C.cLo * (1 - 2 * C.muLo) + 4 * C.lamHi ^ 2 * C.aHi * C.muHi)
       let k2 := 2 * C.muHi * C.cHi ^ 2 + 4 * C.muHi ^ 2 * C.aHi * C.cHi
       let k3 := 2 * C.muHi ^ 2 * C.aHi * C.cHi ^ 2 + 4 * C.muHi ^ 3 * C.aHi * C.cHi ^ 2 +
         C.muHi ^ 3 * C.aHi ^ 2 * C.cHi
       let k4 := 6 * C.muHi ^ 4 * C.aHi ^ 2 * C.cHi ^ 2
       let k5 := 2 * C.muHi ^ 5 * C.aHi ^ 3 * C.cHi ^ 2
       4 * C.aHi * C.muHi ^ 2 *
         ((1 - 2 * C.lamLo ^ 2) + k1 * C.e1Bd + k2 * C.e1Bd ^ 2 +
           k3 * C.e1Bd ^ 3 + k4 * C.e1Bd ^ 4 + k5 * C.e1Bd ^ 5) ≤ C.c21Ub) ∧
      (let yBd := C.muHi * C.e1Bd + C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
       let h1Bd := 2 * C.muHi * C.e1Bd + C.sqC / 2
       let w2Bd := 1 + C.aHi * h1Bd
       let d0Bd := C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2
       let g1P := 2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2)
       let g1N := (1 + 2 * C.cHi * yBd) * (2 * C.aHi * C.muHi * C.e1Bd + C.aHi * (C.sqC / 2))
       2 * C.cHi * yBd ≤ 1 ∧
       C.aHi * C.muHi * C.e1Bd ≤ 1 ∧
       0 ≤ (1 - 2 * C.cHi * yBd) * C.aLo - C.cHi * C.aHi ^ 2 * h1Bd ^ 2 ∧
       C.c02Lb ≤ 4 - 4 * C.lamHi ^ 2 * w2Bd ^ 2 - g1P ^ 2 - 8 * C.lamHi ^ 2 * C.aHi * d0Bd -
         2 * yBd * C.aHi ∧
       C.c02Lb ≤ 4 - 4 * C.lamHi ^ 2 * w2Bd ^ 2 - g1N ^ 2 - 8 * C.lamHi ^ 2 * C.aHi * d0Bd) ∧
      C.c21Ub ^ 2 * C.e1Bd ^ 2 ≤ 4 * (C.aQuad + C.c4Use * C.e1Bd ^ 2) * (C.c02Lb - C.eps2)) :=
  rfl

/-- Projection of `RegimeBCert.StepSBounds` from `RegimeBCert.Valid`. -/
lemma RegimeBCert.Valid.stepS {C : RegimeBCert} (hC : C.Valid) : C.StepSBounds :=
  let t := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2⟩

/-- Strict positivity of `C.pLo` from `C.Valid`. -/
lemma RegimeBCert.Valid.pLo_pos {C : RegimeBCert} (hC : C.Valid) : 0 < C.pLo :=
  hC.basic.1

/-- Bound `1 / (2 * (7/5) * C.pLo) - 63135 / 100000 ≤ C.rHi` from `C.Valid`. -/
lemma RegimeBCert.Valid.rHi_ge {C : RegimeBCert} (hC : C.Valid) :
    1 / (2 * (7 / 5 : ℝ) * C.pLo) - (63135 / 100000 : ℝ) ≤ C.rHi :=
  hC.step1.1

/-- Bound `(5 / 14 : ℝ) - C.pLo * (63135 / 100000) ≤ C.pRHi` from `C.Valid`. -/
lemma RegimeBCert.Valid.pRHi_ge {C : RegimeBCert} (hC : C.Valid) :
    (5 / 14 : ℝ) - C.pLo * (63135 / 100000 : ℝ) ≤ C.pRHi :=
  hC.step1.2.1

/-- Bound `1 ≤ C.muLo + 2 * (7/5) * (63135 / 100000) * C.pLo` from `C.Valid`. -/
lemma RegimeBCert.Valid.muLo_pLo_ge {C : RegimeBCert} (hC : C.Valid) :
    1 ≤ C.muLo + 2 * (7 / 5 : ℝ) * (63135 / 100000) * C.pLo :=
  hC.step1.2.2.1

/-! ### 2. Spectral Roots, Coordinate Transformation, and First-Step Invariance -/

/-- Quadratic eigenvalue identities for the `β = 0` Hénon Jacobian linearization. -/
lemma quad_root_bounds {T p b : ℝ} (hTp_pos : 0 < T * p) (hb_pos : 0 < b) (hp_pos : 0 < p) :
    let S_eig := Real.sqrt ((T * p) ^ 2 + 4 * b * p)
    let μ₁ := (T * p + S_eig) / 2
    let lam2 := (-T * p + S_eig) / 2
    0 < μ₁ ∧ 0 < lam2 ∧ μ₁ - lam2 = T * p ∧ μ₁ * lam2 = b * p ∧
      μ₁ ^ 2 - T * p * μ₁ - b * p = 0 ∧ lam2 ^ 2 + T * p * lam2 - b * p = 0 ∧
      (∀ x : ℝ, x ^ 2 - T * p * x - b * p = (x - μ₁) * (x + lam2)) ∧
      (∀ x : ℝ, x ^ 2 + T * p * x - b * p = (x - lam2) * (x + μ₁)) := by
  intro S_eig μ₁ lam2
  have hS_sq : S_eig ^ 2 = (T * p) ^ 2 + 4 * b * p := Real.sq_sqrt (by positivity)
  have hS_gt : T * p < S_eig := by
    have hlt : (T * p) ^ 2 < (T * p) ^ 2 + 4 * b * p := by nlinarith
    have := Real.sqrt_lt_sqrt (sq_nonneg (T * p)) hlt
    rwa [Real.sqrt_sq hTp_pos.le] at this
  have hμ₁_pos : 0 < μ₁ := by dsimp only [μ₁]; linarith
  have hlam2_pos : 0 < lam2 := by dsimp only [lam2]; linarith
  have hsub : μ₁ - lam2 = T * p := by dsimp only [μ₁, lam2]; ring
  have hmul : μ₁ * lam2 = b * p := by dsimp only [μ₁, lam2]; linarith [hS_sq]
  have hq1 : μ₁ ^ 2 - T * p * μ₁ - b * p = 0 := by rw [← hsub, ← hmul]; ring
  have hq2 : lam2 ^ 2 + T * p * lam2 - b * p = 0 := by rw [← hsub, ← hmul]; ring
  refine ⟨hμ₁_pos, hlam2_pos, hsub, hmul, hq1, hq2, ?_, ?_⟩ <;>
    exact fun x ↦ by rw [← hsub, ← hmul]; ring

/-- Interval enclosures for `(μ₁, λ₂, A, c)` over a valid `RegimeBCert`. -/
lemma regimeB_params_bounds (C : RegimeBCert) {p T : ℝ}
    (hp_pos : 0 < p) (hp_lo : C.pLo ≤ p) (hp_hi : p ≤ C.pHi)
    (hT_lo : 2 * (7 / 5 : ℝ) * (63135 / 100000) < T)
    (hT_hi : T < 2 * (7 / 5 : ℝ) * (63136 / 100000))
    (h1_sub : 0 < 1 - T * p - (3 / 10 : ℝ) * p)
    (hC : C.Valid) :
    let S_eig := Real.sqrt ((T * p) ^ 2 + 4 * (3 / 10 : ℝ) * p)
    let μ₁ := (T * p + S_eig) / 2
    let lam2 := (-T * p + S_eig) / 2
    let A := (7 / 5 : ℝ) * p / (μ₁ + lam2) ^ 2
    let c := A * μ₁ / (1 + μ₁)
    0 < μ₁ ∧ 0 < lam2 ∧ μ₁ < 1 ∧ μ₁ - lam2 = T * p ∧ μ₁ * lam2 = (3 / 10 : ℝ) * p ∧
      lam2 ^ 2 + T * p * lam2 - (3 / 10 : ℝ) * p = 0 ∧
      C.muLo ≤ μ₁ ∧ μ₁ ≤ C.muHi ∧ C.lamLo ≤ lam2 ∧ lam2 ≤ C.lamHi ∧
      C.aLo ≤ A ∧ A ≤ C.aHi ∧ C.cLo ≤ c ∧ c ≤ C.cHi := by
  obtain ⟨hp_pos_lo, _, hmu_half, hmu_ord, _, hlam_lo_pos, hlam_ord, _,
    hA_lo_pos, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC.basic
  obtain ⟨hq1_lo, hq1_hi, hlam_lo_bd, hq2_lo, hlam_hi_bd, hq2_hi,
    hA_lo_bd, hA_hi_bd, hc_lo_bd, hc_hi_bd⟩ := hC.spectral
  set S_eig : ℝ := Real.sqrt ((T * p) ^ 2 + 4 * (3 / 10 : ℝ) * p)
  set μ₁ : ℝ := (T * p + S_eig) / 2
  set lam2 : ℝ := (-T * p + S_eig) / 2
  set A : ℝ := (7 / 5 : ℝ) * p / (μ₁ + lam2) ^ 2
  set c : ℝ := A * μ₁ / (1 + μ₁)
  have hTp_pos : 0 < T * p := mul_pos (by linarith only [hT_lo]) hp_pos
  have hqb := quad_root_bounds hTp_pos (by norm_num : (0 : ℝ) < 3 / 10) hp_pos
  change 0 < μ₁ ∧ 0 < lam2 ∧ μ₁ - lam2 = T * p ∧ μ₁ * lam2 = (3 / 10 : ℝ) * p ∧
    μ₁ ^ 2 - T * p * μ₁ - (3 / 10 : ℝ) * p = 0 ∧
    lam2 ^ 2 + T * p * lam2 - (3 / 10 : ℝ) * p = 0 ∧
    (∀ x : ℝ, x ^ 2 - T * p * x - (3 / 10 : ℝ) * p = (x - μ₁) * (x + lam2)) ∧
    (∀ x : ℝ, x ^ 2 + T * p * x - (3 / 10 : ℝ) * p = (x - lam2) * (x + μ₁)) at hqb
  obtain ⟨hμ₁_pos, hlam2_pos, hsub_eig, hmul_eig, _, hq2_eig, hfac1, hfac2⟩ := hqb
  have hμ₁_lt_one : μ₁ < 1 := by
    have hmul : (1 - μ₁) * (1 + lam2) = 1 - T * p - (3 / 10 : ℝ) * p := by
      have := hfac1 1; linarith only [this]
    have hpos : 0 < 1 - μ₁ := pos_of_mul_pos_left (hmul ▸ h1_sub) (by linarith only [hlam2_pos])
    linarith only [hpos]
  have hμ_lo_le : C.muLo ≤ μ₁ := by
    have hT : 2 * (7 / 5 : ℝ) * (63135 / 100000) * C.muLo + 3 / 10 ≤ T * C.muLo + 3 / 10 := by
      have hmul := mul_le_mul_of_nonneg_right hT_lo.le (by linarith only [hmu_half] : 0 ≤ C.muLo)
      linarith only [hmul]
    have h1 := mul_le_mul hT hp_lo (by linarith only [hp_pos_lo]) (by positivity)
    have hle : (C.muLo - μ₁) * (C.muLo + lam2) ≤ 0 := by
      rw [← hfac1 C.muLo]; linarith only [hq1_lo, h1]
    linarith only [nonpos_of_mul_nonpos_left hle (add_pos (by linarith only [hmu_half]) hlam2_pos)]
  have hμ_hi_ge : μ₁ ≤ C.muHi := by
    rcases hq1_hi with h1 | hge
    · rw [h1]; exact hμ₁_lt_one.le
    · have hmu_nn : 0 ≤ C.muHi := by linarith only [hmu_half, hmu_ord]
      have hT : T * C.muHi + 3 / 10 ≤ 2 * (7 / 5 : ℝ) * (63136 / 100000) * C.muHi + 3 / 10 := by
        have hmul := mul_le_mul_of_nonneg_right hT_hi.le hmu_nn
        linarith only [hmul]
      have hT_nn : 0 ≤ T * C.muHi + 3 / 10 := by
        have hTpos : 0 ≤ T := by linarith only [hT_lo]
        positivity
      have h1 := mul_le_mul hT hp_hi hp_pos.le (by linarith only [hT_nn, hT])
      have hge' : 0 ≤ (C.muHi - μ₁) * (C.muHi + lam2) := by
        rw [← hfac1 C.muHi]; linarith only [hge, h1]
      have hpos : 0 < C.muHi + lam2 := add_pos (by linarith only [hmu_half, hmu_ord]) hlam2_pos
      linarith only [nonneg_of_mul_nonneg_left hge' hpos]
  have hlam_lo_le : C.lamLo ≤ lam2 := by
    have h2 : T * C.lamLo - 3 / 10 ≤ 2 * (7 / 5 : ℝ) * (63136 / 100000) * C.lamLo - 3 / 10 := by
      linarith only [mul_le_mul_of_nonneg_right hT_hi.le hlam_lo_pos.le]
    have h1 : (T * C.lamLo - 3 / 10) * p ≤
        (2 * (7 / 5 : ℝ) * (63136 / 100000) * C.lamLo - 3 / 10) * C.pLo :=
      (mul_le_mul_of_nonneg_right h2 hp_pos.le).trans (mul_le_mul_of_nonpos_left hp_lo hlam_lo_bd)
    have hle : (C.lamLo - lam2) * (C.lamLo + μ₁) ≤ 0 := by
      rw [← hfac2 C.lamLo]; linarith only [hq2_lo, h1]
    linarith only [nonpos_of_mul_nonpos_left hle (add_pos hlam_lo_pos hμ₁_pos)]
  have hlam_hi_ge : lam2 ≤ C.lamHi := by
    have h2 : 2 * (7 / 5 : ℝ) * (63135 / 100000) * C.lamHi - 3 / 10 ≤ T * C.lamHi - 3 / 10 := by
      linarith only [mul_le_mul_of_nonneg_right hT_lo.le (hlam_lo_pos.le.trans hlam_ord)]
    have h1 : (2 * (7 / 5 : ℝ) * (63135 / 100000) * C.lamHi - 3 / 10) * C.pHi ≤
        (T * C.lamHi - 3 / 10) * p :=
      (mul_le_mul_of_nonpos_left hp_hi hlam_hi_bd).trans (mul_le_mul_of_nonneg_right h2 hp_pos.le)
    have hge : 0 ≤ (C.lamHi - lam2) * (C.lamHi + μ₁) := by
      rw [← hfac2 C.lamHi]; linarith only [hq2_hi, h1]
    linarith only [nonneg_of_mul_nonneg_left hge (add_pos (hlam_lo_pos.trans_le hlam_ord) hμ₁_pos)]
  have hA_eq : A = (7 / 5 : ℝ) / (T ^ 2 * p + 4 * (3 / 10 : ℝ)) := by
    have hsum_sq : (μ₁ + lam2) ^ 2 = p * (T ^ 2 * p + 4 * (3 / 10 : ℝ)) := by
      have hSsq : S_eig ^ 2 = (T * p) ^ 2 + 4 * (3 / 10 : ℝ) * p := Real.sq_sqrt (by positivity)
      calc (μ₁ + lam2) ^ 2 = S_eig ^ 2 := by dsimp only [μ₁, lam2]; ring
        _ = (T * p) ^ 2 + 4 * (3 / 10 : ℝ) * p := hSsq
        _ = p * (T ^ 2 * p + 4 * (3 / 10 : ℝ)) := by ring
    dsimp only [A]; rw [hsum_sq]; field_simp [hp_pos.ne']
  have hA_lo : C.aLo ≤ A := by
    rw [hA_eq]
    have hden_pos : 0 < T ^ 2 * p + 4 * (3 / 10 : ℝ) := by positivity
    have hTsq : T ^ 2 ≤ (2 * (7 / 5 : ℝ) * (63136 / 100000)) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hT_lo]) hT_hi.le 2
    have hden_le : T ^ 2 * p + 4 * (3 / 10 : ℝ) ≤
        (2 * (7 / 5 : ℝ) * (63136 / 100000)) ^ 2 * C.pHi + 4 * (3 / 10 : ℝ) := by
      have := mul_le_mul hTsq hp_hi hp_pos.le (by positivity); linarith only [this]
    exact hA_lo_bd.trans (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le)
  have hA_hi : A ≤ C.aHi := by
    rw [hA_eq]
    have hden_pos : 0 < (2 * (7 / 5 : ℝ) * (63135 / 100000)) ^ 2 * C.pLo + 4 * (3 / 10 : ℝ) := by
      positivity
    have hTsq : (2 * (7 / 5 : ℝ) * (63135 / 100000)) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hT_lo.le 2
    have hden_le : (2 * (7 / 5 : ℝ) * (63135 / 100000)) ^ 2 * C.pLo + 4 * (3 / 10 : ℝ) ≤
        T ^ 2 * p + 4 * (3 / 10 : ℝ) := by
      have := mul_le_mul hTsq hp_lo (by positivity) (by positivity); linarith only [this]
    exact (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le).trans hA_hi_bd
  have hc_lo : C.cLo ≤ c := by
    have hratio : C.muLo / (1 + C.muLo) ≤ μ₁ / (1 + μ₁) := by
      rw [div_le_div_iff₀ (by linarith only [hmu_half]) (by linarith only [hμ₁_pos])]
      nlinarith only [hμ_lo_le]
    have hratio_nn : 0 ≤ C.muLo / (1 + C.muLo) :=
      div_nonneg (by linarith only [hmu_half]) (by linarith only [hmu_half])
    have hmul := mul_le_mul hA_lo hratio hratio_nn (hA_lo_pos.le.trans hA_lo)
    rw [show C.aLo * C.muLo / (1 + C.muLo) = C.aLo * (C.muLo / (1 + C.muLo)) by ring]
      at hc_lo_bd
    rw [show c = A * (μ₁ / (1 + μ₁)) by dsimp only [c]; ring]
    exact hc_lo_bd.trans hmul
  have hc_hi : c ≤ C.cHi := by
    have hratio : μ₁ / (1 + μ₁) ≤ C.muHi / (1 + C.muHi) := by
      rw [div_le_div_iff₀ (by linarith only [hμ₁_pos]) (by linarith only [hmu_half, hmu_ord])]
      nlinarith only [hμ_hi_ge]
    have hratio_nn : 0 ≤ μ₁ / (1 + μ₁) :=
      div_nonneg hμ₁_pos.le (by linarith only [hμ₁_pos])
    have hmul := mul_le_mul hA_hi hratio hratio_nn (hA_lo_pos.le.trans hA_lo |>.trans hA_hi)
    rw [show C.aHi * C.muHi / (1 + C.muHi) = C.aHi * (C.muHi / (1 + C.muHi)) by ring]
      at hc_hi_bd
    rw [show c = A * (μ₁ / (1 + μ₁)) by dsimp only [c]; ring]
    exact hmul.trans hc_hi_bd
  exact ⟨hμ₁_pos, hlam2_pos, hμ₁_lt_one, hsub_eig, hmul_eig, hq2_eig,
    hμ_lo_le, hμ_hi_ge, hlam_lo_le, hlam_hi_ge, hA_lo, hA_hi, hc_lo, hc_hi⟩

/-- Branch-selection bound recovering `|x| ≤ E1` from `|x + cVal * x ^ 2| ≤ sqC` and `|x| ≤ M`. -/
lemma e1_bound_of_sq {cVal cHi sqC E1 M x : ℝ}
    (hc_nn : 0 ≤ cVal) (hc_hi : cVal ≤ cHi) (hE1_sqC : sqC ≤ E1 - cHi * E1 ^ 2)
    (hq : |x + cVal * x ^ 2| ≤ sqC) (h2cE1 : 2 * cHi * E1 < 1)
    (h2cM : 2 * cHi * M < 1) (hxM : |x| ≤ M) :
    |x| ≤ E1 := by
  have hq_lb : |x| - cHi * |x| ^ 2 ≤ |x + cVal * x ^ 2| := by
    have h1 := abs_sub_abs_le_abs_sub x (-cVal * x ^ 2)
    rw [show -cVal * x ^ 2 = -(cVal * x ^ 2) by ring, abs_neg, abs_mul, abs_of_nonneg hc_nn,
      abs_pow, show x - -(cVal * x ^ 2) = x + cVal * x ^ 2 by ring] at h1
    have hcm : cVal * |x| ^ 2 ≤ cHi * |x| ^ 2 := mul_le_mul_of_nonneg_right hc_hi (sq_nonneg _)
    linarith only [h1, hcm]
  have hsub : 0 ≤ (E1 - |x|) * (1 - cHi * (E1 + |x|)) := by nlinarith [hE1_sqC, hq, hq_lb]
  have hpos : 0 < 1 - cHi * (E1 + |x|) := by
    have hce : cHi * E1 + cHi * |x| ≤ cHi * E1 + cHi * M := by
      have := mul_le_mul_of_nonneg_left hxM (hc_nn.trans hc_hi)
      linarith only [this]
    linarith only [hce, h2cE1, h2cM]
  linarith only [nonneg_of_mul_nonneg_left hsub hpos]

/-- Coordinate transformation of one constant VMTOC Hénon step into eigen-coordinates
`(e₁, e₂) = (u - (p / μ₁) v, λ₂ u + p v)`. -/
lemma henon_beta_zero_eig_step {p T μ₁ lam2 A : ℝ}
    (hμ₁_pos : 0 < μ₁) (hlam2_pos : 0 < lam2) (hsub_eig : μ₁ - lam2 = T * p)
    (hmul_eig : μ₁ * lam2 = (3 / 10 : ℝ) * p)
    (hq2_eig : lam2 ^ 2 + T * p * lam2 - (3 / 10 : ℝ) * p = 0)
    (hA_def : A = (7 / 5 : ℝ) * p / (μ₁ + lam2) ^ 2)
    {u v u' v' : ℝ}
    (hu' : u' = -T * p * u - (7 / 5 : ℝ) * p * u ^ 2 + p * v)
    (hv' : v' = (3 / 10 : ℝ) * u) :
    let e1 := u - (p / μ₁) * v
    let e2 := lam2 * u + p * v
    let e1' := u' - (p / μ₁) * v'
    let e2' := lam2 * u' + p * v'
    μ₁ * e1 + e2 = (μ₁ + lam2) * u ∧
      e1' = -μ₁ * e1 - A * (μ₁ * e1 + e2) ^ 2 ∧
      e2' = lam2 * (e2 - A * (μ₁ * e1 + e2) ^ 2) := by
  intro e1 e2 e1' e2'
  have hsum : μ₁ * e1 + e2 = (μ₁ + lam2) * u := by
    dsimp only [e1, e2]
    field_simp [hμ₁_pos.ne']
    ring
  have hapu : (7 / 5 : ℝ) * p * u ^ 2 = A * (μ₁ + lam2) ^ 2 * u ^ 2 := by
    have hsum_pos : μ₁ + lam2 ≠ 0 := by linarith only [hμ₁_pos, hlam2_pos]
    rw [hA_def]
    field_simp [hsum_pos]
  have hA_term : A * (μ₁ * e1 + e2) ^ 2 = (7 / 5 : ℝ) * p * u ^ 2 := by
    rw [hsum, hapu]; ring
  have he1' : e1' = -μ₁ * e1 - A * (μ₁ * e1 + e2) ^ 2 := by
    rw [hA_term]
    dsimp only [e1', e1]
    rw [hu', hv']
    have h1 : (p * (3 / 10 : ℝ) / μ₁) = lam2 := by
      rw [div_eq_iff hμ₁_pos.ne']; linarith only [hmul_eig]
    calc -T * p * u - (7 / 5 : ℝ) * p * u ^ 2 + p * v - p / μ₁ * ((3 / 10 : ℝ) * u)
        = -((T * p + p * (3 / 10 : ℝ) / μ₁) * u) + p * v - (7 / 5 : ℝ) * p * u ^ 2 := by ring
      _ = -(μ₁ * u - p * v) - (7 / 5 : ℝ) * p * u ^ 2 := by rw [h1, ← hsub_eig]; ring
      _ = -μ₁ * (u - p / μ₁ * v) - (7 / 5 : ℝ) * p * u ^ 2 := by field_simp [hμ₁_pos.ne']
  have he2' : e2' = lam2 * (e2 - A * (μ₁ * e1 + e2) ^ 2) := by
    rw [hA_term]
    dsimp only [e2', e2]
    rw [hu', hv']
    have hq : -lam2 * T * p + p * (3 / 10 : ℝ) = lam2 ^ 2 := by linarith only [hq2_eig]
    calc lam2 * (-T * p * u - (7 / 5 : ℝ) * p * u ^ 2 + p * v) + p * ((3 / 10 : ℝ) * u)
        = (-lam2 * T * p + p * (3 / 10 : ℝ)) * u + lam2 * p * v -
            lam2 * ((7 / 5 : ℝ) * p * u ^ 2) := by ring
      _ = lam2 ^ 2 * u + lam2 * p * v - lam2 * ((7 / 5 : ℝ) * p * u ^ 2) := by rw [hq]
      _ = lam2 * (lam2 * u + p * v - (7 / 5 : ℝ) * p * u ^ 2) := by ring
  exact ⟨hsum, he1', he2'⟩

/-- First-step invariance: any initial point `(u, v)` with `|u| < Rmax` and `|v| < Rmax` maps in
one step into the invariant Lyapunov sublevel set `(e₁' + c (e₁')²)² + 4 (e₂')² ≤ C.sqC²` and
satisfies `|e₁'| ≤ C.e1Bd`. -/
lemma step1_invariance (C : RegimeBCert) {p T Rmax μ₁ lam2 c u v : ℝ}
    (hp_pos : 0 < p) (hμ₁_pos : 0 < μ₁) (hlam2_pos : 0 < lam2) (hRmax_pos : 0 < Rmax)
    (hsub_eig : μ₁ - lam2 = T * p) (hmul_eig : μ₁ * lam2 = (3 / 10 : ℝ) * p)
    (hq2_eig : lam2 ^ 2 + T * p * lam2 - (3 / 10 : ℝ) * p = 0)
    (hμ_hi : μ₁ ≤ C.muHi) (hlam_hi : lam2 ≤ C.lamHi)
    (hc_lo : C.cLo ≤ c) (hc_hi : c ≤ C.cHi) (hC : C.Valid)
    (hRmax_le : Rmax ≤ C.rHi) (hpRmax_le : p * Rmax ≤ C.pRHi)
    (h2aR : 2 * (7 / 5 : ℝ) * p * Rmax = 1 - T * p) (hμTp_ge1 : 1 ≤ μ₁ + T * p)
    (hu : |u| < Rmax) (hv : |v| < Rmax) :
    let u' := -T * p * u - (7 / 5 : ℝ) * p * u ^ 2 + p * v
    let v' := (3 / 10 : ℝ) * u
    let e1' := u' - (p / μ₁) * v'
    let e2' := lam2 * u' + p * v'
    (e1' + c * e1' ^ 2) ^ 2 + 4 * e2' ^ 2 ≤ C.sqC ^ 2 ∧ |e1'| ≤ C.e1Bd := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hc_lo_nn, _, hsqC_pos, _, _, _, _, _, _, _, _⟩ := hC.basic
  obtain ⟨_, _, _, hstep1_V, hstep1_2c, hstep1_neg, hE1_sqC⟩ := hC.step1
  have h2cE1 := hC.stepS.2.2.1
  intro u' v' e1' e2'
  have hu_bd := abs_lt.mp hu
  have he1'_formula : e1' = -μ₁ * u - (7 / 5 : ℝ) * p * u ^ 2 + p * v := by
    have hlam_eq : p * (3 / 10 : ℝ) / μ₁ = lam2 := by
      rw [div_eq_iff hμ₁_pos.ne']; linarith only [hmul_eig]
    calc e1' = -((T * p + p * (3 / 10 : ℝ) / μ₁) * u) + p * v - (7 / 5 : ℝ) * p * u ^ 2 := by
          dsimp only [e1', u', v']; ring
      _ = -(μ₁ * u) + p * v - (7 / 5 : ℝ) * p * u ^ 2 := by rw [hlam_eq, ← hsub_eig]; ring
      _ = -μ₁ * u - (7 / 5 : ℝ) * p * u ^ 2 + p * v := by ring
  have hf_ge : -μ₁ * Rmax ≤ μ₁ * u + (7 / 5 : ℝ) * p * u ^ 2 := by
    have hid : μ₁ * u + (7 / 5 : ℝ) * p * u ^ 2 - (-μ₁ * Rmax + (7 / 5 : ℝ) * p * Rmax ^ 2) =
        (u + Rmax) * (μ₁ + (7 / 5 : ℝ) * p * (u - Rmax)) := by ring
    have h1 : 0 ≤ u + Rmax := by linarith only [hu_bd.1]
    have h2 : 0 ≤ μ₁ + (7 / 5 : ℝ) * p * (u - Rmax) := by
      have hu_sub : -2 * Rmax ≤ u - Rmax := by linarith only [hu_bd.1]
      have hap_nn : 0 ≤ (7 / 5 : ℝ) * p := mul_nonneg (by norm_num) hp_pos.le
      calc 0 ≤ μ₁ + T * p - 1 := by linarith only [hμTp_ge1]
        _ = μ₁ - 2 * (7 / 5 : ℝ) * p * Rmax := by linarith only [h2aR]
        _ = μ₁ + (7 / 5 : ℝ) * p * (-2 * Rmax) := by ring
        _ ≤ μ₁ + (7 / 5 : ℝ) * p * (u - Rmax) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hu_sub hap_nn) μ₁
    have hapR_nn : 0 ≤ (7 / 5 : ℝ) * p * Rmax ^ 2 := by positivity
    linarith only [hid, mul_nonneg h1 h2, hapR_nn]
  have hμR : μ₁ * Rmax ≤ C.muHi * C.rHi :=
    mul_le_mul hμ_hi hRmax_le hRmax_pos.le (hμ₁_pos.le.trans hμ_hi)
  have hpv_abs : |p * v| ≤ C.pRHi := by
    rw [abs_mul, abs_of_pos hp_pos]
    exact (mul_le_mul_of_nonneg_left hv.le hp_pos.le).trans hpRmax_le
  have hpRHi_nn : 0 ≤ C.pRHi := (mul_nonneg hp_pos.le hRmax_pos.le).trans hpRmax_le
  have hpu2 : (7 / 5 : ℝ) * p * u ^ 2 ≤ (7 / 5 : ℝ) * C.pRHi * C.rHi := by
    have hu_sq : u ^ 2 ≤ Rmax ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu.le 2
    have h1 : (7 / 5 : ℝ) * p * u ^ 2 ≤ (7 / 5 : ℝ) * (p * Rmax) * Rmax := by
      calc (7 / 5 : ℝ) * p * u ^ 2 ≤ (7 / 5 : ℝ) * p * Rmax ^ 2 :=
            mul_le_mul_of_nonneg_left hu_sq (mul_nonneg (by norm_num) hp_pos.le)
        _ = (7 / 5 : ℝ) * (p * Rmax) * Rmax := by ring
    have h2 : (7 / 5 : ℝ) * (p * Rmax) * Rmax ≤ (7 / 5 : ℝ) * C.pRHi * C.rHi :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpRmax_le (by norm_num)) hRmax_le hRmax_pos.le
        (mul_nonneg (by norm_num) hpRHi_nn)
    exact h1.trans h2
  set Mpos := C.muHi * C.rHi + C.pRHi
  set Mneg := Mpos + (7 / 5 : ℝ) * C.pRHi * C.rHi
  have he1'_ub : e1' ≤ Mpos := by
    have hpv_ub : p * v ≤ C.pRHi := (le_abs_self _).trans hpv_abs
    rw [he1'_formula]
    linarith only [hf_ge, hμR, hpv_ub]
  have he1'_lb : -Mneg ≤ e1' := by
    have hμu_abs : |μ₁ * u| ≤ C.muHi * C.rHi := by
      rw [abs_mul, abs_of_pos hμ₁_pos]
      exact (mul_le_mul_of_nonneg_left hu.le hμ₁_pos.le).trans hμR
    have hμu_lb : -(C.muHi * C.rHi) ≤ -μ₁ * u := by linarith only [(abs_le.mp hμu_abs).2]
    have hpv_lb : -C.pRHi ≤ p * v := (abs_le.mp hpv_abs).1
    rw [he1'_formula]
    dsimp only [Mneg, Mpos]
    linarith only [hμu_lb, hpu2, hpv_lb]
  have hq1_abs : |e1' + c * e1' ^ 2| ≤ Mpos + C.cHi * Mpos ^ 2 := by
    have hc_nn : 0 ≤ c := hc_lo_nn.trans hc_lo
    have hMpos_nn : 0 ≤ Mpos :=
      add_nonneg (mul_nonneg (hμ₁_pos.le.trans hμ_hi) (hRmax_pos.le.trans hRmax_le)) hpRHi_nn
    rcases le_or_gt 0 e1' with he1_nn | he1_neg
    · have h0 : 0 ≤ e1' + c * e1' ^ 2 := add_nonneg he1_nn (mul_nonneg hc_nn (sq_nonneg _))
      have hsq : e1' ^ 2 ≤ Mpos ^ 2 := sq_le_sq' (by linarith only [he1_nn, hMpos_nn]) he1'_ub
      have h1 : e1' + c * e1' ^ 2 ≤ Mpos + C.cHi * Mpos ^ 2 := by
        have hcm : c * e1' ^ 2 ≤ C.cHi * Mpos ^ 2 :=
          mul_le_mul hc_hi hsq (sq_nonneg _) (hc_nn.trans hc_hi)
        linarith only [he1'_ub, hcm]
      rw [abs_of_nonneg h0]
      exact h1
    · set t := -e1'
      have ht_pos : 0 < t := neg_pos.mpr he1_neg
      have ht_le : t ≤ Mneg := by dsimp only [t]; linarith only [he1'_lb]
      have hMneg_nn : 0 ≤ Mneg := ht_pos.le.trans ht_le
      have h2ct : 2 * C.cHi * t < 1 :=
        (mul_le_mul_of_nonneg_left ht_le (by linarith only [hc_nn, hc_hi])).trans_lt hstep1_2c
      have htc_nn : 0 ≤ t - c * t ^ 2 := by
        have hct : c * t ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hc_hi ht_pos.le
          linarith only [this, h2ct]
        nlinarith only [ht_pos, hct]
      have hdiff : t - c * t ^ 2 ≤ Mneg - C.cLo * Mneg ^ 2 := by
        have h1 : 0 ≤ (Mneg - t) * (1 - c * (Mneg + t)) := by
          have hm1 : 0 ≤ Mneg - t := sub_nonneg.mpr ht_le
          have hsum : Mneg + t ≤ 2 * Mneg := by linarith only [ht_le]
          have hcM : c * (Mneg + t) ≤ C.cHi * (2 * Mneg) :=
            mul_le_mul hc_hi hsum (add_nonneg hMneg_nn ht_pos.le) (hc_nn.trans hc_hi)
          have hm2 : 0 ≤ 1 - c * (Mneg + t) := by linarith only [hcM, hstep1_2c]
          exact mul_nonneg hm1 hm2
        have h2 : Mneg - c * Mneg ^ 2 - (t - c * t ^ 2) = (Mneg - t) * (1 - c * (Mneg + t)) := by
          ring
        have h3 : C.cLo * Mneg ^ 2 ≤ c * Mneg ^ 2 :=
          mul_le_mul_of_nonneg_right hc_lo (sq_nonneg _)
        linarith only [h1, h2, h3]
      have heq : e1' + c * e1' ^ 2 = -(t - c * t ^ 2) := by dsimp only [t]; ring
      rw [heq, abs_neg, abs_of_nonneg htc_nn]
      exact hdiff.trans hstep1_neg
  have he2'_formula : e2' = lam2 * (lam2 * u + p * v - (7 / 5 : ℝ) * p * u ^ 2) := by
    have hq : -lam2 * T * p + p * (3 / 10 : ℝ) = lam2 ^ 2 := by linarith only [hq2_eig]
    calc e2' = (-lam2 * T * p + p * (3 / 10 : ℝ)) * u + lam2 * p * v -
            lam2 * ((7 / 5 : ℝ) * p * u ^ 2) := by dsimp only [e2', u', v']; ring
      _ = lam2 ^ 2 * u + lam2 * p * v - lam2 * ((7 / 5 : ℝ) * p * u ^ 2) := by rw [hq]
      _ = lam2 * (lam2 * u + p * v - (7 / 5 : ℝ) * p * u ^ 2) := by ring
  have he2'_abs :
      |e2'| ≤ C.lamHi * (C.lamHi * C.rHi + C.pRHi + (7 / 5 : ℝ) * C.pRHi * C.rHi) := by
    have hlamu : |lam2 * u| ≤ C.lamHi * C.rHi := by
      rw [abs_mul, abs_of_pos hlam2_pos]
      exact mul_le_mul hlam_hi (hu.le.trans hRmax_le) (abs_nonneg _) (hlam2_pos.le.trans hlam_hi)
    have hapu_nn : 0 ≤ (7 / 5 : ℝ) * p * u ^ 2 := by positivity
    have hinner : |lam2 * u + p * v - (7 / 5 : ℝ) * p * u ^ 2| ≤
        C.lamHi * C.rHi + C.pRHi + (7 / 5 : ℝ) * C.pRHi * C.rHi := by
      calc |lam2 * u + p * v - (7 / 5 : ℝ) * p * u ^ 2|
          ≤ |lam2 * u + p * v| + |(7 / 5 : ℝ) * p * u ^ 2| := abs_sub _ _
        _ ≤ |lam2 * u| + |p * v| + (7 / 5 : ℝ) * p * u ^ 2 := by
            rw [abs_of_nonneg hapu_nn]; gcongr; exact abs_add_le _ _
        _ ≤ C.lamHi * C.rHi + C.pRHi + (7 / 5 : ℝ) * C.pRHi * C.rHi := by
            linarith only [hlamu, hpv_abs, hpu2]
    rw [he2'_formula, abs_mul, abs_of_pos hlam2_pos]
    exact mul_le_mul hlam_hi hinner (abs_nonneg _) (hlam2_pos.le.trans hlam_hi)
  have hV_le : (e1' + c * e1' ^ 2) ^ 2 + 4 * e2' ^ 2 ≤ C.sqC ^ 2 := by
    have hq_sq : (e1' + c * e1' ^ 2) ^ 2 ≤ (Mpos + C.cHi * Mpos ^ 2) ^ 2 := by
      rw [← sq_abs (e1' + c * e1' ^ 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hq1_abs 2
    have he2_sq : e2' ^ 2 ≤
        (C.lamHi * (C.lamHi * C.rHi + C.pRHi + (7 / 5 : ℝ) * C.pRHi * C.rHi)) ^ 2 := by
      rw [← sq_abs e2']
      exact pow_le_pow_left₀ (abs_nonneg _) he2'_abs 2
    linarith only [hq_sq, he2_sq, hstep1_V]
  refine ⟨hV_le, ?_⟩
  have hq_sqC : |e1' + c * e1' ^ 2| ≤ C.sqC := by
    have hsq : |e1' + c * e1' ^ 2| ^ 2 ≤ C.sqC ^ 2 := by
      rw [sq_abs]
      nlinarith only [hV_le, sq_nonneg e2']
    nlinarith only [hsq, abs_nonneg (e1' + c * e1' ^ 2), hsqC_pos]
  have he1'_abs : |e1'| ≤ Mneg := by
    have hMpos_le : Mpos ≤ Mneg := by
      dsimp only [Mneg]
      have h2 : 0 ≤ C.rHi := hRmax_pos.le.trans hRmax_le
      linarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 5) hpRHi_nn) h2]
    exact abs_le.mpr ⟨he1'_lb, he1'_ub.trans hMpos_le⟩
  exact e1_bound_of_sq (hc_lo_nn.trans hc_lo) hc_hi hE1_sqC hq_sqC h2cE1 hstep1_2c he1'_abs

end HenonBasinCerts

end Papers.arxiv_2208_09092
