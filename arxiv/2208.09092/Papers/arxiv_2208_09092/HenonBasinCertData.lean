module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman and Alexandra Rodkina, "On Target-Oriented Control of Hénon and Lozi maps",
arXiv:2208.09092 (v1), https://arxiv.org/abs/2208.09092 (DOI: 10.1080/10236198.2022.2088286).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2208_09092.HenonBasinCerts

import Mathlib.Tactic.NormNum

/-!
# Concrete Subinterval Certificates for Hénon Basin Stabilization

Concrete rational interval certificates `I₁`–`I₅` covering `1 - α ∈ [9/25, 121/250]` and their
`norm_num` validity proofs for constant Hénon VMTOC (`a = 7 / 5`, `b = 3 / 10`, `β = 0`) in
Section 2.2.1 (, lines 469–472) of Elena Braverman and Alexandra Rodkina,
*On Target-Oriented Control of Hénon and Lozi maps* (`arXiv:2208.09092v1`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2208_09092`:
- `certI1`, `certI2`, `certI3`, `certI4`, `certI5`: explicit rational `RegimeBCert` records
  covering `[9/25, 19/50]`, `[19/50, 21/50]`, `[21/50, 91/200]`, `[91/200, 12/25]`, and
  `[12/25, 121/250]`.
- `certI1_valid`–`certI5_valid`: validity proofs.

## Source correspondence

- Supporting rational certificates for Section 2.2.1 (, lines 469–472) of
  `GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`
  (`arXiv:2208.09092v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09092

noncomputable section HenonBasinCertData

/-! ### 1. Concrete Subinterval Certificates `I₁`–`I₅` -/

/-- Certificate `I₁` covering `1 - α ∈ [9/25, 19/50]`. -/
def certI1 : RegimeBCert where
  pLo := 9 / 25
  pHi := 19 / 50
  muLo := 1939 / 2500
  muHi := 4061 / 5000
  lamLo := 87 / 625
  lamHi := 351 / 2500
  rHi := 451 / 1250
  pRHi := 1299 / 10000
  aLo := 5863 / 10000
  aHi := 3011 / 5000
  cLo := 2561 / 10000
  cHi := 2699 / 10000
  sqC := 4763 / 10000
  e1Bd := 2807 / 5000
  aQuad := 49 / 200
  eps2 := 467 / 625
  c4Rem := 7 / 1000
  c4Use := 331 / 2500
  c21Ub := 9949 / 5000
  c02Lb := 1033 / 400

/-- Certificate `I₂` covering `1 - α ∈ [19/50, 21/50]`. -/
def certI2 : RegimeBCert where
  pLo := 19 / 50
  pHi := 21 / 50
  muLo := 8121 / 10000
  muHi := 8849 / 10000
  lamLo := 1403 / 10000
  lamHi := 89 / 625
  rHi := 617 / 2000
  pRHi := 1173 / 10000
  aLo := 1393 / 2500
  aHi := 733 / 1250
  cLo := 2497 / 10000
  cHi := 2753 / 10000
  sqC := 873 / 2000
  e1Bd := 2537 / 5000
  aQuad := 321 / 2000
  eps2 := 4749 / 10000
  c4Rem := 39 / 5000
  c4Use := 1481 / 10000
  c21Ub := 1153 / 500
  c02Lb := 2673 / 1000

/-- Certificate `I₃` covering `1 - α ∈ [21/50, 91/200]`. -/
def certI3 : RegimeBCert where
  pLo := 21 / 50
  pHi := 91 / 200
  muLo := 553 / 625
  muHi := 9483 / 10000
  lamLo := 1423 / 10000
  lamHi := 18 / 125
  rHi := 219 / 1000
  pRHi := 23 / 250
  aLo := 5339 / 10000
  aHi := 5573 / 10000
  cLo := 1253 / 5000
  cHi := 2713 / 10000
  sqC := 327 / 1000
  e1Bd := 3627 / 10000
  aQuad := 409 / 5000
  eps2 := 7989 / 10000
  c4Rem := 3 / 250
  c4Use := 2287 / 10000
  c21Ub := 11421 / 5000
  c02Lb := 6263 / 2000

/-- Certificate `I₄` covering `1 - α ∈ [91/200, 12/25]`. -/
def certI4 : RegimeBCert where
  pLo := 91 / 200
  pHi := 12 / 25
  muLo := 23707 / 25000
  muHi := 1987 / 2000
  lamLo := 7197 / 50000
  lamHi := 2899 / 20000
  rHi := 7679 / 50000
  pRHi := 1747 / 25000
  aLo := 1037 / 2000
  aHi := 53397 / 100000
  cLo := 6309 / 25000
  cHi := 6653 / 25000
  sqC := 2377 / 10000
  e1Bd := 2551 / 10000
  aQuad := 7 / 625
  eps2 := 1099 / 2500
  c4Rem := 171 / 10000
  c4Use := 647 / 2000
  c21Ub := 281 / 125
  c02Lb := 8571 / 2500

/-- Certificate `I₅` covering `1 - α ∈ [12/25, 121/250]`. -/
def certI5 : RegimeBCert where
  pLo := 12 / 25
  pHi := 121 / 250
  muLo := 99347 / 100000
  muHi := 1
  lamLo := 7247 / 50000
  lamHi := 1451 / 10000
  rHi := 1127 / 10000
  pRHi := 541 / 10000
  aLo := 51611 / 100000
  aHi := 12963 / 25000
  cLo := 643 / 2500
  cHi := 12963 / 50000
  sqC := 439 / 2500
  e1Bd := 369 / 2000
  aQuad := 0
  eps2 := 2341 / 5000
  c4Rem := 111 / 5000
  c4Use := 4217 / 10000
  c21Ub := 21211 / 10000
  c02Lb := 18019 / 5000

/-! ### 2. Numerical Verification of Certificates `I₁`–`I₅` -/

private lemma regimeB_cert_valid_split (C : RegimeBCert)
    (h1 : 0 < C.pLo ∧ C.pLo ≤ C.pHi ∧ (1 / 2 : ℝ) ≤ C.muLo ∧ C.muLo ≤ C.muHi ∧ C.muHi ≤ 1 ∧
      0 < C.lamLo ∧ C.lamLo ≤ C.lamHi ∧ 2 * C.lamHi ^ 2 ≤ 1 ∧ 0 < C.aLo ∧ C.aLo ≤ C.aHi ∧
      0 ≤ C.cLo ∧ C.cLo ≤ C.cHi ∧ 0 < C.sqC ∧ 0 < C.e1Bd ∧ 0 ≤ C.rHi ∧ 0 ≤ C.pRHi ∧
      0 ≤ C.aQuad ∧ 0 < C.eps2 ∧ 0 < C.c4Rem ∧ 0 ≤ C.c4Use ∧ C.eps2 < C.c02Lb)
    (h2 : C.muLo ^ 2 - (2 * (7 / 5 : ℝ) * (63135 / 100000) * C.muLo + 3 / 10) * C.pLo ≤ 0 ∧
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
      1 ≤ C.muLo + 2 * (7 / 5 : ℝ) * (63135 / 100000) * C.pLo)
    (h3 :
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
        C.cHi * C.aHi * C.muHi ^ 2 * C.e1Bd ^ 2 * (2 + C.aHi * C.muHi * C.e1Bd))
    (h4 :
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
      C.c21Ub ^ 2 * C.e1Bd ^ 2 ≤ 4 * (C.aQuad + C.c4Use * C.e1Bd ^ 2) * (C.c02Lb - C.eps2)) :
    C.Valid := by
  rw [RegimeBCert.valid_def]
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1,
    h3.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2,
    h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩

/-- Validity proof for certificate `I₁`. -/
lemma certI1_valid : certI1.Valid := by
  refine regimeB_cert_valid_split certI1 ?_ ?_ ?_ ?_
  · dsimp only [certI1]; norm_num
  · dsimp only [certI1]
    refine ⟨by norm_num, Or.inr (by norm_num), ?_⟩
    norm_num
  · dsimp only [certI1]; norm_num
  · dsimp only [certI1]; norm_num

/-- Validity proof for certificate `I₂`. -/
lemma certI2_valid : certI2.Valid := by
  refine regimeB_cert_valid_split certI2 ?_ ?_ ?_ ?_
  · dsimp only [certI2]; norm_num
  · dsimp only [certI2]
    refine ⟨by norm_num, Or.inr (by norm_num), ?_⟩
    norm_num
  · dsimp only [certI2]; norm_num
  · dsimp only [certI2]; norm_num

/-- Validity proof for certificate `I₃`. -/
lemma certI3_valid : certI3.Valid := by
  refine regimeB_cert_valid_split certI3 ?_ ?_ ?_ ?_
  · dsimp only [certI3]; norm_num
  · dsimp only [certI3]
    refine ⟨by norm_num, Or.inr (by norm_num), ?_⟩
    norm_num
  · dsimp only [certI3]; norm_num
  · dsimp only [certI3]; norm_num

/-- Validity proof for certificate `I₄`. -/
lemma certI4_valid : certI4.Valid := by
  refine regimeB_cert_valid_split certI4 ?_ ?_ ?_ ?_
  · dsimp only [certI4]; norm_num
  · dsimp only [certI4]
    refine ⟨by norm_num, Or.inr (by norm_num), ?_⟩
    norm_num
  · dsimp only [certI4]; norm_num
  · dsimp only [certI4]; norm_num

/-- Validity proof for certificate `I₅`. -/
lemma certI5_valid : certI5.Valid := by
  refine regimeB_cert_valid_split certI5 ?_ ?_ ?_ ?_
  · dsimp only [certI5]; norm_num
  · dsimp only [certI5]
    refine ⟨by norm_num, Or.inl (by norm_num), ?_⟩
    norm_num
  · dsimp only [certI5]; norm_num
  · dsimp only [certI5]; norm_num

end HenonBasinCertData

end Papers.arxiv_2208_09092
