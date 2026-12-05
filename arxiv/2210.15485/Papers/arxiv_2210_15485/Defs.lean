module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, Allan Stauffer, "A Double
   Chebyshev Series: Derivation And Evaluation", arXiv:2210.15485 (v1),
   https://arxiv.org/abs/2210.15485. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic
public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGamma
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.ComplexOrder
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Dougall

/-!
# Core Definitions for the Double Chebyshev Series Formalization

Core paper-specific definitions for `arXiv:2210.15485v1` (*A Double Chebyshev Series: Derivation
And Evaluation*, by Robert Reynolds and Allan Stauffer), built directly on canonical `Mathlib`,
`TauCeti`, and `PaperLib` special-function carriers (`Polynomial.Chebyshev.T ℂ`,
`Hypergeometric.bilateralPochhammer`, `Complex.incompleteGamma`, `Complex.expIntegralE`,
`Complex.incompleteGammaLog`, `Complex.lowerIncompleteGammaLog`, `Complex.tricomiIncompleteGamma`,
and `Complex.erf`/`Complex.erfc`).
-/

public section

noncomputable section

open Complex Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2210_15485

/-- Bivariate product of Chebyshev polynomials of the first kind,
`T_{n,p}(α, β) = T_n(α) T_p(β)` (`main.tex:105`). -/
def chebyshevDoubleProd (α β : ℂ) (n p : ℕ) : ℂ :=
  (Polynomial.Chebyshev.T ℂ n).eval α * (Polynomial.Chebyshev.T ℂ p).eval β

/-- Defining formula for `chebyshevDoubleProd`. -/
theorem chebyshevDoubleProd_def (α β : ℂ) (n p : ℕ) :
    chebyshevDoubleProd α β n p =
      (Polynomial.Chebyshev.T ℂ n).eval α * (Polynomial.Chebyshev.T ℂ p).eval β := by
  rfl

/-- Complex lower incomplete gamma function `γ(s, z) = Γ(s) z^s γ*(s, z)` (DLMF 8.2.3 & 8.5.1,
`main.tex:149,157`), defined via Tricomi's entire function `Complex.tricomiIncompleteGamma`. -/
def complexLowerGamma (s z : ℂ) : ℂ :=
  Complex.Gamma s * z ^ s * Complex.tricomiIncompleteGamma s z

/-- Defining formula for `complexLowerGamma`. -/
theorem complexLowerGamma_def (s z : ℂ) :
    complexLowerGamma s z = Complex.Gamma s * z ^ s * Complex.tricomiIncompleteGamma s z := by
  rfl

/-- General `(n, p)`-term of the double Chebyshev series in Theorem 5.1 (`main.tex:328`):
`T_n(α) T_p(β) / ((a π)^(n + p) (k)_{1 - n - p})` via `Hypergeometric.bilateralPochhammer`. -/
def chebyDoubleSeriesTerm (a k α β : ℂ) (p : ℕ × ℕ) : ℂ :=
  chebyshevDoubleProd α β p.1 p.2 /
    ((a * (Real.pi : ℂ)) ^ (p.1 + p.2) *
      Hypergeometric.bilateralPochhammer k (1 - ((p.1 + p.2 : ℕ) : ℤ)))

/-- Defining formula for `chebyDoubleSeriesTerm`. -/
theorem chebyDoubleSeriesTerm_def (a k α β : ℂ) (p : ℕ × ℕ) :
    chebyDoubleSeriesTerm a k α β p =
      chebyshevDoubleProd α β p.1 p.2 /
        ((a * (Real.pi : ℂ)) ^ (p.1 + p.2) *
          Hypergeometric.bilateralPochhammer k (1 - ((p.1 + p.2 : ℕ) : ℤ))) := by
  rfl

/-- Infinite double Chebyshev series `∑' (p : ℕ × ℕ), chebyDoubleSeriesTerm a k α β p`. -/
def chebyDoubleSeries (a k α β : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, chebyDoubleSeriesTerm a k α β p

/-- Defining formula for `chebyDoubleSeries`. -/
theorem chebyDoubleSeries_def (a k α β : ℂ) :
    chebyDoubleSeries a k α β = ∑' p : ℕ × ℕ, chebyDoubleSeriesTerm a k α β p := by
  rfl

/-- The 16-term incomplete-gamma closed form on the right-hand side of Theorem 5.1
(`eq:cheby`, `main.tex:330-365`) on `Complex.incompleteGamma`. -/
def chebyClosedForm (a k α β : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2); let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  let w1 : ℂ := α + I * sa; let w2 : ℂ := α - I * sa
  let w3 : ℂ := β + I * sb; let w4 : ℂ := β - I * sb; let ap : ℂ := a * (Real.pi : ℂ)
  (1 / (4 * I * k * (k + 1) * ap ^ k * sa * (α - β) * sb)) *
    (exp (ap * w2) * sb * incompleteGamma (k + 2) (ap * w2) * w2 ^ (-k - 2)
      - exp (ap * w2) * (k + 1) * α * sb * incompleteGamma (k + 1) (ap * w2) * w2 ^ (-k - 1)
      - exp (ap * w2) * (k + 1) * β * sb * incompleteGamma (k + 1) (ap * w2) * w2 ^ (-k - 1)
      + exp (ap * w2) * k * (k + 1) * α * β * sb * incompleteGamma k (ap * w2) * w2 ^ (-k)
      - exp (ap * w1) * k * (k + 1) * α * w1 ^ (-k) * β * sb * incompleteGamma k (ap * w1)
      - exp (ap * w4) * k * (k + 1) * α * sa * β * w4 ^ (-k) * incompleteGamma k (ap * w4)
      + exp (ap * w3) * k * (k + 1) * α * sa * β * w3 ^ (-k) * incompleteGamma k (ap * w3)
      + exp (ap * w1) * (k + 1) * α * w1 ^ (-k - 1) * sb * incompleteGamma (k + 1) (ap * w1)
      + exp (ap * w1) * (k + 1) * w1 ^ (-k - 1) * β * sb * incompleteGamma (k + 1) (ap * w1)
      + exp (ap * w4) * (k + 1) * sa * β * w4 ^ (-k - 1) * incompleteGamma (k + 1) (ap * w4)
      + exp (ap * w4) * (k + 1) * α * sa * w4 ^ (-k - 1) * incompleteGamma (k + 1) (ap * w4)
      - exp (ap * w3) * (k + 1) * sa * β * w3 ^ (-k - 1) * incompleteGamma (k + 1) (ap * w3)
      - exp (ap * w3) * (k + 1) * α * sa * w3 ^ (-k - 1) * incompleteGamma (k + 1) (ap * w3)
      - exp (ap * w1) * w1 ^ (-k - 2) * sb * incompleteGamma (k + 2) (ap * w1)
      - exp (ap * w4) * sa * w4 ^ (-k - 2) * incompleteGamma (k + 2) (ap * w4)
      + exp (ap * w3) * sa * w3 ^ (-k - 2) * incompleteGamma (k + 2) (ap * w3))

/-- Defining formula for `chebyClosedForm`. -/
theorem chebyClosedForm_def (a k α β : ℂ) :
    chebyClosedForm a k α β =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2); let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      let w1 : ℂ := α + I * sa; let w2 : ℂ := α - I * sa
      let w3 : ℂ := β + I * sb; let w4 : ℂ := β - I * sb; let ap : ℂ := a * (Real.pi : ℂ)
      (1 / (4 * I * k * (k + 1) * ap ^ k * sa * (α - β) * sb)) *
        (exp (ap * w2) * sb * incompleteGamma (k + 2) (ap * w2) * w2 ^ (-k - 2)
          - exp (ap * w2) * (k + 1) * α * sb * incompleteGamma (k + 1) (ap * w2) * w2 ^ (-k - 1)
          - exp (ap * w2) * (k + 1) * β * sb * incompleteGamma (k + 1) (ap * w2) * w2 ^ (-k - 1)
          + exp (ap * w2) * k * (k + 1) * α * β * sb * incompleteGamma k (ap * w2) * w2 ^ (-k)
          - exp (ap * w1) * k * (k + 1) * α * w1 ^ (-k) * β * sb * incompleteGamma k (ap * w1)
          - exp (ap * w4) * k * (k + 1) * α * sa * β * w4 ^ (-k) * incompleteGamma k (ap * w4)
          + exp (ap * w3) * k * (k + 1) * α * sa * β * w3 ^ (-k) * incompleteGamma k (ap * w3)
          + exp (ap * w1) * (k + 1) * α * w1 ^ (-k - 1) * sb * incompleteGamma (k + 1) (ap * w1)
          + exp (ap * w1) * (k + 1) * w1 ^ (-k - 1) * β * sb * incompleteGamma (k + 1) (ap * w1)
          + exp (ap * w4) * (k + 1) * sa * β * w4 ^ (-k - 1) * incompleteGamma (k + 1) (ap * w4)
          + exp (ap * w4) * (k + 1) * α * sa * w4 ^ (-k - 1) * incompleteGamma (k + 1) (ap * w4)
          - exp (ap * w3) * (k + 1) * sa * β * w3 ^ (-k - 1) * incompleteGamma (k + 1) (ap * w3)
          - exp (ap * w3) * (k + 1) * α * sa * w3 ^ (-k - 1) * incompleteGamma (k + 1) (ap * w3)
          - exp (ap * w1) * w1 ^ (-k - 2) * sb * incompleteGamma (k + 2) (ap * w1)
          - exp (ap * w4) * sa * w4 ^ (-k - 2) * incompleteGamma (k + 2) (ap * w4)
          + exp (ap * w3) * sa * w3 ^ (-k - 2) * incompleteGamma (k + 2) (ap * w3)) := by
  rfl

/-- Reduced 4-term representation of `chebyClosedForm` obtained via the upper incomplete gamma
recurrence at `w_j ∈ {α ± i (1 - α^2)^(1/2), β ± i (1 - β^2)^(1/2)}`. -/
def chebyClosedFormReduced (a k α β : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2); let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  let w1 : ℂ := α + I * sa; let w2 : ℂ := α - I * sa
  let w3 : ℂ := β + I * sb; let w4 : ℂ := β - I * sb; let ap : ℂ := a * (Real.pi : ℂ)
  1 / k + (1 / (4 * (α - β) * ap ^ k)) *
    (((1 - β * w1) / w1) * exp (ap * w1) * w1 ^ (-k) * incompleteGamma k (ap * w1)
      + ((1 - β * w2) / w2) * exp (ap * w2) * w2 ^ (-k) * incompleteGamma k (ap * w2)
      - ((1 - α * w3) / w3) * exp (ap * w3) * w3 ^ (-k) * incompleteGamma k (ap * w3)
      - ((1 - α * w4) / w4) * exp (ap * w4) * w4 ^ (-k) * incompleteGamma k (ap * w4))

/-- Defining formula for `chebyClosedFormReduced`. -/
theorem chebyClosedFormReduced_def (a k α β : ℂ) :
    chebyClosedFormReduced a k α β =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2); let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      let w1 : ℂ := α + I * sa; let w2 : ℂ := α - I * sa
      let w3 : ℂ := β + I * sb; let w4 : ℂ := β - I * sb; let ap : ℂ := a * (Real.pi : ℂ)
      1 / k + (1 / (4 * (α - β) * ap ^ k)) *
        (((1 - β * w1) / w1) * exp (ap * w1) * w1 ^ (-k) * incompleteGamma k (ap * w1)
          + ((1 - β * w2) / w2) * exp (ap * w2) * w2 ^ (-k) * incompleteGamma k (ap * w2)
          - ((1 - α * w3) / w3) * exp (ap * w3) * w3 ^ (-k) * incompleteGamma k (ap * w3)
          - ((1 - α * w4) / w4) * exp (ap * w4) * w4 ^ (-k) * incompleteGamma k (ap * w4)) := by
  rfl

/-- The 12-term incomplete-gamma trigonometric closed form on the right-hand side of
Proposition 5.3 (`eq:prod_cos`, `main.tex:385-409`) on `Complex.incompleteGamma`. -/
def prodCosClosedForm (a k α β : ℂ) : ℂ :=
  let ap : ℂ := a * (Real.pi : ℂ); let e_na : ℂ := exp (-I * α); let e_pa : ℂ := exp (I * α)
  let e_nb : ℂ := exp (-I * β); let e_pb : ℂ := exp (I * β); let cota : ℂ := cos α / sin α
  let cotb : ℂ := cos β / sin β; let csca : ℂ := 1 / sin α; let cscb : ℂ := 1 / sin β
  (1 / (4 * k * I * (1 + k) * ap ^ k * (cos α - cos β))) *
    (exp (a * e_na * (Real.pi : ℂ)) * e_na ^ (-k) * k * (1 + k) * cos β * cota *
        incompleteGamma k (a * e_na * (Real.pi : ℂ))
      - exp (a * e_pa * (Real.pi : ℂ)) * e_pa ^ (-k) * k * (1 + k) * cos β * cota *
          incompleteGamma k (a * e_pa * (Real.pi : ℂ))
      - k * (1 + k) * cos α * cotb *
          (exp (a * e_nb * (Real.pi : ℂ)) * e_pb ^ k *
              incompleteGamma k (a * e_nb * (Real.pi : ℂ))
            - exp (a * e_pb * (Real.pi : ℂ)) * e_nb ^ k *
                incompleteGamma k (a * e_pb * (Real.pi : ℂ)))
      - exp (a * e_na * (Real.pi : ℂ) + I * α) * e_na ^ (-k) * (1 + k) *
          (cos α + cos β) * csca * incompleteGamma (1 + k) (a * e_na * (Real.pi : ℂ))
      + exp (a * e_pa * (Real.pi : ℂ) - I * α) * e_pa ^ (-k) * (1 + k) *
          (cos α + cos β) * csca * incompleteGamma (1 + k) (a * e_pa * (Real.pi : ℂ))
      + exp (a * e_nb * (Real.pi : ℂ) + I * β) * e_pb ^ k * (1 + k) *
          (cos α + cos β) * cscb * incompleteGamma (1 + k) (a * e_nb * (Real.pi : ℂ))
      - exp (a * e_pb * (Real.pi : ℂ) - I * β) * e_nb ^ k * (1 + k) *
          (cos α + cos β) * cscb * incompleteGamma (1 + k) (a * e_pb * (Real.pi : ℂ))
      + exp (a * e_na * (Real.pi : ℂ) + 2 * I * α) * e_na ^ (-k) * csca *
          incompleteGamma (2 + k) (a * e_na * (Real.pi : ℂ))
      - exp (a * e_pa * (Real.pi : ℂ) - 2 * I * α) * e_pa ^ (-k) * csca *
          incompleteGamma (2 + k) (a * e_pa * (Real.pi : ℂ))
      - exp (a * e_nb * (Real.pi : ℂ) + 2 * I * β) * e_pb ^ k * cscb *
          incompleteGamma (2 + k) (a * e_nb * (Real.pi : ℂ))
      + exp (a * e_pb * (Real.pi : ℂ) - 2 * I * β) * e_nb ^ k * cscb *
          incompleteGamma (2 + k) (a * e_pb * (Real.pi : ℂ)))

/-- Defining formula for `prodCosClosedForm`. -/
theorem prodCosClosedForm_def (a k α β : ℂ) :
    prodCosClosedForm a k α β =
      let ap : ℂ := a * (Real.pi : ℂ); let e_na : ℂ := exp (-I * α); let e_pa : ℂ := exp (I * α)
      let e_nb : ℂ := exp (-I * β); let e_pb : ℂ := exp (I * β); let cota : ℂ := cos α / sin α
      let cotb : ℂ := cos β / sin β; let csca : ℂ := 1 / sin α; let cscb : ℂ := 1 / sin β
      (1 / (4 * k * I * (1 + k) * ap ^ k * (cos α - cos β))) *
        (exp (a * e_na * (Real.pi : ℂ)) * e_na ^ (-k) * k * (1 + k) * cos β * cota *
            incompleteGamma k (a * e_na * (Real.pi : ℂ))
          - exp (a * e_pa * (Real.pi : ℂ)) * e_pa ^ (-k) * k * (1 + k) * cos β * cota *
              incompleteGamma k (a * e_pa * (Real.pi : ℂ))
          - k * (1 + k) * cos α * cotb *
              (exp (a * e_nb * (Real.pi : ℂ)) * e_pb ^ k *
                  incompleteGamma k (a * e_nb * (Real.pi : ℂ))
                - exp (a * e_pb * (Real.pi : ℂ)) * e_nb ^ k *
                    incompleteGamma k (a * e_pb * (Real.pi : ℂ)))
          - exp (a * e_na * (Real.pi : ℂ) + I * α) * e_na ^ (-k) * (1 + k) *
              (cos α + cos β) * csca * incompleteGamma (1 + k) (a * e_na * (Real.pi : ℂ))
          + exp (a * e_pa * (Real.pi : ℂ) - I * α) * e_pa ^ (-k) * (1 + k) *
              (cos α + cos β) * csca * incompleteGamma (1 + k) (a * e_pa * (Real.pi : ℂ))
          + exp (a * e_nb * (Real.pi : ℂ) + I * β) * e_pb ^ k * (1 + k) *
              (cos α + cos β) * cscb * incompleteGamma (1 + k) (a * e_nb * (Real.pi : ℂ))
          - exp (a * e_pb * (Real.pi : ℂ) - I * β) * e_nb ^ k * (1 + k) *
              (cos α + cos β) * cscb * incompleteGamma (1 + k) (a * e_pb * (Real.pi : ℂ))
          + exp (a * e_na * (Real.pi : ℂ) + 2 * I * α) * e_na ^ (-k) * csca *
              incompleteGamma (2 + k) (a * e_na * (Real.pi : ℂ))
          - exp (a * e_pa * (Real.pi : ℂ) - 2 * I * α) * e_pa ^ (-k) * csca *
              incompleteGamma (2 + k) (a * e_pa * (Real.pi : ℂ))
          - exp (a * e_nb * (Real.pi : ℂ) + 2 * I * β) * e_pb ^ k * cscb *
              incompleteGamma (2 + k) (a * e_nb * (Real.pi : ℂ))
          + exp (a * e_pb * (Real.pi : ℂ) - 2 * I * β) * e_nb ^ k * cscb *
              incompleteGamma (2 + k) (a * e_pb * (Real.pi : ℂ))) := by
  rfl

end Papers.arxiv_2210_15485

end

end
