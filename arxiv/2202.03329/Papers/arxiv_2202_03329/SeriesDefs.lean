module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.Defs

/-!
# Analytic $q$-Series and Formal Power Series Preliminaries

This module formalizes in Lean under standard Lean axioms the complex $q$-hypergeometric generating
series for Ramanujan's third-order mock theta functions $\omega(q)$, $\nu(q)$, and $\phi(q)$,
their bivariate extensions, and the $\mathbb{Z}\llbracket X \rrbracket$ formal power series and
coefficientwise partial non-negativity relation $\succeq_S 0$.

## Main declarations

- **Analytic complex $q$-series**:
  - `mockThetaOmega`, `mockThetaNu`, `mockThetaPhi`: Ramanujan's third-order mock theta functions.
  - `aOmegaSeries`, `bOmegaSeries`, `aOmegaBivarSeries`, `bOmegaBivarSeries`,
    `aOmegaTwoBivarSeries`, `aOmegaTwoTildeBivarSeries`: univariate and bivariate $\omega$-series.
  - `aNuSeries`, `aNuTwoSeries`, `bNuSeries`, `aNuBivarSeries`, `aNuTwoBivarSeries`,
    `bNuBivarSeries`: univariate and bivariate $\nu$-series.
  - `bPhiBivarSeries`, `aPhiBivarSeries`, `dPhiBivarSeries`, `phiF1Series`, `phiF2Series`,
    `phiF3Series`: bivariate and auxiliary $\phi$-series.
- **Formal power series over $\mathbb{Z}$ and partial positivity $\succeq_S 0$**:
  - `SeriesNonnegExcept`, `SeriesNonneg`: coefficientwise positivity relations
    $G(q) \succeq_S 0$ and $G(q) \succeq 0$.
  - `oddDistinctProdPS`, `squaresSumPS`, `phiF2PS`, `phiF3PS`, `phiF1PS`, `evalComplexPS`:
    generating series $(-X; X^2)_\infty$, $\sum_{n \ge 1} X^{n^2}$, $F_2$, $F_3$, $F_1$, and
    complex evaluation.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.03329v1`):

- Section 1 (, lines 118--160): `mockThetaOmega`, `mockThetaNu`,
  `mockThetaPhi`.
- Section 3 (, lines 224--376): `aOmegaSeries`, `bOmegaSeries`,
  `aOmegaBivarSeries`, `bOmegaBivarSeries`, `aOmegaTwoBivarSeries`, `aOmegaTwoTildeBivarSeries`.
- Section 4 (, lines 378--549): `aNuSeries`, `aNuTwoSeries`, `bNuSeries`,
  `aNuBivarSeries`, `aNuTwoBivarSeries`, `bNuBivarSeries`.
- Section 5 (, lines 552--640): `bPhiBivarSeries`, `aPhiBivarSeries`,
  `dPhiBivarSeries`, `phiF1Series`, `phiF2Series`, `phiF3Series`, `SeriesNonnegExcept`,
  `SeriesNonneg`, `oddDistinctProdPS`, `squaresSumPS`, `phiF1PS`, `phiF2PS`, `phiF3PS`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2202_03329

/-! ### Analytic Complex $q$-Series -/

/-- Ramanujan's mock theta function
$\omega(q) := \sum_{k=0}^\infty \frac{q^{2k(k+1)}}{(q; q^2)_{k+1}^2}$ on $\mathbb{C}$. -/
noncomputable def mockThetaOmega (q : ℂ) : ℂ :=
  ∑' k : ℕ, q ^ (2 * k * (k + 1)) / (TauCeti.qPochhammer q (q ^ 2) (k + 1)) ^ 2

/-- Definitional unfolding of `mockThetaOmega`. -/
theorem mockThetaOmega_def (q : ℂ) :
    mockThetaOmega q =
      ∑' k : ℕ, q ^ (2 * k * (k + 1)) / (TauCeti.qPochhammer q (q ^ 2) (k + 1)) ^ 2 := by rfl

/-- Ramanujan's mock theta function
$\nu(q) := \sum_{k=0}^\infty \frac{q^{k(k+1)}}{(-q; q^2)_{k+1}}$ on $\mathbb{C}$. -/
noncomputable def mockThetaNu (q : ℂ) : ℂ :=
  ∑' k : ℕ, q ^ (k * (k + 1)) / TauCeti.qPochhammer (-q) (q ^ 2) (k + 1)

/-- Definitional unfolding of `mockThetaNu`. -/
theorem mockThetaNu_def (q : ℂ) :
    mockThetaNu q = ∑' k : ℕ, q ^ (k * (k + 1)) / TauCeti.qPochhammer (-q) (q ^ 2) (k + 1) := by rfl

/-- Ramanujan's mock theta function
$\phi(q) := \sum_{k=0}^\infty \frac{q^{k^2}}{(-q^2; q^2)_k}$ on $\mathbb{C}$. -/
noncomputable def mockThetaPhi (q : ℂ) : ℂ :=
  ∑' k : ℕ, q ^ (k ^ 2) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k

/-- Definitional unfolding of `mockThetaPhi`. -/
theorem mockThetaPhi_def (q : ℂ) :
    mockThetaPhi q = ∑' k : ℕ, q ^ (k ^ 2) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k := by rfl

/-- Generating series $A_\omega(q) := \sum_{k=1}^\infty \frac{q^k}{(q; q^2)_k}$ on $\mathbb{C}$. -/
noncomputable def aOmegaSeries (q : ℂ) : ℂ :=
  ∑' k : ℕ, q ^ (k + 1) / TauCeti.qPochhammer q (q ^ 2) (k + 1)

/-- Definitional unfolding of `aOmegaSeries`. -/
theorem aOmegaSeries_def (q : ℂ) :
    aOmegaSeries q = ∑' k : ℕ, q ^ (k + 1) / TauCeti.qPochhammer q (q ^ 2) (k + 1) := by rfl

/-- Generating series
$B_\omega(q) := \sum_{k=1}^\infty \frac{q^k}{(q^k; q)_{k+1} (q^{2k+2}; q^2)_\infty}$ on
$\mathbb{C}$. -/
noncomputable def bOmegaSeries (q : ℂ) : ℂ :=
  ∑' k : ℕ, q ^ (k + 1) /
    (TauCeti.qPochhammer (q ^ (k + 1)) q (k + 2) *
      TauCeti.qPochhammerInf (q ^ (2 * (k + 1) + 2)) (q ^ 2))

/-- Definitional unfolding of `bOmegaSeries`. -/
theorem bOmegaSeries_def (q : ℂ) :
    bOmegaSeries q = ∑' k : ℕ, q ^ (k + 1) /
      (TauCeti.qPochhammer (q ^ (k + 1)) q (k + 2) *
        TauCeti.qPochhammerInf (q ^ (2 * (k + 1) + 2)) (q ^ 2)) := by rfl

/-- Bivariate generating series
$A_\omega(z; q) := \sum_{k=1}^\infty \frac{z q^k}{(1 - z q)(z^2 q^3; q^2)_{k-1}}$ on
$\mathbb{C}$. -/
noncomputable def aOmegaBivarSeries (z q : ℂ) : ℂ :=
  ∑' k : ℕ, z * q ^ (k + 1) / ((1 - z * q) * TauCeti.qPochhammer (z ^ 2 * q ^ 3) (q ^ 2) k)

/-- Definitional unfolding of `aOmegaBivarSeries`. -/
theorem aOmegaBivarSeries_def (z q : ℂ) :
    aOmegaBivarSeries z q =
      ∑' k : ℕ, z * q ^ (k + 1) / ((1 - z * q) * TauCeti.qPochhammer (z ^ 2 * q ^ 3) (q ^ 2) k) :=
  by rfl

/-- Bivariate generating series
$B_\omega(z; q) := \sum_{k=1}^\infty \frac{z q^k}{(z q^k; q)_{k+1} (z q^{2k+2}; q^2)_\infty}$ on
$\mathbb{C}$. -/
noncomputable def bOmegaBivarSeries (z q : ℂ) : ℂ :=
  ∑' k : ℕ, z * q ^ (k + 1) /
    (TauCeti.qPochhammer (z * q ^ (k + 1)) q (k + 2) *
      TauCeti.qPochhammerInf (z * q ^ (2 * (k + 1) + 2)) (q ^ 2))

/-- Definitional unfolding of `bOmegaBivarSeries`. -/
theorem bOmegaBivarSeries_def (z q : ℂ) :
    bOmegaBivarSeries z q = ∑' k : ℕ, z * q ^ (k + 1) /
      (TauCeti.qPochhammer (z * q ^ (k + 1)) q (k + 2) *
        TauCeti.qPochhammerInf (z * q ^ (2 * (k + 1) + 2)) (q ^ 2)) := by rfl

/-- Bivariate row-generating series
$A_{\omega,2}(z; q) := \sum_{k=1}^\infty \frac{z q^k}{(z q; q^2)_k}$ on $\mathbb{C}$. -/
noncomputable def aOmegaTwoBivarSeries (z q : ℂ) : ℂ :=
  ∑' k : ℕ, z * q ^ (k + 1) / TauCeti.qPochhammer (z * q) (q ^ 2) (k + 1)

/-- Definitional unfolding of `aOmegaTwoBivarSeries`. -/
theorem aOmegaTwoBivarSeries_def (z q : ℂ) :
    aOmegaTwoBivarSeries z q =
      ∑' k : ℕ, z * q ^ (k + 1) / TauCeti.qPochhammer (z * q) (q ^ 2) (k + 1) := by rfl

/-- Bivariate column-generating series
$\widetilde{A}_{\omega,2}(z; q) := \sum_{k=1}^\infty \frac{z^k q^k}{(q; q^2)_k}$ on
$\mathbb{C}$. -/
noncomputable def aOmegaTwoTildeBivarSeries (z q : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ (k + 1) * q ^ (k + 1) / TauCeti.qPochhammer q (q ^ 2) (k + 1)

/-- Definitional unfolding of `aOmegaTwoTildeBivarSeries`. -/
theorem aOmegaTwoTildeBivarSeries_def (z q : ℂ) :
    aOmegaTwoTildeBivarSeries z q =
      ∑' k : ℕ, z ^ (k + 1) * q ^ (k + 1) / TauCeti.qPochhammer q (q ^ 2) (k + 1) := by rfl

@[simp]
theorem aOmegaBivarSeries_one (q : ℂ) : aOmegaBivarSeries 1 q = aOmegaSeries q := by
  rw [aOmegaBivarSeries_def, aOmegaSeries_def]
  refine tsum_congr fun k ↦ ?_
  have hden : (1 - 1 * q) * TauCeti.qPochhammer (1 ^ 2 * q ^ 3) (q ^ 2) k =
      TauCeti.qPochhammer q (q ^ 2) (k + 1) := by rw [TauCeti.qPochhammer_succ_left]; ring_nf
  rw [one_mul, hden]

@[simp]
theorem bOmegaBivarSeries_one (q : ℂ) : bOmegaBivarSeries 1 q = bOmegaSeries q := by
  simp [bOmegaBivarSeries_def, bOmegaSeries_def]

@[simp]
theorem aOmegaTwoBivarSeries_one (q : ℂ) : aOmegaTwoBivarSeries 1 q = aOmegaSeries q := by
  simp [aOmegaTwoBivarSeries_def, aOmegaSeries_def]

@[simp]
theorem aOmegaTwoTildeBivarSeries_one (q : ℂ) :
    aOmegaTwoTildeBivarSeries 1 q = aOmegaSeries q := by
  simp [aOmegaTwoTildeBivarSeries_def, aOmegaSeries_def]

/-- Generating series $A_\nu(q) := \nu(-q)$ on $\mathbb{C}$. -/
noncomputable def aNuSeries (q : ℂ) : ℂ := mockThetaNu (-q)

/-- Definitional unfolding of `aNuSeries`. -/
theorem aNuSeries_def (q : ℂ) : aNuSeries q = mockThetaNu (-q) := by rfl

/-- Explicit $q$-hypergeometric expansion
$A_\nu(q) = \sum_{k=0}^\infty \frac{q^{k(k+1)}}{(q; q^2)_{k+1}}$. -/
@[simp]
theorem aNuSeries_eq_tsum (q : ℂ) :
    aNuSeries q = ∑' k : ℕ, q ^ (k * (k + 1)) / TauCeti.qPochhammer q (q ^ 2) (k + 1) := by
  rw [aNuSeries_def, mockThetaNu_def]
  refine tsum_congr fun k ↦ ?_
  rw [(Nat.even_mul_succ_self k).neg_pow, neg_neg, neg_sq]

/-- Generating series $A_{\nu,2}(q) := \sum_{k=0}^\infty (-q; q^2)_k q^k$ on $\mathbb{C}$. -/
noncomputable def aNuTwoSeries (q : ℂ) : ℂ :=
  ∑' k : ℕ, TauCeti.qPochhammer (-q) (q ^ 2) k * q ^ k

/-- Definitional unfolding of `aNuTwoSeries`. -/
theorem aNuTwoSeries_def (q : ℂ) :
    aNuTwoSeries q = ∑' k : ℕ, TauCeti.qPochhammer (-q) (q ^ 2) k * q ^ k := by rfl

/-- Generating series
$B_\nu(q) := \sum_{k=0}^\infty q^k (-q^{k+1}; q)_k (-q^{2k+2}; q^2)_\infty$ on $\mathbb{C}$. -/
noncomputable def bNuSeries (q : ℂ) : ℂ :=
  ∑' k : ℕ, q ^ k * TauCeti.qPochhammer (-q ^ (k + 1)) q k *
    TauCeti.qPochhammerInf (-q ^ (2 * k + 2)) (q ^ 2)

/-- Definitional unfolding of `bNuSeries`. -/
theorem bNuSeries_def (q : ℂ) :
    bNuSeries q = ∑' k : ℕ, q ^ k * TauCeti.qPochhammer (-q ^ (k + 1)) q k *
      TauCeti.qPochhammerInf (-q ^ (2 * k + 2)) (q ^ 2) := by rfl

/-- Bivariate generating series
$A_\nu(z; q) := \sum_{k=0}^\infty \frac{z^k q^{k^2+k}}{(z q; q^2)_{k+1}}$ on $\mathbb{C}$. -/
noncomputable def aNuBivarSeries (z q : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k * q ^ (k ^ 2 + k) / TauCeti.qPochhammer (z * q) (q ^ 2) (k + 1)

/-- Definitional unfolding of `aNuBivarSeries`. -/
theorem aNuBivarSeries_def (z q : ℂ) :
    aNuBivarSeries z q =
      ∑' k : ℕ, z ^ k * q ^ (k ^ 2 + k) / TauCeti.qPochhammer (z * q) (q ^ 2) (k + 1) := by rfl

/-- Bivariate generating series
$A_{\nu,2}(z; q) := \sum_{k=0}^\infty (-z q; q^2)_k z q^k$ on $\mathbb{C}$. -/
noncomputable def aNuTwoBivarSeries (z q : ℂ) : ℂ :=
  ∑' k : ℕ, TauCeti.qPochhammer (-z * q) (q ^ 2) k * z * q ^ k

/-- Definitional unfolding of `aNuTwoBivarSeries`. -/
theorem aNuTwoBivarSeries_def (z q : ℂ) :
    aNuTwoBivarSeries z q = ∑' k : ℕ, TauCeti.qPochhammer (-z * q) (q ^ 2) k * z * q ^ k := by rfl

/-- Bivariate generating series
$B_\nu(z; q) := \sum_{k=0}^\infty z q^k (-z q^{k+1}; q)_k (-z q^{2k+2}; q^2)_\infty$ on
$\mathbb{C}$. -/
noncomputable def bNuBivarSeries (z q : ℂ) : ℂ :=
  ∑' k : ℕ, z * q ^ k * TauCeti.qPochhammer (-z * q ^ (k + 1)) q k *
    TauCeti.qPochhammerInf (-z * q ^ (2 * k + 2)) (q ^ 2)

/-- Definitional unfolding of `bNuBivarSeries`. -/
theorem bNuBivarSeries_def (z q : ℂ) :
    bNuBivarSeries z q = ∑' k : ℕ, z * q ^ k * TauCeti.qPochhammer (-z * q ^ (k + 1)) q k *
      TauCeti.qPochhammerInf (-z * q ^ (2 * k + 2)) (q ^ 2) := by rfl

@[simp]
theorem aNuBivarSeries_one (q : ℂ) : aNuBivarSeries 1 q = aNuSeries q := by
  rw [aNuBivarSeries_def, aNuSeries_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [one_pow, one_mul, one_mul, show k ^ 2 + k = k * (k + 1) by ring]

@[simp]
theorem aNuTwoBivarSeries_one (q : ℂ) : aNuTwoBivarSeries 1 q = aNuTwoSeries q := by
  simp [aNuTwoBivarSeries_def, aNuTwoSeries_def]

@[simp]
theorem bNuBivarSeries_one (q : ℂ) : bNuBivarSeries 1 q = bNuSeries q := by
  simp [bNuBivarSeries_def, bNuSeries_def]

/-- Bivariate generating series
$B_\phi(z; q) := 1 + \sum_{n=0}^\infty z^n q^{2n+1} (q; q^2)_n$ on $\mathbb{C}$. -/
noncomputable def bPhiBivarSeries (z q : ℂ) : ℂ :=
  1 + ∑' n : ℕ, z ^ n * q ^ (2 * n + 1) * TauCeti.qPochhammer q (q ^ 2) n

/-- Definitional unfolding of `bPhiBivarSeries`. -/
theorem bPhiBivarSeries_def (z q : ℂ) :
    bPhiBivarSeries z q =
      1 + ∑' n : ℕ, z ^ n * q ^ (2 * n + 1) * TauCeti.qPochhammer q (q ^ 2) n := by rfl

/-- Bivariate generating series
$A_\phi(z; q) := q \sum_{n=0}^\infty z q^n (-z q^{n+1}; q)_n (-z q^{2n+1}; q^2)_\infty$ on
$\mathbb{C}$. -/
noncomputable def aPhiBivarSeries (z q : ℂ) : ℂ :=
  q * ∑' n : ℕ, z * q ^ n * TauCeti.qPochhammer (-z * q ^ (n + 1)) q n *
    TauCeti.qPochhammerInf (-z * q ^ (2 * n + 1)) (q ^ 2)

/-- Definitional unfolding of `aPhiBivarSeries`. -/
theorem aPhiBivarSeries_def (z q : ℂ) :
    aPhiBivarSeries z q = q * ∑' n : ℕ, z * q ^ n * TauCeti.qPochhammer (-z * q ^ (n + 1)) q n *
      TauCeti.qPochhammerInf (-z * q ^ (2 * n + 1)) (q ^ 2) := by rfl

/-- Auxiliary bivariate infinite-product combination $D_\phi(z; q)$ on $\mathbb{C}$. -/
noncomputable def dPhiBivarSeries (z q : ℂ) : ℂ :=
  1 + z * TauCeti.qPochhammerInf (-z * q) (q ^ 2) *
    (-1 + TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (-q / z) (q ^ 2) / TauCeti.qPochhammerInf (-q ^ 2 / z) (q ^ 2))

/-- Definitional unfolding of `dPhiBivarSeries`. -/
theorem dPhiBivarSeries_def (z q : ℂ) :
    dPhiBivarSeries z q = 1 + z * TauCeti.qPochhammerInf (-z * q) (q ^ 2) *
      (-1 + TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (-q / z) (q ^ 2) /
          TauCeti.qPochhammerInf (-q ^ 2 / z) (q ^ 2)) := by rfl

/-- Auxiliary $q$-series $F_2(q) := (-q; q^2)_\infty \sum_{m=1}^\infty \frac{q^{2m-1}}{1+q^{2m-1}}$
on $\mathbb{C}$. -/
noncomputable def phiF2Series (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (-q) (q ^ 2) * ∑' m : ℕ, q ^ (2 * m + 1) / (1 + q ^ (2 * m + 1))

/-- Definitional unfolding of `phiF2Series`. -/
theorem phiF2Series_def (q : ℂ) :
    phiF2Series q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * ∑' m : ℕ, q ^ (2 * m + 1) / (1 + q ^ (2 * m + 1)) :=
  by rfl

/-- Auxiliary $q$-series $F_3(q) := (-q; q^2)_\infty \sum_{m=1}^\infty \frac{q^{2m}}{1+q^{2m}}$ on
$\mathbb{C}$. -/
noncomputable def phiF3Series (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (-q) (q ^ 2) * ∑' m : ℕ, q ^ (2 * m + 2) / (1 + q ^ (2 * m + 2))

/-- Definitional unfolding of `phiF3Series`. -/
theorem phiF3Series_def (q : ℂ) :
    phiF3Series q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * ∑' m : ℕ, q ^ (2 * m + 2) / (1 + q ^ (2 * m + 2)) :=
  by rfl

/-- Auxiliary $q$-series
$F_1(q) := F_3(q)\left(1 + 2 \sum_{n=1}^\infty q^{n^2}\right) +
2 (-q; q^2)_\infty \sum_{n=1}^\infty q^{n^2}$ on $\mathbb{C}$. -/
noncomputable def phiF1Series (q : ℂ) : ℂ :=
  phiF3Series q * (1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2)) +
    2 * TauCeti.qPochhammerInf (-q) (q ^ 2) * ∑' n : ℕ, q ^ ((n + 1) ^ 2)

/-- Definitional unfolding of `phiF1Series`. -/
theorem phiF1Series_def (q : ℂ) :
    phiF1Series q = phiF3Series q * (1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2)) +
      2 * TauCeti.qPochhammerInf (-q) (q ^ 2) * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by rfl

/-! ### Formal Power Series over $\mathbb{Z}$ and Partial Positivity $\succeq_S 0$ -/

/-- Partial coefficientwise non-negativity $G(q) \succeq_S 0$: every coefficient `coeff n G` with
`n ∉ S` is non-negative. -/
def SeriesNonnegExcept (S : Set ℕ) (G : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, n ∉ S → 0 ≤ PowerSeries.coeff n G

/-- Definitional unfolding of `SeriesNonnegExcept`. -/
theorem seriesNonnegExcept_def (S : Set ℕ) (G : PowerSeries ℤ) :
    SeriesNonnegExcept S G ↔ ∀ n : ℕ, n ∉ S → 0 ≤ PowerSeries.coeff n G := by rfl

@[simp, grind =]
theorem seriesNonnegExcept_iff {S : Set ℕ} {G : PowerSeries ℤ} :
    SeriesNonnegExcept S G ↔ ∀ n : ℕ, n ∉ S → 0 ≤ PowerSeries.coeff n G := by rfl

/-- Coefficientwise non-negativity $G(q) \succeq 0$ of `G : PowerSeries ℤ`. -/
def SeriesNonneg (G : PowerSeries ℤ) : Prop := ∀ n : ℕ, 0 ≤ PowerSeries.coeff n G

/-- Definitional unfolding of `SeriesNonneg`. -/
theorem seriesNonneg_def (G : PowerSeries ℤ) :
    SeriesNonneg G ↔ ∀ n : ℕ, 0 ≤ PowerSeries.coeff n G := by rfl

@[simp, grind =]
theorem seriesNonneg_iff {G : PowerSeries ℤ} :
    SeriesNonneg G ↔ ∀ n : ℕ, 0 ≤ PowerSeries.coeff n G := by rfl

/-- `SeriesNonneg G` is equivalent to `SeriesNonnegExcept ∅ G`. -/
theorem seriesNonneg_iff_seriesNonnegExcept_empty {G : PowerSeries ℤ} :
    SeriesNonneg G ↔ SeriesNonnegExcept ∅ G := by simp

/-- Non-negative series satisfy `SeriesNonnegExcept S` for any `S`. -/
theorem SeriesNonneg.seriesNonnegExcept {G : PowerSeries ℤ} (hG : SeriesNonneg G) (S : Set ℕ) :
    SeriesNonnegExcept S G := fun n _ ↦ hG n

/-- Monotonicity of `SeriesNonnegExcept` in the exceptional set `S`. -/
theorem SeriesNonnegExcept.mono {S T : Set ℕ} {G : PowerSeries ℤ} (hST : S ⊆ T)
    (hG : SeriesNonnegExcept S G) : SeriesNonnegExcept T G :=
  fun n hn ↦ hG n fun hs ↦ hn (hST hs)

/-- Closure of `SeriesNonneg` under addition. -/
theorem SeriesNonneg.add {F G : PowerSeries ℤ} (hF : SeriesNonneg F) (hG : SeriesNonneg G) :
    SeriesNonneg (F + G) := fun n ↦ by rw [map_add]; exact add_nonneg (hF n) (hG n)

/-- Closure of `SeriesNonnegExcept` under addition. -/
theorem SeriesNonnegExcept.add {S T : Set ℕ} {F G : PowerSeries ℤ}
    (hF : SeriesNonnegExcept S F) (hG : SeriesNonnegExcept T G) :
    SeriesNonnegExcept (S ∪ T) (F + G) := fun n hn ↦ by
  rw [Set.mem_union] at hn; push Not at hn; rw [map_add]; exact add_nonneg (hF n hn.1) (hG n hn.2)

/-- Closure of `SeriesNonneg` under multiplication. -/
theorem SeriesNonneg.mul {F G : PowerSeries ℤ} (hF : SeriesNonneg F) (hG : SeriesNonneg G) :
    SeriesNonneg (F * G) := fun n ↦ by
  rw [PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun ab _ ↦ mul_nonneg (hF ab.1) (hG ab.2)

/-- Closure of `SeriesNonneg` under convergent infinite sums in `PowerSeries.WithPiTopology`. -/
theorem SeriesNonneg.tsum {ι : Type*} {f : ι → PowerSeries ℤ} (hf : Summable f)
    (hpos : ∀ i, SeriesNonneg (f i)) : SeriesNonneg (∑' i, f i) := fun n ↦ by
  rw [hf.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℤ n)]
  exact tsum_nonneg fun i ↦ hpos i n

/-- Formal power series $(-X; X^2)_\infty = \prod_{m=0}^\infty (1 + X^{2m+1}) \in
\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def oddDistinctProdPS : PowerSeries ℤ :=
  ∏' m : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1))

/-- Definitional unfolding of `oddDistinctProdPS`. -/
theorem oddDistinctProdPS_def :
    oddDistinctProdPS = ∏' m : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1)) := by rfl

/-- Multipliability of `1 + X ^ (2 * m + 1)` in `PowerSeries ℤ`. -/
theorem multipliable_oddDistinctProdPS :
    Multipliable fun m : ℕ ↦ (1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * m + 1) := by
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n, ?_⟩
  intro m hm; rw [PowerSeries.order_X_pow]; norm_cast; omega

/-- `oddDistinctProdPS` is the generating series of `qOddCount n = |\mathcal{Q}_o(n)|`. -/
theorem hasProd_oddDistinctProdPS :
    HasProd (fun m : ℕ ↦ (1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * m + 1))
      (PowerSeries.mk fun n ↦ (qOddCount n : ℤ)) := by
  let f : ℕ → ℕ → ℤ := fun i c ↦ if Odd i ∧ c = 1 then 1 else 0
  let g : ℕ → PowerSeries ℤ := fun i ↦
    1 + ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))
  have hgen : HasProd g (Nat.Partition.genFun f) := Nat.Partition.hasProd_genFun f
  have hgen_eq : Nat.Partition.genFun f = PowerSeries.mk fun n ↦ (qOddCount n : ℤ) := by
    ext n
    rw [Nat.Partition.coeff_genFun, PowerSeries.coeff_mk, qOddCount_def, Finset.card_eq_sum_ones,
      Nat.cast_sum, distinctOddPartitions_def, Nat.Partition.distincts, Nat.Partition.odds,
      Nat.Partition.restricted, Finset.inter_comm]
    have hfilt : (Finset.univ.filter fun x : n.Partition ↦ ∀ i ∈ x.parts, ¬ Even i) ∩
        (Finset.univ.filter fun c : n.Partition ↦ c.parts.Nodup) =
        Finset.univ.filter fun p : n.Partition ↦ p.parts.Nodup ∧ ∀ i ∈ p.parts, Odd i := by
      ext p; simp [Nat.not_even_iff_odd, and_comm]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, f]
    by_cases hcond : p.parts.Nodup ∧ ∀ i ∈ p.parts, Odd i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Nat.cast_one]
      refine Finset.prod_eq_one fun a ha ↦ ?_
      have ha' := Multiset.mem_toFinset.mp ha
      have hcnt : p.parts.count a = 1 :=
        le_antisymm (Multiset.nodup_iff_count_le_one.mp hcond.1 a) (Multiset.count_pos.mpr ha')
      simp [hcond.2 a ha', hcnt]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      rw [not_and_or] at hcond
      rcases hcond with hnodup | hodd
      · rw [Multiset.nodup_iff_count_le_one] at hnodup; push Not at hnodup
        obtain ⟨a, ha⟩ := hnodup
        have hamem : a ∈ p.parts.toFinset :=
          Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega : 0 < p.parts.count a))
        exact Finset.prod_eq_zero hamem (by simp [show p.parts.count a ≠ 1 by omega])
      · push Not at hodd; obtain ⟨a, hamem, haeven⟩ := hodd
        exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hamem) (by simp [haeven])
  rw [hgen_eq] at hgen
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp at h; omega
  have hcompl : ∀ i ∉ Set.range (fun m : ℕ ↦ 2 * m), g i = 1 := fun i hi ↦ by
    rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact absurd ⟨m, by dsimp; omega⟩ hi
    · have hnotodd : ¬ Odd (2 * m + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨m + 1, by omega⟩
      have h0 : (∑' j : ℕ, f (2 * m + 1 + 1) (j + 1) •
          (PowerSeries.X : PowerSeries ℤ) ^ ((2 * m + 1 + 1) * (j + 1))) = 0 := by
        refine HasSum.tsum_eq ?_
        simp [f, hnotodd]
      change 1 + _ = 1; rw [h0, add_zero]
  have hcomp := (hinj.hasProd_iff hcompl).mpr hgen
  refine hcomp.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_def, g]
  rw [tsum_eq_single 0]
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp [f, hodd]
  · intro j hj
    simp [f, hj]

@[simp, grind =]
theorem coeff_oddDistinctProdPS (n : ℕ) :
    PowerSeries.coeff n oddDistinctProdPS = (qOddCount n : ℤ) := by
  rw [oddDistinctProdPS_def, hasProd_oddDistinctProdPS.tprod_eq, PowerSeries.coeff_mk]

/-- `oddDistinctProdPS` has non-negative coefficients. -/
theorem seriesNonneg_oddDistinctProdPS : SeriesNonneg oddDistinctProdPS :=
  fun n ↦ by rw [coeff_oddDistinctProdPS]; exact Nat.cast_nonneg _

/-- Formal power series $\sum_{n=1}^\infty X^{n^2} \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def squaresSumPS : PowerSeries ℤ :=
  ∑' n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((n + 1) ^ 2)

/-- Definitional unfolding of `squaresSumPS`. -/
theorem squaresSumPS_def :
    squaresSumPS = ∑' n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((n + 1) ^ 2) := by rfl

/-- Summability of `X ^ ((n + 1) ^ 2)` in `PowerSeries ℤ`. -/
theorem summable_squaresSumPS :
    Summable fun n : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ ((n + 1) ^ 2) := by
  apply PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k, ?_⟩
  intro n hn; rw [PowerSeries.order_X_pow]; norm_cast; nlinarith

/-- Coefficient formula for `squaresSumPS`. -/
theorem coeff_squaresSumPS (k : ℕ) :
    PowerSeries.coeff k squaresSumPS =
      (((Finset.Icc 1 k).filter fun m ↦ m ^ 2 = k).card : ℤ) := by
  rw [squaresSumPS_def, summable_squaresSumPS.map_tsum _
    (PowerSeries.WithPiTopology.continuous_coeff ℤ k)]
  have hfin : ∑' n : ℕ, PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℤ) ^ ((n + 1) ^ 2)) =
      ∑ n ∈ Finset.range k,
        PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℤ) ^ ((n + 1) ^ 2)) :=
    tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_range] at hn; rw [PowerSeries.coeff_X_pow, ite_eq_right_iff]; intro; nlinarith
  rw [hfin, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  have hbij : Finset.Icc 1 k = (Finset.range k).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun hm ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨n, hn, hm⟩ ↦ by omega⟩
  rw [hbij, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [PowerSeries.coeff_X_pow]
  by_cases hk : k = (n + 1) ^ 2
  · simp [hk]
  · simp [hk, Ne.symm hk]

@[simp]
theorem coeff_zero_squaresSumPS : PowerSeries.coeff 0 squaresSumPS = 0 := by
  simp [coeff_squaresSumPS]

/-- `squaresSumPS` has non-negative coefficients. -/
theorem seriesNonneg_squaresSumPS : SeriesNonneg squaresSumPS :=
  squaresSumPS_def ▸ SeriesNonneg.tsum summable_squaresSumPS fun _ _ ↦ by
    rw [PowerSeries.coeff_X_pow]; split_ifs <;> omega

/-- Cauchy-product formula for `G * squaresSumPS`. -/
theorem coeff_mul_squaresSumPS (G : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (G * squaresSumPS) =
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m ^ 2 ≤ n), PowerSeries.coeff (n - m ^ 2) G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i G * PowerSeries.coeff j squaresSumPS) n]
  have hsq_inj : Set.InjOn (fun m : ℕ ↦ n - m ^ 2)
      ((Finset.Icc 1 n).filter fun m ↦ m ^ 2 ≤ n) := fun a ha b hb heq ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
    dsimp at heq; have : a ^ 2 = b ^ 2 := by omega
    nlinarith
  symm
  refine Finset.sum_of_injOn (fun m ↦ n - m ^ 2) hsq_inj ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
  · intro i hi hnot
    simp only [Finset.mem_range] at hi
    have hemp : ((Finset.Icc 1 (n - i)).filter fun m ↦ m ^ 2 = n - i) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hm1, _⟩, heq⟩
      have hm_le : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
      exact hnot ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, by omega⟩), by dsimp; omega⟩
    rw [coeff_squaresSumPS, hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [show n - (n - m ^ 2) = m ^ 2 by omega, coeff_squaresSumPS]
    have hsing : ((Finset.Icc 1 (m ^ 2)).filter fun r ↦ r ^ 2 = m ^ 2) = {m} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      refine ⟨fun ⟨_, heq⟩ ↦ by nlinarith, ?_⟩
      rintro rfl
      exact ⟨⟨hm.1.1, Nat.le_self_pow two_ne_zero r⟩, rfl⟩
    rw [hsing, Finset.card_singleton, Nat.cast_one, mul_one]

/-- Formal power series counterpart of $F_2(q)$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def phiF2PS : PowerSeries ℤ :=
  oddDistinctProdPS *
    ∑' m : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1) *
      PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + 1)) 1

/-- Definitional unfolding of `phiF2PS`. -/
theorem phiF2PS_def :
    phiF2PS = oddDistinctProdPS *
      ∑' m : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1) *
        PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + 1)) 1 := by rfl

/-- Formal power series counterpart of $F_3(q)$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def phiF3PS : PowerSeries ℤ :=
  oddDistinctProdPS *
    ∑' m : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 2) *
      PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + 2)) 1

/-- Definitional unfolding of `phiF3PS`. -/
theorem phiF3PS_def :
    phiF3PS = oddDistinctProdPS *
      ∑' m : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 2) *
        PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + 2)) 1 := by rfl

/-- Formal power series counterpart of $F_1(q)$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def phiF1PS : PowerSeries ℤ :=
  phiF3PS * (1 + 2 * squaresSumPS) + 2 * oddDistinctProdPS * squaresSumPS

/-- Definitional unfolding of `phiF1PS`. -/
theorem phiF1PS_def :
    phiF1PS = phiF3PS * (1 + 2 * squaresSumPS) + 2 * oddDistinctProdPS * squaresSumPS := by rfl

/-- Summability of the geometric series summands in `phiF2PS` and `phiF3PS`. -/
theorem summable_X_pow_mul_invOfUnit (a b : ℕ) (ha : 1 ≤ a) :
    Summable fun m : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ (a * m + b) *
      PowerSeries.invOfUnit (1 + PowerSeries.X ^ (a * m + b)) 1 := by
  apply PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦ Filter.eventually_atTop.mpr ⟨k + 1, ?_⟩
  intro m hm
  refine lt_of_lt_of_le ?_ (PowerSeries.le_order_mul _ _)
  rw [PowerSeries.order_X_pow]; refine lt_of_lt_of_le ?_ le_self_add; norm_cast; nlinarith

/-- Punctured-product expansion
$F_2(X) = \sum_{m=0}^\infty X^{2m+1} \prod_{\ell \ne m} (1 + X^{2\ell+1})$. -/
theorem phiF2PS_eq_tsum_prod_ne :
    phiF2PS = ∑' m : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1) *
      ∏' ℓ : {ℓ : ℕ // ℓ ≠ m}, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * ℓ.1 + 1)) := by
  rw [phiF2PS_def]
  have hsum := summable_X_pow_mul_invOfUnit 2 1 (by omega)
  have hcont : Continuous (fun G : PowerSeries ℤ ↦ oddDistinctProdPS * G) :=
    continuous_const.mul continuous_id
  have hmul : oddDistinctProdPS *
      (∑' m : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1) *
        PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + 1)) 1) =
      ∑' m : ℕ, oddDistinctProdPS * ((PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1) *
        PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + 1)) 1) :=
    hsum.map_tsum (AddMonoidHom.mulLeft oddDistinctProdPS) hcont
  rw [hmul]
  refine tsum_congr fun m ↦ ?_
  dsimp [AddMonoidHom.mulLeft]
  have hsplit : oddDistinctProdPS =
      (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1)) *
        ∏' ℓ : {ℓ : ℕ // ℓ ≠ m}, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * ℓ.1 + 1)) := by
    let f : ℕ → PowerSeries ℤ := fun ℓ ↦ 1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * ℓ + 1)
    have hupd_eq : Function.update f m 1 =
        fun ℓ : ℕ ↦ 1 + if ℓ = m then 0 else (PowerSeries.X : PowerSeries ℤ) ^ (2 * ℓ + 1) := by
      ext ℓ; by_cases hℓ : ℓ = m <;> simp [f, hℓ]
    have hupd : Multipliable (Function.update f m 1) := by
      rw [hupd_eq]
      apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
      refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦
        Filter.eventually_atTop.mpr ⟨max k (m + 1), fun ℓ hℓ ↦ ?_⟩
      have hne : ℓ ≠ m := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), PowerSeries.order_X_pow]
      norm_cast; omega
    have h1 := Multipliable.tprod_eq_mul_tprod_ite' (f := f) m hupd
    have h2 : (∏' ℓ : {ℓ : ℕ // ℓ ≠ m}, f ℓ.1) = ∏' x : ℕ, if x = m then 1 else f x := by
      have hsub : (∏' ℓ : {ℓ : ℕ // ℓ ≠ m}, (if ℓ.1 = m then 1 else f ℓ.1)) =
          ∏' x : ℕ, if x = m then 1 else f x :=
        (@Subtype.val_injective ℕ (· ≠ m)).tprod_eq
          (f := fun x : ℕ ↦ if x = m then 1 else f x) fun x hx ↦
            ⟨⟨x, fun hxm ↦ Function.mem_mulSupport.mp hx
              (ite_eq_left_iff.mpr fun h ↦ absurd hxm h)⟩, rfl⟩
      refine (tprod_congr fun ℓ ↦ ?_).trans hsub
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h ℓ.2).symm
    rw [oddDistinctProdPS_def]
    exact h1.trans (congrArg (f m * ·) h2.symm)
  have hinv : (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1)) *
      PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + 1)) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  calc
    oddDistinctProdPS *
        ((PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1) *
          PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + 1)) 1)
      = ((1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1)) *
          PowerSeries.invOfUnit (1 + PowerSeries.X ^ (2 * m + 1)) 1) *
          ((PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1) *
            ∏' ℓ : {ℓ : ℕ // ℓ ≠ m}, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * ℓ.1 + 1))) := by
        rw [hsplit]; ring
    _ = (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 1) *
          ∏' ℓ : {ℓ : ℕ // ℓ ≠ m}, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * ℓ.1 + 1)) := by
        rw [hinv, one_mul]

/-- Evaluates `G : PowerSeries ℤ` analytically at `q : ℂ` via
$\sum_{n=0}^\infty (\mathrm{coeff}_n(G)) \, q^n$. -/
noncomputable def evalComplexPS (G : PowerSeries ℤ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff (R := ℤ) n G : ℤ) : ℂ) * q ^ n

/-- Definitional unfolding of `evalComplexPS`. -/
theorem evalComplexPS_def (G : PowerSeries ℤ) (q : ℂ) :
    evalComplexPS G q = ∑' n : ℕ, ((PowerSeries.coeff (R := ℤ) n G : ℤ) : ℂ) * q ^ n := by rfl

@[simp, grind =]
theorem evalComplexPS_apply (G : PowerSeries ℤ) (q : ℂ) :
    evalComplexPS G q = ∑' n : ℕ, ((PowerSeries.coeff (R := ℤ) n G : ℤ) : ℂ) * q ^ n := by rfl

end Papers.arxiv_2202_03329
