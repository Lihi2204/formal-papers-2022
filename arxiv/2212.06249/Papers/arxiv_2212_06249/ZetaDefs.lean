module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, "Zeta Functions for
   Tensor Codes", arXiv:2212.06249 (v1), https://arxiv.org/abs/2212.06249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2212_06249.Defs

/-!
# Univariate Tensor Zeta Functions, $q$-Bernstein Polynomials, and Bell Basis Definitions

This module formalizes the definitions of Sections 4–5 (`sec:zeta`, `sec:zetaR`) of
Giuseppe Cotardo, *Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under standard
Lean axioms:

* Equal-dimension coordinate sets `deltaSet`, `firstDeltaSet`, and active Delsarte dimension set
  `deltaDimSet`.
* Normalized tensor binomial moments `normBinomMoment` and univariate tensor zeta formal power
  series `tensorZeta`.
* Bivariate $q$-Bernstein polynomials `qBernsteinEval`, `qBernstein`, generating polynomials
  `varphiPoly`, and Ravagnani tensor zeta polynomials `zetaPolyCoeff`, `zetaPoly`.
* Universal $j$-TBMD basis invariants (`tbmdNormMoment`, `tbmdZeta`, `tbmdZetaCoeff`,
  `tbmdZetaPoly`, `tbmdWeightEnum`) and homogeneous ordinary Bell polynomials (`homogPartialBell`,
  `homogBell`, `betaCoeff`) built directly on `ordBellPoly`.

## Main declarations

* `Papers.arxiv_2212_06249.AnticodeZetaPred`
* `Papers.arxiv_2212_06249.normBinomMoment`
* `Papers.arxiv_2212_06249.tensorZeta`
* `Papers.arxiv_2212_06249.qBernstein`
* `Papers.arxiv_2212_06249.varphiPoly`
* `Papers.arxiv_2212_06249.zetaPoly`
* `Papers.arxiv_2212_06249.tbmdNormMoment`
* `Papers.arxiv_2212_06249.homogPartialBell`
* `Papers.arxiv_2212_06249.homogBell`
* `Papers.arxiv_2212_06249.betaCoeff`

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Sections 4–5:
  `not:delta`, `def:ba`, `thm:zetapol`, `not:binombeta`.

## Formalization notes

* In `not:binombeta` (`L1228–1236`), `tbmdNormMoment` uses the sharp floor fraction
  $\lfloor \frac{n_1}{n}(\rho - s) \rfloor$ (consistent with `cor:binomTBMD`), and `tbmdZeta`
  expands in powers of $(T^{n/n_1})^a$.
* In homogeneous ordinary partial Bell polynomials (`L1250–1255`), the combinatorial
  multinomial coefficient is $b! / (c_1! \cdots c_{a-b+1}!)$ with exponents $x_k^{c_k}$, matching
  `ordBellPoly`.
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators

/-! ### Normalized Binomial Moments and Tensor Zeta Function (`sec:zeta`, `sec:zetaR`) -/

/-- Equal-dimension coordinate set $\delta_i = \{s \in [r] : n_i = n_s\}$. -/
def deltaSet {r : ℕ} (dims : Fin r → ℕ) (i : Fin r) : Finset (Fin r) :=
  Finset.univ.filter fun s ↦ dims i = dims s

theorem deltaSet_def {r : ℕ} (dims : Fin r → ℕ) (i : Fin r) :
    deltaSet dims i = Finset.univ.filter fun s ↦ dims i = dims s := by rfl

@[simp]
theorem mem_deltaSet_iff {r : ℕ} {dims : Fin r → ℕ} {i s : Fin r} :
    s ∈ deltaSet dims i ↔ dims i = dims s := by
  simp [deltaSet]

/-- Equal-first-dimension coordinate set $\delta_1 = \{s \in [r] : n_1 = n_s\}$. -/
def firstDeltaSet {r : ℕ} (dims : Fin r → ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun s ↦ firstDim dims = dims s

theorem firstDeltaSet_def {r : ℕ} (dims : Fin r → ℕ) :
    firstDeltaSet dims = Finset.univ.filter fun s ↦ firstDim dims = dims s := by rfl

@[simp]
theorem mem_firstDeltaSet_iff {r : ℕ} {dims : Fin r → ℕ} {s : Fin r} :
    s ∈ firstDeltaSet dims ↔ firstDim dims = dims s := by
  simp [firstDeltaSet]

/-- Set $\Delta$ of active Delsarte factor dimensions (`not:delta`). -/
def deltaDimSet {r : ℕ} (dims : Fin r → ℕ) : Finset ℕ :=
  let maxCoords := Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s
  if 1 < maxCoords.card then
    Finset.univ.image dims
  else
    (Finset.univ.filter fun s : Fin r ↦ s.1 + 1 < r).image dims

theorem deltaDimSet_def {r : ℕ} (dims : Fin r → ℕ) :
    deltaDimSet dims =
      if 1 < (Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s).card then
        Finset.univ.image dims
      else
        (Finset.univ.filter fun s : Fin r ↦ s.1 + 1 < r).image dims := by rfl

/-- Support predicate $\mathcal{P}_{\mathcal{A}}$ for normalized binomial moments (`def:ba`). -/
def AnticodeZetaPred (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ} (dims : Fin r → ℕ)
    (kind : AnticodeKind) (C : TensorCode Fq dims) (j : ℕ) (a : ℤ) : Prop :=
  let tj : ℤ := (tensorWeight (anticodeFamily Fq dims kind) C j : ℤ)
  match kind with
  | .ps => True
  | .cl =>
    if a ≤ (totalDim dims : ℤ) then
      0 ≤ a ∧ (anticodesOfDim (closureAnticodes Fq dims) a.toNat).Nonempty
    else
      ∃ f : Fin r → ℕ, (∀ i : Fin r, dims i ≤ f i) ∧ (∏ i : Fin r, (f i : ℤ)) = a
  | .D => ∃ m ∈ deltaDimSet dims, (totalDim dims : ℤ) ∣ (a + tj) * (m : ℤ)
  | .R => (totalDim dims : ℤ) ∣ (a + tj) * (firstDim dims : ℤ)

@[simp]
theorem anticodeZetaPred_ps (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ} (dims : Fin r → ℕ)
    (C : TensorCode Fq dims) (j : ℕ) (a : ℤ) :
    AnticodeZetaPred Fq dims .ps C j a ↔ True := by rfl

@[simp]
theorem anticodeZetaPred_cl (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ} (dims : Fin r → ℕ)
    (C : TensorCode Fq dims) (j : ℕ) (a : ℤ) :
    AnticodeZetaPred Fq dims .cl C j a ↔
      if a ≤ (totalDim dims : ℤ) then
        0 ≤ a ∧ (anticodesOfDim (closureAnticodes Fq dims) a.toNat).Nonempty
      else
        ∃ f : Fin r → ℕ, (∀ i : Fin r, dims i ≤ f i) ∧ (∏ i : Fin r, (f i : ℤ)) = a := by rfl

@[simp]
theorem anticodeZetaPred_D (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ} (dims : Fin r → ℕ)
    (C : TensorCode Fq dims) (j : ℕ) (a : ℤ) :
    AnticodeZetaPred Fq dims .D C j a ↔
      ∃ m ∈ deltaDimSet dims,
        (totalDim dims : ℤ) ∣
          (a + (tensorWeight (delsarteAnticodes Fq dims) C j : ℤ)) * (m : ℤ) := by
  simp [AnticodeZetaPred]

@[simp]
theorem anticodeZetaPred_R (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ} (dims : Fin r → ℕ)
    (C : TensorCode Fq dims) (j : ℕ) (a : ℤ) :
    AnticodeZetaPred Fq dims .R C j a ↔
      (totalDim dims : ℤ) ∣
        (a + (tensorWeight (ravagnaniAnticodes Fq dims) C j : ℤ)) * (firstDim dims : ℤ) := by
  simp [AnticodeZetaPred]

/-- The $(a, j)$-th normalized tensor binomial moment $b_a^{(j)}(\mathcal{C})$ (`def:ba`). -/
noncomputable def normBinomMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (kind : AnticodeKind) (C : TensorCode Fq dims) (j : ℕ) (a : ℤ) : ℚ := by
  classical
  let A := anticodeFamily Fq dims kind
  let tj := tensorWeight A C j
  let s1p := dualTensorWeight A (dualCode C) 1
  let bound : ℤ := (totalDim dims : ℤ) - (tj : ℤ) - (s1p : ℤ)
  exact
    if a < 0 then 0
    else if a ≤ bound then
      binomMoment A C j (a.toNat + tj) /
        ((anticodesOfDim A (a.toNat + tj)).card : ℚ)
    else if AnticodeZetaPred Fq dims kind C j a then
      intQBinom (Fintype.card Fq : ℚ)
        ((Module.finrank Fq ↥C : ℤ) + a + (tj : ℤ) - (totalDim dims : ℤ)) (j : ℤ)
    else 0

theorem normBinomMoment_of_neg {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (kind : AnticodeKind) (C : TensorCode Fq dims) (j : ℕ)
    {a : ℤ} (ha : a < 0) :
    normBinomMoment kind C j a = 0 := by
  classical
  simp [normBinomMoment, ha]

theorem normBinomMoment_of_le {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (kind : AnticodeKind) (C : TensorCode Fq dims) (j : ℕ)
    {a : ℤ} (ha0 : 0 ≤ a)
    (hab : a ≤ (totalDim dims : ℤ) -
      (tensorWeight (anticodeFamily Fq dims kind) C j : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims kind) (dualCode C) 1 : ℤ)) :
    normBinomMoment kind C j a =
      binomMoment (anticodeFamily Fq dims kind) C j
        (a.toNat + tensorWeight (anticodeFamily Fq dims kind) C j) /
      ((anticodesOfDim (anticodeFamily Fq dims kind)
        (a.toNat + tensorWeight (anticodeFamily Fq dims kind) C j)).card : ℚ) := by
  classical
  have hnotneg : ¬a < 0 := not_lt.mpr ha0
  simp [normBinomMoment, hnotneg, hab]

theorem normBinomMoment_of_gt_of_pred {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (kind : AnticodeKind) (C : TensorCode Fq dims) (j : ℕ)
    {a : ℤ} (ha0 : 0 ≤ a)
    (hab : (totalDim dims : ℤ) -
      (tensorWeight (anticodeFamily Fq dims kind) C j : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims kind) (dualCode C) 1 : ℤ) < a)
    (hp : AnticodeZetaPred Fq dims kind C j a) :
    normBinomMoment kind C j a =
      intQBinom (Fintype.card Fq : ℚ)
        ((Module.finrank Fq ↥C : ℤ) + a +
          (tensorWeight (anticodeFamily Fq dims kind) C j : ℤ) - (totalDim dims : ℤ))
        (j : ℤ) := by
  classical
  have hnotneg : ¬a < 0 := not_lt.mpr ha0
  have hnotle : ¬a ≤ (totalDim dims : ℤ) -
      (tensorWeight (anticodeFamily Fq dims kind) C j : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims kind) (dualCode C) 1 : ℤ) := not_le.mpr hab
  simp [normBinomMoment, hnotneg, hnotle, hp]

theorem normBinomMoment_of_gt_of_not_pred {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (kind : AnticodeKind) (C : TensorCode Fq dims) (j : ℕ)
    {a : ℤ} (ha0 : 0 ≤ a)
    (hab : (totalDim dims : ℤ) -
      (tensorWeight (anticodeFamily Fq dims kind) C j : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims kind) (dualCode C) 1 : ℤ) < a)
    (hp : ¬AnticodeZetaPred Fq dims kind C j a) :
    normBinomMoment kind C j a = 0 := by
  classical
  have hnotneg : ¬a < 0 := not_lt.mpr ha0
  have hnotle : ¬a ≤ (totalDim dims : ℤ) -
      (tensorWeight (anticodeFamily Fq dims kind) C j : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims kind) (dualCode C) 1 : ℤ) := not_le.mpr hab
  simp [normBinomMoment, hnotneg, hnotle, hp]

/-- The $j$-th tensor zeta formal power series $Z_{\mathcal{C}}^{(j)}(T) = \sum_{a \ge 0}
b_a^{(j)}(\mathcal{C}) T^a \in \mathbb{Q}\llbracket T \rrbracket$. -/
noncomputable def tensorZeta {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (kind : AnticodeKind) (C : TensorCode Fq dims) (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun a : ℕ ↦ normBinomMoment kind C j (a : ℤ)

theorem tensorZeta_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (kind : AnticodeKind) (C : TensorCode Fq dims) (j : ℕ) :
    tensorZeta kind C j = PowerSeries.mk fun a : ℕ ↦ normBinomMoment kind C j (a : ℤ) := by rfl

@[simp]
theorem coeff_tensorZeta {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (kind : AnticodeKind) (C : TensorCode Fq dims) (j a : ℕ) :
    PowerSeries.coeff a (tensorZeta kind C j) = normBinomMoment kind C j (a : ℤ) := by
  simp [tensorZeta]

/-- Bivariate $(b, a)$-th $q$-Bernstein polynomial $\mathcal{B}_{b,a}(X, Y; q) =
\begin{bmatrix} b \\ a \end{bmatrix}_q Y^a \prod_{c=0}^{b-a-1} (X - q^c Y)$ evaluated on
general ring elements `X_val, Y_val`. -/
def qBernsteinEval {R : Type*} [CommRing R] (q : R) (b a : ℕ) (X_val Y_val : R) : R :=
  qBinom q b a * Y_val ^ a * ∏ c ∈ Finset.range (b - a), (X_val - q ^ c * Y_val)

theorem qBernsteinEval_def {R : Type*} [CommRing R] (q : R) (b a : ℕ) (X_val Y_val : R) :
    qBernsteinEval q b a X_val Y_val =
      qBinom q b a * Y_val ^ a * ∏ c ∈ Finset.range (b - a), (X_val - q ^ c * Y_val) := by rfl

/-- Bivariate $(b, a)$-th $q$-Bernstein polynomial $\mathcal{B}_{b,a}(X, Y; q) \in
\mathbb{Q}[X, Y]$. -/
noncomputable def qBernstein (q : ℚ) (b a : ℕ) : MvPolynomial (Fin 2) ℚ :=
  qBernsteinEval (MvPolynomial.C q) b a (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem qBernstein_def (q : ℚ) (b a : ℕ) :
    qBernstein q b a =
      qBernsteinEval (MvPolynomial.C q) b a (MvPolynomial.X 0) (MvPolynomial.X 1) := by rfl

/-- Generating polynomial $\varphi_a(X, Y, T) = \sum_{b=0}^a \mathcal{B}_{a,b}(X, Y; q) T^{a-b}$
evaluated on `X_val, Y_val` as a polynomial in $T$. -/
noncomputable def varphiPoly (q : ℚ) (a : ℕ) (X_val Y_val : MvPolynomial (Fin 2) ℚ) :
    Polynomial (MvPolynomial (Fin 2) ℚ) :=
  ∑ b ∈ Finset.range (a + 1),
    Polynomial.C (qBernsteinEval (MvPolynomial.C q) a b X_val Y_val) * Polynomial.X ^ (a - b)

theorem varphiPoly_def (q : ℚ) (a : ℕ) (X_val Y_val : MvPolynomial (Fin 2) ℚ) :
    varphiPoly q a X_val Y_val =
      ∑ b ∈ Finset.range (a + 1),
        Polynomial.C (qBernsteinEval (MvPolynomial.C q) a b X_val Y_val) *
          Polynomial.X ^ (a - b) := by rfl

/-- Degree-$a$ coefficient $p_a^{(\mathrm{R}, j)}(\mathcal{C})$ of the Ravagnani tensor zeta
polynomial (`thm:zetapol`). -/
noncomputable def zetaPolyCoeff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (j : ℕ) (a : ℤ) : ℚ :=
  let m := ravagnaniStep dims
  let Q : ℚ := (Fintype.card Fq : ℚ) ^ m
  ∑ s ∈ Finset.range (j + 2),
    (qBinom Q (j + 1) s : ℚ) * (-1 : ℚ) ^ s * Q ^ (s.choose 2) *
      normBinomMoment .R C j ((m : ℤ) * (a - (s : ℤ)))

theorem zetaPolyCoeff_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (j : ℕ) (a : ℤ) :
    zetaPolyCoeff C j a =
      ∑ s ∈ Finset.range (j + 2),
        (qBinom ((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) (j + 1) s : ℚ) *
          (-1 : ℚ) ^ s * ((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ (s.choose 2) *
          normBinomMoment .R C j ((ravagnaniStep dims : ℤ) * (a - (s : ℤ))) := by rfl

/-- Ravagnani $j$-th tensor zeta polynomial $P_{\mathcal{C}}^{(\mathrm{R}, j)}(T) \in
\mathbb{Q}[T]$. -/
noncomputable def zetaPoly {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (j : ℕ) : Polynomial ℚ :=
  let bound : ℕ :=
    ((firstDim dims : ℤ) + (j : ℤ) + 1 -
      ((ravagnaniWeight C j + ravagnaniWeight (dualCode C) 1) /
        ravagnaniStep dims : ℕ)).toNat
  ∑ a ∈ Finset.range (bound + 1), Polynomial.C (zetaPolyCoeff C j (a : ℤ)) * Polynomial.X ^ a

theorem zetaPoly_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (j : ℕ) :
    zetaPoly C j =
      ∑ a ∈ Finset.range (((firstDim dims : ℤ) + (j : ℤ) + 1 -
        ((ravagnaniWeight C j + ravagnaniWeight (dualCode C) 1) /
          ravagnaniStep dims : ℕ)).toNat + 1),
        Polynomial.C (zetaPolyCoeff C j (a : ℤ)) * Polynomial.X ^ a := by rfl

/-! ### Universal $j$-TBMD Zeta Basis and Homogeneous Ordinary Bell Polynomials (`not:binombeta`) -/

/-- Universal $s$-TBMD normalized Ravagnani binomial moment $b_{\rho, a}^{(\mathrm{R}, s)}$: zero
for $a < 0$ (matching `def:ba`), and $\begin{bmatrix} \rho + \frac{n}{n_1}(a - \lfloor
\frac{n_1}{n}(\rho - s)\rfloor) \\ s \end{bmatrix}_q$ for $a \ge 0$. -/
def tbmdNormMoment (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) (a : ℤ) : ℚ :=
  if a < 0 then 0
  else
    let m : ℤ := (ravagnaniStep dims : ℤ)
    intQBinom q ((ρ : ℤ) + m * (a - Int.ediv ((ρ : ℤ) - (s : ℤ)) m)) (s : ℤ)

theorem tbmdNormMoment_def (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) (a : ℤ) :
    tbmdNormMoment q dims ρ s a =
      if a < 0 then 0
      else
        intQBinom q ((ρ : ℤ) + (ravagnaniStep dims : ℤ) *
          (a - Int.ediv ((ρ : ℤ) - (s : ℤ)) (ravagnaniStep dims : ℤ))) (s : ℤ) := by rfl

@[simp]
theorem tbmdNormMoment_of_neg (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) {a : ℤ} (ha : a < 0) :
    tbmdNormMoment q dims ρ s a = 0 := by
  simp [tbmdNormMoment, ha]

theorem tbmdNormMoment_of_nonneg (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ)
    {a : ℤ} (ha : 0 ≤ a) :
    tbmdNormMoment q dims ρ s a =
      intQBinom q ((ρ : ℤ) + (ravagnaniStep dims : ℤ) *
        (a - Int.ediv ((ρ : ℤ) - (s : ℤ)) (ravagnaniStep dims : ℤ))) (s : ℤ) := by
  have hnot : ¬a < 0 := not_lt.mpr ha
  simp [tbmdNormMoment, hnot]

/-- Universal $s$-TBMD Ravagnani zeta series $Z_\rho^{(\mathrm{R}, s)}(T) = \sum_{a \ge 0}
b_{\rho, a}^{(\mathrm{R}, s)} (T^{n/n_1})^a$. -/
noncomputable def tbmdZeta (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) : PowerSeries ℚ :=
  let m := ravagnaniStep dims
  PowerSeries.mk fun k : ℕ ↦
    if m = 0 then tbmdNormMoment q dims ρ s (k : ℤ)
    else if m ∣ k then tbmdNormMoment q dims ρ s ((k / m : ℕ) : ℤ)
    else 0

theorem tbmdZeta_def (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) :
    tbmdZeta q dims ρ s =
      PowerSeries.mk fun k : ℕ ↦
        if ravagnaniStep dims = 0 then tbmdNormMoment q dims ρ s (k : ℤ)
        else if ravagnaniStep dims ∣ k then
          tbmdNormMoment q dims ρ s ((k / ravagnaniStep dims : ℕ) : ℤ)
        else 0 := by rfl

@[simp]
theorem coeff_tbmdZeta (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s k : ℕ) :
    PowerSeries.coeff k (tbmdZeta q dims ρ s) =
      if ravagnaniStep dims = 0 then tbmdNormMoment q dims ρ s (k : ℤ)
      else if ravagnaniStep dims ∣ k then
        tbmdNormMoment q dims ρ s ((k / ravagnaniStep dims : ℕ) : ℤ)
      else 0 := by
  simp [tbmdZeta]

/-- Universal $s$-TBMD Ravagnani zeta polynomial coefficient $p_{\rho, a}^{(\mathrm{R}, s)}$. -/
def tbmdZetaCoeff (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) (a : ℤ) : ℚ :=
  let m := ravagnaniStep dims
  let Q : ℚ := q ^ m
  ∑ p ∈ Finset.range (s + 2),
    (qBinom Q (s + 1) p : ℚ) * (-1 : ℚ) ^ p * Q ^ (p.choose 2) *
      tbmdNormMoment q dims ρ s (a - (p : ℤ))

theorem tbmdZetaCoeff_def (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) (a : ℤ) :
    tbmdZetaCoeff q dims ρ s a =
      ∑ p ∈ Finset.range (s + 2),
        (qBinom (q ^ ravagnaniStep dims) (s + 1) p : ℚ) * (-1 : ℚ) ^ p *
          (q ^ ravagnaniStep dims) ^ (p.choose 2) *
          tbmdNormMoment q dims ρ s (a - (p : ℤ)) := by rfl

/-- Universal $s$-TBMD Ravagnani zeta polynomial $P_\rho^{(\mathrm{R}, s)}(T) \in \mathbb{Q}[T]$. -/
noncomputable def tbmdZetaPoly (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) : Polynomial ℚ :=
  ∑ a ∈ Finset.range (s + 2),
    Polynomial.C (tbmdZetaCoeff q dims ρ s (a : ℤ)) * Polynomial.X ^ a

theorem tbmdZetaPoly_def (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) :
    tbmdZetaPoly q dims ρ s =
      ∑ a ∈ Finset.range (s + 2),
        Polynomial.C (tbmdZetaCoeff q dims ρ s (a : ℤ)) * Polynomial.X ^ a := by rfl

/-- Universal $s$-TBMD Ravagnani weight-enumerator basis element
$\mathcal{W}_{\rho, \ell}^{(\mathrm{R}, s)}(X, Y)$. -/
noncomputable def tbmdWeightEnum (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s ℓ : ℕ) :
    MvPolynomial (Fin 2) ℚ :=
  let n₁ := firstDim dims
  let m := ravagnaniStep dims
  ∑ a ∈ Finset.range (n₁ - ℓ + 1),
    MvPolynomial.C (tbmdNormMoment q dims ρ s (a : ℤ)) *
      qBernsteinEval (MvPolynomial.C q) n₁ (a + ℓ) (MvPolynomial.X 0 ^ m) (MvPolynomial.X 1 ^ m)

theorem tbmdWeightEnum_def (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s ℓ : ℕ) :
    tbmdWeightEnum q dims ρ s ℓ =
      ∑ a ∈ Finset.range (firstDim dims - ℓ + 1),
        MvPolynomial.C (tbmdNormMoment q dims ρ s (a : ℤ)) *
          qBernsteinEval (MvPolynomial.C q) (firstDim dims) (a + ℓ)
            (MvPolynomial.X 0 ^ ravagnaniStep dims) (MvPolynomial.X 1 ^ ravagnaniStep dims) := by
  rfl

/-- Homogeneous ordinary partial Bell polynomial $\mathcal{P}_{a, b}(x_0, x_1, \ldots) =
x_0^{a - b} \hat{B}_{a, b}(x_1, x_2, \ldots)$ built directly from `ordBellPoly`. -/
def homogPartialBell {R : Type*} [CommSemiring R] (a b : ℕ) (x : ℕ → R) : R :=
  x 0 ^ (a - b) * ordBellPoly a b x

theorem homogPartialBell_def {R : Type*} [CommSemiring R] (a b : ℕ) (x : ℕ → R) :
    homogPartialBell a b x = x 0 ^ (a - b) * ordBellPoly a b x := by rfl

@[simp]
theorem homogPartialBell_zero_zero {R : Type*} [CommSemiring R] (x : ℕ → R) :
    homogPartialBell 0 0 x = 1 := by
  simp [homogPartialBell]

/-- Homogeneous ordinary Bell polynomial $\mathcal{P}_a(x_0, \ldots, x_a) =
\sum_{b=0}^a \mathcal{P}_{a, b}(x_0, \ldots, x_{a-b+1})$. -/
def homogBell {R : Type*} [CommSemiring R] (a : ℕ) (x : ℕ → R) : R :=
  ∑ b ∈ Finset.range (a + 1), homogPartialBell a b x

theorem homogBell_def {R : Type*} [CommSemiring R] (a : ℕ) (x : ℕ → R) :
    homogBell a x = ∑ b ∈ Finset.range (a + 1), homogPartialBell a b x := by rfl

@[simp]
theorem homogBell_zero {R : Type*} [CommSemiring R] (x : ℕ → R) :
    homogBell 0 x = 1 := by
  simp [homogBell]

/-- Basis expansion coefficient $\beta_{\rho, a}^{(\mathrm{R}, j)}(\mathcal{C})$ in terms of
Ravagnani zeta-polynomial coefficients. -/
noncomputable def betaCoeff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (j ρ a : ℕ) : ℚ :=
  let q : ℚ := (Fintype.card Fq : ℚ)
  let pSeq : ℕ → ℚ := fun k ↦
    if k = 0 then tbmdZetaCoeff q dims ρ j 0 else -tbmdZetaCoeff q dims ρ j (k : ℤ)
  ∑ b ∈ Finset.range (a + 1),
    zetaPolyCoeff C j (b : ℤ) / (tbmdZetaCoeff q dims ρ j 0) ^ (a - b + 1) *
      homogBell (a - b) pSeq

theorem betaCoeff_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (j ρ a : ℕ) :
    betaCoeff C j ρ a =
      ∑ b ∈ Finset.range (a + 1),
        zetaPolyCoeff C j (b : ℤ) /
          (tbmdZetaCoeff (Fintype.card Fq : ℚ) dims ρ j 0) ^ (a - b + 1) *
          homogBell (a - b) (fun k ↦
            if k = 0 then tbmdZetaCoeff (Fintype.card Fq : ℚ) dims ρ j 0
            else -tbmdZetaCoeff (Fintype.card Fq : ℚ) dims ρ j (k : ℤ)) := by rfl

end Papers.arxiv_2212_06249
