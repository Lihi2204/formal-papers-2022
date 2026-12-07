module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mrinmoy Datta, Trygve Johnsen, "Codes from symmetric
polynomials", arXiv:2201.01930 (v3), https://arxiv.org/abs/2201.01930. Original
paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2201_01930.BivariateZeros
public import Papers.arxiv_2201_01930.SymmetricCodes

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Bivariate Symmetric Polynomial Codes $\mathcal{C}_2$ and $\mathcal{C}'_2$

This module formalizes Section 5 (, lines 568–655) of Mrinmoy Datta and Trygve
Johnsen, *Codes from symmetric polynomials* (`arXiv:2201.01930v3`), giving the parameters,
generalized Hamming weight hierarchies, weight distributions, and higher weight spectra for the
bivariate symmetric polynomial evaluation codes $\mathcal{C}_2$ and $\mathcal{C}'_2$ (with extension
codes $(\mathcal{C}_2)^{(s)}$ and Corollary 5.5 formalized in
`Papers.arxiv_2201_01930.BivariateExtension`).

## Main declarations

* `Papers.arxiv_2201_01930.card_distinguishedPoint_two`,
  `Papers.arxiv_2201_01930.finrank_symmCode_two`,
  `Papers.arxiv_2201_01930.hammingMinDist_symmCode_two`,
  `Papers.arxiv_2201_01930.generalizedHammingWeights_symmCode_two`: parameters
  $[q(q - 1), 3, (q - 1)(q - 2)]$ and generalized Hamming weights
  $(d_1, d_2, d_3) = ((q - 1)(q - 2), q(q - 1) - 2, q(q - 1))$ of $\mathcal{C}_2$ for $q \ge 3$
  (and analogous specializations for the reduced code $\mathcal{C}'_2$).
* `Papers.arxiv_2201_01930.bivariateWeightCount`,
  `Papers.arxiv_2201_01930.bivariateSubcodeWeightCount`: the weight distribution $A_w$ and higher
  weight distribution $A_w^{(r)}$ of $\mathcal{C}_2$ (Definition 5.1).
* `Papers.arxiv_2201_01930.bivariateWeightCount_eq_bivariateZeroCount`: bridge identity
  $A_w = \mathrm{bivariateZeroCount}\ F\ (q(q - 1) - w)$ for $0 \le w \le q(q - 1)$ and $q \ge 3$.
* `Papers.arxiv_2201_01930.bivariateWeightCount_odd`,
  `Papers.arxiv_2201_01930.bivariateWeightCount_card_three`: weight distribution of
  $\mathcal{C}_2$ in odd characteristic for $q \ge 5$ (Proposition 5.2) and $q = 3$.
* `Papers.arxiv_2201_01930.bivariateWeightCount_even`,
  `Papers.arxiv_2201_01930.even_hammingWeight_of_mem_symmCode_two`,
  `Papers.arxiv_2201_01930.bivariateWeightCount_card_mul_pred_sub_one_eq_zero`,
  `Papers.arxiv_2201_01930.counterexample_evencase_weight_sub_one`: weight distribution of
  $\mathcal{C}_2$ in characteristic $2$ for $q \ge 4$ (Proposition 5.3) and resolution of the
  typographical slip $w = q(q - 1) - 1$ vs. $w = q(q - 1) - q$.
* `Papers.arxiv_2201_01930.bivariateSubcodeWeightCount_zero`,
  `Papers.arxiv_2201_01930.bivariateSubcodeWeightCount_one`,
  `Papers.arxiv_2201_01930.bivariateSubcodeWeightCount_two`,
  `Papers.arxiv_2201_01930.bivariateSubcodeWeightCount_three`,
  `Papers.arxiv_2201_01930.bivariateSubcodeWeightCount_eq`: higher weight distribution
  $A_w^{(i)}$ of $\mathcal{C}_2$ (Proposition 5.4).

## Source correspondence

* `main.tex`, Section 5 (, lines 568–655):
  - Parameters $[n, k, d]$ and GHW triple $(d_1, d_2, d_3)$ of $\mathcal{C}_2$ and $\mathcal{C}'_2$
    (lines 570–574): `card_distinguishedPoint_two`, `finrank_symmCode_two`,
    `hammingMinDist_symmCode_two`, `generalizedHammingWeight_symmCode_two_one`,
    `generalizedHammingWeight_symmCode_two_two`, `generalizedHammingWeight_symmCode_two_three`,
    `generalizedHammingWeights_symmCode_two`, `card_orbitPoint_two`, `finrank_reducedSymmCode_two`,
    `hammingMinDist_reducedSymmCode_two`, `generalizedHammingWeight_reducedSymmCode_two_one`,
    `generalizedHammingWeight_reducedSymmCode_two_two`,
    `generalizedHammingWeight_reducedSymmCode_two_three`,
    `generalizedHammingWeights_reducedSymmCode_two`.
  - Definition 5.1 and zero-count relation (lines 577–585): `bivariateWeightCount`,
    `bivariateSubcodeWeightCount`, `bivariateWeightCount_eq_bivariateZeroCount`,
    `bivariateWeightCount_eq_zero_of_gt`.
  - Proposition 5.2 (, lines 587–604) and $q = 3$ remark (line 610):
    `bivariateWeightCount_odd`, `bivariateWeightCount_card_three`.
  - Proposition 5.3 (, lines 615–628): `bivariateWeightCount_even`,
    `even_hammingWeight_of_mem_symmCode_two`,
    `bivariateWeightCount_card_mul_pred_sub_one_eq_zero`,
    `counterexample_evencase_weight_sub_one`.
  - Proposition 5.4 (lines 632–655): `bivariateSubcodeWeightCount_zero`,
    `bivariateSubcodeWeightCount_one`, `bivariateSubcodeWeightCount_two`,
    `bivariateSubcodeWeightCount_three`, `bivariateSubcodeWeightCount_eq`.

## Formalization Notes

* In Proposition 5.3 (, line 623 of `main.tex`), the fourth branch states
  $A_w = (q - 1)^2$ for "$w = q(q - 1) - 1$". This is a typographical slip for
  $w = q(q - 1) - q$: by Theorem 2.6 and Table 2, the
  $(q - 1)^2$ inhomogeneous linear polynomials $a_0 + a_1(x_1 + x_2)$ with $a_0 a_1 \neq 0$ and
  $a_2 = 0$ have $|Z_{\mathbb{F}_q, D}(f)| = q$ distinguished zeros and therefore Hamming weight
  $q(q - 1) - q$ (`bivariateWeightCount_even`). Moreover, every codeword in $\mathcal{C}_2$ has
  even Hamming weight (`even_hammingWeight_of_mem_symmCode_two`), whereas $q(q - 1) - 1$ is odd
  for all $q \ge 2$, so $A_{q(q - 1) - 1} = 0$
  (`bivariateWeightCount_card_mul_pred_sub_one_eq_zero`,
  `counterexample_evencase_weight_sub_one`).
-/

@[expose] public section

namespace Papers.arxiv_2201_01930

/-! ### 1. Basic parameters and GHWs of $\mathcal{C}_2$ and $\mathcal{C}'_2$ -/

/-- The arrangement count $\mathcal{P}(n, 2)$ equals $n(n - 1)$. -/
theorem arrangements_two (n : ℕ) : arrangements n 2 = n * (n - 1) := by
  cases n with
  | zero => rfl
  | succ m => rw [arrangements_succ, arrangements_one, Nat.add_sub_cancel]

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h := arrangements_eq_choose_mul_factorial n 2
  rw [arrangements_two, show (2 : ℕ).factorial = 2 from rfl, mul_comm (n.choose 2) 2] at h
  exact h.symm

/-- The number of distinguished points in $\mathbb{A}_D(F)^2$ over a finite type $F$ is
$|F|(|F| - 1)$. -/
theorem card_distinguishedPoint_two (F : Type*) [Fintype F] :
    Fintype.card (DistinguishedPoint F 2) = Fintype.card F * (Fintype.card F - 1) := by
  rw [card_distinguishedPoint, arrangements_two]

/-- When $3 \le |F|$, the dimension of $\mathcal{C}_2$ over $F$ is $3$. -/
theorem finrank_symmCode_two {F : Type*} [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F) :
    Module.finrank F (symmCode F 2) = 3 :=
  finrank_symmCode (by decide) (by omega)

/-- When $3 \le |F|$, the minimum Hamming distance of $\mathcal{C}_2$ is $(|F| - 1)(|F| - 2)$. -/
theorem hammingMinDist_symmCode_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 3 ≤ Fintype.card F) :
    (symmCode F 2 : Set (DistinguishedPoint F 2 → F)).hammingMinDist =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
  rw [hammingMinDist_symmCode (by decide) (by omega), show (2 : ℕ) - 1 = 1 from rfl,
    arrangements_one, mul_comm]

/-- When $3 \le |F|$, the first generalized Hamming weight $d_1(\mathcal{C}_2)$ is
$(|F| - 1)(|F| - 2)$. -/
theorem generalizedHammingWeight_symmCode_two_one {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (symmCode F 2) 1 =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
  classical
  rw [TauCeti.generalizedHammingWeight_one_eq_hammingMinDist
    (symmCode_ne_bot (by decide) (by omega)), hammingMinDist_symmCode_two hq]

/-- When $3 \le |F|$, the second generalized Hamming weight $d_2(\mathcal{C}_2)$ is
$|F|(|F| - 1) - 2$. -/
theorem generalizedHammingWeight_symmCode_two_two {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (symmCode F 2) 2 =
      Fintype.card F * (Fintype.card F - 1) - 2 := by
  rw [generalizedHammingWeight_symmCode_self (by decide) (by omega),
    show (2 : ℕ).factorial = 2 from rfl, Nat.mul_sub, two_mul_choose_two, mul_one]

/-- When $3 \le |F|$, the third generalized Hamming weight $d_3(\mathcal{C}_2)$ is
$|F|(|F| - 1)$. -/
theorem generalizedHammingWeight_symmCode_two_three {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (symmCode F 2) 3 =
      Fintype.card F * (Fintype.card F - 1) := by
  rw [generalizedHammingWeight_symmCode_succ (by decide) (by omega),
    show (2 : ℕ).factorial = 2 from rfl, two_mul_choose_two]

/-- When $3 \le |F|$, the generalized Hamming weight triple $(d_1, d_2, d_3)$ of $\mathcal{C}_2$ is
$((|F| - 1)(|F| - 2),\ |F|(|F| - 1) - 2,\ |F|(|F| - 1))$. -/
theorem generalizedHammingWeights_symmCode_two {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) :
    (TauCeti.generalizedHammingWeight (symmCode F 2) 1,
     TauCeti.generalizedHammingWeight (symmCode F 2) 2,
     TauCeti.generalizedHammingWeight (symmCode F 2) 3) =
      ((Fintype.card F - 1) * (Fintype.card F - 2),
       Fintype.card F * (Fintype.card F - 1) - 2,
       Fintype.card F * (Fintype.card F - 1)) := by
  rw [generalizedHammingWeight_symmCode_two_one hq,
    generalizedHammingWeight_symmCode_two_two hq,
    generalizedHammingWeight_symmCode_two_three hq]

/-- The number of $S_2$-orbits of distinguished points in $\mathbb{A}_D(F)^2$ is
$|F|(|F| - 1) / 2$. -/
theorem card_orbitPoint_two (F : Type*) [Fintype F] :
    Fintype.card (OrbitPoint F 2) = Fintype.card F * (Fintype.card F - 1) / 2 := by
  rw [card_orbitPoint, Nat.choose_two_right]

/-- When $3 \le |F|$, the dimension of the reduced bivariate code $\mathcal{C}'_2$ over $F$ is
$3$. -/
theorem finrank_reducedSymmCode_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 3 ≤ Fintype.card F) :
    Module.finrank F (reducedSymmCode F 2) = 3 :=
  finrank_reducedSymmCode (by decide) (by omega)

/-- When $3 \le |F|$, the minimum Hamming distance of the reduced bivariate code $\mathcal{C}'_2$
is $(|F| - 1)(|F| - 2) / 2$. -/
theorem hammingMinDist_reducedSymmCode_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 3 ≤ Fintype.card F) :
    (reducedSymmCode F 2 : Set (OrbitPoint F 2 → F)).hammingMinDist =
      (Fintype.card F - 1) * (Fintype.card F - 2) / 2 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  have h1 := generalizedHammingWeight_symmCode_eq_factorial_mul (F := F) 2 1
  rw [generalizedHammingWeight_symmCode_two_one hq,
    TauCeti.generalizedHammingWeight_one_eq_hammingMinDist
      (reducedSymmCode_ne_bot (by decide) (by omega)),
    show (2 : ℕ).factorial = 2 from rfl] at h1
  rw [← h1]
  have h2 := two_mul_choose_two (Fintype.card F - 1)
  have hsub : Fintype.card F - 1 - 1 = Fintype.card F - 2 := by omega
  rw [hsub] at h2
  rw [← h2, Nat.mul_div_cancel_left _ (by decide)]

/-- When $3 \le |F|$, the first generalized Hamming weight $d_1(\mathcal{C}'_2)$ is
$(|F| - 1)(|F| - 2) / 2$. -/
theorem generalizedHammingWeight_reducedSymmCode_two_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 3 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (reducedSymmCode F 2) 1 =
      (Fintype.card F - 1) * (Fintype.card F - 2) / 2 := by
  rw [TauCeti.generalizedHammingWeight_one_eq_hammingMinDist
    (reducedSymmCode_ne_bot (by decide) (by omega)), hammingMinDist_reducedSymmCode_two hq]

/-- When $3 \le |F|$, the second generalized Hamming weight $d_2(\mathcal{C}'_2)$ is
$|F|(|F| - 1) / 2 - 1$. -/
theorem generalizedHammingWeight_reducedSymmCode_two_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 3 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (reducedSymmCode F 2) 2 =
      Fintype.card F * (Fintype.card F - 1) / 2 - 1 := by
  rw [generalizedHammingWeight_reducedSymmCode_self (by decide) (by omega), Nat.choose_two_right]

/-- When $3 \le |F|$, the third generalized Hamming weight $d_3(\mathcal{C}'_2)$ is
$|F|(|F| - 1) / 2$. -/
theorem generalizedHammingWeight_reducedSymmCode_two_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 3 ≤ Fintype.card F) :
    TauCeti.generalizedHammingWeight (reducedSymmCode F 2) 3 =
      Fintype.card F * (Fintype.card F - 1) / 2 := by
  rw [generalizedHammingWeight_reducedSymmCode_succ (by decide) (by omega), Nat.choose_two_right]

/-- When $3 \le |F|$, the generalized Hamming weight triple $(d_1, d_2, d_3)$ of the reduced
bivariate code $\mathcal{C}'_2$ is
$((|F| - 1)(|F| - 2) / 2,\ |F|(|F| - 1) / 2 - 1,\ |F|(|F| - 1) / 2)$. -/
theorem generalizedHammingWeights_reducedSymmCode_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 3 ≤ Fintype.card F) :
    (TauCeti.generalizedHammingWeight (reducedSymmCode F 2) 1,
     TauCeti.generalizedHammingWeight (reducedSymmCode F 2) 2,
     TauCeti.generalizedHammingWeight (reducedSymmCode F 2) 3) =
      ((Fintype.card F - 1) * (Fintype.card F - 2) / 2,
       Fintype.card F * (Fintype.card F - 1) / 2 - 1,
       Fintype.card F * (Fintype.card F - 1) / 2) := by
  rw [generalizedHammingWeight_reducedSymmCode_two_one hq,
    generalizedHammingWeight_reducedSymmCode_two_two hq,
    generalizedHammingWeight_reducedSymmCode_two_three hq]

/-! ### 2. Definition 5.1: Weight distribution $A_w$ and higher weight distribution $A_w^{(r)}$ -/

/-- The number $A_w$ of codewords of $\mathcal{C}_2$ over a finite field $F$ having Hamming weight
$w$. -/
noncomputable def bivariateWeightCount (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (w : ℕ) : ℕ :=
  (Finset.univ.filter fun c : symmCode F 2 ↦ hammingNorm c.1 = w).card

/-- Definitional unfolding of `bivariateWeightCount`. -/
theorem bivariateWeightCount_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (w : ℕ) :
    bivariateWeightCount F w =
      (Finset.univ.filter fun c : symmCode F 2 ↦ hammingNorm c.1 = w).card :=
  rfl

/-- The number $A_w^{(r)}$ of $r$-dimensional subcodes of $\mathcal{C}_2$ over a field $F$
having support weight $w$. -/
noncomputable def bivariateSubcodeWeightCount (F : Type*) [Field F]
    (r w : ℕ) : ℕ :=
  Set.ncard
    {W : TauCeti.LinearCode F (DistinguishedPoint F 2) |
      W ≤ symmCode F 2 ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w}

/-- Definitional unfolding of `bivariateSubcodeWeightCount`. -/
theorem bivariateSubcodeWeightCount_def (F : Type*) [Field F]
    (r w : ℕ) :
    bivariateSubcodeWeightCount F r w =
      Set.ncard
        {W : TauCeti.LinearCode F (DistinguishedPoint F 2) |
          W ≤ symmCode F 2 ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w} :=
  rfl

/-- Every polynomial $f \in k[x_1, x_2]$ over a finite field $F$ has at most $|F|(|F| - 1)$
distinguished zeros in $\mathbb{A}^2(F)$. -/
theorem card_fieldDistinguishedZeros_bivariate_le {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] (f : MvPolynomial (Fin 2) F) :
    (fieldDistinguishedZeros f).card ≤ Fintype.card F * (Fintype.card F - 1) := by
  have hle : (fieldDistinguishedZeros f).card ≤
      (gridDistinguishedPoints (Finset.univ : Finset F) 2).card :=
    Finset.card_filter_le _ _
  rwa [card_gridDistinguishedPoints, Finset.card_univ, arrangements_two] at hle

/-- Every codeword $c \in \mathcal{C}_2$ has Hamming weight at most $|F|(|F| - 1)$. -/
theorem hammingWeight_le_card_mul_pred_of_mem_symmCode_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {c : DistinguishedPoint F 2 → F} (hc : c ∈ symmCode F 2) :
    hammingNorm c ≤ Fintype.card F * (Fintype.card F - 1) := by
  rcases mem_symmCode.mp hc with ⟨f, rfl⟩
  rw [hammingWeight_evalDistinguished, arrangements_two]
  exact Nat.sub_le _ _

/-- When $w > |F|(|F| - 1)$, there are no codewords in $\mathcal{C}_2$ of Hamming weight $w$. -/
theorem bivariateWeightCount_eq_zero_of_gt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {w : ℕ} (hw : Fintype.card F * (Fintype.card F - 1) < w) :
    bivariateWeightCount F w = 0 := by
  rw [bivariateWeightCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [Finset.mem_filter] at hc
  have hle := hammingWeight_le_card_mul_pred_of_mem_symmCode_two c.2
  omega

/-- When $3 \le |F|$ and $w \le |F|(|F| - 1)$, the number $A_w$ of codewords of $\mathcal{C}_2$ of
Hamming weight $w$ equals the number of polynomials $f \in \Sigma_2$ with $|F|(|F| - 1) - w$
distinguished zeros. -/
theorem bivariateWeightCount_eq_bivariateZeroCount {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : 3 ≤ Fintype.card F) {w : ℕ}
    (hw : w ≤ Fintype.card F * (Fintype.card F - 1)) :
    bivariateWeightCount F w =
      bivariateZeroCount F (Fintype.card F * (Fintype.card F - 1) - w) := by
  rw [bivariateWeightCount_def, bivariateZeroCount_def]
  let e := symmCodeEquiv (F := F) (m := 2) (by decide) (by omega)
  have himg :
      (Finset.univ.filter fun c : symmCode F 2 ↦ hammingNorm c.1 = w) =
        (Finset.univ.filter fun f : sigmaSubspace F 2 ↦
          (fieldDistinguishedZeros f.1).card =
            Fintype.card F * (Fintype.card F - 1) - w).image e := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hwt
      refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
      have heval : evalDistinguished F 2 (e.symm c) = c.1 := by
        rw [← coe_symmCodeEquiv_apply (by decide) (by omega), e.apply_symm_apply]
      rw [← heval, hammingWeight_evalDistinguished, arrangements_two] at hwt
      have hle := card_fieldDistinguishedZeros_bivariate_le (e.symm c).1
      omega
    · rintro ⟨f, hzeros, rfl⟩
      rw [coe_symmCodeEquiv_apply, hammingWeight_evalDistinguished, arrangements_two]
      have hle := card_fieldDistinguishedZeros_bivariate_le f.1
      omega
  rw [himg, Finset.card_image_of_injective _ e.injective]

/-! ### 3. Proposition 5.2: Weight distribution of $\mathcal{C}_2$ in odd characteristic -/

private theorem pred_mul_sub_two_add_two_mul_pred {q : ℕ} (hq : 2 ≤ q) :
    (q - 1) * (q - 2) + 2 * (q - 1) = q * (q - 1) := by
  rw [mul_comm (q - 1) (q - 2), ← Nat.add_mul, Nat.sub_add_cancel hq]

/-- Weight distribution $A_w$ of $\mathcal{C}_2$ over a finite field $F$ of odd characteristic
with $q = |F| \ge 5$. -/
theorem bivariateWeightCount_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (hq : 5 ≤ Fintype.card F) (w : ℕ) :
    bivariateWeightCount F w =
      if w = 0 then 1
      else if w = (Fintype.card F - 1) * (Fintype.card F - 2) then
        Fintype.card F * (Fintype.card F - 1)
      else if w = Fintype.card F * (Fintype.card F - 1) - (Fintype.card F - 1) then
        Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) / 2
      else if w = Fintype.card F * (Fintype.card F - 1) - (Fintype.card F - 3) then
        Fintype.card F * (Fintype.card F - 1) ^ 2 / 2
      else if w = Fintype.card F * (Fintype.card F - 1) then
        Fintype.card F - 1
      else 0 := by
  have hmin := pred_mul_sub_two_add_two_mul_pred (q := Fintype.card F) (by omega)
  have h5gt : 2 * (Fintype.card F - 1) < Fintype.card F * (Fintype.card F - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  by_cases hw : w ≤ Fintype.card F * (Fintype.card F - 1)
  · rw [bivariateWeightCount_eq_bivariateZeroCount (by omega) hw,
      bivariateZeroCount_odd hchar hq]
    split_ifs <;> omega
  · rw [bivariateWeightCount_eq_zero_of_gt (by omega)]
    split_ifs <;> omega

/-- Weight distribution $A_w$ of $\mathcal{C}_2$ over a finite field $F$ with $q = |F| = 3$:
$A_0 = 1$, $A_2 = 6$, $A_4 = 12$, $A_6 = 8$, and $A_w = 0$ otherwise. -/
theorem bivariateWeightCount_card_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 3) (w : ℕ) :
    bivariateWeightCount F w =
      if w = 0 then 1
      else if w = 2 then 6
      else if w = 4 then 12
      else if w = 6 then 8
      else 0 := by
  have hq6 : Fintype.card F * (Fintype.card F - 1) = 6 := by rw [hq]
  by_cases hw : w ≤ Fintype.card F * (Fintype.card F - 1)
  · rw [bivariateWeightCount_eq_bivariateZeroCount (by omega) hw,
      bivariateZeroCount_card_three hq, hq6]
    split_ifs <;> omega
  · rw [bivariateWeightCount_eq_zero_of_gt (by omega)]
    split_ifs <;> omega

/-! ### 4. Proposition 5.3: Weight distribution in characteristic $2$ and erratum analysis -/

/-- Weight distribution $A_w$ of $\mathcal{C}_2$ over a finite field $F$ of characteristic $2$ with
$q = |F| \ge 4$.
Note: the fourth branch has weight $w = q(q - 1) - q$ (matching $|Z_{F, D}(f)| = q$). -/
theorem bivariateWeightCount_even {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hq : 4 ≤ Fintype.card F) (w : ℕ) :
    bivariateWeightCount F w =
      if w = 0 then 1
      else if w = (Fintype.card F - 1) * (Fintype.card F - 2) then
        Fintype.card F * (Fintype.card F - 1)
      else if w = Fintype.card F * (Fintype.card F - 1) - (Fintype.card F - 2) then
        Fintype.card F * (Fintype.card F - 1) ^ 2
      else if w = Fintype.card F * (Fintype.card F - 1) - Fintype.card F then
        (Fintype.card F - 1) ^ 2
      else if w = Fintype.card F * (Fintype.card F - 1) then
        2 * (Fintype.card F - 1)
      else 0 := by
  have hmin := pred_mul_sub_two_add_two_mul_pred (q := Fintype.card F) (by omega)
  have h5gt : 2 * (Fintype.card F - 1) < Fintype.card F * (Fintype.card F - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  by_cases hw : w ≤ Fintype.card F * (Fintype.card F - 1)
  · rw [bivariateWeightCount_eq_bivariateZeroCount (by omega) hw,
      bivariateZeroCount_even hq]
    split_ifs <;> omega
  · rw [bivariateWeightCount_eq_zero_of_gt (by omega)]
    split_ifs <;> omega

/-- Every codeword $c \in \mathcal{C}_2$ has even Hamming weight. -/
theorem even_hammingWeight_of_mem_symmCode_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {c : DistinguishedPoint F 2 → F} (hc : c ∈ symmCode F 2) :
    Even (hammingNorm c) := by
  rcases mem_symmCode.mp hc with ⟨f, rfl⟩
  rw [hammingWeight_evalDistinguished_eq_factorial_mul_evalReduced,
    show (2 : ℕ).factorial = 2 from rfl]
  exact even_two_mul _

/-- For every finite field $F$, $A_{w} = 0$ whenever $w$ is odd. -/
theorem bivariateWeightCount_eq_zero_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {w : ℕ} (hw : Odd w) :
    bivariateWeightCount F w = 0 := by
  rw [bivariateWeightCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [Finset.mem_filter] at hc
  have heven : Even w := hc.2 ▸ even_hammingWeight_of_mem_symmCode_two c.2
  exact (Nat.not_even_iff_odd.mpr hw) heven

/-- Over any finite field $F$, there are zero codewords in $\mathcal{C}_2$ of Hamming weight
$q(q - 1) - 1$. -/
theorem bivariateWeightCount_card_mul_pred_sub_one_eq_zero (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    bivariateWeightCount F (Fintype.card F * (Fintype.card F - 1) - 1) = 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have heven : Even (Fintype.card F * (Fintype.card F - 1)) := by
    rw [← two_mul_choose_two]
    exact even_two_mul _
  have hpos : 1 ≤ Fintype.card F * (Fintype.card F - 1) :=
    Nat.mul_pos (by omega) (by omega)
  apply bivariateWeightCount_eq_zero_of_odd
  rcases heven with ⟨k, hk⟩
  refine ⟨k - 1, ?_⟩
  omega

/-- Over $\mathbb{F}_4 = \mathrm{GaloisField}\ 2\ 2$ (characteristic $2$, cardinality $q = 4$),
$A_{q(q - 1) - 1} = A_{11} = 0 \neq (q - 1)^2 = 9$, whereas $w = q(q - 1) - q = 8$ satisfies
$A_8 = (q - 1)^2 = 9$. -/
theorem counterexample_evencase_weight_sub_one :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F 2),
      Fintype.card F = 4 ∧
      bivariateWeightCount F (Fintype.card F * (Fintype.card F - 1) - 1) = 0 ∧
      bivariateWeightCount F (Fintype.card F * (Fintype.card F - 1) - 1) ≠
        (Fintype.card F - 1) ^ 2 ∧
      bivariateWeightCount F (Fintype.card F * (Fintype.card F - 1) - Fintype.card F) =
        (Fintype.card F - 1) ^ 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  refine ⟨GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance,
    hcard, ?_, ?_, ?_⟩
  · exact bivariateWeightCount_card_mul_pred_sub_one_eq_zero (GaloisField 2 2)
  · rw [bivariateWeightCount_card_mul_pred_sub_one_eq_zero (GaloisField 2 2), hcard]
    decide
  · have h := bivariateWeightCount_even (F := GaloisField 2 2) (by rw [hcard])
      (Fintype.card (GaloisField 2 2) * (Fintype.card (GaloisField 2 2) - 1) -
        Fintype.card (GaloisField 2 2))
    rw [hcard] at h ⊢
    exact h

/-! ### 5. Proposition 5.4: Higher weight distribution $A_w^{(r)}$ of $\mathcal{C}_2$ -/

private noncomputable local instance instFintypeSubmoduleOfFinite {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [Finite M] : Fintype (Submodule R M) := by
  have : Finite (Submodule R M) := Finite.of_injective SetLike.coe SetLike.coe_injective
  exact Fintype.ofFinite (Submodule R M)

private noncomputable local instance instFintypeDualSigmaSubspace (F : Type*) [Field F]
    [Fintype F] (m : ℕ) : Fintype (sigmaSubspace F m →ₗ[F] F) :=
  Fintype.ofEquiv (Fin (m + 1) → F) ((esymmBasis F m).constr F).toEquiv

private noncomputable def subcodeFinset (F : Type*) [Field F] [Fintype F]
    (r w : ℕ) : Finset (TauCeti.LinearCode F (DistinguishedPoint F 2)) :=
  let _ : DecidablePred
    (fun W : TauCeti.LinearCode F (DistinguishedPoint F 2) ↦
      W ≤ symmCode F 2 ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w) :=
    Classical.decPred _
  Finset.univ.filter fun W : TauCeti.LinearCode F (DistinguishedPoint F 2) ↦
    W ≤ symmCode F 2 ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w

@[simp]
private theorem mem_subcodeFinset {F : Type*} [Field F] [Fintype F]
    {r w : ℕ} {W : TauCeti.LinearCode F (DistinguishedPoint F 2)} :
    W ∈ subcodeFinset F r w ↔
      W ≤ symmCode F 2 ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w := by
  unfold subcodeFinset
  simp

private theorem bivariateSubcodeWeightCount_eq_card_subcodeFinset (F : Type*) [Field F]
    [Fintype F] (r w : ℕ) :
    bivariateSubcodeWeightCount F r w = (subcodeFinset F r w).card := by
  classical
  rw [bivariateSubcodeWeightCount_def, Set.ncard_eq_toFinset_card']
  congr 1
  ext W
  simp

/-- For $r = 0$, the only $0$-dimensional subcode of $\mathcal{C}_2$ is $\bot$, which has support
weight $0$, so $A_0^{(0)} = 1$ and $A_w^{(0)} = 0$ for $w \neq 0$. -/
theorem bivariateSubcodeWeightCount_zero (F : Type*) [Field F] [Finite F]
    (w : ℕ) :
    bivariateSubcodeWeightCount F 0 w = if w = 0 then 1 else 0 := by
  let _ := Fintype.ofFinite F
  rw [bivariateSubcodeWeightCount_eq_card_subcodeFinset]
  split_ifs with hw
  · subst hw
    have hEq : subcodeFinset F 0 0 = {⊥} := by
      ext W
      simp only [mem_subcodeFinset, Submodule.finrank_eq_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨h ▸ bot_le, h, by simp [h]⟩⟩
    rw [hEq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro W hW
    rw [mem_subcodeFinset, Submodule.finrank_eq_zero] at hW
    rcases hW with ⟨_, rfl, hsupp⟩
    simp [TauCeti.subcodeSupport_bot] at hsupp
    exact hw hsupp.symm

/-- When $3 \le |F|$, the only $3$-dimensional subcode of $\mathcal{C}_2$ is $\mathcal{C}_2$
itself, which has full support weight $|F|(|F| - 1)$, so $A_{|F|(|F| - 1)}^{(3)} = 1$ and
$A_w^{(3)} = 0$ otherwise. -/
theorem bivariateSubcodeWeightCount_three {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) (w : ℕ) :
    bivariateSubcodeWeightCount F 3 w =
      if w = Fintype.card F * (Fintype.card F - 1) then 1 else 0 := by
  rw [bivariateSubcodeWeightCount_eq_card_subcodeFinset]
  have hW_eq : ∀ W : TauCeti.LinearCode F (DistinguishedPoint F 2),
      W ≤ symmCode F 2 ∧ Module.finrank F W = 3 ↔ W = symmCode F 2 := fun W ↦
    ⟨fun ⟨hle, hdim⟩ ↦ Submodule.eq_of_le_of_finrank_eq hle
      (hdim.trans (finrank_symmCode_two hq).symm),
     fun h ↦ ⟨h.le, h ▸ finrank_symmCode_two hq⟩⟩
  have hsupp_symm : (TauCeti.subcodeSupport (symmCode F 2)).ncard =
      Fintype.card F * (Fintype.card F - 1) := by
    rw [subcodeSupport_symmCode, Set.ncard_univ, Nat.card_eq_fintype_card,
      card_distinguishedPoint_two]
  split_ifs with hw
  · subst hw
    have hEq : subcodeFinset F 3 (Fintype.card F * (Fintype.card F - 1)) = {symmCode F 2} := by
      ext W
      simp only [mem_subcodeFinset, ← and_assoc, hW_eq, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hsupp_symm⟩⟩
    rw [hEq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro W hW
    rw [mem_subcodeFinset, ← and_assoc, hW_eq] at hW
    exact hw (hW.2.symm.trans (hW.1 ▸ hsupp_symm))

/-- When $r > 3$ and $3 \le |F|$, there are no $r$-dimensional subcodes of $\mathcal{C}_2$. -/
theorem bivariateSubcodeWeightCount_eq_zero_of_gt {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) {r : ℕ} (hr : 3 < r) (w : ℕ) :
    bivariateSubcodeWeightCount F r w = 0 := by
  rw [bivariateSubcodeWeightCount_eq_card_subcodeFinset, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro W hW
  rw [mem_subcodeFinset] at hW
  have hle := Submodule.finrank_mono hW.1
  rw [finrank_symmCode_two hq] at hle
  omega

/-- Every $1$-dimensional subcode of $\mathcal{C}_2$ has positive support weight, so
$A_0^{(1)} = 0$. -/
theorem bivariateSubcodeWeightCount_one_zero (F : Type*) [Field F] [Finite F] :
    bivariateSubcodeWeightCount F 1 0 = 0 := by
  let _ := Fintype.ofFinite F
  rw [bivariateSubcodeWeightCount_eq_card_subcodeFinset, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro W hW
  rw [mem_subcodeFinset] at hW
  have h1 := TauCeti.one_le_generalizedHammingWeight W (r := 1) le_rfl (by omega)
  have h2 := TauCeti.generalizedHammingWeight_finrank_eq_ncard_subcodeSupport W
  rw [hW.2.1, hW.2.2] at h2
  omega

private theorem span_singleton_eq_of_mem_of_finrank_one {F ι : Type*} [Field F] [Finite ι]
    {W : TauCeti.LinearCode F ι} (hdim : Module.finrank F W = 1) {c : ι → F}
    (hcW : c ∈ W) (hc0 : c ≠ 0) :
    Submodule.span F ({c} : Set (ι → F)) = W := by
  let _ := Fintype.ofFinite ι
  exact Submodule.eq_of_le_of_finrank_eq
    (by simpa [Submodule.span_singleton_le_iff_mem] using hcW)
    ((finrank_span_singleton hc0).trans hdim.symm)

/-- For $w \neq 0$, the number $A_w$ of codewords of $\mathcal{C}_2$ of Hamming weight $w$ equals
$(|F| - 1) A_w^{(1)}$. -/
theorem mul_bivariateSubcodeWeightCount_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {w : ℕ} (hw : w ≠ 0) :
    (Fintype.card F - 1) * bivariateSubcodeWeightCount F 1 w =
      bivariateWeightCount F w := by
  classical
  rw [bivariateSubcodeWeightCount_eq_card_subcodeFinset, bivariateWeightCount_def]
  let Sc := Finset.univ.filter fun c : symmCode F 2 ↦ hammingNorm c.1 = w
  let fiber (W : TauCeti.LinearCode F (DistinguishedPoint F 2)) : Finset (symmCode F 2) :=
    Finset.univ.filter fun c : symmCode F 2 ↦ c.1 ∈ W ∧ c.1 ≠ 0
  have hbiUnion : Sc = (subcodeFinset F 1 w).biUnion fiber := by
    ext c
    simp only [Sc, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_subcodeFinset]
    constructor
    · intro hwt
      have hc0 : c.1 ≠ 0 := by
        rintro h0
        rw [h0, hammingNorm_zero] at hwt
        exact hw hwt.symm
      refine ⟨Submodule.span F ({c.1} : Set (DistinguishedPoint F 2 → F)),
        ⟨by simp [Submodule.span_singleton_le_iff_mem],
          finrank_span_singleton hc0, ?_⟩,
        Submodule.mem_span_singleton_self c.1, hc0⟩
      rw [TauCeti.subcodeSupport_span_singleton, ← TauCeti.hammingNorm_eq_ncard_support, hwt]
    · rintro ⟨W, ⟨_, hdim, hsupp⟩, hcW, hc0⟩
      have hspan := span_singleton_eq_of_mem_of_finrank_one hdim hcW hc0
      rw [TauCeti.hammingNorm_eq_ncard_support, ← TauCeti.subcodeSupport_span_singleton,
        hspan, hsupp]
  have hdisj :
      ((subcodeFinset F 1 w : Set (TauCeti.LinearCode F (DistinguishedPoint F 2)))).PairwiseDisjoint
        fiber := by
    intro W₁ hW₁ W₂ hW₂ hne
    rw [Finset.mem_coe, mem_subcodeFinset] at hW₁ hW₂
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    have h₁ := span_singleton_eq_of_mem_of_finrank_one hW₁.2.1 hc₁.1 hc₁.2
    have h₂ := span_singleton_eq_of_mem_of_finrank_one hW₂.2.1 hc₂.1 hc₂.2
    exact hne (h₁.symm.trans h₂)
  have hfiber_card : ∀ W ∈ subcodeFinset F 1 w, (fiber W).card = Fintype.card F - 1 := by
    intro W hW
    rw [mem_subcodeFinset] at hW
    obtain ⟨v₀, hv₀⟩ :=
      Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank F W)
    have hv₀_val : v₀.1 ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
    have hspan := span_singleton_eq_of_mem_of_finrank_one hW.2.1 v₀.2 hv₀_val
    let c₀ : symmCode F 2 := ⟨v₀.1, hW.1 v₀.2⟩
    have himg : fiber W = (Finset.univ.erase (0 : F)).image (fun a : F ↦ a • c₀) := by
      ext c
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨hcW, hc0⟩
        rw [← hspan, Submodule.mem_span_singleton] at hcW
        rcases hcW with ⟨a, ha⟩
        refine ⟨a, ?_, Subtype.ext ha⟩
        rintro rfl
        rw [zero_smul] at ha
        exact hc0 ha.symm
      · rintro ⟨a, ha0, rfl⟩
        exact ⟨Submodule.smul_mem W a v₀.2, smul_ne_zero ha0 hv₀_val⟩
    rw [himg, Finset.card_image_of_injective, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    intro a₁ a₂ hEq
    have hsub : (a₁ - a₂) • v₀.1 = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact congrArg Subtype.val hEq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀_val)
  change (Fintype.card F - 1) * (subcodeFinset F 1 w).card = Sc.card
  rw [hbiUnion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber_card, Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- For every weight $w$, $A_w^{(1)} = 0$ if $w = 0$ and $A_w^{(1)} = A_w / (|F| - 1)$ if
$w \neq 0$. -/
theorem bivariateSubcodeWeightCount_one (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (w : ℕ) :
    bivariateSubcodeWeightCount F 1 w =
      if w = 0 then 0 else bivariateWeightCount F w / (Fintype.card F - 1) := by
  split_ifs with hw
  · subst hw
    exact bivariateSubcodeWeightCount_one_zero F
  · have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rw [← mul_bivariateSubcodeWeightCount_one hw,
      Nat.mul_div_cancel_left _ (by omega : 0 < Fintype.card F - 1)]

private theorem compl_subcodeSupport_map_evalReduced {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (V : Submodule F (sigmaSubspace F m)) :
    (TauCeti.subcodeSupport (V.map (evalReduced F m)))ᶜ =
      {Q : OrbitPoint F m | V ≤ LinearMap.ker (orbitEvalLinearMap F Q)} := by
  ext Q
  rw [Set.mem_compl_iff, TauCeti.mem_subcodeSupport, Set.mem_ofPred_eq]
  constructor
  · intro h f hf
    rw [LinearMap.mem_ker, orbitEvalLinearMap_apply]
    by_contra hne
    exact h ⟨evalReduced F m f, Submodule.mem_map_of_mem hf, hne⟩
  · rintro h ⟨_, ⟨f, hf, rfl⟩, hne⟩
    exact hne (LinearMap.mem_ker.mp (h hf))

private theorem ncard_subcodeSupport_map_evalDistinguished_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (V : Submodule F (sigmaSubspace F 2)) :
    (TauCeti.subcodeSupport (V.map (evalDistinguished F 2))).ncard =
      Fintype.card F * (Fintype.card F - 1) -
        2 * {Q : OrbitPoint F 2 | V ≤ LinearMap.ker (orbitEvalLinearMap F Q)}.ncard := by
  have hcomp : V.map (evalDistinguished F 2) =
      (V.map (evalReduced F 2)).map (pullbackOrbit F 2) := by
    rw [← Submodule.map_comp, pullbackOrbit_comp_evalReduced]
  have hpull :
      (TauCeti.subcodeSupport ((V.map (evalReduced F 2)).map (pullbackOrbit F 2))).ncard =
        2 * (TauCeti.subcodeSupport (V.map (evalReduced F 2))).ncard := by
    have hpre :
        TauCeti.subcodeSupport ((V.map (evalReduced F 2)).map (pullbackOrbit F 2)) =
          orbitOfDistinguished ⁻¹' (TauCeti.subcodeSupport (V.map (evalReduced F 2))) := by
      ext P; simp [TauCeti.mem_subcodeSupport]
    rw [hpre, ncard_preimage_orbitOfDistinguished, show (2 : ℕ).factorial = 2 from rfl]
  have hsum := Set.ncard_add_ncard_compl (TauCeti.subcodeSupport (V.map (evalReduced F 2)))
  rw [Nat.card_eq_fintype_card, card_orbitPoint, compl_subcodeSupport_map_evalReduced] at hsum
  have hmul := congrArg (2 * ·) hsum
  rw [Nat.mul_add, two_mul_choose_two] at hmul
  rw [hcomp, hpull]
  omega

private theorem card_dual_sigmaSubspace_two (F : Type*) [Field F] [Fintype F] :
    Fintype.card (sigmaSubspace F 2 →ₗ[F] F) = Fintype.card F ^ 3 := by
  let e : (Fin 3 → F) ≃ₗ[F] (sigmaSubspace F 2 →ₗ[F] F) := (esymmBasis F 2).constr F
  rw [← Fintype.card_congr e.toEquiv, Fintype.card_fun, Fintype.card_fin]

private theorem finrank_ker_dual_eq_two {F : Type*} [Field F]
    {φ : sigmaSubspace F 2 →ₗ[F] F} (hφ : φ ≠ 0) :
    Module.finrank F (LinearMap.ker φ) = 2 := by
  have ⟨v₀, hv₀⟩ : ∃ v₀ : sigmaSubspace F 2, φ v₀ ≠ 0 := by
    by_contra h
    exact hφ (LinearMap.ext fun v ↦ by_contra fun hv ↦ h ⟨v, hv⟩)
  have htop : LinearMap.range φ = ⊤ :=
    eq_top_iff.mpr fun a _ ↦ ⟨(a / φ v₀) • v₀, by simp [div_mul_cancel₀ a hv₀]⟩
  have hrn := φ.finrank_range_add_finrank_ker
  rw [htop, finrank_top, Module.finrank_self, finrank_sigmaSubspace] at hrn
  omega

private theorem exists_dual_ker_eq_of_finrank_two {F : Type*} [Field F]
    {V : Submodule F (sigmaSubspace F 2)} (hV : Module.finrank F V = 2) :
    ∃ φ : sigmaSubspace F 2 →ₗ[F] F, φ ≠ 0 ∧ LinearMap.ker φ = V := by
  have hq := Submodule.finrank_quotient_add_finrank V
  rw [finrank_sigmaSubspace, hV] at hq
  have hquot : Module.finrank F (sigmaSubspace F 2 ⧸ V) = Module.finrank F F := by
    rw [Module.finrank_self]; omega
  let e : (sigmaSubspace F 2 ⧸ V) ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ hquot
  let φ : sigmaSubspace F 2 →ₗ[F] F := e.toLinearMap.comp V.mkQ
  have hker : LinearMap.ker φ = V := by
    ext x
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hne : φ ≠ 0 := by
    intro h0
    have h3 : Module.finrank F (LinearMap.ker φ) = 3 := by
      rw [h0, LinearMap.ker_zero, finrank_top, finrank_sigmaSubspace]
    rw [hker, hV] at h3
    omega
  exact ⟨φ, hne, hker⟩

private theorem dual_ker_eq_iff_exists_smul {F : Type*} [Field F]
    {φ₀ ψ : sigmaSubspace F 2 →ₗ[F] F} (hφ₀ : φ₀ ≠ 0) :
    ψ ≠ 0 ∧ LinearMap.ker ψ = LinearMap.ker φ₀ ↔ ∃ a : F, a ≠ 0 ∧ a • φ₀ = ψ := by
  constructor
  · rintro ⟨hψ, hker⟩
    have ⟨v₀, hv₀⟩ : ∃ v₀ : sigmaSubspace F 2, φ₀ v₀ ≠ 0 := by
      by_contra h
      exact hφ₀ (LinearMap.ext fun v ↦ by_contra fun hv ↦ h ⟨v, hv⟩)
    let a : F := ψ v₀ / φ₀ v₀
    have hEq : a • φ₀ = ψ := by
      ext v
      have hmem : v - (φ₀ v / φ₀ v₀) • v₀ ∈ LinearMap.ker φ₀ := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀, sub_self]
      rw [← hker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem
      simp only [LinearMap.smul_apply, smul_eq_mul, hmem, a]
      ring
    refine ⟨a, ?_, hEq⟩
    intro ha0
    rw [ha0, zero_smul] at hEq
    exact hψ hEq.symm
  · rintro ⟨a, ha0, rfl⟩
    refine ⟨smul_ne_zero ha0 hφ₀, ?_⟩
    ext v
    simp [ha0]

private noncomputable def hypFinset (F : Type*) [Field F] [Fintype F] :
    Finset (Submodule F (sigmaSubspace F 2)) :=
  let _ : DecidablePred
    (fun V : Submodule F (sigmaSubspace F 2) ↦ Module.finrank F V = 2) :=
    Classical.decPred _
  Finset.univ.filter fun V : Submodule F (sigmaSubspace F 2) ↦ Module.finrank F V = 2

@[simp]
private theorem mem_hypFinset {F : Type*} [Field F] [Fintype F]
    {V : Submodule F (sigmaSubspace F 2)} :
    V ∈ hypFinset F ↔ Module.finrank F V = 2 := by
  unfold hypFinset
  simp

private theorem card_hypFinset (F : Type*) [Field F] [Fintype F] :
    (hypFinset F).card = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let NonzeroDual := Finset.univ.filter fun φ : sigmaSubspace F 2 →ₗ[F] F ↦ φ ≠ 0
  let fiber (V : Submodule F (sigmaSubspace F 2)) : Finset (sigmaSubspace F 2 →ₗ[F] F) :=
    Finset.univ.filter fun φ : sigmaSubspace F 2 →ₗ[F] F ↦ φ ≠ 0 ∧ LinearMap.ker φ = V
  have hbiUnion : NonzeroDual = (hypFinset F).biUnion fiber := by
    ext φ
    simp only [NonzeroDual, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, mem_hypFinset]
    exact ⟨fun hφ ↦ ⟨LinearMap.ker φ, finrank_ker_dual_eq_two hφ, hφ, rfl⟩,
      fun ⟨_, _, hφ, _⟩ ↦ hφ⟩
  have hdisj : ((hypFinset F : Set (Submodule F (sigmaSubspace F 2)))).PairwiseDisjoint fiber := by
    intro V₁ _ V₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro φ h₁ h₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hfiber_card : ∀ V ∈ hypFinset F, (fiber V).card = Fintype.card F - 1 := by
    intro V hV
    rw [mem_hypFinset] at hV
    rcases exists_dual_ker_eq_of_finrank_two hV with ⟨φ₀, hφ₀, rfl⟩
    have himg : fiber (LinearMap.ker φ₀) =
        (Finset.univ.erase (0 : F)).image (fun a : F ↦ a • φ₀) := by
      ext ψ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        dual_ker_eq_iff_exists_smul hφ₀, Finset.mem_image, Finset.mem_erase, and_true]
    rw [himg, Finset.card_image_of_injective, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    intro a₁ a₂ hEq
    dsimp only at hEq
    have hsub : (a₁ - a₂) • φ₀ = 0 := by simp [sub_smul, hEq]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφ₀)
  have hdual_card : NonzeroDual.card = Fintype.card F ^ 3 - 1 := by
    have hEq : NonzeroDual = Finset.univ.erase (0 : sigmaSubspace F 2 →ₗ[F] F) := by
      ext φ; simp [NonzeroDual, Finset.mem_erase]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_dual_sigmaSubspace_two]
  have hprod : (hypFinset F).card * (Fintype.card F - 1) =
      (Fintype.card F ^ 2 + Fintype.card F + 1) * (Fintype.card F - 1) := by
    have hcard := congrArg Finset.card hbiUnion
    rw [hdual_card, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber_card,
      Finset.sum_const, smul_eq_mul] at hcard
    rw [← hcard]
    obtain ⟨d, hd⟩ : ∃ d, Fintype.card F = d + 2 := ⟨Fintype.card F - 2, by omega⟩
    rw [hd]
    have h1 : (d + 2) ^ 3 - 1 = ((d + 2) ^ 2 + (d + 2) + 1) * (d + 1) := by
      apply Nat.sub_eq_of_eq_add
      ring
    simpa using h1
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card F - 1) hprod

private noncomputable def sigmaSubmoduleFinset (F : Type*) [Field F] [Fintype F]
    (r w : ℕ) : Finset (Submodule F (sigmaSubspace F 2)) :=
  let _ : DecidablePred
    (fun V : Submodule F (sigmaSubspace F 2) ↦
      Module.finrank F V = r ∧
        (TauCeti.subcodeSupport (V.map (evalDistinguished F 2))).ncard = w) :=
    Classical.decPred _
  Finset.univ.filter fun V : Submodule F (sigmaSubspace F 2) ↦
    Module.finrank F V = r ∧
      (TauCeti.subcodeSupport (V.map (evalDistinguished F 2))).ncard = w

@[simp]
private theorem mem_sigmaSubmoduleFinset {F : Type*} [Field F] [Fintype F]
    {r w : ℕ} {V : Submodule F (sigmaSubspace F 2)} :
    V ∈ sigmaSubmoduleFinset F r w ↔
      Module.finrank F V = r ∧
        (TauCeti.subcodeSupport (V.map (evalDistinguished F 2))).ncard = w := by
  unfold sigmaSubmoduleFinset
  simp

private theorem bivariateSubcodeWeightCount_eq_card_sigmaSubmoduleFinset
    {F : Type*} [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F) (r w : ℕ) :
    bivariateSubcodeWeightCount F r w = (sigmaSubmoduleFinset F r w).card := by
  classical
  rw [bivariateSubcodeWeightCount_eq_card_subcodeFinset]
  have hinj : Function.Injective (evalDistinguished F 2) :=
    evalDistinguished_injective (by decide) (by omega)
  let Φ : Submodule F (sigmaSubspace F 2) → TauCeti.LinearCode F (DistinguishedPoint F 2) :=
    fun V ↦ V.map (evalDistinguished F 2)
  have hΦ_inj : Function.Injective Φ := fun V₁ V₂ h ↦ by
    have h₁ := Submodule.comap_map_eq_of_injective hinj V₁
    have h₂ := Submodule.comap_map_eq_of_injective hinj V₂
    exact h₁.symm.trans ((congrArg (Submodule.comap (evalDistinguished F 2)) h).trans h₂)
  have himg : subcodeFinset F r w = (sigmaSubmoduleFinset F r w).image Φ := by
    ext W
    simp only [Φ, mem_subcodeFinset, Finset.mem_image, mem_sigmaSubmoduleFinset]
    constructor
    · rintro ⟨hW, hdim, hsupp⟩
      let V := W.comap (evalDistinguished F 2)
      have hmap : V.map (evalDistinguished F 2) = W := by
        rw [Submodule.map_comap_eq, inf_eq_right]
        exact hW
      have hVdim : Module.finrank F V = r := by
        rw [(Submodule.equivMapOfInjective (evalDistinguished F 2) hinj V).finrank_eq,
          hmap, hdim]
      exact ⟨V, ⟨hVdim, hmap.symm ▸ hsupp⟩, hmap⟩
    · rintro ⟨V, ⟨hVdim, hsupp⟩, rfl⟩
      refine ⟨?_, ?_, hsupp⟩
      · rw [symmCode_def, ← Submodule.map_top]
        exact Submodule.map_mono le_top
      · rw [← (Submodule.equivMapOfInjective (evalDistinguished F 2) hinj V).finrank_eq, hVdim]
  rw [himg, Finset.card_image_of_injective _ hΦ_inj]

/-- When $3 \le |F|$, the second higher weight distribution $A_w^{(2)}$ of $\mathcal{C}_2$ is
$|F|(|F| - 1) / 2$ at $w = |F|(|F| - 1) - 2$, $(|F|^2 + 3|F| + 2) / 2$ at $w = |F|(|F| - 1)$,
and $0$ otherwise. -/
theorem bivariateSubcodeWeightCount_two {F : Type*} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) (w : ℕ) :
    bivariateSubcodeWeightCount F 2 w =
      if w = Fintype.card F * (Fintype.card F - 1) - 2 then
        Fintype.card F * (Fintype.card F - 1) / 2
      else if w = Fintype.card F * (Fintype.card F - 1) then
        (Fintype.card F ^ 2 + 3 * Fintype.card F + 2) / 2
      else 0 := by
  classical
  rw [bivariateSubcodeWeightCount_eq_card_sigmaSubmoduleFinset hq]
  let kerOrbit : OrbitPoint F 2 → Submodule F (sigmaSubspace F 2) :=
    fun Q ↦ LinearMap.ker (orbitEvalLinearMap F Q)
  have hker_inj : Function.Injective kerOrbit := fun _ _ h ↦ eq_of_ker_orbitEvalLinearMap_eq h
  let Hyp₁ : Finset (Submodule F (sigmaSubspace F 2)) := Finset.univ.image kerOrbit
  have hHyp₁_sub : Hyp₁ ⊆ hypFinset F := by
    intro V hV
    rcases Finset.mem_image.mp hV with ⟨Q, _, rfl⟩
    simp [kerOrbit, finrank_ker_orbitEvalLinearMap]
  have hHyp₁_card : Hyp₁.card = Fintype.card F * (Fintype.card F - 1) / 2 := by
    rw [Finset.card_image_of_injective _ hker_inj, Finset.card_univ, card_orbitPoint_two]
  have hsupp_of_finrank_two : ∀ V : Submodule F (sigmaSubspace F 2),
      Module.finrank F V = 2 →
      (TauCeti.subcodeSupport (V.map (evalDistinguished F 2))).ncard =
        if V ∈ Hyp₁ then Fintype.card F * (Fintype.card F - 1) - 2
        else Fintype.card F * (Fintype.card F - 1) := by
    intro V hV
    rw [ncard_subcodeSupport_map_evalDistinguished_two]
    have hle_iff : ∀ Q : OrbitPoint F 2, V ≤ kerOrbit Q ↔ kerOrbit Q = V := fun Q ↦
      ⟨fun hle ↦ (Submodule.eq_of_le_of_finrank_eq hle
        (hV.trans (finrank_ker_orbitEvalLinearMap Q).symm)).symm,
       fun hEq ↦ hEq.symm.le⟩
    split_ifs with hmem
    · rcases Finset.mem_image.mp hmem with ⟨Q₀, _, rfl⟩
      have hset : {Q : OrbitPoint F 2 | kerOrbit Q₀ ≤ kerOrbit Q} = {Q₀} := by
        ext Q
        simp [hle_iff, hker_inj.eq_iff]
      rw [hset, Set.ncard_singleton, mul_one]
    · have hset : {Q : OrbitPoint F 2 | V ≤ kerOrbit Q} = ∅ := by
        ext Q
        simp only [Set.mem_ofPred_eq, hle_iff, Set.mem_empty_iff_false, iff_false]
        intro hEq
        exact hmem (Finset.mem_image.mpr ⟨Q, Finset.mem_univ Q, hEq⟩)
      rw [hset, Set.ncard_empty, mul_zero, Nat.sub_zero]
  have hne_weights :
      Fintype.card F * (Fintype.card F - 1) - 2 ≠ Fintype.card F * (Fintype.card F - 1) := by
    have hpos : 6 ≤ Fintype.card F * (Fintype.card F - 1) :=
      Nat.mul_le_mul hq (by omega : 2 ≤ Fintype.card F - 1)
    omega
  split_ifs with hw1 hw2
  · subst hw1
    have hEq :
        sigmaSubmoduleFinset F 2 (Fintype.card F * (Fintype.card F - 1) - 2) = Hyp₁ := by
      ext V
      rw [mem_sigmaSubmoduleFinset]
      refine ⟨fun ⟨hV, hsupp⟩ ↦ ?_, fun hmem ↦ ?_⟩
      · rw [hsupp_of_finrank_two V hV] at hsupp
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hsupp
        exact hne_weights hsupp.symm
      · have hV : Module.finrank F V = 2 := mem_hypFinset.mp (hHyp₁_sub hmem)
        refine ⟨hV, ?_⟩
        rw [hsupp_of_finrank_two V hV]
        simp [hmem]
    rw [hEq, hHyp₁_card]
  · subst hw2
    have hEq :
        sigmaSubmoduleFinset F 2 (Fintype.card F * (Fintype.card F - 1)) =
          hypFinset F \ Hyp₁ := by
      ext V
      rw [mem_sigmaSubmoduleFinset, Finset.mem_sdiff, mem_hypFinset]
      refine ⟨fun ⟨hV, hsupp⟩ ↦ ⟨hV, fun hmem ↦ ?_⟩, fun ⟨hV, hnot⟩ ↦ ⟨hV, ?_⟩⟩
      · rw [hsupp_of_finrank_two V hV] at hsupp
        simp only [hmem, ↓reduceIte] at hsupp
        exact hne_weights hsupp
      · rw [hsupp_of_finrank_two V hV]
        simp [hnot]
    rw [hEq, Finset.card_sdiff_of_subset hHyp₁_sub, hHyp₁_card, card_hypFinset]
    have h2c := two_mul_choose_two (Fintype.card F)
    have hc : Fintype.card F * (Fintype.card F - 1) / 2 = (Fintype.card F).choose 2 := by
      rw [← h2c, Nat.mul_div_cancel_left _ (by decide)]
    have hsq : Fintype.card F ^ 2 = 2 * (Fintype.card F).choose 2 + Fintype.card F := by
      rw [h2c]
      obtain ⟨d, hd⟩ : ∃ d, Fintype.card F = d + 3 := ⟨Fintype.card F - 3, by omega⟩
      rw [hd]
      have h1 : d + 3 - 1 = d + 2 := rfl
      rw [h1]
      ring
    have hnum : Fintype.card F ^ 2 + 3 * Fintype.card F + 2 =
        2 * ((Fintype.card F).choose 2 + 2 * Fintype.card F + 1) := by
      rw [hsq]
      ring
    rw [hc, hnum, Nat.mul_div_cancel_left _ (by decide), hsq]
    omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro V hV
    rw [mem_sigmaSubmoduleFinset] at hV
    rcases hV with ⟨hVdim, hsupp⟩
    rw [hsupp_of_finrank_two V hVdim] at hsupp
    split_ifs at hsupp <;> omega

/-- Combined formula for $A_w^{(i)}$ across $1 \le i \le 3$ and $1 \le w \le |F|(|F| - 1)$ when
$3 \le |F|$. -/
theorem bivariateSubcodeWeightCount_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : 3 ≤ Fintype.card F) {i w : ℕ} (hw : 1 ≤ w) :
    bivariateSubcodeWeightCount F i w =
      if i = 1 then bivariateWeightCount F w / (Fintype.card F - 1)
      else if w = Fintype.card F * (Fintype.card F - 1) - 2 ∧ i = 2 then
        Fintype.card F * (Fintype.card F - 1) / 2
      else if w = Fintype.card F * (Fintype.card F - 1) ∧ i = 2 then
        (Fintype.card F ^ 2 + 3 * Fintype.card F + 2) / 2
      else if w = Fintype.card F * (Fintype.card F - 1) ∧ i = 3 then 1
      else 0 := by
  have hw0 : w ≠ 0 := by omega
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [bivariateSubcodeWeightCount_zero]
    simp [hw0]
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [bivariateSubcodeWeightCount_one]
    simp [hw0]
  rcases eq_or_ne i 2 with rfl | hi2
  · rw [bivariateSubcodeWeightCount_two hq]
    simp
  rcases eq_or_ne i 3 with rfl | hi3
  · rw [bivariateSubcodeWeightCount_three hq]
    have hne :
        Fintype.card F * (Fintype.card F - 1) - 2 ≠ Fintype.card F * (Fintype.card F - 1) := by
      have hpos : 6 ≤ Fintype.card F * (Fintype.card F - 1) :=
        Nat.mul_le_mul hq (by omega : 2 ≤ Fintype.card F - 1)
      omega
    by_cases hw3 : w = Fintype.card F * (Fintype.card F - 1) <;> simp [hw3, hne.symm]
  · rw [bivariateSubcodeWeightCount_eq_zero_of_gt hq (by omega)]
    simp [hi1, hi2, hi3]

end Papers.arxiv_2201_01930
