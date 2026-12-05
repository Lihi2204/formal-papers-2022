module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping
   Xing, "A New Construction of Nonlinear Codes via Algebraic Function Fields",
   arXiv:2208.14569, https://arxiv.org/abs/2208.14569, DOI:
   https://doi.org/10.1109/tit.2023.3280345. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.EllipticMDS
public import PaperLib.InformationTheory.Coding.Propagation
public import PaperLib.NumberTheory.FunctionField.EllipticCount
public import Papers.arxiv_2208_14569.Preliminaries

/-!
# Zeta Functions, Coding Bounds, and AG Code Preliminaries (`arXiv:2208.14569`)

Formalization of Subsections 2.3--2.5 (`Zeta functions`, `Codes`, and `Algebraic geometry codes`,
compiled lines 299--388; the `\iffalse...\fi` block at lines 389--418 is uncompiled and omitted) of
Shu Liu, Liming Ma, Ting-Yi Wu, and Chaoping Xing, *A new construction of nonlinear codes via
algebraic function fields* (`arXiv:2208.14569v1`).

This module provides the Section 2.3--2.5 interfaces inside `namespace Papers.arxiv_2208_14569`
over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

1. **Zeta functions and effective divisor counts (`\label{lem:2.2}`)**:
   `intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_lpoly` and
   `effectiveDivisorCount_eq_sum_lpoly` expressing $A_i(F / \mathbb{F}_q)$ in terms of the
   coefficients of the $L$-polynomial $L_{F/\mathbb{F}_q}(t)$.
2. **Singleton bound (`\label{lem:2.3}`) and propagation rules (`\label{lem:2.4}`)**:
   `singleton_bound_finite`, `singleton_bound_finite_of_pairwise`, `singleton_bound_option`,
   `singleton_bound_option_of_pairwise`, `alphabetExtension_code`, `alphabetRestriction_code`, and
   `alphabetMultiplication_code`.
3. **Algebraic geometry codes, Hasse--Weil (Lemma 2.5, `\label{lem:2.6}`), Munuera (Lemma 2.6,
   `\label{lem:2.5}`), and genus-one rational place bound $N_q(1)$ (`\label{lem:2.7}`)**:
   `goppaEvalCode_dimension_and_distance`, `abs_closedPointCount_sub_le_two_mul_genus_mul_sqrt`,
   `elliptic_goppa_mds_length_gt_card_add_one`, and `maxRationalPlaceCount_genus_one`.

## Main declarations

* `Papers.arxiv_2208_14569.intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_lpoly`,
  `Papers.arxiv_2208_14569.effectiveDivisorCount_eq_sum_lpoly`.
* `Papers.arxiv_2208_14569.singleton_bound_finite`,
  `Papers.arxiv_2208_14569.singleton_bound_finite_of_pairwise`,
  `Papers.arxiv_2208_14569.singleton_bound_option`,
  `Papers.arxiv_2208_14569.singleton_bound_option_of_pairwise`.
* `Papers.arxiv_2208_14569.alphabetExtension_code`,
  `Papers.arxiv_2208_14569.alphabetRestriction_code`,
  `Papers.arxiv_2208_14569.alphabetMultiplication_code`.
* `Papers.arxiv_2208_14569.goppaEvalCode_dimension_and_distance`,
  `Papers.arxiv_2208_14569.abs_closedPointCount_sub_le_two_mul_genus_mul_sqrt`,
  `Papers.arxiv_2208_14569.elliptic_goppa_mds_length_gt_card_add_one`,
  `Papers.arxiv_2208_14569.maxRationalPlaceCount_genus_one`.

## Source correspondence

Compiled Subsections 2.3--2.5 (`\section{Preliminaries}\label{sec:2}`, lines 299--388 of
`main.tex`):

* Lemma 2.2 (`\label{lem:2.2}`, lines 307--318):
  `intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_lpoly`,
  `effectiveDivisorCount_eq_sum_lpoly`.
* Lemma 2.3 (`\label{lem:2.3}`, lines 325--338):
  `singleton_bound_finite`, `singleton_bound_option`.
* Lemma 2.4 (`\label{lem:2.4}`, lines 341--353):
  `alphabetExtension_code`, `alphabetRestriction_code`, `alphabetMultiplication_code`.
* Subsection 2.5 AG code parameters (lines 357--360):
  `goppaEvalCode_dimension_and_distance`.
* Lemma 2.5 (`\label{lem:2.6}`, lines 363--366):
  `abs_closedPointCount_sub_le_two_mul_genus_mul_sqrt`.
* Lemma 2.6 (`\label{lem:2.5}`, lines 374--376):
  `elliptic_goppa_mds_length_gt_card_add_one`.
* Lemma 2.7 (`\label{lem:2.7}`, lines 383--386):
  `maxRationalPlaceCount_genus_one`.
-/

public section

namespace Papers.arxiv_2208_14569

open scoped BigOperators
open Polynomial TauCeti Coding FunctionField

/-! ### 1. Zeta functions and Lemma 2.2 (`\label{lem:2.2}`) -/

section ZetaPreliminaries

/-- **Lemma 2.2 (integer form, `\label{lem:2.2}`)**: for an algebraic function field $F / k$ of
genus $g$ over an exact finite constant field $k$ of cardinality $q$,
$$(q - 1) A_i = \sum_{j = 0}^{\min(i, 2g)} (q^{i + 1 - j} - 1) a_j,$$
where $A_i$ is the number of effective divisors of degree $i$ and $a_j = [t^j] L_{F/k}(t)$. -/
theorem intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_lpoly
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (i : ℕ) :
    ((Nat.card k : ℤ) - 1) * (Divisor.effectiveDivisorCount k F i : ℤ) =
      ∑ j ∈ Finset.range (min i (2 * genus k F) + 1),
        ((Nat.card k : ℤ) ^ (i + 1 - j) - 1) * (zetaPolynomial k F).coeff j :=
  FunctionField.intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_zetaPolynomial hF hex i

/-- **Lemma 2.2 (`\label{lem:2.2}`)**: for an algebraic function field $F / k$ of genus $g$ over
an exact finite constant field $k$ of cardinality $q$,
$$A_i = \sum_{j = 0}^{\min(i, 2g)} \frac{q^{i + 1 - j} - 1}{q - 1} a_j.$$ -/
theorem effectiveDivisorCount_eq_sum_lpoly
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (i : ℕ) :
    (Divisor.effectiveDivisorCount k F i : ℝ) =
      ∑ j ∈ Finset.range (min i (2 * genus k F) + 1),
        (((Nat.card k : ℝ) ^ (i + 1 - j) - 1) / ((Nat.card k : ℝ) - 1)) *
          ((zetaPolynomial k F).coeff j : ℝ) := by
  rw [FunctionField.effectiveDivisorCount_eq_sum_zetaPolynomial hF hex i, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end ZetaPreliminaries

/-! ### 2. Singleton bound (`\label{lem:2.3}`) and propagation rules (`\label{lem:2.4}`) -/

section CodingPreliminaries

/-- **Lemma 2.3 (`\label{lem:2.3}`, general finite alphabet)**: for any finite alphabet $\alpha$
with $|\alpha| > 1$ and $1 \le d \le n$, any code $C \subseteq \alpha^n$ with minimum distance at
least $d$ satisfies $|C| \le |\alpha|^{n - d + 1}$. -/
theorem singleton_bound_finite {n d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 < Fintype.card α) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (C : Finset (Fin n → α)) (hdist : d ≤ (C : Set (Fin n → α)).hammingMinDist) :
    C.card ≤ Fintype.card α ^ (n - d + 1) := by
  have hd_pos : 0 < (C : Set (Fin n → α)).hammingMinDist := lt_of_lt_of_le hd1 hdist
  have hnt : (C : Set (Fin n → α)).Nontrivial := Set.hammingMinDist_pos_iff.mp hd_pos
  have hbound := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hnt
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_fin] at hbound
  have hα_pos : 0 < Fintype.card α := Nat.zero_lt_one.trans hα
  have hd_le_n : (C : Set (Fin n → α)).hammingMinDist ≤ n := by
    simpa only [Fintype.card_fin] using
      (Set.hammingMinDist_le_card (C := (C : Set (Fin n → α))))
  have hexp : n - (C : Set (Fin n → α)).hammingMinDist + 1 ≤ n - d + 1 := by omega
  exact hbound.trans (Nat.pow_le_pow_right hα_pos hexp)

/-- Pairwise-distance form of the Singleton bound allowing codes with $|C| \le 1$. -/
theorem singleton_bound_finite_of_pairwise {n d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 < Fintype.card α) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (C : Finset (Fin n → α))
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    C.card ≤ Fintype.card α ^ (n - d + 1) := by
  rcases le_or_gt C.card 1 with hle | hgt
  · have hα_pos : 1 ≤ Fintype.card α := by omega
    exact hle.trans (Nat.one_le_pow _ _ hα_pos)
  · have hnt : (C : Set (Fin n → α)).Nontrivial := Finset.one_lt_card_iff_nontrivial.mp hgt
    exact singleton_bound_finite hα hd1 hdn C ((Set.le_hammingMinDist_iff hnt).mpr hdist)

/-- **Lemma 2.3 (specialization to $\Sigma = \mathbb{F}_q \cup \{\infty\}$)**: for any finite
field $k$ of order $q$ and $1 \le d \le n$, any code $C \subseteq (\mathrm{Option}\; k)^n$ with
minimum distance at least $d$ satisfies $|C| \le (q + 1)^{n - d + 1}$. -/
theorem singleton_bound_option {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (C : Finset (Fin n → Option k))
    (hdist : d ≤ (C : Set (Fin n → Option k)).hammingMinDist) :
    C.card ≤ (Fintype.card k + 1) ^ (n - d + 1) := by
  have h1 : 1 < Fintype.card (Option k) := by
    rw [card_option_field]
    have hk : 1 < Fintype.card k := Fintype.one_lt_card
    omega
  rw [← card_option_field k]
  exact singleton_bound_finite h1 hd1 hdn C hdist

/-- Pairwise-distance specialization of `singleton_bound_option` allowing codes with $|C| \le 1$. -/
theorem singleton_bound_option_of_pairwise {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (C : Finset (Fin n → Option k))
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    C.card ≤ (Fintype.card k + 1) ^ (n - d + 1) := by
  have h1 : 1 < Fintype.card (Option k) := by
    rw [card_option_field]
    have hk : 1 < Fintype.card k := Fintype.one_lt_card
    omega
  rw [← card_option_field k]
  exact singleton_bound_finite_of_pairwise h1 hd1 hdn C hdist

/-- **Lemma 2.4(1) (`\label{lem:2.4}`, Alphabet extension)**: if $|A| \le |B|$, any code $C$ of
length $n$ over $A$ embeds as a code $C'$ of length $n$ over $B$ with the same cardinality and
minimum Hamming distance. -/
theorem alphabetExtension_code {n : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (hAB : Fintype.card A ≤ Fintype.card B) (C : Finset (Fin n → A)) :
    ∃ C' : Finset (Fin n → B),
      C'.card = C.card ∧
      (C' : Set (Fin n → B)).hammingMinDist = (C : Set (Fin n → A)).hammingMinDist :=
  Coding.exists_code_alphabetExtension hAB C

/-- **Lemma 2.4(2) (`\label{lem:2.4}`, Alphabet restriction)**: if $1 < |A| \le s$ and
$f : A \hookrightarrow \mathbb{Z}_s$, any code $C \subseteq \mathbb{Z}_s^n$ with pairwise distance
at least $d$ admits a restricted code $C' \subseteq A^n$ with $|C'| \ge |C| (|A| / s)^n$ and
pairwise distance $d' \ge d$ (with exact `hammingMinDist C' = d'` whenever $|C'| \ge 2$). -/
theorem alphabetRestriction_code {n s : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hA : 1 < Fintype.card A) (hs : Fintype.card A ≤ s) (f : A ↪ ZMod s)
    (C : Finset (Fin n → ZMod s)) (d : ℕ)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    ∃ (C' : Finset (Fin n → A)) (d' : ℕ),
      d ≤ d' ∧
      C.card * Fintype.card A ^ n ≤ C'.card * s ^ n ∧
      (C.card : ℝ) * ((Fintype.card A : ℝ) / (s : ℝ)) ^ n ≤ (C'.card : ℝ) ∧
      (∀ x ∈ C', ∀ y ∈ C', x ≠ y → d' ≤ hammingDist x y) ∧
      (2 ≤ C'.card → (C' : Set (Fin n → A)).hammingMinDist = d') := by
  obtain ⟨C', d', hdd', hnat, hreal, hpair, hmin⟩ :=
    Coding.exists_code_alphabetRestriction hA hs f C d hd
  rw [Fintype.card_fin] at hnat hreal
  exact ⟨C', d', hdd', hnat, hreal, hpair,
    fun h2 ↦ (hmin (Finset.one_lt_card_iff_nontrivial.mp h2)).symm⟩

/-- **Lemma 2.4(3) (`\label{lem:2.4}`, Alphabet multiplication)**: for $r, s > 1$ and nontrivial
codes $C_1 \subseteq \mathbb{Z}_r^n$ and $C_2 \subseteq \mathbb{Z}_s^n$, the product code
$C_1 + r C_2$ (`Coding.alphabetMulCode r s C₁ C₂`) over $\mathbb{Z}_{rs}$ has cardinality
$|C_1| |C_2|$ and minimum Hamming distance $\min(d(C_1), d(C_2))$. -/
theorem alphabetMultiplication_code {n r s : ℕ} (hr : 1 < r) (hs : 1 < s)
    {C₁ : Finset (Fin n → ZMod r)} {C₂ : Finset (Fin n → ZMod s)}
    (hC₁ : (C₁ : Set (Fin n → ZMod r)).Nontrivial)
    (hC₂ : (C₂ : Set (Fin n → ZMod s)).Nontrivial) :
    (Coding.alphabetMulCode r s C₁ C₂).card = C₁.card * C₂.card ∧
      (Coding.alphabetMulCode r s C₁ C₂ : Set (Fin n → ZMod (r * s))).hammingMinDist =
        min (C₁ : Set (Fin n → ZMod r)).hammingMinDist
          (C₂ : Set (Fin n → ZMod s)).hammingMinDist :=
  ⟨Coding.card_alphabetMulCode (by omega) (by omega) C₁ C₂,
    Coding.hammingMinDist_alphabetMulCode (by omega) (by omega) hC₁ hC₂⟩

end CodingPreliminaries

/-! ### 3. Algebraic geometry codes, Hasse--Weil, Munuera, and $N_q(1)$ -/

section AGPreliminaries

/-- **Functional AG code parameters (Subsection 2.5, lines 357--360)**: for distinct rational
places $P_1, \dots, P_n$ of $F / k$ and a divisor $G$ avoiding all $P_i$ with $\deg G < n$ and
$C(D, G) \neq \{0\}$, the evaluation code `Divisor.goppaEvalCode hP hG` has dimension
$k = \ell(G) \ge \deg G - g + 1$, minimum distance $d \ge n - \deg G$, and satisfies the
Riemann--Roch--Singleton sandwich $n - g + 1 \le k + d \le n + 1$. -/
theorem goppaEvalCode_dimension_and_distance
    {k F : Type*} [Field k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {n : ℕ} {P : Fin n → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hGlt : Divisor.degree G < n)
    (hne : Divisor.goppaEvalCode hP hG ≠ ⊥) :
    Module.finrank k (Divisor.goppaEvalCode hP hG) = G.dim ∧
      Divisor.degree G - (genus k F : ℤ) + 1 ≤
        (Module.finrank k (Divisor.goppaEvalCode hP hG) : ℤ) ∧
      (n : ℤ) - Divisor.degree G ≤
        ((Divisor.goppaEvalCode hP hG : Set (Fin n → k)).hammingMinDist : ℤ) ∧
      (n : ℤ) - (genus k F : ℤ) + 1 ≤
        (Module.finrank k (Divisor.goppaEvalCode hP hG) : ℤ) +
          ((Divisor.goppaEvalCode hP hG : Set (Fin n → k)).hammingMinDist : ℤ) ∧
      Module.finrank k (Divisor.goppaEvalCode hP hG) +
          (Divisor.goppaEvalCode hP hG : Set (Fin n → k)).hammingMinDist ≤ n + 1 := by
  have hlt_card : Divisor.degree G < Fintype.card (Fin n) := by
    rwa [Fintype.card_fin]
  have hdim := Divisor.finrank_goppaEvalCode_of_degree_lt hF hPinj hP hG hlt_card
  have hrr := Divisor.degree_add_one_sub_genus_le_dim hF G
  have hdist := Divisor.sub_degree_le_hammingMinDist_goppaEvalCode hF hPinj hP hG hne
  rw [Fintype.card_fin] at hdist
  obtain ⟨hsand_low, hsand_high⟩ :=
    Divisor.goppaEvalCode_singleton_sandwich hF hPinj hP hG hne hlt_card
  rw [Fintype.card_fin] at hsand_low hsand_high
  refine ⟨hdim, ?_, hdist, ?_, by omega⟩
  · rw [hdim]
    linarith
  · linarith

/-- **Lemma 2.5 (`\label{lem:2.6}`, Hasse--Weil bound)**: for any algebraic function field $F / k$
of genus $g$ over an exact finite constant field $k$ of cardinality $q$,
$$|N(F) - q - 1| \le 2 g \sqrt{q}.$$ -/
theorem abs_closedPointCount_sub_le_two_mul_genus_mul_sqrt
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(closedPointCount k F 1 : ℝ) - (Nat.card k : ℝ) - 1| ≤
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k) := by
  have hserre := abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul hF hex
  rw [← closedPointCount_def] at hserre
  have hsub : (closedPointCount k F 1 : ℝ) - (Nat.card k : ℝ) - 1 =
      (closedPointCount k F 1 : ℝ) - ((Nat.card k : ℝ) + 1) := by ring
  have hfloor : (Nat.sqrt (4 * Nat.card k) : ℝ) ≤ 2 * Real.sqrt (Nat.card k) := by
    rw [natSqrt_four_mul_eq_floor_two_sqrt]
    exact Nat.floor_le (by positivity)
  have hmul : (genus k F : ℝ) * (Nat.sqrt (4 * Nat.card k) : ℝ) ≤
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k) := by
    have hg : (0 : ℝ) ≤ genus k F := Nat.cast_nonneg _
    nlinarith
  rw [hsub]
  exact hserre.trans hmul

/-- **Lemma 2.6 (`\label{lem:2.5}`, Munuera's classification of nontrivial elliptic MDS codes)**:
if a nontrivial ($2 \le k \le n - 2$) elliptic functional Goppa MDS code over a finite field $k$ of
cardinality $q$ has length $n > q + 1$, then $q = 4$, $n = 6$, $\dim C = 3$, and the elliptic
function field has $9$ rational places. -/
theorem elliptic_goppa_mds_length_gt_card_add_one
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hGpos : 0 < Divisor.degree G) (hGlt : Divisor.degree G < n)
    (hGsupp : ∀ i, G.coeff (P i) = 0)
    (hMDS : IsMDS (Divisor.goppaEvalCode hP hGsupp))
    (hk2 : 2 ≤ Module.finrank k (Divisor.goppaEvalCode hP hGsupp))
    (hkn : Module.finrank k (Divisor.goppaEvalCode hP hGsupp) ≤ n - 2)
    (hn : Nat.card k + 1 < n) :
    Nat.card k = 4 ∧ n = 6 ∧ Module.finrank k (Divisor.goppaEvalCode hP hGsupp) = 3 ∧
      closedPointCount k F 1 = 9 :=
  PaperLib.FunctionField.goppaEvalCode_elliptic_isMDS_gt_card_add_one hF hex hg hPinj hP hGpos hGlt
    hGsupp hMDS hk2 hkn hn

/-- **Lemma 2.7 (`\label{lem:2.7}`, Deuring--Waterhouse formula for $N_q(1)$)**: for every prime
power $q$, the maximum number $N_q(1)$ (`FunctionField.maxRationalPlaceCount q 1`) of rational
places of a genus-one function field over $\mathbb{F}_q$ equals $q + \lfloor 2\sqrt{q} \rfloor$ if
$q$ is an exceptional prime power (`FunctionField.IsExceptionalPrimePower q`), and
$q + 1 + \lfloor 2\sqrt{q} \rfloor$ otherwise. -/
theorem maxRationalPlaceCount_genus_one {q : ℕ} (hq : IsPrimePow q) :
    maxRationalPlaceCount q 1 = ellipticMaxRationalPlaceBound q ∧
      (IsExceptionalPrimePower q → maxRationalPlaceCount q 1 = q + Nat.sqrt (4 * q)) ∧
      (¬ IsExceptionalPrimePower q → maxRationalPlaceCount q 1 = q + 1 + Nat.sqrt (4 * q)) := by
  have heq := FunctionField.maxRationalPlaceCount_one_eq_ellipticMaxRationalPlaceBound hq
  refine ⟨heq, fun hex ↦ ?_, fun hnex ↦ ?_⟩
  · rw [heq, FunctionField.ellipticMaxRationalPlaceBound_of_isExceptionalPrimePower hex]
  · rw [heq, FunctionField.ellipticMaxRationalPlaceBound_of_not_isExceptionalPrimePower hnex]

end AGPreliminaries

end Papers.arxiv_2208_14569
