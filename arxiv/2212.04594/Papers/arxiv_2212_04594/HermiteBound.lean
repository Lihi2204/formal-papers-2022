module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of a Certain Class of Spherical Designs", arXiv:2212.04594,
   https://arxiv.org/abs/2212.04594. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.HermiteCalculus.Interpolation
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Real

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Endpoint Hermite Interpolation Lower Bounds under Higher-Derivative Convexity

This module formalizes the univariate Hermite interpolation inequality on $[-1, 1]$ for extended
real-valued functions $g : \mathbb{R} \to \overline{\mathbb{R}}$ whose $L$-th derivative
($L = 2n - 2 - \nu$, $\nu \in \{0, 1\}$) is convex or strictly convex on $(-1, 1)$, together with
the affine chordal pullback calculus $t \mapsto 2 - 2t$ from $[0, 4]$ to $[-1, 1]$:

1. **Endpoint Hermite interpolating polynomial**: `endpointHermitePoly` constructs the unique
   polynomial $q \in \mathbb{R}[X]$ of degree at most $2n - 1 - \nu$ matching $g(t_i)$ at all $n$
   nodes $t_0 < \dots < t_{n-1}$ and $g'(t_i)$ at all nodes with $\nu \le i$.
2. **Global lower bound under higher-derivative convexity**:
   `hermite_le_of_convexOn_iteratedDeriv` proves $q(x) \le g(x)$ on $[-1, 1]$ when
   $g^{(2n - 2 - \nu)}$ is convex on $(-1, 1)$, and `hermite_lt_of_strictConvexOn_iteratedDeriv`
   proves $q(x) < g(x)$ off the nodes when $g^{(2n - 2 - \nu)}$ is strictly convex on $(-1, 1)$.
3. **Chordal pullback calculus ($t \mapsto 2 - 2t$)**: transfers continuity, boundary limits,
   iterated derivatives $g^{(k)}(t) = (-2)^k f^{(k)}(2 - 2t)$, even-order convexity, and odd-order
   concavity from $[0, 4]$ to $[-1, 1]$.

## Main declarations

* `Papers.arxiv_2212_04594.endpointHermitePoly`,
  `Papers.arxiv_2212_04594.endpointHermitePoly_def`,
  `Papers.arxiv_2212_04594.degree_endpointHermitePoly_lt`,
  `Papers.arxiv_2212_04594.natDegree_endpointHermitePoly_le`,
  `Papers.arxiv_2212_04594.eval_endpointHermitePoly`,
  `Papers.arxiv_2212_04594.eval_derivative_endpointHermitePoly`,
  `Papers.arxiv_2212_04594.eq_endpointHermitePoly_of_interp`.
* `Papers.arxiv_2212_04594.hermite_le_of_convexOn_iteratedDeriv`,
  `Papers.arxiv_2212_04594.hermite_lt_of_strictConvexOn_iteratedDeriv`,
  `Papers.arxiv_2212_04594.endpointHermitePoly_le_of_convexOn_iteratedDeriv`,
  `Papers.arxiv_2212_04594.endpointHermitePoly_lt_of_strictConvexOn_iteratedDeriv`.
* `Papers.arxiv_2212_04594.continuousOn_comp_two_sub_two_mul`,
  `Papers.arxiv_2212_04594.tendsto_comp_two_sub_two_mul_nhdsWithin_one`,
  `Papers.arxiv_2212_04594.ereal_comp_two_sub_two_mul_props`,
  `Papers.arxiv_2212_04594.iteratedDeriv_comp_two_sub_two_mul`,
  `Papers.arxiv_2212_04594.deriv_comp_two_sub_two_mul`,
  `Papers.arxiv_2212_04594.differentiableOn_iteratedDeriv_comp_two_sub_two_mul`,
  `Papers.arxiv_2212_04594.convexOn_iteratedDeriv_comp_two_sub_two_mul_of_even`,
  `Papers.arxiv_2212_04594.strictConvexOn_iteratedDeriv_comp_two_sub_two_mul_of_even`,
  `Papers.arxiv_2212_04594.convexOn_iteratedDeriv_comp_two_sub_two_mul_of_odd`,
  `Papers.arxiv_2212_04594.strictConvexOn_iteratedDeriv_comp_two_sub_two_mul_of_odd`.

## Source correspondence

* Formalizes results from `main.tex` (`arXiv:2212.04594`):
  - Section 6, Lemma 6.1 (, equations `\eqref{i3}` and `\eqref{i5}`):
    `endpointHermitePoly`, `eq_endpointHermitePoly_of_interp`,
    `hermite_le_of_convexOn_iteratedDeriv`, `hermite_lt_of_strictConvexOn_iteratedDeriv`.
  - Section 4 and Section 6 (, , pullback $g(t) = f(2 - 2t)$):
    `ereal_comp_two_sub_two_mul_props`, `iteratedDeriv_comp_two_sub_two_mul`,
    `convexOn_iteratedDeriv_comp_two_sub_two_mul_of_even`,
    `strictConvexOn_iteratedDeriv_comp_two_sub_two_mul_of_even`,
    `convexOn_iteratedDeriv_comp_two_sub_two_mul_of_odd`,
    `strictConvexOn_iteratedDeriv_comp_two_sub_two_mul_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04594

open Filter Polynomial Set
open scoped Topology

/-! ### 1. Endpoint Hermite Interpolating Polynomial -/

section EndpointHermitePoly

private noncomputable def nodalPoly (ν : ℕ) {n : ℕ} (t : Fin n → ℝ) : ℝ[X] :=
  ∏ i : Fin n, (X - C (t i)) ^ (if ν = 1 ∧ i.val = 0 then 1 else 2)

private lemma monic_nodalPoly (ν : ℕ) {n : ℕ} (t : Fin n → ℝ) : (nodalPoly ν t).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (t i)).pow _

private lemma natDegree_nodalPoly {ν n : ℕ} (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n)
    (t : Fin n → ℝ) : (nodalPoly ν t).natDegree = 2 * n - ν := by
  rw [nodalPoly, natDegree_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (t i)).pow _]
  have hsum : (∑ i : Fin n,
      ((X - C (t i)) ^ (if ν = 1 ∧ i.val = 0 then 1 else 2)).natDegree) =
      ∑ i : Fin n, (if ν = 1 ∧ i.val = 0 then 1 else 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [hsum]
  rcases hν with rfl | rfl
  · simp; omega
  · let i₀ : Fin n := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : (if (1 : ℕ) = 1 ∧ i₀.val = 0 then 1 else 2) = 1 := by simp [i₀]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (if (1 : ℕ) = 1 ∧ i.val = 0 then 1 else 2) =
        ∑ _i ∈ Finset.univ.erase i₀, 2 := Finset.sum_congr rfl fun i hi ↦ by
      have hval : i.val ≠ 0 := fun hv ↦ Finset.ne_of_mem_erase hi (Fin.ext hv)
      simp [hval]
    rw [h0, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_fin, smul_eq_mul]; omega

private lemma eval_nodalPoly (ν : ℕ) {n : ℕ} (t : Fin n → ℝ) (x : ℝ) :
    (nodalPoly ν t).eval x =
      ∏ i : Fin n, (x - t i) ^ (if ν = 1 ∧ i.val = 0 then 1 else 2) := by
  rw [nodalPoly, eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [eval_pow, eval_sub, eval_X, eval_C]

private lemma X_sub_C_dvd_nodalPoly (ν : ℕ) {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    X - C (t i) ∣ nodalPoly ν t := by
  have he : 1 ≤ (if ν = 1 ∧ i.val = 0 then 1 else 2) := by split_ifs <;> omega
  have hdvd := pow_dvd_pow (X - C (t i)) he
  rw [pow_one] at hdvd
  exact hdvd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

private lemma X_sub_C_sq_dvd_nodalPoly {ν n : ℕ} (t : Fin n → ℝ) {i : Fin n} (hi : ν ≤ i.val) :
    (X - C (t i)) ^ 2 ∣ nodalPoly ν t := by
  have hcond : ¬ (ν = 1 ∧ i.val = 0) := by omega
  have hdvd := Finset.dvd_prod_of_mem
    (fun k : Fin n ↦ (X - C (t k)) ^ (if ν = 1 ∧ k.val = 0 then 1 else 2)) (Finset.mem_univ i)
  simpa [nodalPoly, hcond] using hdvd

private lemma eval_nodalPoly_self (ν : ℕ) {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    (nodalPoly ν t).eval (t i) = 0 :=
  eval_eq_zero_of_dvd_of_eval_eq_zero (X_sub_C_dvd_nodalPoly ν t i) (by simp)

private lemma eval_derivative_nodalPoly_self {ν n : ℕ} (t : Fin n → ℝ) {i : Fin n}
    (hi : ν ≤ i.val) : (nodalPoly ν t).derivative.eval (t i) = 0 := by
  obtain ⟨r, hr⟩ := X_sub_C_sq_dvd_nodalPoly t hi
  simpa [sq, mul_assoc, derivative_mul] using congrArg (eval (t i) ∘ derivative) hr

private lemma X_sub_C_sq_dvd_of_eval_eq_zero {p : ℝ[X]} {a : ℝ} (h0 : p.eval a = 0)
    (h1 : p.derivative.eval a = 0) : (X - C a) ^ 2 ∣ p := by
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr h0
  have hr0 : r.eval a = 0 := by
    simpa [derivative_mul, h1] using (congrArg (eval a ∘ derivative) hr).symm
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hr0
  exact ⟨s, by rw [hr, hs]; ring⟩

/-- The Hermite interpolating polynomial of degree at most $2n - 1 - \nu$ associated with nodes
$t : \mathrm{Fin}\,n \to \mathbb{R}$ and target function $g : \mathbb{R} \to \mathbb{R}$, matching
$g(t_i)$ for all $i$ and matching $g'(t_i)$ for all $i$ with $\nu \le i$ (and also at $i = 0$ when
$\nu \ne 1$). -/
noncomputable def endpointHermitePoly (ν : ℕ) {n : ℕ} (t : Fin n → ℝ) (g : ℝ → ℝ) : ℝ[X] :=
  PaperLib.Polynomial.hermiteInterpolant
    (∏ i : Fin n, (X - C (t i)) ^ (if ν = 1 ∧ i.val = 0 then 1 else 2))
    (fun μ j ↦ iteratedDeriv j g μ)

/-- Definitional unfolding of `endpointHermitePoly` in terms of `hermiteInterpolant`. -/
theorem endpointHermitePoly_def (ν : ℕ) {n : ℕ} (t : Fin n → ℝ) (g : ℝ → ℝ) :
    endpointHermitePoly ν t g =
      PaperLib.Polynomial.hermiteInterpolant
        (∏ i : Fin n, (X - C (t i)) ^ (if ν = 1 ∧ i.val = 0 then 1 else 2))
        (fun μ j ↦ iteratedDeriv j g μ) := by
  rfl

/-- For $\nu \in \{0, 1\}$ and $1 + \nu \le n$, `endpointHermitePoly ν t g` has degree strictly less
than $2n - \nu$. -/
theorem degree_endpointHermitePoly_lt {ν n : ℕ} (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n)
    (t : Fin n → ℝ) (g : ℝ → ℝ) :
    (endpointHermitePoly ν t g).degree < ((2 * n - ν : ℕ) : WithBot ℕ) := by
  have hm := monic_nodalPoly ν t
  have hlt :=
    PaperLib.Polynomial.degree_hermiteInterpolant_lt hm (fun μ j ↦ iteratedDeriv j g μ)
  rwa [degree_eq_natDegree hm.ne_zero, natDegree_nodalPoly hν hn t] at hlt

/-- For $\nu \in \{0, 1\}$ and $1 + \nu \le n$, `endpointHermitePoly ν t g` has `natDegree` at most
$2n - 1 - \nu$. -/
theorem natDegree_endpointHermitePoly_le {ν n : ℕ} (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n)
    (t : Fin n → ℝ) (g : ℝ → ℝ) :
    (endpointHermitePoly ν t g).natDegree ≤ 2 * n - 1 - ν := by
  rcases eq_or_ne (endpointHermitePoly ν t g) 0 with h0 | h0
  · simp [h0]
  · have hlt := degree_endpointHermitePoly_lt hν hn t g
    rw [degree_eq_natDegree h0, Nat.cast_lt] at hlt
    omega

/-- At every node $t_i$, `endpointHermitePoly ν t g` evaluates to $g(t_i)$. -/
@[simp]
theorem eval_endpointHermitePoly (ν : ℕ) {n : ℕ} (t : Fin n → ℝ) (g : ℝ → ℝ) (i : Fin n) :
    (endpointHermitePoly ν t g).eval (t i) = g (t i) := by
  have hm := monic_nodalPoly ν t
  have hdvd : (X - C (t i)) ^ 1 ∣ nodalPoly ν t := by simpa using X_sub_C_dvd_nodalPoly ν t i
  have hmult : 0 < (nodalPoly ν t).rootMultiplicity (t i) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_rootMultiplicity_iff hm.ne_zero).mpr hdvd)
  have hev := PaperLib.Polynomial.iteratedDeriv_eval_hermiteInterpolant hm
    (fun μ j ↦ iteratedDeriv j g μ) (μ := t i) (j := 0) hmult
  simpa [endpointHermitePoly_def, nodalPoly] using hev

/-- At every node $t_i$ with $\nu \le i$, the formal derivative of `endpointHermitePoly ν t g`
evaluates to $\mathrm{deriv}\,g\,(t_i)$. -/
theorem eval_derivative_endpointHermitePoly {ν n : ℕ} (t : Fin n → ℝ) (g : ℝ → ℝ)
    (i : Fin n) (hi : ν ≤ i.val) :
    (endpointHermitePoly ν t g).derivative.eval (t i) = deriv g (t i) := by
  have hm := monic_nodalPoly ν t
  have hdvd : (X - C (t i)) ^ 2 ∣ nodalPoly ν t := X_sub_C_sq_dvd_nodalPoly t hi
  have hmult : 1 < (nodalPoly ν t).rootMultiplicity (t i) :=
    Nat.lt_of_lt_of_le (by omega) ((le_rootMultiplicity_iff hm.ne_zero).mpr hdvd)
  have hev := PaperLib.Polynomial.iteratedDeriv_eval_hermiteInterpolant hm
    (fun μ j ↦ iteratedDeriv j g μ) (μ := t i) (j := 1) hmult
  rw [Polynomial.iteratedDeriv, Function.iterate_one, iteratedDeriv_one] at hev
  exact hev

/-- Uniqueness of the endpoint Hermite interpolating polynomial: for $\nu \in \{0, 1\}$,
$1 + \nu \le n$, and strictly increasing nodes $t : \mathrm{Fin}\,n \to \mathbb{R}$, any polynomial
$q \in \mathbb{R}[X]$ of `natDegree` at most $2n - 1 - \nu$ satisfying $q(t_i) = g(t_i)$ for all $i$
and $q'(t_i) = \mathrm{deriv}\,g\,(t_i)$ for all $\nu \le i$ equals `endpointHermitePoly ν t g`. -/
theorem eq_endpointHermitePoly_of_interp {ν n : ℕ} (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n)
    {t : Fin n → ℝ} (ht_mono : StrictMono t) {g : ℝ → ℝ} {q : ℝ[X]}
    (hq_deg : q.natDegree ≤ 2 * n - 1 - ν)
    (hq_val : ∀ i : Fin n, q.eval (t i) = g (t i))
    (hq_deriv : ∀ i : Fin n, ν ≤ i.val → q.derivative.eval (t i) = deriv g (t i)) :
    q = endpointHermitePoly ν t g := by
  let p := q - endpointHermitePoly ν t g
  have hcop : Set.Pairwise (↑(Finset.univ : Finset (Fin n))) fun i j ↦
      IsCoprime ((X - C (t i)) ^ (if ν = 1 ∧ i.val = 0 then 1 else 2))
        ((X - C (t j)) ^ (if ν = 1 ∧ j.val = 0 then 1 else 2)) :=
    fun i _ j _ hij ↦
      (isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (ht_mono.injective.ne hij)).isUnit).pow
  have hdvd : nodalPoly ν t ∣ p := by
    refine Finset.prod_dvd_of_coprime hcop fun i _ ↦ ?_
    have hp0 : p.eval (t i) = 0 := by simp [p, hq_val i]
    split_ifs with hcond
    · simpa using dvd_iff_isRoot.mpr hp0
    · have hi : ν ≤ i.val := by omega
      have hp1 : p.derivative.eval (t i) = 0 := by
        simp [p, hq_deriv i hi, eval_derivative_endpointHermitePoly t g i hi]
      exact X_sub_C_sq_dvd_of_eval_eq_zero hp0 hp1
  have hm := monic_nodalPoly ν t
  have hM_deg : (nodalPoly ν t).degree = ((2 * n - ν : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, natDegree_nodalPoly hν hn t]
  have hq_lt : q.degree < (nodalPoly ν t).degree := by
    rw [hM_deg]
    have hlt_nat : q.natDegree < 2 * n - ν := by omega
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hlt_nat)
  have he_lt : (endpointHermitePoly ν t g).degree < (nodalPoly ν t).degree := by
    rw [hM_deg]
    exact degree_endpointHermitePoly_lt hν hn t g
  have hp_lt : p.degree < (nodalPoly ν t).degree :=
    (degree_sub_le _ _).trans_lt (max_lt hq_lt he_lt)
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd hp_lt)

end EndpointHermitePoly

/-! ### 2. Global Lower Bound on $[-1, 1]$ under Convexity of $g^{(2n - 2 - \nu)}$ -/

section HermiteBound

private lemma node_mem_Ico {ν n : ℕ} (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n)
    {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_upper : t ⟨n - 1, by omega⟩ < 1)
    (ht_lower₀ : ν = 0 → -1 < t ⟨0, by omega⟩) (ht_lower₁ : ν = 1 → t ⟨0, by omega⟩ = -1)
    (i : Fin n) : t i ∈ Ico (-1 : ℝ) 1 := by
  have h0_le : t ⟨0, by omega⟩ ≤ t i := ht_mono.monotone (Fin.le_def.mpr (Nat.zero_le i.val))
  have hi_le : t i ≤ t ⟨n - 1, by omega⟩ :=
    ht_mono.monotone (Fin.le_def.mpr (show i.val ≤ n - 1 by omega))
  refine ⟨?_, hi_le.trans_lt ht_upper⟩
  rcases hν with rfl | rfl
  · exact (ht_lower₀ rfl).le.trans h0_le
  · exact (ht_lower₁ rfl).symm.le.trans h0_le

private lemma node_mem_Ioo_of_le {ν n : ℕ} (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n)
    {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_upper : t ⟨n - 1, by omega⟩ < 1)
    (ht_lower₀ : ν = 0 → -1 < t ⟨0, by omega⟩) (ht_lower₁ : ν = 1 → t ⟨0, by omega⟩ = -1)
    {i : Fin n} (hi : ν ≤ i.val) : t i ∈ Ioo (-1 : ℝ) 1 := by
  have hi_lt : t i < 1 :=
    (ht_mono.monotone (Fin.le_def.mpr (show i.val ≤ n - 1 by omega))).trans_lt ht_upper
  refine ⟨?_, hi_lt⟩
  rcases hν with rfl | rfl
  · exact (ht_lower₀ rfl).trans_le (ht_mono.monotone (Fin.le_def.mpr (Nat.zero_le i.val)))
  · have hpos : (⟨0, by omega⟩ : Fin n) < i := Fin.lt_def.mpr (show 0 < i.val by omega)
    exact (ht_lower₁ rfl) ▸ ht_mono hpos

private lemma eval_nodalPoly_pos {ν n : ℕ} (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n)
    {t : Fin n → ℝ} (ht_lower₁ : ν = 1 → t ⟨0, by omega⟩ = -1)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hx_not : x ∉ range t) :
    0 < (nodalPoly ν t).eval x := by
  rw [eval_nodalPoly]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hne : x ≠ t i := fun heq ↦ hx_not ⟨i, heq.symm⟩
  split_ifs with hcond
  · obtain ⟨rfl, hi0⟩ := hcond
    have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, ht_lower₁ rfl, pow_one]
    have hx_gt : -1 < x := lt_of_le_of_ne hx.1 fun h ↦ hne (by rw [← h, hi_eq, ht_lower₁ rfl])
    linarith
  · exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)

private lemma continuousOn_toReal_Icc_max {g : ℝ → EReal} (hg_one_ne_bot : g 1 ≠ ⊥)
    (hg_fin : ∀ x ∈ Ico (-1 : ℝ) 1, g x ≠ ⊥ ∧ g x ≠ ⊤) (hg_cont : ContinuousOn g (Ico (-1 : ℝ) 1))
    (hg_lim : Tendsto g (𝓝[<] 1) (𝓝 (g 1))) {R : ℝ} (hR_le : R ≤ 1) (hR_top : R = 1 → g 1 ≠ ⊤) :
    ContinuousOn (fun x ↦ (g x).toReal) (Icc (-1 : ℝ) R) := by
  have hIco : ContinuousOn (fun x ↦ (g x).toReal) (Ico (-1 : ℝ) 1) :=
    EReal.continuousOn_toReal.comp hg_cont fun x hx ↦ by
      simp [(hg_fin x hx).1, (hg_fin x hx).2]
  rcases lt_or_eq_of_le hR_le with hR_lt | rfl
  · exact hIco.mono fun y hy ↦ ⟨hy.1, hy.2.trans_lt hR_lt⟩
  · intro y hy
    rcases lt_or_eq_of_le hy.2 with hy_lt | rfl
    · refine (hIco y ⟨hy.1, hy_lt⟩).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio 1, Iio_mem_nhds hy_lt, fun z ⟨hz1, hz2⟩ ↦ ⟨hz2.1, hz1⟩⟩
    · have hIic_eq : Iic (1 : ℝ) = insert 1 (Iio 1) := by ext z; simp [le_iff_eq_or_lt]
      have hIic : ContinuousWithinAt (fun x ↦ (g x).toReal) (Iic 1) 1 := by
        rw [ContinuousWithinAt, hIic_eq, nhdsWithin_insert, tendsto_sup]
        exact ⟨tendsto_pure_nhds _ _,
          (EReal.tendsto_toReal (hR_top rfl) hg_one_ne_bot).comp hg_lim⟩
      exact hIic.mono Icc_subset_Iic_self

private lemma eval_eq_tangent_of_natDegree_le_one {q : ℝ[X]} (hq : q.natDegree ≤ 1)
    (t₀ u : ℝ) : q.eval u = q.eval t₀ + q.derivative.eval t₀ * (u - t₀) := by
  rw [eq_X_add_C_of_natDegree_le_one hq]
  simp only [eval_add, eval_mul, eval_C, eval_X, derivative_add, derivative_mul,
    derivative_C, derivative_X, zero_mul, mul_one, add_zero, eval_zero]
  ring

private lemma ge_of_Ioo_left {ψ : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt ψ (Icc a b) a) (hge : ∀ u ∈ Ioo a b, c ≤ ψ u) : c ≤ ψ a := by
  have hne : (𝓝[Ioo a b] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩)
  exact ge_of_tendsto (hcont.mono Ioo_subset_Icc_self) (eventually_nhdsWithin_of_forall hge)

private lemma ge_of_Ioo_right {ψ : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt ψ (Icc a b) b) (hge : ∀ u ∈ Ioo a b, c ≤ ψ u) : c ≤ ψ b := by
  have hne : (𝓝[Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)
  exact ge_of_tendsto (hcont.mono Ioo_subset_Icc_self) (eventually_nhdsWithin_of_forall hge)

private lemma tangent_le_of_convexOn {φ : ℝ → ℝ} {t₀ R x : ℝ}
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) R) (hR_le : R ≤ 1) (ht₀_le_R : t₀ ≤ R)
    (hcont : ContinuousOn φ (Icc (-1 : ℝ) R)) (hdiff : DifferentiableAt ℝ φ t₀)
    (hconv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) φ) :
    φ t₀ + deriv φ t₀ * (x - t₀) ≤ φ x := by
  let ψ : ℝ → ℝ := fun u ↦ φ u - (φ t₀ + deriv φ t₀ * (u - t₀))
  have hψ_cont : ContinuousOn ψ (Icc (-1 : ℝ) R) := hcont.sub (by fun_prop)
  have hinter : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ ψ u := fun u hu ↦ by
    dsimp only [ψ]
    rcases lt_trichotomy u t₀ with hut | rfl | htu
    · have hsl := hconv.slope_le_deriv hu ht₀ hut hdiff
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hut)] at hsl; linarith
    · linarith
    · have hsl := hconv.deriv_le_slope ht₀ hu htu hdiff
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htu)] at hsl; linarith
  suffices 0 ≤ ψ x by dsimp only [ψ] at this; linarith
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · exact ge_of_Ioo_left ht₀.1
      ((hψ_cont.mono (Icc_subset_Icc_right ht₀_le_R)) (-1) ⟨le_rfl, ht₀.1.le⟩)
      fun u hu ↦ hinter u ⟨hu.1, hu.2.trans ht₀.2⟩
  · rcases lt_or_eq_of_le (hx.2.trans hR_le) with hx_lt | rfl
    · exact hinter x ⟨hx_gt, hx_lt⟩
    · obtain rfl : R = 1 := le_antisymm hR_le hx.2
      exact ge_of_Ioo_right ht₀.2
        ((hψ_cont.mono (Icc_subset_Icc_left ht₀.1.le)) 1 ⟨ht₀.2.le, le_rfl⟩)
        fun u hu ↦ hinter u ⟨ht₀.1.trans hu.1, hu.2⟩

private lemma sub_tangent_ge_of_comb {φ : ℝ → ℝ} {t₀ m u θ : ℝ}
    (hconv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) φ) (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hθ0 : 0 < θ) (hθ1 : 0 < 1 - θ)
    (hcomb : θ * u + (1 - θ) * t₀ = m)
    (hm_pos : 0 < φ m - (φ t₀ + deriv φ t₀ * (m - t₀))) :
    φ m - (φ t₀ + deriv φ t₀ * (m - t₀)) ≤ φ u - (φ t₀ + deriv φ t₀ * (u - t₀)) := by
  have hcvx := hconv.2 hu ht₀ hθ0.le hθ1.le (by linarith)
  simp only [smul_eq_mul, hcomb] at hcvx
  have hlin : θ * φ u + (1 - θ) * φ t₀ - (φ t₀ + deriv φ t₀ * (m - t₀)) =
      θ * (φ u - (φ t₀ + deriv φ t₀ * (u - t₀))) := by rw [← hcomb]; ring
  have hψ_ineq : φ m - (φ t₀ + deriv φ t₀ * (m - t₀)) ≤
      θ * (φ u - (φ t₀ + deriv φ t₀ * (u - t₀))) := by linarith
  have hψu_pos : 0 < φ u - (φ t₀ + deriv φ t₀ * (u - t₀)) := by
    by_contra hnp
    have := mul_nonpos_of_nonneg_of_nonpos hθ0.le (not_lt.mp hnp)
    linarith
  nlinarith

private lemma tangent_lt_of_strictConvexOn {φ : ℝ → ℝ} {t₀ R x : ℝ}
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) R) (hx_ne : x ≠ t₀)
    (hR_le : R ≤ 1) (ht₀_le_R : t₀ ≤ R) (hcont : ContinuousOn φ (Icc (-1 : ℝ) R))
    (hdiff : DifferentiableAt ℝ φ t₀) (hconv : StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) φ) :
    φ t₀ + deriv φ t₀ * (x - t₀) < φ x := by
  let ψ : ℝ → ℝ := fun u ↦ φ u - (φ t₀ + deriv φ t₀ * (u - t₀))
  have hψ_inter : ∀ u ∈ Ioo (-1 : ℝ) 1, u ≠ t₀ → 0 < ψ u := fun u hu hne ↦ by
    dsimp only [ψ]
    rcases lt_trichotomy u t₀ with hut | rfl | htu
    · have hsl := hconv.slope_lt_deriv hu ht₀ hut hdiff
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hut)] at hsl; linarith
    · exact (hne rfl).elim
    · have hsl := hconv.deriv_lt_slope ht₀ hu htu hdiff
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr htu)] at hsl; linarith
  have hψ_cont : ContinuousOn ψ (Icc (-1 : ℝ) R) := hcont.sub (by fun_prop)
  suffices 0 < ψ x by dsimp only [ψ] at this; linarith
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · set s := (-1 + t₀) / 2 with hs_def
    have hs_mem : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have hs_lt_t₀ : s < t₀ := by linarith [ht₀.1]
    have hδ : 0 < ψ s := hψ_inter s hs_mem hs_lt_t₀.ne
    refine hδ.trans_le (ge_of_Ioo_left hs_mem.1
      ((hψ_cont.mono (Icc_subset_Icc_right (hs_lt_t₀.le.trans ht₀_le_R))) (-1)
        ⟨le_rfl, hs_mem.1.le⟩) fun u hu ↦ ?_)
    set θ := (t₀ - s) / (t₀ - u) with hθ_def
    have htu : 0 < t₀ - u := by linarith [hu.2]
    have h1θ : 1 - θ = (s - u) / (t₀ - u) := by rw [hθ_def]; field_simp; ring
    exact sub_tangent_ge_of_comb hconv.convexOn ht₀ ⟨hu.1, hu.2.trans hs_mem.2⟩
      (div_pos (by linarith) htu) (h1θ ▸ div_pos (by linarith [hu.2]) htu)
      (by field_simp; ring) hδ
  · rcases lt_or_eq_of_le (hx.2.trans hR_le) with hx_lt | rfl
    · exact hψ_inter x ⟨hx_gt, hx_lt⟩ hx_ne
    · obtain rfl : R = 1 := le_antisymm hR_le hx.2
      set s' := (t₀ + 1) / 2 with hs'_def
      have hs'_mem : s' ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
      have ht₀_lt_s' : t₀ < s' := by linarith [ht₀.2]
      have hδ' : 0 < ψ s' := hψ_inter s' hs'_mem ht₀_lt_s'.ne'
      refine hδ'.trans_le (ge_of_Ioo_right hs'_mem.2
        ((hψ_cont.mono (Icc_subset_Icc_left hs'_mem.1.le)) 1 ⟨hs'_mem.2.le, le_rfl⟩)
        fun u hu ↦ ?_)
      set θ := (s' - t₀) / (u - t₀) with hθ_def
      have hut : 0 < u - t₀ := by linarith [hu.1]
      have h1θ : 1 - θ = (u - s') / (u - t₀) := by rw [hθ_def]; field_simp; ring
      exact sub_tangent_ge_of_comb hconv.convexOn ht₀ ⟨hs'_mem.1.trans hu.1, hu.2⟩
        (div_pos (by linarith) hut) (h1θ ▸ div_pos (by linarith [hu.1]) hut)
        (by field_simp; ring) hδ'

private lemma iteratedDeriv_sub_eval_poly {L : ℕ} {φ : ℝ → ℝ}
    (hdiff : ∀ k < L, DifferentiableOn ℝ (iteratedDeriv k φ) (Ioo (-1 : ℝ) 1))
    (p : ℝ[X]) {k : ℕ} (hk : k ≤ L) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    iteratedDeriv k (fun v ↦ φ v - p.eval v) u =
      iteratedDeriv k φ u - (derivative^[k] p).eval u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < L := Nat.lt_of_succ_le hk
    have heq : (iteratedDeriv k fun v ↦ φ v - p.eval v) =ᶠ[𝓝 u]
        (iteratedDeriv k φ - fun v ↦ (derivative^[k] p).eval v) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact ih hk_lt.le hv
    have hd_φ : DifferentiableAt ℝ (iteratedDeriv k φ) u :=
      (hdiff k hk_lt u hu).differentiableAt (isOpen_Ioo.mem_nhds hu)
    have hd_p : DifferentiableAt ℝ (fun v ↦ (derivative^[k] p).eval v) u :=
      (derivative^[k] p).differentiableAt
    rw [iteratedDeriv_succ, heq.deriv_eq, deriv_sub hd_φ hd_p, ← iteratedDeriv_succ,
      Polynomial.deriv, Function.iterate_succ_apply']

private lemma rolle_step_Ioo {m : ℕ} {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Ioo (-1 : ℝ) 1))
    {w : Fin (m + 1) → ℝ} (hw_mono : StrictMono w)
    (hw_mem : ∀ i, w i ∈ Ioo (-1 : ℝ) 1) (hw_zero : ∀ i, φ (w i) = 0) :
    ∃ w' : Fin m → ℝ, StrictMono w' ∧ (∀ i, w' i ∈ Ioo (-1 : ℝ) 1) ∧
      ∀ i, deriv φ (w' i) = 0 := by
  have hex : ∀ i : Fin m, ∃ c ∈ Ioo (w i.castSucc) (w i.succ), deriv φ c = 0 := fun i ↦
    exists_deriv_eq_zero (hw_mono i.castSucc_lt_succ)
      (hcont.mono fun z hz ↦
        ⟨(hw_mem i.castSucc).1.trans_le hz.1, hz.2.trans_lt (hw_mem i.succ).2⟩)
      ((hw_zero i.castSucc).trans (hw_zero i.succ).symm)
  choose w' hw'_mem hw'_zero using hex
  refine ⟨w', fun i j hij ↦ ((hw'_mem i).2.trans_le
    (hw_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans (hw'_mem j).1,
    fun i ↦ ⟨(hw_mem i.castSucc).1.trans (hw'_mem i).1, (hw'_mem i).2.trans (hw_mem i.succ).2⟩,
    hw'_zero⟩

private lemma rolle_iteratedDeriv_Ioo {L : ℕ} {τ : ℝ → ℝ}
    (hcont : ∀ k, 1 ≤ k → k < L → ContinuousOn (iteratedDeriv k τ) (Ioo (-1 : ℝ) 1)) :
    ∀ d : ℕ, 1 + d ≤ L → ∀ w : Fin (L + 2 - d) → ℝ, StrictMono w →
      (∀ i, w i ∈ Ioo (-1 : ℝ) 1) → (∀ i, iteratedDeriv (1 + d) τ (w i) = 0) →
      ∃ u : Fin 3 → ℝ, StrictMono u ∧ (∀ i, u i ∈ Ioo (-1 : ℝ) 1) ∧
        ∀ i, iteratedDeriv L τ (u i) = 0 := by
  intro d hd
  induction hrem : L - (1 + d) generalizing d with
  | zero =>
    intro w hw_mono hw_mem hw_zero
    have hd_eq : 1 + d = L := by omega
    have hlen : L + 2 - d = 3 := by omega
    refine ⟨fun i ↦ w (i.cast hlen.symm), fun _ _ hij ↦ hw_mono (by simpa using hij),
      fun _ ↦ hw_mem _, fun i ↦ ?_⟩
    have hz := hw_zero (i.cast hlen.symm); rwa [hd_eq] at hz
  | succ r ih =>
    intro w hw_mono hw_mem hw_zero
    have hk_lt : 1 + d < L := by omega
    have hlen : L + 2 - d = (L + 2 - (d + 1)) + 1 := by omega
    let w_cast : Fin ((L + 2 - (d + 1)) + 1) → ℝ := fun i ↦ w (i.cast hlen.symm)
    obtain ⟨w', hw'_mono, hw'_mem, hw'_zero⟩ :=
      rolle_step_Ioo (hcont (1 + d) (by omega) hk_lt)
        (fun _ _ hij ↦ hw_mono (by simpa using hij) : StrictMono w_cast)
        (fun _ ↦ hw_mem _) (fun _ ↦ hw_zero _)
    refine ih (d + 1) (by omega) (by omega) w' hw'_mono hw'_mem fun i ↦ ?_
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, iteratedDeriv_succ]; exact hw'_zero i

private lemma eval_quadratic_of_natDegree_le_two {P : ℝ[X]} (hP : P.natDegree ≤ 2) (u : ℝ) :
    P.eval u = P.coeff 2 * u ^ 2 + P.coeff 1 * u + P.coeff 0 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]; simp [Finset.sum_range_succ, sq]; ring

private lemma exists_three_points_quadratic_interp {ν n : ℕ}
    (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n) (hL : 1 ≤ 2 * n - 2 - ν)
    {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_upper : t ⟨n - 1, by omega⟩ < 1)
    (ht_lower₀ : ν = 0 → -1 < t ⟨0, by omega⟩) (ht_lower₁ : ν = 1 → t ⟨0, by omega⟩ = -1)
    {φ : ℝ → ℝ} {R x : ℝ} (hR_le : R ≤ 1) (hx_mem : x ∈ Icc (-1 : ℝ) R) (hx_not : x ∉ range t)
    (ht_le_R : ∀ i, t i ≤ R) (hcont : ContinuousOn φ (Icc (-1 : ℝ) R))
    (hdiff : ∀ k < 2 * n - 2 - ν, DifferentiableOn ℝ (iteratedDeriv k φ) (Ioo (-1 : ℝ) 1))
    {q : ℝ[X]} (hq_deg : q.natDegree ≤ 2 * n - 1 - ν) (hq_val : ∀ i : Fin n, q.eval (t i) = φ (t i))
    (hq_deriv : ∀ i : Fin n, ν ≤ i.val → q.derivative.eval (t i) = deriv φ (t i)) :
    ∃ u₀ u₂ θ C_pos : ℝ, u₀ ∈ Ioo (-1 : ℝ) 1 ∧ u₂ ∈ Ioo (-1 : ℝ) 1 ∧ u₀ < u₂ ∧
      0 < θ ∧ 0 < 1 - θ ∧ 0 < C_pos ∧
      (1 - θ) * iteratedDeriv (2 * n - 2 - ν) φ u₀ +
        θ * iteratedDeriv (2 * n - 2 - ν) φ u₂ -
        iteratedDeriv (2 * n - 2 - ν) φ ((1 - θ) * u₀ + θ * u₂) =
        (φ x - q.eval x) * C_pos := by
  classical
  set L := 2 * n - 2 - ν
  set W := nodalPoly ν t
  have hx_Icc1 : x ∈ Icc (-1 : ℝ) 1 := ⟨hx_mem.1, hx_mem.2.trans hR_le⟩
  have hW_pos : 0 < W.eval x := eval_nodalPoly_pos hν hn ht_lower₁ hx_Icc1 hx_not
  set b := (φ x - q.eval x) / W.eval x
  let h : ℝ[X] := q + C b * W
  let τ : ℝ → ℝ := fun v ↦ φ v - h.eval v
  have hτ_x : τ x = 0 := by
    dsimp only [τ, h, b]; rw [eval_add, eval_mul, eval_C, div_mul_cancel₀ _ hW_pos.ne']; ring
  have hτ_t : ∀ i : Fin n, τ (t i) = 0 := fun i ↦ by
    dsimp only [τ, h]
    rw [eval_add, eval_mul, eval_C, eval_nodalPoly_self ν t i, mul_zero, add_zero, hq_val i,
      sub_self]
  have hτ_cont : ContinuousOn τ (Icc (-1 : ℝ) R) :=
    hcont.sub h.differentiable.continuous.continuousOn
  let T_fin : Finset ℝ := Finset.univ.image t
  have hx_not_T : x ∉ T_fin := by
    simp only [T_fin, Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨i, hi⟩ ↦ hx_not ⟨i, hi⟩
  let S : Finset ℝ := insert x T_fin
  have hS_card : S.card = n + 1 := by
    rw [Finset.card_insert_of_notMem hx_not_T,
      Finset.card_image_of_injective _ ht_mono.injective, Finset.card_fin]
  let z : Fin (n + 1) ↪o ℝ := S.orderEmbOfFin hS_card
  have hz_mem_S : ∀ j : Fin (n + 1), z j ∈ S := fun j ↦ S.orderEmbOfFin_mem hS_card j
  have hz_Icc : ∀ j : Fin (n + 1), z j ∈ Icc (-1 : ℝ) R := fun j ↦ by
    rcases Finset.mem_insert.mp (hz_mem_S j) with heq | hmem
    · exact heq ▸ hx_mem
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact hi ▸ ⟨(node_mem_Ico hν hn ht_mono ht_upper ht_lower₀ ht_lower₁ i).1, ht_le_R i⟩
  have hz_zero : ∀ j : Fin (n + 1), τ (z j) = 0 := fun j ↦ by
    rcases Finset.mem_insert.mp (hz_mem_S j) with heq | hmem
    · exact heq ▸ hτ_x
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact hi ▸ hτ_t i
  have hex_ξ : ∀ j : Fin n, ∃ c ∈ Ioo (z j.castSucc) (z j.succ), deriv τ c = 0 := fun j ↦
    exists_deriv_eq_zero (z.strictMono j.castSucc_lt_succ)
      (hτ_cont.mono fun w hw ↦ ⟨(hz_Icc j.castSucc).1.trans hw.1, hw.2.trans (hz_Icc j.succ).2⟩)
      ((hz_zero j.castSucc).trans (hz_zero j.succ).symm)
  choose ξ hξ_mem hξ_zero using hex_ξ
  have hξ_mono : StrictMono ξ := fun j₁ j₂ hj ↦
    ((hξ_mem j₁).2.trans_le
      (z.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hj))).trans (hξ_mem j₂).1
  have hξ_Ioo : ∀ j : Fin n, ξ j ∈ Ioo (-1 : ℝ) 1 := fun j ↦
    ⟨(hz_Icc j.castSucc).1.trans_lt (hξ_mem j).1,
      (hξ_mem j).2.trans_le ((hz_Icc j.succ).2.trans hR_le)⟩
  have hξ_not_S : ∀ j : Fin n, ξ j ∉ S := fun j hmem ↦ by
    have hmem' : ξ j ∈ Set.range z := (Finset.range_orderEmbOfFin S hS_card).symm ▸ hmem
    obtain ⟨k, hk⟩ := hmem'
    have hk1 : j.val < k.val := Fin.lt_def.mp (z.strictMono.lt_iff_lt.mp (hk ▸ (hξ_mem j).1))
    have hk2 : k.val < j.val + 1 := Fin.lt_def.mp (z.strictMono.lt_iff_lt.mp (hk ▸ (hξ_mem j).2))
    omega
  let D_idx : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ν ≤ i.val
  let D : Finset ℝ := D_idx.image t
  have hD_card : D.card = n - ν := by
    rw [Finset.card_image_of_injective _ ht_mono.injective]
    rcases hν with rfl | rfl
    · simp [D_idx]
    · have hd_eq : D_idx = Finset.univ.erase ⟨0, by omega⟩ := by
        ext ⟨v, hv⟩; simp [D_idx]; omega
      rw [hd_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hD_sub_S : D ⊆ S := fun w hw ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ i))
  let Ξ : Finset ℝ := Finset.univ.image ξ
  have hΞ_card : Ξ.card = n := by
    rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_fin]
  have hdisj : Disjoint Ξ D := Finset.disjoint_left.mpr fun w hwΞ hwD ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwΞ; exact hξ_not_S j (hD_sub_S hwD)
  let Z₁ : Finset ℝ := Ξ ∪ D
  have hZ₁_card : Z₁.card = L + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hΞ_card, hD_card]; omega
  have hZ₁_Ioo : ∀ w ∈ Z₁, w ∈ Ioo (-1 : ℝ) 1 := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hwΞ | hwD
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwΞ; exact hξ_Ioo j
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hwD
      exact node_mem_Ioo_of_le hν hn ht_mono ht_upper ht_lower₀ ht_lower₁
        (Finset.mem_filter.mp hi).2
  have hZ₁_zero : ∀ w ∈ Z₁, iteratedDeriv 1 τ w = 0 := fun w hw ↦ by
    rw [iteratedDeriv_one]
    rcases Finset.mem_union.mp hw with hwΞ | hwD
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwΞ; exact hξ_zero j
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hwD
      have hi_le : ν ≤ i.val := (Finset.mem_filter.mp hi).2
      have hti_Ioo := node_mem_Ioo_of_le hν hn ht_mono ht_upper ht_lower₀ ht_lower₁ hi_le
      have hd_eq := iteratedDeriv_sub_eval_poly hdiff h (k := 1) hL hti_Ioo
      rw [iteratedDeriv_one, iteratedDeriv_one, Function.iterate_one] at hd_eq
      rw [hd_eq]; dsimp only [h]
      rw [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
        eval_C, eval_derivative_nodalPoly_self t hi_le, mul_zero, add_zero, hq_deriv i hi_le,
        sub_self]
  let w₀ : Fin (L + 2 - 0) ↪o ℝ := Z₁.orderEmbOfFin (by simpa using hZ₁_card)
  have hτ_iter_cont : ∀ k, 1 ≤ k → k < L → ContinuousOn (iteratedDeriv k τ) (Ioo (-1 : ℝ) 1) :=
    fun k _ hk_lt ↦
      ((hdiff k hk_lt).continuousOn.sub
        (derivative^[k] h).differentiable.continuous.continuousOn).congr
        fun v hv ↦ iteratedDeriv_sub_eval_poly hdiff h hk_lt.le hv
  obtain ⟨u, hu_mono, hu_Ioo, hu_zero⟩ :=
    rolle_iteratedDeriv_Ioo hτ_iter_cont 0 (by omega) w₀ w₀.strictMono
      (fun i ↦ hZ₁_Ioo _ (Z₁.orderEmbOfFin_mem _ i))
      (fun i ↦ by simpa using hZ₁_zero _ (Z₁.orderEmbOfFin_mem _ i))
  let P : ℝ[X] := derivative^[L] h
  have hW_deg : W.natDegree = L + 2 := by rw [natDegree_nodalPoly hν hn t]; omega
  have hh_deg : h.natDegree ≤ L + 2 :=
    (natDegree_add_le _ _).trans
      (max_le (hq_deg.trans (by omega)) ((natDegree_C_mul_le b W).trans (by rw [hW_deg])))
  have hP_deg : P.natDegree ≤ 2 := (natDegree_iterate_derivative h L).trans (by omega)
  have hP_coeff2 : P.coeff 2 = ((2 + L).descFactorial L : ℝ) * b := by
    dsimp only [P, h]
    rw [coeff_iterate_derivative, nsmul_eq_mul, coeff_add, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (show q.natDegree < 2 + L by omega),
      show 2 + L = W.natDegree by omega, (monic_nodalPoly ν t).coeff_natDegree, mul_one, zero_add]
  have hu_eq : ∀ i : Fin 3, iteratedDeriv L φ (u i) =
      ((2 + L).descFactorial L : ℝ) * b * (u i) ^ 2 + P.coeff 1 * (u i) + P.coeff 0 := fun i ↦ by
    have h0 := hu_zero i
    rw [iteratedDeriv_sub_eval_poly hdiff h le_rfl (hu_Ioo i)] at h0
    rw [sub_eq_zero.mp h0, eval_quadratic_of_natDegree_le_two hP_deg (u i), hP_coeff2]
  let c₂ : ℝ := ((2 + L).descFactorial L : ℝ)
  have hc₂_pos : 0 < c₂ := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hu01 : u 0 < u 1 := hu_mono (by decide)
  have hu12 : u 1 < u 2 := hu_mono (by decide)
  have hu02 : u 0 < u 2 := hu01.trans hu12
  let θ := (u 1 - u 0) / (u 2 - u 0)
  have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
  have h1θ_pos : 0 < 1 - θ := by
    have h1 : 1 - θ = (u 2 - u 1) / (u 2 - u 0) := by dsimp only [θ]; field_simp; ring
    exact h1 ▸ div_pos (by linarith) (by linarith)
  have hcomb : (1 - θ) * u 0 + θ * u 2 = u 1 := by dsimp only [θ]; field_simp; ring
  let C_pos := c₂ * θ * (1 - θ) * (u 2 - u 0) ^ 2 / W.eval x
  have hC_pos : 0 < C_pos :=
    div_pos (mul_pos (mul_pos (mul_pos hc₂_pos hθ_pos) h1θ_pos) (sq_pos_of_pos (by linarith)))
      hW_pos
  refine ⟨u 0, u 2, θ, C_pos, hu_Ioo 0, hu_Ioo 2, hu02, hθ_pos, h1θ_pos, hC_pos, ?_⟩
  rw [hcomb, hu_eq 0, hu_eq 1, hu_eq 2, ← hcomb]
  dsimp only [C_pos, b, c₂]; field_simp [hW_pos.ne']; ring

private lemma off_node_real_setup {n : ℕ} (hn : 1 ≤ n) {t : Fin n → ℝ}
    (ht_mono : StrictMono t) (ht_upper : t ⟨n - 1, by omega⟩ < 1)
    {g : ℝ → EReal} (hg_one_ne_bot : g 1 ≠ ⊥)
    (hg_fin : ∀ x ∈ Ico (-1 : ℝ) 1, g x ≠ ⊥ ∧ g x ≠ ⊤)
    (hg_cont : ContinuousOn g (Ico (-1 : ℝ) 1))
    (hg_lim : Tendsto g (𝓝[<] 1) (𝓝 (g 1)))
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hx_top : g x ≠ ⊤) :
    g x ≠ ⊥ ∧ ∃ R : ℝ, R ≤ 1 ∧ x ∈ Icc (-1 : ℝ) R ∧ (∀ i : Fin n, t i ≤ R) ∧
      ContinuousOn (fun u ↦ (g u).toReal) (Icc (-1 : ℝ) R) := by
  have hx_bot : g x ≠ ⊥ := by
    rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
    · exact (hg_fin x ⟨hx.1, hx_lt⟩).1
    · exact hg_one_ne_bot
  let R := max x (t ⟨n - 1, by omega⟩)
  have hR_le : R ≤ 1 := max_le hx.2 ht_upper.le
  have hR_top : R = 1 → g 1 ≠ ⊤ := fun hR1 ↦ by
    rcases max_choice x (t ⟨n - 1, by omega⟩) with hmax | hmax
    · exact (hmax.symm.trans hR1) ▸ hx_top
    · linarith [ht_upper, hmax.symm.trans hR1]
  refine ⟨hx_bot, R, hR_le, ⟨hx.1, le_max_left _ _⟩,
    fun i ↦ (ht_mono.monotone (Fin.le_def.mpr (show i.val ≤ n - 1 by omega))).trans
      (le_max_right _ _),
    continuousOn_toReal_Icc_max hg_one_ne_bot hg_fin hg_cont hg_lim hR_le hR_top⟩

/-- **Endpoint Hermite interpolation lower bound (`EReal` form).**
Let $\nu \in \{0, 1\}$, $1 + \nu \le n$, $L = 2n - 2 - \nu$, and let $t_0 < \dots < t_{n-1} < 1$ be
strictly increasing nodes in $[-1, 1)$ with $-1 < t_0$ if $\nu = 0$ and $t_0 = -1$ if $\nu = 1$. If
$g : \mathbb{R} \to \overline{\mathbb{R}}$ satisfies $g(1) \ne \bot$, is finite and continuous on
$[-1, 1)$, satisfies $\lim_{u \to 1^-} g(u) = g(1)$, and its real restriction on $(-1, 1)$ is
differentiable up to order $\max(1, L)$ with $g^{(L)}$ convex on $(-1, 1)$, then every polynomial
$q \in \mathbb{R}[X]$ of `natDegree` at most $2n - 1 - \nu$ satisfying $q(t_i) = g(t_i)$ for all $i$
and $q'(t_i) = g'(t_i)$ for all $\nu \le i$ obeys $q(x) \le g(x)$ for all $x \in [-1, 1]$. -/
theorem hermite_le_of_convexOn_iteratedDeriv {ν n : ℕ}
    (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n) {t : Fin n → ℝ}
    (ht_mono : StrictMono t) (ht_upper : t ⟨n - 1, by omega⟩ < 1)
    (ht_lower₀ : ν = 0 → -1 < t ⟨0, by omega⟩) (ht_lower₁ : ν = 1 → t ⟨0, by omega⟩ = -1)
    {g : ℝ → EReal} (hg_one_ne_bot : g 1 ≠ ⊥)
    (hg_fin : ∀ x ∈ Ico (-1 : ℝ) 1, g x ≠ ⊥ ∧ g x ≠ ⊤)
    (hg_cont : ContinuousOn g (Ico (-1 : ℝ) 1))
    (hg_lim : Tendsto g (𝓝[<] 1) (𝓝 (g 1)))
    (hg_diff : ∀ k < max 1 (2 * n - 2 - ν),
      DifferentiableOn ℝ (iteratedDeriv k (fun x ↦ (g x).toReal)) (Ioo (-1 : ℝ) 1))
    (hg_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1)
      (iteratedDeriv (2 * n - 2 - ν) (fun x ↦ (g x).toReal)))
    {q : ℝ[X]} (hq_deg : q.natDegree ≤ 2 * n - 1 - ν)
    (hq_val : ∀ i : Fin n, q.eval (t i) = (g (t i)).toReal)
    (hq_deriv : ∀ i : Fin n, ν ≤ i.val →
      q.derivative.eval (t i) = deriv (fun x ↦ (g x).toReal) (t i)) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ((q.eval x : ℝ) : EReal) ≤ g x := by
  intro x hx
  by_cases hx_range : x ∈ range t
  · obtain ⟨i, rfl⟩ := hx_range
    have hti := node_mem_Ico hν hn ht_mono ht_upper ht_lower₀ ht_lower₁ i
    rw [hq_val i, EReal.coe_toReal (hg_fin _ hti).2 (hg_fin _ hti).1]
  by_cases hx_top : g x = ⊤
  · rw [hx_top]; exact le_top
  obtain ⟨hx_bot, R, hR_le, hx_mem_R, ht_le_R, hcont_R⟩ :=
    off_node_real_setup (by omega) ht_mono ht_upper hg_one_ne_bot hg_fin hg_cont hg_lim hx hx_top
  rw [← EReal.coe_toReal hx_top hx_bot, EReal.coe_le_coe_iff]
  rcases Nat.eq_zero_or_pos (2 * n - 2 - ν) with hL0 | hL_pos
  · obtain ⟨rfl, rfl⟩ : ν = 0 ∧ n = 1 := ⟨by omega, by omega⟩
    let i₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    have ht₀_Ioo : t i₀ ∈ Ioo (-1 : ℝ) 1 := ⟨ht_lower₀ rfl, ht_upper⟩
    have hd := hg_diff 0 (by omega) (t i₀) ht₀_Ioo
    rw [iteratedDeriv_zero] at hd
    rw [eval_eq_tangent_of_natDegree_le_one (by simpa using hq_deg) (t i₀) x,
      hq_val i₀, hq_deriv i₀ (Nat.zero_le _)]
    exact tangent_le_of_convexOn ht₀_Ioo hx_mem_R hR_le (ht_le_R i₀) hcont_R
      (hd.differentiableAt (isOpen_Ioo.mem_nhds ht₀_Ioo)) (by simpa using hg_conv)
  · obtain ⟨u₀, u₂, θ, C_pos, hu₀, hu₂, _, hθ, h1θ, hC_pos, hsec_eq⟩ :=
      exists_three_points_quadratic_interp hν hn hL_pos ht_mono ht_upper ht_lower₀ ht_lower₁
        hR_le hx_mem_R hx_range ht_le_R hcont_R
        (fun k hk ↦ hg_diff k (lt_max_of_lt_right hk)) hq_deg hq_val hq_deriv
    have hcvx := hg_conv.2 hu₀ hu₂ h1θ.le hθ.le (by linarith)
    simp only [smul_eq_mul] at hcvx
    have hsub := nonneg_of_mul_nonneg_left (hsec_eq ▸ sub_nonneg.mpr hcvx) hC_pos
    linarith

/-- **Strict endpoint Hermite interpolation lower bound (`EReal` form).**
Under the hypotheses of `hermite_le_of_convexOn_iteratedDeriv`, if $g^{(2n - 2 - \nu)}$
is strictly convex on $(-1, 1)$, then $q(x) < g(x)$ for every $x \in [-1, 1]$ outside the range of
the nodes $t$. -/
theorem hermite_lt_of_strictConvexOn_iteratedDeriv {ν n : ℕ}
    (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n) {t : Fin n → ℝ}
    (ht_mono : StrictMono t) (ht_upper : t ⟨n - 1, by omega⟩ < 1)
    (ht_lower₀ : ν = 0 → -1 < t ⟨0, by omega⟩) (ht_lower₁ : ν = 1 → t ⟨0, by omega⟩ = -1)
    {g : ℝ → EReal} (hg_one_ne_bot : g 1 ≠ ⊥)
    (hg_fin : ∀ x ∈ Ico (-1 : ℝ) 1, g x ≠ ⊥ ∧ g x ≠ ⊤)
    (hg_cont : ContinuousOn g (Ico (-1 : ℝ) 1))
    (hg_lim : Tendsto g (𝓝[<] 1) (𝓝 (g 1)))
    (hg_diff : ∀ k < max 1 (2 * n - 2 - ν),
      DifferentiableOn ℝ (iteratedDeriv k (fun x ↦ (g x).toReal)) (Ioo (-1 : ℝ) 1))
    (hg_sconv : StrictConvexOn ℝ (Ioo (-1 : ℝ) 1)
      (iteratedDeriv (2 * n - 2 - ν) (fun x ↦ (g x).toReal)))
    {q : ℝ[X]} (hq_deg : q.natDegree ≤ 2 * n - 1 - ν)
    (hq_val : ∀ i : Fin n, q.eval (t i) = (g (t i)).toReal)
    (hq_deriv : ∀ i : Fin n, ν ≤ i.val →
      q.derivative.eval (t i) = deriv (fun x ↦ (g x).toReal) (t i)) :
    ∀ x ∈ Icc (-1 : ℝ) 1, x ∉ range t → ((q.eval x : ℝ) : EReal) < g x := by
  intro x hx hx_range
  by_cases hx_top : g x = ⊤
  · rw [hx_top]; exact EReal.coe_lt_top _
  obtain ⟨hx_bot, R, hR_le, hx_mem_R, ht_le_R, hcont_R⟩ :=
    off_node_real_setup (by omega) ht_mono ht_upper hg_one_ne_bot hg_fin hg_cont hg_lim hx hx_top
  rw [← EReal.coe_toReal hx_top hx_bot, EReal.coe_lt_coe_iff]
  rcases Nat.eq_zero_or_pos (2 * n - 2 - ν) with hL0 | hL_pos
  · obtain ⟨rfl, rfl⟩ : ν = 0 ∧ n = 1 := ⟨by omega, by omega⟩
    let i₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    have ht₀_Ioo : t i₀ ∈ Ioo (-1 : ℝ) 1 := ⟨ht_lower₀ rfl, ht_upper⟩
    have hd := hg_diff 0 (by omega) (t i₀) ht₀_Ioo
    rw [iteratedDeriv_zero] at hd
    rw [eval_eq_tangent_of_natDegree_le_one (by simpa using hq_deg) (t i₀) x,
      hq_val i₀, hq_deriv i₀ (Nat.zero_le _)]
    exact tangent_lt_of_strictConvexOn ht₀_Ioo hx_mem_R (fun heq ↦ hx_range ⟨i₀, heq.symm⟩)
      hR_le (ht_le_R i₀) hcont_R (hd.differentiableAt (isOpen_Ioo.mem_nhds ht₀_Ioo))
      (by simpa using hg_sconv)
  · obtain ⟨u₀, u₂, θ, C_pos, hu₀, hu₂, hu₀₂, hθ, h1θ, hC_pos, hsec_eq⟩ :=
      exists_three_points_quadratic_interp hν hn hL_pos ht_mono ht_upper ht_lower₀ ht_lower₁
        hR_le hx_mem_R hx_range ht_le_R hcont_R
        (fun k hk ↦ hg_diff k (lt_max_of_lt_right hk)) hq_deg hq_val hq_deriv
    have hscvx := hg_sconv.2 hu₀ hu₂ hu₀₂.ne h1θ hθ (by linarith)
    simp only [smul_eq_mul] at hscvx
    have hsub := pos_of_mul_pos_left (hsec_eq ▸ sub_pos.mpr hscvx) hC_pos.le
    linarith

/-- Specialization of `hermite_le_of_convexOn_iteratedDeriv` directly to the canonical
interpolant `endpointHermitePoly ν t (fun u ↦ (g u).toReal)`. -/
theorem endpointHermitePoly_le_of_convexOn_iteratedDeriv {ν n : ℕ}
    (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n) {t : Fin n → ℝ}
    (ht_mono : StrictMono t) (ht_upper : t ⟨n - 1, by omega⟩ < 1)
    (ht_lower₀ : ν = 0 → -1 < t ⟨0, by omega⟩) (ht_lower₁ : ν = 1 → t ⟨0, by omega⟩ = -1)
    {g : ℝ → EReal} (hg_one_ne_bot : g 1 ≠ ⊥)
    (hg_fin : ∀ x ∈ Ico (-1 : ℝ) 1, g x ≠ ⊥ ∧ g x ≠ ⊤) (hg_cont : ContinuousOn g (Ico (-1 : ℝ) 1))
    (hg_lim : Tendsto g (𝓝[<] 1) (𝓝 (g 1)))
    (hg_diff : ∀ k < max 1 (2 * n - 2 - ν),
      DifferentiableOn ℝ (iteratedDeriv k (fun x ↦ (g x).toReal)) (Ioo (-1 : ℝ) 1))
    (hg_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1)
      (iteratedDeriv (2 * n - 2 - ν) (fun x ↦ (g x).toReal))) :
    ∀ x ∈ Icc (-1 : ℝ) 1,
      (((endpointHermitePoly ν t (fun u ↦ (g u).toReal)).eval x : ℝ) : EReal) ≤ g x :=
  hermite_le_of_convexOn_iteratedDeriv hν hn ht_mono ht_upper ht_lower₀ ht_lower₁
    hg_one_ne_bot hg_fin hg_cont hg_lim hg_diff hg_conv
    (natDegree_endpointHermitePoly_le hν hn t _) (eval_endpointHermitePoly ν t _)
    (eval_derivative_endpointHermitePoly t _)

/-- Specialization of `hermite_lt_of_strictConvexOn_iteratedDeriv` directly to the
canonical interpolant `endpointHermitePoly ν t (fun u ↦ (g u).toReal)`. -/
theorem endpointHermitePoly_lt_of_strictConvexOn_iteratedDeriv {ν n : ℕ}
    (hν : ν = 0 ∨ ν = 1) (hn : 1 + ν ≤ n) {t : Fin n → ℝ}
    (ht_mono : StrictMono t) (ht_upper : t ⟨n - 1, by omega⟩ < 1)
    (ht_lower₀ : ν = 0 → -1 < t ⟨0, by omega⟩) (ht_lower₁ : ν = 1 → t ⟨0, by omega⟩ = -1)
    {g : ℝ → EReal} (hg_one_ne_bot : g 1 ≠ ⊥)
    (hg_fin : ∀ x ∈ Ico (-1 : ℝ) 1, g x ≠ ⊥ ∧ g x ≠ ⊤) (hg_cont : ContinuousOn g (Ico (-1 : ℝ) 1))
    (hg_lim : Tendsto g (𝓝[<] 1) (𝓝 (g 1)))
    (hg_diff : ∀ k < max 1 (2 * n - 2 - ν),
      DifferentiableOn ℝ (iteratedDeriv k (fun x ↦ (g x).toReal)) (Ioo (-1 : ℝ) 1))
    (hg_sconv : StrictConvexOn ℝ (Ioo (-1 : ℝ) 1)
      (iteratedDeriv (2 * n - 2 - ν) (fun x ↦ (g x).toReal))) :
    ∀ x ∈ Icc (-1 : ℝ) 1, x ∉ range t →
      (((endpointHermitePoly ν t (fun u ↦ (g u).toReal)).eval x : ℝ) : EReal) < g x :=
  hermite_lt_of_strictConvexOn_iteratedDeriv hν hn ht_mono ht_upper ht_lower₀ ht_lower₁
    hg_one_ne_bot hg_fin hg_cont hg_lim hg_diff hg_sconv
    (natDegree_endpointHermitePoly_le hν hn t _) (eval_endpointHermitePoly ν t _)
    (eval_derivative_endpointHermitePoly t _)

end HermiteBound

/-! ### 3. Affine Pullback $t \mapsto 2 - 2t$ Calculus and Convexity Transfer -/

section AffinePullback

/-- Continuity of an `EReal`-valued function on $(0, 4]$ pulls back along $t \mapsto 2 - 2t$ to
continuity on $[-1, 1)$. -/
theorem continuousOn_comp_two_sub_two_mul {f : ℝ → EReal}
    (hf_cont : ContinuousOn f (Ioc (0 : ℝ) 4)) :
    ContinuousOn (fun t ↦ f (2 - 2 * t)) (Ico (-1 : ℝ) 1) :=
  hf_cont.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Right-hand limit $\lim_{u \to 0^+} f(u) = f(0)$ pulls back along $t \mapsto 2 - 2t$ to the
left-hand limit $\lim_{t \to 1^-} f(2 - 2t) = f(2 - 2 \cdot 1)$. -/
theorem tendsto_comp_two_sub_two_mul_nhdsWithin_one {f : ℝ → EReal}
    (hf_lim : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    Tendsto (fun t ↦ f (2 - 2 * t)) (𝓝[<] 1) (𝓝 ((fun t ↦ f (2 - 2 * t)) 1)) := by
  have h0 : (2 : ℝ) - 2 * 1 = 0 := by ring
  dsimp only; rw [h0]
  refine hf_lim.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · rw [← h0]; exact (by fun_prop : Continuous fun t : ℝ ↦ 2 - 2 * t).continuousWithinAt
  · exact eventually_nhdsWithin_of_forall fun t (ht : t < 1) ↦ show (0 : ℝ) < 2 - 2 * t by linarith

/-- Combined `EReal` regularity and boundary-limit transfer from $[0, 4]$ to $[-1, 1]$ along
$t \mapsto 2 - 2t$: finiteness off the singular endpoint, non-$\bot$ value at the singular
endpoint, continuity on $[-1, 1)$, and left-continuity at $1$. -/
theorem ereal_comp_two_sub_two_mul_props {f : ℝ → EReal}
    (hf_zero_ne_bot : f 0 ≠ ⊥) (hf_fin : ∀ u ∈ Ioc (0 : ℝ) 4, f u ≠ ⊥ ∧ f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Ioc (0 : ℝ) 4)) (hf_lim : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    (fun t ↦ f (2 - 2 * t)) 1 ≠ ⊥ ∧
      (∀ x ∈ Ico (-1 : ℝ) 1,
        (fun t ↦ f (2 - 2 * t)) x ≠ ⊥ ∧ (fun t ↦ f (2 - 2 * t)) x ≠ ⊤) ∧
      ContinuousOn (fun t ↦ f (2 - 2 * t)) (Ico (-1 : ℝ) 1) ∧
      Tendsto (fun t ↦ f (2 - 2 * t)) (𝓝[<] 1) (𝓝 ((fun t ↦ f (2 - 2 * t)) 1)) := by
  refine ⟨?_, fun x hx ↦ hf_fin (2 - 2 * x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    continuousOn_comp_two_sub_two_mul hf_cont,
    tendsto_comp_two_sub_two_mul_nhdsWithin_one hf_lim⟩
  dsimp only; rwa [show (2 : ℝ) - 2 * 1 = 0 by ring]

/-- For every $k \in \mathbb{N}$, $\varphi : \mathbb{R} \to \mathbb{R}$, and $t \in \mathbb{R}$,
the $k$-th iterated derivative of $u \mapsto \varphi(2 - 2u)$ at $t$ equals
$(-2)^k \varphi^{(k)}(2 - 2t)$. -/
theorem iteratedDeriv_comp_two_sub_two_mul (k : ℕ) (φ : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv k (fun u ↦ φ (2 - 2 * u)) t = (-2 : ℝ) ^ k * iteratedDeriv k φ (2 - 2 * t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun u ↦ φ (2 - 2 * u)) =
        fun u ↦ (-2 : ℝ) ^ k * iteratedDeriv k φ (2 + (-2 : ℝ) * u) := by
      ext u; rw [ih u]; congr 2; ring
    rw [iteratedDeriv_succ, hfun, deriv_const_mul_field]
    have h1 := deriv_comp_mul_left (-2 : ℝ) (fun z ↦ iteratedDeriv k φ (2 + z)) t
    rw [smul_eq_mul, deriv_comp_const_add, show (2 : ℝ) + (-2 : ℝ) * t = 2 - 2 * t by ring] at h1
    rw [h1, ← iteratedDeriv_succ, pow_succ]; ring

/-- First derivative of the affine pullback $u \mapsto \varphi(2 - 2u)$. -/
theorem deriv_comp_two_sub_two_mul (φ : ℝ → ℝ) (t : ℝ) :
    deriv (fun u ↦ φ (2 - 2 * u)) t = -2 * deriv φ (2 - 2 * t) := by
  simpa using iteratedDeriv_comp_two_sub_two_mul 1 φ t

/-- Differentiability on $(0, 4)$ of $\varphi^{(j)}$ for all $j < k$ transfers to differentiability
on $(-1, 1)$ of the iterated derivatives of $t \mapsto \varphi(2 - 2t)$ for all $j < k$. -/
theorem differentiableOn_iteratedDeriv_comp_two_sub_two_mul {k : ℕ} {φ : ℝ → ℝ}
    (hφ : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j φ) (Ioo (0 : ℝ) 4)) :
    ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j (fun t ↦ φ (2 - 2 * t))) (Ioo (-1 : ℝ) 1) :=
  fun j hj ↦
    (((hφ j hj).comp (by fun_prop) fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩).const_mul _).congr
      fun t _ ↦ iteratedDeriv_comp_two_sub_two_mul j φ t

private lemma convexOn_pos_mul_comp_two_sub_two_mul {c : ℝ} (hc : 0 < c) {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ioo (0 : ℝ) 4) ψ) :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun u ↦ c * ψ (2 - 2 * u)) := by
  refine ⟨convex_Ioo (-1 : ℝ) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : 2 - 2 * x ∈ Ioo (0 : ℝ) 4 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 2 - 2 * y ∈ Ioo (0 : ℝ) 4 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hlin : 2 - 2 * (a • x + b • y) = a • (2 - 2 * x) + b • (2 - 2 * y) := by
    simp only [smul_eq_mul]; linear_combination -2 * hab
  have hmul := mul_le_mul_of_nonneg_left (hlin ▸ hconv.2 hx' hy' ha hb hab) hc.le
  simp only [smul_eq_mul] at hmul ⊢; linarith

private lemma strictConvexOn_pos_mul_comp_two_sub_two_mul {c : ℝ} (hc : 0 < c) {ψ : ℝ → ℝ}
    (hsconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) ψ) :
    StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun u ↦ c * ψ (2 - 2 * u)) := by
  refine ⟨convex_Ioo (-1 : ℝ) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx' : 2 - 2 * x ∈ Ioo (0 : ℝ) 4 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 2 - 2 * y ∈ Ioo (0 : ℝ) 4 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hlin : 2 - 2 * (a • x + b • y) = a • (2 - 2 * x) + b • (2 - 2 * y) := by
    simp only [smul_eq_mul]; linear_combination -2 * hab
  have hmul := mul_lt_mul_of_pos_left
    (hlin ▸ hsconv.2 hx' hy' (fun h ↦ hxy (by linarith)) ha hb hab) hc
  simp only [smul_eq_mul] at hmul ⊢; linarith

/-- When $k$ is even and $\varphi^{(k)}$ is convex on $(0, 4)$, the $k$-th iterated derivative of
$u \mapsto \varphi(2 - 2u)$ is convex on $(-1, 1)$. -/
theorem convexOn_iteratedDeriv_comp_two_sub_two_mul_of_even {k : ℕ} (hk : Even k) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv k φ)) :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv k (fun u ↦ φ (2 - 2 * u))) := by
  simpa [funext (iteratedDeriv_comp_two_sub_two_mul k φ)] using
    convexOn_pos_mul_comp_two_sub_two_mul (hk.pow_pos (by norm_num)) hconv

/-- When $k$ is even and $\varphi^{(k)}$ is strictly convex on $(0, 4)$, the $k$-th iterated
derivative of $u \mapsto \varphi(2 - 2u)$ is strictly convex on $(-1, 1)$. -/
theorem strictConvexOn_iteratedDeriv_comp_two_sub_two_mul_of_even {k : ℕ} (hk : Even k)
    {φ : ℝ → ℝ} (hsconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv k φ)) :
    StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv k (fun u ↦ φ (2 - 2 * u))) := by
  simpa [funext (iteratedDeriv_comp_two_sub_two_mul k φ)] using
    strictConvexOn_pos_mul_comp_two_sub_two_mul (hk.pow_pos (by norm_num)) hsconv

/-- When $k$ is odd and $\varphi^{(k)}$ is concave on $(0, 4)$, the $k$-th iterated derivative of
$u \mapsto \varphi(2 - 2u)$ is convex on $(-1, 1)$. -/
theorem convexOn_iteratedDeriv_comp_two_sub_two_mul_of_odd {k : ℕ} (hk : Odd k) {φ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv k φ)) :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv k (fun u ↦ φ (2 - 2 * u))) := by
  have hc : 0 < -((-2 : ℝ) ^ k) := neg_pos.mpr (hk.pow_neg (by norm_num))
  simpa [funext (iteratedDeriv_comp_two_sub_two_mul k φ)] using
    convexOn_pos_mul_comp_two_sub_two_mul hc hconc.neg

/-- When $k$ is odd and $\varphi^{(k)}$ is strictly concave on $(0, 4)$, the $k$-th iterated
derivative of $u \mapsto \varphi(2 - 2u)$ is strictly convex on $(-1, 1)$. -/
theorem strictConvexOn_iteratedDeriv_comp_two_sub_two_mul_of_odd {k : ℕ} (hk : Odd k)
    {φ : ℝ → ℝ} (hsconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv k φ)) :
    StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv k (fun u ↦ φ (2 - 2 * u))) := by
  have hc : 0 < -((-2 : ℝ) ^ k) := neg_pos.mpr (hk.pow_neg (by norm_num))
  simpa [funext (iteratedDeriv_comp_two_sub_two_mul k φ)] using
    strictConvexOn_pos_mul_comp_two_sub_two_mul hc hsconc.neg

end AffinePullback

end Papers.arxiv_2212_04594
