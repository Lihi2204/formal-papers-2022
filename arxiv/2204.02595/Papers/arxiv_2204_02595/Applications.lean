module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hye Kyung Kim,
   "Normal ordering of degenerate integral powers of number operator and its applications",
   arXiv:2204.02595 (arXiv:2204.02595v1), https://arxiv.org/abs/2204.02595.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02595.BosonFock
public import Papers.arxiv_2204_02595.DegenerateCombinatorics

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bosonic Normal Ordering, Coherent-State Expectations, and ODE Generating Functions

Bosonic Fock-space normal ordering of ordinary and degenerate integral powers of the number
operator on `bosonDomain`, occupation-number derivation of the falling-factorial expansion defining
$S_{2, \lambda}(n, k)$, coherent-state moments $\langle z | (a^\dagger a)_{k, \lambda} | z \rangle
= \phi_{k, \lambda}(|z|^2)$, and the non-circular formal and real-analytic differential-equation
derivation of the exponential generating function of $S_{2, \lambda}(k, l)$ in Lean with standard
axioms.

## Main declarations

In `Papers.arxiv_2204_02595`:
- `bosonNumber_pow_eq_sum_stirlingSecond`, `bosonDegPower_eq_sum_degenerateStirlingSecond`: normal
  ordering of ordinary and degenerate integral powers of the bosonic number operator on
  `bosonDomain`.
- `bosonDegPower_eq_prod_factors`, `prod_bosonNumber_sub_numberState`,
  `bosonDegPower_numberState_eq_sum_ladder`, `bosonDegPower_numberState_eq_sum_descFactorial`,
  `degenerateDescFactorial_natCast_eq_sum_via_fock`, `degenerateDescFactorial_eq_sum_via_fock`:
  action on number states $|m\rangle$ and Fock-space derivation of the falling-factorial expansion
  defining $S_{2, \lambda}(n, k)$.
- `inner_coherentState_bosonDegPower_eq_sum_ladder`,
  `inner_coherentState_bosonDegPower_eq_sum_conj_mul`,
  `inner_coherentState_bosonDegPower_eq_sum_norm`,
  `inner_coherentState_bosonDegPower_eq_degenerateBellPoly`,
  `re_inner_coherentState_bosonDegPower_eq_degenerateBellPoly`,
  `inner_coherentState_bosonDegPower_of_norm_eq_one`,
  `re_inner_coherentState_bosonDegPower_of_norm_eq_one`: coherent-state expectation
  $\langle z | (a^\dagger a)_{k, \lambda} | z \rangle = \phi_{k, \lambda}(|z|^2)$ and its
  unit-circle specialization $\phi_{k, \lambda}$.
- `coherentDegExpSeries`, `coherentDegExpSeries_def`, `coeff_coherentDegExpSeries`,
  `constantCoeff_coherentDegExpSeries`, `coherentDegExpSeries_eq_mk_degenerateBellPoly`,
  `coherentDegExpSeries_eq_exp_subst`, `derivative_coherentDegExpSeries`: unconditional formal
  exponential generating series of coherent-state degenerate moments in
  $\mathbb{R}\llbracket X \rrbracket$.
- `coherentDegExpFun`, `coherentDegExpFun_def`, `hasSum_coherentDegExpFun_inner`,
  `hasSum_coherentDegExpFun_sum_stirlingSecond`, `hasSum_coherentDegExpFun_degenerateBellPoly`,
  `tsum_coherentDegExpFun_degenerateBellPoly`, `coherentDegExpFun_zero`, `coherentDegExpFun_pos`,
  `ofReal_coherentDegExpFun_of_pos`,
  `inner_coherentState_bosonNumber_mul_bosonDegExp_neg_lam_eq_create`,
  `inner_coherentState_bosonCreate_mul_bosonDegExp_one_sub_lam_eq`,
  `inner_coherentState_bosonCreate_mul_bosonNumberDegExp_mul_bosonAnnihilate`,
  `inner_coherentState_bosonNumber_mul_bosonDegExp_neg_lam`, `hasDerivAt_bosonNumberDegExp`,
  `hasDerivAt_coherentDegExpFun_inner`, `hasDerivAt_coherentDegExpFun`, `deriv_coherentDegExpFun`,
  `deriv_div_coherentDegExpFun`, `deriv_coherentDegExpFun_eq_iff`,
  `log_coherentDegExpFun_eq_integral_deriv_div`, `integral_deriv_div_coherentDegExpFun_eq`,
  `log_coherentDegExpFun`, `coherentDegExpFun_eq_exp_of_pos`,
  `hasSum_coherentDegExpFun_degExp_sub_one_pow`, `tsum_coherentDegExpFun_degExp_sub_one_pow`,
  `hasSum_coherentDegExpFun_swapped`, `tsum_coherentDegExpFun_swapped`,
  `inv_factorial_mul_degenerateExp_sub_one_pow_via_coherent`,
  `hasSum_subtype_ge_degenerateStirlingSecond_div_factorial_via_coherent`,
  `tsum_subtype_ge_degenerateStirlingSecond_div_factorial_via_coherent`:
  analytic expectation $f(t) = \langle z | e_\lambda^{a^\dagger a}(t) | z \rangle$, strong
  Hilbert-space differentiation, non-circular ODE derivation of
  $\log f(t) = (e_\lambda(t) - 1)|z|^2$ and $f(t) = \exp(|z|^2 (e_\lambda(t) - 1))$, and second
  Fock-space derivation of the exponential generating series of $S_{2, \lambda}(k, l)$.

## Source correspondence

Source file: `main.tex` (Section 1 lines 75--85, 129--132; Section 2
lines 186--255):

- Eqs. (1), (10), (20): `bosonNumber_pow_eq_sum_stirlingSecond`,
  `bosonDegPower_eq_sum_degenerateStirlingSecond`.
- Eqs. (21)--(23) and Eq. (4) (line 203): `bosonDegPower_eq_prod_factors`,
  `prod_bosonNumber_sub_numberState`, `bosonDegPower_numberState_eq_sum_ladder`,
  `bosonDegPower_numberState_eq_sum_descFactorial`,
  `degenerateDescFactorial_natCast_eq_sum_via_fock`, `degenerateDescFactorial_eq_sum_via_fock`.
- Eqs. (24), (32) (lines 206--209, 250--255):
  `inner_coherentState_bosonDegPower_eq_sum_ladder`,
  `inner_coherentState_bosonDegPower_eq_sum_conj_mul`,
  `inner_coherentState_bosonDegPower_eq_sum_norm`,
  `inner_coherentState_bosonDegPower_eq_degenerateBellPoly`,
  `re_inner_coherentState_bosonDegPower_eq_degenerateBellPoly`,
  `inner_coherentState_bosonDegPower_of_norm_eq_one`,
  `re_inner_coherentState_bosonDegPower_of_norm_eq_one`.
- Eqs. (25), (27)--(31) and Eq. (6) (lines 210--247): `coherentDegExpSeries`,
  `coherentDegExpFun`, `hasSum_coherentDegExpFun_inner`,
  `hasSum_coherentDegExpFun_sum_stirlingSecond`, `hasSum_coherentDegExpFun_degenerateBellPoly`,
  `tsum_coherentDegExpFun_degenerateBellPoly`, `coherentDegExpFun_zero`, `coherentDegExpFun_pos`,
  `ofReal_coherentDegExpFun_of_pos`, `hasDerivAt_bosonNumberDegExp`,
  `hasDerivAt_coherentDegExpFun_inner`, `hasDerivAt_coherentDegExpFun`,
  `deriv_coherentDegExpFun`, `deriv_div_coherentDegExpFun`, `deriv_coherentDegExpFun_eq_iff`,
  `log_coherentDegExpFun_eq_integral_deriv_div`, `integral_deriv_div_coherentDegExpFun_eq`,
  `log_coherentDegExpFun`, `coherentDegExpFun_eq_exp_of_pos`,
  `hasSum_coherentDegExpFun_degExp_sub_one_pow`, `tsum_coherentDegExpFun_degExp_sub_one_pow`,
  `hasSum_coherentDegExpFun_swapped`, `tsum_coherentDegExpFun_swapped`,
  `inv_factorial_mul_degenerateExp_sub_one_pow_via_coherent`,
  `hasSum_subtype_ge_degenerateStirlingSecond_div_factorial_via_coherent`,
  `tsum_subtype_ge_degenerateStirlingSecond_div_factorial_via_coherent`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Polynomial
open scoped ENNReal InnerProductSpace PowerSeries Topology

namespace Papers.arxiv_2204_02595

/-! ### Bosonic Fock-space normal ordering -/

section NormalOrdering

/-- Normal ordering of ordinary integral powers of the bosonic number operator on `bosonDomain`:
$(a^\dagger a)^k = \sum_{l=0}^{k} S_2(k, l)\, (a^\dagger)^l a^l$. -/
theorem bosonNumber_pow_eq_sum_stirlingSecond (k : ℕ) :
    bosonNumber ^ k =
      ∑ l ∈ Finset.range (k + 1),
        (k.stirlingSecond l : ℂ) • (bosonCreate ^ l * bosonAnnihilate ^ l) := by
  rw [bosonNumber_def,
    weyl_number_pow_eq_sum_stirlingSecond bosonAnnihilate_mul_bosonCreate_sub k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul ℂ, nsmul_eq_mul]

/-- Normal ordering of degenerate integral powers of the bosonic number operator on `bosonDomain`:
$(a^\dagger a)_{k, \lambda} = \sum_{l=0}^{k} S_{2, \lambda}(k, l)\, (a^\dagger)^l a^l$. -/
theorem bosonDegPower_eq_sum_degenerateStirlingSecond (lam : ℝ) (k : ℕ) :
    bosonDegPower lam k =
      ∑ l ∈ Finset.range (k + 1),
        (degenerateStirlingSecond lam k l : ℂ) • (bosonCreate ^ l * bosonAnnihilate ^ l) := by
  rw [bosonDegPower_def, bosonNumber_def,
    weyl_degenerate_number_pow_eq_sum (R := ℂ) bosonAnnihilate_mul_bosonCreate_sub (lam : ℂ) k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcast : degenerateStirlingSecond (lam : ℂ) k l =
      (degenerateStirlingSecond lam k l : ℂ) := by
    simp
  rw [hcast, Algebra.smul_def]

end NormalOrdering

/-! ### Action on number states and first Fock-space derivation -/

section NumberStates

private lemma ofReal_degenerateDescFactorial_eq (lam x : ℝ) (n : ℕ) :
    ((degenerateDescFactorial lam x n : ℝ) : ℂ) = degenerateDescFactorial (lam : ℂ) (x : ℂ) n := by
  simpa using (algebraMap ℝ ℂ).map_degenerateDescFactorial lam x n

private lemma ofReal_degenerateStirlingSecond_eq (lam : ℝ) (n k : ℕ) :
    ((degenerateStirlingSecond lam n k : ℝ) : ℂ) = degenerateStirlingSecond (lam : ℂ) n k := by
  simpa using (algebraMap ℝ ℂ).map_degenerateStirlingSecond lam n k

private lemma ofReal_degenerateBellPoly_norm_sq (lam : ℝ) (z : ℂ) (n : ℕ) :
    ((degenerateBellPoly lam (‖z‖ ^ 2) n : ℝ) : ℂ) =
      degenerateBellPoly (lam : ℂ) ((‖z‖ : ℂ) ^ 2) n := by
  rw [← Complex.ofReal_pow ‖z‖ 2]
  simpa only [Complex.coe_algebraMap] using
    (algebraMap ℝ ℂ).map_degenerateBellPoly lam (‖z‖ ^ 2) n

private lemma ofReal_degenerateBellNumber_eq (lam : ℝ) (n : ℕ) :
    ((degenerateBellNumber lam n : ℝ) : ℂ) = degenerateBellNumber (lam : ℂ) n := by
  simpa using map_degenerateBellNumber (algebraMap ℝ ℂ) lam n

/-- Factored product form
$(a^\dagger a)_{k, \lambda} = \prod_{j=0}^{k-1} (a^\dagger a - j\lambda)$ on `bosonDomain`,
expressed as an ordered operator product (`List.prod`) in the noncommutative endomorphism algebra
`Module.End ℂ bosonDomain`. -/
theorem bosonDegPower_eq_prod_factors (lam : ℝ) (k : ℕ) :
    bosonDegPower lam k =
      ((List.range k).map fun j : ℕ ↦ bosonNumber - ((j : ℝ) * lam : ℂ) • 1).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bosonDegPower_def, degenerateDescPochhammer_succ, map_mul, ← bosonDegPower_def, ih,
      map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    simp only [Complex.ofReal_natCast]

/-- Direct action of the factored operator product on occupation-number states:
$\bigl(\prod_{j=0}^{k-1} (a^\dagger a - j\lambda)\bigr) |m\rangle = (m)_{k, \lambda} |m\rangle$. -/
theorem prod_bosonNumber_sub_numberState (lam : ℝ) (k m : ℕ) :
    ((List.range k).map fun j : ℕ ↦ bosonNumber - ((j : ℝ) * lam : ℂ) • 1).prod (numberState m) =
      (degenerateDescFactorial lam (m : ℝ) k : ℂ) • numberState m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_apply_eq_comp]
    have hstep : (bosonNumber - ((k : ℝ) * lam : ℂ) • 1) (numberState m) =
        (((m : ℝ) - (k : ℝ) * lam : ℝ) : ℂ) • numberState m := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, bosonNumber_numberState,
        ← sub_smul]
      push_cast; rfl
    rw [hstep, map_smul, ih, smul_smul, ← ofReal_degenerateDescFactorial_eq,
      ← ofReal_degenerateDescFactorial_eq, ← Complex.ofReal_mul, mul_comm,
      ← degenerateDescFactorial_succ]

/-- Normal-ordered ladder expansion on number states:
$(a^\dagger a)_{k, \lambda} |m\rangle =
\sum_{l=0}^{k} S_{2, \lambda}(k, l)\, (a^\dagger)^l a^l |m\rangle$. -/
theorem bosonDegPower_numberState_eq_sum_ladder (lam : ℝ) (k m : ℕ) :
    bosonDegPower lam k (numberState m) =
      ∑ l ∈ Finset.range (k + 1),
        (degenerateStirlingSecond lam k l : ℂ) •
          ((bosonCreate ^ l * bosonAnnihilate ^ l) (numberState m)) := by
  rw [bosonDegPower_eq_sum_degenerateStirlingSecond]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]

/-- Falling-factorial expansion of $(a^\dagger a)_{k, \lambda} |m\rangle$:
$(a^\dagger a)_{k, \lambda} |m\rangle =
\sum_{l=0}^{k} S_{2, \lambda}(k, l)\, (m)_l\, |m\rangle$. -/
theorem bosonDegPower_numberState_eq_sum_descFactorial (lam : ℝ) (k m : ℕ) :
    bosonDegPower lam k (numberState m) =
      ((∑ l ∈ Finset.range (k + 1),
          degenerateStirlingSecond lam k l * (m.descFactorial l : ℝ) : ℝ) : ℂ) •
        numberState m := by
  rw [bosonDegPower_numberState_eq_sum_ladder]
  have hterm : ∀ l ∈ Finset.range (k + 1),
      (degenerateStirlingSecond lam k l : ℂ) •
          ((bosonCreate ^ l * bosonAnnihilate ^ l) (numberState m)) =
        ((degenerateStirlingSecond lam k l * (m.descFactorial l : ℝ) : ℝ) : ℂ) •
          numberState m := fun l _ ↦ by
    rw [bosonCreate_pow_mul_bosonAnnihilate_pow_numberState, smul_smul,
      ← ofReal_degenerateStirlingSecond_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, Complex.ofReal_sum]

/-- Nonnegative-integer falling-factorial identity
$(m)_{k, \lambda} = \sum_{l=0}^{k} S_{2, \lambda}(k, l)\, (m)_l$ deduced from the action of
$(a^\dagger a)_{k, \lambda}$ on the nonzero number state $|m\rangle$. -/
theorem degenerateDescFactorial_natCast_eq_sum_via_fock (lam : ℝ) (k m : ℕ) :
    degenerateDescFactorial lam (m : ℝ) k =
      ∑ l ∈ Finset.range (k + 1), degenerateStirlingSecond lam k l * (m.descFactorial l : ℝ) := by
  have h1 : bosonDegPower lam k (numberState m) =
      ((degenerateDescFactorial lam (m : ℝ) k : ℝ) : ℂ) • numberState m := by
    rw [bosonDegPower_eq_prod_factors, prod_bosonNumber_sub_numberState,
      ofReal_degenerateDescFactorial_eq]
  have h2 := h1.symm.trans (bosonDegPower_numberState_eq_sum_descFactorial lam k m)
  exact Complex.ofReal_inj.mp (smul_left_injective ℂ (numberState_ne_zero m) h2)

/-- Full polynomial expansion
$(x)_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}(n, k)\, (x)_k$ for all $\lambda, x \in
\mathbb{R}$, deduced from its restriction to $\mathbb{N} \subseteq \mathbb{R}$ via polynomial
interpolation. -/
theorem degenerateDescFactorial_eq_sum_via_fock (lam x : ℝ) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (descPochhammer ℝ k).eval x := by
  let p : ℝ[X] := degenerateDescPochhammer ℝ lam n
  let q : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (degenerateStirlingSecond lam n k) * descPochhammer ℝ k
  have hinf : Set.Infinite { y : ℝ | p.eval y = q.eval y } := by
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro y ⟨m, rfl⟩
    change p.eval (m : ℝ) = q.eval (m : ℝ)
    dsimp only [p, q]
    rw [eval_degenerateDescPochhammer, Polynomial.eval_finsetSum,
      degenerateDescFactorial_natCast_eq_sum_via_fock]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
  have hpq : p = q := Polynomial.eq_of_infinite_eval_eq p q hinf
  have hev := congrArg (Polynomial.eval x) hpq
  dsimp only [p, q] at hev
  simpa [eval_degenerateDescPochhammer, Polynomial.eval_finsetSum] using hev

end NumberStates

/-! ### Coherent-state expectation of degenerate number powers -/

section CoherentPowerExpectation

/-- Ladder-sum form of the coherent-state expectation:
$\langle z | (a^\dagger a)_{k, \lambda} | z \rangle =
\sum_{l=0}^{k} S_{2, \lambda}(k, l)\, \langle z | (a^\dagger)^l a^l | z \rangle$. -/
theorem inner_coherentState_bosonDegPower_eq_sum_ladder (lam : ℝ) (k : ℕ) (z : ℂ) :
    ⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ =
      ∑ l ∈ Finset.range (k + 1),
        (degenerateStirlingSecond lam k l : ℂ) *
          ⟪coherentStateVec z,
            ((bosonCreate ^ l * bosonAnnihilate ^ l) (coherentState z) : BosonFockSpace)⟫_ℂ := by
  rw [bosonDegPower_eq_sum_degenerateStirlingSecond]
  simp only [LinearMap.sum_apply, Submodule.coe_sum, inner_sum, LinearMap.smul_apply,
    Submodule.coe_smul, inner_smul_right]

/-- Unnormalized coherent-state expectation:
$\langle z | (a^\dagger a)_{k, \lambda} | z \rangle =
\sum_{l=0}^{k} S_{2, \lambda}(k, l)\, \overline{z}^l z^l \langle z | z \rangle$. -/
theorem inner_coherentState_bosonDegPower_eq_sum_conj_mul (lam : ℝ) (k : ℕ) (z : ℂ) :
    ⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ =
      ∑ l ∈ Finset.range (k + 1),
        (degenerateStirlingSecond lam k l : ℂ) *
          ((starRingEnd ℂ z) ^ l * z ^ l * ⟪coherentStateVec z, coherentStateVec z⟫_ℂ) := by
  rw [inner_coherentState_bosonDegPower_eq_sum_ladder]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_coherentState_bosonCreate_pow_mul_bosonAnnihilate_pow_eq_mul]

/-- Norm-squared polynomial form of the coherent-state expectation:
$\langle z | (a^\dagger a)_{k, \lambda} | z \rangle =
\sum_{l=0}^{k} S_{2, \lambda}(k, l)\, |z|^{2l}$. -/
theorem inner_coherentState_bosonDegPower_eq_sum_norm (lam : ℝ) (k : ℕ) (z : ℂ) :
    ⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ =
      ∑ l ∈ Finset.range (k + 1),
        (degenerateStirlingSecond lam k l : ℂ) * ((‖z‖ ^ 2) ^ l : ℂ) := by
  rw [inner_coherentState_bosonDegPower_eq_sum_ladder]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_coherentState_bosonCreate_pow_mul_bosonAnnihilate_pow]

/-- Coherent-state expectation as a complexified degenerate Bell polynomial:
$\langle z | (a^\dagger a)_{k, \lambda} | z \rangle = \phi_{k, \lambda}(|z|^2)$. -/
theorem inner_coherentState_bosonDegPower_eq_degenerateBellPoly (lam : ℝ) (k : ℕ) (z : ℂ) :
    ⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ =
      (degenerateBellPoly lam (‖z‖ ^ 2) k : ℂ) := by
  rw [inner_coherentState_bosonDegPower_eq_sum_norm, ← ofReal_degenerateBellPoly_norm_sq,
    degenerateBellPoly_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← ofReal_degenerateStirlingSecond_eq, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_pow]

/-- Real part of the coherent-state expectation:
$\mathrm{Re}\,\langle z | (a^\dagger a)_{k, \lambda} | z \rangle = \phi_{k, \lambda}(|z|^2)$. -/
theorem re_inner_coherentState_bosonDegPower_eq_degenerateBellPoly (lam : ℝ) (k : ℕ) (z : ℂ) :
    (⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ).re =
      degenerateBellPoly lam (‖z‖ ^ 2) k := by
  have h := congrArg Complex.re (inner_coherentState_bosonDegPower_eq_degenerateBellPoly lam k z)
  rwa [← ofReal_degenerateBellPoly_norm_sq, Complex.ofReal_re] at h

/-- Unit-circle specialization ($|z| = 1$):
$\langle z | (a^\dagger a)_{k, \lambda} | z \rangle = \phi_{k, \lambda}$. -/
theorem inner_coherentState_bosonDegPower_of_norm_eq_one (lam : ℝ) (k : ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    ⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ =
      (degenerateBellNumber lam k : ℂ) := by
  rw [inner_coherentState_bosonDegPower_eq_degenerateBellPoly, ← ofReal_degenerateBellPoly_norm_sq,
    ← ofReal_degenerateBellNumber_eq, hz, one_pow, degenerateBellNumber_def]

/-- Real-part unit-circle specialization ($|z| = 1$):
$\mathrm{Re}\,\langle z | (a^\dagger a)_{k, \lambda} | z \rangle = \phi_{k, \lambda}$. -/
theorem re_inner_coherentState_bosonDegPower_of_norm_eq_one (lam : ℝ) (k : ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ).re =
      degenerateBellNumber lam k := by
  have h := congrArg Complex.re (inner_coherentState_bosonDegPower_of_norm_eq_one lam k hz)
  rwa [← ofReal_degenerateBellNumber_eq, Complex.ofReal_re] at h

end CoherentPowerExpectation

/-! ### Formal and analytic generating functions, ODE, and second proof of Eq. (6) -/

section GeneratingFunctionAndODE

/-- Formal exponential generating series of coherent-state degenerate number-power expectations:
$F_{\lambda, z}(X) = \sum_{k=0}^{\infty} \frac{1}{k!}
\mathrm{Re}\,\langle z | (a^\dagger a)_{k, \lambda} | z \rangle\, X^k \in \mathbb{R}\llbracket X
\rrbracket$. -/
noncomputable def coherentDegExpSeries (lam : ℝ) (z : ℂ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦
    (1 / (k.factorial : ℝ)) *
      (⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ).re

/-- Unfolding identity for `coherentDegExpSeries`. -/
theorem coherentDegExpSeries_def (lam : ℝ) (z : ℂ) :
    coherentDegExpSeries lam z =
      PowerSeries.mk fun k ↦
        (1 / (k.factorial : ℝ)) *
          (⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ).re :=
  rfl

/-- Coefficient formula for `coherentDegExpSeries`. -/
@[simp, grind =]
theorem coeff_coherentDegExpSeries (lam : ℝ) (z : ℂ) (k : ℕ) :
    PowerSeries.coeff k (coherentDegExpSeries lam z) =
      (1 / (k.factorial : ℝ)) *
        (⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ).re :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `coherentDegExpSeries` is $1$. -/
@[simp]
theorem constantCoeff_coherentDegExpSeries (lam : ℝ) (z : ℂ) :
    PowerSeries.constantCoeff (coherentDegExpSeries lam z) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coherentDegExpSeries,
    bosonDegPower_zero_right, one_apply_eq_self, coherentState_coe, inner_coherentStateVec_self]
  simp

/-- Formal Bell-polynomial generating-series form of `coherentDegExpSeries`. -/
theorem coherentDegExpSeries_eq_mk_degenerateBellPoly (lam : ℝ) (z : ℂ) :
    coherentDegExpSeries lam z =
      PowerSeries.mk fun k ↦ (1 / (k.factorial : ℝ)) * degenerateBellPoly lam (‖z‖ ^ 2) k := by
  ext k
  rw [coeff_coherentDegExpSeries, PowerSeries.coeff_mk,
    re_inner_coherentState_bosonDegPower_eq_degenerateBellPoly]

/-- Closed formal substitution identity
$F_{\lambda, z}(X) = \exp\!\bigl(|z|^2 (e_\lambda(X) - 1)\bigr)$ in $\mathbb{R}\llbracket X
\rrbracket$. -/
theorem coherentDegExpSeries_eq_exp_subst (lam : ℝ) (z : ℂ) :
    coherentDegExpSeries lam z =
      (PowerSeries.exp ℝ).subst (PowerSeries.C (‖z‖ ^ 2) * (PowerSeries.degExp lam 1 - 1)) := by
  rw [coherentDegExpSeries_eq_mk_degenerateBellPoly, PowerSeries.exp_C_mul_degExp_sub_one]
  ext k
  simp

/-- Formal differential equation
$\frac{\mathrm{d}}{\mathrm{d}X} F_{\lambda, z}(X) =
|z|^2\, e_\lambda^{1 - \lambda}(X)\, F_{\lambda, z}(X)$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem derivative_coherentDegExpSeries (lam : ℝ) (z : ℂ) :
    PowerSeries.derivative (coherentDegExpSeries lam z) =
      PowerSeries.C (‖z‖ ^ 2) * PowerSeries.degExp lam (1 - lam) * coherentDegExpSeries lam z := by
  let u : ℝ⟦X⟧ := PowerSeries.C (‖z‖ ^ 2) * (PowerSeries.degExp lam 1 - 1)
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hdu : PowerSeries.derivative u =
      PowerSeries.C (‖z‖ ^ 2) * PowerSeries.degExp lam (1 - lam) := by
    dsimp only [u]
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, map_sub,
      PowerSeries.derivative_one, sub_zero, derivative_degExp, one_smul, smul_eq_mul]
  rw [coherentDegExpSeries_eq_exp_subst, PowerSeries.derivative_subst hu,
    PowerSeries.derivative_exp, hdu]
  ring

/-- Real coherent-state expectation function
$f_{\lambda, z}(t) = \mathrm{Re}\,\langle z | e_\lambda^{a^\dagger a}(t) | z \rangle$. -/
noncomputable def coherentDegExpFun (lam : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  (⟪coherentStateVec z, (bosonNumberDegExp lam t (coherentState z) : BosonFockSpace)⟫_ℂ).re

/-- Unfolding identity for `coherentDegExpFun`. -/
theorem coherentDegExpFun_def (lam : ℝ) (z : ℂ) (t : ℝ) :
    coherentDegExpFun lam z t =
      (⟪coherentStateVec z, (bosonNumberDegExp lam t (coherentState z) : BosonFockSpace)⟫_ℂ).re :=
  rfl

/-- Convergent series expansion
$f_{\lambda, z}(t) = \sum_{k=0}^{\infty} \frac{t^k}{k!}
\mathrm{Re}\,\langle z | (a^\dagger a)_{k, \lambda} | z \rangle$ for $|\lambda t| < 1$. -/
theorem hasSum_coherentDegExpFun_inner {lam t : ℝ} (ht : |lam * t| < 1) (z : ℂ) :
    HasSum (fun k : ℕ ↦
        (t ^ k / (k.factorial : ℝ)) *
          (⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ).re)
      (coherentDegExpFun lam z t) := by
  have hC := hasSum_inner_bosonDegPower_div_factorial ht (coherentStateVec z) (coherentState z)
  refine (Complex.reCLM.hasSum hC).congr_fun fun k ↦ ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Intermediate double-sum series expansion (Eq. (25))
$f_{\lambda, z}(t) = \sum_{k=0}^{\infty} \frac{t^k}{k!} \sum_{l=0}^{k} S_{2, \lambda}(k, l)\,
|z|^{2l}$ for $|\lambda t| < 1$. -/
theorem hasSum_coherentDegExpFun_sum_stirlingSecond {lam t : ℝ} (ht : |lam * t| < 1) (z : ℂ) :
    HasSum (fun k : ℕ ↦
        (t ^ k / (k.factorial : ℝ)) *
          ∑ l ∈ Finset.range (k + 1), degenerateStirlingSecond lam k l * (‖z‖ ^ 2) ^ l)
      (coherentDegExpFun lam z t) := by
  refine (hasSum_coherentDegExpFun_inner ht z).congr_fun fun k ↦ ?_
  rw [re_inner_coherentState_bosonDegPower_eq_degenerateBellPoly, degenerateBellPoly_def]

/-- Degenerate Bell generating-series expansion
$f_{\lambda, z}(t) = \sum_{k=0}^{\infty} \phi_{k, \lambda}(|z|^2) \frac{t^k}{k!}$ for
$|\lambda t| < 1$. -/
theorem hasSum_coherentDegExpFun_degenerateBellPoly {lam t : ℝ} (ht : |lam * t| < 1) (z : ℂ) :
    HasSum (fun k : ℕ ↦ degenerateBellPoly lam (‖z‖ ^ 2) k * (t ^ k / (k.factorial : ℝ)))
      (coherentDegExpFun lam z t) := by
  refine (hasSum_coherentDegExpFun_sum_stirlingSecond ht z).congr_fun fun k ↦ ?_
  rw [← degenerateBellPoly_def, mul_comm]

/-- `tsum` form
$f_{\lambda, z}(t) = \sum_{k=0}^{\infty} \phi_{k, \lambda}(|z|^2) \frac{t^k}{k!}$ for
$|\lambda t| < 1$. -/
theorem tsum_coherentDegExpFun_degenerateBellPoly {lam t : ℝ} (ht : |lam * t| < 1) (z : ℂ) :
    coherentDegExpFun lam z t =
      ∑' k : ℕ, degenerateBellPoly lam (‖z‖ ^ 2) k * (t ^ k / (k.factorial : ℝ)) :=
  (hasSum_coherentDegExpFun_degenerateBellPoly ht z).tsum_eq.symm

private lemma degenerateExp_pos_of_pos' {lam : ℝ} (x : ℝ) {t : ℝ} (hpos : 0 < 1 + lam * t) :
    0 < Real.degenerateExp lam x t := by
  by_cases hlam : lam = 0
  · subst hlam; simpa using Real.exp_pos (x * t)
  · rw [Real.degenerateExp_of_ne_zero hlam]; exact Real.rpow_pos_of_pos hpos (x / lam)

private lemma degenerateExp_natCast_eq_pow' {lam t : ℝ} (hpos : 0 < 1 + lam * t) (n : ℕ) :
    Real.degenerateExp lam (n : ℝ) t = Real.degenerateExp lam 1 t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add_one, Real.degenerateExp_add (n : ℝ) 1 t hpos, ih, pow_succ]

/-- Initial value $f_{\lambda, z}(0) = 1$, proved directly from
$e_\lambda^{a^\dagger a}(0) = 1$ and $\langle z | z \rangle = 1$. -/
@[simp]
theorem coherentDegExpFun_zero (lam : ℝ) (z : ℂ) : coherentDegExpFun lam z 0 = 1 := by
  rw [coherentDegExpFun_def, bosonNumberDegExp_zero_time, one_apply_eq_self, coherentState_coe,
    inner_coherentStateVec_self, Complex.one_re]

/-- Strict positivity $f_{\lambda, z}(t) > 0$ on $\{1 + \lambda t > 0\}$, proved directly from
the nonnegative occupation-number series expansion of
$\langle z | e_\lambda^{a^\dagger a}(t) | z \rangle$. -/
theorem coherentDegExpFun_pos {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    0 < coherentDegExpFun lam z t := by
  let g : ℕ → ℝ := fun n ↦
    Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) * Real.degenerateExp lam (n : ℝ) t
  have hsum : HasSum g (coherentDegExpFun lam z t) := by
    refine (Complex.reCLM.hasSum
      (hasSum_inner_coherentState_bosonNumberDegExp hpos z)).congr_fun fun n ↦ ?_
    simp only [Complex.reCLM_apply, Complex.ofReal_re, g]
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n ↦
    mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (sq_nonneg _) _) (Nat.cast_nonneg _)))
      (degenerateExp_pos_of_pos' (n : ℝ) hpos).le
  have hg0 : g 0 = Real.exp (-(‖z‖ ^ 2)) := by
    simp [g, Real.degenerateExp_zero_right]
  have hle : g 0 ≤ coherentDegExpFun lam z t := le_hasSum hsum 0 fun n _ ↦ hg_nonneg n
  rw [hg0] at hle
  exact (Real.exp_pos (-(‖z‖ ^ 2))).trans_le hle

/-- Embedding of `coherentDegExpFun lam z t` into $\mathbb{C}$ recovers the full complex
expectation $\langle z | e_\lambda^{a^\dagger a}(t) | z \rangle$ on $\{1 + \lambda t > 0\}$,
proved directly from the real occupation-number series expansion. -/
theorem ofReal_coherentDegExpFun_of_pos {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    (coherentDegExpFun lam z t : ℂ) =
      ⟪coherentStateVec z, (bosonNumberDegExp lam t (coherentState z) : BosonFockSpace)⟫_ℂ := by
  let w : ℂ := ⟪coherentStateVec z, (bosonNumberDegExp lam t (coherentState z) : BosonFockSpace)⟫_ℂ
  have him_sum : HasSum (fun _ : ℕ ↦ (0 : ℝ)) w.im := by
    refine (Complex.imCLM.hasSum
      (hasSum_inner_coherentState_bosonNumberDegExp hpos z)).congr_fun fun n ↦ ?_
    simp only [Complex.imCLM_apply, Complex.ofReal_im]
  have him : w.im = 0 := him_sum.unique hasSum_zero
  exact Complex.ext rfl him.symm

private lemma conj_mul_self_eq_norm_sq' (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa using (RCLike.inner_apply' z z).symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z)

/-- Operator-intertwining expectation identity:
$\langle z | a^\dagger a\, e_\lambda^{a^\dagger a - \lambda}(t) | z \rangle =
\langle z | a^\dagger e_\lambda^{a^\dagger a + 1 - \lambda}(t) a | z \rangle$ on
$\{1 + \lambda t > 0\}$. -/
theorem inner_coherentState_bosonNumber_mul_bosonDegExp_neg_lam_eq_create {lam t : ℝ}
    (hpos : 0 < 1 + lam * t) (z : ℂ) :
    ⟪coherentStateVec z,
        ((bosonNumber * bosonDegExp lam (-lam) t) (coherentState z) : BosonFockSpace)⟫_ℂ =
      ⟪coherentStateVec z,
        ((bosonCreate * bosonDegExp lam (1 - lam) t * bosonAnnihilate)
          (coherentState z) : BosonFockSpace)⟫_ℂ := by
  rw [bosonNumber_mul_bosonDegExp_neg_lam hpos, bosonDegExp_neg_lam_mul_bosonNumber hpos,
    bosonAntiNumberDegExp_neg_lam_eq]

/-- Factorization step inside the coherent-state expectation:
$\langle z | a^\dagger e_\lambda^{a^\dagger a + 1 - \lambda}(t) a | z \rangle =
e_\lambda^{1 - \lambda}(t)\, \langle z | a^\dagger e_\lambda^{a^\dagger a}(t) a | z \rangle$
on $\{1 + \lambda t > 0\}$. -/
theorem inner_coherentState_bosonCreate_mul_bosonDegExp_one_sub_lam_eq {lam t : ℝ}
    (hpos : 0 < 1 + lam * t) (z : ℂ) :
    ⟪coherentStateVec z,
        ((bosonCreate * bosonDegExp lam (1 - lam) t * bosonAnnihilate)
          (coherentState z) : BosonFockSpace)⟫_ℂ =
      (Real.degenerateExp lam (1 - lam) t : ℂ) *
        ⟪coherentStateVec z,
          ((bosonCreate * bosonNumberDegExp lam t * bosonAnnihilate)
            (coherentState z) : BosonFockSpace)⟫_ℂ := by
  rw [bosonCreate_mul_bosonDegExp_one_sub_lam_mul_bosonAnnihilate hpos, LinearMap.smul_apply,
    Submodule.coe_smul, inner_smul_right]

/-- Coherent-state expectation of the normal-ordered exponential ladder sandwich:
$\langle z | a^\dagger e_\lambda^{a^\dagger a}(t) a | z \rangle =
|z|^2 f_{\lambda, z}(t)$ on $\{1 + \lambda t > 0\}$. -/
theorem inner_coherentState_bosonCreate_mul_bosonNumberDegExp_mul_bosonAnnihilate {lam t : ℝ}
    (hpos : 0 < 1 + lam * t) (z : ℂ) :
    ⟪coherentStateVec z,
        ((bosonCreate * bosonNumberDegExp lam t * bosonAnnihilate)
          (coherentState z) : BosonFockSpace)⟫_ℂ =
      ((‖z‖ ^ 2 * coherentDegExpFun lam z t : ℝ) : ℂ) := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← coherentState_coe z, inner_bosonCreate_right,
    bosonAnnihilate_coherentState, map_smul, Submodule.coe_smul, Submodule.coe_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc, conj_mul_self_eq_norm_sq', coherentState_coe,
    ← ofReal_coherentDegExpFun_of_pos hpos z, Complex.ofReal_mul]

/-- Complete operator-expectation identity:
$\langle z | a^\dagger a\, e_\lambda^{a^\dagger a - \lambda}(t) | z \rangle =
e_\lambda^{1 - \lambda}(t)\, |z|^2 f_{\lambda, z}(t)$ on $\{1 + \lambda t > 0\}$. -/
theorem inner_coherentState_bosonNumber_mul_bosonDegExp_neg_lam {lam t : ℝ}
    (hpos : 0 < 1 + lam * t) (z : ℂ) :
    ⟪coherentStateVec z,
        ((bosonNumber * bosonDegExp lam (-lam) t) (coherentState z) : BosonFockSpace)⟫_ℂ =
      ((Real.degenerateExp lam (1 - lam) t * ‖z‖ ^ 2 * coherentDegExpFun lam z t : ℝ) : ℂ) := by
  rw [inner_coherentState_bosonNumber_mul_bosonDegExp_neg_lam_eq_create hpos z,
    inner_coherentState_bosonCreate_mul_bosonDegExp_one_sub_lam_eq hpos z,
    inner_coherentState_bosonCreate_mul_bosonNumberDegExp_mul_bosonAnnihilate hpos z,
    ← Complex.ofReal_mul, ← mul_assoc]

/-- Strong Hilbert-space differentiability of the degenerate number-operator exponential:
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl(e_\lambda^{a^\dagger a}(t)\psi\bigr) =
(a^\dagger a)\, e_\lambda^{a^\dagger a - \lambda}(t)\psi$ in `BosonFockSpace` on
$\{1 + \lambda t > 0\}$. -/
theorem hasDerivAt_bosonNumberDegExp {lam t : ℝ} (hpos : 0 < 1 + lam * t)
    (ψ : bosonDomain) :
    HasDerivAt (fun s : ℝ ↦ (bosonNumberDegExp lam s ψ : BosonFockSpace))
      ((bosonNumber * bosonDegExp lam (-lam) t) ψ : BosonFockSpace) t := by
  let r : ℝ := (1 + lam * t) / (2 * (|lam| + 1))
  have hr_pos : 0 < r := by positivity
  let m₀ : ℝ := (1 + lam * t) / 2
  have hm₀_pos : 0 < m₀ := by positivity
  let M₀ : ℝ := 3 * (1 + lam * t) / 2
  have hball_bounds : ∀ y ∈ Metric.ball t r, m₀ ≤ 1 + lam * y ∧ 1 + lam * y ≤ M₀ := by
    intro y hy
    have hyt : |y - t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hlam_diff : |lam * y - lam * t| ≤ m₀ := by
      calc
        |lam * y - lam * t| = |lam| * |y - t| := by rw [← mul_sub, abs_mul]
        _ ≤ (|lam| + 1) * r :=
          mul_le_mul (by linarith) hyt.le (abs_nonneg _) (by positivity)
        _ = m₀ := by
          dsimp only [r, m₀]
          have hden : (|lam| + 1) ≠ 0 := by positivity
          field_simp [hden]
    have h1 := (abs_le.mp hlam_diff).1
    have h2 := (abs_le.mp hlam_diff).2
    refine ⟨?_, ?_⟩
    · dsimp only [m₀] at h1 ⊢; linarith
    · dsimp only [M₀, m₀] at h2 ⊢; linarith
  have hball_pos : ∀ y ∈ Metric.ball t r, 0 < 1 + lam * y := fun y hy ↦
    hm₀_pos.trans_le (hball_bounds y hy).1
  let C₀ : ℝ := max 1 m₀⁻¹
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hdeg_neg_bound : ∀ y ∈ Metric.ball t r, Real.degenerateExp lam (-lam) y ≤ C₀ := by
    intro y hy
    have hy_pos := hball_pos y hy
    by_cases hlam : lam = 0
    · subst hlam
      rw [neg_zero, Real.degenerateExp_zero_right]
      exact le_max_left 1 _
    · rw [Real.degenerateExp_of_ne_zero hlam, neg_div, div_self hlam, Real.rpow_neg_one]
      exact ((inv_le_inv₀ hy_pos hm₀_pos).mpr (hball_bounds y hy).1).trans (le_max_right 1 _)
  let Q : ℝ := if lam = 0 then Real.exp (t + r) else max (M₀ ^ (1 / lam)) (m₀ ^ (1 / lam))
  let Q₁ : ℝ := max Q 1
  have hQ₁_ge_one : 1 ≤ Q₁ := le_max_right Q 1
  have hQ₁_pos : 0 < Q₁ := zero_lt_one.trans_le hQ₁_ge_one
  have hdeg_one_bound : ∀ y ∈ Metric.ball t r, Real.degenerateExp lam 1 y ≤ Q₁ := by
    intro y hy
    have hy_pos := hball_pos y hy
    have hy_b := hball_bounds y hy
    refine le_trans ?_ (le_max_left Q 1)
    dsimp only [Q]
    split_ifs with hlam
    · subst hlam
      rw [Real.degenerateExp_zero_left, one_mul]
      have hyt : |y - t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      exact Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hyt).2])
    · rcases lt_or_gt_of_ne hlam with hneg | hpos_lam
      · rw [Real.degenerateExp_of_ne_zero hlam]
        have hexp_nonpos : 1 / lam ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hneg.le
        exact (Real.rpow_le_rpow_of_nonpos hm₀_pos hy_b.1 hexp_nonpos).trans (le_max_right _ _)
      · rw [Real.degenerateExp_of_ne_zero hlam]
        have hexp_nonneg : 0 ≤ 1 / lam := div_nonneg zero_le_one hpos_lam.le
        exact (Real.rpow_le_rpow hy_pos.le hy_b.2 hexp_nonneg).trans (le_max_left _ _)
  let g : ℕ → ℝ → BosonFockSpace := fun n s ↦
    ((Real.degenerateExp lam (n : ℝ) s : ℂ) * (ψ : BosonFockSpace) n) • numberStateVec n
  let g' : ℕ → ℝ → BosonFockSpace := fun n s ↦
    (((n : ℝ) * Real.degenerateExp lam ((n : ℝ) - lam) s : ℂ) * (ψ : BosonFockSpace) n) •
      numberStateVec n
  let u : ℕ → ℝ := fun n ↦
    C₀ * ((4 : ℝ)⁻¹ ^ n + (16 * Q₁ ^ 2) ^ n * ‖(ψ : BosonFockSpace) n‖ ^ 2)
  have hu_sum : Summable u :=
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).add
      (ψ.2 (16 * Q₁ ^ 2) (by positivity))).mul_left C₀
  have hgd : ∀ n : ℕ, ∀ y : ℝ, y ∈ Metric.ball t r → HasDerivAt (g n) (g' n y) y := by
    intro n y hy
    have hd_real := hasDerivAt_degenerateExp (lam := lam) (n : ℝ) (hball_pos y hy)
    let w : BosonFockSpace := (ψ : BosonFockSpace) n • numberStateVec n
    let L : ℝ →L[ℝ] BosonFockSpace := (ContinuousLinearMap.id ℝ ℝ).smulRight w
    have hd_vec : HasDerivAt (fun s : ℝ ↦ L (Real.degenerateExp lam (n : ℝ) s))
        (L ((n : ℝ) * Real.degenerateExp lam ((n : ℝ) - lam) y)) y :=
      HasFDerivAt.comp_hasDerivAt (x := y) L.hasFDerivAt hd_real
    refine (hd_vec.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · change ((Real.degenerateExp lam (n : ℝ) s : ℂ) * (ψ : BosonFockSpace) n) •
        numberStateVec n = (Real.degenerateExp lam (n : ℝ) s : ℝ) • w
      dsimp only [w]
      rw [← smul_smul, ← IsScalarTower.algebraMap_smul ℂ (Real.degenerateExp lam (n : ℝ) s) w]
      rfl
    · change (((n : ℝ) * Real.degenerateExp lam ((n : ℝ) - lam) y : ℝ) • w) =
        ((n : ℂ) * (Real.degenerateExp lam ((n : ℝ) - lam) y : ℂ) * (ψ : BosonFockSpace) n) •
          numberStateVec n
      dsimp only [w]
      rw [← IsScalarTower.algebraMap_smul ℂ
          ((n : ℝ) * Real.degenerateExp lam ((n : ℝ) - lam) y) w,
        Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_natCast, smul_smul]
  have hn_sq_le : ∀ n : ℕ, ((n : ℝ) ^ 2) ≤ (4 : ℝ) ^ n := fun n ↦ by
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
    calc
      ((n : ℝ) ^ 2) ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn2 2
      _ = ((2 : ℝ) ^ 2) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]
      _ = (4 : ℝ) ^ n := by norm_num
  have hg'_bound : ∀ n : ℕ, ∀ y : ℝ, y ∈ Metric.ball t r → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hy_pos := hball_pos y hy
    have hdeg_split : Real.degenerateExp lam ((n : ℝ) - lam) y =
        (Real.degenerateExp lam 1 y) ^ n * Real.degenerateExp lam (-lam) y := by
      rw [sub_eq_add_neg, Real.degenerateExp_add (n : ℝ) (-lam) y hy_pos,
        degenerateExp_natCast_eq_pow' hy_pos n]
    have hdeg_pos1 : 0 ≤ Real.degenerateExp lam 1 y := (degenerateExp_pos_of_pos' 1 hy_pos).le
    have hdeg_bound : Real.degenerateExp lam ((n : ℝ) - lam) y ≤ C₀ * Q₁ ^ n := by
      rw [hdeg_split, mul_comm]
      exact mul_le_mul (hdeg_neg_bound y hy)
        (pow_le_pow_left₀ hdeg_pos1 (hdeg_one_bound y hy) n)
        (pow_nonneg hdeg_pos1 n) hC₀_pos.le
    have hnorm_g' : ‖g' n y‖ =
        (n : ℝ) * Real.degenerateExp lam ((n : ℝ) - lam) y * ‖(ψ : BosonFockSpace) n‖ := by
      change ‖((n : ℂ) * (Real.degenerateExp lam ((n : ℝ) - lam) y : ℂ) *
        (ψ : BosonFockSpace) n) • numberStateVec n‖ = _
      have hnonneg : 0 ≤ Real.degenerateExp lam ((n : ℝ) - lam) y :=
        (degenerateExp_pos_of_pos' ((n : ℝ) - lam) hy_pos).le
      rw [norm_smul, norm_numberStateVec, mul_one, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hnonneg]
    let a : ℝ := (2 : ℝ)⁻¹ ^ n
    let b : ℝ := (2 : ℝ) ^ n * (n : ℝ) * Q₁ ^ n * ‖(ψ : BosonFockSpace) n‖
    have hab : a * b = (n : ℝ) * Q₁ ^ n * ‖(ψ : BosonFockSpace) n‖ := by
      have hab_grp : a * b =
          ((2 : ℝ)⁻¹ * 2) ^ n * ((n : ℝ) * Q₁ ^ n * ‖(ψ : BosonFockSpace) n‖) := by
        dsimp only [a, b]
        rw [mul_pow]
        ring
      rw [hab_grp, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
    have ha_sq : a ^ 2 = (4 : ℝ)⁻¹ ^ n := by
      dsimp only [a]
      rw [← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    have hb_sq : b ^ 2 ≤ (16 * Q₁ ^ 2) ^ n * ‖(ψ : BosonFockSpace) n‖ ^ 2 := by
      dsimp only [b]
      have h2sq : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      have hQsq : (Q₁ ^ n) ^ 2 = (Q₁ ^ 2) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]
      calc
        ((2 : ℝ) ^ n * (n : ℝ) * Q₁ ^ n * ‖(ψ : BosonFockSpace) n‖) ^ 2
          = ((2 : ℝ) ^ n) ^ 2 * ((n : ℝ) ^ 2) * (Q₁ ^ n) ^ 2 * ‖(ψ : BosonFockSpace) n‖ ^ 2 := by
            ring
        _ ≤ (4 : ℝ) ^ n * (4 : ℝ) ^ n * (Q₁ ^ 2) ^ n * ‖(ψ : BosonFockSpace) n‖ ^ 2 := by
            rw [h2sq, hQsq]
            gcongr
            exact hn_sq_le n
        _ = (16 * Q₁ ^ 2) ^ n * ‖(ψ : BosonFockSpace) n‖ ^ 2 := by
            rw [← mul_pow (4 : ℝ) (4 : ℝ) n, ← mul_pow (4 * 4 : ℝ) (Q₁ ^ 2) n]
            norm_num
    have hab_le : a * b ≤ a ^ 2 + b ^ 2 := by
      have ha_nn : 0 ≤ a := by positivity
      have hb_nn : 0 ≤ b := by positivity
      nlinarith [sq_nonneg (a - b), mul_nonneg ha_nn hb_nn]
    calc
      ‖g' n y‖ = (n : ℝ) * Real.degenerateExp lam ((n : ℝ) - lam) y * ‖(ψ : BosonFockSpace) n‖ :=
        hnorm_g'
      _ ≤ (n : ℝ) * (C₀ * Q₁ ^ n) * ‖(ψ : BosonFockSpace) n‖ := by gcongr
      _ = C₀ * (a * b) := by rw [hab]; ring
      _ ≤ C₀ * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left hab_le hC₀_pos.le
      _ ≤ C₀ * ((4 : ℝ)⁻¹ ^ n + (16 * Q₁ ^ 2) ^ n * ‖(ψ : BosonFockSpace) n‖ ^ 2) := by
        rw [ha_sq]; gcongr
      _ = u n := rfl
  have hg_hasSum : ∀ s : ℝ, 0 < 1 + lam * s →
      HasSum (fun n : ℕ ↦ g n s) (bosonNumberDegExp lam s ψ : BosonFockSpace) := by
    intro s hs
    refine (lp.hasSum_single ENNReal.ofNat_ne_top
      (bosonNumberDegExp lam s ψ : BosonFockSpace)).congr_fun fun n ↦ ?_
    change ((Real.degenerateExp lam (n : ℝ) s : ℂ) * (ψ : BosonFockSpace) n) • numberStateVec n =
      lp.single 2 n ((bosonNumberDegExp lam s ψ : BosonFockSpace) n)
    rw [bosonNumberDegExp_apply_coe_of_pos hs, numberStateVec_def, ← lp.single_smul,
      smul_eq_mul, mul_one]
  have hg'_hasSum :
      HasSum (fun n : ℕ ↦ g' n t)
        ((bosonNumber * bosonDegExp lam (-lam) t) ψ : BosonFockSpace) := by
    refine (lp.hasSum_single ENNReal.ofNat_ne_top
      ((bosonNumber * bosonDegExp lam (-lam) t) ψ : BosonFockSpace)).congr_fun fun n ↦ ?_
    change ((n : ℂ) * (Real.degenerateExp lam ((n : ℝ) - lam) t : ℂ) * (ψ : BosonFockSpace) n) •
        numberStateVec n =
      lp.single 2 n (((bosonNumber * bosonDegExp lam (-lam) t) ψ : BosonFockSpace) n)
    rw [mul_apply_eq_comp, bosonNumber_apply_coe, bosonDegExp_apply_coe_of_pos hpos,
      numberStateVec_def, ← lp.single_smul, smul_eq_mul, mul_one, ← mul_assoc, sub_eq_add_neg]
  have ht_mem : t ∈ Metric.ball t r := Metric.mem_ball_self hr_pos
  have htsum_deriv : HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, g n s) (∑' n : ℕ, g' n t) t :=
    hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball t r).isPreconnected hgd hg'_bound ht_mem (hg_hasSum t hpos).summable ht_mem
  have hev_eq : (fun s : ℝ ↦ ∑' n : ℕ, g n s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (bosonNumberDegExp lam s ψ : BosonFockSpace) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht_mem) fun s hs ↦
      (hg_hasSum s (hball_pos s hs)).tsum_eq
  rw [hg'_hasSum.tsum_eq] at htsum_deriv
  exact htsum_deriv.congr_of_eventuallyEq hev_eq.symm

/-- Operator-expectation form of the time derivative:
$\frac{\mathrm{d}}{\mathrm{d}t} f_{\lambda, z}(t) =
\mathrm{Re}\,\langle z | a^\dagger a\, e_\lambda^{a^\dagger a - \lambda}(t) | z \rangle$ on
$\{1 + \lambda t > 0\}$, obtained directly by differentiating through the inner product. -/
theorem hasDerivAt_coherentDegExpFun_inner {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    HasDerivAt (coherentDegExpFun lam z)
      (⟪coherentStateVec z,
          ((bosonNumber * bosonDegExp lam (-lam) t) (coherentState z) : BosonFockSpace)⟫_ℂ).re
      t := by
  let L : BosonFockSpace →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ (coherentStateVec z)).restrictScalars ℝ)
  exact HasFDerivAt.comp_hasDerivAt (x := t) L.hasFDerivAt
    (hasDerivAt_bosonNumberDegExp hpos (coherentState z))

/-- Time-derivative ODE relation
$\frac{\mathrm{d}}{\mathrm{d}t} f_{\lambda, z}(t) =
e_\lambda^{1 - \lambda}(t)\, |z|^2 f_{\lambda, z}(t)$ on $\{1 + \lambda t > 0\}$, deduced from
operator-intertwining evaluation of $\frac{\mathrm{d}}{\mathrm{d}t} \langle z |
e_\lambda^{a^\dagger a}(t) | z \rangle$. -/
theorem hasDerivAt_coherentDegExpFun {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    HasDerivAt (coherentDegExpFun lam z)
      (Real.degenerateExp lam (1 - lam) t * ‖z‖ ^ 2 * coherentDegExpFun lam z t) t := by
  have hd := hasDerivAt_coherentDegExpFun_inner hpos z
  rw [inner_coherentState_bosonNumber_mul_bosonDegExp_neg_lam hpos z, Complex.ofReal_re] at hd
  exact hd

/-- Derivative value
$f_{\lambda, z}'(t) = e_\lambda^{1 - \lambda}(t)\, |z|^2 f_{\lambda, z}(t)$ on
$\{1 + \lambda t > 0\}$. -/
theorem deriv_coherentDegExpFun {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    deriv (coherentDegExpFun lam z) t =
      Real.degenerateExp lam (1 - lam) t * ‖z‖ ^ 2 * coherentDegExpFun lam z t :=
  (hasDerivAt_coherentDegExpFun hpos z).deriv

/-- Logarithmic-derivative identity
$\frac{f_{\lambda, z}'(t)}{f_{\lambda, z}(t)} = e_\lambda^{1 - \lambda}(t)\, |z|^2$ on
$\{1 + \lambda t > 0\}$. -/
theorem deriv_div_coherentDegExpFun {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    deriv (coherentDegExpFun lam z) t / coherentDegExpFun lam z t =
      Real.degenerateExp lam (1 - lam) t * ‖z‖ ^ 2 := by
  rw [deriv_coherentDegExpFun hpos z, mul_div_cancel_right₀ _ (coherentDegExpFun_pos hpos z).ne']

/-- Differential-equation equivalence
$f_{\lambda, z}'(t) = e_\lambda^{1 - \lambda}(t)\, |z|^2 f_{\lambda, z}(t) \iff
\frac{f_{\lambda, z}'(t)}{f_{\lambda, z}(t)} = e_\lambda^{1 - \lambda}(t)\, |z|^2$ on
$\{1 + \lambda t > 0\}$. -/
theorem deriv_coherentDegExpFun_eq_iff {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    deriv (coherentDegExpFun lam z) t =
        Real.degenerateExp lam (1 - lam) t * ‖z‖ ^ 2 * coherentDegExpFun lam z t ↔
      deriv (coherentDegExpFun lam z) t / coherentDegExpFun lam z t =
        Real.degenerateExp lam (1 - lam) t * ‖z‖ ^ 2 :=
  (div_eq_iff (coherentDegExpFun_pos hpos z).ne').symm

private lemma one_add_mul_pos_of_mem_uIcc' {lam t s : ℝ} (hpos : 0 < 1 + lam * t)
    (hs : s ∈ Set.uIcc 0 t) : 0 < 1 + lam * s := by
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht, Set.mem_Icc] at hs
    rcases le_total 0 lam with hlam | hlam <;> nlinarith
  · rw [Set.uIcc_of_ge ht, Set.mem_Icc] at hs
    rcases le_total 0 lam with hlam | hlam <;> nlinarith

/-- Integral recovery of the logarithm:
$\log f_{\lambda, z}(t) = \int_0^t \frac{f_{\lambda, z}'(s)}{f_{\lambda, z}(s)}\, \mathrm{d}s$
on $\{1 + \lambda t > 0\}$. -/
theorem log_coherentDegExpFun_eq_integral_deriv_div {lam t : ℝ} (hpos : 0 < 1 + lam * t)
    (z : ℂ) :
    Real.log (coherentDegExpFun lam z t) =
      ∫ s in (0 : ℝ)..t, deriv (coherentDegExpFun lam z) s / coherentDegExpFun lam z s := by
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun x ↦ Real.log (coherentDegExpFun lam z x))
        (deriv (coherentDegExpFun lam z) s / coherentDegExpFun lam z s) s := fun s hs ↦ by
    have hs_pos := one_add_mul_pos_of_mem_uIcc' hpos hs
    have hf := hasDerivAt_coherentDegExpFun hs_pos z
    rw [← deriv_coherentDegExpFun hs_pos z] at hf
    exact hf.log (coherentDegExpFun_pos hs_pos z).ne'
  have hcont_exp : ContinuousOn (fun s : ℝ ↦ Real.degenerateExp lam (1 - lam) s * ‖z‖ ^ 2)
      (Set.uIcc 0 t) := fun s hs ↦
    ((hasDerivAt_degenerateExp (1 - lam)
      (one_add_mul_pos_of_mem_uIcc' hpos hs)).continuousAt.mul
        continuousAt_const).continuousWithinAt
  have hcont : ContinuousOn
      (fun s : ℝ ↦ deriv (coherentDegExpFun lam z) s / coherentDegExpFun lam z s)
      (Set.uIcc 0 t) :=
    hcont_exp.congr fun s hs ↦ deriv_div_coherentDegExpFun (one_add_mul_pos_of_mem_uIcc' hpos hs) z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    coherentDegExpFun_zero, Real.log_one, sub_zero]

/-- Substitution of the ODE into the logarithmic integral:
$\int_0^t \frac{f_{\lambda, z}'(s)}{f_{\lambda, z}(s)}\, \mathrm{d}s =
\int_0^t |z|^2 e_\lambda^{1 - \lambda}(s)\, \mathrm{d}s$ on $\{1 + \lambda t > 0\}$. -/
theorem integral_deriv_div_coherentDegExpFun_eq {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    ∫ s in (0 : ℝ)..t, deriv (coherentDegExpFun lam z) s / coherentDegExpFun lam z s =
      ∫ s in (0 : ℝ)..t, ‖z‖ ^ 2 * Real.degenerateExp lam (1 - lam) s := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [deriv_div_coherentDegExpFun (one_add_mul_pos_of_mem_uIcc' hpos hs) z, mul_comm]

/-- Logarithmic solution of the coherent-state ODE:
$\log f_{\lambda, z}(t) = (e_\lambda(t) - 1) |z|^2$ on $\{1 + \lambda t > 0\}$. -/
theorem log_coherentDegExpFun {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    Real.log (coherentDegExpFun lam z t) = (Real.degenerateExp lam 1 t - 1) * ‖z‖ ^ 2 := by
  rw [log_coherentDegExpFun_eq_integral_deriv_div hpos z,
    integral_deriv_div_coherentDegExpFun_eq hpos z, intervalIntegral.integral_const_mul,
    intervalIntegral_degenerateExp_one_sub hpos, mul_comm]

/-- Closed exponential evaluation $f_{\lambda, z}(t) = \exp(|z|^2 (e_\lambda(t) - 1))$ on
$\{1 + \lambda t > 0\}$, obtained by exponentiating the ODE solution `log_coherentDegExpFun`. -/
theorem coherentDegExpFun_eq_exp_of_pos {lam t : ℝ} (hpos : 0 < 1 + lam * t) (z : ℂ) :
    coherentDegExpFun lam z t = Real.exp (‖z‖ ^ 2 * (Real.degenerateExp lam 1 t - 1)) := by
  rw [← Real.exp_log (coherentDegExpFun_pos hpos z), log_coherentDegExpFun hpos z, mul_comm]

/-- Exponential series expansion in powers of $|z|^2$:
$f_{\lambda, z}(t) = \sum_{l=0}^{\infty} |z|^{2l} \frac{1}{l!} (e_\lambda(t) - 1)^l$ on
$\{1 + \lambda t > 0\}$. -/
theorem hasSum_coherentDegExpFun_degExp_sub_one_pow {lam t : ℝ} (hpos : 0 < 1 + lam * t)
    (z : ℂ) :
    HasSum (fun l : ℕ ↦
        (‖z‖ ^ 2) ^ l * (1 / (l.factorial : ℝ) * (Real.degenerateExp lam 1 t - 1) ^ l))
      (coherentDegExpFun lam z t) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp ((Real.degenerateExp lam 1 t - 1) * ‖z‖ ^ 2)
  rw [← Real.exp_eq_exp_ℝ, ← log_coherentDegExpFun hpos z,
    Real.exp_log (coherentDegExpFun_pos hpos z)] at hexp
  refine hexp.congr_fun fun l ↦ ?_
  rw [log_coherentDegExpFun hpos z, mul_pow]; ring

/-- `tsum` form
$f_{\lambda, z}(t) = \sum_{l=0}^{\infty} |z|^{2l} \frac{1}{l!} (e_\lambda(t) - 1)^l$ on
$\{1 + \lambda t > 0\}$. -/
theorem tsum_coherentDegExpFun_degExp_sub_one_pow {lam t : ℝ} (hpos : 0 < 1 + lam * t)
    (z : ℂ) :
    coherentDegExpFun lam z t =
      ∑' l : ℕ, (‖z‖ ^ 2) ^ l * (1 / (l.factorial : ℝ) * (Real.degenerateExp lam 1 t - 1) ^ l) :=
  (hasSum_coherentDegExpFun_degExp_sub_one_pow hpos z).tsum_eq.symm

private lemma abs_degenerateStirlingFirst_le_neg_abs (lam : ℝ) (n m : ℕ) :
    |degenerateStirlingFirst lam n m| ≤ degenerateStirlingFirst (-|lam|) n m := by
  rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  have hneg : ((-1 : ℝ) ^ (n - m) * (n.stirlingFirst m : ℝ)) * (-|lam|) ^ (n - m) =
      (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) := by
    rw [neg_pow |lam|, mul_comm ((-1 : ℝ) ^ (n - m)) (|lam| ^ (n - m))]
    have hsq : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - m) = 1 := by rw [← mul_pow]; simp
    linear_combination (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) * hsq
  rw [hneg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow]

private lemma degenerateStirlingSecond_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (n k : ℕ) :
    0 ≤ degenerateStirlingSecond lam n k := by
  rw [degenerateStirlingSecond_def]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (Nat.cast_nonneg _)
  rw [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  have hpow : (-1 : ℝ) ^ (n - m) * lam ^ (n - m) = (-lam) ^ (n - m) := by
    rw [← mul_pow]; congr 1; ring
  rw [mul_assoc, mul_comm (n.stirlingFirst m : ℝ), ← mul_assoc, hpow]
  exact mul_nonneg (pow_nonneg (neg_nonneg.mpr hlam) _) (Nat.cast_nonneg _)

private lemma abs_degenerateStirlingSecond_le_neg_abs (lam : ℝ) (n k : ℕ) :
    |degenerateStirlingSecond lam n k| ≤ degenerateStirlingSecond (-|lam|) n k := by
  rw [degenerateStirlingSecond_def, degenerateStirlingSecond_def]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ ↦ ?_)
  have hnonneg : |(m.stirlingSecond k : ℝ)| = (m.stirlingSecond k : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_mul, hnonneg]
  exact mul_le_mul_of_nonneg_right (abs_degenerateStirlingFirst_le_neg_abs lam n m)
    (Nat.cast_nonneg _)

/-- Swapped double-series representation
$f_{\lambda, z}(t) =
\sum_{l=0}^{\infty} \Bigl(\sum_{m=0}^{\infty} S_{2, \lambda}(m + l, l)
\frac{t^{m + l}}{(m + l)!}\Bigr) |z|^{2l}$ for $|\lambda t| < 1$. -/
theorem hasSum_coherentDegExpFun_swapped {lam t : ℝ} (ht : |lam * t| < 1) (z : ℂ) :
    HasSum (fun l : ℕ ↦
        (∑' m : ℕ, degenerateStirlingSecond lam (m + l) l *
          (t ^ (m + l) / ((m + l).factorial : ℝ))) * (‖z‖ ^ 2) ^ l)
      (coherentDegExpFun lam z t) := by
  let mu : ℝ := -|lam|
  have hmu : |(mu * |t|)| < 1 := by simpa [mu, abs_mul] using ht
  let f : ℕ × ℕ → ℝ := fun p ↦
    degenerateStirlingSecond lam p.1 p.2 * (t ^ p.1 / (p.1.factorial : ℝ)) * (‖z‖ ^ 2) ^ p.2
  let g : ℕ × ℕ → ℝ := fun p ↦
    degenerateStirlingSecond mu p.1 p.2 * (|t| ^ p.1 / (p.1.factorial : ℝ)) * (‖z‖ ^ 2) ^ p.2
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    mul_nonneg
      (mul_nonneg (degenerateStirlingSecond_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) _ _)
        (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _)))
      (pow_nonneg (sq_nonneg _) _)
  have hg_row : ∀ k : ℕ, ∑' l : ℕ, g (k, l) =
      degenerateBellPoly mu (‖z‖ ^ 2) k * (|t| ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [tsum_eq_sum (s := Finset.range (k + 1))]
    · rw [degenerateBellPoly_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [g]; ring
    · intro l hl; rw [Finset.mem_range, not_lt] at hl; dsimp only [g]
      rw [degenerateStirlingSecond_eq_zero_of_lt mu (Nat.lt_of_succ_le hl), zero_mul, zero_mul]
  have hg_row_sum : ∀ k : ℕ, Summable (fun l : ℕ ↦ g (k, l)) := fun k ↦
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun l hl ↦ by
      rw [Finset.mem_range, not_lt] at hl; dsimp only [g]
      rw [degenerateStirlingSecond_eq_zero_of_lt mu (Nat.lt_of_succ_le hl), zero_mul, zero_mul]
  have hg_outer : Summable (fun k : ℕ ↦ ∑' l : ℕ, g (k, l)) := by
    simp_rw [hg_row]
    exact (hasSum_coherentDegExpFun_degenerateBellPoly hmu z).summable
  have hg_sum : Summable g := (summable_prod_of_nonneg hg_nonneg).mpr ⟨hg_row_sum, hg_outer⟩
  have hf_bound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
    have hfac_abs : |(p.1.factorial : ℝ)| = (p.1.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    have hz_abs : |(‖z‖ ^ 2) ^ p.2| = (‖z‖ ^ 2) ^ p.2 :=
      abs_of_nonneg (pow_nonneg (sq_nonneg _) _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, hfac_abs, hz_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_degenerateStirlingSecond_le_neg_abs lam p.1 p.2)
        (by positivity))
      (pow_nonneg (sq_nonneg _) _)
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_bound
  have hf_row : ∀ k : ℕ, ∑' l : ℕ, f (k, l) =
      degenerateBellPoly lam (‖z‖ ^ 2) k * (t ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [tsum_eq_sum (s := Finset.range (k + 1))]
    · rw [degenerateBellPoly_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [f]; ring
    · intro l hl; rw [Finset.mem_range, not_lt] at hl; dsimp only [f]
      rw [degenerateStirlingSecond_eq_zero_of_lt lam (Nat.lt_of_succ_le hl), zero_mul, zero_mul]
  have hf_outer : ∑' k : ℕ, ∑' l : ℕ, f (k, l) = coherentDegExpFun lam z t := by
    simp_rw [hf_row]
    exact (hasSum_coherentDegExpFun_degenerateBellPoly ht z).tsum_eq
  have hf_prod : HasSum (fun l : ℕ ↦ ∑' k : ℕ, f (k, l)) (coherentDegExpFun lam z t) := by
    have h1 : ∑' p : ℕ × ℕ, f p = ∑' k : ℕ, ∑' l : ℕ, f (k, l) := hf_sum.tsum_prod
    have h2 : ∑' q : ℕ × ℕ, f (q.2, q.1) = ∑' l : ℕ, ∑' k : ℕ, f (k, l) :=
      hf_sum.prod_symm.tsum_prod
    have h3 : ∑' q : ℕ × ℕ, f (q.2, q.1) = ∑' p : ℕ × ℕ, f p :=
      (Equiv.prodComm ℕ ℕ).tsum_eq f
    have hprod := (hf_sum.prod_symm.prod).hasSum
    simp only [Prod.swap_prod_mk] at hprod
    rwa [← h2, h3, h1, hf_outer] at hprod
  refine hf_prod.congr_fun fun l ↦ ?_
  have hcol_sum : Summable (fun k : ℕ ↦ f (k, l)) := hf_sum.prod_symm.prod_factor l
  have hvanish : ∑ k ∈ Finset.range l, f (k, l) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      dsimp only [f]
      rw [degenerateStirlingSecond_eq_zero_of_lt lam (Finset.mem_range.mp hk), zero_mul, zero_mul]
  have hshift := (hasSum_nat_add_iff' l).mpr hcol_sum.hasSum
  rw [hvanish, sub_zero] at hshift
  rw [hshift.tsum_eq.symm]
  exact tsum_mul_right.symm

/-- `tsum` form of the swapped double-series expansion for $|\lambda t| < 1$. -/
theorem tsum_coherentDegExpFun_swapped {lam t : ℝ} (ht : |lam * t| < 1) (z : ℂ) :
    coherentDegExpFun lam z t =
      ∑' l : ℕ,
        (∑' m : ℕ, degenerateStirlingSecond lam (m + l) l *
          (t ^ (m + l) / ((m + l).factorial : ℝ))) * (‖z‖ ^ 2) ^ l :=
  (hasSum_coherentDegExpFun_swapped ht z).tsum_eq.symm

private lemma exists_abs_le_of_summable {a : ℕ → ℝ} (ha : Summable a) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, |a j| ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha.tendsto_atTop_zero 1 zero_lt_one
  refine ⟨1 + ∑ j ∈ Finset.range N, |a j|, ?_, fun j ↦ ?_⟩
  · have : 0 ≤ ∑ j ∈ Finset.range N, |a j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  · by_cases hj : j < N
    · have hle : |a j| ≤ ∑ i ∈ Finset.range N, |a i| :=
        Finset.single_le_sum (f := fun i ↦ |a i|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr hj)
      linarith
    · have h1 : |a j| < 1 := by
        simpa [Real.dist_eq, sub_zero] using hN j (not_lt.mp hj)
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, |a i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith

private lemma coeff_eq_zero_of_hasSum_unit_interval {c : ℕ → ℝ}
    (hc : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasSum (fun j : ℕ ↦ c j * u ^ j) 0) :
    ∀ l : ℕ, c l = 0 := by
  have hc1_sum : Summable c := by
    simpa using (hc 1 ⟨zero_le_one, le_rfl⟩).summable
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_abs_le_of_summable hc1_sum
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_contra hcl
    let u : ℝ := min (1 / 2 : ℝ) (|c l| / (4 * C))
    have hu_pos : 0 < u := lt_min (by norm_num) (div_pos (abs_pos.mpr hcl) (by linarith))
    have hu_le_half : u ≤ 1 / 2 := min_le_left _ _
    have hu_le_one : u ≤ 1 := hu_le_half.trans (by norm_num)
    have hu_le_bound : u ≤ |c l| / (4 * C) := min_le_right _ _
    have hsum_u := hc u ⟨hu_pos.le, hu_le_one⟩
    have hpre : ∑ j ∈ Finset.range l, c j * u ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj), zero_mul]
    have hshift : HasSum (fun m : ℕ ↦ c (m + l) * u ^ (m + l)) 0 := by
      have h := (hasSum_nat_add_iff' l).mpr hsum_u
      simpa [hpre] using h
    have hdiv : HasSum (fun m : ℕ ↦ c (m + l) * u ^ m) 0 := by
      simpa using (hshift.div_const (u ^ l)).congr_fun fun m ↦ by
        have hul : u ^ l ≠ 0 := pow_ne_zero l hu_pos.ne'
        rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hul]
    have htail : HasSum (fun m : ℕ ↦ c (m + 1 + l) * u ^ (m + 1)) (-c l) := by
      have h := (hasSum_nat_add_iff' 1).mpr hdiv
      simpa [Finset.sum_range_one] using h.congr_fun fun m ↦ by
        rw [show m + 1 + l = m + l + 1 by omega]
    have hgeom : Summable (fun m : ℕ ↦ C * u ^ (m + 1)) :=
      ((summable_geometric_of_lt_one hu_pos.le (by linarith)).mul_right u).mul_left C |>.congr
        fun m ↦ by rw [pow_succ]
    have htail_abs : Summable (fun m : ℕ ↦ ‖c (m + 1 + l) * u ^ (m + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu_pos.le]
        exact mul_le_mul_of_nonneg_right (hC_bound _) (pow_nonneg hu_pos.le _)) hgeom
    have hnorm : |c l| ≤ ∑' m : ℕ, C * u ^ (m + 1) := by
      have hts : |c l| = ‖∑' m : ℕ, c (m + 1 + l) * u ^ (m + 1)‖ := by
        rw [htail.tsum_eq, Real.norm_eq_abs, abs_neg]
      rw [hts]
      refine (norm_tsum_le_tsum_norm htail_abs).trans (htail_abs.tsum_le_tsum (fun m ↦ ?_) hgeom)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu_pos.le]
      exact mul_le_mul_of_nonneg_right (hC_bound _) (pow_nonneg hu_pos.le _)
    have hgeom_val : ∑' m : ℕ, C * u ^ (m + 1) = C * u * (1 - u)⁻¹ := by
      simp_rw [pow_succ', ← mul_assoc, tsum_mul_left, tsum_geometric_of_lt_one hu_pos.le
        (by linarith)]
    have hinv_le : (1 - u)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have hfinal : |c l| ≤ 2 * C * u := calc
      |c l| ≤ ∑' m : ℕ, C * u ^ (m + 1) := hnorm
      _ = C * u * (1 - u)⁻¹ := hgeom_val
      _ ≤ C * u * 2 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 2 * C * u := by ring
    have hcontra : |c l| ≤ |c l| / 2 := calc
      |c l| ≤ 2 * C * u := hfinal
      _ ≤ 2 * C * (|c l| / (4 * C)) := mul_le_mul_of_nonneg_left hu_le_bound (by positivity)
      _ = |c l| / 2 := by field_simp [hC_pos.ne']; norm_num
    linarith [abs_pos.mpr hcl]

private lemma powSeries_eq_of_hasSum_Icc {a b : ℕ → ℝ} {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ u ∈ Set.Icc 0 R, HasSum (fun l ↦ a l * u ^ l) (g u))
    (hb : ∀ u ∈ Set.Icc 0 R, HasSum (fun l ↦ b l * u ^ l) (g u)) :
    ∀ l : ℕ, a l = b l := by
  let c : ℕ → ℝ := fun j ↦ (a j - b j) * R ^ j
  have hc : ∀ v ∈ Set.Icc (0 : ℝ) 1, HasSum (fun j : ℕ ↦ c j * v ^ j) 0 := fun v hv ↦ by
    have hRv : R * v ∈ Set.Icc 0 R := ⟨mul_nonneg hR.le hv.1, mul_le_of_le_one_right hR.le hv.2⟩
    have hdiff := (ha (R * v) hRv).sub (hb (R * v) hRv)
    rw [sub_self] at hdiff
    refine hdiff.congr_fun fun j ↦ ?_
    dsimp only [c]
    rw [mul_pow]; ring
  intro l
  have hcl := coeff_eq_zero_of_hasSum_unit_interval hc l
  dsimp only [c] at hcl
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcl).resolve_right (pow_ne_zero l hR.ne'))

private lemma powSeries_eq_of_hasSum_nonneg {a b : ℕ → ℝ} {g : ℝ → ℝ}
    (ha : ∀ u : ℝ, 0 ≤ u → HasSum (fun l ↦ a l * u ^ l) (g u))
    (hb : ∀ u : ℝ, 0 ≤ u → HasSum (fun l ↦ b l * u ^ l) (g u)) :
    ∀ l : ℕ, a l = b l :=
  powSeries_eq_of_hasSum_Icc zero_lt_one (fun u hu ↦ ha u hu.1) (fun u hu ↦ hb u hu.1)

/-- Second Fock-space derivation of the shifted exponential generating series of degenerate Stirling
numbers of the second kind:
$\frac{1}{l!}(e_\lambda(t) - 1)^l =
\sum_{m=0}^{\infty} S_{2, \lambda}(m + l, l) \frac{t^{m + l}}{(m + l)!}$ for $|\lambda t| < 1$,
obtained by comparing coefficients of $|z|^{2l}$ between the ODE expansion and the swapped
coherent-state series. -/
theorem inv_factorial_mul_degenerateExp_sub_one_pow_via_coherent {lam t : ℝ} (ht : |lam * t| < 1)
    (l : ℕ) :
    (1 / (l.factorial : ℝ)) * (Real.degenerateExp lam 1 t - 1) ^ l =
      ∑' m : ℕ,
        degenerateStirlingSecond lam (m + l) l * (t ^ (m + l) / ((m + l).factorial : ℝ)) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  refine powSeries_eq_of_hasSum_nonneg
    (a := fun j ↦ (1 / (j.factorial : ℝ)) * (Real.degenerateExp lam 1 t - 1) ^ j)
    (b := fun j ↦ ∑' m : ℕ,
      degenerateStirlingSecond lam (m + j) j * (t ^ (m + j) / ((m + j).factorial : ℝ)))
    (g := fun u ↦ coherentDegExpFun lam (Real.sqrt u : ℂ) t) ?_ ?_ l
  · intro u hu
    have hnorm : ‖(Real.sqrt u : ℂ)‖ ^ 2 = u := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u), Real.sq_sqrt hu]
    refine (hasSum_coherentDegExpFun_degExp_sub_one_pow hpos (Real.sqrt u : ℂ)).congr_fun
      fun j ↦ ?_
    rw [hnorm, mul_comm]
  · intro u hu
    have hnorm : ‖(Real.sqrt u : ℂ)‖ ^ 2 = u := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u), Real.sq_sqrt hu]
    refine (hasSum_coherentDegExpFun_swapped ht (Real.sqrt u : ℂ)).congr_fun fun j ↦ ?_
    rw [hnorm]

private def natGeEquiv (l : ℕ) : ℕ ≃ {k : ℕ // l ≤ k} where
  toFun m := ⟨m + l, Nat.le_add_left l m⟩
  invFun k := (k : ℕ) - l
  left_inv m := Nat.add_sub_cancel m l
  right_inv k := Subtype.ext (Nat.sub_add_cancel k.2)

/-- Subtype-indexed exponential generating series of degenerate Stirling numbers of the second
kind (Eq. (6)) via coherent states:
$\sum_{k \ge l} S_{2, \lambda}(k, l) \frac{t^k}{k!} = \frac{1}{l!}(e_\lambda(t) - 1)^l$ over
`{k : ℕ // l ≤ k}` for $|\lambda t| < 1$. -/
theorem hasSum_subtype_ge_degenerateStirlingSecond_div_factorial_via_coherent {lam t : ℝ}
    (ht : |lam * t| < 1) (l : ℕ) :
    HasSum (fun k : {k : ℕ // l ≤ k} ↦
        degenerateStirlingSecond lam (k : ℕ) l * (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)))
      ((1 / (l.factorial : ℝ)) * (Real.degenerateExp lam 1 t - 1) ^ l) := by
  rw [← (natGeEquiv l).hasSum_iff]
  have hsum : Summable (fun m : ℕ ↦
      degenerateStirlingSecond lam (m + l) l * (t ^ (m + l) / ((m + l).factorial : ℝ))) := by
    have hmaj : Summable (fun m : ℕ ↦
        |degenerateStirlingSecond lam (m + l) l * (t ^ (m + l) / ((m + l).factorial : ℝ))|) := by
      let mu : ℝ := -|lam|
      have hmu : |(mu * |t|)| < 1 := by simpa [mu, abs_mul] using ht
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        ((hasSum_coherentDegExpFun_degenerateBellPoly hmu (1 : ℂ)).summable.comp_injective
          (add_left_injective l))
      have hfac : |((m + l).factorial : ℝ)| = ((m + l).factorial : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      have hle_bell : degenerateStirlingSecond mu (m + l) l ≤
          degenerateBellPoly mu (‖(1 : ℂ)‖ ^ 2) (m + l) := by
        rw [degenerateBellPoly_def]
        have hmem : l ∈ Finset.range (m + l + 1) := Finset.mem_range.mpr (by omega)
        have hterm : degenerateStirlingSecond mu (m + l) l =
            degenerateStirlingSecond mu (m + l) l * (‖(1 : ℂ)‖ ^ 2) ^ l := by simp
        rw [hterm]
        exact Finset.single_le_sum
          (f := fun j ↦ degenerateStirlingSecond mu (m + l) j * (‖(1 : ℂ)‖ ^ 2) ^ j)
          (fun j _ ↦ mul_nonneg (degenerateStirlingSecond_nonneg_of_nonpos
            (neg_nonpos.mpr (abs_nonneg lam)) _ _) (pow_nonneg (sq_nonneg _) _)) hmem
      have hbell_nn : 0 ≤ degenerateBellPoly mu (‖(1 : ℂ)‖ ^ 2) (m + l) := by
        rw [degenerateBellPoly_def]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (degenerateStirlingSecond_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) _ _)
          (pow_nonneg (sq_nonneg _) _)
      rw [abs_mul, abs_div, abs_pow, hfac]
      exact mul_le_mul (le_trans (abs_degenerateStirlingSecond_le_neg_abs lam (m + l) l) hle_bell)
        le_rfl (by positivity) hbell_nn
    exact hmaj.of_abs
  have h := hsum.hasSum
  rwa [← inv_factorial_mul_degenerateExp_sub_one_pow_via_coherent ht l] at h

/-- `tsum` form of the subtype-indexed exponential generating series (Eq. (6)) via coherent
states:
$\frac{1}{l!}(e_\lambda(t) - 1)^l = \sum_{k \ge l} S_{2, \lambda}(k, l) \frac{t^k}{k!}$ over
`{k : ℕ // l ≤ k}` for $|\lambda t| < 1$. -/
theorem tsum_subtype_ge_degenerateStirlingSecond_div_factorial_via_coherent {lam t : ℝ}
    (ht : |lam * t| < 1) (l : ℕ) :
    (1 / (l.factorial : ℝ)) * (Real.degenerateExp lam 1 t - 1) ^ l =
      ∑' k : {k : ℕ // l ≤ k},
        degenerateStirlingSecond lam (k : ℕ) l * (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) :=
  (hasSum_subtype_ge_degenerateStirlingSecond_div_factorial_via_coherent ht l).tsum_eq.symm

end GeneratingFunctionAndODE

end Papers.arxiv_2204_02595
