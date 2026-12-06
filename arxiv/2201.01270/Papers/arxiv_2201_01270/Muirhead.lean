module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "The Muirhead-Rado
   inequality, 2: Symmetric means and inequalities", arXiv:2201.01270,
   https://arxiv.org/abs/2201.01270. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2201_01270.SymmetricMean

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2201_01270.SimpleInequality

/-!
# Muirhead's Inequality, Its Converse, and Additive-Multiplicative Majorization

This module formalizes Section 3 ("Muirhead's inequality") of Melvyn B. Nathanson, *The
Muirhead-Rado inequality, 2: Symmetric means and inequalities* (`arXiv:2201.01270`), in Lean with
standard axioms. We establish strict majorization and sorted prefix-sum characterizations on
`Fin n → ℝ`, exponent-permutation invariance and transposition decomposition of `G`-symmetric
monomial means, two-coordinate symmetric exponent transfers, the zero-sum monomial product and sum
identities over `S_n`, Muirhead's inequality and its converse for arbitrary real exponent vectors,
and the additive-multiplicative majorization inequality for decreasing positive sequences.

## Main declarations

* `Papers.arxiv_2201_01270.StrictlyMajorizedBy`,
  `Papers.arxiv_2201_01270.strictlyMajorizedBy_iff_not_perm`,
  `Papers.arxiv_2201_01270.strictlyMajorizedBy_iff_not_majorizedBy`,
  `Papers.arxiv_2201_01270.strictlyMajorizedBy_of_antitone`,
  `Papers.arxiv_2201_01270.majorizedBy_iff_prefixSum_decSort`: strict majorization
  `b ≺ a` on unsorted tuples (`TauCeti.MajorizedBy b a ∧ TauCeti.decSort b ≠ TauCeti.decSort a`),
  its equivalence with non-permutation-equivalence and strict asymmetry, reduction to `b ≠ a` on
  decreasing vectors, and sorted proper-prefix-sum characterization of `TauCeti.MajorizedBy`.
* `Papers.arxiv_2201_01270.monomialFun_permActVec`,
  `Papers.arxiv_2201_01270.symMeanMonomial_permActVec_exp`,
  `Papers.arxiv_2201_01270.symMeanMonomial_top_decSort`: invariance `[x^a]_G = [x^{τ a}]_G` of
  monomial `G`-symmetric means under `τ ∈ G` for all real vectors `a, x : Fin n → ℝ`, and
  rearrangement invariance `[x^{a^↓}]_{S_n} = [x^a]_{S_n}`.
* `Papers.arxiv_2201_01270.symMeanMonomial_swap_finsum`,
  `Papers.arxiv_2201_01270.symMeanMonomial_top_swap`,
  `Papers.arxiv_2201_01270.symMeanMonomial_transposition_not_two_factorial_counterexample`:
  pairwise transposition decomposition of `[x^a]_G` normalized by `(2 |G|)⁻¹` when `(j, k) ∈ G`
  (`j ≠ k`), its `(2 n!)⁻¹` specialization on `S_n`, and a subgroup witness showing failure of the
  `(2 n!)⁻¹` prefactor when `G ≠ S_n`.
* `Papers.arxiv_2201_01270.muirhead_transposition_params`,
  `Papers.arxiv_2201_01270.muirhead_transposition_subgroup_counterexample`,
  `Papers.arxiv_2201_01270.symMeanMonomial_le_of_swap`,
  `Papers.arxiv_2201_01270.symMeanMonomial_lt_of_swap`,
  `Papers.arxiv_2201_01270.symMeanMonomial_lt_of_swap_iff`,
  `Papers.arxiv_2201_01270.symMeanMonomial_top_lt_of_swap`: two-coordinate symmetric exponent
  transfers for `G`-symmetric monomial means, counterexample to unconditional strictness for proper
  subgroups `G < S_n`, non-strict inequality for every `G`, sharp strictness characterization
  `∃ σ ∈ G, x (σ j) ≠ x (σ k)`, and unconditional strictness for `G = S_n`.
* `Papers.arxiv_2201_01270.prod_perm_monomialFun_eq_one`,
  `Papers.arxiv_2201_01270.sum_perm_monomialFun_sub_one_pos`,
  `Papers.arxiv_2201_01270.second_proof_weighted_sum_counterexample`: product identity
  `∏_{σ ∈ S_n} ∏_i x_{σ(i)}^{c_i} = 1` and strict inequality
  `0 < ∑_{σ ∈ S_n} (∏_i x_{σ(i)}^{c_i} - 1)` for nonzero zero-sum `c`, together with a witness
  showing that weighting by `∏_i x_{σ(i)}^{b_i}` does not preserve positivity without `b ≼ a`.
* `Papers.arxiv_2201_01270.perm_eq_symMeanMonomial_counterexample`,
  `Papers.arxiv_2201_01270.muirhead_le`, `Papers.arxiv_2201_01270.muirhead_lt`,
  `Papers.arxiv_2201_01270.muirhead_eq_of_const`,
  `Papers.arxiv_2201_01270.muirhead_lt_iff_isNonconstantVec`: Muirhead's non-strict and strict
  inequalities on `S_n` (generalized to arbitrary real exponent vectors `a, b : Fin n → ℝ`),
  equality on constant positive vectors, and equivalence of strictness with `IsNonconstantVec x`.
* `Papers.arxiv_2201_01270.muirhead_converse_majorizedBy`,
  `Papers.arxiv_2201_01270.muirhead_converse_perm_counterexample`,
  `Papers.arxiv_2201_01270.muirhead_converse_strictlyMajorizedBy`,
  `Papers.arxiv_2201_01270.muirhead_converse_of_antitone`,
  `Papers.arxiv_2201_01270.symMeanMonomial_le_forall_posOctant_iff`: converse of Muirhead's
  inequality, unsorted coordinate-permutation counterexample, and full equivalence
  `(∀ x ∈ posOctant n, [x^b]_{S_n} ≤ [x^a]_{S_n}) ↔ b ≼ a` for arbitrary real exponent vectors
  `a, b : Fin n → ℝ`.
* `Papers.arxiv_2201_01270.sum_lt_sum_of_antitone_prod_le`,
  `Papers.arxiv_2201_01270.sum_le_sum_of_antitone_prod_le`: strict and non-strict
  additive-multiplicative majorization inequalities comparing partial products and total sums of
  decreasing positive sequences.

## Source correspondence

Read against Melvyn B. Nathanson, *The Muirhead-Rado inequality, 2: Symmetric means and
inequalities*, `arXiv:2201.01270` (`main.tex`, lines 616–1109):

* Majorization and strict majorization (`main.tex:616–631`): `StrictlyMajorizedBy`,
  `strictlyMajorizedBy_def`, `strictlyMajorizedBy_iff`, `strictlyMajorizedBy_iff_not_perm`,
  `strictlyMajorizedBy_iff_not_majorizedBy`, `strictlyMajorizedBy_of_antitone`,
  `majorizedBy_iff_prefixSum_decSort`.
* Lemma 2 (, `main.tex:633–665`): `monomialFun_permActVec`,
  `symMeanMonomial_permActVec_exp` (generalized from `a ∈ nonnegOctant n` to arbitrary
  `a : Fin n → ℝ`), `symMeanMonomial_top_comp_perm`, `symMeanMonomial_top_decSort`.
* Lemma 3 (, `main.tex:669–705`):
  `symMeanMonomial_swap_finsum`, `symMeanMonomial_top_swap`,
  `symMeanMonomial_transposition_not_two_factorial_counterexample`.
* Theorem 3 (, `main.tex:709–820`):
  `muirhead_transposition_params`, `muirhead_transposition_subgroup_counterexample`,
  `symMeanMonomial_le_of_swap`, `symMeanMonomial_lt_of_swap`, `symMeanMonomial_lt_of_swap_iff`,
  `symMeanMonomial_top_lt_of_swap` (the inequality statements generalize from `a ∈ nonnegOctant n`
  to arbitrary `a : Fin n → ℝ`).
* Equation (7) (`\eqref{Muirhead:constantMuirhead}`, `main.tex:864–922`):
  `prod_perm_monomialFun_eq_one`, `sum_perm_monomialFun_sub_one_pos`,
  `second_proof_weighted_sum_counterexample`.
* Theorem 4 (, `main.tex:824–857`):
  `perm_eq_symMeanMonomial_counterexample`, `muirhead_le`, `muirhead_lt`, `muirhead_eq_of_const`,
  `muirhead_lt_iff_isNonconstantVec` (generalized from `a, b ∈ nonnegOctant n` to arbitrary
  `a, b : Fin n → ℝ`).
* Theorem 5 (, `main.tex:930–997`):
  `muirhead_converse_majorizedBy`, `muirhead_converse_perm_counterexample`,
  `muirhead_converse_strictlyMajorizedBy`, `muirhead_converse_of_antitone`,
  `symMeanMonomial_le_forall_posOctant_iff` (the converse and equivalence statements generalize
  from `a, b ∈ nonnegOctant n` to arbitrary `a, b : Fin n → ℝ`).
* Theorem 6 (, `main.tex:1004–1108`):
  `sum_lt_sum_of_antitone_prod_le`, `sum_le_sum_of_antitone_prod_le`.

## Formalization Notes

* In `main.tex:617–630`, after introducing decreasing rearrangements $\mathbf{a}^\downarrow$ and
  $\mathbf{b}^\downarrow$ (`main.tex:618–620`), line 623 omits the $\downarrow$ superscripts (and
  writes $i \in \{1, \ldots, n - 1\}$ in place of $k \in \{1, \ldots, n - 1\}$), and line 630
  defines strict majorization $\mathbf{b} \prec \mathbf{a}$ via $\mathbf{b} \neq \mathbf{a}$ rather
  than $\mathbf{b}^\downarrow \neq \mathbf{a}^\downarrow$. On unsorted coordinate permutations such
  as $\mathbf{a} = (2, 1)$ and $\mathbf{b} = (1, 2)$, one has $\mathbf{b} \preceq \mathbf{a}$ and
  $\mathbf{b} \neq \mathbf{a}$ while
  $[\mathbf{x}^{\mathbf{b}}]_{S_2} = [\mathbf{x}^{\mathbf{a}}]_{S_2}$
  for every $\mathbf{x}$ (`perm_eq_symMeanMonomial_counterexample`); conversely, for
  $\mathbf{a} = (1, 2)$ and $\mathbf{b} = (2, 1)$, one has $\mathbf{a} \neq \mathbf{b}$ and
  $[\mathbf{x}^{\mathbf{b}}]_{S_2} \le [\mathbf{x}^{\mathbf{a}}]_{S_2}$ for all
  $\mathbf{x} \in \mathbb{R}^2_{> 0}$ while neither $\mathbf{b} \prec \mathbf{a}$ nor
  $b_1 \le a_1$ holds (`muirhead_converse_perm_counterexample`). Thus both Theorem 4
  (`main.tex:824–829`) and Theorem 5 (`main.tex:930–935, 995`) require
  $\mathbf{b}^\downarrow \neq \mathbf{a}^\downarrow$ (or decreasing order on $\mathbf{a},
  \mathbf{b}$) (`StrictlyMajorizedBy`, `muirhead_lt`, `muirhead_converse_strictlyMajorizedBy`,
  `muirhead_converse_of_antitone`).
* In Lemma 3 (`main.tex:669–678`) and the proof of Lemma 2 and Theorem 3 (`main.tex:653–660`,
  `770–800`), the normalizing prefactor for a subgroup $G \le S_n$ is written $\frac{1}{2n!}$ (and
  $\frac{1}{n!}$) instead of $\frac{1}{2|G|}$ (and $\frac{1}{|G|}$ from Section 2,
  `main.tex:411`). For proper subgroups $G < S_n$ containing $(j, k)$, the $\frac{1}{2n!}$
  prefactor disagrees with $[\mathbf{x}^{\mathbf{a}}]_G$
  (`symMeanMonomial_transposition_not_two_factorial_counterexample`), whereas $\frac{1}{2|G|}$
  holds for every subgroup $G$ containing $(j, k)$ with $j \neq k$ (`symMeanMonomial_swap_finsum`)
  and specializes to $\frac{1}{2n!}$ for $G = S_n$ (`symMeanMonomial_top_swap`).
* In Theorem 3 (`main.tex:709–746`), the strict inequality $[\mathbf{x}^{\mathbf{b}}]_G <
  [\mathbf{x}^{\mathbf{a}}]_G$ is asserted for every subgroup $G \le S_n$ containing $\tau = (j, k)$
  and every nonconstant positive vector $\mathbf{x} \in \mathbb{R}^n_{> 0}$, invoking in
  `main.tex:816–818` that for $x_p \neq x_q$ there are $(n - 2)!$ permutations $\sigma \in G$ with
  $\sigma(j) = p$ and $\sigma(k) = q$. When $G < S_n$ does not move $(j, k)$ to a pair of distinct
  coordinates of $\mathbf{x}$ (for example $n = 3$, $G = \{1, (1, 2)\}$, $\mathbf{a} = (2, 0, 0)$,
  $\mathbf{b} = (1, 1, 0)$, $\mathbf{x} = (1, 1, 2)$), equality holds
  (`muirhead_transposition_subgroup_counterexample`). The non-strict inequality holds for every
  such subgroup $G$ (`symMeanMonomial_le_of_swap`), and strict inequality holds if and only if
  $\exists \sigma \in G,\ x_{\sigma(j)} \neq x_{\sigma(k)}$ (`symMeanMonomial_lt_of_swap`,
  `symMeanMonomial_lt_of_swap_iff`), which holds unconditionally when $G = S_n$
  (`symMeanMonomial_top_lt_of_swap`).
* In the second proof of Theorem 4 (`main.tex:910–920`), positivity of the weighted sum
  $\sum_{\sigma \in S_n} (\prod_i x_{\sigma(i)}^{b_i}) (\prod_i x_{\sigma(i)}^{c_i} - 1)$ is
  inferred directly from Equation (7) using only $c = a - b \neq 0$ and $\sum_i c_i = 0$; without
  $\mathbf{b} \prec \mathbf{a}$ that weighted sum can be negative even when Equation (7) holds
  (`second_proof_weighted_sum_counterexample`), whereas Theorem 4 holds via the first proof
  (`muirhead_lt`).
-/

public section

open Finset Function

namespace Papers.arxiv_2201_01270

/-! ### 1. Strict majorization and sorted prefix-sum characterizations -/

/-- Strict majorization `b ≺ a` on unsorted vectors in `Fin n → ℝ`: `b` is majorized by `a` and
its decreasing rearrangement `TauCeti.decSort b` differs from `TauCeti.decSort a` (equivalently,
`b` is not a coordinate permutation of `a`). -/
def StrictlyMajorizedBy {n : ℕ} (b a : Fin n → ℝ) : Prop :=
  TauCeti.MajorizedBy b a ∧ TauCeti.decSort b ≠ TauCeti.decSort a

/-- Unfolding equation for `StrictlyMajorizedBy`. -/
theorem strictlyMajorizedBy_def {n : ℕ} (b a : Fin n → ℝ) :
    StrictlyMajorizedBy b a = (TauCeti.MajorizedBy b a ∧ TauCeti.decSort b ≠ TauCeti.decSort a) :=
  by rfl

/-- Logical characterization of `StrictlyMajorizedBy`. -/
@[simp, grind =]
theorem strictlyMajorizedBy_iff {n : ℕ} {b a : Fin n → ℝ} :
    StrictlyMajorizedBy b a ↔ TauCeti.MajorizedBy b a ∧ TauCeti.decSort b ≠ TauCeti.decSort a :=
  by rfl

/-- `b` is strictly majorized by `a` if and only if `b` is majorized by `a` and `b` is not obtained
from `a` by permuting coordinates. -/
theorem strictlyMajorizedBy_iff_not_perm {n : ℕ} {b a : Fin n → ℝ} :
    StrictlyMajorizedBy b a ↔
      TauCeti.MajorizedBy b a ∧ ¬ ∃ σ : Equiv.Perm (Fin n), b = a ∘ σ := by
  rw [strictlyMajorizedBy_iff, ne_eq, TauCeti.decSort_eq_iff_exists_perm]

/-- `b` is strictly majorized by `a` if and only if `b` is majorized by `a` and `a` is not
majorized by `b`. -/
theorem strictlyMajorizedBy_iff_not_majorizedBy {n : ℕ} {b a : Fin n → ℝ} :
    StrictlyMajorizedBy b a ↔ TauCeti.MajorizedBy b a ∧ ¬ TauCeti.MajorizedBy a b := by
  rw [strictlyMajorizedBy_iff_not_perm, ← TauCeti.majorizedBy_antisymm_iff]
  tauto

/-- On decreasing (antitone) vectors `b` and `a`, `StrictlyMajorizedBy b a` is equivalent to
`TauCeti.MajorizedBy b a ∧ b ≠ a`. -/
theorem strictlyMajorizedBy_of_antitone {n : ℕ} {b a : Fin n → ℝ}
    (hb : Antitone b) (ha : Antitone a) :
    StrictlyMajorizedBy b a ↔ TauCeti.MajorizedBy b a ∧ b ≠ a := by
  rw [strictlyMajorizedBy_iff, TauCeti.decSort_eq_self_of_antitone hb,
    TauCeti.decSort_eq_self_of_antitone ha]

/-- Characterization of `TauCeti.MajorizedBy b a` in terms of proper prefix sums of decreasing
rearrangements (`k < n`) and equality of total coordinate sums. -/
theorem majorizedBy_iff_prefixSum_decSort {n : ℕ} {b a : Fin n → ℝ} :
    TauCeti.MajorizedBy b a ↔
      (∀ k : ℕ, k < n →
        ∑ i : Fin n with i.val < k, TauCeti.decSort b i ≤
          ∑ i : Fin n with i.val < k, TauCeti.decSort a i) ∧
      ∑ i, b i = ∑ i, a i := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff]
  refine and_congr_left fun hsum ↦ ⟨fun h k _ ↦ ?_, fun h k ↦ ?_⟩
  · simpa only [TauCeti.prefixSum_def] using h k
  · rcases lt_or_ge k n with hkn | hnk
    · simpa only [TauCeti.prefixSum_def] using h k hkn
    · rw [TauCeti.prefixSum_of_le hnk, TauCeti.prefixSum_of_le hnk, TauCeti.sum_decSort,
        TauCeti.sum_decSort, hsum]

/-! ### 2. Exponent permutation invariance of monomial symmetric means -/

/-- Acting on the exponent vector `a` by a permutation `τ` corresponds to the left action
`permActFun τ` on the monomial function `monomialFun a`. -/
theorem monomialFun_permActVec {n : ℕ} (τ : Equiv.Perm (Fin n)) (a : Fin n → ℝ) :
    monomialFun (permActVec τ a) = permActFun τ (monomialFun a) := by
  ext x
  rw [permActFun_apply, monomialFun_apply, monomialFun_apply, ← Equiv.prod_comp τ]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [permActVec_apply]

/-- For every subgroup `G` of `Equiv.Perm (Fin n)` and every permutation `τ ∈ G`, the `G`-symmetric
monomial mean is invariant under permuting the exponent vector `a` by `τ`:
`symMeanMonomial G a x = symMeanMonomial G (permActVec τ a) x`. -/
theorem symMeanMonomial_permActVec_exp {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ G) (a x : Fin n → ℝ) :
    symMeanMonomial G a x = symMeanMonomial G (permActVec τ a) x := by
  rw [symMeanMonomial_def, symMeanMonomial_def, monomialFun_permActVec,
    symMean_permActFun G hτ (monomialFun a)]

/-- Precomposing the exponent vector `a` with any permutation `σ` leaves the full `S_n`-symmetric
monomial mean `symMeanMonomial ⊤` unchanged. -/
theorem symMeanMonomial_top_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a x : Fin n → ℝ) :
    symMeanMonomial ⊤ (a ∘ σ) x = symMeanMonomial ⊤ a x := by
  rw [← permActVec_inv_eq_comp, ← symMeanMonomial_permActVec_exp ⊤ (Subgroup.mem_top σ⁻¹) a x]

/-- Replacing an exponent vector `a` by its decreasing rearrangement `TauCeti.decSort a` leaves
the full `S_n`-symmetric monomial mean `symMeanMonomial ⊤` unchanged. -/
theorem symMeanMonomial_top_decSort {n : ℕ} (a x : Fin n → ℝ) :
    symMeanMonomial ⊤ (TauCeti.decSort a) x = symMeanMonomial ⊤ a x := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort a
  rw [hσ, symMeanMonomial_top_comp_perm]

/-! ### 3. Transposition decomposition of `G`-symmetric monomial means -/

private lemma prod_eq_mul_mul_prod_erase_erase {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (f : Fin n → ℝ) :
    ∏ i : Fin n, f i = f j * f k * ∏ i ∈ (Finset.univ.erase j).erase k, f i := by
  have hj : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
  have hk : k ∈ (Finset.univ : Finset (Fin n)).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase Finset.univ f hj, ← Finset.mul_prod_erase _ f hk, mul_assoc]

/-- Pairwise transposition decomposition of the `G`-symmetric monomial mean: if `G` contains the
transposition `Equiv.swap j k` (`j ≠ k`), then `[x^a]_G` equals `(2 |G|)⁻¹` times the sum over
`σ ∈ G` of `(x_{σ(j)}^{a_j} x_{σ(k)}^{a_k} + x_{σ(j)}^{a_k} x_{σ(k)}^{a_j})` multiplied by the
product over `i ≠ j, k`. -/
theorem symMeanMonomial_swap_finsum {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) {j k : Fin n}
    (hjk : j ≠ k) (hτ : Equiv.swap j k ∈ G) (a x : Fin n → ℝ) :
    symMeanMonomial G a x =
      (2 * (Nat.card G : ℝ))⁻¹ *
        ∑ᶠ σ : G,
          (x ((σ : Equiv.Perm (Fin n)) j) ^ a j * x ((σ : Equiv.Perm (Fin n)) k) ^ a k +
            x ((σ : Equiv.Perm (Fin n)) j) ^ a k * x ((σ : Equiv.Perm (Fin n)) k) ^ a j) *
            ∏ i ∈ (Finset.univ.erase j).erase k, x ((σ : Equiv.Perm (Fin n)) i) ^ a i := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hperm := symMeanMonomial_permActVec_exp G hτ a x
  have hdouble : 2 * symMeanMonomial G a x =
      (Nat.card G : ℝ)⁻¹ * ∑ σ : G, ∏ i, x ((σ : Equiv.Perm (Fin n)) i) ^ a i +
        (Nat.card G : ℝ)⁻¹ *
          ∑ σ : G, ∏ i, x ((σ : Equiv.Perm (Fin n)) i) ^ permActVec (Equiv.swap j k) a i := by
    rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype,
      ← symMeanMonomial_eq_finsum, ← symMeanMonomial_eq_finsum]
    linarith
  rw [finsum_eq_sum_of_fintype]
  rw [← mul_add, ← Finset.sum_add_distrib] at hdouble
  have hterm : ∀ σ : G,
      (∏ i, x ((σ : Equiv.Perm (Fin n)) i) ^ a i) +
        (∏ i, x ((σ : Equiv.Perm (Fin n)) i) ^ permActVec (Equiv.swap j k) a i) =
      (x ((σ : Equiv.Perm (Fin n)) j) ^ a j * x ((σ : Equiv.Perm (Fin n)) k) ^ a k +
        x ((σ : Equiv.Perm (Fin n)) j) ^ a k * x ((σ : Equiv.Perm (Fin n)) k) ^ a j) *
        ∏ i ∈ (Finset.univ.erase j).erase k, x ((σ : Equiv.Perm (Fin n)) i) ^ a i := by
    intro σ
    rw [prod_eq_mul_mul_prod_erase_erase hjk, prod_eq_mul_mul_prod_erase_erase hjk]
    have hj_swap : permActVec (Equiv.swap j k) a j = a k := by
      simp [permActVec_apply]
    have hk_swap : permActVec (Equiv.swap j k) a k = a j := by
      simp [permActVec_apply]
    have hrest :
        ∏ i ∈ (Finset.univ.erase j).erase k,
          x ((σ : Equiv.Perm (Fin n)) i) ^ permActVec (Equiv.swap j k) a i =
        ∏ i ∈ (Finset.univ.erase j).erase k, x ((σ : Equiv.Perm (Fin n)) i) ^ a i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [permActVec_apply, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hij hik]
    rw [hj_swap, hk_swap, hrest, add_mul]
  simp_rw [hterm] at hdouble
  calc
    symMeanMonomial G a x = 2⁻¹ * (2 * symMeanMonomial G a x) := by ring
    _ = (2 * (Nat.card G : ℝ))⁻¹ * _ := by
      rw [hdouble, ← mul_assoc, mul_inv]

/-- Specialization of the pairwise transposition decomposition to the full symmetric group `S_n`
(`G = ⊤`), with normalizing factor `(2 * n!)⁻¹`. -/
theorem symMeanMonomial_top_swap {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (a x : Fin n → ℝ) :
    symMeanMonomial ⊤ a x =
      (2 * (n.factorial : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          (x (σ j) ^ a j * x (σ k) ^ a k + x (σ j) ^ a k * x (σ k) ^ a j) *
            ∏ i ∈ (Finset.univ.erase j).erase k, x (σ i) ^ a i := by
  rw [symMeanMonomial_swap_finsum ⊤ hjk (Subgroup.mem_top _) a x]
  have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin n))) = n.factorial := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
  rw [hcard, ← finsum_comp_equiv Subgroup.topEquiv.symm.toEquiv, finsum_eq_sum_of_fintype]
  rfl

private def fixLastSubgroup3 : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {σ | σ 2 = 2}
  mul_mem' {σ τ} hσ hτ := by
    change σ (τ 2) = 2
    rw [hτ, hσ]
  one_mem' := rfl
  inv_mem' {σ} hσ := by
    change σ⁻¹ 2 = 2
    exact (Equiv.symm_apply_eq σ).mpr hσ.symm

/-- Counterexample showing that for a proper subgroup `G < S_3` containing a transposition
`Equiv.swap j k` (`j ≠ k`), normalizing the transposition sum by `(2 * 3!)⁻¹` instead of
`(2 * |G|)⁻¹` disagrees with `symMeanMonomial G a x`, even on `a ∈ nonnegOctant 3` and
`x ∈ posOctant 3`. -/
theorem symMeanMonomial_transposition_not_two_factorial_counterexample :
    ∃ (G : Subgroup (Equiv.Perm (Fin 3))) (j k : Fin 3) (a x : Fin 3 → ℝ),
      j ≠ k ∧ Equiv.swap j k ∈ G ∧ a ∈ nonnegOctant 3 ∧ x ∈ posOctant 3 ∧
      symMeanMonomial G a x ≠
        (2 * ((3 : ℕ).factorial : ℝ))⁻¹ *
          ∑ᶠ σ : G,
            (x ((σ : Equiv.Perm (Fin 3)) j) ^ a j * x ((σ : Equiv.Perm (Fin 3)) k) ^ a k +
              x ((σ : Equiv.Perm (Fin 3)) j) ^ a k * x ((σ : Equiv.Perm (Fin 3)) k) ^ a j) *
              ∏ i ∈ (Finset.univ.erase j).erase k, x ((σ : Equiv.Perm (Fin 3)) i) ^ a i := by
  let G := fixLastSubgroup3
  have hjk : (0 : Fin 3) ≠ 1 := by decide
  have hτ : Equiv.swap (0 : Fin 3) 1 ∈ G := by
    change Equiv.swap (0 : Fin 3) 1 2 = 2
    decide
  refine ⟨G, 0, 1, 0, fun _ ↦ 1, hjk, hτ, mem_nonnegOctant_iff.mpr fun _ ↦ le_rfl,
    mem_posOctant_iff.mpr fun _ ↦ zero_lt_one, ?_⟩
  have hmean : symMeanMonomial G 0 (fun _ ↦ (1 : ℝ)) = 1 := by
    rw [symMeanMonomial_const G 0 zero_lt_one]
    simp
  have hswap := symMeanMonomial_swap_finsum G hjk hτ 0 (fun _ ↦ (1 : ℝ))
  rw [hmean] at hswap ⊢
  have hcard_pos : (0 : ℝ) < Nat.card G := natCard_subgroup_pos G
  have hcard_lt : Nat.card G < (3 : ℕ).factorial := by
    classical
    let _ : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card]
    have hnot : Equiv.swap (0 : Fin 3) 2 ∉ G := by
      change Equiv.swap (0 : Fin 3) 2 2 ≠ 2
      decide
    have hlt_top : Fintype.card G < Fintype.card (Equiv.Perm (Fin 3)) :=
      Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective fun hsurj ↦ by
        obtain ⟨σ, hσ⟩ := hsurj (Equiv.swap 0 2)
        exact hnot (hσ ▸ σ.2)
    simpa [Fintype.card_perm, Fintype.card_fin] using hlt_top
  intro heq
  have hcard_eq : (2 * (Nat.card G : ℝ)) = 2 * ((3 : ℕ).factorial : ℝ) := by
    have hS : ∑ᶠ σ : G,
        (((1 : ℝ) ^ (0 : ℝ) * (1 : ℝ) ^ (0 : ℝ) + (1 : ℝ) ^ (0 : ℝ) * (1 : ℝ) ^ (0 : ℝ)) *
          ∏ _i ∈ (Finset.univ.erase (0 : Fin 3)).erase 1, (1 : ℝ) ^ (0 : ℝ)) =
        2 * (Nat.card G : ℝ) := by
      have hne : (2 * (Nat.card G : ℝ)) ≠ 0 := by positivity
      exact ((eq_inv_mul_iff_mul_eq₀ hne).mp hswap).symm.trans (mul_one _)
    have heq' : (1 : ℝ) = (2 * ((3 : ℕ).factorial : ℝ))⁻¹ * (2 * (Nat.card G : ℝ)) := by
      simpa only [Pi.zero_apply] using heq.trans (congr_arg _ hS)
    have hfac_ne : (2 * ((3 : ℕ).factorial : ℝ)) ≠ 0 := by norm_num
    linarith [(eq_inv_mul_iff_mul_eq₀ hfac_ne).mp heq']
  have hcast : ((Nat.card G : ℕ) : ℝ) < (((3 : ℕ).factorial : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hcard_lt
  linarith

/-! ### 4. Two-coordinate symmetric exponent transfers -/

/-- Parameter identities and nonnegativity preservation for a two-coordinate symmetric exponent
transfer: if `a ∈ nonnegOctant n`, `a k < a j`, and `0 ≤ δ < (a j - a k) / 2`, then setting
`ρ = (a j + a k) / 2` and `Δ = (a j - a k) / 2` gives `a j = ρ + Δ`, `a k = ρ - Δ`, `0 < Δ ≤ ρ`,
and updating coordinates `j, k` to `ρ ± δ` preserves membership in `nonnegOctant n`. -/
theorem muirhead_transposition_params {n : ℕ} {j k : Fin n} {a : Fin n → ℝ}
    (ha : a ∈ nonnegOctant n) (hakj : a k < a j) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < (a j - a k) / 2) :
    a j = (a j + a k) / 2 + (a j - a k) / 2 ∧
    a k = (a j + a k) / 2 - (a j - a k) / 2 ∧
    0 < (a j - a k) / 2 ∧
    (a j - a k) / 2 ≤ (a j + a k) / 2 ∧
    Function.update (Function.update a j ((a j + a k) / 2 + δ)) k ((a j + a k) / 2 - δ) ∈
      nonnegOctant n := by
  have hjk : j ≠ k := fun h ↦ hakj.ne (congr_arg a h.symm)
  have hak0 : 0 ≤ a k := mem_nonnegOctant_iff.mp ha k
  refine ⟨by ring, by ring, by linarith, by linarith, mem_nonnegOctant_iff.mpr fun i ↦ ?_⟩
  by_cases hik : i = k
  · subst hik
    rw [Function.update_self]
    linarith
  · rw [Function.update_of_ne hik]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      linarith
    · rw [Function.update_of_ne hij]
      exact mem_nonnegOctant_iff.mp ha i

/-- Counterexample showing that for a proper subgroup `G < S_3` containing `Equiv.swap j k`,
the strict inequality `[x^b]_G < [x^a]_G` under a two-coordinate symmetric exponent transfer can
fail (with equality holding instead) on a nonconstant positive vector `x ∈ posOctant 3` when no
`σ ∈ G` separates `x (σ j)` from `x (σ k)`. -/
theorem muirhead_transposition_subgroup_counterexample :
    ∃ (G : Subgroup (Equiv.Perm (Fin 3))) (j k : Fin 3) (a : Fin 3 → ℝ) (δ : ℝ)
      (x : Fin 3 → ℝ),
      Equiv.swap j k ∈ G ∧ a ∈ nonnegOctant 3 ∧ a k < a j ∧
      0 ≤ δ ∧ δ < (a j - a k) / 2 ∧ x ∈ posOctant 3 ∧ IsNonconstantVec x ∧
      symMeanMonomial G
        (Function.update (Function.update a j ((a j + a k) / 2 + δ)) k ((a j + a k) / 2 - δ)) x =
        symMeanMonomial G a x ∧
      ¬ (symMeanMonomial G
          (Function.update (Function.update a j ((a j + a k) / 2 + δ)) k ((a j + a k) / 2 - δ)) x <
          symMeanMonomial G a x) := by
  let G := fixLastSubgroup3
  let a : Fin 3 → ℝ := ![2, 0, 0]
  let x : Fin 3 → ℝ := ![1, 1, 2]
  have hτ : Equiv.swap (0 : Fin 3) 1 ∈ G := by
    change Equiv.swap (0 : Fin 3) 1 2 = 2
    decide
  have ha : a ∈ nonnegOctant 3 := by
    rw [mem_nonnegOctant_iff]
    intro i
    fin_cases i <;> simp [a]
  have hx : x ∈ posOctant 3 := by
    rw [mem_posOctant_iff]
    intro i
    fin_cases i <;> simp [x]
  have hnc : IsNonconstantVec x := by
    rw [isNonconstantVec_iff]
    exact ⟨0, 2, by simp [x]⟩
  have heq : symMeanMonomial G
      (Function.update (Function.update a 0 ((a 0 + a 1) / 2 + 0)) 1 ((a 0 + a 1) / 2 - 0)) x =
      symMeanMonomial G a x := by
    rw [symMeanMonomial_eq_finsum, symMeanMonomial_eq_finsum]
    congr 1
    refine finsum_congr fun σ ↦ ?_
    have hσ2 : (σ : Equiv.Perm (Fin 3)) 2 = 2 := σ.2
    have hσ_val : ∀ i : Fin 3, i ≠ 2 → x ((σ : Equiv.Perm (Fin 3)) i) = 1 := by
      intro i hi
      have hne2 : (σ : Equiv.Perm (Fin 3)) i ≠ 2 := fun h ↦
        hi ((σ : Equiv.Perm (Fin 3)).injective (h.trans hσ2.symm))
      generalize (σ : Equiv.Perm (Fin 3)) i = y at hne2 ⊢
      fin_cases y
      · simp [x]
      · simp [x]
      · exact absurd rfl hne2
    have hσ0 : x ((σ : Equiv.Perm (Fin 3)) 0) = 1 := hσ_val 0 (by decide)
    have hσ1 : x ((σ : Equiv.Perm (Fin 3)) 1) = 1 := hσ_val 1 (by decide)
    simp [Fin.prod_univ_three, hσ0, hσ1, hσ2, a, x]
  refine ⟨G, 0, 1, a, 0, x, hτ, ha, by simp [a], le_rfl, by simp [a], hx, hnc, heq, ?_⟩
  rw [heq]
  exact lt_irrefl _

private lemma prod_erase_erase_update {n : ℕ} (j k : Fin n) (a x : Fin n → ℝ) (u v : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    ∏ i ∈ (Finset.univ.erase j).erase k,
      x (σ i) ^ Function.update (Function.update a j u) k v i =
      ∏ i ∈ (Finset.univ.erase j).erase k, x (σ i) ^ a i := by
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hik : i ≠ k := (Finset.mem_erase.mp hi).1
  have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  simp [Function.update_of_ne hik, Function.update_of_ne hij]

/-- Non-strict two-coordinate symmetric exponent transfer inequality for any subgroup `G`
containing `Equiv.swap j k`: replacing `a j, a k` (`a k < a j`) by `(a j + a k) / 2 ± δ` with
`0 ≤ δ < (a j - a k) / 2` never increases `symMeanMonomial G · x` on `posOctant n`. -/
theorem symMeanMonomial_le_of_swap {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) {j k : Fin n}
    (hτ : Equiv.swap j k ∈ G) {a : Fin n → ℝ} (hakj : a k < a j) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < (a j - a k) / 2) {x : Fin n → ℝ} (hx : x ∈ posOctant n) :
    symMeanMonomial G
      (Function.update (Function.update a j ((a j + a k) / 2 + δ)) k ((a j + a k) / 2 - δ)) x ≤
      symMeanMonomial G a x := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hjk : j ≠ k := fun h ↦ hakj.ne (congr_arg a h.symm)
  let ρ := (a j + a k) / 2
  let Δ := (a j - a k) / 2
  let b := Function.update (Function.update a j (ρ + δ)) k (ρ - δ)
  have habs : |δ| ≤ Δ := by
    rw [abs_of_nonneg hδ0]
    exact hδ.le
  rw [symMeanMonomial_swap_finsum G hjk hτ b x, symMeanMonomial_swap_finsum G hjk hτ a x,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hc_pos : 0 ≤ (2 * (Nat.card G : ℝ))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg zero_le_two (natCard_subgroup_pos G).le)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) hc_pos
  have hbj : b j = ρ + δ := by simp [b, Function.update_of_ne hjk]
  have hbk : b k = ρ - δ := by simp [b]
  have haj : a j = ρ + Δ := by change a j = (a j + a k) / 2 + (a j - a k) / 2; ring
  have hak : a k = ρ - Δ := by change a k = (a j + a k) / 2 - (a j - a k) / 2; ring
  have hprod_nonneg :
      0 ≤ ∏ i ∈ (Finset.univ.erase j).erase k, x ((σ : Equiv.Perm (Fin n)) i) ^ a i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (mem_posOctant_iff.mp hx _).le _
  rw [hbj, hbk, prod_erase_erase_update j k a x (ρ + δ) (ρ - δ) (σ : Equiv.Perm (Fin n)), haj, hak]
  exact mul_le_mul_of_nonneg_right
    (rpow_sym_pair_le_of_abs_le habs (mem_posOctant_iff.mp hx _) (mem_posOctant_iff.mp hx _))
    hprod_nonneg

/-- Strict two-coordinate symmetric exponent transfer inequality for a subgroup `G` containing
`Equiv.swap j k` whenever some permutation `σ ∈ G` separates `x (σ j)` and `x (σ k)`. -/
theorem symMeanMonomial_lt_of_swap {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) {j k : Fin n}
    (hτ : Equiv.swap j k ∈ G) {a : Fin n → ℝ} (hakj : a k < a j) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < (a j - a k) / 2) {x : Fin n → ℝ} (hx : x ∈ posOctant n)
    (hne : ∃ σ ∈ G, x (σ j) ≠ x (σ k)) :
    symMeanMonomial G
      (Function.update (Function.update a j ((a j + a k) / 2 + δ)) k ((a j + a k) / 2 - δ)) x <
      symMeanMonomial G a x := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hjk : j ≠ k := fun h ↦ hakj.ne (congr_arg a h.symm)
  let ρ := (a j + a k) / 2
  let Δ := (a j - a k) / 2
  let b := Function.update (Function.update a j (ρ + δ)) k (ρ - δ)
  have habs : |δ| < Δ := by
    rw [abs_of_nonneg hδ0]
    exact hδ
  rw [symMeanMonomial_swap_finsum G hjk hτ b x, symMeanMonomial_swap_finsum G hjk hτ a x,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hc_pos : 0 < (2 * (Nat.card G : ℝ))⁻¹ :=
    inv_pos.mpr (mul_pos zero_lt_two (natCard_subgroup_pos G))
  have hbj : b j = ρ + δ := by simp [b, Function.update_of_ne hjk]
  have hbk : b k = ρ - δ := by simp [b]
  have haj : a j = ρ + Δ := by change a j = (a j + a k) / 2 + (a j - a k) / 2; ring
  have hak : a k = ρ - Δ := by change a k = (a j + a k) / 2 - (a j - a k) / 2; ring
  obtain ⟨σ₀, hσ₀G, hσ₀ne⟩ := hne
  refine mul_lt_mul_of_pos_left
    (Finset.sum_lt_sum (fun σ _ ↦ ?_) ⟨⟨σ₀, hσ₀G⟩, Finset.mem_univ _, ?_⟩) hc_pos
  · rw [hbj, hbk, prod_erase_erase_update j k a x (ρ + δ) (ρ - δ) (σ : Equiv.Perm (Fin n)),
      haj, hak]
    exact mul_le_mul_of_nonneg_right
      (rpow_sym_pair_le_of_abs_le habs.le (mem_posOctant_iff.mp hx _) (mem_posOctant_iff.mp hx _))
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (mem_posOctant_iff.mp hx _).le _)
  · rw [hbj, hbk, prod_erase_erase_update j k a x (ρ + δ) (ρ - δ) σ₀, haj, hak]
    exact mul_lt_mul_of_pos_right
      (rpow_sym_pair_lt_of_abs_lt habs (mem_posOctant_iff.mp hx _) (mem_posOctant_iff.mp hx _)
        hσ₀ne)
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (mem_posOctant_iff.mp hx _) _)

/-- Exact characterization of strictness in a two-coordinate symmetric exponent transfer over a
subgroup `G` containing `Equiv.swap j k`: strict inequality holds if and only if some `σ ∈ G`
satisfies `x (σ j) ≠ x (σ k)`. -/
theorem symMeanMonomial_lt_of_swap_iff {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) {j k : Fin n}
    (hτ : Equiv.swap j k ∈ G) {a : Fin n → ℝ} (hakj : a k < a j) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < (a j - a k) / 2) {x : Fin n → ℝ} (hx : x ∈ posOctant n) :
    symMeanMonomial G
      (Function.update (Function.update a j ((a j + a k) / 2 + δ)) k ((a j + a k) / 2 - δ)) x <
      symMeanMonomial G a x ↔
      ∃ σ ∈ G, x (σ j) ≠ x (σ k) := by
  refine ⟨fun hlt ↦ ?_, symMeanMonomial_lt_of_swap G hτ hakj hδ0 hδ hx⟩
  by_contra hnot
  push Not at hnot
  have hjk : j ≠ k := fun h ↦ hakj.ne (congr_arg a h.symm)
  let b := Function.update (Function.update a j ((a j + a k) / 2 + δ)) k ((a j + a k) / 2 - δ)
  have heq : symMeanMonomial G b x = symMeanMonomial G a x := by
    rw [symMeanMonomial_swap_finsum G hjk hτ b x, symMeanMonomial_swap_finsum G hjk hτ a x]
    congr 1
    refine finsum_congr fun σ ↦ ?_
    have hσeq : x ((σ : Equiv.Perm (Fin n)) j) = x ((σ : Equiv.Perm (Fin n)) k) :=
      hnot (σ : Equiv.Perm (Fin n)) σ.2
    have hpos : 0 < x ((σ : Equiv.Perm (Fin n)) k) := mem_posOctant_iff.mp hx _
    have hbj : b j = (a j + a k) / 2 + δ := by simp [b, Function.update_of_ne hjk]
    have hbk : b k = (a j + a k) / 2 - δ := by simp [b]
    rw [hbj, hbk,
      prod_erase_erase_update j k a x ((a j + a k) / 2 + δ) ((a j + a k) / 2 - δ)
        (σ : Equiv.Perm (Fin n)),
      hσeq, ← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 1
    ring_nf
  exact heq.not_lt hlt

private lemma exists_perm_apply_pair {n : ℕ} {j k p q : Fin n} (hjk : j ≠ k) (hpq : p ≠ q) :
    ∃ σ : Equiv.Perm (Fin n), σ j = p ∧ σ k = q := by
  let τ₁ := Equiv.swap j p
  let k' := τ₁ k
  have hk'p : k' ≠ p := by
    intro h
    have hj : τ₁ j = p := Equiv.swap_apply_left j p
    exact hjk (τ₁.injective (hj.trans h.symm))
  refine ⟨Equiv.swap k' q * τ₁, ?_, ?_⟩
  · change Equiv.swap k' q (τ₁ j) = p
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hk'p.symm hpq]
  · change Equiv.swap k' q k' = q
    exact Equiv.swap_apply_left k' q

/-- Strict two-coordinate symmetric exponent transfer inequality on the full symmetric group `S_n`
(`G = ⊤`) for every nonconstant positive vector `x ∈ posOctant n`. -/
theorem symMeanMonomial_top_lt_of_swap {n : ℕ} {j k : Fin n} {a : Fin n → ℝ}
    (hakj : a k < a j) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < (a j - a k) / 2)
    {x : Fin n → ℝ} (hx : x ∈ posOctant n) (hnc : IsNonconstantVec x) :
    symMeanMonomial ⊤
      (Function.update (Function.update a j ((a j + a k) / 2 + δ)) k ((a j + a k) / 2 - δ)) x <
      symMeanMonomial ⊤ a x := by
  have hjk : j ≠ k := fun h ↦ hakj.ne (congr_arg a h.symm)
  obtain ⟨p, q, hpq_ne⟩ := isNonconstantVec_iff.mp hnc
  have hpq : p ≠ q := fun h ↦ hpq_ne (congr_arg x h)
  obtain ⟨σ, hσj, hσk⟩ := exists_perm_apply_pair hjk hpq
  refine symMeanMonomial_lt_of_swap ⊤ (Subgroup.mem_top _) hakj hδ0 hδ hx
    ⟨σ, Subgroup.mem_top σ, ?_⟩
  rwa [hσj, hσk]

/-! ### 5. Zero-sum monomial product and sum identities over `S_n` -/

/-- For any zero-sum exponent vector `c : Fin n → ℝ` (`∑ i, c i = 0`, with `n ≠ 0`) and any
positive vector `x ∈ posOctant n`, the product of `∏_i x_{σ(i)}^{c_i}` over all permutations
`σ : Equiv.Perm (Fin n)` equals `1`. -/
theorem prod_perm_monomialFun_eq_one {n : ℕ} [NeZero n] {c : Fin n → ℝ}
    (hsum : ∑ i, c i = 0) {x : Fin n → ℝ} (hx : x ∈ posOctant n) :
    ∏ σ : Equiv.Perm (Fin n), ∏ i, x (σ i) ^ c i = 1 := by
  rw [Finset.prod_comm]
  have hfib : ∀ i : Fin n,
      ∏ σ : Equiv.Perm (Fin n), x (σ i) ^ c i =
        ∏ j : Fin n, (x j ^ c i) ^ (n - 1).factorial := by
    intro i
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun σ : Equiv.Perm (Fin n) ↦ σ i) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    calc
      ∏ σ : Equiv.Perm (Fin n) with σ i = j, x (σ i) ^ c i
          = ∏ _σ : Equiv.Perm (Fin n) with _σ i = j, x j ^ c i :=
        Finset.prod_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      _ = (x j ^ c i) ^ #{σ : Equiv.Perm (Fin n) | σ i = j} := Finset.prod_const _
      _ = (x j ^ c i) ^ (n - 1).factorial := by rw [card_perm_apply_eq]
  simp_rw [hfib]
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [Finset.prod_pow]
  have hxj : 0 < x j := mem_posOctant_iff.mp hx j
  have hprod_j : ∏ i : Fin n, x j ^ c i = x j ^ (∑ i, c i) := by
    simp_rw [Real.rpow_def_of_pos hxj, ← Real.exp_sum, ← Finset.mul_sum]
  rw [hprod_j, hsum, Real.rpow_zero, one_pow]

/-- For any nonzero real vector `c : Fin n → ℝ` with zero coordinate sum (`∑ i, c i = 0`) and any
nonconstant positive vector `x ∈ posOctant n`, the sum `∑_{σ ∈ S_n} (∏_i x_{σ(i)}^{c_i} - 1)` is
strictly positive. -/
theorem sum_perm_monomialFun_sub_one_pos {n : ℕ} {c : Fin n → ℝ} (hc : ∃ i, c i ≠ 0)
    (hsum : ∑ i, c i = 0) {x : Fin n → ℝ} (hx : x ∈ posOctant n) (hnc : IsNonconstantVec x) :
    0 < ∑ σ : Equiv.Perm (Fin n), ((∏ i, x (σ i) ^ c i) - 1) := by
  obtain ⟨j, hcj⟩ := hc
  let _ : NeZero n := ⟨(Fin.pos j).ne'⟩
  have hex_k : ∃ k : Fin n, c j ≠ c k := by
    by_contra hall
    push Not at hall
    have hsum_const : ∑ k : Fin n, c k = (n : ℝ) * c j := by
      simp [← hall, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    exact mul_ne_zero hn_ne hcj (hsum_const.symm.trans hsum)
  obtain ⟨k, hcjk⟩ := hex_k
  have hjk : j ≠ k := fun h ↦ hcjk (congr_arg c h)
  obtain ⟨p, q, hpq_ne⟩ := isNonconstantVec_iff.mp hnc
  have hpq : p ≠ q := fun h ↦ hpq_ne (congr_arg x h)
  obtain ⟨σ₀, hσ₀j, hσ₀k⟩ := exists_perm_apply_pair hjk hpq
  let F : Equiv.Perm (Fin n) → ℝ := fun σ ↦ ∏ i, x (σ i) ^ c i
  have hF_pos : ∀ σ, 0 < F σ := fun σ ↦
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (mem_posOctant_iff.mp hx (σ i)) (c i)
  let σ₁ := σ₀ * Equiv.swap j k
  have hlog_ne : Real.log (F σ₀) ≠ Real.log (F σ₁) := by
    intro hlog_eq
    have hF_eq : F σ₀ = F σ₁ := by
      rw [← Real.exp_log (hF_pos σ₀), ← Real.exp_log (hF_pos σ₁), hlog_eq]
    have hrest :
        ∏ i ∈ (Finset.univ.erase j).erase k, x (σ₁ i) ^ c i =
        ∏ i ∈ (Finset.univ.erase j).erase k, x (σ₀ i) ^ c i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      change x (σ₀ (Equiv.swap j k i)) ^ c i = x (σ₀ i) ^ c i
      rw [Equiv.swap_apply_of_ne_of_ne hij hik]
    have hrest_pos : 0 < ∏ i ∈ (Finset.univ.erase j).erase k, x (σ₀ i) ^ c i :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (mem_posOctant_iff.mp hx _) _
    have hσ₁j : σ₁ j = q := by
      change σ₀ (Equiv.swap j k j) = q
      rw [Equiv.swap_apply_left, hσ₀k]
    have hσ₁k : σ₁ k = p := by
      change σ₀ (Equiv.swap j k k) = p
      rw [Equiv.swap_apply_right, hσ₀j]
    have hsplit₀ := prod_eq_mul_mul_prod_erase_erase hjk (fun i ↦ x (σ₀ i) ^ c i)
    have hsplit₁ := prod_eq_mul_mul_prod_erase_erase hjk (fun i ↦ x (σ₁ i) ^ c i)
    change F σ₀ = _ at hsplit₀
    change F σ₁ = _ at hsplit₁
    rw [hsplit₀, hsplit₁, hσ₀j, hσ₀k, hσ₁j, hσ₁k, hrest] at hF_eq
    have hpair_eq : x p ^ c j * x q ^ c k = x q ^ c j * x p ^ c k :=
      mul_right_cancel₀ hrest_pos.ne' hF_eq
    have hxp : 0 < x p := mem_posOctant_iff.mp hx p
    have hxq : 0 < x q := mem_posOctant_iff.mp hx q
    have hlog_pair := congr_arg Real.log hpair_eq
    rw [Real.log_mul (Real.rpow_pos_of_pos hxp _).ne' (Real.rpow_pos_of_pos hxq _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hxq _).ne' (Real.rpow_pos_of_pos hxp _).ne',
      Real.log_rpow hxp, Real.log_rpow hxq, Real.log_rpow hxq, Real.log_rpow hxp] at hlog_pair
    have hprod_zero : (c j - c k) * (Real.log (x p) - Real.log (x q)) = 0 := by linarith
    have hlog_pq : Real.log (x p) = Real.log (x q) := by
      rcases mul_eq_zero.mp hprod_zero with hcj_eq | hlpq
      · exact absurd (sub_eq_zero.mp hcj_eq) hcjk
      · exact sub_eq_zero.mp hlpq
    apply hpq_ne
    rw [← Real.exp_log hxp, ← Real.exp_log hxq, hlog_pq]
  have hfac_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hw_pos : ∀ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      0 < (n.factorial : ℝ)⁻¹ := fun _ _ ↦ inv_pos.mpr hfac_pos
  have hw_sum : ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (n.factorial : ℝ)⁻¹ = 1 := by
    simp [Fintype.card_perm, hfac_pos.ne']
  have hjensen := strictConvexOn_exp.map_sum_lt (p := fun σ ↦ Real.log (F σ)) hw_pos hw_sum
    (fun _ _ ↦ Set.mem_univ _) ⟨σ₀, Finset.mem_univ σ₀, σ₁, Finset.mem_univ σ₁, hlog_ne⟩
  have hlhs : Real.exp (∑ σ : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ • Real.log (F σ)) = 1 := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum, ← Real.log_prod fun σ _ ↦ (hF_pos σ).ne']
    have hprod1 : ∏ σ : Equiv.Perm (Fin n), F σ = 1 := prod_perm_monomialFun_eq_one hsum hx
    rw [hprod1, Real.log_one, mul_zero, Real.exp_zero]
  have hrhs : ∑ σ : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ • Real.exp (Real.log (F σ)) =
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), F σ := by
    have hexp : ∀ σ, (n.factorial : ℝ)⁻¹ • Real.exp (Real.log (F σ)) =
        (n.factorial : ℝ)⁻¹ * F σ := fun σ ↦ by rw [smul_eq_mul, Real.exp_log (hF_pos σ)]
    simp_rw [hexp, ← Finset.mul_sum]
  rw [hlhs, hrhs] at hjensen
  have hsum_gt : (n.factorial : ℝ) < ∑ σ : Equiv.Perm (Fin n), F σ := by
    have h := mul_lt_mul_of_pos_left hjensen hfac_pos
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul] at h
  have hsub : ∑ σ : Equiv.Perm (Fin n), (F σ - 1) =
      (∑ σ : Equiv.Perm (Fin n), F σ) - (n.factorial : ℝ) := by
    simp [Finset.sum_sub_distrib, Fintype.card_perm]
  linarith

/-- Witness showing that for nonnegative exponent vectors `a, b ∈ nonnegOctant 2` (`a = ![1, 1]`,
`b = ![2, 0]`) and a nonconstant positive vector `x ∈ posOctant 2` (`x = ![1, 2]`), the difference
`c = a - b` satisfies `∃ i, c i ≠ 0`, `∑ i, c i = 0`, and
`0 < ∑ σ, ((∏ i, x (σ i) ^ c i) - 1)`, yet the weighted sum
`∑ σ, (∏ i, x (σ i) ^ b i) * ((∏ i, x (σ i) ^ c i) - 1)` is strictly negative. -/
theorem second_proof_weighted_sum_counterexample :
    ∃ (a b : Fin 2 → ℝ) (x : Fin 2 → ℝ),
      a ∈ nonnegOctant 2 ∧ b ∈ nonnegOctant 2 ∧ x ∈ posOctant 2 ∧ IsNonconstantVec x ∧
      (∃ i, (a - b) i ≠ 0) ∧ ∑ i, (a - b) i = 0 ∧
      0 < ∑ σ : Equiv.Perm (Fin 2), ((∏ i, x (σ i) ^ (a - b) i) - 1) ∧
      ∑ σ : Equiv.Perm (Fin 2),
        (∏ i, x (σ i) ^ b i) * ((∏ i, x (σ i) ^ (a - b) i) - 1) < 0 := by
  let a : Fin 2 → ℝ := ![1, 1]
  let b : Fin 2 → ℝ := ![2, 0]
  let x : Fin 2 → ℝ := ![1, 2]
  have ha : a ∈ nonnegOctant 2 := by
    rw [mem_nonnegOctant_iff]
    intro i; fin_cases i <;> simp [a]
  have hb : b ∈ nonnegOctant 2 := by
    rw [mem_nonnegOctant_iff]
    intro i; fin_cases i <;> simp [b]
  have hx : x ∈ posOctant 2 := by
    rw [mem_posOctant_iff]
    intro i; fin_cases i <;> simp [x]
  have hnc : IsNonconstantVec x := isNonconstantVec_iff.mpr ⟨0, 1, by simp [x]⟩
  have hc_ne : ∃ i : Fin 2, (a - b) i ≠ 0 := ⟨0, by simp [a, b]; norm_num⟩
  have hcsum : ∑ i : Fin 2, (a - b) i = 0 := by simp [Fin.sum_univ_two, a, b]; norm_num
  refine ⟨a, b, x, ha, hb, hx, hnc, hc_ne, hcsum,
    sum_perm_monomialFun_sub_one_pos hc_ne hcsum hx hnc, ?_⟩
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; fin_cases σ <;> decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [huniv, Finset.sum_pair hne]
  simp only [Fin.prod_univ_two, Fin.isValue, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Pi.sub_apply, a, b, x, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-! ### 6. Muirhead's inequality on `S_n` -/

/-- Counterexample on unsorted nonnegative vectors `a = ![2, 1]` and `b = ![1, 2]` in `Fin 2 → ℝ`
and nonconstant positive `x = ![1, 2]`: `TauCeti.MajorizedBy b a` and `b ≠ a` both hold, yet
`symMeanMonomial ⊤ b x = symMeanMonomial ⊤ a x`, demonstrating that strict majorization on
unsorted tuples requires `TauCeti.decSort b ≠ TauCeti.decSort a` rather than merely `b ≠ a`. -/
theorem perm_eq_symMeanMonomial_counterexample :
    ∃ a b x : Fin 2 → ℝ,
      a ∈ nonnegOctant 2 ∧ b ∈ nonnegOctant 2 ∧ x ∈ posOctant 2 ∧ IsNonconstantVec x ∧
      TauCeti.MajorizedBy b a ∧ b ≠ a ∧
      symMeanMonomial ⊤ b x = symMeanMonomial ⊤ a x ∧
      ¬ (symMeanMonomial ⊤ b x < symMeanMonomial ⊤ a x) := by
  let a : Fin 2 → ℝ := ![2, 1]
  let b : Fin 2 → ℝ := ![1, 2]
  let x : Fin 2 → ℝ := ![1, 2]
  have ha : a ∈ nonnegOctant 2 := by
    rw [mem_nonnegOctant_iff]; intro i; fin_cases i <;> simp [a]
  have hb : b ∈ nonnegOctant 2 := by
    rw [mem_nonnegOctant_iff]; intro i; fin_cases i <;> simp [b]
  have hx : x ∈ posOctant 2 := by
    rw [mem_posOctant_iff]; intro i; fin_cases i <;> simp [x]
  have hnc : IsNonconstantVec x := isNonconstantVec_iff.mpr ⟨0, 1, by simp [x]⟩
  have hmaj : TauCeti.MajorizedBy b a := by
    rw [TauCeti.majorizedBy_fin2_iff]
    norm_num
  have hne : b ≠ a := fun h ↦ by
    have h0 := congr_fun h 0
    simp [a, b] at h0
  have heq : symMeanMonomial ⊤ b x = symMeanMonomial ⊤ a x := by
    rw [symMeanMonomial_fin2_top_apply, symMeanMonomial_fin2_top_apply]
    simp only [a, b, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact ⟨a, b, x, ha, hb, hx, hnc, hmaj, hne, heq, heq.not_lt⟩

private lemma robinHood_eq_muirhead_swap_update {n : ℕ} {v : Fin n → ℝ} {j k : Fin n} {t : ℝ}
    (hjk : j ≠ k) :
    TauCeti.robinHood v j k t =
      Function.update
        (Function.update v j ((v j + v k) / 2 + ((v j - v k) / 2 - t)))
        k ((v j + v k) / 2 - ((v j - v k) / 2 - t)) := by
  ext i
  by_cases hik : i = k
  · subst hik
    rw [TauCeti.robinHood_apply_right v hjk t, Function.update_self]
    ring
  · rw [Function.update_of_ne hik]
    by_cases hij : i = j
    · subst hij
      rw [TauCeti.robinHood_apply_left v hjk t, Function.update_self]
      ring
    · rw [TauCeti.robinHood_apply_of_ne v hij hik t, Function.update_of_ne hij]

private lemma symMeanMonomial_top_step_le {n : ℕ} {v w : Fin n → ℝ}
    (hstep : TauCeti.IsAntitoneRobinHoodStep v w) {x : Fin n → ℝ} (hx : x ∈ posOctant n) :
    symMeanMonomial ⊤ w x ≤ symMeanMonomial ⊤ v x := by
  obtain ⟨_, hw, j, k, t, hjk, ht0, _, rfl⟩ := TauCeti.isAntitoneRobinHoodStep_iff.mp hstep
  rcases ht0.eq_or_lt with rfl | ht_pos
  · have hid : TauCeti.robinHood v j k 0 = v := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [TauCeti.robinHood_apply_left v hjk.ne 0]
      · by_cases hik : i = k
        · subst hik; simp [TauCeti.robinHood_apply_right v hjk.ne 0]
        · exact TauCeti.robinHood_apply_of_ne v hij hik 0
    rw [hid]
  · have hw_le : TauCeti.robinHood v j k t k ≤ TauCeti.robinHood v j k t j := hw hjk.le
    rw [TauCeti.robinHood_apply_right v hjk.ne t,
      TauCeti.robinHood_apply_left v hjk.ne t] at hw_le
    have hvkj : v k < v j := by linarith
    have hδ0 : 0 ≤ (v j - v k) / 2 - t := by linarith
    have hδ_lt : (v j - v k) / 2 - t < (v j - v k) / 2 := by linarith
    rw [robinHood_eq_muirhead_swap_update hjk.ne]
    exact symMeanMonomial_le_of_swap ⊤ (Subgroup.mem_top _) hvkj hδ0 hδ_lt hx

private lemma symMeanMonomial_top_step_lt_of_ne {n : ℕ} {v w : Fin n → ℝ}
    (hstep : TauCeti.IsAntitoneRobinHoodStep v w) (hne : v ≠ w)
    {x : Fin n → ℝ} (hx : x ∈ posOctant n) (hnc : IsNonconstantVec x) :
    symMeanMonomial ⊤ w x < symMeanMonomial ⊤ v x := by
  obtain ⟨_, hw, j, k, t, hjk, ht0, _, rfl⟩ := TauCeti.isAntitoneRobinHoodStep_iff.mp hstep
  rcases ht0.eq_or_lt with rfl | ht_pos
  · exfalso
    apply hne
    ext i
    by_cases hij : i = j
    · subst hij; simp [TauCeti.robinHood_apply_left v hjk.ne 0]
    · by_cases hik : i = k
      · subst hik; simp [TauCeti.robinHood_apply_right v hjk.ne 0]
      · exact (TauCeti.robinHood_apply_of_ne v hij hik 0).symm
  · have hw_le : TauCeti.robinHood v j k t k ≤ TauCeti.robinHood v j k t j := hw hjk.le
    rw [TauCeti.robinHood_apply_right v hjk.ne t,
      TauCeti.robinHood_apply_left v hjk.ne t] at hw_le
    have hvkj : v k < v j := by linarith
    have hδ0 : 0 ≤ (v j - v k) / 2 - t := by linarith
    have hδ_lt : (v j - v k) / 2 - t < (v j - v k) / 2 := by linarith
    rw [robinHood_eq_muirhead_swap_update hjk.ne]
    exact symMeanMonomial_top_lt_of_swap hvkj hδ0 hδ_lt hx hnc

private lemma chain_descend_le :
    ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
      (∀ r : Fin m, f r.succ ≤ f r.castSucc) → f (Fin.last m) ≤ f 0
  | 0, _, _ => le_rfl
  | m + 1, f, h => by
    have hlast : f (Fin.last (m + 1)) ≤ f (Fin.last m).castSucc := h (Fin.last m)
    have hinit : f (Fin.last m).castSucc ≤ f 0 :=
      chain_descend_le m (fun i ↦ f i.castSucc) fun r ↦ by
        simpa only [Fin.succ_castSucc] using h r.castSucc
    exact hlast.trans hinit

private lemma chain_descend_lt {α : Type*} :
    ∀ (m : ℕ) (u : Fin (m + 1) → α) (f : α → ℝ),
      (∀ r : Fin m, f (u r.succ) ≤ f (u r.castSucc)) →
      (∀ r : Fin m, u r.castSucc ≠ u r.succ → f (u r.succ) < f (u r.castSucc)) →
      u (Fin.last m) ≠ u 0 →
      f (u (Fin.last m)) < f (u 0)
  | 0, u, _, _, _, hne => absurd rfl hne
  | m + 1, u, f, hle, hlt, hne => by
    by_cases hmid : u (Fin.last m).castSucc = u 0
    · have hne_last : u (Fin.last m).castSucc ≠ u (Fin.last m).succ := by
        intro heq
        exact hne (heq.symm.trans hmid)
      have hstep := hlt (Fin.last m) hne_last
      rwa [Fin.succ_last, hmid] at hstep
    · have hinit := chain_descend_lt m (fun i ↦ u i.castSucc) f
        (fun r ↦ by simpa only [Fin.succ_castSucc] using hle r.castSucc)
        (fun r hr ↦ by simpa only [Fin.succ_castSucc] using hlt r.castSucc hr)
        hmid
      exact lt_of_le_of_lt (hle (Fin.last m)) hinit

/-- Non-strict Muirhead inequality: for any real exponent vectors `a, b : Fin n → ℝ` with
`TauCeti.MajorizedBy b a` and any positive vector `x ∈ posOctant n`,
`symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x`. -/
theorem muirhead_le {n : ℕ} {a b : Fin n → ℝ} (hab : TauCeti.MajorizedBy b a)
    {x : Fin n → ℝ} (hx : x ∈ posOctant n) :
    symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x := by
  obtain ⟨σb, hσb⟩ := TauCeti.exists_perm_decSort b
  obtain ⟨σa, hσa⟩ := TauCeti.exists_perm_decSort a
  have hmaj_sort : TauCeti.MajorizedBy (TauCeti.decSort b) (TauCeti.decSort a) := by
    rw [hσb, hσa]
    exact (hab.comp_perm_left σb).comp_perm_right σa
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy
      (TauCeti.decSort_antitone b) (TauCeti.decSort_antitone a) hmaj_sort
  have hchain := chain_descend_le m (fun i ↦ symMeanMonomial ⊤ (u i) x)
    fun r ↦ symMeanMonomial_top_step_le (hustep r) hx
  rw [hulast, hu0, symMeanMonomial_top_decSort, symMeanMonomial_top_decSort] at hchain
  exact hchain

/-- Muirhead's strict inequality: for any real exponent vectors `a, b : Fin n → ℝ` with
`StrictlyMajorizedBy b a` and any nonconstant positive vector `x ∈ posOctant n`,
`symMeanMonomial ⊤ b x < symMeanMonomial ⊤ a x`. -/
theorem muirhead_lt {n : ℕ} {a b : Fin n → ℝ} (hab : StrictlyMajorizedBy b a)
    {x : Fin n → ℝ} (hx : x ∈ posOctant n) (hnc : IsNonconstantVec x) :
    symMeanMonomial ⊤ b x < symMeanMonomial ⊤ a x := by
  obtain ⟨hmaj, hdec_ne⟩ := strictlyMajorizedBy_iff.mp hab
  obtain ⟨σb, hσb⟩ := TauCeti.exists_perm_decSort b
  obtain ⟨σa, hσa⟩ := TauCeti.exists_perm_decSort a
  have hmaj_sort : TauCeti.MajorizedBy (TauCeti.decSort b) (TauCeti.decSort a) := by
    rw [hσb, hσa]
    exact (hmaj.comp_perm_left σb).comp_perm_right σa
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy
      (TauCeti.decSort_antitone b) (TauCeti.decSort_antitone a) hmaj_sort
  have hchain := chain_descend_lt m u (fun v ↦ symMeanMonomial ⊤ v x)
    (fun r ↦ symMeanMonomial_top_step_le (hustep r) hx)
    (fun r hr ↦ symMeanMonomial_top_step_lt_of_ne (hustep r) hr hx hnc)
    (by rwa [hulast, hu0])
  rwa [hulast, hu0, symMeanMonomial_top_decSort, symMeanMonomial_top_decSort] at hchain

/-- Equality case of Muirhead's inequality on constant positive vectors: whenever `b` and `a` have
equal coordinate sums (`∑ i, b i = ∑ i, a i`) and `x₀ > 0`, `[x^b]_{S_n} = [x^a]_{S_n}` at
`x = (x₀, …, x₀)`. -/
theorem muirhead_eq_of_const {n : ℕ} {a b : Fin n → ℝ} (hsum : ∑ i, b i = ∑ i, a i)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    symMeanMonomial ⊤ b (fun _ ↦ x₀) = symMeanMonomial ⊤ a (fun _ ↦ x₀) := by
  rw [symMeanMonomial_const ⊤ b hx₀, symMeanMonomial_const ⊤ a hx₀, hsum]

/-- Under `StrictlyMajorizedBy b a`, the strict Muirhead inequality `[x^b]_{S_n} < [x^a]_{S_n}`
for `x ∈ posOctant n` holds if and only if `x` is nonconstant. -/
theorem muirhead_lt_iff_isNonconstantVec {n : ℕ} {a b : Fin n → ℝ}
    (hab : StrictlyMajorizedBy b a) {x : Fin n → ℝ} (hx : x ∈ posOctant n) :
    symMeanMonomial ⊤ b x < symMeanMonomial ⊤ a x ↔ IsNonconstantVec x := by
  refine ⟨fun hlt ↦ ?_, muirhead_lt hab hx⟩
  by_contra hconst
  rw [isNonconstantVec_iff] at hconst
  push Not at hconst
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · exact hab.2 (Subsingleton.elim _ _)
  · let i₀ : Fin n := ⟨0, hnpos⟩
    have hx_eq : x = fun _ ↦ x i₀ := funext fun i ↦ hconst i i₀
    have heq := muirhead_eq_of_const hab.1.sum_eq (mem_posOctant_iff.mp hx i₀)
    rw [← hx_eq] at heq
    exact heq.not_lt hlt

/-! ### 7. Converse of Muirhead's inequality -/

/-- Converse of Muirhead's inequality: if `symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x` holds
for every positive vector `x ∈ posOctant n`, then `TauCeti.MajorizedBy b a`. -/
theorem muirhead_converse_majorizedBy {n : ℕ} {a b : Fin n → ℝ}
    (h : ∀ x ∈ posOctant n, symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x) :
    TauCeti.MajorizedBy b a := by
  have hsum : ∑ i, b i = ∑ i, a i := by
    have h2 := h (fun _ ↦ (2 : ℝ)) (mem_posOctant_iff.mpr fun _ ↦ by norm_num)
    rw [symMeanMonomial_const ⊤ b (by norm_num), symMeanMonomial_const ⊤ a (by norm_num)] at h2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hle1 : (∑ i, b i) * Real.log 2 ≤ (∑ i, a i) * Real.log 2 := by
      have hl := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) h2
      rwa [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hl
    have hhalf := h (fun _ ↦ (2⁻¹ : ℝ)) (mem_posOctant_iff.mpr fun _ ↦ by norm_num)
    rw [symMeanMonomial_const ⊤ b (by norm_num),
      symMeanMonomial_const ⊤ a (by norm_num)] at hhalf
    have hle2 : (∑ i, b i) * Real.log (2⁻¹ : ℝ) ≤ (∑ i, a i) * Real.log (2⁻¹ : ℝ) := by
      have hl := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hhalf
      rwa [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hl
    rw [Real.log_inv] at hle2
    nlinarith
  rw [majorizedBy_iff_prefixSum_decSort]
  refine ⟨fun k hk ↦ ?_, hsum⟩
  let a' := TauCeti.decSort a
  let b' := TauCeti.decSort b
  change ∑ i : Fin n with i.val < k, b' i ≤ ∑ i : Fin n with i.val < k, a' i
  rw [← TauCeti.prefixSum_def, ← TauCeti.prefixSum_def]
  by_contra hnot
  have hlt : TauCeti.prefixSum k a' < TauCeti.prefixSum k b' := not_le.mp hnot
  let δ := TauCeti.prefixSum k b' - TauCeti.prefixSum k a'
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hfac_ge_one : (1 : ℝ) ≤ (n.factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos n)
  have hlog_fac_nonneg : 0 ≤ Real.log (n.factorial : ℝ) := Real.log_nonneg hfac_ge_one
  let w := Real.exp ((Real.log (n.factorial : ℝ) + 1) / δ)
  have hw1 : 1 < w := Real.one_lt_exp_iff.mpr (div_pos (by linarith) hδ)
  have hw0 : 0 < w := zero_lt_one.trans hw1
  let xw : Fin n → ℝ := fun i ↦ if i.val < k then w else 1
  have hxw_pos : xw ∈ posOctant n := mem_posOctant_iff.mpr fun i ↦ by
    dsimp only [xw]
    split_ifs <;> linarith
  have hprod_eval : ∀ (u : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      ∏ i : Fin n, xw (σ i) ^ u i = w ^ (∑ i : Fin n with (σ i).val < k, u i) := by
    intro u σ
    have hpoint : ∀ i : Fin n,
        xw (σ i) ^ u i = w ^ (if (σ i).val < k then u i else 0) := by
      intro i
      dsimp only [xw]
      split_ifs <;> simp
    simp_rw [hpoint, Real.rpow_def_of_pos hw0, ← Real.exp_sum, ← Finset.mul_sum,
      Finset.sum_filter]
  have ha'_upper : symMeanMonomial ⊤ a' xw ≤ w ^ TauCeti.prefixSum k a' := by
    rw [symMeanMonomial_top_apply]
    simp_rw [hprod_eval a']
    have hfac_pos : 0 < (n.factorial : ℝ) := by linarith
    have hterm_le : ∀ σ : Equiv.Perm (Fin n),
        w ^ (∑ i : Fin n with (σ i).val < k, a' i) ≤ w ^ TauCeti.prefixSum k a' := by
      intro σ
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (σ i).val < k
      have hScard : S.card = k := by
        have hmap : S.map σ.toEmbedding = Finset.univ.filter fun j : Fin n ↦ j.val < k := by
          ext j
          simp only [S, mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
          exact ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi,
            fun hj ↦ ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩⟩
        have hbase : (Finset.univ.filter fun j : Fin n ↦ j.val < k) =
            Finset.univ.map (Fin.castLEEmb hk.le) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
          exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
        rw [← Finset.card_map σ.toEmbedding, hmap, hbase, Finset.card_map, Finset.card_fin]
      have hsum_le := TauCeti.sum_le_prefixSum_decSort a' S
      rw [hScard, TauCeti.decSort_decSort] at hsum_le
      exact Real.rpow_le_rpow_of_exponent_le hw1.le hsum_le
    calc
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
          w ^ (∑ i : Fin n with (σ i).val < k, a' i)
          ≤ (n.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), w ^ TauCeti.prefixSum k a' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm_le σ)
          (inv_nonneg.mpr hfac_pos.le)
      _ = w ^ TauCeti.prefixSum k a' := by
        simp [Fintype.card_perm, hfac_pos.ne']
  have hb'_lower : (n.factorial : ℝ)⁻¹ * w ^ TauCeti.prefixSum k b' ≤
      symMeanMonomial ⊤ b' xw := by
    rw [symMeanMonomial_top_apply]
    simp_rw [hprod_eval b']
    have hfac_pos : 0 < (n.factorial : ℝ) := by linarith
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hfac_pos.le)
    rw [TauCeti.prefixSum_def]
    have heq1 : (∑ i : Fin n with i.val < k, b' i) =
        ∑ i : Fin n with ((1 : Equiv.Perm (Fin n)) i).val < k, b' i := rfl
    rw [heq1]
    exact Finset.single_le_sum
      (f := fun σ : Equiv.Perm (Fin n) ↦ w ^ (∑ i : Fin n with (σ i).val < k, b' i))
      (fun σ _ ↦ Real.rpow_nonneg hw0.le _) (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
  have hxw_ineq : symMeanMonomial ⊤ b' xw ≤ symMeanMonomial ⊤ a' xw := by
    rw [symMeanMonomial_top_decSort, symMeanMonomial_top_decSort]
    exact h xw hxw_pos
  have hcomb : (n.factorial : ℝ)⁻¹ * w ^ TauCeti.prefixSum k b' ≤
      w ^ TauCeti.prefixSum k a' :=
    hb'_lower.trans (hxw_ineq.trans ha'_upper)
  have hfac_pos : 0 < (n.factorial : ℝ) := by linarith
  have hmul : w ^ TauCeti.prefixSum k b' ≤ (n.factorial : ℝ) * w ^ TauCeti.prefixSum k a' := by
    have hm := mul_le_mul_of_nonneg_left hcomb hfac_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul] at hm
  have hlog_ineq := Real.log_le_log (Real.rpow_pos_of_pos hw0 _) hmul
  rw [Real.log_rpow hw0, Real.log_mul hfac_pos.ne' (Real.rpow_pos_of_pos hw0 _).ne',
    Real.log_rpow hw0] at hlog_ineq
  have hδ_log : δ * Real.log w ≤ Real.log (n.factorial : ℝ) := by
    change (TauCeti.prefixSum k b' - TauCeti.prefixSum k a') * Real.log w ≤ _
    linarith
  have hlogw : δ * Real.log w = Real.log (n.factorial : ℝ) + 1 := by
    dsimp only [w]
    rw [Real.log_exp, mul_div_cancel₀ _ hδ.ne']
  linarith

/-- Counterexample on unsorted nonnegative vectors `a = ![1, 2]` and `b = ![2, 1]` in `Fin 2 → ℝ`:
`a ≠ b` and `symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x` holds for every `x ∈ posOctant 2`, yet
neither `StrictlyMajorizedBy b a` nor the unsorted first-coordinate inequality `b 0 ≤ a 0` holds,
showing that the strict converse of Muirhead's inequality requires `TauCeti.decSort b ≠
TauCeti.decSort a` (or decreasing order on `a` and `b`) rather than merely `a ≠ b`. -/
theorem muirhead_converse_perm_counterexample :
    ∃ a b : Fin 2 → ℝ,
      a ∈ nonnegOctant 2 ∧ b ∈ nonnegOctant 2 ∧ a ≠ b ∧
      (∀ x ∈ posOctant 2, symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x) ∧
      ¬ StrictlyMajorizedBy b a ∧ ¬ (b 0 ≤ a 0) := by
  let a : Fin 2 → ℝ := ![1, 2]
  let b : Fin 2 → ℝ := ![2, 1]
  have ha : a ∈ nonnegOctant 2 := by
    rw [mem_nonnegOctant_iff]; intro i; fin_cases i <;> simp [a]
  have hb : b ∈ nonnegOctant 2 := by
    rw [mem_nonnegOctant_iff]; intro i; fin_cases i <;> simp [b]
  have hne : a ≠ b := fun h ↦ by
    have h0 := congr_fun h 0
    simp [a, b] at h0
  have hle : ∀ x ∈ posOctant 2, symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x := by
    intro x _
    have heq : symMeanMonomial ⊤ b x = symMeanMonomial ⊤ a x := by
      rw [symMeanMonomial_fin2_top_apply, symMeanMonomial_fin2_top_apply]
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    exact heq.le
  have hdec : TauCeti.decSort b = TauCeti.decSort a :=
    TauCeti.decSort_eq_iff_exists_perm.mpr
      ⟨Equiv.swap 0 1, by ext i; fin_cases i <;> simp [a, b]⟩
  have hnot_strict : ¬ StrictlyMajorizedBy b a := fun h ↦ h.2 hdec
  have hnot_le0 : ¬ (b 0 ≤ a 0) := by simp [a, b]
  exact ⟨a, b, ha, hb, hne, hle, hnot_strict, hnot_le0⟩

/-- Strict converse of Muirhead's inequality on unsorted vectors: if `TauCeti.decSort b ≠
TauCeti.decSort a` and `symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x` for every positive vector
`x ∈ posOctant n`, then `StrictlyMajorizedBy b a`. -/
theorem muirhead_converse_strictlyMajorizedBy {n : ℕ} {a b : Fin n → ℝ}
    (hne : TauCeti.decSort b ≠ TauCeti.decSort a)
    (h : ∀ x ∈ posOctant n, symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x) :
    StrictlyMajorizedBy b a :=
  strictlyMajorizedBy_iff.mpr ⟨muirhead_converse_majorizedBy h, hne⟩

/-- Strict converse of Muirhead's inequality on decreasing (antitone) vectors: if `a` and `b` are
antitone with `a ≠ b` and `symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x` for every positive vector
`x ∈ posOctant n`, then `StrictlyMajorizedBy b a`. -/
theorem muirhead_converse_of_antitone {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b) (hne : a ≠ b)
    (h : ∀ x ∈ posOctant n, symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x) :
    StrictlyMajorizedBy b a :=
  (strictlyMajorizedBy_of_antitone hb ha).mpr ⟨muirhead_converse_majorizedBy h, hne.symm⟩

/-- Complete characterization of majorization via `S_n`-symmetric monomial means:
`symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x` holds for every positive vector `x ∈ posOctant n`
if and only if `TauCeti.MajorizedBy b a`. -/
theorem symMeanMonomial_le_forall_posOctant_iff {n : ℕ} {a b : Fin n → ℝ} :
    (∀ x ∈ posOctant n, symMeanMonomial ⊤ b x ≤ symMeanMonomial ⊤ a x) ↔
      TauCeti.MajorizedBy b a :=
  ⟨muirhead_converse_majorizedBy, fun hab _ hx ↦ muirhead_le hab hx⟩

/-! ### 8. Additive-multiplicative majorization inequality -/

/-- Additive-multiplicative majorization strict inequality: if `u, v : Fin n → ℝ` are distinct
decreasing positive sequences satisfying `∏_{i ≤ j} v_i ≤ ∏_{i ≤ j} u_i` for every `j : Fin n`,
then `∑_i v_i < ∑_i u_i`. -/
theorem sum_lt_sum_of_antitone_prod_le {n : ℕ} {u v : Fin n → ℝ}
    (hu : Antitone u) (hv : Antitone v) (hu_pos : u ∈ posOctant n) (hv_pos : v ∈ posOctant n)
    (hne : u ≠ v) (hprod : ∀ j : Fin n, ∏ i ∈ Finset.Iic j, v i ≤ ∏ i ∈ Finset.Iic j, u i) :
    ∑ i, v i < ∑ i, u i := by
  cases n with
  | zero => exact absurd (Subsingleton.elim u v) hne
  | succ m =>
    let lastN : Fin (m + 1) := Fin.last m
    let μ := min (v lastN) (u lastN)
    have hμ_pos : 0 < μ :=
      lt_min (mem_posOctant_iff.mp hv_pos lastN) (mem_posOctant_iff.mp hu_pos lastN)
    have hprod_v_pos : 0 < ∏ i : Fin (m + 1), v i :=
      Finset.prod_pos fun i _ ↦ mem_posOctant_iff.mp hv_pos i
    have hprod_u_pos : 0 < ∏ i : Fin (m + 1), u i :=
      Finset.prod_pos fun i _ ↦ mem_posOctant_iff.mp hu_pos i
    have hprod_tot_le : ∏ i : Fin (m + 1), v i ≤ ∏ i : Fin (m + 1), u i := by
      have hij : (Finset.Iic lastN : Finset (Fin (m + 1))) = Finset.univ := by
        ext i; simp [lastN, Fin.le_last]
      simpa only [hij] using hprod lastN
    let vLast : ℝ := μ
    let uLast : ℝ := μ * ((∏ i : Fin (m + 1), v i) / (∏ i : Fin (m + 1), u i))
    have huLast_pos : 0 < uLast := mul_pos hμ_pos (div_pos hprod_v_pos hprod_u_pos)
    have huLast_le_vLast : uLast ≤ vLast := by
      have hdiv_le : (∏ i : Fin (m + 1), v i) / (∏ i : Fin (m + 1), u i) ≤ 1 :=
        div_le_one_of_le₀ hprod_tot_le hprod_u_pos.le
      calc
        uLast = μ * ((∏ i : Fin (m + 1), v i) / (∏ i : Fin (m + 1), u i)) := rfl
        _ ≤ μ * 1 := mul_le_mul_of_nonneg_left hdiv_le hμ_pos.le
        _ = vLast := mul_one μ
    let vExt : Fin (m + 2) → ℝ := Fin.snoc v vLast
    let uExt : Fin (m + 2) → ℝ := Fin.snoc u uLast
    have hvExt_pos : ∀ i, 0 < vExt i := by
      intro i
      induction i using Fin.lastCases with
      | last => simpa [vExt, vLast] using hμ_pos
      | cast i => simpa [vExt] using mem_posOctant_iff.mp hv_pos i
    have huExt_pos : ∀ i, 0 < uExt i := by
      intro i
      induction i using Fin.lastCases with
      | last => simpa [uExt] using huLast_pos
      | cast i => simpa [uExt] using mem_posOctant_iff.mp hu_pos i
    have hvExt_anti : Antitone vExt := by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        have hj : j = Fin.last (m + 1) := le_antisymm (Fin.le_last j) hij
        subst hj; exact le_rfl
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simp only [vExt, Fin.snoc_last, Fin.snoc_castSucc]
          exact (min_le_left _ _).trans (hv (Fin.le_last i'))
        | cast j' =>
          simp only [vExt, Fin.snoc_castSucc]
          exact hv (Fin.castSucc_le_castSucc_iff.mp hij)
    have huExt_anti : Antitone uExt := by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        have hj : j = Fin.last (m + 1) := le_antisymm (Fin.le_last j) hij
        subst hj; exact le_rfl
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simp only [uExt, Fin.snoc_last, Fin.snoc_castSucc]
          exact huLast_le_vLast.trans ((min_le_right _ _).trans (hu (Fin.le_last i')))
        | cast j' =>
          simp only [uExt, Fin.snoc_castSucc]
          exact hu (Fin.castSucc_le_castSucc_iff.mp hij)
    have hprod_ext_eq : ∏ i : Fin (m + 2), vExt i = ∏ i : Fin (m + 2), uExt i := by
      have hpv : ∏ i : Fin (m + 2), vExt i = (∏ i : Fin (m + 1), v i) * vLast := by
        rw [Fin.prod_univ_castSucc]
        simp [vExt]
      have hpu : ∏ i : Fin (m + 2), uExt i = (∏ i : Fin (m + 1), u i) * uLast := by
        rw [Fin.prod_univ_castSucc]
        simp [uExt]
      rw [hpv, hpu]
      dsimp only [vLast, uLast]
      field_simp [hprod_u_pos.ne']
    let b : Fin (m + 2) → ℝ := fun i ↦ Real.log (vExt i)
    let a : Fin (m + 2) → ℝ := fun i ↦ Real.log (uExt i)
    have hb_anti : Antitone b := fun i j hij ↦ Real.log_le_log (hvExt_pos j) (hvExt_anti hij)
    have ha_anti : Antitone a := fun i j hij ↦ Real.log_le_log (huExt_pos j) (huExt_anti hij)
    have hba_ne : b ≠ a := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      intro hba
      have hi := congr_fun hba i₀.castSucc
      simp only [a, b, uExt, vExt, Fin.snoc_castSucc] at hi
      apply hi₀
      rw [← Real.exp_log (mem_posOctant_iff.mp hu_pos i₀),
        ← Real.exp_log (mem_posOctant_iff.mp hv_pos i₀), hi.symm]
    have hba_strict : StrictlyMajorizedBy b a := by
      rw [strictlyMajorizedBy_of_antitone hb_anti ha_anti, majorizedBy_iff_prefixSum_decSort,
        TauCeti.decSort_eq_self_of_antitone hb_anti, TauCeti.decSort_eq_self_of_antitone ha_anti]
      refine ⟨⟨fun k hk ↦ ?_, ?_⟩, hba_ne⟩
      · rcases k with _ | r
        · simp
        · have hr : r < m + 1 := Nat.lt_of_succ_lt_succ hk
          let rFin : Fin (m + 1) := ⟨r, hr⟩
          have hset : (Finset.univ.filter fun i : Fin (m + 2) ↦ i.val < r + 1) =
              (Finset.Iic rFin).map Fin.castSuccEmb := by
            ext i
            induction i using Fin.lastCases with
            | last =>
              simp only [mem_filter, mem_univ, true_and, Fin.val_last, mem_map, mem_Iic,
                Fin.castSuccEmb_apply]
              refine ⟨fun h ↦ absurd h (by omega), fun ⟨j, _, hj⟩ ↦ ?_⟩
              exact absurd hj (Fin.castSucc_ne_last j)
            | cast i' =>
              simp only [mem_filter, mem_univ, true_and, Fin.val_castSucc, mem_map, mem_Iic,
                Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, Fin.le_def, rFin]
              omega
          rw [hset, Finset.sum_map, Finset.sum_map]
          simp only [Fin.castSuccEmb_apply, a, b, uExt, vExt, Fin.snoc_castSucc]
          rw [← Real.log_prod fun i _ ↦ (mem_posOctant_iff.mp hv_pos i).ne',
            ← Real.log_prod fun i _ ↦ (mem_posOctant_iff.mp hu_pos i).ne']
          exact Real.log_le_log
            (Finset.prod_pos fun i _ ↦ mem_posOctant_iff.mp hv_pos i) (hprod rFin)
      · dsimp only [a, b]
        rw [← Real.log_prod fun i _ ↦ (hvExt_pos i).ne',
          ← Real.log_prod fun i _ ↦ (huExt_pos i).ne', hprod_ext_eq]
    let x : Fin (m + 2) → ℝ := fun i ↦ if i = 0 then Real.exp 1 else 1
    have hx_pos : x ∈ posOctant (m + 2) := mem_posOctant_iff.mpr fun i ↦ by
      dsimp only [x]
      split_ifs
      · exact Real.exp_pos 1
      · exact zero_lt_one
    have hx_nc : IsNonconstantVec x := by
      rw [isNonconstantVec_iff]
      refine ⟨0, Fin.last (m + 1), ?_⟩
      have h0_ne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
      simp only [x, ↓reduceIte, h0_ne]
      exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
    have heval : ∀ c : Fin (m + 2) → ℝ,
        symMeanMonomial ⊤ c x =
          (∑ j : Fin (m + 2), Real.exp (c j)) / ((m + 2 : ℕ) : ℝ) := by
      intro c
      rw [← symMeanMonomial_top_single (0 : Fin (m + 2)) (fun j ↦ Real.exp (c j)),
        symMeanMonomial_top_apply, symMeanMonomial_top_apply]
      congr 1
      have hpoint : ∀ σ : Equiv.Perm (Fin (m + 2)),
          ∏ i : Fin (m + 2), x (σ i) ^ c i = Real.exp (c (σ⁻¹ 0)) := by
        intro σ
        rw [Finset.prod_eq_single (σ⁻¹ 0)]
        · have happ : x (σ (σ⁻¹ 0)) = Real.exp 1 := by simp [x]
          rw [happ, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
        · intro i _ hi
          have hσi : σ i ≠ 0 := fun h0 ↦ hi (by simp [← h0])
          simp [x, hσi]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      simp_rw [hpoint, Pi.single_apply]
      have hsingle : ∀ σ : Equiv.Perm (Fin (m + 2)),
          ∏ i : Fin (m + 2), Real.exp (c (σ i)) ^ (if i = 0 then (1 : ℝ) else 0) =
            Real.exp (c (σ 0)) := by
        intro σ
        rw [Finset.prod_eq_single 0]
        · simp
        · intro i _ hi; simp [hi]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hsingle]
      exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (m + 2)))) fun σ ↦ Real.exp (c (σ 0))
    have hmuir := muirhead_lt hba_strict hx_pos hx_nc
    rw [heval b, heval a] at hmuir
    have hN_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hsum_ext_lt : ∑ j : Fin (m + 2), Real.exp (b j) < ∑ j : Fin (m + 2), Real.exp (a j) :=
      (div_lt_div_iff_of_pos_right hN_pos).mp hmuir
    have hexp_b : ∀ j, Real.exp (b j) = vExt j := fun j ↦ Real.exp_log (hvExt_pos j)
    have hexp_a : ∀ j, Real.exp (a j) = uExt j := fun j ↦ Real.exp_log (huExt_pos j)
    simp_rw [hexp_b, hexp_a] at hsum_ext_lt
    have hsv : ∑ j : Fin (m + 2), vExt j = (∑ i : Fin (m + 1), v i) + vLast := by
      rw [Fin.sum_univ_castSucc]
      simp [vExt]
    have hsu : ∑ j : Fin (m + 2), uExt j = (∑ i : Fin (m + 1), u i) + uLast := by
      rw [Fin.sum_univ_castSucc]
      simp [uExt]
    linarith

/-- Non-strict additive-multiplicative majorization inequality: if `u, v : Fin n → ℝ` are
decreasing positive sequences satisfying `∏_{i ≤ j} v_i ≤ ∏_{i ≤ j} u_i` for every `j : Fin n`,
then `∑_i v_i ≤ ∑_i u_i`. -/
theorem sum_le_sum_of_antitone_prod_le {n : ℕ} {u v : Fin n → ℝ}
    (hu : Antitone u) (hv : Antitone v) (hu_pos : u ∈ posOctant n) (hv_pos : v ∈ posOctant n)
    (hprod : ∀ j : Fin n, ∏ i ∈ Finset.Iic j, v i ≤ ∏ i ∈ Finset.Iic j, u i) :
    ∑ i, v i ≤ ∑ i, u i := by
  rcases eq_or_ne u v with rfl | hne
  · exact le_rfl
  · exact (sum_lt_sum_of_antitone_prod_le hu hv hu_pos hv_pos hne hprod).le

end Papers.arxiv_2201_01270
