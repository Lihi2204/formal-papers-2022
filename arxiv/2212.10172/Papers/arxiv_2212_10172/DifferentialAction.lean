module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "On Higher Partial Derivatives
   of Implicit Functions and their Combinatorics", arXiv:2212.10172,
   https://arxiv.org/abs/2212.10172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10172.BuildingBlocks
public import Papers.arxiv_2212_10172.PartitionIndex
public import Papers.arxiv_2212_10172.CombinatorialRecurrence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differential Action on Building-Block Products and Higher Implicit Derivative Structure

This module formalizes the differential action on products of building-block operators and the
resulting recursive and structural formulas for higher partial derivatives of implicit functions
from Sections 2 and 3 of Shaul Zemel, "On Higher Partial Derivatives of Implicit Functions and
their Combinatorics" (`arXiv:2212.10172v1`):

* Building-block factors `deltaTerm` and monomial products `deltaProd`, together with smoothness
  and `aTildeEquivA` factorization identities.
* Lemma 10 (`lemma_contcalpha`, `lemma_contcalpha_implicitFunction`): action of the differential
  operator $f_y^2 \partial_k - (2n-1)\Delta_k f_y$ on a single building-block monomial product.
* Corollary 12 (`coeffRecStep`, `cor_contcbeta_step`, `cor_contcbeta_denfree`, `cor_contcbeta`,
  `cor_contcbeta_implicitFunction`): induced coefficient recurrence under differentiation.
* Signed combinatorial recurrence (`prop_indcomb_signed`) and core denominator-free evaluation
  (`thm_coeffval_denfree_core`).
* Proposition 4 (`prop_formnoden_aTilde`, `prop_formnoden`, `prop_formnoden_implicitFunction`)
  and Corollary 8 (`cor_formwden`, `cor_formwden_implicitFunction`): general denominator-free and
  reduced-denominator forms for $y_I$.

All proofs use standard Lean axioms only.
-/

open Filter Finset MultiIndex
open scoped BigOperators ContDiff Nat Topology

namespace Papers.arxiv_2212_10172

public section

/-! ### 1. Building-Block Monomial Products -/

/-- The single building-block factor $\Delta_J f_{y^r}(p)$ associated with a pair
`q = (J, r) : PartPair N`. -/
noncomputable def deltaTerm {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ)
    (q : PartPair N) : ℝ :=
  deltaOp f (MultiIndex.mixedPartialDeriv 0 q.2 f) q.1 p

/-- Unfolding formula for `deltaTerm`. -/
theorem deltaTerm_def {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ)
    (q : PartPair N) :
    deltaTerm f p q = deltaOp f (MultiIndex.mixedPartialDeriv 0 q.2 f) q.1 p := by
  rfl

/-- Evaluating `deltaTerm` on `(0, 1)` recovers `partialCoordY f p`. -/
@[simp]
theorem deltaTerm_zero_one {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    deltaTerm f p (0, 1) = MultiIndex.partialCoordY f p := by
  rw [deltaTerm_def, deltaOp_zero, MultiIndex.mixedPartialDeriv_zero_one]

/-- Evaluating `deltaTerm` on a singleton `(e_j, 0)` vanishes identically. -/
theorem deltaTerm_single_one_zero {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ)
    (j : Fin N) :
    deltaTerm f p (Pi.single j 1, 0) = 0 := by
  rw [deltaTerm_def, MultiIndex.mixedPartialDeriv_zero_zero, deltaOp_f_single_one]

/-- Evaluating `deltaTerm` on `(0, 0)` returns `f p`. -/
theorem deltaTerm_zero_zero {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    deltaTerm f p (0, 0) = f p := by
  rw [deltaTerm_def, MultiIndex.mixedPartialDeriv_zero_zero, deltaOp_zero]

/-- Regularity preservation for a single building-block factor `deltaTerm`. -/
theorem contDiffAt_deltaTerm {N : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    {q : PartPair N} {m n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f p) (hmn : m + ((q.1.degree + q.2 : ℕ) : ℕ∞ω) ≤ n)
    (hmf : q.1 = 0 ∨ m + 1 ≤ n) :
    ContDiffAt ℝ m (fun u ↦ deltaTerm f u q) p := by
  have hg : ContDiffAt ℝ (m + (q.1.degree : ℕ)) (MultiIndex.mixedPartialDeriv 0 q.2 f) p := by
    refine contDiffAt_mixedPartialDeriv hf ?_
    calc
      (m + (q.1.degree : ℕ)) + (((0 : MultiIndex N).degree + q.2 : ℕ) : ℕ∞ω)
          = m + ((q.1.degree + q.2 : ℕ) : ℕ∞ω) := by
            simp only [MultiIndex.degree_zero, zero_add, Nat.cast_add, add_assoc]
      _ ≤ n := hmn
  exact contDiffAt_deltaOp_of_le (J := q.1) (m := m) hf hg hmf le_rfl

/-- Product of building-block factors `∏ q ∈ m.support, deltaTerm f p q ^ m q` indexed by a
multiplicity vector `m : PartMult N`. -/
noncomputable def deltaProd {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ)
    (m : PartMult N) : ℝ :=
  ∏ q ∈ m.support, deltaTerm f p q ^ m q

/-- Unfolding formula for `deltaProd`. -/
theorem deltaProd_def {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ)
    (m : PartMult N) :
    deltaProd f p m = ∏ q ∈ m.support, deltaTerm f p q ^ m q := by
  rfl

/-- `deltaProd` of the zero multiplicity vector equals `1`. -/
@[simp]
theorem deltaProd_zero {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    deltaProd f p (0 : PartMult N) = 1 := by
  simp [deltaProd_def]

/-- `deltaProd` of a single multiplicity `Finsupp.single q c` equals `deltaTerm f p q ^ c`. -/
theorem deltaProd_single {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ)
    (q : PartPair N) (c : ℕ) :
    deltaProd f p (Finsupp.single q c) = deltaTerm f p q ^ c := by
  rw [deltaProd_def]
  change (Finsupp.single q c).prod (fun r k ↦ deltaTerm f p r ^ k) = _
  exact Finsupp.prod_single_index (pow_zero _)

/-- `deltaProd` converts addition of multiplicity vectors into multiplication. -/
theorem deltaProd_add {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ)
    (m₁ m₂ : PartMult N) :
    deltaProd f p (m₁ + m₂) = deltaProd f p m₁ * deltaProd f p m₂ := by
  rw [deltaProd_def, deltaProd_def, deltaProd_def]
  change (m₁ + m₂).prod (fun r k ↦ deltaTerm f p r ^ k) =
    m₁.prod (fun r k ↦ deltaTerm f p r ^ k) * m₂.prod (fun r k ↦ deltaTerm f p r ^ k)
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- Factorization of `deltaProd` under `aTildeEquivA`: separating the `f_y` factor. -/
theorem deltaProd_aTildeEquivA {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {m : PartMult N} (hm : IsATilde I m) (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    deltaProd f p m =
      MultiIndex.partialCoordY f p ^ m (0, 1) *
        deltaProd f p (aTildeEquivA I hI ⟨m, hm⟩).1 := by
  have hsplit : m = Finsupp.single (0, 1) (m (0, 1)) + (aTildeEquivA I hI ⟨m, hm⟩).1 := by
    ext q
    rw [Finsupp.add_apply, aTildeEquivA_apply]
    by_cases hq : q = (0, 1)
    · subst hq; simp
    · simp [hq]
  conv_lhs => rw [hsplit]
  rw [deltaProd_add, deltaProd_single, deltaTerm_zero_one]

/-- Factorization of `deltaProd` under `(aTildeEquivA I hI).symm`. -/
theorem deltaProd_aTildeEquivA_symm {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    (α : ASet I) (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    deltaProd f p ((aTildeEquivA I hI).symm α).1 =
      MultiIndex.partialCoordY f p ^ (I.degree - 1 - totalParts α.1) *
        deltaProd f p α.1 := by
  have h := deltaProd_aTildeEquivA hI ((aTildeEquivA I hI).symm α).2 f p
  rw [Subtype.eta, Equiv.apply_symm_apply, aTildeEquivA_symm_apply,
    ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0] at h
  exact h

/-- Every pair `q` in the support of an element `m ∈ Ã_I` has total derivative order at most
`I.degree`. -/
theorem max_order_le_of_isATilde {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {m : PartMult N} (hm : IsATilde I m) {q : PartPair N} (hq : q ∈ m.support) :
    q.1.degree + q.2 ≤ I.degree := by
  rcases (isATilde_iff I m).mp hm with ⟨hvan, hparts, hy, hmulti⟩
  have hge1 : ∀ r ∈ m.support, 1 ≤ r.1.degree + r.2 := by
    intro r hr
    have hmr : m r ≠ 0 := Finsupp.mem_support_iff.mp hr
    rcases Nat.eq_zero_or_pos r.2 with hr0 | hrpos
    · by_contra hlt; exact hmr (hvan r hr0 (by omega))
    · omega
  have hsum_eq :
      (∑ r ∈ m.support, (r.1.degree + r.2 - 1) * m r) + totalParts m =
        totalDegree m + totalYOrder m := by
    rw [totalParts_def, totalDegree_eq_sum, totalYOrder_def]
    simp only [Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 := hge1 r hr
    have h1 : (r.1.degree + r.2 - 1) * m r + 1 * m r = (r.1.degree + r.2) * m r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hr1]
    rw [one_mul, Nat.add_mul] at h1
    exact h1
  have hdeg : totalDegree m = I.degree := by rw [totalDegree_def, hmulti]
  have hsingle : (q.1.degree + q.2 - 1) * m q ≤ ∑ r ∈ m.support, (r.1.degree + r.2 - 1) * m r :=
    Finset.single_le_sum (f := fun r ↦ (r.1.degree + r.2 - 1) * m r) (fun _ _ ↦ Nat.zero_le _) hq
  have hmq : 1 ≤ m q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
  have hle : q.1.degree + q.2 - 1 ≤ (q.1.degree + q.2 - 1) * m q :=
    Nat.le_mul_of_pos_right _ hmq
  omega

private lemma contDiffAt_finset_prod_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {m : ℕ∞ω} {g : ι → E → ℝ} {x : E}
    (hg : ∀ a ∈ s, ContDiffAt ℝ m (g a) x) :
    ContDiffAt ℝ m (fun u ↦ ∏ a ∈ s, g a u) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiffAt_const
  | @insert a s has ih =>
    have hfn : (fun u ↦ ∏ b ∈ insert a s, g b u) = fun u ↦ g a u * ∏ b ∈ s, g b u :=
      funext fun u ↦ Finset.prod_insert has
    rw [hfn]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- Regularity preservation for `deltaProd`: for `m ∈ Ã_I` and `C^{|I| + k}` defining function
`f`, `u ↦ deltaProd f u m` is `C^k` at `p`. -/
theorem contDiffAt_deltaProd {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {m : PartMult N} (hm : IsATilde I m) {k : ℕ} {f : (Fin N → ℝ) × ℝ → ℝ}
    {p : (Fin N → ℝ) × ℝ} (hf : ContDiffAt ℝ ((I.degree + k : ℕ) : ℕ∞ω) f p) :
    ContDiffAt ℝ (k : ℕ∞ω) (fun u ↦ deltaProd f u m) p := by
  rw [show (fun u ↦ deltaProd f u m) = fun u ↦ ∏ q ∈ m.support, deltaTerm f u q ^ m q from
    funext fun _ ↦ deltaProd_def _ _ _]
  refine contDiffAt_finset_prod_aux m.support fun q hq ↦ ?_
  have hord := max_order_le_of_isATilde hI hm hq
  exact (contDiffAt_deltaTerm hf (by norm_cast; omega) (Or.inr (by norm_cast; omega))).pow (m q)

/-! ### 2. Differential Action on a Single Product (Lemma 10) -/

private lemma differentiableAt_comp_section_aux {N : ℕ} {g : (Fin N → ℝ) × ℝ → ℝ}
    {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hg : DifferentiableAt ℝ g p) (hy : DifferentiableAt ℝ y p.1) (hy_at : y p.1 = p.2) :
    DifferentiableAt ℝ (fun u ↦ g (u, y u)) p.1 := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  exact DifferentiableAt.comp (g := g) (f := fun u ↦ (u, y u)) p.1 (hp.symm ▸ hg)
    (differentiableAt_id.prodMk hy)

private lemma differentiableAt_pow_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) :
    ∀ n : ℕ, DifferentiableAt ℝ (fun u ↦ g u ^ n) x
  | 0 => by simp
  | n + 1 => by simpa only [pow_succ] using (differentiableAt_pow_aux hg n).fun_mul hg

private lemma tsub_single_add_single_aux {N : ℕ} {m : PartMult N} {q : PartPair N}
    (hq : 1 ≤ m q) :
    (m - Finsupp.single q 1) + Finsupp.single q 1 = m := by
  ext r
  simp only [Finsupp.add_apply, Finsupp.tsub_apply]
  by_cases hr : r = q
  · subst hr; simp only [Finsupp.single_eq_same]; omega
  · simp [Finsupp.single_eq_of_ne hr]

private lemma deltaProd_tsub_single_eq_erase_mul {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) (m : PartMult N) {q : PartPair N} (hq : q ∈ m.support) :
    deltaProd f p (m - Finsupp.single q 1) =
      deltaTerm f p q ^ (m q - 1) * ∏ r ∈ m.support.erase q, deltaTerm f p r ^ m r := by
  classical
  let m' : PartMult N := m - Finsupp.single q 1
  have hsub : m'.support ⊆ m.support := by
    intro r hr
    rw [Finsupp.mem_support_iff] at hr ⊢
    intro h0; apply hr; simp [m', Finsupp.tsub_apply, h0]
  have hprod : deltaProd f p m' = ∏ r ∈ m.support, deltaTerm f p r ^ m' r := by
    rw [deltaProd_def]
    exact Finset.prod_subset hsub fun r _ hr ↦ by rw [Finsupp.notMem_support_iff.mp hr, pow_zero]
  change deltaProd f p m' = _
  rw [hprod, ← Finset.mul_prod_erase m.support _ hq]
  congr 1
  · simp [m', Finsupp.tsub_apply]
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp [m', Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hr).1]

private lemma deltaProd_tsub_single_mul {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ)
    (p : (Fin N → ℝ) × ℝ) {m : PartMult N} {q : PartPair N} (hq : 1 ≤ m q) :
    deltaProd f p (m - Finsupp.single q 1) * deltaTerm f p q = deltaProd f p m := by
  rw [← pow_one (deltaTerm f p q), ← deltaProd_single, ← deltaProd_add,
    tsub_single_add_single_aux hq]

private lemma deltaProd_alphaPlus {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ)
    (m : PartMult N) (k : Fin N) (Jt : MultiIndex N) (rt : ℕ) :
    deltaProd f p (alphaPlus m k Jt rt) =
      deltaProd f p (m - Finsupp.single (Jt, rt) 1) *
        MultiIndex.partialCoordY f p * deltaTerm f p (Jt + Pi.single k 1, rt) := by
  rw [alphaPlus_def, deltaProd_add, deltaProd_add, deltaProd_single, deltaProd_single,
    pow_one, pow_one, deltaTerm_zero_one]

private lemma deltaProd_alphaT {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ)
    (m : PartMult N) (k : Fin N) (Jt : MultiIndex N) (rt : ℕ) (j : Fin N) :
    deltaProd f p (alphaT m k Jt rt j) =
      deltaProd f p (m - Finsupp.single (Jt, rt) 1) *
        deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
        deltaTerm f p (Jt - Pi.single j 1, rt + 1) := by
  rw [alphaT_def, deltaProd_add, deltaProd_add, deltaProd_single, deltaProd_single,
    pow_one, pow_one, deltaTerm_def, MultiIndex.mixedPartialDeriv_zero_zero]

private lemma deltaProd_alphaM {N : ℕ} (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ)
    (m : PartMult N) (k : Fin N) :
    deltaProd f p (alphaM m k) =
      deltaProd f p m * deltaOp f (MultiIndex.partialCoordY f) (Pi.single k 1) p := by
  rw [alphaM_def, deltaProd_add, deltaProd_single, pow_one, deltaTerm_def,
    MultiIndex.mixedPartialDeriv_zero_one]

private lemma eq_zero_one_of_isATilde_lt_two {N : ℕ} {I : MultiIndex N} {m : PartMult N}
    (hm : IsATilde I m) {q : PartPair N} (hq : q ∈ m.support) (hlt : ¬ 2 ≤ q.1.degree + q.2) :
    q = (0, 1) := by
  have hmr : m q ≠ 0 := Finsupp.mem_support_iff.mp hq
  rcases Nat.eq_zero_or_pos q.2 with hr0 | hrpos
  · exact absurd (((isATilde_iff I m).mp hm).1 q hr0 (by omega)) hmr
  · exact Prod.ext (MultiIndex.eq_zero_of_degree_eq_zero (by omega)) (by omega)

private lemma lemma_contcalpha_one {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {m : PartMult N} (hm : IsATilde I m) (k : Fin N)
    {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) f p)
    (hy : DifferentiableAt ℝ y p.1) (hy_at : y p.1 = p.2)
    (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) :
    MultiIndex.partialCoordY f p ^ 2 *
        MultiIndex.partialDeriv k (fun u ↦ deltaProd f (u, y u) m) p.1 -
      ((2 * I.degree - 1 : ℕ) : ℝ) *
        deltaOp f (MultiIndex.partialCoordY f) (Pi.single k 1) p * deltaProd f p m =
      (∑ q ∈ m.support,
        if 2 ≤ q.1.degree + q.2 then
          (m q : ℝ) * deltaProd f p (alphaPlus m k q.1 q.2)
        else 0) -
      (∑ q ∈ m.support, ∑ j : Fin N,
        if 1 ≤ q.1 j ∧ q ≠ (Pi.single j 1 + Pi.single k 1, 0) then
          ((q.1 j * m q : ℕ) : ℝ) * deltaProd f p (alphaT m k q.1 q.2 j)
        else 0) -
      (((I.degree - 1 : ℕ) : ℝ) - (m (0, 1) : ℝ) +
        ∑ j : Fin N,
          ((if j = k then 2 else 1 : ℕ) : ℝ) *
            (m (Pi.single j 1 + Pi.single k 1, 0) : ℝ)) *
        deltaProd f p (alphaM m k) := by
  classical
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hf2 : ContDiffAt ℝ (2 : ℕ∞ω) f p := hf.of_le (by norm_cast; omega)
  have hdiff_term : ∀ q ∈ m.support, DifferentiableAt ℝ (fun u ↦ deltaTerm f (u, y u) q) p.1 := by
    intro q hq
    have hord := max_order_le_of_isATilde hI hm hq
    exact differentiableAt_comp_section_aux
      ((contDiffAt_deltaTerm hf (by norm_cast; omega)
        (Or.inr (by norm_cast; omega))).differentiableAt
        one_ne_zero) hy hy_at
  let T1 : PartPair N → ℝ := fun q ↦
    (m q : ℝ) * (deltaProd f p (m - Finsupp.single q 1) * MultiIndex.partialCoordY f p *
      deltaTerm f p (q.1 + Pi.single k 1, q.2))
  let T3 : PartPair N → Fin N → ℝ := fun q j ↦
    ((q.1 j * m q : ℕ) : ℝ) * (deltaProd f p (m - Finsupp.single q 1) *
      deltaOp f f (Pi.single j 1 + Pi.single k 1) p *
      deltaTerm f p (q.1 - Pi.single j 1, q.2 + 1))
  have hprod_deriv :
      MultiIndex.partialCoordY f p ^ 2 *
          MultiIndex.partialDeriv k (fun u ↦ deltaProd f (u, y u) m) p.1 =
        ∑ q ∈ m.support,
          (T1 q + ((q.1.degree * m q : ℕ) : ℝ) * deltaProd f p (alphaM m k) -
            ∑ j : Fin N, T3 q j) := by
    rw [show (fun u ↦ deltaProd f (u, y u) m) =
      fun u ↦ ∏ q ∈ m.support, deltaTerm f (u, y u) q ^ m q
      from funext fun _ ↦ deltaProd_def _ _ _,
      partialDeriv_finset_prod m.support fun q hq ↦ differentiableAt_pow_aux (hdiff_term q hq)
        (m q),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hord := max_order_le_of_isATilde hI hm hq
    have hmq : 1 ≤ m q := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
    have hg_cd : ContDiffAt ℝ ((q.1.degree + 1 : ℕ) : ℕ∞ω)
        (MultiIndex.mixedPartialDeriv 0 q.2 f) p :=
      contDiffAt_mixedPartialDeriv hf
        (by simp only [MultiIndex.degree_zero, zero_add]; norm_cast; omega)
    have hder := lemma_derDelta (f := f) (g := MultiIndex.mixedPartialDeriv 0 q.2 f)
      (y := y) (p := p) q.1 k hf2 hg_cd hy hy_at hf_eq
    rw [partialDeriv_pow (hdiff_term q hq) (m q), hp]
    have hfact : MultiIndex.partialCoordY f p ^ 2 *
        ((m q : ℝ) * deltaTerm f p q ^ (m q - 1) *
          MultiIndex.partialDeriv k (fun u ↦ deltaTerm f (u, y u) q) p.1 *
          ∏ r ∈ m.support.erase q, deltaTerm f p r ^ m r) =
        (m q : ℝ) * deltaProd f p (m - Finsupp.single q 1) *
          (MultiIndex.partialCoordY f p ^ 2 * MultiIndex.partialDeriv k
            (fun u ↦ deltaOp f (MultiIndex.mixedPartialDeriv 0 q.2 f) q.1 (u, y u)) p.1) := by
      rw [deltaProd_tsub_single_eq_erase_mul f p m hq]; dsimp only [deltaTerm]; ring
    rw [hfact, hder, mul_sub, mul_add, Finset.mul_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
    · dsimp only [T1]; rw [deltaTerm_def]; ring
    · rw [← deltaTerm_def, deltaProd_alphaM, ← deltaProd_tsub_single_mul f p hmq, Nat.cast_mul]
      ring
    · dsimp only [T3]; rw [MultiIndex.partialCoordY_mixedPartialDeriv, deltaTerm_def, Nat.cast_mul]
      ring
  have hsum1 : ∑ q ∈ m.support, T1 q =
      (∑ q ∈ m.support,
        if 2 ≤ q.1.degree + q.2 then (m q : ℝ) * deltaProd f p (alphaPlus m k q.1 q.2) else 0) +
      (m (0, 1) : ℝ) * deltaProd f p (alphaM m k) := by
    have hsplit : ∑ q ∈ m.support, T1 q =
        (∑ q ∈ m.support,
          if 2 ≤ q.1.degree + q.2 then (m q : ℝ) * deltaProd f p (alphaPlus m k q.1 q.2) else 0) +
        (∑ q ∈ m.support, if ¬ 2 ≤ q.1.degree + q.2 then T1 q else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by
        by_cases h2 : 2 ≤ q.1.degree + q.2 <;> simp [h2, T1, deltaProd_alphaPlus]
    rw [hsplit]; congr 1
    by_cases h01 : (0, 1) ∈ m.support
    · rw [Finset.sum_eq_single (0, 1)]
      · have hm01 : 1 ≤ m (0, 1) := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h01)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp : ¬ (2 ≤ (0 : MultiIndex N).degree + 1)) h]
        dsimp only [T1]
        rw [deltaProd_alphaM, ← deltaProd_tsub_single_mul f p hm01, deltaTerm_zero_one, zero_add,
          deltaTerm_def, MultiIndex.mixedPartialDeriv_zero_one]
      · exact fun q hq hne ↦ ite_eq_right_iff.mpr fun hnot ↦
          absurd (eq_zero_one_of_isATilde_lt_two hm hq hnot) hne
      · exact fun hnot ↦ (hnot h01).elim
    · rw [Finsupp.notMem_support_iff.mp h01, Nat.cast_zero, zero_mul]
      exact Finset.sum_eq_zero fun q hq ↦ ite_eq_right_iff.mpr fun hnot ↦
        absurd (eq_zero_one_of_isATilde_lt_two hm hq hnot ▸ hq) h01
  have hsum2 : (∑ q ∈ m.support, ((q.1.degree * m q : ℕ) : ℝ) * deltaProd f p (alphaM m k)) =
      (I.degree : ℝ) * deltaProd f p (alphaM m k) := by
    rw [← Finset.sum_mul]; congr 1
    exact_mod_cast (show ∑ q ∈ m.support, q.1.degree * m q = I.degree by
      rw [← ((isATilde_iff I m).mp hm).2.2.2, ← totalDegree_def, totalDegree_eq_sum, Finsupp.sum])
  have hsum3 : (∑ q ∈ m.support, ∑ j : Fin N, T3 q j) =
      (∑ q ∈ m.support, ∑ j : Fin N,
        if 1 ≤ q.1 j ∧ q ≠ (Pi.single j 1 + Pi.single k 1, 0) then
          ((q.1 j * m q : ℕ) : ℝ) * deltaProd f p (alphaT m k q.1 q.2 j)
        else 0) +
      (∑ j : Fin N, ((if j = k then 2 else 1 : ℕ) : ℝ) *
        (m (Pi.single j 1 + Pi.single k 1, 0) : ℝ)) * deltaProd f p (alphaM m k) := by
    have hsplit : (∑ q ∈ m.support, ∑ j : Fin N, T3 q j) =
        (∑ q ∈ m.support, ∑ j : Fin N,
          if 1 ≤ q.1 j ∧ q ≠ (Pi.single j 1 + Pi.single k 1, 0) then
            ((q.1 j * m q : ℕ) : ℝ) * deltaProd f p (alphaT m k q.1 q.2 j)
          else 0) +
        (∑ j : Fin N, ∑ q ∈ m.support,
          if q = (Pi.single j 1 + Pi.single k 1, 0) then T3 q j else 0) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := m.support), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hqj : 1 ≤ q.1 j
      · by_cases hne : q = (Pi.single j 1 + Pi.single k 1, 0)
        · simp [hne]
        · simp [hqj, hne, T3, deltaProd_alphaT]
      · have hq0 : q.1 j = 0 := by omega
        have hne : q ≠ (Pi.single j 1 + Pi.single k 1, 0) := by
          intro h; have h1 := congrArg (fun r : PartPair N ↦ r.1 j) h; simp [hq0] at h1; omega
        simp [hq0, hne, T3]
    rw [hsplit, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set qjk : PartPair N := (Pi.single j 1 + Pi.single k 1, 0)
    by_cases hmem : qjk ∈ m.support
    · rw [Finset.sum_eq_single qjk]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hmjk : 1 ≤ m qjk := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
        have hval_j : qjk.1 j = if j = k then 2 else 1 := by
          dsimp only [qjk]; by_cases hjk : j = k <;> simp [hjk]
        have hsub_jk : qjk.1 - Pi.single j 1 = Pi.single k 1 := by
          dsimp only [qjk]; ext i; by_cases hij : i = j <;> simp [hij, Pi.single_eq_of_ne]
        dsimp only [T3]
        rw [hsub_jk, show qjk.2 + 1 = 1 from rfl,
          show deltaOp f f (Pi.single j 1 + Pi.single k 1) p = deltaTerm f p qjk by
            rw [deltaTerm_def, MultiIndex.mixedPartialDeriv_zero_zero],
          deltaProd_tsub_single_mul f p hmjk, deltaProd_alphaM, deltaTerm_def,
          MultiIndex.mixedPartialDeriv_zero_one, hval_j, Nat.cast_mul]
      · exact fun q _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · exact fun hnot ↦ (hnot hmem).elim
    · rw [Finsupp.notMem_support_iff.mp hmem, Nat.cast_zero, mul_zero, zero_mul]
      exact Finset.sum_eq_zero fun q hq ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hq) hmem
  have hcast1 : ((2 * I.degree - 1 : ℕ) : ℝ) = 2 * (I.degree : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcast2 : ((I.degree - 1 : ℕ) : ℝ) = (I.degree : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hprod_deriv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hsum1, hsum2, hsum3, show ((2 * I.degree - 1 : ℕ) : ℝ) *
      deltaOp f (MultiIndex.partialCoordY f) (Pi.single k 1) p * deltaProd f p m =
      ((2 * I.degree - 1 : ℕ) : ℝ) * deltaProd f p (alphaM m k) by rw [deltaProd_alphaM]; ring,
    hcast1, hcast2]
  ring

/-- Action of the differential operator `f_y^2 ∂_k - (2|I| - 1) Δ_k f_y` on a scaled
building-block monomial product `c * deltaProd f (u, y u) m` for `m ∈ Ã_I`. -/
theorem lemma_contcalpha {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {m : PartMult N} (hm : IsATilde I m) (k : Fin N) (c : ℝ)
    {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) f p)
    (hy : DifferentiableAt ℝ y p.1) (hy_at : y p.1 = p.2)
    (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) :
    MultiIndex.partialCoordY f p ^ 2 *
        MultiIndex.partialDeriv k (fun u ↦ c * deltaProd f (u, y u) m) p.1 -
      ((2 * I.degree - 1 : ℕ) : ℝ) *
        deltaOp f (MultiIndex.partialCoordY f) (Pi.single k 1) p * (c * deltaProd f p m) =
      (∑ q ∈ m.support,
        if 2 ≤ q.1.degree + q.2 then
          (m q : ℝ) * c * deltaProd f p (alphaPlus m k q.1 q.2)
        else 0) -
      (∑ q ∈ m.support, ∑ j : Fin N,
        if 1 ≤ q.1 j ∧ q ≠ (Pi.single j 1 + Pi.single k 1, 0) then
          ((q.1 j * m q : ℕ) : ℝ) * c * deltaProd f p (alphaT m k q.1 q.2 j)
        else 0) -
      (((I.degree - 1 : ℕ) : ℝ) - (m (0, 1) : ℝ) +
        ∑ j : Fin N,
          ((if j = k then 2 else 1 : ℕ) : ℝ) *
            (m (Pi.single j 1 + Pi.single k 1, 0) : ℝ)) *
        c * deltaProd f p (alphaM m k) := by
  have hdiff : DifferentiableAt ℝ (fun u ↦ deltaProd f (u, y u) m) p.1 :=
    differentiableAt_comp_section_aux
      ((contDiffAt_deltaProd hI hm (k := 1) hf).differentiableAt one_ne_zero) hy hy_at
  rw [partialDeriv_const_mul hdiff]
  have h1 := congrArg (c * ·) (lemma_contcalpha_one hI hm k hf hy hy_at hf_eq)
  simp only [mul_sub, Finset.mul_sum, mul_ite, mul_zero] at h1
  have h1' : ∀ q, c * ((m q : ℝ) * deltaProd f p (alphaPlus m k q.1 q.2)) =
      (m q : ℝ) * c * deltaProd f p (alphaPlus m k q.1 q.2) := fun _ ↦ by ring
  have h2' : ∀ q j, c * (((q.1 j * m q : ℕ) : ℝ) * deltaProd f p (alphaT m k q.1 q.2 j)) =
      ((q.1 j * m q : ℕ) : ℝ) * c * deltaProd f p (alphaT m k q.1 q.2 j) := fun _ _ ↦ by ring
  simp only [h1', h2'] at h1
  linear_combination h1

/-- Differential action on a single building-block product specialized to
`ContDiffAt.implicitFunction`. -/
theorem lemma_contcalpha_implicitFunction {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    {m : PartMult N} (hm : IsATilde I m) (k : Fin N) (c : ℝ)
    {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    let pn : ((I.degree + 1 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction pn if₂
    MultiIndex.partialCoordY f p ^ 2 *
        MultiIndex.partialDeriv k (fun u ↦ c * deltaProd f (u, y u) m) p.1 -
      ((2 * I.degree - 1 : ℕ) : ℝ) *
        deltaOp f (MultiIndex.partialCoordY f) (Pi.single k 1) p * (c * deltaProd f p m) =
      (∑ q ∈ m.support,
        if 2 ≤ q.1.degree + q.2 then
          (m q : ℝ) * c * deltaProd f p (alphaPlus m k q.1 q.2)
        else 0) -
      (∑ q ∈ m.support, ∑ j : Fin N,
        if 1 ≤ q.1 j ∧ q ≠ (Pi.single j 1 + Pi.single k 1, 0) then
          ((q.1 j * m q : ℕ) : ℝ) * c * deltaProd f p (alphaT m k q.1 q.2 j)
        else 0) -
      (((I.degree - 1 : ℕ) : ℝ) - (m (0, 1) : ℝ) +
        ∑ j : Fin N,
          ((if j = k then 2 else 1 : ℕ) : ℝ) *
            (m (Pi.single j 1 + Pi.single k 1, 0) : ℝ)) *
        c * deltaProd f p (alphaM m k) := by
  let pn : ((I.degree + 1 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
  let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
  exact lemma_contcalpha hI hm k c hf
    ((hf.contDiffAt_implicitFunction pn if₂).differentiableAt pn)
    (hf.implicitFunction_apply_self pn if₂)
    (hf.eventually_apply_implicitFunction pn if₂)

/-! ### 3. Coefficient Recurrence Under Differentiation (Corollary 12) -/

/-- One-step coefficient recurrence operator taking coefficients `c` on `A_I` to coefficients on
`A_{I + e_k}`. -/
noncomputable def coeffRecStep {N : ℕ} (c : PartMult N → ℝ) (k : Fin N) (μ : PartMult N) : ℝ :=
  indcombTermMinus c k μ - indcombTermB c k μ - (indcombTermD1 c k μ + indcombTermD2 c k μ)

/-- Unfolding formula for `coeffRecStep`. -/
theorem coeffRecStep_def {N : ℕ} (c : PartMult N → ℝ) (k : Fin N) (μ : PartMult N) :
    coeffRecStep c k μ =
      indcombTermMinus c k μ - indcombTermB c k μ -
        (indcombTermD1 c k μ + indcombTermD2 c k μ) := by
  rfl

private noncomputable def liftATilde {N : ℕ} (I : MultiIndex N) (m : PartMult N) : PartMult N :=
  m + Finsupp.single (0, 1) (I.degree - 1 - totalParts m)

private lemma liftATilde_eq_symm {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (α : ASet I) :
    liftATilde I α.1 = ((aTildeEquivA I hI).symm α).1 := by
  ext q
  rw [liftATilde, Finsupp.add_apply, aTildeEquivA_symm_apply]
  by_cases hq : q = (0, 1)
  · subst hq
    have h0 : α.1 (0, 1) = 0 := ((isA_iff I α.1).mp α.2).1 (0, 1) (by simp)
    simp [h0]
  · simp [hq]

private lemma aSet_mem_support_ge_two {N : ℕ} {I : MultiIndex N} {m : PartMult N}
    (hm : IsA I m) {q : PartPair N} (hq : q ∈ m.support) : 2 ≤ q.1.degree + q.2 := by
  by_contra hlt
  exact (Finsupp.mem_support_iff.mp hq) (((isA_iff I m).mp hm).1 q (by omega))

private lemma aSet_val_eq_lift {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (α : ASet I)
    {q : PartPair N} (hne : q ≠ (0, 1)) :
    ((aTildeEquivA I hI).symm α).1 q = α.1 q := by
  rw [aTildeEquivA_symm_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma aSet_support_subset_symm {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    (α : ASet I) : α.1.support ⊆ ((aTildeEquivA I hI).symm α).1.support := fun q hq ↦ by
  have h2 := aSet_mem_support_ge_two α.2 hq
  have hne : q ≠ (0, 1) := by intro h; rw [h] at h2; simp at h2
  rw [Finsupp.mem_support_iff, aSet_val_eq_lift hI α hne]
  exact Finsupp.mem_support_iff.mp hq

private lemma erase_zero_one_eq_aTildeEquivA {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    (αt : ATilde I) :
    αt.1.erase (0, 1) = (aTildeEquivA I hI αt).1 := by
  ext q
  rw [aTildeEquivA_apply]
  by_cases hq : q = (0, 1)
  · subst hq; simp
  · rw [Finsupp.erase_ne hq, ite_eq_right_iff.mpr fun h ↦ absurd h hq]

private noncomputable def aSetFinset {N : ℕ} (I : MultiIndex N) : Finset (PartMult N) := by
  classical exact Finset.univ.image (Subtype.val : ASet I → PartMult N)

private lemma mem_aSetFinset {N : ℕ} {I : MultiIndex N} {m : PartMult N} :
    m ∈ aSetFinset I ↔ IsA I m := by
  classical
  simp only [aSetFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨α, h⟩ ↦ h ▸ α.2, fun h ↦ ⟨⟨m, h⟩, rfl⟩⟩

private lemma pairwiseDisjoint_pairImage {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) :
    (s : Set α).PairwiseDisjoint (fun a ↦ (t a).image fun b ↦ (a, b)) := by
  intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨_, _, h2⟩
  exact hne (Prod.mk.inj h2).1.symm

private lemma alphaPlus_step_data {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    {m : PartMult N} (hm : IsA I m) {q : PartPair N} (hq : q ∈ m.support) :
    let μ := (alphaPlus (liftATilde I m) k q.1 q.2).erase (0, 1)
    IsA (I + Pi.single k 1) μ ∧ (q.1 + Pi.single k 1, q.2) ∈ μ.support ∧
      1 ≤ (q.1 + Pi.single k 1 : MultiIndex N) k ∧ 3 ≤ (q.1 + Pi.single k 1).degree + q.2 ∧
      betaMinus μ k (q.1 + Pi.single k 1) q.2 = m ∧
      q.1 + Pi.single k 1 - Pi.single k 1 = q.1 ∧
      m q = μ (q.1 + Pi.single k 1 - Pi.single k 1, q.2) + 1 ∧
      liftATilde (I + Pi.single k 1) μ = alphaPlus (liftATilde I m) k q.1 q.2 := by
  have hIk : 2 ≤ (I + Pi.single k 1).degree := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
  have h2 := aSet_mem_support_ge_two hm hq
  have hne : q ≠ (0, 1) := by intro h; rw [h] at h2; simp at h2
  set α : ASet I := ⟨m, hm⟩
  have hpos : 1 ≤ ((aTildeEquivA I hI).symm α).1 q := by
    rw [aSet_val_eq_lift hI α hne]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
  set αp : ATilde (I + Pi.single k 1) :=
    ⟨alphaPlus ((aTildeEquivA I hI).symm α).1 k q.1 q.2,
      isATilde_alphaPlus ((aTildeEquivA I hI).symm α).2 hI k h2 hpos⟩
  set β : ASet (I + Pi.single k 1) := aTildeEquivA (I + Pi.single k 1) hIk αp
  have hdual := (lemma_dualnot_plus_minus hI k ((aTildeEquivA I hI).symm α) β rfl rfl).mp
    ⟨h2, hpos, by simp [β, αp]⟩
  have her : (alphaPlus (liftATilde I m) k q.1 q.2).erase (0, 1) = β.1 := by
    rw [liftATilde_eq_symm hI α]; exact erase_zero_one_eq_aTildeEquivA hIk αp
  have hsub : q.1 + Pi.single k 1 - Pi.single k 1 = q.1 := by
    ext i; by_cases hik : i = k <;> simp [hik, Pi.single_eq_of_ne]
  have hbm : betaMinus β.1 k (q.1 + Pi.single k 1) q.2 = m := by simpa using hdual.2.2.2
  have hne_p : q ≠ (q.1 + Pi.single k 1, q.2) := fun h ↦ by
    have hk := congrArg (fun r : PartPair N ↦ r.1 k) h; simp at hk
  have hcoeff : m q = β.1 (q.1 + Pi.single k 1 - Pi.single k 1, q.2) + 1 := by
    rw [← hbm, betaMinus_apply, hsub]; simp [hne_p]
  have hlift : liftATilde (I + Pi.single k 1) β.1 = alphaPlus (liftATilde I m) k q.1 q.2 := by
    rw [liftATilde_eq_symm hIk β, liftATilde_eq_symm hI α]; simp [β, αp]
  dsimp only; rw [her]
  exact ⟨β.2, Finsupp.mem_support_iff.mpr (by omega), hdual.1, hdual.2.1, hbm, hsub, hcoeff, hlift⟩

private lemma betaMinus_step_data {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    {μ : PartMult N} (hμ : IsA (I + Pi.single k 1) μ) {r : PartPair N} (hr : r ∈ μ.support)
    (hrk : 1 ≤ r.1 k) (hr3 : 3 ≤ r.1.degree + r.2) :
    let m := betaMinus μ k r.1 r.2
    let q : PartPair N := (r.1 - Pi.single k 1, r.2)
    IsA I m ∧ q ∈ m.support ∧
      (alphaPlus (liftATilde I m) k q.1 q.2).erase (0, 1) = μ ∧
      (q.1 + Pi.single k 1, q.2) = r := by
  have hIk : 2 ≤ (I + Pi.single k 1).degree := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
  have hrpos : 1 ≤ μ r := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr)
  set β : ASet (I + Pi.single k 1) := ⟨μ, hμ⟩
  set α : ASet I := ⟨betaMinus μ k r.1 r.2, isA_betaMinus hμ hrk hr3 hrpos⟩
  let q : PartPair N := (r.1 - Pi.single k 1, r.2)
  have hr1 : r.1 = q.1 + Pi.single k 1 := by
    ext i; by_cases hik : i = k
    · subst hik; simp [q]; omega
    · simp [q, Pi.single_eq_of_ne hik]
  have hdual := (lemma_dualnot_plus_minus hI k ((aTildeEquivA I hI).symm α) β hr1 rfl).mpr
    ⟨hrk, hr3, hrpos, by simp [α, β]⟩
  have hne : q ≠ (0, 1) := fun h ↦ by
    have h1 := hdual.1; rw [(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2] at h1; simp at h1
  have hq_supp : q ∈ α.1.support := by
    rw [Finsupp.mem_support_iff]
    have h1 := hdual.2.1; rw [aSet_val_eq_lift hI α hne] at h1; omega
  have her : (alphaPlus (liftATilde I α.1) k q.1 q.2).erase (0, 1) = μ := by
    rw [liftATilde_eq_symm hI α, hdual.2.2,
      erase_zero_one_eq_aTildeEquivA hIk ((aTildeEquivA (I + Pi.single k 1) hIk).symm β),
      Equiv.apply_symm_apply]
  exact ⟨α.2, hq_supp, her, Prod.ext hr1.symm rfl⟩

private lemma reindex_plus_minus {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    (c : PartMult N → ℝ) (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    let hIk : 2 ≤ (I + Pi.single k 1).degree := by
      rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
    (∑ α : ASet I, ∑ q ∈ ((aTildeEquivA I hI).symm α).1.support,
      if 2 ≤ q.1.degree + q.2 then
        (((aTildeEquivA I hI).symm α).1 q : ℝ) * c α.1 *
          deltaProd f p (alphaPlus ((aTildeEquivA I hI).symm α).1 k q.1 q.2)
      else 0) =
    ∑ β : ASet (I + Pi.single k 1),
      indcombTermMinus c k β.1 * deltaProd f p ((aTildeEquivA (I +
        Pi.single k 1) hIk).symm β).1 := by
  classical
  intro hIk
  let S₁ : Finset (PartMult N × PartPair N) :=
    (aSetFinset I).biUnion fun m ↦ m.support.image fun q ↦ (m, q)
  let S₂ : Finset (PartMult N × PartPair N) :=
    (aSetFinset (I + Pi.single k 1)).biUnion fun μ ↦
      (μ.support.filter fun r ↦ 1 ≤ r.1 k ∧ 3 ≤ r.1.degree + r.2).image fun r ↦ (μ, r)
  have hlhs :
      (∑ α : ASet I, ∑ q ∈ ((aTildeEquivA I hI).symm α).1.support,
        if 2 ≤ q.1.degree + q.2 then
          (((aTildeEquivA I hI).symm α).1 q : ℝ) * c α.1 *
            deltaProd f p (alphaPlus ((aTildeEquivA I hI).symm α).1 k q.1 q.2)
        else 0) =
      ∑ x ∈ S₁, (x.1 x.2 : ℝ) * c x.1 * deltaProd f p (alphaPlus (liftATilde I x.1) k x.2.1 x.2.2)
        := by
    rw [Finset.sum_biUnion (pairwiseDisjoint_pairImage _ _), aSetFinset,
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
      ← Finset.sum_subset (aSet_support_subset_symm hI α)]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      have h2 := aSet_mem_support_ge_two α.2 hq
      have hne : q ≠ (0, 1) := by intro h; rw [h] at h2; simp at h2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, aSet_val_eq_lift hI α hne,
        ← liftATilde_eq_symm hI α]
    · intro q hq hnot
      refine ite_eq_right_iff.mpr fun h2 ↦ ?_
      have hne : q ≠ (0, 1) := by intro h; rw [h] at h2; simp at h2
      rw [Finsupp.mem_support_iff, aSet_val_eq_lift hI α hne] at hq
      exact absurd (Finsupp.mem_support_iff.mpr hq) hnot
  have hrhs :
      (∑ β : ASet (I + Pi.single k 1),
        indcombTermMinus c k β.1 *
          deltaProd f p ((aTildeEquivA (I + Pi.single k 1) hIk).symm β).1) =
      ∑ y ∈ S₂,
        ((y.1 (y.2.1 - Pi.single k 1, y.2.2) + 1 : ℕ) : ℝ) *
          c (betaMinus y.1 k y.2.1 y.2.2) * deltaProd f p (liftATilde (I + Pi.single k 1) y.1) := by
    rw [Finset.sum_biUnion (pairwiseDisjoint_pairImage _ _), aSetFinset,
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2), indcombTermMinus_def,
      Finset.sum_mul, Finset.sum_filter, ← liftATilde_eq_symm hIk β]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hlhs, hrhs]
  refine Finset.sum_nbij'
    (fun x ↦ ((alphaPlus (liftATilde I x.1) k x.2.1 x.2.2).erase (0, 1),
      (x.2.1 + Pi.single k 1, x.2.2)))
    (fun y ↦ (betaMinus y.1 k y.2.1 y.2.2, (y.2.1 - Pi.single k 1, y.2.2)))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨m, hmA, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨q, hq, rfl⟩
    rcases alphaPlus_step_data hI k (mem_aSetFinset.mp hmA) hq with ⟨hμ, hr, hrk, hr3, _⟩
    exact Finset.mem_biUnion.mpr ⟨_, mem_aSetFinset.mpr hμ,
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hr, hrk, hr3⟩, rfl⟩⟩
  · intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨μ, hμB, hy'⟩
    rcases Finset.mem_image.mp hy' with ⟨r, hr, rfl⟩
    rcases Finset.mem_filter.mp hr with ⟨hr_supp, hrk, hr3⟩
    rcases betaMinus_step_data hI k (mem_aSetFinset.mp hμB) hr_supp hrk hr3 with ⟨hm, hq, _⟩
    exact Finset.mem_biUnion.mpr ⟨_, mem_aSetFinset.mpr hm, Finset.mem_image.mpr ⟨_, hq, rfl⟩⟩
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨m, hmA, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨q, hq, rfl⟩
    rcases alphaPlus_step_data hI k (mem_aSetFinset.mp hmA) hq with ⟨_, _, _, _, hbm, hsub, _⟩
    exact Prod.ext hbm (Prod.ext hsub rfl)
  · intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨μ, hμB, hy'⟩
    rcases Finset.mem_image.mp hy' with ⟨r, hr, rfl⟩
    rcases Finset.mem_filter.mp hr with ⟨hr_supp, hrk, hr3⟩
    rcases betaMinus_step_data hI k (mem_aSetFinset.mp hμB) hr_supp hrk hr3 with ⟨_, _, her, hpair⟩
    exact Prod.ext her hpair
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨m, hmA, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨q, hq, rfl⟩
    rcases alphaPlus_step_data hI k (mem_aSetFinset.mp hmA) hq with
      ⟨_, _, _, _, hbm, _, hcoeff, hlift⟩
    dsimp only; rw [hbm, hcoeff, hlift]

private lemma alphaT_step_data {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    {m : PartMult N} (hm : IsA I m) {q : PartPair N} (hq : q ∈ m.support) {j : Fin N}
    (hqj : 1 ≤ q.1 j) (hne_jk : q ≠ (Pi.single j 1 + Pi.single k 1, 0)) :
    let μ := (alphaT (liftATilde I m) k q.1 q.2 j).erase (0, 1)
    IsA (I + Pi.single k 1) μ ∧ (q.1 - Pi.single j 1, q.2 + 1) ∈ μ.support ∧
      1 ≤ μ (Pi.single j 1 + Pi.single k 1, 0) ∧
      (q.1 - Pi.single j 1, q.2 + 1) ≠ (Pi.single k 1, 1) ∧
      betaB μ k (q.1 - Pi.single j 1) (q.2 + 1) j = m ∧
      (q.1 - Pi.single j 1 + Pi.single j 1, q.2 + 1 - 1) = q ∧
      (q.1 - Pi.single j 1 : MultiIndex N) j + 1 = q.1 j ∧
      m q = μ (q.1 - Pi.single j 1 + Pi.single j 1, q.2 + 1 - 1) + 1 ∧
      liftATilde (I + Pi.single k 1) μ = alphaT (liftATilde I m) k q.1 q.2 j := by
  have hIk : 2 ≤ (I + Pi.single k 1).degree := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
  have hne01 : q ≠ (0, 1) := fun h ↦ by
    have := congrArg (fun r : PartPair N ↦ r.1 j) h; simp at this; omega
  set α : ASet I := ⟨m, hm⟩
  have hpos : 1 ≤ ((aTildeEquivA I hI).symm α).1 q := by
    rw [aSet_val_eq_lift hI α hne01]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq)
  set αt : ATilde (I + Pi.single k 1) :=
    ⟨alphaT ((aTildeEquivA I hI).symm α).1 k q.1 q.2 j,
      isATilde_alphaT ((aTildeEquivA I hI).symm α).2 hI k hqj hpos⟩
  set β : ASet (I + Pi.single k 1) := aTildeEquivA (I + Pi.single k 1) hIk αt
  have hdual := (lemma_dualnot_t_b hI k ((aTildeEquivA I hI).symm α) β hqj rfl rfl).mp
    ⟨hpos, hne_jk, by simp [β, αt]⟩
  have her : (alphaT (liftATilde I m) k q.1 q.2 j).erase (0, 1) = β.1 := by
    rw [liftATilde_eq_symm hI α]; exact erase_zero_one_eq_aTildeEquivA hIk αt
  have hbb : betaB β.1 k (q.1 - Pi.single j 1) (q.2 + 1) j = m := by simpa using hdual.2.2.2.2
  have hsub_add : q.1 - Pi.single j 1 + Pi.single j 1 = q.1 := by
    ext i; by_cases hij : i = j
    · subst hij; simp; omega
    · simp [Pi.single_eq_of_ne hij]
  have hne_p : q ≠ (q.1 - Pi.single j 1, q.2 + 1) := fun h ↦ by
    have := congrArg Prod.snd h; omega
  have hcoeff : m q = β.1 (q.1 - Pi.single j 1 + Pi.single j 1, q.2 + 1 - 1) + 1 := by
    rw [← hbb, betaB_apply, hsub_add, Nat.add_sub_cancel]; simp [hne_p, hne_jk]
  have hlift : liftATilde (I + Pi.single k 1) β.1 = alphaT (liftATilde I m) k q.1 q.2 j := by
    rw [liftATilde_eq_symm hIk β, liftATilde_eq_symm hI α]; simp [β, αt]
  dsimp only; rw [her]
  exact ⟨β.2, Finsupp.mem_support_iff.mpr (by omega), hdual.1, hdual.2.2.1, hbb,
    Prod.ext hsub_add (Nat.add_sub_cancel q.2 1), by simp; omega, hcoeff, hlift⟩

private lemma betaB_step_data {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    {μ : PartMult N} (hμ : IsA (I + Pi.single k 1) μ) {r : PartPair N} (hr : r ∈ μ.support)
    {j : Fin N} (hjk : 1 ≤ μ (Pi.single j 1 + Pi.single k 1, 0)) (hr2pos : 1 ≤ r.2)
    (hne_k1 : r ≠ (Pi.single k 1, 1)) :
    let m := betaB μ k r.1 r.2 j
    let q : PartPair N := (r.1 + Pi.single j 1, r.2 - 1)
    IsA I m ∧ q ∈ m.support ∧ 1 ≤ q.1 j ∧ q ≠ (Pi.single j 1 + Pi.single k 1, 0) ∧
      (alphaT (liftATilde I m) k q.1 q.2 j).erase (0, 1) = μ ∧
      (q.1 - Pi.single j 1, q.2 + 1) = r := by
  have hIk : 2 ≤ (I + Pi.single k 1).degree := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
  have hrpos : 1 ≤ μ r := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr)
  set β : ASet (I + Pi.single k 1) := ⟨μ, hμ⟩
  set α : ASet I := ⟨betaB μ k r.1 r.2 j, isA_betaB hμ hjk hr2pos hrpos⟩
  let q : PartPair N := (r.1 + Pi.single j 1, r.2 - 1)
  have hqj : 1 ≤ q.1 j := by simp [q]
  have hr1 : r.1 = q.1 - Pi.single j 1 := by
    ext i; by_cases hij : i = j <;> simp [q, hij, Pi.single_eq_of_ne]
  have hr2 : r.2 = q.2 + 1 := by dsimp only [q]; omega
  have hdual := (lemma_dualnot_t_b hI k ((aTildeEquivA I hI).symm α) β hqj hr1 hr2).mpr
    ⟨hjk, aSet_mem_support_ge_two hμ hr, hne_k1, hrpos, by simp [α, β]⟩
  have hne01 : q ≠ (0, 1) := fun h ↦ by
    have := congrArg (fun r : PartPair N ↦ r.1 j) h; simp [q] at this
  have hq_supp : q ∈ α.1.support := by
    rw [Finsupp.mem_support_iff]
    have h1 := hdual.1; rw [aSet_val_eq_lift hI α hne01] at h1; omega
  have her : (alphaT (liftATilde I α.1) k q.1 q.2 j).erase (0, 1) = μ := by
    rw [liftATilde_eq_symm hI α, hdual.2.2,
      erase_zero_one_eq_aTildeEquivA hIk ((aTildeEquivA (I + Pi.single k 1) hIk).symm β),
      Equiv.apply_symm_apply]
  exact ⟨α.2, hq_supp, hqj, hdual.2.1, her, Prod.ext hr1.symm hr2.symm⟩

private lemma reindex_t_b {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    (c : PartMult N → ℝ) (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    let hIk : 2 ≤ (I + Pi.single k 1).degree := by
      rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
    (∑ α : ASet I, ∑ q ∈ ((aTildeEquivA I hI).symm α).1.support, ∑ j : Fin N,
      if 1 ≤ q.1 j ∧ q ≠ (Pi.single j 1 + Pi.single k 1, 0) then
        ((q.1 j * ((aTildeEquivA I hI).symm α).1 q : ℕ) : ℝ) * c α.1 *
          deltaProd f p (alphaT ((aTildeEquivA I hI).symm α).1 k q.1 q.2 j)
      else 0) =
    ∑ β : ASet (I + Pi.single k 1),
      indcombTermB c k β.1 * deltaProd f p ((aTildeEquivA (I + Pi.single k 1) hIk).symm β).1 := by
  classical
  intro hIk
  let S₁ : Finset (PartMult N × PartPair N × Fin N) :=
    ((aSetFinset I).biUnion fun m ↦ (m.support ×ˢ Finset.univ).image fun qj ↦ (m, qj)).filter
      fun x ↦ 1 ≤ x.2.1.1 x.2.2 ∧ x.2.1 ≠ (Pi.single x.2.2 1 + Pi.single k 1, 0)
  let S₂ : Finset (PartMult N × PartPair N × Fin N) :=
    ((aSetFinset (I + Pi.single k 1)).biUnion fun μ ↦
      (μ.support ×ˢ Finset.univ).image fun rj ↦ (μ, rj)).filter
      fun y ↦ 1 ≤ y.1 (Pi.single y.2.2 1 + Pi.single k 1, 0) ∧
        1 ≤ y.2.1.2 ∧ y.2.1 ≠ (Pi.single k 1, 1)
  have hlhs :
      (∑ α : ASet I, ∑ q ∈ ((aTildeEquivA I hI).symm α).1.support, ∑ j : Fin N,
        if 1 ≤ q.1 j ∧ q ≠ (Pi.single j 1 + Pi.single k 1, 0) then
          ((q.1 j * ((aTildeEquivA I hI).symm α).1 q : ℕ) : ℝ) * c α.1 *
            deltaProd f p (alphaT ((aTildeEquivA I hI).symm α).1 k q.1 q.2 j)
        else 0) =
      ∑ x ∈ S₁, ((x.2.1.1 x.2.2 * x.1 x.2.1 : ℕ) : ℝ) * c x.1 *
        deltaProd f p (alphaT (liftATilde I x.1) k x.2.1.1 x.2.1.2 x.2.2) := by
    rw [Finset.sum_filter, Finset.sum_biUnion (pairwiseDisjoint_pairImage _ _), aSetFinset,
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2), Finset.sum_product,
      ← Finset.sum_subset (aSet_support_subset_symm hI α)]
    · refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have h2 := aSet_mem_support_ge_two α.2 hq
      have hne : q ≠ (0, 1) := by intro h; rw [h] at h2; simp at h2
      rw [aSet_val_eq_lift hI α hne, ← liftATilde_eq_symm hI α]
    · intro q hq hnot
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hcond ↦ ?_
      have hne : q ≠ (0, 1) := fun h ↦ by
        have := congrArg (fun r : PartPair N ↦ r.1 j) h; simp at this; omega
      rw [Finsupp.mem_support_iff, aSet_val_eq_lift hI α hne] at hq
      exact absurd (Finsupp.mem_support_iff.mpr hq) hnot
  have hrhs :
      (∑ β : ASet (I + Pi.single k 1),
        indcombTermB c k β.1 *
          deltaProd f p ((aTildeEquivA (I + Pi.single k 1) hIk).symm β).1) =
      ∑ y ∈ S₂,
        (((y.2.1.1 y.2.2 + 1) * (y.1 (y.2.1.1 + Pi.single y.2.2 1, y.2.1.2 - 1) + 1) : ℕ) : ℝ) *
          c (betaB y.1 k y.2.1.1 y.2.1.2 y.2.2) *
          deltaProd f p (liftATilde (I + Pi.single k 1) y.1) := by
    rw [Finset.sum_filter, Finset.sum_biUnion (pairwiseDisjoint_pairImage _ _), aSetFinset,
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2), Finset.sum_product,
      indcombTermB_def, Finset.sum_mul, ← liftATilde_eq_symm hIk β]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hlhs, hrhs]
  refine Finset.sum_nbij'
    (fun x ↦ ((alphaT (liftATilde I x.1) k x.2.1.1 x.2.1.2 x.2.2).erase (0, 1),
      ((x.2.1.1 - Pi.single x.2.2 1, x.2.1.2 + 1), x.2.2)))
    (fun y ↦ (betaB y.1 k y.2.1.1 y.2.1.2 y.2.2,
      ((y.2.1.1 + Pi.single y.2.2 1, y.2.1.2 - 1), y.2.2)))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx0, hqj, hne_jk⟩
    rcases Finset.mem_biUnion.mp hx0 with ⟨m, hmA, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨⟨q, j⟩, hqj_mem, rfl⟩
    dsimp only at hqj hne_jk
    rcases alphaT_step_data hI k (mem_aSetFinset.mp hmA) (Finset.mem_product.mp hqj_mem).1
      hqj hne_jk with ⟨hμ, hr, hjk, hne_k1, _⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨_, mem_aSetFinset.mpr hμ, Finset.mem_image.mpr
        ⟨_, Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩⟩, hjk, Nat.succ_pos _, hne_k1⟩
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hy0, hjk, hr2pos, hne_k1⟩
    rcases Finset.mem_biUnion.mp hy0 with ⟨μ, hμB, hy'⟩
    rcases Finset.mem_image.mp hy' with ⟨⟨r, j⟩, hrj_mem, rfl⟩
    dsimp only at hjk hr2pos hne_k1
    rcases betaB_step_data hI k (mem_aSetFinset.mp hμB) (Finset.mem_product.mp hrj_mem).1
      hjk hr2pos hne_k1 with ⟨hm, hq, hqj, hne_jk, _⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨_, mem_aSetFinset.mpr hm, Finset.mem_image.mpr
        ⟨_, Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩, rfl⟩⟩, hqj, hne_jk⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx0, hqj, hne_jk⟩
    rcases Finset.mem_biUnion.mp hx0 with ⟨m, hmA, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨⟨q, j⟩, hqj_mem, rfl⟩
    dsimp only at hqj hne_jk
    rcases alphaT_step_data hI k (mem_aSetFinset.mp hmA) (Finset.mem_product.mp hqj_mem).1
      hqj hne_jk with ⟨_, _, _, _, hbb, hpair, _⟩
    exact Prod.ext hbb (Prod.ext hpair rfl)
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hy0, hjk, hr2pos, hne_k1⟩
    rcases Finset.mem_biUnion.mp hy0 with ⟨μ, hμB, hy'⟩
    rcases Finset.mem_image.mp hy' with ⟨⟨r, j⟩, hrj_mem, rfl⟩
    dsimp only at hjk hr2pos hne_k1
    rcases betaB_step_data hI k (mem_aSetFinset.mp hμB) (Finset.mem_product.mp hrj_mem).1
      hjk hr2pos hne_k1 with ⟨_, _, _, _, her, hpair⟩
    exact Prod.ext her (Prod.ext hpair rfl)
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx0, hqj, hne_jk⟩
    rcases Finset.mem_biUnion.mp hx0 with ⟨m, hmA, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨⟨q, j⟩, hqj_mem, rfl⟩
    dsimp only at hqj hne_jk
    rcases alphaT_step_data hI k (mem_aSetFinset.mp hmA) (Finset.mem_product.mp hqj_mem).1
      hqj hne_jk with ⟨_, _, _, _, hbb, _, hqj_eq, hcoeff, hlift⟩
    dsimp only; rw [hbb, hqj_eq, hcoeff, hlift]

private lemma reindex_m_d {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    (c : PartMult N → ℝ) (f : (Fin N → ℝ) × ℝ → ℝ) (p : (Fin N → ℝ) × ℝ) :
    let hIk : 2 ≤ (I + Pi.single k 1).degree := by
      rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
    (∑ α : ASet I,
      (((I.degree - 1 : ℕ) : ℝ) - (((aTildeEquivA I hI).symm α).1 (0, 1) : ℝ) +
        ∑ j : Fin N,
          ((if j = k then 2 else 1 : ℕ) : ℝ) *
            (((aTildeEquivA I hI).symm α).1 (Pi.single j 1 + Pi.single k 1, 0) : ℝ)) *
        c α.1 * deltaProd f p (alphaM ((aTildeEquivA I hI).symm α).1 k)) =
    ∑ β : ASet (I + Pi.single k 1),
      (indcombTermD1 c k β.1 + indcombTermD2 c k β.1) *
        deltaProd f p ((aTildeEquivA (I + Pi.single k 1) hIk).symm β).1 := by
  classical
  intro hIk
  let eI := aTildeEquivA I hI
  let eIk := aTildeEquivA (I + Pi.single k 1) hIk
  have hrhs :
      (∑ β : ASet (I + Pi.single k 1),
        (indcombTermD1 c k β.1 + indcombTermD2 c k β.1) * deltaProd f p (eIk.symm β).1) =
      ∑ β ∈ (Finset.univ : Finset (ASet (I + Pi.single k 1))).filter
          (fun β ↦ 1 ≤ β.1 (Pi.single k 1, 1)),
        ((totalYOrder β.1 : ℝ) +
          ∑ j : Fin N, ((if j = k then 2 else 1 : ℕ) : ℝ) *
            (β.1 (Pi.single j 1 + Pi.single k 1, 0) : ℝ)) *
          c (betaD β.1 k) * deltaProd f p (eIk.symm β).1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [indcombTermD1_def, indcombTermD2_def]; split_ifs <;> ring
  rw [hrhs]
  refine Finset.sum_bij
    (fun α _ ↦ eIk ⟨alphaM (eI.symm α).1 k, isATilde_alphaM (eI.symm α).2 hI k⟩) ?_ ?_ ?_ ?_
  · intro α _
    set β := eIk ⟨alphaM (eI.symm α).1 k, isATilde_alphaM (eI.symm α).2 hI k⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((lemma_dualnot_m_d hI k (eI.symm α) β).mp (by simp [β, eIk])).1⟩
  · intro α₁ _ α₂ _ heq
    set β₁ := eIk ⟨alphaM (eI.symm α₁).1 k, isATilde_alphaM (eI.symm α₁).2 hI k⟩
    set β₂ := eIk ⟨alphaM (eI.symm α₂).1 k, isATilde_alphaM (eI.symm α₂).2 hI k⟩
    have h1 : betaD β₁.1 k = α₁.1 := by
      simpa [eI] using ((lemma_dualnot_m_d hI k (eI.symm α₁) β₁).mp (by simp [β₁, eIk])).2
    have h2 : betaD β₂.1 k = α₂.1 := by
      simpa [eI] using ((lemma_dualnot_m_d hI k (eI.symm α₂) β₂).mp (by simp [β₂, eIk])).2
    exact Subtype.ext (by rw [← h1, ← h2, heq])
  · intro β hβ
    have hpos : 1 ≤ β.1 (Pi.single k 1, 1) := (Finset.mem_filter.mp hβ).2
    let α : ASet I := ⟨betaD β.1 k, isA_betaD β.2 hpos⟩
    have hdual := (lemma_dualnot_m_d hI k (eI.symm α) β).mpr ⟨hpos, by simp [α, eI]⟩
    exact ⟨α, Finset.mem_univ _, eIk.symm.injective (Subtype.ext (by simpa [eIk] using hdual))⟩
  · intro α _
    set β := eIk ⟨alphaM (eI.symm α).1 k, isATilde_alphaM (eI.symm α).2 hI k⟩
    have hdual := (lemma_dualnot_m_d hI k (eI.symm α) β).mp (by simp [β, eIk])
    have hbd : betaD β.1 k = α.1 := by simpa [eI] using hdual.2
    have htp : totalParts α.1 = totalYOrder β.1 := by
      have h1 := totalParts_betaD k hdual.1; rw [hbd] at h1
      have h2 := ((isA_iff _ _).mp β.2).2.2; omega
    have h01_sub :
        ((I.degree - 1 : ℕ) : ℝ) - ((eI.symm α).1 (0, 1) : ℝ) = (totalYOrder β.1 : ℝ) := by
      rw [aTildeEquivA_symm_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Nat.cast_sub (lemma_AItilde_totalParts_le hI α.2).1, ← htp]; ring
    have hjk_eq : ∀ j : Fin N,
        (eI.symm α).1 (Pi.single j 1 + Pi.single k 1, 0) =
          β.1 (Pi.single j 1 + Pi.single k 1, 0) := fun j ↦ by
      rw [aTildeEquivA_symm_apply,
        ite_eq_right_iff.mpr fun h ↦ (Nat.zero_ne_one (congrArg Prod.snd h)).elim, ← hbd,
        betaD_apply, ite_eq_right_iff.mpr fun h ↦ (Nat.zero_ne_one (congrArg Prod.snd h)).elim,
        Nat.sub_zero]
    rw [h01_sub, hbd, show (eIk.symm β).1 = alphaM (eI.symm α).1 k by simp [β, eIk]]
    congr 2; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hjk_eq j]

/-- Action of `f_y^2 ∂_k - (2|I| - 1) Δ_k f_y` on an arbitrary `A_I`-indexed linear combination of
building-block products produces the `A_{I + e_k}`-indexed combination with coefficients
`coeffRecStep c k`. -/
theorem cor_contcbeta_step {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    (c : PartMult N → ℝ)
    {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) f p)
    (hy : DifferentiableAt ℝ y p.1) (hy_at : y p.1 = p.2)
    (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p) :
    MultiIndex.partialCoordY f p ^ 2 *
        MultiIndex.partialDeriv k
          (fun u ↦ ∑ α : ASet I, c α.1 * deltaProd f (u, y u) ((aTildeEquivA I hI).symm α).1) p.1 -
      ((2 * I.degree - 1 : ℕ) : ℝ) *
        deltaOp f (MultiIndex.partialCoordY f) (Pi.single k 1) p *
        (∑ α : ASet I, c α.1 * deltaProd f p ((aTildeEquivA I hI).symm α).1) =
      ∑ β : ASet (I + Pi.single k 1),
        coeffRecStep c k β.1 *
          deltaProd f p
            ((aTildeEquivA (I + Pi.single k 1)
              (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega)).symm β).1 := by
  have hdiff : ∀ α ∈ (Finset.univ : Finset (ASet I)),
      DifferentiableAt ℝ (fun u ↦ c α.1 * deltaProd f (u, y u) ((aTildeEquivA I hI).symm α).1)
        p.1 := fun α _ ↦
    (differentiableAt_comp_section_aux
      ((contDiffAt_deltaProd hI ((aTildeEquivA I hI).symm α).2 (k := 1) hf).differentiableAt
        one_ne_zero) hy hy_at).const_mul (c α.1)
  rw [partialDeriv_finset_sum Finset.univ hdiff, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun α _ ↦
      lemma_contcalpha hI ((aTildeEquivA I hI).symm α).2 k (c α.1) hf hy hy_at hf_eq,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    reindex_plus_minus hI k c f p, reindex_t_b hI k c f p, reindex_m_d hI k c f p,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [coeffRecStep_def]; ring

/-- Denominator-free step from `f_y^(2|I|-1) y_I` to `f_y^(2|I|+1) y_{I + e_k}` expressing the
latter with coefficients `coeffRecStep c k`. -/
theorem cor_contcbeta_denfree {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    (c : PartMult N → ℝ)
    {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) f p)
    (hy : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hform : ∀ᶠ u in 𝓝 p.1,
      MultiIndex.partialCoordY f (u, y u) ^ (2 * I.degree - 1) *
          MultiIndex.iterPartialDeriv I y u =
        ∑ α : ASet I, c α.1 * deltaProd f (u, y u) ((aTildeEquivA I hI).symm α).1) :
    MultiIndex.partialCoordY f p ^ (2 * I.degree + 1) *
        MultiIndex.iterPartialDeriv (I + Pi.single k 1) y p.1 =
      ∑ β : ASet (I + Pi.single k 1),
        coeffRecStep c k β.1 *
          deltaProd f p
            ((aTildeEquivA (I + Pi.single k 1)
              (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega)).symm β).1 := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hden := lemma_denfree_deltaOp (by omega : 1 ≤ I.degree) (hf.of_le (by norm_cast; omega))
    hy hy_at hf_eq k
  have hform_at :
      MultiIndex.partialCoordY f p ^ (2 * I.degree - 1) * MultiIndex.iterPartialDeriv I y p.1 =
        ∑ α : ASet I, c α.1 * deltaProd f p ((aTildeEquivA I hI).symm α).1 := by
    simpa [hp] using hform.self_of_nhds
  rw [partialDeriv_congr_of_eventuallyEq hform, hform_at] at hden
  rw [hden]
  exact cor_contcbeta_step hI k c hf (hy.differentiableAt (by norm_cast)) hy_at hf_eq

private lemma denfree_of_wden_at {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    (c : PartMult N → ℝ) (f : (Fin N → ℝ) × ℝ → ℝ) (q : (Fin N → ℝ) × ℝ)
    (hfy : MultiIndex.partialCoordY f q ≠ 0) :
    MultiIndex.partialCoordY f q ^ (2 * I.degree - 1) *
        (∑ α : ASet I,
          c α.1 * deltaProd f q α.1 /
            MultiIndex.partialCoordY f q ^ (I.degree + totalParts α.1)) =
      ∑ α : ASet I, c α.1 * deltaProd f q ((aTildeEquivA I hI).symm α).1 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hle : totalParts α.1 ≤ I.degree - 1 := (lemma_AItilde_totalParts_le hI α.2).1
  have hexp : (I.degree + totalParts α.1) + (I.degree - 1 - totalParts α.1) = 2 * I.degree - 1 := by
    omega
  rw [deltaProd_aTildeEquivA_symm hI α f q, ← hexp, pow_add]
  have hne : MultiIndex.partialCoordY f q ^ (I.degree + totalParts α.1) ≠ 0 := pow_ne_zero _ hfy
  field_simp [hne]

private lemma wden_of_denfree_at {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    (c : PartMult N → ℝ) (f : (Fin N → ℝ) × ℝ → ℝ) (q : (Fin N → ℝ) × ℝ)
    (hfy : MultiIndex.partialCoordY f q ≠ 0) :
    (∑ α : ASet I, c α.1 * deltaProd f q ((aTildeEquivA I hI).symm α).1) /
        MultiIndex.partialCoordY f q ^ (2 * I.degree - 1) =
      ∑ α : ASet I,
        c α.1 * deltaProd f q α.1 /
          MultiIndex.partialCoordY f q ^ (I.degree + totalParts α.1) := by
  rw [div_eq_iff (pow_ne_zero _ hfy), mul_comm]
  exact (denfree_of_wden_at hI c f q hfy).symm

/-- Reduced-denominator step from `y_I` to `y_{I + e_k}` when `f_y(p) ≠ 0`, expressing the
coefficients of `y_{I + e_k}` via `coeffRecStep c k`. -/
theorem cor_contcbeta {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    (c : PartMult N → ℝ)
    {f : (Fin N → ℝ) × ℝ → ℝ} {y : (Fin N → ℝ) → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) f p)
    (hy : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) y p.1)
    (hy_at : y p.1 = p.2) (hf_eq : ∀ᶠ x in 𝓝 p.1, f (x, y x) = f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0)
    (hform : ∀ᶠ u in 𝓝 p.1,
      MultiIndex.iterPartialDeriv I y u =
        ∑ α : ASet I,
          c α.1 * deltaProd f (u, y u) α.1 /
            MultiIndex.partialCoordY f (u, y u) ^ (I.degree + totalParts α.1)) :
    MultiIndex.iterPartialDeriv (I + Pi.single k 1) y p.1 =
      ∑ β : ASet (I + Pi.single k 1),
        coeffRecStep c k β.1 * deltaProd f p β.1 /
          MultiIndex.partialCoordY f p ^ ((I + Pi.single k 1).degree + totalParts β.1) := by
  have hp : (p.1, y p.1) = p := Prod.ext rfl hy_at
  have hpair : ContinuousAt (fun u ↦ (u, y u)) p.1 := continuousAt_id.prodMk hy.continuousAt
  have hcont_fy : ContinuousAt (MultiIndex.partialCoordY f) (p.1, y p.1) :=
    hp.symm ▸ (contDiffAt_partialCoordY hf (m := 0) (by norm_cast; omega)).continuousAt
  have hfy_ev : ∀ᶠ u in 𝓝 p.1, MultiIndex.partialCoordY f (u, y u) ≠ 0 :=
    (ContinuousAt.comp (g := MultiIndex.partialCoordY f) (f := fun u ↦ (u, y u))
      hcont_fy hpair).eventually_ne (hp.symm ▸ hfy)
  have hden_ev : ∀ᶠ u in 𝓝 p.1,
      MultiIndex.partialCoordY f (u, y u) ^ (2 * I.degree - 1) *
          MultiIndex.iterPartialDeriv I y u =
        ∑ α : ASet I, c α.1 * deltaProd f (u, y u) ((aTildeEquivA I hI).symm α).1 := by
    filter_upwards [hform, hfy_ev] with u hu hne
    rw [hu, denfree_of_wden_at hI c f (u, y u) hne]
  have hstep := cor_contcbeta_denfree hI k c hf hy hy_at hf_eq hden_ev
  have hIk : 2 ≤ (I + Pi.single k 1).degree := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
  have hexp : 2 * (I + Pi.single k 1).degree - 1 = 2 * I.degree + 1 := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
  rw [← wden_of_denfree_at hIk (coeffRecStep c k) f p hfy, hexp, ← hstep]
  have hne : MultiIndex.partialCoordY f p ^ (2 * I.degree + 1) ≠ 0 := pow_ne_zero _ hfy
  field_simp [hne]

/-- Reduced-denominator coefficient step specialized to `ContDiffAt.implicitFunction`. -/
theorem cor_contcbeta_implicitFunction {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    (c : PartMult N → ℝ) {f : (Fin N → ℝ) × ℝ → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hf : ContDiffAt ℝ ((I.degree + 1 : ℕ) : ℕ∞ω) f p)
    (hfy : MultiIndex.partialCoordY f p ≠ 0) :
    let pn : ((I.degree + 1 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
    let if₂ := ContDiffAt.isInvertible_comp_inr_of_partialCoordY_ne_zero hfy
    let y := hf.implicitFunction pn if₂
    (∀ᶠ u in 𝓝 p.1,
      MultiIndex.iterPartialDeriv I y u =
        ∑ α : ASet I,
          c α.1 * deltaProd f (u, y u) α.1 /
            MultiIndex.partialCoordY f (u, y u) ^ (I.degree + totalParts α.1)) →
    MultiIndex.iterPartialDeriv (I + Pi.single k 1) y p.1 =
      ∑ β : ASet (I + Pi.single k 1),
        coeffRecStep c k β.1 * deltaProd f p β.1 /
          MultiIndex.partialCoordY f p ^ ((I + Pi.single k 1).degree + totalParts β.1) := by
  intro pn if₂ y hform
  exact cor_contcbeta hI k c hf (hf.contDiffAt_implicitFunction pn if₂)
    (hf.implicitFunction_apply_self pn if₂)
    (hf.eventually_apply_implicitFunction pn if₂) hfy hform

end

end Papers.arxiv_2212_10172
