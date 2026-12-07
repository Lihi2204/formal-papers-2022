module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v5),
   https://arxiv.org/abs/2202.09805, DOI: https://doi.org/10.1145/3476446.3536186. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09805.Basic

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Laurent–Tree Decomposition and Partial Fractions for Rational Functions

Formalization of the canonical direct-sum decomposition `K(x) ≃ K[x, x⁻¹] ⊕ K(x)_T` into Laurent
polynomials and tree-supported proper rational functions (`IsTreeRatFunc`), its `σ`-stability under
the Mahler operator `σ(f(x)) = f(x^p)` (`lem:rational-decomposition`), and the partial fraction
decomposition of `treePart f` over an algebraically closed field `K`.

## Main declarations

* `IsTreeRatFunc`: predicate characterizing rational functions `f = a / b` with `b(0) ≠ 0` and
  either `f = 0` or `deg(a) < deg(b)`.
* `laurentPart`: the `K`-linear projection `RatFunc K →ₗ[K] LaurentPolynomial K` (`f_L`).
* `treePart`: the `K`-linear projection `RatFunc K →ₗ[K] RatFunc K` (`f_T`).
* `laurentToRatFunc_laurentPart_add_treePart`, `isTreeRatFunc_treePart`,
  `eq_laurentPart_and_treePart_of_add_eq`: existence and uniqueness of `f = f_L + f_T`.
* `laurentPart_mahlerOp`, `treePart_mahlerOp`, `mahlerDelta_eq_iff_laurent_and_tree`,
  `isMahlerSummable_iff_laurent_and_tree`: `σ`-stability and Mahler summability splitting.
* `poleSet`, `poleOrder`, `pfCoeff`: nonzero poles, pole multiplicities, and partial fraction
  coefficients of `treePart f` over an algebraically closed field `K`.
* `eq_sum_pfCoeff`, `pfCoeff_unique`, `pfCoeff_add`, `pfCoeff_smul`, `mem_poleSet_mahlerOp_iff`,
  `poleOrder_mahlerOp`: partial fraction representation, uniqueness, linearity, and pole shift.

## Source correspondence

* Equation `eq:f-decomposition` (`arXiv:2202.09805v5`, Section 2): `IsTreeRatFunc`, `laurentPart`,
  `treePart`, `laurentToRatFunc_laurentPart_add_treePart`, `eq_laurentPart_and_treePart_of_add_eq`.
* Lemma `lem:rational-decomposition` (`arXiv:2202.09805v5`, Section 2): `laurentPart_mahlerOp`,
  `treePart_mahlerOp`, `mahlerDelta_eq_iff_laurent_and_tree`,
  `isMahlerSummable_iff_laurent_and_tree`.
* Partial fraction decomposition (`arXiv:2202.09805v5`, Sections 2.3–5): `poleSet`, `poleOrder`,
  `pfCoeff`, `eq_sum_pfCoeff`, `pfCoeff_unique`.
-/

public section

namespace Papers.arxiv_2202_09805

open Polynomial RatFunc LaurentPolynomial

section LaurentTreeDecomposition

variable {K : Type*} [Field K]

/-- A rational function `f ∈ K(x)` lies in the tree subspace `K(x)_T` if either `f = 0`, or else
its reduced numerator and denominator satisfy `deg(f.num) < deg(f.denom)` and `f.denom(0) ≠ 0`. -/
def IsTreeRatFunc (f : RatFunc K) : Prop :=
  f = 0 ∨ (f.num.natDegree < f.denom.natDegree ∧ f.denom.eval 0 ≠ 0)

@[simp]
lemma isTreeRatFunc_zero : IsTreeRatFunc (0 : RatFunc K) :=
  Or.inl rfl

/-- Any element of `K(x)_T` has denominator nonvanishing at `0`. -/
lemma IsTreeRatFunc.denom_eval_zero_ne_zero {f : RatFunc K} (hf : IsTreeRatFunc f) :
    f.denom.eval 0 ≠ 0 := by
  rcases hf with rfl | ⟨_, h0⟩
  · simp
  · exact h0

/-- A polynomial over a field is coprime to `X` if and only if its constant term `q(0)` is
nonzero. -/
lemma isCoprime_X_iff_eval_zero_ne_zero {q : K[X]} :
    IsCoprime (Polynomial.X : K[X]) q ↔ q.eval 0 ≠ 0 := by
  rw [(Polynomial.irreducible_X (R := K)).coprime_iff_not_dvd, Polynomial.X_dvd_iff,
    ← Polynomial.coeff_zero_eq_eval_zero]

/-- Any element of `K(x)_T` has denominator coprime to `X`. -/
lemma IsTreeRatFunc.isCoprime_X_denom {f : RatFunc K} (hf : IsTreeRatFunc f) :
    IsCoprime (Polynomial.X : K[X]) f.denom :=
  isCoprime_X_iff_eval_zero_ne_zero.mpr hf.denom_eval_zero_ne_zero

/-- Any fraction `a / b` with `b ≠ 0`, `b(0) ≠ 0`, and `a = 0 ∨ deg(a) < deg(b)` belongs to
`K(x)_T`. -/
lemma isTreeRatFunc_of_eq_div {f : RatFunc K} (a b : K[X]) (hb : b ≠ 0) (hb0 : b.eval 0 ≠ 0)
    (hdeg : a = 0 ∨ a.natDegree < b.natDegree)
    (hf : f = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) :
    IsTreeRatFunc f := by
  rcases hdeg with rfl | hdeg
  · left
    simp [hf]
  · by_cases ha : a = 0
    · left
      simp [hf, ha]
    · right
      have hfne : f ≠ 0 := by
        rw [hf]
        exact div_ne_zero (RatFunc.algebraMap_ne_zero ha) (RatFunc.algebraMap_ne_zero hb)
      have hnum_ne : f.num ≠ 0 := RatFunc.num_ne_zero hfne
      have hden_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
      have hdvd_num : f.num ∣ a := by
        rw [hf]
        exact RatFunc.num_div_dvd a hb
      have hdvd_den : f.denom ∣ b := by
        rw [hf]
        exact RatFunc.denom_div_dvd a b
      have hmul : f.num * b = a * f.denom :=
        (RatFunc.num_mul_eq_mul_denom_iff hb).mpr hf
      have hdeg_eq : f.num.natDegree + b.natDegree = a.natDegree + f.denom.natDegree := by
        rw [← Polynomial.natDegree_mul hnum_ne hb, hmul, Polynomial.natDegree_mul ha hden_ne]
      have hnum_le : f.num.natDegree ≤ a.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd_num ha
      refine ⟨by omega, fun h0 ↦ hb0 ?_⟩
      exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_den h0

/-- `K(x)_T` is closed under scalar multiplication. -/
lemma IsTreeRatFunc.smul (c : K) {f : RatFunc K} (hf : IsTreeRatFunc f) :
    IsTreeRatFunc (c • f) := by
  rcases hf with rfl | ⟨hdeg, h0⟩
  · simp
  · by_cases hc : c = 0
    · simp [hc]
    · refine isTreeRatFunc_of_eq_div (Polynomial.C c * f.num) f.denom
        (RatFunc.denom_ne_zero f) h0 ?_ ?_
      · right
        rw [Polynomial.natDegree_C_mul hc]
        exact hdeg
      · conv_lhs =>
          rw [RatFunc.smul_eq_C_mul, ← RatFunc.num_div_denom f, ← RatFunc.algebraMap_C,
            ← mul_div_assoc, ← map_mul]

/-- `K(x)_T` is closed under addition. -/
lemma IsTreeRatFunc.add {f g : RatFunc K} (hf : IsTreeRatFunc f) (hg : IsTreeRatFunc g) :
    IsTreeRatFunc (f + g) := by
  rcases hf with rfl | ⟨hfdeg, hf0⟩
  · simpa using hg
  · rcases hg with rfl | ⟨hgdeg, hg0⟩
    · simpa [IsTreeRatFunc] using Or.inr ⟨hfdeg, hf0⟩
    · have hb : f.denom * g.denom ≠ 0 :=
        mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)
      have hb0 : (f.denom * g.denom).eval 0 ≠ 0 := by
        rw [Polynomial.eval_mul]
        exact mul_ne_zero hf0 hg0
      refine isTreeRatFunc_of_eq_div (f.num * g.denom + f.denom * g.num) (f.denom * g.denom)
        hb hb0 (Or.inr ?_) ?_
      · calc (f.num * g.denom + f.denom * g.num).natDegree
            ≤ max (f.num * g.denom).natDegree (f.denom * g.num).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ < (f.denom * g.denom).natDegree := by
              rw [Polynomial.natDegree_mul (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)]
              refine max_lt ?_ ?_
              · calc (f.num * g.denom).natDegree
                    ≤ f.num.natDegree + g.denom.natDegree := Polynomial.natDegree_mul_le
                  _ < f.denom.natDegree + g.denom.natDegree := by omega
              · calc (f.denom * g.num).natDegree
                    ≤ f.denom.natDegree + g.num.natDegree := Polynomial.natDegree_mul_le
                  _ < f.denom.natDegree + g.denom.natDegree := by omega
      · conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
        rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))
          (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)), ← map_mul, ← map_mul,
          ← map_add, ← map_mul]

/-- `K(x)_T` is closed under negation. -/
lemma IsTreeRatFunc.neg {f : RatFunc K} (hf : IsTreeRatFunc f) : IsTreeRatFunc (-f) := by
  simpa using hf.smul (-1 : K)

/-- `K(x)_T` is closed under subtraction. -/
lemma IsTreeRatFunc.sub {f g : RatFunc K} (hf : IsTreeRatFunc f) (hg : IsTreeRatFunc g) :
    IsTreeRatFunc (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- `K(x)_T` is stable under the Mahler operator `σ` for `1 ≤ p`. -/
lemma IsTreeRatFunc.mahlerOp {p : ℕ} (hp : 1 ≤ p) {f : RatFunc K} (hf : IsTreeRatFunc f) :
    IsTreeRatFunc (Papers.arxiv_2202_09805.mahlerOp p hp f) := by
  rcases hf with rfl | ⟨hdeg, h0⟩
  · simp
  · have hp0 : 0 < p := by omega
    have hb : Polynomial.expand K p f.denom ≠ 0 :=
      (Polynomial.expand_ne_zero hp0).mpr (RatFunc.denom_ne_zero f)
    have hb0 : (Polynomial.expand K p f.denom).eval 0 ≠ 0 := by
      rw [Polynomial.expand_eval, zero_pow (by omega)]
      exact h0
    refine isTreeRatFunc_of_eq_div (Polynomial.expand K p f.num) (Polynomial.expand K p f.denom)
      hb hb0 (Or.inr ?_) ?_
    · rw [Polynomial.natDegree_expand, Polynomial.natDegree_expand]
      exact Nat.mul_lt_mul_of_pos_right hdeg hp0
    · conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [map_div₀, mahlerOp_algebraMap_polynomial, mahlerOp_algebraMap_polynomial]

/-- Uniqueness of the Laurent–tree decomposition `f = g_L + g_T`. -/
lemma laurent_add_tree_unique {gL₁ gL₂ : LaurentPolynomial K} {gT₁ gT₂ : RatFunc K}
    (heq : laurentToRatFunc gL₁ + gT₁ = laurentToRatFunc gL₂ + gT₂)
    (hT₁ : IsTreeRatFunc gT₁) (hT₂ : IsTreeRatFunc gT₂) :
    gL₁ = gL₂ ∧ gT₁ = gT₂ := by
  have hdiff : laurentToRatFunc (gL₁ - gL₂) = gT₂ - gT₁ := by
    rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm gT₂, ← heq, add_comm]
  have hTdiff : IsTreeRatFunc (gT₂ - gT₁) := hT₂.sub hT₁
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow (gL₁ - gL₂)
  have hq_rat : algebraMap K[X] (RatFunc K) q = (gT₂ - gT₁) * RatFunc.X ^ n := by
    rw [← laurentToRatFunc_toLaurent, hq, map_mul, laurentToRatFunc_T, zpow_natCast, hdiff]
  have hTzero : gT₂ - gT₁ = 0 := by
    by_contra hne
    rcases hTdiff with h0 | ⟨hdeg, heval0⟩
    · exact hne h0
    · have hdiv : gT₂ - gT₁ =
          algebraMap K[X] (RatFunc K) q / algebraMap K[X] (RatFunc K) (Polynomial.X ^ n) := by
        rw [hq_rat, map_pow, RatFunc.algebraMap_X, mul_div_cancel_right₀]
        exact pow_ne_zero n RatFunc.X_ne_zero
      have hdvd : (gT₂ - gT₁).denom ∣ (Polynomial.X : K[X]) ^ n := by
        rw [hdiv]
        exact RatFunc.denom_div_dvd q (Polynomial.X ^ n)
      have hcop : IsCoprime ((Polynomial.X : K[X]) ^ n) (gT₂ - gT₁).denom :=
        (isCoprime_X_iff_eval_zero_ne_zero.mpr heval0).pow_left
      obtain ⟨u, v, huv⟩ := hcop
      obtain ⟨w, hw⟩ := hdvd
      have h1 : (gT₂ - gT₁).denom * (u * w + v) = 1 := by
        linear_combination huv - u * hw
      have hunit : IsUnit (gT₂ - gT₁).denom := isUnit_of_dvd_one ⟨u * w + v, h1.symm⟩
      have hden_deg : (gT₂ - gT₁).denom.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
  have hLzero : gL₁ - gL₂ = 0 := by
    apply laurentToRatFunc_injective
    rw [hdiff, hTzero, map_zero]
  exact ⟨sub_eq_zero.mp hLzero, (sub_eq_zero.mp hTzero).symm⟩

/-- Every rational function `f ∈ K(x)` decomposes as `laurentToRatFunc gL + gT` with
`IsTreeRatFunc gT`. -/
lemma exists_laurent_add_tree (f : RatFunc K) :
    ∃ (gL : LaurentPolynomial K) (gT : RatFunc K),
      laurentToRatFunc gL + gT = f ∧ IsTreeRatFunc gT := by
  let a := f.num
  let b := f.denom
  let m := b.rootMultiplicity 0
  obtain ⟨b₁, hb_eq, hnot_dvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd b (RatFunc.denom_ne_zero f) 0
  rw [Polynomial.C_0, sub_zero] at hb_eq hnot_dvd
  have hb₁_ne : b₁ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hb_eq
    exact RatFunc.denom_ne_zero f hb_eq
  have hb₁_monic : b₁.Monic := by
    have hmon : ((Polynomial.X : K[X]) ^ m * b₁).Monic := hb_eq ▸ RatFunc.monic_denom f
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul,
      (Polynomial.monic_X_pow m).leadingCoeff, one_mul] at hmon
    exact hmon
  have hb₁_eval0 : b₁.eval 0 ≠ 0 := by
    intro h0
    apply hnot_dvd
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  have hcop : IsCoprime ((Polynomial.X : K[X]) ^ m) b₁ :=
    (isCoprime_X_iff_eval_zero_ne_zero.mpr hb₁_eval0).pow_left
  obtain ⟨q, r₁, r₂, hr₁, hr₂, hpf⟩ :=
    Polynomial.div_eq_quo_add_rem_div_add_rem_div (RatFunc K) a
      (Polynomial.monic_X_pow m) hb₁_monic hcop
  have hf_eq : algebraMap K[X] (RatFunc K) a /
      (algebraMap K[X] (RatFunc K) (Polynomial.X ^ m) * algebraMap K[X] (RatFunc K) b₁) = f := by
    rw [← map_mul, ← hb_eq, RatFunc.num_div_denom]
  rw [hf_eq] at hpf
  let r₁L : LaurentPolynomial K :=
    ∑ i ∈ Finset.range m,
      LaurentPolynomial.C (r₁.coeff i) * LaurentPolynomial.T ((i : ℤ) - (m : ℤ))
  have hr₁_eq : laurentToRatFunc r₁L =
      algebraMap K[X] (RatFunc K) r₁ / algebraMap K[X] (RatFunc K) (Polynomial.X ^ m) := by
    have hr₁_sum : r₁ = ∑ i ∈ Finset.range m, Polynomial.monomial i (r₁.coeff i) := by
      rcases eq_or_ne r₁ 0 with rfl | hr₁_ne
      · simp
      · have hlt : r₁.natDegree < m := by
          rw [Polynomial.degree_eq_natDegree hr₁_ne, Polynomial.degree_X_pow] at hr₁
          exact WithBot.coe_lt_coe.mp hr₁
        exact Polynomial.as_sum_range' r₁ m hlt
    rw [map_sum, div_eq_mul_inv]
    conv_rhs => rw [hr₁_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, laurentToRatFunc_C, laurentToRatFunc_T, RatFunc.algebraMap_monomial,
      map_pow, RatFunc.algebraMap_X, zpow_sub₀ RatFunc.X_ne_zero, zpow_natCast, zpow_natCast,
      div_eq_mul_inv, mul_assoc]
  let gL : LaurentPolynomial K := Polynomial.toLaurent q + r₁L
  let gT : RatFunc K :=
    algebraMap K[X] (RatFunc K) r₂ / algebraMap K[X] (RatFunc K) b₁
  refine ⟨gL, gT, ?_, ?_⟩
  · dsimp [gL, gT]
    rw [map_add, laurentToRatFunc_toLaurent, hr₁_eq, ← hpf]
  · refine isTreeRatFunc_of_eq_div r₂ b₁ hb₁_ne hb₁_eval0 ?_ rfl
    rcases eq_or_ne r₂ 0 with rfl | hr₂_ne
    · exact Or.inl rfl
    · right
      rw [Polynomial.degree_eq_natDegree hr₂_ne,
        Polynomial.degree_eq_natDegree hb₁_ne] at hr₂
      exact WithBot.coe_lt_coe.mp hr₂

/-- The `K`-linear Laurent-part projection `f ↦ f_L : RatFunc K →ₗ[K] LaurentPolynomial K` in the
Laurent–tree decomposition `f = f_L + f_T`. -/
noncomputable def laurentPart : RatFunc K →ₗ[K] LaurentPolynomial K where
  toFun f := Classical.choose (exists_laurent_add_tree f)
  map_add' f g := by
    have hf := Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree f))
    have hg := Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree g))
    have hfg := Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree (f + g)))
    refine (laurent_add_tree_unique ?_ hfg.2 (hf.2.add hg.2)).1
    rw [hfg.1, map_add, add_add_add_comm, hf.1, hg.1]
  map_smul' c f := by
    have hf := Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree f))
    have hcf := Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree (c • f)))
    refine (laurent_add_tree_unique ?_ hcf.2 (hf.2.smul c)).1
    rw [hcf.1, RingHom.id_apply, map_smul, ← smul_add, hf.1]

/-- The `K`-linear tree-part projection `f ↦ f_T : RatFunc K →ₗ[K] RatFunc K` in the
Laurent–tree decomposition `f = f_L + f_T`. -/
noncomputable def treePart : RatFunc K →ₗ[K] RatFunc K where
  toFun f := Classical.choose (Classical.choose_spec (exists_laurent_add_tree f))
  map_add' f g := by
    have hf := Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree f))
    have hg := Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree g))
    have hfg := Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree (f + g)))
    refine (laurent_add_tree_unique
      (gL₁ := Classical.choose (exists_laurent_add_tree (f + g)))
      (gL₂ := Classical.choose (exists_laurent_add_tree f) +
        Classical.choose (exists_laurent_add_tree g))
      ?_ hfg.2 (hf.2.add hg.2)).2
    rw [hfg.1, map_add, add_add_add_comm, hf.1, hg.1]
  map_smul' c f := by
    have hf := Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree f))
    have hcf := Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree (c • f)))
    refine (laurent_add_tree_unique
      (gL₁ := Classical.choose (exists_laurent_add_tree (c • f)))
      (gL₂ := c • Classical.choose (exists_laurent_add_tree f))
      ?_ hcf.2 (hf.2.smul c)).2
    rw [hcf.1, map_smul, ← smul_add, hf.1]

/-- Canonical Laurent–tree decomposition `f = f_L + f_T` (`eq:f-decomposition`). -/
lemma laurentToRatFunc_laurentPart_add_treePart (f : RatFunc K) :
    laurentToRatFunc (laurentPart f) + treePart f = f :=
  (Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree f))).1

/-- The tree component `treePart f` lies in `K(x)_T`. -/
lemma isTreeRatFunc_treePart (f : RatFunc K) : IsTreeRatFunc (treePart f) :=
  (Classical.choose_spec (Classical.choose_spec (exists_laurent_add_tree f))).2

/-- Uniqueness of the Laurent–tree decomposition: if `f = g_L + g_T` with `g_T ∈ K(x)_T`, then
`g_L = laurentPart f` and `g_T = treePart f`. -/
lemma eq_laurentPart_and_treePart_of_add_eq {gL : LaurentPolynomial K} {gT f : RatFunc K}
    (hsum : laurentToRatFunc gL + gT = f) (hT : IsTreeRatFunc gT) :
    gL = laurentPart f ∧ gT = treePart f :=
  laurent_add_tree_unique (hsum.trans (laurentToRatFunc_laurentPart_add_treePart f).symm)
    hT (isTreeRatFunc_treePart f)

@[simp]
lemma laurentPart_laurentToRatFunc (gL : LaurentPolynomial K) :
    laurentPart (laurentToRatFunc gL) = gL :=
  (eq_laurentPart_and_treePart_of_add_eq (add_zero _) isTreeRatFunc_zero).1.symm

@[simp]
lemma treePart_laurentToRatFunc (gL : LaurentPolynomial K) :
    treePart (laurentToRatFunc gL) = 0 :=
  (eq_laurentPart_and_treePart_of_add_eq (add_zero _) isTreeRatFunc_zero).2.symm

lemma laurentPart_of_isTreeRatFunc {f : RatFunc K} (hf : IsTreeRatFunc f) :
    laurentPart f = 0 :=
  (eq_laurentPart_and_treePart_of_add_eq (gL := 0) (by simp) hf).1.symm

lemma treePart_of_isTreeRatFunc {f : RatFunc K} (hf : IsTreeRatFunc f) :
    treePart f = f :=
  (eq_laurentPart_and_treePart_of_add_eq (gL := 0) (by simp) hf).2.symm

@[simp]
lemma laurentPart_treePart (f : RatFunc K) : laurentPart (treePart f) = 0 :=
  laurentPart_of_isTreeRatFunc (isTreeRatFunc_treePart f)

@[simp]
lemma treePart_treePart (f : RatFunc K) : treePart (treePart f) = treePart f :=
  treePart_of_isTreeRatFunc (isTreeRatFunc_treePart f)

/-- `laurentPart` intertwines `mahlerOp` and `laurentMahlerOp` (`lem:rational-decomposition`). -/
lemma laurentPart_mahlerOp {p : ℕ} (hp : 1 ≤ p) (f : RatFunc K) :
    laurentPart (mahlerOp p hp f) = laurentMahlerOp p (laurentPart f) := by
  have hsum : laurentToRatFunc (laurentMahlerOp p (laurentPart f)) +
      mahlerOp p hp (treePart f) = mahlerOp p hp f := by
    rw [laurentToRatFunc_laurentMahlerOp, ← map_add, laurentToRatFunc_laurentPart_add_treePart]
  exact (eq_laurentPart_and_treePart_of_add_eq hsum
    ((isTreeRatFunc_treePart f).mahlerOp hp)).1.symm

/-- `treePart` commutes with `mahlerOp` (`lem:rational-decomposition`). -/
lemma treePart_mahlerOp {p : ℕ} (hp : 1 ≤ p) (f : RatFunc K) :
    treePart (mahlerOp p hp f) = mahlerOp p hp (treePart f) := by
  have hsum : laurentToRatFunc (laurentMahlerOp p (laurentPart f)) +
      mahlerOp p hp (treePart f) = mahlerOp p hp f := by
    rw [laurentToRatFunc_laurentMahlerOp, ← map_add, laurentToRatFunc_laurentPart_add_treePart]
  exact (eq_laurentPart_and_treePart_of_add_eq hsum
    ((isTreeRatFunc_treePart f).mahlerOp hp)).2.symm

/-- `laurentPart` intertwines `mahlerDelta` and `laurentMahlerDelta`. -/
lemma laurentPart_mahlerDelta {p : ℕ} (hp : 1 ≤ p) (f : RatFunc K) :
    laurentPart (mahlerDelta p hp f) = laurentMahlerDelta p (laurentPart f) := by
  rw [mahlerDelta_apply, laurentMahlerDelta_apply, map_sub, laurentPart_mahlerOp]

/-- `treePart` commutes with `mahlerDelta`. -/
lemma treePart_mahlerDelta {p : ℕ} (hp : 1 ≤ p) (f : RatFunc K) :
    treePart (mahlerDelta p hp f) = mahlerDelta p hp (treePart f) := by
  rw [mahlerDelta_apply, mahlerDelta_apply, map_sub, treePart_mahlerOp]

/-- `f = Δ(g)` if and only if `f_L = Δ_L(g_L)` and `f_T = Δ(g_T)`
(`lem:rational-decomposition`). -/
theorem mahlerDelta_eq_iff_laurent_and_tree {p : ℕ} (hp : 1 ≤ p) (f g : RatFunc K) :
    f = mahlerDelta p hp g ↔
      laurentPart f = laurentMahlerDelta p (laurentPart g) ∧
        treePart f = mahlerDelta p hp (treePart g) := by
  constructor
  · rintro rfl
    exact ⟨laurentPart_mahlerDelta hp g, treePart_mahlerDelta hp g⟩
  · rintro ⟨hL, hT⟩
    calc f = laurentToRatFunc (laurentPart f) + treePart f :=
          (laurentToRatFunc_laurentPart_add_treePart f).symm
      _ = laurentToRatFunc (laurentMahlerDelta p (laurentPart g)) +
            mahlerDelta p hp (treePart g) := by rw [hL, hT]
      _ = mahlerDelta p hp (laurentToRatFunc (laurentPart g) + treePart g) := by
          rw [map_add, laurentToRatFunc_laurentMahlerDelta]
      _ = mahlerDelta p hp g := by
          rw [laurentToRatFunc_laurentPart_add_treePart]

/-- `f ∈ K(x)` is Mahler summable if and only if `f_L` is Mahler summable in `K[x, x⁻¹]` and
`f_T` is Mahler summable in `K(x)`. -/
theorem isMahlerSummable_iff_laurent_and_tree {p : ℕ} (hp : 1 ≤ p) (f : RatFunc K) :
    IsMahlerSummable p hp f ↔
      (∃ gL : LaurentPolynomial K, laurentMahlerDelta p gL = laurentPart f) ∧
        IsMahlerSummable p hp (treePart f) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hL, hT⟩ := (mahlerDelta_eq_iff_laurent_and_tree hp f g).mp hg.symm
    exact ⟨⟨laurentPart g, hL.symm⟩, ⟨treePart g, hT.symm⟩⟩
  · rintro ⟨⟨gL, hgL⟩, ⟨gT, hgT⟩⟩
    refine ⟨laurentToRatFunc gL + gT, ?_⟩
    rw [map_add, ← laurentToRatFunc_laurentMahlerDelta, hgL, hgT,
      laurentToRatFunc_laurentPart_add_treePart]

end LaurentTreeDecomposition

section PartialFractions

variable {K : Type*} [Field K]

/-- The finite set of nonzero poles of `treePart f`, bundled as units `Kˣ`. -/
noncomputable def poleSet (f : RatFunc K) : Finset Kˣ :=
  (@Multiset.toFinset _ (Classical.decEq K) (treePart f).denom.roots).preimage
    Units.val (fun _ _ _ _ h ↦ Units.ext h)

/-- The pole order (root multiplicity) of `α ∈ Kˣ` in `(treePart f).denom`. -/
noncomputable def poleOrder (f : RatFunc K) (α : Kˣ) : ℕ :=
  (treePart f).denom.rootMultiplicity (α : K)

@[simp]
lemma mem_poleSet_iff (f : RatFunc K) (α : Kˣ) :
    α ∈ poleSet f ↔ (treePart f).denom.eval (α : K) = 0 := by
  refine (Finset.mem_preimage (f := Units.val)).trans ?_
  rw [@Multiset.mem_toFinset _ (Classical.decEq K),
    Polynomial.mem_roots (RatFunc.denom_ne_zero (treePart f)), Polynomial.IsRoot.def]

lemma poleOrder_pos_iff (f : RatFunc K) (α : Kˣ) :
    0 < poleOrder f α ↔ α ∈ poleSet f := by
  rw [poleOrder, Polynomial.rootMultiplicity_pos (RatFunc.denom_ne_zero (treePart f)),
    Polynomial.IsRoot.def, mem_poleSet_iff]

lemma poleOrder_eq_zero_iff (f : RatFunc K) (α : Kˣ) :
    poleOrder f α = 0 ↔ α ∉ poleSet f := by
  rw [← poleOrder_pos_iff]
  omega

@[simp]
lemma poleSet_zero : poleSet (0 : RatFunc K) = ∅ := by
  ext α
  simp

@[simp]
lemma poleOrder_zero (α : Kˣ) : poleOrder (0 : RatFunc K) α = 0 := by
  simp [poleOrder]

/-- Distinct monic linear polynomials `X - C a` and `X - C b` over a field are coprime. -/
lemma isCoprime_X_sub_C_of_ne {a b : K} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine isCoprime_of_dvd _ _ (fun h0 ↦ Polynomial.X_sub_C_ne_zero a h0.1) ?_
  intro p hp_nonunit _ hpa hpb
  have hdvd : p ∣ Polynomial.C (b - a) := by
    have hsub : (Polynomial.X - Polynomial.C a) - (Polynomial.X - Polynomial.C b) =
        Polynomial.C (b - a) := by
      rw [map_sub]
      ring
    rw [← hsub]
    exact dvd_sub hpa hpb
  have hunit : IsUnit (Polynomial.C (b - a)) :=
    Polynomial.isUnit_C.mpr (sub_ne_zero.mpr hab.symm).isUnit
  exact hp_nonunit (isUnit_of_dvd_unit hdvd hunit)

/-- Any elementary partial fraction `c / (x - α)^k` with `1 ≤ k` and `α ∈ Kˣ` belongs to
`K(x)_T`. -/
lemma isTreeRatFunc_C_mul_X_sub_C_inv_pow (c : K) (α : Kˣ) {k : ℕ} (hk : 1 ≤ k) :
    IsTreeRatFunc (RatFunc.C c * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k) := by
  have hlin : (Polynomial.X - Polynomial.C (α : K)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hb : (Polynomial.X - Polynomial.C (α : K)) ^ k ≠ 0 := pow_ne_zero k hlin
  have hb0 : ((Polynomial.X - Polynomial.C (α : K)) ^ k).eval 0 ≠ 0 := by
    simp [α.ne_zero]
  refine isTreeRatFunc_of_eq_div (Polynomial.C c) ((Polynomial.X - Polynomial.C (α : K)) ^ k)
    hb hb0 ?_ ?_
  · rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (by simp)
    · right
      rw [Polynomial.natDegree_C, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one]
      exact hk
  · simp [div_eq_mul_inv]

/-- If `v` is monic and coprime to `u`, then `(u / v).denom = v`. -/
lemma denom_div_of_monic_of_isCoprime {u v : K[X]} (hv : v.Monic) (hcop : IsCoprime u v) :
    (algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v).denom = v := by
  let x := algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v
  have hdvd₁ : x.denom ∣ v := RatFunc.denom_div_dvd u v
  have hmul : x.num * v = u * x.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hv.ne_zero).mpr rfl
  have hdvd₂ : v ∣ x.denom :=
    hcop.symm.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_left v x.num)
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom x) hv
    (associated_of_dvd_dvd hdvd₁ hdvd₂)

section AlgClosed

variable [IsAlgClosed K]

/-- Over an algebraically closed field `K`, `(treePart f).denom` factors completely into linear
factors over `poleSet f`. -/
lemma denom_treePart_eq_prod (f : RatFunc K) :
    (treePart f).denom =
      ∏ α ∈ poleSet f, (Polynomial.X - Polynomial.C (α : K)) ^ poleOrder f α := by
  classical
  set D := (treePart f).denom
  have hsplit : D.Splits := IsAlgClosed.splits D
  have hmon : D.Monic := RatFunc.monic_denom (treePart f)
  rw [hsplit.eq_prod_roots_of_monic hmon, Finset.prod_multiset_count]
  symm
  refine Finset.prod_bij (fun (α : Kˣ) _ ↦ Polynomial.X - Polynomial.C (α : K)) ?_ ?_ ?_ ?_
  · intro α hα
    rw [mem_poleSet_iff] at hα
    rw [Multiset.mem_toFinset, Multiset.mem_map]
    refine ⟨(α : K), ?_, rfl⟩
    exact (Polynomial.mem_roots (RatFunc.denom_ne_zero (treePart f))).mpr hα
  · intro α₁ _ α₂ _ h
    have hc : Polynomial.C (α₁ : K) = Polynomial.C (α₂ : K) := sub_right_inj.mp h
    exact Units.ext (Polynomial.C_injective hc)
  · intro q hq
    rw [Multiset.mem_toFinset, Multiset.mem_map] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    have ha_root : D.eval a = 0 :=
      (Polynomial.mem_roots (RatFunc.denom_ne_zero (treePart f))).mp ha
    have ha_ne : a ≠ 0 := fun h0 ↦ (isTreeRatFunc_treePart f).denom_eval_zero_ne_zero (h0 ▸ ha_root)
    refine ⟨Units.mk0 a ha_ne, ?_, rfl⟩
    rw [mem_poleSet_iff]
    exact ha_root
  · intro α _
    congr 1
    rw [Multiset.count_map_eq_count' (fun a : K ↦ Polynomial.X - Polynomial.C a),
      Polynomial.count_roots]
    · rfl
    · intro a₁ a₂ h
      exact Polynomial.C_injective (sub_right_inj.mp h)

/-- Existence of the partial fraction expansion of `treePart f` over an algebraically closed
field `K`. -/
lemma exists_pfCoeff (f : RatFunc K) :
    ∃ c : Kˣ → ℕ → K,
      (∀ α k, (α ∉ poleSet f ∨ k = 0 ∨ poleOrder f α < k) → c α k = 0) ∧
      treePart f = ∑ α ∈ poleSet f, ∑ k ∈ Finset.Icc 1 (poleOrder f α),
        RatFunc.C (c α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := by
  classical
  let g : Kˣ → K[X] := fun α ↦ Polynomial.X - Polynomial.C (α : K)
  let gi : Kˣ → RatFunc K := fun α ↦ (RatFunc.X - RatFunc.C (α : K))⁻¹
  have hg : ∀ α ∈ poleSet f, (g α).Monic := fun α _ ↦ Polynomial.monic_X_sub_C _
  have hcop : Set.Pairwise (poleSet f : Set Kˣ) fun α β ↦ IsCoprime (g α) (g β) :=
    fun _ _ _ _ hab ↦ isCoprime_X_sub_C_of_ne (fun h ↦ hab (Units.ext h))
  have hgi : ∀ α ∈ poleSet f, gi α * algebraMap K[X] (RatFunc K) (g α) = 1 := by
    intro α _
    dsimp [gi, g]
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    refine inv_mul_cancel₀ ?_
    rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
  obtain ⟨q, r, hr, hpf⟩ :=
    Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
      (treePart f).num hg hcop (poleOrder f) hgi
  have hlhs : algebraMap K[X] (RatFunc K) (treePart f).num *
      ∏ α ∈ poleSet f, gi α ^ poleOrder f α = treePart f := by
    have hprod : ∏ α ∈ poleSet f, gi α ^ poleOrder f α =
        (algebraMap K[X] (RatFunc K) (treePart f).denom)⁻¹ := by
      rw [denom_treePart_eq_prod f, map_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      dsimp [gi, g]
      rw [map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, inv_pow]
    rw [hprod, ← div_eq_mul_inv, RatFunc.num_div_denom]
  rw [hlhs] at hpf
  have hr_const : ∀ α ∈ poleSet f, ∀ j : Fin (poleOrder f α),
      r α j = Polynomial.C ((r α j).coeff 0) := by
    intro α hα j
    rcases eq_or_ne (r α j) 0 with hr0 | hr_ne
    · simp [hr0]
    · have hlt : (r α j).degree < 1 := by
        simpa [g, Polynomial.degree_X_sub_C] using hr α hα j
      rw [Polynomial.degree_eq_natDegree hr_ne] at hlt
      have hnat : (r α j).natDegree < 1 := WithBot.coe_lt_coe.mp hlt
      exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  let c : Kˣ → ℕ → K := fun α k ↦
    if h : α ∈ poleSet f ∧ 1 ≤ k ∧ k ≤ poleOrder f α then
      (r α ⟨k - 1, by omega⟩).coeff 0
    else 0
  have hsum_eq : ∑ α ∈ poleSet f, ∑ j : Fin (poleOrder f α),
      algebraMap K[X] (RatFunc K) (r α j) * gi α ^ (j.1 + 1) =
      ∑ α ∈ poleSet f, ∑ k ∈ Finset.Icc 1 (poleOrder f α),
        RatFunc.C (c α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    refine Finset.sum_bij (fun (j : Fin (poleOrder f α)) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_Icc]
      exact ⟨by omega, j.isLt⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only
      omega
    · intro j _
      rw [hr_const α hα j, RatFunc.algebraMap_C]
      have hcond : α ∈ poleSet f ∧ 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ poleOrder f α :=
        ⟨hα, by omega, j.isLt⟩
      dsimp [c, gi]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hcond hnot)]
  rw [hsum_eq] at hpf
  have hq0 : q = 0 := by
    have hT_rhs : IsTreeRatFunc (∑ α ∈ poleSet f, ∑ k ∈ Finset.Icc 1 (poleOrder f α),
        RatFunc.C (c α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k) := by
      refine Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) isTreeRatFunc_zero ?_
      intro α _
      refine Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) isTreeRatFunc_zero ?_
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact isTreeRatFunc_C_mul_X_sub_C_inv_pow _ α hk.1
    have huniq := laurent_add_tree_unique
      (gL₁ := 0) (gL₂ := Polynomial.toLaurent q)
      (by simpa [laurentToRatFunc_toLaurent] using hpf)
      (isTreeRatFunc_treePart f) hT_rhs
    exact Polynomial.toLaurent_eq_zero.mp huniq.1.symm
  rw [hq0, map_zero, zero_add] at hpf
  refine ⟨c, ?_, hpf⟩
  intro α k hcond
  dsimp [c]
  rcases hcond with h1 | rfl | h2
  · exact dite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1)
  · exact dite_eq_right_iff.mpr (fun h ↦ by omega)
  · exact dite_eq_right_iff.mpr (fun h ↦ by omega)

/-- Partial fraction coefficient `c_{α, k}` of `(x - α)^{-k}` in `treePart f` for `α ∈ Kˣ` and
`k : ℕ` (`0` when `α ∉ poleSet f`, `k = 0`, or `k > poleOrder f α`). -/
noncomputable def pfCoeff (f : RatFunc K) (α : Kˣ) (k : ℕ) : K :=
  Classical.choose (exists_pfCoeff f) α k

/-- Partial fraction decomposition of `treePart f` over an algebraically closed field `K`. -/
theorem eq_sum_pfCoeff (f : RatFunc K) :
    treePart f = ∑ α ∈ poleSet f, ∑ k ∈ Finset.Icc 1 (poleOrder f α),
      RatFunc.C (pfCoeff f α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k :=
  (Classical.choose_spec (exists_pfCoeff f)).2

lemma pfCoeff_eq_zero_of_notMem_poleSet {f : RatFunc K} {α : Kˣ} (hα : α ∉ poleSet f) (k : ℕ) :
    pfCoeff f α k = 0 :=
  (Classical.choose_spec (exists_pfCoeff f)).1 α k (Or.inl hα)

@[simp]
lemma pfCoeff_zero_order {f : RatFunc K} (α : Kˣ) : pfCoeff f α 0 = 0 :=
  (Classical.choose_spec (exists_pfCoeff f)).1 α 0 (Or.inr (Or.inl rfl))

lemma pfCoeff_eq_zero_of_poleOrder_lt {f : RatFunc K} {α : Kˣ} {k : ℕ}
    (hk : poleOrder f α < k) : pfCoeff f α k = 0 :=
  (Classical.choose_spec (exists_pfCoeff f)).1 α k (Or.inr (Or.inr hk))

/-- `poleSet f = ∅` if and only if `treePart f = 0`. -/
theorem poleSet_eq_empty_iff (f : RatFunc K) : poleSet f = ∅ ↔ treePart f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext α; simp [h]⟩
  rw [eq_sum_pfCoeff f, h, Finset.sum_empty]

/-- Uniqueness of partial fraction coefficients for `treePart f`. -/
theorem pfCoeff_unique {f : RatFunc K} {S : Finset Kˣ} {M : ℕ} {c : Kˣ → ℕ → K}
    (hf : treePart f = ∑ α ∈ S, ∑ k ∈ Finset.Icc 1 M,
      RatFunc.C (c α k) * (RatFunc.X - RatFunc.C (α : K))⁻¹ ^ k)
    (α : Kˣ) (k : ℕ) :
    pfCoeff f α k =
      @ite _ (α ∈ S ∧ k ∈ Finset.Icc 1 M)
        (@instDecidableAnd _ _ (Classical.propDecidable _) inferInstance) (c α k) 0 := by
  classical
  let U : Finset Kˣ := poleSet f ∪ S
  let N : Kˣ → ℕ := fun β ↦ max (poleOrder f β) M
  let g : Kˣ → K[X] := fun β ↦ Polynomial.X - Polynomial.C (β : K)
  let gi : Kˣ → RatFunc K := fun β ↦ (RatFunc.X - RatFunc.C (β : K))⁻¹
  have hg : ∀ β ∈ U, (g β).Monic := fun β _ ↦ Polynomial.monic_X_sub_C _
  have hcop : Set.Pairwise (U : Set Kˣ) fun β₁ β₂ ↦ IsCoprime (g β₁) (g β₂) :=
    fun _ _ _ _ hne ↦ isCoprime_X_sub_C_of_ne (fun h ↦ hne (Units.ext h))
  have hgi : ∀ β ∈ U, gi β * algebraMap K[X] (RatFunc K) (g β) = 1 := by
    intro β _
    dsimp [gi, g]
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    refine inv_mul_cancel₀ ?_
    rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
  let r₁ : (β : Kˣ) → Fin (N β) → K[X] := fun β j ↦ Polynomial.C (pfCoeff f β (j.1 + 1))
  let r₂ : (β : Kˣ) → Fin (N β) → K[X] := fun β j ↦
    Polynomial.C (if β ∈ S ∧ j.1 + 1 ∈ Finset.Icc 1 M then c β (j.1 + 1) else 0)
  have hr₁ : ∀ β ∈ U, ∀ j : Fin (N β), (r₁ β j).degree < (g β).degree := by
    intro β _ j
    dsimp [r₁, g]
    rw [Polynomial.degree_X_sub_C]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)
  have hr₂ : ∀ β ∈ U, ∀ j : Fin (N β), (r₂ β j).degree < (g β).degree := by
    intro β _ j
    dsimp [r₂, g]
    rw [Polynomial.degree_X_sub_C]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)
  have hsum₁ : treePart f = algebraMap K[X] (RatFunc K) 0 +
      ∑ β ∈ U, ∑ j : Fin (N β), algebraMap K[X] (RatFunc K) (r₁ β j) * gi β ^ (j.1 + 1) := by
    rw [eq_sum_pfCoeff f, map_zero, zero_add]
    have houter : ∑ β ∈ poleSet f, ∑ m ∈ Finset.Icc 1 (poleOrder f β),
        RatFunc.C (pfCoeff f β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m =
        ∑ β ∈ U, ∑ m ∈ Finset.Icc 1 (poleOrder f β),
          RatFunc.C (pfCoeff f β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m := by
      refine Finset.sum_subset Finset.subset_union_left fun β _ hβ ↦ ?_
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [pfCoeff_eq_zero_of_notMem_poleSet hβ, map_zero, zero_mul]
    rw [houter]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hinner : ∑ m ∈ Finset.Icc 1 (poleOrder f β),
        RatFunc.C (pfCoeff f β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m =
        ∑ m ∈ Finset.Icc 1 (N β),
          RatFunc.C (pfCoeff f β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun m _ hm ↦ ?_
      rw [Finset.mem_Icc, not_and_or] at hm
      rcases hm with hm1 | hm2
      · have hm0 : m = 0 := by omega
        subst hm0
        simp
      · rw [pfCoeff_eq_zero_of_poleOrder_lt (by omega), map_zero, zero_mul]
    rw [hinner]
    refine Finset.sum_bij (fun m hm ↦ ⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩)
      ?_ ?_ ?_ ?_
    · intro m _
      exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_Icc] at hm₁ hm₂
      have h' : m₁ - 1 = m₂ - 1 := Fin.mk.inj h
      omega
    · intro j _
      exact ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩, by ext; simp⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hsucc : m - 1 + 1 = m := by omega
      dsimp [r₁, gi]
      rw [hsucc]
  have hsum₂ : treePart f = algebraMap K[X] (RatFunc K) 0 +
      ∑ β ∈ U, ∑ j : Fin (N β), algebraMap K[X] (RatFunc K) (r₂ β j) * gi β ^ (j.1 + 1) := by
    rw [hf, map_zero, zero_add]
    have houter : ∑ β ∈ S, ∑ m ∈ Finset.Icc 1 M,
        RatFunc.C (c β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m =
        ∑ β ∈ U, ∑ m ∈ Finset.Icc 1 M,
          RatFunc.C (if β ∈ S ∧ m ∈ Finset.Icc 1 M then c β m else 0) *
            (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun β hβ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hβ, hm⟩ hnot)]
      · intro β _ hβ
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hβ), map_zero, zero_mul]
    rw [houter]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hinner : ∑ m ∈ Finset.Icc 1 M,
        RatFunc.C (if β ∈ S ∧ m ∈ Finset.Icc 1 M then c β m else 0) *
          (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m =
        ∑ m ∈ Finset.Icc 1 (N β),
          RatFunc.C (if β ∈ S ∧ m ∈ Finset.Icc 1 M then c β m else 0) *
            (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun m _ hm ↦ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hm), map_zero, zero_mul]
    rw [hinner]
    refine Finset.sum_bij (fun m hm ↦ ⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩)
      ?_ ?_ ?_ ?_
    · intro m _
      exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_Icc] at hm₁ hm₂
      have h' : m₁ - 1 = m₂ - 1 := Fin.mk.inj h
      omega
    · intro j _
      exact ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩, by ext; simp⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hsucc : m - 1 + 1 = m := by omega
      dsimp [r₂, gi]
      rw [hsucc]
  have huniq := (Polynomial.quo_add_sum_rem_mul_pow_inverse_unique hg hcop hgi hr₁ hr₂
    (hsum₁.symm.trans hsum₂)).2
  rcases eq_or_ne k 0 with rfl | hk0
  · split_ifs with h
    · simp at h
    · exact pfCoeff_zero_order α
  · by_cases hαU : α ∈ U
    · by_cases hkN : k ≤ N α
      · let j : Fin (N α) := ⟨k - 1, by omega⟩
        have hj_eq := congrFun (huniq α hαU) j
        dsimp [r₁, r₂, j] at hj_eq
        have hsucc : k - 1 + 1 = k := by omega
        rw [hsucc] at hj_eq
        convert Polynomial.C_injective hj_eq
      · dsimp [N] at hkN
        have hnot_pole : poleOrder f α < k := by
          have hle : poleOrder f α ≤ max (poleOrder f α) M := le_max_left _ _
          omega
        have hnot_M : k ∉ Finset.Icc 1 M := fun hm ↦ by
          rw [Finset.mem_Icc] at hm
          have hle : M ≤ max (poleOrder f α) M := le_max_right _ _
          omega
        split_ifs with h
        · exact absurd h.2 hnot_M
        · exact pfCoeff_eq_zero_of_poleOrder_lt hnot_pole
    · have hnot_pole : α ∉ poleSet f := fun h ↦ hαU (Finset.mem_union_left _ h)
      have hnot_S : α ∉ S := fun h ↦ hαU (Finset.mem_union_right _ h)
      split_ifs with h
      · exact absurd h.1 hnot_S
      · exact pfCoeff_eq_zero_of_notMem_poleSet hnot_pole k

/-- For every pole `α ∈ poleSet f`, the top-order partial fraction coefficient
`pfCoeff f α (poleOrder f α)` is nonzero. -/
theorem pfCoeff_poleOrder_ne_zero_of_mem_poleSet {f : RatFunc K} {α : Kˣ} (hα : α ∈ poleSet f) :
    pfCoeff f α (poleOrder f α) ≠ 0 := by
  classical
  intro hzero
  set m := poleOrder f α
  have hm : 1 ≤ m := (poleOrder_pos_iff f α).mpr hα
  let Q : K[X] := (Polynomial.X - Polynomial.C (α : K)) ^ (m - 1) *
    ∏ β ∈ (poleSet f).erase α, (Polynomial.X - Polynomial.C (β : K)) ^ poleOrder f β
  have hQ_ne : Q ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun β _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hmem_poly : ∀ (β : Kˣ) (k : ℕ),
      (β ∈ poleSet f ∧ k ∈ Finset.Icc 1 (poleOrder f β) ∧ (β = α → k ≤ m - 1)) →
      ∃ P : K[X],
        RatFunc.C (pfCoeff f β k) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ k *
          algebraMap K[X] (RatFunc K) Q = algebraMap K[X] (RatFunc K) P := by
    intro β k ⟨hβ, hk, hbound⟩
    rw [Finset.mem_Icc] at hk
    have hlin_ne : (RatFunc.X - RatFunc.C (β : K) : RatFunc K) ≠ 0 := by
      rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
    have hdvd : (Polynomial.X - Polynomial.C (β : K)) ^ k ∣ Q := by
      by_cases hβα : β = α
      · subst hβα
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (hbound rfl)) _
      · have hmem_erase : β ∈ (poleSet f).erase α := Finset.mem_erase.mpr ⟨hβα, hβ⟩
        have hdvd_prod : (Polynomial.X - Polynomial.C (β : K)) ^ poleOrder f β ∣
            ∏ γ ∈ (poleSet f).erase α, (Polynomial.X - Polynomial.C (γ : K)) ^ poleOrder f γ :=
          Finset.dvd_prod_of_mem _ hmem_erase
        exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ hk.2) hdvd_prod) _
    obtain ⟨R, hR⟩ := hdvd
    refine ⟨Polynomial.C (pfCoeff f β k) * R, ?_⟩
    rw [hR, map_mul, map_mul, map_pow, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      inv_pow, mul_assoc (RatFunc.C _), ← mul_assoc ((_ ^ k)⁻¹),
      inv_mul_cancel₀ (pow_ne_zero k hlin_ne), one_mul, RatFunc.algebraMap_C]
  have htree_mul : ∃ P : K[X],
      treePart f * algebraMap K[X] (RatFunc K) Q = algebraMap K[X] (RatFunc K) P := by
    rw [eq_sum_pfCoeff f, Finset.sum_mul]
    have houter : ∀ β : Kˣ, ∃ P : K[X], β ∈ poleSet f →
        (∑ k ∈ Finset.Icc 1 (poleOrder f β),
          RatFunc.C (pfCoeff f β k) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ k) *
            algebraMap K[X] (RatFunc K) Q = algebraMap K[X] (RatFunc K) P := by
      intro β
      by_cases hβ : β ∈ poleSet f
      · rw [Finset.sum_mul]
        by_cases hβα : β = α
        · subst hβα
          have hterm : ∀ k : ℕ, ∃ P : K[X], k ∈ Finset.Icc 1 (m - 1) →
              RatFunc.C (pfCoeff f β k) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ k *
                algebraMap K[X] (RatFunc K) Q = algebraMap K[X] (RatFunc K) P := by
            intro k
            by_cases hk : k ∈ Finset.Icc 1 (m - 1)
            · rw [Finset.mem_Icc] at hk
              obtain ⟨P, hP⟩ :=
                hmem_poly β k ⟨hβ, Finset.mem_Icc.mpr ⟨hk.1, by omega⟩, fun _ ↦ hk.2⟩
              exact ⟨P, fun _ ↦ hP⟩
            · exact ⟨0, fun h ↦ absurd h hk⟩
          choose P hP using hterm
          refine ⟨∑ k ∈ Finset.Icc 1 (m - 1), P k, fun _ ↦ ?_⟩
          have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.sum_insert (by simp; omega)]
          have hterm_m : pfCoeff f β m = 0 := hzero
          simp only [hterm_m, map_zero, zero_mul, zero_add, map_sum]
          exact Finset.sum_congr rfl fun k hk ↦ hP k hk
        · have hterm : ∀ k : ℕ, ∃ P : K[X], k ∈ Finset.Icc 1 (poleOrder f β) →
              RatFunc.C (pfCoeff f β k) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ k *
                algebraMap K[X] (RatFunc K) Q = algebraMap K[X] (RatFunc K) P := by
            intro k
            by_cases hk : k ∈ Finset.Icc 1 (poleOrder f β)
            · obtain ⟨P, hP⟩ := hmem_poly β k ⟨hβ, hk, fun h ↦ absurd h hβα⟩
              exact ⟨P, fun _ ↦ hP⟩
            · exact ⟨0, fun h ↦ absurd h hk⟩
          choose P hP using hterm
          refine ⟨∑ k ∈ Finset.Icc 1 (poleOrder f β), P k, fun _ ↦ ?_⟩
          rw [map_sum]
          exact Finset.sum_congr rfl fun k hk ↦ hP k hk
      · exact ⟨0, fun h ↦ absurd h hβ⟩
    choose P hP using houter
    refine ⟨∑ β ∈ poleSet f, P β, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun β hβ ↦ hP β hβ
  obtain ⟨P, hPQ⟩ := htree_mul
  have hdvd_Q : (treePart f).denom ∣ Q := by
    rw [RatFunc.denom_dvd hQ_ne]
    refine ⟨P, ?_⟩
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hQ_ne), hPQ]
  have hdvd_pow : (Polynomial.X - Polynomial.C (α : K)) ^ m ∣ (treePart f).denom := by
    rw [denom_treePart_eq_prod f]
    exact Finset.dvd_prod_of_mem _ hα
  have hcop_prod : IsCoprime ((Polynomial.X - Polynomial.C (α : K)) ^ m)
      (∏ β ∈ (poleSet f).erase α, (Polynomial.X - Polynomial.C (β : K)) ^ poleOrder f β) := by
    refine IsCoprime.prod_right fun β hβ ↦ ?_
    have hβα : β ≠ α := (Finset.mem_erase.mp hβ).1
    exact IsCoprime.pow (isCoprime_X_sub_C_of_ne (fun h ↦ hβα (Units.ext h.symm)))
  have hdvd_small : (Polynomial.X - Polynomial.C (α : K)) ^ m ∣
      (Polynomial.X - Polynomial.C (α : K)) ^ (m - 1) :=
    hcop_prod.dvd_of_dvd_mul_right (dvd_trans hdvd_pow hdvd_Q)
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_small
    (pow_ne_zero (m - 1) (Polynomial.X_sub_C_ne_zero _))
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg_le
  omega

@[simp]
theorem pfCoeff_zero (α : Kˣ) (k : ℕ) : pfCoeff (0 : RatFunc K) α k = 0 := by
  have h := pfCoeff_unique (f := (0 : RatFunc K)) (S := ∅) (M := 0) (c := fun _ _ ↦ 0)
    (by simp) α k
  simpa using h

theorem pfCoeff_add (f g : RatFunc K) (α : Kˣ) (k : ℕ) :
    pfCoeff (f + g) α k = pfCoeff f α k + pfCoeff g α k := by
  classical
  let S : Finset Kˣ := poleSet f ∪ poleSet g
  let M : ℕ := max ((poleSet f).sup (poleOrder f)) ((poleSet g).sup (poleOrder g))
  have hexpand : ∀ h : RatFunc K, poleSet h ⊆ S →
      (∀ β ∈ poleSet h, poleOrder h β ≤ M) →
      treePart h = ∑ β ∈ S, ∑ m ∈ Finset.Icc 1 M,
        RatFunc.C (pfCoeff h β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m := by
    intro h hS hM
    rw [eq_sum_pfCoeff h]
    have houter : ∑ β ∈ poleSet h, ∑ m ∈ Finset.Icc 1 (poleOrder h β),
        RatFunc.C (pfCoeff h β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m =
        ∑ β ∈ S, ∑ m ∈ Finset.Icc 1 (poleOrder h β),
          RatFunc.C (pfCoeff h β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m := by
      refine Finset.sum_subset hS fun β _ hβ ↦ ?_
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [pfCoeff_eq_zero_of_notMem_poleSet hβ, map_zero, zero_mul]
    rw [houter]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβ : β ∈ poleSet h
    · refine Finset.sum_subset (Finset.Icc_subset_Icc_right (hM β hβ)) fun m _ hm ↦ ?_
      rw [Finset.mem_Icc, not_and_or] at hm
      rcases hm with hm1 | hm2
      · have hm0 : m = 0 := by omega
        subst hm0
        simp
      · rw [pfCoeff_eq_zero_of_poleOrder_lt (by omega), map_zero, zero_mul]
    · have hord0 : poleOrder h β = 0 := (poleOrder_eq_zero_iff h β).mpr hβ
      rw [hord0]
      simp [pfCoeff_eq_zero_of_notMem_poleSet hβ]
  have hf_sum := hexpand f Finset.subset_union_left
    (fun β hβ ↦ le_trans (Finset.le_sup hβ) (le_max_left _ _))
  have hg_sum := hexpand g Finset.subset_union_right
    (fun β hβ ↦ le_trans (Finset.le_sup hβ) (le_max_right _ _))
  have hfg : treePart (f + g) = ∑ β ∈ S, ∑ m ∈ Finset.Icc 1 M,
      RatFunc.C (pfCoeff f β m + pfCoeff g β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m := by
    rw [map_add, hf_sum, hg_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_add, add_mul]
  rw [pfCoeff_unique hfg α k]
  split_ifs with hcond
  · rfl
  · rw [not_and_or] at hcond
    rcases hcond with hαS | hkM
    · have hf0 : pfCoeff f α k = 0 :=
        pfCoeff_eq_zero_of_notMem_poleSet (fun h ↦ hαS (Finset.mem_union_left _ h)) k
      have hg0 : pfCoeff g α k = 0 :=
        pfCoeff_eq_zero_of_notMem_poleSet (fun h ↦ hαS (Finset.mem_union_right _ h)) k
      rw [hf0, hg0, add_zero]
    · rw [Finset.mem_Icc, not_and_or] at hkM
      rcases hkM with hk1 | hk2
      · have hk0 : k = 0 := by omega
        subst hk0
        simp
      · dsimp [M] at hk2
        have hf0 : pfCoeff f α k = 0 := by
          by_cases hαf : α ∈ poleSet f
          · have hlt : poleOrder f α < k := by
              have hle : poleOrder f α ≤
                  max ((poleSet f).sup (poleOrder f)) ((poleSet g).sup (poleOrder g)) :=
                le_trans (Finset.le_sup hαf) (le_max_left _ _)
              omega
            exact pfCoeff_eq_zero_of_poleOrder_lt hlt
          · exact pfCoeff_eq_zero_of_notMem_poleSet hαf k
        have hg0 : pfCoeff g α k = 0 := by
          by_cases hαg : α ∈ poleSet g
          · have hlt : poleOrder g α < k := by
              have hle : poleOrder g α ≤
                  max ((poleSet f).sup (poleOrder f)) ((poleSet g).sup (poleOrder g)) :=
                le_trans (Finset.le_sup hαg) (le_max_right _ _)
              omega
            exact pfCoeff_eq_zero_of_poleOrder_lt hlt
          · exact pfCoeff_eq_zero_of_notMem_poleSet hαg k
        rw [hf0, hg0, add_zero]

theorem pfCoeff_smul (c : K) (f : RatFunc K) (α : Kˣ) (k : ℕ) :
    pfCoeff (c • f) α k = c * pfCoeff f α k := by
  classical
  let S : Finset Kˣ := poleSet f
  let M : ℕ := (poleSet f).sup (poleOrder f)
  have hcf : treePart (c • f) = ∑ β ∈ S, ∑ m ∈ Finset.Icc 1 M,
      RatFunc.C (c * pfCoeff f β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m := by
    rw [map_smul, eq_sum_pfCoeff f, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [Finset.smul_sum]
    have hinner : ∑ m ∈ Finset.Icc 1 (poleOrder f β),
        c • (RatFunc.C (pfCoeff f β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m) =
        ∑ m ∈ Finset.Icc 1 M,
          c • (RatFunc.C (pfCoeff f β m) * (RatFunc.X - RatFunc.C (β : K))⁻¹ ^ m) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Finset.le_sup hβ)) fun m _ hm ↦ ?_
      rw [Finset.mem_Icc, not_and_or] at hm
      rcases hm with hm1 | hm2
      · have hm0 : m = 0 := by omega
        subst hm0
        simp
      · rw [pfCoeff_eq_zero_of_poleOrder_lt (by omega), map_zero, zero_mul, smul_zero]
    rw [hinner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [RatFunc.smul_eq_C_mul, ← mul_assoc, ← map_mul]
  rw [pfCoeff_unique hcf α k]
  split_ifs with hcond
  · rfl
  · rw [not_and_or] at hcond
    rcases hcond with hαS | hkM
    · rw [pfCoeff_eq_zero_of_notMem_poleSet hαS, mul_zero]
    · rw [Finset.mem_Icc, not_and_or] at hkM
      rcases hkM with hk1 | hk2
      · have hk0 : k = 0 := by omega
        subst hk0
        simp
      · by_cases hαS : α ∈ poleSet f
        · rw [pfCoeff_eq_zero_of_poleOrder_lt (lt_of_le_of_lt (Finset.le_sup hαS) (by omega)),
            mul_zero]
        · rw [pfCoeff_eq_zero_of_notMem_poleSet hαS, mul_zero]

theorem pfCoeff_sub (f g : RatFunc K) (α : Kˣ) (k : ℕ) :
    pfCoeff (f - g) α k = pfCoeff f α k - pfCoeff g α k := by
  rw [sub_eq_add_neg, pfCoeff_add, ← neg_one_smul K g, pfCoeff_smul]
  ring

end AlgClosed

section MahlerPoleShift

/-- The denominator of `treePart (σ(f))` is the `p`-expansion of `(treePart f).denom`. -/
lemma denom_treePart_mahlerOp {p : ℕ} (hp : 1 ≤ p) (f : RatFunc K) :
    (treePart (mahlerOp p hp f)).denom = Polynomial.expand K p (treePart f).denom := by
  have hp0 : 0 < p := by omega
  rw [treePart_mahlerOp]
  conv_lhs => rw [← RatFunc.num_div_denom (treePart f)]
  rw [map_div₀, mahlerOp_algebraMap_polynomial, mahlerOp_algebraMap_polynomial]
  refine denom_div_of_monic_of_isCoprime
    ((RatFunc.monic_denom (treePart f)).expand hp0) ?_
  exact (Polynomial.isCoprime_expand (by omega)).mpr (RatFunc.isCoprime_num_denom (treePart f))

/-- Pole membership shifts along `α ↦ α ^ p` under `mahlerOp` for `1 ≤ p`. -/
theorem mem_poleSet_mahlerOp_iff {p : ℕ} (hp : 1 ≤ p) (f : RatFunc K) (α : Kˣ) :
    α ∈ poleSet (mahlerOp p hp f) ↔ α ^ p ∈ poleSet f := by
  rw [mem_poleSet_iff, mem_poleSet_iff, denom_treePart_mahlerOp hp f, Polynomial.expand_eval,
    Units.val_pow_eq_pow_val]

/-- In characteristic zero, the pole order of `α` in `mahlerOp p hp f` equals the pole order of
`α ^ p` in `f` for `1 ≤ p`. -/
theorem poleOrder_mahlerOp [CharZero K] {p : ℕ} (hp : 1 ≤ p) (f : RatFunc K) (α : Kˣ) :
    poleOrder (mahlerOp p hp f) α = poleOrder f (α ^ p) := by
  rw [poleOrder, poleOrder, denom_treePart_mahlerOp hp f, Units.val_pow_eq_pow_val]
  let b := (treePart f).denom
  have hb : b ≠ 0 := RatFunc.denom_ne_zero (treePart f)
  let m := b.rootMultiplicity ((α : K) ^ p)
  obtain ⟨q, hb_eq, hnot_dvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd b hb ((α : K) ^ p)
  have hq_eval : q.eval ((α : K) ^ p) ≠ 0 := by
    intro h0
    exact hnot_dvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hexp_b : Polynomial.expand K p b =
      (Polynomial.X ^ p - Polynomial.C ((α : K) ^ p)) ^ m * Polynomial.expand K p q := by
    conv_lhs => rw [hb_eq]
    rw [map_mul, map_pow, map_sub, Polynomial.expand_X, Polynomial.expand_C]
  have hq_exp_ne : Polynomial.expand K p q ≠ 0 := by
    intro h0
    have hev : (Polynomial.expand K p q).eval (α : K) = 0 := by rw [h0, Polynomial.eval_zero]
    rw [Polynomial.expand_eval] at hev
    exact hq_eval hev
  have hq_mult : (Polynomial.expand K p q).rootMultiplicity (α : K) = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero ?_
    rw [Polynomial.IsRoot.def, Polynomial.expand_eval]
    exact hq_eval
  let linP : K[X] := Polynomial.X ^ p - Polynomial.C ((α : K) ^ p)
  have hlinP_ne : linP ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    omega
  have hlinP_mult : linP.rootMultiplicity (α : K) = 1 := by
    have hpos : 1 ≤ linP.rootMultiplicity (α : K) := by
      rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Polynomial.rootMultiplicity_pos hlinP_ne]
      simp [linP]
    have hle : linP.rootMultiplicity (α : K) ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ linP.rootMultiplicity (α : K) := by omega
      have hdvd2 : (Polynomial.X - Polynomial.C (α : K)) ^ 2 ∣ linP :=
        dvd_trans (pow_dvd_pow _ h2) (Polynomial.pow_rootMultiplicity_dvd linP (α : K))
      obtain ⟨R, hR⟩ := hdvd2
      have hderiv_dvd : Polynomial.X - Polynomial.C (α : K) ∣ Polynomial.derivative linP := by
        rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
      have hderiv_eval : (Polynomial.derivative linP).eval (α : K) = 0 :=
        Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hderiv_dvd (by simp)
      have hderiv_val : (Polynomial.derivative linP).eval (α : K) =
          (p : K) * (α : K) ^ (p - 1) := by
        dsimp [linP]
        rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
          sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
      rw [hderiv_val] at hderiv_eval
      have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hpK (pow_ne_zero _ α.ne_zero) hderiv_eval
    omega
  have hpow_mult : ∀ k : ℕ, (linP ^ k).rootMultiplicity (α : K) = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hlinP_ne) hlinP_ne),
        ih, hlinP_mult]
  rw [hexp_b, Polynomial.rootMultiplicity_mul
    (mul_ne_zero (pow_ne_zero m hlinP_ne) hq_exp_ne), hpow_mult m, hq_mult, add_zero]

end MahlerPoleShift

end PartialFractions

attribute [nolint defsWithUnderscore]
  IsTreeRatFunc laurentPart treePart poleSet poleOrder pfCoeff

end Papers.arxiv_2202_09805
