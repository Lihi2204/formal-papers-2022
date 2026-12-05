module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs

import PaperLib.Analysis.SpecialFunctions.GammaBatir
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi

/-!
# ANOVA-Type Jacobi Polynomial Space and Dimension Estimates

This module formalizes Section 3 and Table 1 of `arXiv:2208.02891` under standard Lean axioms:
orthonormality and completeness of the ANOVA-type multivariate symmetric Jacobi basis
`Φ_{u, k}^{(α)}` in `L²([-1, 1]^d, w_α)` (Lemma 3), linear independence of `Φ_k^{(α)}`, exact
dimension formulas `M_{N,m,d} = ∑_{k=0}^m C(d, k) C(N, k)` and upper bounds for `𝒫_{N,m,d}`
(Proposition 2 and Remark 1), and the Example 1 space dimensions from Table 1.

In Proposition 2, Branch 2 (`MDim_le_of_le_half_max`) requires `2 * m ≤ max d N` rather than
only `min d N / 2 ≤ m < min d N`, since the underlying binomial tail bound
`∑_{k=0}^m C(n, k) ≤ n^n / (m^m (n - m)^{n - m})` holds for `m ≤ n / 2` and can fail for
`m > n / 2` (for instance `d = N = 8, m = 7`).

## Main declarations

* `Papers.arxiv_2208_02891.ae_eq_anovaProdPoly_anovaBasisVec`,
  `memLp_two_anovaProdPoly`, `weightedL2Inner_anovaProdPoly`: `L²` representative identity and
  orthonormality of the multivariate ANOVA Jacobi polynomials `anovaProdPoly`.
* `Papers.arxiv_2208_02891.anovaHilbertBasis`, `orthonormal_anovaBasisVec`,
  `dense_span_anovaBasisVec`, `set_univ_eq_zero_union_biUnion_FSet`,
  `linearIndependent_anovaProdPoly`: Hilbert basis of `L²(I^d, w_α)`, ANOVA support partition,
  and algebraic linear independence (Lemma 3).
* `Papers.arxiv_2208_02891.card_KNpFinset`, `card_KNmdFinset`,
  `finrank_anovaPolySpace`, `finrank_anovaPolyLpSpace`: exact dimension `M_{N,m,d}` of
  `𝒫_{N,m,d}` (Proposition 2, first part).
* `Papers.arxiv_2208_02891.MDim_le_of_le_half_min`, `MDim_le_of_le_half_max`,
  `MDim_eq_add_choose_of_eq_min`, `MDim_le_of_eq_min`: Gamma–Batir, binomial-tail, and
  Chu–Vandermonde dimension bounds (Proposition 2, second part).
* `Papers.arxiv_2208_02891.mem_KNmdFinset_self_iff`, `MDim_self_eq_add_choose`,
  `MDim_example1_d4`, `MDim_example1_d6`: total-degree reduction (Remark 1) and Table 1
  dimensions (Example 1).
-/

public section

namespace Papers.arxiv_2208_02891

open scoped BigOperators InnerProductSpace
open MeasureTheory Polynomial

noncomputable section

/-! ### 1. Orthonormality and Completeness of the ANOVA Jacobi Basis (Lemma 3) -/

/-- Each Hilbert basis vector `anovaBasisVec hα k` agrees `prodJacobiMeasure d α`-a.e. with
`anovaProdPoly d α k`. -/
theorem ae_eq_anovaProdPoly_anovaBasisVec {d : ℕ} {α : ℝ} (hα : -1 < α)
    (k : Fin d → ℕ) :
    (anovaBasisVec (d := d) hα k : (Fin d → ℝ) → ℝ) =ᵐ[prodJacobiMeasure d α]
      anovaProdPoly d α k := by
  let _ : ∀ _ : Fin d, IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  have hpi := TauCeti.coeFn_piHilbertBasis
    (fun _ : Fin d ↦ Polynomial.jacobiHilbertBasis ℝ hα hα) k
  have hcoord : ∀ i : Fin d, ∀ᵐ x ∂(prodJacobiMeasure d α),
      (Polynomial.jacobiHilbertBasis ℝ hα hα (k i)) (x i) =
        (pTilde α (k i)).eval (x i) := by
    intro i
    have h1 : ⇑(Polynomial.jacobiHilbertBasis ℝ hα hα (k i)) =ᵐ[Polynomial.jacobiMeasure α α]
        fun t ↦ (pTilde α (k i)).eval t := by
      simpa [pTilde_def] using Polynomial.coeFn_jacobiHilbertBasis ℝ hα hα (k i)
    have hqmp := MeasureTheory.Measure.quasiMeasurePreserving_eval
      (fun _ : Fin d ↦ Polynomial.jacobiMeasure α α) i
    rw [prodJacobiMeasure_def]
    exact hqmp.ae h1
  have hall := ae_all_iff.mpr hcoord
  have hpi' : ⇑(anovaBasisVec (d := d) hα k) =ᵐ[prodJacobiMeasure d α]
      fun x : Fin d → ℝ ↦
        ∏ i : Fin d, (Polynomial.jacobiHilbertBasis ℝ hα hα (k i)) (x i) := by
    rw [anovaBasisVec_def]
    exact hpi
  filter_upwards [hpi', hall] with x hx1 hx2
  rw [hx1, anovaProdPoly_def]
  exact Finset.prod_congr rfl fun i _ ↦ hx2 i

/-- `anovaProdPoly d α k` belongs to `L²(prodJacobiMeasure d α)`. -/
theorem memLp_two_anovaProdPoly {d : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin d → ℕ) :
    MemLp (anovaProdPoly d α k) 2 (prodJacobiMeasure d α) :=
  (Lp.memLp (anovaBasisVec (d := d) hα k)).ae_eq (ae_eq_anovaProdPoly_anovaBasisVec hα k)

/-- Orthonormality of `anovaProdPoly` under `weightedL2Inner d α` (Lemma 3, Cases 1–3). -/
theorem weightedL2Inner_anovaProdPoly {d : ℕ} {α : ℝ} (hα : -1 < α) (k l : Fin d → ℕ) :
    weightedL2Inner d α (anovaProdPoly d α k) (anovaProdPoly d α l) =
      if k = l then 1 else 0 := by
  let _ : ∀ _ : Fin d, IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  rw [weightedL2Inner_def, prodJacobiMeasure_def]
  have hprod_eq : (fun x : Fin d → ℝ ↦ anovaProdPoly d α k x * anovaProdPoly d α l x) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d,
        (pTilde α (k i)).eval (x i) * (pTilde α (l i)).eval (x i) := by
    ext x
    rw [anovaProdPoly_def, anovaProdPoly_def, ← Finset.prod_mul_distrib]
  rw [hprod_eq, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i t ↦ (pTilde α (k i)).eval t * (pTilde α (l i)).eval t)]
  have hcoord : ∀ i : Fin d,
      ∫ t, (pTilde α (k i)).eval t * (pTilde α (l i)).eval t
          ∂(Polynomial.jacobiMeasure α α) =
        if k i = l i then 1 else 0 := by
    intro i
    simp only [pTilde_def]
    exact Polynomial.integral_orthonormalJacobiPoly_mul_jacobiMeasure hα hα (k i) (l i)
  rw [Finset.prod_congr rfl fun i _ ↦ hcoord i]
  by_cases hkl : k = l
  · subst hkl
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hkl h)]
    have hex : ∃ i : Fin d, k i ≠ l i := by
      by_contra h
      push Not at h
      exact hkl (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (ite_eq_right_iff.mpr fun h ↦ False.elim (hi₀ h))

/-- The ANOVA-indexed Jacobi Hilbert basis of `Lp ℝ 2 (prodJacobiMeasure d α)`. -/
def anovaHilbertBasis {d : ℕ} {α : ℝ} (hα : -1 < α) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (prodJacobiMeasure d α)) :=
  let _ : ∀ _ : Fin d, IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure hα hα
  TauCeti.piHilbertBasis (fun _ : Fin d ↦ Polynomial.jacobiHilbertBasis ℝ hα hα)

/-- Unfolding equation for `anovaHilbertBasis`. -/
theorem anovaHilbertBasis_def {d : ℕ} {α : ℝ} (hα : -1 < α) :
    anovaHilbertBasis (d := d) hα =
      let _ : ∀ _ : Fin d, IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
        fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure hα hα
      TauCeti.piHilbertBasis (fun _ : Fin d ↦ Polynomial.jacobiHilbertBasis ℝ hα hα) := by
  unfold anovaHilbertBasis
  rfl

/-- Evaluation of `anovaHilbertBasis hα` at `k` equals `anovaBasisVec hα k`. -/
@[simp]
theorem anovaHilbertBasis_apply {d : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin d → ℕ) :
    anovaHilbertBasis (d := d) hα k = anovaBasisVec (d := d) hα k := by
  rw [anovaHilbertBasis_def, anovaBasisVec_def]
  dsimp only
  congr

/-- The family `anovaBasisVec hα` is orthonormal in `Lp ℝ 2 (prodJacobiMeasure d α)`. -/
theorem orthonormal_anovaBasisVec {d : ℕ} {α : ℝ} (hα : -1 < α) :
    Orthonormal ℝ (anovaBasisVec (d := d) hα) := by
  have hfun : anovaBasisVec (d := d) hα = ⇑(anovaHilbertBasis (d := d) hα) :=
    funext fun k ↦ (anovaHilbertBasis_apply hα k).symm
  rw [hfun]
  exact (anovaHilbertBasis (d := d) hα).orthonormal

/-- The topological closure of the span of `anovaBasisVec hα` is the whole space. -/
theorem topologicalClosure_span_anovaBasisVec_eq_top {d : ℕ} {α : ℝ} (hα : -1 < α) :
    (Submodule.span ℝ (Set.range (anovaBasisVec (d := d) hα))).topologicalClosure = ⊤ := by
  have hfun : anovaBasisVec (d := d) hα = ⇑(anovaHilbertBasis (d := d) hα) :=
    funext fun k ↦ (anovaHilbertBasis_apply hα k).symm
  rw [hfun]
  exact (anovaHilbertBasis (d := d) hα).dense_span

/-- The linear span of `anovaBasisVec hα` is dense in `Lp ℝ 2 (prodJacobiMeasure d α)`. -/
theorem dense_span_anovaBasisVec {d : ℕ} {α : ℝ} (hα : -1 < α) :
    Dense (Submodule.span ℝ (Set.range (anovaBasisVec (d := d) hα)) :
      Set (Lp ℝ 2 (prodJacobiMeasure d α))) := by
  rw [dense_iff_closure_eq]
  simpa [Submodule.topologicalClosure_coe] using
    congrArg SetLike.coe (topologicalClosure_span_anovaBasisVec_eq_top (d := d) hα)

/-- Distinct ANOVA support subsets give disjoint sets `FSet d u`. -/
theorem disjoint_FSet_of_ne {d : ℕ} {u v : Finset (Fin d)} (huv : u ≠ v) :
    Disjoint (FSet d u) (FSet d v) := by
  rw [Set.disjoint_left]
  intro k hku hkv
  rw [mem_FSet_iff] at hku hkv
  exact huv (hku.symm.trans hkv)

/-- The zero multi-index does not belong to `FSet d u` when `u ≠ ∅`. -/
theorem zero_notMem_FSet_of_ne_empty {d : ℕ} {u : Finset (Fin d)} (hu : u ≠ ∅) :
    (0 : Fin d → ℕ) ∉ FSet d u := by
  intro h0
  rw [mem_FSet_iff, Function.coeffSupp_zero] at h0
  exact hu h0.symm

/-- Decomposition of `Fin d → ℕ` into `{0}` and the disjoint union of `FSet d u` for nonempty
`u ⊆ Finset.univ`. -/
theorem set_univ_eq_zero_union_biUnion_FSet (d : ℕ) :
    (Set.univ : Set (Fin d → ℕ)) =
      {(0 : Fin d → ℕ)} ∪ ⋃ u ∈ (Finset.univ.erase (∅ : Finset (Fin d))), FSet d u := by
  ext k
  simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_erase, Finset.mem_univ, and_true, mem_FSet_iff, true_iff]
  by_cases hk : Function.coeffSupp k = ∅
  · left
    exact (Function.coeffSupp_eq_empty_iff k).mp hk
  · right
    exact ⟨Function.coeffSupp k, hk, rfl⟩

/-- Linearity of the Bochner integral over finite sums. -/
private theorem integral_finset_sum_fun {d : ℕ} {ι : Type*} (s : Finset ι)
    {μ : Measure (Fin d → ℝ)} {f : ι → (Fin d → ℝ) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hmain : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
        have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
          fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        obtain ⟨hint_s, heq_s⟩ := ih hs_int
        simp_rw [Finset.sum_insert ha]
        refine ⟨ha_int.add hint_s, ?_⟩
        rw [integral_add ha_int hint_s, heq_s]
  exact hmain.2

/-- The multivariate ANOVA Jacobi polynomials `anovaProdPoly d α k` are linearly independent over
`ℝ`. -/
theorem linearIndependent_anovaProdPoly (d : ℕ) {α : ℝ} (hα : -1 < α) :
    LinearIndependent ℝ (fun k : Fin d → ℕ ↦ anovaProdPoly d α k) := by
  rw [linearIndependent_iff']
  intro s c hc j hj
  have hint : ∀ k ∈ s, Integrable (fun x : Fin d → ℝ ↦
      (c k * anovaProdPoly d α k x) * anovaProdPoly d α j x) (prodJacobiMeasure d α) := by
    intro k _
    have hmul := (memLp_two_anovaProdPoly hα k).integrable_mul (memLp_two_anovaProdPoly hα j)
    simpa [mul_assoc] using hmul.const_mul (c k)
  have hzero : ∫ x : Fin d → ℝ,
      (∑ k ∈ s, c k * anovaProdPoly d α k x) * anovaProdPoly d α j x
        ∂(prodJacobiMeasure d α) = 0 := by
    have hfx : ∀ x : Fin d → ℝ,
        (∑ k ∈ s, c k * anovaProdPoly d α k x) * anovaProdPoly d α j x = 0 := by
      intro x
      have hx := congrFun hc x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      rw [hx, zero_mul]
    simp [hfx]
  have hsum : ∫ x : Fin d → ℝ,
      (∑ k ∈ s, c k * anovaProdPoly d α k x) * anovaProdPoly d α j x
        ∂(prodJacobiMeasure d α) =
      ∑ k ∈ s, c k * weightedL2Inner d α (anovaProdPoly d α k) (anovaProdPoly d α j) := by
    simp only [Finset.sum_mul]
    rw [integral_finset_sum_fun s hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_assoc, weightedL2Inner_def]
    exact integral_const_mul (c k) _
  rw [hsum] at hzero
  have hdelta : ∑ k ∈ s, c k * weightedL2Inner d α (anovaProdPoly d α k) (anovaProdPoly d α j) =
      c j := by
    calc
      ∑ k ∈ s, c k * weightedL2Inner d α (anovaProdPoly d α k) (anovaProdPoly d α j)
        = ∑ k ∈ s, c k * (if k = j then 1 else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [weightedL2Inner_anovaProdPoly hα k j]
      _ = ∑ k ∈ s, (if k = j then c k else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      _ = c j := by simp [hj]
  linarith

/-! ### 2. Dimension of `𝒫_{N,m,d}` and Upper Bounds (Proposition 2 and Remark 1) -/

/-- Hockey-stick identity: `∑_{m=0}^{N-1} C(m, p) = C(N, p + 1)`. -/
private theorem sum_range_choose_eq (N p : ℕ) :
    ∑ m ∈ Finset.range N, m.choose p = N.choose (p + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

/-- Count of multi-indices with exact support `u` and `ℓ¹` norm at most `N`. -/
private theorem card_filter_coeffSupp_eq {d : ℕ} (u : Finset (Fin d)) (N : ℕ) :
    ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter
        fun k ↦ Function.coeffSupp k = u ∧ ∑ i : Fin d, k i ≤ N).card =
      N.choose u.card := by
  induction u using Finset.induction generalizing N with
  | empty =>
      have hset : (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter
          (fun k ↦ Function.coeffSupp k = (∅ : Finset (Fin d)) ∧ ∑ i : Fin d, k i ≤ N) =
          {(0 : Fin d → ℕ)} := by
        ext k
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Function.coeffSupp_eq_empty_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hk0, _⟩
          exact hk0
        · rintro rfl
          refine ⟨fun _ ↦ Nat.zero_lt_succ N, rfl, by simp⟩
      rw [hset, Finset.card_singleton, Finset.card_empty, Nat.choose_zero_right]
  | insert a u ha ih =>
      let S := (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter
        fun k ↦ Function.coeffSupp k = insert a u ∧ ∑ i : Fin d, k i ≤ N
      have hcard : S.card =
          ∑ r ∈ Finset.Icc 1 N, (S.filter fun k ↦ k a = r).card := by
        refine Finset.card_eq_sum_card_fiberwise fun k hk ↦ ?_
        dsimp only [S] at hk
        simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_range] at hk
        simp only [Finset.mem_coe, Finset.mem_Icc]
        have ha_mem : a ∈ Function.coeffSupp k := by
          rw [hk.2.1]
          exact Finset.mem_insert_self a u
        rw [Function.mem_coeffSupp_iff] at ha_mem
        exact ⟨Nat.pos_of_ne_zero ha_mem,
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans hk.2.2⟩
      have hfiber : ∀ r ∈ Finset.Icc 1 N,
          (S.filter fun k ↦ k a = r).card = (N - r).choose u.card := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        let T := (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N - r + 1)).filter
          fun k' ↦ Function.coeffSupp k' = u ∧ ∑ i : Fin d, k' i ≤ N - r
        have hcard_eq : (S.filter fun k ↦ k a = r).card = T.card := by
          refine Finset.card_bij (fun k _ ↦ Function.update k a 0) ?_ ?_ ?_
          · intro k hk
            dsimp only [S] at hk
            simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hk
            rcases hk with ⟨⟨_, hsupp, hsum⟩, hka⟩
            have hsum' : ∑ i : Fin d, Function.update k a 0 i ≤ N - r := by
              have hsplit := Finset.add_sum_erase Finset.univ k (Finset.mem_univ a)
              have hsplit' :=
                Finset.add_sum_erase Finset.univ (Function.update k a 0) (Finset.mem_univ a)
              have heq_erase :
                  ∑ i ∈ Finset.univ.erase a, Function.update k a 0 i =
                    ∑ i ∈ Finset.univ.erase a, k i :=
                Finset.sum_congr rfl fun i hi ↦
                  Function.update_of_ne (Finset.ne_of_mem_erase hi) 0 k
              rw [Function.update_self, zero_add, heq_erase] at hsplit'
              rw [hka] at hsplit
              omega
            have hsupp' : Function.coeffSupp (Function.update k a 0) = u := by
              ext i
              rw [Function.mem_coeffSupp_iff]
              by_cases hi : i = a
              · subst hi
                rw [Function.update_self]
                exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h ha⟩
              · rw [Function.update_of_ne hi 0 k, ← Function.mem_coeffSupp_iff, hsupp,
                  Finset.mem_insert, or_iff_right hi]
            dsimp only [T]
            simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
            refine ⟨fun i ↦ Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)).trans hsum'), hsupp', hsum'⟩
          · intro k₁ hk₁ k₂ hk₂ hupd
            simp only [Finset.mem_filter] at hk₁ hk₂
            ext i
            by_cases hi : i = a
            · subst hi; rw [hk₁.2, hk₂.2]
            · have := congrFun hupd i
              simpa [Function.update_of_ne hi] using this
          · intro k' hk'
            dsimp only [T] at hk'
            simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hk'
            rcases hk' with ⟨_, hsupp', hsum'⟩
            have hka0 : k' a = 0 := by
              by_contra hne
              have hmem : a ∈ Function.coeffSupp k' := (Function.mem_coeffSupp_iff k' a).2 hne
              rw [hsupp'] at hmem
              exact ha hmem
            refine ⟨Function.update k' a r, ?_, ?_⟩
            · have hsum : ∑ i : Fin d, Function.update k' a r i ≤ N := by
                have hsplit := Finset.add_sum_erase Finset.univ k' (Finset.mem_univ a)
                have hsplit' :=
                  Finset.add_sum_erase Finset.univ (Function.update k' a r) (Finset.mem_univ a)
                have heq_erase :
                    ∑ i ∈ Finset.univ.erase a, Function.update k' a r i =
                      ∑ i ∈ Finset.univ.erase a, k' i :=
                  Finset.sum_congr rfl fun i hi ↦
                    Function.update_of_ne (Finset.ne_of_mem_erase hi) r k'
                rw [Function.update_self, heq_erase] at hsplit'
                rw [hka0, zero_add] at hsplit
                omega
              have hsupp : Function.coeffSupp (Function.update k' a r) = insert a u := by
                ext i
                rw [Function.mem_coeffSupp_iff, Finset.mem_insert]
                by_cases hi : i = a
                · subst hi
                  simp [show r ≠ 0 by omega]
                · rw [Function.update_of_ne hi r k', ← Function.mem_coeffSupp_iff, hsupp']
                  simp [hi]
              dsimp only [S]
              simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
              refine ⟨⟨fun i ↦ Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i)).trans hsum), hsupp, hsum⟩, Function.update_self a r k'⟩
            · ext i
              by_cases hi : i = a
              · subst hi; simp [hka0]
              · simp [Function.update_of_ne hi]
        rw [hcard_eq, ih (N - r)]
      rw [hcard, Finset.sum_congr rfl hfiber, Finset.card_insert_of_notMem ha]
      have hreindex :
          ∑ r ∈ Finset.Icc 1 N, (N - r).choose u.card =
            ∑ m ∈ Finset.range N, m.choose u.card := by
        refine Finset.sum_bij (fun r _ ↦ N - r) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Icc] at hr
          rw [Finset.mem_range]
          omega
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_Icc] at hr₁ hr₂
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hreindex, sum_range_choose_eq]

/-- Exact cardinality of `KNpFinset d N p` (Proposition 2 building block). -/
theorem card_KNpFinset (d N p : ℕ) (_hp : p ≤ N) :
    (KNpFinset d N p).card = d.choose p * N.choose p := by
  have hpart : (KNpFinset d N p).card =
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powersetCard p,
        ((KNpFinset d N p).filter fun k ↦ Function.coeffSupp k = u).card := by
    refine Finset.card_eq_sum_card_fiberwise fun k hk ↦ ?_
    simp only [Finset.mem_coe, mem_KNpFinset_iff] at hk
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hk.1⟩
  have hfiber : ∀ u ∈ (Finset.univ : Finset (Fin d)).powersetCard p,
      ((KNpFinset d N p).filter fun k ↦ Function.coeffSupp k = u).card = N.choose p := by
    intro u hu
    rw [Finset.mem_powersetCard] at hu
    have hset : (KNpFinset d N p).filter (fun k ↦ Function.coeffSupp k = u) =
        (Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).filter
          (fun k ↦ Function.coeffSupp k = u ∧ ∑ i : Fin d, k i ≤ N) := by
      ext k
      simp only [Finset.mem_filter, mem_KNpFinset_iff, Fintype.mem_piFinset, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hsum⟩, rfl⟩
        exact ⟨fun i ↦ Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hsum), rfl, hsum⟩
      · rintro ⟨_, rfl, hsum⟩
        exact ⟨⟨hu.2, hsum⟩, rfl⟩
    rw [hset, card_filter_coeffSupp_eq u N, hu.2]
  rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact cardinality of `KNmdFinset d N m` equals `MDim N m d`. -/
theorem card_KNmdFinset (d N m : ℕ) (hm : m ≤ min d N) :
    (KNmdFinset d N m).card = MDim N m d := by
  have hpart : (KNmdFinset d N m).card =
      ∑ p ∈ Finset.range (m + 1),
        ((KNmdFinset d N m).filter fun k ↦ (Function.coeffSupp k).card = p).card := by
    refine Finset.card_eq_sum_card_fiberwise fun k hk ↦ ?_
    simp only [Finset.mem_coe, mem_KNmdFinset_iff] at hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.1)
  have hfiber : ∀ p ∈ Finset.range (m + 1),
      ((KNmdFinset d N m).filter fun k ↦ (Function.coeffSupp k).card = p).card =
        d.choose p * N.choose p := by
    intro p hp
    rw [Finset.mem_range] at hp
    have hpN : p ≤ N := le_trans (Nat.lt_succ_iff.mp hp) (le_trans hm (min_le_right d N))
    have hset : (KNmdFinset d N m).filter (fun k ↦ (Function.coeffSupp k).card = p) =
        KNpFinset d N p := by
      ext k
      simp only [Finset.mem_filter, mem_KNmdFinset_iff, mem_KNpFinset_iff]
      constructor
      · rintro ⟨⟨_, hsum⟩, hcard⟩
        exact ⟨hcard, hsum⟩
      · rintro ⟨hcard, hsum⟩
        exact ⟨⟨hcard ▸ Nat.lt_succ_iff.mp hp, hsum⟩, hcard⟩
    rw [hset, card_KNpFinset d N p hpN]
  rw [hpart, Finset.sum_congr rfl hfiber, MDim_def]

/-- Dimension of `anovaPolySpace d N m α` equals `MDim N m d` (`eq1:dim` in Proposition 2). -/
theorem finrank_anovaPolySpace (d N m : ℕ) {α : ℝ} (hα : -1 < α) (hm : m ≤ min d N) :
    Module.finrank ℝ (anovaPolySpace d N m α) = MDim N m d := by
  rw [anovaPolySpace_def]
  have himg : (fun k ↦ anovaProdPoly d α k) '' (KNmdFinset d N m : Set (Fin d → ℕ)) =
      Set.range (fun k : KNmdFinset d N m ↦ anovaProdPoly d α k.1) := by
    ext f
    simp
  rw [himg]
  have hli : LinearIndependent ℝ (fun k : KNmdFinset d N m ↦ anovaProdPoly d α k.1) :=
    (linearIndependent_anovaProdPoly d hα).comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_coe, card_KNmdFinset d N m hm]

/-- Dimension of `anovaPolyLpSpace N m hα` in `L²(prodJacobiMeasure d α)` equals `MDim N m d`. -/
theorem finrank_anovaPolyLpSpace (d N m : ℕ) {α : ℝ} (hα : -1 < α) (hm : m ≤ min d N) :
    Module.finrank ℝ (anovaPolyLpSpace (d := d) N m hα) = MDim N m d := by
  rw [anovaPolyLpSpace_def]
  have himg : anovaBasisVec (d := d) hα '' (KNmdFinset d N m : Set (Fin d → ℕ)) =
      Set.range (fun k : KNmdFinset d N m ↦ anovaBasisVec (d := d) hα k.1) := by
    ext f
    simp
  rw [himg]
  have hli : LinearIndependent ℝ (fun k : KNmdFinset d N m ↦ anovaBasisVec (d := d) hα k.1) :=
    (orthonormal_anovaBasisVec hα).linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_coe, card_KNmdFinset d N m hm]

/-- Monotonicity of `k ↦ n.choose k` on `0 ≤ k ≤ n / 2`. -/
private theorem choose_le_choose_of_le_half {n k m : ℕ} (hkm : k ≤ m) (hm : 2 * m ≤ n) :
    n.choose k ≤ n.choose m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction r with
  | zero => simp
  | succ r ih =>
      have hk : k + r < n / 2 := by omega
      have hstep : n.choose (k + r) ≤ n.choose (k + r + 1) :=
        Nat.choose_le_succ_of_lt_half_left hk
      have hih : n.choose k ≤ n.choose (k + r) := ih (by omega)
      calc
        n.choose k ≤ n.choose (k + r) := hih
        _ ≤ n.choose (k + r + 1) := hstep
        _ = n.choose (k + (r + 1)) := by rw [add_assoc]

/-- Gamma–Batir upper bound on the binomial coefficient `(n.choose k : ℝ)` (`eq:combinaison`). -/
private theorem choose_le_batir {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) ≤
      Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((k : ℝ) + 1 / 2) *
        (1 + (k : ℝ) / ((n : ℝ) - k + 1 / 2)) ^ ((n : ℝ) - k + 1 / 2) *
        (((n : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) ^ k := by
  have hfact : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hnk_pos : (0 : ℝ) < (n - k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (n - k))
  have hchoose_eq : (n.choose k : ℝ) =
      Real.Gamma ((n : ℝ) + 1) /
        (Real.Gamma ((k : ℝ) + 1) * Real.Gamma (((n - k : ℕ) : ℝ) + 1)) := by
    simp only [Real.Gamma_nat_eq_factorial]
    rw [← hfact]
    field_simp [hk_pos.ne', hnk_pos.ne']
  have hnum := Real.Gamma_le_batir (x := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hden1 := Real.batir_le_Gamma (x := (k : ℝ)) (by positivity)
  have hden2 := Real.batir_le_Gamma (x := ((n - k : ℕ) : ℝ)) (by positivity)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hn12 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hk12 : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk
  have hnk12 : (0 : ℝ) < (n : ℝ) - k + 1 / 2 := by
    have : 0 ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hL1 : 0 < Real.sqrt (2 * Real.exp 1) *
      (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (div_pos hk12 he) _)
  have hL2 : 0 < Real.sqrt (2 * Real.exp 1) *
      ((((n - k : ℕ) : ℝ) + 1 / 2) / Real.exp 1) ^ (((n - k : ℕ) : ℝ) + 1 / 2) := by
    rw [hnk_cast]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (div_pos hnk12 he) _)
  have hdiv : (n.choose k : ℝ) ≤
      (Real.sqrt (2 * Real.pi) * (((n : ℝ) + 1 / 2) / Real.exp 1) ^ ((n : ℝ) + 1 / 2)) /
        ((Real.sqrt (2 * Real.exp 1) *
            (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2)) *
          (Real.sqrt (2 * Real.exp 1) *
            ((((n - k : ℕ) : ℝ) + 1 / 2) / Real.exp 1) ^ (((n - k : ℕ) : ℝ) + 1 / 2))) := by
    rw [hchoose_eq]
    exact div_le_div₀ (by positivity) hnum (mul_pos hL1 hL2)
      (mul_le_mul hden1 hden2 hL2.le (by positivity))
  refine hdiv.trans_eq ?_
  rw [hnk_cast]
  have h1 : Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 * Real.exp 1) = 2 * Real.exp 1 :=
    Real.mul_self_sqrt (by positivity)
  have hpow_n : (((n : ℝ) + 1 / 2) / Real.exp 1) ^ ((n : ℝ) + 1 / 2) =
      ((n : ℝ) + 1 / 2) ^ ((n : ℝ) + 1 / 2) / (Real.exp 1) ^ ((n : ℝ) + 1 / 2) :=
    Real.div_rpow hn12.le he.le _
  have hpow_k : (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) =
      ((k : ℝ) + 1 / 2) ^ ((k : ℝ) + 1 / 2) / (Real.exp 1) ^ ((k : ℝ) + 1 / 2) :=
    Real.div_rpow hk12.le he.le _
  have hpow_nk : (((n : ℝ) - k + 1 / 2) / Real.exp 1) ^ ((n : ℝ) - k + 1 / 2) =
      ((n : ℝ) - k + 1 / 2) ^ ((n : ℝ) - k + 1 / 2) / (Real.exp 1) ^ ((n : ℝ) - k + 1 / 2) :=
    Real.div_rpow hnk12.le he.le _
  have hexp_e : (Real.exp 1) ^ ((k : ℝ) + 1 / 2) * (Real.exp 1) ^ ((n : ℝ) - k + 1 / 2) =
      (Real.exp 1) ^ ((n : ℝ) + 1 / 2) * Real.sqrt (Real.exp 1) := by
    rw [← Real.rpow_add he, Real.sqrt_eq_rpow, ← Real.rpow_add he]
    congr 1
    ring
  have hnum_split : ((n : ℝ) + 1 / 2) ^ ((n : ℝ) + 1 / 2) =
      ((n : ℝ) + 1 / 2) ^ ((n : ℝ) - k + 1 / 2) * ((n : ℝ) + 1 / 2) ^ (k : ℝ) := by
    rw [← Real.rpow_add hn12]
    congr 1
    ring
  have hk_split : ((k : ℝ) + 1 / 2) ^ ((k : ℝ) + 1 / 2) =
      ((k : ℝ) + 1 / 2) ^ (k : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk12]
  have hfront : Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp 1) / (2 * Real.exp 1) =
      Real.sqrt (Real.pi / (2 * Real.exp 1)) := by
    have hsq_e : Real.sqrt (Real.exp 1) * Real.sqrt (Real.exp 1) = Real.exp 1 :=
      Real.mul_self_sqrt he.le
    have hsq_2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hnum_s : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have hden_s : Real.sqrt (Real.pi / (2 * Real.exp 1)) =
        Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt (Real.exp 1)) := by
      rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_mul (by norm_num)]
    rw [hnum_s, hden_s]
    have hne_s2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hne_se : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr he).ne'
    calc
      Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (Real.exp 1) / (2 * Real.exp 1)
        = (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (Real.exp 1)) /
            ((Real.sqrt 2 * Real.sqrt 2) *
              (Real.sqrt (Real.exp 1) * Real.sqrt (Real.exp 1))) := by
              rw [hsq_2, hsq_e]
      _ = Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt (Real.exp 1)) := by
          field_simp [hne_s2, hne_se]
  have hterm1 : (1 + (k : ℝ) / ((n : ℝ) - k + 1 / 2)) ^ ((n : ℝ) - k + 1 / 2) =
      ((n : ℝ) + 1 / 2) ^ ((n : ℝ) - k + 1 / 2) /
        ((n : ℝ) - k + 1 / 2) ^ ((n : ℝ) - k + 1 / 2) := by
    have hbase : 1 + (k : ℝ) / ((n : ℝ) - k + 1 / 2) =
        ((n : ℝ) + 1 / 2) / ((n : ℝ) - k + 1 / 2) := by
      rw [one_add_div hnk12.ne']
      congr 1
      ring
    rw [hbase, Real.div_rpow hn12.le hnk12.le]
  have hterm2 : (((n : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) ^ k =
      ((n : ℝ) + 1 / 2) ^ (k : ℝ) / ((k : ℝ) + 1 / 2) ^ (k : ℝ) := by
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) + 1 / 2) k,
      ← Real.rpow_natCast ((k : ℝ) + 1 / 2) k]
  rw [hpow_n, hpow_k, hpow_nk, hterm1, hterm2]
  have h1' : (Real.sqrt (2 * Real.exp 1) *
        (((k : ℝ) + 1 / 2) ^ ((k : ℝ) + 1 / 2) / (Real.exp 1) ^ ((k : ℝ) + 1 / 2))) *
      (Real.sqrt (2 * Real.exp 1) *
        (((n : ℝ) - k + 1 / 2) ^ ((n : ℝ) - k + 1 / 2) /
          (Real.exp 1) ^ ((n : ℝ) - k + 1 / 2))) =
      (2 * Real.exp 1) *
        (((k : ℝ) + 1 / 2) ^ (k : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2) *
          ((n : ℝ) - k + 1 / 2) ^ ((n : ℝ) - k + 1 / 2)) /
        ((Real.exp 1) ^ ((n : ℝ) + 1 / 2) * Real.sqrt (Real.exp 1)) := by
    rw [← hk_split, ← hexp_e]
    calc
      (Real.sqrt (2 * Real.exp 1) *
          (((k : ℝ) + 1 / 2) ^ ((k : ℝ) + 1 / 2) / (Real.exp 1) ^ ((k : ℝ) + 1 / 2))) *
        (Real.sqrt (2 * Real.exp 1) *
          (((n : ℝ) - k + 1 / 2) ^ ((n : ℝ) - k + 1 / 2) /
            (Real.exp 1) ^ ((n : ℝ) - k + 1 / 2)))
        = (Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 * Real.exp 1)) *
            (((k : ℝ) + 1 / 2) ^ ((k : ℝ) + 1 / 2) *
              ((n : ℝ) - k + 1 / 2) ^ ((n : ℝ) - k + 1 / 2)) /
            ((Real.exp 1) ^ ((k : ℝ) + 1 / 2) * (Real.exp 1) ^ ((n : ℝ) - k + 1 / 2)) := by
              ring
      _ = _ := by rw [h1]
  rw [h1', hnum_split]
  have hne_en : (Real.exp 1) ^ ((n : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos he _).ne'
  have hne_se : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr he).ne'
  have hne_k : ((k : ℝ) + 1 / 2) ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk12 _).ne'
  have hne_sk : Real.sqrt ((k : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr hk12).ne'
  have hne_nk : ((n : ℝ) - k + 1 / 2) ^ ((n : ℝ) - k + 1 / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hnk12 _).ne'
  rw [← hfront]
  field_simp [hne_en, hne_se, hne_k, hne_sk, hne_nk]

/-- Proposition 2, Branch 1 (`lm:DimOrder`, `m ≤ min(d, N) / 2`). -/
theorem MDim_le_of_le_half_min {N m d : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ min d N) :
    (MDim N m d : ℝ) ≤
      (Real.pi / Real.exp 1) *
        (1 + (m : ℝ) / ((min d N : ℝ) - m + 1 / 2)) ^ (2 * ((max d N : ℝ) - m + 1 / 2)) *
        (((max d N : ℝ) + 1 / 2) / (m + 1 / 2)) ^ (2 * m) := by
  have hm_d : 2 * m ≤ d := le_trans hm2 (min_le_left d N)
  have hm_N : 2 * m ≤ N := le_trans hm2 (min_le_right d N)
  have hsum_nat : MDim N m d ≤ (m + 1) * (d.choose m * N.choose m) := by
    rw [MDim_def]
    calc
      ∑ k ∈ Finset.range (m + 1), d.choose k * N.choose k
        ≤ ∑ _k ∈ Finset.range (m + 1), d.choose m * N.choose m := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact Nat.mul_le_mul (choose_le_choose_of_le_half hkm hm_d)
            (choose_le_choose_of_le_half hkm hm_N)
      _ = (m + 1) * (d.choose m * N.choose m) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum_real : (MDim N m d : ℝ) ≤ ((m : ℝ) + 1) * (d.choose m : ℝ) * (N.choose m : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hsum_nat
    push_cast at this
    linarith
  have hd_batir := choose_le_batir (n := d) (k := m) (by omega)
  have hN_batir := choose_le_batir (n := N) (k := m) (by omega)
  have hm_le_d : (m : ℝ) ≤ d := Nat.cast_le.mpr (by omega)
  have hm_le_N : (m : ℝ) ≤ N := Nat.cast_le.mpr (by omega)
  have hd_pos : 0 < (d : ℝ) - m + 1 / 2 := by linarith
  have hN_pos : 0 < (N : ℝ) - m + 1 / 2 := by linarith
  have hbd_prod : ((m : ℝ) + 1) * (d.choose m : ℝ) * (N.choose m : ℝ) ≤
      ((m : ℝ) + 1) *
        (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2) *
          (1 + (m : ℝ) / ((d : ℝ) - m + 1 / 2)) ^ ((d : ℝ) - m + 1 / 2) *
          (((d : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m) *
        (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2) *
          (1 + (m : ℝ) / ((N : ℝ) - m + 1 / 2)) ^ ((N : ℝ) - m + 1 / 2) *
          (((N : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m) := by
    have hrhs_nn : 0 ≤ Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2) *
        (1 + (m : ℝ) / ((d : ℝ) - m + 1 / 2)) ^ ((d : ℝ) - m + 1 / 2) *
        (((d : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m := by positivity
    calc
      ((m : ℝ) + 1) * (d.choose m : ℝ) * (N.choose m : ℝ)
        = ((m : ℝ) + 1) * ((d.choose m : ℝ) * (N.choose m : ℝ)) := by ring
      _ ≤ ((m : ℝ) + 1) *
          ((Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2) *
            (1 + (m : ℝ) / ((d : ℝ) - m + 1 / 2)) ^ ((d : ℝ) - m + 1 / 2) *
            (((d : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m) *
          (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2) *
            (1 + (m : ℝ) / ((N : ℝ) - m + 1 / 2)) ^ ((N : ℝ) - m + 1 / 2) *
            (((N : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hd_batir hN_batir (Nat.cast_nonneg _) hrhs_nn) (by positivity)
      _ = _ := by ring
  have hfront : ((m : ℝ) + 1) *
      (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2)) *
      (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2)) ≤
      Real.pi / Real.exp 1 := by
    have hpe : 0 ≤ Real.pi / (2 * Real.exp 1) := by positivity
    have hm12 : 0 < (m : ℝ) + 1 / 2 := by positivity
    have hsq1 : Real.sqrt (Real.pi / (2 * Real.exp 1)) *
        Real.sqrt (Real.pi / (2 * Real.exp 1)) = Real.pi / (2 * Real.exp 1) :=
      Real.mul_self_sqrt hpe
    have hsq2 : Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) = (m : ℝ) + 1 / 2 :=
      Real.mul_self_sqrt hm12.le
    have hrew : ((m : ℝ) + 1) *
        (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2)) *
        (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2)) =
        (Real.pi / Real.exp 1) * (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) := by
      rw [mul_assoc ((m : ℝ) + 1), div_mul_div_comm, hsq1, hsq2]
      field_simp [Real.exp_ne_zero, hm12.ne']
    rw [hrew]
    have hratio : ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    exact mul_le_of_le_one_right (by positivity) hratio
  have hmin_le_d : (min d N : ℝ) ≤ d := min_le_left (d : ℝ) N
  have hmin_le_N : (min d N : ℝ) ≤ N := min_le_right (d : ℝ) N
  have hd_le_max : (d : ℝ) ≤ (max d N : ℝ) := le_max_left (d : ℝ) N
  have hN_le_max : (N : ℝ) ≤ (max d N : ℝ) := le_max_right (d : ℝ) N
  have hm_le_min : (m : ℝ) ≤ (min d N : ℝ) := by exact_mod_cast (by omega : m ≤ min d N)
  have hmin_pos : 0 < (min d N : ℝ) - m + 1 / 2 := by linarith
  have hbase_d : 1 + (m : ℝ) / ((d : ℝ) - m + 1 / 2) ≤
      1 + (m : ℝ) / ((min d N : ℝ) - m + 1 / 2) := by gcongr
  have hbase_N : 1 + (m : ℝ) / ((N : ℝ) - m + 1 / 2) ≤
      1 + (m : ℝ) / ((min d N : ℝ) - m + 1 / 2) := by gcongr
  have hbase1 : 1 ≤ 1 + (m : ℝ) / ((min d N : ℝ) - m + 1 / 2) := by
    have : 0 ≤ (m : ℝ) / ((min d N : ℝ) - m + 1 / 2) := by positivity
    linarith
  have hpow1_d : (1 + (m : ℝ) / ((d : ℝ) - m + 1 / 2)) ^ ((d : ℝ) - m + 1 / 2) ≤
      (1 + (m : ℝ) / ((min d N : ℝ) - m + 1 / 2)) ^ ((max d N : ℝ) - m + 1 / 2) := by
    have ha := Real.rpow_le_rpow (by positivity) hbase_d hd_pos.le
    have hb := Real.rpow_le_rpow_of_exponent_le hbase1
      (by linarith : (d : ℝ) - m + 1 / 2 ≤ (max d N : ℝ) - m + 1 / 2)
    exact ha.trans hb
  have hpow1_N : (1 + (m : ℝ) / ((N : ℝ) - m + 1 / 2)) ^ ((N : ℝ) - m + 1 / 2) ≤
      (1 + (m : ℝ) / ((min d N : ℝ) - m + 1 / 2)) ^ ((max d N : ℝ) - m + 1 / 2) := by
    have ha := Real.rpow_le_rpow (by positivity) hbase_N hN_pos.le
    have hb := Real.rpow_le_rpow_of_exponent_le hbase1
      (by linarith : (N : ℝ) - m + 1 / 2 ≤ (max d N : ℝ) - m + 1 / 2)
    exact ha.trans hb
  have hpow2_d : (((d : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m ≤
      (((max d N : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m := by gcongr
  have hpow2_N : (((N : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m ≤
      (((max d N : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m := by gcongr
  have hrearrange : ((m : ℝ) + 1) *
      (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2) *
        (1 + (m : ℝ) / ((d : ℝ) - m + 1 / 2)) ^ ((d : ℝ) - m + 1 / 2) *
        (((d : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m) *
      (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2) *
        (1 + (m : ℝ) / ((N : ℝ) - m + 1 / 2)) ^ ((N : ℝ) - m + 1 / 2) *
        (((N : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m) =
      (((m : ℝ) + 1) *
        (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2)) *
        (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((m : ℝ) + 1 / 2))) *
      ((1 + (m : ℝ) / ((d : ℝ) - m + 1 / 2)) ^ ((d : ℝ) - m + 1 / 2) *
        (1 + (m : ℝ) / ((N : ℝ) - m + 1 / 2)) ^ ((N : ℝ) - m + 1 / 2)) *
      ((((d : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m * (((N : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m) := by
    ring
  have hpow1_mul :
      (1 + (m : ℝ) / ((d : ℝ) - m + 1 / 2)) ^ ((d : ℝ) - m + 1 / 2) *
        (1 + (m : ℝ) / ((N : ℝ) - m + 1 / 2)) ^ ((N : ℝ) - m + 1 / 2) ≤
      (1 + (m : ℝ) / ((min d N : ℝ) - m + 1 / 2)) ^ (2 * ((max d N : ℝ) - m + 1 / 2)) := by
    have hmul := mul_le_mul hpow1_d hpow1_N (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  have hpow2_mul :
      (((d : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m * (((N : ℝ) + 1 / 2) / (m + 1 / 2)) ^ m ≤
      (((max d N : ℝ) + 1 / 2) / (m + 1 / 2)) ^ (2 * m) := by
    have hmul := mul_le_mul hpow2_d hpow2_N (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    rw [two_mul, pow_add]
  refine hsum_real.trans (hbd_prod.trans ?_)
  rw [hrearrange]
  exact mul_le_mul (mul_le_mul hfront hpow1_mul (by positivity) (by positivity))
    hpow2_mul (by positivity) (by positivity)

/-- Binomial partial sum bound for `1 ≤ m` and `2 * m ≤ n`. -/
private theorem sum_range_choose_le_of_le_half {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ n) :
    ∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ) ≤
      (1 + (m : ℝ) / ((n : ℝ) - m)) ^ ((n : ℝ) - m) * ((n : ℝ) / m) ^ m := by
  have hm_lt_n : m < n := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := (m : ℝ) / n
  let q : ℝ := ((n - m : ℕ) : ℝ) / n
  have hp_pos : 0 < p := div_pos hm_pos hn_pos
  have hq_pos : 0 < q := div_pos hnm_pos hn_pos
  have hp_le_q : p ≤ q := by
    dsimp [p, q]
    gcongr
    exact_mod_cast (by omega : m ≤ n - m)
  have hpq_sum : p + q = 1 := by
    dsimp [p, q]
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hm_lt_n.le
    rw [hcast]
    field_simp [hn_pos.ne']
    ring
  have hpq_le_one : p / q ≤ 1 := (div_le_one hq_pos).mpr hp_le_q
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (n.choose k : ℝ) * (p ^ m * q ^ (n - m)) ≤
        (n.choose k : ℝ) * (p ^ k * q ^ (n - k)) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn : k ≤ n := le_trans hkm hm_lt_n.le
    have hpow : (p / q) ^ m ≤ (p / q) ^ k :=
      pow_le_pow_of_le_one (div_nonneg hp_pos.le hq_pos.le) hpq_le_one hkm
    have hmul : (p / q) ^ m * q ^ n ≤ (p / q) ^ k * q ^ n :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg hq_pos.le n)
    have hlhs : (p / q) ^ m * q ^ n = p ^ m * q ^ (n - m) := by
      have hsplit : n = m + (n - m) := (Nat.add_sub_cancel' hm_lt_n.le).symm
      conv_lhs => rw [hsplit, pow_add, div_pow]
      field_simp [hq_pos.ne']
    have hrhs : (p / q) ^ k * q ^ n = p ^ k * q ^ (n - k) := by
      have hsplit : n = k + (n - k) := (Nat.add_sub_cancel' hkn).symm
      conv_lhs => rw [hsplit, pow_add, div_pow]
      field_simp [hq_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
  have hsum_le : (∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ)) * (p ^ m * q ^ (n - m)) ≤ 1 := by
    calc
      (∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ)) * (p ^ m * q ^ (n - m))
        = ∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ) * (p ^ m * q ^ (n - m)) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ) * (p ^ k * q ^ (n - k)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (p ^ k * q ^ (n - k)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · exact Finset.range_mono (Nat.succ_le_succ hm_lt_n.le)
          · intro k _ _; positivity
      _ = (p + q) ^ n := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = 1 := by rw [hpq_sum, one_pow]
  have hpmq_pos : 0 < p ^ m * q ^ (n - m) := mul_pos (pow_pos hp_pos m) (pow_pos hq_pos (n - m))
  have hdiv := (le_div_iff₀ hpmq_pos).mpr hsum_le
  refine hdiv.trans_eq ?_
  have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hm_lt_n.le
  have hbase : 1 + (m : ℝ) / ((n : ℝ) - m) = (n : ℝ) / ((n : ℝ) - m) := by
    have hnm_ne : (n : ℝ) - m ≠ 0 := by linarith [hcast]
    field_simp [hnm_ne]
    ring
  rw [hbase, ← hcast, Real.rpow_natCast]
  dsimp [p, q]
  rw [div_pow, div_pow, div_pow, div_pow]
  field_simp [hm_pos.ne', hn_pos.ne', hnm_pos.ne']

/-- Proposition 2, Branch 2 (`lm:DimOrder`, repaired with `2 * m ≤ max d N`). -/
theorem MDim_le_of_le_half_max {N m d : ℕ} (hm1 : 1 ≤ m) (hm_min : m < min d N)
    (hm_max : 2 * m ≤ max d N) :
    (MDim N m d : ℝ) ≤
      (2 : ℝ) ^ (min d N) *
        (1 + (m : ℝ) / ((max d N : ℝ) - m)) ^ ((max d N : ℝ) - m) *
        ((max d N : ℝ) / m) ^ m := by
  have hsum_nat :
      MDim N m d ≤ 2 ^ (min d N) * ∑ k ∈ Finset.range (m + 1), (max d N).choose k := by
    rw [MDim_def]
    have hswap : ∑ k ∈ Finset.range (m + 1), d.choose k * N.choose k =
        ∑ k ∈ Finset.range (m + 1), (min d N).choose k * (max d N).choose k := by
      rcases le_total d N with hle | hle
      · simp [min_eq_left hle, max_eq_right hle]
      · simp [min_eq_right hle, max_eq_left hle, mul_comm]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    refine Nat.mul_le_mul_right _ ?_
    have hk_lt : k < min d N + 1 := by
      have hk_m := Finset.mem_range.mp hk
      omega
    have hle_sum : (min d N).choose k ≤
        ∑ j ∈ Finset.range (min d N + 1), (min d N).choose j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk_lt)
    exact hle_sum.trans_eq (Nat.sum_range_choose (min d N))
  have hsum_real : (MDim N m d : ℝ) ≤
      (2 : ℝ) ^ (min d N) * ∑ k ∈ Finset.range (m + 1), ((max d N).choose k : ℝ) := by
    calc
      (MDim N m d : ℝ)
        ≤ ((2 ^ (min d N) * ∑ k ∈ Finset.range (m + 1), (max d N).choose k : ℕ) : ℝ) :=
          Nat.cast_le.mpr hsum_nat
      _ = (2 : ℝ) ^ (min d N) * ∑ k ∈ Finset.range (m + 1), ((max d N).choose k : ℝ) := by
          simp
  have htail := sum_range_choose_le_of_le_half hm1 hm_max
  rw [Nat.cast_max d N] at htail
  calc
    (MDim N m d : ℝ)
      ≤ (2 : ℝ) ^ (min d N) * ∑ k ∈ Finset.range (m + 1), ((max d N).choose k : ℝ) :=
        hsum_real
    _ ≤ (2 : ℝ) ^ (min d N) *
        ((1 + (m : ℝ) / ((max d N : ℝ) - m)) ^ ((max d N : ℝ) - m) *
          ((max d N : ℝ) / m) ^ m) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (2 : ℝ) ^ (min d N) *
        (1 + (m : ℝ) / ((max d N : ℝ) - m)) ^ ((max d N : ℝ) - m) *
        ((max d N : ℝ) / m) ^ m := by
        ring

/-- Proposition 2, Branch 3 (`m = min(d, N)`): Chu–Vandermonde identity `M_{N,m,d} = C(N + d, m)`.
-/
theorem MDim_eq_add_choose_of_eq_min {N m d : ℕ} (hm : m = min d N) :
    MDim N m d = (N + d).choose m := by
  subst hm
  rw [MDim_def]
  rcases le_total d N with hle | hle
  · rw [min_eq_left hle, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ N.choose i * d.choose j)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.choose_symm hkd, mul_comm]
  · rw [min_eq_right hle, add_comm N d, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ d.choose i * N.choose j)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.choose_symm hkN]

/-- Proposition 2, Branch 3 (`m = min(d, N)`): Gamma–Batir upper bound on `M_{N,m,d}`. -/
theorem MDim_le_of_eq_min {N m d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hm : m = min d N) :
    (MDim N m d : ℝ) ≤
      Real.sqrt (Real.pi / ((2 * d + 2 * N + 1) * Real.exp 1)) *
        (1 + (N : ℝ) / (d + 1 / 2)) ^ ((d : ℝ) + 1 / 2) *
        (1 + (d : ℝ) / (N + 1 / 2)) ^ ((N : ℝ) + 1 / 2) := by
  rw [MDim_eq_add_choose_of_eq_min hm, hm]
  have hchoose_sym : (N + d).choose (min d N) = (N + d).choose d := by
    rcases le_total d N with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, ← Nat.choose_symm (by omega : d ≤ N + d), Nat.add_sub_cancel]
  rw [hchoose_sym]
  have hbatir := choose_le_batir (n := N + d) (k := d) (by omega)
  have hcast_nd : ((N + d : ℕ) : ℝ) = (N : ℝ) + (d : ℝ) := Nat.cast_add N d
  rw [hcast_nd] at hbatir
  have hsub : (N : ℝ) + (d : ℝ) - (d : ℝ) + 1 / 2 = (N : ℝ) + 1 / 2 := by ring
  rw [hsub] at hbatir
  refine hbatir.trans_eq ?_
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hA : 0 < (N : ℝ) + (d : ℝ) + 1 / 2 := by positivity
  have hB : 0 < (d : ℝ) + 1 / 2 := by positivity
  have hbase1 : 1 + (N : ℝ) / ((d : ℝ) + 1 / 2) =
      ((N : ℝ) + (d : ℝ) + 1 / 2) / ((d : ℝ) + 1 / 2) := by
    field_simp [hB.ne']
    ring
  rw [hbase1]
  have hsqrt_front :
      Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((N : ℝ) + (d : ℝ) + 1 / 2) =
        Real.sqrt (Real.pi / ((2 * (d : ℝ) + 2 * (N : ℝ) + 1) * Real.exp 1)) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [Real.exp_ne_zero, hA.ne']
    ring
  have hpow_d :
      (Real.sqrt ((N : ℝ) + (d : ℝ) + 1 / 2) / Real.sqrt ((d : ℝ) + 1 / 2)) *
        (((N : ℝ) + (d : ℝ) + 1 / 2) / ((d : ℝ) + 1 / 2)) ^ d =
      (((N : ℝ) + (d : ℝ) + 1 / 2) / ((d : ℝ) + 1 / 2)) ^ ((d : ℝ) + 1 / 2) := by
    rw [← Real.sqrt_div hA.le, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (((N : ℝ) + (d : ℝ) + 1 / 2) / ((d : ℝ) + 1 / 2)) d,
      ← Real.rpow_add (div_pos hA hB)]
    congr 1
    ring
  have hsqrtA_ne : Real.sqrt ((N : ℝ) + (d : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  calc
    Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((d : ℝ) + 1 / 2) *
        (1 + (d : ℝ) / ((N : ℝ) + 1 / 2)) ^ ((N : ℝ) + 1 / 2) *
        (((N : ℝ) + (d : ℝ) + 1 / 2) / ((d : ℝ) + 1 / 2)) ^ d
      = (Real.sqrt (Real.pi / (2 * Real.exp 1)) / Real.sqrt ((N : ℝ) + (d : ℝ) + 1 / 2)) *
          ((Real.sqrt ((N : ℝ) + (d : ℝ) + 1 / 2) / Real.sqrt ((d : ℝ) + 1 / 2)) *
            (((N : ℝ) + (d : ℝ) + 1 / 2) / ((d : ℝ) + 1 / 2)) ^ d) *
          (1 + (d : ℝ) / ((N : ℝ) + 1 / 2)) ^ ((N : ℝ) + 1 / 2) := by
            field_simp [hsqrtA_ne]
    _ = Real.sqrt (Real.pi / ((2 * (d : ℝ) + 2 * (N : ℝ) + 1) * Real.exp 1)) *
          (((N : ℝ) + (d : ℝ) + 1 / 2) / ((d : ℝ) + 1 / 2)) ^ ((d : ℝ) + 1 / 2) *
          (1 + (d : ℝ) / ((N : ℝ) + 1 / 2)) ^ ((N : ℝ) + 1 / 2) := by
            rw [hsqrt_front, hpow_d]

/-- Remark 1: when `m = d`, `KNmdFinset d N d` consists of all multi-indices of total degree at
most `N`. -/
theorem mem_KNmdFinset_self_iff (d N : ℕ) (k : Fin d → ℕ) :
    k ∈ KNmdFinset d N d ↔ ∑ i : Fin d, k i ≤ N := by
  rw [mem_KNmdFinset_iff, and_iff_right_iff_imp]
  intro _
  calc
    (Function.coeffSupp k).card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_univ _
    _ = d := Fintype.card_fin d

/-- Remark 1: for `m = d`, `M_{N,d,d} = C(N + d, d)`. -/
theorem MDim_self_eq_add_choose (N d : ℕ) : MDim N d d = (N + d).choose d := by
  rcases le_total d N with hle | hle
  · exact MDim_eq_add_choose_of_eq_min (min_eq_left hle).symm
  · have hsum : MDim N d d = MDim N N d := by
      rw [MDim_def, MDim_def]
      have hsplit : d + 1 = (N + 1) + (d - N) := by omega
      rw [hsplit, Finset.sum_range_add]
      have hzero : ∑ k ∈ Finset.range (d - N),
          d.choose (N + 1 + k) * N.choose (N + 1 + k) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Nat.choose_eq_zero_of_lt (by omega : N < N + 1 + k), mul_zero]
      rw [hzero, add_zero]
    rw [hsum, MDim_eq_add_choose_of_eq_min (min_eq_right hle).symm,
      ← Nat.choose_symm (by omega : d ≤ N + d), Nat.add_sub_cancel]

/-- Example 1 (`tab1`): dimensions `M_{N, 2, 4}` for `N = 2, 3, 4, 5`. -/
theorem MDim_example1_d4 :
    MDim 2 2 4 = 15 ∧ MDim 3 2 4 = 31 ∧ MDim 4 2 4 = 53 ∧ MDim 5 2 4 = 81 := by
  simp only [MDim_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [Nat.choose_succ_succ]

/-- Example 1 (`tab1`): dimensions `M_{N, 2, 6}` for `N = 2, 3, 4, 5`. -/
theorem MDim_example1_d6 :
    MDim 2 2 6 = 28 ∧ MDim 3 2 6 = 64 ∧ MDim 4 2 6 = 115 ∧ MDim 5 2 6 = 181 := by
  simp only [MDim_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [Nat.choose_succ_succ]

end

end Papers.arxiv_2208_02891
