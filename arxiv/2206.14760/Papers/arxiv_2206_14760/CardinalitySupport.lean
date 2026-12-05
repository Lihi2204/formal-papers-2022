module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Kaucic, Filippo Piccotto,
   Gabriele Sbaiz, Giorgio Valentinuz, "A hybrid level-based learning swarm algorithm with
   mutation operator for solving large-scale cardinality-constrained portfolio optimization
   problems", arXiv:2206.14760 (v1), https://arxiv.org/abs/2206.14760. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14760.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Compactness.Compact

/-!
# Cardinality Support Masking, Top-$k$ Projection, and Semi-Continuous Equivalence

Formalization of Section 3.3 (`\label{subsec:consthndling}`, Eq. `\eqref{coding:real}`–
`\eqref{opt_bis}`, Propositions `\ref{prop_proj}` and `\ref{prop_equiv}`) and Appendix A
(`\label{Appendix_A}`, proofs of Propositions `\ref{prop_proj}` and `\ref{prop_equiv}`) of
Kaucic, Piccotto, Sbaiz, and Valentinuz (`arXiv:2206.14760v1`):

1. **Cardinality vector masking and subset projection**:
   `maskSupport` ($\vec x_K$ in `\eqref{coding:real}`), `projSubset` ($\pi_K$), `embedSubset`
   ($\pi_K^{-1}$), and Pythagorean quadratic distance decomposition `half_norm_maskSupport_sub_sq`.
2. **Proposition `\ref{prop_proj}` (cardinality-constrained nonnegative projection)**:
   - Counterexample `erratum_prop_proj_varying_C` showing that for coordinatewise varying closed
     convex sets $C_i \subset \R_+$ (such as asset-specific intervals $[l_i, u_i] \subset (0, 1]$
     with distinct lower bounds), selecting the $k$ largest coordinates of $\vec y$ need not be
     optimal.
   - Repaired theorem `prop_proj_uniform_nonneg` (via one-step exchange `prop_proj_exchange`):
     when all coordinates share a uniform nonnegative constraint set $C \subseteq [0, \infty)$,
     any $k$-element index set $K^*$ attaining the $k$ largest components of $\vec y$ minimizes
     $\frac{1}{2}\|\vec x_K - \vec y\|^2$ over all $k$-element subsets $K$.
3. **Proposition `\ref{prop_equiv}` (mixed-integer to semi-continuous equivalence)**:
   - Counterexamples `erratum_prop_equiv_delta_one_on_K` and `erratum_prop_equiv_fixed_K` showing
     that setting $\delta^*_i = 1$ on all $i \in K^*$ fails when $x^*_i = 0$ on $i \in K^*$, and
     fixing a single $K^*$ ahead of optimization can miss the global optimum of `\eqref{opt1}`.
   - Repaired theorem `prop_equiv_repaired`: global minimization of `portfolioObj` over
     `mixedFeasibleSet` (`\eqref{opt1}`) is equivalent to global minimization over
     `cardSemiContSimplexSet k l u` intersected with `SatisfiesTurnover`, via the canonical active
     selector $\delta^*_i = \mathrm{decide}(x^*_i \neq 0)$.

## Main declarations

- `Papers.arxiv_2206_14760.maskSupport`, `Papers.arxiv_2206_14760.projSubset`,
  `Papers.arxiv_2206_14760.embedSubset`, `Papers.arxiv_2206_14760.half_norm_maskSupport_sub_sq`
- `Papers.arxiv_2206_14760.prop_proj_exchange`,
  `Papers.arxiv_2206_14760.prop_proj_uniform_nonneg`,
  `Papers.arxiv_2206_14760.erratum_prop_proj_varying_C`
- `Papers.arxiv_2206_14760.prop_equiv_repaired`,
  `Papers.arxiv_2206_14760.erratum_prop_equiv_delta_one_on_K`,
  `Papers.arxiv_2206_14760.erratum_prop_equiv_fixed_K`

## Source correspondence

- `ArXiv_KPS.tex` (`arXiv:2206.14760v1`), Section 3.3 and Appendix A:
  - Eq. `\eqref{coding:real}` & `\pi_K` (ll. 469–478): `Papers.arxiv_2206_14760.maskSupport`,
    `Papers.arxiv_2206_14760.projSubset`, `Papers.arxiv_2206_14760.embedSubset`
  - Proposition `\ref{prop_proj}`, Eq. `\eqref{probl_components}`, `\eqref{prob_min_sum}`
    (ll. 481–487, 957–995): `Papers.arxiv_2206_14760.half_norm_maskSupport_sub_sq`,
    `Papers.arxiv_2206_14760.prop_proj_uniform_nonneg`,
    `Papers.arxiv_2206_14760.erratum_prop_proj_varying_C`
  - Proposition `\ref{prop_equiv}`, Problems `\eqref{opt1}` and `\eqref{opt_bis}`
    (ll. 500–515, 999–1008): `Papers.arxiv_2206_14760.prop_equiv_repaired`,
    `Papers.arxiv_2206_14760.erratum_prop_equiv_delta_one_on_K`,
    `Papers.arxiv_2206_14760.erratum_prop_equiv_fixed_K`

## Formalization Notes

See `README.md#formalization-notes` (Items 1 and 2) for statement discrepancies, compiling
counterexamples, and repaired statements for Propositions `\ref{prop_proj}` and `\ref{prop_equiv}`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_14760

section MaskingAndProjection

variable {n : ℕ}

/-- Coordinate masking operator setting entries of `x` outside `K` to `0` while keeping entries in
`K` unchanged. -/
def maskSupport (K : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i ∈ K then x i else 0

lemma maskSupport_def (K : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    maskSupport K x = WithLp.toLp 2 fun i ↦ if i ∈ K then x i else 0 := by rfl

@[simp, grind =]
lemma maskSupport_apply (K : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    maskSupport K x i = if i ∈ K then x i else 0 := by rfl

/-- On indices `i ∈ K`, `maskSupport K x i` agrees with `x i`. -/
lemma maskSupport_of_mem {K : Finset (Fin n)} (x : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    (hi : i ∈ K) : maskSupport K x i = x i := by
  simp [hi]

/-- Outside `K`, `maskSupport K x i` vanishes. -/
lemma maskSupport_of_notMem {K : Finset (Fin n)} (x : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    (hi : i ∉ K) : maskSupport K x i = 0 := by
  simp [hi]

@[simp]
lemma maskSupport_univ (x : EuclideanSpace ℝ (Fin n)) :
    maskSupport Finset.univ x = x := by
  ext i
  simp

@[simp]
lemma maskSupport_empty (x : EuclideanSpace ℝ (Fin n)) :
    maskSupport ∅ x = 0 := by
  ext i
  simp

/-- Coordinate restriction $\pi_K : \mathbb{R}^n \to \mathbb{R}^K$ onto a finite index subset `K`.
-/
def projSubset (K : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ K :=
  WithLp.toLp 2 fun i : K ↦ x i.1

lemma projSubset_def (K : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    projSubset K x = WithLp.toLp 2 fun i : K ↦ x i.1 := by rfl

@[simp, grind =]
lemma projSubset_apply (K : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : K) :
    projSubset K x i = x i.1 := by rfl

/-- Zero-extension embedding $\pi_K^{-1} : \mathbb{R}^K \to \mathbb{R}^n$ extending a vector on `K`
by `0` outside `K`. -/
def embedSubset (K : Finset (Fin n)) (z : EuclideanSpace ℝ K) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if hi : i ∈ K then z ⟨i, hi⟩ else 0

lemma embedSubset_def (K : Finset (Fin n)) (z : EuclideanSpace ℝ K) :
    embedSubset K z = WithLp.toLp 2 fun i ↦ if hi : i ∈ K then z ⟨i, hi⟩ else 0 := by rfl

@[simp, grind =]
lemma embedSubset_apply (K : Finset (Fin n)) (z : EuclideanSpace ℝ K) (i : Fin n) :
    embedSubset K z i = if hi : i ∈ K then z ⟨i, hi⟩ else 0 := by rfl

@[simp]
lemma projSubset_embedSubset (K : Finset (Fin n)) (z : EuclideanSpace ℝ K) :
    projSubset K (embedSubset K z) = z := by
  ext i
  simp [i.2]

@[simp]
lemma embedSubset_projSubset (K : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    embedSubset K (projSubset K x) = maskSupport K x := by
  ext i
  by_cases hi : i ∈ K <;> simp [hi]

/-- Sum of coordinates of `embedSubset K z` over `Fin n` equals the sum of `z` over `K`. -/
lemma sum_embedSubset (K : Finset (Fin n)) (z : EuclideanSpace ℝ K) :
    ∑ i : Fin n, embedSubset K z i = ∑ j : K, z j := by
  classical
  calc ∑ i : Fin n, embedSubset K z i
      = ∑ i ∈ K, embedSubset K z i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ K) fun i _ hi ↦ ?_
          simp [hi]
    _ = ∑ j ∈ K.attach, z j := by
          refine Finset.sum_bij (fun i hi ↦ ⟨i, hi⟩) (fun _ _ ↦ Finset.mem_attach _ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun j _ ↦ ⟨j.1, j.2, rfl⟩) (fun i hi ↦ ?_)
          simp [hi]
    _ = ∑ j : K, z j := rfl

/-- Quadratic Euclidean distance decomposition separating the active coordinates in `K` from the
ambient squared norm:
$\frac{1}{2}\|x_K - y\|^2 = \frac{1}{2}\sum_{j \in K}((x_j - y_j)^2 - y_j^2) +
\frac{1}{2}\sum_{j} y_j^2$. -/
lemma half_norm_maskSupport_sub_sq (K : Finset (Fin n)) (x y : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ‖maskSupport K x - y‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ j ∈ K, ((x j - y j) ^ 2 - y j ^ 2) +
        (1 / 2 : ℝ) * ∑ j : Fin n, y j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsplit : ∑ i : Fin n, (maskSupport K x i - y i) ^ 2 =
      ∑ i ∈ K, (x i - y i) ^ 2 + ∑ i ∈ Finset.univ \ K, y i ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ K), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [maskSupport_of_mem x hi]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hni : i ∉ K := (Finset.mem_sdiff.mp hi).2
      rw [maskSupport_of_notMem x hni, zero_sub, neg_sq]
  have huniv : ∑ j : Fin n, y j ^ 2 = ∑ j ∈ K, y j ^ 2 + ∑ j ∈ Finset.univ \ K, y j ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ K), add_comm]
  simp only [PiLp.sub_apply]
  rw [hsplit, huniv, Finset.sum_sub_distrib]
  ring

end MaskingAndProjection

section PropProj

variable {n : ℕ}

private lemma swap_coord_le_of_le_of_nonneg {C : Set ℝ} (hC : ∀ x ∈ C, 0 ≤ x)
    {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) {x : ℝ} (hx : x ∈ C) :
    (x - y₂) ^ 2 - y₂ ^ 2 ≤ (x - y₁) ^ 2 - y₁ ^ 2 := by
  have hx0 : 0 ≤ x := hC x hx
  nlinarith

/-- Single-element support exchange inequality for a uniform nonnegative constraint `C ⊆ [0, ∞)`:
if `i₁ ∉ K`, `i₂ ∈ K`, and `y i₂ ≤ y i₁`, replacing `i₂` by `i₁` preserves subset cardinality and
coordinate membership in `C` while weakly decreasing `(1 / 2) * ‖maskSupport K x - y‖ ^ 2`. -/
theorem prop_proj_exchange {C : Set ℝ} (hC : ∀ t ∈ C, 0 ≤ t)
    {K : Finset (Fin n)} (y x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i ∈ K, x i ∈ C)
    {i₁ i₂ : Fin n} (hi₁ : i₁ ∉ K) (hi₂ : i₂ ∈ K) (hy : y i₂ ≤ y i₁) :
    let K' := insert i₁ (K.erase i₂)
    let x' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = i₁ then x i₂ else x i
    K'.card = K.card ∧ (∀ i ∈ K', x' i ∈ C) ∧
      (1 / 2 : ℝ) * ‖maskSupport K' x' - y‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖maskSupport K x - y‖ ^ 2 := by
  intro K' x'
  have hi₁_erase : i₁ ∉ K.erase i₂ := fun h ↦ hi₁ (Finset.erase_subset _ _ h)
  have hcard : K'.card = K.card := by
    rw [Finset.card_insert_of_notMem hi₁_erase, Finset.card_erase_of_mem hi₂]
    exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨i₂, hi₂⟩)
  have hx' : ∀ i ∈ K', x' i ∈ C := by
    intro i hi
    simp only [x']
    split_ifs with h
    · exact hx i₂ hi₂
    · exact hx i (Finset.erase_subset _ _ (Finset.mem_of_mem_insert_of_ne hi h))
  have hle : (1 / 2 : ℝ) * ‖maskSupport K' x' - y‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖maskSupport K x - y‖ ^ 2 := by
    rw [half_norm_maskSupport_sub_sq, half_norm_maskSupport_sub_sq]
    have hswap : ∑ j ∈ K', ((x' j - y j) ^ 2 - y j ^ 2) ≤
        ∑ j ∈ K, ((x j - y j) ^ 2 - y j ^ 2) := by
      rw [Finset.sum_insert hi₁_erase]
      have hK_split : ∑ j ∈ K, ((x j - y j) ^ 2 - y j ^ 2) =
          ((x i₂ - y i₂) ^ 2 - y i₂ ^ 2) + ∑ j ∈ K.erase i₂, ((x j - y j) ^ 2 - y j ^ 2) :=
        (Finset.add_sum_erase K _ hi₂).symm
      have h_erase_eq : ∑ j ∈ K.erase i₂, ((x' j - y j) ^ 2 - y j ^ 2) =
          ∑ j ∈ K.erase i₂, ((x j - y j) ^ 2 - y j ^ 2) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji₁ : j ≠ i₁ := fun h ↦ hi₁_erase (h ▸ hj)
        simp [x', hji₁]
      rw [h_erase_eq, hK_split]
      have hhead : (x' i₁ - y i₁) ^ 2 - y i₁ ^ 2 ≤ (x i₂ - y i₂) ^ 2 - y i₂ ^ 2 := by
        simpa [x'] using swap_coord_le_of_le_of_nonneg hC hy (hx i₂ hi₂)
      linarith
    linarith
  exact ⟨hcard, hx', hle⟩

/-- Top-$k$ support optimality for a uniform nonnegative constraint set `C ⊆ [0, ∞)`: if `Kstar`
has cardinality `k` and dominates all outside entries of `y`
(`∀ i ∈ Kstar, ∀ j ∉ Kstar, y j ≤ y i`), then for every `k`-element subset `K` and `x` with
`∀ i ∈ K, x i ∈ C`, there exists `xStar` with `∀ i ∈ Kstar, xStar i ∈ C` achieving at most the same
squared Euclidean distance to `y`. -/
theorem prop_proj_uniform_nonneg {C : Set ℝ} (hC : ∀ t ∈ C, 0 ≤ t)
    (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) (Kstar : Finset (Fin n)) (hKstar : Kstar.card = k)
    (htop : ∀ i ∈ Kstar, ∀ j ∉ Kstar, y j ≤ y i) :
    ∀ (K : Finset (Fin n)), K.card = k →
      ∀ (x : EuclideanSpace ℝ (Fin n)), (∀ i ∈ K, x i ∈ C) →
        ∃ (xStar : EuclideanSpace ℝ (Fin n)), (∀ i ∈ Kstar, xStar i ∈ C) ∧
          (1 / 2 : ℝ) * ‖maskSupport Kstar xStar - y‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖maskSupport K x - y‖ ^ 2 := by
  classical
  have haux : ∀ m : ℕ, ∀ (K : Finset (Fin n)), K.card = k → (K \ Kstar).card ≤ m →
      ∀ (x : EuclideanSpace ℝ (Fin n)), (∀ i ∈ K, x i ∈ C) →
        ∃ (xStar : EuclideanSpace ℝ (Fin n)), (∀ i ∈ Kstar, xStar i ∈ C) ∧
          (1 / 2 : ℝ) * ‖maskSupport Kstar xStar - y‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖maskSupport K x - y‖ ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro K hK hm x hx
      have hsub : K \ Kstar = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
      have hKKstar : K = Kstar := Finset.eq_of_subset_of_card_le
        (Finset.sdiff_eq_empty_iff_subset.mp hsub) (by omega)
      subst hKKstar
      exact ⟨x, hx, le_rfl⟩
    | succ m ih =>
      intro K hK hm x hx
      by_cases h0 : (K \ Kstar).card = 0
      · exact ih K hK (by omega) x hx
      · have hdiffK : (K \ Kstar).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hsum1 : (K \ Kstar).card + (K ∩ Kstar).card = k := by
          rw [Finset.card_sdiff_add_card_inter, hK]
        have hsum2 : (Kstar \ K).card + (Kstar ∩ K).card = k := by
          rw [Finset.card_sdiff_add_card_inter, hKstar]
        have hinter : (K ∩ Kstar).card = (Kstar ∩ K).card := by
          rw [Finset.inter_comm]
        have hcard_eq : (Kstar \ K).card = (K \ Kstar).card := by omega
        have hdiffKstar : (Kstar \ K).Nonempty :=
          Finset.card_pos.mp (hcard_eq ▸ Finset.card_pos.mpr hdiffK)
        obtain ⟨i₂, hi₂_mem⟩ := hdiffK
        obtain ⟨i₁, hi₁_mem⟩ := hdiffKstar
        have hi₂K : i₂ ∈ K := (Finset.mem_sdiff.mp hi₂_mem).1
        have hi₂Ks : i₂ ∉ Kstar := (Finset.mem_sdiff.mp hi₂_mem).2
        have hi₁Ks : i₁ ∈ Kstar := (Finset.mem_sdiff.mp hi₁_mem).1
        have hi₁K : i₁ ∉ K := (Finset.mem_sdiff.mp hi₁_mem).2
        have hy_le : y i₂ ≤ y i₁ := htop i₁ hi₁Ks i₂ hi₂Ks
        obtain ⟨hcard', hx', hstep⟩ := prop_proj_exchange hC y x hx hi₁K hi₂K hy_le
        let K' := insert i₁ (K.erase i₂)
        let x' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = i₁ then x i₂ else x i
        have hdiff_lt : (K' \ Kstar).card < (K \ Kstar).card := by
          have hsub_ssub : K' \ Kstar ⊂ K \ Kstar := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
            · simp only [K', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hz
              rcases hz with ⟨rfl | ⟨_, hzK⟩, hzKs⟩
              · exact (hzKs hi₁Ks).elim
              · exact Finset.mem_sdiff.mpr ⟨hzK, hzKs⟩
            · have hi₂_in : i₂ ∈ K' \ Kstar := heq ▸ hi₂_mem
              simp only [K', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hi₂_in
              rcases hi₂_in.1 with rfl | ⟨hne, _⟩
              · exact hi₁K hi₂K
              · exact hne rfl
          exact Finset.card_lt_card hsub_ssub
        have hcard_le_m : (K' \ Kstar).card ≤ m := by omega
        obtain ⟨xStar, hxStar, hfin⟩ := ih K' (hcard'.trans hK) hcard_le_m x' hx'
        exact ⟨xStar, hxStar, hfin.trans hstep⟩
  intro K hK x hx
  exact haux (K \ Kstar).card K hK le_rfl x hx

/-- Witness on `EuclideanSpace ℝ (Fin 2)` with `0 < l_i < u_i ≤ 1` and `C_i = [l_i, u_i]` where
`y 1 < y 0`, yet every `x₀` constrained to `C_0` on `{0}` has strictly larger squared distance
`(1 / 2) * ‖maskSupport {0} x₀ - y‖ ^ 2` than an `x₁` constrained to `C_1` on `{1}`. -/
theorem erratum_prop_proj_varying_C :
    ∃ (y : EuclideanSpace ℝ (Fin 2)) (l u : Fin 2 → ℝ) (C : Fin 2 → Set ℝ),
      (∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1) ∧
      (∀ i, C i = Set.Icc (l i) (u i)) ∧
      (∀ i, IsClosed (C i) ∧ Convex ℝ (C i) ∧ (∀ t ∈ C i, 0 ≤ t) ∧ (C i).Nonempty) ∧
      y 1 < y 0 ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2), (∀ i ∈ ({0} : Finset (Fin 2)), x₀ i ∈ C i) →
        ∃ x₁ : EuclideanSpace ℝ (Fin 2), (∀ i ∈ ({1} : Finset (Fin 2)), x₁ i ∈ C i) ∧
          (1 / 2 : ℝ) * ‖maskSupport ({1} : Finset (Fin 2)) x₁ - y‖ ^ 2 <
            (1 / 2 : ℝ) * ‖maskSupport ({0} : Finset (Fin 2)) x₀ - y‖ ^ 2) := by
  let y : EuclideanSpace ℝ (Fin 2) := !₂[0.3, 0.25]
  let l : Fin 2 → ℝ := ![0.6, 0.2]
  let u : Fin 2 → ℝ := ![1.0, 1.0]
  let C : Fin 2 → Set ℝ := fun i ↦ Set.Icc (l i) (u i)
  have hlu : ∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [l, u]
  refine ⟨y, l, u, C, hlu, fun _ ↦ rfl, fun i ↦ ?_, by simp [y]; norm_num, fun x₀ hx₀ ↦ ?_⟩
  · exact ⟨isClosed_Icc, convex_Icc (l i) (u i), fun t ht ↦ (hlu i).1.le.trans ht.1,
      ⟨l i, Set.left_mem_Icc.mpr (hlu i).2.1.le⟩⟩
  · have hx00 : 0.6 ≤ x₀ 0 := by
      simpa [C, l] using (hx₀ 0 (Finset.mem_singleton_self 0)).1
    let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[0.6, 0.25]
    refine ⟨x₁, fun i hi ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hi
      subst hi
      simp [C, l, u, x₁]
      norm_num
    · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, maskSupport_apply, Finset.mem_singleton, Fin.isValue, y, x₁]
      norm_num
      nlinarith [sq_nonneg (x₀ 0 - 0.3)]

end PropProj

section PropEquiv

variable {n : ℕ}

/-- Global equivalence between mixed-integer minimization `IsOptMinPortfolio` over
`mixedFeasibleSet l u k x₀ tr` and continuous-variable minimization of `portfolioObj` over
`cardSemiContSimplexSet k l u` intersected with `SatisfiesTurnover x₀ tr`, reconstructing the
binary selector via `delta i = decide (x i ≠ 0)`. -/
theorem prop_equiv_repaired {mu l u : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {rf : ℝ}
    {k : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {tr : ℝ} :
    (∀ (delta : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)),
      IsOptMinPortfolio mu C rf l u k x₀ tr delta x →
        x ∈ cardSemiContSimplexSet k l u ∧ SatisfiesTurnover x₀ tr x ∧
          ∀ x', x' ∈ cardSemiContSimplexSet k l u → SatisfiesTurnover x₀ tr x' →
            portfolioObj mu C rf x ≤ portfolioObj mu C rf x') ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)),
      x ∈ cardSemiContSimplexSet k l u → SatisfiesTurnover x₀ tr x →
        (∀ x', x' ∈ cardSemiContSimplexSet k l u → SatisfiesTurnover x₀ tr x' →
          portfolioObj mu C rf x ≤ portfolioObj mu C rf x') →
        ∃ delta : Fin n → Bool, IsOptMinPortfolio mu C rf l u k x₀ tr delta x) := by
  classical
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin n),
      (x ∈ cardSemiContSimplexSet k l u ∧ SatisfiesTurnover x₀ tr x) ↔
        ∃ delta : Fin n → Bool, (delta, x) ∈ mixedFeasibleSet l u k x₀ tr := by
    intro x
    constructor
    · rintro ⟨hx, hturn⟩
      rw [mem_cardSemiContSimplexSet_iff] at hx
      let delta : Fin n → Bool := fun i ↦ decide (x i ≠ 0)
      refine ⟨delta, mem_mixedFeasibleSet_iff.mpr
        ⟨satisfiesBudget_iff.mpr hx.2.2, ?_, ?_, hturn⟩⟩
      · simpa [delta, satisfiesCardinality_iff] using hx.1
      · rw [satisfiesBox_iff]
        intro i
        by_cases hxi : x i = 0
        · simp [delta, hxi]
        · rcases hx.2.1 i with h0 | hlu
          · exact (hxi h0).elim
          · simpa [delta, hxi] using hlu
    · rintro ⟨delta, hmem⟩
      rw [mem_mixedFeasibleSet_iff, satisfiesBudget_iff, satisfiesCardinality_iff,
        satisfiesBox_iff] at hmem
      rcases hmem with ⟨hbudg, hcard, hbox, hturn⟩
      refine ⟨mem_cardSemiContSimplexSet_iff.mpr ⟨?_, fun i ↦ ?_, hbudg⟩, hturn⟩
      · refine (Finset.card_le_card fun i hi ↦ ?_).trans hcard
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        by_contra hdel
        have hfalse : delta i = false := Bool.eq_false_iff.mpr hdel
        have hi0 := hbox i
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hi0
        exact hi (le_antisymm hi0.2 hi0.1)
      · by_cases hd : delta i = true
        · refine Or.inr ?_
          simpa [hd] using hbox i
        · have hfalse : delta i = false := Bool.eq_false_iff.mpr hd
          have hi0 := hbox i
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hi0
          exact Or.inl (le_antisymm hi0.2 hi0.1)
  constructor
  · intro delta x hopt
    rw [isOptMinPortfolio_iff] at hopt
    rcases hopt with ⟨hmem, hmin⟩
    have hxmem := (hmem_iff x).mpr ⟨delta, hmem⟩
    refine ⟨hxmem.1, hxmem.2, fun x' hx' hturn' ↦ ?_⟩
    obtain ⟨delta', hmem'⟩ := (hmem_iff x').mp ⟨hx', hturn'⟩
    exact hmin delta' x' hmem'
  · intro x hx hturn hmin
    obtain ⟨delta, hmem⟩ := (hmem_iff x).mp ⟨hx, hturn⟩
    refine ⟨delta, isOptMinPortfolio_iff.mpr ⟨hmem, fun delta' x' hmem' ↦ ?_⟩⟩
    obtain ⟨hx', hturn'⟩ := (hmem_iff x').mpr ⟨delta', hmem'⟩
    exact hmin x' hx' hturn'

/-- Witness on `EuclideanSpace ℝ (Fin 2)` with `C.PosDef` and `0 < l_i < u_i ≤ 1` where `xStar`
minimizes `portfolioObj` over `cardBoxSimplexSet Kstar l u` with `SatisfiesTurnover x₀ 1`, yet
setting `deltaStar i = decide (i ∈ Kstar)` violates `SatisfiesBox` because `xStar` has a zero
coordinate inside `Kstar`. -/
theorem erratum_prop_equiv_delta_one_on_K :
    ∃ (mu l u : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ xStar : EuclideanSpace ℝ (Fin 2)) (Kstar : Finset (Fin 2)),
      C.PosDef ∧
      (∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1) ∧
      Kstar.card ≤ 2 ∧
      xStar ∈ cardBoxSimplexSet Kstar l u ∧
      SatisfiesTurnover x₀ 1 xStar ∧
      (∀ x', x' ∈ cardBoxSimplexSet Kstar l u → SatisfiesTurnover x₀ 1 x' →
        portfolioObj mu C 0 xStar ≤ portfolioObj mu C 0 x') ∧
      (let deltaStar : Fin 2 → Bool := fun i ↦ decide (i ∈ Kstar)
       (deltaStar, xStar) ∉ mixedFeasibleSet l u 2 x₀ 1) := by
  let mu : Fin 2 → ℝ := ![1, -1]
  let l : Fin 2 → ℝ := ![0.1, 0.1]
  let u : Fin 2 → ℝ := ![1, 1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let Kstar : Finset (Fin 2) := Finset.univ
  have hC : C.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hlu : ∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [l, u]
  have hxStar_mem : xStar ∈ cardBoxSimplexSet Kstar l u := by
    rw [mem_cardBoxSimplexSet_iff]
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ (hi (Finset.mem_univ i)).elim, ?_⟩
    · fin_cases i
      · right; simp [xStar, l, u]; norm_num
      · left; simp [xStar]
    · simp [xStar, Fin.sum_univ_two]
  have hturn : SatisfiesTurnover x₀ 1 xStar := by
    rw [satisfiesTurnover_iff]
    simp [xStar, x₀]
  have hxStar_risk : portfolioRisk C xStar = 1 := by
    rw [portfolioRisk_def, portfolioVariance_apply]
    simp [C, xStar, Fin.sum_univ_two]
  have hxStar_obj : portfolioObj mu C 0 xStar = -1 := by
    have hret : portfolioReturn mu xStar = 1 := by
      simp [portfolioReturn_apply, mu, xStar, Fin.sum_univ_two]
    rw [portfolioObj_def, modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith),
      sharpeRatio_def, hret, hxStar_risk]
    norm_num
  refine ⟨mu, l, u, C, x₀, xStar, Kstar, hC, hlu, by simp [Kstar], hxStar_mem, hturn, ?_, ?_⟩
  · intro x' hx' _
    rw [mem_cardBoxSimplexSet_iff] at hx'
    have hx'0 : 0 ≤ x' 0 := by
      rcases hx'.1 0 (Finset.mem_univ 0) with h0 | hlu'
      · linarith
      · exact (by norm_num [l] : (0 : ℝ) < l 0).le.trans hlu'.1
    have hx'1 : 0 ≤ x' 1 := by
      rcases hx'.1 1 (Finset.mem_univ 1) with h0 | hlu'
      · linarith
      · exact (by norm_num [l] : (0 : ℝ) < l 1).le.trans hlu'.1
    have hret' : portfolioReturn mu x' = x' 0 - x' 1 := by
      simp [portfolioReturn_apply, Fin.sum_univ_two, mu]
      ring
    have hvar' : portfolioVariance C x' = (x' 0) ^ 2 + (x' 1) ^ 2 := by
      simp [portfolioVariance_apply, C, Fin.sum_univ_two]
      ring
    have hx'_sum : x' 0 + x' 1 = 1 := by simpa [Fin.sum_univ_two] using hx'.2.2
    have hvar'_pos : 0 < portfolioVariance C x' := by
      rw [hvar']
      nlinarith [sq_nonneg (x' 0 - x' 1)]
    have hsig'_pos : 0 < portfolioRisk C x' := by
      rw [portfolioRisk_def]
      exact Real.sqrt_pos.mpr hvar'_pos
    rw [hxStar_obj, portfolioObj_def, neg_le_neg_iff]
    by_cases hex' : 0 ≤ portfolioReturn mu x' - 0
    · rw [modifiedSharpeRatio_eq_sharpeRatio_of_nonneg hex', sharpeRatio_def, sub_zero,
        div_le_one hsig'_pos]
      have hsq_le : (x' 0 - x' 1) ^ 2 ≤ portfolioRisk C x' ^ 2 := by
        rw [portfolioRisk_sq_of_posSemidef hC.posSemidef, hvar']
        nlinarith [mul_nonneg hx'0 hx'1]
      have hle := le_of_sq_le_sq hsq_le hsig'_pos.le
      rw [hret']
      exact hle
    · have hneg : portfolioReturn mu x' - 0 < 0 := not_le.mp hex'
      rw [modifiedSharpeRatio_eq_mul_of_neg hneg]
      have hmul_neg : (portfolioReturn mu x' - 0) * portfolioRisk C x' < 0 :=
        mul_neg_of_neg_of_pos hneg hsig'_pos
      linarith
  · dsimp only
    intro hmem
    rw [mem_mixedFeasibleSet_iff, satisfiesBox_iff] at hmem
    have hbox1 := (hmem.2.2.1 1).1
    simp [Kstar, xStar, l] at hbox1
    norm_num at hbox1

/-- Witness on `EuclideanSpace ℝ (Fin 3)` (`k = 2`, `C.PosDef`, `0 < l_i < u_i ≤ 1`, `tr = 1`)
where `Kstar` is the unique top-$2$ support of `x₀`, yet the global optimum `(deltaBest, xBest)`
of `IsOptMinPortfolio` achieves strictly smaller `portfolioObj` than every portfolio supported on
`Kstar`. -/
theorem erratum_prop_equiv_fixed_K :
    ∃ (mu l u : Fin 3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
      (x₀ xOpt : EuclideanSpace ℝ (Fin 3)) (deltaOpt : Fin 3 → Bool)
      (Kstar : Finset (Fin 3)),
      C.PosDef ∧
      (∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1) ∧
      Kstar.card = 2 ∧
      (∀ i ∈ Kstar, ∀ j ∉ Kstar, x₀ j ≤ x₀ i) ∧
      IsOptMinPortfolio mu C 0 l u 2 x₀ 1 deltaOpt xOpt ∧
      ∀ x', x' ∈ cardBoxSimplexSet Kstar l u → SatisfiesTurnover x₀ 1 x' →
        portfolioObj mu C 0 xOpt < portfolioObj mu C 0 x' := by
  classical
  let mu : Fin 3 → ℝ := ![1, 0, 10]
  let l : Fin 3 → ℝ := ![0.1, 0.1, 0.1]
  let u : Fin 3 → ℝ := ![1, 1, 1]
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0.6, 0.4, 0]
  let xOpt : EuclideanSpace ℝ (Fin 3) := !₂[0.6, 0, 0.4]
  let deltaOpt : Fin 3 → Bool := ![true, false, true]
  let Kstar : Finset (Fin 3) := {0, 1}
  have hC : C.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hlu : ∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [l, u]
  have htop : ∀ i ∈ Kstar, ∀ j ∉ Kstar, x₀ j ≤ x₀ i := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp [Kstar, x₀] at hi hj ⊢ <;> norm_num
  have hmemOpt : (deltaOpt, xOpt) ∈ mixedFeasibleSet l u 2 x₀ 1 := by
    rw [mem_mixedFeasibleSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [satisfiesBudget_iff]
      simp [xOpt, Fin.sum_univ_three]
      norm_num
    · rw [satisfiesCardinality_iff]
      decide
    · rw [satisfiesBox_iff]
      intro i
      fin_cases i <;> simp [deltaOpt, l, u, xOpt] <;> norm_num
    · rw [satisfiesTurnover_iff]
      simp [xOpt, x₀, Fin.sum_univ_three]
      norm_num
  have hbest : ∃ (deltaBest : Fin 3 → Bool) (xBest : EuclideanSpace ℝ (Fin 3)),
      IsOptMinPortfolio mu C 0 l u 2 x₀ 1 deltaBest xBest := by
    have hcompact : ∀ d : Fin 3 → Bool,
        IsCompact {x : EuclideanSpace ℝ (Fin 3) | (d, x) ∈ mixedFeasibleSet l u 2 x₀ 1} := by
      intro d
      have hsub : {x : EuclideanSpace ℝ (Fin 3) | (d, x) ∈ mixedFeasibleSet l u 2 x₀ 1} ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
        intro x hx
        rw [Set.mem_ofPred_eq, mem_mixedFeasibleSet_iff, satisfiesBox_iff] at hx
        rw [Metric.mem_closedBall, dist_zero_right]
        have hbox := hx.2.2.1
        refine le_of_sq_le_sq ?_ (by norm_num)
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hbd : ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1 := fun i ↦ by
          have hi := hbox i
          cases hd : d i
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hi
            exact ⟨hi.1, hi.2.trans (by norm_num)⟩
          · simp only [hd, ↓reduceIte] at hi
            exact ⟨(hlu i).1.le.trans hi.1, hi.2.trans (hlu i).2.2⟩
        nlinarith [(hbd 0).1, (hbd 0).2, (hbd 1).1, (hbd 1).2, (hbd 2).1, (hbd 2).2]
      have hclosed : IsClosed
          {x : EuclideanSpace ℝ (Fin 3) | (d, x) ∈ mixedFeasibleSet l u 2 x₀ 1} := by
        have heq : {x : EuclideanSpace ℝ (Fin 3) | (d, x) ∈ mixedFeasibleSet l u 2 x₀ 1} =
            ({x : EuclideanSpace ℝ (Fin 3) | ∑ i : Fin 3, x i = 1} ∩
             {x : EuclideanSpace ℝ (Fin 3) | SatisfiesCardinality 2 d}) ∩
            ((⋂ i : Fin 3,
                ({x : EuclideanSpace ℝ (Fin 3) | (if d i then l i else 0) ≤ x i} ∩
                 {x : EuclideanSpace ℝ (Fin 3) | x i ≤ (if d i then u i else 0)})) ∩
             {x : EuclideanSpace ℝ (Fin 3) | ∑ i : Fin 3, |x i - x₀ i| ≤ 1}) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
            mem_mixedFeasibleSet_iff, satisfiesBudget_iff, satisfiesBox_iff,
            satisfiesTurnover_iff]
          tauto
        rw [heq]
        refine IsClosed.inter (IsClosed.inter ?_ isClosed_const) (IsClosed.inter ?_ ?_)
        · exact isClosed_eq (continuous_finsetSum _ fun i _ ↦ PiLp.continuous_apply 2 _ i)
            continuous_const
        · refine isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_
          · exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
          · exact isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const
        · exact isClosed_le (continuous_finsetSum _ fun i _ ↦
            ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs) continuous_const
      exact Metric.isCompact_of_isClosed_isBounded hclosed
        (Metric.isBounded_closedBall.subset hsub)
    have hcont : ContinuousOn (portfolioObj mu C 0)
        {x : EuclideanSpace ℝ (Fin 3) |
          ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1 ∧ ∑ j : Fin 3, x j = 1} := by
      have hpos : ∀ x : EuclideanSpace ℝ (Fin 3),
          (∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1 ∧ ∑ j : Fin 3, x j = 1) →
          0 < portfolioVariance C x := by
        intro x hx
        have hsum : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using (hx 0).2.2
        have hvar : portfolioVariance C x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
          simp [portfolioVariance_apply, C, Fin.sum_univ_three]
          ring
        rw [hvar]
        nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 0)]
      have hcont_ret : Continuous (portfolioReturn mu) := by
        have heq_ret : portfolioReturn mu = fun x ↦ ∑ i : Fin 3, x i * mu i := by
          ext x; exact portfolioReturn_apply mu x
        rw [heq_ret]
        exact continuous_finsetSum _ fun i _ ↦ (PiLp.continuous_apply 2 _ i).mul continuous_const
      have hcont_var : Continuous (portfolioVariance C) := by
        have heq_var : portfolioVariance C =
            fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, C i j * x i * x j := by
          ext x; exact portfolioVariance_apply C x
        rw [heq_var]
        exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          (continuous_const.mul (PiLp.continuous_apply 2 _ i)).mul (PiLp.continuous_apply 2 _ j)
      have hcont_risk : Continuous (portfolioRisk C) := by
        have heq_risk : portfolioRisk C = fun x ↦ Real.sqrt (portfolioVariance C x) := by
          ext x; exact portfolioRisk_def C x
        rw [heq_risk]
        exact hcont_var.sqrt
      intro x hx
      have hev : (fun y ↦ portfolioObj mu C 0 y) =ᶠ[nhdsWithin x
          {y | ∀ i : Fin 3, 0 ≤ y i ∧ y i ≤ 1 ∧ ∑ j : Fin 3, y j = 1}]
          (fun y ↦ -(portfolioReturn mu y - 0) / portfolioRisk C y) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have h0 : 0 ≤ y 0 := (hy 0).1
        have h2 : 0 ≤ y 2 := (hy 2).1
        have hr : portfolioReturn mu y = y 0 + 10 * y 2 := by
          simp [portfolioReturn_apply, mu, Fin.sum_univ_three]
          ring
        rw [portfolioObj_def, modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith),
          sharpeRatio_def, neg_div]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (hev.self_of_nhdsWithin hx)
      have hr_ne : portfolioRisk C x ≠ 0 := by
        rw [portfolioRisk_def]
        exact (Real.sqrt_pos.mpr (hpos x hx)).ne'
      exact (((hcont_ret.sub continuous_const).neg.continuousAt).div
        hcont_risk.continuousAt hr_ne).continuousWithinAt
    let D : Finset (Fin 3 → Bool) :=
      Finset.univ.filter fun d ↦
        ({x : EuclideanSpace ℝ (Fin 3) | (d, x) ∈ mixedFeasibleSet l u 2 x₀ 1}).Nonempty
    have hD_ne : D.Nonempty :=
      ⟨deltaOpt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨xOpt, hmemOpt⟩⟩⟩
    have hmin_on : ∀ d ∈ D, ∃ x ∈ {x | (d, x) ∈ mixedFeasibleSet l u 2 x₀ 1},
        ∀ y ∈ {x | (d, x) ∈ mixedFeasibleSet l u 2 x₀ 1},
          portfolioObj mu C 0 x ≤ portfolioObj mu C 0 y := by
      intro d hd
      have hne_d :
          ({x : EuclideanSpace ℝ (Fin 3) | (d, x) ∈ mixedFeasibleSet l u 2 x₀ 1}).Nonempty :=
        (Finset.mem_filter.mp hd).2
      have hsub_box :
          {x : EuclideanSpace ℝ (Fin 3) | (d, x) ∈ mixedFeasibleSet l u 2 x₀ 1} ⊆
          {x : EuclideanSpace ℝ (Fin 3) |
            ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1 ∧ ∑ j : Fin 3, x j = 1} := by
        intro x hx i
        rw [Set.mem_ofPred_eq, mem_mixedFeasibleSet_iff, satisfiesBudget_iff,
          satisfiesBox_iff] at hx
        have hi := hx.2.2.1 i
        have hlo : 0 ≤ x i := by
          cases hdi : d i
          · simp only [hdi, Bool.false_eq_true, ↓reduceIte] at hi
            exact hi.1
          · simp only [hdi, ↓reduceIte] at hi
            exact (hlu i).1.le.trans hi.1
        have hhi : x i ≤ 1 := by
          cases hdi : d i
          · simp only [hdi, Bool.false_eq_true, ↓reduceIte] at hi
            exact hi.2.trans (by norm_num)
          · simp only [hdi, ↓reduceIte] at hi
            exact hi.2.trans (hlu i).2.2
        exact ⟨hlo, hhi, hx.1⟩
      exact (hcompact d).exists_isMinOn hne_d (hcont.mono hsub_box)
    choose xMin hxMin_mem hxMin_min using hmin_on
    obtain ⟨dBest, hdBest, hdBest_min⟩ :=
      Finset.exists_min_image D
        (fun d ↦ if hd : d ∈ D then portfolioObj mu C 0 (xMin d hd) else 0) hD_ne
    refine ⟨dBest, xMin dBest hdBest, isOptMinPortfolio_iff.mpr
      ⟨hxMin_mem dBest hdBest, fun d' y' hy' ↦ ?_⟩⟩
    have hd' : d' ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y', hy'⟩⟩
    have h1 : portfolioObj mu C 0 (xMin dBest hdBest) ≤ portfolioObj mu C 0 (xMin d' hd') := by
      simpa [hdBest, hd'] using hdBest_min d' hd'
    exact h1.trans (hxMin_min d' hd' y' hy')
  obtain ⟨deltaBest, xBest, hoptBest⟩ := hbest
  have hxOpt_obj : portfolioObj mu C 0 xOpt < -4 := by
    have hret : portfolioReturn mu xOpt = 4.6 := by
      simp [portfolioReturn_apply, mu, xOpt, Fin.sum_univ_three]
      norm_num
    have hvar : portfolioVariance C xOpt = 0.52 := by
      simp [portfolioVariance_apply, C, xOpt, Fin.sum_univ_three]
      norm_num
    have hrisk : portfolioRisk C xOpt = Real.sqrt 0.52 := by
      rw [portfolioRisk_def, hvar]
    rw [portfolioObj_def, modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith),
      sharpeRatio_def, hret, hrisk, sub_zero]
    have hsqrt_pos : 0 < Real.sqrt 0.52 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_lt : Real.sqrt 0.52 < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hdiv : (4.6 : ℝ) / Real.sqrt 0.52 > 4 := by
      rw [gt_iff_lt, lt_div_iff₀ hsqrt_pos]
      linarith
    linarith
  have hxBest_lt : portfolioObj mu C 0 xBest < -4 :=
    ((isOptMinPortfolio_iff.mp hoptBest).2 deltaOpt xOpt hmemOpt).trans_lt hxOpt_obj
  refine ⟨mu, l, u, C, x₀, xBest, deltaBest, Kstar, hC, hlu, by decide, htop, hoptBest, ?_⟩
  intro x' hx' _
  rw [mem_cardBoxSimplexSet_iff] at hx'
  have hx'2 : x' 2 = 0 := hx'.2.1 2 (by simp [Kstar])
  have hx'0 : 0 ≤ x' 0 := by
    rcases hx'.1 0 (by simp [Kstar]) with h0 | hlu'
    · linarith
    · exact (hlu 0).1.le.trans hlu'.1
  have hx'1 : 0 ≤ x' 1 := by
    rcases hx'.1 1 (by simp [Kstar]) with h0 | hlu'
    · linarith
    · exact (hlu 1).1.le.trans hlu'.1
  have hx'_sum : x' 0 + x' 1 = 1 := by
    have hs := hx'.2.2
    rw [Fin.sum_univ_three, hx'2, add_zero] at hs
    exact hs
  have hret' : portfolioReturn mu x' = x' 0 := by
    simp [portfolioReturn_apply, mu, Fin.sum_univ_three, hx'2]
  have hvar' : portfolioVariance C x' = (x' 0) ^ 2 + (x' 1) ^ 2 := by
    simp [portfolioVariance_apply, C, Fin.sum_univ_three, hx'2]
    ring
  have hvar'_ge : (1 / 2 : ℝ) ≤ portfolioVariance C x' := by
    rw [hvar']
    nlinarith [sq_nonneg (x' 0 - x' 1)]
  have hvar'_pos : 0 < portfolioVariance C x' := by linarith
  have hsig'_pos : 0 < portfolioRisk C x' := by
    rw [portfolioRisk_def]
    exact Real.sqrt_pos.mpr hvar'_pos
  have hret_nn : 0 ≤ portfolioReturn mu x' - 0 := by linarith
  have hmsr_le : modifiedSharpeRatio mu C 0 x' ≤ 2 := by
    rw [modifiedSharpeRatio_eq_sharpeRatio_of_nonneg hret_nn, sharpeRatio_def, sub_zero,
      div_le_iff₀ hsig'_pos]
    have hsq_num : (x' 0) ^ 2 ≤ 1 := by nlinarith
    have hsq_den : (2 : ℝ) * portfolioVariance C x' ≥ 1 := by linarith
    have hsq : (portfolioReturn mu x') ^ 2 ≤ (2 * portfolioRisk C x') ^ 2 := by
      rw [hret', mul_pow, portfolioRisk_sq_of_posSemidef hC.posSemidef]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hobj_ge : -2 ≤ portfolioObj mu C 0 x' := by
    rw [portfolioObj_def]
    linarith
  linarith

end PropEquiv

end Papers.arxiv_2206_14760
